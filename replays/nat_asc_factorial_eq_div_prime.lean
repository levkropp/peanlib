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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
* 2 14
+ 19 1
= 4 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 18 25
imp 26 6
s 4
+ 28 2
v n13
= 29 30
imp 31 6
all 32
imp 33 6
s 12
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
* 28 12
s 54
+ 55 2
s 28
* 57 37
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 44 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 2
v n11
s 79
* 80 12
s 81
= 78 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 44
= 4 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 76 96
imp 97 6
imp 98 6
imp 27 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
v n10
+ 79 108
= 3 109
imp 110 6
all 111
imp 112 6
v n9
+ 108 114
= 3 115
imp 113 116
+ 109 2
= 118 1
imp 119 6
all 120
imp 121 6
= 2 0
imp 122 123
imp 124 6
imp 117 125
imp 126 6
= 36 108
imp 128 6
all 129
imp 130 6
= 12 0
imp 131 132
+ 108 2
= 134 12
imp 135 6
all 136
imp 137 6
+ 30 37
= 139 44
= 29 114
imp 141 6
all 142
imp 143 6
imp 144 73
all 145
all 146
v n5
s 148
+ 149 2
v n7
s 151
* 152 12
s 153
= 150 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 148
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 147 168
imp 169 6
imp 170 6
imp 27 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
v n18
= 29 180
imp 181 6
all 182
imp 183 6
imp 184 73
all 185
all 186
v n16
s 188
* 189 12
s 190
= 78 191
imp 192 6
all 193
imp 194 6
* 2 191
+ 196 44
= 4 197
imp 198 6
all 199
imp 200 6
imp 201 6
imp 195 202
imp 203 6
imp 204 6
imp 187 205
imp 206 6
imp 207 6
imp 27 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
v n8
= 29 217
imp 218 6
all 219
imp 220 6
imp 221 73
all 222
all 223
s 37
+ 225 2
v n6
s 227
* 228 12
s 229
= 226 230
imp 231 6
all 232
imp 233 6
* 2 230
+ 235 37
= 4 236
imp 237 6
all 238
imp 239 6
imp 240 6
imp 234 241
imp 242 6
imp 243 6
imp 224 244
imp 245 6
imp 246 6
imp 27 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 252 6
all 253
imp 254 6
* 12 2
* 256 148
= 257 4
imp 258 6
imp 255 259
imp 260 6
imp 261 6
imp 216 262
imp 263 6
imp 264 6
imp 179 265
imp 266 6
imp 267 6
imp 140 268
imp 269 6
imp 270 6
all 271
imp 272 6
imp 273 6
all 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 279 6
all 280
imp 281 6
imp 138 282
imp 283 6
imp 133 284
imp 285 6
imp 286 6
imp 127 287
imp 288 6
imp 289 6
all 290
imp 291 6
= 151 256
imp 293 6
imp 292 294
imp 295 6
imp 296 6
imp 107 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 302 6
all 303
imp 304 6
+ 217 151
= 3 306
imp 307 6
all 308
imp 309 6
+ 1 44
+ 151 227
= 311 312
imp 310 313
+ 306 2
= 315 1
imp 316 6
all 317
imp 318 6
= 44 0
imp 319 320
imp 321 6
imp 314 322
imp 323 6
+ 228 2
= 325 154
imp 326 6
all 327
imp 328 6
+ 159 227
= 4 330
imp 331 6
all 332
imp 333 6
imp 334 6
imp 329 335
imp 336 6
imp 337 6
imp 147 338
imp 339 6
imp 340 6
imp 27 341
imp 342 6
imp 343 6
all 344
imp 345 6
imp 346 6
all 347
imp 348 6
= 3 217
imp 350 6
all 351
imp 352 6
+ 1 4
= 354 151
imp 353 355
+ 217 2
= 357 1
imp 358 6
all 359
imp 360 6
= 4 0
imp 361 362
imp 363 6
imp 356 364
imp 365 6
= 29 151
imp 367 6
all 368
imp 369 6
imp 370 73
all 371
all 372
* 149 12
s 374
= 78 375
imp 376 6
all 377
imp 378 6
* 2 375
+ 380 44
= 4 381
imp 382 6
all 383
imp 384 6
imp 385 6
imp 379 386
imp 387 6
imp 388 6
imp 373 389
imp 390 6
imp 391 6
imp 27 392
imp 393 6
imp 394 6
all 395
imp 396 6
imp 397 6
all 398
imp 399 6
imp 132 123
= 36 37
imp 402 6
all 403
imp 404 6
* 4 12
+ 406 2
= 407 44
imp 408 6
imp 405 409
imp 410 6
imp 411 6
all 412
imp 413 6
imp 9 414
imp 415 6
imp 401 416
imp 417 6
= 148 2
imp 418 419
imp 400 420
imp 366 421
imp 349 422
imp 324 423
imp 305 424
all 425
all 426
all 427
all 428
all 429
all 430
imp 9 431
all 432
all 433"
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
= 231 590
imp 2919 89
all 2920
imp 2921 89
+ 51 127
= 2923 553
imp 2922 2924
= 2264 51
imp 2926 89
all 2927
imp 2928 89
imp 2929 1282
imp 2930 89
imp 2925 2931
imp 2932 89
+ 554 1
= 2934 1120
imp 2935 89
all 2936
imp 2937 89
+ 1125 553
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2938 2944
imp 2945 89
imp 2946 89
imp 1117 2947
imp 2948 89
imp 2949 89
imp 470 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
+ 1074 1001
= 231 2959
imp 2960 89
all 2961
imp 2962 89
= 231 2875
imp 2963 2964
+ 2959 1
= 2966 51
imp 2967 89
all 2968
imp 2969 89
imp 2970 191
imp 2971 89
imp 2965 2972
imp 2973 89
= 7 1001
imp 2975 89
all 2976
imp 2977 89
imp 2978 304
+ 1001 1
= 2980 5
imp 2981 89
all 2982
imp 2983 89
+ 1336 112
= 2985 127
v n17
= 169 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 494
all 2992
all 2993
s 1291
* 2995 5
s 2996
= 246 2997
imp 2998 89
all 2999
imp 3000 89
* 1 2997
+ 3002 127
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3001 3008
imp 3009 89
imp 3010 89
imp 2994 3011
imp 3012 89
imp 3013 89
imp 470 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 1627
imp 3023 89
imp 3024 89
imp 1438 3025
imp 3026 89
imp 3027 89
imp 2986 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 2984 3042
imp 3043 89
imp 2979 3044
imp 3045 89
imp 3046 89
imp 2974 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 2149
imp 3053 89
imp 3054 89
imp 1621 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
+ 51 5
= 3064 2645
imp 2731 3065
imp 2737 304
imp 3067 89
imp 3066 3068
imp 3069 89
= 314 1
imp 680 3071
imp 3070 3072
imp 3063 3073
imp 2958 3074
imp 2933 3075
imp 2922 3076
all 3077
all 3078
all 3079
all 3080
all 3081
all 3082
all 3083
imp 304 191
= 350 127
imp 3086 89
imp 349 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 639 3092
imp 3093 89
imp 3085 3094
imp 3095 89
= 247 0
imp 304 3097
* 17 553
+ 3099 1
= 3100 127
imp 3101 89
imp 349 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 639 3107
imp 3108 89
imp 3098 3109
imp 3110 89
= 553 0
imp 303 3112
* 112 590
+ 3114 1
= 3115 247
imp 3116 89
imp 313 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 309 3122
imp 3123 89
imp 3113 3124
imp 3125 89
= 328 247
imp 3127 89
imp 313 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 309 3133
imp 3134 89
imp 327 3135
imp 3136 89
= 553 1
imp 3137 3138
imp 3126 3139
imp 2229 304
= 147 553
imp 3142 89
imp 283 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 760 3148
imp 3149 89
imp 3141 3150
imp 3151 89
imp 2229 191
= 285 553
imp 3154 89
imp 283 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 760 3160
imp 3161 89
imp 3153 3162
imp 3163 89
imp 3164 104
imp 3152 3165
all 3166
= 315 590
imp 3168 89
imp 313 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 309 3174
imp 3175 89
imp 305 3176
imp 3177 89
= 328 590
imp 3179 89
imp 313 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 309 3185
imp 3186 89
imp 327 3187
imp 3188 89
imp 3189 104
imp 3178 3190
all 3191
all 3192
hyp
spec 344 112 3194
spec 3193 5 3195
spec 3167 247 3196
spec 3140 1 3197
* 5 247
+ 3199 0
= 3200 112
imp 3201 89
imp 639 3202
imp 3203 89
imp 3104 3126
imp 3130 3152
all 3206
= 350 553
imp 3208 89
imp 349 3209
imp 3210 89
imp 3211 3178
all 3212
all 3213
spec 358 112 3194
spec 3214 5 3215
spec 3207 247 3216
spec 3205 0 3217
imp 1179 235
spec 682 17 3194
spec 3219 5 3220
mp 1521 3221 3194
mp 639 3194 3222
+ 3099 0
= 3224 1
= 2923 2582
imp 2581 3226
imp 2589 1282
imp 3228 89
imp 3227 3229
imp 3230 89
+ 1215 1074
= 231 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 2960
+ 3232 1
= 3238 51
imp 3239 89
all 3240
imp 3241 89
imp 3242 191
imp 3243 89
imp 3237 3244
imp 3245 89
= 7 1074
imp 3247 89
all 3248
imp 3249 89
imp 3250 304
+ 1074 1
= 3252 5
imp 3253 89
all 3254
imp 3255 89
+ 1299 112
= 3257 127
v n18
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 494
all 3264
all 3265
s 2271
* 3267 5
s 3268
= 246 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 470 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 1627
imp 3295 89
imp 3296 89
imp 1438 3297
imp 3298 89
imp 3299 89
imp 3258 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3256 3314
imp 3315 89
imp 3251 3316
imp 3317 89
imp 3318 89
imp 3246 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
= 590 59
imp 3325 89
imp 3324 3326
imp 3327 89
imp 3328 89
imp 2690 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 231 968
imp 3338 89
all 3339
imp 3340 89
+ 51 17
= 3342 590
imp 3341 3343
+ 968 1
= 3345 51
imp 3346 89
all 3347
imp 3348 89
imp 3349 303
imp 3350 89
imp 3344 3351
imp 3352 89
= 231 1001
imp 3354 89
all 3355
imp 3356 89
+ 51 112
= 3358 968
imp 3357 3359
= 2980 51
imp 3361 89
all 3362
imp 3363 89
imp 3364 2229
imp 3365 89
imp 3360 3366
imp 3367 89
+ 1336 1215
= 231 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 3233
+ 3369 1
= 3375 51
imp 3376 89
all 3377
imp 3378 89
imp 3379 191
imp 3380 89
imp 3374 3381
imp 3382 89
= 7 1215
imp 3384 89
all 3385
imp 3386 89
imp 3387 304
+ 1215 1
= 3389 5
imp 3390 89
all 3391
imp 3392 89
+ 1328 112
= 3394 127
v n19
= 169 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 494
all 3401
all 3402
s 2987
* 3404 5
s 3405
= 246 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 127
= 17 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
imp 3419 89
imp 3403 3420
imp 3421 89
imp 3422 89
imp 470 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 1627
imp 3432 89
imp 3433 89
imp 1438 3434
imp 3435 89
imp 3436 89
imp 3395 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3393 3451
imp 3452 89
imp 3388 3453
imp 3454 89
imp 3455 89
imp 3383 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
= 968 59
imp 3462 89
imp 3461 3463
imp 3464 89
imp 3465 89
imp 1364 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2964 89
all 3475
imp 3476 89
+ 51 247
= 3478 2577
imp 3477 3479
+ 2875 1
= 3481 51
imp 3482 89
all 3483
imp 3484 89
imp 3485 3097
imp 3486 89
imp 3480 3487
imp 3488 89
= 3099 1
imp 2391 3490
imp 3489 3491
imp 3474 3492
imp 2257 3493
imp 3368 3494
imp 3357 3495
= 231 1074
imp 3497 89
all 3498
imp 3499 89
= 2923 1001
imp 3500 3501
= 3252 51
imp 3503 89
all 3504
imp 3505 89
imp 3506 1282
imp 3507 89
imp 3502 3508
imp 3509 89
+ 1299 1336
= 231 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 3370
+ 3511 1
= 3517 51
imp 3518 89
all 3519
imp 3520 89
imp 3521 191
imp 3522 89
imp 3516 3523
imp 3524 89
= 7 1336
imp 3526 89
all 3527
imp 3528 89
imp 3529 304
+ 1336 1
= 3531 5
imp 3532 89
all 3533
imp 3534 89
+ 1291 112
= 3536 127
v n20
= 169 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 494
all 3543
all 3544
s 3259
* 3546 5
s 3547
= 246 3548
imp 3549 89
all 3550
imp 3551 89
* 1 3548
+ 3553 127
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3552 3559
imp 3560 89
imp 3561 89
imp 3545 3562
imp 3563 89
imp 3564 89
imp 470 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 1627
imp 3574 89
imp 3575 89
imp 1438 3576
imp 3577 89
imp 3578 89
imp 3537 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3535 3593
imp 3594 89
imp 3530 3595
imp 3596 89
imp 3597 89
imp 3525 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
= 1001 59
imp 3604 89
imp 3603 3605
imp 3606 89
imp 3607 89
imp 2330 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
= 3064 2875
imp 2963 3617
imp 2970 304
imp 3619 89
imp 3618 3620
imp 3621 89
= 3114 1
imp 680 3623
imp 3622 3624
imp 3616 3625
imp 2958 3626
imp 3510 3627
imp 3500 3628
all 3629
= 231 1215
imp 3631 89
all 3632
imp 3633 89
= 3478 1074
imp 3634 3635
= 3389 51
imp 3637 89
all 3638
imp 3639 89
imp 3640 3097
imp 3641 89
imp 3636 3642
imp 3643 89
= 1277 1085
imp 3645 89
all 3646
imp 3647 89
+ 1090 590
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3648 3654
imp 3655 89
imp 3656 89
imp 1081 3657
imp 3658 89
imp 3659 89
imp 470 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
= 246 2281
imp 3669 89
all 3670
imp 3671 89
+ 2286 127
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
imp 3680 89
imp 2278 3681
imp 3682 89
imp 3683 89
imp 470 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
+ 1328 1299
= 231 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 3512
+ 3693 1
= 3699 51
imp 3700 89
all 3701
imp 3702 89
imp 3703 191
imp 3704 89
imp 3698 3705
imp 3706 89
= 7 1299
imp 3708 89
all 3709
imp 3710 89
imp 3711 304
+ 1299 1
= 3713 5
imp 3714 89
all 3715
imp 3716 89
+ 2271 112
= 3718 127
v n21
= 169 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 494
all 3725
all 3726
s 3396
* 3728 5
s 3729
= 246 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 127
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 89
imp 3727 3744
imp 3745 89
imp 3746 89
imp 470 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 1627
imp 3756 89
imp 3757 89
imp 1438 3758
imp 3759 89
imp 3760 89
imp 3719 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3717 3775
imp 3776 89
imp 3712 3777
imp 3778 89
imp 3779 89
imp 3707 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 2149
imp 3786 89
imp 3787 89
imp 3692 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
= 3064 2959
imp 3236 3797
imp 3242 304
imp 3799 89
imp 3798 3800
imp 3801 89
= 146 1
imp 680 3803
imp 3802 3804
imp 3796 3805
imp 3668 3806
imp 3644 3807
imp 3634 3808
all 3809
all 3810
= 231 1336
imp 3812 89
all 3813
imp 3814 89
+ 51 553
= 3816 1215
imp 3815 3817
= 3531 51
imp 3819 89
all 3820
imp 3821 89
imp 3822 3112
imp 3823 89
imp 3818 3824
imp 3825 89
= 2934 1225
imp 3827 89
all 3828
imp 3829 89
+ 1230 553
= 17 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
imp 3838 89
imp 1222 3839
imp 3840 89
imp 3841 89
imp 470 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
+ 1291 1328
= 231 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 3694
+ 3851 1
= 3857 51
imp 3858 89
all 3859
imp 3860 89
imp 3861 191
imp 3862 89
imp 3856 3863
imp 3864 89
= 7 1328
imp 3866 89
all 3867
imp 3868 89
imp 3869 304
+ 1328 1
= 3871 5
imp 3872 89
all 3873
imp 3874 89
+ 2987 112
= 3876 127
v n22
= 169 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 494
all 3883
all 3884
s 3538
* 3886 5
s 3887
= 246 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 127
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
imp 3901 89
imp 3885 3902
imp 3903 89
imp 3904 89
imp 470 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 1627
imp 3914 89
imp 3915 89
imp 1438 3916
imp 3917 89
imp 3918 89
imp 3877 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3875 3933
imp 3934 89
imp 3870 3935
imp 3936 89
imp 3937 89
imp 3865 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 2149
imp 3944 89
imp 3945 89
imp 3022 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
= 3064 3232
imp 3373 3955
imp 3379 304
imp 3957 89
imp 3956 3958
imp 3959 89
imp 3960 3072
imp 3954 3961
imp 3850 3962
imp 3826 3963
imp 3815 3964
all 3965
all 3966
all 3967
= 231 1299
imp 3969 89
all 3970
imp 3971 89
= 2923 1336
imp 3972 3973
= 3713 51
imp 3975 89
all 3976
imp 3977 89
imp 3978 1282
imp 3979 89
imp 3974 3980
imp 3981 89
+ 2271 1291
= 231 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 3852
+ 3983 1
= 3989 51
imp 3990 89
all 3991
imp 3992 89
imp 3993 191
imp 3994 89
imp 3988 3995
imp 3996 89
= 7 1291
imp 3998 89
all 3999
imp 4000 89
imp 4001 304
+ 1291 1
= 4003 5
imp 4004 89
all 4005
imp 4006 89
+ 3259 112
= 4008 127
v n23
= 169 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 494
all 4015
all 4016
s 3720
* 4018 5
s 4019
= 246 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 127
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 89
imp 4017 4034
imp 4035 89
imp 4036 89
imp 470 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 1627
imp 4046 89
imp 4047 89
imp 1438 4048
imp 4049 89
imp 4050 89
imp 4009 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4007 4065
imp 4066 89
imp 4002 4067
imp 4068 89
imp 4069 89
imp 3997 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 2149
imp 4076 89
imp 4077 89
imp 3294 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
= 3064 3369
imp 3515 4087
imp 3521 304
imp 4089 89
imp 4088 4090
imp 4091 89
imp 4092 3072
imp 4086 4093
imp 2958 4094
imp 3982 4095
imp 3972 4096
all 4097
all 4098
all 4099
all 4100
= 231 1328
imp 4102 89
all 4103
imp 4104 89
= 2923 1299
imp 4105 4106
= 3871 51
imp 4108 89
all 4109
imp 4110 89
imp 4111 1282
imp 4112 89
imp 4107 4113
imp 4114 89
+ 2987 1001
= 231 4116
imp 4117 89
all 4118
imp 4119 89
+ 2271 968
= 231 4121
imp 4120 4122
+ 4116 1
= 4124 51
imp 4125 89
all 4126
imp 4127 89
imp 4128 191
imp 4129 89
imp 4123 4130
imp 4131 89
imp 4132 3047
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 2149
imp 4138 89
imp 4139 89
imp 1621 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
+ 1328 553
= 231 4149
imp 4150 89
all 4151
imp 4152 89
+ 1299 247
= 3064 4154
imp 4153 4155
+ 4149 1
= 4157 51
imp 4158 89
all 4159
imp 4160 89
imp 4161 304
imp 4162 89
imp 4156 4163
imp 4164 89
imp 4165 3072
imp 4148 4166
imp 2958 4167
imp 4115 4168
imp 4105 4169
all 4170
all 4171
all 4172
all 4173
all 4174
spec 3083 590 3194
spec 4175 553 4176
spec 4101 17 4177
spec 3968 5 4178
spec 3811 247 4179
spec 3630 127 4180
spec 3496 112 4181
mp 3341 4182 3194
mp 3353 4183 3194
mp 1521 4184 3194
mp 3337 4185 3194
mp 3231 4186 3194
mp 2958 4187 3194
add0 3199
law 4189
subst 3225 3199 112 4188 4190
mp 3201 3223 4191
intro 4192
mp 3204 3218 4193
mp 3111 3198 4194
mp 3096 4195 3194
intro 4196
intro 4197
intro 4198
intro 4199
intro 4200
intro 4201
gen 4202
gen 4203
gen 4204
gen 4205
gen 4206
gen 4207
intro 4208
gen 4209
gen 4210
intro 4211
+ 1001 1074
= 169 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 494
all 4218
all 4219
+ 590 968
s 4221
* 4222 5
s 4223
= 269 4224
imp 4225 89
all 4226
imp 4227 89
* 1 4224
+ 4229 112
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4228 4235
imp 4236 89
imp 4237 89
imp 4220 4238
imp 4239 89
imp 4240 89
imp 470 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
+ 2840 1001
= 231 4250
imp 4251 89
all 4252
imp 4253 89
+ 2846 968
= 231 4255
imp 4254 4256
+ 4250 1
= 4258 51
imp 4259 89
all 4260
imp 4261 89
imp 4262 191
imp 4263 89
imp 4257 4264
imp 4265 89
imp 4266 3047
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 2149
imp 4272 89
imp 4273 89
imp 1621 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
+ 1001 51
+ 4283 1074
= 231 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 4251
+ 4284 1
= 4290 51
imp 4291 89
all 4292
imp 4293 89
imp 4294 191
imp 4295 89
imp 4289 4296
imp 4297 89
imp 4298 3319
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
= 247 59
imp 4304 89
imp 4303 4305
imp 4306 89
imp 4307 89
imp 2690 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
+ 1074 1215
= 169 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 494
all 4322
all 4323
+ 968 1001
s 4325
* 4326 5
s 4327
= 269 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 112
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
imp 4341 89
imp 4324 4342
imp 4343 89
imp 4344 89
imp 470 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
= 274 1
imp 4353 4354
imp 4316 4355
imp 3668 4356
= 2258 1225
imp 4358 89
all 4359
imp 4360 89
+ 1230 968
= 17 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
imp 4369 89
imp 1222 4370
imp 4371 89
imp 4372 89
imp 470 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
+ 1074 51
+ 4382 1215
= 231 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 4285
+ 4383 1
= 4389 51
imp 4390 89
all 4391
imp 4392 89
imp 4393 191
imp 4394 89
imp 4388 4395
imp 4396 89
imp 4397 3456
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 2356
imp 4403 89
imp 4404 89
imp 1364 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
+ 1215 1336
= 169 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 494
all 4419
all 4420
s 4213
* 4422 5
s 4423
= 269 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 112
= 17 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
imp 4437 89
imp 4421 4438
imp 4439 89
imp 4440 89
imp 470 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
* 247 5
= 4450 1
imp 4449 4451
imp 4413 4452
imp 4381 4453
all 4454
+ 1215 51
+ 4456 1336
= 231 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 4384
+ 4457 1
= 4463 51
imp 4464 89
all 4465
imp 4466 89
imp 4467 191
imp 4468 89
imp 4462 4469
imp 4470 89
imp 4471 3598
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 2356
imp 4477 89
imp 4478 89
imp 2330 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
+ 1336 1299
= 169 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 494
all 4493
all 4494
s 4317
* 4496 5
s 4497
= 269 4498
imp 4499 89
all 4500
imp 4501 89
* 1 4498
+ 4503 112
= 17 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4502 4509
imp 4510 89
imp 4511 89
imp 4495 4512
imp 4513 89
imp 4514 89
imp 470 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 2392
imp 4487 4524
imp 1876 4525
all 4526
all 4527
+ 1336 51
+ 4529 590
= 231 4530
imp 4531 89
all 4532
imp 4533 89
+ 4456 553
= 231 4535
imp 4534 4536
+ 4530 1
= 4538 51
imp 4539 89
all 4540
imp 4541 89
imp 4542 191
imp 4543 89
imp 4537 4544
imp 4545 89
imp 4546 2628
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 2356
imp 4552 89
imp 4553 89
imp 1274 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
+ 1299 968
= 169 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 494
all 4568
all 4569
+ 1215 553
s 4571
* 4572 5
s 4573
= 269 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 112
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
imp 4587 89
imp 4570 4588
imp 4589 89
imp 4590 89
imp 470 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 2392
imp 4562 4600
imp 1586 4601
all 4602
all 4603
all 4604
spec 2917 127 3194
spec 4605 247 4606
spec 4528 112 4607
spec 4455 17 4608
spec 4357 1 4609
mp 2958 4610 3194
+ 127 1074
= 231 4612
imp 4613 89
all 4614
imp 4615 89
+ 112 1001
= 231 4617
imp 4616 4618
+ 4612 1
= 4620 51
imp 4621 89
all 4622
imp 4623 89
imp 4624 191
imp 4625 89
imp 4619 4626
imp 4627 89
imp 4628 3319
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 4305
imp 4634 89
imp 4635 89
imp 2690 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
+ 127 51
+ 247 51
= 1 4646
= 4646 1
mp 2925 3194 3194
intro 4649
intro 4650
mp 2932 3194 4651
intro 4652
dne 4653
mp 2922 4654 3194
+ 1 247
= 2219 4656
spec 15 127 3194
spec 4657 51 4658
subst 4648 2923 553 4655 4659
refl 4645
law 4661
subst 4647 4645 553 4660 4662
subst 4644 553 4645 4663 3194
mp 4282 4611 4664
imp 884 494
all 4666
all 4667
* 268 5
s 4669
= 246 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 127
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
imp 4683 89
imp 4668 4684
imp 4685 89
imp 4686 89
imp 470 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
+ 127 247
+ 247 553
= 1 4697
+ 51 4696
= 4699 3064
+ 1 4697
= 4701 42
= 4697 17
imp 4702 4703
+ 553 590
+ 1 4705
= 4706 13
= 4705 5
imp 4707 4708
all 4709
spec 46 4696 3194
spec 4710 5 4711
spec 4704 51 4712
+ 51 4697
= 4714 1
= 1 3342
mp 3066 3194 3194
intro 4717
intro 4718
mp 3069 3194 4719
intro 4720
dne 4721
= 2264 2582
imp 4723 89
all 4724
imp 4725 89
= 3345 5
imp 4727 89
all 4728
imp 4729 89
imp 4730 235
imp 3341 4731
imp 108 235
imp 639 4733
all 4734
spec 125 51 3194
spec 4735 553 4736
spec 4732 2645 4737
mp 2922 4738 3194
= 2645 2645
spec 4724 247 3194
refl 2645
law 4742
mp 4740 4741 4743
intro 4744
mp 4726 4739 4745
mp 2731 4722 4746
refl 3064
law 4748
subst 4716 3064 2645 4747 4749
+ 1 553
= 4714 4751
= 1 590
= 1 3478
refl 2923
law 4755
subst 4754 2923 553 4655 4756
refl 553
law 4758
subst 4753 553 2923 4757 4759
+ 3478 553
= 1 4761
+ 2923 247
+ 3478 1
+ 51 2219
= 4764 4765
+ 3064 1
+ 51 8
= 4767 4768
all 4769
spec 23 51 3194
spec 4770 127 4771
spec 4766 247 4772
refl 4763
law 4774
subst 4762 4763 4699 4773 4775
subst 4752 2923 553 4760 4776
subst 4715 2645 3064 4750 4777
mp 4700 4713 4778
refl 4696
law 4780
subst 4698 4696 5 4779 4781
subst 4695 5 4696 4782 3194
mp 4249 4665 4783
intro 4784
intro 4785
intro 4786
intro 4787
intro 4788
intro 4789
gen 4790
gen 4791
gen 4792
gen 4793
gen 4794
gen 4795
gen 4796
mp 3084 4212 4797
intro 4798
+ 2883 1
= 4800 553
imp 4801 89
all 4802
imp 4803 89
imp 4804 191
= 1284 2582
imp 4806 89
all 4807
imp 4808 89
= 1289 2959
= 169 3851
imp 4811 89
all 4812
imp 4813 89
imp 4814 494
all 4815
all 4816
s 3511
* 4818 5
s 4819
= 1082 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 247
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
imp 4833 89
imp 4817 4834
imp 4835 89
imp 4836 89
imp 470 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 2126
imp 4846 89
imp 4847 89
imp 4810 4848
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
imp 4859 89
all 4860
imp 4861 89
imp 4809 4862
imp 4863 89
imp 4805 4864
imp 4865 89
imp 4866 2356
imp 4867 89
imp 4868 89
imp 1274 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
= 128 1769
imp 4878 89
all 4879
imp 4880 89
+ 112 127
= 4882 1072
imp 4881 4883
= 2490 127
imp 4885 89
all 4886
imp 4887 89
imp 4888 1282
imp 4889 89
imp 4884 4890
imp 4891 89
= 2219 2645
imp 4893 89
all 4894
imp 4895 89
= 4696 1769
imp 4896 4897
= 2651 247
imp 4899 89
all 4900
imp 4901 89
imp 4902 3097
imp 4903 89
imp 4898 4904
imp 4905 89
= 2934 1085
imp 4907 89
all 4908
imp 4909 89
+ 1090 553
= 17 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 4918 89
imp 1081 4919
imp 4920 89
imp 4921 89
imp 470 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
s 2577
+ 4931 1
= 4932 590
imp 4933 89
all 4934
imp 4935 89
imp 4936 191
= 2264 2577
imp 4938 89
all 4939
imp 4940 89
= 2269 3232
= 169 3983
imp 4943 89
all 4944
imp 4945 89
imp 4946 494
all 4947
all 4948
s 3693
* 4950 5
s 4951
= 1082 4952
imp 4953 89
all 4954
imp 4955 89
* 1 4952
+ 4957 247
= 17 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4956 4963
imp 4964 89
imp 4965 89
imp 4949 4966
imp 4967 89
imp 4968 89
imp 470 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 2333
imp 4978 89
imp 4979 89
imp 4942 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4941 4994
imp 4995 89
imp 4937 4996
imp 4997 89
imp 4998 2149
imp 4999 89
imp 5000 89
imp 1900 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
= 169 2959
imp 5010 89
all 5011
imp 5012 89
imp 5013 494
all 5014
all 5015
* 4931 5
s 5017
= 269 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 112
= 17 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
imp 5031 89
imp 5016 5032
imp 5033 89
imp 5034 89
imp 470 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 3071
imp 5009 5044
imp 4930 5045
imp 4906 5046
imp 4896 5047
= 4697 2645
imp 4809 5049
= 2733 553
imp 5051 89
all 5052
imp 5053 89
imp 5054 3112
imp 5055 89
imp 5050 5056
imp 5057 89
= 1277 1225
imp 5059 89
all 5060
imp 5061 89
+ 1230 590
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5062 5068
imp 5069 89
imp 5070 89
imp 1222 5071
imp 5072 89
imp 5073 89
imp 470 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
s 2875
+ 5083 1
= 5084 968
imp 5085 89
all 5086
imp 5087 89
imp 5088 191
= 3345 2875
imp 5090 89
all 5091
imp 5092 89
+ 1215 112
= 5094 3369
+ 2987 2271
= 169 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 494
all 5101
all 5102
s 3851
* 5104 5
s 5105
= 1082 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 247
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
imp 5119 89
imp 5103 5120
imp 5121 89
imp 5122 89
imp 470 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 3692 1701
imp 5132 89
imp 5133 89
imp 5131 5134
imp 5135 89
imp 5136 89
imp 5095 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5093 5151
imp 5152 89
imp 5089 5153
imp 5154 89
imp 5155 2356
imp 5156 89
imp 5157 89
imp 1621 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
= 169 3232
imp 5167 89
all 5168
imp 5169 89
imp 5170 494
all 5171
all 5172
* 5083 5
s 5174
= 269 5175
imp 5176 89
all 5177
imp 5178 89
* 1 5175
+ 5180 112
= 17 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5179 5186
imp 5187 89
imp 5188 89
imp 5173 5189
imp 5190 89
imp 5191 89
imp 470 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
= 284 1
imp 5200 5201
imp 5166 5202
imp 5082 5203
imp 5058 5204
imp 4809 5205
all 5206
= 4705 2582
imp 4941 5208
= 2585 590
imp 5210 89
all 5211
imp 5212 89
= 590 0
imp 5213 5214
imp 5215 89
imp 5209 5216
imp 5217 89
s 2959
+ 5219 1
= 5220 1001
imp 5221 89
all 5222
imp 5223 89
imp 5224 191
= 2980 2959
imp 5226 89
all 5227
imp 5228 89
= 2985 3511
+ 3259 2987
= 169 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 494
all 5236
all 5237
s 3983
* 5239 5
s 5240
= 1082 5241
imp 5242 89
all 5243
imp 5244 89
* 1 5241
+ 5246 247
= 17 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5245 5252
imp 5253 89
imp 5254 89
imp 5238 5255
imp 5256 89
imp 5257 89
imp 470 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 3022 1701
imp 5267 89
imp 5268 89
imp 5266 5269
imp 5270 89
imp 5271 89
imp 5230 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5229 5286
imp 5287 89
imp 5225 5288
imp 5289 89
imp 5290 2356
imp 5291 89
imp 5292 89
imp 2690 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
= 169 3369
imp 5302 89
all 5303
imp 5304 89
imp 5305 494
all 5306
all 5307
* 5219 5
s 5309
= 269 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 112
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
imp 5323 89
imp 5308 5324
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
imp 5335 2392
imp 5301 5336
imp 1876 5337
imp 5218 5338
imp 4941 5339
all 5340
all 5341
= 1550 2577
imp 5093 5343
= 3481 968
imp 5345 89
all 5346
imp 5347 89
imp 5348 2229
imp 5349 89
imp 5344 5350
imp 5351 89
s 3232
+ 5353 1
= 5354 1074
imp 5355 89
all 5356
imp 5357 89
imp 5358 191
= 3252 3232
imp 5360 89
all 5361
imp 5362 89
= 3257 3693
+ 3396 3259
= 169 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 494
all 5370
all 5371
s 5096
* 5373 5
s 5374
= 1082 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 247
= 17 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
imp 5388 89
imp 5372 5389
imp 5390 89
imp 5391 89
imp 470 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 3294 1701
imp 5401 89
imp 5402 89
imp 5400 5403
imp 5404 89
imp 5405 89
imp 5364 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5363 5420
imp 5421 89
imp 5359 5422
imp 5423 89
imp 5424 2356
imp 5425 89
imp 5426 89
imp 1364 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
= 169 3511
imp 5436 89
all 5437
imp 5438 89
imp 5439 494
all 5440
all 5441
* 5353 5
s 5443
= 269 5444
imp 5445 89
all 5446
imp 5447 89
* 1 5444
+ 5449 112
= 17 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5448 5455
imp 5456 89
imp 5457 89
imp 5442 5458
imp 5459 89
imp 5460 89
imp 470 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 2392
imp 5435 5470
imp 2257 5471
imp 5352 5472
imp 5093 5473
all 5474
all 5475
all 5476
= 2219 2959
imp 5478 89
all 5479
imp 5480 89
= 1072 2875
imp 5481 5482
= 2966 247
imp 5484 89
all 5485
imp 5486 89
imp 5487 2229
imp 5488 89
imp 5483 5489
imp 5490 89
s 3369
+ 5492 1
= 5493 590
imp 5494 89
all 5495
imp 5496 89
imp 5497 191
= 2264 3369
imp 5499 89
all 5500
imp 5501 89
= 2269 3851
+ 3538 3396
= 169 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 494
all 5509
all 5510
s 5231
* 5512 5
s 5513
= 1082 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 247
= 17 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
imp 5527 89
imp 5511 5528
imp 5529 89
imp 5530 89
imp 470 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 2333
imp 5540 89
imp 5541 89
imp 5503 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5502 5556
imp 5557 89
imp 5498 5558
imp 5559 89
imp 5560 2356
imp 5561 89
imp 5562 89
imp 1900 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
= 169 3693
imp 5572 89
all 5573
imp 5574 89
imp 5575 494
all 5576
all 5577
* 5492 5
s 5579
= 269 5580
imp 5581 89
all 5582
imp 5583 89
* 1 5580
+ 5585 112
= 17 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5584 5591
imp 5592 89
imp 5593 89
imp 5578 5594
imp 5595 89
imp 5596 89
imp 470 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 2392
imp 5571 5606
imp 2257 5607
imp 5491 5608
imp 5481 5609
all 5610
all 5611
all 5612
all 5613
spec 2402 1072 3194
spec 5614 112 5615
spec 5477 127 5616
spec 5342 17 5617
spec 5207 5 5618
spec 5048 1 5619
spec 4879 127 3194
= 1 1769
spec 4657 112 4658
refl 1072
law 5624
subst 5622 1072 4882 5623 5625
mp 4883 5621 5626
intro 5627
mp 4881 5620 5628
imp 4896 4878
imp 4902 191
imp 5631 89
imp 5630 5632
imp 5633 89
imp 4878 5634
= 8 2645
= 25 2582
imp 5637 89
all 5638
imp 5639 89
imp 5640 5636
= 2733 17
imp 5642 89
all 5643
imp 5644 89
imp 5645 191
imp 5646 89
imp 5641 5647
imp 5648 89
imp 5636 5649
all 5650
spec 2416 1072 3194
spec 5651 112 5652
spec 5635 127 5653
mp 4883 5654 5626
mp 4892 5629 5655
mp 1438 5656 3194
+ 4646 127
= 231 5658
imp 5659 89
all 5660
imp 5661 89
+ 51 1072
+ 4645 112
= 5663 5664
imp 5662 5665
+ 5658 1
= 5667 51
imp 5668 89
all 5669
imp 5670 89
= 1072 0
imp 5671 5672
imp 5673 89
imp 5666 5674
imp 5675 89
+ 4283 968
= 231 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 2842
+ 5677 1
= 5683 51
imp 5684 89
all 5685
imp 5686 89
imp 5687 191
imp 5688 89
imp 5682 5689
imp 5690 89
= 7 968
imp 5692 89
all 5693
imp 5694 89
imp 5695 304
= 5094 127
imp 3692 1627
imp 5698 89
imp 5699 89
imp 1438 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 4730 5717
imp 5718 89
imp 5696 5719
imp 5720 89
imp 5721 89
imp 5691 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 2149
imp 5728 89
imp 5729 89
imp 1900 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
+ 553 51
+ 5739 247
= 231 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 5659
+ 5740 1
= 5746 51
imp 5747 89
all 5748
imp 5749 89
imp 5750 191
imp 5751 89
imp 5745 5752
imp 5753 89
= 269 590
imp 5755 89
all 5756
imp 5757 89
imp 5758 191
= 2264 112
imp 5760 89
all 5761
imp 5762 89
= 2269 553
imp 1250 2333
imp 5765 89
imp 5766 89
imp 5764 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5763 5781
imp 5782 89
imp 5759 5783
imp 5784 89
imp 5785 2149
imp 5786 89
imp 5787 89
imp 1900 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5754 5796
imp 5738 5797
+ 4382 1001
= 231 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 5678
+ 5799 1
= 5805 51
imp 5806 89
all 5807
imp 5808 89
imp 5809 191
imp 5810 89
imp 5804 5811
imp 5812 89
imp 5813 3047
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 2356
imp 5819 89
imp 5820 89
imp 1621 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 2848 89
all 5830
imp 5831 89
imp 5832 5741
+ 2847 1
= 5834 51
imp 5835 89
all 5836
imp 5837 89
imp 5838 191
imp 5839 89
imp 5833 5840
imp 5841 89
= 269 968
imp 5843 89
all 5844
imp 5845 89
imp 5846 191
= 3345 112
imp 5848 89
all 5849
imp 5850 89
= 5094 553
imp 1250 5134
imp 5853 89
imp 5854 89
imp 5852 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5851 5869
imp 5870 89
imp 5847 5871
imp 5872 89
imp 5873 2356
imp 5874 89
imp 5875 89
imp 1621 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5842 5884
imp 5829 5885
all 5886
imp 4536 89
all 5888
imp 5889 89
+ 4382 247
= 231 5891
imp 5890 5892
+ 4535 1
= 5894 51
imp 5895 89
all 5896
imp 5897 89
imp 5898 191
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5902 2776
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 2356
imp 5908 89
imp 5909 89
imp 1145 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
+ 2840 112
= 231 5919
imp 5920 89
all 5921
imp 5922 89
+ 2846 17
= 231 5924
imp 5923 5925
+ 5919 1
= 5927 51
imp 5928 89
all 5929
imp 5930 89
imp 5931 191
imp 5932 89
imp 5926 5933
imp 5934 89
imp 5935 2833
imp 5918 5936
all 5937
all 5938
spec 2838 4645 3194
spec 5939 112 5940
spec 5887 5 5941
spec 5798 1072 5942
mp 2874 5943 3194
imp 5659 5754
= 8 5740
= 25 2847
imp 5947 89
all 5948
imp 5949 89
imp 5950 5946
= 5834 17
imp 5952 89
all 5953
imp 5954 89
imp 5955 191
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5946 5959
all 5960
spec 2416 5664 3194
spec 5961 51 5962
spec 5945 1072 5963
+ 51 1769
= 5965 1
+ 51 4882
= 1 5658
= 5658 1
+ 2923 112
+ 3478 127
= 5971 1
= 5965 231
refl 5663
law 5974
subst 5973 1072 4882 5623 5975
spec 4766 112 4772
subst 5972 5663 5967 5976 5977
+ 1 127
= 5658 5979
refl 5664
law 5981
subst 5980 4645 2923 4659 5982
subst 5969 5970 5967 5978 5983
subst 5968 5664 5967 5984 5982
subst 5966 5967 5664 5985 5976
mp 5665 5964 5986
mp 5676 5944 5987
mp 4877 5657 5988
mp 2910 5989 3194
intro 5990
intro 5991
intro 5992
gen 5993
gen 5994
gen 5995
gen 5996
gen 5997
mp 2918 4799 5998
intro 5999
imp 1179 89
all 6001
spec 1068 17 3194
= 246 553
imp 6004 89
all 6005
imp 6006 89
imp 6007 191
= 1284 127
imp 6009 89
all 6010
imp 6011 89
= 1289 590
imp 1876 2126
imp 6014 89
imp 6015 89
imp 6013 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6012 6030
imp 6031 89
imp 6008 6032
imp 6033 89
imp 6034 2149
imp 6035 89
imp 6036 89
imp 1274 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 2781 89
all 6046
= 231 2665
imp 6048 89
all 6049
imp 6050 89
+ 590 17
= 231 6052
imp 6051 6053
+ 2665 1
= 6055 51
imp 6056 89
all 6057
imp 6058 89
imp 6059 191
imp 6060 89
imp 6054 6061
imp 6062 89
imp 6063 2457
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
spec 2466 127 3194
spec 6071 112 6072
= 1082 590
imp 6074 89
all 6075
imp 6076 89
imp 6077 191
= 2264 247
imp 6079 89
all 6080
imp 6081 89
= 2269 968
imp 1586 2333
imp 6084 89
imp 6085 89
imp 6083 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6082 6100
imp 6101 89
imp 6078 6102
imp 6103 89
imp 6104 4305
imp 6105 89
imp 6106 89
imp 1900 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
= 127 70
imp 6116 89
imp 6034 6117
imp 6118 89
imp 6119 89
imp 1110 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
spec 6113 5 3194
spec 6123 1 3194
mp 1145 3194 3194
= 3342 1769
imp 2649 6129
imp 2655 303
imp 6131 89
imp 6130 6132
imp 6133 89
imp 2597 303
imp 2330 2506
imp 6136 89
imp 6137 89
imp 1438 6138
imp 6139 89
imp 6140 89
imp 2603 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 2602 6155
imp 6156 89
imp 6135 6157
imp 6158 89
imp 6159 89
imp 2593 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 2741 2775
imp 6165 6166
imp 3477 2578
imp 3485 191
imp 6169 89
imp 6168 6170
imp 6171 89
imp 5695 303
imp 3692 2506
imp 6174 89
imp 6175 89
imp 1438 6176
imp 6177 89
imp 6178 89
imp 5697 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 4730 6193
imp 6194 89
imp 6173 6195
imp 6196 89
imp 6197 89
imp 6172 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 2593 2627
imp 6203 6204
all 6205
+ 1074 127
= 231 6207
imp 6208 89
all 6209
imp 6210 89
= 231 1289
imp 6211 6212
+ 6207 1
= 6214 51
imp 6215 89
all 6216
imp 6217 89
imp 6218 191
imp 6219 89
imp 6213 6220
imp 6221 89
imp 6222 2531
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6212 89
all 6228
imp 6229 89
+ 968 17
= 231 6231
imp 6230 6232
+ 1289 1
= 6234 51
imp 6235 89
all 6236
imp 6237 89
imp 6238 191
imp 6239 89
imp 6233 6240
imp 6241 89
imp 6242 2456
imp 6227 6243
all 6244
all 6245
spec 2541 247 3194
spec 6246 127 6247
spec 6206 1 6248
spec 6167 17 6249
mp 2781 6250 3194
mp 6134 6251 3194
mp 2822 3194 6252
imp 6172 5722
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 4305
imp 6259 89
imp 6260 89
imp 1900 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
= 553 59
imp 6270 89
imp 3052 6271
imp 6272 89
imp 6273 89
imp 1621 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 2633 6116
imp 1110 6283
imp 6282 6284
imp 6258 4304
imp 1900 6286
imp 3337 6287
all 6288
imp 3461 2149
imp 6290 89
imp 6291 89
imp 1364 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 3052 2210
imp 1621 6301
imp 6300 6302
all 6303
all 6304
+ 1299 590
= 231 6306
imp 6307 89
all 6308
imp 6309 89
+ 1336 553
= 231 6311
imp 6310 6312
+ 6306 1
= 6314 51
imp 6315 89
all 6316
imp 6317 89
imp 6318 191
imp 6319 89
imp 6313 6320
imp 6321 89
imp 6322 2628
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 2149
imp 6328 89
imp 6329 89
imp 1274 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
+ 1215 247
= 231 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 6208
+ 6339 1
= 6345 51
imp 6346 89
all 6347
imp 6348 89
imp 6349 191
imp 6350 89
imp 6344 6351
imp 6352 89
imp 6353 2715
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 2210
imp 2184 6359
imp 6338 6360
all 6361
all 6362
all 6363
spec 2727 247 3194
spec 6364 127 6365
spec 6305 112 6366
spec 6289 5 6367
spec 6285 1 6368
mp 6269 6369 3194
mp 1145 6370 3194
mp 2781 6371 3194
mp 2355 6253 6372
intro 6373
mp 2824 6128 6374
intro 6375
mp 2827 6127 6376
intro 6377
mp 6125 6126 6378
intro 6379
mp 6115 3194 6380
intro 6381
gen 6382
mp 6047 6073 6383
intro 6384
dne 6385
mp 6045 3194 6386
intro 6387
gen 6388
mp 6002 6003 6389
intro 6390
dne 6391
intro 6392
intro 6393
gen 6394
gen 6395
gen 6396
gen 6397
mp 2839 6000 6398
intro 6399
= 112 69
= 127 314
= 247 1
= 64 274
= 1 17
= 269 1225
imp 6406 89
all 6407
imp 6408 89
+ 1230 112
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 1222 6418
imp 6419 89
imp 6420 89
imp 470 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 291
imp 1250 6430
= 269 1596
imp 6432 89
all 6433
imp 6434 89
+ 1601 112
= 17 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
imp 6443 89
imp 1593 6444
imp 6445 89
imp 6446 89
imp 470 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 104
imp 1621 6456
all 6457
spec 1525 247 3194
spec 6458 5 6459
spec 6431 112 6460
mp 1274 6461 3194
mp 4930 6462 3194
refl 5
law 6464
subst 6405 5 112 6463 6465
* 127 1
= 6467 274
= 1 5
imp 2597 2229
* 59 590
= 6471 17
imp 6472 89
imp 1179 6473
imp 6474 89
imp 6475 89
imp 2330 6476
imp 6477 89
imp 6478 89
imp 1438 6479
imp 6480 89
imp 6481 89
imp 2603 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 2602 6496
imp 6497 89
imp 6470 6498
imp 6499 89
imp 6500 89
imp 2593 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6258 104
imp 6203 6507
imp 2978 303
imp 3022 2506
imp 6510 89
imp 6511 89
imp 1438 6512
imp 6513 89
imp 6514 89
imp 2986 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 2984 6529
imp 6530 89
imp 6509 6531
imp 6532 89
imp 6533 89
imp 2974 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 3052 104
imp 6539 6540
all 6541
+ 1215 127
= 231 6543
imp 6544 89
all 6545
imp 6546 89
= 231 2269
imp 6547 6548
+ 6543 1
= 6550 51
imp 6551 89
all 6552
imp 6553 89
imp 6554 191
imp 6555 89
imp 6549 6556
imp 6557 89
imp 6558 2531
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6558 2565
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 104
imp 6563 6569
all 6570
all 6571
spec 2575 553 3194
spec 6572 247 6573
spec 6542 1 6574
spec 6508 17 6575
mp 2633 6576 3194
mp 6506 6577 3194
refl 1
law 6579
subst 6469 1 17 6578 6580
refl 314
law 6582
subst 6468 17 1 6581 6583
subst 6404 112 5 6466 6584
subst 6403 59 314 6585 3194
intro 6586
mp 2148 3194 3194
intro 6588
intro 6589
mp 2634 3194 6590
intro 6591
dne 6592
mp 2148 6587 6593
intro 6594
mp 2633 3194 3194
intro 6596
intro 6597
mp 2634 3194 6598
intro 6599
dne 6600
mp 2633 6595 6601
intro 6602
mp 2635 3194 3194
intro 6604
intro 6605
mp 2637 3194 6606
intro 6607
dne 6608
mp 2635 6603 6609
intro 6610
mp 1274 3194 3194
intro 6612
intro 6613
mp 2637 3194 6614
intro 6615
dne 6616
mp 1274 6611 6617
intro 6618
mp 2638 6619 3194
mp 6402 3194 6620
intro 6621
gen 6622
mp 2640 3194 6623
intro 6624
dne 6625
mp 6401 3194 6626
intro 6627
gen 6628
mp 2643 3194 6629
intro 6630
dne 6631
intro 6632
intro 6633
intro 6634
gen 6635
gen 6636
gen 6637
gen 6638
gen 6639
mp 2728 6400 6640
intro 6641
imp 884 2229
= 2219 17
imp 6644 89
all 6645
imp 6646 89
= 2665 247
imp 2690 6476
imp 6649 89
imp 6650 89
imp 1110 6651
imp 6652 89
imp 6653 89
imp 6648 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6647 6668
imp 6669 89
imp 6643 6670
imp 6671 89
imp 884 191
imp 1110 2801
imp 6674 89
imp 6675 89
imp 6648 6676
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
imp 6647 6690
imp 6691 89
imp 6673 6692
imp 6693 89
= 112 1
imp 6694 6695
imp 6672 6696
= 269 553
imp 6698 89
all 6699
imp 6700 89
imp 6701 304
= 1284 112
imp 6703 89
all 6704
imp 6705 89
= 1289 553
imp 1250 2754
imp 6708 89
imp 6709 89
imp 6707 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6706 6724
imp 6725 89
imp 6702 6726
imp 6727 89
imp 6701 191
imp 1250 2126
imp 6730 89
imp 6731 89
imp 6707 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6706 6746
imp 6747 89
imp 6729 6748
imp 6749 89
imp 6750 104
imp 6728 6751
all 6752
spec 1954 1 3194
spec 1953 112 6754
spec 6753 17 6755
spec 6697 5 6756
mp 2530 6757 3194
imp 283 303
imp 2690 2506
imp 6760 89
imp 6761 89
imp 1438 6762
imp 6763 89
imp 6764 89
imp 2666 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 2664 6779
imp 6780 89
imp 6759 6781
imp 6782 89
imp 6783 89
imp 2659 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 2745 2229
imp 1364 6476
imp 6791 89
imp 6792 89
imp 1438 6793
imp 6794 89
imp 6795 89
imp 2751 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 2750 6810
imp 6811 89
imp 6790 6812
imp 6813 89
imp 6814 89
imp 2741 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 2659 6783
imp 6820 6821
all 6167
+ 1001 127
= 231 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 6048
+ 6824 1
= 6830 51
imp 6831 89
all 6832
imp 6833 89
imp 6834 191
imp 6835 89
imp 6829 6836
imp 6837 89
imp 6838 2531
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6063 2456
imp 6843 6844
all 6845
all 6846
spec 2541 127 3194
spec 6847 112 6848
spec 6823 5 6849
spec 6822 1 6850
mp 6789 6851 3194
mp 2498 6852 3194
mp 2564 6758 6853
intro 6854
mp 2530 3194 3194
intro 6856
intro 6857
mp 2532 3194 6858
intro 6859
dne 6860
mp 2530 6855 6861
intro 6862
mp 2498 3194 3194
intro 6864
intro 6865
mp 2532 3194 6866
intro 6867
dne 6868
mp 2498 6863 6869
intro 6870
mp 2533 6871 3194
mp 37 3194 6872
intro 6873
gen 6874
mp 2535 3194 6875
intro 6876
dne 6877
intro 6878
intro 6879
gen 6880
gen 6881
gen 6882
gen 6883
mp 2576 6642 6884
intro 6885
= 169 127
imp 6887 89
all 6888
imp 6889 89
imp 6890 303
= 128 17
imp 6892 89
all 6893
imp 6894 89
= 1550 247
imp 1110 2509
imp 6897 89
imp 6898 89
imp 6896 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6895 6913
imp 6914 89
imp 6891 6915
imp 6916 89
imp 283 2229
imp 1438 6651
imp 6919 89
imp 6920 89
imp 2666 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 2664 6935
imp 6936 89
imp 6918 6937
imp 6938 89
= 3064 1072
imp 2488 6940
imp 2494 304
imp 6942 89
imp 6941 6943
imp 6944 89
= 3064 1769
imp 2649 6946
imp 2655 304
imp 6948 89
imp 6947 6949
imp 6950 89
imp 2659 104
imp 6951 6952
imp 2741 104
imp 3070 6954
all 6955
= 113 2577
imp 6957 89
all 6958
imp 6959 89
= 18 2582
imp 6960 6961
= 2585 112
imp 6963 89
all 6964
imp 6965 89
imp 6966 304
imp 6967 89
imp 6962 6968
imp 6969 89
imp 6960 5637
imp 6966 191
imp 6972 89
imp 6971 6973
imp 6974 89
imp 6975 104
imp 6970 6976
all 6977
all 6978
spec 2483 1072 3194
spec 6979 51 6980
spec 6956 1 6981
spec 6953 5 6982
mp 2498 6983 3194
mp 6945 6984 3194
subst 6939 1 5 6985 3194
intro 6986
mp 2530 6987 6861
intro 6988
mp 2498 6989 6869
intro 6990
mp 2533 6991 3194
mp 6917 3194 6992
intro 6993
gen 6994
mp 2535 3194 6995
intro 6996
dne 6997
intro 6998
intro 6999
gen 7000
gen 7001
gen 7002
gen 7003
mp 2542 6886 7004
intro 7005
imp 132 89
= 18 25
+ 1 112
= 7009 13
imp 7010 290
all 7011
spec 46 5 3194
spec 7012 1 7013
spec 44 17 7014
= 2422 1
= 1 135
mp 2474 3194 3194
intro 7018
intro 7019
mp 2477 3194 7020
intro 7021
dne 7022
imp 2664 89
= 8 247
imp 7025 89
all 7026
imp 7027 89
imp 7024 7028
spec 206 112 3194
spec 7029 17 7030
mp 7007 7031 3194
mp 1850 7023 7032
refl 25
law 7034
subst 7017 25 112 7033 7035
mp 2469 3194 3194
intro 7037
intro 7038
mp 2472 3194 7039
intro 7040
dne 7041
mp 1850 7042 7032
subst 7016 112 25 7036 7043
mp 7008 7015 7044
mp 104 3194 7045
intro 7046
mp 2475 3194 3194
intro 7048
intro 7049
mp 2477 3194 7050
intro 7051
dne 7052
mp 132 7053 3194
subst 6469 1 0 7054 6580
mp 2470 3194 3194
intro 7056
intro 7057
mp 2472 3194 7058
intro 7059
dne 7060
mp 132 7061 3194
subst 291 0 1 7055 7062
mp 104 3194 7063
intro 7064
mp 7007 7047 7065
intro 7066
dne 7067
intro 7068
intro 7069
gen 7070
gen 7071
gen 7072
gen 7073
mp 2484 7006 7074
intro 7075
imp 2423 89
all 7077
imp 7078 89
= 231 18
imp 7079 7080
+ 2422 1
= 7082 51
imp 7083 89
all 7084
imp 7085 89
imp 7086 191
imp 7087 89
imp 7081 7088
imp 7089 89
imp 7090 89
all 7091
= 25 1072
imp 7093 89
all 7094
imp 7095 89
= 8 2422
imp 7096 7097
= 2425 17
imp 7099 89
all 7100
imp 7101 89
imp 7102 191
imp 7103 89
imp 7098 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
spec 2412 8 3194
spec 7109 51 7110
imp 2570 89
all 7112
imp 7113 89
imp 1018 191
= 1851 247
imp 1110 1928
imp 7117 89
imp 7118 89
imp 7116 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 117 7133
imp 7134 89
imp 7115 7135
imp 7136 89
imp 7137 89
all 7138
spec 2121 1 3194
spec 2120 5 7140
imp 2720 89
all 7142
imp 7143 89
spec 7142 1 3194
= 3064 2422
imp 2421 7146
imp 2429 304
imp 7148 89
imp 7147 7149
imp 7150 89
imp 7151 7138
imp 7152 89
spec 2568 5 3194
mp 7151 3194 3194
mp 7137 7155 3194
intro 7156
mp 7153 7154 7157
intro 7158
mp 2570 7145 7159
intro 7160
mp 7144 3194 7161
intro 7162
gen 7163
mp 7139 7141 7164
intro 7165
dne 7166
mp 7114 3194 7167
intro 7168
gen 7169
mp 7092 7111 7170
intro 7171
dne 7172
gen 7173
gen 7174
mp 2467 7076 7175
intro 7176
imp 2478 89
all 7178
= 25 247
imp 7180 89
all 7181
imp 7182 89
imp 7183 761
imp 6647 191
imp 7185 89
imp 7184 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
spec 2412 17 3194
spec 7191 5 7192
imp 1549 1847
= 2219 127
imp 7195 89
all 7196
imp 7197 89
imp 7198 191
imp 7199 89
imp 7194 7200
imp 7201 89
= 25 18
= 13 42
= 5 17
imp 7204 7205
spec 46 1 3194
spec 45 5 7207
spec 7206 17 7208
= 135 1
= 1 2422
refl 18
law 7212
subst 7211 18 112 3194 7213
spec 1848 5 3194
mp 2468 7215 3194
intro 7216
mp 1850 7023 7217
subst 7210 112 18 7214 7218
mp 7203 7209 7219
subst 7202 1 5 7220 3194
mp 2473 3194 7221
intro 7222
gen 7223
mp 7179 7193 7224
intro 7225
dne 7226
intro 7227
gen 7228
gen 7229
gen 7230
mp 2417 7177 7231
intro 7232
imp 730 722
spec 206 5 3194
spec 7234 1 7235
mp 200 7236 3194
imp 7179 89
spec 7178 1 3194
intro 3194
mp 2404 3194 7240
mp 117 3194 3194
intro 7242
dne 7243
intro 7244
mp 2405 7241 7245
intro 7246
mp 2408 7239 7247
intro 7248
mp 7238 3194 7249
intro 7250
gen 7251
mp 203 7237 7252
intro 7253
dne 7254
mp 2411 3194 7255
intro 7256
+ 1 0
= 7258 5
imp 204 7259
imp 108 1070
imp 7261 89
imp 7260 7262
imp 7263 89
spec 2409 0 3194
+ 5 0
= 7266 1
spec 214 1 3194
spec 213 5 7268
mp 204 7269 3194
mp 108 7270 3194
add0 1
law 7272
subst 7267 1 5 7271 7273
intro 7274
mp 7260 3194 7275
refl 0
law 7277
intro 7278
mp 7261 7276 7279
intro 7280
mp 7264 7265 7281
intro 7282
mp 2411 3194 7283
intro 7284
mp 200 7257 7285
intro 7286
dne 7287
gen 7288
gen 7289
mp 2413 7233 7290
intro 7291
imp 2391 89
all 7293
spec 1068 127 3194
= 314 5
imp 2354 89
all 7297
+ 1223 1
= 7299 17
imp 7300 89
all 7301
imp 7302 89
imp 7303 191
= 25 1001
imp 7305 89
all 7306
imp 7307 89
= 1213 1336
= 1082 2997
imp 7310 89
all 7311
imp 7312 89
+ 3002 247
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 89
imp 2994 7322
imp 7323 89
imp 7324 89
imp 470 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 1815
imp 7334 89
imp 7335 89
imp 7309 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7308 7350
imp 7351 89
imp 7304 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
spec 2121 553 3194
spec 7357 247 7358
= 274 17
* 247 127
= 7361 1
* 5 127
* 7363 1
= 2645 590
= 7299 968
imp 7366 89
all 7367
imp 7368 89
imp 7369 304
= 3345 1001
imp 7371 89
all 7372
imp 7373 89
= 5094 1336
imp 7333 5700
imp 7376 89
imp 7377 89
imp 7375 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7374 7392
imp 7393 89
imp 7370 7394
imp 7395 89
= 2582 968
= 2934 1561
imp 7398 89
all 7399
imp 7400 89
+ 1566 553
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 7409 89
imp 1558 7410
imp 7411 89
imp 7412 89
imp 470 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
* 70 5
= 7422 112
imp 6429 7423
imp 1876 7424
imp 7421 7425
imp 7397 7426
imp 7396 7427
+ 1594 1
= 7429 1001
imp 7430 89
all 7431
imp 7432 89
imp 7433 303
= 2980 1074
imp 7435 89
all 7436
imp 7437 89
= 2985 1299
= 1082 3269
imp 7440 89
all 7441
imp 7442 89
+ 3274 247
= 17 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 7451 89
imp 3266 7452
imp 7453 89
imp 7454 89
imp 470 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 6512
imp 7464 89
imp 7465 89
imp 7439 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7438 7480
imp 7481 89
imp 7434 7482
imp 7483 89
= 2577 1001
= 1277 1339
imp 7486 89
all 7487
imp 7488 89
+ 1344 590
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7497 89
imp 1335 7498
imp 7499 89
imp 7500 89
imp 470 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
* 59 17
= 7510 127
imp 6455 7511
imp 2690 7512
imp 7509 7513
imp 7485 7514
imp 7484 7515
all 7516
+ 1559 1
= 7518 1074
imp 7519 89
all 7520
imp 7521 89
imp 7522 2229
= 3252 1215
imp 7524 89
all 7525
imp 7526 89
= 3257 1328
= 1082 3406
imp 7529 89
all 7530
imp 7531 89
+ 3411 247
= 17 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
imp 7540 89
imp 3403 7541
imp 7542 89
imp 7543 89
imp 470 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 3294 6476
imp 7553 89
imp 7554 89
imp 7552 7555
imp 7556 89
imp 7557 89
imp 7528 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7527 7572
imp 7573 89
imp 7523 7574
imp 7575 89
= 2875 1074
= 269 1561
imp 7578 89
all 7579
imp 7580 89
+ 1566 112
= 17 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
imp 7589 89
imp 1558 7590
imp 7591 89
imp 7592 89
imp 470 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
* 59 112
= 7602 17
imp 7601 7603
imp 1364 7604
imp 1327 7605
imp 7577 7606
imp 7576 7607
all 7608
all 7609
+ 1337 1
= 7611 1215
imp 7612 89
all 7613
imp 7614 89
imp 7615 1282
= 3389 1336
imp 7617 89
all 7618
imp 7619 89
= 3394 1291
= 1082 3548
imp 7622 89
all 7623
imp 7624 89
+ 3553 247
= 17 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
imp 7633 89
imp 3545 7634
imp 7635 89
imp 7636 89
imp 470 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 3431 1370
imp 7646 89
imp 7647 89
imp 7645 7648
imp 7649 89
imp 7650 89
imp 7621 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7620 7665
imp 7666 89
imp 7616 7667
imp 7668 89
imp 2330 1527
imp 2306 7670
imp 2270 7671
imp 7669 7672
all 7673
all 7674
all 7675
+ 1300 1
= 7677 1336
imp 7678 89
all 7679
imp 7680 89
imp 7681 1282
= 3531 1299
imp 7683 89
all 7684
imp 7685 89
= 3536 2271
= 1082 3730
imp 7688 89
all 7689
imp 7690 89
+ 3735 247
= 17 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7691 7697
imp 7698 89
imp 7699 89
imp 3727 7700
imp 7701 89
imp 7702 89
imp 470 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 3573 1370
imp 7712 89
imp 7713 89
imp 7711 7714
imp 7715 89
imp 7716 89
imp 7687 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7686 7731
imp 7732 89
imp 7682 7733
imp 7734 89
imp 3692 1527
imp 7333 7736
imp 7375 7737
imp 7735 7738
all 7739
all 7740
all 7741
all 7742
+ 2279 1
= 7744 553
imp 7745 89
all 7746
imp 7747 89
imp 7748 1282
= 1284 1328
imp 7750 89
all 7751
imp 7752 89
= 1289 2987
= 1082 3888
imp 7755 89
all 7756
imp 7757 89
+ 3893 247
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
imp 7766 89
imp 3885 7767
imp 7768 89
imp 7769 89
imp 470 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 1373
imp 7779 89
imp 7780 89
imp 7754 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7753 7795
imp 7796 89
imp 7749 7797
imp 7798 89
= 1213 1299
imp 7463 1528
imp 7800 7801
imp 7799 7802
all 7803
all 7804
all 7805
all 7806
all 7807
spec 1537 590 3194
spec 7808 553 7809
spec 7743 1 7810
spec 7676 247 7811
spec 7610 17 7812
spec 7517 5 7813
spec 7428 127 7814
mp 2354 7815 3194
imp 2268 7365
= 3345 590
imp 7818 89
all 7819
imp 7820 89
imp 7821 3097
imp 7822 89
imp 7817 7823
mp 7817 3194 3194
intro 7825
intro 7826
mp 7824 3194 7827
intro 7828
dne 7829
mp 2268 7830 3194
mp 7365 7816 7831
mp 1876 7832 3194
mp 1900 7833 3194
mp 3668 7834 3194
* 247 1
* 17 247
* 7837 5
= 7836 7838
= 1 127
imp 7433 191
imp 7463 5269
imp 7842 89
imp 7843 89
imp 7439 7844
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
imp 7855 89
all 7856
imp 7857 89
imp 7438 7858
imp 7859 89
imp 7841 7860
imp 7861 89
imp 7862 4305
imp 7863 89
imp 7864 89
imp 2690 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7522 191
imp 7552 5403
imp 7875 89
imp 7876 89
imp 7528 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7527 7891
imp 7892 89
imp 7874 7893
imp 7894 89
imp 7895 6271
imp 7896 89
imp 7897 89
imp 1364 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7369 191
imp 7333 5134
imp 7908 89
imp 7909 89
imp 7375 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7374 7924
imp 7925 89
imp 7907 7926
imp 7927 89
imp 7928 6116
imp 1876 7929
imp 7906 7930
imp 7615 191
imp 3431 1701
imp 7933 89
imp 7934 89
imp 7645 7935
imp 7936 89
imp 7937 89
imp 7621 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7620 7952
imp 7953 89
imp 7932 7954
imp 7955 89
imp 7956 3326
imp 7957 89
imp 7958 89
imp 2330 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7862 4304
imp 2690 7968
imp 7967 7969
all 7970
imp 7681 191
imp 3573 1701
imp 7973 89
imp 7974 89
imp 7711 7975
imp 7976 89
imp 7977 89
imp 7687 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7686 7992
imp 7993 89
imp 7972 7994
imp 7995 89
imp 7996 2149
imp 7997 89
imp 7998 89
imp 3692 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 7895 2210
imp 1364 8008
imp 8007 8009
all 8010
all 8011
imp 7748 191
imp 7778 2126
imp 8014 89
imp 8015 89
imp 7754 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 7753 8030
imp 8031 89
imp 8013 8032
imp 8033 89
imp 8034 2149
imp 8035 89
imp 8036 89
imp 1274 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
= 7611 127
imp 8046 89
all 8047
imp 8048 89
imp 8049 191
= 128 1336
imp 8051 89
all 8052
imp 8053 89
= 1550 1291
imp 7645 2188
imp 8056 89
imp 8057 89
imp 8055 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8054 8072
imp 8073 89
imp 8050 8074
imp 8075 89
imp 8076 2210
imp 2184 8077
imp 8045 8078
all 8079
all 8080
all 8081
spec 2217 590 3194
spec 8082 553 8083
spec 8012 112 8084
spec 7971 5 8085
spec 7931 1 8086
mp 7873 8087 3194
mp 1900 8088 3194
mp 2354 8089 3194
refl 112
law 8091
subst 7840 112 59 8090 8092
* 247 69
= 8094 1
* 1 7363
= 1 7838
= 7838 1
* 1 127
* 5 8099
* 17 3199
= 8101 1
* 64 127
* 5 17
* 8104 1
* 5 70
= 8105 8106
spec 86 1 3194
spec 85 5 8108
spec 8107 127 8109
* 69 247
* 1 247
= 8111 8112
* 1 17
= 70 8114
spec 66 5 3194
spec 8115 1 8116
refl 1275
law 8118
subst 8113 59 64 8117 8119
= 1 8111
* 148 1
* 112 59
= 8122 8123
all 8124
spec 86 5 3194
spec 8125 1 8126
spec 84 127 8127
subst 8121 1275 8100 8128 8119
subst 8102 1275 8103 8120 8129
subst 8102 8103 8096 8110 8130
* 5 6467
* 17 4450
= 8133 70
= 7836 8112
spec 66 127 3194
spec 8135 1 8136
refl 8132
law 8138
subst 8134 6467 8099 8137 8139
* 7837 1
* 17 7836
= 8141 8142
spec 8125 127 8126
spec 8143 1 8144
subst 8098 8132 8100 8140 8145
subst 8098 8100 8096 8131 8146
refl 7364
law 8148
subst 8097 7364 8096 8147 8149
* 127 64
* 247 8104
= 8152 1
* 1 284
* 247 17
* 5 8155
= 8156 59
spec 8135 5 8136
refl 8154
law 8159
subst 8157 284 7363 8158 8160
* 8099 5
* 3199 1
* 5 7836
= 8163 8164
spec 85 127 8108
spec 8165 5 8166
* 6467 5
* 4450 17
= 8169 8114
refl 8168
law 8171
subst 8170 6467 8099 8137 8172
= 1 8169
* 4450 1
* 247 59
= 8175 8176
* 553 5
* 8178 1
* 553 59
= 8179 8180
all 8181
spec 86 127 3194
spec 8182 1 8183
spec 8177 5 8184
subst 8174 8168 8151 8185 8172
subst 8153 8168 8162 8173 8186
subst 8153 8162 8154 8167 8187
subst 8153 8154 8096 8161 8188
= 8094 7836
* 127 59
refl 8191
law 8192
subst 8190 59 64 8117 8193
subst 8095 8151 8096 8189 8194
subst 8095 8096 7364 8150 8195
subst 7839 59 112 8093 8196
subst 7362 7364 17 7835 8197
mp 7360 3194 8198
intro 8199
gen 8200
mp 7298 7359 8201
intro 8202
dne 8203
mp 7296 3194 8204
intro 8205
gen 8206
mp 7294 7295 8207
intro 8208
dne 8209
intro 8210
intro 8211
intro 8212
intro 8213
intro 8214
gen 8215
gen 8216
gen 8217
gen 8218
gen 8219
gen 8220
mp 2403 7292 8221
intro 8222
imp 1281 303
imp 1364 2506
imp 8225 89
imp 8226 89
imp 1327 8227
imp 8228 89
imp 8229 89
imp 1290 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 1288 8244
imp 8245 89
imp 8224 8246
imp 8247 89
imp 2262 304
imp 2306 2606
imp 8250 89
imp 8251 89
imp 2270 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 2268 8266
imp 8267 89
imp 8249 8268
imp 8269 89
imp 2354 104
imp 8270 8271
imp 7928 104
imp 7396 8273
all 8274
= 7429 112
imp 8276 89
all 8277
imp 8278 89
imp 8279 304
= 113 1074
imp 8281 89
all 8282
imp 8283 89
= 1851 1299
imp 7463 1903
imp 8286 89
imp 8287 89
imp 8285 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8284 8302
imp 8303 89
imp 8280 8304
imp 8305 89
imp 8279 191
imp 7463 1928
imp 8308 89
imp 8309 89
imp 8285 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8284 8324
imp 8325 89
imp 8307 8326
imp 8327 89
imp 8328 104
imp 8306 8329
all 8330
all 8331
spec 1954 553 3194
spec 8332 247 8333
spec 8275 1 8334
spec 8272 17 8335
mp 2147 8336 3194
mp 8248 8337 3194
subst 6469 1 17 8338 6580
subst 6468 17 1 8339 6583
subst 6404 112 5 6466 8340
subst 6403 59 314 8341 3194
intro 8342
mp 2150 3194 6590
intro 8344
dne 8345
mp 2148 8343 8346
intro 8347
mp 2147 3194 3194
intro 8349
intro 8350
mp 2150 3194 8351
intro 8352
dne 8353
mp 2147 8348 8354
intro 8355
mp 2151 3194 3194
intro 8357
intro 8358
mp 2153 3194 8359
intro 8360
dne 8361
mp 2151 8356 8362
intro 8363
mp 2153 3194 6614
intro 8365
dne 8366
mp 1274 8364 8367
intro 8368
mp 2154 8369 3194
mp 6402 3194 8370
intro 8371
gen 8372
mp 2156 3194 8373
intro 8374
dne 8375
mp 6401 3194 8376
intro 8377
gen 8378
mp 2159 3194 8379
intro 8380
dne 8381
intro 8382
intro 8383
intro 8384
gen 8385
gen 8386
gen 8387
gen 8388
gen 8389
mp 2218 8223 8390
intro 8391
s 268
+ 8393 1
= 8394 17
imp 8395 89
all 8396
imp 8397 89
imp 8398 191
= 25 268
imp 8400 89
all 8401
imp 8402 89
= 1213 554
= 1082 2003
imp 8405 89
all 8406
imp 8407 89
+ 2008 247
= 17 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 8416 89
imp 2000 8417
imp 8418 89
imp 8419 89
imp 470 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 1815
imp 8429 89
imp 8430 89
imp 8404 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8403 8445
imp 8446 89
imp 8399 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
all 8452
imp 2121 8453
all 8454
imp 639 191
= 25 0
imp 8457 89
all 8458
imp 8459 89
= 1213 0
= 1082 457
imp 8462 89
all 8463
imp 8464 89
+ 462 247
= 17 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8465 8471
imp 8472 89
imp 8473 89
imp 497 8474
imp 8475 89
imp 8476 89
imp 470 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 1815
imp 8486 89
imp 8487 89
imp 8461 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8460 8502
imp 8503 89
imp 8456 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
all 8509
ind 2121
imp 235 1070
imp 216 89
all 8513
imp 8514 89
imp 8485 1188
imp 8516 89
imp 8517 89
imp 5672 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8515 8532
imp 8533 89
imp 8512 8534
imp 8535 89
spec 8507 0 3194
imp 235 8536
spec 1211 0 3194
spec 8538 1 8539
= 0 1
imp 8541 89
imp 8542 235
imp 97 8543
spec 210 0 3194
spec 8544 1 8545
spec 97 1 3194
mp 97 8546 8547
subst 191 0 1 3194 7278
mp 191 3194 8549
intro 8550
mp 8542 8548 8551
mp 235 8540 8552
mp 8536 8537 8553
intro 8554
mp 8509 3194 8555
intro 8556
imp 235 1411
imp 8485 1960
imp 8559 89
imp 8560 89
imp 5672 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8515 8575
imp 8576 89
imp 8558 8577
imp 8578 89
spec 8507 51 3194
subst 6469 1 0 3194 6580
spec 1492 0 3194
subst 8579 0 1 8581 8582
mp 8579 8580 8583
intro 8584
mp 8509 3194 8585
intro 8586
mp 192 8557 8587
intro 8588
dne 8589
gen 8590
mp 8510 8511 8591
spec 198 1 3194
mp 192 8593 3194
= 2053 112
imp 8595 89
all 8596
imp 8597 89
imp 8598 191
= 113 245
imp 8600 89
all 8601
imp 8602 89
= 1851 1118
imp 2087 1928
imp 8605 89
imp 8606 89
imp 8604 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8603 8621
imp 8622 89
imp 8599 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
= 246 17
imp 8629 89
all 8630
imp 8631 89
imp 8632 191
= 25 127
imp 8634 89
all 8635
imp 8636 89
= 1213 590
imp 1876 1815
imp 8639 89
imp 8640 89
imp 8638 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8637 8655
imp 8656 89
imp 8633 8657
imp 8658 89
imp 8659 89
all 8660
= 1082 17
imp 8662 89
all 8663
imp 8664 89
imp 8665 191
= 1213 968
imp 1586 1815
imp 8668 89
imp 8669 89
imp 8667 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 7183 8684
imp 8685 89
imp 8666 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
spec 8691 1 3194
= 1727 127
imp 8693 89
all 8694
imp 8695 89
imp 8696 191
= 128 248
imp 8698 89
all 8699
imp 8700 89
= 1550 1083
imp 1768 2188
imp 8703 89
imp 8704 89
imp 8702 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8701 8719
imp 8720 89
imp 8697 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
= 1082 268
imp 8727 89
all 8728
imp 8729 89
imp 8730 191
= 1992 968
imp 1586 2031
imp 8733 89
imp 8734 89
imp 8732 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 273 8749
imp 8750 89
imp 8731 8751
imp 8752 89
imp 8753 89
all 8754
= 2934 17
imp 8756 89
all 8757
imp 8758 89
imp 8759 191
= 25 553
imp 8761 89
all 8762
imp 8763 89
= 1213 1001
= 1082 1339
imp 8766 89
all 8767
imp 8768 89
+ 1344 247
= 17 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8769 8775
imp 8776 89
imp 8777 89
imp 1335 8778
imp 8779 89
imp 8780 89
imp 470 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 1815
imp 8790 89
imp 8791 89
imp 8765 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8764 8806
imp 8807 89
imp 8760 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
spec 8813 6 3194
s 554
+ 8815 1
= 8816 247
imp 8817 89
all 8818
imp 8819 89
imp 8820 191
= 2219 554
imp 8822 89
all 8823
imp 8824 89
= 2665 1223
= 169 2279
imp 8827 89
all 8828
imp 8829 89
imp 8830 494
all 8831
all 8832
s 1337
* 8834 5
s 8835
= 1082 8836
imp 8837 89
all 8838
imp 8839 89
* 1 8836
+ 8841 247
= 17 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8840 8847
imp 8848 89
imp 8849 89
imp 8833 8850
imp 8851 89
imp 8852 89
imp 470 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 2801
imp 8862 89
imp 8863 89
imp 8826 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8825 8878
imp 8879 89
imp 8821 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8696 216
imp 1621 1775
imp 8887 89
imp 8888 89
imp 1768 8889
imp 8890 89
imp 8891 89
imp 8702 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8701 8906
imp 8907 89
imp 8886 8908
imp 8909 89
spec 8883 8 3194
= 8816 5
imp 8912 89
all 8913
imp 8914 89
= 18 0
imp 8915 8916
= 8 554
imp 8918 89
all 8919
imp 8920 89
= 1072 1223
* 59 2645
= 8923 17
imp 8924 89
imp 1179 8925
imp 8926 89
imp 8927 89
imp 1145 8928
imp 8929 89
imp 8930 89
imp 8861 8931
imp 8932 89
imp 8933 89
imp 8922 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8921 8948
imp 8949 89
imp 8917 8950
imp 8951 89
subst 7840 112 168 3194 8092
= 1082 112
imp 8954 89
all 8955
imp 8956 89
imp 8957 304
= 113 247
imp 8959 89
all 8960
imp 8961 89
= 1851 968
imp 1586 1903
imp 8964 89
imp 8965 89
imp 8963 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8962 8980
imp 8981 89
imp 8958 8982
imp 8983 89
= 2934 127
imp 8985 89
all 8986
imp 8987 89
imp 8988 303
= 128 553
imp 8990 89
all 8991
imp 8992 89
= 1550 1001
imp 8789 2509
imp 8995 89
imp 8996 89
imp 8994 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 8993 9011
imp 9012 89
imp 8989 9013
imp 9014 89
= 2934 245
imp 9016 89
all 9017
imp 9018 89
imp 9019 191
= 1661 1001
imp 8789 1704
imp 9022 89
imp 9023 89
imp 9021 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 6007 9038
imp 9039 89
imp 9020 9040
imp 9041 89
= 8816 245
imp 9043 89
all 9044
imp 9045 89
imp 9046 8457
= 246 554
imp 9048 89
all 9049
imp 9050 89
= 1661 1223
+ 553 127
* 59 9053
= 9054 17
imp 9055 89
imp 1179 9056
imp 9057 89
imp 9058 89
imp 1697 9059
imp 9060 89
imp 9061 89
imp 8861 9062
imp 9063 89
imp 9064 89
imp 9052 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9051 9079
imp 9080 89
imp 9047 9081
imp 9082 89
imp 9042 9083
imp 9015 9084
= 1277 247
imp 9086 89
all 9087
imp 9088 89
imp 9089 304
= 2219 590
imp 9091 89
all 9092
imp 9093 89
= 2665 1074
imp 1327 2693
imp 9096 89
imp 9097 89
imp 9095 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9094 9112
imp 9113 89
imp 9090 9114
imp 9115 89
= 1277 248
imp 9117 89
all 9118
imp 9119 89
imp 9120 191
+ 1083 112
= 9122 1074
= 246 1743
imp 9124 89
all 9125
imp 9126 89
+ 1748 127
= 17 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
imp 9135 89
imp 1740 9136
imp 9137 89
imp 9138 89
imp 470 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 1701
imp 9148 89
imp 9149 89
imp 1327 9150
imp 9151 89
imp 9152 89
imp 9123 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 6077 9167
imp 9168 89
imp 9121 9169
imp 9170 89
s 1118
+ 9172 1
= 9173 248
imp 9174 89
all 9175
imp 9176 89
imp 9177 216
= 1082 1118
imp 9179 89
all 9180
imp 9181 89
= 9122 1594
= 169 2995
imp 9184 89
all 9185
imp 9186 89
imp 9187 494
all 9188
all 9189
s 1300
* 9191 5
s 9192
= 1082 9193
imp 9194 89
all 9195
imp 9196 89
* 1 9193
+ 9198 247
= 17 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9197 9204
imp 9205 89
imp 9206 89
imp 9190 9207
imp 9208 89
imp 9209 89
imp 470 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9147 1775
imp 9219 89
imp 9220 89
imp 9218 9221
imp 9222 89
imp 9223 89
imp 9183 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9182 9238
imp 9239 89
imp 9178 9240
imp 9241 89
imp 9171 9242
imp 9116 9243
all 9244
= 2258 112
imp 9246 89
all 9247
imp 9248 89
imp 9249 304
= 113 968
imp 9251 89
all 9252
imp 9253 89
= 1851 1215
imp 2306 1903
imp 9256 89
imp 9257 89
imp 9255 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9254 9272
imp 9273 89
imp 9250 9274
imp 9275 89
= 2258 268
imp 9277 89
all 9278
imp 9279 89
imp 9280 191
= 1992 1215
imp 2306 2031
imp 9283 89
imp 9284 89
imp 9282 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 5846 9299
imp 9300 89
imp 9281 9301
imp 9302 89
s 1083
+ 9304 1
= 9305 268
imp 9306 89
all 9307
imp 9308 89
imp 9309 216
= 269 1083
imp 9311 89
all 9312
imp 9313 89
= 1992 1559
= 169 3267
imp 9316 89
all 9317
imp 9318 89
imp 9319 494
all 9320
all 9321
s 2279
* 9323 5
s 9324
= 1082 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 247
= 17 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
imp 9338 89
imp 9322 9339
imp 9340 89
imp 9341 89
imp 470 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 2090
imp 9351 89
imp 9352 89
imp 9315 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9314 9367
imp 9368 89
imp 9310 9369
imp 9370 89
imp 9303 9371
imp 9276 9372
all 9373
all 9374
spec 2116 127 3194
spec 9375 17 9376
spec 9245 5 9377
spec 9085 1 9378
mp 8984 9379 3194
mp 8753 9380 3194
subst 8952 168 112 8953 9381
mp 8910 8911 9382
intro 9383
mp 8885 3194 9384
intro 9385
gen 9386
mp 8755 8814 9387
intro 9388
dne 9389
mp 8726 3194 9390
intro 9391
gen 9392
mp 8661 8692 9393
intro 9394
dne 9395
mp 8628 3194 9396
intro 9397
gen 9398
mp 196 8594 9399
intro 9400
dne 9401
mp 8452 3194 9402
intro 9403
+ 478 1
= 9405 5
imp 9406 89
all 9407
imp 9408 89
imp 9409 1411
= 8 168
imp 9411 89
all 9412
imp 9413 89
= 1072 248
= 169 1594
imp 9416 89
all 9417
imp 9418 89
imp 9419 494
all 9420
all 9421
* 9304 5
s 9423
= 1082 9424
imp 9425 89
all 9426
imp 9427 89
* 1 9424
+ 9429 247
= 17 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9428 9435
imp 9436 89
imp 9437 89
imp 9422 9438
imp 9439 89
imp 9440 89
imp 470 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 1960
imp 9450 89
imp 9451 89
imp 9415 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9414 9466
imp 9467 89
imp 9410 9468
imp 9469 89
spec 8450 51 3194
= 8394 5
imp 9472 89
all 9473
imp 9474 89
imp 9475 1411
= 8 268
imp 9477 89
all 9478
imp 9479 89
= 1072 554
imp 8428 1960
imp 9482 89
imp 9483 89
imp 9481 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9480 9498
imp 9499 89
imp 9476 9500
imp 9501 89
spec 1492 6 3194
subst 9502 0 1 8581 9503
mp 9470 9471 9504
intro 9505
mp 8452 3194 9506
intro 9507
mp 192 9404 9508
intro 9509
dne 9510
gen 9511
intro 9512
gen 9513
mp 8455 8592 9514
mp 2122 8392 9515
intro 9516
imp 1845 89
= 112 17
imp 9519 89
= 17 112
imp 9521 89
imp 6695 89
= 246 5
imp 9524 89
all 9525
imp 9526 89
imp 9523 9527
imp 932 9528
spec 210 17 3194
spec 9529 112 9530
= 1082 5
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9536 7028
spec 1496 112 3194
spec 9537 17 9538
mp 9518 9539 3194
mp 1850 9531 9540
= 1 112
refl 17
law 9543
subst 9542 17 112 3194 9544
mp 9519 3194 9545
intro 9546
mp 9522 9541 9547
imp 1731 8916
imp 1697 8928
imp 9550 89
imp 9551 89
imp 1768 9552
imp 9553 89
imp 9554 89
imp 1733 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 252 9569
imp 9570 89
imp 9549 9571
imp 9572 89
imp 1655 304
imp 1697 1627
imp 9575 89
imp 9576 89
imp 1586 9577
imp 9578 89
imp 9579 89
imp 1662 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 1660 9594
imp 9595 89
imp 9574 9596
imp 9597 89
imp 1544 303
imp 1586 2509
imp 9600 89
imp 9601 89
imp 1551 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 1549 9616
imp 9617 89
imp 9599 9618
imp 9619 89
+ 245 5
= 9621 247
= 2934 247
imp 9623 89
all 9624
imp 9625 89
imp 9626 2229
= 2665 1001
imp 8789 6651
imp 9629 89
imp 9630 89
imp 9628 9631
imp 9632 89
imp 9633 89
all 9634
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
imp 2223 9645
imp 9646 89
imp 9627 9647
imp 9648 89
= 2934 248
imp 9650 89
all 9651
imp 9652 89
imp 9653 191
= 1082 553
imp 9655 89
all 9656
imp 9657 89
= 9122 1001
imp 8789 9150
imp 9660 89
imp 9661 89
imp 9659 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9658 9676
imp 9677 89
imp 9654 9678
imp 9679 89
= 8816 248
imp 9681 89
all 9682
imp 9683 89
= 113 0
imp 9684 9685
= 1082 554
imp 9687 89
all 9688
imp 9689 89
= 9122 1223
+ 590 127
* 59 9692
= 9693 17
imp 9694 89
imp 1179 9695
imp 9696 89
imp 9697 89
imp 9147 9698
imp 9699 89
imp 9700 89
imp 8861 9701
imp 9702 89
imp 9703 89
imp 9691 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9690 9718
imp 9719 89
imp 9686 9720
imp 9721 89
imp 9680 9722
imp 9649 9723
imp 9622 9724
+ 248 17
= 9726 553
imp 1281 304
imp 1327 2754
imp 9729 89
imp 9730 89
imp 1290 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 1288 9745
imp 9746 89
imp 9728 9747
imp 9748 89
= 1277 554
imp 9750 89
all 9751
imp 9752 89
imp 9753 191
= 2934 590
imp 9755 89
all 9756
imp 9757 89
+ 1223 112
= 9759 1074
= 246 8836
imp 9761 89
all 9762
imp 9763 89
+ 8841 127
= 17 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9764 9770
imp 9771 89
imp 9772 89
imp 8833 9773
imp 9774 89
imp 9775 89
imp 470 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 1701
imp 9785 89
imp 9786 89
imp 1327 9787
imp 9788 89
imp 9789 89
imp 9760 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9758 9804
imp 9805 89
imp 9754 9806
imp 9807 89
= 9173 554
imp 9809 89
all 9810
imp 9811 89
imp 9812 216
= 2934 1118
imp 9814 89
all 9815
imp 9816 89
= 9759 1594
imp 9784 1775
imp 9819 89
imp 9820 89
imp 9218 9821
imp 9822 89
imp 9823 89
imp 9818 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9817 9838
imp 9839 89
imp 9813 9840
imp 9841 89
imp 9808 9842
imp 9749 9843
imp 9727 9844
all 9845
+ 554 17
= 9847 590
= 2258 1118
imp 9849 89
all 9850
imp 9851 89
imp 9852 191
= 1277 968
imp 9854 89
all 9855
imp 9856 89
+ 1594 112
= 9858 1215
= 246 9193
imp 9860 89
all 9861
imp 9862 89
+ 9198 127
= 17 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9863 9869
imp 9870 89
imp 9871 89
imp 9190 9872
imp 9873 89
imp 9874 89
imp 470 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 1701
imp 9884 89
imp 9885 89
imp 2306 9886
imp 9887 89
imp 9888 89
imp 9859 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9857 9903
imp 9904 89
imp 9853 9905
imp 9906 89
= 9305 1118
imp 9908 89
all 9909
imp 9910 89
imp 9911 216
= 1277 1083
imp 9913 89
all 9914
imp 9915 89
= 9858 1559
imp 9883 1775
imp 9918 89
imp 9919 89
imp 9350 9920
imp 9921 89
imp 9922 89
imp 9917 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9916 9937
imp 9938 89
imp 9912 9939
imp 9940 89
imp 9907 9941
imp 8270 9942
imp 9848 9943
all 9944
all 9945
= 1539 968
= 7299 127
imp 9948 89
all 9949
imp 9950 89
imp 9951 304
= 128 1001
imp 9953 89
all 9954
imp 9955 89
= 1550 1336
imp 7333 1630
imp 9958 89
imp 9959 89
imp 9957 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9956 9974
imp 9975 89
imp 9952 9976
imp 9977 89
= 7299 245
imp 9979 89
all 9980
imp 9981 89
imp 9982 191
= 246 1001
imp 9984 89
all 9985
imp 9986 89
= 1661 1336
imp 7333 1704
imp 9989 89
imp 9990 89
imp 9988 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 9987 10005
imp 10006 89
imp 9983 10007
imp 10008 89
+ 2001 1
= 10010 245
imp 10011 89
all 10012
imp 10013 89
imp 10014 216
= 246 1223
imp 10016 89
all 10017
imp 10018 89
= 1661 1337
= 169 3404
imp 10021 89
all 10022
imp 10023 89
imp 10024 494
all 10025
all 10026
s 2995
* 10028 5
s 10029
= 1082 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 247
= 17 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
imp 10043 89
imp 10027 10044
imp 10045 89
imp 10046 89
imp 470 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 1778
imp 10056 89
imp 10057 89
imp 10020 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10019 10072
imp 10073 89
imp 10015 10074
imp 10075 89
imp 10009 10076
imp 9978 10077
imp 9947 10078
all 10079
all 10080
all 10081
spec 1806 127 3194
spec 10082 112 10083
spec 9946 1 10084
spec 9846 17 10085
spec 9725 5 10086
mp 1988 10087 3194
mp 9620 10088 3194
mp 9598 10089 3194
mp 9573 3194 10090
intro 10091
gen 10092
mp 1990 9548 10093
intro 10094
dne 10095
mp 2111 3194 10096
intro 10097
imp 1731 191
imp 1768 1704
imp 10100 89
imp 10101 89
imp 1733 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 252 10116
imp 10117 89
imp 10099 10118
imp 10119 89
= 1 18
= 13 51
= 269 112
imp 10123 89
all 10124
imp 10125 89
imp 10126 1411
= 113 112
imp 10128 89
all 10129
imp 10130 89
= 1851 553
imp 1900 1468
imp 10133 89
imp 10134 89
imp 1250 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10131 10152
imp 10153 89
imp 10127 10154
imp 10155 89
imp 10126 304
imp 1250 1903
imp 10158 89
imp 10159 89
imp 10132 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10131 10174
imp 10175 89
imp 10157 10176
imp 10177 89
= 246 127
imp 10179 89
all 10180
imp 10181 89
imp 10182 303
= 128 127
imp 10184 89
all 10185
imp 10186 89
= 1550 590
imp 1876 2509
imp 10189 89
imp 10190 89
imp 10188 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10187 10205
imp 10206 89
imp 10183 10207
imp 10208 89
imp 10182 191
imp 1876 2188
imp 10211 89
imp 10212 89
imp 10188 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10187 10227
imp 10228 89
imp 10210 10229
imp 10230 89
imp 10231 291
imp 10209 10232
= 1082 247
imp 10234 89
all 10235
imp 10236 89
imp 10237 304
= 2219 247
imp 10239 89
all 10240
imp 10241 89
= 2665 968
imp 1586 2693
imp 10244 89
imp 10245 89
imp 10243 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10242 10260
imp 10261 89
imp 10238 10262
imp 10263 89
imp 10237 191
imp 1586 2801
imp 10266 89
imp 10267 89
imp 10243 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10242 10282
imp 10283 89
imp 10265 10284
imp 10285 89
imp 10286 104
imp 10264 10287
all 10288
= 2934 112
imp 10290 89
all 10291
imp 10292 89
imp 10293 304
= 113 553
imp 10295 89
all 10296
imp 10297 89
= 1851 1001
imp 8789 1903
imp 10300 89
imp 10301 89
imp 10299 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10298 10316
imp 10317 89
imp 10294 10318
imp 10319 89
imp 10293 191
imp 8789 1928
imp 10322 89
imp 10323 89
imp 10299 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10298 10338
imp 10339 89
imp 10321 10340
imp 10341 89
imp 10342 104
imp 10320 10343
all 10344
all 10345
spec 1954 17 3194
spec 10346 17 10347
spec 10289 5 10348
spec 10233 51 10349
subst 2530 112 17 3194 3194
mp 10178 10350 10351
spec 1981 17 3194
mp 10156 10352 10353
subst 6405 5 51 10354 6465
= 231 51
imp 1725 191
imp 1655 10357
imp 8810 191
imp 8759 10359
all 10360
spec 1840 112 3194
spec 10361 168 10362
spec 10358 1 10363
= 7 245
imp 10365 89
all 10366
imp 10367 89
subst 7840 112 17 3194 8092
spec 92 168 3194
subst 10368 17 112 10369 10370
mp 1986 10364 10371
mp 2052 10372 3194
subst 6469 1 0 10373 6580
add0 51
law 10375
subst 10356 0 1 10374 10376
subst 10122 51 5 10355 10377
refl 8
law 10379
subst 10121 8 51 10378 10380
imp 10368 1411
= 1661 127
imp 1697 1468
imp 10384 89
imp 10385 89
imp 1438 10386
imp 10387 89
imp 10388 89
imp 10383 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 9527 10403
imp 10404 89
imp 10382 10405
imp 10406 89
= 268 193
refl 168
law 10409
subst 10408 17 112 10369 10410
spec 1981 168 3194
subst 10407 168 268 10411 10412
subst 10120 51 8 10381 10413
mp 2111 3194 10414
intro 10415
mp 9520 10098 10416
intro 10417
dne 10418
mp 2111 3194 10419
intro 10420
= 13 0
imp 2209 191
imp 1544 10423
spec 10361 17 10362
spec 10424 5 10425
mp 1845 10426 3194
mp 1924 10427 3194
subst 6405 5 0 10428 6465
= 2 0
= 113 268
imp 10431 89
all 10432
imp 10433 89
imp 932 9535
imp 1544 10435
= 2934 5
imp 10437 89
all 10438
imp 10439 89
imp 108 10440
imp 8759 10441
all 10442
spec 125 268 3194
spec 10443 17 10444
spec 10436 168 10445
mp 1845 10446 3194
spec 102 17 3194
mp 10434 10447 10448
mp 1986 10364 10449
mp 2052 10450 3194
subst 6469 1 0 10451 6580
add0 0
law 10453
subst 10430 0 1 10452 10454
subst 10422 0 5 10429 10455
subst 10121 8 0 10456 10380
= 1727 5
imp 10458 89
all 10459
imp 10460 89
imp 10461 1070
= 8 248
imp 10463 89
all 10464
imp 10465 89
= 1072 1083
imp 1768 1188
imp 10468 89
imp 10469 89
imp 10467 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10466 10484
imp 10485 89
imp 10462 10486
imp 10487 89
imp 10461 10488
spec 1211 268 3194
spec 10489 168 10490
= 1727 6
imp 10492 89
all 10493
imp 10494 89
imp 9535 10495
spec 175 268 3194
spec 10496 17 10497
mp 1845 10498 3194
mp 2057 10491 10499
subst 10120 0 8 10457 10500
mp 2111 3194 10501
intro 10502
mp 9518 10421 10503
intro 10504
dne 10505
intro 10506
intro 10507
gen 10508
gen 10509
gen 10510
gen 10511
mp 2117 9517 10512
intro 10513
spec 1068 1 3194
= 169 17
imp 10516 89
all 10517
imp 10518 89
imp 10519 1411
= 25 17
imp 10521 89
all 10522
imp 10523 89
= 1213 247
imp 1274 1468
imp 10526 89
imp 10527 89
imp 1110 10528
imp 10529 89
imp 10530 89
imp 10525 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10524 10545
imp 10546 89
imp 10520 10547
imp 10548 89
* 52 51
= 10550 1
= 7266 5
+ 17 0
= 10553 17
= 1463 5
imp 10555 10156
imp 521 10556
imp 1521 10557
imp 1521 10558
imp 10554 10559
+ 112 0
= 10561 112
imp 10182 1411
imp 1621 1468
imp 10564 89
imp 10565 89
imp 1876 10566
imp 10567 89
imp 10568 89
imp 10188 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10187 10583
imp 10584 89
imp 10563 10585
imp 10586 89
imp 1464 10587
imp 521 10588
imp 2184 10589
imp 2257 10590
imp 10562 10591
all 10592
+ 127 0
= 10594 127
imp 10237 1411
imp 2690 1468
imp 10597 89
imp 10598 89
imp 1586 10599
imp 10600 89
imp 10601 89
imp 10243 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10242 10616
imp 10617 89
imp 10596 10618
imp 10619 89
imp 1464 10620
imp 521 10621
imp 1145 10622
imp 1438 10623
imp 10595 10624
all 10625
all 10626
= 2934 553
imp 10628 89
all 10629
imp 10630 89
imp 10631 1411
= 1284 553
imp 10633 89
all 10634
imp 10635 89
= 1289 1001
imp 1364 1468
imp 10638 89
imp 10639 89
imp 8789 10640
imp 10641 89
imp 10642 89
imp 10637 10643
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
imp 10654 89
all 10655
imp 10656 89
imp 10636 10657
imp 10658 89
imp 10632 10659
imp 10660 89
imp 1464 10661
imp 1179 10662
imp 1274 10663
imp 1110 10664
imp 10525 10665
all 10666
all 10667
all 10668
= 1277 590
imp 10670 89
all 10671
imp 10672 89
imp 10673 1282
= 2264 590
imp 10675 89
all 10676
imp 10677 89
= 2269 1074
imp 2330 1370
imp 10680 89
imp 10681 89
imp 1327 10682
imp 10683 89
imp 10684 89
imp 10679 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10678 10699
imp 10700 89
imp 10674 10701
imp 10702 89
imp 1276 10703
imp 1179 10704
imp 1900 10705
imp 1250 10706
imp 10132 10707
all 10708
all 10709
all 10710
all 10711
= 2258 553
imp 10713 89
all 10714
imp 10715 89
imp 10716 1282
= 1284 968
imp 10718 89
all 10719
imp 10720 89
= 1289 1215
imp 2306 1373
imp 10723 89
imp 10724 89
imp 10722 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10721 10739
imp 10740 89
imp 10717 10741
imp 10742 89
imp 1276 10743
imp 1179 10744
imp 1274 10745
imp 1876 10746
imp 8638 10747
all 10748
all 10749
all 10750
all 10751
all 10752
spec 1405 5 3194
spec 10753 5 10754
spec 10712 51 10755
spec 10669 0 10756
spec 10627 1 10757
spec 10593 1 10758
spec 10560 51 10759
add0 5
law 10761
mp 10552 10760 10762
mp 680 10763 3194
mp 680 10764 3194
mp 695 10765 3194
* 5 51
* 10767 51
= 10768 1
spec 53 1 3194
= 10768 52
refl 10550
law 10772
subst 10771 52 1 10770 10773
subst 10769 52 1 10770 10774
mp 10551 10766 10775
mp 10549 3194 10776
intro 10777
gen 10778
mp 1067 10515 10779
intro 10780
dne 10781
gen 10782
mp 1982 10514 10783
intro 10784
= 127 112
= 247 127
= 69 193
imp 10788 89
all 10789
= 59 0
imp 10791 89
spec 198 59 3194
= 0 59
imp 235 8542
spec 189 0 3194
spec 10795 59 10796
= 231 148
imp 10798 89
all 10799
imp 10800 89
imp 235 10801
imp 309 10802
spec 646 5 3194
spec 10803 1 10804
imp 6455 235
spec 682 553 3194
spec 10806 5 10807
mp 1900 10808 3194
mp 639 10805 10809
= 269 1120
imp 10811 89
all 10812
imp 10813 89
+ 1125 112
= 17 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 10814 10820
imp 10821 89
imp 10822 89
imp 1117 10823
imp 10824 89
imp 10825 89
imp 470 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 235
spec 682 112 3194
spec 10835 1 10836
mp 1179 10837 3194
mp 235 10810 10838
mp 643 10797 10839
= 1 69
refl 59
law 10842
subst 10841 59 0 3194 10843
mp 10794 10840 10844
intro 10845
mp 10792 10793 10846
= 553 247
* 553 193
* 247 193
= 10849 10850
* 590 193
= 10852 10849
= 590 553
imp 10853 10854
* 968 193
= 10856 221
= 968 5
imp 10857 10858
all 10859
spec 229 553 3194
spec 10860 247 10861
spec 10855 1 10862
* 590 1
* 553 1
= 10864 10865
* 590 314
= 10867 1
* 69 553
* 314 590
= 10870 1
= 127 1
* 314 553
= 10873 1
* 5 7837
* 553 314
= 1 10876
= 10876 1
* 17 112
* 553 10879
= 10880 1
* 553 112
* 17 10882
= 10883 70
* 1 553
= 10865 10885
spec 66 247 3194
spec 10886 17 10887
refl 8156
law 10889
subst 10884 8155 7837 10888 10890
* 3199 17
* 3099 1
* 17 10865
= 10893 10894
spec 8125 247 8126
spec 10895 17 10896
* 553 17
* 10898 112
* 1 112
= 10899 10900
spec 10886 5 10887
refl 8169
law 10903
subst 10901 4450 3199 10902 10904
= 1 10899
* 10898 1
* 553 70
= 10907 10908
* 590 5
* 10910 1
* 590 59
= 10911 10912
all 10913
spec 86 247 3194
spec 10914 5 10915
spec 10909 17 10916
subst 10906 8169 8152 10917 10904
subst 10881 8169 10892 10905 10918
subst 10881 10892 8156 10897 10919
subst 10881 8156 10875 10891 10920
= 10876 10865
= 696 10900
spec 66 17 3194
spec 10923 5 10924
refl 8094
law 10926
subst 10922 69 8104 10925 10927
subst 10878 8152 10875 10921 10928
subst 10877 8094 10875 10929 10927
* 8104 247
* 10879 1
* 17 696
= 10932 10933
spec 8125 17 8126
spec 10934 247 10935
= 10873 10885
refl 8111
law 10938
subst 10937 69 8104 10925 10939
subst 10874 10931 10875 10936 10940
subst 10874 10875 8094 10930 10941
= 1 10873
= 9692 968
imp 7369 3097
* 59 1001
= 10946 17
imp 10947 89
imp 1179 10948
imp 10949 89
imp 10950 89
imp 3692 10951
imp 10952 89
imp 10953 89
imp 7333 10954
imp 10955 89
imp 10956 89
imp 7375 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 7374 10971
imp 10972 89
imp 10945 10973
imp 10974 89
imp 7433 3112
* 59 1074
= 10977 17
imp 10978 89
imp 1179 10979
imp 10980 89
imp 10981 89
imp 3022 10982
imp 10983 89
imp 10984 89
imp 7463 10985
imp 10986 89
imp 10987 89
imp 7439 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 7438 11002
imp 11003 89
imp 10976 11004
imp 11005 89
+ 968 247
= 11007 1001
* 696 553
= 11009 127
imp 2391 11010
imp 7421 11011
imp 7509 11012
imp 11008 11013
imp 11006 11014
imp 7522 5214
* 59 1215
= 11017 17
imp 11018 89
imp 1179 11019
imp 11020 89
imp 11021 89
imp 3294 11022
imp 11023 89
imp 11024 89
imp 7552 11025
imp 11026 89
imp 11027 89
imp 7528 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 7527 11042
imp 11043 89
imp 11016 11044
imp 11045 89
+ 1001 553
= 11047 1074
= 2258 1302
imp 11049 89
all 11050
imp 11051 89
+ 1307 968
= 17 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11052 11058
imp 11059 89
imp 11060 89
imp 1298 11061
imp 11062 89
imp 11063 89
imp 470 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
= 6471 247
imp 6429 11073
imp 1364 11074
imp 11072 11075
imp 11048 11076
imp 11046 11077
all 11078
= 968 0
imp 7615 11080
* 59 1336
= 11082 17
imp 11083 89
imp 1179 11084
imp 11085 89
imp 11086 89
imp 3431 11087
imp 11088 89
imp 11089 89
imp 7645 11090
imp 11091 89
imp 11092 89
imp 7621 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 7620 11107
imp 11108 89
imp 11081 11109
imp 11110 89
+ 1074 590
= 11112 1215
imp 6455 1366
imp 2330 11114
imp 2306 11115
imp 11113 11116
imp 11111 11117
all 11118
all 11119
= 1001 0
imp 7681 11121
* 59 1299
= 11123 17
imp 11124 89
imp 1179 11125
imp 11126 89
imp 11127 89
imp 3573 11128
imp 11129 89
imp 11130 89
imp 7711 11131
imp 11132 89
imp 11133 89
imp 7687 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 7686 11148
imp 11149 89
imp 11122 11150
imp 11151 89
imp 1179 10947
imp 3692 11153
imp 7333 11154
imp 7375 11155
imp 11152 11156
all 11157
all 11158
all 11159
= 7744 1299
imp 11161 89
all 11162
imp 11163 89
imp 11164 1282
= 3713 1328
imp 11166 89
all 11167
imp 11168 89
= 3718 2987
imp 3755 1370
imp 11171 89
imp 11172 89
imp 7778 11173
imp 11174 89
imp 11175 89
imp 11170 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11169 11190
imp 11191 89
imp 11165 11192
imp 11193 89
imp 3022 1527
imp 7463 11195
imp 7439 11196
imp 11194 11197
all 11198
all 11199
all 11200
all 11201
+ 2995 1
= 11203 553
imp 11204 89
all 11205
imp 11206 89
imp 11207 1282
= 1284 1291
imp 11209 89
all 11210
imp 11211 89
= 1289 3259
= 1082 4020
imp 11214 89
all 11215
imp 11216 89
+ 4025 247
= 17 11218
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11217 11223
imp 11224 89
imp 11225 89
imp 4017 11226
imp 11227 89
imp 11228 89
imp 470 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 1373
imp 11238 89
imp 11239 89
imp 11213 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11212 11254
imp 11255 89
imp 11208 11256
imp 11257 89
= 1213 1328
imp 7552 1528
imp 11259 11260
imp 11258 11261
all 11262
all 11263
all 11264
all 11265
all 11266
spec 1537 968 3194
spec 11267 590 11268
spec 11202 247 11269
spec 11160 127 11270
spec 11120 112 11271
spec 11079 17 11272
spec 11015 5 11273
mp 10975 11274 3194
mp 10944 11275 3194
mp 7421 11276 3194
mp 1876 11277 3194
mp 1145 11278 3194
subst 10943 8111 112 11279 10939
subst 10872 8111 8094 10942 11280
imp 7369 3112
imp 3692 10982
imp 11283 89
imp 11284 89
imp 7333 11285
imp 11286 89
imp 11287 89
imp 7375 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 7374 11302
imp 11303 89
imp 11282 11304
imp 11305 89
imp 7433 5214
imp 3022 11022
imp 11308 89
imp 11309 89
imp 7463 11310
imp 11311 89
imp 11312 89
imp 7439 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 7438 11327
imp 11328 89
imp 11307 11329
imp 11330 89
* 696 590
= 11332 127
imp 2391 11333
imp 7421 11334
imp 7509 11335
imp 11008 11336
imp 11331 11337
imp 7522 11080
imp 3294 11087
imp 11340 89
imp 11341 89
imp 7552 11342
imp 11343 89
imp 11344 89
imp 7528 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 7527 11359
imp 11360 89
imp 11339 11361
imp 11362 89
= 1365 247
imp 6429 11364
imp 1364 11365
imp 11072 11366
imp 11048 11367
imp 11363 11368
all 11369
imp 7615 11121
imp 3431 11128
imp 11372 89
imp 11373 89
imp 7645 11374
imp 11375 89
imp 11376 89
imp 7621 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 7620 11391
imp 11392 89
imp 11371 11393
imp 11394 89
imp 6455 10947
imp 2330 11396
imp 2306 11397
imp 11113 11398
imp 11395 11399
all 11400
all 11401
= 1074 0
imp 7681 11403
* 59 1328
= 11405 17
imp 11406 89
imp 1179 11407
imp 11408 89
imp 11409 89
imp 3573 11410
imp 11411 89
imp 11412 89
imp 7711 11413
imp 11414 89
imp 11415 89
imp 7687 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 7686 11430
imp 11431 89
imp 11404 11432
imp 11433 89
imp 1179 10978
imp 3692 11435
imp 7333 11436
imp 7375 11437
imp 11434 11438
all 11439
all 11440
all 11441
spec 11202 553 11269
spec 11442 127 11443
spec 11402 112 11444
spec 11370 17 11445
spec 11338 5 11446
mp 11306 11447 3194
mp 10944 11448 3194
mp 7421 11449 3194
mp 1876 11450 3194
mp 1145 11451 3194
subst 10871 112 8094 11281 11452
* 5 3099
= 1 10870
* 8104 553
spec 10934 553 10935
* 1 590
= 10870 11458
refl 10869
law 11460
subst 11459 69 8104 10925 11461
subst 10871 11456 11454 11457 11462
subst 11455 10869 11454 11463 11461
* 553 8104
* 590 10879
= 11466 1
* 5 10898
* 590 112
* 17 11469
= 11470 70
= 10864 11458
spec 66 553 3194
spec 11472 17 11473
refl 11468
law 11475
subst 11471 10898 3099 11474 11476
* 5 553
* 11478 17
* 17 590
* 11480 1
* 17 10864
= 11481 11482
spec 8125 553 8126
spec 11483 17 11484
* 8178 17
* 590 17
* 11487 112
= 11488 10900
spec 11472 5 11473
refl 11486
law 11491
subst 11489 8178 11478 11490 11492
= 1 11488
* 11487 1
* 590 70
= 11495 11496
* 968 5
* 11498 1
* 968 59
= 11499 11500
all 11501
spec 86 553 3194
spec 11502 5 11503
spec 11497 17 11504
subst 11494 11486 11465 11505 11492
subst 11467 11486 11479 11493 11506
subst 11467 11479 11468 11485 11507
subst 11467 11468 11454 11477 11508
= 10867 10864
* 553 69
refl 11511
law 11512
subst 11510 69 8104 10925 11513
subst 10868 11465 11454 11509 11514
subst 10868 11454 10869 11464 11515
subst 10868 10869 8094 11453 11516
subst 10866 69 193 3194 11517
mp 10851 10863 11518
mp 10848 3194 11519
intro 11520
gen 11521
mp 10790 10847 11522
intro 11523
dne 11524
mp 10787 3194 11525
intro 11526
gen 11527
mp 6002 6003 11528
intro 11529
dne 11530
mp 10786 3194 11531
intro 11532
gen 11533
mp 7294 7295 11534
intro 11535
dne 11536
mp 9519 3194 11537
intro 11538
gen 11539
mp 7294 7295 11540
intro 11541
dne 11542
mp 37 3194 11543
intro 11544
gen 11545
mp 1849 9540 11546
intro 11547
dne 11548
mp 104 3194 11549
intro 11550
spec 10424 1 10425
mp 1845 11552 3194
mp 1949 11553 3194
subst 6469 1 0 11554 6580
subst 291 0 1 11555 10428
mp 104 3194 11556
intro 11557
mp 9518 11551 11558
intro 11559
dne 11560
intro 11561
intro 11562
gen 11563
gen 11564
gen 11565
gen 11566
mp 1955 10785 11567
intro 11568
mp 1812 3194 3194
intro 11570
intro 11571
mp 1835 3194 11572
intro 11573
dne 11574
mp 1811 11575 3194
intro 11576
intro 11577
gen 11578
gen 11579
gen 11580
mp 1841 11569 11581
intro 11582
imp 9684 8916
imp 9147 8928
imp 11585 89
imp 11586 89
imp 8861 11587
imp 11588 89
imp 11589 89
imp 9691 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 9690 11604
imp 11605 89
imp 11584 11606
imp 11607 89
= 2422 0
imp 9812 11609
* 59 2582
= 11611 17
imp 11612 89
imp 1179 11613
imp 11614 89
imp 11615 89
imp 9784 11616
imp 11617 89
imp 11618 89
imp 9218 11619
imp 11620 89
imp 11621 89
imp 9818 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 9817 11636
imp 11637 89
imp 11610 11638
imp 11639 89
imp 9911 5672
* 59 2577
= 11642 17
imp 11643 89
imp 1179 11644
imp 11645 89
imp 11646 89
imp 9883 11647
imp 11648 89
imp 11649 89
imp 9350 11650
imp 11651 89
imp 11652 89
imp 9917 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 9916 11667
imp 11668 89
imp 11641 11669
imp 11670 89
* 248 1
* 1153 11672
* 11673 1072
* 1118 17
= 11674 11675
* 1083 112
s 11677
+ 11678 1
= 11679 9424
imp 11680 89
all 11681
imp 11682 89
+ 9429 11677
= 17 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 11683 11689
imp 11690 89
imp 11691 89
imp 9422 11692
imp 11693 89
imp 11694 89
imp 470 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
* 1223 127
s 11704
+ 11705 1
= 11706 2003
imp 11707 89
all 11708
imp 11709 89
+ 2008 11704
= 17 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 11710 11716
imp 11717 89
imp 11718 89
imp 2000 11719
imp 11720 89
imp 11721 89
imp 470 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
* 1594 247
s 11731
+ 11732 1
= 11733 1672
imp 11734 89
all 11735
imp 11736 89
+ 1677 11731
= 17 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11737 11743
imp 11744 89
imp 11745 89
imp 1669 11746
imp 11747 89
imp 11748 89
imp 470 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
+ 554 248
= 11758 1118
+ 1118 554
= 11760 1083
* 1559 553
s 11762
+ 11763 1
= 11764 1743
imp 11765 89
all 11766
imp 11767 89
+ 1748 11762
= 17 11769
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 11768 11774
imp 11775 89
imp 11776 89
imp 1740 11777
imp 11778 89
imp 11779 89
imp 470 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
= 269 2003
imp 11789 89
all 11790
imp 11791 89
+ 2008 112
= 17 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11792 11798
imp 11799 89
imp 11800 89
imp 2000 11801
imp 11802 89
imp 11803 89
imp 470 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
* 11675 1
* 11813 1769
= 11814 11677
= 10010 1083
imp 11816 89
all 11817
imp 11818 89
= 1769 0
imp 11819 11820
= 2258 1223
imp 11822 89
all 11823
imp 11824 89
+ 1559 112
= 11826 1337
= 246 9325
imp 11828 89
all 11829
imp 11830 89
+ 9330 127
= 17 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 11831 11837
imp 11838 89
imp 11839 89
imp 9322 11840
imp 11841 89
imp 11842 89
imp 470 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
* 59 2875
= 11852 17
imp 11853 89
imp 1179 11854
imp 11855 89
imp 11856 89
imp 11851 11857
imp 11858 89
imp 11859 89
imp 10055 11860
imp 11861 89
imp 11862 89
imp 11827 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11825 11877
imp 11878 89
imp 11821 11879
imp 11880 89
imp 11815 11881
imp 11812 11882
imp 11757 11883
imp 11788 11884
imp 11761 11885
+ 1083 1118
= 11887 1223
* 1337 590
s 11889
+ 11890 1
= 11891 8836
imp 11892 89
all 11893
imp 11894 89
+ 8841 11889
= 17 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
imp 11903 89
imp 8833 11904
imp 11905 89
imp 11906 89
imp 470 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
= 269 1672
imp 11916 89
all 11917
imp 11918 89
+ 1677 112
= 17 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 11919 11925
imp 11926 89
imp 11927 89
imp 1669 11928
imp 11929 89
imp 11930 89
imp 470 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
= 8923 11704
+ 1670 1
= 11941 1223
imp 11942 89
all 11943
imp 11944 89
= 2645 0
imp 11945 11946
= 7299 1594
imp 11948 89
all 11949
imp 11950 89
+ 1337 112
= 11952 1300
= 169 3546
imp 11954 89
all 11955
imp 11956 89
imp 11957 494
all 11958
all 11959
s 3267
* 11961 5
s 11962
= 1082 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 247
= 17 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
imp 11976 89
imp 11960 11977
imp 11978 89
imp 11979 89
imp 470 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
= 246 10030
imp 11989 89
all 11990
imp 11991 89
+ 10035 127
= 17 11993
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 11992 11998
imp 11999 89
imp 12000 89
imp 10027 12001
imp 12002 89
imp 12003 89
imp 470 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
* 59 2959
= 12013 17
imp 12014 89
imp 1179 12015
imp 12016 89
imp 12017 89
imp 12012 12018
imp 12019 89
imp 12020 89
imp 11988 12021
imp 12022 89
imp 12023 89
imp 11953 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 11951 12038
imp 12039 89
imp 11947 12040
imp 12041 89
imp 11940 12042
imp 11939 12043
imp 9147 12044
imp 11915 12045
imp 11888 12046
all 12047
+ 1223 1083
= 12049 1594
= 269 1743
imp 12051 89
all 12052
imp 12053 89
+ 1748 112
= 17 12055
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12054 12060
imp 12061 89
imp 12062 89
imp 1740 12063
imp 12064 89
imp 12065 89
imp 470 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
+ 1741 1
= 12075 1594
imp 12076 89
all 12077
imp 12078 89
= 2582 0
imp 12079 12080
= 7429 1559
imp 12082 89
all 12083
imp 12084 89
+ 1300 112
= 12086 2279
= 169 3728
imp 12088 89
all 12089
imp 12090 89
imp 12091 494
all 12092
all 12093
s 3404
* 12095 5
s 12096
= 1082 12097
imp 12098 89
all 12099
imp 12100 89
* 1 12097
+ 12102 247
= 17 12103
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 12101 12108
imp 12109 89
imp 12110 89
imp 12094 12111
imp 12112 89
imp 12113 89
imp 470 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
= 246 11963
imp 12123 89
all 12124
imp 12125 89
+ 11968 127
= 17 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12126 12132
imp 12133 89
imp 12134 89
imp 11960 12135
imp 12136 89
imp 12137 89
imp 470 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
* 59 3232
= 12147 17
imp 12148 89
imp 1179 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 89
imp 12122 12155
imp 12156 89
imp 12157 89
imp 12087 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12085 12172
imp 12173 89
imp 12081 12174
imp 12175 89
imp 11612 12176
imp 12074 12177
imp 9784 12178
imp 9218 12179
imp 12050 12180
all 12181
all 12182
+ 8834 1
= 12184 1559
imp 12185 89
all 12186
imp 12187 89
= 2577 0
imp 12188 12189
= 7518 1337
imp 12191 89
all 12192
imp 12193 89
+ 2279 112
= 12195 2995
= 169 3886
imp 12197 89
all 12198
imp 12199 89
imp 12200 494
all 12201
all 12202
s 3546
* 12204 5
s 12205
= 1082 12206
imp 12207 89
all 12208
imp 12209 89
* 1 12206
+ 12211 247
= 17 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 12210 12217
imp 12218 89
imp 12219 89
imp 12203 12220
imp 12221 89
imp 12222 89
imp 470 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
= 246 12097
imp 12232 89
all 12233
imp 12234 89
+ 12102 127
= 17 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12235 12241
imp 12242 89
imp 12243 89
imp 12094 12244
imp 12245 89
imp 12246 89
imp 470 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
* 59 3369
= 12256 17
imp 12257 89
imp 1179 12258
imp 12259 89
imp 12260 89
imp 12255 12261
imp 12262 89
imp 12263 89
imp 12231 12264
imp 12265 89
imp 12266 89
imp 12196 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12194 12281
imp 12282 89
imp 12190 12283
imp 12284 89
imp 11643 12285
imp 1179 12286
imp 9883 12287
imp 9350 12288
imp 9917 12289
all 12290
all 12291
all 12292
+ 9191 1
= 12294 1337
imp 12295 89
all 12296
imp 12297 89
imp 12298 1282
= 7611 1300
imp 12300 89
all 12301
imp 12302 89
+ 2995 112
= 12304 3267
= 169 4018
imp 12306 89
all 12307
imp 12308 89
imp 12309 494
all 12310
all 12311
s 3728
* 12313 5
s 12314
= 1082 12315
imp 12316 89
all 12317
imp 12318 89
* 1 12315
+ 12320 247
= 17 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 12319 12326
imp 12327 89
imp 12328 89
imp 12312 12329
imp 12330 89
imp 12331 89
imp 470 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
= 246 12206
imp 12341 89
all 12342
imp 12343 89
+ 12211 127
= 17 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 12344 12350
imp 12351 89
imp 12352 89
imp 12203 12353
imp 12354 89
imp 12355 89
imp 470 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 1370
imp 12365 89
imp 12366 89
imp 12340 12367
imp 12368 89
imp 12369 89
imp 12305 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12303 12384
imp 12385 89
imp 12299 12386
imp 12387 89
imp 1276 12388
imp 1179 12389
imp 11851 12390
imp 10055 12391
imp 11827 12392
all 12393
all 12394
all 12395
all 12396
= 1213 1300
+ 9323 1
= 12399 553
imp 12400 89
all 12401
imp 12402 89
imp 12403 1282
= 1284 2279
imp 12405 89
all 12406
imp 12407 89
= 1289 3404
s 3878
= 169 12410
imp 12411 89
all 12412
imp 12413 89
imp 12414 494
all 12415
all 12416
s 3886
* 12418 5
s 12419
= 1082 12420
imp 12421 89
all 12422
imp 12423 89
* 1 12420
+ 12425 247
= 17 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12424 12431
imp 12432 89
imp 12433 89
imp 12417 12434
imp 12435 89
imp 12436 89
imp 470 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 1373
imp 12446 89
imp 12447 89
imp 12409 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12408 12462
imp 12463 89
imp 12404 12464
imp 12465 89
imp 1276 12466
imp 1179 12467
imp 1274 12468
imp 11988 12469
imp 12398 12470
all 12471
all 12472
all 12473
all 12474
all 12475
spec 1405 1118 3194
spec 12476 554 12477
spec 12397 1072 12478
spec 12293 248 12479
spec 12183 11675 12480
spec 12048 1153 12481
spec 11886 11672 12482
= 11760 1
+ 554 247
s 12485
+ 1118 553
s 12487
= 12488 193
refl 12486
law 12490
subst 12489 12485 590 3194 12491
+ 51 4714
= 1 12488
= 12488 1
+ 4714 51
+ 51 4705
+ 12497 51
= 12498 1
+ 4697 51
+ 51 12500
+ 4705 51
+ 51 12502
= 12503 231
= 12502 1
+ 247 3816
+ 553 231
+ 51 1284
= 12507 12508
+ 590 8
+ 5 2264
= 12510 12511
all 12512
spec 34 247 3194
spec 12513 51 12514
spec 12509 553 12515
+ 247 5739
+ 553 2846
= 12518 1284
+ 1 590
= 2264 12520
spec 15 553 3194
spec 12521 51 12522
refl 12517
law 12524
subst 12519 5739 3816 12523 12525
+ 4705 1
+ 553 2264
= 12527 12528
+ 590 5
+ 12530 1
= 12531 12510
all 12532
spec 23 247 3194
spec 12533 553 12534
spec 12529 51 12535
subst 12505 12517 12506 12526 12536
subst 12505 12506 4714 12516 12537
refl 12501
law 12539
subst 12504 12500 4714 12538 12540
+ 12497 1
+ 51 12527
= 12542 12543
spec 4770 4697 4771
spec 12544 51 12545
subst 12499 12501 12493 12541 12546
s 4714
= 1 12498
+ 4714 0
s 12550
+ 12497 0
s 12552
= 12553 193
add0 4714
law 12555
refl 12551
law 12557
subst 12554 12550 4714 12556 12558
addS 4714 0
law 12560
subst 12499 12551 12548 12559 12561
refl 12496
law 12563
subst 12549 12496 12548 12562 12564
= 12487 1
+ 3816 247
+ 51 590
+ 12568 553
= 12569 1
+ 51 2645
+ 51 2582
= 12572 231
spec 12521 247 12522
refl 12571
law 12575
subst 12573 2645 4697 12574 12576
+ 12568 1
+ 51 2264
= 12578 12579
spec 4770 553 4771
spec 12580 247 12581
subst 12570 12571 4714 12577 12582
= 12487 4751
= 1118 1
= 1 2846
= 2846 1
+ 553 0
s 12588
+ 590 0
s 12590
= 12591 193
add0 553
law 12593
refl 12589
law 12595
subst 12592 12588 553 12594 12596
addS 553 0
law 12598
subst 12587 12589 554 12597 12599
refl 5739
law 12601
subst 12586 5739 554 12600 12602
subst 12585 5739 3816 12523 12603
refl 12485
law 12605
subst 12584 554 3816 12604 12606
subst 12566 12567 4714 12583 12607
subst 12489 12485 4714 12608 12491
subst 12495 12548 12496 12565 12609
subst 12495 12496 12493 12547 12610
subst 12494 12486 12493 12611 12491
+ 3816 3478
+ 12568 3816
= 12614 1
+ 553 3478
+ 51 12616
+ 590 3816
+ 51 12618
= 12619 231
= 12618 1
+ 590 231
= 12622 12579
+ 968 8
+ 5 3345
= 12624 12625
all 12626
spec 34 553 3194
spec 12627 51 12628
spec 12623 247 12629
subst 12621 12571 4714 12577 12630
refl 12617
law 12632
subst 12620 12616 4714 12631 12633
spec 12580 3478 12581
subst 12615 12617 12493 12634 12635
+ 3816 248
+ 12568 554
= 12638 12578
= 554 1
= 1284 4751
spec 15 247 3194
spec 12641 51 12642
= 1 5739
= 5739 1
+ 247 0
s 12646
= 12589 193
add0 247
law 12649
refl 12647
law 12651
subst 12648 12646 247 12650 12652
addS 247 0
law 12654
subst 12645 12647 248 12653 12655
refl 4646
law 12657
subst 12644 4646 248 12656 12658
subst 12640 4646 3478 12643 12659
refl 12637
law 12661
subst 12639 248 3478 12660 12662
+ 1 554
= 11760 12664
refl 11758
law 12666
subst 12665 554 3816 12604 12667
subst 12484 12637 12613 12663 12668
subst 12484 12613 12493 12636 12669
subst 12484 12493 12486 12612 12670
subst 12484 12486 1118 12492 12671
mp 11759 12483 12672
* 1559 112
s 12674
+ 12675 1
= 12676 1743
imp 12677 89
all 12678
imp 12679 89
+ 1748 12674
= 17 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12680 12686
imp 12687 89
imp 12688 89
imp 1740 12689
imp 12690 89
imp 12691 89
imp 470 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 7601 12700
spec 1064 590 3194
spec 12701 17 12702
mp 1876 12703 3194
mp 11757 12673 12704
* 1594 112
s 12706
+ 12707 1
= 12708 1672
imp 12709 89
all 12710
imp 12711 89
+ 1677 12706
= 17 12713
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12712 12718
imp 12719 89
imp 12720 89
imp 1669 12721
imp 12722 89
imp 12723 89
imp 470 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 6455 12732
spec 1064 553 3194
spec 12733 5 12734
mp 1900 12735 3194
mp 11730 12705 12736
* 1223 112
s 12738
+ 12739 1
= 12740 2003
imp 12741 89
all 12742
imp 12743 89
+ 2008 12738
= 17 12745
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 12744 12750
imp 12751 89
imp 12752 89
imp 2000 12753
imp 12754 89
imp 12755 89
imp 470 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 6429 12764
spec 1064 247 3194
spec 12765 1 12766
mp 2391 12767 3194
mp 11703 12737 12768
* 11675 1153
* 12770 1769
= 12771 1
* 5 11672
* 12773 127
* 554 12774
* 1153 1
* 12776 112
* 248 12777
+ 12775 12778
* 17 1153
* 12780 247
* 1118 12781
* 11675 5
* 12783 127
* 554 12784
+ 12782 12785
= 12786 1
* 554 17
* 248 17
+ 12788 12789
* 1118 112
* 554 112
+ 12791 12792
* 193 112
= 12793 12794
= 1 968
= 1 12487
subst 12797 12485 590 3194 12606
refl 590
law 12799
subst 12796 590 12485 12798 12800
= 12793 1
+ 7837 3099
+ 17 12803
+ 17 12804
* 12486 17
* 12488 112
= 1 12807
= 12807 1
* 12493 17
+ 51 12497
* 12811 112
= 12812 1
* 51 17
* 4714 17
+ 12814 12815
* 51 112
* 12497 112
+ 12817 12818
= 12819 1
+ 17 12815
+ 112 12818
= 12822 113
= 12818 1
* 4697 17
+ 12814 12825
* 4705 112
+ 12817 12827
= 12828 1
+ 17 12825
+ 112 12827
= 12831 113
= 12827 1
+ 8155 10898
+ 10882 11469
= 12835 1
+ 7837 10898
* 112 553
+ 12838 11469
+ 12838 1
= 12839 12840
refl 12837
law 12842
subst 12841 10898 3099 11474 12843
+ 1 11469
= 12835 12845
refl 12834
law 12847
subst 12846 8155 7837 10888 12848
subst 12836 12837 12803 12844 12849
* 4705 1
+ 10865 10864
= 12851 12852
* 12530 1
+ 10864 59
= 12854 12855
all 12856
spec 80 247 3194
spec 12857 553 12858
spec 12853 17 12859
subst 12833 12834 12803 12850 12860
refl 12830
law 12862
subst 12832 12825 12803 12861 12863
+ 1 12827
= 12828 12865
spec 56 17 3194
refl 12826
law 12868
subst 12866 12814 17 12867 12869
subst 12829 12830 12804 12864 12870
* 12497 1
+ 55 12851
= 12872 12873
* 3064 1
+ 55 59
= 12875 12876
all 12877
spec 80 51 3194
spec 12878 4697 12879
spec 12874 17 12880
subst 12824 12826 12804 12871 12881
refl 12821
law 12883
subst 12823 12815 12804 12882 12884
+ 1 12818
= 12819 12886
refl 12816
law 12888
subst 12887 12814 17 12867 12889
subst 12820 12821 12805 12885 12890
* 12811 1
+ 55 12872
= 12892 12893
spec 12878 4714 12879
spec 12894 17 12895
subst 12813 12816 12805 12891 12896
= 12807 10900
refl 12806
law 12899
subst 12898 12486 12493 12611 12900
subst 12809 12810 12805 12897 12901
subst 12808 12806 12805 12902 12900
+ 17 3099
+ 17 7837
+ 12904 12905
+ 112 3114
+ 112 12838
+ 12907 12908
= 12909 1
+ 3099 12905
+ 17 12911
+ 3114 12908
+ 112 12913
= 12914 113
= 12913 1
+ 3099 7837
+ 17 12917
+ 3114 12838
+ 112 12919
= 12920 113
+ 1 3114
= 3115 12922
spec 15 3099 3194
spec 12923 7837 12924
refl 12918
law 12926
subst 12921 12917 12803 12925 12927
+ 3114 113
+ 112 3115
= 12929 12930
* 127 968
+ 12932 8
+ 12932 1
+ 5 12934
= 12933 12935
all 12936
spec 34 3099 3194
spec 12937 17 12938
spec 12931 7837 12939
subst 12916 12918 12804 12928 12940
refl 12912
law 12942
subst 12915 12911 12804 12941 12943
+ 12907 1
= 12945 12930
+ 127 5
+ 12947 1
+ 127 8
= 12948 12949
all 12950
spec 23 17 3194
spec 12951 3099 12952
spec 12946 12905 12953
subst 12910 12912 12805 12944 12954
+ 12904 12789
+ 12907 12792
= 12957 12945
= 12792 1
* 3478 17
* 3816 112
= 12961 1
+ 12814 8155
+ 12817 10882
= 12964 1
+ 17 8155
+ 112 10882
= 12967 113
refl 12966
law 12969
subst 12968 8155 7837 10888 12970
+ 1 10882
= 12964 12972
refl 12963
law 12974
subst 12973 12814 17 12867 12975
subst 12965 12966 12905 12971 12976
* 3816 1
+ 55 10865
= 12978 12979
spec 12878 247 12879
spec 12980 17 12981
subst 12962 12963 12905 12977 12982
= 12792 10900
refl 12789
law 12985
subst 12984 248 3478 12660 12986
subst 12959 12960 12905 12983 12987
refl 12956
law 12989
subst 12958 12789 12905 12988 12990
+ 1 12792
= 12793 12992
= 12791 1
* 3816 17
* 12568 112
= 12996 1
+ 12814 10898
+ 12817 11469
= 12999 1
+ 17 10898
+ 112 11469
= 13002 113
refl 13001
law 13004
subst 13003 10898 3099 11474 13005
= 12999 12845
refl 12998
law 13008
subst 13007 12814 17 12867 13009
subst 13000 13001 12904 13006 13010
* 12568 1
+ 55 10864
= 13012 13013
spec 12878 553 12879
spec 13014 17 13015
subst 12997 12998 12904 13011 13016
= 12791 10900
refl 12788
law 13019
subst 13018 554 3816 12604 13020
subst 12994 12995 12904 13017 13021
refl 12790
law 13023
subst 12993 12788 12904 13022 13024
subst 12802 12956 12906 12991 13025
subst 12802 12906 12805 12955 13026
subst 12802 12805 12806 12903 13027
subst 12795 12485 590 12801 13028
* 1118 1
+ 13030 12785
= 13031 12793
= 1 12781
+ 553 248
= 13034 590
imp 2262 1282
imp 2306 10682
imp 13037 89
imp 13038 89
imp 2270 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 2268 13053
imp 13054 89
imp 13036 13055
imp 13056 89
+ 590 554
= 13058 968
* 70 247
= 13060 112
imp 11812 13061
imp 1876 13062
imp 7421 13063
imp 13059 13064
imp 10975 13065
+ 968 1118
= 13067 1001
= 2501 127
imp 11939 13069
imp 2690 13070
imp 7509 13071
imp 13068 13072
imp 11006 13073
all 13074
+ 1001 1083
= 13076 1074
imp 12074 6472
imp 1364 13078
imp 1327 13079
imp 13077 13080
imp 11046 13081
all 13082
all 13083
imp 1179 1366
imp 2330 13085
imp 2306 13086
imp 2270 13087
imp 11111 13088
all 13089
all 13090
all 13091
spec 7743 127 7810
spec 13092 248 13093
spec 13084 17 13094
spec 13075 5 13095
spec 13066 11672 13096
mp 13057 13097 3194
= 13058 1
subst 12797 12485 4714 12608 12606
= 13058 2264
refl 13034
law 13102
subst 13101 248 3478 12660 13103
subst 13099 12616 4714 12631 13104
subst 13099 4714 12485 13100 13105
subst 13099 12485 590 3194 13106
mp 13035 13098 13107
mp 1876 13108 3194
mp 1900 13109 3194
mp 11703 13110 12768
refl 12774
law 13112
subst 13033 12774 17 13111 13113
* 554 1
+ 12791 13115
= 13116 12793
= 1 12784
= 12485 590
imp 9852 2229
imp 9883 6476
imp 13121 89
imp 13122 89
imp 2306 13123
imp 13124 89
imp 13125 89
imp 9859 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 9857 13140
imp 13141 89
imp 13120 13142
imp 13143 89
= 7299 1083
imp 13145 89
all 13146
imp 13147 89
imp 13148 1282
= 2258 1001
imp 13150 89
all 13151
imp 13152 89
= 11826 1336
imp 11851 1370
imp 13155 89
imp 13156 89
imp 7333 13157
imp 13158 89
imp 13159 89
imp 13154 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13153 13174
imp 13175 89
imp 13149 13176
imp 13177 89
= 12487 968
* 11813 127
= 13180 112
imp 6429 13181
imp 11757 13182
imp 7421 13183
imp 13179 13184
imp 13178 13185
= 7429 1223
imp 13187 89
all 13188
imp 13189 89
imp 13190 3097
= 7299 1074
imp 13192 89
all 13193
imp 13194 89
= 11952 1299
imp 12012 10951
imp 13197 89
imp 13198 89
imp 7463 13199
imp 13200 89
imp 13201 89
imp 13196 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13195 13216
imp 13217 89
imp 13191 13218
imp 13219 89
+ 1083 590
= 13221 1001
= 1622 127
imp 6455 13223
imp 9147 13224
imp 7509 13225
imp 13222 13226
imp 13220 13227
all 13228
= 7518 1594
imp 13230 89
all 13231
imp 13232 89
imp 13233 3112
= 7429 1215
imp 13235 89
all 13236
imp 13237 89
= 12086 1328
imp 12146 10982
imp 13240 89
imp 13241 89
imp 7552 13242
imp 13243 89
imp 13244 89
imp 13239 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13238 13259
imp 13260 89
imp 13234 13261
imp 13262 89
+ 1223 968
= 13264 1074
imp 7601 2502
imp 9784 13266
imp 1327 13267
imp 13265 13268
imp 13263 13269
all 13270
all 13271
= 7611 1559
imp 13273 89
all 13274
imp 13275 89
imp 13276 5214
= 7518 1336
imp 13278 89
all 13279
imp 13280 89
= 12195 1291
imp 12255 11022
imp 13283 89
imp 13284 89
imp 7645 13285
imp 13286 89
imp 13287 89
imp 13282 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13281 13302
imp 13303 89
imp 13277 13304
imp 13305 89
imp 1179 6472
imp 9883 13307
imp 2306 13308
imp 9859 13309
imp 13306 13310
all 13311
all 13312
all 13313
= 7677 1337
imp 13315 89
all 13316
imp 13317 89
imp 13318 1282
= 7611 1299
imp 13320 89
all 13321
imp 13322 89
= 12304 2271
imp 7711 12367
imp 13325 89
imp 13326 89
imp 13324 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13323 13341
imp 13342 89
imp 13319 13343
imp 13344 89
imp 11851 1527
imp 7333 13346
imp 13154 13347
imp 13345 13348
all 13349
all 13350
all 13351
all 13352
spec 7808 554 7809
spec 13353 112 13354
spec 13314 247 13355
spec 13272 17 13356
spec 13229 1153 13357
spec 13186 1 13358
mp 13144 13359 3194
mp 13119 13360 3194
mp 1876 13361 3194
mp 11730 13362 12736
mp 2391 13363 3194
refl 12777
law 13365
subst 13118 12777 17 13364 13366
subst 13117 17 12777 13367 13024
subst 13032 17 12774 13114 13368
subst 12787 12790 11675 13029 13369
* 5 112
* 1 13371
* 112 247
* 5 13373
* 1 13374
* 247 553
* 112 13376
* 5 13377
* 1 13378
* 5 12838
* 1 13380
* 127 247
* 5 13382
* 1 13383
* 127 13376
* 5 13385
* 1 13386
* 127 553
* 5 13388
* 1 13389
+ 13387 13390
+ 13384 13391
+ 8096 13392
+ 13381 13393
+ 13379 13394
+ 13375 13395
+ 13372 13396
= 1 12786
+ 13379 13381
+ 13375 13399
+ 13372 13400
+ 13393 13401
* 17 13376
* 5 13403
* 553 590
* 247 13405
* 17 13406
* 5 13407
* 247 590
* 17 13409
* 5 13410
+ 13408 13411
+ 13404 13412
+ 10875 13413
* 17 127
* 5 13415
* 17 13388
* 5 13417
* 127 13405
* 17 13419
* 5 13420
* 127 590
* 17 13422
* 5 13423
+ 13421 13424
+ 13418 13425
+ 13416 13426
+ 13414 13427
= 13428 1
+ 13381 13392
+ 13379 13430
+ 13375 13431
+ 13372 13432
+ 8096 13433
+ 13424 13413
+ 13421 13435
+ 13418 13436
+ 13416 13437
+ 10875 13438
= 13439 1
+ 8096 13432
+ 13372 13441
+ 10875 13437
+ 13416 13443
+ 13416 1
= 13444 13445
= 13443 1
+ 8096 13431
+ 13375 13448
+ 10875 13436
+ 13418 13450
+ 13418 1
= 13451 13452
= 13450 1
+ 8096 13430
+ 13379 13455
+ 10875 13435
+ 13421 13457
+ 13421 1
= 13458 13459
+ 13424 1
+ 10875 13461
+ 10875 1
+ 13424 13463
= 13462 13464
* 17 12838
+ 13466 8
+ 13466 1
+ 5 13468
= 13467 13469
all 13470
spec 34 8096 3194
spec 13471 13381 13472
spec 13465 13392 13473
refl 13456
law 13475
subst 13460 13455 13394 13474 13476
+ 10875 13459
+ 13421 13463
= 13478 13479
spec 13471 13379 13472
spec 13480 13430 13481
subst 13454 13456 13395 13477 13482
refl 13449
law 13484
subst 13453 13448 13395 13483 13485
+ 10875 13452
+ 13418 13463
= 13487 13488
spec 13471 13375 13472
spec 13489 13431 13490
subst 13447 13449 13396 13486 13491
refl 13442
law 13493
subst 13446 13441 13396 13492 13494
+ 10875 13445
+ 13416 13463
= 13496 13497
spec 13471 13372 13472
spec 13498 13432 13499
subst 13440 13442 13397 13495 13500
+ 13392 13401
+ 8096 13502
+ 13413 13427
+ 10875 13504
= 13505 13463
= 13504 1
+ 13381 13391
+ 13379 13508
+ 13375 13509
+ 13372 13510
+ 13384 13511
+ 13424 13412
+ 13421 13513
+ 13418 13514
+ 13416 13515
+ 13404 13516
= 13517 1
+ 13384 13510
+ 13372 13519
+ 13404 13515
+ 13416 13521
= 13522 13445
= 13521 1
+ 13384 13509
+ 13375 13525
+ 13404 13514
+ 13418 13527
= 13528 13452
= 13527 1
+ 13384 13508
+ 13379 13531
+ 13404 13513
+ 13421 13533
= 13534 13459
+ 13404 13461
+ 13404 1
+ 13424 13537
= 13536 13538
* 112 13405
* 17 13540
+ 13541 8
+ 13541 1
+ 5 13543
= 13542 13544
all 13545
spec 34 13384 3194
spec 13546 13381 13547
spec 13539 13391 13548
refl 13532
law 13550
subst 13535 13531 13430 13549 13551
+ 13404 13459
+ 13421 13537
= 13553 13554
spec 13546 13379 13547
spec 13555 13508 13556
subst 13530 13532 13431 13552 13557
refl 13526
law 13559
subst 13529 13525 13431 13558 13560
+ 13404 13452
+ 13418 13537
= 13562 13563
spec 13546 13375 13547
spec 13564 13509 13565
subst 13524 13526 13432 13561 13566
refl 13520
law 13568
subst 13523 13519 13432 13567 13569
+ 13404 13445
+ 13416 13537
= 13571 13572
spec 13546 13372 13547
spec 13573 13510 13574
subst 13518 13520 13433 13570 13575
+ 13391 13401
+ 13384 13577
+ 13412 13427
+ 13404 13579
= 13580 13537
= 13579 1
+ 13381 13390
+ 13379 13583
+ 13375 13584
+ 13372 13585
+ 13387 13586
+ 13424 13411
+ 13421 13588
+ 13418 13589
+ 13416 13590
+ 13408 13591
= 13592 1
+ 13387 13585
+ 13372 13594
+ 13408 13590
+ 13416 13596
= 13597 13445
= 13596 1
+ 13387 13584
+ 13375 13600
+ 13408 13589
+ 13418 13602
= 13603 13452
= 13602 1
+ 13387 13583
+ 13379 13606
+ 13408 13588
+ 13421 13608
= 13609 13459
+ 13408 13461
+ 13408 1
+ 13424 13612
= 13611 13613
* 590 968
* 553 13615
* 112 13616
* 17 13617
+ 13618 8
+ 13618 1
+ 5 13620
= 13619 13621
all 13622
spec 34 13387 3194
spec 13623 13381 13624
spec 13614 13390 13625
refl 13607
law 13627
subst 13610 13606 13508 13626 13628
+ 13408 13459
+ 13421 13612
= 13630 13631
spec 13623 13379 13624
spec 13632 13583 13633
subst 13605 13607 13509 13629 13634
refl 13601
law 13636
subst 13604 13600 13509 13635 13637
+ 13408 13452
+ 13418 13612
= 13639 13640
spec 13623 13375 13624
spec 13641 13584 13642
subst 13599 13601 13510 13638 13643
refl 13595
law 13645
subst 13598 13594 13510 13644 13646
+ 13408 13445
+ 13416 13612
= 13648 13649
spec 13623 13372 13624
spec 13650 13585 13651
subst 13593 13595 13511 13647 13652
+ 13390 13401
+ 13387 13654
+ 13411 13427
+ 13408 13656
= 13657 13612
= 13656 1
+ 13390 13400
+ 13372 13660
+ 13411 13426
+ 13416 13662
= 13663 13445
= 13662 1
+ 13390 13399
+ 13375 13666
+ 13411 13425
+ 13418 13668
= 13669 13452
= 13668 1
+ 13390 13381
+ 13379 13672
+ 13411 13424
+ 13421 13674
= 13675 13459
+ 13411 1
+ 1 13411
= 13677 13678
spec 15 13390 3194
spec 13679 13381 13680
refl 13673
law 13682
subst 13676 13672 13583 13681 13683
+ 13411 13459
+ 13421 13677
= 13685 13686
* 553 968
* 112 13688
* 17 13689
+ 13690 8
+ 13690 1
+ 5 13692
= 13691 13693
all 13694
spec 34 13390 3194
spec 13695 13379 13696
spec 13687 13381 13697
subst 13671 13673 13584 13684 13698
refl 13667
law 13700
subst 13670 13666 13584 13699 13701
+ 13411 13452
+ 13418 13677
= 13703 13704
spec 13695 13375 13696
spec 13705 13399 13706
subst 13665 13667 13585 13702 13707
refl 13661
law 13709
subst 13664 13660 13585 13708 13710
+ 13411 13445
+ 13416 13677
= 13712 13713
spec 13695 13372 13696
spec 13714 13400 13715
subst 13659 13661 13586 13711 13716
refl 13655
law 13718
subst 13658 13654 13586 13717 13719
+ 13412 1
+ 13408 13677
= 13721 13722
+ 13618 5
+ 13724 1
= 13725 13619
all 13726
spec 23 13387 3194
spec 13727 13390 13728
spec 13723 13401 13729
subst 13582 13655 13587 13720 13730
subst 13582 13587 13511 13653 13731
refl 13578
law 13733
subst 13581 13577 13511 13732 13734
+ 13413 1
+ 13404 13721
= 13736 13737
+ 13541 5
+ 13739 1
= 13740 13542
all 13741
spec 23 13384 3194
spec 13742 13391 13743
spec 13738 13401 13744
subst 13507 13578 13512 13735 13745
subst 13507 13512 13433 13576 13746
refl 13503
law 13748
subst 13506 13502 13433 13747 13749
+ 13414 1
+ 10875 13736
= 13751 13752
+ 13466 5
+ 13754 1
= 13755 13467
all 13756
spec 23 8096 3194
spec 13757 13392 13758
spec 13753 13401 13759
subst 13429 13503 13434 13750 13760
subst 13429 13434 13397 13501 13761
+ 13393 12778
+ 13414 12785
= 13764 13751
= 12785 1
+ 13372 13381
* 3478 13767
+ 13416 13424
* 3816 13769
= 13770 1
+ 13375 13379
+ 13767 13772
+ 13418 13421
+ 13769 13774
= 13775 1
+ 13381 13772
+ 13372 13777
+ 13424 13774
+ 13416 13779
= 13780 13445
= 13779 1
+ 13381 13379
+ 13375 13783
+ 13424 13421
+ 13418 13785
= 13786 13452
+ 1 13424
= 13461 13788
spec 15 13381 3194
spec 13789 13379 13790
refl 13784
law 13792
subst 13787 13783 13399 13791 13793
+ 13424 13452
+ 13418 13461
= 13795 13796
* 247 968
* 112 13798
* 17 13799
+ 13800 8
+ 13800 1
+ 5 13802
= 13801 13803
all 13804
spec 34 13381 3194
spec 13805 13375 13806
spec 13797 13379 13807
subst 13782 13784 13400 13794 13808
refl 13778
law 13810
subst 13781 13777 13400 13809 13811
+ 13769 1
+ 13416 13461
= 13813 13814
* 17 13373
+ 13816 5
+ 13817 1
+ 13816 8
= 13818 13819
all 13820
spec 23 13372 3194
spec 13821 13381 13822
spec 13815 13772 13823
subst 13776 13778 13401 13812 13824
* 51 13767
* 247 13767
+ 13826 13827
* 51 13769
* 553 13769
+ 13829 13830
= 13831 1
+ 13767 13827
+ 13769 13830
= 13834 13813
= 13830 1
* 247 13372
* 247 13381
+ 13837 13838
* 553 13416
* 553 13424
+ 13840 13841
= 13842 1
+ 13375 13838
+ 13418 13841
= 13845 13452
= 13841 1
* 247 13380
* 1 13848
* 553 13423
* 5 13850
= 13851 59
= 13850 1
* 247 12838
* 5 13854
* 553 13422
* 17 13856
= 13857 70
= 13856 1
* 13373 553
* 13388 1
* 127 10865
= 13861 13862
all 8177
spec 86 112 3194
spec 13864 247 13865
spec 13863 553 13866
* 247 112
* 13868 553
* 553 127
* 13870 590
= 13871 11458
spec 10886 112 10887
refl 13869
law 13874
subst 13872 13868 13373 13873 13875
= 1 13871
* 13870 1
* 553 6467
= 13878 13879
spec 10914 112 10915
spec 13880 553 13881
subst 13877 13869 13854 13882 13875
subst 13859 13869 13860 13876 13883
subst 13859 13860 13377 13867 13884
refl 13855
law 13886
subst 13858 13854 13377 13885 13887
* 3199 12838
spec 10895 12838 10896
* 4450 12838
* 10898 13422
* 1 13422
= 13892 13893
refl 13891
law 13895
subst 13894 4450 3199 10902 13896
= 1 13892
spec 10909 12838 10916
subst 13898 13891 13848 13899 13896
subst 13853 13891 13889 13897 13900
subst 13853 13889 13855 13890 13901
subst 13853 13855 13378 13888 13902
refl 13849
law 13904
subst 13852 13848 13378 13903 13905
* 8112 13380
* 11478 1
* 5 10865
= 13908 13909
spec 85 247 8108
spec 13910 13380 13911
* 7836 13380
* 8178 13423
* 1 13423
= 13914 13915
spec 10886 1 10887
refl 13913
law 13918
subst 13916 7836 8112 13917 13919
= 1 13914
spec 10914 1 10915
spec 8181 13380 13922
subst 13921 13913 13838 13923 13919
subst 13847 13913 13907 13920 13924
subst 13847 13907 13849 13912 13925
subst 13847 13849 13379 13906 13926
refl 13844
law 13928
subst 13846 13838 13379 13927 13929
+ 1 13841
= 13842 13931
= 13840 1
* 247 13371
* 1 13934
* 553 13415
* 5 13936
= 13937 59
= 13936 1
* 5 13868
* 17 13870
= 13941 70
refl 13940
law 13943
subst 13942 13868 13373 13873 13944
* 3199 112
spec 10895 112 10896
* 4450 112
* 10898 127
= 13949 8099
refl 13948
law 13951
subst 13950 4450 3199 10902 13952
= 1 13949
spec 10909 112 10916
subst 13954 13948 13934 13955 13952
subst 13939 13948 13946 13953 13956
subst 13939 13946 13940 13947 13957
subst 13939 13940 13374 13945 13958
refl 13935
law 13960
subst 13938 13934 13374 13959 13961
* 8112 13371
spec 13910 13371 13911
* 7836 13371
* 8178 13415
* 1 13415
= 13966 13967
refl 13965
law 13969
subst 13968 7836 8112 13917 13970
= 1 13966
spec 8181 13371 13922
subst 13972 13965 13837 13973 13970
subst 13933 13965 13963 13971 13974
subst 13933 13963 13935 13964 13975
subst 13933 13935 13375 13962 13976
refl 13839
law 13978
subst 13932 13837 13375 13977 13979
subst 13843 13844 13772 13930 13980
* 553 13445
+ 13840 10865
= 13982 13983
* 590 8
+ 10910 10864
= 13985 13986
all 13987
spec 74 247 3194
spec 13988 13372 13989
spec 13984 13381 13990
subst 13836 13839 13772 13981 13991
refl 13833
law 13993
subst 13835 13827 13772 13992 13994
+ 1 13830
= 13831 13996
= 13829 1
* 51 13372
* 51 13381
+ 13999 14000
* 51 13416
* 51 13424
+ 14002 14003
= 14004 1
+ 13372 14000
+ 13416 14003
= 14007 13445
spec 56 13381 3194
refl 14006
law 14010
subst 14008 14000 13381 14009 14011
+ 1 14003
= 14004 14013
spec 56 13372 3194
refl 14001
law 14016
subst 14014 13999 13372 14015 14017
subst 14005 14006 13767 14012 14018
* 51 13445
+ 14002 55
= 14020 14021
* 51 8
+ 456 55
= 14023 14024
all 14025
spec 74 51 3194
spec 14026 13372 14027
spec 14022 13381 14028
subst 13998 14001 13767 14019 14029
refl 13828
law 14031
subst 13997 13826 13767 14030 14032
subst 13832 13833 13773 13995 14033
spec 12980 13767 12981
subst 13771 13828 13773 14034 14035
subst 13771 13773 13401 13825 14036
* 3478 12777
* 3816 12784
= 14039 12978
= 12784 1
* 1 11478
+ 64 14042
* 14043 112
* 5 11480
+ 8104 14045
* 14046 127
= 14047 1
* 64 112
* 14042 112
+ 14049 14050
* 8104 127
* 14045 127
+ 14052 14053
= 14054 1
+ 13372 14050
+ 13416 14053
= 14057 13445
= 14053 1
* 11478 112
* 1 14060
* 11480 127
* 5 14062
= 14063 59
= 14062 1
* 5 10882
* 590 127
* 17 14067
= 14068 70
spec 11472 112 11473
refl 14066
law 14071
subst 14069 10882 12838 14070 14072
spec 11483 112 11484
subst 14065 14066 13380 14073 14074
refl 14061
law 14076
subst 14064 14060 13380 14075 14077
* 14045 1
* 5 11481
= 14079 14080
spec 85 11478 8108
spec 14081 112 14082
subst 14059 14061 13381 14078 14083
refl 14056
law 14085
subst 14058 14050 13381 14084 14086
+ 1 14053
= 14054 14088
spec 8107 112 8109
refl 14051
law 14091
subst 14089 14049 13372 14090 14092
subst 14055 14056 13767 14087 14093
* 14046 1
+ 8105 14079
= 14095 14096
+ 10879 5
* 14098 1
+ 10932 59
= 14099 14100
all 14101
spec 80 64 3194
spec 14102 14042 14103
spec 14097 112 14104
subst 14048 14051 13767 14094 14105
= 12784 8099
= 12783 1
+ 5 11478
* 14109 1
+ 17 11480
* 14111 5
= 14112 1
+ 59 13908
* 11480 5
+ 69 14115
= 14116 1
+ 64 13908
+ 8104 14115
+ 8104 1
= 14119 14120
= 14115 1
* 5 10885
* 5 590
* 17 14124
= 14125 1
* 64 553
spec 8107 553 8109
* 69 590
= 14129 11458
refl 2501
law 14131
subst 14130 59 64 8117 14132
= 1 14129
spec 84 553 8127
subst 14134 2501 14123 14135 14132
subst 14126 2501 14127 14133 14136
subst 14126 14127 14042 14128 14137
* 17 10910
= 14139 70
spec 11472 1 11473
refl 13909
law 14142
subst 14140 10865 10885 14141 14143
spec 11483 1 11484
subst 14122 13909 14123 14144 14145
subst 14122 14123 14042 14138 14146
refl 14118
law 14148
subst 14121 13908 14042 14147 14149
+ 1 14115
= 14116 14151
refl 14114
law 14153
subst 14152 59 64 8117 14154
subst 14117 14118 14043 14150 14155
* 14111 1
+ 70 11481
= 14157 14158
* 135 1
+ 696 59
= 14160 14161
all 14162
spec 80 5 3194
spec 14163 11478 14164
spec 14159 1 14165
subst 14113 14114 14043 14156 14166
= 12783 64
= 11675 1
* 3816 5
* 12568 17
= 14171 1
+ 456 8178
+ 12814 11487
= 14174 1
+ 5 8178
+ 17 11487
= 14177 25
refl 14176
law 14179
subst 14178 8178 11478 11490 14180
+ 1 11487
= 14174 14182
spec 56 5 3194
refl 14173
law 14185
subst 14183 456 5 14184 14186
subst 14175 14176 14109 14181 14187
spec 13014 5 13015
subst 14172 14173 14109 14188 14189
= 11675 8114
refl 1153
law 14192
subst 14191 554 3816 12604 14193
subst 14169 14170 14109 14190 14194
refl 12776
law 14196
subst 14168 1153 14109 14195 14197
subst 14108 14110 14043 14167 14198
subst 14107 12776 14043 14199 13366
subst 14041 14044 13767 14106 14200
refl 14038
law 14202
subst 14040 12777 13767 14201 14203
* 1 12784
= 12785 14205
refl 12778
law 14207
subst 14206 248 3478 12660 14208
subst 13766 14038 13768 14204 14209
subst 13766 13768 13401 14037 14210
refl 13763
law 14212
subst 13765 12778 13401 14211 14213
+ 1 12785
= 12786 14215
= 12782 1
+ 8096 13384
* 3816 14218
+ 10875 13404
* 12568 14220
= 14221 1
+ 14218 13391
+ 14220 1
+ 10875 13537
= 14224 14225
spec 13757 13384 13758
spec 14226 13391 14227
* 51 14218
* 553 14218
+ 14229 14230
* 51 14220
* 590 14220
+ 14232 14233
= 14234 1
+ 14218 14230
+ 14220 14233
= 14237 14224
= 14233 1
+ 13390 13387
spec 13679 13387 13680
* 553 8096
* 553 13384
+ 14242 14243
* 590 10875
* 590 13404
+ 14245 14246
= 14247 1
+ 13390 14243
+ 13411 14246
= 14250 13677
= 14246 1
* 553 13383
* 1 14253
* 590 13403
* 5 14255
= 14256 59
= 14255 1
* 553 13382
* 5 14259
* 590 13376
* 17 14261
= 14262 70
= 14261 1
* 553 247
* 127 14265
* 590 553
* 247 14267
= 14268 7836
spec 11472 247 11473
refl 14266
law 14271
subst 14269 14265 13376 14270 14272
* 13388 247
* 13409 1
* 247 10864
= 14275 14276
spec 8182 553 8183
spec 14277 247 14278
* 13870 247
* 590 247
* 14281 553
= 14282 10885
spec 11472 127 11473
refl 14280
law 14285
subst 14283 13870 13388 14284 14286
= 1 14282
* 14281 1
* 590 7836
= 14289 14290
spec 11502 127 11503
spec 14291 247 14292
subst 14288 14280 14259 14293 14286
subst 14264 14280 14274 14287 14294
subst 14264 14274 14266 14279 14295
subst 14264 14266 13385 14273 14296
refl 14260
law 14298
subst 14263 14259 13385 14297 14299
* 11478 13382
spec 11483 13382 11484
* 8178 13382
* 11487 13376
* 1 13376
= 14304 14305
refl 14303
law 14307
subst 14306 8178 11478 11490 14308
= 1 14304
spec 11497 13382 11504
subst 14310 14303 14253 14311 14308
subst 14258 14303 14301 14309 14312
subst 14258 14301 14260 14302 14313
subst 14258 14260 13386 14300 14314
refl 14254
law 14316
subst 14257 14253 13386 14315 14317
* 10885 13383
* 14124 1
* 5 10864
= 14320 14321
spec 85 553 8108
spec 14322 13383 14323
* 10865 13383
* 10910 13403
* 1 13403
= 14326 14327
refl 14325
law 14329
subst 14328 10865 10885 14141 14330
= 1 14326
spec 11502 1 11503
spec 10913 13383 14333
subst 14332 14325 14243 14334 14330
subst 14252 14325 14319 14331 14335
subst 14252 14319 14254 14324 14336
subst 14252 14254 13387 14318 14337
refl 14249
law 14339
subst 14251 14243 13387 14338 14340
+ 1 14246
= 14247 14342
= 14245 1
* 553 7363
* 1 14345
* 590 7837
* 5 14347
= 14348 59
= 14347 1
* 5 13870
* 17 14281
= 14352 70
refl 14351
law 14354
subst 14353 13870 13388 14284 14355
* 11478 127
spec 11483 127 11484
* 8178 127
* 11487 247
= 14360 8112
refl 14359
law 14362
subst 14361 8178 11478 11490 14363
= 1 14360
spec 11497 127 11504
subst 14365 14359 14345 14366 14363
subst 14350 14359 14357 14364 14367
subst 14350 14357 14351 14358 14368
subst 14350 14351 13389 14356 14369
refl 14346
law 14371
subst 14349 14345 13389 14370 14372
* 10885 7363
spec 14322 7363 14323
* 10865 7363
* 10910 7837
* 1 7837
= 14377 14378
refl 14376
law 14380
subst 14379 10865 10885 14141 14381
= 1 14377
spec 10913 7363 14333
subst 14383 14376 14242 14384 14381
subst 14344 14376 14374 14382 14385
subst 14344 14374 14346 14375 14386
subst 14344 14346 13390 14373 14387
refl 14244
law 14389
subst 14343 14242 13390 14388 14390
subst 14248 14249 14240 14341 14391
* 590 13463
+ 14245 10864
= 14393 14394
* 968 8
* 968 1
+ 11498 14397
= 14396 14398
all 14399
spec 74 553 3194
spec 14400 8096 14401
spec 14395 13384 14402
subst 14239 14244 14240 14392 14403
subst 14239 14240 13391 14241 14404
refl 14236
law 14406
subst 14238 14230 13391 14405 14407
+ 1 14233
= 14234 14409
= 14232 1
* 51 8096
* 51 13384
+ 14412 14413
* 51 10875
* 51 13404
+ 14415 14416
= 14417 1
+ 8096 14413
+ 10875 14416
= 14420 13463
spec 56 13384 3194
refl 14419
law 14423
subst 14421 14413 13384 14422 14424
+ 1 14416
= 14417 14426
spec 56 8096 3194
refl 14414
law 14429
subst 14427 14412 8096 14428 14430
subst 14418 14419 14218 14425 14431
* 51 13463
+ 14415 55
= 14433 14434
spec 14026 8096 14027
spec 14435 13384 14436
subst 14411 14414 14218 14432 14437
refl 14231
law 14439
subst 14410 14229 14218 14438 14440
subst 14235 14236 14223 14408 14441
spec 13014 14218 13015
subst 14222 14231 14223 14442 14443
subst 14222 14223 13393 14228 14444
* 3816 12774
* 12568 12781
= 14447 13012
= 12781 1
* 1 3199
+ 64 14450
* 14451 127
+ 8104 11454
* 14453 247
= 14454 1
* 14450 127
+ 8103 14456
* 11454 247
+ 10931 14458
= 14459 1
+ 8096 14456
+ 10875 14458
= 14462 13463
= 14458 1
* 3199 127
* 1 14465
* 3099 247
* 5 14467
= 14468 59
= 14467 1
* 5 7361
* 17 14265
= 14472 70
spec 10886 127 10887
refl 14471
law 14475
subst 14473 7361 13382 14474 14476
spec 10895 127 10896
subst 14470 14471 13383 14477 14478
refl 14466
law 14480
subst 14469 14465 13383 14479 14481
* 11454 1
* 5 10893
= 14483 14484
spec 85 3199 8108
spec 14485 127 14486
subst 14464 14466 13384 14482 14487
refl 14461
law 14489
subst 14463 14456 13384 14488 14490
+ 1 14458
= 14459 14492
refl 14457
law 14494
subst 14493 8103 8096 8110 14495
subst 14460 14461 14218 14491 14496
* 14453 1
+ 8105 14483
= 14498 14499
spec 14102 14450 14103
spec 14500 127 14501
subst 14455 14457 14218 14497 14502
= 12781 8112
= 12780 1
+ 1 8112
* 5 14506
* 17 14109
= 14508 1
* 5 8112
+ 59 14510
* 17 11478
+ 69 14512
= 14513 1
+ 64 14510
+ 8104 14512
= 14516 14120
= 14512 1
* 64 247
spec 8107 247 8109
= 10869 10885
refl 1622
law 14522
subst 14521 59 64 8117 14523
= 1 10869
spec 84 247 8127
subst 14525 1622 14510 14526 14523
subst 14518 1622 14519 14524 14527
subst 14518 14519 14450 14520 14528
refl 14515
law 14530
subst 14517 14510 14450 14529 14531
+ 1 14512
= 14513 14533
refl 14511
law 14535
subst 14534 59 64 8117 14536
subst 14514 14515 14451 14532 14537
* 112 8
+ 148 696
= 14539 14540
all 14541
spec 74 5 3194
spec 14542 1 14543
spec 72 8112 14544
subst 14509 14511 14451 14538 14545
= 12780 70
= 1153 1
* 3478 1
= 14170 1
+ 55 7836
= 14173 1
+ 1 7836
= 14176 8
refl 14553
law 14555
subst 14554 7836 8112 13917 14556
+ 1 8178
= 14173 14558
spec 56 1 3194
refl 14551
law 14561
subst 14559 55 1 14560 14562
subst 14552 14553 14506 14557 14563
spec 12980 1 12981
subst 14550 14551 14506 14564 14565
= 1153 64
refl 11672
law 14568
subst 14567 248 3478 12660 14569
subst 14548 14549 14506 14566 14570
refl 12773
law 14572
subst 14547 11672 14506 14571 14573
subst 14505 14507 14451 14546 14574
subst 14504 12773 14451 14575 13113
subst 14449 14452 14218 14503 14576
refl 14446
law 14578
subst 14448 12774 14218 14577 14579
* 1 12781
= 12782 14581
refl 12775
law 14583
subst 14582 554 3816 12604 14584
subst 14217 14446 14219 14580 14585
subst 14217 14219 13393 14445 14586
refl 12779
law 14588
subst 14216 12775 13393 14587 14589
subst 12787 13763 13402 14214 14590
subst 12787 13402 13397 13762 14591
subst 13398 12779 13397 14592 14589
* 5 13376
* 1 14594
+ 14595 14042
+ 14450 14596
+ 64 14597
* 14598 4882
* 17 13405
* 5 14600
+ 14601 14045
+ 11454 14602
+ 8104 14603
* 14604 4696
= 14605 1
+ 13372 8096
+ 14607 13432
+ 13416 10875
+ 14609 13437
= 14610 1
+ 14609 1
= 14612 13497
spec 13821 8096 13822
spec 14613 13432 14614
subst 14611 13442 13397 13495 14615
* 64 4882
* 14597 4882
+ 14617 14618
* 8104 4696
* 14603 4696
+ 14620 14621
= 14622 1
+ 14607 14618
+ 14609 14621
= 14625 14612
= 14621 1
+ 13375 13384
+ 14628 13509
+ 13418 13404
+ 14630 13514
= 14631 1
+ 14630 1
= 14633 13563
* 112 13409
* 17 14635
+ 14636 5
+ 14637 1
+ 14636 8
= 14638 14639
all 14640
spec 23 13375 3194
spec 14641 13384 14642
spec 14634 13509 14643
subst 14632 13526 13432 13561 14644
* 14450 4882
* 14596 4882
+ 14646 14647
* 11454 4696
* 14602 4696
+ 14649 14650
= 14651 1
+ 14628 14647
+ 14630 14650
= 14654 14633
= 14650 1
+ 13379 13387
+ 14657 13583
+ 13421 13408
+ 14659 13588
= 14660 1
+ 14659 1
= 14662 13631
* 247 13615
* 112 14664
* 17 14665
+ 14666 5
+ 14667 1
+ 14666 8
= 14668 14669
all 14670
spec 23 13379 3194
spec 14671 13387 14672
spec 14663 13583 14673
subst 14661 13607 13509 13629 14674
* 14595 4882
* 14042 4882
+ 14676 14677
* 14601 4696
* 14045 4696
+ 14679 14680
= 14681 1
+ 14657 14677
+ 14659 14680
= 14684 14662
= 14680 1
* 14042 127
+ 14050 14687
* 14045 247
+ 14053 14689
= 14690 1
+ 13381 14687
+ 13424 14689
= 14693 13461
= 14689 1
* 1 14357
* 11480 247
* 5 14697
= 14698 59
= 14697 1
subst 14700 14351 13389 14356 14358
refl 14696
law 14702
subst 14699 14357 13389 14701 14703
spec 14081 127 14082
subst 14695 14696 13390 14704 14705
refl 14692
law 14707
subst 14694 14687 13390 14706 14708
+ 1 14689
= 14690 14710
refl 14688
law 14712
subst 14711 14050 13381 14084 14713
subst 14691 14692 13583 14709 14714
* 14045 128
+ 14053 14079
= 14716 14717
* 112 968
* 17 14719
* 14720 8
* 14720 5
* 14720 1
+ 14722 14723
= 14721 14724
all 14725
spec 74 14042 3194
spec 14726 112 14727
spec 14718 127 14728
subst 14686 14688 13583 14715 14729
refl 14683
law 14731
subst 14685 14677 13583 14730 14732
+ 1 14680
= 14681 14734
= 14679 1
* 14595 112
* 14595 127
+ 14737 14738
* 14601 127
* 14601 247
+ 14740 14741
= 14742 1
+ 13379 14738
+ 13421 14741
= 14745 13459
= 14741 1
* 14594 127
* 1 14748
* 14600 247
* 5 14750
= 14751 59
= 14750 1
* 13376 127
* 5 14754
* 13405 247
* 17 14756
= 14757 70
= 14756 1
* 247 13388
* 553 13409
= 14761 1
* 13382 553
* 13376 1
* 247 10865
= 14764 14765
spec 8182 247 8183
spec 14766 553 14767
* 7361 553
* 14265 590
= 14770 11458
refl 14769
law 14772
subst 14771 7361 13382 14474 14773
= 1 14770
* 14265 1
* 553 7836
= 14776 14777
spec 10914 127 10915
spec 14778 553 14779
subst 14775 14769 14760 14780 14773
subst 14762 14769 14763 14774 14781
subst 14762 14763 13385 14768 14782
* 247 13870
* 553 14281
= 14785 10865
refl 14784
law 14787
subst 14786 13870 13388 14284 14788
* 13405 1
* 553 10864
= 14790 14791
spec 10914 553 10915
spec 14792 127 14793
subst 14759 14784 14760 14789 14794
subst 14759 14760 13385 14783 14795
refl 14755
law 14797
subst 14758 14754 13385 14796 14798
* 14600 1
* 17 14790
= 14800 14801
spec 8125 13376 8126
spec 14802 127 14803
subst 14753 14755 13386 14799 14804
refl 14749
law 14806
subst 14752 14748 13386 14805 14807
* 14601 1
* 5 14800
= 14809 14810
spec 85 14594 8108
spec 14811 127 14812
subst 14747 14749 13387 14808 14813
refl 14744
law 14815
subst 14746 14738 13387 14814 14816
+ 1 14741
= 14742 14818
= 14740 1
* 14594 112
* 1 14821
* 14600 127
* 5 14823
= 14824 59
= 14823 1
* 13376 112
* 5 14827
* 13405 127
* 17 14829
= 14830 70
= 14829 1
* 247 10882
* 553 14067
= 14834 10865
refl 14833
law 14836
subst 14835 10882 12838 14070 14837
spec 14792 112 14793
subst 14832 14833 13854 14838 14839
subst 14832 13854 13377 13885 14840
refl 14828
law 14842
subst 14831 14827 13377 14841 14843
spec 14802 112 14803
subst 14826 14828 13378 14844 14845
refl 14822
law 14847
subst 14825 14821 13378 14846 14848
spec 14811 112 14812
subst 14820 14822 13379 14849 14850
refl 14739
law 14852
subst 14819 14737 13379 14851 14853
subst 14743 14744 14657 14817 14854
* 14601 128
+ 14740 14809
= 14856 14857
* 112 13615
* 17 14859
* 14860 8
* 14860 5
* 14860 1
+ 14862 14863
= 14861 14864
all 14865
spec 74 14595 3194
spec 14866 112 14867
spec 14858 127 14868
subst 14736 14739 14657 14855 14869
refl 14678
law 14871
subst 14735 14676 14657 14870 14872
subst 14682 14683 14658 14733 14873
* 14602 1
+ 14809 14079
= 14875 14876
+ 14860 5
* 14878 1
+ 14863 59
= 14879 14880
all 14881
spec 80 14595 3194
spec 14882 14042 14883
spec 14877 4882 14884
subst 14656 14678 14658 14874 14885
subst 14656 14658 13509 14675 14886
refl 14653
law 14888
subst 14655 14647 13509 14887 14889
+ 1 14650
= 14651 14891
= 14649 1
* 14450 112
+ 14894 14456
* 11454 127
+ 14896 14458
= 14897 1
+ 13375 14456
+ 13418 14458
= 14900 13452
refl 14899
law 14902
subst 14901 14456 13384 14488 14903
= 14897 14492
= 14896 1
* 1 13946
* 3099 127
* 5 14908
= 14909 59
= 14908 1
subst 14911 13940 13374 13945 13947
refl 14907
law 14913
subst 14910 13946 13374 14912 14914
spec 14485 112 14486
subst 14906 14907 13375 14915 14916
refl 14895
law 14918
subst 14905 14894 13375 14917 14919
subst 14898 14899 14628 14904 14920
* 11454 128
+ 14896 14483
= 14922 14923
* 17 3114
* 14925 8
* 14925 5
* 14925 1
+ 14927 14928
= 14926 14929
all 14930
spec 74 14450 3194
spec 14931 112 14932
spec 14924 127 14933
subst 14893 14895 14628 14921 14934
refl 14648
law 14936
subst 14892 14646 14628 14935 14937
subst 14652 14653 14629 14890 14938
* 14603 1
+ 14483 14875
= 14940 14941
+ 14925 5
* 14943 1
+ 14928 59
= 14944 14945
all 14946
spec 80 14450 3194
spec 14947 14596 14948
spec 14942 4882 14949
subst 14627 14648 14629 14939 14950
subst 14627 14629 13432 14645 14951
refl 14624
law 14953
subst 14626 14618 13432 14952 14954
+ 1 14621
= 14622 14956
= 14620 1
+ 14049 8103
+ 14052 10931
= 14960 1
+ 13372 8103
+ 13416 10931
= 14963 13445
refl 14962
law 14965
subst 14964 8103 8096 8110 14966
+ 1 10931
= 14960 14968
refl 14959
law 14970
subst 14969 14049 13372 14090 14971
subst 14961 14962 14607 14967 14972
* 8104 128
+ 14052 8105
= 14974 14975
* 10879 8
* 10879 5
+ 14978 10932
= 14977 14979
all 14980
spec 74 64 3194
spec 14981 112 14982
spec 14976 127 14983
subst 14958 14959 14607 14973 14984
refl 14619
law 14986
subst 14957 14617 14607 14985 14987
subst 14623 14624 14608 14955 14988
* 14604 1
+ 8105 14940
= 14990 14991
spec 14102 14597 14103
spec 14992 4882 14993
subst 14606 14619 14608 14989 14994
subst 14606 14608 13397 14616 14995
* 14598 1072
* 14604 1769
= 14998 14990
refl 14997
law 15000
subst 14999 1072 4882 5623 15001
* 1 1769
= 12771 15003
= 12770 1
* 14109 14506
* 14111 14109
= 15007 1
+ 14451 14596
+ 14453 1
+ 11454 1
+ 8104 15011
= 15010 15012
+ 14098 1
+ 10879 8
= 15014 15015
all 15016
spec 23 64 3194
spec 15017 14450 15018
spec 15013 14596 15019
* 11478 14506
+ 14507 15021
* 11480 14109
+ 14508 15023
= 15024 1
+ 14451 15021
+ 14453 15023
= 15027 15010
= 15023 1
+ 14042 14595
+ 14045 1
+ 1 14045
= 15031 15032
spec 15 14042 3194
spec 15033 14595 15034
* 11478 8112
+ 13908 15036
* 11480 11478
+ 14115 15038
= 15039 1
+ 14042 15036
+ 14045 15038
= 15042 15031
= 15038 1
* 5 14305
* 5 13405
* 17 15046
= 15047 1
* 64 13376
spec 8107 13376 8109
* 59 13376
* 69 13405
* 1 13405
= 15052 15053
refl 15051
law 15055
subst 15054 59 64 8117 15056
= 1 15052
spec 84 13376 8127
subst 15058 15051 15045 15059 15056
subst 15048 15051 15049 15057 15060
subst 15048 15049 14595 15050 15061
* 553 8112
* 5 15063
* 590 11478
* 17 15065
= 15066 70
= 15065 1
* 1 14265
* 5 14267
= 15070 59
refl 15069
law 15072
subst 15071 14265 13376 14270 15073
* 10885 247
spec 14322 247 14323
* 10865 247
* 10910 553
= 15078 10885
refl 15077
law 15080
subst 15079 10865 10885 14141 15081
= 1 15078
spec 10913 247 14333
subst 15083 15077 15063 15084 15081
subst 15068 15077 15075 15082 15085
subst 15068 15075 15069 15076 15086
subst 15068 15069 14305 15074 15087
refl 15064
law 15089
subst 15067 15063 14305 15088 15090
spec 11483 8112 11484
subst 15044 15064 15045 15091 15092
subst 15044 15045 14595 15062 15093
refl 15041
law 15095
subst 15043 15036 14595 15094 15096
+ 1 15038
= 15039 15098
refl 15037
law 15100
subst 15099 13908 14042 14147 15101
subst 15040 15041 15030 15097 15102
* 11480 8
+ 14115 11481
= 15104 15105
* 14719 8
* 14719 5
* 14719 1
+ 15108 15109
= 15107 15110
all 15111
spec 74 11478 3194
spec 15112 1 15113
spec 15106 8112 15114
subst 15029 15037 15030 15103 15115
subst 15029 15030 14596 15035 15116
refl 15026
law 15118
subst 15028 15021 14596 15117 15119
+ 1 15023
= 15024 15121
refl 15022
law 15123
subst 15122 14507 14451 14546 15124
subst 15025 15026 15009 15120 15125
spec 14159 14506 14165
subst 15008 15022 15009 15126 15127
subst 15008 15009 14598 15020 15128
* 14109 11672
* 14111 1153
= 15131 14157
refl 15130
law 15133
subst 15132 11672 14506 14571 15134
* 1 1153
= 12770 15136
refl 11673
law 15138
subst 15137 1153 14109 14195 15139
subst 15005 15130 15006 15135 15140
subst 15005 15006 14598 15129 15141
refl 11674
law 15143
subst 15004 11673 14598 15142 15144
subst 12772 14997 14599 15002 15145
subst 12772 14599 13397 14996 15146
subst 12772 13397 12779 14593 15147
subst 12772 12779 11675 13370 15148
mp 11676 12769 15149
mp 11671 3194 15150
intro 15151
gen 15152
mp 7294 7295 15153
intro 15154
dne 15155
mp 11640 3194 15156
intro 15157
gen 15158
mp 7294 7295 15159
intro 15160
dne 15161
mp 11608 3194 15162
intro 15163
gen 15164
mp 7294 7295 15165
intro 15166
dne 15167
intro 15168
intro 15169
intro 15170
gen 15171
gen 15172
gen 15173
gen 15174
gen 15175
mp 1807 11583 15176
intro 15177
mp 1391 3194 3194
intro 15179
intro 15180
mp 1393 3194 15181
intro 15182
dne 15183
spec 1286 112 3194
mp 1214 15185 3194
intro 15186
mp 1288 15184 15187
= 8111 112
= 10873 127
* 274 590
= 15191 247
* 7361 968
= 15193 553
* 14265 1001
= 15195 1
= 7299 1302
imp 15197 89
all 15198
imp 15199 89
+ 1307 1001
= 17 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15200 15206
imp 15207 89
imp 15208 89
imp 1298 15209
imp 15210 89
imp 15211 89
imp 470 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
= 7429 2281
imp 15221 89
all 15222
imp 15223 89
+ 2286 1074
= 17 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15224 15230
imp 15231 89
imp 15232 89
imp 2278 15233
imp 15234 89
imp 15235 89
imp 470 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
= 269 2281
imp 15245 89
all 15246
imp 15247 89
+ 2286 112
= 17 15249
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 15248 15254
imp 15255 89
imp 15256 89
imp 2278 15257
imp 15258 89
imp 15259 89
imp 470 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
= 590 1
imp 15268 15269
imp 15244 15270
= 269 2997
imp 15272 89
all 15273
imp 15274 89
+ 3002 112
= 17 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15275 15281
imp 15282 89
imp 15283 89
imp 2994 15284
imp 15285 89
imp 15286 89
imp 470 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 104
imp 3022 15296
all 15297
spec 1525 1074 3194
spec 15298 553 15299
spec 15271 17 15300
mp 15220 15301 3194
mp 1327 15302 3194
subst 4753 553 17 15303 4759
* 8112 1001
= 15305 112
= 1 553
= 2258 1339
imp 15308 89
all 15309
imp 15310 89
+ 1344 968
= 17 15312
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
imp 15311 15317
imp 15318 89
imp 15319 89
imp 1335 15320
imp 15321 89
imp 15322 89
imp 470 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
= 269 1302
imp 15332 89
all 15333
imp 15334 89
+ 1307 112
= 17 15336
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 15335 15341
imp 15342 89
imp 15343 89
imp 1298 15344
imp 15345 89
imp 15346 89
imp 470 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 15355 3138
imp 15220 15356
imp 15268 104
imp 3692 15358
all 15359
spec 1525 1001 3194
spec 15360 247 15361
spec 15357 5 15362
mp 15331 15363 3194
mp 1364 15364 3194
refl 247
law 15366
subst 15307 247 5 15365 15367
* 70 1001
= 15369 112
= 1 247
= 1277 1596
imp 15372 89
all 15373
imp 15374 89
+ 1601 590
= 17 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15375 15381
imp 15382 89
imp 15383 89
imp 1593 15384
imp 15385 89
imp 15386 89
imp 470 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
= 2258 1561
imp 15396 89
all 15397
imp 15398 89
+ 1566 968
= 17 15400
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 15399 15405
imp 15406 89
imp 15407 89
imp 1558 15408
imp 15409 89
imp 15410 89
imp 470 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
imp 7601 6403
imp 15419 15420
= 269 1339
imp 15422 89
all 15423
imp 15424 89
+ 1344 112
= 17 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15425 15431
imp 15432 89
imp 15433 89
imp 1335 15434
imp 15435 89
imp 15436 89
imp 470 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15445 104
imp 1364 15446
all 15447
spec 1525 590 3194
spec 15448 127 15449
spec 15421 1 15450
mp 15395 15451 3194
+ 1001 590
= 1289 15453
+ 1 968
= 5979 15455
= 127 968
imp 15456 15457
= 4656 13
= 247 5
imp 15459 15460
all 15461
spec 46 112 3194
spec 15462 590 15463
spec 15458 1001 15464
= 6207 1
+ 1074 968
= 1 15467
refl 15453
law 15469
subst 15468 15453 1074 3194 15470
subst 15466 1074 15453 15471 3194
mp 15454 15465 15472
subst 4695 112 590 15473 3194
mp 6455 15452 15474
refl 127
law 15476
subst 15371 127 1 15475 15477
subst 15370 1 127 15478 3194
subst 15306 5 247 15368 15479
subst 15196 17 553 15304 15480
intro 15481
mp 1366 3194 3194
intro 15483
intro 15484
mp 1368 3194 15485
intro 15486
dne 15487
mp 1366 15482 15488
intro 15489
mp 1179 3194 3194
intro 15491
intro 15492
mp 1368 3194 15493
intro 15494
dne 15495
mp 1179 15490 15496
intro 15497
mp 1369 3194 3194
intro 15499
intro 15500
mp 1371 3194 15501
intro 15502
dne 15503
mp 1369 15498 15504
intro 15505
mp 1364 3194 3194
intro 15507
intro 15508
mp 1371 3194 15509
intro 15510
dne 15511
mp 1364 15506 15512
intro 15513
mp 1372 3194 3194
intro 15515
intro 15516
mp 1374 3194 15517
intro 15518
dne 15519
mp 1372 15514 15520
intro 15521
mp 1327 3194 3194
intro 15523
intro 15524
mp 1374 3194 15525
intro 15526
dne 15527
mp 1327 15522 15528
intro 15529
mp 1375 3194 3194
intro 15531
intro 15532
mp 1377 3194 15533
intro 15534
dne 15535
mp 1375 15530 15536
intro 15537
mp 1290 3194 3194
intro 15539
intro 15540
mp 1377 3194 15541
intro 15542
dne 15543
mp 1290 15538 15544
intro 15545
mp 1378 15546 3194
mp 15194 3194 15547
intro 15548
gen 15549
mp 1380 3194 15550
intro 15551
dne 15552
mp 15192 3194 15553
intro 15554
gen 15555
mp 1383 3194 15556
intro 15557
dne 15558
mp 15190 3194 15559
intro 15560
gen 15561
mp 1386 3194 15562
intro 15563
dne 15564
mp 15189 3194 15565
intro 15566
gen 15567
mp 1389 15188 15568
intro 15569
dne 15570
intro 15571
intro 15572
intro 15573
intro 15574
intro 15575
gen 15576
gen 15577
gen 15578
gen 15579
gen 15580
gen 15581
gen 15582
mp 1538 15178 15583
intro 15584
= 169 1118
imp 15586 89
all 15587
imp 15588 89
imp 15589 494
all 15590
all 15591
* 1726 5
s 15593
= 246 15594
imp 15595 89
all 15596
imp 15597 89
* 1 15594
+ 15599 127
= 17 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15598 15605
imp 15606 89
imp 15607 89
imp 15592 15608
imp 15609 89
imp 15610 89
imp 470 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
= 269 15594
imp 15620 89
all 15621
imp 15622 89
+ 15599 112
= 17 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 15623 15629
imp 15630 89
imp 15631 89
imp 15592 15632
imp 15633 89
imp 15634 89
imp 470 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 104
imp 15619 15644
all 15645
all 15646
imp 1525 15647
all 15648
imp 521 104
imp 1462 15650
all 15651
all 15652
ind 1525
spec 523 1 3194
mp 521 15655 3194
subst 6469 1 51 15656 6580
spec 523 5 3194
mp 1462 15658 3194
subst 291 51 1 15657 15659
intro 15660
intro 15661
gen 15662
gen 15663
mp 15653 15654 15664
= 17 364
imp 15666 89
imp 1179 15667
imp 15668 89
imp 15669 89
all 15670
= 169 1083
imp 15672 89
all 15673
imp 15674 89
imp 15675 494
all 15676
all 15677
* 8815 5
s 15679
= 269 15680
imp 15681 89
all 15682
imp 15683 89
* 1 15680
+ 15685 112
= 17 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15684 15691
imp 15692 89
imp 15693 89
imp 15678 15694
imp 15695 89
imp 15696 89
imp 470 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
= 5 256
imp 15706 89
imp 10834 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15705 15712
spec 634 17 3194
spec 15713 5 15714
mp 15619 15715 3194
= 17 256
imp 15717 89
imp 10834 15718
imp 15719 89
imp 15720 89
all 15721
= 246 15680
imp 15723 89
all 15724
imp 15725 89
+ 15685 127
= 17 15727
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 15726 15732
imp 15733 89
imp 15734 89
imp 15678 15735
imp 15736 89
imp 15737 89
imp 470 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
= 169 1223
imp 15747 89
all 15748
imp 15749 89
imp 15750 494
all 15751
all 15752
* 9172 5
s 15754
= 269 15755
imp 15756 89
all 15757
imp 15758 89
* 1 15755
+ 15760 112
= 17 15761
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 15759 15766
imp 15767 89
imp 15768 89
imp 15753 15769
imp 15770 89
imp 15771 89
imp 470 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
= 5 11672
imp 15781 89
imp 2391 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 15780 15787
spec 634 112 3194
spec 15788 5 15789
mp 15746 15790 3194
= 12789 1
mp 15717 3194 3194
intro 15793
intro 15794
mp 15719 3194 15795
intro 15796
dne 15797
subst 9542 17 256 15798 9544
= 12789 11672
imp 2391 291
imp 1110 15801
imp 6429 104
imp 1900 15803
all 15804
spec 15805 5 3194
spec 15802 1 15806
= 112 253
imp 15808 89
imp 1145 15809
intro 6128
intro 15811
mp 15810 3194 15812
intro 15813
dne 15814
mp 1145 15807 15815
mp 10834 3194 3194
intro 15817
intro 15818
mp 15719 3194 15819
intro 15820
dne 15821
mp 10834 15816 15822
refl 253
law 15824
subst 15800 5 1 15823 15825
subst 15792 256 17 15799 15826
mp 15808 3194 3194
intro 15828
intro 15829
mp 15810 3194 15830
intro 15831
dne 15832
subst 10872 253 17 15827 15833
mp 9519 3194 15834
intro 15835
gen 15836
mp 15722 15791 15837
intro 15838
dne 15839
mp 37 3194 15840
intro 15841
gen 15842
mp 15671 15716 15843
intro 15844
dne 15845
intro 15846
intro 15847
gen 15848
gen 15849
intro 15850
gen 15851
mp 15649 15665 15852
mp 1526 15585 15853
intro 15854
imp 204 89
spec 243 1 3194
spec 242 5 15857
mp 15856 15858 3194
mp 186 3194 15859
intro 15860
dne 15861
intro 15862
gen 15863
gen 15864
mp 1497 15855 15865
intro 15866
imp 474 1411
= 2 17
imp 15869 89
all 15870
imp 15871 89
= 1413 247
imp 1110 1471
imp 15874 89
imp 15875 89
imp 15873 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15872 15890
imp 15891 89
imp 15868 15892
imp 15893 89
* 55 51
= 15895 1
+ 0 5
= 15897 5
+ 0 17
= 15899 17
= 15895 5
= 269 0
imp 15902 89
all 15903
imp 15904 89
imp 15905 1411
= 2 112
imp 15907 89
all 15908
imp 15909 89
= 1413 553
imp 1250 1471
imp 15912 89
imp 15913 89
imp 15911 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
imp 15910 15928
imp 15929 89
imp 15906 15930
imp 15931 89
imp 15901 15932
imp 624 15933
imp 695 15934
imp 1521 15935
imp 15900 15936
= 1413 112
= 246 0
imp 15939 89
all 15940
imp 15941 89
imp 15942 1411
= 2 127
imp 15944 89
all 15945
imp 15946 89
= 1413 590
imp 1876 1471
imp 15949 89
imp 15950 89
imp 15948 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15947 15965
imp 15966 89
imp 15943 15967
imp 15968 89
imp 1464 15969
imp 1179 15970
imp 1462 15971
imp 2257 15972
imp 15938 15973
all 15974
+ 0 127
= 15976 127
= 1082 0
imp 15978 89
all 15979
imp 15980 89
imp 15981 1411
= 2 247
imp 15983 89
all 15984
imp 15985 89
= 1413 968
imp 1586 1471
imp 15988 89
imp 15989 89
imp 15987 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 15986 16004
imp 16005 89
imp 15982 16006
imp 16007 89
imp 1464 16008
imp 10834 16009
imp 1462 16010
imp 1438 16011
imp 15977 16012
all 16013
all 16014
= 2934 0
imp 16016 89
all 16017
imp 16018 89
imp 16019 1411
= 2 553
imp 16021 89
all 16022
imp 16023 89
= 1413 1001
imp 8789 1471
imp 16026 89
imp 16027 89
imp 16025 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16024 16042
imp 16043 89
imp 16020 16044
imp 16045 89
imp 1464 16046
imp 1179 16047
imp 1462 16048
imp 1110 16049
imp 15873 16050
all 16051
all 16052
all 16053
= 1277 0
imp 16055 89
all 16056
imp 16057 89
imp 16058 1282
= 2 590
imp 16060 89
all 16061
imp 16062 89
= 1413 1074
imp 1462 1370
imp 16065 89
imp 16066 89
imp 1327 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16063 16084
imp 16085 89
imp 16059 16086
imp 16087 89
imp 1276 16088
imp 1179 16089
imp 1462 16090
imp 1250 16091
imp 15911 16092
all 16093
all 16094
all 16095
all 16096
spec 10753 0 10754
spec 16097 51 16098
spec 16054 5 16099
spec 16015 1 16100
spec 15975 51 16101
spec 15937 1 16102
spec 3 5 3194
mp 15898 16103 16104
mp 680 16105 3194
mp 695 16106 3194
mp 680 16107 3194
* 456 51
= 16109 1
= 16109 52
refl 15895
law 16112
subst 16111 55 1 14560 16113
subst 16110 52 1 10770 16114
mp 15896 16108 16115
mp 15894 3194 16116
intro 16117
gen 16118
mp 1067 10515 16119
intro 16120
dne 16121
gen 16122
mp 1493 15867 16123
intro 16124
spec 181 553 3194
= 2258 5
imp 16127 89
all 16128
imp 16129 89
imp 2602 16130
imp 2262 16131
= 7299 5
imp 16133 89
all 16134
imp 16135 89
imp 108 16136
imp 7303 16137
all 16138
spec 125 554 3194
spec 16139 247 16140
spec 16132 553 16141
mp 1281 16142 3194
mp 1288 16143 15187
mp 10673 16126 16144
intro 16145
dne 16146
intro 16147
mp 1283 3194 16148
+ 968 553
= 16150 1001
imp 6429 6473
imp 16152 89
imp 16153 89
imp 2690 16154
imp 16155 89
imp 16156 89
imp 8789 16157
imp 16158 89
imp 16159 89
imp 16151 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
spec 1388 112 3194
+ 590 247
= 16173 968
= 1277 1561
imp 16175 89
all 16176
imp 16177 89
+ 1566 590
= 17 16179
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 16178 16184
imp 16185 89
imp 16186 89
imp 1558 16187
imp 16188 89
imp 16189 89
imp 470 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 13069 89
imp 2391 16199
imp 16200 89
imp 16201 89
imp 1621 16202
imp 16203 89
imp 16204 89
imp 16198 16205
imp 16206 89
imp 16207 89
imp 16174 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
spec 16169 17 3194
= 9053 590
= 2934 1596
imp 16219 89
all 16220
imp 16221 89
+ 1601 553
= 17 16223
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 16222 16228
imp 16229 89
imp 16230 89
imp 1593 16231
imp 16232 89
imp 16233 89
imp 470 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 13061 89
imp 10834 16243
imp 16244 89
imp 16245 89
imp 1250 16246
imp 16247 89
imp 16248 89
imp 16242 16249
imp 16250 89
imp 16251 89
imp 16218 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
spec 16214 5 3194
spec 16255 1 3194
mp 1214 3194 3194
mp 1250 3194 3194
mp 1276 15491 3194
intro 16262
mp 1700 6612 16263
intro 16264
mp 1814 16261 16265
intro 16266
mp 1817 16260 16267
intro 16268
mp 1820 16259 16269
intro 16270
mp 16257 16258 16271
intro 16272
mp 16216 16217 16273
intro 16274
mp 16171 16172 16275
intro 16276
intro 16277
mp 1391 16149 16278
intro 16279
intro 16280
intro 16281
intro 16282
intro 16283
intro 16284
gen 16285
gen 16286
gen 16287
gen 16288
gen 16289
gen 16290
gen 16291
mp 1406 16125 16292
intro 16293
mp 1071 3194 7279
spec 181 5 3194
= 269 5
imp 16297 89
all 16298
imp 16299 89
imp 108 16300
imp 1811 16301
imp 108 9527
imp 8632 16303
all 16304
spec 125 6 3194
spec 16305 1 16306
spec 16302 5 16307
mp 186 16308 3194
mp 204 16309 3194
mp 10519 16296 16310
intro 16311
dne 16312
intro 16313
mp 1206 16295 16314
intro 16315
intro 16316
gen 16317
gen 16318
mp 1212 16294 16319
intro 16320
imp 589 89
all 16322
imp 16323 89
imp 1068 16324
all 16325
imp 521 89
all 16327
imp 16328 89
ind 1068
spec 16327 51 3194
mp 695 16331 3194
intro 16332
mp 16329 16330 16333
imp 15643 89
all 16335
imp 16336 89
spec 16335 58 3194
* 248 112
s 16339
+ 16340 1
= 16341 15594
imp 16342 89
all 16343
imp 16344 89
+ 15599 16339
= 17 16346
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 16345 16351
imp 16352 89
imp 16353 89
imp 15592 16354
imp 16355 89
imp 16356 89
imp 470 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
imp 624 16365
spec 1064 5 3194
spec 16366 1 16367
mp 680 16368 3194
mp 1062 16338 16369
intro 16370
mp 16337 3194 16371
intro 16372
gen 16373
mp 1067 3194 16374
intro 16375
dne 16376
intro 16377
gen 16378
mp 16326 16334 16379
mp 1069 16321 16380
intro 16381
* 248 127
s 16383
+ 16384 1
= 16385 15594
imp 16386 89
all 16387
imp 16388 89
+ 15599 16383
= 17 16390
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
imp 16389 16395
imp 16396 89
imp 16397 89
imp 15592 16398
imp 16399 89
imp 16400 89
imp 470 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
* 554 247
s 16410
+ 16411 1
= 16412 15680
imp 16413 89
all 16414
imp 16415 89
+ 15685 16410
= 17 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16416 16422
imp 16423 89
imp 16424 89
imp 15678 16425
imp 16426 89
imp 16427 89
imp 470 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
= 7 777
imp 16437 89
all 16438
imp 16439 89
* 1 777
+ 16441 5
= 553 16442
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
imp 16440 16447
imp 16448 89
imp 16449 405
imp 15675 16450
all 16451
all 16452
imp 16453 89
imp 16424 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 899 405
imp 15750 16462
all 16463
all 16464
imp 16465 89
imp 15768 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
* 268 17
= 1001 970
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 967 16480
imp 16481 89
imp 16482 405
imp 651 16483
all 16484
all 16485
imp 16486 89
imp 668 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
all 16495
all 16496
spec 993 5 3194
spec 16497 1 16498
spec 991 268 16499
spec 16474 16475 16500
* 1118 553
s 16502
+ 16503 1
= 16504 15755
imp 16505 89
all 16506
imp 16507 89
+ 15760 16502
= 17 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 16516 89
imp 15753 16517
imp 16518 89
imp 16519 89
imp 470 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
* 1083 590
s 16529
+ 16530 1
= 16531 9424
imp 16532 89
all 16533
imp 16534 89
+ 9429 16529
= 17 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16535 16541
imp 16542 89
imp 16543 89
imp 9422 16544
imp 16545 89
imp 16546 89
imp 470 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
= 112 463
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
imp 461 16560
imp 16561 89
= 247 398
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 396 16567
imp 16568 89
= 247 486
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
imp 484 16574
imp 16575 89
imp 16569 16576
imp 15750 16577
all 16578
all 16579
= 112 16509
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 16508 16585
imp 16586 89
imp 16587 89
imp 16580 16588
imp 16589 89
imp 16590 89
imp 16562 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
spec 16553 5 3194
spec 16594 1 3194
s 12817
= 455 16599
imp 16600 89
all 16601
imp 16602 89
* 1 16599
+ 16604 51
= 127 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16603 16610
imp 16611 89
= 231 554
imp 16613 89
all 16614
imp 16615 89
= 231 1118
imp 16617 89
all 16618
imp 16619 89
* 51 127
s 16621
= 7 16622
imp 16623 89
all 16624
imp 16625 89
* 1 16622
+ 16627 5
= 247 16628
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16626 16633
imp 16634 89
s 12814
= 7 16636
imp 16637 89
all 16638
imp 16639 89
* 1 16636
+ 16641 5
= 112 16642
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 16640 16647
imp 16648 89
imp 16635 16649
imp 16620 16650
spec 16452 0 3194
spec 16651 51 16652
spec 528 247 3194
mp 16616 16653 16654
mp 16612 16655 3194
mp 470 3194 16656
= 5 590
imp 16658 89
* 478 247
s 16660
= 477 16661
imp 16662 89
all 16663
imp 16664 89
* 1 16661
+ 16666 475
= 553 16667
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
imp 16665 16672
imp 16673 89
= 9405 1083
imp 16675 89
all 16676
imp 16677 89
= 8394 1223
imp 16679 89
all 16680
imp 16681 89
* 8393 553
s 16683
= 7 16684
imp 16685 89
all 16686
imp 16687 89
* 1 16684
+ 16689 5
= 590 16690
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
imp 16688 16695
imp 16696 89
* 8393 127
s 16698
= 7 16699
imp 16700 89
all 16701
imp 16702 89
* 1 16699
+ 16704 5
= 247 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16703 16710
imp 16711 89
imp 16697 16712
imp 16682 16713
imp 977 16449
imp 9419 16715
all 16716
spec 16717 6 3194
spec 16714 58 16718
= 8394 6
imp 16720 89
all 16721
imp 16722 89
imp 16300 16723
spec 175 6 3194
spec 16724 590 16725
mp 1149 16726 3194
mp 16678 16719 16727
= 269 1001
imp 16729 89
all 16730
imp 16731 89
* 268 553
s 16733
= 7 16734
imp 16735 89
all 16736
imp 16737 89
* 1 16734
+ 16739 5
= 590 16740
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 16738 16745
imp 16746 89
+ 4670 1
= 16748 16684
imp 16749 89
all 16750
imp 16751 89
+ 16689 4669
= 590 16753
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 16752 16758
imp 16759 89
imp 16747 16760
imp 16732 16761
* 478 590
s 16763
= 477 16764
imp 16765 89
all 16766
imp 16767 89
* 1 16764
+ 16769 475
= 968 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16768 16775
imp 16776 89
imp 977 16777
imp 1078 16778
all 16779
spec 16780 5 3194
spec 16762 1 16781
mp 1149 16782 3194
all 16717
imp 1997 1011
all 16785
all 16786
= 269 1223
imp 16788 89
all 16789
imp 16790 89
imp 446 16747
imp 16791 16792
imp 16787 16793
* 168 1001
s 16795
= 7 16796
imp 16797 89
all 16798
imp 16799 89
* 1 16796
+ 16801 5
= 1074 16802
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 16800 16807
imp 16808 89
imp 16809 977
imp 1666 16810
all 16811
all 16812
imp 16449 977
imp 9419 16814
imp 16813 16815
all 16816
* 168 1074
s 16818
= 7 16819
imp 16820 89
all 16821
imp 16822 89
* 1 16819
+ 16824 5
= 1215 16825
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 16823 16830
imp 16831 89
imp 16832 1010
imp 884 16833
all 16834
all 16835
imp 899 1010
imp 1018 16837
imp 16836 16838
all 16839
all 16840
* 168 1215
s 16842
= 7 16843
imp 16844 89
all 16845
imp 16846 89
* 1 16843
+ 16848 5
= 1336 16849
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
imp 16847 16854
imp 16855 89
= 1074 892
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 890 16861
imp 16862 89
imp 16856 16863
imp 884 16864
all 16865
all 16866
= 968 940
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 938 16872
imp 16873 89
imp 16874 16809
imp 1018 16875
imp 16867 16876
all 16877
all 16878
all 16879
* 168 1336
s 16881
= 7 16882
imp 16883 89
all 16884
imp 16885 89
* 1 16882
+ 16887 5
= 1299 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 16886 16893
imp 16894 89
imp 16895 899
imp 884 16896
all 16897
all 16898
imp 1025 16832
imp 1018 16900
imp 16899 16901
all 16902
all 16903
all 16904
all 16905
= 1328 1003
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 1000 16911
imp 16912 89
imp 16913 899
imp 884 16914
all 16915
all 16916
= 1336 892
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 890 16922
imp 16923 89
imp 1025 16924
imp 1018 16925
imp 16917 16926
all 16927
all 16928
all 16929
all 16930
all 16931
spec 1034 247 3194
spec 16932 127 16933
spec 16906 112 16934
spec 16880 17 16935
spec 16841 1118 16936
spec 16817 5 16937
spec 16794 1 16938
mp 16784 16939 3194
mp 15675 16940 3194
mp 405 16941 3194
mp 16449 16783 16942
mp 16674 16728 16943
intro 16944
= 25 968
imp 16946 89
all 16947
imp 16948 89
imp 292 16300
imp 121 16950
spec 210 5 3194
spec 16951 590 16952
= 269 6
imp 16954 89
all 16955
imp 16956 89
imp 16957 121
spec 710 5 3194
spec 16958 590 16959
mp 15675 16960 3194
mp 16949 16953 16961
mp 16659 16962 3194
mp 1149 16945 16963
mp 493 3194 16964
intro 16965
* 6 17
s 16967
+ 16968 1
s 6
* 16970 127
s 16971
= 16969 16972
imp 16973 89
all 16974
imp 16975 89
* 1 16972
+ 16977 16967
= 247 16978
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16976 16983
imp 16984 89
subst 6405 5 590 3194 6465
+ 1225 1
* 2001 127
s 16988
= 16987 16989
imp 16990 89
all 16991
imp 16992 89
* 1 16989
+ 16994 1224
= 247 16995
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 16993 17000
imp 17001 89
= 7 11678
imp 17003 89
all 17004
imp 17005 89
* 1 11678
+ 17007 5
= 127 17008
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 17006 17013
imp 17014 89
= 1277 11678
imp 17016 89
all 17017
imp 17018 89
+ 17007 590
= 127 17020
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
imp 17019 17025
imp 17026 89
= 2258 11705
imp 17028 89
all 17029
imp 17030 89
* 1 11705
+ 17032 968
= 247 17033
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 17031 17038
imp 17039 89
= 7 11705
imp 17041 89
all 17042
imp 17043 89
+ 17032 5
= 247 17045
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 17044 17050
imp 17051 89
imp 17052 15269
imp 17040 17053
= 169 11732
imp 17055 89
all 17056
imp 17057 89
* 1 11732
+ 17059 17
= 553 17060
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
imp 17058 17065
imp 17066 89
= 7 11732
imp 17068 89
all 17069
imp 17070 89
+ 17059 5
= 553 17072
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
imp 17071 17077
imp 17078 89
imp 17079 104
imp 17067 17080
all 17081
= 169 16734
imp 17083 89
all 17084
imp 17085 89
+ 16739 17
= 590 17087
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 17086 17092
imp 17093 89
imp 16747 104
imp 17094 17095
all 17096
all 17097
= 968 427
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
imp 425 17103
imp 17104 89
= 968 439
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
imp 438 17110
imp 17111 89
imp 17112 104
imp 17105 17113
all 17114
all 17115
all 17116
spec 452 112 3194
spec 17117 17 17118
spec 17098 590 17119
spec 17082 553 17120
spec 17054 1 17121
* 1083 247
s 17123
= 1277 17124
imp 17125 89
all 17126
imp 17127 89
* 1 17124
+ 17129 590
= 553 17130
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 17128 17135
imp 17136 89
= 2258 1083
imp 17138 89
all 17139
imp 17140 89
= 7299 1223
imp 17142 89
all 17143
imp 17144 89
* 1223 553
s 17146
= 7 17147
imp 17148 89
all 17149
imp 17150 89
* 1 17147
+ 17152 5
= 590 17153
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
imp 17151 17158
imp 17159 89
imp 17160 17052
imp 17145 17161
spec 16717 590 3194
spec 17162 553 17163
spec 92 1118 3194
mp 17141 17164 17165
mp 17137 17166 3194
mp 17027 17122 17167
= 169 817
imp 17169 89
all 17170
imp 17171 89
* 1 817
+ 17173 17
= 247 17174
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 17172 17179
imp 17180 89
subst 17181 5 590 3194 3194
mp 17015 17168 17182
subst 17002 553 1 17183 3194
subst 16985 590 5 16986 17184
mp 493 3194 17185
intro 17186
mp 16659 16966 17187
intro 17188
dne 17189
intro 17190
intro 17191
gen 17192
gen 17193
mp 15678 3194 17194
mp 16424 17195 3194
intro 17196
mp 16427 16657 17197
intro 17198
mp 16430 16598 17199
intro 17200
mp 16596 16597 17201
intro 17202
intro 17203
mp 16453 3194 3194
intro 17205
intro 17206
mp 16455 3194 17207
intro 17208
dne 17209
mp 16453 17204 17210
intro 17211
mp 16424 3194 3194
intro 17213
intro 17214
mp 16455 3194 17215
intro 17216
dne 17217
mp 16424 17212 17218
intro 17219
mp 16456 17220 3194
mp 16555 3194 17221
intro 17222
gen 17223
mp 16458 3194 17224
intro 17225
dne 17226
mp 16528 3194 17227
intro 17228
gen 17229
mp 16461 16501 17230
intro 17231
dne 17232
intro 17233
mp 668 3194 3194
intro 17235
intro 17236
mp 670 3194 17237
intro 17238
dne 17239
mp 668 17234 17240
intro 17241
mp 654 3194 3194
intro 17243
intro 17244
mp 670 3194 17245
intro 17246
dne 17247
mp 654 17242 17248
intro 17249
mp 671 3194 3194
intro 17251
intro 17252
mp 673 3194 17253
intro 17254
dne 17255
mp 671 17250 17256
intro 17257
mp 470 3194 3194
intro 17259
intro 17260
mp 673 3194 17261
intro 17262
dne 17263
mp 470 17258 17264
intro 17265
mp 674 17266 3194
mp 16436 3194 17267
intro 17268
gen 17269
mp 676 3194 17270
intro 17271
dne 17272
mp 16409 3194 17273
intro 17274
gen 17275
mp 679 3194 17276
intro 17277
dne 17278
intro 17279
gen 17280
gen 17281
mp 1065 16382 17282
intro 17283
* 268 590
s 17285
= 7 17286
imp 17287 89
all 17288
imp 17289 89
* 1 17286
+ 17291 5
= 968 17292
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
imp 17290 17297
imp 17298 89
imp 17299 89
all 17300
imp 1010 89
all 17302
imp 17303 89
= 1074 398
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 396 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
all 17314
spec 551 553 3194
spec 17315 247 17316
spec 17304 5 17317
= 169 17286
imp 17319 89
all 17320
imp 17321 89
+ 17291 17
= 968 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
imp 17322 17328
imp 17329 89
* 245 968
s 17331
= 7 17332
imp 17333 89
all 17334
imp 17335 89
* 1 17332
+ 17337 5
= 1001 17338
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 17336 17343
imp 17344 89
= 169 780
imp 17346 89
all 17347
imp 17348 89
* 1 780
+ 17350 17
= 553 17351
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 17349 17356
imp 17357 89
= 7 780
imp 17359 89
all 17360
imp 17361 89
+ 17350 5
= 553 17363
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
imp 17362 17368
imp 17369 89
* 245 553
s 17371
= 169 17372
imp 17373 89
all 17374
imp 17375 89
* 1 17372
+ 17377 17
= 590 17378
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
imp 17376 17383
imp 17384 89
= 7 17372
imp 17386 89
all 17387
imp 17388 89
+ 17377 5
= 590 17390
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 17389 17395
imp 17396 89
imp 17397 104
imp 17385 17398
* 248 590
s 17400
= 169 17401
imp 17402 89
all 17403
imp 17404 89
* 1 17401
+ 17406 17
= 968 17407
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 17405 17412
imp 17413 89
= 7 17401
imp 17415 89
all 17416
imp 17417 89
+ 17406 5
= 968 17419
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 17418 17424
imp 17425 89
imp 17426 104
imp 17414 17427
all 17428
* 268 968
s 17430
= 169 17431
imp 17432 89
all 17433
imp 17434 89
* 1 17431
+ 17436 17
= 1001 17437
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
imp 17435 17442
imp 17443 89
= 7 17431
imp 17445 89
all 17446
imp 17447 89
+ 17436 5
= 1001 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 17448 17454
imp 17455 89
imp 17456 104
imp 17444 17457
all 17458
all 17459
= 1074 427
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 425 17465
imp 17466 89
= 1074 439
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 438 17472
imp 17473 89
imp 17474 104
imp 17467 17475
all 17476
all 17477
all 17478
spec 452 247 3194
spec 17479 127 17480
spec 17460 17 17481
spec 17429 1 17482
spec 17399 5 17483
imp 17345 17397
imp 1660 17485
imp 651 16810
all 17487
spec 17488 17 3194
spec 17486 1 17489
mp 1991 17490 3194
mp 17299 17491 3194
mp 17370 17484 17492
mp 17358 17493 3194
subst 17345 1 5 17494 3194
mp 17330 3194 17495
intro 17496
gen 17497
mp 17301 17318 17498
intro 17499
dne 17500
intro 17501
intro 17502
intro 17503
gen 17504
gen 17505
gen 17506
gen 17507
gen 17508
gen 17509
gen 17510
mp 1035 17284 17511
intro 17512
imp 764 726
imp 235 17514
all 17515
+ 247 17
+ 17517 1
= 17518 5
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 17516 17523
imp 17524 89
imp 17525 89
imp 235 17526
imp 17527 89
imp 17528 89
all 17529
+ 1851 1
= 17531 5
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 729 17536
imp 17537 89
imp 17538 89
imp 235 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
spec 739 113 3194
spec 17544 5 17545
imp 1010 405
imp 594 17547
all 17548
all 17549
imp 17550 89
imp 1509 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 977 947
imp 651 17560
all 17561
all 17562
imp 17563 89
all 17564
imp 7028 726
imp 235 17566
all 17567
imp 1010 947
imp 594 17569
all 17570
all 17571
imp 17572 89
all 17573
imp 17574 89
imp 2750 17575
imp 17568 17576
imp 235 17577
imp 16809 947
imp 884 17579
all 17580
all 17581
imp 17582 89
all 17583
imp 17584 89
imp 2602 17585
imp 729 17586
imp 235 17587
all 17588
= 1215 892
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
imp 890 17594
imp 17595 89
imp 17596 947
imp 884 17597
all 17598
all 17599
imp 17600 89
all 17601
imp 17602 89
imp 4730 17603
imp 729 17604
imp 235 17605
all 17606
all 17607
spec 960 127 3194
spec 17608 112 17609
spec 17589 17 17610
spec 17578 1 17611
mp 235 17612 3194
mp 17516 17613 3194
= 2219 17517
imp 17615 89
all 17616
imp 17617 89
= 1284 1851
imp 17619 89
all 17620
imp 17621 89
imp 17535 2750
imp 17622 17623
= 2264 17
imp 17625 89
all 17626
imp 17627 89
imp 108 2602
imp 17628 17629
all 17630
spec 125 127 3194
spec 17631 12947 17632
spec 17624 1 17633
= 12947 12947
spec 17616 5 3194
refl 12947
law 17637
mp 17635 17636 17638
intro 17639
mp 17618 17634 17640
mp 17522 17641 3194
mp 2664 17614 17642
imp 16809 405
imp 1149 17644
all 17645
all 17646
imp 17647 89
imp 2245 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
= 246 16340
imp 17657 89
all 17658
imp 17659 89
* 1 16340
+ 17661 127
= 5 17662
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 17660 17667
imp 17668 89
= 127 16442
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 16440 17674
imp 17675 89
= 112 16442
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 16440 17681
imp 17682 89
imp 17676 17683
imp 594 17684
all 17685
all 17686
imp 17687 89
imp 17669 17688
imp 17689 89
imp 17690 89
all 17691
imp 7028 812
imp 235 17693
all 17694
= 8 553
imp 17696 89
all 17697
imp 17698 89
imp 17699 870
imp 235 17700
all 17701
* 554 127
s 17703
= 169 17704
imp 17705 89
all 17706
imp 17707 89
* 1 17704
+ 17709 17
= 5 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17708 17715
imp 17716 89
= 247 892
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 890 17722
imp 17723 89
imp 17724 906
imp 1149 17725
all 17726
all 17727
imp 17728 89
imp 17717 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 722 17734
imp 17702 17735
imp 309 17736
imp 722 768
imp 235 17738
all 17739
= 5 17351
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
imp 17349 17745
imp 17746 89
= 553 970
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 967 17752
imp 17753 89
= 112 970
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
imp 967 17759
imp 17760 89
imp 17754 17761
imp 884 17762
all 17763
all 17764
imp 17765 89
imp 17747 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
imp 764 17771
imp 17740 17772
imp 760 17773
all 17774
spec 922 1 3194
spec 921 5 17776
spec 17775 112 17777
spec 17737 17 17778
mp 639 17779 3194
mp 17695 17780 3194
= 17531 17
imp 17782 89
all 17783
imp 17784 89
= 113 1851
imp 17786 89
all 17787
imp 17788 89
= 128 9692
imp 17790 89
all 17791
imp 17792 89
+ 9692 1
= 17794 5
imp 17795 89
all 17796
imp 17797 89
imp 17798 932
imp 17793 17799
imp 108 2664
imp 6647 17801
all 17802
spec 125 17 3194
spec 17803 17517 17804
spec 17800 5 17805
+ 17 247
= 17807 17517
spec 17787 247 3194
= 113 7009
spec 15 17 3194
spec 17810 247 17811
mp 17808 17809 17812
intro 17813
mp 17789 17806 17814
mp 17785 17815 3194
mp 117 17781 17816
imp 16832 405
imp 1114 17818
all 17819
all 17820
imp 17821 89
imp 2946 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
spec 17828 1 3194
imp 1010 17683
imp 594 17832
all 17833
all 17834
imp 17835 89
imp 17669 17836
imp 17837 89
spec 17651 17 3194
mp 17669 3194 3194
= 247 16740
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 16738 17845
imp 17846 89
= 127 16740
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 16738 17852
imp 17853 89
imp 17847 17854
imp 5846 17855
= 247 970
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
imp 967 17861
imp 17862 89
imp 17754 17863
imp 1114 17864
all 17865
spec 17866 5 3194
spec 17856 1 17867
mp 594 17868 3194
* 268 1001
s 17870
= 7 17871
imp 17872 89
all 17873
imp 17874 89
* 1 17871
+ 17876 5
= 1074 17877
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 17875 17882
imp 17883 89
imp 17884 17847
imp 5846 17885
imp 16832 17754
imp 1114 17887
all 17888
spec 17889 5 3194
spec 17886 1 17890
mp 594 17891 3194
mp 1010 17892 3194
mp 17676 17869 17893
intro 17894
intro 17895
gen 17896
gen 17897
mp 17835 17840 17898
intro 17899
mp 17838 17839 17900
intro 17901
mp 17653 17831 17902
intro 17903
intro 17904
mp 17687 3194 3194
intro 17906
intro 17907
mp 17689 3194 17908
intro 17909
dne 17910
mp 17687 17905 17911
intro 17912
intro 17840
intro 17914
mp 17689 3194 17915
intro 17916
dne 17917
mp 17669 17913 17918
intro 17919
mp 17690 17920 3194
mp 17830 3194 17921
intro 17922
gen 17923
mp 17692 17817 17924
intro 17925
dne 17926
mp 17656 3194 17927
intro 17928
gen 17929
mp 17565 17643 17930
intro 17931
dne 17932
intro 17933
mp 17522 3194 3194
intro 17935
intro 17936
mp 17524 3194 17937
intro 17938
dne 17939
mp 17522 17934 17940
intro 17941
mp 17516 3194 3194
intro 17943
intro 17944
mp 17524 3194 17945
intro 17946
dne 17947
mp 17516 17942 17948
intro 17949
mp 17525 3194 3194
intro 17951
intro 17952
mp 17527 3194 17953
intro 17954
dne 17955
mp 17525 17950 17956
intro 17957
mp 235 3194 3194
intro 17959
intro 17960
mp 17527 3194 17961
intro 17962
dne 17963
mp 235 17958 17964
intro 17965
mp 17528 17966 3194
mp 17559 3194 17967
intro 17968
gen 17969
mp 17530 17546 17970
intro 17971
dne 17972
gen 17973
gen 17974
gen 17975
gen 17976
mp 994 17513 17977
intro 17978
imp 977 17683
imp 6890 17980
all 17981
all 17982
imp 17983 89
all 17984
imp 17985 89
imp 722 17986
all 17987
spec 17987 5 3194
spec 92 5 3194
mp 10524 17989 17990
intro 17991
= 169 245
imp 17993 89
all 17994
imp 17995 89
imp 17996 17980
all 17997
all 17998
imp 17999 89
all 18000
imp 18001 89
imp 349 18002
imp 17987 18003
all 18004
imp 474 948
all 18006
all 18007
imp 18008 89
all 18009
imp 18010 89
imp 15872 18011
ind 17987
= 0 398
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
imp 396 18018
imp 18019 89
imp 16449 18020
imp 474 18021
all 18022
all 18023
spec 18009 0 3194
imp 97 16300
imp 15905 18026
spec 16305 0 16306
spec 18027 5 18028
mp 474 18029 3194
spec 97 5 3194
mp 15872 18030 18031
mp 10519 16296 18032
intro 18033
dne 18034
intro 18035
intro 18036
gen 18037
gen 18038
mp 18024 18025 18039
intro 18040
intro 18041
mp 18012 18013 18042
mp 722 3194 3194
= 169 248
imp 18045 89
all 18046
imp 18047 89
imp 1010 906
imp 18048 18049
all 18050
all 18051
imp 18052 89
all 18053
imp 18054 89
imp 16747 89
all 18056
imp 977 89
all 18058
imp 18059 89
= 1001 398
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 396 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
all 18070
spec 551 247 3194
spec 18071 127 18072
spec 18060 5 18073
imp 16809 17761
imp 558 18075
all 18076
all 18077
imp 18078 89
all 18079
imp 18080 89
* 245 247
s 18082
= 169 18083
imp 18084 89
all 18085
imp 18086 89
* 1 18083
+ 18088 17
= 5 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18087 18094
imp 18095 89
imp 17863 17761
imp 651 18097
all 18098
all 18099
imp 18100 89
imp 18096 18101
imp 18102 89
imp 18103 89
all 18104
= 231 247
imp 18106 89
all 18107
imp 18108 89
= 59 553
imp 18110 89
all 18111
imp 18112 89
imp 7028 18113
imp 235 18114
all 18115
* 248 553
s 18117
= 169 18118
imp 18119 89
all 18120
imp 18121 89
* 1 18118
+ 18123 17
= 5 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18122 18129
imp 18130 89
= 553 1003
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
imp 1000 18136
imp 18137 89
= 112 1003
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
imp 1000 18143
imp 18144 89
imp 18138 18145
imp 594 18146
all 18147
all 18148
imp 18149 89
imp 18131 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
imp 7028 18155
imp 18116 18156
imp 18109 18157
= 231 553
imp 18159 89
all 18160
imp 18161 89
= 59 590
imp 18163 89
all 18164
imp 18165 89
imp 722 18166
imp 235 18167
all 18168
= 5 17323
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 17322 18174
imp 18175 89
= 590 16802
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
imp 16800 18181
imp 18182 89
= 112 16802
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 16800 18188
imp 18189 89
imp 18183 18190
imp 884 18191
all 18192
all 18193
imp 18194 89
imp 18176 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 17699 18200
imp 18169 18201
imp 18162 18202
all 18203
= 968 892
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 890 18209
imp 18210 89
imp 18211 906
imp 884 18212
all 18213
all 18214
imp 18215 89
imp 880 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 722 18221
imp 873 18222
imp 309 18223
all 18224
all 18225
spec 922 5 3194
spec 18226 112 18227
spec 18204 17 18228
spec 18158 1 18229
mp 760 18230 3194
= 8 590
imp 18232 89
all 18233
imp 18234 89
imp 18235 18113
imp 235 18236
spec 18237 1 3194
mp 235 18238 3194
imp 2664 108
imp 7183 18240
spec 125 1 3194
spec 124 112 18242
spec 18241 247 18243
mp 764 18244 3194
mp 8993 18245 3194
mp 17699 18239 18246
intro 18247
intro 18248
gen 18249
mp 771 18231 18250
= 2264 127
imp 18252 89
all 18253
imp 18254 89
imp 4730 108
imp 16949 18256
spec 124 553 18242
spec 18257 112 18258
* 245 590
s 18260
= 7 18261
imp 18262 89
all 18263
imp 18264 89
* 1 18261
+ 18266 5
= 968 18267
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 18265 18272
imp 18273 89
= 8 968
imp 18275 89
all 18276
imp 18277 89
imp 18274 18278
= 8 1001
imp 18280 89
all 18281
imp 18282 89
imp 1010 18283
all 18284
= 8 1074
imp 18286 89
all 18287
imp 18288 89
imp 17311 18289
all 18290
all 18291
spec 927 553 3194
spec 18292 247 18293
spec 18285 17 18294
spec 18279 1 18295
mp 16747 18296 3194
mp 18235 18259 18297
mp 18255 18298 3194
mp 764 18251 18299
imp 16832 18145
imp 15589 18301
all 18302
all 18303
imp 18304 89
all 18305
imp 18306 89
spec 18305 1 3194
= 5 247
imp 18309 89
= 553 17449
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 17448 18315
imp 18316 89
= 127 17449
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 17448 18322
imp 18323 89
imp 18317 18324
imp 5758 18325
= 247 16802
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
imp 16800 18331
imp 18332 89
imp 18183 18333
imp 1149 18334
all 18335
spec 18336 5 3194
spec 18326 1 18337
mp 651 18338 3194
* 268 1074
s 18340
= 7 18341
imp 18342 89
all 18343
imp 18344 89
* 1 18341
+ 18346 5
= 1215 18347
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
imp 18345 18352
imp 18353 89
imp 18354 18317
imp 5758 18355
imp 16856 18183
imp 1149 18357
all 18358
spec 18359 5 3194
spec 18356 1 18360
mp 651 18361 3194
mp 16809 18362 3194
mp 17863 18339 18363
intro 18364
spec 16951 247 16952
spec 16958 247 16959
mp 558 18367 3194
mp 8764 18366 18368
mp 18310 18369 3194
mp 651 18365 18370
mp 17761 3194 18371
intro 18372
* 6 968
s 18374
= 169 18375
imp 18376 89
all 18377
imp 18378 89
* 1 18375
+ 18380 17
= 127 18381
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
imp 18379 18386
imp 18387 89
subst 6405 5 247 3194 6465
* 554 1001
s 18390
= 7 18391
imp 18392 89
all 18393
imp 18394 89
* 1 18391
+ 18396 5
= 1074 18397
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
imp 18395 18402
imp 18403 89
* 1118 968
s 18405
= 7 18406
imp 18407 89
all 18408
imp 18409 89
* 1 18406
+ 18411 5
= 127 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 18410 18417
imp 18418 89
= 246 18391
imp 18420 89
all 18421
imp 18422 89
+ 18396 127
= 1074 18424
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
imp 18423 18429
imp 18430 89
* 1118 1074
s 18432
= 1082 18433
imp 18434 89
all 18435
imp 18436 89
* 1 18433
+ 18438 247
= 1215 18439
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
imp 18437 18444
imp 18445 89
= 7 18433
imp 18447 89
all 18448
imp 18449 89
+ 18438 5
= 1215 18451
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
imp 18450 18456
imp 18457 89
imp 18458 10872
imp 18446 18459
* 1083 1215
s 18461
= 169 18462
imp 18463 89
all 18464
imp 18465 89
* 1 18462
+ 18467 17
= 1336 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 18466 18473
imp 18474 89
= 7 18462
imp 18476 89
all 18477
imp 18478 89
+ 18467 5
= 1336 18480
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 18479 18485
imp 18486 89
imp 18487 104
imp 18475 18488
all 18489
* 268 1336
s 18491
= 169 18492
imp 18493 89
all 18494
imp 18495 89
* 1 18492
+ 18497 17
= 1299 18498
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
imp 18496 18503
imp 18504 89
= 7 18492
imp 18506 89
all 18507
imp 18508 89
+ 18497 5
= 1299 18510
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
imp 18509 18515
imp 18516 89
imp 18517 104
imp 18505 18518
all 18519
all 18520
= 1328 427
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
imp 425 18526
imp 18527 89
= 1328 439
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
imp 438 18533
imp 18534 89
imp 18535 104
imp 18528 18536
all 18537
all 18538
all 18539
spec 452 1001 3194
spec 18540 968 18541
spec 18521 247 18542
spec 18490 112 18543
spec 18460 1 18544
mp 18431 18545 3194
mp 18404 18546 3194
subst 18419 112 1 18547 3194
intro 18548
* 6 1074
s 18550
= 169 18551
imp 18552 89
all 18553
imp 18554 89
* 1 18551
+ 18556 17
= 1215 18557
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
imp 18555 18562
imp 18563 89
subst 15307 247 5 18389 15367
subst 18564 5 247 18565 3194
mp 18404 18549 18566
subst 18388 247 5 18389 18567
mp 17761 3194 18568
intro 18569
mp 18310 18373 18570
intro 18571
dne 18572
intro 18573
intro 18574
gen 18575
gen 18576
mp 18078 18308 18577
intro 18578
intro 18579
mp 18100 3194 3194
intro 18581
intro 18582
mp 18102 3194 18583
intro 18584
dne 18585
mp 18100 18580 18586
intro 18587
mp 18096 3194 3194
intro 18589
intro 18590
mp 18102 3194 18591
intro 18592
dne 18593
mp 18096 18588 18594
intro 18595
mp 18103 18596 3194
mp 18307 3194 18597
intro 18598
gen 18599
mp 18105 18300 18600
intro 18601
dne 18602
mp 18081 3194 18603
intro 18604
gen 18605
mp 18057 18074 18606
intro 18607
dne 18608
mp 18055 3194 18609
intro 18610
gen 18611
mp 17985 18044 18612
intro 18613
dne 18614
intro 18615
= 25 168
imp 18617 89
all 18618
imp 18619 89
imp 186 108
imp 18620 18621
spec 124 193 18242
spec 18622 17 18623
spec 102 1 3194
mp 102 18624 18625
mp 349 18626 3194
mp 722 18616 18627
intro 18628
intro 18629
gen 18630
mp 18005 18043 18631
mp 17988 17992 18632
intro 18633
intro 18634
intro 18635
gen 18636
gen 18637
gen 18638
gen 18639
mp 961 17979 18640
intro 18641
mp 402 3194 3194
intro 18643
intro 18644
mp 404 3194 18645
intro 18646
dne 18647
+ 5 397
= 18649 127
spec 7181 397 3194
* 5 421
+ 17 18652
= 18653 1
subst 15371 127 398 3194 15477
= 25 42
spec 15 5 3194
spec 18656 397 18657
subst 18654 398 127 18655 18658
mp 18650 18651 18659
intro 18660
mp 7183 3194 18661
intro 18662
gen 18663
mp 401 18648 18664
intro 18665
dne 18666
intro 18667
gen 18668
gen 18669
gen 18670
gen 18671
mp 928 18642 18672
intro 18673
* 6 247
s 18675
* 18676 1
* 18083 17
s 18678
= 18677 18679
imp 18680 89
all 18681
imp 18682 89
imp 313 18683
all 18684
imp 18685 89
all 18686
imp 204 768
imp 235 18688
all 18689
* 6 553
s 18691
* 18692 1
* 16734 17
s 18694
= 18693 18695
imp 18696 89
all 18697
imp 18698 89
imp 349 18699
all 18700
imp 18701 89
all 18702
imp 18703 89
imp 18690 18704
imp 760 18705
spec 832 17 3194
spec 18706 5 18707
mp 309 18708 3194
mp 873 18709 3194
= 269 18083
imp 18711 89
all 18712
imp 18713 89
+ 18088 112
= 5 18715
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
imp 18714 18720
imp 18721 89
imp 977 17761
imp 651 18723
all 18724
all 18725
imp 18726 89
imp 18722 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
* 421 5
s 18733
* 420 247
+ 18735 17
* 18734 18736
+ 247 18737
= 18738 427
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
imp 425 18743
imp 18744 89
* 18118 112
s 18746
* 18117 590
+ 18748 127
* 18747 18749
+ 590 18750
= 18751 892
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 890 18756
imp 18757 89
imp 899 18758
imp 884 18759
all 18760
all 18761
imp 18762 89
imp 18745 18763
imp 18764 89
s 406
* 391 127
+ 18767 5
* 18766 18768
+ 127 18769
spec 18730 18770 3194
= 25 420
imp 18772 89
all 18773
imp 18774 89
imp 121 16957
spec 175 5 3194
spec 18776 391 18777
= 128 420
imp 18779 89
all 18780
imp 18781 89
imp 2664 121
imp 8962 18783
imp 108 932
imp 6895 18785
all 18786
spec 125 5 3194
spec 18787 112 18788
spec 18784 391 18789
mp 8637 18790 3194
+ 16621 1
= 18792 420
imp 18793 89
all 18794
imp 18795 89
= 128 16621
imp 18797 89
all 18798
imp 18799 89
* 51 247
= 2219 18801
imp 18802 89
all 18803
imp 18804 89
+ 18801 1
= 18806 5
imp 18807 89
all 18808
imp 18809 89
imp 18810 2664
imp 18805 18811
= 1284 17
imp 18813 89
all 18814
imp 18815 89
imp 108 2750
imp 18816 18817
all 18818
spec 125 112 3194
spec 18819 12817 18820
spec 18812 391 18821
= 112 12817
imp 10872 2664
spec 110 112 3194
spec 18824 12817 18825
= 1 16621
spec 56 112 3194
refl 12817
law 18829
subst 18827 12817 112 18828 18830
mp 18823 18826 18831
mp 18800 18822 18832
= 231 268
imp 18834 89
all 18835
imp 18836 89
= 231 245
imp 18838 89
all 18839
imp 18840 89
= 18806 253
imp 18842 89
all 18843
imp 18844 89
imp 2664 18845
imp 18841 18846
= 231 248
imp 18848 89
all 18849
imp 18850 89
+ 12814 1
= 18852 598
imp 18853 89
all 18854
imp 18855 89
imp 108 18856
imp 18851 18857
all 18858
= 18852 148
imp 18860 89
all 18861
imp 18862 89
imp 108 18863
imp 309 18864
all 18865
all 18866
spec 157 51 3194
spec 18867 168 18868
spec 18859 112 18869
spec 18847 112 18870
spec 528 17 3194
mp 18837 18871 18872
spec 92 112 3194
mp 10187 18873 18874
mp 18796 18833 18875
mp 18782 18791 18876
mp 18775 18778 18877
mp 425 3194 18878
* 1 18768
+ 18880 127
* 18881 392
+ 18882 5
= 18770 18883
spec 18740 18881 3194
s 847
* 18886 18736
+ 247 18887
* 1 18736
+ 18889 247
* 18890 421
+ 18891 17
= 18888 18892
* 18083 1
s 18894
* 18082 553
+ 18896 5
* 18895 18897
+ 553 18898
* 1 18897
+ 18900 553
* 18901 18083
+ 18902 5
= 18899 18903
all 18904
* 18118 1
s 18906
* 18117 17
+ 18908 5
* 18907 18909
+ 17 18910
* 1 18909
+ 18912 17
* 18913 18118
+ 18914 5
= 18911 18915
all 18916
all 18917
spec 845 391 3194
spec 18918 127 18919
spec 18905 5 18920
spec 18893 1 18921
mp 18884 18885 18922
intro 18923
mp 18742 18879 18924
intro 18925
mp 18745 3194 18926
* 886 1
= 18928 18750
imp 18929 89
all 18930
imp 18931 89
* 17286 1
= 18933 5
imp 18934 89
all 18935
imp 18936 89
+ 968 5
= 18938 17323
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
imp 17322 18943
imp 18944 89
imp 18937 18945
imp 17330 18946
+ 18896 112
* 18679 18948
= 169 17332
imp 18950 89
all 18951
imp 18952 89
+ 17337 17
= 1001 18954
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18953 18959
imp 18960 89
* 17332 1
= 18962 5
imp 18963 89
all 18964
imp 18965 89
+ 1001 5
= 18967 18954
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 18953 18972
imp 18973 89
imp 18966 18974
imp 18961 18975
all 18976
= 169 17871
imp 18978 89
all 18979
imp 18980 89
+ 17876 17
= 1074 18982
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 18981 18987
imp 18988 89
* 17871 1
= 18990 5
imp 18991 89
all 18992
imp 18993 89
+ 1074 5
= 18995 18982
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
imp 18981 19000
imp 19001 89
imp 18994 19002
imp 18989 19003
all 19004
all 19005
= 1215 427
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 425 19011
imp 19012 89
+ 1215 5
= 19014 427
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 425 19019
imp 19020 89
imp 851 19021
imp 19013 19022
all 19023
all 19024
all 19025
spec 865 553 3194
spec 19026 247 19027
spec 19006 5 19028
spec 18977 1 19029
spec 18947 18949 19030
mp 899 19031 3194
= 18928 18747
imp 19033 89
all 19034
imp 19035 89
* 554 590
s 19037
* 19038 127
s 19039
= 18933 19040
imp 19041 89
all 19042
imp 19043 89
* 19040 5
= 18933 19045
imp 19046 89
all 19047
imp 19048 89
imp 19044 19049
= 18962 17
imp 19051 89
all 19052
imp 19053 89
= 18962 69
imp 19055 89
all 19056
imp 19057 89
imp 19054 19058
all 19059
spec 707 18676 3194
spec 19060 18679 19061
spec 19050 18948 19062
* 6 590
s 19064
* 19065 1
= 19066 19040
imp 19067 89
all 19068
imp 19069 89
imp 2745 19070
spec 19071 5 3194
mp 884 19072 3194
mp 19036 19063 19073
mp 18932 19032 19074
intro 19075
intro 19076
gen 19077
gen 19078
mp 18762 18927 19079
intro 19080
mp 18765 18771 19081
intro 19082
mp 18732 3194 19083
intro 19084
gen 19085
mp 18687 18710 19086
intro 19087
dne 19088
intro 19089
intro 19090
intro 19091
gen 19092
gen 19093
gen 19094
gen 19095
mp 923 18674 19096
intro 19097
mp 425 3194 3194
intro 19099
intro 19100
mp 433 3194 19101
intro 19102
dne 19103
mp 425 3194 19104
mp 431 3194 3194
intro 19106
intro 19107
mp 433 3194 19108
intro 19109
dne 19110
+ 553 17
= 19112 18715
imp 19113 89
all 19114
imp 19115 89
= 18894 17
imp 19117 89
all 19118
+ 18123 127
= 1550 19120
imp 19121 89
all 19122
imp 19123 89
* 8 18083
+ 19125 112
= 19112 19126
spec 19122 8 3194
* 18 18118
+ 19129 127
= 7009 19130
* 5 18083
+ 19132 112
subst 4753 553 19133 3194 4759
* 17 18118
+ 19135 127
+ 19136 1
= 19137 19130
* 18118 5
= 1 19139
refl 18894
law 19141
subst 19140 18894 17 3194 19142
subst 9542 17 18894 19143 9544
+ 19136 19139
= 19145 1
* 1 13382
+ 3199 112
+ 13383 19148
+ 5 19149
+ 8112 19150
+ 19147 19151
+ 1 19152
= 1 19130
= 19130 1
+ 13383 3199
+ 5 19156
+ 8112 19157
+ 19147 19158
+ 1 19159
+ 19160 112
+ 13403 3099
+ 17 19162
+ 11478 19163
+ 14594 19164
+ 5 19165
+ 19166 127
= 19167 1
+ 19159 112
+ 1 19169
+ 19165 127
+ 5 19171
= 19172 8
= 19171 1
+ 19158 112
+ 19147 19175
+ 19164 127
+ 14594 19177
+ 14594 1
= 19178 19179
= 19177 1
+ 19157 112
+ 8112 19182
+ 19163 127
+ 11478 19184
+ 11478 1
= 19185 19186
= 19184 1
+ 19156 112
+ 5 19189
+ 19162 127
+ 17 19191
= 19192 25
+ 19162 1
+ 13403 3100
= 19194 19195
+ 13540 5
+ 19197 1
+ 13540 8
= 19198 19199
all 19200
spec 23 13383 3194
spec 19201 3199 19202
spec 19196 112 19203
refl 19190
law 19205
subst 19193 19189 19149 19204 19206
+ 19163 1
+ 17 19194
= 19208 19209
+ 112 8
= 159 19211
all 19212
spec 23 5 3194
spec 19213 19156 19214
spec 19210 112 19215
subst 19188 19190 19150 19207 19216
refl 19183
law 19218
subst 19187 19182 19150 19217 19219
+ 19164 1
+ 11478 19208
= 19221 19222
+ 11480 5
+ 19224 1
+ 11480 8
= 19225 19226
all 19227
spec 23 8112 3194
spec 19228 19157 19229
spec 19223 112 19230
subst 19181 19183 19151 19220 19231
refl 19176
law 19233
subst 19180 19175 19151 19232 19234
+ 19165 1
+ 14594 19221
= 19236 19237
+ 14600 5
+ 19239 1
+ 14600 8
= 19240 19241
all 19242
spec 23 19147 3194
spec 19243 19158 19244
spec 19238 112 19245
subst 19174 19176 19152 19235 19246
refl 19170
law 19248
subst 19173 19169 19152 19247 19249
+ 19166 1
+ 5 19236
= 19251 19252
spec 23 1 3194
spec 22 19159 19254
spec 19253 112 19255
subst 19168 19170 19153 19250 19256
= 19130 5979
= 19129 1
+ 13382 247
+ 51 19260
* 13 19261
+ 5 17
+ 13376 553
+ 51 19264
* 19263 19265
= 19266 1
+ 19147 8112
+ 1 19268
+ 19269 19157
+ 14594 11478
+ 5 19271
+ 19272 19163
= 19273 1
+ 19268 19157
+ 1 19275
+ 19271 19163
+ 5 19277
= 19278 8
+ 19271 1
+ 14594 19186
= 19280 19281
spec 19243 8112 19244
spec 19282 19157 19283
refl 19276
law 19285
subst 19279 19275 19159 19284 19286
+ 19272 1
+ 5 19280
= 19288 19289
spec 22 19268 19254
spec 19290 19157 19291
subst 19274 19276 19160 19287 19292
* 1 19261
* 5 19261
+ 19294 19295
* 5 19265
* 17 19265
+ 19297 19298
= 19299 1
+ 19269 19295
+ 19272 19298
= 19302 19288
= 19298 1
* 5 19260
+ 10767 19305
* 17 51
* 17 19264
+ 19307 19308
= 19309 1
+ 5 19305
+ 17 19308
= 19312 25
+ 13376 1
* 17 19314
+ 13403 70
= 19315 19316
spec 14542 13382 14543
spec 19317 247 19318
refl 19311
law 19320
subst 19313 19305 19156 19319 19321
+ 1 19308
= 19309 19323
spec 53 5 3194
refl 19306
law 19326
subst 19324 10767 5 19325 19327
subst 19310 19311 19157 19322 19328
* 17 231
+ 19307 70
= 19330 19331
spec 14542 51 14543
spec 19332 19260 19333
subst 19304 19306 19157 19329 19334
refl 19301
law 19336
subst 19303 19295 19157 19335 19337
+ 1 19298
= 19299 19339
= 19297 1
* 1 19260
+ 52 19342
* 5 19264
+ 10767 19344
= 19345 1
+ 1 19342
+ 5 19344
= 19348 8
* 5 19314
+ 14594 59
= 19350 19351
spec 74 1 3194
spec 73 13382 19353
spec 19352 247 19354
refl 19347
law 19356
subst 19349 19342 19268 19355 19357
+ 1 19344
= 19345 19359
refl 19343
law 19361
subst 19360 52 1 10770 19362
subst 19346 19347 19269 19358 19363
* 5 231
+ 10767 59
= 19365 19366
spec 73 51 19353
spec 19367 19260 19368
subst 19341 19343 19269 19364 19369
refl 19296
law 19371
subst 19340 19294 19269 19370 19372
subst 19300 19301 19270 19338 19373
* 19263 1
+ 59 70
= 19375 19376
spec 80 1 3194
spec 79 5 19378
spec 19377 19261 19379
subst 19267 19296 19270 19374 19380
subst 19267 19270 19160 19293 19381
* 13 18083
* 19263 18118
= 19384 19375
= 18118 1
+ 19260 51
+ 19264 51
= 19388 1
+ 13382 3478
+ 13376 231
+ 51 19314
= 19391 19392
+ 13405 8
+ 13405 1
+ 5 19395
= 19394 19396
all 19397
spec 34 13382 3194
spec 19398 51 19399
spec 19393 247 19400
+ 13382 4646
+ 13376 5739
= 19403 19314
refl 19402
law 19405
subst 19404 4646 3478 12643 19406
+ 19264 1
+ 13376 1284
= 19408 19409
+ 13405 5
+ 19411 1
= 19412 19394
all 19413
spec 23 13382 3194
spec 19414 247 19415
spec 19410 51 19416
subst 19389 19402 19390 19407 19417
subst 19389 19390 19261 19401 19418
s 19260
= 1 19388
+ 19260 0
s 19422
+ 19264 0
s 19424
= 19425 193
add0 19260
law 19427
refl 19423
law 19429
subst 19426 19422 19260 19428 19430
addS 19260 0
law 19432
subst 19389 19423 19420 19431 19433
refl 19387
law 19435
subst 19421 19387 19420 19434 19436
= 18118 193
= 18117 1
* 2923 247
* 3478 553
= 19441 1
+ 247 13382
spec 12641 13382 12642
+ 18801 13382
* 51 553
+ 19446 13376
+ 1 13376
= 19447 19448
spec 56 247 3194
refl 19445
law 19451
subst 19449 18801 247 19450 19452
= 14549 14551
spec 12878 127 12879
spec 19454 247 19455
subst 19442 19445 19443 19453 19456
subst 19442 19443 19260 19444 19457
= 18117 10885
= 248 1
s 10594
= 12647 193
add0 127
law 19463
refl 19461
law 19465
subst 19462 10594 127 19464 19466
addS 127 0
law 19468
subst 4648 19461 245 19467 19469
subst 4647 4645 245 19470 4662
subst 19460 4645 2923 4659 19471
refl 18082
law 19473
subst 19459 245 2923 19472 19474
subst 19439 19440 19260 19458 19475
refl 18083
law 19477
subst 19438 18082 19260 19476 19478
subst 19386 19420 19387 19437 19479
subst 19386 19387 19261 19419 19480
refl 19383
law 19482
subst 19385 18083 19261 19481 19483
= 19129 18123
spec 18656 1 18657
refl 19125
law 19487
subst 19485 8 13 19486 19488
subst 19259 19383 19262 19484 19489
subst 19259 19262 19160 19382 19490
refl 19126
law 19492
subst 19258 19125 19160 19491 19493
subst 19155 19161 19153 19257 19494
subst 19154 19126 19153 19495 19493
+ 19150 19269
+ 3099 127
+ 13403 19498
+ 17 19499
+ 19500 19272
= 19501 1
+ 8112 19149
+ 19147 19503
+ 1 19504
+ 5 19505
+ 11478 19499
+ 14594 19507
+ 5 19508
+ 17 19509
= 19510 1
+ 5 19504
+ 1 19512
+ 17 19508
+ 5 19514
= 19515 8
= 19514 1
+ 5 19503
+ 19147 19518
+ 17 19507
+ 14594 19520
= 19521 19179
+ 17 19186
+ 11478 25
= 19523 19524
+ 5 113
= 19211 19526
all 19527
spec 34 5 3194
spec 19528 8112 19529
spec 19525 19149 19530
refl 19519
law 19532
subst 19522 19518 19151 19531 19533
+ 17 19179
+ 14594 25
= 19535 19536
spec 19528 19147 19529
spec 19537 19503 19538
subst 19517 19519 19152 19534 19539
refl 19513
law 19541
subst 19516 19512 19152 19540 19542
spec 19528 1 19529
spec 32 19504 19544
subst 19511 19513 19153 19543 19545
+ 19149 19269
+ 5 19547
+ 19499 19272
+ 17 19549
= 19550 25
= 19549 1
+ 8112 19148
+ 19147 19553
+ 1 19554
+ 13383 19555
+ 11478 19498
+ 14594 19557
+ 5 19558
+ 13403 19559
= 19560 1
+ 13383 19554
+ 1 19562
+ 13403 19558
+ 5 19564
= 19565 8
= 19564 1
+ 13383 19553
+ 19147 19568
+ 13403 19557
+ 14594 19570
= 19571 19179
+ 13403 19186
+ 13403 1
+ 11478 19574
= 19573 19575
+ 13540 1
+ 5 19577
= 19199 19578
all 19579
spec 34 13383 3194
spec 19580 8112 19581
spec 19576 19148 19582
refl 19569
law 19584
subst 19572 19568 19503 19583 19585
+ 13403 19179
+ 14594 19574
= 19587 19588
spec 19580 19147 19581
spec 19589 19553 19590
subst 19567 19569 19504 19586 19591
refl 19563
law 19593
subst 19566 19562 19504 19592 19594
+ 13403 8
+ 5 19574
= 19596 19597
spec 19580 1 19581
spec 19598 19554 19599
subst 19561 19563 19505 19595 19600
+ 19148 19269
+ 13383 19602
+ 19498 19272
+ 13403 19604
= 19605 19574
= 19604 1
+ 8112 112
+ 19147 19608
+ 1 19609
+ 3199 19610
+ 11478 127
+ 14594 19612
+ 5 19613
+ 3099 19614
= 19615 1
+ 3199 19609
+ 1 19617
+ 3099 19613
+ 5 19619
= 19620 8
= 19619 1
+ 3199 19608
+ 19147 19623
+ 3099 19612
+ 14594 19625
= 19626 19179
+ 3099 19186
+ 11478 3100
= 19628 19629
+ 3114 8
+ 5 3115
= 19631 19632
all 19633
spec 34 3199 3194
spec 19634 8112 19635
spec 19630 112 19636
refl 19624
law 19638
subst 19627 19623 19553 19637 19639
+ 3099 19179
+ 14594 3100
= 19641 19642
spec 19634 19147 19635
spec 19643 19608 19644
subst 19622 19624 19554 19640 19645
refl 19618
law 19647
subst 19621 19617 19554 19646 19648
+ 3099 8
+ 5 3100
= 19650 19651
spec 19634 1 19635
spec 19652 19609 19653
subst 19616 19618 19555 19649 19654
+ 112 19269
+ 3199 19656
+ 127 19272
+ 3099 19658
= 19659 3100
= 19658 1
+ 112 19268
+ 1 19662
+ 127 19271
+ 5 19664
= 19665 8
= 19664 1
+ 112 8112
+ 19147 19668
+ 127 11478
+ 14594 19670
= 19671 19179
= 128 5979
spec 15 112 3194
spec 19673 8112 19674
refl 19669
law 19676
subst 19672 19668 19608 19675 19677
+ 127 19179
+ 14594 128
= 19679 19680
+ 247 8
+ 5 2219
= 19682 19683
all 19684
spec 34 112 3194
spec 19685 19147 19686
spec 19681 8112 19687
subst 19667 19669 19609 19678 19688
refl 19663
law 19690
subst 19666 19662 19609 19689 19691
+ 5 128
= 12949 19693
spec 19685 1 19686
spec 19694 19268 19695
subst 19661 19663 19610 19692 19696
refl 19657
law 19698
subst 19660 19656 19610 19697 19699
+ 19498 1
+ 3099 128
= 19701 19702
+ 3114 5
+ 19704 1
= 19705 19631
all 19706
spec 23 3199 3194
spec 19707 112 19708
spec 19703 19269 19709
subst 19607 19657 19611 19700 19710
subst 19607 19611 19555 19655 19711
refl 19603
law 19713
subst 19606 19602 19555 19712 19714
+ 19499 1
+ 13403 19701
= 19716 19717
spec 19201 19148 19202
spec 19718 19269 19719
subst 19552 19603 19556 19715 19720
subst 19552 19556 19505 19601 19721
refl 19548
law 19723
subst 19551 19547 19505 19722 19724
+ 19500 1
+ 17 19716
= 19726 19727
spec 19213 19149 19214
spec 19728 19269 19729
subst 19502 19548 19506 19725 19730
subst 19502 19506 19153 19546 19731
+ 19150 18894
+ 19500 19139
= 19734 19726
= 19139 1
* 19261 1
* 19265 5
= 19738 1
* 19260 1
+ 55 19740
* 19264 5
+ 456 19742
= 19743 1
+ 1 19740
+ 5 19742
= 19746 8
= 19742 1
* 13382 1
+ 19749 7836
* 13376 5
+ 19751 8178
= 19752 1
+ 19147 7836
+ 14594 8178
= 19755 19179
refl 19754
law 19757
subst 19756 7836 8112 13917 19758
= 19752 14558
= 19751 1
* 127 8112
* 247 11478
= 19763 1
* 8099 247
spec 8165 247 8166
* 6467 247
* 4450 553
= 19768 10885
refl 19767
law 19770
subst 19769 6467 8099 8137 19771
= 1 19768
spec 8177 247 8184
subst 19773 19767 19762 19774 19771
subst 19764 19767 19765 19772 19775
subst 19764 19765 19147 19766 19776
* 127 7836
* 247 8178
= 19779 7836
refl 19778
law 19781
subst 19780 7836 8112 13917 19782
spec 14766 1 14767
subst 19761 19778 19762 19783 19784
subst 19761 19762 19147 19777 19785
refl 19750
law 19787
subst 19760 19749 19147 19786 19788
subst 19753 19754 19268 19759 19789
* 19264 1
+ 14764 10865
= 19791 19792
* 19411 1
+ 14790 59
= 19794 19795
all 19796
spec 80 13382 3194
spec 19797 247 19798
spec 19793 1 19799
subst 19748 19750 19268 19790 19800
refl 19745
law 19802
subst 19747 19740 19268 19801 19803
+ 1 19742
= 19743 19805
refl 19741
law 19807
subst 19806 55 1 14560 19808
subst 19744 19745 19269 19804 19809
* 19265 1
+ 55 19791
= 19811 19812
spec 12878 19260 12879
spec 19813 1 19814
subst 19739 19741 19269 19810 19815
= 19139 64
subst 19817 18083 19261 19481 19142
subst 19736 19737 19269 19816 19818
refl 19733
law 19820
subst 19735 18894 19269 19819 19821
+ 1 19139
= 19145 19823
= 19136 1
= 19136 5979
= 19135 1
= 19135 70
refl 19132
law 19829
subst 19828 18083 19261 19481 19830
subst 19827 19295 19157 19335 19831
refl 19133
law 19833
subst 19826 19132 19157 19832 19834
subst 19825 19182 19150 19217 19835
+ 19133 18894
refl 19837
law 19838
subst 19824 19133 19150 19836 19839
subst 19146 19733 19497 19822 19840
subst 19146 19497 19153 19732 19841
subst 19146 19153 19126 19496 19842
subst 19138 18894 17 19144 19843
subst 19131 19133 553 19134 19844
mp 19127 19128 19845
intro 19846
mp 19124 3194 19847
intro 19848
gen 19849
mp 19119 3194 19850
intro 19851
dne 19852
mp 19116 3194 19853
intro 19854
gen 19855
mp 430 19111 19856
intro 19857
dne 19858
mp 856 19105 19859
intro 19860
intro 19861
intro 19862
gen 19863
gen 19864
gen 19865
gen 19866
gen 19867
mp 866 19098 19868
intro 19869
* 655 275
+ 112 19871
= 19872 1
* 1 10879
* 112 112
* 17 19875
* 1 19876
+ 17 10879
+ 5 19878
+ 19877 19879
+ 19874 19880
+ 13372 19881
+ 64 19882
* 5 275
+ 19884 112
* 19885 245
+ 19886 17
= 1 19887
= 19887 1
+ 19877 19878
+ 19874 19890
+ 13372 19891
+ 64 19892
+ 19893 5
* 112 127
* 5 19895
* 127 127
* 112 19897
* 5 19898
+ 112 19895
+ 19899 19900
+ 19896 19901
+ 13416 19902
+ 8104 19903
+ 19904 17
= 19905 1
+ 19892 5
+ 64 19907
+ 19903 17
+ 8104 19909
= 19910 14120
= 19909 1
+ 19891 5
+ 13372 19913
+ 19902 17
+ 13416 19915
= 19916 13445
= 19915 1
+ 19890 5
+ 19874 19919
+ 19901 17
+ 19896 19921
+ 19896 1
= 19922 19923
= 19921 1
+ 19878 5
+ 19877 19926
+ 19900 17
+ 19899 19928
+ 19899 1
= 19929 19930
= 19928 1
+ 5 10879
+ 17 19933
+ 112 25
+ 17 113
= 19935 19936
all 19694
spec 34 17 3194
spec 19938 5 19939
spec 19937 10879 19940
+ 17 14098
+ 19895 17
+ 112 19943
= 19944 113
+ 19895 1
+ 1 19895
= 19946 19947
spec 15 10879 3194
spec 19948 5 19949
refl 19942
law 19951
subst 19945 14098 19933 19950 19952
+ 19900 1
+ 112 19946
= 19954 19955
spec 12951 10879 12952
spec 19956 5 19957
subst 19932 19942 19934 19953 19958
subst 19932 19934 19879 19941 19959
refl 19927
law 19961
subst 19931 19926 19879 19960 19962
+ 19901 1
+ 19899 19954
= 19964 19965
* 247 247
* 127 19967
* 17 19968
+ 19969 5
+ 19970 1
+ 19969 8
= 19971 19972
all 19973
spec 23 19877 3194
spec 19974 19878 19975
spec 19966 5 19976
subst 19925 19927 19880 19963 19977
refl 19920
law 19979
subst 19924 19919 19880 19978 19980
+ 19902 1
+ 19896 19964
= 19982 19983
* 17 13382
+ 19985 5
+ 19986 1
+ 19985 8
= 19987 19988
all 19989
spec 23 19874 3194
spec 19990 19890 19991
spec 19984 5 19992
subst 19918 19920 19881 19981 19993
refl 19914
law 19995
subst 19917 19913 19881 19994 19996
+ 19903 1
+ 13416 19982
= 19998 19999
spec 13821 19891 13822
spec 20000 5 20001
subst 19912 19914 19882 19997 20002
refl 19908
law 20004
subst 19911 19907 19882 20003 20005
+ 19904 1
+ 8104 19998
= 20007 20008
spec 15017 19892 15018
spec 20009 5 20010
subst 19906 19908 19883 20006 20011
= 19887 42
= 19886 1
+ 19874 17
+ 64 20015
* 20016 3358
+ 19896 112
+ 8104 20018
* 20019 2923
= 20020 1
+ 64 13372
+ 20022 19891
+ 8104 13416
+ 20024 1
+ 8104 13445
= 20025 20026
spec 15017 13372 15018
spec 20027 19891 20028
* 64 3358
* 20015 3358
+ 20030 20031
* 8104 2923
* 20018 2923
+ 20033 20034
= 20035 1
+ 20022 20031
+ 20024 20034
= 20038 20025
= 20034 1
+ 19874 19877
+ 20041 19878
+ 19896 19899
+ 20043 1
+ 19896 19930
= 20044 20045
spec 19990 19877 19991
spec 20046 19878 20047
* 19874 3358
* 17 3358
+ 20049 20050
* 19896 2923
* 112 2923
+ 20052 20053
= 20054 1
+ 20041 20050
+ 20043 20053
= 20057 20044
= 20053 1
+ 19307 10879
* 112 51
+ 20061 19895
= 20062 19947
spec 53 17 3194
refl 20060
law 20065
subst 20063 19307 17 20064 20066
* 112 231
+ 20061 696
= 20068 20069
* 127 8
+ 284 6467
= 20071 20072
all 20073
spec 74 17 3194
spec 20074 51 20075
spec 20070 112 20076
subst 20059 20060 19878 20067 20077
refl 20056
law 20079
subst 20058 20050 19878 20078 20080
+ 1 20053
= 20054 20082
= 20052 1
* 19874 51
* 19874 112
+ 20085 20086
* 19896 51
* 19896 127
+ 20088 20089
= 20090 1
+ 19874 20086
+ 19896 20089
= 20093 19923
= 20089 1
* 10879 112
* 1 20096
* 19895 127
* 5 20098
= 20099 59
* 19895 1
* 112 6467
= 20101 20102
* 284 1
= 20104 8191
all 20105
spec 86 17 3194
spec 20106 112 20107
spec 20103 112 20108
refl 20097
law 20110
subst 20100 20096 19876 20109 20111
* 19896 1
* 5 20101
= 20113 20114
spec 85 10879 8108
spec 20115 112 20116
subst 20095 20097 19877 20112 20117
refl 20092
law 20119
subst 20094 20086 19877 20118 20120
+ 1 20089
= 20090 20122
spec 53 19874 3194
refl 20087
law 20125
subst 20123 20085 19874 20124 20126
subst 20091 20092 20041 20121 20127
* 19896 231
+ 20088 20113
= 20129 20130
* 19985 8
* 19985 5
* 19985 1
+ 20133 20134
= 20132 20135
all 20136
spec 74 19874 3194
spec 20137 51 20138
spec 20131 112 20139
subst 20084 20087 20041 20128 20140
refl 20051
law 20142
subst 20083 20049 20041 20141 20143
subst 20055 20056 20042 20081 20144
* 20018 1
+ 20113 696
= 20146 20147
* 19986 1
+ 20134 59
= 20149 20150
all 20151
spec 80 19874 3194
spec 20152 17 20153
spec 20148 3358 20154
subst 20040 20051 20042 20145 20155
subst 20040 20042 19891 20048 20156
refl 20037
law 20158
subst 20039 20031 19891 20157 20159
+ 1 20034
= 20035 20161
= 20033 1
* 64 51
+ 20164 14049
* 8104 51
+ 20166 14052
= 20167 1
+ 64 14049
+ 8104 14052
= 20170 14120
refl 20169
law 20172
subst 20171 14049 13372 14090 20173
+ 1 14052
= 20167 20175
spec 53 64 3194
refl 20165
law 20178
subst 20176 20164 64 20177 20179
subst 20168 20169 20022 20174 20180
* 8104 231
+ 20166 8105
= 20182 20183
spec 14981 51 14982
spec 20184 112 20185
subst 20163 20165 20022 20181 20186
refl 20032
law 20188
subst 20162 20030 20022 20187 20189
subst 20036 20037 20023 20160 20190
* 20019 1
+ 8105 20146
= 20192 20193
spec 14102 20015 14103
spec 20194 3358 20195
subst 20021 20032 20023 20191 20196
subst 20021 20023 19893 20029 20197
* 20016 268
* 20019 245
= 20200 20192
= 245 1
+ 112 51
spec 19673 51 19674
= 1 4645
= 4645 1
s 10561
= 19461 193
add0 112
law 20209
refl 20207
law 20211
subst 20208 10561 112 20210 20212
addS 112 0
law 20214
subst 20206 20207 268 20213 20215
refl 20203
law 20217
subst 20205 20203 268 20216 20218
subst 20202 20203 3358 20204 20219
refl 20199
law 20221
subst 20201 268 3358 20220 20222
* 1 245
= 19886 20224
= 19885 1
+ 64 19874
+ 20227 17
+ 8104 19896
+ 20229 1
+ 8104 19923
= 20230 20231
spec 15017 19874 15018
spec 20232 17 20233
= 19885 7009
= 19884 1
* 1 19933
* 5 25
+ 8104 59
= 20238 20239
spec 73 5 19353
spec 20240 10879 20241
= 19884 59
= 275 1
= 275 42
= 6467 8099
spec 66 112 3194
spec 20246 17 20247
refl 835
law 20249
subst 20245 314 10879 20248 20250
subst 20244 14098 19933 19950 20251
refl 838
law 20253
subst 20243 835 19933 20252 20254
subst 20236 20237 20227 20242 20255
refl 839
law 20257
subst 20235 838 20227 20256 20258
subst 20226 20228 20016 20234 20259
refl 840
law 20261
subst 20225 839 20016 20260 20262
subst 20014 20199 20017 20223 20263
subst 20014 20017 19893 20198 20264
refl 841
law 20266
subst 20013 840 19893 20265 20267
subst 19889 19894 19883 20012 20268
subst 19888 841 19883 20269 20267
+ 19877 19933
+ 19874 20271
+ 13372 20272
+ 64 20273
+ 17 20274
+ 17 19895
+ 19899 20276
+ 19896 20277
+ 13416 20278
+ 8104 20279
+ 112 20280
= 20281 1
+ 17 20273
+ 64 20283
+ 112 20279
+ 8104 20285
= 20286 14120
= 20285 1
+ 17 20272
+ 13372 20289
+ 112 20278
+ 13416 20291
= 20292 13445
= 20291 1
+ 17 20271
+ 19874 20295
+ 112 20277
+ 19896 20297
= 20298 19923
= 20297 1
+ 19877 19934
+ 112 20276
+ 19899 20302
= 20303 19930
refl 20301
law 20305
subst 20304 19934 19879 19941 20306
+ 112 19930
+ 19899 113
= 20308 20309
spec 19938 19877 19939
spec 20310 19933 20311
subst 20300 20301 19880 20307 20312
refl 20296
law 20314
subst 20299 20295 19880 20313 20315
+ 112 19923
+ 19896 113
= 20317 20318
spec 19938 19874 19939
spec 20319 20271 20320
subst 20294 20296 19881 20316 20321
refl 20290
law 20323
subst 20293 20289 19881 20322 20324
+ 112 13445
+ 13416 113
= 20326 20327
spec 19938 13372 19939
spec 20328 20272 20329
subst 20288 20290 19882 20325 20330
refl 20284
law 20332
subst 20287 20283 19882 20331 20333
+ 112 14120
+ 8104 113
= 20335 20336
spec 19938 64 19939
spec 20337 20273 20338
subst 20282 20284 19883 20334 20339
= 19872 113
= 19871 1
+ 1 10900
+ 51 20343
* 20344 19933
+ 5 7363
+ 51 20346
* 20347 20276
= 20348 1
+ 13372 20041
+ 64 20350
+ 19933 20351
+ 13416 20043
+ 8104 20353
+ 20276 20354
= 20355 1
+ 19877 10879
+ 19874 20357
+ 13372 20358
+ 64 20359
+ 5 20360
+ 19899 19895
+ 19896 20362
+ 13416 20363
+ 8104 20364
+ 17 20365
= 20366 1
+ 5 20359
+ 64 20368
+ 17 20364
+ 8104 20370
= 20371 14120
= 20370 1
+ 5 20358
+ 13372 20374
+ 17 20363
+ 13416 20376
= 20377 13445
= 20376 1
+ 5 20357
+ 19874 20380
+ 17 20362
+ 19896 20382
= 20383 19923
+ 17 19930
+ 19899 25
= 20385 20386
spec 19528 19877 19529
spec 20387 10879 20388
refl 20381
law 20390
subst 20384 20380 20271 20389 20391
+ 17 19923
+ 19896 25
= 20393 20394
spec 19528 19874 19529
spec 20395 20357 20396
subst 20379 20381 20272 20392 20397
refl 20375
law 20399
subst 20378 20374 20272 20398 20400
+ 17 13445
+ 13416 25
= 20402 20403
spec 19528 13372 19529
spec 20404 20358 20405
subst 20373 20375 20273 20401 20406
refl 20369
law 20408
subst 20372 20368 20273 20407 20409
+ 17 14120
+ 8104 25
= 20411 20412
spec 19528 64 19529
spec 20413 20359 20414
subst 20367 20369 20274 20410 20415
+ 10879 20351
+ 5 20417
+ 19895 20354
+ 17 20419
= 20420 25
= 20419 1
+ 10879 20350
+ 64 20423
+ 19895 20353
+ 8104 20425
= 20426 14120
= 20425 1
+ 10879 20041
+ 13372 20429
+ 19895 20043
+ 13416 20431
= 20432 13445
= 20431 1
+ 10879 19877
+ 19874 20435
+ 19895 19899
+ 19896 20437
= 20438 19923
spec 19948 19877 19949
refl 20436
law 20441
subst 20439 20435 20357 20440 20442
+ 19895 19923
+ 19896 19946
= 20444 20445
+ 13382 8
+ 13382 1
+ 5 20448
= 20447 20449
all 20450
spec 34 10879 3194
spec 20451 19874 20452
spec 20446 19877 20453
subst 20434 20436 20358 20443 20454
refl 20430
law 20456
subst 20433 20429 20358 20455 20457
+ 19895 13445
+ 13416 19946
= 20459 20460
spec 20451 13372 20452
spec 20461 20041 20462
subst 20428 20430 20359 20458 20463
refl 20424
law 20465
subst 20427 20423 20359 20464 20466
+ 19895 14120
+ 8104 19946
= 20468 20469
spec 20451 64 20452
spec 20470 20350 20471
subst 20422 20424 20360 20467 20472
refl 20418
law 20474
subst 20421 20417 20360 20473 20475
+ 20276 1
+ 17 19946
= 20477 20478
spec 19213 10879 19214
spec 20479 20351 20480
subst 20356 20418 20361 20476 20481
subst 20356 20361 20274 20416 20482
* 51 19933
* 20343 19933
+ 20484 20485
* 51 20276
* 20346 20276
+ 20487 20488
= 20489 1
+ 19933 20485
+ 20276 20488
= 20492 20477
= 20488 1
+ 13372 19877
+ 20227 20495
+ 13416 19899
+ 20229 20497
= 20498 1
+ 19874 20495
+ 64 20500
+ 19896 20497
+ 8104 20502
= 20503 14120
+ 19896 13445
+ 13416 19923
= 20505 20506
+ 19985 1
+ 5 20508
= 19988 20509
all 20510
spec 34 19874 3194
spec 20511 13372 20512
spec 20507 19877 20513
refl 20501
law 20515
subst 20504 20500 20350 20514 20516
spec 20232 20495 20233
subst 20499 20501 20351 20517 20518
* 10900 19933
+ 20237 20520
* 5 20276
* 7363 20276
+ 20522 20523
= 20524 1
+ 20227 20520
+ 20229 20523
= 20527 20230
= 20523 1
* 10900 5
* 10900 10879
+ 20530 20531
* 7363 17
* 7363 19895
+ 20533 20534
= 20535 1
+ 13372 20531
+ 13416 20534
= 20538 13445
= 20534 1
* 112 10879
* 1 20541
* 127 19895
* 5 20543
= 20544 59
= 20543 1
* 314 112
* 274 127
= 20548 8099
refl 20547
law 20550
subst 20549 314 10879 20248 20551
= 1 20548
* 274 1
* 127 696
= 20554 20555
spec 13864 17 13865
spec 20556 112 20557
subst 20553 20547 20541 20558 20551
subst 20546 20547 20096 20552 20559
subst 20546 20096 19876 20109 20560
refl 20542
law 20562
subst 20545 20541 19876 20561 20563
= 7364 8132
spec 85 112 8108
spec 20565 10879 20566
subst 20540 20542 19877 20564 20567
refl 20537
law 20569
subst 20539 20531 19877 20568 20570
+ 1 20534
= 20535 20572
= 20533 1
* 1 148
* 5 146
= 20576 59
spec 20246 5 20247
refl 20575
law 20579
subst 20577 148 13371 20578 20580
spec 20565 5 20566
subst 20574 20575 13372 20581 20582
refl 20532
law 20584
subst 20573 20530 13372 20583 20585
subst 20536 20537 20495 20571 20586
* 7363 25
+ 20533 7364
= 20588 20589
* 7837 8
+ 7838 8141
= 20591 20592
all 20593
spec 74 10900 3194
spec 20594 5 20595
spec 20590 10879 20596
subst 20529 20532 20495 20587 20597
refl 20526
law 20599
subst 20528 20520 20495 20598 20600
+ 1 20523
= 20524 20602
refl 20521
law 20604
subst 20603 20237 20227 20242 20605
subst 20525 20526 20496 20601 20606
* 20346 1
+ 59 7364
= 20608 20609
spec 79 10900 19378
spec 20610 19933 20611
subst 20494 20521 20496 20607 20612
subst 20494 20496 20351 20519 20613
refl 20491
law 20615
subst 20493 20485 20351 20614 20616
+ 1 20488
= 20489 20618
= 20487 1
* 51 10879
+ 456 20621
* 51 19895
+ 12814 20623
= 20624 1
+ 5 20621
+ 17 20623
= 20627 25
spec 56 10879 3194
refl 20626
law 20630
subst 20628 20621 10879 20629 20631
+ 1 20623
= 20624 20633
refl 20622
law 20635
subst 20634 456 5 14184 20636
subst 20625 20626 19933 20632 20637
* 51 25
+ 12814 55
= 20639 20640
spec 14026 5 14027
spec 20641 10879 20642
subst 20620 20622 19933 20638 20643
refl 20486
law 20645
subst 20619 20484 19933 20644 20646
subst 20490 20491 20352 20617 20647
* 20347 1
+ 55 20608
= 20649 20650
spec 12878 20343 12879
spec 20651 19933 20652
subst 20349 20486 20352 20648 20653
subst 20349 20352 20274 20483 20654
* 20344 835
* 20347 275
= 20657 20649
refl 20656
law 20659
subst 20658 835 19933 20252 20660
* 1 275
= 19871 20662
= 655 1
+ 20343 51
+ 20346 51
= 20666 1
+ 51 10900
+ 1 20668
+ 5 231
= 20670 4768
spec 34 1 3194
spec 33 51 20672
spec 20671 10900 20673
+ 10900 51
+ 1 20675
+ 7363 51
+ 5 20677
= 20678 8
+ 7363 1
+ 1 7363
= 20680 20681
spec 15 10900 3194
spec 20682 51 20683
refl 20676
law 20685
subst 20679 20675 20668 20684 20686
+ 20346 1
+ 5 20680
= 20688 20689
spec 22 10900 19254
spec 20690 51 20691
subst 20667 20676 20669 20687 20692
subst 20667 20669 20344 20674 20693
s 20343
= 1 20666
+ 20343 0
s 20697
+ 20346 0
s 20699
= 20700 193
add0 20343
law 20702
refl 20698
law 20704
subst 20701 20697 20343 20703 20705
addS 20343 0
law 20707
subst 20667 20698 20695 20706 20708
refl 20665
law 20710
subst 20696 20665 20695 20709 20711
= 655 193
= 253 1
* 3358 1
* 2923 5
= 20716 1
+ 55 696
+ 456 284
= 20719 1
+ 1 696
+ 5 284
= 20722 8
spec 20246 1 20247
refl 20721
law 20725
subst 20723 696 10900 20724 20726
+ 1 284
= 20719 20728
refl 20718
law 20730
subst 20729 55 1 14560 20731
subst 20720 20721 20343 20727 20732
* 2923 1
+ 55 6467
= 20734 20735
spec 12878 112 12879
spec 20736 1 20737
subst 20717 20718 20343 20733 20738
= 253 64
refl 364
law 20741
subst 20740 268 3358 20220 20742
subst 20714 20715 20343 20739 20743
refl 834
law 20745
subst 20713 364 20343 20744 20746
subst 20664 20695 20665 20712 20747
subst 20664 20665 20344 20694 20748
refl 836
law 20750
subst 20663 834 20344 20749 20751
subst 20342 20656 20345 20661 20752
subst 20342 20345 20274 20655 20753
refl 837
law 20755
subst 20341 836 20274 20754 20756
subst 19873 20275 19883 20340 20757
subst 19873 19883 841 20270 20758
gen 20759
gen 20760
gen 20761
gen 20762
mp 846 19870 20763
intro 20764
imp 349 18683
all 20766
imp 20767 89
all 20768
imp 20769 89
imp 204 20770
all 20771
spec 20771 1 3194
spec 92 1 3194
mp 92 20773 20774
intro 20775
imp 376 18683
all 20777
imp 20778 89
all 20779
imp 20780 89
imp 241 20781
imp 20771 20782
all 20783
imp 1410 824
all 20785
imp 20786 89
all 20787
imp 20788 89
imp 97 20789
ind 20771
* 6 112
s 20792
* 20793 1
* 392 0
s 20795
= 20794 20796
imp 20797 89
all 20798
imp 20799 89
imp 1410 20800
all 20801
spec 20787 0 3194
spec 181 1 3194
imp 97 186
imp 474 20805
all 16302
spec 125 193 3194
spec 20807 0 20808
spec 20806 1 20809
mp 1410 20810 3194
mp 97 20811 8547
mp 180 20804 20812
intro 20813
dne 20814
intro 20815
gen 20816
mp 20802 20803 20817
intro 20818
intro 20819
mp 20790 20791 20820
spec 18622 5 18623
mp 102 20822 18625
mp 241 20823 3194
mp 204 3194 20824
* 18118 17
s 20826
= 18693 20827
imp 20828 89
all 20829
imp 20830 89
imp 10368 20831
all 20832
imp 20833 89
all 20834
imp 20835 89
* 780 5
= 20837 18895
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
all 20842
* 886 5
= 20844 18907
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 313 20851
imp 10187 20852
imp 18116 20853
imp 18109 20854
imp 17699 18166
imp 235 20856
all 20857
* 963 5
s 18933
= 20859 20860
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
all 20865
imp 20866 89
imp 241 20867
imp 7183 20868
imp 20858 20869
imp 18162 20870
all 20871
= 59 968
imp 20873 89
all 20874
imp 20875 89
imp 764 20876
imp 235 20877
all 20878
* 996 5
* 17431 1
s 20881
= 20880 20882
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 241 20889
imp 775 20890
imp 20879 20891
imp 2922 20892
all 20893
all 20894
spec 796 112 3194
spec 20895 17 20896
spec 20872 17 20897
spec 20855 5 20898
mp 760 20899 3194
mp 771 20900 3194
spec 92 17 3194
mp 10131 20901 20902
mp 1018 20903 3194
= 7 248
imp 20905 89
all 20906
imp 20907 89
* 19038 17
s 20909
= 19066 20910
imp 20911 89
all 20912
imp 20913 89
imp 20908 20914
all 20915
imp 20916 89
all 20917
imp 20918 89
= 7 554
imp 20920 89
all 20921
imp 20922 89
* 18375 1
* 18406 17
s 20925
= 20924 20926
imp 20927 89
all 20928
imp 20929 89
imp 20923 20930
all 20931
imp 20932 89
all 20933
imp 20934 89
* 127 20910
+ 20936 17
* 19038 20937
s 20938
= 19066 20939
imp 20940 89
all 20941
imp 20942 89
imp 20908 20943
all 20944
* 17 18895
+ 20946 1
spec 20933 20947 3194
* 996 1
= 20949 5
imp 20950 89
all 20951
imp 20952 89
s 19139
* 18747 20954
* 112 20954
+ 20956 5
* 18118 20957
s 20958
= 1 20939
* 19038 1
s 20961
* 127 20962
+ 20963 1
* 19038 20964
s 20965
* 19040 20962
= 20966 20967
* 18406 1
s 20969
* 5 20970
+ 20971 1
* 18406 20972
s 20973
* 18406 5
s 20975
* 20976 20970
= 20974 20977
all 20978
spec 807 18118 3194
spec 20979 112 20980
spec 20968 5 20981
refl 20959
law 20983
subst 20960 20959 20955 20982 20984
imp 7840 89
* 19040 20910
= 19066 20987
imp 20988 89
all 20989
imp 20990 89
* 18406 247
s 20992
= 20949 20993
imp 20994 89
all 20995
imp 20996 89
* 20993 5
= 20949 20998
imp 20999 89
all 21000
imp 21001 89
imp 20997 21002
= 18990 17
imp 21004 89
all 21005
imp 21006 89
= 18990 69
imp 21008 89
all 21009
imp 21010 89
imp 21007 21011
all 21012
* 193 553
s 21014
spec 707 21015 3194
spec 21013 18747 21016
spec 21003 20954 21017
= 20924 20993
imp 21019 89
all 21020
imp 21021 89
imp 2745 21022
spec 21023 1 3194
spec 210 1 3194
spec 209 127 21025
spec 710 1 3194
spec 709 127 21027
mp 20908 21028 3194
mp 7028 21026 21029
mp 20986 21030 3194
mp 283 21024 21031
mp 19070 21018 21032
mp 20991 3194 21033
intro 21034
* 18406 112
s 21036
* 20993 21037
= 20924 21038
imp 21039 89
all 21040
imp 21041 89
subst 6469 1 127 3194 6580
* 554 968
s 21044
* 21045 1
= 21046 5
imp 21047 89
all 21048
imp 21049 89
* 20954 18747
= 1 20987
* 19040 1
* 1 19040
= 21053 21054
spec 66 18747 3194
spec 21055 20954 21056
refl 20955
law 21058
subst 21052 20955 21051 21057 21059
* 17401 1
= 21061 20910
imp 21062 89
all 21063
imp 21064 89
= 21046 21037
imp 21066 89
all 21067
imp 21068 89
* 21037 5
= 21046 21070
imp 21071 89
all 21072
imp 21073 89
imp 21069 21074
* 1118 1001
s 21076
* 21077 1
= 21078 17
imp 21079 89
all 21080
imp 21081 89
= 21078 69
imp 21083 89
all 21084
imp 21085 89
imp 21082 21086
all 21087
spec 707 17372 3194
spec 21088 20954 21089
spec 21075 18747 21090
* 17372 17
= 21092 20954
spec 21063 17 3194
mp 21093 21094 3194
intro 21095
mp 21065 21091 21096
subst 21050 21051 20955 21060 21097
subst 21042 127 1 21043 21098
mp 20991 3194 21099
intro 21100
mp 20986 21035 21101
intro 21102
dne 21103
subst 20953 20955 20959 20985 21104
intro 21105
gen 21106
mp 20945 20948 21107
intro 21108
mp 20935 3194 21109
intro 21110
gen 21111
mp 20840 3194 21112
intro 21113
dne 21114
mp 20919 3194 21115
intro 21116
gen 21117
mp 20843 20904 21118
intro 21119
dne 21120
mp 20836 3194 21121
intro 21122
gen 21123
mp 20769 20825 21124
intro 21125
dne 21126
intro 21127
intro 21128
gen 21129
mp 20784 20821 21130
mp 20772 20776 21131
intro 21132
intro 21133
gen 21134
gen 21135
mp 833 20765 21136
intro 21137
s 148
* 17 21139
+ 21140 5
* 112 21141
s 21142
= 21143 1
* 17 17
* 5 21145
* 1 21146
+ 8114 8104
+ 21147 21148
+ 51 21149
s 314
* 21151 21139
= 1 21152
= 21152 1
+ 51 8104
+ 51 8114
* 21155 21156
+ 51 10879
+ 51 13371
* 21158 21159
= 21160 1
+ 21147 8104
+ 21156 21162
* 5 19876
+ 21164 10879
+ 21159 21165
= 21166 1
+ 8114 21162
+ 51 21168
+ 13371 21165
+ 51 21170
= 21171 231
+ 21164 1
+ 13371 21173
+ 13371 1
+ 21164 21175
= 21174 21176
+ 13415 8
+ 13415 1
+ 5 21179
= 21178 21180
all 21181
spec 34 8114 3194
spec 21182 21147 21183
spec 21177 8104 21184
refl 21169
law 21186
subst 21172 21168 21149 21185 21187
+ 21159 1
+ 51 21175
= 21189 21190
spec 4770 8114 4771
spec 21191 21162 21192
subst 21167 21169 21150 21188 21193
* 51 21156
* 8104 21156
+ 21195 21196
* 51 21159
* 10879 21159
+ 21198 21199
= 21200 1
+ 21156 21196
+ 21159 21199
= 21203 21189
= 21199 1
+ 8104 21147
+ 10879 1
+ 1 10879
= 21207 21208
spec 15 8104 3194
spec 21209 21147 21210
* 8104 8114
+ 20166 21212
* 10879 51
* 10879 13371
+ 21214 21215
= 21216 1
+ 8104 21212
+ 10879 21215
= 21219 21207
= 21215 1
* 1 21145
* 5 21222
* 5 19875
* 17 21224
= 21225 1
* 64 21145
spec 8107 21145 8109
* 59 21145
* 69 19875
* 1 19875
= 21230 21231
refl 21229
law 21233
subst 21232 59 64 8117 21234
= 1 21230
spec 84 21145 8127
subst 21236 21229 21223 21237 21234
subst 21226 21229 21227 21235 21238
subst 21226 21227 21147 21228 21239
* 17 8114
* 5 21241
* 112 13371
* 17 21243
= 21244 70
= 21243 1
* 8114 17
* 13371 1
* 5 696
= 21248 21249
spec 85 17 8108
spec 21250 17 21251
* 70 17
* 148 112
= 21254 10900
spec 10923 1 10924
refl 21253
law 21257
subst 21255 70 8114 21256 21258
= 1 21254
spec 20106 1 20107
spec 8124 17 21261
subst 21260 21253 21241 21262 21258
subst 21246 21253 21247 21259 21263
subst 21246 21247 21222 21252 21264
refl 21242
law 21266
subst 21245 21241 21222 21265 21267
spec 10934 8114 10935
subst 21221 21242 21223 21268 21269
subst 21221 21223 21147 21240 21270
refl 21218
law 21272
subst 21220 21212 21147 21271 21273
+ 1 21215
= 21216 21275
spec 53 8104 3194
refl 21213
law 21278
subst 21276 20166 8104 21277 21279
subst 21217 21218 21206 21274 21280
* 10879 231
+ 21214 10932
= 21282 21283
* 19895 8
* 19895 5
+ 21286 20101
= 21285 21287
all 21288
spec 74 8104 3194
spec 21289 51 21290
spec 21284 8114 21291
subst 21205 21213 21206 21281 21292
subst 21205 21206 21162 21211 21293
refl 21202
law 21295
subst 21204 21196 21162 21294 21296
+ 1 21199
= 21200 21298
= 21198 1
* 51 51
* 51 8114
+ 21301 21302
* 51 13371
+ 21301 21304
= 21305 1
+ 51 21302
+ 51 21304
= 21308 231
spec 56 8114 3194
refl 21307
law 21311
subst 21309 21302 8114 21310 21312
+ 1 21304
= 21305 21314
spec 56 51 3194
refl 21303
law 21317
subst 21315 21301 51 21316 21318
subst 21306 21307 21156 21313 21319
* 51 231
+ 21301 55
= 21321 21322
spec 14026 51 14027
spec 21323 8114 21324
subst 21300 21303 21156 21320 21325
refl 21197
law 21327
subst 21299 21195 21156 21326 21328
subst 21201 21202 21163 21297 21329
* 21158 1
+ 55 10932
= 21331 21332
spec 12878 8104 12879
spec 21333 21156 21334
subst 21161 21197 21163 21330 21335
subst 21161 21163 21150 21194 21336
* 21155 798
* 21158 21139
= 21339 21331
= 21139 1
+ 8114 51
+ 1 13371
= 21175 21343
spec 15 8114 3194
spec 21344 51 21345
s 8114
+ 13371 51
= 1 21348
= 21348 1
+ 8114 0
s 21351
+ 13371 0
s 21353
= 21354 193
add0 8114
law 21356
refl 21352
law 21358
subst 21355 21351 8114 21357 21359
addS 8114 0
law 21361
subst 21350 21352 21347 21360 21362
refl 21342
law 21364
subst 21349 21342 21347 21363 21365
= 21139 193
refl 798
law 21368
subst 21367 70 8114 21256 21369
subst 21341 21347 21342 21366 21370
subst 21341 21342 21156 21346 21371
refl 21338
law 21373
subst 21340 798 21156 21372 21374
* 1 21139
= 21152 21376
= 21151 1
+ 8104 51
spec 21209 51 21210
s 8104
+ 10879 51
= 1 21382
= 21382 1
+ 8104 0
s 21385
+ 10879 0
s 21387
= 21388 193
add0 8104
law 21390
refl 21386
law 21392
subst 21389 21385 8104 21391 21393
addS 8104 0
law 21395
subst 21384 21386 21381 21394 21396
refl 21379
law 21398
subst 21383 21379 21381 21397 21399
= 21151 193
refl 803
law 21402
subst 21401 69 8104 10925 21403
subst 21378 21381 21379 21400 21404
subst 21378 21379 21155 21380 21405
refl 804
law 21407
subst 21377 803 21155 21406 21408
subst 21154 21338 21157 21375 21409
subst 21154 21157 21150 21337 21410
subst 21153 804 21150 21411 21408
+ 21149 51
+ 13371 10879
+ 21164 21414
+ 21415 51
= 21416 1
+ 51 21148
+ 21147 21418
+ 21164 231
+ 51 21173
= 21420 21421
* 17 19898
+ 21423 8
+ 21423 1
+ 5 21425
= 21424 21426
all 21427
spec 34 21147 3194
spec 21428 51 21429
spec 21422 21148 21430
+ 21148 51
+ 21147 21432
+ 21414 51
+ 21164 21434
= 21435 21173
= 21434 1
+ 8114 21155
+ 13371 231
= 21439 21190
spec 21182 51 21183
spec 21440 8104 21441
+ 8114 21379
+ 13371 21382
= 21444 21175
refl 21443
law 21446
subst 21445 21379 21155 21380 21447
+ 21414 1
+ 13371 21207
= 21449 21450
+ 13415 5
+ 21452 1
= 21453 21178
all 21454
spec 23 8114 3194
spec 21455 8104 21456
spec 21451 51 21457
subst 21437 21443 21438 21448 21458
subst 21437 21438 21418 21442 21459
refl 21433
law 21461
subst 21436 21432 21418 21460 21462
+ 21415 1
+ 21164 21449
= 21464 21465
+ 21423 5
+ 21467 1
= 21468 21424
all 21469
spec 23 21147 3194
spec 21470 21148 21471
spec 21466 51 21472
subst 21417 21433 21419 21463 21473
subst 21417 21419 21150 21431 21474
s 21149
= 1 21416
+ 21149 0
s 21478
+ 21415 0
s 21480
= 21481 193
add0 21149
law 21483
refl 21479
law 21485
subst 21482 21478 21149 21484 21486
addS 21149 0
law 21488
subst 21417 21479 21476 21487 21489
refl 21413
law 21491
subst 21477 21413 21476 21490 21492
= 21143 193
= 21142 1
* 1 8104
+ 21496 5
+ 1 21497
* 17 21498
* 5 10879
+ 21500 17
+ 5 21501
* 112 21502
= 21503 1
* 17 21497
+ 70 21505
* 112 21501
+ 148 21507
= 21508 1
+ 8114 21505
+ 13371 21507
= 21511 21175
= 21507 1
* 17 21496
+ 21514 69
* 112 21500
+ 21516 314
= 21517 1
+ 21147 69
+ 21164 314
= 21520 21173
refl 21519
law 21522
subst 21521 69 8104 10925 21523
+ 1 314
= 21517 21525
= 21516 1
* 17 8104
* 1 21528
* 5 20541
= 21530 59
= 20541 1
* 8104 17
spec 10934 17 10935
* 69 17
= 20547 10900
refl 21535
law 21537
subst 21536 69 8104 10925 21538
= 1 20547
* 314 1
* 112 70
= 21541 21542
spec 20106 5 20107
spec 21543 17 21544
subst 21540 21535 21528 21545 21538
subst 21532 21535 21533 21539 21546
subst 21532 21533 21146 21534 21547
refl 21529
law 21549
subst 21531 21528 21146 21548 21550
* 8114 8104
spec 21250 8104 21251
* 70 8104
* 148 10879
= 21555 19874
refl 21554
law 21557
subst 21556 70 8114 21256 21558
= 1 21555
spec 8124 8104 21261
subst 21560 21554 21514 21561 21558
subst 21527 21554 21552 21559 21562
subst 21527 21552 21529 21553 21563
subst 21527 21529 21147 21551 21564
refl 21515
law 21566
subst 21526 21514 21147 21565 21567
subst 21518 21519 21162 21524 21568
+ 21500 1
* 112 21570
+ 21516 696
= 21571 21572
spec 20074 21496 20075
spec 21573 5 21574
subst 21513 21515 21162 21569 21575
refl 21510
law 21577
subst 21512 21505 21162 21576 21578
+ 1 21507
= 21508 21580
refl 21506
law 21582
subst 21581 70 8114 21256 21583
subst 21509 21510 21168 21579 21584
spec 20074 1 20075
spec 14541 21497 21586
subst 21504 21506 21168 21585 21587
subst 21504 21168 21149 21185 21588
= 21142 696
= 21141 1
+ 21497 1
+ 21501 5
= 21593 1
+ 21496 13
+ 21500 8
+ 5 21570
= 21596 21597
* 17 19895
+ 21599 8
+ 21599 1
+ 5 21601
= 21600 21602
all 21603
spec 34 21496 3194
spec 21604 1 21605
spec 21598 5 21606
+ 21496 8
+ 21500 18
= 21609 21570
refl 21608
law 21611
subst 21610 8 13 19486 21612
+ 21501 1
+ 21500 25
= 21614 21615
+ 21599 5
+ 21617 1
= 21618 21600
all 21619
spec 23 21496 3194
spec 21620 5 21621
spec 21616 1 21622
subst 21594 21608 21595 21613 21623
subst 21594 21595 21498 21607 21624
= 21141 13
= 21140 1
* 5 21156
* 17 21159
= 21629 1
+ 5 21496
spec 18656 21496 18657
* 5 8114
+ 10767 21633
* 17 13371
+ 19307 21635
= 21636 1
+ 5 21633
+ 17 21635
= 21639 25
= 21635 1
* 64 17
spec 8107 17 8109
* 69 112
= 21644 10900
refl 7510
law 21646
subst 21645 59 64 8117 21647
= 1 21644
spec 84 17 8127
subst 21649 7510 21633 21650 21647
subst 21641 7510 21642 21648 21651
subst 21641 21642 21496 21643 21652
refl 21638
law 21654
subst 21640 21633 21496 21653 21655
+ 1 21635
= 21636 21657
refl 21634
law 21659
subst 21658 10767 5 19325 21660
subst 21637 21638 21631 21656 21661
spec 19332 8114 19333
subst 21630 21634 21631 21662 21663
subst 21630 21631 21497 21632 21664
= 21140 70
refl 799
law 21667
subst 21666 798 21156 21372 21668
subst 21627 21628 21497 21665 21669
refl 800
law 21671
subst 21626 799 21497 21670 21672
subst 21591 21592 21498 21625 21673
refl 801
law 21675
subst 21590 800 21498 21674 21676
subst 21495 21499 21149 21589 21677
refl 802
law 21679
subst 21494 801 21149 21678 21680
subst 21144 21476 21413 21493 21681
subst 21144 21413 21150 21475 21682
subst 21144 21150 804 21412 21683
gen 21684
gen 21685
gen 21686
mp 808 21138 21687
intro 21688
* 16734 5
* 17372 1
s 21691
= 21690 21692
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
= 58 247
imp 21700 89
all 21701
spec 18115 193 3194
spec 528 1 3194
mp 528 21703 21704
imp 932 186
imp 6890 21706
spec 20807 17 20808
spec 21707 112 21708
+ 193 5
= 21710 17
spec 347 5 3194
+ 6 17
= 21713 1
+ 51 13
+ 168 5
= 1 21716
= 21716 1
+ 3342 5
= 21719 1
+ 51 18
= 21721 231
refl 4768
law 21723
subst 21722 8 13 19486 21724
+ 3342 1
+ 51 25
= 21726 21727
spec 4770 5 4771
spec 21728 1 21729
subst 21720 4768 21715 21725 21730
= 21716 13
= 168 1
+ 5 51
spec 18656 51 18657
+ 17 51
= 1 21736
= 21736 1
s 7266
s 10553
= 21740 193
refl 21739
law 21742
subst 21741 7266 5 10762 21743
addS 5 0
law 21745
subst 21738 21739 6 21744 21746
refl 21734
law 21748
subst 21737 21734 6 21747 21749
subst 21733 21734 3064 21735 21750
refl 7
law 21752
subst 21732 6 3064 21751 21753
subst 21718 4767 21715 21731 21754
subst 21717 7 21715 21755 21753
+ 231 5
spec 4770 1 4771
spec 4769 5 21758
= 21713 42
= 6 1
+ 1 51
spec 15 1 3194
spec 14 51 21763
= 1 21734
= 21734 1
s 7258
= 21739 193
refl 21767
law 21769
subst 21768 7258 1 7273 21770
addS 1 0
law 21772
subst 21766 21767 193 21771 21773
refl 21762
law 21775
subst 21765 21762 193 21774 21776
subst 21761 21762 231 21764 21777
refl 21710
law 21779
subst 21760 193 231 21778 21780
subst 21714 21757 21715 21759 21781
subst 21714 21715 7 21756 21782
subst 21714 7 17 3194 21783
mp 21711 21712 21784
intro 21785
mp 349 21709 21786
mp 1850 21787 3194
mp 313 21705 21788
* 18261 5
s 21061
= 21790 21791
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
* 16734 1
* 16733 16733
* 16733 21800
s 21801
= 21799 21802
imp 21803 89
all 21804
= 231 16733
imp 21806 89
all 21807
imp 21808 89
spec 748 776 3194
= 231 253
imp 21811 89
all 21812
imp 21813 89
imp 235 21814
imp 18841 21815
spec 646 168 3194
spec 21816 247 21817
mp 18837 21818 18872
mp 18162 21819 3194
mp 21809 21810 21820
* 248 968
s 21822
* 21823 5
s 21046
= 21824 21825
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
* 245 17
* 245 18260
* 21833 21834
+ 21835 5
* 18261 21836
= 21837 21791
imp 21838 89
all 21839
imp 21840 89
* 268 16733
* 4669 21842
+ 21843 1
spec 21830 21844 3194
* 16734 21844
* 17372 21843
s 21847
= 21846 21848
spec 21839 21843 3194
= 21837 1
* 16734 21843
+ 21852 21799
* 18261 21835
+ 21854 21790
= 21855 1
+ 21852 21802
* 18260 18260
* 18260 21858
s 21859
+ 21854 21860
= 21861 1
* 885 21843
s 21863
+ 21852 21864
* 17285 21835
s 21866
+ 21854 21867
= 21868 1
+ 16734 885
* 21870 21843
s 21871
+ 18261 17285
* 21873 21835
s 21874
* 1 21835
s 21876
= 21875 21877
= 1 17401
= 17401 1
+ 268 168
* 21881 553
s 21882
+ 245 268
* 21884 590
s 21885
= 21886 1
+ 16733 885
s 21888
= 1 21873
+ 18261 1
+ 18260 1
s 21892
= 21891 21893
spec 11 16733 3194
spec 21894 885 21895
refl 21870
law 21897
subst 21890 21870 21889 21896 21898
= 21886 193
* 21884 1
+ 256 364
= 21901 21902
+ 248 5
* 21904 1
+ 11672 59
= 21905 21906
all 21907
spec 80 268 3194
spec 21908 168 21909
spec 21903 553 21910
refl 21883
law 21912
subst 21900 21882 21888 21911 21913
subst 21887 21889 21870 21899 21914
s 11458
= 17401 21916
s 1539
= 1 21884
addS 268 17
law 21920
refl 21881
law 21922
subst 21919 21881 21918 21921 21923
= 248 193
+ 245 112
= 1 21926
refl 1539
law 21928
subst 21927 1539 127 3194 21929
refl 245
law 21931
subst 21925 127 1539 21930 21932
subst 19460 21918 21881 21924 21933
refl 17372
law 21935
subst 21917 245 21881 21934 21936
subst 21880 21883 21870 21915 21937
subst 21879 17372 21870 21938 21936
refl 21872
law 21940
subst 21878 21870 17372 21939 21941
+ 21852 21863
s 21943
+ 21854 21866
s 21945
= 21946 193
= 1 21874
* 21873 1
* 18261 1
* 17285 1
+ 21950 21951
= 21949 21952
+ 21823 5
* 21954 1
* 21823 1
+ 21956 59
= 21955 21957
all 21958
spec 80 16734 3194
spec 21959 885 21960
spec 21953 21843 21961
refl 21871
law 21963
subst 21948 21871 21943 21962 21964
refl 21944
law 21966
subst 21947 21943 21871 21965 21967
addS 21852 21863
law 21969
subst 21869 21944 21872 21968 21970
subst 21869 21872 21848 21942 21971
+ 21854 193
= 21861 21973
= 1 21866
= 21866 1
* 168 4669
* 553 21842
* 21977 21978
* 590 21834
* 1 21980
= 21981 21859
* 268 21833
= 1 21983
= 21983 1
* 268 475
* 245 16475
= 21987 256
refl 21986
law 21989
subst 21988 475 553 3194 21990
+ 21500 13371
+ 8104 21992
+ 5 21993
= 1 21987
= 21987 1
+ 5 8104
* 3358 21997
* 2923 19878
= 21999 1
+ 21997 21992
+ 19878 1
+ 17 21207
= 22002 22003
spec 19213 8104 19214
spec 22004 21992 22005
* 51 21997
* 112 21997
+ 22007 22008
* 51 19878
* 127 19878
+ 22010 22011
= 22012 1
+ 21997 22008
+ 19878 22011
= 22015 22002
= 22011 1
+ 13371 21500
+ 1 13415
= 21179 22019
spec 15 13371 3194
spec 22020 21500 22021
* 112 8104
+ 148 22023
* 127 10879
+ 146 22025
= 22026 1
+ 13371 22023
+ 13415 22025
= 22029 21179
= 22025 1
* 5 314
* 17 274
= 22033 70
refl 22032
law 22035
subst 22034 314 10879 20248 22036
* 13371 17
* 13415 1
* 17 6467
= 22039 22040
spec 8125 112 8126
spec 22041 17 22042
* 148 17
* 146 112
= 22045 10900
refl 22044
law 22047
subst 22046 148 13371 20578 22048
= 1 22045
* 146 1
* 127 70
= 22051 22052
spec 13864 5 13865
spec 22053 17 22054
subst 22050 22044 22023 22055 22048
subst 22031 22044 22038 22049 22056
subst 22031 22038 22032 22043 22057
subst 22031 22032 21500 22037 22058
refl 22028
law 22060
subst 22030 22023 21500 22059 22061
+ 1 22025
= 22026 22063
refl 22024
law 22065
subst 22064 148 13371 20578 22066
subst 22027 22028 22018 22062 22067
* 127 25
+ 146 6467
= 22069 22070
* 247 8
+ 4450 7836
= 22072 22073
all 22074
spec 74 112 3194
spec 22075 5 22076
spec 22071 8104 22077
subst 22017 22024 22018 22068 22078
subst 22017 22018 21992 22022 22079
refl 22014
law 22081
subst 22016 22008 21992 22080 22082
+ 1 22011
= 22012 22084
= 22010 1
* 51 8104
+ 456 22087
+ 12814 20621
= 22089 1
+ 5 22087
+ 17 20621
= 22092 25
spec 56 8104 3194
refl 22091
law 22095
subst 22093 22087 8104 22094 22096
+ 1 20621
= 22089 22098
refl 22088
law 22100
subst 22099 456 5 14184 22101
subst 22090 22091 21997 22097 22102
spec 20641 8104 20642
subst 22086 22088 21997 22103 22104
refl 22009
law 22106
subst 22085 22007 21997 22105 22107
subst 22013 22014 22001 22083 22108
spec 20736 21997 20737
subst 22000 22009 22001 22109 22110
subst 22000 22001 21994 22006 22111
* 3358 475
* 2923 16475
= 22114 20734
= 16475 1
* 3342 5
* 3358 17
= 22118 1
+ 456 69
+ 12814 314
= 22121 1
+ 5 69
+ 17 314
= 22124 25
refl 22123
law 22126
subst 22125 69 8104 10925 22127
= 22121 21525
refl 22120
law 22130
subst 22129 456 5 14184 22131
subst 22122 22123 21997 22128 22132
= 20715 20718
spec 12878 17 12879
spec 22134 5 22135
subst 22119 22120 21997 22133 22136
= 16475 8114
= 268 1
spec 17810 51 17811
= 1 20203
= 20203 1
= 20207 193
add0 17
law 22144
refl 21740
law 22146
subst 22143 10553 17 22145 22147
addS 17 0
law 22149
subst 22142 21740 168 22148 22150
refl 21736
law 22152
subst 22141 21736 168 22151 22153
subst 22139 21736 3342 22140 22154
refl 475
law 22156
subst 22138 168 3342 22155 22157
subst 22116 22117 21997 22137 22158
refl 22113
law 22160
subst 22115 475 21997 22159 22161
* 1 16475
= 21987 22163
subst 22164 268 3358 20220 21990
subst 21996 22113 21998 22162 22165
subst 21996 21998 21994 22112 22166
subst 21995 21986 21994 22167 21990
+ 5 13371
* 3342 22169
+ 17 13415
* 3358 22171
= 22172 1
+ 8104 21500
+ 22169 22174
+ 10879 21599
+ 22171 22176
= 22177 1
+ 13371 22174
+ 5 22179
+ 13415 22176
+ 17 22181
= 22182 25
= 22181 1
+ 8104 22018
+ 13415 21599
+ 10879 22186
= 22187 21207
refl 22185
law 22189
subst 22188 22018 21992 22022 22190
+ 13415 21207
+ 10879 21179
= 22192 22193
+ 13373 8
+ 13373 1
+ 5 22196
= 22195 22197
all 22198
spec 34 13371 3194
spec 22199 8104 22200
spec 22194 21500 22201
subst 22184 22185 21993 22191 22202
refl 22180
law 22204
subst 22183 22179 21993 22203 22205
+ 22171 1
+ 17 21179
= 22207 22208
spec 19213 13371 19214
spec 22209 22174 22210
subst 22178 22180 21994 22206 22211
* 51 22169
* 17 22169
+ 22213 22214
* 51 22171
* 112 22171
+ 22216 22217
= 22218 1
+ 22169 22214
+ 22171 22217
= 22221 22207
= 22217 1
+ 69 21635
* 112 13415
+ 314 22225
= 22226 1
+ 8104 21635
+ 10879 22225
= 22229 21207
= 22225 1
* 8104 112
spec 10934 112 10935
* 314 127
= 22234 8099
refl 21644
law 22236
subst 22235 69 8104 10925 22237
= 1 22234
spec 21543 112 21544
subst 22239 21644 21635 22240 22237
subst 22231 21644 22232 22238 22241
subst 22231 22232 21500 22233 22242
refl 22228
law 22244
subst 22230 21635 21500 22243 22245
+ 1 22225
= 22226 22247
refl 22224
law 22249
subst 22248 69 8104 10925 22250
subst 22227 22228 22174 22246 22251
* 112 25
+ 314 696
= 22253 22254
spec 20074 5 20075
spec 22255 13371 22256
subst 22223 22224 22174 22252 22257
refl 22220
law 22259
subst 22222 22214 22174 22258 22260
+ 1 22217
= 22218 22262
= 22216 1
+ 456 21304
* 51 13415
+ 12814 22266
= 22267 1
+ 5 21304
+ 17 22266
= 22270 25
spec 56 13371 3194
refl 22269
law 22273
subst 22271 21304 13371 22272 22274
+ 1 22266
= 22267 22276
refl 22265
law 22278
subst 22277 456 5 14184 22279
subst 22268 22269 22169 22275 22280
spec 20641 13371 20642
subst 22264 22265 22169 22281 22282
refl 22215
law 22284
subst 22263 22213 22169 22283 22285
subst 22219 22220 22175 22261 22286
spec 22134 22169 22135
subst 22173 22215 22175 22287 22288
subst 22173 22175 21994 22212 22289
* 3342 4669
* 3358 21833
= 22292 20715
= 21833 1
* 3358 5
* 2923 17
= 22296 1
+ 456 148
+ 12814 146
= 22299 1
+ 5 148
+ 17 146
= 22302 25
refl 22301
law 22304
subst 22303 148 13371 20578 22305
+ 1 146
= 22299 22307
refl 22298
law 22309
subst 22308 456 5 14184 22310
subst 22300 22301 22169 22306 22311
spec 20736 5 20737
subst 22297 22298 22169 22312 22313
= 21833 8114
refl 4669
law 22316
subst 22315 268 3358 20220 22317
subst 22294 22295 22169 22314 22318
refl 22291
law 22320
subst 22293 4669 22169 22319 22321
* 1 21833
= 21983 22323
refl 21977
law 22325
subst 22324 168 3342 22155 22326
subst 21985 22291 22170 22322 22327
subst 21985 22170 21994 22290 22328
subst 21985 21994 21986 22168 22329
subst 21985 21986 16733 21991 22330
subst 21984 21977 16733 22331 22326
* 18260 1
= 22333 21859
= 1 21980
= 21980 1
* 553 268
* 22337 16733
* 590 245
* 22339 18260
* 1 18260
= 22340 22341
spec 11472 268 11473
refl 22338
law 22344
subst 22342 22337 16733 22343 22345
= 1 22340
* 22339 1
* 590 256
= 22348 22349
spec 11502 268 11503
spec 22350 16733 22351
subst 22347 22338 21978 22352 22345
subst 22336 22338 21800 22346 22353
refl 21978
law 22355
subst 22335 21978 21800 22354 22356
refl 21801
law 22358
subst 22334 21800 21978 22357 22359
subst 21982 16733 21977 22332 22360
* 21833 1
* 17285 22362
* 21983 10864
= 22363 22364
* 17331 59
* 253 14397
= 22366 22367
all 22368
* 12789 59
* 598 70
= 22370 22371
all 22372
all 22373
spec 755 168 3194
spec 22374 553 22375
spec 22369 4669 22376
spec 22365 21842 22377
subst 21976 21979 21801 22361 22378
refl 21863
law 22380
subst 21975 21863 21801 22379 22381
refl 21857
law 22383
subst 21974 21801 21863 22382 22384
subst 21862 21865 21848 21972 22385
+ 21854 1
= 21855 22387
refl 21853
law 22389
subst 22388 21799 21802 3194 22390
subst 21856 21857 21848 22386 22391
+ 21835 1
* 18261 22393
+ 21854 21950
= 22394 22395
* 21823 8
+ 21824 21956
= 22397 22398
all 22399
spec 74 16734 3194
spec 22400 21843 22401
spec 22396 1 22402
subst 21851 21853 21848 22392 22403
mp 21849 21850 22404
intro 22405
mp 21841 21845 22406
intro 22407
mp 21832 3194 22408
intro 22409
gen 22410
mp 21805 21821 22411
intro 22412
dne 22413
mp 21798 3194 22414
intro 22415
gen 22416
mp 21702 21789 22417
intro 22418
dne 22419
mp 21699 3194 22420
intro 22421
gen 22422
mp 240 3194 22423
intro 22424
dne 22425
intro 22426
intro 22427
intro 22428
intro 22429
gen 22430
gen 22431
gen 22432
gen 22433
mp 797 21689 22434
intro 22435
* 274 69
= 22437 1
* 112 83
* 112 69
* 127 22440
= 22441 1
* 112 8106
* 146 148
= 1 22444
spec 22053 70 22054
refl 751
law 22447
subst 22445 751 22443 22446 22448
= 22441 6467
= 22440 1
* 17 148
= 1 22452
= 22452 1
= 22452 70
refl 8106
law 22456
subst 22455 70 8114 21256 22457
subst 22454 21633 21496 21653 22458
subst 22453 8106 21496 22459 22457
* 17 64
= 22023 1
* 1 69
= 22032 59
refl 22463
law 22465
subst 22464 69 8104 10925 22466
* 8114 5
spec 21250 5 21251
= 22044 8114
refl 7422
law 22471
subst 22470 70 8114 21256 22472
= 1 22044
spec 8124 5 21261
subst 22474 7422 22461 22475 22472
subst 22462 7422 22468 22473 22476
subst 22462 22468 22463 22469 22477
subst 22462 22463 21496 22467 22478
= 22440 696
refl 83
law 22481
subst 22480 59 64 8117 22482
subst 22451 22461 21496 22479 22483
subst 22451 21496 8106 22460 22484
refl 22439
law 22486
subst 22450 83 8106 22485 22487
subst 22442 22443 751 22449 22488
spec 20556 59 20557
subst 22438 22439 751 22489 22490
gen 22491
gen 22492
gen 22493
gen 22494
mp 756 22436 22495
intro 22496
spec 236 1 3194
mp 235 22498 3194
* 17 21145
s 22500
= 625 22501
imp 22502 89
all 22503
imp 22504 89
s 59
* 6 22506
= 22507 743
spec 22503 22506 3194
s 64
* 193 22510
* 1 1
* 1 22512
s 22513
= 22511 22514
subst 6405 5 193 3194 6465
* 6 5
s 22517
* 16970 22518
= 22519 1
+ 22512 22513
+ 22512 22521
+ 22512 22522
+ 1 22523
+ 1 22524
+ 1 22525
+ 51 22526
+ 51 22527
* 193 193
* 193 22529
s 22530
* 6 6
* 6 22532
s 22533
= 1 22534
= 22534 1
+ 22527 51
+ 741 742
+ 741 22538
+ 741 22539
+ 5 22540
+ 5 22541
+ 5 22542
+ 51 22543
+ 22544 51
= 22545 1
+ 22526 51
+ 51 22547
+ 22543 51
+ 51 22549
= 22550 231
= 22549 1
+ 51 22525
+ 1 22553
spec 20671 22525 20673
+ 22525 51
+ 1 22556
+ 22542 51
+ 5 22558
= 22559 8
= 22558 1
+ 51 22524
+ 1 22562
spec 20671 22524 20673
+ 22524 51
+ 1 22565
+ 22541 51
+ 5 22567
= 22568 8
= 22567 1
+ 51 22523
+ 1 22571
spec 20671 22523 20673
+ 22523 51
+ 1 22574
+ 22540 51
+ 5 22576
= 22577 8
= 22576 1
+ 51 22522
+ 22512 22580
+ 741 231
+ 741 1
+ 51 22583
= 22582 22584
+ 21145 8
+ 21145 1
+ 5 22587
= 22586 22588
all 22589
spec 34 22512 3194
spec 22590 51 22591
spec 22585 22522 22592
+ 22522 51
+ 22512 22594
+ 22539 51
+ 741 22596
= 22597 22583
= 22596 1
+ 51 22521
+ 22512 22600
spec 22585 22521 22592
+ 22521 51
+ 22512 22603
+ 22538 51
+ 741 22605
= 22606 22583
= 22605 1
+ 51 22513
+ 22512 22609
spec 22585 22513 22592
+ 22513 51
+ 22512 22612
+ 742 51
+ 741 22614
= 22615 22583
+ 742 1
+ 1 742
= 22617 22618
spec 15 22513 3194
spec 22619 51 22620
refl 22613
law 22622
subst 22616 22612 22609 22621 22623
+ 22538 1
+ 741 22617
= 22625 22626
+ 21145 5
+ 22628 1
= 22629 22586
all 22630
spec 23 22512 3194
spec 22631 22513 22632
spec 22627 51 22633
subst 22608 22613 22610 22624 22634
subst 22608 22610 22600 22611 22635
refl 22604
law 22637
subst 22607 22603 22600 22636 22638
+ 22539 1
+ 741 22625
= 22640 22641
spec 22631 22521 22632
spec 22642 51 22643
subst 22599 22604 22601 22639 22644
subst 22599 22601 22580 22602 22645
refl 22595
law 22647
subst 22598 22594 22580 22646 22648
+ 22540 1
+ 741 22640
= 22650 22651
spec 22631 22522 22632
spec 22652 51 22653
subst 22579 22595 22581 22649 22654
subst 22579 22581 22571 22593 22655
refl 22575
law 22657
subst 22578 22574 22571 22656 22658
+ 22541 1
+ 5 22650
= 22660 22661
spec 22 22523 19254
spec 22662 51 22663
subst 22570 22575 22572 22659 22664
subst 22570 22572 22562 22573 22665
refl 22566
law 22667
subst 22569 22565 22562 22666 22668
+ 22542 1
+ 5 22660
= 22670 22671
spec 22 22524 19254
spec 22672 51 22673
subst 22561 22566 22563 22669 22674
subst 22561 22563 22553 22564 22675
refl 22557
law 22677
subst 22560 22556 22553 22676 22678
+ 22543 1
+ 5 22670
= 22680 22681
spec 22 22525 19254
spec 22682 51 22683
subst 22552 22557 22554 22679 22684
subst 22552 22554 22527 22555 22685
refl 22548
law 22687
subst 22551 22547 22527 22686 22688
+ 22544 1
+ 51 22680
= 22690 22691
spec 4770 22526 4771
spec 22692 51 22693
subst 22546 22548 22528 22689 22694
s 22527
= 1 22545
+ 22527 0
s 22698
+ 22544 0
s 22700
= 22701 193
add0 22527
law 22703
refl 22699
law 22705
subst 22702 22698 22527 22704 22706
addS 22527 0
law 22708
subst 22546 22699 22696 22707 22709
refl 22537
law 22711
subst 22697 22537 22696 22710 22712
= 22534 193
= 22533 1
+ 1 22512
+ 1 22716
+ 51 22717
* 231 22718
+ 5 741
+ 5 22720
+ 51 22721
* 3064 22722
= 22723 1
+ 1 22522
+ 22718 22725
+ 5 22539
+ 22722 22727
= 22728 1
+ 22717 22725
+ 51 22730
+ 22721 22727
+ 51 22732
= 22733 231
= 22732 1
+ 22716 22725
+ 1 22736
+ 22720 22727
+ 5 22738
= 22739 8
= 22738 1
+ 22512 22725
+ 1 22742
+ 741 22727
+ 5 22744
= 22745 8
+ 741 8
+ 5 22583
= 22747 22748
spec 22590 1 22591
spec 22749 22522 22750
refl 22743
law 22752
subst 22746 22742 22524 22751 22753
+ 22720 1
= 22755 22748
spec 22 22512 19254
spec 22756 22725 22757
subst 22741 22743 22525 22754 22758
refl 22737
law 22760
subst 22740 22736 22525 22759 22761
+ 22721 1
+ 5 22755
= 22763 22764
spec 22 22716 19254
spec 22765 22725 22766
subst 22735 22737 22526 22762 22767
refl 22731
law 22769
subst 22734 22730 22526 22768 22770
+ 22722 1
+ 51 22763
= 22772 22773
spec 4770 22717 4771
spec 22774 22725 22775
subst 22729 22731 22527 22771 22776
* 51 22718
* 1 22718
+ 22778 22779
* 51 22722
* 5 22722
+ 22781 22782
= 22783 1
+ 22718 22779
+ 22722 22782
= 22786 22772
= 22782 1
* 1 22717
+ 52 22789
* 5 22721
+ 10767 22791
= 22792 1
+ 1 22789
+ 5 22791
= 22795 8
= 22791 1
* 1 22716
+ 22512 22798
* 5 22720
+ 741 22800
= 22801 22583
* 5 8
+ 741 59
= 22803 22804
spec 73 1 19353
spec 22805 22512 22806
refl 22799
law 22808
subst 22802 22798 22521 22807 22809
spec 22805 22716 22806
subst 22797 22799 22522 22810 22811
refl 22794
law 22813
subst 22796 22789 22522 22812 22814
+ 1 22791
= 22792 22816
refl 22790
law 22818
subst 22817 52 1 10770 22819
subst 22793 22794 22725 22815 22820
spec 19367 22717 19368
subst 22788 22790 22725 22821 22822
refl 22785
law 22824
subst 22787 22779 22725 22823 22825
+ 1 22782
= 22783 22827
= 22781 1
* 51 22717
+ 21301 22830
* 51 22721
+ 21301 22832
= 22833 1
+ 51 22830
+ 51 22832
= 22836 231
= 22832 1
* 51 22716
+ 55 22839
* 51 22720
+ 456 22841
= 22842 1
+ 1 22839
+ 5 22841
= 22845 8
= 22841 1
* 51 22512
+ 55 22848
* 51 741
+ 456 22850
= 22851 1
+ 1 22848
+ 5 22850
= 22854 8
spec 56 22512 3194
refl 22853
law 22857
subst 22855 22848 22512 22856 22858
+ 1 22850
= 22851 22860
refl 22849
law 22862
subst 22861 55 1 14560 22863
subst 22852 22853 22716 22859 22864
spec 14026 1 14027
spec 14025 22512 22866
subst 22847 22849 22716 22865 22867
refl 22844
law 22869
subst 22846 22839 22716 22868 22870
+ 1 22841
= 22842 22872
refl 22840
law 22874
subst 22873 55 1 14560 22875
subst 22843 22844 22717 22871 22876
spec 14025 22716 22866
subst 22838 22840 22717 22877 22878
refl 22835
law 22880
subst 22837 22830 22717 22879 22881
+ 1 22832
= 22833 22883
refl 22831
law 22885
subst 22884 21301 51 21316 22886
subst 22834 22835 22718 22882 22887
spec 21323 22717 21324
subst 22829 22831 22718 22888 22889
refl 22780
law 22891
subst 22828 22778 22718 22890 22892
subst 22784 22785 22726 22826 22893
spec 12878 1 12879
spec 12877 22718 22895
subst 22724 22780 22726 22894 22896
subst 22724 22726 22527 22777 22897
* 231 22529
* 3064 22532
= 22900 12875
= 22532 1
* 231 231
* 3064 3064
= 22904 1
+ 231 22716
spec 4769 22716 21758
* 1 231
+ 21321 22908
* 51 3064
* 5 3064
+ 22910 22911
= 22912 1
+ 231 22908
+ 3064 22911
= 22915 4767
= 22911 1
+ 52 22512
+ 10767 741
+ 1 741
= 22919 22920
refl 22918
law 22922
subst 22921 52 1 10770 22923
spec 19367 1 19368
subst 22917 22918 22716 22924 22925
refl 22914
law 22927
subst 22916 22908 22716 22926 22928
+ 1 22911
= 22912 22930
= 22910 1
+ 21301 456
= 22933 1
+ 51 55
+ 51 456
= 22936 231
refl 22935
law 22938
subst 22937 55 1 14560 22939
+ 1 456
= 22933 22941
refl 21322
law 22943
subst 22942 21301 51 21316 22944
subst 22934 22935 231 22940 22945
spec 21323 1 21324
subst 22932 21322 231 22946 22947
refl 22909
law 22949
subst 22931 21321 231 22948 22950
subst 22913 22914 22906 22929 22951
spec 12877 231 22895
subst 22905 22909 22906 22952 22953
subst 22905 22906 22718 22907 22954
* 231 193
* 3064 6
= 22957 12875
refl 22956
law 22959
subst 22958 193 231 21778 22960
* 1 6
= 22532 22962
refl 22529
law 22964
subst 22963 193 231 21778 22965
subst 22902 22956 22903 22961 22966
subst 22902 22903 22718 22955 22967
refl 22899
law 22969
subst 22901 22529 22718 22968 22970
* 1 22532
= 22533 22972
refl 22530
law 22974
subst 22973 193 231 21778 22975
subst 22715 22899 22719 22971 22976
subst 22715 22719 22527 22898 22977
refl 22531
law 22979
subst 22714 22530 22527 22978 22980
subst 22536 22696 22537 22713 22981
subst 22536 22537 22528 22695 22982
subst 22535 22531 22528 22983 22980
+ 51 231
+ 51 22716
* 22985 22986
+ 51 3064
+ 51 22720
* 22988 22989
= 22990 1
+ 1 22725
+ 51 22992
+ 22986 22993
+ 5 22727
+ 51 22995
+ 22989 22996
= 22997 1
+ 22716 22993
+ 51 22999
+ 22720 22996
+ 51 23001
= 23002 231
= 23001 1
+ 22512 22993
+ 1 23005
+ 741 22996
+ 5 23007
= 23008 8
= 23007 1
+ 22512 22992
+ 51 23011
+ 741 22995
+ 51 23013
= 23014 231
= 23013 1
spec 22749 22725 22750
subst 23016 22743 22525 22754 23017
refl 23012
law 23019
subst 23015 23011 22525 23018 23020
spec 22585 22992 22592
subst 23010 23012 22553 23021 23022
refl 23006
law 23024
subst 23009 23005 22553 23023 23025
spec 22756 22993 22757
subst 23004 23006 22554 23026 23027
subst 23004 22554 22527 22555 23028
refl 23000
law 23030
subst 23003 22999 22527 23029 23031
+ 22989 1
+ 51 22755
= 23033 23034
spec 4770 22716 4771
spec 23035 22993 23036
subst 22998 23000 22528 23032 23037
* 51 22986
* 231 22986
+ 23039 23040
* 51 22989
* 3064 22989
+ 23042 23043
= 23044 1
+ 22986 23040
+ 22989 23043
= 23047 23033
= 23043 1
+ 1 22521
+ 22986 23050
+ 5 22538
+ 22989 23052
= 23053 1
+ 22716 23050
+ 51 23055
+ 22720 23052
+ 51 23057
= 23058 231
= 23057 1
+ 22512 23050
+ 1 23061
+ 741 23052
+ 5 23063
= 23064 8
spec 22749 22521 22750
refl 23062
law 23067
subst 23065 23061 22725 23066 23068
spec 22756 23050 22757
subst 23060 23062 22992 23069 23070
refl 23056
law 23072
subst 23059 23055 22992 23071 23073
spec 23035 23050 23036
subst 23054 23056 22993 23074 23075
* 1 22986
+ 23039 23077
* 5 22989
+ 23042 23079
= 23080 1
+ 22986 23077
+ 22989 23079
= 23083 23033
= 23079 1
+ 52 22798
+ 10767 22800
= 23087 1
+ 1 22798
+ 5 22800
= 23090 8
refl 23089
law 23092
subst 23091 22798 22521 22807 23093
+ 1 22800
= 23087 23095
refl 23086
law 23097
subst 23096 52 1 10770 23098
subst 23088 23089 23050 23094 23099
spec 19367 22716 19368
subst 23085 23086 23050 23100 23101
refl 23082
law 23103
subst 23084 23077 23050 23102 23104
+ 1 23079
= 23080 23106
= 23042 1
+ 21301 22839
+ 21301 22841
= 23110 1
+ 51 22839
+ 51 22841
= 23113 231
refl 23112
law 23115
subst 23114 22839 22716 22868 23116
= 23110 22872
refl 23109
law 23119
subst 23118 21301 51 21316 23120
subst 23111 23112 22986 23117 23121
spec 21323 22716 21324
subst 23108 23109 22986 23122 23123
refl 23078
law 23125
subst 23107 23039 22986 23124 23126
subst 23081 23082 23051 23105 23127
spec 12877 22986 22895
subst 23049 23078 23051 23128 23129
subst 23049 23051 22993 23076 23130
refl 23046
law 23132
subst 23048 23040 22993 23131 23133
+ 1 23043
= 23044 23135
refl 23041
law 23137
subst 23136 23039 22986 23124 23138
subst 23045 23046 22994 23134 23139
* 22988 1
+ 55 12875
= 23141 23142
spec 12878 231 12879
spec 23143 22986 23144
subst 22991 23041 22994 23140 23145
subst 22991 22994 22528 23038 23146
* 193 1
s 23148
* 22985 23149
* 22988 22518
= 23151 23141
= 22518 1
+ 22716 51
+ 22720 51
= 23155 1
+ 51 22512
+ 1 23157
spec 20671 22512 20673
+ 22512 51
+ 1 23160
+ 741 51
+ 5 23162
= 23163 8
= 22583 22920
spec 15 22512 3194
spec 23165 51 23166
refl 23161
law 23168
subst 23164 23160 23157 23167 23169
spec 22756 51 22757
subst 23156 23161 23158 23170 23171
subst 23156 23158 22986 23159 23172
s 22716
= 1 23155
+ 22716 0
s 23176
+ 22720 0
s 23178
= 23179 193
add0 22716
law 23181
refl 23177
law 23183
subst 23180 23176 22716 23182 23184
addS 22716 0
law 23186
subst 23156 23177 23174 23185 23187
refl 23154
law 23189
subst 23175 23154 23174 23188 23190
= 22518 193
= 22517 1
* 231 1
* 3064 5
= 23195 1
+ 55 22512
+ 456 741
= 23198 22920
refl 23197
law 23200
subst 23199 55 1 14560 23201
spec 12877 1 22895
subst 23196 23197 22716 23202 23203
= 22517 64
refl 23148
law 23206
subst 23205 193 231 21778 23207
subst 23193 23194 22716 23204 23208
refl 23149
law 23210
subst 23192 23148 22716 23209 23211
subst 23153 23174 23154 23191 23212
subst 23153 23154 22986 23173 23213
refl 23150
law 23215
subst 23152 23149 22986 23214 23216
* 1 22518
= 22519 23218
s 193
= 16970 1
+ 231 51
+ 3064 51
= 23223 1
+ 51 21762
+ 51 21734
= 23226 231
refl 23225
law 23228
subst 23227 21762 231 21764 23229
spec 4769 51 21758
subst 23224 23225 22985 23230 23231
s 231
= 1 23223
+ 231 0
s 23235
+ 3064 0
s 23237
= 23238 193
add0 231
law 23240
refl 23236
law 23242
subst 23239 23235 231 23241 23243
addS 231 0
law 23245
subst 23224 23236 23233 23244 23246
refl 23222
law 23248
subst 23234 23222 23233 23247 23249
= 16970 193
refl 23220
law 23252
subst 23251 193 231 21778 23253
subst 23221 23233 23222 23250 23254
subst 23221 23222 22985 23232 23255
* 23220 23149
refl 23257
law 23258
subst 23219 23220 22985 23256 23259
subst 22520 23150 22987 23217 23260
subst 22520 22987 22528 23147 23261
subst 22520 22528 22531 22984 23262
subst 22515 193 5 22516 23263
mp 22508 22509 23264
intro 23265
mp 22505 3194 23266
intro 23267
gen 23268
mp 196 22499 23269
intro 23270
dne 23271
intro 23272
gen 23273
mp 749 22497 23274
intro 23275
imp 9480 726
imp 235 23277
all 23278
imp 23279 730
imp 23280 89
imp 23281 89
imp 235 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 738 23287
all 23288
imp 8515 726
imp 235 23290
all 23291
imp 23292 200
imp 23293 89
imp 23294 89
imp 235 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
ind 738
= 59 168
imp 23302 89
all 23303
imp 23304 89
imp 8515 23305
imp 235 23306
all 23307
imp 102 89
imp 23308 23309
imp 23310 89
imp 23311 89
imp 528 23312
imp 23313 89
spec 23298 193 3194
mp 528 3194 21704
= 231 0
imp 23317 89
all 23318
imp 23319 89
spec 181 0 3194
spec 4735 1 4736
spec 4734 0 23322
mp 235 23323 3194
mp 8515 23324 3194
mp 23320 23321 23325
intro 23326
dne 23327
intro 23328
intro 23329
gen 23330
mp 23308 3194 23331
mp 102 23332 18625
intro 23333
mp 23311 23316 23334
intro 23335
mp 23314 23315 23336
intro 23337
mp 23300 23301 23338
= 8 245
imp 23340 89
all 23341
imp 23342 89
imp 23343 726
imp 235 23344
all 23345
imp 932 89
imp 23346 23347
imp 23348 89
imp 23349 89
imp 235 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
* 5 168
= 231 23356
imp 23357 89
all 23358
imp 23359 89
* 17 268
= 59 23361
imp 23362 89
all 23363
imp 23364 89
imp 9480 23365
imp 235 23366
all 23367
= 113 23356
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
imp 23368 23373
imp 23374 89
imp 23375 89
imp 23360 23376
imp 23377 89
spec 23353 22962 3194
= 231 168
imp 23380 89
all 23381
imp 23382 89
spec 646 1 3194
spec 645 6 23384
mp 235 23385 3194
spec 528 5 3194
mp 23383 23386 23387
mp 23360 3194 23388
= 1 168
imp 23390 89
= 70 112
imp 23392 89
all 23393
imp 23394 89
= 70 148
imp 23396 89
all 23397
imp 23398 89
imp 23395 23399
spec 707 1 3194
spec 706 5 23401
spec 23400 168 23402
imp 764 812
imp 235 23404
spec 23405 1 3194
mp 235 23406 3194
spec 709 17 21027
spec 209 168 21025
mp 9480 23409 3194
mp 23391 23410 3194
mp 376 23408 23411
mp 722 23407 23412
mp 726 23403 23413
mp 23365 3194 23414
intro 23415
= 64 23356
spec 23363 5 3194
= 8114 23361
subst 6469 1 168 3194 6580
* 1 268
= 364 23421
spec 66 168 3194
spec 23422 5 23423
subst 23419 168 1 23420 23424
mp 23417 23418 23425
intro 23426
mp 23365 3194 23427
intro 23428
mp 23391 23416 23429
intro 23430
dne 23431
intro 23432
intro 23433
gen 23434
mp 23368 3194 23435
= 8 23356
imp 23437 89
all 23438
imp 23439 89
spec 17803 1 17804
spec 18786 22962 23441
mp 121 23442 3194
spec 717 1 3194
spec 716 6 23444
mp 23383 23445 23387
mp 23440 23443 23446
mp 23372 23436 23447
intro 23448
mp 23375 23389 23449
intro 23450
mp 23378 23379 23451
intro 23452
intro 23453
mp 121 3194 3194
intro 23455
intro 23456
mp 731 3194 23457
intro 23458
dne 23459
mp 121 23454 23460
intro 23461
mp 729 3194 3194
intro 23463
intro 23464
mp 731 3194 23465
intro 23466
dne 23467
mp 729 23462 23468
intro 23469
mp 732 3194 3194
intro 23471
intro 23472
mp 734 3194 23473
intro 23474
dne 23475
mp 732 23470 23476
intro 23477
mp 734 3194 17961
intro 23479
dne 23480
mp 235 23478 23481
intro 23482
mp 735 23483 3194
mp 23355 3194 23484
intro 23485
gen 23486
mp 737 3194 23487
intro 23488
dne 23489
intro 23490
gen 23491
mp 23289 23339 23492
gen 23493
mp 740 23276 23494
intro 23495
+ 19307 1
= 23497 69
imp 23498 89
all 23499
imp 23500 89
= 25 19307
imp 23502 89
all 23503
imp 23504 89
= 113 20061
imp 23506 89
all 23507
imp 23508 89
+ 20061 1
= 23510 5
imp 23511 89
all 23512
imp 23513 89
imp 23514 121
imp 23509 23515
spec 18787 10767 18788
spec 23516 59 23517
= 5 10767
imp 291 121
spec 110 5 3194
spec 23520 10767 23521
= 1 19307
refl 10767
law 23524
subst 23523 10767 5 19325 23525
mp 23519 23522 23526
mp 23505 23518 23527
= 23510 148
imp 23529 89
all 23530
imp 23531 89
imp 235 23532
imp 10131 23533
= 147 284
imp 23535 89
all 23536
imp 23537 89
imp 108 23538
imp 10187 23539
all 23540
+ 8155 1
= 23542 148
imp 23543 89
all 23544
imp 23545 89
imp 108 23546
imp 2797 23547
all 23548
all 23549
spec 157 5 3194
spec 23550 5 23551
spec 23541 51 23552
spec 23534 1 23553
mp 10524 23554 17990
mp 235 23555 3194
mp 23501 23528 23556
intro 23557
gen 23558
gen 23559
mp 718 23496 23560
intro 23561
+ 21736 1
= 23563 21734
imp 23564 89
all 23565
imp 23566 89
= 12948 18
imp 23568 89
all 23569
imp 23570 89
imp 23571 6895
all 23572
spec 166 5 3194
spec 23573 1 23574
spec 164 51 23575
= 169 21734
imp 23577 89
all 23578
imp 23579 89
= 23563 168
imp 23581 89
all 23582
imp 23583 89
+ 20203 1
= 23585 268
imp 23586 89
all 23587
imp 23588 89
= 23585 5
imp 23590 89
all 23591
imp 23592 89
imp 16300 23593
imp 23589 23594
+ 4645 1
= 23596 17
imp 23597 89
all 23598
imp 23599 89
= 23596 5
imp 23601 89
all 23602
imp 23603 89
imp 108 23604
imp 23600 23605
all 23606
spec 125 21734 3194
spec 23607 6 23608
spec 23595 21762 23609
= 21734 6
imp 21738 23593
spec 110 21734 3194
spec 23612 6 23613
refl 6
law 23615
subst 23390 6 3064 21751 23616
subst 21738 3064 6 23617 21735
mp 23611 23614 23618
mp 23584 23610 23619
= 7 21734
imp 23621 89
all 23622
imp 23623 89
= 269 168
imp 23625 89
all 23626
imp 23627 89
imp 186 16300
imp 23628 23629
spec 16305 193 16306
spec 23630 21762 23631
mp 173 23632 3194
= 193 21762
imp 21761 186
spec 110 193 3194
spec 23635 21762 23636
subst 21765 21762 231 21764 21776
subst 21761 231 21762 23638 21778
mp 23634 23637 23639
mp 23624 23633 23640
mp 23580 23620 23641
mp 23567 23576 23642
intro 23643
gen 23644
gen 23645
mp 711 23562 23646
intro 23647
= 6467 314
imp 23649 89
all 23650
imp 23651 89
* 112 64
= 23653 69
spec 23650 64 3194
* 127 8104
= 23656 1
* 696 5
* 284 17
= 23659 8114
refl 23658
law 23661
subst 23660 696 17 3194 23662
= 1 23659
spec 13864 1 13865
spec 20105 5 23665
subst 23664 23658 23653 23666 23662
subst 23657 23658 69 23663 23667
mp 23654 23655 23668
intro 23669
mp 23652 3194 23670
intro 23671
gen 23672
mp 699 3194 23673
intro 23674
dne 23675
intro 23676
gen 23677
gen 23678
gen 23679
mp 708 23648 23680
intro 23681
= 51 463
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
imp 461 23687
imp 23688 89
= 51 398
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
imp 396 23694
imp 23695 89
= 51 486
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
imp 484 23701
imp 23702 89
imp 23696 23703
imp 474 23704
all 23705
all 23706
imp 23689 89
imp 23707 23708
imp 23709 89
imp 23710 89
imp 23689 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
spec 693 51 3194
s 21301
= 455 23718
imp 23719 89
all 23720
imp 23721 89
* 1 23718
+ 23723 51
= 51 23724
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
imp 23722 23729
imp 23730 89
* 168 51
s 23732
= 7 23733
imp 23734 89
all 23735
imp 23736 89
* 1 23733
+ 23738 5
= 51 23739
imp 23740 89
all 23741
imp 23742 89
imp 23743 89
imp 23737 23744
imp 23745 89
* 478 51
s 23747
= 477 23748
imp 23749 89
all 23750
imp 23751 89
* 1 23748
+ 23753 475
= 51 23754
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 23752 23759
imp 23760 89
imp 23746 23761
imp 474 23762
all 23763
all 23764
imp 23731 89
imp 23765 23766
imp 23767 89
imp 23768 89
imp 23731 23769
imp 23770 89
spec 23714 51 3194
+ 454 0
= 23773 23718
spec 23720 0 3194
= 23773 1
+ 51 51
= 1 23718
= 23718 1
= 1 23777
= 23777 1
+ 51 0
s 23782
= 23783 193
refl 23783
law 23785
subst 23784 23782 51 10376 23786
addS 51 0
law 23788
subst 23781 23783 454 23787 23789
refl 23777
law 23791
subst 23780 23777 454 23790 23792
= 23718 193
refl 23718
law 23795
subst 23794 21301 51 21316 23796
subst 23779 454 23777 23793 23797
subst 23778 23718 23777 23798 23796
+ 23777 0
add0 23777
law 23801
= 23773 7258
refl 23773
law 23804
subst 23803 454 23777 23793 23805
subst 23776 23800 23777 23802 23806
subst 23776 23777 23718 23799 23807
mp 23774 23775 23808
intro 23809
mp 23722 3194 23810
* 0 23718
+ 23812 51
= 51 23813
spec 23726 0 3194
= 1 23813
= 23813 1
+ 0 51
spec 3 51 3194
= 23813 21762
= 23812 1
* 0 23777
spec 49 23777 3194
= 23812 48
refl 23812
law 23825
subst 23824 23718 23777 23798 23826
subst 23821 23822 0 23823 23827
refl 23813
law 23829
subst 23820 23812 0 23828 23830
subst 23817 23818 51 23819 23831
subst 23816 23813 51 23832 23830
mp 23814 23815 23833
intro 23834
mp 23728 23811 23835
intro 23836
mp 23731 3194 23837
mp 23765 3194 18039
mp 23731 23839 23837
intro 23840
mp 23768 23838 23841
intro 23842
mp 23771 23772 23843
intro 23844
mp 23716 23717 23845
intro 23846
mp 695 23682 23847
intro 23848
imp 589 235
all 23850
imp 682 23851
all 23852
imp 521 235
all 23854
ind 682
spec 528 0 3194
subst 235 51 1 15657 23857
intro 23858
gen 23859
mp 23855 23856 23860
= 5 364
imp 23862 89
imp 1179 23863
imp 23864 89
imp 23865 89
all 23866
imp 23867 89
imp 15643 23868
spec 634 5 3194
spec 23869 1 23870
mp 589 23871 3194
subst 6405 5 625 3194 6465
spec 21816 1 21817
mp 18837 23874 18872
spec 3219 1 3194
mp 624 23876 3194
mp 235 23875 23877
subst 235 625 5 23873 23878
intro 23879
mp 626 3194 3194
intro 23881
intro 23882
mp 628 3194 23883
intro 23884
dne 23885
mp 626 23880 23886
intro 23887
mp 624 3194 3194
intro 23889
intro 23890
mp 628 3194 23891
intro 23892
dne 23893
mp 624 23888 23894
intro 23895
mp 629 23896 3194
mp 639 3194 23897
intro 23898
gen 23899
mp 631 23872 23900
intro 23901
dne 23902
intro 23903
gen 23904
intro 23905
gen 23906
mp 23853 23861 23907
mp 683 23849 23908
intro 23909
+ 21301 1
= 23911 69
imp 23912 89
all 23913
imp 23914 89
= 231 21301
imp 23916 89
all 23917
imp 23918 89
= 23911 5
imp 23920 89
all 23921
imp 23922 89
imp 23923 235
imp 23919 23924
spec 4735 21301 4736
spec 23925 59 23926
= 51 21301
= 51 1
imp 23929 235
spec 110 51 3194
spec 23930 21301 23931
= 1 21301
refl 21301
law 23934
subst 23933 21301 51 21316 23935
mp 23928 23932 23936
mp 23919 23927 23937
= 23911 148
imp 23939 89
all 23940
imp 23941 89
imp 235 23942
imp 309 23943
= 18852 284
imp 23945 89
all 23946
imp 23947 89
imp 108 23948
imp 760 23949
all 23950
spec 18867 5 18868
spec 23951 51 23952
spec 23944 1 23953
mp 639 23954 3194
mp 235 23955 3194
mp 23915 23938 23956
intro 23957
intro 23958
gen 23959
gen 23960
mp 647 23910 23961
intro 23962
imp 15671 89
= 112 256
imp 23965 89
imp 10834 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
s 12789
= 7 23972
imp 23973 89
all 23974
imp 23975 89
* 1 23972
+ 23977 5
= 112 23978
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
imp 23976 23983
imp 23984 89
imp 23985 89
all 23986
imp 16569 89
all 23988
imp 23989 89
all 23990
spec 551 5 3194
spec 23991 1 23992
spec 549 112 23993
= 127 11672
imp 23995 89
imp 2391 23996
imp 23997 89
imp 23998 89
all 23999
imp 24000 89
spec 23999 1 3194
= 127 463
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 461 24007
imp 24008 89
= 553 398
imp 24010 89
all 24011
imp 24012 89
imp 24013 89
imp 396 24014
imp 24015 89
= 553 486
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 484 24021
imp 24022 89
imp 24016 24023
imp 1149 24024
all 24025
all 24026
= 169 1154
imp 24028 89
all 24029
imp 24030 89
+ 1159 17
= 127 24032
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
imp 24031 24037
imp 24038 89
imp 24039 89
imp 24027 24040
imp 24041 89
imp 24042 89
imp 24009 24043
imp 24044 89
imp 24045 89
all 24046
imp 24047 89
spec 10832 17 3194
= 455 16636
imp 24050 89
all 24051
imp 24052 89
+ 16641 51
= 112 24054
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
imp 24053 24059
imp 24060 89
* 478 127
s 24062
= 477 24063
imp 24064 89
all 24065
imp 24066 89
* 1 24063
+ 24068 475
= 247 24069
imp 24070 89
all 24071
imp 24072 89
imp 24073 89
imp 24067 24074
imp 24075 89
imp 1025 24076
imp 594 24077
all 24078
all 24079
imp 24080 23986
imp 24081 89
imp 24082 89
imp 24061 24083
imp 24084 89
spec 24046 5 3194
mp 24061 3194 3194
* 8393 247
s 24088
= 16748 24089
imp 24090 89
all 24091
imp 24092 89
* 1 24089
+ 24094 4669
= 553 24095
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
imp 24093 24100
imp 24101 89
imp 17370 24102
imp 9314 24103
* 478 553
s 24105
= 477 24106
imp 24107 89
all 24108
imp 24109 89
* 1 24106
+ 24111 475
= 590 24112
imp 24113 89
all 24114
imp 24115 89
imp 24116 89
imp 24110 24117
imp 24118 89
imp 899 24119
imp 15750 24120
all 24121
spec 24122 5 3194
spec 24104 1 24123
= 2264 1118
imp 24125 89
all 24126
imp 24127 89
imp 4730 16300
imp 5846 24129
spec 16305 553 16306
spec 24130 554 24131
mp 594 24132 3194
spec 102 553 3194
mp 24128 24133 24134
mp 15589 24124 24135
mp 1025 24136 3194
intro 24137
intro 24138
gen 24139
gen 24140
mp 24080 3194 24141
mp 23985 24142 3194
intro 24143
mp 24082 24087 24144
intro 24145
mp 24085 24086 24146
intro 24147
mp 24048 24049 24148
intro 24149
mp 10834 3194 24150
+ 599 1
* 1726 17
s 24153
= 24152 24154
imp 24155 89
all 24156
imp 24157 89
* 1 24154
+ 24159 598
= 112 24160
imp 24161 89
all 24162
imp 24163 89
imp 24164 89
imp 24158 24165
imp 24166 89
= 246 24154
imp 24168 89
all 24169
imp 24170 89
+ 24159 127
= 112 24172
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
imp 24171 24177
imp 24178 89
* 8815 112
s 24180
= 1082 24181
imp 24182 89
all 24183
imp 24184 89
* 1 24181
+ 24186 247
= 127 24187
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
imp 24185 24192
imp 24193 89
= 7 24181
imp 24195 89
all 24196
imp 24197 89
+ 24186 5
= 127 24199
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
imp 24198 24204
imp 24205 89
imp 24206 10872
imp 24194 24207
* 9172 127
s 24209
= 169 24210
imp 24211 89
all 24212
imp 24213 89
* 1 24210
+ 24215 17
= 247 24216
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
imp 24214 24221
imp 24222 89
= 7 24210
imp 24224 89
all 24225
imp 24226 89
+ 24215 5
= 247 24228
imp 24229 89
all 24230
imp 24231 89
imp 24232 89
imp 24227 24233
imp 24234 89
imp 24235 104
imp 24223 24236
all 24237
imp 17370 104
imp 17358 24239
all 24240
all 24241
= 590 427
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
imp 425 24247
imp 24248 89
= 590 439
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
imp 438 24254
imp 24255 89
imp 24256 104
imp 24249 24257
all 24258
all 24259
all 24260
spec 452 17 3194
spec 24261 5 24262
spec 24242 245 24263
spec 24238 112 24264
spec 24208 256 24265
mp 24179 24266 3194
= 1082 248
imp 24268 89
all 24269
imp 24270 89
= 2934 554
imp 24272 89
all 24273
imp 24274 89
s 12792
= 7 24276
imp 24277 89
all 24278
imp 24279 89
* 1 24276
+ 24281 5
= 127 24282
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
imp 24280 24287
imp 24288 89
+ 1154 1
= 24290 24181
imp 24291 89
all 24292
imp 24293 89
+ 24186 1153
= 127 24295
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 24294 24300
imp 24301 89
imp 24289 24302
imp 24275 24303
imp 15589 24077
all 24305
spec 24306 127 3194
spec 24304 1 24307
spec 92 245 3194
mp 24271 24308 24309
mp 23985 24310 3194
mp 24167 24267 24311
mp 23965 24151 24312
intro 24313
mp 23968 24002 24314
intro 24315
mp 24001 3194 24316
intro 24317
gen 24318
mp 23987 23994 24319
intro 24320
dne 24321
intro 24322
mp 577 3194 3194
intro 24324
intro 24325
mp 579 3194 24326
intro 24327
dne 24328
mp 577 24323 24329
intro 24330
mp 561 3194 3194
intro 24332
intro 24333
mp 579 3194 24334
intro 24335
dne 24336
mp 561 24331 24337
intro 24338
mp 580 3194 3194
intro 24340
intro 24341
mp 582 3194 24342
intro 24343
dne 24344
mp 580 24339 24345
intro 24346
mp 582 3194 17261
intro 24348
dne 24349
mp 470 24347 24350
intro 24351
mp 583 24352 3194
mp 23971 3194 24353
intro 24354
gen 24355
mp 585 3194 24356
intro 24357
dne 24358
mp 23964 3194 24359
intro 24360
gen 24361
mp 588 3194 24362
intro 24363
dne 24364
intro 24365
gen 24366
gen 24367
mp 635 23963 24368
intro 24369
imp 414 89
all 24371
+ 847 5
= 24373 17
imp 24374 89
all 24375
imp 24376 89
imp 24377 89
imp 438 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
* 193 5
spec 540 24384 3194
spec 24383 17 24385
imp 446 89
all 24387
imp 24388 89
spec 24387 1 3194
= 24373 247
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
imp 438 24395
imp 24396 89
imp 24397 446
* 777 1
+ 24399 5
= 24400 553
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
imp 16440 24405
imp 24406 89
imp 24407 16449
all 24408
= 407 590
imp 24410 89
all 24411
imp 24412 89
imp 24413 89
imp 396 24414
imp 24415 89
= 590 398
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
imp 396 24421
imp 24422 89
imp 24416 24423
all 24424
all 24425
spec 545 112 3194
spec 24426 17 24427
spec 24409 5 24428
spec 24398 1 24429
mp 414 24430 3194
mp 405 24390 24431
intro 24432
mp 24389 3194 24433
intro 24434
gen 24435
mp 24372 24386 24436
intro 24437
dne 24438
gen 24439
gen 24440
gen 24441
mp 552 24370 24442
intro 24443
mp 396 3194 3194
intro 24445
intro 24446
mp 413 3194 24447
intro 24448
dne 24449
mp 396 3194 24450
mp 411 3194 3194
intro 24452
intro 24453
mp 413 3194 24454
intro 24455
dne 24456
spec 429 1 3194
+ 18733 17
= 24459 42
= 847 426
spec 66 392 3194
spec 24461 1 24462
refl 407
law 24464
subst 24460 406 397 24463 24465
= 1 24459
subst 24467 407 127 3194 24465
subst 6403 407 398 24466 24468
mp 399 24458 24469
intro 24470
mp 431 3194 24471
intro 24472
gen 24473
mp 410 24457 24474
intro 24475
dne 24476
mp 402 24451 24477
intro 24478
intro 24479
gen 24480
gen 24481
gen 24482
gen 24483
mp 546 24444 24484
intro 24485
= 377 168
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
imp 376 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
imp 539 24496
all 24497
= 7 168
imp 24499 89
all 24500
imp 24501 89
+ 625 5
= 24503 0
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 24502 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
ind 539
+ 58 0
= 24515 0
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
imp 528 24520
imp 24521 89
spec 24511 0 3194
* 193 0
+ 24524 0
= 24525 0
spec 24517 0 3194
* 6 0
+ 24528 0
= 24529 1
mul0 193
law 24531
add0 24524
law 24533
subst 24530 24524 0 24532 24534
mp 24526 24527 24535
intro 24536
mp 24519 23316 24537
intro 24538
mp 24522 24523 24539
intro 24540
mp 24513 24514 24541
+ 256 5
= 24543 268
imp 24544 89
all 24545
imp 24546 89
imp 24547 89
imp 10368 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
mp 533 3194 3194
intro 24554
intro 24555
mp 535 3194 24556
intro 24557
dne 24558
+ 11672 5
= 24560 245
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
imp 20908 24565
imp 24566 89
imp 24567 89
all 24568
imp 24569 89
= 6 268
imp 24571 89
= 9405 245
imp 24573 89
all 24574
imp 24575 89
+ 256 168
= 24577 268
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
imp 24576 24582
imp 24583 89
spec 24568 6 3194
imp 21733 89
imp 24586 9475
imp 16300 24587
spec 210 6 3194
spec 24588 268 24589
mp 17996 24590 3194
mp 24572 24591 3194
mp 24576 3194 24592
+ 364 6
= 24594 168
spec 24579 1 3194
+ 253 168
= 24597 1
s 377
+ 253 17
s 24600
= 24601 193
refl 24599
law 24603
subst 24602 377 17 3194 24604
addS 364 5
law 24606
subst 24598 24599 168 24605 24607
mp 24595 24596 24608
intro 24609
mp 24581 24593 24610
intro 24611
mp 24584 24585 24612
intro 24613
mp 24570 3194 24614
intro 24615
+ 256 0
= 24617 268
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
imp 18841 24622
imp 24623 89
spec 24568 0 3194
spec 528 112 3194
mp 18841 3194 24626
* 268 193
+ 24628 0
= 24629 168
spec 24619 193 3194
* 245 6
+ 24632 0
= 24633 1
+ 364 268
+ 253 245
= 24636 1
+ 64 1
+ 64 168
= 24638 24639
= 1 245
subst 23390 6 268 3194 23616
refl 268
law 24643
subst 24641 268 6 24642 24644
+ 58 6
refl 24646
law 24647
subst 24640 6 268 24645 24648
subst 24637 24594 168 24608 24649
mulS 268 1
law 24651
add0 24628
law 24653
subst 24634 24628 24635 24652 24654
subst 24634 24635 168 24650 24655
mp 24630 24631 24656
intro 24657
mp 24621 24627 24658
intro 24659
mp 24624 24625 24660
intro 24661
mp 24570 3194 24662
intro 24663
mp 24572 24616 24664
intro 24665
dne 24666
mp 24570 3194 24667
intro 24668
gen 24669
mp 532 24559 24670
intro 24671
dne 24672
intro 24673
mp 376 3194 3194
intro 24675
intro 24676
mp 535 3194 24677
intro 24678
dne 24679
mp 376 24674 24680
mp 24553 3194 24681
intro 24682
gen 24683
mp 538 3194 24684
intro 24685
dne 24686
intro 24687
gen 24688
mp 24498 24542 24689
gen 24690
mp 541 24486 24691
intro 24692
imp 97 528
spec 175 0 3194
spec 24694 1 24695
mp 97 24696 8547
gen 24697
mp 529 24693 24698
intro 24699
= 5 51
= 17 51
= 246 16636
imp 24703 89
all 24704
imp 24705 89
+ 16641 127
= 112 24707
imp 24708 89
all 24709
imp 24710 89
imp 24711 89
imp 24706 24712
imp 24713 89
imp 16649 6695
imp 24714 24715
= 169 16599
imp 24717 89
all 24718
imp 24719 89
+ 16604 17
= 127 24721
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
imp 24720 24726
imp 24727 89
= 7 16599
imp 24729 89
all 24730
imp 24731 89
+ 16604 5
= 127 24733
imp 24734 89
all 24735
imp 24736 89
imp 24737 89
imp 24732 24738
imp 24739 89
imp 24740 104
imp 24728 24741
all 24742
= 553 427
imp 24744 89
all 24745
imp 24746 89
imp 24747 89
imp 425 24748
imp 24749 89
= 553 439
imp 24751 89
all 24752
imp 24753 89
imp 24754 89
imp 438 24755
imp 24756 89
imp 24757 104
imp 24750 24758
all 24759
all 24760
all 24761
spec 452 5 3194
spec 24762 1 24763
spec 450 0 24764
spec 24743 17 24765
spec 24716 51 24766
mp 509 24767 3194
mp 470 24768 3194
intro 24769
mp 509 3194 3194
intro 24771
intro 24772
mp 511 3194 24773
intro 24774
dne 24775
mp 509 24770 24776
intro 24777
mp 497 3194 3194
intro 24779
intro 24780
mp 511 3194 24781
intro 24782
dne 24783
mp 497 24778 24784
intro 24785
mp 512 3194 3194
intro 24787
intro 24788
mp 514 3194 24789
intro 24790
dne 24791
mp 512 24786 24792
intro 24793
mp 514 3194 17261
intro 24795
dne 24796
mp 470 24794 24797
intro 24798
mp 515 24799 3194
mp 24702 3194 24800
intro 24801
gen 24802
mp 517 3194 24803
intro 24804
dne 24805
mp 24701 3194 24806
intro 24807
gen 24808
mp 520 3194 24809
intro 24810
dne 24811
intro 24812
gen 24813
mp 524 24700 24814
intro 24815
+ 847 17
= 24817 247
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
imp 425 24822
imp 24823 89
+ 18894 112
= 24825 553
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
imp 18714 24830
imp 24831 89
= 7 18083
imp 24833 89
all 24834
imp 24835 89
+ 18894 5
= 24837 553
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
imp 24836 24842
imp 24843 89
imp 24844 291
imp 24832 24845
+ 18906 17
= 24847 590
imp 24848 89
all 24849
imp 24850 89
imp 24851 89
imp 18122 24852
imp 24853 89
= 7 18118
imp 24855 89
all 24856
imp 24857 89
+ 18906 5
= 24859 590
imp 24860 89
all 24861
imp 24862 89
imp 24863 89
imp 24858 24864
imp 24865 89
imp 24866 104
imp 24854 24867
all 24868
= 365 968
imp 24870 89
all 24871
imp 24872 89
imp 24873 89
imp 363 24874
imp 24875 89
= 377 968
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
imp 376 24881
imp 24882 89
imp 24883 104
imp 24876 24884
all 24885
all 24886
spec 389 127 3194
spec 24887 391 24888
spec 24869 5 24889
spec 24846 1 24890
+ 18088 5
= 553 24892
imp 24893 89
all 24894
imp 24895 89
imp 24896 89
imp 24836 24897
imp 24898 89
imp 24899 24844
+ 18928 5
= 24901 590
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
imp 890 24906
imp 24907 89
imp 899 24908
all 24909
= 968 398
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
imp 396 24915
imp 24916 89
= 407 968
imp 24918 89
all 24919
imp 24920 89
imp 24921 89
imp 396 24922
imp 24923 89
imp 24917 24924
all 24925
all 24926
spec 418 127 3194
spec 24927 112 24928
spec 24910 17 24929
spec 24900 5 24930
mp 434 24931 3194
mp 24824 24891 24932
spec 24900 1 24930
mp 446 24934 3194
mp 24397 24933 24935
intro 24936
intro 24937
gen 24938
gen 24939
gen 24940
gen 24941
gen 24942
mp 453 24816 24943
intro 24944
mp 404 3194 24447
intro 24946
dne 24947
mp 396 3194 24948
spec 24819 1 3194
= 24459 1
subst 24951 398 127 18655 24466
mp 408 24950 24952
intro 24953
mp 24821 3194 24954
intro 24955
gen 24956
mp 401 18648 24957
intro 24958
dne 24959
mp 411 24949 24960
intro 24961
intro 24962
gen 24963
gen 24964
gen 24965
gen 24966
mp 419 24945 24967
intro 24968
imp 258 89
all 24970
= 254 24600
= 5979 7009
imp 24973 10786
spec 15462 17 15463
spec 24974 253 24975
+ 12789 127
= 24977 1
+ 11672 112
+ 12789 112
= 24979 24980
imp 722 291
imp 121 24982
spec 214 5 3194
spec 24983 1 24984
= 269 248
imp 24986 89
all 24987
imp 24988 89
+ 598 112
= 24990 553
+ 11672 127
= 24992 553
imp 24993 204
imp 24991 24994
imp 9051 24995
+ 1153 127
= 24997 590
+ 13115 247
= 24999 590
imp 25000 204
imp 24998 25001
imp 9182 25002
all 25003
= 2934 1083
imp 25005 89
all 25006
imp 25007 89
+ 1119 247
= 25009 968
+ 13030 17
= 25011 968
imp 25012 204
imp 25010 25013
imp 25008 25014
all 25015
all 25016
+ 1084 112
= 25018 1001
* 1083 1
+ 25020 17
= 25021 1001
imp 25022 204
imp 25019 25023
imp 10019 25024
all 25025
all 25026
all 25027
= 254 1074
= 257 1074
imp 25030 204
imp 25029 25031
imp 252 25032
all 25033
all 25034
all 25035
all 25036
spec 266 247 3194
spec 25037 127 25038
spec 25028 17 25039
spec 25017 112 25040
spec 25004 1 25041
spec 24996 5 25042
mp 24989 25043 3194
mp 258 25044 3194
mp 255 25045 3194
mp 108 24985 25046
= 24977 553
= 24979 553
imp 25049 722
imp 25048 25050
imp 9690 25051
+ 1153 247
= 25053 590
+ 13115 127
= 25055 590
imp 25056 204
imp 25054 25057
imp 9817 25058
all 25059
+ 1119 553
= 25061 968
imp 25062 25013
imp 9916 25063
all 25064
all 25065
spec 25028 112 25039
spec 25066 17 25067
spec 25060 5 25068
spec 25052 1 25069
mp 252 25070 3194
mp 255 25071 3194
mp 258 25072 3194
mp 204 25047 25073
subst 6405 5 1 25074 6465
subst 6469 1 5 25075 6580
refl 24600
law 25077
subst 24981 5 1 25076 25078
= 1 24990
refl 257
law 25081
subst 25080 257 247 3194 25082
subst 3138 257 24600 25079 25083
subst 24978 247 24600 25084 3194
mp 24972 24976 25085
mp 9519 3194 25086
intro 25087
gen 25088
mp 24971 3194 25089
intro 25090
dne 25091
mp 37 3194 25092
intro 25093
gen 25094
mp 368 3194 25095
intro 25096
dne 25097
intro 25098
mp 381 3194 3194
intro 25100
intro 25101
mp 383 3194 25102
intro 25103
dne 25104
mp 381 25099 25105
intro 25106
mp 383 3194 24677
intro 25108
dne 25109
mp 376 25107 25110
intro 25111
mp 384 25112 3194
intro 25113
mp 369 3194 3194
intro 25115
intro 25116
mp 371 3194 25117
intro 25118
dne 25119
mp 369 25114 25120
intro 25121
mp 363 3194 3194
intro 25123
intro 25124
mp 371 3194 25125
intro 25126
dne 25127
mp 363 25122 25128
intro 25129
mp 372 25130 3194
intro 25131
intro 25132
gen 25133
gen 25134
gen 25135
gen 25136
mp 390 24969 25137
intro 25138
= 0 17
spec 10795 17 10796
imp 186 235
imp 23383 25142
spec 4735 193 4736
spec 25143 17 25144
mp 528 25145 24697
mp 349 3194 3194
intro 25147
intro 25148
mp 353 3194 25149
intro 25150
dne 25151
mp 349 25146 25152
mp 309 25141 25153
subst 9542 17 0 3194 9544
mp 25140 25154 25155
intro 25156
dne 25157
intro 25158
mp 305 3194 25159
spec 320 1 3194
mp 354 25161 3194
intro 25162
intro 25163
mp 323 25160 25164
intro 25165
intro 25166
gen 25167
gen 25168
gen 25169
gen 25170
mp 359 25139 25171
intro 25172
imp 303 89
mp 323 3194 3194
intro 25175
intro 25176
mp 325 3194 25177
intro 25178
dne 25179
imp 25140 89
spec 8544 17 8545
spec 97 17 3194
mp 15910 25182 25183
subst 191 0 17 3194 7278
mp 303 3194 25185
intro 25186
mp 25181 25184 25187
mp 309 25180 25188
= 147 247
imp 25190 89
imp 283 25191
imp 25192 89
imp 25193 89
all 25194
imp 25195 89
imp 760 25196
imp 25197 89
imp 3141 25198
mp 25197 3194 3194
intro 25200
intro 25201
mp 25199 3194 25202
intro 25203
dne 25204
= 0 112
imp 25206 89
spec 8544 112 8545
spec 97 112 3194
mp 15947 25208 25209
subst 191 0 112 3194 7278
mp 2229 3194 25211
intro 25212
mp 25207 25210 25213
mp 760 25205 25214
imp 9519 187
+ 274 5
= 25217 247
imp 25218 89
imp 884 25219
imp 25220 89
+ 7361 17
= 25222 553
imp 25223 89
imp 6701 25224
imp 25225 89
+ 13868 1
= 25227 553
imp 25228 89
imp 2745 25229
imp 25230 89
imp 10786 292
imp 25232 89
imp 25231 25233
imp 25226 25234
= 246 590
imp 25236 89
all 25237
imp 25238 89
+ 14265 112
= 25240 590
imp 25241 89
imp 25239 25242
imp 25243 89
+ 8178 1
= 25245 590
imp 25246 89
imp 2597 25247
imp 25248 89
imp 15460 9523
imp 25250 89
imp 25249 25251
imp 25244 25252
all 25253
+ 14267 17
= 25255 968
imp 25256 89
imp 5846 25257
imp 25258 89
+ 10910 1
= 25260 968
imp 25261 89
imp 5695 25262
imp 25263 89
= 553 5
imp 25265 292
imp 25266 89
imp 25264 25267
imp 25259 25268
all 25269
all 25270
* 968 112
+ 25272 17
= 25273 1001
imp 25274 89
imp 16732 25275
imp 25276 89
+ 11498 1
= 25278 1001
imp 25279 89
imp 2978 25280
imp 25281 89
imp 25282 294
imp 25277 25283
all 25284
all 25285
all 25286
= 275 1074
imp 25288 89
imp 273 25289
imp 25290 89
= 285 1074
imp 25292 89
imp 283 25293
imp 25294 89
imp 25295 294
imp 25291 25296
all 25297
all 25298
all 25299
all 25300
spec 301 247 3194
spec 25301 127 25302
spec 25287 112 25303
spec 25271 5 25304
spec 25254 17 25305
spec 25235 1 25306
mp 25221 25307 3194
mp 25193 25308 3194
mp 9519 3194 3194
intro 25310
intro 25311
mp 25216 25309 25312
intro 25313
dne 25314
intro 25315
mp 25190 3194 3194
intro 25317
intro 25318
mp 25192 3194 25319
intro 25320
dne 25321
mp 25190 25316 25322
intro 25323
mp 283 3194 3194
intro 25325
intro 25326
mp 25192 3194 25327
intro 25328
dne 25329
mp 283 25324 25330
intro 25331
mp 25193 25332 3194
mp 9519 3194 25333
intro 25334
gen 25335
mp 25195 25215 25336
intro 25337
dne 25338
intro 25339
mp 316 3194 3194
intro 25341
intro 25342
mp 318 3194 25343
intro 25344
dne 25345
mp 316 25340 25346
intro 25347
mp 313 3194 3194
intro 25349
intro 25350
mp 318 3194 25351
intro 25352
dne 25353
mp 313 25348 25354
intro 25355
mp 319 25356 3194
mp 37 3194 25357
intro 25358
gen 25359
mp 321 25189 25360
intro 25361
dne 25362
mp 104 3194 25363
intro 25364
mp 327 3194 3194
intro 25366
intro 25367
mp 338 3194 25368
intro 25369
dne 25370
mp 303 25371 3194
subst 6469 1 0 25372 6580
mp 305 3194 3194
intro 25374
intro 25375
mp 325 3194 25376
intro 25377
dne 25378
mp 303 25379 3194
subst 291 0 1 25373 25380
mp 104 3194 25381
intro 25382
mp 25174 25365 25383
intro 25384
dne 25385
intro 25386
intro 25387
gen 25388
gen 25389
gen 25390
gen 25391
mp 345 25173 25392
intro 25393
= 247 193
imp 25395 89
all 25396
spec 236 127 3194
imp 9527 235
imp 18841 25399
spec 4735 168 4736
spec 25400 127 25401
spec 24694 17 24695
mp 15910 25403 25183
mp 18837 25402 25404
mp 273 3194 3194
intro 25406
intro 25407
mp 278 3194 25408
intro 25409
dne 25410
mp 273 25405 25411
mp 18109 25398 25412
= 127 17
imp 290 89
imp 25414 25415
imp 25416 89
= 246 6
imp 25418 89
all 25419
imp 25420 89
* 193 127
+ 25422 112
= 25423 553
imp 25424 89
imp 25421 25425
imp 25426 89
* 193 17
+ 25428 5
= 25429 553
imp 25430 89
imp 173 25431
imp 25432 89
imp 17699 6403
imp 2750 25434
spec 214 127 3194
spec 25435 17 25436
+ 20792 17
= 25438 590
+ 58 127
= 25440 590
imp 25441 764
imp 25439 25442
imp 23628 25443
+ 475 112
= 25445 968
+ 625 247
= 25447 968
imp 25448 204
imp 25446 25449
imp 1986 25450
all 25451
+ 4669 127
= 25453 1001
= 365 1001
imp 25455 204
imp 25454 25456
imp 1655 25457
all 25458
all 25459
= 254 1215
= 257 1215
imp 25462 204
imp 25461 25463
imp 252 25464
all 25465
all 25466
all 25467
all 25468
spec 266 553 3194
spec 25469 1 25470
spec 25036 5 25471
spec 25460 112 25472
spec 25452 17 25473
spec 25444 127 25474
mp 173 25475 3194
mp 25430 25476 3194
mp 25424 25477 3194
mp 2797 25437 25478
= 1082 168
imp 25480 89
all 25481
imp 25482 89
+ 18675 127
= 25484 590
+ 58 17
= 25486 590
imp 25487 17699
imp 25485 25488
imp 25483 25489
= 2934 268
imp 25491 89
all 25492
imp 25493 89
+ 475 247
= 25495 968
+ 625 112
= 25497 968
imp 25498 204
imp 25496 25499
imp 25494 25500
all 25501
= 1277 245
imp 25503 89
all 25504
imp 25505 89
+ 4669 553
= 25507 1001
imp 25508 25456
imp 25506 25509
all 25510
all 25511
spec 25036 112 25471
spec 25512 5 25513
spec 25502 127 25514
spec 25490 17 25515
mp 25421 25516 3194
mp 25424 25517 3194
mp 25430 25518 3194
mp 8962 25479 25519
mp 25414 3194 25520
+ 25422 5
= 25423 25522
= 5979 42
imp 25524 25414
spec 15462 5 15463
spec 25525 25422 25526
= 25484 1
= 25438 25486
subst 15371 127 17 25520 15477
refl 25429
law 25531
subst 25529 17 127 25530 25532
= 1 25438
subst 25534 25429 553 3194 25532
subst 15269 25429 25522 25533 25535
subst 25528 553 25522 25536 3194
mp 25523 25527 25537
mp 290 25521 25538
intro 25539
intro 25540
mp 25430 3194 3194
intro 25542
intro 25543
mp 25432 3194 25544
intro 25545
dne 25546
mp 25430 25541 25547
intro 25548
mp 173 3194 3194
intro 25550
intro 25551
mp 25432 3194 25552
intro 25553
dne 25554
mp 173 25549 25555
intro 25556
+ 10900 17
= 25558 590
imp 25559 89
imp 16300 25560
imp 25561 89
subst 25562 247 193 3194 3194
mp 25433 25557 25563
intro 25564
mp 25424 3194 3194
intro 25566
intro 25567
mp 25426 3194 25568
intro 25569
dne 25570
mp 25424 25565 25571
intro 25572
mp 25421 3194 3194
intro 25574
intro 25575
mp 25426 3194 25576
intro 25577
dne 25578
mp 25421 25573 25579
intro 25580
+ 8112 127
= 25582 590
imp 25583 89
imp 9535 25584
imp 25585 89
subst 25586 247 193 3194 3194
mp 25427 25581 25587
mp 25417 3194 25588
intro 25589
gen 25590
mp 25397 25413 25591
intro 25592
dne 25593
intro 25594
intro 25595
gen 25596
gen 25597
gen 25598
gen 25599
gen 25600
gen 25601
mp 302 25394 25602
intro 25603
s 24977
+ 25605 1
= 25606 24977
imp 25607 89
all 25608
imp 25609 89
spec 181 254 3194
+ 24990 1
= 25612 24977
imp 25613 89
all 25614
imp 25615 89
= 25606 24990
imp 25617 89
all 25618
imp 25619 89
+ 12792 247
s 25621
+ 25622 1
+ 12788 127
= 25623 25624
imp 25625 89
all 25626
imp 25627 89
+ 25624 1
= 25629 5
imp 25630 89
all 25631
imp 25632 89
= 25623 5
imp 25634 89
all 25635
imp 25636 89
imp 25633 25637
imp 25628 25638
* 1118 127
+ 25640 553
s 25641
+ 25642 1
= 25643 17
imp 25644 89
all 25645
imp 25646 89
= 25643 5
imp 25648 89
all 25649
imp 25650 89
imp 108 25651
imp 25647 25652
all 25653
s 254
spec 125 25655 3194
spec 25654 257 25656
spec 25639 254 25657
+ 12789 248
+ 25659 1
= 25660 24990
imp 25661 89
all 25662
imp 25663 89
= 25606 25659
imp 25665 89
all 25666
imp 25667 89
+ 12792 554
= 25623 25669
imp 25670 89
all 25671
imp 25672 89
+ 25669 1
= 25674 5
imp 25675 89
all 25676
imp 25677 89
imp 25678 25637
imp 25673 25679
spec 25654 24636 25656
spec 25680 257 25681
+ 12789 245
+ 25683 1
= 25684 25659
imp 25685 89
all 25686
imp 25687 89
= 25606 25683
imp 25689 89
all 25690
imp 25691 89
+ 12792 248
= 25623 25693
imp 25694 89
all 25695
imp 25696 89
+ 25693 1
= 25698 5
imp 25699 89
all 25700
imp 25701 89
imp 25702 25637
imp 25697 25703
+ 253 268
spec 25654 25705 25656
spec 25704 24636 25706
= 25655 25705
= 25605 1
imp 25709 25637
spec 110 25655 3194
spec 25710 25705 25711
= 1 25683
addS 253 112
law 25714
refl 25705
law 25716
subst 25713 25705 25655 25715 25717
mp 25708 25712 25718
mp 25692 25707 25719
+ 12789 1
= 25721 12789
imp 25722 89
all 25723
imp 25724 89
+ 12792 1
= 25726 12792
imp 25727 89
all 25728
imp 25729 89
+ 12792 5
= 25698 25731
imp 25732 89
all 25733
imp 25734 89
imp 9535 25735
imp 25730 25736
+ 25640 1
= 25738 25640
imp 25739 89
all 25740
imp 25741 89
+ 25640 17
+ 25743 1
+ 25640 5
= 25744 25745
imp 25746 89
all 25747
imp 25748 89
imp 108 25749
imp 25742 25750
all 25751
+ 17123 1
= 25753 112
imp 25754 89
all 25755
imp 25756 89
+ 17123 17
+ 25758 1
= 25759 135
imp 25760 89
all 25761
imp 25762 89
imp 108 25763
imp 25757 25764
all 25765
all 25766
spec 144 253 3194
spec 25767 253 25768
spec 25752 268 25769
spec 25737 245 25770
spec 92 253 3194
mp 25725 25771 25772
mp 252 25773 3194
mp 25688 25720 25774
mp 25668 25682 25775
+ 598 1
= 25777 24990
imp 25778 89
all 25779
imp 25780 89
= 25660 598
imp 25782 89
all 25783
imp 25784 89
= 25674 12788
imp 25786 89
all 25787
imp 25788 89
+ 12788 1
= 25790 5
imp 25791 89
all 25792
imp 25793 89
imp 25794 25678
imp 25789 25795
+ 25640 1118
+ 25797 1
= 25798 17
imp 25799 89
all 25800
imp 25801 89
= 25798 5
imp 25803 89
all 25804
imp 25805 89
imp 108 25806
imp 25802 25807
all 25808
spec 125 24636 3194
spec 25809 256 25810
spec 25796 257 25811
* 248 168
+ 25813 1
= 25814 598
imp 25815 89
all 25816
imp 25817 89
= 25660 25813
imp 25819 89
all 25820
imp 25821 89
* 554 268
= 25674 25823
imp 25824 89
all 25825
imp 25826 89
+ 25823 1
= 25828 5
imp 25829 89
all 25830
imp 25831 89
imp 25832 25678
imp 25827 25833
spec 25809 24632 25810
spec 25834 256 25835
= 24636 24632
= 25659 1
imp 25838 25678
spec 110 24636 3194
spec 25839 24632 25840
= 1 25813
mulS 245 5
law 25843
refl 24632
law 25845
subst 25842 24632 24636 25844 25846
mp 25837 25841 25847
mp 25822 25836 25848
= 25828 1153
imp 25850 89
all 25851
imp 25852 89
imp 16300 25853
imp 24275 25854
= 1277 1118
imp 25856 89
all 25857
imp 25858 89
+ 11675 1
= 25860 1119
imp 25861 89
all 25862
imp 25863 89
imp 108 25864
imp 25859 25865
all 25866
* 1083 17
+ 25868 1
= 25869 148
imp 25870 89
all 25871
imp 25872 89
imp 108 25873
imp 9249 25874
all 25875
all 25876
spec 157 245 3194
spec 25877 245 25878
spec 25867 6 25879
spec 25855 1 25880
mp 24271 25881 24309
mp 186 25882 3194
mp 25818 25849 25883
mp 25785 25812 25884
= 257 257
spec 25779 17 3194
mp 25886 25887 25082
intro 25888
mp 25781 25885 25889
mp 25664 25776 25890
mp 25620 25658 25891
= 257 254
= 24990 1
imp 25894 25633
spec 110 257 3194
spec 25895 254 25896
= 1 24977
refl 254
law 25899
subst 25898 254 247 3194 25900
subst 25894 247 254 25901 3194
mp 25893 25897 25902
mp 25616 25892 25903
mp 25610 25611 25904
intro 25905
mp 186 25906 15859
intro 25907
dne 25908
intro 25909
intro 25910
intro 25911
gen 25912
gen 25913
gen 25914
gen 25915
gen 25916
gen 25917
mp 267 25604 25918
intro 25919
imp 6469 89
spec 209 5 21025
mp 204 25922 7237
spec 23520 1 23521
subst 6469 1 5 3194 6580
mp 104 25924 25925
mp 108 3194 25926
intro 25927
mp 25921 25923 25928
intro 25929
gen 25930
gen 25931
mp 244 25920 25932
intro 25933
spec 10795 1 10796
mp 235 25935 3194
mp 8541 25936 8581
intro 25937
mp 192 8593 25938
intro 25939
gen 25940
mp 237 25934 25941
intro 25942
imp 117 89
= 221 220
* 112 193
= 220 25946
imp 25947 9521
imp 1850 25948
= 25946 221
imp 25950 290
imp 6895 25951
all 25952
spec 226 5 3194
spec 25953 17 25954
spec 25949 1 25955
imp 23347 764
spec 206 17 3194
spec 25957 5 25958
mp 25944 25959 3194
mp 775 25956 25960
* 112 6
= 1 25962
refl 220
law 25964
subst 25963 220 221 3194 25965
mp 25945 25961 25966
subst 6405 5 17 25967 6465
mp 37 3194 25968
intro 25969
= 25946 220
imp 25971 9519
imp 132 25972
* 127 193
= 25974 221
= 127 5
imp 25975 25976
imp 6647 25977
all 25978
spec 226 17 3194
spec 25979 5 25980
spec 25973 1 25981
mp 117 25982 3194
mp 222 25983 3194
mp 37 3194 25984
intro 25985
mp 25944 25970 25986
intro 25987
dne 25988
intro 25989
gen 25990
gen 25991
gen 25992
mp 230 25943 25993
intro 25994
= 22962 0
= 127 128
= 1 10594
refl 10561
law 25999
subst 25998 10561 112 20210 26000
subst 25997 0 1 8581 26001
subst 10872 113 17 3194 26002
intro 26003
= 24638 0
= 14120 0
imp 26006 191
spec 218 64 3194
spec 26007 1 26008
+ 8104 5
= 26010 1
= 1 23356
mulS 1 5
law 26013
refl 22962
law 26015
subst 26012 22962 24638 26014 26016
subst 26011 22962 0 3194 26017
mp 26005 26009 26018
mp 191 26004 26019
intro 26020
+ 25962 22962
+ 25962 0
= 26022 26023
+ 1 23356
= 26025 7258
= 23356 0
imp 26026 26027
+ 1 23361
= 26029 13
= 23361 5
imp 26030 26031
all 26032
spec 46 22962 3194
spec 26033 0 26034
spec 26028 25962 26035
* 127 168
+ 26037 23356
= 26038 1
* 113 6
* 12947 168
= 26041 1
* 17 6
* 112 168
= 26044 1
+ 26037 0
= 1 26046
add0 25962
law 26048
refl 26023
law 26050
subst 26047 26023 25962 26049 26051
= 1 26037
refl 25962
law 26054
subst 26053 25962 26043 3194 26055
subst 26045 25962 26023 26052 26056
* 1 168
= 26041 26058
refl 26040
law 26060
subst 26059 113 17 3194 26061
subst 26042 26043 26023 26057 26062
+ 13371 112
+ 64 26064
+ 1 26065
= 1 26041
* 7009 3064
+ 5 127
* 26069 3342
= 26070 1
+ 1 64
+ 26072 26064
+ 21997 1
+ 5 14120
= 26074 26075
spec 22 64 19254
spec 26076 26064 26077
* 1 3064
* 112 3064
+ 26079 26080
* 5 3342
* 127 3342
+ 26082 26083
= 26084 1
+ 26072 26080
+ 21997 26083
= 26087 26074
= 26083 1
+ 112 13371
spec 19673 13371 19674
+ 20061 148
* 127 51
+ 26093 146
= 26094 1
+ 112 148
+ 127 146
= 26097 128
refl 26096
law 26099
subst 26098 148 13371 20578 26100
= 26094 22307
spec 53 112 3194
refl 26092
law 26104
subst 26102 20061 112 26103 26105
subst 26095 26096 26090 26101 26106
* 127 231
+ 26093 6467
= 26108 26109
spec 22075 51 22076
spec 26110 5 26111
subst 26089 26092 26090 26107 26112
subst 26089 26090 26064 26091 26113
refl 26086
law 26115
subst 26088 26080 26064 26114 26116
+ 1 26083
= 26084 26118
= 26082 1
+ 52 64
+ 10767 8104
+ 1 8104
= 26122 26123
refl 26121
law 26125
subst 26124 52 1 10770 26126
spec 19367 5 19368
subst 26120 26121 26072 26127 26128
refl 26081
law 26130
subst 26119 26079 26072 26129 26131
subst 26085 26086 26073 26117 26132
* 26069 1
+ 59 6467
= 26134 26135
spec 79 112 19378
spec 26136 3064 26137
subst 26071 26081 26073 26133 26138
subst 26071 26073 26066 26078 26139
* 7009 6
* 26069 168
= 26142 26134
refl 26141
law 26144
subst 26143 6 3064 21751 26145
spec 19673 1 19674
subst 26059 113 7009 26147 26061
subst 26042 26141 26068 26146 26148
subst 26042 26068 26066 26140 26149
subst 26067 26040 26066 26150 26061
+ 26064 26072
+ 13415 127
+ 26153 21997
= 26154 1
+ 64 112
+ 1 26156
+ 13371 26157
+ 8104 127
+ 5 26159
+ 13415 26160
= 26161 1
+ 13371 26156
+ 1 26163
+ 13415 26159
+ 5 26165
= 26166 8
+ 13415 14120
+ 8104 21179
= 26168 26169
spec 22199 64 22200
spec 26170 112 26171
refl 26164
law 26173
subst 26167 26163 26065 26172 26174
spec 22199 1 22200
spec 21181 26156 26176
subst 26162 26164 26066 26175 26177
+ 112 26072
+ 13371 26179
+ 127 21997
+ 13415 26181
= 26182 21179
= 26181 1
+ 112 64
+ 1 26185
+ 127 8104
+ 5 26187
= 26188 8
spec 19673 64 19674
refl 26186
law 26191
subst 26189 26185 26156 26190 26192
spec 19694 64 19695
subst 26184 26186 26157 26193 26194
refl 26180
law 26196
subst 26183 26179 26157 26195 26197
+ 26153 1
+ 13415 128
= 26199 26200
+ 13373 5
+ 26202 1
= 26203 22195
all 26204
spec 23 13371 3194
spec 26205 112 26206
spec 26201 26072 26207
subst 26155 26180 26158 26198 26208
subst 26155 26158 26066 26178 26209
+ 26064 22962
+ 26153 23356
= 26212 26199
= 23356 1
= 23356 59
subst 26215 6 3064 21751 26016
subst 26214 26079 26072 26129 26216
refl 26211
law 26218
subst 26213 22962 26072 26217 26219
= 26038 26025
= 26037 1
= 26037 6467
subst 26223 6 3064 21751 26055
subst 26222 26080 26064 26114 26224
refl 26022
law 26226
subst 26221 25962 26064 26225 26227
subst 26039 26211 26152 26220 26228
subst 26039 26152 26066 26210 26229
subst 26039 26066 26040 26151 26230
subst 26039 26040 26023 26063 26231
mp 26024 26036 26232
mp 25996 26021 26233
mp 9519 3194 26234
intro 26235
gen 26236
mp 116 3194 26237
intro 26238
dne 26239
intro 26240
intro 26241
gen 26242
gen 26243
gen 26244
mp 227 25995 26245
intro 26246
+ 5 193
= 26248 0
= 193 0
imp 26249 26250
imp 217 26251
all 26252
= 7258 0
imp 26254 1070
ind 217
mp 26255 26256 7279
= 9 0
nz 8
law 26259
s 18
= 26261 1
+ 17 6
= 1 26263
addS 5 1
law 26265
refl 26248
law 26267
subst 26264 26248 9 26266 26268
subst 26262 26248 0 3194 26269
mp 26258 26260 26270
intro 26271
dne 26272
intro 26273
intro 26274
gen 26275
mp 26253 26257 26276
gen 26277
mp 219 26247 26278
intro 26279
spec 16951 1 16952
mp 108 26281 3194
mp 187 26282 3194
mp 186 16308 26283
mp 204 26284 3194
mp 10519 16296 26285
intro 26286
dne 26287
intro 26288
intro 26289
gen 26290
gen 26291
mp 215 26280 26292
intro 26293
spec 1843 1 3194
= 9621 1
= 1 133
refl 135
law 26298
subst 26297 135 17 3194 26299
subst 9542 17 135 26300 9544
= 9621 128
+ 51 7009
+ 112 193
+ 127 6
= 1 26305
= 26305 1
+ 112 231
+ 127 3064
= 26309 1
+ 51 113
+ 51 12947
= 26312 231
refl 26311
law 26314
subst 26313 113 7009 26147 26315
+ 127 231
+ 51 128
= 26317 26318
spec 19685 51 19686
spec 26319 1 26320
subst 26310 26311 26303 26316 26321
= 26305 128
refl 26304
law 26324
subst 26323 193 231 21778 26325
subst 26307 26308 26303 26322 26326
subst 26306 26304 26303 26327 26325
+ 3358 1
+ 2923 5
= 26330 1
+ 2923 1
= 26332 26318
spec 4770 112 4771
spec 26333 1 26334
subst 26331 26311 26303 26316 26335
= 9621 13
refl 269
law 26338
subst 26337 268 3358 20220 26339
subst 26296 26329 26303 26336 26340
subst 26296 26303 26304 26328 26341
subst 26302 193 5 22516 26342
subst 26296 135 17 26301 26343
mp 1808 26295 26344
intro 26345
mp 1845 3194 26346
intro 26347
gen 26348
mp 196 8594 26349
intro 26350
dne 26351
mp 1811 3194 26352
intro 26353
= 112 113
= 1 10561
refl 10553
law 26357
subst 26356 10553 17 22145 26358
subst 26355 0 1 8581 26359
subst 6695 25 5 3194 26360
mp 37 3194 26361
intro 26362
dne 26363
mp 1811 3194 26364
intro 26365
mp 192 26354 26366
intro 26367
dne 26368
mp 1811 3194 26369
intro 26370
gen 26371
mp 107 3194 26372
intro 26373
dne 26374
intro 26375
intro 26376
gen 26377
gen 26378
mp 211 26294 26379
intro 26380
imp 1494 9414
all 26382
imp 206 26383
all 26384
imp 97 89
imp 26386 8515
all 26387
ind 206
mp 97 3194 8547
intro 26390
dne 26391
intro 26392
gen 26393
mp 26388 26389 26394
spec 175 1 3194
spec 174 17 26396
spec 25957 1 3194
imp 932 25421
spec 175 17 3194
spec 26399 1 26400
mp 121 26401 3194
subst 9527 193 5 22516 26402
mp 1811 3194 26403
intro 26404
mp 730 26398 26405
mp 722 26397 26406
subst 23343 193 5 22516 26407
mp 8403 3194 26408
intro 26409
gen 26410
mp 196 8594 26411
intro 26412
dne 26413
mp 9414 3194 26414
intro 26415
spec 97 6 3194
subst 9480 0 1 8581 26417
mp 9414 3194 26418
intro 26419
mp 192 26416 26420
intro 26421
dne 26422
intro 26423
gen 26424
intro 26425
gen 26426
mp 26385 26395 26427
mp 207 26381 26428
intro 26429
imp 26250 89
= 6 193
imp 26432 89
all 26433
imp 26434 89
imp 26431 26435
imp 198 26436
all 26437
imp 1070 89
= 0 193
imp 26440 89
all 26441
imp 26442 89
imp 26439 26443
ind 198
mp 1070 3194 7278
intro 26446
dne 26447
intro 26448
mp 26444 26445 26449
= 193 193
spec 26433 1 3194
refl 193
law 26453
mp 26451 26452 26454
intro 26455
intro 26456
intro 26457
gen 26458
mp 26438 26450 26459
mp 199 26430 26460
intro 26461
spec 110 1 3194
spec 109 5 26463
subst 6405 5 1 3194 6465
mp 6469 26464 26465
mp 204 16309 26466
mp 10519 16296 26467
intro 26468
intro 26469
gen 26470
gen 26471
mp 190 26462 26472
intro 26473
nz 1
law 26475
= 26248 7266
+ 1 6
= 26478 7258
= 6 0
imp 26479 26480
+ 1 168
= 26482 13
= 168 5
imp 26483 26484
all 26485
spec 46 193 3194
spec 26486 0 26487
spec 26481 5 26488
= 26263 1
= 1 10553
refl 7266
law 26492
subst 26491 7266 5 10762 26493
subst 21718 5 7266 26494 3194
+ 17 3064
= 26496 1
+ 17 231
= 26498 21727
spec 19528 51 19529
spec 26499 1 26500
subst 26497 4768 21715 21725 26501
= 26263 25
subst 26503 193 231 21778 26268
subst 26490 20670 21715 26502 26504
subst 26490 21715 7 21756 26505
subst 26490 7 7266 26495 26506
mp 26477 26489 26507
mp 26250 26476 26508
mp 89 3194 26509
intro 26510
gen 26511
mp 179 3194 26512
intro 26513
dne 26514
intro 26515
gen 26516
mp 182 26474 26517
intro 26518
spec 23626 1 3194
+ 268 5
= 26521 193
subst 7017 25 5 3194 7035
subst 6405 5 25 26523 6465
= 26521 1
+ 51 42
s 25
s 135
= 1 26528
= 26528 1
+ 42 51
+ 5 112
+ 26532 51
= 26533 1
+ 1 3342
spec 20671 17 20673
+ 1 21736
+ 5 20203
= 26538 8
refl 26537
law 26540
subst 26539 21736 3342 22140 26541
+ 26532 1
= 26543 19526
spec 22 17 19254
spec 26544 51 26545
subst 26534 26537 26535 26542 26546
subst 26534 26535 26526 26536 26547
s 42
= 1 26533
+ 42 0
s 26551
+ 26532 0
s 26553
= 26554 193
add0 42
law 26556
refl 26552
law 26558
subst 26555 26551 42 26557 26559
addS 42 0
law 26561
subst 26534 26552 26549 26560 26562
refl 26531
law 26564
subst 26550 26531 26549 26563 26565
= 26528 193
spec 17810 1 17811
refl 26527
law 26569
subst 26567 25 42 26568 26570
subst 26530 26549 26531 26566 26571
subst 26530 26531 26526 26548 26572
subst 26529 26527 26526 26573 26570
+ 3358 5
= 26575 1
+ 51 135
= 26577 231
refl 21727
law 26579
subst 26578 25 42 26568 26580
= 26329 26311
spec 4770 17 4771
spec 26582 1 26583
subst 26576 21727 26526 26581 26584
= 26521 13
refl 169
law 26587
subst 26586 168 3342 22155 26588
subst 26525 21726 26526 26585 26589
subst 26525 26526 26527 26574 26590
subst 26522 25 5 26524 26591
mp 170 26520 26592
intro 26593
mp 23628 3194 26594
intro 26595
gen 26596
mp 107 3194 26597
intro 26598
dne 26599
intro 26600
gen 26601
gen 26602
mp 176 26519 26603
intro 26604
spec 130 1 3194
+ 113 5
= 26607 18
= 12948 113
= 12947 112
imp 26609 26610
= 17518 8
= 17517 5
imp 26612 26613
all 26614
spec 40 113 3194
spec 26615 17 26616
spec 26611 5 26617
+ 12947 17
= 26619 1
+ 1 26532
+ 133 5
= 1 26622
= 26622 1
+ 17 127
+ 26625 5
= 26626 1
+ 5 7009
spec 32 112 19544
+ 17 12947
= 26630 25
refl 19526
law 26632
subst 26631 113 7009 26147 26633
+ 26625 1
+ 17 128
= 26635 26636
spec 19213 112 19214
spec 26637 1 26638
subst 26627 19526 26628 26634 26639
subst 26627 26628 26621 26629 26640
= 26622 13
spec 19673 5 19674
refl 159
law 26644
subst 26642 135 26532 26643 26645
subst 26624 26543 26621 26641 26646
subst 26623 159 26621 26647 26645
+ 7009 5
+ 26069 17
= 26650 1
+ 1 135
+ 5 133
= 26653 8
refl 26652
law 26655
subst 26654 135 26532 26643 26656
+ 26069 1
= 26658 19693
spec 22 112 19254
spec 26659 5 26660
subst 26651 26652 26621 26657 26661
= 26619 42
refl 26607
law 26664
subst 26663 113 7009 26147 26665
subst 26620 26649 26621 26662 26666
subst 26620 26621 159 26648 26667
subst 26620 159 18 3194 26668
mp 26608 26618 26669
mp 114 26606 26670
intro 26671
mp 132 3194 26672
intro 26673
gen 26674
mp 162 3194 26675
intro 26676
dne 26677
intro 26678
gen 26679
gen 26680
gen 26681
mp 167 26605 26682
intro 26683
= 25227 146
imp 26685 89
all 26686
imp 26687 89
+ 13870 1
= 26689 13868
imp 26690 89
all 26691
imp 26692 89
+ 13371 6467
+ 13868 26694
= 26695 146
spec 26691 26694 3194
+ 13415 64
+ 13870 26698
= 26699 10900
= 1 19112
refl 852
law 26702
subst 26701 852 127 3194 26703
subst 15371 127 852 26704 15477
* 19112 5
+ 13415 26706
+ 13870 26707
* 19112 1
= 26708 26709
= 1 12947
refl 113
law 26712
subst 26711 113 17 3194 26713
subst 9542 17 113 26714 9544
= 26708 1
+ 13371 13373
+ 8112 26717
+ 64 26718
* 852 113
* 19112 12947
= 1 26721
= 26721 1
+ 5 247
* 26724 7009
+ 17 553
* 26726 26069
= 26727 1
+ 64 13371
+ 8112 13373
+ 26729 26730
+ 8104 13415
+ 11478 13388
+ 26732 26733
= 26734 1
+ 13371 26730
+ 64 26736
+ 13415 26733
+ 8104 26738
= 26739 14120
+ 13415 19186
+ 11478 21179
= 26741 26742
spec 22199 8112 22200
spec 26743 13373 26744
refl 26737
law 26746
subst 26740 26736 26718 26745 26747
+ 26732 1
= 26749 26169
spec 15017 13371 15018
spec 26750 26730 26751
subst 26735 26737 26719 26748 26752
* 5 7009
* 247 7009
+ 26754 26755
* 17 26069
* 553 26069
+ 26757 26758
= 26759 1
+ 26729 26755
+ 26732 26758
= 26762 26749
= 26758 1
+ 7836 13868
+ 8178 13870
= 26766 1
+ 8112 13868
+ 11478 13870
= 26769 19186
refl 26768
law 26771
subst 26770 13868 13373 13873 26772
+ 1 13870
= 26766 26774
refl 26765
law 26776
subst 26775 7836 8112 13917 26777
subst 26767 26768 26730 26773 26778
* 553 8
+ 8178 10865
= 26780 26781
spec 13988 1 13989
spec 26782 112 26783
subst 26764 26765 26730 26779 26784
refl 26761
law 26786
subst 26763 26755 26730 26785 26787
+ 1 26758
= 26759 26789
= 26757 1
+ 59 13371
+ 69 13415
= 26793 22019
refl 26792
law 26795
subst 26794 59 64 8117 26796
spec 72 112 14544
subst 26791 26792 26729 26797 26798
refl 26756
law 26800
subst 26790 26754 26729 26799 26801
subst 26760 26761 26731 26788 26802
* 26726 1
+ 70 10865
= 26804 26805
spec 14163 247 14164
spec 26806 7009 26807
subst 26728 26756 26731 26803 26808
subst 26728 26731 26719 26753 26809
* 26724 113
* 26726 12947
= 26812 26804
refl 26811
law 26814
subst 26813 113 7009 26147 26815
* 1 12947
= 26721 26817
spec 12641 5 12642
refl 26720
law 26820
subst 26818 852 26724 26819 26821
subst 26723 26811 26725 26816 26822
subst 26723 26725 26719 26810 26823
subst 26722 26720 26719 26824 26821
+ 8112 13371
+ 64 26826
+ 13373 26827
+ 11478 13415
+ 8104 26829
+ 13388 26830
= 26831 1
+ 13373 26826
+ 64 26833
+ 13388 26829
+ 8104 26835
= 26836 14120
= 26835 1
+ 13373 13371
+ 8112 26839
+ 13388 13415
+ 11478 26841
= 26842 19186
+ 13388 1
+ 1 13388
= 26844 26845
spec 15 13373 3194
spec 26846 13371 26847
refl 26840
law 26849
subst 26843 26839 26717 26848 26850
+ 13388 19186
+ 11478 26844
= 26852 26853
+ 13409 8
+ 13409 1
+ 5 26856
= 26855 26857
all 26858
spec 34 13373 3194
spec 26859 8112 26860
spec 26854 13371 26861
subst 26838 26840 26718 26851 26862
refl 26834
law 26864
subst 26837 26833 26718 26863 26865
+ 13388 14120
+ 8104 26844
= 26867 26868
spec 26859 64 26860
spec 26869 26826 26870
subst 26832 26834 26719 26866 26871
* 852 1
+ 13371 26873
+ 13373 26874
+ 13388 26707
= 26876 26844
= 26707 1
+ 64 8112
+ 13371 26879
+ 8104 11478
+ 13415 26881
= 26882 1
+ 13371 8112
+ 64 26884
+ 13415 11478
+ 8104 26886
= 26887 14120
spec 22020 8112 22021
refl 26885
law 26890
subst 26888 26884 26826 26889 26891
spec 26170 8112 26171
subst 26883 26885 26827 26892 26893
= 26707 21179
= 26706 1
* 26724 1
* 26726 5
= 26898 1
+ 59 7836
+ 69 8178
= 26901 1
+ 64 7836
+ 8104 8178
= 26904 14120
refl 26903
law 26906
subst 26905 7836 8112 13917 26907
= 26901 14558
refl 26900
law 26910
subst 26909 59 64 8117 26911
subst 26902 26903 26879 26908 26912
spec 26806 1 26807
subst 26899 26900 26879 26913 26914
= 26706 64
refl 26873
law 26917
subst 26916 852 26724 26819 26918
subst 26896 26897 26879 26915 26919
refl 26874
law 26921
subst 26895 26873 26879 26920 26922
subst 26878 26880 26827 26894 26923
refl 26875
law 26925
subst 26877 26874 26827 26924 26926
+ 1 26707
= 26708 26928
+ 13868 26874
refl 26930
law 26931
subst 26929 13868 13373 13873 26932
subst 26716 26875 26828 26927 26933
subst 26716 26828 26719 26872 26934
subst 26716 26719 26720 26825 26935
subst 26710 113 17 26715 26936
subst 26700 852 127 26705 26937
mp 26696 26697 26938
intro 26939
mp 26693 3194 26940
intro 26941
gen 26942
mp 116 3194 26943
intro 26944
dne 26945
mp 26688 3194 26946
intro 26947
gen 26948
mp 131 3194 26949
intro 26950
dne 26951
intro 26952
intro 26953
gen 26954
gen 26955
gen 26956
gen 26957
mp 158 26684 26958
intro 26959
+ 1213 1
= 26961 133
imp 26962 89
all 26963
imp 26964 89
+ 9053 1
= 26966 1213
imp 26967 89
all 26968
imp 26969 89
+ 1213 8
= 26971 133
spec 26968 8 3194
+ 9053 18
= 26974 7009
+ 19112 1
= 26974 26976
= 26974 1
+ 112 247
+ 5 26979
+ 1 26980
+ 852 113
+ 19112 12947
= 1 26983
= 26983 1
+ 26724 7009
+ 26726 26069
= 26987 1
+ 1 26979
+ 5 26989
spec 32 26979 19544
+ 247 7009
+ 5 26992
+ 553 26069
+ 17 26994
= 26995 25
= 26994 1
+ 1 1213
+ 5 9053
= 26999 8
spec 12641 112 12642
refl 26998
law 27002
subst 27000 1213 26979 27001 27003
+ 553 8
+ 5 1284
= 27005 27006
spec 12513 1 12514
spec 27007 112 27008
subst 26997 26998 26989 27004 27009
refl 26993
law 27011
subst 26996 26992 26989 27010 27012
+ 26726 1
+ 17 1284
= 27014 27015
spec 19213 247 19214
spec 27016 7009 27017
subst 26988 26993 26990 27013 27018
subst 26988 26990 26981 26991 27019
+ 26724 113
+ 26726 12947
= 27022 27014
refl 27021
law 27024
subst 27023 113 7009 26147 27025
+ 1 12947
= 26983 27027
refl 26982
law 27029
subst 27028 852 26724 26819 27030
subst 26985 27021 26986 27026 27031
subst 26985 26986 26981 27020 27032
subst 26984 26982 26981 27033 27030
+ 26979 13
+ 127 553
+ 27036 19263
= 27037 1
+ 1 26724
+ 112 27039
+ 5 26726
+ 127 27041
= 27042 1
+ 112 26724
+ 1 27044
+ 127 26726
+ 5 27046
= 27047 8
+ 127 25
= 27049 26636
spec 19685 5 19686
spec 27050 247 27051
refl 27045
law 27053
subst 27048 27044 26980 27052 27054
spec 19694 26724 19695
subst 27043 27045 26981 27055 27056
+ 247 13
+ 112 27058
+ 553 19263
+ 127 27060
= 27061 128
= 27060 1
+ 1 852
+ 5 19112
= 27065 8
refl 27064
law 27067
subst 27066 852 26724 26819 27068
spec 27007 5 27008
subst 27063 27064 27039 27069 27070
refl 27059
law 27072
subst 27062 27058 27039 27071 27073
+ 27036 1
+ 127 1284
= 27075 27076
+ 852 1
= 27078 19682
all 27079
spec 23 112 3194
spec 27080 247 27081
spec 27077 13 27082
subst 27038 27059 27040 27074 27083
subst 27038 27040 26981 27057 27084
+ 26979 8
+ 27036 18
= 27087 27075
refl 27086
law 27089
subst 27088 8 13 19486 27090
+ 1 18
= 26974 27092
refl 26971
law 27094
subst 27093 1213 26979 27001 27095
subst 26978 27086 27035 27091 27096
subst 26978 27035 26981 27085 27097
subst 26978 26981 26982 27034 27098
subst 26977 113 17 26715 27099
subst 26975 852 127 26705 27100
mp 26972 26973 27101
intro 27102
mp 26970 3194 27103
intro 27104
gen 27105
mp 116 3194 27106
intro 27107
dne 27108
mp 26965 3194 27109
intro 27110
gen 27111
mp 131 3194 27112
intro 27113
dne 27114
intro 27115
intro 27116
gen 27117
gen 27118
gen 27119
gen 27120
mp 145 26960 27121
intro 27122
= 12949 17
spec 2795 8 3194
+ 247 18
= 27126 1
= 27126 13
= 1 17517
subst 27129 12947 112 3194 17638
subst 7840 112 12947 27130 8092
+ 1 26069
+ 17517 5
= 1 27133
= 27133 1
+ 17807 5
= 27136 1
+ 5 5979
spec 32 127 19544
+ 17 852
= 27140 25
spec 4657 1 4658
refl 19693
law 27143
subst 27141 128 5979 27142 27144
+ 17807 1
+ 17 2219
= 27146 27147
spec 19213 127 19214
spec 27148 1 27149
subst 27137 19693 27138 27145 27150
subst 27137 27138 27132 27139 27151
= 27133 13
spec 4657 5 4658
refl 12948
law 27155
subst 27153 12947 26069 27154 27156
subst 27135 26658 27132 27152 27157
subst 27134 12948 27132 27158 27156
+ 127 13
+ 247 19263
= 27161 1
+ 5 17517
= 27163 8
refl 27027
law 27165
subst 27164 12947 26069 27154 27166
all 27007
spec 34 127 3194
spec 27168 1 27169
spec 19684 5 27170
subst 27162 27027 27132 27167 27171
= 27126 2219
refl 12949
law 27174
subst 27173 8 13 19486 27175
subst 27127 27160 27132 27172 27176
subst 27127 27132 12948 27159 27177
subst 27128 12947 112 27131 27178
subst 27127 113 17 26715 27179
mp 27124 27125 27180
intro 27181
mp 2797 3194 27182
intro 27183
gen 27184
mp 116 3194 27185
intro 27186
dne 27187
mp 6895 3194 27188
intro 27189
gen 27190
mp 116 3194 27191
intro 27192
dne 27193
intro 27194
intro 27195
gen 27196
gen 27197
gen 27198
mp 126 27123 27199
intro 27200
spec 106 0 3194
= 10553 1
subst 27203 5 1 3194 10762
mp 7267 27202 27204
intro 27205
intro 27206
gen 27207
gen 27208
mp 111 27201 27209
intro 27210
= 21762 193
spec 100 51 3194
= 1 6
subst 27214 193 231 21778 26454
subst 21766 231 193 27215 21764
mp 27212 27213 27216
intro 27217
gen 27218
mp 103 27211 27219
intro 27220
spec 95 1 3194
spec 3 1 3194
mp 3 27222 27223
intro 27224
gen 27225
mp 98 27221 27226
intro 27227
= 7258 1
spec 90 0 3194
mp 27229 27230 7273
intro 27231
gen 27232
mp 93 27228 27233
intro 27234
* 69 193
* 17 221
= 27236 27237
imp 84 27238
all 27239
* 1 0
* 5 27241
= 1180 27242
ind 84
* 69 0
= 27245 1
* 5 0
* 17 0
= 27248 70
= 1 27247
mul0 1
law 27251
refl 27241
law 27253
subst 27250 27241 0 27252 27254
refl 27247
law 27256
subst 27249 0 27241 27255 27257
= 1 27248
mul0 5
law 27260
subst 27259 27247 0 27261 27257
subst 8541 27247 27242 27258 27262
mul0 59
law 27264
subst 27246 0 27242 27263 27265
mp 27243 27244 27266
* 314 6
= 27268 1
+ 82 69
* 314 5
+ 27271 314
= 27272 1
+ 83 69
+ 22440 314
= 27275 1
+ 59 5
* 17 27277
+ 69 17
* 112 27279
= 27280 696
= 1 26043
mulS 5 1
law 27283
refl 221
law 27285
subst 27282 221 27277 27284 27286
refl 27278
law 27288
subst 27281 27277 221 27287 27289
= 1 27280
* 112 350
+ 22440 696
= 27292 27293
spec 20074 59 20075
spec 27294 5 27295
subst 27291 27278 27274 27296 27289
subst 27276 27278 27237 27290 27297
= 27272 21525
refl 27270
law 27300
subst 27299 82 83 3194 27301
subst 27273 27274 27237 27298 27302
mulS 69 1
law 27304
subst 27269 27270 27237 27303 27305
intro 27306
gen 27307
mp 27240 27267 27308
gen 27309
gen 27310
mp 87 27235 27311
intro 27312
* 2422 5
= 27314 1
* 1 18
* 5 2422
= 27317 1
+ 8114 64
+ 13371 8104
= 27320 1
+ 70 64
+ 148 8104
= 27323 328
spec 66 1 3194
spec 65 5 27325
refl 27322
law 27327
subst 27324 64 59 27326 27328
= 27320 26123
spec 65 17 27325
refl 27319
law 27332
subst 27330 8114 70 27331 27333
subst 27321 27322 77 27329 27334
* 5 113
+ 13371 59
= 27336 27337
spec 73 17 19353
spec 27338 5 27339
subst 27318 27319 77 27335 27340
* 2422 1
* 1 2422
= 27342 27343
spec 66 18 3194
spec 27344 1 27345
subst 27315 27316 77 27341 27346
gen 27347
gen 27348
gen 27349
mp 81 27313 27350
intro 27351
* 17 26248
+ 69 220
= 27353 27354
imp 72 27355
all 27356
* 5 7258
+ 59 27247
= 27358 27359
ind 72
* 17 7266
= 27362 1
+ 59 0
+ 69 0
= 27365 350
refl 27364
law 27367
subst 27366 0 27247 27262 27368
= 1 27365
add0 59
law 27371
subst 27370 27364 59 27372 27368
subst 2392 27364 27359 27369 27373
= 27362 70
refl 27358
law 27376
subst 27375 7258 1 7273 27377
subst 27363 59 27359 27374 27378
mp 27360 27361 27379
* 112 26263
= 27381 1
* 17 9
* 112 26261
= 27384 1
+ 68 17
* 112 18
+ 27387 112
= 27388 1
+ 71 17
+ 314 148
+ 27391 112
= 27392 1
+ 70 17
+ 69 27394
+ 148 112
+ 314 27396
= 27397 315
mulS 17 1
law 27399
subst 25963 220 27394 27400 25965
refl 27395
law 27402
subst 27398 27394 220 27401 27403
+ 27391 1
+ 314 328
= 27405 27406
+ 25217 1
+ 274 8
= 27408 27409
all 27410
spec 23 69 3194
spec 27411 70 27412
spec 27407 17 27413
subst 27393 27395 27354 27404 27414
= 27388 7009
refl 27386
law 27417
subst 27416 68 71 3194 27418
subst 27389 27390 27354 27415 27419
mulS 17 8
law 27421
subst 27385 27386 27354 27420 27422
= 27381 696
refl 27353
law 27425
subst 27424 26248 9 26266 27426
subst 27382 27383 27354 27423 27427
intro 27428
gen 27429
mp 27357 27380 27430
gen 27431
gen 27432
mp 75 27352 27433
intro 27434
= 221 24384
imp 65 27436
all 27437
= 27241 48
ind 65
= 27247 1
* 0 5
= 1 27442
spec 49 1 3194
refl 48
law 27445
subst 27443 48 0 27444 27446
subst 27441 0 48 27447 27252
mp 27439 27440 27448
= 26043 1
= 27279 1
+ 64 5
= 1 16967
spec 62 1 3194
spec 61 5 27454
refl 24384
law 27456
subst 27453 24384 27452 27455 27457
= 27279 42
refl 27277
law 27460
subst 27459 59 64 3194 27461
subst 27451 27452 24384 27458 27462
subst 27450 27277 24384 27463 27284
intro 27464
gen 27465
mp 27438 27449 27466
gen 27467
mp 67 27435 27468
intro 27469
* 6 193
+ 221 193
= 27471 27472
imp 61 27473
all 27474
+ 27241 0
= 24524 27476
ind 61
= 24528 1
+ 27247 0
= 1 27480
add0 27241
law 27482
refl 27476
law 27484
subst 27481 27476 27241 27483 27485
subst 8541 27241 27476 27486 27255
subst 27479 0 27476 27487 24532
mp 27477 27478 27488
* 168 6
= 27490 1
+ 475 168
= 27492 1
+ 60 6
+ 69 5
+ 27495 168
= 27496 1
+ 60 5
s 27498
+ 27495 17
s 27500
= 27501 1
+ 27277 1
s 27503
+ 27279 5
s 27505
= 27506 1
+ 27277 193
+ 27279 6
= 27509 26478
refl 27508
law 27511
subst 27510 27277 221 27287 27512
= 1 27509
addS 27277 1
law 27515
subst 27514 27508 27504 27516 27512
subst 27507 27508 27472 27513 27517
= 27501 193
+ 27495 1
+ 350 5
= 27520 27521
+ 835 1
+ 315 5
= 27523 27524
all 27525
spec 29 59 3194
spec 27526 1 27527
spec 27522 5 27528
refl 27499
law 27530
subst 27519 27498 27503 27529 27531
subst 27502 27504 27472 27518 27532
addS 60 5
law 27534
subst 27497 27499 27472 27533 27535
= 27492 26482
subst 27537 58 60 3194 24648
subst 27493 27494 27472 27536 27538
mulS 6 1
law 27540
subst 27491 24646 27472 27539 27541
intro 27542
gen 27543
mp 27475 27489 27544
gen 27545
mp 63 27470 27546
intro 27547
* 51 193
= 27549 193
imp 56 27550
all 27551
* 51 0
= 27553 0
ind 56
mul0 51
law 27556
mp 27554 27555 27557
* 51 6
= 27559 1
+ 55 51
+ 456 51
= 27562 1
+ 55 0
s 27564
+ 456 0
s 27566
= 27567 1
s 55
= 457 193
refl 27569
law 27571
subst 27570 55 1 3194 27572
= 27567 193
add0 55
law 27575
refl 27565
law 27577
subst 27574 27564 55 27576 27578
subst 27568 27569 193 27573 27579
addS 55 0
law 27581
subst 27563 27565 193 27580 27582
mulS 51 1
law 27584
subst 27560 27561 193 27583 27585
intro 27586
gen 27587
mp 27552 27558 27588
mp 57 27548 27589
intro 27590
= 10767 1
+ 27241 1
+ 27247 5
= 27594 1
= 27594 13
refl 27593
law 27597
subst 27596 27241 0 27252 27598
subst 27595 2 1 27223 27599
mulS 1 0
law 27601
subst 27592 27593 1 27600 27602
gen 27603
mp 54 27591 27604
intro 27605
* 0 193
= 27607 0
imp 49 27608
all 27609
* 0 0
= 27611 0
ind 49
mul0 0
law 27614
mp 27612 27613 27615
* 0 6
= 27617 1
+ 48 0
+ 27442 0
= 27620 1
add0 48
law 27622
subst 27621 48 0 3194 27623
mulS 0 1
law 27625
subst 27618 27619 0 27624 27626
intro 27627
gen 27628
mp 27610 27616 27629
mp 50 27606 27630
intro 27631
= 113 25
imp 27633 9519
= 128 8
imp 27635 25976
all 27636
spec 40 17 3194
spec 27637 5 27638
spec 27634 1 27639
= 26532 1
spec 14 5 21763
subst 27641 13 8 27642 3194
subst 7210 42 8 27643 26568
mp 36 27640 27644
intro 27645
gen 27646
gen 27647
gen 27648
mp 47 27632 27649
intro 27650
+ 17 193
= 27652 26248
imp 27653 37
imp 38 27654
all 27655
= 7266 7258
imp 27657 104
ind 38
subst 27203 7258 1 7273 3194
subst 291 7266 1 27660 26494
intro 27661
mp 27658 27659 27662
= 26527 9
inj 25 8
law 27665
+ 112 6
= 27667 1
subst 27668 26248 9 26266 3194
= 1 27667
addS 17 1
law 27671
refl 27652
law 27673
subst 27670 27652 26527 27672 27674
subst 26530 27652 9 27669 27675
mp 27664 27666 27676
mp 36 3194 27677
intro 27678
intro 27679
gen 27680
mp 27656 27663 27681
gen 27682
gen 27683
mp 41 27651 27684
intro 27685
+ 112 18
= 27687 1
+ 2422 5
= 27689 1
+ 19263 1
+ 17 112
+ 27692 1
= 27693 19936
spec 19213 17 19214
spec 27694 1 27695
= 27689 13
spec 17810 5 17811
refl 19
law 27699
subst 27697 18 19263 27698 27700
subst 27690 27691 31 27696 27701
= 1 27689
= 7082 19935
spec 12951 5 12952
spec 27704 1 27705
subst 27703 19 20 27706 27700
subst 27688 19 31 27702 27707
gen 27708
gen 27709
gen 27710
mp 35 27686 27711
intro 27712
+ 17 13
+ 135 17
= 1 27715
spec 12951 1 12952
spec 19212 5 27717
refl 26
law 27719
subst 27716 26 27714 27718 27720
= 27687 113
refl 20
law 27723
subst 27722 8 13 19486 27724
subst 27688 27714 26 27721 27725
subst 27690 20 26 27726 27706
gen 27727
gen 27728
gen 27729
mp 30 27713 27730
intro 27731
+ 18 193
+ 17 26248
= 27733 27734
imp 21 27735
all 27736
+ 8 0
+ 5 7258
= 27738 27739
ind 21
+ 18 0
= 27742 1
= 1 7266
refl 7258
law 27745
subst 27744 7258 1 7273 27746
subst 7008 1 7258 27747 10380
add0 8
law 27749
subst 27743 8 27739 27748 27750
mp 27740 27741 27751
+ 2422 6
= 27753 1
s 19
s 27689
= 27756 1
s 20
s 27687
= 27759 1
+ 17 9
+ 112 26261
= 27762 113
refl 27761
law 27764
subst 27763 9 26248 26269 27765
= 1 27762
addS 17 8
law 27768
subst 27767 27761 27758 27769 27765
subst 27760 27761 27734 27766 27770
= 27756 193
refl 27755
law 27773
subst 27772 19 20 3194 27774
subst 27757 27758 27734 27771 27775
addS 18 1
law 27777
subst 27754 27755 27734 27776 27778
intro 27779
gen 27780
mp 27737 27752 27781
gen 27782
gen 27783
mp 24 27732 27784
intro 27785
= 26248 21710
imp 14 27787
all 27788
= 7258 2
ind 14
= 1 15897
refl 2
law 27793
subst 27792 2 1 27223 27794
subst 7267 1 2 27795 7273
mp 27790 27791 27796
s 13
= 1 21713
spec 11 1 3194
spec 10 5 27800
subst 27799 21710 27798 27801 21780
= 26261 193
refl 9
law 27804
subst 27803 8 13 3194 27805
subst 26262 27798 21710 27802 27806
subst 26490 9 21710 27807 26266
intro 27808
gen 27809
mp 27789 27797 27810
gen 27811
mp 16 27786 27812
intro 27813
+ 6 193
s 26248
= 27815 27816
imp 10 27817
all 27818
+ 193 0
= 27820 21767
ind 10
+ 6 0
= 27823 1
subst 26432 1 7258 27747 26454
add0 193
law 27826
subst 27824 193 21767 27825 27827
mp 27821 27822 27828
+ 168 6
= 27830 1
s 7
s 21716
= 27833 1
s 9
s 26261
= 27836 193
refl 27835
law 27838
subst 27837 9 26248 26269 27839
= 27833 193
refl 27832
law 27842
subst 27841 7 9 3194 27843
subst 27834 27835 27816 27840 27844
addS 6 1
law 27846
subst 27831 27832 27816 27845 27847
intro 27848
gen 27849
mp 27819 27829 27850
gen 27851
mp 12 27814 27852
intro 27853
+ 0 193
= 27855 193
imp 3 27856
all 27857
+ 0 0
= 27859 0
ind 3
mp 27860 27861 10454
+ 0 6
= 27863 1
s 2
s 15897
= 27866 193
refl 27865
law 27868
subst 27867 2 1 3194 27869
addS 0 1
law 27871
subst 27864 27865 193 27870 27872
intro 27873
gen 27874
mp 27858 27862 27875
mp 4 27854 27876"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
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
    (link Peanis.Theory.pa target part11.rest 10 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n10) = (n0 + n1))) → ((((∀ n11 : Nat, ((((n0 + n1) + n11) = (Nat.succ 0)) → False)) → False) → (n10 = 0)) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → (n9 = 0)) → ((((∀ n11 : Nat, (((n1 + n11) = n10) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n1 + n11) = n10) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n10) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n10) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n9) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n3) = (n0 + n1))) → ((((∀ n8 : Nat, ((((n0 + n1) + n8) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n0) → False)) → False) → (((Nat.succ 0) + n5) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n6) → False)) → False) → ((((n6 * n7) + n8) = n4) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ 0) + n11) = (n0 + n1))) → (((Nat.succ 0) + n10) = (n0 + n1))) ∧ ((∃ n11 : Nat, (((n0 + n1) + n11) = (Nat.succ 0))) → (n10 = 0))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = n1)) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((n1 + n11) = n10)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + n11) = n10) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n10)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n10) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n9) = n12))))))))))))) ∧ (n2 = (n8 * n9)))))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n0 + n1))) → (((Nat.succ 0) + n3) = (n0 + n1))) ∧ ((∃ n8 : Nat, (((n0 + n1) + n8) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))))))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n0)) → (((Nat.succ 0) + n5) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n6)) ∧ (((n6 * n7) + n8) = n4))))) → (n2 = n7)))))))))))))))) :=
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
