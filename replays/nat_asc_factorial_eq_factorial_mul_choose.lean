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
v n10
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
v n8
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
v n7
+ 104 105
= 103 106
imp 107 9
all 108
imp 109 9
+ 105 1
v n6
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
v n9
= 24 139
imp 140 9
all 141
imp 142 9
imp 143 68
all 144
all 145
v n5
s 147
+ 148 3
s 105
* 150 5
s 151
= 149 152
imp 153 9
all 154
imp 155 9
* 3 152
+ 157 147
= 13 158
imp 159 9
all 160
imp 161 9
imp 162 9
imp 156 163
imp 164 9
imp 165 9
imp 146 166
imp 167 9
imp 168 9
imp 22 169
imp 170 9
imp 171 9
all 172
imp 173 9
imp 174 9
all 175
imp 176 9
v n15
= 24 178
imp 179 9
all 180
imp 181 9
imp 182 68
all 183
all 184
v n13
s 186
* 187 5
s 188
= 73 189
imp 190 9
all 191
imp 192 9
* 3 189
+ 194 39
= 13 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 193 200
imp 201 9
imp 202 9
imp 185 203
imp 204 9
imp 205 9
imp 22 206
imp 207 9
imp 208 9
all 209
imp 210 9
imp 211 9
all 212
imp 213 9
= 24 74
imp 215 9
all 216
imp 217 9
imp 218 68
all 219
all 220
s 32
+ 222 3
s 112
* 224 5
s 225
= 223 226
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
imp 221 240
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
* 252 147
= 253 13
imp 254 9
imp 251 255
imp 256 9
imp 257 9
imp 214 258
imp 259 9
imp 260 9
imp 177 261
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
= 39 252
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
= 73 226
imp 302 9
all 303
imp 304 9
+ 231 39
= 13 306
imp 307 9
all 308
imp 309 9
imp 310 9
imp 305 311
imp 312 9
imp 313 9
imp 221 314
imp 315 9
imp 316 9
imp 22 317
imp 318 9
imp 319 9
all 320
imp 321 9
imp 322 9
all 323
imp 324 9
+ 147 39
s 326
+ 327 3
= 328 39
imp 329 9
all 330
imp 331 9
imp 332 121
+ 39 3
= 334 326
imp 335 9
all 336
imp 337 9
+ 105 32
+ 74 105
= 339 340
v n12
+ 186 342
= 24 343
imp 344 9
all 345
imp 346 9
imp 347 68
all 348
all 349
v n11
+ 351 25
s 352
* 353 5
s 354
= 149 355
imp 356 9
all 357
imp 358 9
* 3 355
+ 360 147
= 13 361
imp 362 9
all 363
imp 364 9
imp 365 9
imp 359 366
imp 367 9
imp 368 9
imp 350 369
imp 370 9
imp 371 9
imp 22 372
imp 373 9
imp 374 9
all 375
imp 376 9
imp 377 9
all 378
imp 379 9
= 24 342
imp 381 9
all 382
imp 383 9
imp 384 68
all 385
all 386
s 25
* 388 5
s 389
= 73 390
imp 391 9
all 392
imp 393 9
* 3 390
+ 395 39
= 13 396
imp 397 9
all 398
imp 399 9
imp 400 9
imp 394 401
imp 402 9
imp 403 9
imp 387 404
imp 405 9
imp 406 9
imp 22 407
imp 408 9
imp 409 9
all 410
imp 411 9
imp 412 9
all 413
imp 414 9
* 252 39
= 416 13
imp 417 9
imp 251 418
imp 419 9
imp 420 9
imp 415 421
imp 422 9
imp 423 9
imp 380 424
imp 425 9
imp 426 9
imp 341 427
imp 428 9
imp 429 9
all 430
imp 431 9
imp 432 9
all 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 338 441
imp 442 9
imp 333 443
imp 444 9
= 13 252
imp 445 446
imp 325 447
imp 301 448
all 449
all 450
all 451
all 452
all 453"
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
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
* 168 5
s 377
+ 378 1
s 168
* 380 112
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 307 395
imp 376 396
all 397
all 398
+ 261 1
= 400 359
imp 401 89
all 402
imp 403 89
+ 364 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
imp 412 89
imp 399 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 1 51
imp 424 425
all 426
+ 51 1
= 428 6
imp 429 89
all 430
imp 431 89
all 432
= 279 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 278 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
imp 316 307
all 446
all 447
all 448
all 449
imp 307 89
all 451
imp 452 89
all 453
all 454
all 455
v n6
s 457
= 169 458
imp 459 89
all 460
imp 461 89
imp 462 396
all 463
all 464
s 238
* 466 5
s 467
= 400 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 372 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n7
= 169 494
imp 495 89
all 496
imp 497 89
imp 498 396
all 499
all 500
* 241 5
s 502
= 400 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 372 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
* 168 1
= 5 529
imp 530 89
imp 528 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 493 536
all 537
all 538
= 239 503
imp 540 89
all 541
imp 542 89
+ 508 127
= 17 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 501 552
imp 553 89
imp 554 89
imp 372 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 528 104
imp 563 564
all 565
all 566
all 567
imp 186 89
imp 569 204
all 570
all 571
imp 372 89
imp 399 573
imp 574 89
imp 575 89
imp 372 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
= 428 17
imp 585 89
all 586
imp 587 89
= 428 5
imp 589 89
all 590
imp 591 89
= 428 69
imp 593 89
all 594
imp 595 89
imp 592 596
imp 588 597
all 598
all 599
* 112 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 69
imp 606 89
all 607
imp 608 89
imp 605 609
all 610
all 611
all 612
imp 173 108
all 614
all 615
= 25 69
imp 617 89
all 618
imp 619 89
imp 592 620
all 621
all 622
= 8 112
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 592 632
all 633
imp 121 89
imp 634 635
imp 636 89
imp 637 89
imp 592 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 592 197
all 646
* 5 5
* 5 648
s 649
= 58 650
imp 651 89
all 652
imp 653 89
imp 592 654
all 655
* 112 17
* 657 59
* 148 70
= 658 659
all 660
all 661
all 662
all 663
= 428 127
imp 665 89
all 666
imp 667 89
= 8 127
imp 669 89
all 670
imp 671 89
= 59 240
imp 673 89
all 674
imp 675 89
imp 672 676
imp 592 677
all 678
= 25 112
imp 680 89
all 681
imp 682 89
* 168 240
s 684
* 685 5
* 261 240
s 687
* 688 1
s 689
= 686 690
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 234 697
imp 683 698
imp 679 699
imp 668 700
all 701
all 702
all 703
all 704
s 70
* 5 706
+ 707 1
* 17 708
s 709
s 69
* 711 706
= 710 712
all 713
all 714
all 715
= 59 112
imp 717 89
all 718
imp 719 89
imp 204 720
imp 592 721
all 722
= 7 112
imp 724 89
all 725
imp 726 89
* 6 127
s 728
* 729 1
* 323 17
s 731
= 730 732
imp 733 89
all 734
imp 735 89
imp 727 736
all 737
imp 738 89
all 739
imp 740 89
imp 723 741
imp 588 742
all 743
all 744
s 266
+ 657 5
* 746 747
+ 17 748
* 1 747
+ 750 17
* 751 261
+ 752 5
= 749 753
all 754
all 755
all 756
all 757
* 323 1
= 759 5
imp 760 89
all 761
imp 762 89
+ 240 5
= 764 329
imp 765 89
all 766
imp 767 89
imp 768 89
imp 327 769
imp 770 89
imp 763 771
imp 336 772
all 773
all 774
all 775
all 776
all 777
= 428 112
imp 779 89
all 780
imp 781 89
= 59 127
imp 783 89
all 784
imp 785 89
imp 627 786
imp 592 787
all 788
= 5 329
imp 790 89
all 791
imp 792 89
imp 793 89
imp 327 794
imp 795 89
= 169 240
imp 797 89
all 798
imp 799 89
* 168 457
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 494 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 112 808
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 815 822
imp 800 823
all 824
all 825
imp 826 89
imp 796 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 627 832
imp 789 833
imp 782 834
all 835
all 836
all 837
all 838
imp 307 672
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 815 863
imp 800 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 634 871
imp 592 872
all 873
all 874
all 875
all 876
s 246
= 400 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 457
imp 892 89
all 893
imp 894 89
* 168 494
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 307
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 815
imp 800 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 240 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 815
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 895 396
all 970
all 971
imp 891 89
imp 972 973
imp 974 89
imp 975 89
imp 372 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 238 112
s 985
+ 986 1
= 987 468
imp 988 89
all 989
imp 990 89
+ 473 985
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 89
imp 465 1000
imp 1001 89
imp 1002 89
imp 372 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 984 1011
all 1012
all 1013
imp 984 89
all 1015
imp 1016 89
all 1017
imp 984 592
all 1019
all 1020
s 494
+ 1022 1
= 1023 457
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 457 1
= 1030 494
imp 1031 89
all 1032
imp 1033 89
+ 935 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 396
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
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
imp 372 1067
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
imp 1080 396
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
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
imp 372 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 902
imp 1113 89
all 1114
imp 1115 89
imp 1116 396
all 1117
all 1118
* 458 5
s 1120
= 400 1121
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
imp 372 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 902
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
+ 240 112
= 1177 457
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 396
all 1184
all 1185
s 935
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 240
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
imp 372 1206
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
imp 1218 396
all 1219
all 1220
s 902
* 1222 5
s 1223
= 239 1224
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
imp 372 1241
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
= 400 17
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
imp 683 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 457 112
= 1312 494
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 396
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
+ 1328 240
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
imp 372 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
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
imp 372 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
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
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 18 112
imp 1311 1434
imp 132 1306
imp 1436 89
imp 1435 1437
imp 1438 89
imp 1311 680
imp 132 191
imp 1441 89
imp 1440 1442
imp 1443 89
imp 1444 104
imp 1439 1445
all 1446
all 1447
all 1448
all 1449
+ 240 127
= 428 1451
imp 1452 89
all 1453
imp 1454 89
+ 127 112
= 428 1456
imp 1455 1457
+ 1451 1
= 1459 51
imp 1460 89
all 1461
imp 1462 89
imp 1463 191
imp 1464 89
imp 1458 1465
imp 1466 89
= 7 127
imp 1468 89
all 1469
imp 1470 89
= 17 0
imp 1471 1472
+ 494 112
= 1474 127
= 169 935
imp 1476 89
all 1477
imp 1478 89
imp 1479 396
all 1480
all 1481
* 1022 5
s 1483
= 1046 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 240
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 372 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
= 239 1323
imp 1510 89
all 1511
imp 1512 89
+ 1328 127
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1320 1522
imp 1523 89
imp 1524 89
imp 372 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
* 59 457
= 1534 17
imp 1535 89
imp 1146 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1509 1542
imp 1543 89
imp 1544 89
imp 1475 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 848 1559
imp 1560 89
imp 1473 1561
imp 1562 89
imp 1563 89
imp 1467 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1457 89
all 1570
imp 1571 89
+ 112 17
= 428 1573
imp 1572 1574
+ 1456 1
= 1576 51
imp 1577 89
all 1578
imp 1579 89
imp 1580 191
imp 1581 89
imp 1575 1582
imp 1583 89
imp 727 1306
= 1312 127
imp 1509 1381
imp 1587 89
imp 1588 89
imp 1586 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 121 1603
imp 1604 89
imp 1585 1605
imp 1606 89
imp 1584 1607
imp 1569 1608
all 1609
all 1610
all 1611
all 1612
imp 1471 1306
imp 1533 1378
imp 1615 89
imp 1616 89
imp 1509 1617
imp 1618 89
imp 1619 89
imp 1475 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 848 1634
imp 1635 89
imp 1614 1636
imp 1637 89
imp 1638 89
imp 1467 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 104
imp 1569 1645
all 1646
all 1647
all 1648
all 1649
+ 902 494
= 428 1651
imp 1652 89
all 1653
imp 1654 89
+ 494 457
= 428 1656
imp 1655 1657
+ 1651 1
= 1659 51
imp 1660 89
all 1661
imp 1662 89
imp 1663 191
imp 1664 89
imp 1658 1665
imp 1666 89
= 7 494
imp 1668 89
all 1669
imp 1670 89
imp 1671 1306
+ 494 1
= 1673 5
imp 1674 89
all 1675
imp 1676 89
+ 1036 112
= 1678 127
= 239 1050
imp 1680 89
all 1681
imp 1682 89
+ 1055 127
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 89
imp 1045 1692
imp 1693 89
imp 1694 89
imp 372 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 1378
imp 1704 89
imp 1705 89
imp 1509 1706
imp 1707 89
imp 1708 89
imp 1679 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1677 1723
imp 1724 89
imp 1672 1725
imp 1726 89
imp 1727 89
imp 1667 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
= 127 59
imp 1734 89
imp 1733 1735
imp 1736 89
imp 1737 89
imp 1249 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
= 239 1121
imp 1747 89
all 1748
imp 1749 89
+ 1126 127
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
imp 1758 89
imp 1119 1759
imp 1760 89
imp 1761 89
imp 372 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
+ 457 240
= 428 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 1452
+ 1771 1
= 1777 51
imp 1778 89
all 1779
imp 1780 89
imp 1781 191
imp 1782 89
imp 1776 1783
imp 1784 89
= 7 240
imp 1786 89
all 1787
imp 1788 89
imp 1789 1306
+ 240 1
= 1791 5
imp 1792 89
all 1793
imp 1794 89
+ 902 112
= 1796 127
= 169 1047
imp 1798 89
all 1799
imp 1800 89
imp 1801 396
all 1802
all 1803
s 1179
* 1805 5
s 1806
= 239 1807
imp 1808 89
all 1809
imp 1810 89
* 1 1807
+ 1812 127
= 17 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1811 1818
imp 1819 89
imp 1820 89
imp 1804 1821
imp 1822 89
imp 1823 89
imp 372 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 1378
imp 1833 89
imp 1834 89
imp 1509 1835
imp 1836 89
imp 1837 89
imp 1797 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1795 1852
imp 1853 89
imp 1790 1854
imp 1855 89
imp 1856 89
imp 1785 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
= 17 59
imp 1862 1863
imp 1770 1864
imp 1746 1865
all 1866
all 1867
all 1868
all 1869
all 1870
imp 683 201
imp 117 191
imp 1873 89
imp 1872 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
all 1879
all 1880
imp 201 1876
all 1882
all 1883
all 1884
+ 457 51
+ 1886 240
= 428 1887
imp 1888 89
all 1889
imp 1890 89
+ 240 51
+ 1892 127
= 428 1893
imp 1891 1894
+ 1887 1
= 1896 51
imp 1897 89
all 1898
imp 1899 89
imp 1900 191
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1904 1857
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
+ 902 51
+ 1910 494
= 428 1911
imp 1912 89
all 1913
imp 1914 89
+ 494 51
+ 1916 457
= 428 1917
imp 1915 1918
+ 1911 1
= 1920 51
imp 1921 89
all 1922
imp 1923 89
imp 1924 191
imp 1925 89
imp 1919 1926
imp 1927 89
imp 1928 1728
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 1735
imp 1934 89
imp 1935 89
imp 1249 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
+ 935 51
+ 1945 902
= 428 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 1912
+ 1946 1
= 1952 51
imp 1953 89
all 1954
imp 1955 89
imp 1956 191
imp 1957 89
imp 1951 1958
imp 1959 89
= 7 902
imp 1961 89
all 1962
imp 1963 89
imp 1964 1306
+ 902 1
= 1966 5
imp 1967 89
all 1968
imp 1969 89
+ 1179 112
= 1971 127
v n16
= 169 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 396
all 1978
all 1979
s 1076
* 1981 5
s 1982
= 239 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 127
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1980 1997
imp 1998 89
imp 1999 89
imp 372 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 1378
imp 2009 89
imp 2010 89
imp 1509 2011
imp 2012 89
imp 2013 89
imp 1972 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1970 2028
imp 2029 89
imp 1965 2030
imp 2031 89
imp 2032 89
imp 1960 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
= 240 59
imp 2039 89
imp 2038 2040
imp 2041 89
imp 2042 89
imp 1372 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 1918 89
all 2052
imp 2053 89
imp 2054 1888
+ 1917 1
= 2056 51
imp 2057 89
all 2058
imp 2059 89
imp 2060 191
imp 2061 89
imp 2055 2062
imp 2063 89
= 7 457
imp 2065 89
all 2066
imp 2067 89
imp 2068 1306
= 1030 5
imp 2070 89
all 2071
imp 2072 89
= 1035 127
imp 1112 1378
imp 2075 89
imp 2076 89
imp 1509 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2073 2094
imp 2095 89
imp 2069 2096
imp 2097 89
imp 2098 89
imp 2064 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
= 112 70
imp 2104 2105
imp 1509 2106
imp 2051 2107
+ 1036 51
+ 2109 935
= 428 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 1947
+ 2110 1
= 2116 51
imp 2117 89
all 2118
imp 2119 89
imp 2120 191
imp 2121 89
imp 2115 2122
imp 2123 89
= 7 935
imp 2125 89
all 2126
imp 2127 89
imp 2128 1306
+ 935 1
= 2130 5
imp 2131 89
all 2132
imp 2133 89
+ 1084 112
= 2135 127
v n17
= 169 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 396
all 2142
all 2143
s 1038
* 2145 5
s 2146
= 239 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 127
= 17 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
imp 2160 89
imp 2144 2161
imp 2162 89
imp 2163 89
imp 372 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1378
imp 2173 89
imp 2174 89
imp 1509 2175
imp 2176 89
imp 2177 89
imp 2136 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2134 2192
imp 2193 89
imp 2129 2194
imp 2195 89
imp 2196 89
imp 2124 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 457 59
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2206 89
imp 1533 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 1933 1734
imp 1249 2216
imp 2215 2217
all 2218
+ 1179 51
+ 2220 1036
= 428 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 2111
+ 2221 1
= 2227 51
imp 2228 89
all 2229
imp 2230 89
imp 2231 191
imp 2232 89
imp 2226 2233
imp 2234 89
= 7 1036
imp 2236 89
all 2237
imp 2238 89
imp 2239 1306
+ 1036 1
= 2241 5
imp 2242 89
all 2243
imp 2244 89
+ 1047 112
= 2246 127
v n18
= 169 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 396
all 2253
all 2254
s 1973
* 2256 5
s 2257
= 239 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 127
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
imp 2271 89
imp 2255 2272
imp 2273 89
imp 2274 89
imp 372 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 1378
imp 2284 89
imp 2285 89
imp 1509 2286
imp 2287 89
imp 2288 89
imp 2247 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2245 2303
imp 2304 89
imp 2240 2305
imp 2306 89
imp 2307 89
imp 2235 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 1735
imp 2314 89
imp 2315 89
imp 1832 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2038 1863
imp 1372 2325
imp 2324 2326
all 2327
all 2328
+ 1084 51
+ 2330 494
= 428 2331
imp 2332 89
all 2333
imp 2334 89
+ 2220 457
= 428 2336
imp 2335 2337
+ 2331 1
= 2339 51
imp 2340 89
all 2341
imp 2342 89
imp 2343 191
imp 2344 89
imp 2338 2345
imp 2346 89
imp 2347 1728
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 1735
imp 2353 89
imp 2354 89
imp 1249 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
+ 2109 240
= 428 2364
imp 2365 89
all 2366
imp 2367 89
+ 1945 127
= 428 2369
imp 2368 2370
+ 2364 1
= 2372 51
imp 2373 89
all 2374
imp 2375 89
imp 2376 191
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 1857
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 1863
imp 1770 2386
imp 2363 2387
all 2388
all 2389
all 2390
+ 127 51
hyp
spec 1870 2392 2393
spec 2391 112 2394
spec 2329 17 2395
spec 2219 5 2396
spec 2108 1 2397
mp 1944 2398 2393
mp 1770 2399 2393
imp 1894 89
all 2401
imp 2402 89
+ 51 1456
+ 2392 112
= 2404 2405
imp 2403 2406
+ 1893 1
= 2408 51
imp 2409 89
all 2410
imp 2411 89
= 1456 0
imp 2412 2413
imp 2414 89
imp 2407 2415
imp 2416 89
s 1451
+ 2418 1
= 2419 127
imp 2420 89
all 2421
imp 2422 89
imp 2423 191
= 128 1451
imp 2425 89
all 2426
imp 2427 89
= 1474 1651
+ 1047 1084
= 169 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 396
all 2435
all 2436
+ 1179 1036
s 2438
* 2439 5
s 2440
= 1046 2441
imp 2442 89
all 2443
imp 2444 89
* 1 2441
+ 2446 240
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2445 2452
imp 2453 89
imp 2454 89
imp 2437 2455
imp 2456 89
imp 2457 89
imp 372 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 1533 1272
imp 2467 89
imp 2468 89
imp 2466 2469
imp 2470 89
imp 2471 89
imp 2429 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2428 2486
imp 2487 89
imp 2424 2488
imp 2489 89
imp 2490 89
imp 2417 2491
imp 2492 89
spec 1907 1456 2393
imp 1894 1904
= 8 1887
= 25 1917
imp 2497 89
all 2498
imp 2499 89
imp 2500 2496
= 2056 17
imp 2502 89
all 2503
imp 2504 89
imp 2505 191
imp 2506 89
imp 2501 2507
imp 2508 89
imp 2496 2509
all 2510
spec 1884 2405 2393
spec 2511 51 2512
spec 2495 1456 2513
+ 51 1451
= 2515 1
+ 112 127
+ 51 2517
= 1 1893
= 1893 1
+ 51 127
+ 2521 112
+ 51 240
+ 2523 127
= 2524 1
= 2515 428
+ 1 240
= 1791 2527
spec 15 127 2393
spec 2528 112 2529
refl 2404
law 2531
subst 2526 1456 2517 2530 2532
+ 2523 1
+ 51 1791
= 2534 2535
+ 51 5
+ 2537 1
+ 51 8
= 2538 2539
all 2540
spec 23 51 2393
spec 2541 127 2542
spec 2536 112 2543
subst 2525 2404 2518 2533 2544
+ 1 127
= 1893 2546
spec 2528 51 2529
refl 2405
law 2549
subst 2547 2392 2521 2548 2550
subst 2520 2522 2518 2545 2551
subst 2519 2405 2518 2552 2550
subst 2516 2518 2405 2553 2533
mp 2406 2514 2554
mp 2417 2393 2555
mp 2490 2556 2393
intro 2557
mp 2493 2494 2558
intro 2559
mp 1909 2400 2560
intro 2561
intro 2562
intro 2563
gen 2564
gen 2565
gen 2566
gen 2567
gen 2568
intro 2569
imp 1444 89
all 2571
= 25 240
imp 2573 89
all 2574
imp 2575 89
imp 2576 669
= 1791 17
imp 2578 89
all 2579
imp 2580 89
imp 2581 191
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
spec 1880 17 2393
spec 2588 5 2589
= 128 240
imp 2591 89
all 2592
imp 2593 89
imp 2594 1308
= 1791 127
imp 2596 89
all 2597
imp 2598 89
imp 2599 191
imp 2600 89
imp 2595 2601
imp 2602 89
= 25 18
= 13 42
= 5 17
imp 2605 2606
spec 46 1 2393
spec 45 5 2608
spec 2607 17 2609
= 135 1
= 1 1573
refl 18
law 2613
subst 2612 18 112 2393 2614
mp 1440 2393 2393
intro 2616
intro 2617
mp 1443 2393 2618
intro 2619
dne 2620
spec 1309 5 2393
mp 1434 2622 2393
intro 2623
mp 1311 2621 2624
subst 2611 112 18 2615 2625
mp 2604 2610 2626
subst 2603 1 5 2627 2393
mp 1439 2393 2628
intro 2629
gen 2630
mp 2572 2590 2631
intro 2632
dne 2633
intro 2634
gen 2635
gen 2636
gen 2637
mp 1885 2570 2638
intro 2639
imp 635 627
spec 206 5 2393
spec 2641 1 2642
mp 200 2643 2393
imp 2572 89
spec 2571 1 2393
intro 2393
mp 1872 2393 2647
mp 117 2393 2393
intro 2649
dne 2650
intro 2651
mp 1873 2648 2652
intro 2653
mp 1876 2646 2654
intro 2655
mp 2645 2393 2656
intro 2657
gen 2658
mp 203 2644 2659
intro 2660
dne 2661
mp 1879 2393 2662
intro 2663
+ 1 0
= 2665 5
imp 204 2666
= 0 0
imp 108 2668
imp 2669 89
imp 2667 2670
imp 2671 89
spec 1877 0 2393
+ 5 0
= 2674 1
spec 214 1 2393
spec 213 5 2676
mp 204 2677 2393
mp 108 2678 2393
add0 1
law 2680
subst 2675 1 5 2679 2681
intro 2682
mp 2667 2393 2683
refl 0
law 2685
intro 2686
mp 2669 2684 2687
intro 2688
mp 2672 2673 2689
intro 2690
mp 1879 2393 2691
intro 2692
mp 200 2664 2693
intro 2694
dne 2695
gen 2696
gen 2697
mp 1881 2640 2698
intro 2699
= 112 69
= 127 657
= 240 1
* 127 112
= 64 2704
= 1 17
+ 458 1
= 2707 1224
imp 2708 89
all 2709
imp 2710 89
+ 1229 457
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 1221 2720
imp 2721 89
imp 2722 89
imp 372 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
= 400 1189
imp 2732 89
all 2733
imp 2734 89
+ 1194 112
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 2743 89
imp 1186 2744
imp 2745 89
imp 2746 89
imp 372 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 17 1
imp 2755 2756
imp 1214 2757
= 400 1323
imp 2759 89
all 2760
imp 2761 89
+ 1328 112
= 17 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 2770 89
imp 1320 2771
imp 2772 89
imp 2773 89
imp 372 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 104
imp 1533 2783
all 2784
spec 567 240 2393
spec 2785 5 2786
spec 2758 112 2787
mp 1249 2788 2393
mp 2731 2789 2393
refl 5
law 2791
subst 2706 5 112 2790 2792
* 127 1
= 2794 2704
= 1 5
= 112 0
imp 1671 2797
* 59 494
= 2799 17
imp 2800 89
imp 1146 2801
imp 2802 89
imp 2803 89
imp 1703 2804
imp 2805 89
imp 2806 89
imp 1509 2807
imp 2808 89
imp 2809 89
imp 1679 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 1677 2824
imp 2825 89
imp 2798 2826
imp 2827 89
imp 2828 89
imp 1667 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
+ 935 902
= 428 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 1652
+ 2835 1
= 2841 51
imp 2842 89
all 2843
imp 2844 89
imp 2845 191
imp 2846 89
imp 2840 2847
imp 2848 89
imp 1964 1472
imp 2008 1539
imp 2851 89
imp 2852 89
imp 1509 2853
imp 2854 89
imp 2855 89
imp 1972 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 1970 2870
imp 2871 89
imp 2850 2872
imp 2873 89
imp 2874 89
imp 2849 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2849 2033
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 104
imp 2880 2886
+ 1036 935
= 428 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 2836
+ 2888 1
= 2894 51
imp 2895 89
all 2896
imp 2897 89
imp 2898 191
imp 2899 89
imp 2893 2900
imp 2901 89
imp 2128 1472
imp 2172 1539
imp 2904 89
imp 2905 89
imp 1509 2906
imp 2907 89
imp 2908 89
imp 2136 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2134 2923
imp 2924 89
imp 2903 2925
imp 2926 89
imp 2927 89
imp 2902 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2902 2197
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 104
imp 2933 2939
all 2940
+ 1179 127
= 428 2942
imp 2943 89
all 2944
imp 2945 89
= 428 1678
imp 2946 2947
+ 2942 1
= 2949 51
imp 2950 89
all 2951
imp 2952 89
imp 2953 191
imp 2954 89
imp 2948 2955
imp 2956 89
imp 2957 1564
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2957 1639
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 104
imp 2962 2968
all 2969
all 2970
spec 1649 457 2393
spec 2971 240 2972
spec 2941 1 2973
spec 2887 17 2974
mp 1733 2975 2393
mp 2834 2976 2393
refl 1
law 2978
subst 2796 1 17 2977 2979
refl 657
law 2981
subst 2795 17 1 2980 2982
subst 2705 112 5 2793 2983
subst 2703 59 657 2984 2393
intro 2985
mp 1734 2393 2393
intro 2987
intro 2988
mp 1736 2393 2989
intro 2990
dne 2991
mp 1734 2986 2992
intro 2993
mp 1733 2393 2393
intro 2995
intro 2996
mp 1736 2393 2997
intro 2998
dne 2999
mp 1733 2994 3000
intro 3001
mp 1737 2393 2393
intro 3003
intro 3004
mp 1739 2393 3005
intro 3006
dne 3007
mp 1737 3002 3008
intro 3009
mp 1249 2393 2393
intro 3011
intro 3012
mp 1739 2393 3013
intro 3014
dne 3015
mp 1249 3010 3016
intro 3017
mp 1740 3018 2393
mp 2702 2393 3019
intro 3020
gen 3021
mp 1742 2393 3022
intro 3023
dne 3024
mp 2701 2393 3025
intro 3026
gen 3027
mp 1745 2393 3028
intro 3029
dne 3030
intro 3031
intro 3032
intro 3033
gen 3034
gen 3035
gen 3036
gen 3037
gen 3038
mp 1871 2700 3039
intro 3040
imp 800 2797
= 1796 240
= 1046 1224
imp 3044 89
all 3045
imp 3046 89
+ 1229 240
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 1221 3056
imp 3057 89
imp 3058 89
imp 372 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 1832 2804
imp 3068 89
imp 3069 89
imp 3067 3070
imp 3071 89
imp 3072 89
imp 3043 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 2581 3087
imp 3088 89
imp 3042 3089
imp 3090 89
imp 800 191
imp 1832 1272
imp 3093 89
imp 3094 89
imp 3067 3095
imp 3096 89
imp 3097 89
imp 3043 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 2581 3112
imp 3113 89
imp 3092 3114
imp 3115 89
= 112 1
imp 3116 3117
imp 3091 3118
= 400 457
imp 3120 89
all 3121
imp 3122 89
imp 3123 1306
= 1030 112
imp 3125 89
all 3126
imp 3127 89
= 1035 457
imp 1214 2077
imp 3130 89
imp 3131 89
imp 3129 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3128 3146
imp 3147 89
imp 3124 3148
imp 3149 89
imp 3123 191
imp 1112 1272
imp 3152 89
imp 3153 89
imp 1214 3154
imp 3155 89
imp 3156 89
imp 3129 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3128 3171
imp 3172 89
imp 3151 3173
imp 3174 89
imp 3175 104
imp 3150 3176
all 3177
spec 1432 1 2393
spec 1431 112 3179
spec 3178 17 3180
spec 3119 5 3181
mp 1563 3182 2393
imp 1789 1472
imp 1832 1539
imp 3185 89
imp 3186 89
imp 1509 3187
imp 3188 89
imp 3189 89
imp 1797 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 1795 3204
imp 3205 89
imp 3184 3206
imp 3207 89
imp 3208 89
imp 1785 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 1657 89
all 3215
imp 3216 89
imp 3217 1772
+ 1656 1
= 3219 51
imp 3220 89
all 3221
imp 3222 89
imp 3223 191
imp 3224 89
imp 3218 3225
imp 3226 89
imp 2068 2797
imp 1112 2804
imp 3229 89
imp 3230 89
imp 1509 3231
imp 3232 89
imp 3233 89
imp 2074 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 2073 3248
imp 3249 89
imp 3228 3250
imp 3251 89
imp 3252 89
imp 3227 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 1785 3208
imp 3258 3259
imp 1671 1472
imp 1703 1539
imp 3262 89
imp 3263 89
imp 1509 3264
imp 3265 89
imp 3266 89
imp 1679 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 1677 3281
imp 3282 89
imp 3261 3283
imp 3284 89
imp 3285 89
imp 1667 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3227 2098
imp 3291 3292
all 3293
+ 935 127
= 428 3295
imp 3296 89
all 3297
imp 3298 89
= 428 1796
imp 3299 3300
+ 3295 1
= 3302 51
imp 3303 89
all 3304
imp 3305 89
imp 3306 191
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 1564
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3300 89
all 3316
imp 3317 89
+ 494 17
= 428 3319
imp 3318 3320
+ 1796 1
= 3322 51
imp 3323 89
all 3324
imp 3325 89
imp 3326 191
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 1607
imp 3315 3331
all 3332
all 3333
spec 1612 127 2393
spec 3334 112 3335
spec 3294 5 3336
spec 3260 1 3337
mp 3214 3338 2393
mp 1467 3339 2393
mp 1638 3183 3340
intro 3341
mp 1563 2393 2393
intro 3343
intro 3344
mp 1565 2393 3345
intro 3346
dne 3347
mp 1563 3342 3348
intro 3349
mp 1467 2393 2393
intro 3351
intro 3352
mp 1565 2393 3353
intro 3354
dne 3355
mp 1467 3350 3356
intro 3357
mp 1566 3358 2393
mp 37 2393 3359
intro 3360
gen 3361
mp 1568 2393 3362
intro 3363
dne 3364
intro 3365
intro 3366
gen 3367
gen 3368
gen 3369
gen 3370
mp 1650 3041 3371
intro 3372
= 169 127
imp 3374 89
all 3375
imp 3376 89
imp 3377 1472
= 128 17
imp 3379 89
all 3380
imp 3381 89
= 1474 240
imp 3067 1542
imp 3384 89
imp 3385 89
imp 3383 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3382 3400
imp 3401 89
imp 3378 3402
imp 3403 89
imp 1789 2797
imp 1509 3070
imp 3406 89
imp 3407 89
imp 1797 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 1795 3422
imp 3423 89
imp 3405 3424
imp 3425 89
= 2537 1456
imp 1455 3427
imp 1463 1306
imp 3429 89
imp 3428 3430
imp 3431 89
= 2537 1451
imp 1775 3433
imp 1781 1306
imp 3435 89
imp 3434 3436
imp 3437 89
imp 1785 104
imp 3438 3439
= 2537 1771
imp 3217 3441
imp 3223 1306
imp 3443 89
imp 3442 3444
imp 3445 89
imp 3227 104
imp 3446 3447
all 3448
= 113 1651
imp 3450 89
all 3451
imp 3452 89
= 18 1656
imp 3453 3454
= 1659 112
imp 3456 89
all 3457
imp 3458 89
imp 3459 1306
imp 3460 89
imp 3455 3461
imp 3462 89
= 25 1656
imp 3453 3464
imp 3459 191
imp 3466 89
imp 3465 3467
imp 3468 89
imp 3469 104
imp 3463 3470
all 3471
all 3472
spec 1449 1456 2393
spec 3473 51 3474
spec 3449 1 3475
spec 3440 5 3476
mp 1467 3477 2393
mp 3432 3478 2393
subst 3426 1 5 3479 2393
intro 3480
mp 1563 3481 3348
intro 3482
mp 1467 3483 3356
intro 3484
mp 1566 3485 2393
mp 3404 2393 3486
intro 3487
gen 3488
mp 1568 2393 3489
intro 3490
dne 3491
intro 3492
intro 3493
gen 3494
gen 3495
gen 3496
gen 3497
mp 1613 3373 3498
intro 3499
imp 132 89
= 18 25
+ 1 112
= 3503 13
= 112 5
imp 3504 3505
all 3506
spec 46 5 2393
spec 3507 1 3508
spec 44 17 3509
= 1573 1
= 1 135
imp 1795 89
= 8 240
imp 3514 89
all 3515
imp 3516 89
imp 3513 3517
spec 206 112 2393
spec 3518 17 3519
mp 3501 3520 2393
mp 1311 2621 3521
refl 25
law 3523
subst 3512 25 112 3522 3524
mp 1435 2393 2393
intro 3526
intro 3527
mp 1438 2393 3528
intro 3529
dne 3530
mp 1311 3531 3521
subst 3511 112 25 3525 3532
mp 3502 3510 3533
mp 104 2393 3534
intro 3535
mp 1441 2393 2393
intro 3537
intro 3538
mp 1443 2393 3539
intro 3540
dne 3541
mp 132 3542 2393
subst 2796 1 0 3543 2979
mp 1436 2393 2393
intro 3545
intro 3546
mp 1438 2393 3547
intro 3548
dne 3549
mp 132 3550 2393
subst 2756 0 1 3544 3551
mp 104 2393 3552
intro 3553
mp 3501 3536 3554
intro 3555
dne 3556
intro 3557
intro 3558
gen 3559
gen 3560
gen 3561
gen 3562
mp 1450 3500 3563
intro 3564
imp 1305 89
= 1046 5
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3571 3517
spec 571 112 2393
spec 3572 17 3573
mp 3566 3574 2393
= 400 1224
imp 3576 89
all 3577
imp 3578 89
+ 1229 112
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3587 89
imp 1221 3588
imp 3589 89
imp 3590 89
imp 372 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
spec 1017 127 2393
= 112 17
= 127 112
imp 1146 89
all 3605
spec 1017 17 2393
= 240 127
= 69 193
imp 3609 89
all 3610
= 59 0
imp 3612 89
spec 198 59 2393
= 0 59
= 0 1
imp 3616 89
imp 592 3617
spec 189 0 2393
spec 3618 59 3619
= 428 148
imp 3621 89
all 3622
imp 3623 89
imp 592 3624
imp 782 3625
spec 599 5 2393
spec 3626 1 3627
imp 2782 592
spec 1020 457 2393
spec 3629 5 3630
mp 1372 3631 2393
mp 588 3628 3632
= 400 1484
imp 3634 89
all 3635
imp 3636 89
+ 1489 112
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
imp 3645 89
imp 1482 3646
imp 3647 89
imp 3648 89
imp 372 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 592
spec 1020 112 2393
spec 3658 1 3659
mp 1146 3660 2393
mp 592 3633 3661
mp 596 3620 3662
= 1 69
refl 59
law 3665
subst 3664 59 0 2393 3666
mp 3615 3663 3667
intro 3668
mp 3613 3614 3669
= 457 240
* 457 193
* 240 193
= 3672 3673
* 494 193
= 3675 3672
= 494 457
imp 3676 3677
* 902 193
= 3679 221
= 902 5
imp 3680 3681
all 3682
spec 229 457 2393
spec 3683 240 3684
spec 3678 1 3685
* 494 1
* 457 1
= 3687 3688
* 494 657
= 3690 1
* 69 457
* 240 69
* 657 494
= 3694 1
= 127 1
* 69 240
* 657 457
= 3698 1
* 17 240
* 5 3700
* 457 657
= 1 3702
= 3702 1
* 5 17
* 240 3705
* 17 112
* 457 3707
= 3708 1
* 240 17
* 5 3710
* 457 112
* 17 3712
= 3713 70
* 1 457
= 3688 3715
spec 66 240 2393
spec 3716 17 3717
refl 3711
law 3719
subst 3714 3710 3700 3718 3720
* 5 240
* 3722 17
* 17 457
* 3724 1
* 17 3688
= 3725 3726
* 148 1
* 112 59
= 3728 3729
all 3730
spec 86 5 2393
spec 3731 240 3732
spec 3727 17 3733
* 240 5
* 3735 17
* 457 17
* 3737 112
* 1 112
= 3738 3739
spec 3716 5 3717
refl 3736
law 3742
subst 3740 3735 3722 3741 3743
= 1 3738
* 3737 1
* 457 70
= 3746 3747
* 494 5
* 3749 1
* 494 59
= 3750 3751
all 3752
spec 86 240 2393
spec 3753 5 3754
spec 3748 17 3755
subst 3745 3736 3706 3756 3743
subst 3709 3736 3723 3744 3757
subst 3709 3723 3711 3734 3758
subst 3709 3711 3701 3721 3759
= 3702 3688
= 601 3739
spec 66 17 2393
spec 3762 5 3763
refl 3693
law 3765
subst 3761 69 3705 3764 3766
subst 3704 3706 3701 3760 3767
subst 3703 3693 3701 3768 3766
* 3705 240
* 3707 1
* 17 601
= 3771 3772
spec 3731 17 3732
spec 3773 240 3774
= 3698 3715
refl 3697
law 3777
subst 3776 69 3705 3764 3778
subst 3699 3770 3701 3775 3779
subst 3699 3701 3693 3769 3780
= 1 3698
= 239 1484
imp 3783 89
all 3784
imp 3785 89
+ 1489 127
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 89
imp 1482 3795
imp 3796 89
imp 3797 89
imp 372 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
= 2707 1807
imp 3807 89
all 3808
imp 3809 89
+ 1812 457
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
imp 3818 89
imp 1804 3819
imp 3820 89
imp 3821 89
imp 372 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
+ 494 127
= 3831 902
+ 1187 1
= 3833 902
imp 3834 89
all 3835
imp 3836 89
= 240 0
imp 3837 3838
= 1966 935
imp 3840 89
all 3841
imp 3842 89
= 1971 1084
= 1046 2147
imp 3845 89
all 3846
imp 3847 89
+ 2152 240
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
imp 2144 3857
imp 3858 89
imp 3859 89
imp 372 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
* 59 935
= 3869 17
imp 3870 89
imp 1146 3871
imp 3872 89
imp 3873 89
imp 2008 3874
imp 3875 89
imp 3876 89
imp 3868 3877
imp 3878 89
imp 3879 89
imp 3844 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3843 3894
imp 3895 89
imp 3839 3896
imp 3897 89
+ 1321 1
= 3899 935
imp 3900 89
all 3901
imp 3902 89
= 457 0
imp 3903 3904
= 2130 1036
imp 3906 89
all 3907
imp 3908 89
= 2135 1047
= 1046 2258
imp 3911 89
all 3912
imp 3913 89
+ 2263 240
= 17 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 89
imp 2255 3923
imp 3924 89
imp 3925 89
imp 372 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
* 59 1036
= 3935 17
imp 3936 89
imp 1146 3937
imp 3938 89
imp 3939 89
imp 2172 3940
imp 3941 89
imp 3942 89
imp 3934 3943
imp 3944 89
imp 3945 89
imp 3910 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3909 3960
imp 3961 89
imp 3905 3962
imp 3963 89
+ 902 240
= 3965 935
= 1023 1087
imp 3967 89
all 3968
imp 3969 89
+ 1092 494
= 17 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3970 3976
imp 3977 89
imp 3978 89
imp 1083 3979
imp 3980 89
imp 3981 89
imp 372 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
* 601 457
= 3991 127
imp 3599 3992
imp 3830 3993
imp 3990 3994
imp 3966 3995
imp 3964 3996
+ 1805 1
= 3998 1036
imp 3999 89
all 4000
imp 4001 89
= 494 0
imp 4002 4003
= 2241 1179
imp 4005 89
all 4006
imp 4007 89
= 2246 1076
v n19
= 169 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 396
all 4015
all 4016
s 2137
* 4018 5
s 4019
= 1046 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 240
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
imp 372 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
* 59 1179
= 4046 17
imp 4047 89
imp 1146 4048
imp 4049 89
imp 4050 89
imp 2283 4051
imp 4052 89
imp 4053 89
imp 4045 4054
imp 4055 89
imp 4056 89
imp 4009 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4008 4071
imp 4072 89
imp 4004 4073
imp 4074 89
+ 935 457
= 4076 1036
+ 1222 1
= 4078 1050
imp 4079 89
all 4080
imp 4081 89
+ 1055 902
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 4090 89
imp 1045 4091
imp 4092 89
imp 4093 89
imp 372 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
= 2799 240
imp 2755 4103
imp 1112 4104
imp 4102 4105
imp 4077 4106
imp 4075 4107
all 4108
+ 1085 1
= 4110 1179
imp 4111 89
all 4112
imp 4113 89
= 902 0
imp 4114 4115
+ 1179 1
= 4117 1084
imp 4118 89
all 4119
imp 4120 89
+ 1076 112
= 4122 1038
v n20
= 169 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 396
all 4129
all 4130
s 2248
* 4132 5
s 4133
= 1046 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 240
= 17 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
imp 4147 89
imp 4131 4148
imp 4149 89
imp 4150 89
imp 372 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
= 239 4020
imp 4160 89
all 4161
imp 4162 89
+ 4025 127
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 4171 89
imp 4017 4172
imp 4173 89
imp 4174 89
imp 372 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
* 59 1084
= 4184 17
imp 4185 89
imp 1146 4186
imp 4187 89
imp 4188 89
imp 4183 4189
imp 4190 89
imp 4191 89
imp 4159 4192
imp 4193 89
imp 4194 89
imp 4123 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4121 4209
imp 4210 89
imp 4116 4211
imp 4212 89
+ 1036 494
= 4214 1179
= 1046 1983
imp 4216 89
all 4217
imp 4218 89
+ 1988 240
= 17 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 89
imp 1980 4228
imp 4229 89
imp 4230 89
imp 372 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 2782 1148
imp 1703 4240
imp 4239 4241
imp 4215 4242
imp 4213 4243
all 4244
all 4245
+ 1048 1
= 4247 1084
imp 4248 89
all 4249
imp 4250 89
= 935 0
imp 4251 4252
+ 1084 1
= 4254 1047
imp 4255 89
all 4256
imp 4257 89
+ 1038 112
= 4259 1973
v n21
= 169 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 396
all 4266
all 4267
s 4010
* 4269 5
s 4270
= 1046 4271
imp 4272 89
all 4273
imp 4274 89
* 1 4271
+ 4276 240
= 17 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4275 4282
imp 4283 89
imp 4284 89
imp 4268 4285
imp 4286 89
imp 4287 89
imp 372 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
= 239 4134
imp 4297 89
all 4298
imp 4299 89
+ 4139 127
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4300 4306
imp 4307 89
imp 4308 89
imp 4131 4309
imp 4310 89
imp 4311 89
imp 372 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
* 59 1047
= 4321 17
imp 4322 89
imp 1146 4323
imp 4324 89
imp 4325 89
imp 4320 4326
imp 4327 89
imp 4328 89
imp 4296 4329
imp 4330 89
imp 4331 89
imp 4260 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4258 4346
imp 4347 89
imp 4253 4348
imp 4349 89
imp 1146 3870
imp 2008 4351
imp 3868 4352
imp 3844 4353
imp 4350 4354
all 4355
all 4356
all 4357
+ 1981 1
= 4359 1047
imp 4360 89
all 4361
imp 4362 89
imp 4363 1028
+ 1047 1
= 4365 1076
imp 4366 89
all 4367
imp 4368 89
+ 1973 112
= 4370 2137
v n22
= 169 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 396
all 4377
all 4378
s 4124
* 4380 5
s 4381
= 1046 4382
imp 4383 89
all 4384
imp 4385 89
* 1 4382
+ 4387 240
= 17 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4386 4393
imp 4394 89
imp 4395 89
imp 4379 4396
imp 4397 89
imp 4398 89
imp 372 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
= 239 4271
imp 4408 89
all 4409
imp 4410 89
+ 4276 127
= 17 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
imp 4419 89
imp 4268 4420
imp 4421 89
imp 4422 89
imp 372 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 1152
imp 4432 89
imp 4433 89
imp 4407 4434
imp 4435 89
imp 4436 89
imp 4371 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4369 4451
imp 4452 89
imp 4364 4453
imp 4454 89
imp 2172 1252
imp 3934 4456
imp 3910 4457
imp 4455 4458
all 4459
all 4460
all 4461
all 4462
+ 2145 1
= 4464 457
imp 4465 89
all 4466
imp 4467 89
imp 4468 1028
= 1030 1038
imp 4470 89
all 4471
imp 4472 89
= 1035 2248
v n23
= 169 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 396
all 4480
all 4481
s 4261
* 4483 5
s 4484
= 1046 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 240
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 89
imp 4482 4499
imp 4500 89
imp 4501 89
imp 372 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 1155
imp 4511 89
imp 4512 89
imp 4474 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4473 4527
imp 4528 89
imp 4469 4529
imp 4530 89
= 1177 1076
imp 4045 1253
imp 4532 4533
imp 4531 4534
all 4535
all 4536
all 4537
all 4538
all 4539
spec 1262 902 2393
spec 4540 494 4541
spec 4463 240 4542
spec 4358 127 4543
spec 4246 112 4544
spec 4109 17 4545
spec 3997 5 4546
mp 3898 4547 2393
mp 3832 4548 2393
mp 3830 4549 2393
mp 1348 4550 2393
mp 3806 4551 2393
subst 3782 3697 112 4552 3778
subst 3696 3697 3693 3781 4553
imp 3837 3904
imp 2008 3940
imp 4556 89
imp 4557 89
imp 3868 4558
imp 4559 89
imp 4560 89
imp 3844 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 3843 4575
imp 4576 89
imp 4555 4577
imp 4578 89
imp 3903 4003
imp 2172 4051
imp 4581 89
imp 4582 89
imp 3934 4583
imp 4584 89
imp 4585 89
imp 3910 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 3909 4600
imp 4601 89
imp 4580 4602
imp 4603 89
* 601 494
= 4605 127
imp 3599 4606
imp 3830 4607
imp 3990 4608
imp 3966 4609
imp 4604 4610
imp 4002 4115
imp 2283 4189
imp 4613 89
imp 4614 89
imp 4045 4615
imp 4616 89
imp 4617 89
imp 4009 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4008 4632
imp 4633 89
imp 4612 4634
imp 4635 89
= 1147 240
imp 2755 4637
imp 1112 4638
imp 4102 4639
imp 4077 4640
imp 4636 4641
all 4642
imp 4114 4252
imp 4183 4326
imp 4645 89
imp 4646 89
imp 4159 4647
imp 4648 89
imp 4649 89
imp 4123 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4121 4664
imp 4665 89
imp 4644 4666
imp 4667 89
imp 2782 3870
imp 1703 4669
imp 4239 4670
imp 4215 4671
imp 4668 4672
all 4673
all 4674
= 1036 0
imp 4251 4676
* 59 1076
= 4678 17
imp 4679 89
imp 1146 4680
imp 4681 89
imp 4682 89
imp 4320 4683
imp 4684 89
imp 4685 89
imp 4296 4686
imp 4687 89
imp 4688 89
imp 4260 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4258 4703
imp 4704 89
imp 4677 4705
imp 4706 89
imp 1146 3936
imp 2008 4708
imp 3868 4709
imp 3844 4710
imp 4707 4711
all 4712
all 4713
all 4714
spec 4463 457 4542
spec 4715 127 4716
spec 4675 112 4717
spec 4643 17 4718
spec 4611 5 4719
mp 4579 4720 2393
mp 3832 4721 2393
mp 3830 4722 2393
mp 1348 4723 2393
mp 3806 4724 2393
subst 3695 112 3693 4554 4725
* 5 3724
= 1 3694
* 3705 457
spec 3773 457 3774
* 1 494
= 3694 4731
refl 3692
law 4733
subst 4732 69 3705 3764 4734
subst 3695 4729 4727 4730 4735
subst 4728 3692 4727 4736 4734
* 457 3705
* 494 3707
= 4739 1
* 5 3737
* 494 112
* 17 4742
= 4743 70
= 3687 4731
spec 66 457 2393
spec 4745 17 4746
refl 4741
law 4748
subst 4744 3737 3724 4747 4749
* 5 457
* 4751 17
* 17 494
* 4753 1
* 17 3687
= 4754 4755
spec 3731 457 3732
spec 4756 17 4757
* 457 5
* 4759 17
* 494 17
* 4761 112
= 4762 3739
spec 4745 5 4746
refl 4760
law 4765
subst 4763 4759 4751 4764 4766
= 1 4762
* 4761 1
* 494 70
= 4769 4770
* 902 5
* 4772 1
* 902 59
= 4773 4774
all 4775
spec 86 457 2393
spec 4776 5 4777
spec 4771 17 4778
subst 4768 4760 4738 4779 4766
subst 4740 4760 4752 4767 4780
subst 4740 4752 4741 4758 4781
subst 4740 4741 4727 4750 4782
= 3690 3687
* 457 69
refl 4785
law 4786
subst 4784 69 3705 3764 4787
subst 3691 4738 4727 4783 4788
subst 3691 4727 3692 4737 4789
subst 3691 3692 3693 4726 4790
subst 3689 69 193 2393 4791
mp 3674 3686 4792
mp 3671 2393 4793
intro 4794
gen 4795
mp 3611 3670 4796
intro 4797
dne 4798
mp 3608 2393 4799
intro 4800
gen 4801
mp 3606 3607 4802
intro 4803
dne 4804
mp 3604 2393 4805
intro 4806
gen 4807
mp 3601 3602 4808
intro 4809
dne 4810
mp 3603 2393 4811
intro 4812
gen 4813
mp 3601 3602 4814
intro 4815
dne 4816
mp 37 2393 4817
intro 4818
gen 4819
mp 1310 3575 4820
intro 4821
dne 4822
mp 104 2393 4823
intro 4824
= 1046 127
imp 4826 89
all 4827
imp 4828 89
imp 4829 191
= 1474 902
= 1046 1807
imp 4832 89
all 4833
imp 4834 89
+ 1812 240
= 17 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
imp 1804 4844
imp 4845 89
imp 4846 89
imp 372 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 2469
imp 4856 89
imp 4857 89
imp 4831 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 2594 4872
imp 4873 89
imp 4830 4874
imp 4875 89
imp 4876 191
imp 4829 4877
= 2707 17
imp 4879 89
all 4880
imp 4881 89
imp 4882 191
= 25 457
imp 4884 89
all 4885
imp 4886 89
= 1177 935
= 1046 1087
imp 4889 89
all 4890
imp 4891 89
+ 1092 240
= 17 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4892 4898
imp 4899 89
imp 4900 89
imp 1083 4901
imp 4902 89
imp 4903 89
imp 372 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 1275
imp 4913 89
imp 4914 89
imp 4888 4915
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
imp 4887 4929
imp 4930 89
imp 4883 4931
imp 4932 89
imp 4933 191
imp 4882 4934
all 4935
spec 1300 112 2393
spec 4936 17 4937
spec 4878 1 4938
mp 1305 4939 2393
mp 1427 4940 2393
subst 2796 1 0 4941 2979
spec 4878 5 4938
mp 1305 4943 2393
mp 1402 4944 2393
subst 2756 0 1 4942 4945
mp 104 2393 4946
intro 4947
mp 3566 4825 4948
intro 4949
dne 4950
intro 4951
intro 4952
gen 4953
gen 4954
gen 4955
gen 4956
mp 1433 3565 4957
intro 4958
mp 1268 2393 2393
intro 4960
intro 4961
mp 1295 2393 4962
intro 4963
dne 4964
mp 1267 4965 2393
intro 4966
intro 4967
gen 4968
gen 4969
gen 4970
mp 1301 4959 4971
intro 4972
mp 1173 2393 2393
intro 4974
intro 4975
mp 1175 2393 4976
intro 4977
dne 4978
spec 1032 112 2393
mp 1178 4980 2393
intro 4981
mp 1034 4979 4982
= 3697 112
= 3698 127
* 2704 494
= 4986 240
* 240 127
* 4988 902
= 4989 457
* 457 240
* 4991 935
= 4992 1
= 1 494
= 3833 1050
imp 4995 89
all 4996
imp 4997 89
+ 1055 935
= 17 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 5006 89
imp 1045 5007
imp 5008 89
imp 5009 89
imp 372 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
= 3899 1983
imp 5019 89
all 5020
imp 5021 89
+ 1988 1036
= 17 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5022 5028
imp 5029 89
imp 5030 89
imp 1980 5031
imp 5032 89
imp 5033 89
imp 372 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
= 400 1983
imp 5043 89
all 5044
imp 5045 89
+ 1988 112
= 17 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5046 5052
imp 5053 89
imp 5054 89
imp 1980 5055
imp 5056 89
imp 5057 89
imp 372 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
= 494 1
imp 5066 5067
imp 5042 5068
= 400 2147
imp 5070 89
all 5071
imp 5072 89
+ 2152 112
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 89
imp 2144 5082
imp 5083 89
imp 5084 89
imp 372 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 104
imp 2172 5094
all 5095
spec 567 1036 2393
spec 5096 457 5097
spec 5069 17 5098
mp 5018 5099 2393
mp 1075 5100 2393
refl 457
law 5102
subst 4994 457 17 5101 5103
* 1 240
* 5105 935
= 5106 112
= 1 457
= 4078 1087
imp 5109 89
all 5110
imp 5111 89
+ 1092 902
= 17 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 89
imp 1083 5121
imp 5122 89
imp 5123 89
imp 372 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
= 400 1050
imp 5133 89
all 5134
imp 5135 89
+ 1055 112
= 17 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
imp 5144 89
imp 1045 5145
imp 5146 89
imp 5147 89
imp 372 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
= 457 1
imp 5156 5157
imp 5018 5158
imp 5066 104
imp 2008 5160
all 5161
spec 567 935 2393
spec 5162 240 5163
spec 5159 5 5164
mp 5132 5165 2393
mp 1112 5166 2393
refl 240
law 5168
subst 5108 240 5 5167 5169
* 70 935
= 5171 112
= 1 240
= 1023 1323
imp 5174 89
all 5175
imp 5176 89
+ 1328 494
= 17 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
imp 5185 89
imp 1320 5186
imp 5187 89
imp 5188 89
imp 372 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
= 4078 1807
imp 5198 89
all 5199
imp 5200 89
+ 1812 902
= 17 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 5209 89
imp 1804 5210
imp 5211 89
imp 5212 89
imp 372 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 400 1807
imp 5222 89
all 5223
imp 5224 89
+ 1812 112
= 17 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5225 5231
imp 5232 89
imp 5233 89
imp 1804 5234
imp 5235 89
imp 5236 89
imp 372 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 2703
imp 5221 5246
= 400 1087
imp 5248 89
all 5249
imp 5250 89
+ 1092 112
= 17 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5259 89
imp 1083 5260
imp 5261 89
imp 5262 89
imp 372 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 104
imp 1112 5272
all 5273
spec 567 494 2393
spec 5274 127 5275
spec 5247 1 5276
mp 5197 5277 2393
imp 800 396
all 5279
all 5280
* 261 5
s 5282
= 239 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 127
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
imp 5296 89
imp 5281 5297
imp 5298 89
imp 5299 89
imp 372 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
+ 935 494
= 1035 5309
+ 1 902
= 2546 5311
= 127 902
imp 5312 5313
= 2527 13
= 240 5
imp 5315 5316
all 5317
spec 46 112 2393
spec 5318 494 5319
spec 5314 935 5320
+ 1036 127
= 5322 1
+ 1036 902
= 1 5324
refl 5309
law 5326
subst 5325 5309 1036 2393 5327
subst 5323 1036 5309 5328 2393
mp 5310 5321 5329
subst 5308 112 494 5330 2393
mp 2782 5278 5331
refl 127
law 5333
subst 5173 127 1 5332 5334
subst 5172 1 127 5335 2393
subst 5107 5 240 5170 5336
subst 4993 17 457 5104 5337
intro 5338
mp 1148 2393 2393
intro 5340
intro 5341
mp 1150 2393 5342
intro 5343
dne 5344
mp 1148 5339 5345
intro 5346
mp 1146 2393 2393
intro 5348
intro 5349
mp 1150 2393 5350
intro 5351
dne 5352
mp 1146 5347 5353
intro 5354
mp 1151 2393 2393
intro 5356
intro 5357
mp 1153 2393 5358
intro 5359
dne 5360
mp 1151 5355 5361
intro 5362
mp 1112 2393 2393
intro 5364
intro 5365
mp 1153 2393 5366
intro 5367
dne 5368
mp 1112 5363 5369
intro 5370
mp 1154 2393 2393
intro 5372
intro 5373
mp 1156 2393 5374
intro 5375
dne 5376
mp 1154 5371 5377
intro 5378
mp 1075 2393 2393
intro 5380
intro 5381
mp 1156 2393 5382
intro 5383
dne 5384
mp 1075 5379 5385
intro 5386
mp 1157 2393 2393
intro 5388
intro 5389
mp 1159 2393 5390
intro 5391
dne 5392
mp 1157 5387 5393
intro 5394
mp 1037 2393 2393
intro 5396
intro 5397
mp 1159 2393 5398
intro 5399
dne 5400
mp 1037 5395 5401
intro 5402
mp 1160 5403 2393
mp 4990 2393 5404
intro 5405
gen 5406
mp 1162 2393 5407
intro 5408
dne 5409
mp 4987 2393 5410
intro 5411
gen 5412
mp 1165 2393 5413
intro 5414
dne 5415
mp 4985 2393 5416
intro 5417
gen 5418
mp 1168 2393 5419
intro 5420
dne 5421
mp 4984 2393 5422
intro 5423
gen 5424
mp 1171 4983 5425
intro 5426
dne 5427
intro 5428
intro 5429
intro 5430
intro 5431
intro 5432
gen 5433
gen 5434
gen 5435
gen 5436
gen 5437
gen 5438
gen 5439
mp 1263 4973 5440
intro 5441
imp 493 592
all 5443
imp 1020 5444
all 5445
imp 424 592
all 5447
ind 1020
spec 426 1 2393
mp 424 5450 2393
subst 2796 1 51 5451 2979
spec 432 0 2393
subst 592 51 1 5452 5453
intro 5454
gen 5455
mp 5448 5449 5456
= 169 1022
imp 5458 89
all 5459
imp 5460 89
imp 5461 396
all 5462
all 5463
s 241
* 5465 5
s 5466
= 400 5467
imp 5468 89
all 5469
imp 5470 89
* 1 5467
+ 5472 112
= 17 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5471 5478
imp 5479 89
imp 5480 89
imp 5464 5481
imp 5482 89
imp 5483 89
imp 372 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
= 5 266
imp 5493 89
imp 1146 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5492 5499
spec 538 5 2393
spec 5500 1 5501
mp 493 5502 2393
subst 2706 5 529 2393 2792
= 428 261
imp 5505 89
all 5506
imp 5507 89
= 428 238
imp 5509 89
all 5510
imp 5511 89
= 428 246
imp 5513 89
all 5514
imp 5515 89
imp 592 5516
imp 5512 5517
spec 599 168 2393
spec 5518 1 5519
spec 432 17 2393
mp 5508 5520 5521
imp 1146 592
spec 5523 1 2393
mp 528 5524 2393
mp 592 5522 5525
subst 592 529 5 5504 5526
intro 5527
mp 530 2393 2393
intro 5529
intro 5530
mp 532 2393 5531
intro 5532
dne 5533
mp 530 5528 5534
intro 5535
mp 528 2393 2393
intro 5537
intro 5538
mp 532 2393 5539
intro 5540
dne 5541
mp 528 5536 5542
intro 5543
mp 533 5544 2393
mp 588 2393 5545
intro 5546
gen 5547
mp 535 5503 5548
intro 5549
dne 5550
intro 5551
gen 5552
intro 5553
gen 5554
mp 5446 5457 5555
mp 1021 5442 5556
intro 5557
imp 493 89
all 5559
imp 5560 89
imp 1017 5561
all 5562
imp 424 89
all 5564
imp 5565 89
ind 1017
spec 5564 51 2393
mp 584 5568 2393
intro 5569
mp 5566 5567 5570
imp 5492 89
all 5572
imp 5573 89
spec 5572 58 2393
* 241 112
s 5576
+ 5577 1
= 5578 5467
imp 5579 89
all 5580
imp 5581 89
+ 5472 5576
= 17 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 89
imp 5464 5591
imp 5592 89
imp 5593 89
imp 372 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 528 5602
spec 1013 5 2393
spec 5603 1 5604
mp 984 5605 2393
mp 1011 5575 5606
intro 5607
mp 5574 2393 5608
intro 5609
gen 5610
mp 1016 2393 5611
intro 5612
dne 5613
intro 5614
gen 5615
mp 5563 5571 5616
mp 1018 5558 5617
intro 5618
* 241 127
s 5620
+ 5621 1
= 5622 5467
imp 5623 89
all 5624
imp 5625 89
+ 5472 5620
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5626 5632
imp 5633 89
imp 5634 89
imp 5464 5635
imp 5636 89
imp 5637 89
imp 372 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
= 169 1222
imp 5647 89
all 5648
imp 5649 89
imp 5650 396
all 5651
all 5652
* 458 240
s 5654
+ 5655 1
s 458
* 5657 5
s 5658
= 5656 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 5654
= 17 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
imp 5672 89
imp 5653 5673
imp 5674 89
imp 5675 89
imp 372 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
= 7 685
imp 5685 89
all 5686
imp 5687 89
* 1 685
+ 5689 5
= 457 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 307
imp 5650 5698
all 5699
all 5700
imp 5701 89
imp 5672 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
s 1022
* 5710 5
s 5711
= 400 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 112
= 17 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
= 169 1187
imp 5726 89
all 5727
imp 5728 89
imp 815 307
imp 5729 5730
all 5731
all 5732
imp 5733 89
imp 5725 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
* 261 17
= 935 904
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 901 5748
imp 5749 89
imp 5750 307
imp 895 5751
all 5752
all 5753
imp 5754 89
imp 891 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
all 5763
all 5764
spec 927 5 2393
spec 5765 1 5766
spec 925 261 5767
spec 5742 5743 5768
imp 5729 396
all 5770
all 5771
* 1022 457
s 5773
+ 5774 1
= 5775 5712
imp 5776 89
all 5777
imp 5778 89
+ 5717 5773
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
imp 5787 89
imp 5772 5788
imp 5789 89
imp 5790 89
imp 372 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
= 169 1321
imp 5800 89
all 5801
imp 5802 89
imp 5803 396
all 5804
all 5805
* 1222 494
s 5807
+ 5808 1
s 1222
* 5810 5
s 5811
= 5809 5812
imp 5813 89
all 5814
imp 5815 89
* 1 5812
+ 5817 5807
= 17 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5816 5823
imp 5824 89
imp 5825 89
imp 5806 5826
imp 5827 89
imp 5828 89
imp 372 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
= 112 365
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 363 5842
imp 5843 89
= 240 300
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 298 5849
imp 5850 89
= 240 388
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 386 5856
imp 5857 89
imp 5851 5858
imp 5729 5859
all 5860
all 5861
= 112 5780
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5779 5867
imp 5868 89
imp 5869 89
imp 5862 5870
imp 5871 89
imp 5872 89
imp 5844 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
spec 5835 5 2393
spec 5876 1 2393
* 51 112
s 5881
= 357 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 51
= 127 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
= 428 458
imp 5896 89
all 5897
imp 5898 89
= 428 1022
imp 5900 89
all 5901
imp 5902 89
* 51 127
s 5904
= 7 5905
imp 5906 89
all 5907
imp 5908 89
* 1 5905
+ 5910 5
= 240 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
* 51 17
s 5919
= 7 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 5
= 112 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
imp 5918 5933
imp 5903 5934
spec 5700 0 2393
spec 5935 51 5936
spec 432 240 2393
mp 5899 5937 5938
mp 5895 5939 2393
mp 372 2393 5940
= 5 494
imp 5942 89
* 380 240
s 5944
= 379 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 377
= 457 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
+ 380 1
= 5959 1222
imp 5960 89
all 5961
imp 5962 89
s 261
+ 5964 1
= 5965 1187
imp 5966 89
all 5967
imp 5968 89
* 5964 457
s 5970
= 7 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 5
= 494 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
* 5964 127
s 5985
= 7 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 5
= 240 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
imp 5984 5999
imp 5969 6000
imp 911 5697
imp 5803 6002
all 6003
spec 6004 6 2393
spec 6001 58 6005
= 400 5
imp 6007 89
all 6008
imp 6009 89
= 5965 6
imp 6011 89
all 6012
imp 6013 89
imp 6010 6014
spec 175 6 2393
spec 6015 494 6016
mp 1116 6017 2393
mp 5963 6006 6018
= 400 935
imp 6020 89
all 6021
imp 6022 89
* 261 457
s 6024
= 7 6025
imp 6026 89
all 6027
imp 6028 89
* 1 6025
+ 6030 5
= 494 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6029 6036
imp 6037 89
+ 5283 1
= 6039 5971
imp 6040 89
all 6041
imp 6042 89
+ 5976 5282
= 494 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
imp 6038 6051
imp 6023 6052
* 380 494
s 6054
= 379 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 377
= 902 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 911 6068
imp 1218 6069
all 6070
spec 6071 5 2393
spec 6053 1 6072
mp 1116 6073 2393
all 6004
= 169 1805
imp 6076 89
all 6077
imp 6078 89
imp 6079 945
all 6080
all 6081
= 400 1187
imp 6083 89
all 6084
imp 6085 89
imp 348 6038
imp 6086 6087
imp 6082 6088
= 169 1085
imp 6090 89
all 6091
imp 6092 89
* 168 935
s 6094
= 7 6095
imp 6096 89
all 6097
imp 6098 89
* 1 6095
+ 6100 5
= 1036 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
imp 6108 911
imp 6093 6109
all 6110
all 6111
imp 5697 911
imp 5803 6113
imp 6112 6114
all 6115
* 168 1036
s 6117
= 7 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 5
= 1179 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
imp 6131 944
imp 800 6132
all 6133
all 6134
imp 815 944
imp 952 6136
imp 6135 6137
all 6138
all 6139
* 168 1179
s 6141
= 7 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 5
= 1084 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
= 1036 808
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 806 6160
imp 6161 89
imp 6155 6162
imp 800 6163
all 6164
all 6165
= 902 856
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 854 6171
imp 6172 89
imp 6173 6108
imp 952 6174
imp 6166 6175
all 6176
all 6177
all 6178
* 168 1084
s 6180
= 7 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 5
= 1047 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 6194 815
imp 800 6195
all 6196
all 6197
imp 959 6131
imp 952 6199
imp 6198 6200
all 6201
all 6202
all 6203
all 6204
= 1076 937
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 934 6210
imp 6211 89
imp 6212 815
imp 800 6213
all 6214
all 6215
= 1084 808
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 806 6221
imp 6222 89
imp 959 6223
imp 952 6224
imp 6216 6225
all 6226
all 6227
all 6228
all 6229
all 6230
spec 968 240 2393
spec 6231 127 6232
spec 6205 112 6233
spec 6179 17 6234
spec 6140 1022 6235
spec 6116 5 6236
spec 6089 1 6237
mp 6075 6238 2393
mp 5650 6239 2393
mp 307 6240 2393
mp 5697 6074 6241
mp 5958 6019 6242
intro 6243
= 25 902
imp 6245 89
all 6246
imp 6247 89
imp 2756 89
imp 6249 6010
imp 121 6250
spec 210 5 2393
spec 6251 494 6252
= 400 6
imp 6254 89
all 6255
imp 6256 89
imp 6257 121
spec 615 5 2393
spec 6258 494 6259
mp 5650 6260 2393
mp 6248 6253 6261
mp 5943 6262 2393
mp 1116 6244 6263
mp 395 2393 6264
intro 6265
* 6 17
s 6267
+ 6268 1
s 6
* 6270 127
s 6271
= 6269 6272
imp 6273 89
all 6274
imp 6275 89
* 1 6272
+ 6277 6267
= 240 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6276 6283
imp 6284 89
subst 2706 5 494 2393 2792
+ 1189 1
s 1187
* 6288 127
s 6289
= 6287 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 1188
= 240 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
* 1222 112
s 6304
= 7 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 5
= 127 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
= 1023 6305
imp 6319 89
all 6320
imp 6321 89
+ 6310 494
= 127 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6322 6328
imp 6329 89
* 1187 127
s 6331
= 4078 6332
imp 6333 89
all 6334
imp 6335 89
* 1 6332
+ 6337 902
= 240 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6336 6343
imp 6344 89
= 7 6332
imp 6346 89
all 6347
imp 6348 89
+ 6337 5
= 240 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 6357 5067
imp 6345 6358
* 1321 240
s 6360
= 169 6361
imp 6362 89
all 6363
imp 6364 89
* 1 6361
+ 6366 17
= 457 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
= 7 6361
imp 6375 89
all 6376
imp 6377 89
+ 6366 5
= 457 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6378 6384
imp 6385 89
imp 6386 104
imp 6374 6387
all 6388
= 169 6025
imp 6390 89
all 6391
imp 6392 89
+ 6030 17
= 494 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
imp 6038 104
imp 6401 6402
all 6403
all 6404
= 902 329
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 327 6410
imp 6411 89
= 902 341
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 340 6417
imp 6418 89
imp 6419 104
imp 6412 6420
all 6421
all 6422
all 6423
spec 354 112 2393
spec 6424 17 6425
spec 6405 494 6426
spec 6389 457 6427
spec 6359 1 6428
* 1222 240
s 6430
= 1023 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 494
= 457 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
= 4078 1222
imp 6445 89
all 6446
imp 6447 89
= 3833 1187
imp 6449 89
all 6450
imp 6451 89
* 1187 457
s 6453
= 7 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 5
= 494 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 6357
imp 6452 6468
spec 6004 494 2393
spec 6469 457 6470
spec 92 1022 2393
mp 6448 6471 6472
mp 6444 6473 2393
mp 6330 6429 6474
= 169 729
imp 6476 89
all 6477
imp 6478 89
* 1 729
+ 6480 17
= 240 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6479 6486
imp 6487 89
subst 6488 5 494 2393 2393
mp 6318 6475 6489
subst 6303 457 1 6490 2393
subst 6285 494 5 6286 6491
mp 395 2393 6492
intro 6493
mp 5943 6266 6494
intro 6495
dne 6496
intro 6497
intro 6498
gen 6499
gen 6500
mp 5653 2393 6501
mp 5672 6502 2393
intro 6503
mp 5675 5941 6504
intro 6505
mp 5678 5880 6506
intro 6507
mp 5878 5879 6508
intro 6509
intro 6510
mp 5701 2393 2393
intro 6512
intro 6513
mp 5703 2393 6514
intro 6515
dne 6516
mp 5701 6511 6517
intro 6518
mp 5672 2393 2393
intro 6520
intro 6521
mp 5703 2393 6522
intro 6523
dne 6524
mp 5672 6519 6525
intro 6526
mp 5704 6527 2393
mp 5837 2393 6528
intro 6529
gen 6530
mp 5706 2393 6531
intro 6532
dne 6533
mp 5799 2393 6534
intro 6535
gen 6536
mp 5709 5769 6537
intro 6538
dne 6539
intro 6540
mp 891 2393 2393
intro 6542
intro 6543
mp 974 2393 6544
intro 6545
dne 6546
mp 891 6541 6547
intro 6548
mp 972 2393 2393
intro 6550
intro 6551
mp 974 2393 6552
intro 6553
dne 6554
mp 972 6549 6555
intro 6556
mp 975 2393 2393
intro 6558
intro 6559
mp 977 2393 6560
intro 6561
dne 6562
mp 975 6557 6563
intro 6564
mp 372 2393 2393
intro 6566
intro 6567
mp 977 2393 6568
intro 6569
dne 6570
mp 372 6565 6571
intro 6572
mp 978 6573 2393
mp 5684 2393 6574
intro 6575
gen 6576
mp 980 2393 6577
intro 6578
dne 6579
mp 5646 2393 6580
intro 6581
gen 6582
mp 983 2393 6583
intro 6584
dne 6585
intro 6586
gen 6587
gen 6588
mp 1014 5619 6589
intro 6590
* 261 494
s 6592
= 7 6593
imp 6594 89
all 6595
imp 6596 89
* 1 6593
+ 6598 5
= 902 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6597 6604
imp 6605 89
imp 6606 89
all 6607
imp 944 89
all 6609
imp 6610 89
= 1036 300
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 298 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
all 6621
spec 455 457 2393
spec 6622 240 6623
spec 6611 5 6624
= 169 6593
imp 6626 89
all 6627
imp 6628 89
+ 6598 17
= 902 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
* 238 902
s 6638
= 7 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 5
= 935 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
= 169 688
imp 6653 89
all 6654
imp 6655 89
* 1 688
+ 6657 17
= 457 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
= 7 688
imp 6666 89
all 6667
imp 6668 89
+ 6657 5
= 457 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6669 6675
imp 6676 89
* 238 457
s 6678
= 169 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 17
= 494 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
= 7 6679
imp 6693 89
all 6694
imp 6695 89
+ 6684 5
= 494 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6696 6702
imp 6703 89
imp 6704 104
imp 6692 6705
* 241 494
s 6707
= 169 6708
imp 6709 89
all 6710
imp 6711 89
* 1 6708
+ 6713 17
= 902 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6712 6719
imp 6720 89
= 7 6708
imp 6722 89
all 6723
imp 6724 89
+ 6713 5
= 902 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6725 6731
imp 6732 89
imp 6733 104
imp 6721 6734
all 6735
* 261 902
s 6737
= 169 6738
imp 6739 89
all 6740
imp 6741 89
* 1 6738
+ 6743 17
= 935 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6742 6749
imp 6750 89
= 7 6738
imp 6752 89
all 6753
imp 6754 89
+ 6743 5
= 935 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6755 6761
imp 6762 89
imp 6763 104
imp 6751 6764
all 6765
all 6766
= 1036 329
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 327 6772
imp 6773 89
= 1036 341
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 340 6779
imp 6780 89
imp 6781 104
imp 6774 6782
all 6783
all 6784
all 6785
spec 354 240 2393
spec 6786 127 6787
spec 6767 17 6788
spec 6736 1 6789
spec 6706 5 6790
= 400 127
imp 6792 89
all 6793
imp 6794 89
= 239 240
imp 6796 89
all 6797
imp 6798 89
imp 6652 6704
imp 6799 6800
imp 895 6109
all 6802
spec 6803 17 2393
spec 6801 1 6804
mp 6795 6805 2393
mp 6606 6806 2393
mp 6677 6791 6807
mp 6665 6808 2393
subst 6652 1 5 6809 2393
mp 6637 2393 6810
intro 6811
gen 6812
mp 6608 6625 6813
intro 6814
dne 6815
intro 6816
intro 6817
intro 6818
gen 6819
gen 6820
gen 6821
gen 6822
gen 6823
gen 6824
gen 6825
mp 969 6591 6826
intro 6827
imp 672 631
imp 592 6829
all 6830
+ 240 17
+ 6832 1
= 6833 5
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
imp 6840 89
imp 592 6841
imp 6842 89
imp 6843 89
all 6844
+ 1312 1
= 6846 5
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 634 6851
imp 6852 89
imp 6853 89
imp 592 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
spec 644 113 2393
spec 6859 5 6860
imp 944 307
imp 498 6862
all 6863
all 6864
imp 6865 89
imp 551 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 911 863
imp 895 6875
all 6876
all 6877
imp 6878 89
all 6879
imp 3517 631
imp 592 6881
all 6882
imp 944 863
imp 498 6884
all 6885
all 6886
imp 6887 89
all 6888
imp 6889 89
imp 2073 6890
imp 6883 6891
imp 592 6892
imp 6108 863
imp 800 6894
all 6895
all 6896
imp 6897 89
all 6898
imp 6899 89
imp 1677 6900
imp 634 6901
imp 592 6902
all 6903
= 1179 808
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 806 6909
imp 6910 89
imp 6911 863
imp 800 6912
all 6913
all 6914
imp 6915 89
all 6916
imp 6917 89
imp 1970 6918
imp 634 6919
imp 592 6920
all 6921
all 6922
spec 876 127 2393
spec 6923 112 6924
spec 6904 17 6925
spec 6893 1 6926
mp 592 6927 2393
mp 6831 6928 2393
= 1791 6832
imp 6930 89
all 6931
imp 6932 89
= 1030 1312
imp 6934 89
all 6935
imp 6936 89
imp 6850 2073
imp 6937 6938
= 1673 17
imp 6940 89
all 6941
imp 6942 89
imp 108 1677
imp 6943 6944
all 6945
+ 127 5
spec 125 127 2393
spec 6946 6947 6948
spec 6939 1 6949
= 6947 6947
spec 6931 5 2393
refl 6947
law 6953
mp 6951 6952 6954
intro 6955
mp 6933 6950 6956
mp 6837 6957 2393
mp 1795 6929 6958
= 1046 1121
imp 6960 89
all 6961
imp 6962 89
+ 1126 240
= 17 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 6108 307
imp 1116 6972
all 6973
all 6974
imp 6975 89
imp 6971 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
= 239 5577
imp 6985 89
all 6986
imp 6987 89
* 1 5577
+ 6989 127
= 5 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
= 127 5690
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 5688 7002
imp 7003 89
= 112 5690
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 5688 7009
imp 7010 89
imp 7004 7011
imp 498 7012
all 7013
all 7014
imp 7015 89
imp 6997 7016
imp 7017 89
imp 7018 89
all 7019
imp 3517 720
imp 592 7021
all 7022
= 8 457
imp 7024 89
all 7025
imp 7026 89
imp 7027 786
imp 592 7028
all 7029
* 458 127
s 7031
= 169 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 17
= 5 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
= 240 808
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 806 7050
imp 7051 89
imp 7052 822
imp 1116 7053
all 7054
all 7055
imp 7056 89
imp 7045 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 627 7062
imp 7030 7063
imp 782 7064
imp 627 676
imp 592 7066
all 7067
= 5 6658
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 6656 7073
imp 7074 89
= 457 904
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 901 7080
imp 7081 89
= 112 904
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 901 7087
imp 7088 89
imp 7082 7089
imp 800 7090
all 7091
all 7092
imp 7093 89
imp 7075 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 672 7099
imp 7068 7100
imp 668 7101
all 7102
spec 838 1 2393
spec 837 5 7104
spec 7103 112 7105
spec 7065 17 7106
mp 588 7107 2393
mp 7023 7108 2393
= 6846 17
imp 7110 89
all 7111
imp 7112 89
= 113 1312
imp 7114 89
all 7115
imp 7116 89
= 128 3831
imp 7118 89
all 7119
imp 7120 89
+ 3831 1
= 7122 5
imp 7123 89
all 7124
imp 7125 89
imp 7126 848
imp 7121 7127
imp 108 1795
imp 2581 7129
all 7130
spec 125 17 2393
spec 7131 6832 7132
spec 7128 5 7133
+ 17 240
= 7135 6832
spec 7115 240 2393
= 113 3503
spec 15 17 2393
spec 7138 240 7139
mp 7136 7137 7140
intro 7141
mp 7117 7134 7142
mp 7113 7143 2393
mp 117 7109 7144
= 2707 1484
imp 7146 89
all 7147
imp 7148 89
+ 1489 457
= 17 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7149 7155
imp 7156 89
imp 6131 307
imp 1479 7158
all 7159
all 7160
imp 7161 89
imp 7157 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
spec 7168 1 2393
imp 944 7011
imp 498 7172
all 7173
all 7174
imp 7175 89
imp 6997 7176
imp 7177 89
spec 6979 17 2393
mp 6997 2393 2393
= 400 902
imp 7181 89
all 7182
imp 7183 89
= 240 6031
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 6029 7189
imp 7190 89
= 127 6031
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 6029 7196
imp 7197 89
imp 7191 7198
imp 7184 7199
= 240 904
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 901 7205
imp 7206 89
imp 7082 7207
imp 1479 7208
all 7209
spec 7210 5 2393
spec 7200 1 7211
mp 498 7212 2393
* 261 935
s 7214
= 7 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 5
= 1036 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
imp 7228 7191
imp 7184 7229
imp 6131 7082
imp 1479 7231
all 7232
spec 7233 5 2393
spec 7230 1 7234
mp 498 7235 2393
mp 944 7236 2393
mp 7004 7213 7237
intro 7238
intro 7239
gen 7240
gen 7241
mp 7175 7180 7242
intro 7243
mp 7178 7179 7244
intro 7245
mp 6981 7171 7246
intro 7247
intro 7248
mp 7015 2393 2393
intro 7250
intro 7251
mp 7017 2393 7252
intro 7253
dne 7254
mp 7015 7249 7255
intro 7256
intro 7180
intro 7258
mp 7017 2393 7259
intro 7260
dne 7261
mp 6997 7257 7262
intro 7263
mp 7018 7264 2393
mp 7170 2393 7265
intro 7266
gen 7267
mp 7020 7145 7268
intro 7269
dne 7270
mp 6984 2393 7271
intro 7272
gen 7273
mp 6880 6959 7274
intro 7275
dne 7276
intro 7277
mp 6837 2393 2393
intro 7279
intro 7280
mp 6839 2393 7281
intro 7282
dne 7283
mp 6837 7278 7284
intro 7285
mp 6831 2393 2393
intro 7287
intro 7288
mp 6839 2393 7289
intro 7290
dne 7291
mp 6831 7286 7292
intro 7293
mp 6840 2393 2393
intro 7295
intro 7296
mp 6842 2393 7297
intro 7298
dne 7299
mp 6840 7294 7300
intro 7301
mp 592 2393 2393
intro 7303
intro 7304
mp 6842 2393 7305
intro 7306
dne 7307
mp 592 7302 7308
intro 7309
mp 6843 7310 2393
mp 6874 2393 7311
intro 7312
gen 7313
mp 6845 6861 7314
intro 7315
dne 7316
gen 7317
gen 7318
gen 7319
gen 7320
mp 928 6828 7321
intro 7322
imp 911 7011
imp 3377 7324
all 7325
all 7326
imp 7327 89
all 7328
imp 7329 89
imp 627 7330
all 7331
= 25 17
imp 7333 89
all 7334
imp 7335 89
spec 7331 5 2393
spec 92 5 2393
mp 7336 7337 7338
intro 7339
= 169 238
imp 7341 89
all 7342
imp 7343 89
imp 7344 7324
all 7345
all 7346
imp 7347 89
all 7348
imp 7349 89
imp 727 7350
imp 7331 7351
all 7352
= 2 17
imp 7354 89
all 7355
imp 7356 89
imp 376 864
all 7358
all 7359
imp 7360 89
all 7361
imp 7362 89
imp 7357 7363
ind 7331
= 0 300
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 298 7370
imp 7371 89
imp 5697 7372
imp 376 7373
all 7374
all 7375
spec 7361 0 2393
= 169 17
imp 7378 89
all 7379
imp 7380 89
spec 181 5 2393
= 400 0
imp 7383 89
all 7384
imp 7385 89
imp 97 6010
imp 7386 7387
= 239 17
imp 7389 89
all 7390
imp 7391 89
= 239 5
imp 7393 89
all 7394
imp 7395 89
imp 108 7396
imp 7392 7397
all 7398
spec 125 6 2393
spec 7399 0 7400
spec 7388 5 7401
mp 376 7402 2393
spec 97 5 2393
mp 7357 7403 7404
mp 7381 7382 7405
intro 7406
dne 7407
intro 7408
intro 7409
gen 7410
gen 7411
mp 7376 7377 7412
intro 7413
intro 7414
mp 7364 7365 7415
mp 627 2393 2393
= 169 241
imp 7418 89
all 7419
imp 7420 89
imp 944 822
imp 7421 7422
all 7423
all 7424
imp 7425 89
all 7426
imp 7427 89
imp 6038 89
all 7429
imp 911 89
all 7431
imp 7432 89
= 935 300
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 298 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
all 7443
spec 455 240 2393
spec 7444 127 7445
spec 7433 5 7446
imp 6108 7089
imp 462 7448
all 7449
all 7450
imp 7451 89
all 7452
imp 7453 89
* 238 240
s 7455
= 169 7456
imp 7457 89
all 7458
imp 7459 89
* 1 7456
+ 7461 17
= 5 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 7460 7467
imp 7468 89
imp 7207 7089
imp 895 7470
all 7471
all 7472
imp 7473 89
imp 7469 7474
imp 7475 89
imp 7476 89
all 7477
= 428 240
imp 7479 89
all 7480
imp 7481 89
= 59 457
imp 7483 89
all 7484
imp 7485 89
imp 3517 7486
imp 592 7487
all 7488
* 241 457
s 7490
= 169 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 17
= 5 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
= 457 937
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 934 7509
imp 7510 89
= 112 937
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 934 7516
imp 7517 89
imp 7511 7518
imp 498 7519
all 7520
all 7521
imp 7522 89
imp 7504 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 3517 7528
imp 7489 7529
imp 7482 7530
= 428 457
imp 7532 89
all 7533
imp 7534 89
= 59 494
imp 7536 89
all 7537
imp 7538 89
imp 627 7539
imp 592 7540
all 7541
= 5 6630
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 6629 7547
imp 7548 89
= 494 6101
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 6099 7554
imp 7555 89
= 112 6101
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 6099 7561
imp 7562 89
imp 7556 7563
imp 800 7564
all 7565
all 7566
imp 7567 89
imp 7549 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7027 7573
imp 7542 7574
imp 7535 7575
all 7576
= 902 808
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 806 7582
imp 7583 89
imp 7584 822
imp 800 7585
all 7586
all 7587
imp 7588 89
imp 796 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 627 7594
imp 789 7595
imp 782 7596
all 7597
all 7598
spec 838 5 2393
spec 7599 112 7600
spec 7577 17 7601
spec 7531 1 7602
mp 668 7603 2393
= 8 494
imp 7605 89
all 7606
imp 7607 89
imp 7608 7486
imp 592 7609
spec 7610 1 2393
mp 592 7611 2393
= 128 457
imp 7613 89
all 7614
imp 7615 89
imp 1795 108
imp 2576 7617
spec 125 1 2393
spec 124 112 7619
spec 7618 240 7620
mp 672 7621 2393
mp 7616 7622 2393
mp 7027 7612 7623
intro 7624
intro 7625
gen 7626
mp 679 7604 7627
= 1673 127
imp 7629 89
all 7630
imp 7631 89
imp 1970 108
imp 6248 7633
spec 124 457 7619
spec 7634 112 7635
* 238 494
s 7637
= 7 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 5
= 902 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
= 8 902
imp 7652 89
all 7653
imp 7654 89
imp 7651 7655
= 8 935
imp 7657 89
all 7658
imp 7659 89
imp 944 7660
all 7661
= 8 1036
imp 7663 89
all 7664
imp 7665 89
imp 6618 7666
all 7667
all 7668
spec 843 457 2393
spec 7669 240 7670
spec 7662 17 7671
spec 7656 1 7672
mp 6038 7673 2393
mp 7608 7636 7674
mp 7632 7675 2393
mp 672 7628 7676
imp 6131 7518
imp 5461 7678
all 7679
all 7680
imp 7681 89
all 7682
imp 7683 89
spec 7682 1 2393
= 5 240
imp 7686 89
= 400 494
imp 7688 89
all 7689
imp 7690 89
= 457 6756
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 6755 7696
imp 7697 89
= 127 6756
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 6755 7703
imp 7704 89
imp 7698 7705
imp 7691 7706
= 240 6101
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 6099 7712
imp 7713 89
imp 7556 7714
imp 1116 7715
all 7716
spec 7717 5 2393
spec 7707 1 7718
mp 895 7719 2393
* 261 1036
s 7721
= 7 7722
imp 7723 89
all 7724
imp 7725 89
* 1 7722
+ 7727 5
= 1179 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7726 7733
imp 7734 89
imp 7735 7698
imp 7691 7736
imp 6155 7556
imp 1116 7738
all 7739
spec 7740 5 2393
spec 7737 1 7741
mp 895 7742 2393
mp 6108 7743 2393
mp 7207 7720 7744
intro 7745
spec 6251 240 6252
spec 6258 240 6259
mp 462 7748 2393
mp 4887 7747 7749
mp 7687 7750 2393
mp 895 7746 7751
mp 7089 2393 7752
intro 7753
* 6 902
s 7755
= 169 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 17
= 127 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
subst 2706 5 240 2393 2792
* 458 935
s 7771
= 7 7772
imp 7773 89
all 7774
imp 7775 89
* 1 7772
+ 7777 5
= 1036 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
* 1022 902
s 7786
= 7 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 5
= 127 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
= 239 7772
imp 7801 89
all 7802
imp 7803 89
+ 7777 127
= 1036 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
* 1022 1036
s 7813
= 1046 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 240
= 1179 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
= 7 7814
imp 7828 89
all 7829
imp 7830 89
+ 7819 5
= 1179 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 3696
imp 7827 7840
* 1222 1179
s 7842
= 169 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 17
= 1084 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
= 7 7843
imp 7857 89
all 7858
imp 7859 89
+ 7848 5
= 1084 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7860 7866
imp 7867 89
imp 7868 104
imp 7856 7869
all 7870
* 261 1084
s 7872
= 169 7873
imp 7874 89
all 7875
imp 7876 89
* 1 7873
+ 7878 17
= 1047 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
= 7 7873
imp 7887 89
all 7888
imp 7889 89
+ 7878 5
= 1047 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 104
imp 7886 7899
all 7900
all 7901
= 1076 329
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 327 7907
imp 7908 89
= 1076 341
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 340 7914
imp 7915 89
imp 7916 104
imp 7909 7917
all 7918
all 7919
all 7920
spec 354 935 2393
spec 7921 902 7922
spec 7902 240 7923
spec 7871 112 7924
spec 7841 1 7925
mp 7812 7926 2393
mp 7785 7927 2393
subst 7800 112 1 7928 2393
intro 7929
* 6 1036
s 7931
= 169 7932
imp 7933 89
all 7934
imp 7935 89
* 1 7932
+ 7937 17
= 1179 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7936 7943
imp 7944 89
subst 5108 240 5 7770 5169
subst 7945 5 240 7946 2393
mp 7785 7930 7947
subst 7769 240 5 7770 7948
mp 7089 2393 7949
intro 7950
mp 7687 7754 7951
intro 7952
dne 7953
intro 7954
intro 7955
gen 7956
gen 7957
mp 7451 7685 7958
intro 7959
intro 7960
mp 7473 2393 2393
intro 7962
intro 7963
mp 7475 2393 7964
intro 7965
dne 7966
mp 7473 7961 7967
intro 7968
mp 7469 2393 2393
intro 7970
intro 7971
mp 7475 2393 7972
intro 7973
dne 7974
mp 7469 7969 7975
intro 7976
mp 7476 7977 2393
mp 7684 2393 7978
intro 7979
gen 7980
mp 7478 7677 7981
intro 7982
dne 7983
mp 7454 2393 7984
intro 7985
gen 7986
mp 7430 7447 7987
intro 7988
dne 7989
mp 7428 2393 7990
intro 7991
gen 7992
mp 7329 7417 7993
intro 7994
dne 7995
intro 7996
= 25 168
imp 7998 89
all 7999
imp 8000 89
imp 186 108
imp 8001 8002
spec 124 193 7619
spec 8003 17 8004
spec 102 1 2393
mp 102 8005 8006
mp 727 8007 2393
mp 627 7997 8008
intro 8009
intro 8010
gen 8011
mp 7353 7416 8012
mp 7332 7340 8013
intro 8014
intro 8015
intro 8016
gen 8017
gen 8018
gen 8019
gen 8020
mp 877 7323 8021
intro 8022
mp 304 2393 2393
intro 8024
intro 8025
mp 306 2393 8026
intro 8027
dne 8028
+ 5 299
= 8030 127
spec 2574 299 2393
* 5 323
+ 17 8033
= 8034 1
subst 5173 127 300 2393 5334
= 25 42
spec 15 5 2393
spec 8037 299 8038
subst 8035 300 127 8036 8039
mp 8031 8032 8040
intro 8041
mp 2576 2393 8042
intro 8043
gen 8044
mp 303 8029 8045
intro 8046
dne 8047
intro 8048
gen 8049
gen 8050
gen 8051
gen 8052
mp 844 8023 8053
intro 8054
* 6 240
s 8056
* 8057 1
* 7456 17
s 8059
= 8058 8060
imp 8061 89
all 8062
imp 8063 89
imp 1471 8064
all 8065
imp 8066 89
all 8067
imp 204 676
imp 592 8069
all 8070
* 6 457
s 8072
* 8073 1
* 6025 17
s 8075
= 8074 8076
imp 8077 89
all 8078
imp 8079 89
imp 727 8080
all 8081
imp 8082 89
all 8083
imp 8084 89
imp 8071 8085
imp 668 8086
spec 744 17 2393
spec 8087 5 8088
mp 782 8089 2393
mp 789 8090 2393
= 400 7456
imp 8092 89
all 8093
imp 8094 89
+ 7461 112
= 5 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8095 8101
imp 8102 89
imp 911 7089
imp 895 8104
all 8105
all 8106
imp 8107 89
imp 8103 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
* 323 5
s 8114
* 322 240
+ 8116 17
* 8115 8117
+ 240 8118
= 8119 329
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 327 8124
imp 8125 89
* 7491 112
s 8127
* 7490 494
+ 8129 127
* 8128 8130
+ 494 8131
= 8132 808
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 806 8137
imp 8138 89
imp 815 8139
imp 800 8140
all 8141
all 8142
imp 8143 89
imp 8126 8144
imp 8145 89
s 308
* 293 127
+ 8148 5
* 8147 8149
+ 127 8150
spec 8111 8151 2393
= 25 322
imp 8153 89
all 8154
imp 8155 89
imp 121 6257
spec 175 5 2393
spec 8157 293 8158
= 128 322
imp 8160 89
all 8161
imp 8162 89
= 25 127
imp 8164 89
all 8165
imp 8166 89
= 113 240
imp 8168 89
all 8169
imp 8170 89
imp 1795 121
imp 8171 8172
imp 108 848
imp 3382 8174
all 8175
spec 125 5 2393
spec 8176 112 8177
spec 8173 293 8178
mp 8167 8179 2393
+ 5904 1
= 8181 322
imp 8182 89
all 8183
imp 8184 89
= 128 5904
imp 8186 89
all 8187
imp 8188 89
* 51 240
= 1791 8190
imp 8191 89
all 8192
imp 8193 89
+ 8190 1
= 8195 5
imp 8196 89
all 8197
imp 8198 89
imp 8199 1795
imp 8194 8200
= 1030 17
imp 8202 89
all 8203
imp 8204 89
imp 108 2073
imp 8205 8206
all 8207
spec 125 112 2393
spec 8208 5881 8209
spec 8201 293 8210
= 112 5881
imp 3696 1795
spec 110 112 2393
spec 8213 5881 8214
= 1 5904
spec 56 112 2393
refl 5881
law 8218
subst 8216 5881 112 8217 8219
mp 8212 8215 8220
mp 8189 8211 8221
= 128 127
imp 8223 89
all 8224
imp 8225 89
= 8195 246
imp 8227 89
all 8228
imp 8229 89
imp 1795 8230
imp 5512 8231
= 428 241
imp 8233 89
all 8234
imp 8235 89
+ 5919 1
= 8237 502
imp 8238 89
all 8239
imp 8240 89
imp 108 8241
imp 8236 8242
all 8243
= 8237 148
imp 8245 89
all 8246
imp 8247 89
imp 108 8248
imp 782 8249
all 8250
all 8251
spec 157 51 2393
spec 8252 168 8253
spec 8244 112 8254
spec 8232 112 8255
mp 5508 8256 5521
spec 92 112 2393
mp 8226 8257 8258
mp 8185 8222 8259
mp 8163 8180 8260
mp 8156 8159 8261
mp 327 2393 8262
* 1 8149
+ 8264 127
* 8265 294
+ 8266 5
= 8151 8267
spec 8121 8265 2393
s 759
* 8270 8117
+ 240 8271
* 1 8117
+ 8273 240
* 8274 323
+ 8275 17
= 8272 8276
* 7456 1
s 8278
* 7455 457
+ 8280 5
* 8279 8281
+ 457 8282
* 1 8281
+ 8284 457
* 8285 7456
+ 8286 5
= 8283 8287
all 8288
* 7491 1
s 8290
* 7490 17
+ 8292 5
* 8291 8293
+ 17 8294
* 1 8293
+ 8296 17
* 8297 7491
+ 8298 5
= 8295 8299
all 8300
all 8301
spec 757 293 2393
spec 8302 127 8303
spec 8289 5 8304
spec 8277 1 8305
mp 8268 8269 8306
intro 8307
mp 8123 8263 8308
intro 8309
mp 8126 2393 8310
* 802 1
= 8312 8131
imp 8313 89
all 8314
imp 8315 89
* 6593 1
= 8317 5
imp 8318 89
all 8319
imp 8320 89
+ 902 5
= 8322 6630
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 6629 8327
imp 8328 89
imp 8321 8329
imp 6637 8330
+ 8280 112
* 8060 8332
= 169 6639
imp 8334 89
all 8335
imp 8336 89
+ 6644 17
= 935 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8337 8343
imp 8344 89
* 6639 1
= 8346 5
imp 8347 89
all 8348
imp 8349 89
+ 935 5
= 8351 8338
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8337 8356
imp 8357 89
imp 8350 8358
imp 8345 8359
all 8360
= 169 7215
imp 8362 89
all 8363
imp 8364 89
+ 7220 17
= 1036 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8365 8371
imp 8372 89
* 7215 1
= 8374 5
imp 8375 89
all 8376
imp 8377 89
+ 1036 5
= 8379 8366
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8365 8384
imp 8385 89
imp 8378 8386
imp 8373 8387
all 8388
all 8389
= 1179 329
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 327 8395
imp 8396 89
+ 1179 5
= 8398 329
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 327 8403
imp 8404 89
imp 763 8405
imp 8397 8406
all 8407
all 8408
all 8409
spec 777 457 2393
spec 8410 240 8411
spec 8390 5 8412
spec 8361 1 8413
spec 8331 8333 8414
mp 815 8415 2393
= 8312 8128
imp 8417 89
all 8418
imp 8419 89
* 458 494
s 8421
* 8422 127
s 8423
= 8317 8424
imp 8425 89
all 8426
imp 8427 89
* 8424 5
= 8317 8429
imp 8430 89
all 8431
imp 8432 89
imp 8428 8433
= 8346 17
imp 8435 89
all 8436
imp 8437 89
= 8346 69
imp 8439 89
all 8440
imp 8441 89
imp 8438 8442
all 8443
spec 612 8057 2393
spec 8444 8060 8445
spec 8434 8332 8446
* 6 494
s 8448
* 8449 1
= 8450 8424
imp 8451 89
all 8452
imp 8453 89
imp 2068 8454
spec 8455 5 2393
mp 800 8456 2393
mp 8420 8447 8457
mp 8316 8416 8458
intro 8459
intro 8460
gen 8461
gen 8462
mp 8143 8311 8463
intro 8464
mp 8146 8152 8465
intro 8466
mp 8113 2393 8467
intro 8468
gen 8469
mp 8068 8091 8470
intro 8471
dne 8472
intro 8473
intro 8474
intro 8475
gen 8476
gen 8477
gen 8478
gen 8479
mp 839 8055 8480
intro 8481
mp 327 2393 2393
intro 8483
intro 8484
mp 335 2393 8485
intro 8486
dne 8487
mp 327 2393 8488
mp 333 2393 2393
intro 8490
intro 8491
mp 335 2393 8492
intro 8493
dne 8494
+ 457 17
= 8496 8096
imp 8497 89
all 8498
imp 8499 89
= 8278 17
imp 8501 89
all 8502
+ 7496 127
= 1474 8504
imp 8505 89
all 8506
imp 8507 89
* 8 7456
+ 8509 112
= 8496 8510
spec 8506 8 2393
* 18 7491
+ 8513 127
= 3503 8514
* 5 7456
+ 8516 112
subst 4994 457 8517 2393 5103
* 17 7491
+ 8519 127
+ 8520 1
= 8521 8514
= 1 112
* 7491 5
= 1 8524
refl 8278
law 8526
subst 8525 8278 17 2393 8527
refl 17
law 8529
subst 8523 17 8278 8528 8530
+ 8520 8524
= 8532 1
* 127 240
* 1 8534
* 5 8534
+ 3722 112
+ 8536 8537
+ 5 8538
+ 5105 8539
+ 8535 8540
+ 1 8541
= 1 8514
= 8514 1
+ 8536 3722
+ 5 8545
+ 5105 8546
+ 8535 8547
+ 1 8548
+ 8549 112
* 240 457
* 5 8551
* 17 8551
+ 8553 3724
+ 17 8554
+ 4751 8555
+ 8552 8556
+ 5 8557
+ 8558 127
= 8559 1
+ 8548 112
+ 1 8561
+ 8557 127
+ 5 8563
= 8564 8
= 8563 1
+ 8547 112
+ 8535 8567
+ 8556 127
+ 8552 8569
+ 8552 1
= 8570 8571
= 8569 1
+ 8546 112
+ 5105 8574
+ 8555 127
+ 4751 8576
+ 4751 1
= 8577 8578
= 8576 1
+ 8545 112
+ 5 8581
+ 8554 127
+ 17 8583
= 8584 25
+ 8554 1
+ 3724 1
+ 8553 8587
= 8586 8588
* 457 494
* 112 8590
+ 8591 5
+ 8592 1
+ 8591 8
= 8593 8594
all 8595
spec 23 8536 2393
spec 8596 3722 8597
spec 8589 112 8598
refl 8582
law 8600
subst 8585 8581 8538 8599 8601
+ 8555 1
+ 17 8586
= 8603 8604
+ 112 8
= 159 8606
all 8607
spec 23 5 2393
spec 8608 8545 8609
spec 8605 112 8610
subst 8580 8582 8539 8602 8611
refl 8575
law 8613
subst 8579 8574 8539 8612 8614
+ 8556 1
+ 4751 8603
= 8616 8617
+ 4753 5
+ 8619 1
+ 4753 8
= 8620 8621
all 8622
spec 23 5105 2393
spec 8623 8546 8624
spec 8618 112 8625
subst 8573 8575 8540 8615 8626
refl 8568
law 8628
subst 8572 8567 8540 8627 8629
+ 8557 1
+ 8552 8616
= 8631 8632
* 17 8590
+ 8634 5
+ 8635 1
+ 8634 8
= 8636 8637
all 8638
spec 23 8535 2393
spec 8639 8547 8640
spec 8633 112 8641
subst 8566 8568 8541 8630 8642
refl 8562
law 8644
subst 8565 8561 8541 8643 8645
+ 8558 1
+ 5 8631
= 8647 8648
spec 23 1 2393
spec 22 8548 8650
spec 8649 112 8651
subst 8560 8562 8542 8646 8652
= 8514 2546
= 8513 1
+ 8534 240
+ 51 8656
* 13 8657
+ 5 17
+ 8551 457
+ 51 8660
* 8659 8661
= 8662 1
+ 8535 5105
+ 1 8664
+ 8665 8546
+ 8552 4751
+ 5 8667
+ 8668 8555
= 8669 1
+ 8664 8546
+ 1 8671
+ 8667 8555
+ 5 8673
= 8674 8
+ 8667 1
+ 8552 8578
= 8676 8677
spec 8639 5105 8640
spec 8678 8546 8679
refl 8672
law 8681
subst 8675 8671 8548 8680 8682
+ 8668 1
+ 5 8676
= 8684 8685
spec 22 8664 8650
spec 8686 8546 8687
subst 8670 8672 8549 8683 8688
* 1 8657
* 5 8657
+ 8690 8691
* 5 8661
* 17 8661
+ 8693 8694
= 8695 1
+ 8665 8691
+ 8668 8694
= 8698 8684
= 8694 1
* 5 51
* 5 8656
+ 8701 8702
* 17 51
* 17 8660
+ 8704 8705
= 8706 1
+ 5 8702
+ 17 8705
= 8709 25
+ 8551 1
* 17 8711
+ 8553 70
= 8712 8713
* 112 8
+ 148 601
= 8715 8716
all 8717
spec 74 5 2393
spec 8718 8534 8719
spec 8714 240 8720
refl 8708
law 8722
subst 8710 8702 8545 8721 8723
+ 1 8705
= 8706 8725
spec 53 5 2393
refl 8703
law 8728
subst 8726 8701 5 8727 8729
subst 8707 8708 8546 8724 8730
* 17 428
+ 8704 70
= 8732 8733
spec 8718 51 8719
spec 8734 8656 8735
subst 8700 8703 8546 8731 8736
refl 8697
law 8738
subst 8699 8691 8546 8737 8739
+ 1 8694
= 8695 8741
= 8693 1
* 1 8656
+ 52 8744
* 5 8660
+ 8701 8746
= 8747 1
+ 1 8744
+ 5 8746
= 8750 8
* 5 8711
+ 8552 59
= 8752 8753
spec 74 1 2393
spec 73 8534 8755
spec 8754 240 8756
refl 8749
law 8758
subst 8751 8744 8664 8757 8759
+ 1 8746
= 8747 8761
spec 53 1 2393
refl 8745
law 8764
subst 8762 52 1 8763 8765
subst 8748 8749 8665 8760 8766
* 5 428
+ 8701 59
= 8768 8769
spec 73 51 8755
spec 8770 8656 8771
subst 8743 8745 8665 8767 8772
refl 8692
law 8774
subst 8742 8690 8665 8773 8775
subst 8696 8697 8666 8740 8776
* 8659 1
+ 59 70
= 8778 8779
spec 80 1 2393
spec 79 5 8781
spec 8780 8657 8782
subst 8663 8692 8666 8777 8783
subst 8663 8666 8549 8689 8784
* 13 7456
* 8659 7491
= 8787 8778
= 7491 1
+ 8656 51
+ 8660 51
= 8791 1
+ 8534 2523
+ 8551 428
+ 51 8711
= 8794 8795
+ 8590 8
+ 8590 1
+ 5 8798
= 8797 8799
all 8800
spec 34 8534 2393
spec 8801 51 8802
spec 8796 240 8803
+ 8534 1892
+ 8551 1886
= 8806 8711
+ 1 457
= 1030 8808
spec 15 240 2393
spec 8809 51 8810
refl 8805
law 8812
subst 8807 1892 2523 8811 8813
+ 8660 1
+ 8551 1030
= 8815 8816
+ 8590 5
+ 8818 1
= 8819 8797
all 8820
spec 23 8534 2393
spec 8821 240 8822
spec 8817 51 8823
subst 8792 8805 8793 8814 8824
subst 8792 8793 8657 8804 8825
s 8656
= 1 8791
+ 8656 0
s 8829
+ 8660 0
s 8831
= 8832 193
add0 8656
law 8834
refl 8830
law 8836
subst 8833 8829 8656 8835 8837
addS 8656 0
law 8839
subst 8792 8830 8827 8838 8840
refl 8790
law 8842
subst 8828 8790 8827 8841 8843
= 7491 193
= 7490 1
* 2521 240
* 2523 457
= 8848 1
+ 240 8534
spec 8809 8534 8810
+ 8190 8534
* 51 457
+ 8853 8551
+ 1 8551
= 8854 8855
spec 56 240 2393
refl 8852
law 8858
subst 8856 8190 240 8857 8859
* 2523 1
* 240 1
+ 55 8862
= 8861 8863
* 2537 1
+ 55 59
= 8865 8866
all 8867
spec 80 51 2393
spec 8868 127 8869
spec 8864 240 8870
subst 8849 8852 8850 8860 8871
subst 8849 8850 8656 8851 8872
= 7490 3715
= 241 1
= 1 1892
= 1892 1
+ 127 0
s 8878
+ 240 0
s 8880
= 8881 193
add0 127
law 8883
refl 8879
law 8885
subst 8882 8878 127 8884 8886
addS 127 0
law 8888
subst 8877 8879 238 8887 8889
refl 2392
law 8891
subst 8876 2392 238 8890 8892
subst 8875 2392 2521 2548 8893
refl 7455
law 8895
subst 8874 238 2521 8894 8896
subst 8846 8847 8656 8873 8897
refl 7456
law 8899
subst 8845 7455 8656 8898 8900
subst 8789 8827 8790 8844 8901
subst 8789 8790 8657 8826 8902
refl 8786
law 8904
subst 8788 7456 8657 8903 8905
= 8513 7496
spec 8037 1 8038
refl 8509
law 8909
subst 8907 8 13 8908 8910
subst 8655 8786 8658 8906 8911
subst 8655 8658 8549 8785 8912
refl 8510
law 8914
subst 8654 8509 8549 8913 8915
subst 8544 8550 8542 8653 8916
subst 8543 8510 8542 8917 8915
+ 8539 8665
+ 3724 127
+ 8553 8920
+ 17 8921
+ 8922 8668
= 8923 1
+ 5105 8538
+ 8535 8925
+ 1 8926
+ 5 8927
+ 4751 8921
+ 8552 8929
+ 5 8930
+ 17 8931
= 8932 1
+ 5 8926
+ 1 8934
+ 17 8930
+ 5 8936
= 8937 8
= 8936 1
+ 5 8925
+ 8535 8940
+ 17 8929
+ 8552 8942
= 8943 8571
+ 17 8578
+ 4751 25
= 8945 8946
+ 5 113
= 8606 8948
all 8949
spec 34 5 2393
spec 8950 5105 8951
spec 8947 8538 8952
refl 8941
law 8954
subst 8944 8940 8540 8953 8955
+ 17 8571
+ 8552 25
= 8957 8958
spec 8950 8535 8951
spec 8959 8925 8960
subst 8939 8941 8541 8956 8961
refl 8935
law 8963
subst 8938 8934 8541 8962 8964
spec 8950 1 8951
spec 32 8926 8966
subst 8933 8935 8542 8965 8967
+ 8538 8665
+ 5 8969
+ 8921 8668
+ 17 8971
= 8972 25
= 8971 1
+ 5105 8537
+ 8535 8975
+ 1 8976
+ 8536 8977
+ 4751 8920
+ 8552 8979
+ 5 8980
+ 8553 8981
= 8982 1
+ 8536 8976
+ 1 8984
+ 8553 8980
+ 5 8986
= 8987 8
= 8986 1
+ 8536 8975
+ 8535 8990
+ 8553 8979
+ 8552 8992
= 8993 8571
+ 8553 8578
+ 8553 1
+ 4751 8996
= 8995 8997
+ 8591 1
+ 5 8999
= 8594 9000
all 9001
spec 34 8536 2393
spec 9002 5105 9003
spec 8998 8537 9004
refl 8991
law 9006
subst 8994 8990 8925 9005 9007
+ 8553 8571
+ 8552 8996
= 9009 9010
spec 9002 8535 9003
spec 9011 8975 9012
subst 8989 8991 8926 9008 9013
refl 8985
law 9015
subst 8988 8984 8926 9014 9016
+ 8553 8
+ 5 8996
= 9018 9019
spec 9002 1 9003
spec 9020 8976 9021
subst 8983 8985 8927 9017 9022
+ 8537 8665
+ 8536 9024
+ 8920 8668
+ 8553 9026
= 9027 8996
= 9026 1
+ 5105 112
+ 8535 9030
+ 1 9031
+ 3722 9032
+ 4751 127
+ 8552 9034
+ 5 9035
+ 3724 9036
= 9037 1
+ 3722 9031
+ 1 9039
+ 3724 9035
+ 5 9041
= 9042 8
= 9041 1
+ 3722 9030
+ 8535 9045
+ 3724 9034
+ 8552 9047
= 9048 8571
+ 3724 8578
+ 4751 8587
= 9050 9051
* 112 494
+ 9053 8
+ 9053 1
+ 5 9055
= 9054 9056
all 9057
spec 34 3722 2393
spec 9058 5105 9059
spec 9052 112 9060
refl 9046
law 9062
subst 9049 9045 8975 9061 9063
+ 3724 8571
+ 8552 8587
= 9065 9066
spec 9058 8535 9059
spec 9067 9030 9068
subst 9044 9046 8976 9064 9069
refl 9040
law 9071
subst 9043 9039 8976 9070 9072
+ 3724 8
+ 5 8587
= 9074 9075
spec 9058 1 9059
spec 9076 9031 9077
subst 9038 9040 8977 9073 9078
+ 112 8665
+ 3722 9080
+ 127 8668
+ 3724 9082
= 9083 8587
= 9082 1
+ 112 8664
+ 1 9086
+ 127 8667
+ 5 9088
= 9089 8
= 9088 1
+ 112 5105
+ 8535 9092
+ 127 4751
+ 8552 9094
= 9095 8571
= 128 2546
spec 15 112 2393
spec 9097 5105 9098
refl 9093
law 9100
subst 9096 9092 9030 9099 9101
+ 127 8571
+ 8552 128
= 9103 9104
+ 240 8
+ 5 1791
= 9106 9107
all 9108
spec 34 112 2393
spec 9109 8535 9110
spec 9105 5105 9111
subst 9091 9093 9031 9102 9112
refl 9087
law 9114
subst 9090 9086 9031 9113 9115
+ 127 8
+ 5 128
= 9117 9118
spec 9109 1 9110
spec 9119 8664 9120
subst 9085 9087 9032 9116 9121
refl 9081
law 9123
subst 9084 9080 9032 9122 9124
+ 8920 1
+ 3724 128
= 9126 9127
+ 9053 5
+ 9129 1
= 9130 9054
all 9131
spec 23 3722 2393
spec 9132 112 9133
spec 9128 8665 9134
subst 9029 9081 9033 9125 9135
subst 9029 9033 8977 9079 9136
refl 9025
law 9138
subst 9028 9024 8977 9137 9139
+ 8921 1
+ 8553 9126
= 9141 9142
spec 8596 8537 8597
spec 9143 8665 9144
subst 8974 9025 8978 9140 9145
subst 8974 8978 8927 9023 9146
refl 8970
law 9148
subst 8973 8969 8927 9147 9149
+ 8922 1
+ 17 9141
= 9151 9152
spec 8608 8538 8609
spec 9153 8665 9154
subst 8924 8970 8928 9150 9155
subst 8924 8928 8542 8968 9156
+ 8539 8278
+ 8922 8524
= 9159 9151
= 8524 1
* 8657 1
* 8661 5
= 9163 1
* 8656 1
+ 55 9165
* 8660 5
+ 358 9167
= 9168 1
+ 1 9165
+ 5 9167
= 9171 8
= 9167 1
* 8534 1
+ 9174 8862
* 8551 5
+ 9176 4759
= 9177 1
+ 8535 8862
+ 8552 4759
= 9180 8571
spec 3716 1 3717
refl 9179
law 9183
subst 9181 8862 5105 9182 9184
+ 1 4759
= 9177 9186
= 9176 1
* 127 5105
* 240 4751
= 9190 1
* 1 127
* 9192 240
* 3722 1
* 5 8862
= 9194 9195
spec 86 1 2393
spec 85 127 9197
spec 9196 240 9198
* 2794 240
* 3735 457
= 9201 3715
= 8862 5105
spec 66 127 2393
spec 9203 1 9204
refl 9200
law 9206
subst 9202 2794 9192 9205 9207
= 1 9201
* 3735 1
* 240 59
= 9210 9211
* 4759 1
* 457 59
= 9213 9214
all 9215
spec 86 127 2393
spec 9216 1 9217
spec 9212 240 9218
subst 9209 9200 9189 9219 9207
subst 9191 9200 9193 9208 9220
subst 9191 9193 8535 9199 9221
* 127 8862
* 240 4759
= 9224 8862
refl 9223
law 9226
subst 9225 8862 5105 9182 9227
* 8551 1
* 240 3688
= 9229 9230
spec 9216 240 9217
spec 9231 1 9232
subst 9188 9223 9189 9228 9233
subst 9188 9189 8535 9222 9234
refl 9175
law 9236
subst 9187 9174 8535 9235 9237
subst 9178 9179 8664 9185 9238
* 8660 1
+ 9229 3688
= 9240 9241
* 8818 1
* 8590 1
+ 9244 59
= 9243 9245
all 9246
spec 80 8534 2393
spec 9247 240 9248
spec 9242 1 9249
subst 9173 9175 8664 9239 9250
refl 9170
law 9252
subst 9172 9165 8664 9251 9253
+ 1 9167
= 9168 9255
spec 56 1 2393
refl 9166
law 9258
subst 9256 55 1 9257 9259
subst 9169 9170 8665 9254 9260
* 8661 1
+ 55 9240
= 9262 9263
spec 8868 8656 8869
spec 9264 1 9265
subst 9164 9166 8665 9261 9266
= 8524 64
subst 9268 7456 8657 8903 8527
subst 9161 9162 8665 9267 9269
refl 9158
law 9271
subst 9160 8278 8665 9270 9272
+ 1 8524
= 8532 9274
= 8520 1
= 8520 2546
= 8519 1
= 8519 70
refl 8516
law 9280
subst 9279 7456 8657 8903 9281
subst 9278 8691 8546 8737 9282
refl 8517
law 9284
subst 9277 8516 8546 9283 9285
subst 9276 8574 8539 8612 9286
+ 8517 8278
refl 9288
law 9289
subst 9275 8517 8539 9287 9290
subst 8533 9158 8919 9273 9291
subst 8533 8919 8542 9157 9292
subst 8533 8542 8510 8918 9293
subst 8522 8278 17 8531 9294
subst 8515 8517 457 8518 9295
mp 8511 8512 9296
intro 9297
mp 8508 2393 9298
intro 9299
gen 9300
mp 8503 2393 9301
intro 9302
dne 9303
mp 8500 2393 9304
intro 9305
gen 9306
mp 332 8495 9307
intro 9308
dne 9309
mp 768 8489 9310
intro 9311
intro 9312
intro 9313
gen 9314
gen 9315
gen 9316
gen 9317
gen 9318
mp 778 8482 9319
intro 9320
+ 2704 17
* 878 9322
+ 112 9323
= 9324 1
* 5 112
* 1 9326
* 1 3707
* 112 112
* 17 9329
* 1 9330
+ 17 3707
+ 5 9332
+ 9331 9333
+ 9328 9334
+ 9327 9335
+ 64 9336
* 5 9322
+ 9338 112
* 9339 238
+ 9340 17
= 1 9341
= 9341 1
+ 9331 9332
+ 9328 9344
+ 9327 9345
+ 64 9346
+ 9347 5
* 17 127
* 5 9349
* 112 127
* 5 9351
* 127 127
* 112 9353
* 5 9354
+ 112 9351
+ 9355 9356
+ 9352 9357
+ 9350 9358
+ 3705 9359
+ 9360 17
= 9361 1
+ 9346 5
+ 64 9363
+ 9359 17
+ 3705 9365
+ 3705 1
= 9366 9367
= 9365 1
+ 9345 5
+ 9327 9370
+ 9358 17
+ 9350 9372
+ 9350 1
= 9373 9374
= 9372 1
+ 9344 5
+ 9328 9377
+ 9357 17
+ 9352 9379
+ 9352 1
= 9380 9381
= 9379 1
+ 9332 5
+ 9331 9384
+ 9356 17
+ 9355 9386
+ 9355 1
= 9387 9388
= 9386 1
+ 5 3707
+ 17 9391
+ 112 25
+ 17 113
= 9393 9394
all 9119
spec 34 17 2393
spec 9396 5 9397
spec 9395 3707 9398
+ 3707 5
+ 17 9400
+ 9351 17
+ 112 9402
= 9403 113
+ 9351 1
+ 1 9351
= 9405 9406
spec 15 3707 2393
spec 9407 5 9408
refl 9401
law 9410
subst 9404 9400 9391 9409 9411
+ 9356 1
+ 112 9405
= 9413 9414
+ 6947 1
= 9416 9117
all 9417
spec 23 17 2393
spec 9418 3707 9419
spec 9415 5 9420
subst 9390 9401 9392 9412 9421
subst 9390 9392 9333 9399 9422
refl 9385
law 9424
subst 9389 9384 9333 9423 9425
+ 9357 1
+ 9355 9413
= 9427 9428
* 240 240
* 127 9430
* 17 9431
+ 9432 5
+ 9433 1
+ 9432 8
= 9434 9435
all 9436
spec 23 9331 2393
spec 9437 9332 9438
spec 9429 5 9439
subst 9383 9385 9334 9426 9440
refl 9378
law 9442
subst 9382 9377 9334 9441 9443
+ 9358 1
+ 9352 9427
= 9445 9446
* 17 8534
+ 9448 5
+ 9449 1
+ 9448 8
= 9450 9451
all 9452
spec 23 9328 2393
spec 9453 9344 9454
spec 9447 5 9455
subst 9376 9378 9335 9444 9456
refl 9371
law 9458
subst 9375 9370 9335 9457 9459
+ 9359 1
+ 9350 9445
= 9461 9462
* 112 240
* 17 9464
+ 9465 5
+ 9466 1
+ 9465 8
= 9467 9468
all 9469
spec 23 9327 2393
spec 9470 9345 9471
spec 9463 5 9472
subst 9369 9371 9336 9460 9473
refl 9364
law 9475
subst 9368 9363 9336 9474 9476
+ 9360 1
+ 3705 9461
= 9478 9479
+ 9400 1
+ 3707 8
= 9481 9482
all 9483
spec 23 64 2393
spec 9484 9346 9485
spec 9480 5 9486
subst 9362 9364 9337 9477 9487
= 9341 42
= 9340 1
+ 9328 17
+ 64 9491
+ 51 112
* 9492 9493
+ 9352 112
+ 3705 9495
* 9496 2521
= 9497 1
+ 64 9327
+ 9499 9345
+ 3705 9350
+ 9501 1
+ 3705 9374
= 9502 9503
spec 9484 9327 9485
spec 9504 9345 9505
* 64 9493
* 9491 9493
+ 9507 9508
* 3705 2521
* 9495 2521
+ 9510 9511
= 9512 1
+ 9499 9508
+ 9501 9511
= 9515 9502
= 9511 1
+ 9328 9331
+ 9518 9332
+ 9352 9355
+ 9520 1
+ 9352 9388
= 9521 9522
spec 9453 9331 9454
spec 9523 9332 9524
* 9328 9493
* 17 9493
+ 9526 9527
* 9352 2521
* 112 2521
+ 9529 9530
= 9531 1
+ 9518 9527
+ 9520 9530
= 9534 9521
= 9530 1
+ 8704 3707
* 112 51
+ 9538 9351
= 9539 9406
spec 53 17 2393
refl 9537
law 9542
subst 9540 8704 17 9541 9543
* 112 428
+ 9538 601
= 9545 9546
* 127 8
* 127 5
+ 9549 2794
= 9548 9550
all 9551
spec 74 17 2393
spec 9552 51 9553
spec 9547 112 9554
subst 9536 9537 9332 9544 9555
refl 9533
law 9557
subst 9535 9527 9332 9556 9558
+ 1 9530
= 9531 9560
= 9529 1
* 9328 51
* 9328 112
+ 9563 9564
* 9352 51
* 9352 127
+ 9566 9567
= 9568 1
+ 9328 9564
+ 9352 9567
= 9571 9381
= 9567 1
* 3707 112
* 1 9574
* 9351 127
* 5 9576
= 9577 59
* 9351 1
* 112 2794
= 9579 9580
* 9549 1
* 127 59
= 9582 9583
all 9584
spec 86 17 2393
spec 9585 112 9586
spec 9581 112 9587
refl 9575
law 9589
subst 9578 9574 9330 9588 9590
* 9352 1
* 5 9579
= 9592 9593
spec 85 3707 9197
spec 9594 112 9595
subst 9573 9575 9331 9591 9596
refl 9570
law 9598
subst 9572 9564 9331 9597 9599
+ 1 9567
= 9568 9601
spec 53 9328 2393
refl 9565
law 9604
subst 9602 9563 9328 9603 9605
subst 9569 9570 9518 9600 9606
* 9352 428
+ 9566 9592
= 9608 9609
* 9448 8
* 9448 5
* 9448 1
+ 9612 9613
= 9611 9614
all 9615
spec 74 9328 2393
spec 9616 51 9617
spec 9610 112 9618
subst 9562 9565 9518 9607 9619
refl 9528
law 9621
subst 9561 9526 9518 9620 9622
subst 9532 9533 9519 9559 9623
* 9495 1
+ 9592 601
= 9625 9626
* 9449 1
+ 9613 59
= 9628 9629
all 9630
spec 80 9328 2393
spec 9631 17 9632
spec 9627 9493 9633
subst 9517 9528 9519 9624 9634
subst 9517 9519 9345 9525 9635
refl 9514
law 9637
subst 9516 9508 9345 9636 9638
+ 1 9511
= 9512 9640
= 9510 1
* 64 51
* 64 112
+ 9643 9644
* 3705 51
* 3705 127
+ 9646 9647
= 9648 1
+ 64 9644
+ 3705 9647
= 9651 9367
* 3705 1
* 5 70
= 9653 9654
spec 85 5 9197
spec 9655 112 9656
refl 9650
law 9658
subst 9652 9644 9327 9657 9659
+ 1 9647
= 9648 9661
spec 53 64 2393
refl 9645
law 9664
subst 9662 9643 64 9663 9665
subst 9649 9650 9499 9660 9666
* 3705 428
+ 9646 9653
= 9668 9669
* 3707 8
* 3707 5
+ 9672 3771
= 9671 9673
all 9674
spec 74 64 2393
spec 9675 51 9676
spec 9670 112 9677
subst 9642 9645 9499 9667 9678
refl 9509
law 9680
subst 9641 9507 9499 9679 9681
subst 9513 9514 9500 9639 9682
* 9496 1
+ 9653 9625
= 9684 9685
* 9400 1
+ 3771 59
= 9687 9688
all 9689
spec 80 64 2393
spec 9690 9491 9691
spec 9686 9493 9692
subst 9498 9509 9500 9683 9693
subst 9498 9500 9347 9506 9694
* 9492 261
* 9496 238
= 9697 9684
= 238 1
+ 112 51
spec 9097 51 9098
= 1 2392
= 2392 1
+ 112 0
s 9704
= 8879 193
add0 112
law 9707
refl 9705
law 9709
subst 9706 9704 112 9708 9710
addS 112 0
law 9712
subst 9703 9705 261 9711 9713
refl 9700
law 9715
subst 9702 9700 261 9714 9716
subst 9699 9700 9493 9701 9717
refl 9696
law 9719
subst 9698 261 9493 9718 9720
* 1 238
= 9340 9722
= 9339 1
+ 64 9328
+ 9725 17
+ 3705 9352
+ 9727 1
+ 3705 9381
= 9728 9729
spec 9484 9328 9485
spec 9730 17 9731
= 9339 3503
= 9338 1
* 1 9391
* 5 25
+ 3705 59
= 9736 9737
spec 73 5 8755
spec 9738 3707 9739
= 9338 59
= 9322 1
= 9322 42
= 2794 9192
spec 66 112 2393
spec 9744 17 9745
refl 747
law 9747
subst 9743 657 3707 9746 9748
subst 9742 9400 9391 9409 9749
refl 750
law 9751
subst 9741 747 9391 9750 9752
subst 9734 9735 9725 9740 9753
refl 751
law 9755
subst 9733 750 9725 9754 9756
subst 9724 9726 9492 9732 9757
refl 752
law 9759
subst 9723 751 9492 9758 9760
subst 9490 9696 9494 9721 9761
subst 9490 9494 9347 9695 9762
refl 753
law 9764
subst 9489 752 9347 9763 9765
subst 9343 9348 9337 9488 9766
subst 9342 753 9337 9767 9765
+ 9331 9391
+ 9328 9769
+ 9327 9770
+ 64 9771
+ 17 9772
+ 17 9351
+ 9355 9774
+ 9352 9775
+ 9350 9776
+ 3705 9777
+ 112 9778
= 9779 1
+ 17 9771
+ 64 9781
+ 112 9777
+ 3705 9783
= 9784 9367
= 9783 1
+ 17 9770
+ 9327 9787
+ 112 9776
+ 9350 9789
= 9790 9374
= 9789 1
+ 17 9769
+ 9328 9793
+ 112 9775
+ 9352 9795
= 9796 9381
= 9795 1
+ 9331 9392
+ 112 9774
+ 9355 9800
= 9801 9388
refl 9799
law 9803
subst 9802 9392 9333 9399 9804
+ 112 9388
+ 9355 113
= 9806 9807
spec 9396 9331 9397
spec 9808 9391 9809
subst 9798 9799 9334 9805 9810
refl 9794
law 9812
subst 9797 9793 9334 9811 9813
+ 112 9381
+ 9352 113
= 9815 9816
spec 9396 9328 9397
spec 9817 9769 9818
subst 9792 9794 9335 9814 9819
refl 9788
law 9821
subst 9791 9787 9335 9820 9822
+ 112 9374
+ 9350 113
= 9824 9825
spec 9396 9327 9397
spec 9826 9770 9827
subst 9786 9788 9336 9823 9828
refl 9782
law 9830
subst 9785 9781 9336 9829 9831
+ 112 9367
+ 3705 113
= 9833 9834
spec 9396 64 9397
spec 9835 9771 9836
subst 9780 9782 9337 9832 9837
= 9324 113
= 9323 1
+ 1 3739
+ 51 9841
* 9842 9391
* 5 127
+ 5 9844
+ 51 9845
* 9846 9774
= 9847 1
+ 9327 9518
+ 64 9849
+ 9391 9850
+ 9350 9520
+ 3705 9852
+ 9774 9853
= 9854 1
+ 9331 3707
+ 9328 9856
+ 9327 9857
+ 64 9858
+ 5 9859
+ 9355 9351
+ 9352 9861
+ 9350 9862
+ 3705 9863
+ 17 9864
= 9865 1
+ 5 9858
+ 64 9867
+ 17 9863
+ 3705 9869
= 9870 9367
= 9869 1
+ 5 9857
+ 9327 9873
+ 17 9862
+ 9350 9875
= 9876 9374
= 9875 1
+ 5 9856
+ 9328 9879
+ 17 9861
+ 9352 9881
= 9882 9381
+ 17 9388
+ 9355 25
= 9884 9885
spec 8950 9331 8951
spec 9886 3707 9887
refl 9880
law 9889
subst 9883 9879 9769 9888 9890
+ 17 9381
+ 9352 25
= 9892 9893
spec 8950 9328 8951
spec 9894 9856 9895
subst 9878 9880 9770 9891 9896
refl 9874
law 9898
subst 9877 9873 9770 9897 9899
+ 17 9374
+ 9350 25
= 9901 9902
spec 8950 9327 8951
spec 9903 9857 9904
subst 9872 9874 9771 9900 9905
refl 9868
law 9907
subst 9871 9867 9771 9906 9908
+ 17 9367
+ 3705 25
= 9910 9911
spec 8950 64 8951
spec 9912 9858 9913
subst 9866 9868 9772 9909 9914
+ 3707 9850
+ 5 9916
+ 9351 9853
+ 17 9918
= 9919 25
= 9918 1
+ 3707 9849
+ 64 9922
+ 9351 9852
+ 3705 9924
= 9925 9367
= 9924 1
+ 3707 9518
+ 9327 9928
+ 9351 9520
+ 9350 9930
= 9931 9374
= 9930 1
+ 3707 9331
+ 9328 9934
+ 9351 9355
+ 9352 9936
= 9937 9381
spec 9407 9331 9408
refl 9935
law 9940
subst 9938 9934 9856 9939 9941
+ 9351 9381
+ 9352 9405
= 9943 9944
+ 8534 8
+ 8534 1
+ 5 9947
= 9946 9948
all 9949
spec 34 3707 2393
spec 9950 9328 9951
spec 9945 9331 9952
subst 9933 9935 9857 9942 9953
refl 9929
law 9955
subst 9932 9928 9857 9954 9956
+ 9351 9374
+ 9350 9405
= 9958 9959
spec 9950 9327 9951
spec 9960 9518 9961
subst 9927 9929 9858 9957 9962
refl 9923
law 9964
subst 9926 9922 9858 9963 9965
+ 9351 9367
+ 3705 9405
= 9967 9968
spec 9950 64 9951
spec 9969 9849 9970
subst 9921 9923 9859 9966 9971
refl 9917
law 9973
subst 9920 9916 9859 9972 9974
+ 9774 1
+ 17 9405
= 9976 9977
spec 8608 3707 8609
spec 9978 9850 9979
subst 9855 9917 9860 9975 9980
subst 9855 9860 9772 9915 9981
* 51 9391
* 9841 9391
+ 9983 9984
* 51 9774
* 9845 9774
+ 9986 9987
= 9988 1
+ 9391 9984
+ 9774 9987
= 9991 9976
= 9987 1
+ 9327 9331
+ 9725 9994
+ 9350 9355
+ 9727 9996
= 9997 1
+ 9328 9994
+ 64 9999
+ 9352 9996
+ 3705 10001
= 10002 9367
+ 9352 9374
+ 9350 9381
= 10004 10005
+ 9448 1
+ 5 10007
= 9451 10008
all 10009
spec 34 9328 2393
spec 10010 9327 10011
spec 10006 9331 10012
refl 10000
law 10014
subst 10003 9999 9849 10013 10015
spec 9730 9994 9731
subst 9998 10000 9850 10016 10017
* 3739 9391
+ 9735 10019
* 5 9774
* 9844 9774
+ 10021 10022
= 10023 1
+ 9725 10019
+ 9727 10022
= 10026 9728
= 10022 1
* 3739 5
* 3739 3707
+ 10029 10030
* 9844 17
* 9844 9351
+ 10032 10033
= 10034 1
+ 9327 10030
+ 9350 10033
= 10037 9374
= 10033 1
* 112 3707
* 1 10040
* 127 9351
* 5 10042
= 10043 59
= 10042 1
* 657 112
* 2704 127
= 10047 9192
refl 10046
law 10049
subst 10048 657 3707 9746 10050
= 1 10047
* 2704 1
* 127 601
= 10053 10054
all 9212
spec 86 112 2393
spec 10056 17 10057
spec 10055 112 10058
subst 10052 10046 10040 10059 10050
subst 10045 10046 9574 10051 10060
subst 10045 9574 9330 9588 10061
refl 10041
law 10063
subst 10044 10040 9330 10062 10064
* 9844 1
* 5 2794
= 10066 10067
spec 85 112 9197
spec 10068 3707 10069
subst 10039 10041 9331 10065 10070
refl 10036
law 10072
subst 10038 10030 9331 10071 10073
+ 1 10033
= 10034 10075
= 10032 1
* 1 148
* 5 146
= 10079 59
spec 9744 5 9745
refl 10078
law 10082
subst 10080 148 9326 10081 10083
spec 10068 5 10069
subst 10077 10078 9327 10084 10085
refl 10031
law 10087
subst 10076 10029 9327 10086 10088
subst 10035 10036 9994 10074 10089
* 9844 25
+ 10032 10066
= 10091 10092
* 3700 8
* 3700 5
* 3700 1
+ 10095 10096
= 10094 10097
all 10098
spec 74 3739 2393
spec 10099 5 10100
spec 10093 3707 10101
subst 10028 10031 9994 10090 10102
refl 10025
law 10104
subst 10027 10019 9994 10103 10105
+ 1 10022
= 10023 10107
refl 10020
law 10109
subst 10108 9735 9725 9740 10110
subst 10024 10025 9995 10106 10111
* 9845 1
+ 59 10066
= 10113 10114
spec 79 3739 8781
spec 10115 9391 10116
subst 9993 10020 9995 10112 10117
subst 9993 9995 9850 10018 10118
refl 9990
law 10120
subst 9992 9984 9850 10119 10121
+ 1 9987
= 9988 10123
= 9986 1
* 51 3707
+ 358 10126
* 51 9351
+ 5919 10128
= 10129 1
+ 5 10126
+ 17 10128
= 10132 25
spec 56 3707 2393
refl 10131
law 10135
subst 10133 10126 3707 10134 10136
+ 1 10128
= 10129 10138
spec 56 5 2393
refl 10127
law 10141
subst 10139 358 5 10140 10142
subst 10130 10131 9391 10137 10143
* 51 25
+ 5919 55
= 10145 10146
* 51 8
+ 358 55
= 10148 10149
all 10150
spec 74 51 2393
spec 10151 5 10152
spec 10147 3707 10153
subst 10125 10127 9391 10144 10154
refl 9985
law 10156
subst 10124 9983 9391 10155 10157
subst 9989 9990 9851 10122 10158
* 9846 1
+ 55 10113
= 10160 10161
spec 8868 9841 8869
spec 10162 9391 10163
subst 9848 9985 9851 10159 10164
subst 9848 9851 9772 9982 10165
* 9842 747
* 9846 9322
= 10168 10160
refl 10167
law 10170
subst 10169 747 9391 9750 10171
* 1 9322
= 9323 10173
= 878 1
+ 9841 51
+ 9845 51
= 10177 1
+ 51 3739
+ 1 10179
+ 5 428
= 10181 2539
spec 34 1 2393
spec 33 51 10183
spec 10182 3739 10184
+ 3739 51
+ 1 10186
+ 9844 51
+ 5 10188
= 10189 8
+ 9844 1
+ 1 9844
= 10191 10192
spec 15 3739 2393
spec 10193 51 10194
refl 10187
law 10196
subst 10190 10186 10179 10195 10197
+ 9845 1
+ 5 10191
= 10199 10200
spec 22 3739 8650
spec 10201 51 10202
subst 10178 10187 10180 10198 10203
subst 10178 10180 9842 10185 10204
s 9841
= 1 10177
+ 9841 0
s 10208
+ 9845 0
s 10210
= 10211 193
add0 9841
law 10213
refl 10209
law 10215
subst 10212 10208 9841 10214 10216
addS 9841 0
law 10218
subst 10178 10209 10206 10217 10219
refl 10176
law 10221
subst 10207 10176 10206 10220 10222
= 878 193
= 246 1
* 9493 1
* 2521 5
= 10227 1
+ 55 601
+ 358 9549
= 10230 1
+ 1 601
+ 5 9549
= 10233 8
spec 9744 1 9745
refl 10232
law 10236
subst 10234 601 3739 10235 10237
+ 1 9549
= 10230 10239
refl 10229
law 10241
subst 10240 55 1 9257 10242
subst 10231 10232 9841 10238 10243
* 2521 1
+ 55 2794
= 10245 10246
spec 8868 112 8869
spec 10247 1 10248
subst 10228 10229 9841 10244 10249
= 246 64
refl 266
law 10252
subst 10251 261 9493 9718 10253
subst 10225 10226 9841 10250 10254
refl 746
law 10256
subst 10224 266 9841 10255 10257
subst 10175 10206 10176 10223 10258
subst 10175 10176 9842 10205 10259
refl 748
law 10261
subst 10174 746 9842 10260 10262
subst 9840 10167 9843 10172 10263
subst 9840 9843 9772 10166 10264
refl 749
law 10266
subst 9839 748 9772 10265 10267
subst 9325 9773 9337 9838 10268
subst 9325 9337 753 9768 10269
gen 10270
gen 10271
gen 10272
gen 10273
mp 758 9321 10274
intro 10275
imp 727 8064
all 10277
imp 10278 89
all 10279
imp 10280 89
imp 204 10281
all 10282
spec 10282 1 2393
spec 92 1 2393
mp 92 10284 10285
intro 10286
imp 278 8064
all 10288
imp 10289 89
all 10290
imp 10291 89
imp 234 10292
imp 10282 10293
all 10294
= 7 0
imp 10296 89
all 10297
imp 10298 89
imp 10299 736
all 10300
imp 10301 89
all 10302
imp 10303 89
imp 97 10304
ind 10282
* 6 112
s 10307
* 10308 1
* 294 0
s 10310
= 10309 10311
imp 10312 89
all 10313
imp 10314 89
imp 10299 10315
all 10316
spec 10302 0 2393
spec 181 1 2393
imp 97 186
imp 376 10320
imp 108 6010
imp 1267 10322
all 10323
spec 125 193 2393
spec 10324 0 10325
spec 10321 1 10326
mp 10299 10327 2393
spec 97 1 2393
mp 97 10328 10329
mp 180 10319 10330
intro 10331
dne 10332
intro 10333
gen 10334
mp 10317 10318 10335
intro 10336
intro 10337
mp 10305 10306 10338
spec 8003 5 8004
mp 102 10340 8006
mp 234 10341 2393
mp 204 2393 10342
= 7 238
imp 10344 89
all 10345
imp 10346 89
* 7491 17
s 10348
= 8074 10349
imp 10350 89
all 10351
imp 10352 89
imp 10347 10353
all 10354
imp 10355 89
all 10356
imp 10357 89
* 688 5
= 10359 8279
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
= 113 112
imp 10366 89
all 10367
imp 10368 89
* 802 5
= 10370 8291
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 1471 10377
imp 8226 10378
imp 7489 10379
imp 7482 10380
imp 7027 7539
imp 592 10382
all 10383
* 897 5
s 8317
= 10385 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 234 10393
imp 2576 10394
imp 10384 10395
imp 7535 10396
all 10397
= 428 494
imp 10399 89
all 10400
imp 10401 89
= 59 902
imp 10403 89
all 10404
imp 10405 89
imp 672 10406
imp 592 10407
all 10408
* 930 5
* 6738 1
s 10411
= 10410 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 234 10419
imp 683 10420
imp 10409 10421
imp 10402 10422
all 10423
all 10424
spec 704 112 2393
spec 10425 17 10426
spec 10398 17 10427
spec 10381 5 10428
mp 668 10429 2393
mp 679 10430 2393
spec 92 17 2393
mp 10369 10431 10432
mp 952 10433 2393
= 7 241
imp 10435 89
all 10436
imp 10437 89
* 8422 17
s 10439
= 8450 10440
imp 10441 89
all 10442
imp 10443 89
imp 10438 10444
all 10445
imp 10446 89
all 10447
imp 10448 89
= 7 458
imp 10450 89
all 10451
imp 10452 89
* 7756 1
* 7787 17
s 10455
= 10454 10456
imp 10457 89
all 10458
imp 10459 89
imp 10453 10460
all 10461
imp 10462 89
all 10463
imp 10464 89
* 127 10440
+ 10466 17
* 8422 10467
s 10468
= 8450 10469
imp 10470 89
all 10471
imp 10472 89
imp 10438 10473
all 10474
* 17 8279
+ 10476 1
spec 10463 10477 2393
* 930 1
= 10479 5
imp 10480 89
all 10481
imp 10482 89
s 8524
* 8128 10484
* 112 10484
+ 10486 5
* 7491 10487
s 10488
= 1 10469
* 8422 1
s 10491
* 127 10492
+ 10493 1
* 8422 10494
s 10495
* 8424 10492
= 10496 10497
* 7787 1
s 10499
* 5 10500
+ 10501 1
* 7787 10502
s 10503
* 7787 5
s 10505
* 10506 10500
= 10504 10507
all 10508
spec 715 7491 2393
spec 10509 112 10510
spec 10498 5 10511
refl 10489
law 10513
subst 10490 10489 10485 10512 10514
= 1 127
imp 10516 89
* 8424 10440
= 8450 10518
imp 10519 89
all 10520
imp 10521 89
* 7787 240
s 10523
= 10479 10524
imp 10525 89
all 10526
imp 10527 89
* 10524 5
= 10479 10529
imp 10530 89
all 10531
imp 10532 89
imp 10528 10533
= 8374 17
imp 10535 89
all 10536
imp 10537 89
= 8374 69
imp 10539 89
all 10540
imp 10541 89
imp 10538 10542
all 10543
* 193 457
s 10545
spec 612 10546 2393
spec 10544 8128 10547
spec 10534 10484 10548
= 10454 10524
imp 10550 89
all 10551
imp 10552 89
imp 2068 10553
spec 10554 1 2393
spec 210 1 2393
spec 209 127 10556
spec 615 1 2393
spec 614 127 10558
mp 10438 10559 2393
mp 3517 10557 10560
mp 10517 10561 2393
mp 1789 10555 10562
mp 8454 10549 10563
mp 10522 2393 10564
intro 10565
* 7787 112
s 10567
* 10524 10568
= 10454 10569
imp 10570 89
all 10571
imp 10572 89
subst 2796 1 127 2393 2979
* 458 902
s 10575
* 10576 1
= 10577 5
imp 10578 89
all 10579
imp 10580 89
* 10484 8128
= 1 10518
* 8424 1
* 1 8424
= 10584 10585
spec 66 8128 2393
spec 10586 10484 10587
refl 10485
law 10589
subst 10583 10485 10582 10588 10590
* 6708 1
= 10592 10440
imp 10593 89
all 10594
imp 10595 89
= 10577 10568
imp 10597 89
all 10598
imp 10599 89
* 10568 5
= 10577 10601
imp 10602 89
all 10603
imp 10604 89
imp 10600 10605
* 1022 935
s 10607
* 10608 1
= 10609 17
imp 10610 89
all 10611
imp 10612 89
= 10609 69
imp 10614 89
all 10615
imp 10616 89
imp 10613 10617
all 10618
spec 612 6679 2393
spec 10619 10484 10620
spec 10606 8128 10621
* 6679 17
= 10623 10484
spec 10594 17 2393
mp 10624 10625 2393
intro 10626
mp 10596 10622 10627
subst 10581 10582 10485 10591 10628
subst 10573 127 1 10574 10629
mp 10522 2393 10630
intro 10631
mp 10517 10566 10632
intro 10633
dne 10634
subst 10483 10485 10489 10515 10635
intro 10636
gen 10637
mp 10475 10478 10638
intro 10639
mp 10465 2393 10640
intro 10641
gen 10642
mp 10362 2393 10643
intro 10644
dne 10645
mp 10449 2393 10646
intro 10647
gen 10648
mp 10365 10434 10649
intro 10650
dne 10651
mp 10358 2393 10652
intro 10653
gen 10654
mp 10280 10343 10655
intro 10656
dne 10657
intro 10658
intro 10659
gen 10660
mp 10295 10339 10661
mp 10283 10287 10662
intro 10663
intro 10664
gen 10665
gen 10666
mp 745 10276 10667
intro 10668
s 148
* 17 10670
+ 10671 5
* 112 10672
s 10673
= 10674 1
* 17 17
* 5 10676
* 1 10677
* 1 17
+ 10679 3705
+ 10678 10680
+ 51 10681
s 657
* 10683 10670
= 1 10684
= 10684 1
+ 51 3705
+ 51 10679
* 10687 10688
+ 51 3707
+ 51 9326
* 10690 10691
= 10692 1
+ 10678 3705
+ 10688 10694
* 5 9330
+ 10696 3707
+ 10691 10697
= 10698 1
+ 10679 10694
+ 51 10700
+ 9326 10697
+ 51 10702
= 10703 428
+ 10696 1
+ 9326 10705
+ 9326 1
+ 10696 10707
= 10706 10708
+ 9349 8
+ 9349 1
+ 5 10711
= 10710 10712
all 10713
spec 34 10679 2393
spec 10714 10678 10715
spec 10709 3705 10716
refl 10701
law 10718
subst 10704 10700 10681 10717 10719
+ 10691 1
+ 51 10707
= 10721 10722
spec 2541 10679 2542
spec 10723 10694 10724
subst 10699 10701 10682 10720 10725
* 51 10688
* 3705 10688
+ 10727 10728
* 51 10691
* 3707 10691
+ 10730 10731
= 10732 1
+ 10688 10728
+ 10691 10731
= 10735 10721
= 10731 1
+ 3705 10678
+ 3707 1
+ 1 3707
= 10739 10740
spec 15 3705 2393
spec 10741 10678 10742
* 3705 10679
+ 9646 10744
* 3707 51
* 3707 9326
+ 10746 10747
= 10748 1
+ 3705 10744
+ 3707 10747
= 10751 10739
= 10747 1
* 1 10676
* 5 10754
* 5 9329
* 17 10756
= 10757 1
* 64 10676
spec 9655 10676 9656
* 59 10676
* 69 9329
* 1 9329
= 10762 10763
= 70 10679
spec 66 5 2393
spec 10765 1 10766
refl 10761
law 10768
subst 10764 59 64 10767 10769
= 1 10762
spec 3731 1 3732
spec 84 10676 10772
subst 10771 10761 10755 10773 10769
subst 10758 10761 10759 10770 10774
subst 10758 10759 10678 10760 10775
* 17 10679
* 5 10777
* 112 9326
* 17 10779
= 10780 70
= 10779 1
* 10679 17
* 9326 1
* 5 601
= 10784 10785
spec 85 17 9197
spec 10786 17 10787
* 70 17
* 148 112
= 10790 3739
spec 3762 1 3763
refl 10789
law 10793
subst 10791 70 10679 10792 10794
= 1 10790
spec 9585 1 9586
spec 3730 17 10797
subst 10796 10789 10777 10798 10794
subst 10782 10789 10783 10795 10799
subst 10782 10783 10754 10788 10800
refl 10778
law 10802
subst 10781 10777 10754 10801 10803
spec 3773 10679 3774
subst 10753 10778 10755 10804 10805
subst 10753 10755 10678 10776 10806
refl 10750
law 10808
subst 10752 10744 10678 10807 10809
+ 1 10747
= 10748 10811
spec 53 3705 2393
refl 10745
law 10814
subst 10812 9646 3705 10813 10815
subst 10749 10750 10738 10810 10816
* 3707 428
+ 10746 3771
= 10818 10819
* 9351 8
* 9351 5
+ 10822 9579
= 10821 10823
all 10824
spec 74 3705 2393
spec 10825 51 10826
spec 10820 10679 10827
subst 10737 10745 10738 10817 10828
subst 10737 10738 10694 10743 10829
refl 10734
law 10831
subst 10736 10728 10694 10830 10832
+ 1 10731
= 10732 10834
= 10730 1
* 51 51
* 51 10679
+ 10837 10838
* 51 9326
+ 10837 10840
= 10841 1
+ 51 10838
+ 51 10840
= 10844 428
spec 56 10679 2393
refl 10843
law 10847
subst 10845 10838 10679 10846 10848
+ 1 10840
= 10841 10850
spec 56 51 2393
refl 10839
law 10853
subst 10851 10837 51 10852 10854
subst 10842 10843 10688 10849 10855
* 51 428
+ 10837 55
= 10857 10858
spec 10151 51 10152
spec 10859 10679 10860
subst 10836 10839 10688 10856 10861
refl 10729
law 10863
subst 10835 10727 10688 10862 10864
subst 10733 10734 10695 10833 10865
* 10690 1
+ 55 3771
= 10867 10868
spec 8868 3705 8869
spec 10869 10688 10870
subst 10693 10729 10695 10866 10871
subst 10693 10695 10682 10726 10872
* 10687 706
* 10690 10670
= 10875 10867
= 10670 1
+ 10679 51
+ 1 9326
= 10707 10879
spec 15 10679 2393
spec 10880 51 10881
s 10679
+ 9326 51
= 1 10884
= 10884 1
+ 10679 0
s 10887
+ 9326 0
s 10889
= 10890 193
add0 10679
law 10892
refl 10888
law 10894
subst 10891 10887 10679 10893 10895
addS 10679 0
law 10897
subst 10886 10888 10883 10896 10898
refl 10878
law 10900
subst 10885 10878 10883 10899 10901
= 10670 193
refl 706
law 10904
subst 10903 70 10679 10792 10905
subst 10877 10883 10878 10902 10906
subst 10877 10878 10688 10882 10907
refl 10874
law 10909
subst 10876 706 10688 10908 10910
* 1 10670
= 10684 10912
= 10683 1
+ 3705 51
spec 10741 51 10742
s 3705
+ 3707 51
= 1 10918
= 10918 1
+ 3705 0
s 10921
+ 3707 0
s 10923
= 10924 193
add0 3705
law 10926
refl 10922
law 10928
subst 10925 10921 3705 10927 10929
addS 3705 0
law 10931
subst 10920 10922 10917 10930 10932
refl 10915
law 10934
subst 10919 10915 10917 10933 10935
= 10683 193
refl 711
law 10938
subst 10937 69 3705 3764 10939
subst 10914 10917 10915 10936 10940
subst 10914 10915 10687 10916 10941
refl 712
law 10943
subst 10913 711 10687 10942 10944
subst 10686 10874 10689 10911 10945
subst 10686 10689 10682 10873 10946
subst 10685 712 10682 10947 10944
+ 10681 51
+ 9326 3707
+ 10696 10950
+ 10951 51
= 10952 1
+ 51 10680
+ 10678 10954
+ 10696 428
+ 51 10705
= 10956 10957
* 17 9354
+ 10959 8
+ 10959 1
+ 5 10961
= 10960 10962
all 10963
spec 34 10678 2393
spec 10964 51 10965
spec 10958 10680 10966
+ 10680 51
+ 10678 10968
+ 10950 51
+ 10696 10970
= 10971 10705
= 10970 1
+ 10679 10687
+ 9326 428
= 10975 10722
spec 10714 51 10715
spec 10976 3705 10977
+ 10679 10915
+ 9326 10918
= 10980 10707
refl 10979
law 10982
subst 10981 10915 10687 10916 10983
+ 10950 1
+ 9326 10739
= 10985 10986
+ 9349 5
+ 10988 1
= 10989 10710
all 10990
spec 23 10679 2393
spec 10991 3705 10992
spec 10987 51 10993
subst 10973 10979 10974 10984 10994
subst 10973 10974 10954 10978 10995
refl 10969
law 10997
subst 10972 10968 10954 10996 10998
+ 10951 1
+ 10696 10985
= 11000 11001
+ 10959 5
+ 11003 1
= 11004 10960
all 11005
spec 23 10678 2393
spec 11006 10680 11007
spec 11002 51 11008
subst 10953 10969 10955 10999 11009
subst 10953 10955 10682 10967 11010
s 10681
= 1 10952
+ 10681 0
s 11014
+ 10951 0
s 11016
= 11017 193
add0 10681
law 11019
refl 11015
law 11021
subst 11018 11014 10681 11020 11022
addS 10681 0
law 11024
subst 10953 11015 11012 11023 11025
refl 10949
law 11027
subst 11013 10949 11012 11026 11028
= 10674 193
= 10673 1
* 1 3705
+ 11032 5
+ 1 11033
* 17 11034
* 5 3707
+ 11036 17
+ 5 11037
* 112 11038
= 11039 1
* 17 11033
+ 70 11041
* 112 11037
+ 148 11043
= 11044 1
+ 10679 11041
+ 9326 11043
= 11047 10707
= 11043 1
* 17 11032
+ 11050 69
* 112 11036
+ 11052 657
= 11053 1
+ 10678 69
+ 10696 657
= 11056 10705
refl 11055
law 11058
subst 11057 69 3705 3764 11059
+ 1 657
= 11053 11061
= 11052 1
* 17 3705
* 1 11064
* 5 10040
= 11066 59
= 10040 1
* 3705 17
spec 3773 17 3774
* 69 17
= 10046 3739
refl 11071
law 11073
subst 11072 69 3705 3764 11074
= 1 10046
* 657 1
* 112 70
= 11077 11078
spec 9585 5 9586
spec 11079 17 11080
subst 11076 11071 11064 11081 11074
subst 11068 11071 11069 11075 11082
subst 11068 11069 10677 11070 11083
refl 11065
law 11085
subst 11067 11064 10677 11084 11086
* 10679 3705
spec 10786 3705 10787
* 70 3705
* 148 3707
= 11091 9328
refl 11090
law 11093
subst 11092 70 10679 10792 11094
= 1 11091
spec 3730 3705 10797
subst 11096 11090 11050 11097 11094
subst 11063 11090 11088 11095 11098
subst 11063 11088 11065 11089 11099
subst 11063 11065 10678 11087 11100
refl 11051
law 11102
subst 11062 11050 10678 11101 11103
subst 11054 11055 10694 11060 11104
+ 11036 1
* 112 11106
+ 11052 601
= 11107 11108
spec 9552 11032 9553
spec 11109 5 11110
subst 11049 11051 10694 11105 11111
refl 11046
law 11113
subst 11048 11041 10694 11112 11114
+ 1 11043
= 11044 11116
refl 11042
law 11118
subst 11117 70 10679 10792 11119
subst 11045 11046 10700 11115 11120
spec 9552 1 9553
spec 8717 11033 11122
subst 11040 11042 10700 11121 11123
subst 11040 10700 10681 10717 11124
= 10673 601
= 10672 1
+ 11033 1
+ 11037 5
= 11129 1
+ 11032 13
+ 11036 8
+ 5 11106
= 11132 11133
* 17 9351
+ 11135 8
+ 11135 1
+ 5 11137
= 11136 11138
all 11139
spec 34 11032 2393
spec 11140 1 11141
spec 11134 5 11142
+ 11032 8
+ 11036 18
= 11145 11106
refl 11144
law 11147
subst 11146 8 13 8908 11148
+ 11037 1
+ 11036 25
= 11150 11151
+ 11135 5
+ 11153 1
= 11154 11136
all 11155
spec 23 11032 2393
spec 11156 5 11157
spec 11152 1 11158
subst 11130 11144 11131 11149 11159
subst 11130 11131 11034 11143 11160
= 10672 13
= 10671 1
* 5 10688
* 17 10691
= 11165 1
+ 5 11032
spec 8037 11032 8038
* 5 10679
+ 8701 11169
* 17 9326
+ 8704 11171
= 11172 1
+ 5 11169
+ 17 11171
= 11175 25
= 11171 1
* 64 17
spec 9655 17 9656
* 59 17
* 69 112
= 11181 3739
refl 11180
law 11183
subst 11182 59 64 10767 11184
= 1 11181
spec 84 17 10772
subst 11186 11180 11169 11187 11184
subst 11177 11180 11178 11185 11188
subst 11177 11178 11032 11179 11189
refl 11174
law 11191
subst 11176 11169 11032 11190 11192
+ 1 11171
= 11172 11194
refl 11170
law 11196
subst 11195 8701 5 8727 11197
subst 11173 11174 11167 11193 11198
spec 8734 10679 8735
subst 11166 11170 11167 11199 11200
subst 11166 11167 11033 11168 11201
= 10671 70
refl 707
law 11204
subst 11203 706 10688 10908 11205
subst 11163 11164 11033 11202 11206
refl 708
law 11208
subst 11162 707 11033 11207 11209
subst 11127 11128 11034 11161 11210
refl 709
law 11212
subst 11126 708 11034 11211 11213
subst 11031 11035 10681 11125 11214
refl 710
law 11216
subst 11030 709 10681 11215 11217
subst 10675 11012 10949 11029 11218
subst 10675 10949 10682 11011 11219
subst 10675 10682 712 10948 11220
gen 11221
gen 11222
gen 11223
mp 716 10669 11224
intro 11225
* 6025 5
* 6679 1
s 11228
= 11227 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
= 58 240
imp 11237 89
all 11238
spec 7488 193 2393
spec 432 1 2393
mp 432 11240 11241
imp 848 186
imp 3377 11243
spec 10324 17 10325
spec 11244 112 11245
+ 193 5
= 11247 17
spec 725 5 2393
+ 6 17
= 11250 1
+ 51 13
+ 168 5
= 1 11253
= 11253 1
+ 51 17
+ 11256 5
= 11257 1
+ 51 18
= 11259 428
refl 2539
law 11261
subst 11260 8 13 8908 11262
+ 11256 1
+ 51 25
= 11264 11265
spec 2541 5 2542
spec 11266 1 11267
subst 11258 2539 11252 11263 11268
= 11253 13
= 168 1
+ 5 51
spec 8037 51 8038
+ 17 51
= 1 11274
= 11274 1
s 2674
+ 17 0
s 11278
= 11279 193
add0 5
law 11281
refl 11277
law 11283
subst 11280 2674 5 11282 11284
addS 5 0
law 11286
subst 11276 11277 6 11285 11287
refl 11272
law 11289
subst 11275 11272 6 11288 11290
subst 11271 11272 2537 11273 11291
refl 7
law 11293
subst 11270 6 2537 11292 11294
subst 11255 2538 11252 11269 11295
subst 11254 7 11252 11296 11294
+ 428 5
spec 2541 1 2542
spec 2540 5 11299
= 11250 42
= 6 1
+ 1 51
spec 15 1 2393
spec 14 51 11304
= 1 11272
= 11272 1
s 2665
= 11277 193
refl 11308
law 11310
subst 11309 2665 1 2681 11311
addS 1 0
law 11313
subst 11307 11308 193 11312 11314
refl 11303
law 11316
subst 11306 11303 193 11315 11317
subst 11302 11303 428 11305 11318
refl 11247
law 11320
subst 11301 193 428 11319 11321
subst 11251 11298 11252 11300 11322
subst 11251 11252 7 11297 11323
subst 11251 7 17 2393 11324
mp 11248 11249 11325
intro 11326
mp 727 11246 11327
mp 1311 11328 2393
mp 1471 11242 11329
* 7638 5
s 10592
= 11331 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
* 6025 1
* 6024 6024
* 6024 11341
s 11342
= 11340 11343
imp 11344 89
all 11345
= 428 6024
imp 11347 89
all 11348
imp 11349 89
spec 655 684 2393
spec 5518 240 5519
mp 5508 11352 5521
mp 7535 11353 2393
mp 11350 11351 11354
* 241 902
s 11356
* 11357 5
s 10577
= 11358 11359
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
* 238 17
* 238 7637
* 11367 11368
+ 11369 5
* 7638 11370
= 11371 11332
imp 11372 89
all 11373
imp 11374 89
* 261 6024
* 5282 11376
+ 11377 1
spec 11364 11378 2393
* 6025 11378
* 6679 11377
s 11381
= 11380 11382
spec 11373 11377 2393
= 11371 1
* 6025 11377
+ 11386 11340
* 7638 11369
+ 11388 11331
= 11389 1
+ 11386 11343
* 7637 7637
* 7637 11392
s 11393
+ 11388 11394
= 11395 1
* 801 11377
s 11397
+ 11386 11398
* 6592 11369
s 11400
+ 11388 11401
= 11402 1
+ 6025 801
* 11404 11377
s 11405
+ 7638 6592
* 11407 11369
s 11408
* 1 11369
s 11410
= 11409 11411
= 1 6708
= 6708 1
+ 261 168
* 11415 457
s 11416
+ 238 261
* 11418 494
s 11419
= 11420 1
+ 6024 801
s 11422
= 1 11407
+ 7638 1
+ 7637 1
s 11426
= 11425 11427
spec 11 6024 2393
spec 11428 801 11429
refl 11404
law 11431
subst 11424 11404 11423 11430 11432
= 11420 193
* 11418 1
+ 249 266
= 11435 11436
+ 241 5
* 11438 1
* 241 1
+ 11440 59
= 11439 11441
all 11442
spec 80 261 2393
spec 11443 168 11444
spec 11437 457 11445
refl 11417
law 11447
subst 11434 11416 11422 11446 11448
subst 11421 11423 11404 11433 11449
s 4731
= 6708 11451
+ 261 17
s 11453
= 1 11418
addS 261 17
law 11456
refl 11415
law 11458
subst 11455 11415 11454 11457 11459
= 241 193
+ 238 112
= 1 11462
refl 11453
law 11464
subst 11463 11453 127 2393 11465
refl 238
law 11467
subst 11461 127 11453 11466 11468
subst 8875 11454 11415 11460 11469
refl 6679
law 11471
subst 11452 238 11415 11470 11472
subst 11414 11417 11404 11450 11473
subst 11413 6679 11404 11474 11472
refl 11406
law 11476
subst 11412 11404 6679 11475 11477
+ 11386 11397
s 11479
+ 11388 11400
s 11481
= 11482 193
= 1 11408
* 11407 1
* 7638 1
* 6592 1
+ 11486 11487
= 11485 11488
+ 11357 5
* 11490 1
* 11357 1
+ 11492 59
= 11491 11493
all 11494
spec 80 6025 2393
spec 11495 801 11496
spec 11489 11377 11497
refl 11405
law 11499
subst 11484 11405 11479 11498 11500
refl 11480
law 11502
subst 11483 11479 11405 11501 11503
addS 11386 11397
law 11505
subst 11403 11480 11406 11504 11506
subst 11403 11406 11382 11478 11507
+ 11388 193
= 11395 11509
= 1 11400
= 11400 1
* 168 5282
* 457 11376
* 11513 11514
* 494 11368
* 1 11516
= 11517 11393
* 261 11367
= 1 11519
= 11519 1
* 261 377
* 238 5743
= 11523 249
refl 11522
law 11525
subst 11524 377 457 2393 11526
+ 11036 9326
+ 3705 11528
+ 5 11529
= 1 11523
= 11523 1
+ 5 3705
* 9493 11533
* 2521 9332
= 11535 1
+ 11533 11528
+ 9332 1
+ 17 10739
= 11538 11539
spec 8608 3705 8609
spec 11540 11528 11541
* 51 11533
* 112 11533
+ 11543 11544
* 51 9332
* 127 9332
+ 11546 11547
= 11548 1
+ 11533 11544
+ 9332 11547
= 11551 11538
= 11547 1
+ 9326 11036
+ 1 9349
= 10711 11555
spec 15 9326 2393
spec 11556 11036 11557
* 112 3705
+ 148 11559
* 127 3707
+ 146 11561
= 11562 1
+ 9326 11559
+ 9349 11561
= 11565 10711
= 11561 1
* 5 657
* 17 2704
= 11569 70
refl 11568
law 11571
subst 11570 657 3707 9746 11572
* 9326 17
* 9349 1
* 17 2794
= 11575 11576
spec 3731 112 3732
spec 11577 17 11578
* 148 17
* 146 112
= 11581 3739
refl 11580
law 11583
subst 11582 148 9326 10081 11584
= 1 11581
* 146 1
* 127 70
= 11587 11588
spec 10056 5 10057
spec 11589 17 11590
subst 11586 11580 11559 11591 11584
subst 11567 11580 11574 11585 11592
subst 11567 11574 11568 11579 11593
subst 11567 11568 11036 11573 11594
refl 11564
law 11596
subst 11566 11559 11036 11595 11597
+ 1 11561
= 11562 11599
refl 11560
law 11601
subst 11600 148 9326 10081 11602
subst 11563 11564 11554 11598 11603
* 127 25
+ 146 2794
= 11605 11606
* 240 8
+ 3735 8862
= 11608 11609
all 11610
spec 74 112 2393
spec 11611 5 11612
spec 11607 3705 11613
subst 11553 11560 11554 11604 11614
subst 11553 11554 11528 11558 11615
refl 11550
law 11617
subst 11552 11544 11528 11616 11618
+ 1 11547
= 11548 11620
= 11546 1
* 51 3705
+ 358 11623
+ 5919 10126
= 11625 1
+ 5 11623
+ 17 10126
= 11628 25
spec 56 3705 2393
refl 11627
law 11631
subst 11629 11623 3705 11630 11632
+ 1 10126
= 11625 11634
refl 11624
law 11636
subst 11635 358 5 10140 11637
subst 11626 11627 11533 11633 11638
spec 10147 3705 10153
subst 11622 11624 11533 11639 11640
refl 11545
law 11642
subst 11621 11543 11533 11641 11643
subst 11549 11550 11537 11619 11644
spec 10247 11533 10248
subst 11536 11545 11537 11645 11646
subst 11536 11537 11530 11542 11647
* 9493 377
* 2521 5743
= 11650 10245
= 5743 1
* 11256 5
* 9493 17
= 11654 1
+ 358 69
+ 5919 657
= 11657 1
+ 5 69
+ 17 657
= 11660 25
refl 11659
law 11662
subst 11661 69 3705 3764 11663
= 11657 11061
refl 11656
law 11666
subst 11665 358 5 10140 11667
subst 11658 11659 11533 11664 11668
= 10226 10229
spec 8868 17 8869
spec 11670 5 11671
subst 11655 11656 11533 11669 11672
= 5743 10679
= 261 1
spec 7138 51 7139
= 1 9700
= 9700 1
= 9705 193
add0 17
law 11680
refl 11279
law 11682
subst 11679 11278 17 11681 11683
addS 17 0
law 11685
subst 11678 11279 168 11684 11686
refl 11274
law 11688
subst 11677 11274 168 11687 11689
subst 11675 11274 11256 11676 11690
refl 377
law 11692
subst 11674 168 11256 11691 11693
subst 11652 11653 11533 11673 11694
refl 11649
law 11696
subst 11651 377 11533 11695 11697
* 1 5743
= 11523 11699
subst 11700 261 9493 9718 11526
subst 11532 11649 11534 11698 11701
subst 11532 11534 11530 11648 11702
subst 11531 11522 11530 11703 11526
+ 5 9326
* 11256 11705
+ 17 9349
* 9493 11707
= 11708 1
+ 3705 11036
+ 11705 11710
+ 3707 11135
+ 11707 11712
= 11713 1
+ 9326 11710
+ 5 11715
+ 9349 11712
+ 17 11717
= 11718 25
= 11717 1
+ 3705 11554
+ 9349 11135
+ 3707 11722
= 11723 10739
refl 11721
law 11725
subst 11724 11554 11528 11558 11726
+ 9349 10739
+ 3707 10711
= 11728 11729
+ 9464 8
+ 9464 1
+ 5 11732
= 11731 11733
all 11734
spec 34 9326 2393
spec 11735 3705 11736
spec 11730 11036 11737
subst 11720 11721 11529 11727 11738
refl 11716
law 11740
subst 11719 11715 11529 11739 11741
+ 11707 1
+ 17 10711
= 11743 11744
spec 8608 9326 8609
spec 11745 11710 11746
subst 11714 11716 11530 11742 11747
* 51 11705
* 17 11705
+ 11749 11750
* 51 11707
* 112 11707
+ 11752 11753
= 11754 1
+ 11705 11750
+ 11707 11753
= 11757 11743
= 11753 1
+ 69 11171
* 112 9349
+ 657 11761
= 11762 1
+ 3705 11171
+ 3707 11761
= 11765 10739
= 11761 1
* 3705 112
spec 3773 112 3774
* 657 127
= 11770 9192
refl 11181
law 11772
subst 11771 69 3705 3764 11773
= 1 11770
spec 11079 112 11080
subst 11775 11181 11171 11776 11773
subst 11767 11181 11768 11774 11777
subst 11767 11768 11036 11769 11778
refl 11764
law 11780
subst 11766 11171 11036 11779 11781
+ 1 11761
= 11762 11783
refl 11760
law 11785
subst 11784 69 3705 3764 11786
subst 11763 11764 11710 11782 11787
* 112 25
+ 657 601
= 11789 11790
spec 9552 5 9553
spec 11791 9326 11792
subst 11759 11760 11710 11788 11793
refl 11756
law 11795
subst 11758 11750 11710 11794 11796
+ 1 11753
= 11754 11798
= 11752 1
+ 358 10840
* 51 9349
+ 5919 11802
= 11803 1
+ 5 10840
+ 17 11802
= 11806 25
spec 56 9326 2393
refl 11805
law 11809
subst 11807 10840 9326 11808 11810
+ 1 11802
= 11803 11812
refl 11801
law 11814
subst 11813 358 5 10140 11815
subst 11804 11805 11705 11811 11816
spec 10147 9326 10153
subst 11800 11801 11705 11817 11818
refl 11751
law 11820
subst 11799 11749 11705 11819 11821
subst 11755 11756 11711 11797 11822
spec 11670 11705 11671
subst 11709 11751 11711 11823 11824
subst 11709 11711 11530 11748 11825
* 11256 5282
* 9493 11367
= 11828 10226
= 11367 1
* 9493 5
* 2521 17
= 11832 1
+ 358 148
+ 5919 146
= 11835 1
+ 5 148
+ 17 146
= 11838 25
refl 11837
law 11840
subst 11839 148 9326 10081 11841
+ 1 146
= 11835 11843
refl 11834
law 11845
subst 11844 358 5 10140 11846
subst 11836 11837 11705 11842 11847
spec 10247 5 10248
subst 11833 11834 11705 11848 11849
= 11367 10679
refl 5282
law 11852
subst 11851 261 9493 9718 11853
subst 11830 11831 11705 11850 11854
refl 11827
law 11856
subst 11829 5282 11705 11855 11857
* 1 11367
= 11519 11859
refl 11513
law 11861
subst 11860 168 11256 11691 11862
subst 11521 11827 11706 11858 11863
subst 11521 11706 11530 11826 11864
subst 11521 11530 11522 11704 11865
subst 11521 11522 6024 11527 11866
subst 11520 11513 6024 11867 11862
* 7637 1
= 11869 11393
= 1 11516
= 11516 1
* 457 261
* 11873 6024
* 494 238
* 11875 7637
* 1 7637
= 11876 11877
spec 4745 261 4746
refl 11874
law 11880
subst 11878 11873 6024 11879 11881
= 1 11876
* 11875 1
* 494 249
= 11884 11885
spec 4776 261 4777
spec 11886 6024 11887
subst 11883 11874 11514 11888 11881
subst 11872 11874 11341 11882 11889
refl 11514
law 11891
subst 11871 11514 11341 11890 11892
refl 11342
law 11894
subst 11870 11341 11514 11893 11895
subst 11518 6024 11513 11868 11896
* 11367 1
* 6592 11898
* 11519 3687
= 11899 11900
* 6638 59
* 902 1
* 246 11903
= 11902 11904
all 11905
* 241 17
* 11907 59
* 502 70
= 11908 11909
all 11910
all 11911
spec 663 168 2393
spec 11912 457 11913
spec 11906 5282 11914
spec 11901 11376 11915
subst 11512 11515 11342 11897 11916
refl 11397
law 11918
subst 11511 11397 11342 11917 11919
refl 11391
law 11921
subst 11510 11342 11397 11920 11922
subst 11396 11399 11382 11508 11923
+ 11388 1
= 11389 11925
refl 11387
law 11927
subst 11926 11340 11343 2393 11928
subst 11390 11391 11382 11924 11929
+ 11369 1
* 7638 11931
+ 11388 11486
= 11932 11933
* 11357 8
+ 11358 11492
= 11935 11936
all 11937
spec 74 6025 2393
spec 11938 11377 11939
spec 11934 1 11940
subst 11385 11387 11382 11930 11941
mp 11383 11384 11942
intro 11943
mp 11375 11379 11944
intro 11945
mp 11366 2393 11946
intro 11947
gen 11948
mp 11346 11355 11949
intro 11950
dne 11951
mp 11339 2393 11952
intro 11953
gen 11954
mp 11239 11330 11955
intro 11956
dne 11957
mp 11236 2393 11958
intro 11959
gen 11960
mp 233 2393 11961
intro 11962
dne 11963
intro 11964
intro 11965
intro 11966
intro 11967
gen 11968
gen 11969
gen 11970
gen 11971
mp 705 11226 11972
intro 11973
* 2704 69
= 11975 1
* 112 83
* 112 69
* 127 11978
= 11979 1
* 112 9654
* 146 148
= 1 11982
spec 11589 70 11590
refl 659
law 11985
subst 11983 659 11981 11984 11986
= 11979 2794
= 11978 1
* 17 148
= 1 11990
= 11990 1
= 11990 70
refl 9654
law 11994
subst 11993 70 10679 10792 11995
subst 11992 11169 11032 11190 11996
subst 11991 9654 11032 11997 11995
* 17 64
= 11559 1
* 1 69
= 11568 59
refl 12001
law 12003
subst 12002 69 3705 3764 12004
* 10679 5
spec 10786 5 10787
* 70 5
= 11580 10679
refl 12008
law 12010
subst 12009 70 10679 10792 12011
= 1 11580
spec 3730 5 10797
subst 12013 12008 11999 12014 12011
subst 12000 12008 12006 12012 12015
subst 12000 12006 12001 12007 12016
subst 12000 12001 11032 12005 12017
= 11978 601
refl 83
law 12020
subst 12019 59 64 10767 12021
subst 11989 11999 11032 12018 12022
subst 11989 11032 9654 11998 12023
refl 11977
law 12025
subst 11988 83 9654 12024 12026
subst 11980 11981 659 11987 12027
spec 10055 59 10058
subst 11976 11977 659 12028 12029
gen 12030
gen 12031
gen 12032
gen 12033
mp 664 11974 12034
intro 12035
spec 646 1 2393
mp 592 12037 2393
* 17 10676
s 12039
= 529 12040
imp 12041 89
all 12042
imp 12043 89
s 59
* 6 12045
= 12046 650
spec 12042 12045 2393
s 64
* 193 12049
* 1 1
* 1 12051
s 12052
= 12050 12053
subst 2706 5 193 2393 2792
* 6 5
s 12056
* 6270 12057
= 12058 1
+ 12051 12052
+ 12051 12060
+ 12051 12061
+ 1 12062
+ 1 12063
+ 1 12064
+ 51 12065
+ 51 12066
* 193 193
* 193 12068
s 12069
* 6 6
* 6 12071
s 12072
= 1 12073
= 12073 1
+ 12066 51
+ 648 649
+ 648 12077
+ 648 12078
+ 5 12079
+ 5 12080
+ 5 12081
+ 51 12082
+ 12083 51
= 12084 1
+ 12065 51
+ 51 12086
+ 12082 51
+ 51 12088
= 12089 428
= 12088 1
+ 51 12064
+ 1 12092
spec 10182 12064 10184
+ 12064 51
+ 1 12095
+ 12081 51
+ 5 12097
= 12098 8
= 12097 1
+ 51 12063
+ 1 12101
spec 10182 12063 10184
+ 12063 51
+ 1 12104
+ 12080 51
+ 5 12106
= 12107 8
= 12106 1
+ 51 12062
+ 1 12110
spec 10182 12062 10184
+ 12062 51
+ 1 12113
+ 12079 51
+ 5 12115
= 12116 8
= 12115 1
+ 51 12061
+ 12051 12119
+ 648 428
+ 648 1
+ 51 12122
= 12121 12123
+ 10676 8
+ 10676 1
+ 5 12126
= 12125 12127
all 12128
spec 34 12051 2393
spec 12129 51 12130
spec 12124 12061 12131
+ 12061 51
+ 12051 12133
+ 12078 51
+ 648 12135
= 12136 12122
= 12135 1
+ 51 12060
+ 12051 12139
spec 12124 12060 12131
+ 12060 51
+ 12051 12142
+ 12077 51
+ 648 12144
= 12145 12122
= 12144 1
+ 51 12052
+ 12051 12148
spec 12124 12052 12131
+ 12052 51
+ 12051 12151
+ 649 51
+ 648 12153
= 12154 12122
+ 649 1
+ 1 649
= 12156 12157
spec 15 12052 2393
spec 12158 51 12159
refl 12152
law 12161
subst 12155 12151 12148 12160 12162
+ 12077 1
+ 648 12156
= 12164 12165
+ 10676 5
+ 12167 1
= 12168 12125
all 12169
spec 23 12051 2393
spec 12170 12052 12171
spec 12166 51 12172
subst 12147 12152 12149 12163 12173
subst 12147 12149 12139 12150 12174
refl 12143
law 12176
subst 12146 12142 12139 12175 12177
+ 12078 1
+ 648 12164
= 12179 12180
spec 12170 12060 12171
spec 12181 51 12182
subst 12138 12143 12140 12178 12183
subst 12138 12140 12119 12141 12184
refl 12134
law 12186
subst 12137 12133 12119 12185 12187
+ 12079 1
+ 648 12179
= 12189 12190
spec 12170 12061 12171
spec 12191 51 12192
subst 12118 12134 12120 12188 12193
subst 12118 12120 12110 12132 12194
refl 12114
law 12196
subst 12117 12113 12110 12195 12197
+ 12080 1
+ 5 12189
= 12199 12200
spec 22 12062 8650
spec 12201 51 12202
subst 12109 12114 12111 12198 12203
subst 12109 12111 12101 12112 12204
refl 12105
law 12206
subst 12108 12104 12101 12205 12207
+ 12081 1
+ 5 12199
= 12209 12210
spec 22 12063 8650
spec 12211 51 12212
subst 12100 12105 12102 12208 12213
subst 12100 12102 12092 12103 12214
refl 12096
law 12216
subst 12099 12095 12092 12215 12217
+ 12082 1
+ 5 12209
= 12219 12220
spec 22 12064 8650
spec 12221 51 12222
subst 12091 12096 12093 12218 12223
subst 12091 12093 12066 12094 12224
refl 12087
law 12226
subst 12090 12086 12066 12225 12227
+ 12083 1
+ 51 12219
= 12229 12230
spec 2541 12065 2542
spec 12231 51 12232
subst 12085 12087 12067 12228 12233
s 12066
= 1 12084
+ 12066 0
s 12237
+ 12083 0
s 12239
= 12240 193
add0 12066
law 12242
refl 12238
law 12244
subst 12241 12237 12066 12243 12245
addS 12066 0
law 12247
subst 12085 12238 12235 12246 12248
refl 12076
law 12250
subst 12236 12076 12235 12249 12251
= 12073 193
= 12072 1
+ 1 12051
+ 1 12255
+ 51 12256
* 428 12257
+ 5 648
+ 5 12259
+ 51 12260
* 2537 12261
= 12262 1
+ 1 12061
+ 12257 12264
+ 5 12078
+ 12261 12266
= 12267 1
+ 12256 12264
+ 51 12269
+ 12260 12266
+ 51 12271
= 12272 428
= 12271 1
+ 12255 12264
+ 1 12275
+ 12259 12266
+ 5 12277
= 12278 8
= 12277 1
+ 12051 12264
+ 1 12281
+ 648 12266
+ 5 12283
= 12284 8
+ 648 8
+ 5 12122
= 12286 12287
spec 12129 1 12130
spec 12288 12061 12289
refl 12282
law 12291
subst 12285 12281 12063 12290 12292
+ 12259 1
= 12294 12287
spec 22 12051 8650
spec 12295 12264 12296
subst 12280 12282 12064 12293 12297
refl 12276
law 12299
subst 12279 12275 12064 12298 12300
+ 12260 1
+ 5 12294
= 12302 12303
spec 22 12255 8650
spec 12304 12264 12305
subst 12274 12276 12065 12301 12306
refl 12270
law 12308
subst 12273 12269 12065 12307 12309
+ 12261 1
+ 51 12302
= 12311 12312
spec 2541 12256 2542
spec 12313 12264 12314
subst 12268 12270 12066 12310 12315
* 51 12257
* 1 12257
+ 12317 12318
* 51 12261
* 5 12261
+ 12320 12321
= 12322 1
+ 12257 12318
+ 12261 12321
= 12325 12311
= 12321 1
* 1 12256
+ 52 12328
* 5 12260
+ 8701 12330
= 12331 1
+ 1 12328
+ 5 12330
= 12334 8
= 12330 1
* 1 12255
+ 12051 12337
* 5 12259
+ 648 12339
= 12340 12122
* 5 8
+ 648 59
= 12342 12343
spec 73 1 8755
spec 12344 12051 12345
refl 12338
law 12347
subst 12341 12337 12060 12346 12348
spec 12344 12255 12345
subst 12336 12338 12061 12349 12350
refl 12333
law 12352
subst 12335 12328 12061 12351 12353
+ 1 12330
= 12331 12355
refl 12329
law 12357
subst 12356 52 1 8763 12358
subst 12332 12333 12264 12354 12359
spec 8770 12256 8771
subst 12327 12329 12264 12360 12361
refl 12324
law 12363
subst 12326 12318 12264 12362 12364
+ 1 12321
= 12322 12366
= 12320 1
* 51 12256
+ 10837 12369
* 51 12260
+ 10837 12371
= 12372 1
+ 51 12369
+ 51 12371
= 12375 428
= 12371 1
* 51 12255
+ 55 12378
* 51 12259
+ 358 12380
= 12381 1
+ 1 12378
+ 5 12380
= 12384 8
= 12380 1
* 51 12051
+ 55 12387
* 51 648
+ 358 12389
= 12390 1
+ 1 12387
+ 5 12389
= 12393 8
spec 56 12051 2393
refl 12392
law 12396
subst 12394 12387 12051 12395 12397
+ 1 12389
= 12390 12399
refl 12388
law 12401
subst 12400 55 1 9257 12402
subst 12391 12392 12255 12398 12403
spec 10151 1 10152
spec 10150 12051 12405
subst 12386 12388 12255 12404 12406
refl 12383
law 12408
subst 12385 12378 12255 12407 12409
+ 1 12380
= 12381 12411
refl 12379
law 12413
subst 12412 55 1 9257 12414
subst 12382 12383 12256 12410 12415
spec 10150 12255 12405
subst 12377 12379 12256 12416 12417
refl 12374
law 12419
subst 12376 12369 12256 12418 12420
+ 1 12371
= 12372 12422
refl 12370
law 12424
subst 12423 10837 51 10852 12425
subst 12373 12374 12257 12421 12426
spec 10859 12256 10860
subst 12368 12370 12257 12427 12428
refl 12319
law 12430
subst 12367 12317 12257 12429 12431
subst 12323 12324 12265 12365 12432
spec 8868 1 8869
spec 8867 12257 12434
subst 12263 12319 12265 12433 12435
subst 12263 12265 12066 12316 12436
* 428 12068
* 2537 12071
= 12439 8865
= 12071 1
* 428 428
* 2537 2537
= 12443 1
+ 428 12255
spec 2540 12255 11299
* 1 428
+ 10857 12447
* 51 2537
* 5 2537
+ 12449 12450
= 12451 1
+ 428 12447
+ 2537 12450
= 12454 2538
= 12450 1
+ 52 12051
+ 8701 648
+ 1 648
= 12458 12459
refl 12457
law 12461
subst 12460 52 1 8763 12462
spec 8770 1 8771
subst 12456 12457 12255 12463 12464
refl 12453
law 12466
subst 12455 12447 12255 12465 12467
+ 1 12450
= 12451 12469
= 12449 1
+ 10837 358
= 12472 1
+ 51 55
+ 51 358
= 12475 428
refl 12474
law 12477
subst 12476 55 1 9257 12478
+ 1 358
= 12472 12480
refl 10858
law 12482
subst 12481 10837 51 10852 12483
subst 12473 12474 428 12479 12484
spec 10859 1 10860
subst 12471 10858 428 12485 12486
refl 12448
law 12488
subst 12470 10857 428 12487 12489
subst 12452 12453 12445 12468 12490
spec 8867 428 12434
subst 12444 12448 12445 12491 12492
subst 12444 12445 12257 12446 12493
* 428 193
* 2537 6
= 12496 8865
refl 12495
law 12498
subst 12497 193 428 11319 12499
* 1 6
= 12071 12501
refl 12068
law 12503
subst 12502 193 428 11319 12504
subst 12441 12495 12442 12500 12505
subst 12441 12442 12257 12494 12506
refl 12438
law 12508
subst 12440 12068 12257 12507 12509
* 1 12071
= 12072 12511
refl 12069
law 12513
subst 12512 193 428 11319 12514
subst 12254 12438 12258 12510 12515
subst 12254 12258 12066 12437 12516
refl 12070
law 12518
subst 12253 12069 12066 12517 12519
subst 12075 12235 12076 12252 12520
subst 12075 12076 12067 12234 12521
subst 12074 12070 12067 12522 12519
+ 51 428
+ 51 12255
* 12524 12525
+ 51 2537
+ 51 12259
* 12527 12528
= 12529 1
+ 1 12264
+ 51 12531
+ 12525 12532
+ 5 12266
+ 51 12534
+ 12528 12535
= 12536 1
+ 12255 12532
+ 51 12538
+ 12259 12535
+ 51 12540
= 12541 428
= 12540 1
+ 12051 12532
+ 1 12544
+ 648 12535
+ 5 12546
= 12547 8
= 12546 1
+ 12051 12531
+ 51 12550
+ 648 12534
+ 51 12552
= 12553 428
= 12552 1
spec 12288 12264 12289
subst 12555 12282 12064 12293 12556
refl 12551
law 12558
subst 12554 12550 12064 12557 12559
spec 12124 12531 12131
subst 12549 12551 12092 12560 12561
refl 12545
law 12563
subst 12548 12544 12092 12562 12564
spec 12295 12532 12296
subst 12543 12545 12093 12565 12566
subst 12543 12093 12066 12094 12567
refl 12539
law 12569
subst 12542 12538 12066 12568 12570
+ 12528 1
+ 51 12294
= 12572 12573
spec 2541 12255 2542
spec 12574 12532 12575
subst 12537 12539 12067 12571 12576
* 51 12525
* 428 12525
+ 12578 12579
* 51 12528
* 2537 12528
+ 12581 12582
= 12583 1
+ 12525 12579
+ 12528 12582
= 12586 12572
= 12582 1
+ 1 12060
+ 12525 12589
+ 5 12077
+ 12528 12591
= 12592 1
+ 12255 12589
+ 51 12594
+ 12259 12591
+ 51 12596
= 12597 428
= 12596 1
+ 12051 12589
+ 1 12600
+ 648 12591
+ 5 12602
= 12603 8
spec 12288 12060 12289
refl 12601
law 12606
subst 12604 12600 12264 12605 12607
spec 12295 12589 12296
subst 12599 12601 12531 12608 12609
refl 12595
law 12611
subst 12598 12594 12531 12610 12612
spec 12574 12589 12575
subst 12593 12595 12532 12613 12614
* 1 12525
+ 12578 12616
* 5 12528
+ 12581 12618
= 12619 1
+ 12525 12616
+ 12528 12618
= 12622 12572
= 12618 1
+ 52 12337
+ 8701 12339
= 12626 1
+ 1 12337
+ 5 12339
= 12629 8
refl 12628
law 12631
subst 12630 12337 12060 12346 12632
+ 1 12339
= 12626 12634
refl 12625
law 12636
subst 12635 52 1 8763 12637
subst 12627 12628 12589 12633 12638
spec 8770 12255 8771
subst 12624 12625 12589 12639 12640
refl 12621
law 12642
subst 12623 12616 12589 12641 12643
+ 1 12618
= 12619 12645
= 12581 1
+ 10837 12378
+ 10837 12380
= 12649 1
+ 51 12378
+ 51 12380
= 12652 428
refl 12651
law 12654
subst 12653 12378 12255 12407 12655
= 12649 12411
refl 12648
law 12658
subst 12657 10837 51 10852 12659
subst 12650 12651 12525 12656 12660
spec 10859 12255 10860
subst 12647 12648 12525 12661 12662
refl 12617
law 12664
subst 12646 12578 12525 12663 12665
subst 12620 12621 12590 12644 12666
spec 8867 12525 12434
subst 12588 12617 12590 12667 12668
subst 12588 12590 12532 12615 12669
refl 12585
law 12671
subst 12587 12579 12532 12670 12672
+ 1 12582
= 12583 12674
refl 12580
law 12676
subst 12675 12578 12525 12663 12677
subst 12584 12585 12533 12673 12678
* 12527 1
+ 55 8865
= 12680 12681
spec 8868 428 8869
spec 12682 12525 12683
subst 12530 12580 12533 12679 12684
subst 12530 12533 12067 12577 12685
* 193 1
s 12687
* 12524 12688
* 12527 12057
= 12690 12680
= 12057 1
+ 12255 51
+ 12259 51
= 12694 1
+ 51 12051
+ 1 12696
spec 10182 12051 10184
+ 12051 51
+ 1 12699
+ 648 51
+ 5 12701
= 12702 8
= 12122 12459
spec 15 12051 2393
spec 12704 51 12705
refl 12700
law 12707
subst 12703 12699 12696 12706 12708
spec 12295 51 12296
subst 12695 12700 12697 12709 12710
subst 12695 12697 12525 12698 12711
s 12255
= 1 12694
+ 12255 0
s 12715
+ 12259 0
s 12717
= 12718 193
add0 12255
law 12720
refl 12716
law 12722
subst 12719 12715 12255 12721 12723
addS 12255 0
law 12725
subst 12695 12716 12713 12724 12726
refl 12693
law 12728
subst 12714 12693 12713 12727 12729
= 12057 193
= 12056 1
* 428 1
* 2537 5
= 12734 1
+ 55 12051
+ 358 648
= 12737 12459
refl 12736
law 12739
subst 12738 55 1 9257 12740
spec 8867 1 12434
subst 12735 12736 12255 12741 12742
= 12056 64
refl 12687
law 12745
subst 12744 193 428 11319 12746
subst 12732 12733 12255 12743 12747
refl 12688
law 12749
subst 12731 12687 12255 12748 12750
subst 12692 12713 12693 12730 12751
subst 12692 12693 12525 12712 12752
refl 12689
law 12754
subst 12691 12688 12525 12753 12755
* 1 12057
= 12058 12757
s 193
= 6270 1
+ 428 51
+ 2537 51
= 12762 1
+ 51 11303
+ 51 11272
= 12765 428
refl 12764
law 12767
subst 12766 11303 428 11305 12768
spec 2540 51 11299
subst 12763 12764 12524 12769 12770
s 428
= 1 12762
+ 428 0
s 12774
+ 2537 0
s 12776
= 12777 193
add0 428
law 12779
refl 12775
law 12781
subst 12778 12774 428 12780 12782
addS 428 0
law 12784
subst 12763 12775 12772 12783 12785
refl 12761
law 12787
subst 12773 12761 12772 12786 12788
= 6270 193
refl 12759
law 12791
subst 12790 193 428 11319 12792
subst 12760 12772 12761 12789 12793
subst 12760 12761 12524 12771 12794
* 12759 12688
refl 12796
law 12797
subst 12758 12759 12524 12795 12798
subst 12059 12689 12526 12756 12799
subst 12059 12526 12067 12686 12800
subst 12059 12067 12070 12523 12801
subst 12054 193 5 12055 12802
mp 12047 12048 12803
intro 12804
mp 12044 2393 12805
intro 12806
gen 12807
mp 196 12038 12808
intro 12809
dne 12810
intro 12811
gen 12812
mp 656 12036 12813
intro 12814
spec 198 1 2393
spec 3618 1 3619
mp 592 12817 2393
subst 2796 1 0 2393 2979
mp 3616 12818 12819
intro 12820
mp 192 12816 12821
intro 12822
gen 12823
mp 647 12815 12824
intro 12825
= 8 261
imp 12827 89
all 12828
imp 12829 89
imp 12830 631
imp 592 12831
all 12832
imp 12833 635
imp 12834 89
imp 12835 89
imp 592 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 643 12841
all 12842
imp 216 89
all 12844
imp 12845 89
imp 12846 631
imp 592 12847
all 12848
imp 12849 200
imp 12850 89
imp 12851 89
imp 592 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
ind 643
= 59 168
imp 12859 89
all 12860
imp 12861 89
imp 12846 12862
imp 592 12863
all 12864
imp 102 89
imp 12865 12866
imp 12867 89
imp 12868 89
imp 432 12869
imp 12870 89
spec 12855 193 2393
mp 432 2393 11241
= 428 0
imp 12874 89
all 12875
imp 12876 89
spec 181 0 2393
imp 108 592
imp 588 12879
all 12880
spec 125 51 2393
spec 12881 1 12882
spec 12880 0 12883
mp 592 12884 2393
mp 12846 12885 2393
mp 12877 12878 12886
intro 12887
dne 12888
intro 12889
intro 12890
gen 12891
mp 12865 2393 12892
mp 102 12893 8006
intro 12894
mp 12868 12873 12895
intro 12896
mp 12871 12872 12897
intro 12898
mp 12857 12858 12899
= 8 238
imp 12901 89
all 12902
imp 12903 89
imp 12904 631
imp 592 12905
all 12906
imp 848 89
imp 12907 12908
imp 12909 89
imp 12910 89
imp 592 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
* 5 168
= 428 12917
imp 12918 89
all 12919
imp 12920 89
* 17 261
= 59 12922
imp 12923 89
all 12924
imp 12925 89
imp 12830 12926
imp 592 12927
all 12928
= 113 12917
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12929 12934
imp 12935 89
imp 12936 89
imp 12921 12937
imp 12938 89
spec 12914 12501 2393
= 428 168
imp 12941 89
all 12942
imp 12943 89
spec 599 1 2393
spec 598 6 12945
mp 592 12946 2393
spec 432 5 2393
mp 12944 12947 12948
mp 12921 2393 12949
= 1 168
imp 12951 89
= 70 112
imp 12953 89
all 12954
imp 12955 89
= 70 148
imp 12957 89
all 12958
imp 12959 89
imp 12956 12960
spec 612 1 2393
spec 611 5 12962
spec 12961 168 12963
imp 672 720
imp 592 12965
spec 12966 1 2393
mp 592 12967 2393
spec 614 17 10558
spec 209 168 10556
mp 12830 12970 2393
mp 12952 12971 2393
mp 278 12969 12972
mp 627 12968 12973
mp 631 12964 12974
mp 12926 2393 12975
intro 12976
= 64 12917
spec 12924 5 2393
= 10679 12922
subst 2796 1 168 2393 2979
* 1 261
= 266 12982
spec 66 168 2393
spec 12983 5 12984
subst 12980 168 1 12981 12985
mp 12978 12979 12986
intro 12987
mp 12926 2393 12988
intro 12989
mp 12952 12977 12990
intro 12991
dne 12992
intro 12993
intro 12994
gen 12995
mp 12929 2393 12996
= 8 12917
imp 12998 89
all 12999
imp 13000 89
spec 7131 1 7132
spec 8175 12501 13002
mp 121 13003 2393
spec 622 1 2393
spec 621 6 13005
mp 12944 13006 12948
mp 13001 13004 13007
mp 12933 12997 13008
intro 13009
mp 12936 12950 13010
intro 13011
mp 12939 12940 13012
intro 13013
intro 13014
mp 121 2393 2393
intro 13016
intro 13017
mp 636 2393 13018
intro 13019
dne 13020
mp 121 13015 13021
intro 13022
mp 634 2393 2393
intro 13024
intro 13025
mp 636 2393 13026
intro 13027
dne 13028
mp 634 13023 13029
intro 13030
mp 637 2393 2393
intro 13032
intro 13033
mp 639 2393 13034
intro 13035
dne 13036
mp 637 13031 13037
intro 13038
mp 639 2393 7305
intro 13040
dne 13041
mp 592 13039 13042
intro 13043
mp 640 13044 2393
mp 12916 2393 13045
intro 13046
gen 13047
mp 642 2393 13048
intro 13049
dne 13050
intro 13051
gen 13052
mp 12843 12900 13053
gen 13054
mp 645 12826 13055
intro 13056
+ 8704 1
= 13058 69
imp 13059 89
all 13060
imp 13061 89
= 25 8704
imp 13063 89
all 13064
imp 13065 89
= 113 9538
imp 13067 89
all 13068
imp 13069 89
+ 9538 1
= 13071 5
imp 13072 89
all 13073
imp 13074 89
imp 13075 121
imp 13070 13076
spec 8176 8701 8177
spec 13077 59 13078
= 5 8701
imp 2756 121
spec 110 5 2393
spec 13081 8701 13082
= 1 8704
refl 8701
law 13085
subst 13084 8701 5 8727 13086
mp 13080 13083 13087
mp 13066 13079 13088
= 13071 148
imp 13090 89
all 13091
imp 13092 89
imp 592 13093
imp 10369 13094
= 147 9549
imp 13096 89
all 13097
imp 13098 89
imp 108 13099
imp 8226 13100
all 13101
= 1791 112
imp 13103 89
all 13104
imp 13105 89
+ 3710 1
= 13107 148
imp 13108 89
all 13109
imp 13110 89
imp 108 13111
imp 13106 13112
all 13113
all 13114
spec 157 5 2393
spec 13115 5 13116
spec 13102 51 13117
spec 13095 1 13118
mp 7336 13119 7338
mp 592 13120 2393
mp 13062 13089 13121
intro 13122
gen 13123
gen 13124
mp 623 13057 13125
intro 13126
+ 11274 1
= 13128 11272
imp 13129 89
all 13130
imp 13131 89
= 9416 18
imp 13133 89
all 13134
imp 13135 89
imp 13136 3382
all 13137
spec 166 5 2393
spec 13138 1 13139
spec 164 51 13140
= 169 11272
imp 13142 89
all 13143
imp 13144 89
= 13128 168
imp 13146 89
all 13147
imp 13148 89
+ 9700 1
= 13150 261
imp 13151 89
all 13152
imp 13153 89
= 13150 5
imp 13155 89
all 13156
imp 13157 89
imp 6010 13158
imp 13154 13159
+ 2392 1
= 13161 17
imp 13162 89
all 13163
imp 13164 89
= 13161 5
imp 13166 89
all 13167
imp 13168 89
imp 108 13169
imp 13165 13170
all 13171
spec 125 11272 2393
spec 13172 6 13173
spec 13160 11303 13174
= 11272 6
imp 11276 13158
spec 110 11272 2393
spec 13177 6 13178
refl 6
law 13180
subst 12951 6 2537 11292 13181
subst 11276 2537 6 13182 11273
mp 13176 13179 13183
mp 13149 13175 13184
= 7 11272
imp 13186 89
all 13187
imp 13188 89
= 400 168
imp 13190 89
all 13191
imp 13192 89
imp 186 6010
imp 13193 13194
spec 7399 193 7400
spec 13195 11303 13196
mp 173 13197 2393
= 193 11303
imp 11302 186
spec 110 193 2393
spec 13200 11303 13201
subst 11306 11303 428 11305 11317
subst 11302 428 11303 13203 11319
mp 13199 13202 13204
mp 13189 13198 13205
mp 13145 13185 13206
mp 13132 13141 13207
intro 13208
gen 13209
gen 13210
mp 616 13127 13211
intro 13212
= 2794 657
imp 13214 89
all 13215
imp 13216 89
* 112 64
= 13218 69
spec 13215 64 2393
* 127 3705
= 13221 1
* 601 5
* 9549 17
= 13224 10679
refl 13223
law 13226
subst 13225 601 17 2393 13227
= 1 13224
spec 10056 1 10057
spec 9584 5 13230
subst 13229 13223 13218 13231 13227
subst 13222 13223 69 13228 13232
mp 13219 13220 13233
intro 13234
mp 13217 2393 13235
intro 13236
gen 13237
mp 604 2393 13238
intro 13239
dne 13240
intro 13241
gen 13242
gen 13243
gen 13244
mp 613 13213 13245
intro 13246
+ 10837 1
= 13248 69
imp 13249 89
all 13250
imp 13251 89
= 428 10837
imp 13253 89
all 13254
imp 13255 89
= 13248 5
imp 13257 89
all 13258
imp 13259 89
imp 13260 592
imp 13256 13261
spec 12881 10837 12882
spec 13262 59 13263
= 51 10837
= 51 1
imp 13266 592
spec 110 51 2393
spec 13267 10837 13268
= 1 10837
refl 10837
law 13271
subst 13270 10837 51 10852 13272
mp 13265 13269 13273
mp 13256 13264 13274
= 13248 148
imp 13276 89
all 13277
imp 13278 89
imp 592 13279
imp 782 13280
= 8237 9549
imp 13282 89
all 13283
imp 13284 89
imp 108 13285
imp 668 13286
all 13287
spec 8252 5 8253
spec 13288 51 13289
spec 13281 1 13290
mp 588 13291 2393
mp 592 13292 2393
mp 13252 13275 13293
intro 13294
intro 13295
gen 13296
gen 13297
mp 600 13247 13298
intro 13299
= 51 365
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 363 13305
imp 13306 89
= 51 300
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 298 13312
imp 13313 89
= 51 388
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 386 13319
imp 13320 89
imp 13314 13321
imp 376 13322
all 13323
all 13324
imp 13307 89
imp 13325 13326
imp 13327 89
imp 13328 89
imp 13307 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
spec 582 51 2393
s 10837
= 357 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 51
= 51 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
* 168 51
s 13350
= 7 13351
imp 13352 89
all 13353
imp 13354 89
* 1 13351
+ 13356 5
= 51 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13355 13362
imp 13363 89
* 380 51
s 13365
= 379 13366
imp 13367 89
all 13368
imp 13369 89
* 1 13366
+ 13371 377
= 51 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13370 13377
imp 13378 89
imp 13364 13379
imp 376 13380
all 13381
all 13382
imp 13349 89
imp 13383 13384
imp 13385 89
imp 13386 89
imp 13349 13387
imp 13388 89
spec 13332 51 2393
+ 356 0
= 13391 13336
spec 13338 0 2393
= 13391 1
+ 51 51
= 1 13336
= 13336 1
= 1 13395
= 13395 1
+ 51 0
s 13400
= 13401 193
add0 51
law 13403
refl 13401
law 13405
subst 13402 13400 51 13404 13406
addS 51 0
law 13408
subst 13399 13401 356 13407 13409
refl 13395
law 13411
subst 13398 13395 356 13410 13412
= 13336 193
refl 13336
law 13415
subst 13414 10837 51 10852 13416
subst 13397 356 13395 13413 13417
subst 13396 13336 13395 13418 13416
+ 13395 0
add0 13395
law 13421
= 13391 2665
refl 13391
law 13424
subst 13423 356 13395 13413 13425
subst 13394 13420 13395 13422 13426
subst 13394 13395 13336 13419 13427
mp 13392 13393 13428
intro 13429
mp 13340 2393 13430
* 0 13336
+ 13432 51
= 51 13433
spec 13344 0 2393
= 1 13433
= 13433 1
+ 0 51
spec 3 51 2393
= 13433 11303
= 13432 1
* 0 13395
spec 49 13395 2393
= 13432 48
refl 13432
law 13445
subst 13444 13336 13395 13418 13446
subst 13441 13442 0 13443 13447
refl 13433
law 13449
subst 13440 13432 0 13448 13450
subst 13437 13438 51 13439 13451
subst 13436 13433 51 13452 13450
mp 13434 13435 13453
intro 13454
mp 13346 13431 13455
intro 13456
mp 13349 2393 13457
mp 13383 2393 7412
mp 13349 13459 13457
intro 13460
mp 13386 13458 13461
intro 13462
mp 13389 13390 13463
intro 13464
mp 13334 13335 13465
intro 13466
mp 584 13300 13467
intro 13468
imp 204 89
spec 236 1 2393
spec 235 5 13471
mp 13470 13472 2393
mp 186 2393 13473
intro 13474
dne 13475
intro 13476
gen 13477
gen 13478
mp 572 13469 13479
intro 13480
= 239 5467
imp 13482 89
all 13483
imp 13484 89
+ 5472 127
= 17 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
imp 13493 89
imp 5464 13494
imp 13495 89
imp 13496 89
imp 372 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 5492 104
imp 13505 13506
all 13507
all 13508
imp 567 13509
all 13510
= 239 359
imp 13512 89
all 13513
imp 13514 89
+ 364 127
= 17 13516
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 13515 13521
imp 13522 89
imp 13523 89
imp 399 13524
imp 13525 89
imp 13526 89
imp 372 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 424 104
imp 13535 13536
all 13537
all 13538
ind 567
spec 426 5 2393
mp 13535 13541 2393
subst 2756 51 1 5452 13542
intro 13543
intro 13544
gen 13545
gen 13546
mp 13539 13540 13547
= 17 266
imp 13549 89
imp 1146 13550
imp 13551 89
imp 13552 89
all 13553
= 400 5659
imp 13555 89
all 13556
imp 13557 89
+ 5664 112
= 17 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13558 13564
imp 13565 89
imp 13566 89
imp 5653 13567
imp 13568 89
imp 13569 89
imp 372 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
= 5 249
imp 13579 89
imp 3657 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13578 13585
spec 538 17 2393
spec 13586 5 13587
mp 13505 13588 2393
= 17 249
imp 13590 89
imp 3657 13591
imp 13592 89
imp 13593 89
all 13594
= 239 5659
imp 13596 89
all 13597
imp 13598 89
+ 5664 127
= 17 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13599 13605
imp 13606 89
imp 13607 89
imp 5653 13608
imp 13609 89
imp 13610 89
imp 372 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 5725 89
imp 5772 13620
imp 13621 89
imp 13622 89
imp 372 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
= 5 11440
imp 13632 89
imp 3599 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13631 13638
spec 538 112 2393
spec 13639 5 13640
mp 13619 13641 2393
= 11907 1
mp 13590 2393 2393
intro 13644
intro 13645
mp 13592 2393 13646
intro 13647
dne 13648
subst 8523 17 249 13649 8530
= 11907 11440
imp 3599 2756
imp 3067 13652
imp 2755 104
imp 1372 13654
all 13655
spec 13656 5 2393
spec 13653 1 13657
= 112 246
imp 13659 89
imp 3806 13660
mp 3806 2393 2393
intro 13662
intro 13663
mp 13661 2393 13664
intro 13665
dne 13666
mp 3806 13658 13667
mp 3657 2393 2393
intro 13669
intro 13670
mp 13592 2393 13671
intro 13672
dne 13673
mp 3657 13668 13674
refl 246
law 13676
subst 13651 5 1 13675 13677
subst 13643 249 17 13650 13678
mp 13659 2393 2393
intro 13680
intro 13681
mp 13661 2393 13682
intro 13683
dne 13684
subst 3696 246 17 13679 13685
mp 3603 2393 13686
intro 13687
gen 13688
mp 13595 13642 13689
intro 13690
dne 13691
mp 37 2393 13692
intro 13693
gen 13694
mp 13554 13589 13695
intro 13696
dne 13697
intro 13698
intro 13699
gen 13700
gen 13701
intro 13702
gen 13703
mp 13511 13548 13704
mp 568 13481 13705
intro 13706
imp 13554 89
= 112 249
imp 13709 89
imp 3657 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
s 11907
= 7 13716
imp 13717 89
all 13718
imp 13719 89
* 1 13716
+ 13721 5
= 112 13722
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
imp 13720 13727
imp 13728 89
imp 13729 89
all 13730
imp 5851 89
all 13732
imp 13733 89
all 13734
spec 455 5 2393
spec 13735 1 13736
spec 453 112 13737
= 127 11440
imp 13739 89
imp 3599 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
spec 13743 1 2393
= 127 365
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 363 13751
imp 13752 89
= 457 300
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 298 13758
imp 13759 89
= 457 388
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 386 13765
imp 13766 89
imp 13760 13767
imp 1116 13768
all 13769
all 13770
= 169 1121
imp 13772 89
all 13773
imp 13774 89
+ 1126 17
= 127 13776
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13775 13781
imp 13782 89
imp 13783 89
imp 13771 13784
imp 13785 89
imp 13786 89
imp 13753 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
spec 3655 17 2393
= 357 5920
imp 13794 89
all 13795
imp 13796 89
+ 5925 51
= 112 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13797 13803
imp 13804 89
* 380 127
s 13806
= 379 13807
imp 13808 89
all 13809
imp 13810 89
* 1 13807
+ 13812 377
= 240 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
imp 959 13820
imp 498 13821
all 13822
all 13823
imp 13824 13730
imp 13825 89
imp 13826 89
imp 13805 13827
imp 13828 89
spec 13790 5 2393
mp 13805 2393 2393
= 400 1222
imp 13832 89
all 13833
imp 13834 89
* 5964 240
s 13836
= 6039 13837
imp 13838 89
all 13839
imp 13840 89
* 1 13837
+ 13842 5282
= 457 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13841 13848
imp 13849 89
imp 6677 13850
imp 13835 13851
* 380 457
s 13853
= 379 13854
imp 13855 89
all 13856
imp 13857 89
* 1 13854
+ 13859 377
= 494 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13858 13865
imp 13866 89
imp 815 13867
imp 5729 13868
all 13869
spec 13870 5 2393
spec 13852 1 13871
= 1673 1022
imp 13873 89
all 13874
imp 13875 89
imp 1970 6010
imp 7184 13877
spec 7399 457 7400
spec 13878 458 13879
mp 498 13880 2393
spec 102 457 2393
mp 13876 13881 13882
mp 5461 13872 13883
mp 959 13884 2393
intro 13885
intro 13886
gen 13887
gen 13888
mp 13824 2393 13889
mp 13729 13890 2393
intro 13891
mp 13826 13831 13892
intro 13893
mp 13829 13830 13894
intro 13895
mp 13792 13793 13896
intro 13897
mp 3657 2393 13898
+ 503 1
* 5465 17
s 13901
= 13900 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 502
= 112 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
= 239 13902
imp 13916 89
all 13917
imp 13918 89
+ 13907 127
= 112 13920
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 13919 13925
imp 13926 89
* 5657 112
s 13928
= 1046 13929
imp 13930 89
all 13931
imp 13932 89
* 1 13929
+ 13934 240
= 127 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13933 13940
imp 13941 89
= 7 13929
imp 13943 89
all 13944
imp 13945 89
+ 13934 5
= 127 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13946 13952
imp 13953 89
imp 13954 3696
imp 13942 13955
* 5710 127
s 13957
= 169 13958
imp 13959 89
all 13960
imp 13961 89
* 1 13958
+ 13963 17
= 240 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13962 13969
imp 13970 89
= 7 13958
imp 13972 89
all 13973
imp 13974 89
+ 13963 5
= 240 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13975 13981
imp 13982 89
imp 13983 104
imp 13971 13984
all 13985
imp 6677 104
imp 6665 13987
all 13988
all 13989
= 494 329
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 327 13995
imp 13996 89
= 494 341
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 340 14002
imp 14003 89
imp 14004 104
imp 13997 14005
all 14006
all 14007
all 14008
spec 354 17 2393
spec 14009 5 14010
spec 13990 238 14011
spec 13986 112 14012
spec 13956 249 14013
mp 13927 14014 2393
= 1046 241
imp 14016 89
all 14017
imp 14018 89
= 2707 458
imp 14020 89
all 14021
imp 14022 89
* 458 112
s 14024
= 7 14025
imp 14026 89
all 14027
imp 14028 89
* 1 14025
+ 14030 5
= 127 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14029 14036
imp 14037 89
+ 1121 1
= 14039 13929
imp 14040 89
all 14041
imp 14042 89
+ 13934 1120
= 127 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 14043 14049
imp 14050 89
imp 14038 14051
imp 14023 14052
imp 5461 13821
all 14054
spec 14055 127 2393
spec 14053 1 14056
spec 92 238 2393
mp 14019 14057 14058
mp 13729 14059 2393
mp 13915 14015 14060
mp 13709 13899 14061
intro 14062
mp 13712 13746 14063
intro 14064
mp 13745 2393 14065
intro 14066
gen 14067
mp 13731 13738 14068
intro 14069
dne 14070
intro 14071
mp 481 2393 2393
intro 14073
intro 14074
mp 483 2393 14075
intro 14076
dne 14077
mp 481 14072 14078
intro 14079
mp 465 2393 2393
intro 14081
intro 14082
mp 483 2393 14083
intro 14084
dne 14085
mp 465 14080 14086
intro 14087
mp 484 2393 2393
intro 14089
intro 14090
mp 486 2393 14091
intro 14092
dne 14093
mp 484 14088 14094
intro 14095
mp 486 2393 6568
intro 14097
dne 14098
mp 372 14096 14099
intro 14100
mp 487 14101 2393
mp 13715 2393 14102
intro 14103
gen 14104
mp 489 2393 14105
intro 14106
dne 14107
mp 13708 2393 14108
intro 14109
gen 14110
mp 492 2393 14111
intro 14112
dne 14113
intro 14114
gen 14115
gen 14116
mp 539 13707 14117
intro 14118
imp 316 89
all 14120
+ 759 5
= 14122 17
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 340 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
* 193 5
spec 444 14133 2393
spec 14132 17 14134
imp 348 89
all 14136
imp 14137 89
spec 14136 1 2393
= 14122 240
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 340 14144
imp 14145 89
imp 14146 348
* 685 1
+ 14148 5
= 14149 457
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 5688 14154
imp 14155 89
imp 14156 5697
all 14157
= 309 494
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 298 14163
imp 14164 89
= 494 300
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 298 14170
imp 14171 89
imp 14165 14172
all 14173
all 14174
spec 449 112 2393
spec 14175 17 14176
spec 14158 5 14177
spec 14147 1 14178
mp 316 14179 2393
mp 307 14139 14180
intro 14181
mp 14138 2393 14182
intro 14183
gen 14184
mp 14121 14135 14185
intro 14186
dne 14187
gen 14188
gen 14189
gen 14190
mp 456 14119 14191
intro 14192
mp 298 2393 2393
intro 14194
intro 14195
mp 315 2393 14196
intro 14197
dne 14198
mp 298 2393 14199
mp 313 2393 2393
intro 14201
intro 14202
mp 315 2393 14203
intro 14204
dne 14205
spec 331 1 2393
+ 8114 17
= 14208 42
= 759 328
spec 66 294 2393
spec 14210 1 14211
refl 309
law 14213
subst 14209 308 299 14212 14214
= 1 14208
subst 14216 309 127 2393 14214
subst 2703 309 300 14215 14217
mp 301 14207 14218
intro 14219
mp 333 2393 14220
intro 14221
gen 14222
mp 312 14206 14223
intro 14224
dne 14225
mp 304 14200 14226
intro 14227
intro 14228
gen 14229
gen 14230
gen 14231
gen 14232
mp 450 14193 14233
intro 14234
= 279 168
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 278 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 443 14245
all 14246
= 7 168
imp 14248 89
all 14249
imp 14250 89
+ 529 5
= 14252 0
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14251 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
ind 443
+ 58 0
= 14264 0
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 432 14269
imp 14270 89
spec 14260 0 2393
* 193 0
+ 14273 0
= 14274 0
spec 14266 0 2393
* 6 0
+ 14277 0
= 14278 1
mul0 193
law 14280
add0 14273
law 14282
subst 14279 14273 0 14281 14283
mp 14275 14276 14284
intro 14285
mp 14268 12873 14286
intro 14287
mp 14271 14272 14288
intro 14289
mp 14262 14263 14290
+ 249 5
= 14292 261
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 10347 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
mp 437 2393 2393
intro 14303
intro 14304
mp 439 2393 14305
intro 14306
dne 14307
+ 11440 5
= 14309 238
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 10438 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
= 6 261
imp 14320 89
= 5959 238
imp 14322 89
all 14323
imp 14324 89
+ 249 168
= 14326 261
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 14325 14331
imp 14332 89
spec 14317 6 2393
imp 11271 89
= 5965 5
imp 14336 89
all 14337
imp 14338 89
imp 14335 14339
imp 6010 14340
spec 210 6 2393
spec 14341 261 14342
mp 7344 14343 2393
mp 14321 14344 2393
mp 14325 2393 14345
+ 266 6
= 14347 168
spec 14328 1 2393
+ 246 168
= 14350 1
s 279
+ 246 17
s 14353
= 14354 193
refl 14352
law 14356
subst 14355 279 17 2393 14357
addS 266 5
law 14359
subst 14351 14352 168 14358 14360
mp 14348 14349 14361
intro 14362
mp 14330 14346 14363
intro 14364
mp 14333 14334 14365
intro 14366
mp 14319 2393 14367
intro 14368
+ 249 0
= 14370 261
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 5512 14375
imp 14376 89
spec 14317 0 2393
spec 432 112 2393
mp 5512 2393 14379
* 261 193
+ 14381 0
= 14382 168
spec 14372 193 2393
* 238 6
+ 14385 0
= 14386 1
+ 266 261
+ 246 238
= 14389 1
+ 64 1
+ 64 168
= 14391 14392
= 1 238
subst 12951 6 261 2393 13181
refl 261
law 14396
subst 14394 261 6 14395 14397
+ 58 6
refl 14399
law 14400
subst 14393 6 261 14398 14401
subst 14390 14347 168 14361 14402
mulS 261 1
law 14404
add0 14381
law 14406
subst 14387 14381 14388 14405 14407
subst 14387 14388 168 14403 14408
mp 14383 14384 14409
intro 14410
mp 14374 14380 14411
intro 14412
mp 14377 14378 14413
intro 14414
mp 14319 2393 14415
intro 14416
mp 14321 14369 14417
intro 14418
dne 14419
mp 14319 2393 14420
intro 14421
gen 14422
mp 436 14308 14423
intro 14424
dne 14425
intro 14426
mp 278 2393 2393
intro 14428
intro 14429
mp 439 2393 14430
intro 14431
dne 14432
mp 278 14427 14433
mp 14302 2393 14434
intro 14435
gen 14436
mp 442 2393 14437
intro 14438
dne 14439
intro 14440
gen 14441
mp 14247 14291 14442
gen 14443
mp 445 14235 14444
intro 14445
imp 97 432
spec 175 0 2393
spec 14447 1 14448
mp 97 14449 10329
gen 14450
mp 433 14446 14451
intro 14452
= 5 51
= 17 51
= 239 5920
imp 14456 89
all 14457
imp 14458 89
+ 5925 127
= 112 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14459 14465
imp 14466 89
imp 5933 3117
imp 14467 14468
= 169 5882
imp 14470 89
all 14471
imp 14472 89
+ 5887 17
= 127 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14473 14479
imp 14480 89
= 7 5882
imp 14482 89
all 14483
imp 14484 89
+ 5887 5
= 127 14486
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 14485 14491
imp 14492 89
imp 14493 104
imp 14481 14494
all 14495
= 457 329
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 327 14501
imp 14502 89
= 457 341
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 340 14508
imp 14509 89
imp 14510 104
imp 14503 14511
all 14512
all 14513
all 14514
spec 354 5 2393
spec 14515 1 14516
spec 352 0 14517
spec 14496 17 14518
spec 14469 51 14519
mp 412 14520 2393
mp 372 14521 2393
intro 14522
mp 412 2393 2393
intro 14524
intro 14525
mp 414 2393 14526
intro 14527
dne 14528
mp 412 14523 14529
intro 14530
mp 399 2393 2393
intro 14532
intro 14533
mp 414 2393 14534
intro 14535
dne 14536
mp 399 14531 14537
intro 14538
mp 415 2393 2393
intro 14540
intro 14541
mp 417 2393 14542
intro 14543
dne 14544
mp 415 14539 14545
intro 14546
mp 417 2393 6568
intro 14548
dne 14549
mp 372 14547 14550
intro 14551
mp 418 14552 2393
mp 14455 2393 14553
intro 14554
gen 14555
mp 420 2393 14556
intro 14557
dne 14558
mp 14454 2393 14559
intro 14560
gen 14561
mp 423 2393 14562
intro 14563
dne 14564
intro 14565
gen 14566
mp 427 14453 14567
intro 14568
+ 759 17
= 14570 240
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 327 14575
imp 14576 89
+ 8278 112
= 14578 457
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 8095 14583
imp 14584 89
= 7 7456
imp 14586 89
all 14587
imp 14588 89
+ 8278 5
= 14590 457
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
imp 14589 14595
imp 14596 89
imp 14597 2756
imp 14585 14598
+ 8290 17
= 14600 494
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 7495 14605
imp 14606 89
= 7 7491
imp 14608 89
all 14609
imp 14610 89
+ 8290 5
= 14612 494
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14611 14617
imp 14618 89
imp 14619 104
imp 14607 14620
all 14621
= 267 902
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 265 14627
imp 14628 89
= 279 902
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 278 14634
imp 14635 89
imp 14636 104
imp 14629 14637
all 14638
all 14639
spec 291 127 2393
spec 14640 293 14641
spec 14622 5 14642
spec 14599 1 14643
+ 7461 5
= 457 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14589 14650
imp 14651 89
imp 14652 14597
+ 8312 5
= 14654 494
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 806 14659
imp 14660 89
imp 815 14661
all 14662
= 902 300
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
imp 298 14668
imp 14669 89
= 309 902
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 298 14675
imp 14676 89
imp 14670 14677
all 14678
all 14679
spec 320 127 2393
spec 14680 112 14681
spec 14663 17 14682
spec 14653 5 14683
mp 336 14684 2393
mp 14577 14644 14685
spec 14653 1 14683
mp 348 14687 2393
mp 14146 14686 14688
intro 14689
intro 14690
gen 14691
gen 14692
gen 14693
gen 14694
gen 14695
mp 355 14569 14696
intro 14697
mp 306 2393 14196
intro 14699
dne 14700
mp 298 2393 14701
spec 14572 1 2393
= 14208 1
subst 14704 300 127 8036 14215
mp 310 14703 14705
intro 14706
mp 14574 2393 14707
intro 14708
gen 14709
mp 303 8029 14710
intro 14711
dne 14712
mp 313 14702 14713
intro 14714
intro 14715
gen 14716
gen 14717
gen 14718
gen 14719
mp 321 14698 14720
intro 14721
imp 251 89
all 14723
= 247 14353
= 2546 3503
imp 14726 3604
spec 5318 17 5319
spec 14727 246 14728
+ 11907 127
= 14730 1
+ 11440 112
+ 11907 112
= 14732 14733
imp 627 2756
imp 121 14735
spec 214 5 2393
spec 14736 1 14737
= 400 241
imp 14739 89
all 14740
imp 14741 89
= 239 458
imp 14743 89
all 14744
imp 14745 89
+ 502 112
= 14747 457
+ 11440 127
= 14749 457
imp 14750 204
imp 14748 14751
imp 14746 14752
= 1046 1022
imp 14754 89
all 14755
imp 14756 89
+ 1120 127
= 14758 494
* 458 1
+ 14760 240
= 14761 494
imp 14762 204
imp 14759 14763
imp 14757 14764
all 14765
= 2707 1222
imp 14767 89
all 14768
imp 14769 89
+ 1483 240
= 14771 902
* 1022 1
+ 14773 17
= 14774 902
imp 14775 204
imp 14772 14776
imp 14770 14777
all 14778
all 14779
= 239 1187
imp 14781 89
all 14782
imp 14783 89
+ 1223 112
= 14785 935
* 1222 1
+ 14787 17
= 14788 935
imp 14789 204
imp 14786 14790
imp 14784 14791
all 14792
all 14793
all 14794
= 247 1036
= 250 1036
imp 14797 204
imp 14796 14798
imp 245 14799
all 14800
all 14801
all 14802
all 14803
spec 259 240 2393
spec 14804 127 14805
spec 14795 17 14806
spec 14780 112 14807
spec 14766 1 14808
spec 14753 5 14809
mp 14742 14810 2393
mp 251 14811 2393
mp 248 14812 2393
mp 108 14738 14813
= 1046 458
imp 14815 89
all 14816
imp 14817 89
= 14730 457
= 14732 457
imp 14820 627
imp 14819 14821
imp 14818 14822
= 2707 1022
imp 14824 89
all 14825
imp 14826 89
+ 1120 240
= 14828 494
+ 14760 127
= 14830 494
imp 14831 204
imp 14829 14832
imp 14827 14833
all 14834
= 1023 1222
imp 14836 89
all 14837
imp 14838 89
+ 1483 457
= 14840 902
imp 14841 14776
imp 14839 14842
all 14843
all 14844
spec 14795 112 14806
spec 14845 17 14846
spec 14835 5 14847
spec 14823 1 14848
mp 245 14849 2393
mp 248 14850 2393
mp 251 14851 2393
mp 204 14814 14852
subst 2706 5 1 14853 2792
subst 2796 1 5 14854 2979
refl 14353
law 14856
subst 14734 5 1 14855 14857
= 1 14747
refl 250
law 14860
subst 14859 250 240 2393 14861
subst 5157 250 14353 14858 14862
subst 14731 240 14353 14863 2393
mp 14725 14729 14864
mp 3603 2393 14865
intro 14866
gen 14867
mp 14724 2393 14868
intro 14869
dne 14870
mp 37 2393 14871
intro 14872
gen 14873
mp 270 2393 14874
intro 14875
dne 14876
intro 14877
mp 283 2393 2393
intro 14879
intro 14880
mp 285 2393 14881
intro 14882
dne 14883
mp 283 14878 14884
intro 14885
mp 285 2393 14430
intro 14887
dne 14888
mp 278 14886 14889
intro 14890
mp 286 14891 2393
intro 14892
mp 271 2393 2393
intro 14894
intro 14895
mp 273 2393 14896
intro 14897
dne 14898
mp 271 14893 14899
intro 14900
mp 265 2393 2393
intro 14902
intro 14903
mp 273 2393 14904
intro 14905
dne 14906
mp 265 14901 14907
intro 14908
mp 274 14909 2393
intro 14910
intro 14911
gen 14912
gen 14913
gen 14914
gen 14915
mp 292 14722 14916
intro 14917
s 14730
+ 14919 1
= 14920 14730
imp 14921 89
all 14922
imp 14923 89
spec 181 247 2393
+ 14747 1
= 14926 14730
imp 14927 89
all 14928
imp 14929 89
= 14920 14747
imp 14931 89
all 14932
imp 14933 89
+ 14024 240
s 14935
+ 14936 1
* 458 17
+ 14938 127
= 14937 14939
imp 14940 89
all 14941
imp 14942 89
+ 14939 1
= 14944 5
imp 14945 89
all 14946
imp 14947 89
= 14937 5
imp 14949 89
all 14950
imp 14951 89
imp 14948 14952
imp 14943 14953
* 1022 127
+ 14955 457
s 14956
+ 14957 1
= 14958 17
imp 14959 89
all 14960
imp 14961 89
= 14958 5
imp 14963 89
all 14964
imp 14965 89
imp 108 14966
imp 14962 14967
all 14968
s 247
spec 125 14970 2393
spec 14969 250 14971
spec 14954 247 14972
+ 11907 241
+ 14974 1
= 14975 14747
imp 14976 89
all 14977
imp 14978 89
= 14920 14974
imp 14980 89
all 14981
imp 14982 89
+ 14024 458
= 14937 14984
imp 14985 89
all 14986
imp 14987 89
+ 14984 1
= 14989 5
imp 14990 89
all 14991
imp 14992 89
imp 14993 14952
imp 14988 14994
spec 14969 14389 14971
spec 14995 250 14996
+ 11907 238
+ 14998 1
= 14999 14974
imp 15000 89
all 15001
imp 15002 89
= 14920 14998
imp 15004 89
all 15005
imp 15006 89
+ 14024 241
= 14937 15008
imp 15009 89
all 15010
imp 15011 89
+ 15008 1
= 15013 5
imp 15014 89
all 15015
imp 15016 89
imp 15017 14952
imp 15012 15018
+ 246 261
spec 14969 15020 14971
spec 15019 14389 15021
= 14970 15020
= 14919 1
imp 15024 14952
spec 110 14970 2393
spec 15025 15020 15026
= 1 14998
addS 246 112
law 15029
refl 15020
law 15031
subst 15028 15020 14970 15030 15032
mp 15023 15027 15033
mp 15007 15022 15034
+ 11907 1
= 15036 11907
imp 15037 89
all 15038
imp 15039 89
+ 14024 1
= 15041 14024
imp 15042 89
all 15043
imp 15044 89
+ 14024 5
= 15013 15046
imp 15047 89
all 15048
imp 15049 89
imp 3570 15050
imp 15045 15051
+ 14955 1
= 15053 14955
imp 15054 89
all 15055
imp 15056 89
+ 14955 17
+ 15058 1
+ 14955 5
= 15059 15060
imp 15061 89
all 15062
imp 15063 89
imp 108 15064
imp 15057 15065
all 15066
+ 6430 1
= 15068 112
imp 15069 89
all 15070
imp 15071 89
+ 6430 17
+ 15073 1
= 15074 135
imp 15075 89
all 15076
imp 15077 89
imp 108 15078
imp 15072 15079
all 15080
all 15081
spec 144 246 2393
spec 15082 246 15083
spec 15067 261 15084
spec 15052 238 15085
spec 92 246 2393
mp 15040 15086 15087
mp 245 15088 2393
mp 15003 15035 15089
mp 14983 14997 15090
+ 502 1
= 15092 14747
imp 15093 89
all 15094
imp 15095 89
= 14975 502
imp 15097 89
all 15098
imp 15099 89
= 14989 14938
imp 15101 89
all 15102
imp 15103 89
+ 14938 1
= 15105 5
imp 15106 89
all 15107
imp 15108 89
imp 15109 14993
imp 15104 15110
+ 14955 1022
+ 15112 1
= 15113 17
imp 15114 89
all 15115
imp 15116 89
= 15113 5
imp 15118 89
all 15119
imp 15120 89
imp 108 15121
imp 15117 15122
all 15123
spec 125 14389 2393
spec 15124 249 15125
spec 15111 250 15126
* 241 168
+ 15128 1
= 15129 502
imp 15130 89
all 15131
imp 15132 89
= 14975 15128
imp 15134 89
all 15135
imp 15136 89
* 458 261
= 14989 15138
imp 15139 89
all 15140
imp 15141 89
+ 15138 1
= 15143 5
imp 15144 89
all 15145
imp 15146 89
imp 15147 14993
imp 15142 15148
spec 15124 14385 15125
spec 15149 249 15150
= 14389 14385
= 14974 1
imp 15153 14993
spec 110 14389 2393
spec 15154 14385 15155
= 1 15128
mulS 238 5
law 15158
refl 14385
law 15160
subst 15157 14385 14389 15159 15161
mp 15152 15156 15162
mp 15137 15151 15163
= 15143 1120
imp 15165 89
all 15166
imp 15167 89
imp 6010 15168
imp 14023 15169
= 1023 1022
imp 15171 89
all 15172
imp 15173 89
* 1022 17
+ 15175 1
= 15176 1483
imp 15177 89
all 15178
imp 15179 89
imp 108 15180
imp 15174 15181
all 15182
= 4078 112
imp 15184 89
all 15185
imp 15186 89
* 1222 17
+ 15188 1
= 15189 148
imp 15190 89
all 15191
imp 15192 89
imp 108 15193
imp 15187 15194
all 15195
all 15196
spec 157 238 2393
spec 15197 238 15198
spec 15183 6 15199
spec 15170 1 15200
mp 14019 15201 14058
mp 186 15202 2393
mp 15133 15164 15203
mp 15100 15127 15204
= 250 250
spec 15094 17 2393
mp 15206 15207 14861
intro 15208
mp 15096 15205 15209
mp 14979 15091 15210
mp 14934 14973 15211
= 250 247
= 14747 1
imp 15214 14948
spec 110 250 2393
spec 15215 247 15216
= 1 14730
refl 247
law 15219
subst 15218 247 240 2393 15220
subst 15214 240 247 15221 2393
mp 15213 15217 15222
mp 14930 15212 15223
mp 14924 14925 15224
intro 15225
mp 186 15226 13473
intro 15227
dne 15228
intro 15229
intro 15230
intro 15231
gen 15232
gen 15233
gen 15234
gen 15235
gen 15236
gen 15237
mp 260 14918 15238
intro 15239
imp 2796 89
spec 209 5 10556
mp 204 15242 2644
spec 13081 1 13082
subst 2796 1 5 2393 2979
mp 104 15244 15245
mp 108 2393 15246
intro 15247
mp 15241 15243 15248
intro 15249
gen 15250
gen 15251
mp 237 15240 15252
intro 15253
imp 117 89
= 221 220
* 112 193
= 220 15257
= 17 112
imp 15258 15259
imp 1311 15260
= 15257 221
imp 15262 3505
imp 3382 15263
all 15264
spec 226 5 2393
spec 15265 17 15266
spec 15261 1 15267
imp 12908 672
spec 206 17 2393
spec 15269 5 15270
mp 15255 15271 2393
mp 683 15268 15272
* 112 6
= 1 15274
refl 220
law 15276
subst 15275 220 221 2393 15277
mp 15256 15273 15278
subst 2706 5 17 15279 2792
mp 37 2393 15280
intro 15281
= 15257 220
imp 15283 3603
imp 132 15284
* 127 193
= 15286 221
= 127 5
imp 15287 15288
imp 2581 15289
all 15290
spec 226 17 2393
spec 15291 5 15292
spec 15285 1 15293
mp 117 15294 2393
mp 222 15295 2393
mp 37 2393 15296
intro 15297
mp 15255 15282 15298
intro 15299
dne 15300
intro 15301
gen 15302
gen 15303
gen 15304
mp 230 15254 15305
intro 15306
= 12501 0
= 127 128
= 1 8878
refl 9704
law 15311
subst 15310 9704 112 9708 15312
subst 15309 0 1 12819 15313
subst 3696 113 17 2393 15314
intro 15315
= 14391 0
= 9367 0
imp 15318 191
spec 218 64 2393
spec 15319 1 15320
+ 3705 5
= 15322 1
= 1 12917
mulS 1 5
law 15325
refl 12501
law 15327
subst 15324 12501 14391 15326 15328
subst 15323 12501 0 2393 15329
mp 15317 15321 15330
mp 191 15316 15331
intro 15332
+ 15274 12501
+ 15274 0
= 15334 15335
+ 1 12917
= 15337 2665
= 12917 0
imp 15338 15339
+ 1 12922
= 15341 13
= 12922 5
imp 15342 15343
all 15344
spec 46 12501 2393
spec 15345 0 15346
spec 15340 15274 15347
* 127 168
+ 15349 12917
= 15350 1
* 113 6
* 6947 168
= 15353 1
* 17 6
* 112 168
= 15356 1
+ 15349 0
= 1 15358
add0 15274
law 15360
refl 15335
law 15362
subst 15359 15335 15274 15361 15363
= 1 15349
refl 15274
law 15366
subst 15365 15274 15355 2393 15367
subst 15357 15274 15335 15364 15368
* 1 168
= 15353 15370
refl 15352
law 15372
subst 15371 113 17 2393 15373
subst 15354 15355 15335 15369 15374
+ 9326 112
+ 64 15376
+ 1 15377
= 1 15353
* 3503 2537
+ 5 127
* 15381 11256
= 15382 1
+ 1 64
+ 15384 15376
+ 11533 1
+ 5 9367
= 15386 15387
spec 22 64 8650
spec 15388 15376 15389
* 1 2537
* 112 2537
+ 15391 15392
* 5 11256
* 127 11256
+ 15394 15395
= 15396 1
+ 15384 15392
+ 11533 15395
= 15399 15386
= 15395 1
+ 112 9326
spec 9097 9326 9098
+ 9538 148
* 127 51
+ 15405 146
= 15406 1
+ 112 148
+ 127 146
= 15409 128
refl 15408
law 15411
subst 15410 148 9326 10081 15412
= 15406 11843
spec 53 112 2393
refl 15404
law 15416
subst 15414 9538 112 15415 15417
subst 15407 15408 15402 15413 15418
* 127 428
+ 15405 2794
= 15420 15421
spec 11611 51 11612
spec 15422 5 15423
subst 15401 15404 15402 15419 15424
subst 15401 15402 15376 15403 15425
refl 15398
law 15427
subst 15400 15392 15376 15426 15428
+ 1 15395
= 15396 15430
= 15394 1
+ 52 64
+ 8701 3705
+ 1 3705
= 15434 15435
refl 15433
law 15437
subst 15436 52 1 8763 15438
spec 8770 5 8771
subst 15432 15433 15384 15439 15440
refl 15393
law 15442
subst 15431 15391 15384 15441 15443
subst 15397 15398 15385 15429 15444
* 15381 1
+ 59 2794
= 15446 15447
spec 79 112 8781
spec 15448 2537 15449
subst 15383 15393 15385 15445 15450
subst 15383 15385 15378 15390 15451
* 3503 6
* 15381 168
= 15454 15446
refl 15453
law 15456
subst 15455 6 2537 11292 15457
spec 9097 1 9098
subst 15371 113 3503 15459 15373
subst 15354 15453 15380 15458 15460
subst 15354 15380 15378 15452 15461
subst 15379 15352 15378 15462 15373
+ 15376 15384
+ 9349 127
+ 15465 11533
= 15466 1
+ 64 112
+ 1 15468
+ 9326 15469
+ 3705 127
+ 5 15471
+ 9349 15472
= 15473 1
+ 9326 15468
+ 1 15475
+ 9349 15471
+ 5 15477
= 15478 8
+ 9349 9367
+ 3705 10711
= 15480 15481
spec 11735 64 11736
spec 15482 112 15483
refl 15476
law 15485
subst 15479 15475 15377 15484 15486
spec 11735 1 11736
spec 10713 15468 15488
subst 15474 15476 15378 15487 15489
+ 112 15384
+ 9326 15491
+ 127 11533
+ 9349 15493
= 15494 10711
= 15493 1
+ 112 64
+ 1 15497
+ 127 3705
+ 5 15499
= 15500 8
spec 9097 64 9098
refl 15498
law 15503
subst 15501 15497 15468 15502 15504
spec 9119 64 9120
subst 15496 15498 15469 15505 15506
refl 15492
law 15508
subst 15495 15491 15469 15507 15509
+ 15465 1
+ 9349 128
= 15511 15512
+ 9464 5
+ 15514 1
= 15515 11731
all 15516
spec 23 9326 2393
spec 15517 112 15518
spec 15513 15384 15519
subst 15467 15492 15470 15510 15520
subst 15467 15470 15378 15490 15521
+ 15376 12501
+ 15465 12917
= 15524 15511
= 12917 1
= 12917 59
subst 15527 6 2537 11292 15328
subst 15526 15391 15384 15441 15528
refl 15523
law 15530
subst 15525 12501 15384 15529 15531
= 15350 15337
= 15349 1
= 15349 2794
subst 15535 6 2537 11292 15367
subst 15534 15392 15376 15426 15536
refl 15334
law 15538
subst 15533 15274 15376 15537 15539
subst 15351 15523 15464 15532 15540
subst 15351 15464 15378 15522 15541
subst 15351 15378 15352 15463 15542
subst 15351 15352 15335 15375 15543
mp 15336 15348 15544
mp 15308 15333 15545
mp 3603 2393 15546
intro 15547
gen 15548
mp 116 2393 15549
intro 15550
dne 15551
intro 15552
intro 15553
gen 15554
gen 15555
gen 15556
mp 227 15307 15557
intro 15558
+ 5 193
= 15560 0
= 193 0
imp 15561 15562
imp 217 15563
all 15564
= 2665 0
imp 15566 2668
ind 217
mp 15567 15568 2687
= 9 0
nz 8
law 15571
s 18
= 15573 1
+ 17 6
= 1 15575
addS 5 1
law 15577
refl 15560
law 15579
subst 15576 15560 9 15578 15580
subst 15574 15560 0 2393 15581
mp 15570 15572 15582
intro 15583
dne 15584
intro 15585
intro 15586
gen 15587
mp 15565 15569 15588
gen 15589
mp 219 15559 15590
intro 15591
spec 7399 1 7400
spec 10323 5 15593
spec 6251 1 6252
mp 108 15595 2393
mp 187 15596 2393
mp 186 15594 15597
mp 204 15598 2393
mp 7381 7382 15599
intro 15600
dne 15601
intro 15602
intro 15603
gen 15604
gen 15605
mp 215 15592 15606
intro 15607
mp 192 12816 2393
spec 1303 1 2393
+ 238 5
= 15611 1
= 1 133
refl 135
law 15614
subst 15613 135 17 2393 15615
subst 8523 17 135 15616 8530
= 15611 128
+ 51 3503
+ 112 193
+ 127 6
= 1 15621
= 15621 1
+ 112 428
+ 127 2537
= 15625 1
+ 51 113
+ 51 6947
= 15628 428
refl 15627
law 15630
subst 15629 113 3503 15459 15631
+ 127 428
+ 51 128
= 15633 15634
spec 9109 51 9110
spec 15635 1 15636
subst 15626 15627 15619 15632 15637
= 15621 128
refl 15620
law 15640
subst 15639 193 428 11319 15641
subst 15623 15624 15619 15638 15642
subst 15622 15620 15619 15643 15641
+ 9493 1
+ 2521 5
= 15646 1
+ 2521 1
= 15648 15634
spec 2541 112 2542
spec 15649 1 15650
subst 15647 15627 15619 15632 15651
= 15611 13
refl 400
law 15654
subst 15653 261 9493 9718 15655
subst 15612 15645 15619 15652 15656
subst 15612 15619 15620 15644 15657
subst 15618 193 5 12055 15658
subst 15612 135 17 15617 15659
mp 1264 15610 15660
intro 15661
mp 1305 2393 15662
intro 15663
gen 15664
mp 196 15609 15665
intro 15666
dne 15667
mp 1267 2393 15668
intro 15669
= 112 113
= 1 9704
refl 11278
law 15673
subst 15672 11278 17 11681 15674
subst 15671 0 1 12819 15675
subst 3117 25 5 2393 15676
mp 37 2393 15677
intro 15678
dne 15679
mp 1267 2393 15680
intro 15681
mp 192 15670 15682
intro 15683
dne 15684
mp 1267 2393 15685
intro 15686
gen 15687
mp 107 2393 15688
intro 15689
dne 15690
intro 15691
intro 15692
gen 15693
gen 15694
mp 211 15608 15695
intro 15696
= 8 168
imp 15698 89
all 15699
imp 15700 89
imp 569 15701
all 15702
imp 206 15703
all 15704
imp 97 89
imp 15706 12846
all 15707
ind 206
mp 97 2393 10329
intro 15710
dne 15711
intro 15712
gen 15713
mp 15708 15709 15714
= 25 261
imp 15716 89
all 15717
imp 15718 89
spec 175 1 2393
spec 174 17 15720
spec 15269 1 2393
= 239 6
imp 15723 89
all 15724
imp 15725 89
imp 848 15726
spec 175 17 2393
spec 15727 1 15728
mp 121 15729 2393
subst 7396 193 5 12055 15730
mp 1267 2393 15731
intro 15732
mp 635 15722 15733
mp 627 15721 15734
subst 12904 193 5 12055 15735
mp 15719 2393 15736
intro 15737
gen 15738
mp 196 15609 15739
intro 15740
dne 15741
mp 15701 2393 15742
intro 15743
spec 97 6 2393
subst 12830 0 1 12819 15745
mp 15701 2393 15746
intro 15747
mp 192 15744 15748
intro 15749
dne 15750
intro 15751
gen 15752
intro 15753
gen 15754
mp 15705 15715 15755
mp 207 15697 15756
intro 15757
imp 15562 89
= 6 193
imp 15760 89
all 15761
imp 15762 89
imp 15759 15763
imp 198 15764
all 15765
imp 2668 89
= 0 193
imp 15768 89
all 15769
imp 15770 89
imp 15767 15771
ind 198
mp 2668 2393 2686
intro 15774
dne 15775
intro 15776
mp 15772 15773 15777
= 193 193
spec 15761 1 2393
refl 193
law 15781
mp 15779 15780 15782
intro 15783
intro 15784
intro 15785
gen 15786
mp 15766 15778 15787
mp 199 15758 15788
intro 15789
mp 186 15594 2393
spec 110 1 2393
spec 109 5 15792
subst 2706 5 1 2393 2792
mp 2796 15793 15794
mp 204 15791 15795
mp 7381 7382 15796
intro 15797
intro 15798
gen 15799
gen 15800
mp 190 15790 15801
intro 15802
nz 1
law 15804
= 15560 2674
+ 1 6
= 15807 2665
= 6 0
imp 15808 15809
+ 1 168
= 15811 13
= 168 5
imp 15812 15813
all 15814
spec 46 193 2393
spec 15815 0 15816
spec 15810 5 15817
= 15575 1
= 1 11278
refl 2674
law 15821
subst 15820 2674 5 11282 15822
subst 11255 5 2674 15823 2393
+ 17 2537
= 15825 1
+ 17 428
= 15827 11265
spec 8950 51 8951
spec 15828 1 15829
subst 15826 2539 11252 11263 15830
= 15575 25
subst 15832 193 428 11319 15580
subst 15819 10181 11252 15831 15833
subst 15819 11252 7 11297 15834
subst 15819 7 2674 15824 15835
mp 15806 15818 15836
mp 15562 15805 15837
mp 89 2393 15838
intro 15839
gen 15840
mp 179 2393 15841
intro 15842
dne 15843
intro 15844
gen 15845
mp 182 15803 15846
intro 15847
spec 13191 1 2393
+ 261 5
= 15850 193
subst 3512 25 5 2393 3524
subst 2706 5 25 15852 2792
= 15850 1
+ 51 42
s 25
s 135
= 1 15857
= 15857 1
+ 42 51
+ 5 112
+ 15861 51
= 15862 1
+ 1 11256
spec 10182 17 10184
+ 1 11274
+ 5 9700
= 15867 8
refl 15866
law 15869
subst 15868 11274 11256 11676 15870
+ 15861 1
= 15872 8948
spec 22 17 8650
spec 15873 51 15874
subst 15863 15866 15864 15871 15875
subst 15863 15864 15855 15865 15876
s 42
= 1 15862
+ 42 0
s 15880
+ 15861 0
s 15882
= 15883 193
add0 42
law 15885
refl 15881
law 15887
subst 15884 15880 42 15886 15888
addS 42 0
law 15890
subst 15863 15881 15878 15889 15891
refl 15860
law 15893
subst 15879 15860 15878 15892 15894
= 15857 193
spec 7138 1 7139
refl 15856
law 15898
subst 15896 25 42 15897 15899
subst 15859 15878 15860 15895 15900
subst 15859 15860 15855 15877 15901
subst 15858 15856 15855 15902 15899
+ 9493 5
= 15904 1
+ 51 135
= 15906 428
refl 11265
law 15908
subst 15907 25 42 15897 15909
= 15645 15627
spec 2541 17 2542
spec 15911 1 15912
subst 15905 11265 15855 15910 15913
= 15850 13
refl 169
law 15916
subst 15915 168 11256 11691 15917
subst 15854 11264 15855 15914 15918
subst 15854 15855 15856 15903 15919
subst 15851 25 5 15853 15920
mp 170 15849 15921
intro 15922
mp 13193 2393 15923
intro 15924
gen 15925
mp 107 2393 15926
intro 15927
dne 15928
intro 15929
gen 15930
gen 15931
mp 176 15848 15932
intro 15933
spec 130 1 2393
+ 113 5
= 15936 18
= 9416 113
= 6947 112
imp 15938 15939
= 6833 8
= 6832 5
imp 15941 15942
all 15943
spec 40 113 2393
spec 15944 17 15945
spec 15940 5 15946
+ 6947 17
= 15948 1
+ 1 15861
+ 133 5
= 1 15951
= 15951 1
+ 17 127
+ 15954 5
= 15955 1
+ 5 3503
spec 32 112 8966
+ 17 6947
= 15959 25
refl 8948
law 15961
subst 15960 113 3503 15459 15962
+ 15954 1
+ 17 128
= 15964 15965
spec 8608 112 8609
spec 15966 1 15967
subst 15956 8948 15957 15963 15968
subst 15956 15957 15950 15958 15969
= 15951 13
spec 9097 5 9098
refl 159
law 15973
subst 15971 135 15861 15972 15974
subst 15953 15872 15950 15970 15975
subst 15952 159 15950 15976 15974
+ 3503 5
+ 15381 17
= 15979 1
+ 1 135
+ 5 133
= 15982 8
refl 15981
law 15984
subst 15983 135 15861 15972 15985
+ 15381 1
= 15987 9118
spec 22 112 8650
spec 15988 5 15989
subst 15980 15981 15950 15986 15990
= 15948 42
refl 15936
law 15993
subst 15992 113 3503 15459 15994
subst 15949 15978 15950 15991 15995
subst 15949 15950 159 15977 15996
subst 15949 159 18 2393 15997
mp 15937 15947 15998
mp 114 15935 15999
intro 16000
mp 132 2393 16001
intro 16002
gen 16003
mp 162 2393 16004
intro 16005
dne 16006
intro 16007
gen 16008
gen 16009
gen 16010
mp 167 15934 16011
intro 16012
* 240 112
+ 16014 1
= 16015 146
imp 16016 89
all 16017
imp 16018 89
* 457 127
+ 16020 1
= 16021 16014
imp 16022 89
all 16023
imp 16024 89
+ 9326 2794
+ 16014 16026
= 16027 146
spec 16023 16026 2393
+ 9349 64
+ 16020 16030
= 16031 3739
= 1 8496
refl 764
law 16034
subst 16033 764 127 2393 16035
subst 5173 127 764 16036 5334
* 8496 5
+ 9349 16038
+ 16020 16039
* 8496 1
= 16040 16041
= 1 6947
refl 113
law 16044
subst 16043 113 17 2393 16045
subst 8523 17 113 16046 8530
= 16040 1
+ 9326 9464
+ 5105 16049
+ 64 16050
* 764 113
* 8496 6947
= 1 16053
= 16053 1
+ 5 240
* 16056 3503
+ 17 457
* 16058 15381
= 16059 1
+ 64 9326
+ 5105 9464
+ 16061 16062
+ 3705 9349
* 127 457
+ 4751 16065
+ 16064 16066
= 16067 1
+ 9326 16062
+ 64 16069
+ 9349 16066
+ 3705 16071
= 16072 9367
+ 9349 8578
+ 4751 10711
= 16074 16075
spec 11735 5105 11736
spec 16076 9464 16077
refl 16070
law 16079
subst 16073 16069 16050 16078 16080
+ 16064 1
= 16082 15481
spec 9484 9326 9485
spec 16083 16062 16084
subst 16068 16070 16051 16081 16085
* 5 3503
* 240 3503
+ 16087 16088
* 17 15381
* 457 15381
+ 16090 16091
= 16092 1
+ 16061 16088
+ 16064 16091
= 16095 16082
= 16091 1
+ 8862 16014
+ 4759 16020
= 16099 1
+ 5105 16014
+ 4751 16020
= 16102 8578
spec 3716 112 3717
refl 16101
law 16105
subst 16103 16014 9464 16104 16106
+ 1 16020
= 16099 16108
refl 16098
law 16110
subst 16109 8862 5105 9182 16111
subst 16100 16101 16062 16107 16112
* 457 8
+ 4759 3688
= 16114 16115
* 494 8
+ 3749 3687
= 16117 16118
all 16119
spec 74 240 2393
spec 16120 1 16121
spec 16116 112 16122
subst 16097 16098 16062 16113 16123
refl 16094
law 16125
subst 16096 16088 16062 16124 16126
+ 1 16091
= 16092 16128
= 16090 1
+ 59 9326
+ 69 9349
= 16132 11555
refl 16131
law 16134
subst 16133 59 64 10767 16135
spec 8718 1 8719
spec 72 112 16137
subst 16130 16131 16061 16136 16138
refl 16089
law 16140
subst 16129 16087 16061 16139 16141
subst 16093 16094 16063 16127 16142
* 16058 1
+ 70 3688
= 16144 16145
* 135 1
+ 601 59
= 16147 16148
all 16149
spec 80 5 2393
spec 16150 240 16151
spec 16146 3503 16152
subst 16060 16089 16063 16143 16153
subst 16060 16063 16051 16086 16154
* 16056 113
* 16058 6947
= 16157 16144
refl 16156
law 16159
subst 16158 113 3503 15459 16160
* 1 6947
= 16053 16162
spec 8809 5 8810
refl 16052
law 16165
subst 16163 764 16056 16164 16166
subst 16055 16156 16057 16161 16167
subst 16055 16057 16051 16155 16168
subst 16054 16052 16051 16169 16166
+ 5105 9326
+ 64 16171
+ 9464 16172
+ 4751 9349
+ 3705 16174
+ 16065 16175
= 16176 1
+ 9464 16171
+ 64 16178
+ 16065 16174
+ 3705 16180
= 16181 9367
= 16180 1
+ 9464 9326
+ 5105 16184
+ 16065 9349
+ 4751 16186
= 16187 8578
+ 16065 1
+ 1 16065
= 16189 16190
spec 15 9464 2393
spec 16191 9326 16192
refl 16185
law 16194
subst 16188 16184 16049 16193 16195
+ 16065 8578
+ 4751 16189
= 16197 16198
* 240 494
+ 16200 8
+ 16200 1
+ 5 16202
= 16201 16203
all 16204
spec 34 9464 2393
spec 16205 5105 16206
spec 16199 9326 16207
subst 16183 16185 16050 16196 16208
refl 16179
law 16210
subst 16182 16178 16050 16209 16211
+ 16065 9367
+ 3705 16189
= 16213 16214
spec 16205 64 16206
spec 16215 16171 16216
subst 16177 16179 16051 16212 16217
* 764 1
+ 9326 16219
+ 9464 16220
+ 16065 16039
= 16222 16189
= 16039 1
+ 64 5105
+ 9326 16225
+ 3705 4751
+ 9349 16227
= 16228 1
+ 9326 5105
+ 64 16230
+ 9349 4751
+ 3705 16232
= 16233 9367
spec 11556 5105 11557
refl 16231
law 16236
subst 16234 16230 16171 16235 16237
spec 15482 5105 15483
subst 16229 16231 16172 16238 16239
= 16039 10711
= 16038 1
* 16056 1
* 16058 5
= 16244 1
+ 59 8862
+ 69 4759
= 16247 1
+ 64 8862
+ 3705 4759
= 16250 9367
refl 16249
law 16252
subst 16251 8862 5105 9182 16253
= 16247 9186
refl 16246
law 16256
subst 16255 59 64 10767 16257
subst 16248 16249 16225 16254 16258
spec 16146 1 16152
subst 16245 16246 16225 16259 16260
= 16038 64
refl 16219
law 16263
subst 16262 764 16056 16164 16264
subst 16242 16243 16225 16261 16265
refl 16220
law 16267
subst 16241 16219 16225 16266 16268
subst 16224 16226 16172 16240 16269
refl 16221
law 16271
subst 16223 16220 16172 16270 16272
+ 1 16039
= 16040 16274
+ 16014 16220
refl 16276
law 16277
subst 16275 16014 9464 16104 16278
subst 16048 16221 16173 16273 16279
subst 16048 16173 16051 16218 16280
subst 16048 16051 16052 16170 16281
subst 16042 113 17 16047 16282
subst 16032 764 127 16037 16283
mp 16028 16029 16284
intro 16285
mp 16025 2393 16286
intro 16287
gen 16288
mp 116 2393 16289
intro 16290
dne 16291
mp 16019 2393 16292
intro 16293
gen 16294
mp 131 2393 16295
intro 16296
dne 16297
intro 16298
intro 16299
gen 16300
gen 16301
gen 16302
gen 16303
mp 158 16013 16304
intro 16305
+ 1177 1
= 16307 133
imp 16308 89
all 16309
imp 16310 89
+ 457 127
+ 16312 1
= 16313 1177
imp 16314 89
all 16315
imp 16316 89
+ 1177 8
= 16318 133
spec 16315 8 2393
+ 16312 18
= 16321 3503
+ 8496 1
= 16321 16323
= 16321 1
+ 112 240
+ 5 16326
+ 1 16327
+ 764 113
+ 8496 6947
= 1 16330
= 16330 1
+ 16056 3503
+ 16058 15381
= 16334 1
+ 1 16326
+ 5 16336
spec 32 16326 8966
+ 240 3503
+ 5 16339
+ 457 15381
+ 17 16341
= 16342 25
= 16341 1
+ 1 1177
+ 5 16312
= 16346 8
spec 8809 112 8810
refl 16345
law 16349
subst 16347 1177 16326 16348 16350
+ 457 8
+ 5 1030
= 16352 16353
+ 494 8
+ 5 1673
= 16355 16356
all 16357
spec 34 240 2393
spec 16358 1 16359
spec 16354 112 16360
subst 16344 16345 16336 16351 16361
refl 16340
law 16363
subst 16343 16339 16336 16362 16364
+ 16058 1
+ 17 1030
= 16366 16367
spec 8608 240 8609
spec 16368 3503 16369
subst 16335 16340 16337 16365 16370
subst 16335 16337 16328 16338 16371
+ 16056 113
+ 16058 6947
= 16374 16366
refl 16373
law 16376
subst 16375 113 3503 15459 16377
+ 1 6947
= 16330 16379
refl 16329
law 16381
subst 16380 764 16056 16164 16382
subst 16332 16373 16333 16378 16383
subst 16332 16333 16328 16372 16384
subst 16331 16329 16328 16385 16382
+ 16326 13
+ 127 457
+ 16388 8659
= 16389 1
+ 1 16056
+ 112 16391
+ 5 16058
+ 127 16393
= 16394 1
+ 112 16056
+ 1 16396
+ 127 16058
+ 5 16398
= 16399 8
+ 127 25
= 16401 15965
spec 9109 5 9110
spec 16402 240 16403
refl 16397
law 16405
subst 16400 16396 16327 16404 16406
spec 9119 16056 9120
subst 16395 16397 16328 16407 16408
+ 240 13
+ 112 16410
+ 457 8659
+ 127 16412
= 16413 128
= 16412 1
+ 1 764
+ 5 8496
= 16417 8
refl 16416
law 16419
subst 16418 764 16056 16164 16420
spec 16354 5 16360
subst 16415 16416 16391 16421 16422
refl 16411
law 16424
subst 16414 16410 16391 16423 16425
+ 16388 1
+ 127 1030
= 16427 16428
+ 764 1
= 16430 9106
all 16431
spec 23 112 2393
spec 16432 240 16433
spec 16429 13 16434
subst 16390 16411 16392 16426 16435
subst 16390 16392 16328 16409 16436
+ 16326 8
+ 16388 18
= 16439 16427
refl 16438
law 16441
subst 16440 8 13 8908 16442
+ 1 18
= 16321 16444
refl 16318
law 16446
subst 16445 1177 16326 16348 16447
subst 16325 16438 16387 16443 16448
subst 16325 16387 16328 16437 16449
subst 16325 16328 16329 16386 16450
subst 16324 113 17 16047 16451
subst 16322 764 127 16037 16452
mp 16319 16320 16453
intro 16454
mp 16317 2393 16455
intro 16456
gen 16457
mp 116 2393 16458
intro 16459
dne 16460
mp 16311 2393 16461
intro 16462
gen 16463
mp 131 2393 16464
intro 16465
dne 16466
intro 16467
intro 16468
gen 16469
gen 16470
gen 16471
gen 16472
mp 145 16306 16473
intro 16474
= 9117 17
spec 13104 8 2393
+ 240 18
= 16478 1
= 16478 13
= 1 6832
subst 16481 6947 112 2393 6954
refl 112
law 16483
subst 10516 112 6947 16482 16484
+ 1 15381
+ 6832 5
= 1 16487
= 16487 1
+ 7135 5
= 16490 1
+ 5 2546
spec 32 127 8966
+ 17 764
= 16494 25
spec 2528 1 2529
refl 9118
law 16497
subst 16495 128 2546 16496 16498
+ 7135 1
+ 17 1791
= 16500 16501
spec 8608 127 8609
spec 16502 1 16503
subst 16491 9118 16492 16499 16504
subst 16491 16492 16486 16493 16505
= 16487 13
spec 2528 5 2529
refl 9416
law 16509
subst 16507 6947 15381 16508 16510
subst 16489 15987 16486 16506 16511
subst 16488 9416 16486 16512 16510
+ 127 13
+ 240 8659
= 16515 1
+ 5 6832
= 16517 8
refl 16379
law 16519
subst 16518 6947 15381 16508 16520
all 16354
spec 34 127 2393
spec 16522 1 16523
spec 9108 5 16524
subst 16516 16379 16486 16521 16525
= 16478 1791
refl 9117
law 16528
subst 16527 8 13 8908 16529
subst 16479 16514 16486 16526 16530
subst 16479 16486 9416 16513 16531
subst 16480 6947 112 16485 16532
subst 16479 113 17 16047 16533
mp 16476 16477 16534
intro 16535
mp 13106 2393 16536
intro 16537
gen 16538
mp 116 2393 16539
intro 16540
dne 16541
mp 3382 2393 16542
intro 16543
gen 16544
mp 116 2393 16545
intro 16546
dne 16547
intro 16548
intro 16549
gen 16550
gen 16551
gen 16552
mp 126 16475 16553
intro 16554
spec 106 0 2393
= 11278 1
subst 16557 5 1 2393 11282
mp 2675 16556 16558
intro 16559
intro 16560
gen 16561
gen 16562
mp 111 16555 16563
intro 16564
= 11303 193
spec 100 51 2393
= 1 6
subst 16568 193 428 11319 15782
subst 11307 428 193 16569 11305
mp 16566 16567 16570
intro 16571
gen 16572
mp 103 16565 16573
intro 16574
spec 95 1 2393
spec 3 1 2393
mp 3 16576 16577
intro 16578
gen 16579
mp 98 16575 16580
intro 16581
= 2665 1
spec 90 0 2393
mp 16583 16584 2681
intro 16585
gen 16586
mp 93 16582 16587
intro 16588
* 69 193
* 17 221
= 16590 16591
imp 84 16592
all 16593
* 59 0
* 1 0
* 5 16596
= 16595 16597
ind 84
* 69 0
= 16600 1
* 5 0
* 17 0
= 16603 70
= 1 16602
mul0 1
law 16606
refl 16596
law 16608
subst 16605 16596 0 16607 16609
refl 16602
law 16611
subst 16604 0 16596 16610 16612
= 1 16603
mul0 5
law 16615
subst 16614 16602 0 16616 16612
subst 3616 16602 16597 16613 16617
mul0 59
law 16619
subst 16601 0 16597 16618 16620
mp 16598 16599 16621
* 657 6
= 16623 1
+ 82 69
* 657 5
+ 16626 657
= 16627 1
+ 83 69
+ 11978 657
= 16630 1
+ 59 5
* 17 16632
+ 69 17
* 112 16634
= 16635 601
= 1 15355
mulS 5 1
law 16638
refl 221
law 16640
subst 16637 221 16632 16639 16641
refl 16633
law 16643
subst 16636 16632 221 16642 16644
= 1 16635
+ 69 1
* 112 16647
+ 11978 601
= 16648 16649
spec 9552 59 9553
spec 16650 5 16651
subst 16646 16633 16629 16652 16644
subst 16631 16633 16591 16645 16653
= 16627 11061
refl 16625
law 16656
subst 16655 82 83 2393 16657
subst 16628 16629 16591 16654 16658
mulS 69 1
law 16660
subst 16624 16625 16591 16659 16661
intro 16662
gen 16663
mp 16594 16622 16664
gen 16665
gen 16666
mp 87 16589 16667
intro 16668
* 1573 5
= 16670 1
* 1 18
* 5 1573
= 16673 1
+ 10679 64
+ 9326 3705
= 16676 1
+ 70 64
+ 148 3705
+ 148 1
= 16679 16680
spec 66 1 2393
spec 65 5 16682
refl 16678
law 16684
subst 16681 64 59 16683 16685
= 16676 15435
spec 65 17 16682
refl 16675
law 16689
subst 16687 10679 70 16688 16690
subst 16677 16678 77 16686 16691
* 5 113
+ 9326 59
= 16693 16694
spec 73 17 8755
spec 16695 5 16696
subst 16674 16675 77 16692 16697
* 1573 1
* 1 1573
= 16699 16700
spec 66 18 2393
spec 16701 1 16702
subst 16671 16672 77 16698 16703
gen 16704
gen 16705
gen 16706
mp 81 16669 16707
intro 16708
* 17 15560
+ 69 220
= 16710 16711
imp 72 16712
all 16713
* 5 2665
+ 59 16602
= 16715 16716
ind 72
* 17 2674
= 16719 1
= 69 1
+ 59 0
+ 69 0
= 16723 16647
refl 16722
law 16725
subst 16724 0 16602 16617 16726
= 1 16723
add0 59
law 16729
subst 16728 16722 59 16730 16726
subst 16721 16722 16716 16727 16731
= 16719 70
refl 16715
law 16734
subst 16733 2665 1 2681 16735
subst 16720 59 16716 16732 16736
mp 16717 16718 16737
* 112 15575
= 16739 1
* 17 9
* 112 15573
= 16742 1
+ 68 17
* 112 18
+ 16745 112
= 16746 1
+ 71 17
+ 657 148
+ 16749 112
= 16750 1
+ 70 17
+ 69 16752
+ 148 112
+ 657 16754
+ 657 1
= 16755 16756
mulS 17 1
law 16758
subst 15275 220 16752 16759 15277
refl 16753
law 16761
subst 16757 16752 220 16760 16762
+ 16749 1
+ 657 16680
= 16764 16765
+ 2704 5
+ 16767 1
+ 2704 8
= 16768 16769
all 16770
spec 23 69 2393
spec 16771 70 16772
spec 16766 17 16773
subst 16751 16753 16711 16763 16774
= 16746 3503
refl 16744
law 16777
subst 16776 68 71 2393 16778
subst 16747 16748 16711 16775 16779
mulS 17 8
law 16781
subst 16743 16744 16711 16780 16782
= 16739 601
refl 16710
law 16785
subst 16784 15560 9 15578 16786
subst 16740 16741 16711 16783 16787
intro 16788
gen 16789
mp 16714 16738 16790
gen 16791
gen 16792
mp 75 16709 16793
intro 16794
= 221 14133
imp 65 16796
all 16797
= 16596 48
ind 65
= 16602 1
* 0 5
= 1 16802
spec 49 1 2393
refl 48
law 16805
subst 16803 48 0 16804 16806
subst 16801 0 48 16807 16607
mp 16799 16800 16808
= 15355 1
= 16634 1
+ 64 5
= 1 6267
spec 62 1 2393
spec 61 5 16814
refl 14133
law 16816
subst 16813 14133 16812 16815 16817
= 16634 42
refl 16632
law 16820
subst 16819 59 64 2393 16821
subst 16811 16812 14133 16818 16822
subst 16810 16632 14133 16823 16639
intro 16824
gen 16825
mp 16798 16809 16826
gen 16827
mp 67 16795 16828
intro 16829
* 6 193
+ 221 193
= 16831 16832
imp 61 16833
all 16834
+ 16596 0
= 14273 16836
ind 61
= 14277 1
+ 16602 0
= 1 16840
add0 16596
law 16842
refl 16836
law 16844
subst 16841 16836 16596 16843 16845
subst 3616 16596 16836 16846 16610
subst 16839 0 16836 16847 14281
mp 16837 16838 16848
* 168 6
= 16850 1
+ 377 168
= 16852 1
+ 60 6
+ 69 5
+ 16855 168
= 16856 1
+ 60 5
s 16858
+ 16855 17
s 16860
= 16861 1
+ 16632 1
s 16863
+ 16634 5
s 16865
= 16866 1
+ 16632 193
+ 16634 6
= 16869 15807
refl 16868
law 16871
subst 16870 16632 221 16642 16872
= 1 16869
addS 16632 1
law 16875
subst 16874 16868 16864 16876 16872
subst 16867 16868 16832 16873 16877
= 16861 193
+ 16855 1
+ 16647 5
= 16880 16881
+ 747 1
+ 16756 5
= 16883 16884
all 16885
spec 29 59 2393
spec 16886 1 16887
spec 16882 5 16888
refl 16859
law 16890
subst 16879 16858 16863 16889 16891
subst 16862 16864 16832 16878 16892
addS 60 5
law 16894
subst 16857 16859 16832 16893 16895
= 16852 15811
subst 16897 58 60 2393 14401
subst 16853 16854 16832 16896 16898
mulS 6 1
law 16900
subst 16851 14399 16832 16899 16901
intro 16902
gen 16903
mp 16835 16849 16904
gen 16905
mp 63 16830 16906
intro 16907
* 51 193
= 16909 193
imp 56 16910
all 16911
* 51 0
= 16913 0
ind 56
mul0 51
law 16916
mp 16914 16915 16917
* 51 6
= 16919 1
+ 55 51
+ 358 51
= 16922 1
+ 55 0
s 16924
+ 358 0
s 16926
= 16927 1
s 55
= 359 193
refl 16929
law 16931
subst 16930 55 1 2393 16932
= 16927 193
add0 55
law 16935
refl 16925
law 16937
subst 16934 16924 55 16936 16938
subst 16928 16929 193 16933 16939
addS 55 0
law 16941
subst 16923 16925 193 16940 16942
mulS 51 1
law 16944
subst 16920 16921 193 16943 16945
intro 16946
gen 16947
mp 16912 16918 16948
mp 57 16908 16949
intro 16950
= 8701 1
+ 16596 1
+ 16602 5
= 16954 1
= 16954 13
refl 16953
law 16957
subst 16956 16596 0 16607 16958
subst 16955 2 1 16577 16959
mulS 1 0
law 16961
subst 16952 16953 1 16960 16962
gen 16963
mp 54 16951 16964
intro 16965
* 0 193
= 16967 0
imp 49 16968
all 16969
* 0 0
= 16971 0
ind 49
mul0 0
law 16974
mp 16972 16973 16975
* 0 6
= 16977 1
+ 48 0
+ 16802 0
= 16980 1
add0 48
law 16982
subst 16981 48 0 2393 16983
mulS 0 1
law 16985
subst 16978 16979 0 16984 16986
intro 16987
gen 16988
mp 16970 16976 16989
mp 50 16966 16990
intro 16991
= 113 25
imp 16993 3603
= 128 8
imp 16995 15288
all 16996
spec 40 17 2393
spec 16997 5 16998
spec 16994 1 16999
= 15861 1
spec 14 5 11304
subst 17001 13 8 17002 2393
subst 2611 42 8 17003 15897
mp 36 17000 17004
intro 17005
gen 17006
gen 17007
gen 17008
mp 47 16992 17009
intro 17010
+ 17 193
= 17012 15560
imp 17013 37
imp 38 17014
all 17015
= 2674 2665
imp 17017 104
ind 38
subst 16557 2665 1 2681 2393
subst 2756 2674 1 17020 15823
intro 17021
mp 17018 17019 17022
= 15856 9
inj 25 8
law 17025
+ 112 6
= 17027 1
subst 17028 15560 9 15578 2393
= 1 17027
addS 17 1
law 17031
refl 17012
law 17033
subst 17030 17012 15856 17032 17034
subst 15859 17012 9 17029 17035
mp 17024 17026 17036
mp 36 2393 17037
intro 17038
intro 17039
gen 17040
mp 17016 17023 17041
gen 17042
gen 17043
mp 41 17011 17044
intro 17045
+ 112 18
= 17047 1
+ 1573 5
= 17049 1
+ 8659 1
+ 17 112
+ 17052 1
= 17053 9394
spec 8608 17 8609
spec 17054 1 17055
= 17049 13
spec 7138 5 7139
refl 19
law 17059
subst 17057 18 8659 17058 17060
subst 17050 17051 31 17056 17061
= 1 17049
+ 1573 1
= 17064 9393
spec 9418 5 9419
spec 17065 1 17066
subst 17063 19 20 17067 17060
subst 17048 19 31 17062 17068
gen 17069
gen 17070
gen 17071
mp 35 17046 17072
intro 17073
+ 17 13
+ 135 17
= 1 17076
spec 9418 1 9419
spec 8607 5 17078
refl 26
law 17080
subst 17077 26 17075 17079 17081
= 17047 113
refl 20
law 17084
subst 17083 8 13 8908 17085
subst 17048 17075 26 17082 17086
subst 17050 20 26 17087 17067
gen 17088
gen 17089
gen 17090
mp 30 17074 17091
intro 17092
+ 18 193
+ 17 15560
= 17094 17095
imp 21 17096
all 17097
+ 8 0
+ 5 2665
= 17099 17100
ind 21
+ 18 0
= 17103 1
= 1 2674
refl 2665
law 17106
subst 17105 2665 1 2681 17107
refl 8
law 17109
subst 3502 1 2665 17108 17110
add0 8
law 17112
subst 17104 8 17100 17111 17113
mp 17101 17102 17114
+ 1573 6
= 17116 1
s 19
s 17049
= 17119 1
s 20
s 17047
= 17122 1
+ 17 9
+ 112 15573
= 17125 113
refl 17124
law 17127
subst 17126 9 15560 15581 17128
= 1 17125
addS 17 8
law 17131
subst 17130 17124 17121 17132 17128
subst 17123 17124 17095 17129 17133
= 17119 193
refl 17118
law 17136
subst 17135 19 20 2393 17137
subst 17120 17121 17095 17134 17138
addS 18 1
law 17140
subst 17117 17118 17095 17139 17141
intro 17142
gen 17143
mp 17098 17115 17144
gen 17145
gen 17146
mp 24 17093 17147
intro 17148
= 15560 11247
imp 14 17150
all 17151
= 2665 2
ind 14
+ 0 5
= 1 17155
refl 2
law 17157
subst 17156 2 1 16577 17158
subst 2675 1 2 17159 2681
mp 17153 17154 17160
s 13
= 1 11250
spec 11 1 2393
spec 10 5 17164
subst 17163 11247 17162 17165 11321
= 15573 193
refl 9
law 17168
subst 17167 8 13 2393 17169
subst 15574 17162 11247 17166 17170
subst 15819 9 11247 17171 15578
intro 17172
gen 17173
mp 17152 17161 17174
gen 17175
mp 16 17149 17176
intro 17177
+ 6 193
s 15560
= 17179 17180
imp 10 17181
all 17182
+ 193 0
= 17184 11308
ind 10
+ 6 0
= 17187 1
subst 15760 1 2665 17108 15782
add0 193
law 17190
subst 17188 193 11308 17189 17191
mp 17185 17186 17192
+ 168 6
= 17194 1
s 7
s 11253
= 17197 1
s 9
s 15573
= 17200 193
refl 17199
law 17202
subst 17201 9 15560 15581 17203
= 17197 193
refl 17196
law 17206
subst 17205 7 9 2393 17207
subst 17198 17199 17180 17204 17208
addS 6 1
law 17210
subst 17195 17196 17180 17209 17211
intro 17212
gen 17213
mp 17183 17193 17214
gen 17215
mp 12 17178 17216
intro 17217
+ 0 193
= 17219 193
imp 3 17220
all 17221
+ 0 0
= 17223 0
ind 3
add0 0
law 17226
mp 17224 17225 17227
+ 0 6
= 17229 1
s 2
s 17155
= 17232 193
refl 17231
law 17234
subst 17233 2 1 2393 17235
addS 0 1
law 17237
subst 17230 17231 193 17236 17238
intro 17239
gen 17240
mp 17222 17228 17241
mp 4 17218 17242"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n8 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (n0 + n1)) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = (n0 + n1)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = (n0 + n1)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n0 + n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + n1)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n8 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n2 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((((∃ n5 : Nat, (((Nat.succ (n0 + n1)) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (n0 + n1))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = (n0 + n1)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n0 + n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + n1)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n2 = (n3 * n4)))))))))) :=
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
