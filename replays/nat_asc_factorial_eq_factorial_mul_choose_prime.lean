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
v n8
+ 74 104
= 103 105
imp 106 9
all 107
imp 108 9
v n7
+ 104 110
= 103 111
imp 109 112
+ 105 3
= 114 1
imp 115 9
all 116
imp 117 9
= 3 0
imp 118 119
imp 120 9
imp 113 121
imp 122 9
= 31 104
imp 124 9
all 125
imp 126 9
= 5 0
imp 127 128
+ 104 3
= 130 5
imp 131 9
all 132
imp 133 9
+ 25 32
= 135 39
= 24 74
imp 137 9
all 138
imp 139 9
imp 140 68
all 141
all 142
v n5
s 144
+ 145 3
s 110
* 147 5
s 148
= 146 149
imp 150 9
all 151
imp 152 9
* 3 149
+ 154 144
= 13 155
imp 156 9
all 157
imp 158 9
imp 159 9
imp 153 160
imp 161 9
imp 162 9
imp 143 163
imp 164 9
imp 165 9
imp 22 166
imp 167 9
imp 168 9
all 169
imp 170 9
imp 171 9
all 172
imp 173 9
v n16
= 24 175
imp 176 9
all 177
imp 178 9
imp 179 68
all 180
all 181
v n14
s 183
* 184 5
s 185
= 73 186
imp 187 9
all 188
imp 189 9
* 3 186
+ 191 39
= 13 192
imp 193 9
all 194
imp 195 9
imp 196 9
imp 190 197
imp 198 9
imp 199 9
imp 182 200
imp 201 9
imp 202 9
imp 22 203
imp 204 9
imp 205 9
all 206
imp 207 9
imp 208 9
all 209
imp 210 9
= 24 104
imp 212 9
all 213
imp 214 9
imp 215 68
all 216
all 217
s 32
+ 219 3
v n6
s 221
* 222 5
s 223
= 220 224
imp 225 9
all 226
imp 227 9
* 3 224
+ 229 32
= 13 230
imp 231 9
all 232
imp 233 9
imp 234 9
imp 228 235
imp 236 9
imp 237 9
imp 218 238
imp 239 9
imp 240 9
imp 22 241
imp 242 9
imp 243 9
all 244
imp 245 9
imp 246 9
all 247
imp 248 9
* 5 3
* 250 144
= 251 13
imp 252 9
imp 249 253
imp 254 9
imp 255 9
imp 211 256
imp 257 9
imp 258 9
imp 174 259
imp 260 9
imp 261 9
imp 136 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 134 276
imp 277 9
imp 129 278
imp 279 9
imp 280 9
imp 123 281
imp 282 9
imp 283 9
all 284
imp 285 9
= 144 250
imp 287 9
imp 286 288
imp 289 9
imp 290 9
imp 102 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
+ 221 144
= 103 300
imp 301 9
all 302
imp 303 9
+ 1 5
+ 144 39
= 305 306
imp 304 307
+ 300 3
= 309 1
imp 310 9
all 311
imp 312 9
imp 313 128
imp 314 9
imp 308 315
imp 316 9
= 24 144
imp 318 9
all 319
imp 320 9
imp 321 119
+ 144 3
= 323 13
imp 324 9
all 325
imp 326 9
+ 104 32
= 328 144
v n10
= 24 330
imp 331 9
all 332
imp 333 9
imp 334 68
all 335
all 336
s 104
* 338 5
s 339
= 146 340
imp 341 9
all 342
imp 343 9
* 3 340
+ 345 144
= 13 346
imp 347 9
all 348
imp 349 9
imp 350 9
imp 344 351
imp 352 9
imp 353 9
imp 337 354
imp 355 9
imp 356 9
imp 22 357
imp 358 9
imp 359 9
all 360
imp 361 9
imp 362 9
all 363
imp 364 9
v n13
= 24 366
imp 367 9
all 368
imp 369 9
imp 370 68
all 371
all 372
s 25
* 374 5
s 375
= 73 376
imp 377 9
all 378
imp 379 9
* 3 376
+ 381 39
= 13 382
imp 383 9
all 384
imp 385 9
imp 386 9
imp 380 387
imp 388 9
imp 389 9
imp 373 390
imp 391 9
imp 392 9
imp 22 393
imp 394 9
imp 395 9
all 396
imp 397 9
imp 398 9
all 399
imp 400 9
* 250 39
= 402 13
imp 403 9
imp 249 404
imp 405 9
imp 406 9
imp 401 407
imp 408 9
imp 409 9
imp 365 410
imp 411 9
imp 412 9
imp 329 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
imp 421 9
all 422
imp 423 9
imp 424 9
all 425
imp 426 9
imp 327 427
imp 428 9
imp 322 429
imp 430 9
* 13 3
= 32 432
imp 431 433
imp 317 434
imp 174 435
imp 299 436
all 437
all 438
all 439
all 440
all 441
all 442"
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
imp 1657 89
all 1872
imp 1873 89
imp 1874 1772
+ 1656 1
= 1876 51
imp 1877 89
all 1878
imp 1879 89
imp 1880 191
imp 1881 89
imp 1875 1882
imp 1883 89
= 7 457
imp 1885 89
all 1886
imp 1887 89
imp 1888 1306
= 1030 5
imp 1890 89
all 1891
imp 1892 89
= 1035 127
imp 1112 1378
imp 1895 89
imp 1896 89
imp 1509 1897
imp 1898 89
imp 1899 89
imp 1894 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1893 1914
imp 1915 89
imp 1889 1916
imp 1917 89
imp 1918 89
imp 1884 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
+ 935 902
= 428 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 1652
+ 1925 1
= 1931 51
imp 1932 89
all 1933
imp 1934 89
imp 1935 191
imp 1936 89
imp 1930 1937
imp 1938 89
= 7 902
imp 1940 89
all 1941
imp 1942 89
imp 1943 1306
+ 902 1
= 1945 5
imp 1946 89
all 1947
imp 1948 89
+ 1179 112
= 1950 127
v n16
= 169 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 396
all 1957
all 1958
s 1076
* 1960 5
s 1961
= 239 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 127
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1959 1976
imp 1977 89
imp 1978 89
imp 372 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 1378
imp 1988 89
imp 1989 89
imp 1509 1990
imp 1991 89
imp 1992 89
imp 1951 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1949 2007
imp 2008 89
imp 1944 2009
imp 2010 89
imp 2011 89
imp 1939 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
= 240 59
imp 2018 89
imp 2017 2019
imp 2020 89
imp 2021 89
imp 1372 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
+ 1036 935
= 428 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 1926
+ 2031 1
= 2037 51
imp 2038 89
all 2039
imp 2040 89
imp 2041 191
imp 2042 89
imp 2036 2043
imp 2044 89
= 7 935
imp 2046 89
all 2047
imp 2048 89
imp 2049 1306
+ 935 1
= 2051 5
imp 2052 89
all 2053
imp 2054 89
+ 1084 112
= 2056 127
v n17
= 169 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 396
all 2063
all 2064
s 1038
* 2066 5
s 2067
= 239 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 372 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 1378
imp 2094 89
imp 2095 89
imp 1509 2096
imp 2097 89
imp 2098 89
imp 2057 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2055 2113
imp 2114 89
imp 2050 2115
imp 2116 89
imp 2117 89
imp 2045 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
= 457 59
imp 2124 89
imp 2123 2125
imp 2126 89
imp 2127 89
imp 1533 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
+ 458 1
= 2137 1224
imp 2138 89
all 2139
imp 2140 89
+ 1229 457
= 17 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 2149 89
imp 1221 2150
imp 2151 89
imp 2152 89
imp 372 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 127 601
imp 1733 2162
imp 2161 2163
imp 2136 2164
+ 1179 1036
= 428 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 2032
+ 2166 1
= 2172 51
imp 2173 89
all 2174
imp 2175 89
imp 2176 191
imp 2177 89
imp 2171 2178
imp 2179 89
= 7 1036
imp 2181 89
all 2182
imp 2183 89
imp 2184 1306
+ 1036 1
= 2186 5
imp 2187 89
all 2188
imp 2189 89
+ 1047 112
= 2191 127
v n18
= 169 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 396
all 2198
all 2199
s 1952
* 2201 5
s 2202
= 239 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 127
= 17 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 89
imp 2200 2217
imp 2218 89
imp 2219 89
imp 372 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 1378
imp 2229 89
imp 2230 89
imp 1509 2231
imp 2232 89
imp 2233 89
imp 2192 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2190 2248
imp 2249 89
imp 2185 2250
imp 2251 89
imp 2252 89
imp 2180 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 494 59
imp 2259 89
imp 2258 2260
imp 2261 89
imp 2262 89
imp 1832 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2017 2018
imp 1372 2272
imp 2271 2273
all 2274
+ 1084 1179
= 428 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 2167
+ 2276 1
= 2282 51
imp 2283 89
all 2284
imp 2285 89
imp 2286 191
imp 2287 89
imp 2281 2288
imp 2289 89
= 7 1179
imp 2291 89
all 2292
imp 2293 89
imp 2294 1306
+ 1179 1
= 2296 5
imp 2297 89
all 2298
imp 2299 89
+ 1076 112
= 2301 127
v n19
= 169 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 396
all 2308
all 2309
s 2058
* 2311 5
s 2312
= 239 2313
imp 2314 89
all 2315
imp 2316 89
* 1 2313
+ 2318 127
= 17 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
imp 2326 89
imp 2310 2327
imp 2328 89
imp 2329 89
imp 372 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 1378
imp 2339 89
imp 2340 89
imp 1509 2341
imp 2342 89
imp 2343 89
imp 2302 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2300 2358
imp 2359 89
imp 2295 2360
imp 2361 89
imp 2362 89
imp 2290 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 1735
imp 2369 89
imp 2370 89
imp 1112 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2123 1863
imp 1533 2380
imp 2379 2381
all 2382
all 2383
+ 1047 494
= 428 2385
imp 2386 89
all 2387
imp 2388 89
+ 1084 457
= 428 2390
imp 2389 2391
+ 2385 1
= 2393 51
imp 2394 89
all 2395
imp 2396 89
imp 2397 191
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 1728
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 1735
imp 2407 89
imp 2408 89
imp 1249 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
+ 1179 240
= 428 2418
imp 2419 89
all 2420
imp 2421 89
+ 1036 127
= 428 2423
imp 2422 2424
+ 2418 1
= 2426 51
imp 2427 89
all 2428
imp 2429 89
imp 2430 191
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 1857
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 1863
imp 1770 2440
imp 2417 2441
all 2442
all 2443
all 2444
hyp
spec 1870 240 2446
spec 2445 127 2447
spec 2384 112 2448
spec 2275 17 2449
spec 2165 1 2450
mp 2030 2451 2446
mp 1509 2452 2446
+ 51 5
= 2454 1451
imp 1775 2455
imp 1781 1306
imp 2457 89
imp 2456 2458
imp 2459 89
imp 800 191
= 1791 17
imp 2462 89
all 2463
imp 2464 89
= 1796 240
= 1046 1224
imp 2467 89
all 2468
imp 2469 89
+ 1229 240
= 17 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2470 2476
imp 2477 89
imp 2478 89
imp 1221 2479
imp 2480 89
imp 2481 89
imp 372 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 1832 1272
imp 2491 89
imp 2492 89
imp 2490 2493
imp 2494 89
imp 2495 89
imp 2466 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2465 2510
imp 2511 89
imp 2461 2512
imp 2513 89
imp 2514 89
imp 2460 2515
imp 2516 89
spec 1922 5 2446
mp 2460 2446 2446
mp 2514 2519 2446
intro 2520
mp 2517 2518 2521
intro 2522
mp 1924 2453 2523
intro 2524
intro 2525
intro 2526
intro 2527
gen 2528
gen 2529
gen 2530
gen 2531
gen 2532
gen 2533
intro 2534
= 112 69
= 127 657
= 240 1
* 127 112
= 64 2539
= 1 17
= 400 1189
imp 2542 89
all 2543
imp 2544 89
+ 1194 112
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 1186 2554
imp 2555 89
imp 2556 89
imp 372 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
= 17 1
imp 2565 2566
imp 1214 2567
= 400 1323
imp 2569 89
all 2570
imp 2571 89
+ 1328 112
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
imp 1320 2581
imp 2582 89
imp 2583 89
imp 372 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 104
imp 1533 2593
all 2594
spec 567 240 2446
spec 2595 5 2596
spec 2568 112 2597
mp 1249 2598 2446
mp 2161 2599 2446
refl 5
law 2601
subst 2541 5 112 2600 2602
* 127 1
= 2604 2539
= 1 5
= 112 0
imp 1671 2607
* 59 494
= 2609 17
imp 2610 89
imp 1146 2611
imp 2612 89
imp 2613 89
imp 1703 2614
imp 2615 89
imp 2616 89
imp 1509 2617
imp 2618 89
imp 2619 89
imp 1679 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 1677 2634
imp 2635 89
imp 2608 2636
imp 2637 89
imp 2638 89
imp 1667 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 1943 1472
imp 1987 1539
imp 2646 89
imp 2647 89
imp 1509 2648
imp 2649 89
imp 2650 89
imp 1951 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 1949 2665
imp 2666 89
imp 2645 2667
imp 2668 89
imp 2669 89
imp 1939 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2017 104
imp 2675 2676
imp 2049 1472
imp 2093 1539
imp 2679 89
imp 2680 89
imp 1509 2681
imp 2682 89
imp 2683 89
imp 2057 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2055 2698
imp 2699 89
imp 2678 2700
imp 2701 89
imp 2702 89
imp 2045 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2123 104
imp 2708 2709
all 2710
+ 1179 127
= 428 2712
imp 2713 89
all 2714
imp 2715 89
= 428 1678
imp 2716 2717
+ 2712 1
= 2719 51
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
imp 2724 89
imp 2718 2725
imp 2726 89
imp 2727 1564
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2727 1639
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 104
imp 2732 2738
all 2739
all 2740
spec 1649 457 2446
spec 2741 240 2742
spec 2711 1 2743
spec 2677 17 2744
mp 1733 2745 2446
mp 2644 2746 2446
refl 1
law 2748
subst 2606 1 17 2747 2749
refl 657
law 2751
subst 2605 17 1 2750 2752
subst 2540 112 5 2603 2753
subst 2538 59 657 2754 2446
intro 2755
mp 1734 2446 2446
intro 2757
intro 2758
mp 1736 2446 2759
intro 2760
dne 2761
mp 1734 2756 2762
intro 2763
mp 1733 2446 2446
intro 2765
intro 2766
mp 1736 2446 2767
intro 2768
dne 2769
mp 1733 2764 2770
intro 2771
mp 1737 2446 2446
intro 2773
intro 2774
mp 1739 2446 2775
intro 2776
dne 2777
mp 1737 2772 2778
intro 2779
mp 1249 2446 2446
intro 2781
intro 2782
mp 1739 2446 2783
intro 2784
dne 2785
mp 1249 2780 2786
intro 2787
mp 1740 2788 2446
mp 2537 2446 2789
intro 2790
gen 2791
mp 1742 2446 2792
intro 2793
dne 2794
mp 2536 2446 2795
intro 2796
gen 2797
mp 1745 2446 2798
intro 2799
dne 2800
intro 2801
intro 2802
intro 2803
gen 2804
gen 2805
gen 2806
gen 2807
gen 2808
mp 1871 2535 2809
intro 2810
imp 800 2607
imp 1832 2614
imp 2813 89
imp 2814 89
imp 2490 2815
imp 2816 89
imp 2817 89
imp 2466 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2465 2832
imp 2833 89
imp 2812 2834
imp 2835 89
= 112 1
imp 2514 2837
imp 2836 2838
= 400 457
imp 2840 89
all 2841
imp 2842 89
imp 2843 1306
= 1030 112
imp 2845 89
all 2846
imp 2847 89
= 1035 457
imp 1214 1897
imp 2850 89
imp 2851 89
imp 2849 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2848 2866
imp 2867 89
imp 2844 2868
imp 2869 89
imp 2843 191
imp 1112 1272
imp 2872 89
imp 2873 89
imp 1214 2874
imp 2875 89
imp 2876 89
imp 2849 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2848 2891
imp 2892 89
imp 2871 2893
imp 2894 89
imp 2895 104
imp 2870 2896
all 2897
spec 1432 1 2446
spec 1431 112 2899
spec 2898 17 2900
spec 2839 5 2901
mp 1563 2902 2446
imp 1789 1472
imp 1832 1539
imp 2905 89
imp 2906 89
imp 1509 2907
imp 2908 89
imp 2909 89
imp 1797 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 1795 2924
imp 2925 89
imp 2904 2926
imp 2927 89
imp 2928 89
imp 1785 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 1888 2607
imp 1112 2614
imp 2936 89
imp 2937 89
imp 1509 2938
imp 2939 89
imp 2940 89
imp 1894 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 1893 2955
imp 2956 89
imp 2935 2957
imp 2958 89
imp 2959 89
imp 1884 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 1785 2928
imp 2965 2966
imp 1671 1472
imp 1703 1539
imp 2969 89
imp 2970 89
imp 1509 2971
imp 2972 89
imp 2973 89
imp 1679 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1677 2988
imp 2989 89
imp 2968 2990
imp 2991 89
imp 2992 89
imp 1667 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 1884 1918
imp 2998 2999
all 3000
+ 935 127
= 428 3002
imp 3003 89
all 3004
imp 3005 89
= 428 1796
imp 3006 3007
+ 3002 1
= 3009 51
imp 3010 89
all 3011
imp 3012 89
imp 3013 191
imp 3014 89
imp 3008 3015
imp 3016 89
imp 3017 1564
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3007 89
all 3023
imp 3024 89
+ 494 17
= 428 3026
imp 3025 3027
+ 1796 1
= 3029 51
imp 3030 89
all 3031
imp 3032 89
imp 3033 191
imp 3034 89
imp 3028 3035
imp 3036 89
imp 3037 1607
imp 3022 3038
all 3039
all 3040
spec 1612 127 2446
spec 3041 112 3042
spec 3001 5 3043
spec 2967 1 3044
mp 2934 3045 2446
mp 1467 3046 2446
mp 1638 2903 3047
intro 3048
mp 1563 2446 2446
intro 3050
intro 3051
mp 1565 2446 3052
intro 3053
dne 3054
mp 1563 3049 3055
intro 3056
mp 1467 2446 2446
intro 3058
intro 3059
mp 1565 2446 3060
intro 3061
dne 3062
mp 1467 3057 3063
intro 3064
mp 1566 3065 2446
mp 37 2446 3066
intro 3067
gen 3068
mp 1568 2446 3069
intro 3070
dne 3071
intro 3072
intro 3073
gen 3074
gen 3075
gen 3076
gen 3077
mp 1650 2811 3078
intro 3079
= 169 127
imp 3081 89
all 3082
imp 3083 89
imp 3084 1472
= 128 17
imp 3086 89
all 3087
imp 3088 89
= 1474 240
imp 2490 1542
imp 3091 89
imp 3092 89
imp 3090 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3089 3107
imp 3108 89
imp 3085 3109
imp 3110 89
imp 1789 2607
imp 1509 2815
imp 3113 89
imp 3114 89
imp 1797 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 1795 3129
imp 3130 89
imp 3112 3131
imp 3132 89
= 2454 1456
imp 1455 3134
imp 1463 1306
imp 3136 89
imp 3135 3137
imp 3138 89
imp 1785 104
imp 2460 3140
= 2454 1771
imp 1874 3142
imp 1880 1306
imp 3144 89
imp 3143 3145
imp 3146 89
imp 1884 104
imp 3147 3148
all 3149
= 113 1651
imp 3151 89
all 3152
imp 3153 89
= 18 1656
imp 3154 3155
= 1659 112
imp 3157 89
all 3158
imp 3159 89
imp 3160 1306
imp 3161 89
imp 3156 3162
imp 3163 89
= 25 1656
imp 3154 3165
imp 3160 191
imp 3167 89
imp 3166 3168
imp 3169 89
imp 3170 104
imp 3164 3171
all 3172
all 3173
spec 1449 1456 2446
spec 3174 51 3175
spec 3150 1 3176
spec 3141 5 3177
mp 1467 3178 2446
mp 3139 3179 2446
subst 3133 1 5 3180 2446
intro 3181
mp 1563 3182 3055
intro 3183
mp 1467 3184 3063
intro 3185
mp 1566 3186 2446
mp 3111 2446 3187
intro 3188
gen 3189
mp 1568 2446 3190
intro 3191
dne 3192
intro 3193
intro 3194
gen 3195
gen 3196
gen 3197
gen 3198
mp 1613 3080 3199
intro 3200
imp 132 89
= 18 25
+ 1 112
= 3204 13
= 112 5
imp 3205 3206
all 3207
spec 46 5 2446
spec 3208 1 3209
spec 44 17 3210
= 1573 1
= 1 135
mp 1440 2446 2446
intro 3214
intro 3215
mp 1443 2446 3216
intro 3217
dne 3218
imp 1795 89
= 8 240
imp 3221 89
all 3222
imp 3223 89
imp 3220 3224
spec 206 112 2446
spec 3225 17 3226
mp 3202 3227 2446
mp 1311 3219 3228
refl 25
law 3230
subst 3213 25 112 3229 3231
mp 1435 2446 2446
intro 3233
intro 3234
mp 1438 2446 3235
intro 3236
dne 3237
mp 1311 3238 3228
subst 3212 112 25 3232 3239
mp 3203 3211 3240
mp 104 2446 3241
intro 3242
mp 1441 2446 2446
intro 3244
intro 3245
mp 1443 2446 3246
intro 3247
dne 3248
mp 132 3249 2446
subst 2606 1 0 3250 2749
mp 1436 2446 2446
intro 3252
intro 3253
mp 1438 2446 3254
intro 3255
dne 3256
mp 132 3257 2446
subst 2566 0 1 3251 3258
mp 104 2446 3259
intro 3260
mp 3202 3243 3261
intro 3262
dne 3263
intro 3264
intro 3265
gen 3266
gen 3267
gen 3268
gen 3269
mp 1450 3201 3270
intro 3271
imp 1305 89
= 1046 5
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3278 3224
spec 571 112 2446
spec 3279 17 3280
mp 3273 3281 2446
= 400 1224
imp 3283 89
all 3284
imp 3285 89
+ 1229 112
= 17 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3286 3292
imp 3293 89
imp 3294 89
imp 1221 3295
imp 3296 89
imp 3297 89
imp 372 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
spec 1017 127 2446
= 112 17
= 127 112
imp 1146 89
all 3312
spec 1017 17 2446
= 240 127
= 69 193
imp 3316 89
all 3317
= 59 0
imp 3319 89
spec 198 59 2446
= 0 59
= 0 1
imp 3323 89
imp 592 3324
spec 189 0 2446
spec 3325 59 3326
= 428 148
imp 3328 89
all 3329
imp 3330 89
imp 592 3331
imp 782 3332
spec 599 5 2446
spec 3333 1 3334
imp 2592 592
spec 1020 457 2446
spec 3336 5 3337
mp 1372 3338 2446
mp 588 3335 3339
= 400 1484
imp 3341 89
all 3342
imp 3343 89
+ 1489 112
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 1482 3353
imp 3354 89
imp 3355 89
imp 372 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 592
spec 1020 112 2446
spec 3365 1 3366
mp 1146 3367 2446
mp 592 3340 3368
mp 596 3327 3369
= 1 69
refl 59
law 3372
subst 3371 59 0 2446 3373
mp 3322 3370 3374
intro 3375
mp 3320 3321 3376
= 457 240
* 457 193
* 240 193
= 3379 3380
* 494 193
= 3382 3379
= 494 457
imp 3383 3384
* 902 193
= 3386 221
= 902 5
imp 3387 3388
all 3389
spec 229 457 2446
spec 3390 240 3391
spec 3385 1 3392
* 494 1
* 457 1
= 3394 3395
* 494 657
= 3397 1
* 69 457
* 240 69
* 657 494
= 3401 1
= 127 1
* 69 240
* 657 457
= 3405 1
* 17 240
* 5 3407
* 457 657
= 1 3409
= 3409 1
* 5 17
* 240 3412
* 17 112
* 457 3414
= 3415 1
* 240 17
* 5 3417
* 457 112
* 17 3419
= 3420 70
* 1 457
= 3395 3422
spec 66 240 2446
spec 3423 17 3424
refl 3418
law 3426
subst 3421 3417 3407 3425 3427
* 5 240
* 3429 17
* 17 457
* 3431 1
* 17 3395
= 3432 3433
* 148 1
* 112 59
= 3435 3436
all 3437
spec 86 5 2446
spec 3438 240 3439
spec 3434 17 3440
* 240 5
* 3442 17
* 457 17
* 3444 112
* 1 112
= 3445 3446
spec 3423 5 3424
refl 3443
law 3449
subst 3447 3442 3429 3448 3450
= 1 3445
* 3444 1
* 457 70
= 3453 3454
* 494 5
* 3456 1
* 494 59
= 3457 3458
all 3459
spec 86 240 2446
spec 3460 5 3461
spec 3455 17 3462
subst 3452 3443 3413 3463 3450
subst 3416 3443 3430 3451 3464
subst 3416 3430 3418 3441 3465
subst 3416 3418 3408 3428 3466
= 3409 3395
= 601 3446
spec 66 17 2446
spec 3469 5 3470
refl 3400
law 3472
subst 3468 69 3412 3471 3473
subst 3411 3413 3408 3467 3474
subst 3410 3400 3408 3475 3473
* 3412 240
* 3414 1
* 17 601
= 3478 3479
spec 3438 17 3439
spec 3480 240 3481
= 3405 3422
refl 3404
law 3484
subst 3483 69 3412 3471 3485
subst 3406 3477 3408 3482 3486
subst 3406 3408 3400 3476 3487
= 1 3405
= 239 1484
imp 3490 89
all 3491
imp 3492 89
+ 1489 127
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 1482 3502
imp 3503 89
imp 3504 89
imp 372 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
= 2137 1807
imp 3514 89
all 3515
imp 3516 89
+ 1812 457
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3525 89
imp 1804 3526
imp 3527 89
imp 3528 89
imp 372 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
+ 494 127
= 3538 902
+ 1187 1
= 3540 902
imp 3541 89
all 3542
imp 3543 89
= 240 0
imp 3544 3545
= 1945 935
imp 3547 89
all 3548
imp 3549 89
= 1950 1084
= 1046 2068
imp 3552 89
all 3553
imp 3554 89
+ 2073 240
= 17 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3555 3561
imp 3562 89
imp 3563 89
imp 2065 3564
imp 3565 89
imp 3566 89
imp 372 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 59 935
= 3576 17
imp 3577 89
imp 1146 3578
imp 3579 89
imp 3580 89
imp 1987 3581
imp 3582 89
imp 3583 89
imp 3575 3584
imp 3585 89
imp 3586 89
imp 3551 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3550 3601
imp 3602 89
imp 3546 3603
imp 3604 89
+ 1321 1
= 3606 935
imp 3607 89
all 3608
imp 3609 89
= 457 0
imp 3610 3611
= 2051 1036
imp 3613 89
all 3614
imp 3615 89
= 2056 1047
= 1046 2203
imp 3618 89
all 3619
imp 3620 89
+ 2208 240
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3629 89
imp 2200 3630
imp 3631 89
imp 3632 89
imp 372 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
* 59 1036
= 3642 17
imp 3643 89
imp 1146 3644
imp 3645 89
imp 3646 89
imp 2093 3647
imp 3648 89
imp 3649 89
imp 3641 3650
imp 3651 89
imp 3652 89
imp 3617 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3616 3667
imp 3668 89
imp 3612 3669
imp 3670 89
+ 902 240
= 3672 935
= 1023 1087
imp 3674 89
all 3675
imp 3676 89
+ 1092 494
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 3685 89
imp 1083 3686
imp 3687 89
imp 3688 89
imp 372 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
* 601 457
= 3698 127
imp 3306 3699
imp 3537 3700
imp 3697 3701
imp 3673 3702
imp 3671 3703
+ 1805 1
= 3705 1036
imp 3706 89
all 3707
imp 3708 89
= 494 0
imp 3709 3710
= 2186 1179
imp 3712 89
all 3713
imp 3714 89
= 2191 1076
= 1046 2313
imp 3717 89
all 3718
imp 3719 89
+ 2318 240
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 3728 89
imp 2310 3729
imp 3730 89
imp 3731 89
imp 372 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
* 59 1179
= 3741 17
imp 3742 89
imp 1146 3743
imp 3744 89
imp 3745 89
imp 2228 3746
imp 3747 89
imp 3748 89
imp 3740 3749
imp 3750 89
imp 3751 89
imp 3716 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3715 3766
imp 3767 89
imp 3711 3768
imp 3769 89
+ 935 457
= 3771 1036
+ 1222 1
= 3773 1050
imp 3774 89
all 3775
imp 3776 89
+ 1055 902
= 17 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 3785 89
imp 1045 3786
imp 3787 89
imp 3788 89
imp 372 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
= 2609 240
imp 2565 3798
imp 1112 3799
imp 3797 3800
imp 3772 3801
imp 3770 3802
all 3803
+ 1085 1
= 3805 1179
imp 3806 89
all 3807
imp 3808 89
= 902 0
imp 3809 3810
= 2296 1084
imp 3812 89
all 3813
imp 3814 89
= 2301 1038
v n20
= 169 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 396
all 3822
all 3823
s 2193
* 3825 5
s 3826
= 1046 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 240
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
imp 3840 89
imp 3824 3841
imp 3842 89
imp 3843 89
imp 372 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
* 59 1084
= 3853 17
imp 3854 89
imp 1146 3855
imp 3856 89
imp 3857 89
imp 2338 3858
imp 3859 89
imp 3860 89
imp 3852 3861
imp 3862 89
imp 3863 89
imp 3816 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3815 3878
imp 3879 89
imp 3811 3880
imp 3881 89
+ 1036 494
= 3883 1179
= 1046 1962
imp 3885 89
all 3886
imp 3887 89
+ 1967 240
= 17 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
imp 3896 89
imp 1959 3897
imp 3898 89
imp 3899 89
imp 372 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 2592 1148
imp 1703 3909
imp 3908 3910
imp 3884 3911
imp 3882 3912
all 3913
all 3914
+ 1048 1
= 3916 1084
imp 3917 89
all 3918
imp 3919 89
= 935 0
imp 3920 3921
+ 1084 1
= 3923 1047
imp 3924 89
all 3925
imp 3926 89
+ 1038 112
= 3928 1952
v n21
= 169 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 396
all 3935
all 3936
s 2303
* 3938 5
s 3939
= 1046 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 240
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3937 3954
imp 3955 89
imp 3956 89
imp 372 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
= 239 3827
imp 3966 89
all 3967
imp 3968 89
+ 3832 127
= 17 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
imp 3977 89
imp 3824 3978
imp 3979 89
imp 3980 89
imp 372 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
* 59 1047
= 3990 17
imp 3991 89
imp 1146 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 89
imp 3965 3998
imp 3999 89
imp 4000 89
imp 3929 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3927 4015
imp 4016 89
imp 3922 4017
imp 4018 89
imp 1146 3577
imp 1987 4020
imp 3575 4021
imp 3551 4022
imp 4019 4023
all 4024
all 4025
all 4026
+ 1960 1
= 4028 1047
imp 4029 89
all 4030
imp 4031 89
imp 4032 1028
+ 1047 1
= 4034 1076
imp 4035 89
all 4036
imp 4037 89
+ 1952 112
= 4039 2058
v n22
= 169 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 396
all 4046
all 4047
s 3817
* 4049 5
s 4050
= 1046 4051
imp 4052 89
all 4053
imp 4054 89
* 1 4051
+ 4056 240
= 17 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
imp 4064 89
imp 4048 4065
imp 4066 89
imp 4067 89
imp 372 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
= 239 3940
imp 4077 89
all 4078
imp 4079 89
+ 3945 127
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 3937 4089
imp 4090 89
imp 4091 89
imp 372 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 1152
imp 4101 89
imp 4102 89
imp 4076 4103
imp 4104 89
imp 4105 89
imp 4040 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4038 4120
imp 4121 89
imp 4033 4122
imp 4123 89
imp 2093 1252
imp 3641 4125
imp 3617 4126
imp 4124 4127
all 4128
all 4129
all 4130
all 4131
+ 2066 1
= 4133 457
imp 4134 89
all 4135
imp 4136 89
imp 4137 1028
= 1030 1038
imp 4139 89
all 4140
imp 4141 89
= 1035 2193
v n23
= 169 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 396
all 4149
all 4150
s 3930
* 4152 5
s 4153
= 1046 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 240
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
imp 4167 89
imp 4151 4168
imp 4169 89
imp 4170 89
imp 372 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 1155
imp 4180 89
imp 4181 89
imp 4143 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4142 4196
imp 4197 89
imp 4138 4198
imp 4199 89
= 1177 1076
imp 3740 1253
imp 4201 4202
imp 4200 4203
all 4204
all 4205
all 4206
all 4207
all 4208
spec 1262 902 2446
spec 4209 494 4210
spec 4132 240 4211
spec 4027 127 4212
spec 3915 112 4213
spec 3804 17 4214
spec 3704 5 4215
mp 3605 4216 2446
mp 3539 4217 2446
mp 3537 4218 2446
mp 1348 4219 2446
mp 3513 4220 2446
subst 3489 3404 112 4221 3485
subst 3403 3404 3400 3488 4222
imp 3544 3611
imp 1987 3647
imp 4225 89
imp 4226 89
imp 3575 4227
imp 4228 89
imp 4229 89
imp 3551 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 3550 4244
imp 4245 89
imp 4224 4246
imp 4247 89
imp 3610 3710
imp 2093 3746
imp 4250 89
imp 4251 89
imp 3641 4252
imp 4253 89
imp 4254 89
imp 3617 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 3616 4269
imp 4270 89
imp 4249 4271
imp 4272 89
* 601 494
= 4274 127
imp 3306 4275
imp 3537 4276
imp 3697 4277
imp 3673 4278
imp 4273 4279
imp 3709 3810
imp 2228 3858
imp 4282 89
imp 4283 89
imp 3740 4284
imp 4285 89
imp 4286 89
imp 3716 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 3715 4301
imp 4302 89
imp 4281 4303
imp 4304 89
= 1147 240
imp 2565 4306
imp 1112 4307
imp 3797 4308
imp 3772 4309
imp 4305 4310
all 4311
imp 3809 3921
imp 2338 3995
imp 4314 89
imp 4315 89
imp 3852 4316
imp 4317 89
imp 4318 89
imp 3816 4319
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
imp 3815 4333
imp 4334 89
imp 4313 4335
imp 4336 89
imp 2592 3577
imp 1703 4338
imp 3908 4339
imp 3884 4340
imp 4337 4341
all 4342
all 4343
= 1036 0
imp 3920 4345
* 59 1076
= 4347 17
imp 4348 89
imp 1146 4349
imp 4350 89
imp 4351 89
imp 3989 4352
imp 4353 89
imp 4354 89
imp 3965 4355
imp 4356 89
imp 4357 89
imp 3929 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 3927 4372
imp 4373 89
imp 4346 4374
imp 4375 89
imp 1146 3643
imp 1987 4377
imp 3575 4378
imp 3551 4379
imp 4376 4380
all 4381
all 4382
all 4383
spec 4132 457 4211
spec 4384 127 4385
spec 4344 112 4386
spec 4312 17 4387
spec 4280 5 4388
mp 4248 4389 2446
mp 3539 4390 2446
mp 3537 4391 2446
mp 1348 4392 2446
mp 3513 4393 2446
subst 3402 112 3400 4223 4394
* 5 3431
= 1 3401
* 3412 457
spec 3480 457 3481
* 1 494
= 3401 4400
refl 3399
law 4402
subst 4401 69 3412 3471 4403
subst 3402 4398 4396 4399 4404
subst 4397 3399 4396 4405 4403
* 457 3412
* 494 3414
= 4408 1
* 5 3444
* 494 112
* 17 4411
= 4412 70
= 3394 4400
spec 66 457 2446
spec 4414 17 4415
refl 4410
law 4417
subst 4413 3444 3431 4416 4418
* 5 457
* 4420 17
* 17 494
* 4422 1
* 17 3394
= 4423 4424
spec 3438 457 3439
spec 4425 17 4426
* 457 5
* 4428 17
* 494 17
* 4430 112
= 4431 3446
spec 4414 5 4415
refl 4429
law 4434
subst 4432 4428 4420 4433 4435
= 1 4431
* 4430 1
* 494 70
= 4438 4439
* 902 5
* 4441 1
* 902 59
= 4442 4443
all 4444
spec 86 457 2446
spec 4445 5 4446
spec 4440 17 4447
subst 4437 4429 4407 4448 4435
subst 4409 4429 4421 4436 4449
subst 4409 4421 4410 4427 4450
subst 4409 4410 4396 4419 4451
= 3397 3394
* 457 69
refl 4454
law 4455
subst 4453 69 3412 3471 4456
subst 3398 4407 4396 4452 4457
subst 3398 4396 3399 4406 4458
subst 3398 3399 3400 4395 4459
subst 3396 69 193 2446 4460
mp 3381 3393 4461
mp 3378 2446 4462
intro 4463
gen 4464
mp 3318 3377 4465
intro 4466
dne 4467
mp 3315 2446 4468
intro 4469
gen 4470
mp 3313 3314 4471
intro 4472
dne 4473
mp 3311 2446 4474
intro 4475
gen 4476
mp 3308 3309 4477
intro 4478
dne 4479
mp 3310 2446 4480
intro 4481
gen 4482
mp 3308 3309 4483
intro 4484
dne 4485
mp 37 2446 4486
intro 4487
gen 4488
mp 1310 3282 4489
intro 4490
dne 4491
mp 104 2446 4492
intro 4493
= 1046 127
imp 4495 89
all 4496
imp 4497 89
imp 4498 191
= 128 240
imp 4500 89
all 4501
imp 4502 89
= 1474 902
= 1046 1807
imp 4505 89
all 4506
imp 4507 89
+ 1812 240
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 4516 89
imp 1804 4517
imp 4518 89
imp 4519 89
imp 372 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 1533 1272
imp 4529 89
imp 4530 89
imp 4528 4531
imp 4532 89
imp 4533 89
imp 4504 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4503 4548
imp 4549 89
imp 4499 4550
imp 4551 89
imp 4552 191
imp 4498 4553
= 2137 17
imp 4555 89
all 4556
imp 4557 89
imp 4558 191
= 25 457
imp 4560 89
all 4561
imp 4562 89
= 1177 935
= 1046 1087
imp 4565 89
all 4566
imp 4567 89
+ 1092 240
= 17 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4568 4574
imp 4575 89
imp 4576 89
imp 1083 4577
imp 4578 89
imp 4579 89
imp 372 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 1275
imp 4589 89
imp 4590 89
imp 4564 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4563 4605
imp 4606 89
imp 4559 4607
imp 4608 89
imp 4609 191
imp 4558 4610
all 4611
spec 1300 112 2446
spec 4612 17 4613
spec 4554 1 4614
mp 1305 4615 2446
mp 1427 4616 2446
subst 2606 1 0 4617 2749
spec 4554 5 4614
mp 1305 4619 2446
mp 1402 4620 2446
subst 2566 0 1 4618 4621
mp 104 2446 4622
intro 4623
mp 3273 4494 4624
intro 4625
dne 4626
intro 4627
intro 4628
gen 4629
gen 4630
gen 4631
gen 4632
mp 1433 3272 4633
intro 4634
mp 1268 2446 2446
intro 4636
intro 4637
mp 1295 2446 4638
intro 4639
dne 4640
mp 1267 4641 2446
intro 4642
intro 4643
gen 4644
gen 4645
gen 4646
mp 1301 4635 4647
intro 4648
mp 1173 2446 2446
intro 4650
intro 4651
mp 1175 2446 4652
intro 4653
dne 4654
spec 1032 112 2446
mp 1178 4656 2446
intro 4657
mp 1034 4655 4658
= 3404 112
= 3405 127
* 2539 494
= 4662 240
* 240 127
* 4664 902
= 4665 457
* 457 240
* 4667 935
= 4668 1
= 1 494
= 3540 1050
imp 4671 89
all 4672
imp 4673 89
+ 1055 935
= 17 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 4682 89
imp 1045 4683
imp 4684 89
imp 4685 89
imp 372 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
= 3606 1962
imp 4695 89
all 4696
imp 4697 89
+ 1967 1036
= 17 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
imp 4706 89
imp 1959 4707
imp 4708 89
imp 4709 89
imp 372 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
= 400 1962
imp 4719 89
all 4720
imp 4721 89
+ 1967 112
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
imp 4730 89
imp 1959 4731
imp 4732 89
imp 4733 89
imp 372 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
= 494 1
imp 4742 4743
imp 4718 4744
= 400 2068
imp 4746 89
all 4747
imp 4748 89
+ 2073 112
= 17 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 89
imp 2065 4758
imp 4759 89
imp 4760 89
imp 372 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 104
imp 2093 4770
all 4771
spec 567 1036 2446
spec 4772 457 4773
spec 4745 17 4774
mp 4694 4775 2446
mp 1075 4776 2446
refl 457
law 4778
subst 4670 457 17 4777 4779
* 1 240
* 4781 935
= 4782 112
= 1 457
= 3773 1087
imp 4785 89
all 4786
imp 4787 89
+ 1092 902
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 4796 89
imp 1083 4797
imp 4798 89
imp 4799 89
imp 372 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
= 400 1050
imp 4809 89
all 4810
imp 4811 89
+ 1055 112
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 4820 89
imp 1045 4821
imp 4822 89
imp 4823 89
imp 372 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
= 457 1
imp 4832 4833
imp 4694 4834
imp 4742 104
imp 1987 4836
all 4837
spec 567 935 2446
spec 4838 240 4839
spec 4835 5 4840
mp 4808 4841 2446
mp 1112 4842 2446
refl 240
law 4844
subst 4784 240 5 4843 4845
* 70 935
= 4847 112
= 1 240
= 1023 1323
imp 4850 89
all 4851
imp 4852 89
+ 1328 494
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 4861 89
imp 1320 4862
imp 4863 89
imp 4864 89
imp 372 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
= 3773 1807
imp 4874 89
all 4875
imp 4876 89
+ 1812 902
= 17 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
imp 4885 89
imp 1804 4886
imp 4887 89
imp 4888 89
imp 372 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
= 400 1807
imp 4898 89
all 4899
imp 4900 89
+ 1812 112
= 17 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4901 4907
imp 4908 89
imp 4909 89
imp 1804 4910
imp 4911 89
imp 4912 89
imp 372 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 2538
imp 4897 4922
= 400 1087
imp 4924 89
all 4925
imp 4926 89
+ 1092 112
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4927 4933
imp 4934 89
imp 4935 89
imp 1083 4936
imp 4937 89
imp 4938 89
imp 372 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 104
imp 1112 4948
all 4949
spec 567 494 2446
spec 4950 127 4951
spec 4923 1 4952
mp 4873 4953 2446
imp 800 396
all 4955
all 4956
* 261 5
s 4958
= 239 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 127
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 89
imp 4957 4973
imp 4974 89
imp 4975 89
imp 372 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
+ 935 494
= 1035 4985
+ 1 127
+ 1 902
= 4987 4988
= 127 902
imp 4989 4990
+ 1 240
= 4992 13
= 240 5
imp 4993 4994
all 4995
spec 46 112 2446
spec 4996 494 4997
spec 4991 935 4998
= 2423 1
+ 1036 902
= 1 5001
refl 4985
law 5003
subst 5002 4985 1036 2446 5004
subst 5000 1036 4985 5005 2446
mp 4986 4999 5006
subst 4984 112 494 5007 2446
mp 2592 4954 5008
refl 127
law 5010
subst 4849 127 1 5009 5011
subst 4848 1 127 5012 2446
subst 4783 5 240 4846 5013
subst 4669 17 457 4780 5014
intro 5015
mp 1148 2446 2446
intro 5017
intro 5018
mp 1150 2446 5019
intro 5020
dne 5021
mp 1148 5016 5022
intro 5023
mp 1146 2446 2446
intro 5025
intro 5026
mp 1150 2446 5027
intro 5028
dne 5029
mp 1146 5024 5030
intro 5031
mp 1151 2446 2446
intro 5033
intro 5034
mp 1153 2446 5035
intro 5036
dne 5037
mp 1151 5032 5038
intro 5039
mp 1112 2446 2446
intro 5041
intro 5042
mp 1153 2446 5043
intro 5044
dne 5045
mp 1112 5040 5046
intro 5047
mp 1154 2446 2446
intro 5049
intro 5050
mp 1156 2446 5051
intro 5052
dne 5053
mp 1154 5048 5054
intro 5055
mp 1075 2446 2446
intro 5057
intro 5058
mp 1156 2446 5059
intro 5060
dne 5061
mp 1075 5056 5062
intro 5063
mp 1157 2446 2446
intro 5065
intro 5066
mp 1159 2446 5067
intro 5068
dne 5069
mp 1157 5064 5070
intro 5071
mp 1037 2446 2446
intro 5073
intro 5074
mp 1159 2446 5075
intro 5076
dne 5077
mp 1037 5072 5078
intro 5079
mp 1160 5080 2446
mp 4666 2446 5081
intro 5082
gen 5083
mp 1162 2446 5084
intro 5085
dne 5086
mp 4663 2446 5087
intro 5088
gen 5089
mp 1165 2446 5090
intro 5091
dne 5092
mp 4661 2446 5093
intro 5094
gen 5095
mp 1168 2446 5096
intro 5097
dne 5098
mp 4660 2446 5099
intro 5100
gen 5101
mp 1171 4659 5102
intro 5103
dne 5104
intro 5105
intro 5106
intro 5107
intro 5108
intro 5109
gen 5110
gen 5111
gen 5112
gen 5113
gen 5114
gen 5115
gen 5116
mp 1263 4649 5117
intro 5118
imp 493 592
all 5120
imp 1020 5121
all 5122
imp 424 592
all 5124
ind 1020
spec 426 1 2446
mp 424 5127 2446
subst 2606 1 51 5128 2749
spec 432 0 2446
subst 592 51 1 5129 5130
intro 5131
gen 5132
mp 5125 5126 5133
= 169 1022
imp 5135 89
all 5136
imp 5137 89
imp 5138 396
all 5139
all 5140
s 241
* 5142 5
s 5143
= 400 5144
imp 5145 89
all 5146
imp 5147 89
* 1 5144
+ 5149 112
= 17 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5148 5155
imp 5156 89
imp 5157 89
imp 5141 5158
imp 5159 89
imp 5160 89
imp 372 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 5 266
imp 5170 89
imp 1146 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5169 5176
spec 538 5 2446
spec 5177 1 5178
mp 493 5179 2446
subst 2541 5 529 2446 2602
= 428 261
imp 5182 89
all 5183
imp 5184 89
= 428 238
imp 5186 89
all 5187
imp 5188 89
= 428 246
imp 5190 89
all 5191
imp 5192 89
imp 592 5193
imp 5189 5194
spec 599 168 2446
spec 5195 1 5196
spec 432 17 2446
mp 5185 5197 5198
imp 1146 592
spec 5200 1 2446
mp 528 5201 2446
mp 592 5199 5202
subst 592 529 5 5181 5203
intro 5204
mp 530 2446 2446
intro 5206
intro 5207
mp 532 2446 5208
intro 5209
dne 5210
mp 530 5205 5211
intro 5212
mp 528 2446 2446
intro 5214
intro 5215
mp 532 2446 5216
intro 5217
dne 5218
mp 528 5213 5219
intro 5220
mp 533 5221 2446
mp 588 2446 5222
intro 5223
gen 5224
mp 535 5180 5225
intro 5226
dne 5227
intro 5228
gen 5229
intro 5230
gen 5231
mp 5123 5134 5232
mp 1021 5119 5233
intro 5234
imp 493 89
all 5236
imp 5237 89
imp 1017 5238
all 5239
imp 424 89
all 5241
imp 5242 89
ind 1017
spec 5241 51 2446
mp 584 5245 2446
intro 5246
mp 5243 5244 5247
imp 5169 89
all 5249
imp 5250 89
spec 5249 58 2446
* 241 112
s 5253
+ 5254 1
= 5255 5144
imp 5256 89
all 5257
imp 5258 89
+ 5149 5253
= 17 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
imp 5267 89
imp 5141 5268
imp 5269 89
imp 5270 89
imp 372 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 528 5279
spec 1013 5 2446
spec 5280 1 5281
mp 984 5282 2446
mp 1011 5252 5283
intro 5284
mp 5251 2446 5285
intro 5286
gen 5287
mp 1016 2446 5288
intro 5289
dne 5290
intro 5291
gen 5292
mp 5240 5248 5293
mp 1018 5235 5294
intro 5295
* 241 127
s 5297
+ 5298 1
= 5299 5144
imp 5300 89
all 5301
imp 5302 89
+ 5149 5297
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 5141 5312
imp 5313 89
imp 5314 89
imp 372 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
= 169 1222
imp 5324 89
all 5325
imp 5326 89
imp 5327 396
all 5328
all 5329
* 458 240
s 5331
+ 5332 1
s 458
* 5334 5
s 5335
= 5333 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 5331
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 89
imp 5330 5350
imp 5351 89
imp 5352 89
imp 372 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
= 7 685
imp 5362 89
all 5363
imp 5364 89
* 1 685
+ 5366 5
= 457 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
imp 5374 307
imp 5327 5375
all 5376
all 5377
imp 5378 89
imp 5349 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
s 1022
* 5387 5
s 5388
= 400 5389
imp 5390 89
all 5391
imp 5392 89
* 1 5389
+ 5394 112
= 17 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
= 169 1187
imp 5403 89
all 5404
imp 5405 89
imp 815 307
imp 5406 5407
all 5408
all 5409
imp 5410 89
imp 5402 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
* 261 17
= 935 904
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 901 5425
imp 5426 89
imp 5427 307
imp 895 5428
all 5429
all 5430
imp 5431 89
imp 891 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
all 5440
all 5441
spec 927 5 2446
spec 5442 1 5443
spec 925 261 5444
spec 5419 5420 5445
imp 5406 396
all 5447
all 5448
* 1022 457
s 5450
+ 5451 1
= 5452 5389
imp 5453 89
all 5454
imp 5455 89
+ 5394 5450
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 89
imp 5449 5465
imp 5466 89
imp 5467 89
imp 372 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
= 169 1321
imp 5477 89
all 5478
imp 5479 89
imp 5480 396
all 5481
all 5482
* 1222 494
s 5484
+ 5485 1
s 1222
* 5487 5
s 5488
= 5486 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 5484
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
imp 5502 89
imp 5483 5503
imp 5504 89
imp 5505 89
imp 372 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
= 112 365
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 363 5519
imp 5520 89
= 240 300
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 298 5526
imp 5527 89
= 240 388
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 386 5533
imp 5534 89
imp 5528 5535
imp 5406 5536
all 5537
all 5538
= 112 5457
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5456 5544
imp 5545 89
imp 5546 89
imp 5539 5547
imp 5548 89
imp 5549 89
imp 5521 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
spec 5512 5 2446
spec 5553 1 2446
* 51 112
s 5558
= 357 5559
imp 5560 89
all 5561
imp 5562 89
* 1 5559
+ 5564 51
= 127 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5563 5570
imp 5571 89
= 428 458
imp 5573 89
all 5574
imp 5575 89
= 428 1022
imp 5577 89
all 5578
imp 5579 89
* 51 127
s 5581
= 7 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 5
= 240 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
* 51 17
s 5596
= 7 5597
imp 5598 89
all 5599
imp 5600 89
* 1 5597
+ 5602 5
= 112 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5601 5608
imp 5609 89
imp 5595 5610
imp 5580 5611
spec 5377 0 2446
spec 5612 51 5613
spec 432 240 2446
mp 5576 5614 5615
mp 5572 5616 2446
mp 372 2446 5617
= 5 494
imp 5619 89
* 380 240
s 5621
= 379 5622
imp 5623 89
all 5624
imp 5625 89
* 1 5622
+ 5627 377
= 457 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
+ 380 1
= 5636 1222
imp 5637 89
all 5638
imp 5639 89
s 261
+ 5641 1
= 5642 1187
imp 5643 89
all 5644
imp 5645 89
* 5641 457
s 5647
= 7 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 5
= 494 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
* 5641 127
s 5662
= 7 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 5
= 240 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
imp 5661 5676
imp 5646 5677
imp 911 5374
imp 5480 5679
all 5680
spec 5681 6 2446
spec 5678 58 5682
= 400 5
imp 5684 89
all 5685
imp 5686 89
= 5642 6
imp 5688 89
all 5689
imp 5690 89
imp 5687 5691
spec 175 6 2446
spec 5692 494 5693
mp 1116 5694 2446
mp 5640 5683 5695
= 400 935
imp 5697 89
all 5698
imp 5699 89
* 261 457
s 5701
= 7 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 5
= 494 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
+ 4959 1
= 5716 5648
imp 5717 89
all 5718
imp 5719 89
+ 5653 4958
= 494 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5720 5726
imp 5727 89
imp 5715 5728
imp 5700 5729
* 380 494
s 5731
= 379 5732
imp 5733 89
all 5734
imp 5735 89
* 1 5732
+ 5737 377
= 902 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5736 5743
imp 5744 89
imp 911 5745
imp 1218 5746
all 5747
spec 5748 5 2446
spec 5730 1 5749
mp 1116 5750 2446
all 5681
= 169 1805
imp 5753 89
all 5754
imp 5755 89
imp 5756 945
all 5757
all 5758
= 400 1187
imp 5760 89
all 5761
imp 5762 89
imp 348 5715
imp 5763 5764
imp 5759 5765
= 169 1085
imp 5767 89
all 5768
imp 5769 89
* 168 935
s 5771
= 7 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 5
= 1036 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
imp 5785 911
imp 5770 5786
all 5787
all 5788
imp 5374 911
imp 5480 5790
imp 5789 5791
all 5792
* 168 1036
s 5794
= 7 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 5
= 1179 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
imp 5808 944
imp 800 5809
all 5810
all 5811
imp 815 944
imp 952 5813
imp 5812 5814
all 5815
all 5816
* 168 1179
s 5818
= 7 5819
imp 5820 89
all 5821
imp 5822 89
* 1 5819
+ 5824 5
= 1084 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
= 1036 808
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 806 5837
imp 5838 89
imp 5832 5839
imp 800 5840
all 5841
all 5842
= 902 856
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 854 5848
imp 5849 89
imp 5850 5785
imp 952 5851
imp 5843 5852
all 5853
all 5854
all 5855
* 168 1084
s 5857
= 7 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 5
= 1047 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 815
imp 800 5872
all 5873
all 5874
imp 959 5808
imp 952 5876
imp 5875 5877
all 5878
all 5879
all 5880
all 5881
= 1076 937
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 934 5887
imp 5888 89
imp 5889 815
imp 800 5890
all 5891
all 5892
= 1084 808
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 806 5898
imp 5899 89
imp 959 5900
imp 952 5901
imp 5893 5902
all 5903
all 5904
all 5905
all 5906
all 5907
spec 968 240 2446
spec 5908 127 5909
spec 5882 112 5910
spec 5856 17 5911
spec 5817 1022 5912
spec 5793 5 5913
spec 5766 1 5914
mp 5752 5915 2446
mp 5327 5916 2446
mp 307 5917 2446
mp 5374 5751 5918
mp 5635 5696 5919
intro 5920
= 25 902
imp 5922 89
all 5923
imp 5924 89
imp 2566 89
imp 5926 5687
imp 121 5927
spec 210 5 2446
spec 5928 494 5929
= 400 6
imp 5931 89
all 5932
imp 5933 89
imp 5934 121
spec 615 5 2446
spec 5935 494 5936
mp 5327 5937 2446
mp 5925 5930 5938
mp 5620 5939 2446
mp 1116 5921 5940
mp 395 2446 5941
intro 5942
* 6 17
s 5944
+ 5945 1
s 6
* 5947 127
s 5948
= 5946 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 5944
= 240 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
subst 2541 5 494 2446 2602
+ 1189 1
s 1187
* 5965 127
s 5966
= 5964 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 1188
= 240 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
* 1222 112
s 5981
= 7 5982
imp 5983 89
all 5984
imp 5985 89
* 1 5982
+ 5987 5
= 127 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5986 5993
imp 5994 89
= 1023 5982
imp 5996 89
all 5997
imp 5998 89
+ 5987 494
= 127 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
* 1187 127
s 6008
= 3773 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 902
= 240 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
= 7 6009
imp 6023 89
all 6024
imp 6025 89
+ 6014 5
= 240 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 6026 6032
imp 6033 89
imp 6034 4743
imp 6022 6035
* 1321 240
s 6037
= 169 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 17
= 457 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
= 7 6038
imp 6052 89
all 6053
imp 6054 89
+ 6043 5
= 457 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6055 6061
imp 6062 89
imp 6063 104
imp 6051 6064
all 6065
= 169 5702
imp 6067 89
all 6068
imp 6069 89
+ 5707 17
= 494 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
imp 5715 104
imp 6078 6079
all 6080
all 6081
= 902 329
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 327 6087
imp 6088 89
= 902 341
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 340 6094
imp 6095 89
imp 6096 104
imp 6089 6097
all 6098
all 6099
all 6100
spec 354 112 2446
spec 6101 17 6102
spec 6082 494 6103
spec 6066 457 6104
spec 6036 1 6105
* 1222 240
s 6107
= 1023 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 494
= 457 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
= 3773 1222
imp 6122 89
all 6123
imp 6124 89
= 3540 1187
imp 6126 89
all 6127
imp 6128 89
* 1187 457
s 6130
= 7 6131
imp 6132 89
all 6133
imp 6134 89
* 1 6131
+ 6136 5
= 494 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6135 6142
imp 6143 89
imp 6144 6034
imp 6129 6145
spec 5681 494 2446
spec 6146 457 6147
spec 92 1022 2446
mp 6125 6148 6149
mp 6121 6150 2446
mp 6007 6106 6151
= 169 729
imp 6153 89
all 6154
imp 6155 89
* 1 729
+ 6157 17
= 240 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
subst 6165 5 494 2446 2446
mp 5995 6152 6166
subst 5980 457 1 6167 2446
subst 5962 494 5 5963 6168
mp 395 2446 6169
intro 6170
mp 5620 5943 6171
intro 6172
dne 6173
intro 6174
intro 6175
gen 6176
gen 6177
mp 5330 2446 6178
mp 5349 6179 2446
intro 6180
mp 5352 5618 6181
intro 6182
mp 5355 5557 6183
intro 6184
mp 5555 5556 6185
intro 6186
intro 6187
mp 5378 2446 2446
intro 6189
intro 6190
mp 5380 2446 6191
intro 6192
dne 6193
mp 5378 6188 6194
intro 6195
mp 5349 2446 2446
intro 6197
intro 6198
mp 5380 2446 6199
intro 6200
dne 6201
mp 5349 6196 6202
intro 6203
mp 5381 6204 2446
mp 5514 2446 6205
intro 6206
gen 6207
mp 5383 2446 6208
intro 6209
dne 6210
mp 5476 2446 6211
intro 6212
gen 6213
mp 5386 5446 6214
intro 6215
dne 6216
intro 6217
mp 891 2446 2446
intro 6219
intro 6220
mp 974 2446 6221
intro 6222
dne 6223
mp 891 6218 6224
intro 6225
mp 972 2446 2446
intro 6227
intro 6228
mp 974 2446 6229
intro 6230
dne 6231
mp 972 6226 6232
intro 6233
mp 975 2446 2446
intro 6235
intro 6236
mp 977 2446 6237
intro 6238
dne 6239
mp 975 6234 6240
intro 6241
mp 372 2446 2446
intro 6243
intro 6244
mp 977 2446 6245
intro 6246
dne 6247
mp 372 6242 6248
intro 6249
mp 978 6250 2446
mp 5361 2446 6251
intro 6252
gen 6253
mp 980 2446 6254
intro 6255
dne 6256
mp 5323 2446 6257
intro 6258
gen 6259
mp 983 2446 6260
intro 6261
dne 6262
intro 6263
gen 6264
gen 6265
mp 1014 5296 6266
intro 6267
* 261 494
s 6269
= 7 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 5
= 902 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
imp 6283 89
all 6284
imp 944 89
all 6286
imp 6287 89
= 1036 300
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 298 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
all 6298
spec 455 457 2446
spec 6299 240 6300
spec 6288 5 6301
= 169 6270
imp 6303 89
all 6304
imp 6305 89
+ 6275 17
= 902 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
* 238 902
s 6315
= 7 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 5
= 935 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
= 169 688
imp 6330 89
all 6331
imp 6332 89
* 1 688
+ 6334 17
= 457 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
= 7 688
imp 6343 89
all 6344
imp 6345 89
+ 6334 5
= 457 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6346 6352
imp 6353 89
* 238 457
s 6355
= 169 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 17
= 494 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
= 7 6356
imp 6370 89
all 6371
imp 6372 89
+ 6361 5
= 494 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6373 6379
imp 6380 89
imp 6381 104
imp 6369 6382
* 241 494
s 6384
= 169 6385
imp 6386 89
all 6387
imp 6388 89
* 1 6385
+ 6390 17
= 902 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
= 7 6385
imp 6399 89
all 6400
imp 6401 89
+ 6390 5
= 902 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6402 6408
imp 6409 89
imp 6410 104
imp 6398 6411
all 6412
* 261 902
s 6414
= 169 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 17
= 935 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
= 7 6415
imp 6429 89
all 6430
imp 6431 89
+ 6420 5
= 935 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 104
imp 6428 6441
all 6442
all 6443
= 1036 329
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 327 6449
imp 6450 89
= 1036 341
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 340 6456
imp 6457 89
imp 6458 104
imp 6451 6459
all 6460
all 6461
all 6462
spec 354 240 2446
spec 6463 127 6464
spec 6444 17 6465
spec 6413 1 6466
spec 6383 5 6467
= 400 127
imp 6469 89
all 6470
imp 6471 89
= 239 240
imp 6473 89
all 6474
imp 6475 89
imp 6329 6381
imp 6476 6477
imp 895 5786
all 6479
spec 6480 17 2446
spec 6478 1 6481
mp 6472 6482 2446
mp 6283 6483 2446
mp 6354 6468 6484
mp 6342 6485 2446
subst 6329 1 5 6486 2446
mp 6314 2446 6487
intro 6488
gen 6489
mp 6285 6302 6490
intro 6491
dne 6492
intro 6493
intro 6494
intro 6495
gen 6496
gen 6497
gen 6498
gen 6499
gen 6500
gen 6501
gen 6502
mp 969 6268 6503
intro 6504
imp 672 631
imp 592 6506
all 6507
+ 240 17
+ 6509 1
= 6510 5
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6508 6515
imp 6516 89
imp 6517 89
imp 592 6518
imp 6519 89
imp 6520 89
all 6521
+ 1312 1
= 6523 5
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 634 6528
imp 6529 89
imp 6530 89
imp 592 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
spec 644 113 2446
spec 6536 5 6537
imp 944 307
imp 498 6539
all 6540
all 6541
imp 6542 89
imp 551 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 911 863
imp 895 6552
all 6553
all 6554
imp 6555 89
all 6556
imp 3224 631
imp 592 6558
all 6559
imp 944 863
imp 498 6561
all 6562
all 6563
imp 6564 89
all 6565
imp 6566 89
imp 1893 6567
imp 6560 6568
imp 592 6569
imp 5785 863
imp 800 6571
all 6572
all 6573
imp 6574 89
all 6575
imp 6576 89
imp 1677 6577
imp 634 6578
imp 592 6579
all 6580
= 1179 808
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 806 6586
imp 6587 89
imp 6588 863
imp 800 6589
all 6590
all 6591
imp 6592 89
all 6593
imp 6594 89
imp 1949 6595
imp 634 6596
imp 592 6597
all 6598
all 6599
spec 876 127 2446
spec 6600 112 6601
spec 6581 17 6602
spec 6570 1 6603
mp 592 6604 2446
mp 6508 6605 2446
= 1791 6509
imp 6607 89
all 6608
imp 6609 89
= 1030 1312
imp 6611 89
all 6612
imp 6613 89
imp 6527 1893
imp 6614 6615
= 1673 17
imp 6617 89
all 6618
imp 6619 89
imp 108 1677
imp 6620 6621
all 6622
+ 127 5
spec 125 127 2446
spec 6623 6624 6625
spec 6616 1 6626
= 6624 6624
spec 6608 5 2446
refl 6624
law 6630
mp 6628 6629 6631
intro 6632
mp 6610 6627 6633
mp 6514 6634 2446
mp 1795 6606 6635
= 1046 1121
imp 6637 89
all 6638
imp 6639 89
+ 1126 240
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 5785 307
imp 1116 6649
all 6650
all 6651
imp 6652 89
imp 6648 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
= 239 5254
imp 6662 89
all 6663
imp 6664 89
* 1 5254
+ 6666 127
= 5 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
= 127 5367
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 5365 6679
imp 6680 89
= 112 5367
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 5365 6686
imp 6687 89
imp 6681 6688
imp 498 6689
all 6690
all 6691
imp 6692 89
imp 6674 6693
imp 6694 89
imp 6695 89
all 6696
imp 3224 720
imp 592 6698
all 6699
= 8 457
imp 6701 89
all 6702
imp 6703 89
imp 6704 786
imp 592 6705
all 6706
* 458 127
s 6708
= 169 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 17
= 5 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
= 240 808
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 806 6727
imp 6728 89
imp 6729 822
imp 1116 6730
all 6731
all 6732
imp 6733 89
imp 6722 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 627 6739
imp 6707 6740
imp 782 6741
imp 627 676
imp 592 6743
all 6744
= 5 6335
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6333 6750
imp 6751 89
= 457 904
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 901 6757
imp 6758 89
= 112 904
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 901 6764
imp 6765 89
imp 6759 6766
imp 800 6767
all 6768
all 6769
imp 6770 89
imp 6752 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 672 6776
imp 6745 6777
imp 668 6778
all 6779
spec 838 1 2446
spec 837 5 6781
spec 6780 112 6782
spec 6742 17 6783
mp 588 6784 2446
mp 6700 6785 2446
= 6523 17
imp 6787 89
all 6788
imp 6789 89
= 113 1312
imp 6791 89
all 6792
imp 6793 89
= 128 3538
imp 6795 89
all 6796
imp 6797 89
+ 3538 1
= 6799 5
imp 6800 89
all 6801
imp 6802 89
imp 6803 848
imp 6798 6804
imp 108 1795
imp 2465 6806
all 6807
spec 125 17 2446
spec 6808 6509 6809
spec 6805 5 6810
+ 17 240
= 6812 6509
spec 6792 240 2446
= 113 3204
spec 15 17 2446
spec 6815 240 6816
mp 6813 6814 6817
intro 6818
mp 6794 6811 6819
mp 6790 6820 2446
mp 117 6786 6821
= 2137 1484
imp 6823 89
all 6824
imp 6825 89
+ 1489 457
= 17 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
imp 5808 307
imp 1479 6835
all 6836
all 6837
imp 6838 89
imp 6834 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
spec 6845 1 2446
imp 944 6688
imp 498 6849
all 6850
all 6851
imp 6852 89
imp 6674 6853
imp 6854 89
spec 6656 17 2446
mp 6674 2446 2446
= 400 902
imp 6858 89
all 6859
imp 6860 89
= 240 5708
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 5706 6866
imp 6867 89
= 127 5708
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 5706 6873
imp 6874 89
imp 6868 6875
imp 6861 6876
= 240 904
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 901 6882
imp 6883 89
imp 6759 6884
imp 1479 6885
all 6886
spec 6887 5 2446
spec 6877 1 6888
mp 498 6889 2446
* 261 935
s 6891
= 7 6892
imp 6893 89
all 6894
imp 6895 89
* 1 6892
+ 6897 5
= 1036 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6896 6903
imp 6904 89
imp 6905 6868
imp 6861 6906
imp 5808 6759
imp 1479 6908
all 6909
spec 6910 5 2446
spec 6907 1 6911
mp 498 6912 2446
mp 944 6913 2446
mp 6681 6890 6914
intro 6915
intro 6916
gen 6917
gen 6918
mp 6852 6857 6919
intro 6920
mp 6855 6856 6921
intro 6922
mp 6658 6848 6923
intro 6924
intro 6925
mp 6692 2446 2446
intro 6927
intro 6928
mp 6694 2446 6929
intro 6930
dne 6931
mp 6692 6926 6932
intro 6933
intro 6857
intro 6935
mp 6694 2446 6936
intro 6937
dne 6938
mp 6674 6934 6939
intro 6940
mp 6695 6941 2446
mp 6847 2446 6942
intro 6943
gen 6944
mp 6697 6822 6945
intro 6946
dne 6947
mp 6661 2446 6948
intro 6949
gen 6950
mp 6557 6636 6951
intro 6952
dne 6953
intro 6954
mp 6514 2446 2446
intro 6956
intro 6957
mp 6516 2446 6958
intro 6959
dne 6960
mp 6514 6955 6961
intro 6962
mp 6508 2446 2446
intro 6964
intro 6965
mp 6516 2446 6966
intro 6967
dne 6968
mp 6508 6963 6969
intro 6970
mp 6517 2446 2446
intro 6972
intro 6973
mp 6519 2446 6974
intro 6975
dne 6976
mp 6517 6971 6977
intro 6978
mp 592 2446 2446
intro 6980
intro 6981
mp 6519 2446 6982
intro 6983
dne 6984
mp 592 6979 6985
intro 6986
mp 6520 6987 2446
mp 6551 2446 6988
intro 6989
gen 6990
mp 6522 6538 6991
intro 6992
dne 6993
gen 6994
gen 6995
gen 6996
gen 6997
mp 928 6505 6998
intro 6999
imp 911 6688
imp 3084 7001
all 7002
all 7003
imp 7004 89
all 7005
imp 7006 89
imp 627 7007
all 7008
= 25 17
imp 7010 89
all 7011
imp 7012 89
spec 7008 5 2446
spec 92 5 2446
mp 7013 7014 7015
intro 7016
= 169 238
imp 7018 89
all 7019
imp 7020 89
imp 7021 7001
all 7022
all 7023
imp 7024 89
all 7025
imp 7026 89
imp 727 7027
imp 7008 7028
all 7029
= 2 17
imp 7031 89
all 7032
imp 7033 89
imp 376 864
all 7035
all 7036
imp 7037 89
all 7038
imp 7039 89
imp 7034 7040
ind 7008
= 0 300
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 298 7047
imp 7048 89
imp 5374 7049
imp 376 7050
all 7051
all 7052
spec 7038 0 2446
= 169 17
imp 7055 89
all 7056
imp 7057 89
spec 181 5 2446
= 400 0
imp 7060 89
all 7061
imp 7062 89
imp 97 5687
imp 7063 7064
= 239 17
imp 7066 89
all 7067
imp 7068 89
= 239 5
imp 7070 89
all 7071
imp 7072 89
imp 108 7073
imp 7069 7074
all 7075
spec 125 6 2446
spec 7076 0 7077
spec 7065 5 7078
mp 376 7079 2446
spec 97 5 2446
mp 7034 7080 7081
mp 7058 7059 7082
intro 7083
dne 7084
intro 7085
intro 7086
gen 7087
gen 7088
mp 7053 7054 7089
intro 7090
intro 7091
mp 7041 7042 7092
mp 627 2446 2446
= 169 241
imp 7095 89
all 7096
imp 7097 89
imp 944 822
imp 7098 7099
all 7100
all 7101
imp 7102 89
all 7103
imp 7104 89
imp 5715 89
all 7106
imp 911 89
all 7108
imp 7109 89
= 935 300
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 298 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
all 7120
spec 455 240 2446
spec 7121 127 7122
spec 7110 5 7123
imp 5785 6766
imp 462 7125
all 7126
all 7127
imp 7128 89
all 7129
imp 7130 89
* 238 240
s 7132
= 169 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 17
= 5 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 6884 6766
imp 895 7147
all 7148
all 7149
imp 7150 89
imp 7146 7151
imp 7152 89
imp 7153 89
all 7154
= 428 240
imp 7156 89
all 7157
imp 7158 89
= 59 457
imp 7160 89
all 7161
imp 7162 89
imp 3224 7163
imp 592 7164
all 7165
* 241 457
s 7167
= 169 7168
imp 7169 89
all 7170
imp 7171 89
* 1 7168
+ 7173 17
= 5 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7172 7179
imp 7180 89
= 457 937
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 934 7186
imp 7187 89
= 112 937
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 934 7193
imp 7194 89
imp 7188 7195
imp 498 7196
all 7197
all 7198
imp 7199 89
imp 7181 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 3224 7205
imp 7166 7206
imp 7159 7207
= 428 457
imp 7209 89
all 7210
imp 7211 89
= 59 494
imp 7213 89
all 7214
imp 7215 89
imp 627 7216
imp 592 7217
all 7218
= 5 6307
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 6306 7224
imp 7225 89
= 494 5778
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 5776 7231
imp 7232 89
= 112 5778
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 5776 7238
imp 7239 89
imp 7233 7240
imp 800 7241
all 7242
all 7243
imp 7244 89
imp 7226 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 6704 7250
imp 7219 7251
imp 7212 7252
all 7253
= 902 808
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 806 7259
imp 7260 89
imp 7261 822
imp 800 7262
all 7263
all 7264
imp 7265 89
imp 796 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 627 7271
imp 789 7272
imp 782 7273
all 7274
all 7275
spec 838 5 2446
spec 7276 112 7277
spec 7254 17 7278
spec 7208 1 7279
mp 668 7280 2446
= 8 494
imp 7282 89
all 7283
imp 7284 89
imp 7285 7163
imp 592 7286
spec 7287 1 2446
mp 592 7288 2446
= 128 457
imp 7290 89
all 7291
imp 7292 89
= 25 240
imp 7294 89
all 7295
imp 7296 89
imp 1795 108
imp 7297 7298
spec 125 1 2446
spec 124 112 7300
spec 7299 240 7301
mp 672 7302 2446
mp 7293 7303 2446
mp 6704 7289 7304
intro 7305
intro 7306
gen 7307
mp 679 7281 7308
= 1673 127
imp 7310 89
all 7311
imp 7312 89
imp 1949 108
imp 5925 7314
spec 124 457 7300
spec 7315 112 7316
* 238 494
s 7318
= 7 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 5
= 902 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
= 8 902
imp 7333 89
all 7334
imp 7335 89
imp 7332 7336
= 8 935
imp 7338 89
all 7339
imp 7340 89
imp 944 7341
all 7342
= 8 1036
imp 7344 89
all 7345
imp 7346 89
imp 6295 7347
all 7348
all 7349
spec 843 457 2446
spec 7350 240 7351
spec 7343 17 7352
spec 7337 1 7353
mp 5715 7354 2446
mp 7285 7317 7355
mp 7313 7356 2446
mp 672 7309 7357
imp 5808 7195
imp 5138 7359
all 7360
all 7361
imp 7362 89
all 7363
imp 7364 89
spec 7363 1 2446
= 5 240
imp 7367 89
= 400 494
imp 7369 89
all 7370
imp 7371 89
= 457 6433
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 6432 7377
imp 7378 89
= 127 6433
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 6432 7384
imp 7385 89
imp 7379 7386
imp 7372 7387
= 240 5778
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 5776 7393
imp 7394 89
imp 7233 7395
imp 1116 7396
all 7397
spec 7398 5 2446
spec 7388 1 7399
mp 895 7400 2446
* 261 1036
s 7402
= 7 7403
imp 7404 89
all 7405
imp 7406 89
* 1 7403
+ 7408 5
= 1179 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7407 7414
imp 7415 89
imp 7416 7379
imp 7372 7417
imp 5832 7233
imp 1116 7419
all 7420
spec 7421 5 2446
spec 7418 1 7422
mp 895 7423 2446
mp 5785 7424 2446
mp 6884 7401 7425
intro 7426
spec 5928 240 5929
spec 5935 240 5936
mp 462 7429 2446
mp 4563 7428 7430
mp 7368 7431 2446
mp 895 7427 7432
mp 6766 2446 7433
intro 7434
* 6 902
s 7436
= 169 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 17
= 127 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
subst 2541 5 240 2446 2602
* 458 935
s 7452
= 7 7453
imp 7454 89
all 7455
imp 7456 89
* 1 7453
+ 7458 5
= 1036 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7457 7464
imp 7465 89
* 1022 902
s 7467
= 7 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 5
= 127 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
= 239 7453
imp 7482 89
all 7483
imp 7484 89
+ 7458 127
= 1036 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7485 7491
imp 7492 89
* 1022 1036
s 7494
= 1046 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 240
= 1179 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
= 7 7495
imp 7509 89
all 7510
imp 7511 89
+ 7500 5
= 1179 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 7520 3403
imp 7508 7521
* 1222 1179
s 7523
= 169 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 17
= 1084 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 7 7524
imp 7538 89
all 7539
imp 7540 89
+ 7529 5
= 1084 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 104
imp 7537 7550
all 7551
* 261 1084
s 7553
= 169 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 17
= 1047 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
= 7 7554
imp 7568 89
all 7569
imp 7570 89
+ 7559 5
= 1047 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 104
imp 7567 7580
all 7581
all 7582
= 1076 329
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 327 7588
imp 7589 89
= 1076 341
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 340 7595
imp 7596 89
imp 7597 104
imp 7590 7598
all 7599
all 7600
all 7601
spec 354 935 2446
spec 7602 902 7603
spec 7583 240 7604
spec 7552 112 7605
spec 7522 1 7606
mp 7493 7607 2446
mp 7466 7608 2446
subst 7481 112 1 7609 2446
intro 7610
* 6 1036
s 7612
= 169 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 17
= 1179 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
subst 4784 240 5 7451 4845
subst 7626 5 240 7627 2446
mp 7466 7611 7628
subst 7450 240 5 7451 7629
mp 6766 2446 7630
intro 7631
mp 7368 7435 7632
intro 7633
dne 7634
intro 7635
intro 7636
gen 7637
gen 7638
mp 7128 7366 7639
intro 7640
intro 7641
mp 7150 2446 2446
intro 7643
intro 7644
mp 7152 2446 7645
intro 7646
dne 7647
mp 7150 7642 7648
intro 7649
mp 7146 2446 2446
intro 7651
intro 7652
mp 7152 2446 7653
intro 7654
dne 7655
mp 7146 7650 7656
intro 7657
mp 7153 7658 2446
mp 7365 2446 7659
intro 7660
gen 7661
mp 7155 7358 7662
intro 7663
dne 7664
mp 7131 2446 7665
intro 7666
gen 7667
mp 7107 7124 7668
intro 7669
dne 7670
mp 7105 2446 7671
intro 7672
gen 7673
mp 7006 7094 7674
intro 7675
dne 7676
intro 7677
= 25 168
imp 7679 89
all 7680
imp 7681 89
imp 186 108
imp 7682 7683
spec 124 193 7300
spec 7684 17 7685
spec 102 1 2446
mp 102 7686 7687
mp 727 7688 2446
mp 627 7678 7689
intro 7690
intro 7691
gen 7692
mp 7030 7093 7693
mp 7009 7017 7694
intro 7695
intro 7696
intro 7697
gen 7698
gen 7699
gen 7700
gen 7701
mp 877 7000 7702
intro 7703
mp 304 2446 2446
intro 7705
intro 7706
mp 306 2446 7707
intro 7708
dne 7709
+ 5 299
= 7711 127
spec 7295 299 2446
* 5 323
+ 17 7714
= 7715 1
subst 4849 127 300 2446 5011
= 25 42
spec 15 5 2446
spec 7718 299 7719
subst 7716 300 127 7717 7720
mp 7712 7713 7721
intro 7722
mp 7297 2446 7723
intro 7724
gen 7725
mp 303 7710 7726
intro 7727
dne 7728
intro 7729
gen 7730
gen 7731
gen 7732
gen 7733
mp 844 7704 7734
intro 7735
* 6 240
s 7737
* 7738 1
* 7133 17
s 7740
= 7739 7741
imp 7742 89
all 7743
imp 7744 89
imp 1471 7745
all 7746
imp 7747 89
all 7748
imp 204 676
imp 592 7750
all 7751
* 6 457
s 7753
* 7754 1
* 5702 17
s 7756
= 7755 7757
imp 7758 89
all 7759
imp 7760 89
imp 727 7761
all 7762
imp 7763 89
all 7764
imp 7765 89
imp 7752 7766
imp 668 7767
spec 744 17 2446
spec 7768 5 7769
mp 782 7770 2446
mp 789 7771 2446
= 400 7133
imp 7773 89
all 7774
imp 7775 89
+ 7138 112
= 5 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7776 7782
imp 7783 89
imp 911 6766
imp 895 7785
all 7786
all 7787
imp 7788 89
imp 7784 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
* 323 5
s 7795
* 322 240
+ 7797 17
* 7796 7798
+ 240 7799
= 7800 329
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 327 7805
imp 7806 89
* 7168 112
s 7808
* 7167 494
+ 7810 127
* 7809 7811
+ 494 7812
= 7813 808
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 806 7818
imp 7819 89
imp 815 7820
imp 800 7821
all 7822
all 7823
imp 7824 89
imp 7807 7825
imp 7826 89
s 308
* 293 127
+ 7829 5
* 7828 7830
+ 127 7831
spec 7792 7832 2446
= 25 322
imp 7834 89
all 7835
imp 7836 89
imp 121 5934
spec 175 5 2446
spec 7838 293 7839
= 128 322
imp 7841 89
all 7842
imp 7843 89
= 25 127
imp 7845 89
all 7846
imp 7847 89
= 113 240
imp 7849 89
all 7850
imp 7851 89
imp 1795 121
imp 7852 7853
imp 108 848
imp 3089 7855
all 7856
spec 125 5 2446
spec 7857 112 7858
spec 7854 293 7859
mp 7848 7860 2446
+ 5581 1
= 7862 322
imp 7863 89
all 7864
imp 7865 89
= 128 5581
imp 7867 89
all 7868
imp 7869 89
* 51 240
= 1791 7871
imp 7872 89
all 7873
imp 7874 89
+ 7871 1
= 7876 5
imp 7877 89
all 7878
imp 7879 89
imp 7880 1795
imp 7875 7881
= 1030 17
imp 7883 89
all 7884
imp 7885 89
imp 108 1893
imp 7886 7887
all 7888
spec 125 112 2446
spec 7889 5558 7890
spec 7882 293 7891
= 112 5558
imp 3403 1795
spec 110 112 2446
spec 7894 5558 7895
= 1 5581
spec 56 112 2446
refl 5558
law 7899
subst 7897 5558 112 7898 7900
mp 7893 7896 7901
mp 7870 7892 7902
= 128 127
imp 7904 89
all 7905
imp 7906 89
= 7876 246
imp 7908 89
all 7909
imp 7910 89
imp 1795 7911
imp 5189 7912
= 428 241
imp 7914 89
all 7915
imp 7916 89
+ 5596 1
= 7918 502
imp 7919 89
all 7920
imp 7921 89
imp 108 7922
imp 7917 7923
all 7924
= 7918 148
imp 7926 89
all 7927
imp 7928 89
imp 108 7929
imp 782 7930
all 7931
all 7932
spec 157 51 2446
spec 7933 168 7934
spec 7925 112 7935
spec 7913 112 7936
mp 5185 7937 5198
spec 92 112 2446
mp 7907 7938 7939
mp 7866 7903 7940
mp 7844 7861 7941
mp 7837 7840 7942
mp 327 2446 7943
* 1 7830
+ 7945 127
* 7946 294
+ 7947 5
= 7832 7948
spec 7802 7946 2446
s 759
* 7951 7798
+ 240 7952
* 1 7798
+ 7954 240
* 7955 323
+ 7956 17
= 7953 7957
* 7133 1
s 7959
* 7132 457
+ 7961 5
* 7960 7962
+ 457 7963
* 1 7962
+ 7965 457
* 7966 7133
+ 7967 5
= 7964 7968
all 7969
* 7168 1
s 7971
* 7167 17
+ 7973 5
* 7972 7974
+ 17 7975
* 1 7974
+ 7977 17
* 7978 7168
+ 7979 5
= 7976 7980
all 7981
all 7982
spec 757 293 2446
spec 7983 127 7984
spec 7970 5 7985
spec 7958 1 7986
mp 7949 7950 7987
intro 7988
mp 7804 7944 7989
intro 7990
mp 7807 2446 7991
* 802 1
= 7993 7812
imp 7994 89
all 7995
imp 7996 89
* 6270 1
= 7998 5
imp 7999 89
all 8000
imp 8001 89
+ 902 5
= 8003 6307
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 6306 8008
imp 8009 89
imp 8002 8010
imp 6314 8011
+ 7961 112
* 7741 8013
= 169 6316
imp 8015 89
all 8016
imp 8017 89
+ 6321 17
= 935 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8018 8024
imp 8025 89
* 6316 1
= 8027 5
imp 8028 89
all 8029
imp 8030 89
+ 935 5
= 8032 8019
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8018 8037
imp 8038 89
imp 8031 8039
imp 8026 8040
all 8041
= 169 6892
imp 8043 89
all 8044
imp 8045 89
+ 6897 17
= 1036 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8046 8052
imp 8053 89
* 6892 1
= 8055 5
imp 8056 89
all 8057
imp 8058 89
+ 1036 5
= 8060 8047
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8046 8065
imp 8066 89
imp 8059 8067
imp 8054 8068
all 8069
all 8070
= 1179 329
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 327 8076
imp 8077 89
+ 1179 5
= 8079 329
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 327 8084
imp 8085 89
imp 763 8086
imp 8078 8087
all 8088
all 8089
all 8090
spec 777 457 2446
spec 8091 240 8092
spec 8071 5 8093
spec 8042 1 8094
spec 8012 8014 8095
mp 815 8096 2446
= 7993 7809
imp 8098 89
all 8099
imp 8100 89
* 458 494
s 8102
* 8103 127
s 8104
= 7998 8105
imp 8106 89
all 8107
imp 8108 89
* 8105 5
= 7998 8110
imp 8111 89
all 8112
imp 8113 89
imp 8109 8114
= 8027 17
imp 8116 89
all 8117
imp 8118 89
= 8027 69
imp 8120 89
all 8121
imp 8122 89
imp 8119 8123
all 8124
spec 612 7738 2446
spec 8125 7741 8126
spec 8115 8013 8127
* 6 494
s 8129
* 8130 1
= 8131 8105
imp 8132 89
all 8133
imp 8134 89
imp 1888 8135
spec 8136 5 2446
mp 800 8137 2446
mp 8101 8128 8138
mp 7997 8097 8139
intro 8140
intro 8141
gen 8142
gen 8143
mp 7824 7992 8144
intro 8145
mp 7827 7833 8146
intro 8147
mp 7794 2446 8148
intro 8149
gen 8150
mp 7749 7772 8151
intro 8152
dne 8153
intro 8154
intro 8155
intro 8156
gen 8157
gen 8158
gen 8159
gen 8160
mp 839 7736 8161
intro 8162
mp 327 2446 2446
intro 8164
intro 8165
mp 335 2446 8166
intro 8167
dne 8168
mp 327 2446 8169
mp 333 2446 2446
intro 8171
intro 8172
mp 335 2446 8173
intro 8174
dne 8175
+ 457 17
= 8177 7777
imp 8178 89
all 8179
imp 8180 89
= 7959 17
imp 8182 89
all 8183
+ 7173 127
= 1474 8185
imp 8186 89
all 8187
imp 8188 89
* 8 7133
+ 8190 112
= 8177 8191
spec 8187 8 2446
* 18 7168
+ 8194 127
= 3204 8195
* 5 7133
+ 8197 112
subst 4670 457 8198 2446 4779
* 17 7168
+ 8200 127
+ 8201 1
= 8202 8195
= 1 112
* 7168 5
= 1 8205
refl 7959
law 8207
subst 8206 7959 17 2446 8208
refl 17
law 8210
subst 8204 17 7959 8209 8211
+ 8201 8205
= 8213 1
* 127 240
* 1 8215
* 5 8215
+ 3429 112
+ 8217 8218
+ 5 8219
+ 4781 8220
+ 8216 8221
+ 1 8222
= 1 8195
= 8195 1
+ 8217 3429
+ 5 8226
+ 4781 8227
+ 8216 8228
+ 1 8229
+ 8230 112
* 240 457
* 5 8232
* 17 8232
+ 8234 3431
+ 17 8235
+ 4420 8236
+ 8233 8237
+ 5 8238
+ 8239 127
= 8240 1
+ 8229 112
+ 1 8242
+ 8238 127
+ 5 8244
= 8245 8
= 8244 1
+ 8228 112
+ 8216 8248
+ 8237 127
+ 8233 8250
+ 8233 1
= 8251 8252
= 8250 1
+ 8227 112
+ 4781 8255
+ 8236 127
+ 4420 8257
+ 4420 1
= 8258 8259
= 8257 1
+ 8226 112
+ 5 8262
+ 8235 127
+ 17 8264
= 8265 25
+ 8235 1
+ 3431 1
+ 8234 8268
= 8267 8269
* 457 494
* 112 8271
+ 8272 5
+ 8273 1
+ 8272 8
= 8274 8275
all 8276
spec 23 8217 2446
spec 8277 3429 8278
spec 8270 112 8279
refl 8263
law 8281
subst 8266 8262 8219 8280 8282
+ 8236 1
+ 17 8267
= 8284 8285
+ 112 8
= 159 8287
all 8288
spec 23 5 2446
spec 8289 8226 8290
spec 8286 112 8291
subst 8261 8263 8220 8283 8292
refl 8256
law 8294
subst 8260 8255 8220 8293 8295
+ 8237 1
+ 4420 8284
= 8297 8298
+ 4422 5
+ 8300 1
+ 4422 8
= 8301 8302
all 8303
spec 23 4781 2446
spec 8304 8227 8305
spec 8299 112 8306
subst 8254 8256 8221 8296 8307
refl 8249
law 8309
subst 8253 8248 8221 8308 8310
+ 8238 1
+ 8233 8297
= 8312 8313
* 17 8271
+ 8315 5
+ 8316 1
+ 8315 8
= 8317 8318
all 8319
spec 23 8216 2446
spec 8320 8228 8321
spec 8314 112 8322
subst 8247 8249 8222 8311 8323
refl 8243
law 8325
subst 8246 8242 8222 8324 8326
+ 8239 1
+ 5 8312
= 8328 8329
spec 23 1 2446
spec 22 8229 8331
spec 8330 112 8332
subst 8241 8243 8223 8327 8333
= 8195 4987
= 8194 1
+ 8215 240
+ 51 8337
* 13 8338
+ 5 17
+ 8232 457
+ 51 8341
* 8340 8342
= 8343 1
+ 8216 4781
+ 1 8345
+ 8346 8227
+ 8233 4420
+ 5 8348
+ 8349 8236
= 8350 1
+ 8345 8227
+ 1 8352
+ 8348 8236
+ 5 8354
= 8355 8
+ 8348 1
+ 8233 8259
= 8357 8358
spec 8320 4781 8321
spec 8359 8227 8360
refl 8353
law 8362
subst 8356 8352 8229 8361 8363
+ 8349 1
+ 5 8357
= 8365 8366
spec 22 8345 8331
spec 8367 8227 8368
subst 8351 8353 8230 8364 8369
* 1 8338
* 5 8338
+ 8371 8372
* 5 8342
* 17 8342
+ 8374 8375
= 8376 1
+ 8346 8372
+ 8349 8375
= 8379 8365
= 8375 1
* 5 51
* 5 8337
+ 8382 8383
* 17 51
* 17 8341
+ 8385 8386
= 8387 1
+ 5 8383
+ 17 8386
= 8390 25
+ 8232 1
* 17 8392
+ 8234 70
= 8393 8394
* 112 8
+ 148 601
= 8396 8397
all 8398
spec 74 5 2446
spec 8399 8215 8400
spec 8395 240 8401
refl 8389
law 8403
subst 8391 8383 8226 8402 8404
+ 1 8386
= 8387 8406
spec 53 5 2446
refl 8384
law 8409
subst 8407 8382 5 8408 8410
subst 8388 8389 8227 8405 8411
* 17 428
+ 8385 70
= 8413 8414
spec 8399 51 8400
spec 8415 8337 8416
subst 8381 8384 8227 8412 8417
refl 8378
law 8419
subst 8380 8372 8227 8418 8420
+ 1 8375
= 8376 8422
= 8374 1
* 1 8337
+ 52 8425
* 5 8341
+ 8382 8427
= 8428 1
+ 1 8425
+ 5 8427
= 8431 8
* 5 8392
+ 8233 59
= 8433 8434
spec 74 1 2446
spec 73 8215 8436
spec 8435 240 8437
refl 8430
law 8439
subst 8432 8425 8345 8438 8440
+ 1 8427
= 8428 8442
spec 53 1 2446
refl 8426
law 8445
subst 8443 52 1 8444 8446
subst 8429 8430 8346 8441 8447
* 5 428
+ 8382 59
= 8449 8450
spec 73 51 8436
spec 8451 8337 8452
subst 8424 8426 8346 8448 8453
refl 8373
law 8455
subst 8423 8371 8346 8454 8456
subst 8377 8378 8347 8421 8457
* 8340 1
+ 59 70
= 8459 8460
spec 80 1 2446
spec 79 5 8462
spec 8461 8338 8463
subst 8344 8373 8347 8458 8464
subst 8344 8347 8230 8370 8465
* 13 7133
* 8340 7168
= 8468 8459
= 7168 1
+ 8337 51
+ 8341 51
= 8472 1
+ 51 240
+ 8215 8474
+ 8232 428
+ 51 8392
= 8476 8477
+ 8271 8
+ 8271 1
+ 5 8480
= 8479 8481
all 8482
spec 34 8215 2446
spec 8483 51 8484
spec 8478 240 8485
+ 240 51
+ 8215 8487
+ 457 51
+ 8232 8489
= 8490 8392
+ 1 457
= 1030 8492
spec 15 240 2446
spec 8493 51 8494
refl 8488
law 8496
subst 8491 8487 8474 8495 8497
+ 8341 1
+ 8232 1030
= 8499 8500
+ 8271 5
+ 8502 1
= 8503 8479
all 8504
spec 23 8215 2446
spec 8505 240 8506
spec 8501 51 8507
subst 8473 8488 8475 8498 8508
subst 8473 8475 8338 8486 8509
s 8337
= 1 8472
+ 8337 0
s 8513
+ 8341 0
s 8515
= 8516 193
add0 8337
law 8518
refl 8514
law 8520
subst 8517 8513 8337 8519 8521
addS 8337 0
law 8523
subst 8473 8514 8511 8522 8524
refl 8471
law 8526
subst 8512 8471 8511 8525 8527
= 7168 193
= 7167 1
+ 51 127
* 8531 240
* 8474 457
= 8533 1
+ 240 8215
spec 8493 8215 8494
+ 7871 8215
* 51 457
+ 8538 8232
+ 1 8232
= 8539 8540
spec 56 240 2446
refl 8537
law 8543
subst 8541 7871 240 8542 8544
* 8474 1
* 240 1
+ 55 8547
= 8546 8548
* 2454 1
+ 55 59
= 8550 8551
all 8552
spec 80 51 2446
spec 8553 127 8554
spec 8549 240 8555
subst 8534 8537 8535 8545 8556
subst 8534 8535 8337 8536 8557
= 7167 3422
= 241 1
+ 127 51
= 1791 4992
spec 15 127 2446
spec 8562 51 8563
= 1 8487
= 8487 1
+ 127 0
s 8567
+ 240 0
s 8569
= 8570 193
add0 127
law 8572
refl 8568
law 8574
subst 8571 8567 127 8573 8575
addS 127 0
law 8577
subst 8566 8568 238 8576 8578
refl 8561
law 8580
subst 8565 8561 238 8579 8581
subst 8560 8561 8531 8564 8582
refl 7132
law 8584
subst 8559 238 8531 8583 8585
subst 8530 8532 8337 8558 8586
refl 7133
law 8588
subst 8529 7132 8337 8587 8589
subst 8470 8511 8471 8528 8590
subst 8470 8471 8338 8510 8591
refl 8467
law 8593
subst 8469 7133 8338 8592 8594
= 8194 7173
spec 7718 1 7719
refl 8190
law 8598
subst 8596 8 13 8597 8599
subst 8336 8467 8339 8595 8600
subst 8336 8339 8230 8466 8601
refl 8191
law 8603
subst 8335 8190 8230 8602 8604
subst 8225 8231 8223 8334 8605
subst 8224 8191 8223 8606 8604
+ 8220 8346
+ 3431 127
+ 8234 8609
+ 17 8610
+ 8611 8349
= 8612 1
+ 4781 8219
+ 8216 8614
+ 1 8615
+ 5 8616
+ 4420 8610
+ 8233 8618
+ 5 8619
+ 17 8620
= 8621 1
+ 5 8615
+ 1 8623
+ 17 8619
+ 5 8625
= 8626 8
= 8625 1
+ 5 8614
+ 8216 8629
+ 17 8618
+ 8233 8631
= 8632 8252
+ 17 8259
+ 4420 25
= 8634 8635
+ 5 113
= 8287 8637
all 8638
spec 34 5 2446
spec 8639 4781 8640
spec 8636 8219 8641
refl 8630
law 8643
subst 8633 8629 8221 8642 8644
+ 17 8252
+ 8233 25
= 8646 8647
spec 8639 8216 8640
spec 8648 8614 8649
subst 8628 8630 8222 8645 8650
refl 8624
law 8652
subst 8627 8623 8222 8651 8653
spec 8639 1 8640
spec 32 8615 8655
subst 8622 8624 8223 8654 8656
+ 8219 8346
+ 5 8658
+ 8610 8349
+ 17 8660
= 8661 25
= 8660 1
+ 4781 8218
+ 8216 8664
+ 1 8665
+ 8217 8666
+ 4420 8609
+ 8233 8668
+ 5 8669
+ 8234 8670
= 8671 1
+ 8217 8665
+ 1 8673
+ 8234 8669
+ 5 8675
= 8676 8
= 8675 1
+ 8217 8664
+ 8216 8679
+ 8234 8668
+ 8233 8681
= 8682 8252
+ 8234 8259
+ 8234 1
+ 4420 8685
= 8684 8686
+ 8272 1
+ 5 8688
= 8275 8689
all 8690
spec 34 8217 2446
spec 8691 4781 8692
spec 8687 8218 8693
refl 8680
law 8695
subst 8683 8679 8614 8694 8696
+ 8234 8252
+ 8233 8685
= 8698 8699
spec 8691 8216 8692
spec 8700 8664 8701
subst 8678 8680 8615 8697 8702
refl 8674
law 8704
subst 8677 8673 8615 8703 8705
+ 8234 8
+ 5 8685
= 8707 8708
spec 8691 1 8692
spec 8709 8665 8710
subst 8672 8674 8616 8706 8711
+ 8218 8346
+ 8217 8713
+ 8609 8349
+ 8234 8715
= 8716 8685
= 8715 1
+ 4781 112
+ 8216 8719
+ 1 8720
+ 3429 8721
+ 4420 127
+ 8233 8723
+ 5 8724
+ 3431 8725
= 8726 1
+ 3429 8720
+ 1 8728
+ 3431 8724
+ 5 8730
= 8731 8
= 8730 1
+ 3429 8719
+ 8216 8734
+ 3431 8723
+ 8233 8736
= 8737 8252
+ 3431 8259
+ 4420 8268
= 8739 8740
* 112 494
+ 8742 8
+ 8742 1
+ 5 8744
= 8743 8745
all 8746
spec 34 3429 2446
spec 8747 4781 8748
spec 8741 112 8749
refl 8735
law 8751
subst 8738 8734 8664 8750 8752
+ 3431 8252
+ 8233 8268
= 8754 8755
spec 8747 8216 8748
spec 8756 8719 8757
subst 8733 8735 8665 8753 8758
refl 8729
law 8760
subst 8732 8728 8665 8759 8761
+ 3431 8
+ 5 8268
= 8763 8764
spec 8747 1 8748
spec 8765 8720 8766
subst 8727 8729 8666 8762 8767
+ 112 8346
+ 3429 8769
+ 127 8349
+ 3431 8771
= 8772 8268
= 8771 1
+ 112 8345
+ 1 8775
+ 127 8348
+ 5 8777
= 8778 8
= 8777 1
+ 112 4781
+ 8216 8781
+ 127 4420
+ 8233 8783
= 8784 8252
= 128 4987
spec 15 112 2446
spec 8786 4781 8787
refl 8782
law 8789
subst 8785 8781 8719 8788 8790
+ 127 8252
+ 8233 128
= 8792 8793
+ 240 8
+ 5 1791
= 8795 8796
all 8797
spec 34 112 2446
spec 8798 8216 8799
spec 8794 4781 8800
subst 8780 8782 8720 8791 8801
refl 8776
law 8803
subst 8779 8775 8720 8802 8804
+ 127 8
+ 5 128
= 8806 8807
spec 8798 1 8799
spec 8808 8345 8809
subst 8774 8776 8721 8805 8810
refl 8770
law 8812
subst 8773 8769 8721 8811 8813
+ 8609 1
+ 3431 128
= 8815 8816
+ 8742 5
+ 8818 1
= 8819 8743
all 8820
spec 23 3429 2446
spec 8821 112 8822
spec 8817 8346 8823
subst 8718 8770 8722 8814 8824
subst 8718 8722 8666 8768 8825
refl 8714
law 8827
subst 8717 8713 8666 8826 8828
+ 8610 1
+ 8234 8815
= 8830 8831
spec 8277 8218 8278
spec 8832 8346 8833
subst 8663 8714 8667 8829 8834
subst 8663 8667 8616 8712 8835
refl 8659
law 8837
subst 8662 8658 8616 8836 8838
+ 8611 1
+ 17 8830
= 8840 8841
spec 8289 8219 8290
spec 8842 8346 8843
subst 8613 8659 8617 8839 8844
subst 8613 8617 8223 8657 8845
+ 8220 7959
+ 8611 8205
= 8848 8840
= 8205 1
* 8338 1
* 8342 5
= 8852 1
* 8337 1
+ 55 8854
* 8341 5
+ 358 8856
= 8857 1
+ 1 8854
+ 5 8856
= 8860 8
= 8856 1
* 8215 1
+ 8863 8547
* 8232 5
+ 8865 4428
= 8866 1
+ 8216 8547
+ 8233 4428
= 8869 8252
spec 3423 1 3424
refl 8868
law 8872
subst 8870 8547 4781 8871 8873
+ 1 4428
= 8866 8875
= 8865 1
* 127 4781
* 240 4420
= 8879 1
* 1 127
* 8881 240
* 3429 1
* 5 8547
= 8883 8884
spec 86 1 2446
spec 85 127 8886
spec 8885 240 8887
* 2604 240
* 3442 457
= 8890 3422
= 8547 4781
spec 66 127 2446
spec 8892 1 8893
refl 8889
law 8895
subst 8891 2604 8881 8894 8896
= 1 8890
* 3442 1
* 240 59
= 8899 8900
* 4428 1
* 457 59
= 8902 8903
all 8904
spec 86 127 2446
spec 8905 1 8906
spec 8901 240 8907
subst 8898 8889 8878 8908 8896
subst 8880 8889 8882 8897 8909
subst 8880 8882 8216 8888 8910
* 127 8547
* 240 4428
= 8913 8547
refl 8912
law 8915
subst 8914 8547 4781 8871 8916
* 8232 1
* 240 3395
= 8918 8919
spec 8905 240 8906
spec 8920 1 8921
subst 8877 8912 8878 8917 8922
subst 8877 8878 8216 8911 8923
refl 8864
law 8925
subst 8876 8863 8216 8924 8926
subst 8867 8868 8345 8874 8927
* 8341 1
+ 8918 3395
= 8929 8930
* 8502 1
* 8271 1
+ 8933 59
= 8932 8934
all 8935
spec 80 8215 2446
spec 8936 240 8937
spec 8931 1 8938
subst 8862 8864 8345 8928 8939
refl 8859
law 8941
subst 8861 8854 8345 8940 8942
+ 1 8856
= 8857 8944
spec 56 1 2446
refl 8855
law 8947
subst 8945 55 1 8946 8948
subst 8858 8859 8346 8943 8949
* 8342 1
+ 55 8929
= 8951 8952
spec 8553 8337 8554
spec 8953 1 8954
subst 8853 8855 8346 8950 8955
= 8205 64
subst 8957 7133 8338 8592 8208
subst 8850 8851 8346 8956 8958
refl 8847
law 8960
subst 8849 7959 8346 8959 8961
+ 1 8205
= 8213 8963
= 8201 1
= 8201 4987
= 8200 1
= 8200 70
refl 8197
law 8969
subst 8968 7133 8338 8592 8970
subst 8967 8372 8227 8418 8971
refl 8198
law 8973
subst 8966 8197 8227 8972 8974
subst 8965 8255 8220 8293 8975
+ 8198 7959
refl 8977
law 8978
subst 8964 8198 8220 8976 8979
subst 8214 8847 8608 8962 8980
subst 8214 8608 8223 8846 8981
subst 8214 8223 8191 8607 8982
subst 8203 7959 17 8212 8983
subst 8196 8198 457 8199 8984
mp 8192 8193 8985
intro 8986
mp 8189 2446 8987
intro 8988
gen 8989
mp 8184 2446 8990
intro 8991
dne 8992
mp 8181 2446 8993
intro 8994
gen 8995
mp 332 8176 8996
intro 8997
dne 8998
mp 768 8170 8999
intro 9000
intro 9001
intro 9002
gen 9003
gen 9004
gen 9005
gen 9006
gen 9007
mp 778 8163 9008
intro 9009
+ 2539 17
* 878 9011
+ 112 9012
= 9013 1
* 5 112
* 1 9015
* 1 3414
* 112 112
* 17 9018
* 1 9019
+ 17 3414
+ 5 9021
+ 9020 9022
+ 9017 9023
+ 9016 9024
+ 64 9025
* 5 9011
+ 9027 112
* 9028 238
+ 9029 17
= 1 9030
= 9030 1
+ 9020 9021
+ 9017 9033
+ 9016 9034
+ 64 9035
+ 9036 5
* 17 127
* 5 9038
* 112 127
* 5 9040
* 127 127
* 112 9042
* 5 9043
+ 112 9040
+ 9044 9045
+ 9041 9046
+ 9039 9047
+ 3412 9048
+ 9049 17
= 9050 1
+ 9035 5
+ 64 9052
+ 9048 17
+ 3412 9054
+ 3412 1
= 9055 9056
= 9054 1
+ 9034 5
+ 9016 9059
+ 9047 17
+ 9039 9061
+ 9039 1
= 9062 9063
= 9061 1
+ 9033 5
+ 9017 9066
+ 9046 17
+ 9041 9068
+ 9041 1
= 9069 9070
= 9068 1
+ 9021 5
+ 9020 9073
+ 9045 17
+ 9044 9075
+ 9044 1
= 9076 9077
= 9075 1
+ 5 3414
+ 17 9080
+ 112 25
+ 17 113
= 9082 9083
all 8808
spec 34 17 2446
spec 9085 5 9086
spec 9084 3414 9087
+ 3414 5
+ 17 9089
+ 9040 17
+ 112 9091
= 9092 113
+ 9040 1
+ 1 9040
= 9094 9095
spec 15 3414 2446
spec 9096 5 9097
refl 9090
law 9099
subst 9093 9089 9080 9098 9100
+ 9045 1
+ 112 9094
= 9102 9103
+ 6624 1
= 9105 8806
all 9106
spec 23 17 2446
spec 9107 3414 9108
spec 9104 5 9109
subst 9079 9090 9081 9101 9110
subst 9079 9081 9022 9088 9111
refl 9074
law 9113
subst 9078 9073 9022 9112 9114
+ 9046 1
+ 9044 9102
= 9116 9117
* 240 240
* 127 9119
* 17 9120
+ 9121 5
+ 9122 1
+ 9121 8
= 9123 9124
all 9125
spec 23 9020 2446
spec 9126 9021 9127
spec 9118 5 9128
subst 9072 9074 9023 9115 9129
refl 9067
law 9131
subst 9071 9066 9023 9130 9132
+ 9047 1
+ 9041 9116
= 9134 9135
* 17 8215
+ 9137 5
+ 9138 1
+ 9137 8
= 9139 9140
all 9141
spec 23 9017 2446
spec 9142 9033 9143
spec 9136 5 9144
subst 9065 9067 9024 9133 9145
refl 9060
law 9147
subst 9064 9059 9024 9146 9148
+ 9048 1
+ 9039 9134
= 9150 9151
* 112 240
* 17 9153
+ 9154 5
+ 9155 1
+ 9154 8
= 9156 9157
all 9158
spec 23 9016 2446
spec 9159 9034 9160
spec 9152 5 9161
subst 9058 9060 9025 9149 9162
refl 9053
law 9164
subst 9057 9052 9025 9163 9165
+ 9049 1
+ 3412 9150
= 9167 9168
+ 9089 1
+ 3414 8
= 9170 9171
all 9172
spec 23 64 2446
spec 9173 9035 9174
spec 9169 5 9175
subst 9051 9053 9026 9166 9176
= 9030 42
= 9029 1
+ 9017 17
+ 64 9180
+ 51 112
* 9181 9182
+ 9041 112
+ 3412 9184
* 9185 8531
= 9186 1
+ 64 9016
+ 9188 9034
+ 3412 9039
+ 9190 1
+ 3412 9063
= 9191 9192
spec 9173 9016 9174
spec 9193 9034 9194
* 64 9182
* 9180 9182
+ 9196 9197
* 3412 8531
* 9184 8531
+ 9199 9200
= 9201 1
+ 9188 9197
+ 9190 9200
= 9204 9191
= 9200 1
+ 9017 9020
+ 9207 9021
+ 9041 9044
+ 9209 1
+ 9041 9077
= 9210 9211
spec 9142 9020 9143
spec 9212 9021 9213
* 9017 9182
* 17 9182
+ 9215 9216
* 9041 8531
* 112 8531
+ 9218 9219
= 9220 1
+ 9207 9216
+ 9209 9219
= 9223 9210
= 9219 1
+ 8385 3414
* 112 51
+ 9227 9040
= 9228 9095
spec 53 17 2446
refl 9226
law 9231
subst 9229 8385 17 9230 9232
* 112 428
+ 9227 601
= 9234 9235
* 127 8
* 127 5
+ 9238 2604
= 9237 9239
all 9240
spec 74 17 2446
spec 9241 51 9242
spec 9236 112 9243
subst 9225 9226 9021 9233 9244
refl 9222
law 9246
subst 9224 9216 9021 9245 9247
+ 1 9219
= 9220 9249
= 9218 1
* 9017 51
* 9017 112
+ 9252 9253
* 9041 51
* 9041 127
+ 9255 9256
= 9257 1
+ 9017 9253
+ 9041 9256
= 9260 9070
= 9256 1
* 3414 112
* 1 9263
* 9040 127
* 5 9265
= 9266 59
* 9040 1
* 112 2604
= 9268 9269
* 9238 1
* 127 59
= 9271 9272
all 9273
spec 86 17 2446
spec 9274 112 9275
spec 9270 112 9276
refl 9264
law 9278
subst 9267 9263 9019 9277 9279
* 9041 1
* 5 9268
= 9281 9282
spec 85 3414 8886
spec 9283 112 9284
subst 9262 9264 9020 9280 9285
refl 9259
law 9287
subst 9261 9253 9020 9286 9288
+ 1 9256
= 9257 9290
spec 53 9017 2446
refl 9254
law 9293
subst 9291 9252 9017 9292 9294
subst 9258 9259 9207 9289 9295
* 9041 428
+ 9255 9281
= 9297 9298
* 9137 8
* 9137 5
* 9137 1
+ 9301 9302
= 9300 9303
all 9304
spec 74 9017 2446
spec 9305 51 9306
spec 9299 112 9307
subst 9251 9254 9207 9296 9308
refl 9217
law 9310
subst 9250 9215 9207 9309 9311
subst 9221 9222 9208 9248 9312
* 9184 1
+ 9281 601
= 9314 9315
* 9138 1
+ 9302 59
= 9317 9318
all 9319
spec 80 9017 2446
spec 9320 17 9321
spec 9316 9182 9322
subst 9206 9217 9208 9313 9323
subst 9206 9208 9034 9214 9324
refl 9203
law 9326
subst 9205 9197 9034 9325 9327
+ 1 9200
= 9201 9329
= 9199 1
* 64 51
* 64 112
+ 9332 9333
* 3412 51
* 3412 127
+ 9335 9336
= 9337 1
+ 64 9333
+ 3412 9336
= 9340 9056
* 3412 1
* 5 70
= 9342 9343
spec 85 5 8886
spec 9344 112 9345
refl 9339
law 9347
subst 9341 9333 9016 9346 9348
+ 1 9336
= 9337 9350
spec 53 64 2446
refl 9334
law 9353
subst 9351 9332 64 9352 9354
subst 9338 9339 9188 9349 9355
* 3412 428
+ 9335 9342
= 9357 9358
* 3414 8
* 3414 5
+ 9361 3478
= 9360 9362
all 9363
spec 74 64 2446
spec 9364 51 9365
spec 9359 112 9366
subst 9331 9334 9188 9356 9367
refl 9198
law 9369
subst 9330 9196 9188 9368 9370
subst 9202 9203 9189 9328 9371
* 9185 1
+ 9342 9314
= 9373 9374
* 9089 1
+ 3478 59
= 9376 9377
all 9378
spec 80 64 2446
spec 9379 9180 9380
spec 9375 9182 9381
subst 9187 9198 9189 9372 9382
subst 9187 9189 9036 9195 9383
* 9181 261
* 9185 238
= 9386 9373
= 238 1
+ 112 51
spec 8786 51 8787
= 1 8561
= 8561 1
+ 112 0
s 9393
= 8568 193
add0 112
law 9396
refl 9394
law 9398
subst 9395 9393 112 9397 9399
addS 112 0
law 9401
subst 9392 9394 261 9400 9402
refl 9389
law 9404
subst 9391 9389 261 9403 9405
subst 9388 9389 9182 9390 9406
refl 9385
law 9408
subst 9387 261 9182 9407 9409
* 1 238
= 9029 9411
= 9028 1
+ 64 9017
+ 9414 17
+ 3412 9041
+ 9416 1
+ 3412 9070
= 9417 9418
spec 9173 9017 9174
spec 9419 17 9420
= 9028 3204
= 9027 1
* 1 9080
* 5 25
+ 3412 59
= 9425 9426
spec 73 5 8436
spec 9427 3414 9428
= 9027 59
= 9011 1
= 9011 42
= 2604 8881
spec 66 112 2446
spec 9433 17 9434
refl 747
law 9436
subst 9432 657 3414 9435 9437
subst 9431 9089 9080 9098 9438
refl 750
law 9440
subst 9430 747 9080 9439 9441
subst 9423 9424 9414 9429 9442
refl 751
law 9444
subst 9422 750 9414 9443 9445
subst 9413 9415 9181 9421 9446
refl 752
law 9448
subst 9412 751 9181 9447 9449
subst 9179 9385 9183 9410 9450
subst 9179 9183 9036 9384 9451
refl 753
law 9453
subst 9178 752 9036 9452 9454
subst 9032 9037 9026 9177 9455
subst 9031 753 9026 9456 9454
+ 9020 9080
+ 9017 9458
+ 9016 9459
+ 64 9460
+ 17 9461
+ 17 9040
+ 9044 9463
+ 9041 9464
+ 9039 9465
+ 3412 9466
+ 112 9467
= 9468 1
+ 17 9460
+ 64 9470
+ 112 9466
+ 3412 9472
= 9473 9056
= 9472 1
+ 17 9459
+ 9016 9476
+ 112 9465
+ 9039 9478
= 9479 9063
= 9478 1
+ 17 9458
+ 9017 9482
+ 112 9464
+ 9041 9484
= 9485 9070
= 9484 1
+ 9020 9081
+ 112 9463
+ 9044 9489
= 9490 9077
refl 9488
law 9492
subst 9491 9081 9022 9088 9493
+ 112 9077
+ 9044 113
= 9495 9496
spec 9085 9020 9086
spec 9497 9080 9498
subst 9487 9488 9023 9494 9499
refl 9483
law 9501
subst 9486 9482 9023 9500 9502
+ 112 9070
+ 9041 113
= 9504 9505
spec 9085 9017 9086
spec 9506 9458 9507
subst 9481 9483 9024 9503 9508
refl 9477
law 9510
subst 9480 9476 9024 9509 9511
+ 112 9063
+ 9039 113
= 9513 9514
spec 9085 9016 9086
spec 9515 9459 9516
subst 9475 9477 9025 9512 9517
refl 9471
law 9519
subst 9474 9470 9025 9518 9520
+ 112 9056
+ 3412 113
= 9522 9523
spec 9085 64 9086
spec 9524 9460 9525
subst 9469 9471 9026 9521 9526
= 9013 113
= 9012 1
+ 1 3446
+ 51 9530
* 9531 9080
* 5 127
+ 5 9533
+ 51 9534
* 9535 9463
= 9536 1
+ 9016 9207
+ 64 9538
+ 9080 9539
+ 9039 9209
+ 3412 9541
+ 9463 9542
= 9543 1
+ 9020 3414
+ 9017 9545
+ 9016 9546
+ 64 9547
+ 5 9548
+ 9044 9040
+ 9041 9550
+ 9039 9551
+ 3412 9552
+ 17 9553
= 9554 1
+ 5 9547
+ 64 9556
+ 17 9552
+ 3412 9558
= 9559 9056
= 9558 1
+ 5 9546
+ 9016 9562
+ 17 9551
+ 9039 9564
= 9565 9063
= 9564 1
+ 5 9545
+ 9017 9568
+ 17 9550
+ 9041 9570
= 9571 9070
+ 17 9077
+ 9044 25
= 9573 9574
spec 8639 9020 8640
spec 9575 3414 9576
refl 9569
law 9578
subst 9572 9568 9458 9577 9579
+ 17 9070
+ 9041 25
= 9581 9582
spec 8639 9017 8640
spec 9583 9545 9584
subst 9567 9569 9459 9580 9585
refl 9563
law 9587
subst 9566 9562 9459 9586 9588
+ 17 9063
+ 9039 25
= 9590 9591
spec 8639 9016 8640
spec 9592 9546 9593
subst 9561 9563 9460 9589 9594
refl 9557
law 9596
subst 9560 9556 9460 9595 9597
+ 17 9056
+ 3412 25
= 9599 9600
spec 8639 64 8640
spec 9601 9547 9602
subst 9555 9557 9461 9598 9603
+ 3414 9539
+ 5 9605
+ 9040 9542
+ 17 9607
= 9608 25
= 9607 1
+ 3414 9538
+ 64 9611
+ 9040 9541
+ 3412 9613
= 9614 9056
= 9613 1
+ 3414 9207
+ 9016 9617
+ 9040 9209
+ 9039 9619
= 9620 9063
= 9619 1
+ 3414 9020
+ 9017 9623
+ 9040 9044
+ 9041 9625
= 9626 9070
spec 9096 9020 9097
refl 9624
law 9629
subst 9627 9623 9545 9628 9630
+ 9040 9070
+ 9041 9094
= 9632 9633
+ 8215 8
+ 8215 1
+ 5 9636
= 9635 9637
all 9638
spec 34 3414 2446
spec 9639 9017 9640
spec 9634 9020 9641
subst 9622 9624 9546 9631 9642
refl 9618
law 9644
subst 9621 9617 9546 9643 9645
+ 9040 9063
+ 9039 9094
= 9647 9648
spec 9639 9016 9640
spec 9649 9207 9650
subst 9616 9618 9547 9646 9651
refl 9612
law 9653
subst 9615 9611 9547 9652 9654
+ 9040 9056
+ 3412 9094
= 9656 9657
spec 9639 64 9640
spec 9658 9538 9659
subst 9610 9612 9548 9655 9660
refl 9606
law 9662
subst 9609 9605 9548 9661 9663
+ 9463 1
+ 17 9094
= 9665 9666
spec 8289 3414 8290
spec 9667 9539 9668
subst 9544 9606 9549 9664 9669
subst 9544 9549 9461 9604 9670
* 51 9080
* 9530 9080
+ 9672 9673
* 51 9463
* 9534 9463
+ 9675 9676
= 9677 1
+ 9080 9673
+ 9463 9676
= 9680 9665
= 9676 1
+ 9016 9020
+ 9414 9683
+ 9039 9044
+ 9416 9685
= 9686 1
+ 9017 9683
+ 64 9688
+ 9041 9685
+ 3412 9690
= 9691 9056
+ 9041 9063
+ 9039 9070
= 9693 9694
+ 9137 1
+ 5 9696
= 9140 9697
all 9698
spec 34 9017 2446
spec 9699 9016 9700
spec 9695 9020 9701
refl 9689
law 9703
subst 9692 9688 9538 9702 9704
spec 9419 9683 9420
subst 9687 9689 9539 9705 9706
* 3446 9080
+ 9424 9708
* 5 9463
* 9533 9463
+ 9710 9711
= 9712 1
+ 9414 9708
+ 9416 9711
= 9715 9417
= 9711 1
* 3446 5
* 3446 3414
+ 9718 9719
* 9533 17
* 9533 9040
+ 9721 9722
= 9723 1
+ 9016 9719
+ 9039 9722
= 9726 9063
= 9722 1
* 112 3414
* 1 9729
* 127 9040
* 5 9731
= 9732 59
= 9731 1
* 657 112
* 2539 127
= 9736 8881
refl 9735
law 9738
subst 9737 657 3414 9435 9739
= 1 9736
* 2539 1
* 127 601
= 9742 9743
all 8901
spec 86 112 2446
spec 9745 17 9746
spec 9744 112 9747
subst 9741 9735 9729 9748 9739
subst 9734 9735 9263 9740 9749
subst 9734 9263 9019 9277 9750
refl 9730
law 9752
subst 9733 9729 9019 9751 9753
* 9533 1
* 5 2604
= 9755 9756
spec 85 112 8886
spec 9757 3414 9758
subst 9728 9730 9020 9754 9759
refl 9725
law 9761
subst 9727 9719 9020 9760 9762
+ 1 9722
= 9723 9764
= 9721 1
* 1 148
* 5 146
= 9768 59
spec 9433 5 9434
refl 9767
law 9771
subst 9769 148 9015 9770 9772
spec 9757 5 9758
subst 9766 9767 9016 9773 9774
refl 9720
law 9776
subst 9765 9718 9016 9775 9777
subst 9724 9725 9683 9763 9778
* 9533 25
+ 9721 9755
= 9780 9781
* 3407 8
* 3407 5
* 3407 1
+ 9784 9785
= 9783 9786
all 9787
spec 74 3446 2446
spec 9788 5 9789
spec 9782 3414 9790
subst 9717 9720 9683 9779 9791
refl 9714
law 9793
subst 9716 9708 9683 9792 9794
+ 1 9711
= 9712 9796
refl 9709
law 9798
subst 9797 9424 9414 9429 9799
subst 9713 9714 9684 9795 9800
* 9534 1
+ 59 9755
= 9802 9803
spec 79 3446 8462
spec 9804 9080 9805
subst 9682 9709 9684 9801 9806
subst 9682 9684 9539 9707 9807
refl 9679
law 9809
subst 9681 9673 9539 9808 9810
+ 1 9676
= 9677 9812
= 9675 1
* 51 3414
+ 358 9815
* 51 9040
+ 5596 9817
= 9818 1
+ 5 9815
+ 17 9817
= 9821 25
spec 56 3414 2446
refl 9820
law 9824
subst 9822 9815 3414 9823 9825
+ 1 9817
= 9818 9827
spec 56 5 2446
refl 9816
law 9830
subst 9828 358 5 9829 9831
subst 9819 9820 9080 9826 9832
* 51 25
+ 5596 55
= 9834 9835
* 51 8
+ 358 55
= 9837 9838
all 9839
spec 74 51 2446
spec 9840 5 9841
spec 9836 3414 9842
subst 9814 9816 9080 9833 9843
refl 9674
law 9845
subst 9813 9672 9080 9844 9846
subst 9678 9679 9540 9811 9847
* 9535 1
+ 55 9802
= 9849 9850
spec 8553 9530 8554
spec 9851 9080 9852
subst 9537 9674 9540 9848 9853
subst 9537 9540 9461 9671 9854
* 9531 747
* 9535 9011
= 9857 9849
refl 9856
law 9859
subst 9858 747 9080 9439 9860
* 1 9011
= 9012 9862
= 878 1
+ 9530 51
+ 9534 51
= 9866 1
+ 51 3446
+ 1 9868
+ 5 428
+ 51 8
= 9870 9871
spec 34 1 2446
spec 33 51 9873
spec 9872 3446 9874
+ 3446 51
+ 1 9876
+ 9533 51
+ 5 9878
= 9879 8
+ 9533 1
+ 1 9533
= 9881 9882
spec 15 3446 2446
spec 9883 51 9884
refl 9877
law 9886
subst 9880 9876 9868 9885 9887
+ 9534 1
+ 5 9881
= 9889 9890
spec 22 3446 8331
spec 9891 51 9892
subst 9867 9877 9869 9888 9893
subst 9867 9869 9531 9875 9894
s 9530
= 1 9866
+ 9530 0
s 9898
+ 9534 0
s 9900
= 9901 193
add0 9530
law 9903
refl 9899
law 9905
subst 9902 9898 9530 9904 9906
addS 9530 0
law 9908
subst 9867 9899 9896 9907 9909
refl 9865
law 9911
subst 9897 9865 9896 9910 9912
= 878 193
= 246 1
* 9182 1
* 8531 5
= 9917 1
+ 55 601
+ 358 9238
= 9920 1
+ 1 601
+ 5 9238
= 9923 8
spec 9433 1 9434
refl 9922
law 9926
subst 9924 601 3446 9925 9927
+ 1 9238
= 9920 9929
refl 9919
law 9931
subst 9930 55 1 8946 9932
subst 9921 9922 9530 9928 9933
* 8531 1
+ 55 2604
= 9935 9936
spec 8553 112 8554
spec 9937 1 9938
subst 9918 9919 9530 9934 9939
= 246 64
refl 266
law 9942
subst 9941 261 9182 9407 9943
subst 9915 9916 9530 9940 9944
refl 746
law 9946
subst 9914 266 9530 9945 9947
subst 9864 9896 9865 9913 9948
subst 9864 9865 9531 9895 9949
refl 748
law 9951
subst 9863 746 9531 9950 9952
subst 9529 9856 9532 9861 9953
subst 9529 9532 9461 9855 9954
refl 749
law 9956
subst 9528 748 9461 9955 9957
subst 9014 9462 9026 9527 9958
subst 9014 9026 753 9457 9959
gen 9960
gen 9961
gen 9962
gen 9963
mp 758 9010 9964
intro 9965
imp 727 7745
all 9967
imp 9968 89
all 9969
imp 9970 89
imp 204 9971
all 9972
spec 9972 1 2446
spec 92 1 2446
mp 92 9974 9975
intro 9976
imp 278 7745
all 9978
imp 9979 89
all 9980
imp 9981 89
imp 234 9982
imp 9972 9983
all 9984
= 7 0
imp 9986 89
all 9987
imp 9988 89
imp 9989 736
all 9990
imp 9991 89
all 9992
imp 9993 89
imp 97 9994
ind 9972
* 6 112
s 9997
* 9998 1
* 294 0
s 10000
= 9999 10001
imp 10002 89
all 10003
imp 10004 89
imp 9989 10005
all 10006
spec 9992 0 2446
spec 181 1 2446
imp 97 186
imp 376 10010
imp 108 5687
imp 1267 10012
all 10013
spec 125 193 2446
spec 10014 0 10015
spec 10011 1 10016
mp 9989 10017 2446
spec 97 1 2446
mp 97 10018 10019
mp 180 10009 10020
intro 10021
dne 10022
intro 10023
gen 10024
mp 10007 10008 10025
intro 10026
intro 10027
mp 9995 9996 10028
spec 7684 5 7685
mp 102 10030 7687
mp 234 10031 2446
mp 204 2446 10032
= 7 238
imp 10034 89
all 10035
imp 10036 89
* 7168 17
s 10038
= 7755 10039
imp 10040 89
all 10041
imp 10042 89
imp 10037 10043
all 10044
imp 10045 89
all 10046
imp 10047 89
* 688 5
= 10049 7960
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
= 113 112
imp 10056 89
all 10057
imp 10058 89
* 802 5
= 10060 7972
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 1471 10067
imp 7907 10068
imp 7166 10069
imp 7159 10070
imp 6704 7216
imp 592 10072
all 10073
* 897 5
s 7998
= 10075 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 234 10083
imp 7297 10084
imp 10074 10085
imp 7212 10086
all 10087
= 428 494
imp 10089 89
all 10090
imp 10091 89
= 59 902
imp 10093 89
all 10094
imp 10095 89
imp 672 10096
imp 592 10097
all 10098
* 930 5
* 6415 1
s 10101
= 10100 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 234 10109
imp 683 10110
imp 10099 10111
imp 10092 10112
all 10113
all 10114
spec 704 112 2446
spec 10115 17 10116
spec 10088 17 10117
spec 10071 5 10118
mp 668 10119 2446
mp 679 10120 2446
spec 92 17 2446
mp 10059 10121 10122
mp 952 10123 2446
= 7 241
imp 10125 89
all 10126
imp 10127 89
* 8103 17
s 10129
= 8131 10130
imp 10131 89
all 10132
imp 10133 89
imp 10128 10134
all 10135
imp 10136 89
all 10137
imp 10138 89
= 7 458
imp 10140 89
all 10141
imp 10142 89
* 7437 1
* 7468 17
s 10145
= 10144 10146
imp 10147 89
all 10148
imp 10149 89
imp 10143 10150
all 10151
imp 10152 89
all 10153
imp 10154 89
* 127 10130
+ 10156 17
* 8103 10157
s 10158
= 8131 10159
imp 10160 89
all 10161
imp 10162 89
imp 10128 10163
all 10164
* 17 7960
+ 10166 1
spec 10153 10167 2446
* 930 1
= 10169 5
imp 10170 89
all 10171
imp 10172 89
s 8205
* 7809 10174
* 112 10174
+ 10176 5
* 7168 10177
s 10178
= 1 10159
* 8103 1
s 10181
* 127 10182
+ 10183 1
* 8103 10184
s 10185
* 8105 10182
= 10186 10187
* 7468 1
s 10189
* 5 10190
+ 10191 1
* 7468 10192
s 10193
* 7468 5
s 10195
* 10196 10190
= 10194 10197
all 10198
spec 715 7168 2446
spec 10199 112 10200
spec 10188 5 10201
refl 10179
law 10203
subst 10180 10179 10175 10202 10204
= 1 127
imp 10206 89
* 8105 10130
= 8131 10208
imp 10209 89
all 10210
imp 10211 89
* 7468 240
s 10213
= 10169 10214
imp 10215 89
all 10216
imp 10217 89
* 10214 5
= 10169 10219
imp 10220 89
all 10221
imp 10222 89
imp 10218 10223
= 8055 17
imp 10225 89
all 10226
imp 10227 89
= 8055 69
imp 10229 89
all 10230
imp 10231 89
imp 10228 10232
all 10233
* 193 457
s 10235
spec 612 10236 2446
spec 10234 7809 10237
spec 10224 10174 10238
= 10144 10214
imp 10240 89
all 10241
imp 10242 89
imp 1888 10243
spec 10244 1 2446
spec 210 1 2446
spec 209 127 10246
spec 615 1 2446
spec 614 127 10248
mp 10128 10249 2446
mp 3224 10247 10250
mp 10207 10251 2446
mp 1789 10245 10252
mp 8135 10239 10253
mp 10212 2446 10254
intro 10255
* 7468 112
s 10257
* 10214 10258
= 10144 10259
imp 10260 89
all 10261
imp 10262 89
subst 2606 1 127 2446 2749
* 458 902
s 10265
* 10266 1
= 10267 5
imp 10268 89
all 10269
imp 10270 89
* 10174 7809
= 1 10208
* 8105 1
* 1 8105
= 10274 10275
spec 66 7809 2446
spec 10276 10174 10277
refl 10175
law 10279
subst 10273 10175 10272 10278 10280
* 6385 1
= 10282 10130
imp 10283 89
all 10284
imp 10285 89
= 10267 10258
imp 10287 89
all 10288
imp 10289 89
* 10258 5
= 10267 10291
imp 10292 89
all 10293
imp 10294 89
imp 10290 10295
* 1022 935
s 10297
* 10298 1
= 10299 17
imp 10300 89
all 10301
imp 10302 89
= 10299 69
imp 10304 89
all 10305
imp 10306 89
imp 10303 10307
all 10308
spec 612 6356 2446
spec 10309 10174 10310
spec 10296 7809 10311
* 6356 17
= 10313 10174
spec 10284 17 2446
mp 10314 10315 2446
intro 10316
mp 10286 10312 10317
subst 10271 10272 10175 10281 10318
subst 10263 127 1 10264 10319
mp 10212 2446 10320
intro 10321
mp 10207 10256 10322
intro 10323
dne 10324
subst 10173 10175 10179 10205 10325
intro 10326
gen 10327
mp 10165 10168 10328
intro 10329
mp 10155 2446 10330
intro 10331
gen 10332
mp 10052 2446 10333
intro 10334
dne 10335
mp 10139 2446 10336
intro 10337
gen 10338
mp 10055 10124 10339
intro 10340
dne 10341
mp 10048 2446 10342
intro 10343
gen 10344
mp 9970 10033 10345
intro 10346
dne 10347
intro 10348
intro 10349
gen 10350
mp 9985 10029 10351
mp 9973 9977 10352
intro 10353
intro 10354
gen 10355
gen 10356
mp 745 9966 10357
intro 10358
s 148
* 17 10360
+ 10361 5
* 112 10362
s 10363
= 10364 1
* 17 17
* 5 10366
* 1 10367
* 1 17
+ 10369 3412
+ 10368 10370
+ 51 10371
s 657
* 10373 10360
= 1 10374
= 10374 1
+ 51 3412
+ 51 10369
* 10377 10378
+ 51 3414
+ 51 9015
* 10380 10381
= 10382 1
+ 10368 3412
+ 10378 10384
* 5 9019
+ 10386 3414
+ 10381 10387
= 10388 1
+ 10369 10384
+ 51 10390
+ 9015 10387
+ 51 10392
= 10393 428
+ 10386 1
+ 9015 10395
+ 9015 1
+ 10386 10397
= 10396 10398
+ 9038 8
+ 9038 1
+ 5 10401
= 10400 10402
all 10403
spec 34 10369 2446
spec 10404 10368 10405
spec 10399 3412 10406
refl 10391
law 10408
subst 10394 10390 10371 10407 10409
+ 10381 1
+ 51 10397
= 10411 10412
+ 2454 1
= 10414 9871
all 10415
spec 23 51 2446
spec 10416 10369 10417
spec 10413 10384 10418
subst 10389 10391 10372 10410 10419
* 51 10378
* 3412 10378
+ 10421 10422
* 51 10381
* 3414 10381
+ 10424 10425
= 10426 1
+ 10378 10422
+ 10381 10425
= 10429 10411
= 10425 1
+ 3412 10368
+ 3414 1
+ 1 3414
= 10433 10434
spec 15 3412 2446
spec 10435 10368 10436
* 3412 10369
+ 9335 10438
* 3414 51
* 3414 9015
+ 10440 10441
= 10442 1
+ 3412 10438
+ 3414 10441
= 10445 10433
= 10441 1
* 1 10366
* 5 10448
* 5 9018
* 17 10450
= 10451 1
* 64 10366
spec 9344 10366 9345
* 59 10366
* 69 9018
* 1 9018
= 10456 10457
= 70 10369
spec 66 5 2446
spec 10459 1 10460
refl 10455
law 10462
subst 10458 59 64 10461 10463
= 1 10456
spec 3438 1 3439
spec 84 10366 10466
subst 10465 10455 10449 10467 10463
subst 10452 10455 10453 10464 10468
subst 10452 10453 10368 10454 10469
* 17 10369
* 5 10471
* 112 9015
* 17 10473
= 10474 70
= 10473 1
* 10369 17
* 9015 1
* 5 601
= 10478 10479
spec 85 17 8886
spec 10480 17 10481
* 70 17
* 148 112
= 10484 3446
spec 3469 1 3470
refl 10483
law 10487
subst 10485 70 10369 10486 10488
= 1 10484
spec 9274 1 9275
spec 3437 17 10491
subst 10490 10483 10471 10492 10488
subst 10476 10483 10477 10489 10493
subst 10476 10477 10448 10482 10494
refl 10472
law 10496
subst 10475 10471 10448 10495 10497
spec 3480 10369 3481
subst 10447 10472 10449 10498 10499
subst 10447 10449 10368 10470 10500
refl 10444
law 10502
subst 10446 10438 10368 10501 10503
+ 1 10441
= 10442 10505
spec 53 3412 2446
refl 10439
law 10508
subst 10506 9335 3412 10507 10509
subst 10443 10444 10432 10504 10510
* 3414 428
+ 10440 3478
= 10512 10513
* 9040 8
* 9040 5
+ 10516 9268
= 10515 10517
all 10518
spec 74 3412 2446
spec 10519 51 10520
spec 10514 10369 10521
subst 10431 10439 10432 10511 10522
subst 10431 10432 10384 10437 10523
refl 10428
law 10525
subst 10430 10422 10384 10524 10526
+ 1 10425
= 10426 10528
= 10424 1
* 51 51
* 51 10369
+ 10531 10532
* 51 9015
+ 10531 10534
= 10535 1
+ 51 10532
+ 51 10534
= 10538 428
spec 56 10369 2446
refl 10537
law 10541
subst 10539 10532 10369 10540 10542
+ 1 10534
= 10535 10544
spec 56 51 2446
refl 10533
law 10547
subst 10545 10531 51 10546 10548
subst 10536 10537 10378 10543 10549
* 51 428
+ 10531 55
= 10551 10552
spec 9840 51 9841
spec 10553 10369 10554
subst 10530 10533 10378 10550 10555
refl 10423
law 10557
subst 10529 10421 10378 10556 10558
subst 10427 10428 10385 10527 10559
* 10380 1
+ 55 3478
= 10561 10562
spec 8553 3412 8554
spec 10563 10378 10564
subst 10383 10423 10385 10560 10565
subst 10383 10385 10372 10420 10566
* 10377 706
* 10380 10360
= 10569 10561
= 10360 1
+ 10369 51
+ 1 9015
= 10397 10573
spec 15 10369 2446
spec 10574 51 10575
s 10369
+ 9015 51
= 1 10578
= 10578 1
+ 10369 0
s 10581
+ 9015 0
s 10583
= 10584 193
add0 10369
law 10586
refl 10582
law 10588
subst 10585 10581 10369 10587 10589
addS 10369 0
law 10591
subst 10580 10582 10577 10590 10592
refl 10572
law 10594
subst 10579 10572 10577 10593 10595
= 10360 193
refl 706
law 10598
subst 10597 70 10369 10486 10599
subst 10571 10577 10572 10596 10600
subst 10571 10572 10378 10576 10601
refl 10568
law 10603
subst 10570 706 10378 10602 10604
* 1 10360
= 10374 10606
= 10373 1
+ 3412 51
spec 10435 51 10436
s 3412
+ 3414 51
= 1 10612
= 10612 1
+ 3412 0
s 10615
+ 3414 0
s 10617
= 10618 193
add0 3412
law 10620
refl 10616
law 10622
subst 10619 10615 3412 10621 10623
addS 3412 0
law 10625
subst 10614 10616 10611 10624 10626
refl 10609
law 10628
subst 10613 10609 10611 10627 10629
= 10373 193
refl 711
law 10632
subst 10631 69 3412 3471 10633
subst 10608 10611 10609 10630 10634
subst 10608 10609 10377 10610 10635
refl 712
law 10637
subst 10607 711 10377 10636 10638
subst 10376 10568 10379 10605 10639
subst 10376 10379 10372 10567 10640
subst 10375 712 10372 10641 10638
+ 10371 51
+ 9015 3414
+ 10386 10644
+ 10645 51
= 10646 1
+ 51 10370
+ 10368 10648
+ 10386 428
+ 51 10395
= 10650 10651
* 17 9043
+ 10653 8
+ 10653 1
+ 5 10655
= 10654 10656
all 10657
spec 34 10368 2446
spec 10658 51 10659
spec 10652 10370 10660
+ 10370 51
+ 10368 10662
+ 10644 51
+ 10386 10664
= 10665 10395
= 10664 1
+ 10369 10377
+ 9015 428
= 10669 10412
spec 10404 51 10405
spec 10670 3412 10671
+ 10369 10609
+ 9015 10612
= 10674 10397
refl 10673
law 10676
subst 10675 10609 10377 10610 10677
+ 10644 1
+ 9015 10433
= 10679 10680
+ 9038 5
+ 10682 1
= 10683 10400
all 10684
spec 23 10369 2446
spec 10685 3412 10686
spec 10681 51 10687
subst 10667 10673 10668 10678 10688
subst 10667 10668 10648 10672 10689
refl 10663
law 10691
subst 10666 10662 10648 10690 10692
+ 10645 1
+ 10386 10679
= 10694 10695
+ 10653 5
+ 10697 1
= 10698 10654
all 10699
spec 23 10368 2446
spec 10700 10370 10701
spec 10696 51 10702
subst 10647 10663 10649 10693 10703
subst 10647 10649 10372 10661 10704
s 10371
= 1 10646
+ 10371 0
s 10708
+ 10645 0
s 10710
= 10711 193
add0 10371
law 10713
refl 10709
law 10715
subst 10712 10708 10371 10714 10716
addS 10371 0
law 10718
subst 10647 10709 10706 10717 10719
refl 10643
law 10721
subst 10707 10643 10706 10720 10722
= 10364 193
= 10363 1
* 1 3412
+ 10726 5
+ 1 10727
* 17 10728
* 5 3414
+ 10730 17
+ 5 10731
* 112 10732
= 10733 1
* 17 10727
+ 70 10735
* 112 10731
+ 148 10737
= 10738 1
+ 10369 10735
+ 9015 10737
= 10741 10397
= 10737 1
* 17 10726
+ 10744 69
* 112 10730
+ 10746 657
= 10747 1
+ 10368 69
+ 10386 657
= 10750 10395
refl 10749
law 10752
subst 10751 69 3412 3471 10753
+ 1 657
= 10747 10755
= 10746 1
* 17 3412
* 1 10758
* 5 9729
= 10760 59
= 9729 1
* 3412 17
spec 3480 17 3481
* 69 17
= 9735 3446
refl 10765
law 10767
subst 10766 69 3412 3471 10768
= 1 9735
* 657 1
* 112 70
= 10771 10772
spec 9274 5 9275
spec 10773 17 10774
subst 10770 10765 10758 10775 10768
subst 10762 10765 10763 10769 10776
subst 10762 10763 10367 10764 10777
refl 10759
law 10779
subst 10761 10758 10367 10778 10780
* 10369 3412
spec 10480 3412 10481
* 70 3412
* 148 3414
= 10785 9017
refl 10784
law 10787
subst 10786 70 10369 10486 10788
= 1 10785
spec 3437 3412 10491
subst 10790 10784 10744 10791 10788
subst 10757 10784 10782 10789 10792
subst 10757 10782 10759 10783 10793
subst 10757 10759 10368 10781 10794
refl 10745
law 10796
subst 10756 10744 10368 10795 10797
subst 10748 10749 10384 10754 10798
+ 10730 1
* 112 10800
+ 10746 601
= 10801 10802
spec 9241 10726 9242
spec 10803 5 10804
subst 10743 10745 10384 10799 10805
refl 10740
law 10807
subst 10742 10735 10384 10806 10808
+ 1 10737
= 10738 10810
refl 10736
law 10812
subst 10811 70 10369 10486 10813
subst 10739 10740 10390 10809 10814
spec 9241 1 9242
spec 8398 10727 10816
subst 10734 10736 10390 10815 10817
subst 10734 10390 10371 10407 10818
= 10363 601
= 10362 1
+ 10727 1
+ 10731 5
= 10823 1
+ 10726 13
+ 10730 8
+ 5 10800
= 10826 10827
* 17 9040
+ 10829 8
+ 10829 1
+ 5 10831
= 10830 10832
all 10833
spec 34 10726 2446
spec 10834 1 10835
spec 10828 5 10836
+ 10726 8
+ 10730 18
= 10839 10800
refl 10838
law 10841
subst 10840 8 13 8597 10842
+ 10731 1
+ 10730 25
= 10844 10845
+ 10829 5
+ 10847 1
= 10848 10830
all 10849
spec 23 10726 2446
spec 10850 5 10851
spec 10846 1 10852
subst 10824 10838 10825 10843 10853
subst 10824 10825 10728 10837 10854
= 10362 13
= 10361 1
* 5 10378
* 17 10381
= 10859 1
+ 5 10726
spec 7718 10726 7719
* 5 10369
+ 8382 10863
* 17 9015
+ 8385 10865
= 10866 1
+ 5 10863
+ 17 10865
= 10869 25
= 10865 1
* 64 17
spec 9344 17 9345
* 59 17
* 69 112
= 10875 3446
refl 10874
law 10877
subst 10876 59 64 10461 10878
= 1 10875
spec 84 17 10466
subst 10880 10874 10863 10881 10878
subst 10871 10874 10872 10879 10882
subst 10871 10872 10726 10873 10883
refl 10868
law 10885
subst 10870 10863 10726 10884 10886
+ 1 10865
= 10866 10888
refl 10864
law 10890
subst 10889 8382 5 8408 10891
subst 10867 10868 10861 10887 10892
spec 8415 10369 8416
subst 10860 10864 10861 10893 10894
subst 10860 10861 10727 10862 10895
= 10361 70
refl 707
law 10898
subst 10897 706 10378 10602 10899
subst 10857 10858 10727 10896 10900
refl 708
law 10902
subst 10856 707 10727 10901 10903
subst 10821 10822 10728 10855 10904
refl 709
law 10906
subst 10820 708 10728 10905 10907
subst 10725 10729 10371 10819 10908
refl 710
law 10910
subst 10724 709 10371 10909 10911
subst 10365 10706 10643 10723 10912
subst 10365 10643 10372 10705 10913
subst 10365 10372 712 10642 10914
gen 10915
gen 10916
gen 10917
mp 716 10359 10918
intro 10919
* 5702 5
* 6356 1
s 10922
= 10921 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
= 58 240
imp 10931 89
all 10932
spec 7165 193 2446
spec 432 1 2446
mp 432 10934 10935
imp 848 186
imp 3084 10937
spec 10014 17 10015
spec 10938 112 10939
+ 193 5
= 10941 17
spec 725 5 2446
+ 6 17
= 10944 1
+ 51 13
+ 168 5
= 1 10947
= 10947 1
+ 51 17
+ 10950 5
= 10951 1
+ 51 18
= 10953 428
refl 9871
law 10955
subst 10954 8 13 8597 10956
+ 10950 1
+ 51 25
= 10958 10959
spec 10416 5 10417
spec 10960 1 10961
subst 10952 9871 10946 10957 10962
= 10947 13
= 168 1
+ 5 51
spec 7718 51 7719
+ 17 51
= 1 10968
= 10968 1
+ 5 0
s 10971
+ 17 0
s 10973
= 10974 193
add0 5
law 10976
refl 10972
law 10978
subst 10975 10971 5 10977 10979
addS 5 0
law 10981
subst 10970 10972 6 10980 10982
refl 10966
law 10984
subst 10969 10966 6 10983 10985
subst 10965 10966 2454 10967 10986
refl 7
law 10988
subst 10964 6 2454 10987 10989
subst 10949 10414 10946 10963 10990
subst 10948 7 10946 10991 10989
+ 428 5
spec 10416 1 10417
spec 10415 5 10994
= 10944 42
= 6 1
+ 1 51
spec 15 1 2446
spec 14 51 10999
= 1 10966
= 10966 1
+ 1 0
s 11003
= 10972 193
add0 1
law 11006
refl 11004
law 11008
subst 11005 11003 1 11007 11009
addS 1 0
law 11011
subst 11002 11004 193 11010 11012
refl 10998
law 11014
subst 11001 10998 193 11013 11015
subst 10997 10998 428 11000 11016
refl 10941
law 11018
subst 10996 193 428 11017 11019
subst 10945 10993 10946 10995 11020
subst 10945 10946 7 10992 11021
subst 10945 7 17 2446 11022
mp 10942 10943 11023
intro 11024
mp 727 10940 11025
mp 1311 11026 2446
mp 1471 10936 11027
* 7319 5
s 10282
= 11029 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
* 5702 1
* 5701 5701
* 5701 11039
s 11040
= 11038 11041
imp 11042 89
all 11043
= 428 5701
imp 11045 89
all 11046
imp 11047 89
spec 655 684 2446
spec 5195 240 5196
mp 5185 11050 5198
mp 7212 11051 2446
mp 11048 11049 11052
* 241 902
s 11054
* 11055 5
s 10267
= 11056 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
* 238 17
* 238 7318
* 11065 11066
+ 11067 5
* 7319 11068
= 11069 11030
imp 11070 89
all 11071
imp 11072 89
* 261 5701
* 4958 11074
+ 11075 1
spec 11062 11076 2446
* 5702 11076
* 6356 11075
s 11079
= 11078 11080
spec 11071 11075 2446
= 11069 1
* 5702 11075
+ 11084 11038
* 7319 11067
+ 11086 11029
= 11087 1
+ 11084 11041
* 7318 7318
* 7318 11090
s 11091
+ 11086 11092
= 11093 1
* 801 11075
s 11095
+ 11084 11096
* 6269 11067
s 11098
+ 11086 11099
= 11100 1
+ 5702 801
* 11102 11075
s 11103
+ 7319 6269
* 11105 11067
s 11106
* 1 11067
s 11108
= 11107 11109
= 1 6385
= 6385 1
+ 261 168
* 11113 457
s 11114
+ 238 261
* 11116 494
s 11117
= 11118 1
+ 5701 801
s 11120
= 1 11105
+ 7319 1
+ 7318 1
s 11124
= 11123 11125
spec 11 5701 2446
spec 11126 801 11127
refl 11102
law 11129
subst 11122 11102 11121 11128 11130
= 11118 193
* 11116 1
+ 249 266
= 11133 11134
+ 241 5
* 11136 1
* 241 1
+ 11138 59
= 11137 11139
all 11140
spec 80 261 2446
spec 11141 168 11142
spec 11135 457 11143
refl 11115
law 11145
subst 11132 11114 11120 11144 11146
subst 11119 11121 11102 11131 11147
s 4400
= 6385 11149
+ 261 17
s 11151
= 1 11116
addS 261 17
law 11154
refl 11113
law 11156
subst 11153 11113 11152 11155 11157
= 241 193
+ 238 112
= 1 11160
refl 11151
law 11162
subst 11161 11151 127 2446 11163
refl 238
law 11165
subst 11159 127 11151 11164 11166
subst 8560 11152 11113 11158 11167
refl 6356
law 11169
subst 11150 238 11113 11168 11170
subst 11112 11115 11102 11148 11171
subst 11111 6356 11102 11172 11170
refl 11104
law 11174
subst 11110 11102 6356 11173 11175
+ 11084 11095
s 11177
+ 11086 11098
s 11179
= 11180 193
= 1 11106
* 11105 1
* 7319 1
* 6269 1
+ 11184 11185
= 11183 11186
+ 11055 5
* 11188 1
* 11055 1
+ 11190 59
= 11189 11191
all 11192
spec 80 5702 2446
spec 11193 801 11194
spec 11187 11075 11195
refl 11103
law 11197
subst 11182 11103 11177 11196 11198
refl 11178
law 11200
subst 11181 11177 11103 11199 11201
addS 11084 11095
law 11203
subst 11101 11178 11104 11202 11204
subst 11101 11104 11080 11176 11205
+ 11086 193
= 11093 11207
= 1 11098
= 11098 1
* 168 4958
* 457 11074
* 11211 11212
* 494 11066
* 1 11214
= 11215 11091
* 261 11065
= 1 11217
= 11217 1
* 261 377
* 238 5420
= 11221 249
refl 11220
law 11223
subst 11222 377 457 2446 11224
+ 10730 9015
+ 3412 11226
+ 5 11227
= 1 11221
= 11221 1
+ 5 3412
* 9182 11231
* 8531 9021
= 11233 1
+ 11231 11226
+ 9021 1
+ 17 10433
= 11236 11237
spec 8289 3412 8290
spec 11238 11226 11239
* 51 11231
* 112 11231
+ 11241 11242
* 51 9021
* 127 9021
+ 11244 11245
= 11246 1
+ 11231 11242
+ 9021 11245
= 11249 11236
= 11245 1
+ 9015 10730
+ 1 9038
= 10401 11253
spec 15 9015 2446
spec 11254 10730 11255
* 112 3412
+ 148 11257
* 127 3414
+ 146 11259
= 11260 1
+ 9015 11257
+ 9038 11259
= 11263 10401
= 11259 1
* 5 657
* 17 2539
= 11267 70
refl 11266
law 11269
subst 11268 657 3414 9435 11270
* 9015 17
* 9038 1
* 17 2604
= 11273 11274
spec 3438 112 3439
spec 11275 17 11276
* 148 17
* 146 112
= 11279 3446
refl 11278
law 11281
subst 11280 148 9015 9770 11282
= 1 11279
* 146 1
* 127 70
= 11285 11286
spec 9745 5 9746
spec 11287 17 11288
subst 11284 11278 11257 11289 11282
subst 11265 11278 11272 11283 11290
subst 11265 11272 11266 11277 11291
subst 11265 11266 10730 11271 11292
refl 11262
law 11294
subst 11264 11257 10730 11293 11295
+ 1 11259
= 11260 11297
refl 11258
law 11299
subst 11298 148 9015 9770 11300
subst 11261 11262 11252 11296 11301
* 127 25
+ 146 2604
= 11303 11304
* 240 8
+ 3442 8547
= 11306 11307
all 11308
spec 74 112 2446
spec 11309 5 11310
spec 11305 3412 11311
subst 11251 11258 11252 11302 11312
subst 11251 11252 11226 11256 11313
refl 11248
law 11315
subst 11250 11242 11226 11314 11316
+ 1 11245
= 11246 11318
= 11244 1
* 51 3412
+ 358 11321
+ 5596 9815
= 11323 1
+ 5 11321
+ 17 9815
= 11326 25
spec 56 3412 2446
refl 11325
law 11329
subst 11327 11321 3412 11328 11330
+ 1 9815
= 11323 11332
refl 11322
law 11334
subst 11333 358 5 9829 11335
subst 11324 11325 11231 11331 11336
spec 9836 3412 9842
subst 11320 11322 11231 11337 11338
refl 11243
law 11340
subst 11319 11241 11231 11339 11341
subst 11247 11248 11235 11317 11342
spec 9937 11231 9938
subst 11234 11243 11235 11343 11344
subst 11234 11235 11228 11240 11345
* 9182 377
* 8531 5420
= 11348 9935
= 5420 1
* 10950 5
* 9182 17
= 11352 1
+ 358 69
+ 5596 657
= 11355 1
+ 5 69
+ 17 657
= 11358 25
refl 11357
law 11360
subst 11359 69 3412 3471 11361
= 11355 10755
refl 11354
law 11364
subst 11363 358 5 9829 11365
subst 11356 11357 11231 11362 11366
= 9916 9919
spec 8553 17 8554
spec 11368 5 11369
subst 11353 11354 11231 11367 11370
= 5420 10369
= 261 1
spec 6815 51 6816
= 1 9389
= 9389 1
= 9394 193
add0 17
law 11378
refl 10974
law 11380
subst 11377 10973 17 11379 11381
addS 17 0
law 11383
subst 11376 10974 168 11382 11384
refl 10968
law 11386
subst 11375 10968 168 11385 11387
subst 11373 10968 10950 11374 11388
refl 377
law 11390
subst 11372 168 10950 11389 11391
subst 11350 11351 11231 11371 11392
refl 11347
law 11394
subst 11349 377 11231 11393 11395
* 1 5420
= 11221 11397
subst 11398 261 9182 9407 11224
subst 11230 11347 11232 11396 11399
subst 11230 11232 11228 11346 11400
subst 11229 11220 11228 11401 11224
+ 5 9015
* 10950 11403
+ 17 9038
* 9182 11405
= 11406 1
+ 3412 10730
+ 11403 11408
+ 3414 10829
+ 11405 11410
= 11411 1
+ 9015 11408
+ 5 11413
+ 9038 11410
+ 17 11415
= 11416 25
= 11415 1
+ 3412 11252
+ 9038 10829
+ 3414 11420
= 11421 10433
refl 11419
law 11423
subst 11422 11252 11226 11256 11424
+ 9038 10433
+ 3414 10401
= 11426 11427
+ 9153 8
+ 9153 1
+ 5 11430
= 11429 11431
all 11432
spec 34 9015 2446
spec 11433 3412 11434
spec 11428 10730 11435
subst 11418 11419 11227 11425 11436
refl 11414
law 11438
subst 11417 11413 11227 11437 11439
+ 11405 1
+ 17 10401
= 11441 11442
spec 8289 9015 8290
spec 11443 11408 11444
subst 11412 11414 11228 11440 11445
* 51 11403
* 17 11403
+ 11447 11448
* 51 11405
* 112 11405
+ 11450 11451
= 11452 1
+ 11403 11448
+ 11405 11451
= 11455 11441
= 11451 1
+ 69 10865
* 112 9038
+ 657 11459
= 11460 1
+ 3412 10865
+ 3414 11459
= 11463 10433
= 11459 1
* 3412 112
spec 3480 112 3481
* 657 127
= 11468 8881
refl 10875
law 11470
subst 11469 69 3412 3471 11471
= 1 11468
spec 10773 112 10774
subst 11473 10875 10865 11474 11471
subst 11465 10875 11466 11472 11475
subst 11465 11466 10730 11467 11476
refl 11462
law 11478
subst 11464 10865 10730 11477 11479
+ 1 11459
= 11460 11481
refl 11458
law 11483
subst 11482 69 3412 3471 11484
subst 11461 11462 11408 11480 11485
* 112 25
+ 657 601
= 11487 11488
spec 9241 5 9242
spec 11489 9015 11490
subst 11457 11458 11408 11486 11491
refl 11454
law 11493
subst 11456 11448 11408 11492 11494
+ 1 11451
= 11452 11496
= 11450 1
+ 358 10534
* 51 9038
+ 5596 11500
= 11501 1
+ 5 10534
+ 17 11500
= 11504 25
spec 56 9015 2446
refl 11503
law 11507
subst 11505 10534 9015 11506 11508
+ 1 11500
= 11501 11510
refl 11499
law 11512
subst 11511 358 5 9829 11513
subst 11502 11503 11403 11509 11514
spec 9836 9015 9842
subst 11498 11499 11403 11515 11516
refl 11449
law 11518
subst 11497 11447 11403 11517 11519
subst 11453 11454 11409 11495 11520
spec 11368 11403 11369
subst 11407 11449 11409 11521 11522
subst 11407 11409 11228 11446 11523
* 10950 4958
* 9182 11065
= 11526 9916
= 11065 1
* 9182 5
* 8531 17
= 11530 1
+ 358 148
+ 5596 146
= 11533 1
+ 5 148
+ 17 146
= 11536 25
refl 11535
law 11538
subst 11537 148 9015 9770 11539
+ 1 146
= 11533 11541
refl 11532
law 11543
subst 11542 358 5 9829 11544
subst 11534 11535 11403 11540 11545
spec 9937 5 9938
subst 11531 11532 11403 11546 11547
= 11065 10369
refl 4958
law 11550
subst 11549 261 9182 9407 11551
subst 11528 11529 11403 11548 11552
refl 11525
law 11554
subst 11527 4958 11403 11553 11555
* 1 11065
= 11217 11557
refl 11211
law 11559
subst 11558 168 10950 11389 11560
subst 11219 11525 11404 11556 11561
subst 11219 11404 11228 11524 11562
subst 11219 11228 11220 11402 11563
subst 11219 11220 5701 11225 11564
subst 11218 11211 5701 11565 11560
* 7318 1
= 11567 11091
= 1 11214
= 11214 1
* 457 261
* 11571 5701
* 494 238
* 11573 7318
* 1 7318
= 11574 11575
spec 4414 261 4415
refl 11572
law 11578
subst 11576 11571 5701 11577 11579
= 1 11574
* 11573 1
* 494 249
= 11582 11583
spec 4445 261 4446
spec 11584 5701 11585
subst 11581 11572 11212 11586 11579
subst 11570 11572 11039 11580 11587
refl 11212
law 11589
subst 11569 11212 11039 11588 11590
refl 11040
law 11592
subst 11568 11039 11212 11591 11593
subst 11216 5701 11211 11566 11594
* 11065 1
* 6269 11596
* 11217 3394
= 11597 11598
* 6315 59
* 902 1
* 246 11601
= 11600 11602
all 11603
* 241 17
* 11605 59
* 502 70
= 11606 11607
all 11608
all 11609
spec 663 168 2446
spec 11610 457 11611
spec 11604 4958 11612
spec 11599 11074 11613
subst 11210 11213 11040 11595 11614
refl 11095
law 11616
subst 11209 11095 11040 11615 11617
refl 11089
law 11619
subst 11208 11040 11095 11618 11620
subst 11094 11097 11080 11206 11621
+ 11086 1
= 11087 11623
refl 11085
law 11625
subst 11624 11038 11041 2446 11626
subst 11088 11089 11080 11622 11627
+ 11067 1
* 7319 11629
+ 11086 11184
= 11630 11631
* 11055 8
+ 11056 11190
= 11633 11634
all 11635
spec 74 5702 2446
spec 11636 11075 11637
spec 11632 1 11638
subst 11083 11085 11080 11628 11639
mp 11081 11082 11640
intro 11641
mp 11073 11077 11642
intro 11643
mp 11064 2446 11644
intro 11645
gen 11646
mp 11044 11053 11647
intro 11648
dne 11649
mp 11037 2446 11650
intro 11651
gen 11652
mp 10933 11028 11653
intro 11654
dne 11655
mp 10930 2446 11656
intro 11657
gen 11658
mp 233 2446 11659
intro 11660
dne 11661
intro 11662
intro 11663
intro 11664
intro 11665
gen 11666
gen 11667
gen 11668
gen 11669
mp 705 10920 11670
intro 11671
* 2539 69
= 11673 1
* 112 83
* 112 69
* 127 11676
= 11677 1
* 112 9343
* 146 148
= 1 11680
spec 11287 70 11288
refl 659
law 11683
subst 11681 659 11679 11682 11684
= 11677 2604
= 11676 1
* 17 148
= 1 11688
= 11688 1
= 11688 70
refl 9343
law 11692
subst 11691 70 10369 10486 11693
subst 11690 10863 10726 10884 11694
subst 11689 9343 10726 11695 11693
* 17 64
= 11257 1
* 1 69
= 11266 59
refl 11699
law 11701
subst 11700 69 3412 3471 11702
* 10369 5
spec 10480 5 10481
* 70 5
= 11278 10369
refl 11706
law 11708
subst 11707 70 10369 10486 11709
= 1 11278
spec 3437 5 10491
subst 11711 11706 11697 11712 11709
subst 11698 11706 11704 11710 11713
subst 11698 11704 11699 11705 11714
subst 11698 11699 10726 11703 11715
= 11676 601
refl 83
law 11718
subst 11717 59 64 10461 11719
subst 11687 11697 10726 11716 11720
subst 11687 10726 9343 11696 11721
refl 11675
law 11723
subst 11686 83 9343 11722 11724
subst 11678 11679 659 11685 11725
spec 9744 59 9747
subst 11674 11675 659 11726 11727
gen 11728
gen 11729
gen 11730
gen 11731
mp 664 11672 11732
intro 11733
spec 646 1 2446
mp 592 11735 2446
* 17 10366
s 11737
= 529 11738
imp 11739 89
all 11740
imp 11741 89
s 59
* 6 11743
= 11744 650
spec 11740 11743 2446
s 64
* 193 11747
* 1 1
* 1 11749
s 11750
= 11748 11751
subst 2541 5 193 2446 2602
* 6 5
s 11754
* 5947 11755
= 11756 1
+ 11749 11750
+ 11749 11758
+ 11749 11759
+ 1 11760
+ 1 11761
+ 1 11762
+ 51 11763
+ 51 11764
* 193 193
* 193 11766
s 11767
* 6 6
* 6 11769
s 11770
= 1 11771
= 11771 1
+ 11764 51
+ 648 649
+ 648 11775
+ 648 11776
+ 5 11777
+ 5 11778
+ 5 11779
+ 51 11780
+ 11781 51
= 11782 1
+ 11763 51
+ 51 11784
+ 11780 51
+ 51 11786
= 11787 428
= 11786 1
+ 51 11762
+ 1 11790
spec 9872 11762 9874
+ 11762 51
+ 1 11793
+ 11779 51
+ 5 11795
= 11796 8
= 11795 1
+ 51 11761
+ 1 11799
spec 9872 11761 9874
+ 11761 51
+ 1 11802
+ 11778 51
+ 5 11804
= 11805 8
= 11804 1
+ 51 11760
+ 1 11808
spec 9872 11760 9874
+ 11760 51
+ 1 11811
+ 11777 51
+ 5 11813
= 11814 8
= 11813 1
+ 51 11759
+ 11749 11817
+ 648 428
+ 648 1
+ 51 11820
= 11819 11821
+ 10366 8
+ 10366 1
+ 5 11824
= 11823 11825
all 11826
spec 34 11749 2446
spec 11827 51 11828
spec 11822 11759 11829
+ 11759 51
+ 11749 11831
+ 11776 51
+ 648 11833
= 11834 11820
= 11833 1
+ 51 11758
+ 11749 11837
spec 11822 11758 11829
+ 11758 51
+ 11749 11840
+ 11775 51
+ 648 11842
= 11843 11820
= 11842 1
+ 51 11750
+ 11749 11846
spec 11822 11750 11829
+ 11750 51
+ 11749 11849
+ 649 51
+ 648 11851
= 11852 11820
+ 649 1
+ 1 649
= 11854 11855
spec 15 11750 2446
spec 11856 51 11857
refl 11850
law 11859
subst 11853 11849 11846 11858 11860
+ 11775 1
+ 648 11854
= 11862 11863
+ 10366 5
+ 11865 1
= 11866 11823
all 11867
spec 23 11749 2446
spec 11868 11750 11869
spec 11864 51 11870
subst 11845 11850 11847 11861 11871
subst 11845 11847 11837 11848 11872
refl 11841
law 11874
subst 11844 11840 11837 11873 11875
+ 11776 1
+ 648 11862
= 11877 11878
spec 11868 11758 11869
spec 11879 51 11880
subst 11836 11841 11838 11876 11881
subst 11836 11838 11817 11839 11882
refl 11832
law 11884
subst 11835 11831 11817 11883 11885
+ 11777 1
+ 648 11877
= 11887 11888
spec 11868 11759 11869
spec 11889 51 11890
subst 11816 11832 11818 11886 11891
subst 11816 11818 11808 11830 11892
refl 11812
law 11894
subst 11815 11811 11808 11893 11895
+ 11778 1
+ 5 11887
= 11897 11898
spec 22 11760 8331
spec 11899 51 11900
subst 11807 11812 11809 11896 11901
subst 11807 11809 11799 11810 11902
refl 11803
law 11904
subst 11806 11802 11799 11903 11905
+ 11779 1
+ 5 11897
= 11907 11908
spec 22 11761 8331
spec 11909 51 11910
subst 11798 11803 11800 11906 11911
subst 11798 11800 11790 11801 11912
refl 11794
law 11914
subst 11797 11793 11790 11913 11915
+ 11780 1
+ 5 11907
= 11917 11918
spec 22 11762 8331
spec 11919 51 11920
subst 11789 11794 11791 11916 11921
subst 11789 11791 11764 11792 11922
refl 11785
law 11924
subst 11788 11784 11764 11923 11925
+ 11781 1
+ 51 11917
= 11927 11928
spec 10416 11763 10417
spec 11929 51 11930
subst 11783 11785 11765 11926 11931
s 11764
= 1 11782
+ 11764 0
s 11935
+ 11781 0
s 11937
= 11938 193
add0 11764
law 11940
refl 11936
law 11942
subst 11939 11935 11764 11941 11943
addS 11764 0
law 11945
subst 11783 11936 11933 11944 11946
refl 11774
law 11948
subst 11934 11774 11933 11947 11949
= 11771 193
= 11770 1
+ 1 11749
+ 1 11953
+ 51 11954
* 428 11955
+ 5 648
+ 5 11957
+ 51 11958
* 2454 11959
= 11960 1
+ 1 11759
+ 11955 11962
+ 5 11776
+ 11959 11964
= 11965 1
+ 11954 11962
+ 51 11967
+ 11958 11964
+ 51 11969
= 11970 428
= 11969 1
+ 11953 11962
+ 1 11973
+ 11957 11964
+ 5 11975
= 11976 8
= 11975 1
+ 11749 11962
+ 1 11979
+ 648 11964
+ 5 11981
= 11982 8
+ 648 8
+ 5 11820
= 11984 11985
spec 11827 1 11828
spec 11986 11759 11987
refl 11980
law 11989
subst 11983 11979 11761 11988 11990
+ 11957 1
= 11992 11985
spec 22 11749 8331
spec 11993 11962 11994
subst 11978 11980 11762 11991 11995
refl 11974
law 11997
subst 11977 11973 11762 11996 11998
+ 11958 1
+ 5 11992
= 12000 12001
spec 22 11953 8331
spec 12002 11962 12003
subst 11972 11974 11763 11999 12004
refl 11968
law 12006
subst 11971 11967 11763 12005 12007
+ 11959 1
+ 51 12000
= 12009 12010
spec 10416 11954 10417
spec 12011 11962 12012
subst 11966 11968 11764 12008 12013
* 51 11955
* 1 11955
+ 12015 12016
* 51 11959
* 5 11959
+ 12018 12019
= 12020 1
+ 11955 12016
+ 11959 12019
= 12023 12009
= 12019 1
* 1 11954
+ 52 12026
* 5 11958
+ 8382 12028
= 12029 1
+ 1 12026
+ 5 12028
= 12032 8
= 12028 1
* 1 11953
+ 11749 12035
* 5 11957
+ 648 12037
= 12038 11820
* 5 8
+ 648 59
= 12040 12041
spec 73 1 8436
spec 12042 11749 12043
refl 12036
law 12045
subst 12039 12035 11758 12044 12046
spec 12042 11953 12043
subst 12034 12036 11759 12047 12048
refl 12031
law 12050
subst 12033 12026 11759 12049 12051
+ 1 12028
= 12029 12053
refl 12027
law 12055
subst 12054 52 1 8444 12056
subst 12030 12031 11962 12052 12057
spec 8451 11954 8452
subst 12025 12027 11962 12058 12059
refl 12022
law 12061
subst 12024 12016 11962 12060 12062
+ 1 12019
= 12020 12064
= 12018 1
* 51 11954
+ 10531 12067
* 51 11958
+ 10531 12069
= 12070 1
+ 51 12067
+ 51 12069
= 12073 428
= 12069 1
* 51 11953
+ 55 12076
* 51 11957
+ 358 12078
= 12079 1
+ 1 12076
+ 5 12078
= 12082 8
= 12078 1
* 51 11749
+ 55 12085
* 51 648
+ 358 12087
= 12088 1
+ 1 12085
+ 5 12087
= 12091 8
spec 56 11749 2446
refl 12090
law 12094
subst 12092 12085 11749 12093 12095
+ 1 12087
= 12088 12097
refl 12086
law 12099
subst 12098 55 1 8946 12100
subst 12089 12090 11953 12096 12101
spec 9840 1 9841
spec 9839 11749 12103
subst 12084 12086 11953 12102 12104
refl 12081
law 12106
subst 12083 12076 11953 12105 12107
+ 1 12078
= 12079 12109
refl 12077
law 12111
subst 12110 55 1 8946 12112
subst 12080 12081 11954 12108 12113
spec 9839 11953 12103
subst 12075 12077 11954 12114 12115
refl 12072
law 12117
subst 12074 12067 11954 12116 12118
+ 1 12069
= 12070 12120
refl 12068
law 12122
subst 12121 10531 51 10546 12123
subst 12071 12072 11955 12119 12124
spec 10553 11954 10554
subst 12066 12068 11955 12125 12126
refl 12017
law 12128
subst 12065 12015 11955 12127 12129
subst 12021 12022 11963 12063 12130
spec 8553 1 8554
spec 8552 11955 12132
subst 11961 12017 11963 12131 12133
subst 11961 11963 11764 12014 12134
* 428 11766
* 2454 11769
= 12137 8550
= 11769 1
* 428 428
* 2454 2454
= 12141 1
+ 428 11953
spec 10415 11953 10994
* 1 428
+ 10551 12145
* 51 2454
* 5 2454
+ 12147 12148
= 12149 1
+ 428 12145
+ 2454 12148
= 12152 10414
= 12148 1
+ 52 11749
+ 8382 648
+ 1 648
= 12156 12157
refl 12155
law 12159
subst 12158 52 1 8444 12160
spec 8451 1 8452
subst 12154 12155 11953 12161 12162
refl 12151
law 12164
subst 12153 12145 11953 12163 12165
+ 1 12148
= 12149 12167
= 12147 1
+ 10531 358
= 12170 1
+ 51 55
+ 51 358
= 12173 428
refl 12172
law 12175
subst 12174 55 1 8946 12176
+ 1 358
= 12170 12178
refl 10552
law 12180
subst 12179 10531 51 10546 12181
subst 12171 12172 428 12177 12182
spec 10553 1 10554
subst 12169 10552 428 12183 12184
refl 12146
law 12186
subst 12168 10551 428 12185 12187
subst 12150 12151 12143 12166 12188
spec 8552 428 12132
subst 12142 12146 12143 12189 12190
subst 12142 12143 11955 12144 12191
* 428 193
* 2454 6
= 12194 8550
refl 12193
law 12196
subst 12195 193 428 11017 12197
* 1 6
= 11769 12199
refl 11766
law 12201
subst 12200 193 428 11017 12202
subst 12139 12193 12140 12198 12203
subst 12139 12140 11955 12192 12204
refl 12136
law 12206
subst 12138 11766 11955 12205 12207
* 1 11769
= 11770 12209
refl 11767
law 12211
subst 12210 193 428 11017 12212
subst 11952 12136 11956 12208 12213
subst 11952 11956 11764 12135 12214
refl 11768
law 12216
subst 11951 11767 11764 12215 12217
subst 11773 11933 11774 11950 12218
subst 11773 11774 11765 11932 12219
subst 11772 11768 11765 12220 12217
+ 51 428
+ 51 11953
* 12222 12223
+ 51 2454
+ 51 11957
* 12225 12226
= 12227 1
+ 1 11962
+ 51 12229
+ 12223 12230
+ 5 11964
+ 51 12232
+ 12226 12233
= 12234 1
+ 11953 12230
+ 51 12236
+ 11957 12233
+ 51 12238
= 12239 428
= 12238 1
+ 11749 12230
+ 1 12242
+ 648 12233
+ 5 12244
= 12245 8
= 12244 1
+ 11749 12229
+ 51 12248
+ 648 12232
+ 51 12250
= 12251 428
= 12250 1
spec 11986 11962 11987
subst 12253 11980 11762 11991 12254
refl 12249
law 12256
subst 12252 12248 11762 12255 12257
spec 11822 12229 11829
subst 12247 12249 11790 12258 12259
refl 12243
law 12261
subst 12246 12242 11790 12260 12262
spec 11993 12230 11994
subst 12241 12243 11791 12263 12264
subst 12241 11791 11764 11792 12265
refl 12237
law 12267
subst 12240 12236 11764 12266 12268
+ 12226 1
+ 51 11992
= 12270 12271
spec 10416 11953 10417
spec 12272 12230 12273
subst 12235 12237 11765 12269 12274
* 51 12223
* 428 12223
+ 12276 12277
* 51 12226
* 2454 12226
+ 12279 12280
= 12281 1
+ 12223 12277
+ 12226 12280
= 12284 12270
= 12280 1
+ 1 11758
+ 12223 12287
+ 5 11775
+ 12226 12289
= 12290 1
+ 11953 12287
+ 51 12292
+ 11957 12289
+ 51 12294
= 12295 428
= 12294 1
+ 11749 12287
+ 1 12298
+ 648 12289
+ 5 12300
= 12301 8
spec 11986 11758 11987
refl 12299
law 12304
subst 12302 12298 11962 12303 12305
spec 11993 12287 11994
subst 12297 12299 12229 12306 12307
refl 12293
law 12309
subst 12296 12292 12229 12308 12310
spec 12272 12287 12273
subst 12291 12293 12230 12311 12312
* 1 12223
+ 12276 12314
* 5 12226
+ 12279 12316
= 12317 1
+ 12223 12314
+ 12226 12316
= 12320 12270
= 12316 1
+ 52 12035
+ 8382 12037
= 12324 1
+ 1 12035
+ 5 12037
= 12327 8
refl 12326
law 12329
subst 12328 12035 11758 12044 12330
+ 1 12037
= 12324 12332
refl 12323
law 12334
subst 12333 52 1 8444 12335
subst 12325 12326 12287 12331 12336
spec 8451 11953 8452
subst 12322 12323 12287 12337 12338
refl 12319
law 12340
subst 12321 12314 12287 12339 12341
+ 1 12316
= 12317 12343
= 12279 1
+ 10531 12076
+ 10531 12078
= 12347 1
+ 51 12076
+ 51 12078
= 12350 428
refl 12349
law 12352
subst 12351 12076 11953 12105 12353
= 12347 12109
refl 12346
law 12356
subst 12355 10531 51 10546 12357
subst 12348 12349 12223 12354 12358
spec 10553 11953 10554
subst 12345 12346 12223 12359 12360
refl 12315
law 12362
subst 12344 12276 12223 12361 12363
subst 12318 12319 12288 12342 12364
spec 8552 12223 12132
subst 12286 12315 12288 12365 12366
subst 12286 12288 12230 12313 12367
refl 12283
law 12369
subst 12285 12277 12230 12368 12370
+ 1 12280
= 12281 12372
refl 12278
law 12374
subst 12373 12276 12223 12361 12375
subst 12282 12283 12231 12371 12376
* 12225 1
+ 55 8550
= 12378 12379
spec 8553 428 8554
spec 12380 12223 12381
subst 12228 12278 12231 12377 12382
subst 12228 12231 11765 12275 12383
* 193 1
s 12385
* 12222 12386
* 12225 11755
= 12388 12378
= 11755 1
+ 11953 51
+ 11957 51
= 12392 1
+ 51 11749
+ 1 12394
spec 9872 11749 9874
+ 11749 51
+ 1 12397
+ 648 51
+ 5 12399
= 12400 8
= 11820 12157
spec 15 11749 2446
spec 12402 51 12403
refl 12398
law 12405
subst 12401 12397 12394 12404 12406
spec 11993 51 11994
subst 12393 12398 12395 12407 12408
subst 12393 12395 12223 12396 12409
s 11953
= 1 12392
+ 11953 0
s 12413
+ 11957 0
s 12415
= 12416 193
add0 11953
law 12418
refl 12414
law 12420
subst 12417 12413 11953 12419 12421
addS 11953 0
law 12423
subst 12393 12414 12411 12422 12424
refl 12391
law 12426
subst 12412 12391 12411 12425 12427
= 11755 193
= 11754 1
* 428 1
* 2454 5
= 12432 1
+ 55 11749
+ 358 648
= 12435 12157
refl 12434
law 12437
subst 12436 55 1 8946 12438
spec 8552 1 12132
subst 12433 12434 11953 12439 12440
= 11754 64
refl 12385
law 12443
subst 12442 193 428 11017 12444
subst 12430 12431 11953 12441 12445
refl 12386
law 12447
subst 12429 12385 11953 12446 12448
subst 12390 12411 12391 12428 12449
subst 12390 12391 12223 12410 12450
refl 12387
law 12452
subst 12389 12386 12223 12451 12453
* 1 11755
= 11756 12455
s 193
= 5947 1
+ 428 51
+ 2454 51
= 12460 1
+ 51 10998
+ 51 10966
= 12463 428
refl 12462
law 12465
subst 12464 10998 428 11000 12466
spec 10415 51 10994
subst 12461 12462 12222 12467 12468
s 428
= 1 12460
+ 428 0
s 12472
+ 2454 0
s 12474
= 12475 193
add0 428
law 12477
refl 12473
law 12479
subst 12476 12472 428 12478 12480
addS 428 0
law 12482
subst 12461 12473 12470 12481 12483
refl 12459
law 12485
subst 12471 12459 12470 12484 12486
= 5947 193
refl 12457
law 12489
subst 12488 193 428 11017 12490
subst 12458 12470 12459 12487 12491
subst 12458 12459 12222 12469 12492
* 12457 12386
refl 12494
law 12495
subst 12456 12457 12222 12493 12496
subst 11757 12387 12224 12454 12497
subst 11757 12224 11765 12384 12498
subst 11757 11765 11768 12221 12499
subst 11752 193 5 11753 12500
mp 11745 11746 12501
intro 12502
mp 11742 2446 12503
intro 12504
gen 12505
mp 196 11736 12506
intro 12507
dne 12508
intro 12509
gen 12510
mp 656 11734 12511
intro 12512
spec 198 1 2446
spec 3325 1 3326
mp 592 12515 2446
subst 2606 1 0 2446 2749
mp 3323 12516 12517
intro 12518
mp 192 12514 12519
intro 12520
gen 12521
mp 647 12513 12522
intro 12523
= 8 261
imp 12525 89
all 12526
imp 12527 89
imp 12528 631
imp 592 12529
all 12530
imp 12531 635
imp 12532 89
imp 12533 89
imp 592 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 643 12539
all 12540
imp 216 89
all 12542
imp 12543 89
imp 12544 631
imp 592 12545
all 12546
imp 12547 200
imp 12548 89
imp 12549 89
imp 592 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
ind 643
= 59 168
imp 12557 89
all 12558
imp 12559 89
imp 12544 12560
imp 592 12561
all 12562
imp 102 89
imp 12563 12564
imp 12565 89
imp 12566 89
imp 432 12567
imp 12568 89
spec 12553 193 2446
mp 432 2446 10935
= 428 0
imp 12572 89
all 12573
imp 12574 89
spec 181 0 2446
imp 108 592
imp 588 12577
all 12578
spec 125 51 2446
spec 12579 1 12580
spec 12578 0 12581
mp 592 12582 2446
mp 12544 12583 2446
mp 12575 12576 12584
intro 12585
dne 12586
intro 12587
intro 12588
gen 12589
mp 12563 2446 12590
mp 102 12591 7687
intro 12592
mp 12566 12571 12593
intro 12594
mp 12569 12570 12595
intro 12596
mp 12555 12556 12597
= 8 238
imp 12599 89
all 12600
imp 12601 89
imp 12602 631
imp 592 12603
all 12604
imp 848 89
imp 12605 12606
imp 12607 89
imp 12608 89
imp 592 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
* 5 168
= 428 12615
imp 12616 89
all 12617
imp 12618 89
* 17 261
= 59 12620
imp 12621 89
all 12622
imp 12623 89
imp 12528 12624
imp 592 12625
all 12626
= 113 12615
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 12627 12632
imp 12633 89
imp 12634 89
imp 12619 12635
imp 12636 89
spec 12612 12199 2446
= 428 168
imp 12639 89
all 12640
imp 12641 89
spec 599 1 2446
spec 598 6 12643
mp 592 12644 2446
spec 432 5 2446
mp 12642 12645 12646
mp 12619 2446 12647
= 1 168
imp 12649 89
= 70 112
imp 12651 89
all 12652
imp 12653 89
= 70 148
imp 12655 89
all 12656
imp 12657 89
imp 12654 12658
spec 612 1 2446
spec 611 5 12660
spec 12659 168 12661
imp 672 720
imp 592 12663
spec 12664 1 2446
mp 592 12665 2446
spec 614 17 10248
spec 209 168 10246
mp 12528 12668 2446
mp 12650 12669 2446
mp 278 12667 12670
mp 627 12666 12671
mp 631 12662 12672
mp 12624 2446 12673
intro 12674
= 64 12615
spec 12622 5 2446
= 10369 12620
subst 2606 1 168 2446 2749
* 1 261
= 266 12680
spec 66 168 2446
spec 12681 5 12682
subst 12678 168 1 12679 12683
mp 12676 12677 12684
intro 12685
mp 12624 2446 12686
intro 12687
mp 12650 12675 12688
intro 12689
dne 12690
intro 12691
intro 12692
gen 12693
mp 12627 2446 12694
= 8 12615
imp 12696 89
all 12697
imp 12698 89
spec 6808 1 6809
spec 7856 12199 12700
mp 121 12701 2446
spec 622 1 2446
spec 621 6 12703
mp 12642 12704 12646
mp 12699 12702 12705
mp 12631 12695 12706
intro 12707
mp 12634 12648 12708
intro 12709
mp 12637 12638 12710
intro 12711
intro 12712
mp 121 2446 2446
intro 12714
intro 12715
mp 636 2446 12716
intro 12717
dne 12718
mp 121 12713 12719
intro 12720
mp 634 2446 2446
intro 12722
intro 12723
mp 636 2446 12724
intro 12725
dne 12726
mp 634 12721 12727
intro 12728
mp 637 2446 2446
intro 12730
intro 12731
mp 639 2446 12732
intro 12733
dne 12734
mp 637 12729 12735
intro 12736
mp 639 2446 6982
intro 12738
dne 12739
mp 592 12737 12740
intro 12741
mp 640 12742 2446
mp 12614 2446 12743
intro 12744
gen 12745
mp 642 2446 12746
intro 12747
dne 12748
intro 12749
gen 12750
mp 12541 12598 12751
gen 12752
mp 645 12524 12753
intro 12754
+ 8385 1
= 12756 69
imp 12757 89
all 12758
imp 12759 89
= 25 8385
imp 12761 89
all 12762
imp 12763 89
= 113 9227
imp 12765 89
all 12766
imp 12767 89
+ 9227 1
= 12769 5
imp 12770 89
all 12771
imp 12772 89
imp 12773 121
imp 12768 12774
spec 7857 8382 7858
spec 12775 59 12776
= 5 8382
imp 2566 121
spec 110 5 2446
spec 12779 8382 12780
= 1 8385
refl 8382
law 12783
subst 12782 8382 5 8408 12784
mp 12778 12781 12785
mp 12764 12777 12786
= 12769 148
imp 12788 89
all 12789
imp 12790 89
imp 592 12791
imp 10059 12792
= 147 9238
imp 12794 89
all 12795
imp 12796 89
imp 108 12797
imp 7907 12798
all 12799
= 1791 112
imp 12801 89
all 12802
imp 12803 89
+ 3417 1
= 12805 148
imp 12806 89
all 12807
imp 12808 89
imp 108 12809
imp 12804 12810
all 12811
all 12812
spec 157 5 2446
spec 12813 5 12814
spec 12800 51 12815
spec 12793 1 12816
mp 7013 12817 7015
mp 592 12818 2446
mp 12760 12787 12819
intro 12820
gen 12821
gen 12822
mp 623 12755 12823
intro 12824
+ 10968 1
= 12826 10966
imp 12827 89
all 12828
imp 12829 89
= 9105 18
imp 12831 89
all 12832
imp 12833 89
imp 12834 3089
all 12835
spec 166 5 2446
spec 12836 1 12837
spec 164 51 12838
= 169 10966
imp 12840 89
all 12841
imp 12842 89
= 12826 168
imp 12844 89
all 12845
imp 12846 89
+ 9389 1
= 12848 261
imp 12849 89
all 12850
imp 12851 89
= 12848 5
imp 12853 89
all 12854
imp 12855 89
imp 5687 12856
imp 12852 12857
+ 8561 1
= 12859 17
imp 12860 89
all 12861
imp 12862 89
= 12859 5
imp 12864 89
all 12865
imp 12866 89
imp 108 12867
imp 12863 12868
all 12869
spec 125 10966 2446
spec 12870 6 12871
spec 12858 10998 12872
= 10966 6
imp 10970 12856
spec 110 10966 2446
spec 12875 6 12876
refl 6
law 12878
subst 12649 6 2454 10987 12879
subst 10970 2454 6 12880 10967
mp 12874 12877 12881
mp 12847 12873 12882
= 7 10966
imp 12884 89
all 12885
imp 12886 89
= 400 168
imp 12888 89
all 12889
imp 12890 89
imp 186 5687
imp 12891 12892
spec 7076 193 7077
spec 12893 10998 12894
mp 173 12895 2446
= 193 10998
imp 10997 186
spec 110 193 2446
spec 12898 10998 12899
subst 11001 10998 428 11000 11015
subst 10997 428 10998 12901 11017
mp 12897 12900 12902
mp 12887 12896 12903
mp 12843 12883 12904
mp 12830 12839 12905
intro 12906
gen 12907
gen 12908
mp 616 12825 12909
intro 12910
= 2604 657
imp 12912 89
all 12913
imp 12914 89
* 112 64
= 12916 69
spec 12913 64 2446
* 127 3412
= 12919 1
* 601 5
* 9238 17
= 12922 10369
refl 12921
law 12924
subst 12923 601 17 2446 12925
= 1 12922
spec 9745 1 9746
spec 9273 5 12928
subst 12927 12921 12916 12929 12925
subst 12920 12921 69 12926 12930
mp 12917 12918 12931
intro 12932
mp 12915 2446 12933
intro 12934
gen 12935
mp 604 2446 12936
intro 12937
dne 12938
intro 12939
gen 12940
gen 12941
gen 12942
mp 613 12911 12943
intro 12944
+ 10531 1
= 12946 69
imp 12947 89
all 12948
imp 12949 89
= 428 10531
imp 12951 89
all 12952
imp 12953 89
= 12946 5
imp 12955 89
all 12956
imp 12957 89
imp 12958 592
imp 12954 12959
spec 12579 10531 12580
spec 12960 59 12961
= 51 10531
= 51 1
imp 12964 592
spec 110 51 2446
spec 12965 10531 12966
= 1 10531
refl 10531
law 12969
subst 12968 10531 51 10546 12970
mp 12963 12967 12971
mp 12954 12962 12972
= 12946 148
imp 12974 89
all 12975
imp 12976 89
imp 592 12977
imp 782 12978
= 7918 9238
imp 12980 89
all 12981
imp 12982 89
imp 108 12983
imp 668 12984
all 12985
spec 7933 5 7934
spec 12986 51 12987
spec 12979 1 12988
mp 588 12989 2446
mp 592 12990 2446
mp 12950 12973 12991
intro 12992
intro 12993
gen 12994
gen 12995
mp 600 12945 12996
intro 12997
= 51 365
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 363 13003
imp 13004 89
= 51 300
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 298 13010
imp 13011 89
= 51 388
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 386 13017
imp 13018 89
imp 13012 13019
imp 376 13020
all 13021
all 13022
imp 13005 89
imp 13023 13024
imp 13025 89
imp 13026 89
imp 13005 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
spec 582 51 2446
s 10531
= 357 13034
imp 13035 89
all 13036
imp 13037 89
* 1 13034
+ 13039 51
= 51 13040
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 13038 13045
imp 13046 89
* 168 51
s 13048
= 7 13049
imp 13050 89
all 13051
imp 13052 89
* 1 13049
+ 13054 5
= 51 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13053 13060
imp 13061 89
* 380 51
s 13063
= 379 13064
imp 13065 89
all 13066
imp 13067 89
* 1 13064
+ 13069 377
= 51 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13068 13075
imp 13076 89
imp 13062 13077
imp 376 13078
all 13079
all 13080
imp 13047 89
imp 13081 13082
imp 13083 89
imp 13084 89
imp 13047 13085
imp 13086 89
spec 13030 51 2446
+ 356 0
= 13089 13034
spec 13036 0 2446
= 13089 1
+ 51 51
= 1 13034
= 13034 1
= 1 13093
= 13093 1
+ 51 0
s 13098
= 13099 193
add0 51
law 13101
refl 13099
law 13103
subst 13100 13098 51 13102 13104
addS 51 0
law 13106
subst 13097 13099 356 13105 13107
refl 13093
law 13109
subst 13096 13093 356 13108 13110
= 13034 193
refl 13034
law 13113
subst 13112 10531 51 10546 13114
subst 13095 356 13093 13111 13115
subst 13094 13034 13093 13116 13114
+ 13093 0
add0 13093
law 13119
= 13089 11003
refl 13089
law 13122
subst 13121 356 13093 13111 13123
subst 13092 13118 13093 13120 13124
subst 13092 13093 13034 13117 13125
mp 13090 13091 13126
intro 13127
mp 13038 2446 13128
* 0 13034
+ 13130 51
= 51 13131
spec 13042 0 2446
= 1 13131
= 13131 1
+ 0 51
spec 3 51 2446
= 13131 10998
= 13130 1
* 0 13093
spec 49 13093 2446
= 13130 48
refl 13130
law 13143
subst 13142 13034 13093 13116 13144
subst 13139 13140 0 13141 13145
refl 13131
law 13147
subst 13138 13130 0 13146 13148
subst 13135 13136 51 13137 13149
subst 13134 13131 51 13150 13148
mp 13132 13133 13151
intro 13152
mp 13044 13129 13153
intro 13154
mp 13047 2446 13155
mp 13081 2446 7089
mp 13047 13157 13155
intro 13158
mp 13084 13156 13159
intro 13160
mp 13087 13088 13161
intro 13162
mp 13032 13033 13163
intro 13164
mp 584 12998 13165
intro 13166
imp 204 89
spec 236 1 2446
spec 235 5 13169
mp 13168 13170 2446
mp 186 2446 13171
intro 13172
dne 13173
intro 13174
gen 13175
gen 13176
mp 572 13167 13177
intro 13178
= 239 5144
imp 13180 89
all 13181
imp 13182 89
+ 5149 127
= 17 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13183 13189
imp 13190 89
imp 13191 89
imp 5141 13192
imp 13193 89
imp 13194 89
imp 372 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 5169 104
imp 13203 13204
all 13205
all 13206
imp 567 13207
all 13208
= 239 359
imp 13210 89
all 13211
imp 13212 89
+ 364 127
= 17 13214
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 13213 13219
imp 13220 89
imp 13221 89
imp 399 13222
imp 13223 89
imp 13224 89
imp 372 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 424 104
imp 13233 13234
all 13235
all 13236
ind 567
spec 426 5 2446
mp 13233 13239 2446
subst 2566 51 1 5129 13240
intro 13241
intro 13242
gen 13243
gen 13244
mp 13237 13238 13245
= 17 266
imp 13247 89
imp 1146 13248
imp 13249 89
imp 13250 89
all 13251
= 400 5336
imp 13253 89
all 13254
imp 13255 89
+ 5341 112
= 17 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
imp 13264 89
imp 5330 13265
imp 13266 89
imp 13267 89
imp 372 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
= 5 249
imp 13277 89
imp 3364 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13276 13283
spec 538 17 2446
spec 13284 5 13285
mp 13203 13286 2446
= 17 249
imp 13288 89
imp 3364 13289
imp 13290 89
imp 13291 89
all 13292
= 239 5336
imp 13294 89
all 13295
imp 13296 89
+ 5341 127
= 17 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 13297 13303
imp 13304 89
imp 13305 89
imp 5330 13306
imp 13307 89
imp 13308 89
imp 372 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 5402 89
imp 5449 13318
imp 13319 89
imp 13320 89
imp 372 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
= 5 11138
imp 13330 89
imp 3306 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13329 13336
spec 538 112 2446
spec 13337 5 13338
mp 13317 13339 2446
= 11605 1
mp 13288 2446 2446
intro 13342
intro 13343
mp 13290 2446 13344
intro 13345
dne 13346
subst 8204 17 249 13347 8211
= 11605 11138
imp 3306 2566
imp 2490 13350
imp 2565 104
imp 1372 13352
all 13353
spec 13354 5 2446
spec 13351 1 13355
= 112 246
imp 13357 89
imp 3513 13358
mp 3513 2446 2446
intro 13360
intro 13361
mp 13359 2446 13362
intro 13363
dne 13364
mp 3513 13356 13365
mp 3364 2446 2446
intro 13367
intro 13368
mp 13290 2446 13369
intro 13370
dne 13371
mp 3364 13366 13372
refl 246
law 13374
subst 13349 5 1 13373 13375
subst 13341 249 17 13348 13376
mp 13357 2446 2446
intro 13378
intro 13379
mp 13359 2446 13380
intro 13381
dne 13382
subst 3403 246 17 13377 13383
mp 3310 2446 13384
intro 13385
gen 13386
mp 13293 13340 13387
intro 13388
dne 13389
mp 37 2446 13390
intro 13391
gen 13392
mp 13252 13287 13393
intro 13394
dne 13395
intro 13396
intro 13397
gen 13398
gen 13399
intro 13400
gen 13401
mp 13209 13246 13402
mp 568 13179 13403
intro 13404
imp 13252 89
= 112 249
imp 13407 89
imp 3364 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
s 11605
= 7 13414
imp 13415 89
all 13416
imp 13417 89
* 1 13414
+ 13419 5
= 112 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 13418 13425
imp 13426 89
imp 13427 89
all 13428
imp 5528 89
all 13430
imp 13431 89
all 13432
spec 455 5 2446
spec 13433 1 13434
spec 453 112 13435
= 127 11138
imp 13437 89
imp 3306 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
spec 13441 1 2446
= 127 365
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 363 13449
imp 13450 89
= 457 300
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 298 13456
imp 13457 89
= 457 388
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 386 13463
imp 13464 89
imp 13458 13465
imp 1116 13466
all 13467
all 13468
= 169 1121
imp 13470 89
all 13471
imp 13472 89
+ 1126 17
= 127 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
imp 13481 89
imp 13469 13482
imp 13483 89
imp 13484 89
imp 13451 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
spec 3362 17 2446
= 357 5597
imp 13492 89
all 13493
imp 13494 89
+ 5602 51
= 112 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13495 13501
imp 13502 89
* 380 127
s 13504
= 379 13505
imp 13506 89
all 13507
imp 13508 89
* 1 13505
+ 13510 377
= 240 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 13509 13516
imp 13517 89
imp 959 13518
imp 498 13519
all 13520
all 13521
imp 13522 13428
imp 13523 89
imp 13524 89
imp 13503 13525
imp 13526 89
spec 13488 5 2446
mp 13503 2446 2446
= 400 1222
imp 13530 89
all 13531
imp 13532 89
* 5641 240
s 13534
= 5716 13535
imp 13536 89
all 13537
imp 13538 89
* 1 13535
+ 13540 4958
= 457 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13539 13546
imp 13547 89
imp 6354 13548
imp 13533 13549
* 380 457
s 13551
= 379 13552
imp 13553 89
all 13554
imp 13555 89
* 1 13552
+ 13557 377
= 494 13558
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 13556 13563
imp 13564 89
imp 815 13565
imp 5406 13566
all 13567
spec 13568 5 2446
spec 13550 1 13569
= 1673 1022
imp 13571 89
all 13572
imp 13573 89
imp 1949 5687
imp 6861 13575
spec 7076 457 7077
spec 13576 458 13577
mp 498 13578 2446
spec 102 457 2446
mp 13574 13579 13580
mp 5138 13570 13581
mp 959 13582 2446
intro 13583
intro 13584
gen 13585
gen 13586
mp 13522 2446 13587
mp 13427 13588 2446
intro 13589
mp 13524 13529 13590
intro 13591
mp 13527 13528 13592
intro 13593
mp 13490 13491 13594
intro 13595
mp 3364 2446 13596
+ 503 1
* 5142 17
s 13599
= 13598 13600
imp 13601 89
all 13602
imp 13603 89
* 1 13600
+ 13605 502
= 112 13606
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 13604 13611
imp 13612 89
= 239 13600
imp 13614 89
all 13615
imp 13616 89
+ 13605 127
= 112 13618
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13617 13623
imp 13624 89
* 5334 112
s 13626
= 1046 13627
imp 13628 89
all 13629
imp 13630 89
* 1 13627
+ 13632 240
= 127 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13631 13638
imp 13639 89
= 7 13627
imp 13641 89
all 13642
imp 13643 89
+ 13632 5
= 127 13645
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
imp 13644 13650
imp 13651 89
imp 13652 3403
imp 13640 13653
* 5387 127
s 13655
= 169 13656
imp 13657 89
all 13658
imp 13659 89
* 1 13656
+ 13661 17
= 240 13662
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 13660 13667
imp 13668 89
= 7 13656
imp 13670 89
all 13671
imp 13672 89
+ 13661 5
= 240 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 13673 13679
imp 13680 89
imp 13681 104
imp 13669 13682
all 13683
imp 6354 104
imp 6342 13685
all 13686
all 13687
= 494 329
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 327 13693
imp 13694 89
= 494 341
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 340 13700
imp 13701 89
imp 13702 104
imp 13695 13703
all 13704
all 13705
all 13706
spec 354 17 2446
spec 13707 5 13708
spec 13688 238 13709
spec 13684 112 13710
spec 13654 249 13711
mp 13625 13712 2446
= 1046 241
imp 13714 89
all 13715
imp 13716 89
= 2137 458
imp 13718 89
all 13719
imp 13720 89
* 458 112
s 13722
= 7 13723
imp 13724 89
all 13725
imp 13726 89
* 1 13723
+ 13728 5
= 127 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13727 13734
imp 13735 89
+ 1121 1
= 13737 13627
imp 13738 89
all 13739
imp 13740 89
+ 13632 1120
= 127 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13741 13747
imp 13748 89
imp 13736 13749
imp 13721 13750
imp 5138 13519
all 13752
spec 13753 127 2446
spec 13751 1 13754
spec 92 238 2446
mp 13717 13755 13756
mp 13427 13757 2446
mp 13613 13713 13758
mp 13407 13597 13759
intro 13760
mp 13410 13444 13761
intro 13762
mp 13443 2446 13763
intro 13764
gen 13765
mp 13429 13436 13766
intro 13767
dne 13768
intro 13769
mp 481 2446 2446
intro 13771
intro 13772
mp 483 2446 13773
intro 13774
dne 13775
mp 481 13770 13776
intro 13777
mp 465 2446 2446
intro 13779
intro 13780
mp 483 2446 13781
intro 13782
dne 13783
mp 465 13778 13784
intro 13785
mp 484 2446 2446
intro 13787
intro 13788
mp 486 2446 13789
intro 13790
dne 13791
mp 484 13786 13792
intro 13793
mp 486 2446 6245
intro 13795
dne 13796
mp 372 13794 13797
intro 13798
mp 487 13799 2446
mp 13413 2446 13800
intro 13801
gen 13802
mp 489 2446 13803
intro 13804
dne 13805
mp 13406 2446 13806
intro 13807
gen 13808
mp 492 2446 13809
intro 13810
dne 13811
intro 13812
gen 13813
gen 13814
mp 539 13405 13815
intro 13816
imp 316 89
all 13818
+ 759 5
= 13820 17
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 340 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
* 193 5
spec 444 13831 2446
spec 13830 17 13832
imp 348 89
all 13834
imp 13835 89
spec 13834 1 2446
= 13820 240
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 340 13842
imp 13843 89
imp 13844 348
* 685 1
+ 13846 5
= 13847 457
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 5365 13852
imp 13853 89
imp 13854 5374
all 13855
= 309 494
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 298 13861
imp 13862 89
= 494 300
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 298 13868
imp 13869 89
imp 13863 13870
all 13871
all 13872
spec 449 112 2446
spec 13873 17 13874
spec 13856 5 13875
spec 13845 1 13876
mp 316 13877 2446
mp 307 13837 13878
intro 13879
mp 13836 2446 13880
intro 13881
gen 13882
mp 13819 13833 13883
intro 13884
dne 13885
gen 13886
gen 13887
gen 13888
mp 456 13817 13889
intro 13890
mp 298 2446 2446
intro 13892
intro 13893
mp 315 2446 13894
intro 13895
dne 13896
mp 298 2446 13897
mp 313 2446 2446
intro 13899
intro 13900
mp 315 2446 13901
intro 13902
dne 13903
spec 331 1 2446
+ 7795 17
= 13906 42
= 759 328
spec 66 294 2446
spec 13908 1 13909
refl 309
law 13911
subst 13907 308 299 13910 13912
= 1 13906
subst 13914 309 127 2446 13912
subst 2538 309 300 13913 13915
mp 301 13905 13916
intro 13917
mp 333 2446 13918
intro 13919
gen 13920
mp 312 13904 13921
intro 13922
dne 13923
mp 304 13898 13924
intro 13925
intro 13926
gen 13927
gen 13928
gen 13929
gen 13930
mp 450 13891 13931
intro 13932
= 279 168
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 278 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 443 13943
all 13944
= 7 168
imp 13946 89
all 13947
imp 13948 89
+ 529 5
= 13950 0
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13949 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
ind 443
+ 58 0
= 13962 0
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 432 13967
imp 13968 89
spec 13958 0 2446
* 193 0
+ 13971 0
= 13972 0
spec 13964 0 2446
* 6 0
+ 13975 0
= 13976 1
mul0 193
law 13978
add0 13971
law 13980
subst 13977 13971 0 13979 13981
mp 13973 13974 13982
intro 13983
mp 13966 12571 13984
intro 13985
mp 13969 13970 13986
intro 13987
mp 13960 13961 13988
+ 249 5
= 13990 261
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 10037 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
mp 437 2446 2446
intro 14001
intro 14002
mp 439 2446 14003
intro 14004
dne 14005
+ 11138 5
= 14007 238
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 10128 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
= 6 261
imp 14018 89
= 5636 238
imp 14020 89
all 14021
imp 14022 89
+ 249 168
= 14024 261
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14023 14029
imp 14030 89
spec 14015 6 2446
imp 10965 89
= 5642 5
imp 14034 89
all 14035
imp 14036 89
imp 14033 14037
imp 5687 14038
spec 210 6 2446
spec 14039 261 14040
mp 7021 14041 2446
mp 14019 14042 2446
mp 14023 2446 14043
+ 266 6
= 14045 168
spec 14026 1 2446
+ 246 168
= 14048 1
s 279
+ 246 17
s 14051
= 14052 193
refl 14050
law 14054
subst 14053 279 17 2446 14055
addS 266 5
law 14057
subst 14049 14050 168 14056 14058
mp 14046 14047 14059
intro 14060
mp 14028 14044 14061
intro 14062
mp 14031 14032 14063
intro 14064
mp 14017 2446 14065
intro 14066
+ 249 0
= 14068 261
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 5189 14073
imp 14074 89
spec 14015 0 2446
spec 432 112 2446
mp 5189 2446 14077
* 261 193
+ 14079 0
= 14080 168
spec 14070 193 2446
* 238 6
+ 14083 0
= 14084 1
+ 266 261
+ 246 238
= 14087 1
+ 64 1
+ 64 168
= 14089 14090
= 1 238
subst 12649 6 261 2446 12879
refl 261
law 14094
subst 14092 261 6 14093 14095
+ 58 6
refl 14097
law 14098
subst 14091 6 261 14096 14099
subst 14088 14045 168 14059 14100
mulS 261 1
law 14102
add0 14079
law 14104
subst 14085 14079 14086 14103 14105
subst 14085 14086 168 14101 14106
mp 14081 14082 14107
intro 14108
mp 14072 14078 14109
intro 14110
mp 14075 14076 14111
intro 14112
mp 14017 2446 14113
intro 14114
mp 14019 14067 14115
intro 14116
dne 14117
mp 14017 2446 14118
intro 14119
gen 14120
mp 436 14006 14121
intro 14122
dne 14123
intro 14124
mp 278 2446 2446
intro 14126
intro 14127
mp 439 2446 14128
intro 14129
dne 14130
mp 278 14125 14131
mp 14000 2446 14132
intro 14133
gen 14134
mp 442 2446 14135
intro 14136
dne 14137
intro 14138
gen 14139
mp 13945 13989 14140
gen 14141
mp 445 13933 14142
intro 14143
imp 97 432
spec 175 0 2446
spec 14145 1 14146
mp 97 14147 10019
gen 14148
mp 433 14144 14149
intro 14150
= 5 51
= 17 51
= 239 5597
imp 14154 89
all 14155
imp 14156 89
+ 5602 127
= 112 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14157 14163
imp 14164 89
imp 5610 2837
imp 14165 14166
= 169 5559
imp 14168 89
all 14169
imp 14170 89
+ 5564 17
= 127 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14171 14177
imp 14178 89
= 7 5559
imp 14180 89
all 14181
imp 14182 89
+ 5564 5
= 127 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14183 14189
imp 14190 89
imp 14191 104
imp 14179 14192
all 14193
= 457 329
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 327 14199
imp 14200 89
= 457 341
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 340 14206
imp 14207 89
imp 14208 104
imp 14201 14209
all 14210
all 14211
all 14212
spec 354 5 2446
spec 14213 1 14214
spec 352 0 14215
spec 14194 17 14216
spec 14167 51 14217
mp 412 14218 2446
mp 372 14219 2446
intro 14220
mp 412 2446 2446
intro 14222
intro 14223
mp 414 2446 14224
intro 14225
dne 14226
mp 412 14221 14227
intro 14228
mp 399 2446 2446
intro 14230
intro 14231
mp 414 2446 14232
intro 14233
dne 14234
mp 399 14229 14235
intro 14236
mp 415 2446 2446
intro 14238
intro 14239
mp 417 2446 14240
intro 14241
dne 14242
mp 415 14237 14243
intro 14244
mp 417 2446 6245
intro 14246
dne 14247
mp 372 14245 14248
intro 14249
mp 418 14250 2446
mp 14153 2446 14251
intro 14252
gen 14253
mp 420 2446 14254
intro 14255
dne 14256
mp 14152 2446 14257
intro 14258
gen 14259
mp 423 2446 14260
intro 14261
dne 14262
intro 14263
gen 14264
mp 427 14151 14265
intro 14266
+ 759 17
= 14268 240
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 327 14273
imp 14274 89
+ 7959 112
= 14276 457
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
imp 7776 14281
imp 14282 89
= 7 7133
imp 14284 89
all 14285
imp 14286 89
+ 7959 5
= 14288 457
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 14287 14293
imp 14294 89
imp 14295 2566
imp 14283 14296
+ 7971 17
= 14298 494
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 7172 14303
imp 14304 89
= 7 7168
imp 14306 89
all 14307
imp 14308 89
+ 7971 5
= 14310 494
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 14309 14315
imp 14316 89
imp 14317 104
imp 14305 14318
all 14319
= 267 902
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 265 14325
imp 14326 89
= 279 902
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 278 14332
imp 14333 89
imp 14334 104
imp 14327 14335
all 14336
all 14337
spec 291 127 2446
spec 14338 293 14339
spec 14320 5 14340
spec 14297 1 14341
+ 7138 5
= 457 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14287 14348
imp 14349 89
imp 14350 14295
+ 7993 5
= 14352 494
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 806 14357
imp 14358 89
imp 815 14359
all 14360
= 902 300
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 298 14366
imp 14367 89
= 309 902
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 298 14373
imp 14374 89
imp 14368 14375
all 14376
all 14377
spec 320 127 2446
spec 14378 112 14379
spec 14361 17 14380
spec 14351 5 14381
mp 336 14382 2446
mp 14275 14342 14383
spec 14351 1 14381
mp 348 14385 2446
mp 13844 14384 14386
intro 14387
intro 14388
gen 14389
gen 14390
gen 14391
gen 14392
gen 14393
mp 355 14267 14394
intro 14395
mp 306 2446 13894
intro 14397
dne 14398
mp 298 2446 14399
spec 14270 1 2446
= 13906 1
subst 14402 300 127 7717 13913
mp 310 14401 14403
intro 14404
mp 14272 2446 14405
intro 14406
gen 14407
mp 303 7710 14408
intro 14409
dne 14410
mp 313 14400 14411
intro 14412
intro 14413
gen 14414
gen 14415
gen 14416
gen 14417
mp 321 14396 14418
intro 14419
imp 251 89
all 14421
= 247 14051
= 4987 3204
imp 14424 3311
spec 4996 17 4997
spec 14425 246 14426
+ 11605 127
= 14428 1
+ 11138 112
+ 11605 112
= 14430 14431
imp 627 2566
imp 121 14433
spec 214 5 2446
spec 14434 1 14435
= 400 241
imp 14437 89
all 14438
imp 14439 89
= 239 458
imp 14441 89
all 14442
imp 14443 89
+ 502 112
= 14445 457
+ 11138 127
= 14447 457
imp 14448 204
imp 14446 14449
imp 14444 14450
= 1046 1022
imp 14452 89
all 14453
imp 14454 89
+ 1120 127
= 14456 494
* 458 1
+ 14458 240
= 14459 494
imp 14460 204
imp 14457 14461
imp 14455 14462
all 14463
= 2137 1222
imp 14465 89
all 14466
imp 14467 89
+ 1483 240
= 14469 902
* 1022 1
+ 14471 17
= 14472 902
imp 14473 204
imp 14470 14474
imp 14468 14475
all 14476
all 14477
= 239 1187
imp 14479 89
all 14480
imp 14481 89
+ 1223 112
= 14483 935
* 1222 1
+ 14485 17
= 14486 935
imp 14487 204
imp 14484 14488
imp 14482 14489
all 14490
all 14491
all 14492
= 247 1036
= 250 1036
imp 14495 204
imp 14494 14496
imp 245 14497
all 14498
all 14499
all 14500
all 14501
spec 259 240 2446
spec 14502 127 14503
spec 14493 17 14504
spec 14478 112 14505
spec 14464 1 14506
spec 14451 5 14507
mp 14440 14508 2446
mp 251 14509 2446
mp 248 14510 2446
mp 108 14436 14511
= 1046 458
imp 14513 89
all 14514
imp 14515 89
= 14428 457
= 14430 457
imp 14518 627
imp 14517 14519
imp 14516 14520
= 2137 1022
imp 14522 89
all 14523
imp 14524 89
+ 1120 240
= 14526 494
+ 14458 127
= 14528 494
imp 14529 204
imp 14527 14530
imp 14525 14531
all 14532
= 1023 1222
imp 14534 89
all 14535
imp 14536 89
+ 1483 457
= 14538 902
imp 14539 14474
imp 14537 14540
all 14541
all 14542
spec 14493 112 14504
spec 14543 17 14544
spec 14533 5 14545
spec 14521 1 14546
mp 245 14547 2446
mp 248 14548 2446
mp 251 14549 2446
mp 204 14512 14550
subst 2541 5 1 14551 2602
subst 2606 1 5 14552 2749
refl 14051
law 14554
subst 14432 5 1 14553 14555
= 1 14445
refl 250
law 14558
subst 14557 250 240 2446 14559
subst 4833 250 14051 14556 14560
subst 14429 240 14051 14561 2446
mp 14423 14427 14562
mp 3310 2446 14563
intro 14564
gen 14565
mp 14422 2446 14566
intro 14567
dne 14568
mp 37 2446 14569
intro 14570
gen 14571
mp 270 2446 14572
intro 14573
dne 14574
intro 14575
mp 283 2446 2446
intro 14577
intro 14578
mp 285 2446 14579
intro 14580
dne 14581
mp 283 14576 14582
intro 14583
mp 285 2446 14128
intro 14585
dne 14586
mp 278 14584 14587
intro 14588
mp 286 14589 2446
intro 14590
mp 271 2446 2446
intro 14592
intro 14593
mp 273 2446 14594
intro 14595
dne 14596
mp 271 14591 14597
intro 14598
mp 265 2446 2446
intro 14600
intro 14601
mp 273 2446 14602
intro 14603
dne 14604
mp 265 14599 14605
intro 14606
mp 274 14607 2446
intro 14608
intro 14609
gen 14610
gen 14611
gen 14612
gen 14613
mp 292 14420 14614
intro 14615
s 14428
+ 14617 1
= 14618 14428
imp 14619 89
all 14620
imp 14621 89
spec 181 247 2446
+ 14445 1
= 14624 14428
imp 14625 89
all 14626
imp 14627 89
= 14618 14445
imp 14629 89
all 14630
imp 14631 89
+ 13722 240
s 14633
+ 14634 1
* 458 17
+ 14636 127
= 14635 14637
imp 14638 89
all 14639
imp 14640 89
+ 14637 1
= 14642 5
imp 14643 89
all 14644
imp 14645 89
= 14635 5
imp 14647 89
all 14648
imp 14649 89
imp 14646 14650
imp 14641 14651
* 1022 127
+ 14653 457
s 14654
+ 14655 1
= 14656 17
imp 14657 89
all 14658
imp 14659 89
= 14656 5
imp 14661 89
all 14662
imp 14663 89
imp 108 14664
imp 14660 14665
all 14666
s 247
spec 125 14668 2446
spec 14667 250 14669
spec 14652 247 14670
+ 11605 241
+ 14672 1
= 14673 14445
imp 14674 89
all 14675
imp 14676 89
= 14618 14672
imp 14678 89
all 14679
imp 14680 89
+ 13722 458
= 14635 14682
imp 14683 89
all 14684
imp 14685 89
+ 14682 1
= 14687 5
imp 14688 89
all 14689
imp 14690 89
imp 14691 14650
imp 14686 14692
spec 14667 14087 14669
spec 14693 250 14694
+ 11605 238
+ 14696 1
= 14697 14672
imp 14698 89
all 14699
imp 14700 89
= 14618 14696
imp 14702 89
all 14703
imp 14704 89
+ 13722 241
= 14635 14706
imp 14707 89
all 14708
imp 14709 89
+ 14706 1
= 14711 5
imp 14712 89
all 14713
imp 14714 89
imp 14715 14650
imp 14710 14716
+ 246 261
spec 14667 14718 14669
spec 14717 14087 14719
= 14668 14718
= 14617 1
imp 14722 14650
spec 110 14668 2446
spec 14723 14718 14724
= 1 14696
addS 246 112
law 14727
refl 14718
law 14729
subst 14726 14718 14668 14728 14730
mp 14721 14725 14731
mp 14705 14720 14732
+ 11605 1
= 14734 11605
imp 14735 89
all 14736
imp 14737 89
+ 13722 1
= 14739 13722
imp 14740 89
all 14741
imp 14742 89
+ 13722 5
= 14711 14744
imp 14745 89
all 14746
imp 14747 89
imp 3277 14748
imp 14743 14749
+ 14653 1
= 14751 14653
imp 14752 89
all 14753
imp 14754 89
+ 14653 17
+ 14756 1
+ 14653 5
= 14757 14758
imp 14759 89
all 14760
imp 14761 89
imp 108 14762
imp 14755 14763
all 14764
+ 6107 1
= 14766 112
imp 14767 89
all 14768
imp 14769 89
+ 6107 17
+ 14771 1
= 14772 135
imp 14773 89
all 14774
imp 14775 89
imp 108 14776
imp 14770 14777
all 14778
all 14779
spec 144 246 2446
spec 14780 246 14781
spec 14765 261 14782
spec 14750 238 14783
spec 92 246 2446
mp 14738 14784 14785
mp 245 14786 2446
mp 14701 14733 14787
mp 14681 14695 14788
+ 502 1
= 14790 14445
imp 14791 89
all 14792
imp 14793 89
= 14673 502
imp 14795 89
all 14796
imp 14797 89
= 14687 14636
imp 14799 89
all 14800
imp 14801 89
+ 14636 1
= 14803 5
imp 14804 89
all 14805
imp 14806 89
imp 14807 14691
imp 14802 14808
+ 14653 1022
+ 14810 1
= 14811 17
imp 14812 89
all 14813
imp 14814 89
= 14811 5
imp 14816 89
all 14817
imp 14818 89
imp 108 14819
imp 14815 14820
all 14821
spec 125 14087 2446
spec 14822 249 14823
spec 14809 250 14824
* 241 168
+ 14826 1
= 14827 502
imp 14828 89
all 14829
imp 14830 89
= 14673 14826
imp 14832 89
all 14833
imp 14834 89
* 458 261
= 14687 14836
imp 14837 89
all 14838
imp 14839 89
+ 14836 1
= 14841 5
imp 14842 89
all 14843
imp 14844 89
imp 14845 14691
imp 14840 14846
spec 14822 14083 14823
spec 14847 249 14848
= 14087 14083
= 14672 1
imp 14851 14691
spec 110 14087 2446
spec 14852 14083 14853
= 1 14826
mulS 238 5
law 14856
refl 14083
law 14858
subst 14855 14083 14087 14857 14859
mp 14850 14854 14860
mp 14835 14849 14861
= 14841 1120
imp 14863 89
all 14864
imp 14865 89
imp 5687 14866
imp 13721 14867
= 1023 1022
imp 14869 89
all 14870
imp 14871 89
* 1022 17
+ 14873 1
= 14874 1483
imp 14875 89
all 14876
imp 14877 89
imp 108 14878
imp 14872 14879
all 14880
= 3773 112
imp 14882 89
all 14883
imp 14884 89
* 1222 17
+ 14886 1
= 14887 148
imp 14888 89
all 14889
imp 14890 89
imp 108 14891
imp 14885 14892
all 14893
all 14894
spec 157 238 2446
spec 14895 238 14896
spec 14881 6 14897
spec 14868 1 14898
mp 13717 14899 13756
mp 186 14900 2446
mp 14831 14862 14901
mp 14798 14825 14902
= 250 250
spec 14792 17 2446
mp 14904 14905 14559
intro 14906
mp 14794 14903 14907
mp 14677 14789 14908
mp 14632 14671 14909
= 250 247
= 14445 1
imp 14912 14646
spec 110 250 2446
spec 14913 247 14914
= 1 14428
refl 247
law 14917
subst 14916 247 240 2446 14918
subst 14912 240 247 14919 2446
mp 14911 14915 14920
mp 14628 14910 14921
mp 14622 14623 14922
intro 14923
mp 186 14924 13171
intro 14925
dne 14926
intro 14927
intro 14928
intro 14929
gen 14930
gen 14931
gen 14932
gen 14933
gen 14934
gen 14935
mp 260 14616 14936
intro 14937
imp 2606 89
spec 209 5 10246
imp 635 627
spec 206 5 2446
spec 14941 1 14942
mp 200 14943 2446
mp 204 14940 14944
spec 12779 1 12780
subst 2606 1 5 2446 2749
mp 104 14946 14947
mp 108 2446 14948
intro 14949
mp 14939 14945 14950
intro 14951
gen 14952
gen 14953
mp 237 14938 14954
intro 14955
imp 117 89
= 221 220
* 112 193
= 220 14959
= 17 112
imp 14960 14961
imp 1311 14962
= 14959 221
imp 14964 3206
imp 3089 14965
all 14966
spec 226 5 2446
spec 14967 17 14968
spec 14963 1 14969
imp 12606 672
spec 206 17 2446
spec 14971 5 14972
mp 14957 14973 2446
mp 683 14970 14974
* 112 6
= 1 14976
refl 220
law 14978
subst 14977 220 221 2446 14979
mp 14958 14975 14980
subst 2541 5 17 14981 2602
mp 37 2446 14982
intro 14983
= 14959 220
imp 14985 3310
imp 132 14986
* 127 193
= 14988 221
= 127 5
imp 14989 14990
imp 2465 14991
all 14992
spec 226 17 2446
spec 14993 5 14994
spec 14987 1 14995
mp 117 14996 2446
mp 222 14997 2446
mp 37 2446 14998
intro 14999
mp 14957 14984 15000
intro 15001
dne 15002
intro 15003
gen 15004
gen 15005
gen 15006
mp 230 14956 15007
intro 15008
= 12199 0
= 127 128
= 1 8567
refl 9393
law 15013
subst 15012 9393 112 9397 15014
subst 15011 0 1 12517 15015
subst 3403 113 17 2446 15016
intro 15017
= 14089 0
= 9056 0
imp 15020 191
spec 218 64 2446
spec 15021 1 15022
+ 3412 5
= 15024 1
= 1 12615
mulS 1 5
law 15027
refl 12199
law 15029
subst 15026 12199 14089 15028 15030
subst 15025 12199 0 2446 15031
mp 15019 15023 15032
mp 191 15018 15033
intro 15034
+ 14976 12199
+ 14976 0
= 15036 15037
+ 1 12615
= 15039 11003
= 12615 0
imp 15040 15041
+ 1 12620
= 15043 13
= 12620 5
imp 15044 15045
all 15046
spec 46 12199 2446
spec 15047 0 15048
spec 15042 14976 15049
* 127 168
+ 15051 12615
= 15052 1
* 113 6
* 6624 168
= 15055 1
* 17 6
* 112 168
= 15058 1
+ 15051 0
= 1 15060
add0 14976
law 15062
refl 15037
law 15064
subst 15061 15037 14976 15063 15065
= 1 15051
refl 14976
law 15068
subst 15067 14976 15057 2446 15069
subst 15059 14976 15037 15066 15070
* 1 168
= 15055 15072
refl 15054
law 15074
subst 15073 113 17 2446 15075
subst 15056 15057 15037 15071 15076
+ 9015 112
+ 64 15078
+ 1 15079
= 1 15055
* 3204 2454
+ 5 127
* 15083 10950
= 15084 1
+ 1 64
+ 15086 15078
+ 11231 1
+ 5 9056
= 15088 15089
spec 22 64 8331
spec 15090 15078 15091
* 1 2454
* 112 2454
+ 15093 15094
* 5 10950
* 127 10950
+ 15096 15097
= 15098 1
+ 15086 15094
+ 11231 15097
= 15101 15088
= 15097 1
+ 112 9015
spec 8786 9015 8787
+ 9227 148
* 127 51
+ 15107 146
= 15108 1
+ 112 148
+ 127 146
= 15111 128
refl 15110
law 15113
subst 15112 148 9015 9770 15114
= 15108 11541
spec 53 112 2446
refl 15106
law 15118
subst 15116 9227 112 15117 15119
subst 15109 15110 15104 15115 15120
* 127 428
+ 15107 2604
= 15122 15123
spec 11309 51 11310
spec 15124 5 15125
subst 15103 15106 15104 15121 15126
subst 15103 15104 15078 15105 15127
refl 15100
law 15129
subst 15102 15094 15078 15128 15130
+ 1 15097
= 15098 15132
= 15096 1
+ 52 64
+ 8382 3412
+ 1 3412
= 15136 15137
refl 15135
law 15139
subst 15138 52 1 8444 15140
spec 8451 5 8452
subst 15134 15135 15086 15141 15142
refl 15095
law 15144
subst 15133 15093 15086 15143 15145
subst 15099 15100 15087 15131 15146
* 15083 1
+ 59 2604
= 15148 15149
spec 79 112 8462
spec 15150 2454 15151
subst 15085 15095 15087 15147 15152
subst 15085 15087 15080 15092 15153
* 3204 6
* 15083 168
= 15156 15148
refl 15155
law 15158
subst 15157 6 2454 10987 15159
spec 8786 1 8787
subst 15073 113 3204 15161 15075
subst 15056 15155 15082 15160 15162
subst 15056 15082 15080 15154 15163
subst 15081 15054 15080 15164 15075
+ 15078 15086
+ 9038 127
+ 15167 11231
= 15168 1
+ 64 112
+ 1 15170
+ 9015 15171
+ 3412 127
+ 5 15173
+ 9038 15174
= 15175 1
+ 9015 15170
+ 1 15177
+ 9038 15173
+ 5 15179
= 15180 8
+ 9038 9056
+ 3412 10401
= 15182 15183
spec 11433 64 11434
spec 15184 112 15185
refl 15178
law 15187
subst 15181 15177 15079 15186 15188
spec 11433 1 11434
spec 10403 15170 15190
subst 15176 15178 15080 15189 15191
+ 112 15086
+ 9015 15193
+ 127 11231
+ 9038 15195
= 15196 10401
= 15195 1
+ 112 64
+ 1 15199
+ 127 3412
+ 5 15201
= 15202 8
spec 8786 64 8787
refl 15200
law 15205
subst 15203 15199 15170 15204 15206
spec 8808 64 8809
subst 15198 15200 15171 15207 15208
refl 15194
law 15210
subst 15197 15193 15171 15209 15211
+ 15167 1
+ 9038 128
= 15213 15214
+ 9153 5
+ 15216 1
= 15217 11429
all 15218
spec 23 9015 2446
spec 15219 112 15220
spec 15215 15086 15221
subst 15169 15194 15172 15212 15222
subst 15169 15172 15080 15192 15223
+ 15078 12199
+ 15167 12615
= 15226 15213
= 12615 1
= 12615 59
subst 15229 6 2454 10987 15030
subst 15228 15093 15086 15143 15230
refl 15225
law 15232
subst 15227 12199 15086 15231 15233
= 15052 15039
= 15051 1
= 15051 2604
subst 15237 6 2454 10987 15069
subst 15236 15094 15078 15128 15238
refl 15036
law 15240
subst 15235 14976 15078 15239 15241
subst 15053 15225 15166 15234 15242
subst 15053 15166 15080 15224 15243
subst 15053 15080 15054 15165 15244
subst 15053 15054 15037 15077 15245
mp 15038 15050 15246
mp 15010 15035 15247
mp 3310 2446 15248
intro 15249
gen 15250
mp 116 2446 15251
intro 15252
dne 15253
intro 15254
intro 15255
gen 15256
gen 15257
gen 15258
mp 227 15009 15259
intro 15260
+ 5 193
= 15262 0
= 193 0
imp 15263 15264
imp 217 15265
all 15266
= 11003 0
= 0 0
imp 15268 15269
ind 217
refl 0
law 15272
intro 15273
mp 15270 15271 15274
= 9 0
nz 8
law 15277
s 18
= 15279 1
+ 17 6
= 1 15281
addS 5 1
law 15283
refl 15262
law 15285
subst 15282 15262 9 15284 15286
subst 15280 15262 0 2446 15287
mp 15276 15278 15288
intro 15289
dne 15290
intro 15291
intro 15292
gen 15293
mp 15267 15275 15294
gen 15295
mp 219 15261 15296
intro 15297
spec 7076 1 7077
spec 10013 5 15299
spec 5928 1 5929
mp 108 15301 2446
mp 187 15302 2446
mp 186 15300 15303
mp 204 15304 2446
mp 7058 7059 15305
intro 15306
dne 15307
intro 15308
intro 15309
gen 15310
gen 15311
mp 215 15298 15312
intro 15313
mp 192 12514 2446
spec 1303 1 2446
+ 238 5
= 15317 1
= 1 133
refl 135
law 15320
subst 15319 135 17 2446 15321
subst 8204 17 135 15322 8211
= 15317 128
+ 51 3204
+ 112 193
+ 127 6
= 1 15327
= 15327 1
+ 112 428
+ 127 2454
= 15331 1
+ 51 113
+ 51 6624
= 15334 428
refl 15333
law 15336
subst 15335 113 3204 15161 15337
+ 127 428
+ 51 128
= 15339 15340
spec 8798 51 8799
spec 15341 1 15342
subst 15332 15333 15325 15338 15343
= 15327 128
refl 15326
law 15346
subst 15345 193 428 11017 15347
subst 15329 15330 15325 15344 15348
subst 15328 15326 15325 15349 15347
+ 9182 1
+ 8531 5
= 15352 1
+ 8531 1
= 15354 15340
spec 10416 112 10417
spec 15355 1 15356
subst 15353 15333 15325 15338 15357
= 15317 13
refl 400
law 15360
subst 15359 261 9182 9407 15361
subst 15318 15351 15325 15358 15362
subst 15318 15325 15326 15350 15363
subst 15324 193 5 11753 15364
subst 15318 135 17 15323 15365
mp 1264 15316 15366
intro 15367
mp 1305 2446 15368
intro 15369
gen 15370
mp 196 15315 15371
intro 15372
dne 15373
mp 1267 2446 15374
intro 15375
= 112 113
= 1 9393
refl 10973
law 15379
subst 15378 10973 17 11379 15380
subst 15377 0 1 12517 15381
subst 2837 25 5 2446 15382
mp 37 2446 15383
intro 15384
dne 15385
mp 1267 2446 15386
intro 15387
mp 192 15376 15388
intro 15389
dne 15390
mp 1267 2446 15391
intro 15392
gen 15393
mp 107 2446 15394
intro 15395
dne 15396
intro 15397
intro 15398
gen 15399
gen 15400
mp 211 15314 15401
intro 15402
= 8 168
imp 15404 89
all 15405
imp 15406 89
imp 569 15407
all 15408
imp 206 15409
all 15410
imp 97 89
imp 15412 12544
all 15413
ind 206
mp 97 2446 10019
intro 15416
dne 15417
intro 15418
gen 15419
mp 15414 15415 15420
= 25 261
imp 15422 89
all 15423
imp 15424 89
spec 175 1 2446
spec 174 17 15426
spec 14971 1 2446
= 239 6
imp 15429 89
all 15430
imp 15431 89
imp 848 15432
spec 175 17 2446
spec 15433 1 15434
mp 121 15435 2446
subst 7073 193 5 11753 15436
mp 1267 2446 15437
intro 15438
mp 635 15428 15439
mp 627 15427 15440
subst 12602 193 5 11753 15441
mp 15425 2446 15442
intro 15443
gen 15444
mp 196 15315 15445
intro 15446
dne 15447
mp 15407 2446 15448
intro 15449
spec 97 6 2446
subst 12528 0 1 12517 15451
mp 15407 2446 15452
intro 15453
mp 192 15450 15454
intro 15455
dne 15456
intro 15457
gen 15458
intro 15459
gen 15460
mp 15411 15421 15461
mp 207 15403 15462
intro 15463
imp 15264 89
= 6 193
imp 15466 89
all 15467
imp 15468 89
imp 15465 15469
imp 198 15470
all 15471
imp 15269 89
= 0 193
imp 15474 89
all 15475
imp 15476 89
imp 15473 15477
ind 198
mp 15269 2446 15273
intro 15480
dne 15481
intro 15482
mp 15478 15479 15483
= 193 193
spec 15467 1 2446
refl 193
law 15487
mp 15485 15486 15488
intro 15489
intro 15490
intro 15491
gen 15492
mp 15472 15484 15493
mp 199 15464 15494
intro 15495
mp 186 15300 2446
spec 110 1 2446
spec 109 5 15498
subst 2541 5 1 2446 2602
mp 2606 15499 15500
mp 204 15497 15501
mp 7058 7059 15502
intro 15503
intro 15504
gen 15505
gen 15506
mp 190 15496 15507
intro 15508
nz 1
law 15510
= 15262 10971
+ 1 6
= 15513 11003
= 6 0
imp 15514 15515
+ 1 168
= 15517 13
= 168 5
imp 15518 15519
all 15520
spec 46 193 2446
spec 15521 0 15522
spec 15516 5 15523
= 15281 1
= 1 10973
refl 10971
law 15527
subst 15526 10971 5 10977 15528
subst 10949 5 10971 15529 2446
+ 17 2454
= 15531 1
+ 17 428
= 15533 10959
spec 8639 51 8640
spec 15534 1 15535
subst 15532 9871 10946 10957 15536
= 15281 25
subst 15538 193 428 11017 15286
subst 15525 9870 10946 15537 15539
subst 15525 10946 7 10992 15540
subst 15525 7 10971 15530 15541
mp 15512 15524 15542
mp 15264 15511 15543
mp 89 2446 15544
intro 15545
gen 15546
mp 179 2446 15547
intro 15548
dne 15549
intro 15550
gen 15551
mp 182 15509 15552
intro 15553
spec 12889 1 2446
+ 261 5
= 15556 193
subst 3213 25 5 2446 3231
subst 2541 5 25 15558 2602
= 15556 1
+ 51 42
s 25
s 135
= 1 15563
= 15563 1
+ 42 51
+ 5 112
+ 15567 51
= 15568 1
+ 1 10950
spec 9872 17 9874
+ 1 10968
+ 5 9389
= 15573 8
refl 15572
law 15575
subst 15574 10968 10950 11374 15576
+ 15567 1
= 15578 8637
spec 22 17 8331
spec 15579 51 15580
subst 15569 15572 15570 15577 15581
subst 15569 15570 15561 15571 15582
s 42
= 1 15568
+ 42 0
s 15586
+ 15567 0
s 15588
= 15589 193
add0 42
law 15591
refl 15587
law 15593
subst 15590 15586 42 15592 15594
addS 42 0
law 15596
subst 15569 15587 15584 15595 15597
refl 15566
law 15599
subst 15585 15566 15584 15598 15600
= 15563 193
spec 6815 1 6816
refl 15562
law 15604
subst 15602 25 42 15603 15605
subst 15565 15584 15566 15601 15606
subst 15565 15566 15561 15583 15607
subst 15564 15562 15561 15608 15605
+ 9182 5
= 15610 1
+ 51 135
= 15612 428
refl 10959
law 15614
subst 15613 25 42 15603 15615
= 15351 15333
spec 10416 17 10417
spec 15617 1 15618
subst 15611 10959 15561 15616 15619
= 15556 13
refl 169
law 15622
subst 15621 168 10950 11389 15623
subst 15560 10958 15561 15620 15624
subst 15560 15561 15562 15609 15625
subst 15557 25 5 15559 15626
mp 170 15555 15627
intro 15628
mp 12891 2446 15629
intro 15630
gen 15631
mp 107 2446 15632
intro 15633
dne 15634
intro 15635
gen 15636
gen 15637
mp 176 15554 15638
intro 15639
spec 130 1 2446
+ 113 5
= 15642 18
= 9105 113
= 6624 112
imp 15644 15645
= 6510 8
= 6509 5
imp 15647 15648
all 15649
spec 40 113 2446
spec 15650 17 15651
spec 15646 5 15652
+ 6624 17
= 15654 1
+ 1 15567
+ 133 5
= 1 15657
= 15657 1
+ 17 127
+ 15660 5
= 15661 1
+ 5 3204
spec 32 112 8655
+ 17 6624
= 15665 25
refl 8637
law 15667
subst 15666 113 3204 15161 15668
+ 15660 1
+ 17 128
= 15670 15671
spec 8289 112 8290
spec 15672 1 15673
subst 15662 8637 15663 15669 15674
subst 15662 15663 15656 15664 15675
= 15657 13
spec 8786 5 8787
refl 159
law 15679
subst 15677 135 15567 15678 15680
subst 15659 15578 15656 15676 15681
subst 15658 159 15656 15682 15680
+ 3204 5
+ 15083 17
= 15685 1
+ 1 135
+ 5 133
= 15688 8
refl 15687
law 15690
subst 15689 135 15567 15678 15691
+ 15083 1
= 15693 8807
spec 22 112 8331
spec 15694 5 15695
subst 15686 15687 15656 15692 15696
= 15654 42
refl 15642
law 15699
subst 15698 113 3204 15161 15700
subst 15655 15684 15656 15697 15701
subst 15655 15656 159 15683 15702
subst 15655 159 18 2446 15703
mp 15643 15653 15704
mp 114 15641 15705
intro 15706
mp 132 2446 15707
intro 15708
gen 15709
mp 162 2446 15710
intro 15711
dne 15712
intro 15713
gen 15714
gen 15715
gen 15716
mp 167 15640 15717
intro 15718
* 240 112
+ 15720 1
= 15721 146
imp 15722 89
all 15723
imp 15724 89
* 457 127
+ 15726 1
= 15727 15720
imp 15728 89
all 15729
imp 15730 89
+ 9015 2604
+ 15720 15732
= 15733 146
spec 15729 15732 2446
+ 9038 64
+ 15726 15736
= 15737 3446
= 1 8177
refl 764
law 15740
subst 15739 764 127 2446 15741
subst 4849 127 764 15742 5011
* 8177 5
+ 9038 15744
+ 15726 15745
* 8177 1
= 15746 15747
= 1 6624
refl 113
law 15750
subst 15749 113 17 2446 15751
subst 8204 17 113 15752 8211
= 15746 1
+ 9015 9153
+ 4781 15755
+ 64 15756
* 764 113
* 8177 6624
= 1 15759
= 15759 1
+ 5 240
* 15762 3204
+ 17 457
* 15764 15083
= 15765 1
+ 64 9015
+ 4781 9153
+ 15767 15768
+ 3412 9038
* 127 457
+ 4420 15771
+ 15770 15772
= 15773 1
+ 9015 15768
+ 64 15775
+ 9038 15772
+ 3412 15777
= 15778 9056
+ 9038 8259
+ 4420 10401
= 15780 15781
spec 11433 4781 11434
spec 15782 9153 15783
refl 15776
law 15785
subst 15779 15775 15756 15784 15786
+ 15770 1
= 15788 15183
spec 9173 9015 9174
spec 15789 15768 15790
subst 15774 15776 15757 15787 15791
* 5 3204
* 240 3204
+ 15793 15794
* 17 15083
* 457 15083
+ 15796 15797
= 15798 1
+ 15767 15794
+ 15770 15797
= 15801 15788
= 15797 1
+ 8547 15720
+ 4428 15726
= 15805 1
+ 4781 15720
+ 4420 15726
= 15808 8259
spec 3423 112 3424
refl 15807
law 15811
subst 15809 15720 9153 15810 15812
+ 1 15726
= 15805 15814
refl 15804
law 15816
subst 15815 8547 4781 8871 15817
subst 15806 15807 15768 15813 15818
* 457 8
+ 4428 3395
= 15820 15821
* 494 8
+ 3456 3394
= 15823 15824
all 15825
spec 74 240 2446
spec 15826 1 15827
spec 15822 112 15828
subst 15803 15804 15768 15819 15829
refl 15800
law 15831
subst 15802 15794 15768 15830 15832
+ 1 15797
= 15798 15834
= 15796 1
+ 59 9015
+ 69 9038
= 15838 11253
refl 15837
law 15840
subst 15839 59 64 10461 15841
spec 8399 1 8400
spec 72 112 15843
subst 15836 15837 15767 15842 15844
refl 15795
law 15846
subst 15835 15793 15767 15845 15847
subst 15799 15800 15769 15833 15848
* 15764 1
+ 70 3395
= 15850 15851
* 135 1
+ 601 59
= 15853 15854
all 15855
spec 80 5 2446
spec 15856 240 15857
spec 15852 3204 15858
subst 15766 15795 15769 15849 15859
subst 15766 15769 15757 15792 15860
* 15762 113
* 15764 6624
= 15863 15850
refl 15862
law 15865
subst 15864 113 3204 15161 15866
* 1 6624
= 15759 15868
spec 8493 5 8494
refl 15758
law 15871
subst 15869 764 15762 15870 15872
subst 15761 15862 15763 15867 15873
subst 15761 15763 15757 15861 15874
subst 15760 15758 15757 15875 15872
+ 4781 9015
+ 64 15877
+ 9153 15878
+ 4420 9038
+ 3412 15880
+ 15771 15881
= 15882 1
+ 9153 15877
+ 64 15884
+ 15771 15880
+ 3412 15886
= 15887 9056
= 15886 1
+ 9153 9015
+ 4781 15890
+ 15771 9038
+ 4420 15892
= 15893 8259
+ 15771 1
+ 1 15771
= 15895 15896
spec 15 9153 2446
spec 15897 9015 15898
refl 15891
law 15900
subst 15894 15890 15755 15899 15901
+ 15771 8259
+ 4420 15895
= 15903 15904
* 240 494
+ 15906 8
+ 15906 1
+ 5 15908
= 15907 15909
all 15910
spec 34 9153 2446
spec 15911 4781 15912
spec 15905 9015 15913
subst 15889 15891 15756 15902 15914
refl 15885
law 15916
subst 15888 15884 15756 15915 15917
+ 15771 9056
+ 3412 15895
= 15919 15920
spec 15911 64 15912
spec 15921 15877 15922
subst 15883 15885 15757 15918 15923
* 764 1
+ 9015 15925
+ 9153 15926
+ 15771 15745
= 15928 15895
= 15745 1
+ 64 4781
+ 9015 15931
+ 3412 4420
+ 9038 15933
= 15934 1
+ 9015 4781
+ 64 15936
+ 9038 4420
+ 3412 15938
= 15939 9056
spec 11254 4781 11255
refl 15937
law 15942
subst 15940 15936 15877 15941 15943
spec 15184 4781 15185
subst 15935 15937 15878 15944 15945
= 15745 10401
= 15744 1
* 15762 1
* 15764 5
= 15950 1
+ 59 8547
+ 69 4428
= 15953 1
+ 64 8547
+ 3412 4428
= 15956 9056
refl 15955
law 15958
subst 15957 8547 4781 8871 15959
= 15953 8875
refl 15952
law 15962
subst 15961 59 64 10461 15963
subst 15954 15955 15931 15960 15964
spec 15852 1 15858
subst 15951 15952 15931 15965 15966
= 15744 64
refl 15925
law 15969
subst 15968 764 15762 15870 15970
subst 15948 15949 15931 15967 15971
refl 15926
law 15973
subst 15947 15925 15931 15972 15974
subst 15930 15932 15878 15946 15975
refl 15927
law 15977
subst 15929 15926 15878 15976 15978
+ 1 15745
= 15746 15980
+ 15720 15926
refl 15982
law 15983
subst 15981 15720 9153 15810 15984
subst 15754 15927 15879 15979 15985
subst 15754 15879 15757 15924 15986
subst 15754 15757 15758 15876 15987
subst 15748 113 17 15753 15988
subst 15738 764 127 15743 15989
mp 15734 15735 15990
intro 15991
mp 15731 2446 15992
intro 15993
gen 15994
mp 116 2446 15995
intro 15996
dne 15997
mp 15725 2446 15998
intro 15999
gen 16000
mp 131 2446 16001
intro 16002
dne 16003
intro 16004
intro 16005
gen 16006
gen 16007
gen 16008
gen 16009
mp 158 15719 16010
intro 16011
+ 1177 1
= 16013 133
imp 16014 89
all 16015
imp 16016 89
+ 457 127
+ 16018 1
= 16019 1177
imp 16020 89
all 16021
imp 16022 89
+ 1177 8
= 16024 133
spec 16021 8 2446
+ 16018 18
= 16027 3204
+ 8177 1
= 16027 16029
= 16027 1
+ 112 240
+ 5 16032
+ 1 16033
+ 764 113
+ 8177 6624
= 1 16036
= 16036 1
+ 15762 3204
+ 15764 15083
= 16040 1
+ 1 16032
+ 5 16042
spec 32 16032 8655
+ 240 3204
+ 5 16045
+ 457 15083
+ 17 16047
= 16048 25
= 16047 1
+ 1 1177
+ 5 16018
= 16052 8
spec 8493 112 8494
refl 16051
law 16055
subst 16053 1177 16032 16054 16056
+ 457 8
+ 5 1030
= 16058 16059
+ 494 8
+ 5 1673
= 16061 16062
all 16063
spec 34 240 2446
spec 16064 1 16065
spec 16060 112 16066
subst 16050 16051 16042 16057 16067
refl 16046
law 16069
subst 16049 16045 16042 16068 16070
+ 15764 1
+ 17 1030
= 16072 16073
spec 8289 240 8290
spec 16074 3204 16075
subst 16041 16046 16043 16071 16076
subst 16041 16043 16034 16044 16077
+ 15762 113
+ 15764 6624
= 16080 16072
refl 16079
law 16082
subst 16081 113 3204 15161 16083
+ 1 6624
= 16036 16085
refl 16035
law 16087
subst 16086 764 15762 15870 16088
subst 16038 16079 16039 16084 16089
subst 16038 16039 16034 16078 16090
subst 16037 16035 16034 16091 16088
+ 16032 13
+ 127 457
+ 16094 8340
= 16095 1
+ 1 15762
+ 112 16097
+ 5 15764
+ 127 16099
= 16100 1
+ 112 15762
+ 1 16102
+ 127 15764
+ 5 16104
= 16105 8
+ 127 25
= 16107 15671
spec 8798 5 8799
spec 16108 240 16109
refl 16103
law 16111
subst 16106 16102 16033 16110 16112
spec 8808 15762 8809
subst 16101 16103 16034 16113 16114
+ 240 13
+ 112 16116
+ 457 8340
+ 127 16118
= 16119 128
= 16118 1
+ 1 764
+ 5 8177
= 16123 8
refl 16122
law 16125
subst 16124 764 15762 15870 16126
spec 16060 5 16066
subst 16121 16122 16097 16127 16128
refl 16117
law 16130
subst 16120 16116 16097 16129 16131
+ 16094 1
+ 127 1030
= 16133 16134
+ 764 1
= 16136 8795
all 16137
spec 23 112 2446
spec 16138 240 16139
spec 16135 13 16140
subst 16096 16117 16098 16132 16141
subst 16096 16098 16034 16115 16142
+ 16032 8
+ 16094 18
= 16145 16133
refl 16144
law 16147
subst 16146 8 13 8597 16148
+ 1 18
= 16027 16150
refl 16024
law 16152
subst 16151 1177 16032 16054 16153
subst 16031 16144 16093 16149 16154
subst 16031 16093 16034 16143 16155
subst 16031 16034 16035 16092 16156
subst 16030 113 17 15753 16157
subst 16028 764 127 15743 16158
mp 16025 16026 16159
intro 16160
mp 16023 2446 16161
intro 16162
gen 16163
mp 116 2446 16164
intro 16165
dne 16166
mp 16017 2446 16167
intro 16168
gen 16169
mp 131 2446 16170
intro 16171
dne 16172
intro 16173
intro 16174
gen 16175
gen 16176
gen 16177
gen 16178
mp 145 16012 16179
intro 16180
= 8806 17
spec 12802 8 2446
+ 240 18
= 16184 1
= 16184 13
= 1 6509
subst 16187 6624 112 2446 6631
refl 112
law 16189
subst 10206 112 6624 16188 16190
+ 1 15083
+ 6509 5
= 1 16193
= 16193 1
+ 6812 5
= 16196 1
+ 5 4987
spec 32 127 8655
+ 17 764
= 16200 25
spec 8562 1 8563
refl 8807
law 16203
subst 16201 128 4987 16202 16204
+ 6812 1
+ 17 1791
= 16206 16207
spec 8289 127 8290
spec 16208 1 16209
subst 16197 8807 16198 16205 16210
subst 16197 16198 16192 16199 16211
= 16193 13
spec 8562 5 8563
refl 9105
law 16215
subst 16213 6624 15083 16214 16216
subst 16195 15693 16192 16212 16217
subst 16194 9105 16192 16218 16216
+ 127 13
+ 240 8340
= 16221 1
+ 5 6509
= 16223 8
refl 16085
law 16225
subst 16224 6624 15083 16214 16226
all 16060
spec 34 127 2446
spec 16228 1 16229
spec 8797 5 16230
subst 16222 16085 16192 16227 16231
= 16184 1791
refl 8806
law 16234
subst 16233 8 13 8597 16235
subst 16185 16220 16192 16232 16236
subst 16185 16192 9105 16219 16237
subst 16186 6624 112 16191 16238
subst 16185 113 17 15753 16239
mp 16182 16183 16240
intro 16241
mp 12804 2446 16242
intro 16243
gen 16244
mp 116 2446 16245
intro 16246
dne 16247
mp 3089 2446 16248
intro 16249
gen 16250
mp 116 2446 16251
intro 16252
dne 16253
intro 16254
intro 16255
gen 16256
gen 16257
gen 16258
mp 126 16181 16259
intro 16260
= 10971 1
spec 106 0 2446
= 10973 1
subst 16264 5 1 2446 10977
mp 16262 16263 16265
intro 16266
intro 16267
gen 16268
gen 16269
mp 111 16261 16270
intro 16271
= 10998 193
spec 100 51 2446
= 1 6
subst 16275 193 428 11017 15488
subst 11002 428 193 16276 11000
mp 16273 16274 16277
intro 16278
gen 16279
mp 103 16272 16280
intro 16281
spec 95 1 2446
spec 3 1 2446
mp 3 16283 16284
intro 16285
gen 16286
mp 98 16282 16287
intro 16288
= 11003 1
spec 90 0 2446
mp 16290 16291 11007
intro 16292
gen 16293
mp 93 16289 16294
intro 16295
* 69 193
* 17 221
= 16297 16298
imp 84 16299
all 16300
* 59 0
* 1 0
* 5 16303
= 16302 16304
ind 84
* 69 0
= 16307 1
* 5 0
* 17 0
= 16310 70
= 1 16309
mul0 1
law 16313
refl 16303
law 16315
subst 16312 16303 0 16314 16316
refl 16309
law 16318
subst 16311 0 16303 16317 16319
= 1 16310
mul0 5
law 16322
subst 16321 16309 0 16323 16319
subst 3323 16309 16304 16320 16324
mul0 59
law 16326
subst 16308 0 16304 16325 16327
mp 16305 16306 16328
* 657 6
= 16330 1
+ 82 69
* 657 5
+ 16333 657
= 16334 1
+ 83 69
+ 11676 657
= 16337 1
+ 59 5
* 17 16339
+ 69 17
* 112 16341
= 16342 601
= 1 15057
mulS 5 1
law 16345
refl 221
law 16347
subst 16344 221 16339 16346 16348
refl 16340
law 16350
subst 16343 16339 221 16349 16351
= 1 16342
+ 69 1
* 112 16354
+ 11676 601
= 16355 16356
spec 9241 59 9242
spec 16357 5 16358
subst 16353 16340 16336 16359 16351
subst 16338 16340 16298 16352 16360
= 16334 10755
refl 16332
law 16363
subst 16362 82 83 2446 16364
subst 16335 16336 16298 16361 16365
mulS 69 1
law 16367
subst 16331 16332 16298 16366 16368
intro 16369
gen 16370
mp 16301 16329 16371
gen 16372
gen 16373
mp 87 16296 16374
intro 16375
* 1573 5
= 16377 1
* 1 18
* 5 1573
= 16380 1
+ 10369 64
+ 9015 3412
= 16383 1
+ 70 64
+ 148 3412
+ 148 1
= 16386 16387
spec 66 1 2446
spec 65 5 16389
refl 16385
law 16391
subst 16388 64 59 16390 16392
= 16383 15137
spec 65 17 16389
refl 16382
law 16396
subst 16394 10369 70 16395 16397
subst 16384 16385 77 16393 16398
* 5 113
+ 9015 59
= 16400 16401
spec 73 17 8436
spec 16402 5 16403
subst 16381 16382 77 16399 16404
* 1573 1
* 1 1573
= 16406 16407
spec 66 18 2446
spec 16408 1 16409
subst 16378 16379 77 16405 16410
gen 16411
gen 16412
gen 16413
mp 81 16376 16414
intro 16415
* 17 15262
+ 69 220
= 16417 16418
imp 72 16419
all 16420
* 5 11003
+ 59 16309
= 16422 16423
ind 72
* 17 10971
= 16426 1
= 69 1
+ 59 0
+ 69 0
= 16430 16354
refl 16429
law 16432
subst 16431 0 16309 16324 16433
= 1 16430
add0 59
law 16436
subst 16435 16429 59 16437 16433
subst 16428 16429 16423 16434 16438
= 16426 70
refl 16422
law 16441
subst 16440 11003 1 11007 16442
subst 16427 59 16423 16439 16443
mp 16424 16425 16444
* 112 15281
= 16446 1
* 17 9
* 112 15279
= 16449 1
+ 68 17
* 112 18
+ 16452 112
= 16453 1
+ 71 17
+ 657 148
+ 16456 112
= 16457 1
+ 70 17
+ 69 16459
+ 148 112
+ 657 16461
+ 657 1
= 16462 16463
mulS 17 1
law 16465
subst 14977 220 16459 16466 14979
refl 16460
law 16468
subst 16464 16459 220 16467 16469
+ 16456 1
+ 657 16387
= 16471 16472
+ 2539 5
+ 16474 1
+ 2539 8
= 16475 16476
all 16477
spec 23 69 2446
spec 16478 70 16479
spec 16473 17 16480
subst 16458 16460 16418 16470 16481
= 16453 3204
refl 16451
law 16484
subst 16483 68 71 2446 16485
subst 16454 16455 16418 16482 16486
mulS 17 8
law 16488
subst 16450 16451 16418 16487 16489
= 16446 601
refl 16417
law 16492
subst 16491 15262 9 15284 16493
subst 16447 16448 16418 16490 16494
intro 16495
gen 16496
mp 16421 16445 16497
gen 16498
gen 16499
mp 75 16416 16500
intro 16501
= 221 13831
imp 65 16503
all 16504
= 16303 48
ind 65
= 16309 1
* 0 5
= 1 16509
spec 49 1 2446
refl 48
law 16512
subst 16510 48 0 16511 16513
subst 16508 0 48 16514 16314
mp 16506 16507 16515
= 15057 1
= 16341 1
+ 64 5
= 1 5944
spec 62 1 2446
spec 61 5 16521
refl 13831
law 16523
subst 16520 13831 16519 16522 16524
= 16341 42
refl 16339
law 16527
subst 16526 59 64 2446 16528
subst 16518 16519 13831 16525 16529
subst 16517 16339 13831 16530 16346
intro 16531
gen 16532
mp 16505 16516 16533
gen 16534
mp 67 16502 16535
intro 16536
* 6 193
+ 221 193
= 16538 16539
imp 61 16540
all 16541
+ 16303 0
= 13971 16543
ind 61
= 13975 1
+ 16309 0
= 1 16547
add0 16303
law 16549
refl 16543
law 16551
subst 16548 16543 16303 16550 16552
subst 3323 16303 16543 16553 16317
subst 16546 0 16543 16554 13979
mp 16544 16545 16555
* 168 6
= 16557 1
+ 377 168
= 16559 1
+ 60 6
+ 69 5
+ 16562 168
= 16563 1
+ 60 5
s 16565
+ 16562 17
s 16567
= 16568 1
+ 16339 1
s 16570
+ 16341 5
s 16572
= 16573 1
+ 16339 193
+ 16341 6
= 16576 15513
refl 16575
law 16578
subst 16577 16339 221 16349 16579
= 1 16576
addS 16339 1
law 16582
subst 16581 16575 16571 16583 16579
subst 16574 16575 16539 16580 16584
= 16568 193
+ 16562 1
+ 16354 5
= 16587 16588
+ 747 1
+ 16463 5
= 16590 16591
all 16592
spec 29 59 2446
spec 16593 1 16594
spec 16589 5 16595
refl 16566
law 16597
subst 16586 16565 16570 16596 16598
subst 16569 16571 16539 16585 16599
addS 60 5
law 16601
subst 16564 16566 16539 16600 16602
= 16559 15517
subst 16604 58 60 2446 14099
subst 16560 16561 16539 16603 16605
mulS 6 1
law 16607
subst 16558 14097 16539 16606 16608
intro 16609
gen 16610
mp 16542 16556 16611
gen 16612
mp 63 16537 16613
intro 16614
* 51 193
= 16616 193
imp 56 16617
all 16618
* 51 0
= 16620 0
ind 56
mul0 51
law 16623
mp 16621 16622 16624
* 51 6
= 16626 1
+ 55 51
+ 358 51
= 16629 1
+ 55 0
s 16631
+ 358 0
s 16633
= 16634 1
s 55
= 359 193
refl 16636
law 16638
subst 16637 55 1 2446 16639
= 16634 193
add0 55
law 16642
refl 16632
law 16644
subst 16641 16631 55 16643 16645
subst 16635 16636 193 16640 16646
addS 55 0
law 16648
subst 16630 16632 193 16647 16649
mulS 51 1
law 16651
subst 16627 16628 193 16650 16652
intro 16653
gen 16654
mp 16619 16625 16655
mp 57 16615 16656
intro 16657
= 8382 1
+ 16303 1
+ 16309 5
= 16661 1
= 16661 13
refl 16660
law 16664
subst 16663 16303 0 16314 16665
subst 16662 2 1 16284 16666
mulS 1 0
law 16668
subst 16659 16660 1 16667 16669
gen 16670
mp 54 16658 16671
intro 16672
* 0 193
= 16674 0
imp 49 16675
all 16676
* 0 0
= 16678 0
ind 49
mul0 0
law 16681
mp 16679 16680 16682
* 0 6
= 16684 1
+ 48 0
+ 16509 0
= 16687 1
add0 48
law 16689
subst 16688 48 0 2446 16690
mulS 0 1
law 16692
subst 16685 16686 0 16691 16693
intro 16694
gen 16695
mp 16677 16683 16696
mp 50 16673 16697
intro 16698
= 113 25
imp 16700 3310
= 128 8
imp 16702 14990
all 16703
spec 40 17 2446
spec 16704 5 16705
spec 16701 1 16706
= 135 1
= 15567 1
spec 14 5 10999
subst 16709 13 8 16710 2446
subst 16708 42 8 16711 15603
mp 36 16707 16712
intro 16713
gen 16714
gen 16715
gen 16716
mp 47 16699 16717
intro 16718
+ 17 193
= 16720 15262
imp 16721 37
imp 38 16722
all 16723
= 10971 11003
imp 16725 104
ind 38
subst 16264 11003 1 11007 2446
subst 2566 10971 1 16728 15529
intro 16729
mp 16726 16727 16730
= 15562 9
inj 25 8
law 16733
+ 112 6
= 16735 1
subst 16736 15262 9 15284 2446
= 1 16735
addS 17 1
law 16739
refl 16720
law 16741
subst 16738 16720 15562 16740 16742
subst 15565 16720 9 16737 16743
mp 16732 16734 16744
mp 36 2446 16745
intro 16746
intro 16747
gen 16748
mp 16724 16731 16749
gen 16750
gen 16751
mp 41 16719 16752
intro 16753
+ 112 18
= 16755 1
+ 1573 5
= 16757 1
+ 8340 1
+ 17 112
+ 16760 1
= 16761 9083
spec 8289 17 8290
spec 16762 1 16763
= 16757 13
spec 6815 5 6816
refl 19
law 16767
subst 16765 18 8340 16766 16768
subst 16758 16759 31 16764 16769
= 1 16757
+ 1573 1
= 16772 9082
spec 9107 5 9108
spec 16773 1 16774
subst 16771 19 20 16775 16768
subst 16756 19 31 16770 16776
gen 16777
gen 16778
gen 16779
mp 35 16754 16780
intro 16781
+ 17 13
+ 135 17
= 1 16784
spec 9107 1 9108
spec 8288 5 16786
refl 26
law 16788
subst 16785 26 16783 16787 16789
= 16755 113
refl 20
law 16792
subst 16791 8 13 8597 16793
subst 16756 16783 26 16790 16794
subst 16758 20 26 16795 16775
gen 16796
gen 16797
gen 16798
mp 30 16782 16799
intro 16800
+ 18 193
+ 17 15262
= 16802 16803
imp 21 16804
all 16805
+ 8 0
+ 5 11003
= 16807 16808
ind 21
+ 18 0
= 16811 1
= 1 10971
refl 11003
law 16814
subst 16813 11003 1 11007 16815
refl 8
law 16817
subst 3203 1 11003 16816 16818
add0 8
law 16820
subst 16812 8 16808 16819 16821
mp 16809 16810 16822
+ 1573 6
= 16824 1
s 19
s 16757
= 16827 1
s 20
s 16755
= 16830 1
+ 17 9
+ 112 15279
= 16833 113
refl 16832
law 16835
subst 16834 9 15262 15287 16836
= 1 16833
addS 17 8
law 16839
subst 16838 16832 16829 16840 16836
subst 16831 16832 16803 16837 16841
= 16827 193
refl 16826
law 16844
subst 16843 19 20 2446 16845
subst 16828 16829 16803 16842 16846
addS 18 1
law 16848
subst 16825 16826 16803 16847 16849
intro 16850
gen 16851
mp 16806 16823 16852
gen 16853
gen 16854
mp 24 16801 16855
intro 16856
= 15262 10941
imp 14 16858
all 16859
= 11003 2
ind 14
+ 0 5
= 1 16863
refl 2
law 16865
subst 16864 2 1 16284 16866
subst 16262 1 2 16867 11007
mp 16861 16862 16868
s 13
= 1 10944
spec 11 1 2446
spec 10 5 16872
subst 16871 10941 16870 16873 11019
= 15279 193
refl 9
law 16876
subst 16875 8 13 2446 16877
subst 15280 16870 10941 16874 16878
subst 15525 9 10941 16879 15284
intro 16880
gen 16881
mp 16860 16869 16882
gen 16883
mp 16 16857 16884
intro 16885
+ 6 193
s 15262
= 16887 16888
imp 10 16889
all 16890
+ 193 0
= 16892 11004
ind 10
+ 6 0
= 16895 1
subst 15466 1 11003 16816 15488
add0 193
law 16898
subst 16896 193 11004 16897 16899
mp 16893 16894 16900
+ 168 6
= 16902 1
s 7
s 10947
= 16905 1
s 9
s 15279
= 16908 193
refl 16907
law 16910
subst 16909 9 15262 15287 16911
= 16905 193
refl 16904
law 16914
subst 16913 7 9 2446 16915
subst 16906 16907 16888 16912 16916
addS 6 1
law 16918
subst 16903 16904 16888 16917 16919
intro 16920
gen 16921
mp 16891 16901 16922
gen 16923
mp 12 16886 16924
intro 16925
+ 0 193
= 16927 193
imp 3 16928
all 16929
+ 0 0
= 16931 0
ind 3
add0 0
law 16934
mp 16932 16933 16935
+ 0 6
= 16937 1
s 2
s 16863
= 16940 193
refl 16939
law 16942
subst 16941 2 1 2446 16943
addS 0 1
law 16945
subst 16938 16939 193 16944 16946
intro 16947
gen 16948
mp 16930 16936 16949
mp 4 16926 16950"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n8) = (n0 + n1))) → ((((∀ n9 : Nat, ((((n0 + n1) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n4) = (n0 + n1))) → ((((∀ n6 : Nat, ((((n0 + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n4) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n3 * n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + n1))) → (((Nat.succ 0) + n8) = (n0 + n1))) ∧ ((∃ n9 : Nat, (((n0 + n1) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n2 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + n1))) → (((Nat.succ 0) + n4) = (n0 + n1))) ∧ ((∃ n6 : Nat, (((n0 + n1) + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n4)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n4) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (n2 = (n3 * n5)))))))))))) :=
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
