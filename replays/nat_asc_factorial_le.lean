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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
* 10 3
s 13
= 12 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 10
= 0 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 0
+ 28 1
v n11
= 29 30
imp 31 5
all 32
imp 33 5
s 3
+ 35 1
v n3
* 28 37
s 38
= 36 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 3
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
* 28 3
s 54
+ 55 1
s 28
* 57 37
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 54
= 44 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 1
v n9
s 79
* 80 3
s 81
= 78 82
imp 83 5
all 84
imp 85 5
* 1 82
+ 87 44
= 0 88
imp 89 5
all 90
imp 91 5
imp 92 5
imp 86 93
imp 94 5
imp 95 5
imp 76 96
imp 97 5
imp 98 5
imp 27 99
imp 100 5
imp 101 5
all 102
imp 103 5
imp 104 5
all 105
imp 106 5
+ 10 1
v n7
v n8
+ 109 110
= 108 111
imp 112 5
all 113
imp 114 5
v n6
+ 116 109
= 108 117
imp 115 118
+ 111 1
= 120 10
imp 121 5
all 122
imp 123 5
= 1 9
imp 124 125
imp 126 5
imp 119 127
imp 128 5
= 36 110
imp 130 5
all 131
imp 132 5
= 3 9
imp 133 134
+ 110 1
= 136 3
imp 137 5
all 138
imp 139 5
+ 30 37
= 141 44
= 29 79
imp 143 5
all 144
imp 145 5
imp 146 73
all 147
all 148
v n5
s 150
+ 151 1
s 109
* 153 3
s 154
= 152 155
imp 156 5
all 157
imp 158 5
* 1 155
+ 160 150
= 0 161
imp 162 5
all 163
imp 164 5
imp 165 5
imp 159 166
imp 167 5
imp 168 5
imp 149 169
imp 170 5
imp 171 5
imp 27 172
imp 173 5
imp 174 5
all 175
imp 176 5
imp 177 5
all 178
imp 179 5
v n16
= 29 181
imp 182 5
all 183
imp 184 5
imp 185 73
all 186
all 187
v n14
s 189
* 190 3
s 191
= 78 192
imp 193 5
all 194
imp 195 5
* 1 192
+ 197 44
= 0 198
imp 199 5
all 200
imp 201 5
imp 202 5
imp 196 203
imp 204 5
imp 205 5
imp 188 206
imp 207 5
imp 208 5
imp 27 209
imp 210 5
imp 211 5
all 212
imp 213 5
imp 214 5
all 215
imp 216 5
= 29 110
imp 218 5
all 219
imp 220 5
imp 221 73
all 222
all 223
s 37
+ 225 1
s 116
* 227 3
s 228
= 226 229
imp 230 5
all 231
imp 232 5
* 1 229
+ 234 37
= 0 235
imp 236 5
all 237
imp 238 5
imp 239 5
imp 233 240
imp 241 5
imp 242 5
imp 224 243
imp 244 5
imp 245 5
imp 27 246
imp 247 5
imp 248 5
all 249
imp 250 5
imp 251 5
all 252
imp 253 5
* 3 1
* 255 150
= 256 0
imp 257 5
imp 254 258
imp 259 5
imp 260 5
imp 217 261
imp 262 5
imp 263 5
imp 180 264
imp 265 5
imp 266 5
imp 142 267
imp 268 5
imp 269 5
all 270
imp 271 5
imp 272 5
all 273
imp 274 5
imp 275 5
all 276
imp 277 5
imp 278 5
all 279
imp 280 5
imp 140 281
imp 282 5
imp 135 283
imp 284 5
imp 285 5
imp 129 286
imp 287 5
imp 288 5
all 289
imp 290 5
= 37 255
imp 292 5
imp 291 293
imp 294 5
imp 295 5
imp 107 296
imp 297 5
imp 298 5
all 299
imp 300 5
imp 301 5
all 302
imp 303 5
+ 116 110
= 108 305
imp 306 5
all 307
imp 308 5
+ 150 109
= 108 310
imp 309 311
+ 305 1
= 313 10
imp 314 5
all 315
imp 316 5
imp 317 125
imp 318 5
imp 312 319
imp 320 5
imp 321 286
imp 322 5
imp 323 5
all 324
imp 325 5
= 0 255
imp 327 5
imp 326 328
imp 329 5
imp 330 5
imp 107 331
imp 332 5
imp 333 5
all 334
imp 335 5
imp 336 5
all 337
imp 338 5
imp 339 8
imp 304 340
all 341
all 342
imp 8 343
all 344
all 345
all 346"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
imp 1101 191
imp 1184 1618
imp 2044 89
imp 2045 89
imp 1147 2046
imp 2047 89
imp 2048 89
imp 1110 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1108 2063
imp 2064 89
imp 2043 2065
imp 2066 89
= 127 59
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
imp 1094 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 633 974
imp 2081 89
all 2082
imp 2083 89
+ 979 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 972 2093
imp 2094 89
imp 2095 89
imp 247 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1460 191
imp 1538 1618
imp 2106 89
imp 2107 89
imp 1503 2108
imp 2109 89
imp 2110 89
imp 1468 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1466 2125
imp 2126 89
imp 2105 2127
imp 2128 89
= 17 59
imp 2129 2130
imp 2104 2131
imp 2080 2132
all 2133
all 2134
all 2135
all 2136
all 2137
= 17 0
imp 1648 2139
* 59 583
= 2141 17
imp 2142 89
imp 999 2143
imp 2144 89
imp 2145 89
imp 1614 2146
imp 2147 89
imp 2148 89
imp 1685 2149
imp 2150 89
imp 2151 89
imp 1650 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 638 2166
imp 2167 89
imp 2140 2168
imp 2169 89
= 17 8
imp 1642 2171
imp 1568 2172
imp 2170 2173
all 2174
all 2175
all 2176
all 2177
all 2178
= 1973 112
imp 2180 89
all 2181
imp 2182 89
imp 2183 191
= 113 632
imp 2185 89
all 2186
imp 2187 89
= 1771 938
imp 2007 1848
imp 2190 89
imp 2191 89
imp 2189 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2188 2206
imp 2207 89
imp 2184 2208
imp 2209 89
imp 2210 108
imp 1844 2211
all 2212
all 2213
all 2214
all 2215
+ 435 17
s 2217
+ 2218 1
= 2219 127
imp 2220 89
all 2221
imp 2222 89
imp 2223 191
= 128 2217
imp 2225 89
all 2226
imp 2227 89
+ 761 435
= 1467 2229
+ 1119 894
= 169 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 286
all 2236
all 2237
+ 1035 761
s 2239
* 2240 5
s 2241
= 902 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 435
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
imp 2238 2256
imp 2257 89
imp 2258 89
imp 247 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 2108
imp 2268 89
imp 2269 89
imp 2230 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2228 2284
imp 2285 89
imp 2224 2286
imp 2287 89
imp 2288 121
all 2289
all 2290
imp 1756 2291
all 2292
all 2293
all 2294
= 902 112
imp 2296 89
all 2297
imp 2298 89
imp 2299 1461
= 113 435
imp 2301 89
all 2302
imp 2303 89
= 1771 761
imp 1503 1823
imp 2306 89
imp 2307 89
imp 2305 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2304 2322
imp 2323 89
imp 2300 2324
imp 2325 89
imp 1869 108
imp 2326 2327
all 2328
all 2329
imp 117 2330
all 2331
all 2332
all 2333
+ 844 1
= 2335 590
imp 2336 89
all 2337
imp 2338 89
imp 2339 191
+ 590 1
= 2341 583
imp 2342 89
all 2343
imp 2344 89
+ 894 112
= 2346 794
= 902 1159
imp 2348 89
all 2349
imp 2350 89
+ 1164 435
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 89
imp 1155 2360
imp 2361 89
imp 2362 89
imp 247 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
= 633 1122
imp 2372 89
all 2373
imp 2374 89
+ 1127 127
= 17 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2375 2381
imp 2382 89
imp 2383 89
imp 1118 2384
imp 2385 89
imp 2386 89
imp 247 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 1618
imp 2396 89
imp 2397 89
imp 2371 2398
imp 2399 89
imp 2400 89
imp 2347 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2345 2415
imp 2416 89
imp 2340 2417
imp 2418 89
= 112 59
imp 2420 89
imp 2419 2421
imp 2422 89
imp 2423 89
imp 1820 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
= 902 590
imp 2433 89
all 2434
imp 2435 89
imp 2436 191
= 2341 435
imp 2438 89
all 2439
imp 2440 89
= 2346 761
imp 1503 2398
imp 2443 89
imp 2444 89
imp 2442 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2441 2459
imp 2460 89
imp 2437 2461
imp 2462 89
imp 2130 89
imp 2463 2464
imp 2465 89
imp 2466 89
imp 1820 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 108
imp 2432 2476
all 2477
all 2478
imp 108 2479
all 2480
all 2481
all 2482
imp 446 201
imp 117 191
imp 2485 89
imp 2484 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
all 2491
all 2492
= 302 892
imp 2494 89
all 2495
imp 2496 89
+ 112 17
= 302 2498
imp 2497 2499
+ 892 1
= 2501 51
imp 2502 89
all 2503
imp 2504 89
imp 2505 191
imp 2506 89
imp 2500 2507
imp 2508 89
imp 494 1461
= 1771 127
imp 1258 1823
imp 2512 89
imp 2513 89
imp 2511 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 121 2528
imp 2529 89
imp 2510 2530
imp 2531 89
imp 2532 89
imp 2509 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
all 2541
all 2542
= 18 112
imp 1770 2544
imp 132 1461
imp 2546 89
imp 2545 2547
imp 2548 89
imp 1770 443
imp 132 191
imp 2551 89
imp 2550 2552
imp 2553 89
imp 2554 104
imp 2549 2555
all 2556
all 2557
all 2558
all 2559
= 302 1686
imp 2561 89
all 2562
imp 2563 89
imp 2564 2494
+ 1686 1
= 2566 51
imp 2567 89
all 2568
imp 2569 89
imp 2570 191
imp 2571 89
imp 2565 2572
imp 2573 89
= 7 127
imp 2575 89
all 2576
imp 2577 89
imp 2578 2139
= 1467 127
imp 1538 2146
imp 2581 89
imp 2582 89
imp 1258 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 706 2600
imp 2601 89
imp 2579 2602
imp 2603 89
imp 2604 89
imp 2574 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2509 2532
imp 2610 2611
all 2612
all 2613
all 2614
all 2615
imp 2578 1461
imp 1258 1547
imp 2618 89
imp 2619 89
imp 2580 2620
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
imp 706 2634
imp 2635 89
imp 2617 2636
imp 2637 89
imp 2638 89
imp 2574 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 104
imp 2610 2645
all 2646
all 2647
all 2648
all 2649
+ 761 590
= 302 2651
imp 2652 89
all 2653
imp 2654 89
+ 590 583
= 302 2656
imp 2655 2657
+ 2651 1
= 2659 51
imp 2660 89
all 2661
imp 2662 89
imp 2663 191
imp 2664 89
imp 2658 2665
imp 2666 89
= 7 590
imp 2668 89
all 2669
imp 2670 89
imp 2671 1461
= 2341 5
imp 2673 89
all 2674
imp 2675 89
= 2346 127
imp 2395 1544
imp 2678 89
imp 2679 89
imp 1258 2680
imp 2681 89
imp 2682 89
imp 2677 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2676 2697
imp 2698 89
imp 2672 2699
imp 2700 89
imp 2701 89
imp 2667 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 2069
imp 2708 89
imp 2709 89
imp 1094 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
+ 583 435
= 302 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 2561
+ 2719 1
= 2725 51
imp 2726 89
all 2727
imp 2728 89
imp 2729 191
imp 2730 89
imp 2724 2731
imp 2732 89
= 7 435
imp 2734 89
all 2735
imp 2736 89
imp 2737 1461
+ 435 1
= 2739 5
imp 2740 89
all 2741
imp 2742 89
+ 761 112
= 2744 127
= 633 1478
imp 2746 89
all 2747
imp 2748 89
+ 1483 127
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
imp 1475 2758
imp 2759 89
imp 2760 89
imp 247 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 1544
imp 2770 89
imp 2771 89
imp 1258 2772
imp 2773 89
imp 2774 89
imp 2745 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2743 2789
imp 2790 89
imp 2738 2791
imp 2792 89
imp 2793 89
imp 2733 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 2130
imp 2104 2800
imp 2718 2801
all 2802
all 2803
all 2804
all 2805
all 2806
imp 2657 89
all 2808
imp 2809 89
imp 2810 2720
+ 2656 1
= 2812 51
imp 2813 89
all 2814
imp 2815 89
imp 2816 191
imp 2817 89
imp 2811 2818
imp 2819 89
= 7 583
imp 2821 89
all 2822
imp 2823 89
imp 2824 1461
= 1104 5
imp 2826 89
all 2827
imp 2828 89
= 1109 127
imp 1184 1544
imp 2831 89
imp 2832 89
imp 1258 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2829 2850
imp 2851 89
imp 2825 2852
imp 2853 89
imp 2854 89
imp 2820 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 2421
imp 2861 89
imp 2862 89
imp 965 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 736 435
imp 2872 89
all 2873
imp 2874 89
imp 2875 191
= 2739 112
imp 2877 89
all 2878
imp 2879 89
= 2744 583
imp 2769 1618
imp 2882 89
imp 2883 89
imp 1070 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2880 2901
imp 2902 89
imp 2876 2903
imp 2904 89
imp 2905 2421
imp 2906 89
imp 2907 89
imp 965 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2509 2916
imp 2871 2917
all 2918
all 2919
all 2920
all 2921
imp 201 2488
all 2923
all 2924
all 2925
= 633 0
imp 2927 89
all 2928
imp 2929 89
imp 2930 191
= 2 127
imp 2932 89
all 2933
imp 2934 89
= 1233 590
imp 1282 1618
imp 2937 89
imp 2938 89
imp 1796 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2935 2956
imp 2957 89
imp 2931 2958
imp 2959 89
imp 2960 2464
imp 2961 89
imp 2962 89
imp 1282 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 1342
all 2972
all 2973
+ 435 0
= 302 2975
imp 2976 89
all 2977
imp 2978 89
+ 127 0
= 302 2980
imp 2979 2981
+ 2975 1
= 2983 51
imp 2984 89
all 2985
imp 2986 89
imp 2987 191
imp 2988 89
imp 2982 2989
imp 2990 89
imp 1230 1461
imp 1282 1544
imp 2993 89
imp 2994 89
imp 1258 2995
imp 2996 89
imp 2997 89
imp 1234 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 97 3012
imp 3013 89
imp 2992 3014
imp 3015 89
imp 3016 89
imp 2991 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 2464
imp 3023 89
imp 3024 89
imp 1282 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 1342
all 3034
all 3035
imp 1102 89
hyp
= 435 193
imp 3039 89
all 3040
spec 198 127 3038
mp 3037 3042 3038
s 1771
+ 3044 1
= 3045 761
imp 3046 89
all 3047
imp 3048 89
imp 3049 191
+ 761 1
= 3051 1771
imp 3052 89
all 3053
imp 3054 89
+ 1035 112
+ 794 583
= 3056 3057
+ 1148 1035
= 169 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 286
all 3064
all 3065
+ 1156 794
s 3067
* 3068 5
s 3069
= 902 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 435
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
imp 3083 89
imp 3066 3084
imp 3085 89
imp 3086 89
imp 247 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
v n16
= 169 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 286
all 3101
all 3102
s 1148
* 3104 5
s 3105
= 633 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 127
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
imp 3119 89
imp 3103 3120
imp 3121 89
imp 3122 89
imp 247 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 1618
imp 3132 89
imp 3133 89
imp 3095 3134
imp 3135 89
imp 3136 89
imp 3058 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3055 3151
imp 3152 89
imp 3050 3153
imp 3154 89
imp 3155 2421
imp 3156 89
imp 3157 89
imp 1538 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
s 1467
+ 3167 1
= 3168 761
imp 3169 89
all 3170
imp 3171 89
imp 3172 191
= 3051 1467
imp 3174 89
all 3175
imp 3176 89
+ 894 583
= 3056 3178
+ 1111 1035
= 169 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 286
all 3185
all 3186
+ 1119 794
s 3188
* 3189 5
s 3190
= 902 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 435
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 89
imp 3187 3205
imp 3206 89
imp 3207 89
imp 247 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 3134
imp 3217 89
imp 3218 89
imp 3179 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3177 3233
imp 3234 89
imp 3173 3235
imp 3236 89
imp 3237 2069
imp 3238 89
imp 3239 89
imp 1538 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
+ 761 127
s 3249
+ 3250 1
= 3251 794
imp 3252 89
all 3253
imp 3254 89
imp 3255 191
+ 794 1
= 3257 3249
imp 3258 89
all 3259
imp 3260 89
+ 1156 112
+ 1035 590
= 3262 3263
+ 3096 1156
= 169 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 286
all 3270
all 3271
+ 1148 894
s 3273
* 3274 5
s 3275
= 902 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 435
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3289 89
imp 3272 3290
imp 3291 89
imp 3292 89
imp 247 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
v n17
= 169 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 286
all 3307
all 3308
s 1111
* 3310 5
s 3311
= 633 3312
imp 3313 89
all 3314
imp 3315 89
* 1 3312
+ 3317 127
= 17 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3316 3323
imp 3324 89
imp 3325 89
imp 3309 3326
imp 3327 89
imp 3328 89
imp 247 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 1618
imp 3338 89
imp 3339 89
imp 3301 3340
imp 3341 89
imp 3342 89
imp 3264 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3261 3357
imp 3358 89
imp 3256 3359
imp 3360 89
= 435 59
imp 3362 89
imp 3361 3363
imp 3364 89
imp 3365 89
imp 2769 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
+ 590 127
s 3375
+ 3376 1
= 3377 794
imp 3378 89
all 3379
imp 3380 89
imp 3381 191
= 3257 3375
imp 3383 89
all 3384
imp 3385 89
+ 894 590
= 3262 3387
+ 1111 1156
= 169 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 286
all 3394
all 3395
s 2231
* 3397 5
s 3398
= 902 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 435
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
imp 3412 89
imp 3396 3413
imp 3414 89
imp 3415 89
imp 247 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 3340
imp 3425 89
imp 3426 89
imp 3388 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3386 3441
imp 3442 89
imp 3382 3443
imp 3444 89
imp 3445 2464
imp 3446 89
imp 3447 89
imp 2769 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 706
imp 3374 3457
+ 794 435
s 3459
+ 3460 1
= 3461 894
imp 3462 89
all 3463
imp 3464 89
imp 3465 191
+ 894 1
= 3467 3459
imp 3468 89
all 3469
imp 3470 89
+ 1119 112
+ 1156 761
= 3472 3473
+ 3302 1119
= 169 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 286
all 3480
all 3481
s 3180
* 3483 5
s 3484
= 902 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 435
= 17 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
imp 3498 89
imp 3482 3499
imp 3500 89
imp 3501 89
imp 247 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
v n18
= 169 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 286
all 3516
all 3517
s 3096
* 3519 5
s 3520
= 633 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 127
= 17 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
imp 3534 89
imp 3518 3535
imp 3536 89
imp 3537 89
imp 247 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 1618
imp 3547 89
imp 3548 89
imp 3510 3549
imp 3550 89
imp 3551 89
imp 3474 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3471 3566
imp 3567 89
imp 3466 3568
imp 3569 89
imp 3570 2421
imp 3571 89
imp 3572 89
imp 1184 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
s 2229
+ 3582 1
= 3583 894
imp 3584 89
all 3585
imp 3586 89
imp 3587 191
= 3467 2229
imp 3589 89
all 3590
imp 3591 89
= 3472 2239
+ 3096 1119
= 169 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 286
all 3599
all 3600
s 3059
* 3602 5
s 3603
= 902 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 435
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
imp 3601 3618
imp 3619 89
imp 3620 89
imp 247 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 3549
imp 3630 89
imp 3631 89
imp 3593 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3592 3646
imp 3647 89
imp 3588 3648
imp 3649 89
imp 3650 2464
imp 3651 89
imp 3652 89
imp 1184 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 108
imp 3581 3662
all 3663
+ 546 1
+ 127 5
= 3665 3666
imp 3667 89
all 3668
imp 3669 89
+ 583 17
+ 3671 1
= 3672 5
imp 3673 89
all 3674
imp 3675 89
s 3178
+ 3677 1
= 3678 1035
imp 3679 89
all 3680
imp 3681 89
imp 3682 191
+ 1035 1
= 3684 3178
imp 3685 89
all 3686
imp 3687 89
+ 1148 112
= 3689 3188
+ 3511 1148
= 169 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 286
all 3696
all 3697
s 3265
* 3699 5
s 3700
= 902 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 435
= 17 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
imp 3714 89
imp 3698 3715
imp 3716 89
imp 3717 89
imp 247 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
v n19
= 169 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 286
all 3732
all 3733
s 3302
* 3735 5
s 3736
= 633 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 127
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3734 3751
imp 3752 89
imp 3753 89
imp 247 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 1618
imp 3763 89
imp 3764 89
imp 3726 3765
imp 3766 89
imp 3767 89
imp 3690 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3688 3782
imp 3783 89
imp 3683 3784
imp 3785 89
imp 3786 2421
imp 3787 89
imp 3788 89
imp 2395 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
= 902 1035
imp 3798 89
all 3799
imp 3800 89
imp 3801 191
= 3684 435
imp 3803 89
all 3804
imp 3805 89
= 3689 761
imp 1503 3765
imp 3808 89
imp 3809 89
imp 3807 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3806 3824
imp 3825 89
imp 3802 3826
imp 3827 89
imp 3828 2464
imp 3829 89
imp 3830 89
imp 2395 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 108
imp 3797 3840
all 3841
all 3842
imp 3676 3843
= 2335 1156
imp 3845 89
all 3846
imp 3847 89
imp 3848 191
+ 1156 1
= 3850 583
imp 3851 89
all 3852
imp 3853 89
+ 1111 112
= 3855 794
v n20
= 169 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 286
all 3862
all 3863
s 3511
* 3865 5
s 3866
= 633 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 127
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 89
imp 3864 3881
imp 3882 89
imp 3883 89
imp 247 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 1618
imp 3893 89
imp 3894 89
imp 2371 3895
imp 3896 89
imp 3897 89
imp 3856 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3854 3912
imp 3913 89
imp 3849 3914
imp 3915 89
imp 3916 2421
imp 3917 89
imp 3918 89
imp 3131 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
= 902 1156
imp 3928 89
all 3929
imp 3930 89
imp 3931 191
= 3850 435
imp 3933 89
all 3934
imp 3935 89
= 3855 761
imp 1503 3895
imp 3938 89
imp 3939 89
imp 3937 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3936 3954
imp 3955 89
imp 3932 3956
imp 3957 89
imp 3958 2464
imp 3959 89
imp 3960 89
imp 3131 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 108
imp 3927 3970
all 3971
all 3972
imp 108 3973
all 3974
spec 2482 435 3038
spec 3975 128 3976
spec 3844 113 3977
= 2739 127
imp 3979 89
all 3980
imp 3981 89
= 1104 435
imp 3983 89
all 3984
imp 3985 89
= 3672 546
imp 3987 89
all 3988
imp 3989 89
imp 108 3990
imp 3986 3991
+ 590 17
+ 3993 1
+ 583 5
= 3994 3995
imp 3996 89
all 3997
imp 3998 89
imp 108 3999
imp 2345 4000
all 4001
= 3051 112
imp 4003 89
all 4004
imp 4005 89
+ 761 17
+ 4007 1
= 4008 135
imp 4009 89
all 4010
imp 4011 89
imp 108 4012
imp 4006 4013
all 4014
all 4015
spec 144 127 3038
spec 4016 112 4017
spec 4002 1 4018
spec 3992 1 4019
mp 3982 4020 3038
spec 92 1 3038
mp 92 4021 4022
mp 3670 3978 4023
spec 3664 17 4024
spec 3458 5 4025
+ 435 583
= 302 4027
imp 4028 89
all 4029
imp 4030 89
+ 51 128
+ 127 435
= 4032 4033
imp 4031 4034
+ 4027 1
= 4036 51
imp 4037 89
all 4038
imp 4039 89
= 128 0
imp 4040 4041
imp 4042 89
imp 4035 4043
imp 4044 89
+ 761 794
= 302 4046
imp 4047 89
all 4048
imp 4049 89
+ 590 761
= 302 4051
imp 4050 4052
+ 4046 1
= 4054 51
imp 4055 89
all 4056
imp 4057 89
imp 4058 191
imp 4059 89
imp 4053 4060
imp 4061 89
= 7 794
imp 4063 89
all 4064
imp 4065 89
imp 4066 1461
= 3257 5
imp 4068 89
all 4069
imp 4070 89
= 3262 127
imp 3337 1544
imp 4073 89
imp 4074 89
imp 1258 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4071 4092
imp 4093 89
imp 4067 4094
imp 4095 89
imp 4096 89
imp 4062 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 2069
imp 4103 89
imp 4104 89
imp 1538 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
+ 794 894
= 302 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 4047
+ 4114 1
= 4120 51
imp 4121 89
all 4122
imp 4123 89
imp 4124 191
imp 4125 89
imp 4119 4126
imp 4127 89
= 7 894
imp 4129 89
all 4130
imp 4131 89
imp 4132 1461
= 3467 5
imp 4134 89
all 4135
imp 4136 89
= 3472 127
imp 3546 1544
imp 4139 89
imp 4140 89
imp 1258 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4137 4158
imp 4159 89
imp 4133 4160
imp 4161 89
imp 4162 89
imp 4128 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 3363
imp 4169 89
imp 4170 89
imp 2769 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
+ 583 590
= 302 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 4028
+ 4180 1
= 4186 51
imp 4187 89
all 4188
imp 4189 89
imp 4190 191
imp 4191 89
imp 4185 4192
imp 4193 89
= 736 794
imp 4195 89
all 4196
imp 4197 89
imp 4198 191
= 3257 112
imp 4200 89
all 4201
imp 4202 89
= 3262 583
imp 1070 3340
imp 4205 89
imp 4206 89
imp 4204 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4203 4221
imp 4222 89
imp 4199 4223
imp 4224 89
imp 4225 3363
imp 4226 89
imp 4227 89
imp 2769 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4194 4236
imp 4179 4237
+ 894 1035
= 302 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 4115
+ 4239 1
= 4245 51
imp 4246 89
all 4247
imp 4248 89
imp 4249 191
imp 4250 89
imp 4244 4251
imp 4252 89
= 7 1035
imp 4254 89
all 4255
imp 4256 89
imp 4257 1461
= 3684 5
imp 4259 89
all 4260
imp 4261 89
= 3689 127
imp 3762 1544
imp 4264 89
imp 4265 89
imp 1258 4266
imp 4267 89
imp 4268 89
imp 4263 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4262 4283
imp 4284 89
imp 4258 4285
imp 4286 89
imp 4287 89
imp 4253 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 2421
imp 4294 89
imp 4295 89
imp 1184 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4052 89
all 4305
imp 4306 89
imp 4307 4181
+ 4051 1
= 4309 51
imp 4310 89
all 4311
imp 4312 89
imp 4313 191
imp 4314 89
imp 4308 4315
imp 4316 89
= 736 894
imp 4318 89
all 4319
imp 4320 89
imp 4321 191
= 3467 112
imp 4323 89
all 4324
imp 4325 89
= 3472 583
imp 1070 3549
imp 4328 89
imp 4329 89
imp 4327 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4326 4344
imp 4345 89
imp 4322 4346
imp 4347 89
imp 4348 2421
imp 4349 89
imp 4350 89
imp 1184 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4317 4359
imp 4304 4360
all 4361
+ 1035 583
= 302 4363
imp 4364 89
all 4365
imp 4366 89
+ 894 435
= 302 4368
imp 4367 4369
+ 4363 1
= 4371 51
imp 4372 89
all 4373
imp 4374 89
imp 4375 191
imp 4376 89
imp 4370 4377
imp 4378 89
imp 4379 2855
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 2421
imp 4385 89
imp 4386 89
imp 965 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
= 302 2744
imp 4396 89
all 4397
imp 4398 89
= 302 3993
imp 4399 4400
+ 2744 1
= 4402 51
imp 4403 89
all 4404
imp 4405 89
imp 4406 191
imp 4407 89
imp 4401 4408
imp 4409 89
imp 4410 2916
imp 4395 4411
all 4412
all 4413
spec 2921 127 3038
spec 4414 435 4415
spec 4362 17 4416
spec 4238 128 4417
mp 4113 4418 3038
imp 4028 4194
= 8 4180
= 25 4051
imp 4422 89
all 4423
imp 4424 89
imp 4425 4421
= 4309 17
imp 4427 89
all 4428
imp 4429 89
imp 4430 191
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4421 4434
all 4435
spec 2925 4033 3038
spec 4436 51 4437
spec 4420 128 4438
= 1 4027
+ 51 546
= 2739 4441
= 1 583
refl 435
law 4444
subst 4443 435 193 3038 4445
+ 435 6
= 4447 1
+ 1 127
+ 51 4449
= 1 4441
= 4441 302
+ 1 435
= 2739 4453
spec 15 127 3038
spec 4454 1 4455
refl 4032
law 4457
subst 4452 128 4449 4456 4458
subst 4451 4032 4450 4459 4458
+ 127 302
+ 51 5
+ 435 4462
= 4463 1
+ 435 302
+ 51 2739
= 4465 4466
+ 583 8
+ 5 1104
= 4468 4469
all 4470
spec 34 127 3038
spec 4471 51 4472
spec 4467 1 4473
subst 4464 4032 4450 4459 4474
= 4447 2739
= 6 1
+ 1 51
spec 15 1 3038
spec 14 51 4479
+ 5 51
= 1 4481
= 4481 1
+ 1 0
s 4484
+ 5 0
s 4486
= 4487 193
add0 1
law 4489
refl 4485
law 4491
subst 4488 4484 1 4490 4492
addS 1 0
law 4494
subst 4483 4485 193 4493 4495
refl 4478
law 4497
subst 4482 4478 193 4496 4498
subst 4477 4478 302 4480 4499
+ 127 193
refl 4501
law 4502
subst 4476 193 302 4500 4503
subst 4448 4461 4450 4475 4504
subst 4448 4450 4032 4460 4505
subst 4442 193 435 4446 4506
refl 4033
law 4508
subst 4440 4033 4032 4507 4509
mp 4034 4439 4510
mp 4045 4419 4511
mp 3248 4026 4512
+ 127 583
= 302 4514
imp 4515 89
all 4516
imp 4517 89
+ 51 113
+ 112 435
= 4519 4520
imp 4518 4521
+ 4514 1
= 4523 51
imp 4524 89
all 4525
imp 4526 89
= 113 0
imp 4527 4528
imp 4529 89
imp 4522 4530
imp 4531 89
+ 590 794
= 302 4533
imp 4534 89
all 4535
imp 4536 89
+ 583 761
= 302 4538
imp 4537 4539
+ 4533 1
= 4541 51
imp 4542 89
all 4543
imp 4544 89
imp 4545 191
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 4097
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 2421
imp 4555 89
imp 4556 89
imp 1538 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
+ 761 894
= 302 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 4534
+ 4566 1
= 4572 51
imp 4573 89
all 4574
imp 4575 89
imp 4576 191
imp 4577 89
imp 4571 4578
imp 4579 89
imp 4580 4163
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 2069
imp 4586 89
imp 4587 89
imp 2769 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
+ 435 590
= 302 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 4515
+ 4597 1
= 4603 51
imp 4604 89
all 4605
imp 4606 89
imp 4607 191
imp 4608 89
imp 4602 4609
imp 4610 89
imp 4225 2069
imp 4612 89
imp 4613 89
imp 2769 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4611 4622
imp 4596 4623
+ 794 1035
= 302 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 4567
+ 4625 1
= 4631 51
imp 4632 89
all 4633
imp 4634 89
imp 4635 191
imp 4636 89
imp 4630 4637
imp 4638 89
imp 4639 4288
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 2421
imp 4645 89
imp 4646 89
imp 1184 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4539 89
all 4656
imp 4657 89
imp 4658 4598
+ 4538 1
= 4660 51
imp 4661 89
all 4662
imp 4663 89
imp 4664 191
imp 4665 89
imp 4659 4666
imp 4667 89
imp 4668 4359
imp 4655 4669
all 4670
= 302 3178
imp 4672 89
all 4673
imp 4674 89
= 302 3459
imp 4675 4676
+ 3178 1
= 4678 51
imp 4679 89
all 4680
imp 4681 89
imp 4682 191
imp 4683 89
imp 4677 4684
imp 4685 89
imp 4686 2855
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 2421
imp 4692 89
imp 4693 89
imp 965 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
= 302 1467
imp 4703 89
all 4704
imp 4705 89
= 302 3671
imp 4706 4707
+ 1467 1
= 4709 51
imp 4710 89
all 4711
imp 4712 89
imp 4713 191
imp 4714 89
imp 4708 4715
imp 4716 89
imp 4717 2916
imp 4702 4718
all 4719
all 4720
spec 2921 112 3038
spec 4721 435 4722
spec 4671 5 4723
spec 4624 113 4724
mp 4565 4725 3038
imp 4515 4611
= 8 4597
= 25 4538
imp 4729 89
all 4730
imp 4731 89
imp 4732 4728
= 4660 17
imp 4734 89
all 4735
imp 4736 89
imp 4737 191
imp 4738 89
imp 4733 4739
imp 4740 89
imp 4728 4741
all 4742
spec 2925 4520 3038
spec 4743 51 4744
spec 4727 113 4745
= 1 4514
+ 51 3666
= 128 4748
+ 127 6
= 4750 1
+ 1 112
+ 51 4752
= 1 4748
= 4748 302
= 128 4449
spec 15 112 3038
spec 4756 1 4757
refl 4519
law 4759
subst 4755 113 4752 4758 4760
subst 4754 4519 4753 4761 4760
+ 112 302
+ 127 4462
= 4764 1
= 4461 4032
+ 435 8
+ 5 2739
= 4767 4768
all 4769
spec 34 112 3038
spec 4770 51 4771
spec 4766 1 4772
subst 4765 4519 4753 4761 4773
= 4750 128
+ 112 193
refl 4776
law 4777
subst 4775 193 302 4500 4778
subst 4751 4763 4753 4774 4779
subst 4751 4753 4519 4762 4780
subst 4749 193 435 4446 4781
refl 4520
law 4783
subst 4747 4520 4519 4782 4784
mp 4521 4746 4785
mp 4532 4726 4786
mp 3166 4513 4787
mp 117 3038 4788
intro 4789
gen 4790
mp 3041 3043 4791
intro 4792
dne 4793
mp 108 3038 4794
intro 4795
= 17 1
imp 4797 121
spec 110 5 3038
spec 4798 1 4799
= 1 5
+ 583 0
= 302 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 2976
+ 4802 1
= 4808 51
imp 4809 89
all 4810
imp 4811 89
imp 4812 191
imp 4813 89
imp 4807 4814
imp 4815 89
imp 4816 3017
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 2464
imp 4822 89
imp 4823 89
imp 1282 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
+ 590 0
= 302 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 4803
+ 4833 1
= 4839 51
imp 4840 89
all 4841
imp 4842 89
imp 4843 191
imp 4844 89
imp 4838 4845
imp 4846 89
imp 4847 3017
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 2464
imp 4853 89
imp 4854 89
imp 1282 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 1342
spec 3035 17 3038
spec 4864 1 4865
= 302 3375
imp 4867 89
all 4868
imp 4869 89
= 302 1771
imp 4870 4871
+ 3375 1
= 4873 51
imp 4874 89
all 4875
imp 4876 89
imp 4877 191
imp 4878 89
imp 4872 4879
imp 4880 89
imp 4881 2639
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 2421
imp 4887 89
imp 4888 89
imp 1437 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
subst 4897 127 0 3038 3038
mp 4832 4866 4898
refl 1
law 4900
subst 4801 1 51 4899 4901
imp 4852 2421
imp 4903 89
imp 4904 89
imp 1282 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
+ 761 0
= 302 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 4834
+ 4914 1
= 4920 51
imp 4921 89
all 4922
imp 4923 89
imp 4924 191
imp 4925 89
imp 4919 4926
imp 4927 89
imp 4928 3017
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 2464
imp 4934 89
imp 4935 89
imp 1282 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 1342
spec 3035 112 3038
spec 4945 5 4946
= 302 3249
imp 4948 89
all 4949
imp 4950 89
imp 4951 4703
+ 3249 1
= 4953 51
imp 4954 89
all 4955
imp 4956 89
imp 4957 191
imp 4958 89
imp 4952 4959
imp 4960 89
imp 4961 2639
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 2069
imp 4967 89
imp 4968 89
imp 1437 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
subst 4977 127 0 3038 3038
mp 4913 4947 4978
subst 4797 51 1 4902 4979
mp 104 4800 4980
mp 108 3038 4981
intro 4982
mp 3037 4796 4983
intro 4984
dne 4985
intro 4986
intro 4987
gen 4988
gen 4989
intro 4990
gen 4991
gen 4992
gen 4993
intro 4994
imp 564 308
= 113 51
imp 4997 89
all 4998
imp 4999 89
imp 5000 191
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
all 5005
= 25 127
imp 5007 89
all 5008
imp 5009 89
imp 5010 347
= 128 17
imp 5012 89
all 5013
imp 5014 89
imp 5015 191
imp 5016 89
imp 5011 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
spec 2492 5 3038
spec 5022 51 5023
= 5 51
= 736 0
imp 5026 89
all 5027
imp 5028 89
imp 5029 191
= 2 112
imp 5031 89
all 5032
imp 5033 89
= 1233 583
imp 1070 2939
imp 5036 89
imp 5037 89
imp 5035 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5034 5052
imp 5053 89
imp 5030 5054
imp 5055 89
imp 5056 2421
imp 5057 89
imp 5058 89
imp 1282 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
spec 2973 1 3038
spec 2972 5 5068
+ 112 0
= 302 5070
imp 5071 89
all 5072
imp 5073 89
+ 17 0
= 302 5075
imp 5074 5076
+ 5070 1
= 5078 51
imp 5079 89
all 5080
imp 5081 89
imp 5082 191
imp 5083 89
imp 5077 5084
imp 5085 89
imp 4821 2421
imp 5087 89
imp 5088 89
imp 1282 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 4852 2069
imp 5098 89
imp 5099 89
imp 1282 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 2981 89
all 5109
imp 5110 89
imp 5111 5071
+ 2980 1
= 5113 51
imp 5114 89
all 5115
imp 5116 89
imp 5117 191
imp 5118 89
imp 5112 5119
imp 5120 89
imp 5056 2069
imp 5122 89
imp 5123 89
imp 1282 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5121 5132
imp 5108 5133
imp 4933 2421
imp 5135 89
imp 5136 89
imp 1282 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 2991 5067
imp 5145 5146
all 5147
= 302 3057
imp 5149 89
all 5150
imp 5151 89
= 302 2229
imp 5152 5153
+ 3057 1
= 5155 51
imp 5156 89
all 5157
imp 5158 89
imp 5159 191
imp 5160 89
imp 5154 5161
imp 5162 89
imp 5163 2855
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 2421
imp 5169 89
imp 5170 89
imp 965 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 4871 89
all 5180
imp 5181 89
= 302 2217
imp 5182 5183
+ 1771 1
= 5185 51
imp 5186 89
all 5187
imp 5188 89
imp 5189 191
imp 5190 89
imp 5184 5191
imp 5192 89
imp 5193 2916
imp 5179 5194
all 5195
all 5196
spec 2921 17 3038
spec 5197 0 5198
spec 5148 5 5199
spec 5134 1 5200
mp 5097 5201 3038
= 4462 1
imp 315 5203
= 8 51
imp 5205 89
all 5206
imp 5207 89
imp 5208 1461
imp 5209 89
imp 5204 5210
imp 5211 89
= 1 5070
add0 17
law 5214
refl 5075
law 5216
subst 5213 5075 17 5215 5217
subst 5212 17 5075 5218 3038
mp 5086 5202 5219
mp 5067 5069 5220
mp 5025 3038 5221
intro 5222
gen 5223
mp 5006 5024 5224
intro 5225
dne 5226
intro 5227
gen 5228
gen 5229
mp 3036 4995 5230
intro 5231
* 51 51
spec 56 51 3038
imp 251 1231
= 2 17
imp 5236 89
all 5237
imp 5238 89
= 1233 435
imp 930 1291
imp 5241 89
imp 5242 89
imp 5240 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5239 5257
imp 5258 89
imp 5235 5259
imp 5260 89
= 902 0
imp 5262 89
all 5263
imp 5264 89
imp 5265 191
= 2 435
imp 5267 89
all 5268
imp 5269 89
= 1233 761
imp 1503 2939
imp 5272 89
imp 5273 89
imp 5271 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5270 5288
imp 5289 89
imp 5266 5290
imp 5291 89
imp 5292 2421
imp 5293 89
imp 5294 89
imp 1282 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
= 5 55
imp 5056 5304
imp 301 5305
imp 5303 5306
= 2335 0
imp 5308 89
all 5309
imp 5310 89
imp 5311 191
= 2 583
imp 5313 89
all 5314
imp 5315 89
= 1233 794
imp 2371 2939
imp 5318 89
imp 5319 89
imp 5317 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5316 5334
imp 5335 89
imp 5312 5336
imp 5337 89
imp 5338 2069
imp 5339 89
imp 5340 89
imp 1282 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 2960 2130
imp 1282 5350
imp 5349 5351
all 5352
= 1097 0
imp 5354 89
all 5355
imp 5356 89
imp 5357 191
= 2 590
imp 5359 89
all 5360
imp 5361 89
= 1233 894
imp 1147 2939
imp 5364 89
imp 5365 89
imp 5363 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5362 5380
imp 5381 89
imp 5358 5382
imp 5383 89
imp 5384 2069
imp 5385 89
imp 5386 89
imp 1282 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5292 2130
imp 1282 5396
imp 5395 5397
all 5398
all 5399
+ 903 1
= 5401 583
imp 5402 89
all 5403
imp 5404 89
imp 5405 191
= 1104 761
imp 5407 89
all 5408
imp 5409 89
= 1109 1035
= 902 3106
imp 5412 89
all 5413
imp 5414 89
+ 3111 435
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 3103 5424
imp 5425 89
imp 5426 89
imp 247 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 2046
imp 5436 89
imp 5437 89
imp 5411 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5410 5452
imp 5453 89
imp 5406 5454
imp 5455 89
imp 5456 2069
imp 5457 89
imp 5458 89
imp 1094 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
= 2335 127
imp 5468 89
all 5469
imp 5470 89
imp 5471 191
= 128 583
imp 5473 89
all 5474
imp 5475 89
= 1467 794
imp 2371 2108
imp 5478 89
imp 5479 89
imp 5477 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5476 5494
imp 5495 89
imp 5472 5496
imp 5497 89
imp 5498 2130
imp 2104 5499
imp 5467 5500
all 5501
all 5502
all 5503
spec 2137 5 3038
spec 5504 0 5505
spec 5400 1 5506
spec 5353 51 5507
spec 5307 51 5508
mp 2971 5509 3038
mp 301 5510 3038
spec 1312 5 3038
mp 5261 5511 5512
subst 104 5233 51 5234 5513
intro 5514
gen 5515
gen 5516
mp 2974 5232 5517
intro 5518
imp 2554 89
all 5520
= 25 435
imp 5522 89
all 5523
imp 5524 89
imp 5525 431
= 2739 17
imp 5527 89
all 5528
imp 5529 89
imp 5530 191
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
spec 2492 17 3038
spec 5537 5 5538
imp 1466 1767
imp 3982 191
imp 5541 89
imp 5540 5542
imp 5543 89
= 25 18
= 13 42
= 5 17
imp 5546 5547
spec 46 1 3038
spec 45 5 5549
spec 5548 17 5550
= 135 1
= 1 2498
refl 18
law 5554
subst 5553 18 112 3038 5555
mp 2550 3038 3038
intro 5557
intro 5558
mp 2553 3038 5559
intro 5560
dne 5561
spec 1768 5 3038
mp 2544 5563 3038
intro 5564
mp 1770 5562 5565
subst 5552 112 18 5556 5566
mp 5545 5551 5567
subst 5544 1 5 5568 3038
mp 2549 3038 5569
intro 5570
gen 5571
mp 5521 5539 5572
intro 5573
dne 5574
intro 5575
gen 5576
gen 5577
gen 5578
mp 2926 5519 5579
intro 5580
imp 999 89
all 5582
spec 888 17 3038
= 633 583
imp 5585 89
all 5586
imp 5587 89
imp 5588 191
= 1104 127
imp 5590 89
all 5591
imp 5592 89
= 1109 590
imp 1796 2046
imp 5595 89
imp 5596 89
imp 5594 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5593 5611
imp 5612 89
imp 5589 5613
imp 5614 89
imp 5615 2069
imp 5616 89
imp 5617 89
imp 1094 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 2860 89
all 5627
imp 4410 2533
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
spec 2542 127 3038
spec 5636 112 5637
imp 2463 3363
imp 5639 89
imp 5640 89
imp 1820 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
= 127 70
imp 5650 89
imp 5615 5651
imp 5652 89
imp 5653 89
imp 930 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
spec 5647 5 3038
spec 5657 1 3038
mp 965 3038 3038
+ 51 17
= 5663 1686
imp 2723 5664
imp 2729 2139
imp 5666 89
imp 5665 5667
imp 5668 89
imp 2671 2139
imp 2395 2146
imp 5671 89
imp 5672 89
imp 1258 5673
imp 5674 89
imp 5675 89
imp 2677 5676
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
imp 2676 5690
imp 5691 89
imp 5670 5692
imp 5693 89
imp 5694 89
imp 2667 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 2820 2854
imp 5700 5701
+ 794 761
= 302 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 2652
+ 5703 1
= 5709 51
imp 5710 89
all 5711
imp 5712 89
imp 5713 191
imp 5714 89
imp 5708 5715
imp 5716 89
= 7 761
imp 5718 89
all 5719
imp 5720 89
imp 5721 2139
= 3051 5
imp 5723 89
all 5724
imp 5725 89
= 3056 127
imp 3131 2146
imp 5728 89
imp 5729 89
imp 1258 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5726 5747
imp 5748 89
imp 5722 5749
imp 5750 89
imp 5751 89
imp 5717 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 2667 2701
imp 5757 5758
all 5759
+ 894 127
= 302 5761
imp 5762 89
all 5763
imp 5764 89
= 302 1109
imp 5765 5766
+ 5761 1
= 5768 51
imp 5769 89
all 5770
imp 5771 89
imp 5772 191
imp 5773 89
imp 5767 5774
imp 5775 89
imp 5776 2605
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5766 89
all 5782
imp 5783 89
= 302 4007
imp 5784 5785
+ 1109 1
= 5787 51
imp 5788 89
all 5789
imp 5790 89
imp 5791 191
imp 5792 89
imp 5786 5793
imp 5794 89
imp 5795 2532
imp 5781 5796
all 5797
all 5798
spec 2615 435 3038
spec 5799 127 5800
spec 5760 1 5801
spec 5702 17 5802
mp 2860 5803 3038
mp 5669 5804 3038
mp 2905 3038 5805
imp 5721 1461
imp 3131 1544
imp 5808 89
imp 5809 89
imp 1258 5810
imp 5811 89
imp 5812 89
imp 5727 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5726 5827
imp 5828 89
imp 5807 5829
imp 5830 89
imp 5831 89
imp 5717 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 3363
imp 5838 89
imp 5839 89
imp 1820 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
+ 894 794
= 302 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 5704
+ 5849 1
= 5855 51
imp 5856 89
all 5857
imp 5858 89
imp 5859 191
imp 5860 89
imp 5854 5861
imp 5862 89
imp 5863 4097
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
= 583 59
imp 5869 89
imp 5868 5870
imp 5871 89
imp 5872 89
imp 1538 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 2707 5650
imp 930 5882
imp 5881 5883
+ 1035 894
= 302 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 5850
+ 5885 1
= 5891 51
imp 5892 89
all 5893
imp 5894 89
imp 5895 191
imp 5896 89
imp 5890 5897
imp 5898 89
imp 5899 4163
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
= 590 59
imp 5905 89
imp 5904 5906
imp 5907 89
imp 5908 89
imp 2769 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5837 3362
imp 1820 5918
imp 5917 5919
all 5920
+ 1156 1035
= 302 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 5886
+ 5922 1
= 5928 51
imp 5929 89
all 5930
imp 5931 89
imp 5932 191
imp 5933 89
imp 5927 5934
imp 5935 89
imp 5936 4288
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 2069
imp 5942 89
imp 5943 89
imp 1184 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5868 2130
imp 1538 5953
imp 5952 5954
all 5955
all 5956
+ 1119 590
= 302 5958
imp 5959 89
all 5960
imp 5961 89
+ 1156 583
= 302 5963
imp 5962 5964
+ 5958 1
= 5966 51
imp 5967 89
all 5968
imp 5969 89
imp 5970 191
imp 5971 89
imp 5965 5972
imp 5973 89
imp 5974 2702
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 2069
imp 5980 89
imp 5981 89
imp 1094 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
+ 1035 435
= 302 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 5762
+ 5991 1
= 5997 51
imp 5998 89
all 5999
imp 6000 89
imp 6001 191
imp 6002 89
imp 5996 6003
imp 6004 89
imp 6005 2794
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 2130
imp 2104 6011
imp 5990 6012
all 6013
all 6014
all 6015
spec 2806 435 3038
spec 6016 127 6017
spec 5957 112 6018
spec 5921 5 6019
spec 5884 1 6020
mp 5848 6021 3038
mp 965 6022 3038
mp 2860 6023 3038
mp 2420 5806 6024
intro 6025
mp 2907 5662 6026
intro 6027
mp 2910 5661 6028
intro 6029
mp 5659 5660 6030
intro 6031
mp 5649 3038 6032
intro 6033
gen 6034
mp 5628 5638 6035
intro 6036
dne 6037
mp 5626 3038 6038
intro 6039
gen 6040
mp 5583 5584 6041
intro 6042
dne 6043
intro 6044
intro 6045
gen 6046
gen 6047
gen 6048
gen 6049
mp 2922 5581 6050
intro 6051
= 112 69
= 127 419
= 435 1
* 127 112
= 64 6056
= 1 17
= 2335 905
imp 6059 89
all 6060
imp 6061 89
+ 910 583
= 17 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
imp 6070 89
imp 901 6071
imp 6072 89
imp 6073 89
imp 247 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
= 736 1045
imp 6083 89
all 6084
imp 6085 89
+ 1050 112
= 17 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6086 6092
imp 6093 89
imp 6094 89
imp 1042 6095
imp 6096 89
imp 6097 89
imp 247 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 4797
imp 1070 6107
= 736 1513
imp 6109 89
all 6110
imp 6111 89
+ 1518 112
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 1510 6121
imp 6122 89
imp 6123 89
imp 247 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 104
imp 1538 6133
all 6134
spec 1441 435 3038
spec 6135 5 6136
spec 6108 112 6137
mp 1094 6138 3038
mp 6082 6139 3038
refl 5
law 6141
subst 6058 5 112 6140 6142
* 127 1
= 6144 6056
= 112 0
imp 2671 6146
* 59 590
= 6148 17
imp 6149 89
imp 999 6150
imp 6151 89
imp 6152 89
imp 2395 6153
imp 6154 89
imp 6155 89
imp 1258 6156
imp 6157 89
imp 6158 89
imp 2677 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 2676 6173
imp 6174 89
imp 6147 6175
imp 6176 89
imp 6177 89
imp 2667 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 5837 104
imp 5757 6184
imp 4066 2139
imp 3337 2146
imp 6187 89
imp 6188 89
imp 1258 6189
imp 6190 89
imp 6191 89
imp 4072 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 4071 6206
imp 6207 89
imp 6186 6208
imp 6209 89
imp 6210 89
imp 5863 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 5868 104
imp 6216 6217
all 6218
+ 1035 127
= 302 6220
imp 6221 89
all 6222
imp 6223 89
= 302 2346
imp 6224 6225
+ 6220 1
= 6227 51
imp 6228 89
all 6229
imp 6230 89
imp 6231 191
imp 6232 89
imp 6226 6233
imp 6234 89
imp 6235 2605
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6235 2639
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 104
imp 6240 6246
all 6247
all 6248
spec 2649 583 3038
spec 6249 435 6250
spec 6219 1 6251
spec 6185 17 6252
mp 2707 6253 3038
mp 6183 6254 3038
subst 4801 1 17 6255 4901
refl 419
law 6257
subst 6145 17 1 6256 6258
subst 6057 112 5 6143 6259
subst 6055 59 419 6260 3038
intro 6261
mp 2068 3038 3038
intro 6263
intro 6264
mp 2708 3038 6265
intro 6266
dne 6267
mp 2068 6262 6268
intro 6269
mp 2707 3038 3038
intro 6271
intro 6272
mp 2708 3038 6273
intro 6274
dne 6275
mp 2707 6270 6276
intro 6277
mp 2709 3038 3038
intro 6279
intro 6280
mp 2711 3038 6281
intro 6282
dne 6283
mp 2709 6278 6284
intro 6285
mp 1094 3038 3038
intro 6287
intro 6288
mp 2711 3038 6289
intro 6290
dne 6291
mp 1094 6286 6292
intro 6293
mp 2712 6294 3038
mp 6054 3038 6295
intro 6296
gen 6297
mp 2714 3038 6298
intro 6299
dne 6300
mp 6053 3038 6301
intro 6302
gen 6303
mp 2717 3038 6304
intro 6305
dne 6306
intro 6307
intro 6308
intro 6309
gen 6310
gen 6311
gen 6312
gen 6313
gen 6314
mp 2807 6052 6315
intro 6316
imp 582 6146
= 2744 435
imp 2769 6153
imp 6320 89
imp 6321 89
imp 930 6322
imp 6323 89
imp 6324 89
imp 6319 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 5530 6339
imp 6340 89
imp 6318 6341
imp 6342 89
imp 582 191
imp 930 2884
imp 6345 89
imp 6346 89
imp 6319 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 5530 6361
imp 6362 89
imp 6344 6363
imp 6364 89
= 112 1
imp 6365 6366
imp 6343 6367
= 736 583
imp 6369 89
all 6370
imp 6371 89
imp 6372 1461
= 1104 112
imp 6374 89
all 6375
imp 6376 89
= 1109 583
imp 1070 2833
imp 6379 89
imp 6380 89
imp 6378 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6377 6395
imp 6396 89
imp 6373 6397
imp 6398 89
imp 6372 191
imp 1070 2046
imp 6401 89
imp 6402 89
imp 6378 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6377 6417
imp 6418 89
imp 6400 6419
imp 6420 89
imp 6421 104
imp 6399 6422
all 6423
spec 1874 1 3038
spec 1873 112 6425
spec 6424 17 6426
spec 6368 5 6427
mp 2604 6428 3038
imp 2737 2139
imp 2769 2146
imp 6431 89
imp 6432 89
imp 1258 6433
imp 6434 89
imp 6435 89
imp 2745 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 2743 6450
imp 6451 89
imp 6430 6452
imp 6453 89
imp 6454 89
imp 2733 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 2824 6146
imp 1184 6153
imp 6462 89
imp 6463 89
imp 1258 6464
imp 6465 89
imp 6466 89
imp 2830 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 2829 6481
imp 6482 89
imp 6461 6483
imp 6484 89
imp 6485 89
imp 2820 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 2733 6454
imp 6491 6492
all 5702
+ 794 127
= 302 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 4396
+ 6495 1
= 6501 51
imp 6502 89
all 6503
imp 6504 89
imp 6505 191
imp 6506 89
imp 6500 6507
imp 6508 89
imp 6509 2605
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 4410 2532
imp 6514 6515
all 6516
all 6517
spec 2615 127 3038
spec 6518 112 6519
spec 6494 5 6520
spec 6493 1 6521
mp 6460 6522 3038
mp 2574 6523 3038
mp 2638 6429 6524
intro 6525
mp 2604 3038 3038
intro 6527
intro 6528
mp 2606 3038 6529
intro 6530
dne 6531
mp 2604 6526 6532
intro 6533
mp 2574 3038 3038
intro 6535
intro 6536
mp 2606 3038 6537
intro 6538
dne 6539
mp 2574 6534 6540
intro 6541
mp 2607 6542 3038
mp 37 3038 6543
intro 6544
gen 6545
mp 2609 3038 6546
intro 6547
dne 6548
intro 6549
intro 6550
gen 6551
gen 6552
gen 6553
gen 6554
mp 2650 6317 6555
intro 6556
= 169 127
imp 6558 89
all 6559
imp 6560 89
imp 6561 2139
= 1467 435
imp 930 2583
imp 6564 89
imp 6565 89
imp 6563 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 5015 6580
imp 6581 89
imp 6562 6582
imp 6583 89
imp 2737 6146
imp 1258 6322
imp 6586 89
imp 6587 89
imp 2745 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 2743 6602
imp 6603 89
imp 6585 6604
imp 6605 89
= 4462 892
imp 2564 6607
imp 2570 1461
imp 6609 89
imp 6608 6610
imp 6611 89
= 4462 1686
imp 2723 6613
imp 2729 1461
imp 6615 89
imp 6614 6616
imp 6617 89
imp 2733 104
imp 6618 6619
= 4462 2719
imp 2810 6621
imp 2816 1461
imp 6623 89
imp 6622 6624
imp 6625 89
imp 2820 104
imp 6626 6627
all 6628
= 113 2651
imp 6630 89
all 6631
imp 6632 89
= 18 2656
imp 6633 6634
= 2659 112
imp 6636 89
all 6637
imp 6638 89
imp 6639 1461
imp 6640 89
imp 6635 6641
imp 6642 89
= 25 2656
imp 6633 6644
imp 6639 191
imp 6646 89
imp 6645 6647
imp 6648 89
imp 6649 104
imp 6643 6650
all 6651
all 6652
spec 2559 892 3038
spec 6653 51 6654
spec 6629 1 6655
spec 6620 5 6656
mp 2574 6657 3038
mp 6612 6658 3038
subst 6606 1 5 6659 3038
intro 6660
mp 2604 6661 6532
intro 6662
mp 2574 6663 6540
intro 6664
mp 2607 6665 3038
mp 6584 3038 6666
intro 6667
gen 6668
mp 2609 3038 6669
intro 6670
dne 6671
intro 6672
intro 6673
gen 6674
gen 6675
gen 6676
gen 6677
mp 2616 6557 6678
intro 6679
imp 132 89
= 18 25
= 4752 13
= 112 5
imp 6683 6684
all 6685
spec 46 5 3038
spec 6686 1 6687
spec 44 17 6688
= 2498 1
= 1 135
imp 2743 89
= 8 435
imp 6693 89
all 6694
imp 6695 89
imp 6692 6696
spec 206 112 3038
spec 6697 17 6698
mp 6681 6699 3038
mp 1770 5562 6700
refl 25
law 6702
subst 6691 25 112 6701 6703
mp 2545 3038 3038
intro 6705
intro 6706
mp 2548 3038 6707
intro 6708
dne 6709
mp 1770 6710 6700
subst 6690 112 25 6704 6711
mp 6682 6689 6712
mp 104 3038 6713
intro 6714
mp 2551 3038 3038
intro 6716
intro 6717
mp 2553 3038 6718
intro 6719
dne 6720
mp 132 6721 3038
subst 4801 1 0 6722 4901
mp 2546 3038 3038
intro 6724
intro 6725
mp 2548 3038 6726
intro 6727
dne 6728
mp 132 6729 3038
subst 4797 0 1 6723 6730
mp 104 3038 6731
intro 6732
mp 6681 6715 6733
intro 6734
dne 6735
intro 6736
intro 6737
gen 6738
gen 6739
gen 6740
gen 6741
mp 2560 6680 6742
intro 6743
imp 2499 89
all 6745
imp 6746 89
= 302 18
imp 6747 6748
+ 2498 1
= 6750 51
imp 6751 89
all 6752
imp 6753 89
imp 6754 191
imp 6755 89
imp 6749 6756
imp 6757 89
imp 6758 89
all 6759
= 25 892
imp 6761 89
all 6762
imp 6763 89
= 8 2498
imp 6764 6765
= 2501 17
imp 6767 89
all 6768
imp 6769 89
imp 6770 191
imp 6771 89
imp 6766 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
spec 2492 8 3038
spec 6777 51 6778
imp 2644 89
all 6780
imp 6781 89
imp 811 191
= 1771 435
imp 930 1848
imp 6785 89
imp 6786 89
imp 6784 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 117 6801
imp 6802 89
imp 6783 6803
imp 6804 89
imp 6805 89
all 6806
spec 2041 1 3038
spec 2040 5 6808
imp 2799 89
all 6810
imp 6811 89
spec 6810 1 3038
= 4462 2498
imp 2497 6814
imp 2505 1461
imp 6816 89
imp 6815 6817
imp 6818 89
imp 6819 6806
imp 6820 89
spec 2642 5 3038
mp 6819 3038 3038
mp 6805 6823 3038
intro 6824
mp 6821 6822 6825
intro 6826
mp 2644 6813 6827
intro 6828
mp 6812 3038 6829
intro 6830
gen 6831
mp 6807 6809 6832
intro 6833
dne 6834
mp 6782 3038 6835
intro 6836
gen 6837
mp 6760 6779 6838
intro 6839
dne 6840
gen 6841
gen 6842
mp 2543 6744 6843
intro 6844
imp 358 350
spec 206 5 3038
spec 6846 1 6847
mp 200 6848 3038
imp 5521 89
spec 5520 1 3038
intro 3038
mp 2484 3038 6852
mp 117 3038 3038
intro 6854
dne 6855
intro 6856
mp 2485 6853 6857
intro 6858
mp 2488 6851 6859
intro 6860
mp 6850 3038 6861
intro 6862
gen 6863
mp 203 6849 6864
intro 6865
dne 6866
mp 2491 3038 6867
intro 6868
= 4484 5
imp 204 6870
imp 108 890
imp 6872 89
imp 6871 6873
imp 6874 89
spec 2489 0 3038
= 4486 1
spec 214 1 3038
spec 213 5 6878
mp 204 6879 3038
mp 108 6880 3038
subst 6877 1 5 6881 4490
intro 6882
mp 6871 3038 6883
refl 0
law 6885
intro 6886
mp 6872 6884 6887
intro 6888
mp 6875 6876 6889
intro 6890
mp 2491 3038 6891
intro 6892
mp 200 6869 6893
intro 6894
dne 6895
gen 6896
gen 6897
mp 2493 6845 6898
intro 6899
= 736 905
imp 6901 89
all 6902
imp 6903 89
+ 910 112
= 17 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
imp 6912 89
imp 901 6913
imp 6914 89
imp 6915 89
imp 247 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
spec 888 127 3038
imp 2419 89
all 6928
= 1097 17
imp 6930 89
all 6931
imp 6932 89
imp 6933 191
= 25 590
imp 6935 89
all 6936
imp 6937 89
= 1033 894
imp 1147 1735
imp 6940 89
imp 6941 89
imp 6939 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6938 6956
imp 6957 89
imp 6934 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
spec 2041 127 3038
spec 6963 435 6964
= 2335 761
imp 6966 89
all 6967
imp 6968 89
imp 6969 191
= 3051 583
imp 6971 89
all 6972
imp 6973 89
= 3056 794
imp 2371 3134
imp 6976 89
imp 6977 89
imp 6975 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6974 6992
imp 6993 89
imp 6970 6994
imp 6995 89
imp 6996 89
all 6997
spec 6963 583 6964
+ 419 1
= 7000 127
imp 7001 89
all 7002
imp 7003 89
= 2739 419
imp 7005 89
all 7006
imp 7007 89
= 1104 6056
imp 7009 89
all 7010
imp 7011 89
+ 6056 1
= 7013 5
imp 7014 89
all 7015
imp 7016 89
imp 7017 2829
imp 7012 7018
= 2341 17
imp 7020 89
all 7021
imp 7022 89
imp 108 2676
imp 7023 7024
all 7025
spec 125 127 3038
spec 7026 69 7027
spec 7019 112 7028
= 127 69
imp 6055 2829
spec 110 127 3038
spec 7031 69 7032
= 1097 761
imp 7034 89
all 7035
imp 7036 89
imp 7037 1461
= 3051 590
imp 7039 89
all 7040
imp 7041 89
= 3056 894
imp 1147 5810
imp 7044 89
imp 7045 89
imp 7043 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7042 7060
imp 7061 89
imp 7038 7062
imp 7063 89
+ 1043 1
= 7065 894
imp 7066 89
all 7067
imp 7068 89
imp 7069 191
= 3467 794
imp 7071 89
all 7072
imp 7073 89
= 3472 1156
= 902 3312
imp 7076 89
all 7077
imp 7078 89
+ 3317 435
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7079 7085
imp 7086 89
imp 7087 89
imp 3309 7088
imp 7089 89
imp 7090 89
imp 247 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 3549
imp 7100 89
imp 7101 89
imp 7075 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7074 7116
imp 7117 89
imp 7070 7118
imp 7119 89
imp 7120 5870
imp 7121 89
imp 7122 89
imp 1184 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
+ 1511 1
= 7132 1035
imp 7133 89
all 7134
imp 7135 89
imp 7136 191
= 3684 894
imp 7138 89
all 7139
imp 7140 89
= 3689 1119
= 902 3521
imp 7143 89
all 7144
imp 7145 89
+ 3526 435
= 17 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
imp 7154 89
imp 3518 7155
imp 7156 89
imp 7157 89
imp 247 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 3765
imp 7167 89
imp 7168 89
imp 7142 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7141 7183
imp 7184 89
imp 7137 7185
imp 7186 89
imp 7187 5906
imp 7188 89
imp 7189 89
imp 2395 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
= 2335 1478
imp 7199 89
all 7200
imp 7201 89
+ 1483 583
= 17 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
imp 7210 89
imp 1475 7211
imp 7212 89
imp 7213 89
imp 247 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
= 5401 794
imp 7223 89
all 7224
imp 7225 89
imp 7226 191
= 3257 761
imp 7228 89
all 7229
imp 7230 89
= 3262 1035
imp 5435 3340
imp 7233 89
imp 7234 89
imp 7232 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7231 7249
imp 7250 89
imp 7227 7251
imp 7252 89
= 435 324
imp 7253 7254
imp 7222 7255
imp 7198 7256
+ 1476 1
= 7258 1156
imp 7259 89
all 7260
imp 7261 89
imp 7262 191
= 3850 1035
imp 7264 89
all 7265
imp 7266 89
= 3855 1148
= 902 3737
imp 7269 89
all 7270
imp 7271 89
+ 3742 435
= 17 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7272 7278
imp 7279 89
imp 7280 89
imp 3734 7281
imp 7282 89
imp 7283 89
imp 247 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 3895
imp 7293 89
imp 7294 89
imp 7268 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7267 7309
imp 7310 89
imp 7263 7311
imp 7312 89
= 761 59
imp 7314 89
imp 7313 7315
imp 7316 89
imp 7317 89
imp 3131 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7120 5869
imp 1184 7327
imp 7326 7328
all 7329
+ 1157 1
= 7331 1119
imp 7332 89
all 7333
imp 7334 89
imp 7335 191
+ 1119 1
= 7337 1156
imp 7338 89
all 7339
imp 7340 89
+ 3096 112
= 7342 1111
= 902 3867
imp 7344 89
all 7345
imp 7346 89
+ 3872 435
= 17 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7347 7353
imp 7354 89
imp 7355 89
imp 3864 7356
imp 7357 89
imp 7358 89
imp 247 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
v n21
= 169 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 286
all 7373
all 7374
s 3727
* 7376 5
s 7377
= 633 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 127
= 17 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
imp 7391 89
imp 7375 7392
imp 7393 89
imp 7394 89
imp 247 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 1618
imp 7404 89
imp 7405 89
imp 7367 7406
imp 7407 89
imp 7408 89
imp 7343 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7341 7423
imp 7424 89
imp 7336 7425
imp 7426 89
imp 7427 2069
imp 7428 89
imp 7429 89
imp 3337 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7187 2130
imp 2395 7439
imp 7438 7440
all 7441
all 7442
+ 1120 1
= 7444 583
imp 7445 89
all 7446
imp 7447 89
imp 7448 191
= 1104 1119
imp 7450 89
all 7451
imp 7452 89
= 1109 3096
= 902 7378
imp 7455 89
all 7456
imp 7457 89
+ 7383 435
= 17 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 89
imp 7375 7467
imp 7468 89
imp 7469 89
imp 247 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 2046
imp 7479 89
imp 7480 89
imp 7454 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7453 7495
imp 7496 89
imp 7449 7497
imp 7498 89
imp 7499 2069
imp 7500 89
imp 7501 89
imp 1094 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
= 7258 127
imp 7511 89
all 7512
imp 7513 89
imp 7514 191
= 128 1035
imp 7516 89
all 7517
imp 7518 89
= 1467 1148
imp 7292 2108
imp 7521 89
imp 7522 89
imp 7520 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7519 7537
imp 7538 89
imp 7515 7539
imp 7540 89
imp 7541 2130
imp 2104 7542
imp 7510 7543
all 7544
all 7545
all 7546
spec 2137 583 3038
spec 7547 590 7548
spec 7443 127 7549
spec 7330 17 7550
spec 7257 5 7551
mp 7131 7552 3038
mp 1796 7553 3038
mp 7064 7554 3038
mp 7030 7033 7555
mp 7008 7029 7556
+ 148 1
= 7558 127
imp 7559 89
all 7560
imp 7561 89
= 7000 148
imp 7563 89
all 7564
imp 7565 89
= 7013 146
imp 7567 89
all 7568
imp 7569 89
= 147 5
imp 7571 89
all 7572
imp 7573 89
imp 7574 7017
imp 7570 7575
* 435 127
+ 7577 1
= 7578 17
imp 7579 89
all 7580
imp 7581 89
= 7578 5
imp 7583 89
all 7584
imp 7585 89
imp 108 7586
imp 7582 7587
all 7588
spec 125 69 3038
spec 7589 70 7590
spec 7576 112 7591
= 113 112
imp 7593 89
all 7594
imp 7595 89
= 128 127
imp 7597 89
all 7598
imp 7599 89
* 127 5
= 7013 7601
imp 7602 89
all 7603
imp 7604 89
imp 121 7605
imp 7600 7606
= 2739 435
imp 7608 89
all 7609
imp 7610 89
* 435 17
+ 7612 1
* 435 5
= 7613 7614
imp 7615 89
all 7616
imp 7617 89
imp 108 7618
imp 7611 7619
all 7620
* 583 17
+ 7622 1
= 7623 148
imp 7624 89
all 7625
imp 7626 89
imp 108 7627
imp 6377 7628
all 7629
all 7630
spec 157 17 3038
spec 7631 17 7632
spec 7621 5 7633
spec 7607 1 7634
spec 92 17 3038
mp 7596 7635 7636
imp 7226 2139
imp 5435 6189
imp 7639 89
imp 7640 89
imp 7232 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7231 7655
imp 7656 89
imp 7638 7657
imp 7658 89
= 1097 794
imp 7660 89
all 7661
imp 7662 89
imp 7663 191
= 3257 590
imp 7665 89
all 7666
imp 7667 89
= 3262 894
imp 1147 3340
imp 7670 89
imp 7671 89
imp 7669 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7668 7686
imp 7687 89
imp 7664 7688
imp 7689 89
imp 7690 121
imp 7659 7691
imp 7069 1461
imp 7099 4141
imp 7694 89
imp 7695 89
imp 7075 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7074 7710
imp 7711 89
imp 7693 7712
imp 7713 89
= 5401 894
imp 7715 89
all 7716
imp 7717 89
imp 7718 191
= 3467 761
imp 7720 89
all 7721
imp 7722 89
= 3472 1035
imp 5435 3549
imp 7725 89
imp 7726 89
imp 7724 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7723 7741
imp 7742 89
imp 7719 7743
imp 7744 89
imp 7745 108
imp 7714 7746
all 7747
= 7132 112
imp 7749 89
all 7750
imp 7751 89
imp 7752 1461
= 113 894
imp 7754 89
all 7755
imp 7756 89
= 1771 1119
imp 7166 1823
imp 7759 89
imp 7760 89
imp 7758 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7757 7775
imp 7776 89
imp 7753 7777
imp 7778 89
= 7065 112
imp 7780 89
all 7781
imp 7782 89
imp 7783 191
= 113 794
imp 7785 89
all 7786
imp 7787 89
= 1771 1156
imp 7099 1848
imp 7790 89
imp 7791 89
imp 7789 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7788 7806
imp 7807 89
imp 7784 7808
imp 7809 89
imp 7810 108
imp 7779 7811
all 7812
all 7813
imp 7042 7814
= 3257 17
imp 7816 89
all 7817
imp 7818 89
= 7258 112
imp 7820 89
all 7821
imp 7822 89
imp 7823 1461
= 113 1035
imp 7825 89
all 7826
imp 7827 89
= 1771 1148
imp 7292 1823
imp 7830 89
imp 7831 89
imp 7829 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7828 7846
imp 7847 89
imp 7824 7848
imp 7849 89
imp 7850 2327
all 7851
all 7852
imp 7819 7853
all 7854
spec 2333 583 3038
spec 7855 435 7856
spec 7815 590 7857
mp 2345 7858 3038
spec 7748 5 7859
spec 7692 1 7860
mp 7064 7861 3038
mp 6996 7862 3038
mp 108 7637 7863
mp 7566 7592 7864
= 70 112
= 148 1
imp 7867 7574
spec 110 70 3038
spec 7868 112 7869
= 1 127
imp 7745 3363
imp 7872 89
imp 7873 89
imp 1184 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
= 7065 1035
imp 7883 89
all 7884
imp 7885 89
imp 7886 191
= 3684 794
imp 7888 89
all 7889
imp 7890 89
= 3689 1156
imp 7099 3765
imp 7893 89
imp 7894 89
imp 7892 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7891 7909
imp 7910 89
imp 7887 7911
imp 7912 89
imp 7913 5870
imp 7914 89
imp 7915 89
imp 2395 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
= 127 324
imp 7690 7925
imp 7222 7926
imp 7924 7927
= 7132 1156
imp 7929 89
all 7930
imp 7931 89
imp 7932 191
= 3850 894
imp 7934 89
all 7935
imp 7936 89
= 3855 1119
imp 7166 3895
imp 7939 89
imp 7940 89
imp 7938 7941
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
imp 7952 89
all 7953
imp 7954 89
imp 7937 7955
imp 7956 89
imp 7933 7957
imp 7958 89
imp 7959 5906
imp 7960 89
imp 7961 89
imp 3131 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7745 3362
imp 1184 7971
imp 7970 7972
all 7973
= 7258 1119
imp 7975 89
all 7976
imp 7977 89
imp 7978 191
= 7337 1035
imp 7980 89
all 7981
imp 7982 89
= 7342 1148
imp 7292 7406
imp 7985 89
imp 7986 89
imp 7984 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 7983 8001
imp 8002 89
imp 7979 8003
imp 8004 89
imp 8005 2069
imp 8006 89
imp 8007 89
imp 3337 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 7913 2130
imp 2395 8017
imp 8016 8018
all 8019
all 8020
= 7331 583
imp 8022 89
all 8023
imp 8024 89
imp 8025 191
= 1104 1156
imp 8027 89
all 8028
imp 8029 89
= 1109 1111
imp 7367 2046
imp 8032 89
imp 8033 89
imp 8031 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8030 8048
imp 8049 89
imp 8026 8050
imp 8051 89
imp 8052 2069
imp 8053 89
imp 8054 89
imp 1094 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
= 7132 127
imp 8064 89
all 8065
imp 8066 89
imp 8067 191
= 128 894
imp 8069 89
all 8070
imp 8071 89
= 1467 1119
imp 7166 2108
imp 8074 89
imp 8075 89
imp 8073 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8072 8090
imp 8091 89
imp 8068 8092
imp 8093 89
imp 8094 2130
imp 2104 8095
imp 8063 8096
all 8097
all 8098
all 8099
spec 2137 435 3038
spec 8100 590 8101
spec 8021 112 8102
spec 7974 17 8103
spec 7928 1 8104
mp 7882 8105 3038
mp 1796 8106 3038
mp 6996 8107 3038
refl 112
law 8109
subst 7871 112 70 8108 8110
mp 7866 7870 8111
mp 7562 7865 8112
mp 7004 7557 8113
mp 3982 3038 8114
intro 8115
gen 8116
mp 6998 6999 8117
intro 8118
dne 8119
mp 132 3038 8120
intro 8121
gen 8122
mp 6929 6965 8123
intro 8124
dne 8125
mp 117 3038 8126
intro 8127
gen 8128
mp 6926 6927 8129
intro 8130
dne 8131
intro 8132
intro 8133
gen 8134
gen 8135
intro 8136
gen 8137
gen 8138
gen 8139
mp 2483 6900 8140
intro 8141
s 3995
+ 8143 1
= 8144 127
imp 8145 89
all 8146
imp 8147 89
imp 8148 1461
= 128 3995
imp 8150 89
all 8151
imp 8152 89
= 1467 6495
+ 1148 794
= 169 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 286
all 8160
all 8161
+ 1156 590
s 8163
* 8164 5
s 8165
= 902 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 435
= 17 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
imp 8179 89
imp 8162 8180
imp 8181 89
imp 8182 89
imp 247 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 1547
imp 8192 89
imp 8193 89
imp 8154 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8153 8208
imp 8209 89
imp 8149 8210
imp 8211 89
s 3993
+ 8213 1
= 8214 435
imp 8215 89
all 8216
imp 8217 89
imp 8218 191
= 2739 3993
imp 8220 89
all 8221
imp 8222 89
= 2744 4368
+ 1111 894
= 169 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 286
all 8230
all 8231
+ 1119 761
s 8233
* 8234 5
s 8235
= 902 8236
imp 8237 89
all 8238
imp 8239 89
* 1 8236
+ 8241 435
= 17 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
imp 8249 89
imp 8232 8250
imp 8251 89
imp 8252 89
imp 247 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 2884
imp 8262 89
imp 8263 89
imp 8224 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8223 8278
imp 8279 89
imp 8219 8280
imp 8281 89
imp 8282 706
s 4007
+ 8284 1
= 8285 583
imp 8286 89
all 8287
imp 8288 89
imp 8289 191
= 1104 4007
imp 8291 89
all 8292
imp 8293 89
= 1109 5991
+ 3096 894
= 169 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 286
all 8301
all 8302
+ 1148 761
s 8304
* 8305 5
s 8306
= 902 8307
imp 8308 89
all 8309
imp 8310 89
* 1 8307
+ 8312 435
= 17 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8311 8318
imp 8319 89
imp 8320 89
imp 8303 8321
imp 8322 89
imp 8323 89
imp 247 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 2046
imp 8333 89
imp 8334 89
imp 8295 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8294 8349
imp 8350 89
imp 8290 8351
imp 8352 89
imp 8353 2743
all 8354
imp 5471 2139
imp 2371 2583
imp 8357 89
imp 8358 89
imp 5477 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 5476 8373
imp 8374 89
imp 8356 8375
imp 8376 89
= 1097 435
imp 8378 89
all 8379
imp 8380 89
imp 8381 191
= 2739 590
imp 8383 89
all 8384
imp 8385 89
= 2744 894
imp 1147 2884
imp 8388 89
imp 8389 89
imp 8387 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8386 8404
imp 8405 89
imp 8382 8406
imp 8407 89
+ 794 17
s 8409
+ 8410 1
= 8411 590
imp 8412 89
all 8413
imp 8414 89
imp 8415 191
= 2341 8409
imp 8417 89
all 8418
imp 8419 89
+ 1156 435
= 2346 8421
+ 3302 894
= 169 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 286
all 8428
all 8429
+ 1111 761
s 8431
* 8432 5
s 8433
= 902 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 435
= 17 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
imp 8447 89
imp 8430 8448
imp 8449 89
imp 8450 89
imp 247 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 2398
imp 8460 89
imp 8461 89
imp 8422 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8420 8476
imp 8477 89
imp 8416 8478
imp 8479 89
imp 8480 121
all 8481
all 8482
imp 8408 8483
= 5401 17
imp 8485 89
all 8486
imp 8487 89
imp 8488 191
= 25 761
imp 8490 89
all 8491
imp 8492 89
= 1033 1035
imp 5435 1735
imp 8495 89
imp 8496 89
imp 8494 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8493 8511
imp 8512 89
imp 8489 8513
imp 8514 89
+ 894 17
s 8516
+ 8517 1
= 8518 127
imp 8519 89
all 8520
imp 8521 89
imp 8522 191
= 128 8516
imp 8524 89
all 8525
imp 8526 89
+ 1119 435
= 1467 8528
+ 3511 894
= 169 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 286
all 8535
all 8536
+ 3096 761
s 8538
* 8539 5
s 8540
= 902 8541
imp 8542 89
all 8543
imp 8544 89
* 1 8541
+ 8546 435
= 17 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 8545 8552
imp 8553 89
imp 8554 89
imp 8537 8555
imp 8556 89
imp 8557 89
imp 247 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 2108
imp 8567 89
imp 8568 89
imp 8529 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8527 8583
imp 8584 89
imp 8523 8585
imp 8586 89
imp 8587 121
all 8588
all 8589
imp 8515 8590
all 8591
spec 2294 435 3038
spec 8592 112 8593
spec 8484 17 8594
mp 8377 8595 3038
spec 8355 1 8596
spec 8283 5 8597
= 1 3995
refl 2739
law 8600
subst 8599 2739 127 3038 8601
subst 6454 127 2739 8602 3038
mp 8212 8598 8603
mp 117 3038 8604
intro 8605
gen 8606
mp 3981 3038 8607
intro 8608
dne 8609
intro 8610
intro 8611
gen 8612
gen 8613
intro 8614
gen 8615
gen 8616
gen 8617
mp 2334 8142 8618
intro 8619
+ 435 168
s 8621
+ 8622 1
= 8623 127
imp 8624 89
all 8625
imp 8626 89
imp 8627 191
= 128 8621
imp 8629 89
all 8630
imp 8631 89
+ 761 634
= 1467 8633
+ 1119 1511
= 169 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 286
all 8640
all 8641
+ 1035 903
s 8643
* 8644 5
s 8645
= 902 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 435
= 17 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
imp 8659 89
imp 8642 8660
imp 8661 89
imp 8662 89
imp 247 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 2108
imp 8672 89
imp 8673 89
imp 8634 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8632 8688
imp 8689 89
imp 8628 8690
imp 8691 89
imp 8692 121
all 8693
imp 2290 8694
all 8695
s 2980
+ 8697 1
= 8698 112
imp 8699 89
all 8700
imp 8701 89
imp 8702 191
= 113 2980
imp 8704 89
all 8705
imp 8706 89
= 1771 4833
+ 1156 0
= 169 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 286
all 8714
all 8715
+ 894 0
s 8717
* 8718 5
s 8719
= 902 8720
imp 8721 89
all 8722
imp 8723 89
* 1 8720
+ 8725 435
= 17 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8724 8731
imp 8732 89
imp 8733 89
imp 8716 8734
imp 8735 89
imp 8736 89
imp 247 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 1848
imp 8746 89
imp 8747 89
imp 8708 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8707 8762
imp 8763 89
imp 8703 8764
imp 8765 89
imp 8766 108
all 8767
ind 2290
imp 1460 2139
imp 1503 2583
imp 8771 89
imp 8772 89
imp 1468 8773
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
imp 1466 8787
imp 8788 89
imp 8770 8789
imp 8790 89
imp 2129 4797
imp 8791 8792
= 2335 435
imp 8794 89
all 8795
imp 8796 89
imp 8797 1461
= 2739 583
imp 8799 89
all 8800
imp 8801 89
= 2744 794
imp 2371 2772
imp 8804 89
imp 8805 89
imp 8803 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8802 8820
imp 8821 89
imp 8798 8822
imp 8823 89
imp 8797 191
imp 2371 2884
imp 8826 89
imp 8827 89
imp 8803 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8802 8842
imp 8843 89
imp 8825 8844
imp 8845 89
imp 8846 104
imp 8824 8847
all 8848
= 1097 112
imp 8850 89
all 8851
imp 8852 89
imp 8853 1461
= 113 590
imp 8855 89
all 8856
imp 8857 89
= 1771 894
imp 1147 1823
imp 8860 89
imp 8861 89
imp 8859 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8858 8876
imp 8877 89
imp 8854 8878
imp 8879 89
imp 8853 191
imp 1147 1848
imp 8882 89
imp 8883 89
imp 8859 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8858 8898
imp 8899 89
imp 8881 8900
imp 8901 89
imp 8902 104
imp 8880 8903
all 8904
all 8905
spec 1874 112 3038
spec 8906 17 8907
spec 8849 5 8908
spec 8793 1 8909
mp 1844 8910 3038
add0 112
law 8912
subst 2638 5070 112 8913 3038
mp 1869 8911 8914
mp 104 4800 8915
intro 8916
gen 8917
mp 8768 8769 8918
= 3045 435
imp 8920 89
all 8921
imp 8922 89
imp 8923 191
= 2739 1771
imp 8925 89
all 8926
imp 8927 89
= 2744 3057
imp 3095 2884
imp 8930 89
imp 8931 89
imp 8929 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8928 8946
imp 8947 89
imp 8924 8948
imp 8949 89
imp 8950 89
all 8951
= 3377 17
imp 8953 89
all 8954
imp 8955 89
imp 8956 191
= 25 3375
imp 8958 89
all 8959
imp 8960 89
= 1033 3387
imp 3424 1735
imp 8963 89
imp 8964 89
imp 8962 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8961 8979
imp 8980 89
imp 8957 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
spec 2041 3666 3038
spec 8986 112 8987
imp 108 2743
imp 5530 8989
= 1104 17
imp 8991 89
all 8992
imp 8993 89
imp 108 2829
imp 8994 8995
all 8996
spec 125 112 3038
spec 8997 1 8998
spec 8990 5 8999
= 3377 583
imp 9001 89
all 9002
imp 9003 89
imp 9004 191
= 1104 3375
imp 9006 89
all 9007
imp 9008 89
= 1109 3387
imp 3424 2046
imp 9011 89
imp 9012 89
imp 9010 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9009 9027
imp 9028 89
imp 9005 9029
imp 9030 89
imp 9031 2743
spec 9032 1 3038
mp 8950 9033 3038
mp 706 9000 9034
s 3044
+ 9036 1
= 9037 435
imp 9038 89
all 9039
imp 9040 89
imp 9041 1461
= 2739 3044
imp 9043 89
all 9044
imp 9045 89
s 3057
= 2744 9047
= 169 3602
imp 9049 89
all 9050
imp 9051 89
imp 9052 286
all 9053
all 9054
s 3068
* 9056 5
s 9057
= 902 9058
imp 9059 89
all 9060
imp 9061 89
* 1 9058
+ 9063 435
= 17 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9062 9069
imp 9070 89
imp 9071 89
imp 9055 9072
imp 9073 89
imp 9074 89
imp 247 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 2772
imp 9084 89
imp 9085 89
imp 9048 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9046 9100
imp 9101 89
imp 9042 9102
imp 9103 89
imp 9004 1461
imp 3424 2833
imp 9106 89
imp 9107 89
imp 9010 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9009 9122
imp 9123 89
imp 9105 9124
imp 9125 89
s 3376
+ 9127 1
= 9128 583
imp 9129 89
all 9130
imp 9131 89
imp 9132 191
= 1104 3376
imp 9134 89
all 9135
imp 9136 89
s 3387
= 1109 9138
s 3389
= 169 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 286
all 9145
all 9146
s 3397
* 9148 5
s 9149
= 902 9150
imp 9151 89
all 9152
imp 9153 89
* 1 9150
+ 9155 435
= 17 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9154 9161
imp 9162 89
imp 9163 89
imp 9147 9164
imp 9165 89
imp 9166 89
imp 247 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 2046
imp 9176 89
imp 9177 89
imp 9139 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9137 9192
imp 9193 89
imp 9133 9194
imp 9195 89
imp 9196 108
imp 9126 9197
= 3583 590
imp 9199 89
all 9200
imp 9201 89
imp 9202 1461
= 2341 2229
imp 9204 89
all 9205
imp 9206 89
= 2346 2239
imp 3629 2680
imp 9209 89
imp 9210 89
imp 9208 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9207 9225
imp 9226 89
imp 9203 9227
imp 9228 89
s 3582
+ 9230 1
= 9231 590
imp 9232 89
all 9233
imp 9234 89
imp 9235 191
= 2341 3582
imp 9237 89
all 9238
imp 9239 89
= 2346 2240
s 3594
= 169 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 286
all 9247
all 9248
s 3602
* 9250 5
s 9251
= 902 9252
imp 9253 89
all 9254
imp 9255 89
* 1 9252
+ 9257 435
= 17 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9256 9263
imp 9264 89
imp 9265 89
imp 9249 9266
imp 9267 89
imp 9268 89
imp 247 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 2398
imp 9278 89
imp 9279 89
imp 9241 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9240 9294
imp 9295 89
imp 9236 9296
imp 9297 89
imp 9298 108
imp 9229 9299
all 9300
+ 9047 1
= 9302 112
imp 9303 89
all 9304
imp 9305 89
imp 9306 1461
= 113 3057
imp 9308 89
all 9309
imp 9310 89
= 1771 3067
+ 3302 1148
= 169 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 286
all 9318
all 9319
* 9140 5
s 9321
= 902 9322
imp 9323 89
all 9324
imp 9325 89
* 1 9322
+ 9327 435
= 17 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9326 9333
imp 9334 89
imp 9335 89
imp 9320 9336
imp 9337 89
imp 9338 89
imp 247 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 1823
imp 9348 89
imp 9349 89
imp 9312 9350
imp 9351 89
imp 9352 89
all 9353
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
imp 9311 9364
imp 9365 89
imp 9307 9366
imp 9367 89
s 9047
+ 9369 1
= 9370 112
imp 9371 89
all 9372
imp 9373 89
imp 9374 191
= 113 9047
imp 9376 89
all 9377
imp 9378 89
= 1771 3068
s 9313
= 169 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 286
all 9386
all 9387
s 9140
* 9389 5
s 9390
= 902 9391
imp 9392 89
all 9393
imp 9394 89
* 1 9391
+ 9396 435
= 17 9397
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 9395 9402
imp 9403 89
imp 9404 89
imp 9388 9405
imp 9406 89
imp 9407 89
imp 247 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 1848
imp 9417 89
imp 9418 89
imp 9380 9419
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
imp 9379 9433
imp 9434 89
imp 9375 9435
imp 9436 89
imp 9437 108
imp 9368 9438
all 9439
all 9440
spec 2215 2217 3038
spec 9441 127 9442
spec 9301 1 9443
spec 9198 5 9444
mp 8950 9445 3038
imp 2824 2139
imp 1184 2146
imp 9448 89
imp 9449 89
imp 1258 9450
imp 9451 89
imp 9452 89
imp 2830 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 2829 9467
imp 9468 89
imp 9447 9469
imp 9470 89
+ 583 369
= 9472 1
+ 17 435
+ 51 9474
= 1 3044
= 3044 1
+ 9474 51
+ 112 583
+ 9479 51
= 9480 1
+ 51 435
+ 17 9482
= 4763 4519
+ 127 8
+ 5 128
= 9485 9486
all 9487
spec 34 17 3038
spec 9488 51 9489
spec 9484 435 9490
+ 435 51
+ 17 9492
+ 583 51
+ 112 9494
= 9495 113
+ 1 583
= 1104 9497
spec 15 435 3038
spec 9498 51 9499
refl 9493
law 9501
subst 9496 9492 9482 9500 9502
+ 9479 1
+ 112 1104
= 9504 9505
+ 3666 1
= 9507 9485
all 9508
spec 23 17 3038
spec 9509 435 9510
spec 9506 51 9511
subst 9481 9493 9483 9503 9512
subst 9481 9483 9475 9491 9513
s 9474
= 1 9480
+ 9474 0
s 9517
+ 9479 0
s 9519
= 9520 193
add0 9474
law 9522
refl 9518
law 9524
subst 9521 9517 9474 9523 9525
addS 9474 0
law 9527
subst 9481 9518 9515 9526 9528
refl 9478
law 9530
subst 9516 9478 9515 9529 9531
= 3044 193
spec 9498 17 9499
refl 2218
law 9535
subst 9533 2217 9474 9534 9536
subst 9477 9515 9478 9532 9537
subst 9477 9478 9475 9514 9538
subst 9476 2218 9475 9539 9536
+ 435 5663
+ 51 112
+ 583 9542
= 9543 1
+ 51 2217
+ 51 1771
= 9546 302
refl 9545
law 9548
subst 9547 2217 9474 9534 9549
+ 583 302
+ 51 1104
= 9551 9552
+ 590 8
+ 5 2341
= 9554 9555
all 9556
spec 34 435 3038
spec 9557 51 9558
spec 9553 17 9559
subst 9544 9545 9475 9550 9560
= 9472 1104
= 369 1
+ 17 51
= 113 4752
spec 15 17 3038
spec 9565 51 9566
+ 112 51
= 1 9568
= 9568 1
s 5075
s 5070
= 9572 193
refl 9571
law 9574
subst 9573 5075 17 5215 9575
addS 17 0
law 9577
subst 9570 9571 168 9576 9578
refl 9564
law 9580
subst 9569 9564 168 9579 9581
subst 9563 9564 5663 9567 9582
refl 8621
law 9584
subst 9562 168 5663 9583 9585
subst 9473 9541 9475 9561 9586
subst 9473 9475 2218 9540 9587
subst 9471 8621 2218 9588 3038
mp 9104 9446 9589
mp 204 9035 9590
mp 5015 3038 9591
intro 9592
gen 9593
mp 8952 8988 9594
intro 9595
dne 9596
intro 9597
gen 9598
intro 9599
gen 9600
mp 8696 8919 9601
intro 9602
gen 9603
gen 9604
gen 9605
mp 2295 8620 9606
intro 9607
imp 2139 89
= 112 193
imp 9610 89
all 9611
spec 198 17 3038
mp 9609 9613 3038
= 2335 17
imp 9615 89
all 9616
imp 9617 89
imp 9618 191
= 25 583
imp 9620 89
all 9621
imp 9622 89
= 1033 794
imp 2371 1735
imp 9625 89
imp 9626 89
imp 9624 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9623 9641
imp 9642 89
imp 9619 9643
imp 9644 89
imp 9645 89
all 9646
spec 6963 1 6964
spec 130 1 3038
= 3666 1
= 1 112
= 2335 168
imp 9652 89
all 9653
imp 9654 89
imp 9655 6146
+ 634 112
= 9657 794
= 169 1511
imp 9659 89
all 9660
imp 9661 89
imp 9662 286
all 9663
all 9664
s 903
* 9666 5
s 9667
= 633 9668
imp 9669 89
all 9670
imp 9671 89
* 1 9668
+ 9673 127
= 17 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9672 9679
imp 9680 89
imp 9681 89
imp 9665 9682
imp 9683 89
imp 9684 89
imp 247 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 6153
imp 9694 89
imp 9695 89
imp 2371 9696
imp 9697 89
imp 9698 89
imp 9658 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 754 9713
imp 9714 89
imp 9656 9715
imp 9716 89
s 844
+ 9718 1
= 9719 168
imp 9720 89
all 9721
imp 9722 89
imp 9723 2139
= 9657 1043
= 169 3104
imp 9726 89
all 9727
imp 9728 89
imp 9729 286
all 9730
all 9731
s 1157
* 9733 5
s 9734
= 902 9735
imp 9736 89
all 9737
imp 9738 89
* 1 9735
+ 9740 435
= 17 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 9739 9746
imp 9747 89
imp 9748 89
imp 9732 9749
imp 9750 89
imp 9751 89
imp 247 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9693 2146
imp 9761 89
imp 9762 89
imp 9760 9763
imp 9764 89
imp 9765 89
imp 9725 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 848 9780
imp 9781 89
imp 9724 9782
imp 9783 89
s 938
+ 9785 1
= 9786 369
imp 9787 89
all 9788
imp 9789 89
imp 9790 6146
= 736 938
imp 9792 89
all 9793
imp 9794 89
= 1912 1511
= 169 3310
imp 9797 89
all 9798
imp 9799 89
imp 9800 286
all 9801
all 9802
s 1120
* 9804 5
s 9805
= 902 9806
imp 9807 89
all 9808
imp 9809 89
* 1 9806
+ 9811 435
= 17 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9810 9817
imp 9818 89
imp 9819 89
imp 9803 9820
imp 9821 89
imp 9822 89
imp 247 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 1948 6153
imp 9832 89
imp 9833 89
imp 9831 9834
imp 9835 89
imp 9836 89
imp 9796 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9795 9851
imp 9852 89
imp 9791 9853
imp 9854 89
= 1097 369
imp 9856 89
all 9857
imp 9858 89
imp 9859 191
= 736 590
imp 9861 89
all 9862
imp 9863 89
= 1912 894
imp 1147 1951
imp 9866 89
imp 9867 89
imp 9865 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9864 9882
imp 9883 89
imp 9860 9884
imp 9885 89
= 112 8
imp 9886 9887
imp 8880 9888
imp 9855 9889
+ 9666 1
= 9891 632
imp 9892 89
all 9893
imp 9894 89
imp 9895 1102
= 633 903
imp 9897 89
all 9898
imp 9899 89
= 1578 1476
= 169 3519
imp 9902 89
all 9903
imp 9904 89
imp 9905 286
all 9906
all 9907
s 3104
* 9909 5
s 9910
= 902 9911
imp 9912 89
all 9913
imp 9914 89
* 1 9911
+ 9916 435
= 17 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9915 9922
imp 9923 89
imp 9924 89
imp 9908 9925
imp 9926 89
imp 9927 89
imp 247 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 1614 1190
imp 9937 89
imp 9938 89
imp 9936 9939
imp 9940 89
imp 9941 89
imp 9901 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9900 9956
imp 9957 89
imp 9896 9958
imp 9959 89
= 5401 127
imp 9961 89
all 9962
imp 9963 89
imp 9964 1461
= 128 761
imp 9966 89
all 9967
imp 9968 89
= 1467 1035
imp 5435 1547
imp 9971 89
imp 9972 89
imp 9970 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9969 9987
imp 9988 89
imp 9965 9989
imp 9990 89
= 5401 632
imp 9992 89
all 9993
imp 9994 89
imp 9995 191
= 633 761
imp 9997 89
all 9998
imp 9999 89
= 1578 1035
imp 5435 1621
imp 10002 89
imp 10003 89
imp 10001 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10000 10018
imp 10019 89
imp 9996 10020
imp 10021 89
= 127 8
imp 10022 10023
imp 9991 10024
imp 9960 10025
all 10026
+ 1921 1
= 10028 634
imp 10029 89
all 10030
imp 10031 89
imp 10032 2139
= 902 1043
imp 10034 89
all 10035
imp 10036 89
+ 903 112
= 10038 1157
= 169 3735
imp 10040 89
all 10041
imp 10042 89
imp 10043 286
all 10044
all 10045
s 3310
* 10047 5
s 10048
= 902 10049
imp 10050 89
all 10051
imp 10052 89
* 1 10049
+ 10054 435
= 17 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10053 10060
imp 10061 89
imp 10062 89
imp 10046 10063
imp 10064 89
imp 10065 89
imp 247 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
= 633 1660
imp 10075 89
all 10076
imp 10077 89
+ 1665 127
= 17 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10078 10084
imp 10085 89
imp 10086 89
imp 1657 10087
imp 10088 89
imp 10089 89
imp 247 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 2146
imp 10099 89
imp 10100 89
imp 10074 10101
imp 10102 89
imp 10103 89
imp 10039 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10037 10118
imp 10119 89
imp 10033 10120
imp 10121 89
= 7065 435
imp 10123 89
all 10124
imp 10125 89
imp 10126 1461
= 2739 794
imp 10128 89
all 10129
imp 10130 89
= 2744 1156
imp 7099 2772
imp 10133 89
imp 10134 89
imp 10132 10135
imp 10136 89
imp 10137 89
all 10138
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
imp 10131 10149
imp 10150 89
imp 10127 10151
imp 10152 89
= 7065 634
imp 10154 89
all 10155
imp 10156 89
imp 10157 191
= 902 794
imp 10159 89
all 10160
imp 10161 89
= 10038 1156
imp 10098 1618
imp 10164 89
imp 10165 89
imp 7099 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10162 10183
imp 10184 89
imp 10158 10185
imp 10186 89
imp 10187 2171
imp 10153 10188
imp 10122 10189
all 10190
all 10191
+ 1587 1
= 10193 632
imp 10194 89
all 10195
imp 10196 89
imp 10197 2139
= 633 1511
imp 10199 89
all 10200
imp 10201 89
= 1578 1120
= 169 3865
imp 10204 89
all 10205
imp 10206 89
imp 10207 286
all 10208
all 10209
s 3519
* 10211 5
s 10212
= 902 10213
imp 10214 89
all 10215
imp 10216 89
* 1 10213
+ 10218 435
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10217 10224
imp 10225 89
imp 10226 89
imp 10210 10227
imp 10228 89
imp 10229 89
imp 247 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 2149
imp 10239 89
imp 10240 89
imp 10203 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10202 10255
imp 10256 89
imp 10198 10257
imp 10258 89
imp 8067 1461
imp 7166 1547
imp 10261 89
imp 10262 89
imp 8073 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 8072 10277
imp 10278 89
imp 10260 10279
imp 10280 89
= 7132 632
imp 10282 89
all 10283
imp 10284 89
imp 10285 191
= 633 894
imp 10287 89
all 10288
imp 10289 89
= 1578 1119
imp 7166 1621
imp 10292 89
imp 10293 89
imp 10291 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10290 10308
imp 10309 89
imp 10286 10310
imp 10311 89
imp 10312 2171
imp 10281 10313
imp 10259 10314
all 10315
all 10316
all 10317
spec 2178 435 3038
spec 10318 5 10319
spec 10192 17 10320
spec 10027 1 10321
spec 9890 112 10322
= 9786 5
imp 10324 89
all 10325
imp 10326 89
imp 10327 6146
= 8 938
imp 10329 89
all 10330
imp 10331 89
= 892 1511
imp 965 6153
imp 10334 89
imp 10335 89
imp 9831 10336
imp 10337 89
imp 10338 89
imp 10333 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10332 10353
imp 10354 89
imp 10328 10355
imp 10356 89
subst 10357 127 6 3038 3038
mp 9784 10323 10358
mp 9645 10359 3038
= 1097 5
imp 10361 89
all 10362
imp 10363 89
imp 10364 1102
= 8 590
imp 10366 89
all 10367
imp 10368 89
= 892 894
imp 965 1190
imp 10371 89
imp 10372 89
imp 1147 10373
imp 10374 89
imp 10375 89
imp 10370 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10369 10390
imp 10391 89
imp 10365 10392
imp 10393 89
subst 10394 127 6 3038 3038
mp 9717 10360 10395
refl 17
law 10397
subst 9651 17 4752 10396 10398
subst 9650 4752 17 10399 4758
mp 114 9649 10400
intro 10401
mp 132 3038 10402
intro 10403
gen 10404
mp 9647 9648 10405
intro 10406
dne 10407
mp 117 3038 10408
intro 10409
gen 10410
mp 9612 9614 10411
intro 10412
dne 10413
mp 108 3038 10414
intro 10415
= 1973 0
imp 10417 89
all 10418
imp 10419 89
imp 10420 1231
= 2 632
imp 10422 89
all 10423
imp 10424 89
= 1233 938
imp 2007 1291
imp 10427 89
imp 10428 89
imp 10426 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10425 10443
imp 10444 89
imp 10421 10445
imp 10446 89
imp 10420 191
imp 2007 2939
imp 10449 89
imp 10450 89
imp 10426 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10425 10465
imp 10466 89
imp 10448 10467
imp 10468 89
= 1644 0
imp 10470 89
all 10471
imp 10472 89
imp 10473 1461
= 2 634
imp 10475 89
all 10476
imp 10477 89
= 1233 903
imp 1685 2995
imp 10480 89
imp 10481 89
imp 10479 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10478 10496
imp 10497 89
imp 10474 10498
imp 10499 89
imp 10473 191
imp 1685 2939
imp 10502 89
imp 10503 89
imp 10479 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10478 10518
imp 10519 89
imp 10501 10520
imp 10521 89
imp 10522 104
imp 10500 10523
= 9719 0
imp 10525 89
all 10526
imp 10527 89
imp 10528 1461
= 2 844
imp 10530 89
all 10531
imp 10532 89
= 1233 1043
imp 9760 2995
imp 10535 89
imp 10536 89
imp 10534 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10533 10551
imp 10552 89
imp 10529 10553
imp 10554 89
imp 10528 191
imp 9760 2939
imp 10557 89
imp 10558 89
imp 10534 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10533 10573
imp 10574 89
imp 10556 10575
imp 10576 89
imp 10577 104
imp 10555 10578
all 10579
= 9786 112
imp 10581 89
all 10582
imp 10583 89
imp 10584 1461
= 113 938
imp 10586 89
all 10587
imp 10588 89
= 1771 1511
imp 9831 1823
imp 10591 89
imp 10592 89
imp 10590 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10589 10607
imp 10608 89
imp 10585 10609
imp 10610 89
imp 10584 191
imp 9831 1848
imp 10613 89
imp 10614 89
imp 10590 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10589 10629
imp 10630 89
imp 10612 10631
imp 10632 89
imp 10633 104
imp 10611 10634
all 10635
all 10636
spec 1874 369 3038
spec 10637 0 10638
spec 10580 1 10639
spec 10524 51 10640
= 1644 5
imp 10642 89
all 10643
imp 10644 89
imp 10645 1461
= 8 634
imp 10647 89
all 10648
imp 10649 89
= 892 903
imp 965 1544
imp 10652 89
imp 10653 89
imp 1685 10654
imp 10655 89
imp 10656 89
imp 10651 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10650 10671
imp 10672 89
imp 10646 10673
imp 10674 89
subst 10675 17 0 3038 3038
mp 10469 10641 10676
spec 1312 369 3038
mp 10447 10677 10678
subst 4801 1 51 10679 4901
imp 2930 1231
imp 1796 1291
imp 10682 89
imp 10683 89
imp 2936 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 2935 10698
imp 10699 89
imp 10681 10700
imp 10701 89
imp 2930 1461
imp 1796 2995
imp 10704 89
imp 10705 89
imp 2936 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 2935 10720
imp 10721 89
imp 10703 10722
imp 10723 89
imp 5265 2139
imp 1282 2146
imp 10726 89
imp 10727 89
imp 1503 10728
imp 10729 89
imp 10730 89
imp 5271 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 5270 10745
imp 10746 89
imp 10725 10747
imp 10748 89
imp 5292 4797
imp 10749 10750
imp 5311 1461
imp 2371 2995
imp 10753 89
imp 10754 89
imp 5317 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 5316 10769
imp 10770 89
imp 10752 10771
imp 10772 89
imp 5338 104
imp 10773 10774
all 10775
spec 8906 0 8907
spec 10776 5 10777
spec 10751 51 10778
= 902 5
imp 10780 89
all 10781
imp 10782 89
imp 10783 2139
= 892 761
imp 965 2146
imp 10786 89
imp 10787 89
imp 1503 10788
imp 10789 89
imp 10790 89
imp 10785 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 6696 10805
imp 10806 89
imp 10784 10807
imp 10808 89
subst 10809 17 0 3038 3038
mp 10724 10779 10810
spec 1312 112 3038
mp 10702 10811 10812
subst 4797 51 1 10680 10813
mp 104 4800 10814
mp 108 3038 10815
intro 10816
mp 9609 10416 10817
intro 10818
dne 10819
intro 10820
intro 10821
gen 10822
gen 10823
gen 10824
gen 10825
mp 2216 9608 10826
intro 10827
= 9719 634
imp 10829 89
all 10830
imp 10831 89
imp 10832 6146
= 902 844
imp 10834 89
all 10835
imp 10836 89
= 10038 1043
imp 10098 6153
imp 10839 89
imp 10840 89
imp 9760 10841
imp 10842 89
imp 10843 89
imp 10838 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10837 10858
imp 10859 89
imp 10833 10860
imp 10861 89
imp 10832 191
imp 9760 10166
imp 10864 89
imp 10865 89
imp 10838 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10837 10880
imp 10881 89
imp 10863 10882
imp 10883 89
imp 10884 6366
imp 10862 10885
= 9786 844
imp 10887 89
all 10888
imp 10889 89
imp 10890 1461
= 2335 938
imp 10892 89
all 10893
imp 10894 89
+ 1043 112
= 10896 1511
= 633 9735
imp 10898 89
all 10899
imp 10900 89
+ 9740 127
= 17 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10901 10907
imp 10908 89
imp 10909 89
imp 9732 10910
imp 10911 89
imp 10912 89
imp 247 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 1544
imp 10922 89
imp 10923 89
imp 9831 10924
imp 10925 89
imp 10926 89
imp 10897 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10895 10941
imp 10942 89
imp 10891 10943
imp 10944 89
imp 10890 191
imp 10921 1618
imp 10947 89
imp 10948 89
imp 9831 10949
imp 10950 89
imp 10951 89
imp 10897 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10895 10966
imp 10967 89
imp 10946 10968
imp 10969 89
imp 10970 104
imp 10945 10971
all 10972
= 9891 112
imp 10974 89
all 10975
imp 10976 89
imp 10977 1461
= 113 903
imp 10979 89
all 10980
imp 10981 89
= 1771 1476
imp 9936 1823
imp 10984 89
imp 10985 89
imp 10983 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 10982 11000
imp 11001 89
imp 10978 11002
imp 11003 89
imp 10977 191
imp 9936 1848
imp 11006 89
imp 11007 89
imp 10983 11008
imp 11009 89
imp 11010 89
all 11011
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
imp 10982 11022
imp 11023 89
imp 11005 11024
imp 11025 89
imp 11026 104
imp 11004 11027
all 11028
all 11029
spec 1874 632 3038
spec 11030 369 11031
spec 10973 17 11032
spec 10886 8 11033
mp 2170 11034 3038
imp 8797 2139
imp 2371 6433
imp 11037 89
imp 11038 89
imp 8803 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 8802 11053
imp 11054 89
imp 11036 11055
imp 11056 89
= 2335 634
imp 11058 89
all 11059
imp 11060 89
imp 11061 191
= 902 583
imp 11063 89
all 11064
imp 11065 89
= 10038 794
imp 2371 10166
imp 11068 89
imp 11069 89
imp 11067 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11066 11084
imp 11085 89
imp 11062 11086
imp 11087 89
= 25 0
imp 10832 11089
+ 583 127
* 59 11091
= 11092 17
imp 11093 89
imp 999 11094
imp 11095 89
imp 11096 89
imp 10098 11097
imp 11098 89
imp 11099 89
imp 9760 11100
imp 11101 89
imp 11102 89
imp 10838 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 10837 11117
imp 11118 89
imp 11090 11119
imp 11120 89
imp 11088 11121
imp 11057 11122
imp 1101 1461
imp 1147 2833
imp 11125 89
imp 11126 89
imp 1110 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 1108 11141
imp 11142 89
imp 11124 11143
imp 11144 89
= 1097 844
imp 11146 89
all 11147
imp 11148 89
imp 11149 191
= 10896 894
imp 1147 10949
imp 11152 89
imp 11153 89
imp 11151 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 2339 11168
imp 11169 89
imp 11150 11170
imp 11171 89
imp 10890 216
imp 10921 1692
imp 11174 89
imp 11175 89
imp 9831 11176
imp 11177 89
imp 11178 89
imp 10897 11179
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
imp 11190 89
all 11191
imp 11192 89
imp 10895 11193
imp 11194 89
imp 11173 11195
imp 11196 89
imp 11172 11197
imp 11145 11198
all 11199
= 5401 112
imp 11201 89
all 11202
imp 11203 89
imp 11204 1461
= 113 761
imp 11206 89
all 11207
imp 11208 89
= 1771 1035
imp 5435 1823
imp 11211 89
imp 11212 89
imp 11210 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11209 11227
imp 11228 89
imp 11205 11229
imp 11230 89
= 5401 369
imp 11232 89
all 11233
imp 11234 89
imp 11235 191
= 736 761
imp 11237 89
all 11238
imp 11239 89
= 1912 1035
imp 5435 1951
imp 11242 89
imp 11243 89
imp 11241 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11240 11258
imp 11259 89
imp 11236 11260
imp 11261 89
= 9891 369
imp 11263 89
all 11264
imp 11265 89
imp 11266 216
= 736 903
imp 11268 89
all 11269
imp 11270 89
= 1912 1476
imp 9936 2010
imp 11273 89
imp 11274 89
imp 11272 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11271 11289
imp 11290 89
imp 11267 11291
imp 11292 89
imp 11262 11293
imp 11231 11294
all 11295
all 11296
spec 2036 127 3038
spec 11297 112 11298
spec 11200 5 11299
spec 11123 1 11300
mp 1568 11301 3038
mp 1642 11302 3038
mp 1716 11035 11303
intro 11304
intro 11305
intro 11306
gen 11307
gen 11308
gen 11309
gen 11310
gen 11311
mp 2179 10828 11312
intro 11313
imp 1101 2139
imp 1147 9450
imp 11316 89
imp 11317 89
imp 1110 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 1108 11332
imp 11333 89
imp 11315 11334
imp 11335 89
= 5401 590
imp 11337 89
all 11338
imp 11339 89
imp 11340 1461
= 2341 761
imp 11342 89
all 11343
imp 11344 89
= 2346 1035
imp 5435 2680
imp 11347 89
imp 11348 89
imp 11346 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11345 11363
imp 11364 89
imp 11341 11365
imp 11366 89
imp 11340 191
imp 5435 2398
imp 11369 89
imp 11370 89
imp 11346 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11345 11385
imp 11386 89
imp 11368 11387
imp 11388 89
imp 11389 104
imp 11367 11390
= 7065 761
imp 11392 89
all 11393
imp 11394 89
imp 11395 1461
= 3051 794
imp 11397 89
all 11398
imp 11399 89
= 3056 1156
imp 7099 5810
imp 11402 89
imp 11403 89
imp 11401 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11400 11418
imp 11419 89
imp 11396 11420
imp 11421 89
imp 11395 191
imp 7099 3134
imp 11424 89
imp 11425 89
imp 11401 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11400 11440
imp 11441 89
imp 11423 11442
imp 11443 89
imp 11444 104
imp 11422 11445
all 11446
imp 7752 191
imp 7166 1848
imp 11449 89
imp 11450 89
imp 7758 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 7757 11465
imp 11466 89
imp 11448 11467
imp 11468 89
imp 11469 104
imp 7779 11470
all 11471
all 11472
spec 1874 583 3038
spec 11473 435 11474
spec 11447 1 11475
spec 11391 17 11476
mp 2067 11477 3038
mp 11336 11478 3038
subst 4801 1 17 11479 4901
subst 6145 17 1 11480 6258
subst 6057 112 5 6143 11481
subst 6055 59 419 11482 3038
intro 11483
mp 2070 3038 6265
intro 11485
dne 11486
mp 2068 11484 11487
intro 11488
mp 2067 3038 3038
intro 11490
intro 11491
mp 2070 3038 11492
intro 11493
dne 11494
mp 2067 11489 11495
intro 11496
mp 2071 3038 3038
intro 11498
intro 11499
mp 2073 3038 11500
intro 11501
dne 11502
mp 2071 11497 11503
intro 11504
mp 2073 3038 6289
intro 11506
dne 11507
mp 1094 11505 11508
intro 11509
mp 2074 11510 3038
mp 6054 3038 11511
intro 11512
gen 11513
mp 2076 3038 11514
intro 11515
dne 11516
mp 6053 3038 11517
intro 11518
gen 11519
mp 2079 3038 11520
intro 11521
dne 11522
intro 11523
intro 11524
intro 11525
gen 11526
gen 11527
gen 11528
gen 11529
gen 11530
mp 2138 11314 11531
intro 11532
s 369
+ 11534 1
= 11535 17
imp 11536 89
all 11537
imp 11538 89
imp 11539 191
= 25 369
imp 11541 89
all 11542
imp 11543 89
= 1033 844
= 902 1923
imp 11546 89
all 11547
imp 11548 89
+ 1928 435
= 17 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11557 89
imp 1920 11558
imp 11559 89
imp 11560 89
imp 247 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 1735
imp 11570 89
imp 11571 89
imp 11545 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11544 11586
imp 11587 89
imp 11540 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
all 11593
imp 2041 11594
all 11595
imp 311 191
imp 11089 89
all 11598
imp 11599 89
= 1033 0
= 902 234
imp 11602 89
all 11603
imp 11604 89
+ 239 435
= 17 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11605 11611
imp 11612 89
imp 11613 89
imp 289 11614
imp 11615 89
imp 11616 89
imp 247 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 1735
imp 11626 89
imp 11627 89
imp 11601 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11600 11642
imp 11643 89
imp 11597 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
all 11649
ind 2041
imp 315 890
imp 216 89
all 11653
imp 11654 89
= 892 0
imp 11625 1008
imp 11657 89
imp 11658 89
imp 11656 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11655 11673
imp 11674 89
imp 11652 11675
imp 11676 89
spec 11647 0 3038
imp 315 11677
spec 1031 0 3038
spec 11679 1 11680
= 0 1
imp 11682 89
imp 11683 315
imp 97 11684
spec 210 0 3038
spec 11685 1 11686
spec 97 1 3038
mp 97 11687 11688
subst 191 0 1 3038 6886
mp 191 3038 11690
intro 11691
mp 11683 11689 11692
mp 315 11681 11693
mp 11677 11678 11694
intro 11695
mp 11649 3038 11696
intro 11697
imp 315 1231
imp 11625 1880
imp 11700 89
imp 11701 89
imp 11656 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11655 11716
imp 11717 89
imp 11699 11718
imp 11719 89
spec 11647 51 3038
subst 4801 1 0 3038 4901
spec 1312 0 3038
subst 11720 0 1 11722 11723
mp 11720 11721 11724
intro 11725
mp 11649 3038 11726
intro 11727
mp 192 11698 11728
intro 11729
dne 11730
gen 11731
mp 11650 11651 11732
spec 198 1 3038
mp 192 11734 3038
imp 2210 89
all 11736
imp 11737 89
= 633 17
imp 11739 89
all 11740
imp 11741 89
imp 11742 191
= 1033 590
imp 1796 1735
imp 11745 89
imp 11746 89
imp 11744 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 5010 11761
imp 11762 89
imp 11743 11763
imp 11764 89
imp 11765 89
all 11766
= 902 17
imp 11768 89
all 11769
imp 11770 89
imp 11771 191
= 1033 761
imp 1503 1735
imp 11774 89
imp 11775 89
imp 11773 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 5525 11790
imp 11791 89
imp 11772 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
spec 11797 1 3038
= 1644 127
imp 11799 89
all 11800
imp 11801 89
imp 11802 191
= 128 634
imp 11804 89
all 11805
imp 11806 89
= 1467 903
imp 1685 2108
imp 11809 89
imp 11810 89
imp 11808 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11807 11825
imp 11826 89
imp 11803 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
= 902 369
imp 11833 89
all 11834
imp 11835 89
imp 11836 191
= 1912 761
imp 1503 1951
imp 11839 89
imp 11840 89
imp 11838 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 2875 11855
imp 11856 89
imp 11837 11857
imp 11858 89
imp 11859 89
all 11860
imp 9647 89
spec 11862 6 3038
= 9719 435
imp 11864 89
all 11865
imp 11866 89
imp 11867 191
= 2739 844
imp 11869 89
all 11870
imp 11871 89
= 2744 1043
imp 9760 2884
imp 11874 89
imp 11875 89
imp 11873 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11872 11890
imp 11891 89
imp 11868 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11802 216
imp 1538 1692
imp 11899 89
imp 11900 89
imp 1685 11901
imp 11902 89
imp 11903 89
imp 11808 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11807 11918
imp 11919 89
imp 11898 11920
imp 11921 89
spec 11895 8 3038
= 9719 5
imp 11924 89
all 11925
imp 11926 89
= 18 0
imp 11927 11928
= 8 844
imp 11930 89
all 11931
imp 11932 89
= 892 1043
* 59 2719
= 11935 17
imp 11936 89
imp 999 11937
imp 11938 89
imp 11939 89
imp 965 11940
imp 11941 89
imp 11942 89
imp 9760 11943
imp 11944 89
imp 11945 89
imp 11934 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11933 11960
imp 11961 89
imp 11929 11962
imp 11963 89
subst 7871 112 168 3038 8110
= 2335 632
imp 11966 89
all 11967
imp 11968 89
imp 11969 191
= 1578 794
imp 2371 1621
imp 11972 89
imp 11973 89
imp 11971 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 5588 11988
imp 11989 89
imp 11970 11990
imp 11991 89
= 9719 632
imp 11993 89
all 11994
imp 11995 89
imp 11996 11089
= 633 844
imp 11998 89
all 11999
imp 12000 89
= 1578 1043
imp 1614 11097
imp 12003 89
imp 12004 89
imp 9760 12005
imp 12006 89
imp 12007 89
imp 12002 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12001 12022
imp 12023 89
imp 11997 12024
imp 12025 89
imp 11992 12026
imp 8377 12027
imp 8381 1461
imp 1147 2772
imp 12030 89
imp 12031 89
imp 8387 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 8386 12046
imp 12047 89
imp 12029 12048
imp 12049 89
= 1097 634
imp 12051 89
all 12052
imp 12053 89
imp 12054 191
= 10038 894
imp 1147 10166
imp 12057 89
imp 12058 89
imp 12056 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 2436 12073
imp 12074 89
imp 12055 12075
imp 12076 89
= 9786 634
imp 12078 89
all 12079
imp 12080 89
imp 12081 216
= 902 938
imp 12083 89
all 12084
imp 12085 89
= 10038 1511
imp 10098 1692
imp 12088 89
imp 12089 89
imp 9831 12090
imp 12091 89
imp 12092 89
imp 12087 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12086 12107
imp 12108 89
imp 12082 12109
imp 12110 89
imp 12077 12111
imp 12050 12112
all 12113
spec 11297 17 11298
spec 12114 5 12115
spec 12028 1 12116
mp 2326 12117 3038
mp 11859 12118 3038
subst 11964 168 112 11965 12119
mp 11922 11923 12120
intro 12121
mp 11897 3038 12122
intro 12123
gen 12124
mp 11861 11863 12125
intro 12126
dne 12127
mp 11832 3038 12128
intro 12129
gen 12130
mp 11767 11798 12131
intro 12132
dne 12133
mp 11738 3038 12134
intro 12135
gen 12136
mp 196 11735 12137
intro 12138
dne 12139
mp 11593 3038 12140
intro 12141
+ 270 1
= 12143 5
imp 12144 89
all 12145
imp 12146 89
imp 12147 1231
= 8 168
imp 12149 89
all 12150
imp 12151 89
= 892 634
= 902 9668
imp 12154 89
all 12155
imp 12156 89
+ 9673 435
= 17 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12157 12163
imp 12164 89
imp 12165 89
imp 9665 12166
imp 12167 89
imp 12168 89
imp 247 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 1880
imp 12178 89
imp 12179 89
imp 12153 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12152 12194
imp 12195 89
imp 12148 12196
imp 12197 89
spec 11591 51 3038
= 11535 5
imp 12200 89
all 12201
imp 12202 89
imp 12203 1231
= 8 369
imp 12205 89
all 12206
imp 12207 89
= 892 844
imp 11569 1880
imp 12210 89
imp 12211 89
imp 12209 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12208 12226
imp 12227 89
imp 12204 12228
imp 12229 89
spec 1312 6 3038
subst 12230 0 1 11722 12231
mp 12198 12199 12232
intro 12233
mp 11593 3038 12234
intro 12235
mp 192 12142 12236
intro 12237
dne 12238
gen 12239
intro 12240
gen 12241
mp 11596 11733 12242
mp 2042 11533 12243
intro 12244
imp 1765 89
= 112 17
imp 12247 89
= 17 112
imp 12249 89
imp 6366 89
= 633 5
imp 12252 89
all 12253
imp 12254 89
imp 12251 12255
imp 706 12256
spec 210 17 3038
spec 12257 112 12258
imp 10783 89
imp 12260 6696
spec 1316 112 3038
spec 12261 17 12262
mp 12246 12263 3038
mp 1770 12259 12264
subst 9651 17 112 3038 10398
mp 12247 3038 12266
intro 12267
mp 12250 12265 12268
imp 1648 11928
imp 1614 11940
imp 12271 89
imp 12272 89
imp 1685 12273
imp 12274 89
imp 12275 89
imp 1650 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 638 12290
imp 12291 89
imp 12270 12292
imp 12293 89
imp 1572 1461
imp 1614 1544
imp 12296 89
imp 12297 89
imp 1503 12298
imp 12299 89
imp 12300 89
imp 1579 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 1577 12315
imp 12316 89
imp 12295 12317
imp 12318 89
+ 632 5
= 12320 435
imp 8797 6146
imp 2371 6322
imp 12323 89
imp 12324 89
imp 8803 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 8802 12339
imp 12340 89
imp 12322 12341
imp 12342 89
imp 10832 4528
* 59 3375
= 12345 17
imp 12346 89
imp 999 12347
imp 12348 89
imp 12349 89
imp 10098 12350
imp 12351 89
imp 12352 89
imp 9760 12353
imp 12354 89
imp 12355 89
imp 10838 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 10837 12370
imp 12371 89
imp 12344 12372
imp 12373 89
imp 11088 12374
imp 12343 12375
imp 12321 12376
+ 634 17
= 12378 583
imp 12379 11199
all 12380
+ 844 17
= 12382 590
= 5401 938
imp 12384 89
all 12385
imp 12386 89
imp 12387 191
+ 1511 112
= 12389 1035
= 633 9806
imp 12391 89
all 12392
imp 12393 89
+ 9811 127
= 17 12395
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 12394 12400
imp 12401 89
imp 12402 89
imp 9803 12403
imp 12404 89
imp 12405 89
imp 247 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 1618
imp 12415 89
imp 12416 89
imp 5435 12417
imp 12418 89
imp 12419 89
imp 12390 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 7037 12434
imp 12435 89
imp 12388 12436
imp 12437 89
= 9891 938
imp 12439 89
all 12440
imp 12441 89
imp 12442 216
= 1097 903
imp 12444 89
all 12445
imp 12446 89
= 12389 1476
imp 12414 1692
imp 12449 89
imp 12450 89
imp 9936 12451
imp 12452 89
imp 12453 89
imp 12448 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12447 12468
imp 12469 89
imp 12443 12470
imp 12471 89
imp 12438 12472
imp 11367 12473
imp 12383 12474
all 12475
all 12476
= 1455 761
= 7065 127
imp 12479 89
all 12480
imp 12481 89
imp 12482 1461
= 128 794
imp 12484 89
all 12485
imp 12486 89
= 1467 1156
imp 7099 1547
imp 12489 89
imp 12490 89
imp 12488 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12487 12505
imp 12506 89
imp 12483 12507
imp 12508 89
= 7065 632
imp 12510 89
all 12511
imp 12512 89
imp 12513 191
= 633 794
imp 12515 89
all 12516
imp 12517 89
= 1578 1156
imp 7099 1621
imp 12520 89
imp 12521 89
imp 12519 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12518 12536
imp 12537 89
imp 12514 12538
imp 12539 89
= 10028 632
imp 12541 89
all 12542
imp 12543 89
imp 12544 216
= 633 1043
imp 12546 89
all 12547
imp 12548 89
= 1578 1157
imp 10074 1695
imp 12551 89
imp 12552 89
imp 12550 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12549 12567
imp 12568 89
imp 12545 12569
imp 12570 89
imp 12540 12571
imp 12509 12572
imp 12478 12573
all 12574
all 12575
all 12576
spec 1723 127 3038
spec 12577 112 12578
spec 12477 1 12579
spec 12381 17 12580
spec 12377 5 12581
mp 1908 12582 3038
mp 8791 12583 3038
mp 12319 12584 3038
mp 12294 3038 12585
intro 12586
gen 12587
mp 1910 12269 12588
intro 12589
dne 12590
mp 2031 3038 12591
intro 12592
imp 1648 191
imp 1685 1621
imp 12595 89
imp 12596 89
imp 1650 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 638 12611
imp 12612 89
imp 12594 12613
imp 12614 89
= 1 18
= 13 51
= 736 112
imp 12618 89
all 12619
imp 12620 89
imp 12621 1231
= 1771 583
imp 1820 1288
imp 12624 89
imp 12625 89
imp 1070 12626
imp 12627 89
imp 12628 89
imp 12623 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 7596 12643
imp 12644 89
imp 12622 12645
imp 12646 89
imp 12621 1461
imp 1070 1823
imp 12649 89
imp 12650 89
imp 12623 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 7596 12665
imp 12666 89
imp 12648 12667
imp 12668 89
= 633 127
imp 12670 89
all 12671
imp 12672 89
imp 12673 2139
= 1467 590
imp 1796 2583
imp 12676 89
imp 12677 89
imp 12675 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 7600 12692
imp 12693 89
imp 12674 12694
imp 12695 89
imp 12673 191
imp 1796 2108
imp 12698 89
imp 12699 89
imp 12675 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 7600 12714
imp 12715 89
imp 12697 12716
imp 12717 89
imp 12718 4797
imp 12696 12719
= 902 435
imp 12721 89
all 12722
imp 12723 89
imp 12724 1461
= 2744 761
imp 1503 2772
imp 12727 89
imp 12728 89
imp 12726 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 7611 12743
imp 12744 89
imp 12725 12745
imp 12746 89
imp 12724 191
imp 1503 2884
imp 12749 89
imp 12750 89
imp 12726 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 7611 12765
imp 12766 89
imp 12748 12767
imp 12768 89
imp 12769 104
imp 12747 12770
all 12771
= 2335 112
imp 12773 89
all 12774
imp 12775 89
imp 12776 1461
= 113 583
imp 12778 89
all 12779
imp 12780 89
= 1771 794
imp 2371 1823
imp 12783 89
imp 12784 89
imp 12782 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12781 12799
imp 12800 89
imp 12777 12801
imp 12802 89
imp 12776 191
imp 2371 1848
imp 12805 89
imp 12806 89
imp 12782 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12781 12821
imp 12822 89
imp 12804 12823
imp 12824 89
imp 12825 104
imp 12803 12826
all 12827
all 12828
spec 1874 17 3038
spec 12829 17 12830
spec 12772 5 12831
spec 12720 51 12832
subst 2604 112 17 3038 3038
mp 12669 12833 12834
spec 1901 17 3038
mp 12647 12835 12836
subst 6058 5 51 12837 6142
= 302 51
imp 1642 191
imp 1572 12840
imp 9645 191
imp 9618 12842
all 12843
spec 1760 112 3038
spec 12844 168 12845
spec 12841 1 12846
= 7 632
imp 12848 89
all 12849
imp 12850 89
subst 7871 112 17 3038 8110
spec 92 168 3038
subst 12851 17 112 12852 12853
mp 1906 12847 12854
mp 1972 12855 3038
subst 4801 1 0 12856 4901
add0 51
law 12858
subst 12839 0 1 12857 12859
subst 12617 51 5 12838 12860
refl 8
law 12862
subst 12616 8 51 12861 12863
imp 12851 1231
= 1578 127
imp 1614 1288
imp 12867 89
imp 12868 89
imp 1258 12869
imp 12870 89
imp 12871 89
imp 12866 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12255 12886
imp 12887 89
imp 12865 12888
imp 12889 89
= 369 193
refl 168
law 12892
subst 12891 17 112 12852 12893
spec 1901 168 3038
subst 12890 168 369 12894 12895
subst 12615 51 8 12864 12896
mp 2031 3038 12897
intro 12898
mp 12248 12593 12899
intro 12900
dne 12901
mp 2031 3038 12902
intro 12903
= 13 0
imp 2129 191
imp 1460 12906
spec 12844 17 12845
spec 12907 5 12908
mp 1765 12909 3038
mp 1844 12910 3038
subst 6058 5 0 12911 6142
= 2 0
= 113 369
imp 12914 89
all 12915
imp 12916 89
imp 706 10783
imp 1460 12918
= 2335 5
imp 12920 89
all 12921
imp 12922 89
imp 108 12923
imp 9618 12924
all 12925
spec 125 369 3038
spec 12926 17 12927
spec 12919 168 12928
mp 1765 12929 3038
spec 102 17 3038
mp 12917 12930 12931
mp 1906 12847 12932
mp 1972 12933 3038
subst 4801 1 0 12934 4901
add0 0
law 12936
subst 12913 0 1 12935 12937
subst 12905 0 5 12912 12938
subst 12616 8 0 12939 12863
imp 10645 890
imp 1685 1008
imp 12942 89
imp 12943 89
imp 10651 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 10650 12958
imp 12959 89
imp 12941 12960
imp 12961 89
imp 10645 12962
spec 1031 369 3038
spec 12963 168 12964
= 1644 6
imp 12966 89
all 12967
imp 12968 89
imp 10783 12969
spec 175 369 3038
spec 12970 17 12971
mp 1765 12972 3038
mp 1977 12965 12973
subst 12615 0 8 12940 12974
mp 2031 3038 12975
intro 12976
mp 12246 12904 12977
intro 12978
dne 12979
intro 12980
intro 12981
gen 12982
gen 12983
gen 12984
gen 12985
mp 2037 12245 12986
intro 12987
spec 888 1 3038
= 169 17
imp 12990 89
all 12991
imp 12992 89
imp 12993 1231
= 25 17
imp 12995 89
all 12996
imp 12997 89
= 1033 435
imp 1094 1288
imp 13000 89
imp 13001 89
imp 930 13002
imp 13003 89
imp 13004 89
imp 12999 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 12998 13019
imp 13020 89
imp 12994 13021
imp 13022 89
* 52 51
= 13024 1
= 4486 5
= 5075 17
= 1283 5
imp 13028 12647
imp 1341 13029
imp 1437 13030
imp 1437 13031
imp 13027 13032
= 5070 112
= 902 974
imp 13035 89
all 13036
imp 13037 89
+ 979 435
= 17 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
imp 13046 89
imp 972 13047
imp 13048 89
imp 13049 89
imp 247 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 12673 1231
imp 1538 1288
imp 13060 89
imp 13061 89
imp 1796 13062
imp 13063 89
imp 13064 89
imp 12675 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 7600 13079
imp 13080 89
imp 13059 13081
imp 13082 89
imp 1284 13083
imp 1341 13084
imp 2104 13085
imp 13058 13086
imp 13034 13087
all 13088
= 2980 127
imp 12724 1231
imp 2769 1288
imp 13092 89
imp 13093 89
imp 1503 13094
imp 13095 89
imp 13096 89
imp 12726 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 7611 13111
imp 13112 89
imp 13091 13113
imp 13114 89
imp 1284 13115
imp 1341 13116
imp 965 13117
imp 1258 13118
imp 13090 13119
all 13120
all 13121
= 2335 583
imp 13123 89
all 13124
imp 13125 89
imp 13126 1231
= 1104 583
imp 13128 89
all 13129
imp 13130 89
= 1109 794
imp 1184 1288
imp 13133 89
imp 13134 89
imp 2371 13135
imp 13136 89
imp 13137 89
imp 13132 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13131 13152
imp 13153 89
imp 13127 13154
imp 13155 89
imp 1284 13156
imp 999 13157
imp 1094 13158
imp 930 13159
imp 12999 13160
all 13161
all 13162
all 13163
= 1097 590
imp 13165 89
all 13166
imp 13167 89
imp 13168 1102
= 2341 590
imp 13170 89
all 13171
imp 13172 89
= 2346 894
imp 2395 1190
imp 13175 89
imp 13176 89
imp 1147 13177
imp 13178 89
imp 13179 89
imp 13174 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13173 13194
imp 13195 89
imp 13169 13196
imp 13197 89
imp 1096 13198
imp 999 13199
imp 1820 13200
imp 1070 13201
imp 12623 13202
all 13203
all 13204
all 13205
all 13206
imp 5405 1102
imp 5435 1193
imp 13209 89
imp 13210 89
imp 5411 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 5410 13225
imp 13226 89
imp 13208 13227
imp 13228 89
imp 1096 13229
imp 999 13230
imp 1094 13231
imp 1796 13232
imp 11744 13233
all 13234
all 13235
all 13236
all 13237
all 13238
spec 1225 5 3038
spec 13239 5 13240
spec 13207 51 13241
spec 13164 0 13242
spec 13122 1 13243
spec 13089 1 13244
spec 13033 51 13245
add0 5
law 13247
mp 13026 13246 13248
mp 843 13249 3038
mp 843 13250 3038
mp 301 13251 3038
* 5 51
* 13253 51
= 13254 1
spec 53 1 3038
= 13254 52
refl 13024
law 13258
subst 13257 52 1 13256 13259
subst 13255 52 1 13256 13260
mp 13025 13252 13261
mp 13023 3038 13262
intro 13263
gen 13264
mp 887 12989 13265
intro 13266
dne 13267
gen 13268
mp 1902 12988 13269
intro 13270
= 127 112
= 435 127
= 69 193
imp 13274 89
all 13275
= 59 0
imp 13277 89
spec 198 59 3038
= 0 59
imp 315 11683
spec 189 0 3038
spec 13281 59 13282
= 302 148
imp 13284 89
all 13285
imp 13286 89
imp 315 13287
imp 564 13288
spec 322 5 3038
spec 13289 1 13290
imp 6132 315
spec 1726 583 3038
spec 13292 5 13293
mp 1820 13294 3038
mp 311 13291 13295
= 736 940
imp 13297 89
all 13298
imp 13299 89
+ 945 112
= 17 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13300 13306
imp 13307 89
imp 13308 89
imp 937 13309
imp 13310 89
imp 13311 89
imp 247 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 315
spec 1726 112 3038
spec 13321 1 13322
mp 999 13323 3038
mp 315 13296 13324
mp 319 13283 13325
= 1 69
refl 59
law 13328
subst 13327 59 0 3038 13329
mp 13280 13326 13330
intro 13331
mp 13278 13279 13332
= 583 435
* 583 193
* 435 193
= 13335 13336
* 590 193
= 13338 13335
= 590 583
imp 13339 13340
* 761 193
= 13342 221
= 761 5
imp 13343 13344
all 13345
spec 229 583 3038
spec 13346 435 13347
spec 13341 1 13348
* 590 1
* 583 1
= 13350 13351
* 590 419
= 13353 1
* 69 583
* 435 69
* 419 590
= 13357 1
= 127 1
* 69 435
* 419 583
= 13361 1
* 17 435
* 5 13363
* 583 419
= 1 13365
= 13365 1
* 5 17
* 435 13368
* 17 112
* 583 13370
= 13371 1
* 5 7612
* 583 112
* 17 13374
= 13375 70
* 1 583
= 13351 13377
spec 66 435 3038
spec 13378 17 13379
refl 13373
law 13381
subst 13376 7612 13363 13380 13382
* 5 435
* 13384 17
* 17 583
* 13386 1
* 17 13351
= 13387 13388
* 148 1
* 112 59
= 13390 13391
all 13392
spec 86 5 3038
spec 13393 435 13394
spec 13389 17 13395
* 7614 17
* 7622 112
* 1 112
= 13398 13399
spec 13378 5 13379
refl 13397
law 13402
subst 13400 7614 13384 13401 13403
= 1 13398
* 7622 1
* 583 70
= 13406 13407
* 590 5
* 13409 1
* 590 59
= 13410 13411
all 13412
spec 86 435 3038
spec 13413 5 13414
spec 13408 17 13415
subst 13405 13397 13369 13416 13403
subst 13372 13397 13385 13404 13417
subst 13372 13385 13373 13396 13418
subst 13372 13373 13364 13383 13419
= 13365 13351
= 324 13399
spec 66 17 3038
spec 13422 5 13423
refl 13356
law 13425
subst 13421 69 13368 13424 13426
subst 13367 13369 13364 13420 13427
subst 13366 13356 13364 13428 13426
* 13368 435
* 13370 1
* 17 324
= 13431 13432
spec 13393 17 13394
spec 13433 435 13434
= 13361 13377
refl 13360
law 13437
subst 13436 69 13368 13424 13438
subst 13362 13430 13364 13435 13439
subst 13362 13364 13356 13429 13440
= 1 13361
= 3375 761
= 435 0
imp 11395 13444
* 59 794
= 13446 17
imp 13447 89
imp 999 13448
imp 13449 89
imp 13450 89
imp 3131 13451
imp 13452 89
imp 13453 89
imp 7099 13454
imp 13455 89
imp 13456 89
imp 11401 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 11400 13471
imp 13472 89
imp 13445 13473
imp 13474 89
= 7132 794
imp 13476 89
all 13477
imp 13478 89
= 583 0
imp 13479 13480
= 3257 894
imp 13482 89
all 13483
imp 13484 89
= 3262 1119
* 59 894
= 13487 17
imp 13488 89
imp 999 13489
imp 13490 89
imp 13491 89
imp 3337 13492
imp 13493 89
imp 13494 89
imp 7166 13495
imp 13496 89
imp 13497 89
imp 13486 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13485 13512
imp 13513 89
imp 13481 13514
imp 13515 89
= 2229 794
= 1097 1159
imp 13518 89
all 13519
imp 13520 89
+ 1164 590
= 17 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13521 13527
imp 13528 89
imp 13529 89
imp 1155 13530
imp 13531 89
imp 13532 89
imp 247 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
* 324 583
= 13542 127
imp 6924 13543
imp 7222 13544
imp 13541 13545
imp 13517 13546
imp 13516 13547
= 7258 894
imp 13549 89
all 13550
imp 13551 89
= 590 0
imp 13552 13553
= 3467 1035
imp 13555 89
all 13556
imp 13557 89
= 3472 1148
* 59 1035
= 13560 17
imp 13561 89
imp 999 13562
imp 13563 89
imp 13564 89
imp 3546 13565
imp 13566 89
imp 13567 89
imp 7292 13568
imp 13569 89
imp 13570 89
imp 13559 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13558 13585
imp 13586 89
imp 13554 13587
imp 13588 89
= 3057 894
= 5401 1122
imp 13591 89
all 13592
imp 13593 89
+ 1127 761
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
imp 13602 89
imp 1118 13603
imp 13604 89
imp 13605 89
imp 247 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
= 6148 435
imp 6106 13615
imp 1184 13616
imp 13614 13617
imp 13590 13618
imp 13589 13619
all 13620
= 7331 1035
imp 13622 89
all 13623
imp 13624 89
= 761 0
imp 13625 13626
= 3684 1156
imp 13628 89
all 13629
imp 13630 89
= 3689 1111
* 59 1156
= 13633 17
imp 13634 89
imp 999 13635
imp 13636 89
imp 13637 89
imp 3762 13638
imp 13639 89
imp 13640 89
imp 7367 13641
imp 13642 89
imp 13643 89
imp 13632 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13631 13658
imp 13659 89
imp 13627 13660
imp 13661 89
= 3387 1035
imp 6132 1186
imp 2395 13664
imp 5435 13665
imp 13663 13666
imp 13662 13667
all 13668
all 13669
= 7444 1156
imp 13671 89
all 13672
imp 13673 89
= 794 0
imp 13674 13675
= 3850 1119
imp 13677 89
all 13678
imp 13679 89
= 3855 3096
* 59 1119
= 13682 17
imp 13683 89
imp 999 13684
imp 13685 89
imp 13686 89
imp 3892 13687
imp 13688 89
imp 13689 89
imp 7478 13690
imp 13691 89
imp 13692 89
imp 13681 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13680 13707
imp 13708 89
imp 13676 13709
imp 13710 89
imp 999 13447
imp 3131 13712
imp 7099 13713
imp 11401 13714
imp 13711 13715
all 13716
all 13717
all 13718
+ 3104 1
= 13720 1119
imp 13721 89
all 13722
imp 13723 89
imp 13724 1102
= 7337 1148
imp 13726 89
all 13727
imp 13728 89
= 7342 3302
v n22
= 169 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 286
all 13736
all 13737
s 3857
* 13739 5
s 13740
= 902 13741
imp 13742 89
all 13743
imp 13744 89
* 1 13741
+ 13746 435
= 17 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13745 13752
imp 13753 89
imp 13754 89
imp 13738 13755
imp 13756 89
imp 13757 89
imp 247 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 7403 1190
imp 13767 89
imp 13768 89
imp 13766 13769
imp 13770 89
imp 13771 89
imp 13730 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13729 13786
imp 13787 89
imp 13725 13788
imp 13789 89
imp 3337 1443
imp 7166 13791
imp 13486 13792
imp 13790 13793
all 13794
all 13795
all 13796
all 13797
+ 3310 1
= 13799 583
imp 13800 89
all 13801
imp 13802 89
imp 13803 1102
= 1104 1111
imp 13805 89
all 13806
imp 13807 89
= 1109 3511
v n23
= 169 13810
imp 13811 89
all 13812
imp 13813 89
imp 13814 286
all 13815
all 13816
s 7368
* 13818 5
s 13819
= 902 13820
imp 13821 89
all 13822
imp 13823 89
* 1 13820
+ 13825 435
= 17 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13824 13831
imp 13832 89
imp 13833 89
imp 13817 13834
imp 13835 89
imp 13836 89
imp 247 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 1193
imp 13846 89
imp 13847 89
imp 13809 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13808 13862
imp 13863 89
imp 13804 13864
imp 13865 89
= 1033 1148
imp 7292 1444
imp 13867 13868
imp 13866 13869
all 13870
all 13871
all 13872
all 13873
all 13874
spec 1453 761 3038
spec 13875 590 13876
spec 13798 435 13877
spec 13719 127 13878
spec 13670 112 13879
spec 13621 17 13880
spec 13548 5 13881
mp 13475 13882 3038
mp 13443 13883 3038
mp 7222 13884 3038
mp 1796 13885 3038
mp 965 13886 3038
subst 13442 13360 112 13887 13438
subst 13359 13360 13356 13441 13888
imp 11395 13480
imp 3131 13492
imp 13891 89
imp 13892 89
imp 7099 13893
imp 13894 89
imp 13895 89
imp 11401 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 11400 13910
imp 13911 89
imp 13890 13912
imp 13913 89
imp 13479 13553
imp 3337 13565
imp 13916 89
imp 13917 89
imp 7166 13918
imp 13919 89
imp 13920 89
imp 13486 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13485 13935
imp 13936 89
imp 13915 13937
imp 13938 89
* 324 590
= 13940 127
imp 6924 13941
imp 7222 13942
imp 13541 13943
imp 13517 13944
imp 13939 13945
imp 13552 13626
imp 3546 13638
imp 13948 89
imp 13949 89
imp 7292 13950
imp 13951 89
imp 13952 89
imp 13559 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13558 13967
imp 13968 89
imp 13947 13969
imp 13970 89
= 1185 435
imp 6106 13972
imp 1184 13973
imp 13614 13974
imp 13590 13975
imp 13971 13976
all 13977
imp 13625 13675
imp 3762 13687
imp 13980 89
imp 13981 89
imp 7367 13982
imp 13983 89
imp 13984 89
imp 13632 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13631 13999
imp 14000 89
imp 13979 14001
imp 14002 89
imp 6132 13447
imp 2395 14004
imp 5435 14005
imp 13663 14006
imp 14003 14007
all 14008
all 14009
= 894 0
imp 13674 14011
* 59 1148
= 14013 17
imp 14014 89
imp 999 14015
imp 14016 89
imp 14017 89
imp 3892 14018
imp 14019 89
imp 14020 89
imp 7478 14021
imp 14022 89
imp 14023 89
imp 13681 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 13680 14038
imp 14039 89
imp 14012 14040
imp 14041 89
imp 999 13488
imp 3131 14043
imp 7099 14044
imp 11401 14045
imp 14042 14046
all 14047
all 14048
all 14049
spec 13798 583 13877
spec 14050 127 14051
spec 14010 112 14052
spec 13978 17 14053
spec 13946 5 14054
mp 13914 14055 3038
mp 13443 14056 3038
mp 7222 14057 3038
mp 1796 14058 3038
mp 965 14059 3038
subst 13358 112 13356 13889 14060
* 5 13386
= 1 13357
* 13368 583
spec 13433 583 13434
* 1 590
= 13357 14066
refl 13355
law 14068
subst 14067 69 13368 13424 14069
subst 13358 14064 14062 14065 14070
subst 14063 13355 14062 14071 14069
* 583 13368
* 590 13370
= 14074 1
* 5 7622
* 590 112
* 17 14077
= 14078 70
= 13350 14066
spec 66 583 3038
spec 14080 17 14081
refl 14076
law 14083
subst 14079 7622 13386 14082 14084
* 5 583
* 14086 17
* 17 590
* 14088 1
* 17 13350
= 14089 14090
spec 13393 583 13394
spec 14091 17 14092
* 583 5
* 14094 17
* 590 17
* 14096 112
= 14097 13399
spec 14080 5 14081
refl 14095
law 14100
subst 14098 14094 14086 14099 14101
= 1 14097
* 14096 1
* 590 70
= 14104 14105
* 761 5
* 14107 1
* 761 59
= 14108 14109
all 14110
spec 86 583 3038
spec 14111 5 14112
spec 14106 17 14113
subst 14103 14095 14073 14114 14101
subst 14075 14095 14087 14102 14115
subst 14075 14087 14076 14093 14116
subst 14075 14076 14062 14085 14117
= 13353 13350
* 583 69
refl 14120
law 14121
subst 14119 69 13368 13424 14122
subst 13354 14073 14062 14118 14123
subst 13354 14062 13355 14072 14124
subst 13354 13355 13356 14061 14125
subst 13352 69 193 3038 14126
mp 13337 13349 14127
mp 13334 3038 14128
intro 14129
gen 14130
mp 13276 13333 14131
intro 14132
dne 14133
mp 13273 3038 14134
intro 14135
gen 14136
mp 5583 5584 14137
intro 14138
dne 14139
mp 13272 3038 14140
intro 14141
gen 14142
mp 6926 6927 14143
intro 14144
dne 14145
mp 12247 3038 14146
intro 14147
gen 14148
mp 6926 6927 14149
intro 14150
dne 14151
mp 37 3038 14152
intro 14153
gen 14154
mp 1769 12264 14155
intro 14156
dne 14157
mp 104 3038 14158
intro 14159
spec 12907 1 12908
mp 1765 14161 3038
mp 1869 14162 3038
subst 4801 1 0 14163 4901
subst 4797 0 1 14164 12911
mp 104 3038 14165
intro 14166
mp 12246 14160 14167
intro 14168
dne 14169
intro 14170
intro 14171
gen 14172
gen 14173
gen 14174
gen 14175
mp 1875 13271 14176
intro 14177
mp 1732 3038 3038
intro 14179
intro 14180
mp 1755 3038 14181
intro 14182
dne 14183
mp 1731 14184 3038
intro 14185
intro 14186
gen 14187
gen 14188
gen 14189
mp 1761 14178 14190
intro 14191
imp 1368 315
all 14193
imp 1726 14194
all 14195
imp 1341 315
all 14197
ind 1726
spec 1343 1 3038
mp 1341 14200 3038
subst 4801 1 51 14201 4901
spec 306 0 3038
subst 315 51 1 14202 14203
intro 14204
gen 14205
mp 14198 14199 14206
= 169 938
imp 14208 89
all 14209
imp 14210 89
imp 14211 286
all 14212
all 14213
* 1643 5
s 14215
= 736 14216
imp 14217 89
all 14218
imp 14219 89
* 1 14216
+ 14221 112
= 17 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14220 14227
imp 14228 89
imp 14229 89
imp 14214 14230
imp 14231 89
imp 14232 89
imp 247 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
= 5 374
imp 14242 89
imp 999 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14241 14248
spec 1412 5 3038
spec 14249 1 14250
mp 1368 14251 3038
subst 6058 5 1403 3038 6142
= 302 369
imp 14254 89
all 14255
imp 14256 89
= 302 632
imp 14258 89
all 14259
imp 14260 89
= 302 639
imp 14262 89
all 14263
imp 14264 89
imp 315 14265
imp 14261 14266
spec 322 168 3038
spec 14267 1 14268
spec 306 17 3038
mp 14257 14269 14270
imp 999 315
spec 14272 1 3038
mp 1402 14273 3038
mp 315 14271 14274
subst 315 1403 5 14253 14275
intro 14276
mp 1404 3038 3038
intro 14278
intro 14279
mp 1406 3038 14280
intro 14281
dne 14282
mp 1404 14277 14283
intro 14284
mp 1402 3038 3038
intro 14286
intro 14287
mp 1406 3038 14288
intro 14289
dne 14290
mp 1402 14285 14291
intro 14292
mp 1407 14293 3038
mp 311 3038 14294
intro 14295
gen 14296
mp 1409 14252 14297
intro 14298
dne 14299
intro 14300
gen 14301
intro 14302
gen 14303
mp 14196 14207 14304
mp 1727 14192 14305
intro 14306
imp 10832 11928
imp 10098 11940
imp 14309 89
imp 14310 89
imp 9760 14311
imp 14312 89
imp 14313 89
imp 10838 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 10837 14328
imp 14329 89
imp 14308 14330
imp 14331 89
= 2498 0
imp 10890 14333
* 59 2656
= 14335 17
imp 14336 89
imp 999 14337
imp 14338 89
imp 14339 89
imp 10921 14340
imp 14341 89
imp 14342 89
imp 9831 14343
imp 14344 89
imp 14345 89
imp 10897 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 10895 14360
imp 14361 89
imp 14334 14362
imp 14363 89
imp 12442 11656
* 59 2651
= 14366 17
imp 14367 89
imp 999 14368
imp 14369 89
imp 14370 89
imp 12414 14371
imp 14372 89
imp 14373 89
imp 9936 14374
imp 14375 89
imp 14376 89
imp 12448 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 12447 14391
imp 14392 89
imp 14365 14393
imp 14394 89
* 634 1
* 973 14396
* 14397 892
* 938 17
= 14398 14399
* 903 112
s 14401
+ 14402 1
= 14403 9668
imp 14404 89
all 14405
imp 14406 89
+ 9673 14401
= 17 14408
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 14407 14413
imp 14414 89
imp 14415 89
imp 9665 14416
imp 14417 89
imp 14418 89
imp 247 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
* 1043 127
s 14428
+ 14429 1
= 14430 1923
imp 14431 89
all 14432
imp 14433 89
+ 1928 14428
= 17 14435
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
imp 14434 14440
imp 14441 89
imp 14442 89
imp 1920 14443
imp 14444 89
imp 14445 89
imp 247 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
* 1511 435
s 14455
+ 14456 1
= 14457 1589
imp 14458 89
all 14459
imp 14460 89
+ 1594 14455
= 17 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14461 14467
imp 14468 89
imp 14469 89
imp 1586 14470
imp 14471 89
imp 14472 89
imp 247 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
+ 844 634
= 14482 938
+ 938 844
= 14484 903
* 1476 583
s 14486
+ 14487 1
= 14488 1660
imp 14489 89
all 14490
imp 14491 89
+ 1665 14486
= 17 14493
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 14492 14498
imp 14499 89
imp 14500 89
imp 1657 14501
imp 14502 89
imp 14503 89
imp 247 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
= 736 1923
imp 14513 89
all 14514
imp 14515 89
+ 1928 112
= 17 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 14516 14522
imp 14523 89
imp 14524 89
imp 1920 14525
imp 14526 89
imp 14527 89
imp 247 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
* 14399 1
* 14537 1686
= 14538 14401
= 10028 903
imp 14540 89
all 14541
imp 14542 89
= 1686 0
imp 14543 14544
= 5401 1043
imp 14546 89
all 14547
imp 14548 89
+ 1476 112
= 14550 1157
= 633 9911
imp 14552 89
all 14553
imp 14554 89
+ 9916 127
= 17 14556
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14555 14561
imp 14562 89
imp 14563 89
imp 9908 14564
imp 14565 89
imp 14566 89
imp 247 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
* 59 5703
= 14576 17
imp 14577 89
imp 999 14578
imp 14579 89
imp 14580 89
imp 14575 14581
imp 14582 89
imp 14583 89
imp 10074 14584
imp 14585 89
imp 14586 89
imp 14551 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14549 14601
imp 14602 89
imp 14545 14603
imp 14604 89
imp 14539 14605
imp 14536 14606
imp 14481 14607
imp 14512 14608
imp 14485 14609
+ 903 938
= 14611 1043
* 1157 590
s 14613
+ 14614 1
= 14615 9735
imp 14616 89
all 14617
imp 14618 89
+ 9740 14613
= 17 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 14619 14625
imp 14626 89
imp 14627 89
imp 9732 14628
imp 14629 89
imp 14630 89
imp 247 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
= 736 1589
imp 14640 89
all 14641
imp 14642 89
+ 1594 112
= 17 14644
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 14643 14649
imp 14650 89
imp 14651 89
imp 1586 14652
imp 14653 89
imp 14654 89
imp 247 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
= 11935 14428
= 10193 1043
imp 14665 89
all 14666
imp 14667 89
= 2719 0
imp 14668 14669
= 7065 1511
imp 14671 89
all 14672
imp 14673 89
+ 1157 112
= 14675 1120
= 633 10049
imp 14677 89
all 14678
imp 14679 89
+ 10054 127
= 17 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14680 14686
imp 14687 89
imp 14688 89
imp 10046 14689
imp 14690 89
imp 14691 89
imp 247 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
* 59 5849
= 14701 17
imp 14702 89
imp 999 14703
imp 14704 89
imp 14705 89
imp 14700 14706
imp 14707 89
imp 14708 89
imp 10238 14709
imp 14710 89
imp 14711 89
imp 14676 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14674 14726
imp 14727 89
imp 14670 14728
imp 14729 89
imp 14664 14730
imp 14663 14731
imp 10098 14732
imp 14639 14733
imp 14612 14734
all 14735
+ 1043 903
= 14737 1511
= 736 1660
imp 14739 89
all 14740
imp 14741 89
+ 1665 112
= 17 14743
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
imp 14742 14748
imp 14749 89
imp 14750 89
imp 1657 14751
imp 14752 89
imp 14753 89
imp 247 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
+ 1658 1
= 14763 1511
imp 14764 89
all 14765
imp 14766 89
= 2656 0
imp 14767 14768
= 7132 1476
imp 14770 89
all 14771
imp 14772 89
+ 1120 112
= 14774 3104
= 169 7376
imp 14776 89
all 14777
imp 14778 89
imp 14779 286
all 14780
all 14781
s 3735
* 14783 5
s 14784
= 902 14785
imp 14786 89
all 14787
imp 14788 89
* 1 14785
+ 14790 435
= 17 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 14789 14796
imp 14797 89
imp 14798 89
imp 14782 14799
imp 14800 89
imp 14801 89
imp 247 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
= 633 10213
imp 14811 89
all 14812
imp 14813 89
+ 10218 127
= 17 14815
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 14814 14820
imp 14821 89
imp 14822 89
imp 10210 14823
imp 14824 89
imp 14825 89
imp 247 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
* 59 5885
= 14835 17
imp 14836 89
imp 999 14837
imp 14838 89
imp 14839 89
imp 14834 14840
imp 14841 89
imp 14842 89
imp 14810 14843
imp 14844 89
imp 14845 89
imp 14775 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14773 14860
imp 14861 89
imp 14769 14862
imp 14863 89
imp 14336 14864
imp 14762 14865
imp 10921 14866
imp 9831 14867
imp 14738 14868
all 14869
all 14870
+ 9733 1
= 14872 1476
imp 14873 89
all 14874
imp 14875 89
= 2651 0
imp 14876 14877
= 7258 1157
imp 14879 89
all 14880
imp 14881 89
+ 3104 112
= 14883 3310
= 169 13739
imp 14885 89
all 14886
imp 14887 89
imp 14888 286
all 14889
all 14890
s 3865
* 14892 5
s 14893
= 902 14894
imp 14895 89
all 14896
imp 14897 89
* 1 14894
+ 14899 435
= 17 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14898 14905
imp 14906 89
imp 14907 89
imp 14891 14908
imp 14909 89
imp 14910 89
imp 247 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
= 633 14785
imp 14920 89
all 14921
imp 14922 89
+ 14790 127
= 17 14924
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14923 14929
imp 14930 89
imp 14931 89
imp 14782 14932
imp 14933 89
imp 14934 89
imp 247 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
* 59 5922
= 14944 17
imp 14945 89
imp 999 14946
imp 14947 89
imp 14948 89
imp 14943 14949
imp 14950 89
imp 14951 89
imp 14919 14952
imp 14953 89
imp 14954 89
imp 14884 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14882 14969
imp 14970 89
imp 14878 14971
imp 14972 89
imp 14367 14973
imp 999 14974
imp 12414 14975
imp 9936 14976
imp 12448 14977
all 14978
all 14979
all 14980
+ 9804 1
= 14982 1157
imp 14983 89
all 14984
imp 14985 89
imp 14986 1102
= 7331 1120
imp 14988 89
all 14989
imp 14990 89
+ 3310 112
= 14992 3519
= 169 13818
imp 14994 89
all 14995
imp 14996 89
imp 14997 286
all 14998
all 14999
s 7376
* 15001 5
s 15002
= 902 15003
imp 15004 89
all 15005
imp 15006 89
* 1 15003
+ 15008 435
= 17 15009
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 15007 15014
imp 15015 89
imp 15016 89
imp 15000 15017
imp 15018 89
imp 15019 89
imp 247 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
= 633 14894
imp 15029 89
all 15030
imp 15031 89
+ 14899 127
= 17 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15032 15038
imp 15039 89
imp 15040 89
imp 14891 15041
imp 15042 89
imp 15043 89
imp 247 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 1190
imp 15053 89
imp 15054 89
imp 15028 15055
imp 15056 89
imp 15057 89
imp 14993 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 14991 15072
imp 15073 89
imp 14987 15074
imp 15075 89
imp 1096 15076
imp 999 15077
imp 14575 15078
imp 10074 15079
imp 14551 15080
all 15081
all 15082
all 15083
all 15084
= 1033 1120
+ 9909 1
= 15087 583
imp 15088 89
all 15089
imp 15090 89
imp 15091 1102
= 1104 3104
imp 15093 89
all 15094
imp 15095 89
= 1109 3735
s 13731
= 169 15098
imp 15099 89
all 15100
imp 15101 89
imp 15102 286
all 15103
all 15104
s 13739
* 15106 5
s 15107
= 902 15108
imp 15109 89
all 15110
imp 15111 89
* 1 15108
+ 15113 435
= 17 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15112 15119
imp 15120 89
imp 15121 89
imp 15105 15122
imp 15123 89
imp 15124 89
imp 247 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 1193
imp 15134 89
imp 15135 89
imp 15097 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15096 15150
imp 15151 89
imp 15092 15152
imp 15153 89
imp 1096 15154
imp 999 15155
imp 1094 15156
imp 10238 15157
imp 15086 15158
all 15159
all 15160
all 15161
all 15162
all 15163
spec 1225 938 3038
spec 15164 844 15165
spec 15085 892 15166
spec 14981 634 15167
spec 14871 14399 15168
spec 14736 973 15169
spec 14610 14396 15170
= 14484 1
+ 844 435
s 15173
+ 938 583
s 15175
= 15176 193
refl 15174
law 15178
subst 15177 15173 590 3038 15179
+ 51 4027
+ 51 15181
= 1 15176
= 15176 1
+ 15181 51
+ 51 4180
+ 15186 51
= 15187 1
+ 4027 51
+ 51 15189
+ 4180 51
+ 51 15191
= 15192 302
= 15191 1
+ 51 583
+ 435 15195
spec 9553 583 9559
+ 435 9494
+ 590 51
+ 583 15199
= 15200 1104
+ 1 590
= 2341 15202
spec 15 583 3038
spec 15203 51 15204
refl 15198
law 15206
subst 15201 9494 15195 15205 15207
+ 583 2341
= 4186 15209
+ 590 5
+ 15211 1
= 15212 9554
all 15213
spec 23 435 3038
spec 15214 583 15215
spec 15210 51 15216
subst 15194 15198 15196 15208 15217
subst 15194 15196 15181 15197 15218
refl 15190
law 15220
subst 15193 15189 15181 15219 15221
+ 15186 1
+ 51 4186
= 15223 15224
+ 4462 1
+ 51 8
= 15226 15227
all 15228
spec 23 51 3038
spec 15229 4027 15230
spec 15225 51 15231
subst 15188 15190 15182 15222 15232
s 15181
= 1 15187
+ 15181 0
s 15236
+ 15186 0
s 15238
= 15239 193
add0 15181
law 15241
refl 15237
law 15243
subst 15240 15236 15181 15242 15244
addS 15181 0
law 15246
subst 15188 15237 15234 15245 15247
refl 15185
law 15249
subst 15235 15185 15234 15248 15250
= 15175 1
+ 15195 435
+ 51 590
+ 15254 583
= 15255 1
+ 51 2719
+ 51 2656
= 15258 302
spec 15203 435 15204
refl 15257
law 15261
subst 15259 2719 4027 15260 15262
+ 15254 1
+ 51 2341
= 15264 15265
spec 15229 583 15230
spec 15266 435 15267
subst 15256 15257 15181 15263 15268
= 15175 9497
= 938 1
= 1 15199
= 15199 1
s 4802
s 4833
= 15275 193
add0 583
law 15277
refl 15274
law 15279
subst 15276 4802 583 15278 15280
addS 583 0
law 15282
subst 15273 15274 844 15281 15283
refl 9494
law 15285
subst 15272 9494 844 15284 15286
subst 15271 9494 15195 15205 15287
refl 15173
law 15289
subst 15270 844 15195 15288 15290
subst 15252 15253 15181 15269 15291
subst 15177 15173 15181 15292 15179
subst 15184 15234 15185 15251 15293
subst 15184 15185 15182 15233 15294
subst 15183 15174 15182 15295 15179
+ 15195 9482
+ 15254 15195
= 15298 1
+ 583 9482
+ 51 15300
+ 590 15195
+ 51 15302
= 15303 302
= 15302 1
+ 590 302
= 15306 15265
+ 761 8
+ 5 3051
= 15308 15309
all 15310
spec 34 583 3038
spec 15311 51 15312
spec 15307 435 15313
subst 15305 15257 15181 15263 15314
refl 15301
law 15316
subst 15304 15300 15181 15315 15317
spec 15266 9482 15267
subst 15299 15301 15182 15318 15319
+ 15195 634
+ 15254 844
= 15322 15264
= 844 1
= 1 9494
= 9494 1
s 2975
= 15274 193
add0 435
law 15329
refl 15327
law 15331
subst 15328 2975 435 15330 15332
addS 435 0
law 15334
subst 15326 15327 634 15333 15335
refl 9492
law 15337
subst 15325 9492 634 15336 15338
subst 15324 9492 9482 9500 15339
refl 15321
law 15341
subst 15323 634 9482 15340 15342
+ 1 844
= 14484 15344
refl 14482
law 15346
subst 15345 844 15195 15288 15347
subst 15172 15321 15297 15343 15348
subst 15172 15297 15182 15320 15349
subst 15172 15182 15174 15296 15350
subst 15172 15174 938 15180 15351
mp 14483 15171 15352
= 736 1478
imp 15354 89
all 15355
imp 15356 89
+ 1483 112
= 17 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15357 15363
imp 15364 89
imp 15365 89
imp 1475 15366
imp 15367 89
imp 15368 89
imp 247 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
* 1476 112
s 15378
+ 15379 1
= 15380 1660
imp 15381 89
all 15382
imp 15383 89
+ 1665 15378
= 17 15385
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
imp 15384 15390
imp 15391 89
imp 15392 89
imp 1657 15393
imp 15394 89
imp 15395 89
imp 247 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15377 15404
spec 884 590 3038
spec 15405 17 15406
mp 1796 15407 3038
mp 14481 15353 15408
* 1511 112
s 15410
+ 15411 1
= 15412 1589
imp 15413 89
all 15414
imp 15415 89
+ 1594 15410
= 17 15417
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
imp 15416 15422
imp 15423 89
imp 15424 89
imp 1586 15425
imp 15426 89
imp 15427 89
imp 247 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
imp 6132 15436
spec 884 583 3038
spec 15437 5 15438
mp 1820 15439 3038
mp 14454 15409 15440
* 1043 112
s 15442
+ 15443 1
= 15444 1923
imp 15445 89
all 15446
imp 15447 89
+ 1928 15442
= 17 15449
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 15448 15454
imp 15455 89
imp 15456 89
imp 1920 15457
imp 15458 89
imp 15459 89
imp 247 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 6106 15468
spec 884 435 3038
spec 15469 1 15470
mp 6924 15471 3038
mp 14427 15441 15472
* 14399 973
* 15474 1686
= 15475 1
* 5 14396
* 15477 127
* 844 15478
* 973 1
* 15480 112
* 634 15481
+ 15479 15482
* 17 973
* 15484 435
* 938 15485
* 14399 5
* 15487 127
* 844 15488
+ 15486 15489
= 15490 1
* 844 17
* 634 17
+ 15492 15493
* 938 112
* 844 112
+ 15495 15496
* 193 112
= 15497 15498
= 1 761
= 1 15175
subst 15501 15173 590 3038 15290
refl 590
law 15503
subst 15500 590 15173 15502 15504
= 15497 1
+ 13363 13386
+ 17 15507
+ 17 15508
* 15174 17
* 15176 112
= 1 15511
= 15511 1
* 15182 17
+ 51 15186
* 15515 112
= 15516 1
* 51 17
* 15181 17
+ 15518 15519
* 51 112
* 15186 112
+ 15521 15522
= 15523 1
+ 17 15519
+ 112 15522
= 15526 113
= 15522 1
* 4027 17
+ 15518 15529
* 4180 112
+ 15521 15531
= 15532 1
+ 17 15529
+ 112 15531
= 15535 113
= 15531 1
+ 7612 7622
+ 13374 14077
= 15539 1
+ 13363 7622
* 112 583
+ 15542 14077
+ 15542 1
= 15543 15544
refl 15541
law 15546
subst 15545 7622 13386 14082 15547
+ 1 14077
= 15539 15549
refl 15538
law 15551
subst 15550 7612 13363 13380 15552
subst 15540 15541 15507 15548 15553
* 4180 1
+ 13351 13350
= 15555 15556
* 15211 1
+ 13350 59
= 15558 15559
all 15560
spec 80 435 3038
spec 15561 583 15562
spec 15557 17 15563
subst 15537 15538 15507 15554 15564
refl 15534
law 15566
subst 15536 15529 15507 15565 15567
+ 1 15531
= 15532 15569
spec 56 17 3038
refl 15530
law 15572
subst 15570 15518 17 15571 15573
subst 15533 15534 15508 15568 15574
* 15186 1
+ 55 15555
= 15576 15577
* 4462 1
+ 55 59
= 15579 15580
all 15581
spec 80 51 3038
spec 15582 4027 15583
spec 15578 17 15584
subst 15528 15530 15508 15575 15585
refl 15525
law 15587
subst 15527 15519 15508 15586 15588
+ 1 15522
= 15523 15590
refl 15520
law 15592
subst 15591 15518 17 15571 15593
subst 15524 15525 15509 15589 15594
* 15515 1
+ 55 15576
= 15596 15597
spec 15582 15181 15583
spec 15598 17 15599
subst 15517 15520 15509 15595 15600
= 15511 13399
refl 15510
law 15603
subst 15602 15174 15182 15295 15604
subst 15513 15514 15509 15601 15605
subst 15512 15510 15509 15606 15604
+ 17 13386
+ 17 13363
+ 15608 15609
* 112 590
+ 112 15611
+ 112 15542
+ 15612 15613
= 15614 1
+ 13386 15609
+ 17 15616
+ 15611 15613
+ 112 15618
= 15619 113
= 15618 1
+ 13386 13363
+ 17 15622
+ 15611 15542
+ 112 15624
= 15625 113
+ 15611 1
+ 1 15611
= 15627 15628
spec 15 13386 3038
spec 15629 13363 15630
refl 15623
law 15632
subst 15626 15622 15507 15631 15633
+ 15611 113
+ 112 15627
= 15635 15636
* 127 761
+ 15638 8
+ 15638 1
+ 5 15640
= 15639 15641
all 15642
spec 34 13386 3038
spec 15643 17 15644
spec 15637 13363 15645
subst 15621 15623 15508 15634 15646
refl 15617
law 15648
subst 15620 15616 15508 15647 15649
+ 15612 1
= 15651 15636
spec 9509 13386 9510
spec 15652 15609 15653
subst 15615 15617 15509 15650 15654
+ 15608 15493
+ 15612 15496
= 15657 15651
= 15496 1
* 9482 17
* 15195 112
= 15661 1
+ 15518 7612
+ 15521 13374
= 15664 1
+ 17 7612
+ 112 13374
= 15667 113
refl 15666
law 15669
subst 15668 7612 13363 13380 15670
+ 1 13374
= 15664 15672
refl 15663
law 15674
subst 15673 15518 17 15571 15675
subst 15665 15666 15609 15671 15676
* 15195 1
+ 55 13351
= 15678 15679
spec 15582 435 15583
spec 15680 17 15681
subst 15662 15663 15609 15677 15682
= 15496 13399
refl 15493
law 15685
subst 15684 634 9482 15340 15686
subst 15659 15660 15609 15683 15687
refl 15656
law 15689
subst 15658 15493 15609 15688 15690
+ 1 15496
= 15497 15692
= 15495 1
* 15195 17
* 15254 112
= 15696 1
+ 15518 7622
+ 15521 14077
= 15699 1
+ 17 7622
+ 112 14077
= 15702 113
refl 15701
law 15704
subst 15703 7622 13386 14082 15705
= 15699 15549
refl 15698
law 15708
subst 15707 15518 17 15571 15709
subst 15700 15701 15608 15706 15710
* 15254 1
+ 55 13350
= 15712 15713
spec 15582 583 15583
spec 15714 17 15715
subst 15697 15698 15608 15711 15716
= 15495 13399
refl 15492
law 15719
subst 15718 844 15195 15288 15720
subst 15694 15695 15608 15717 15721
refl 15494
law 15723
subst 15693 15492 15608 15722 15724
subst 15506 15656 15610 15691 15725
subst 15506 15610 15509 15655 15726
subst 15506 15509 15510 15607 15727
subst 15499 15173 590 15505 15728
* 938 1
+ 15730 15489
= 15731 15497
= 1 15485
+ 583 634
= 15734 590
imp 11340 1102
imp 5435 13177
imp 15737 89
imp 15738 89
imp 11346 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 11345 15753
imp 15754 89
imp 15736 15755
imp 15756 89
+ 590 844
= 15758 761
* 70 435
= 15760 112
imp 14536 15761
imp 1796 15762
imp 7222 15763
imp 15759 15764
imp 13475 15765
+ 761 938
= 15767 794
= 2141 127
imp 14663 15769
imp 2769 15770
imp 13541 15771
imp 15768 15772
imp 13516 15773
all 15774
+ 794 903
= 15776 894
imp 14762 6149
imp 1184 15778
imp 1147 15779
imp 15777 15780
imp 13589 15781
all 15782
all 15783
imp 999 1186
imp 2395 15785
imp 5435 15786
imp 11346 15787
imp 13662 15788
all 15789
all 15790
all 15791
imp 13674 1102
imp 3892 1190
imp 15794 89
imp 15795 89
imp 7478 15796
imp 15797 89
imp 15798 89
imp 13681 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 13680 15813
imp 15814 89
imp 15793 15815
imp 15816 89
imp 3131 1443
imp 7099 15818
imp 11401 15819
imp 15817 15820
all 15821
all 15822
all 15823
all 15824
= 13720 583
imp 15826 89
all 15827
imp 15828 89
imp 15829 1102
= 1104 1148
imp 15831 89
all 15832
imp 15833 89
= 1109 3302
imp 13766 1193
imp 15836 89
imp 15837 89
imp 15835 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15834 15852
imp 15853 89
imp 15830 15854
imp 15855 89
= 1033 1119
imp 7166 1444
imp 15857 15858
imp 15856 15859
all 15860
all 15861
all 15862
all 15863
all 15864
spec 1453 590 3038
spec 15865 583 15866
spec 15825 127 15867
spec 15792 634 15868
spec 15784 17 15869
spec 15775 5 15870
spec 15766 14396 15871
mp 15757 15872 3038
= 15758 1
subst 15501 15173 15181 15292 15290
= 15758 2341
refl 15734
law 15877
subst 15876 634 9482 15340 15878
subst 15874 15300 15181 15315 15879
subst 15874 15181 15173 15875 15880
subst 15874 15173 590 3038 15881
mp 15735 15873 15882
mp 1796 15883 3038
mp 1820 15884 3038
mp 14427 15885 15472
refl 15478
law 15887
subst 15733 15478 17 15886 15888
* 844 1
+ 15495 15890
= 15891 15497
= 1 15488
= 15173 590
imp 12387 6146
imp 12414 6153
imp 15896 89
imp 15897 89
imp 5435 15898
imp 15899 89
imp 15900 89
imp 12390 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 7037 15915
imp 15916 89
imp 15895 15917
imp 15918 89
= 7065 903
imp 15920 89
all 15921
imp 15922 89
imp 15923 1102
= 14550 1156
imp 14575 1190
imp 15926 89
imp 15927 89
imp 7099 15928
imp 15929 89
imp 15930 89
imp 15925 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 7226 15945
imp 15946 89
imp 15924 15947
imp 15948 89
= 15175 761
* 14537 127
= 15951 112
imp 6106 15952
imp 14481 15953
imp 7222 15954
imp 15950 15955
imp 15949 15956
= 7132 1043
imp 15958 89
all 15959
imp 15960 89
imp 15961 13444
= 14675 1119
imp 14700 13451
imp 15964 89
imp 15965 89
imp 7166 15966
imp 15967 89
imp 15968 89
imp 15963 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 7069 15983
imp 15984 89
imp 15962 15985
imp 15986 89
+ 903 590
= 15988 794
= 1539 127
imp 6132 15990
imp 10098 15991
imp 13541 15992
imp 15989 15993
imp 15987 15994
all 15995
= 7258 1511
imp 15997 89
all 15998
imp 15999 89
imp 16000 13480
= 14774 1148
imp 14834 13492
imp 16003 89
imp 16004 89
imp 7292 16005
imp 16006 89
imp 16007 89
imp 16002 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 7136 16022
imp 16023 89
imp 16001 16024
imp 16025 89
+ 1043 761
= 16027 894
imp 15377 2142
imp 10921 16029
imp 1147 16030
imp 16028 16031
imp 16026 16032
all 16033
all 16034
= 7331 1476
imp 16036 89
all 16037
imp 16038 89
imp 16039 13553
= 14883 1111
imp 14943 13565
imp 16042 89
imp 16043 89
imp 7367 16044
imp 16045 89
imp 16046 89
imp 16041 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 7262 16061
imp 16062 89
imp 16040 16063
imp 16064 89
imp 999 6149
imp 12414 16066
imp 5435 16067
imp 12390 16068
imp 16065 16069
all 16070
all 16071
all 16072
= 7444 1157
imp 16074 89
all 16075
imp 16076 89
imp 16077 1102
= 14992 3096
imp 7478 15055
imp 16080 89
imp 16081 89
imp 16079 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 7335 16096
imp 16097 89
imp 16078 16098
imp 16099 89
imp 14575 1443
imp 7099 16101
imp 15925 16102
imp 16100 16103
all 16104
all 16105
all 16106
all 16107
spec 15865 844 15866
spec 16108 112 16109
spec 16073 435 16110
spec 16035 17 16111
spec 15996 973 16112
spec 15957 1 16113
mp 15919 16114 3038
mp 15894 16115 3038
mp 1796 16116 3038
mp 14454 16117 15440
mp 6924 16118 3038
refl 15481
law 16120
subst 15893 15481 17 16119 16121
subst 15892 17 15481 16122 15724
subst 15732 17 15478 15889 16123
subst 15491 15494 14399 15729 16124
* 5 112
* 1 16126
* 112 435
* 5 16128
* 1 16129
* 435 583
* 112 16131
* 5 16132
* 1 16133
* 5 15542
* 1 16135
* 5 127
* 1 16137
* 127 435
* 5 16139
* 1 16140
* 127 16131
* 5 16142
* 1 16143
* 127 583
* 5 16145
* 1 16146
+ 16144 16147
+ 16141 16148
+ 16138 16149
+ 16136 16150
+ 16134 16151
+ 16130 16152
+ 16127 16153
= 1 15490
+ 16134 16136
+ 16130 16156
+ 16127 16157
+ 16150 16158
* 17 16131
* 5 16160
* 583 590
* 435 16162
* 17 16163
* 5 16164
* 435 590
* 17 16166
* 5 16167
+ 16165 16168
+ 16161 16169
+ 13364 16170
* 17 127
* 5 16172
* 17 16145
* 5 16174
* 127 16162
* 17 16176
* 5 16177
* 127 590
* 17 16179
* 5 16180
+ 16178 16181
+ 16175 16182
+ 16173 16183
+ 16171 16184
= 16185 1
+ 16136 16149
+ 16134 16187
+ 16130 16188
+ 16127 16189
+ 16138 16190
+ 16181 16170
+ 16178 16192
+ 16175 16193
+ 16173 16194
+ 13364 16195
= 16196 1
+ 16138 16189
+ 16127 16198
+ 13364 16194
+ 16173 16200
+ 16173 1
= 16201 16202
= 16200 1
+ 16138 16188
+ 16130 16205
+ 13364 16193
+ 16175 16207
+ 16175 1
= 16208 16209
= 16207 1
+ 16138 16187
+ 16134 16212
+ 13364 16192
+ 16178 16214
+ 16178 1
= 16215 16216
+ 16181 1
+ 13364 16218
+ 13364 1
+ 16181 16220
= 16219 16221
* 17 15542
+ 16223 8
+ 16223 1
+ 5 16225
= 16224 16226
all 16227
spec 34 16138 3038
spec 16228 16136 16229
spec 16222 16149 16230
refl 16213
law 16232
subst 16217 16212 16151 16231 16233
+ 13364 16216
+ 16178 16220
= 16235 16236
spec 16228 16134 16229
spec 16237 16187 16238
subst 16211 16213 16152 16234 16239
refl 16206
law 16241
subst 16210 16205 16152 16240 16242
+ 13364 16209
+ 16175 16220
= 16244 16245
spec 16228 16130 16229
spec 16246 16188 16247
subst 16204 16206 16153 16243 16248
refl 16199
law 16250
subst 16203 16198 16153 16249 16251
+ 13364 16202
+ 16173 16220
= 16253 16254
spec 16228 16127 16229
spec 16255 16189 16256
subst 16197 16199 16154 16252 16257
+ 16149 16158
+ 16138 16259
+ 16170 16184
+ 13364 16261
= 16262 16220
= 16261 1
+ 16136 16148
+ 16134 16265
+ 16130 16266
+ 16127 16267
+ 16141 16268
+ 16181 16169
+ 16178 16270
+ 16175 16271
+ 16173 16272
+ 16161 16273
= 16274 1
+ 16141 16267
+ 16127 16276
+ 16161 16272
+ 16173 16278
= 16279 16202
= 16278 1
+ 16141 16266
+ 16130 16282
+ 16161 16271
+ 16175 16284
= 16285 16209
= 16284 1
+ 16141 16265
+ 16134 16288
+ 16161 16270
+ 16178 16290
= 16291 16216
+ 16161 16218
+ 16161 1
+ 16181 16294
= 16293 16295
* 112 16162
* 17 16297
+ 16298 8
+ 16298 1
+ 5 16300
= 16299 16301
all 16302
spec 34 16141 3038
spec 16303 16136 16304
spec 16296 16148 16305
refl 16289
law 16307
subst 16292 16288 16187 16306 16308
+ 16161 16216
+ 16178 16294
= 16310 16311
spec 16303 16134 16304
spec 16312 16265 16313
subst 16287 16289 16188 16309 16314
refl 16283
law 16316
subst 16286 16282 16188 16315 16317
+ 16161 16209
+ 16175 16294
= 16319 16320
spec 16303 16130 16304
spec 16321 16266 16322
subst 16281 16283 16189 16318 16323
refl 16277
law 16325
subst 16280 16276 16189 16324 16326
+ 16161 16202
+ 16173 16294
= 16328 16329
spec 16303 16127 16304
spec 16330 16267 16331
subst 16275 16277 16190 16327 16332
+ 16148 16158
+ 16141 16334
+ 16169 16184
+ 16161 16336
= 16337 16294
= 16336 1
+ 16136 16147
+ 16134 16340
+ 16130 16341
+ 16127 16342
+ 16144 16343
+ 16181 16168
+ 16178 16345
+ 16175 16346
+ 16173 16347
+ 16165 16348
= 16349 1
+ 16144 16342
+ 16127 16351
+ 16165 16347
+ 16173 16353
= 16354 16202
= 16353 1
+ 16144 16341
+ 16130 16357
+ 16165 16346
+ 16175 16359
= 16360 16209
= 16359 1
+ 16144 16340
+ 16134 16363
+ 16165 16345
+ 16178 16365
= 16366 16216
+ 16165 16218
+ 16165 1
+ 16181 16369
= 16368 16370
* 590 761
* 583 16372
* 112 16373
* 17 16374
+ 16375 8
+ 16375 1
+ 5 16377
= 16376 16378
all 16379
spec 34 16144 3038
spec 16380 16136 16381
spec 16371 16147 16382
refl 16364
law 16384
subst 16367 16363 16265 16383 16385
+ 16165 16216
+ 16178 16369
= 16387 16388
spec 16380 16134 16381
spec 16389 16340 16390
subst 16362 16364 16266 16386 16391
refl 16358
law 16393
subst 16361 16357 16266 16392 16394
+ 16165 16209
+ 16175 16369
= 16396 16397
spec 16380 16130 16381
spec 16398 16341 16399
subst 16356 16358 16267 16395 16400
refl 16352
law 16402
subst 16355 16351 16267 16401 16403
+ 16165 16202
+ 16173 16369
= 16405 16406
spec 16380 16127 16381
spec 16407 16342 16408
subst 16350 16352 16268 16404 16409
+ 16147 16158
+ 16144 16411
+ 16168 16184
+ 16165 16413
= 16414 16369
= 16413 1
+ 16147 16157
+ 16127 16417
+ 16168 16183
+ 16173 16419
= 16420 16202
= 16419 1
+ 16147 16156
+ 16130 16423
+ 16168 16182
+ 16175 16425
= 16426 16209
= 16425 1
+ 16147 16136
+ 16134 16429
+ 16168 16181
+ 16178 16431
= 16432 16216
+ 16168 1
+ 1 16168
= 16434 16435
spec 15 16147 3038
spec 16436 16136 16437
refl 16430
law 16439
subst 16433 16429 16340 16438 16440
+ 16168 16216
+ 16178 16434
= 16442 16443
* 583 761
* 112 16445
* 17 16446
+ 16447 8
+ 16447 1
+ 5 16449
= 16448 16450
all 16451
spec 34 16147 3038
spec 16452 16134 16453
spec 16444 16136 16454
subst 16428 16430 16341 16441 16455
refl 16424
law 16457
subst 16427 16423 16341 16456 16458
+ 16168 16209
+ 16175 16434
= 16460 16461
spec 16452 16130 16453
spec 16462 16156 16463
subst 16422 16424 16342 16459 16464
refl 16418
law 16466
subst 16421 16417 16342 16465 16467
+ 16168 16202
+ 16173 16434
= 16469 16470
spec 16452 16127 16453
spec 16471 16157 16472
subst 16416 16418 16343 16468 16473
refl 16412
law 16475
subst 16415 16411 16343 16474 16476
+ 16169 1
+ 16165 16434
= 16478 16479
+ 16375 5
+ 16481 1
= 16482 16376
all 16483
spec 23 16144 3038
spec 16484 16147 16485
spec 16480 16158 16486
subst 16339 16412 16344 16477 16487
subst 16339 16344 16268 16410 16488
refl 16335
law 16490
subst 16338 16334 16268 16489 16491
+ 16170 1
+ 16161 16478
= 16493 16494
+ 16298 5
+ 16496 1
= 16497 16299
all 16498
spec 23 16141 3038
spec 16499 16148 16500
spec 16495 16158 16501
subst 16264 16335 16269 16492 16502
subst 16264 16269 16190 16333 16503
refl 16260
law 16505
subst 16263 16259 16190 16504 16506
+ 16171 1
+ 13364 16493
= 16508 16509
+ 16223 5
+ 16511 1
= 16512 16224
all 16513
spec 23 16138 3038
spec 16514 16149 16515
spec 16510 16158 16516
subst 16186 16260 16191 16507 16517
subst 16186 16191 16154 16258 16518
+ 16150 15482
+ 16171 15489
= 16521 16508
= 15489 1
+ 16127 16136
* 9482 16524
+ 16173 16181
* 15195 16526
= 16527 1
+ 16130 16134
+ 16524 16529
+ 16175 16178
+ 16526 16531
= 16532 1
+ 16136 16529
+ 16127 16534
+ 16181 16531
+ 16173 16536
= 16537 16202
= 16536 1
+ 16136 16134
+ 16130 16540
+ 16181 16178
+ 16175 16542
= 16543 16209
+ 1 16181
= 16218 16545
spec 15 16136 3038
spec 16546 16134 16547
refl 16541
law 16549
subst 16544 16540 16156 16548 16550
+ 16181 16209
+ 16175 16218
= 16552 16553
* 435 761
* 112 16555
* 17 16556
+ 16557 8
+ 16557 1
+ 5 16559
= 16558 16560
all 16561
spec 34 16136 3038
spec 16562 16130 16563
spec 16554 16134 16564
subst 16539 16541 16157 16551 16565
refl 16535
law 16567
subst 16538 16534 16157 16566 16568
+ 16526 1
+ 16173 16218
= 16570 16571
* 17 16128
+ 16573 5
+ 16574 1
+ 16573 8
= 16575 16576
all 16577
spec 23 16127 3038
spec 16578 16136 16579
spec 16572 16529 16580
subst 16533 16535 16158 16569 16581
* 51 16524
* 435 16524
+ 16583 16584
* 51 16526
* 583 16526
+ 16586 16587
= 16588 1
+ 16524 16584
+ 16526 16587
= 16591 16570
= 16587 1
* 435 16127
* 435 16136
+ 16594 16595
* 583 16173
* 583 16181
+ 16597 16598
= 16599 1
+ 16130 16595
+ 16175 16598
= 16602 16209
= 16598 1
* 435 16135
* 1 16605
* 583 16180
* 5 16607
= 16608 59
= 16607 1
* 435 15542
* 5 16611
* 583 16179
* 17 16613
= 16614 70
= 16613 1
* 16128 583
* 16145 1
* 127 13351
= 16618 16619
* 7614 1
* 435 59
= 16621 16622
all 16623
spec 86 112 3038
spec 16624 435 16625
spec 16620 583 16626
* 435 112
* 16628 583
* 583 127
* 16630 590
= 16631 14066
spec 13378 112 13379
refl 16629
law 16634
subst 16632 16628 16128 16633 16635
= 1 16631
* 16630 1
* 583 6144
= 16638 16639
spec 13413 112 13414
spec 16640 583 16641
subst 16637 16629 16611 16642 16635
subst 16616 16629 16617 16636 16643
subst 16616 16617 16132 16627 16644
refl 16612
law 16646
subst 16615 16611 16132 16645 16647
* 13384 15542
spec 13389 15542 13395
* 7614 15542
* 7622 16179
* 1 16179
= 16652 16653
refl 16651
law 16655
subst 16654 7614 13384 13401 16656
= 1 16652
spec 13408 15542 13415
subst 16658 16651 16605 16659 16656
subst 16610 16651 16649 16657 16660
subst 16610 16649 16612 16650 16661
subst 16610 16612 16133 16648 16662
refl 16606
law 16664
subst 16609 16605 16133 16663 16665
* 1 435
* 16667 16135
* 14086 1
* 5 13351
= 16669 16670
spec 86 1 3038
spec 85 435 16672
spec 16671 16135 16673
* 435 1
* 16675 16135
* 14094 16180
* 1 16180
= 16677 16678
spec 13378 1 13379
refl 16676
law 16681
subst 16679 16675 16667 16680 16682
= 1 16677
* 14094 1
* 583 59
= 16685 16686
spec 13413 1 13414
spec 16687 16135 16688
subst 16684 16676 16595 16689 16682
subst 16604 16676 16668 16683 16690
subst 16604 16668 16606 16674 16691
subst 16604 16606 16134 16666 16692
refl 16601
law 16694
subst 16603 16595 16134 16693 16695
+ 1 16598
= 16599 16697
= 16597 1
* 435 16126
* 1 16700
* 583 16172
* 5 16702
= 16703 59
= 16702 1
* 5 16628
* 17 16630
= 16707 70
refl 16706
law 16709
subst 16708 16628 16128 16633 16710
* 13384 112
spec 13389 112 13395
* 7614 112
* 7622 127
* 1 127
= 16715 16716
refl 16714
law 16718
subst 16717 7614 13384 13401 16719
= 1 16715
spec 13408 112 13415
subst 16721 16714 16700 16722 16719
subst 16705 16714 16712 16720 16723
subst 16705 16712 16706 16713 16724
subst 16705 16706 16129 16711 16725
refl 16701
law 16727
subst 16704 16700 16129 16726 16728
* 16667 16126
spec 16671 16126 16673
* 16675 16126
* 14094 16172
* 1 16172
= 16733 16734
refl 16732
law 16736
subst 16735 16675 16667 16680 16737
= 1 16733
spec 16687 16126 16688
subst 16739 16732 16594 16740 16737
subst 16699 16732 16730 16738 16741
subst 16699 16730 16701 16731 16742
subst 16699 16701 16130 16729 16743
refl 16596
law 16745
subst 16698 16594 16130 16744 16746
subst 16600 16601 16529 16696 16747
* 583 16202
+ 16597 13351
= 16749 16750
* 590 8
+ 13409 13350
= 16752 16753
all 16754
spec 74 435 3038
spec 16755 16127 16756
spec 16751 16136 16757
subst 16593 16596 16529 16748 16758
refl 16590
law 16760
subst 16592 16584 16529 16759 16761
+ 1 16587
= 16588 16763
= 16586 1
* 51 16127
* 51 16136
+ 16766 16767
* 51 16173
* 51 16181
+ 16769 16770
= 16771 1
+ 16127 16767
+ 16173 16770
= 16774 16202
spec 56 16136 3038
refl 16773
law 16777
subst 16775 16767 16136 16776 16778
+ 1 16770
= 16771 16780
spec 56 16127 3038
refl 16768
law 16783
subst 16781 16766 16127 16782 16784
subst 16772 16773 16524 16779 16785
* 51 16202
+ 16769 55
= 16787 16788
* 51 8
+ 233 55
= 16790 16791
all 16792
spec 74 51 3038
spec 16793 16127 16794
spec 16789 16136 16795
subst 16765 16768 16524 16786 16796
refl 16585
law 16798
subst 16764 16583 16524 16797 16799
subst 16589 16590 16530 16762 16800
spec 15680 16524 15681
subst 16528 16585 16530 16801 16802
subst 16528 16530 16158 16582 16803
* 9482 15481
* 15195 15488
= 16806 15678
= 15488 1
* 1 14086
+ 64 16809
* 16810 112
* 5 14088
+ 13368 16812
* 16813 127
= 16814 1
* 64 112
* 16809 112
+ 16816 16817
* 13368 127
* 16812 127
+ 16819 16820
= 16821 1
+ 16127 16817
+ 16173 16820
= 16824 16202
= 16820 1
* 14086 112
* 1 16827
* 14088 127
* 5 16829
= 16830 59
= 16829 1
* 5 13374
* 590 127
* 17 16834
= 16835 70
spec 14080 112 14081
refl 16833
law 16838
subst 16836 13374 15542 16837 16839
spec 14091 112 14092
subst 16832 16833 16135 16840 16841
refl 16828
law 16843
subst 16831 16827 16135 16842 16844
* 16812 1
* 5 14089
= 16846 16847
spec 85 14086 16672
spec 16848 112 16849
subst 16826 16828 16136 16845 16850
refl 16823
law 16852
subst 16825 16817 16136 16851 16853
+ 1 16820
= 16821 16855
* 13368 1
* 5 70
= 16857 16858
spec 85 5 16672
spec 16859 112 16860
refl 16818
law 16862
subst 16856 16816 16127 16861 16863
subst 16822 16823 16524 16854 16864
* 16813 1
+ 16857 16846
= 16866 16867
+ 13370 5
* 16869 1
+ 13431 59
= 16870 16871
all 16872
spec 80 64 3038
spec 16873 16809 16874
spec 16868 112 16875
subst 16815 16818 16524 16865 16876
= 15488 16716
= 15487 1
+ 5 14086
* 16880 1
+ 17 14088
* 16882 5
= 16883 1
+ 59 16669
* 14088 5
+ 69 16886
= 16887 1
+ 64 16669
+ 13368 16886
+ 13368 1
= 16890 16891
= 16886 1
* 5 13377
* 5 590
* 17 16895
= 16896 1
* 64 583
spec 16859 583 16860
* 69 590
= 16900 14066
* 1 17
= 70 16902
spec 66 5 3038
spec 16903 1 16904
refl 2141
law 16906
subst 16901 59 64 16905 16907
= 1 16900
spec 13393 1 13394
spec 84 583 16910
subst 16909 2141 16894 16911 16907
subst 16897 2141 16898 16908 16912
subst 16897 16898 16809 16899 16913
* 17 13409
= 16915 70
spec 14080 1 14081
refl 16670
law 16918
subst 16916 13351 13377 16917 16919
spec 14091 1 14092
subst 16893 16670 16894 16920 16921
subst 16893 16894 16809 16914 16922
refl 16889
law 16924
subst 16892 16669 16809 16923 16925
+ 1 16886
= 16887 16927
refl 16885
law 16929
subst 16928 59 64 16905 16930
subst 16888 16889 16810 16926 16931
* 16882 1
+ 70 14089
= 16933 16934
* 135 1
+ 324 59
= 16936 16937
all 16938
spec 80 5 3038
spec 16939 14086 16940
spec 16935 1 16941
subst 16884 16885 16810 16932 16942
= 15487 64
= 14399 1
* 15195 5
* 15254 17
= 16947 1
+ 233 14094
+ 15518 14096
= 16950 1
+ 5 14094
+ 17 14096
= 16953 25
refl 16952
law 16955
subst 16954 14094 14086 14099 16956
+ 1 14096
= 16950 16958
spec 56 5 3038
refl 16949
law 16961
subst 16959 233 5 16960 16962
subst 16951 16952 16880 16957 16963
spec 15714 5 15715
subst 16948 16949 16880 16964 16965
= 14399 16902
refl 973
law 16968
subst 16967 844 15195 15288 16969
subst 16945 16946 16880 16966 16970
refl 15480
law 16972
subst 16944 973 16880 16971 16973
subst 16879 16881 16810 16943 16974
subst 16878 15480 16810 16975 16121
subst 16808 16811 16524 16877 16976
refl 16805
law 16978
subst 16807 15481 16524 16977 16979
* 1 15488
= 15489 16981
refl 15482
law 16983
subst 16982 634 9482 15340 16984
subst 16523 16805 16525 16980 16985
subst 16523 16525 16158 16804 16986
refl 16520
law 16988
subst 16522 15482 16158 16987 16989
+ 1 15489
= 15490 16991
= 15486 1
+ 16138 16141
* 15195 16994
+ 13364 16161
* 15254 16996
= 16997 1
+ 16994 16148
+ 16996 1
+ 13364 16294
= 17000 17001
spec 16514 16141 16515
spec 17002 16148 17003
* 51 16994
* 583 16994
+ 17005 17006
* 51 16996
* 590 16996
+ 17008 17009
= 17010 1
+ 16994 17006
+ 16996 17009
= 17013 17000
= 17009 1
+ 16147 16144
spec 16436 16144 16437
* 583 16138
* 583 16141
+ 17018 17019
* 590 13364
* 590 16161
+ 17021 17022
= 17023 1
+ 16147 17019
+ 16168 17022
= 17026 16434
= 17022 1
* 583 16140
* 1 17029
* 590 16160
* 5 17031
= 17032 59
= 17031 1
* 583 16139
* 5 17035
* 590 16131
* 17 17037
= 17038 70
= 17037 1
* 583 435
* 127 17041
* 590 583
* 435 17043
= 17044 16675
spec 14080 435 14081
refl 17042
law 17047
subst 17045 17041 16131 17046 17048
* 16145 435
* 16166 1
* 435 13350
= 17051 17052
all 16687
spec 86 127 3038
spec 17054 583 17055
spec 17053 435 17056
* 16630 435
* 590 435
* 17059 583
= 17060 13377
spec 14080 127 14081
refl 17058
law 17063
subst 17061 16630 16145 17062 17064
= 1 17060
* 17059 1
* 590 16675
= 17067 17068
spec 14111 127 14112
spec 17069 435 17070
subst 17066 17058 17035 17071 17064
subst 17040 17058 17050 17065 17072
subst 17040 17050 17042 17057 17073
subst 17040 17042 16142 17049 17074
refl 17036
law 17076
subst 17039 17035 16142 17075 17077
* 14086 16139
spec 14091 16139 14092
* 14094 16139
* 14096 16131
* 1 16131
= 17082 17083
refl 17081
law 17085
subst 17084 14094 14086 14099 17086
= 1 17082
spec 14106 16139 14113
subst 17088 17081 17029 17089 17086
subst 17034 17081 17079 17087 17090
subst 17034 17079 17036 17080 17091
subst 17034 17036 16143 17078 17092
refl 17030
law 17094
subst 17033 17029 16143 17093 17095
* 13377 16140
* 16895 1
* 5 13350
= 17098 17099
spec 85 583 16672
spec 17100 16140 17101
* 13351 16140
* 13409 16160
* 1 16160
= 17104 17105
refl 17103
law 17107
subst 17106 13351 13377 16917 17108
= 1 17104
spec 14111 1 14112
spec 13412 16140 17111
subst 17110 17103 17019 17112 17108
subst 17028 17103 17097 17109 17113
subst 17028 17097 17030 17102 17114
subst 17028 17030 16144 17096 17115
refl 17025
law 17117
subst 17027 17019 16144 17116 17118
+ 1 17022
= 17023 17120
= 17021 1
* 583 16137
* 1 17123
* 590 13363
* 5 17125
= 17126 59
= 17125 1
* 5 16630
* 17 17059
= 17130 70
refl 17129
law 17132
subst 17131 16630 16145 17062 17133
* 14086 127
spec 14091 127 14092
* 14094 127
* 14096 435
= 17138 16667
refl 17137
law 17140
subst 17139 14094 14086 14099 17141
= 1 17138
spec 14106 127 14113
subst 17143 17137 17123 17144 17141
subst 17128 17137 17135 17142 17145
subst 17128 17135 17129 17136 17146
subst 17128 17129 16146 17134 17147
refl 17124
law 17149
subst 17127 17123 16146 17148 17150
* 13377 16137
spec 17100 16137 17101
* 13351 16137
* 13409 13363
* 1 13363
= 17155 17156
refl 17154
law 17158
subst 17157 13351 13377 16917 17159
= 1 17155
spec 13412 16137 17111
subst 17161 17154 17018 17162 17159
subst 17122 17154 17152 17160 17163
subst 17122 17152 17124 17153 17164
subst 17122 17124 16147 17151 17165
refl 17020
law 17167
subst 17121 17018 16147 17166 17168
subst 17024 17025 17016 17119 17169
* 590 16220
+ 17021 13350
= 17171 17172
* 761 8
* 761 1
+ 14107 17175
= 17174 17176
all 17177
spec 74 583 3038
spec 17178 16138 17179
spec 17173 16141 17180
subst 17015 17020 17016 17170 17181
subst 17015 17016 16148 17017 17182
refl 17012
law 17184
subst 17014 17006 16148 17183 17185
+ 1 17009
= 17010 17187
= 17008 1
* 51 16138
* 51 16141
+ 17190 17191
* 51 13364
* 51 16161
+ 17193 17194
= 17195 1
+ 16138 17191
+ 13364 17194
= 17198 16220
spec 56 16141 3038
refl 17197
law 17201
subst 17199 17191 16141 17200 17202
+ 1 17194
= 17195 17204
spec 56 16138 3038
refl 17192
law 17207
subst 17205 17190 16138 17206 17208
subst 17196 17197 16994 17203 17209
* 51 16220
+ 17193 55
= 17211 17212
spec 16793 16138 16794
spec 17213 16141 17214
subst 17189 17192 16994 17210 17215
refl 17007
law 17217
subst 17188 17005 16994 17216 17218
subst 17011 17012 16999 17186 17219
spec 15714 16994 15715
subst 16998 17007 16999 17220 17221
subst 16998 16999 16150 17004 17222
* 15195 15478
* 15254 15485
= 17225 15712
= 15485 1
* 1 13384
+ 64 17228
* 17229 127
+ 13368 14062
* 17231 435
= 17232 1
* 64 127
* 17228 127
+ 17234 17235
* 14062 435
+ 13430 17237
= 17238 1
+ 16138 17235
+ 13364 17237
= 17241 16220
= 17237 1
* 13384 127
* 1 17244
* 13386 435
* 5 17246
= 17247 59
= 17246 1
* 5 7577
* 17 17041
= 17251 70
spec 13378 127 13379
refl 17250
law 17254
subst 17252 7577 16139 17253 17255
spec 13389 127 13395
subst 17249 17250 16140 17256 17257
refl 17245
law 17259
subst 17248 17244 16140 17258 17260
* 14062 1
* 5 13387
= 17262 17263
spec 85 13384 16672
spec 17264 127 17265
subst 17243 17245 16141 17261 17266
refl 17240
law 17268
subst 17242 17235 16141 17267 17269
+ 1 17237
= 17238 17271
spec 16859 127 16860
refl 17236
law 17274
subst 17272 17234 16138 17273 17275
subst 17239 17240 16994 17270 17276
* 17231 1
+ 16857 17262
= 17278 17279
spec 16873 17228 16874
spec 17280 127 17281
subst 17233 17236 16994 17277 17282
= 15485 16667
= 15484 1
+ 1 16667
* 5 17286
* 17 16880
= 17288 1
* 5 16667
+ 59 17290
* 17 14086
+ 69 17292
= 17293 1
+ 64 17290
+ 13368 17292
= 17296 16891
= 17292 1
* 64 435
spec 16859 435 16860
= 13355 13377
refl 1539
law 17302
subst 17301 59 64 16905 17303
= 1 13355
spec 84 435 16910
subst 17305 1539 17290 17306 17303
subst 17298 1539 17299 17304 17307
subst 17298 17299 17228 17300 17308
refl 17295
law 17310
subst 17297 17290 17228 17309 17311
+ 1 17292
= 17293 17313
refl 17291
law 17315
subst 17314 59 64 16905 17316
subst 17294 17295 17229 17312 17317
* 112 8
+ 148 324
= 17319 17320
all 17321
spec 74 5 3038
spec 17322 1 17323
spec 72 16667 17324
subst 17289 17291 17229 17318 17325
= 15484 70
= 973 1
* 9482 1
= 16946 1
+ 55 16675
= 16949 1
+ 1 16675
= 16952 8
refl 17333
law 17335
subst 17334 16675 16667 16680 17336
+ 1 14094
= 16949 17338
spec 56 1 3038
refl 17331
law 17341
subst 17339 55 1 17340 17342
subst 17332 17333 17286 17337 17343
spec 15680 1 15681
subst 17330 17331 17286 17344 17345
= 973 64
refl 14396
law 17348
subst 17347 634 9482 15340 17349
subst 17328 17329 17286 17346 17350
refl 15477
law 17352
subst 17327 14396 17286 17351 17353
subst 17285 17287 17229 17326 17354
subst 17284 15477 17229 17355 15888
subst 17227 17230 16994 17283 17356
refl 17224
law 17358
subst 17226 15478 16994 17357 17359
* 1 15485
= 15486 17361
refl 15479
law 17363
subst 17362 844 15195 15288 17364
subst 16993 17224 16995 17360 17365
subst 16993 16995 16150 17223 17366
refl 15483
law 17368
subst 16992 15479 16150 17367 17369
subst 15491 16520 16159 16990 17370
subst 15491 16159 16154 16519 17371
subst 16155 15483 16154 17372 17369
* 5 16131
* 1 17374
+ 17375 16809
+ 17228 17376
+ 64 17377
+ 112 127
* 17378 17379
* 17 16162
* 5 17381
+ 17382 16812
+ 14062 17383
+ 13368 17384
* 17385 4033
= 17386 1
+ 16127 16138
+ 17388 16189
+ 16173 13364
+ 17390 16194
= 17391 1
+ 17390 1
= 17393 16254
spec 16578 16138 16579
spec 17394 16189 17395
subst 17392 16199 16154 16252 17396
* 64 17379
* 17377 17379
+ 17398 17399
* 13368 4033
* 17384 4033
+ 17401 17402
= 17403 1
+ 17388 17399
+ 17390 17402
= 17406 17393
= 17402 1
+ 16130 16141
+ 17409 16266
+ 16175 16161
+ 17411 16271
= 17412 1
+ 17411 1
= 17414 16320
* 112 16166
* 17 17416
+ 17417 5
+ 17418 1
+ 17417 8
= 17419 17420
all 17421
spec 23 16130 3038
spec 17422 16141 17423
spec 17415 16266 17424
subst 17413 16283 16189 16318 17425
* 17228 17379
* 17376 17379
+ 17427 17428
* 14062 4033
* 17383 4033
+ 17430 17431
= 17432 1
+ 17409 17428
+ 17411 17431
= 17435 17414
= 17431 1
+ 16134 16144
+ 17438 16340
+ 16178 16165
+ 17440 16345
= 17441 1
+ 17440 1
= 17443 16388
* 435 16372
* 112 17445
* 17 17446
+ 17447 5
+ 17448 1
+ 17447 8
= 17449 17450
all 17451
spec 23 16134 3038
spec 17452 16144 17453
spec 17444 16340 17454
subst 17442 16364 16266 16386 17455
* 17375 17379
* 16809 17379
+ 17457 17458
* 17382 4033
* 16812 4033
+ 17460 17461
= 17462 1
+ 17438 17458
+ 17440 17461
= 17465 17443
= 17461 1
* 16809 127
+ 16817 17468
* 16812 435
+ 16820 17470
= 17471 1
+ 16136 17468
+ 16181 17470
= 17474 16218
= 17470 1
* 1 17135
* 14088 435
* 5 17478
= 17479 59
= 17478 1
subst 17481 17129 16146 17134 17136
refl 17477
law 17483
subst 17480 17135 16146 17482 17484
spec 16848 127 16849
subst 17476 17477 16147 17485 17486
refl 17473
law 17488
subst 17475 17468 16147 17487 17489
+ 1 17470
= 17471 17491
refl 17469
law 17493
subst 17492 16817 16136 16851 17494
subst 17472 17473 16340 17490 17495
* 16812 128
+ 16820 16846
= 17497 17498
* 112 761
* 17 17500
* 17501 8
* 17501 5
* 17501 1
+ 17503 17504
= 17502 17505
all 17506
spec 74 16809 3038
spec 17507 112 17508
spec 17499 127 17509
subst 17467 17469 16340 17496 17510
refl 17464
law 17512
subst 17466 17458 16340 17511 17513
+ 1 17461
= 17462 17515
= 17460 1
* 17375 112
* 17375 127
+ 17518 17519
* 17382 127
* 17382 435
+ 17521 17522
= 17523 1
+ 16134 17519
+ 16178 17522
= 17526 16216
= 17522 1
* 17374 127
* 1 17529
* 17381 435
* 5 17531
= 17532 59
= 17531 1
* 16131 127
* 5 17535
* 16162 435
* 17 17537
= 17538 70
= 17537 1
* 435 16145
* 583 16166
= 17542 1
* 16139 583
* 16131 1
* 435 13351
= 17545 17546
spec 17054 435 17055
spec 17547 583 17548
* 7577 583
* 17041 590
= 17551 14066
refl 17550
law 17553
subst 17552 7577 16139 17253 17554
= 1 17551
* 17041 1
* 583 16675
= 17557 17558
spec 13413 127 13414
spec 17559 583 17560
subst 17556 17550 17541 17561 17554
subst 17543 17550 17544 17555 17562
subst 17543 17544 16142 17549 17563
* 435 16630
* 583 17059
= 17566 13351
refl 17565
law 17568
subst 17567 16630 16145 17062 17569
* 16162 1
* 583 13350
= 17571 17572
spec 13413 583 13414
spec 17573 127 17574
subst 17540 17565 17541 17570 17575
subst 17540 17541 16142 17564 17576
refl 17536
law 17578
subst 17539 17535 16142 17577 17579
* 17381 1
* 17 17571
= 17581 17582
spec 13393 16131 13394
spec 17583 127 17584
subst 17534 17536 16143 17580 17585
refl 17530
law 17587
subst 17533 17529 16143 17586 17588
* 17382 1
* 5 17581
= 17590 17591
spec 85 17374 16672
spec 17592 127 17593
subst 17528 17530 16144 17589 17594
refl 17525
law 17596
subst 17527 17519 16144 17595 17597
+ 1 17522
= 17523 17599
= 17521 1
* 17374 112
* 1 17602
* 17381 127
* 5 17604
= 17605 59
= 17604 1
* 16131 112
* 5 17608
* 16162 127
* 17 17610
= 17611 70
= 17610 1
* 435 13374
* 583 16834
= 17615 13351
refl 17614
law 17617
subst 17616 13374 15542 16837 17618
spec 17573 112 17574
subst 17613 17614 16611 17619 17620
subst 17613 16611 16132 16645 17621
refl 17609
law 17623
subst 17612 17608 16132 17622 17624
spec 17583 112 17584
subst 17607 17609 16133 17625 17626
refl 17603
law 17628
subst 17606 17602 16133 17627 17629
spec 17592 112 17593
subst 17601 17603 16134 17630 17631
refl 17520
law 17633
subst 17600 17518 16134 17632 17634
subst 17524 17525 17438 17598 17635
* 17382 128
+ 17521 17590
= 17637 17638
* 112 16372
* 17 17640
* 17641 8
* 17641 5
* 17641 1
+ 17643 17644
= 17642 17645
all 17646
spec 74 17375 3038
spec 17647 112 17648
spec 17639 127 17649
subst 17517 17520 17438 17636 17650
refl 17459
law 17652
subst 17516 17457 17438 17651 17653
subst 17463 17464 17439 17514 17654
* 17383 1
+ 17590 16846
= 17656 17657
+ 17641 5
* 17659 1
+ 17644 59
= 17660 17661
all 17662
spec 80 17375 3038
spec 17663 16809 17664
spec 17658 17379 17665
subst 17437 17459 17439 17655 17666
subst 17437 17439 16266 17456 17667
refl 17434
law 17669
subst 17436 17428 16266 17668 17670
+ 1 17431
= 17432 17672
= 17430 1
* 17228 112
+ 17675 17235
* 14062 127
+ 17677 17237
= 17678 1
+ 16130 17235
+ 16175 17237
= 17681 16209
refl 17680
law 17683
subst 17682 17235 16141 17267 17684
= 17678 17271
= 17677 1
* 1 16712
* 13386 127
* 5 17689
= 17690 59
= 17689 1
subst 17692 16706 16129 16711 16713
refl 17688
law 17694
subst 17691 16712 16129 17693 17695
spec 17264 112 17265
subst 17687 17688 16130 17696 17697
refl 17676
law 17699
subst 17686 17675 16130 17698 17700
subst 17679 17680 17409 17685 17701
* 14062 128
+ 17677 17262
= 17703 17704
* 17 15611
* 17706 8
* 17706 5
* 17706 1
+ 17708 17709
= 17707 17710
all 17711
spec 74 17228 3038
spec 17712 112 17713
spec 17705 127 17714
subst 17674 17676 17409 17702 17715
refl 17429
law 17717
subst 17673 17427 17409 17716 17718
subst 17433 17434 17410 17671 17719
* 17384 1
+ 17262 17656
= 17721 17722
+ 17706 5
* 17724 1
+ 17709 59
= 17725 17726
all 17727
spec 80 17228 3038
spec 17728 17376 17729
spec 17723 17379 17730
subst 17408 17429 17410 17720 17731
subst 17408 17410 16189 17426 17732
refl 17405
law 17734
subst 17407 17399 16189 17733 17735
+ 1 17402
= 17403 17737
= 17401 1
+ 16816 17234
+ 16819 13430
= 17741 1
+ 16127 17234
+ 16173 13430
= 17744 16202
refl 17743
law 17746
subst 17745 17234 16138 17273 17747
+ 1 13430
= 17741 17749
refl 17740
law 17751
subst 17750 16816 16127 16861 17752
subst 17742 17743 17388 17748 17753
* 13368 128
+ 16819 16857
= 17755 17756
* 13370 8
* 13370 5
+ 17759 13431
= 17758 17760
all 17761
spec 74 64 3038
spec 17762 112 17763
spec 17757 127 17764
subst 17739 17740 17388 17754 17765
refl 17400
law 17767
subst 17738 17398 17388 17766 17768
subst 17404 17405 17389 17736 17769
* 17385 1
+ 16857 17721
= 17771 17772
spec 16873 17377 16874
spec 17773 17379 17774
subst 17387 17400 17389 17770 17775
subst 17387 17389 16154 17397 17776
* 17378 892
* 17385 1686
= 17779 17771
spec 4454 112 4455
refl 17778
law 17782
subst 17780 892 17379 17781 17783
* 1 1686
= 15475 17785
= 15474 1
* 16880 17286
* 16882 16880
= 17789 1
+ 17229 17376
+ 17231 1
+ 14062 1
+ 13368 17793
= 17792 17794
+ 16869 1
+ 13370 8
= 17796 17797
all 17798
spec 23 64 3038
spec 17799 17228 17800
spec 17795 17376 17801
* 14086 17286
+ 17287 17803
* 14088 16880
+ 17288 17805
= 17806 1
+ 17229 17803
+ 17231 17805
= 17809 17792
= 17805 1
+ 16809 17375
+ 16812 1
+ 1 16812
= 17813 17814
spec 15 16809 3038
spec 17815 17375 17816
* 14086 16667
+ 16669 17818
* 14088 14086
+ 16886 17820
= 17821 1
+ 16809 17818
+ 16812 17820
= 17824 17813
= 17820 1
* 5 17083
* 5 16162
* 17 17828
= 17829 1
* 64 16131
spec 16859 16131 16860
* 59 16131
* 69 16162
* 1 16162
= 17834 17835
refl 17833
law 17837
subst 17836 59 64 16905 17838
= 1 17834
spec 84 16131 16910
subst 17840 17833 17827 17841 17838
subst 17830 17833 17831 17839 17842
subst 17830 17831 17375 17832 17843
* 583 16667
* 5 17845
* 590 14086
* 17 17847
= 17848 70
= 17847 1
* 1 17041
* 5 17043
= 17852 59
refl 17851
law 17854
subst 17853 17041 16131 17046 17855
* 13377 435
spec 17100 435 17101
* 13351 435
* 13409 583
= 17860 13377
refl 17859
law 17862
subst 17861 13351 13377 16917 17863
= 1 17860
spec 13412 435 17111
subst 17865 17859 17845 17866 17863
subst 17850 17859 17857 17864 17867
subst 17850 17857 17851 17858 17868
subst 17850 17851 17083 17856 17869
refl 17846
law 17871
subst 17849 17845 17083 17870 17872
spec 14091 16667 14092
subst 17826 17846 17827 17873 17874
subst 17826 17827 17375 17844 17875
refl 17823
law 17877
subst 17825 17818 17375 17876 17878
+ 1 17820
= 17821 17880
refl 17819
law 17882
subst 17881 16669 16809 16923 17883
subst 17822 17823 17812 17879 17884
* 14088 8
+ 16886 14089
= 17886 17887
* 17500 8
* 17500 5
* 17500 1
+ 17890 17891
= 17889 17892
all 17893
spec 74 14086 3038
spec 17894 1 17895
spec 17888 16667 17896
subst 17811 17819 17812 17885 17897
subst 17811 17812 17376 17817 17898
refl 17808
law 17900
subst 17810 17803 17376 17899 17901
+ 1 17805
= 17806 17903
refl 17804
law 17905
subst 17904 17287 17229 17326 17906
subst 17807 17808 17791 17902 17907
spec 16935 17286 16941
subst 17790 17804 17791 17908 17909
subst 17790 17791 17378 17802 17910
* 16880 14396
* 16882 973
= 17913 16933
refl 17912
law 17915
subst 17914 14396 17286 17351 17916
* 1 973
= 15474 17918
refl 14397
law 17920
subst 17919 973 16880 16971 17921
subst 17787 17912 17788 17917 17922
subst 17787 17788 17378 17911 17923
refl 14398
law 17925
subst 17786 14397 17378 17924 17926
subst 15476 17778 17380 17784 17927
subst 15476 17380 16154 17777 17928
subst 15476 16154 15483 17373 17929
subst 15476 15483 14399 16125 17930
mp 14400 15473 17931
mp 14395 3038 17932
intro 17933
gen 17934
mp 6926 6927 17935
intro 17936
dne 17937
mp 14364 3038 17938
intro 17939
gen 17940
mp 6926 6927 17941
intro 17942
dne 17943
mp 14332 3038 17944
intro 17945
gen 17946
mp 6926 6927 17947
intro 17948
dne 17949
intro 17950
intro 17951
intro 17952
gen 17953
gen 17954
gen 17955
gen 17956
gen 17957
mp 1724 14307 17958
intro 17959
mp 1211 3038 3038
intro 17961
intro 17962
mp 1213 3038 17963
intro 17964
dne 17965
spec 1106 112 3038
mp 1034 17967 3038
intro 17968
mp 1108 17966 17969
= 13360 112
= 13361 127
* 6056 590
= 17973 435
* 7577 761
= 17975 583
* 17041 794
= 17977 1
= 1 590
= 7065 1122
imp 17980 89
all 17981
imp 17982 89
+ 1127 794
= 17 17984
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 17983 17989
imp 17990 89
imp 17991 89
imp 1118 17992
imp 17993 89
imp 17994 89
imp 247 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
= 7132 3106
imp 18004 89
all 18005
imp 18006 89
+ 3111 894
= 17 18008
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 18007 18013
imp 18014 89
imp 18015 89
imp 3103 18016
imp 18017 89
imp 18018 89
imp 247 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
= 736 3106
imp 18028 89
all 18029
imp 18030 89
+ 3111 112
= 17 18032
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
imp 18031 18037
imp 18038 89
imp 18039 89
imp 3103 18040
imp 18041 89
imp 18042 89
imp 247 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
= 590 1
imp 18051 18052
imp 18027 18053
= 736 3312
imp 18055 89
all 18056
imp 18057 89
+ 3317 112
= 17 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 18058 18064
imp 18065 89
imp 18066 89
imp 3309 18067
imp 18068 89
imp 18069 89
imp 247 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 104
imp 3337 18079
all 18080
spec 1441 894 3038
spec 18081 583 18082
spec 18054 17 18083
mp 18003 18084 3038
mp 1147 18085 3038
refl 583
law 18087
subst 17979 583 17 18086 18088
* 16667 794
= 18090 112
= 5401 1159
imp 18092 89
all 18093
imp 18094 89
+ 1164 761
= 17 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18095 18101
imp 18102 89
imp 18103 89
imp 1155 18104
imp 18105 89
imp 18106 89
imp 247 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
= 736 1122
imp 18116 89
all 18117
imp 18118 89
+ 1127 112
= 17 18120
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
imp 18119 18125
imp 18126 89
imp 18127 89
imp 1118 18128
imp 18129 89
imp 18130 89
imp 247 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
= 583 1
imp 18139 18140
imp 18003 18141
imp 18051 104
imp 3131 18143
all 18144
spec 1441 794 3038
spec 18145 435 18146
spec 18142 5 18147
mp 18115 18148 3038
mp 1184 18149 3038
subst 4443 435 5 18150 4445
* 70 794
= 18152 112
= 1 435
= 1097 1513
imp 18155 89
all 18156
imp 18157 89
+ 1518 590
= 17 18159
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
imp 18158 18164
imp 18165 89
imp 18166 89
imp 1510 18167
imp 18168 89
imp 18169 89
imp 247 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
= 5401 1478
imp 18179 89
all 18180
imp 18181 89
+ 1483 761
= 17 18183
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 18182 18188
imp 18189 89
imp 18190 89
imp 1475 18191
imp 18192 89
imp 18193 89
imp 247 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
imp 15377 6055
imp 18202 18203
= 736 1159
imp 18205 89
all 18206
imp 18207 89
+ 1164 112
= 17 18209
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
imp 18208 18214
imp 18215 89
imp 18216 89
imp 1155 18217
imp 18218 89
imp 18219 89
imp 247 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 104
imp 1184 18229
all 18230
spec 1441 590 3038
spec 18231 127 18232
spec 18204 1 18233
mp 18178 18234 3038
imp 582 286
all 18236
all 18237
* 369 5
s 18239
= 633 18240
imp 18241 89
all 18242
imp 18243 89
* 1 18240
+ 18245 127
= 17 18246
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 18244 18251
imp 18252 89
imp 18253 89
imp 18238 18254
imp 18255 89
imp 18256 89
imp 247 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
+ 794 590
= 1109 18266
+ 1 761
= 4449 18268
= 127 761
imp 18269 18270
= 4453 13
= 435 5
imp 18272 18273
all 18274
spec 46 112 3038
spec 18275 590 18276
spec 18271 794 18277
= 5761 1
+ 894 761
= 1 18280
refl 18266
law 18282
subst 18281 18266 894 3038 18283
subst 18279 894 18266 18284 3038
mp 18267 18278 18285
subst 18265 112 590 18286 3038
mp 6132 18235 18287
refl 127
law 18289
subst 18154 127 1 18288 18290
subst 18153 1 127 18291 3038
subst 18091 5 435 18151 18292
subst 17978 17 583 18089 18293
intro 18294
mp 1186 3038 3038
intro 18296
intro 18297
mp 1188 3038 18298
intro 18299
dne 18300
mp 1186 18295 18301
intro 18302
mp 999 3038 3038
intro 18304
intro 18305
mp 1188 3038 18306
intro 18307
dne 18308
mp 999 18303 18309
intro 18310
mp 1189 3038 3038
intro 18312
intro 18313
mp 1191 3038 18314
intro 18315
dne 18316
mp 1189 18311 18317
intro 18318
mp 1184 3038 3038
intro 18320
intro 18321
mp 1191 3038 18322
intro 18323
dne 18324
mp 1184 18319 18325
intro 18326
mp 1192 3038 3038
intro 18328
intro 18329
mp 1194 3038 18330
intro 18331
dne 18332
mp 1192 18327 18333
intro 18334
mp 1147 3038 3038
intro 18336
intro 18337
mp 1194 3038 18338
intro 18339
dne 18340
mp 1147 18335 18341
intro 18342
mp 1195 3038 3038
intro 18344
intro 18345
mp 1197 3038 18346
intro 18347
dne 18348
mp 1195 18343 18349
intro 18350
mp 1110 3038 3038
intro 18352
intro 18353
mp 1197 3038 18354
intro 18355
dne 18356
mp 1110 18351 18357
intro 18358
mp 1198 18359 3038
mp 17976 3038 18360
intro 18361
gen 18362
mp 1200 3038 18363
intro 18364
dne 18365
mp 17974 3038 18366
intro 18367
gen 18368
mp 1203 3038 18369
intro 18370
dne 18371
mp 17972 3038 18372
intro 18373
gen 18374
mp 1206 3038 18375
intro 18376
dne 18377
mp 17971 3038 18378
intro 18379
gen 18380
mp 1209 17970 18381
intro 18382
dne 18383
intro 18384
intro 18385
intro 18386
intro 18387
intro 18388
gen 18389
gen 18390
gen 18391
gen 18392
gen 18393
gen 18394
gen 18395
mp 1454 17960 18396
intro 18397
= 633 14216
imp 18399 89
all 18400
imp 18401 89
+ 14221 127
= 17 18403
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
imp 18402 18408
imp 18409 89
imp 18410 89
imp 14214 18411
imp 18412 89
imp 18413 89
imp 247 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 14241 104
imp 18422 18423
all 18424
all 18425
imp 1441 18426
all 18427
imp 1341 104
imp 1282 18429
all 18430
all 18431
ind 1441
spec 1343 5 3038
mp 1282 18434 3038
subst 4797 51 1 14202 18435
intro 18436
intro 18437
gen 18438
gen 18439
mp 18432 18433 18440
= 17 374
imp 18442 89
imp 999 18443
imp 18444 89
imp 18445 89
all 18446
= 169 903
imp 18448 89
all 18449
imp 18450 89
imp 18451 286
all 18452
all 18453
* 9718 5
s 18455
= 736 18456
imp 18457 89
all 18458
imp 18459 89
* 1 18456
+ 18461 112
= 17 18462
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
imp 18460 18467
imp 18468 89
imp 18469 89
imp 18454 18470
imp 18471 89
imp 18472 89
imp 247 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
= 5 642
imp 18482 89
imp 13320 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18481 18488
spec 1412 17 3038
spec 18489 5 18490
mp 18422 18491 3038
= 17 642
imp 18493 89
imp 13320 18494
imp 18495 89
imp 18496 89
all 18497
= 633 18456
imp 18499 89
all 18500
imp 18501 89
+ 18461 127
= 17 18503
imp 18504 89
all 18505
imp 18506 89
imp 18507 89
imp 18502 18508
imp 18509 89
imp 18510 89
imp 18454 18511
imp 18512 89
imp 18513 89
imp 247 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
= 169 1043
imp 18523 89
all 18524
imp 18525 89
imp 18526 286
all 18527
all 18528
* 9785 5
s 18530
= 736 18531
imp 18532 89
all 18533
imp 18534 89
* 1 18531
+ 18536 112
= 17 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18535 18542
imp 18543 89
imp 18544 89
imp 18529 18545
imp 18546 89
imp 18547 89
imp 247 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
= 5 14396
imp 18557 89
imp 6924 18558
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18556 18563
spec 1412 112 3038
spec 18564 5 18565
mp 18522 18566 3038
= 15493 1
mp 18493 3038 3038
intro 18569
intro 18570
mp 18495 3038 18571
intro 18572
dne 18573
subst 9651 17 642 18574 10398
= 15493 14396
imp 6924 4797
imp 930 18577
imp 6106 104
imp 1820 18579
all 18580
spec 18581 5 3038
spec 18578 1 18582
= 112 639
imp 18584 89
imp 965 18585
intro 5662
intro 18587
mp 18586 3038 18588
intro 18589
dne 18590
mp 965 18583 18591
mp 13320 3038 3038
intro 18593
intro 18594
mp 18495 3038 18595
intro 18596
dne 18597
mp 13320 18592 18598
refl 639
law 18600
subst 18576 5 1 18599 18601
subst 18568 642 17 18575 18602
mp 18584 3038 3038
intro 18604
intro 18605
mp 18586 3038 18606
intro 18607
dne 18608
subst 13359 639 17 18603 18609
mp 12247 3038 18610
intro 18611
gen 18612
mp 18498 18567 18613
intro 18614
dne 18615
mp 37 3038 18616
intro 18617
gen 18618
mp 18447 18492 18619
intro 18620
dne 18621
intro 18622
intro 18623
gen 18624
gen 18625
intro 18626
gen 18627
mp 18428 18441 18628
mp 1442 18398 18629
intro 18630
imp 18447 89
= 112 642
imp 18633 89
imp 13320 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
s 15493
= 7 18640
imp 18641 89
all 18642
imp 18643 89
* 1 18640
+ 18645 5
= 112 18646
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 18644 18651
imp 18652 89
imp 18653 89
all 18654
= 435 259
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 257 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
all 18665
spec 406 5 3038
spec 18666 1 18667
spec 404 112 18668
= 127 14396
imp 18670 89
imp 6924 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
spec 18674 1 3038
= 127 240
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
imp 238 18682
imp 18683 89
= 583 259
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
imp 257 18689
imp 18690 89
= 583 278
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 276 18696
imp 18697 89
imp 18691 18698
imp 969 18699
all 18700
all 18701
= 169 974
imp 18703 89
all 18704
imp 18705 89
+ 979 17
= 127 18707
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 18706 18712
imp 18713 89
imp 18714 89
imp 18702 18715
imp 18716 89
imp 18717 89
imp 18684 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
spec 13318 17 3038
s 15518
= 232 18725
imp 18726 89
all 18727
imp 18728 89
* 1 18725
+ 18730 51
= 112 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 18729 18736
imp 18737 89
* 270 127
s 18739
= 269 18740
imp 18741 89
all 18742
imp 18743 89
* 1 18740
+ 18745 267
= 435 18746
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 18744 18751
imp 18752 89
imp 818 18753
imp 1372 18754
all 18755
all 18756
imp 18757 18654
imp 18758 89
imp 18759 89
imp 18738 18760
imp 18761 89
spec 18721 5 3038
mp 18738 3038 3038
= 7 455
imp 18765 89
all 18766
imp 18767 89
* 1 455
+ 18769 5
= 583 18770
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 18768 18775
imp 18776 89
+ 18240 1
* 11534 435
s 18779
= 18778 18780
imp 18781 89
all 18782
imp 18783 89
* 1 18780
+ 18785 18239
= 583 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18784 18791
imp 18792 89
imp 18777 18793
imp 11271 18794
* 270 583
s 18796
= 269 18797
imp 18798 89
all 18799
imp 18800 89
* 1 18797
+ 18802 267
= 590 18803
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
imp 18801 18808
imp 18809 89
imp 599 18810
imp 18526 18811
all 18812
spec 18813 5 3038
spec 18795 1 18814
= 2341 938
imp 18816 89
all 18817
imp 18818 89
= 736 5
imp 18820 89
all 18821
imp 18822 89
imp 5726 18823
imp 11240 18824
imp 108 12255
imp 11742 18826
all 18827
spec 125 6 3038
spec 18828 583 18829
spec 18825 844 18830
mp 1372 18831 3038
spec 102 583 3038
mp 18819 18832 18833
mp 14211 18815 18834
mp 818 18835 3038
intro 18836
intro 18837
gen 18838
gen 18839
mp 18757 3038 18840
mp 18653 18841 3038
intro 18842
mp 18759 18764 18843
intro 18844
mp 18762 18763 18845
intro 18846
mp 18723 18724 18847
intro 18848
mp 13320 3038 18849
+ 1377 1
* 1643 17
s 18852
= 18851 18853
imp 18854 89
all 18855
imp 18856 89
* 1 18853
+ 18858 1376
= 112 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
imp 18857 18864
imp 18865 89
= 633 18853
imp 18867 89
all 18868
imp 18869 89
+ 18858 127
= 112 18871
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18870 18876
imp 18877 89
* 9718 112
s 18879
= 902 18880
imp 18881 89
all 18882
imp 18883 89
* 1 18880
+ 18885 435
= 127 18886
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
imp 18884 18891
imp 18892 89
= 7 18880
imp 18894 89
all 18895
imp 18896 89
+ 18885 5
= 127 18898
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18897 18903
imp 18904 89
imp 18905 13359
imp 18893 18906
* 9785 127
s 18908
= 169 18909
imp 18910 89
all 18911
imp 18912 89
* 1 18909
+ 18914 17
= 435 18915
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 18913 18920
imp 18921 89
= 7 18909
imp 18923 89
all 18924
imp 18925 89
+ 18914 5
= 435 18927
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
imp 18926 18932
imp 18933 89
imp 18934 104
imp 18922 18935
all 18936
= 169 455
imp 18938 89
all 18939
imp 18940 89
+ 18769 17
= 583 18942
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
imp 18941 18947
imp 18948 89
imp 18777 104
imp 18949 18950
all 18951
all 18952
= 590 533
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 531 18958
imp 18959 89
= 590 688
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 687 18965
imp 18966 89
imp 18967 104
imp 18960 18968
all 18969
all 18970
all 18971
spec 701 17 3038
spec 18972 5 18973
spec 18953 632 18974
spec 18937 112 18975
spec 18907 642 18976
mp 18878 18977 3038
= 902 634
imp 18979 89
all 18980
imp 18981 89
= 2335 844
imp 18983 89
all 18984
imp 18985 89
s 15496
= 7 18987
imp 18988 89
all 18989
imp 18990 89
* 1 18987
+ 18992 5
= 127 18993
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
imp 18991 18998
imp 18999 89
+ 974 1
= 19001 18880
imp 19002 89
all 19003
imp 19004 89
+ 18885 973
= 127 19006
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 19005 19011
imp 19012 89
imp 19000 19013
imp 18986 19014
imp 14211 18754
all 19016
spec 19017 127 3038
spec 19015 1 19018
spec 92 632 3038
mp 18982 19019 19020
mp 18653 19021 3038
mp 18866 18978 19022
mp 18633 18850 19023
intro 19024
mp 18636 18677 19025
intro 19026
mp 18676 3038 19027
intro 19028
gen 19029
mp 18655 18669 19030
intro 19031
dne 19032
intro 19033
mp 1356 3038 3038
intro 19035
intro 19036
mp 1358 3038 19037
intro 19038
dne 19039
mp 1356 19034 19040
intro 19041
mp 851 3038 3038
intro 19043
intro 19044
mp 1358 3038 19045
intro 19046
dne 19047
mp 851 19042 19048
intro 19049
mp 1359 3038 3038
intro 19051
intro 19052
mp 1361 3038 19053
intro 19054
dne 19055
mp 1359 19050 19056
intro 19057
mp 247 3038 3038
intro 19059
intro 19060
mp 1361 3038 19061
intro 19062
dne 19063
mp 247 19058 19064
intro 19065
mp 1362 19066 3038
mp 18639 3038 19067
intro 19068
gen 19069
mp 1364 3038 19070
intro 19071
dne 19072
mp 18632 3038 19073
intro 19074
gen 19075
mp 1367 3038 19076
intro 19077
dne 19078
intro 19079
gen 19080
gen 19081
mp 1413 18631 19082
intro 19083
= 17 51
= 633 18725
imp 19086 89
all 19087
imp 19088 89
+ 18730 127
= 112 19090
imp 19091 89
all 19092
imp 19093 89
imp 19094 89
imp 19089 19095
imp 19096 89
= 7 18725
imp 19098 89
all 19099
imp 19100 89
+ 18730 5
= 112 19102
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
imp 19101 19107
imp 19108 89
imp 19109 6366
imp 19097 19110
s 15521
= 169 19112
imp 19113 89
all 19114
imp 19115 89
* 1 19112
+ 19117 17
= 127 19118
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
imp 19116 19123
imp 19124 89
= 7 19112
imp 19126 89
all 19127
imp 19128 89
+ 19117 5
= 127 19130
imp 19131 89
all 19132
imp 19133 89
imp 19134 89
imp 19129 19135
imp 19136 89
imp 19137 104
imp 19125 19138
all 19139
= 583 533
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
imp 531 19145
imp 19146 89
= 583 688
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 687 19152
imp 19153 89
imp 19154 104
imp 19147 19155
all 19156
all 19157
all 19158
spec 701 5 3038
spec 19159 1 19160
spec 699 0 19161
spec 19140 17 19162
spec 19111 51 19163
mp 1329 19164 3038
mp 247 19165 3038
intro 19166
mp 1329 3038 3038
intro 19168
intro 19169
mp 1331 3038 19170
intro 19171
dne 19172
mp 1329 19167 19173
intro 19174
mp 289 3038 3038
intro 19176
intro 19177
mp 1331 3038 19178
intro 19179
dne 19180
mp 289 19175 19181
intro 19182
mp 1332 3038 3038
intro 19184
intro 19185
mp 1334 3038 19186
intro 19187
dne 19188
mp 1332 19183 19189
intro 19190
mp 1334 3038 19061
intro 19192
dne 19193
mp 247 19191 19194
intro 19195
mp 1335 19196 3038
mp 19085 3038 19197
intro 19198
gen 19199
mp 1337 3038 19200
intro 19201
dne 19202
mp 5025 3038 19203
intro 19204
gen 19205
mp 1340 3038 19206
intro 19207
dne 19208
intro 19209
gen 19210
mp 1344 19084 19211
intro 19212
imp 204 89
spec 630 1 3038
spec 629 5 19215
mp 19214 19216 3038
mp 186 3038 19217
intro 19218
dne 19219
intro 19220
gen 19221
gen 19222
mp 1317 19213 19223
intro 19224
* 55 51
= 19226 1
+ 0 5
= 19228 5
+ 0 17
= 19230 17
= 19226 5
imp 5029 1231
imp 1070 1291
imp 19234 89
imp 19235 89
imp 5035 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 5034 19250
imp 19251 89
imp 19233 19252
imp 19253 89
imp 19232 19254
imp 1402 19255
imp 301 19256
imp 1437 19257
imp 19231 19258
= 1233 112
imp 1284 10702
imp 999 19261
imp 1282 19262
imp 13058 19263
imp 19260 19264
all 19265
+ 0 127
= 19267 127
imp 5265 1231
imp 1503 1291
imp 19270 89
imp 19271 89
imp 5271 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 5270 19286
imp 19287 89
imp 19269 19288
imp 19289 89
imp 1284 19290
imp 13320 19291
imp 1282 19292
imp 1258 19293
imp 19268 19294
all 19295
all 19296
imp 5311 1231
imp 2371 1291
imp 19299 89
imp 19300 89
imp 5317 19301
imp 19302 89
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
imp 5316 19315
imp 19316 89
imp 19298 19317
imp 19318 89
imp 1284 19319
imp 999 19320
imp 1282 19321
imp 930 19322
imp 5240 19323
all 19324
all 19325
all 19326
imp 5357 1102
imp 1282 1190
imp 19329 89
imp 19330 89
imp 1147 19331
imp 19332 89
imp 19333 89
imp 5363 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
imp 5362 19348
imp 19349 89
imp 19328 19350
imp 19351 89
imp 1096 19352
imp 999 19353
imp 1282 19354
imp 1070 19355
imp 5035 19356
all 19357
all 19358
all 19359
all 19360
spec 13239 0 13240
spec 19361 51 19362
spec 19327 5 19363
spec 19297 1 19364
spec 19266 51 19365
spec 19259 1 19366
spec 3 5 3038
mp 19229 19367 19368
mp 843 19369 3038
mp 301 19370 3038
mp 843 19371 3038
* 233 51
= 19373 1
= 19373 52
refl 19226
law 19376
subst 19375 55 1 17340 19377
subst 19374 52 1 13256 19378
mp 19227 19372 19379
mp 5261 3038 19380
intro 19381
gen 19382
mp 887 12989 19383
intro 19384
dne 19385
gen 19386
mp 1313 19225 19387
intro 19388
spec 181 583 3038
= 5401 5
imp 19391 89
all 19392
imp 19393 89
imp 2676 19394
imp 11340 19395
= 7065 17
imp 19397 89
all 19398
imp 19399 89
= 7065 5
imp 19401 89
all 19402
imp 19403 89
imp 108 19404
imp 19400 19405
all 19406
spec 125 844 3038
spec 19407 435 19408
spec 19396 583 19409
mp 1101 19410 3038
mp 1108 19411 17969
mp 13168 19390 19412
intro 19413
dne 19414
intro 19415
mp 1103 3038 19416
+ 761 583
= 19418 794
imp 6106 6150
imp 19420 89
imp 19421 89
imp 2769 19422
imp 19423 89
imp 19424 89
imp 2371 19425
imp 19426 89
imp 19427 89
imp 19419 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
spec 1208 112 3038
+ 590 435
= 19441 761
= 1097 1478
imp 19443 89
all 19444
imp 19445 89
+ 1483 590
= 17 19447
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 19446 19452
imp 19453 89
imp 19454 89
imp 1475 19455
imp 19456 89
imp 19457 89
imp 247 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
all 19464
imp 19465 89
imp 15769 89
imp 6924 19467
imp 19468 89
imp 19469 89
imp 1538 19470
imp 19471 89
imp 19472 89
imp 19466 19473
imp 19474 89
imp 19475 89
imp 19442 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
spec 19437 17 3038
= 11091 590
= 2335 1513
imp 19487 89
all 19488
imp 19489 89
+ 1518 583
= 17 19491
imp 19492 89
all 19493
imp 19494 89
imp 19495 89
imp 19490 19496
imp 19497 89
imp 19498 89
imp 1510 19499
imp 19500 89
imp 19501 89
imp 247 19502
imp 19503 89
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 15761 89
imp 13320 19511
imp 19512 89
imp 19513 89
imp 1070 19514
imp 19515 89
imp 19516 89
imp 19510 19517
imp 19518 89
imp 19519 89
imp 19486 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
spec 19482 5 3038
spec 19523 1 3038
mp 1034 3038 3038
mp 1070 3038 3038
mp 1096 18304 3038
intro 19530
mp 1617 6287 19531
intro 19532
mp 1734 19529 19533
intro 19534
mp 1737 19528 19535
intro 19536
mp 1740 19527 19537
intro 19538
mp 19525 19526 19539
intro 19540
mp 19484 19485 19541
intro 19542
mp 19439 19440 19543
intro 19544
intro 19545
mp 1211 19417 19546
intro 19547
intro 19548
intro 19549
intro 19550
intro 19551
intro 19552
gen 19553
gen 19554
gen 19555
gen 19556
gen 19557
gen 19558
gen 19559
mp 1226 19389 19560
intro 19561
mp 891 3038 6887
spec 181 5 3038
imp 108 18823
imp 1731 19565
spec 18828 1 18829
spec 19566 5 19567
mp 186 19568 3038
mp 204 19569 3038
mp 12993 19564 19570
intro 19571
dne 19572
intro 19573
mp 1026 19563 19574
intro 19575
intro 19576
gen 19577
gen 19578
mp 1032 19562 19579
intro 19580
imp 1368 89
all 19582
imp 19583 89
imp 888 19584
all 19585
imp 1341 89
all 19587
imp 19588 89
ind 888
spec 19587 51 3038
mp 301 19591 3038
intro 19592
mp 19589 19590 19593
imp 14241 89
all 19595
imp 19596 89
spec 19595 58 3038
* 634 112
s 19599
+ 19600 1
= 19601 14216
imp 19602 89
all 19603
imp 19604 89
+ 14221 19599
= 17 19606
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
imp 19605 19611
imp 19612 89
imp 19613 89
imp 14214 19614
imp 19615 89
imp 19616 89
imp 247 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 1402 19625
spec 884 5 3038
spec 19626 1 19627
mp 843 19628 3038
mp 882 19598 19629
intro 19630
mp 19597 3038 19631
intro 19632
gen 19633
mp 887 3038 19634
intro 19635
dne 19636
intro 19637
gen 19638
mp 19586 19594 19639
mp 889 19581 19640
intro 19641
* 634 127
s 19643
+ 19644 1
= 19645 14216
imp 19646 89
all 19647
imp 19648 89
+ 14221 19643
= 17 19650
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
imp 19649 19655
imp 19656 89
imp 19657 89
imp 14214 19658
imp 19659 89
imp 19660 89
imp 247 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
* 844 435
s 19670
+ 19671 1
= 19672 18456
imp 19673 89
all 19674
imp 19675 89
+ 18461 19670
= 17 19677
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
imp 19676 19682
imp 19683 89
imp 19684 89
imp 18454 19685
imp 19686 89
imp 19687 89
imp 247 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
= 7 452
imp 19697 89
all 19698
imp 19699 89
* 1 452
+ 19701 5
= 583 19702
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19700 19707
imp 19708 89
imp 19709 266
imp 18451 19710
all 19711
all 19712
imp 19713 89
imp 19684 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 599 266
imp 18526 19722
all 19723
all 19724
imp 19725 89
imp 18544 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
* 369 17
= 794 763
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 760 19740
imp 19741 89
imp 19742 266
imp 754 19743
all 19744
all 19745
imp 19746 89
imp 750 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
all 19755
all 19756
spec 786 5 3038
spec 19757 1 19758
spec 784 369 19759
spec 19734 19735 19760
* 938 583
s 19762
+ 19763 1
= 19764 18531
imp 19765 89
all 19766
imp 19767 89
+ 18536 19762
= 17 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 19768 19774
imp 19775 89
imp 19776 89
imp 18529 19777
imp 19778 89
imp 19779 89
imp 247 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
* 903 590
s 19789
+ 19790 1
= 19791 9668
imp 19792 89
all 19793
imp 19794 89
+ 9673 19789
= 17 19796
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
imp 19795 19801
imp 19802 89
imp 19803 89
imp 9665 19804
imp 19805 89
imp 19806 89
imp 247 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
= 112 240
imp 19816 89
all 19817
imp 19818 89
imp 19819 89
imp 238 19820
imp 19821 89
= 435 278
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 276 19827
imp 19828 89
imp 18662 19829
imp 18526 19830
all 19831
all 19832
= 112 19769
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
imp 19768 19838
imp 19839 89
imp 19840 89
imp 19833 19841
imp 19842 89
imp 19843 89
imp 19822 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
spec 19813 5 3038
spec 19847 1 3038
= 232 19112
imp 19852 89
all 19853
imp 19854 89
+ 19117 51
= 127 19856
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
imp 19855 19861
imp 19862 89
= 302 844
imp 19864 89
all 19865
imp 19866 89
= 302 938
imp 19868 89
all 19869
imp 19870 89
* 51 127
s 19872
= 7 19873
imp 19874 89
all 19875
imp 19876 89
* 1 19873
+ 19878 5
= 435 19879
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
imp 19877 19884
imp 19885 89
imp 19886 19109
imp 19871 19887
spec 19712 0 3038
spec 19888 51 19889
spec 306 435 3038
mp 19867 19890 19891
mp 19863 19892 3038
mp 247 3038 19893
= 5 590
imp 19895 89
* 270 435
s 19897
= 269 19898
imp 19899 89
all 19900
imp 19901 89
* 1 19898
+ 19903 267
= 583 19904
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
imp 19902 19909
imp 19910 89
= 12143 903
imp 19912 89
all 19913
imp 19914 89
= 11535 1043
imp 19916 89
all 19917
imp 19918 89
* 11534 583
s 19920
= 7 19921
imp 19922 89
all 19923
imp 19924 89
* 1 19921
+ 19926 5
= 590 19927
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 19925 19932
imp 19933 89
* 11534 127
s 19935
= 7 19936
imp 19937 89
all 19938
imp 19939 89
* 1 19936
+ 19941 5
= 435 19942
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 19940 19947
imp 19948 89
imp 19934 19949
imp 19919 19950
imp 770 19709
imp 9662 19952
all 19953
spec 19954 6 3038
spec 19951 58 19955
= 11535 6
imp 19957 89
all 19958
imp 19959 89
imp 18823 19960
spec 175 6 3038
spec 19961 590 19962
mp 969 19963 3038
mp 19915 19956 19964
* 369 583
s 19966
= 7 19967
imp 19968 89
all 19969
imp 19970 89
* 1 19967
+ 19972 5
= 590 19973
imp 19974 89
all 19975
imp 19976 89
imp 19977 89
imp 19971 19978
imp 19979 89
= 18778 19921
imp 19981 89
all 19982
imp 19983 89
+ 19926 18239
= 590 19985
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
imp 19984 19990
imp 19991 89
imp 19980 19992
imp 4198 19993
* 270 590
s 19995
= 269 19996
imp 19997 89
all 19998
imp 19999 89
* 1 19996
+ 20001 267
= 761 20002
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 20000 20007
imp 20008 89
imp 770 20009
imp 898 20010
all 20011
spec 20012 5 3038
spec 19994 1 20013
mp 969 20014 3038
all 19954
imp 1917 804
all 20017
all 20018
= 736 1043
imp 20020 89
all 20021
imp 20022 89
imp 695 19980
imp 20023 20024
imp 20019 20025
* 168 794
s 20027
= 7 20028
imp 20029 89
all 20030
imp 20031 89
* 1 20028
+ 20033 5
= 894 20034
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
imp 20032 20039
imp 20040 89
imp 20041 770
imp 1583 20042
all 20043
all 20044
imp 19709 770
imp 9662 20046
imp 20045 20047
all 20048
* 168 894
s 20050
= 7 20051
imp 20052 89
all 20053
imp 20054 89
* 1 20051
+ 20056 5
= 1035 20057
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
imp 20055 20062
imp 20063 89
imp 20064 803
imp 582 20065
all 20066
all 20067
imp 599 803
imp 811 20069
imp 20068 20070
all 20071
all 20072
* 168 1035
s 20074
= 7 20075
imp 20076 89
all 20077
imp 20078 89
* 1 20075
+ 20080 5
= 1156 20081
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20079 20086
imp 20087 89
= 894 592
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
imp 589 20093
imp 20094 89
imp 20088 20095
imp 582 20096
all 20097
all 20098
= 761 714
imp 20100 89
all 20101
imp 20102 89
imp 20103 89
imp 712 20104
imp 20105 89
imp 20106 20041
imp 811 20107
imp 20099 20108
all 20109
all 20110
all 20111
* 168 1156
s 20113
= 7 20114
imp 20115 89
all 20116
imp 20117 89
* 1 20114
+ 20119 5
= 1119 20120
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
imp 20118 20125
imp 20126 89
imp 20127 599
imp 582 20128
all 20129
all 20130
imp 818 20064
imp 811 20132
imp 20131 20133
all 20134
all 20135
all 20136
all 20137
= 1148 796
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
imp 793 20143
imp 20144 89
imp 20145 599
imp 582 20146
all 20147
all 20148
= 1156 592
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
imp 589 20154
imp 20155 89
imp 818 20156
imp 811 20157
imp 20149 20158
all 20159
all 20160
all 20161
all 20162
all 20163
spec 827 435 3038
spec 20164 127 20165
spec 20138 112 20166
spec 20112 17 20167
spec 20073 938 20168
spec 20049 5 20169
spec 20026 1 20170
mp 20016 20171 3038
mp 18451 20172 3038
mp 266 20173 3038
mp 19709 20015 20174
mp 19911 19965 20175
intro 20176
imp 4797 89
imp 20178 18823
imp 121 20179
spec 210 5 3038
spec 20180 590 20181
= 736 6
imp 20183 89
all 20184
imp 20185 89
imp 20186 121
spec 338 5 3038
spec 20187 590 20188
mp 18451 20189 3038
mp 8493 20182 20190
mp 19896 20191 3038
mp 969 20177 20192
mp 285 3038 20193
intro 20194
* 6 17
s 20196
+ 20197 1
s 6
* 20199 127
s 20200
= 20198 20201
imp 20202 89
all 20203
imp 20204 89
* 1 20201
+ 20206 20196
= 435 20207
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
imp 20205 20212
imp 20213 89
subst 6058 5 590 3038 6142
+ 1045 1
* 1921 127
s 20217
= 20216 20218
imp 20219 89
all 20220
imp 20221 89
* 1 20218
+ 20223 1044
= 435 20224
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
imp 20222 20229
imp 20230 89
= 7 14402
imp 20232 89
all 20233
imp 20234 89
* 1 14402
+ 20236 5
= 127 20237
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
imp 20235 20242
imp 20243 89
= 1097 14402
imp 20245 89
all 20246
imp 20247 89
+ 20236 590
= 127 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20248 20254
imp 20255 89
= 5401 14429
imp 20257 89
all 20258
imp 20259 89
* 1 14429
+ 20261 761
= 435 20262
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 20260 20267
imp 20268 89
= 7 14429
imp 20270 89
all 20271
imp 20272 89
+ 20261 5
= 435 20274
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
imp 20273 20279
imp 20280 89
imp 20281 18052
imp 20269 20282
= 169 14456
imp 20284 89
all 20285
imp 20286 89
* 1 14456
+ 20288 17
= 583 20289
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
imp 20287 20294
imp 20295 89
= 7 14456
imp 20297 89
all 20298
imp 20299 89
+ 20288 5
= 583 20301
imp 20302 89
all 20303
imp 20304 89
imp 20305 89
imp 20300 20306
imp 20307 89
imp 20308 104
imp 20296 20309
all 20310
= 169 19967
imp 20312 89
all 20313
imp 20314 89
+ 19972 17
= 590 20316
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
imp 20315 20321
imp 20322 89
imp 19980 104
imp 20323 20324
all 20325
all 20326
= 761 533
imp 20328 89
all 20329
imp 20330 89
imp 20331 89
imp 531 20332
imp 20333 89
= 761 688
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
imp 687 20339
imp 20340 89
imp 20341 104
imp 20334 20342
all 20343
all 20344
all 20345
spec 701 112 3038
spec 20346 17 20347
spec 20327 590 20348
spec 20311 583 20349
spec 20283 1 20350
* 903 435
s 20352
= 1097 20353
imp 20354 89
all 20355
imp 20356 89
* 1 20353
+ 20358 590
= 583 20359
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 20357 20364
imp 20365 89
= 5401 903
imp 20367 89
all 20368
imp 20369 89
= 7065 1043
imp 20371 89
all 20372
imp 20373 89
* 1043 583
s 20375
= 7 20376
imp 20377 89
all 20378
imp 20379 89
* 1 20376
+ 20381 5
= 590 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20380 20387
imp 20388 89
imp 20389 20281
imp 20374 20390
spec 19954 590 3038
spec 20391 583 20392
spec 92 938 3038
mp 20370 20393 20394
mp 20366 20395 3038
mp 20256 20351 20396
= 169 496
imp 20398 89
all 20399
imp 20400 89
* 1 496
+ 20402 17
= 435 20403
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
imp 20401 20408
imp 20409 89
subst 20410 5 590 3038 3038
mp 20244 20397 20411
subst 20231 583 1 20412 3038
subst 20214 590 5 20215 20413
mp 285 3038 20414
intro 20415
mp 19896 20195 20416
intro 20417
dne 20418
intro 20419
intro 20420
gen 20421
gen 20422
mp 18454 3038 20423
mp 19684 20424 3038
intro 20425
mp 19687 19894 20426
intro 20427
mp 19690 19851 20428
intro 20429
mp 19849 19850 20430
intro 20431
intro 20432
mp 19713 3038 3038
intro 20434
intro 20435
mp 19715 3038 20436
intro 20437
dne 20438
mp 19713 20433 20439
intro 20440
mp 19684 3038 3038
intro 20442
intro 20443
mp 19715 3038 20444
intro 20445
dne 20446
mp 19684 20441 20447
intro 20448
mp 19716 20449 3038
mp 19815 3038 20450
intro 20451
gen 20452
mp 19718 3038 20453
intro 20454
dne 20455
mp 19788 3038 20456
intro 20457
gen 20458
mp 19721 19761 20459
intro 20460
dne 20461
intro 20462
mp 750 3038 3038
intro 20464
intro 20465
mp 833 3038 20466
intro 20467
dne 20468
mp 750 20463 20469
intro 20470
mp 831 3038 3038
intro 20472
intro 20473
mp 833 3038 20474
intro 20475
dne 20476
mp 831 20471 20477
intro 20478
mp 834 3038 3038
intro 20480
intro 20481
mp 836 3038 20482
intro 20483
dne 20484
mp 834 20479 20485
intro 20486
mp 836 3038 19061
intro 20488
dne 20489
mp 247 20487 20490
intro 20491
mp 837 20492 3038
mp 19696 3038 20493
intro 20494
gen 20495
mp 839 3038 20496
intro 20497
dne 20498
mp 19669 3038 20499
intro 20500
gen 20501
mp 842 3038 20502
intro 20503
dne 20504
intro 20505
gen 20506
gen 20507
mp 885 19642 20508
intro 20509
* 369 590
s 20511
= 7 20512
imp 20513 89
all 20514
imp 20515 89
* 1 20512
+ 20517 5
= 761 20518
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
imp 20516 20523
imp 20524 89
imp 20525 89
all 20526
imp 803 89
all 20528
imp 20529 89
= 894 259
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
imp 257 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
all 20540
spec 406 583 3038
spec 20541 435 20542
spec 20530 5 20543
= 169 20512
imp 20545 89
all 20546
imp 20547 89
+ 20517 17
= 761 20549
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
imp 20548 20554
imp 20555 89
* 632 761
s 20557
= 7 20558
imp 20559 89
all 20560
imp 20561 89
* 1 20558
+ 20563 5
= 794 20564
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
imp 20562 20569
imp 20570 89
* 632 583
s 20572
= 169 20573
imp 20574 89
all 20575
imp 20576 89
* 1 20573
+ 20578 17
= 590 20579
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
imp 20577 20584
imp 20585 89
= 7 20573
imp 20587 89
all 20588
imp 20589 89
+ 20578 5
= 590 20591
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
imp 20590 20596
imp 20597 89
imp 20598 104
imp 20586 20599
* 634 590
s 20601
= 169 20602
imp 20603 89
all 20604
imp 20605 89
* 1 20602
+ 20607 17
= 761 20608
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 20606 20613
imp 20614 89
= 7 20602
imp 20616 89
all 20617
imp 20618 89
+ 20607 5
= 761 20620
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
imp 20619 20625
imp 20626 89
imp 20627 104
imp 20615 20628
all 20629
* 369 761
s 20631
= 169 20632
imp 20633 89
all 20634
imp 20635 89
* 1 20632
+ 20637 17
= 794 20638
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
imp 20636 20643
imp 20644 89
= 7 20632
imp 20646 89
all 20647
imp 20648 89
+ 20637 5
= 794 20650
imp 20651 89
all 20652
imp 20653 89
imp 20654 89
imp 20649 20655
imp 20656 89
imp 20657 104
imp 20645 20658
all 20659
all 20660
= 894 533
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 531 20666
imp 20667 89
= 894 688
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
imp 687 20673
imp 20674 89
imp 20675 104
imp 20668 20676
all 20677
all 20678
all 20679
spec 701 435 3038
spec 20680 127 20681
spec 20661 17 20682
spec 20630 1 20683
spec 20600 5 20684
imp 20571 20598
imp 1577 20686
imp 754 20042
all 20688
spec 20689 17 3038
spec 20687 1 20690
mp 1911 20691 3038
mp 20525 20692 3038
mp 18777 20685 20693
mp 18949 20694 3038
subst 20571 1 5 20695 3038
mp 20556 3038 20696
intro 20697
gen 20698
mp 20527 20544 20699
intro 20700
dne 20701
intro 20702
intro 20703
intro 20704
gen 20705
gen 20706
gen 20707
gen 20708
gen 20709
gen 20710
gen 20711
mp 828 20510 20712
intro 20713
imp 434 354
imp 315 20715
all 20716
+ 2217 1
= 20718 5
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 20717 20723
imp 20724 89
imp 20725 89
imp 315 20726
imp 20727 89
imp 20728 89
all 20729
= 5185 5
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 357 20735
imp 20736 89
imp 20737 89
imp 315 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
spec 367 113 3038
spec 20743 5 20744
imp 803 266
imp 1372 20746
all 20747
all 20748
imp 20749 89
imp 1425 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 770 721
imp 754 20759
all 20760
all 20761
imp 20762 89
all 20763
imp 6696 354
imp 315 20765
all 20766
imp 803 721
imp 1372 20768
all 20769
all 20770
imp 20771 89
all 20772
imp 20773 89
imp 2829 20774
imp 20767 20775
imp 315 20776
imp 20041 721
imp 582 20778
all 20779
all 20780
imp 20781 89
all 20782
imp 20783 89
imp 2676 20784
imp 357 20785
imp 315 20786
all 20787
= 1035 592
imp 20789 89
all 20790
imp 20791 89
imp 20792 89
imp 589 20793
imp 20794 89
imp 20795 721
imp 582 20796
all 20797
all 20798
imp 20799 89
all 20800
imp 20801 89
imp 5726 20802
imp 357 20803
imp 315 20804
all 20805
all 20806
spec 734 127 3038
spec 20807 112 20808
spec 20788 17 20809
spec 20777 1 20810
mp 315 20811 3038
mp 20717 20812 3038
= 2739 2217
imp 20814 89
all 20815
imp 20816 89
= 1104 1771
imp 20818 89
all 20819
imp 20820 89
imp 20734 2829
imp 20821 20822
spec 7026 3666 7027
spec 20823 1 20824
= 3666 3666
spec 20815 5 3038
refl 3666
law 20828
mp 20826 20827 20829
intro 20830
mp 20817 20825 20831
mp 20722 20832 3038
mp 2743 20813 20833
imp 20041 266
imp 969 20835
all 20836
all 20837
imp 20838 89
imp 13046 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
= 633 19600
imp 20848 89
all 20849
imp 20850 89
* 1 19600
+ 20852 127
= 5 20853
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 20851 20858
imp 20859 89
= 127 19702
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 19700 20865
imp 20866 89
= 112 19702
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
imp 19700 20872
imp 20873 89
imp 20867 20874
imp 1372 20875
all 20876
all 20877
imp 20878 89
imp 20860 20879
imp 20880 89
imp 20881 89
all 20882
imp 6696 487
imp 315 20884
all 20885
= 8 583
imp 20887 89
all 20888
imp 20889 89
imp 20890 568
imp 315 20891
all 20892
* 844 127
s 20894
= 169 20895
imp 20896 89
all 20897
imp 20898 89
* 1 20895
+ 20900 17
= 5 20901
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 20899 20906
imp 20907 89
= 435 592
imp 20909 89
all 20910
imp 20911 89
imp 20912 89
imp 589 20913
imp 20914 89
imp 20915 606
imp 969 20916
all 20917
all 20918
imp 20919 89
imp 20908 20920
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 350 20925
imp 20893 20926
imp 564 20927
imp 350 439
imp 315 20929
all 20930
= 5 18942
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
imp 18941 20936
imp 20937 89
= 583 763
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
imp 760 20943
imp 20944 89
= 112 763
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
imp 760 20950
imp 20951 89
imp 20945 20952
imp 582 20953
all 20954
all 20955
imp 20956 89
imp 20938 20957
imp 20958 89
imp 20959 89
all 20960
imp 20961 89
imp 434 20962
imp 20931 20963
imp 430 20964
all 20965
spec 622 1 3038
spec 621 5 20967
spec 20966 112 20968
spec 20928 17 20969
mp 311 20970 3038
mp 20886 20971 3038
= 5185 17
imp 20973 89
all 20974
imp 20975 89
= 113 1771
imp 20977 89
all 20978
imp 20979 89
= 128 3375
imp 20981 89
all 20982
imp 20983 89
= 4873 5
imp 20985 89
all 20986
imp 20987 89
imp 20988 706
imp 20984 20989
all 8990
spec 125 17 3038
spec 20991 2217 20992
spec 20990 5 20993
= 9474 2217
spec 20978 435 3038
spec 9565 435 9566
mp 20995 20996 20997
intro 20998
mp 20980 20994 20999
mp 20976 21000 3038
mp 117 20972 21001
= 2335 940
imp 21003 89
all 21004
imp 21005 89
+ 945 583
= 17 21007
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
imp 21006 21012
imp 21013 89
imp 20064 266
imp 934 21015
all 21016
all 21017
imp 21018 89
imp 21014 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
spec 21025 1 3038
imp 803 20874
imp 1372 21029
all 21030
all 21031
imp 21032 89
imp 20860 21033
imp 21034 89
spec 20842 17 3038
mp 20860 3038 3038
= 435 19973
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
imp 19971 21042
imp 21043 89
= 127 19973
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 19971 21049
imp 21050 89
imp 21044 21051
imp 11240 21052
= 435 763
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 760 21058
imp 21059 89
imp 20945 21060
imp 934 21061
all 21062
spec 21063 5 3038
spec 21053 1 21064
mp 1372 21065 3038
* 369 794
s 21067
= 7 21068
imp 21069 89
all 21070
imp 21071 89
* 1 21068
+ 21073 5
= 894 21074
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
imp 21072 21079
imp 21080 89
imp 21081 21044
imp 11240 21082
imp 20064 20945
imp 934 21084
all 21085
spec 21086 5 3038
spec 21083 1 21087
mp 1372 21088 3038
mp 803 21089 3038
mp 20867 21066 21090
intro 21091
intro 21092
gen 21093
gen 21094
mp 21032 21037 21095
intro 21096
mp 21035 21036 21097
intro 21098
mp 20844 21028 21099
intro 21100
intro 21101
mp 20878 3038 3038
intro 21103
intro 21104
mp 20880 3038 21105
intro 21106
dne 21107
mp 20878 21102 21108
intro 21109
intro 21037
intro 21111
mp 20880 3038 21112
intro 21113
dne 21114
mp 20860 21110 21115
intro 21116
mp 20881 21117 3038
mp 21027 3038 21118
intro 21119
gen 21120
mp 20883 21002 21121
intro 21122
dne 21123
mp 20847 3038 21124
intro 21125
gen 21126
mp 20764 20834 21127
intro 21128
dne 21129
intro 21130
mp 20722 3038 3038
intro 21132
intro 21133
mp 20724 3038 21134
intro 21135
dne 21136
mp 20722 21131 21137
intro 21138
mp 20717 3038 3038
intro 21140
intro 21141
mp 20724 3038 21142
intro 21143
dne 21144
mp 20717 21139 21145
intro 21146
mp 20725 3038 3038
intro 21148
intro 21149
mp 20727 3038 21150
intro 21151
dne 21152
mp 20725 21147 21153
intro 21154
mp 315 3038 3038
intro 21156
intro 21157
mp 20727 3038 21158
intro 21159
dne 21160
mp 315 21155 21161
intro 21162
mp 20728 21163 3038
mp 20758 3038 21164
intro 21165
gen 21166
mp 20730 20745 21167
intro 21168
dne 21169
gen 21170
gen 21171
gen 21172
gen 21173
mp 787 20714 21174
intro 21175
imp 770 20874
imp 6561 21177
all 21178
all 21179
imp 21180 89
all 21181
imp 21182 89
imp 350 21183
all 21184
spec 21184 5 3038
spec 92 5 3038
mp 12998 21186 21187
intro 21188
= 169 632
imp 21190 89
all 21191
imp 21192 89
imp 21193 21177
all 21194
all 21195
imp 21196 89
all 21197
imp 21198 89
imp 494 21199
imp 21184 21200
all 21201
imp 251 722
all 21203
all 21204
imp 21205 89
all 21206
imp 21207 89
imp 5239 21208
ind 21184
= 0 259
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 257 21215
imp 21216 89
imp 19709 21217
imp 251 21218
all 21219
all 21220
spec 21206 0 3038
imp 97 18823
imp 5029 21223
spec 18828 0 18829
spec 21224 5 21225
mp 251 21226 3038
spec 97 5 3038
mp 5239 21227 21228
mp 12993 19564 21229
intro 21230
dne 21231
intro 21232
intro 21233
gen 21234
gen 21235
mp 21221 21222 21236
intro 21237
intro 21238
mp 21209 21210 21239
mp 350 3038 3038
= 169 634
imp 21242 89
all 21243
imp 21244 89
imp 803 606
imp 21245 21246
all 21247
all 21248
imp 21249 89
all 21250
imp 21251 89
imp 19980 89
all 21253
imp 770 89
all 21255
imp 21256 89
= 794 259
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
imp 257 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
all 21267
spec 406 435 3038
spec 21268 127 21269
spec 21257 5 21270
imp 20041 20952
imp 848 21272
all 21273
all 21274
imp 21275 89
all 21276
imp 21277 89
* 632 435
s 21279
= 169 21280
imp 21281 89
all 21282
imp 21283 89
* 1 21280
+ 21285 17
= 5 21286
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
imp 21284 21291
imp 21292 89
imp 21060 20952
imp 754 21294
all 21295
all 21296
imp 21297 89
imp 21293 21298
imp 21299 89
imp 21300 89
all 21301
= 302 435
imp 21303 89
all 21304
imp 21305 89
= 59 583
imp 21307 89
all 21308
imp 21309 89
imp 6696 21310
imp 315 21311
all 21312
* 634 583
s 21314
= 169 21315
imp 21316 89
all 21317
imp 21318 89
* 1 21315
+ 21320 17
= 5 21321
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
imp 21319 21326
imp 21327 89
= 583 796
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
imp 793 21333
imp 21334 89
= 112 796
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 793 21340
imp 21341 89
imp 21335 21342
imp 1372 21343
all 21344
all 21345
imp 21346 89
imp 21328 21347
imp 21348 89
imp 21349 89
all 21350
imp 21351 89
imp 6696 21352
imp 21313 21353
imp 21306 21354
= 302 583
imp 21356 89
all 21357
imp 21358 89
= 59 590
imp 21360 89
all 21361
imp 21362 89
imp 350 21363
imp 315 21364
all 21365
= 5 20549
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 20548 21371
imp 21372 89
= 590 20034
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 20032 21378
imp 21379 89
= 112 20034
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 20032 21385
imp 21386 89
imp 21380 21387
imp 582 21388
all 21389
all 21390
imp 21391 89
imp 21373 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 20890 21397
imp 21366 21398
imp 21359 21399
all 21400
= 761 592
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 589 21406
imp 21407 89
imp 21408 606
imp 582 21409
all 21410
all 21411
imp 21412 89
imp 578 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
imp 350 21418
imp 571 21419
imp 564 21420
all 21421
all 21422
spec 622 5 3038
spec 21423 112 21424
spec 21401 17 21425
spec 21355 1 21426
mp 430 21427 3038
imp 10369 21310
imp 315 21429
spec 21430 1 3038
mp 315 21431 3038
imp 2743 108
imp 5525 21433
spec 125 1 3038
spec 124 112 21435
spec 21434 435 21436
mp 434 21437 3038
mp 5476 21438 3038
mp 20890 21432 21439
intro 21440
intro 21441
gen 21442
mp 442 21428 21443
= 2341 127
imp 21445 89
all 21446
imp 21447 89
imp 5726 108
imp 8493 21449
spec 124 583 21435
spec 21450 112 21451
* 632 590
s 21453
= 7 21454
imp 21455 89
all 21456
imp 21457 89
* 1 21454
+ 21459 5
= 761 21460
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
imp 21458 21465
imp 21466 89
= 8 761
imp 21468 89
all 21469
imp 21470 89
imp 21467 21471
= 8 794
imp 21473 89
all 21474
imp 21475 89
imp 803 21476
all 21477
= 8 894
imp 21479 89
all 21480
imp 21481 89
imp 20537 21482
all 21483
all 21484
spec 627 583 3038
spec 21485 435 21486
spec 21478 17 21487
spec 21472 1 21488
mp 19980 21489 3038
mp 10369 21452 21490
mp 21448 21491 3038
mp 434 21444 21492
imp 20064 21342
imp 14211 21494
all 21495
all 21496
imp 21497 89
all 21498
imp 21499 89
spec 21498 1 3038
= 5 435
imp 21502 89
= 583 20650
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 20649 21508
imp 21509 89
= 127 20650
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
imp 20649 21515
imp 21516 89
imp 21510 21517
imp 9864 21518
= 435 20034
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
imp 20032 21524
imp 21525 89
imp 21380 21526
imp 969 21527
all 21528
spec 21529 5 3038
spec 21519 1 21530
mp 754 21531 3038
* 369 894
s 21533
= 7 21534
imp 21535 89
all 21536
imp 21537 89
* 1 21534
+ 21539 5
= 1035 21540
imp 21541 89
all 21542
imp 21543 89
imp 21544 89
imp 21538 21545
imp 21546 89
imp 21547 21510
imp 9864 21548
imp 20088 21380
imp 969 21550
all 21551
spec 21552 5 3038
spec 21549 1 21553
mp 754 21554 3038
mp 20041 21555 3038
mp 21060 21532 21556
intro 21557
spec 20180 435 20181
spec 20187 435 20188
mp 848 21560 3038
mp 9623 21559 21561
mp 21503 21562 3038
mp 754 21558 21563
mp 20952 3038 21564
intro 21565
* 6 761
s 21567
= 169 21568
imp 21569 89
all 21570
imp 21571 89
* 1 21568
+ 21573 17
= 127 21574
imp 21575 89
all 21576
imp 21577 89
imp 21578 89
imp 21572 21579
imp 21580 89
subst 6058 5 435 3038 6142
* 844 794
s 21583
= 7 21584
imp 21585 89
all 21586
imp 21587 89
* 1 21584
+ 21589 5
= 894 21590
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
imp 21588 21595
imp 21596 89
* 938 761
s 21598
= 7 21599
imp 21600 89
all 21601
imp 21602 89
* 1 21599
+ 21604 5
= 127 21605
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
imp 21603 21610
imp 21611 89
= 633 21584
imp 21613 89
all 21614
imp 21615 89
+ 21589 127
= 894 21617
imp 21618 89
all 21619
imp 21620 89
imp 21621 89
imp 21616 21622
imp 21623 89
* 938 894
s 21625
= 902 21626
imp 21627 89
all 21628
imp 21629 89
* 1 21626
+ 21631 435
= 1035 21632
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
imp 21630 21637
imp 21638 89
= 7 21626
imp 21640 89
all 21641
imp 21642 89
+ 21631 5
= 1035 21644
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
imp 21643 21649
imp 21650 89
imp 21651 13359
imp 21639 21652
* 903 1035
s 21654
= 169 21655
imp 21656 89
all 21657
imp 21658 89
* 1 21655
+ 21660 17
= 1156 21661
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
imp 21659 21666
imp 21667 89
= 7 21655
imp 21669 89
all 21670
imp 21671 89
+ 21660 5
= 1156 21673
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
imp 21672 21678
imp 21679 89
imp 21680 104
imp 21668 21681
all 21682
* 369 1156
s 21684
= 169 21685
imp 21686 89
all 21687
imp 21688 89
* 1 21685
+ 21690 17
= 1119 21691
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
imp 21689 21696
imp 21697 89
= 7 21685
imp 21699 89
all 21700
imp 21701 89
+ 21690 5
= 1119 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21702 21708
imp 21709 89
imp 21710 104
imp 21698 21711
all 21712
all 21713
= 1148 533
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 531 21719
imp 21720 89
= 1148 688
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
imp 687 21726
imp 21727 89
imp 21728 104
imp 21721 21729
all 21730
all 21731
all 21732
spec 701 794 3038
spec 21733 761 21734
spec 21714 435 21735
spec 21683 112 21736
spec 21653 1 21737
mp 21624 21738 3038
mp 21597 21739 3038
subst 21612 112 1 21740 3038
intro 21741
* 6 894
s 21743
= 169 21744
imp 21745 89
all 21746
imp 21747 89
* 1 21744
+ 21749 17
= 1035 21750
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
imp 21748 21755
imp 21756 89
subst 4443 435 5 21582 4445
subst 21757 5 435 21758 3038
mp 21597 21742 21759
subst 21581 435 5 21582 21760
mp 20952 3038 21761
intro 21762
mp 21503 21566 21763
intro 21764
dne 21765
intro 21766
intro 21767
gen 21768
gen 21769
mp 21275 21501 21770
intro 21771
intro 21772
mp 21297 3038 3038
intro 21774
intro 21775
mp 21299 3038 21776
intro 21777
dne 21778
mp 21297 21773 21779
intro 21780
mp 21293 3038 3038
intro 21782
intro 21783
mp 21299 3038 21784
intro 21785
dne 21786
mp 21293 21781 21787
intro 21788
mp 21300 21789 3038
mp 21500 3038 21790
intro 21791
gen 21792
mp 21302 21493 21793
intro 21794
dne 21795
mp 21278 3038 21796
intro 21797
gen 21798
mp 21254 21271 21799
intro 21800
dne 21801
mp 21252 3038 21802
intro 21803
gen 21804
mp 21182 21241 21805
intro 21806
dne 21807
intro 21808
= 25 168
imp 21810 89
all 21811
imp 21812 89
imp 186 108
imp 21813 21814
spec 124 193 21435
spec 21815 17 21816
spec 102 1 3038
mp 102 21817 21818
mp 494 21819 3038
mp 350 21809 21820
intro 21821
intro 21822
gen 21823
mp 21202 21240 21824
mp 21185 21189 21825
intro 21826
intro 21827
intro 21828
gen 21829
gen 21830
gen 21831
gen 21832
mp 735 21176 21833
intro 21834
+ 541 5
= 21836 435
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
imp 687 21841
imp 21842 89
+ 541 17
= 21844 435
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
imp 531 21849
imp 21850 89
= 736 21280
imp 21852 89
all 21853
imp 21854 89
* 21280 1
+ 21856 112
= 21857 583
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 21855 21862
imp 21863 89
= 7 21280
imp 21865 89
all 21866
imp 21867 89
+ 21856 5
= 21869 583
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21868 21874
imp 21875 89
imp 21876 4797
imp 21864 21877
* 21315 1
+ 21879 17
= 21880 590
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 21319 21885
imp 21886 89
= 7 21315
imp 21888 89
all 21889
imp 21890 89
+ 21879 5
= 21892 590
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
imp 21891 21897
imp 21898 89
imp 21899 104
imp 21887 21900
all 21901
= 658 761
imp 21903 89
all 21904
imp 21905 89
imp 21906 89
imp 657 21907
imp 21908 89
= 375 761
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
imp 373 21914
imp 21915 89
imp 21916 104
imp 21909 21917
all 21918
all 21919
spec 677 127 3038
spec 21920 252 21921
spec 21902 5 21922
spec 21878 1 21923
+ 21285 5
= 583 21925
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
imp 21868 21930
imp 21931 89
imp 21932 21876
* 585 1
+ 21934 5
= 21935 590
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
imp 589 21940
imp 21941 89
imp 599 21942
all 21943
= 761 259
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 257 21949
imp 21950 89
= 389 761
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
imp 257 21956
imp 21957 89
imp 21951 21958
all 21959
all 21960
spec 682 127 3038
spec 21961 112 21962
spec 21944 17 21963
spec 21933 5 21964
mp 540 21965 3038
mp 21851 21924 21966
spec 21933 1 21964
mp 695 21968 3038
mp 21843 21967 21969
intro 21970
intro 21971
gen 21972
gen 21973
gen 21974
gen 21975
gen 21976
mp 702 21835 21977
intro 21978
mp 257 3038 3038
intro 21980
intro 21981
mp 265 3038 21982
intro 21983
dne 21984
mp 257 3038 21985
mp 263 3038 3038
intro 21987
intro 21988
mp 265 3038 21989
intro 21990
dne 21991
spec 21846 1 3038
* 499 5
+ 21994 17
= 21995 1
subst 18154 127 259 3038 18290
= 21995 42
= 541 532
spec 66 253 3038
spec 21999 1 22000
refl 389
law 22002
subst 21998 388 258 22001 22003
subst 21996 259 127 21997 22004
mp 390 21993 22005
intro 22006
mp 21848 3038 22007
intro 22008
gen 22009
mp 262 21992 22010
intro 22011
dne 22012
mp 393 21986 22013
intro 22014
intro 22015
gen 22016
gen 22017
gen 22018
gen 22019
mp 683 21979 22020
intro 22021
imp 644 89
all 22023
+ 639 17
= 640 22025
= 4449 4752
imp 22027 13272
spec 18275 17 18276
spec 22028 639 22029
+ 15493 127
= 22031 1
+ 14396 112
+ 15493 112
= 22033 22034
imp 350 4797
imp 121 22036
spec 214 5 3038
spec 22037 1 22038
= 736 634
imp 22040 89
all 22041
imp 22042 89
+ 1376 112
= 22044 583
+ 14396 127
= 22046 583
imp 22047 204
imp 22045 22048
imp 12001 22049
+ 973 127
= 22051 590
+ 15890 435
= 22053 590
imp 22054 204
imp 22052 22055
imp 12086 22056
all 22057
= 2335 903
imp 22059 89
all 22060
imp 22061 89
+ 939 435
= 22063 761
+ 15730 17
= 22065 761
imp 22066 204
imp 22064 22067
imp 22062 22068
all 22069
all 22070
+ 904 112
= 22072 794
* 903 1
+ 22074 17
= 22075 794
imp 22076 204
imp 22073 22077
imp 12549 22078
all 22079
all 22080
all 22081
= 640 894
= 643 894
imp 22084 204
imp 22083 22085
imp 638 22086
all 22087
all 22088
all 22089
all 22090
spec 652 435 3038
spec 22091 127 22092
spec 22082 17 22093
spec 22071 112 22094
spec 22058 1 22095
spec 22050 5 22096
mp 22043 22097 3038
mp 644 22098 3038
mp 641 22099 3038
mp 108 22039 22100
= 22031 583
= 22033 583
imp 22103 350
imp 22102 22104
imp 10837 22105
+ 973 435
= 22107 590
+ 15890 127
= 22109 590
imp 22110 204
imp 22108 22111
imp 10895 22112
all 22113
+ 939 583
= 22115 761
imp 22116 22067
imp 12447 22117
all 22118
all 22119
spec 22082 112 22093
spec 22120 17 22121
spec 22114 5 22122
spec 22106 1 22123
mp 638 22124 3038
mp 641 22125 3038
mp 644 22126 3038
mp 204 22101 22127
subst 6058 5 1 22128 6142
subst 4801 1 5 22129 4901
refl 22025
law 22131
subst 22035 5 1 22130 22132
= 1 22044
refl 643
law 22135
subst 22134 643 435 3038 22136
subst 18140 643 22025 22133 22137
subst 22032 435 22025 22138 3038
mp 22026 22030 22139
mp 12247 3038 22140
intro 22141
gen 22142
mp 22024 3038 22143
intro 22144
dne 22145
mp 37 3038 22146
intro 22147
gen 22148
mp 661 3038 22149
intro 22150
dne 22151
intro 22152
mp 669 3038 3038
intro 22154
intro 22155
mp 671 3038 22156
intro 22157
dne 22158
mp 669 22153 22159
intro 22160
mp 373 3038 3038
intro 22162
intro 22163
mp 671 3038 22164
intro 22165
dne 22166
mp 373 22161 22167
intro 22168
mp 672 22169 3038
intro 22170
mp 662 3038 3038
intro 22172
intro 22173
mp 664 3038 22174
intro 22175
dne 22176
mp 662 22171 22177
intro 22178
mp 657 3038 3038
intro 22180
intro 22181
mp 664 3038 22182
intro 22183
dne 22184
mp 657 22179 22185
intro 22186
mp 665 22187 3038
intro 22188
intro 22189
gen 22190
gen 22191
gen 22192
gen 22193
mp 678 22022 22194
intro 22195
s 22031
+ 22197 1
= 22198 22031
imp 22199 89
all 22200
imp 22201 89
spec 181 640 3038
+ 22044 1
= 22204 22031
imp 22205 89
all 22206
imp 22207 89
= 22198 22044
imp 22209 89
all 22210
imp 22211 89
+ 15496 435
s 22213
+ 22214 1
+ 15492 127
= 22215 22216
imp 22217 89
all 22218
imp 22219 89
+ 22216 1
= 22221 5
imp 22222 89
all 22223
imp 22224 89
= 22215 5
imp 22226 89
all 22227
imp 22228 89
imp 22225 22229
imp 22220 22230
* 938 127
+ 22232 583
s 22233
+ 22234 1
= 22235 17
imp 22236 89
all 22237
imp 22238 89
= 22235 5
imp 22240 89
all 22241
imp 22242 89
imp 108 22243
imp 22239 22244
all 22245
s 640
spec 125 22247 3038
spec 22246 643 22248
spec 22231 640 22249
+ 15493 634
+ 22251 1
= 22252 22044
imp 22253 89
all 22254
imp 22255 89
= 22198 22251
imp 22257 89
all 22258
imp 22259 89
+ 15496 844
= 22215 22261
imp 22262 89
all 22263
imp 22264 89
+ 22261 1
= 22266 5
imp 22267 89
all 22268
imp 22269 89
imp 22270 22229
imp 22265 22271
+ 639 632
spec 22246 22273 22248
spec 22272 643 22274
+ 15493 632
+ 22276 1
= 22277 22251
imp 22278 89
all 22279
imp 22280 89
= 22198 22276
imp 22282 89
all 22283
imp 22284 89
+ 15496 634
= 22215 22286
imp 22287 89
all 22288
imp 22289 89
+ 22286 1
= 22291 5
imp 22292 89
all 22293
imp 22294 89
imp 22295 22229
imp 22290 22296
+ 639 369
spec 22246 22298 22248
spec 22297 22273 22299
= 22247 22298
= 22197 1
imp 22302 22229
spec 110 22247 3038
spec 22303 22298 22304
= 1 22276
addS 639 112
law 22307
refl 22298
law 22309
subst 22306 22298 22247 22308 22310
mp 22301 22305 22311
mp 22285 22300 22312
+ 15493 1
= 22314 15493
imp 22315 89
all 22316
imp 22317 89
+ 15496 1
= 22319 15496
imp 22320 89
all 22321
imp 22322 89
+ 15496 5
= 22291 22324
imp 22325 89
all 22326
imp 22327 89
imp 10783 22328
imp 22323 22329
+ 22232 1
= 22331 22232
imp 22332 89
all 22333
imp 22334 89
+ 22232 17
+ 22336 1
+ 22232 5
= 22337 22338
imp 22339 89
all 22340
imp 22341 89
imp 108 22342
imp 22335 22343
all 22344
+ 20352 1
= 22346 112
imp 22347 89
all 22348
imp 22349 89
+ 20352 17
+ 22351 1
= 22352 135
imp 22353 89
all 22354
imp 22355 89
imp 108 22356
imp 22350 22357
all 22358
all 22359
spec 144 639 3038
spec 22360 639 22361
spec 22345 369 22362
spec 22330 632 22363
spec 92 639 3038
mp 22318 22364 22365
mp 638 22366 3038
mp 22281 22313 22367
mp 22260 22275 22368
+ 1376 1
= 22370 22044
imp 22371 89
all 22372
imp 22373 89
= 22252 1376
imp 22375 89
all 22376
imp 22377 89
= 22266 15492
imp 22379 89
all 22380
imp 22381 89
+ 15492 1
= 22383 5
imp 22384 89
all 22385
imp 22386 89
imp 22387 22270
imp 22382 22388
+ 22232 938
+ 22390 1
= 22391 17
imp 22392 89
all 22393
imp 22394 89
= 22391 5
imp 22396 89
all 22397
imp 22398 89
imp 108 22399
imp 22395 22400
all 22401
spec 125 22273 3038
spec 22402 642 22403
spec 22389 643 22404
* 634 168
+ 22406 1
= 22407 1376
imp 22408 89
all 22409
imp 22410 89
= 22252 22406
imp 22412 89
all 22413
imp 22414 89
* 844 369
= 22266 22416
imp 22417 89
all 22418
imp 22419 89
+ 22416 1
= 22421 5
imp 22422 89
all 22423
imp 22424 89
imp 22425 22270
imp 22420 22426
* 632 6
spec 22402 22428 22403
spec 22427 642 22429
= 22273 22428
= 22251 1
imp 22432 22270
spec 110 22273 3038
spec 22433 22428 22434
= 1 22406
mulS 632 5
law 22437
refl 22428
law 22439
subst 22436 22428 22273 22438 22440
mp 22431 22435 22441
mp 22415 22430 22442
= 22421 973
imp 22444 89
all 22445
imp 22446 89
imp 18823 22447
imp 18986 22448
= 1097 938
imp 22450 89
all 22451
imp 22452 89
+ 14399 1
= 22454 939
imp 22455 89
all 22456
imp 22457 89
imp 108 22458
imp 22453 22459
all 22460
* 903 17
+ 22462 1
= 22463 148
imp 22464 89
all 22465
imp 22466 89
imp 108 22467
imp 11204 22468
all 22469
all 22470
spec 157 632 3038
spec 22471 632 22472
spec 22461 6 22473
spec 22449 1 22474
mp 18982 22475 19020
mp 186 22476 3038
mp 22411 22443 22477
mp 22378 22405 22478
= 643 643
spec 22372 17 3038
mp 22480 22481 22136
intro 22482
mp 22374 22479 22483
mp 22256 22369 22484
mp 22212 22250 22485
= 643 640
= 22044 1
imp 22488 22225
spec 110 643 3038
spec 22489 640 22490
= 1 22031
refl 640
law 22493
subst 22492 640 435 3038 22494
subst 22488 435 640 22495 3038
mp 22487 22491 22496
mp 22208 22486 22497
mp 22202 22203 22498
intro 22499
mp 186 22500 19217
intro 22501
dne 22502
intro 22503
intro 22504
intro 22505
gen 22506
gen 22507
gen 22508
gen 22509
gen 22510
gen 22511
mp 653 22196 22512
intro 22513
imp 4801 89
spec 210 1 3038
spec 209 5 22516
mp 204 22517 6849
subst 4801 1 5 3038 4901
mp 104 4800 22519
mp 108 3038 22520
intro 22521
mp 22515 22518 22522
intro 22523
gen 22524
gen 22525
mp 631 22514 22526
intro 22527
+ 5 258
= 22529 127
spec 5523 258 3038
* 5 499
+ 17 22532
= 22533 1
= 25 42
spec 15 5 3038
spec 22535 258 22536
subst 22534 259 127 21997 22537
mp 22530 22531 22538
intro 22539
mp 5525 3038 22540
intro 22541
gen 22542
mp 262 21992 22543
intro 22544
dne 22545
intro 22546
gen 22547
gen 22548
gen 22549
gen 22550
mp 628 22528 22551
intro 22552
* 6 435
s 22554
* 22555 1
* 21280 17
s 22557
= 22556 22558
imp 22559 89
all 22560
imp 22561 89
imp 2578 22562
all 22563
imp 22564 89
all 22565
imp 204 439
imp 315 22567
all 22568
* 6 583
s 22570
* 22571 1
* 19967 17
s 22573
= 22572 22574
imp 22575 89
all 22576
imp 22577 89
imp 494 22578
all 22579
imp 22580 89
all 22581
imp 22582 89
imp 22569 22583
imp 430 22584
spec 513 17 3038
spec 22585 5 22586
mp 564 22587 3038
mp 571 22588 3038
+ 21285 112
= 5 22590
imp 22591 89
all 22592
imp 22593 89
imp 22594 89
imp 21855 22595
imp 22596 89
imp 770 20952
imp 754 22598
all 22599
all 22600
imp 22601 89
imp 22597 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
s 21994
* 498 435
+ 22609 17
* 22608 22610
+ 435 22611
= 22612 533
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
imp 531 22617
imp 22618 89
* 21315 112
s 22620
* 21314 590
+ 22622 127
* 22621 22623
+ 590 22624
= 22625 592
imp 22626 89
all 22627
imp 22628 89
imp 22629 89
imp 589 22630
imp 22631 89
imp 599 22632
imp 582 22633
all 22634
all 22635
imp 22636 89
imp 22619 22637
imp 22638 89
s 388
* 252 127
+ 22641 5
* 22640 22642
+ 127 22643
spec 22605 22644 3038
= 25 498
imp 22646 89
all 22647
imp 22648 89
imp 121 20186
spec 175 5 3038
spec 22650 252 22651
= 128 498
imp 22653 89
all 22654
imp 22655 89
imp 2743 121
imp 2304 22657
imp 108 706
imp 5015 22659
all 22660
spec 125 5 3038
spec 22661 112 22662
spec 22658 252 22663
mp 5010 22664 3038
+ 19872 1
= 22666 498
imp 22667 89
all 22668
imp 22669 89
= 128 19872
imp 22671 89
all 22672
imp 22673 89
* 51 435
= 2739 22675
imp 22676 89
all 22677
imp 22678 89
+ 22675 1
= 22680 5
imp 22681 89
all 22682
imp 22683 89
imp 22684 2743
imp 22679 22685
spec 8997 15521 8998
spec 22686 252 22687
= 112 15521
imp 13359 2743
spec 110 112 3038
spec 22690 15521 22691
= 1 19872
spec 56 112 3038
refl 15521
law 22695
subst 22693 15521 112 22694 22696
mp 22689 22692 22697
mp 22674 22688 22698
= 22680 639
imp 22700 89
all 22701
imp 22702 89
imp 2743 22703
imp 14261 22704
= 302 634
imp 22706 89
all 22707
imp 22708 89
+ 15518 1
= 22710 1376
imp 22711 89
all 22712
imp 22713 89
imp 108 22714
imp 22709 22715
all 22716
= 22710 148
imp 22718 89
all 22719
imp 22720 89
imp 108 22721
imp 564 22722
all 22723
all 22724
spec 157 51 3038
spec 22725 168 22726
spec 22717 112 22727
spec 22705 112 22728
mp 14257 22729 14270
spec 92 112 3038
mp 7600 22730 22731
mp 22670 22699 22732
mp 22656 22665 22733
mp 22649 22652 22734
mp 531 3038 22735
* 1 22642
+ 22737 127
* 22738 253
+ 22739 5
= 22644 22740
spec 22614 22738 3038
s 541
* 22743 22610
+ 435 22744
* 1 22610
+ 22746 435
* 22747 499
+ 22748 17
= 22745 22749
s 21856
* 21279 583
+ 22752 5
* 22751 22753
+ 583 22754
* 1 22753
+ 22756 583
* 22757 21280
+ 22758 5
= 22755 22759
all 22760
s 21879
* 21314 17
+ 22763 5
* 22762 22764
+ 17 22765
* 1 22764
+ 22767 17
* 22768 21315
+ 22769 5
= 22766 22770
all 22771
all 22772
spec 526 252 3038
spec 22773 127 22774
spec 22761 5 22775
spec 22750 1 22776
mp 22741 22742 22777
intro 22778
mp 22616 22736 22779
intro 22780
mp 22619 3038 22781
= 21934 22624
imp 22783 89
all 22784
imp 22785 89
* 20512 1
= 22787 5
imp 22788 89
all 22789
imp 22790 89
+ 761 5
= 22792 20549
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
imp 20548 22797
imp 22798 89
imp 22791 22799
imp 20556 22800
+ 22752 112
* 22558 22802
= 169 20558
imp 22804 89
all 22805
imp 22806 89
+ 20563 17
= 794 22808
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
imp 22807 22813
imp 22814 89
* 20558 1
= 22816 5
imp 22817 89
all 22818
imp 22819 89
+ 794 5
= 22821 22808
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
imp 22807 22826
imp 22827 89
imp 22820 22828
imp 22815 22829
all 22830
= 169 21068
imp 22832 89
all 22833
imp 22834 89
+ 21073 17
= 894 22836
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
imp 22835 22841
imp 22842 89
* 21068 1
= 22844 5
imp 22845 89
all 22846
imp 22847 89
+ 894 5
= 22849 22836
imp 22850 89
all 22851
imp 22852 89
imp 22853 89
imp 22835 22854
imp 22855 89
imp 22848 22856
imp 22843 22857
all 22858
all 22859
= 1035 533
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
imp 531 22865
imp 22866 89
+ 1035 5
= 22868 533
imp 22869 89
all 22870
imp 22871 89
imp 22872 89
imp 531 22873
imp 22874 89
imp 545 22875
imp 22867 22876
all 22877
all 22878
all 22879
spec 559 583 3038
spec 22880 435 22881
spec 22860 5 22882
spec 22831 1 22883
spec 22801 22803 22884
mp 599 22885 3038
= 21934 22621
imp 22887 89
all 22888
imp 22889 89
* 844 590
s 22891
* 22892 127
s 22893
= 22787 22894
imp 22895 89
all 22896
imp 22897 89
* 22894 5
= 22787 22899
imp 22900 89
all 22901
imp 22902 89
imp 22898 22903
= 22816 17
imp 22905 89
all 22906
imp 22907 89
= 22816 69
imp 22909 89
all 22910
imp 22911 89
imp 22908 22912
all 22913
spec 335 22555 3038
spec 22914 22558 22915
spec 22904 22802 22916
* 6 590
s 22918
* 22919 1
= 22920 22894
imp 22921 89
all 22922
imp 22923 89
imp 2824 22924
spec 22925 5 3038
mp 582 22926 3038
mp 22890 22917 22927
mp 22786 22886 22928
intro 22929
intro 22930
gen 22931
gen 22932
mp 22636 22782 22933
intro 22934
mp 22639 22645 22935
intro 22936
mp 22607 3038 22937
intro 22938
gen 22939
mp 22566 22589 22940
intro 22941
dne 22942
intro 22943
intro 22944
intro 22945
gen 22946
gen 22947
gen 22948
gen 22949
mp 623 22553 22950
intro 22951
mp 531 3038 3038
intro 22953
intro 22954
mp 539 3038 22955
intro 22956
dne 22957
mp 531 3038 22958
mp 537 3038 3038
intro 22960
intro 22961
mp 539 3038 22962
intro 22963
dne 22964
= 3671 22590
imp 22966 89
all 22967
imp 22968 89
= 21856 17
imp 22970 89
all 22971
+ 21320 127
= 1467 22973
imp 22974 89
all 22975
imp 22976 89
* 8 21280
+ 22978 112
= 3671 22979
spec 22975 8 3038
* 18 21315
+ 22982 127
= 4752 22983
* 5 21280
+ 22985 112
subst 17979 583 22986 3038 18088
* 17 21315
+ 22988 127
+ 22989 1
= 22990 22983
* 21315 5
= 1 22992
refl 21856
law 22994
subst 22993 21856 17 3038 22995
subst 9651 17 21856 22996 10398
+ 22989 22992
= 22998 1
* 1 16139
+ 13384 112
+ 16140 23001
+ 5 23002
+ 16667 23003
+ 23000 23004
+ 1 23005
= 1 22983
= 22983 1
+ 16140 13384
+ 5 23009
+ 16667 23010
+ 23000 23011
+ 1 23012
+ 23013 112
+ 16160 13386
+ 17 23015
+ 14086 23016
+ 17374 23017
+ 5 23018
+ 23019 127
= 23020 1
+ 23012 112
+ 1 23022
+ 23018 127
+ 5 23024
= 23025 8
= 23024 1
+ 23011 112
+ 23000 23028
+ 23017 127
+ 17374 23030
+ 17374 1
= 23031 23032
= 23030 1
+ 23010 112
+ 16667 23035
+ 23016 127
+ 14086 23037
+ 14086 1
= 23038 23039
= 23037 1
+ 23009 112
+ 5 23042
+ 23015 127
+ 17 23044
= 23045 25
+ 23015 1
+ 13386 1
+ 16160 23048
= 23047 23049
+ 16297 5
+ 23051 1
+ 16297 8
= 23052 23053
all 23054
spec 23 16140 3038
spec 23055 13384 23056
spec 23050 112 23057
refl 23043
law 23059
subst 23046 23042 23002 23058 23060
+ 23016 1
+ 17 23047
= 23062 23063
+ 112 8
= 159 23065
all 23066
spec 23 5 3038
spec 23067 23009 23068
spec 23064 112 23069
subst 23041 23043 23003 23061 23070
refl 23036
law 23072
subst 23040 23035 23003 23071 23073
+ 23017 1
+ 14086 23062
= 23075 23076
+ 14088 5
+ 23078 1
+ 14088 8
= 23079 23080
all 23081
spec 23 16667 3038
spec 23082 23010 23083
spec 23077 112 23084
subst 23034 23036 23004 23074 23085
refl 23029
law 23087
subst 23033 23028 23004 23086 23088
+ 23018 1
+ 17374 23075
= 23090 23091
+ 17381 5
+ 23093 1
+ 17381 8
= 23094 23095
all 23096
spec 23 23000 3038
spec 23097 23011 23098
spec 23092 112 23099
subst 23027 23029 23005 23089 23100
refl 23023
law 23102
subst 23026 23022 23005 23101 23103
+ 23019 1
+ 5 23090
= 23105 23106
spec 23 1 3038
spec 22 23012 23108
spec 23107 112 23109
subst 23021 23023 23006 23104 23110
= 22983 4449
= 22982 1
+ 16139 435
+ 51 23114
* 13 23115
+ 5 17
+ 16131 583
+ 51 23118
* 23117 23119
= 23120 1
+ 23000 16667
+ 1 23122
+ 23123 23010
+ 17374 14086
+ 5 23125
+ 23126 23016
= 23127 1
+ 23122 23010
+ 1 23129
+ 23125 23016
+ 5 23131
= 23132 8
+ 23125 1
+ 17374 23039
= 23134 23135
spec 23097 16667 23098
spec 23136 23010 23137
refl 23130
law 23139
subst 23133 23129 23012 23138 23140
+ 23126 1
+ 5 23134
= 23142 23143
spec 22 23122 23108
spec 23144 23010 23145
subst 23128 23130 23013 23141 23146
* 1 23115
* 5 23115
+ 23148 23149
* 5 23119
* 17 23119
+ 23151 23152
= 23153 1
+ 23123 23149
+ 23126 23152
= 23156 23142
= 23152 1
* 5 23114
+ 13253 23159
* 17 51
* 17 23118
+ 23161 23162
= 23163 1
+ 5 23159
+ 17 23162
= 23166 25
+ 16131 1
* 17 23168
+ 16160 70
= 23169 23170
spec 17322 16139 17323
spec 23171 435 23172
refl 23165
law 23174
subst 23167 23159 23009 23173 23175
+ 1 23162
= 23163 23177
spec 53 5 3038
refl 23160
law 23180
subst 23178 13253 5 23179 23181
subst 23164 23165 23010 23176 23182
* 17 302
+ 23161 70
= 23184 23185
spec 17322 51 17323
spec 23186 23114 23187
subst 23158 23160 23010 23183 23188
refl 23155
law 23190
subst 23157 23149 23010 23189 23191
+ 1 23152
= 23153 23193
= 23151 1
* 1 23114
+ 52 23196
* 5 23118
+ 13253 23198
= 23199 1
+ 1 23196
+ 5 23198
= 23202 8
* 5 23168
+ 17374 59
= 23204 23205
spec 74 1 3038
spec 73 16139 23207
spec 23206 435 23208
refl 23201
law 23210
subst 23203 23196 23122 23209 23211
+ 1 23198
= 23199 23213
refl 23197
law 23215
subst 23214 52 1 13256 23216
subst 23200 23201 23123 23212 23217
* 5 302
+ 13253 59
= 23219 23220
spec 73 51 23207
spec 23221 23114 23222
subst 23195 23197 23123 23218 23223
refl 23150
law 23225
subst 23194 23148 23123 23224 23226
subst 23154 23155 23124 23192 23227
* 23117 1
+ 59 70
= 23229 23230
spec 80 1 3038
spec 79 5 23232
spec 23231 23115 23233
subst 23121 23150 23124 23228 23234
subst 23121 23124 23013 23147 23235
* 13 21280
* 23117 21315
= 23238 23229
= 21315 1
+ 23114 51
+ 23118 51
= 23242 1
+ 16139 9482
+ 16131 302
+ 51 23168
= 23245 23246
+ 16162 8
+ 16162 1
+ 5 23249
= 23248 23250
all 23251
spec 34 16139 3038
spec 23252 51 23253
spec 23247 435 23254
+ 16139 9492
+ 16131 9494
= 23257 23168
refl 23256
law 23259
subst 23258 9492 9482 9500 23260
+ 23118 1
+ 16131 1104
= 23262 23263
+ 16162 5
+ 23265 1
= 23266 23248
all 23267
spec 23 16139 3038
spec 23268 435 23269
spec 23264 51 23270
subst 23243 23256 23244 23261 23271
subst 23243 23244 23115 23255 23272
s 23114
= 1 23242
+ 23114 0
s 23276
+ 23118 0
s 23278
= 23279 193
add0 23114
law 23281
refl 23277
law 23283
subst 23280 23276 23114 23282 23284
addS 23114 0
law 23286
subst 23243 23277 23274 23285 23287
refl 23241
law 23289
subst 23275 23241 23274 23288 23290
= 21315 193
= 21314 1
+ 51 127
* 23294 435
* 9482 583
= 23296 1
+ 435 16139
spec 9498 16139 9499
+ 22675 16139
* 51 583
+ 23301 16131
+ 1 16131
= 23302 23303
spec 56 435 3038
refl 23300
law 23306
subst 23304 22675 435 23305 23307
= 17329 17331
spec 15582 127 15583
spec 23309 435 23310
subst 23297 23300 23298 23308 23311
subst 23297 23298 23114 23299 23312
= 21314 13377
= 634 1
+ 127 51
spec 4454 51 4455
= 1 9492
= 9492 1
= 15327 193
add0 127
law 23321
refl 8697
law 23323
subst 23320 2980 127 23322 23324
addS 127 0
law 23326
subst 23319 8697 632 23325 23327
refl 23316
law 23329
subst 23318 23316 632 23328 23330
subst 23315 23316 23294 23317 23331
refl 21279
law 23333
subst 23314 632 23294 23332 23334
subst 23293 23295 23114 23313 23335
refl 21280
law 23337
subst 23292 21279 23114 23336 23338
subst 23240 23274 23241 23291 23339
subst 23240 23241 23115 23273 23340
refl 23237
law 23342
subst 23239 21280 23115 23341 23343
= 22982 21320
spec 22535 1 22536
refl 22978
law 23347
subst 23345 8 13 23346 23348
subst 23113 23237 23116 23344 23349
subst 23113 23116 23013 23236 23350
refl 22979
law 23352
subst 23112 22978 23013 23351 23353
subst 23008 23014 23006 23111 23354
subst 23007 22979 23006 23355 23353
+ 23003 23123
+ 13386 127
+ 16160 23358
+ 17 23359
+ 23360 23126
= 23361 1
+ 16667 23002
+ 23000 23363
+ 1 23364
+ 5 23365
+ 14086 23359
+ 17374 23367
+ 5 23368
+ 17 23369
= 23370 1
+ 5 23364
+ 1 23372
+ 17 23368
+ 5 23374
= 23375 8
= 23374 1
+ 5 23363
+ 23000 23378
+ 17 23367
+ 17374 23380
= 23381 23032
+ 17 23039
+ 14086 25
= 23383 23384
+ 5 113
= 23065 23386
all 23387
spec 34 5 3038
spec 23388 16667 23389
spec 23385 23002 23390
refl 23379
law 23392
subst 23382 23378 23004 23391 23393
+ 17 23032
+ 17374 25
= 23395 23396
spec 23388 23000 23389
spec 23397 23363 23398
subst 23377 23379 23005 23394 23399
refl 23373
law 23401
subst 23376 23372 23005 23400 23402
spec 23388 1 23389
spec 32 23364 23404
subst 23371 23373 23006 23403 23405
+ 23002 23123
+ 5 23407
+ 23359 23126
+ 17 23409
= 23410 25
= 23409 1
+ 16667 23001
+ 23000 23413
+ 1 23414
+ 16140 23415
+ 14086 23358
+ 17374 23417
+ 5 23418
+ 16160 23419
= 23420 1
+ 16140 23414
+ 1 23422
+ 16160 23418
+ 5 23424
= 23425 8
= 23424 1
+ 16140 23413
+ 23000 23428
+ 16160 23417
+ 17374 23430
= 23431 23032
+ 16160 23039
+ 16160 1
+ 14086 23434
= 23433 23435
+ 16297 1
+ 5 23437
= 23053 23438
all 23439
spec 34 16140 3038
spec 23440 16667 23441
spec 23436 23001 23442
refl 23429
law 23444
subst 23432 23428 23363 23443 23445
+ 16160 23032
+ 17374 23434
= 23447 23448
spec 23440 23000 23441
spec 23449 23413 23450
subst 23427 23429 23364 23446 23451
refl 23423
law 23453
subst 23426 23422 23364 23452 23454
+ 16160 8
+ 5 23434
= 23456 23457
spec 23440 1 23441
spec 23458 23414 23459
subst 23421 23423 23365 23455 23460
+ 23001 23123
+ 16140 23462
+ 23358 23126
+ 16160 23464
= 23465 23434
= 23464 1
+ 16667 112
+ 23000 23468
+ 1 23469
+ 13384 23470
+ 14086 127
+ 17374 23472
+ 5 23473
+ 13386 23474
= 23475 1
+ 13384 23469
+ 1 23477
+ 13386 23473
+ 5 23479
= 23480 8
= 23479 1
+ 13384 23468
+ 23000 23483
+ 13386 23472
+ 17374 23485
= 23486 23032
+ 13386 23039
+ 14086 23048
= 23488 23489
+ 15611 8
+ 5 15627
= 23491 23492
all 23493
spec 34 13384 3038
spec 23494 16667 23495
spec 23490 112 23496
refl 23484
law 23498
subst 23487 23483 23413 23497 23499
+ 13386 23032
+ 17374 23048
= 23501 23502
spec 23494 23000 23495
spec 23503 23468 23504
subst 23482 23484 23414 23500 23505
refl 23478
law 23507
subst 23481 23477 23414 23506 23508
+ 13386 8
+ 5 23048
= 23510 23511
spec 23494 1 23495
spec 23512 23469 23513
subst 23476 23478 23415 23509 23514
+ 112 23123
+ 13384 23516
+ 127 23126
+ 13386 23518
= 23519 23048
= 23518 1
+ 112 23122
+ 1 23522
+ 127 23125
+ 5 23524
= 23525 8
= 23524 1
+ 112 16667
+ 23000 23528
+ 127 14086
+ 17374 23530
= 23531 23032
spec 4756 16667 4757
refl 23529
law 23534
subst 23532 23528 23468 23533 23535
+ 127 23032
+ 17374 128
= 23537 23538
spec 4770 23000 4771
spec 23539 16667 23540
subst 23527 23529 23469 23536 23541
refl 23523
law 23543
subst 23526 23522 23469 23542 23544
spec 4770 1 4771
spec 9487 23122 23546
subst 23521 23523 23470 23545 23547
refl 23517
law 23549
subst 23520 23516 23470 23548 23550
+ 23358 1
+ 13386 128
= 23552 23553
+ 15611 5
+ 23555 1
= 23556 23491
all 23557
spec 23 13384 3038
spec 23558 112 23559
spec 23554 23123 23560
subst 23467 23517 23471 23551 23561
subst 23467 23471 23415 23515 23562
refl 23463
law 23564
subst 23466 23462 23415 23563 23565
+ 23359 1
+ 16160 23552
= 23567 23568
spec 23055 23001 23056
spec 23569 23123 23570
subst 23412 23463 23416 23566 23571
subst 23412 23416 23365 23461 23572
refl 23408
law 23574
subst 23411 23407 23365 23573 23575
+ 23360 1
+ 17 23567
= 23577 23578
spec 23067 23002 23068
spec 23579 23123 23580
subst 23362 23408 23366 23576 23581
subst 23362 23366 23006 23406 23582
+ 23003 21856
+ 23360 22992
= 23585 23577
= 22992 1
* 23115 1
* 23119 5
= 23589 1
* 23114 1
+ 55 23591
* 23118 5
+ 233 23593
= 23594 1
+ 1 23591
+ 5 23593
= 23597 8
= 23593 1
* 16139 1
+ 23600 16675
* 16131 5
+ 23602 14094
= 23603 1
+ 23000 16675
+ 17374 14094
= 23606 23032
refl 23605
law 23608
subst 23607 16675 16667 16680 23609
= 23603 17338
= 23602 1
* 127 16667
* 435 14086
= 23614 1
* 16716 435
* 13384 1
* 5 16675
= 23617 23618
spec 85 127 16672
spec 23619 435 23620
* 6144 435
* 7614 583
= 23623 13377
= 16675 16667
spec 66 127 3038
spec 23625 1 23626
refl 23622
law 23628
subst 23624 6144 16716 23627 23629
= 1 23623
spec 17054 1 17055
spec 16623 435 23632
subst 23631 23622 23613 23633 23629
subst 23615 23622 23616 23630 23634
subst 23615 23616 23000 23621 23635
* 127 16675
* 435 14094
= 23638 16675
refl 23637
law 23640
subst 23639 16675 16667 16680 23641
spec 17547 1 17548
subst 23612 23637 23613 23642 23643
subst 23612 23613 23000 23636 23644
refl 23601
law 23646
subst 23611 23600 23000 23645 23647
subst 23604 23605 23122 23610 23648
* 23118 1
+ 17545 13351
= 23650 23651
* 23265 1
+ 17571 59
= 23653 23654
all 23655
spec 80 16139 3038
spec 23656 435 23657
spec 23652 1 23658
subst 23599 23601 23122 23649 23659
refl 23596
law 23661
subst 23598 23591 23122 23660 23662
+ 1 23593
= 23594 23664
refl 23592
law 23666
subst 23665 55 1 17340 23667
subst 23595 23596 23123 23663 23668
* 23119 1
+ 55 23650
= 23670 23671
spec 15582 23114 15583
spec 23672 1 23673
subst 23590 23592 23123 23669 23674
= 22992 64
subst 23676 21280 23115 23341 22995
subst 23587 23588 23123 23675 23677
refl 23584
law 23679
subst 23586 21856 23123 23678 23680
+ 1 22992
= 22998 23682
= 22989 1
= 22989 4449
= 22988 1
= 22988 70
refl 22985
law 23688
subst 23687 21280 23115 23341 23689
subst 23686 23149 23010 23189 23690
refl 22986
law 23692
subst 23685 22985 23010 23691 23693
subst 23684 23035 23003 23071 23694
+ 22986 21856
refl 23696
law 23697
subst 23683 22986 23003 23695 23698
subst 22999 23584 23357 23681 23699
subst 22999 23357 23006 23583 23700
subst 22999 23006 22979 23356 23701
subst 22991 21856 17 22997 23702
subst 22984 22986 583 22987 23703
mp 22980 22981 23704
intro 23705
mp 22977 3038 23706
intro 23707
gen 23708
mp 22972 3038 23709
intro 23710
dne 23711
mp 22969 3038 23712
intro 23713
gen 23714
mp 536 22965 23715
intro 23716
dne 23717
mp 550 22959 23718
intro 23719
intro 23720
intro 23721
gen 23722
gen 23723
gen 23724
gen 23725
gen 23726
mp 560 22952 23727
intro 23728
+ 6056 17
* 737 23730
+ 112 23731
= 23732 1
* 1 13370
* 112 112
* 17 23735
* 1 23736
+ 17 13370
+ 5 23738
+ 23737 23739
+ 23734 23740
+ 16127 23741
+ 64 23742
* 5 23730
+ 23744 112
* 23745 632
+ 23746 17
= 1 23747
= 23747 1
+ 23737 23738
+ 23734 23750
+ 16127 23751
+ 64 23752
+ 23753 5
* 112 127
* 5 23755
* 127 127
* 112 23757
* 5 23758
+ 112 23755
+ 23759 23760
+ 23756 23761
+ 16173 23762
+ 13368 23763
+ 23764 17
= 23765 1
+ 23752 5
+ 64 23767
+ 23763 17
+ 13368 23769
= 23770 16891
= 23769 1
+ 23751 5
+ 16127 23773
+ 23762 17
+ 16173 23775
= 23776 16202
= 23775 1
+ 23750 5
+ 23734 23779
+ 23761 17
+ 23756 23781
+ 23756 1
= 23782 23783
= 23781 1
+ 23738 5
+ 23737 23786
+ 23760 17
+ 23759 23788
+ 23759 1
= 23789 23790
= 23788 1
+ 5 13370
+ 17 23793
+ 112 25
+ 17 113
= 23795 23796
spec 9488 5 9489
spec 23797 13370 23798
+ 17 16869
+ 23755 17
+ 112 23801
= 23802 113
+ 23755 1
+ 1 23755
= 23804 23805
spec 15 13370 3038
spec 23806 5 23807
refl 23800
law 23809
subst 23803 16869 23793 23808 23810
+ 23760 1
+ 112 23804
= 23812 23813
spec 9509 13370 9510
spec 23814 5 23815
subst 23792 23800 23794 23811 23816
subst 23792 23794 23739 23799 23817
refl 23787
law 23819
subst 23791 23786 23739 23818 23820
+ 23761 1
+ 23759 23812
= 23822 23823
* 435 435
* 127 23825
* 17 23826
+ 23827 5
+ 23828 1
+ 23827 8
= 23829 23830
all 23831
spec 23 23737 3038
spec 23832 23738 23833
spec 23824 5 23834
subst 23785 23787 23740 23821 23835
refl 23780
law 23837
subst 23784 23779 23740 23836 23838
+ 23762 1
+ 23756 23822
= 23840 23841
* 17 16139
+ 23843 5
+ 23844 1
+ 23843 8
= 23845 23846
all 23847
spec 23 23734 3038
spec 23848 23750 23849
spec 23842 5 23850
subst 23778 23780 23741 23839 23851
refl 23774
law 23853
subst 23777 23773 23741 23852 23854
+ 23763 1
+ 16173 23840
= 23856 23857
spec 16578 23751 16579
spec 23858 5 23859
subst 23772 23774 23742 23855 23860
refl 23768
law 23862
subst 23771 23767 23742 23861 23863
+ 23764 1
+ 13368 23856
= 23865 23866
spec 17799 23752 17800
spec 23867 5 23868
subst 23766 23768 23743 23864 23869
= 23747 42
= 23746 1
+ 23734 17
+ 64 23873
* 23874 9542
+ 23756 112
+ 13368 23876
* 23877 23294
= 23878 1
+ 64 16127
+ 23880 23751
+ 13368 16173
+ 23882 1
+ 13368 16202
= 23883 23884
spec 17799 16127 17800
spec 23885 23751 23886
* 64 9542
* 23873 9542
+ 23888 23889
* 13368 23294
* 23876 23294
+ 23891 23892
= 23893 1
+ 23880 23889
+ 23882 23892
= 23896 23883
= 23892 1
+ 23734 23737
+ 23899 23738
+ 23756 23759
+ 23901 1
+ 23756 23790
= 23902 23903
spec 23848 23737 23849
spec 23904 23738 23905
* 23734 9542
* 17 9542
+ 23907 23908
* 23756 23294
* 112 23294
+ 23910 23911
= 23912 1
+ 23899 23908
+ 23901 23911
= 23915 23902
= 23911 1
+ 23161 13370
* 112 51
+ 23919 23755
= 23920 23805
spec 53 17 3038
refl 23918
law 23923
subst 23921 23161 17 23922 23924
* 112 302
+ 23919 324
= 23926 23927
* 127 8
+ 7601 6144
= 23929 23930
all 23931
spec 74 17 3038
spec 23932 51 23933
spec 23928 112 23934
subst 23917 23918 23738 23925 23935
refl 23914
law 23937
subst 23916 23908 23738 23936 23938
+ 1 23911
= 23912 23940
= 23910 1
* 23734 51
* 23734 112
+ 23943 23944
* 23756 51
* 23756 127
+ 23946 23947
= 23948 1
+ 23734 23944
+ 23756 23947
= 23951 23783
= 23947 1
* 13370 112
* 1 23954
* 23755 127
* 5 23956
= 23957 59
* 23755 1
* 112 6144
= 23959 23960
* 7601 1
* 127 59
= 23962 23963
all 23964
spec 86 17 3038
spec 23965 112 23966
spec 23961 112 23967
refl 23955
law 23969
subst 23958 23954 23736 23968 23970
* 23756 1
* 5 23959
= 23972 23973
spec 85 13370 16672
spec 23974 112 23975
subst 23953 23955 23737 23971 23976
refl 23950
law 23978
subst 23952 23944 23737 23977 23979
+ 1 23947
= 23948 23981
spec 53 23734 3038
refl 23945
law 23984
subst 23982 23943 23734 23983 23985
subst 23949 23950 23899 23980 23986
* 23756 302
+ 23946 23972
= 23988 23989
* 23843 8
* 23843 5
* 23843 1
+ 23992 23993
= 23991 23994
all 23995
spec 74 23734 3038
spec 23996 51 23997
spec 23990 112 23998
subst 23942 23945 23899 23987 23999
refl 23909
law 24001
subst 23941 23907 23899 24000 24002
subst 23913 23914 23900 23939 24003
* 23876 1
+ 23972 324
= 24005 24006
* 23844 1
+ 23993 59
= 24008 24009
all 24010
spec 80 23734 3038
spec 24011 17 24012
spec 24007 9542 24013
subst 23898 23909 23900 24004 24014
subst 23898 23900 23751 23906 24015
refl 23895
law 24017
subst 23897 23889 23751 24016 24018
+ 1 23892
= 23893 24020
= 23891 1
* 64 51
+ 24023 16816
* 13368 51
+ 24025 16819
= 24026 1
+ 64 16816
+ 13368 16819
= 24029 16891
refl 24028
law 24031
subst 24030 16816 16127 16861 24032
+ 1 16819
= 24026 24034
spec 53 64 3038
refl 24024
law 24037
subst 24035 24023 64 24036 24038
subst 24027 24028 23880 24033 24039
* 13368 302
+ 24025 16857
= 24041 24042
spec 17762 51 17763
spec 24043 112 24044
subst 24022 24024 23880 24040 24045
refl 23890
law 24047
subst 24021 23888 23880 24046 24048
subst 23894 23895 23881 24019 24049
* 23877 1
+ 16857 24005
= 24051 24052
spec 16873 23873 16874
spec 24053 9542 24054
subst 23879 23890 23881 24050 24055
subst 23879 23881 23753 23887 24056
* 23874 369
* 23877 632
= 24059 24051
= 632 1
spec 4756 51 4757
= 1 23316
= 23316 1
= 8697 193
refl 9572
law 24066
subst 24065 5070 112 8913 24067
addS 112 0
law 24069
subst 24064 9572 369 24068 24070
refl 9568
law 24072
subst 24063 9568 369 24071 24073
subst 24061 9568 9542 24062 24074
refl 24058
law 24076
subst 24060 369 9542 24075 24077
* 1 632
= 23746 24079
= 23745 1
+ 64 23734
+ 24082 17
+ 13368 23756
+ 24084 1
+ 13368 23783
= 24085 24086
spec 17799 23734 17800
spec 24087 17 24088
= 23745 4752
= 23744 1
* 1 23793
* 5 25
+ 13368 59
= 24093 24094
spec 73 5 23207
spec 24095 13370 24096
= 23744 59
= 23730 1
= 23730 42
= 6144 16716
spec 66 112 3038
spec 24101 17 24102
refl 516
law 24104
subst 24100 419 13370 24103 24105
subst 24099 16869 23793 23808 24106
refl 519
law 24108
subst 24098 516 23793 24107 24109
subst 24091 24092 24082 24097 24110
refl 520
law 24112
subst 24090 519 24082 24111 24113
subst 24081 24083 23874 24089 24114
refl 521
law 24116
subst 24080 520 23874 24115 24117
subst 23872 24058 23875 24078 24118
subst 23872 23875 23753 24057 24119
refl 522
law 24121
subst 23871 521 23753 24120 24122
subst 23749 23754 23743 23870 24123
subst 23748 522 23743 24124 24122
+ 23737 23793
+ 23734 24126
+ 16127 24127
+ 64 24128
+ 17 24129
+ 17 23755
+ 23759 24131
+ 23756 24132
+ 16173 24133
+ 13368 24134
+ 112 24135
= 24136 1
+ 17 24128
+ 64 24138
+ 112 24134
+ 13368 24140
= 24141 16891
= 24140 1
+ 17 24127
+ 16127 24144
+ 112 24133
+ 16173 24146
= 24147 16202
= 24146 1
+ 17 24126
+ 23734 24150
+ 112 24132
+ 23756 24152
= 24153 23783
= 24152 1
+ 23737 23794
+ 112 24131
+ 23759 24157
= 24158 23790
refl 24156
law 24160
subst 24159 23794 23739 23799 24161
+ 112 23790
+ 23759 113
= 24163 24164
spec 9488 23737 9489
spec 24165 23793 24166
subst 24155 24156 23740 24162 24167
refl 24151
law 24169
subst 24154 24150 23740 24168 24170
+ 112 23783
+ 23756 113
= 24172 24173
spec 9488 23734 9489
spec 24174 24126 24175
subst 24149 24151 23741 24171 24176
refl 24145
law 24178
subst 24148 24144 23741 24177 24179
+ 112 16202
+ 16173 113
= 24181 24182
spec 9488 16127 9489
spec 24183 24127 24184
subst 24143 24145 23742 24180 24185
refl 24139
law 24187
subst 24142 24138 23742 24186 24188
+ 112 16891
+ 13368 113
= 24190 24191
spec 9488 64 9489
spec 24192 24128 24193
subst 24137 24139 23743 24189 24194
= 23732 113
= 23731 1
+ 1 13399
+ 51 24198
* 24199 23793
+ 5 16137
+ 51 24201
* 24202 24131
= 24203 1
+ 16127 23899
+ 64 24205
+ 23793 24206
+ 16173 23901
+ 13368 24208
+ 24131 24209
= 24210 1
+ 23737 13370
+ 23734 24212
+ 16127 24213
+ 64 24214
+ 5 24215
+ 23759 23755
+ 23756 24217
+ 16173 24218
+ 13368 24219
+ 17 24220
= 24221 1
+ 5 24214
+ 64 24223
+ 17 24219
+ 13368 24225
= 24226 16891
= 24225 1
+ 5 24213
+ 16127 24229
+ 17 24218
+ 16173 24231
= 24232 16202
= 24231 1
+ 5 24212
+ 23734 24235
+ 17 24217
+ 23756 24237
= 24238 23783
+ 17 23790
+ 23759 25
= 24240 24241
spec 23388 23737 23389
spec 24242 13370 24243
refl 24236
law 24245
subst 24239 24235 24126 24244 24246
+ 17 23783
+ 23756 25
= 24248 24249
spec 23388 23734 23389
spec 24250 24212 24251
subst 24234 24236 24127 24247 24252
refl 24230
law 24254
subst 24233 24229 24127 24253 24255
+ 17 16202
+ 16173 25
= 24257 24258
spec 23388 16127 23389
spec 24259 24213 24260
subst 24228 24230 24128 24256 24261
refl 24224
law 24263
subst 24227 24223 24128 24262 24264
+ 17 16891
+ 13368 25
= 24266 24267
spec 23388 64 23389
spec 24268 24214 24269
subst 24222 24224 24129 24265 24270
+ 13370 24206
+ 5 24272
+ 23755 24209
+ 17 24274
= 24275 25
= 24274 1
+ 13370 24205
+ 64 24278
+ 23755 24208
+ 13368 24280
= 24281 16891
= 24280 1
+ 13370 23899
+ 16127 24284
+ 23755 23901
+ 16173 24286
= 24287 16202
= 24286 1
+ 13370 23737
+ 23734 24290
+ 23755 23759
+ 23756 24292
= 24293 23783
spec 23806 23737 23807
refl 24291
law 24296
subst 24294 24290 24212 24295 24297
+ 23755 23783
+ 23756 23804
= 24299 24300
+ 16139 8
+ 16139 1
+ 5 24303
= 24302 24304
all 24305
spec 34 13370 3038
spec 24306 23734 24307
spec 24301 23737 24308
subst 24289 24291 24213 24298 24309
refl 24285
law 24311
subst 24288 24284 24213 24310 24312
+ 23755 16202
+ 16173 23804
= 24314 24315
spec 24306 16127 24307
spec 24316 23899 24317
subst 24283 24285 24214 24313 24318
refl 24279
law 24320
subst 24282 24278 24214 24319 24321
+ 23755 16891
+ 13368 23804
= 24323 24324
spec 24306 64 24307
spec 24325 24205 24326
subst 24277 24279 24215 24322 24327
refl 24273
law 24329
subst 24276 24272 24215 24328 24330
+ 24131 1
+ 17 23804
= 24332 24333
spec 23067 13370 23068
spec 24334 24206 24335
subst 24211 24273 24216 24331 24336
subst 24211 24216 24129 24271 24337
* 51 23793
* 24198 23793
+ 24339 24340
* 51 24131
* 24201 24131
+ 24342 24343
= 24344 1
+ 23793 24340
+ 24131 24343
= 24347 24332
= 24343 1
+ 16127 23737
+ 24082 24350
+ 16173 23759
+ 24084 24352
= 24353 1
+ 23734 24350
+ 64 24355
+ 23756 24352
+ 13368 24357
= 24358 16891
+ 23756 16202
+ 16173 23783
= 24360 24361
+ 23843 1
+ 5 24363
= 23846 24364
all 24365
spec 34 23734 3038
spec 24366 16127 24367
spec 24362 23737 24368
refl 24356
law 24370
subst 24359 24355 24205 24369 24371
spec 24087 24350 24088
subst 24354 24356 24206 24372 24373
* 13399 23793
+ 24092 24375
* 5 24131
* 16137 24131
+ 24377 24378
= 24379 1
+ 24082 24375
+ 24084 24378
= 24382 24085
= 24378 1
* 13399 5
* 13399 13370
+ 24385 24386
* 16137 17
* 16137 23755
+ 24388 24389
= 24390 1
+ 16127 24386
+ 16173 24389
= 24393 16202
= 24389 1
* 112 13370
* 1 24396
* 127 23755
* 5 24398
= 24399 59
= 24398 1
* 419 112
* 6056 127
= 24403 16716
refl 24402
law 24405
subst 24404 419 13370 24103 24406
= 1 24403
* 6056 1
* 127 324
= 24409 24410
spec 16624 17 16625
spec 24411 112 24412
subst 24408 24402 24396 24413 24406
subst 24401 24402 23954 24407 24414
subst 24401 23954 23736 23968 24415
refl 24397
law 24417
subst 24400 24396 23736 24416 24418
* 16137 1
* 5 6144
= 24420 24421
spec 85 112 16672
spec 24422 13370 24423
subst 24395 24397 23737 24419 24424
refl 24392
law 24426
subst 24394 24386 23737 24425 24427
+ 1 24389
= 24390 24429
= 24388 1
* 1 148
* 5 146
= 24433 59
spec 24101 5 24102
refl 24432
law 24436
subst 24434 148 16126 24435 24437
spec 24422 5 24423
subst 24431 24432 16127 24438 24439
refl 24387
law 24441
subst 24430 24385 16127 24440 24442
subst 24391 24392 24350 24428 24443
* 16137 25
+ 24388 24420
= 24445 24446
* 13363 8
* 13363 5
* 13363 1
+ 24449 24450
= 24448 24451
all 24452
spec 74 13399 3038
spec 24453 5 24454
spec 24447 13370 24455
subst 24384 24387 24350 24444 24456
refl 24381
law 24458
subst 24383 24375 24350 24457 24459
+ 1 24378
= 24379 24461
refl 24376
law 24463
subst 24462 24092 24082 24097 24464
subst 24380 24381 24351 24460 24465
* 24201 1
+ 59 24420
= 24467 24468
spec 79 13399 23232
spec 24469 23793 24470
subst 24349 24376 24351 24466 24471
subst 24349 24351 24206 24374 24472
refl 24346
law 24474
subst 24348 24340 24206 24473 24475
+ 1 24343
= 24344 24477
= 24342 1
* 51 13370
+ 233 24480
* 51 23755
+ 15518 24482
= 24483 1
+ 5 24480
+ 17 24482
= 24486 25
spec 56 13370 3038
refl 24485
law 24489
subst 24487 24480 13370 24488 24490
+ 1 24482
= 24483 24492
refl 24481
law 24494
subst 24493 233 5 16960 24495
subst 24484 24485 23793 24491 24496
* 51 25
+ 15518 55
= 24498 24499
spec 16793 5 16794
spec 24500 13370 24501
subst 24479 24481 23793 24497 24502
refl 24341
law 24504
subst 24478 24339 23793 24503 24505
subst 24345 24346 24207 24476 24506
* 24202 1
+ 55 24467
= 24508 24509
spec 15582 24198 15583
spec 24510 23793 24511
subst 24204 24341 24207 24507 24512
subst 24204 24207 24129 24338 24513
* 24199 516
* 24202 23730
= 24516 24508
refl 24515
law 24518
subst 24517 516 23793 24107 24519
* 1 23730
= 23731 24521
= 737 1
+ 24198 51
+ 24201 51
= 24525 1
+ 51 13399
+ 1 24527
+ 5 302
= 24529 15227
spec 34 1 3038
spec 33 51 24531
spec 24530 13399 24532
+ 13399 51
+ 1 24534
+ 16137 51
+ 5 24536
= 24537 8
+ 16137 1
+ 1 16137
= 24539 24540
spec 15 13399 3038
spec 24541 51 24542
refl 24535
law 24544
subst 24538 24534 24527 24543 24545
+ 24201 1
+ 5 24539
= 24547 24548
spec 22 13399 23108
spec 24549 51 24550
subst 24526 24535 24528 24546 24551
subst 24526 24528 24199 24533 24552
s 24198
= 1 24525
+ 24198 0
s 24556
+ 24201 0
s 24558
= 24559 193
add0 24198
law 24561
refl 24557
law 24563
subst 24560 24556 24198 24562 24564
addS 24198 0
law 24566
subst 24526 24557 24554 24565 24567
refl 24524
law 24569
subst 24555 24524 24554 24568 24570
= 737 193
= 639 1
* 9542 1
* 23294 5
= 24575 1
+ 55 324
+ 233 7601
= 24578 1
+ 1 324
+ 5 7601
= 24581 8
spec 24101 1 24102
refl 24580
law 24584
subst 24582 324 13399 24583 24585
+ 1 7601
= 24578 24587
refl 24577
law 24589
subst 24588 55 1 17340 24590
subst 24579 24580 24198 24586 24591
* 23294 1
+ 55 6144
= 24593 24594
spec 15582 112 15583
spec 24595 1 24596
subst 24576 24577 24198 24592 24597
= 639 64
refl 374
law 24600
subst 24599 369 9542 24075 24601
subst 24573 24574 24198 24598 24602
refl 515
law 24604
subst 24572 374 24198 24603 24605
subst 24523 24554 24524 24571 24606
subst 24523 24524 24199 24553 24607
refl 517
law 24609
subst 24522 515 24199 24608 24610
subst 24197 24515 24200 24520 24611
subst 24197 24200 24129 24514 24612
refl 518
law 24614
subst 24196 517 24129 24613 24615
subst 23733 24130 23743 24195 24616
subst 23733 23743 522 24125 24617
gen 24618
gen 24619
gen 24620
gen 24621
mp 527 23729 24622
intro 24623
imp 494 22562
all 24625
imp 24626 89
all 24627
imp 24628 89
imp 204 24629
all 24630
spec 24630 1 3038
mp 92 24632 4022
intro 24633
imp 373 22562
all 24635
imp 24636 89
all 24637
imp 24638 89
imp 450 24639
imp 24630 24640
all 24641
imp 1230 505
all 24643
imp 24644 89
all 24645
imp 24646 89
imp 97 24647
ind 24630
* 6 112
s 24650
* 24651 1
* 253 0
s 24653
= 24652 24654
imp 24655 89
all 24656
imp 24657 89
imp 1230 24658
all 24659
spec 24645 0 3038
spec 181 1 3038
imp 97 186
imp 251 24663
all 19566
spec 125 193 3038
spec 24665 0 24666
spec 24664 1 24667
mp 1230 24668 3038
mp 97 24669 11688
mp 180 24662 24670
intro 24671
dne 24672
intro 24673
gen 24674
mp 24660 24661 24675
intro 24676
intro 24677
mp 24648 24649 24678
spec 21815 5 21816
mp 102 24680 21818
mp 450 24681 3038
mp 204 3038 24682
* 21315 17
s 24684
= 22572 24685
imp 24686 89
all 24687
imp 24688 89
imp 12851 24689
all 24690
imp 24691 89
all 24692
imp 24693 89
* 455 5
= 24695 22751
imp 24696 89
all 24697
imp 24698 89
imp 24699 89
all 24700
* 585 5
= 24702 22762
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
all 24707
imp 24708 89
imp 2578 24709
imp 7600 24710
imp 21313 24711
imp 21306 24712
imp 20890 21363
imp 315 24714
all 24715
* 756 5
s 22787
= 24717 24718
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 450 24725
imp 5525 24726
imp 24716 24727
imp 21359 24728
all 24729
= 302 590
imp 24731 89
all 24732
imp 24733 89
= 59 761
imp 24735 89
all 24736
imp 24737 89
imp 434 24738
imp 315 24739
all 24740
* 789 5
* 20632 1
s 24743
= 24742 24744
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
all 24749
imp 24750 89
imp 450 24751
imp 446 24752
imp 24741 24753
imp 24734 24754
all 24755
all 24756
spec 471 112 3038
spec 24757 17 24758
spec 24730 17 24759
spec 24713 5 24760
mp 430 24761 3038
mp 442 24762 3038
mp 7596 24763 7636
mp 811 24764 3038
= 7 634
imp 24766 89
all 24767
imp 24768 89
* 22892 17
s 24770
= 22920 24771
imp 24772 89
all 24773
imp 24774 89
imp 24769 24775
all 24776
imp 24777 89
all 24778
imp 24779 89
= 7 844
imp 24781 89
all 24782
imp 24783 89
* 21568 1
* 21599 17
s 24786
= 24785 24787
imp 24788 89
all 24789
imp 24790 89
imp 24784 24791
all 24792
imp 24793 89
all 24794
imp 24795 89
* 127 24771
+ 24797 17
* 22892 24798
s 24799
= 22920 24800
imp 24801 89
all 24802
imp 24803 89
imp 24769 24804
all 24805
* 17 22751
+ 24807 1
spec 24794 24808 3038
* 789 1
= 24810 5
imp 24811 89
all 24812
imp 24813 89
s 22992
* 22621 24815
* 112 24815
+ 24817 5
* 21315 24818
s 24819
= 1 24800
* 22892 1
s 24822
* 127 24823
+ 24824 1
* 22892 24825
s 24826
* 22894 24823
= 24827 24828
* 21599 1
s 24830
* 5 24831
+ 24832 1
* 21599 24833
s 24834
* 21599 5
s 24836
* 24837 24831
= 24835 24838
all 24839
spec 482 21315 3038
spec 24840 112 24841
spec 24829 5 24842
refl 24820
law 24844
subst 24821 24820 24816 24843 24845
imp 7871 89
* 22894 24771
= 22920 24848
imp 24849 89
all 24850
imp 24851 89
* 21599 435
s 24853
= 24810 24854
imp 24855 89
all 24856
imp 24857 89
* 24854 5
= 24810 24859
imp 24860 89
all 24861
imp 24862 89
imp 24858 24863
= 22844 17
imp 24865 89
all 24866
imp 24867 89
= 22844 69
imp 24869 89
all 24870
imp 24871 89
imp 24868 24872
all 24873
* 193 583
s 24875
spec 335 24876 3038
spec 24874 22621 24877
spec 24864 24815 24878
= 24785 24854
imp 24880 89
all 24881
imp 24882 89
imp 2824 24883
spec 24884 1 3038
spec 209 127 22516
spec 338 1 3038
spec 337 127 24887
mp 24769 24888 3038
mp 6696 24886 24889
mp 24847 24890 3038
mp 2737 24885 24891
mp 22924 24879 24892
mp 24852 3038 24893
intro 24894
* 21599 112
s 24896
* 24854 24897
= 24785 24898
imp 24899 89
all 24900
imp 24901 89
subst 4801 1 127 3038 4901
* 844 761
s 24904
* 24905 1
= 24906 5
imp 24907 89
all 24908
imp 24909 89
* 24815 22621
= 1 24848
* 22894 1
* 1 22894
= 24913 24914
spec 66 22621 3038
spec 24915 24815 24916
refl 24816
law 24918
subst 24912 24816 24911 24917 24919
* 20602 1
= 24921 24771
imp 24922 89
all 24923
imp 24924 89
= 24906 24897
imp 24926 89
all 24927
imp 24928 89
* 24897 5
= 24906 24930
imp 24931 89
all 24932
imp 24933 89
imp 24929 24934
* 938 794
s 24936
* 24937 1
= 24938 17
imp 24939 89
all 24940
imp 24941 89
= 24938 69
imp 24943 89
all 24944
imp 24945 89
imp 24942 24946
all 24947
spec 335 20573 3038
spec 24948 24815 24949
spec 24935 22621 24950
* 20573 17
= 24952 24815
spec 24923 17 3038
mp 24953 24954 3038
intro 24955
mp 24925 24951 24956
subst 24910 24911 24816 24920 24957
subst 24902 127 1 24903 24958
mp 24852 3038 24959
intro 24960
mp 24847 24895 24961
intro 24962
dne 24963
subst 24814 24816 24820 24846 24964
intro 24965
gen 24966
mp 24806 24809 24967
intro 24968
mp 24796 3038 24969
intro 24970
gen 24971
mp 24698 3038 24972
intro 24973
dne 24974
mp 24780 3038 24975
intro 24976
gen 24977
mp 24701 24765 24978
intro 24979
dne 24980
mp 24694 3038 24981
intro 24982
gen 24983
mp 24628 24683 24984
intro 24985
dne 24986
intro 24987
intro 24988
gen 24989
mp 24642 24679 24990
mp 24631 24634 24991
intro 24992
intro 24993
gen 24994
gen 24995
mp 514 24624 24996
intro 24997
s 148
* 17 24999
+ 25000 5
* 112 25001
s 25002
= 25003 1
* 17 17
* 5 25005
* 1 25006
+ 16902 13368
+ 25007 25008
+ 51 25009
s 419
* 25011 24999
= 1 25012
= 25012 1
+ 51 13368
+ 51 16902
* 25015 25016
+ 51 13370
+ 51 16126
* 25018 25019
= 25020 1
+ 25007 13368
+ 25016 25022
* 5 23736
+ 25024 13370
+ 25019 25025
= 25026 1
+ 16902 25022
+ 51 25028
+ 16126 25025
+ 51 25030
= 25031 302
+ 25024 1
+ 16126 25033
+ 16126 1
+ 25024 25035
= 25034 25036
+ 16172 8
+ 16172 1
+ 5 25039
= 25038 25040
all 25041
spec 34 16902 3038
spec 25042 25007 25043
spec 25037 13368 25044
refl 25029
law 25046
subst 25032 25028 25009 25045 25047
+ 25019 1
+ 51 25035
= 25049 25050
spec 15229 16902 15230
spec 25051 25022 25052
subst 25027 25029 25010 25048 25053
* 51 25016
* 13368 25016
+ 25055 25056
* 51 25019
* 13370 25019
+ 25058 25059
= 25060 1
+ 25016 25056
+ 25019 25059
= 25063 25049
= 25059 1
+ 13368 25007
+ 13370 1
+ 1 13370
= 25067 25068
spec 15 13368 3038
spec 25069 25007 25070
* 13368 16902
+ 24025 25072
* 13370 51
* 13370 16126
+ 25074 25075
= 25076 1
+ 13368 25072
+ 13370 25075
= 25079 25067
= 25075 1
* 1 25005
* 5 25082
* 5 23735
* 17 25084
= 25085 1
* 64 25005
spec 16859 25005 16860
* 59 25005
* 69 23735
* 1 23735
= 25090 25091
refl 25089
law 25093
subst 25092 59 64 16905 25094
= 1 25090
spec 84 25005 16910
subst 25096 25089 25083 25097 25094
subst 25086 25089 25087 25095 25098
subst 25086 25087 25007 25088 25099
* 17 16902
* 5 25101
* 112 16126
* 17 25103
= 25104 70
= 25103 1
* 16902 17
* 16126 1
* 5 324
= 25108 25109
spec 85 17 16672
spec 25110 17 25111
* 70 17
* 148 112
= 25114 13399
spec 13422 1 13423
refl 25113
law 25117
subst 25115 70 16902 25116 25118
= 1 25114
spec 23965 1 23966
spec 13392 17 25121
subst 25120 25113 25101 25122 25118
subst 25106 25113 25107 25119 25123
subst 25106 25107 25082 25112 25124
refl 25102
law 25126
subst 25105 25101 25082 25125 25127
spec 13433 16902 13434
subst 25081 25102 25083 25128 25129
subst 25081 25083 25007 25100 25130
refl 25078
law 25132
subst 25080 25072 25007 25131 25133
+ 1 25075
= 25076 25135
spec 53 13368 3038
refl 25073
law 25138
subst 25136 24025 13368 25137 25139
subst 25077 25078 25066 25134 25140
* 13370 302
+ 25074 13431
= 25142 25143
* 23755 8
* 23755 5
+ 25146 23959
= 25145 25147
all 25148
spec 74 13368 3038
spec 25149 51 25150
spec 25144 16902 25151
subst 25065 25073 25066 25141 25152
subst 25065 25066 25022 25071 25153
refl 25062
law 25155
subst 25064 25056 25022 25154 25156
+ 1 25059
= 25060 25158
= 25058 1
* 51 16902
+ 5233 25161
* 51 16126
+ 5233 25163
= 25164 1
+ 51 25161
+ 51 25163
= 25167 302
spec 56 16902 3038
refl 25166
law 25170
subst 25168 25161 16902 25169 25171
+ 1 25163
= 25164 25173
refl 25162
law 25175
subst 25174 5233 51 5234 25176
subst 25165 25166 25016 25172 25177
* 51 302
+ 5233 55
= 25179 25180
spec 16793 51 16794
spec 25181 16902 25182
subst 25160 25162 25016 25178 25183
refl 25057
law 25185
subst 25159 25055 25016 25184 25186
subst 25061 25062 25023 25157 25187
* 25018 1
+ 55 13431
= 25189 25190
spec 15582 13368 15583
spec 25191 25016 25192
subst 25021 25057 25023 25188 25193
subst 25021 25023 25010 25054 25194
* 25015 473
* 25018 24999
= 25197 25189
= 24999 1
+ 16902 51
+ 1 16126
= 25035 25201
spec 15 16902 3038
spec 25202 51 25203
s 16902
+ 16126 51
= 1 25206
= 25206 1
+ 16902 0
s 25209
+ 16126 0
s 25211
= 25212 193
add0 16902
law 25214
refl 25210
law 25216
subst 25213 25209 16902 25215 25217
addS 16902 0
law 25219
subst 25208 25210 25205 25218 25220
refl 25200
law 25222
subst 25207 25200 25205 25221 25223
= 24999 193
refl 473
law 25226
subst 25225 70 16902 25116 25227
subst 25199 25205 25200 25224 25228
subst 25199 25200 25016 25204 25229
refl 25196
law 25231
subst 25198 473 25016 25230 25232
* 1 24999
= 25012 25234
= 25011 1
+ 13368 51
spec 25069 51 25070
s 13368
+ 13370 51
= 1 25240
= 25240 1
+ 13368 0
s 25243
+ 13370 0
s 25245
= 25246 193
add0 13368
law 25248
refl 25244
law 25250
subst 25247 25243 13368 25249 25251
addS 13368 0
law 25253
subst 25242 25244 25239 25252 25254
refl 25237
law 25256
subst 25241 25237 25239 25255 25257
= 25011 193
refl 478
law 25260
subst 25259 69 13368 13424 25261
subst 25236 25239 25237 25258 25262
subst 25236 25237 25015 25238 25263
refl 479
law 25265
subst 25235 478 25015 25264 25266
subst 25014 25196 25017 25233 25267
subst 25014 25017 25010 25195 25268
subst 25013 479 25010 25269 25266
+ 25009 51
+ 16126 13370
+ 25024 25272
+ 25273 51
= 25274 1
+ 51 25008
+ 25007 25276
+ 25024 302
+ 51 25033
= 25278 25279
* 17 23758
+ 25281 8
+ 25281 1
+ 5 25283
= 25282 25284
all 25285
spec 34 25007 3038
spec 25286 51 25287
spec 25280 25008 25288
+ 25008 51
+ 25007 25290
+ 25272 51
+ 25024 25292
= 25293 25033
= 25292 1
+ 16902 25015
+ 16126 302
= 25297 25050
spec 25042 51 25043
spec 25298 13368 25299
+ 16902 25237
+ 16126 25240
= 25302 25035
refl 25301
law 25304
subst 25303 25237 25015 25238 25305
+ 25272 1
+ 16126 25067
= 25307 25308
+ 16172 5
+ 25310 1
= 25311 25038
all 25312
spec 23 16902 3038
spec 25313 13368 25314
spec 25309 51 25315
subst 25295 25301 25296 25306 25316
subst 25295 25296 25276 25300 25317
refl 25291
law 25319
subst 25294 25290 25276 25318 25320
+ 25273 1
+ 25024 25307
= 25322 25323
+ 25281 5
+ 25325 1
= 25326 25282
all 25327
spec 23 25007 3038
spec 25328 25008 25329
spec 25324 51 25330
subst 25275 25291 25277 25321 25331
subst 25275 25277 25010 25289 25332
s 25009
= 1 25274
+ 25009 0
s 25336
+ 25273 0
s 25338
= 25339 193
add0 25009
law 25341
refl 25337
law 25343
subst 25340 25336 25009 25342 25344
addS 25009 0
law 25346
subst 25275 25337 25334 25345 25347
refl 25271
law 25349
subst 25335 25271 25334 25348 25350
= 25003 193
= 25002 1
* 1 13368
+ 25354 5
+ 1 25355
* 17 25356
* 5 13370
+ 25358 17
+ 5 25359
* 112 25360
= 25361 1
* 17 25355
+ 70 25363
* 112 25359
+ 148 25365
= 25366 1
+ 16902 25363
+ 16126 25365
= 25369 25035
= 25365 1
* 17 25354
+ 25372 69
* 112 25358
+ 25374 419
= 25375 1
+ 25007 69
+ 25024 419
= 25378 25033
refl 25377
law 25380
subst 25379 69 13368 13424 25381
+ 1 419
= 25375 25383
= 25374 1
* 17 13368
* 1 25386
* 5 24396
= 25388 59
= 24396 1
* 13368 17
spec 13433 17 13434
* 69 17
= 24402 13399
refl 25393
law 25395
subst 25394 69 13368 13424 25396
= 1 24402
* 419 1
* 112 70
= 25399 25400
spec 23965 5 23966
spec 25401 17 25402
subst 25398 25393 25386 25403 25396
subst 25390 25393 25391 25397 25404
subst 25390 25391 25006 25392 25405
refl 25387
law 25407
subst 25389 25386 25006 25406 25408
* 16902 13368
spec 25110 13368 25111
* 70 13368
* 148 13370
= 25413 23734
refl 25412
law 25415
subst 25414 70 16902 25116 25416
= 1 25413
spec 13392 13368 25121
subst 25418 25412 25372 25419 25416
subst 25385 25412 25410 25417 25420
subst 25385 25410 25387 25411 25421
subst 25385 25387 25007 25409 25422
refl 25373
law 25424
subst 25384 25372 25007 25423 25425
subst 25376 25377 25022 25382 25426
+ 25358 1
* 112 25428
+ 25374 324
= 25429 25430
spec 23932 25354 23933
spec 25431 5 25432
subst 25371 25373 25022 25427 25433
refl 25368
law 25435
subst 25370 25363 25022 25434 25436
+ 1 25365
= 25366 25438
refl 25364
law 25440
subst 25439 70 16902 25116 25441
subst 25367 25368 25028 25437 25442
spec 23932 1 23933
spec 17321 25355 25444
subst 25362 25364 25028 25443 25445
subst 25362 25028 25009 25045 25446
= 25002 324
= 25001 1
+ 25355 1
+ 25359 5
= 25451 1
+ 25354 13
+ 25358 8
+ 5 25428
= 25454 25455
* 17 23755
+ 25457 8
+ 25457 1
+ 5 25459
= 25458 25460
all 25461
spec 34 25354 3038
spec 25462 1 25463
spec 25456 5 25464
+ 25354 8
+ 25358 18
= 25467 25428
refl 25466
law 25469
subst 25468 8 13 23346 25470
+ 25359 1
+ 25358 25
= 25472 25473
+ 25457 5
+ 25475 1
= 25476 25458
all 25477
spec 23 25354 3038
spec 25478 5 25479
spec 25474 1 25480
subst 25452 25466 25453 25471 25481
subst 25452 25453 25356 25465 25482
= 25001 13
= 25000 1
* 5 25016
* 17 25019
= 25487 1
+ 5 25354
spec 22535 25354 22536
* 5 16902
+ 13253 25491
* 17 16126
+ 23161 25493
= 25494 1
+ 5 25491
+ 17 25493
= 25497 25
= 25493 1
* 64 17
spec 16859 17 16860
* 59 17
* 69 112
= 25503 13399
refl 25502
law 25505
subst 25504 59 64 16905 25506
= 1 25503
spec 84 17 16910
subst 25508 25502 25491 25509 25506
subst 25499 25502 25500 25507 25510
subst 25499 25500 25354 25501 25511
refl 25496
law 25513
subst 25498 25491 25354 25512 25514
+ 1 25493
= 25494 25516
refl 25492
law 25518
subst 25517 13253 5 23179 25519
subst 25495 25496 25489 25515 25520
spec 23186 16902 23187
subst 25488 25492 25489 25521 25522
subst 25488 25489 25355 25490 25523
= 25000 70
refl 474
law 25526
subst 25525 473 25016 25230 25527
subst 25485 25486 25355 25524 25528
refl 475
law 25530
subst 25484 474 25355 25529 25531
subst 25449 25450 25356 25483 25532
refl 476
law 25534
subst 25448 475 25356 25533 25535
subst 25353 25357 25009 25447 25536
refl 477
law 25538
subst 25352 476 25009 25537 25539
subst 25004 25334 25271 25351 25540
subst 25004 25271 25010 25333 25541
subst 25004 25010 479 25270 25542
gen 25543
gen 25544
gen 25545
mp 483 24998 25546
intro 25547
* 19967 5
* 20573 1
s 25550
= 25549 25551
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
= 58 435
imp 25559 89
all 25560
spec 21312 193 3038
spec 306 1 3038
mp 306 25562 25563
imp 706 186
imp 6561 25565
spec 24665 17 24666
spec 25566 112 25567
+ 193 5
= 25569 17
spec 492 5 3038
+ 6 17
= 25572 1
+ 51 13
+ 168 5
= 1 25575
= 25575 1
+ 5663 5
= 25578 1
+ 51 18
= 25580 302
refl 15227
law 25582
subst 25581 8 13 23346 25583
+ 5663 1
+ 51 25
= 25585 25586
spec 15229 5 15230
spec 25587 1 25588
subst 25579 15227 25574 25584 25589
= 25575 13
= 168 1
spec 22535 51 22536
= 1 9564
= 9564 1
= 9571 193
refl 4487
law 25597
subst 25596 4486 5 13248 25598
addS 5 0
law 25600
subst 25595 4487 6 25599 25601
refl 4481
law 25603
subst 25594 4481 6 25602 25604
subst 25592 4481 4462 25593 25605
refl 7
law 25607
subst 25591 6 4462 25606 25608
subst 25577 15226 25574 25590 25609
subst 25576 7 25574 25610 25608
+ 302 5
spec 15229 1 15230
spec 15228 5 25613
= 25572 42
refl 25569
law 25616
subst 25615 193 302 4500 25617
subst 25573 25612 25574 25614 25618
subst 25573 25574 7 25611 25619
subst 25573 7 17 3038 25620
mp 25570 25571 25621
intro 25622
mp 494 25568 25623
mp 1770 25624 3038
mp 2578 25564 25625
* 21454 5
s 24921
= 25627 25628
imp 25629 89
all 25630
imp 25631 89
imp 25632 89
all 25633
imp 25634 89
* 19967 1
* 19966 19966
* 19966 25637
s 25638
= 25636 25639
imp 25640 89
all 25641
= 302 19966
imp 25643 89
all 25644
imp 25645 89
spec 417 451 3038
spec 14267 435 14268
mp 14257 25648 14270
mp 21359 25649 3038
mp 25646 25647 25650
* 634 761
s 25652
* 25653 5
s 24906
= 25654 25655
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
* 632 17
* 632 21453
* 25663 25664
+ 25665 5
* 21454 25666
= 25667 25628
imp 25668 89
all 25669
imp 25670 89
* 369 19966
* 18239 25672
+ 25673 1
spec 25660 25674 3038
* 19967 25674
* 20573 25673
s 25677
= 25676 25678
spec 25669 25673 3038
= 25667 1
* 19967 25673
+ 25682 25636
* 21454 25665
+ 25684 25627
= 25685 1
+ 25682 25639
* 21453 21453
* 21453 25688
s 25689
+ 25684 25690
= 25691 1
* 584 25673
s 25693
+ 25682 25694
* 20511 25665
s 25696
+ 25684 25697
= 25698 1
+ 19967 584
* 25700 25673
s 25701
+ 21454 20511
* 25703 25665
s 25704
* 1 25665
s 25706
= 25705 25707
= 1 20602
= 20602 1
+ 369 168
* 25711 583
s 25712
+ 632 369
* 25714 590
s 25715
= 25716 1
+ 19966 584
s 25718
= 1 25703
+ 21454 1
+ 21453 1
s 25722
= 25721 25723
spec 11 19966 3038
spec 25724 584 25725
refl 25700
law 25727
subst 25720 25700 25719 25726 25728
= 25716 193
* 25714 1
+ 642 374
= 25731 25732
+ 634 5
* 25734 1
+ 14396 59
= 25735 25736
all 25737
spec 80 369 3038
spec 25738 168 25739
spec 25733 583 25740
refl 25713
law 25742
subst 25730 25712 25718 25741 25743
subst 25717 25719 25700 25729 25744
s 14066
= 20602 25746
s 1455
= 1 25714
addS 369 17
law 25750
refl 25711
law 25752
subst 25749 25711 25748 25751 25753
= 634 193
+ 632 112
= 1 25756
refl 1455
law 25758
subst 25757 1455 127 3038 25759
refl 632
law 25761
subst 25755 127 1455 25760 25762
subst 23315 25748 25711 25754 25763
refl 20573
law 25765
subst 25747 632 25711 25764 25766
subst 25710 25713 25700 25745 25767
subst 25709 20573 25700 25768 25766
refl 25702
law 25770
subst 25708 25700 20573 25769 25771
+ 25682 25693
s 25773
+ 25684 25696
s 25775
= 25776 193
= 1 25704
* 25703 1
* 21454 1
* 20511 1
+ 25780 25781
= 25779 25782
+ 25653 5
* 25784 1
* 25653 1
+ 25786 59
= 25785 25787
all 25788
spec 80 19967 3038
spec 25789 584 25790
spec 25783 25673 25791
refl 25701
law 25793
subst 25778 25701 25773 25792 25794
refl 25774
law 25796
subst 25777 25773 25701 25795 25797
addS 25682 25693
law 25799
subst 25699 25774 25702 25798 25800
subst 25699 25702 25678 25772 25801
+ 25684 193
= 25691 25803
= 1 25696
= 25696 1
* 168 18239
* 583 25672
* 25807 25808
* 590 25664
* 1 25810
= 25811 25689
* 369 25663
= 1 25813
= 25813 1
* 369 267
* 632 19735
= 25817 642
refl 25816
law 25819
subst 25818 267 583 3038 25820
+ 25358 16126
+ 13368 25822
+ 5 25823
= 1 25817
= 25817 1
+ 5 13368
* 9542 25827
* 23294 23738
= 25829 1
+ 25827 25822
+ 23738 1
+ 17 25067
= 25832 25833
spec 23067 13368 23068
spec 25834 25822 25835
* 51 25827
* 112 25827
+ 25837 25838
* 51 23738
* 127 23738
+ 25840 25841
= 25842 1
+ 25827 25838
+ 23738 25841
= 25845 25832
= 25841 1
+ 16126 25358
+ 1 16172
= 25039 25849
spec 15 16126 3038
spec 25850 25358 25851
* 112 13368
+ 148 25853
* 127 13370
+ 146 25855
= 25856 1
+ 16126 25853
+ 16172 25855
= 25859 25039
= 25855 1
* 5 419
* 17 6056
= 25863 70
refl 25862
law 25865
subst 25864 419 13370 24103 25866
* 16126 17
* 16172 1
* 17 6144
= 25869 25870
spec 13393 112 13394
spec 25871 17 25872
* 148 17
* 146 112
= 25875 13399
refl 25874
law 25877
subst 25876 148 16126 24435 25878
= 1 25875
* 146 1
* 127 70
= 25881 25882
spec 16624 5 16625
spec 25883 17 25884
subst 25880 25874 25853 25885 25878
subst 25861 25874 25868 25879 25886
subst 25861 25868 25862 25873 25887
subst 25861 25862 25358 25867 25888
refl 25858
law 25890
subst 25860 25853 25358 25889 25891
+ 1 25855
= 25856 25893
refl 25854
law 25895
subst 25894 148 16126 24435 25896
subst 25857 25858 25848 25892 25897
* 127 25
+ 146 6144
= 25899 25900
* 435 8
+ 7614 16675
= 25902 25903
all 25904
spec 74 112 3038
spec 25905 5 25906
spec 25901 13368 25907
subst 25847 25854 25848 25898 25908
subst 25847 25848 25822 25852 25909
refl 25844
law 25911
subst 25846 25838 25822 25910 25912
+ 1 25841
= 25842 25914
= 25840 1
* 51 13368
+ 233 25917
+ 15518 24480
= 25919 1
+ 5 25917
+ 17 24480
= 25922 25
spec 56 13368 3038
refl 25921
law 25925
subst 25923 25917 13368 25924 25926
+ 1 24480
= 25919 25928
refl 25918
law 25930
subst 25929 233 5 16960 25931
subst 25920 25921 25827 25927 25932
spec 24500 13368 24501
subst 25916 25918 25827 25933 25934
refl 25839
law 25936
subst 25915 25837 25827 25935 25937
subst 25843 25844 25831 25913 25938
spec 24595 25827 24596
subst 25830 25839 25831 25939 25940
subst 25830 25831 25824 25836 25941
* 9542 267
* 23294 19735
= 25944 24593
= 19735 1
* 5663 5
* 9542 17
= 25948 1
+ 233 69
+ 15518 419
= 25951 1
+ 5 69
+ 17 419
= 25954 25
refl 25953
law 25956
subst 25955 69 13368 13424 25957
= 25951 25383
refl 25950
law 25960
subst 25959 233 5 16960 25961
subst 25952 25953 25827 25958 25962
= 24574 24577
spec 15582 17 15583
spec 25964 5 25965
subst 25949 25950 25827 25963 25966
= 19735 16902
refl 267
law 25969
subst 25968 168 5663 9583 25970
subst 25946 25947 25827 25967 25971
refl 25943
law 25973
subst 25945 267 25827 25972 25974
* 1 19735
= 25817 25976
subst 25977 369 9542 24075 25820
subst 25826 25943 25828 25975 25978
subst 25826 25828 25824 25942 25979
subst 25825 25816 25824 25980 25820
+ 5 16126
* 5663 25982
+ 17 16172
* 9542 25984
= 25985 1
+ 13368 25358
+ 25982 25987
+ 13370 25457
+ 25984 25989
= 25990 1
+ 16126 25987
+ 5 25992
+ 16172 25989
+ 17 25994
= 25995 25
= 25994 1
+ 13368 25848
+ 16172 25457
+ 13370 25999
= 26000 25067
refl 25998
law 26002
subst 26001 25848 25822 25852 26003
+ 16172 25067
+ 13370 25039
= 26005 26006
+ 16128 8
+ 16128 1
+ 5 26009
= 26008 26010
all 26011
spec 34 16126 3038
spec 26012 13368 26013
spec 26007 25358 26014
subst 25997 25998 25823 26004 26015
refl 25993
law 26017
subst 25996 25992 25823 26016 26018
+ 25984 1
+ 17 25039
= 26020 26021
spec 23067 16126 23068
spec 26022 25987 26023
subst 25991 25993 25824 26019 26024
* 51 25982
* 17 25982
+ 26026 26027
* 51 25984
* 112 25984
+ 26029 26030
= 26031 1
+ 25982 26027
+ 25984 26030
= 26034 26020
= 26030 1
+ 69 25493
* 112 16172
+ 419 26038
= 26039 1
+ 13368 25493
+ 13370 26038
= 26042 25067
= 26038 1
* 13368 112
spec 13433 112 13434
* 419 127
= 26047 16716
refl 25503
law 26049
subst 26048 69 13368 13424 26050
= 1 26047
spec 25401 112 25402
subst 26052 25503 25493 26053 26050
subst 26044 25503 26045 26051 26054
subst 26044 26045 25358 26046 26055
refl 26041
law 26057
subst 26043 25493 25358 26056 26058
+ 1 26038
= 26039 26060
refl 26037
law 26062
subst 26061 69 13368 13424 26063
subst 26040 26041 25987 26059 26064
* 112 25
+ 419 324
= 26066 26067
spec 23932 5 23933
spec 26068 16126 26069
subst 26036 26037 25987 26065 26070
refl 26033
law 26072
subst 26035 26027 25987 26071 26073
+ 1 26030
= 26031 26075
= 26029 1
+ 233 25163
* 51 16172
+ 15518 26079
= 26080 1
+ 5 25163
+ 17 26079
= 26083 25
spec 56 16126 3038
refl 26082
law 26086
subst 26084 25163 16126 26085 26087
+ 1 26079
= 26080 26089
refl 26078
law 26091
subst 26090 233 5 16960 26092
subst 26081 26082 25982 26088 26093
spec 24500 16126 24501
subst 26077 26078 25982 26094 26095
refl 26028
law 26097
subst 26076 26026 25982 26096 26098
subst 26032 26033 25988 26074 26099
spec 25964 25982 25965
subst 25986 26028 25988 26100 26101
subst 25986 25988 25824 26025 26102
* 5663 18239
* 9542 25663
= 26105 24574
= 25663 1
* 9542 5
* 23294 17
= 26109 1
+ 233 148
+ 15518 146
= 26112 1
+ 5 148
+ 17 146
= 26115 25
refl 26114
law 26117
subst 26116 148 16126 24435 26118
+ 1 146
= 26112 26120
refl 26111
law 26122
subst 26121 233 5 16960 26123
subst 26113 26114 25982 26119 26124
spec 24595 5 24596
subst 26110 26111 25982 26125 26126
= 25663 16902
refl 18239
law 26129
subst 26128 369 9542 24075 26130
subst 26107 26108 25982 26127 26131
refl 26104
law 26133
subst 26106 18239 25982 26132 26134
* 1 25663
= 25813 26136
refl 25807
law 26138
subst 26137 168 5663 9583 26139
subst 25815 26104 25983 26135 26140
subst 25815 25983 25824 26103 26141
subst 25815 25824 25816 25981 26142
subst 25815 25816 19966 25821 26143
subst 25814 25807 19966 26144 26139
* 21453 1
= 26146 25689
= 1 25810
= 25810 1
* 583 369
* 26150 19966
* 590 632
* 26152 21453
* 1 21453
= 26153 26154
spec 14080 369 14081
refl 26151
law 26157
subst 26155 26150 19966 26156 26158
= 1 26153
* 26152 1
* 590 642
= 26161 26162
spec 14111 369 14112
spec 26163 19966 26164
subst 26160 26151 25808 26165 26158
subst 26149 26151 25637 26159 26166
refl 25808
law 26168
subst 26148 25808 25637 26167 26169
refl 25638
law 26171
subst 26147 25637 25808 26170 26172
subst 25812 19966 25807 26145 26173
* 25663 1
* 20511 26175
* 25813 13350
= 26176 26177
* 20557 59
* 639 17175
= 26179 26180
all 26181
* 15493 59
* 1376 70
= 26183 26184
all 26185
all 26186
spec 425 168 3038
spec 26187 583 26188
spec 26182 18239 26189
spec 26178 25672 26190
subst 25806 25809 25638 26174 26191
refl 25693
law 26193
subst 25805 25693 25638 26192 26194
refl 25687
law 26196
subst 25804 25638 25693 26195 26197
subst 25692 25695 25678 25802 26198
+ 25684 1
= 25685 26200
refl 25683
law 26202
subst 26201 25636 25639 3038 26203
subst 25686 25687 25678 26199 26204
+ 25665 1
* 21454 26206
+ 25684 25780
= 26207 26208
* 25653 8
+ 25654 25786
= 26210 26211
all 26212
spec 74 19967 3038
spec 26213 25673 26214
spec 26209 1 26215
subst 25681 25683 25678 26205 26216
mp 25679 25680 26217
intro 26218
mp 25671 25675 26219
intro 26220
mp 25662 3038 26221
intro 26222
gen 26223
mp 25642 25651 26224
intro 26225
dne 26226
mp 25635 3038 26227
intro 26228
gen 26229
mp 25561 25626 26230
intro 26231
dne 26232
mp 25558 3038 26233
intro 26234
gen 26235
mp 449 3038 26236
intro 26237
dne 26238
intro 26239
intro 26240
intro 26241
intro 26242
gen 26243
gen 26244
gen 26245
gen 26246
mp 472 25548 26247
intro 26248
* 6056 69
= 26250 1
* 112 83
* 112 69
* 127 26253
= 26254 1
* 112 16858
* 146 148
= 1 26257
spec 25883 70 25884
refl 421
law 26260
subst 26258 421 26256 26259 26261
= 26254 6144
= 26253 1
* 17 148
= 1 26265
= 26265 1
= 26265 70
refl 16858
law 26269
subst 26268 70 16902 25116 26270
subst 26267 25491 25354 25512 26271
subst 26266 16858 25354 26272 26270
* 17 64
= 25853 1
* 1 69
= 25862 59
refl 26276
law 26278
subst 26277 69 13368 13424 26279
* 16902 5
spec 25110 5 25111
* 70 5
= 25874 16902
refl 26283
law 26285
subst 26284 70 16902 25116 26286
= 1 25874
spec 13392 5 25121
subst 26288 26283 26274 26289 26286
subst 26275 26283 26281 26287 26290
subst 26275 26281 26276 26282 26291
subst 26275 26276 25354 26280 26292
= 26253 324
refl 83
law 26295
subst 26294 59 64 16905 26296
subst 26264 26274 25354 26293 26297
subst 26264 25354 16858 26273 26298
refl 26252
law 26300
subst 26263 83 16858 26299 26301
subst 26255 26256 421 26262 26302
spec 24411 59 24412
subst 26251 26252 421 26303 26304
gen 26305
gen 26306
gen 26307
gen 26308
mp 426 26249 26309
intro 26310
spec 408 1 3038
mp 315 26312 3038
* 17 25005
s 26314
= 1403 26315
imp 26316 89
all 26317
imp 26318 89
s 59
* 6 26320
= 26321 412
spec 26317 26320 3038
s 64
* 193 26324
* 1 1
* 1 26326
s 26327
= 26325 26328
subst 6058 5 193 3038 6142
* 6 5
s 26331
* 20199 26332
= 26333 1
+ 26326 26327
+ 26326 26335
+ 26326 26336
+ 1 26337
+ 1 26338
+ 1 26339
+ 51 26340
+ 51 26341
* 193 193
* 193 26343
s 26344
* 6 6
* 6 26346
s 26347
= 1 26348
= 26348 1
+ 26341 51
+ 410 411
+ 410 26352
+ 410 26353
+ 5 26354
+ 5 26355
+ 5 26356
+ 51 26357
+ 26358 51
= 26359 1
+ 26340 51
+ 51 26361
+ 26357 51
+ 51 26363
= 26364 302
= 26363 1
+ 51 26339
+ 1 26367
spec 24530 26339 24532
+ 26339 51
+ 1 26370
+ 26356 51
+ 5 26372
= 26373 8
= 26372 1
+ 51 26338
+ 1 26376
spec 24530 26338 24532
+ 26338 51
+ 1 26379
+ 26355 51
+ 5 26381
= 26382 8
= 26381 1
+ 51 26337
+ 1 26385
spec 24530 26337 24532
+ 26337 51
+ 1 26388
+ 26354 51
+ 5 26390
= 26391 8
= 26390 1
+ 51 26336
+ 26326 26394
+ 410 302
+ 410 1
+ 51 26397
= 26396 26398
+ 25005 8
+ 25005 1
+ 5 26401
= 26400 26402
all 26403
spec 34 26326 3038
spec 26404 51 26405
spec 26399 26336 26406
+ 26336 51
+ 26326 26408
+ 26353 51
+ 410 26410
= 26411 26397
= 26410 1
+ 51 26335
+ 26326 26414
spec 26399 26335 26406
+ 26335 51
+ 26326 26417
+ 26352 51
+ 410 26419
= 26420 26397
= 26419 1
+ 51 26327
+ 26326 26423
spec 26399 26327 26406
+ 26327 51
+ 26326 26426
+ 411 51
+ 410 26428
= 26429 26397
+ 411 1
+ 1 411
= 26431 26432
spec 15 26327 3038
spec 26433 51 26434
refl 26427
law 26436
subst 26430 26426 26423 26435 26437
+ 26352 1
+ 410 26431
= 26439 26440
+ 25005 5
+ 26442 1
= 26443 26400
all 26444
spec 23 26326 3038
spec 26445 26327 26446
spec 26441 51 26447
subst 26422 26427 26424 26438 26448
subst 26422 26424 26414 26425 26449
refl 26418
law 26451
subst 26421 26417 26414 26450 26452
+ 26353 1
+ 410 26439
= 26454 26455
spec 26445 26335 26446
spec 26456 51 26457
subst 26413 26418 26415 26453 26458
subst 26413 26415 26394 26416 26459
refl 26409
law 26461
subst 26412 26408 26394 26460 26462
+ 26354 1
+ 410 26454
= 26464 26465
spec 26445 26336 26446
spec 26466 51 26467
subst 26393 26409 26395 26463 26468
subst 26393 26395 26385 26407 26469
refl 26389
law 26471
subst 26392 26388 26385 26470 26472
+ 26355 1
+ 5 26464
= 26474 26475
spec 22 26337 23108
spec 26476 51 26477
subst 26384 26389 26386 26473 26478
subst 26384 26386 26376 26387 26479
refl 26380
law 26481
subst 26383 26379 26376 26480 26482
+ 26356 1
+ 5 26474
= 26484 26485
spec 22 26338 23108
spec 26486 51 26487
subst 26375 26380 26377 26483 26488
subst 26375 26377 26367 26378 26489
refl 26371
law 26491
subst 26374 26370 26367 26490 26492
+ 26357 1
+ 5 26484
= 26494 26495
spec 22 26339 23108
spec 26496 51 26497
subst 26366 26371 26368 26493 26498
subst 26366 26368 26341 26369 26499
refl 26362
law 26501
subst 26365 26361 26341 26500 26502
+ 26358 1
+ 51 26494
= 26504 26505
spec 15229 26340 15230
spec 26506 51 26507
subst 26360 26362 26342 26503 26508
s 26341
= 1 26359
+ 26341 0
s 26512
+ 26358 0
s 26514
= 26515 193
add0 26341
law 26517
refl 26513
law 26519
subst 26516 26512 26341 26518 26520
addS 26341 0
law 26522
subst 26360 26513 26510 26521 26523
refl 26351
law 26525
subst 26511 26351 26510 26524 26526
= 26348 193
= 26347 1
+ 1 26326
+ 1 26530
+ 51 26531
* 302 26532
+ 5 410
+ 5 26534
+ 51 26535
* 4462 26536
= 26537 1
+ 1 26336
+ 26532 26539
+ 5 26353
+ 26536 26541
= 26542 1
+ 26531 26539
+ 51 26544
+ 26535 26541
+ 51 26546
= 26547 302
= 26546 1
+ 26530 26539
+ 1 26550
+ 26534 26541
+ 5 26552
= 26553 8
= 26552 1
+ 26326 26539
+ 1 26556
+ 410 26541
+ 5 26558
= 26559 8
+ 410 8
+ 5 26397
= 26561 26562
spec 26404 1 26405
spec 26563 26336 26564
refl 26557
law 26566
subst 26560 26556 26338 26565 26567
+ 26534 1
= 26569 26562
spec 22 26326 23108
spec 26570 26539 26571
subst 26555 26557 26339 26568 26572
refl 26551
law 26574
subst 26554 26550 26339 26573 26575
+ 26535 1
+ 5 26569
= 26577 26578
spec 22 26530 23108
spec 26579 26539 26580
subst 26549 26551 26340 26576 26581
refl 26545
law 26583
subst 26548 26544 26340 26582 26584
+ 26536 1
+ 51 26577
= 26586 26587
spec 15229 26531 15230
spec 26588 26539 26589
subst 26543 26545 26341 26585 26590
* 51 26532
* 1 26532
+ 26592 26593
* 51 26536
* 5 26536
+ 26595 26596
= 26597 1
+ 26532 26593
+ 26536 26596
= 26600 26586
= 26596 1
* 1 26531
+ 52 26603
* 5 26535
+ 13253 26605
= 26606 1
+ 1 26603
+ 5 26605
= 26609 8
= 26605 1
* 1 26530
+ 26326 26612
* 5 26534
+ 410 26614
= 26615 26397
* 5 8
+ 410 59
= 26617 26618
spec 73 1 23207
spec 26619 26326 26620
refl 26613
law 26622
subst 26616 26612 26335 26621 26623
spec 26619 26530 26620
subst 26611 26613 26336 26624 26625
refl 26608
law 26627
subst 26610 26603 26336 26626 26628
+ 1 26605
= 26606 26630
refl 26604
law 26632
subst 26631 52 1 13256 26633
subst 26607 26608 26539 26629 26634
spec 23221 26531 23222
subst 26602 26604 26539 26635 26636
refl 26599
law 26638
subst 26601 26593 26539 26637 26639
+ 1 26596
= 26597 26641
= 26595 1
* 51 26531
+ 5233 26644
* 51 26535
+ 5233 26646
= 26647 1
+ 51 26644
+ 51 26646
= 26650 302
= 26646 1
* 51 26530
+ 55 26653
* 51 26534
+ 233 26655
= 26656 1
+ 1 26653
+ 5 26655
= 26659 8
= 26655 1
* 51 26326
+ 55 26662
* 51 410
+ 233 26664
= 26665 1
+ 1 26662
+ 5 26664
= 26668 8
spec 56 26326 3038
refl 26667
law 26671
subst 26669 26662 26326 26670 26672
+ 1 26664
= 26665 26674
refl 26663
law 26676
subst 26675 55 1 17340 26677
subst 26666 26667 26530 26673 26678
spec 16793 1 16794
spec 16792 26326 26680
subst 26661 26663 26530 26679 26681
refl 26658
law 26683
subst 26660 26653 26530 26682 26684
+ 1 26655
= 26656 26686
refl 26654
law 26688
subst 26687 55 1 17340 26689
subst 26657 26658 26531 26685 26690
spec 16792 26530 26680
subst 26652 26654 26531 26691 26692
refl 26649
law 26694
subst 26651 26644 26531 26693 26695
+ 1 26646
= 26647 26697
refl 26645
law 26699
subst 26698 5233 51 5234 26700
subst 26648 26649 26532 26696 26701
spec 25181 26531 25182
subst 26643 26645 26532 26702 26703
refl 26594
law 26705
subst 26642 26592 26532 26704 26706
subst 26598 26599 26540 26640 26707
spec 15582 1 15583
spec 15581 26532 26709
subst 26538 26594 26540 26708 26710
subst 26538 26540 26341 26591 26711
* 302 26343
* 4462 26346
= 26714 15579
= 26346 1
* 302 302
* 4462 4462
= 26718 1
+ 302 26530
spec 15228 26530 25613
* 1 302
+ 25179 26722
* 51 4462
* 5 4462
+ 26724 26725
= 26726 1
+ 302 26722
+ 4462 26725
= 26729 15226
= 26725 1
+ 52 26326
+ 13253 410
+ 1 410
= 26733 26734
refl 26732
law 26736
subst 26735 52 1 13256 26737
spec 23221 1 23222
subst 26731 26732 26530 26738 26739
refl 26728
law 26741
subst 26730 26722 26530 26740 26742
+ 1 26725
= 26726 26744
= 26724 1
+ 5233 233
= 26747 1
+ 51 55
+ 51 233
= 26750 302
refl 26749
law 26752
subst 26751 55 1 17340 26753
+ 1 233
= 26747 26755
refl 25180
law 26757
subst 26756 5233 51 5234 26758
subst 26748 26749 302 26754 26759
spec 25181 1 25182
subst 26746 25180 302 26760 26761
refl 26723
law 26763
subst 26745 25179 302 26762 26764
subst 26727 26728 26720 26743 26765
spec 15581 302 26709
subst 26719 26723 26720 26766 26767
subst 26719 26720 26532 26721 26768
* 302 193
* 4462 6
= 26771 15579
refl 26770
law 26773
subst 26772 193 302 4500 26774
* 1 6
= 26346 26776
refl 26343
law 26778
subst 26777 193 302 4500 26779
subst 26716 26770 26717 26775 26780
subst 26716 26717 26532 26769 26781
refl 26713
law 26783
subst 26715 26343 26532 26782 26784
* 1 26346
= 26347 26786
refl 26344
law 26788
subst 26787 193 302 4500 26789
subst 26529 26713 26533 26785 26790
subst 26529 26533 26341 26712 26791
refl 26345
law 26793
subst 26528 26344 26341 26792 26794
subst 26350 26510 26351 26527 26795
subst 26350 26351 26342 26509 26796
subst 26349 26345 26342 26797 26794
+ 51 302
+ 51 26530
* 26799 26800
+ 51 4462
+ 51 26534
* 26802 26803
= 26804 1
+ 1 26539
+ 51 26806
+ 26800 26807
+ 5 26541
+ 51 26809
+ 26803 26810
= 26811 1
+ 26530 26807
+ 51 26813
+ 26534 26810
+ 51 26815
= 26816 302
= 26815 1
+ 26326 26807
+ 1 26819
+ 410 26810
+ 5 26821
= 26822 8
= 26821 1
+ 26326 26806
+ 51 26825
+ 410 26809
+ 51 26827
= 26828 302
= 26827 1
spec 26563 26539 26564
subst 26830 26557 26339 26568 26831
refl 26826
law 26833
subst 26829 26825 26339 26832 26834
spec 26399 26806 26406
subst 26824 26826 26367 26835 26836
refl 26820
law 26838
subst 26823 26819 26367 26837 26839
spec 26570 26807 26571
subst 26818 26820 26368 26840 26841
subst 26818 26368 26341 26369 26842
refl 26814
law 26844
subst 26817 26813 26341 26843 26845
+ 26803 1
+ 51 26569
= 26847 26848
spec 15229 26530 15230
spec 26849 26807 26850
subst 26812 26814 26342 26846 26851
* 51 26800
* 302 26800
+ 26853 26854
* 51 26803
* 4462 26803
+ 26856 26857
= 26858 1
+ 26800 26854
+ 26803 26857
= 26861 26847
= 26857 1
+ 1 26335
+ 26800 26864
+ 5 26352
+ 26803 26866
= 26867 1
+ 26530 26864
+ 51 26869
+ 26534 26866
+ 51 26871
= 26872 302
= 26871 1
+ 26326 26864
+ 1 26875
+ 410 26866
+ 5 26877
= 26878 8
spec 26563 26335 26564
refl 26876
law 26881
subst 26879 26875 26539 26880 26882
spec 26570 26864 26571
subst 26874 26876 26806 26883 26884
refl 26870
law 26886
subst 26873 26869 26806 26885 26887
spec 26849 26864 26850
subst 26868 26870 26807 26888 26889
* 1 26800
+ 26853 26891
* 5 26803
+ 26856 26893
= 26894 1
+ 26800 26891
+ 26803 26893
= 26897 26847
= 26893 1
+ 52 26612
+ 13253 26614
= 26901 1
+ 1 26612
+ 5 26614
= 26904 8
refl 26903
law 26906
subst 26905 26612 26335 26621 26907
+ 1 26614
= 26901 26909
refl 26900
law 26911
subst 26910 52 1 13256 26912
subst 26902 26903 26864 26908 26913
spec 23221 26530 23222
subst 26899 26900 26864 26914 26915
refl 26896
law 26917
subst 26898 26891 26864 26916 26918
+ 1 26893
= 26894 26920
= 26856 1
+ 5233 26653
+ 5233 26655
= 26924 1
+ 51 26653
+ 51 26655
= 26927 302
refl 26926
law 26929
subst 26928 26653 26530 26682 26930
= 26924 26686
refl 26923
law 26933
subst 26932 5233 51 5234 26934
subst 26925 26926 26800 26931 26935
spec 25181 26530 25182
subst 26922 26923 26800 26936 26937
refl 26892
law 26939
subst 26921 26853 26800 26938 26940
subst 26895 26896 26865 26919 26941
spec 15581 26800 26709
subst 26863 26892 26865 26942 26943
subst 26863 26865 26807 26890 26944
refl 26860
law 26946
subst 26862 26854 26807 26945 26947
+ 1 26857
= 26858 26949
refl 26855
law 26951
subst 26950 26853 26800 26938 26952
subst 26859 26860 26808 26948 26953
* 26802 1
+ 55 15579
= 26955 26956
spec 15582 302 15583
spec 26957 26800 26958
subst 26805 26855 26808 26954 26959
subst 26805 26808 26342 26852 26960
* 193 1
s 26962
* 26799 26963
* 26802 26332
= 26965 26955
= 26332 1
+ 26530 51
+ 26534 51
= 26969 1
+ 51 26326
+ 1 26971
spec 24530 26326 24532
+ 26326 51
+ 1 26974
+ 410 51
+ 5 26976
= 26977 8
= 26397 26734
spec 15 26326 3038
spec 26979 51 26980
refl 26975
law 26982
subst 26978 26974 26971 26981 26983
spec 26570 51 26571
subst 26970 26975 26972 26984 26985
subst 26970 26972 26800 26973 26986
s 26530
= 1 26969
+ 26530 0
s 26990
+ 26534 0
s 26992
= 26993 193
add0 26530
law 26995
refl 26991
law 26997
subst 26994 26990 26530 26996 26998
addS 26530 0
law 27000
subst 26970 26991 26988 26999 27001
refl 26968
law 27003
subst 26989 26968 26988 27002 27004
= 26332 193
= 26331 1
* 302 1
* 4462 5
= 27009 1
+ 55 26326
+ 233 410
= 27012 26734
refl 27011
law 27014
subst 27013 55 1 17340 27015
spec 15581 1 26709
subst 27010 27011 26530 27016 27017
= 26331 64
refl 26962
law 27020
subst 27019 193 302 4500 27021
subst 27007 27008 26530 27018 27022
refl 26963
law 27024
subst 27006 26962 26530 27023 27025
subst 26967 26988 26968 27005 27026
subst 26967 26968 26800 26987 27027
refl 26964
law 27029
subst 26966 26963 26800 27028 27030
* 1 26332
= 26333 27032
s 193
= 20199 1
+ 302 51
+ 4462 51
= 27037 1
+ 51 4478
+ 51 4481
= 27040 302
refl 27039
law 27042
subst 27041 4478 302 4480 27043
spec 15228 51 25613
subst 27038 27039 26799 27044 27045
s 302
= 1 27037
+ 302 0
s 27049
+ 4462 0
s 27051
= 27052 193
add0 302
law 27054
refl 27050
law 27056
subst 27053 27049 302 27055 27057
addS 302 0
law 27059
subst 27038 27050 27047 27058 27060
refl 27036
law 27062
subst 27048 27036 27047 27061 27063
= 20199 193
refl 27034
law 27066
subst 27065 193 302 4500 27067
subst 27035 27047 27036 27064 27068
subst 27035 27036 26799 27046 27069
* 27034 26963
refl 27071
law 27072
subst 27033 27034 26799 27070 27073
subst 26334 26964 26801 27031 27074
subst 26334 26801 26342 26961 27075
subst 26334 26342 26345 26798 27076
subst 26329 193 5 26330 27077
mp 26322 26323 27078
intro 27079
mp 26319 3038 27080
intro 27081
gen 27082
mp 196 26313 27083
intro 27084
dne 27085
intro 27086
gen 27087
mp 418 26311 27088
intro 27089
spec 13281 1 13282
mp 315 27091 3038
mp 11682 27092 11722
intro 27093
mp 192 11734 27094
intro 27095
gen 27096
mp 409 27090 27097
intro 27098
imp 396 89
all 27100
= 21836 17
imp 27102 89
all 27103
imp 27104 89
imp 27105 89
imp 687 27106
imp 27107 89
imp 27108 89
all 27109
imp 27110 89
* 193 5
spec 386 27112 3038
spec 27111 17 27113
imp 695 89
all 27115
imp 27116 89
spec 27115 1 3038
imp 21843 695
* 452 1
+ 27120 5
= 27121 583
imp 27122 89
all 27123
imp 27124 89
imp 27125 89
imp 19700 27126
imp 27127 89
imp 27128 19709
all 27129
= 389 590
imp 27131 89
all 27132
imp 27133 89
imp 27134 89
imp 257 27135
imp 27136 89
= 590 259
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
imp 257 27142
imp 27143 89
imp 27137 27144
all 27145
all 27146
spec 400 112 3038
spec 27147 17 27148
spec 27130 5 27149
spec 27119 1 27150
mp 396 27151 3038
mp 266 27118 27152
intro 27153
mp 27117 3038 27154
intro 27155
gen 27156
mp 27101 27114 27157
intro 27158
dne 27159
gen 27160
gen 27161
gen 27162
mp 407 27099 27163
intro 27164
mp 395 3038 21982
intro 27166
dne 27167
mp 257 3038 27168
mp 393 3038 3038
intro 27170
intro 27171
mp 395 3038 27172
intro 27173
dne 27174
spec 535 1 3038
= 1 21995
subst 27177 389 127 3038 22003
subst 6055 389 259 22004 27178
mp 260 27176 27179
intro 27180
mp 537 3038 27181
intro 27182
gen 27183
mp 392 27175 27184
intro 27185
dne 27186
mp 263 27169 27187
intro 27188
intro 27189
gen 27190
gen 27191
gen 27192
gen 27193
mp 401 27165 27194
intro 27195
= 375 168
imp 27197 89
all 27198
imp 27199 89
imp 27200 89
imp 373 27201
imp 27202 89
imp 27203 89
all 27204
imp 27205 89
imp 385 27206
all 27207
= 7 168
imp 27209 89
all 27210
imp 27211 89
+ 1403 5
= 27213 0
imp 27214 89
all 27215
imp 27216 89
imp 27217 89
imp 27212 27218
imp 27219 89
imp 27220 89
all 27221
imp 27222 89
ind 385
+ 58 0
= 27225 0
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
imp 306 27230
imp 27231 89
spec 27221 0 3038
mp 306 3038 25563
* 193 0
+ 27235 0
= 27236 0
spec 27227 0 3038
* 6 0
+ 27239 0
= 27240 1
mul0 193
law 27242
add0 27235
law 27244
subst 27241 27235 0 27243 27245
mp 27237 27238 27246
intro 27247
mp 27229 27234 27248
intro 27249
mp 27232 27233 27250
intro 27251
mp 27223 27224 27252
+ 642 5
= 27254 369
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
imp 12851 27259
imp 27260 89
imp 27261 89
all 27262
imp 27263 89
mp 379 3038 3038
intro 27265
intro 27266
mp 381 3038 27267
intro 27268
dne 27269
+ 14396 5
= 27271 632
imp 27272 89
all 27273
imp 27274 89
imp 27275 89
imp 24769 27276
imp 27277 89
imp 27278 89
all 27279
imp 27280 89
= 6 369
imp 27282 89
= 12143 632
imp 27284 89
all 27285
imp 27286 89
+ 642 168
= 27288 369
imp 27289 89
all 27290
imp 27291 89
imp 27292 89
imp 27287 27293
imp 27294 89
spec 27279 6 3038
imp 25592 89
imp 27297 12203
imp 18823 27298
spec 210 6 3038
spec 27299 369 27300
mp 21193 27301 3038
mp 27283 27302 3038
mp 27287 3038 27303
+ 374 6
= 27305 168
spec 27290 1 3038
+ 639 168
= 27308 1
s 375
s 22025
= 27311 193
refl 27310
law 27313
subst 27312 375 17 3038 27314
addS 374 5
law 27316
subst 27309 27310 168 27315 27317
mp 27306 27307 27318
intro 27319
mp 27292 27304 27320
intro 27321
mp 27295 27296 27322
intro 27323
mp 27281 3038 27324
intro 27325
+ 642 0
= 27327 369
imp 27328 89
all 27329
imp 27330 89
imp 27331 89
imp 14261 27332
imp 27333 89
spec 27279 0 3038
spec 306 112 3038
mp 14261 3038 27336
* 369 193
+ 27338 0
= 27339 168
spec 27329 193 3038
+ 22428 0
= 27342 1
+ 374 369
= 22273 1
+ 64 1
+ 64 168
= 27346 27347
= 1 632
= 1 168
refl 6
law 27351
subst 27350 6 369 3038 27352
refl 369
law 27354
subst 27349 369 6 27353 27355
+ 58 6
refl 27357
law 27358
subst 27348 6 369 27356 27359
subst 27345 27305 168 27318 27360
mulS 369 1
law 27362
add0 27338
law 27364
subst 27343 27338 27344 27363 27365
subst 27343 27344 168 27361 27366
mp 27340 27341 27367
intro 27368
mp 27331 27337 27369
intro 27370
mp 27334 27335 27371
intro 27372
mp 27281 3038 27373
intro 27374
mp 27283 27326 27375
intro 27376
dne 27377
mp 27281 3038 27378
intro 27379
gen 27380
mp 378 27270 27381
intro 27382
dne 27383
intro 27384
mp 381 3038 22164
intro 27386
dne 27387
mp 373 27385 27388
mp 27264 3038 27389
intro 27390
gen 27391
mp 384 3038 27392
intro 27393
dne 27394
intro 27395
gen 27396
mp 27208 27253 27397
gen 27398
mp 387 27196 27399
intro 27400
imp 12208 354
imp 315 27402
all 27403
imp 27404 358
imp 27405 89
imp 27406 89
imp 315 27407
imp 27408 89
imp 27409 89
all 27410
imp 27411 89
imp 366 27412
all 27413
imp 11655 354
imp 315 27415
all 27416
imp 27417 200
imp 27418 89
imp 27419 89
imp 315 27420
imp 27421 89
imp 27422 89
all 27423
imp 27424 89
ind 366
= 59 168
imp 27427 89
all 27428
imp 27429 89
imp 11655 27430
imp 315 27431
all 27432
imp 102 89
imp 27433 27434
imp 27435 89
imp 27436 89
imp 306 27437
imp 27438 89
spec 27423 193 3038
= 302 0
imp 27441 89
all 27442
imp 27443 89
spec 181 0 3038
imp 108 315
imp 311 27446
all 27447
spec 125 51 3038
spec 27448 1 27449
spec 27447 0 27450
mp 315 27451 3038
mp 11655 27452 3038
mp 27444 27445 27453
intro 27454
dne 27455
intro 27456
intro 27457
gen 27458
mp 27433 3038 27459
mp 102 27460 21818
intro 27461
mp 27436 27234 27462
intro 27463
mp 27439 27440 27464
intro 27465
mp 27425 27426 27466
= 8 632
imp 27468 89
all 27469
imp 27470 89
imp 27471 354
imp 315 27472
all 27473
imp 706 89
imp 27474 27475
imp 27476 89
imp 27477 89
imp 315 27478
imp 27479 89
imp 27480 89
all 27481
imp 27482 89
* 5 168
= 302 27484
imp 27485 89
all 27486
imp 27487 89
* 17 369
= 59 27489
imp 27490 89
all 27491
imp 27492 89
imp 12208 27493
imp 315 27494
all 27495
= 113 27484
imp 27497 89
all 27498
imp 27499 89
imp 27500 89
imp 27496 27501
imp 27502 89
imp 27503 89
imp 27488 27504
imp 27505 89
spec 27481 26776 3038
= 302 168
imp 27508 89
all 27509
imp 27510 89
spec 322 1 3038
spec 321 6 27512
mp 315 27513 3038
spec 306 5 3038
mp 27511 27514 27515
mp 27488 3038 27516
imp 27350 89
imp 7866 89
all 27519
imp 27520 89
= 70 148
imp 27522 89
all 27523
imp 27524 89
imp 27521 27525
spec 335 1 3038
spec 334 5 27527
spec 27526 168 27528
imp 434 487
imp 315 27530
spec 27531 1 3038
mp 315 27532 3038
spec 337 17 24887
spec 209 168 22516
mp 12208 27535 3038
mp 27518 27536 3038
mp 373 27534 27537
mp 350 27533 27538
mp 354 27529 27539
mp 27493 3038 27540
intro 27541
= 64 27484
spec 27491 5 3038
= 16902 27489
subst 4801 1 168 3038 4901
* 1 369
= 374 27547
spec 66 168 3038
spec 27548 5 27549
subst 27545 168 1 27546 27550
mp 27543 27544 27551
intro 27552
mp 27493 3038 27553
intro 27554
mp 27518 27542 27555
intro 27556
dne 27557
intro 27558
intro 27559
gen 27560
mp 27496 3038 27561
= 8 27484
imp 27563 89
all 27564
imp 27565 89
spec 20991 1 20992
spec 22660 26776 27567
mp 121 27568 3038
spec 345 1 3038
spec 344 6 27570
mp 27511 27571 27515
mp 27566 27569 27572
mp 27500 27562 27573
intro 27574
mp 27503 27517 27575
intro 27576
mp 27506 27507 27577
intro 27578
intro 27579
mp 121 3038 3038
intro 27581
intro 27582
mp 359 3038 27583
intro 27584
dne 27585
mp 121 27580 27586
intro 27587
mp 357 3038 3038
intro 27589
intro 27590
mp 359 3038 27591
intro 27592
dne 27593
mp 357 27588 27594
intro 27595
mp 360 3038 3038
intro 27597
intro 27598
mp 362 3038 27599
intro 27600
dne 27601
mp 360 27596 27602
intro 27603
mp 362 3038 21158
intro 27605
dne 27606
mp 315 27604 27607
intro 27608
mp 363 27609 3038
mp 27483 3038 27610
intro 27611
gen 27612
mp 365 3038 27613
intro 27614
dne 27615
intro 27616
gen 27617
mp 27414 27467 27618
gen 27619
mp 368 27401 27620
intro 27621
+ 23161 1
= 27623 69
imp 27624 89
all 27625
imp 27626 89
= 25 23161
imp 27628 89
all 27629
imp 27630 89
= 113 23919
imp 27632 89
all 27633
imp 27634 89
+ 23919 1
= 27636 5
imp 27637 89
all 27638
imp 27639 89
imp 27640 121
imp 27635 27641
spec 22661 13253 22662
spec 27642 59 27643
= 5 13253
spec 4798 13253 4799
= 1 23161
refl 13253
law 27648
subst 27647 13253 5 23179 27649
mp 27645 27646 27650
mp 27631 27644 27651
= 27636 148
imp 27653 89
all 27654
imp 27655 89
imp 315 27656
imp 7596 27657
= 147 7601
imp 27659 89
all 27660
imp 27661 89
imp 108 27662
imp 7600 27663
all 27664
= 7613 148
imp 27666 89
all 27667
imp 27668 89
imp 108 27669
imp 2880 27670
all 27671
all 27672
spec 157 5 3038
spec 27673 5 27674
spec 27665 51 27675
spec 27658 1 27676
mp 12998 27677 21187
mp 315 27678 3038
mp 27627 27652 27679
intro 27680
gen 27681
gen 27682
mp 346 27622 27683
intro 27684
+ 9564 1
= 27686 4481
imp 27687 89
all 27688
imp 27689 89
= 9507 18
imp 27691 89
all 27692
imp 27693 89
imp 27694 5015
all 27695
spec 166 5 3038
spec 27696 1 27697
spec 164 51 27698
= 169 4481
imp 27700 89
all 27701
imp 27702 89
= 27686 168
imp 27704 89
all 27705
imp 27706 89
+ 9568 1
= 27708 369
imp 27709 89
all 27710
imp 27711 89
= 27708 5
imp 27713 89
all 27714
imp 27715 89
imp 18823 27716
imp 27712 27717
+ 23316 1
= 27719 17
imp 27720 89
all 27721
imp 27722 89
= 27719 5
imp 27724 89
all 27725
imp 27726 89
imp 108 27727
imp 27723 27728
all 27729
spec 125 4481 3038
spec 27730 6 27731
spec 27718 4478 27732
= 4481 6
imp 25595 27716
spec 110 4481 3038
spec 27735 6 27736
subst 27350 6 4462 25606 27352
subst 25595 4462 6 27738 25593
mp 27734 27737 27739
mp 27707 27733 27740
= 7 4481
imp 27742 89
all 27743
imp 27744 89
= 736 168
imp 27746 89
all 27747
imp 27748 89
imp 186 18823
imp 27749 27750
spec 18828 193 18829
spec 27751 4478 27752
mp 173 27753 3038
= 193 4478
imp 4477 186
spec 110 193 3038
spec 27756 4478 27757
subst 4482 4478 302 4480 4498
subst 4477 302 4478 27759 4500
mp 27755 27758 27760
mp 27745 27754 27761
mp 27703 27741 27762
mp 27690 27699 27763
intro 27764
gen 27765
gen 27766
mp 339 27685 27767
intro 27768
= 6144 419
imp 27770 89
all 27771
imp 27772 89
* 112 64
= 27774 69
spec 27771 64 3038
* 127 13368
= 27777 1
* 324 5
* 7601 17
= 27780 16902
refl 27779
law 27782
subst 27781 324 17 3038 27783
= 1 27780
spec 16624 1 16625
spec 23964 5 27786
subst 27785 27779 27774 27787 27783
subst 27778 27779 69 27784 27788
mp 27775 27776 27789
intro 27790
mp 27773 3038 27791
intro 27792
gen 27793
mp 327 3038 27794
intro 27795
dne 27796
intro 27797
gen 27798
gen 27799
gen 27800
mp 336 27769 27801
intro 27802
+ 5233 1
= 27804 69
imp 27805 89
all 27806
imp 27807 89
= 302 5233
imp 27809 89
all 27810
imp 27811 89
= 27804 5
imp 27813 89
all 27814
imp 27815 89
imp 27816 315
imp 27812 27817
spec 27448 5233 27449
spec 27818 59 27819
= 51 5233
= 51 1
imp 27822 315
spec 110 51 3038
spec 27823 5233 27824
= 1 5233
refl 5233
law 27827
subst 27826 5233 51 5234 27828
mp 27821 27825 27829
mp 27812 27820 27830
= 27804 148
imp 27832 89
all 27833
imp 27834 89
imp 315 27835
imp 564 27836
= 22710 7601
imp 27838 89
all 27839
imp 27840 89
imp 108 27841
imp 430 27842
all 27843
spec 22725 5 22726
spec 27844 51 27845
spec 27837 1 27846
mp 311 27847 3038
mp 315 27848 3038
mp 27808 27831 27849
intro 27850
intro 27851
gen 27852
gen 27853
mp 323 27803 27854
intro 27855
imp 97 306
spec 175 0 3038
spec 27857 1 27858
mp 97 27859 11688
gen 27860
mp 307 27856 27861
intro 27862
= 51 240
imp 27864 89
all 27865
imp 27866 89
imp 27867 89
imp 238 27868
imp 27869 89
= 51 259
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
imp 257 27875
imp 27876 89
= 51 278
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
imp 276 27882
imp 27883 89
imp 27877 27884
imp 251 27885
all 27886
all 27887
imp 27870 89
imp 27888 27889
imp 27890 89
imp 27891 89
imp 27870 27892
imp 27893 89
imp 27894 89
all 27895
imp 27896 89
spec 299 51 3038
s 5233
= 232 27899
imp 27900 89
all 27901
imp 27902 89
* 1 27899
+ 27904 51
= 51 27905
imp 27906 89
all 27907
imp 27908 89
imp 27909 89
imp 27903 27910
imp 27911 89
* 168 51
s 27913
= 7 27914
imp 27915 89
all 27916
imp 27917 89
* 1 27914
+ 27919 5
= 51 27920
imp 27921 89
all 27922
imp 27923 89
imp 27924 89
imp 27918 27925
imp 27926 89
* 270 51
s 27928
= 269 27929
imp 27930 89
all 27931
imp 27932 89
* 1 27929
+ 27934 267
= 51 27935
imp 27936 89
all 27937
imp 27938 89
imp 27939 89
imp 27933 27940
imp 27941 89
imp 27927 27942
imp 251 27943
all 27944
all 27945
imp 27912 89
imp 27946 27947
imp 27948 89
imp 27949 89
imp 27912 27950
imp 27951 89
spec 27895 51 3038
+ 231 0
= 27954 27899
spec 27901 0 3038
= 27954 1
+ 51 51
= 1 27899
= 27899 1
= 1 27958
= 27958 1
+ 51 0
s 27963
= 27964 193
refl 27964
law 27966
subst 27965 27963 51 12859 27967
addS 51 0
law 27969
subst 27962 27964 231 27968 27970
refl 27958
law 27972
subst 27961 27958 231 27971 27973
= 27899 193
refl 27899
law 27976
subst 27975 5233 51 5234 27977
subst 27960 231 27958 27974 27978
subst 27959 27899 27958 27979 27977
+ 27958 0
add0 27958
law 27982
= 27954 4484
refl 27954
law 27985
subst 27984 231 27958 27974 27986
subst 27957 27981 27958 27983 27987
subst 27957 27958 27899 27980 27988
mp 27955 27956 27989
intro 27990
mp 27903 3038 27991
* 0 27899
+ 27993 51
= 51 27994
spec 27907 0 3038
= 1 27994
= 27994 1
+ 0 51
spec 3 51 3038
= 27994 4478
= 27993 1
* 0 27958
spec 49 27958 3038
= 27993 48
refl 27993
law 28006
subst 28005 27899 27958 27979 28007
subst 28002 28003 0 28004 28008
refl 27994
law 28010
subst 28001 27993 0 28009 28011
subst 27998 27999 51 28000 28012
subst 27997 27994 51 28013 28011
mp 27995 27996 28014
intro 28015
mp 27909 27992 28016
intro 28017
mp 27912 3038 28018
mp 27946 3038 21236
mp 27912 28020 28018
intro 28021
mp 27949 28019 28022
intro 28023
mp 27952 27953 28024
intro 28025
mp 27897 27898 28026
intro 28027
mp 301 27863 28028
intro 28029
imp 117 89
= 221 220
* 112 193
= 220 28033
imp 28034 12249
imp 1770 28035
= 28033 221
imp 28037 6684
imp 5015 28038
all 28039
spec 226 5 3038
spec 28040 17 28041
spec 28036 1 28042
imp 27475 434
spec 206 17 3038
spec 28044 5 28045
mp 28031 28046 3038
mp 446 28043 28047
* 112 6
= 1 28049
refl 220
law 28051
subst 28050 220 221 3038 28052
mp 28032 28048 28053
subst 6058 5 17 28054 6142
mp 37 3038 28055
intro 28056
= 28033 220
imp 28058 12247
imp 132 28059
* 127 193
= 28061 221
= 127 5
imp 28062 28063
imp 5530 28064
all 28065
spec 226 17 3038
spec 28066 5 28067
spec 28060 1 28068
mp 117 28069 3038
mp 222 28070 3038
mp 37 3038 28071
intro 28072
mp 28031 28057 28073
intro 28074
dne 28075
intro 28076
gen 28077
gen 28078
gen 28079
mp 230 28030 28080
intro 28081
= 26776 0
= 127 128
= 1 2980
refl 5070
law 28086
subst 28085 5070 112 8913 28087
subst 28084 0 1 11722 28088
subst 13359 113 17 3038 28089
intro 28090
= 27346 0
= 16891 0
imp 28093 191
spec 218 64 3038
spec 28094 1 28095
+ 13368 5
= 28097 1
= 1 27484
mulS 1 5
law 28100
refl 26776
law 28102
subst 28099 26776 27346 28101 28103
subst 28098 26776 0 3038 28104
mp 28092 28096 28105
mp 191 28091 28106
intro 28107
+ 28049 26776
+ 28049 0
= 28109 28110
+ 1 27484
= 28112 4484
= 27484 0
imp 28113 28114
+ 1 27489
= 28116 13
= 27489 5
imp 28117 28118
all 28119
spec 46 26776 3038
spec 28120 0 28121
spec 28115 28049 28122
* 127 168
+ 28124 27484
= 28125 1
* 113 6
* 3666 168
= 28128 1
* 17 6
* 112 168
= 28131 1
+ 28124 0
= 1 28133
add0 28049
law 28135
refl 28110
law 28137
subst 28134 28110 28049 28136 28138
= 1 28124
refl 28049
law 28141
subst 28140 28049 28130 3038 28142
subst 28132 28049 28110 28139 28143
* 1 168
= 28128 28145
refl 28127
law 28147
subst 28146 113 17 3038 28148
subst 28129 28130 28110 28144 28149
+ 16126 112
+ 64 28151
+ 1 28152
= 1 28128
* 4752 4462
+ 5 127
* 28156 5663
= 28157 1
+ 1 64
+ 28159 28151
+ 25827 1
+ 5 16891
= 28161 28162
spec 22 64 23108
spec 28163 28151 28164
* 1 4462
* 112 4462
+ 28166 28167
* 5 5663
* 127 5663
+ 28169 28170
= 28171 1
+ 28159 28167
+ 25827 28170
= 28174 28161
= 28170 1
+ 112 16126
spec 4756 16126 4757
+ 23919 148
* 127 51
+ 28180 146
= 28181 1
+ 112 148
+ 127 146
= 28184 128
refl 28183
law 28186
subst 28185 148 16126 24435 28187
= 28181 26120
spec 53 112 3038
refl 28179
law 28191
subst 28189 23919 112 28190 28192
subst 28182 28183 28177 28188 28193
* 127 302
+ 28180 6144
= 28195 28196
spec 25905 51 25906
spec 28197 5 28198
subst 28176 28179 28177 28194 28199
subst 28176 28177 28151 28178 28200
refl 28173
law 28202
subst 28175 28167 28151 28201 28203
+ 1 28170
= 28171 28205
= 28169 1
+ 52 64
+ 13253 13368
+ 1 13368
= 28209 28210
refl 28208
law 28212
subst 28211 52 1 13256 28213
spec 23221 5 23222
subst 28207 28208 28159 28214 28215
refl 28168
law 28217
subst 28206 28166 28159 28216 28218
subst 28172 28173 28160 28204 28219
* 28156 1
+ 59 6144
= 28221 28222
spec 79 112 23232
spec 28223 4462 28224
subst 28158 28168 28160 28220 28225
subst 28158 28160 28153 28165 28226
* 4752 6
* 28156 168
= 28229 28221
refl 28228
law 28231
subst 28230 6 4462 25606 28232
subst 28146 113 4752 4758 28148
subst 28129 28228 28155 28233 28234
subst 28129 28155 28153 28227 28235
subst 28154 28127 28153 28236 28148
+ 28151 28159
+ 16172 127
+ 28239 25827
= 28240 1
+ 64 112
+ 1 28242
+ 16126 28243
+ 13368 127
+ 5 28245
+ 16172 28246
= 28247 1
+ 16126 28242
+ 1 28249
+ 16172 28245
+ 5 28251
= 28252 8
+ 16172 16891
+ 13368 25039
= 28254 28255
spec 26012 64 26013
spec 28256 112 28257
refl 28250
law 28259
subst 28253 28249 28152 28258 28260
spec 26012 1 26013
spec 25041 28242 28262
subst 28248 28250 28153 28261 28263
+ 112 28159
+ 16126 28265
+ 127 25827
+ 16172 28267
= 28268 25039
= 28267 1
+ 112 64
+ 1 28271
+ 127 13368
+ 5 28273
= 28274 8
spec 4756 64 4757
refl 28272
law 28277
subst 28275 28271 28242 28276 28278
spec 9487 64 23546
subst 28270 28272 28243 28279 28280
refl 28266
law 28282
subst 28269 28265 28243 28281 28283
+ 28239 1
+ 16172 128
= 28285 28286
+ 16128 5
+ 28288 1
= 28289 26008
all 28290
spec 23 16126 3038
spec 28291 112 28292
spec 28287 28159 28293
subst 28241 28266 28244 28284 28294
subst 28241 28244 28153 28264 28295
+ 28151 26776
+ 28239 27484
= 28298 28285
= 27484 1
= 27484 59
subst 28301 6 4462 25606 28103
subst 28300 28166 28159 28216 28302
refl 28297
law 28304
subst 28299 26776 28159 28303 28305
= 28125 28112
= 28124 1
= 28124 6144
subst 28309 6 4462 25606 28142
subst 28308 28167 28151 28201 28310
refl 28109
law 28312
subst 28307 28049 28151 28311 28313
subst 28126 28297 28238 28306 28314
subst 28126 28238 28153 28296 28315
subst 28126 28153 28127 28237 28316
subst 28126 28127 28110 28150 28317
mp 28111 28123 28318
mp 28083 28108 28319
mp 12247 3038 28320
intro 28321
gen 28322
mp 116 3038 28323
intro 28324
dne 28325
intro 28326
intro 28327
gen 28328
gen 28329
gen 28330
mp 227 28082 28331
intro 28332
+ 5 193
= 28334 0
= 193 0
imp 28335 28336
imp 217 28337
all 28338
= 4484 0
imp 28340 890
ind 217
mp 28341 28342 6887
= 9 0
nz 8
law 28345
s 18
= 28347 1
+ 17 6
= 1 28349
addS 5 1
law 28351
refl 28334
law 28353
subst 28350 28334 9 28352 28354
subst 28348 28334 0 3038 28355
mp 28344 28346 28356
intro 28357
dne 28358
intro 28359
intro 28360
gen 28361
mp 28339 28343 28362
gen 28363
mp 219 28333 28364
intro 28365
spec 20180 1 20181
mp 108 28367 3038
mp 187 28368 3038
mp 186 19568 28369
mp 204 28370 3038
mp 12993 19564 28371
intro 28372
dne 28373
intro 28374
intro 28375
gen 28376
gen 28377
mp 215 28366 28378
intro 28379
spec 1763 1 3038
= 12320 1
= 1 133
refl 135
law 28384
subst 28383 135 17 3038 28385
subst 9651 17 135 28386 10398
= 12320 128
= 1 4750
subst 28389 4776 4753 4780 4778
+ 9542 1
+ 23294 5
= 28392 1
+ 23294 1
= 28394 4032
spec 15229 112 15230
spec 28395 1 28396
subst 28393 4519 4753 4761 28397
= 12320 13
refl 736
law 28400
subst 28399 369 9542 24075 28401
subst 28382 28391 4753 28398 28402
subst 28382 4753 4776 28390 28403
subst 28388 193 5 26330 28404
subst 28382 135 17 28387 28405
mp 1728 28381 28406
intro 28407
mp 1765 3038 28408
intro 28409
gen 28410
mp 196 11735 28411
intro 28412
dne 28413
mp 1731 3038 28414
intro 28415
= 112 113
subst 28417 0 1 11722 5218
subst 6366 25 5 3038 28418
mp 37 3038 28419
intro 28420
dne 28421
mp 1731 3038 28422
intro 28423
mp 192 28416 28424
intro 28425
dne 28426
mp 1731 3038 28427
intro 28428
gen 28429
mp 107 3038 28430
intro 28431
dne 28432
intro 28433
intro 28434
gen 28435
gen 28436
mp 211 28380 28437
intro 28438
imp 1314 12152
all 28440
imp 206 28441
all 28442
imp 97 89
imp 28444 11655
all 28445
ind 206
mp 97 3038 11688
intro 28448
dne 28449
intro 28450
gen 28451
mp 28446 28447 28452
spec 175 1 3038
spec 174 17 28454
spec 28044 1 3038
= 633 6
imp 28457 89
all 28458
imp 28459 89
imp 706 28460
spec 175 17 3038
spec 28461 1 28462
mp 121 28463 3038
subst 12255 193 5 26330 28464
mp 1731 3038 28465
intro 28466
mp 358 28456 28467
mp 350 28455 28468
subst 27471 193 5 26330 28469
mp 11544 3038 28470
intro 28471
gen 28472
mp 196 11735 28473
intro 28474
dne 28475
mp 12152 3038 28476
intro 28477
spec 97 6 3038
subst 12208 0 1 11722 28479
mp 12152 3038 28480
intro 28481
mp 192 28478 28482
intro 28483
dne 28484
intro 28485
gen 28486
intro 28487
gen 28488
mp 28443 28453 28489
mp 207 28439 28490
intro 28491
imp 28336 89
= 6 193
imp 28494 89
all 28495
imp 28496 89
imp 28493 28497
imp 198 28498
all 28499
imp 890 89
= 0 193
imp 28502 89
all 28503
imp 28504 89
imp 28501 28505
ind 198
mp 890 3038 6886
intro 28508
dne 28509
intro 28510
mp 28506 28507 28511
= 193 193
spec 28495 1 3038
refl 193
law 28515
mp 28513 28514 28516
intro 28517
intro 28518
intro 28519
gen 28520
mp 28500 28512 28521
mp 199 28492 28522
intro 28523
spec 110 1 3038
spec 109 5 28525
subst 6058 5 1 3038 6142
mp 4801 28526 28527
mp 204 19569 28528
mp 12993 19564 28529
intro 28530
intro 28531
gen 28532
gen 28533
mp 190 28524 28534
intro 28535
nz 1
law 28537
= 28334 4486
+ 1 6
= 28540 4484
= 6 0
imp 28541 28542
+ 1 168
= 28544 13
= 168 5
imp 28545 28546
all 28547
spec 46 193 3038
spec 28548 0 28549
spec 28543 5 28550
= 28349 1
= 1 5075
refl 4486
law 28554
subst 28553 4486 5 13248 28555
subst 25577 5 4486 28556 3038
+ 17 4462
= 28558 1
+ 17 302
= 28560 25586
spec 23388 51 23389
spec 28561 1 28562
subst 28559 15227 25574 25584 28563
= 28349 25
subst 28565 193 302 4500 28354
subst 28552 24529 25574 28564 28566
subst 28552 25574 7 25611 28567
subst 28552 7 4486 28557 28568
mp 28539 28551 28569
mp 28336 28538 28570
mp 89 3038 28571
intro 28572
gen 28573
mp 179 3038 28574
intro 28575
dne 28576
intro 28577
gen 28578
mp 182 28536 28579
intro 28580
spec 27747 1 3038
+ 369 5
= 28583 193
subst 6691 25 5 3038 6703
subst 6058 5 25 28585 6142
= 28583 1
+ 51 42
s 25
s 135
= 1 28590
= 28590 1
+ 42 51
+ 5 112
+ 28594 51
= 28595 1
+ 1 5663
spec 24530 17 24532
+ 1 9564
+ 5 9568
= 28600 8
refl 28599
law 28602
subst 28601 9564 5663 9567 28603
+ 28594 1
= 28605 23386
spec 22 17 23108
spec 28606 51 28607
subst 28596 28599 28597 28604 28608
subst 28596 28597 28588 28598 28609
s 42
= 1 28595
+ 42 0
s 28613
+ 28594 0
s 28615
= 28616 193
add0 42
law 28618
refl 28614
law 28620
subst 28617 28613 42 28619 28621
addS 42 0
law 28623
subst 28596 28614 28611 28622 28624
refl 28593
law 28626
subst 28612 28593 28611 28625 28627
= 28590 193
spec 9565 1 9566
refl 28589
law 28631
subst 28629 25 42 28630 28632
subst 28592 28611 28593 28628 28633
subst 28592 28593 28588 28610 28634
subst 28591 28589 28588 28635 28632
+ 9542 5
= 28637 1
+ 51 135
= 28639 302
refl 25586
law 28641
subst 28640 25 42 28630 28642
= 28391 4519
spec 15229 17 15230
spec 28644 1 28645
subst 28638 25586 28588 28643 28646
= 28583 13
refl 169
law 28649
subst 28648 168 5663 9583 28650
subst 28587 25585 28588 28647 28651
subst 28587 28588 28589 28636 28652
subst 28584 25 5 28586 28653
mp 170 28582 28654
intro 28655
mp 27749 3038 28656
intro 28657
gen 28658
mp 107 3038 28659
intro 28660
dne 28661
intro 28662
gen 28663
gen 28664
mp 176 28581 28665
intro 28666
+ 113 5
= 28668 18
= 9507 113
= 3666 112
imp 28670 28671
= 20718 8
= 2217 5
imp 28673 28674
all 28675
spec 40 113 3038
spec 28676 17 28677
spec 28672 5 28678
+ 3666 17
= 28680 1
+ 1 28594
+ 133 5
= 1 28683
= 28683 1
+ 17 127
+ 28686 5
= 28687 1
+ 5 4752
spec 32 112 23404
+ 17 3666
= 28691 25
refl 23386
law 28693
subst 28692 113 4752 4758 28694
+ 28686 1
+ 17 128
= 28696 28697
spec 23067 112 23068
spec 28698 1 28699
subst 28688 23386 28689 28695 28700
subst 28688 28689 28682 28690 28701
= 28683 13
spec 4756 5 4757
refl 159
law 28705
subst 28703 135 28594 28704 28706
subst 28685 28605 28682 28702 28707
subst 28684 159 28682 28708 28706
+ 4752 5
+ 28156 17
= 28711 1
+ 1 135
+ 5 133
= 28714 8
refl 28713
law 28716
subst 28715 135 28594 28704 28717
+ 28156 1
= 28719 9486
spec 22 112 23108
spec 28720 5 28721
subst 28712 28713 28682 28718 28722
= 28680 42
refl 28668
law 28725
subst 28724 113 4752 4758 28726
subst 28681 28710 28682 28723 28727
subst 28681 28682 159 28709 28728
subst 28681 159 18 3038 28729
mp 28669 28679 28730
mp 114 9649 28731
intro 28732
mp 132 3038 28733
intro 28734
gen 28735
mp 162 3038 28736
intro 28737
dne 28738
intro 28739
gen 28740
gen 28741
gen 28742
mp 167 28667 28743
intro 28744
+ 16628 1
= 28746 146
imp 28747 89
all 28748
imp 28749 89
+ 16630 1
= 28751 16628
imp 28752 89
all 28753
imp 28754 89
+ 16126 6144
+ 16628 28756
= 28757 146
spec 28753 28756 3038
+ 16172 64
+ 16630 28760
= 28761 13399
= 1 3671
refl 546
law 28764
subst 28763 546 127 3038 28765
subst 18154 127 546 28766 18290
* 3671 5
+ 16172 28768
+ 16630 28769
* 3671 1
= 28770 28771
= 1 3666
refl 113
law 28774
subst 28773 113 17 3038 28775
subst 9651 17 113 28776 10398
= 28770 1
+ 16126 16128
+ 16667 28779
+ 64 28780
* 546 113
* 3671 3666
= 1 28783
= 28783 1
+ 5 435
* 28786 4752
+ 17 583
* 28788 28156
= 28789 1
+ 64 16126
+ 16667 16128
+ 28791 28792
+ 13368 16172
+ 14086 16145
+ 28794 28795
= 28796 1
+ 16126 28792
+ 64 28798
+ 16172 28795
+ 13368 28800
= 28801 16891
+ 16172 23039
+ 14086 25039
= 28803 28804
spec 26012 16667 26013
spec 28805 16128 28806
refl 28799
law 28808
subst 28802 28798 28780 28807 28809
+ 28794 1
= 28811 28255
spec 17799 16126 17800
spec 28812 28792 28813
subst 28797 28799 28781 28810 28814
* 5 4752
* 435 4752
+ 28816 28817
* 17 28156
* 583 28156
+ 28819 28820
= 28821 1
+ 28791 28817
+ 28794 28820
= 28824 28811
= 28820 1
+ 16675 16628
+ 14094 16630
= 28828 1
+ 16667 16628
+ 14086 16630
= 28831 23039
refl 28830
law 28833
subst 28832 16628 16128 16633 28834
+ 1 16630
= 28828 28836
refl 28827
law 28838
subst 28837 16675 16667 16680 28839
subst 28829 28830 28792 28835 28840
* 583 8
+ 14094 13351
= 28842 28843
spec 16755 1 16756
spec 28844 112 28845
subst 28826 28827 28792 28841 28846
refl 28823
law 28848
subst 28825 28817 28792 28847 28849
+ 1 28820
= 28821 28851
= 28819 1
+ 59 16126
+ 69 16172
= 28855 25849
refl 28854
law 28857
subst 28856 59 64 16905 28858
spec 72 112 17324
subst 28853 28854 28791 28859 28860
refl 28818
law 28862
subst 28852 28816 28791 28861 28863
subst 28822 28823 28793 28850 28864
* 28788 1
+ 70 13351
= 28866 28867
spec 16939 435 16940
spec 28868 4752 28869
subst 28790 28818 28793 28865 28870
subst 28790 28793 28781 28815 28871
* 28786 113
* 28788 3666
= 28874 28866
refl 28873
law 28876
subst 28875 113 4752 4758 28877
* 1 3666
= 28783 28879
spec 9498 5 9499
refl 28782
law 28882
subst 28880 546 28786 28881 28883
subst 28785 28873 28787 28878 28884
subst 28785 28787 28781 28872 28885
subst 28784 28782 28781 28886 28883
+ 16667 16126
+ 64 28888
+ 16128 28889
+ 14086 16172
+ 13368 28891
+ 16145 28892
= 28893 1
+ 16128 28888
+ 64 28895
+ 16145 28891
+ 13368 28897
= 28898 16891
= 28897 1
+ 16128 16126
+ 16667 28901
+ 16145 16172
+ 14086 28903
= 28904 23039
+ 16145 1
+ 1 16145
= 28906 28907
spec 15 16128 3038
spec 28908 16126 28909
refl 28902
law 28911
subst 28905 28901 28779 28910 28912
+ 16145 23039
+ 14086 28906
= 28914 28915
+ 16166 8
+ 16166 1
+ 5 28918
= 28917 28919
all 28920
spec 34 16128 3038
spec 28921 16667 28922
spec 28916 16126 28923
subst 28900 28902 28780 28913 28924
refl 28896
law 28926
subst 28899 28895 28780 28925 28927
+ 16145 16891
+ 13368 28906
= 28929 28930
spec 28921 64 28922
spec 28931 28888 28932
subst 28894 28896 28781 28928 28933
* 546 1
+ 16126 28935
+ 16128 28936
+ 16145 28769
= 28938 28906
= 28769 1
+ 64 16667
+ 16126 28941
+ 13368 14086
+ 16172 28943
= 28944 1
+ 16126 16667
+ 64 28946
+ 16172 14086
+ 13368 28948
= 28949 16891
spec 25850 16667 25851
refl 28947
law 28952
subst 28950 28946 28888 28951 28953
spec 28256 16667 28257
subst 28945 28947 28889 28954 28955
= 28769 25039
= 28768 1
* 28786 1
* 28788 5
= 28960 1
+ 59 16675
+ 69 14094
= 28963 1
+ 64 16675
+ 13368 14094
= 28966 16891
refl 28965
law 28968
subst 28967 16675 16667 16680 28969
= 28963 17338
refl 28962
law 28972
subst 28971 59 64 16905 28973
subst 28964 28965 28941 28970 28974
spec 28868 1 28869
subst 28961 28962 28941 28975 28976
= 28768 64
refl 28935
law 28979
subst 28978 546 28786 28881 28980
subst 28958 28959 28941 28977 28981
refl 28936
law 28983
subst 28957 28935 28941 28982 28984
subst 28940 28942 28889 28956 28985
refl 28937
law 28987
subst 28939 28936 28889 28986 28988
+ 1 28769
= 28770 28990
+ 16628 28936
refl 28992
law 28993
subst 28991 16628 16128 16633 28994
subst 28778 28937 28890 28989 28995
subst 28778 28890 28781 28934 28996
subst 28778 28781 28782 28887 28997
subst 28772 113 17 28777 28998
subst 28762 546 127 28767 28999
mp 28758 28759 29000
intro 29001
mp 28755 3038 29002
intro 29003
gen 29004
mp 116 3038 29005
intro 29006
dne 29007
mp 28750 3038 29008
intro 29009
gen 29010
mp 131 3038 29011
intro 29012
dne 29013
intro 29014
intro 29015
gen 29016
gen 29017
gen 29018
gen 29019
mp 158 28745 29020
intro 29021
+ 1033 1
= 29023 133
imp 29024 89
all 29025
imp 29026 89
+ 11091 1
= 29028 1033
imp 29029 89
all 29030
imp 29031 89
+ 1033 8
= 29033 133
spec 29030 8 3038
+ 11091 18
= 29036 4752
= 29036 3672
= 29036 1
+ 5 4520
+ 1 29040
+ 546 113
+ 3671 3666
= 1 29043
= 29043 1
+ 28786 4752
+ 28788 28156
= 29047 1
+ 1 4520
+ 5 29049
spec 32 4520 23404
+ 435 4752
+ 5 29052
+ 583 28156
+ 17 29054
= 29055 25
= 29054 1
+ 1 1033
+ 5 11091
= 29059 8
spec 9498 112 9499
refl 29058
law 29062
subst 29060 1033 4520 29061 29063
spec 9557 1 9558
spec 4470 112 29065
subst 29057 29058 29049 29064 29066
refl 29053
law 29068
subst 29056 29052 29049 29067 29069
+ 28788 1
+ 17 1104
= 29071 29072
spec 23067 435 23068
spec 29073 4752 29074
subst 29048 29053 29050 29070 29075
subst 29048 29050 29041 29051 29076
+ 28786 113
+ 28788 3666
= 29079 29071
refl 29078
law 29081
subst 29080 113 4752 4758 29082
+ 1 3666
= 29043 29084
refl 29042
law 29086
subst 29085 546 28786 28881 29087
subst 29045 29078 29046 29083 29088
subst 29045 29046 29041 29077 29089
subst 29044 29042 29041 29090 29087
+ 4520 13
+ 4514 23117
= 29093 1
+ 1 28786
+ 112 29095
+ 5 28788
+ 127 29097
= 29098 1
+ 112 28786
+ 1 29100
+ 127 28788
+ 5 29102
= 29103 8
+ 127 25
= 29105 28697
spec 4770 5 4771
spec 29106 435 29107
refl 29101
law 29109
subst 29104 29100 29040 29108 29110
spec 9487 28786 23546
subst 29099 29101 29041 29111 29112
+ 435 13
+ 112 29114
+ 583 23117
+ 127 29116
= 29117 128
= 29116 1
+ 1 546
+ 5 3671
= 29121 8
refl 29120
law 29123
subst 29122 546 28786 28881 29124
spec 4470 5 29065
subst 29119 29120 29095 29125 29126
refl 29115
law 29128
subst 29118 29114 29095 29127 29129
+ 127 1104
= 4523 29131
= 3665 4767
all 29133
spec 23 112 3038
spec 29134 435 29135
spec 29132 13 29136
subst 29094 29115 29096 29130 29137
subst 29094 29096 29041 29113 29138
+ 4520 8
+ 4514 18
= 29141 4523
refl 29140
law 29143
subst 29142 8 13 23346 29144
+ 1 18
= 29036 29146
refl 29033
law 29148
subst 29147 1033 4520 29061 29149
subst 29039 29140 29092 29145 29150
subst 29039 29092 29041 29139 29151
subst 29039 29041 29042 29091 29152
subst 29038 113 17 28777 29153
subst 29037 546 127 28767 29154
mp 29034 29035 29155
intro 29156
mp 29032 3038 29157
intro 29158
gen 29159
mp 116 3038 29160
intro 29161
dne 29162
mp 29027 3038 29163
intro 29164
gen 29165
mp 131 3038 29166
intro 29167
dne 29168
intro 29169
intro 29170
gen 29171
gen 29172
gen 29173
gen 29174
mp 145 29022 29175
intro 29176
= 9485 17
spec 2878 8 3038
+ 435 18
= 29180 1
= 29180 13
= 1 2217
subst 29183 3666 112 3038 20829
subst 7871 112 3666 29184 8110
+ 1 28156
+ 2217 5
= 1 29187
= 29187 1
+ 9474 5
= 29190 1
+ 5 4449
spec 32 127 23404
+ 17 546
= 29194 25
refl 9486
law 29196
subst 29195 128 4449 4456 29197
+ 9474 1
+ 17 2739
= 29199 29200
spec 23067 127 23068
spec 29201 1 29202
subst 29191 9486 29192 29198 29203
subst 29191 29192 29186 29193 29204
= 29187 13
spec 4454 5 4455
refl 9507
law 29208
subst 29206 3666 28156 29207 29209
subst 29189 28719 29186 29205 29210
subst 29188 9507 29186 29211 29209
+ 127 13
+ 435 23117
= 29214 1
+ 5 2217
= 29216 8
refl 29084
law 29218
subst 29217 3666 28156 29207 29219
spec 4471 1 4472
spec 4769 5 29221
subst 29215 29084 29186 29220 29222
= 29180 2739
refl 9485
law 29225
subst 29224 8 13 23346 29226
subst 29181 29213 29186 29223 29227
subst 29181 29186 9507 29212 29228
subst 29182 3666 112 29185 29229
subst 29181 113 17 28777 29230
mp 29178 29179 29231
intro 29232
mp 2880 3038 29233
intro 29234
gen 29235
mp 116 3038 29236
intro 29237
dne 29238
mp 5015 3038 29239
intro 29240
gen 29241
mp 116 3038 29242
intro 29243
dne 29244
intro 29245
intro 29246
gen 29247
gen 29248
gen 29249
mp 126 29177 29250
intro 29251
spec 106 0 3038
= 5075 1
subst 29254 5 1 3038 13248
mp 6877 29253 29255
intro 29256
intro 29257
gen 29258
gen 29259
mp 111 29252 29260
intro 29261
= 4478 193
spec 100 51 3038
= 1 6
subst 29265 193 302 4500 28516
subst 4483 302 193 29266 4480
mp 29263 29264 29267
intro 29268
gen 29269
mp 103 29262 29270
intro 29271
spec 95 1 3038
spec 3 1 3038
mp 3 29273 29274
intro 29275
gen 29276
mp 98 29272 29277
intro 29278
= 4484 1
spec 90 0 3038
mp 29280 29281 4490
intro 29282
gen 29283
mp 93 29279 29284
intro 29285
* 69 193
* 17 221
= 29287 29288
imp 84 29289
all 29290
* 1 0
* 5 29292
= 1000 29293
ind 84
* 69 0
= 29296 1
* 5 0
* 17 0
= 29299 70
= 1 29298
mul0 1
law 29302
refl 29292
law 29304
subst 29301 29292 0 29303 29305
refl 29298
law 29307
subst 29300 0 29292 29306 29308
= 1 29299
mul0 5
law 29311
subst 29310 29298 0 29312 29308
subst 11682 29298 29293 29309 29313
mul0 59
law 29315
subst 29297 0 29293 29314 29316
mp 29294 29295 29317
* 419 6
= 29319 1
+ 82 69
* 419 5
+ 29322 419
= 29323 1
+ 83 69
+ 26253 419
= 29326 1
+ 59 5
* 17 29328
+ 69 17
* 112 29330
= 29331 324
= 1 28130
mulS 5 1
law 29334
refl 221
law 29336
subst 29333 221 29328 29335 29337
refl 29329
law 29339
subst 29332 29328 221 29338 29340
= 1 29331
+ 69 1
* 112 29343
+ 26253 324
= 29344 29345
spec 23932 59 23933
spec 29346 5 29347
subst 29342 29329 29325 29348 29340
subst 29327 29329 29288 29341 29349
= 29323 25383
refl 29321
law 29352
subst 29351 82 83 3038 29353
subst 29324 29325 29288 29350 29354
mulS 69 1
law 29356
subst 29320 29321 29288 29355 29357
intro 29358
gen 29359
mp 29291 29318 29360
gen 29361
gen 29362
mp 87 29286 29363
intro 29364
* 2498 5
= 29366 1
* 1 18
* 5 2498
= 29369 1
+ 16902 64
+ 16126 13368
= 29372 1
+ 70 64
+ 148 13368
= 29375 7558
spec 66 1 3038
spec 65 5 29377
refl 29374
law 29379
subst 29376 64 59 29378 29380
= 29372 28210
spec 65 17 29377
refl 29371
law 29384
subst 29382 16902 70 29383 29385
subst 29373 29374 77 29381 29386
* 5 113
+ 16126 59
= 29388 29389
spec 73 17 23207
spec 29390 5 29391
subst 29370 29371 77 29387 29392
* 2498 1
* 1 2498
= 29394 29395
spec 66 18 3038
spec 29396 1 29397
subst 29367 29368 77 29393 29398
gen 29399
gen 29400
gen 29401
mp 81 29365 29402
intro 29403
* 17 28334
+ 69 220
= 29405 29406
imp 72 29407
all 29408
* 5 4484
+ 59 29298
= 29410 29411
ind 72
* 17 4486
= 29414 1
= 69 1
+ 59 0
+ 69 0
= 29418 29343
refl 29417
law 29420
subst 29419 0 29298 29313 29421
= 1 29418
add0 59
law 29424
subst 29423 29417 59 29425 29421
subst 29416 29417 29411 29422 29426
= 29414 70
refl 29410
law 29429
subst 29428 4484 1 4490 29430
subst 29415 59 29411 29427 29431
mp 29412 29413 29432
* 112 28349
= 29434 1
* 17 9
* 112 28347
= 29437 1
+ 68 17
* 112 18
+ 29440 112
= 29441 1
+ 71 17
+ 419 148
+ 29444 112
= 29445 1
+ 70 17
+ 69 29447
+ 148 112
+ 419 29449
= 29450 7000
mulS 17 1
law 29452
subst 28050 220 29447 29453 28052
refl 29448
law 29455
subst 29451 29447 220 29454 29456
+ 29444 1
+ 419 7558
= 29458 29459
+ 6056 5
+ 29461 1
+ 6056 8
= 29462 29463
all 29464
spec 23 69 3038
spec 29465 70 29466
spec 29460 17 29467
subst 29446 29448 29406 29457 29468
= 29441 4752
refl 29439
law 29471
subst 29470 68 71 3038 29472
subst 29442 29443 29406 29469 29473
mulS 17 8
law 29475
subst 29438 29439 29406 29474 29476
= 29434 324
refl 29405
law 29479
subst 29478 28334 9 28352 29480
subst 29435 29436 29406 29477 29481
intro 29482
gen 29483
mp 29409 29433 29484
gen 29485
gen 29486
mp 75 29404 29487
intro 29488
= 221 27112
imp 65 29490
all 29491
= 29292 48
ind 65
= 29298 1
* 0 5
= 1 29496
spec 49 1 3038
refl 48
law 29499
subst 29497 48 0 29498 29500
subst 29495 0 48 29501 29303
mp 29493 29494 29502
= 28130 1
= 29330 1
+ 64 5
= 1 20196
spec 62 1 3038
spec 61 5 29508
refl 27112
law 29510
subst 29507 27112 29506 29509 29511
= 29330 42
refl 29328
law 29514
subst 29513 59 64 3038 29515
subst 29505 29506 27112 29512 29516
subst 29504 29328 27112 29517 29335
intro 29518
gen 29519
mp 29492 29503 29520
gen 29521
mp 67 29489 29522
intro 29523
* 6 193
+ 221 193
= 29525 29526
imp 61 29527
all 29528
+ 29292 0
= 27235 29530
ind 61
= 27239 1
+ 29298 0
= 1 29534
add0 29292
law 29536
refl 29530
law 29538
subst 29535 29530 29292 29537 29539
subst 11682 29292 29530 29540 29306
subst 29533 0 29530 29541 27243
mp 29531 29532 29542
* 168 6
= 29544 1
+ 267 168
= 29546 1
+ 60 6
+ 69 5
+ 29549 168
= 29550 1
+ 60 5
s 29552
+ 29549 17
s 29554
= 29555 1
+ 29328 1
s 29557
+ 29330 5
s 29559
= 29560 1
+ 29328 193
+ 29330 6
= 29563 28540
refl 29562
law 29565
subst 29564 29328 221 29338 29566
= 1 29563
addS 29328 1
law 29569
subst 29568 29562 29558 29570 29566
subst 29561 29562 29526 29567 29571
= 29555 193
+ 29549 1
+ 29343 5
= 29574 29575
+ 516 1
+ 7000 5
= 29577 29578
all 29579
spec 29 59 3038
spec 29580 1 29581
spec 29576 5 29582
refl 29553
law 29584
subst 29573 29552 29557 29583 29585
subst 29556 29558 29526 29572 29586
addS 60 5
law 29588
subst 29551 29553 29526 29587 29589
= 29546 28544
subst 29591 58 60 3038 27359
subst 29547 29548 29526 29590 29592
mulS 6 1
law 29594
subst 29545 27357 29526 29593 29595
intro 29596
gen 29597
mp 29529 29543 29598
gen 29599
mp 63 29524 29600
intro 29601
* 51 193
= 29603 193
imp 56 29604
all 29605
* 51 0
= 29607 0
ind 56
mul0 51
law 29610
mp 29608 29609 29611
* 51 6
= 29613 1
+ 55 51
+ 233 51
= 29616 1
+ 55 0
s 29618
+ 233 0
s 29620
= 29621 1
s 55
= 234 193
refl 29623
law 29625
subst 29624 55 1 3038 29626
= 29621 193
add0 55
law 29629
refl 29619
law 29631
subst 29628 29618 55 29630 29632
subst 29622 29623 193 29627 29633
addS 55 0
law 29635
subst 29617 29619 193 29634 29636
mulS 51 1
law 29638
subst 29614 29615 193 29637 29639
intro 29640
gen 29641
mp 29606 29612 29642
mp 57 29602 29643
intro 29644
= 13253 1
+ 29292 1
+ 29298 5
= 29648 1
= 29648 13
refl 29647
law 29651
subst 29650 29292 0 29303 29652
subst 29649 2 1 29274 29653
mulS 1 0
law 29655
subst 29646 29647 1 29654 29656
gen 29657
mp 54 29645 29658
intro 29659
* 0 193
= 29661 0
imp 49 29662
all 29663
* 0 0
= 29665 0
ind 49
mul0 0
law 29668
mp 29666 29667 29669
* 0 6
= 29671 1
+ 48 0
+ 29496 0
= 29674 1
add0 48
law 29676
subst 29675 48 0 3038 29677
mulS 0 1
law 29679
subst 29672 29673 0 29678 29680
intro 29681
gen 29682
mp 29664 29670 29683
mp 50 29660 29684
intro 29685
= 113 25
imp 29687 12247
= 128 8
imp 29689 28063
all 29690
spec 40 17 3038
spec 29691 5 29692
spec 29688 1 29693
= 28594 1
spec 14 5 4479
subst 29695 13 8 29696 3038
subst 5552 42 8 29697 28630
mp 36 29694 29698
intro 29699
gen 29700
gen 29701
gen 29702
mp 47 29686 29703
intro 29704
+ 17 193
= 29706 28334
imp 29707 37
imp 38 29708
all 29709
= 4486 4484
imp 29711 104
ind 38
subst 29254 4484 1 4490 3038
subst 4797 4486 1 29714 28556
intro 29715
mp 29712 29713 29716
= 28589 9
inj 25 8
law 29719
+ 112 6
= 29721 1
subst 29722 28334 9 28352 3038
= 1 29721
addS 17 1
law 29725
refl 29706
law 29727
subst 29724 29706 28589 29726 29728
subst 28592 29706 9 29723 29729
mp 29718 29720 29730
mp 36 3038 29731
intro 29732
intro 29733
gen 29734
mp 29710 29717 29735
gen 29736
gen 29737
mp 41 29705 29738
intro 29739
+ 112 18
= 29741 1
+ 2498 5
= 29743 1
+ 23117 1
+ 17 112
+ 29746 1
= 29747 23796
spec 23067 17 23068
spec 29748 1 29749
= 29743 13
spec 9565 5 9566
refl 19
law 29753
subst 29751 18 23117 29752 29754
subst 29744 29745 31 29750 29755
= 1 29743
= 6750 23795
spec 9509 5 9510
spec 29758 1 29759
subst 29757 19 20 29760 29754
subst 29742 19 31 29756 29761
gen 29762
gen 29763
gen 29764
mp 35 29740 29765
intro 29766
+ 17 13
+ 135 17
= 1 29769
spec 9509 1 9510
spec 23066 5 29771
refl 26
law 29773
subst 29770 26 29768 29772 29774
= 29741 113
refl 20
law 29777
subst 29776 8 13 23346 29778
subst 29742 29768 26 29775 29779
subst 29744 20 26 29780 29760
gen 29781
gen 29782
gen 29783
mp 30 29767 29784
intro 29785
+ 18 193
+ 17 28334
= 29787 29788
imp 21 29789
all 29790
+ 8 0
+ 5 4484
= 29792 29793
ind 21
+ 18 0
= 29796 1
= 1 4486
refl 4484
law 29799
subst 29798 4484 1 4490 29800
subst 6682 1 4484 29801 12863
add0 8
law 29803
subst 29797 8 29793 29802 29804
mp 29794 29795 29805
+ 2498 6
= 29807 1
s 19
s 29743
= 29810 1
s 20
s 29741
= 29813 1
+ 17 9
+ 112 28347
= 29816 113
refl 29815
law 29818
subst 29817 9 28334 28355 29819
= 1 29816
addS 17 8
law 29822
subst 29821 29815 29812 29823 29819
subst 29814 29815 29788 29820 29824
= 29810 193
refl 29809
law 29827
subst 29826 19 20 3038 29828
subst 29811 29812 29788 29825 29829
addS 18 1
law 29831
subst 29808 29809 29788 29830 29832
intro 29833
gen 29834
mp 29791 29806 29835
gen 29836
gen 29837
mp 24 29786 29838
intro 29839
= 28334 25569
imp 14 29841
all 29842
= 4484 2
ind 14
= 1 19228
refl 2
law 29847
subst 29846 2 1 29274 29848
subst 6877 1 2 29849 4490
mp 29844 29845 29850
s 13
= 1 25572
spec 11 1 3038
spec 10 5 29854
subst 29853 25569 29852 29855 25617
= 28347 193
refl 9
law 29858
subst 29857 8 13 3038 29859
subst 28348 29852 25569 29856 29860
subst 28552 9 25569 29861 28352
intro 29862
gen 29863
mp 29843 29851 29864
gen 29865
mp 16 29840 29866
intro 29867
+ 6 193
s 28334
= 29869 29870
imp 10 29871
all 29872
+ 193 0
= 29874 4485
ind 10
+ 6 0
= 29877 1
subst 28494 1 4484 29801 28516
add0 193
law 29880
subst 29878 193 4485 29879 29881
mp 29875 29876 29882
+ 168 6
= 29884 1
s 7
s 25575
= 29887 1
s 9
s 28347
= 29890 193
refl 29889
law 29892
subst 29891 9 28334 28355 29893
= 29887 193
refl 29886
law 29896
subst 29895 7 9 3038 29897
subst 29888 29889 29870 29894 29898
addS 6 1
law 29900
subst 29885 29886 29870 29899 29901
intro 29902
gen 29903
mp 29873 29883 29904
gen 29905
mp 12 29868 29906
intro 29907
+ 0 193
= 29909 193
imp 3 29910
all 29911
+ 0 0
= 29913 0
ind 3
mp 29914 29915 12937
+ 0 6
= 29917 1
s 2
s 19228
= 29920 193
refl 29919
law 29922
subst 29921 2 1 3038 29923
addS 0 1
law 29925
subst 29918 29919 193 29924 29926
intro 29927
gen 29928
mp 29912 29916 29929
mp 4 29908 29930"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 3 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n1 + n0)) → False)) → False) → (((Nat.succ 0) + n7) = (n1 + n0))) → ((((∀ n8 : Nat, ((((n1 + n0) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n0 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n0 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n2 + n0)) → False)) → False) → (((Nat.succ 0) + n7) = (n2 + n0))) → ((((∀ n8 : Nat, ((((n2 + n0) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n0 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n0 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n1 + n0))) → (((Nat.succ 0) + n7) = (n1 + n0))) ∧ ((∃ n8 : Nat, (((n1 + n0) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n0)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n0 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n3 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n2 + n0))) → (((Nat.succ 0) + n7) = (n2 + n0))) ∧ ((∃ n8 : Nat, (((n2 + n0) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n0)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n0 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
