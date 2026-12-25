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
v n7
+ 74 104
= 103 105
imp 106 9
all 107
imp 108 9
v n6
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
v n9
= 24 137
imp 138 9
all 139
imp 140 9
imp 141 68
all 142
all 143
v n5
s 145
+ 146 3
s 104
* 148 5
s 149
= 147 150
imp 151 9
all 152
imp 153 9
* 3 150
+ 155 145
= 13 156
imp 157 9
all 158
imp 159 9
imp 160 9
imp 154 161
imp 162 9
imp 163 9
imp 144 164
imp 165 9
imp 166 9
imp 22 167
imp 168 9
imp 169 9
all 170
imp 171 9
imp 172 9
all 173
imp 174 9
v n15
= 24 176
imp 177 9
all 178
imp 179 9
imp 180 68
all 181
all 182
v n13
s 184
* 185 5
s 186
= 73 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 183 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
= 24 74
imp 213 9
all 214
imp 215 9
imp 216 68
all 217
all 218
s 32
+ 220 3
s 110
* 222 5
s 223
= 221 224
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
imp 219 238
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
* 250 145
= 251 13
imp 252 9
imp 249 253
imp 254 9
imp 255 9
imp 212 256
imp 257 9
imp 258 9
imp 175 259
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
= 39 250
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
= 73 224
imp 300 9
all 301
imp 302 9
+ 229 39
= 13 304
imp 305 9
all 306
imp 307 9
imp 308 9
imp 303 309
imp 310 9
imp 311 9
imp 219 312
imp 313 9
imp 314 9
imp 22 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
* 5 137
s 324
+ 325 3
= 326 54
imp 327 9
all 328
imp 329 9
+ 59 324
= 39 331
imp 332 9
all 333
imp 334 9
imp 335 9
imp 330 336
imp 337 9
imp 48 338
imp 216 339
all 340
all 341
imp 342 238
imp 343 9
imp 344 9
imp 22 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 350 9
all 351
imp 352 9
+ 32 3
* 13 5
= 354 355
imp 356 9
all 357
imp 358 9
imp 353 359
imp 323 360
imp 299 361
all 362
all 363
all 364
all 365
all 366"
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
= 25 112
imp 231 89
all 232
imp 233 89
imp 234 201
imp 117 191
imp 236 89
imp 235 237
imp 238 89
imp 239 89
all 240
imp 241 89
all 242
all 243
= 7 17
imp 245 89
all 246
imp 247 89
imp 200 248
all 249
all 250
s 127
+ 252 1
v n5
s 254
= 253 255
imp 256 89
all 257
imp 258 89
* 252 5
+ 260 112
= 261 254
* 252 1
+ 263 17
= 264 254
imp 265 204
imp 262 266
imp 259 267
all 268
all 269
all 270
all 271
all 272
all 273
s 112
= 169 275
imp 276 89
all 277
imp 278 89
* 275 1
+ 280 17
= 281 127
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
= 7 275
imp 289 89
all 290
imp 291 89
+ 280 5
= 293 127
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
imp 300 104
imp 288 301
all 302
all 303
all 304
all 305
* 168 112
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 5
= 127 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 308 1
+ 322 5
= 323 127
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
* 275 127
s 336
= 169 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 17
= 254 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
= 7 337
imp 351 89
all 352
imp 353 89
+ 342 5
= 254 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 354 360
imp 361 89
imp 362 104
imp 350 363
all 364
all 365
all 366
all 367
all 368
s 51
+ 370 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 51
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 169 0
imp 387 89
all 388
imp 389 89
* 168 5
s 391
+ 392 1
s 168
* 394 112
s 395
= 393 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 391
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
imp 321 409
imp 390 410
all 411
all 412
+ 275 1
= 414 373
imp 415 89
all 416
imp 417 89
+ 378 112
= 17 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 418 424
imp 425 89
imp 426 89
imp 413 427
imp 428 89
imp 429 89
imp 386 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
= 1 51
imp 438 439
all 440
+ 51 1
= 442 6
imp 443 89
all 444
imp 445 89
all 446
= 293 17
imp 448 89
all 449
imp 450 89
imp 451 89
imp 292 452
imp 453 89
imp 454 89
all 455
imp 456 89
all 457
all 458
imp 330 321
all 460
all 461
all 462
all 463
imp 321 89
all 465
imp 466 89
all 467
all 468
all 469
v n6
s 471
= 169 472
imp 473 89
all 474
imp 475 89
imp 476 410
all 477
all 478
s 252
* 480 5
s 481
= 414 482
imp 483 89
all 484
imp 485 89
* 1 482
+ 487 112
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 486 493
imp 494 89
imp 495 89
imp 479 496
imp 497 89
imp 498 89
imp 386 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
v n7
= 169 508
imp 509 89
all 510
imp 511 89
imp 512 410
all 513
all 514
* 255 5
s 516
= 414 517
imp 518 89
all 519
imp 520 89
* 1 517
+ 522 112
= 17 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 521 528
imp 529 89
imp 530 89
imp 515 531
imp 532 89
imp 533 89
imp 386 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
* 168 1
= 5 543
imp 544 89
imp 542 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 507 550
all 551
all 552
= 253 517
imp 554 89
all 555
imp 556 89
+ 522 127
= 17 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 557 563
imp 564 89
imp 565 89
imp 515 566
imp 567 89
imp 568 89
imp 386 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 542 104
imp 577 578
all 579
all 580
all 581
imp 186 89
imp 583 204
all 584
all 585
imp 386 89
imp 413 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 442 17
imp 599 89
all 600
imp 601 89
= 442 5
imp 603 89
all 604
imp 605 89
= 442 69
imp 607 89
all 608
imp 609 89
imp 606 610
imp 602 611
all 612
all 613
* 112 1
= 615 17
imp 616 89
all 617
imp 618 89
= 615 69
imp 620 89
all 621
imp 622 89
imp 619 623
all 624
all 625
all 626
imp 173 108
all 628
all 629
= 25 69
imp 631 89
all 632
imp 633 89
imp 606 634
all 635
all 636
= 8 112
imp 638 89
all 639
imp 640 89
= 59 17
imp 642 89
all 643
imp 644 89
imp 641 645
imp 606 646
all 647
imp 121 89
imp 648 649
imp 650 89
imp 651 89
imp 606 652
imp 653 89
imp 654 89
all 655
imp 656 89
all 657
all 658
imp 606 197
all 660
* 5 5
* 5 662
s 663
= 58 664
imp 665 89
all 666
imp 667 89
imp 606 668
all 669
* 112 17
* 671 59
* 148 70
= 672 673
all 674
all 675
all 676
all 677
= 442 127
imp 679 89
all 680
imp 681 89
= 8 127
imp 683 89
all 684
imp 685 89
= 59 254
imp 687 89
all 688
imp 689 89
imp 686 690
imp 606 691
all 692
* 168 254
s 694
* 695 5
* 275 254
s 697
* 698 1
s 699
= 696 700
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 248 707
imp 234 708
imp 693 709
imp 682 710
all 711
all 712
all 713
all 714
s 70
* 5 716
+ 717 1
* 17 718
s 719
s 69
* 721 716
= 720 722
all 723
all 724
all 725
= 59 112
imp 727 89
all 728
imp 729 89
imp 204 730
imp 606 731
all 732
= 7 112
imp 734 89
all 735
imp 736 89
* 6 127
s 738
* 739 1
* 337 17
s 741
= 740 742
imp 743 89
all 744
imp 745 89
imp 737 746
all 747
imp 748 89
all 749
imp 750 89
imp 733 751
imp 602 752
all 753
all 754
s 280
+ 671 5
* 756 757
+ 17 758
* 1 757
+ 760 17
* 761 275
+ 762 5
= 759 763
all 764
all 765
all 766
all 767
* 337 1
= 769 5
imp 770 89
all 771
imp 772 89
+ 254 5
= 774 343
imp 775 89
all 776
imp 777 89
imp 778 89
imp 341 779
imp 780 89
imp 773 781
imp 350 782
all 783
all 784
all 785
all 786
all 787
= 442 112
imp 789 89
all 790
imp 791 89
= 59 127
imp 793 89
all 794
imp 795 89
imp 641 796
imp 606 797
all 798
= 5 343
imp 800 89
all 801
imp 802 89
imp 803 89
imp 341 804
imp 805 89
= 169 254
imp 807 89
all 808
imp 809 89
* 168 471
s 811
= 7 812
imp 813 89
all 814
imp 815 89
* 1 812
+ 817 5
= 508 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 816 823
imp 824 89
= 112 818
imp 826 89
all 827
imp 828 89
imp 829 89
imp 816 830
imp 831 89
imp 825 832
imp 810 833
all 834
all 835
imp 836 89
imp 806 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 641 842
imp 799 843
imp 792 844
all 845
all 846
all 847
all 848
imp 321 686
all 850
all 851
all 852
all 853
= 128 5
imp 855 89
all 856
imp 857 89
* 168 127
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 112 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
imp 825 873
imp 810 874
all 875
all 876
imp 877 89
all 878
imp 879 89
imp 858 880
imp 648 881
imp 606 882
all 883
all 884
all 885
all 886
s 260
= 414 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
= 169 471
imp 902 89
all 903
imp 904 89
* 168 508
s 906
= 7 907
imp 908 89
all 909
imp 910 89
v n8
* 1 907
+ 913 5
= 912 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 911 919
imp 920 89
imp 921 321
imp 905 922
all 923
all 924
imp 925 89
imp 901 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
all 935
all 936
all 937
* 168 912
s 939
= 7 940
imp 941 89
all 942
imp 943 89
v n9
* 1 940
+ 946 5
= 945 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 944 952
imp 953 89
imp 954 825
imp 810 955
all 956
all 957
= 169 112
imp 959 89
all 960
imp 961 89
= 254 866
imp 963 89
all 964
imp 965 89
imp 966 89
imp 864 967
imp 968 89
imp 969 825
imp 962 970
imp 958 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
imp 905 410
all 980
all 981
imp 901 89
imp 982 983
imp 984 89
imp 985 89
imp 386 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
* 252 112
s 995
+ 996 1
= 997 482
imp 998 89
all 999
imp 1000 89
+ 487 995
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
imp 1009 89
imp 479 1010
imp 1011 89
imp 1012 89
imp 386 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 994 1021
all 1022
all 1023
imp 994 89
all 1025
imp 1026 89
all 1027
imp 994 606
all 1029
all 1030
s 508
+ 1032 1
= 1033 471
imp 1034 89
all 1035
imp 1036 89
= 127 0
imp 1037 1038
+ 471 1
= 1040 508
imp 1041 89
all 1042
imp 1043 89
+ 945 112
v n10
= 1045 1046
v n15
= 169 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 410
all 1053
all 1054
+ 255 1
v n13
s 1057
* 1058 5
s 1059
= 1056 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 254
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1055 1074
imp 1075 89
imp 1076 89
imp 386 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
v n14
= 169 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 410
all 1091
all 1092
v n12
s 1094
* 1095 5
s 1096
= 253 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 127
= 17 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
imp 1110 89
imp 1093 1111
imp 1112 89
imp 1113 89
imp 386 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
= 169 912
imp 1123 89
all 1124
imp 1125 89
imp 1126 410
all 1127
all 1128
* 472 5
s 1130
= 414 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 112
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1129 1145
imp 1146 89
imp 1147 89
imp 386 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
* 59 912
= 1157 17
imp 1158 89
imp 1156 1159
imp 1160 89
imp 1161 89
imp 1122 1162
imp 1163 89
imp 1164 89
imp 1085 1165
imp 1166 89
imp 1167 89
imp 1047 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1044 1182
imp 1183 89
imp 1039 1184
imp 1185 89
+ 254 112
= 1187 471
v n11
= 169 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 410
all 1194
all 1195
s 945
* 1197 5
s 1198
= 1056 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 254
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
imp 1212 89
imp 1196 1213
imp 1214 89
imp 1215 89
imp 386 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
= 169 1046
imp 1225 89
all 1226
imp 1227 89
imp 1228 410
all 1229
all 1230
s 912
* 1232 5
s 1233
= 253 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 127
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
imp 1247 89
imp 1231 1248
imp 1249 89
imp 1250 89
imp 386 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
* 59 127
= 1260 17
imp 1156 1261
imp 1259 1262
imp 1224 1263
imp 1188 1264
imp 1186 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
= 414 17
imp 1274 89
all 1275
imp 1276 89
imp 1277 191
imp 1261 89
imp 1156 1279
imp 1280 89
imp 1281 89
imp 1259 1282
imp 1283 89
imp 1284 89
imp 1224 1285
imp 1286 89
imp 1287 89
imp 1188 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 234 1302
imp 1303 89
imp 1278 1304
imp 1305 89
imp 1306 191
imp 1277 1307
all 1308
all 1309
all 1310
= 253 112
imp 1312 89
all 1313
imp 1314 89
= 5 0
imp 1315 1316
= 113 127
imp 1318 89
all 1319
imp 1320 89
+ 471 112
= 1322 508
= 169 1094
imp 1324 89
all 1325
imp 1326 89
imp 1327 410
all 1328
all 1329
s 1046
* 1331 5
s 1332
= 1056 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 254
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
imp 1346 89
imp 1330 1347
imp 1348 89
imp 1349 89
imp 386 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 253 1199
imp 1359 89
all 1360
imp 1361 89
+ 1204 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 1196 1371
imp 1372 89
imp 1373 89
imp 386 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 254
= 1383 17
imp 1384 89
imp 1156 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1323 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1321 1408
imp 1409 89
imp 1317 1410
imp 1411 89
imp 1315 191
imp 1382 1282
imp 1414 89
imp 1415 89
imp 1358 1416
imp 1417 89
imp 1418 89
imp 1323 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1321 1433
imp 1434 89
imp 1413 1435
imp 1436 89
imp 1437 104
imp 1412 1438
all 1439
all 1440
all 1441
all 1442
imp 1037 191
imp 1122 1282
imp 1445 89
imp 1446 89
imp 1085 1447
imp 1448 89
imp 1449 89
imp 1047 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1044 1464
imp 1465 89
imp 1444 1466
imp 1467 89
= 127 59
imp 1469 89
imp 1468 1470
imp 1471 89
imp 1472 89
imp 1259 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
= 253 1131
imp 1482 89
all 1483
imp 1484 89
+ 1136 127
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1485 1491
imp 1492 89
imp 1493 89
imp 1129 1494
imp 1495 89
imp 1496 89
imp 386 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
= 1056 127
imp 1506 89
all 1507
imp 1508 89
imp 1509 191
= 128 254
imp 1511 89
all 1512
imp 1513 89
+ 508 112
= 1515 912
= 169 1057
imp 1517 89
all 1518
imp 1519 89
imp 1520 410
all 1521
all 1522
s 1189
* 1524 5
s 1525
= 1056 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 254
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
imp 1539 89
imp 1523 1540
imp 1541 89
imp 1542 89
imp 386 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
= 253 1333
imp 1552 89
all 1553
imp 1554 89
+ 1338 127
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1330 1564
imp 1565 89
imp 1566 89
imp 386 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 1282
imp 1576 89
imp 1577 89
imp 1551 1578
imp 1579 89
imp 1580 89
imp 1516 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1514 1595
imp 1596 89
imp 1510 1597
imp 1598 89
= 17 59
imp 1599 1600
imp 1505 1601
imp 1481 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 1261 1186
imp 1156 1609
imp 1259 1610
imp 1224 1611
imp 1188 1612
all 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
= 7 0
imp 1621 89
all 1622
imp 1623 89
= 51 0
imp 1624 1625
+ 0 112
= 1627 127
= 169 945
imp 1629 89
all 1630
imp 1631 89
imp 1632 410
all 1633
all 1634
* 1032 5
s 1636
= 1056 1637
imp 1638 89
all 1639
imp 1640 89
* 1 1637
+ 1642 254
= 17 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1641 1648
imp 1649 89
imp 1650 89
imp 1635 1651
imp 1652 89
imp 1653 89
imp 386 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
= 253 373
imp 1663 89
all 1664
imp 1665 89
+ 378 127
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1674 89
imp 413 1675
imp 1676 89
imp 1677 89
imp 386 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
* 59 51
= 1687 17
imp 1688 89
imp 1156 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1662 1695
imp 1696 89
imp 1697 89
imp 1628 1698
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
imp 97 1712
imp 1713 89
imp 1626 1714
imp 1715 89
all 1716
= 253 0
imp 1718 89
all 1719
imp 1720 89
imp 1721 191
= 2 127
imp 1723 89
all 1724
imp 1725 89
= 1627 508
imp 1686 1282
imp 1728 89
imp 1729 89
imp 1358 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1726 1747
imp 1748 89
imp 1722 1749
imp 1750 89
imp 1600 89
imp 1751 1752
imp 1753 89
imp 1754 89
imp 1686 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 439
all 1764
all 1765
= 0 0
imp 186 1767
+ 127 112
= 1769 254
= 1056 1234
imp 1771 89
all 1772
imp 1773 89
+ 1239 254
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1231 1783
imp 1784 89
imp 1785 89
imp 386 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
= 253 1637
imp 1795 89
all 1796
imp 1797 89
+ 1642 127
= 17 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
imp 1806 89
imp 1635 1807
imp 1808 89
imp 1809 89
imp 386 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
* 59 0
= 1819 17
imp 1820 89
imp 1156 1821
imp 1822 89
imp 1823 89
imp 1818 1824
imp 1825 89
imp 1826 89
imp 1794 1827
imp 1828 89
imp 1829 89
imp 1770 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 204 1844
imp 1845 89
imp 1768 1846
imp 1847 89
imp 186 1848
all 1849
all 1850
+ 275 17
= 1852 127
imp 1509 1316
imp 1575 1388
imp 1855 89
imp 1856 89
imp 1551 1857
imp 1858 89
imp 1859 89
imp 1516 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1514 1874
imp 1875 89
imp 1854 1876
imp 1877 89
= 1056 252
imp 1879 89
all 1880
imp 1881 89
imp 1882 191
= 253 254
imp 1884 89
all 1885
imp 1886 89
+ 1032 112
= 1888 912
= 169 1095
imp 1890 89
all 1891
imp 1892 89
imp 1893 410
all 1894
all 1895
s 1331
* 1897 5
s 1898
= 253 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 89
imp 1896 1913
imp 1914 89
imp 1915 89
imp 386 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 1282
imp 1925 89
imp 1926 89
imp 1551 1927
imp 1928 89
imp 1929 89
imp 1889 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1887 1944
imp 1945 89
imp 1883 1946
imp 1947 89
s 255
+ 1949 1
= 1950 252
imp 1951 89
all 1952
imp 1953 89
imp 1954 216
= 1888 1232
= 169 1058
imp 1957 89
all 1958
imp 1959 89
imp 1960 410
all 1961
all 1962
s 1524
* 1964 5
s 1965
= 1056 1966
imp 1967 89
all 1968
imp 1969 89
* 1 1966
+ 1971 254
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1970 1977
imp 1978 89
imp 1979 89
imp 1963 1980
imp 1981 89
imp 1982 89
imp 386 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
+ 254 127
* 59 1992
= 1993 17
imp 1994 89
imp 1156 1995
imp 1996 89
imp 1997 89
imp 1924 1998
imp 1999 89
imp 2000 89
imp 1991 2001
imp 2002 89
imp 2003 89
imp 1956 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 259 2018
imp 2019 89
imp 1955 2020
imp 2021 89
imp 1948 2022
imp 1878 2023
imp 1853 2024
all 2025
all 2026
all 2027
all 2028
all 2029
imp 180 1625
= 1769 127
imp 1818 1692
imp 2033 89
imp 2034 89
imp 1662 2035
imp 2036 89
imp 2037 89
imp 2032 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 92 2052
imp 2053 89
imp 2031 2054
imp 2055 89
all 2056
= 253 275
imp 2058 89
all 2059
imp 2060 89
imp 2061 191
= 414 127
imp 2063 89
all 2064
imp 2065 89
+ 472 112
= 2067 508
= 169 1524
imp 2069 89
all 2070
imp 2071 89
imp 2072 410
all 2073
all 2074
s 1197
* 2076 5
s 2077
= 253 2078
imp 2079 89
all 2080
imp 2081 89
* 1 2078
+ 2083 127
= 17 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
imp 2091 89
imp 2075 2092
imp 2093 89
imp 2094 89
imp 386 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 1282
imp 2104 89
imp 2105 89
imp 1358 2106
imp 2107 89
imp 2108 89
imp 2068 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2066 2123
imp 2124 89
imp 2062 2125
imp 2126 89
+ 480 1
= 2128 275
imp 2129 89
all 2130
imp 2131 89
imp 2132 216
= 414 252
imp 2134 89
all 2135
imp 2136 89
= 2067 1032
= 1056 1899
imp 2139 89
all 2140
imp 2141 89
+ 1904 254
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 89
imp 1896 2151
imp 2152 89
imp 2153 89
imp 386 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2103 1998
imp 2163 89
imp 2164 89
imp 2162 2165
imp 2166 89
imp 2167 89
imp 2138 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2137 2182
imp 2183 89
imp 2133 2184
imp 2185 89
imp 2127 2186
imp 1412 2187
all 2188
all 2189
all 2190
all 2191
imp 1306 89
all 2193
imp 2194 89
all 2195
all 2196
= 442 1769
imp 2198 89
all 2199
imp 2200 89
+ 112 17
= 442 2202
imp 2201 2203
+ 1769 1
= 2205 51
imp 2206 89
all 2207
imp 2208 89
imp 2209 191
imp 2210 89
imp 2204 2211
imp 2212 89
imp 737 1316
= 1322 127
imp 1662 1391
imp 2216 89
imp 2217 89
imp 2215 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 121 2232
imp 2233 89
imp 2214 2234
imp 2235 89
imp 2236 89
imp 2213 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
all 2245
all 2246
= 18 112
imp 1321 2248
imp 132 1316
imp 2250 89
imp 2249 2251
imp 2252 89
imp 1321 231
imp 132 191
imp 2255 89
imp 2254 2256
imp 2257 89
imp 2258 104
imp 2253 2259
all 2260
all 2261
all 2262
all 2263
= 442 1992
imp 2265 89
all 2266
imp 2267 89
imp 2268 2198
+ 1992 1
= 2270 51
imp 2271 89
all 2272
imp 2273 89
imp 2274 191
imp 2275 89
imp 2269 2276
imp 2277 89
= 7 127
imp 2279 89
all 2280
imp 2281 89
= 17 0
imp 2282 2283
= 1515 127
* 59 471
= 2286 17
imp 2287 89
imp 1156 2288
imp 2289 89
imp 2290 89
imp 1575 2291
imp 2292 89
imp 2293 89
imp 1662 2294
imp 2295 89
imp 2296 89
imp 2285 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 858 2311
imp 2312 89
imp 2284 2313
imp 2314 89
imp 2315 89
imp 2278 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2213 2236
imp 2321 2322
all 2323
all 2324
all 2325
all 2326
imp 2282 1316
imp 1662 1857
imp 2329 89
imp 2330 89
imp 2285 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 858 2345
imp 2346 89
imp 2328 2347
imp 2348 89
imp 2349 89
imp 2278 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 104
imp 2321 2356
all 2357
all 2358
all 2359
all 2360
+ 912 508
= 442 2362
imp 2363 89
all 2364
imp 2365 89
+ 508 471
= 442 2367
imp 2366 2368
+ 2362 1
= 2370 51
imp 2371 89
all 2372
imp 2373 89
imp 2374 191
imp 2375 89
imp 2369 2376
imp 2377 89
= 7 508
imp 2379 89
all 2380
imp 2381 89
imp 2382 1316
+ 508 1
= 2384 5
imp 2385 89
all 2386
imp 2387 89
+ 1046 112
= 2389 127
= 253 1060
imp 2391 89
all 2392
imp 2393 89
+ 1065 127
= 17 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 89
imp 1055 2403
imp 2404 89
imp 2405 89
imp 386 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 1388
imp 2415 89
imp 2416 89
imp 1662 2417
imp 2418 89
imp 2419 89
imp 2390 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2388 2434
imp 2435 89
imp 2383 2436
imp 2437 89
imp 2438 89
imp 2378 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 1470
imp 2445 89
imp 2446 89
imp 1259 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
+ 471 254
= 442 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 2265
+ 2456 1
= 2462 51
imp 2463 89
all 2464
imp 2465 89
imp 2466 191
imp 2467 89
imp 2461 2468
imp 2469 89
= 7 254
imp 2471 89
all 2472
imp 2473 89
imp 2474 1316
+ 254 1
= 2476 5
imp 2477 89
all 2478
imp 2479 89
+ 912 112
= 2481 127
= 253 1526
imp 2483 89
all 2484
imp 2485 89
+ 1531 127
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 1523 2495
imp 2496 89
imp 2497 89
imp 386 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 1388
imp 2507 89
imp 2508 89
imp 1662 2509
imp 2510 89
imp 2511 89
imp 2482 2512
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
imp 2480 2526
imp 2527 89
imp 2475 2528
imp 2529 89
imp 2530 89
imp 2470 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 1600
imp 1505 2537
imp 2455 2538
all 2539
all 2540
all 2541
all 2542
all 2543
imp 2368 89
all 2545
imp 2546 89
imp 2547 2457
+ 2367 1
= 2549 51
imp 2550 89
all 2551
imp 2552 89
imp 2553 191
imp 2554 89
imp 2548 2555
imp 2556 89
= 7 471
imp 2558 89
all 2559
imp 2560 89
imp 2561 1316
= 1040 5
imp 2563 89
all 2564
imp 2565 89
= 1045 127
imp 1122 1388
imp 2568 89
imp 2569 89
imp 1662 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2566 2587
imp 2588 89
imp 2562 2589
imp 2590 89
imp 2591 89
imp 2557 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
= 112 59
imp 2598 89
imp 2597 2599
imp 2600 89
imp 2601 89
imp 1818 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 414 254
imp 2611 89
all 2612
imp 2613 89
imp 2614 191
= 2476 112
imp 2616 89
all 2617
imp 2618 89
= 2481 471
imp 2506 1282
imp 2621 89
imp 2622 89
imp 1224 2623
imp 2624 89
imp 2625 89
imp 2620 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2619 2640
imp 2641 89
imp 2615 2642
imp 2643 89
imp 2644 2599
imp 2645 89
imp 2646 89
imp 1818 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2213 2655
imp 2610 2656
all 2657
all 2658
all 2659
all 2660
+ 254 0
= 442 2662
imp 2663 89
all 2664
imp 2665 89
+ 127 0
= 442 2667
imp 2666 2668
+ 2662 1
= 2670 51
imp 2671 89
all 2672
imp 2673 89
imp 2674 191
imp 2675 89
imp 2669 2676
imp 2677 89
imp 1624 1316
imp 1686 1388
imp 2680 89
imp 2681 89
imp 1662 2682
imp 2683 89
imp 2684 89
imp 1628 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 97 2699
imp 2700 89
imp 2679 2701
imp 2702 89
imp 2703 89
imp 2678 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 1752
imp 2710 89
imp 2711 89
imp 1686 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 439
all 2721
all 2722
* 5 471
s 2724
+ 2725 1
= 2726 396
imp 2727 89
all 2728
imp 2729 89
+ 401 2724
= 127 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2737 89
imp 321 2738
imp 390 2739
all 2740
all 2741
imp 2742 427
imp 2743 89
imp 2744 89
imp 386 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 439
all 2754
all 2755
imp 2536 1752
imp 2757 89
imp 2758 89
imp 1505 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
all 2770
all 2771
* 5 254
s 2773
+ 2774 1
= 2775 396
imp 2776 89
all 2777
imp 2778 89
+ 401 2773
= 127 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 321 2787
imp 390 2788
all 2789
all 2790
imp 2791 587
imp 2792 89
imp 2793 89
imp 386 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
all 2802
* 5 508
s 2804
+ 2805 1
= 2806 396
imp 2807 89
all 2808
imp 2809 89
+ 401 2804
= 127 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
imp 321 2818
imp 905 2819
all 2820
all 2821
imp 2822 983
imp 2823 89
imp 2824 89
imp 386 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 476 2819
all 2834
all 2835
* 112 254
s 2837
+ 2838 1
= 2839 482
imp 2840 89
all 2841
imp 2842 89
+ 487 2837
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
imp 2851 89
imp 2836 2852
imp 2853 89
imp 2854 89
imp 386 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2833 2863
all 2864
all 2865
all 2866
imp 2833 89
all 2868
imp 2869 89
all 2870
all 2871
imp 2132 191
imp 2162 2106
imp 2874 89
imp 2875 89
imp 2138 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2137 2890
imp 2891 89
imp 2873 2892
imp 2893 89
* 275 5
* 1 168
= 2895 2896
imp 2894 2897
imp 1412 2898
all 2899
all 2900
all 2901
all 2902
+ 127 51
s 2904
+ 2905 1
+ 112 51
= 2906 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 191
+ 2907 1
= 2913 2904
imp 2914 89
all 2915
imp 2916 89
+ 471 51
+ 2918 112
+ 508 51
= 2919 2920
+ 1094 51
= 169 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 410
all 2927
all 2928
+ 1046 51
s 2930
* 2931 5
s 2932
= 1056 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 254
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
imp 2946 89
imp 2929 2947
imp 2948 89
imp 2949 89
imp 386 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
+ 1189 51
= 169 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 410
all 2964
all 2965
+ 945 51
s 2967
* 2968 5
s 2969
= 253 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 127
= 17 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
imp 2983 89
imp 2966 2984
imp 2985 89
imp 2986 89
imp 386 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 1282
imp 2996 89
imp 2997 89
imp 2958 2998
imp 2999 89
imp 3000 89
imp 2921 3001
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
imp 3012 89
all 3013
imp 3014 89
imp 2917 3015
imp 3016 89
imp 2912 3017
imp 3018 89
* 2907 5
+ 17 51
* 1 3021
= 3020 3022
imp 3019 3023
imp 1412 3024
all 3025
all 3026
all 3027
all 3028
= 169 2967
imp 3030 89
all 3031
imp 3032 89
imp 3033 410
all 3034
all 3035
s 2920
* 3037 5
s 3038
= 253 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 127
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
imp 3052 89
imp 3036 3053
imp 3054 89
imp 3055 89
imp 386 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
s 2918
+ 3065 1
+ 254 51
= 3066 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 191
+ 3067 1
= 3073 2918
imp 3074 89
all 3075
imp 3076 89
+ 912 51
+ 3078 112
= 3079 2967
+ 1086 51
= 169 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 410
all 3086
all 3087
s 2922
* 3089 5
s 3090
= 1056 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 254
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3088 3105
imp 3106 89
imp 3107 89
imp 386 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
+ 1057 51
= 169 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 410
all 3122
all 3123
s 2959
* 3125 5
s 3126
= 253 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 127
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3124 3141
imp 3142 89
imp 3143 89
imp 386 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 1282
imp 3153 89
imp 3154 89
imp 3116 3155
imp 3156 89
imp 3157 89
imp 3080 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3077 3172
imp 3173 89
imp 3072 3174
imp 3175 89
imp 3176 2599
imp 3177 89
imp 3178 89
imp 3064 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
+ 472 1
= 3188 254
imp 3189 89
all 3190
imp 3191 89
imp 3192 191
= 2476 471
imp 3194 89
all 3195
imp 3196 89
= 2481 945
= 1056 1097
imp 3199 89
all 3200
imp 3201 89
+ 1102 254
= 17 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3202 3208
imp 3209 89
imp 3210 89
imp 1093 3211
imp 3212 89
imp 3213 89
imp 386 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 2623
imp 3223 89
imp 3224 89
imp 3198 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3197 3239
imp 3240 89
imp 3193 3241
imp 3242 89
imp 3243 1752
imp 3244 89
imp 3245 89
imp 1818 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
* 2907 1
= 5 3255
imp 3254 3256
imp 3187 3257
all 3258
all 3259
all 3260
all 3261
imp 201 239
all 3263
all 3264
all 3265
imp 1599 1752
imp 3267 89
imp 3268 89
imp 1505 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 191
imp 1277 3278
all 3279
all 3280
all 3281
= 169 1197
imp 3283 89
all 3284
imp 3285 89
imp 3286 410
all 3287
all 3288
s 1032
* 3290 5
s 3291
= 253 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 127
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 89
imp 3289 3306
imp 3307 89
imp 3308 89
imp 386 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
+ 508 472
= 442 3318
imp 3319 89
all 3320
imp 3321 89
+ 471 255
= 442 3323
imp 3322 3324
+ 3318 1
= 3326 51
imp 3327 89
all 3328
imp 3329 89
imp 3330 191
imp 3331 89
imp 3325 3332
imp 3333 89
= 7 472
imp 3335 89
all 3336
imp 3337 89
imp 3338 1316
= 3188 5
imp 3340 89
all 3341
imp 3342 89
+ 1197 112
= 3344 127
s 1086
= 169 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 410
all 3351
all 3352
s 1095
* 3354 5
s 3355
= 253 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 127
= 17 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
imp 3369 89
imp 3353 3370
imp 3371 89
imp 3372 89
imp 386 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 1388
imp 3382 89
imp 3383 89
imp 1662 3384
imp 3385 89
imp 3386 89
imp 3345 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3343 3401
imp 3402 89
imp 3339 3403
imp 3404 89
imp 3405 89
imp 3334 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 2599
imp 3412 89
imp 3413 89
imp 3317 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 2597 1752
imp 3423 89
imp 3424 89
imp 1818 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
* 2202 1
= 5 3434
imp 3433 3435
imp 3422 3436
all 3437
all 3438
all 3439
all 3440
= 169 1032
imp 3442 89
all 3443
imp 3444 89
imp 3445 410
all 3446
all 3447
* 1949 5
s 3449
= 414 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 112
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
imp 3463 89
imp 3448 3464
imp 3465 89
imp 3466 89
imp 386 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
= 1 391
imp 3475 3476
imp 577 3477
all 3478
all 3479
all 3480
imp 2836 496
imp 3482 89
imp 3483 89
imp 386 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
* 5 912
s 3493
+ 3494 1
= 3495 396
imp 3496 89
all 3497
imp 3498 89
+ 401 3493
= 127 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
imp 321 3507
imp 512 3508
all 3509
all 3510
imp 3511 531
imp 3512 89
imp 3513 89
imp 386 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
* 1 112
= 5 3523
imp 3524 89
imp 3522 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3492 3530
all 3531
all 3532
all 3533
imp 3511 566
imp 3535 89
imp 3536 89
imp 386 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3522 104
imp 3545 3546
all 3547
all 3548
all 3549
all 3550
imp 3445 3508
all 3552
all 3553
imp 3554 3464
imp 3555 89
imp 3556 89
imp 386 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
* 5 112
= 1 3566
imp 3565 3567
imp 3545 3568
all 3569
all 3570
all 3571
all 3572
imp 1509 2283
imp 1551 2294
imp 3575 89
imp 3576 89
imp 1516 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 1514 3591
imp 3592 89
imp 3574 3593
imp 3594 89
imp 1882 1316
imp 1924 1388
imp 3597 89
imp 3598 89
imp 1551 3599
imp 3600 89
imp 3601 89
imp 1889 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 1887 3616
imp 3617 89
imp 3596 3618
imp 3619 89
imp 1514 1318
= 2476 127
imp 3622 89
all 3623
imp 3624 89
imp 3625 191
imp 3626 89
imp 3621 3627
imp 3628 89
* 5 275
= 3630 70
imp 3629 3631
imp 3620 3632
imp 3595 3633
all 3634
all 3635
all 3636
all 3637
all 3638
= 169 2930
imp 3640 89
all 3641
imp 3642 89
imp 3643 410
all 3644
all 3645
s 3078
* 3647 5
s 3648
= 253 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 127
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 3646 3663
imp 3664 89
imp 3665 89
imp 386 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
= 1033 2918
imp 3675 89
all 3676
imp 3677 89
imp 3678 191
+ 2918 1
= 3680 508
imp 3681 89
all 3682
imp 3683 89
+ 2967 112
= 3685 1046
= 253 3091
imp 3687 89
all 3688
imp 3689 89
+ 3096 127
= 17 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 3698 89
imp 3088 3699
imp 3700 89
imp 3701 89
imp 386 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 1282
imp 3711 89
imp 3712 89
imp 1085 3713
imp 3714 89
imp 3715 89
imp 3686 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3684 3730
imp 3731 89
imp 3679 3732
imp 3733 89
imp 3734 1470
imp 3735 89
imp 3736 89
imp 3674 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
= 135 127
imp 1514 3746
imp 3625 1316
imp 3748 89
imp 3747 3749
imp 3750 89
imp 1468 1752
imp 3752 89
imp 3753 89
imp 1259 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 1600
imp 3751 3763
imp 3745 3764
all 3765
all 3766
all 3767
all 3768
all 3769
+ 508 2918
= 442 3771
imp 3772 89
all 3773
imp 3774 89
+ 471 3067
= 442 3776
imp 3775 3777
+ 3771 1
= 3779 51
imp 3780 89
all 3781
imp 3782 89
imp 3783 191
imp 3784 89
imp 3778 3785
imp 3786 89
= 7 2918
imp 3788 89
all 3789
imp 3790 89
imp 3791 1316
= 3680 5
imp 3793 89
all 3794
imp 3795 89
= 3685 127
imp 3710 1388
imp 3798 89
imp 3799 89
imp 1662 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3796 3817
imp 3818 89
imp 3792 3819
imp 3820 89
imp 3821 89
imp 3787 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 2599
imp 3828 89
imp 3829 89
imp 3064 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
+ 1032 471
= 442 3839
imp 3840 89
all 3841
imp 3842 89
+ 472 254
= 442 3844
imp 3843 3845
+ 3839 1
= 3847 51
imp 3848 89
all 3849
imp 3850 89
imp 3851 191
imp 3852 89
imp 3846 3853
imp 3854 89
imp 3855 2592
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 1752
imp 3861 89
imp 3862 89
imp 1818 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 5 615
imp 3871 3872
imp 3838 3873
all 3874
all 3875
all 3876
all 3877
= 169 1232
imp 3879 89
all 3880
imp 3881 89
imp 3882 410
all 3883
all 3884
s 472
* 3886 5
s 3887
= 253 3888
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
imp 386 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
+ 0 255
= 442 3914
imp 3915 89
all 3916
imp 3917 89
+ 0 252
= 442 3919
imp 3918 3920
+ 3914 1
= 3922 51
imp 3923 89
all 3924
imp 3925 89
imp 3926 191
imp 3927 89
imp 3921 3928
imp 3929 89
= 7 255
imp 3931 89
all 3932
imp 3933 89
imp 3934 1316
= 1056 5
imp 3936 89
all 3937
imp 3938 89
+ 1232 112
= 3940 127
= 253 1966
imp 3942 89
all 3943
imp 3944 89
+ 1971 127
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 3953 89
imp 1963 3954
imp 3955 89
imp 3956 89
imp 386 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 1388
imp 3966 89
imp 3967 89
imp 1662 3968
imp 3969 89
imp 3970 89
imp 3941 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3939 3985
imp 3986 89
imp 3935 3987
imp 3988 89
imp 3989 89
imp 3930 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 1752
imp 3996 89
imp 3997 89
imp 3913 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 191
all 4007
all 4008
* 5 945
s 4010
+ 4011 1
= 4012 396
imp 4013 89
all 4014
imp 4015 89
+ 401 4010
= 127 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4016 4022
imp 4023 89
imp 321 4024
imp 1126 4025
all 4026
all 4027
imp 4028 1145
imp 4029 89
imp 4030 89
imp 386 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
= 113 69
imp 4040 89
all 4041
imp 4042 89
imp 4039 4043
imp 1505 4044
imp 2455 4045
all 4046
all 4047
all 4048
= 169 1331
imp 4050 89
all 4051
imp 4052 89
imp 4053 410
all 4054
all 4055
s 1232
* 4057 5
s 4058
= 253 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 127
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
imp 4072 89
imp 4056 4073
imp 4074 89
imp 4075 89
imp 386 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
+ 912 1032
= 442 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 3319
+ 4085 1
= 4091 51
imp 4092 89
all 4093
imp 4094 89
imp 4095 191
imp 4096 89
imp 4090 4097
imp 4098 89
= 7 1032
imp 4100 89
all 4101
imp 4102 89
imp 4103 1316
= 1033 5
imp 4105 89
all 4106
imp 4107 89
+ 1331 112
= 4109 127
s 1048
= 169 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 410
all 4116
all 4117
s 1058
* 4119 5
s 4120
= 253 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 127
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
imp 4134 89
imp 4118 4135
imp 4136 89
imp 4137 89
imp 386 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 1388
imp 4147 89
imp 4148 89
imp 1662 4149
imp 4150 89
imp 4151 89
imp 4110 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4108 4166
imp 4167 89
imp 4104 4168
imp 4169 89
imp 4170 89
imp 4099 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 1470
imp 4177 89
imp 4178 89
imp 4084 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 3882 4025
all 4188
all 4189
= 414 3888
imp 4191 89
all 4192
imp 4193 89
+ 3893 112
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
imp 4202 89
imp 4190 4203
imp 4204 89
imp 4205 89
imp 386 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 4043
imp 3913 4215
imp 4187 4216
all 4217
all 4218
all 4219
imp 4049 4220
all 4221
+ 508 0
= 442 4223
imp 4224 89
all 4225
imp 4226 89
+ 471 0
= 442 4228
imp 4227 4229
+ 4223 1
= 4231 51
imp 4232 89
all 4233
imp 4234 89
imp 4235 191
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 2704
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 1470
imp 4245 89
imp 4246 89
imp 1686 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 390 3508
all 4256
all 4257
imp 4258 427
imp 4259 89
imp 4260 89
imp 386 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 4043
imp 1686 4270
imp 4255 4271
all 4272
all 4273
all 4274
ind 4049
= 112 1
imp 4277 858
hyp
spec 110 17 4279
spec 4278 59 4280
= 1 69
= 64 51
= 1 17
spec 440 5 4279
mp 1686 4285 4279
refl 5
law 4287
subst 4284 5 51 4286 4288
= 55 51
= 1 5
imp 390 4025
all 4292
all 4293
imp 4294 427
imp 4295 89
imp 4296 89
imp 386 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 439
spec 2755 112 4279
spec 4306 1 4307
mp 4269 4308 4279
refl 1
law 4310
subst 4291 1 51 4309 4311
spec 56 51 4279
subst 4290 51 1 4312 4313
subst 4283 51 5 4289 4314
refl 59
law 4316
subst 4282 59 51 4315 4317
+ 912 0
= 442 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 4224
+ 4319 1
= 4325 51
imp 4326 89
all 4327
imp 4328 89
imp 4329 191
imp 4330 89
imp 4324 4331
imp 4332 89
imp 4333 2704
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 1752
imp 4339 89
imp 4340 89
imp 1686 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 439
spec 2722 112 4279
spec 4350 17 4351
mp 4255 4352 4279
subst 4277 51 59 4318 4353
mp 1600 4281 4354
intro 4355
intro 4356
intro 4357
gen 4358
gen 4359
gen 4360
mp 4275 4276 4361
imp 1038 89
+ 945 912
= 442 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 2363
+ 4364 1
= 4370 51
imp 4371 89
all 4372
imp 4373 89
imp 4374 191
imp 4375 89
imp 4369 4376
imp 4377 89
= 7 912
imp 4379 89
all 4380
imp 4381 89
imp 4382 1316
+ 912 1
= 4384 5
imp 4385 89
all 4386
imp 4387 89
+ 1189 112
= 4389 127
v n16
= 169 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 410
all 4396
all 4397
* 3346 5
s 4399
= 253 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 127
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
imp 4413 89
imp 4398 4414
imp 4415 89
imp 4416 89
imp 386 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 1388
imp 4426 89
imp 4427 89
imp 1662 4428
imp 4429 89
imp 4430 89
imp 4390 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4388 4445
imp 4446 89
imp 4383 4447
imp 4448 89
imp 4449 89
imp 4378 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 1752
imp 4456 89
imp 4457 89
imp 1382 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
+ 1046 254
= 442 4469
imp 4470 89
all 4471
imp 4472 89
+ 945 127
= 442 4474
imp 4473 4475
+ 4469 1
= 4477 51
imp 4478 89
all 4479
imp 4480 89
imp 4481 191
imp 4482 89
imp 4476 4483
imp 4484 89
imp 4485 2531
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 1752
imp 4491 89
imp 4492 89
imp 1505 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
spec 2771 127 4279
spec 4504 112 4505
= 128 671
imp 4507 89
all 4508
imp 4509 89
= 414 1234
imp 4511 89
all 4512
imp 4513 89
+ 1239 112
= 17 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4522 89
imp 1231 4523
imp 4524 89
imp 4525 89
imp 386 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
spec 1027 127 4279
* 127 112
= 2476 4538
imp 4539 89
all 4540
imp 4541 89
* 5 1094
s 4543
+ 4544 1
= 4545 396
imp 4546 89
all 4547
imp 4548 89
+ 401 4543
= 127 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 321 4557
imp 1193 4558
all 4559
all 4560
= 414 1199
imp 4562 89
all 4563
imp 4564 89
+ 1204 112
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 4561 4574
imp 4575 89
imp 4576 89
imp 386 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
* 5 1057
s 4588
+ 4589 1
= 4590 396
imp 4591 89
all 4592
imp 4593 89
+ 401 4588
= 127 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 321 4602
imp 905 4603
all 4604
all 4605
imp 4606 983
imp 4607 89
imp 4608 89
imp 386 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
spec 2871 471 4279
spec 4620 254 4621
* 254 127
= 1040 4623
imp 4624 89
all 4625
imp 4626 89
* 2362 112
+ 4628 1
= 4629 4623
imp 4630 89
all 4631
imp 4632 89
= 1040 4628
imp 4634 89
all 4635
imp 4636 89
* 4364 127
= 2384 4638
imp 4639 89
all 4640
imp 4641 89
+ 4638 1
= 4643 5
imp 4644 89
all 4645
imp 4646 89
imp 4647 2388
imp 4642 4648
= 4384 17
imp 4650 89
all 4651
imp 4652 89
imp 108 4388
imp 4653 4654
all 4655
* 2367 17
spec 125 254 4279
spec 4656 4657 4658
spec 4649 4538 4659
= 254 4657
= 471 1
imp 4662 2388
spec 110 254 4279
spec 4663 4657 4664
+ 1189 1046
= 442 4666
imp 4667 89
all 4668
imp 4669 89
+ 1046 945
= 442 4671
imp 4670 4672
+ 4666 1
= 4674 51
imp 4675 89
all 4676
imp 4677 89
imp 4678 191
imp 4679 89
imp 4673 4680
imp 4681 89
= 7 1046
imp 4683 89
all 4684
imp 4685 89
imp 4686 1316
+ 1046 1
= 4688 5
imp 4689 89
all 4690
imp 4691 89
+ 1057 112
= 4693 127
v n18
= 169 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 410
all 4700
all 4701
s 4391
* 4703 5
s 4704
= 253 4705
imp 4706 89
all 4707
imp 4708 89
* 1 4705
+ 4710 127
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4709 4716
imp 4717 89
imp 4718 89
imp 4702 4719
imp 4720 89
imp 4721 89
imp 386 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 1388
imp 4731 89
imp 4732 89
imp 1662 4733
imp 4734 89
imp 4735 89
imp 4694 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4692 4750
imp 4751 89
imp 4687 4752
imp 4753 89
imp 4754 89
imp 4682 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 1470
imp 4761 89
imp 4762 89
imp 2506 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
+ 1189 1331
= 442 4772
imp 4773 89
all 4774
imp 4775 89
+ 1046 1197
= 442 4777
imp 4776 4778
+ 4772 1
= 4780 51
imp 4781 89
all 4782
imp 4783 89
imp 4784 191
imp 4785 89
imp 4779 4786
imp 4787 89
= 7 1331
imp 4789 89
all 4790
imp 4791 89
imp 4792 1316
+ 1331 1
= 4794 5
imp 4795 89
all 4796
imp 4797 89
+ 1058 112
= 4799 127
s 4695
= 169 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 410
all 4806
all 4807
s 4703
* 4809 5
s 4810
= 253 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 127
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4824 89
imp 4808 4825
imp 4826 89
imp 4827 89
imp 386 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 1388
imp 4837 89
imp 4838 89
imp 1662 4839
imp 4840 89
imp 4841 89
imp 4800 4842
imp 4843 89
imp 4844 89
all 4845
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
imp 4798 4856
imp 4857 89
imp 4793 4858
imp 4859 89
imp 4860 89
imp 4788 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
= 508 59
imp 4867 89
imp 4866 4868
imp 4869 89
imp 4870 89
imp 3965 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
+ 1094 1524
= 442 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 4773
+ 4880 1
= 4886 51
imp 4887 89
all 4888
imp 4889 89
imp 4890 191
imp 4891 89
imp 4885 4892
imp 4893 89
= 7 1524
imp 4895 89
all 4896
imp 4897 89
imp 4898 1316
+ 1524 1
= 4900 5
imp 4901 89
all 4902
imp 4903 89
+ 3346 112
= 4905 127
v n19
s 4907
= 169 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 410
all 4913
all 4914
v n17
s 4916
s 4917
* 4918 5
s 4919
= 253 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 127
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4933 89
imp 4915 4934
imp 4935 89
imp 4936 89
imp 386 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 1388
imp 4946 89
imp 4947 89
imp 1662 4948
imp 4949 89
imp 4950 89
imp 4906 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4904 4965
imp 4966 89
imp 4899 4967
imp 4968 89
imp 4969 89
imp 4894 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
= 912 59
imp 4976 89
imp 4975 4977
imp 4978 89
imp 4979 89
imp 3381 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
+ 1094 1189
= 442 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 4667
+ 4989 1
= 4995 51
imp 4996 89
all 4997
imp 4998 89
imp 4999 191
imp 5000 89
imp 4994 5001
imp 5002 89
= 7 1189
imp 5004 89
all 5005
imp 5006 89
imp 5007 1316
+ 1189 1
= 5009 5
imp 5010 89
all 5011
imp 5012 89
+ 1086 112
= 5014 127
= 169 4907
imp 5016 89
all 5017
imp 5018 89
imp 5019 410
all 5020
all 5021
* 4917 5
s 5023
= 253 5024
imp 5025 89
all 5026
imp 5027 89
* 1 5024
+ 5029 127
= 17 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5028 5035
imp 5036 89
imp 5037 89
imp 5022 5038
imp 5039 89
imp 5040 89
imp 386 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 1388
imp 5050 89
imp 5051 89
imp 1662 5052
imp 5053 89
imp 5054 89
imp 5015 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5013 5069
imp 5070 89
imp 5008 5071
imp 5072 89
imp 5073 89
imp 5003 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 1752
imp 5080 89
imp 5081 89
imp 1122 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
* 2362 1
= 471 5091
imp 5090 5092
imp 4988 5093
+ 1057 1095
= 442 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 4881
+ 5095 1
= 5101 51
imp 5102 89
all 5103
imp 5104 89
imp 5105 191
imp 5106 89
imp 5100 5107
imp 5108 89
= 7 1095
imp 5110 89
all 5111
imp 5112 89
imp 5113 1316
+ 1095 1
= 5115 5
imp 5116 89
all 5117
imp 5118 89
+ 4111 112
= 5120 127
v n20
s 5122
= 169 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 410
all 5128
all 5129
s 4801
* 5131 5
s 5132
= 253 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 127
= 17 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
imp 5146 89
imp 5130 5147
imp 5148 89
imp 5149 89
imp 386 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 1388
imp 5159 89
imp 5160 89
imp 1662 5161
imp 5162 89
imp 5163 89
imp 5121 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5119 5178
imp 5179 89
imp 5114 5180
imp 5181 89
imp 5182 89
imp 5109 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 2599
imp 5189 89
imp 5190 89
imp 4146 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
+ 1057 1094
= 442 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 4990
+ 5200 1
= 5206 51
imp 5207 89
all 5208
imp 5209 89
imp 5210 191
imp 5211 89
imp 5205 5212
imp 5213 89
= 7 1094
imp 5215 89
all 5216
imp 5217 89
imp 5218 1316
+ 1094 1
= 5220 5
imp 5221 89
all 5222
imp 5223 89
+ 1048 112
= 5225 127
= 169 5122
imp 5227 89
all 5228
imp 5229 89
imp 5230 410
all 5231
all 5232
* 4801 5
s 5234
= 253 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 127
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
imp 5248 89
imp 5233 5249
imp 5250 89
imp 5251 89
imp 386 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 1388
imp 5261 89
imp 5262 89
imp 1662 5263
imp 5264 89
imp 5265 89
imp 5226 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5224 5280
imp 5281 89
imp 5219 5282
imp 5283 89
imp 5284 89
imp 5214 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 1752
imp 5291 89
imp 5292 89
imp 2414 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
* 4364 1
= 5 5302
imp 5301 5303
imp 5199 5304
all 5305
+ 1086 472
= 442 5307
imp 5308 89
all 5309
imp 5310 89
+ 1057 255
= 442 5312
imp 5311 5313
+ 5307 1
= 5315 51
imp 5316 89
all 5317
imp 5318 89
imp 5319 191
imp 5320 89
imp 5314 5321
imp 5322 89
imp 5323 3406
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 2599
imp 5329 89
imp 5330 89
imp 3317 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
+ 1086 471
= 442 5340
imp 5341 89
all 5342
imp 5343 89
+ 1057 254
= 442 5345
imp 5344 5346
+ 5340 1
= 5348 51
imp 5349 89
all 5350
imp 5351 89
imp 5352 191
imp 5353 89
imp 5347 5354
imp 5355 89
imp 5356 2592
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 1752
imp 5362 89
imp 5363 89
imp 1818 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
+ 1046 17
* 5373 1
= 5 5374
imp 5372 5375
imp 5339 5376
all 5377
all 5378
spec 3440 508 4279
spec 5379 471 5380
spec 5306 254 5381
spec 5094 17 5382
mp 4879 5383 4279
mp 4771 5384 4279
mp 4661 4665 5385
mp 4637 4660 5386
* 912 1032
* 5388 69
+ 5389 1
= 5390 4623
imp 5391 89
all 5392
imp 5393 89
= 4629 5389
imp 5395 89
all 5396
imp 5397 89
* 945 1232
* 5399 671
= 4643 5400
imp 5401 89
all 5402
imp 5403 89
+ 5400 1
= 5405 5
imp 5406 89
all 5407
imp 5408 89
imp 5409 4647
imp 5404 5410
* 4671 254
+ 5412 1
= 5413 17
imp 5414 89
all 5415
imp 5416 89
= 5413 5
imp 5418 89
all 5419
imp 5420 89
imp 108 5421
imp 5417 5422
all 5423
* 508 472
* 5425 59
spec 125 4657 4279
spec 5424 5426 5427
spec 5411 4538 5428
= 2370 5388
imp 5430 89
all 5431
imp 5432 89
= 4370 5399
imp 5434 89
all 5435
imp 5436 89
* 5399 5
= 4643 5438
imp 5439 89
all 5440
imp 5441 89
imp 858 5442
imp 5437 5443
+ 4671 1
* 1046 1197
= 5445 5446
imp 5447 89
all 5448
imp 5449 89
* 4671 17
+ 5451 1
* 5446 5
= 5452 5453
imp 5454 89
all 5455
imp 5456 89
imp 108 5457
imp 5450 5458
all 5459
= 4674 112
imp 5461 89
all 5462
imp 5463 89
* 4666 17
+ 5465 1
= 5466 148
imp 5467 89
all 5468
imp 5469 89
imp 108 5470
imp 5464 5471
all 5472
all 5473
spec 157 2367 4279
spec 5474 5425 5475
spec 5460 17 5476
spec 5444 59 5477
* 51 508
+ 912 5479
+ 5480 1
= 5481 5388
imp 5482 89
all 5483
imp 5484 89
= 2370 5480
imp 5486 89
all 5487
imp 5488 89
* 51 912
+ 945 5490
= 4370 5491
imp 5492 89
all 5493
imp 5494 89
+ 5491 1
= 5496 5
imp 5497 89
all 5498
imp 5499 89
= 4370 5
imp 5501 89
all 5502
imp 5503 89
imp 5500 5504
imp 5495 5505
= 5445 17
imp 5507 89
all 5508
imp 5509 89
= 5445 5
imp 5511 89
all 5512
imp 5513 89
imp 108 5514
imp 5510 5515
all 5516
* 51 471
+ 508 5518
spec 125 2367 4279
spec 5517 5519 5520
spec 5506 5425 5521
= 2367 5519
= 2362 1
imp 5524 5504
spec 110 2367 4279
spec 5525 5519 5526
+ 471 508
= 1 5480
= 5480 1
+ 1 912
= 4384 5531
spec 15 508 4279
spec 5532 471 5533
= 5480 4384
spec 56 471 4279
refl 5519
law 5537
subst 5535 5518 471 5536 5538
subst 5530 2367 5528 5534 5539
subst 5529 5519 5528 5540 5538
subst 5524 5528 5519 5541 5534
mp 5523 5527 5542
mp 5489 5522 5543
* 912 508
+ 912 5545
+ 5546 1
= 5547 5388
imp 5548 89
all 5549
imp 5550 89
= 5481 5546
imp 5552 89
all 5553
imp 5554 89
* 945 912
+ 945 5556
= 5496 5557
imp 5558 89
all 5559
imp 5560 89
+ 5557 1
= 5562 5
imp 5563 89
all 5564
imp 5565 89
imp 5566 5500
imp 5561 5567
* 51 945
+ 1046 5569
+ 5570 1
= 5571 17
imp 5572 89
all 5573
imp 5574 89
= 5571 5
imp 5576 89
all 5577
imp 5578 89
imp 108 5579
imp 5575 5580
all 5581
* 508 471
+ 508 5583
spec 125 5519 4279
spec 5582 5584 5585
spec 5568 5425 5586
+ 5479 1
= 5588 5545
imp 5589 89
all 5590
imp 5591 89
= 4384 912
imp 5593 89
all 5594
imp 5595 89
+ 945 1
= 5597 945
imp 5598 89
all 5599
imp 5600 89
+ 5490 1
= 5602 5
imp 5603 89
all 5604
imp 5605 89
+ 945 5
= 5496 5607
imp 5608 89
all 5609
imp 5610 89
imp 5606 5611
imp 5601 5612
= 4688 1046
imp 5614 89
all 5615
imp 5616 89
+ 5373 1
+ 1046 5
= 5618 5619
imp 5620 89
all 5621
imp 5622 89
imp 108 5623
imp 5617 5624
all 5625
= 5009 112
imp 5627 89
all 5628
imp 5629 89
+ 1189 17
+ 5631 1
= 5632 135
imp 5633 89
all 5634
imp 5635 89
imp 108 5636
imp 5630 5637
all 5638
all 5639
spec 144 508 4279
spec 5640 508 5641
spec 5626 5518 5642
spec 5613 5583 5643
spec 92 508 4279
mp 5596 5644 5645
= 2384 508
imp 5647 89
all 5648
imp 5649 89
= 442 912
imp 5651 89
all 5652
imp 5653 89
= 442 945
imp 5655 89
all 5656
imp 5657 89
* 945 5
= 5602 5659
imp 5660 89
all 5661
imp 5662 89
imp 4388 5663
imp 5658 5664
= 442 1046
imp 5666 89
all 5667
imp 5668 89
* 51 17
+ 5670 1
* 1046 5
= 5671 5672
imp 5673 89
all 5674
imp 5675 89
imp 108 5676
imp 5669 5677
all 5678
= 5671 148
imp 5680 89
all 5681
imp 5682 89
imp 108 5683
imp 792 5684
all 5685
all 5686
spec 157 51 4279
spec 5687 508 5688
spec 5679 471 5689
spec 5665 471 5690
= 0 508
imp 5692 89
= 2 912
imp 5694 89
all 5695
imp 5696 89
= 0 1
imp 5698 89
imp 5699 606
imp 97 5700
spec 210 0 4279
spec 5701 508 5702
spec 97 508 4279
mp 5697 5703 5704
= 508 0
refl 0
law 5707
subst 191 0 508 4279 5708
mp 5706 4279 5709
intro 5710
mp 5693 5705 5711
mp 5654 5691 5712
spec 92 471 4279
mp 5650 5713 5714
mp 5592 5646 5715
mp 5555 5587 5716
= 5584 5425
= 5546 1
imp 5719 5566
spec 110 5584 4279
spec 5720 5425 5721
* 471 508
+ 5723 508
= 1 5388
= 5388 1
+ 51 471
* 508 5727
+ 51 508
* 912 5729
= 5730 1
+ 508 5723
spec 5532 5723 5533
* 508 51
+ 5734 5583
* 912 51
+ 5736 5545
= 5737 1
= 5546 4384
* 912 1
* 1 912
= 5740 5741
spec 66 508 4279
spec 5742 471 5743
refl 5584
law 5745
subst 5739 5583 5723 5744 5746
+ 1 5545
= 5737 5748
spec 53 508 4279
refl 5735
law 5751
subst 5749 5734 508 5750 5752
subst 5738 5584 5732 5747 5753
* 912 442
+ 5736 5740
= 5755 5756
* 945 8
* 945 1
+ 5659 5759
= 5758 5760
all 5761
spec 74 508 4279
spec 5762 51 5763
spec 5757 471 5764
subst 5731 5735 5732 5754 5765
subst 5731 5732 5724 5733 5766
= 5388 5740
= 1032 1
+ 1 508
= 2384 5770
spec 15 471 4279
spec 5771 51 5772
= 1 2920
= 2920 1
s 4228
s 4223
= 5777 193
add0 471
law 5779
refl 5776
law 5781
subst 5778 4228 471 5780 5782
addS 471 0
law 5784
subst 5775 5776 472 5783 5785
refl 2918
law 5787
subst 5774 2918 472 5786 5788
subst 5769 2918 5727 5773 5789
refl 5425
law 5791
subst 5768 472 5727 5790 5792
subst 5726 5728 5724 5767 5793
subst 5725 5425 5724 5794 5792
subst 5719 5732 5724 5733 5747
subst 5719 5724 5425 5795 5796
mp 5718 5722 5797
mp 5551 5717 5798
mp 5485 5544 5799
mp 5433 5478 5800
= 254 59
imp 5802 89
imp 5079 5803
imp 5804 89
imp 5805 89
imp 1122 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 1327 4603
all 5815
all 5816
= 414 1333
imp 5818 89
all 5819
imp 5820 89
+ 1338 112
= 17 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5821 5827
imp 5828 89
imp 5829 89
imp 5817 5830
imp 5831 89
imp 5832 89
imp 386 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
= 128 148
imp 5842 89
all 5843
imp 5844 89
imp 5841 5845
imp 1358 5846
imp 5814 5847
= 471 59
imp 5849 89
imp 5290 5850
imp 5851 89
imp 5852 89
imp 2414 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
* 5 1086
s 5862
+ 5863 1
= 5864 396
imp 5865 89
all 5866
imp 5867 89
+ 401 5862
= 127 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
imp 321 5876
imp 1520 5877
all 5878
all 5879
= 414 1526
imp 5881 89
all 5882
imp 5883 89
+ 1531 112
= 17 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 5892 89
imp 5880 5893
imp 5894 89
imp 5895 89
imp 386 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
= 2476 69
imp 5905 89
all 5906
imp 5907 89
imp 5904 5908
imp 2506 5909
imp 5861 5910
all 5911
+ 1086 1057
= 442 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 5201
+ 5913 1
= 5919 51
imp 5920 89
all 5921
imp 5922 89
imp 5923 191
imp 5924 89
imp 5918 5925
imp 5926 89
= 7 1057
imp 5928 89
all 5929
imp 5930 89
imp 5931 1316
+ 1057 1
= 5933 5
imp 5934 89
all 5935
imp 5936 89
+ 4391 112
= 5938 127
v n21
= 169 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 410
all 5945
all 5946
* 4908 5
s 5948
= 253 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 127
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
imp 5962 89
imp 5947 5963
imp 5964 89
imp 5965 89
imp 386 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 1388
imp 5975 89
imp 5976 89
imp 1662 5977
imp 5978 89
imp 5979 89
imp 5939 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5937 5994
imp 5995 89
imp 5932 5996
imp 5997 89
imp 5998 89
imp 5927 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 1470
imp 6005 89
imp 6006 89
imp 4425 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
* 5 1048
s 6016
+ 6017 1
= 6018 396
imp 6019 89
all 6020
imp 6021 89
+ 401 6016
= 127 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 321 6030
imp 1090 6031
all 6032
all 6033
= 414 1097
imp 6035 89
all 6036
imp 6037 89
+ 1102 112
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
imp 6046 89
imp 6034 6047
imp 6048 89
imp 6049 89
imp 386 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 4043
imp 1122 6059
imp 6015 6060
all 6061
all 6062
spec 6063 17 4279
spec 5912 5 6064
spec 5848 1 6065
mp 4771 6066 4279
mp 1382 6067 4279
mp 4585 6068 4279
mp 4043 5801 6069
mp 5398 5429 6070
= 5426 4538
= 5389 1
imp 6073 5409
spec 110 5426 4279
spec 6074 4538 6075
= 1 4623
* 1 127
= 6078 5389
= 1 254
= 1033 2078
imp 6081 89
all 6082
imp 6083 89
+ 2083 508
= 17 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
imp 6092 89
imp 2075 6093
imp 6094 89
imp 6095 89
imp 386 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
= 414 1899
imp 6105 89
all 6106
imp 6107 89
+ 1904 112
= 17 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 89
imp 1896 6117
imp 6118 89
imp 6119 89
imp 386 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
* 1032 17
= 1 6129
imp 6128 6130
imp 1358 6131
= 414 1966
imp 6133 89
all 6134
imp 6135 89
+ 1971 112
= 17 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 6144 89
imp 1963 6145
imp 6146 89
imp 6147 89
imp 386 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
= 1 1233
imp 6156 6157
imp 2506 6158
all 6159
spec 3480 471 4279
spec 6160 5 6161
spec 6132 127 6162
mp 1382 6163 4279
mp 6104 6164 4279
refl 127
law 6166
subst 6080 127 1130 6165 6167
* 6129 1
= 6169 5389
* 1 508
= 1 127
imp 2072 4558
all 6173
all 6174
= 3188 2078
imp 6176 89
all 6177
imp 6178 89
+ 2083 471
= 17 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
imp 6187 89
imp 6175 6188
imp 6189 89
imp 6190 89
imp 386 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 5817 1564
imp 6200 89
imp 6201 89
imp 386 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 1893 4603
all 6211
all 6212
imp 6213 6117
imp 6214 89
imp 6215 89
imp 386 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
= 1 3493
imp 6224 6225
imp 6210 6226
imp 5880 2495
imp 6228 89
imp 6229 89
imp 386 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 1960 5877
all 6239
all 6240
imp 6241 6145
imp 6242 89
imp 6243 89
imp 386 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
= 1 4010
imp 6252 6253
imp 6238 6254
all 6255
imp 512 6031
all 6257
all 6258
imp 6259 566
imp 6260 89
imp 6261 89
imp 386 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 3445 6031
all 6271
all 6272
imp 6273 3464
imp 6274 89
imp 6275 89
imp 386 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
* 5 1046
= 1 6285
imp 6284 6286
imp 6270 6287
all 6288
all 6289
spec 3572 508 4279
spec 6290 471 6291
spec 6256 1 6292
spec 6227 112 6293
mp 4585 6294 4279
mp 6199 6295 4279
refl 112
law 6297
subst 6172 112 6171 6296 6298
* 6129 3493
= 6300 1
* 5 5723
* 1 6302
* 1 2804
+ 6303 6304
= 1 5389
* 5724 64
* 508 912
+ 6308 912
* 5 17
* 6309 6310
= 6311 1
* 5723 64
* 508 64
+ 6313 6314
* 6308 6310
* 912 6310
+ 6316 6317
= 6318 1
+ 6303 6314
* 17 6308
* 5 6321
+ 6322 6317
+ 6322 1
= 6323 6324
= 6317 1
* 508 5
* 1 6327
* 912 17
* 5 6329
= 6330 59
spec 5742 5 5743
refl 6328
law 6333
subst 6331 6327 2804 6332 6334
* 6171 5
* 3493 1
* 5 5740
= 6337 6338
spec 86 1 4279
spec 85 508 6340
spec 6339 5 6341
* 508 1
* 6343 5
* 912 5
* 6345 17
* 1 17
= 6346 6347
spec 5742 1 5743
refl 6344
law 6350
subst 6348 6343 6171 6349 6351
= 1 6346
* 6345 1
* 912 59
= 6354 6355
* 5659 1
* 945 59
= 6357 6358
all 6359
spec 86 508 4279
spec 6360 1 6361
spec 6356 5 6362
subst 6353 6344 6314 6363 6351
subst 6326 6344 6336 6352 6364
subst 6326 6336 6328 6342 6365
subst 6326 6328 6304 6335 6366
refl 6320
law 6368
subst 6325 6314 6304 6367 6369
+ 1 6317
= 6318 6371
= 6316 1
* 471 6304
* 17 912
* 5 6375
* 508 6376
= 6377 1
* 471 2804
* 1 6379
* 508 6375
* 5 6381
= 6382 59
= 6381 1
* 2724 508
* 17 508
* 6386 1
* 17 6343
= 6387 6388
* 148 1
* 112 59
= 6390 6391
all 6392
spec 86 5 4279
spec 6393 471 6394
spec 6389 508 6395
* 471 5
* 6397 508
* 508 17
* 6399 912
= 6400 5741
= 6343 6171
spec 66 471 4279
spec 6402 5 6403
refl 6398
law 6405
subst 6401 6397 2724 6404 6406
= 1 6400
* 6399 1
* 508 70
= 6409 6410
all 6356
spec 86 471 4279
spec 6412 5 6413
spec 6411 508 6414
subst 6408 6398 6379 6415 6406
subst 6384 6398 6385 6407 6416
subst 6384 6385 6302 6396 6417
refl 6380
law 6419
subst 6383 6379 6302 6418 6420
* 1 471
* 6422 2804
* 2804 1
* 5 6343
= 6424 6425
spec 85 471 6340
spec 6426 2804 6427
* 471 1
* 6429 2804
* 6327 6375
* 1 6375
= 6431 6432
spec 6402 1 6403
refl 6430
law 6435
subst 6433 6429 6422 6434 6436
= 1 6431
* 6327 1
* 508 59
= 6439 6440
spec 6412 1 6413
spec 6441 2804 6442
subst 6438 6430 6374 6443 6436
subst 6378 6430 6423 6437 6444
subst 6378 6423 6380 6428 6445
subst 6378 6380 6303 6421 6446
* 471 6314
* 508 6317
= 6449 6343
refl 6448
law 6451
subst 6450 6314 6304 6367 6452
* 6308 1
* 508 5740
= 6454 6455
spec 6412 508 6413
spec 6456 64 6457
subst 6373 6448 6374 6453 6458
subst 6373 6374 6303 6447 6459
refl 6315
law 6461
subst 6372 6313 6303 6460 6462
subst 6319 6320 6305 6370 6463
* 6309 1
+ 6454 5740
= 6465 6466
* 912 945
+ 6468 5
* 6469 1
* 6468 1
+ 6471 59
= 6470 6472
all 6473
spec 80 5723 4279
spec 6474 508 6475
spec 6467 64 6476
subst 6312 6315 6305 6464 6477
* 5724 59
* 6309 69
= 6480 6465
= 70 6347
spec 66 5 4279
spec 6482 1 6483
refl 6479
law 6485
subst 6481 59 64 6484 6486
* 1 69
= 5389 6488
refl 5426
law 6490
subst 6489 5425 5724 5794 6491
subst 6073 6479 6307 6487 6492
subst 6073 6307 6305 6478 6493
subst 6306 5426 6305 6494 6491
+ 5 2724
* 6496 6171
+ 17 6386
* 6498 3493
= 6499 1
+ 6304 6303
+ 6376 1
+ 1 6376
= 6502 6503
spec 15 6304 4279
spec 6504 6303 6505
* 5 6171
* 2724 6171
+ 6507 6508
* 17 3493
* 6386 3493
+ 6510 6511
= 6512 1
+ 6304 6508
+ 6376 6511
= 6515 6502
= 6511 1
* 1 5723
* 5 6518
* 5 6308
* 17 6520
= 6521 1
* 64 5723
* 6310 1
* 5 70
= 6524 6525
spec 85 5 6340
spec 6526 5723 6527
* 59 5723
* 69 6308
* 1 6308
= 6530 6531
refl 6529
law 6533
subst 6532 59 64 6484 6534
= 1 6530
spec 6393 1 6394
spec 84 5723 6537
subst 6536 6529 6519 6538 6534
subst 6522 6529 6523 6535 6539
subst 6522 6523 6303 6528 6540
* 471 6171
* 5 6542
* 508 3493
* 17 6544
= 6545 70
= 6544 1
* 6422 508
spec 6426 508 6427
* 6429 508
* 6327 912
= 6551 5741
refl 6550
law 6553
subst 6552 6429 6422 6434 6554
= 1 6551
spec 6441 508 6442
subst 6556 6550 6542 6557 6554
subst 6547 6550 6548 6555 6558
subst 6547 6548 6518 6549 6559
refl 6543
law 6561
subst 6546 6542 6518 6560 6562
spec 6389 6171 6395
subst 6517 6543 6519 6563 6564
subst 6517 6519 6303 6541 6565
refl 6514
law 6567
subst 6516 6508 6303 6566 6568
+ 1 6511
= 6512 6570
= 6510 1
* 64 508
spec 6526 508 6527
* 59 508
* 69 912
= 6576 5741
refl 6575
law 6578
subst 6577 59 64 6484 6579
= 1 6576
spec 84 508 6537
subst 6581 6575 6507 6582 6579
subst 6572 6575 6573 6580 6583
subst 6572 6573 6304 6574 6584
refl 6509
law 6586
subst 6571 6507 6304 6585 6587
subst 6513 6514 6501 6569 6588
* 6498 1
+ 70 6387
= 6590 6591
* 135 1
+ 615 59
= 6593 6594
all 6595
spec 80 5 4279
spec 6596 2724 6597
spec 6592 6171 6598
subst 6500 6509 6501 6589 6599
subst 6500 6501 6305 6506 6600
* 1 3493
= 6300 6602
= 6129 1
* 5727 5
* 5729 17
= 6606 1
+ 372 6397
+ 5670 6399
= 6609 1
+ 5 6397
+ 17 6399
= 6612 25
refl 6611
law 6614
subst 6613 6397 2724 6404 6615
+ 1 6399
= 6609 6617
spec 56 5 4279
refl 6608
law 6620
subst 6618 372 5 6619 6621
subst 6610 6611 6496 6616 6622
* 5729 1
+ 55 6343
= 6624 6625
+ 51 5
* 6627 1
+ 55 59
= 6628 6629
all 6630
spec 80 51 4279
spec 6631 471 6632
spec 6626 5 6633
subst 6607 6608 6496 6623 6634
= 6129 6347
refl 1130
law 6637
subst 6636 472 5727 5790 6638
subst 6604 6605 6496 6635 6639
* 1130 6171
refl 6641
law 6642
subst 6603 1130 6496 6640 6643
subst 6301 6497 6305 6601 6644
subst 6301 6305 5426 6495 6645
subst 6170 6171 112 6299 6646
subst 6079 1130 127 6168 6647
refl 4538
law 6649
subst 6077 4538 5426 6648 6650
mp 6072 6076 6651
mp 5394 6071 6652
mp 4633 5387 6653
mp 4627 4279 6654
intro 6655
gen 6656
mp 4587 4622 6657
intro 6658
dne 6659
mp 4542 4279 6660
intro 6661
gen 6662
mp 4536 4537 6663
intro 6664
dne 6665
mp 4510 4279 6666
intro 6667
gen 6668
mp 4468 4506 6669
intro 6670
dne 6671
mp 4043 4279 6672
intro 6673
= 8 671
imp 6675 89
all 6676
imp 6677 89
= 1 112
+ 0 1032
= 442 6680
imp 6681 89
all 6682
imp 6683 89
+ 0 472
= 442 6685
imp 6684 6686
+ 6680 1
= 6688 51
imp 6689 89
all 6690
imp 6691 89
imp 6692 191
imp 6693 89
imp 6687 6694
imp 6695 89
imp 6696 4171
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 1470
imp 6702 89
imp 6703 89
imp 4084 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
+ 0 1232
= 442 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 6681
+ 6713 1
= 6719 51
imp 6720 89
all 6721
imp 6722 89
imp 6723 191
imp 6724 89
imp 6718 6725
imp 6726 89
= 7 1232
imp 6728 89
all 6729
imp 6730 89
imp 6731 1316
+ 1232 1
= 6733 5
imp 6734 89
all 6735
imp 6736 89
+ 1524 112
= 6738 127
= 169 4703
imp 6740 89
all 6741
imp 6742 89
imp 6743 410
all 6744
all 6745
s 3346
* 6747 5
s 6748
= 253 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 127
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
imp 6762 89
imp 6746 6763
imp 6764 89
imp 6765 89
imp 386 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 1388
imp 6775 89
imp 6776 89
imp 1662 6777
imp 6778 89
imp 6779 89
imp 6739 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6737 6794
imp 6795 89
imp 6732 6796
imp 6797 89
imp 6798 89
imp 6727 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 1752
imp 6805 89
imp 6806 89
imp 2103 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 191
spec 4008 112 4279
spec 6816 17 6817
+ 127 1232
= 442 6819
imp 6820 89
all 6821
imp 6822 89
+ 112 1032
= 442 6824
imp 6823 6825
+ 6819 1
= 6827 51
imp 6828 89
all 6829
imp 6830 89
imp 6831 191
imp 6832 89
imp 6826 6833
imp 6834 89
imp 6835 6799
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 5803
imp 6841 89
imp 6842 89
imp 2103 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
subst 6851 127 0 4279 4279
mp 6712 6818 6852
refl 17
law 6854
subst 6679 17 0 6853 6855
spec 97 59 4279
subst 6678 0 17 6856 6857
mp 4043 4279 6858
intro 6859
mp 4363 6674 6860
intro 6861
dne 6862
intro 6863
intro 6864
intro 6865
gen 6866
gen 6867
gen 6868
intro 6869
gen 6870
mp 4222 4362 6871
gen 6872
intro 6873
= 442 5727
imp 6875 89
all 6876
imp 6877 89
+ 51 254
= 442 6879
imp 6878 6880
+ 5727 1
= 6882 51
imp 6883 89
all 6884
imp 6885 89
imp 6886 191
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6890 2592
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 1752
imp 6896 89
imp 6897 89
imp 1818 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6880 89
all 6909
imp 6910 89
+ 51 127
= 442 6912
imp 6911 6913
+ 6879 1
= 6915 51
imp 6916 89
all 6917
imp 6918 89
imp 6919 191
imp 6920 89
imp 6914 6921
imp 6922 89
imp 6923 2531
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 1752
imp 6929 89
imp 6930 89
imp 1505 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
spec 2771 51 4279
spec 6942 5 6943
= 17 1
spec 49 1 4279
+ 0 2918
= 442 6947
imp 6948 89
all 6949
imp 6950 89
+ 0 3067
= 442 6952
imp 6951 6953
+ 6947 1
= 6955 51
imp 6956 89
all 6957
imp 6958 89
imp 6959 191
imp 6960 89
imp 6954 6961
imp 6962 89
imp 6963 3822
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 2599
imp 6969 89
imp 6970 89
imp 3064 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
+ 0 2920
= 442 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 6948
+ 6980 1
= 6986 51
imp 6987 89
all 6988
imp 6989 89
imp 6990 191
imp 6991 89
imp 6985 6992
imp 6993 89
= 7 2920
imp 6995 89
all 6996
imp 6997 89
imp 6998 1316
+ 2920 1
= 7000 5
imp 7001 89
all 7002
imp 7003 89
+ 2930 112
= 7005 127
+ 1048 51
= 169 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 410
all 7012
all 7013
s 3117
* 7015 5
s 7016
= 253 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 127
= 17 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
imp 7030 89
imp 7014 7031
imp 7032 89
imp 7033 89
imp 386 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 1388
imp 7043 89
imp 7044 89
imp 1662 7045
imp 7046 89
imp 7047 89
imp 7006 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7004 7062
imp 7063 89
imp 6999 7064
imp 7065 89
imp 7066 89
imp 6994 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 1470
imp 7073 89
imp 7074 89
imp 3674 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
= 442 5729
imp 7084 89
all 7085
imp 7086 89
imp 7087 6875
+ 5729 1
= 7089 51
imp 7090 89
all 7091
imp 7092 89
imp 7093 191
imp 7094 89
imp 7088 7095
imp 7096 89
imp 7097 2439
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 1752
imp 7103 89
imp 7104 89
imp 1259 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
= 17 48
imp 7113 7114
imp 7083 7115
+ 0 3078
= 442 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 6981
+ 7117 1
= 7123 51
imp 7124 89
all 7125
imp 7126 89
imp 7127 191
imp 7128 89
imp 7122 7129
imp 7130 89
= 7 3078
imp 7132 89
all 7133
imp 7134 89
imp 7135 1316
+ 3078 1
= 7137 5
imp 7138 89
all 7139
imp 7140 89
+ 2959 112
= 7142 127
+ 4391 51
= 169 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 410
all 7149
all 7150
s 3081
* 7152 5
s 7153
= 253 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 127
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
imp 7167 89
imp 7151 7168
imp 7169 89
imp 7170 89
imp 386 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 1388
imp 7180 89
imp 7181 89
imp 1662 7182
imp 7183 89
imp 7184 89
imp 7143 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7141 7199
imp 7200 89
imp 7136 7201
imp 7202 89
imp 7203 89
imp 7131 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 2599
imp 7210 89
imp 7211 89
imp 2995 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
+ 51 912
= 442 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 7084
+ 7221 1
= 7227 51
imp 7228 89
all 7229
imp 7230 89
imp 7231 191
imp 7232 89
imp 7226 7233
imp 7234 89
imp 7235 4450
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 1752
imp 7241 89
imp 7242 89
imp 1382 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
= 5 48
imp 7251 7252
imp 7220 7253
all 7254
imp 6906 7252
imp 6979 7256
all 7257
all 7258
spec 3877 0 4279
spec 7259 17 7260
spec 7255 5 7261
spec 7116 1 7262
+ 0 127
= 442 7264
imp 7265 89
all 7266
imp 7267 89
= 442 1627
imp 7268 7269
+ 7264 1
= 7271 51
imp 7272 89
all 7273
imp 7274 89
imp 7275 191
imp 7276 89
imp 7270 7277
imp 7278 89
imp 7279 2350
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 1470
imp 7285 89
imp 7286 89
imp 577 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
= 275 1
+ 51 17
= 1 2907
+ 1 112
= 113 7299
spec 15 17 4279
spec 7300 51 7301
refl 3021
law 7303
subst 7298 3021 7297 7302 7304
= 2907 1
+ 17 0
s 7307
+ 112 0
s 7309
= 7310 193
add0 17
law 7312
refl 7308
law 7314
subst 7311 7307 17 7313 7315
addS 17 0
law 7317
subst 7306 7308 168 7316 7318
subst 7298 3021 168 7319 7304
subst 7296 3021 7297 7302 7320
subst 7296 7297 3021 7305 7321
subst 7295 168 3021 7322 4279
mp 6979 7263 7323
mp 6906 7324 4279
subst 6945 48 0 6946 7325
mp 1316 4279 7326
intro 7327
gen 7328
mp 6908 6944 7329
intro 7330
dne 7331
intro 7332
gen 7333
gen 7334
mp 4009 6874 7335
intro 7336
s 2456
+ 7338 1
= 7339 254
imp 7340 89
all 7341
imp 7342 89
imp 7343 191
= 2476 2456
imp 7345 89
all 7346
imp 7347 89
= 2481 4364
= 169 5913
imp 7350 89
all 7351
imp 7352 89
imp 7353 410
all 7354
all 7355
s 4989
* 7357 5
s 7358
= 1056 7359
imp 7360 89
all 7361
imp 7362 89
* 1 7359
+ 7364 254
= 17 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
imp 7372 89
imp 7356 7373
imp 7374 89
imp 7375 89
imp 386 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 2623
imp 7385 89
imp 7386 89
imp 7349 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7348 7401
imp 7402 89
imp 7344 7403
imp 7404 89
imp 7405 1752
imp 7406 89
imp 7407 89
imp 1818 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
= 113 1769
imp 7417 89
all 7418
imp 7419 89
+ 17 112
= 7421 2202
imp 7420 7422
= 2205 112
imp 7424 89
all 7425
imp 7426 89
= 112 0
imp 7427 7428
imp 7429 89
imp 7423 7430
imp 7431 89
= 7339 3067
imp 7433 89
all 7434
imp 7435 89
imp 7436 191
= 3073 2456
imp 7438 89
all 7439
imp 7440 89
= 3079 4364
imp 7384 3155
imp 7443 89
imp 7444 89
imp 7442 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7441 7459
imp 7460 89
imp 7437 7461
imp 7462 89
imp 7463 2599
imp 7464 89
imp 7465 89
imp 3064 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
s 2367
+ 7475 1
= 7476 2918
imp 7477 89
all 7478
imp 7479 89
imp 7480 191
= 3680 2367
imp 7482 89
all 7483
imp 7484 89
= 3685 4671
+ 1048 1086
= 169 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 410
all 7492
all 7493
s 5200
* 7495 5
s 7496
= 1056 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 254
= 17 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
imp 7510 89
imp 7494 7511
imp 7512 89
imp 7513 89
imp 386 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 3713
imp 7523 89
imp 7524 89
imp 7486 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7485 7539
imp 7540 89
imp 7481 7541
imp 7542 89
imp 7543 1470
imp 7544 89
imp 7545 89
imp 3674 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
= 128 1992
imp 7555 89
all 7556
imp 7557 89
+ 112 127
= 7559 1769
imp 7558 7560
= 2270 127
imp 7562 89
all 7563
imp 7564 89
imp 7565 1038
imp 7566 89
imp 7561 7567
imp 7568 89
= 7476 471
imp 7570 89
all 7571
imp 7572 89
imp 7573 191
= 1040 2367
imp 7575 89
all 7576
imp 7577 89
= 1045 4671
imp 7522 1447
imp 7580 89
imp 7581 89
imp 7579 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7578 7596
imp 7597 89
imp 7574 7598
imp 7599 89
imp 7600 1752
imp 7601 89
imp 7602 89
imp 1259 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
* 127 1
= 17 7612
imp 7611 7613
imp 7569 7614
imp 7554 7615
s 2362
+ 7617 1
= 7618 2920
imp 7619 89
all 7620
imp 7621 89
imp 7622 191
= 7000 2362
imp 7624 89
all 7625
imp 7626 89
= 7005 4666
+ 4391 1048
= 169 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 410
all 7634
all 7635
s 5913
* 7637 5
s 7638
= 1056 7639
imp 7640 89
all 7641
imp 7642 89
* 1 7639
+ 7644 254
= 17 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7643 7650
imp 7651 89
imp 7652 89
imp 7636 7653
imp 7654 89
imp 7655 89
imp 386 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7042 1282
imp 7665 89
imp 7666 89
imp 7664 7667
imp 7668 89
imp 7669 89
imp 7628 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7627 7684
imp 7685 89
imp 7623 7686
imp 7687 89
imp 7688 5803
imp 7689 89
imp 7690 89
imp 2995 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
+ 127 5
= 7700 1992
imp 7348 7701
= 2462 254
imp 7703 89
all 7704
imp 7705 89
imp 7706 1316
imp 7707 89
imp 7702 7708
imp 7709 89
= 7618 508
imp 7711 89
all 7712
imp 7713 89
imp 7714 191
= 2384 2362
imp 7716 89
all 7717
imp 7718 89
= 2389 4666
imp 2414 1282
imp 7721 89
imp 7722 89
imp 7664 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7719 7740
imp 7741 89
imp 7715 7742
imp 7743 89
imp 7744 1752
imp 7745 89
imp 7746 89
imp 1382 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 2598
imp 7710 7756
imp 7699 7757
all 7758
= 253 2933
imp 7760 89
all 7761
imp 7762 89
+ 2938 127
= 17 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7763 7769
imp 7770 89
imp 7771 89
imp 2929 7772
imp 7773 89
imp 7774 89
imp 386 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
s 4364
+ 7784 1
= 7785 3078
imp 7786 89
all 7787
imp 7788 89
imp 7789 191
= 7137 4364
imp 7791 89
all 7792
imp 7793 89
= 7142 4989
+ 4916 4391
= 169 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 410
all 7801
all 7802
s 7487
* 7804 5
s 7805
= 1056 7806
imp 7807 89
all 7808
imp 7809 89
* 1 7806
+ 7811 254
= 17 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7810 7817
imp 7818 89
imp 7819 89
imp 7803 7820
imp 7821 89
imp 7822 89
imp 386 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7179 1282
imp 7832 89
imp 7833 89
imp 7831 7834
imp 7835 89
imp 7836 89
imp 7795 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7794 7851
imp 7852 89
imp 7790 7853
imp 7854 89
imp 7855 1470
imp 7856 89
imp 7857 89
imp 7783 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
= 774 2456
imp 7578 7867
= 2549 471
imp 7869 89
all 7870
imp 7871 89
imp 7872 1316
imp 7873 89
imp 7868 7874
imp 7875 89
= 7785 912
imp 7877 89
all 7878
imp 7879 89
imp 7880 191
= 4384 4364
imp 7882 89
all 7883
imp 7884 89
= 4389 4989
imp 4425 1282
imp 7887 89
imp 7888 89
imp 7831 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
imp 7894 89
all 7895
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
imp 7885 7906
imp 7907 89
imp 7881 7908
imp 7909 89
imp 7910 1752
imp 7911 89
imp 7912 89
imp 1575 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 1600
imp 7876 7922
imp 7866 7923
all 7924
all 7925
s 4671
+ 7927 1
= 7928 2918
imp 7929 89
all 7930
imp 7931 89
imp 7932 191
= 3680 4671
imp 7934 89
all 7935
imp 7936 89
= 3685 5200
+ 4695 4916
= 169 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 410
all 7944
all 7945
s 7629
* 7947 5
s 7948
= 1056 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 254
= 17 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
imp 7962 89
imp 7946 7963
imp 7964 89
imp 7965 89
imp 386 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 3713
imp 7975 89
imp 7976 89
imp 7938 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7937 7991
imp 7992 89
imp 7933 7993
imp 7994 89
imp 7995 1470
imp 7996 89
imp 7997 89
imp 3674 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
= 128 2362
imp 8007 89
all 8008
imp 8009 89
= 135 2367
imp 8010 8011
= 2370 127
imp 8013 89
all 8014
imp 8015 89
imp 8016 1316
imp 8017 89
imp 8012 8018
imp 8019 89
= 7928 471
imp 8021 89
all 8022
imp 8023 89
imp 8024 191
= 1040 4671
imp 8026 89
all 8027
imp 8028 89
= 1045 5200
imp 7974 1447
imp 8031 89
imp 8032 89
imp 8030 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8029 8047
imp 8048 89
imp 8025 8049
imp 8050 89
imp 8051 1752
imp 8052 89
imp 8053 89
imp 1259 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 1600
imp 8020 8063
imp 8006 8064
all 8065
all 8066
all 8067
spec 3769 2202 4279
spec 8068 17 8069
spec 7926 5 8070
spec 7759 112 8071
spec 7616 1 8072
+ 127 2907
= 442 8074
imp 8075 89
all 8076
imp 8077 89
+ 51 2202
+ 112 3021
= 8079 8080
imp 8078 8081
+ 8074 1
= 8083 51
imp 8084 89
all 8085
imp 8086 89
= 2202 0
imp 8087 8088
imp 8089 89
imp 8082 8090
imp 8091 89
+ 912 2920
= 442 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 3772
+ 8093 1
= 8099 51
imp 8100 89
all 8101
imp 8102 89
imp 8103 191
imp 8104 89
imp 8098 8105
imp 8106 89
imp 8107 7067
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 1470
imp 8113 89
imp 8114 89
imp 3674 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
+ 254 2904
= 442 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 8075
+ 8124 1
= 8130 51
imp 8131 89
all 8132
imp 8133 89
imp 8134 191
imp 8135 89
imp 8129 8136
imp 8137 89
= 414 2918
imp 8139 89
all 8140
imp 8141 89
imp 8142 191
= 3680 112
imp 8144 89
all 8145
imp 8146 89
= 3685 471
imp 1224 3713
imp 8149 89
imp 8150 89
imp 8148 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8147 8165
imp 8166 89
imp 8143 8167
imp 8168 89
imp 8169 1470
imp 8170 89
imp 8171 89
imp 3674 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8138 8180
imp 8123 8181
+ 945 3078
= 442 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 8094
+ 8183 1
= 8189 51
imp 8190 89
all 8191
imp 8192 89
imp 8193 191
imp 8194 89
imp 8188 8195
imp 8196 89
imp 8197 7204
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 2599
imp 8203 89
imp 8204 89
imp 2995 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 3777 89
all 8214
imp 8215 89
imp 8216 8125
+ 3776 1
= 8218 51
imp 8219 89
all 8220
imp 8221 89
imp 8222 191
imp 8223 89
imp 8217 8224
imp 8225 89
= 414 2920
imp 8227 89
all 8228
imp 8229 89
imp 8230 191
= 7000 112
imp 8232 89
all 8233
imp 8234 89
= 7005 471
imp 1224 7667
imp 8237 89
imp 8238 89
imp 8236 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8235 8253
imp 8254 89
imp 8231 8255
imp 8256 89
imp 8257 2599
imp 8258 89
imp 8259 89
imp 2995 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8226 8268
imp 8213 8269
all 8270
+ 1046 471
= 442 8272
imp 8273 89
all 8274
imp 8275 89
+ 945 254
= 442 8277
imp 8276 8278
+ 8272 1
= 8280 51
imp 8281 89
all 8282
imp 8283 89
imp 8284 191
imp 8285 89
imp 8279 8286
imp 8287 89
imp 8288 2592
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 2599
imp 8294 89
imp 8295 89
imp 1818 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
= 442 1515
imp 8305 89
all 8306
imp 8307 89
+ 471 17
= 442 8309
imp 8308 8310
+ 1515 1
= 8312 51
imp 8313 89
all 8314
imp 8315 89
imp 8316 191
imp 8317 89
imp 8311 8318
imp 8319 89
imp 8320 2655
imp 8304 8321
all 8322
all 8323
spec 2660 112 4279
spec 8324 3021 8325
spec 8271 5 8326
spec 8182 2202 8327
mp 3838 8328 4279
imp 8075 8138
= 8 8124
= 25 3776
imp 8332 89
all 8333
imp 8334 89
imp 8335 8331
= 8218 17
imp 8337 89
all 8338
imp 8339 89
imp 8340 191
imp 8341 89
imp 8336 8342
imp 8343 89
imp 8331 8344
all 8345
spec 3265 8080 4279
spec 8346 51 8347
spec 8330 2202 8348
+ 51 1769
= 8350 1
+ 51 7421
= 1 8074
= 8074 1
+ 112 7297
+ 51 112
+ 127 8356
= 8357 1
= 8350 442
+ 1 127
= 128 8360
spec 15 112 4279
spec 8361 17 8362
refl 8079
law 8364
subst 8359 2202 7421 8363 8365
+ 127 442
+ 51 128
= 8367 8368
+ 254 8
+ 5 2476
= 8370 8371
all 8372
spec 34 112 4279
spec 8373 51 8374
spec 8369 17 8375
subst 8358 8079 8352 8366 8376
= 8074 128
refl 8080
law 8379
subst 8378 3021 7297 7302 8380
subst 8354 8355 8352 8377 8381
subst 8353 8080 8352 8382 8380
subst 8351 8352 8080 8383 8366
mp 8081 8349 8384
mp 8092 8329 8385
mp 7474 8073 8386
imp 7558 7417
imp 7565 191
imp 8389 89
imp 8388 8390
imp 8391 89
imp 7417 8392
= 8 1992
= 25 2456
imp 8395 89
all 8396
imp 8397 89
imp 8398 8394
= 2462 17
imp 8400 89
all 8401
imp 8402 89
imp 8403 191
imp 8404 89
imp 8399 8405
imp 8406 89
imp 8394 8407
all 8408
spec 3265 2202 4279
spec 8409 17 8410
spec 8393 112 8411
= 1 1769
refl 2202
law 8414
subst 8413 2202 7421 8363 8415
mp 7422 8412 8416
mp 7432 8387 8417
+ 252 112
= 442 8419
imp 8420 89
all 8421
imp 8422 89
= 8079 1852
imp 8423 8424
+ 8419 1
= 8426 51
imp 8427 89
all 8428
imp 8429 89
imp 8430 8088
imp 8431 89
imp 8425 8432
imp 8433 89
+ 1232 508
= 442 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 3840
+ 8435 1
= 8441 51
imp 8442 89
all 8443
imp 8444 89
imp 8445 191
imp 8446 89
imp 8440 8447
imp 8448 89
imp 8449 2439
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 2599
imp 8455 89
imp 8456 89
imp 1259 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
+ 255 127
= 442 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 8420
+ 8466 1
= 8472 51
imp 8473 89
all 8474
imp 8475 89
imp 8476 191
imp 8477 89
imp 8471 8478
imp 8479 89
= 414 471
imp 8481 89
all 8482
imp 8483 89
imp 8484 191
= 1040 112
imp 8486 89
all 8487
imp 8488 89
= 1045 471
imp 1224 1447
imp 8491 89
imp 8492 89
imp 8490 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8489 8507
imp 8508 89
imp 8485 8509
imp 8510 89
imp 8511 2599
imp 8512 89
imp 8513 89
imp 1259 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8480 8522
imp 8465 8523
+ 1197 912
= 442 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 8436
+ 8525 1
= 8531 51
imp 8532 89
all 8533
imp 8534 89
imp 8535 191
imp 8536 89
imp 8530 8537
imp 8538 89
imp 8539 4450
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 2599
imp 8545 89
imp 8546 89
imp 1382 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 3845 89
all 8556
imp 8557 89
imp 8558 8467
+ 3844 1
= 8560 51
imp 8561 89
all 8562
imp 8563 89
imp 8564 191
imp 8565 89
imp 8559 8566
imp 8567 89
= 414 508
imp 8569 89
all 8570
imp 8571 89
imp 8572 191
= 2384 112
imp 8574 89
all 8575
imp 8576 89
= 2389 471
imp 1224 7723
imp 8579 89
imp 8580 89
imp 8578 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8577 8595
imp 8596 89
imp 8573 8597
imp 8598 89
imp 8599 2599
imp 8600 89
imp 8601 89
imp 1382 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8568 8610
imp 8555 8611
all 8612
+ 1331 471
= 442 8614
imp 8615 89
all 8616
imp 8617 89
+ 1197 254
= 442 8619
imp 8618 8620
+ 8614 1
= 8622 51
imp 8623 89
all 8624
imp 8625 89
imp 8626 191
imp 8627 89
imp 8621 8628
imp 8629 89
imp 8630 2592
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 2599
imp 8636 89
imp 8637 89
imp 1818 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
= 442 1888
imp 8647 89
all 8648
imp 8649 89
+ 472 17
= 442 8651
imp 8650 8652
+ 1888 1
= 8654 51
imp 8655 89
all 8656
imp 8657 89
imp 8658 191
imp 8659 89
imp 8653 8660
imp 8661 89
imp 8662 2655
imp 8646 8663
all 8664
all 8665
spec 2660 275 4279
spec 8666 17 8667
spec 8613 1 8668
spec 8524 2202 8669
mp 3871 8670 4279
imp 8420 8480
= 8 8466
= 25 3844
imp 8674 89
all 8675
imp 8676 89
imp 8677 8673
= 8560 17
imp 8679 89
all 8680
imp 8681 89
imp 8682 191
imp 8683 89
imp 8678 8684
imp 8685 89
imp 8673 8686
all 8687
spec 3265 1852 4279
spec 8688 51 8689
spec 8672 2202 8690
= 1 8419
= 8419 1
+ 8356 17
+ 6912 112
= 8695 1
+ 6912 1
= 8697 8368
+ 6627 1
+ 51 8
= 8699 8700
all 8701
spec 23 51 4279
spec 8702 112 8703
spec 8698 17 8704
subst 8696 8079 8352 8366 8705
= 8419 7299
= 252 1
spec 8361 51 8362
= 1 2904
= 2904 1
s 2667
= 8712 193
add0 112
law 8714
refl 7310
law 8716
subst 8713 7309 112 8715 8717
addS 112 0
law 8719
subst 8711 7310 275 8718 8720
refl 2907
law 8722
subst 8710 2907 275 8721 8723
subst 8708 2907 8356 8709 8724
refl 1852
law 8726
subst 8707 275 8356 8725 8727
subst 8693 8694 8352 8706 8728
subst 8692 1852 8352 8729 8727
subst 8351 8352 1852 8730 8366
mp 8424 8691 8731
mp 8434 8671 8732
mp 7416 8418 8733
intro 8734
intro 8735
gen 8736
gen 8737
gen 8738
gen 8739
mp 3878 7337 8740
intro 8741
= 414 1637
imp 8743 89
all 8744
imp 8745 89
+ 1642 112
= 17 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8746 8752
imp 8753 89
imp 8754 89
imp 1635 8755
imp 8756 89
imp 8757 89
imp 386 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
spec 1027 112 4279
= 112 69
imp 1468 89
all 8771
= 6733 17
imp 8773 89
all 8774
imp 8775 89
imp 8776 191
= 25 912
imp 8778 89
all 8779
imp 8780 89
= 1187 1189
= 1056 4400
imp 8783 89
all 8784
imp 8785 89
+ 4405 254
= 17 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8786 8792
imp 8793 89
imp 8794 89
imp 4398 8795
imp 8796 89
imp 8797 89
imp 386 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 1285
imp 8807 89
imp 8808 89
imp 8782 8809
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
imp 8820 89
all 8821
imp 8822 89
imp 8781 8823
imp 8824 89
imp 8777 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
spec 2196 254 4279
spec 8830 127 8831
= 127 671
= 6733 2920
imp 8834 89
all 8835
imp 8836 89
imp 8837 191
= 7000 912
imp 8839 89
all 8840
imp 8841 89
= 7005 1189
imp 8806 7667
imp 8844 89
imp 8845 89
imp 8843 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8842 8860
imp 8861 89
imp 8838 8862
imp 8863 89
imp 8864 89
all 8865
+ 1197 1
= 8867 17
imp 8868 89
all 8869
imp 8870 89
imp 8871 191
= 25 945
imp 8873 89
all 8874
imp 8875 89
= 1187 1094
= 169 4916
imp 8878 89
all 8879
imp 8880 89
imp 8881 410
all 8882
all 8883
* 4111 5
s 8885
= 1056 8886
imp 8887 89
all 8888
imp 8889 89
* 1 8886
+ 8891 254
= 17 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8890 8897
imp 8898 89
imp 8899 89
imp 8884 8900
imp 8901 89
imp 8902 89
imp 386 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 1285
imp 8912 89
imp 8913 89
imp 8877 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8876 8928
imp 8929 89
imp 8872 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
spec 2196 471 4279
spec 8935 3067 8936
= 254 4538
* 472 17
* 8939 1
* 1032 112
* 8941 5
= 8942 1
* 1 472
* 17 8944
* 5 1032
* 112 8946
= 8947 1
* 5 127
* 17 8949
* 254 1
* 17 254
* 112 8952
= 8951 8953
= 6733 508
imp 8955 89
all 8956
imp 8957 89
imp 8958 1316
= 2384 912
imp 8960 89
all 8961
imp 8962 89
= 2389 1189
imp 8806 2417
imp 8965 89
imp 8966 89
imp 8964 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8963 8981
imp 8982 89
imp 8959 8983
imp 8984 89
= 4794 945
imp 8986 89
all 8987
imp 8988 89
imp 8989 191
= 5597 1046
imp 8991 89
all 8992
imp 8993 89
+ 1094 112
= 8995 1057
= 1056 4705
imp 8997 89
all 8998
imp 8999 89
+ 4710 254
= 17 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 9000 9006
imp 9007 89
imp 9008 89
imp 4702 9009
imp 9010 89
imp 9011 89
imp 386 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
= 253 8886
imp 9021 89
all 9022
imp 9023 89
+ 8891 127
= 17 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9024 9030
imp 9031 89
imp 9032 89
imp 8884 9033
imp 9034 89
imp 9035 89
imp 386 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 1282
imp 9045 89
imp 9046 89
imp 9020 9047
imp 9048 89
imp 9049 89
imp 8996 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 8994 9064
imp 9065 89
imp 8990 9066
imp 9067 89
imp 9068 5803
imp 9069 89
imp 9070 89
imp 2506 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
= 4900 1046
imp 9080 89
all 9081
imp 9082 89
imp 9083 191
= 4688 1189
imp 9085 89
all 9086
imp 9087 89
= 4693 1086
= 1056 5024
imp 9090 89
all 9091
imp 9092 89
+ 5029 254
= 17 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9093 9099
imp 9100 89
imp 9101 89
imp 5022 9102
imp 9103 89
imp 9104 89
imp 386 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 4730 1282
imp 9114 89
imp 9115 89
imp 9113 9116
imp 9117 89
imp 9118 89
imp 9089 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9088 9133
imp 9134 89
imp 9084 9135
imp 9136 89
imp 9137 5850
imp 9138 89
imp 9139 89
imp 1122 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
= 3188 1333
imp 9149 89
all 9150
imp 9151 89
+ 1338 471
= 17 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9152 9158
imp 9159 89
imp 9160 89
imp 1330 9161
imp 9162 89
imp 9163 89
imp 386 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
= 8867 912
imp 9173 89
all 9174
imp 9175 89
imp 9176 191
= 4384 945
imp 9178 89
all 9179
imp 9180 89
= 4389 1094
imp 8911 7889
imp 9183 89
imp 9184 89
imp 9182 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9181 9199
imp 9200 89
imp 9177 9201
imp 9202 89
= 127 615
imp 9203 9204
imp 9172 9205
imp 9148 9206
= 5115 1189
imp 9208 89
all 9209
imp 9210 89
imp 9211 191
= 5009 1094
imp 9213 89
all 9214
imp 9215 89
= 5014 1048
= 1056 5235
imp 9218 89
all 9219
imp 9220 89
+ 5240 254
= 17 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9221 9227
imp 9228 89
imp 9229 89
imp 5233 9230
imp 9231 89
imp 9232 89
imp 386 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 5049 1282
imp 9242 89
imp 9243 89
imp 9241 9244
imp 9245 89
imp 9246 89
imp 9217 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9216 9261
imp 9262 89
imp 9212 9263
imp 9264 89
imp 9265 4868
imp 9266 89
imp 9267 89
imp 2414 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9068 5802
imp 2506 9277
imp 9276 9278
all 9279
+ 1058 1
= 9281 1094
imp 9282 89
all 9283
imp 9284 89
imp 9285 191
= 5220 1057
imp 9287 89
all 9288
imp 9289 89
= 5225 4391
= 1056 5949
imp 9292 89
all 9293
imp 9294 89
+ 5954 254
= 17 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 9295 9301
imp 9302 89
imp 9303 89
imp 5947 9304
imp 9305 89
imp 9306 89
imp 386 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 5260 1282
imp 9316 89
imp 9317 89
imp 9315 9318
imp 9319 89
imp 9320 89
imp 9291 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9290 9335
imp 9336 89
imp 9286 9337
imp 9338 89
imp 9339 1470
imp 9340 89
imp 9341 89
imp 4425 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9137 1600
imp 1122 9351
imp 9350 9352
all 9353
all 9354
+ 3346 1
= 9356 471
imp 9357 89
all 9358
imp 9359 89
imp 9360 191
= 1040 1086
imp 9362 89
all 9363
imp 9364 89
= 1045 4916
v n22
= 169 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 410
all 9372
all 9373
* 5123 5
s 9375
= 1056 9376
imp 9377 89
all 9378
imp 9379 89
* 1 9376
+ 9381 254
= 17 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9380 9387
imp 9388 89
imp 9389 89
imp 9374 9390
imp 9391 89
imp 9392 89
imp 386 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 1447
imp 9402 89
imp 9403 89
imp 9366 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9365 9418
imp 9419 89
imp 9361 9420
imp 9421 89
imp 9422 1470
imp 9423 89
imp 9424 89
imp 1259 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
= 5115 127
imp 9434 89
all 9435
imp 9436 89
imp 9437 191
= 128 1094
imp 9439 89
all 9440
imp 9441 89
= 1515 1048
imp 9241 1578
imp 9444 89
imp 9445 89
imp 9443 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9442 9460
imp 9461 89
imp 9438 9462
imp 9463 89
imp 9464 1600
imp 1505 9465
imp 9433 9466
all 9467
all 9468
all 9469
spec 1607 508 4279
spec 9470 471 9471
spec 9355 112 9472
spec 9280 17 9473
spec 9207 5 9474
mp 9079 9475 4279
mp 1224 9476 4279
mp 8985 9477 4279
subst 6172 112 69 9478 6298
* 254 671
= 9480 1
* 17 127
* 5 9482
= 1 8953
= 8953 1
* 6310 127
* 17 112
* 9487 1
* 17 615
= 9488 9489
spec 6393 17 6394
spec 9490 127 9491
* 69 127
* 671 254
* 1 254
= 9494 9495
= 615 3523
spec 66 17 4279
spec 9497 5 9498
refl 9493
law 9500
subst 9496 69 6310 9499 9501
= 1 9494
* 671 1
* 112 70
= 9504 9505
* 127 5
* 9507 1
* 127 59
= 9508 9509
all 9510
spec 86 17 4279
spec 9511 5 9512
spec 9506 127 9513
subst 9503 9493 8950 9514 9501
subst 9485 9493 9486 9502 9515
subst 9485 9486 9483 9492 9516
refl 8950
law 9518
subst 9484 8950 9483 9517 9519
* 127 6310
* 254 9487
= 9522 1
* 5 146
* 254 112
* 17 9525
= 9526 70
= 8951 9495
spec 66 127 4279
spec 9528 17 9529
refl 9524
law 9531
subst 9527 146 9482 9530 9532
* 8949 17
* 8952 1
* 17 8951
= 9535 9536
spec 6393 127 6394
spec 9537 17 9538
* 9507 17
* 254 17
* 9541 112
= 9542 3523
spec 9528 5 9529
refl 9540
law 9545
subst 9543 9507 8949 9544 9546
= 1 9542
* 9541 1
* 254 70
= 9549 9550
* 6397 1
* 471 59
= 9552 9553
all 9554
spec 86 127 4279
spec 9555 5 9556
spec 9551 17 9557
subst 9548 9540 9521 9558 9546
subst 9523 9540 9534 9547 9559
subst 9523 9534 9524 9539 9560
subst 9523 9524 9483 9533 9561
= 9480 8951
* 127 69
refl 9564
law 9565
subst 9563 69 6310 9499 9566
subst 9481 9521 9483 9562 9567
subst 9481 9483 8950 9520 9568
subst 8954 69 112 9479 9569
subst 6077 4538 8950 9570 6650
= 8947 615
+ 471 127
= 9573 508
imp 8963 9574
= 4384 508
imp 9576 89
all 9577
imp 9578 89
imp 9579 1038
imp 9580 89
imp 9575 9581
imp 9582 89
= 6733 1032
imp 9584 89
all 9585
imp 9586 89
imp 9587 191
= 1033 912
imp 9589 89
all 9590
imp 9591 89
= 4109 1189
imp 4146 1282
imp 9594 89
imp 9595 89
imp 8806 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
imp 9601 89
all 9602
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
imp 9592 9613
imp 9614 89
imp 9588 9615
imp 9616 89
imp 9176 2283
imp 4425 2291
imp 9619 89
imp 9620 89
imp 8911 9621
imp 9622 89
imp 9623 89
imp 9182 9624
imp 9625 89
imp 9626 89
all 9627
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
imp 9181 9638
imp 9639 89
imp 9618 9640
imp 9641 89
= 8867 1232
imp 9643 89
all 9644
imp 9645 89
imp 9646 1316
= 6733 945
imp 9648 89
all 9649
imp 9650 89
= 6738 1094
imp 8911 6777
imp 9653 89
imp 9654 89
imp 9652 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9651 9669
imp 9670 89
imp 9647 9671
imp 9672 89
imp 9181 8960
= 5597 912
imp 9675 89
all 9676
imp 9677 89
imp 9678 191
imp 9679 89
imp 9674 9680
imp 9681 89
= 8946 70
imp 9682 9683
imp 9673 9684
imp 9642 9685
imp 8989 7428
= 6575 17
imp 9688 89
imp 1156 9689
imp 9690 89
imp 9691 89
imp 9044 9692
imp 9693 89
imp 9694 89
imp 9020 9695
imp 9696 89
imp 9697 89
imp 8996 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 8994 9712
imp 9713 89
imp 9687 9714
imp 9715 89
= 4794 1197
imp 9717 89
all 9718
imp 9719 89
imp 9720 1316
= 8867 1046
imp 9722 89
all 9723
imp 9724 89
+ 1095 112
= 9726 1057
= 169 4917
imp 9728 89
all 9729
imp 9730 89
imp 9731 410
all 9732
all 9733
s 4111
* 9735 5
s 9736
= 253 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 127
= 17 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
imp 9750 89
imp 9734 9751
imp 9752 89
imp 9753 89
imp 386 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 1388
imp 9763 89
imp 9764 89
imp 9020 9765
imp 9766 89
imp 9767 89
imp 9727 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9725 9782
imp 9783 89
imp 9721 9784
imp 9785 89
imp 8994 9178
= 4688 945
imp 9788 89
all 9789
imp 9790 89
imp 9791 191
imp 9792 89
imp 9787 9793
imp 9794 89
* 5 1232
= 9796 615
imp 9795 9797
imp 9786 9798
imp 9716 9799
all 9800
imp 9083 2283
imp 4730 2291
imp 9803 89
imp 9804 89
imp 9113 9805
imp 9806 89
imp 9807 89
imp 9089 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9088 9822
imp 9823 89
imp 9802 9824
imp 9825 89
= 4900 1331
imp 9827 89
all 9828
imp 9829 89
imp 9830 1316
= 4794 1189
imp 9832 89
all 9833
imp 9834 89
= 4799 1086
imp 9113 4839
imp 9837 89
imp 9838 89
imp 9836 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9835 9853
imp 9854 89
imp 9831 9855
imp 9856 89
imp 9088 8991
= 5009 1046
imp 9859 89
all 9860
imp 9861 89
imp 9862 191
imp 9863 89
imp 9858 9864
imp 9865 89
* 5 1197
= 9867 70
imp 9866 9868
imp 9857 9869
imp 9826 9870
all 9871
all 9872
imp 9437 2283
imp 9241 2294
imp 9875 89
imp 9876 89
imp 9443 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9442 9891
imp 9892 89
imp 9874 9893
imp 9894 89
= 5115 252
imp 9896 89
all 9897
imp 9898 89
imp 9899 1316
= 253 1094
imp 9901 89
all 9902
imp 9903 89
= 1888 1048
imp 9241 3599
imp 9906 89
imp 9907 89
imp 9905 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9904 9922
imp 9923 89
imp 9900 9924
imp 9925 89
= 113 1189
imp 9442 9927
= 5220 127
imp 9929 89
all 9930
imp 9931 89
imp 9932 191
imp 9933 89
imp 9928 9934
imp 9935 89
imp 9936 3631
imp 9926 9937
imp 9895 9938
all 9939
all 9940
all 9941
spec 3638 508 4279
spec 9942 471 9943
spec 9873 5 9944
spec 9801 1 9945
spec 9686 127 9946
mp 8985 9947 4279
= 8867 5
imp 9949 89
all 9950
imp 9951 89
imp 9952 1316
= 8 945
imp 9954 89
all 9955
imp 9956 89
= 1769 1094
imp 1818 1388
imp 9959 89
imp 9960 89
imp 8911 9961
imp 9962 89
imp 9963 89
imp 9958 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9957 9978
imp 9979 89
imp 9953 9980
imp 9981 89
= 1 1032
refl 472
law 9984
subst 9983 472 5727 5790 9985
subst 5775 5727 472 9986 5773
subst 9982 2918 472 9987 4279
mp 9617 9948 9988
mp 9583 9989 4279
refl 8945
law 9991
subst 9572 8944 8949 9990 9992
subst 8948 8950 4538 9571 9993
* 17 471
* 1 9995
+ 6347 9996
= 1 8947
+ 1 6422
* 17 9999
+ 5 2804
* 112 10001
= 10002 1
* 17 6422
+ 70 10004
* 112 2804
+ 148 10006
= 10007 1
+ 6347 10004
+ 3566 10006
+ 3566 1
= 10010 10011
= 10006 1
* 6347 471
* 3566 1
* 5 615
= 10015 10016
spec 85 17 6340
spec 10017 471 10018
* 70 471
* 148 508
= 10021 6171
spec 9497 1 9498
refl 10020
law 10024
subst 10022 70 6347 10023 10025
= 1 10021
spec 9511 1 9512
spec 6392 471 10028
subst 10027 10020 10004 10029 10025
subst 10013 10020 10014 10026 10030
subst 10013 10014 9996 10019 10031
refl 10009
law 10033
subst 10012 10004 9996 10032 10034
+ 1 10006
= 10007 10036
refl 10005
law 10038
subst 10037 70 6347 10023 10039
subst 10008 10009 9997 10035 10040
* 112 8
+ 148 615
= 10042 10043
* 127 8
+ 9507 7612
= 10045 10046
all 10047
spec 74 17 4279
spec 10048 1 10049
spec 10044 6422 10050
subst 10003 10005 9997 10041 10051
= 8946 1
* 1 5727
* 5 5729
= 10055 1
+ 52 6422
* 5 51
+ 10058 2804
+ 1 2804
= 10059 10060
spec 53 1 4279
refl 10057
law 10063
subst 10061 52 1 10062 10064
* 5 442
+ 10058 59
= 10066 10067
spec 74 1 4279
spec 73 51 10069
spec 10068 471 10070
subst 10056 10057 9999 10065 10071
= 8946 59
refl 8944
law 10074
subst 10073 472 5727 5790 10075
subst 10053 10054 9999 10072 10076
subst 9572 8944 9999 10077 9992
subst 8948 10000 9997 10052 10078
subst 9998 8945 9997 10079 9992
+ 17 9995
* 10081 1
* 112 508
+ 112 10083
* 10084 5
= 10085 1
* 9995 1
+ 70 10087
* 10083 5
+ 148 10089
= 10090 1
+ 6347 10087
+ 3566 10089
= 10093 10011
= 10089 1
* 17 6429
* 112 6327
= 10097 615
refl 10096
law 10099
subst 10098 6429 6422 6434 10100
* 10083 1
* 112 6343
= 10102 10103
spec 9511 471 9512
spec 10104 1 10105
subst 10095 10096 10004 10101 10106
subst 10095 10004 9996 10032 10107
refl 10092
law 10109
subst 10094 10087 9996 10108 10110
+ 1 10089
= 10090 10112
refl 10088
law 10114
subst 10113 70 6347 10023 10115
subst 10091 10092 9997 10111 10116
* 10084 1
+ 615 10102
= 10118 10119
* 7700 1
+ 7612 59
= 10121 10122
all 10123
spec 80 17 4279
spec 10124 9995 10125
spec 10120 1 10126
subst 10086 10088 9997 10117 10127
= 8942 64
= 8941 1
* 5727 17
* 5729 112
= 10132 1
* 471 17
+ 5670 10134
* 51 112
* 508 112
+ 10136 10137
= 10138 1
+ 17 10134
+ 112 10137
= 10141 113
spec 6402 17 6403
refl 10140
law 10144
subst 10142 10134 9995 10143 10145
+ 1 10137
= 10138 10147
spec 56 17 4279
refl 10135
law 10150
subst 10148 5670 17 10149 10151
subst 10139 10140 10081 10146 10152
spec 6626 17 6633
subst 10133 10135 10081 10153 10154
= 8941 3523
refl 8939
law 10157
subst 10156 472 5727 5790 10158
subst 10130 10131 10081 10155 10159
refl 8940
law 10161
subst 10129 8939 10081 10160 10162
subst 8943 10082 9997 10128 10163
subst 8943 9997 8945 10080 10164
subst 8943 8945 4538 9994 10165
* 1197 254
s 10167
+ 10168 1
= 10169 2970
imp 10170 89
all 10171
imp 10172 89
+ 2975 10167
= 17 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10173 10179
imp 10180 89
imp 10181 89
imp 2966 10182
imp 10183 89
imp 10184 89
imp 386 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
= 4794 2967
imp 10194 89
all 10195
imp 10196 89
imp 10197 191
+ 2967 1
= 10199 1046
imp 10200 89
all 10201
imp 10202 89
+ 2922 112
= 10204 1057
+ 4916 51
= 169 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 410
all 10211
all 10212
s 7007
* 10214 5
s 10215
= 253 10216
imp 10217 89
all 10218
imp 10219 89
* 1 10216
+ 10221 127
= 17 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10220 10227
imp 10228 89
imp 10229 89
imp 10213 10230
imp 10231 89
imp 10232 89
imp 386 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 1282
imp 10242 89
imp 10243 89
imp 9020 10244
imp 10245 89
imp 10246 89
imp 10205 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10203 10261
imp 10262 89
imp 10198 10263
imp 10264 89
imp 10265 4868
imp 10266 89
imp 10267 89
imp 3152 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
= 4900 2930
imp 10277 89
all 10278
imp 10279 89
imp 10280 191
+ 2930 1
= 10282 1189
imp 10283 89
all 10284
imp 10285 89
+ 3117 112
= 10287 1086
+ 4695 51
= 169 10289
imp 10290 89
all 10291
imp 10292 89
imp 10293 410
all 10294
all 10295
s 7144
* 10297 5
s 10298
= 253 10299
imp 10300 89
all 10301
imp 10302 89
* 1 10299
+ 10304 127
= 17 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10303 10310
imp 10311 89
imp 10312 89
imp 10296 10313
imp 10314 89
imp 10315 89
imp 386 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 1282
imp 10325 89
imp 10326 89
imp 9113 10327
imp 10328 89
imp 10329 89
imp 10288 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10286 10344
imp 10345 89
imp 10281 10346
imp 10347 89
imp 10348 4977
imp 10349 89
imp 10350 89
imp 3710 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
* 1331 471
s 10360
+ 10361 1
= 10362 2933
imp 10363 89
all 10364
imp 10365 89
+ 2938 10360
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10366 10372
imp 10373 89
imp 10374 89
imp 2929 10375
imp 10376 89
imp 10377 89
imp 386 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
= 8867 3078
imp 10387 89
all 10388
imp 10389 89
imp 10390 191
= 7137 945
imp 10392 89
all 10393
imp 10394 89
= 7142 1094
imp 8911 7834
imp 10397 89
imp 10398 89
imp 10396 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10395 10413
imp 10414 89
imp 10391 10415
imp 10416 89
* 8941 1
= 471 10418
imp 10417 10419
imp 10386 10420
imp 10359 10421
= 5115 2959
imp 10423 89
all 10424
imp 10425 89
imp 10426 191
+ 2959 1
= 10428 1094
imp 10429 89
all 10430
imp 10431 89
+ 3081 112
= 10433 1048
+ 4907 51
= 169 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 410
all 10440
all 10441
s 10206
* 10443 5
s 10444
= 253 10445
imp 10446 89
all 10447
imp 10448 89
* 1 10445
+ 10450 127
= 17 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10449 10456
imp 10457 89
imp 10458 89
imp 10442 10459
imp 10460 89
imp 10461 89
imp 386 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 1282
imp 10471 89
imp 10472 89
imp 9241 10473
imp 10474 89
imp 10475 89
imp 10434 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10432 10490
imp 10491 89
imp 10427 10492
imp 10493 89
= 945 59
imp 10495 89
imp 10494 10496
imp 10497 89
imp 10498 89
imp 7042 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10265 4867
imp 3152 10508
imp 10507 10509
all 10510
= 9281 2922
imp 10512 89
all 10513
imp 10514 89
imp 10515 191
+ 2922 1
= 10517 1057
imp 10518 89
all 10519
imp 10520 89
+ 7007 112
= 10522 4391
+ 5122 51
= 169 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 410
all 10529
all 10530
s 10289
* 10532 5
s 10533
= 253 10534
imp 10535 89
all 10536
imp 10537 89
* 1 10534
+ 10539 127
= 17 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10538 10545
imp 10546 89
imp 10547 89
imp 10531 10548
imp 10549 89
imp 10550 89
imp 386 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 1282
imp 10560 89
imp 10561 89
imp 9315 10562
imp 10563 89
imp 10564 89
imp 10523 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10521 10579
imp 10580 89
imp 10516 10581
imp 10582 89
imp 10583 1470
imp 10584 89
imp 10585 89
imp 7179 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10348 1600
imp 3710 10595
imp 10594 10596
all 10597
all 10598
spec 9470 2918 9471
spec 10599 254 10600
spec 10511 8939 10601
spec 10422 1 10602
mp 10276 10603 4279
imp 810 410
all 10605
all 10606
s 2895
= 10362 10608
imp 10609 89
all 10610
imp 10611 89
* 1 10608
+ 10613 10360
= 17 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10612 10619
imp 10620 89
imp 10621 89
imp 10607 10622
imp 10623 89
imp 10624 89
imp 386 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
subst 5774 2918 5727 5773 5788
subst 5769 5727 2918 10634 5790
imp 1330 5830
imp 10636 89
imp 10637 89
imp 386 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
* 1331 112
s 10647
+ 10648 1
= 10649 1899
imp 10650 89
all 10651
imp 10652 89
+ 1904 10647
= 17 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10653 10659
imp 10660 89
imp 10661 89
imp 1896 10662
imp 10663 89
imp 10664 89
imp 386 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10646 10673
spec 1023 471 4279
spec 10674 17 10675
mp 1224 10676 4279
subst 10633 472 2918 10635 10677
mp 10193 10604 10678
mp 8864 10679 4279
subst 4662 8940 4538 10166 10680
mp 8938 4279 10681
intro 10682
gen 10683
mp 8866 8937 10684
intro 10685
dne 10686
mp 8833 4279 10687
intro 10688
gen 10689
mp 8772 8832 10690
intro 10691
dne 10692
mp 8770 4279 10693
intro 10694
gen 10695
mp 8768 8769 10696
intro 10697
dne 10698
intro 10699
intro 10700
intro 10701
gen 10702
gen 10703
gen 10704
gen 10705
gen 10706
mp 3770 8742 10707
intro 10708
imp 1509 89
* 17 275
+ 3630 10711
+ 70 10711
= 10712 10713
* 17 252
+ 10715 1
+ 148 1
= 10716 10717
= 10715 148
imp 10718 10719
* 112 255
+ 10721 1
= 10722 8
= 10721 5
imp 10723 10724
all 10725
spec 40 3630 4279
spec 10726 70 10727
spec 10720 10711 10728
* 112 252
+ 10715 10730
= 10731 1
* 18 275
* 2202 252
= 10734 1
* 252 17
* 193 112
+ 148 10730
= 10737 10738
= 1 7700
mp 3621 4279 4279
intro 10741
intro 10742
mp 3628 4279 10743
intro 10744
dne 10745
imp 3343 89
= 8 471
imp 10748 89
all 10749
imp 10750 89
imp 10747 10751
spec 585 127 4279
spec 10752 112 10753
mp 10710 10754 4279
mp 1514 10746 10755
refl 113
law 10757
subst 10740 113 127 10756 10758
subst 6080 127 113 10759 6167
s 7700
* 10761 112
= 10762 1
+ 17 9487
+ 6347 10764
= 1 10738
= 10738 1
+ 6347 10711
+ 3566 10730
= 10769 10011
= 10730 1
* 17 8356
* 112 6912
= 10773 1
* 17 51
+ 10775 9487
* 112 51
* 112 127
+ 10777 10778
+ 1 10778
= 10779 10780
spec 53 17 4279
refl 10776
law 10783
subst 10781 10775 17 10782 10784
* 112 442
+ 10777 615
= 10786 10787
spec 10048 51 10049
spec 10788 112 10789
subst 10774 10776 10764 10785 10790
= 10730 615
refl 10711
law 10793
subst 10792 275 8356 8725 10794
subst 10771 10772 10764 10791 10795
refl 10768
law 10797
subst 10770 10711 10764 10796 10798
+ 1 10730
= 10738 10800
refl 10713
law 10802
subst 10801 70 6347 10023 10803
subst 10767 10768 10765 10799 10804
subst 10766 10713 10765 10805 10803
+ 51 7299
* 10807 17
+ 5 127
+ 51 10809
* 10810 112
= 10811 1
+ 6347 9487
+ 17 10813
+ 112 10011
+ 3566 113
= 10815 10816
+ 127 8
+ 5 128
= 10818 10819
all 10820
spec 34 17 4279
spec 10821 6347 10822
spec 10817 9487 10823
* 7299 17
+ 5670 10825
* 10809 112
+ 10136 10827
= 10828 1
+ 17 10825
+ 112 10827
= 10831 113
= 10827 1
+ 6347 671
+ 3566 4538
= 10835 10011
= 7612 6078
spec 66 112 4279
spec 10837 17 10838
refl 10834
law 10840
subst 10836 671 9487 10839 10841
* 10809 1
+ 59 7612
= 10843 10844
spec 80 1 4279
spec 79 112 10846
spec 10845 17 10847
subst 10833 10834 10813 10842 10848
refl 10830
law 10850
subst 10832 10825 10813 10849 10851
+ 1 10827
= 10828 10853
refl 10826
law 10855
subst 10854 5670 17 10149 10856
subst 10829 10830 10814 10852 10857
* 10810 1
+ 55 10843
= 10859 10860
spec 6631 7299 6632
spec 10861 17 10862
subst 10812 10826 10814 10858 10863
subst 10812 10814 10765 10824 10864
= 10762 3523
s 113
= 10761 1
+ 7299 51
+ 10809 51
= 10870 1
+ 1 8356
+ 5 442
= 10873 8700
spec 34 1 4279
spec 33 51 10875
spec 10874 112 10876
+ 1 2907
+ 5 2904
= 10879 8
refl 10878
law 10881
subst 10880 2907 8356 8709 10882
+ 10809 1
= 10884 10819
spec 23 1 4279
spec 22 112 10886
spec 10885 51 10887
subst 10871 10878 10872 10883 10888
subst 10871 10872 10807 10877 10889
s 7299
= 1 10870
+ 7299 0
s 10893
+ 10809 0
s 10895
= 10896 193
add0 7299
law 10898
refl 10894
law 10900
subst 10897 10893 7299 10899 10901
addS 7299 0
law 10903
subst 10871 10894 10891 10902 10904
refl 10869
law 10906
subst 10892 10869 10891 10905 10907
= 10761 193
spec 8361 1 8362
refl 10867
law 10911
subst 10909 113 7299 10910 10912
subst 10868 10891 10869 10908 10913
subst 10868 10869 10807 10890 10914
* 10867 17
refl 10916
law 10917
subst 10866 10867 10807 10915 10918
subst 10763 10808 10765 10865 10919
subst 10763 10765 10713 10806 10920
subst 10739 113 127 10760 10921
* 255 112
= 1 10923
= 18 0
imp 1954 10925
* 59 2456
= 10927 17
imp 10928 89
imp 1156 10929
imp 10930 89
imp 10931 89
imp 1924 10932
imp 10933 89
imp 10934 89
imp 1991 10935
imp 10936 89
imp 10937 89
imp 1956 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 259 10952
imp 10953 89
imp 10926 10954
imp 10955 89
imp 3192 7428
imp 2506 9692
imp 10958 89
imp 10959 89
imp 3222 10960
imp 10961 89
imp 10962 89
imp 3198 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 3197 10977
imp 10978 89
imp 10957 10979
imp 10980 89
+ 3886 1
= 10982 255
imp 10983 89
all 10984
imp 10985 89
imp 10986 191
= 1056 472
imp 10988 89
all 10989
imp 10990 89
= 3940 1197
= 1056 3356
imp 10993 89
all 10994
imp 10995 89
+ 3361 254
= 17 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10996 11002
imp 11003 89
imp 11004 89
imp 3353 11005
imp 11006 89
imp 11007 89
imp 386 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 3965 1282
imp 11017 89
imp 11018 89
imp 11016 11019
imp 11020 89
imp 11021 89
imp 10992 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 10991 11036
imp 11037 89
imp 10987 11038
imp 11039 89
* 1 252
= 10923 11041
imp 11040 11042
imp 10981 11043
imp 1037 1316
imp 1085 2570
imp 11046 89
imp 11047 89
imp 1047 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 1044 11062
imp 11063 89
imp 11045 11064
imp 11065 89
+ 3290 1
= 11067 472
imp 11068 89
all 11069
imp 11070 89
imp 11071 191
= 3188 1032
imp 11073 89
all 11074
imp 11075 89
= 3344 1331
= 1056 4121
imp 11078 89
all 11079
imp 11080 89
+ 4126 254
= 17 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11081 11087
imp 11088 89
imp 11089 89
imp 4118 11090
imp 11091 89
imp 11092 89
imp 386 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 3381 1282
imp 11102 89
imp 11103 89
imp 11101 11104
imp 11105 89
imp 11106 89
imp 11077 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11076 11121
imp 11122 89
imp 11072 11123
imp 11124 89
* 1 255
= 1130 11126
imp 11125 11127
imp 11066 11128
all 11129
= 6733 112
imp 11131 89
all 11132
imp 11133 89
imp 11134 1316
= 113 912
imp 11136 89
all 11137
imp 11138 89
= 1322 1189
imp 8806 1391
imp 11141 89
imp 11142 89
imp 11140 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11139 11157
imp 11158 89
imp 11135 11159
imp 11160 89
+ 4057 1
= 11162 275
imp 11163 89
all 11164
imp 11165 89
imp 11166 191
= 414 1232
imp 11168 89
all 11169
imp 11170 89
= 2067 1524
= 1056 6749
imp 11173 89
all 11174
imp 11175 89
+ 6754 254
= 17 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11176 11182
imp 11183 89
imp 11184 89
imp 6746 11185
imp 11186 89
imp 11187 89
imp 386 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 2106
imp 11197 89
imp 11198 89
imp 11172 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11171 11213
imp 11214 89
imp 11167 11215
imp 11216 89
= 1636 2896
imp 11217 11218
imp 11161 11219
all 11220
all 11221
spec 2902 127 4279
spec 11222 112 11223
spec 11130 17 11224
spec 11044 18 11225
mp 3595 11226 4279
= 3188 255
imp 11228 89
all 11229
imp 11230 89
imp 11231 191
= 1056 471
imp 11233 89
all 11234
imp 11235 89
= 3940 945
imp 3222 11019
imp 11238 89
imp 11239 89
imp 11237 11240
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
imp 11236 11254
imp 11255 89
imp 11232 11256
imp 11257 89
= 113 0
imp 10986 11259
+ 508 127
* 59 11261
= 11262 17
imp 11263 89
imp 1156 11264
imp 11265 89
imp 11266 89
imp 3965 11267
imp 11268 89
imp 11269 89
imp 11016 11270
imp 11271 89
imp 11272 89
imp 10992 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 10991 11287
imp 11288 89
imp 11260 11289
imp 11290 89
imp 11258 11291
imp 10981 11292
= 1033 472
imp 11294 89
all 11295
imp 11296 89
imp 11297 191
= 3188 508
imp 11299 89
all 11300
imp 11301 89
= 3344 1046
imp 1085 11104
imp 11304 89
imp 11305 89
imp 11303 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11302 11320
imp 11321 89
imp 11298 11322
imp 11323 89
imp 11071 216
imp 3381 1998
imp 11326 89
imp 11327 89
imp 11101 11328
imp 11329 89
imp 11330 89
imp 11077 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11076 11345
imp 11346 89
imp 11325 11347
imp 11348 89
imp 11324 11349
imp 11066 11350
all 11351
= 6733 275
imp 11353 89
all 11354
imp 11355 89
imp 11356 191
= 414 912
imp 11358 89
all 11359
imp 11360 89
= 2067 1189
imp 8806 2106
imp 11363 89
imp 11364 89
imp 11362 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11361 11379
imp 11380 89
imp 11357 11381
imp 11382 89
imp 11166 216
imp 11196 2165
imp 11385 89
imp 11386 89
imp 11172 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11171 11401
imp 11402 89
imp 11384 11403
imp 11404 89
imp 11383 11405
imp 11161 11406
all 11407
all 11408
spec 2191 127 4279
spec 11409 112 11410
spec 11352 17 11411
spec 11293 5 11412
mp 3595 11413 4279
mp 3620 11414 4279
mp 10956 11227 11415
refl 10736
law 11417
subst 10924 10736 10733 11416 11418
subst 10735 10736 10713 10922 11419
+ 3566 10764
+ 5 11421
= 1 10734
+ 5 17
* 11424 8356
* 7421 6912
= 11426 1
+ 5 3566
+ 11428 10764
+ 17 9482
+ 11430 1
+ 9482 1
+ 17 11432
= 11431 11433
+ 112 8
= 159 11435
all 11436
spec 23 5 4279
spec 11437 3566 11438
spec 11434 10764 11439
* 5 8356
+ 11441 10772
* 17 6912
+ 11443 10773
= 11444 1
+ 11428 10772
+ 11430 10773
= 11447 11431
refl 11446
law 11449
subst 11448 10772 10764 10791 11450
+ 1 10773
= 11444 11452
= 11443 1
+ 10058 3566
+ 10775 9482
+ 1 9482
= 11456 11457
spec 53 5 4279
refl 11455
law 11460
subst 11458 10058 5 11459 11461
* 17 442
+ 10775 70
= 11463 11464
all 10044
spec 74 5 4279
spec 11466 51 11467
spec 11465 112 11468
subst 11454 11455 11428 11462 11469
refl 11442
law 11471
subst 11453 11441 11428 11470 11472
subst 11445 11446 11429 11451 11473
* 7421 1
+ 70 615
= 11475 11476
spec 6596 17 6597
spec 11477 8356 11478
subst 11427 11442 11429 11474 11479
subst 11427 11429 11422 11440 11480
* 11424 275
* 7421 252
= 11483 11475
refl 11482
law 11485
subst 11484 275 8356 8725 11486
= 10734 11041
spec 7300 5 7301
refl 10733
law 11490
subst 11488 18 11424 11489 11491
subst 10735 11482 11425 11487 11492
subst 10735 11425 11422 11481 11493
subst 11423 10733 11422 11494 11491
+ 11428 10711
+ 11430 10730
= 11497 11431
refl 11496
law 11499
subst 11498 10711 10764 10796 11500
= 10731 10800
= 10715 1
= 10715 70
refl 3630
law 11505
subst 11504 275 8356 8725 11506
subst 11503 11441 11428 11470 11507
refl 10712
law 11509
subst 11502 3630 11428 11508 11510
subst 10732 11496 11429 11501 11511
subst 10732 11429 11422 11440 11512
subst 10732 11422 10733 11495 11513
subst 10732 10733 10713 11420 11514
mp 10714 10729 11515
mp 3631 4279 11516
intro 11517
= 10715 64
imp 3243 191
imp 3192 11520
= 1033 17
imp 11522 89
all 11523
imp 11524 89
imp 11525 191
= 25 508
imp 11527 89
all 11528
imp 11529 89
= 1187 1046
imp 1085 1285
imp 11532 89
imp 11533 89
imp 11531 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11530 11548
imp 11549 89
imp 11526 11550
imp 11551 89
imp 11552 191
imp 11525 11553
all 11554
spec 1310 127 4279
spec 11555 112 11556
spec 11521 17 11557
mp 1509 11558 4279
mp 3595 11559 4279
subst 6679 17 0 11560 6855
* 0 5
= 11041 11562
imp 11258 191
imp 11231 11564
spec 11555 275 11556
spec 11565 5 11566
= 128 252
imp 11568 89
all 11569
imp 11570 89
imp 2480 3343
imp 3192 11572
imp 108 4108
imp 11525 11574
all 11575
spec 125 252 4279
spec 11576 112 11577
spec 11573 275 11578
mp 1509 11579 4279
spec 102 112 4279
mp 11571 11580 11581
mp 1882 11567 11582
mp 3620 11583 4279
subst 4284 5 0 11584 4288
* 0 252
= 11586 1
= 1 11562
refl 48
law 11589
subst 11588 48 0 6946 11590
* 0 8356
spec 49 8356 4279
= 11586 48
* 0 275
refl 11595
law 11596
subst 11594 275 8356 8725 11597
subst 11587 11592 0 11593 11598
subst 11587 0 48 11591 11599
subst 11563 0 5 11585 11600
subst 11519 0 17 11561 11601
mp 3631 4279 11602
intro 11603
mp 10710 11518 11604
intro 11605
dne 11606
intro 11607
intro 11608
intro 11609
gen 11610
gen 11611
gen 11612
gen 11613
gen 11614
mp 3639 10709 11615
intro 11616
* 127 471
s 11618
+ 11619 1
= 11620 3450
imp 11621 89
all 11622
imp 11623 89
+ 3455 11618
= 17 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 11624 11630
imp 11631 89
imp 11632 89
imp 3554 11633
imp 11634 89
imp 11635 89
imp 386 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 4190 3902
imp 11645 89
imp 11646 89
imp 386 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 4214 104
imp 11655 11656
s 6285
+ 11658 1
= 11659 396
imp 11660 89
all 11661
imp 11662 89
+ 401 6285
= 127 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 11663 11669
imp 11670 89
imp 321 11671
imp 3286 11672
all 11673
all 11674
imp 11675 3306
imp 11676 89
imp 11677 89
imp 386 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
= 414 3292
imp 11687 89
all 11688
imp 11689 89
+ 3297 112
= 17 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11690 11696
imp 11697 89
imp 11698 89
imp 11675 11699
imp 11700 89
imp 11701 89
imp 386 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 104
imp 11686 11711
all 11712
* 5 1189
s 11714
+ 11715 1
= 11716 396
imp 11717 89
all 11718
imp 11719 89
+ 401 11714
= 127 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11720 11726
imp 11727 89
imp 321 11728
imp 512 11729
all 11730
all 11731
imp 11732 566
imp 11733 89
imp 11734 89
imp 386 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11732 531
imp 11744 89
imp 11745 89
imp 386 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 104
imp 11743 11755
all 11756
all 11757
spec 3550 112 4279
spec 11758 168 11759
spec 11713 1 11760
spec 11657 3566 11761
mp 3565 11762 4279
s 10083
+ 11764 1
= 11765 3888
imp 11766 89
all 11767
imp 11768 89
+ 3893 10083
= 17 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11769 11775
imp 11776 89
imp 11777 89
imp 4190 11778
imp 11779 89
imp 11780 89
imp 386 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 4039 11789
imp 905 11672
all 11791
all 11792
imp 11793 983
imp 11794 89
imp 11795 89
imp 386 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 476 11672
all 11805
all 11806
* 112 912
s 11808
+ 11809 1
= 11810 482
imp 11811 89
all 11812
imp 11813 89
+ 487 11808
= 17 11815
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
imp 11814 11820
imp 11821 89
imp 11822 89
imp 11807 11823
imp 11824 89
imp 11825 89
imp 386 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11804 11834
all 11835
spec 2866 112 4279
spec 11836 17 11837
spec 11790 5 11838
mp 3545 11839 4279
mp 11644 11763 11840
intro 11841
intro 11842
gen 11843
gen 11844
gen 11845
gen 11846
mp 3573 11617 11847
intro 11848
= 253 3450
imp 11850 89
all 11851
imp 11852 89
+ 3455 127
= 17 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11853 11859
imp 11860 89
imp 11861 89
imp 3554 11862
imp 11863 89
imp 11864 89
imp 386 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 3565 104
imp 11873 11874
all 11875
all 11876
imp 3549 11877
all 11878
imp 390 2819
all 11880
all 11881
imp 11882 1675
imp 11883 89
imp 11884 89
imp 386 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11882 427
imp 11894 89
imp 11895 89
imp 386 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 104
imp 11893 11905
all 11906
all 11907
ind 3549
imp 4269 439
spec 2755 17 4279
spec 11910 1 11911
mp 11904 11912 4279
subst 4291 1 51 11913 4311
spec 11910 5 11911
mp 11893 11915 4279
subst 6945 51 1 11914 11916
intro 11917
intro 11918
gen 11919
gen 11920
mp 11908 11909 11921
= 17 6078
imp 11923 89
imp 4039 11924
imp 11925 89
imp 11926 89
all 11927
imp 1632 11672
all 11929
all 11930
imp 11931 8755
imp 11932 89
imp 11933 89
imp 386 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
= 5 9495
imp 11943 89
imp 11942 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 4214 11949
imp 11807 496
imp 11951 89
imp 11952 89
imp 386 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
= 5 6422
imp 11962 89
imp 11754 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11961 11968
all 11969
spec 3533 112 4279
spec 11970 17 11971
spec 11950 5 11972
mp 11873 11973 4279
= 17 9495
imp 11975 89
imp 11942 11976
imp 11977 89
imp 11978 89
all 11979
imp 1228 11729
all 11981
all 11982
imp 11983 4523
imp 11984 89
imp 11985 89
imp 386 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 11963
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11710 11999
imp 476 11729
all 12001
all 12002
imp 12003 496
imp 12004 89
imp 12005 89
imp 386 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 512 4558
all 12015
all 12016
imp 12017 531
imp 12018 89
imp 12019 89
imp 386 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
= 5 6171
imp 12029 89
imp 12028 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12014 12035
all 12036
spec 3533 127 4279
spec 12037 112 12038
spec 12000 5 12039
mp 11655 12040 4279
= 112 17
= 127 1
= 9995 1
mp 11975 4279 4279
intro 12045
intro 12046
mp 11977 4279 12047
intro 12048
dne 12049
subst 6679 17 9495 12050 6855
= 9995 6422
imp 11931 1807
imp 12053 89
imp 12054 89
imp 386 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 11983 1783
imp 12064 89
imp 12065 89
imp 386 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 11994 6945
imp 12074 12075
imp 4561 1371
imp 12077 89
imp 12078 89
imp 386 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 4585 104
imp 12087 12088
all 12089
spec 12090 5 4279
spec 12076 1 12091
= 112 2773
imp 12093 89
imp 12063 12094
mp 12063 4279 4279
intro 12096
intro 12097
mp 12095 4279 12098
intro 12099
dne 12100
mp 12063 12092 12101
mp 11942 4279 4279
intro 12103
intro 12104
mp 11977 4279 12105
intro 12106
dne 12107
mp 11942 12102 12108
refl 2773
law 12110
subst 12052 5 1 12109 12111
subst 12044 9495 17 12051 12112
mp 12093 4279 4279
intro 12114
intro 12115
mp 12095 4279 12116
intro 12117
dne 12118
subst 12043 2773 17 12113 12119
mp 12042 4279 12120
intro 12121
gen 12122
mp 11980 12041 12123
intro 12124
dne 12125
mp 37 4279 12126
intro 12127
gen 12128
mp 11928 11974 12129
intro 12130
dne 12131
intro 12132
intro 12133
gen 12134
gen 12135
intro 12136
gen 12137
mp 11879 11922 12138
gen 12139
mp 3551 11849 12140
intro 12141
imp 11928 89
= 112 9495
imp 12144 89
imp 11942 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
* 255 17
s 12151
= 7 12152
imp 12153 89
all 12154
imp 12155 89
* 1 12152
+ 12157 5
= 112 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12156 12163
imp 12164 89
imp 12165 89
all 12166
= 254 314
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 312 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
all 12177
spec 469 5 4279
spec 12178 1 12179
spec 467 112 12180
= 127 6422
imp 12182 89
imp 11994 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
spec 12186 1 4279
= 127 379
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 377 12194
imp 12195 89
= 471 314
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 312 12201
imp 12202 89
= 471 4017
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 4016 12208
imp 12209 89
imp 12203 12210
imp 1126 12211
all 12212
all 12213
= 169 1131
imp 12215 89
all 12216
imp 12217 89
+ 1136 17
= 127 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12218 12224
imp 12225 89
imp 12226 89
imp 12214 12227
imp 12228 89
imp 12229 89
imp 12196 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
spec 11940 17 4279
s 5670
= 371 12237
imp 12238 89
all 12239
imp 12240 89
* 1 12237
+ 12242 51
= 112 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12241 12248
imp 12249 89
* 394 127
s 12251
= 3495 12252
imp 12253 89
all 12254
imp 12255 89
* 1 12252
+ 12257 3493
= 254 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12256 12263
imp 12264 89
imp 969 12265
imp 512 12266
all 12267
all 12268
imp 12269 12166
imp 12270 89
imp 12271 89
imp 12250 12272
imp 12273 89
spec 12233 5 4279
mp 12250 4279 4279
= 7 698
imp 12277 89
all 12278
imp 12279 89
* 1 698
+ 12281 5
= 471 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12280 12287
imp 12288 89
s 275
* 12290 254
s 12291
= 4012 12292
imp 12293 89
all 12294
imp 12295 89
* 1 12292
+ 12297 4010
= 471 12298
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12296 12303
imp 12304 89
imp 12289 12305
imp 11171 12306
* 394 471
s 12308
= 11659 12309
imp 12310 89
all 12311
imp 12312 89
* 1 12309
+ 12314 6285
= 508 12315
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 12313 12320
imp 12321 89
imp 825 12322
imp 3286 12323
all 12324
spec 12325 5 4279
spec 12307 1 12326
= 2384 1032
imp 12328 89
all 12329
imp 12330 89
= 414 5
imp 12332 89
all 12333
imp 12334 89
imp 4388 12335
imp 11361 12336
= 253 17
imp 12338 89
all 12339
imp 12340 89
= 253 5
imp 12342 89
all 12343
imp 12344 89
imp 108 12345
imp 12341 12346
all 12347
spec 125 6 4279
spec 12348 471 12349
spec 12337 472 12350
mp 512 12351 4279
spec 102 471 4279
mp 12331 12352 12353
mp 3445 12327 12354
mp 969 12355 4279
intro 12356
intro 12357
gen 12358
gen 12359
mp 12269 4279 12360
mp 12165 12361 4279
intro 12362
mp 12271 12276 12363
intro 12364
mp 12274 12275 12365
intro 12366
mp 12235 12236 12367
intro 12368
mp 11942 4279 12369
* 1949 17
s 12371
= 2726 12372
imp 12373 89
all 12374
imp 12375 89
* 1 12372
+ 12377 2724
= 112 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 12376 12383
imp 12384 89
= 253 12372
imp 12386 89
all 12387
imp 12388 89
+ 12377 127
= 112 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12389 12395
imp 12396 89
* 3886 112
s 12398
= 1056 12399
imp 12400 89
all 12401
imp 12402 89
* 1 12399
+ 12404 254
= 127 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12403 12410
imp 12411 89
= 7 12399
imp 12413 89
all 12414
imp 12415 89
+ 12404 5
= 127 12417
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
imp 12416 12422
imp 12423 89
imp 12424 12043
imp 12412 12425
* 3290 127
s 12427
= 169 12428
imp 12429 89
all 12430
imp 12431 89
* 1 12428
+ 12433 17
= 254 12434
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 12432 12439
imp 12440 89
= 7 12428
imp 12442 89
all 12443
imp 12444 89
+ 12433 5
= 254 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12445 12451
imp 12452 89
imp 12453 104
imp 12441 12454
all 12455
= 169 698
imp 12457 89
all 12458
imp 12459 89
+ 12281 17
= 471 12461
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12460 12466
imp 12467 89
imp 12289 104
imp 12468 12469
all 12470
all 12471
= 508 343
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 341 12477
imp 12478 89
= 508 355
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 354 12484
imp 12485 89
imp 12486 104
imp 12479 12487
all 12488
all 12489
all 12490
spec 368 17 4279
spec 12491 5 12492
spec 12472 252 12493
spec 12456 112 12494
spec 12426 9495 12495
mp 12397 12496 4279
= 1056 255
imp 12498 89
all 12499
imp 12500 89
= 3188 472
imp 12502 89
all 12503
imp 12504 89
* 472 112
s 12506
= 7 12507
imp 12508 89
all 12509
imp 12510 89
* 1 12507
+ 12512 5
= 127 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12511 12518
imp 12519 89
= 2806 12399
imp 12521 89
all 12522
imp 12523 89
+ 12404 2804
= 127 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12524 12530
imp 12531 89
imp 12520 12532
imp 12505 12533
imp 3445 12266
all 12535
spec 12536 127 4279
spec 12534 1 12537
spec 92 252 4279
mp 12501 12538 12539
mp 12165 12540 4279
mp 12385 12497 12541
mp 12144 12370 12542
intro 12543
mp 12147 12189 12544
intro 12545
mp 12188 4279 12546
intro 12547
gen 12548
mp 12167 12181 12549
intro 12550
dne 12551
intro 12552
mp 495 4279 4279
intro 12554
intro 12555
mp 3482 4279 12556
intro 12557
dne 12558
mp 495 12553 12559
intro 12560
mp 2836 4279 4279
intro 12562
intro 12563
mp 3482 4279 12564
intro 12565
dne 12566
mp 2836 12561 12567
intro 12568
mp 3483 4279 4279
intro 12570
intro 12571
mp 3485 4279 12572
intro 12573
dne 12574
mp 3483 12569 12575
intro 12576
mp 386 4279 4279
intro 12578
intro 12579
mp 3485 4279 12580
intro 12581
dne 12582
mp 386 12577 12583
intro 12584
mp 3486 12585 4279
mp 12150 4279 12586
intro 12587
gen 12588
mp 3488 4279 12589
intro 12590
dne 12591
mp 12143 4279 12592
intro 12593
gen 12594
mp 3491 4279 12595
intro 12596
dne 12597
intro 12598
gen 12599
gen 12600
gen 12601
mp 3534 12142 12602
intro 12603
* 255 127
s 12605
+ 12606 1
= 12607 3450
imp 12608 89
all 12609
imp 12610 89
+ 3455 12605
= 17 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12611 12617
imp 12618 89
imp 12619 89
imp 3448 12620
imp 12621 89
imp 12622 89
imp 386 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 3885 4203
imp 12632 89
imp 12633 89
imp 386 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 104
imp 3913 12643
imp 3289 11699
imp 12645 89
imp 12646 89
imp 386 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 104
imp 3317 12656
all 12657
spec 581 168 4279
spec 12658 1 12659
spec 12644 391 12660
mp 3475 12661 4279
+ 12507 1
= 12663 3888
imp 12664 89
all 12665
imp 12666 89
+ 3893 12506
= 17 12668
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
imp 12667 12673
imp 12674 89
imp 12675 89
imp 3885 12676
imp 12677 89
imp 12678 89
imp 386 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 1156 12687
spec 1023 17 4279
spec 12688 5 12689
mp 577 12690 4279
mp 12631 12662 12691
intro 12692
intro 12693
gen 12694
gen 12695
gen 12696
mp 3481 12604 12697
intro 12698
imp 8088 89
= 1769 193
imp 12701 89
all 12702
spec 198 2202 4279
mp 12700 12704 4279
* 1769 5
= 17 12706
+ 1 51
* 12708 5
* 1992 17
= 1 12710
+ 5 51
* 12712 17
= 6347 12713
= 1 1992
refl 1769
law 12716
subst 12715 1769 193 4279 12717
* 6 17
= 12719 1
+ 64 5
= 1 12713
= 12713 1
* 442 5
* 6627 17
= 12725 1
+ 5 64
= 25 42
spec 15 5 4279
spec 12728 64 12729
+ 372 64
+ 5670 6310
+ 1 6310
= 12732 12733
refl 12731
law 12735
subst 12734 372 5 6619 12736
spec 6631 1 6632
spec 6630 5 12738
subst 12726 12731 12727 12737 12739
subst 12726 12727 12721 12730 12740
= 12713 6347
spec 15 1 4279
spec 14 51 12743
refl 12709
law 12745
subst 12742 12708 442 12744 12746
subst 12723 12724 12721 12741 12747
subst 12722 12709 12721 12748 12746
= 12719 6347
= 6 1
= 1 12712
= 12712 1
+ 1 0
s 12754
+ 5 0
s 12756
= 12757 193
add0 1
law 12759
refl 12755
law 12761
subst 12758 12754 1 12760 12762
addS 1 0
law 12764
subst 12753 12755 193 12763 12765
refl 12708
law 12767
subst 12752 12708 193 12766 12768
subst 12751 12708 442 12744 12769
* 193 5
refl 12771
law 12772
subst 12750 193 442 12770 12773
subst 12720 12724 12721 12741 12774
subst 12720 12721 12709 12749 12775
subst 12714 193 1769 12718 12776
refl 12706
law 12778
subst 12711 12706 12709 12777 12779
s 2907
+ 12781 1
= 12782 2918
imp 12783 89
all 12784
imp 12785 89
imp 12786 191
= 3680 2907
imp 12788 89
all 12789
imp 12790 89
= 3685 2918
= 1056 2970
imp 12793 89
all 12794
imp 12795 89
+ 2975 254
= 17 12797
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
imp 12796 12802
imp 12803 89
imp 12804 89
imp 2966 12805
imp 12806 89
imp 12807 89
imp 386 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 3713
imp 12817 89
imp 12818 89
imp 12792 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12791 12833
imp 12834 89
imp 12787 12835
imp 12836 89
imp 12837 1470
imp 12838 89
imp 12839 89
imp 3674 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
= 2906 2920
imp 12849 89
all 12850
imp 12851 89
imp 12852 191
= 7000 2904
imp 12854 89
all 12855
imp 12856 89
= 7005 2920
imp 2958 7667
imp 12859 89
imp 12860 89
imp 12858 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12857 12875
imp 12876 89
imp 12853 12877
imp 12878 89
imp 12879 5803
imp 12880 89
imp 12881 89
imp 2995 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
= 253 508
imp 12891 89
all 12892
imp 12893 89
imp 12894 191
= 2384 127
imp 12896 89
all 12897
imp 12898 89
= 2389 508
imp 1358 7723
imp 12901 89
imp 12902 89
imp 12900 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12899 12917
imp 12918 89
imp 12895 12919
imp 12920 89
imp 12921 1752
imp 12922 89
imp 12923 89
imp 1382 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
* 12712 1
= 112 12933
imp 12932 12934
imp 12890 12935
s 3067
+ 12937 1
= 12938 3078
imp 12939 89
all 12940
imp 12941 89
imp 12942 191
= 7137 3067
imp 12944 89
all 12945
imp 12946 89
= 7142 3078
= 1056 3127
imp 12949 89
all 12950
imp 12951 89
+ 3132 254
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12952 12958
imp 12959 89
imp 12960 89
imp 3124 12961
imp 12962 89
imp 12963 89
imp 386 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 7834
imp 12973 89
imp 12974 89
imp 12948 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12947 12989
imp 12990 89
imp 12943 12991
imp 12992 89
imp 12993 2599
imp 12994 89
imp 12995 89
imp 7783 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
= 1056 912
imp 13005 89
all 13006
imp 13007 89
imp 13008 191
= 4384 254
imp 13010 89
all 13011
imp 13012 89
= 4389 912
imp 1551 7889
imp 13015 89
imp 13016 89
imp 13014 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13013 13031
imp 13032 89
imp 13009 13033
imp 13034 89
imp 13035 1752
imp 13036 89
imp 13037 89
imp 1575 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
* 3021 1
= 5 13047
imp 13046 13048
imp 13004 13049
all 13050
spec 3261 1 4279
spec 3260 112 13052
spec 13051 17 13053
spec 12936 5 13054
imp 8257 5803
imp 13056 89
imp 13057 89
imp 2995 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
subst 12752 12708 442 12744 12768
subst 12751 442 12708 13067 12770
subst 12752 193 1769 12718 13068
= 7618 112
imp 13070 89
all 13071
imp 13072 89
imp 13073 191
= 113 2362
imp 13075 89
all 13076
imp 13077 89
= 1322 4666
imp 7664 1416
imp 13080 89
imp 13081 89
imp 13079 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13078 13096
imp 13097 89
imp 13074 13098
imp 13099 89
imp 13100 5803
imp 13101 89
imp 13102 89
imp 577 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
subst 8710 2907 8356 8709 8723
subst 8708 8356 2907 13112 8725
+ 254 252
= 442 13114
imp 13115 89
all 13116
imp 13117 89
+ 127 275
= 8350 13119
imp 13118 13120
+ 13114 1
= 13122 51
imp 13123 89
all 13124
imp 13125 89
= 1769 0
imp 13126 13127
imp 13128 89
imp 13121 13129
imp 13130 89
+ 945 1232
= 442 13132
imp 13133 89
all 13134
imp 13135 89
imp 13136 4086
+ 13132 1
= 13138 51
imp 13139 89
all 13140
imp 13141 89
imp 13142 191
imp 13143 89
imp 13137 13144
imp 13145 89
imp 13146 6799
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 13151 5803
imp 13152 89
imp 13153 89
imp 2103 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 3324 89
all 13163
imp 13164 89
imp 13165 13115
+ 3323 1
= 13167 51
imp 13168 89
all 13169
imp 13170 89
imp 13171 191
imp 13172 89
imp 13166 13173
imp 13174 89
= 414 1032
imp 13176 89
all 13177
imp 13178 89
imp 13179 191
= 1033 112
imp 13181 89
all 13182
imp 13183 89
= 4109 471
imp 1224 9596
imp 13186 89
imp 13187 89
imp 13185 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13184 13202
imp 13203 89
imp 13180 13204
imp 13205 89
imp 13206 5803
imp 13207 89
imp 13208 89
imp 2103 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13175 13217
imp 13162 13218
imp 4778 89
all 13220
imp 13221 89
imp 13222 13133
+ 4777 1
= 13224 51
imp 13225 89
all 13226
imp 13227 89
imp 13228 191
imp 13229 89
imp 13223 13230
imp 13231 89
= 7 1197
imp 13233 89
all 13234
imp 13235 89
imp 13236 1316
= 9726 127
imp 1662 9765
imp 13239 89
imp 13240 89
imp 13238 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 9952 13255
imp 13256 89
imp 13237 13257
imp 13258 89
imp 13259 89
imp 13232 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 2599
imp 13266 89
imp 13267 89
imp 1924 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 11171 191
= 6738 471
imp 6774 1282
imp 13279 89
imp 13280 89
imp 1224 13281
imp 13282 89
imp 13283 89
imp 13278 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 11134 13298
imp 13299 89
imp 13277 13300
imp 13301 89
imp 13302 2599
imp 13303 89
imp 13304 89
imp 1924 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 3334 13313
imp 13276 13314
all 13315
+ 1189 471
= 442 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 4470
+ 13317 1
= 13323 51
imp 13324 89
all 13325
imp 13326 89
imp 13327 191
imp 13328 89
imp 13322 13329
imp 13330 89
imp 13331 2592
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 2599
imp 13337 89
imp 13338 89
imp 1818 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
= 442 2481
imp 13348 89
all 13349
imp 13350 89
+ 508 17
= 442 13352
imp 13351 13353
+ 2481 1
= 13355 51
imp 13356 89
all 13357
imp 13358 89
imp 13359 191
imp 13360 89
imp 13354 13361
imp 13362 89
imp 13363 2655
imp 13347 13364
all 13365
all 13366
spec 2660 127 4279
spec 13367 275 13368
spec 13316 17 13369
spec 13219 1769 13370
mp 4187 13371 4279
imp 13115 13175
= 8 3323
= 25 3318
imp 13375 89
all 13376
imp 13377 89
imp 13378 13374
= 3326 17
imp 13380 89
all 13381
imp 13382 89
imp 13383 191
imp 13384 89
imp 13379 13385
imp 13386 89
imp 13374 13387
all 13388
spec 3265 13119 4279
spec 13389 51 13390
spec 13373 1769 13391
+ 51 1992
= 13393 1
+ 51 7559
= 1 13114
= 13114 1
+ 254 6912
= 13398 1
= 13393 442
+ 1 254
= 2476 13401
spec 15 127 4279
spec 13402 112 13403
refl 8350
law 13405
subst 13400 1769 7559 13404 13406
+ 254 442
+ 51 2476
= 13408 13409
+ 471 8
+ 5 1040
= 13411 13412
all 13413
spec 34 127 4279
spec 13414 51 13415
spec 13410 112 13416
subst 13399 8350 13395 13407 13417
= 13114 2476
refl 13119
law 13420
subst 13419 275 8356 8725 13421
subst 13397 8357 13395 13418 13422
subst 13396 13119 13395 13423 13421
subst 13394 13395 13119 13424 13407
mp 13120 13392 13425
mp 13131 13372 13426
subst 13111 275 2907 13113 13427
subst 13066 1769 12708 13069 13428
mp 12848 13055 13429
imp 2444 2599
imp 13431 89
imp 13432 89
imp 1259 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 4455 1470
imp 13442 89
imp 13443 89
imp 1382 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 8599 1470
imp 13453 89
imp 13454 89
imp 1382 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 2470 13463
imp 13452 13464
imp 4672 89
all 13466
imp 13467 89
imp 13468 4365
= 5445 51
imp 13470 89
all 13471
imp 13472 89
imp 13473 191
imp 13474 89
imp 13469 13475
imp 13476 89
= 7 945
imp 13478 89
all 13479
imp 13480 89
imp 13481 1316
= 5597 5
imp 13483 89
all 13484
imp 13485 89
= 8995 127
imp 9044 1388
imp 13488 89
imp 13489 89
imp 1662 13490
imp 13491 89
imp 13492 89
imp 13487 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13486 13507
imp 13508 89
imp 13482 13509
imp 13510 89
imp 13511 89
imp 13477 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 13517 2599
imp 13518 89
imp 13519 89
imp 1575 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 11361 191
= 4384 112
imp 13530 89
all 13531
imp 13532 89
= 4389 471
imp 1224 7889
imp 13535 89
imp 13536 89
imp 13534 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13533 13551
imp 13552 89
imp 13529 13553
imp 13554 89
imp 13555 2599
imp 13556 89
imp 13557 89
imp 1575 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 2557 13566
imp 13528 13567
all 13568
spec 13367 112 13368
spec 13569 5 13570
spec 13465 1 13571
mp 13441 13572 4279
imp 2265 2470
= 8 2456
= 25 2367
imp 13576 89
all 13577
imp 13578 89
imp 13579 13575
= 2549 17
imp 13581 89
all 13582
imp 13583 89
imp 13584 191
imp 13585 89
imp 13580 13586
imp 13587 89
imp 13575 13588
all 13589
spec 3265 1769 4279
spec 13590 51 13591
spec 13574 1 13592
= 6627 1
subst 12715 1769 12708 13069 12717
subst 13594 12708 1769 13595 13067
mp 2198 13593 13596
mp 2278 13573 13597
mp 8522 13430 13598
subst 4277 12709 12706 12780 13599
mp 12707 4279 13600
intro 13601
gen 13602
mp 12703 12705 13603
intro 13604
dne 13605
mp 3435 4279 13606
intro 13607
= 1 12706
= 64 0
subst 8413 2202 0 4279 8415
subst 13610 0 2202 13611 6946
refl 3434
law 13613
subst 13609 3434 0 13612 13614
= 7339 255
imp 13616 89
all 13617
imp 13618 89
imp 13619 191
= 1056 2456
imp 13621 89
all 13622
imp 13623 89
= 3940 4364
imp 7384 11019
imp 13626 89
imp 13627 89
imp 13625 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13624 13642
imp 13643 89
imp 13620 13644
imp 13645 89
imp 13646 2599
imp 13647 89
imp 13648 89
imp 3317 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
s 1769
+ 13658 1
= 13659 275
imp 13660 89
all 13661
imp 13662 89
s 1992
+ 13664 1
= 13665 252
imp 13666 89
all 13667
imp 13668 89
= 7476 472
imp 13670 89
all 13671
imp 13672 89
imp 13673 191
= 3188 2367
imp 13675 89
all 13676
imp 13677 89
= 3344 4671
imp 7522 11104
imp 13680 89
imp 13681 89
imp 13679 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 13678 13696
imp 13697 89
imp 13674 13698
imp 13699 89
imp 13700 1752
imp 13701 89
imp 13702 89
imp 4084 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 191
imp 13669 13712
= 7339 17
imp 13714 89
all 13715
imp 13716 89
= 7618 127
imp 13718 89
all 13719
imp 13720 89
imp 13721 191
= 1515 4666
imp 7664 1578
imp 13724 89
imp 13725 89
imp 13723 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 8010 13740
imp 13741 89
imp 13722 13742
imp 13743 89
imp 13744 1752
imp 13745 89
imp 13746 89
imp 1505 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 191
imp 13717 13756
all 13757
spec 3281 2202 4279
spec 13758 168 13759
spec 13713 5 13760
= 7 252
imp 13762 89
all 13763
imp 13764 89
spec 446 17 4279
subst 13765 0 2202 13611 13766
mp 13663 13761 13767
= 442 13119
imp 13769 89
all 13770
imp 13771 89
+ 112 168
= 8079 13773
imp 13772 13774
+ 13119 1
= 13776 51
imp 13777 89
all 13778
imp 13779 89
imp 13780 8088
imp 13781 89
imp 13775 13782
imp 13783 89
imp 13118 13769
imp 13126 191
imp 13786 89
imp 13785 13787
imp 13788 89
= 414 472
imp 13790 89
all 13791
imp 13792 89
imp 13793 191
= 3188 112
imp 13795 89
all 13796
imp 13797 89
= 3344 471
imp 1224 11104
imp 13800 89
imp 13801 89
imp 13799 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13798 13816
imp 13817 89
imp 13794 13818
imp 13819 89
imp 13820 1470
imp 13821 89
imp 13822 89
imp 4084 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13789 13831
imp 4187 13832
imp 13151 2599
imp 13834 89
imp 13835 89
imp 2103 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13206 2599
imp 13845 89
imp 13846 89
imp 2103 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13175 13855
imp 13844 13856
all 13857
spec 8324 168 8325
spec 13858 5 13859
spec 13833 2202 13860
mp 3422 13861 4279
imp 13769 13789
= 8 13114
= 25 3323
imp 13865 89
all 13866
imp 13867 89
imp 13868 13864
= 13167 17
imp 13870 89
all 13871
imp 13872 89
imp 13873 191
imp 13874 89
imp 13869 13875
imp 13876 89
imp 13864 13877
all 13878
spec 3265 13773 4279
spec 13879 51 13880
spec 13863 2202 13881
= 1 13119
= 13119 1
= 13119 128
refl 13773
law 13886
subst 13885 168 7297 7321 13887
subst 13884 8355 8352 8377 13888
subst 13883 13773 8352 13889 13887
subst 8351 8352 13773 13890 8366
mp 13774 13882 13891
mp 13784 13862 13892
mp 13657 13768 13893
subst 6945 0 3434 13615 13894
mp 3435 4279 13895
intro 13896
mp 12700 13608 13897
intro 13898
dne 13899
intro 13900
intro 13901
gen 13902
gen 13903
gen 13904
gen 13905
mp 3441 12699 13906
intro 13907
imp 542 89
all 13909
spec 1027 5 4279
* 1 0
mul0 1
law 13913
imp 1315 1767
imp 1382 1824
imp 13916 89
imp 13917 89
imp 1358 13918
imp 13919 89
imp 13920 89
imp 1323 13921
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
imp 1321 13935
imp 13936 89
imp 13915 13937
imp 13938 89
imp 3243 2599
imp 13940 89
imp 13941 89
imp 1818 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 8958 191
imp 8806 7723
imp 13952 89
imp 13953 89
imp 8964 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 8963 13968
imp 13969 89
imp 13951 13970
imp 13971 89
imp 13972 5803
imp 13973 89
imp 13974 89
imp 1382 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 3243 2598
imp 1818 13984
imp 13983 13985
all 13986
imp 9203 1470
imp 13988 89
imp 13989 89
imp 1575 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 1468 1600
imp 1259 13999
imp 13998 14000
all 14001
all 14002
= 4794 471
imp 14004 89
all 14005
imp 14006 89
imp 14007 191
= 1040 1046
imp 14009 89
all 14010
imp 14011 89
= 1045 1057
imp 9020 1447
imp 14014 89
imp 14015 89
imp 14013 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14012 14030
imp 14031 89
imp 14008 14032
imp 14033 89
imp 14034 1470
imp 14035 89
imp 14036 89
imp 1259 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
= 6733 127
imp 14046 89
all 14047
imp 14048 89
imp 14049 191
= 128 912
imp 14051 89
all 14052
imp 14053 89
= 1515 1189
imp 8806 1578
imp 14056 89
imp 14057 89
imp 14055 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 14054 14072
imp 14073 89
imp 14050 14074
imp 14075 89
imp 14076 1600
imp 1505 14077
imp 14045 14078
all 14079
all 14080
all 14081
spec 1607 112 4279
spec 14082 17 14083
spec 14003 5 14084
spec 13987 1 14085
spec 1603 0 14086
mp 13950 14087 4279
mp 542 14088 4279
imp 3939 1767
= 8 254
imp 14091 89
all 14092
imp 14093 89
= 1769 912
imp 1551 1827
imp 14096 89
imp 14097 89
imp 14095 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14094 14112
imp 14113 89
imp 14090 14114
imp 14115 89
imp 3939 14116
spec 1850 112 4279
spec 14117 17 14118
mp 1315 14119 4279
mp 13939 14089 14120
subst 6945 13912 0 13914 14121
mp 1316 4279 14122
intro 14123
gen 14124
mp 13910 13911 14125
intro 14126
dne 14127
intro 14128
intro 14129
gen 14130
gen 14131
gen 14132
mp 3282 13908 14133
intro 14134
imp 2258 89
all 14136
= 25 254
imp 14138 89
all 14139
imp 14140 89
imp 14141 683
= 2476 17
imp 14143 89
all 14144
imp 14145 89
imp 14146 191
imp 14147 89
imp 14142 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
spec 243 17 4279
spec 14153 5 14154
= 25 18
= 13 42
= 5 17
imp 14157 14158
spec 46 1 4279
spec 45 5 14160
spec 14159 17 14161
= 135 1
= 1 2202
refl 18
law 14165
subst 14164 18 112 4279 14166
mp 2254 4279 4279
intro 14168
intro 14169
mp 2257 4279 14170
intro 14171
dne 14172
spec 1319 5 4279
mp 2248 14174 4279
intro 14175
mp 1321 14173 14176
subst 14163 112 18 14167 14177
mp 14156 14162 14178
subst 3629 1 5 14179 4279
mp 2253 4279 14180
intro 14181
gen 14182
mp 14137 14155 14183
intro 14184
dne 14185
intro 14186
gen 14187
gen 14188
gen 14189
mp 3266 14135 14190
intro 14191
imp 1156 89
all 14193
spec 1027 17 4279
* 2904 5
= 17 14196
imp 3243 89
all 14198
imp 11552 89
all 14200
imp 14201 89
spec 2196 127 4279
spec 14202 112 14203
* 3067 17
= 112 14205
+ 3037 1
= 14207 2918
imp 14208 89
all 14209
imp 14210 89
imp 14211 191
= 3680 2920
imp 14213 89
all 14214
imp 14215 89
= 3685 2930
= 1056 7017
imp 14218 89
all 14219
imp 14220 89
+ 7022 254
= 17 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14221 14227
imp 14228 89
imp 14229 89
imp 7014 14230
imp 14231 89
imp 14232 89
imp 386 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 3713
imp 14242 89
imp 14243 89
imp 14217 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14216 14258
imp 14259 89
imp 14212 14260
imp 14261 89
imp 14262 89
all 14263
+ 3647 1
= 14265 17
imp 14266 89
all 14267
imp 14268 89
imp 14269 191
= 25 3078
imp 14271 89
all 14272
imp 14273 89
= 1187 2959
= 1056 7154
imp 14276 89
all 14277
imp 14278 89
+ 7159 254
= 17 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14279 14285
imp 14286 89
imp 14287 89
imp 7151 14288
imp 14289 89
imp 14290 89
imp 386 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 1285
imp 14300 89
imp 14301 89
imp 14275 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14274 14316
imp 14317 89
imp 14270 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
spec 2196 3067 4279
spec 14323 2904 14324
* 2918 112
= 127 14326
= 254 1
* 12151 1
* 12506 5
= 14330 1
* 17 11126
* 5 472
* 112 14333
= 14334 1
* 5 2918
* 17 14336
* 2920 127
= 1 14338
* 2920 1
* 17 2920
* 112 14341
= 14340 14342
imp 9203 5803
imp 14344 89
imp 14345 89
imp 1575 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 9068 5850
imp 14355 89
imp 14356 89
imp 2506 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
= 3188 1199
imp 14366 89
all 14367
imp 14368 89
+ 1204 471
= 17 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 14369 14375
imp 14376 89
imp 14377 89
imp 1196 14378
imp 14379 89
imp 14380 89
imp 386 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 13972 9204
imp 14389 14390
imp 14365 14391
imp 9137 4868
imp 14393 89
imp 14394 89
imp 1122 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 9203 5802
imp 1575 14404
imp 14403 14405
all 14406
imp 9265 1470
imp 14408 89
imp 14409 89
imp 2414 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 9068 1600
imp 2506 14419
imp 14418 14420
all 14421
all 14422
= 9281 471
imp 14424 89
all 14425
imp 14426 89
imp 14427 191
= 1040 1057
imp 14429 89
all 14430
imp 14431 89
= 1045 4391
imp 9315 1447
imp 14434 89
imp 14435 89
imp 14433 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14432 14450
imp 14451 89
imp 14428 14452
imp 14453 89
imp 14454 1470
imp 14455 89
imp 14456 89
imp 1259 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
= 4900 127
imp 14466 89
all 14467
imp 14468 89
imp 14469 191
= 128 1189
imp 14471 89
all 14472
imp 14473 89
= 1515 1086
imp 9113 1578
imp 14476 89
imp 14477 89
imp 14475 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14474 14492
imp 14493 89
imp 14470 14494
imp 14495 89
imp 14496 1600
imp 1505 14497
imp 14465 14498
all 14499
all 14500
all 14501
spec 1607 471 4279
spec 14502 254 14503
spec 14423 112 14504
spec 14407 17 14505
spec 14392 5 14506
mp 14354 14507 4279
mp 1794 14508 4279
mp 11066 14509 4279
subst 6172 112 69 14510 6298
* 2920 671
= 14512 1
* 5 9995
+ 6310 14514
= 1 14342
= 14342 1
* 17 6496
* 112 6498
= 14519 1
* 17 2724
+ 69 14521
* 112 6386
+ 671 14523
= 14524 1
+ 6310 14521
+ 9487 14523
+ 9487 1
= 14527 14528
= 14523 1
* 6310 471
spec 9490 471 9491
* 69 471
* 671 508
= 14534 6171
refl 14533
law 14536
subst 14535 69 6310 9499 14537
= 1 14534
spec 9506 471 9513
subst 14539 14533 14521 14540 14537
subst 14530 14533 14531 14538 14541
subst 14530 14531 14514 14532 14542
refl 14526
law 14544
subst 14529 14521 14514 14543 14545
+ 1 14523
= 14524 14547
refl 14522
law 14549
subst 14548 69 6310 9499 14550
subst 14525 14526 14515 14546 14551
* 112 25
+ 671 615
= 14553 14554
spec 10048 5 10049
spec 14555 2724 14556
subst 14520 14522 14515 14552 14557
= 14342 615
= 14341 1
* 5 5727
* 17 5729
= 14562 1
+ 10058 2724
+ 10775 6386
+ 1 6386
= 14565 14566
refl 14564
law 14568
subst 14567 10058 5 11459 14569
spec 11465 471 11468
subst 14563 14564 6496 14570 14571
= 14341 70
refl 14336
law 14574
subst 14573 2918 5727 5773 14575
subst 14560 14561 6496 14572 14576
refl 14337
law 14578
subst 14559 14336 6496 14577 14579
subst 14517 14518 14515 14558 14580
subst 14516 14337 14515 14581 14579
* 5727 6310
* 5729 9487
= 14584 1
* 51 6310
* 471 6310
+ 14586 14587
* 51 9487
* 508 9487
+ 14589 14590
= 14591 1
+ 6310 14587
+ 9487 14590
= 14594 14528
= 14590 1
* 5 10134
* 17 10137
= 14598 70
refl 14597
law 14600
subst 14599 10134 9995 10143 14601
* 2724 17
spec 6389 17 6395
* 6397 17
* 6399 112
= 14606 3523
refl 14605
law 14608
subst 14607 6397 2724 6404 14609
= 1 14606
spec 6411 17 6414
subst 14611 14605 14587 14612 14609
subst 14596 14605 14603 14610 14613
subst 14596 14603 14597 14604 14614
subst 14596 14597 14514 14602 14615
refl 14593
law 14617
subst 14595 14587 14514 14616 14618
+ 1 14590
= 14591 14620
spec 56 6310 4279
refl 14588
law 14623
subst 14621 14586 6310 14622 14624
subst 14592 14593 14515 14619 14625
spec 6626 6310 6633
subst 14585 14588 14515 14626 14627
* 5727 69
* 5729 671
= 14630 6624
refl 14629
law 14632
subst 14631 69 6310 9499 14633
* 1 671
= 14512 14635
* 2918 69
refl 14637
law 14638
subst 14636 2918 5727 5773 14639
subst 14513 14629 14583 14634 14640
subst 14513 14583 14515 14628 14641
subst 14513 14515 14337 14582 14642
subst 14343 69 112 14511 14643
refl 14326
law 14645
subst 14339 14326 14337 14644 14646
= 14334 615
= 14333 1
* 1 3067
= 14336 1
* 2918 5
* 2920 17
= 14653 1
= 1 14341
subst 14655 14336 6496 14577 14575
= 14653 6347
refl 14652
law 14658
subst 14657 2918 5727 5773 14659
subst 14654 6605 6496 6635 14660
subst 14654 6496 14336 14656 14661
= 1 14653
imp 8958 2283
imp 2414 2291
imp 14665 89
imp 14666 89
imp 8806 14667
imp 14668 89
imp 14669 89
imp 8964 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 8963 14684
imp 14685 89
imp 14664 14686
imp 14687 89
= 14265 2920
imp 14689 89
all 14690
imp 14691 89
imp 14692 191
= 7000 3078
imp 14694 89
all 14695
imp 14696 89
= 7005 2959
imp 14299 7667
imp 14699 89
imp 14700 89
imp 14698 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14697 14715
imp 14716 89
imp 14693 14717
imp 14718 89
* 1 2918
= 14653 14720
imp 14719 14721
imp 14688 14722
imp 9176 1316
imp 8911 4428
imp 14725 89
imp 14726 89
imp 9182 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 9181 14741
imp 14742 89
imp 14724 14743
imp 14744 89
+ 2968 1
= 14746 3078
imp 14747 89
all 14748
imp 14749 89
imp 14750 191
= 7137 2967
imp 14752 89
all 14753
imp 14754 89
= 7142 2922
= 1056 10216
imp 14757 89
all 14758
imp 14759 89
+ 10221 254
= 17 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
imp 14760 14766
imp 14767 89
imp 14768 89
imp 10213 14769
imp 14770 89
imp 14771 89
imp 386 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 7834
imp 14781 89
imp 14782 89
imp 14756 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 14755 14797
imp 14798 89
imp 14751 14799
imp 14800 89
* 3078 5
* 1 2920
= 14802 14803
imp 14801 14804
imp 14745 14805
all 14806
= 4794 112
imp 14808 89
all 14809
imp 14810 89
imp 14811 1316
= 113 1046
imp 14813 89
all 14814
imp 14815 89
= 1322 1057
imp 9020 1391
imp 14818 89
imp 14819 89
imp 14817 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14816 14834
imp 14835 89
imp 14812 14836
imp 14837 89
+ 2931 1
= 14839 2907
imp 14840 89
all 14841
imp 14842 89
imp 14843 191
= 2913 2930
imp 14845 89
all 14846
imp 14847 89
= 2919 3117
= 1056 10299
imp 14850 89
all 14851
imp 14852 89
+ 10304 254
= 17 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14853 14859
imp 14860 89
imp 14861 89
imp 10296 14862
imp 14863 89
imp 14864 89
imp 386 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 2998
imp 14874 89
imp 14875 89
imp 14849 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14848 14890
imp 14891 89
imp 14844 14892
imp 14893 89
* 2967 5
= 14895 3022
imp 14894 14896
imp 14838 14897
all 14898
all 14899
spec 3028 471 4279
spec 14900 254 14901
spec 14807 5 14902
spec 14723 1 14903
mp 11066 14904 4279
mp 14262 14905 4279
subst 14663 14652 14650 14906 14659
subst 14651 14652 14336 14662 14907
+ 1 9495
= 1 14336
* 1 6879
= 14561 1
+ 52 9495
+ 1 2724
= 14564 14914
refl 14913
law 14916
subst 14915 52 1 10062 14917
spec 10068 254 10070
subst 14912 14913 14909 14918 14919
= 14336 59
+ 1 471
= 1040 14922
spec 15 254 4279
spec 14923 51 14924
refl 14650
law 14926
subst 14921 3067 6879 14925 14927
subst 14651 14911 14909 14920 14928
subst 14910 14650 14909 14929 14927
= 14333 59
= 472 1
= 1 2918
= 2918 1
s 2662
= 5776 193
add0 254
law 14937
refl 14935
law 14939
subst 14936 2662 254 14938 14940
addS 254 0
law 14942
subst 14934 14935 255 14941 14943
refl 3067
law 14945
subst 14933 3067 255 14944 14946
subst 14932 3067 6879 14925 14947
refl 11126
law 14949
subst 14931 255 6879 14948 14950
subst 14649 14911 14909 14920 14951
subst 14649 14909 14650 14930 14952
subst 14649 14650 14336 14908 14953
refl 14332
law 14955
subst 14648 11126 14336 14954 14956
subst 14335 14337 14326 14647 14957
* 1 8952
+ 6347 14959
= 1 14334
* 17 14909
* 112 6496
= 14963 1
* 17 9495
+ 70 14965
* 112 2724
+ 148 14967
= 14968 1
+ 6347 14965
+ 3566 14967
= 14971 10011
= 14967 1
* 6347 254
spec 10017 254 10018
* 70 254
* 148 471
= 14977 6422
refl 14976
law 14979
subst 14978 70 6347 10023 14980
= 1 14977
spec 6392 254 10028
subst 14982 14976 14965 14983 14980
subst 14973 14976 14974 14981 14984
subst 14973 14974 14959 14975 14985
refl 14970
law 14987
subst 14972 14965 14959 14986 14988
+ 1 14967
= 14968 14990
refl 14966
law 14992
subst 14991 70 6347 10023 14993
subst 14969 14970 14960 14989 14994
spec 10044 9495 10050
subst 14964 14966 14960 14995 14996
subst 14648 11126 14909 14952 14956
subst 14335 14962 14960 14997 14998
subst 14961 14332 14960 14999 14956
+ 17 8952
* 15001 1
* 112 471
+ 112 15003
* 15004 5
= 15005 1
+ 70 9535
* 15003 5
+ 148 15008
= 15009 1
+ 6347 9535
+ 3566 15008
= 15012 10011
= 15008 1
* 112 6397
= 15015 615
= 6429 6422
spec 66 254 4279
spec 15017 1 15018
refl 9536
law 15020
subst 15016 8951 9495 15019 15021
* 15003 1
* 112 6429
= 15023 15024
spec 9511 254 9512
spec 15025 1 15026
subst 15014 9536 14965 15022 15027
subst 15014 14965 14959 14986 15028
refl 15011
law 15030
subst 15013 9535 14959 15029 15031
+ 1 15008
= 15009 15033
refl 15007
law 15035
subst 15034 70 6347 10023 15036
subst 15010 15011 14960 15032 15037
* 15004 1
+ 615 15023
= 15039 15040
spec 10124 8952 10125
spec 15041 1 15042
subst 15006 15007 14960 15038 15043
= 14330 64
= 12506 1
* 6879 17
* 5727 112
= 15048 1
+ 5670 9541
* 471 112
+ 10136 15051
= 15052 1
+ 17 9541
+ 112 15051
= 15055 113
spec 15017 17 15018
refl 15054
law 15058
subst 15056 9541 8952 15057 15059
+ 1 15051
= 15052 15061
refl 15050
law 15063
subst 15062 5670 17 10149 15064
subst 15053 15054 15001 15060 15065
* 5727 1
+ 55 6429
= 15067 15068
spec 6631 254 6632
spec 15069 17 15070
subst 15049 15050 15001 15066 15071
= 12506 3523
refl 12151
law 15074
subst 15073 255 6879 14948 15075
subst 15046 15047 15001 15072 15076
refl 14329
law 15078
subst 15045 12151 15001 15077 15079
subst 14331 15002 14960 15044 15080
subst 14331 14960 14332 15000 15081
subst 14331 14332 14326 14958 15082
* 1232 254
s 15084
+ 15085 1
= 15086 3649
imp 15087 89
all 15088
imp 15089 89
+ 3654 15084
= 17 15091
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 15090 15096
imp 15097 89
imp 15098 89
imp 3646 15099
imp 15100 89
imp 15101 89
imp 386 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 14801 5850
imp 15111 89
imp 15112 89
imp 7783 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
= 14839 2967
imp 15122 89
all 15123
imp 15124 89
imp 15125 191
= 10199 2930
imp 15127 89
all 15128
imp 15129 89
= 10204 3117
imp 14873 10244
imp 15132 89
imp 15133 89
imp 15131 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15130 15148
imp 15149 89
imp 15126 15150
imp 15151 89
imp 15152 4868
imp 15153 89
imp 15154 89
imp 3152 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
* 1197 471
s 15164
+ 15165 1
= 15166 2970
imp 15167 89
all 15168
imp 15169 89
+ 2975 15164
= 17 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15170 15176
imp 15177 89
imp 15178 89
imp 2966 15179
imp 15180 89
imp 15181 89
imp 386 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
* 12506 1
= 254 15191
imp 14719 15192
imp 15190 15193
imp 15163 15194
+ 3125 1
= 15196 2930
imp 15197 89
all 15198
imp 15199 89
imp 15200 191
= 10282 2959
imp 15202 89
all 15203
imp 15204 89
= 10287 3081
= 1056 10445
imp 15207 89
all 15208
imp 15209 89
+ 10450 254
= 17 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15210 15216
imp 15217 89
imp 15218 89
imp 10442 15219
imp 15220 89
imp 15221 89
imp 386 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 10327
imp 15231 89
imp 15232 89
imp 15206 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15205 15247
imp 15248 89
imp 15201 15249
imp 15250 89
imp 15251 4977
imp 15252 89
imp 15253 89
imp 3710 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 14801 5849
imp 7783 15263
imp 15262 15264
all 15265
+ 3089 1
= 15267 2959
imp 15268 89
all 15269
imp 15270 89
imp 15271 191
= 10428 2922
imp 15273 89
all 15274
imp 15275 89
= 10433 7007
= 1056 10534
imp 15278 89
all 15279
imp 15280 89
+ 10539 254
= 17 15282
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 15281 15287
imp 15288 89
imp 15289 89
imp 10531 15290
imp 15291 89
imp 15292 89
imp 386 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 15301 10473
imp 15302 89
imp 15303 89
imp 15277 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15276 15318
imp 15319 89
imp 15272 15320
imp 15321 89
imp 15322 1470
imp 15323 89
imp 15324 89
imp 7042 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15152 1600
imp 3152 15334
imp 15333 15335
all 15336
all 15337
+ 7015 1
= 15339 471
imp 15340 89
all 15341
imp 15342 89
imp 15343 191
= 1040 3117
imp 15345 89
all 15346
imp 15347 89
= 1045 7144
+ 5940 51
= 169 15350
imp 15351 89
all 15352
imp 15353 89
imp 15354 410
all 15355
all 15356
s 10435
* 15358 5
s 15359
= 1056 15360
imp 15361 89
all 15362
imp 15363 89
* 1 15360
+ 15365 254
= 17 15366
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
imp 15364 15371
imp 15372 89
imp 15373 89
imp 15357 15374
imp 15375 89
imp 15376 89
imp 386 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 1447
imp 15386 89
imp 15387 89
imp 15349 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15348 15402
imp 15403 89
imp 15344 15404
imp 15405 89
imp 15406 1470
imp 15407 89
imp 15408 89
imp 1259 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
= 15196 127
imp 15418 89
all 15419
imp 15420 89
imp 15421 191
= 128 2959
imp 15423 89
all 15424
imp 15425 89
= 1515 3081
imp 15230 1578
imp 15428 89
imp 15429 89
imp 15427 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15426 15444
imp 15445 89
imp 15422 15446
imp 15447 89
imp 15448 1600
imp 1505 15449
imp 15417 15450
all 15451
all 15452
all 15453
spec 1607 2918 4279
spec 15454 3067 15455
spec 15338 127 15456
spec 15266 12151 15457
spec 15195 1 15458
mp 15121 15459 4279
= 15166 10608
imp 15461 89
all 15462
imp 15463 89
+ 10613 15164
= 17 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15464 15470
imp 15471 89
imp 15472 89
imp 10607 15473
imp 15474 89
imp 15475 89
imp 386 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
subst 14933 3067 6879 14925 14946
subst 14932 6879 3067 15485 14948
imp 1196 4574
imp 15487 89
imp 15488 89
imp 386 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
* 1197 112
s 15498
+ 15499 1
= 15500 2078
imp 15501 89
all 15502
imp 15503 89
+ 2083 15498
= 17 15505
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 15504 15510
imp 15511 89
imp 15512 89
imp 2075 15513
imp 15514 89
imp 15515 89
imp 386 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15497 15524
spec 1023 254 4279
spec 15525 17 15526
mp 1794 15527 4279
subst 15484 255 3067 15486 15528
mp 15110 15460 15529
mp 14262 15530 4279
subst 14328 14329 14326 15083 15531
mp 14327 4279 15532
intro 15533
gen 15534
mp 14264 14325 15535
intro 15536
dne 15537
mp 14206 4279 15538
intro 15539
gen 15540
mp 14199 14204 15541
intro 15542
dne 15543
mp 14197 4279 15544
intro 15545
gen 15546
mp 14194 14195 15547
intro 15548
dne 15549
intro 15550
intro 15551
gen 15552
gen 15553
gen 15554
gen 15555
mp 3262 14192 15556
intro 15557
* 2904 17
= 15559 1
= 10736 1
= 3630 1
+ 1 6347
* 5 2907
= 1 15564
= 15564 1
* 1 7297
= 11441 1
+ 52 6347
+ 1 3566
= 11455 15570
refl 15569
law 15572
subst 15571 52 1 10062 15573
spec 10068 17 10070
subst 15568 15569 15563 15574 15575
= 15564 59
refl 3022
law 15578
subst 15577 3021 7297 7302 15579
subst 15566 15567 15563 15576 15580
subst 15565 3022 15563 15581 15579
= 3630 59
refl 2896
law 15584
subst 15583 168 7297 7321 15585
subst 15562 15567 15563 15576 15586
subst 15562 15563 3022 15582 15587
imp 1954 191
imp 1991 1927
imp 15590 89
imp 15591 89
imp 1956 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 259 15606
imp 15607 89
imp 15589 15608
imp 15609 89
* 1 275
= 10736 15611
imp 15610 15612
imp 3595 15613
imp 3192 1316
imp 3222 2509
imp 15616 89
imp 15617 89
imp 3198 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 3197 15632
imp 15633 89
imp 15615 15634
imp 15635 89
= 516 11041
imp 11040 15637
imp 15636 15638
all 15639
imp 13184 1316
= 113 508
imp 15642 89
all 15643
imp 15644 89
= 1322 1046
imp 1085 1391
imp 15647 89
imp 15648 89
imp 15646 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15645 15663
imp 15664 89
imp 15641 15665
imp 15666 89
= 11067 275
imp 15668 89
all 15669
imp 15670 89
imp 15671 191
= 2067 1331
imp 11101 2106
imp 15674 89
imp 15675 89
imp 15673 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 13179 15690
imp 15691 89
imp 15672 15692
imp 15693 89
= 1130 2896
imp 15694 15695
imp 15667 15696
all 15697
all 15698
spec 2902 112 4279
spec 15699 17 15700
spec 15640 5 15701
spec 15614 1 15702
mp 1412 15703 4279
= 1950 5
imp 15705 89
all 15706
imp 15707 89
imp 15708 1316
= 8 255
imp 15710 89
all 15711
imp 15712 89
= 1769 1232
imp 1991 9961
imp 15715 89
imp 15716 89
imp 15714 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
imp 15713 15731
imp 15732 89
imp 15709 15733
imp 15734 89
= 1 275
refl 168
law 15737
subst 15736 168 7297 7321 15738
subst 7306 7297 168 15739 7302
= 7 2904
imp 15741 89
all 15742
imp 15743 89
imp 15744 1316
+ 2904 1
= 15746 5
imp 15747 89
all 15748
imp 15749 89
+ 2920 112
= 15751 127
imp 7783 1388
imp 15753 89
imp 15754 89
imp 1662 15755
imp 15756 89
imp 15757 89
imp 15752 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 15750 15772
imp 15773 89
imp 15745 15774
imp 15775 89
= 1 252
refl 275
law 15778
subst 15777 275 8356 8725 15779
subst 8711 8356 275 15780 8709
subst 15776 2907 275 15781 4279
subst 15735 3021 168 15740 15782
mp 2894 15704 15783
subst 15561 2896 3022 15588 15784
= 1 10736
* 8356 5
* 6912 17
= 15788 1
+ 372 148
+ 5670 146
= 15791 1
+ 5 148
+ 17 146
= 15794 25
spec 10837 5 10838
refl 15793
law 15797
subst 15795 148 3566 15796 15798
+ 1 146
= 15791 15800
refl 15790
law 15802
subst 15801 372 5 6619 15803
subst 15792 15793 11428 15799 15804
* 6912 1
+ 55 7612
= 15806 15807
spec 6631 112 6632
spec 15808 5 15809
subst 15789 15790 11428 15805 15810
= 10736 6347
refl 2895
law 15813
subst 15812 275 8356 8725 15814
subst 15561 15787 11428 15811 15815
subst 15786 2895 11428 15816 15814
= 15559 6347
refl 3020
law 15819
subst 15818 2907 8356 8709 15820
subst 15560 15787 11428 15811 15821
subst 15560 11428 2895 15817 15822
subst 15560 2895 3022 15785 15823
intro 15824
intro 15825
gen 15826
gen 15827
gen 15828
gen 15829
mp 3029 15558 15830
intro 15831
imp 1315 89
imp 3939 89
imp 15834 14094
spec 585 112 4279
spec 15835 17 15836
mp 15833 15837 4279
= 10736 3630
= 10923 10715
* 472 127
= 15841 10721
* 1032 254
* 127 472
= 15843 15844
= 69 193
imp 15846 89
all 15847
= 59 0
imp 15849 89
spec 198 59 4279
= 0 59
imp 606 5699
spec 189 0 4279
spec 15853 59 15854
= 442 148
imp 15856 89
all 15857
imp 15858 89
imp 606 15859
imp 792 15860
spec 613 5 4279
spec 15861 1 15862
imp 10646 606
spec 1030 471 4279
spec 15864 5 15865
mp 1382 15866 4279
mp 602 15863 15867
imp 8766 606
spec 1030 112 4279
spec 15869 1 15870
mp 1156 15871 4279
mp 606 15868 15872
mp 610 15855 15873
subst 4282 59 0 4279 4317
mp 15852 15874 15875
intro 15876
mp 15850 15851 15877
* 1232 471
* 254 1032
= 15879 15880
* 15879 193
* 15880 193
= 15882 15883
* 1197 508
* 15885 193
* 471 1232
* 15887 193
= 15886 15888
= 15885 15887
imp 15889 15890
* 1331 912
* 15892 193
= 15893 221
= 15892 5
imp 15894 15895
all 15896
spec 229 15879 4279
spec 15897 15880 15898
spec 15891 1 15899
* 15885 1
* 15887 1
= 15901 15902
* 15885 671
= 15904 1
* 1232 14533
* 15880 69
* 1197 14534
= 15908 1
* 1232 112
* 1197 127
= 15911 1
* 6129 5
* 15913 254
* 15910 17
* 15915 471
= 15916 1
* 5 8952
* 254 508
* 17 15919
* 5 15920
+ 15918 15921
* 15887 671
= 1 15923
= 15923 1
+ 254 15919
* 15926 6310
* 471 912
+ 471 15928
* 15929 9487
= 15930 1
* 254 6310
* 15919 6310
+ 15932 15933
* 471 9487
* 15928 9487
+ 15935 15936
= 15937 1
+ 15918 15933
* 17 15003
+ 15940 15936
+ 15940 1
= 15941 15942
= 15936 1
* 5 6386
* 254 15945
* 17 11808
* 471 15947
= 15948 1
* 254 6386
* 5 15950
* 471 11808
* 17 15952
= 15953 70
= 15952 1
* 8952 508
spec 15025 508 15026
* 9541 508
* 15051 912
= 15959 5741
refl 15958
law 15961
subst 15960 9541 8952 15057 15962
= 1 15959
* 15051 1
* 471 615
= 15965 15966
all 6441
spec 86 254 4279
spec 15968 17 15969
spec 15967 508 15970
subst 15964 15958 15950 15971 15962
subst 15955 15958 15956 15963 15972
subst 15955 15956 15920 15957 15973
refl 15951
law 15975
subst 15954 15950 15920 15974 15976
* 2773 6386
= 10087 10096
spec 6393 254 6394
spec 15979 6386 15980
* 254 5
* 15982 6386
* 10134 11808
* 1 11808
= 15984 15985
spec 15017 5 15018
refl 15983
law 15988
subst 15986 15982 2773 15987 15989
= 1 15984
* 10134 1
* 471 70
= 15992 15993
spec 15968 5 15969
spec 15994 6386 15995
subst 15991 15983 15946 15996 15989
subst 15949 15983 15978 15990 15997
subst 15949 15978 15951 15981 15998
subst 15949 15951 15921 15977 15999
* 508 6310
* 254 16001
* 912 9487
* 471 16003
= 16004 6429
= 16003 1
* 5 6399
* 912 112
* 17 16008
= 16009 70
spec 5742 17 5743
refl 16007
law 16012
subst 16010 6399 6386 16011 16013
* 2804 17
* 6375 1
* 17 5740
= 16016 16017
spec 6393 508 6394
spec 16018 17 16019
* 6327 17
* 6329 112
= 16022 3523
refl 16021
law 16024
subst 16023 6327 2804 6332 16025
= 1 16022
* 6329 1
* 912 70
= 16028 16029
spec 6360 5 6361
spec 16030 17 16031
subst 16027 16021 16001 16032 16025
subst 16006 16021 16015 16026 16033
subst 16006 16015 16007 16020 16034
subst 16006 16007 15945 16014 16035
refl 16002
law 16037
subst 16005 16001 15945 16036 16038
* 15928 1
* 471 5740
= 16040 16041
spec 15968 508 15969
spec 16042 6310 16043
subst 15944 16002 15946 16039 16044
subst 15944 15946 15921 16000 16045
refl 15939
law 16047
subst 15943 15933 15921 16046 16048
+ 1 15936
= 15937 16050
= 15935 1
* 5 9541
* 17 15051
= 16054 70
refl 16053
law 16056
subst 16055 9541 8952 15057 16057
* 2773 17
spec 15979 17 15980
* 15982 17
* 10134 112
= 16062 3523
refl 16061
law 16064
subst 16063 15982 2773 15987 16065
= 1 16062
spec 15994 17 15995
subst 16067 16061 15932 16068 16065
subst 16052 16061 16059 16066 16069
subst 16052 16059 16053 16060 16070
subst 16052 16053 15918 16058 16071
refl 15934
law 16073
subst 16051 15932 15918 16072 16074
subst 15938 15939 15922 16049 16075
* 15929 1
+ 6429 16040
= 16077 16078
+ 508 5
* 16080 1
+ 6343 59
= 16081 16082
all 16083
spec 80 254 4279
spec 16084 15919 16085
spec 16079 6310 16086
subst 15931 15934 15922 16076 16087
* 15926 69
* 15929 671
= 16090 16077
refl 16089
law 16092
subst 16091 69 6310 9499 16093
= 15923 14635
= 15887 1
* 254 5729
* 471 7221
= 16098 1
* 254 51
+ 16100 15919
* 471 51
+ 16102 15928
+ 1 15928
= 16103 16104
spec 53 254 4279
refl 16101
law 16107
subst 16105 16100 254 16106 16108
* 471 442
+ 16102 6429
= 16110 16111
* 508 8
+ 6327 6343
= 16113 16114
all 16115
spec 74 254 4279
spec 16116 51 16117
spec 16112 508 16118
subst 16099 16101 15926 16109 16119
= 15887 6429
= 1232 1
spec 5532 51 5533
= 1 3078
= 3078 1
s 4319
= 16126 193
add0 508
law 16128
refl 5777
law 16130
subst 16127 4223 508 16129 16131
addS 508 0
law 16133
subst 16125 5777 1032 16132 16134
refl 2920
law 16136
subst 16124 2920 1032 16135 16137
subst 16122 2920 5729 16123 16138
refl 15880
law 16140
subst 16121 1032 5729 16139 16141
subst 16096 16097 15926 16120 16142
refl 15907
law 16144
subst 16095 15880 15926 16143 16145
subst 15925 16089 15927 16094 16146
subst 15925 15927 15922 16088 16147
subst 15924 15907 15922 16148 16145
+ 6310 15945
* 16150 254
+ 9487 15947
* 16152 471
= 16153 1
* 6310 254
* 15945 254
+ 16155 16156
* 9487 471
* 15947 471
+ 16158 16159
= 16160 1
+ 15918 16156
+ 15940 16159
= 16163 15942
= 16159 1
* 6386 254
* 5 16166
* 11808 471
* 17 16168
= 16169 70
= 16168 1
* 508 254
* 17 16172
* 912 471
* 112 16174
= 16175 615
spec 5742 254 5743
refl 16173
law 16178
subst 16176 16172 15919 16177 16179
* 11808 1
* 112 5740
= 16181 16182
spec 9511 508 9512
spec 16183 254 16184
subst 16171 16173 15920 16180 16185
refl 16167
law 16187
subst 16170 16166 15920 16186 16188
* 15947 1
* 17 16181
= 16190 16191
spec 6393 6386 6394
spec 16192 254 16193
subst 16165 16167 15921 16189 16194
refl 16162
law 16196
subst 16164 16156 15921 16195 16197
+ 1 16159
= 16160 16199
spec 9490 254 9491
refl 16157
law 16202
subst 16200 16155 15918 16201 16203
subst 16161 16162 15922 16198 16204
* 16152 1
+ 9488 16190
= 16206 16207
+ 10778 5
* 16209 1
* 10778 1
+ 16211 59
= 16210 16212
all 16213
spec 80 6310 4279
spec 16214 15945 16215
spec 16208 254 16216
subst 16154 16157 15922 16205 16217
= 15916 6422
= 15915 1
* 6498 5
+ 112 11808
* 16222 17
= 16223 1
* 6386 5
+ 69 16225
* 11808 17
+ 671 16227
= 16228 1
+ 6310 16225
+ 9487 16227
= 16231 14528
= 16227 1
* 17 2804
* 112 6375
= 16235 1
* 6310 508
spec 9490 508 9491
* 69 508
* 671 912
= 16240 5741
refl 16239
law 16242
subst 16241 69 6310 9499 16243
= 1 16240
spec 9506 508 9513
subst 16245 16239 16234 16246 16243
subst 16236 16239 16237 16244 16247
subst 16236 16237 15945 16238 16248
* 17 6327
* 112 6329
= 16251 615
refl 16250
law 16253
subst 16252 6327 2804 6332 16254
spec 16183 5 16184
subst 16233 16250 16234 16255 16256
subst 16233 16234 15945 16249 16257
refl 16230
law 16259
subst 16232 16225 15945 16258 16260
+ 1 16227
= 16228 16262
refl 16226
law 16264
subst 16263 69 6310 9499 16265
subst 16229 16230 16150 16261 16266
* 16222 1
+ 615 16181
= 16268 16269
spec 10124 6386 10125
spec 16270 5 16271
subst 16224 16226 16150 16267 16272
= 15915 6347
= 15910 1
* 7221 112
= 16276 1
+ 10136 16008
= 16278 1
+ 112 16008
= 16280 113
refl 6612
law 16282
subst 16281 6399 6386 16011 16283
+ 1 16008
= 16278 16285
refl 6609
law 16287
subst 16286 5670 17 10149 16288
subst 16279 6612 6498 16284 16289
* 7221 1
+ 55 5740
= 16291 16292
spec 6631 508 6632
spec 16293 17 16294
subst 16277 6609 6498 16290 16295
= 15910 3523
refl 6129
law 16298
subst 16297 1032 5729 16139 16299
subst 16275 6606 6498 16296 16300
refl 15913
law 16302
subst 16274 6129 6498 16301 16303
subst 16220 16221 16150 16273 16304
refl 15914
law 16306
subst 16219 15913 16150 16305 16307
subst 15917 16151 15922 16218 16308
subst 15917 15922 15907 16149 16309
= 1 15916
* 1331 254
s 16312
+ 16313 1
= 16314 1899
imp 16315 89
all 16316
imp 16317 89
+ 1904 16312
= 17 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16318 16324
imp 16325 89
imp 16326 89
imp 1896 16327
imp 16328 89
imp 16329 89
imp 386 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
* 1524 471
s 16339
+ 16340 1
= 16341 1966
imp 16342 89
all 16343
imp 16344 89
+ 1971 16339
= 17 16346
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 16345 16351
imp 16352 89
imp 16353 89
imp 1963 16354
imp 16355 89
imp 16356 89
imp 386 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
+ 1032 127
= 16366 1232
+ 2076 1
= 16368 1232
imp 16369 89
all 16370
imp 16371 89
= 254 0
imp 16372 16373
= 6733 1197
imp 16375 89
all 16376
imp 16377 89
= 6738 1095
= 1056 9737
imp 16380 89
all 16381
imp 16382 89
+ 9742 254
= 17 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16383 16389
imp 16390 89
imp 16391 89
imp 9734 16392
imp 16393 89
imp 16394 89
imp 386 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
* 59 945
= 16404 17
imp 16405 89
imp 1156 16406
imp 16407 89
imp 16408 89
imp 6774 16409
imp 16410 89
imp 16411 89
imp 16403 16412
imp 16413 89
imp 16414 89
imp 16379 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16378 16429
imp 16430 89
imp 16374 16431
imp 16432 89
+ 1897 1
= 16434 1197
imp 16435 89
all 16436
imp 16437 89
= 471 0
imp 16438 16439
= 8867 1331
imp 16441 89
all 16442
imp 16443 89
= 9726 1058
= 1056 4811
imp 16446 89
all 16447
imp 16448 89
+ 4816 254
= 17 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16449 16455
imp 16456 89
imp 16457 89
imp 4808 16458
imp 16459 89
imp 16460 89
imp 386 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
* 59 1046
= 16470 17
imp 16471 89
imp 1156 16472
imp 16473 89
imp 16474 89
imp 9762 16475
imp 16476 89
imp 16477 89
imp 16469 16478
imp 16479 89
imp 16480 89
imp 16445 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16444 16495
imp 16496 89
imp 16440 16497
imp 16498 89
+ 1232 254
= 16500 1197
* 1095 508
s 16502
+ 16503 1
= 16504 3356
imp 16505 89
all 16506
imp 16507 89
+ 3361 16502
= 17 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 16516 89
imp 3353 16517
imp 16518 89
imp 16519 89
imp 386 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
* 15910 1
* 16529 471
= 16530 15911
imp 4534 16531
imp 16365 16532
imp 16528 16533
imp 16501 16534
imp 16499 16535
+ 1964 1
= 16537 1331
imp 16538 89
all 16539
imp 16540 89
imp 16541 5706
= 4794 1524
imp 16543 89
all 16544
imp 16545 89
= 4799 3346
= 1056 4920
imp 16548 89
all 16549
imp 16550 89
+ 4925 254
= 17 16552
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 16551 16557
imp 16558 89
imp 16559 89
imp 4915 16560
imp 16561 89
imp 16562 89
imp 386 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
* 59 1189
= 16572 17
imp 16573 89
imp 1156 16574
imp 16575 89
imp 16576 89
imp 4836 16577
imp 16578 89
imp 16579 89
imp 16571 16580
imp 16581 89
imp 16582 89
imp 16547 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16546 16597
imp 16598 89
imp 16542 16599
imp 16600 89
+ 1197 471
= 16602 1331
* 1058 912
s 16604
+ 16605 1
= 16606 4121
imp 16607 89
all 16608
imp 16609 89
+ 4126 16604
= 17 16611
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 16610 16616
imp 16617 89
imp 16618 89
imp 4118 16619
imp 16620 89
imp 16621 89
imp 386 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
= 6575 16312
imp 15497 16631
imp 3381 16632
imp 16630 16633
imp 16603 16634
imp 16601 16635
all 16636
+ 3354 1
= 16638 1524
imp 16639 89
all 16640
imp 16641 89
= 912 0
imp 16642 16643
= 4900 1095
imp 16645 89
all 16646
imp 16647 89
= 4905 4111
= 1056 5133
imp 16650 89
all 16651
imp 16652 89
+ 5138 254
= 17 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
imp 16653 16659
imp 16660 89
imp 16661 89
imp 5130 16662
imp 16663 89
imp 16664 89
imp 386 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
* 59 1094
= 16674 17
imp 16675 89
imp 1156 16676
imp 16677 89
imp 16678 89
imp 4945 16679
imp 16680 89
imp 16681 89
imp 16673 16682
imp 16683 89
imp 16684 89
imp 16649 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 16648 16699
imp 16700 89
imp 16644 16701
imp 16702 89
+ 1331 508
= 16704 1524
imp 10646 1158
imp 4146 16706
imp 11196 16707
imp 16705 16708
imp 16703 16709
all 16710
all 16711
+ 4119 1
= 16713 1095
imp 16714 89
all 16715
imp 16716 89
= 945 0
imp 16717 16718
= 5115 1058
imp 16720 89
all 16721
imp 16722 89
= 5120 4703
s 5940
= 169 16725
imp 16726 89
all 16727
imp 16728 89
imp 16729 410
all 16730
all 16731
s 4908
* 16733 5
s 16734
= 1056 16735
imp 16736 89
all 16737
imp 16738 89
* 1 16735
+ 16740 254
= 17 16741
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16739 16746
imp 16747 89
imp 16748 89
imp 16732 16749
imp 16750 89
imp 16751 89
imp 386 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
all 16758
imp 16759 89
* 59 1057
= 16761 17
imp 16762 89
imp 1156 16763
imp 16764 89
imp 16765 89
imp 5158 16766
imp 16767 89
imp 16768 89
imp 16760 16769
imp 16770 89
imp 16771 89
imp 16724 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16723 16786
imp 16787 89
imp 16719 16788
imp 16789 89
imp 1156 16405
imp 6774 16791
imp 16403 16792
imp 16379 16793
imp 16790 16794
all 16795
all 16796
all 16797
+ 6747 1
= 16799 1058
imp 16800 89
all 16801
imp 16802 89
imp 16803 1038
= 9281 3346
imp 16805 89
all 16806
imp 16807 89
+ 4703 112
= 16809 4917
s 9367
= 169 16811
imp 16812 89
all 16813
imp 16814 89
imp 16815 410
all 16816
all 16817
s 5123
* 16819 5
s 16820
= 1056 16821
imp 16822 89
all 16823
imp 16824 89
* 1 16821
+ 16826 254
= 17 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16825 16832
imp 16833 89
imp 16834 89
imp 16818 16835
imp 16836 89
imp 16837 89
imp 386 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
= 253 16735
imp 16847 89
all 16848
imp 16849 89
+ 16740 127
= 17 16851
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 16850 16856
imp 16857 89
imp 16858 89
imp 16732 16859
imp 16860 89
imp 16861 89
imp 386 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 1162
imp 16871 89
imp 16872 89
imp 16846 16873
imp 16874 89
imp 16875 89
imp 16810 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16808 16890
imp 16891 89
imp 16804 16892
imp 16893 89
imp 9762 1262
imp 16469 16895
imp 16445 16896
imp 16894 16897
all 16898
all 16899
all 16900
all 16901
+ 9735 1
= 16903 471
imp 16904 89
all 16905
imp 16906 89
imp 16907 1038
= 1040 4111
imp 16909 89
all 16910
imp 16911 89
= 1045 4801
v n23
s 16914
= 169 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 410
all 16920
all 16921
s 16725
* 16923 5
s 16924
= 1056 16925
imp 16926 89
all 16927
imp 16928 89
* 1 16925
+ 16930 254
= 17 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
imp 16929 16936
imp 16937 89
imp 16938 89
imp 16922 16939
imp 16940 89
imp 16941 89
imp 386 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 16950 1165
imp 16951 89
imp 16952 89
imp 16913 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16912 16967
imp 16968 89
imp 16908 16969
imp 16970 89
= 1187 3346
imp 16571 1263
imp 16972 16973
imp 16971 16974
all 16975
all 16976
all 16977
all 16978
all 16979
spec 1272 1232 4279
spec 16980 1032 16981
spec 16902 254 16982
spec 16798 127 16983
spec 16712 15910 16984
spec 16637 6129 16985
spec 16536 5 16986
mp 16433 16987 4279
= 16500 1
s 11261
+ 912 254
s 16991
= 16992 193
refl 16990
law 16994
subst 16993 11261 912 4279 16995
+ 127 508
+ 51 16997
= 1 16992
= 16992 1
+ 16997 51
+ 254 912
+ 17002 51
= 17003 1
+ 127 5729
spec 13410 508 13416
+ 127 2920
+ 254 3078
= 17008 2476
refl 17007
law 17010
subst 17009 2920 5729 16123 17011
+ 17002 1
+ 254 4384
= 17013 17014
+ 471 5
+ 17016 1
= 17017 13411
all 17018
spec 23 127 4279
spec 17019 508 17020
spec 17015 51 17021
subst 17004 17007 17005 17012 17022
subst 17004 17005 16998 17006 17023
s 16997
= 1 17003
+ 16997 0
s 17027
+ 17002 0
s 17029
= 17030 193
add0 16997
law 17032
refl 17028
law 17034
subst 17031 17027 16997 17033 17035
addS 16997 0
law 17037
subst 17004 17028 17025 17036 17038
refl 17001
law 17040
subst 17026 17001 17025 17039 17041
spec 5532 127 5533
subst 16993 11261 16997 17043 16995
subst 17000 17025 17001 17042 17044
subst 17000 17001 16998 17024 17045
subst 16999 16990 16998 17046 16995
+ 5729 127
+ 7221 254
= 17049 1
+ 51 11261
+ 51 16991
= 17052 442
refl 17051
law 17054
subst 17053 11261 16997 17043 17055
+ 51 4384
= 7227 17057
spec 8702 508 8703
spec 17058 127 17059
subst 17050 17051 16998 17056 17060
= 16500 13401
refl 16366
law 17063
subst 17062 1032 5729 16139 17064
subst 16989 17048 16998 17061 17065
subst 16989 16998 16990 17047 17066
subst 16989 16990 1232 16996 17067
mp 16367 16988 17068
= 3188 1526
imp 17070 89
all 17071
imp 17072 89
+ 1531 471
= 17 17074
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 17073 17079
imp 17080 89
imp 17081 89
imp 1523 17082
imp 17083 89
imp 17084 89
imp 386 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
imp 1093 6047
imp 17094 89
imp 17095 89
imp 386 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
* 1095 112
s 17105
+ 17106 1
= 17107 3356
imp 17108 89
all 17109
imp 17110 89
+ 3361 17105
= 17 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17111 17117
imp 17118 89
imp 17119 89
imp 3353 17120
imp 17121 89
imp 17122 89
imp 386 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17104 17131
spec 1023 912 4279
spec 17132 112 17133
mp 17093 17134 4279
mp 16365 17069 17135
imp 1523 5893
imp 17137 89
imp 17138 89
imp 386 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
* 1524 112
s 17148
+ 17149 1
= 17150 1966
imp 17151 89
all 17152
imp 17153 89
+ 1971 17148
= 17 17155
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 17154 17160
imp 17161 89
imp 17162 89
imp 1963 17163
imp 17164 89
imp 17165 89
imp 386 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17147 17174
spec 1023 508 4279
spec 17175 17 17176
mp 1358 17177 4279
mp 16338 17136 17178
mp 1818 17179 4279
subst 16311 15914 15910 17180 16307
subst 15912 15914 15907 16310 17181
* 1197 1
= 15908 17183
= 11261 912
imp 9176 16439
imp 4425 16475
imp 17187 89
imp 17188 89
imp 8911 17189
imp 17190 89
imp 17191 89
imp 9182 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 9181 17206
imp 17207 89
imp 17186 17208
imp 17209 89
imp 8989 5706
imp 9044 16577
imp 17212 89
imp 17213 89
imp 9020 17214
imp 17215 89
imp 17216 89
imp 8996 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 8994 17231
imp 17232 89
imp 17211 17233
imp 17234 89
= 16991 945
= 1033 1097
imp 17237 89
all 17238
imp 17239 89
+ 1102 508
= 17 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
imp 17240 17246
imp 17247 89
imp 17248 89
imp 1093 17249
imp 17250 89
imp 17251 89
imp 386 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
* 615 508
= 17261 127
imp 4534 17262
imp 17093 17263
imp 17260 17264
imp 17236 17265
imp 17235 17266
imp 9083 16643
imp 4730 16679
imp 17269 89
imp 17270 89
imp 9113 17271
imp 17272 89
imp 17273 89
imp 9089 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 9088 17288
imp 17289 89
imp 17268 17290
imp 17291 89
+ 945 471
= 17293 1046
= 6733 1060
imp 17295 89
all 17296
imp 17297 89
+ 1065 912
= 17 17299
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
imp 17298 17304
imp 17305 89
imp 17306 89
imp 1055 17307
imp 17308 89
imp 17309 89
imp 386 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
= 1157 254
imp 15497 17319
imp 1122 17320
imp 17318 17321
imp 17294 17322
imp 17292 17323
all 17324
imp 9211 16718
imp 5049 16766
imp 17327 89
imp 17328 89
imp 9241 17329
imp 17330 89
imp 17331 89
imp 9217 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 9216 17346
imp 17347 89
imp 17326 17348
imp 17349 89
+ 1046 508
= 17351 1189
imp 10646 16405
imp 2414 17353
imp 8806 17354
imp 17352 17355
imp 17350 17356
all 17357
all 17358
= 1046 0
imp 9285 17360
* 59 1086
= 17362 17
imp 17363 89
imp 1156 17364
imp 17365 89
imp 17366 89
imp 5260 17367
imp 17368 89
imp 17369 89
imp 9315 17370
imp 17371 89
imp 17372 89
imp 9291 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 9290 17387
imp 17388 89
imp 17361 17389
imp 17390 89
imp 1156 16471
imp 4425 17392
imp 8911 17393
imp 9182 17394
imp 17391 17395
all 17396
all 17397
all 17398
= 9356 1057
imp 17400 89
all 17401
imp 17402 89
imp 17403 1038
= 5933 1086
imp 17405 89
all 17406
imp 17407 89
= 5938 4916
imp 5974 1162
imp 17410 89
imp 17411 89
imp 9401 17412
imp 17413 89
imp 17414 89
imp 17409 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17408 17429
imp 17430 89
imp 17404 17431
imp 17432 89
imp 9044 1262
imp 9020 17434
imp 8996 17435
imp 17433 17436
all 17437
all 17438
all 17439
all 17440
+ 4111 1
= 17442 471
imp 17443 89
all 17444
imp 17445 89
imp 17446 1038
= 1040 1048
imp 17448 89
all 17449
imp 17450 89
= 1045 4695
= 169 16914
imp 17453 89
all 17454
imp 17455 89
imp 17456 410
all 17457
all 17458
* 16725 5
s 17460
= 1056 17461
imp 17462 89
all 17463
imp 17464 89
* 1 17461
+ 17466 254
= 17 17467
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 17465 17472
imp 17473 89
imp 17474 89
imp 17459 17475
imp 17476 89
imp 17477 89
imp 386 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 1165
imp 17487 89
imp 17488 89
imp 17452 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17451 17503
imp 17504 89
imp 17447 17505
imp 17506 89
= 1187 1086
imp 9113 1263
imp 17508 17509
imp 17507 17510
all 17511
all 17512
all 17513
all 17514
all 17515
spec 1272 912 4279
spec 17516 508 17517
spec 17441 471 17518
spec 17399 127 17519
spec 17359 112 17520
spec 17325 17 17521
spec 17267 5 17522
mp 17210 17523 4279
mp 17185 17524 4279
mp 17093 17525 4279
mp 1358 17526 4279
mp 1818 17527 4279
refl 15906
law 17529
subst 17184 14533 112 17528 17530
subst 15909 15910 15907 17182 17531
* 17 15928
* 5 17533
+ 14514 17534
= 1 15908
* 7221 14514
+ 51 945
* 17 10083
* 17538 17539
= 17540 1
* 51 14514
* 912 14514
+ 17542 17543
* 51 17539
* 945 17539
+ 17545 17546
= 17547 1
+ 14514 17543
+ 17539 17546
+ 17539 1
= 17550 17551
= 17546 1
* 912 9995
* 5 17554
* 945 10083
* 17 17556
= 17557 70
= 17556 1
* 17 16174
* 945 508
* 112 17561
= 17562 615
* 1 945
= 5759 17564
spec 66 912 4279
spec 17565 471 17566
refl 17560
law 17568
subst 17563 16174 15928 17567 17569
* 6375 471
* 112 945
* 17572 1
* 112 5759
= 17573 17574
spec 9511 912 9512
spec 17575 471 17576
* 6329 471
* 945 112
* 17579 508
= 17580 6171
spec 17565 17 17566
refl 17578
law 17583
subst 17581 6329 6375 17582 17584
= 1 17580
* 17579 1
* 945 615
= 17587 17588
* 5672 1
* 1046 59
= 17590 17591
all 17592
spec 86 912 4279
spec 17593 17 17594
spec 17589 471 17595
subst 17586 17578 17554 17596 17584
subst 17559 17578 17571 17585 17597
subst 17559 17571 17560 17577 17598
subst 17559 17560 17533 17570 17599
refl 17555
law 17601
subst 17558 17554 17533 17600 17602
* 3493 9995
* 17 945
* 17605 1
* 17 5759
= 17606 17607
spec 6393 912 6394
spec 17608 9995 17609
* 6345 9995
* 945 17
* 17612 10083
* 1 10083
= 17613 17614
spec 17565 5 17566
refl 17611
law 17617
subst 17615 6345 3493 17616 17618
= 1 17613
* 17612 1
* 945 70
= 17621 17622
spec 17593 5 17594
spec 17623 9995 17624
subst 17620 17611 17543 17625 17618
subst 17553 17611 17604 17619 17626
subst 17553 17604 17555 17610 17627
subst 17553 17555 17534 17603 17628
refl 17549
law 17630
subst 17552 17543 17534 17629 17631
+ 1 17546
= 17547 17633
spec 56 14514 4279
refl 17544
law 17636
subst 17634 17542 14514 17635 17637
subst 17548 17549 17535 17632 17638
* 17538 1
+ 55 5759
= 17640 17641
spec 6631 912 6632
spec 17642 14514 17643
subst 17541 17544 17535 17639 17644
* 7221 14533
* 17538 14534
= 17647 17640
= 14534 1
subst 17649 14531 14514 14532 14538
refl 17646
law 17651
subst 17648 14533 14514 17650 17652
* 1 14534
= 15908 17654
= 1197 1
+ 1 945
= 5597 17657
spec 15 912 4279
spec 17658 51 17659
= 1 2967
= 2967 1
+ 945 0
s 17663
= 17664 193
add0 912
law 17666
refl 16126
law 17668
subst 17665 4319 912 17667 17669
addS 912 0
law 17671
subst 17662 16126 1232 17670 17672
refl 3078
law 17674
subst 17661 3078 1232 17673 17675
subst 17656 3078 7221 17660 17676
subst 17655 1232 7221 17677 17530
subst 15909 17646 17537 17653 17678
subst 15909 17537 17535 17645 17679
subst 17536 15906 17535 17680 17530
* 15929 6310
* 508 945
+ 508 17683
* 17684 9487
= 17685 1
* 15928 6310
+ 14587 17687
* 17683 9487
+ 14590 17689
= 17690 1
+ 14514 17687
+ 17539 17689
= 17693 17551
= 17689 1
* 471 6376
* 17 17572
* 508 17697
= 17698 1
* 471 6375
* 5 17700
* 508 17572
* 17 17702
= 17703 70
= 17702 1
* 9995 912
spec 10104 912 10105
* 10134 912
* 10137 945
= 17709 17564
refl 17708
law 17711
subst 17710 10134 9995 10143 17712
= 1 17709
* 10137 1
* 508 615
= 17715 17716
spec 6412 17 6413
spec 17717 912 17718
subst 17714 17708 17700 17719 17712
subst 17705 17708 17706 17713 17720
subst 17705 17706 17533 17707 17721
refl 17701
law 17723
subst 17704 17700 17533 17722 17724
* 2724 6375
spec 6389 6375 6395
* 6397 6375
* 6399 17572
* 1 17572
= 17729 17730
refl 17728
law 17732
subst 17731 6397 2724 6404 17733
= 1 17729
spec 6411 6375 6414
subst 17735 17728 17696 17736 17733
subst 17699 17728 17726 17734 17737
subst 17699 17726 17701 17727 17738
subst 17699 17701 17534 17725 17739
* 471 6317
* 945 9487
* 508 17742
= 17743 6343
= 17742 1
* 17 17579
= 17746 70
refl 6330
law 17748
subst 17747 6329 6375 17582 17749
* 3493 17
spec 17608 17 17609
* 17612 112
= 17753 3523
refl 6346
law 17755
subst 17754 6345 3493 17616 17756
= 1 17753
spec 17623 17 17624
subst 17758 6346 6317 17759 17756
subst 17745 6346 17751 17757 17760
subst 17745 17751 6330 17752 17761
subst 17745 6330 6376 17750 17762
refl 17741
law 17764
subst 17744 6317 6376 17763 17765
* 17683 1
* 508 5759
= 17767 17768
spec 6412 912 6413
spec 17769 6310 17770
subst 17695 17741 17696 17766 17771
subst 17695 17696 17534 17740 17772
refl 17692
law 17774
subst 17694 17687 17534 17773 17775
+ 1 17689
= 17690 17777
refl 17688
law 17779
subst 17778 14587 14514 14616 17780
subst 17691 17692 17535 17776 17781
* 17684 1
+ 6343 17767
= 17783 17784
+ 912 5
* 17786 1
+ 5740 59
= 17787 17788
all 17789
spec 80 471 4279
spec 17790 15928 17791
spec 17785 6310 17792
subst 17686 17688 17535 17782 17793
* 15929 69
* 17684 671
= 17796 17783
refl 17795
law 17798
subst 17797 69 6310 9499 17799
= 15904 14635
= 15885 1
* 7221 471
* 17538 508
= 17804 1
+ 5518 16174
+ 5479 17561
= 17807 1
+ 471 16174
+ 508 17561
= 17810 2384
refl 17809
law 17812
subst 17811 16174 15928 17567 17813
+ 1 17561
= 17807 17815
refl 17806
law 17817
subst 17816 5518 471 5536 17818
subst 17808 17809 15929 17814 17819
spec 17642 471 17643
subst 17805 17806 15929 17820 17821
= 15885 6171
refl 15879
law 17824
subst 17823 1232 7221 17677 17825
subst 17802 17803 15929 17822 17826
* 15879 69
refl 17828
law 17829
subst 17801 15879 15929 17827 17830
subst 15905 17795 17682 17800 17831
subst 15905 17682 17535 17794 17832
subst 15905 17535 15906 17681 17833
subst 15905 15906 15907 17532 17834
subst 15903 69 193 4279 17835
mp 15884 15900 17836
mp 15881 4279 17837
intro 17838
gen 17839
mp 15848 15878 17840
intro 17841
dne 17842
mp 15845 4279 17843
intro 17844
gen 17845
mp 14194 14195 17846
intro 17847
dne 17848
mp 15842 4279 17849
intro 17850
gen 17851
mp 4536 4537 17852
intro 17853
dne 17854
mp 15840 4279 17855
intro 17856
gen 17857
mp 4536 4537 17858
intro 17859
dne 17860
mp 15839 4279 17861
intro 17862
gen 17863
mp 1320 15838 17864
intro 17865
dne 17866
mp 2897 4279 17867
intro 17868
= 263 3630
imp 1599 191
imp 1509 17871
= 3188 17
imp 17873 89
all 17874
imp 17875 89
imp 17876 191
= 25 471
imp 17878 89
all 17879
imp 17880 89
= 1187 945
imp 3222 1285
imp 17883 89
imp 17884 89
imp 17882 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 17881 17899
imp 17900 89
imp 17877 17901
imp 17902 89
imp 17903 191
imp 17876 17904
all 17905
spec 1310 112 4279
spec 17906 17 17907
spec 17872 5 17908
mp 1315 17909 4279
mp 1412 17910 4279
subst 4284 5 0 17911 4288
* 252 0
= 17913 15611
imp 15610 191
imp 1954 17915
= 10982 17
imp 17917 89
all 17918
imp 17919 89
imp 17920 191
= 25 472
imp 17922 89
all 17923
imp 17924 89
= 1187 1197
imp 11016 1285
imp 17927 89
imp 17928 89
imp 17926 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17925 17943
imp 17944 89
imp 17921 17945
imp 17946 89
imp 17947 191
imp 17920 17948
all 17949
spec 1310 275 4279
spec 17950 168 17951
spec 17916 1 17952
= 1950 6
imp 17954 89
all 17955
imp 17956 89
imp 3939 17957
spec 175 275 4279
spec 17958 17 17959
mp 1315 17960 4279
mp 2132 17953 17961
mp 2894 17962 4279
subst 4291 1 0 17963 4311
= 17913 1
* 0 168
= 1 11595
= 11595 1
* 0 7297
spec 49 7297 4279
= 11595 48
refl 17966
law 17972
subst 17971 168 7297 7321 17973
subst 17968 17969 0 17970 17974
subst 17967 17966 0 17975 17973
* 8356 0
mul0 8356
law 17978
= 17913 13912
* 275 0
refl 17981
law 17982
subst 17980 275 8356 8725 17983
subst 17965 17977 0 17979 17984
subst 17965 0 17966 17976 17985
subst 17914 0 1 17964 17986
subst 17870 0 5 17912 17987
mp 2897 4279 17988
intro 17989
mp 15833 17869 17990
intro 17991
dne 17992
intro 17993
intro 17994
gen 17995
gen 17996
gen 17997
gen 17998
mp 2903 15832 17999
intro 18000
imp 3492 89
all 18002
imp 18003 89
imp 2870 18004
all 18005
imp 2753 89
all 18007
imp 18008 89
ind 2870
spec 18007 51 4279
spec 2802 1 4279
mp 2802 18011 18012
intro 18013
mp 18009 18010 18014
imp 3565 89
all 18016
imp 18017 89
spec 18016 6347 4279
s 15003
+ 18020 1
= 18021 3450
imp 18022 89
all 18023
imp 18024 89
+ 3455 15003
= 17 18026
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 18025 18031
imp 18032 89
imp 18033 89
imp 3554 18034
imp 18035 89
imp 18036 89
imp 386 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 3522 18045
imp 905 4025
all 18047
all 18048
imp 18049 983
imp 18050 89
imp 18051 89
imp 386 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 476 4025
all 18061
all 18062
= 11765 482
imp 18064 89
all 18065
imp 18066 89
+ 487 10083
= 17 18068
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 18067 18073
imp 18074 89
imp 18075 89
imp 18063 18076
imp 18077 89
imp 18078 89
imp 386 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18060 18087
all 18088
spec 2866 17 4279
spec 18089 5 18090
spec 18046 1 18091
mp 2833 18092 4279
mp 2863 18019 18093
intro 18094
mp 18018 4279 18095
intro 18096
gen 18097
mp 2869 4279 18098
intro 18099
dne 18100
intro 18101
gen 18102
mp 18006 18015 18103
gen 18104
mp 2872 18001 18105
intro 18106
s 15919
+ 18108 1
= 18109 3888
imp 18110 89
all 18111
imp 18112 89
+ 3893 15919
= 17 18114
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
imp 18113 18119
imp 18120 89
imp 18121 89
imp 4190 18122
imp 18123 89
imp 18124 89
imp 386 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
= 7 695
imp 18134 89
all 18135
imp 18136 89
* 1 695
+ 18138 5
= 471 18139
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
imp 18137 18144
imp 18145 89
imp 18146 321
imp 3882 18147
all 18148
all 18149
imp 18150 89
imp 18121 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
all 18157
imp 825 321
imp 3286 18159
all 18160
all 18161
imp 18162 89
imp 11698 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
= 945 914
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
imp 911 18176
imp 18177 89
imp 18178 321
imp 905 18179
all 18180
all 18181
imp 18182 89
imp 901 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
all 18191
all 18192
spec 937 5 4279
spec 18193 1 18194
spec 935 275 18195
spec 18171 9482 18196
s 15928
+ 18198 1
= 18199 3292
imp 18200 89
all 18201
imp 18202 89
+ 3297 15928
= 17 18204
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 18203 18209
imp 18210 89
imp 18211 89
imp 11675 18212
imp 18213 89
imp 18214 89
imp 386 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 4053 11729
all 18224
all 18225
s 17683
+ 18227 1
= 18228 4059
imp 18229 89
all 18230
imp 18231 89
+ 4064 17683
= 17 18233
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
imp 18232 18238
imp 18239 89
imp 18240 89
imp 18226 18241
imp 18242 89
imp 18243 89
imp 386 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
= 112 379
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 377 18257
imp 18258 89
= 254 11664
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 11663 18264
imp 18265 89
imp 12174 18266
imp 3286 18267
all 18268
all 18269
= 112 18204
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18203 18275
imp 18276 89
imp 18277 89
imp 18270 18278
imp 18279 89
imp 18280 89
imp 18259 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
spec 18250 5 4279
spec 18284 1 4279
s 10136
= 371 18289
imp 18290 89
all 18291
imp 18292 89
* 1 18289
+ 18294 51
= 127 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
imp 18293 18300
imp 18301 89
= 442 472
imp 18303 89
all 18304
imp 18305 89
= 442 1032
imp 18307 89
all 18308
imp 18309 89
* 51 127
s 18311
= 7 18312
imp 18313 89
all 18314
imp 18315 89
* 1 18312
+ 18317 5
= 254 18318
imp 18319 89
all 18320
imp 18321 89
imp 18322 89
imp 18316 18323
imp 18324 89
= 7 12237
imp 18326 89
all 18327
imp 18328 89
+ 12242 5
= 112 18330
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
imp 18329 18335
imp 18336 89
imp 18325 18337
imp 18310 18338
spec 18149 0 4279
spec 18339 51 18340
spec 446 254 4279
mp 18306 18341 18342
mp 18302 18343 4279
mp 386 4279 18344
= 5 508
imp 18346 89
* 394 254
s 18348
= 4012 18349
imp 18350 89
all 18351
imp 18352 89
* 1 18349
+ 18354 4010
= 471 18355
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 18353 18360
imp 18361 89
+ 394 1
= 18363 1232
imp 18364 89
all 18365
imp 18366 89
+ 12290 1
= 18368 1197
imp 18369 89
all 18370
imp 18371 89
* 12290 471
s 18373
= 7 18374
imp 18375 89
all 18376
imp 18377 89
* 1 18374
+ 18379 5
= 508 18380
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 18378 18385
imp 18386 89
* 12290 127
s 18388
= 7 18389
imp 18390 89
all 18391
imp 18392 89
* 1 18389
+ 18394 5
= 254 18395
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
imp 18393 18400
imp 18401 89
imp 18387 18402
imp 18372 18403
imp 921 18146
imp 4053 18405
all 18406
spec 18407 6 4279
spec 18404 5741 18408
= 18368 6
imp 18410 89
all 18411
imp 18412 89
imp 12335 18413
spec 175 6 4279
spec 18414 508 18415
mp 1126 18416 4279
mp 18367 18409 18417
= 414 945
imp 18419 89
all 18420
imp 18421 89
* 275 471
s 18423
= 7 18424
imp 18425 89
all 18426
imp 18427 89
* 1 18424
+ 18429 5
= 508 18430
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 18428 18435
imp 18436 89
= 11659 18374
imp 18438 89
all 18439
imp 18440 89
+ 18379 6285
= 508 18442
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
imp 18441 18447
imp 18448 89
imp 18437 18449
imp 18422 18450
* 394 508
s 18452
= 11716 18453
imp 18454 89
all 18455
imp 18456 89
* 1 18453
+ 18458 11714
= 912 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18457 18464
imp 18465 89
imp 921 18466
imp 1228 18467
all 18468
spec 18469 5 4279
spec 18451 1 18470
mp 1126 18471 4279
all 18407
imp 2072 955
all 18474
all 18475
= 414 1197
imp 18477 89
all 18478
imp 18479 89
imp 362 18437
imp 18480 18481
imp 18476 18482
* 168 945
s 18484
= 7 18485
imp 18486 89
all 18487
imp 18488 89
* 1 18485
+ 18490 5
= 1046 18491
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 18489 18496
imp 18497 89
imp 18498 921
imp 1893 18499
all 18500
all 18501
imp 18146 921
imp 4053 18503
imp 18502 18504
all 18505
* 168 1046
s 18507
= 7 18508
imp 18509 89
all 18510
imp 18511 89
* 1 18508
+ 18513 5
= 1189 18514
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
imp 18512 18519
imp 18520 89
imp 18521 954
imp 810 18522
all 18523
all 18524
imp 825 954
imp 962 18526
imp 18525 18527
all 18528
all 18529
* 168 1189
s 18531
= 7 18532
imp 18533 89
all 18534
imp 18535 89
* 1 18532
+ 18537 5
= 1094 18538
imp 18539 89
all 18540
imp 18541 89
imp 18542 89
imp 18536 18543
imp 18544 89
= 1046 818
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
imp 816 18550
imp 18551 89
imp 18545 18552
imp 810 18553
all 18554
all 18555
= 912 866
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
imp 864 18561
imp 18562 89
imp 18563 18498
imp 962 18564
imp 18556 18565
all 18566
all 18567
all 18568
* 168 1094
s 18570
= 7 18571
imp 18572 89
all 18573
imp 18574 89
* 1 18571
+ 18576 5
= 1057 18577
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 18575 18582
imp 18583 89
imp 18584 825
imp 810 18585
all 18586
all 18587
imp 969 18521
imp 962 18589
imp 18588 18590
all 18591
all 18592
all 18593
all 18594
= 1086 947
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
imp 944 18600
imp 18601 89
imp 18602 825
imp 810 18603
all 18604
all 18605
= 1094 818
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
imp 816 18611
imp 18612 89
imp 969 18613
imp 962 18614
imp 18606 18615
all 18616
all 18617
all 18618
all 18619
all 18620
spec 978 254 4279
spec 18621 127 18622
spec 18595 112 18623
spec 18569 17 18624
spec 18530 1032 18625
spec 18506 5 18626
spec 18483 1 18627
mp 18473 18628 4279
mp 3882 18629 4279
mp 321 18630 4279
mp 18146 18472 18631
mp 18362 18418 18632
intro 18633
imp 6945 89
imp 18635 12335
imp 121 18636
spec 210 5 4279
spec 18637 508 18638
= 414 6
imp 18640 89
all 18641
imp 18642 89
imp 18643 121
spec 629 5 4279
spec 18644 508 18645
mp 3882 18646 4279
mp 8781 18639 18647
mp 18347 18648 4279
mp 1126 18634 18649
mp 4024 4279 18650
intro 18651
* 17 1046
s 18653
+ 18654 1
s 6
* 18656 127
s 18657
= 18655 18658
imp 18659 89
all 18660
imp 18661 89
* 1 18658
+ 18663 18653
= 254 18664
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18662 18669
imp 18670 89
subst 4284 5 508 4279 4288
* 2076 127
s 18673
= 11659 18674
imp 18675 89
all 18676
imp 18677 89
* 1 18674
+ 18679 6285
= 254 18680
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
imp 18678 18685
imp 18686 89
s 15910
= 7 18688
imp 18689 89
all 18690
imp 18691 89
* 1 18688
+ 18693 5
= 127 18694
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
imp 18692 18699
imp 18700 89
= 1033 18688
imp 18702 89
all 18703
imp 18704 89
+ 18693 508
= 127 18706
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 18705 18711
imp 18712 89
s 15911
= 6733 18714
imp 18715 89
all 18716
imp 18717 89
* 1 18714
+ 18719 912
= 254 18720
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 18718 18725
imp 18726 89
= 7 18714
imp 18728 89
all 18729
imp 18730 89
+ 18719 5
= 254 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18731 18737
imp 18738 89
= 508 1
imp 18739 18740
imp 18727 18741
= 169 16313
imp 18743 89
all 18744
imp 18745 89
* 1 16313
+ 18747 17
= 471 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 18746 18753
imp 18754 89
= 7 16313
imp 18756 89
all 18757
imp 18758 89
+ 18747 5
= 471 18760
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 18759 18765
imp 18766 89
imp 18767 104
imp 18755 18768
all 18769
= 169 18424
imp 18771 89
all 18772
imp 18773 89
+ 18429 17
= 508 18775
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 18774 18780
imp 18781 89
imp 18437 104
imp 18782 18783
all 18784
all 18785
= 912 343
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 341 18791
imp 18792 89
= 912 355
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 354 18798
imp 18799 89
imp 18800 104
imp 18793 18801
all 18802
all 18803
all 18804
spec 368 112 4279
spec 18805 17 18806
spec 18786 508 18807
spec 18770 471 18808
spec 18742 1 18809
= 1033 15085
imp 18811 89
all 18812
imp 18813 89
* 1 15085
+ 18815 508
= 471 18816
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 18814 18821
imp 18822 89
= 6733 1232
imp 18824 89
all 18825
imp 18826 89
= 8867 1197
imp 18828 89
all 18829
imp 18830 89
= 7 15165
imp 18832 89
all 18833
imp 18834 89
* 1 15165
+ 18836 5
= 508 18837
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
imp 18835 18842
imp 18843 89
imp 18844 18739
imp 18831 18845
spec 18407 508 4279
spec 18846 471 18847
spec 92 1032 4279
mp 18827 18848 18849
mp 18823 18850 4279
mp 18713 18810 18851
= 169 739
imp 18853 89
all 18854
imp 18855 89
* 1 739
+ 18857 17
= 254 18858
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 18856 18863
imp 18864 89
subst 18865 5 508 4279 4279
mp 18701 18852 18866
subst 18687 471 1 18867 4279
subst 18671 508 5 18672 18868
mp 4024 4279 18869
intro 18870
mp 18347 18652 18871
intro 18872
dne 18873
intro 18874
intro 18875
gen 18876
gen 18877
mp 4190 4279 18878
mp 18121 18879 4279
intro 18880
mp 18124 18345 18881
intro 18882
mp 18127 18288 18883
intro 18884
mp 18286 18287 18885
intro 18886
intro 18887
mp 18150 4279 4279
intro 18889
intro 18890
mp 18152 4279 18891
intro 18892
dne 18893
mp 18150 18888 18894
intro 18895
mp 18121 4279 4279
intro 18897
intro 18898
mp 18152 4279 18899
intro 18900
dne 18901
mp 18121 18896 18902
intro 18903
mp 18153 18904 4279
mp 18252 4279 18905
intro 18906
gen 18907
mp 18155 4279 18908
intro 18909
dne 18910
mp 18223 4279 18911
intro 18912
gen 18913
mp 18158 18197 18914
intro 18915
dne 18916
intro 18917
mp 901 4279 4279
intro 18919
intro 18920
mp 2823 4279 18921
intro 18922
dne 18923
mp 901 18918 18924
intro 18925
mp 2822 4279 4279
intro 18927
intro 18928
mp 2823 4279 18929
intro 18930
dne 18931
mp 2822 18926 18932
intro 18933
mp 2824 4279 4279
intro 18935
intro 18936
mp 2826 4279 18937
intro 18938
dne 18939
mp 2824 18934 18940
intro 18941
mp 2826 4279 12580
intro 18943
dne 18944
mp 386 18942 18945
intro 18946
mp 2827 18947 4279
mp 18133 4279 18948
intro 18949
gen 18950
mp 2829 4279 18951
intro 18952
dne 18953
mp 11644 4279 18954
intro 18955
gen 18956
mp 2832 4279 18957
intro 18958
dne 18959
intro 18960
gen 18961
gen 18962
gen 18963
mp 2867 18107 18964
intro 18965
= 51 379
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
imp 377 18971
imp 18972 89
= 51 314
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 312 18978
imp 18979 89
s 8949
+ 18981 1
= 18982 396
imp 18983 89
all 18984
imp 18985 89
+ 401 8949
= 51 18987
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 18986 18992
imp 18993 89
imp 18980 18994
imp 390 18995
all 18996
all 18997
imp 18973 89
imp 18998 18999
imp 19000 89
imp 19001 89
imp 18973 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
spec 2800 51 4279
* 51 51
s 19009
= 371 19010
imp 19011 89
all 19012
imp 19013 89
* 1 19010
+ 19015 51
= 51 19016
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
imp 19014 19021
imp 19022 89
* 168 51
s 19024
= 7 19025
imp 19026 89
all 19027
imp 19028 89
* 1 19025
+ 19030 5
= 51 19031
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 19029 19036
imp 19037 89
s 3566
+ 19039 1
* 394 51
s 19041
= 19040 19042
imp 19043 89
all 19044
imp 19045 89
* 1 19042
+ 19047 3566
= 51 19048
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 19046 19053
imp 19054 89
imp 19038 19055
imp 390 19056
all 19057
all 19058
imp 19023 89
imp 19059 19060
imp 19061 89
imp 19062 89
imp 19023 19063
imp 19064 89
spec 19005 51 4279
+ 370 0
= 19067 19010
spec 19012 0 4279
= 19067 1
+ 51 51
= 1 19010
= 19010 1
= 1 19071
= 19071 1
+ 51 0
s 19076
= 19077 193
add0 51
law 19079
refl 19077
law 19081
subst 19078 19076 51 19080 19082
addS 51 0
law 19084
subst 19075 19077 370 19083 19085
refl 19071
law 19087
subst 19074 19071 370 19086 19088
= 19010 193
refl 19010
law 19091
subst 19090 19009 51 4313 19092
subst 19073 370 19071 19089 19093
subst 19072 19010 19071 19094 19092
+ 19071 0
add0 19071
law 19097
= 19067 12754
refl 19067
law 19100
subst 19099 370 19071 19089 19101
subst 19070 19096 19071 19098 19102
subst 19070 19071 19010 19095 19103
mp 19068 19069 19104
intro 19105
mp 19014 4279 19106
* 0 19010
+ 19108 51
= 51 19109
spec 19018 0 4279
= 1 19109
= 19109 1
+ 0 51
spec 3 51 4279
= 19109 12708
= 19108 1
* 0 19071
spec 49 19071 4279
= 19108 48
refl 19108
law 19121
subst 19120 19010 19071 19094 19122
subst 19117 19118 0 19119 19123
refl 19109
law 19125
subst 19116 19108 0 19124 19126
subst 19113 19114 51 19115 19127
subst 19112 19109 51 19128 19126
mp 19110 19111 19129
intro 19130
mp 19020 19107 19131
intro 19132
mp 19023 4279 19133
= 169 17
imp 19135 89
all 19136
imp 19137 89
spec 181 5 4279
= 2 17
imp 19140 89
all 19141
imp 19142 89
= 414 0
imp 19144 89
all 19145
imp 19146 89
imp 97 12335
imp 19147 19148
spec 12348 0 12349
spec 19149 5 19150
mp 390 19151 4279
spec 97 5 4279
mp 19143 19152 19153
mp 19138 19139 19154
intro 19155
dne 19156
intro 19157
intro 19158
gen 19159
gen 19160
mp 19059 4279 19161
mp 19023 19162 19133
intro 19163
mp 19062 19134 19164
intro 19165
mp 19065 19066 19166
intro 19167
mp 19007 19008 19168
intro 19169
gen 19170
mp 2803 18966 19171
intro 19172
spec 1027 1 4279
imp 3433 89
all 19175
imp 19176 89
imp 2355 89
all 19178
= 442 1322
imp 19180 89
all 19181
imp 19182 89
+ 254 17
= 442 19184
imp 19183 19185
+ 1322 1
= 19187 51
imp 19188 89
all 19189
imp 19190 89
imp 19191 191
imp 19192 89
imp 19186 19193
imp 19194 89
imp 19195 2237
imp 19196 89
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
spec 2246 17 4279
spec 19203 5 19204
imp 2444 1752
imp 19206 89
imp 19207 89
imp 1259 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
= 671 59
imp 19220 89
imp 2597 19221
imp 19222 89
imp 19223 89
imp 1818 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
spec 19217 59 4279
= 1056 1131
imp 19234 89
all 19235
imp 19236 89
+ 1136 254
= 17 19238
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
imp 19237 19243
imp 19244 89
imp 19245 89
imp 1129 19246
imp 19247 89
imp 19248 89
imp 386 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
= 69 70
imp 19258 89
imp 2536 19259
imp 19260 89
imp 19261 89
imp 19257 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
spec 19230 5 4279
= 59 59
imp 19269 89
imp 2355 19270
imp 19271 89
imp 19272 89
imp 577 19273
imp 19274 89
spec 19265 1 4279
mp 577 4279 4279
mp 2355 4279 4279
mp 19269 19278 4317
intro 19279
mp 19272 19277 19280
intro 19281
mp 19275 19276 19282
intro 19283
mp 19267 19268 19284
intro 19285
mp 19232 19233 19286
intro 19287
mp 19219 4279 19288
intro 19289
gen 19290
mp 19179 19205 19291
intro 19292
dne 19293
mp 19177 4279 19294
intro 19295
gen 19296
mp 1026 19174 19297
intro 19298
dne 19299
gen 19300
gen 19301
mp 2772 19173 19302
intro 19303
= 5 51
= 17 51
= 253 12237
imp 19307 89
all 19308
imp 19309 89
+ 12242 127
= 112 19311
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
imp 19310 19316
imp 19317 89
imp 18337 4277
imp 19318 19319
= 169 18289
imp 19321 89
all 19322
imp 19323 89
+ 18294 17
= 127 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19324 19330
imp 19331 89
= 7 18289
imp 19333 89
all 19334
imp 19335 89
+ 18294 5
= 127 19337
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
imp 19336 19342
imp 19343 89
imp 19344 104
imp 19332 19345
all 19346
= 471 343
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 341 19352
imp 19353 89
= 471 355
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
imp 354 19359
imp 19360 89
imp 19361 104
imp 19354 19362
all 19363
all 19364
all 19365
spec 368 5 4279
spec 19366 1 19367
spec 366 0 19368
spec 19347 17 19369
spec 19320 51 19370
mp 426 19371 4279
mp 386 19372 4279
intro 19373
mp 426 4279 4279
intro 19375
intro 19376
mp 2743 4279 19377
intro 19378
dne 19379
mp 426 19374 19380
intro 19381
mp 2742 4279 4279
intro 19383
intro 19384
mp 2743 4279 19385
intro 19386
dne 19387
mp 2742 19382 19388
intro 19389
mp 2744 4279 4279
intro 19391
intro 19392
mp 2746 4279 19393
intro 19394
dne 19395
mp 2744 19390 19396
intro 19397
mp 2746 4279 12580
intro 19399
dne 19400
mp 386 19398 19401
intro 19402
mp 2747 19403 4279
mp 19306 4279 19404
intro 19405
gen 19406
mp 2749 4279 19407
intro 19408
dne 19409
mp 19305 4279 19410
intro 19411
gen 19412
mp 2752 4279 19413
intro 19414
dne 19415
intro 19416
gen 19417
gen 19418
mp 2756 19304 19419
intro 19420
imp 792 599
= 113 51
imp 19423 89
all 19424
imp 19425 89
imp 19426 191
imp 19427 89
imp 19422 19428
imp 19429 89
imp 19430 89
all 19431
= 25 127
imp 19433 89
all 19434
imp 19435 89
imp 19436 638
= 128 17
imp 19438 89
all 19439
imp 19440 89
imp 19441 191
imp 19442 89
imp 19437 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
spec 243 5 4279
spec 19448 51 19449
imp 19147 191
= 2 112
imp 19452 89
all 19453
imp 19454 89
= 1627 471
imp 1224 1730
imp 19457 89
imp 19458 89
imp 19456 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19455 19473
imp 19474 89
imp 19451 19475
imp 19476 89
imp 19477 2599
imp 19478 89
imp 19479 89
imp 1686 19480
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
spec 1765 1 4279
spec 1764 5 19489
= 442 7309
imp 19491 89
all 19492
imp 19493 89
= 442 7307
imp 19494 19495
+ 7309 1
= 19497 51
imp 19498 89
all 19499
imp 19500 89
imp 19501 191
imp 19502 89
imp 19496 19503
imp 19504 89
imp 4229 89
all 19506
imp 19507 89
imp 19508 2663
+ 4228 1
= 19510 51
imp 19511 89
all 19512
imp 19513 89
imp 19514 191
imp 19515 89
imp 19509 19516
imp 19517 89
imp 19518 2704
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
imp 19523 2599
imp 19524 89
imp 19525 89
imp 1686 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
imp 2668 89
all 19535
imp 19536 89
imp 19537 19491
+ 2667 1
= 19539 51
imp 19540 89
all 19541
imp 19542 89
imp 19543 191
imp 19544 89
imp 19538 19545
imp 19546 89
imp 19477 1470
imp 19548 89
imp 19549 89
imp 1686 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19547 19558
imp 4255 19559
imp 4338 2599
imp 19561 89
imp 19562 89
imp 1686 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 2678 19488
imp 19571 19572
all 19573
= 442 17293
imp 19575 89
all 19576
imp 19577 89
= 442 16991
imp 19578 19579
+ 17293 1
= 19581 51
imp 19582 89
all 19583
imp 19584 89
imp 19585 191
imp 19586 89
imp 19580 19587
imp 19588 89
imp 19589 2592
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 2599
imp 19595 89
imp 19596 89
imp 1818 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
imp 19602 89
all 19603
imp 19604 89
imp 19195 2655
imp 19605 19606
all 19607
all 19608
spec 2660 17 4279
spec 19609 0 19610
spec 19574 5 19611
spec 19560 1 19612
mp 19534 19613 4279
imp 606 13594
= 8 51
imp 19616 89
all 19617
imp 19618 89
imp 19619 1316
imp 19620 89
imp 19615 19621
imp 19622 89
= 1 7309
refl 7307
law 19625
subst 19624 7307 17 7313 19626
subst 19623 17 7307 19627 4279
mp 19505 19614 19628
mp 19488 19490 19629
mp 19305 4279 19630
intro 19631
gen 19632
mp 19432 19450 19633
intro 19634
dne 19635
intro 19636
gen 19637
gen 19638
mp 2723 19421 19639
intro 19640
= 253 471
imp 19642 89
all 19643
imp 19644 89
imp 19645 191
= 1040 127
imp 19647 89
all 19648
imp 19649 89
= 1045 508
imp 1358 1447
imp 19652 89
imp 19653 89
imp 19651 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
imp 19650 19668
imp 19669 89
imp 19646 19670
imp 19671 89
imp 19672 1470
imp 19673 89
imp 19674 89
imp 1259 19675
imp 19676 89
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 2597 89
all 19684
imp 13363 2237
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
spec 2246 127 4279
spec 19693 112 19694
= 1056 508
imp 19696 89
all 19697
imp 19698 89
imp 19699 191
= 2384 254
imp 19701 89
all 19702
imp 19703 89
= 2389 912
imp 1551 7723
imp 19706 89
imp 19707 89
imp 19705 19708
imp 19709 89
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19704 19722
imp 19723 89
imp 19700 19724
imp 19725 89
imp 19726 5803
imp 19727 89
imp 19728 89
imp 1382 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
= 127 70
imp 19738 89
imp 19672 19739
imp 19740 89
imp 19741 89
imp 1794 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
spec 19735 5 4279
spec 19745 1 4279
mp 1818 4279 4279
= 7297 1992
imp 2460 19751
imp 2466 2283
imp 19753 89
imp 19752 19754
imp 19755 89
imp 2382 2283
imp 1662 14667
imp 19758 89
imp 19759 89
imp 2390 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 2388 19774
imp 19775 89
imp 19757 19776
imp 19777 89
imp 19778 89
imp 2378 19779
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
imp 2557 2591
imp 19784 19785
imp 4382 2283
imp 1662 9621
imp 19788 89
imp 19789 89
imp 4390 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 4388 19804
imp 19805 89
imp 19787 19806
imp 19807 89
imp 19808 89
imp 4378 19809
imp 19810 89
imp 19811 89
all 19812
imp 19813 89
imp 2378 2438
imp 19814 19815
all 19816
+ 1046 127
= 442 19818
imp 19819 89
all 19820
imp 19821 89
= 442 1045
imp 19822 19823
+ 19818 1
= 19825 51
imp 19826 89
all 19827
imp 19828 89
imp 19829 191
imp 19830 89
imp 19824 19831
imp 19832 89
imp 19833 2316
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19823 89
all 19839
imp 19840 89
+ 912 17
= 442 19842
imp 19841 19843
+ 1045 1
= 19845 51
imp 19846 89
all 19847
imp 19848 89
imp 19849 191
imp 19850 89
imp 19844 19851
imp 19852 89
imp 19853 2236
imp 19838 19854
all 19855
all 19856
spec 2326 254 4279
spec 19857 127 19858
spec 19817 1 19859
spec 19786 17 19860
mp 2597 19861 4279
mp 19756 19862 4279
mp 2644 4279 19863
imp 4455 5803
imp 19865 89
imp 19866 89
imp 1382 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 13517 5850
imp 19876 89
imp 19877 89
imp 1575 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 2444 19738
imp 1794 19887
imp 19886 19888
imp 4760 4868
imp 19890 89
imp 19891 89
imp 2506 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 4455 5802
imp 1382 19901
imp 19900 19902
all 19903
imp 5079 1470
imp 19905 89
imp 19906 89
imp 1122 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 13517 1600
imp 1575 19916
imp 19915 19917
all 19918
all 19919
+ 1057 508
= 442 19921
imp 19922 89
all 19923
imp 19924 89
+ 1094 471
= 442 19926
imp 19925 19927
+ 19921 1
= 19929 51
imp 19930 89
all 19931
imp 19932 89
imp 19933 191
imp 19934 89
imp 19928 19935
imp 19936 89
imp 19937 2439
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 1470
imp 19943 89
imp 19944 89
imp 1259 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
all 19951
imp 19952 89
+ 1189 254
= 442 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 19819
+ 19954 1
= 19960 51
imp 19961 89
all 19962
imp 19963 89
imp 19964 191
imp 19965 89
imp 19959 19966
imp 19967 89
imp 19968 2531
imp 19969 89
imp 19970 89
all 19971
imp 19972 89
imp 19973 1600
imp 1505 19974
imp 19953 19975
all 19976
all 19977
all 19978
spec 2543 254 4279
spec 19979 127 19980
spec 19920 112 19981
spec 19904 5 19982
spec 19889 1 19983
mp 19875 19984 4279
mp 1818 19985 4279
mp 2597 19986 4279
mp 2598 19864 19987
intro 19988
mp 2646 19750 19989
intro 19990
mp 2649 19749 19991
intro 19992
mp 19747 19748 19993
intro 19994
mp 19737 4279 19995
intro 19996
gen 19997
mp 19685 19695 19998
intro 19999
dne 20000
mp 19683 4279 20001
intro 20002
gen 20003
mp 14194 14195 20004
intro 20005
dne 20006
intro 20007
intro 20008
gen 20009
gen 20010
gen 20011
gen 20012
mp 2661 19641 20013
intro 20014
= 64 4538
= 3188 1234
imp 20017 89
all 20018
imp 20019 89
+ 1239 471
= 17 20021
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 20020 20026
imp 20027 89
imp 20028 89
imp 1231 20029
imp 20030 89
imp 20031 89
imp 386 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 15497 6945
imp 1224 20041
imp 10646 104
imp 1575 20043
all 20044
spec 581 254 4279
spec 20045 5 20046
spec 20042 112 20047
mp 1259 20048 4279
mp 20040 20049 4279
subst 4284 5 112 20050 4288
= 7612 4538
imp 2382 7428
imp 2414 9692
imp 20054 89
imp 20055 89
imp 1662 20056
imp 20057 89
imp 20058 89
imp 2390 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
imp 2388 20073
imp 20074 89
imp 20053 20075
imp 20076 89
imp 20077 89
imp 2378 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 4455 104
imp 19814 20084
imp 13481 2283
imp 9044 2291
imp 20087 89
imp 20088 89
imp 1662 20089
imp 20090 89
imp 20091 89
imp 13487 20092
imp 20093 89
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
all 20101
imp 20102 89
imp 20103 89
all 20104
imp 20105 89
imp 13486 20106
imp 20107 89
imp 20086 20108
imp 20109 89
imp 20110 89
imp 13477 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
imp 13517 104
imp 20116 20117
all 20118
+ 1189 127
= 442 20120
imp 20121 89
all 20122
imp 20123 89
= 442 2389
imp 20124 20125
+ 20120 1
= 20127 51
imp 20128 89
all 20129
imp 20130 89
imp 20131 191
imp 20132 89
imp 20126 20133
imp 20134 89
imp 20135 2316
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
imp 20135 2350
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20145 104
imp 20140 20146
all 20147
all 20148
spec 2360 471 4279
spec 20149 254 20150
spec 20119 1 20151
spec 20085 17 20152
mp 2444 20153 4279
mp 20083 20154 4279
subst 4291 1 17 20155 4311
refl 671
law 20157
subst 20052 17 1 20156 20158
subst 20016 112 5 20051 20159
subst 14328 59 671 20160 4279
intro 20161
mp 1469 4279 4279
intro 20163
intro 20164
mp 2445 4279 20165
intro 20166
dne 20167
mp 1469 20162 20168
intro 20169
mp 2444 4279 4279
intro 20171
intro 20172
mp 2445 4279 20173
intro 20174
dne 20175
mp 2444 20170 20176
intro 20177
mp 2446 4279 4279
intro 20179
intro 20180
mp 2448 4279 20181
intro 20182
dne 20183
mp 2446 20178 20184
intro 20185
mp 1259 4279 4279
intro 20187
intro 20188
mp 2448 4279 20189
intro 20190
dne 20191
mp 1259 20186 20192
intro 20193
mp 2449 20194 4279
mp 8833 4279 20195
intro 20196
gen 20197
mp 2451 4279 20198
intro 20199
dne 20200
mp 8770 4279 20201
intro 20202
gen 20203
mp 2454 4279 20204
intro 20205
dne 20206
intro 20207
intro 20208
intro 20209
gen 20210
gen 20211
gen 20212
gen 20213
gen 20214
mp 2544 20015 20215
intro 20216
imp 810 7428
= 2481 254
imp 1794 10960
imp 20220 89
imp 20221 89
imp 20219 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 14146 20236
imp 20237 89
imp 20218 20238
imp 20239 89
imp 810 191
imp 1794 2623
imp 20242 89
imp 20243 89
imp 20219 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 14146 20258
imp 20259 89
imp 20241 20260
imp 20261 89
imp 20262 4277
imp 20240 20263
imp 8484 1316
imp 1224 2570
imp 20266 89
imp 20267 89
imp 8490 20268
imp 20269 89
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 8489 20282
imp 20283 89
imp 20265 20284
imp 20285 89
imp 8511 104
imp 20286 20287
all 20288
spec 1442 1 4279
spec 1441 112 20290
spec 20289 17 20291
spec 20264 5 20292
mp 2315 20293 4279
imp 2474 2283
imp 2506 2291
imp 20296 89
imp 20297 89
imp 1662 20298
imp 20299 89
imp 20300 89
imp 2482 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
all 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
imp 2480 20315
imp 20316 89
imp 20295 20317
imp 20318 89
imp 20319 89
imp 2470 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 2561 7428
imp 1122 9692
imp 20327 89
imp 20328 89
imp 1662 20329
imp 20330 89
imp 20331 89
imp 2567 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 2566 20346
imp 20347 89
imp 20326 20348
imp 20349 89
imp 20350 89
imp 2557 20351
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
imp 2470 20319
imp 20356 20357
all 19786
imp 4475 89
all 20360
imp 20361 89
imp 20362 13348
+ 4474 1
= 20364 51
imp 20365 89
all 20366
imp 20367 89
imp 20368 191
imp 20369 89
imp 20363 20370
imp 20371 89
imp 20372 2316
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
imp 13363 2236
imp 20377 20378
all 20379
all 20380
spec 2326 127 4279
spec 20381 112 20382
spec 20359 5 20383
spec 20358 1 20384
mp 20325 20385 4279
mp 2278 20386 4279
mp 2349 20294 20387
intro 20388
mp 2315 4279 4279
intro 20390
intro 20391
mp 2317 4279 20392
intro 20393
dne 20394
mp 2315 20389 20395
intro 20396
mp 2278 4279 4279
intro 20398
intro 20399
mp 2317 4279 20400
intro 20401
dne 20402
mp 2278 20397 20403
intro 20404
mp 2318 20405 4279
mp 37 4279 20406
intro 20407
gen 20408
mp 2320 4279 20409
intro 20410
dne 20411
intro 20412
intro 20413
gen 20414
gen 20415
gen 20416
gen 20417
mp 2361 20217 20418
intro 20419
= 169 127
imp 20421 89
all 20422
imp 20423 89
imp 20424 2283
= 1515 254
imp 1794 2294
imp 20427 89
imp 20428 89
imp 20426 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
all 20435
imp 20436 89
imp 20437 89
all 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 19441 20443
imp 20444 89
imp 20425 20445
imp 20446 89
imp 2474 7428
imp 1662 10960
imp 20449 89
imp 20450 89
imp 2482 20451
imp 20452 89
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
imp 20462 89
all 20463
imp 20464 89
imp 2480 20465
imp 20466 89
imp 20448 20467
imp 20468 89
= 6627 1769
imp 2268 20470
imp 2274 1316
imp 20472 89
imp 20471 20473
imp 20474 89
= 6627 1992
imp 2460 20476
imp 2466 1316
imp 20478 89
imp 20477 20479
imp 20480 89
imp 2470 104
imp 20481 20482
= 6627 2456
imp 2547 20484
imp 2553 1316
imp 20486 89
imp 20485 20487
imp 20488 89
imp 2557 104
imp 20489 20490
all 20491
= 18 2367
imp 13078 20493
= 2370 112
imp 20495 89
all 20496
imp 20497 89
imp 20498 1316
imp 20499 89
imp 20494 20500
imp 20501 89
imp 13078 13576
imp 20498 191
imp 20504 89
imp 20503 20505
imp 20506 89
imp 20507 104
imp 20502 20508
all 20509
all 20510
spec 2263 1769 4279
spec 20511 51 20512
spec 20492 1 20513
spec 20483 5 20514
mp 2278 20515 4279
mp 20475 20516 4279
subst 20469 1 5 20517 4279
intro 20518
mp 2315 20519 20395
intro 20520
mp 2278 20521 20403
intro 20522
mp 2318 20523 4279
mp 20447 4279 20524
intro 20525
gen 20526
mp 2320 4279 20527
intro 20528
dne 20529
intro 20530
intro 20531
gen 20532
gen 20533
gen 20534
gen 20535
mp 2327 20420 20536
intro 20537
imp 132 89
= 18 25
= 7299 13
= 112 5
imp 20541 20542
all 20543
spec 46 5 4279
spec 20544 1 20545
spec 44 17 20546
= 2202 1
= 1 135
imp 2480 89
imp 20550 14094
spec 206 112 4279
spec 20551 17 20552
mp 20539 20553 4279
mp 1321 14173 20554
refl 25
law 20556
subst 20549 25 112 20555 20557
mp 2249 4279 4279
intro 20559
intro 20560
mp 2252 4279 20561
intro 20562
dne 20563
mp 1321 20564 20554
subst 20548 112 25 20558 20565
mp 20540 20547 20566
mp 104 4279 20567
intro 20568
mp 2255 4279 4279
intro 20570
intro 20571
mp 2257 4279 20572
intro 20573
dne 20574
mp 132 20575 4279
subst 4291 1 0 20576 4311
mp 2250 4279 4279
intro 20578
intro 20579
mp 2252 4279 20580
intro 20581
dne 20582
mp 132 20583 4279
subst 6945 0 1 20577 20584
mp 104 4279 20585
intro 20586
mp 20539 20569 20587
intro 20588
dne 20589
intro 20590
intro 20591
gen 20592
gen 20593
gen 20594
gen 20595
mp 2264 20538 20596
intro 20597
imp 2203 89
all 20599
imp 20600 89
= 442 18
imp 20601 20602
+ 2202 1
= 20604 51
imp 20605 89
all 20606
imp 20607 89
imp 20608 191
imp 20609 89
imp 20603 20610
imp 20611 89
imp 20612 89
all 20613
= 25 1769
imp 20615 89
all 20616
imp 20617 89
= 8 2202
imp 20618 20619
= 2205 17
imp 20621 89
all 20622
imp 20623 89
imp 20624 191
imp 20625 89
imp 20620 20626
imp 20627 89
imp 20628 89
all 20629
imp 20630 89
spec 243 8 4279
spec 20631 51 20632
imp 19179 89
imp 962 191
= 1322 254
imp 1794 1416
imp 20637 89
imp 20638 89
imp 20636 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
all 20651
imp 20652 89
imp 117 20653
imp 20654 89
imp 20635 20655
imp 20656 89
imp 20657 89
all 20658
spec 2196 1 4279
spec 2195 5 20660
imp 2536 89
all 20662
imp 20663 89
spec 20662 1 4279
= 6627 2202
imp 2201 20666
imp 2209 1316
imp 20668 89
imp 20667 20669
imp 20670 89
imp 20671 20658
imp 20672 89
spec 2353 5 4279
mp 20671 4279 4279
mp 20657 20675 4279
intro 20676
mp 20673 20674 20677
intro 20678
mp 2355 20665 20679
intro 20680
mp 20664 4279 20681
intro 20682
gen 20683
mp 20659 20661 20684
intro 20685
dne 20686
mp 20634 4279 20687
intro 20688
gen 20689
mp 20614 20633 20690
intro 20691
dne 20692
gen 20693
gen 20694
mp 2247 20598 20695
intro 20696
= 18368 17
imp 20698 89
all 20699
imp 20700 89
imp 20701 191
= 25 275
imp 20703 89
all 20704
imp 20705 89
= 1187 472
= 1056 2078
imp 20708 89
all 20709
imp 20710 89
+ 2083 254
= 17 20712
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 20711 20717
imp 20718 89
imp 20719 89
imp 2075 20720
imp 20721 89
imp 20722 89
imp 386 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 1285
imp 20732 89
imp 20733 89
imp 20707 20734
imp 20735 89
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 20706 20748
imp 20749 89
imp 20702 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
all 20755
imp 2196 20756
all 20757
imp 602 191
= 25 0
imp 20760 89
all 20761
imp 20762 89
= 1187 0
= 1056 373
imp 20765 89
all 20766
imp 20767 89
+ 378 254
= 17 20769
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
imp 20768 20774
imp 20775 89
imp 20776 89
imp 413 20777
imp 20778 89
imp 20779 89
imp 386 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 1285
imp 20789 89
imp 20790 89
imp 20764 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 20799 89
all 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
imp 20763 20805
imp 20806 89
imp 20759 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
all 20812
ind 2196
imp 606 1767
imp 216 89
all 20816
imp 20817 89
imp 20788 1827
imp 20819 89
imp 20820 89
imp 13127 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 20818 20835
imp 20836 89
imp 20815 20837
imp 20838 89
spec 20810 0 4279
imp 606 20839
spec 1850 0 4279
spec 20841 1 20842
spec 5701 1 5702
spec 97 1 4279
mp 97 20844 20845
subst 191 0 1 4279 5708
mp 191 4279 20847
intro 20848
mp 5699 20846 20849
mp 606 20843 20850
mp 20839 20840 20851
intro 20852
mp 20812 4279 20853
intro 20854
imp 606 1625
imp 20788 2035
imp 20857 89
imp 20858 89
imp 13127 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
all 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20818 20873
imp 20874 89
imp 20856 20875
imp 20876 89
spec 20810 51 4279
subst 4291 1 0 4279 4311
spec 1716 0 4279
subst 20877 0 1 20879 20880
mp 20877 20878 20881
intro 20882
mp 20812 4279 20883
intro 20884
mp 192 20855 20885
intro 20886
dne 20887
gen 20888
mp 20813 20814 20889
spec 198 1 4279
mp 192 20891 4279
= 2128 112
imp 20893 89
all 20894
imp 20895 89
imp 20896 191
= 113 252
imp 20898 89
all 20899
imp 20900 89
= 1322 1032
imp 2162 1416
imp 20903 89
imp 20904 89
imp 20902 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
imp 20901 20919
imp 20920 89
imp 20897 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 12341 191
= 1187 508
imp 1358 1285
imp 20929 89
imp 20930 89
imp 20928 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 19436 20945
imp 20946 89
imp 20927 20947
imp 20948 89
imp 20949 89
all 20950
= 1056 17
imp 20952 89
all 20953
imp 20954 89
imp 20955 191
= 1187 912
imp 1551 1285
imp 20958 89
imp 20959 89
imp 20957 20960
imp 20961 89
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
imp 14141 20974
imp 20975 89
imp 20956 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
spec 20981 1 4279
= 1950 127
imp 20983 89
all 20984
imp 20985 89
imp 20986 191
= 128 255
imp 20988 89
all 20989
imp 20990 89
= 1515 1232
imp 1991 1578
imp 20993 89
imp 20994 89
imp 20992 20995
imp 20996 89
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 20991 21009
imp 21010 89
imp 20987 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
= 1056 275
imp 21017 89
all 21018
imp 21019 89
imp 21020 191
= 2067 912
imp 1551 2106
imp 21023 89
imp 21024 89
imp 21022 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 2614 21039
imp 21040 89
imp 21021 21041
imp 21042 89
imp 21043 89
all 21044
imp 17903 89
all 21046
imp 21047 89
spec 21048 6 4279
= 10982 254
imp 21050 89
all 21051
imp 21052 89
imp 21053 191
= 2476 472
imp 21055 89
all 21056
imp 21057 89
= 2481 1197
imp 11016 2623
imp 21060 89
imp 21061 89
imp 21059 21062
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
all 21074
imp 21075 89
imp 21058 21076
imp 21077 89
imp 21054 21078
imp 21079 89
imp 21080 89
all 21081
imp 21082 89
imp 20986 216
imp 1575 1998
imp 21085 89
imp 21086 89
imp 1991 21087
imp 21088 89
imp 21089 89
imp 20992 21090
imp 21091 89
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 20991 21104
imp 21105 89
imp 21084 21106
imp 21107 89
spec 21081 8 4279
= 10982 5
imp 21110 89
all 21111
imp 21112 89
imp 21113 10925
= 8 472
imp 21115 89
all 21116
imp 21117 89
= 1769 1197
imp 1818 10932
imp 21120 89
imp 21121 89
imp 11016 21122
imp 21123 89
imp 21124 89
imp 21119 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21118 21139
imp 21140 89
imp 21114 21141
imp 21142 89
subst 6172 112 168 4279 6298
= 1056 112
imp 21145 89
all 21146
imp 21147 89
imp 21148 1316
= 113 254
imp 21150 89
all 21151
imp 21152 89
= 1322 912
imp 1551 1391
imp 21155 89
imp 21156 89
imp 21154 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21153 21171
imp 21172 89
imp 21149 21173
imp 21174 89
= 3188 127
imp 21176 89
all 21177
imp 21178 89
imp 21179 2283
= 128 471
imp 21181 89
all 21182
imp 21183 89
= 1515 945
imp 3222 2294
imp 21186 89
imp 21187 89
imp 21185 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
imp 21184 21202
imp 21203 89
imp 21180 21204
imp 21205 89
= 3188 252
imp 21207 89
all 21208
imp 21209 89
imp 21210 191
= 1888 945
imp 3222 1927
imp 21213 89
imp 21214 89
imp 21212 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
imp 19645 21229
imp 21230 89
imp 21211 21231
imp 21232 89
= 10982 252
imp 21234 89
all 21235
imp 21236 89
imp 21237 20760
= 253 472
imp 21239 89
all 21240
imp 21241 89
= 1888 1197
* 59 9573
= 21244 17
imp 21245 89
imp 1156 21246
imp 21247 89
imp 21248 89
imp 1924 21249
imp 21250 89
imp 21251 89
imp 11016 21252
imp 21253 89
imp 21254 89
imp 21243 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
all 21267
imp 21268 89
imp 21242 21269
imp 21270 89
imp 21238 21271
imp 21272 89
imp 21233 21273
imp 21206 21274
= 1033 254
imp 21276 89
all 21277
imp 21278 89
imp 21279 1316
= 2476 508
imp 21281 89
all 21282
imp 21283 89
= 2481 1046
imp 1085 2509
imp 21286 89
imp 21287 89
imp 21285 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21284 21302
imp 21303 89
imp 21280 21304
imp 21305 89
= 1033 255
imp 21307 89
all 21308
imp 21309 89
imp 21310 191
= 3940 1046
imp 1085 11019
imp 21313 89
imp 21314 89
imp 21312 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
imp 19699 21329
imp 21330 89
imp 21311 21331
imp 21332 89
= 11067 255
imp 21334 89
all 21335
imp 21336 89
imp 21337 216
= 1056 1032
imp 21339 89
all 21340
imp 21341 89
= 3940 1331
imp 3965 1998
imp 21344 89
imp 21345 89
imp 11101 21346
imp 21347 89
imp 21348 89
imp 21343 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
all 21361
imp 21362 89
imp 21342 21363
imp 21364 89
imp 21338 21365
imp 21366 89
imp 21333 21367
imp 21306 21368
all 21369
spec 11409 17 11410
spec 21370 5 21371
spec 21275 1 21372
mp 21175 21373 4279
mp 21043 21374 4279
subst 21143 168 112 21144 21375
mp 21108 21109 21376
intro 21377
mp 21083 4279 21378
intro 21379
gen 21380
mp 21045 21049 21381
intro 21382
dne 21383
mp 21016 4279 21384
intro 21385
gen 21386
mp 20951 20982 21387
intro 21388
dne 21389
mp 20926 4279 21390
intro 21391
gen 21392
mp 196 20892 21393
intro 21394
dne 21395
mp 20755 4279 21396
intro 21397
= 18363 5
imp 21399 89
all 21400
imp 21401 89
imp 21402 1625
= 8 168
imp 21404 89
all 21405
imp 21406 89
= 1769 255
= 1056 4059
imp 21409 89
all 21410
imp 21411 89
+ 4064 254
= 17 21413
imp 21414 89
all 21415
imp 21416 89
imp 21417 89
imp 21412 21418
imp 21419 89
imp 21420 89
imp 4056 21421
imp 21422 89
imp 21423 89
imp 386 21424
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
imp 21432 2035
imp 21433 89
imp 21434 89
imp 21408 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
all 21441
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21407 21449
imp 21450 89
imp 21403 21451
imp 21452 89
spec 20753 51 4279
= 18368 5
imp 21455 89
all 21456
imp 21457 89
imp 21458 1625
= 8 275
imp 21460 89
all 21461
imp 21462 89
= 1769 472
imp 20731 2035
imp 21465 89
imp 21466 89
imp 21464 21467
imp 21468 89
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
all 21479
imp 21480 89
imp 21463 21481
imp 21482 89
imp 21459 21483
imp 21484 89
spec 1716 6 4279
subst 21485 0 1 20879 21486
mp 21453 21454 21487
intro 21488
mp 20755 4279 21489
intro 21490
mp 192 21398 21491
intro 21492
dne 21493
gen 21494
intro 21495
gen 21496
mp 20758 20890 21497
mp 2197 20697 21498
intro 21499
imp 12042 89
= 17 112
imp 21502 89
imp 4277 89
imp 21504 12345
imp 858 21505
spec 210 17 4279
spec 21506 112 21507
mp 1321 21508 15838
subst 6679 17 112 4279 6855
mp 12042 4279 21510
intro 21511
mp 21503 21509 21512
+ 252 5
= 21514 254
imp 21515 11293
+ 255 17
= 21517 471
imp 21518 11351
all 21519
= 8651 508
= 11162 1032
imp 21522 89
all 21523
imp 21524 89
imp 21525 216
= 1033 1232
imp 21527 89
all 21528
imp 21529 89
= 4109 1524
imp 4146 1998
imp 21532 89
imp 21533 89
imp 11196 21534
imp 21535 89
imp 21536 89
imp 21531 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21530 21551
imp 21552 89
imp 21526 21553
imp 21554 89
imp 9617 21555
imp 8985 21556
imp 21521 21557
all 21558
all 21559
= 1852 912
= 8867 127
imp 21562 89
all 21563
imp 21564 89
imp 21565 1316
= 128 945
imp 21567 89
all 21568
imp 21569 89
= 1515 1094
imp 8911 1857
imp 21572 89
imp 21573 89
imp 21571 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 21570 21588
imp 21589 89
imp 21566 21590
imp 21591 89
= 8867 252
imp 21593 89
all 21594
imp 21595 89
imp 21596 191
= 253 945
imp 21598 89
all 21599
imp 21600 89
= 1888 1094
imp 8911 1927
imp 21603 89
imp 21604 89
imp 21602 21605
imp 21606 89
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21601 21619
imp 21620 89
imp 21597 21621
imp 21622 89
= 16368 252
imp 21624 89
all 21625
imp 21626 89
imp 21627 216
= 253 1197
imp 21629 89
all 21630
imp 21631 89
= 1888 1095
imp 16403 2001
imp 21634 89
imp 21635 89
imp 21633 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
imp 21647 89
all 21648
imp 21649 89
imp 21632 21650
imp 21651 89
imp 21628 21652
imp 21653 89
imp 21623 21654
imp 21592 21655
imp 21561 21656
all 21657
all 21658
all 21659
spec 2029 127 4279
spec 21660 112 21661
spec 21560 1 21662
spec 21520 17 21663
spec 21516 5 21664
mp 2063 21665 4279
mp 3595 21666 4279
mp 3620 21667 4279
mp 10956 4279 21668
intro 21669
gen 21670
mp 2065 21513 21671
intro 21672
dne 21673
mp 2186 4279 21674
intro 21675
= 1 18
= 13 51
= 414 112
imp 21679 89
all 21680
imp 21681 89
imp 21682 1625
= 113 112
imp 21684 89
all 21685
imp 21686 89
= 1322 471
imp 1382 1692
imp 21689 89
imp 21690 89
imp 1224 21691
imp 21692 89
imp 21693 89
imp 21688 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
imp 21687 21708
imp 21709 89
imp 21683 21710
imp 21711 89
imp 21682 1316
imp 1224 1391
imp 21714 89
imp 21715 89
imp 21688 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 21687 21730
imp 21731 89
imp 21713 21732
imp 21733 89
= 253 127
imp 21735 89
all 21736
imp 21737 89
imp 21738 2283
= 128 127
imp 21740 89
all 21741
imp 21742 89
= 1515 508
imp 1358 2294
imp 21745 89
imp 21746 89
imp 21744 21747
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 21743 21761
imp 21762 89
imp 21739 21763
imp 21764 89
imp 21738 191
imp 1358 1578
imp 21767 89
imp 21768 89
imp 21744 21769
imp 21770 89
imp 21771 89
all 21772
imp 21773 89
imp 21774 89
all 21775
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21743 21783
imp 21784 89
imp 21766 21785
imp 21786 89
imp 21787 6945
imp 21765 21788
= 1056 254
imp 21790 89
all 21791
imp 21792 89
imp 21793 1316
= 2476 254
imp 21795 89
all 21796
imp 21797 89
= 2481 912
imp 1551 2509
imp 21800 89
imp 21801 89
imp 21799 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 21798 21816
imp 21817 89
imp 21794 21818
imp 21819 89
imp 21793 191
imp 1551 2623
imp 21822 89
imp 21823 89
imp 21799 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
imp 21798 21838
imp 21839 89
imp 21821 21840
imp 21841 89
imp 21842 104
imp 21820 21843
all 21844
imp 13798 1316
= 113 471
imp 21847 89
all 21848
imp 21849 89
= 1322 945
imp 3222 1391
imp 21852 89
imp 21853 89
imp 21851 21854
imp 21855 89
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 21850 21868
imp 21869 89
imp 21846 21870
imp 21871 89
imp 13798 191
imp 3222 1416
imp 21874 89
imp 21875 89
imp 21851 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
all 21888
imp 21889 89
imp 21850 21890
imp 21891 89
imp 21873 21892
imp 21893 89
imp 21894 104
imp 21872 21895
all 21896
all 21897
spec 1442 17 4279
spec 21898 17 21899
spec 21845 5 21900
spec 21789 51 21901
subst 2315 112 17 4279 4279
mp 21734 21902 21903
spec 2056 17 4279
mp 21712 21904 21905
subst 4284 5 51 21906 4288
= 442 51
imp 1948 191
imp 1882 21909
spec 17906 168 17907
spec 21910 1 21911
subst 6172 112 17 4279 6298
spec 92 168 4279
subst 13765 17 112 21913 21914
mp 2061 21912 21915
mp 2127 21916 4279
subst 4291 1 0 21917 4311
subst 21908 0 1 21918 19080
subst 21678 51 5 21907 21919
refl 8
law 21921
subst 21677 8 51 21920 21922
imp 13765 1625
= 1888 127
imp 1924 1692
imp 21926 89
imp 21927 89
imp 1662 21928
imp 21929 89
imp 21930 89
imp 21925 21931
imp 21932 89
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 12345 21945
imp 21946 89
imp 21924 21947
imp 21948 89
= 275 193
subst 21950 17 112 21913 15738
spec 2056 168 4279
subst 21949 168 275 21951 21952
subst 15610 51 8 21923 21953
mp 2186 4279 21954
intro 21955
mp 21501 21676 21956
intro 21957
dne 21958
mp 2186 4279 21959
intro 21960
= 13 0
= 2 0
= 113 275
imp 21964 89
all 21965
imp 21966 89
imp 858 3939
imp 1509 21968
imp 108 3343
imp 17876 21970
all 21971
spec 125 275 4279
spec 21972 17 21973
spec 21969 168 21974
mp 1315 21975 4279
spec 102 17 4279
mp 21967 21976 21977
mp 2061 21912 21978
mp 2127 21979 4279
subst 4291 1 0 21980 4311
add0 0
law 21982
subst 21963 0 1 21981 21983
subst 21962 0 5 17912 21984
subst 21677 8 0 21985 21922
imp 15708 1767
imp 1991 1827
imp 21988 89
imp 21989 89
imp 15714 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
all 22002
imp 22003 89
imp 15713 22004
imp 22005 89
imp 21987 22006
imp 22007 89
imp 15708 22008
spec 1850 275 4279
spec 22009 168 22010
mp 2132 22011 17961
subst 15610 0 8 21986 22012
mp 2186 4279 22013
intro 22014
mp 15833 21961 22015
intro 22016
dne 22017
intro 22018
intro 22019
gen 22020
gen 22021
gen 22022
gen 22023
mp 2192 21500 22024
intro 22025
imp 19138 1625
= 25 17
imp 22028 89
all 22029
imp 22030 89
= 1187 254
imp 1259 1692
imp 22033 89
imp 22034 89
imp 1794 22035
imp 22036 89
imp 22037 89
imp 22032 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
all 22044
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
all 22050
imp 22051 89
imp 22031 22052
imp 22053 89
imp 22027 22054
imp 22055 89
* 52 51
= 22057 1
= 12756 5
= 7307 17
= 1687 5
imp 22061 21712
imp 438 22062
imp 577 22063
imp 577 22064
imp 22060 22065
= 7309 112
imp 21738 1625
imp 1575 1692
imp 22069 89
imp 22070 89
imp 1358 22071
imp 22072 89
imp 22073 89
imp 21744 22074
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
all 22080
imp 22081 89
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
imp 21743 22088
imp 22089 89
imp 22068 22090
imp 22091 89
imp 1688 22092
imp 438 22093
imp 1505 22094
imp 19257 22095
imp 22067 22096
all 22097
= 2667 127
imp 21793 1625
imp 2506 1692
imp 22101 89
imp 22102 89
imp 1551 22103
imp 22104 89
imp 22105 89
imp 21799 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 22111 89
all 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 21798 22120
imp 22121 89
imp 22100 22122
imp 22123 89
imp 1688 22124
imp 438 22125
imp 1818 22126
imp 1662 22127
imp 22099 22128
all 22129
all 22130
= 3188 471
imp 22132 89
all 22133
imp 22134 89
imp 22135 1625
= 1040 471
imp 22137 89
all 22138
imp 22139 89
= 1045 945
imp 1122 1692
imp 22142 89
imp 22143 89
imp 3222 22144
imp 22145 89
imp 22146 89
imp 22141 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
imp 22152 89
all 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22140 22161
imp 22162 89
imp 22136 22163
imp 22164 89
imp 1688 22165
imp 1156 22166
imp 1259 22167
imp 1794 22168
imp 22032 22169
all 22170
all 22171
all 22172
= 1033 508
imp 22174 89
all 22175
imp 22176 89
imp 22177 1038
= 2389 1046
imp 2414 1162
imp 22180 89
imp 22181 89
imp 1085 22182
imp 22183 89
imp 22184 89
imp 22179 22185
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 5650 22199
imp 22200 89
imp 22178 22201
imp 22202 89
imp 1261 22203
imp 1156 22204
imp 1382 22205
imp 1224 22206
imp 21688 22207
all 22208
all 22209
all 22210
all 22211
= 6733 471
imp 22213 89
all 22214
imp 22215 89
imp 22216 1038
= 1040 912
imp 22218 89
all 22219
imp 22220 89
= 1045 1189
imp 8806 1165
imp 22223 89
imp 22224 89
imp 22222 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
all 22237
imp 22238 89
imp 22221 22239
imp 22240 89
imp 22217 22241
imp 22242 89
imp 1261 22243
imp 1156 22244
imp 1259 22245
imp 1358 22246
imp 20928 22247
all 22248
all 22249
all 22250
all 22251
all 22252
spec 1619 5 4279
spec 22253 5 22254
spec 22212 51 22255
spec 22173 0 22256
spec 22131 1 22257
spec 22098 1 22258
spec 22066 51 22259
add0 5
law 22261
mp 22059 22260 22262
mp 994 22263 4279
mp 994 22264 4279
mp 598 22265 4279
* 10058 51
= 22267 1
= 22267 52
refl 22057
law 22270
subst 22269 52 1 10062 22271
subst 22268 52 1 10062 22272
mp 22058 22266 22273
mp 22056 4279 22274
intro 22275
gen 22276
mp 1026 19174 22277
intro 22278
dne 22279
gen 22280
mp 2057 22026 22281
intro 22282
imp 10986 10925
imp 3965 10932
imp 22285 89
imp 22286 89
imp 11016 22287
imp 22288 89
imp 22289 89
imp 10992 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
imp 10991 22304
imp 22305 89
imp 22284 22306
imp 22307 89
imp 11071 8088
* 59 2367
= 22310 17
imp 22311 89
imp 1156 22312
imp 22313 89
imp 22314 89
imp 3381 22315
imp 22316 89
imp 22317 89
imp 11101 22318
imp 22319 89
imp 22320 89
imp 11077 22321
imp 22322 89
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 11076 22335
imp 22336 89
imp 22309 22337
imp 22338 89
imp 21525 13127
* 59 2362
= 22341 17
imp 22342 89
imp 1156 22343
imp 22344 89
imp 22345 89
imp 4146 22346
imp 22347 89
imp 22348 89
imp 11196 22349
imp 22350 89
imp 22351 89
imp 21531 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 21530 22366
imp 22367 89
imp 22340 22368
imp 22369 89
* 255 1
* 1130 22371
* 22372 1769
= 22373 6129
+ 18688 1
= 22375 4059
imp 22376 89
all 22377
imp 22378 89
+ 4064 15910
= 17 22380
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
imp 22379 22385
imp 22386 89
imp 22387 89
imp 4056 22388
imp 22389 89
imp 22390 89
imp 386 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
+ 18714 1
= 22400 2078
imp 22401 89
all 22402
imp 22403 89
+ 2083 15911
= 17 22405
imp 22406 89
all 22407
imp 22408 89
imp 22409 89
imp 22404 22410
imp 22411 89
imp 22412 89
imp 2075 22413
imp 22414 89
imp 22415 89
imp 386 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
+ 472 255
= 22425 1032
+ 1032 472
= 22427 1232
= 414 2078
imp 22429 89
all 22430
imp 22431 89
+ 2083 112
= 17 22433
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 22432 22438
imp 22439 89
imp 22440 89
imp 2075 22441
imp 22442 89
imp 22443 89
imp 386 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
* 6169 1992
= 22453 15910
= 1992 0
imp 16372 22455
* 59 4364
= 22457 17
imp 22458 89
imp 1156 22459
imp 22460 89
imp 22461 89
imp 6774 22462
imp 22463 89
imp 22464 89
imp 16403 22465
imp 22466 89
imp 22467 89
imp 16379 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 16378 22482
imp 22483 89
imp 22456 22484
imp 22485 89
imp 22454 22486
imp 22452 22487
imp 16338 22488
imp 16365 22489
imp 22428 22490
+ 1232 1032
= 22492 1197
= 10927 15911
= 2456 0
imp 16438 22495
* 59 4671
= 22497 17
imp 22498 89
imp 1156 22499
imp 22500 89
imp 22501 89
imp 9762 22502
imp 22503 89
imp 22504 89
imp 16469 22505
imp 22506 89
imp 22507 89
imp 16445 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 16444 22522
imp 22523 89
imp 22496 22524
imp 22525 89
imp 22494 22526
imp 6128 22527
imp 3965 22528
imp 16528 22529
imp 22493 22530
all 22531
+ 1197 1232
= 22533 1331
= 2367 0
imp 16541 22535
* 59 4666
= 22537 17
imp 22538 89
imp 1156 22539
imp 22540 89
imp 22541 89
imp 4836 22542
imp 22543 89
imp 22544 89
imp 16571 22545
imp 22546 89
imp 22547 89
imp 16547 22548
imp 22549 89
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
all 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 16546 22562
imp 22563 89
imp 22536 22564
imp 22565 89
imp 22311 22566
imp 6156 22567
imp 3381 22568
imp 11101 22569
imp 22534 22570
all 22571
all 22572
= 2362 0
imp 16642 22574
* 59 4989
= 22576 17
imp 22577 89
imp 1156 22578
imp 22579 89
imp 22580 89
imp 4945 22581
imp 22582 89
imp 22583 89
imp 16673 22584
imp 22585 89
imp 22586 89
imp 16649 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 16648 22601
imp 22602 89
imp 22575 22603
imp 22604 89
imp 22342 22605
imp 1156 22606
imp 4146 22607
imp 11196 22608
imp 21531 22609
all 22610
all 22611
all 22612
imp 16717 1038
imp 5158 1162
imp 22615 89
imp 22616 89
imp 16760 22617
imp 22618 89
imp 22619 89
imp 16724 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
all 22626
imp 22627 89
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
all 22632
imp 22633 89
imp 16723 22634
imp 22635 89
imp 22614 22636
imp 22637 89
imp 1261 22638
imp 1156 22639
imp 6774 22640
imp 16403 22641
imp 16379 22642
all 22643
all 22644
all 22645
all 22646
= 1187 1058
= 16799 471
imp 22649 89
all 22650
imp 22651 89
imp 22652 1038
= 1040 3346
imp 22654 89
all 22655
imp 22656 89
= 1045 4917
imp 16846 1165
imp 22659 89
imp 22660 89
imp 22658 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22657 22675
imp 22676 89
imp 22653 22677
imp 22678 89
imp 1261 22679
imp 1156 22680
imp 1259 22681
imp 16469 22682
imp 22648 22683
all 22684
all 22685
all 22686
all 22687
all 22688
spec 1619 1032 4279
spec 22689 472 22690
spec 22647 1769 22691
spec 22613 255 22692
spec 22573 6129 22693
spec 22532 1130 22694
spec 22491 22371 22695
= 22427 1
s 3844
s 3839
= 22699 193
refl 22698
law 22701
subst 22700 3844 508 4279 22702
+ 254 471
+ 51 22704
+ 51 22705
= 1 22699
= 22699 1
+ 22705 51
+ 51 5528
+ 22710 51
= 22711 1
+ 22704 51
+ 51 22713
+ 5528 51
+ 51 22715
= 22716 442
= 22715 1
+ 254 5727
+ 471 442
+ 51 1040
= 22720 22721
+ 508 8
+ 5 2384
= 22723 22724
all 22725
spec 34 254 4279
spec 22726 51 22727
spec 22722 471 22728
+ 254 2918
+ 471 2920
= 22731 1040
refl 22730
law 22733
subst 22732 2918 5727 5773 22734
+ 5528 1
+ 471 2384
= 22736 22737
+ 16080 1
= 22739 22723
all 22740
spec 23 254 4279
spec 22741 471 22742
spec 22738 51 22743
subst 22718 22730 22719 22735 22744
subst 22718 22719 22705 22729 22745
refl 22714
law 22747
subst 22717 22713 22705 22746 22748
+ 22710 1
+ 51 22736
= 22750 22751
spec 8702 22704 8703
spec 22752 51 22753
subst 22712 22714 22706 22749 22754
s 22705
= 1 22711
+ 22705 0
s 22758
+ 22710 0
s 22760
= 22761 193
add0 22705
law 22763
refl 22759
law 22765
subst 22762 22758 22705 22764 22766
addS 22705 0
law 22768
subst 22712 22759 22756 22767 22769
refl 22709
law 22771
subst 22757 22709 22756 22770 22772
= 3839 1
+ 5727 254
+ 5729 471
= 22776 1
+ 51 2456
+ 51 2367
= 22779 442
spec 5771 254 5772
refl 22778
law 22782
subst 22780 2456 22704 22781 22783
+ 51 2384
= 7089 22785
spec 8702 471 8703
spec 22786 254 22787
subst 22777 22778 22705 22784 22788
= 3839 14922
refl 3844
law 22791
subst 22790 472 5727 5790 22792
subst 22774 22775 22705 22789 22793
subst 22700 3844 22705 22794 22702
subst 22708 22756 22709 22773 22795
subst 22708 22709 22706 22755 22796
subst 22707 22698 22706 22797 22702
+ 5727 6879
+ 5729 5727
= 22800 1
+ 471 6879
+ 51 22802
+ 508 5727
+ 51 22804
= 22805 442
= 22804 1
+ 508 442
= 22808 22785
+ 912 8
+ 5 4384
= 22810 22811
all 22812
spec 34 471 4279
spec 22813 51 22814
spec 22809 254 22815
subst 22807 22778 22705 22784 22816
refl 22803
law 22818
subst 22806 22802 22705 22817 22819
spec 22786 6879 22787
subst 22801 22803 22706 22820 22821
+ 5727 255
+ 5729 472
= 22824 7089
refl 22823
law 22826
subst 22825 255 6879 14948 22827
+ 1 472
= 22427 22829
refl 22425
law 22831
subst 22830 472 5727 5790 22832
subst 22697 22823 22799 22828 22833
subst 22697 22799 22706 22822 22834
subst 22697 22706 22698 22798 22835
subst 22697 22698 1032 22703 22836
mp 22426 22696 22837
mp 16338 22838 17178
spec 10674 5 10675
mp 1382 22840 4279
mp 22424 22839 22841
spec 15525 1 15526
mp 4534 22843 4279
mp 22399 22842 22844
* 6129 1130
* 22846 1992
= 22847 1
* 5 22371
* 22849 127
* 472 22850
* 1130 1
* 22852 112
* 255 22853
+ 22851 22854
* 17 1130
* 22856 254
* 1032 22857
* 15913 127
* 472 22859
+ 22858 22860
= 22861 1
+ 8939 12151
+ 8941 12506
= 22864 10737
= 1 912
= 1 3839
subst 22867 3844 508 4279 22792
refl 508
law 22869
subst 22866 508 3844 22868 22870
= 22864 1
+ 8952 9995
+ 17 22873
+ 17 22874
* 22698 17
* 22699 112
= 1 22877
= 22877 1
* 22706 17
+ 51 22710
* 22881 112
= 22882 1
* 22705 17
+ 5670 22884
* 22710 112
+ 10136 22886
= 22887 1
+ 17 22884
+ 112 22886
= 22890 113
= 22886 1
* 22704 17
+ 5670 22893
* 5528 112
+ 10136 22895
= 22896 1
+ 17 22893
+ 112 22895
= 22899 113
= 22895 1
+ 9541 10134
+ 15051 10137
= 22903 1
+ 8952 10134
+ 15003 10137
+ 15003 1
= 22906 22907
refl 22905
law 22909
subst 22908 10134 9995 10143 22910
= 22903 10147
refl 22902
law 22913
subst 22912 9541 8952 15057 22914
subst 22904 22905 22873 22911 22915
* 5528 1
+ 6429 6343
= 22917 22918
spec 16084 471 16085
spec 22919 17 22920
subst 22901 22902 22873 22916 22921
refl 22898
law 22923
subst 22900 22893 22873 22922 22924
+ 1 22895
= 22896 22926
refl 22894
law 22928
subst 22927 5670 17 10149 22929
subst 22897 22898 22874 22925 22930
* 22710 1
+ 55 22917
= 22932 22933
spec 6631 22704 6632
spec 22934 17 22935
subst 22892 22894 22874 22931 22936
refl 22889
law 22938
subst 22891 22884 22874 22937 22939
+ 1 22886
= 22887 22941
refl 22885
law 22943
subst 22942 5670 17 10149 22944
subst 22888 22889 22875 22940 22945
* 22881 1
+ 55 22932
= 22947 22948
spec 6631 22705 6632
spec 22949 17 22950
subst 22883 22885 22875 22946 22951
= 22877 3523
refl 22876
law 22954
subst 22953 22698 22706 22797 22955
subst 22879 22880 22875 22952 22956
subst 22878 22876 22875 22957 22955
+ 10081 15001
+ 10084 15004
= 22960 1
+ 9995 15001
+ 17 22962
+ 10083 15004
+ 112 22964
= 22965 113
= 22964 1
+ 9995 8952
+ 17 22968
+ 10083 15003
+ 112 22970
= 22971 113
+ 10083 1
+ 1 10083
= 22973 22974
spec 15 9995 4279
spec 22975 8952 22976
refl 22969
law 22978
subst 22972 22968 22873 22977 22979
+ 10083 113
+ 112 22973
= 22981 22982
* 127 912
+ 22984 8
+ 22984 1
+ 5 22986
= 22985 22987
all 22988
spec 34 9995 4279
spec 22989 17 22990
spec 22983 8952 22991
subst 22967 22969 22874 22980 22992
refl 22963
law 22994
subst 22966 22962 22874 22993 22995
+ 10084 1
= 22997 22982
+ 7700 1
= 22999 10818
all 23000
spec 23 17 4279
spec 23001 9995 23002
spec 22998 15001 23003
subst 22961 22963 22875 22996 23004
+ 10081 12151
+ 10084 12506
= 23007 22997
refl 23006
law 23009
subst 23008 12151 15001 15077 23010
+ 1 12506
= 22864 23012
refl 22863
law 23014
subst 23013 8939 10081 10160 23015
subst 22872 23006 22959 23011 23016
subst 22872 22959 22875 23005 23017
subst 22872 22875 22876 22958 23018
subst 22865 3844 508 22871 23019
* 1032 1
+ 23021 22860
= 23022 22864
= 1 22857
= 3323 508
imp 8958 1038
imp 8806 22182
imp 23027 89
imp 23028 89
imp 8964 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
imp 23040 89
all 23041
imp 23042 89
imp 8963 23043
imp 23044 89
imp 23026 23045
imp 23046 89
imp 9176 16373
imp 4425 16409
imp 23049 89
imp 23050 89
imp 8911 23051
imp 23052 89
imp 23053 89
imp 9182 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 9181 23068
imp 23069 89
imp 23048 23070
imp 23071 89
= 3318 912
= 14976 112
imp 22452 23074
imp 1358 23075
imp 17093 23076
imp 23073 23077
imp 23072 23078
imp 8989 16439
imp 9044 16475
imp 23081 89
imp 23082 89
imp 9020 23083
imp 23084 89
imp 23085 89
imp 8996 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 8994 23100
imp 23101 89
imp 23080 23102
imp 23103 89
= 4085 945
= 2286 127
imp 6128 23106
imp 2506 23107
imp 17260 23108
imp 23105 23109
imp 23104 23110
all 23111
imp 9083 5706
imp 4730 16577
imp 23114 89
imp 23115 89
imp 9113 23116
imp 23117 89
imp 23118 89
imp 9089 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 9088 23133
imp 23134 89
imp 23113 23135
imp 23136 89
= 13132 1046
imp 6156 9688
imp 1122 23139
imp 1085 23140
imp 23138 23141
imp 23137 23142
all 23143
all 23144
imp 9211 16643
imp 5049 16679
imp 23147 89
imp 23148 89
imp 9241 23149
imp 23150 89
imp 23151 89
imp 9217 23152
imp 23153 89
imp 23154 89
all 23155
imp 23156 89
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
imp 9216 23166
imp 23167 89
imp 23146 23168
imp 23169 89
imp 1156 1158
imp 2414 23171
imp 8806 23172
imp 8964 23173
imp 23170 23174
all 23175
all 23176
all 23177
imp 9285 1038
imp 5260 1162
imp 23180 89
imp 23181 89
imp 9315 23182
imp 23183 89
imp 23184 89
imp 9291 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
all 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
imp 9290 23199
imp 23200 89
imp 23179 23201
imp 23202 89
imp 4425 1262
imp 8911 23204
imp 9182 23205
imp 23203 23206
all 23207
all 23208
all 23209
all 23210
imp 9360 1038
imp 9401 1165
imp 23213 89
imp 23214 89
imp 9366 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 9365 23229
imp 23230 89
imp 23212 23231
imp 23232 89
= 1187 1057
imp 9020 1263
imp 23234 23235
imp 23233 23236
all 23237
all 23238
all 23239
all 23240
all 23241
spec 1272 508 4279
spec 23242 471 23243
spec 23211 127 23244
spec 23178 255 23245
spec 23145 17 23246
spec 23112 5 23247
spec 23079 22371 23248
mp 23047 23249 4279
= 3318 1
subst 22867 3844 22705 22794 22792
= 3318 2384
refl 3323
law 23254
subst 23253 255 6879 14948 23255
subst 23251 22802 22705 22817 23256
subst 23251 22705 3844 23252 23257
subst 23251 3844 508 4279 23258
mp 23025 23250 23259
mp 1358 23260 4279
mp 1382 23261 4279
mp 22399 23262 22844
refl 22850
law 23264
subst 23024 22850 17 23263 23265
* 472 1
+ 8941 23267
= 23268 22864
= 1 22859
= 3844 508
imp 9587 7428
imp 4146 9692
imp 23273 89
imp 23274 89
imp 8806 23275
imp 23276 89
imp 23277 89
imp 9593 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
all 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 9592 23292
imp 23293 89
imp 23272 23294
imp 23295 89
imp 9646 1038
imp 6774 1162
imp 23298 89
imp 23299 89
imp 8911 23300
imp 23301 89
imp 23302 89
imp 9652 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
imp 23311 89
all 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 9651 23317
imp 23318 89
imp 23297 23319
imp 23320 89
= 3839 912
* 6169 127
= 23323 112
imp 15497 23324
imp 16338 23325
imp 17093 23326
imp 23322 23327
imp 23321 23328
imp 9720 16373
imp 9762 16409
imp 23331 89
imp 23332 89
imp 9020 23333
imp 23334 89
imp 23335 89
imp 9727 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
imp 9725 23350
imp 23351 89
imp 23330 23352
imp 23353 89
= 8435 945
= 1383 127
imp 10646 23356
imp 3965 23357
imp 17260 23358
imp 23355 23359
imp 23354 23360
all 23361
imp 9830 16439
imp 4836 16475
imp 23364 89
imp 23365 89
imp 9113 23366
imp 23367 89
imp 23368 89
imp 9836 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 9835 23383
imp 23384 89
imp 23363 23385
imp 23386 89
= 8525 1046
imp 17147 2287
imp 3381 23389
imp 1085 23390
imp 23388 23391
imp 23387 23392
all 23393
all 23394
= 5115 1524
imp 23396 89
all 23397
imp 23398 89
imp 23399 5706
= 4900 1094
imp 23401 89
all 23402
imp 23403 89
= 4905 1048
imp 4945 16577
imp 23406 89
imp 23407 89
imp 9241 23408
imp 23409 89
imp 23410 89
imp 23405 23411
imp 23412 89
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 23404 23425
imp 23426 89
imp 23400 23427
imp 23428 89
imp 1156 9688
imp 4146 23430
imp 8806 23431
imp 9593 23432
imp 23429 23433
all 23434
all 23435
all 23436
= 9281 1095
imp 23438 89
all 23439
imp 23440 89
imp 23441 1038
= 5115 1057
imp 23443 89
all 23444
imp 23445 89
= 5120 4391
imp 9315 22617
imp 23448 89
imp 23449 89
imp 23447 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
all 23459
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 23446 23464
imp 23465 89
imp 23442 23466
imp 23467 89
imp 6774 1262
imp 8911 23469
imp 9652 23470
imp 23468 23471
all 23472
all 23473
all 23474
all 23475
spec 23242 472 23243
spec 23476 112 23477
spec 23437 254 23478
spec 23395 17 23479
spec 23362 1130 23480
spec 23329 1 23481
mp 23296 23482 4279
mp 23271 23483 4279
mp 1358 23484 4279
mp 22424 23485 22841
mp 4534 23486 4279
refl 22853
law 23488
subst 23270 22853 17 23487 23489
subst 23269 17 22853 23490 23015
subst 23023 17 22850 23266 23491
subst 22862 22863 6129 23020 23492
* 1 3566
* 5 2837
* 1 23495
* 254 471
* 112 23497
* 5 23498
* 1 23499
* 5 15003
* 1 23501
* 1 8949
* 127 254
* 5 23504
* 1 23505
* 127 23497
* 5 23507
* 1 23508
* 5 11618
* 1 23510
+ 23509 23511
+ 23506 23512
+ 23503 23513
+ 23502 23514
+ 23500 23515
+ 23496 23516
+ 23494 23517
= 1 22861
+ 23500 23502
+ 23496 23520
+ 23494 23521
+ 23514 23522
* 17 23497
* 5 23524
* 254 5723
* 17 23526
* 5 23527
+ 23528 15921
+ 23525 23529
+ 15918 23530
* 17 11618
* 5 23532
* 127 5723
* 17 23534
* 5 23535
* 127 508
* 17 23537
* 5 23538
+ 23536 23539
+ 23533 23540
+ 9483 23541
+ 23531 23542
= 23543 1
+ 23502 23513
+ 23500 23545
+ 23496 23546
+ 23494 23547
+ 23503 23548
+ 23539 23530
+ 23536 23550
+ 23533 23551
+ 9483 23552
+ 15918 23553
= 23554 1
+ 23503 23547
+ 23494 23556
+ 15918 23552
+ 9483 23558
+ 9483 1
= 23559 23560
= 23558 1
+ 23503 23546
+ 23496 23563
+ 15918 23551
+ 23533 23565
+ 23533 1
= 23566 23567
= 23565 1
+ 23503 23545
+ 23500 23570
+ 15918 23550
+ 23536 23572
+ 23536 1
= 23573 23574
+ 23539 1
+ 15918 23576
+ 15918 1
+ 23539 23578
= 23577 23579
+ 15940 8
+ 5 15942
= 23581 23582
all 23583
spec 34 23503 4279
spec 23584 23502 23585
spec 23580 23513 23586
refl 23571
law 23588
subst 23575 23570 23515 23587 23589
+ 15918 23574
+ 23536 23578
= 23591 23592
spec 23584 23500 23585
spec 23593 23545 23594
subst 23569 23571 23516 23590 23595
refl 23564
law 23597
subst 23568 23563 23516 23596 23598
+ 15918 23567
+ 23533 23578
= 23600 23601
spec 23584 23496 23585
spec 23602 23546 23603
subst 23562 23564 23517 23599 23604
refl 23557
law 23606
subst 23561 23556 23517 23605 23607
+ 15918 23560
+ 9483 23578
= 23609 23610
spec 23584 23494 23585
spec 23611 23547 23612
subst 23555 23557 23518 23608 23613
+ 23513 23522
+ 23503 23615
+ 23530 23542
+ 15918 23617
= 23618 23578
= 23617 1
+ 23502 23512
+ 23500 23621
+ 23496 23622
+ 23494 23623
+ 23506 23624
+ 23539 23529
+ 23536 23626
+ 23533 23627
+ 9483 23628
+ 23525 23629
= 23630 1
+ 23506 23623
+ 23494 23632
+ 23525 23628
+ 9483 23634
= 23635 23560
= 23634 1
+ 23506 23622
+ 23496 23638
+ 23525 23627
+ 23533 23640
= 23641 23567
= 23640 1
+ 23506 23621
+ 23500 23644
+ 23525 23626
+ 23536 23646
= 23647 23574
+ 23525 23576
+ 23525 1
+ 23539 23650
= 23649 23651
* 112 5723
* 17 23653
+ 23654 8
+ 23654 1
+ 5 23656
= 23655 23657
all 23658
spec 34 23506 4279
spec 23659 23502 23660
spec 23652 23512 23661
refl 23645
law 23663
subst 23648 23644 23545 23662 23664
+ 23525 23574
+ 23536 23650
= 23666 23667
spec 23659 23500 23660
spec 23668 23621 23669
subst 23643 23645 23546 23665 23670
refl 23639
law 23672
subst 23642 23638 23546 23671 23673
+ 23525 23567
+ 23533 23650
= 23675 23676
spec 23659 23496 23660
spec 23677 23622 23678
subst 23637 23639 23547 23674 23679
refl 23633
law 23681
subst 23636 23632 23547 23680 23682
+ 23525 23560
+ 9483 23650
= 23684 23685
spec 23659 23494 23660
spec 23686 23623 23687
subst 23631 23633 23548 23683 23688
+ 23512 23522
+ 23506 23690
+ 23529 23542
+ 23525 23692
= 23693 23650
= 23692 1
+ 23502 23511
+ 23500 23696
+ 23496 23697
+ 23494 23698
+ 23509 23699
+ 23539 15921
+ 23536 23701
+ 23533 23702
+ 9483 23703
+ 23528 23704
= 23705 1
+ 23509 23698
+ 23494 23707
+ 23528 23703
+ 9483 23709
= 23710 23560
= 23709 1
+ 23509 23697
+ 23496 23713
+ 23528 23702
+ 23533 23715
= 23716 23567
= 23715 1
+ 23509 23696
+ 23500 23719
+ 23528 23701
+ 23536 23721
= 23722 23574
+ 23528 23576
+ 23528 1
+ 23539 23725
= 23724 23726
* 471 6308
* 112 23728
* 17 23729
+ 23730 8
+ 23730 1
+ 5 23732
= 23731 23733
all 23734
spec 34 23509 4279
spec 23735 23502 23736
spec 23727 23511 23737
refl 23720
law 23739
subst 23723 23719 23621 23738 23740
+ 23528 23574
+ 23536 23725
= 23742 23743
spec 23735 23500 23736
spec 23744 23696 23745
subst 23718 23720 23622 23741 23746
refl 23714
law 23748
subst 23717 23713 23622 23747 23749
+ 23528 23567
+ 23533 23725
= 23751 23752
spec 23735 23496 23736
spec 23753 23697 23754
subst 23712 23714 23623 23750 23755
refl 23708
law 23757
subst 23711 23707 23623 23756 23758
+ 23528 23560
+ 9483 23725
= 23760 23761
spec 23735 23494 23736
spec 23762 23698 23763
subst 23706 23708 23624 23759 23764
+ 23511 23522
+ 23509 23766
+ 15921 23542
+ 23528 23768
= 23769 23725
= 23768 1
+ 23511 23521
+ 23494 23772
+ 15921 23541
+ 9483 23774
= 23775 23560
= 23774 1
+ 23511 23520
+ 23496 23778
+ 15921 23540
+ 23533 23780
= 23781 23567
= 23780 1
+ 23511 23502
+ 23500 23784
+ 15921 23539
+ 23536 23786
= 23787 23574
+ 15921 1
+ 1 15921
= 23789 23790
spec 15 23511 4279
spec 23791 23502 23792
refl 23785
law 23794
subst 23788 23784 23696 23793 23795
+ 15921 23574
+ 23536 23789
= 23797 23798
* 112 15928
* 17 23800
+ 23801 8
+ 23801 1
+ 5 23803
= 23802 23804
all 23805
spec 34 23511 4279
spec 23806 23500 23807
spec 23799 23502 23808
subst 23783 23785 23697 23796 23809
refl 23779
law 23811
subst 23782 23778 23697 23810 23812
+ 15921 23567
+ 23533 23789
= 23814 23815
spec 23806 23496 23807
spec 23816 23520 23817
subst 23777 23779 23698 23813 23818
refl 23773
law 23820
subst 23776 23772 23698 23819 23821
+ 15921 23560
+ 9483 23789
= 23823 23824
spec 23806 23494 23807
spec 23825 23521 23826
subst 23771 23773 23699 23822 23827
refl 23767
law 23829
subst 23770 23766 23699 23828 23830
+ 23529 1
+ 23528 23789
= 23832 23833
+ 23730 5
+ 23835 1
= 23836 23731
all 23837
spec 23 23509 4279
spec 23838 23511 23839
spec 23834 23522 23840
subst 23695 23767 23700 23831 23841
subst 23695 23700 23624 23765 23842
refl 23691
law 23844
subst 23694 23690 23624 23843 23845
+ 23530 1
+ 23525 23832
= 23847 23848
+ 23654 5
+ 23850 1
= 23851 23655
all 23852
spec 23 23506 4279
spec 23853 23512 23854
spec 23849 23522 23855
subst 23620 23691 23625 23846 23856
subst 23620 23625 23548 23689 23857
refl 23616
law 23859
subst 23619 23615 23548 23858 23860
+ 23531 1
+ 15918 23847
= 23862 23863
+ 15940 5
+ 23865 1
= 23866 23581
all 23867
spec 23 23503 4279
spec 23868 23513 23869
spec 23864 23522 23870
subst 23544 23616 23549 23861 23871
subst 23544 23549 23518 23614 23872
+ 23514 22854
+ 23531 22860
= 23875 23862
= 22860 1
+ 23494 23502
* 6879 23878
+ 9483 23539
* 5727 23880
= 23881 1
+ 23496 23500
+ 23878 23883
+ 23533 23536
+ 23880 23885
= 23886 1
+ 23502 23883
+ 23494 23888
+ 23539 23885
+ 9483 23890
= 23891 23560
= 23890 1
+ 23502 23500
+ 23496 23894
+ 23539 23536
+ 23533 23896
= 23897 23567
+ 1 23539
= 23576 23899
spec 15 23502 4279
spec 23900 23500 23901
refl 23895
law 23903
subst 23898 23894 23520 23902 23904
+ 23539 23567
+ 23533 23576
= 23906 23907
* 254 912
* 112 23909
* 17 23910
+ 23911 8
+ 23911 1
+ 5 23913
= 23912 23914
all 23915
spec 34 23502 4279
spec 23916 23496 23917
spec 23908 23500 23918
subst 23893 23895 23521 23905 23919
refl 23889
law 23921
subst 23892 23888 23521 23920 23922
+ 23880 1
+ 9483 23576
= 23924 23925
* 17 2837
+ 23927 5
+ 23928 1
+ 23927 8
= 23929 23930
all 23931
spec 23 23494 4279
spec 23932 23502 23933
spec 23926 23883 23934
subst 23887 23889 23522 23923 23935
* 51 23878
* 254 23878
+ 23937 23938
* 51 23880
* 471 23880
+ 23940 23941
= 23942 1
+ 23878 23938
+ 23880 23941
= 23945 23924
= 23941 1
* 254 23494
* 254 23502
+ 23948 23949
* 471 9483
* 471 23539
+ 23951 23952
= 23953 1
+ 23496 23949
+ 23533 23952
= 23956 23567
= 23952 1
* 254 23501
* 1 23959
* 471 23538
* 5 23961
= 23962 59
= 23961 1
* 254 15003
* 5 23965
* 471 23537
* 17 23967
= 23968 70
= 23967 1
* 2837 471
* 11618 1
* 127 6429
= 23972 23973
* 15982 1
* 254 59
= 23975 23976
all 23977
spec 86 112 4279
spec 23978 254 23979
spec 23974 471 23980
* 9525 471
* 471 127
* 23983 508
= 23984 6171
spec 15017 112 15018
refl 23982
law 23987
subst 23985 9525 2837 23986 23988
= 1 23984
* 23983 1
* 471 7612
= 23991 23992
spec 15968 112 15969
spec 23993 471 23994
subst 23990 23982 23965 23995 23988
subst 23970 23982 23971 23989 23996
subst 23970 23971 23498 23981 23997
refl 23966
law 23999
subst 23969 23965 23498 23998 24000
* 2773 15003
spec 15979 15003 15980
* 15982 15003
* 10134 23537
* 1 23537
= 24005 24006
refl 24004
law 24008
subst 24007 15982 2773 15987 24009
= 1 24005
spec 15994 15003 15995
subst 24011 24004 23959 24012 24009
subst 23964 24004 24002 24010 24013
subst 23964 24002 23966 24003 24014
subst 23964 23966 23499 24001 24015
refl 23960
law 24017
subst 23963 23959 23499 24016 24018
* 9495 23501
* 2724 1
* 5 6429
= 24021 24022
spec 85 254 6340
spec 24023 23501 24024
* 8951 23501
* 6397 23538
* 1 23538
= 24027 24028
refl 24026
law 24030
subst 24029 8951 9495 15019 24031
= 1 24027
spec 15968 1 15969
spec 9554 23501 24034
subst 24033 24026 23949 24035 24031
subst 23958 24026 24020 24032 24036
subst 23958 24020 23960 24025 24037
subst 23958 23960 23500 24019 24038
refl 23955
law 24040
subst 23957 23949 23500 24039 24041
+ 1 23952
= 23953 24043
= 23951 1
* 254 3566
* 1 24046
* 471 9482
* 5 24048
= 24049 59
= 24048 1
* 5 9525
* 17 23983
= 24053 70
refl 24052
law 24055
subst 24054 9525 2837 23986 24056
* 2773 112
spec 15979 112 15980
* 15982 112
* 10134 127
= 24061 6078
refl 24060
law 24063
subst 24062 15982 2773 15987 24064
= 1 24061
spec 15994 112 15995
subst 24066 24060 24046 24067 24064
subst 24051 24060 24058 24065 24068
subst 24051 24058 24052 24059 24069
subst 24051 24052 23495 24057 24070
refl 24047
law 24072
subst 24050 24046 23495 24071 24073
* 9495 3566
spec 24023 3566 24024
* 8951 3566
* 6397 9482
* 1 9482
= 24078 24079
refl 24077
law 24081
subst 24080 8951 9495 15019 24082
= 1 24078
spec 9554 3566 24034
subst 24084 24077 23948 24085 24082
subst 24045 24077 24075 24083 24086
subst 24045 24075 24047 24076 24087
subst 24045 24047 23496 24074 24088
refl 23950
law 24090
subst 24044 23948 23496 24089 24091
subst 23954 23955 23883 24042 24092
* 471 23560
+ 23951 6429
= 24094 24095
spec 16116 23494 16117
spec 24096 23502 24097
subst 23947 23950 23883 24093 24098
refl 23944
law 24100
subst 23946 23938 23883 24099 24101
+ 1 23941
= 23942 24103
= 23940 1
* 51 23494
* 51 23502
+ 24106 24107
* 51 9483
* 51 23539
+ 24109 24110
= 24111 1
+ 23494 24107
+ 9483 24110
= 24114 23560
spec 56 23502 4279
refl 24113
law 24117
subst 24115 24107 23502 24116 24118
+ 1 24110
= 24111 24120
spec 56 23494 4279
refl 24108
law 24123
subst 24121 24106 23494 24122 24124
subst 24112 24113 23878 24119 24125
* 51 23560
+ 24109 55
= 24127 24128
* 51 8
+ 372 55
= 24130 24131
all 24132
spec 74 51 4279
spec 24133 23494 24134
spec 24129 23502 24135
subst 24105 24108 23878 24126 24136
refl 23939
law 24138
subst 24104 23937 23878 24137 24139
subst 23943 23944 23884 24102 24140
spec 15069 23878 15070
subst 23882 23939 23884 24141 24142
subst 23882 23884 23522 23936 24143
* 6879 22853
* 5727 22859
= 24146 15067
= 22859 1
* 1 2724
+ 64 24149
* 24150 112
* 16150 127
= 24152 1
* 64 112
* 24149 112
+ 24154 24155
* 15945 127
+ 9486 24157
= 24158 1
+ 23494 24155
+ 9483 24157
= 24161 23560
= 24157 1
* 2724 112
* 1 24164
* 6386 127
* 5 24166
= 24167 59
= 24166 1
* 5 15051
* 508 127
* 17 24171
= 24172 70
spec 6402 112 6403
refl 24170
law 24175
subst 24173 15051 15003 24174 24176
spec 6389 112 6395
subst 24169 24170 23501 24177 24178
refl 24165
law 24180
subst 24168 24164 23501 24179 24181
* 15945 1
* 5 6387
= 24183 24184
spec 85 2724 6340
spec 24185 112 24186
subst 24163 24165 23502 24182 24187
refl 24160
law 24189
subst 24162 24155 23502 24188 24190
+ 1 24157
= 24158 24192
spec 6526 112 6527
refl 24156
law 24195
subst 24193 24154 23494 24194 24196
subst 24159 24160 23878 24191 24197
* 16150 1
+ 6524 24183
= 24199 24200
+ 9487 5
* 24202 1
+ 9488 59
= 24203 24204
all 24205
spec 80 64 4279
spec 24206 24149 24207
spec 24201 112 24208
subst 24153 24156 23878 24198 24209
= 22859 6078
= 15913 1
* 6496 1
= 16221 1
+ 59 24021
= 16226 1
+ 64 24021
+ 6310 1
= 16230 24218
= 16225 1
* 5 6422
= 16234 1
* 64 471
spec 6526 471 6527
= 16239 6171
refl 2286
law 24226
subst 24225 59 64 6484 24227
= 1 16239
spec 84 471 6537
subst 24229 2286 24221 24230 24227
subst 24222 2286 24223 24228 24231
subst 24222 24223 24149 24224 24232
= 16250 70
refl 24022
law 24235
subst 24234 6429 6422 6434 24236
spec 6389 1 6395
subst 24220 24022 24221 24237 24238
subst 24220 24221 24149 24233 24239
refl 24217
law 24241
subst 24219 24021 24149 24240 24242
+ 1 16225
= 16226 24244
refl 24215
law 24246
subst 24245 59 64 6484 24247
subst 24216 24217 24150 24243 24248
spec 6592 1 6598
subst 24214 24215 24150 24249 24250
= 15913 64
refl 22852
law 24253
subst 24252 1130 6496 6640 24254
subst 24212 24213 24150 24251 24255
subst 24211 22852 24150 24256 23489
subst 24148 24151 23878 24210 24257
refl 24145
law 24259
subst 24147 22853 23878 24258 24260
* 1 22859
= 22860 24262
refl 22854
law 24264
subst 24263 255 6879 14948 24265
subst 23877 24145 23879 24261 24266
subst 23877 23879 23522 24144 24267
refl 23874
law 24269
subst 23876 22854 23522 24268 24270
+ 1 22860
= 22861 24272
= 22858 1
+ 23503 23506
* 5727 24275
+ 15918 23525
* 5729 24277
= 24278 1
+ 24275 23512
+ 24277 1
+ 15918 23650
= 24281 24282
spec 23868 23506 23869
spec 24283 23512 24284
* 51 24275
* 471 24275
+ 24286 24287
* 51 24277
* 508 24277
+ 24289 24290
= 24291 1
+ 24275 24287
+ 24277 24290
= 24294 24281
= 24290 1
+ 23511 23509
spec 23791 23509 23792
* 471 23503
* 471 23506
+ 24299 24300
* 508 15918
* 508 23525
+ 24302 24303
= 24304 1
+ 23511 24300
+ 15921 24303
= 24307 23789
= 24303 1
* 471 23505
* 1 24310
* 508 23524
* 5 24312
= 24313 59
= 24312 1
* 471 23504
* 5 24316
* 508 23497
* 17 24318
= 24319 70
= 24318 1
* 471 254
* 127 24322
* 254 5583
= 24324 8951
spec 6402 254 6403
refl 24323
law 24327
subst 24325 24322 23497 24326 24328
* 11618 254
* 15919 1
* 254 6343
= 24331 24332
spec 9555 471 9556
spec 24333 254 24334
* 23983 254
* 16172 471
= 24337 6422
spec 6402 127 6403
refl 24336
law 24340
subst 24338 23983 11618 24339 24341
= 1 24337
* 16172 1
* 508 8951
= 24344 24345
spec 6412 127 6413
spec 24346 254 24347
subst 24343 24336 24316 24348 24341
subst 24321 24336 24330 24342 24349
subst 24321 24330 24323 24335 24350
subst 24321 24323 23507 24329 24351
refl 24317
law 24353
subst 24320 24316 23507 24352 24354
* 2724 23504
spec 6389 23504 6395
* 6397 23504
* 6399 23497
* 1 23497
= 24359 24360
refl 24358
law 24362
subst 24361 6397 2724 6404 24363
= 1 24359
spec 6411 23504 6414
subst 24365 24358 24310 24366 24363
subst 24315 24358 24356 24364 24367
subst 24315 24356 24317 24357 24368
subst 24315 24317 23508 24355 24369
refl 24311
law 24371
subst 24314 24310 23508 24370 24372
* 6422 23505
spec 6426 23505 6427
* 6429 23505
* 6327 23524
* 1 23524
= 24377 24378
refl 24376
law 24380
subst 24379 6429 6422 6434 24381
= 1 24377
spec 6441 23505 6442
subst 24383 24376 24300 24384 24381
subst 24309 24376 24374 24382 24385
subst 24309 24374 24311 24375 24386
subst 24309 24311 23509 24373 24387
refl 24306
law 24389
subst 24308 24300 23509 24388 24390
+ 1 24303
= 24304 24392
= 24302 1
* 471 8949
* 1 24395
* 508 8952
* 5 24397
= 24398 59
= 24397 1
* 5 23983
= 16173 70
refl 24401
law 24403
subst 24402 23983 11618 24339 24404
* 2724 127
spec 6389 127 6395
* 6397 127
* 6399 254
= 24409 9495
refl 24408
law 24411
subst 24410 6397 2724 6404 24412
= 1 24409
spec 6411 127 6414
subst 24414 24408 24395 24415 24412
subst 24400 24408 24406 24413 24416
subst 24400 24406 24401 24407 24417
subst 24400 24401 23510 24405 24418
refl 24396
law 24420
subst 24399 24395 23510 24419 24421
* 6422 8949
spec 6426 8949 6427
* 6429 8949
* 6327 8952
= 24426 14959
refl 24425
law 24428
subst 24427 6429 6422 6434 24429
= 1 24426
spec 6441 8949 6442
subst 24431 24425 24299 24432 24429
subst 24394 24425 24423 24430 24433
subst 24394 24423 24396 24424 24434
subst 24394 24396 23511 24422 24435
refl 24301
law 24437
subst 24393 24299 23511 24436 24438
subst 24305 24306 24297 24391 24439
* 508 23578
+ 24302 6343
= 24441 24442
* 912 8
+ 6345 5740
= 24444 24445
all 24446
spec 74 471 4279
spec 24447 23503 24448
spec 24443 23506 24449
subst 24296 24301 24297 24440 24450
subst 24296 24297 23512 24298 24451
refl 24293
law 24453
subst 24295 24287 23512 24452 24454
+ 1 24290
= 24291 24456
= 24289 1
* 51 23503
* 51 23506
+ 24459 24460
* 51 15918
* 51 23525
+ 24462 24463
= 24464 1
+ 23503 24460
+ 15918 24463
= 24467 23578
spec 56 23506 4279
refl 24466
law 24470
subst 24468 24460 23506 24469 24471
+ 1 24463
= 24464 24473
spec 56 23503 4279
refl 24461
law 24476
subst 24474 24459 23503 24475 24477
subst 24465 24466 24275 24472 24478
* 51 23578
+ 24462 55
= 24480 24481
spec 24133 23503 24134
spec 24482 23506 24483
subst 24458 24461 24275 24479 24484
refl 24288
law 24486
subst 24457 24286 24275 24485 24487
subst 24292 24293 24280 24455 24488
spec 6626 24275 6633
subst 24279 24288 24280 24489 24490
subst 24279 24280 23514 24285 24491
* 5727 22850
* 5729 22857
= 24494 6624
= 22857 1
* 1 2773
+ 64 24497
* 24498 127
* 14515 254
= 24500 1
* 64 127
* 24497 127
+ 24502 24503
* 14514 254
+ 16155 24505
= 24506 1
+ 23503 24503
+ 15918 24505
= 24509 23578
= 24505 1
* 2773 127
* 1 24512
* 9995 254
* 5 24514
= 24515 59
= 24514 1
* 5 4623
* 17 24322
= 24519 70
spec 15017 127 15018
refl 24518
law 24522
subst 24520 4623 23504 24521 24523
spec 15979 127 15980
subst 24517 24518 23505 24524 24525
refl 24513
law 24527
subst 24516 24512 23505 24526 24528
* 14514 1
* 5 10087
= 24530 24531
spec 85 2773 6340
spec 24532 127 24533
subst 24511 24513 23506 24529 24534
refl 24508
law 24536
subst 24510 24503 23506 24535 24537
+ 1 24505
= 24506 24539
spec 6526 127 6527
refl 24504
law 24542
subst 24540 24502 23503 24541 24543
subst 24507 24508 24275 24538 24544
* 14515 1
+ 6524 24530
= 24546 24547
spec 24206 24497 24207
spec 24548 127 24549
subst 24501 24504 24275 24545 24550
= 22857 9495
= 22856 1
* 5 14909
= 14518 1
* 5 9495
+ 59 24556
= 14522 1
+ 64 24556
= 14526 24218
= 14521 1
* 64 254
spec 6526 254 6527
= 14533 6422
refl 1383
law 24565
subst 24564 59 64 6484 24566
= 1 14533
spec 84 254 6537
subst 24568 1383 24556 24569 24566
subst 24561 1383 24562 24567 24570
subst 24561 24562 24497 24563 24571
refl 24559
law 24573
subst 24560 24556 24497 24572 24574
+ 1 14521
= 14522 24576
refl 24557
law 24578
subst 24577 59 64 6484 24579
subst 24558 24559 24498 24575 24580
spec 11466 1 11467
spec 72 9495 24582
subst 24555 24557 24498 24581 24583
= 22856 70
= 1130 1
* 6879 1
= 6605 1
+ 55 8951
= 6608 1
+ 1 8951
= 6611 8
refl 24591
law 24593
subst 24592 8951 9495 15019 24594
+ 1 6397
= 6608 24596
spec 56 1 4279
refl 24589
law 24599
subst 24597 55 1 24598 24600
subst 24590 24591 14909 24595 24601
spec 15069 1 15070
subst 24588 24589 14909 24602 24603
= 1130 64
refl 22371
law 24606
subst 24605 255 6879 14948 24607
subst 24586 24587 14909 24604 24608
refl 22849
law 24610
subst 24585 22371 14909 24609 24611
subst 24553 24554 24498 24584 24612
subst 24552 22849 24498 24613 23265
subst 24496 24499 24275 24551 24614
refl 24493
law 24616
subst 24495 22850 24275 24615 24617
* 1 22857
= 22858 24619
refl 22851
law 24621
subst 24620 472 5727 5790 24622
subst 24274 24493 24276 24618 24623
subst 24274 24276 23514 24492 24624
refl 22855
law 24626
subst 24273 22851 23514 24625 24627
subst 22862 23874 23523 24271 24628
subst 22862 23523 23518 23873 24629
subst 23519 22855 23518 24630 24627
* 5 23497
* 1 24632
+ 24633 24149
+ 24497 24634
+ 64 24635
* 24636 7559
* 17 5723
* 5 24638
+ 24639 15945
+ 14514 24640
+ 6310 24641
+ 127 254
* 24642 24643
= 24644 1
+ 23494 23503
+ 24646 23547
+ 9483 15918
+ 24648 23552
= 24649 1
+ 24648 1
= 24651 23610
spec 23932 23503 23933
spec 24652 23547 24653
subst 24650 23557 23518 23608 24654
* 64 7559
* 24635 7559
+ 24656 24657
* 6310 24643
* 24641 24643
+ 24659 24660
= 24661 1
+ 24646 24657
+ 24648 24660
= 24664 24651
= 24660 1
+ 23496 23506
+ 24667 23622
+ 23533 23525
+ 24669 23627
= 24670 1
+ 24669 1
= 24672 23676
* 112 15919
* 17 24674
+ 24675 5
+ 24676 1
+ 24675 8
= 24677 24678
all 24679
spec 23 23496 4279
spec 24680 23506 24681
spec 24673 23622 24682
subst 24671 23639 23547 23674 24683
* 24497 7559
* 24634 7559
+ 24685 24686
* 14514 24643
* 24640 24643
+ 24688 24689
= 24690 1
+ 24667 24686
+ 24669 24689
= 24693 24672
= 24689 1
+ 23500 23509
+ 24696 23696
+ 23536 23528
+ 24698 23701
= 24699 1
+ 24698 1
= 24701 23743
* 254 6308
* 112 24703
* 17 24704
+ 24705 5
+ 24706 1
+ 24705 8
= 24707 24708
all 24709
spec 23 23500 4279
spec 24710 23509 24711
spec 24702 23696 24712
subst 24700 23720 23622 23741 24713
* 24633 7559
* 24149 7559
+ 24715 24716
* 24639 24643
* 15945 24643
+ 24718 24719
= 24720 1
+ 24696 24716
+ 24698 24719
= 24723 24701
= 24719 1
* 24149 127
+ 24155 24726
+ 24157 16156
= 24728 1
+ 23502 24726
+ 23539 16156
= 24731 23576
= 16156 1
* 1 24406
= 16167 59
= 16166 1
subst 24736 24401 23510 24405 24407
refl 24734
law 24738
subst 24735 24406 23510 24737 24739
spec 24185 127 24186
subst 24733 24734 23511 24740 24741
refl 24730
law 24743
subst 24732 24726 23511 24742 24744
+ 1 16156
= 24728 24746
refl 24727
law 24748
subst 24747 24155 23502 24188 24749
subst 24729 24730 23696 24745 24750
* 15945 128
+ 24157 24183
= 24752 24753
* 15947 8
* 15947 5
+ 24756 16190
= 24755 24757
all 24758
spec 74 24149 4279
spec 24759 112 24760
spec 24754 127 24761
subst 24725 24727 23696 24751 24762
refl 24722
law 24764
subst 24724 24716 23696 24763 24765
+ 1 24719
= 24720 24767
= 24718 1
* 24633 112
* 24633 127
+ 24770 24771
* 24639 127
* 24639 254
+ 24773 24774
= 24775 1
+ 23500 24771
+ 23536 24774
= 24778 23574
= 24774 1
* 24632 127
* 1 24781
* 24638 254
* 5 24783
= 24784 59
= 24783 1
* 23497 127
* 5 24787
* 5723 254
* 17 24789
= 24790 70
= 24789 1
* 254 11618
* 471 15919
= 24794 1
* 23504 471
* 23497 1
* 254 6429
= 24797 24798
spec 9555 254 9556
spec 24799 471 24800
* 4623 471
* 24322 508
= 24803 6171
refl 24802
law 24805
subst 24804 4623 23504 24521 24806
= 1 24803
* 24322 1
* 471 8951
= 24809 24810
spec 15968 127 15969
spec 24811 471 24812
subst 24808 24802 24793 24813 24806
subst 24795 24802 24796 24807 24814
subst 24795 24796 23507 24801 24815
* 254 23983
* 471 16172
= 24818 6429
refl 24817
law 24820
subst 24819 23983 11618 24339 24821
* 5723 1
* 471 6343
= 24823 24824
spec 15968 471 15969
spec 24825 127 24826
subst 24792 24817 24793 24822 24827
subst 24792 24793 23507 24816 24828
refl 24788
law 24830
subst 24791 24787 23507 24829 24831
* 24638 1
* 17 24823
= 24833 24834
spec 6393 23497 6394
spec 24835 127 24836
subst 24786 24788 23508 24832 24837
refl 24782
law 24839
subst 24785 24781 23508 24838 24840
* 24639 1
* 5 24833
= 24842 24843
spec 85 24632 6340
spec 24844 127 24845
subst 24780 24782 23509 24841 24846
refl 24777
law 24848
subst 24779 24771 23509 24847 24849
+ 1 24774
= 24775 24851
= 24773 1
* 24632 112
* 1 24854
* 24638 127
* 5 24856
= 24857 59
= 24856 1
* 23497 112
* 5 24860
* 5723 127
* 17 24862
= 24863 70
= 24862 1
* 254 15051
* 471 24171
= 24867 6429
refl 24866
law 24869
subst 24868 15051 15003 24174 24870
spec 24825 112 24826
subst 24865 24866 23965 24871 24872
subst 24865 23965 23498 23998 24873
refl 24861
law 24875
subst 24864 24860 23498 24874 24876
spec 24835 112 24836
subst 24859 24861 23499 24877 24878
refl 24855
law 24880
subst 24858 24854 23499 24879 24881
spec 24844 112 24845
subst 24853 24855 23500 24882 24883
refl 24772
law 24885
subst 24852 24770 23500 24884 24886
subst 24776 24777 24696 24850 24887
* 24639 128
+ 24773 24842
= 24889 24890
* 112 6308
* 17 24892
* 24893 8
* 24893 5
* 24893 1
+ 24895 24896
= 24894 24897
all 24898
spec 74 24633 4279
spec 24899 112 24900
spec 24891 127 24901
subst 24769 24772 24696 24888 24902
refl 24717
law 24904
subst 24768 24715 24696 24903 24905
subst 24721 24722 24697 24766 24906
* 24640 1
+ 24842 24183
= 24908 24909
+ 24893 5
* 24911 1
+ 24896 59
= 24912 24913
all 24914
spec 80 24633 4279
spec 24915 24149 24916
spec 24910 7559 24917
subst 24695 24717 24697 24907 24918
subst 24695 24697 23622 24714 24919
refl 24692
law 24921
subst 24694 24686 23622 24920 24922
+ 1 24689
= 24690 24924
= 24688 1
* 24497 112
+ 24927 24503
* 14514 127
+ 24929 24505
= 24930 1
+ 23496 24503
+ 23533 24505
= 24933 23567
refl 24932
law 24935
subst 24934 24503 23506 24535 24936
= 24930 24539
= 24929 1
* 1 24058
* 9995 127
* 5 24941
= 24942 59
= 24941 1
subst 24944 24052 23495 24057 24059
refl 24940
law 24946
subst 24943 24058 23495 24945 24947
spec 24532 112 24533
subst 24939 24940 23496 24948 24949
refl 24928
law 24951
subst 24938 24927 23496 24950 24952
subst 24931 24932 24667 24937 24953
* 14514 128
+ 24929 24530
= 24955 24956
* 17539 8
* 17539 5
* 17539 1
+ 24959 24960
= 24958 24961
all 24962
spec 74 24497 4279
spec 24963 112 24964
spec 24957 127 24965
subst 24926 24928 24667 24954 24966
refl 24687
law 24968
subst 24925 24685 24667 24967 24969
subst 24691 24692 24668 24923 24970
* 24641 1
+ 24530 24908
= 24972 24973
+ 17539 5
* 24975 1
+ 24960 59
= 24976 24977
all 24978
spec 80 24497 4279
spec 24979 24634 24980
spec 24974 7559 24981
subst 24666 24687 24668 24971 24982
subst 24666 24668 23547 24684 24983
refl 24663
law 24985
subst 24665 24657 23547 24984 24986
+ 1 24660
= 24661 24988
= 24659 1
+ 24154 24502
+ 9486 16155
= 24992 1
+ 23494 24502
+ 9483 16155
= 24995 23560
refl 24994
law 24997
subst 24996 24502 23503 24541 24998
+ 1 16155
= 24992 25000
refl 24991
law 25002
subst 25001 24154 23494 24194 25003
subst 24993 24994 24646 24999 25004
* 6310 128
+ 9486 6524
= 25006 25007
* 9487 8
* 9487 5
+ 25010 9488
= 25009 25011
all 25012
spec 74 64 4279
spec 25013 112 25014
spec 25008 127 25015
subst 24990 24991 24646 25005 25016
refl 24658
law 25018
subst 24989 24656 24646 25017 25019
subst 24662 24663 24647 24987 25020
* 24642 1
+ 6524 24972
= 25022 25023
spec 24206 24635 24207
spec 25024 7559 25025
subst 24645 24658 24647 25021 25026
subst 24645 24647 23518 24655 25027
* 24636 1769
* 24642 1992
= 25030 25022
refl 25029
law 25032
subst 25031 1769 7559 13404 25033
* 1 1992
= 22847 25035
= 22846 1
* 6496 14909
* 6498 6496
= 25039 1
+ 24498 24634
+ 14515 1
+ 14514 1
+ 6310 25043
= 25042 25044
+ 24202 1
+ 9487 8
= 25046 25047
all 25048
spec 23 64 4279
spec 25049 24497 25050
spec 25045 24634 25051
* 2724 14909
+ 24554 25053
* 6386 6496
+ 14518 25055
= 25056 1
+ 24498 25053
+ 14515 25055
= 25059 25042
= 25055 1
+ 24149 24633
+ 15945 1
+ 1 15945
= 25063 25064
spec 15 24149 4279
spec 25065 24633 25066
* 2724 9495
+ 24021 25068
* 6386 2724
+ 16225 25070
= 25071 1
+ 24149 25068
+ 15945 25070
= 25074 25063
= 25070 1
* 5 24360
* 17 6302
= 25078 1
* 64 23497
spec 6526 23497 6527
* 59 23497
* 69 5723
= 25083 6518
refl 25082
law 25085
subst 25084 59 64 6484 25086
= 1 25083
spec 84 23497 6537
subst 25088 25082 25077 25089 25086
subst 25079 25082 25080 25087 25090
subst 25079 25080 24633 25081 25091
* 471 9495
* 5 25093
* 508 2724
* 17 25095
= 25096 70
= 25095 1
* 1 24322
* 5 5583
= 25100 59
refl 25099
law 25102
subst 25101 24322 23497 24326 25103
* 6422 254
spec 6426 254 6427
* 6429 254
* 6327 471
= 25108 6422
refl 25107
law 25110
subst 25109 6429 6422 6434 25111
= 1 25108
spec 6441 254 6442
subst 25113 25107 25093 25114 25111
subst 25098 25107 25105 25112 25115
subst 25098 25105 25099 25106 25116
subst 25098 25099 24360 25104 25117
refl 25094
law 25119
subst 25097 25093 24360 25118 25120
spec 6389 9495 6395
subst 25076 25094 25077 25121 25122
subst 25076 25077 24633 25092 25123
refl 25073
law 25125
subst 25075 25068 24633 25124 25126
+ 1 25070
= 25071 25128
refl 25069
law 25130
subst 25129 24021 24149 24240 25131
subst 25072 25073 25062 25127 25132
* 6386 8
+ 16225 6387
= 25134 25135
* 11808 8
* 11808 5
+ 25138 16181
= 25137 25139
all 25140
spec 74 2724 4279
spec 25141 1 25142
spec 25136 9495 25143
subst 25061 25069 25062 25133 25144
subst 25061 25062 24634 25067 25145
refl 25058
law 25147
subst 25060 25053 24634 25146 25148
+ 1 25055
= 25056 25150
refl 25054
law 25152
subst 25151 24554 24498 24584 25153
subst 25057 25058 25041 25149 25154
spec 6592 14909 6598
subst 25040 25054 25041 25155 25156
subst 25040 25041 24636 25052 25157
* 6496 22371
* 6498 1130
= 25160 6590
refl 25159
law 25162
subst 25161 22371 14909 24609 25163
* 1 1130
= 22846 25165
refl 22372
law 25167
subst 25166 1130 6496 6640 25168
subst 25037 25159 25038 25164 25169
subst 25037 25038 24636 25158 25170
refl 22373
law 25172
subst 25036 22372 24636 25171 25173
subst 22848 25029 24637 25034 25174
subst 22848 24637 23518 25028 25175
subst 22848 23518 22855 24631 25176
subst 22848 22855 6129 23493 25177
mp 22374 22845 25178
mp 22370 4279 25179
intro 25180
gen 25181
mp 4536 4537 25182
intro 25183
dne 25184
mp 22339 4279 25185
intro 25186
gen 25187
mp 4536 4537 25188
intro 25189
dne 25190
mp 22308 4279 25191
intro 25192
gen 25193
mp 4536 4537 25194
intro 25195
dne 25196
intro 25197
intro 25198
intro 25199
gen 25200
gen 25201
gen 25202
gen 25203
gen 25204
mp 2030 22283 25205
intro 25206
intro 5708
mp 1768 4279 25208
imp 108 12335
imp 1277 25210
spec 12348 1 12349
spec 25211 5 25212
mp 186 25213 4279
mp 204 25214 4279
mp 19138 19139 25215
intro 25216
dne 25217
intro 25218
mp 1845 25209 25219
intro 25220
intro 25221
gen 25222
gen 25223
mp 1851 25207 25224
intro 25225
imp 390 1625
= 1627 254
imp 1794 1695
imp 25229 89
imp 25230 89
imp 25228 25231
imp 25232 89
imp 25233 89
all 25234
imp 25235 89
imp 25236 89
all 25237
imp 25238 89
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 19143 25245
imp 25246 89
imp 25227 25247
imp 25248 89
= 1056 0
imp 25250 89
all 25251
imp 25252 89
imp 25253 191
= 2 254
imp 25255 89
all 25256
imp 25257 89
= 1627 912
imp 1551 1730
imp 25260 89
imp 25261 89
imp 25259 25262
imp 25263 89
imp 25264 89
all 25265
imp 25266 89
imp 25267 89
all 25268
imp 25269 89
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 25258 25276
imp 25277 89
imp 25254 25278
imp 25279 89
imp 25280 2599
imp 25281 89
imp 25282 89
imp 1686 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
= 5 55
imp 19477 25292
imp 598 25293
imp 25291 25294
= 3188 0
imp 25296 89
all 25297
imp 25298 89
imp 25299 191
= 2 471
imp 25301 89
all 25302
imp 25303 89
= 1627 945
imp 3222 1730
imp 25306 89
imp 25307 89
imp 25305 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 25319 89
all 25320
imp 25321 89
imp 25304 25322
imp 25323 89
imp 25300 25324
imp 25325 89
imp 25326 1470
imp 25327 89
imp 25328 89
imp 1686 25329
imp 25330 89
imp 25331 89
all 25332
imp 25333 89
imp 25334 89
all 25335
imp 25336 89
imp 1751 1600
imp 1686 25338
imp 25337 25339
all 25340
= 1033 0
imp 25342 89
all 25343
imp 25344 89
imp 25345 191
= 2 508
imp 25347 89
all 25348
imp 25349 89
= 1627 1046
imp 1085 1730
imp 25352 89
imp 25353 89
imp 25351 25354
imp 25355 89
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
all 25360
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 25365 89
all 25366
imp 25367 89
imp 25350 25368
imp 25369 89
imp 25346 25370
imp 25371 89
imp 25372 1470
imp 25373 89
imp 25374 89
imp 1686 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25280 1600
imp 1686 25384
imp 25383 25385
all 25386
all 25387
imp 22216 191
imp 8806 1447
imp 25390 89
imp 25391 89
imp 22222 25392
imp 25393 89
imp 25394 89
all 25395
imp 25396 89
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
imp 25403 89
all 25404
imp 25405 89
imp 22221 25406
imp 25407 89
imp 25389 25408
imp 25409 89
imp 25410 1470
imp 25411 89
imp 25412 89
imp 1259 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
all 25419
imp 25420 89
imp 21179 191
imp 3222 1578
imp 25423 89
imp 25424 89
imp 21185 25425
imp 25426 89
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
all 25431
imp 25432 89
imp 25433 89
all 25434
imp 25435 89
imp 25436 89
all 25437
imp 25438 89
imp 21184 25439
imp 25440 89
imp 25422 25441
imp 25442 89
imp 25443 1600
imp 1505 25444
imp 25421 25445
all 25446
all 25447
all 25448
spec 1607 5 4279
spec 25449 0 25450
spec 25388 1 25451
spec 25341 51 25452
spec 25295 51 25453
mp 1763 25454 4279
mp 598 25455 4279
spec 1716 5 4279
mp 25249 25456 25457
subst 104 19009 51 4313 25458
intro 25459
gen 25460
gen 25461
mp 1766 25226 25462
intro 25463
* 55 51
= 25465 1
+ 0 5
= 25467 5
+ 0 17
= 25469 17
= 25465 5
imp 19147 1625
imp 1224 1695
imp 25473 89
imp 25474 89
imp 19456 25475
imp 25476 89
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
all 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 19455 25489
imp 25490 89
imp 25472 25491
imp 25492 89
imp 25471 25493
imp 542 25494
imp 598 25495
imp 577 25496
imp 25470 25497
= 1627 112
imp 1721 1625
imp 1358 1695
imp 25501 89
imp 25502 89
imp 1727 25503
imp 25504 89
imp 25505 89
all 25506
imp 25507 89
imp 25508 89
all 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
imp 1726 25517
imp 25518 89
imp 25500 25519
imp 25520 89
imp 1688 25521
imp 1156 25522
imp 1686 25523
imp 19257 25524
imp 25499 25525
all 25526
= 7264 127
imp 25253 1625
imp 1551 1695
imp 25530 89
imp 25531 89
imp 25259 25532
imp 25533 89
imp 25534 89
all 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
all 25544
imp 25545 89
imp 25258 25546
imp 25547 89
imp 25529 25548
imp 25549 89
imp 1688 25550
imp 8766 25551
imp 1686 25552
imp 1662 25553
imp 25528 25554
all 25555
all 25556
imp 25299 1625
imp 3222 1695
imp 25559 89
imp 25560 89
imp 25305 25561
imp 25562 89
imp 25563 89
all 25564
imp 25565 89
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 25304 25575
imp 25576 89
imp 25558 25577
imp 25578 89
imp 1688 25579
imp 1156 25580
imp 1686 25581
imp 1794 25582
imp 25228 25583
all 25584
all 25585
all 25586
imp 25345 1038
imp 1686 1162
imp 25589 89
imp 25590 89
imp 1085 25591
imp 25592 89
imp 25593 89
imp 25351 25594
imp 25595 89
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 25350 25608
imp 25609 89
imp 25588 25610
imp 25611 89
imp 1261 25612
imp 1156 25613
imp 1686 25614
imp 1224 25615
imp 19456 25616
all 25617
all 25618
all 25619
all 25620
spec 22253 0 22254
spec 25621 51 25622
spec 25587 5 25623
spec 25557 1 25624
spec 25527 51 25625
spec 25498 1 25626
spec 3 5 4279
mp 25468 25627 25628
mp 994 25629 4279
mp 598 25630 4279
mp 994 25631 4279
* 372 51
= 25633 1
= 25633 52
refl 25465
law 25636
subst 25635 55 1 24598 25637
subst 25634 52 1 10062 25638
mp 25466 25632 25639
mp 25249 4279 25640
intro 25641
gen 25642
mp 1026 19174 25643
intro 25644
dne 25645
gen 25646
mp 1717 25464 25647
intro 25648
spec 181 471 4279
imp 2388 6737
imp 8958 25651
imp 108 9952
imp 8871 25653
all 25654
spec 125 472 4279
spec 25655 254 25656
spec 25652 471 25657
mp 1037 25658 4279
spec 1042 112 4279
mp 1188 25660 4279
intro 25661
mp 1044 25659 25662
mp 22177 25650 25663
intro 25664
dne 25665
intro 25666
mp 1039 4279 25667
+ 912 471
= 25669 945
imp 15497 9689
imp 25671 89
imp 25672 89
imp 2506 25673
imp 25674 89
imp 25675 89
imp 3222 25676
imp 25677 89
imp 25678 89
imp 25670 25679
imp 25680 89
imp 25681 89
all 25682
imp 25683 89
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
all 25688
imp 25689 89
spec 1180 112 4279
+ 508 254
= 25692 912
= 1033 1526
imp 25694 89
all 25695
imp 25696 89
+ 1531 508
= 17 25698
imp 25699 89
all 25700
imp 25701 89
imp 25702 89
imp 25697 25703
imp 25704 89
imp 25705 89
imp 1523 25706
imp 25707 89
imp 25708 89
imp 386 25709
imp 25710 89
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
all 25715
imp 25716 89
imp 23106 89
imp 4534 25718
imp 25719 89
imp 25720 89
imp 1575 25721
imp 25722 89
imp 25723 89
imp 25717 25724
imp 25725 89
imp 25726 89
imp 25693 25727
imp 25728 89
imp 25729 89
all 25730
imp 25731 89
imp 25732 89
all 25733
imp 25734 89
spec 25688 17 4279
imp 23074 89
imp 8766 25737
imp 25738 89
imp 25739 89
imp 1224 25740
imp 25741 89
imp 25742 89
imp 9172 25743
imp 25744 89
imp 25745 89
imp 9574 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
spec 25733 5 4279
spec 25749 1 4279
mp 1188 4279 4279
mp 1224 4279 4279
mp 1156 4279 4279
mp 1261 25756 4279
intro 25757
mp 1281 20187 25758
intro 25759
mp 1284 25755 25760
intro 25761
mp 1287 25754 25762
intro 25763
mp 1290 25753 25764
intro 25765
mp 25751 25752 25766
intro 25767
mp 25735 25736 25768
intro 25769
mp 25690 25691 25770
intro 25771
intro 25772
mp 1183 25668 25773
intro 25774
intro 25775
intro 25776
intro 25777
intro 25778
intro 25779
gen 25780
gen 25781
gen 25782
gen 25783
gen 25784
gen 25785
gen 25786
mp 1620 25649 25787
intro 25788
imp 1037 2283
imp 1122 2291
imp 25791 89
imp 25792 89
imp 1085 25793
imp 25794 89
imp 25795 89
imp 1047 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
all 25805
imp 25806 89
imp 25807 89
all 25808
imp 25809 89
imp 1044 25810
imp 25811 89
imp 25790 25812
imp 25813 89
imp 13972 104
imp 8985 25815
imp 9203 104
imp 14745 25817
all 25818
imp 14811 191
imp 9020 1416
imp 25821 89
imp 25822 89
imp 14817 25823
imp 25824 89
imp 25825 89
all 25826
imp 25827 89
imp 25828 89
all 25829
imp 25830 89
imp 25831 89
all 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
imp 14816 25837
imp 25838 89
imp 25820 25839
imp 25840 89
imp 25841 104
imp 14838 25842
all 25843
all 25844
spec 1442 471 4279
spec 25845 254 25846
spec 25819 1 25847
spec 25816 17 25848
mp 1468 25849 4279
mp 25814 25850 4279
subst 4291 1 17 25851 4311
subst 20052 17 1 25852 20158
subst 20016 112 5 20051 25853
subst 14328 59 671 25854 4279
intro 25855
mp 1471 4279 20165
intro 25857
dne 25858
mp 1469 25856 25859
intro 25860
mp 1468 4279 4279
intro 25862
intro 25863
mp 1471 4279 25864
intro 25865
dne 25866
mp 1468 25861 25867
intro 25868
mp 1472 4279 4279
intro 25870
intro 25871
mp 1474 4279 25872
intro 25873
dne 25874
mp 1472 25869 25875
intro 25876
mp 1474 4279 20189
intro 25878
dne 25879
mp 1259 25877 25880
intro 25881
mp 1475 25882 4279
mp 8833 4279 25883
intro 25884
gen 25885
mp 1477 4279 25886
intro 25887
dne 25888
mp 8770 4279 25889
intro 25890
gen 25891
mp 1480 4279 25892
intro 25893
dne 25894
intro 25895
intro 25896
intro 25897
gen 25898
gen 25899
gen 25900
gen 25901
gen 25902
mp 1608 25789 25903
intro 25904
= 127 112
= 254 127
= 471 254
* 471 193
* 254 193
= 25909 25910
* 508 193
= 25912 25909
= 508 471
imp 25913 25914
* 912 193
= 25916 221
= 912 5
imp 25917 25918
all 25919
spec 229 471 4279
spec 25920 254 25921
spec 25915 1 25922
= 6343 6429
* 508 671
= 25925 1
* 254 69
* 69 254
* 671 471
= 25929 1
* 471 671
= 1 25931
= 25931 1
= 25931 6429
refl 25927
law 25935
subst 25934 69 6310 9499 25936
subst 25933 15932 15918 16072 25937
subst 25932 25927 15918 25938 25936
= 25929 6422
refl 25928
law 25941
subst 25940 69 6310 9499 25942
subst 25930 16155 15918 16201 25943
subst 25930 15918 25927 25939 25944
= 1 25929
* 615 471
= 25947 127
imp 4534 25948
imp 17093 25949
imp 17260 25950
imp 17236 25951
imp 23104 25952
= 6575 254
imp 15497 25954
imp 1122 25955
imp 17318 25956
imp 17294 25957
imp 23137 25958
all 25959
imp 2414 16706
imp 8806 25961
imp 17352 25962
imp 23170 25963
all 25964
all 25965
imp 9285 16718
imp 5260 16766
imp 25968 89
imp 25969 89
imp 9315 25970
imp 25971 89
imp 25972 89
imp 9291 25973
imp 25974 89
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
all 25985
imp 25986 89
imp 9290 25987
imp 25988 89
imp 25967 25989
imp 25990 89
imp 4425 16791
imp 8911 25992
imp 9182 25993
imp 25991 25994
all 25995
all 25996
all 25997
spec 17441 254 17518
spec 25998 127 25999
spec 25966 112 26000
spec 25960 17 26001
spec 25953 5 26002
mp 23072 26003 4279
mp 17185 26004 4279
mp 17093 26005 4279
mp 1358 26006 4279
mp 1818 26007 4279
subst 25946 25928 112 26008 25942
subst 12043 25928 25927 25945 26009
subst 17649 112 25927 26010 17528
subst 14539 14533 14514 17650 14537
= 25925 6343
* 471 69
refl 26014
law 26015
subst 26013 69 6310 9499 26016
subst 25926 14587 14514 14616 26017
subst 25926 14514 14533 26012 26018
subst 25926 14533 25927 26011 26019
subst 25924 69 193 4279 26020
mp 25911 25923 26021
mp 25908 4279 26022
intro 26023
gen 26024
mp 15848 15878 26025
intro 26026
dne 26027
mp 25907 4279 26028
intro 26029
gen 26030
mp 14194 14195 26031
intro 26032
dne 26033
mp 25906 4279 26034
intro 26035
gen 26036
mp 4536 4537 26037
intro 26038
dne 26039
mp 12042 4279 26040
intro 26041
gen 26042
mp 4536 4537 26043
intro 26044
dne 26045
mp 37 4279 26046
intro 26047
gen 26048
mp 1320 15838 26049
intro 26050
dne 26051
mp 104 4279 26052
intro 26053
spec 17872 1 17908
mp 1315 26055 4279
mp 1437 26056 4279
subst 4291 1 0 26057 4311
subst 6945 0 1 26058 17911
mp 104 4279 26059
intro 26060
mp 15833 26054 26061
intro 26062
dne 26063
intro 26064
intro 26065
gen 26066
gen 26067
gen 26068
gen 26069
mp 1443 25905 26070
intro 26071
mp 1278 4279 4279
intro 26073
intro 26074
mp 1305 4279 26075
intro 26076
dne 26077
mp 1277 26078 4279
intro 26079
intro 26080
gen 26081
gen 26082
gen 26083
mp 1311 26072 26084
intro 26085
mp 1183 4279 4279
intro 26087
intro 26088
mp 1185 4279 26089
intro 26090
dne 26091
mp 1044 26092 25662
= 25928 112
= 25929 127
* 4538 508
= 26096 254
* 4623 912
= 26098 471
* 24322 945
= 26100 1
= 1 508
= 8867 1060
imp 26103 89
all 26104
imp 26105 89
+ 1065 945
= 17 26107
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
imp 26106 26112
imp 26113 89
imp 26114 89
imp 1055 26115
imp 26116 89
imp 26117 89
imp 386 26118
imp 26119 89
imp 26120 89
all 26121
imp 26122 89
imp 26123 89
all 26124
imp 26125 89
= 4794 4400
imp 26127 89
all 26128
imp 26129 89
+ 4405 1046
= 17 26131
imp 26132 89
all 26133
imp 26134 89
imp 26135 89
imp 26130 26136
imp 26137 89
imp 26138 89
imp 4398 26139
imp 26140 89
imp 26141 89
imp 386 26142
imp 26143 89
imp 26144 89
all 26145
imp 26146 89
imp 26147 89
all 26148
imp 26149 89
= 414 4400
imp 26151 89
all 26152
imp 26153 89
+ 4405 112
= 17 26155
imp 26156 89
all 26157
imp 26158 89
imp 26159 89
imp 26154 26160
imp 26161 89
imp 26162 89
imp 4398 26163
imp 26164 89
imp 26165 89
imp 386 26166
imp 26167 89
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
all 26172
imp 26173 89
imp 26174 18740
imp 26150 26175
= 414 8886
imp 26177 89
all 26178
imp 26179 89
+ 8891 112
= 17 26181
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
imp 26180 26186
imp 26187 89
imp 26188 89
imp 8884 26189
imp 26190 89
imp 26191 89
imp 386 26192
imp 26193 89
imp 26194 89
all 26195
imp 26196 89
imp 26197 89
all 26198
imp 26199 89
imp 26200 104
imp 9044 26201
all 26202
spec 581 1046 4279
spec 26203 471 26204
spec 26176 17 26205
mp 26126 26206 4279
mp 1085 26207 4279
refl 471
law 26209
subst 26102 471 17 26208 26210
* 9495 945
= 26212 112
= 1 471
= 6733 1097
imp 26215 89
all 26216
imp 26217 89
+ 1102 912
= 17 26219
imp 26220 89
all 26221
imp 26222 89
imp 26223 89
imp 26218 26224
imp 26225 89
imp 26226 89
imp 1093 26227
imp 26228 89
imp 26229 89
imp 386 26230
imp 26231 89
imp 26232 89
all 26233
imp 26234 89
imp 26235 89
all 26236
imp 26237 89
= 414 1060
imp 26239 89
all 26240
imp 26241 89
+ 1065 112
= 17 26243
imp 26244 89
all 26245
imp 26246 89
imp 26247 89
imp 26242 26248
imp 26249 89
imp 26250 89
imp 1055 26251
imp 26252 89
imp 26253 89
imp 386 26254
imp 26255 89
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
all 26260
imp 26261 89
imp 26262 4662
imp 26126 26263
imp 26174 104
imp 4425 26265
all 26266
spec 581 945 4279
spec 26267 254 26268
spec 26264 5 26269
mp 26238 26270 4279
mp 1122 26271 4279
refl 254
law 26273
subst 26214 254 5 26272 26274
* 70 945
= 26276 112
= 1033 1333
imp 26278 89
all 26279
imp 26280 89
+ 1338 508
= 17 26282
imp 26283 89
all 26284
imp 26285 89
imp 26286 89
imp 26281 26287
imp 26288 89
imp 26289 89
imp 1330 26290
imp 26291 89
imp 26292 89
imp 386 26293
imp 26294 89
imp 26295 89
all 26296
imp 26297 89
imp 26298 89
all 26299
imp 26300 89
= 6733 1526
imp 26302 89
all 26303
imp 26304 89
+ 1531 912
= 17 26306
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
imp 26305 26311
imp 26312 89
imp 26313 89
imp 1523 26314
imp 26315 89
imp 26316 89
imp 386 26317
imp 26318 89
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
imp 17147 14328
imp 26325 26326
imp 17104 104
imp 1122 26328
all 26329
spec 581 508 4279
spec 26330 127 26331
spec 26327 1 26332
mp 26301 26333 4279
= 253 10608
imp 26335 89
all 26336
imp 26337 89
+ 10613 127
= 17 26339
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
imp 26338 26344
imp 26345 89
imp 26346 89
imp 10607 26347
imp 26348 89
imp 26349 89
imp 386 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
all 26356
imp 26357 89
+ 945 508
= 1045 26359
= 8360 5531
= 127 912
imp 26361 26362
= 13401 13
= 254 5
imp 26364 26365
all 26366
spec 46 112 4279
spec 26367 508 26368
spec 26363 945 26369
= 19818 1
+ 1046 912
= 1 26372
refl 26359
law 26374
subst 26373 26359 1046 4279 26375
subst 26371 1046 26359 26376 4279
mp 26360 26370 26377
subst 26358 112 508 26378 4279
mp 10646 26334 26379
subst 6080 127 1 26380 6167
subst 26277 1 127 26381 4279
subst 26213 5 254 26275 26382
subst 26101 17 471 26211 26383
intro 26384
mp 1158 4279 4279
intro 26386
intro 26387
mp 1160 4279 26388
intro 26389
dne 26390
mp 1158 26385 26391
intro 26392
intro 25756
intro 26394
mp 1160 4279 26395
intro 26396
dne 26397
mp 1156 26393 26398
intro 26399
mp 1161 4279 4279
intro 26401
intro 26402
mp 1163 4279 26403
intro 26404
dne 26405
mp 1161 26400 26406
intro 26407
mp 1122 4279 4279
intro 26409
intro 26410
mp 1163 4279 26411
intro 26412
dne 26413
mp 1122 26408 26414
intro 26415
mp 1164 4279 4279
intro 26417
intro 26418
mp 1166 4279 26419
intro 26420
dne 26421
mp 1164 26416 26422
intro 26423
mp 1085 4279 4279
intro 26425
intro 26426
mp 1166 4279 26427
intro 26428
dne 26429
mp 1085 26424 26430
intro 26431
mp 1167 4279 4279
intro 26433
intro 26434
mp 1169 4279 26435
intro 26436
dne 26437
mp 1167 26432 26438
intro 26439
mp 1047 4279 4279
intro 26441
intro 26442
mp 1169 4279 26443
intro 26444
dne 26445
mp 1047 26440 26446
intro 26447
mp 1170 26448 4279
mp 26099 4279 26449
intro 26450
gen 26451
mp 1172 4279 26452
intro 26453
dne 26454
mp 26097 4279 26455
intro 26456
gen 26457
mp 1175 4279 26458
intro 26459
dne 26460
mp 26095 4279 26461
intro 26462
gen 26463
mp 1178 4279 26464
intro 26465
dne 26466
mp 26094 4279 26467
intro 26468
gen 26469
mp 1181 26093 26470
intro 26471
dne 26472
intro 26473
intro 26474
intro 26475
intro 26476
intro 26477
gen 26478
gen 26479
gen 26480
gen 26481
gen 26482
gen 26483
gen 26484
mp 1273 26086 26485
intro 26486
imp 507 606
all 26488
imp 1030 26489
all 26490
imp 438 606
all 26492
ind 1030
spec 440 1 4279
mp 438 26495 4279
subst 4291 1 51 26496 4311
spec 446 0 4279
subst 606 51 1 26497 26498
intro 26499
gen 26500
mp 26493 26494 26501
= 5 280
imp 26503 89
imp 1156 26504
imp 26505 89
imp 26506 89
all 26507
imp 26508 89
imp 3475 26509
spec 552 5 4279
spec 26510 1 26511
mp 507 26512 4279
subst 4284 5 543 4279 4288
= 442 275
imp 26515 89
all 26516
imp 26517 89
= 442 252
imp 26519 89
all 26520
imp 26521 89
= 442 260
imp 26523 89
all 26524
imp 26525 89
imp 606 26526
imp 26522 26527
spec 613 168 4279
spec 26528 1 26529
mp 26518 26530 13766
imp 1156 606
spec 26532 1 4279
mp 542 26533 4279
mp 606 26531 26534
subst 606 543 5 26514 26535
intro 26536
mp 544 4279 4279
intro 26538
intro 26539
mp 546 4279 26540
intro 26541
dne 26542
mp 544 26537 26543
intro 26544
mp 542 4279 4279
intro 26546
intro 26547
mp 546 4279 26548
intro 26549
dne 26550
mp 542 26545 26551
intro 26552
mp 547 26553 4279
mp 602 4279 26554
intro 26555
gen 26556
mp 549 26513 26557
intro 26558
dne 26559
intro 26560
gen 26561
intro 26562
gen 26563
mp 26491 26502 26564
mp 1031 26487 26565
intro 26566
imp 507 89
all 26568
imp 26569 89
imp 1027 26570
all 26571
imp 438 89
all 26573
imp 26574 89
ind 1027
spec 26573 51 4279
mp 598 26577 4279
intro 26578
mp 26575 26576 26579
imp 3475 89
all 26581
imp 26582 89
spec 26581 58 4279
s 10923
+ 26585 1
= 26586 3450
imp 26587 89
all 26588
imp 26589 89
+ 3455 10923
= 17 26591
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
imp 26590 26596
imp 26597 89
imp 26598 89
imp 3448 26599
imp 26600 89
imp 26601 89
imp 386 26602
imp 26603 89
imp 26604 89
all 26605
imp 26606 89
imp 26607 89
all 26608
imp 26609 89
imp 542 26610
spec 1023 5 4279
spec 26611 1 26612
mp 994 26613 4279
mp 1021 26584 26614
intro 26615
mp 26583 4279 26616
intro 26617
gen 26618
mp 1026 4279 26619
intro 26620
dne 26621
intro 26622
gen 26623
mp 26572 26580 26624
mp 1028 26567 26625
intro 26626
* 472 254
s 26628
+ 26629 1
= 26630 3888
imp 26631 89
all 26632
imp 26633 89
+ 3893 26628
= 17 26635
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
imp 26634 26640
imp 26641 89
imp 26642 89
imp 3885 26643
imp 26644 89
imp 26645 89
imp 386 26646
imp 26647 89
imp 26648 89
all 26649
imp 26650 89
imp 26651 89
all 26652
imp 26653 89
imp 26642 18151
imp 26655 89
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
all 26660
* 275 17
spec 18171 26662 18196
* 1032 471
s 26664
+ 26665 1
= 26666 3292
imp 26667 89
all 26668
imp 26669 89
+ 3297 26664
= 17 26671
imp 26672 89
all 26673
imp 26674 89
imp 26675 89
imp 26670 26676
imp 26677 89
imp 26678 89
imp 3289 26679
imp 26680 89
imp 26681 89
imp 386 26682
imp 26683 89
imp 26684 89
all 26685
imp 26686 89
imp 26687 89
all 26688
imp 26689 89
* 1232 508
s 26691
+ 26692 1
= 26693 4059
imp 26694 89
all 26695
imp 26696 89
+ 4064 26691
= 17 26698
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
imp 26697 26703
imp 26704 89
imp 26705 89
imp 4056 26706
imp 26707 89
imp 26708 89
imp 386 26709
imp 26710 89
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
all 26715
imp 26716 89
= 254 402
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
imp 400 26722
imp 26723 89
imp 12174 26724
imp 3286 26725
all 26726
all 26727
= 112 26671
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
imp 26670 26733
imp 26734 89
imp 26735 89
imp 26728 26736
imp 26737 89
imp 26738 89
imp 18259 26739
imp 26740 89
imp 26741 89
all 26742
imp 26743 89
spec 26715 5 4279
spec 26742 1 4279
= 393 18349
imp 26747 89
all 26748
imp 26749 89
+ 18354 391
= 471 26751
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
imp 26750 26756
imp 26757 89
spec 18404 58 18408
mp 18367 26759 18417
+ 10608 1
= 26761 18374
imp 26762 89
all 26763
imp 26764 89
+ 18379 2895
= 508 26766
imp 26767 89
all 26768
imp 26769 89
imp 26770 89
imp 26765 26771
imp 26772 89
imp 18437 26773
imp 18422 26774
= 393 18453
imp 26776 89
all 26777
imp 26778 89
+ 18458 391
= 912 26780
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
imp 26779 26785
imp 26786 89
imp 921 26787
imp 1228 26788
all 26789
spec 26790 5 4279
spec 26775 1 26791
mp 1126 26792 4279
mp 18146 26793 18631
mp 26758 26760 26794
intro 26795
mp 1126 26796 18649
mp 409 4279 26797
intro 26798
s 12719
+ 26800 1
= 26801 18658
imp 26802 89
all 26803
imp 26804 89
+ 18663 12719
= 254 26806
imp 26807 89
all 26808
imp 26809 89
imp 26810 89
imp 26805 26811
imp 26812 89
+ 1199 1
= 26814 18674
imp 26815 89
all 26816
imp 26817 89
+ 18679 1198
= 254 26819
imp 26820 89
all 26821
imp 26822 89
imp 26823 89
imp 26818 26824
imp 26825 89
subst 26826 471 1 18867 4279
subst 26813 508 5 18672 26827
mp 409 4279 26828
intro 26829
mp 18347 26799 26830
intro 26831
dne 26832
intro 26833
intro 26834
gen 26835
gen 26836
mp 3885 4279 26837
mp 26642 26838 4279
intro 26839
mp 26645 18345 26840
intro 26841
mp 26648 26746 26842
intro 26843
mp 26744 26745 26844
intro 26845
intro 26846
mp 26655 4279 18891
intro 26848
dne 26849
mp 18150 26847 26850
intro 26851
mp 26642 4279 4279
intro 26853
intro 26854
mp 26655 4279 26855
intro 26856
dne 26857
mp 26642 26852 26858
intro 26859
mp 26656 26860 4279
mp 26717 4279 26861
intro 26862
gen 26863
mp 26658 4279 26864
intro 26865
dne 26866
mp 26690 4279 26867
intro 26868
gen 26869
mp 26661 26663 26870
intro 26871
dne 26872
intro 26873
mp 984 4279 18921
intro 26875
dne 26876
mp 901 26874 26877
intro 26878
mp 982 4279 4279
intro 26880
intro 26881
mp 984 4279 26882
intro 26883
dne 26884
mp 982 26879 26885
intro 26886
mp 985 4279 4279
intro 26888
intro 26889
mp 987 4279 26890
intro 26891
dne 26892
mp 985 26887 26893
intro 26894
mp 987 4279 12580
intro 26896
dne 26897
mp 386 26895 26898
intro 26899
mp 988 26900 4279
mp 26654 4279 26901
intro 26902
gen 26903
mp 990 4279 26904
intro 26905
dne 26906
mp 12631 4279 26907
intro 26908
gen 26909
mp 993 4279 26910
intro 26911
dne 26912
intro 26913
gen 26914
gen 26915
mp 1024 26627 26916
intro 26917
* 275 508
s 26919
= 7 26920
imp 26921 89
all 26922
imp 26923 89
* 1 26920
+ 26925 5
= 912 26926
imp 26927 89
all 26928
imp 26929 89
imp 26930 89
imp 26924 26931
imp 26932 89
imp 26933 89
all 26934
imp 954 89
all 26936
imp 26937 89
= 1046 314
imp 26939 89
all 26940
imp 26941 89
imp 26942 89
imp 312 26943
imp 26944 89
imp 26945 89
all 26946
imp 26947 89
all 26948
spec 469 471 4279
spec 26949 254 26950
spec 26938 5 26951
= 169 26920
imp 26953 89
all 26954
imp 26955 89
+ 26925 17
= 912 26957
imp 26958 89
all 26959
imp 26960 89
imp 26961 89
imp 26956 26962
imp 26963 89
* 252 912
s 26965
= 7 26966
imp 26967 89
all 26968
imp 26969 89
* 1 26966
+ 26971 5
= 945 26972
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
imp 26970 26977
imp 26978 89
* 252 471
s 26980
= 169 26981
imp 26982 89
all 26983
imp 26984 89
* 1 26981
+ 26986 17
= 508 26987
imp 26988 89
all 26989
imp 26990 89
imp 26991 89
imp 26985 26992
imp 26993 89
= 7 26981
imp 26995 89
all 26996
imp 26997 89
+ 26986 5
= 508 26999
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
imp 26998 27004
imp 27005 89
imp 27006 104
imp 26994 27007
* 255 508
s 27009
= 169 27010
imp 27011 89
all 27012
imp 27013 89
* 1 27010
+ 27015 17
= 912 27016
imp 27017 89
all 27018
imp 27019 89
imp 27020 89
imp 27014 27021
imp 27022 89
= 7 27010
imp 27024 89
all 27025
imp 27026 89
+ 27015 5
= 912 27028
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
imp 27027 27033
imp 27034 89
imp 27035 104
imp 27023 27036
all 27037
* 275 912
s 27039
= 169 27040
imp 27041 89
all 27042
imp 27043 89
* 1 27040
+ 27045 17
= 945 27046
imp 27047 89
all 27048
imp 27049 89
imp 27050 89
imp 27044 27051
imp 27052 89
= 7 27040
imp 27054 89
all 27055
imp 27056 89
+ 27045 5
= 945 27058
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
imp 27057 27063
imp 27064 89
imp 27065 104
imp 27053 27066
all 27067
all 27068
= 1046 343
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 341 27074
imp 27075 89
= 1046 355
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
imp 354 27081
imp 27082 89
imp 27083 104
imp 27076 27084
all 27085
all 27086
all 27087
spec 368 254 4279
spec 27088 127 27089
spec 27069 17 27090
spec 27038 1 27091
spec 27008 5 27092
imp 26979 27006
imp 1887 27094
imp 905 18499
all 27096
spec 27097 17 4279
spec 27095 1 27098
mp 2066 27099 4279
mp 26933 27100 4279
mp 12289 27093 27101
mp 12468 27102 4279
subst 26979 1 5 27103 4279
mp 26964 4279 27104
intro 27105
gen 27106
mp 26935 26952 27107
intro 27108
dne 27109
intro 27110
intro 27111
intro 27112
gen 27113
gen 27114
gen 27115
gen 27116
gen 27117
gen 27118
gen 27119
mp 979 26918 27120
intro 27121
imp 686 645
imp 606 27123
all 27124
+ 19184 1
= 27126 5
imp 27127 89
all 27128
imp 27129 89
imp 27130 89
imp 27125 27131
imp 27132 89
imp 27133 89
imp 606 27134
imp 27135 89
imp 27136 89
all 27137
= 19187 5
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 648 27143
imp 27144 89
imp 27145 89
imp 606 27146
imp 27147 89
imp 27148 89
all 27149
imp 27150 89
spec 658 113 4279
spec 27151 5 27152
imp 954 321
imp 512 27154
all 27155
all 27156
imp 27157 89
imp 565 27158
imp 27159 89
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
all 27164
imp 27165 89
imp 921 873
imp 905 27167
all 27168
all 27169
imp 27170 89
all 27171
imp 14094 645
imp 606 27173
all 27174
imp 954 873
imp 512 27176
all 27177
all 27178
imp 27179 89
all 27180
imp 27181 89
imp 2566 27182
imp 27175 27183
imp 606 27184
imp 18498 873
imp 810 27186
all 27187
all 27188
imp 27189 89
all 27190
imp 27191 89
imp 2388 27192
imp 648 27193
imp 606 27194
all 27195
= 1189 818
imp 27197 89
all 27198
imp 27199 89
imp 27200 89
imp 816 27201
imp 27202 89
imp 27203 873
imp 810 27204
all 27205
all 27206
imp 27207 89
all 27208
imp 27209 89
imp 4388 27210
imp 648 27211
imp 606 27212
all 27213
all 27214
spec 886 127 4279
spec 27215 112 27216
spec 27196 17 27217
spec 27185 1 27218
mp 606 27219 4279
mp 27125 27220 4279
= 2476 19184
imp 27222 89
all 27223
imp 27224 89
= 1040 1322
imp 27226 89
all 27227
imp 27228 89
imp 27142 2566
imp 27229 27230
= 2384 17
imp 27232 89
all 27233
imp 27234 89
imp 108 2388
imp 27235 27236
all 27237
spec 125 127 4279
spec 27238 7700 27239
spec 27231 1 27240
= 7700 7700
spec 27223 5 4279
refl 7700
law 27244
mp 27242 27243 27245
intro 27246
mp 27225 27241 27247
mp 27130 27248 4279
mp 2480 27221 27249
imp 18498 321
imp 1126 27251
all 27252
all 27253
imp 27254 89
imp 19245 27255
imp 27256 89
imp 27257 89
all 27258
imp 27259 89
imp 27260 89
all 27261
imp 27262 89
= 253 26585
imp 27264 89
all 27265
imp 27266 89
* 1 26585
+ 27268 127
= 5 27269
imp 27270 89
all 27271
imp 27272 89
imp 27273 89
imp 27267 27274
imp 27275 89
= 127 18139
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 18137 27281
imp 27282 89
= 112 18139
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
imp 18137 27288
imp 27289 89
imp 27283 27290
imp 512 27291
all 27292
all 27293
imp 27294 89
imp 27276 27295
imp 27296 89
imp 27297 89
all 27298
imp 14094 730
imp 606 27300
all 27301
imp 10751 796
imp 606 27303
all 27304
s 15841
= 169 27306
imp 27307 89
all 27308
imp 27309 89
* 1 27306
+ 27311 17
= 5 27312
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 27310 27317
imp 27318 89
= 254 818
imp 27320 89
all 27321
imp 27322 89
imp 27323 89
imp 816 27324
imp 27325 89
imp 27326 832
imp 1126 27327
all 27328
all 27329
imp 27330 89
imp 27319 27331
imp 27332 89
imp 27333 89
all 27334
imp 27335 89
imp 641 27336
imp 27305 27337
imp 792 27338
imp 641 690
imp 606 27340
all 27341
= 5 12461
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 12460 27347
imp 27348 89
= 471 914
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 911 27354
imp 27355 89
= 112 914
imp 27357 89
all 27358
imp 27359 89
imp 27360 89
imp 911 27361
imp 27362 89
imp 27356 27363
imp 810 27364
all 27365
all 27366
imp 27367 89
imp 27349 27368
imp 27369 89
imp 27370 89
all 27371
imp 27372 89
imp 686 27373
imp 27342 27374
imp 682 27375
all 27376
spec 848 1 4279
spec 847 5 27378
spec 27377 112 27379
spec 27339 17 27380
mp 602 27381 4279
mp 27302 27382 4279
= 19187 17
imp 27384 89
all 27385
imp 27386 89
= 113 1322
imp 27388 89
all 27389
imp 27390 89
= 128 11261
imp 27392 89
all 27393
imp 27394 89
+ 11261 1
= 27396 5
imp 27397 89
all 27398
imp 27399 89
imp 27400 858
imp 27395 27401
imp 108 2480
imp 14146 27403
all 27404
spec 125 17 4279
spec 27405 19184 27406
spec 27402 5 27407
+ 17 254
= 27409 19184
spec 27389 254 4279
spec 7300 254 7301
mp 27410 27411 27412
intro 27413
mp 27391 27408 27414
mp 27387 27415 4279
mp 117 27383 27416
= 3188 1637
imp 27418 89
all 27419
imp 27420 89
+ 1642 471
= 17 27422
imp 27423 89
all 27424
imp 27425 89
imp 27426 89
imp 27421 27427
imp 27428 89
imp 18521 321
imp 1632 27430
all 27431
all 27432
imp 27433 89
imp 27429 27434
imp 27435 89
imp 27436 89
all 27437
imp 27438 89
imp 27439 89
all 27440
imp 27441 89
spec 27440 1 4279
imp 954 27290
imp 512 27444
all 27445
all 27446
imp 27447 89
imp 27276 27448
imp 27449 89
spec 27258 17 4279
mp 27276 4279 4279
= 254 18430
imp 27453 89
all 27454
imp 27455 89
imp 27456 89
imp 18428 27457
imp 27458 89
= 127 18430
imp 27460 89
all 27461
imp 27462 89
imp 27463 89
imp 18428 27464
imp 27465 89
imp 27459 27466
imp 11361 27467
= 254 914
imp 27469 89
all 27470
imp 27471 89
imp 27472 89
imp 911 27473
imp 27474 89
imp 27356 27475
imp 1632 27476
all 27477
spec 27478 5 4279
spec 27468 1 27479
mp 512 27480 4279
* 275 945
s 27482
= 7 27483
imp 27484 89
all 27485
imp 27486 89
* 1 27483
+ 27488 5
= 1046 27489
imp 27490 89
all 27491
imp 27492 89
imp 27493 89
imp 27487 27494
imp 27495 89
imp 27496 27459
imp 11361 27497
imp 18521 27356
imp 1632 27499
all 27500
spec 27501 5 4279
spec 27498 1 27502
mp 512 27503 4279
mp 954 27504 4279
mp 27283 27481 27505
intro 27506
intro 27507
gen 27508
gen 27509
mp 27447 27452 27510
intro 27511
mp 27450 27451 27512
intro 27513
mp 27260 27443 27514
intro 27515
intro 27516
mp 27294 4279 4279
intro 27518
intro 27519
mp 27296 4279 27520
intro 27521
dne 27522
mp 27294 27517 27523
intro 27524
intro 27452
intro 27526
mp 27296 4279 27527
intro 27528
dne 27529
mp 27276 27525 27530
intro 27531
mp 27297 27532 4279
mp 27442 4279 27533
intro 27534
gen 27535
mp 27299 27417 27536
intro 27537
dne 27538
mp 27263 4279 27539
intro 27540
gen 27541
mp 27172 27250 27542
intro 27543
dne 27544
intro 27545
mp 27130 4279 4279
intro 27547
intro 27548
mp 27132 4279 27549
intro 27550
dne 27551
mp 27130 27546 27552
intro 27553
mp 27125 4279 4279
intro 27555
intro 27556
mp 27132 4279 27557
intro 27558
dne 27559
mp 27125 27554 27560
intro 27561
mp 27133 4279 4279
intro 27563
intro 27564
mp 27135 4279 27565
intro 27566
dne 27567
mp 27133 27562 27568
intro 27569
mp 606 4279 4279
intro 27571
intro 27572
mp 27135 4279 27573
intro 27574
dne 27575
mp 606 27570 27576
intro 27577
mp 27136 27578 4279
mp 27166 4279 27579
intro 27580
gen 27581
mp 27138 27153 27582
intro 27583
dne 27584
gen 27585
gen 27586
gen 27587
gen 27588
mp 938 27122 27589
intro 27590
imp 921 27290
imp 20424 27592
all 27593
all 27594
imp 27595 89
all 27596
imp 27597 89
imp 641 27598
all 27599
spec 27599 5 4279
spec 92 5 4279
mp 22031 27601 27602
intro 27603
= 169 252
imp 27605 89
all 27606
imp 27607 89
imp 27608 27592
all 27609
all 27610
imp 27611 89
all 27612
imp 27613 89
imp 737 27614
imp 27599 27615
all 27616
imp 390 874
all 27618
all 27619
imp 27620 89
all 27621
imp 27622 89
imp 19143 27623
ind 27599
= 0 314
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
imp 312 27630
imp 27631 89
imp 18146 27632
imp 390 27633
all 27634
all 27635
spec 27621 0 4279
mp 27636 27637 19161
intro 27638
intro 27639
mp 27624 27625 27640
mp 641 4279 4279
= 169 255
imp 27643 89
all 27644
imp 27645 89
imp 954 832
imp 27646 27647
all 27648
all 27649
imp 27650 89
all 27651
imp 27652 89
imp 18437 89
all 27654
imp 921 89
all 27656
imp 27657 89
= 945 314
imp 27659 89
all 27660
imp 27661 89
imp 27662 89
imp 312 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
all 27668
spec 469 254 4279
spec 27669 127 27670
spec 27658 5 27671
imp 18498 27363
imp 476 27673
all 27674
all 27675
imp 27676 89
all 27677
imp 27678 89
* 252 254
s 27680
= 169 27681
imp 27682 89
all 27683
imp 27684 89
* 1 27681
+ 27686 17
= 5 27687
imp 27688 89
all 27689
imp 27690 89
imp 27691 89
imp 27685 27692
imp 27693 89
imp 27475 27363
imp 905 27695
all 27696
all 27697
imp 27698 89
imp 27694 27699
imp 27700 89
imp 27701 89
all 27702
= 442 254
imp 27704 89
all 27705
imp 27706 89
= 59 471
imp 27708 89
all 27709
imp 27710 89
imp 14094 27711
imp 606 27712
all 27713
* 255 471
s 27715
= 169 27716
imp 27717 89
all 27718
imp 27719 89
* 1 27716
+ 27721 17
= 5 27722
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
imp 27720 27727
imp 27728 89
= 471 947
imp 27730 89
all 27731
imp 27732 89
imp 27733 89
imp 944 27734
imp 27735 89
= 112 947
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
imp 944 27741
imp 27742 89
imp 27736 27743
imp 512 27744
all 27745
all 27746
imp 27747 89
imp 27729 27748
imp 27749 89
imp 27750 89
all 27751
imp 27752 89
imp 14094 27753
imp 27714 27754
imp 27707 27755
= 442 471
imp 27757 89
all 27758
imp 27759 89
= 59 508
imp 27761 89
all 27762
imp 27763 89
imp 641 27764
imp 606 27765
all 27766
= 5 26957
imp 27768 89
all 27769
imp 27770 89
imp 27771 89
imp 26956 27772
imp 27773 89
= 508 18491
imp 27775 89
all 27776
imp 27777 89
imp 27778 89
imp 18489 27779
imp 27780 89
= 112 18491
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
imp 18489 27786
imp 27787 89
imp 27781 27788
imp 810 27789
all 27790
all 27791
imp 27792 89
imp 27774 27793
imp 27794 89
imp 27795 89
all 27796
imp 27797 89
imp 10751 27798
imp 27767 27799
imp 27760 27800
all 27801
= 912 818
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
imp 816 27807
imp 27808 89
imp 27809 832
imp 810 27810
all 27811
all 27812
imp 27813 89
imp 806 27814
imp 27815 89
imp 27816 89
all 27817
imp 27818 89
imp 641 27819
imp 799 27820
imp 792 27821
all 27822
all 27823
spec 848 5 4279
spec 27824 112 27825
spec 27802 17 27826
spec 27756 1 27827
mp 682 27828 4279
= 8 508
imp 27830 89
all 27831
imp 27832 89
imp 27833 27711
imp 606 27834
spec 27835 1 4279
mp 606 27836 4279
imp 2480 108
imp 14141 27838
spec 125 1 4279
spec 124 112 27840
spec 27839 254 27841
mp 686 27842 4279
mp 21184 27843 4279
mp 10751 27837 27844
intro 27845
intro 27846
gen 27847
mp 693 27829 27848
imp 4388 108
imp 8781 27850
spec 124 471 27840
spec 27851 112 27852
* 252 508
s 27854
= 7 27855
imp 27856 89
all 27857
imp 27858 89
* 1 27855
+ 27860 5
= 912 27861
imp 27862 89
all 27863
imp 27864 89
imp 27865 89
imp 27859 27866
imp 27867 89
= 8 912
imp 27869 89
all 27870
imp 27871 89
imp 27868 27872
imp 954 9957
all 27874
= 8 1046
imp 27876 89
all 27877
imp 27878 89
imp 26945 27879
all 27880
all 27881
spec 853 471 4279
spec 27882 254 27883
spec 27875 17 27884
spec 27873 1 27885
mp 18437 27886 4279
mp 27833 27853 27887
mp 12899 27888 4279
mp 686 27849 27889
imp 18521 27743
imp 3445 27891
all 27892
all 27893
imp 27894 89
all 27895
imp 27896 89
spec 27895 1 4279
= 5 254
imp 27899 89
= 471 27058
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
imp 27057 27905
imp 27906 89
= 127 27058
imp 27908 89
all 27909
imp 27910 89
imp 27911 89
imp 27057 27912
imp 27913 89
imp 27907 27914
imp 8572 27915
= 254 18491
imp 27917 89
all 27918
imp 27919 89
imp 27920 89
imp 18489 27921
imp 27922 89
imp 27781 27923
imp 1126 27924
all 27925
spec 27926 5 4279
spec 27916 1 27927
mp 905 27928 4279
* 275 1046
s 27930
= 7 27931
imp 27932 89
all 27933
imp 27934 89
* 1 27931
+ 27936 5
= 1189 27937
imp 27938 89
all 27939
imp 27940 89
imp 27941 89
imp 27935 27942
imp 27943 89
imp 27944 27907
imp 8572 27945
imp 18545 27781
imp 1126 27947
all 27948
spec 27949 5 4279
spec 27946 1 27950
mp 905 27951 4279
mp 18498 27952 4279
mp 27475 27929 27953
intro 27954
spec 18637 254 18638
spec 18644 254 18645
mp 476 27957 4279
mp 17881 27956 27958
mp 27900 27959 4279
mp 905 27955 27960
mp 27363 4279 27961
intro 27962
* 6 912
s 27964
= 169 27965
imp 27966 89
all 27967
imp 27968 89
* 1 27965
+ 27970 17
= 127 27971
imp 27972 89
all 27973
imp 27974 89
imp 27975 89
imp 27969 27976
imp 27977 89
subst 4284 5 254 4279 4288
* 472 945
s 27980
= 7 27981
imp 27982 89
all 27983
imp 27984 89
* 1 27981
+ 27986 5
= 1046 27987
imp 27988 89
all 27989
imp 27990 89
imp 27991 89
imp 27985 27992
imp 27993 89
* 1032 912
s 27995
= 7 27996
imp 27997 89
all 27998
imp 27999 89
* 1 27996
+ 28001 5
= 127 28002
imp 28003 89
all 28004
imp 28005 89
imp 28006 89
imp 28000 28007
imp 28008 89
= 253 27981
imp 28010 89
all 28011
imp 28012 89
+ 27986 127
= 1046 28014
imp 28015 89
all 28016
imp 28017 89
imp 28018 89
imp 28013 28019
imp 28020 89
* 1032 1046
s 28022
= 1056 28023
imp 28024 89
all 28025
imp 28026 89
* 1 28023
+ 28028 254
= 1189 28029
imp 28030 89
all 28031
imp 28032 89
imp 28033 89
imp 28027 28034
imp 28035 89
= 7 28023
imp 28037 89
all 28038
imp 28039 89
+ 28028 5
= 1189 28041
imp 28042 89
all 28043
imp 28044 89
imp 28045 89
imp 28040 28046
imp 28047 89
imp 28048 12043
imp 28036 28049
* 1232 1189
s 28051
= 169 28052
imp 28053 89
all 28054
imp 28055 89
* 1 28052
+ 28057 17
= 1094 28058
imp 28059 89
all 28060
imp 28061 89
imp 28062 89
imp 28056 28063
imp 28064 89
= 7 28052
imp 28066 89
all 28067
imp 28068 89
+ 28057 5
= 1094 28070
imp 28071 89
all 28072
imp 28073 89
imp 28074 89
imp 28069 28075
imp 28076 89
imp 28077 104
imp 28065 28078
all 28079
* 275 1094
s 28081
= 169 28082
imp 28083 89
all 28084
imp 28085 89
* 1 28082
+ 28087 17
= 1057 28088
imp 28089 89
all 28090
imp 28091 89
imp 28092 89
imp 28086 28093
imp 28094 89
= 7 28082
imp 28096 89
all 28097
imp 28098 89
+ 28087 5
= 1057 28100
imp 28101 89
all 28102
imp 28103 89
imp 28104 89
imp 28099 28105
imp 28106 89
imp 28107 104
imp 28095 28108
all 28109
all 28110
= 1086 343
imp 28112 89
all 28113
imp 28114 89
imp 28115 89
imp 341 28116
imp 28117 89
= 1086 355
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
imp 354 28123
imp 28124 89
imp 28125 104
imp 28118 28126
all 28127
all 28128
all 28129
spec 368 945 4279
spec 28130 912 28131
spec 28111 254 28132
spec 28080 112 28133
spec 28050 1 28134
mp 28021 28135 4279
mp 27994 28136 4279
subst 28009 112 1 28137 4279
intro 28138
* 6 1046
s 28140
= 169 28141
imp 28142 89
all 28143
imp 28144 89
* 1 28141
+ 28146 17
= 1189 28147
imp 28148 89
all 28149
imp 28150 89
imp 28151 89
imp 28145 28152
imp 28153 89
subst 26214 254 5 27979 26274
subst 28154 5 254 28155 4279
mp 27994 28139 28156
subst 27978 254 5 27979 28157
mp 27363 4279 28158
intro 28159
mp 27900 27963 28160
intro 28161
dne 28162
intro 28163
intro 28164
gen 28165
gen 28166
mp 27676 27898 28167
intro 28168
intro 28169
mp 27698 4279 4279
intro 28171
intro 28172
mp 27700 4279 28173
intro 28174
dne 28175
mp 27698 28170 28176
intro 28177
mp 27694 4279 4279
intro 28179
intro 28180
mp 27700 4279 28181
intro 28182
dne 28183
mp 27694 28178 28184
intro 28185
mp 27701 28186 4279
mp 27897 4279 28187
intro 28188
gen 28189
mp 27703 27890 28190
intro 28191
dne 28192
mp 27679 4279 28193
intro 28194
gen 28195
mp 27655 27672 28196
intro 28197
dne 28198
mp 27653 4279 28199
intro 28200
gen 28201
mp 27597 27642 28202
intro 28203
dne 28204
intro 28205
= 25 168
imp 28207 89
all 28208
imp 28209 89
imp 186 108
imp 28210 28211
spec 124 193 27840
spec 28212 17 28213
spec 102 1 4279
mp 102 28214 28215
mp 737 28216 4279
mp 641 28206 28217
intro 28218
intro 28219
gen 28220
mp 27617 27641 28221
mp 27600 27604 28222
intro 28223
intro 28224
intro 28225
gen 28226
gen 28227
gen 28228
gen 28229
mp 887 27591 28230
intro 28231
mp 318 4279 4279
intro 28233
intro 28234
mp 320 4279 28235
intro 28236
dne 28237
+ 5 313
= 28239 127
spec 14139 313 4279
* 5 337
+ 17 28242
= 28243 1
subst 6080 127 314 4279 6167
spec 12728 313 12729
subst 28244 314 127 28245 28246
mp 28240 28241 28247
intro 28248
mp 14141 4279 28249
intro 28250
gen 28251
mp 317 28238 28252
intro 28253
dne 28254
intro 28255
gen 28256
gen 28257
gen 28258
gen 28259
mp 854 28232 28260
intro 28261
* 6 254
s 28263
* 28264 1
* 27681 17
s 28266
= 28265 28267
imp 28268 89
all 28269
imp 28270 89
imp 2282 28271
all 28272
imp 28273 89
all 28274
imp 204 690
imp 606 28276
all 28277
* 6 471
s 28279
* 28280 1
* 18424 17
s 28282
= 28281 28283
imp 28284 89
all 28285
imp 28286 89
imp 737 28287
all 28288
imp 28289 89
all 28290
imp 28291 89
imp 28278 28292
imp 682 28293
spec 754 17 4279
spec 28294 5 28295
mp 792 28296 4279
mp 799 28297 4279
= 414 27681
imp 28299 89
all 28300
imp 28301 89
+ 27686 112
= 5 28303
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
imp 28302 28308
imp 28309 89
imp 921 27363
imp 905 28311
all 28312
all 28313
imp 28314 89
imp 28310 28315
imp 28316 89
imp 28317 89
all 28318
imp 28319 89
* 337 5
s 28321
* 336 254
+ 28323 17
* 28322 28324
+ 254 28325
= 28326 343
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
imp 341 28331
imp 28332 89
* 27716 112
s 28334
* 27715 508
+ 28336 127
* 28335 28337
+ 508 28338
= 28339 818
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
imp 816 28344
imp 28345 89
imp 825 28346
imp 810 28347
all 28348
all 28349
imp 28350 89
imp 28333 28351
imp 28352 89
s 322
* 307 127
+ 28355 5
* 28354 28356
+ 127 28357
spec 28318 28358 4279
= 25 336
imp 28360 89
all 28361
imp 28362 89
imp 121 18643
spec 175 5 4279
spec 28364 307 28365
= 128 336
imp 28367 89
all 28368
imp 28369 89
imp 2480 121
imp 21153 28371
imp 108 858
imp 19441 28373
all 28374
spec 125 5 4279
spec 28375 112 28376
spec 28372 307 28377
mp 19436 28378 4279
+ 18311 1
= 28380 336
imp 28381 89
all 28382
imp 28383 89
= 128 18311
imp 28385 89
all 28386
imp 28387 89
* 51 254
= 2476 28389
imp 28390 89
all 28391
imp 28392 89
+ 28389 1
= 28394 5
imp 28395 89
all 28396
imp 28397 89
imp 28398 2480
imp 28393 28399
= 1040 17
imp 28401 89
all 28402
imp 28403 89
imp 108 2566
imp 28404 28405
all 28406
spec 125 112 4279
spec 28407 10136 28408
spec 28400 307 28409
= 112 10136
imp 12043 2480
spec 110 112 4279
spec 28412 10136 28413
= 1 18311
spec 56 112 4279
refl 10136
law 28417
subst 28415 10136 112 28416 28418
mp 28411 28414 28419
mp 28388 28410 28420
= 28394 260
imp 28422 89
all 28423
imp 28424 89
imp 2480 28425
imp 26522 28426
= 442 255
imp 28428 89
all 28429
imp 28430 89
= 5671 516
imp 28432 89
all 28433
imp 28434 89
imp 108 28435
imp 28431 28436
all 28437
spec 5687 168 5688
spec 28438 112 28439
spec 28427 112 28440
mp 26518 28441 13766
spec 92 112 4279
mp 21743 28442 28443
mp 28384 28421 28444
mp 28370 28379 28445
mp 28363 28366 28446
mp 341 4279 28447
* 1 28356
+ 28449 127
* 28450 308
+ 28451 5
= 28358 28452
spec 28328 28450 4279
s 769
* 28455 28324
+ 254 28456
* 1 28324
+ 28458 254
* 28459 337
+ 28460 17
= 28457 28461
* 27681 1
s 28463
* 27680 471
+ 28465 5
* 28464 28466
+ 471 28467
* 1 28466
+ 28469 471
* 28470 27681
+ 28471 5
= 28468 28472
all 28473
* 27716 1
s 28475
* 27715 17
+ 28477 5
* 28476 28478
+ 17 28479
* 1 28478
+ 28481 17
* 28482 27716
+ 28483 5
= 28480 28484
all 28485
all 28486
spec 767 307 4279
spec 28487 127 28488
spec 28474 5 28489
spec 28462 1 28490
mp 28453 28454 28491
intro 28492
mp 28330 28448 28493
intro 28494
mp 28333 4279 28495
* 812 1
= 28497 28338
imp 28498 89
all 28499
imp 28500 89
* 26920 1
= 28502 5
imp 28503 89
all 28504
imp 28505 89
= 17786 26957
imp 28507 89
all 28508
imp 28509 89
imp 28510 89
imp 26956 28511
imp 28512 89
imp 28506 28513
imp 26964 28514
+ 28465 112
* 28267 28516
= 169 26966
imp 28518 89
all 28519
imp 28520 89
+ 26971 17
= 945 28522
imp 28523 89
all 28524
imp 28525 89
imp 28526 89
imp 28521 28527
imp 28528 89
* 26966 1
= 28530 5
imp 28531 89
all 28532
imp 28533 89
= 5607 28522
imp 28535 89
all 28536
imp 28537 89
imp 28538 89
imp 28521 28539
imp 28540 89
imp 28534 28541
imp 28529 28542
all 28543
= 169 27483
imp 28545 89
all 28546
imp 28547 89
+ 27488 17
= 1046 28549
imp 28550 89
all 28551
imp 28552 89
imp 28553 89
imp 28548 28554
imp 28555 89
* 27483 1
= 28557 5
imp 28558 89
all 28559
imp 28560 89
= 5619 28549
imp 28562 89
all 28563
imp 28564 89
imp 28565 89
imp 28548 28566
imp 28567 89
imp 28561 28568
imp 28556 28569
all 28570
all 28571
= 1189 343
imp 28573 89
all 28574
imp 28575 89
imp 28576 89
imp 341 28577
imp 28578 89
+ 1189 5
= 28580 343
imp 28581 89
all 28582
imp 28583 89
imp 28584 89
imp 341 28585
imp 28586 89
imp 773 28587
imp 28579 28588
all 28589
all 28590
all 28591
spec 787 471 4279
spec 28592 254 28593
spec 28572 5 28594
spec 28544 1 28595
spec 28515 28517 28596
mp 825 28597 4279
= 28497 28335
imp 28599 89
all 28600
imp 28601 89
* 472 508
s 28603
* 28604 127
s 28605
= 28502 28606
imp 28607 89
all 28608
imp 28609 89
* 28606 5
= 28502 28611
imp 28612 89
all 28613
imp 28614 89
imp 28610 28615
= 28530 17
imp 28617 89
all 28618
imp 28619 89
= 28530 69
imp 28621 89
all 28622
imp 28623 89
imp 28620 28624
all 28625
spec 626 28264 4279
spec 28626 28267 28627
spec 28616 28516 28628
* 6 508
s 28630
* 28631 1
= 28632 28606
imp 28633 89
all 28634
imp 28635 89
imp 2561 28636
spec 28637 5 4279
mp 810 28638 4279
mp 28602 28629 28639
mp 28501 28598 28640
intro 28641
intro 28642
gen 28643
gen 28644
mp 28350 28496 28645
intro 28646
mp 28353 28359 28647
intro 28648
mp 28320 4279 28649
intro 28650
gen 28651
mp 28275 28298 28652
intro 28653
dne 28654
intro 28655
intro 28656
intro 28657
gen 28658
gen 28659
gen 28660
gen 28661
mp 849 28262 28662
intro 28663
mp 341 4279 4279
intro 28665
intro 28666
mp 349 4279 28667
intro 28668
dne 28669
mp 341 4279 28670
mp 347 4279 4279
intro 28672
intro 28673
mp 349 4279 28674
intro 28675
dne 28676
= 8309 28303
imp 28678 89
all 28679
imp 28680 89
= 28463 17
imp 28682 89
all 28683
+ 27721 127
= 1515 28685
imp 28686 89
all 28687
imp 28688 89
* 8 27681
+ 28690 112
= 8309 28691
spec 28687 8 4279
* 18 27716
+ 28694 127
= 7299 28695
* 5 27681
+ 28697 112
subst 26102 471 28698 4279 26210
* 17 27716
+ 28700 127
+ 28701 1
= 28702 28695
* 27716 5
= 1 28704
refl 28463
law 28706
subst 28705 28463 17 4279 28707
subst 6679 17 28463 28708 6855
+ 28701 28704
= 28710 1
* 1 23504
+ 2773 112
+ 23505 28713
+ 5 28714
+ 9495 28715
+ 28712 28716
+ 1 28717
= 1 28695
= 28695 1
+ 23505 2773
+ 5 28721
+ 9495 28722
+ 28712 28723
+ 1 28724
+ 28725 112
+ 23524 9995
+ 17 28727
+ 2724 28728
+ 24632 28729
+ 5 28730
+ 28731 127
= 28732 1
+ 28724 112
+ 1 28734
+ 28730 127
+ 5 28736
= 28737 8
= 28736 1
+ 28723 112
+ 28712 28740
+ 28729 127
+ 24632 28742
+ 24632 1
= 28743 28744
= 28742 1
+ 28722 112
+ 9495 28747
+ 28728 127
+ 2724 28749
+ 2724 1
= 28750 28751
= 28749 1
+ 28721 112
+ 5 28754
+ 28727 127
+ 17 28756
= 28757 25
+ 28727 1
+ 9995 1
+ 23524 28760
= 28759 28761
+ 23653 5
+ 28763 1
+ 23653 8
= 28764 28765
all 28766
spec 23 23505 4279
spec 28767 2773 28768
spec 28762 112 28769
refl 28755
law 28771
subst 28758 28754 28714 28770 28772
+ 28728 1
+ 17 28759
= 28774 28775
spec 11437 28721 11438
spec 28776 112 28777
subst 28753 28755 28715 28773 28778
refl 28748
law 28780
subst 28752 28747 28715 28779 28781
+ 28729 1
+ 2724 28774
= 28783 28784
+ 6386 5
+ 28786 1
+ 6386 8
= 28787 28788
all 28789
spec 23 9495 4279
spec 28790 28722 28791
spec 28785 112 28792
subst 28746 28748 28716 28782 28793
refl 28741
law 28795
subst 28745 28740 28716 28794 28796
+ 28730 1
+ 24632 28783
= 28798 28799
+ 24638 5
+ 28801 1
+ 24638 8
= 28802 28803
all 28804
spec 23 28712 4279
spec 28805 28723 28806
spec 28800 112 28807
subst 28739 28741 28717 28797 28808
refl 28735
law 28810
subst 28738 28734 28717 28809 28811
+ 28731 1
+ 5 28798
= 28813 28814
spec 22 28724 10886
spec 28815 112 28816
subst 28733 28735 28718 28812 28817
= 28695 8360
= 28694 1
+ 23504 254
+ 51 28821
* 13 28822
+ 23497 471
+ 51 28824
* 11424 28825
= 28826 1
+ 28712 9495
+ 1 28828
+ 28829 28722
+ 24632 2724
+ 5 28831
+ 28832 28728
= 28833 1
+ 28828 28722
+ 1 28835
+ 28831 28728
+ 5 28837
= 28838 8
+ 28831 1
+ 24632 28751
= 28840 28841
spec 28805 9495 28806
spec 28842 28722 28843
refl 28836
law 28845
subst 28839 28835 28724 28844 28846
+ 28832 1
+ 5 28840
= 28848 28849
spec 22 28828 10886
spec 28850 28722 28851
subst 28834 28836 28725 28847 28852
* 1 28822
* 5 28822
+ 28854 28855
* 5 28825
* 17 28825
+ 28857 28858
= 28859 1
+ 28829 28855
+ 28832 28858
= 28862 28848
= 28858 1
* 5 28821
+ 10058 28865
* 17 28824
+ 10775 28867
= 28868 1
+ 5 28865
+ 17 28867
= 28871 25
+ 23497 1
* 17 28873
+ 23524 70
= 28874 28875
spec 11466 23504 11467
spec 28876 254 28877
refl 28870
law 28879
subst 28872 28865 28721 28878 28880
+ 1 28867
= 28868 28882
refl 28866
law 28884
subst 28883 10058 5 11459 28885
subst 28869 28870 28722 28881 28886
spec 11465 28821 11468
subst 28864 28866 28722 28887 28888
refl 28861
law 28890
subst 28863 28855 28722 28889 28891
+ 1 28858
= 28859 28893
= 28857 1
* 1 28821
+ 52 28896
* 5 28824
+ 10058 28898
= 28899 1
+ 1 28896
+ 5 28898
= 28902 8
* 5 28873
+ 24632 59
= 28904 28905
spec 73 23504 10069
spec 28906 254 28907
refl 28901
law 28909
subst 28903 28896 28828 28908 28910
+ 1 28898
= 28899 28912
refl 28897
law 28914
subst 28913 52 1 10062 28915
subst 28900 28901 28829 28911 28916
spec 10068 28821 10070
subst 28895 28897 28829 28917 28918
refl 28856
law 28920
subst 28894 28854 28829 28919 28921
subst 28860 28861 28830 28892 28922
* 11424 1
+ 59 70
= 28924 28925
spec 79 5 10846
spec 28926 28822 28927
subst 28827 28856 28830 28923 28928
subst 28827 28830 28725 28853 28929
* 13 27681
* 11424 27716
= 28932 28924
= 27716 1
+ 28821 51
+ 28824 51
= 28936 1
+ 23504 6879
+ 23497 442
+ 51 28873
= 28939 28940
+ 5723 8
+ 5723 1
+ 5 28943
= 28942 28944
all 28945
spec 34 23504 4279
spec 28946 51 28947
spec 28941 254 28948
+ 23504 3067
+ 23497 2918
= 28951 28873
refl 28950
law 28953
subst 28952 3067 6879 14925 28954
+ 28824 1
+ 23497 1040
= 28956 28957
+ 5723 5
+ 28959 1
= 28960 28942
all 28961
spec 23 23504 4279
spec 28962 254 28963
spec 28958 51 28964
subst 28937 28950 28938 28955 28965
subst 28937 28938 28822 28949 28966
s 28821
= 1 28936
+ 28821 0
s 28970
+ 28824 0
s 28972
= 28973 193
add0 28821
law 28975
refl 28971
law 28977
subst 28974 28970 28821 28976 28978
addS 28821 0
law 28980
subst 28937 28971 28968 28979 28981
refl 28935
law 28983
subst 28969 28935 28968 28982 28984
= 27716 193
= 27715 1
* 6912 254
* 6879 471
= 28989 1
+ 254 23504
spec 14923 23504 14924
+ 28389 23504
+ 5518 23497
+ 1 23497
= 28994 28995
spec 56 254 4279
refl 28993
law 28998
subst 28996 28389 254 28997 28999
= 24587 24589
spec 6631 127 6632
spec 29001 254 29002
subst 28990 28993 28991 29000 29003
subst 28990 28991 28821 28992 29004
= 27715 6422
= 255 1
spec 13402 51 13403
= 1 3067
= 3067 1
= 14935 193
add0 127
law 29012
refl 8712
law 29014
subst 29011 2667 127 29013 29015
addS 127 0
law 29017
subst 29010 8712 252 29016 29018
refl 2904
law 29020
subst 29009 2904 252 29019 29021
subst 29007 2904 6912 29008 29022
refl 27680
law 29024
subst 29006 252 6912 29023 29025
subst 28987 28988 28821 29005 29026
refl 27681
law 29028
subst 28986 27680 28821 29027 29029
subst 28934 28968 28935 28985 29030
subst 28934 28935 28822 28967 29031
refl 28931
law 29033
subst 28933 27681 28822 29032 29034
= 28694 27721
spec 12728 1 12729
refl 28690
law 29038
subst 29036 8 13 29037 29039
subst 28820 28931 28823 29035 29040
subst 28820 28823 28725 28930 29041
refl 28691
law 29043
subst 28819 28690 28725 29042 29044
subst 28720 28726 28718 28818 29045
subst 28719 28691 28718 29046 29044
+ 28715 28829
+ 9995 127
+ 23524 29049
+ 17 29050
+ 29051 28832
= 29052 1
+ 9495 28714
+ 28712 29054
+ 1 29055
+ 5 29056
+ 2724 29050
+ 24632 29058
+ 5 29059
+ 17 29060
= 29061 1
+ 5 29055
+ 1 29063
+ 17 29059
+ 5 29065
= 29066 8
= 29065 1
+ 5 29054
+ 28712 29069
+ 17 29058
+ 24632 29071
= 29072 28744
+ 17 28751
+ 2724 25
= 29074 29075
+ 5 113
= 11435 29077
all 29078
spec 34 5 4279
spec 29079 9495 29080
spec 29076 28714 29081
refl 29070
law 29083
subst 29073 29069 28716 29082 29084
+ 17 28744
+ 24632 25
= 29086 29087
spec 29079 28712 29080
spec 29088 29054 29089
subst 29068 29070 28717 29085 29090
refl 29064
law 29092
subst 29067 29063 28717 29091 29093
spec 29079 1 29080
spec 32 29055 29095
subst 29062 29064 28718 29094 29096
+ 28714 28829
+ 5 29098
+ 29050 28832
+ 17 29100
= 29101 25
= 29100 1
+ 9495 28713
+ 28712 29104
+ 1 29105
+ 23505 29106
+ 2724 29049
+ 24632 29108
+ 5 29109
+ 23524 29110
= 29111 1
+ 23505 29105
+ 1 29113
+ 23524 29109
+ 5 29115
= 29116 8
= 29115 1
+ 23505 29104
+ 28712 29119
+ 23524 29108
+ 24632 29121
= 29122 28744
+ 23524 28751
+ 23524 1
+ 2724 29125
= 29124 29126
+ 23653 1
+ 5 29128
= 28765 29129
all 29130
spec 34 23505 4279
spec 29131 9495 29132
spec 29127 28713 29133
refl 29120
law 29135
subst 29123 29119 29054 29134 29136
+ 23524 28744
+ 24632 29125
= 29138 29139
spec 29131 28712 29132
spec 29140 29104 29141
subst 29118 29120 29055 29137 29142
refl 29114
law 29144
subst 29117 29113 29055 29143 29145
+ 23524 8
+ 5 29125
= 29147 29148
spec 29131 1 29132
spec 29149 29105 29150
subst 29112 29114 29056 29146 29151
+ 28713 28829
+ 23505 29153
+ 29049 28832
+ 23524 29155
= 29156 29125
= 29155 1
+ 9495 112
+ 28712 29159
+ 1 29160
+ 2773 29161
+ 2724 127
+ 24632 29163
+ 5 29164
+ 9995 29165
= 29166 1
+ 2773 29160
+ 1 29168
+ 9995 29164
+ 5 29170
= 29171 8
= 29170 1
+ 2773 29159
+ 28712 29174
+ 9995 29163
+ 24632 29176
= 29177 28744
+ 9995 28751
+ 2724 28760
= 29179 29180
+ 10083 8
+ 5 22973
= 29182 29183
all 29184
spec 34 2773 4279
spec 29185 9495 29186
spec 29181 112 29187
refl 29175
law 29189
subst 29178 29174 29104 29188 29190
+ 9995 28744
+ 24632 28760
= 29192 29193
spec 29185 28712 29186
spec 29194 29159 29195
subst 29173 29175 29105 29191 29196
refl 29169
law 29198
subst 29172 29168 29105 29197 29199
+ 9995 8
+ 5 28760
= 29201 29202
spec 29185 1 29186
spec 29203 29160 29204
subst 29167 29169 29106 29200 29205
+ 112 28829
+ 2773 29207
+ 127 28832
+ 9995 29209
= 29210 28760
= 29209 1
+ 112 28828
+ 1 29213
+ 127 28831
+ 5 29215
= 29216 8
= 29215 1
+ 112 9495
+ 28712 29219
+ 127 2724
+ 24632 29221
= 29222 28744
spec 8361 9495 8362
refl 29220
law 29225
subst 29223 29219 29159 29224 29226
+ 127 28744
+ 24632 128
= 29228 29229
spec 8373 28712 8374
spec 29230 9495 29231
subst 29218 29220 29160 29227 29232
refl 29214
law 29234
subst 29217 29213 29160 29233 29235
spec 8373 1 8374
spec 10820 28828 29237
subst 29212 29214 29161 29236 29238
refl 29208
law 29240
subst 29211 29207 29161 29239 29241
+ 29049 1
+ 9995 128
= 29243 29244
+ 10083 5
+ 29246 1
= 29247 29182
all 29248
spec 23 2773 4279
spec 29249 112 29250
spec 29245 28829 29251
subst 29158 29208 29162 29242 29252
subst 29158 29162 29106 29206 29253
refl 29154
law 29255
subst 29157 29153 29106 29254 29256
+ 29050 1
+ 23524 29243
= 29258 29259
spec 28767 28713 28768
spec 29260 28829 29261
subst 29103 29154 29107 29257 29262
subst 29103 29107 29056 29152 29263
refl 29099
law 29265
subst 29102 29098 29056 29264 29266
+ 29051 1
+ 17 29258
= 29268 29269
spec 11437 28714 11438
spec 29270 28829 29271
subst 29053 29099 29057 29267 29272
subst 29053 29057 28718 29097 29273
+ 28715 28463
+ 29051 28704
= 29276 29268
= 28704 1
* 28822 1
* 28825 5
= 29280 1
* 28821 1
+ 55 29282
* 28824 5
+ 372 29284
= 29285 1
+ 1 29282
+ 5 29284
= 29288 8
= 29284 1
* 23504 1
+ 29291 8951
* 23497 5
+ 29293 6397
= 29294 1
+ 28712 8951
+ 24632 6397
= 29297 28744
refl 29296
law 29299
subst 29298 8951 9495 15019 29300
= 29294 24596
= 29293 1
* 127 9495
* 254 2724
= 29305 1
* 6078 254
* 2773 1
* 5 8951
= 29308 29309
spec 85 127 6340
spec 29310 254 29311
* 7612 254
* 15982 471
= 29314 6422
spec 9528 1 9529
refl 29313
law 29317
subst 29315 7612 6078 29316 29318
= 1 29314
spec 9555 1 9556
spec 23977 254 29321
subst 29320 29313 29304 29322 29318
subst 29306 29313 29307 29319 29323
subst 29306 29307 28712 29312 29324
* 127 8951
* 254 6397
= 29327 8951
refl 29326
law 29329
subst 29328 8951 9495 15019 29330
spec 24799 1 24800
subst 29303 29326 29304 29331 29332
subst 29303 29304 28712 29325 29333
refl 29292
law 29335
subst 29302 29291 28712 29334 29336
subst 29295 29296 28828 29301 29337
* 28824 1
+ 24797 6429
= 29339 29340
* 28959 1
+ 24823 59
= 29342 29343
all 29344
spec 80 23504 4279
spec 29345 254 29346
spec 29341 1 29347
subst 29290 29292 28828 29338 29348
refl 29287
law 29350
subst 29289 29282 28828 29349 29351
+ 1 29284
= 29285 29353
refl 29283
law 29355
subst 29354 55 1 24598 29356
subst 29286 29287 28829 29352 29357
* 28825 1
+ 55 29339
= 29359 29360
spec 6631 28821 6632
spec 29361 1 29362
subst 29281 29283 28829 29358 29363
= 28704 64
subst 29365 27681 28822 29032 28707
subst 29278 29279 28829 29364 29366
refl 29275
law 29368
subst 29277 28463 28829 29367 29369
+ 1 28704
= 28710 29371
= 28701 1
= 28701 8360
= 28700 1
= 28700 70
refl 28697
law 29377
subst 29376 27681 28822 29032 29378
subst 29375 28855 28722 28889 29379
refl 28698
law 29381
subst 29374 28697 28722 29380 29382
subst 29373 28747 28715 28779 29383
+ 28698 28463
refl 29385
law 29386
subst 29372 28698 28715 29384 29387
subst 28711 29275 29048 29370 29388
subst 28711 29048 28718 29274 29389
subst 28711 28718 28691 29047 29390
subst 28703 28463 17 28709 29391
subst 28696 28698 471 28699 29392
mp 28692 28693 29393
intro 29394
mp 28689 4279 29395
intro 29396
gen 29397
mp 28684 4279 29398
intro 29399
dne 29400
mp 28681 4279 29401
intro 29402
gen 29403
mp 346 28677 29404
intro 29405
dne 29406
mp 778 28671 29407
intro 29408
intro 29409
intro 29410
gen 29411
gen 29412
gen 29413
gen 29414
gen 29415
mp 788 28664 29416
intro 29417
+ 4538 17
* 888 29419
+ 112 29420
= 29421 1
* 1 9487
* 112 112
* 17 29424
* 1 29425
+ 5 10764
+ 29426 29427
+ 29423 29428
+ 23494 29429
+ 64 29430
* 5 29419
+ 29432 112
* 29433 252
+ 29434 17
= 1 29435
= 29435 1
+ 29426 10764
+ 29423 29438
+ 23494 29439
+ 64 29440
+ 29441 5
* 5 10778
* 127 127
* 112 29444
* 5 29445
+ 112 10778
+ 29446 29447
+ 29443 29448
+ 9483 29449
+ 6310 29450
+ 29451 17
= 29452 1
+ 29440 5
+ 64 29454
+ 29450 17
+ 6310 29456
= 29457 24218
= 29456 1
+ 29439 5
+ 23494 29460
+ 29449 17
+ 9483 29462
= 29463 23560
= 29462 1
+ 29438 5
+ 29423 29466
+ 29448 17
+ 29443 29468
+ 29443 1
= 29469 29470
= 29468 1
+ 10764 5
+ 29426 29473
+ 29447 17
+ 29446 29475
+ 29446 1
= 29476 29477
= 29475 1
+ 5 9487
+ 17 29480
+ 112 25
+ 17 113
= 29482 29483
spec 10821 5 10822
spec 29484 9487 29485
+ 17 24202
+ 10778 17
+ 112 29488
= 29489 113
+ 10778 1
= 29491 10780
spec 15 9487 4279
spec 29492 5 29493
refl 29487
law 29495
subst 29490 24202 29480 29494 29496
+ 29447 1
+ 112 29491
= 29498 29499
spec 23001 9487 23002
spec 29500 5 29501
subst 29479 29487 29481 29497 29502
subst 29479 29481 29427 29486 29503
refl 29474
law 29505
subst 29478 29473 29427 29504 29506
+ 29448 1
+ 29446 29498
= 29508 29509
* 254 254
* 127 29511
* 17 29512
+ 29513 5
+ 29514 1
+ 29513 8
= 29515 29516
all 29517
spec 23 29426 4279
spec 29518 10764 29519
spec 29510 5 29520
subst 29472 29474 29428 29507 29521
refl 29467
law 29523
subst 29471 29466 29428 29522 29524
+ 29449 1
+ 29443 29508
= 29526 29527
* 17 23504
+ 29529 5
+ 29530 1
+ 29529 8
= 29531 29532
all 29533
spec 23 29423 4279
spec 29534 29438 29535
spec 29528 5 29536
subst 29465 29467 29429 29525 29537
refl 29461
law 29539
subst 29464 29460 29429 29538 29540
+ 29450 1
+ 9483 29526
= 29542 29543
spec 23932 29439 23933
spec 29544 5 29545
subst 29459 29461 29430 29541 29546
refl 29455
law 29548
subst 29458 29454 29430 29547 29549
+ 29451 1
+ 6310 29542
= 29551 29552
spec 25049 29440 25050
spec 29553 5 29554
subst 29453 29455 29431 29550 29555
= 29435 42
= 29434 1
+ 29423 17
+ 64 29559
* 29560 8356
+ 29443 112
+ 6310 29562
* 29563 6912
= 29564 1
+ 64 23494
+ 29566 29439
+ 6310 9483
+ 29568 1
+ 6310 23560
= 29569 29570
spec 25049 23494 25050
spec 29571 29439 29572
* 64 8356
* 29559 8356
+ 29574 29575
* 6310 6912
* 29562 6912
+ 29577 29578
= 29579 1
+ 29566 29575
+ 29568 29578
= 29582 29569
= 29578 1
+ 29423 29426
+ 29585 10764
+ 29443 29446
+ 29587 1
+ 29443 29477
= 29588 29589
spec 29534 29426 29535
spec 29590 10764 29591
* 29423 8356
+ 29593 10772
* 29443 6912
+ 29595 10773
= 29596 1
+ 29585 10772
+ 29587 10773
= 29599 29588
refl 29598
law 29601
subst 29600 10772 10764 10791 29602
= 29596 11452
= 29595 1
* 29423 51
* 29423 112
+ 29606 29607
* 29443 51
* 29443 127
+ 29609 29610
= 29611 1
+ 29423 29607
+ 29443 29610
= 29614 29470
= 29610 1
* 9487 112
* 1 29617
* 10778 127
* 5 29619
= 29620 59
* 112 7612
= 16211 29622
spec 9511 112 9512
spec 29623 112 29624
refl 29618
law 29626
subst 29621 29617 29425 29625 29627
* 29443 1
* 5 16211
= 29629 29630
spec 85 9487 6340
spec 29631 112 29632
subst 29616 29618 29426 29628 29633
refl 29613
law 29635
subst 29615 29607 29426 29634 29636
+ 1 29610
= 29611 29638
spec 53 29423 4279
refl 29608
law 29641
subst 29639 29606 29423 29640 29642
subst 29612 29613 29585 29637 29643
* 29443 442
+ 29609 29629
= 29645 29646
* 29529 8
* 29529 5
* 29529 1
+ 29649 29650
= 29648 29651
all 29652
spec 74 29423 4279
spec 29653 51 29654
spec 29647 112 29655
subst 29605 29608 29585 29644 29656
refl 29594
law 29658
subst 29604 29593 29585 29657 29659
subst 29597 29598 29586 29603 29660
* 29562 1
+ 29629 615
= 29662 29663
* 29530 1
+ 29650 59
= 29665 29666
all 29667
spec 80 29423 4279
spec 29668 17 29669
spec 29664 8356 29670
subst 29584 29594 29586 29661 29671
subst 29584 29586 29439 29592 29672
refl 29581
law 29674
subst 29583 29575 29439 29673 29675
+ 1 29578
= 29579 29677
= 29577 1
* 64 51
+ 29680 24154
* 6310 51
+ 29682 9486
= 29683 1
+ 64 24154
+ 6310 9486
= 29686 24218
refl 29685
law 29688
subst 29687 24154 23494 24194 29689
+ 1 9486
= 29683 29691
spec 53 64 4279
refl 29681
law 29694
subst 29692 29680 64 29693 29695
subst 29684 29685 29566 29690 29696
* 6310 442
+ 29682 6524
= 29698 29699
spec 25013 51 25014
spec 29700 112 29701
subst 29679 29681 29566 29697 29702
refl 29576
law 29704
subst 29678 29574 29566 29703 29705
subst 29580 29581 29567 29676 29706
* 29563 1
+ 6524 29662
= 29708 29709
spec 24206 29559 24207
spec 29710 8356 29711
subst 29565 29576 29567 29707 29712
subst 29565 29567 29441 29573 29713
* 29560 275
* 29563 252
= 29716 29708
refl 29715
law 29718
subst 29717 275 8356 8725 29719
= 29434 11041
= 29433 1
+ 64 29423
+ 29723 17
+ 6310 29443
+ 29725 1
+ 6310 29470
= 29726 29727
spec 25049 29423 25050
spec 29728 17 29729
= 29433 7299
= 29432 1
* 1 29480
* 5 25
+ 6310 59
= 29734 29735
spec 73 5 10069
spec 29736 9487 29737
= 29432 59
= 29419 1
= 29419 42
refl 757
law 29742
subst 29741 671 9487 10839 29743
subst 29740 24202 29480 29494 29744
refl 760
law 29746
subst 29739 757 29480 29745 29747
subst 29732 29733 29723 29738 29748
refl 761
law 29750
subst 29731 760 29723 29749 29751
subst 29722 29724 29560 29730 29752
refl 762
law 29754
subst 29721 761 29560 29753 29755
subst 29558 29715 29561 29720 29756
subst 29558 29561 29441 29714 29757
refl 763
law 29759
subst 29557 762 29441 29758 29760
subst 29437 29442 29431 29556 29761
subst 29436 763 29431 29762 29760
+ 29426 29480
+ 29423 29764
+ 23494 29765
+ 64 29766
+ 17 29767
+ 17 10778
+ 29446 29769
+ 29443 29770
+ 9483 29771
+ 6310 29772
+ 112 29773
= 29774 1
+ 17 29766
+ 64 29776
+ 112 29772
+ 6310 29778
= 29779 24218
= 29778 1
+ 17 29765
+ 23494 29782
+ 112 29771
+ 9483 29784
= 29785 23560
= 29784 1
+ 17 29764
+ 29423 29788
+ 112 29770
+ 29443 29790
= 29791 29470
= 29790 1
+ 29426 29481
+ 112 29769
+ 29446 29795
= 29796 29477
refl 29794
law 29798
subst 29797 29481 29427 29486 29799
+ 112 29477
+ 29446 113
= 29801 29802
spec 10821 29426 10822
spec 29803 29480 29804
subst 29793 29794 29428 29800 29805
refl 29789
law 29807
subst 29792 29788 29428 29806 29808
+ 112 29470
+ 29443 113
= 29810 29811
spec 10821 29423 10822
spec 29812 29764 29813
subst 29787 29789 29429 29809 29814
refl 29783
law 29816
subst 29786 29782 29429 29815 29817
+ 112 23560
+ 9483 113
= 29819 29820
spec 10821 23494 10822
spec 29821 29765 29822
subst 29781 29783 29430 29818 29823
refl 29777
law 29825
subst 29780 29776 29430 29824 29826
+ 112 24218
+ 6310 113
= 29828 29829
spec 10821 64 10822
spec 29830 29766 29831
subst 29775 29777 29431 29827 29832
= 29421 113
= 29420 1
+ 1 3523
+ 51 29836
* 29837 29480
+ 5 8949
+ 51 29839
* 29840 29769
= 29841 1
+ 23494 29585
+ 64 29843
+ 29480 29844
+ 9483 29587
+ 6310 29846
+ 29769 29847
= 29848 1
+ 29426 9487
+ 29423 29850
+ 23494 29851
+ 64 29852
+ 5 29853
+ 29446 10778
+ 29443 29855
+ 9483 29856
+ 6310 29857
+ 17 29858
= 29859 1
+ 5 29852
+ 64 29861
+ 17 29857
+ 6310 29863
= 29864 24218
= 29863 1
+ 5 29851
+ 23494 29867
+ 17 29856
+ 9483 29869
= 29870 23560
= 29869 1
+ 5 29850
+ 29423 29873
+ 17 29855
+ 29443 29875
= 29876 29470
+ 17 29477
+ 29446 25
= 29878 29879
spec 29079 29426 29080
spec 29880 9487 29881
refl 29874
law 29883
subst 29877 29873 29764 29882 29884
+ 17 29470
+ 29443 25
= 29886 29887
spec 29079 29423 29080
spec 29888 29850 29889
subst 29872 29874 29765 29885 29890
refl 29868
law 29892
subst 29871 29867 29765 29891 29893
+ 17 23560
+ 9483 25
= 29895 29896
spec 29079 23494 29080
spec 29897 29851 29898
subst 29866 29868 29766 29894 29899
refl 29862
law 29901
subst 29865 29861 29766 29900 29902
+ 17 24218
+ 6310 25
= 29904 29905
spec 29079 64 29080
spec 29906 29852 29907
subst 29860 29862 29767 29903 29908
+ 9487 29844
+ 5 29910
+ 10778 29847
+ 17 29912
= 29913 25
= 29912 1
+ 9487 29843
+ 64 29916
+ 10778 29846
+ 6310 29918
= 29919 24218
= 29918 1
+ 9487 29585
+ 23494 29922
+ 10778 29587
+ 9483 29924
= 29925 23560
= 29924 1
+ 9487 29426
+ 29423 29928
+ 10778 29446
+ 29443 29930
= 29931 29470
spec 29492 29426 29493
refl 29929
law 29934
subst 29932 29928 29850 29933 29935
+ 10778 29470
+ 29443 29491
= 29937 29938
+ 23504 8
+ 23504 1
+ 5 29941
= 29940 29942
all 29943
spec 34 9487 4279
spec 29944 29423 29945
spec 29939 29426 29946
subst 29927 29929 29851 29936 29947
refl 29923
law 29949
subst 29926 29922 29851 29948 29950
+ 10778 23560
+ 9483 29491
= 29952 29953
spec 29944 23494 29945
spec 29954 29585 29955
subst 29921 29923 29852 29951 29956
refl 29917
law 29958
subst 29920 29916 29852 29957 29959
+ 10778 24218
+ 6310 29491
= 29961 29962
spec 29944 64 29945
spec 29963 29843 29964
subst 29915 29917 29853 29960 29965
refl 29911
law 29967
subst 29914 29910 29853 29966 29968
+ 29769 1
+ 17 29491
= 29970 29971
spec 11437 9487 11438
spec 29972 29844 29973
subst 29849 29911 29854 29969 29974
subst 29849 29854 29767 29909 29975
* 51 29480
* 29836 29480
+ 29977 29978
* 51 29769
* 29839 29769
+ 29980 29981
= 29982 1
+ 29480 29978
+ 29769 29981
= 29985 29970
= 29981 1
+ 23494 29426
+ 29723 29988
+ 9483 29446
+ 29725 29990
= 29991 1
+ 29423 29988
+ 64 29993
+ 29443 29990
+ 6310 29995
= 29996 24218
+ 29443 23560
+ 9483 29470
= 29998 29999
+ 29529 1
+ 5 30001
= 29532 30002
all 30003
spec 34 29423 4279
spec 30004 23494 30005
spec 30000 29426 30006
refl 29994
law 30008
subst 29997 29993 29843 30007 30009
spec 29728 29988 29729
subst 29992 29994 29844 30010 30011
* 3523 29480
+ 29733 30013
* 5 29769
* 8949 29769
+ 30015 30016
= 30017 1
+ 29723 30013
+ 29725 30016
= 30020 29726
= 30016 1
* 3523 5
* 3523 9487
+ 30023 30024
* 8949 10778
+ 9534 30026
= 30027 1
+ 23494 30024
+ 9483 30026
= 30030 23560
= 30026 1
* 112 9487
* 1 30033
* 127 10778
* 5 30035
= 30036 59
= 30035 1
* 671 112
* 4538 127
= 30040 6078
refl 30039
law 30042
subst 30041 671 9487 10839 30043
= 1 30040
* 4538 1
* 127 615
= 30046 30047
spec 23978 17 23979
spec 30048 112 30049
subst 30045 30039 30033 30050 30043
subst 30038 30039 29617 30044 30051
subst 30038 29617 29425 29625 30052
refl 30034
law 30054
subst 30037 30033 29425 30053 30055
* 8949 1
* 5 7612
= 30057 30058
spec 85 112 6340
spec 30059 9487 30060
subst 30032 30034 29426 30056 30061
refl 30029
law 30063
subst 30031 30024 29426 30062 30064
+ 1 30026
= 30027 30066
= 9534 1
* 1 148
= 9524 59
refl 30069
law 30071
subst 30070 148 3566 15796 30072
spec 30059 5 30060
subst 30068 30069 23494 30073 30074
refl 30025
law 30076
subst 30067 30023 23494 30075 30077
subst 30028 30029 29988 30065 30078
* 8949 25
+ 9534 30057
= 30080 30081
* 8952 8
* 8952 5
+ 30084 9535
= 30083 30085
all 30086
spec 74 3523 4279
spec 30087 5 30088
spec 30082 9487 30089
subst 30022 30025 29988 30079 30090
refl 30019
law 30092
subst 30021 30013 29988 30091 30093
+ 1 30016
= 30017 30095
refl 30014
law 30097
subst 30096 29733 29723 29738 30098
subst 30018 30019 29989 30094 30099
* 29839 1
+ 59 30057
= 30101 30102
spec 79 3523 10846
spec 30103 29480 30104
subst 29987 30014 29989 30100 30105
subst 29987 29989 29844 30012 30106
refl 29984
law 30108
subst 29986 29978 29844 30107 30109
+ 1 29981
= 29982 30111
= 29980 1
+ 372 14589
* 51 10778
+ 5670 30115
= 30116 1
+ 5 14589
+ 17 30115
= 30119 25
spec 56 9487 4279
refl 30118
law 30122
subst 30120 14589 9487 30121 30123
+ 1 30115
= 30116 30125
refl 30114
law 30127
subst 30126 372 5 6619 30128
subst 30117 30118 29480 30124 30129
* 51 25
+ 5670 55
= 30131 30132
spec 24133 5 24134
spec 30133 9487 30134
subst 30113 30114 29480 30130 30135
refl 29979
law 30137
subst 30112 29977 29480 30136 30138
subst 29983 29984 29845 30110 30139
* 29840 1
+ 55 30101
= 30141 30142
spec 6631 29836 6632
spec 30143 29480 30144
subst 29842 29979 29845 30140 30145
subst 29842 29845 29767 29976 30146
* 29837 757
* 29840 29419
= 30149 30141
refl 30148
law 30151
subst 30150 757 29480 29745 30152
* 1 29419
= 29420 30154
= 888 1
+ 29836 51
+ 29839 51
= 30158 1
+ 51 3523
+ 1 30160
spec 10874 3523 10876
+ 3523 51
+ 1 30163
+ 8949 51
+ 5 30165
= 30166 8
+ 8949 1
+ 1 8949
= 30168 30169
spec 15 3523 4279
spec 30170 51 30171
refl 30164
law 30173
subst 30167 30163 30160 30172 30174
+ 29839 1
+ 5 30168
= 30176 30177
spec 22 3523 10886
spec 30178 51 30179
subst 30159 30164 30161 30175 30180
subst 30159 30161 29837 30162 30181
s 29836
= 1 30158
+ 29836 0
s 30185
+ 29839 0
s 30187
= 30188 193
add0 29836
law 30190
refl 30186
law 30192
subst 30189 30185 29836 30191 30193
addS 29836 0
law 30195
subst 30159 30186 30183 30194 30196
refl 30157
law 30198
subst 30184 30157 30183 30197 30199
= 888 193
= 260 1
* 8356 1
* 6912 5
= 30204 1
+ 55 615
+ 372 9507
= 30207 1
+ 1 615
+ 5 9507
= 30210 8
spec 10837 1 10838
refl 30209
law 30213
subst 30211 615 3523 30212 30214
+ 1 9507
= 30207 30216
refl 30206
law 30218
subst 30217 55 1 24598 30219
subst 30208 30209 29836 30215 30220
spec 15808 1 15809
subst 30205 30206 29836 30221 30222
= 260 64
refl 280
law 30225
subst 30224 275 8356 8725 30226
subst 30202 30203 29836 30223 30227
refl 756
law 30229
subst 30201 280 29836 30228 30230
subst 30156 30183 30157 30200 30231
subst 30156 30157 29837 30182 30232
refl 758
law 30234
subst 30155 756 29837 30233 30235
subst 29835 30148 29838 30153 30236
subst 29835 29838 29767 30147 30237
refl 759
law 30239
subst 29834 758 29767 30238 30240
subst 29422 29768 29431 29833 30241
subst 29422 29431 763 29763 30242
gen 30243
gen 30244
gen 30245
gen 30246
mp 768 29418 30247
intro 30248
imp 737 28271
all 30250
imp 30251 89
all 30252
imp 30253 89
imp 204 30254
all 30255
spec 30255 1 4279
spec 92 1 4279
mp 92 30257 30258
intro 30259
imp 292 28271
all 30261
imp 30262 89
all 30263
imp 30264 89
imp 248 30265
imp 30255 30266
all 30267
imp 1624 746
all 30269
imp 30270 89
all 30271
imp 30272 89
imp 97 30273
ind 30255
* 6 112
s 30276
* 30277 1
* 308 0
s 30279
= 30278 30280
imp 30281 89
all 30282
imp 30283 89
imp 1624 30284
all 30285
spec 30271 0 4279
spec 181 1 4279
imp 97 186
imp 390 30289
all 25211
spec 125 193 4279
spec 30291 0 30292
spec 30290 1 30293
mp 1624 30294 4279
mp 97 30295 20845
mp 180 30288 30296
intro 30297
dne 30298
intro 30299
gen 30300
mp 30286 30287 30301
intro 30302
intro 30303
mp 30274 30275 30304
spec 28212 5 28213
mp 102 30306 28215
mp 248 30307 4279
mp 204 4279 30308
* 27716 17
s 30310
= 28281 30311
imp 30312 89
all 30313
imp 30314 89
imp 13765 30315
all 30316
imp 30317 89
all 30318
imp 30319 89
* 698 5
= 30321 28464
imp 30322 89
all 30323
imp 30324 89
imp 30325 89
all 30326
* 812 5
= 30328 28476
imp 30329 89
all 30330
imp 30331 89
imp 30332 89
all 30333
imp 30334 89
imp 2282 30335
imp 21743 30336
imp 27714 30337
imp 27707 30338
imp 10751 27764
imp 606 30340
all 30341
* 907 5
s 28502
= 30343 30344
imp 30345 89
all 30346
imp 30347 89
imp 30348 89
all 30349
imp 30350 89
imp 248 30351
imp 14141 30352
imp 30342 30353
imp 27760 30354
all 30355
= 442 508
imp 30357 89
all 30358
imp 30359 89
= 59 912
imp 30361 89
all 30362
imp 30363 89
imp 686 30364
imp 606 30365
all 30366
* 940 5
* 27040 1
s 30369
= 30368 30370
imp 30371 89
all 30372
imp 30373 89
imp 30374 89
all 30375
imp 30376 89
imp 248 30377
imp 234 30378
imp 30367 30379
imp 30360 30380
all 30381
all 30382
spec 714 112 4279
spec 30383 17 30384
spec 30356 17 30385
spec 30339 5 30386
mp 682 30387 4279
mp 693 30388 4279
spec 92 17 4279
mp 21687 30389 30390
mp 962 30391 4279
* 28604 17
s 30393
= 28632 30394
imp 30395 89
all 30396
imp 30397 89
imp 3934 30398
all 30399
imp 30400 89
all 30401
imp 30402 89
* 27965 1
* 27996 17
s 30405
= 30404 30406
imp 30407 89
all 30408
imp 30409 89
imp 3338 30410
all 30411
imp 30412 89
all 30413
imp 30414 89
* 127 30394
+ 30416 17
* 28604 30417
s 30418
= 28632 30419
imp 30420 89
all 30421
imp 30422 89
imp 3934 30423
all 30424
* 17 28464
+ 30426 1
spec 30413 30427 4279
* 940 1
= 30429 5
imp 30430 89
all 30431
imp 30432 89
s 28704
* 28335 30434
* 112 30434
+ 30436 5
* 27716 30437
s 30438
= 1 30419
* 28604 1
s 30441
* 127 30442
+ 30443 1
* 28604 30444
s 30445
* 28606 30442
= 30446 30447
* 27996 1
s 30449
* 5 30450
+ 30451 1
* 27996 30452
s 30453
* 27996 5
s 30455
* 30456 30450
= 30454 30457
all 30458
spec 725 27716 4279
spec 30459 112 30460
spec 30448 5 30461
refl 30439
law 30463
subst 30440 30439 30435 30462 30464
imp 6172 89
* 28606 30394
= 28632 30467
imp 30468 89
all 30469
imp 30470 89
* 27996 254
s 30472
= 30429 30473
imp 30474 89
all 30475
imp 30476 89
* 30473 5
= 30429 30478
imp 30479 89
all 30480
imp 30481 89
imp 30477 30482
= 28557 17
imp 30484 89
all 30485
imp 30486 89
= 28557 69
imp 30488 89
all 30489
imp 30490 89
imp 30487 30491
all 30492
* 193 471
s 30494
spec 626 30495 4279
spec 30493 28335 30496
spec 30483 30434 30497
= 30404 30473
imp 30499 89
all 30500
imp 30501 89
imp 2561 30502
spec 30503 1 4279
spec 210 1 4279
spec 209 127 30505
spec 629 1 4279
spec 628 127 30507
mp 3934 30508 4279
mp 14094 30506 30509
mp 30466 30510 4279
mp 2474 30504 30511
mp 28636 30498 30512
mp 30471 4279 30513
intro 30514
* 27996 112
s 30516
* 30473 30517
= 30404 30518
imp 30519 89
all 30520
imp 30521 89
subst 4291 1 127 4279 4311
* 472 912
s 30524
* 30525 1
= 30526 5
imp 30527 89
all 30528
imp 30529 89
* 30434 28335
= 1 30467
* 28606 1
* 1 28606
= 30533 30534
spec 66 28335 4279
spec 30535 30434 30536
refl 30435
law 30538
subst 30532 30435 30531 30537 30539
* 27010 1
= 30541 30394
imp 30542 89
all 30543
imp 30544 89
= 30526 30517
imp 30546 89
all 30547
imp 30548 89
* 30517 5
= 30526 30550
imp 30551 89
all 30552
imp 30553 89
imp 30549 30554
* 1032 945
s 30556
* 30557 1
= 30558 17
imp 30559 89
all 30560
imp 30561 89
= 30558 69
imp 30563 89
all 30564
imp 30565 89
imp 30562 30566
all 30567
spec 626 26981 4279
spec 30568 30434 30569
spec 30555 28335 30570
* 26981 17
= 30572 30434
spec 30543 17 4279
mp 30573 30574 4279
intro 30575
mp 30545 30571 30576
subst 30530 30531 30435 30540 30577
subst 30522 127 1 30523 30578
mp 30471 4279 30579
intro 30580
mp 30466 30515 30581
intro 30582
dne 30583
subst 30433 30435 30439 30465 30584
intro 30585
gen 30586
mp 30425 30428 30587
intro 30588
mp 30415 4279 30589
intro 30590
gen 30591
mp 30324 4279 30592
intro 30593
dne 30594
mp 30403 4279 30595
intro 30596
gen 30597
mp 30327 30392 30598
intro 30599
dne 30600
mp 30320 4279 30601
intro 30602
gen 30603
mp 30253 30309 30604
intro 30605
dne 30606
intro 30607
intro 30608
gen 30609
mp 30268 30305 30610
mp 30256 30260 30611
intro 30612
intro 30613
gen 30614
gen 30615
mp 755 30249 30616
intro 30617
s 148
* 17 30619
+ 30620 5
* 112 30621
s 30622
= 30623 1
* 17 17
* 5 30625
* 1 30626
+ 6347 6310
+ 30627 30628
+ 51 30629
s 671
* 30631 30619
= 1 30632
= 30632 1
+ 51 6310
+ 51 6347
* 30635 30636
+ 51 9487
+ 51 3566
* 30638 30639
= 30640 1
+ 30627 6310
+ 30636 30642
* 5 29425
+ 30644 9487
+ 30639 30645
= 30646 1
+ 6347 30642
+ 51 30648
+ 3566 30645
+ 51 30650
= 30651 442
+ 30644 1
+ 3566 30653
+ 30644 10011
= 30654 30655
+ 9482 8
+ 5 11432
= 30657 30658
all 30659
spec 34 6347 4279
spec 30660 30627 30661
spec 30656 6310 30662
refl 30649
law 30664
subst 30652 30648 30629 30663 30665
+ 30639 1
+ 51 10011
= 30667 30668
spec 8702 6347 8703
spec 30669 30642 30670
subst 30647 30649 30630 30666 30671
* 51 30636
* 6310 30636
+ 30673 30674
* 51 30639
* 9487 30639
+ 30676 30677
= 30678 1
+ 30636 30674
+ 30639 30677
= 30681 30667
= 30677 1
+ 6310 30627
+ 1 9487
= 14528 30685
spec 15 6310 4279
spec 30686 30627 30687
* 6310 6347
+ 29682 30689
* 9487 51
* 9487 3566
+ 30691 30692
= 30693 1
+ 6310 30689
+ 9487 30692
= 30696 14528
= 30692 1
* 1 30625
* 5 30699
* 5 29424
* 17 30701
= 30702 1
* 64 30625
spec 6526 30625 6527
* 59 30625
* 69 29424
* 1 29424
= 30707 30708
refl 30706
law 30710
subst 30709 59 64 6484 30711
= 1 30707
spec 84 30625 6537
subst 30713 30706 30700 30714 30711
subst 30703 30706 30704 30712 30715
subst 30703 30704 30627 30705 30716
* 17 6347
* 5 30718
* 112 3566
* 17 30720
= 30721 70
= 30720 1
* 6347 17
spec 10017 17 10018
* 70 17
* 148 112
= 30727 3523
refl 30726
law 30729
subst 30728 70 6347 10023 30730
= 1 30727
spec 6392 17 10028
subst 30732 30726 30718 30733 30730
subst 30723 30726 30724 30731 30734
subst 30723 30724 30699 30725 30735
refl 30719
law 30737
subst 30722 30718 30699 30736 30738
spec 9490 6347 9491
subst 30698 30719 30700 30739 30740
subst 30698 30700 30627 30717 30741
refl 30695
law 30743
subst 30697 30689 30627 30742 30744
+ 1 30692
= 30693 30746
spec 53 6310 4279
refl 30690
law 30749
subst 30747 29682 6310 30748 30750
subst 30694 30695 30684 30745 30751
* 9487 442
+ 30691 9488
= 30753 30754
* 10778 8
* 10778 5
+ 30757 16211
= 30756 30758
all 30759
spec 74 6310 4279
spec 30760 51 30761
spec 30755 6347 30762
subst 30683 30690 30684 30752 30763
subst 30683 30684 30642 30688 30764
refl 30680
law 30766
subst 30682 30674 30642 30765 30767
+ 1 30677
= 30678 30769
= 30676 1
* 51 6347
+ 19009 30772
* 51 3566
+ 19009 30774
= 30775 1
+ 51 30772
+ 51 30774
= 30778 442
spec 56 6347 4279
refl 30777
law 30781
subst 30779 30772 6347 30780 30782
+ 1 30774
= 30775 30784
refl 30773
law 30786
subst 30785 19009 51 4313 30787
subst 30776 30777 30636 30783 30788
* 51 442
+ 19009 55
= 30790 30791
spec 24133 51 24134
spec 30792 6347 30793
subst 30771 30773 30636 30789 30794
refl 30675
law 30796
subst 30770 30673 30636 30795 30797
subst 30679 30680 30643 30768 30798
* 30638 1
+ 55 9488
= 30800 30801
spec 6631 6310 6632
spec 30802 30636 30803
subst 30641 30675 30643 30799 30804
subst 30641 30643 30630 30672 30805
* 30635 716
* 30638 30619
= 30808 30800
= 30619 1
+ 6347 51
= 10011 15570
spec 15 6347 4279
spec 30812 51 30813
s 6347
+ 3566 51
= 1 30816
= 30816 1
+ 6347 0
s 30819
+ 3566 0
s 30821
= 30822 193
add0 6347
law 30824
refl 30820
law 30826
subst 30823 30819 6347 30825 30827
addS 6347 0
law 30829
subst 30818 30820 30815 30828 30830
refl 30811
law 30832
subst 30817 30811 30815 30831 30833
= 30619 193
refl 716
law 30836
subst 30835 70 6347 10023 30837
subst 30810 30815 30811 30834 30838
subst 30810 30811 30636 30814 30839
refl 30807
law 30841
subst 30809 716 30636 30840 30842
* 1 30619
= 30632 30844
= 30631 1
+ 6310 51
spec 30686 51 30687
s 6310
+ 9487 51
= 1 30850
= 30850 1
+ 6310 0
s 30853
+ 9487 0
s 30855
= 30856 193
add0 6310
law 30858
refl 30854
law 30860
subst 30857 30853 6310 30859 30861
addS 6310 0
law 30863
subst 30852 30854 30849 30862 30864
refl 30847
law 30866
subst 30851 30847 30849 30865 30867
= 30631 193
refl 721
law 30870
subst 30869 69 6310 9499 30871
subst 30846 30849 30847 30868 30872
subst 30846 30847 30635 30848 30873
refl 722
law 30875
subst 30845 721 30635 30874 30876
subst 30634 30807 30637 30843 30877
subst 30634 30637 30630 30806 30878
subst 30633 722 30630 30879 30876
+ 30629 51
+ 3566 9487
+ 30644 30882
+ 30883 51
= 30884 1
+ 51 30628
+ 30627 30886
+ 30644 442
+ 51 30653
= 30888 30889
* 17 29445
+ 30891 8
+ 30891 1
+ 5 30893
= 30892 30894
all 30895
spec 34 30627 4279
spec 30896 51 30897
spec 30890 30628 30898
+ 30628 51
+ 30627 30900
+ 30882 51
+ 30644 30902
= 30903 30653
= 30902 1
+ 6347 30635
+ 3566 442
= 30907 30668
spec 30660 51 30661
spec 30908 6310 30909
+ 6347 30847
+ 3566 30850
= 30912 10011
refl 30911
law 30914
subst 30913 30847 30635 30848 30915
+ 30882 1
+ 3566 14528
= 30917 30918
+ 9482 5
+ 30920 1
= 30921 30657
all 30922
spec 23 6347 4279
spec 30923 6310 30924
spec 30919 51 30925
subst 30905 30911 30906 30916 30926
subst 30905 30906 30886 30910 30927
refl 30901
law 30929
subst 30904 30900 30886 30928 30930
+ 30883 1
+ 30644 30917
= 30932 30933
+ 30891 5
+ 30935 1
= 30936 30892
all 30937
spec 23 30627 4279
spec 30938 30628 30939
spec 30934 51 30940
subst 30885 30901 30887 30931 30941
subst 30885 30887 30630 30899 30942
s 30629
= 1 30884
+ 30629 0
s 30946
+ 30883 0
s 30948
= 30949 193
add0 30629
law 30951
refl 30947
law 30953
subst 30950 30946 30629 30952 30954
addS 30629 0
law 30956
subst 30885 30947 30944 30955 30957
refl 30881
law 30959
subst 30945 30881 30944 30958 30960
= 30623 193
= 30622 1
* 1 6310
+ 30964 5
+ 1 30965
* 17 30966
* 5 9487
+ 30968 17
+ 5 30969
* 112 30970
= 30971 1
* 17 30965
+ 70 30973
* 112 30969
+ 148 30975
= 30976 1
+ 6347 30973
+ 3566 30975
= 30979 10011
= 30975 1
* 17 30964
+ 30982 69
* 112 30968
+ 30984 671
= 30985 1
+ 30627 69
+ 30644 671
= 30988 30653
refl 30987
law 30990
subst 30989 69 6310 9499 30991
+ 1 671
= 30985 30993
= 30984 1
* 17 6310
* 1 30996
* 5 30033
= 30998 59
= 30033 1
* 6310 17
spec 9490 17 9491
* 69 17
= 30039 3523
refl 31003
law 31005
subst 31004 69 6310 9499 31006
= 1 30039
spec 9506 17 9513
subst 31008 31003 30996 31009 31006
subst 31000 31003 31001 31007 31010
subst 31000 31001 30626 31002 31011
refl 30997
law 31013
subst 30999 30996 30626 31012 31014
* 6347 6310
spec 10017 6310 10018
* 70 6310
* 148 9487
= 31019 29423
refl 31018
law 31021
subst 31020 70 6347 10023 31022
= 1 31019
spec 6392 6310 10028
subst 31024 31018 30982 31025 31022
subst 30995 31018 31016 31023 31026
subst 30995 31016 30997 31017 31027
subst 30995 30997 30627 31015 31028
refl 30983
law 31030
subst 30994 30982 30627 31029 31031
subst 30986 30987 30642 30992 31032
+ 30968 1
* 112 31034
+ 30984 615
= 31035 31036
spec 10048 30964 10049
spec 31037 5 31038
subst 30981 30983 30642 31033 31039
refl 30978
law 31041
subst 30980 30973 30642 31040 31042
+ 1 30975
= 30976 31044
refl 30974
law 31046
subst 31045 70 6347 10023 31047
subst 30977 30978 30648 31043 31048
spec 10044 30965 10050
subst 30972 30974 30648 31049 31050
subst 30972 30648 30629 30663 31051
= 30622 615
= 30621 1
+ 30965 1
+ 30969 5
= 31056 1
+ 30964 13
+ 30968 8
+ 5 31034
= 31059 31060
* 17 10778
+ 31062 8
+ 31062 1
+ 5 31064
= 31063 31065
all 31066
spec 34 30964 4279
spec 31067 1 31068
spec 31061 5 31069
+ 30964 8
+ 30968 18
= 31072 31034
refl 31071
law 31074
subst 31073 8 13 29037 31075
+ 30969 1
+ 30968 25
= 31077 31078
+ 31062 5
+ 31080 1
= 31081 31063
all 31082
spec 23 30964 4279
spec 31083 5 31084
spec 31079 1 31085
subst 31057 31071 31058 31076 31086
subst 31057 31058 30966 31070 31087
= 30621 13
= 30620 1
* 5 30636
* 17 30639
= 31092 1
+ 5 30964
spec 12728 30964 12729
* 5 6347
+ 10058 31096
* 17 3566
+ 10775 31098
= 31099 1
+ 5 31096
+ 17 31098
= 31102 25
= 31098 1
* 64 17
spec 6526 17 6527
* 59 17
* 69 112
= 31108 3523
refl 31107
law 31110
subst 31109 59 64 6484 31111
= 1 31108
spec 84 17 6537
subst 31113 31107 31096 31114 31111
subst 31104 31107 31105 31112 31115
subst 31104 31105 30964 31106 31116
refl 31101
law 31118
subst 31103 31096 30964 31117 31119
+ 1 31098
= 31099 31121
refl 31097
law 31123
subst 31122 10058 5 11459 31124
subst 31100 31101 31094 31120 31125
spec 11465 6347 11468
subst 31093 31097 31094 31126 31127
subst 31093 31094 30965 31095 31128
= 30620 70
refl 717
law 31131
subst 31130 716 30636 30840 31132
subst 31090 31091 30965 31129 31133
refl 718
law 31135
subst 31089 717 30965 31134 31136
subst 31054 31055 30966 31088 31137
refl 719
law 31139
subst 31053 718 30966 31138 31140
subst 30963 30967 30629 31052 31141
refl 720
law 31143
subst 30962 719 30629 31142 31144
subst 30624 30944 30881 30961 31145
subst 30624 30881 30630 30943 31146
subst 30624 30630 722 30880 31147
gen 31148
gen 31149
gen 31150
mp 726 30618 31151
intro 31152
* 18424 5
* 26981 1
s 31155
= 31154 31156
imp 31157 89
all 31158
imp 31159 89
imp 31160 89
all 31161
imp 31162 89
= 58 254
imp 31164 89
all 31165
spec 27713 193 4279
spec 446 1 4279
mp 446 31167 31168
imp 858 186
imp 20424 31170
spec 30291 17 30292
spec 31171 112 31172
+ 193 5
= 31174 17
spec 735 5 4279
+ 6 17
= 31177 1
+ 51 13
+ 168 5
= 1 31180
= 31180 1
+ 7297 5
= 31183 1
+ 51 18
= 31185 442
refl 8700
law 31187
subst 31186 8 13 29037 31188
+ 7297 1
+ 51 25
= 31190 31191
spec 8702 5 8703
spec 31192 1 31193
subst 31184 8700 31179 31189 31194
= 31180 13
= 168 1
spec 12728 51 12729
= 1 3021
= 3021 1
= 7308 193
refl 12757
law 31202
subst 31201 12756 5 22262 31203
addS 5 0
law 31205
subst 31200 12757 6 31204 31206
refl 12712
law 31208
subst 31199 12712 6 31207 31209
subst 31197 12712 6627 31198 31210
refl 7
law 31212
subst 31196 6 6627 31211 31213
subst 31182 8699 31179 31195 31214
subst 31181 7 31179 31215 31213
+ 442 5
spec 8702 1 8703
spec 8701 5 31218
= 31177 42
refl 31174
law 31221
subst 31220 193 442 12770 31222
subst 31178 31217 31179 31219 31223
subst 31178 31179 7 31216 31224
subst 31178 7 17 4279 31225
mp 31175 31176 31226
intro 31227
mp 737 31173 31228
mp 1321 31229 4279
mp 2282 31169 31230
* 27855 5
s 30541
= 31232 31233
imp 31234 89
all 31235
imp 31236 89
imp 31237 89
all 31238
imp 31239 89
* 18424 1
* 18423 18423
* 18423 31242
s 31243
= 31241 31244
imp 31245 89
all 31246
= 442 18423
imp 31248 89
all 31249
imp 31250 89
spec 669 694 4279
spec 26528 254 26529
mp 26518 31253 13766
mp 27760 31254 4279
mp 31251 31252 31255
* 255 912
s 31257
* 31258 5
s 30526
= 31259 31260
imp 31261 89
all 31262
imp 31263 89
imp 31264 89
all 31265
imp 31266 89
* 252 27854
* 10736 31268
+ 31269 5
* 27855 31270
= 31271 31233
imp 31272 89
all 31273
imp 31274 89
* 275 18423
* 2895 31276
+ 31277 1
spec 31265 31278 4279
* 18424 31278
* 26981 31277
s 31281
= 31280 31282
spec 31273 31277 4279
= 31271 1
* 18424 31277
+ 31286 31241
* 27855 31269
+ 31288 31232
= 31289 1
+ 31286 31244
* 27854 27854
* 27854 31292
s 31293
+ 31288 31294
= 31295 1
* 811 31277
s 31297
+ 31286 31298
* 26919 31269
s 31300
+ 31288 31301
= 31302 1
+ 18424 811
* 31304 31277
s 31305
+ 27855 26919
* 31307 31269
s 31308
* 1 31269
s 31310
= 31309 31311
= 1 27010
= 27010 1
+ 275 168
* 31315 471
s 31316
+ 252 275
* 31318 508
s 31319
= 31320 1
+ 18423 811
s 31322
= 1 31307
+ 27855 1
+ 27854 1
s 31326
= 31325 31327
spec 11 18423 4279
spec 31328 811 31329
refl 31304
law 31331
subst 31324 31304 31323 31330 31332
= 31320 193
* 31318 1
+ 263 280
= 31335 31336
+ 255 5
* 31338 1
+ 22371 59
= 31339 31340
all 31341
spec 80 275 4279
spec 31342 168 31343
spec 31337 471 31344
refl 31317
law 31346
subst 31334 31316 31322 31345 31347
subst 31321 31323 31304 31333 31348
s 6171
= 27010 31350
s 1852
= 1 31318
addS 275 17
law 31354
refl 31315
law 31356
subst 31353 31315 31352 31355 31357
= 255 193
subst 8692 1852 127 4279 8727
refl 252
law 31361
subst 31359 127 1852 31360 31362
subst 29007 31352 31315 31358 31363
refl 26981
law 31365
subst 31351 252 31315 31364 31366
subst 31314 31317 31304 31349 31367
subst 31313 26981 31304 31368 31366
refl 31306
law 31370
subst 31312 31304 26981 31369 31371
+ 31286 31297
s 31373
+ 31288 31300
s 31375
= 31376 193
= 1 31308
* 31307 1
* 27855 1
* 26919 1
+ 31380 31381
= 31379 31382
+ 31258 5
* 31384 1
* 31258 1
+ 31386 59
= 31385 31387
all 31388
spec 80 18424 4279
spec 31389 811 31390
spec 31383 31277 31391
refl 31305
law 31393
subst 31378 31305 31373 31392 31394
refl 31374
law 31396
subst 31377 31373 31305 31395 31397
addS 31286 31297
law 31399
subst 31303 31374 31306 31398 31400
subst 31303 31306 31282 31372 31401
+ 31288 193
= 31295 31403
= 1 31300
= 31300 1
* 168 2895
* 471 31276
* 31407 31408
* 508 31268
* 1 31410
= 31411 31293
* 275 10736
= 1 31413
= 31413 1
* 275 391
* 252 26662
= 31417 263
refl 31416
law 31419
subst 31418 391 471 4279 31420
+ 30968 3566
+ 6310 31422
+ 5 31423
= 1 31417
= 31417 1
+ 5 6310
* 8356 31427
* 6912 10764
= 31429 1
+ 31427 31422
+ 10764 1
+ 17 14528
= 31432 31433
spec 11437 6310 11438
spec 31434 31422 31435
* 51 31427
* 112 31427
+ 31437 31438
* 51 10764
* 127 10764
+ 31440 31441
= 31442 1
+ 31427 31438
+ 10764 31441
= 31445 31432
= 31441 1
+ 3566 30968
= 11432 11457
spec 15 3566 4279
spec 31449 30968 31450
* 112 6310
+ 148 31452
* 127 9487
+ 146 31454
= 31455 1
+ 3566 31452
+ 9482 31454
= 31458 11432
= 31454 1
* 5 671
* 17 4538
= 31462 70
refl 31461
law 31464
subst 31463 671 9487 10839 31465
* 3566 17
* 9482 1
* 17 7612
= 31468 31469
spec 6393 112 6394
spec 31470 17 31471
* 148 17
* 146 112
= 31474 3523
refl 31473
law 31476
subst 31475 148 3566 15796 31477
= 1 31474
* 146 1
* 127 70
= 31480 31481
spec 23978 5 23979
spec 31482 17 31483
subst 31479 31473 31452 31484 31477
subst 31460 31473 31467 31478 31485
subst 31460 31467 31461 31472 31486
subst 31460 31461 30968 31466 31487
refl 31457
law 31489
subst 31459 31452 30968 31488 31490
+ 1 31454
= 31455 31492
refl 31453
law 31494
subst 31493 148 3566 15796 31495
subst 31456 31457 31448 31491 31496
* 127 25
+ 146 7612
= 31498 31499
* 254 8
+ 15982 8951
= 31501 31502
all 31503
spec 74 112 4279
spec 31504 5 31505
spec 31500 6310 31506
subst 31447 31453 31448 31497 31507
subst 31447 31448 31422 31451 31508
refl 31444
law 31510
subst 31446 31438 31422 31509 31511
+ 1 31441
= 31442 31513
= 31440 1
+ 372 14586
+ 5670 14589
= 31517 1
+ 5 14586
+ 17 14589
= 31520 25
refl 31519
law 31522
subst 31521 14586 6310 14622 31523
+ 1 14589
= 31517 31525
refl 31516
law 31527
subst 31526 372 5 6619 31528
subst 31518 31519 31427 31524 31529
spec 30133 6310 30134
subst 31515 31516 31427 31530 31531
refl 31439
law 31533
subst 31514 31437 31427 31532 31534
subst 31443 31444 31431 31512 31535
spec 15808 31427 15809
subst 31430 31439 31431 31536 31537
subst 31430 31431 31424 31436 31538
* 8356 391
* 6912 26662
= 31541 15806
= 26662 1
* 7297 5
* 8356 17
= 31545 1
+ 372 69
+ 5670 671
= 31548 1
+ 5 69
+ 17 671
= 31551 25
refl 31550
law 31553
subst 31552 69 6310 9499 31554
= 31548 30993
refl 31547
law 31557
subst 31556 372 5 6619 31558
subst 31549 31550 31427 31555 31559
= 30203 30206
spec 6631 17 6632
spec 31561 5 31562
subst 31546 31547 31427 31560 31563
= 26662 6347
refl 391
law 31566
subst 31565 168 7297 7321 31567
subst 31543 31544 31427 31564 31568
refl 31540
law 31570
subst 31542 391 31427 31569 31571
* 1 26662
= 31417 31573
subst 31574 275 8356 8725 31420
subst 31426 31540 31428 31572 31575
subst 31426 31428 31424 31539 31576
subst 31425 31416 31424 31577 31420
* 7297 11428
* 8356 11430
= 31580 1
+ 6310 30968
+ 11428 31582
+ 9487 31062
+ 11430 31584
= 31585 1
+ 3566 31582
+ 5 31587
+ 9482 31584
+ 17 31589
= 31590 25
= 31589 1
+ 6310 31448
+ 9482 31062
+ 9487 31594
= 31595 14528
refl 31593
law 31597
subst 31596 31448 31422 31451 31598
+ 9482 14528
+ 9487 11432
= 31600 31601
+ 2837 8
+ 2837 1
+ 5 31604
= 31603 31605
all 31606
spec 34 3566 4279
spec 31607 6310 31608
spec 31602 30968 31609
subst 31592 31593 31423 31599 31610
refl 31588
law 31612
subst 31591 31587 31423 31611 31613
spec 11434 31582 11439
subst 31586 31588 31424 31614 31615
* 51 11428
* 17 11428
+ 31617 31618
* 51 11430
* 112 11430
+ 31620 31621
= 31622 1
+ 11428 31618
+ 11430 31621
= 31625 11431
= 31621 1
+ 69 31098
* 112 9482
+ 671 31629
= 31630 1
+ 6310 31098
+ 9487 31629
= 31633 14528
= 31629 1
* 6310 112
spec 9490 112 9491
* 671 127
= 31638 6078
refl 31108
law 31640
subst 31639 69 6310 9499 31641
= 1 31638
spec 9506 112 9513
subst 31643 31108 31098 31644 31641
subst 31635 31108 31636 31642 31645
subst 31635 31636 30968 31637 31646
refl 31632
law 31648
subst 31634 31098 30968 31647 31649
+ 1 31629
= 31630 31651
refl 31628
law 31653
subst 31652 69 6310 9499 31654
subst 31631 31632 31582 31650 31655
spec 14555 3566 14556
subst 31627 31628 31582 31656 31657
refl 31624
law 31659
subst 31626 31618 31582 31658 31660
+ 1 31621
= 31622 31662
= 31620 1
+ 372 30774
* 51 9482
+ 5670 31666
= 31667 1
+ 5 30774
+ 17 31666
= 31670 25
spec 56 3566 4279
refl 31669
law 31673
subst 31671 30774 3566 31672 31674
+ 1 31666
= 31667 31676
refl 31665
law 31678
subst 31677 372 5 6619 31679
subst 31668 31669 11428 31675 31680
spec 30133 3566 30134
subst 31664 31665 11428 31681 31682
refl 31619
law 31684
subst 31663 31617 11428 31683 31685
subst 31623 31624 31583 31661 31686
spec 31561 11428 31562
subst 31581 31619 31583 31687 31688
subst 31581 31583 31424 31616 31689
* 7297 2895
* 8356 10736
= 31692 30203
refl 31691
law 31694
subst 31693 2895 11428 15816 31695
* 1 10736
= 31413 31697
refl 31407
law 31699
subst 31698 168 7297 7321 31700
subst 31415 31691 31579 31696 31701
subst 31415 31579 31424 31690 31702
subst 31415 31424 31416 31578 31703
subst 31415 31416 18423 31421 31704
subst 31414 31407 18423 31705 31700
* 27854 1
= 31707 31293
= 1 31410
= 31410 1
* 471 275
* 31711 18423
* 508 252
* 31713 27854
* 1 27854
= 31714 31715
spec 6402 275 6403
refl 31712
law 31718
subst 31716 31711 18423 31717 31719
= 1 31714
* 31713 1
* 508 263
= 31722 31723
spec 6412 275 6413
spec 31724 18423 31725
subst 31721 31712 31408 31726 31719
subst 31710 31712 31242 31720 31727
refl 31408
law 31729
subst 31709 31408 31242 31728 31730
refl 31243
law 31732
subst 31708 31242 31408 31731 31733
subst 31412 18423 31407 31706 31734
* 10736 1
* 26919 31736
* 31413 6343
= 31737 31738
* 26965 59
* 260 5740
= 31740 31741
all 31742
* 12151 59
* 516 70
= 31744 31745
all 31746
all 31747
spec 677 168 4279
spec 31748 471 31749
spec 31743 2895 31750
spec 31739 31276 31751
subst 31406 31409 31243 31735 31752
refl 31297
law 31754
subst 31405 31297 31243 31753 31755
refl 31291
law 31757
subst 31404 31243 31297 31756 31758
subst 31296 31299 31282 31402 31759
+ 31288 1
= 31289 31761
refl 31287
law 31763
subst 31762 31241 31244 4279 31764
subst 31290 31291 31282 31760 31765
+ 31269 1
* 27855 31767
+ 31288 31380
= 31768 31769
* 31258 8
+ 31259 31386
= 31771 31772
all 31773
spec 74 18424 4279
spec 31774 31277 31775
spec 31770 1 31776
subst 31285 31287 31282 31766 31777
mp 31283 31284 31778
intro 31779
mp 31275 31279 31780
intro 31781
mp 31267 4279 31782
intro 31783
gen 31784
mp 31247 31256 31785
intro 31786
dne 31787
mp 31240 4279 31788
intro 31789
gen 31790
mp 31166 31231 31791
intro 31792
dne 31793
mp 31163 4279 31794
intro 31795
gen 31796
mp 247 4279 31797
intro 31798
dne 31799
intro 31800
intro 31801
intro 31802
intro 31803
gen 31804
gen 31805
gen 31806
gen 31807
mp 715 31153 31808
intro 31809
* 4538 69
= 31811 1
* 112 83
* 112 69
* 127 31814
= 31815 1
* 112 6525
* 146 148
= 1 31818
spec 31482 70 31483
refl 673
law 31821
subst 31819 673 31817 31820 31822
= 31815 7612
= 31814 1
* 17 148
= 1 31826
= 31826 1
= 31826 70
refl 6525
law 31830
subst 31829 70 6347 10023 31831
subst 31828 31096 30964 31117 31832
subst 31827 6525 30964 31833 31831
* 17 64
= 31452 1
= 31461 59
refl 6488
law 31838
subst 31837 69 6310 9499 31839
* 6347 5
spec 10017 5 10018
* 70 5
= 31473 6347
refl 31843
law 31845
subst 31844 70 6347 10023 31846
= 1 31473
spec 6392 5 10028
subst 31848 31843 31835 31849 31846
subst 31836 31843 31841 31847 31850
subst 31836 31841 6488 31842 31851
subst 31836 6488 30964 31840 31852
= 31814 615
refl 83
law 31855
subst 31854 59 64 6484 31856
subst 31825 31835 30964 31853 31857
subst 31825 30964 6525 31834 31858
refl 31813
law 31860
subst 31824 83 6525 31859 31861
subst 31816 31817 673 31823 31862
spec 30048 59 30049
subst 31812 31813 673 31863 31864
gen 31865
gen 31866
gen 31867
gen 31868
mp 678 31810 31869
intro 31870
spec 660 1 4279
mp 606 31872 4279
* 17 30625
s 31874
= 543 31875
imp 31876 89
all 31877
imp 31878 89
s 59
* 6 31880
= 31881 664
spec 31877 31880 4279
s 64
* 193 31884
* 1 1
* 1 31886
s 31887
= 31885 31888
subst 4284 5 193 4279 4288
* 6 5
s 31891
* 18656 31892
= 31893 1
+ 31886 31887
+ 31886 31895
+ 31886 31896
+ 1 31897
+ 1 31898
+ 1 31899
+ 51 31900
+ 51 31901
* 193 193
* 193 31903
s 31904
* 6 6
* 6 31906
s 31907
= 1 31908
= 31908 1
+ 31901 51
+ 662 663
+ 662 31912
+ 662 31913
+ 5 31914
+ 5 31915
+ 5 31916
+ 51 31917
+ 31918 51
= 31919 1
+ 31900 51
+ 51 31921
+ 31917 51
+ 51 31923
= 31924 442
= 31923 1
+ 51 31899
+ 1 31927
spec 10874 31899 10876
+ 31899 51
+ 1 31930
+ 31916 51
+ 5 31932
= 31933 8
= 31932 1
+ 51 31898
+ 1 31936
spec 10874 31898 10876
+ 31898 51
+ 1 31939
+ 31915 51
+ 5 31941
= 31942 8
= 31941 1
+ 51 31897
+ 1 31945
spec 10874 31897 10876
+ 31897 51
+ 1 31948
+ 31914 51
+ 5 31950
= 31951 8
= 31950 1
+ 51 31896
+ 31886 31954
+ 662 442
+ 662 1
+ 51 31957
= 31956 31958
+ 30625 8
+ 30625 1
+ 5 31961
= 31960 31962
all 31963
spec 34 31886 4279
spec 31964 51 31965
spec 31959 31896 31966
+ 31896 51
+ 31886 31968
+ 31913 51
+ 662 31970
= 31971 31957
= 31970 1
+ 51 31895
+ 31886 31974
spec 31959 31895 31966
+ 31895 51
+ 31886 31977
+ 31912 51
+ 662 31979
= 31980 31957
= 31979 1
+ 51 31887
+ 31886 31983
spec 31959 31887 31966
+ 31887 51
+ 31886 31986
+ 663 51
+ 662 31988
= 31989 31957
+ 663 1
+ 1 663
= 31991 31992
spec 15 31887 4279
spec 31993 51 31994
refl 31987
law 31996
subst 31990 31986 31983 31995 31997
+ 31912 1
+ 662 31991
= 31999 32000
+ 30625 5
+ 32002 1
= 32003 31960
all 32004
spec 23 31886 4279
spec 32005 31887 32006
spec 32001 51 32007
subst 31982 31987 31984 31998 32008
subst 31982 31984 31974 31985 32009
refl 31978
law 32011
subst 31981 31977 31974 32010 32012
+ 31913 1
+ 662 31999
= 32014 32015
spec 32005 31895 32006
spec 32016 51 32017
subst 31973 31978 31975 32013 32018
subst 31973 31975 31954 31976 32019
refl 31969
law 32021
subst 31972 31968 31954 32020 32022
+ 31914 1
+ 662 32014
= 32024 32025
spec 32005 31896 32006
spec 32026 51 32027
subst 31953 31969 31955 32023 32028
subst 31953 31955 31945 31967 32029
refl 31949
law 32031
subst 31952 31948 31945 32030 32032
+ 31915 1
+ 5 32024
= 32034 32035
spec 22 31897 10886
spec 32036 51 32037
subst 31944 31949 31946 32033 32038
subst 31944 31946 31936 31947 32039
refl 31940
law 32041
subst 31943 31939 31936 32040 32042
+ 31916 1
+ 5 32034
= 32044 32045
spec 22 31898 10886
spec 32046 51 32047
subst 31935 31940 31937 32043 32048
subst 31935 31937 31927 31938 32049
refl 31931
law 32051
subst 31934 31930 31927 32050 32052
+ 31917 1
+ 5 32044
= 32054 32055
spec 22 31899 10886
spec 32056 51 32057
subst 31926 31931 31928 32053 32058
subst 31926 31928 31901 31929 32059
refl 31922
law 32061
subst 31925 31921 31901 32060 32062
+ 31918 1
+ 51 32054
= 32064 32065
spec 8702 31900 8703
spec 32066 51 32067
subst 31920 31922 31902 32063 32068
s 31901
= 1 31919
+ 31901 0
s 32072
+ 31918 0
s 32074
= 32075 193
add0 31901
law 32077
refl 32073
law 32079
subst 32076 32072 31901 32078 32080
addS 31901 0
law 32082
subst 31920 32073 32070 32081 32083
refl 31911
law 32085
subst 32071 31911 32070 32084 32086
= 31908 193
= 31907 1
+ 1 31886
+ 1 32090
+ 51 32091
* 442 32092
+ 5 662
+ 5 32094
+ 51 32095
* 6627 32096
= 32097 1
+ 1 31896
+ 32092 32099
+ 5 31913
+ 32096 32101
= 32102 1
+ 32091 32099
+ 51 32104
+ 32095 32101
+ 51 32106
= 32107 442
= 32106 1
+ 32090 32099
+ 1 32110
+ 32094 32101
+ 5 32112
= 32113 8
= 32112 1
+ 31886 32099
+ 1 32116
+ 662 32101
+ 5 32118
= 32119 8
+ 662 8
+ 5 31957
= 32121 32122
spec 31964 1 31965
spec 32123 31896 32124
refl 32117
law 32126
subst 32120 32116 31898 32125 32127
+ 32094 1
= 32129 32122
spec 22 31886 10886
spec 32130 32099 32131
subst 32115 32117 31899 32128 32132
refl 32111
law 32134
subst 32114 32110 31899 32133 32135
+ 32095 1
+ 5 32129
= 32137 32138
spec 22 32090 10886
spec 32139 32099 32140
subst 32109 32111 31900 32136 32141
refl 32105
law 32143
subst 32108 32104 31900 32142 32144
+ 32096 1
+ 51 32137
= 32146 32147
spec 8702 32091 8703
spec 32148 32099 32149
subst 32103 32105 31901 32145 32150
* 51 32092
* 1 32092
+ 32152 32153
* 51 32096
* 5 32096
+ 32155 32156
= 32157 1
+ 32092 32153
+ 32096 32156
= 32160 32146
= 32156 1
* 1 32091
+ 52 32163
* 5 32095
+ 10058 32165
= 32166 1
+ 1 32163
+ 5 32165
= 32169 8
= 32165 1
* 1 32090
+ 31886 32172
* 5 32094
+ 662 32174
= 32175 31957
* 5 8
+ 662 59
= 32177 32178
spec 73 1 10069
spec 32179 31886 32180
refl 32173
law 32182
subst 32176 32172 31895 32181 32183
spec 32179 32090 32180
subst 32171 32173 31896 32184 32185
refl 32168
law 32187
subst 32170 32163 31896 32186 32188
+ 1 32165
= 32166 32190
refl 32164
law 32192
subst 32191 52 1 10062 32193
subst 32167 32168 32099 32189 32194
spec 10068 32091 10070
subst 32162 32164 32099 32195 32196
refl 32159
law 32198
subst 32161 32153 32099 32197 32199
+ 1 32156
= 32157 32201
= 32155 1
* 51 32091
+ 19009 32204
* 51 32095
+ 19009 32206
= 32207 1
+ 51 32204
+ 51 32206
= 32210 442
= 32206 1
* 51 32090
+ 55 32213
* 51 32094
+ 372 32215
= 32216 1
+ 1 32213
+ 5 32215
= 32219 8
= 32215 1
* 51 31886
+ 55 32222
* 51 662
+ 372 32224
= 32225 1
+ 1 32222
+ 5 32224
= 32228 8
spec 56 31886 4279
refl 32227
law 32231
subst 32229 32222 31886 32230 32232
+ 1 32224
= 32225 32234
refl 32223
law 32236
subst 32235 55 1 24598 32237
subst 32226 32227 32090 32233 32238
spec 24133 1 24134
spec 24132 31886 32240
subst 32221 32223 32090 32239 32241
refl 32218
law 32243
subst 32220 32213 32090 32242 32244
+ 1 32215
= 32216 32246
refl 32214
law 32248
subst 32247 55 1 24598 32249
subst 32217 32218 32091 32245 32250
spec 24132 32090 32240
subst 32212 32214 32091 32251 32252
refl 32209
law 32254
subst 32211 32204 32091 32253 32255
+ 1 32206
= 32207 32257
refl 32205
law 32259
subst 32258 19009 51 4313 32260
subst 32208 32209 32092 32256 32261
spec 30792 32091 30793
subst 32203 32205 32092 32262 32263
refl 32154
law 32265
subst 32202 32152 32092 32264 32266
subst 32158 32159 32100 32200 32267
spec 6630 32092 12738
subst 32098 32154 32100 32268 32269
subst 32098 32100 31901 32151 32270
* 442 31903
* 6627 31906
= 32273 6628
= 31906 1
* 442 442
* 6627 6627
= 32277 1
+ 442 32090
spec 8701 32090 31218
* 1 442
+ 30790 32281
* 51 6627
* 5 6627
+ 32283 32284
= 32285 1
+ 442 32281
+ 6627 32284
= 32288 8699
= 32284 1
+ 52 31886
+ 10058 662
+ 1 662
= 32292 32293
refl 32291
law 32295
subst 32294 52 1 10062 32296
spec 10068 1 10070
subst 32290 32291 32090 32297 32298
refl 32287
law 32300
subst 32289 32281 32090 32299 32301
+ 1 32284
= 32285 32303
= 32283 1
+ 19009 372
= 32306 1
+ 51 55
+ 51 372
= 32309 442
refl 32308
law 32311
subst 32310 55 1 24598 32312
+ 1 372
= 32306 32314
refl 30791
law 32316
subst 32315 19009 51 4313 32317
subst 32307 32308 442 32313 32318
spec 30792 1 30793
subst 32305 30791 442 32319 32320
refl 32282
law 32322
subst 32304 30790 442 32321 32323
subst 32286 32287 32279 32302 32324
spec 6630 442 12738
subst 32278 32282 32279 32325 32326
subst 32278 32279 32092 32280 32327
* 442 193
* 6627 6
= 32330 6628
refl 32329
law 32332
subst 32331 193 442 12770 32333
* 1 6
= 31906 32335
refl 31903
law 32337
subst 32336 193 442 12770 32338
subst 32275 32329 32276 32334 32339
subst 32275 32276 32092 32328 32340
refl 32272
law 32342
subst 32274 31903 32092 32341 32343
* 1 31906
= 31907 32345
refl 31904
law 32347
subst 32346 193 442 12770 32348
subst 32089 32272 32093 32344 32349
subst 32089 32093 31901 32271 32350
refl 31905
law 32352
subst 32088 31904 31901 32351 32353
subst 31910 32070 31911 32087 32354
subst 31910 31911 31902 32069 32355
subst 31909 31905 31902 32356 32353
+ 51 442
+ 51 32090
* 32358 32359
+ 51 6627
+ 51 32094
* 32361 32362
= 32363 1
+ 1 32099
+ 51 32365
+ 32359 32366
+ 5 32101
+ 51 32368
+ 32362 32369
= 32370 1
+ 32090 32366
+ 51 32372
+ 32094 32369
+ 51 32374
= 32375 442
= 32374 1
+ 31886 32366
+ 1 32378
+ 662 32369
+ 5 32380
= 32381 8
= 32380 1
+ 31886 32365
+ 51 32384
+ 662 32368
+ 51 32386
= 32387 442
= 32386 1
spec 32123 32099 32124
subst 32389 32117 31899 32128 32390
refl 32385
law 32392
subst 32388 32384 31899 32391 32393
spec 31959 32365 31966
subst 32383 32385 31927 32394 32395
refl 32379
law 32397
subst 32382 32378 31927 32396 32398
spec 32130 32366 32131
subst 32377 32379 31928 32399 32400
subst 32377 31928 31901 31929 32401
refl 32373
law 32403
subst 32376 32372 31901 32402 32404
+ 32362 1
+ 51 32129
= 32406 32407
spec 8702 32090 8703
spec 32408 32366 32409
subst 32371 32373 31902 32405 32410
* 51 32359
* 442 32359
+ 32412 32413
* 51 32362
* 6627 32362
+ 32415 32416
= 32417 1
+ 32359 32413
+ 32362 32416
= 32420 32406
= 32416 1
+ 1 31895
+ 32359 32423
+ 5 31912
+ 32362 32425
= 32426 1
+ 32090 32423
+ 51 32428
+ 32094 32425
+ 51 32430
= 32431 442
= 32430 1
+ 31886 32423
+ 1 32434
+ 662 32425
+ 5 32436
= 32437 8
spec 32123 31895 32124
refl 32435
law 32440
subst 32438 32434 32099 32439 32441
spec 32130 32423 32131
subst 32433 32435 32365 32442 32443
refl 32429
law 32445
subst 32432 32428 32365 32444 32446
spec 32408 32423 32409
subst 32427 32429 32366 32447 32448
* 1 32359
+ 32412 32450
* 5 32362
+ 32415 32452
= 32453 1
+ 32359 32450
+ 32362 32452
= 32456 32406
= 32452 1
+ 52 32172
+ 10058 32174
= 32460 1
+ 1 32172
+ 5 32174
= 32463 8
refl 32462
law 32465
subst 32464 32172 31895 32181 32466
+ 1 32174
= 32460 32468
refl 32459
law 32470
subst 32469 52 1 10062 32471
subst 32461 32462 32423 32467 32472
spec 10068 32090 10070
subst 32458 32459 32423 32473 32474
refl 32455
law 32476
subst 32457 32450 32423 32475 32477
+ 1 32452
= 32453 32479
= 32415 1
+ 19009 32213
+ 19009 32215
= 32483 1
+ 51 32213
+ 51 32215
= 32486 442
refl 32485
law 32488
subst 32487 32213 32090 32242 32489
= 32483 32246
refl 32482
law 32492
subst 32491 19009 51 4313 32493
subst 32484 32485 32359 32490 32494
spec 30792 32090 30793
subst 32481 32482 32359 32495 32496
refl 32451
law 32498
subst 32480 32412 32359 32497 32499
subst 32454 32455 32424 32478 32500
spec 6630 32359 12738
subst 32422 32451 32424 32501 32502
subst 32422 32424 32366 32449 32503
refl 32419
law 32505
subst 32421 32413 32366 32504 32506
+ 1 32416
= 32417 32508
refl 32414
law 32510
subst 32509 32412 32359 32497 32511
subst 32418 32419 32367 32507 32512
* 32361 1
+ 55 6628
= 32514 32515
spec 6631 442 6632
spec 32516 32359 32517
subst 32364 32414 32367 32513 32518
subst 32364 32367 31902 32411 32519
* 193 1
s 32521
* 32358 32522
* 32361 31892
= 32524 32514
= 31892 1
+ 32090 51
+ 32094 51
= 32528 1
+ 51 31886
+ 1 32530
spec 10874 31886 10876
+ 31886 51
+ 1 32533
+ 662 51
+ 5 32535
= 32536 8
= 31957 32293
spec 15 31886 4279
spec 32538 51 32539
refl 32534
law 32541
subst 32537 32533 32530 32540 32542
spec 32130 51 32131
subst 32529 32534 32531 32543 32544
subst 32529 32531 32359 32532 32545
s 32090
= 1 32528
+ 32090 0
s 32549
+ 32094 0
s 32551
= 32552 193
add0 32090
law 32554
refl 32550
law 32556
subst 32553 32549 32090 32555 32557
addS 32090 0
law 32559
subst 32529 32550 32547 32558 32560
refl 32527
law 32562
subst 32548 32527 32547 32561 32563
= 31892 193
= 31891 1
* 442 1
* 6627 5
= 32568 1
+ 55 31886
+ 372 662
= 32571 32293
refl 32570
law 32573
subst 32572 55 1 24598 32574
spec 6630 1 12738
subst 32569 32570 32090 32575 32576
= 31891 64
refl 32521
law 32579
subst 32578 193 442 12770 32580
subst 32566 32567 32090 32577 32581
refl 32522
law 32583
subst 32565 32521 32090 32582 32584
subst 32526 32547 32527 32564 32585
subst 32526 32527 32359 32546 32586
refl 32523
law 32588
subst 32525 32522 32359 32587 32589
* 1 31892
= 31893 32591
s 193
= 18656 1
+ 442 51
+ 6627 51
= 32596 1
+ 51 12708
+ 51 12712
= 32599 442
refl 32598
law 32601
subst 32600 12708 442 12744 32602
spec 8701 51 31218
subst 32597 32598 32358 32603 32604
s 442
= 1 32596
+ 442 0
s 32608
+ 6627 0
s 32610
= 32611 193
add0 442
law 32613
refl 32609
law 32615
subst 32612 32608 442 32614 32616
addS 442 0
law 32618
subst 32597 32609 32606 32617 32619
refl 32595
law 32621
subst 32607 32595 32606 32620 32622
= 18656 193
refl 32593
law 32625
subst 32624 193 442 12770 32626
subst 32594 32606 32595 32623 32627
subst 32594 32595 32358 32605 32628
* 32593 32522
refl 32630
law 32631
subst 32592 32593 32358 32629 32632
subst 31894 32523 32360 32590 32633
subst 31894 32360 31902 32520 32634
subst 31894 31902 31905 32357 32635
subst 31889 193 5 31890 32636
mp 31882 31883 32637
intro 32638
mp 31879 4279 32639
intro 32640
gen 32641
mp 196 31873 32642
intro 32643
dne 32644
intro 32645
gen 32646
mp 670 31871 32647
intro 32648
spec 15853 1 15854
mp 606 32650 4279
mp 5698 32651 20879
intro 32652
mp 192 20891 32653
intro 32654
gen 32655
mp 661 32649 32656
intro 32657
imp 21463 645
imp 606 32659
all 32660
imp 32661 649
imp 32662 89
imp 32663 89
imp 606 32664
imp 32665 89
imp 32666 89
all 32667
imp 32668 89
imp 657 32669
all 32670
imp 20818 645
imp 606 32672
all 32673
imp 32674 200
imp 32675 89
imp 32676 89
imp 606 32677
imp 32678 89
imp 32679 89
all 32680
imp 32681 89
ind 657
= 59 168
imp 32684 89
all 32685
imp 32686 89
imp 20818 32687
imp 606 32688
all 32689
imp 102 89
imp 32690 32691
imp 32692 89
imp 32693 89
imp 446 32694
imp 32695 89
spec 32680 193 4279
mp 446 4279 31168
= 442 0
imp 32699 89
all 32700
imp 32701 89
spec 181 0 4279
imp 108 606
imp 602 32704
all 32705
spec 125 51 4279
spec 32706 1 32707
spec 32705 0 32708
mp 606 32709 4279
mp 20818 32710 4279
mp 32702 32703 32711
intro 32712
dne 32713
intro 32714
intro 32715
gen 32716
mp 32690 4279 32717
mp 102 32718 28215
intro 32719
mp 32693 32698 32720
intro 32721
mp 32696 32697 32722
intro 32723
mp 32682 32683 32724
= 8 252
imp 32726 89
all 32727
imp 32728 89
imp 32729 645
imp 606 32730
all 32731
imp 858 89
imp 32732 32733
imp 32734 89
imp 32735 89
imp 606 32736
imp 32737 89
imp 32738 89
all 32739
imp 32740 89
* 5 168
= 442 32742
imp 32743 89
all 32744
imp 32745 89
= 59 10711
imp 32747 89
all 32748
imp 32749 89
imp 21463 32750
imp 606 32751
all 32752
= 113 32742
imp 32754 89
all 32755
imp 32756 89
imp 32757 89
imp 32753 32758
imp 32759 89
imp 32760 89
imp 32746 32761
imp 32762 89
spec 32739 32335 4279
= 442 168
imp 32765 89
all 32766
imp 32767 89
spec 613 1 4279
spec 612 6 32769
mp 606 32770 4279
spec 446 5 4279
mp 32768 32771 32772
mp 32746 4279 32773
= 1 168
imp 32775 89
= 70 112
imp 32777 89
all 32778
imp 32779 89
= 70 148
imp 32781 89
all 32782
imp 32783 89
imp 32780 32784
spec 626 1 4279
spec 625 5 32786
spec 32785 168 32787
imp 686 730
imp 606 32789
spec 32790 1 4279
mp 606 32791 4279
spec 628 17 30507
spec 209 168 30505
mp 21463 32794 4279
mp 32776 32795 4279
mp 292 32793 32796
mp 641 32792 32797
mp 645 32788 32798
mp 32750 4279 32799
intro 32800
= 64 32742
spec 32748 5 4279
= 6347 10711
subst 4291 1 168 4279 4311
= 280 15611
spec 66 168 4279
spec 32806 5 32807
subst 32804 168 1 32805 32808
mp 32802 32803 32809
intro 32810
mp 32750 4279 32811
intro 32812
mp 32776 32801 32813
intro 32814
dne 32815
intro 32816
intro 32817
gen 32818
mp 32753 4279 32819
= 8 32742
imp 32821 89
all 32822
imp 32823 89
spec 27405 1 27406
spec 28374 32335 32825
mp 121 32826 4279
spec 636 1 4279
spec 635 6 32828
mp 32768 32829 32772
mp 32824 32827 32830
mp 32757 32820 32831
intro 32832
mp 32760 32774 32833
intro 32834
mp 32763 32764 32835
intro 32836
intro 32837
mp 121 4279 4279
intro 32839
intro 32840
mp 650 4279 32841
intro 32842
dne 32843
mp 121 32838 32844
intro 32845
mp 648 4279 4279
intro 32847
intro 32848
mp 650 4279 32849
intro 32850
dne 32851
mp 648 32846 32852
intro 32853
mp 651 4279 4279
intro 32855
intro 32856
mp 653 4279 32857
intro 32858
dne 32859
mp 651 32854 32860
intro 32861
mp 653 4279 27573
intro 32863
dne 32864
mp 606 32862 32865
intro 32866
mp 654 32867 4279
mp 32741 4279 32868
intro 32869
gen 32870
mp 656 4279 32871
intro 32872
dne 32873
intro 32874
gen 32875
mp 32671 32725 32876
gen 32877
mp 659 32658 32878
intro 32879
+ 10775 1
= 32881 69
imp 32882 89
all 32883
imp 32884 89
= 25 10775
imp 32886 89
all 32887
imp 32888 89
= 113 10777
imp 32890 89
all 32891
imp 32892 89
+ 10777 1
= 32894 5
imp 32895 89
all 32896
imp 32897 89
imp 32898 121
imp 32893 32899
spec 28375 10058 28376
spec 32900 59 32901
= 5 10058
imp 6945 121
spec 110 5 4279
spec 32904 10058 32905
= 1 10775
refl 10058
law 32908
subst 32907 10058 5 11459 32909
mp 32903 32906 32910
mp 32889 32902 32911
= 32894 148
imp 32913 89
all 32914
imp 32915 89
imp 606 32916
imp 21687 32917
= 147 9507
imp 32919 89
all 32920
imp 32921 89
imp 108 32922
imp 21743 32923
all 32924
+ 9541 1
= 32926 148
imp 32927 89
all 32928
imp 32929 89
imp 108 32930
imp 2619 32931
all 32932
all 32933
spec 157 5 4279
spec 32934 5 32935
spec 32925 51 32936
spec 32918 1 32937
mp 22031 32938 27602
mp 606 32939 4279
mp 32885 32912 32940
intro 32941
gen 32942
gen 32943
mp 637 32880 32944
intro 32945
+ 3021 1
= 32947 12712
imp 32948 89
all 32949
imp 32950 89
= 22999 18
imp 32952 89
all 32953
imp 32954 89
imp 32955 19441
all 32956
spec 166 5 4279
spec 32957 1 32958
spec 164 51 32959
= 169 12712
imp 32961 89
all 32962
imp 32963 89
= 32947 168
imp 32965 89
all 32966
imp 32967 89
= 2913 275
imp 32969 89
all 32970
imp 32971 89
= 2913 5
imp 32973 89
all 32974
imp 32975 89
imp 12335 32976
imp 32972 32977
= 15746 17
imp 32979 89
all 32980
imp 32981 89
imp 108 15750
imp 32982 32983
all 32984
spec 125 12712 4279
spec 32985 6 32986
spec 32978 12708 32987
= 12712 6
imp 31200 32976
spec 110 12712 4279
spec 32990 6 32991
refl 6
law 32993
subst 32775 6 6627 31211 32994
subst 31200 6627 6 32995 31198
mp 32989 32992 32996
mp 32968 32988 32997
= 7 12712
imp 32999 89
all 33000
imp 33001 89
= 414 168
imp 33003 89
all 33004
imp 33005 89
imp 186 12335
imp 33006 33007
spec 12348 193 12349
spec 33008 12708 33009
mp 173 33010 4279
= 193 12708
imp 12751 186
spec 110 193 4279
spec 33013 12708 33014
mp 33012 33015 13068
mp 33002 33011 33016
mp 32964 32998 33017
mp 32951 32960 33018
intro 33019
gen 33020
gen 33021
mp 630 32946 33022
intro 33023
= 7612 671
imp 33025 89
all 33026
imp 33027 89
* 112 64
= 33029 69
spec 33026 64 4279
= 9521 1
* 615 5
= 9540 6347
refl 33033
law 33035
subst 33034 615 17 4279 33036
= 1 9540
spec 23978 1 23979
spec 9510 5 33039
subst 33038 33033 33029 33040 33036
subst 33032 33033 69 33037 33041
mp 33030 33031 33042
intro 33043
mp 33028 4279 33044
intro 33045
gen 33046
mp 618 4279 33047
intro 33048
dne 33049
intro 33050
gen 33051
gen 33052
gen 33053
mp 627 33024 33054
intro 33055
+ 19009 1
= 33057 69
imp 33058 89
all 33059
imp 33060 89
= 442 19009
imp 33062 89
all 33063
imp 33064 89
= 33057 5
imp 33066 89
all 33067
imp 33068 89
imp 33069 606
imp 33065 33070
spec 32706 19009 32707
spec 33071 59 33072
= 51 19009
= 51 1
imp 33075 606
spec 110 51 4279
spec 33076 19009 33077
= 1 19009
refl 19009
law 33080
subst 33079 19009 51 4313 33081
mp 33074 33078 33082
mp 33065 33073 33083
= 33057 148
imp 33085 89
all 33086
imp 33087 89
imp 606 33088
imp 792 33089
= 5671 9507
imp 33091 89
all 33092
imp 33093 89
imp 108 33094
imp 682 33095
all 33096
spec 5687 5 5688
spec 33097 51 33098
spec 33090 1 33099
mp 602 33100 4279
mp 606 33101 4279
mp 33061 33084 33102
intro 33103
intro 33104
gen 33105
gen 33106
mp 614 33056 33107
intro 33108
= 51 402
imp 33110 89
all 33111
imp 33112 89
imp 33113 89
imp 400 33114
imp 33115 89
imp 18980 33116
imp 390 33117
all 33118
all 33119
imp 33120 18999
imp 33121 89
imp 33122 89
imp 18973 33123
imp 33124 89
imp 33125 89
all 33126
imp 33127 89
spec 596 51 4279
= 393 19042
imp 33130 89
all 33131
imp 33132 89
+ 19047 391
= 51 33134
imp 33135 89
all 33136
imp 33137 89
imp 33138 89
imp 33133 33139
imp 33140 89
imp 19038 33141
imp 390 33142
all 33143
all 33144
imp 33145 19060
imp 33146 89
imp 33147 89
imp 19023 33148
imp 33149 89
spec 33126 51 4279
mp 33145 4279 19161
mp 19023 33152 19133
intro 33153
mp 33147 19134 33154
intro 33155
mp 33150 33151 33156
intro 33157
mp 33128 33129 33158
intro 33159
mp 598 33109 33160
intro 33161
imp 204 89
spec 250 1 4279
spec 249 5 33164
mp 33163 33165 4279
mp 186 4279 33166
intro 33167
dne 33168
intro 33169
gen 33170
gen 33171
mp 586 33162 33172
intro 33173
imp 3448 11862
imp 33175 89
imp 33176 89
imp 386 33177
imp 33178 89
imp 33179 89
all 33180
imp 33181 89
imp 33182 89
all 33183
imp 33184 89
imp 3475 104
imp 33185 33186
all 33187
all 33188
imp 581 33189
all 33190
imp 438 104
imp 1686 33192
all 33193
all 33194
ind 581
subst 6945 51 1 26497 4286
intro 33197
intro 33198
gen 33199
gen 33200
mp 33195 33196 33201
= 17 280
imp 33203 89
imp 1156 33204
imp 33205 89
imp 33206 89
all 33207
= 5 263
imp 33209 89
imp 8766 33210
imp 33211 89
imp 33212 89
all 33213
imp 33214 89
imp 12642 33215
spec 552 17 4279
spec 33216 5 33217
mp 33185 33218 4279
= 17 263
imp 33220 89
imp 8766 33221
imp 33222 89
imp 33223 89
all 33224
= 5 22371
imp 33226 89
imp 4534 33227
imp 33228 89
imp 33229 89
all 33230
imp 33231 89
imp 12655 33232
spec 552 112 4279
spec 33233 5 33234
mp 3913 33235 4279
= 12151 1
mp 33220 4279 4279
intro 33238
intro 33239
mp 33222 4279 33240
intro 33241
dne 33242
subst 6679 17 263 33243 6855
= 12151 22371
imp 4534 6945
imp 1794 33246
imp 15497 104
imp 1382 33248
all 33249
spec 33250 5 4279
spec 33247 1 33251
= 112 260
imp 33253 89
imp 1818 33254
intro 19750
intro 33256
mp 33255 4279 33257
intro 33258
dne 33259
mp 1818 33252 33260
mp 8766 4279 4279
intro 33262
intro 33263
mp 33222 4279 33264
intro 33265
dne 33266
mp 8766 33261 33267
refl 260
law 33269
subst 33245 5 1 33268 33270
subst 33237 263 17 33244 33271
mp 33253 4279 4279
intro 33273
intro 33274
mp 33255 4279 33275
intro 33276
dne 33277
subst 12043 260 17 33272 33278
mp 12042 4279 33279
intro 33280
gen 33281
mp 33225 33236 33282
intro 33283
dne 33284
mp 37 4279 33285
intro 33286
gen 33287
mp 33208 33219 33288
intro 33289
dne 33290
intro 33291
intro 33292
gen 33293
gen 33294
intro 33295
gen 33296
mp 33191 33202 33297
mp 582 33174 33298
intro 33299
imp 33208 89
= 112 263
imp 33302 89
imp 8766 33303
imp 33304 89
imp 33305 89
all 33306
imp 33307 89
= 127 22371
imp 33309 89
imp 4534 33310
imp 33311 89
imp 33312 89
all 33313
imp 33314 89
spec 33313 1 4279
= 471 402
imp 33317 89
all 33318
imp 33319 89
imp 33320 89
imp 400 33321
imp 33322 89
imp 12203 33323
imp 1126 33324
all 33325
all 33326
imp 33327 12227
imp 33328 89
imp 33329 89
imp 12196 33330
imp 33331 89
imp 33332 89
all 33333
imp 33334 89
spec 8764 17 4279
= 393 12252
imp 33337 89
all 33338
imp 33339 89
+ 12257 391
= 254 33341
imp 33342 89
all 33343
imp 33344 89
imp 33345 89
imp 33340 33346
imp 33347 89
imp 969 33348
imp 512 33349
all 33350
all 33351
imp 33352 12166
imp 33353 89
imp 33354 89
imp 12250 33355
imp 33356 89
spec 33333 5 4279
= 26761 12292
imp 33359 89
all 33360
imp 33361 89
+ 12297 2895
= 471 33363
imp 33364 89
all 33365
imp 33366 89
imp 33367 89
imp 33362 33368
imp 33369 89
imp 12289 33370
imp 11171 33371
= 393 12309
imp 33373 89
all 33374
imp 33375 89
+ 12314 391
= 508 33377
imp 33378 89
all 33379
imp 33380 89
imp 33381 89
imp 33376 33382
imp 33383 89
imp 825 33384
imp 3286 33385
all 33386
spec 33387 5 4279
spec 33372 1 33388
mp 3445 33389 12354
mp 969 33390 4279
intro 33391
intro 33392
gen 33393
gen 33394
mp 33352 4279 33395
mp 12165 33396 4279
intro 33397
mp 33354 12276 33398
intro 33399
mp 33357 33358 33400
intro 33401
mp 33335 33336 33402
intro 33403
mp 8766 4279 33404
+ 517 1
= 33406 12372
imp 33407 89
all 33408
imp 33409 89
+ 12377 516
= 112 33411
imp 33412 89
all 33413
imp 33414 89
imp 33415 89
imp 33410 33416
imp 33417 89
spec 12426 263 12495
mp 12397 33419 4279
+ 1131 1
= 33421 12399
imp 33422 89
all 33423
imp 33424 89
+ 12404 1130
= 127 33426
imp 33427 89
all 33428
imp 33429 89
imp 33430 89
imp 33425 33431
imp 33432 89
imp 12520 33433
imp 12505 33434
imp 3445 33349
all 33436
spec 33437 127 4279
spec 33435 1 33438
mp 12501 33439 12539
mp 12165 33440 4279
mp 33418 33420 33441
mp 33302 33405 33442
intro 33443
mp 33305 33316 33444
intro 33445
mp 33315 4279 33446
intro 33447
gen 33448
mp 12167 12181 33449
intro 33450
dne 33451
intro 33452
mp 497 4279 12556
intro 33454
dne 33455
mp 495 33453 33456
intro 33457
mp 479 4279 4279
intro 33459
intro 33460
mp 497 4279 33461
intro 33462
dne 33463
mp 479 33458 33464
intro 33465
mp 498 4279 4279
intro 33467
intro 33468
mp 500 4279 33469
intro 33470
dne 33471
mp 498 33466 33472
intro 33473
mp 500 4279 12580
intro 33475
dne 33476
mp 386 33474 33477
intro 33478
mp 501 33479 4279
mp 33308 4279 33480
intro 33481
gen 33482
mp 503 4279 33483
intro 33484
dne 33485
mp 33301 4279 33486
intro 33487
gen 33488
mp 506 4279 33489
intro 33490
dne 33491
intro 33492
gen 33493
gen 33494
mp 553 33300 33495
intro 33496
imp 330 89
all 33498
+ 769 5
= 33500 17
imp 33501 89
all 33502
imp 33503 89
imp 33504 89
imp 354 33505
imp 33506 89
imp 33507 89
all 33508
imp 33509 89
spec 458 12771 4279
spec 33510 17 33511
imp 362 89
all 33513
imp 33514 89
spec 33513 1 4279
= 33500 254
imp 33517 89
all 33518
imp 33519 89
imp 33520 89
imp 354 33521
imp 33522 89
imp 33523 362
* 695 1
+ 33525 5
= 33526 471
imp 33527 89
all 33528
imp 33529 89
imp 33530 89
imp 18137 33531
imp 33532 89
imp 33533 18146
all 33534
= 323 508
imp 33536 89
all 33537
imp 33538 89
imp 33539 89
imp 312 33540
imp 33541 89
= 508 314
imp 33543 89
all 33544
imp 33545 89
imp 33546 89
imp 312 33547
imp 33548 89
imp 33542 33549
all 33550
all 33551
spec 463 112 4279
spec 33552 17 33553
spec 33535 5 33554
spec 33524 1 33555
mp 330 33556 4279
mp 321 33516 33557
intro 33558
mp 33515 4279 33559
intro 33560
gen 33561
mp 33499 33512 33562
intro 33563
dne 33564
gen 33565
gen 33566
gen 33567
mp 470 33497 33568
intro 33569
mp 312 4279 4279
intro 33571
intro 33572
mp 329 4279 33573
intro 33574
dne 33575
mp 312 4279 33576
mp 327 4279 4279
intro 33578
intro 33579
mp 329 4279 33580
intro 33581
dne 33582
spec 345 1 4279
+ 28321 17
= 33585 42
= 769 342
spec 66 308 4279
spec 33587 1 33588
refl 323
law 33590
subst 33586 322 313 33589 33591
= 1 33585
subst 33593 323 127 4279 33591
subst 14328 323 314 33592 33594
mp 315 33584 33595
intro 33596
mp 347 4279 33597
intro 33598
gen 33599
mp 326 33583 33600
intro 33601
dne 33602
mp 318 33577 33603
intro 33604
intro 33605
gen 33606
gen 33607
gen 33608
gen 33609
mp 464 33570 33610
intro 33611
= 293 168
imp 33613 89
all 33614
imp 33615 89
imp 33616 89
imp 292 33617
imp 33618 89
imp 33619 89
all 33620
imp 33621 89
imp 457 33622
all 33623
= 7 168
imp 33625 89
all 33626
imp 33627 89
+ 543 5
= 33629 0
imp 33630 89
all 33631
imp 33632 89
imp 33633 89
imp 33628 33634
imp 33635 89
imp 33636 89
all 33637
imp 33638 89
ind 457
+ 58 0
= 33641 0
imp 33642 89
all 33643
imp 33644 89
imp 33645 89
imp 446 33646
imp 33647 89
spec 33637 0 4279
* 193 0
+ 33650 0
= 33651 0
spec 33643 0 4279
* 6 0
+ 33654 0
= 33655 1
mul0 193
law 33657
add0 33650
law 33659
subst 33656 33650 0 33658 33660
mp 33652 33653 33661
intro 33662
mp 33645 32698 33663
intro 33664
mp 33648 33649 33665
intro 33666
mp 33639 33640 33667
+ 263 5
= 33669 275
imp 33670 89
all 33671
imp 33672 89
imp 33673 89
imp 13765 33674
imp 33675 89
imp 33676 89
all 33677
imp 33678 89
mp 451 4279 4279
intro 33680
intro 33681
mp 453 4279 33682
intro 33683
dne 33684
+ 22371 5
= 33686 252
imp 33687 89
all 33688
imp 33689 89
imp 33690 89
imp 3934 33691
imp 33692 89
imp 33693 89
all 33694
imp 33695 89
= 6 275
imp 33697 89
= 18363 252
imp 33699 89
all 33700
imp 33701 89
+ 263 168
= 33703 275
imp 33704 89
all 33705
imp 33706 89
imp 33707 89
imp 33702 33708
imp 33709 89
spec 33694 6 4279
imp 31197 89
imp 33712 21458
imp 12335 33713
spec 210 6 4279
spec 33714 275 33715
mp 27608 33716 4279
mp 33698 33717 4279
mp 33702 4279 33718
+ 280 6
= 33720 168
spec 33705 1 4279
+ 260 168
= 33723 1
s 293
+ 260 17
s 33726
= 33727 193
refl 33725
law 33729
subst 33728 293 17 4279 33730
addS 280 5
law 33732
subst 33724 33725 168 33731 33733
mp 33721 33722 33734
intro 33735
mp 33707 33719 33736
intro 33737
mp 33710 33711 33738
intro 33739
mp 33696 4279 33740
intro 33741
+ 263 0
= 33743 275
imp 33744 89
all 33745
imp 33746 89
imp 33747 89
imp 26522 33748
imp 33749 89
spec 33694 0 4279
spec 446 112 4279
mp 26522 4279 33752
* 275 193
+ 33754 0
= 33755 168
spec 33745 193 4279
* 252 6
+ 33758 0
= 33759 1
+ 280 275
+ 260 252
= 33762 1
+ 64 1
+ 64 168
= 33764 33765
subst 32775 6 275 4279 32994
subst 15777 275 6 33767 15779
+ 58 6
refl 33769
law 33770
subst 33766 6 275 33768 33771
subst 33763 33720 168 33734 33772
mulS 275 1
law 33774
add0 33754
law 33776
subst 33760 33754 33761 33775 33777
subst 33760 33761 168 33773 33778
mp 33756 33757 33779
intro 33780
mp 33747 33753 33781
intro 33782
mp 33750 33751 33783
intro 33784
mp 33696 4279 33785
intro 33786
mp 33698 33742 33787
intro 33788
dne 33789
mp 33696 4279 33790
intro 33791
gen 33792
mp 450 33685 33793
intro 33794
dne 33795
intro 33796
mp 292 4279 4279
intro 33798
intro 33799
mp 453 4279 33800
intro 33801
dne 33802
mp 292 33797 33803
mp 33679 4279 33804
intro 33805
gen 33806
mp 456 4279 33807
intro 33808
dne 33809
intro 33810
gen 33811
mp 33624 33668 33812
gen 33813
mp 459 33612 33814
intro 33815
imp 97 446
spec 175 0 4279
spec 33817 1 33818
mp 97 33819 20845
gen 33820
mp 447 33816 33821
intro 33822
mp 428 4279 19377
intro 33824
dne 33825
mp 426 19374 33826
intro 33827
mp 413 4279 4279
intro 33829
intro 33830
mp 428 4279 33831
intro 33832
dne 33833
mp 413 33828 33834
intro 33835
mp 429 4279 4279
intro 33837
intro 33838
mp 431 4279 33839
intro 33840
dne 33841
mp 429 33836 33842
intro 33843
mp 431 4279 12580
intro 33845
dne 33846
mp 386 33844 33847
intro 33848
mp 432 33849 4279
mp 19306 4279 33850
intro 33851
gen 33852
mp 434 4279 33853
intro 33854
dne 33855
mp 19305 4279 33856
intro 33857
gen 33858
mp 437 4279 33859
intro 33860
dne 33861
intro 33862
gen 33863
mp 441 33823 33864
intro 33865
+ 769 17
= 33867 254
imp 33868 89
all 33869
imp 33870 89
imp 33871 89
imp 341 33872
imp 33873 89
+ 28463 112
= 33875 471
imp 33876 89
all 33877
imp 33878 89
imp 33879 89
imp 28302 33880
imp 33881 89
= 7 27681
imp 33883 89
all 33884
imp 33885 89
+ 28463 5
= 33887 471
imp 33888 89
all 33889
imp 33890 89
imp 33891 89
imp 33886 33892
imp 33893 89
imp 33894 6945
imp 33882 33895
+ 28475 17
= 33897 508
imp 33898 89
all 33899
imp 33900 89
imp 33901 89
imp 27720 33902
imp 33903 89
= 7 27716
imp 33905 89
all 33906
imp 33907 89
+ 28475 5
= 33909 508
imp 33910 89
all 33911
imp 33912 89
imp 33913 89
imp 33908 33914
imp 33915 89
imp 33916 104
imp 33904 33917
all 33918
= 281 912
imp 33920 89
all 33921
imp 33922 89
imp 33923 89
imp 279 33924
imp 33925 89
= 293 912
imp 33927 89
all 33928
imp 33929 89
imp 33930 89
imp 292 33931
imp 33932 89
imp 33933 104
imp 33926 33934
all 33935
all 33936
spec 305 127 4279
spec 33937 307 33938
spec 33919 5 33939
spec 33896 1 33940
+ 27686 5
= 471 33942
imp 33943 89
all 33944
imp 33945 89
imp 33946 89
imp 33886 33947
imp 33948 89
imp 33949 33894
+ 28497 5
= 33951 508
imp 33952 89
all 33953
imp 33954 89
imp 33955 89
imp 816 33956
imp 33957 89
imp 825 33958
all 33959
= 912 314
imp 33961 89
all 33962
imp 33963 89
imp 33964 89
imp 312 33965
imp 33966 89
= 323 912
imp 33968 89
all 33969
imp 33970 89
imp 33971 89
imp 312 33972
imp 33973 89
imp 33967 33974
all 33975
all 33976
spec 334 127 4279
spec 33977 112 33978
spec 33960 17 33979
spec 33950 5 33980
mp 350 33981 4279
mp 33874 33941 33982
spec 33950 1 33980
mp 362 33984 4279
mp 33523 33983 33985
intro 33986
intro 33987
gen 33988
gen 33989
gen 33990
gen 33991
gen 33992
mp 369 33866 33993
intro 33994
mp 320 4279 33573
intro 33996
dne 33997
mp 312 4279 33998
spec 33869 1 4279
= 33585 1
subst 34001 314 127 28245 33592
mp 324 34000 34002
intro 34003
mp 33871 4279 34004
intro 34005
gen 34006
mp 317 28238 34007
intro 34008
dne 34009
mp 327 33999 34010
intro 34011
intro 34012
gen 34013
gen 34014
gen 34015
gen 34016
mp 335 33995 34017
intro 34018
imp 265 89
all 34020
= 261 33726
= 8360 7299
imp 34023 25906
spec 26367 17 26368
spec 34024 260 34025
+ 12151 127
= 34027 1
+ 22371 112
+ 12151 112
= 34029 34030
imp 641 6945
imp 121 34032
spec 214 5 4279
spec 34033 1 34034
= 414 255
imp 34036 89
all 34037
imp 34038 89
+ 516 112
= 34040 471
+ 22371 127
= 34042 471
imp 34043 204
imp 34041 34044
imp 21242 34045
+ 1130 127
= 34047 508
+ 23267 254
= 34049 508
imp 34050 204
imp 34048 34051
imp 21342 34052
all 34053
= 3188 1232
imp 34055 89
all 34056
imp 34057 89
+ 1636 254
= 34059 912
+ 23021 17
= 34061 912
imp 34062 204
imp 34060 34063
imp 34058 34064
all 34065
all 34066
+ 1233 112
= 34068 945
* 1232 1
+ 34070 17
= 34071 945
imp 34072 204
imp 34069 34073
imp 21632 34074
all 34075
all 34076
all 34077
= 261 1046
= 264 1046
imp 34080 204
imp 34079 34081
imp 259 34082
all 34083
all 34084
all 34085
all 34086
spec 273 254 4279
spec 34087 127 34088
spec 34078 17 34089
spec 34067 112 34090
spec 34054 1 34091
spec 34046 5 34092
mp 34039 34093 4279
mp 265 34094 4279
mp 262 34095 4279
mp 108 34035 34096
= 34027 471
= 34029 471
imp 34099 641
imp 34098 34100
imp 10991 34101
+ 1130 254
= 34103 508
+ 23267 127
= 34105 508
imp 34106 204
imp 34104 34107
imp 11076 34108
all 34109
+ 1636 471
= 34111 912
imp 34112 34063
imp 21530 34113
all 34114
all 34115
spec 34078 112 34089
spec 34116 17 34117
spec 34110 5 34118
spec 34102 1 34119
mp 259 34120 4279
mp 262 34121 4279
mp 265 34122 4279
mp 204 34097 34123
subst 4284 5 1 34124 4288
subst 4291 1 5 34125 4311
refl 33726
law 34127
subst 34031 5 1 34126 34128
= 1 34040
refl 264
law 34131
subst 34130 264 254 4279 34132
subst 4662 264 33726 34129 34133
subst 34028 254 33726 34134 4279
mp 34022 34026 34135
mp 12042 4279 34136
intro 34137
gen 34138
mp 34021 4279 34139
intro 34140
dne 34141
mp 37 4279 34142
intro 34143
gen 34144
mp 284 4279 34145
intro 34146
dne 34147
intro 34148
mp 297 4279 4279
intro 34150
intro 34151
mp 299 4279 34152
intro 34153
dne 34154
mp 297 34149 34155
intro 34156
mp 299 4279 33800
intro 34158
dne 34159
mp 292 34157 34160
intro 34161
mp 300 34162 4279
intro 34163
mp 285 4279 4279
intro 34165
intro 34166
mp 287 4279 34167
intro 34168
dne 34169
mp 285 34164 34170
intro 34171
mp 279 4279 4279
intro 34173
intro 34174
mp 287 4279 34175
intro 34176
dne 34177
mp 279 34172 34178
intro 34179
mp 288 34180 4279
intro 34181
intro 34182
gen 34183
gen 34184
gen 34185
gen 34186
mp 306 34019 34187
intro 34188
s 34027
+ 34190 1
= 34191 34027
imp 34192 89
all 34193
imp 34194 89
spec 181 261 4279
+ 34040 1
= 34197 34027
imp 34198 89
all 34199
imp 34200 89
= 34191 34040
imp 34202 89
all 34203
imp 34204 89
+ 12506 254
s 34206
+ 34207 1
+ 8939 127
= 34208 34209
imp 34210 89
all 34211
imp 34212 89
+ 34209 1
= 34214 5
imp 34215 89
all 34216
imp 34217 89
= 34208 5
imp 34219 89
all 34220
imp 34221 89
imp 34218 34222
imp 34213 34223
* 1032 127
+ 34225 471
s 34226
+ 34227 1
= 34228 17
imp 34229 89
all 34230
imp 34231 89
= 34228 5
imp 34233 89
all 34234
imp 34235 89
imp 108 34236
imp 34232 34237
all 34238
s 261
spec 125 34240 4279
spec 34239 264 34241
spec 34224 261 34242
+ 12151 255
+ 34244 1
= 34245 34040
imp 34246 89
all 34247
imp 34248 89
= 34191 34244
imp 34250 89
all 34251
imp 34252 89
+ 12506 472
= 34208 34254
imp 34255 89
all 34256
imp 34257 89
+ 34254 1
= 34259 5
imp 34260 89
all 34261
imp 34262 89
imp 34263 34222
imp 34258 34264
spec 34239 33762 34241
spec 34265 264 34266
+ 12151 252
+ 34268 1
= 34269 34244
imp 34270 89
all 34271
imp 34272 89
= 34191 34268
imp 34274 89
all 34275
imp 34276 89
+ 12506 255
= 34208 34278
imp 34279 89
all 34280
imp 34281 89
+ 34278 1
= 34283 5
imp 34284 89
all 34285
imp 34286 89
imp 34287 34222
imp 34282 34288
+ 260 275
spec 34239 34290 34241
spec 34289 33762 34291
= 34240 34290
= 34190 1
imp 34294 34222
spec 110 34240 4279
spec 34295 34290 34296
= 1 34268
addS 260 112
law 34299
refl 34290
law 34301
subst 34298 34290 34240 34300 34302
mp 34293 34297 34303
mp 34277 34292 34304
+ 12151 1
= 34306 12151
imp 34307 89
all 34308
imp 34309 89
+ 12506 1
= 34311 12506
imp 34312 89
all 34313
imp 34314 89
+ 12506 5
= 34283 34316
imp 34317 89
all 34318
imp 34319 89
imp 3939 34320
imp 34315 34321
+ 34225 1
= 34323 34225
imp 34324 89
all 34325
imp 34326 89
+ 34225 17
+ 34328 1
+ 34225 5
= 34329 34330
imp 34331 89
all 34332
imp 34333 89
imp 108 34334
imp 34327 34335
all 34336
+ 15084 1
= 34338 112
imp 34339 89
all 34340
imp 34341 89
+ 15084 17
+ 34343 1
= 34344 135
imp 34345 89
all 34346
imp 34347 89
imp 108 34348
imp 34342 34349
all 34350
all 34351
spec 144 260 4279
spec 34352 260 34353
spec 34337 275 34354
spec 34322 252 34355
spec 92 260 4279
mp 34310 34356 34357
mp 259 34358 4279
mp 34273 34305 34359
mp 34253 34267 34360
+ 516 1
= 34362 34040
imp 34363 89
all 34364
imp 34365 89
= 34245 516
imp 34367 89
all 34368
imp 34369 89
= 34259 8939
imp 34371 89
all 34372
imp 34373 89
+ 8939 1
= 34375 5
imp 34376 89
all 34377
imp 34378 89
imp 34379 34263
imp 34374 34380
+ 34225 1032
+ 34382 1
= 34383 17
imp 34384 89
all 34385
imp 34386 89
= 34383 5
imp 34388 89
all 34389
imp 34390 89
imp 108 34391
imp 34387 34392
all 34393
spec 125 33762 4279
spec 34394 263 34395
spec 34381 264 34396
* 255 168
+ 34398 1
= 34399 516
imp 34400 89
all 34401
imp 34402 89
= 34245 34398
imp 34404 89
all 34405
imp 34406 89
* 472 275
= 34259 34408
imp 34409 89
all 34410
imp 34411 89
+ 34408 1
= 34413 5
imp 34414 89
all 34415
imp 34416 89
imp 34417 34263
imp 34412 34418
spec 34394 33758 34395
spec 34419 263 34420
= 33762 33758
= 34244 1
imp 34423 34263
spec 110 33762 4279
spec 34424 33758 34425
= 1 34398
mulS 252 5
law 34428
refl 33758
law 34430
subst 34427 33758 33762 34429 34431
mp 34422 34426 34432
mp 34407 34421 34433
= 34413 1130
imp 34435 89
all 34436
imp 34437 89
imp 12335 34438
imp 12505 34439
= 1033 1032
imp 34441 89
all 34442
imp 34443 89
+ 6129 1
= 34445 1636
imp 34446 89
all 34447
imp 34448 89
imp 108 34449
imp 34444 34450
all 34451
* 1232 17
+ 34453 1
= 34454 148
imp 34455 89
all 34456
imp 34457 89
imp 108 34458
imp 11134 34459
all 34460
all 34461
spec 157 252 4279
spec 34462 252 34463
spec 34452 6 34464
spec 34440 1 34465
mp 12501 34466 12539
mp 186 34467 4279
mp 34403 34434 34468
mp 34370 34397 34469
= 264 264
spec 34364 17 4279
mp 34471 34472 34132
intro 34473
mp 34366 34470 34474
mp 34249 34361 34475
mp 34205 34243 34476
= 264 261
= 34040 1
imp 34479 34218
spec 110 264 4279
spec 34480 261 34481
= 1 34027
refl 261
law 34484
subst 34483 261 254 4279 34485
subst 34479 254 261 34486 4279
mp 34478 34482 34487
mp 34201 34477 34488
mp 34195 34196 34489
intro 34490
mp 186 34491 33166
intro 34492
dne 34493
intro 34494
intro 34495
intro 34496
gen 34497
gen 34498
gen 34499
gen 34500
gen 34501
gen 34502
mp 274 34189 34503
intro 34504
imp 4291 89
spec 209 5 30505
imp 649 641
spec 206 5 4279
spec 34508 1 34509
mp 200 34510 4279
mp 204 34507 34511
spec 32904 1 32905
subst 4291 1 5 4279 4311
mp 104 34513 34514
mp 108 4279 34515
intro 34516
mp 34506 34512 34517
intro 34518
gen 34519
gen 34520
mp 251 34505 34521
intro 34522
imp 14137 89
spec 14136 1 4279
intro 4279
mp 235 4279 34526
mp 117 4279 4279
intro 34528
dne 34529
intro 34530
mp 236 34527 34531
intro 34532
mp 239 34525 34533
intro 34534
mp 34524 4279 34535
intro 34536
gen 34537
mp 203 34511 34538
intro 34539
dne 34540
mp 242 4279 34541
intro 34542
= 12754 5
imp 204 34544
imp 108 1767
imp 34546 89
imp 34545 34547
imp 34548 89
spec 240 0 4279
= 12756 1
spec 214 1 4279
spec 213 5 34552
mp 204 34553 4279
mp 108 34554 4279
subst 34551 1 5 34555 12760
intro 34556
mp 34545 4279 34557
mp 34546 34558 25208
intro 34559
mp 34549 34550 34560
intro 34561
mp 242 4279 34562
intro 34563
mp 200 34543 34564
intro 34565
dne 34566
gen 34567
gen 34568
mp 244 34523 34569
intro 34570
imp 117 89
= 221 220
* 112 193
= 220 34574
imp 34575 21502
imp 1321 34576
= 34574 221
imp 34578 20542
imp 19441 34579
all 34580
spec 226 5 4279
spec 34581 17 34582
spec 34577 1 34583
imp 32733 686
spec 206 17 4279
spec 34585 5 34586
mp 34572 34587 4279
mp 234 34584 34588
* 112 6
= 1 34590
refl 220
law 34592
subst 34591 220 221 4279 34593
mp 34573 34589 34594
subst 4284 5 17 34595 4288
mp 37 4279 34596
intro 34597
= 34574 220
imp 34599 12042
imp 132 34600
* 127 193
= 34602 221
= 127 5
imp 34603 34604
imp 14146 34605
all 34606
spec 226 17 4279
spec 34607 5 34608
spec 34601 1 34609
mp 117 34610 4279
mp 222 34611 4279
mp 37 4279 34612
intro 34613
mp 34572 34598 34614
intro 34615
dne 34616
intro 34617
gen 34618
gen 34619
gen 34620
mp 230 34571 34621
intro 34622
= 32335 0
= 127 128
= 1 2667
refl 7309
law 34627
subst 34626 7309 112 8715 34628
subst 34625 0 1 20879 34629
subst 12043 113 17 4279 34630
intro 34631
= 33764 0
= 24218 0
imp 34634 191
spec 218 64 4279
spec 34635 1 34636
+ 6310 5
= 34638 1
= 1 32742
mulS 1 5
law 34641
refl 32335
law 34643
subst 34640 32335 33764 34642 34644
subst 34639 32335 0 4279 34645
mp 34633 34637 34646
mp 191 34632 34647
intro 34648
+ 34590 32335
+ 34590 0
= 34650 34651
+ 1 32742
= 34653 12754
= 32742 0
imp 34654 34655
+ 1 10711
= 34657 13
= 10711 5
imp 34658 34659
all 34660
spec 46 32335 4279
spec 34661 0 34662
spec 34656 34590 34663
* 127 168
+ 34665 32742
= 34666 1
* 113 6
* 7700 168
= 34669 1
* 17 6
* 112 168
= 34672 1
+ 34665 0
= 1 34674
add0 34590
law 34676
refl 34651
law 34678
subst 34675 34651 34590 34677 34679
= 1 34665
refl 34590
law 34682
subst 34681 34590 34671 4279 34683
subst 34673 34590 34651 34680 34684
= 34669 2896
refl 34668
law 34687
subst 34686 113 17 4279 34688
subst 34670 34671 34651 34685 34689
+ 3566 112
+ 64 34691
+ 1 34692
= 1 34669
* 7299 6627
* 10809 7297
= 34696 1
+ 1 64
+ 34698 34691
+ 31427 1
+ 5 24218
= 34700 34701
spec 22 64 10886
spec 34702 34691 34703
* 1 6627
* 112 6627
+ 34705 34706
* 5 7297
* 127 7297
+ 34708 34709
= 34710 1
+ 34698 34706
+ 31427 34709
= 34713 34700
= 34709 1
+ 112 3566
spec 8361 3566 8362
+ 10777 148
* 127 51
+ 34719 146
= 34720 1
+ 112 148
+ 127 146
= 34723 128
refl 34722
law 34725
subst 34724 148 3566 15796 34726
= 34720 15800
spec 53 112 4279
refl 34718
law 34730
subst 34728 10777 112 34729 34731
subst 34721 34722 34716 34727 34732
* 127 442
+ 34719 7612
= 34734 34735
spec 31504 51 31505
spec 34736 5 34737
subst 34715 34718 34716 34733 34738
subst 34715 34716 34691 34717 34739
refl 34712
law 34741
subst 34714 34706 34691 34740 34742
+ 1 34709
= 34710 34744
= 34708 1
+ 52 64
+ 10058 6310
= 34748 12733
refl 34747
law 34750
subst 34749 52 1 10062 34751
spec 10068 5 10070
subst 34746 34747 34698 34752 34753
refl 34707
law 34755
subst 34745 34705 34698 34754 34756
subst 34711 34712 34699 34743 34757
spec 10845 6627 10847
subst 34697 34707 34699 34758 34759
subst 34697 34699 34693 34704 34760
* 7299 6
* 10809 168
= 34763 10843
refl 34762
law 34765
subst 34764 6 6627 31211 34766
subst 34686 113 7299 10910 34688
subst 34670 34762 34695 34767 34768
subst 34670 34695 34693 34761 34769
subst 34694 34668 34693 34770 34688
+ 34691 34698
+ 9482 127
+ 34773 31427
= 34774 1
+ 64 112
+ 1 34776
+ 3566 34777
+ 6310 127
+ 5 34779
+ 9482 34780
= 34781 1
+ 3566 34776
+ 1 34783
+ 9482 34779
+ 5 34785
= 34786 8
+ 9482 24218
+ 6310 11432
= 34788 34789
spec 31607 64 31608
spec 34790 112 34791
refl 34784
law 34793
subst 34787 34783 34692 34792 34794
spec 31607 1 31608
spec 30659 34776 34796
subst 34782 34784 34693 34795 34797
+ 112 34698
+ 3566 34799
+ 127 31427
+ 9482 34801
= 34802 11432
= 34801 1
+ 112 64
+ 1 34805
+ 127 6310
+ 5 34807
= 34808 8
spec 8361 64 8362
refl 34806
law 34811
subst 34809 34805 34776 34810 34812
spec 10820 64 29237
subst 34804 34806 34777 34813 34814
refl 34800
law 34816
subst 34803 34799 34777 34815 34817
+ 34773 1
+ 9482 128
= 34819 34820
+ 2837 5
+ 34822 1
= 34823 31603
all 34824
spec 23 3566 4279
spec 34825 112 34826
spec 34821 34698 34827
subst 34775 34800 34778 34818 34828
subst 34775 34778 34693 34798 34829
+ 34691 32335
+ 34773 32742
= 34832 34819
= 32742 1
= 32742 59
subst 34835 6 6627 31211 34644
subst 34834 34705 34698 34754 34836
refl 34831
law 34838
subst 34833 32335 34698 34837 34839
= 34666 34653
= 34665 1
= 34665 7612
subst 34843 6 6627 31211 34683
subst 34842 34706 34691 34740 34844
refl 34650
law 34846
subst 34841 34590 34691 34845 34847
subst 34667 34831 34772 34840 34848
subst 34667 34772 34693 34830 34849
subst 34667 34693 34668 34771 34850
subst 34667 34668 34651 34690 34851
mp 34652 34664 34852
mp 34624 34649 34853
mp 12042 4279 34854
intro 34855
gen 34856
mp 116 4279 34857
intro 34858
dne 34859
intro 34860
intro 34861
gen 34862
gen 34863
gen 34864
mp 227 34623 34865
intro 34866
+ 5 193
= 34868 0
= 193 0
imp 34869 34870
imp 217 34871
all 34872
= 12754 0
imp 34874 1767
ind 217
mp 34875 34876 25208
= 9 0
nz 8
law 34879
s 18
= 34881 1
+ 17 6
= 1 34883
addS 5 1
law 34885
refl 34868
law 34887
subst 34884 34868 9 34886 34888
subst 34882 34868 0 4279 34889
mp 34878 34880 34890
intro 34891
dne 34892
intro 34893
intro 34894
gen 34895
mp 34873 34877 34896
gen 34897
mp 219 34867 34898
intro 34899
spec 18637 1 18638
mp 108 34901 4279
mp 187 34902 4279
mp 186 25213 34903
mp 204 34904 4279
mp 19138 19139 34905
intro 34906
dne 34907
intro 34908
intro 34909
gen 34910
gen 34911
mp 215 34900 34912
intro 34913
spec 1313 1 4279
= 21514 1
= 1 133
refl 135
law 34918
subst 34917 135 17 4279 34919
subst 6679 17 135 34920 6855
= 21514 128
+ 112 193
+ 127 6
= 1 34924
= 34924 1
+ 112 442
+ 127 6627
= 34928 1
+ 51 113
+ 51 7700
= 34931 442
refl 34930
law 34933
subst 34932 113 7299 10910 34934
spec 8369 1 8375
subst 34929 34930 10807 34935 34936
= 34924 128
refl 34923
law 34939
subst 34938 193 442 12770 34940
subst 34926 34927 10807 34937 34941
subst 34925 34923 10807 34942 34940
+ 8356 1
+ 6912 5
= 34945 1
spec 8698 1 8704
subst 34946 34930 10807 34935 34947
= 21514 13
refl 414
law 34950
subst 34949 275 8356 8725 34951
subst 34916 34944 10807 34948 34952
subst 34916 10807 34923 34943 34953
subst 34922 193 5 31890 34954
subst 34916 135 17 34921 34955
mp 1274 34915 34956
intro 34957
mp 1315 4279 34958
intro 34959
gen 34960
mp 196 20892 34961
intro 34962
dne 34963
mp 1277 4279 34964
intro 34965
= 112 113
subst 34967 0 1 20879 19627
subst 4277 25 5 4279 34968
mp 37 4279 34969
intro 34970
dne 34971
mp 1277 4279 34972
intro 34973
mp 192 34966 34974
intro 34975
dne 34976
mp 1277 4279 34977
intro 34978
gen 34979
mp 107 4279 34980
intro 34981
dne 34982
intro 34983
intro 34984
gen 34985
gen 34986
mp 211 34914 34987
intro 34988
imp 583 21407
all 34990
imp 206 34991
all 34992
imp 97 89
imp 34994 20818
all 34995
ind 206
mp 97 4279 20845
intro 34998
dne 34999
intro 35000
gen 35001
mp 34996 34997 35002
spec 175 1 4279
spec 174 17 35004
spec 34585 1 4279
= 253 6
imp 35007 89
all 35008
imp 35009 89
imp 858 35010
spec 175 17 4279
spec 35011 1 35012
mp 121 35013 4279
subst 12345 193 5 31890 35014
mp 1277 4279 35015
intro 35016
mp 649 35006 35017
mp 641 35005 35018
subst 32729 193 5 31890 35019
mp 20706 4279 35020
intro 35021
gen 35022
mp 196 20892 35023
intro 35024
dne 35025
mp 21407 4279 35026
intro 35027
spec 97 6 4279
subst 21463 0 1 20879 35029
mp 21407 4279 35030
intro 35031
mp 192 35028 35032
intro 35033
dne 35034
intro 35035
gen 35036
intro 35037
gen 35038
mp 34993 35003 35039
mp 207 34989 35040
intro 35041
imp 34870 89
= 6 193
imp 35044 89
all 35045
imp 35046 89
imp 35043 35047
imp 198 35048
all 35049
imp 1767 89
= 0 193
imp 35052 89
all 35053
imp 35054 89
imp 35051 35055
ind 198
mp 1767 4279 5708
intro 35058
dne 35059
intro 35060
mp 35056 35057 35061
= 193 193
spec 35045 1 4279
refl 193
law 35065
mp 35063 35064 35066
intro 35067
intro 35068
intro 35069
gen 35070
mp 35050 35062 35071
mp 199 35042 35072
intro 35073
spec 110 1 4279
spec 109 5 35075
subst 4284 5 1 4279 4288
mp 4291 35076 35077
mp 204 25214 35078
mp 19138 19139 35079
intro 35080
intro 35081
gen 35082
gen 35083
mp 190 35074 35084
intro 35085
nz 1
law 35087
= 34868 12756
+ 1 6
= 35090 12754
= 6 0
imp 35091 35092
+ 1 168
= 35094 13
= 168 5
imp 35095 35096
all 35097
spec 46 193 4279
spec 35098 0 35099
spec 35093 5 35100
= 34883 1
= 1 7307
refl 12756
law 35104
subst 35103 12756 5 22262 35105
subst 31182 5 12756 35106 4279
+ 17 6627
= 35108 1
+ 17 442
= 35110 31191
spec 29079 51 29080
spec 35111 1 35112
subst 35109 8700 31179 31189 35113
= 34883 25
subst 35115 193 442 12770 34888
subst 35102 10873 31179 35114 35116
subst 35102 31179 7 31216 35117
subst 35102 7 12756 35107 35118
mp 35089 35101 35119
mp 34870 35088 35120
mp 89 4279 35121
intro 35122
gen 35123
mp 179 4279 35124
intro 35125
dne 35126
intro 35127
gen 35128
mp 182 35086 35129
intro 35130
spec 33004 1 4279
+ 275 5
= 35133 193
subst 20549 25 5 4279 20557
subst 4284 5 25 35135 4288
= 35133 1
+ 51 42
s 25
s 135
= 1 35140
= 35140 1
+ 42 51
+ 5 112
+ 35144 51
= 35145 1
+ 1 7297
spec 10874 17 10876
+ 1 3021
+ 5 2907
= 35150 8
refl 35149
law 35152
subst 35151 3021 7297 7302 35153
+ 35144 1
= 35155 29077
spec 22 17 10886
spec 35156 51 35157
subst 35146 35149 35147 35154 35158
subst 35146 35147 35138 35148 35159
s 42
= 1 35145
+ 42 0
s 35163
+ 35144 0
s 35165
= 35166 193
add0 42
law 35168
refl 35164
law 35170
subst 35167 35163 42 35169 35171
addS 42 0
law 35173
subst 35146 35164 35161 35172 35174
refl 35143
law 35176
subst 35162 35143 35161 35175 35177
= 35140 193
spec 7300 1 7301
refl 35139
law 35181
subst 35179 25 42 35180 35182
subst 35142 35161 35143 35178 35183
subst 35142 35143 35138 35160 35184
subst 35141 35139 35138 35185 35182
+ 8356 5
= 35187 1
+ 51 135
= 35189 442
refl 31191
law 35191
subst 35190 25 42 35180 35192
= 34944 34930
spec 8702 17 8703
spec 35194 1 35195
subst 35188 31191 35138 35193 35196
= 35133 13
refl 169
law 35199
subst 35198 168 7297 7321 35200
subst 35137 31190 35138 35197 35201
subst 35137 35138 35139 35186 35202
subst 35134 25 5 35136 35203
mp 170 35132 35204
intro 35205
mp 33006 4279 35206
intro 35207
gen 35208
mp 107 4279 35209
intro 35210
dne 35211
intro 35212
gen 35213
gen 35214
mp 176 35131 35215
intro 35216
spec 130 1 4279
+ 113 5
= 35219 18
= 22999 113
= 7700 112
imp 35221 35222
= 27126 8
= 19184 5
imp 35224 35225
all 35226
spec 40 113 4279
spec 35227 17 35228
spec 35223 5 35229
+ 7700 17
= 35231 1
+ 1 35144
+ 133 5
= 1 35234
= 35234 1
+ 17 127
+ 35237 5
= 35238 1
+ 5 7299
spec 32 112 29095
+ 17 7700
= 35242 25
refl 29077
law 35244
subst 35243 113 7299 10910 35245
+ 35237 1
+ 17 128
= 35247 35248
spec 11437 112 11438
spec 35249 1 35250
subst 35239 29077 35240 35246 35251
subst 35239 35240 35233 35241 35252
= 35234 13
spec 8361 5 8362
refl 159
law 35256
subst 35254 135 35144 35255 35257
subst 35236 35155 35233 35253 35258
subst 35235 159 35233 35259 35257
+ 7299 5
+ 10809 17
= 35262 1
+ 1 135
+ 5 133
= 35265 8
refl 35264
law 35267
subst 35266 135 35144 35255 35268
spec 10885 5 10887
subst 35263 35264 35233 35269 35270
= 35231 42
refl 35219
law 35273
subst 35272 113 7299 10910 35274
subst 35232 35261 35233 35271 35275
subst 35232 35233 159 35260 35276
subst 35232 159 18 4279 35277
mp 35220 35230 35278
mp 114 35218 35279
intro 35280
mp 132 4279 35281
intro 35282
gen 35283
mp 162 4279 35284
intro 35285
dne 35286
intro 35287
gen 35288
gen 35289
gen 35290
mp 167 35217 35291
intro 35292
+ 9525 1
= 35294 146
imp 35295 89
all 35296
imp 35297 89
+ 23983 1
= 35299 9525
imp 35300 89
all 35301
imp 35302 89
+ 3566 7612
+ 9525 35304
= 35305 146
spec 35301 35304 4279
+ 9482 64
+ 23983 35308
= 35309 3523
= 1 8309
refl 774
law 35312
subst 35311 774 127 4279 35313
subst 6080 127 774 35314 6167
* 8309 5
+ 9482 35316
+ 23983 35317
* 8309 1
= 35318 35319
subst 10740 113 17 4279 10758
subst 6679 17 113 35321 6855
= 35318 1
+ 3566 2837
+ 9495 35324
+ 64 35325
* 774 113
* 8309 7700
= 1 35328
= 35328 1
+ 5 254
* 35331 7299
+ 17 471
* 35333 10809
= 35334 1
+ 64 3566
+ 9495 2837
+ 35336 35337
+ 6310 9482
+ 2724 11618
+ 35339 35340
= 35341 1
+ 3566 35337
+ 64 35343
+ 9482 35340
+ 6310 35345
= 35346 24218
+ 9482 28751
+ 2724 11432
= 35348 35349
spec 31607 9495 31608
spec 35350 2837 35351
refl 35344
law 35353
subst 35347 35343 35325 35352 35354
+ 35339 1
= 35356 34789
spec 25049 3566 25050
spec 35357 35337 35358
subst 35342 35344 35326 35355 35359
* 5 7299
* 254 7299
+ 35361 35362
* 17 10809
* 471 10809
+ 35364 35365
= 35366 1
+ 35336 35362
+ 35339 35365
= 35369 35356
= 35365 1
+ 8951 9525
+ 6397 23983
= 35373 1
+ 9495 9525
+ 2724 23983
= 35376 28751
refl 35375
law 35378
subst 35377 9525 2837 23986 35379
+ 1 23983
= 35373 35381
refl 35372
law 35383
subst 35382 8951 9495 15019 35384
subst 35374 35375 35337 35380 35385
* 471 8
+ 6397 6429
= 35387 35388
spec 16116 1 16117
spec 35389 112 35390
subst 35371 35372 35337 35386 35391
refl 35368
law 35393
subst 35370 35362 35337 35392 35394
+ 1 35365
= 35366 35396
= 35364 1
+ 59 3566
+ 69 9482
= 35400 11457
refl 35399
law 35402
subst 35401 59 64 6484 35403
spec 72 112 24582
subst 35398 35399 35336 35404 35405
refl 35363
law 35407
subst 35397 35361 35336 35406 35408
subst 35367 35368 35338 35395 35409
* 35333 1
+ 70 6429
= 35411 35412
spec 6596 254 6597
spec 35413 7299 35414
subst 35335 35363 35338 35410 35415
subst 35335 35338 35326 35360 35416
* 35331 113
* 35333 7700
= 35419 35411
refl 35418
law 35421
subst 35420 113 7299 10910 35422
* 1 7700
= 35328 35424
spec 14923 5 14924
refl 35327
law 35427
subst 35425 774 35331 35426 35428
subst 35330 35418 35332 35423 35429
subst 35330 35332 35326 35417 35430
subst 35329 35327 35326 35431 35428
+ 9495 3566
+ 64 35433
+ 2837 35434
+ 2724 9482
+ 6310 35436
+ 11618 35437
= 35438 1
+ 2837 35433
+ 64 35440
+ 11618 35436
+ 6310 35442
= 35443 24218
= 35442 1
+ 2837 3566
+ 9495 35446
+ 11618 9482
+ 2724 35448
= 35449 28751
+ 11618 1
+ 1 11618
= 35451 35452
spec 15 2837 4279
spec 35453 3566 35454
refl 35447
law 35456
subst 35450 35446 35324 35455 35457
+ 11618 28751
+ 2724 35451
= 35459 35460
+ 15919 8
+ 15919 1
+ 5 35463
= 35462 35464
all 35465
spec 34 2837 4279
spec 35466 9495 35467
spec 35461 3566 35468
subst 35445 35447 35325 35458 35469
refl 35441
law 35471
subst 35444 35440 35325 35470 35472
+ 11618 24218
+ 6310 35451
= 35474 35475
spec 35466 64 35467
spec 35476 35433 35477
subst 35439 35441 35326 35473 35478
* 774 1
+ 3566 35480
+ 2837 35481
+ 11618 35317
= 35483 35451
= 35317 1
+ 64 9495
+ 3566 35486
+ 6310 2724
+ 9482 35488
= 35489 1
+ 3566 9495
+ 64 35491
+ 9482 2724
+ 6310 35493
= 35494 24218
spec 31449 9495 31450
refl 35492
law 35497
subst 35495 35491 35433 35496 35498
spec 34790 9495 34791
subst 35490 35492 35434 35499 35500
= 35317 11432
= 35316 1
* 35331 1
* 35333 5
= 35505 1
+ 59 8951
+ 69 6397
= 35508 1
+ 64 8951
+ 6310 6397
= 35511 24218
refl 35510
law 35513
subst 35512 8951 9495 15019 35514
= 35508 24596
refl 35507
law 35517
subst 35516 59 64 6484 35518
subst 35509 35510 35486 35515 35519
spec 35413 1 35414
subst 35506 35507 35486 35520 35521
= 35316 64
refl 35480
law 35524
subst 35523 774 35331 35426 35525
subst 35503 35504 35486 35522 35526
refl 35481
law 35528
subst 35502 35480 35486 35527 35529
subst 35485 35487 35434 35501 35530
refl 35482
law 35532
subst 35484 35481 35434 35531 35533
+ 1 35317
= 35318 35535
+ 9525 35481
refl 35537
law 35538
subst 35536 9525 2837 23986 35539
subst 35323 35482 35435 35534 35540
subst 35323 35435 35326 35479 35541
subst 35323 35326 35327 35432 35542
subst 35320 113 17 35322 35543
subst 35310 774 127 35315 35544
mp 35306 35307 35545
intro 35546
mp 35303 4279 35547
intro 35548
gen 35549
mp 116 4279 35550
intro 35551
dne 35552
mp 35298 4279 35553
intro 35554
gen 35555
mp 131 4279 35556
intro 35557
dne 35558
intro 35559
intro 35560
gen 35561
gen 35562
gen 35563
gen 35564
mp 158 35293 35565
intro 35566
+ 1187 1
= 35568 133
imp 35569 89
all 35570
imp 35571 89
+ 9573 1
= 35573 1187
imp 35574 89
all 35575
imp 35576 89
+ 1187 8
= 35578 133
spec 35575 8 4279
+ 9573 18
= 35581 7299
+ 8309 1
= 35581 35583
= 35581 1
+ 112 254
+ 5 35586
+ 1 35587
+ 774 113
+ 8309 7700
= 1 35590
= 35590 1
+ 35331 7299
+ 35333 10809
= 35594 1
+ 1 35586
+ 5 35596
spec 32 35586 29095
+ 254 7299
+ 5 35599
+ 471 10809
+ 17 35601
= 35602 25
= 35601 1
+ 1 1187
+ 5 9573
= 35606 8
spec 14923 112 14924
refl 35605
law 35609
subst 35607 1187 35586 35608 35610
spec 22726 1 22727
spec 13413 112 35612
subst 35604 35605 35596 35611 35613
refl 35600
law 35615
subst 35603 35599 35596 35614 35616
+ 35333 1
+ 17 1040
= 35618 35619
spec 11437 254 11438
spec 35620 7299 35621
subst 35595 35600 35597 35617 35622
subst 35595 35597 35588 35598 35623
+ 35331 113
+ 35333 7700
= 35626 35618
refl 35625
law 35628
subst 35627 113 7299 10910 35629
+ 1 7700
= 35590 35631
refl 35589
law 35633
subst 35632 774 35331 35426 35634
subst 35592 35625 35593 35630 35635
subst 35592 35593 35588 35624 35636
subst 35591 35589 35588 35637 35634
+ 35586 13
+ 127 471
+ 35640 11424
= 35641 1
+ 1 35331
+ 112 35643
+ 5 35333
+ 127 35645
= 35646 1
+ 112 35331
+ 1 35648
+ 127 35333
+ 5 35650
= 35651 8
+ 127 25
= 35653 35248
spec 8373 5 8374
spec 35654 254 35655
refl 35649
law 35657
subst 35652 35648 35587 35656 35658
spec 10820 35331 29237
subst 35647 35649 35588 35659 35660
+ 254 13
+ 112 35662
+ 471 11424
+ 127 35664
= 35665 128
= 35664 1
+ 1 774
+ 5 8309
= 35669 8
refl 35668
law 35671
subst 35670 774 35331 35426 35672
spec 13413 5 35612
subst 35667 35668 35643 35673 35674
refl 35663
law 35676
subst 35666 35662 35643 35675 35677
+ 35640 1
+ 127 1040
= 35679 35680
+ 774 1
= 35682 8370
all 35683
spec 23 112 4279
spec 35684 254 35685
spec 35681 13 35686
subst 35642 35663 35644 35678 35687
subst 35642 35644 35588 35661 35688
+ 35586 8
+ 35640 18
= 35691 35679
refl 35690
law 35693
subst 35692 8 13 29037 35694
+ 1 18
= 35581 35696
refl 35578
law 35698
subst 35697 1187 35586 35608 35699
subst 35585 35690 35639 35695 35700
subst 35585 35639 35588 35689 35701
subst 35585 35588 35589 35638 35702
subst 35584 113 17 35322 35703
subst 35582 774 127 35315 35704
mp 35579 35580 35705
intro 35706
mp 35577 4279 35707
intro 35708
gen 35709
mp 116 4279 35710
intro 35711
dne 35712
mp 35572 4279 35713
intro 35714
gen 35715
mp 131 4279 35716
intro 35717
dne 35718
intro 35719
intro 35720
gen 35721
gen 35722
gen 35723
gen 35724
mp 145 35567 35725
intro 35726
= 10818 17
spec 2617 8 4279
+ 254 18
= 35730 1
= 35730 13
= 1 19184
subst 35733 7700 112 4279 27245
subst 6172 112 7700 35734 6298
+ 1 10809
+ 19184 5
= 1 35737
= 35737 1
+ 27409 5
= 35740 1
+ 5 8360
spec 32 127 29095
+ 17 774
= 35744 25
spec 13402 1 13403
refl 10819
law 35747
subst 35745 128 8360 35746 35748
+ 27409 1
+ 17 2476
= 35750 35751
spec 11437 127 11438
spec 35752 1 35753
subst 35741 10819 35742 35749 35754
subst 35741 35742 35736 35743 35755
= 35737 13
spec 13402 5 13403
refl 22999
law 35759
subst 35757 7700 10809 35758 35760
subst 35739 10884 35736 35756 35761
subst 35738 22999 35736 35762 35760
+ 127 13
+ 254 11424
= 35765 1
+ 5 19184
= 35767 8
refl 35631
law 35769
subst 35768 7700 10809 35758 35770
spec 13414 1 13415
spec 8372 5 35772
subst 35766 35631 35736 35771 35773
= 35730 2476
refl 10818
law 35776
subst 35775 8 13 29037 35777
subst 35731 35764 35736 35774 35778
subst 35731 35736 22999 35763 35779
subst 35732 7700 112 35735 35780
subst 35731 113 17 35322 35781
mp 35728 35729 35782
intro 35783
mp 2619 4279 35784
intro 35785
gen 35786
mp 116 4279 35787
intro 35788
dne 35789
mp 19441 4279 35790
intro 35791
gen 35792
mp 116 4279 35793
intro 35794
dne 35795
intro 35796
intro 35797
gen 35798
gen 35799
gen 35800
mp 126 35727 35801
intro 35802
spec 106 0 4279
= 7307 1
subst 35805 5 1 4279 22262
mp 34551 35804 35806
intro 35807
intro 35808
gen 35809
gen 35810
mp 111 35803 35811
intro 35812
= 12708 193
spec 100 51 4279
= 1 6
subst 35816 193 442 12770 35066
subst 12753 442 193 35817 12744
mp 35814 35815 35818
intro 35819
gen 35820
mp 103 35813 35821
intro 35822
spec 95 1 4279
spec 3 1 4279
mp 3 35824 35825
intro 35826
gen 35827
mp 98 35823 35828
intro 35829
= 12754 1
spec 90 0 4279
mp 35831 35832 12760
intro 35833
gen 35834
mp 93 35830 35835
intro 35836
* 69 193
* 17 221
= 35838 35839
imp 84 35840
all 35841
* 5 13912
= 1819 35843
ind 84
* 69 0
= 35846 1
* 5 0
* 17 0
= 35849 70
= 1 35848
refl 13912
law 35852
subst 35851 13912 0 13914 35853
refl 35848
law 35855
subst 35850 0 13912 35854 35856
= 1 35849
mul0 5
law 35859
subst 35858 35848 0 35860 35856
subst 5698 35848 35843 35857 35861
mul0 59
law 35863
subst 35847 0 35843 35862 35864
mp 35844 35845 35865
* 671 6
= 35867 1
+ 82 69
* 671 5
+ 35870 671
= 35871 1
+ 83 69
+ 31814 671
= 35874 1
+ 59 5
* 17 35876
+ 69 17
* 112 35878
= 35879 615
= 1 34671
mulS 5 1
law 35882
refl 221
law 35884
subst 35881 221 35876 35883 35885
refl 35877
law 35887
subst 35880 35876 221 35886 35888
= 1 35879
+ 69 1
* 112 35891
+ 31814 615
= 35892 35893
spec 10048 59 10049
spec 35894 5 35895
subst 35890 35877 35873 35896 35888
subst 35875 35877 35839 35889 35897
= 35871 30993
refl 35869
law 35900
subst 35899 82 83 4279 35901
subst 35872 35873 35839 35898 35902
mulS 69 1
law 35904
subst 35868 35869 35839 35903 35905
intro 35906
gen 35907
mp 35842 35866 35908
gen 35909
gen 35910
mp 87 35837 35911
intro 35912
* 2202 5
= 35914 1
* 1 18
* 5 2202
= 35917 1
+ 6347 64
+ 3566 6310
= 35920 1
+ 70 64
+ 148 6310
= 35923 10717
spec 66 1 4279
spec 65 5 35925
refl 35922
law 35927
subst 35924 64 59 35926 35928
= 35920 12733
spec 65 17 35925
refl 35919
law 35932
subst 35930 6347 70 35931 35933
subst 35921 35922 77 35929 35934
* 5 113
+ 3566 59
= 35936 35937
spec 73 17 10069
spec 35938 5 35939
subst 35918 35919 77 35935 35940
* 1 2202
= 3434 35942
spec 66 18 4279
spec 35943 1 35944
subst 35915 35916 77 35941 35945
gen 35946
gen 35947
gen 35948
mp 81 35913 35949
intro 35950
* 17 34868
+ 69 220
= 35952 35953
imp 72 35954
all 35955
* 5 12754
+ 59 35848
= 35957 35958
ind 72
* 17 12756
= 35961 1
= 69 1
+ 59 0
+ 69 0
= 35965 35891
refl 35964
law 35967
subst 35966 0 35848 35861 35968
= 1 35965
add0 59
law 35971
subst 35970 35964 59 35972 35968
subst 35963 35964 35958 35969 35973
= 35961 70
refl 35957
law 35976
subst 35975 12754 1 12760 35977
subst 35962 59 35958 35974 35978
mp 35959 35960 35979
* 112 34883
= 35981 1
* 17 9
* 112 34881
= 35984 1
+ 68 17
* 112 18
+ 35987 112
= 35988 1
+ 71 17
+ 671 148
+ 35991 112
= 35992 1
+ 70 17
+ 69 35994
+ 148 112
+ 671 35996
+ 671 1
= 35997 35998
mulS 17 1
law 36000
subst 34591 220 35994 36001 34593
refl 35995
law 36003
subst 35999 35994 220 36002 36004
+ 35991 1
+ 671 10717
= 36006 36007
+ 4538 5
+ 36009 1
+ 4538 8
= 36010 36011
all 36012
spec 23 69 4279
spec 36013 70 36014
spec 36008 17 36015
subst 35993 35995 35953 36005 36016
= 35988 7299
refl 35986
law 36019
subst 36018 68 71 4279 36020
subst 35989 35990 35953 36017 36021
mulS 17 8
law 36023
subst 35985 35986 35953 36022 36024
= 35981 615
refl 35952
law 36027
subst 36026 34868 9 34886 36028
subst 35982 35983 35953 36025 36029
intro 36030
gen 36031
mp 35956 35980 36032
gen 36033
gen 36034
mp 75 35951 36035
intro 36036
= 221 12771
imp 65 36038
all 36039
= 13912 48
ind 65
= 35848 1
subst 36043 0 48 11591 13914
mp 36041 36042 36044
= 34671 1
= 35878 1
= 1 12719
spec 62 1 4279
spec 61 5 36049
subst 36048 12771 12721 36050 12773
= 35878 42
refl 35876
law 36053
subst 36052 59 64 4279 36054
subst 36047 12721 12771 36051 36055
subst 36046 35876 12771 36056 35883
intro 36057
gen 36058
mp 36040 36045 36059
gen 36060
mp 67 36037 36061
intro 36062
* 6 193
+ 221 193
= 36064 36065
imp 61 36066
all 36067
+ 13912 0
= 33650 36069
ind 61
= 33654 1
+ 35848 0
= 1 36073
add0 13912
law 36075
refl 36069
law 36077
subst 36074 36069 13912 36076 36078
subst 5698 13912 36069 36079 35854
subst 36072 0 36069 36080 33658
mp 36070 36071 36081
* 168 6
= 36083 1
+ 391 168
= 36085 1
+ 60 6
+ 69 5
+ 36088 168
= 36089 1
+ 60 5
s 36091
+ 36088 17
s 36093
= 36094 1
+ 35876 1
s 36096
+ 35878 5
s 36098
= 36099 1
+ 35876 193
+ 35878 6
= 36102 35090
refl 36101
law 36104
subst 36103 35876 221 35886 36105
= 1 36102
addS 35876 1
law 36108
subst 36107 36101 36097 36109 36105
subst 36100 36101 36065 36106 36110
= 36094 193
+ 36088 1
+ 35891 5
= 36113 36114
+ 757 1
+ 35998 5
= 36116 36117
all 36118
spec 29 59 4279
spec 36119 1 36120
spec 36115 5 36121
refl 36092
law 36123
subst 36112 36091 36096 36122 36124
subst 36095 36097 36065 36111 36125
addS 60 5
law 36127
subst 36090 36092 36065 36126 36128
= 36085 35094
subst 36130 58 60 4279 33771
subst 36086 36087 36065 36129 36131
mulS 6 1
law 36133
subst 36084 33769 36065 36132 36134
intro 36135
gen 36136
mp 36068 36082 36137
gen 36138
mp 63 36063 36139
intro 36140
* 51 193
= 36142 193
imp 56 36143
all 36144
* 51 0
= 36146 0
ind 56
mul0 51
law 36149
mp 36147 36148 36150
* 51 6
= 36152 1
+ 55 51
+ 372 51
= 36155 1
+ 55 0
s 36157
+ 372 0
s 36159
= 36160 1
s 55
= 373 193
refl 36162
law 36164
subst 36163 55 1 4279 36165
= 36160 193
add0 55
law 36168
refl 36158
law 36170
subst 36167 36157 55 36169 36171
subst 36161 36162 193 36166 36172
addS 55 0
law 36174
subst 36156 36158 193 36173 36175
mulS 51 1
law 36177
subst 36153 36154 193 36176 36178
intro 36179
gen 36180
mp 36145 36151 36181
mp 57 36141 36182
intro 36183
= 10058 1
+ 13912 1
+ 35848 5
= 36187 1
= 36187 13
refl 36186
law 36190
subst 36189 13912 0 13914 36191
subst 36188 2 1 35825 36192
mulS 1 0
law 36194
subst 36185 36186 1 36193 36195
gen 36196
mp 54 36184 36197
intro 36198
* 0 193
= 36200 0
imp 49 36201
all 36202
* 0 0
= 36204 0
ind 49
mul0 0
law 36207
mp 36205 36206 36208
* 0 6
= 36210 1
+ 48 0
+ 11562 0
= 36213 1
add0 48
law 36215
subst 36214 48 0 4279 36216
mulS 0 1
law 36218
subst 36211 36212 0 36217 36219
intro 36220
gen 36221
mp 36203 36209 36222
mp 50 36199 36223
intro 36224
= 113 25
imp 36226 12042
= 128 8
imp 36228 34604
all 36229
spec 40 17 4279
spec 36230 5 36231
spec 36227 1 36232
= 35144 1
spec 14 5 12743
subst 36234 13 8 36235 4279
subst 14163 42 8 36236 35180
mp 36 36233 36237
intro 36238
gen 36239
gen 36240
gen 36241
mp 47 36225 36242
intro 36243
+ 17 193
= 36245 34868
imp 36246 37
imp 38 36247
all 36248
= 12756 12754
imp 36250 104
ind 38
subst 35805 12754 1 12760 4279
subst 6945 12756 1 36253 35106
intro 36254
mp 36251 36252 36255
= 35139 9
inj 25 8
law 36258
+ 112 6
= 36260 1
subst 36261 34868 9 34886 4279
= 1 36260
addS 17 1
law 36264
refl 36245
law 36266
subst 36263 36245 35139 36265 36267
subst 35142 36245 9 36262 36268
mp 36257 36259 36269
mp 36 4279 36270
intro 36271
intro 36272
gen 36273
mp 36249 36256 36274
gen 36275
gen 36276
mp 41 36244 36277
intro 36278
+ 112 18
= 36280 1
+ 2202 5
= 36282 1
+ 11424 1
+ 7421 1
= 36285 29483
spec 11437 17 11438
spec 36286 1 36287
= 36282 13
refl 19
law 36290
subst 36289 18 11424 11489 36291
subst 36283 36284 31 36288 36292
= 1 36282
= 20604 29482
spec 23001 5 23002
spec 36295 1 36296
subst 36294 19 20 36297 36291
subst 36281 19 31 36293 36298
gen 36299
gen 36300
gen 36301
mp 35 36279 36302
intro 36303
+ 17 13
+ 135 17
= 1 36306
spec 23001 1 23002
spec 11436 5 36308
refl 26
law 36310
subst 36307 26 36305 36309 36311
= 36280 113
refl 20
law 36314
subst 36313 8 13 29037 36315
subst 36281 36305 26 36312 36316
subst 36283 20 26 36317 36297
gen 36318
gen 36319
gen 36320
mp 30 36304 36321
intro 36322
+ 18 193
+ 17 34868
= 36324 36325
imp 21 36326
all 36327
+ 8 0
+ 5 12754
= 36329 36330
ind 21
+ 18 0
= 36333 1
= 1 12756
refl 12754
law 36336
subst 36335 12754 1 12760 36337
subst 20540 1 12754 36338 21922
add0 8
law 36340
subst 36334 8 36330 36339 36341
mp 36331 36332 36342
+ 2202 6
= 36344 1
s 19
s 36282
= 36347 1
s 20
s 36280
= 36350 1
+ 17 9
+ 112 34881
= 36353 113
refl 36352
law 36355
subst 36354 9 34868 34889 36356
= 1 36353
addS 17 8
law 36359
subst 36358 36352 36349 36360 36356
subst 36351 36352 36325 36357 36361
= 36347 193
refl 36346
law 36364
subst 36363 19 20 4279 36365
subst 36348 36349 36325 36362 36366
addS 18 1
law 36368
subst 36345 36346 36325 36367 36369
intro 36370
gen 36371
mp 36328 36343 36372
gen 36373
gen 36374
mp 24 36323 36375
intro 36376
= 34868 31174
imp 14 36378
all 36379
= 12754 2
ind 14
= 1 25467
refl 2
law 36384
subst 36383 2 1 35825 36385
subst 34551 1 2 36386 12760
mp 36381 36382 36387
s 13
= 1 31177
spec 11 1 4279
spec 10 5 36391
subst 36390 31174 36389 36392 31222
= 34881 193
refl 9
law 36395
subst 36394 8 13 4279 36396
subst 34882 36389 31174 36393 36397
subst 35102 9 31174 36398 34886
intro 36399
gen 36400
mp 36380 36388 36401
gen 36402
mp 16 36377 36403
intro 36404
+ 6 193
s 34868
= 36406 36407
imp 10 36408
all 36409
+ 193 0
= 36411 12755
ind 10
+ 6 0
= 36414 1
subst 35044 1 12754 36338 35066
add0 193
law 36417
subst 36415 193 12755 36416 36418
mp 36412 36413 36419
+ 168 6
= 36421 1
s 7
s 31180
= 36424 1
s 9
s 34881
= 36427 193
refl 36426
law 36429
subst 36428 9 34868 34889 36430
= 36424 193
refl 36423
law 36433
subst 36432 7 9 4279 36434
subst 36425 36426 36407 36431 36435
addS 6 1
law 36437
subst 36422 36423 36407 36436 36438
intro 36439
gen 36440
mp 36410 36420 36441
gen 36442
mp 12 36405 36443
intro 36444
+ 0 193
= 36446 193
imp 3 36447
all 36448
+ 0 0
= 36450 0
ind 3
mp 36451 36452 21983
+ 0 6
= 36454 1
s 2
s 25467
= 36457 193
refl 36456
law 36459
subst 36458 2 1 4279 36460
addS 0 1
law 36462
subst 36455 36456 193 36461 36463
intro 36464
gen 36465
mp 36449 36453 36466
mp 4 36445 36467"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n7) = (n0 + n1))) → ((((∀ n8 : Nat, ((((n0 + n1) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = (n3 * n4)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n0 + n1))) → (((Nat.succ 0) + n7) = (n0 + n1))) ∧ ((∃ n8 : Nat, (((n0 + n1) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n2 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n2 + n5) = (n3 * n4))))))))))) :=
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
