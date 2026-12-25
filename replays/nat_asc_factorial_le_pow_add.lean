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
v n9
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
v n7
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
v n6
+ 104 105
= 103 106
imp 107 9
all 108
imp 109 9
+ 105 1
v n5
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
s 112
+ 139 3
= 140 77
imp 141 9
all 142
imp 143 9
+ 82 112
= 13 145
imp 146 9
all 147
imp 148 9
imp 149 9
imp 144 150
imp 151 9
imp 152 9
imp 71 153
imp 154 9
imp 155 9
imp 22 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
v n14
= 24 165
imp 166 9
all 167
imp 168 9
imp 169 68
all 170
all 171
v n12
s 173
* 174 5
s 175
= 73 176
imp 177 9
all 178
imp 179 9
* 3 176
+ 181 39
= 13 182
imp 183 9
all 184
imp 185 9
imp 186 9
imp 180 187
imp 188 9
imp 189 9
imp 172 190
imp 191 9
imp 192 9
imp 22 193
imp 194 9
imp 195 9
all 196
imp 197 9
imp 198 9
all 199
imp 200 9
v n8
= 24 202
imp 203 9
all 204
imp 205 9
imp 206 68
all 207
all 208
s 32
+ 210 3
s 105
* 212 5
s 213
= 211 214
imp 215 9
all 216
imp 217 9
* 3 214
+ 219 32
= 13 220
imp 221 9
all 222
imp 223 9
imp 224 9
imp 218 225
imp 226 9
imp 227 9
imp 209 228
imp 229 9
imp 230 9
imp 22 231
imp 232 9
imp 233 9
all 234
imp 235 9
imp 236 9
all 237
imp 238 9
* 5 3
* 240 112
= 241 13
imp 242 9
imp 239 243
imp 244 9
imp 245 9
imp 201 246
imp 247 9
imp 248 9
imp 164 249
imp 250 9
imp 251 9
imp 138 252
imp 253 9
imp 254 9
all 255
imp 256 9
imp 257 9
all 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 9
all 264
imp 265 9
imp 136 266
imp 267 9
imp 131 268
imp 269 9
imp 270 9
imp 125 271
imp 272 9
imp 273 9
all 274
imp 275 9
= 32 240
imp 277 9
imp 276 278
imp 279 9
imp 280 9
imp 102 281
imp 282 9
imp 283 9
all 284
imp 285 9
imp 286 9
all 287
imp 288 9
= 24 74
imp 290 9
all 291
imp 292 9
+ 202 74
* 5 294
s 295
+ 296 3
= 297 54
imp 298 9
all 299
imp 300 9
+ 59 295
= 39 302
imp 303 9
all 304
imp 305 9
imp 306 9
imp 301 307
imp 308 9
imp 48 309
imp 293 310
all 311
all 312
* 139 5
s 314
= 211 315
imp 316 9
all 317
imp 318 9
* 3 315
+ 320 32
= 13 321
imp 322 9
all 323
imp 324 9
imp 325 9
imp 319 326
imp 327 9
imp 328 9
imp 313 329
imp 330 9
imp 331 9
imp 22 332
imp 333 9
imp 334 9
all 335
imp 336 9
imp 337 9
all 338
imp 339 9
+ 13 3
= 341 5
imp 342 9
all 343
imp 344 9
imp 340 345
imp 289 346
all 347
all 348
all 349
all 350"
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
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 239 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 372 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 240
imp 1501 89
all 1502
imp 1503 89
+ 494 112
= 1505 902
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 396
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 240
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 372 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 239 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 372 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
imp 1251 1176
imp 1146 1599
imp 1249 1600
imp 1214 1601
imp 1178 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
= 7 0
imp 1611 89
all 1612
imp 1613 89
= 51 0
imp 1614 1615
+ 0 112
= 1617 127
= 169 935
imp 1619 89
all 1620
imp 1621 89
imp 1622 396
all 1623
all 1624
* 1022 5
s 1626
= 1046 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 240
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1625 1641
imp 1642 89
imp 1643 89
imp 372 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 239 359
imp 1653 89
all 1654
imp 1655 89
+ 364 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 399 1665
imp 1666 89
imp 1667 89
imp 372 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
* 59 51
= 1677 17
imp 1678 89
imp 1146 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
imp 1652 1685
imp 1686 89
imp 1687 89
imp 1618 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 97 1702
imp 1703 89
imp 1616 1704
imp 1705 89
all 1706
= 239 0
imp 1708 89
all 1709
imp 1710 89
imp 1711 191
= 2 127
imp 1713 89
all 1714
imp 1715 89
= 1617 494
imp 1676 1272
imp 1718 89
imp 1719 89
imp 1348 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1716 1737
imp 1738 89
imp 1712 1739
imp 1740 89
imp 1590 89
imp 1741 1742
imp 1743 89
imp 1744 89
imp 1676 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 425
all 1754
all 1755
* 5 457
s 1757
+ 1758 1
= 1759 382
imp 1760 89
all 1761
imp 1762 89
+ 387 1757
= 127 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1763 1769
imp 1770 89
imp 307 1771
imp 376 1772
all 1773
all 1774
imp 1775 413
imp 1776 89
imp 1777 89
imp 372 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 425
all 1787
all 1788
* 5 240
s 1790
+ 1791 1
= 1792 382
imp 1793 89
all 1794
imp 1795 89
+ 387 1790
= 127 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 307 1804
imp 376 1805
all 1806
all 1807
imp 1808 573
imp 1809 89
imp 1810 89
imp 372 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
all 1819
* 5 494
s 1821
+ 1822 1
= 1823 382
imp 1824 89
all 1825
imp 1826 89
+ 387 1821
= 127 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
imp 307 1835
imp 895 1836
all 1837
all 1838
imp 1839 973
imp 1840 89
imp 1841 89
imp 372 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 462 1836
all 1851
all 1852
* 112 240
s 1854
+ 1855 1
= 1856 468
imp 1857 89
all 1858
imp 1859 89
+ 473 1854
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 1868 89
imp 1853 1869
imp 1870 89
imp 1871 89
imp 372 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1850 1880
all 1881
all 1882
all 1883
imp 1850 89
all 1885
imp 1886 89
all 1887
all 1888
= 0 0
imp 186 1890
+ 127 112
= 1892 240
= 1046 1224
imp 1894 89
all 1895
imp 1896 89
+ 1229 240
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 89
imp 1221 1906
imp 1907 89
imp 1908 89
imp 372 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 239 1627
imp 1918 89
all 1919
imp 1920 89
+ 1632 127
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
imp 1929 89
imp 1625 1930
imp 1931 89
imp 1932 89
imp 372 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
* 59 0
= 1942 17
imp 1943 89
imp 1146 1944
imp 1945 89
imp 1946 89
imp 1941 1947
imp 1948 89
imp 1949 89
imp 1917 1950
imp 1951 89
imp 1952 89
imp 1893 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 204 1967
imp 1968 89
imp 1891 1969
imp 1970 89
imp 186 1971
all 1972
all 1973
+ 261 17
= 1975 127
imp 1499 1306
imp 1565 1378
imp 1978 89
imp 1979 89
imp 1541 1980
imp 1981 89
imp 1982 89
imp 1506 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1504 1997
imp 1998 89
imp 1977 1999
imp 2000 89
= 1046 238
imp 2002 89
all 2003
imp 2004 89
imp 2005 191
= 239 240
imp 2007 89
all 2008
imp 2009 89
+ 1022 112
= 2011 902
= 169 1085
imp 2013 89
all 2014
imp 2015 89
imp 2016 396
all 2017
all 2018
s 1321
* 2020 5
s 2021
= 239 2022
imp 2023 89
all 2024
imp 2025 89
* 1 2022
+ 2027 127
= 17 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2026 2033
imp 2034 89
imp 2035 89
imp 2019 2036
imp 2037 89
imp 2038 89
imp 372 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 1272
imp 2048 89
imp 2049 89
imp 1541 2050
imp 2051 89
imp 2052 89
imp 2012 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2010 2067
imp 2068 89
imp 2006 2069
imp 2070 89
s 241
+ 2072 1
= 2073 238
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 2011 1222
= 169 1048
imp 2080 89
all 2081
imp 2082 89
imp 2083 396
all 2084
all 2085
s 1514
* 2087 5
s 2088
= 1046 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 240
= 17 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
imp 2102 89
imp 2086 2103
imp 2104 89
imp 2105 89
imp 372 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
+ 240 127
* 59 2115
= 2116 17
imp 2117 89
imp 1146 2118
imp 2119 89
imp 2120 89
imp 2047 2121
imp 2122 89
imp 2123 89
imp 2114 2124
imp 2125 89
imp 2126 89
imp 2079 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 245 2141
imp 2142 89
imp 2078 2143
imp 2144 89
imp 2071 2145
imp 2001 2146
imp 1976 2147
all 2148
all 2149
all 2150
all 2151
all 2152
imp 180 1615
= 1892 127
imp 1941 1682
imp 2156 89
imp 2157 89
imp 1652 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 92 2175
imp 2176 89
imp 2154 2177
imp 2178 89
all 2179
= 239 261
imp 2181 89
all 2182
imp 2183 89
imp 2184 191
= 400 127
imp 2186 89
all 2187
imp 2188 89
+ 458 112
= 2190 494
= 169 1514
imp 2192 89
all 2193
imp 2194 89
imp 2195 396
all 2196
all 2197
s 1187
* 2199 5
s 2200
= 239 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
imp 2214 89
imp 2198 2215
imp 2216 89
imp 2217 89
imp 372 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 1272
imp 2227 89
imp 2228 89
imp 1348 2229
imp 2230 89
imp 2231 89
imp 2191 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2189 2246
imp 2247 89
imp 2185 2248
imp 2249 89
+ 466 1
= 2251 261
imp 2252 89
all 2253
imp 2254 89
imp 2255 216
= 400 238
imp 2257 89
all 2258
imp 2259 89
= 2190 1022
= 1046 2022
imp 2262 89
all 2263
imp 2264 89
+ 2027 240
= 17 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2265 2271
imp 2272 89
imp 2273 89
imp 2019 2274
imp 2275 89
imp 2276 89
imp 372 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2226 2121
imp 2286 89
imp 2287 89
imp 2285 2288
imp 2289 89
imp 2290 89
imp 2261 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2260 2305
imp 2306 89
imp 2256 2307
imp 2308 89
imp 2250 2309
imp 1402 2310
all 2311
all 2312
all 2313
all 2314
imp 1296 89
all 2316
imp 2317 89
all 2318
all 2319
imp 1589 1742
imp 2321 89
imp 2322 89
imp 1495 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
all 2334
all 2335
imp 683 201
imp 117 191
imp 2338 89
imp 2337 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
all 2344
all 2345
imp 2255 191
imp 2285 2229
imp 2348 89
imp 2349 89
imp 2261 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2260 2364
imp 2365 89
imp 2347 2366
imp 2367 89
* 261 5
* 1 168
= 2369 2370
imp 2368 2371
imp 1402 2372
all 2373
all 2374
all 2375
all 2376
= 17 0
imp 1499 2378
* 59 457
= 2380 17
imp 2381 89
imp 1146 2382
imp 2383 89
imp 2384 89
imp 1565 2385
imp 2386 89
imp 2387 89
imp 1541 2388
imp 2389 89
imp 2390 89
imp 1506 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 1504 2405
imp 2406 89
imp 2379 2407
imp 2408 89
imp 2005 1306
imp 2047 1378
imp 2411 89
imp 2412 89
imp 1541 2413
imp 2414 89
imp 2415 89
imp 2012 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2010 2430
imp 2431 89
imp 2410 2432
imp 2433 89
imp 1504 1308
+ 240 1
= 2436 127
imp 2437 89
all 2438
imp 2439 89
imp 2440 191
imp 2441 89
imp 2435 2442
imp 2443 89
* 5 261
= 2445 70
imp 2444 2446
imp 2434 2447
imp 2409 2448
all 2449
all 2450
all 2451
all 2452
all 2453
+ 1036 51
= 169 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 396
all 2460
all 2461
+ 902 51
s 2463
* 2464 5
s 2465
= 239 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 127
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
imp 2462 2480
imp 2481 89
imp 2482 89
imp 372 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
+ 457 51
= 1023 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 191
+ 2492 1
= 2498 494
imp 2499 89
all 2500
imp 2501 89
+ 935 51
+ 2503 112
= 2504 1036
+ 1076 51
= 169 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 396
all 2511
all 2512
+ 1084 51
s 2514
* 2515 5
s 2516
= 239 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 127
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2513 2531
imp 2532 89
imp 2533 89
imp 372 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 1272
imp 2543 89
imp 2544 89
imp 1075 2545
imp 2546 89
imp 2547 89
imp 2505 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2502 2562
imp 2563 89
imp 2497 2564
imp 2565 89
imp 2566 1460
imp 2567 89
imp 2568 89
imp 2491 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
= 135 127
imp 1504 2578
imp 2440 1306
imp 2580 89
imp 2579 2581
imp 2582 89
imp 1458 1742
imp 2584 89
imp 2585 89
imp 1249 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 1590
imp 2583 2595
imp 2577 2596
all 2597
all 2598
all 2599
all 2600
all 2601
imp 2341 627
all 2603
all 2604
all 2605
imp 1853 482
imp 2607 89
imp 2608 89
imp 372 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
* 5 902
s 2618
+ 2619 1
= 2620 382
imp 2621 89
all 2622
imp 2623 89
+ 387 2618
= 127 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 307 2632
imp 498 2633
all 2634
all 2635
imp 2636 517
imp 2637 89
imp 2638 89
imp 372 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
* 1 112
= 5 2648
imp 2649 89
imp 2647 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2617 2655
all 2656
all 2657
all 2658
imp 2636 552
imp 2660 89
imp 2661 89
imp 372 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2647 104
imp 2670 2671
all 2672
all 2673
all 2674
all 2675
= 169 1022
imp 2677 89
all 2678
imp 2679 89
imp 2680 2633
all 2681
all 2682
* 2072 5
s 2684
= 400 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 112
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2698 89
imp 2683 2699
imp 2700 89
imp 2701 89
imp 372 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
* 5 112
= 1 2711
imp 2710 2712
imp 2670 2713
all 2714
all 2715
all 2716
all 2717
+ 458 1
= 2719 240
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
= 2436 457
imp 2725 89
all 2726
imp 2727 89
+ 902 112
= 2729 935
= 1046 1087
imp 2731 89
all 2732
imp 2733 89
+ 1092 240
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 1083 2743
imp 2744 89
imp 2745 89
imp 372 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 239 1516
imp 2755 89
all 2756
imp 2757 89
+ 1521 127
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 1513 2767
imp 2768 89
imp 2769 89
imp 372 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1272
imp 2779 89
imp 2780 89
imp 2754 2781
imp 2782 89
imp 2783 89
imp 2730 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2728 2798
imp 2799 89
imp 2724 2800
imp 2801 89
= 112 59
imp 2803 89
imp 2802 2804
imp 2805 89
imp 2806 89
imp 1941 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2647 108
imp 2815 2816
all 2817
all 2818
all 2819
all 2820
= 428 1892
imp 2822 89
all 2823
imp 2824 89
+ 112 17
= 428 2826
imp 2825 2827
+ 1892 1
= 2829 51
imp 2830 89
all 2831
imp 2832 89
imp 2833 191
imp 2834 89
imp 2828 2835
imp 2836 89
imp 727 1306
= 1312 127
imp 1652 1381
imp 2840 89
imp 2841 89
imp 2839 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 121 2856
imp 2857 89
imp 2838 2858
imp 2859 89
imp 2860 89
imp 2837 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
all 2869
all 2870
= 18 112
imp 1311 2872
imp 132 1306
imp 2874 89
imp 2873 2875
imp 2876 89
imp 1311 680
imp 132 191
imp 2879 89
imp 2878 2880
imp 2881 89
imp 2882 104
imp 2877 2883
all 2884
all 2885
all 2886
all 2887
= 428 2115
imp 2889 89
all 2890
imp 2891 89
imp 2892 2822
+ 2115 1
= 2894 51
imp 2895 89
all 2896
imp 2897 89
imp 2898 191
imp 2899 89
imp 2893 2900
imp 2901 89
= 7 127
imp 2903 89
all 2904
imp 2905 89
imp 2906 2378
= 1505 127
imp 1652 2388
imp 2909 89
imp 2910 89
imp 2908 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 848 2925
imp 2926 89
imp 2907 2927
imp 2928 89
imp 2929 89
imp 2902 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2837 2860
imp 2935 2936
all 2937
all 2938
all 2939
all 2940
imp 2906 1306
imp 1652 1980
imp 2943 89
imp 2944 89
imp 2908 2945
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
imp 2956 89
all 2957
imp 2958 89
imp 848 2959
imp 2960 89
imp 2942 2961
imp 2962 89
imp 2963 89
imp 2902 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 104
imp 2935 2970
all 2971
all 2972
all 2973
all 2974
+ 902 494
= 428 2976
imp 2977 89
all 2978
imp 2979 89
+ 494 457
= 428 2981
imp 2980 2982
+ 2976 1
= 2984 51
imp 2985 89
all 2986
imp 2987 89
imp 2988 191
imp 2989 89
imp 2983 2990
imp 2991 89
= 7 494
imp 2993 89
all 2994
imp 2995 89
imp 2996 1306
+ 494 1
= 2998 5
imp 2999 89
all 3000
imp 3001 89
+ 1036 112
= 3003 127
= 239 1050
imp 3005 89
all 3006
imp 3007 89
+ 1055 127
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3008 3014
imp 3015 89
imp 3016 89
imp 1045 3017
imp 3018 89
imp 3019 89
imp 372 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 1378
imp 3029 89
imp 3030 89
imp 1652 3031
imp 3032 89
imp 3033 89
imp 3004 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3002 3048
imp 3049 89
imp 2997 3050
imp 3051 89
imp 3052 89
imp 2992 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 1460
imp 3059 89
imp 3060 89
imp 1249 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
+ 457 240
= 428 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 2889
+ 3070 1
= 3076 51
imp 3077 89
all 3078
imp 3079 89
imp 3080 191
imp 3081 89
imp 3075 3082
imp 3083 89
= 7 240
imp 3085 89
all 3086
imp 3087 89
imp 3088 1306
= 2436 5
imp 3090 89
all 3091
imp 3092 89
= 2729 127
imp 2778 1378
imp 3095 89
imp 3096 89
imp 1652 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3093 3114
imp 3115 89
imp 3089 3116
imp 3117 89
imp 3118 89
imp 3084 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 1590
imp 1495 3125
imp 3069 3126
all 3127
all 3128
all 3129
all 3130
all 3131
imp 2982 89
all 3133
imp 3134 89
imp 3135 3071
+ 2981 1
= 3137 51
imp 3138 89
all 3139
imp 3140 89
imp 3141 191
imp 3142 89
imp 3136 3143
imp 3144 89
= 7 457
imp 3146 89
all 3147
imp 3148 89
imp 3149 1306
= 1030 5
imp 3151 89
all 3152
imp 3153 89
= 1035 127
imp 1112 1378
imp 3156 89
imp 3157 89
imp 1652 3158
imp 3159 89
imp 3160 89
imp 3155 3161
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
imp 3172 89
all 3173
imp 3174 89
imp 3154 3175
imp 3176 89
imp 3150 3177
imp 3178 89
imp 3179 89
imp 3145 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 2804
imp 3186 89
imp 3187 89
imp 1941 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
= 400 240
imp 3197 89
all 3198
imp 3199 89
imp 3200 191
= 2436 112
imp 3202 89
all 3203
imp 3204 89
= 2729 457
imp 1214 2781
imp 3207 89
imp 3208 89
imp 3206 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3205 3223
imp 3224 89
imp 3201 3225
imp 3226 89
imp 3227 2804
imp 3228 89
imp 3229 89
imp 1941 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 2837 3238
imp 3196 3239
all 3240
all 3241
all 3242
all 3243
imp 201 2341
all 3245
all 3246
all 3247
* 5 2976
s 3249
+ 3250 1
= 3251 382
imp 3252 89
all 3253
imp 3254 89
+ 387 3249
= 127 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 307 3263
imp 498 3264
all 3265
all 3266
imp 3267 517
imp 3268 89
imp 3269 89
imp 372 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
s 3070
+ 3279 1
= 3280 240
imp 3281 89
all 3282
imp 3283 89
imp 3284 191
= 2436 3070
imp 3286 89
all 3287
imp 3288 89
+ 935 902
= 2729 3290
+ 1076 1047
= 169 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 396
all 3297
all 3298
+ 1084 1179
s 3300
* 3301 5
s 3302
= 1046 3303
imp 3304 89
all 3305
imp 3306 89
* 1 3303
+ 3308 240
= 17 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
imp 3316 89
imp 3299 3317
imp 3318 89
imp 3319 89
imp 372 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 2781
imp 3329 89
imp 3330 89
imp 3291 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3289 3345
imp 3346 89
imp 3285 3347
imp 3348 89
imp 3349 2804
imp 3350 89
imp 3351 89
imp 1941 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
s 2981
+ 3361 1
= 3362 457
imp 3363 89
all 3364
imp 3365 89
imp 3366 191
= 1030 2981
imp 3368 89
all 3369
imp 3370 89
+ 1036 935
= 1035 3372
+ 1038 1076
= 169 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 396
all 3379
all 3380
+ 1047 1084
s 3382
* 3383 5
s 3384
= 1046 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 240
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
imp 3398 89
imp 3381 3399
imp 3400 89
imp 3401 89
imp 372 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 1437
imp 3411 89
imp 3412 89
imp 3373 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3371 3427
imp 3428 89
imp 3367 3429
imp 3430 89
imp 3431 1460
imp 3432 89
imp 3433 89
imp 1249 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
* 5 3290
s 3443
+ 3444 1
= 3445 382
imp 3446 89
all 3447
imp 3448 89
+ 387 3443
= 127 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 307 3457
imp 1116 3458
all 3459
all 3460
imp 3461 1135
imp 3462 89
imp 3463 89
imp 372 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 121
imp 3442 3473
s 2976
+ 3475 1
= 3476 494
imp 3477 89
all 3478
imp 3479 89
imp 3480 191
= 2998 2976
imp 3482 89
all 3483
imp 3484 89
+ 1179 1036
= 3003 3486
v n16
+ 3488 1038
= 169 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 396
all 3494
all 3495
s 3292
* 3497 5
s 3498
= 1046 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 240
= 17 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3503 3510
imp 3511 89
imp 3512 89
imp 3496 3513
imp 3514 89
imp 3515 89
imp 372 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3028 1272
imp 3525 89
imp 3526 89
imp 3524 3527
imp 3528 89
imp 3529 89
imp 3487 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3485 3544
imp 3545 89
imp 3481 3546
imp 3547 89
imp 3548 2804
imp 3549 89
imp 3550 89
imp 1372 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
* 5 3372
s 3560
+ 3561 1
= 3562 382
imp 3563 89
all 3564
imp 3565 89
+ 387 3560
= 127 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 307 3574
imp 1622 3575
all 3576
all 3577
= 400 1627
imp 3579 89
all 3580
imp 3581 89
+ 1632 112
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 3578 3591
imp 3592 89
imp 3593 89
imp 372 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 108
imp 3559 3603
all 3604
s 3290
+ 3606 1
= 3607 240
imp 3608 89
all 3609
imp 3610 89
imp 3611 191
= 2436 3290
imp 3613 89
all 3614
imp 3615 89
= 2729 3300
v n17
+ 3618 3488
= 169 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 396
all 3624
all 3625
s 3374
* 3627 5
s 3628
= 1046 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 240
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
imp 3642 89
imp 3626 3643
imp 3644 89
imp 3645 89
imp 372 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 2781
imp 3655 89
imp 3656 89
imp 3617 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3616 3671
imp 3672 89
imp 3612 3673
imp 3674 89
imp 3675 2804
imp 3676 89
imp 3677 89
imp 1941 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
* 5 3486
s 3687
+ 3688 1
= 3689 382
imp 3690 89
all 3691
imp 3692 89
+ 387 3687
= 127 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 307 3701
imp 498 3702
all 3703
all 3704
imp 3705 517
imp 3706 89
imp 3707 89
imp 372 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 108
imp 3686 3717
all 3718
all 3719
hyp
spec 2820 2826 3721
spec 3720 17 3722
spec 3605 5 3723
spec 3474 1 3724
+ 127 51
+ 3726 112
= 428 3727
imp 3728 89
all 3729
imp 3730 89
+ 51 2826
+ 112 51
+ 3733 17
= 3732 3734
imp 3731 3735
+ 3727 1
= 3737 51
imp 3738 89
all 3739
imp 3740 89
= 2826 0
imp 3741 3742
imp 3743 89
imp 3736 3744
imp 3745 89
+ 494 51
+ 3747 457
= 428 3748
imp 3749 89
all 3750
imp 3751 89
+ 2492 240
= 428 3753
imp 3752 3754
+ 3748 1
= 3756 51
imp 3757 89
all 3758
imp 3759 89
imp 3760 191
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 3180
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 2804
imp 3770 89
imp 3771 89
imp 1941 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
+ 2463 494
= 428 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 3749
+ 3781 1
= 3787 51
imp 3788 89
all 3789
imp 3790 89
imp 3791 191
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 3053
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 1460
imp 3801 89
imp 3802 89
imp 1249 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
+ 240 51
+ 3812 127
= 428 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 3728
+ 3813 1
= 3819 51
imp 3820 89
all 3821
imp 3822 89
imp 3823 191
imp 3824 89
imp 3818 3825
imp 3826 89
= 400 457
imp 3828 89
all 3829
imp 3830 89
imp 3831 191
= 1030 112
imp 3833 89
all 3834
imp 3835 89
= 1035 457
imp 1214 1437
imp 3838 89
imp 3839 89
imp 3837 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3836 3854
imp 3855 89
imp 3832 3856
imp 3857 89
imp 3858 1460
imp 3859 89
imp 3860 89
imp 1249 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3827 3869
imp 3811 3870
+ 2503 902
= 428 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 3782
+ 3872 1
= 3878 51
imp 3879 89
all 3880
imp 3881 89
imp 3882 191
imp 3883 89
imp 3877 3884
imp 3885 89
= 7 902
imp 3887 89
all 3888
imp 3889 89
imp 3890 1306
+ 902 1
= 3892 5
imp 3893 89
all 3894
imp 3895 89
+ 1179 112
= 3897 127
= 169 3488
imp 3899 89
all 3900
imp 3901 89
imp 3902 396
all 3903
all 3904
s 1076
* 3906 5
s 3907
= 239 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 127
= 17 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
imp 3921 89
imp 3905 3922
imp 3923 89
imp 3924 89
imp 372 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 1378
imp 3934 89
imp 3935 89
imp 1652 3936
imp 3937 89
imp 3938 89
imp 3898 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3896 3953
imp 3954 89
imp 3891 3955
imp 3956 89
imp 3957 89
imp 3886 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 2804
imp 3964 89
imp 3965 89
imp 1372 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3754 89
all 3975
imp 3976 89
imp 3977 3814
+ 3753 1
= 3979 51
imp 3980 89
all 3981
imp 3982 89
imp 3983 191
imp 3984 89
imp 3978 3985
imp 3986 89
= 400 494
imp 3988 89
all 3989
imp 3990 89
imp 3991 191
= 2998 112
imp 3993 89
all 3994
imp 3995 89
= 3003 457
imp 1214 3527
imp 3998 89
imp 3999 89
imp 3997 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3996 4014
imp 4015 89
imp 3992 4016
imp 4017 89
imp 4018 2804
imp 4019 89
imp 4020 89
imp 1372 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 3987 4029
imp 3974 4030
all 4031
+ 2455 457
= 428 4033
imp 4034 89
all 4035
imp 4036 89
+ 2503 240
= 428 4038
imp 4037 4039
+ 4033 1
= 4041 51
imp 4042 89
all 4043
imp 4044 89
imp 4045 191
imp 4046 89
imp 4040 4047
imp 4048 89
imp 4049 3180
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 2804
imp 4055 89
imp 4056 89
imp 1941 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
+ 3747 112
= 428 4066
imp 4067 89
all 4068
imp 4069 89
+ 2492 17
= 428 4071
imp 4070 4072
+ 4066 1
= 4074 51
imp 4075 89
all 4076
imp 4077 89
imp 4078 191
imp 4079 89
imp 4073 4080
imp 4081 89
imp 4082 3238
imp 4065 4083
all 4084
all 4085
spec 3243 3733 3721
spec 4086 17 4087
spec 4032 5 4088
spec 3871 2826 4089
mp 3780 4090 3721
imp 3728 3827
= 8 3813
= 25 3753
imp 4094 89
all 4095
imp 4096 89
imp 4097 4093
= 3979 17
imp 4099 89
all 4100
imp 4101 89
imp 4102 191
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4093 4106
all 4107
spec 3247 3734 3721
spec 4108 51 4109
spec 4092 2826 4110
+ 51 1892
= 4112 1
+ 17 112
+ 51 4114
= 1 3727
= 3727 1
+ 51 112
+ 4118 17
+ 51 127
+ 4120 112
= 4121 1
= 4112 428
+ 1 127
= 128 4124
spec 15 112 3721
spec 4125 17 4126
refl 3732
law 4128
subst 4123 2826 4114 4127 4129
+ 4120 1
+ 51 128
= 4131 4132
+ 51 5
+ 4134 1
+ 51 8
= 4135 4136
all 4137
spec 23 51 3721
spec 4138 112 4139
spec 4133 17 4140
subst 4122 3732 4115 4130 4141
+ 1 112
= 3727 4143
spec 4125 51 4126
refl 3734
law 4146
subst 4144 3733 4118 4145 4147
subst 4117 4119 4115 4142 4148
subst 4116 3734 4115 4149 4147
subst 4113 4115 3734 4150 4130
mp 3735 4111 4151
mp 3746 4091 4152
mp 3360 3725 4153
mp 3278 4154 3721
intro 4155
intro 4156
gen 4157
gen 4158
gen 4159
gen 4160
intro 4161
imp 2882 89
all 4163
= 25 240
imp 4165 89
all 4166
imp 4167 89
imp 4168 669
= 2436 17
imp 4170 89
all 4171
imp 4172 89
imp 4173 191
imp 4174 89
imp 4169 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
spec 2345 17 3721
spec 4180 5 4181
= 25 18
= 13 42
= 5 17
imp 4184 4185
spec 46 1 3721
spec 45 5 4187
spec 4186 17 4188
= 135 1
= 1 2826
refl 18
law 4192
subst 4191 18 112 3721 4193
mp 2878 3721 3721
intro 4195
intro 4196
mp 2881 3721 4197
intro 4198
dne 4199
spec 1309 5 3721
mp 2872 4201 3721
intro 4202
mp 1311 4200 4203
subst 4190 112 18 4194 4204
mp 4183 4189 4205
subst 2444 1 5 4206 3721
mp 2877 3721 4207
intro 4208
gen 4209
mp 4164 4182 4210
intro 4211
dne 4212
intro 4213
gen 4214
gen 4215
gen 4216
mp 3248 4162 4217
intro 4218
imp 1146 89
all 4220
spec 1017 17 3721
= 239 457
imp 4223 89
all 4224
imp 4225 89
imp 4226 191
= 1030 127
imp 4228 89
all 4229
imp 4230 89
= 1035 494
imp 1348 1437
imp 4233 89
imp 4234 89
imp 4232 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4231 4249
imp 4250 89
imp 4227 4251
imp 4252 89
imp 4253 1460
imp 4254 89
imp 4255 89
imp 1249 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 3185 89
all 4265
= 428 2729
imp 4267 89
all 4268
imp 4269 89
+ 494 17
= 428 4271
imp 4270 4272
+ 2729 1
= 4274 51
imp 4275 89
all 4276
imp 4277 89
imp 4278 191
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 2861
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
spec 2870 127 3721
spec 4290 112 4291
= 1046 494
imp 4293 89
all 4294
imp 4295 89
imp 4296 191
= 2998 240
imp 4298 89
all 4299
imp 4300 89
= 3003 902
imp 1541 3527
imp 4303 89
imp 4304 89
imp 4302 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4301 4319
imp 4320 89
imp 4297 4321
imp 4322 89
= 240 59
imp 4324 89
imp 4323 4325
imp 4326 89
imp 4327 89
imp 1372 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
= 127 70
imp 4337 89
imp 4253 4338
imp 4339 89
imp 4340 89
imp 1917 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
spec 4334 5 3721
spec 4344 1 3721
mp 1941 3721 3721
+ 51 17
= 4350 2115
imp 3074 4351
imp 3080 2378
imp 4353 89
imp 4352 4354
imp 4355 89
imp 2996 2378
imp 3028 2385
imp 4358 89
imp 4359 89
imp 1652 4360
imp 4361 89
imp 4362 89
imp 3004 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 3002 4377
imp 4378 89
imp 4357 4379
imp 4380 89
imp 4381 89
imp 2992 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 3145 3179
imp 4387 4388
= 428 3290
imp 4390 89
all 4391
imp 4392 89
imp 4393 2977
+ 3290 1
= 4395 51
imp 4396 89
all 4397
imp 4398 89
imp 4399 191
imp 4400 89
imp 4394 4401
imp 4402 89
imp 3890 2378
imp 3933 2385
imp 4405 89
imp 4406 89
imp 1652 4407
imp 4408 89
imp 4409 89
imp 3898 4410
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
imp 4421 89
all 4422
imp 4423 89
imp 3896 4424
imp 4425 89
imp 4404 4426
imp 4427 89
imp 4428 89
imp 4403 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 2992 3052
imp 4434 4435
all 4436
+ 1036 127
= 428 4438
imp 4439 89
all 4440
imp 4441 89
= 428 1035
imp 4442 4443
+ 4438 1
= 4445 51
imp 4446 89
all 4447
imp 4448 89
imp 4449 191
imp 4450 89
imp 4444 4451
imp 4452 89
imp 4453 2930
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4443 89
all 4459
imp 4460 89
+ 902 17
= 428 4462
imp 4461 4463
+ 1035 1
= 4465 51
imp 4466 89
all 4467
imp 4468 89
imp 4469 191
imp 4470 89
imp 4464 4471
imp 4472 89
imp 4473 2860
imp 4458 4474
all 4475
all 4476
spec 2940 240 3721
spec 4477 127 4478
spec 4437 1 4479
spec 4389 17 4480
mp 3185 4481 3721
mp 4356 4482 3721
mp 3227 3721 4483
imp 4403 3958
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 4325
imp 4490 89
imp 4491 89
imp 1372 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
= 428 3372
imp 4501 89
all 4502
imp 4503 89
imp 4504 4390
+ 3372 1
= 4506 51
imp 4507 89
all 4508
imp 4509 89
imp 4510 191
imp 4511 89
imp 4505 4512
imp 4513 89
= 7 935
imp 4515 89
all 4516
imp 4517 89
imp 4518 1306
+ 935 1
= 4520 5
imp 4521 89
all 4522
imp 4523 89
+ 1084 112
= 4525 127
= 169 3618
imp 4527 89
all 4528
imp 4529 89
imp 4530 396
all 4531
all 4532
s 1038
* 4534 5
s 4535
= 239 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 127
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
imp 4533 4550
imp 4551 89
imp 4552 89
imp 372 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 1378
imp 4562 89
imp 4563 89
imp 1652 4564
imp 4565 89
imp 4566 89
imp 4526 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4524 4581
imp 4582 89
imp 4519 4583
imp 4584 89
imp 4585 89
imp 4514 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
= 457 59
imp 4592 89
imp 4591 4593
imp 4594 89
imp 4595 89
imp 1565 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 3058 4337
imp 1917 4605
imp 4604 4606
= 428 3486
imp 4608 89
all 4609
imp 4610 89
imp 4611 4501
+ 3486 1
= 4613 51
imp 4614 89
all 4615
imp 4616 89
imp 4617 191
imp 4618 89
imp 4612 4619
imp 4620 89
= 7 1036
imp 4622 89
all 4623
imp 4624 89
imp 4625 1306
+ 1036 1
= 4627 5
imp 4628 89
all 4629
imp 4630 89
+ 1047 112
= 4632 127
v n18
= 169 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 396
all 4639
all 4640
s 3488
* 4642 5
s 4643
= 239 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 127
= 17 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
imp 4657 89
imp 4641 4658
imp 4659 89
imp 4660 89
imp 372 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 1378
imp 4670 89
imp 4671 89
imp 1652 4672
imp 4673 89
imp 4674 89
imp 4633 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4631 4689
imp 4690 89
imp 4626 4691
imp 4692 89
imp 4693 89
imp 4621 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
= 494 59
imp 4700 89
imp 4699 4701
imp 4702 89
imp 4703 89
imp 2778 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4489 4324
imp 1372 4713
imp 4712 4714
all 4715
= 428 3300
imp 4717 89
all 4718
imp 4719 89
imp 4720 4608
+ 3300 1
= 4722 51
imp 4723 89
all 4724
imp 4725 89
imp 4726 191
imp 4727 89
imp 4721 4728
imp 4729 89
= 7 1179
imp 4731 89
all 4732
imp 4733 89
imp 4734 1306
+ 1179 1
= 4736 5
imp 4737 89
all 4738
imp 4739 89
+ 1076 112
= 4741 127
v n19
= 169 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 396
all 4748
all 4749
s 3618
* 4751 5
s 4752
= 239 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 127
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 89
imp 4750 4767
imp 4768 89
imp 4769 89
imp 372 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 1378
imp 4779 89
imp 4780 89
imp 1652 4781
imp 4782 89
imp 4783 89
imp 4742 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4740 4798
imp 4799 89
imp 4735 4800
imp 4801 89
imp 4802 89
imp 4730 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 1460
imp 4809 89
imp 4810 89
imp 1112 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4591 1590
imp 1565 4820
imp 4819 4821
all 4822
all 4823
+ 1047 494
= 428 4825
imp 4826 89
all 4827
imp 4828 89
+ 1084 457
= 428 4830
imp 4829 4831
+ 4825 1
= 4833 51
imp 4834 89
all 4835
imp 4836 89
imp 4837 191
imp 4838 89
imp 4832 4839
imp 4840 89
imp 4841 3053
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 1460
imp 4847 89
imp 4848 89
imp 1249 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
+ 1179 240
= 428 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 4439
+ 4858 1
= 4864 51
imp 4865 89
all 4866
imp 4867 89
imp 4868 191
imp 4869 89
imp 4863 4870
imp 4871 89
imp 4872 3119
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 1590
imp 1495 4878
imp 4857 4879
all 4880
all 4881
all 4882
spec 3131 240 3721
spec 4883 127 4884
spec 4824 112 4885
spec 4716 5 4886
spec 4607 1 4887
mp 4500 4888 3721
mp 1941 4889 3721
mp 3185 4890 3721
mp 2803 4484 4891
intro 4892
mp 3229 4349 4893
intro 4894
mp 3232 4348 4895
intro 4896
mp 4346 4347 4897
intro 4898
mp 4336 3721 4899
intro 4900
gen 4901
mp 4266 4292 4902
intro 4903
dne 4904
mp 4264 3721 4905
intro 4906
gen 4907
mp 4221 4222 4908
intro 4909
dne 4910
intro 4911
intro 4912
gen 4913
gen 4914
gen 4915
gen 4916
mp 3244 4219 4917
intro 4918
= 112 69
= 127 657
= 240 1
* 127 112
= 64 4923
= 1 17
= 2719 1224
imp 4926 89
all 4927
imp 4928 89
+ 1229 457
= 17 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4929 4935
imp 4936 89
imp 4937 89
imp 1221 4938
imp 4939 89
imp 4940 89
imp 372 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
= 400 1189
imp 4950 89
all 4951
imp 4952 89
+ 1194 112
= 17 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4953 4959
imp 4960 89
imp 4961 89
imp 1186 4962
imp 4963 89
imp 4964 89
imp 372 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
= 17 1
imp 4973 4974
imp 1214 4975
= 400 1323
imp 4977 89
all 4978
imp 4979 89
+ 1328 112
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4980 4986
imp 4987 89
imp 4988 89
imp 1320 4989
imp 4990 89
imp 4991 89
imp 372 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 104
imp 1565 5001
all 5002
spec 567 240 3721
spec 5003 5 5004
spec 4976 112 5005
mp 1249 5006 3721
mp 4949 5007 3721
refl 5
law 5009
subst 4925 5 112 5008 5010
* 127 1
= 5012 4923
= 1 5
= 112 0
imp 2996 5015
* 59 494
= 5017 17
imp 5018 89
imp 1146 5019
imp 5020 89
imp 5021 89
imp 3028 5022
imp 5023 89
imp 5024 89
imp 1652 5025
imp 5026 89
imp 5027 89
imp 3004 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 3002 5042
imp 5043 89
imp 5016 5044
imp 5045 89
imp 5046 89
imp 2992 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 4489 104
imp 4434 5053
imp 4518 2378
imp 4561 2385
imp 5056 89
imp 5057 89
imp 1652 5058
imp 5059 89
imp 5060 89
imp 4526 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 4524 5075
imp 5076 89
imp 5055 5077
imp 5078 89
imp 5079 89
imp 4514 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 4591 104
imp 5085 5086
all 5087
+ 1179 127
= 428 5089
imp 5090 89
all 5091
imp 5092 89
= 428 3003
imp 5093 5094
+ 5089 1
= 5096 51
imp 5097 89
all 5098
imp 5099 89
imp 5100 191
imp 5101 89
imp 5095 5102
imp 5103 89
imp 5104 2930
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5104 2964
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 104
imp 5109 5115
all 5116
all 5117
spec 2974 457 3721
spec 5118 240 5119
spec 5088 1 5120
spec 5054 17 5121
mp 3058 5122 3721
mp 5052 5123 3721
refl 1
law 5125
subst 5014 1 17 5124 5126
refl 657
law 5128
subst 5013 17 1 5127 5129
subst 4924 112 5 5011 5130
subst 4922 59 657 5131 3721
intro 5132
mp 1459 3721 3721
intro 5134
intro 5135
mp 3059 3721 5136
intro 5137
dne 5138
mp 1459 5133 5139
intro 5140
mp 3058 3721 3721
intro 5142
intro 5143
mp 3059 3721 5144
intro 5145
dne 5146
mp 3058 5141 5147
intro 5148
mp 3060 3721 3721
intro 5150
intro 5151
mp 3062 3721 5152
intro 5153
dne 5154
mp 3060 5149 5155
intro 5156
mp 1249 3721 3721
intro 5158
intro 5159
mp 3062 3721 5160
intro 5161
dne 5162
mp 1249 5157 5163
intro 5164
mp 3063 5165 3721
mp 4921 3721 5166
intro 5167
gen 5168
mp 3065 3721 5169
intro 5170
dne 5171
mp 4920 3721 5172
intro 5173
gen 5174
mp 3068 3721 5175
intro 5176
dne 5177
intro 5178
intro 5179
intro 5180
gen 5181
gen 5182
gen 5183
gen 5184
gen 5185
mp 3132 4919 5186
intro 5187
imp 800 5015
= 2729 240
imp 2778 5022
imp 5191 89
imp 5192 89
imp 1917 5193
imp 5194 89
imp 5195 89
imp 5190 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 4173 5210
imp 5211 89
imp 5189 5212
imp 5213 89
imp 800 191
imp 1917 2781
imp 5216 89
imp 5217 89
imp 5190 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 4173 5232
imp 5233 89
imp 5215 5234
imp 5235 89
= 112 1
imp 5236 5237
imp 5214 5238
imp 3831 1306
imp 1214 3158
imp 5241 89
imp 5242 89
imp 3837 5243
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
imp 3836 5257
imp 5258 89
imp 5240 5259
imp 5260 89
imp 3858 104
imp 5261 5262
all 5263
spec 1432 1 3721
spec 1431 112 5265
spec 5264 17 5266
spec 5239 5 5267
mp 2929 5268 3721
imp 3088 2378
imp 2778 2385
imp 5271 89
imp 5272 89
imp 1652 5273
imp 5274 89
imp 5275 89
imp 3094 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 3093 5290
imp 5291 89
imp 5270 5292
imp 5293 89
imp 5294 89
imp 3084 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 3149 5015
imp 1112 5022
imp 5302 89
imp 5303 89
imp 1652 5304
imp 5305 89
imp 5306 89
imp 3155 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 3154 5321
imp 5322 89
imp 5301 5323
imp 5324 89
imp 5325 89
imp 3145 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 3084 5294
imp 5331 5332
all 4389
+ 935 127
= 428 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 4267
+ 5335 1
= 5341 51
imp 5342 89
all 5343
imp 5344 89
imp 5345 191
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 2930
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 4282 2860
imp 5354 5355
all 5356
all 5357
spec 2940 127 3721
spec 5358 112 5359
spec 5334 5 5360
spec 5333 1 5361
mp 5300 5362 3721
mp 2902 5363 3721
mp 2963 5269 5364
intro 5365
mp 2929 3721 3721
intro 5367
intro 5368
mp 2931 3721 5369
intro 5370
dne 5371
mp 2929 5366 5372
intro 5373
mp 2902 3721 3721
intro 5375
intro 5376
mp 2931 3721 5377
intro 5378
dne 5379
mp 2902 5374 5380
intro 5381
mp 2932 5382 3721
mp 37 3721 5383
intro 5384
gen 5385
mp 2934 3721 5386
intro 5387
dne 5388
intro 5389
intro 5390
gen 5391
gen 5392
gen 5393
gen 5394
mp 2975 5188 5395
intro 5396
= 169 127
imp 5398 89
all 5399
imp 5400 89
imp 5401 2378
= 128 17
imp 5403 89
all 5404
imp 5405 89
= 1505 240
imp 1917 2388
imp 5408 89
imp 5409 89
imp 5407 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5406 5424
imp 5425 89
imp 5402 5426
imp 5427 89
imp 3088 5015
imp 1652 5193
imp 5430 89
imp 5431 89
imp 3094 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 3093 5446
imp 5447 89
imp 5429 5448
imp 5449 89
= 4134 1892
imp 2892 5451
imp 2898 1306
imp 5453 89
imp 5452 5454
imp 5455 89
= 4134 2115
imp 3074 5457
imp 3080 1306
imp 5459 89
imp 5458 5460
imp 5461 89
imp 3084 104
imp 5462 5463
= 4134 3070
imp 3135 5465
imp 3141 1306
imp 5467 89
imp 5466 5468
imp 5469 89
imp 3145 104
imp 5470 5471
all 5472
= 113 2976
imp 5474 89
all 5475
imp 5476 89
= 18 2981
imp 5477 5478
= 2984 112
imp 5480 89
all 5481
imp 5482 89
imp 5483 1306
imp 5484 89
imp 5479 5485
imp 5486 89
= 25 2981
imp 5477 5488
imp 5483 191
imp 5490 89
imp 5489 5491
imp 5492 89
imp 5493 104
imp 5487 5494
all 5495
all 5496
spec 2887 1892 3721
spec 5497 51 5498
spec 5473 1 5499
spec 5464 5 5500
mp 2902 5501 3721
mp 5456 5502 3721
subst 5450 1 5 5503 3721
intro 5504
mp 2929 5505 5372
intro 5506
mp 2902 5507 5380
intro 5508
mp 2932 5509 3721
mp 5428 3721 5510
intro 5511
gen 5512
mp 2934 3721 5513
intro 5514
dne 5515
intro 5516
intro 5517
gen 5518
gen 5519
gen 5520
gen 5521
mp 2941 5397 5522
intro 5523
imp 132 89
= 18 25
= 4143 13
= 112 5
imp 5527 5528
all 5529
spec 46 5 3721
spec 5530 1 5531
spec 44 17 5532
= 2826 1
= 1 135
imp 3093 89
= 8 240
imp 5537 89
all 5538
imp 5539 89
imp 5536 5540
spec 206 112 3721
spec 5541 17 5542
mp 5525 5543 3721
mp 1311 4200 5544
refl 25
law 5546
subst 5535 25 112 5545 5547
mp 2873 3721 3721
intro 5549
intro 5550
mp 2876 3721 5551
intro 5552
dne 5553
mp 1311 5554 5544
subst 5534 112 25 5548 5555
mp 5526 5533 5556
mp 104 3721 5557
intro 5558
mp 2879 3721 3721
intro 5560
intro 5561
mp 2881 3721 5562
intro 5563
dne 5564
mp 132 5565 3721
subst 5014 1 0 5566 5126
mp 2874 3721 3721
intro 5568
intro 5569
mp 2876 3721 5570
intro 5571
dne 5572
mp 132 5573 3721
subst 4974 0 1 5567 5574
mp 104 3721 5575
intro 5576
mp 5525 5559 5577
intro 5578
dne 5579
intro 5580
intro 5581
gen 5582
gen 5583
gen 5584
gen 5585
mp 2888 5524 5586
intro 5587
imp 2827 89
all 5589
imp 5590 89
= 428 18
imp 5591 5592
+ 2826 1
= 5594 51
imp 5595 89
all 5596
imp 5597 89
imp 5598 191
imp 5599 89
imp 5593 5600
imp 5601 89
imp 5602 89
all 5603
= 25 1892
imp 5605 89
all 5606
imp 5607 89
= 8 2826
imp 5608 5609
= 2829 17
imp 5611 89
all 5612
imp 5613 89
imp 5614 191
imp 5615 89
imp 5610 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
spec 2345 8 3721
spec 5621 51 5622
imp 2969 89
all 5624
imp 5625 89
imp 952 191
= 1312 240
imp 1917 1406
imp 5629 89
imp 5630 89
imp 5628 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 117 5645
imp 5646 89
imp 5627 5647
imp 5648 89
imp 5649 89
all 5650
spec 2319 1 3721
spec 2318 5 5652
imp 3124 89
all 5654
imp 5655 89
spec 5654 1 3721
= 4134 2826
imp 2825 5658
imp 2833 1306
imp 5660 89
imp 5659 5661
imp 5662 89
imp 5663 5650
imp 5664 89
spec 2967 5 3721
mp 5663 3721 3721
mp 5649 5667 3721
intro 5668
mp 5665 5666 5669
intro 5670
mp 2969 5657 5671
intro 5672
mp 5656 3721 5673
intro 5674
gen 5675
mp 5651 5653 5676
intro 5677
dne 5678
mp 5626 3721 5679
intro 5680
gen 5681
mp 5604 5623 5682
intro 5683
dne 5684
gen 5685
gen 5686
mp 2871 5588 5687
intro 5688
= 169 1187
imp 5690 89
all 5691
imp 5692 89
imp 5693 396
all 5694
all 5695
s 1022
* 5697 5
s 5698
= 239 5699
imp 5700 89
all 5701
imp 5702 89
* 1 5699
+ 5704 127
= 17 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5703 5710
imp 5711 89
imp 5712 89
imp 5696 5713
imp 5714 89
imp 5715 89
imp 372 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
= 2719 241
imp 5725 89
all 5726
imp 5727 89
imp 5728 191
= 1046 457
imp 5730 89
all 5731
imp 5732 89
+ 1222 112
= 5734 935
= 239 2089
imp 5736 89
all 5737
imp 5738 89
+ 2094 127
= 17 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
imp 5747 89
imp 2086 5748
imp 5749 89
imp 5750 89
imp 372 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 1272
imp 5760 89
imp 5761 89
imp 2754 5762
imp 5763 89
imp 5764 89
imp 5735 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5733 5779
imp 5780 89
imp 5729 5781
imp 5782 89
imp 5783 2804
imp 5784 89
imp 5785 89
imp 5724 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 2710 108
imp 5794 5795
all 5796
all 5797
imp 2819 5798
all 5799
= 1046 0
imp 5801 89
all 5802
imp 5803 89
imp 5804 191
= 2 240
imp 5806 89
all 5807
imp 5808 89
= 1617 902
imp 1541 1720
imp 5811 89
imp 5812 89
imp 5810 5813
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
imp 5809 5827
imp 5828 89
imp 5805 5829
imp 5830 89
imp 5831 2804
imp 5832 89
imp 5833 89
imp 1676 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 376 1836
all 5843
all 5844
imp 5845 413
imp 5846 89
imp 5847 89
imp 372 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 108
imp 5842 5857
all 5858
all 5859
ind 2819
imp 4974 121
spec 110 5 3721
spec 5862 1 5863
imp 376 2633
all 5865
all 5866
imp 5867 413
imp 5868 89
imp 5869 89
imp 372 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 425
spec 1788 17 3721
spec 5879 1 5880
mp 5856 5881 3721
subst 5014 1 51 5882 5126
= 2719 0
imp 5884 89
all 5885
imp 5886 89
imp 5887 191
= 2 457
imp 5889 89
all 5890
imp 5891 89
= 1617 935
imp 2754 1720
imp 5894 89
imp 5895 89
imp 5893 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5892 5910
imp 5911 89
imp 5888 5912
imp 5913 89
imp 5914 1742
imp 5915 89
imp 5916 89
imp 1676 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 425
spec 1755 17 3721
spec 5926 5 5927
mp 5842 5928 3721
subst 4974 51 1 5883 5929
mp 104 5864 5930
intro 5931
intro 5932
gen 5933
gen 5934
mp 5860 5861 5935
* 5 935
s 5937
+ 5938 1
= 5939 382
imp 5940 89
all 5941
imp 5942 89
+ 387 5937
= 127 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 307 5951
imp 1116 5952
all 5953
all 5954
imp 5955 1135
imp 5956 89
imp 5957 89
imp 372 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
* 5 1036
s 5969
+ 5970 1
= 5971 382
imp 5972 89
all 5973
imp 5974 89
+ 387 5969
= 127 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5975 5981
imp 5982 89
imp 307 5983
imp 895 5984
all 5985
all 5986
imp 5987 973
imp 5988 89
imp 5989 89
imp 372 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
spec 1888 112 3721
spec 6001 17 6002
+ 1222 1
= 6004 494
imp 6005 89
all 6006
imp 6007 89
imp 6008 191
= 2998 902
imp 6010 89
all 6011
imp 6012 89
= 3003 1179
= 1046 3908
imp 6015 89
all 6016
imp 6017 89
+ 3913 240
= 17 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 6026 89
imp 3905 6027
imp 6028 89
imp 6029 89
imp 372 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 3527
imp 6039 89
imp 6040 89
imp 6014 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6013 6055
imp 6056 89
imp 6009 6057
imp 6058 89
imp 6059 1742
imp 6060 89
imp 6061 89
imp 1372 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
+ 1187 1
= 6073 127
imp 6074 89
all 6075
imp 6076 89
imp 6077 191
= 128 935
imp 6079 89
all 6080
imp 6081 89
= 1505 1084
= 1046 4536
imp 6084 89
all 6085
imp 6086 89
+ 4541 240
= 17 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6087 6093
imp 6094 89
imp 6095 89
imp 4533 6096
imp 6097 89
imp 6098 89
imp 372 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 1568
imp 6108 89
imp 6109 89
imp 6083 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6082 6124
imp 6125 89
imp 6078 6126
imp 6127 89
imp 6128 1742
imp 6129 89
imp 6130 89
imp 1495 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
spec 2335 127 3721
spec 6142 112 6143
imp 1034 2725
= 2998 457
imp 6146 89
all 6147
imp 6148 89
imp 6149 191
imp 6150 89
imp 6145 6151
imp 6152 89
imp 6153 89
all 6154
= 25 902
imp 6156 89
all 6157
imp 6158 89
= 8 494
imp 6159 6160
= 3892 17
imp 6162 89
all 6163
imp 6164 89
imp 6165 191
imp 6166 89
imp 6161 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
spec 2345 240 3721
spec 6172 127 6173
* 5 17
+ 6175 1
= 6176 127
imp 6177 89
all 6178
imp 6179 89
= 2436 6175
imp 6181 89
all 6182
imp 6183 89
* 17 112
= 1030 6185
imp 6186 89
all 6187
imp 6188 89
+ 6185 1
= 6190 5
imp 6191 89
all 6192
imp 6193 89
imp 6194 3154
imp 6189 6195
= 2998 17
imp 6197 89
all 6198
imp 6199 89
imp 108 3002
imp 6200 6201
all 6202
spec 125 127 3721
spec 6203 64 6204
spec 6196 112 6205
= 127 64
imp 4922 3154
spec 110 127 3721
spec 6208 64 6209
= 6073 902
imp 6211 89
all 6212
imp 6213 89
imp 6214 191
= 3892 935
imp 6216 89
all 6217
imp 6218 89
= 3897 1084
imp 3933 1272
imp 6221 89
imp 6222 89
imp 6107 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6219 6240
imp 6241 89
imp 6215 6242
imp 6243 89
imp 6244 2804
imp 6245 89
imp 6246 89
imp 1565 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
= 169 2514
imp 6256 89
all 6257
imp 6258 89
imp 6259 396
all 6260
all 6261
s 2455
* 6263 5
s 6264
= 239 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 127
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
imp 6278 89
imp 6262 6279
imp 6280 89
imp 6281 89
imp 372 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
= 6073 2463
imp 6291 89
all 6292
imp 6293 89
imp 6294 191
+ 2463 1
= 6296 935
imp 6297 89
all 6298
imp 6299 89
+ 1179 51
+ 6301 112
= 6302 1084
+ 3488 51
= 169 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 396
all 6309
all 6310
s 2506
* 6312 5
s 6313
= 239 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 127
= 17 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
imp 6327 89
imp 6311 6328
imp 6329 89
imp 6330 89
imp 372 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 1272
imp 6340 89
imp 6341 89
imp 6107 6342
imp 6343 89
imp 6344 89
imp 6303 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6300 6359
imp 6360 89
imp 6295 6361
imp 6362 89
imp 6363 4593
imp 6364 89
imp 6365 89
imp 6290 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
+ 1047 51
= 169 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 396
all 6380
all 6381
s 6301
* 6383 5
s 6384
= 239 6385
imp 6386 89
all 6387
imp 6388 89
* 1 6385
+ 6390 127
= 17 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
imp 6398 89
imp 6382 6399
imp 6400 89
imp 6401 89
imp 372 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
+ 1321 1
= 6411 2503
imp 6412 89
all 6413
imp 6414 89
imp 6415 191
+ 2503 1
= 6417 1036
imp 6418 89
all 6419
imp 6420 89
+ 2514 112
= 6422 1047
= 1046 4644
imp 6424 89
all 6425
imp 6426 89
+ 4649 240
= 17 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6427 6433
imp 6434 89
imp 6435 89
imp 4641 6436
imp 6437 89
imp 6438 89
imp 372 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
+ 3618 51
= 169 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 396
all 6453
all 6454
+ 1038 51
s 6456
* 6457 5
s 6458
= 239 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 127
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
imp 6472 89
imp 6455 6473
imp 6474 89
imp 6475 89
imp 372 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 1272
imp 6485 89
imp 6486 89
imp 6447 6487
imp 6488 89
imp 6489 89
imp 6423 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6421 6504
imp 6505 89
imp 6416 6506
imp 6507 89
imp 6508 4701
imp 6509 89
imp 6510 89
imp 6410 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
+ 457 5
= 6520 494
imp 6013 6521
= 3892 494
imp 6523 89
all 6524
imp 6525 89
imp 6526 1306
imp 6527 89
imp 6522 6528
imp 6529 89
= 6411 935
imp 6531 89
all 6532
imp 6533 89
imp 6534 191
= 4520 1036
imp 6536 89
all 6537
imp 6538 89
= 4525 1047
imp 4561 1272
imp 6541 89
imp 6542 89
imp 6447 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6539 6560
imp 6561 89
imp 6535 6562
imp 6563 89
imp 6564 1742
imp 6565 89
imp 6566 89
imp 2778 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 4324
imp 6530 6576
imp 6519 6577
+ 1514 1
= 6579 2455
imp 6580 89
all 6581
imp 6582 89
imp 6583 191
+ 2455 1
= 6585 1179
imp 6586 89
all 6587
imp 6588 89
+ 6375 112
= 6590 1076
= 1046 4753
imp 6592 89
all 6593
imp 6594 89
+ 4758 240
= 17 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
imp 6603 89
imp 4750 6604
imp 6605 89
imp 6606 89
imp 372 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
+ 4634 51
= 169 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 396
all 6621
all 6622
s 6304
* 6624 5
s 6625
= 239 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 127
= 17 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
imp 6639 89
imp 6623 6640
imp 6641 89
imp 6642 89
imp 372 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 1272
imp 6652 89
imp 6653 89
imp 6615 6654
imp 6655 89
imp 6656 89
imp 6591 6657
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
imp 6668 89
all 6669
imp 6670 89
imp 6589 6671
imp 6672 89
imp 6584 6673
imp 6674 89
= 902 59
imp 6676 89
imp 6675 6677
imp 6678 89
imp 6679 89
imp 2542 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
+ 494 5
= 6689 902
imp 6219 6690
= 4520 902
imp 6692 89
all 6693
imp 6694 89
imp 6695 1306
imp 6696 89
imp 6691 6697
imp 6698 89
= 6579 1036
imp 6700 89
all 6701
imp 6702 89
imp 6703 191
= 4627 1179
imp 6705 89
all 6706
imp 6707 89
= 4632 1076
imp 4669 1272
imp 6710 89
imp 6711 89
imp 6615 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6708 6729
imp 6730 89
imp 6704 6731
imp 6732 89
imp 6733 1742
imp 6734 89
imp 6735 89
imp 1112 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 4592
imp 6699 6745
imp 6688 6746
all 6747
= 169 6456
imp 6749 89
all 6750
imp 6751 89
imp 6752 396
all 6753
all 6754
s 6375
* 6756 5
s 6757
= 239 6758
imp 6759 89
all 6760
imp 6761 89
* 1 6758
+ 6763 127
= 17 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6762 6769
imp 6770 89
imp 6771 89
imp 6755 6772
imp 6773 89
imp 6774 89
imp 372 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
+ 1085 1
= 6784 6301
imp 6785 89
all 6786
imp 6787 89
imp 6788 191
+ 6301 1
= 6790 1084
imp 6791 89
all 6792
imp 6793 89
+ 2506 112
= 6795 1038
v n20
= 169 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 396
all 6802
all 6803
s 4634
* 6805 5
s 6806
= 1046 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 240
= 17 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
imp 6820 89
imp 6804 6821
imp 6822 89
imp 6823 89
imp 372 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
+ 4743 51
= 169 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 396
all 6838
all 6839
s 6448
* 6841 5
s 6842
= 239 6843
imp 6844 89
all 6845
imp 6846 89
* 1 6843
+ 6848 127
= 17 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6847 6854
imp 6855 89
imp 6856 89
imp 6840 6857
imp 6858 89
imp 6859 89
imp 372 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 1272
imp 6869 89
imp 6870 89
imp 6832 6871
imp 6872 89
imp 6873 89
imp 6796 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6794 6888
imp 6889 89
imp 6789 6890
imp 6891 89
imp 6892 1460
imp 6893 89
imp 6894 89
imp 6783 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
+ 902 5
= 6904 935
imp 6539 6905
= 4627 935
imp 6907 89
all 6908
imp 6909 89
imp 6910 1306
imp 6911 89
imp 6906 6912
imp 6913 89
= 6784 1179
imp 6915 89
all 6916
imp 6917 89
imp 6918 191
= 4736 1084
imp 6920 89
all 6921
imp 6922 89
= 4741 1038
imp 4778 1272
imp 6925 89
imp 6926 89
imp 6832 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6923 6944
imp 6945 89
imp 6919 6946
imp 6947 89
imp 6948 1742
imp 6949 89
imp 6950 89
imp 3028 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 1590
imp 6914 6960
imp 6903 6961
all 6962
all 6963
+ 1048 1
= 6965 2492
imp 6966 89
all 6967
imp 6968 89
imp 6969 191
= 2498 1047
imp 6971 89
all 6972
imp 6973 89
= 2504 3488
v n21
= 169 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 396
all 6981
all 6982
s 4743
* 6984 5
s 6985
= 1046 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 240
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
imp 6999 89
imp 6983 7000
imp 7001 89
imp 7002 89
imp 372 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 2545
imp 7012 89
imp 7013 89
imp 6975 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 6974 7028
imp 7029 89
imp 6970 7030
imp 7031 89
imp 7032 1460
imp 7033 89
imp 7034 89
imp 2491 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
= 128 1179
imp 7044 89
all 7045
imp 7046 89
= 135 1036
imp 7047 7048
= 4736 127
imp 7050 89
all 7051
imp 7052 89
imp 7053 1306
imp 7054 89
imp 7049 7055
imp 7056 89
= 6965 457
imp 7058 89
all 7059
imp 7060 89
imp 7061 191
= 1030 1047
imp 7063 89
all 7064
imp 7065 89
= 1035 3488
imp 7011 1437
imp 7068 89
imp 7069 89
imp 7067 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7066 7084
imp 7085 89
imp 7062 7086
imp 7087 89
imp 7088 1742
imp 7089 89
imp 7090 89
imp 1249 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 1590
imp 7057 7100
imp 7043 7101
all 7102
all 7103
all 7104
spec 2601 457 3721
spec 7105 240 7106
spec 6964 127 7107
spec 6748 1 7108
spec 6578 5 7109
= 6411 112
imp 7111 89
all 7112
imp 7113 89
imp 7114 191
= 113 1036
imp 7116 89
all 7117
imp 7118 89
= 1312 1047
imp 6447 1406
imp 7121 89
imp 7122 89
imp 7120 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7119 7137
imp 7138 89
imp 7115 7139
imp 7140 89
imp 7141 4701
imp 7142 89
imp 7143 89
imp 563 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
= 458 1
+ 51 240
= 1 2492
+ 1 457
= 1030 7156
spec 15 240 3721
spec 7157 51 7158
refl 3812
law 7160
subst 7155 3812 7154 7159 7161
= 2492 1
+ 240 0
s 7164
+ 457 0
s 7166
= 7167 193
add0 240
law 7169
refl 7165
law 7171
subst 7168 7164 240 7170 7172
addS 240 0
law 7174
subst 7163 7165 241 7173 7175
subst 7155 3812 241 7176 7161
subst 7153 3812 7154 7159 7177
subst 7153 7154 3812 7162 7178
subst 7152 241 3812 7179 3721
mp 6374 7110 7180
mp 6153 7181 3721
mp 6255 7182 3721
mp 6207 6210 7183
mp 6184 6206 7184
* 494 112
+ 7186 1
= 7187 127
imp 7188 89
all 7189
imp 7190 89
= 6176 7186
imp 7192 89
all 7193
imp 7194 89
* 902 127
= 6190 7196
imp 7197 89
all 7198
imp 7199 89
+ 7196 1
= 7201 5
imp 7202 89
all 7203
imp 7204 89
imp 7205 6194
imp 7200 7206
* 112 127
+ 7208 1
= 7209 17
imp 7210 89
all 7211
imp 7212 89
= 7209 5
imp 7214 89
all 7215
imp 7216 89
imp 108 7217
imp 7213 7218
all 7219
* 457 17
spec 125 64 3721
spec 7220 7221 7222
spec 7207 112 7223
imp 6160 89
all 7225
imp 7226 89
* 902 5
= 6190 7228
imp 7229 89
all 7230
imp 7231 89
imp 121 7232
imp 6159 7233
= 113 935
imp 7235 89
all 7236
imp 7237 89
+ 657 1
* 935 5
= 7239 7240
imp 7241 89
all 7242
imp 7243 89
imp 108 7244
imp 7238 7245
all 7246
spec 157 1 3721
spec 156 457 7248
spec 7247 5 7249
spec 7234 17 7250
imp 6013 1031
imp 6526 191
imp 7253 89
imp 7252 7254
imp 7255 89
= 8 902
imp 7257 89
all 7258
imp 7259 89
imp 7256 7260
= 25 935
imp 7262 89
all 7263
imp 7264 89
imp 7265 7257
= 4520 17
imp 7267 89
all 7268
imp 7269 89
imp 7270 191
imp 7271 89
imp 7266 7272
imp 7273 89
= 8 935
imp 7275 89
all 7276
imp 7277 89
imp 7274 7278
all 7279
spec 2605 457 3721
spec 7280 240 7281
spec 7261 1 7282
mp 6153 7283 3721
mp 7227 7251 7284
* 5 1179
s 7286
+ 7287 1
= 7288 382
imp 7289 89
all 7290
imp 7291 89
+ 387 7286
= 127 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 307 7300
imp 1218 7301
all 7302
all 7303
imp 7304 1906
imp 7305 89
imp 7306 89
imp 372 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 6564 1460
imp 7316 89
imp 7317 89
imp 2778 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
* 5 1084
s 7327
+ 7328 1
= 7329 382
imp 7330 89
all 7331
imp 7332 89
+ 387 7327
= 127 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 307 7341
imp 1183 7342
all 7343
all 7344
imp 7345 4962
imp 7346 89
imp 7347 89
imp 372 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 121
imp 7326 7357
imp 6733 2804
imp 7359 89
imp 7360 89
imp 1112 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
* 5 1047
s 7370
+ 7371 1
= 7372 382
imp 7373 89
all 7374
imp 7375 89
+ 387 7370
= 127 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 307 7384
imp 1317 7385
all 7386
all 7387
imp 7388 4989
imp 7389 89
imp 7390 89
imp 372 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 108
imp 7369 7400
all 7401
spec 7402 5 3721
spec 7358 17 7403
mp 6255 7404 3721
mp 7315 7405 3721
mp 683 7285 7406
mp 7195 7224 7407
= 7221 112
= 7186 1
imp 7410 7205
spec 110 7221 3721
spec 7411 112 7412
= 1 127
= 127 1
* 17 457
= 1 7186
* 494 1
* 1 494
= 7418 7419
spec 66 457 3721
spec 7420 17 7421
refl 7221
law 7423
subst 7417 7221 7416 7422 7424
= 169 1321
imp 7426 89
all 7427
imp 7428 89
imp 7429 7301
all 7430
all 7431
s 1222
* 7433 5
s 7434
= 2719 7435
imp 7436 89
all 7437
imp 7438 89
* 1 7435
+ 7440 457
= 17 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7439 7446
imp 7447 89
imp 7448 89
imp 7432 7449
imp 7450 89
imp 7451 89
imp 372 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
= 2719 1189
imp 7461 89
all 7462
imp 7463 89
+ 1194 457
= 17 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7464 7470
imp 7471 89
imp 7472 89
imp 7345 7473
imp 7474 89
imp 7475 89
imp 372 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 2195 7342
all 7485
all 7486
= 400 2201
imp 7488 89
all 7489
imp 7490 89
+ 2206 112
= 17 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7491 7497
imp 7498 89
imp 7499 89
imp 7487 7500
imp 7501 89
imp 7502 89
imp 372 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
* 112 494
= 1 7512
imp 7511 7513
imp 7484 7514
imp 7388 1554
imp 7516 89
imp 7517 89
imp 372 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 2016 7385
all 7527
all 7528
= 400 2022
imp 7530 89
all 7531
imp 7532 89
+ 2027 112
= 17 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7533 7539
imp 7540 89
imp 7541 89
imp 7529 7542
imp 7543 89
imp 7544 89
imp 372 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
= 1 2618
imp 7553 7554
imp 7526 7555
all 7556
* 5 1076
s 7558
+ 7559 1
= 7560 382
imp 7561 89
all 7562
imp 7563 89
+ 387 7558
= 127 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 7564 7570
imp 7571 89
imp 307 7572
imp 498 7573
all 7574
all 7575
imp 7576 552
imp 7577 89
imp 7578 89
imp 372 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 2680 7573
all 7588
all 7589
imp 7590 2699
imp 7591 89
imp 7592 89
imp 372 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
= 1 5937
imp 7601 7602
imp 7587 7603
all 7604
all 7605
spec 2717 457 3721
spec 7606 240 7607
spec 7557 17 7608
spec 7515 112 7609
mp 7315 7610 3721
mp 7460 7611 3721
subst 7415 7416 7221 7425 7612
refl 112
law 7614
subst 7414 112 7221 7613 7615
mp 7409 7413 7616
mp 7191 7408 7617
mp 6180 7185 7618
mp 2440 3721 7619
intro 7620
gen 7621
mp 6155 6174 7622
intro 7623
dne 7624
mp 132 3721 7625
intro 7626
gen 7627
mp 6072 6144 7628
intro 7629
dne 7630
mp 117 3721 7631
intro 7632
gen 7633
mp 5968 6003 7634
intro 7635
dne 7636
intro 7637
intro 7638
gen 7639
gen 7640
intro 7641
gen 7642
mp 5800 5936 7643
gen 7644
mp 2821 5689 7645
intro 7646
* 127 457
s 7648
+ 7649 1
= 7650 2685
imp 7651 89
all 7652
imp 7653 89
+ 2690 7648
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 89
imp 2683 7663
imp 7664 89
imp 7665 89
imp 372 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
= 169 1222
imp 7675 89
all 7676
imp 7677 89
imp 7678 5952
all 7679
all 7680
s 458
* 7682 5
s 7683
= 239 7684
imp 7685 89
all 7686
imp 7687 89
* 1 7684
+ 7689 127
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7688 7695
imp 7696 89
imp 7697 89
imp 7681 7698
imp 7699 89
imp 7700 89
imp 372 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
= 400 7684
imp 7710 89
all 7711
imp 7712 89
+ 7689 112
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
imp 7721 89
imp 7681 7722
imp 7723 89
imp 7724 89
imp 372 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 104
imp 7709 7734
imp 5693 5984
all 7736
all 7737
imp 7738 5713
imp 7739 89
imp 7740 89
imp 372 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
= 400 5699
imp 7750 89
all 7751
imp 7752 89
+ 5704 112
= 17 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7753 7759
imp 7760 89
imp 7761 89
imp 7738 7762
imp 7763 89
imp 7764 89
imp 372 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 104
imp 7749 7774
all 7775
imp 498 7301
all 7777
all 7778
imp 7779 552
imp 7780 89
imp 7781 89
imp 372 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7779 517
imp 7791 89
imp 7792 89
imp 372 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 104
imp 7790 7802
all 7803
all 7804
spec 2675 112 3721
spec 7805 168 7806
spec 7776 1 7807
spec 7735 2711 7808
mp 2710 7809 3721
s 7512
+ 7811 1
= 7812 7684
imp 7813 89
all 7814
imp 7815 89
+ 7689 7512
= 17 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7816 7822
imp 7823 89
imp 7824 89
imp 7681 7825
imp 7826 89
imp 7827 89
imp 372 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 5966 7836
imp 462 5984
all 7838
all 7839
* 112 902
s 7841
+ 7842 1
= 7843 468
imp 7844 89
all 7845
imp 7846 89
+ 473 7841
= 17 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
imp 7855 89
imp 7840 7856
imp 7857 89
imp 7858 89
imp 372 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 5998 7867
all 7868
spec 1883 112 3721
spec 7869 17 7870
spec 7837 5 7871
mp 2670 7872 3721
mp 7674 7810 7873
intro 7874
intro 7875
gen 7876
gen 7877
gen 7878
gen 7879
mp 2718 7647 7880
intro 7881
= 239 2685
imp 7883 89
all 7884
imp 7885 89
+ 2690 127
= 17 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
imp 7894 89
imp 2683 7895
imp 7896 89
imp 7897 89
imp 372 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 2710 104
imp 7906 7907
all 7908
all 7909
imp 2674 7910
all 7911
imp 5845 1665
imp 7913 89
imp 7914 89
imp 372 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 5856 104
imp 7923 7924
all 7925
all 7926
ind 2674
spec 5879 5 5880
mp 7923 7929 3721
subst 4974 51 1 5883 7930
intro 7931
intro 7932
gen 7933
gen 7934
mp 7927 7928 7935
* 1 127
= 17 7937
imp 7938 89
imp 5966 7939
imp 7940 89
imp 7941 89
all 7942
imp 1622 5984
all 7944
all 7945
imp 7946 3591
imp 7947 89
imp 7948 89
imp 372 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
* 1 240
= 5 7958
imp 7959 89
imp 7957 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7733 7965
imp 7840 482
imp 7967 89
imp 7968 89
imp 372 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
* 1 457
= 5 7978
imp 7979 89
imp 7801 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7977 7985
all 7986
spec 2658 112 3721
spec 7987 17 7988
spec 7966 5 7989
mp 7906 7990 3721
= 17 7958
imp 7992 89
imp 7957 7993
imp 7994 89
imp 7995 89
all 7996
= 400 1224
imp 7998 89
all 7999
imp 8000 89
+ 1229 112
= 17 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8001 8007
imp 8008 89
imp 8009 89
imp 7304 8010
imp 8011 89
imp 8012 89
imp 372 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 7980
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 7773 8026
imp 462 7301
all 8028
all 8029
imp 8030 482
imp 8031 89
imp 8032 89
imp 372 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 498 7342
all 8042
all 8043
imp 8044 517
imp 8045 89
imp 8046 89
imp 372 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
= 5 7419
imp 8056 89
imp 8055 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8041 8062
all 8063
spec 2658 127 3721
spec 8064 112 8065
spec 8027 5 8066
mp 7709 8067 3721
= 112 17
= 7416 1
= 1 112
mp 7992 3721 3721
intro 8072
intro 8073
mp 7994 3721 8074
intro 8075
dne 8076
refl 17
law 8078
subst 8071 17 7958 8077 8079
= 7416 7978
imp 7946 1930
imp 8082 89
imp 8083 89
imp 372 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8021 4974
imp 7315 8093
imp 7345 1361
imp 8095 89
imp 8096 89
imp 372 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 7356 104
imp 8105 8106
all 8107
spec 8108 5 3721
spec 8094 1 8109
= 112 1790
imp 8111 89
imp 8092 8112
mp 8092 3721 3721
intro 8114
intro 8115
mp 8113 3721 8116
intro 8117
dne 8118
mp 8092 8110 8119
mp 7957 3721 3721
intro 8121
intro 8122
mp 7994 3721 8123
intro 8124
dne 8125
mp 7957 8120 8126
refl 1790
law 8128
subst 8081 5 1 8127 8129
subst 8070 7958 17 8080 8130
mp 8111 3721 3721
intro 8132
intro 8133
mp 8113 3721 8134
intro 8135
dne 8136
subst 7415 1790 17 8131 8137
mp 8069 3721 8138
intro 8139
gen 8140
mp 7997 8068 8141
intro 8142
dne 8143
mp 37 3721 8144
intro 8145
gen 8146
mp 7943 7991 8147
intro 8148
dne 8149
intro 8150
intro 8151
gen 8152
gen 8153
intro 8154
gen 8155
mp 7912 7936 8156
gen 8157
mp 2676 7882 8158
intro 8159
imp 7943 89
= 112 7958
imp 8162 89
imp 7957 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
* 241 17
s 8169
= 7 8170
imp 8171 89
all 8172
imp 8173 89
* 1 8170
+ 8175 5
= 112 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8174 8181
imp 8182 89
imp 8183 89
all 8184
= 240 300
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 298 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
all 8195
spec 455 5 3721
spec 8196 1 8197
spec 453 112 8198
= 127 7978
imp 8200 89
imp 8021 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
spec 8204 1 3721
= 127 365
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 363 8212
imp 8213 89
= 457 300
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 298 8219
imp 8220 89
= 457 5944
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 5943 8226
imp 8227 89
imp 8221 8228
imp 1116 8229
all 8230
all 8231
= 169 1121
imp 8233 89
all 8234
imp 8235 89
+ 1126 17
= 127 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8236 8242
imp 8243 89
imp 8244 89
imp 8232 8245
imp 8246 89
imp 8247 89
imp 8214 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
spec 7955 17 3721
* 51 17
s 8255
= 357 8256
imp 8257 89
all 8258
imp 8259 89
* 1 8256
+ 8261 51
= 112 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 8260 8267
imp 8268 89
* 380 127
s 8270
= 2620 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 2618
= 240 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
imp 959 8284
imp 498 8285
all 8286
all 8287
imp 8288 8184
imp 8289 89
imp 8290 89
imp 8269 8291
imp 8292 89
spec 8251 5 3721
mp 8269 3721 3721
= 400 1222
imp 8296 89
all 8297
imp 8298 89
= 7 688
imp 8300 89
all 8301
imp 8302 89
* 1 688
+ 8304 5
= 457 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
s 261
* 8313 240
s 8314
= 5939 8315
imp 8316 89
all 8317
imp 8318 89
* 1 8315
+ 8320 5937
= 457 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8319 8326
imp 8327 89
imp 8312 8328
imp 8299 8329
* 380 457
s 8331
= 5971 8332
imp 8333 89
all 8334
imp 8335 89
* 1 8332
+ 8337 5969
= 494 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8336 8343
imp 8344 89
imp 815 8345
imp 5693 8346
all 8347
spec 8348 5 3721
spec 8330 1 8349
= 2998 1022
imp 8351 89
all 8352
imp 8353 89
= 400 902
imp 8355 89
all 8356
imp 8357 89
= 400 5
imp 8359 89
all 8360
imp 8361 89
imp 3896 8362
imp 8358 8363
= 239 17
imp 8365 89
all 8366
imp 8367 89
= 239 5
imp 8369 89
all 8370
imp 8371 89
imp 108 8372
imp 8368 8373
all 8374
spec 125 6 3721
spec 8375 457 8376
spec 8364 458 8377
mp 498 8378 3721
spec 102 457 3721
mp 8354 8379 8380
mp 2680 8350 8381
mp 959 8382 3721
intro 8383
intro 8384
gen 8385
gen 8386
mp 8288 3721 8387
mp 8183 8388 3721
intro 8389
mp 8290 8295 8390
intro 8391
mp 8293 8294 8392
intro 8393
mp 8253 8254 8394
intro 8395
mp 7957 3721 8396
* 2072 17
s 8398
= 1759 8399
imp 8400 89
all 8401
imp 8402 89
* 1 8399
+ 8404 1757
= 112 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8403 8410
imp 8411 89
= 239 8399
imp 8413 89
all 8414
imp 8415 89
+ 8404 127
= 112 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8416 8422
imp 8423 89
* 7682 112
s 8425
= 1046 8426
imp 8427 89
all 8428
imp 8429 89
* 1 8426
+ 8431 240
= 127 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8430 8437
imp 8438 89
= 7 8426
imp 8440 89
all 8441
imp 8442 89
+ 8431 5
= 127 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8443 8449
imp 8450 89
imp 8451 7415
imp 8439 8452
* 5697 127
s 8454
= 169 8455
imp 8456 89
all 8457
imp 8458 89
* 1 8455
+ 8460 17
= 240 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8459 8466
imp 8467 89
= 7 8455
imp 8469 89
all 8470
imp 8471 89
+ 8460 5
= 240 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
imp 8480 104
imp 8468 8481
all 8482
= 169 688
imp 8484 89
all 8485
imp 8486 89
+ 8304 17
= 457 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8312 104
imp 8495 8496
all 8497
all 8498
= 494 329
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 327 8504
imp 8505 89
= 494 341
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 340 8511
imp 8512 89
imp 8513 104
imp 8506 8514
all 8515
all 8516
all 8517
spec 354 17 3721
spec 8518 5 8519
spec 8499 238 8520
spec 8483 112 8521
spec 8453 7958 8522
mp 8424 8523 3721
= 1046 241
imp 8525 89
all 8526
imp 8527 89
= 2719 458
imp 8529 89
all 8530
imp 8531 89
* 458 112
s 8533
= 7 8534
imp 8535 89
all 8536
imp 8537 89
* 1 8534
+ 8539 5
= 127 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8538 8545
imp 8546 89
= 1823 8426
imp 8548 89
all 8549
imp 8550 89
+ 8431 1821
= 127 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8551 8557
imp 8558 89
imp 8547 8559
imp 8532 8560
imp 2680 8285
all 8562
spec 8563 127 3721
spec 8561 1 8564
spec 92 238 3721
mp 8528 8565 8566
mp 8183 8567 3721
mp 8412 8524 8568
mp 8162 8397 8569
intro 8570
mp 8165 8207 8571
intro 8572
mp 8206 3721 8573
intro 8574
gen 8575
mp 8185 8199 8576
intro 8577
dne 8578
intro 8579
mp 481 3721 3721
intro 8581
intro 8582
mp 2607 3721 8583
intro 8584
dne 8585
mp 481 8580 8586
intro 8587
mp 1853 3721 3721
intro 8589
intro 8590
mp 2607 3721 8591
intro 8592
dne 8593
mp 1853 8588 8594
intro 8595
mp 2608 3721 3721
intro 8597
intro 8598
mp 2610 3721 8599
intro 8600
dne 8601
mp 2608 8596 8602
intro 8603
mp 372 3721 3721
intro 8605
intro 8606
mp 2610 3721 8607
intro 8608
dne 8609
mp 372 8604 8610
intro 8611
mp 2611 8612 3721
mp 8168 3721 8613
intro 8614
gen 8615
mp 2613 3721 8616
intro 8617
dne 8618
mp 8161 3721 8619
intro 8620
gen 8621
mp 2616 3721 8622
intro 8623
dne 8624
intro 8625
gen 8626
gen 8627
gen 8628
mp 2659 8160 8629
intro 8630
imp 117 89
= 13 17
spec 625 5 3721
+ 5 17
= 8635 1
mp 2337 3721 3721
intro 8637
intro 8638
mp 2340 3721 8639
intro 8640
dne 8641
imp 848 89
imp 8643 672
spec 206 17 3721
spec 8644 5 8645
mp 8632 8646 3721
mp 683 8642 8647
spec 15 1 3721
spec 14 5 8649
subst 8636 8 17 8648 8650
mp 8633 8634 8651
intro 8652
mp 627 3721 8653
intro 8654
mp 2338 3721 3721
intro 8656
intro 8657
mp 2340 3721 8658
intro 8659
dne 8660
mp 117 8661 3721
subst 5014 1 0 8662 5126
spec 97 17 3721
subst 672 0 1 8663 8664
mp 627 3721 8665
intro 8666
mp 8632 8655 8667
intro 8668
dne 8669
intro 8670
gen 8671
gen 8672
gen 8673
mp 2606 8631 8674
intro 8675
imp 1625 3591
imp 8677 89
imp 8678 89
imp 372 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
spec 1017 112 3721
imp 1458 89
all 8691
= 6004 17
imp 8693 89
all 8694
imp 8695 89
imp 8696 191
= 1177 1179
imp 6038 1275
imp 8699 89
imp 8700 89
imp 8698 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 6159 8715
imp 8716 89
imp 8697 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
spec 2319 240 3721
spec 8722 127 8723
= 6004 3747
imp 8725 89
all 8726
imp 8727 89
imp 8728 191
+ 3747 1
= 8730 902
imp 8731 89
all 8732
imp 8733 89
+ 2455 112
= 8735 1179
imp 6783 1272
imp 8737 89
imp 8738 89
imp 6038 8739
imp 8740 89
imp 8741 89
imp 8736 8742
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
imp 8753 89
all 8754
imp 8755 89
imp 8734 8756
imp 8757 89
imp 8729 8758
imp 8759 89
imp 8760 89
all 8761
= 6073 17
imp 8763 89
all 8764
imp 8765 89
imp 8766 191
= 1177 1084
imp 6107 1275
imp 8769 89
imp 8770 89
imp 8768 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 7265 8785
imp 8786 89
imp 8767 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
spec 2319 457 3721
spec 8792 3812 8793
= 240 4923
= 457 1
* 458 17
* 8797 1
* 1022 112
* 8799 5
= 8800 1
* 1 458
* 17 8802
* 5 1022
* 112 8804
= 8805 1
* 5 127
* 17 8807
* 240 127
= 1 8809
* 240 1
* 17 240
* 112 8812
= 8811 8813
imp 6008 1306
imp 6038 3031
imp 8816 89
imp 8817 89
imp 6014 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 6013 8832
imp 8833 89
imp 8815 8834
imp 8835 89
imp 6564 4325
imp 8837 89
imp 8838 89
imp 2778 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 6733 4593
imp 8848 89
imp 8849 89
imp 1112 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
= 2719 1323
imp 8859 89
all 8860
imp 8861 89
+ 1328 457
= 17 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8862 8868
imp 8869 89
imp 8870 89
imp 1320 8871
imp 8872 89
imp 8873 89
imp 372 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
= 127 601
imp 6244 8883
imp 8882 8884
imp 8858 8885
imp 6948 4701
imp 8887 89
imp 8888 89
imp 3028 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 6564 4324
imp 2778 8898
imp 8897 8899
all 8900
= 6965 1084
imp 8902 89
all 8903
imp 8904 89
imp 8905 191
+ 1084 1
= 8907 1047
imp 8908 89
all 8909
imp 8910 89
+ 1038 112
= 8912 3488
= 239 6807
imp 8914 89
all 8915
imp 8916 89
+ 6812 127
= 17 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8917 8923
imp 8924 89
imp 8925 89
imp 6804 8926
imp 8927 89
imp 8928 89
imp 372 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 1272
imp 8938 89
imp 8939 89
imp 7011 8940
imp 8941 89
imp 8942 89
imp 8913 8943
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
imp 8954 89
all 8955
imp 8956 89
imp 8911 8957
imp 8958 89
imp 8906 8959
imp 8960 89
imp 8961 1460
imp 8962 89
imp 8963 89
imp 3933 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 6733 1590
imp 1112 8973
imp 8972 8974
all 8975
all 8976
+ 3906 1
= 8978 457
imp 8979 89
all 8980
imp 8981 89
imp 8982 191
= 1030 1076
imp 8984 89
all 8985
imp 8986 89
= 1035 3618
v n22
= 169 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 396
all 8994
all 8995
s 6797
* 8997 5
s 8998
= 1046 8999
imp 9000 89
all 9001
imp 9002 89
* 1 8999
+ 9004 240
= 17 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9003 9010
imp 9011 89
imp 9012 89
imp 8996 9013
imp 9014 89
imp 9015 89
imp 372 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 1437
imp 9025 89
imp 9026 89
imp 8988 9027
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
imp 9038 89
all 9039
imp 9040 89
imp 8987 9041
imp 9042 89
imp 8983 9043
imp 9044 89
imp 9045 1460
imp 9046 89
imp 9047 89
imp 1249 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
= 6784 127
imp 9057 89
all 9058
imp 9059 89
imp 9060 191
= 128 1084
imp 9062 89
all 9063
imp 9064 89
= 1505 1038
imp 6832 1568
imp 9067 89
imp 9068 89
imp 9066 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9065 9083
imp 9084 89
imp 9061 9085
imp 9086 89
imp 9087 1590
imp 1495 9088
imp 9056 9089
all 9090
all 9091
all 9092
spec 1597 494 3721
spec 9093 457 9094
spec 8977 112 9095
spec 8901 17 9096
spec 8886 5 9097
mp 8847 9098 3721
mp 1214 9099 3721
mp 8836 9100 3721
subst 7414 112 69 9101 7615
* 240 657
= 9103 1
* 17 127
* 5 9105
= 1 8813
= 8813 1
* 6175 127
* 6185 1
* 17 601
= 9110 9111
* 148 1
* 112 59
= 9113 9114
all 9115
spec 86 5 3721
spec 9116 17 9117
spec 9112 127 9118
* 69 127
* 657 240
= 9121 7958
= 601 2648
spec 66 17 3721
spec 9123 5 9124
refl 9120
law 9126
subst 9122 69 6175 9125 9127
= 1 9121
* 657 1
* 112 70
= 9130 9131
* 127 5
* 9133 1
* 127 59
= 9134 9135
all 9136
spec 86 17 3721
spec 9137 5 9138
spec 9132 127 9139
subst 9129 9120 8808 9140 9127
subst 9108 9120 9109 9128 9141
subst 9108 9109 9106 9119 9142
refl 8808
law 9144
subst 9107 8808 9106 9143 9145
* 127 6175
* 240 6185
= 9148 1
* 5 146
* 240 112
* 17 9151
= 9152 70
= 8811 7958
spec 66 127 3721
spec 9154 17 9155
refl 9150
law 9157
subst 9153 146 9105 9156 9158
* 8807 17
* 8812 1
* 17 8811
= 9161 9162
spec 9116 127 9117
spec 9163 17 9164
* 9133 17
* 240 17
* 9167 112
= 9168 2648
spec 9154 5 9155
refl 9166
law 9171
subst 9169 9133 8807 9170 9172
= 1 9168
* 9167 1
* 240 70
= 9175 9176
* 457 5
* 9178 1
* 457 59
= 9179 9180
all 9181
spec 86 127 3721
spec 9182 5 9183
spec 9177 17 9184
subst 9174 9166 9147 9185 9172
subst 9149 9166 9160 9173 9186
subst 9149 9160 9150 9165 9187
subst 9149 9150 9106 9159 9188
= 9103 8811
* 127 69
refl 9191
law 9192
subst 9190 69 6175 9125 9193
subst 9104 9147 9106 9189 9194
subst 9104 9106 8808 9146 9195
subst 8814 69 112 9102 9196
refl 4923
law 9198
subst 8810 4923 8808 9197 9199
= 8805 601
+ 457 127
= 9202 494
imp 6013 9203
imp 6526 1028
imp 9205 89
imp 9204 9206
imp 9207 89
= 6004 1022
imp 9209 89
all 9210
imp 9211 89
imp 9212 191
= 1023 902
imp 9214 89
all 9215
imp 9216 89
+ 1321 112
= 9218 1179
= 169 4534
imp 9220 89
all 9221
imp 9222 89
imp 9223 396
all 9224
all 9225
s 1048
* 9227 5
s 9228
= 239 9229
imp 9230 89
all 9231
imp 9232 89
* 1 9229
+ 9234 127
= 17 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9233 9240
imp 9241 89
imp 9242 89
imp 9226 9243
imp 9244 89
imp 9245 89
imp 372 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 1272
imp 9255 89
imp 9256 89
imp 6038 9257
imp 9258 89
imp 9259 89
imp 9219 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9217 9274
imp 9275 89
imp 9213 9276
imp 9277 89
imp 6214 2378
imp 6107 4407
imp 9280 89
imp 9281 89
imp 6220 9282
imp 9283 89
imp 9284 89
all 9285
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
imp 6219 9296
imp 9297 89
imp 9279 9298
imp 9299 89
= 6073 1222
imp 9301 89
all 9302
imp 9303 89
imp 9304 1306
= 6004 935
imp 9306 89
all 9307
imp 9308 89
+ 1514 112
= 9310 1084
= 169 4642
imp 9312 89
all 9313
imp 9314 89
imp 9315 396
all 9316
all 9317
s 3906
* 9319 5
s 9320
= 239 9321
imp 9322 89
all 9323
imp 9324 89
* 1 9321
+ 9326 127
= 17 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
imp 9334 89
imp 9318 9335
imp 9336 89
imp 9337 89
imp 372 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 1378
imp 9347 89
imp 9348 89
imp 6107 9349
imp 9350 89
imp 9351 89
imp 9311 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9309 9366
imp 9367 89
imp 9305 9368
imp 9369 89
imp 6219 6010
imp 6695 191
imp 9372 89
imp 9371 9373
imp 9374 89
= 8804 70
imp 9375 9376
imp 9370 9377
imp 9300 9378
imp 6534 5015
imp 4561 5022
imp 9381 89
imp 9382 89
imp 6447 9383
imp 9384 89
imp 9385 89
imp 6540 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 6539 9400
imp 9401 89
imp 9380 9402
imp 9403 89
= 6411 1187
imp 9405 89
all 9406
imp 9407 89
imp 9408 1306
= 6073 1036
imp 9410 89
all 9411
imp 9412 89
+ 1085 112
= 9414 1047
= 169 4751
imp 9416 89
all 9417
imp 9418 89
imp 9419 396
all 9420
all 9421
s 4534
* 9423 5
s 9424
= 239 9425
imp 9426 89
all 9427
imp 9428 89
* 1 9425
+ 9430 127
= 17 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9429 9436
imp 9437 89
imp 9438 89
imp 9422 9439
imp 9440 89
imp 9441 89
imp 372 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 1378
imp 9451 89
imp 9452 89
imp 6447 9453
imp 9454 89
imp 9455 89
imp 9415 9456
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
imp 9467 89
all 9468
imp 9469 89
imp 9413 9470
imp 9471 89
imp 9409 9472
imp 9473 89
imp 6539 6216
imp 6910 191
imp 9476 89
imp 9475 9477
imp 9478 89
* 5 1222
= 9480 601
imp 9479 9481
imp 9474 9482
imp 9404 9483
all 9484
imp 6703 2378
imp 4669 2385
imp 9487 89
imp 9488 89
imp 6615 9489
imp 9490 89
imp 9491 89
imp 6709 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 6708 9506
imp 9507 89
imp 9486 9508
imp 9509 89
= 6579 1321
imp 9511 89
all 9512
imp 9513 89
imp 9514 1306
= 6411 1179
imp 9516 89
all 9517
imp 9518 89
+ 1048 112
= 9520 1076
= 169 6805
imp 9522 89
all 9523
imp 9524 89
imp 9525 396
all 9526
all 9527
s 4642
* 9529 5
s 9530
= 239 9531
imp 9532 89
all 9533
imp 9534 89
* 1 9531
+ 9536 127
= 17 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9535 9542
imp 9543 89
imp 9544 89
imp 9528 9545
imp 9546 89
imp 9547 89
imp 372 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 1378
imp 9557 89
imp 9558 89
imp 6615 9559
imp 9560 89
imp 9561 89
imp 9521 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9519 9576
imp 9577 89
imp 9515 9578
imp 9579 89
imp 6708 6536
= 4736 1036
imp 9582 89
all 9583
imp 9584 89
imp 9585 191
imp 9586 89
imp 9581 9587
imp 9588 89
* 5 1187
= 9590 70
imp 9589 9591
imp 9580 9592
imp 9510 9593
all 9594
all 9595
imp 9060 2378
imp 6832 2388
imp 9598 89
imp 9599 89
imp 9066 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9065 9614
imp 9615 89
imp 9597 9616
imp 9617 89
= 6784 238
imp 9619 89
all 9620
imp 9621 89
imp 9622 1306
= 239 1084
imp 9624 89
all 9625
imp 9626 89
= 2011 1038
imp 6832 2413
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
imp 9627 9645
imp 9646 89
imp 9623 9647
imp 9648 89
= 113 1179
imp 9065 9650
= 8907 127
imp 9652 89
all 9653
imp 9654 89
imp 9655 191
imp 9656 89
imp 9651 9657
imp 9658 89
imp 9659 2446
imp 9649 9660
imp 9618 9661
all 9662
all 9663
all 9664
spec 2453 494 3721
spec 9665 457 9666
spec 9596 5 9667
spec 9485 1 9668
spec 9379 127 9669
mp 8836 9670 3721
= 6073 5
imp 9672 89
all 9673
imp 9674 89
imp 9675 1306
= 1892 1084
imp 1941 1378
imp 9678 89
imp 9679 89
imp 6107 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 7278 9697
imp 9698 89
imp 9676 9699
imp 9700 89
= 3747 1
+ 51 457
= 1 1022
= 1022 1
+ 1 494
= 2998 9706
spec 15 457 3721
spec 9707 51 9708
= 1 3747
+ 494 0
s 9711
= 9712 193
add0 457
law 9714
refl 7167
law 9716
subst 9713 7166 457 9715 9717
addS 457 0
law 9719
subst 9702 7167 458 9718 9720
refl 2492
law 9722
subst 9710 2492 458 9721 9723
subst 9705 2492 9703 9709 9724
refl 458
law 9726
subst 9704 458 9703 9725 9727
subst 9702 9703 458 9728 9709
subst 9701 2492 458 9729 3721
mp 9278 9671 9730
mp 9208 9731 3721
refl 8803
law 9733
subst 9201 8802 8807 9732 9734
subst 8806 8808 4923 9200 9735
* 1 17
* 1 7416
+ 9737 9738
= 1 8805
+ 1 7978
* 17 9741
+ 5 1821
* 112 9743
= 9744 1
* 17 7978
+ 70 9746
* 112 1821
+ 148 9748
= 9749 1
+ 9737 9746
+ 2711 9748
+ 2711 1
= 9752 9753
= 9748 1
* 9737 457
* 2711 1
* 5 601
= 9757 9758
spec 86 1 3721
spec 85 17 9760
spec 9759 457 9761
* 70 457
* 148 494
= 9764 7419
spec 9123 1 9124
refl 9763
law 9767
subst 9765 70 9737 9766 9768
= 1 9764
spec 9137 1 9138
spec 9115 457 9771
subst 9770 9763 9746 9772 9768
subst 9755 9763 9756 9769 9773
subst 9755 9756 9738 9762 9774
refl 9751
law 9776
subst 9754 9746 9738 9775 9777
+ 1 9748
= 9749 9779
refl 9747
law 9781
subst 9780 70 9737 9766 9782
subst 9750 9751 9739 9778 9783
* 112 8
+ 148 601
= 9785 9786
* 127 8
+ 9133 5012
= 9788 9789
all 9790
spec 74 17 3721
spec 9791 1 9792
spec 9787 7978 9793
subst 9745 9747 9739 9784 9794
= 8804 1
* 1 9703
+ 51 494
* 5 9798
= 9799 1
+ 52 7978
* 5 51
+ 9802 1821
+ 1 1821
= 9803 9804
spec 53 1 3721
refl 9801
law 9807
subst 9805 52 1 9806 9808
* 5 428
+ 9802 59
= 9810 9811
spec 74 1 3721
spec 73 51 9813
spec 9812 457 9814
subst 9800 9801 9741 9809 9815
= 8804 59
refl 8802
law 9818
subst 9817 458 9703 9725 9819
subst 9796 9797 9741 9816 9820
subst 9201 8802 9741 9821 9734
subst 8806 9742 9739 9795 9822
subst 9740 8803 9739 9823 9734
+ 17 7416
* 9825 1
+ 112 7512
* 9827 5
= 9828 1
* 7416 1
+ 70 9830
* 7512 5
+ 148 9832
= 9833 1
+ 9737 9830
+ 2711 9832
= 9836 9753
= 9832 1
* 457 1
* 17 9839
* 494 5
* 112 9841
= 9842 601
spec 7420 1 7421
refl 9840
law 9845
subst 9843 9839 7978 9844 9846
* 7512 1
* 112 7418
= 9848 9849
spec 9137 457 9138
spec 9850 1 9851
subst 9838 9840 9746 9847 9852
subst 9838 9746 9738 9775 9853
refl 9835
law 9855
subst 9837 9830 9738 9854 9856
+ 1 9832
= 9833 9858
refl 9831
law 9860
subst 9859 70 9737 9766 9861
subst 9834 9835 9739 9857 9862
* 9827 1
+ 601 9848
= 9864 9865
+ 127 5
* 9867 1
+ 5012 59
= 9868 9869
all 9870
spec 80 17 3721
spec 9871 7416 9872
spec 9866 1 9873
subst 9829 9831 9739 9863 9874
= 8800 64
= 8799 1
* 9703 17
* 9798 112
= 9879 1
+ 8255 7221
* 51 112
+ 9882 7186
= 9883 1
+ 17 7221
+ 112 7186
= 9886 113
refl 9885
law 9888
subst 9887 7221 7416 7422 9889
+ 1 7186
= 9883 9891
spec 56 17 3721
refl 9881
law 9894
subst 9892 8255 17 9893 9895
subst 9884 9885 9825 9890 9896
* 9798 1
+ 55 7418
= 9898 9899
* 4134 1
+ 55 59
= 9901 9902
all 9903
spec 80 51 3721
spec 9904 457 9905
spec 9900 17 9906
subst 9880 9881 9825 9897 9907
= 8799 2648
refl 8797
law 9910
subst 9909 458 9703 9725 9911
subst 9877 9878 9825 9908 9912
refl 8798
law 9914
subst 9876 8797 9825 9913 9915
subst 8801 9826 9739 9875 9916
subst 8801 9739 8803 9824 9917
subst 8801 8803 4923 9736 9918
= 169 6301
imp 9920 89
all 9921
imp 9922 89
imp 9923 396
all 9924
all 9925
* 1187 240
s 9927
+ 9928 1
s 2503
* 9930 5
s 9931
= 9929 9932
imp 9933 89
all 9934
imp 9935 89
* 1 9932
+ 9937 9927
= 17 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9936 9943
imp 9944 89
imp 9945 89
imp 9926 9946
imp 9947 89
imp 9948 89
imp 372 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
* 1321 457
s 9958
+ 9959 1
= 9960 6265
imp 9961 89
all 9962
imp 9963 89
+ 6270 9958
= 17 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
imp 9964 9970
imp 9971 89
imp 9972 89
imp 6262 9973
imp 9974 89
imp 9975 89
imp 372 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
* 8799 1
= 457 9985
imp 6363 9986
imp 9984 9987
imp 6688 9988
= 935 59
imp 9990 89
imp 6892 9991
imp 9992 89
imp 9993 89
imp 6783 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 6508 4700
imp 6410 10003
imp 10002 10004
all 10005
= 6965 2514
imp 10007 89
all 10008
imp 10009 89
imp 10010 191
+ 2514 1
= 10012 1047
imp 10013 89
all 10014
imp 10015 89
+ 6456 112
= 10017 3488
+ 6797 51
= 169 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 396
all 10024
all 10025
s 6616
* 10027 5
s 10028
= 239 10029
imp 10030 89
all 10031
imp 10032 89
* 1 10029
+ 10034 127
= 17 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 10033 10040
imp 10041 89
imp 10042 89
imp 10026 10043
imp 10044 89
imp 10045 89
imp 372 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 1272
imp 10055 89
imp 10056 89
imp 7011 10057
imp 10058 89
imp 10059 89
imp 10018 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10016 10074
imp 10075 89
imp 10011 10076
imp 10077 89
imp 10078 1460
imp 10079 89
imp 10080 89
imp 6339 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 6675 1590
imp 2542 10090
imp 10089 10091
all 10092
all 10093
spec 9093 2492 9094
spec 10094 240 10095
spec 10006 8797 10096
spec 9989 1 10097
mp 6519 10098 3721
imp 800 396
all 10100
all 10101
s 2369
= 9960 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 9958
= 17 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
imp 10116 89
imp 10102 10117
imp 10118 89
imp 10119 89
imp 372 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
subst 9710 2492 9703 9709 9723
subst 9705 9703 2492 10129 9725
* 1321 112
s 10131
+ 10132 1
= 10133 2022
imp 10134 89
all 10135
imp 10136 89
+ 2027 10131
= 17 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 89
imp 2019 10146
imp 10147 89
imp 10148 89
imp 372 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 5000 10157
spec 1013 457 3721
spec 10158 17 10159
mp 1214 10160 3721
subst 10128 458 2492 10130 10161
mp 9957 10099 10162
mp 8760 10163 3721
subst 8796 8798 4923 9919 10164
mp 8795 3721 10165
intro 10166
gen 10167
mp 8762 8794 10168
intro 10169
dne 10170
mp 4921 3721 10171
intro 10172
gen 10173
mp 8692 8724 10174
intro 10175
dne 10176
mp 4920 3721 10177
intro 10178
gen 10179
mp 8689 8690 10180
intro 10181
dne 10182
intro 10183
intro 10184
intro 10185
gen 10186
gen 10187
gen 10188
gen 10189
gen 10190
mp 2602 8676 10191
intro 10192
imp 1499 89
* 17 261
+ 2445 10195
+ 70 10195
= 10196 10197
* 17 238
+ 10199 1
+ 148 1
= 10200 10201
= 10199 148
imp 10202 10203
* 112 241
+ 10205 1
= 10206 8
= 10205 5
imp 10207 10208
all 10209
spec 40 2445 3721
spec 10210 70 10211
spec 10204 10195 10212
* 112 238
+ 10199 10214
= 10215 1
* 18 261
* 2826 238
= 10218 1
* 238 17
* 193 112
+ 148 10214
= 10221 10222
= 1 240
= 1 9867
mp 2435 3721 3721
intro 10226
intro 10227
mp 2443 3721 10228
intro 10229
dne 10230
= 2719 5
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
= 8 457
imp 10237 89
all 10238
imp 10239 89
imp 10236 10240
spec 571 127 3721
spec 10241 112 10242
mp 10194 10243 3721
mp 1504 10231 10244
refl 113
law 10246
subst 10225 113 127 10245 10247
refl 127
law 10249
subst 10224 127 113 10248 10250
s 9867
* 10252 112
= 10253 1
+ 17 6185
+ 9737 10255
= 1 10222
= 10222 1
+ 9737 10195
+ 2711 10214
= 10260 9753
= 10214 1
* 17 4118
* 112 4120
= 10264 1
* 17 51
+ 10266 6185
* 112 51
+ 10268 7208
+ 1 7208
= 10269 10270
spec 53 17 3721
refl 10267
law 10273
subst 10271 10266 17 10272 10274
* 112 428
+ 10268 601
= 10276 10277
spec 9791 51 9792
spec 10278 112 10279
subst 10265 10267 10255 10275 10280
= 10214 601
= 238 1
= 1 3726
= 3726 1
+ 112 0
s 10286
+ 127 0
s 10288
= 10289 193
add0 112
law 10291
refl 10287
law 10293
subst 10290 10286 112 10292 10294
addS 112 0
law 10296
subst 10285 10287 261 10295 10297
refl 3733
law 10299
subst 10284 3733 261 10298 10300
subst 10283 3733 4118 4145 10301
refl 10195
law 10303
subst 10282 261 4118 10302 10304
subst 10262 10263 10255 10281 10305
refl 10259
law 10307
subst 10261 10195 10255 10306 10308
+ 1 10214
= 10222 10310
refl 10197
law 10312
subst 10311 70 9737 9766 10313
subst 10258 10259 10256 10309 10314
subst 10257 10197 10256 10315 10313
+ 51 4143
* 10317 17
+ 5 127
+ 51 10319
* 10320 112
= 10321 1
+ 9737 6185
+ 17 10323
+ 112 9753
+ 2711 113
= 10325 10326
+ 127 8
+ 5 128
= 10328 10329
all 10330
spec 34 17 3721
spec 10331 9737 10332
spec 10327 6185 10333
* 4143 17
+ 8255 10335
* 10319 112
+ 9882 10337
= 10338 1
+ 17 10335
+ 112 10337
= 10341 113
= 10337 1
+ 9737 657
+ 2711 4923
= 10345 9753
= 5012 7937
spec 66 112 3721
spec 10347 17 10348
refl 10344
law 10350
subst 10346 657 6185 10349 10351
* 10319 1
+ 59 5012
= 10353 10354
spec 80 1 3721
spec 79 112 10356
spec 10355 17 10357
subst 10343 10344 10323 10352 10358
refl 10340
law 10360
subst 10342 10335 10323 10359 10361
+ 1 10337
= 10338 10363
refl 10336
law 10365
subst 10364 8255 17 9893 10366
subst 10339 10340 10324 10362 10367
* 10320 1
+ 55 10353
= 10369 10370
spec 9904 4143 9905
spec 10371 17 10372
subst 10322 10336 10324 10368 10373
subst 10322 10324 10256 10334 10374
= 10253 2648
s 113
= 10252 1
+ 4143 51
+ 10319 51
= 10380 1
+ 1 4118
+ 5 428
= 10383 4136
spec 34 1 3721
spec 33 51 10385
spec 10384 112 10386
+ 1 3733
+ 5 3726
= 10389 8
refl 10388
law 10391
subst 10390 3733 4118 4145 10392
+ 10319 1
= 10394 10329
spec 23 1 3721
spec 22 112 10396
spec 10395 51 10397
subst 10381 10388 10382 10393 10398
subst 10381 10382 10317 10387 10399
s 4143
= 1 10380
+ 4143 0
s 10403
+ 10319 0
s 10405
= 10406 193
add0 4143
law 10408
refl 10404
law 10410
subst 10407 10403 4143 10409 10411
addS 4143 0
law 10413
subst 10381 10404 10401 10412 10414
refl 10379
law 10416
subst 10402 10379 10401 10415 10417
= 10252 193
spec 4125 1 4126
refl 10377
law 10421
subst 10419 113 4143 10420 10422
subst 10378 10401 10379 10418 10423
subst 10378 10379 10317 10400 10424
* 10377 17
refl 10426
law 10427
subst 10376 10377 10317 10425 10428
subst 10254 10318 10256 10375 10429
subst 10254 10256 10197 10316 10430
subst 10223 113 127 10251 10431
* 241 112
= 1 10433
= 18 0
imp 2077 10435
* 59 3070
= 10437 17
imp 10438 89
imp 1146 10439
imp 10440 89
imp 10441 89
imp 2047 10442
imp 10443 89
imp 10444 89
imp 2114 10445
imp 10446 89
imp 10447 89
imp 2079 10448
imp 10449 89
imp 10450 89
all 10451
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
imp 245 10462
imp 10463 89
imp 10436 10464
imp 10465 89
imp 2723 5015
imp 2754 5193
imp 10468 89
imp 10469 89
imp 2730 10470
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
imp 2728 10484
imp 10485 89
imp 10467 10486
imp 10487 89
+ 7682 1
= 10489 241
imp 10490 89
all 10491
imp 10492 89
imp 10493 191
= 1046 458
imp 10495 89
all 10496
imp 10497 89
= 5734 1187
= 169 3906
imp 10500 89
all 10501
imp 10502 89
imp 10503 396
all 10504
all 10505
s 1085
* 10507 5
s 10508
= 1046 10509
imp 10510 89
all 10511
imp 10512 89
* 1 10509
+ 10514 240
= 17 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10513 10520
imp 10521 89
imp 10522 89
imp 10506 10523
imp 10524 89
imp 10525 89
imp 372 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 5762
imp 10535 89
imp 10536 89
imp 10499 10537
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
imp 10498 10551
imp 10552 89
imp 10494 10553
imp 10554 89
* 1 238
= 10433 10556
imp 10555 10557
imp 10488 10558
imp 1027 1306
imp 1075 3158
imp 10561 89
imp 10562 89
imp 1037 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 1034 10577
imp 10578 89
imp 10560 10579
imp 10580 89
+ 5697 1
= 10582 458
imp 10583 89
all 10584
imp 10585 89
imp 10586 191
= 2719 1022
imp 10588 89
all 10589
imp 10590 89
+ 1187 112
= 10592 1321
= 1046 9229
imp 10594 89
all 10595
imp 10596 89
+ 9234 240
= 17 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10597 10603
imp 10604 89
imp 10605 89
imp 9226 10606
imp 10607 89
imp 10608 89
imp 372 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
= 239 10509
imp 10618 89
all 10619
imp 10620 89
+ 10514 127
= 17 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 89
imp 10506 10630
imp 10631 89
imp 10632 89
imp 372 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 1272
imp 10642 89
imp 10643 89
imp 10617 10644
imp 10645 89
imp 10646 89
imp 10593 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10591 10661
imp 10662 89
imp 10587 10663
imp 10664 89
* 1 241
= 1120 10666
imp 10665 10667
imp 10581 10668
all 10669
= 6004 112
imp 10671 89
all 10672
imp 10673 89
imp 10674 1306
= 113 902
imp 10676 89
all 10677
imp 10678 89
= 1312 1179
imp 6038 1381
imp 10681 89
imp 10682 89
imp 10680 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10679 10697
imp 10698 89
imp 10675 10699
imp 10700 89
+ 7433 1
= 10702 261
imp 10703 89
all 10704
imp 10705 89
imp 10706 191
= 2190 1514
= 1046 9321
imp 10709 89
all 10710
imp 10711 89
+ 9326 240
= 17 10713
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 10712 10718
imp 10719 89
imp 10720 89
imp 9318 10721
imp 10722 89
imp 10723 89
imp 372 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 2229
imp 10733 89
imp 10734 89
imp 10708 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 8299 10749
imp 10750 89
imp 10707 10751
imp 10752 89
= 1626 2370
imp 10753 10754
imp 10701 10755
all 10756
all 10757
spec 2376 127 3721
spec 10758 112 10759
spec 10670 17 10760
spec 10559 18 10761
mp 2409 10762 3721
= 113 0
imp 10493 10764
+ 494 127
* 59 10766
= 10767 17
imp 10768 89
imp 1146 10769
imp 10770 89
imp 10771 89
imp 5759 10772
imp 10773 89
imp 10774 89
imp 10534 10775
imp 10776 89
imp 10777 89
imp 10499 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10498 10792
imp 10793 89
imp 10765 10794
imp 10795 89
imp 5783 10796
imp 10488 10797
= 1023 458
imp 10799 89
all 10800
imp 10801 89
imp 10802 191
= 2719 494
imp 10804 89
all 10805
imp 10806 89
= 10592 1036
imp 1075 10644
imp 10809 89
imp 10810 89
imp 10808 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10807 10825
imp 10826 89
imp 10803 10827
imp 10828 89
imp 10586 216
imp 10641 2121
imp 10831 89
imp 10832 89
imp 10617 10833
imp 10834 89
imp 10835 89
imp 10593 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10591 10850
imp 10851 89
imp 10830 10852
imp 10853 89
imp 10829 10854
imp 10581 10855
all 10856
= 6004 261
imp 10858 89
all 10859
imp 10860 89
imp 10861 191
= 2190 1179
imp 6038 2229
imp 10864 89
imp 10865 89
imp 10863 10866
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
imp 8358 10880
imp 10881 89
imp 10862 10882
imp 10883 89
imp 10706 216
imp 10732 2288
imp 10886 89
imp 10887 89
imp 10708 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 8299 10902
imp 10903 89
imp 10885 10904
imp 10905 89
imp 10884 10906
imp 10701 10907
all 10908
all 10909
spec 2314 127 3721
spec 10910 112 10911
spec 10857 17 10912
spec 10798 5 10913
mp 2409 10914 3721
mp 2434 10915 3721
mp 10466 10763 10916
refl 10220
law 10918
subst 10434 10220 10217 10917 10919
subst 10219 10220 10197 10432 10920
+ 2711 10255
+ 5 10922
= 1 10218
* 8635 4118
* 4114 4120
= 10926 1
+ 5 2711
+ 10928 10255
+ 17 9105
+ 10930 1
+ 9105 1
+ 17 10932
= 10931 10933
+ 112 8
= 159 10935
all 10936
spec 23 5 3721
spec 10937 2711 10938
spec 10934 10255 10939
* 5 4118
+ 10941 10263
* 17 4120
+ 10943 10264
= 10944 1
+ 10928 10263
+ 10930 10264
= 10947 10931
refl 10946
law 10949
subst 10948 10263 10255 10281 10950
+ 1 10264
= 10944 10952
= 10943 1
+ 9802 2711
+ 10266 9105
+ 1 9105
= 10956 10957
spec 53 5 3721
refl 10955
law 10960
subst 10958 9802 5 10959 10961
* 17 428
+ 10266 70
= 10963 10964
all 9787
spec 74 5 3721
spec 10966 51 10967
spec 10965 112 10968
subst 10954 10955 10928 10962 10969
refl 10942
law 10971
subst 10953 10941 10928 10970 10972
subst 10945 10946 10929 10951 10973
* 4114 1
+ 70 601
= 10975 10976
* 135 1
+ 601 59
= 10978 10979
all 10980
spec 80 5 3721
spec 10981 17 10982
spec 10977 4118 10983
subst 10927 10942 10929 10974 10984
subst 10927 10929 10923 10940 10985
* 8635 261
* 4114 238
= 10988 10975
refl 10987
law 10990
subst 10989 261 4118 10302 10991
= 10218 10556
= 113 4143
spec 15 17 3721
spec 10994 5 10995
refl 10217
law 10997
subst 10993 18 8635 10996 10998
subst 10219 10987 10925 10992 10999
subst 10219 10925 10923 10986 11000
subst 10924 10217 10923 11001 10998
+ 10928 10195
+ 10930 10214
= 11004 10931
refl 11003
law 11006
subst 11005 10195 10255 10306 11007
= 10215 10310
= 10199 1
= 10199 70
refl 2445
law 11012
subst 11011 261 4118 10302 11013
subst 11010 10941 10928 10970 11014
refl 10196
law 11016
subst 11009 2445 10928 11015 11017
subst 10216 11003 10929 11008 11018
subst 10216 10929 10923 10940 11019
subst 10216 10923 10217 11002 11020
subst 10216 10217 10197 10921 11021
mp 10198 10213 11022
mp 2446 3721 11023
intro 11024
= 10199 64
imp 2802 191
imp 2723 11027
= 1023 17
imp 11029 89
all 11030
imp 11031 89
imp 11032 191
= 25 494
imp 11034 89
all 11035
imp 11036 89
= 1177 1036
imp 1075 1275
imp 11039 89
imp 11040 89
imp 11038 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11037 11055
imp 11056 89
imp 11033 11057
imp 11058 89
imp 11059 191
imp 11032 11060
all 11061
spec 1300 127 3721
spec 11062 112 11063
spec 11028 17 11064
mp 1499 11065 3721
mp 2409 11066 3721
subst 8071 17 0 11067 8079
* 0 5
= 10556 11069
imp 5783 191
imp 5728 11071
spec 11062 261 11063
spec 11072 5 11073
= 128 238
imp 11075 89
all 11076
imp 11077 89
imp 3093 10235
imp 2723 11079
= 1023 5
imp 11081 89
all 11082
imp 11083 89
imp 108 11084
imp 11032 11085
all 11086
spec 125 238 3721
spec 11087 112 11088
spec 11080 261 11089
mp 1499 11090 3721
spec 102 112 3721
mp 11078 11091 11092
mp 2005 11074 11093
mp 2434 11094 3721
subst 4925 5 0 11095 5010
* 0 238
= 11097 1
= 1 11069
spec 49 1 3721
refl 48
law 11101
subst 11099 48 0 11100 11102
* 0 4118
spec 49 4118 3721
= 11097 48
* 0 261
refl 11107
law 11108
subst 11106 261 4118 10302 11109
subst 11098 11104 0 11105 11110
subst 11098 0 48 11103 11111
subst 11070 0 5 11096 11112
subst 11026 0 17 11068 11113
mp 2446 3721 11114
intro 11115
mp 10194 11025 11116
intro 11117
dne 11118
intro 11119
intro 11120
intro 11121
gen 11122
gen 11123
gen 11124
gen 11125
gen 11126
mp 2454 10193 11127
intro 11128
imp 1305 89
= 1046 5
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11135 5540
spec 571 112 3721
spec 11136 17 11137
mp 11130 11138 3721
= 10220 2445
imp 1221 8010
imp 11141 89
imp 11142 89
imp 372 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
spec 1017 127 3721
= 10433 10199
* 458 127
= 11156 10205
* 1022 240
* 127 458
= 11158 11159
= 69 193
imp 11161 89
all 11162
= 59 0
imp 11164 89
spec 198 59 3721
= 0 59
= 0 1
imp 11168 89
imp 592 11169
spec 189 0 3721
spec 11170 59 11171
= 428 148
imp 11173 89
all 11174
imp 11175 89
imp 592 11176
imp 782 11177
spec 599 5 3721
spec 11178 1 11179
imp 5000 592
spec 1020 457 3721
spec 11181 5 11182
mp 1372 11183 3721
mp 588 11180 11184
imp 8687 592
spec 1020 112 3721
spec 11186 1 11187
mp 1146 11188 3721
mp 592 11185 11189
mp 596 11172 11190
= 1 69
refl 59
law 11193
subst 11192 59 0 3721 11194
mp 11167 11191 11195
intro 11196
mp 11165 11166 11197
* 1222 457
* 240 1022
= 11199 11200
* 11199 193
* 11200 193
= 11202 11203
* 1187 494
* 11205 193
* 457 1222
* 11207 193
= 11206 11208
= 11205 11207
imp 11209 11210
* 1321 902
* 11212 193
= 11213 221
= 11212 5
imp 11214 11215
all 11216
spec 229 11199 3721
spec 11217 11200 11218
spec 11211 1 11219
* 11205 1
* 11207 1
= 11221 11222
* 11205 657
= 11224 1
* 69 457
* 1222 11226
* 11200 69
* 657 494
* 1187 11229
= 11230 1
* 1222 112
* 1187 127
= 11233 1
* 1022 17
* 11235 5
* 11236 240
* 11232 17
* 11238 457
= 11239 1
* 5 8812
* 240 494
* 17 11242
* 5 11243
+ 11241 11244
* 11207 657
= 1 11246
= 11246 1
+ 240 11242
* 11249 6175
* 457 902
+ 457 11251
* 11252 6185
= 11253 1
* 240 6175
* 11242 6175
+ 11255 11256
* 457 6185
* 11251 6185
+ 11258 11259
= 11260 1
+ 11241 11256
* 112 457
* 17 11263
+ 11264 11259
+ 11264 1
= 11265 11266
= 11259 1
* 17 494
* 5 11269
* 240 11270
* 17 7841
* 457 11272
= 11273 1
* 240 11269
* 5 11275
* 457 7841
* 17 11277
= 11278 70
= 11277 1
* 8812 494
* 11263 1
* 112 9839
= 11282 11283
spec 9137 240 9138
spec 11284 494 11285
* 9167 494
* 457 112
* 11288 902
* 1 902
= 11289 11290
= 9839 7978
spec 66 240 3721
spec 11292 17 11293
refl 11287
law 11295
subst 11291 9167 8812 11294 11296
= 1 11289
* 11288 1
* 457 601
= 11299 11300
* 9841 1
* 494 59
= 11302 11303
all 11304
spec 86 240 3721
spec 11305 17 11306
spec 11301 494 11307
subst 11298 11287 11275 11308 11296
subst 11280 11287 11281 11297 11309
subst 11280 11281 11243 11286 11310
refl 11276
law 11312
subst 11279 11275 11243 11311 11313
* 1790 11269
= 9830 9840
spec 9116 240 9117
spec 11316 11269 11317
* 240 5
* 11319 11269
* 7221 7841
* 1 7841
= 11321 11322
spec 11292 5 11293
refl 11320
law 11325
subst 11323 11319 1790 11324 11326
= 1 11321
* 7221 1
* 457 70
= 11329 11330
spec 11305 5 11306
spec 11331 11269 11332
subst 11328 11320 11271 11333 11326
subst 11274 11320 11315 11327 11334
subst 11274 11315 11276 11318 11335
subst 11274 11276 11244 11314 11336
* 494 6175
* 240 11338
* 902 6185
* 457 11340
= 11341 9839
= 11340 1
* 494 17
* 5 11344
* 902 112
* 17 11346
= 11347 70
* 902 1
= 11349 11290
spec 66 494 3721
spec 11350 17 11351
refl 11345
law 11353
subst 11348 11344 11269 11352 11354
* 1821 17
* 17 902
* 11357 1
* 17 11349
= 11358 11359
spec 9116 494 9117
spec 11360 17 11361
* 9841 17
* 902 17
* 11364 112
= 11365 2648
spec 11350 5 11351
refl 11363
law 11368
subst 11366 9841 1821 11367 11369
= 1 11365
* 11364 1
* 902 70
= 11372 11373
* 7240 1
* 935 59
= 11375 11376
all 11377
spec 86 494 3721
spec 11378 5 11379
spec 11374 17 11380
subst 11371 11363 11338 11381 11369
subst 11343 11363 11356 11370 11382
subst 11343 11356 11345 11362 11383
subst 11343 11345 11270 11355 11384
refl 11339
law 11386
subst 11342 11338 11270 11385 11387
* 11251 1
* 457 11349
= 11389 11390
spec 11305 494 11306
spec 11391 6175 11392
subst 11268 11339 11271 11388 11393
subst 11268 11271 11244 11337 11394
refl 11262
law 11396
subst 11267 11256 11244 11395 11397
+ 1 11259
= 11260 11399
= 11258 1
* 5 9167
* 17 11288
= 11403 70
refl 11402
law 11405
subst 11404 9167 8812 11294 11406
* 1790 17
spec 11316 17 11317
* 11319 17
* 7221 112
= 11411 2648
refl 11410
law 11413
subst 11412 11319 1790 11324 11414
= 1 11411
spec 11331 17 11332
subst 11416 11410 11255 11417 11414
subst 11401 11410 11408 11415 11418
subst 11401 11408 11402 11409 11419
subst 11401 11402 11241 11407 11420
refl 11257
law 11422
subst 11400 11255 11241 11421 11423
subst 11261 11262 11245 11398 11424
* 11252 1
+ 9839 11389
= 11426 11427
* 6689 1
+ 7418 59
= 11429 11430
all 11431
spec 80 240 3721
spec 11432 11242 11433
spec 11428 6175 11434
subst 11254 11257 11245 11425 11435
* 11249 69
* 11252 657
= 11438 11426
refl 11437
law 11440
subst 11439 69 6175 9125 11441
* 1 657
= 11246 11443
= 11207 1
* 240 9798
+ 51 902
* 457 11447
= 11448 1
* 240 51
+ 11450 11242
* 457 51
+ 11452 11251
+ 1 11251
= 11453 11454
spec 53 240 3721
refl 11451
law 11457
subst 11455 11450 240 11456 11458
* 457 428
+ 11452 9839
= 11460 11461
* 494 8
+ 9841 7418
= 11463 11464
all 11465
spec 74 240 3721
spec 11466 51 11467
spec 11462 494 11468
subst 11449 11451 11249 11459 11469
= 11207 9839
= 1222 1
+ 1 902
= 3892 11473
spec 15 494 3721
spec 11474 51 11475
= 1 2463
= 2463 1
+ 902 0
s 11479
= 11480 193
add0 494
law 11482
refl 9712
law 11484
subst 11481 9711 494 11483 11485
addS 494 0
law 11487
subst 11478 9712 1022 11486 11488
refl 3747
law 11490
subst 11477 3747 1022 11489 11491
subst 11472 3747 9798 11476 11492
refl 11200
law 11494
subst 11471 1022 9798 11493 11495
subst 11445 11446 11249 11470 11496
refl 11228
law 11498
subst 11444 11200 11249 11497 11499
subst 11248 11437 11250 11442 11500
subst 11248 11250 11245 11436 11501
subst 11247 11228 11245 11502 11499
+ 6175 11270
* 11504 240
+ 6185 11272
* 11506 457
= 11507 1
* 6175 240
* 11270 240
+ 11509 11510
* 6185 457
* 11272 457
+ 11512 11513
= 11514 1
+ 11241 11510
+ 11264 11513
= 11517 11266
= 11513 1
* 11269 240
* 5 11520
* 7841 457
* 17 11522
= 11523 70
= 11522 1
* 494 240
* 17 11526
* 902 457
* 112 11528
= 11529 601
spec 11350 240 11351
refl 11527
law 11532
subst 11530 11526 11242 11531 11533
* 7841 1
* 112 11349
= 11535 11536
spec 9137 494 9138
spec 11537 240 11538
subst 11525 11527 11243 11534 11539
refl 11521
law 11541
subst 11524 11520 11243 11540 11542
* 11272 1
* 17 11535
= 11544 11545
spec 9116 11269 9117
spec 11546 240 11547
subst 11519 11521 11244 11543 11548
refl 11516
law 11550
subst 11518 11510 11244 11549 11551
+ 1 11513
= 11514 11553
spec 9112 240 9118
refl 11511
law 11556
subst 11554 11509 11241 11555 11557
subst 11515 11516 11245 11552 11558
* 11506 1
+ 9110 11544
= 11560 11561
+ 7208 5
* 11563 1
* 7208 1
+ 11565 59
= 11564 11566
all 11567
spec 80 6175 3721
spec 11568 11270 11569
spec 11562 240 11570
subst 11508 11511 11245 11559 11571
= 11239 7978
= 11238 1
+ 17 11269
* 11575 5
+ 112 7841
* 11577 17
= 11578 1
* 11269 5
+ 69 11580
* 7841 17
+ 657 11582
= 11583 1
+ 6175 11580
+ 6185 11582
= 11586 6190
= 11582 1
* 17 1821
* 112 11357
= 11590 1
* 6175 494
spec 9112 494 9118
* 69 494
* 657 902
= 11595 11290
refl 11594
law 11597
subst 11596 69 6175 9125 11598
= 1 11595
spec 9132 494 9139
subst 11600 11594 11589 11601 11598
subst 11591 11594 11592 11599 11602
subst 11591 11592 11270 11593 11603
* 17 9841
* 112 11364
= 11606 601
refl 11605
law 11608
subst 11607 9841 1821 11367 11609
spec 11537 5 11538
subst 11588 11605 11589 11610 11611
subst 11588 11589 11270 11604 11612
refl 11585
law 11614
subst 11587 11580 11270 11613 11615
+ 1 11582
= 11583 11617
refl 11581
law 11619
subst 11618 69 6175 9125 11620
subst 11584 11585 11504 11616 11621
* 11577 1
+ 601 11535
= 11623 11624
spec 9871 11269 9872
spec 11625 5 11626
subst 11579 11581 11504 11622 11627
= 11238 9737
= 11232 1
* 9798 17
* 11447 112
= 11632 1
+ 8255 11344
+ 9882 11346
= 11635 1
+ 17 11344
+ 112 11346
= 11638 113
refl 11637
law 11640
subst 11639 11344 11269 11352 11641
+ 1 11346
= 11635 11643
refl 11634
law 11645
subst 11644 8255 17 9893 11646
subst 11636 11637 11575 11642 11647
* 11447 1
+ 55 11349
= 11649 11650
spec 9904 494 9905
spec 11651 17 11652
subst 11633 11634 11575 11648 11653
= 11232 2648
refl 11235
law 11656
subst 11655 1022 9798 11493 11657
subst 11630 11631 11575 11654 11658
refl 11236
law 11660
subst 11629 11235 11575 11659 11661
subst 11574 11576 11504 11628 11662
refl 11237
law 11664
subst 11573 11236 11504 11663 11665
subst 11240 11505 11245 11572 11666
subst 11240 11245 11228 11503 11667
= 1 11239
* 1321 240
s 11670
+ 11671 1
= 11672 2022
imp 11673 89
all 11674
imp 11675 89
+ 2027 11670
= 17 11677
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
imp 11676 11682
imp 11683 89
imp 11684 89
imp 2019 11685
imp 11686 89
imp 11687 89
imp 372 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
* 1514 457
s 11697
+ 11698 1
= 11699 2089
imp 11700 89
all 11701
imp 11702 89
+ 2094 11697
= 17 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
imp 11711 89
imp 2086 11712
imp 11713 89
imp 11714 89
imp 372 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
+ 1022 127
= 11724 1222
+ 2199 1
= 11726 1222
imp 11727 89
all 11728
imp 11729 89
= 240 0
imp 11730 11731
= 6004 1187
imp 11733 89
all 11734
imp 11735 89
= 9310 1085
= 1046 9425
imp 11738 89
all 11739
imp 11740 89
+ 9430 240
= 17 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11741 11747
imp 11748 89
imp 11749 89
imp 9422 11750
imp 11751 89
imp 11752 89
imp 372 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
* 59 935
= 11762 17
imp 11763 89
imp 1146 11764
imp 11765 89
imp 11766 89
imp 9346 11767
imp 11768 89
imp 11769 89
imp 11761 11770
imp 11771 89
imp 11772 89
imp 11737 11773
imp 11774 89
imp 11775 89
all 11776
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
imp 11736 11787
imp 11788 89
imp 11732 11789
imp 11790 89
+ 2020 1
= 11792 1187
imp 11793 89
all 11794
imp 11795 89
= 457 0
imp 11796 11797
= 6073 1321
imp 11799 89
all 11800
imp 11801 89
= 9414 1048
= 1046 9531
imp 11804 89
all 11805
imp 11806 89
+ 9536 240
= 17 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11807 11813
imp 11814 89
imp 11815 89
imp 9528 11816
imp 11817 89
imp 11818 89
imp 372 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
* 59 1036
= 11828 17
imp 11829 89
imp 1146 11830
imp 11831 89
imp 11832 89
imp 9450 11833
imp 11834 89
imp 11835 89
imp 11827 11836
imp 11837 89
imp 11838 89
imp 11803 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11802 11853
imp 11854 89
imp 11798 11855
imp 11856 89
+ 1222 240
= 11858 1187
* 1085 494
s 11860
+ 11861 1
= 11862 10509
imp 11863 89
all 11864
imp 11865 89
+ 10514 11860
= 17 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11866 11872
imp 11873 89
imp 11874 89
imp 10506 11875
imp 11876 89
imp 11877 89
imp 372 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
* 11232 1
* 11887 457
= 11888 11233
imp 11151 11889
imp 11723 11890
imp 11886 11891
imp 11859 11892
imp 11857 11893
+ 2087 1
= 11895 1321
imp 11896 89
all 11897
imp 11898 89
= 494 0
imp 11899 11900
= 6411 1514
imp 11902 89
all 11903
imp 11904 89
= 9520 3906
= 169 6984
imp 11907 89
all 11908
imp 11909 89
imp 11910 396
all 11911
all 11912
s 4751
* 11914 5
s 11915
= 1046 11916
imp 11917 89
all 11918
imp 11919 89
* 1 11916
+ 11921 240
= 17 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11920 11927
imp 11928 89
imp 11929 89
imp 11913 11930
imp 11931 89
imp 11932 89
imp 372 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
* 59 1179
= 11942 17
imp 11943 89
imp 1146 11944
imp 11945 89
imp 11946 89
imp 9556 11947
imp 11948 89
imp 11949 89
imp 11941 11950
imp 11951 89
imp 11952 89
imp 11906 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11905 11967
imp 11968 89
imp 11901 11969
imp 11970 89
+ 1187 457
= 11972 1321
* 1048 902
s 11974
+ 11975 1
= 11976 9229
imp 11977 89
all 11978
imp 11979 89
+ 9234 11974
= 17 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
imp 11980 11986
imp 11987 89
imp 11988 89
imp 9226 11989
imp 11990 89
imp 11991 89
imp 372 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
= 5017 11670
imp 4973 12001
imp 10641 12002
imp 12000 12003
imp 11973 12004
imp 11971 12005
all 12006
+ 10507 1
= 12008 1514
imp 12009 89
all 12010
imp 12011 89
= 902 0
imp 12012 12013
= 6579 1085
imp 12015 89
all 12016
imp 12017 89
+ 3906 112
= 12019 4534
= 169 8997
imp 12021 89
all 12022
imp 12023 89
imp 12024 396
all 12025
all 12026
s 6805
* 12028 5
s 12029
= 1046 12030
imp 12031 89
all 12032
imp 12033 89
* 1 12030
+ 12035 240
= 17 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12034 12041
imp 12042 89
imp 12043 89
imp 12027 12044
imp 12045 89
imp 12046 89
imp 372 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
= 239 11916
imp 12056 89
all 12057
imp 12058 89
+ 11921 127
= 17 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 12059 12065
imp 12066 89
imp 12067 89
imp 11913 12068
imp 12069 89
imp 12070 89
imp 372 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
* 59 1084
= 12080 17
imp 12081 89
imp 1146 12082
imp 12083 89
imp 12084 89
imp 12079 12085
imp 12086 89
imp 12087 89
imp 12055 12088
imp 12089 89
imp 12090 89
imp 12020 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12018 12105
imp 12106 89
imp 12014 12107
imp 12108 89
+ 1321 494
= 12110 1514
imp 5000 1148
imp 9254 12112
imp 10732 12113
imp 12111 12114
imp 12109 12115
all 12116
all 12117
+ 9227 1
= 12119 1085
imp 12120 89
all 12121
imp 12122 89
= 935 0
imp 12123 12124
= 6784 1048
imp 12126 89
all 12127
imp 12128 89
+ 4534 112
= 12130 4642
s 6976
= 169 12132
imp 12133 89
all 12134
imp 12135 89
imp 12136 396
all 12137
all 12138
s 6984
* 12140 5
s 12141
= 1046 12142
imp 12143 89
all 12144
imp 12145 89
* 1 12142
+ 12147 240
= 17 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12146 12153
imp 12154 89
imp 12155 89
imp 12139 12156
imp 12157 89
imp 12158 89
imp 372 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
= 239 12030
imp 12168 89
all 12169
imp 12170 89
+ 12035 127
= 17 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12171 12177
imp 12178 89
imp 12179 89
imp 12027 12180
imp 12181 89
imp 12182 89
imp 372 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
* 59 1047
= 12192 17
imp 12193 89
imp 1146 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12199 89
imp 12167 12200
imp 12201 89
imp 12202 89
imp 12131 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12129 12217
imp 12218 89
imp 12125 12219
imp 12220 89
imp 1146 11763
imp 9346 12222
imp 11761 12223
imp 11737 12224
imp 12221 12225
all 12226
all 12227
all 12228
+ 9319 1
= 12230 1048
imp 12231 89
all 12232
imp 12233 89
imp 12234 1028
= 6965 3906
imp 12236 89
all 12237
imp 12238 89
+ 4642 112
= 12240 4751
s 8989
= 169 12242
imp 12243 89
all 12244
imp 12245 89
imp 12246 396
all 12247
all 12248
s 8997
* 12250 5
s 12251
= 1046 12252
imp 12253 89
all 12254
imp 12255 89
* 1 12252
+ 12257 240
= 17 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12256 12263
imp 12264 89
imp 12265 89
imp 12249 12266
imp 12267 89
imp 12268 89
imp 372 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
= 239 12142
imp 12278 89
all 12279
imp 12280 89
+ 12147 127
= 17 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12281 12287
imp 12288 89
imp 12289 89
imp 12139 12290
imp 12291 89
imp 12292 89
imp 372 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 1152
imp 12302 89
imp 12303 89
imp 12277 12304
imp 12305 89
imp 12306 89
imp 12241 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12239 12321
imp 12322 89
imp 12235 12323
imp 12324 89
imp 9450 1252
imp 11827 12326
imp 11803 12327
imp 12325 12328
all 12329
all 12330
all 12331
all 12332
+ 9423 1
= 12334 457
imp 12335 89
all 12336
imp 12337 89
imp 12338 1028
= 1030 4534
imp 12340 89
all 12341
imp 12342 89
= 1035 6805
v n23
s 12345
= 169 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 396
all 12351
all 12352
s 12132
* 12354 5
s 12355
= 1046 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 240
= 17 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
imp 12369 89
imp 12353 12370
imp 12371 89
imp 12372 89
imp 372 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 1155
imp 12382 89
imp 12383 89
imp 12344 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12343 12398
imp 12399 89
imp 12339 12400
imp 12401 89
= 1177 3906
imp 11941 1253
imp 12403 12404
imp 12402 12405
all 12406
all 12407
all 12408
all 12409
all 12410
spec 1262 1222 3721
spec 12411 1022 12412
spec 12333 240 12413
spec 12229 127 12414
spec 12118 11232 12415
spec 12007 11235 12416
spec 11894 5 12417
mp 11791 12418 3721
= 11858 1
s 10766
+ 902 240
s 12422
= 12423 193
refl 12421
law 12425
subst 12424 10766 902 3721 12426
+ 127 494
+ 51 12428
= 1 12423
= 12423 1
+ 12428 51
+ 240 902
+ 12433 51
= 12434 1
+ 127 9798
+ 240 428
+ 51 2436
= 12437 12438
+ 457 8
+ 5 1030
= 12440 12441
all 12442
spec 34 127 3721
spec 12443 51 12444
spec 12439 494 12445
+ 127 3747
+ 240 2463
= 12448 2436
refl 12447
law 12450
subst 12449 3747 9798 11476 12451
+ 12433 1
+ 240 3892
= 12453 12454
+ 6520 1
= 12456 12440
all 12457
spec 23 127 3721
spec 12458 494 12459
spec 12455 51 12460
subst 12435 12447 12436 12452 12461
subst 12435 12436 12429 12446 12462
s 12428
= 1 12434
+ 12428 0
s 12466
+ 12433 0
s 12468
= 12469 193
add0 12428
law 12471
refl 12467
law 12473
subst 12470 12466 12428 12472 12474
addS 12428 0
law 12476
subst 12435 12467 12464 12475 12477
refl 12432
law 12479
subst 12465 12432 12464 12478 12480
spec 11474 127 11475
subst 12424 10766 12428 12482 12426
subst 12431 12464 12432 12481 12483
subst 12431 12432 12429 12463 12484
subst 12430 12421 12429 12485 12426
+ 9798 127
+ 11447 240
= 12488 1
+ 51 10766
+ 51 12422
= 12491 428
refl 12490
law 12493
subst 12492 10766 12428 12482 12494
+ 11447 1
+ 51 3892
= 12496 12497
spec 4138 494 4139
spec 12498 127 12499
subst 12489 12490 12429 12495 12500
+ 1 240
= 11858 12502
refl 11724
law 12504
subst 12503 1022 9798 11493 12505
subst 12420 12487 12429 12501 12506
subst 12420 12429 12421 12486 12507
subst 12420 12421 1222 12427 12508
mp 11725 12419 12509
= 2719 1516
imp 12511 89
all 12512
imp 12513 89
+ 1521 457
= 17 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
imp 12522 89
imp 1513 12523
imp 12524 89
imp 12525 89
imp 372 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
= 400 1087
imp 12535 89
all 12536
imp 12537 89
+ 1092 112
= 17 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12538 12544
imp 12545 89
imp 12546 89
imp 1083 12547
imp 12548 89
imp 12549 89
imp 372 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
* 1085 112
s 12559
+ 12560 1
= 12561 10509
imp 12562 89
all 12563
imp 12564 89
+ 10514 12559
= 17 12566
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 12565 12571
imp 12572 89
imp 12573 89
imp 10506 12574
imp 12575 89
imp 12576 89
imp 372 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12558 12585
spec 1013 902 3721
spec 12586 112 12587
mp 12534 12588 3721
mp 11723 12510 12589
= 400 1516
imp 12591 89
all 12592
imp 12593 89
+ 1521 112
= 17 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
imp 12602 89
imp 1513 12603
imp 12604 89
imp 12605 89
imp 372 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
* 1514 112
s 12615
+ 12616 1
= 12617 2089
imp 12618 89
all 12619
imp 12620 89
+ 2094 12615
= 17 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12629 89
imp 2086 12630
imp 12631 89
imp 12632 89
imp 372 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12614 12641
spec 1013 494 3721
spec 12642 17 12643
mp 1348 12644 3721
mp 11696 12590 12645
mp 1941 12646 3721
subst 11669 11237 11232 12647 11665
subst 11234 11237 11228 11668 12648
* 1187 1
= 11230 12650
= 10766 902
imp 6214 11797
imp 3933 11833
imp 12654 89
imp 12655 89
imp 6107 12656
imp 12657 89
imp 12658 89
imp 6220 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 6219 12673
imp 12674 89
imp 12653 12675
imp 12676 89
imp 6534 11900
imp 4561 11947
imp 12679 89
imp 12680 89
imp 6447 12681
imp 12682 89
imp 12683 89
imp 6540 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 6539 12698
imp 12699 89
imp 12678 12700
imp 12701 89
= 12422 935
= 1023 1087
imp 12704 89
all 12705
imp 12706 89
+ 1092 494
= 17 12708
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 12707 12713
imp 12714 89
imp 12715 89
imp 1083 12716
imp 12717 89
imp 12718 89
imp 372 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
* 601 494
= 12728 127
imp 11151 12729
imp 12534 12730
imp 12727 12731
imp 12703 12732
imp 12702 12733
imp 6703 12013
imp 4669 12085
imp 12736 89
imp 12737 89
imp 6615 12738
imp 12739 89
imp 12740 89
imp 6709 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 6708 12755
imp 12756 89
imp 12735 12757
imp 12758 89
+ 935 457
= 12760 1036
= 6004 1050
imp 12762 89
all 12763
imp 12764 89
+ 1055 902
= 17 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12765 12771
imp 12772 89
imp 12773 89
imp 1045 12774
imp 12775 89
imp 12776 89
imp 372 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
= 1147 240
imp 4973 12786
imp 1112 12787
imp 12785 12788
imp 12761 12789
imp 12759 12790
all 12791
imp 6918 12124
imp 4778 12197
imp 12794 89
imp 12795 89
imp 6832 12796
imp 12797 89
imp 12798 89
imp 6924 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 6923 12813
imp 12814 89
imp 12793 12815
imp 12816 89
+ 1036 494
= 12818 1179
imp 5000 11763
imp 3028 12820
imp 6038 12821
imp 12819 12822
imp 12817 12823
all 12824
all 12825
= 1036 0
imp 8905 12827
* 59 1076
= 12829 17
imp 12830 89
imp 1146 12831
imp 12832 89
imp 12833 89
imp 8937 12834
imp 12835 89
imp 12836 89
imp 7011 12837
imp 12838 89
imp 12839 89
imp 8913 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 8911 12854
imp 12855 89
imp 12828 12856
imp 12857 89
imp 1146 11829
imp 3933 12859
imp 6107 12860
imp 6220 12861
imp 12858 12862
all 12863
all 12864
all 12865
= 8978 1047
imp 12867 89
all 12868
imp 12869 89
imp 12870 1028
+ 1047 1
= 12872 1076
imp 12873 89
all 12874
imp 12875 89
+ 3488 112
= 12877 3618
= 239 6986
imp 12879 89
all 12880
imp 12881 89
+ 6991 127
= 17 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 12882 12888
imp 12889 89
imp 12890 89
imp 6983 12891
imp 12892 89
imp 12893 89
imp 372 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 1152
imp 12903 89
imp 12904 89
imp 9024 12905
imp 12906 89
imp 12907 89
imp 12878 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12876 12922
imp 12923 89
imp 12871 12924
imp 12925 89
imp 4561 1252
imp 6447 12927
imp 6540 12928
imp 12926 12929
all 12930
all 12931
all 12932
all 12933
+ 4534 1
= 12935 457
imp 12936 89
all 12937
imp 12938 89
imp 12939 1028
= 1030 1038
imp 12941 89
all 12942
imp 12943 89
= 1035 4634
= 169 12345
imp 12946 89
all 12947
imp 12948 89
imp 12949 396
all 12950
all 12951
* 12132 5
s 12953
= 1046 12954
imp 12955 89
all 12956
imp 12957 89
* 1 12954
+ 12959 240
= 17 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12958 12965
imp 12966 89
imp 12967 89
imp 12952 12968
imp 12969 89
imp 12970 89
imp 372 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 1155
imp 12980 89
imp 12981 89
imp 12945 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12944 12996
imp 12997 89
imp 12940 12998
imp 12999 89
= 1177 1076
imp 6615 1253
imp 13001 13002
imp 13000 13003
all 13004
all 13005
all 13006
all 13007
all 13008
spec 1262 902 3721
spec 13009 494 13010
spec 12934 457 13011
spec 12866 127 13012
spec 12826 112 13013
spec 12792 17 13014
spec 12734 5 13015
mp 12677 13016 3721
mp 12652 13017 3721
mp 12534 13018 3721
mp 1348 13019 3721
mp 1941 13020 3721
refl 11227
law 13022
subst 12651 11226 112 13021 13023
subst 11231 11232 11228 12649 13024
* 5 7416
* 17 11251
* 5 13027
+ 13026 13028
= 1 11230
* 11447 13026
+ 51 935
* 17 7512
* 13032 13033
= 13034 1
* 51 13026
* 902 13026
+ 13036 13037
* 51 13033
* 935 13033
+ 13039 13040
= 13041 1
+ 13026 13037
+ 13033 13040
+ 13033 1
= 13044 13045
= 13040 1
* 902 7416
* 5 13048
* 935 7512
* 17 13050
= 13051 70
= 13050 1
* 17 11528
* 935 494
* 112 13055
= 13056 601
* 935 1
* 1 935
= 13058 13059
spec 66 902 3721
spec 13060 457 13061
refl 13054
law 13063
subst 13057 11528 11251 13062 13064
* 11357 457
* 112 935
* 13067 1
* 112 13058
= 13068 13069
spec 9137 902 9138
spec 13070 457 13071
* 11364 457
* 935 112
* 13074 494
= 13075 7419
spec 13060 17 13061
refl 13073
law 13078
subst 13076 11364 11357 13077 13079
= 1 13075
* 13074 1
* 935 601
= 13082 13083
* 1036 5
* 13085 1
* 1036 59
= 13086 13087
all 13088
spec 86 902 3721
spec 13089 17 13090
spec 13084 457 13091
subst 13081 13073 13048 13092 13079
subst 13053 13073 13066 13080 13093
subst 13053 13066 13054 13072 13094
subst 13053 13054 13027 13065 13095
refl 13049
law 13097
subst 13052 13048 13027 13096 13098
* 2618 7416
* 17 935
* 13101 1
* 17 13058
= 13102 13103
spec 9116 902 9117
spec 13104 7416 13105
* 7228 7416
* 935 17
* 13108 7512
* 1 7512
= 13109 13110
spec 13060 5 13061
refl 13107
law 13113
subst 13111 7228 2618 13112 13114
= 1 13109
* 13108 1
* 935 70
= 13117 13118
spec 13089 5 13090
spec 13119 7416 13120
subst 13116 13107 13037 13121 13114
subst 13047 13107 13100 13115 13122
subst 13047 13100 13049 13106 13123
subst 13047 13049 13028 13099 13124
refl 13043
law 13126
subst 13046 13037 13028 13125 13127
+ 1 13040
= 13041 13129
spec 56 13026 3721
refl 13038
law 13132
subst 13130 13036 13026 13131 13133
subst 13042 13043 13029 13128 13134
* 13032 1
+ 55 13058
= 13136 13137
spec 9904 902 9905
spec 13138 13026 13139
subst 13035 13038 13029 13135 13140
* 11447 11226
* 13032 11229
= 13143 13136
= 11229 1
* 6175 457
spec 9112 457 9118
= 11229 7419
refl 11226
law 13149
subst 13148 69 6175 9125 13150
subst 13145 13146 13026 13147 13151
refl 13142
law 13153
subst 13144 11226 13026 13152 13154
* 1 11229
= 11230 13156
= 1187 1
+ 1 935
= 4520 13159
spec 15 902 3721
spec 13160 51 13161
= 1 2503
= 2503 1
+ 935 0
s 13165
= 13166 193
add0 902
law 13168
refl 11480
law 13170
subst 13167 11479 902 13169 13171
addS 902 0
law 13173
subst 13164 11480 1222 13172 13174
refl 2463
law 13176
subst 13163 2463 1222 13175 13177
subst 13158 2463 11447 13162 13178
subst 13157 1222 11447 13179 13023
subst 11231 13142 13031 13155 13180
subst 11231 13031 13029 13141 13181
subst 13030 11227 13029 13182 13023
* 11252 6175
* 494 935
+ 494 13185
* 13186 6185
= 13187 1
* 457 6175
* 11251 6175
+ 13189 13190
* 494 6185
* 13185 6185
+ 13192 13193
= 13194 1
+ 13026 13190
+ 13033 13193
= 13197 13045
= 13193 1
* 5 11357
* 457 13200
* 17 13067
* 494 13202
= 13203 1
* 457 11357
* 5 13205
* 494 13067
* 17 13207
= 13208 70
= 13207 1
* 7416 902
spec 9850 902 9851
* 7221 902
* 7186 935
= 13214 13059
refl 13213
law 13216
subst 13215 7221 7416 7422 13217
= 1 13214
* 7186 1
* 494 601
= 13220 13221
* 7228 1
* 902 59
= 13223 13224
all 13225
spec 86 457 3721
spec 13226 17 13227
spec 13222 902 13228
subst 13219 13213 13205 13229 13217
subst 13210 13213 13211 13218 13230
subst 13210 13211 13027 13212 13231
refl 13206
law 13233
subst 13209 13205 13027 13232 13234
* 1757 11357
* 11269 1
* 17 7418
= 13237 13238
spec 9116 457 9117
spec 13239 11357 13240
* 9178 11357
* 11344 13067
* 1 13067
= 13243 13244
spec 7420 5 7421
refl 13242
law 13247
subst 13245 9178 1757 13246 13248
= 1 13243
* 11344 1
* 494 70
= 13251 13252
spec 13226 5 13227
spec 13253 11357 13254
subst 13250 13242 13201 13255 13248
subst 13204 13242 13236 13249 13256
subst 13204 13236 13206 13241 13257
subst 13204 13206 13028 13235 13258
* 902 6175
* 457 13260
* 935 6185
* 494 13262
= 13263 7418
= 13262 1
* 5 11364
* 17 13074
= 13267 70
refl 13266
law 13269
subst 13268 11364 11357 13077 13270
* 2618 17
spec 13104 17 13105
* 7228 17
* 13108 112
= 13275 2648
refl 13274
law 13277
subst 13276 7228 2618 13112 13278
= 1 13275
spec 13119 17 13120
subst 13280 13274 13260 13281 13278
subst 13265 13274 13272 13279 13282
subst 13265 13272 13266 13273 13283
subst 13265 13266 13200 13271 13284
refl 13261
law 13286
subst 13264 13260 13200 13285 13287
* 13185 1
* 494 13058
= 13289 13290
spec 13226 902 13227
spec 13291 6175 13292
subst 13199 13261 13201 13288 13293
subst 13199 13201 13028 13259 13294
refl 13196
law 13296
subst 13198 13190 13028 13295 13297
+ 1 13193
= 13194 13299
= 13192 1
* 5 7221
* 17 7186
= 13303 70
refl 13302
law 13305
subst 13304 7221 7416 7422 13306
* 1757 17
spec 13239 17 13240
* 9178 17
* 11344 112
= 13311 2648
refl 13310
law 13313
subst 13312 9178 1757 13246 13314
= 1 13311
spec 13253 17 13254
subst 13316 13310 13189 13317 13314
subst 13301 13310 13308 13315 13318
subst 13301 13308 13302 13309 13319
subst 13301 13302 13026 13307 13320
refl 13191
law 13322
subst 13300 13189 13026 13321 13323
subst 13195 13196 13029 13298 13324
* 13186 1
+ 7418 13289
= 13326 13327
* 6904 1
+ 11349 59
= 13329 13330
all 13331
spec 80 457 3721
spec 13332 11251 13333
spec 13328 6175 13334
subst 13188 13191 13029 13325 13335
* 11252 69
* 13186 657
= 13338 13326
refl 13337
law 13340
subst 13339 69 6175 9125 13341
= 11224 11443
= 11205 1
* 11447 457
* 13032 494
= 13346 1
* 51 457
+ 13348 11528
* 51 494
+ 13350 13055
= 13351 1
+ 457 11528
+ 494 13055
= 13354 2998
refl 13353
law 13356
subst 13355 11528 11251 13062 13357
+ 1 13055
= 13351 13359
spec 56 457 3721
refl 13349
law 13362
subst 13360 13348 457 13361 13363
subst 13352 13353 11252 13358 13364
spec 13138 457 13139
subst 13347 13349 11252 13365 13366
= 11205 7419
refl 11199
law 13369
subst 13368 1222 11447 13179 13370
subst 13344 13345 11252 13367 13371
* 11199 69
refl 13373
law 13374
subst 13343 11199 11252 13372 13375
subst 11225 13337 13184 13342 13376
subst 11225 13184 13029 13336 13377
subst 11225 13029 11227 13183 13378
subst 11225 11227 11228 13025 13379
subst 11223 69 193 3721 13380
mp 11204 11220 13381
mp 11201 3721 13382
intro 13383
gen 13384
mp 11163 11198 13385
intro 13386
dne 13387
mp 11160 3721 13388
intro 13389
gen 13390
mp 4221 4222 13391
intro 13392
dne 13393
mp 11157 3721 13394
intro 13395
gen 13396
mp 11153 11154 13397
intro 13398
dne 13399
mp 11155 3721 13400
intro 13401
gen 13402
mp 11153 11154 13403
intro 13404
dne 13405
mp 11140 3721 13406
intro 13407
gen 13408
mp 1310 11139 13409
intro 13410
dne 13411
mp 2371 3721 13412
intro 13413
= 249 2445
imp 1589 191
imp 1499 13416
= 2719 17
imp 13418 89
all 13419
imp 13420 89
imp 13421 191
= 25 457
imp 13423 89
all 13424
imp 13425 89
= 1177 935
imp 2754 1275
imp 13428 89
imp 13429 89
imp 13427 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13426 13444
imp 13445 89
imp 13422 13446
imp 13447 89
imp 13448 191
imp 13421 13449
all 13450
spec 1300 112 3721
spec 13451 17 13452
spec 13417 5 13453
mp 1305 13454 3721
mp 1402 13455 3721
subst 4925 5 0 13456 5010
* 238 0
* 1 261
= 13458 13459
imp 2077 191
imp 2114 2050
imp 13462 89
imp 13463 89
imp 2079 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 245 13478
imp 13479 89
imp 13461 13480
imp 13481 89
imp 13482 191
imp 2077 13483
= 10489 17
imp 13485 89
all 13486
imp 13487 89
imp 13488 191
= 25 458
imp 13490 89
all 13491
imp 13492 89
= 1177 1187
imp 10534 1275
imp 13495 89
imp 13496 89
imp 13494 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13493 13511
imp 13512 89
imp 13489 13513
imp 13514 89
imp 13515 191
imp 13488 13516
all 13517
spec 1300 261 3721
spec 13518 168 13519
spec 13484 1 13520
= 2073 6
imp 13522 89
all 13523
imp 13524 89
imp 11134 13525
spec 175 261 3721
spec 13526 17 13527
mp 1305 13528 3721
mp 2255 13521 13529
mp 2368 13530 3721
subst 5014 1 0 13531 5126
= 13458 1
* 0 168
= 1 11107
= 11107 1
* 0 4350
spec 49 4350 3721
= 11107 48
= 261 1
+ 17 51
spec 10994 51 10995
= 1 3733
= 3733 1
+ 17 0
s 13545
= 10287 193
add0 17
law 13548
refl 13546
law 13550
subst 13547 13545 17 13549 13551
addS 17 0
law 13553
subst 13544 13546 168 13552 13554
refl 13541
law 13556
subst 13543 13541 168 13555 13557
subst 13540 13541 4350 13542 13558
refl 13534
law 13560
subst 13539 168 4350 13559 13561
subst 13536 13537 0 13538 13562
subst 13535 13534 0 13563 13561
* 4118 0
mul0 4118
law 13566
* 1 0
= 13458 13568
* 261 0
refl 13570
law 13571
subst 13569 261 4118 10302 13572
subst 13533 13565 0 13567 13573
subst 13533 0 13534 13564 13574
subst 13460 0 1 13532 13575
subst 13415 0 5 13457 13576
mp 2371 3721 13577
intro 13578
mp 11130 13414 13579
intro 13580
dne 13581
intro 13582
intro 13583
gen 13584
gen 13585
gen 13586
gen 13587
mp 2377 11129 13588
intro 13589
imp 635 627
spec 206 5 3721
spec 13591 1 13592
mp 200 13593 3721
imp 4164 89
spec 4163 1 3721
intro 3721
mp 2337 3721 13597
mp 117 3721 3721
intro 13599
dne 13600
intro 13601
mp 2338 13598 13602
intro 13603
mp 2341 13596 13604
intro 13605
mp 13595 3721 13606
intro 13607
gen 13608
mp 203 13594 13609
intro 13610
dne 13611
mp 2344 3721 13612
intro 13613
+ 1 0
= 13615 5
imp 204 13616
imp 108 1890
imp 13618 89
imp 13617 13619
imp 13620 89
spec 2342 0 3721
+ 5 0
= 13623 1
spec 214 1 3721
spec 213 5 13625
mp 204 13626 3721
mp 108 13627 3721
add0 1
law 13629
subst 13624 1 5 13628 13630
intro 13631
mp 13617 3721 13632
refl 0
law 13634
intro 13635
mp 13618 13633 13636
intro 13637
mp 13621 13622 13638
intro 13639
mp 2344 3721 13640
intro 13641
mp 200 13614 13642
intro 13643
dne 13644
gen 13645
gen 13646
mp 2346 13590 13647
intro 13648
spec 1017 1 3721
imp 2802 1742
imp 13651 89
imp 13652 89
imp 1941 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 1427 89
all 13665
= 1046 17
imp 13667 89
all 13668
imp 13669 89
imp 13670 191
= 1177 902
imp 1541 1275
imp 13673 89
imp 13674 89
imp 13672 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 4168 13689
imp 13690 89
imp 13671 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
spec 2319 17 3721
spec 13696 5 13697
imp 2594 89
all 13699
imp 13700 89
= 657 59
imp 13702 89
imp 2802 13703
imp 13704 89
imp 13705 89
imp 1941 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
spec 13699 59 3721
= 1046 1121
imp 13716 89
all 13717
imp 13718 89
+ 1126 240
= 17 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13719 13725
imp 13726 89
imp 13727 89
imp 1119 13728
imp 13729 89
imp 13730 89
imp 372 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
= 69 70
imp 13740 89
imp 1589 13741
imp 13742 89
imp 13743 89
imp 13739 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
spec 13712 5 3721
= 59 59
imp 13751 89
imp 1427 13752
imp 13753 89
imp 13754 89
imp 563 13755
imp 13756 89
spec 13747 1 3721
mp 563 3721 3721
mp 1427 3721 3721
mp 13751 13760 11194
intro 13761
mp 13754 13759 13762
intro 13763
mp 13757 13758 13764
intro 13765
mp 13749 13750 13766
intro 13767
mp 13714 13715 13768
intro 13769
mp 13701 3721 13770
intro 13771
gen 13772
mp 13666 13698 13773
intro 13774
dne 13775
mp 13664 3721 13776
intro 13777
gen 13778
mp 1016 13650 13779
intro 13780
dne 13781
gen 13782
gen 13783
mp 2336 13649 13784
intro 13785
+ 8313 1
= 13787 17
imp 13788 89
all 13789
imp 13790 89
imp 13791 191
= 25 261
imp 13793 89
all 13794
imp 13795 89
= 1177 458
= 1046 2201
imp 13798 89
all 13799
imp 13800 89
+ 2206 240
= 17 13802
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 13801 13807
imp 13808 89
imp 13809 89
imp 2198 13810
imp 13811 89
imp 13812 89
imp 372 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 1275
imp 13822 89
imp 13823 89
imp 13797 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13796 13838
imp 13839 89
imp 13792 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
all 13845
imp 2319 13846
all 13847
imp 588 191
= 25 0
imp 13850 89
all 13851
imp 13852 89
= 1177 0
= 1046 359
imp 13855 89
all 13856
imp 13857 89
+ 364 240
= 17 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13858 13864
imp 13865 89
imp 13866 89
imp 399 13867
imp 13868 89
imp 13869 89
imp 372 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13878 1275
imp 13879 89
imp 13880 89
imp 13854 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13853 13895
imp 13896 89
imp 13849 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
all 13902
ind 2319
imp 592 1890
imp 216 89
all 13906
imp 13907 89
= 1892 0
imp 13878 1950
imp 13910 89
imp 13911 89
imp 13909 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13908 13926
imp 13927 89
imp 13905 13928
imp 13929 89
spec 13900 0 3721
imp 592 13930
spec 1973 0 3721
spec 13932 1 13933
imp 11169 592
imp 97 13935
spec 210 0 3721
spec 13936 1 13937
spec 97 1 3721
mp 97 13938 13939
subst 191 0 1 3721 13635
mp 191 3721 13941
intro 13942
mp 11169 13940 13943
mp 592 13934 13944
mp 13930 13931 13945
intro 13946
mp 13902 3721 13947
intro 13948
imp 592 1615
imp 13878 2158
imp 13951 89
imp 13952 89
imp 13909 13953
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
imp 13908 13967
imp 13968 89
imp 13950 13969
imp 13970 89
spec 13900 51 3721
subst 5014 1 0 3721 5126
spec 1706 0 3721
subst 13971 0 1 13973 13974
mp 13971 13972 13975
intro 13976
mp 13902 3721 13977
intro 13978
mp 192 13949 13979
intro 13980
dne 13981
gen 13982
mp 13903 13904 13983
spec 198 1 3721
mp 192 13985 3721
= 2251 112
imp 13987 89
all 13988
imp 13989 89
imp 13990 191
= 113 238
imp 13992 89
all 13993
imp 13994 89
= 1312 1022
imp 2285 1406
imp 13997 89
imp 13998 89
imp 13996 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 13995 14013
imp 14014 89
imp 13991 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 8368 191
= 25 127
imp 14022 89
all 14023
imp 14024 89
= 1177 494
imp 1348 1275
imp 14027 89
imp 14028 89
imp 14026 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14025 14043
imp 14044 89
imp 14021 14045
imp 14046 89
imp 14047 89
all 14048
spec 13696 1 3721
= 2073 127
imp 14051 89
all 14052
imp 14053 89
imp 14054 191
= 128 241
imp 14056 89
all 14057
imp 14058 89
= 1505 1222
imp 2114 1568
imp 14061 89
imp 14062 89
imp 14060 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14059 14077
imp 14078 89
imp 14055 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
= 1046 261
imp 14085 89
all 14086
imp 14087 89
imp 14088 191
= 2190 902
imp 1541 2229
imp 14091 89
imp 14092 89
imp 14090 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 3200 14107
imp 14108 89
imp 14089 14109
imp 14110 89
imp 14111 89
all 14112
imp 13448 89
all 14114
imp 14115 89
spec 14116 6 3721
= 10489 240
imp 14118 89
all 14119
imp 14120 89
imp 14121 191
= 2436 458
imp 14123 89
all 14124
imp 14125 89
= 2729 1187
imp 10534 2781
imp 14128 89
imp 14129 89
imp 14127 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14126 14144
imp 14145 89
imp 14122 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14054 216
imp 1565 2121
imp 14153 89
imp 14154 89
imp 2114 14155
imp 14156 89
imp 14157 89
imp 14060 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14059 14172
imp 14173 89
imp 14152 14174
imp 14175 89
spec 14149 8 3721
= 10489 5
imp 14178 89
all 14179
imp 14180 89
imp 14181 10435
= 8 458
imp 14183 89
all 14184
imp 14185 89
= 1892 1187
imp 1941 10442
imp 14188 89
imp 14189 89
imp 10534 14190
imp 14191 89
imp 14192 89
imp 14187 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14186 14207
imp 14208 89
imp 14182 14209
imp 14210 89
subst 7414 112 168 3721 7615
= 1046 112
imp 14213 89
all 14214
imp 14215 89
imp 14216 1306
= 113 240
imp 14218 89
all 14219
imp 14220 89
= 1312 902
imp 1541 1381
imp 14223 89
imp 14224 89
imp 14222 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14221 14239
imp 14240 89
imp 14217 14241
imp 14242 89
= 2719 127
imp 14244 89
all 14245
imp 14246 89
imp 14247 2378
= 128 457
imp 14249 89
all 14250
imp 14251 89
= 1505 935
imp 2754 2388
imp 14254 89
imp 14255 89
imp 14253 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14252 14270
imp 14271 89
imp 14248 14272
imp 14273 89
= 2719 238
imp 14275 89
all 14276
imp 14277 89
imp 14278 191
= 2011 935
imp 2754 2050
imp 14281 89
imp 14282 89
imp 14280 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 4226 14297
imp 14298 89
imp 14279 14299
imp 14300 89
= 10489 238
imp 14302 89
all 14303
imp 14304 89
imp 14305 13850
= 239 458
imp 14307 89
all 14308
imp 14309 89
= 2011 1187
* 59 9202
= 14312 17
imp 14313 89
imp 1146 14314
imp 14315 89
imp 14316 89
imp 2047 14317
imp 14318 89
imp 14319 89
imp 10534 14320
imp 14321 89
imp 14322 89
imp 14311 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14310 14337
imp 14338 89
imp 14306 14339
imp 14340 89
imp 14301 14341
imp 14274 14342
= 1023 240
imp 14344 89
all 14345
imp 14346 89
imp 14347 1306
= 2436 494
imp 14349 89
all 14350
imp 14351 89
= 2729 1036
imp 1075 3097
imp 14354 89
imp 14355 89
imp 14353 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 14352 14370
imp 14371 89
imp 14348 14372
imp 14373 89
= 1023 241
imp 14375 89
all 14376
imp 14377 89
imp 14378 191
= 5734 1036
imp 1075 5762
imp 14381 89
imp 14382 89
imp 14380 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 4296 14397
imp 14398 89
imp 14379 14399
imp 14400 89
= 10582 241
imp 14402 89
all 14403
imp 14404 89
imp 14405 216
= 1046 1022
imp 14407 89
all 14408
imp 14409 89
= 5734 1321
imp 5759 2121
imp 14412 89
imp 14413 89
imp 10617 14414
imp 14415 89
imp 14416 89
imp 14411 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14410 14431
imp 14432 89
imp 14406 14433
imp 14434 89
imp 14401 14435
imp 14374 14436
all 14437
spec 10910 17 10911
spec 14438 5 14439
spec 14343 1 14440
mp 14243 14441 3721
mp 14111 14442 3721
subst 14211 168 112 14212 14443
mp 14176 14177 14444
intro 14445
mp 14151 3721 14446
intro 14447
gen 14448
mp 14113 14117 14449
intro 14450
dne 14451
mp 14084 3721 14452
intro 14453
gen 14454
mp 14049 14050 14455
intro 14456
dne 14457
mp 14020 3721 14458
intro 14459
gen 14460
mp 196 13986 14461
intro 14462
dne 14463
mp 13845 3721 14464
intro 14465
+ 380 1
= 14467 5
imp 14468 89
all 14469
imp 14470 89
imp 14471 1615
= 8 168
imp 14473 89
all 14474
imp 14475 89
= 1892 241
imp 7429 396
all 14478
all 14479
= 1046 7435
imp 14481 89
all 14482
imp 14483 89
+ 7440 240
= 17 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14484 14490
imp 14491 89
imp 14492 89
imp 14480 14493
imp 14494 89
imp 14495 89
imp 372 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 2158
imp 14505 89
imp 14506 89
imp 14477 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14476 14521
imp 14522 89
imp 14472 14523
imp 14524 89
spec 13843 51 3721
= 13787 5
imp 14527 89
all 14528
imp 14529 89
imp 14530 1615
= 8 261
imp 14532 89
all 14533
imp 14534 89
= 1892 458
imp 13821 2158
imp 14537 89
imp 14538 89
imp 14536 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14535 14553
imp 14554 89
imp 14531 14555
imp 14556 89
spec 1706 6 3721
subst 14557 0 1 13973 14558
mp 14525 14526 14559
intro 14560
mp 13845 3721 14561
intro 14562
mp 192 14466 14563
intro 14564
dne 14565
gen 14566
intro 14567
gen 14568
mp 13848 13984 14569
mp 2320 13786 14570
intro 14571
imp 8069 89
= 17 112
imp 14574 89
imp 5237 89
imp 14576 8372
imp 848 14577
spec 210 17 3721
spec 14578 112 14579
mp 1311 14580 11139
subst 8071 17 112 3721 8079
mp 8069 3721 14582
intro 14583
mp 14575 14581 14584
+ 238 5
= 14586 240
imp 14587 10798
+ 241 17
= 14589 457
imp 14590 10856
all 14591
+ 458 17
= 14593 494
= 10702 1022
imp 14595 89
all 14596
imp 14597 89
imp 14598 216
= 1023 1222
imp 14600 89
all 14601
imp 14602 89
= 9218 1514
imp 9254 2121
imp 14605 89
imp 14606 89
imp 10732 14607
imp 14608 89
imp 14609 89
imp 14604 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14603 14624
imp 14625 89
imp 14599 14626
imp 14627 89
imp 9278 14628
imp 8836 14629
imp 14594 14630
all 14631
all 14632
= 1975 902
imp 6077 1306
imp 6107 1980
imp 14636 89
imp 14637 89
imp 6083 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
imp 6082 14652
imp 14653 89
imp 14635 14654
imp 14655 89
= 6073 238
imp 14657 89
all 14658
imp 14659 89
imp 14660 191
= 239 935
imp 14662 89
all 14663
imp 14664 89
= 2011 1084
imp 6107 2050
imp 14667 89
imp 14668 89
imp 14666 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14665 14683
imp 14684 89
imp 14661 14685
imp 14686 89
= 11726 238
imp 14688 89
all 14689
imp 14690 89
imp 14691 216
= 239 1187
imp 14693 89
all 14694
imp 14695 89
= 2011 1085
imp 11761 2124
imp 14698 89
imp 14699 89
imp 14697 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14696 14714
imp 14715 89
imp 14692 14716
imp 14717 89
imp 14687 14718
imp 14656 14719
imp 14634 14720
all 14721
all 14722
all 14723
spec 2152 127 3721
spec 14724 112 14725
spec 14633 1 14726
spec 14592 17 14727
spec 14588 5 14728
mp 2186 14729 3721
mp 2409 14730 3721
mp 2434 14731 3721
mp 10466 3721 14732
intro 14733
gen 14734
mp 2188 14585 14735
intro 14736
dne 14737
mp 2309 3721 14738
intro 14739
= 1 18
= 13 51
= 400 112
imp 14743 89
all 14744
imp 14745 89
imp 14746 1615
= 113 112
imp 14748 89
all 14749
imp 14750 89
= 1312 457
imp 1372 1682
imp 14753 89
imp 14754 89
imp 1214 14755
imp 14756 89
imp 14757 89
imp 14752 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14751 14772
imp 14773 89
imp 14747 14774
imp 14775 89
imp 14746 1306
imp 1214 1381
imp 14778 89
imp 14779 89
imp 14752 14780
imp 14781 89
imp 14782 89
all 14783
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
imp 14751 14794
imp 14795 89
imp 14777 14796
imp 14797 89
= 239 127
imp 14799 89
all 14800
imp 14801 89
imp 14802 2378
= 128 127
imp 14804 89
all 14805
imp 14806 89
= 1505 494
imp 1348 2388
imp 14809 89
imp 14810 89
imp 14808 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14807 14825
imp 14826 89
imp 14803 14827
imp 14828 89
imp 14802 191
imp 1348 1568
imp 14831 89
imp 14832 89
imp 14808 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14807 14847
imp 14848 89
imp 14830 14849
imp 14850 89
imp 14851 4974
imp 14829 14852
= 1046 240
imp 14854 89
all 14855
imp 14856 89
imp 14857 1306
= 2436 240
imp 14859 89
all 14860
imp 14861 89
= 2729 902
imp 1541 3097
imp 14864 89
imp 14865 89
imp 14863 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14862 14880
imp 14881 89
imp 14858 14882
imp 14883 89
imp 14857 191
imp 1541 2781
imp 14886 89
imp 14887 89
imp 14863 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14862 14902
imp 14903 89
imp 14885 14904
imp 14905 89
imp 14906 104
imp 14884 14907
all 14908
= 2719 112
imp 14910 89
all 14911
imp 14912 89
imp 14913 1306
= 113 457
imp 14915 89
all 14916
imp 14917 89
= 1312 935
imp 2754 1381
imp 14920 89
imp 14921 89
imp 14919 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 14918 14936
imp 14937 89
imp 14914 14938
imp 14939 89
imp 14913 191
imp 2754 1406
imp 14942 89
imp 14943 89
imp 14919 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 14918 14958
imp 14959 89
imp 14941 14960
imp 14961 89
imp 14962 104
imp 14940 14963
all 14964
all 14965
spec 1432 17 3721
spec 14966 17 14967
spec 14909 5 14968
spec 14853 51 14969
subst 2929 112 17 3721 3721
mp 14798 14970 14971
spec 2179 17 3721
mp 14776 14972 14973
subst 4925 5 51 14974 5010
= 428 51
imp 2071 191
imp 2005 14977
spec 13451 168 13452
spec 14978 1 14979
= 7 238
imp 14981 89
all 14982
imp 14983 89
subst 7414 112 17 3721 7615
spec 92 168 3721
subst 14984 17 112 14985 14986
mp 2184 14980 14987
mp 2250 14988 3721
subst 5014 1 0 14989 5126
add0 51
law 14991
subst 14976 0 1 14990 14992
subst 14742 51 5 14975 14993
refl 8
law 14995
subst 14741 8 51 14994 14996
imp 14984 1615
= 2011 127
imp 2047 1682
imp 15000 89
imp 15001 89
imp 1652 15002
imp 15003 89
imp 15004 89
imp 14999 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 8372 15019
imp 15020 89
imp 14998 15021
imp 15022 89
= 261 193
refl 168
law 15025
subst 15024 17 112 14985 15026
spec 2179 168 3721
subst 15023 168 261 15027 15028
subst 13482 51 8 14997 15029
mp 2309 3721 15030
intro 15031
mp 14573 14740 15032
intro 15033
dne 15034
mp 2309 3721 15035
intro 15036
= 13 0
= 2 0
= 113 261
imp 15040 89
all 15041
imp 15042 89
imp 848 11134
imp 1499 15044
imp 108 10235
imp 13421 15046
all 15047
spec 125 261 3721
spec 15048 17 15049
spec 15045 168 15050
mp 1305 15051 3721
spec 102 17 3721
mp 15043 15052 15053
mp 2184 14980 15054
mp 2250 15055 3721
subst 5014 1 0 15056 5126
add0 0
law 15058
subst 15039 0 1 15057 15059
subst 15038 0 5 13457 15060
subst 14741 8 0 15061 14996
= 2073 5
imp 15063 89
all 15064
imp 15065 89
imp 15066 1890
= 8 241
imp 15068 89
all 15069
imp 15070 89
= 1892 1222
imp 2114 1950
imp 15073 89
imp 15074 89
imp 15072 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15071 15089
imp 15090 89
imp 15067 15091
imp 15092 89
imp 15066 15093
spec 1973 261 3721
spec 15094 168 15095
mp 2255 15096 13529
subst 13482 0 8 15062 15097
mp 2309 3721 15098
intro 15099
mp 11130 15037 15100
intro 15101
dne 15102
intro 15103
intro 15104
gen 15105
gen 15106
gen 15107
gen 15108
mp 2315 14572 15109
intro 15110
= 169 17
imp 15112 89
all 15113
imp 15114 89
imp 15115 1615
= 25 17
imp 15117 89
all 15118
imp 15119 89
= 1177 240
imp 1249 1682
imp 15122 89
imp 15123 89
imp 1917 15124
imp 15125 89
imp 15126 89
imp 15121 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15120 15141
imp 15142 89
imp 15116 15143
imp 15144 89
* 52 51
= 15146 1
= 13623 5
= 13545 17
= 1677 5
imp 15150 14776
imp 424 15151
imp 563 15152
imp 563 15153
imp 15149 15154
= 10286 112
imp 14802 1615
imp 1565 1682
imp 15158 89
imp 15159 89
imp 1348 15160
imp 15161 89
imp 15162 89
imp 14808 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 14807 15177
imp 15178 89
imp 15157 15179
imp 15180 89
imp 1678 15181
imp 424 15182
imp 1495 15183
imp 13739 15184
imp 15156 15185
all 15186
= 10288 127
imp 14857 1615
imp 2778 1682
imp 15190 89
imp 15191 89
imp 1541 15192
imp 15193 89
imp 15194 89
imp 14863 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 14862 15209
imp 15210 89
imp 15189 15211
imp 15212 89
imp 1678 15213
imp 424 15214
imp 1941 15215
imp 1652 15216
imp 15188 15217
all 15218
all 15219
= 2719 457
imp 15221 89
all 15222
imp 15223 89
imp 15224 1615
= 1030 457
imp 15226 89
all 15227
imp 15228 89
= 1035 935
imp 1112 1682
imp 15231 89
imp 15232 89
imp 2754 15233
imp 15234 89
imp 15235 89
imp 15230 15236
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
imp 15247 89
all 15248
imp 15249 89
imp 15229 15250
imp 15251 89
imp 15225 15252
imp 15253 89
imp 1678 15254
imp 1146 15255
imp 1249 15256
imp 1917 15257
imp 15121 15258
all 15259
all 15260
all 15261
= 1023 494
imp 15263 89
all 15264
imp 15265 89
imp 15266 1028
= 2998 494
imp 15268 89
all 15269
imp 15270 89
= 3003 1036
imp 3028 1152
imp 15273 89
imp 15274 89
imp 1075 15275
imp 15276 89
imp 15277 89
imp 15272 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15271 15292
imp 15293 89
imp 15267 15294
imp 15295 89
imp 1251 15296
imp 1146 15297
imp 1372 15298
imp 1214 15299
imp 14752 15300
all 15301
all 15302
all 15303
all 15304
= 6004 457
imp 15306 89
all 15307
imp 15308 89
imp 15309 1028
= 1030 902
imp 15311 89
all 15312
imp 15313 89
= 1035 1179
imp 6038 1155
imp 15316 89
imp 15317 89
imp 15315 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15314 15332
imp 15333 89
imp 15310 15334
imp 15335 89
imp 1251 15336
imp 1146 15337
imp 1249 15338
imp 1348 15339
imp 14026 15340
all 15341
all 15342
all 15343
all 15344
all 15345
spec 1609 5 3721
spec 15346 5 15347
spec 15305 51 15348
spec 15262 0 15349
spec 15220 1 15350
spec 15187 1 15351
spec 15155 51 15352
add0 5
law 15354
mp 15148 15353 15355
mp 984 15356 3721
mp 984 15357 3721
mp 584 15358 3721
* 9802 51
= 15360 1
= 15360 52
refl 15146
law 15363
subst 15362 52 1 9806 15364
subst 15361 52 1 9806 15365
mp 15147 15359 15366
mp 15145 3721 15367
intro 15368
gen 15369
mp 1016 13650 15370
intro 15371
dne 15372
gen 15373
mp 2180 15111 15374
intro 15375
imp 10493 10435
imp 5759 10442
imp 15378 89
imp 15379 89
imp 10534 15380
imp 15381 89
imp 15382 89
imp 10499 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
all 15395
imp 15396 89
imp 10498 15397
imp 15398 89
imp 15377 15399
imp 15400 89
imp 10586 3742
* 59 2981
= 15403 17
imp 15404 89
imp 1146 15405
imp 15406 89
imp 15407 89
imp 10641 15408
imp 15409 89
imp 15410 89
imp 10617 15411
imp 15412 89
imp 15413 89
imp 10593 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 10591 15428
imp 15429 89
imp 15402 15430
imp 15431 89
imp 14598 13909
* 59 2976
= 15434 17
imp 15435 89
imp 1146 15436
imp 15437 89
imp 15438 89
imp 9254 15439
imp 15440 89
imp 15441 89
imp 10732 15442
imp 15443 89
imp 15444 89
imp 14604 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 14603 15459
imp 15460 89
imp 15433 15461
imp 15462 89
* 241 1
* 1120 15464
* 15465 1892
= 15466 11235
s 11232
+ 15468 1
= 15469 7435
imp 15470 89
all 15471
imp 15472 89
+ 7440 11232
= 17 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
imp 15481 89
imp 14480 15482
imp 15483 89
imp 15484 89
imp 372 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
s 11233
+ 15494 1
= 15495 2201
imp 15496 89
all 15497
imp 15498 89
+ 2206 11233
= 17 15500
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 15499 15505
imp 15506 89
imp 15507 89
imp 2198 15508
imp 15509 89
imp 15510 89
imp 372 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
+ 458 241
= 15520 1022
+ 1022 458
= 15522 1222
imp 2198 7500
imp 15524 89
imp 15525 89
imp 372 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
* 11235 1
* 15535 2115
= 15536 11232
= 2115 0
imp 11730 15538
* 59 3290
= 15540 17
imp 15541 89
imp 1146 15542
imp 15543 89
imp 15544 89
imp 9346 15545
imp 15546 89
imp 15547 89
imp 11761 15548
imp 15549 89
imp 15550 89
imp 11737 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 11736 15565
imp 15566 89
imp 15539 15567
imp 15568 89
imp 15537 15569
imp 15534 15570
imp 11696 15571
imp 11723 15572
imp 15523 15573
+ 1222 1022
= 15575 1187
imp 2019 7542
imp 15577 89
imp 15578 89
imp 372 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
= 10437 11233
= 3070 0
imp 11796 15589
* 59 3372
= 15591 17
imp 15592 89
imp 1146 15593
imp 15594 89
imp 15595 89
imp 9450 15596
imp 15597 89
imp 15598 89
imp 11827 15599
imp 15600 89
imp 15601 89
imp 11803 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 11802 15616
imp 15617 89
imp 15590 15618
imp 15619 89
imp 15588 15620
imp 15587 15621
imp 5759 15622
imp 11886 15623
imp 15576 15624
all 15625
+ 1187 1222
= 15627 1321
= 400 2089
imp 15629 89
all 15630
imp 15631 89
+ 2094 112
= 17 15633
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 15632 15638
imp 15639 89
imp 15640 89
imp 2086 15641
imp 15642 89
imp 15643 89
imp 372 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
= 2981 0
imp 11899 15653
* 59 3486
= 15655 17
imp 15656 89
imp 1146 15657
imp 15658 89
imp 15659 89
imp 9556 15660
imp 15661 89
imp 15662 89
imp 11941 15663
imp 15664 89
imp 15665 89
imp 11906 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 11905 15680
imp 15681 89
imp 15654 15682
imp 15683 89
imp 15404 15684
imp 15652 15685
imp 10641 15686
imp 10617 15687
imp 15628 15688
all 15689
all 15690
= 2976 0
imp 12012 15692
* 59 3300
= 15694 17
imp 15695 89
imp 1146 15696
imp 15697 89
imp 15698 89
imp 12079 15699
imp 15700 89
imp 15701 89
imp 12055 15702
imp 15703 89
imp 15704 89
imp 12020 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 12018 15719
imp 15720 89
imp 15693 15721
imp 15722 89
imp 15435 15723
imp 1146 15724
imp 9254 15725
imp 10732 15726
imp 14604 15727
all 15728
all 15729
all 15730
imp 12123 1028
imp 12191 1152
imp 15733 89
imp 15734 89
imp 12167 15735
imp 15736 89
imp 15737 89
imp 12131 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 12129 15752
imp 15753 89
imp 15732 15754
imp 15755 89
imp 1251 15756
imp 1146 15757
imp 9346 15758
imp 11761 15759
imp 11737 15760
all 15761
all 15762
all 15763
all 15764
= 1177 1048
= 12230 457
imp 15767 89
all 15768
imp 15769 89
imp 15770 1028
= 1030 3906
imp 15772 89
all 15773
imp 15774 89
= 1035 4751
imp 12277 1155
imp 15777 89
imp 15778 89
imp 15776 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15775 15793
imp 15794 89
imp 15771 15795
imp 15796 89
imp 1251 15797
imp 1146 15798
imp 1249 15799
imp 11827 15800
imp 15766 15801
all 15802
all 15803
all 15804
all 15805
all 15806
spec 1609 1022 3721
spec 15807 458 15808
spec 15765 1892 15809
spec 15731 241 15810
spec 15691 11235 15811
spec 15626 1120 15812
spec 15574 15464 15813
= 15522 1
+ 458 240
s 15816
+ 1022 457
s 15818
= 15819 193
refl 15817
law 15821
subst 15820 15816 494 3721 15822
+ 240 457
+ 51 15824
+ 51 15825
= 1 15819
= 15819 1
+ 15825 51
+ 457 494
+ 51 15830
+ 15831 51
= 15832 1
+ 15824 51
+ 51 15834
+ 15830 51
+ 51 15836
= 15837 428
= 15836 1
+ 240 9703
+ 457 428
+ 51 1030
= 15841 15842
+ 494 8
+ 5 2998
= 15844 15845
all 15846
spec 34 240 3721
spec 15847 51 15848
spec 15843 457 15849
+ 240 2492
+ 457 3747
= 15852 1030
refl 15851
law 15854
subst 15853 2492 9703 9709 15855
+ 15830 1
+ 457 2998
= 15857 15858
+ 6689 1
= 15860 15844
all 15861
spec 23 240 3721
spec 15862 457 15863
spec 15859 51 15864
subst 15839 15851 15840 15856 15865
subst 15839 15840 15825 15850 15866
refl 15835
law 15868
subst 15838 15834 15825 15867 15869
+ 15831 1
+ 51 15857
= 15871 15872
spec 4138 15824 4139
spec 15873 51 15874
subst 15833 15835 15826 15870 15875
s 15825
= 1 15832
+ 15825 0
s 15879
+ 15831 0
s 15881
= 15882 193
add0 15825
law 15884
refl 15880
law 15886
subst 15883 15879 15825 15885 15887
addS 15825 0
law 15889
subst 15833 15880 15877 15888 15890
refl 15829
law 15892
subst 15878 15829 15877 15891 15893
= 15818 1
+ 9703 240
+ 9798 457
= 15897 1
+ 51 3070
+ 51 2981
= 15900 428
spec 9707 240 9708
refl 15899
law 15903
subst 15901 3070 15824 15902 15904
+ 9798 1
+ 51 2998
= 15906 15907
spec 4138 457 4139
spec 15908 240 15909
subst 15898 15899 15825 15905 15910
= 15818 7156
refl 15816
law 15913
subst 15912 458 9703 9725 15914
subst 15895 15896 15825 15911 15915
subst 15820 15816 15825 15916 15822
subst 15828 15877 15829 15894 15917
subst 15828 15829 15826 15876 15918
subst 15827 15817 15826 15919 15822
+ 9703 7154
+ 9798 9703
= 15922 1
+ 457 7154
+ 51 15924
+ 494 9703
+ 51 15926
= 15927 428
= 15926 1
+ 494 428
= 15930 15907
+ 902 8
+ 5 3892
= 15932 15933
all 15934
spec 34 457 3721
spec 15935 51 15936
spec 15931 240 15937
subst 15929 15899 15825 15905 15938
refl 15925
law 15940
subst 15928 15924 15825 15939 15941
spec 15908 7154 15909
subst 15923 15925 15826 15942 15943
+ 9703 241
+ 9798 458
= 15946 15906
refl 15945
law 15948
subst 15947 241 7154 7178 15949
+ 1 458
= 15522 15951
refl 15520
law 15953
subst 15952 458 9703 9725 15954
subst 15815 15945 15921 15950 15955
subst 15815 15921 15826 15944 15956
subst 15815 15826 15817 15920 15957
subst 15815 15817 1022 15823 15958
mp 15521 15814 15959
mp 11696 15960 12645
spec 10158 5 10159
mp 1372 15962 3721
mp 15519 15961 15963
* 1187 112
s 15965
+ 15966 1
= 15967 2201
imp 15968 89
all 15969
imp 15970 89
+ 2206 15965
= 17 15972
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 15971 15977
imp 15978 89
imp 15979 89
imp 2198 15980
imp 15981 89
imp 15982 89
imp 372 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 4973 15991
spec 1013 240 3721
spec 15992 1 15993
mp 11151 15994 3721
mp 15493 15964 15995
* 11235 1120
* 15997 2115
= 15998 1
* 5 15464
* 16000 127
* 458 16001
* 1120 1
* 16003 112
* 241 16004
+ 16002 16005
* 17 1120
* 16007 240
* 1022 16008
* 11236 127
* 458 16010
+ 16009 16011
= 16012 1
+ 8797 8169
+ 8799 8533
= 16015 10221
= 1 902
= 1 15818
subst 16018 15816 494 3721 15914
refl 494
law 16020
subst 16017 494 15816 16019 16021
= 16015 1
+ 8812 7416
+ 17 16024
+ 17 16025
* 15817 17
* 15819 112
= 1 16028
= 16028 1
* 15826 17
+ 51 15831
* 16032 112
= 16033 1
* 15825 17
+ 8255 16035
* 15831 112
+ 9882 16037
= 16038 1
+ 17 16035
+ 112 16037
= 16041 113
= 16037 1
* 15824 17
+ 8255 16044
* 15830 112
+ 9882 16046
= 16047 1
+ 17 16044
+ 112 16046
= 16050 113
= 16046 1
+ 9167 7221
+ 11288 7186
= 16054 1
+ 8812 7221
+ 11263 7186
+ 11263 1
= 16057 16058
refl 16056
law 16060
subst 16059 7221 7416 7422 16061
= 16054 9891
refl 16053
law 16064
subst 16063 9167 8812 11294 16065
subst 16055 16056 16024 16062 16066
* 15830 1
+ 9839 7418
= 16068 16069
spec 11432 457 11433
spec 16070 17 16071
subst 16052 16053 16024 16067 16072
refl 16049
law 16074
subst 16051 16044 16024 16073 16075
+ 1 16046
= 16047 16077
refl 16045
law 16079
subst 16078 8255 17 9893 16080
subst 16048 16049 16025 16076 16081
* 15831 1
+ 55 16068
= 16083 16084
spec 9904 15824 9905
spec 16085 17 16086
subst 16043 16045 16025 16082 16087
refl 16040
law 16089
subst 16042 16035 16025 16088 16090
+ 1 16037
= 16038 16092
refl 16036
law 16094
subst 16093 8255 17 9893 16095
subst 16039 16040 16026 16091 16096
* 16032 1
+ 55 16083
= 16098 16099
spec 9904 15825 9905
spec 16100 17 16101
subst 16034 16036 16026 16097 16102
= 16028 2648
refl 16027
law 16105
subst 16104 15817 15826 15919 16106
subst 16030 16031 16026 16103 16107
subst 16029 16027 16026 16108 16106
+ 17 8812
+ 9825 16110
+ 112 11263
+ 9827 16112
= 16113 1
+ 7416 16110
+ 17 16115
+ 7512 16112
+ 112 16117
= 16118 113
= 16117 1
+ 7416 8812
+ 17 16121
+ 7512 11263
+ 112 16123
= 16124 113
+ 7512 1
+ 1 7512
= 16126 16127
spec 15 7416 3721
spec 16128 8812 16129
refl 16122
law 16131
subst 16125 16121 16024 16130 16132
+ 7512 113
+ 112 16126
= 16134 16135
* 127 902
+ 16137 8
+ 16137 1
+ 5 16139
= 16138 16140
all 16141
spec 34 7416 3721
spec 16142 17 16143
spec 16136 8812 16144
subst 16120 16122 16025 16133 16145
refl 16116
law 16147
subst 16119 16115 16025 16146 16148
+ 9827 1
= 16150 16135
+ 9867 1
= 16152 10328
all 16153
spec 23 17 3721
spec 16154 7416 16155
spec 16151 16110 16156
subst 16114 16116 16026 16149 16157
+ 9825 8169
+ 9827 8533
= 16160 16150
= 8533 1
* 7154 17
* 9703 112
= 16164 1
+ 8255 9167
+ 9882 11288
= 16167 1
+ 17 9167
+ 112 11288
= 16170 113
refl 16169
law 16172
subst 16171 9167 8812 11294 16173
+ 1 11288
= 16167 16175
refl 16166
law 16177
subst 16176 8255 17 9893 16178
subst 16168 16169 16110 16174 16179
* 9703 1
+ 55 9839
= 16181 16182
spec 9904 240 9905
spec 16183 17 16184
subst 16165 16166 16110 16180 16185
= 8533 2648
refl 8169
law 16188
subst 16187 241 7154 7178 16189
subst 16162 16163 16110 16186 16190
refl 16159
law 16192
subst 16161 8169 16110 16191 16193
+ 1 8533
= 16015 16195
refl 16014
law 16197
subst 16196 8797 9825 9913 16198
subst 16023 16159 16111 16194 16199
subst 16023 16111 16026 16158 16200
subst 16023 16026 16027 16109 16201
subst 16016 15816 494 16022 16202
* 1022 1
+ 16204 16011
= 16205 16015
= 1 16008
+ 457 241
= 16208 494
imp 6008 1028
imp 6038 15275
imp 16211 89
imp 16212 89
imp 6014 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 6013 16227
imp 16228 89
imp 16210 16229
imp 16230 89
imp 6214 11731
imp 3933 11767
imp 16233 89
imp 16234 89
imp 6107 16235
imp 16236 89
imp 16237 89
imp 6220 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 6219 16252
imp 16253 89
imp 16232 16254
imp 16255 89
+ 494 458
= 16257 902
* 70 240
= 16259 112
imp 15534 16260
imp 1348 16261
imp 12534 16262
imp 16258 16263
imp 16256 16264
imp 6534 11797
imp 4561 11833
imp 16267 89
imp 16268 89
imp 6447 16269
imp 16270 89
imp 16271 89
imp 6540 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 6539 16286
imp 16287 89
imp 16266 16288
imp 16289 89
+ 902 1022
= 16291 935
= 2380 127
imp 15587 16293
imp 2778 16294
imp 12727 16295
imp 16292 16296
imp 16290 16297
all 16298
imp 6703 11900
imp 4669 11947
imp 16301 89
imp 16302 89
imp 6615 16303
imp 16304 89
imp 16305 89
imp 6709 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 6708 16320
imp 16321 89
imp 16300 16322
imp 16323 89
+ 935 1222
= 16325 1036
imp 15652 5018
imp 1112 16327
imp 1075 16328
imp 16326 16329
imp 16324 16330
all 16331
all 16332
imp 6918 12013
imp 4778 12085
imp 16335 89
imp 16336 89
imp 6832 16337
imp 16338 89
imp 16339 89
imp 6924 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 6923 16354
imp 16355 89
imp 16334 16356
imp 16357 89
imp 1146 1148
imp 3028 16359
imp 6038 16360
imp 6014 16361
imp 16358 16362
all 16363
all 16364
all 16365
imp 8905 1028
imp 8937 1152
imp 16368 89
imp 16369 89
imp 7011 16370
imp 16371 89
imp 16372 89
imp 8913 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 8911 16387
imp 16388 89
imp 16367 16389
imp 16390 89
imp 3933 1252
imp 6107 16392
imp 6220 16393
imp 16391 16394
all 16395
all 16396
all 16397
all 16398
imp 8982 1028
imp 9024 1155
imp 16401 89
imp 16402 89
imp 8988 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 8987 16417
imp 16418 89
imp 16400 16419
imp 16420 89
= 1177 1047
imp 6447 1253
imp 16422 16423
imp 16421 16424
all 16425
all 16426
all 16427
all 16428
all 16429
spec 1262 494 3721
spec 16430 457 16431
spec 16399 127 16432
spec 16366 241 16433
spec 16333 17 16434
spec 16299 5 16435
spec 16265 15464 16436
mp 16231 16437 3721
= 16257 1
subst 16018 15816 15825 15916 15914
= 16257 2998
refl 16208
law 16442
subst 16441 241 7154 7178 16443
subst 16439 15924 15825 15939 16444
subst 16439 15825 15816 16440 16445
subst 16439 15816 494 3721 16446
mp 16209 16438 16447
mp 1348 16448 3721
mp 1372 16449 3721
mp 15493 16450 15995
refl 16001
law 16452
subst 16207 16001 17 16451 16453
* 458 1
+ 8799 16455
= 16456 16015
= 1 16010
= 15816 494
imp 9212 5015
imp 9254 5022
imp 16461 89
imp 16462 89
imp 6038 16463
imp 16464 89
imp 16465 89
imp 9219 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 9217 16480
imp 16481 89
imp 16460 16482
imp 16483 89
imp 9304 1028
imp 9346 1152
imp 16486 89
imp 16487 89
imp 6107 16488
imp 16489 89
imp 16490 89
imp 9311 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 9309 16505
imp 16506 89
imp 16485 16507
imp 16508 89
= 15818 902
* 15535 127
= 16511 112
imp 4973 16512
imp 11696 16513
imp 12534 16514
imp 16510 16515
imp 16509 16516
imp 9408 11731
imp 9450 11767
imp 16519 89
imp 16520 89
imp 6447 16521
imp 16522 89
imp 16523 89
imp 9415 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
all 16536
imp 16537 89
imp 9413 16538
imp 16539 89
imp 16518 16540
imp 16541 89
+ 1222 494
= 16543 935
= 1373 127
imp 5000 16545
imp 5759 16546
imp 12727 16547
imp 16544 16548
imp 16542 16549
all 16550
imp 9514 11797
imp 9556 11833
imp 16553 89
imp 16554 89
imp 6615 16555
imp 16556 89
imp 16557 89
imp 9521 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 9519 16572
imp 16573 89
imp 16552 16574
imp 16575 89
+ 1187 902
= 16577 1036
imp 12614 2381
imp 10641 16579
imp 1075 16580
imp 16578 16581
imp 16576 16582
all 16583
all 16584
= 6784 1514
imp 16586 89
all 16587
imp 16588 89
imp 16589 11900
= 6579 1084
imp 16591 89
all 16592
imp 16593 89
= 12019 1038
imp 12079 11947
imp 16596 89
imp 16597 89
imp 6832 16598
imp 16599 89
imp 16600 89
imp 16595 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16594 16615
imp 16616 89
imp 16590 16617
imp 16618 89
imp 1146 5018
imp 9254 16620
imp 6038 16621
imp 9219 16622
imp 16619 16623
all 16624
all 16625
all 16626
= 6965 1085
imp 16628 89
all 16629
imp 16630 89
imp 16631 1028
= 6784 1047
imp 16633 89
all 16634
imp 16635 89
= 12130 3488
imp 7011 15735
imp 16638 89
imp 16639 89
imp 16637 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16636 16654
imp 16655 89
imp 16632 16656
imp 16657 89
imp 9346 1252
imp 6107 16659
imp 9311 16660
imp 16658 16661
all 16662
all 16663
all 16664
all 16665
spec 16430 458 16431
spec 16666 112 16667
spec 16627 240 16668
spec 16585 17 16669
spec 16551 1120 16670
spec 16517 1 16671
mp 16484 16672 3721
mp 16459 16673 3721
mp 1348 16674 3721
mp 15519 16675 15963
mp 11151 16676 3721
refl 16004
law 16678
subst 16458 16004 17 16677 16679
subst 16457 17 16004 16680 16198
subst 16206 17 16001 16454 16681
subst 16013 16014 11235 16203 16682
* 1 2711
* 5 1854
* 1 16685
* 240 457
* 112 16687
* 5 16688
* 1 16689
* 5 11263
* 1 16691
* 1 8807
* 127 240
* 5 16694
* 1 16695
* 127 16687
* 5 16697
* 1 16698
* 5 7648
* 1 16700
+ 16699 16701
+ 16696 16702
+ 16693 16703
+ 16692 16704
+ 16690 16705
+ 16686 16706
+ 16684 16707
= 1 16012
+ 16690 16692
+ 16686 16710
+ 16684 16711
+ 16704 16712
* 17 16687
* 5 16714
* 457 494
* 240 16716
* 17 16717
* 5 16718
+ 16719 11244
+ 16715 16720
+ 11241 16721
* 17 7648
* 5 16723
* 127 16716
* 17 16725
* 5 16726
* 127 494
* 17 16728
* 5 16729
+ 16727 16730
+ 16724 16731
+ 9106 16732
+ 16722 16733
= 16734 1
+ 16692 16703
+ 16690 16736
+ 16686 16737
+ 16684 16738
+ 16693 16739
+ 16730 16721
+ 16727 16741
+ 16724 16742
+ 9106 16743
+ 11241 16744
= 16745 1
+ 16693 16738
+ 16684 16747
+ 11241 16743
+ 9106 16749
+ 9106 1
= 16750 16751
= 16749 1
+ 16693 16737
+ 16686 16754
+ 11241 16742
+ 16724 16756
+ 16724 1
= 16757 16758
= 16756 1
+ 16693 16736
+ 16690 16761
+ 11241 16741
+ 16727 16763
+ 16727 1
= 16764 16765
+ 16730 1
+ 11241 16767
+ 11241 1
+ 16730 16769
= 16768 16770
+ 11264 8
+ 5 11266
= 16772 16773
all 16774
spec 34 16693 3721
spec 16775 16692 16776
spec 16771 16703 16777
refl 16762
law 16779
subst 16766 16761 16705 16778 16780
+ 11241 16765
+ 16727 16769
= 16782 16783
spec 16775 16690 16776
spec 16784 16736 16785
subst 16760 16762 16706 16781 16786
refl 16755
law 16788
subst 16759 16754 16706 16787 16789
+ 11241 16758
+ 16724 16769
= 16791 16792
spec 16775 16686 16776
spec 16793 16737 16794
subst 16753 16755 16707 16790 16795
refl 16748
law 16797
subst 16752 16747 16707 16796 16798
+ 11241 16751
+ 9106 16769
= 16800 16801
spec 16775 16684 16776
spec 16802 16738 16803
subst 16746 16748 16708 16799 16804
+ 16703 16712
+ 16693 16806
+ 16721 16733
+ 11241 16808
= 16809 16769
= 16808 1
+ 16692 16702
+ 16690 16812
+ 16686 16813
+ 16684 16814
+ 16696 16815
+ 16730 16720
+ 16727 16817
+ 16724 16818
+ 9106 16819
+ 16715 16820
= 16821 1
+ 16696 16814
+ 16684 16823
+ 16715 16819
+ 9106 16825
= 16826 16751
= 16825 1
+ 16696 16813
+ 16686 16829
+ 16715 16818
+ 16724 16831
= 16832 16758
= 16831 1
+ 16696 16812
+ 16690 16835
+ 16715 16817
+ 16727 16837
= 16838 16765
+ 16715 16767
+ 16715 1
+ 16730 16841
= 16840 16842
* 112 16716
* 17 16844
+ 16845 8
+ 16845 1
+ 5 16847
= 16846 16848
all 16849
spec 34 16696 3721
spec 16850 16692 16851
spec 16843 16702 16852
refl 16836
law 16854
subst 16839 16835 16736 16853 16855
+ 16715 16765
+ 16727 16841
= 16857 16858
spec 16850 16690 16851
spec 16859 16812 16860
subst 16834 16836 16737 16856 16861
refl 16830
law 16863
subst 16833 16829 16737 16862 16864
+ 16715 16758
+ 16724 16841
= 16866 16867
spec 16850 16686 16851
spec 16868 16813 16869
subst 16828 16830 16738 16865 16870
refl 16824
law 16872
subst 16827 16823 16738 16871 16873
+ 16715 16751
+ 9106 16841
= 16875 16876
spec 16850 16684 16851
spec 16877 16814 16878
subst 16822 16824 16739 16874 16879
+ 16702 16712
+ 16696 16881
+ 16720 16733
+ 16715 16883
= 16884 16841
= 16883 1
+ 16692 16701
+ 16690 16887
+ 16686 16888
+ 16684 16889
+ 16699 16890
+ 16730 11244
+ 16727 16892
+ 16724 16893
+ 9106 16894
+ 16719 16895
= 16896 1
+ 16699 16889
+ 16684 16898
+ 16719 16894
+ 9106 16900
= 16901 16751
= 16900 1
+ 16699 16888
+ 16686 16904
+ 16719 16893
+ 16724 16906
= 16907 16758
= 16906 1
+ 16699 16887
+ 16690 16910
+ 16719 16892
+ 16727 16912
= 16913 16765
+ 16719 16767
+ 16719 1
+ 16730 16916
= 16915 16917
* 494 902
* 457 16919
* 112 16920
* 17 16921
+ 16922 8
+ 16922 1
+ 5 16924
= 16923 16925
all 16926
spec 34 16699 3721
spec 16927 16692 16928
spec 16918 16701 16929
refl 16911
law 16931
subst 16914 16910 16812 16930 16932
+ 16719 16765
+ 16727 16916
= 16934 16935
spec 16927 16690 16928
spec 16936 16887 16937
subst 16909 16911 16813 16933 16938
refl 16905
law 16940
subst 16908 16904 16813 16939 16941
+ 16719 16758
+ 16724 16916
= 16943 16944
spec 16927 16686 16928
spec 16945 16888 16946
subst 16903 16905 16814 16942 16947
refl 16899
law 16949
subst 16902 16898 16814 16948 16950
+ 16719 16751
+ 9106 16916
= 16952 16953
spec 16927 16684 16928
spec 16954 16889 16955
subst 16897 16899 16815 16951 16956
+ 16701 16712
+ 16699 16958
+ 11244 16733
+ 16719 16960
= 16961 16916
= 16960 1
+ 16701 16711
+ 16684 16964
+ 11244 16732
+ 9106 16966
= 16967 16751
= 16966 1
+ 16701 16710
+ 16686 16970
+ 11244 16731
+ 16724 16972
= 16973 16758
= 16972 1
+ 16701 16692
+ 16690 16976
+ 11244 16730
+ 16727 16978
= 16979 16765
+ 11244 1
+ 1 11244
= 16981 16982
spec 15 16701 3721
spec 16983 16692 16984
refl 16977
law 16986
subst 16980 16976 16887 16985 16987
+ 11244 16765
+ 16727 16981
= 16989 16990
* 112 11251
* 17 16992
+ 16993 8
+ 16993 1
+ 5 16995
= 16994 16996
all 16997
spec 34 16701 3721
spec 16998 16690 16999
spec 16991 16692 17000
subst 16975 16977 16888 16988 17001
refl 16971
law 17003
subst 16974 16970 16888 17002 17004
+ 11244 16758
+ 16724 16981
= 17006 17007
spec 16998 16686 16999
spec 17008 16710 17009
subst 16969 16971 16889 17005 17010
refl 16965
law 17012
subst 16968 16964 16889 17011 17013
+ 11244 16751
+ 9106 16981
= 17015 17016
spec 16998 16684 16999
spec 17017 16711 17018
subst 16963 16965 16890 17014 17019
refl 16959
law 17021
subst 16962 16958 16890 17020 17022
+ 16720 1
+ 16719 16981
= 17024 17025
+ 16922 5
+ 17027 1
= 17028 16923
all 17029
spec 23 16699 3721
spec 17030 16701 17031
spec 17026 16712 17032
subst 16886 16959 16891 17023 17033
subst 16886 16891 16815 16957 17034
refl 16882
law 17036
subst 16885 16881 16815 17035 17037
+ 16721 1
+ 16715 17024
= 17039 17040
+ 16845 5
+ 17042 1
= 17043 16846
all 17044
spec 23 16696 3721
spec 17045 16702 17046
spec 17041 16712 17047
subst 16811 16882 16816 17038 17048
subst 16811 16816 16739 16880 17049
refl 16807
law 17051
subst 16810 16806 16739 17050 17052
+ 16722 1
+ 11241 17039
= 17054 17055
+ 11264 5
+ 17057 1
= 17058 16772
all 17059
spec 23 16693 3721
spec 17060 16703 17061
spec 17056 16712 17062
subst 16735 16807 16740 17053 17063
subst 16735 16740 16708 16805 17064
+ 16704 16005
+ 16722 16011
= 17067 17054
= 16011 1
+ 16684 16692
* 7154 17070
+ 9106 16730
* 9703 17072
= 17073 1
+ 16686 16690
+ 17070 17075
+ 16724 16727
+ 17072 17077
= 17078 1
+ 16692 17075
+ 16684 17080
+ 16730 17077
+ 9106 17082
= 17083 16751
= 17082 1
+ 16692 16690
+ 16686 17086
+ 16730 16727
+ 16724 17088
= 17089 16758
+ 1 16730
= 16767 17091
spec 15 16692 3721
spec 17092 16690 17093
refl 17087
law 17095
subst 17090 17086 16710 17094 17096
+ 16730 16758
+ 16724 16767
= 17098 17099
* 240 902
* 112 17101
* 17 17102
+ 17103 8
+ 17103 1
+ 5 17105
= 17104 17106
all 17107
spec 34 16692 3721
spec 17108 16686 17109
spec 17100 16690 17110
subst 17085 17087 16711 17097 17111
refl 17081
law 17113
subst 17084 17080 16711 17112 17114
+ 17072 1
+ 9106 16767
= 17116 17117
* 17 1854
+ 17119 5
+ 17120 1
+ 17119 8
= 17121 17122
all 17123
spec 23 16684 3721
spec 17124 16692 17125
spec 17118 17075 17126
subst 17079 17081 16712 17115 17127
* 51 17070
* 240 17070
+ 17129 17130
* 51 17072
* 457 17072
+ 17132 17133
= 17134 1
+ 17070 17130
+ 17072 17133
= 17137 17116
= 17133 1
* 240 16684
* 240 16692
+ 17140 17141
* 457 9106
* 457 16730
+ 17143 17144
= 17145 1
+ 16686 17141
+ 16724 17144
= 17148 16758
= 17144 1
* 240 16691
* 1 17151
* 457 16729
* 5 17153
= 17154 59
= 17153 1
* 240 11263
* 5 17157
* 457 16728
* 17 17159
= 17160 70
= 17159 1
* 1854 457
* 7648 1
* 127 9839
= 17164 17165
* 11319 1
* 240 59
= 17167 17168
all 17169
spec 86 112 3721
spec 17170 240 17171
spec 17166 457 17172
* 9151 457
* 457 127
* 17175 494
= 17176 7419
spec 11292 112 11293
refl 17174
law 17179
subst 17177 9151 1854 17178 17180
= 1 17176
* 17175 1
* 457 5012
= 17183 17184
spec 11305 112 11306
spec 17185 457 17186
subst 17182 17174 17157 17187 17180
subst 17162 17174 17163 17181 17188
subst 17162 17163 16688 17173 17189
refl 17158
law 17191
subst 17161 17157 16688 17190 17192
* 1790 11263
spec 11316 11263 11317
* 11319 11263
* 7221 16728
* 1 16728
= 17197 17198
refl 17196
law 17200
subst 17199 11319 1790 11324 17201
= 1 17197
spec 11331 11263 11332
subst 17203 17196 17151 17204 17201
subst 17156 17196 17194 17202 17205
subst 17156 17194 17158 17195 17206
subst 17156 17158 16689 17193 17207
refl 17152
law 17209
subst 17155 17151 16689 17208 17210
* 7958 16691
* 1757 1
* 5 9839
= 17213 17214
spec 85 240 9760
spec 17215 16691 17216
* 8811 16691
* 9178 16729
* 1 16729
= 17219 17220
spec 11292 1 11293
refl 17218
law 17223
subst 17221 8811 7958 17222 17224
= 1 17219
spec 11305 1 11306
spec 9181 16691 17227
subst 17226 17218 17141 17228 17224
subst 17150 17218 17212 17225 17229
subst 17150 17212 17152 17217 17230
subst 17150 17152 16690 17211 17231
refl 17147
law 17233
subst 17149 17141 16690 17232 17234
+ 1 17144
= 17145 17236
= 17143 1
* 240 2711
* 1 17239
* 457 9105
* 5 17241
= 17242 59
= 17241 1
* 5 9151
* 17 17175
= 17246 70
refl 17245
law 17248
subst 17247 9151 1854 17178 17249
* 1790 112
spec 11316 112 11317
* 11319 112
* 7221 127
= 17254 7937
refl 17253
law 17256
subst 17255 11319 1790 11324 17257
= 1 17254
spec 11331 112 11332
subst 17259 17253 17239 17260 17257
subst 17244 17253 17251 17258 17261
subst 17244 17251 17245 17252 17262
subst 17244 17245 16685 17250 17263
refl 17240
law 17265
subst 17243 17239 16685 17264 17266
* 7958 2711
spec 17215 2711 17216
* 8811 2711
* 9178 9105
* 1 9105
= 17271 17272
refl 17270
law 17274
subst 17273 8811 7958 17222 17275
= 1 17271
spec 9181 2711 17227
subst 17277 17270 17140 17278 17275
subst 17238 17270 17268 17276 17279
subst 17238 17268 17240 17269 17280
subst 17238 17240 16686 17267 17281
refl 17142
law 17283
subst 17237 17140 16686 17282 17284
subst 17146 17147 17075 17235 17285
* 457 16751
+ 17143 9839
= 17287 17288
spec 11466 16684 11467
spec 17289 16692 17290
subst 17139 17142 17075 17286 17291
refl 17136
law 17293
subst 17138 17130 17075 17292 17294
+ 1 17133
= 17134 17296
= 17132 1
* 51 16684
* 51 16692
+ 17299 17300
* 51 9106
* 51 16730
+ 17302 17303
= 17304 1
+ 16684 17300
+ 9106 17303
= 17307 16751
spec 56 16692 3721
refl 17306
law 17310
subst 17308 17300 16692 17309 17311
+ 1 17303
= 17304 17313
spec 56 16684 3721
refl 17301
law 17316
subst 17314 17299 16684 17315 17317
subst 17305 17306 17070 17312 17318
* 51 16751
+ 17302 55
= 17320 17321
* 51 8
+ 358 55
= 17323 17324
all 17325
spec 74 51 3721
spec 17326 16684 17327
spec 17322 16692 17328
subst 17298 17301 17070 17319 17329
refl 17131
law 17331
subst 17297 17129 17070 17330 17332
subst 17135 17136 17076 17295 17333
spec 16183 17070 16184
subst 17074 17131 17076 17334 17335
subst 17074 17076 16712 17128 17336
* 7154 16004
* 9703 16010
= 17339 16181
= 16010 1
* 1 1757
+ 64 17342
* 17343 112
* 11504 127
= 17345 1
* 64 112
* 17342 112
+ 17347 17348
* 11270 127
+ 9109 17350
= 17351 1
+ 16684 17348
+ 9106 17350
= 17354 16751
= 17350 1
* 1757 112
* 1 17357
* 11269 127
* 5 17359
= 17360 59
= 17359 1
* 5 11288
* 494 127
* 17 17364
= 17365 70
spec 7420 112 7421
refl 17363
law 17368
subst 17366 11288 11263 17367 17369
spec 13239 112 13240
subst 17362 17363 16691 17370 17371
refl 17358
law 17373
subst 17361 17357 16691 17372 17374
* 11270 1
* 5 13237
= 17376 17377
spec 85 1757 9760
spec 17378 112 17379
subst 17356 17358 16692 17375 17380
refl 17353
law 17382
subst 17355 17348 16692 17381 17383
+ 1 17350
= 17351 17385
* 6175 1
* 5 70
= 17387 17388
spec 85 5 9760
spec 17389 112 17390
refl 17349
law 17392
subst 17386 17347 16684 17391 17393
subst 17352 17353 17070 17384 17394
* 11504 1
+ 17387 17376
= 17396 17397
+ 6185 5
* 17399 1
+ 9110 59
= 17400 17401
all 17402
spec 80 64 3721
spec 17403 17342 17404
spec 17398 112 17405
subst 17346 17349 17070 17395 17406
= 16010 7937
= 11236 1
+ 5 1757
* 17410 1
= 11576 1
+ 59 17213
= 11581 1
+ 64 17213
= 11585 6176
= 11580 1
* 5 7978
= 11589 1
* 64 457
spec 17389 457 17390
= 11594 7419
= 70 9737
spec 66 5 3721
spec 17423 1 17424
refl 2380
law 17426
subst 17422 59 64 17425 17427
= 1 11594
spec 9116 1 9117
spec 84 457 17430
subst 17429 2380 17418 17431 17427
subst 17419 2380 17420 17428 17432
subst 17419 17420 17342 17421 17433
= 11605 70
refl 17214
law 17436
subst 17435 9839 7978 9844 17437
spec 13239 1 13240
subst 17417 17214 17418 17438 17439
subst 17417 17418 17342 17434 17440
refl 17415
law 17442
subst 17416 17213 17342 17441 17443
+ 1 11580
= 11581 17445
refl 17413
law 17447
subst 17446 59 64 17425 17448
subst 17414 17415 17343 17444 17449
* 11575 1
+ 70 13237
= 17451 17452
spec 10981 1757 10982
spec 17453 1 17454
subst 17412 17413 17343 17450 17455
= 11236 64
= 11235 1
* 9703 5
= 11631 1
+ 358 9178
= 11634 1
+ 5 9178
= 11637 25
refl 17463
law 17465
subst 17464 9178 1757 13246 17466
+ 1 11344
= 11634 17468
spec 56 5 3721
refl 17461
law 17471
subst 17469 358 5 17470 17472
subst 17462 17463 17410 17467 17473
spec 9900 5 9906
subst 17460 17461 17410 17474 17475
= 11235 9737
refl 1120
law 17478
subst 17477 458 9703 9725 17479
subst 17458 17459 17410 17476 17480
refl 16003
law 17482
subst 17457 1120 17410 17481 17483
subst 17409 17411 17343 17456 17484
subst 17408 16003 17343 17485 16679
subst 17341 17344 17070 17407 17486
refl 17338
law 17488
subst 17340 16004 17070 17487 17489
* 1 16010
= 16011 17491
refl 16005
law 17493
subst 17492 241 7154 7178 17494
subst 17069 17338 17071 17490 17495
subst 17069 17071 16712 17337 17496
refl 17066
law 17498
subst 17068 16005 16712 17497 17499
+ 1 16011
= 16012 17501
= 16009 1
+ 16693 16696
* 9703 17504
+ 11241 16715
* 9798 17506
= 17507 1
+ 17504 16702
+ 17506 1
+ 11241 16841
= 17510 17511
spec 17060 16696 17061
spec 17512 16702 17513
* 51 17504
* 457 17504
+ 17515 17516
* 51 17506
* 494 17506
+ 17518 17519
= 17520 1
+ 17504 17516
+ 17506 17519
= 17523 17510
= 17519 1
+ 16701 16699
spec 16983 16699 16984
* 457 16693
* 457 16696
+ 17528 17529
* 494 11241
* 494 16715
+ 17531 17532
= 17533 1
+ 16701 17529
+ 11244 17532
= 17536 16981
= 17532 1
* 457 16695
* 1 17539
* 494 16714
* 5 17541
= 17542 59
= 17541 1
* 457 16694
* 5 17545
* 494 16687
* 17 17547
= 17548 70
= 17547 1
* 457 240
* 127 17551
* 494 457
* 240 17553
= 17554 8811
spec 7420 240 7421
refl 17552
law 17557
subst 17555 17551 16687 17556 17558
* 7648 240
* 11242 1
* 240 7418
= 17561 17562
spec 9182 457 9183
spec 17563 240 17564
* 17175 240
* 11526 457
= 17567 7978
spec 7420 127 7421
refl 17566
law 17570
subst 17568 17175 7648 17569 17571
= 1 17567
* 11526 1
* 494 8811
= 17574 17575
spec 13226 127 13227
spec 17576 240 17577
subst 17573 17566 17545 17578 17571
subst 17550 17566 17560 17572 17579
subst 17550 17560 17552 17565 17580
subst 17550 17552 16697 17559 17581
refl 17546
law 17583
subst 17549 17545 16697 17582 17584
* 1757 16694
spec 13239 16694 13240
* 9178 16694
* 11344 16687
* 1 16687
= 17589 17590
refl 17588
law 17592
subst 17591 9178 1757 13246 17593
= 1 17589
spec 13253 16694 13254
subst 17595 17588 17539 17596 17593
subst 17544 17588 17586 17594 17597
subst 17544 17586 17546 17587 17598
subst 17544 17546 16698 17585 17599
refl 17540
law 17601
subst 17543 17539 16698 17600 17602
* 7978 16695
* 1821 1
* 5 7418
= 17605 17606
spec 85 457 9760
spec 17607 16695 17608
* 9839 16695
* 9841 16714
* 1 16714
= 17611 17612
refl 17610
law 17614
subst 17613 9839 7978 9844 17615
= 1 17611
spec 13226 1 13227
spec 11304 16695 17618
subst 17617 17610 17529 17619 17615
subst 17538 17610 17604 17616 17620
subst 17538 17604 17540 17609 17621
subst 17538 17540 16699 17603 17622
refl 17535
law 17624
subst 17537 17529 16699 17623 17625
+ 1 17532
= 17533 17627
= 17531 1
* 457 8807
* 1 17630
* 494 8812
* 5 17632
= 17633 59
= 17632 1
* 5 17175
= 11527 70
refl 17636
law 17638
subst 17637 17175 7648 17569 17639
* 1757 127
spec 13239 127 13240
* 9178 127
* 11344 240
= 17644 7958
refl 17643
law 17646
subst 17645 9178 1757 13246 17647
= 1 17644
spec 13253 127 13254
subst 17649 17643 17630 17650 17647
subst 17635 17643 17641 17648 17651
subst 17635 17641 17636 17642 17652
subst 17635 17636 16700 17640 17653
refl 17631
law 17655
subst 17634 17630 16700 17654 17656
* 7978 8807
spec 17607 8807 17608
* 9839 8807
* 9841 8812
* 1 8812
= 17661 17662
refl 17660
law 17664
subst 17663 9839 7978 9844 17665
= 1 17661
spec 11304 8807 17618
subst 17667 17660 17528 17668 17665
subst 17629 17660 17658 17666 17669
subst 17629 17658 17631 17659 17670
subst 17629 17631 16701 17657 17671
refl 17530
law 17673
subst 17628 17528 16701 17672 17674
subst 17534 17535 17526 17626 17675
* 494 16769
+ 17531 7418
= 17677 17678
* 902 8
+ 7228 11349
= 17680 17681
all 17682
spec 74 457 3721
spec 17683 16693 17684
spec 17679 16696 17685
subst 17525 17530 17526 17676 17686
subst 17525 17526 16702 17527 17687
refl 17522
law 17689
subst 17524 17516 16702 17688 17690
+ 1 17519
= 17520 17692
= 17518 1
* 51 16693
* 51 16696
+ 17695 17696
* 51 11241
* 51 16715
+ 17698 17699
= 17700 1
+ 16693 17696
+ 11241 17699
= 17703 16769
spec 56 16696 3721
refl 17702
law 17706
subst 17704 17696 16696 17705 17707
+ 1 17699
= 17700 17709
spec 56 16693 3721
refl 17697
law 17712
subst 17710 17695 16693 17711 17713
subst 17701 17702 17504 17708 17714
* 51 16769
+ 17698 55
= 17716 17717
spec 17326 16693 17327
spec 17718 16696 17719
subst 17694 17697 17504 17715 17720
refl 17517
law 17722
subst 17693 17515 17504 17721 17723
subst 17521 17522 17509 17691 17724
spec 9900 17504 9906
subst 17508 17517 17509 17725 17726
subst 17508 17509 16704 17514 17727
* 9703 16001
* 9798 16008
= 17730 9898
= 16008 1
* 1 1790
+ 64 17733
* 17734 127
+ 6175 13026
* 17736 240
= 17737 1
* 64 127
* 17733 127
+ 17739 17740
* 13026 240
+ 11509 17742
= 17743 1
+ 16693 17740
+ 11241 17742
= 17746 16769
= 17742 1
* 1790 127
* 1 17749
* 7416 240
* 5 17751
= 17752 59
= 17751 1
* 5 8809
* 17 17551
= 17756 70
spec 11292 127 11293
refl 17755
law 17759
subst 17757 8809 16694 17758 17760
spec 11316 127 11317
subst 17754 17755 16695 17761 17762
refl 17750
law 17764
subst 17753 17749 16695 17763 17765
* 13026 1
* 5 9830
= 17767 17768
spec 85 1790 9760
spec 17769 127 17770
subst 17748 17750 16696 17766 17771
refl 17745
law 17773
subst 17747 17740 16696 17772 17774
+ 1 17742
= 17743 17776
spec 17389 127 17390
refl 17741
law 17779
subst 17777 17739 16693 17778 17780
subst 17744 17745 17504 17775 17781
* 17736 1
+ 17387 17767
= 17783 17784
spec 17403 17733 17404
spec 17785 127 17786
subst 17738 17741 17504 17782 17787
= 16008 7958
= 16007 1
+ 1 7958
* 5 17791
* 17 17410
= 17793 1
* 5 7958
+ 59 17795
* 17 1757
+ 69 17797
= 17798 1
+ 64 17795
+ 6175 17797
= 17801 6176
= 17797 1
* 64 240
spec 17389 240 17390
= 11226 7978
refl 1373
law 17807
subst 17806 59 64 17425 17808
= 1 11226
spec 84 240 17430
subst 17810 1373 17795 17811 17808
subst 17803 1373 17804 17809 17812
subst 17803 17804 17733 17805 17813
refl 17800
law 17815
subst 17802 17795 17733 17814 17816
+ 1 17797
= 17798 17818
refl 17796
law 17820
subst 17819 59 64 17425 17821
subst 17799 17800 17734 17817 17822
spec 10966 1 10967
spec 72 7958 17824
subst 17794 17796 17734 17823 17825
= 16007 70
= 1120 1
* 7154 1
= 17459 1
+ 55 8811
= 17461 1
+ 1 8811
= 17463 8
refl 17833
law 17835
subst 17834 8811 7958 17222 17836
+ 1 9178
= 17461 17838
spec 56 1 3721
refl 17831
law 17841
subst 17839 55 1 17840 17842
subst 17832 17833 17791 17837 17843
spec 16183 1 16184
subst 17830 17831 17791 17844 17845
= 1120 64
refl 15464
law 17848
subst 17847 241 7154 7178 17849
subst 17828 17829 17791 17846 17850
refl 16000
law 17852
subst 17827 15464 17791 17851 17853
subst 17790 17792 17734 17826 17854
subst 17789 16000 17734 17855 16453
subst 17732 17735 17504 17788 17856
refl 17729
law 17858
subst 17731 16001 17504 17857 17859
* 1 16008
= 16009 17861
refl 16002
law 17863
subst 17862 458 9703 9725 17864
subst 17503 17729 17505 17860 17865
subst 17503 17505 16704 17728 17866
refl 16006
law 17868
subst 17502 16002 16704 17867 17869
subst 16013 17066 16713 17500 17870
subst 16013 16713 16708 17065 17871
subst 16709 16006 16708 17872 17869
* 5 16687
* 1 17874
+ 17875 17342
+ 17733 17876
+ 64 17877
+ 112 127
* 17878 17879
* 17 16716
* 5 17881
+ 17882 11270
+ 13026 17883
+ 6175 17884
+ 127 240
* 17885 17886
= 17887 1
+ 16684 16693
+ 17889 16738
+ 9106 11241
+ 17891 16743
= 17892 1
+ 17891 1
= 17894 16801
spec 17124 16693 17125
spec 17895 16738 17896
subst 17893 16748 16708 16799 17897
* 64 17879
* 17877 17879
+ 17899 17900
* 6175 17886
* 17884 17886
+ 17902 17903
= 17904 1
+ 17889 17900
+ 17891 17903
= 17907 17894
= 17903 1
+ 16686 16696
+ 17910 16813
+ 16724 16715
+ 17912 16818
= 17913 1
+ 17912 1
= 17915 16867
* 112 11242
* 17 17917
+ 17918 5
+ 17919 1
+ 17918 8
= 17920 17921
all 17922
spec 23 16686 3721
spec 17923 16696 17924
spec 17916 16813 17925
subst 17914 16830 16738 16865 17926
* 17733 17879
* 17876 17879
+ 17928 17929
* 13026 17886
* 17883 17886
+ 17931 17932
= 17933 1
+ 17910 17929
+ 17912 17932
= 17936 17915
= 17932 1
+ 16690 16699
+ 17939 16887
+ 16727 16719
+ 17941 16892
= 17942 1
+ 17941 1
= 17944 16935
* 240 16919
* 112 17946
* 17 17947
+ 17948 5
+ 17949 1
+ 17948 8
= 17950 17951
all 17952
spec 23 16690 3721
spec 17953 16699 17954
spec 17945 16887 17955
subst 17943 16911 16813 16933 17956
* 17875 17879
* 17342 17879
+ 17958 17959
* 17882 17886
* 11270 17886
+ 17961 17962
= 17963 1
+ 17939 17959
+ 17941 17962
= 17966 17944
= 17962 1
* 17342 127
+ 17348 17969
+ 17350 11510
= 17971 1
+ 16692 17969
+ 16730 11510
= 17974 16767
= 11510 1
* 1 17641
= 11521 59
= 11520 1
subst 17979 17636 16700 17640 17642
refl 17977
law 17981
subst 17978 17641 16700 17980 17982
spec 17378 127 17379
subst 17976 17977 16701 17983 17984
refl 17973
law 17986
subst 17975 17969 16701 17985 17987
+ 1 11510
= 17971 17989
refl 17970
law 17991
subst 17990 17348 16692 17381 17992
subst 17972 17973 16887 17988 17993
* 11270 128
+ 17350 17376
= 17995 17996
* 11272 8
* 11272 5
+ 17999 11544
= 17998 18000
all 18001
spec 74 17342 3721
spec 18002 112 18003
spec 17997 127 18004
subst 17968 17970 16887 17994 18005
refl 17965
law 18007
subst 17967 17959 16887 18006 18008
+ 1 17962
= 17963 18010
= 17961 1
* 17875 112
* 17875 127
+ 18013 18014
* 17882 127
* 17882 240
+ 18016 18017
= 18018 1
+ 16690 18014
+ 16727 18017
= 18021 16765
= 18017 1
* 17874 127
* 1 18024
* 17881 240
* 5 18026
= 18027 59
= 18026 1
* 16687 127
* 5 18030
* 16716 240
* 17 18032
= 18033 70
= 18032 1
* 240 7648
* 457 11242
= 18037 1
* 16694 457
* 16687 1
* 240 9839
= 18040 18041
spec 9182 240 9183
spec 18042 457 18043
* 8809 457
* 17551 494
= 18046 7419
refl 18045
law 18048
subst 18047 8809 16694 17758 18049
= 1 18046
* 17551 1
* 457 8811
= 18052 18053
spec 11305 127 11306
spec 18054 457 18055
subst 18051 18045 18036 18056 18049
subst 18038 18045 18039 18050 18057
subst 18038 18039 16697 18044 18058
* 240 17175
* 457 11526
= 18061 9839
refl 18060
law 18063
subst 18062 17175 7648 17569 18064
* 16716 1
* 457 7418
= 18066 18067
spec 11305 457 11306
spec 18068 127 18069
subst 18035 18060 18036 18065 18070
subst 18035 18036 16697 18059 18071
refl 18031
law 18073
subst 18034 18030 16697 18072 18074
* 17881 1
* 17 18066
= 18076 18077
spec 9116 16687 9117
spec 18078 127 18079
subst 18029 18031 16698 18075 18080
refl 18025
law 18082
subst 18028 18024 16698 18081 18083
* 17882 1
* 5 18076
= 18085 18086
spec 85 17874 9760
spec 18087 127 18088
subst 18023 18025 16699 18084 18089
refl 18020
law 18091
subst 18022 18014 16699 18090 18092
+ 1 18017
= 18018 18094
= 18016 1
* 17874 112
* 1 18097
* 17881 127
* 5 18099
= 18100 59
= 18099 1
* 16687 112
* 5 18103
* 16716 127
* 17 18105
= 18106 70
= 18105 1
* 240 11288
* 457 17364
= 18110 9839
refl 18109
law 18112
subst 18111 11288 11263 17367 18113
spec 18068 112 18069
subst 18108 18109 17157 18114 18115
subst 18108 17157 16688 17190 18116
refl 18104
law 18118
subst 18107 18103 16688 18117 18119
spec 18078 112 18079
subst 18102 18104 16689 18120 18121
refl 18098
law 18123
subst 18101 18097 16689 18122 18124
spec 18087 112 18088
subst 18096 18098 16690 18125 18126
refl 18015
law 18128
subst 18095 18013 16690 18127 18129
subst 18019 18020 17939 18093 18130
* 17882 128
+ 18016 18085
= 18132 18133
* 112 16919
* 17 18135
* 18136 8
* 18136 5
* 18136 1
+ 18138 18139
= 18137 18140
all 18141
spec 74 17875 3721
spec 18142 112 18143
spec 18134 127 18144
subst 18012 18015 17939 18131 18145
refl 17960
law 18147
subst 18011 17958 17939 18146 18148
subst 17964 17965 17940 18009 18149
* 17883 1
+ 18085 17376
= 18151 18152
+ 18136 5
* 18154 1
+ 18139 59
= 18155 18156
all 18157
spec 80 17875 3721
spec 18158 17342 18159
spec 18153 17879 18160
subst 17938 17960 17940 18150 18161
subst 17938 17940 16813 17957 18162
refl 17935
law 18164
subst 17937 17929 16813 18163 18165
+ 1 17932
= 17933 18167
= 17931 1
* 17733 112
+ 18170 17740
* 13026 127
+ 18172 17742
= 18173 1
+ 16686 17740
+ 16724 17742
= 18176 16758
refl 18175
law 18178
subst 18177 17740 16696 17772 18179
= 18173 17776
= 18172 1
* 1 17251
* 7416 127
* 5 18184
= 18185 59
= 18184 1
subst 18187 17245 16685 17250 17252
refl 18183
law 18189
subst 18186 17251 16685 18188 18190
spec 17769 112 17770
subst 18182 18183 16686 18191 18192
refl 18171
law 18194
subst 18181 18170 16686 18193 18195
subst 18174 18175 17910 18180 18196
* 13026 128
+ 18172 17767
= 18198 18199
* 13033 8
* 13033 5
* 13033 1
+ 18202 18203
= 18201 18204
all 18205
spec 74 17733 3721
spec 18206 112 18207
spec 18200 127 18208
subst 18169 18171 17910 18197 18209
refl 17930
law 18211
subst 18168 17928 17910 18210 18212
subst 17934 17935 17911 18166 18213
* 17884 1
+ 17767 18151
= 18215 18216
+ 13033 5
* 18218 1
+ 18203 59
= 18219 18220
all 18221
spec 80 17733 3721
spec 18222 17876 18223
spec 18217 17879 18224
subst 17909 17930 17911 18214 18225
subst 17909 17911 16738 17927 18226
refl 17906
law 18228
subst 17908 17900 16738 18227 18229
+ 1 17903
= 17904 18231
= 17902 1
+ 17347 17739
+ 9109 11509
= 18235 1
+ 16684 17739
+ 9106 11509
= 18238 16751
refl 18237
law 18240
subst 18239 17739 16693 17778 18241
+ 1 11509
= 18235 18243
refl 18234
law 18245
subst 18244 17347 16684 17391 18246
subst 18236 18237 17889 18242 18247
* 6175 128
+ 9109 17387
= 18249 18250
* 6185 8
* 6185 5
+ 18253 9110
= 18252 18254
all 18255
spec 74 64 3721
spec 18256 112 18257
spec 18251 127 18258
subst 18233 18234 17889 18248 18259
refl 17901
law 18261
subst 18232 17899 17889 18260 18262
subst 17905 17906 17890 18230 18263
* 17885 1
+ 17387 18215
= 18265 18266
spec 17403 17877 17404
spec 18267 17879 18268
subst 17888 17901 17890 18264 18269
subst 17888 17890 16708 17898 18270
* 17878 1892
* 17885 2115
= 18273 18265
= 2436 12502
spec 15 127 3721
spec 18275 112 18276
refl 18272
law 18278
subst 18274 1892 17879 18277 18279
* 1 2115
= 15998 18281
= 15997 1
* 17410 17791
* 11575 17410
= 18285 1
+ 17734 17876
+ 17736 1
+ 13026 1
+ 6175 18289
= 18288 18290
+ 17399 1
+ 6185 8
= 18292 18293
all 18294
spec 23 64 3721
spec 18295 17733 18296
spec 18291 17876 18297
* 1757 17791
+ 17792 18299
* 11269 17410
+ 17793 18301
= 18302 1
+ 17734 18299
+ 17736 18301
= 18305 18288
= 18301 1
+ 17342 17875
+ 11270 1
+ 1 11270
= 18309 18310
spec 15 17342 3721
spec 18311 17875 18312
* 1757 7958
+ 17213 18314
* 11269 1757
+ 11580 18316
= 18317 1
+ 17342 18314
+ 11270 18316
= 18320 18309
= 18316 1
* 5 17590
* 5 16716
* 17 18324
= 18325 1
* 64 16687
spec 17389 16687 17390
* 59 16687
* 69 16716
* 1 16716
= 18330 18331
refl 18329
law 18333
subst 18332 59 64 17425 18334
= 1 18330
spec 84 16687 17430
subst 18336 18329 18323 18337 18334
subst 18326 18329 18327 18335 18338
subst 18326 18327 17875 18328 18339
* 457 7958
* 5 18341
* 494 1757
* 17 18343
= 18344 70
= 18343 1
* 1 17551
* 5 17553
= 18348 59
refl 18347
law 18350
subst 18349 17551 16687 17556 18351
* 7978 240
spec 17607 240 17608
* 9839 240
* 9841 457
= 18356 7978
refl 18355
law 18358
subst 18357 9839 7978 9844 18359
= 1 18356
spec 11304 240 17618
subst 18361 18355 18341 18362 18359
subst 18346 18355 18353 18360 18363
subst 18346 18353 18347 18354 18364
subst 18346 18347 17590 18352 18365
refl 18342
law 18367
subst 18345 18341 17590 18366 18368
spec 13239 7958 13240
subst 18322 18342 18323 18369 18370
subst 18322 18323 17875 18340 18371
refl 18319
law 18373
subst 18321 18314 17875 18372 18374
+ 1 18316
= 18317 18376
refl 18315
law 18378
subst 18377 17213 17342 17441 18379
subst 18318 18319 18308 18375 18380
* 11269 8
+ 11580 13237
= 18382 18383
* 7841 8
* 7841 5
+ 18386 11535
= 18385 18387
all 18388
spec 74 1757 3721
spec 18389 1 18390
spec 18384 7958 18391
subst 18307 18315 18308 18381 18392
subst 18307 18308 17876 18313 18393
refl 18304
law 18395
subst 18306 18299 17876 18394 18396
+ 1 18301
= 18302 18398
refl 18300
law 18400
subst 18399 17792 17734 17826 18401
subst 18303 18304 18287 18397 18402
spec 17453 17791 17454
subst 18286 18300 18287 18403 18404
subst 18286 18287 17878 18298 18405
* 17410 15464
* 11575 1120
= 18408 17451
refl 18407
law 18410
subst 18409 15464 17791 17851 18411
* 1 1120
= 15997 18413
refl 15465
law 18415
subst 18414 1120 17410 17481 18416
subst 18283 18407 18284 18412 18417
subst 18283 18284 17878 18406 18418
refl 15466
law 18420
subst 18282 15465 17878 18419 18421
subst 15999 18272 17880 18280 18422
subst 15999 17880 16708 18271 18423
subst 15999 16708 16006 17873 18424
subst 15999 16006 11235 16683 18425
mp 15467 15996 18426
mp 15463 3721 18427
intro 18428
gen 18429
mp 11153 11154 18430
intro 18431
dne 18432
mp 15432 3721 18433
intro 18434
gen 18435
mp 11153 11154 18436
intro 18437
dne 18438
mp 15401 3721 18439
intro 18440
gen 18441
mp 11153 11154 18442
intro 18443
dne 18444
intro 18445
intro 18446
intro 18447
gen 18448
gen 18449
gen 18450
gen 18451
gen 18452
mp 2153 15376 18453
intro 18454
mp 1891 3721 13636
spec 181 5 3721
imp 108 8362
imp 1267 18458
spec 8375 1 8376
spec 18459 5 18460
mp 186 18461 3721
mp 204 18462 3721
mp 15115 18457 18463
intro 18464
dne 18465
intro 18466
mp 1968 18456 18467
intro 18468
intro 18469
gen 18470
gen 18471
mp 1974 18455 18472
intro 18473
imp 2617 89
all 18475
imp 18476 89
imp 1887 18477
all 18478
imp 1786 89
all 18480
imp 18481 89
ind 1887
spec 18480 51 3721
spec 1819 1 3721
mp 1819 18484 18485
intro 18486
mp 18482 18483 18487
imp 2710 89
all 18489
imp 18490 89
spec 18489 9737 3721
s 11263
+ 18493 1
= 18494 2685
imp 18495 89
all 18496
imp 18497 89
+ 2690 11263
= 17 18499
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
imp 18498 18504
imp 18505 89
imp 18506 89
imp 2683 18507
imp 18508 89
imp 18509 89
imp 372 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
all 18516
imp 18517 89
imp 2647 18518
imp 895 5952
all 18520
all 18521
imp 18522 973
imp 18523 89
imp 18524 89
imp 372 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 462 5952
all 18534
all 18535
= 7812 468
imp 18537 89
all 18538
imp 18539 89
+ 473 7512
= 17 18541
imp 18542 89
all 18543
imp 18544 89
imp 18545 89
imp 18540 18546
imp 18547 89
imp 18548 89
imp 18536 18549
imp 18550 89
imp 18551 89
imp 372 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18533 18560
all 18561
spec 1883 17 3721
spec 18562 5 18563
spec 18519 1 18564
mp 1850 18565 3721
mp 1880 18492 18566
intro 18567
mp 18491 3721 18568
intro 18569
gen 18570
mp 1886 3721 18571
intro 18572
dne 18573
intro 18574
gen 18575
mp 18479 18488 18576
gen 18577
mp 1889 18474 18578
intro 18579
s 11242
+ 18581 1
= 18582 7684
imp 18583 89
all 18584
imp 18585 89
+ 7689 11242
= 17 18587
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
imp 18586 18592
imp 18593 89
imp 18594 89
imp 7681 18595
imp 18596 89
imp 18597 89
imp 372 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
= 7 685
imp 18607 89
all 18608
imp 18609 89
* 1 685
+ 18611 5
= 457 18612
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 18610 18617
imp 18618 89
imp 18619 307
imp 7678 18620
all 18621
all 18622
imp 18623 89
imp 18594 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 815 307
imp 5693 18632
all 18633
all 18634
imp 18635 89
imp 7761 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
= 935 904
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
imp 901 18649
imp 18650 89
imp 18651 307
imp 895 18652
all 18653
all 18654
imp 18655 89
imp 891 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
all 18664
all 18665
spec 927 5 3721
spec 18666 1 18667
spec 925 261 18668
spec 18644 9105 18669
s 11251
+ 18671 1
= 18672 5699
imp 18673 89
all 18674
imp 18675 89
+ 5704 11251
= 17 18677
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
imp 18676 18682
imp 18683 89
imp 18684 89
imp 7738 18685
imp 18686 89
imp 18687 89
imp 372 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
s 13185
+ 18697 1
= 18698 7435
imp 18699 89
all 18700
imp 18701 89
+ 7440 13185
= 17 18703
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
imp 18702 18708
imp 18709 89
imp 18710 89
imp 7432 18711
imp 18712 89
imp 18713 89
imp 372 18714
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
= 112 365
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 363 18727
imp 18728 89
= 240 5976
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
imp 5975 18734
imp 18735 89
imp 8192 18736
imp 5693 18737
all 18738
all 18739
= 112 18677
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
imp 18676 18745
imp 18746 89
imp 18747 89
imp 18740 18748
imp 18749 89
imp 18750 89
imp 18729 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
spec 18720 5 3721
spec 18754 1 3721
s 9882
= 357 18759
imp 18760 89
all 18761
imp 18762 89
* 1 18759
+ 18764 51
= 127 18765
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 18763 18770
imp 18771 89
= 428 458
imp 18773 89
all 18774
imp 18775 89
= 428 1022
imp 18777 89
all 18778
imp 18779 89
* 51 127
s 18781
= 7 18782
imp 18783 89
all 18784
imp 18785 89
* 1 18782
+ 18787 5
= 240 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18786 18793
imp 18794 89
= 7 8256
imp 18796 89
all 18797
imp 18798 89
+ 8261 5
= 112 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
imp 18799 18805
imp 18806 89
imp 18795 18807
imp 18780 18808
spec 18622 0 3721
spec 18809 51 18810
spec 432 240 3721
mp 18776 18811 18812
mp 18772 18813 3721
mp 372 3721 18814
= 5 494
imp 18816 89
* 380 240
s 18818
= 5939 18819
imp 18820 89
all 18821
imp 18822 89
* 1 18819
+ 18824 5937
= 457 18825
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 18823 18830
imp 18831 89
= 14467 1222
imp 18833 89
all 18834
imp 18835 89
= 13787 1187
imp 18837 89
all 18838
imp 18839 89
* 8313 457
s 18841
= 7 18842
imp 18843 89
all 18844
imp 18845 89
* 1 18842
+ 18847 5
= 494 18848
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 18846 18853
imp 18854 89
* 8313 127
s 18856
= 7 18857
imp 18858 89
all 18859
imp 18860 89
* 1 18857
+ 18862 5
= 240 18863
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
imp 18861 18868
imp 18869 89
imp 18855 18870
imp 18840 18871
imp 911 18619
imp 7429 18873
all 18874
spec 18875 6 3721
spec 18872 11290 18876
= 13787 6
imp 18878 89
all 18879
imp 18880 89
imp 8362 18881
spec 175 6 3721
spec 18882 494 18883
mp 1116 18884 3721
mp 18836 18877 18885
= 400 935
imp 18887 89
all 18888
imp 18889 89
* 261 457
s 18891
= 7 18892
imp 18893 89
all 18894
imp 18895 89
* 1 18892
+ 18897 5
= 494 18898
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18896 18903
imp 18904 89
= 5971 18842
imp 18906 89
all 18907
imp 18908 89
+ 18847 5969
= 494 18910
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18909 18915
imp 18916 89
imp 18905 18917
imp 18890 18918
* 380 494
s 18920
= 7288 18921
imp 18922 89
all 18923
imp 18924 89
* 1 18921
+ 18926 7286
= 902 18927
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
imp 18925 18932
imp 18933 89
imp 911 18934
imp 1218 18935
all 18936
spec 18937 5 3721
spec 18919 1 18938
mp 1116 18939 3721
all 18875
imp 2195 945
all 18942
all 18943
= 400 1187
imp 18945 89
all 18946
imp 18947 89
imp 348 18905
imp 18948 18949
imp 18944 18950
* 168 935
s 18952
= 7 18953
imp 18954 89
all 18955
imp 18956 89
* 1 18953
+ 18958 5
= 1036 18959
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
imp 18957 18964
imp 18965 89
imp 18966 911
imp 2016 18967
all 18968
all 18969
imp 18619 911
imp 7429 18971
imp 18970 18972
all 18973
* 168 1036
s 18975
= 7 18976
imp 18977 89
all 18978
imp 18979 89
* 1 18976
+ 18981 5
= 1179 18982
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 18980 18987
imp 18988 89
imp 18989 944
imp 800 18990
all 18991
all 18992
imp 815 944
imp 952 18994
imp 18993 18995
all 18996
all 18997
* 168 1179
s 18999
= 7 19000
imp 19001 89
all 19002
imp 19003 89
* 1 19000
+ 19005 5
= 1084 19006
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 19004 19011
imp 19012 89
= 1036 808
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
imp 806 19018
imp 19019 89
imp 19013 19020
imp 800 19021
all 19022
all 19023
= 902 856
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
imp 854 19029
imp 19030 89
imp 19031 18966
imp 952 19032
imp 19024 19033
all 19034
all 19035
all 19036
* 168 1084
s 19038
= 7 19039
imp 19040 89
all 19041
imp 19042 89
* 1 19039
+ 19044 5
= 1047 19045
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
imp 19043 19050
imp 19051 89
imp 19052 815
imp 800 19053
all 19054
all 19055
imp 959 18989
imp 952 19057
imp 19056 19058
all 19059
all 19060
all 19061
all 19062
= 1076 937
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
imp 934 19068
imp 19069 89
imp 19070 815
imp 800 19071
all 19072
all 19073
= 1084 808
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
imp 806 19079
imp 19080 89
imp 959 19081
imp 952 19082
imp 19074 19083
all 19084
all 19085
all 19086
all 19087
all 19088
spec 968 240 3721
spec 19089 127 19090
spec 19063 112 19091
spec 19037 17 19092
spec 18998 1022 19093
spec 18974 5 19094
spec 18951 1 19095
mp 18941 19096 3721
mp 7678 19097 3721
mp 307 19098 3721
mp 18619 18940 19099
mp 18832 18886 19100
intro 19101
imp 4974 89
imp 19103 8362
imp 121 19104
spec 210 5 3721
spec 19105 494 19106
= 400 6
imp 19108 89
all 19109
imp 19110 89
imp 19111 121
spec 615 5 3721
spec 19112 494 19113
mp 7678 19114 3721
mp 6159 19107 19115
mp 18817 19116 3721
mp 1116 19102 19117
mp 5951 3721 19118
intro 19119
* 17 1036
s 19121
+ 19122 1
s 6
* 19124 127
s 19125
= 19123 19126
imp 19127 89
all 19128
imp 19129 89
* 1 19126
+ 19131 19121
= 240 19132
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
imp 19130 19137
imp 19138 89
subst 4925 5 494 3721 5010
* 2199 127
s 19141
= 5971 19142
imp 19143 89
all 19144
imp 19145 89
* 1 19142
+ 19147 5969
= 240 19148
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 19146 19153
imp 19154 89
= 7 15468
imp 19156 89
all 19157
imp 19158 89
* 1 15468
+ 19160 5
= 127 19161
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
imp 19159 19166
imp 19167 89
= 1023 15468
imp 19169 89
all 19170
imp 19171 89
+ 19160 494
= 127 19173
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
imp 19172 19178
imp 19179 89
= 6004 15494
imp 19181 89
all 19182
imp 19183 89
* 1 15494
+ 19185 902
= 240 19186
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 19184 19191
imp 19192 89
= 7 15494
imp 19194 89
all 19195
imp 19196 89
+ 19185 5
= 240 19198
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
imp 19197 19203
imp 19204 89
= 494 1
imp 19205 19206
imp 19193 19207
= 169 11671
imp 19209 89
all 19210
imp 19211 89
* 1 11671
+ 19213 17
= 457 19214
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
imp 19212 19219
imp 19220 89
= 7 11671
imp 19222 89
all 19223
imp 19224 89
+ 19213 5
= 457 19226
imp 19227 89
all 19228
imp 19229 89
imp 19230 89
imp 19225 19231
imp 19232 89
imp 19233 104
imp 19221 19234
all 19235
= 169 18892
imp 19237 89
all 19238
imp 19239 89
+ 18897 17
= 494 19241
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
imp 19240 19246
imp 19247 89
imp 18905 104
imp 19248 19249
all 19250
all 19251
= 902 329
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
imp 327 19257
imp 19258 89
= 902 341
imp 19260 89
all 19261
imp 19262 89
imp 19263 89
imp 340 19264
imp 19265 89
imp 19266 104
imp 19259 19267
all 19268
all 19269
all 19270
spec 354 112 3721
spec 19271 17 19272
spec 19252 494 19273
spec 19236 457 19274
spec 19208 1 19275
* 1222 240
s 19277
= 1023 19278
imp 19279 89
all 19280
imp 19281 89
* 1 19278
+ 19283 494
= 457 19284
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
imp 19282 19289
imp 19290 89
= 6004 1222
imp 19292 89
all 19293
imp 19294 89
= 6073 1187
imp 19296 89
all 19297
imp 19298 89
* 1187 457
s 19300
= 7 19301
imp 19302 89
all 19303
imp 19304 89
* 1 19301
+ 19306 5
= 494 19307
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 19305 19312
imp 19313 89
imp 19314 19205
imp 19299 19315
spec 18875 494 3721
spec 19316 457 19317
spec 92 1022 3721
mp 19295 19318 19319
mp 19291 19320 3721
mp 19180 19276 19321
= 169 729
imp 19323 89
all 19324
imp 19325 89
* 1 729
+ 19327 17
= 240 19328
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 19326 19333
imp 19334 89
subst 19335 5 494 3721 3721
mp 19168 19322 19336
subst 19155 457 1 19337 3721
subst 19139 494 5 19140 19338
mp 5951 3721 19339
intro 19340
mp 18817 19120 19341
intro 19342
dne 19343
intro 19344
intro 19345
gen 19346
gen 19347
mp 7681 3721 19348
mp 18594 19349 3721
intro 19350
mp 18597 18815 19351
intro 19352
mp 18600 18758 19353
intro 19354
mp 18756 18757 19355
intro 19356
intro 19357
mp 18623 3721 3721
intro 19359
intro 19360
mp 18625 3721 19361
intro 19362
dne 19363
mp 18623 19358 19364
intro 19365
mp 18594 3721 3721
intro 19367
intro 19368
mp 18625 3721 19369
intro 19370
dne 19371
mp 18594 19366 19372
intro 19373
mp 18626 19374 3721
mp 18722 3721 19375
intro 19376
gen 19377
mp 18628 3721 19378
intro 19379
dne 19380
mp 18696 3721 19381
intro 19382
gen 19383
mp 18631 18670 19384
intro 19385
dne 19386
intro 19387
mp 891 3721 3721
intro 19389
intro 19390
mp 1840 3721 19391
intro 19392
dne 19393
mp 891 19388 19394
intro 19395
mp 1839 3721 3721
intro 19397
intro 19398
mp 1840 3721 19399
intro 19400
dne 19401
mp 1839 19396 19402
intro 19403
mp 1841 3721 3721
intro 19405
intro 19406
mp 1843 3721 19407
intro 19408
dne 19409
mp 1841 19404 19410
intro 19411
mp 1843 3721 8607
intro 19413
dne 19414
mp 372 19412 19415
intro 19416
mp 1844 19417 3721
mp 18606 3721 19418
intro 19419
gen 19420
mp 1846 3721 19421
intro 19422
dne 19423
mp 7674 3721 19424
intro 19425
gen 19426
mp 1849 3721 19427
intro 19428
dne 19429
intro 19430
gen 19431
gen 19432
gen 19433
mp 1884 18580 19434
intro 19435
= 51 365
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 363 19441
imp 19442 89
= 51 300
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
imp 298 19448
imp 19449 89
s 8807
+ 19451 1
= 19452 382
imp 19453 89
all 19454
imp 19455 89
+ 387 8807
= 51 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19456 19462
imp 19463 89
imp 19450 19464
imp 376 19465
all 19466
all 19467
imp 19443 89
imp 19468 19469
imp 19470 89
imp 19471 89
imp 19443 19472
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
spec 1817 51 3721
* 51 51
s 19479
= 357 19480
imp 19481 89
all 19482
imp 19483 89
* 1 19480
+ 19485 51
= 51 19486
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
imp 19484 19491
imp 19492 89
* 168 51
s 19494
= 7 19495
imp 19496 89
all 19497
imp 19498 89
* 1 19495
+ 19500 5
= 51 19501
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
imp 19499 19506
imp 19507 89
s 2711
+ 19509 1
* 380 51
s 19511
= 19510 19512
imp 19513 89
all 19514
imp 19515 89
* 1 19512
+ 19517 2711
= 51 19518
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 19516 19523
imp 19524 89
imp 19508 19525
imp 376 19526
all 19527
all 19528
imp 19493 89
imp 19529 19530
imp 19531 89
imp 19532 89
imp 19493 19533
imp 19534 89
spec 19475 51 3721
+ 356 0
= 19537 19480
spec 19482 0 3721
= 19537 1
+ 51 51
= 1 19480
= 19480 1
= 1 19541
= 19541 1
+ 51 0
s 19546
= 19547 193
refl 19547
law 19549
subst 19548 19546 51 14992 19550
addS 51 0
law 19552
subst 19545 19547 356 19551 19553
refl 19541
law 19555
subst 19544 19541 356 19554 19556
= 19480 193
spec 56 51 3721
refl 19480
law 19560
subst 19558 19479 51 19559 19561
subst 19543 356 19541 19557 19562
subst 19542 19480 19541 19563 19561
+ 19541 0
add0 19541
law 19566
= 19537 13615
refl 19537
law 19569
subst 19568 356 19541 19557 19570
subst 19540 19565 19541 19567 19571
subst 19540 19541 19480 19564 19572
mp 19538 19539 19573
intro 19574
mp 19484 3721 19575
* 0 19480
+ 19577 51
= 51 19578
spec 19488 0 3721
= 1 19578
= 19578 1
+ 0 51
spec 3 51 3721
+ 1 51
= 19578 19585
= 19577 1
* 0 19541
spec 49 19541 3721
= 19577 48
refl 19577
law 19591
subst 19590 19480 19541 19563 19592
subst 19587 19588 0 19589 19593
refl 19578
law 19595
subst 19586 19577 0 19594 19596
subst 19582 19583 51 19584 19597
subst 19581 19578 51 19598 19596
mp 19579 19580 19599
intro 19600
mp 19490 19576 19601
intro 19602
mp 19493 3721 19603
= 2 17
imp 19605 89
all 19606
imp 19607 89
= 400 0
imp 19609 89
all 19610
imp 19611 89
imp 97 8362
imp 19612 19613
spec 8375 0 8376
spec 19614 5 19615
mp 376 19616 3721
spec 97 5 3721
mp 19608 19617 19618
mp 15115 18457 19619
intro 19620
dne 19621
intro 19622
intro 19623
gen 19624
gen 19625
mp 19529 3721 19626
mp 19493 19627 19603
intro 19628
mp 19532 19604 19629
intro 19630
mp 19535 19536 19631
intro 19632
mp 19477 19478 19633
intro 19634
gen 19635
mp 1820 19436 19636
intro 19637
= 5 51
= 17 51
= 239 8256
imp 19641 89
all 19642
imp 19643 89
+ 8261 127
= 112 19645
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
imp 19644 19650
imp 19651 89
imp 18807 5237
imp 19652 19653
= 169 18759
imp 19655 89
all 19656
imp 19657 89
+ 18764 17
= 127 19659
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 19658 19664
imp 19665 89
= 7 18759
imp 19667 89
all 19668
imp 19669 89
+ 18764 5
= 127 19671
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
imp 19670 19676
imp 19677 89
imp 19678 104
imp 19666 19679
all 19680
= 457 329
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
imp 327 19686
imp 19687 89
= 457 341
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 340 19693
imp 19694 89
imp 19695 104
imp 19688 19696
all 19697
all 19698
all 19699
spec 354 5 3721
spec 19700 1 19701
spec 352 0 19702
spec 19681 17 19703
spec 19654 51 19704
mp 412 19705 3721
mp 372 19706 3721
intro 19707
mp 412 3721 3721
intro 19709
intro 19710
mp 1776 3721 19711
intro 19712
dne 19713
mp 412 19708 19714
intro 19715
mp 1775 3721 3721
intro 19717
intro 19718
mp 1776 3721 19719
intro 19720
dne 19721
mp 1775 19716 19722
intro 19723
mp 1777 3721 3721
intro 19725
intro 19726
mp 1779 3721 19727
intro 19728
dne 19729
mp 1777 19724 19730
intro 19731
mp 1779 3721 8607
intro 19733
dne 19734
mp 372 19732 19735
intro 19736
mp 1780 19737 3721
mp 19640 3721 19738
intro 19739
gen 19740
mp 1782 3721 19741
intro 19742
dne 19743
mp 19639 3721 19744
intro 19745
gen 19746
mp 1785 3721 19747
intro 19748
dne 19749
intro 19750
gen 19751
gen 19752
mp 1789 19638 19753
intro 19754
imp 376 1615
= 1617 240
imp 1917 1685
imp 19758 89
imp 19759 89
imp 19757 19760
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
imp 19608 19774
imp 19775 89
imp 19756 19776
imp 19777 89
imp 19612 191
= 2 112
imp 19780 89
all 19781
imp 19782 89
= 1617 457
imp 1214 1720
imp 19785 89
imp 19786 89
imp 19784 19787
imp 19788 89
imp 19789 89
all 19790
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
imp 19783 19801
imp 19802 89
imp 19779 19803
imp 19804 89
= 5 55
imp 19805 19806
imp 584 19807
imp 5842 19808
imp 5914 1460
imp 19810 89
imp 19811 89
imp 1676 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 1741 1590
imp 1676 19821
imp 19820 19822
all 19823
= 1023 0
imp 19825 89
all 19826
imp 19827 89
imp 19828 191
= 2 494
imp 19830 89
all 19831
imp 19832 89
= 1617 1036
imp 1075 1720
imp 19835 89
imp 19836 89
imp 19834 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
all 19849
imp 19850 89
imp 19833 19851
imp 19852 89
imp 19829 19853
imp 19854 89
imp 19855 1460
imp 19856 89
imp 19857 89
imp 1676 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 5831 1590
imp 1676 19867
imp 19866 19868
all 19869
all 19870
imp 15309 191
imp 6038 1437
imp 19873 89
imp 19874 89
imp 15315 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
imp 15314 19889
imp 19890 89
imp 19872 19891
imp 19892 89
imp 19893 1460
imp 19894 89
imp 19895 89
imp 1249 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 14247 191
imp 2754 1568
imp 19906 89
imp 19907 89
imp 14253 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 14252 19922
imp 19923 89
imp 19905 19924
imp 19925 89
imp 19926 1590
imp 1495 19927
imp 19904 19928
all 19929
all 19930
all 19931
spec 1597 5 3721
spec 19932 0 19933
spec 19871 1 19934
spec 19824 51 19935
spec 19809 51 19936
mp 1753 19937 3721
mp 584 19938 3721
spec 1706 5 3721
mp 19778 19939 19940
subst 104 19479 51 19559 19941
intro 19942
gen 19943
gen 19944
mp 1756 19755 19945
intro 19946
* 55 51
= 19948 1
+ 0 5
= 19950 5
+ 0 17
= 19952 17
= 19948 5
imp 19612 1615
imp 1214 1685
imp 19956 89
imp 19957 89
imp 19784 19958
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 19783 19972
imp 19973 89
imp 19955 19974
imp 19975 89
imp 19954 19976
imp 528 19977
imp 584 19978
imp 563 19979
imp 19953 19980
= 1617 112
imp 1711 1615
imp 1348 1685
imp 19984 89
imp 19985 89
imp 1717 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 19997 89
all 19998
imp 19999 89
imp 1716 20000
imp 20001 89
imp 19983 20002
imp 20003 89
imp 1678 20004
imp 1146 20005
imp 1676 20006
imp 13739 20007
imp 19982 20008
all 20009
+ 0 127
= 20011 127
imp 5804 1615
imp 1541 1685
imp 20014 89
imp 20015 89
imp 5810 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 5809 20030
imp 20031 89
imp 20013 20032
imp 20033 89
imp 1678 20034
imp 8687 20035
imp 1676 20036
imp 1652 20037
imp 20012 20038
all 20039
all 20040
imp 5887 1615
imp 2754 1685
imp 20043 89
imp 20044 89
imp 5893 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
all 20057
imp 20058 89
imp 5892 20059
imp 20060 89
imp 20042 20061
imp 20062 89
imp 1678 20063
imp 1146 20064
imp 1676 20065
imp 1917 20066
imp 19757 20067
all 20068
all 20069
all 20070
imp 19828 1028
imp 1676 1152
imp 20073 89
imp 20074 89
imp 1075 20075
imp 20076 89
imp 20077 89
imp 19834 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
all 20090
imp 20091 89
imp 19833 20092
imp 20093 89
imp 20072 20094
imp 20095 89
imp 1251 20096
imp 1146 20097
imp 1676 20098
imp 1214 20099
imp 19784 20100
all 20101
all 20102
all 20103
all 20104
spec 15346 0 15347
spec 20105 51 20106
spec 20071 5 20107
spec 20041 1 20108
spec 20010 51 20109
spec 19981 1 20110
spec 3 5 3721
mp 19951 20111 20112
mp 984 20113 3721
mp 584 20114 3721
mp 984 20115 3721
* 358 51
= 20117 1
= 20117 52
refl 19948
law 20120
subst 20119 55 1 17840 20121
subst 20118 52 1 9806 20122
mp 19949 20116 20123
mp 19778 3721 20124
intro 20125
gen 20126
mp 1016 13650 20127
intro 20128
dne 20129
gen 20130
mp 1707 19947 20131
intro 20132
spec 181 457 3721
= 6004 5
imp 20135 89
all 20136
imp 20137 89
imp 3002 20138
imp 6008 20139
imp 108 9675
imp 8766 20141
all 20142
spec 125 458 3721
spec 20143 240 20144
spec 20140 457 20145
mp 1027 20146 3721
spec 1032 112 3721
mp 1178 20148 3721
intro 20149
mp 1034 20147 20150
mp 15266 20134 20151
intro 20152
dne 20153
intro 20154
mp 1029 3721 20155
+ 902 457
= 20157 935
imp 4973 5019
imp 20159 89
imp 20160 89
imp 2778 20161
imp 20162 89
imp 20163 89
imp 2754 20164
imp 20165 89
imp 20166 89
imp 20158 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
spec 1170 112 3721
+ 494 240
= 20180 902
= 1023 1516
imp 20182 89
all 20183
imp 20184 89
+ 1521 494
= 17 20186
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
imp 20185 20191
imp 20192 89
imp 20193 89
imp 1513 20194
imp 20195 89
imp 20196 89
imp 372 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
imp 20202 89
all 20203
imp 20204 89
imp 16293 89
imp 11151 20206
imp 20207 89
imp 20208 89
imp 1565 20209
imp 20210 89
imp 20211 89
imp 20205 20212
imp 20213 89
imp 20214 89
imp 20181 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
spec 20176 17 3721
imp 16260 89
imp 8687 20225
imp 20226 89
imp 20227 89
imp 1214 20228
imp 20229 89
imp 20230 89
imp 8882 20231
imp 20232 89
imp 20233 89
imp 9203 20234
imp 20235 89
imp 20236 89
all 20237
imp 20238 89
spec 20221 5 3721
spec 20237 1 3721
mp 1178 3721 3721
mp 1214 3721 3721
mp 1146 3721 3721
mp 1251 20244 3721
intro 20245
mp 1271 5158 20246
intro 20247
mp 1274 20243 20248
intro 20249
mp 1277 20242 20250
intro 20251
mp 1280 20241 20252
intro 20253
mp 20239 20240 20254
intro 20255
mp 20223 20224 20256
intro 20257
mp 20178 20179 20258
intro 20259
intro 20260
mp 1173 20156 20261
intro 20262
intro 20263
intro 20264
intro 20265
intro 20266
intro 20267
gen 20268
gen 20269
gen 20270
gen 20271
gen 20272
gen 20273
gen 20274
mp 1610 20133 20275
intro 20276
imp 1027 2378
imp 1112 2385
imp 20279 89
imp 20280 89
imp 1075 20281
imp 20282 89
imp 20283 89
imp 1037 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
imp 1034 20298
imp 20299 89
imp 20278 20300
imp 20301 89
imp 6059 104
imp 8836 20303
imp 6214 1306
imp 6107 3936
imp 20306 89
imp 20307 89
imp 6220 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 6219 20322
imp 20323 89
imp 20305 20324
imp 20325 89
imp 6244 104
imp 20326 20327
all 20328
imp 7114 1306
imp 6447 1381
imp 20331 89
imp 20332 89
imp 7120 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 7119 20347
imp 20348 89
imp 20330 20349
imp 20350 89
imp 7141 104
imp 20351 20352
all 20353
all 20354
spec 1432 457 3721
spec 20355 240 20356
spec 20329 1 20357
spec 20304 17 20358
mp 1458 20359 3721
mp 20302 20360 3721
subst 5014 1 17 20361 5126
subst 5013 17 1 20362 5129
subst 4924 112 5 5011 20363
subst 4922 59 657 20364 3721
intro 20365
mp 1461 3721 5136
intro 20367
dne 20368
mp 1459 20366 20369
intro 20370
mp 1458 3721 3721
intro 20372
intro 20373
mp 1461 3721 20374
intro 20375
dne 20376
mp 1458 20371 20377
intro 20378
mp 1462 3721 3721
intro 20380
intro 20381
mp 1464 3721 20382
intro 20383
dne 20384
mp 1462 20379 20385
intro 20386
mp 1464 3721 5160
intro 20388
dne 20389
mp 1249 20387 20390
intro 20391
mp 1465 20392 3721
mp 4921 3721 20393
intro 20394
gen 20395
mp 1467 3721 20396
intro 20397
dne 20398
mp 4920 3721 20399
intro 20400
gen 20401
mp 1470 3721 20402
intro 20403
dne 20404
intro 20405
intro 20406
intro 20407
gen 20408
gen 20409
gen 20410
gen 20411
gen 20412
mp 1598 20277 20413
intro 20414
= 127 112
= 240 127
= 457 240
* 457 193
* 240 193
= 20419 20420
* 494 193
= 20422 20419
= 494 457
imp 20423 20424
* 902 193
= 20426 221
= 902 5
imp 20427 20428
all 20429
spec 229 457 3721
spec 20430 240 20431
spec 20425 1 20432
= 7418 9839
* 494 657
= 20435 1
* 240 69
* 69 240
* 657 457
= 20439 1
* 457 657
= 1 20441
= 20441 1
= 20441 9839
refl 20437
law 20445
subst 20444 69 6175 9125 20446
subst 20443 11255 11241 11421 20447
subst 20442 20437 11241 20448 20446
= 20439 7978
refl 20438
law 20451
subst 20450 69 6175 9125 20452
subst 20440 11509 11241 11555 20453
subst 20440 11241 20437 20449 20454
= 1 20439
* 601 457
= 20457 127
imp 11151 20458
imp 12534 20459
imp 12727 20460
imp 12703 20461
imp 16290 20462
= 5017 240
imp 4973 20464
imp 1112 20465
imp 12785 20466
imp 12761 20467
imp 16324 20468
all 20469
imp 3028 12112
imp 6038 20471
imp 12819 20472
imp 16358 20473
all 20474
all 20475
imp 8905 12124
imp 8937 12197
imp 20478 89
imp 20479 89
imp 7011 20480
imp 20481 89
imp 20482 89
imp 8913 20483
imp 20484 89
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
imp 8911 20497
imp 20498 89
imp 20477 20499
imp 20500 89
imp 3933 12222
imp 6107 20502
imp 6220 20503
imp 20501 20504
all 20505
all 20506
all 20507
spec 12934 240 13011
spec 20508 127 20509
spec 20476 112 20510
spec 20470 17 20511
spec 20463 5 20512
mp 16256 20513 3721
mp 12652 20514 3721
mp 12534 20515 3721
mp 1348 20516 3721
mp 1941 20517 3721
subst 20456 20438 112 20518 20452
subst 7415 20438 20437 20455 20519
subst 13145 112 20437 20520 13021
= 1 11229
subst 20522 11226 13026 13152 13150
= 20435 7418
* 457 69
refl 20525
law 20526
subst 20524 69 6175 9125 20527
subst 20436 13189 13026 13321 20528
subst 20436 13026 11226 20523 20529
subst 20436 11226 20437 20521 20530
subst 20434 69 193 3721 20531
mp 20421 20433 20532
mp 20418 3721 20533
intro 20534
gen 20535
mp 11163 11198 20536
intro 20537
dne 20538
mp 20417 3721 20539
intro 20540
gen 20541
mp 4221 4222 20542
intro 20543
dne 20544
mp 20416 3721 20545
intro 20546
gen 20547
mp 11153 11154 20548
intro 20549
dne 20550
mp 8069 3721 20551
intro 20552
gen 20553
mp 11153 11154 20554
intro 20555
dne 20556
mp 37 3721 20557
intro 20558
gen 20559
mp 1310 11139 20560
intro 20561
dne 20562
mp 104 3721 20563
intro 20564
spec 13417 1 13453
mp 1305 20566 3721
mp 1427 20567 3721
subst 5014 1 0 20568 5126
subst 4974 0 1 20569 13456
mp 104 3721 20570
intro 20571
mp 11130 20565 20572
intro 20573
dne 20574
intro 20575
intro 20576
gen 20577
gen 20578
gen 20579
gen 20580
mp 1433 20415 20581
intro 20582
mp 1268 3721 3721
intro 20584
intro 20585
mp 1295 3721 20586
intro 20587
dne 20588
mp 1267 20589 3721
intro 20590
intro 20591
gen 20592
gen 20593
gen 20594
mp 1301 20583 20595
intro 20596
mp 1173 3721 3721
intro 20598
intro 20599
mp 1175 3721 20600
intro 20601
dne 20602
mp 1034 20603 20150
= 20438 112
= 20439 127
* 4923 494
= 20607 240
* 8809 902
= 20609 457
* 17551 935
= 20611 1
= 1 494
= 6073 1050
imp 20614 89
all 20615
imp 20616 89
+ 1055 935
= 17 20618
imp 20619 89
all 20620
imp 20621 89
imp 20622 89
imp 20617 20623
imp 20624 89
imp 20625 89
imp 1045 20626
imp 20627 89
imp 20628 89
imp 372 20629
imp 20630 89
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
= 6411 3908
imp 20638 89
all 20639
imp 20640 89
+ 3913 1036
= 17 20642
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
imp 20641 20647
imp 20648 89
imp 20649 89
imp 3905 20650
imp 20651 89
imp 20652 89
imp 372 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
= 400 3908
imp 20662 89
all 20663
imp 20664 89
+ 3913 112
= 17 20666
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20665 20671
imp 20672 89
imp 20673 89
imp 3905 20674
imp 20675 89
imp 20676 89
imp 372 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 19206
imp 20661 20686
= 400 4536
imp 20688 89
all 20689
imp 20690 89
+ 4541 112
= 17 20692
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
imp 20691 20697
imp 20698 89
imp 20699 89
imp 4533 20700
imp 20701 89
imp 20702 89
imp 372 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 20711 104
imp 4561 20712
all 20713
spec 567 1036 3721
spec 20714 457 20715
spec 20687 17 20716
mp 20637 20717 3721
mp 1075 20718 3721
refl 457
law 20720
subst 20613 457 17 20719 20721
* 7958 935
= 20723 112
= 1 457
= 6004 1087
imp 20726 89
all 20727
imp 20728 89
+ 1092 902
= 17 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20729 20735
imp 20736 89
imp 20737 89
imp 1083 20738
imp 20739 89
imp 20740 89
imp 372 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
all 20747
imp 20748 89
= 400 1050
imp 20750 89
all 20751
imp 20752 89
+ 1055 112
= 17 20754
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
imp 20753 20759
imp 20760 89
imp 20761 89
imp 1045 20762
imp 20763 89
imp 20764 89
imp 372 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 20773 8796
imp 20637 20774
imp 20685 104
imp 3933 20776
all 20777
spec 567 935 3721
spec 20778 240 20779
spec 20775 5 20780
mp 20749 20781 3721
mp 1112 20782 3721
refl 240
law 20784
subst 20725 240 5 20783 20785
* 70 935
= 20787 112
= 1023 1323
imp 20789 89
all 20790
imp 20791 89
+ 1328 494
= 17 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20792 20798
imp 20799 89
imp 20800 89
imp 1320 20801
imp 20802 89
imp 20803 89
imp 372 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
= 6004 1516
imp 20813 89
all 20814
imp 20815 89
+ 1521 902
= 17 20817
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 20816 20822
imp 20823 89
imp 20824 89
imp 1513 20825
imp 20826 89
imp 20827 89
imp 372 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 12614 4922
imp 20836 20837
imp 12558 104
imp 1112 20839
all 20840
spec 567 494 3721
spec 20841 127 20842
spec 20838 1 20843
mp 20812 20844 3721
= 239 10103
imp 20846 89
all 20847
imp 20848 89
+ 10108 127
= 17 20850
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
imp 20849 20855
imp 20856 89
imp 20857 89
imp 10102 20858
imp 20859 89
imp 20860 89
imp 372 20861
imp 20862 89
imp 20863 89
all 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
+ 935 494
= 1035 20870
= 4124 11473
= 127 902
imp 20872 20873
= 12502 13
= 240 5
imp 20875 20876
all 20877
spec 46 112 3721
spec 20878 494 20879
spec 20874 935 20880
= 4438 1
+ 1036 902
= 1 20883
refl 20870
law 20885
subst 20884 20870 1036 3721 20886
subst 20882 1036 20870 20887 3721
mp 20871 20881 20888
subst 20869 112 494 20889 3721
mp 5000 20845 20890
subst 10224 127 1 20891 10250
subst 20788 1 127 20892 3721
subst 20724 5 240 20786 20893
subst 20612 17 457 20722 20894
intro 20895
mp 1148 3721 3721
intro 20897
intro 20898
mp 1150 3721 20899
intro 20900
dne 20901
mp 1148 20896 20902
intro 20903
intro 20244
intro 20905
mp 1150 3721 20906
intro 20907
dne 20908
mp 1146 20904 20909
intro 20910
mp 1151 3721 3721
intro 20912
intro 20913
mp 1153 3721 20914
intro 20915
dne 20916
mp 1151 20911 20917
intro 20918
mp 1112 3721 3721
intro 20920
intro 20921
mp 1153 3721 20922
intro 20923
dne 20924
mp 1112 20919 20925
intro 20926
mp 1154 3721 3721
intro 20928
intro 20929
mp 1156 3721 20930
intro 20931
dne 20932
mp 1154 20927 20933
intro 20934
mp 1075 3721 3721
intro 20936
intro 20937
mp 1156 3721 20938
intro 20939
dne 20940
mp 1075 20935 20941
intro 20942
mp 1157 3721 3721
intro 20944
intro 20945
mp 1159 3721 20946
intro 20947
dne 20948
mp 1157 20943 20949
intro 20950
mp 1037 3721 3721
intro 20952
intro 20953
mp 1159 3721 20954
intro 20955
dne 20956
mp 1037 20951 20957
intro 20958
mp 1160 20959 3721
mp 20610 3721 20960
intro 20961
gen 20962
mp 1162 3721 20963
intro 20964
dne 20965
mp 20608 3721 20966
intro 20967
gen 20968
mp 1165 3721 20969
intro 20970
dne 20971
mp 20606 3721 20972
intro 20973
gen 20974
mp 1168 3721 20975
intro 20976
dne 20977
mp 20605 3721 20978
intro 20979
gen 20980
mp 1171 20604 20981
intro 20982
dne 20983
intro 20984
intro 20985
intro 20986
intro 20987
intro 20988
gen 20989
gen 20990
gen 20991
gen 20992
gen 20993
gen 20994
gen 20995
mp 1263 20597 20996
intro 20997
imp 493 592
all 20999
imp 1020 21000
all 21001
imp 424 592
all 21003
ind 1020
spec 426 1 3721
mp 424 21006 3721
subst 5014 1 51 21007 5126
spec 432 0 3721
subst 592 51 1 21008 21009
intro 21010
gen 21011
mp 21004 21005 21012
imp 2680 396
all 21014
all 21015
imp 21016 2699
imp 21017 89
imp 21018 89
imp 372 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
= 5 266
imp 21028 89
imp 1146 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21027 21034
spec 538 5 3721
spec 21035 1 21036
mp 493 21037 3721
subst 4925 5 529 3721 5010
= 428 261
imp 21040 89
all 21041
imp 21042 89
= 428 238
imp 21044 89
all 21045
imp 21046 89
= 428 246
imp 21048 89
all 21049
imp 21050 89
imp 592 21051
imp 21047 21052
spec 599 168 3721
spec 21053 1 21054
spec 432 17 3721
mp 21043 21055 21056
imp 1146 592
spec 21058 1 3721
mp 528 21059 3721
mp 592 21057 21060
subst 592 529 5 21039 21061
intro 21062
mp 530 3721 3721
intro 21064
intro 21065
mp 532 3721 21066
intro 21067
dne 21068
mp 530 21063 21069
intro 21070
mp 528 3721 3721
intro 21072
intro 21073
mp 532 3721 21074
intro 21075
dne 21076
mp 528 21071 21077
intro 21078
mp 533 21079 3721
mp 588 3721 21080
intro 21081
gen 21082
mp 535 21038 21083
intro 21084
dne 21085
intro 21086
gen 21087
intro 21088
gen 21089
mp 21002 21013 21090
mp 1021 20998 21091
intro 21092
imp 493 89
all 21094
imp 21095 89
imp 1017 21096
all 21097
imp 424 89
all 21099
imp 21100 89
ind 1017
spec 21099 51 3721
mp 584 21103 3721
intro 21104
mp 21101 21102 21105
imp 21027 89
all 21107
imp 21108 89
spec 21107 58 3721
s 10433
+ 21111 1
= 21112 2685
imp 21113 89
all 21114
imp 21115 89
+ 2690 10433
= 17 21117
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
imp 21116 21122
imp 21123 89
imp 21124 89
imp 21016 21125
imp 21126 89
imp 21127 89
imp 372 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 528 21136
spec 1013 5 3721
spec 21137 1 21138
mp 984 21139 3721
mp 1011 21110 21140
intro 21141
mp 21109 3721 21142
intro 21143
gen 21144
mp 1016 3721 21145
intro 21146
dne 21147
intro 21148
gen 21149
mp 21098 21106 21150
mp 1018 21093 21151
intro 21152
* 241 127
s 21154
+ 21155 1
= 21156 2685
imp 21157 89
all 21158
imp 21159 89
+ 2690 21154
= 17 21161
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
imp 21160 21166
imp 21167 89
imp 21168 89
imp 21016 21169
imp 21170 89
imp 21171 89
imp 372 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 7678 396
all 21181
all 21182
* 458 240
s 21184
+ 21185 1
= 21186 7684
imp 21187 89
all 21188
imp 21189 89
+ 7689 21184
= 17 21191
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
imp 21190 21196
imp 21197 89
imp 21198 89
imp 21183 21199
imp 21200 89
imp 21201 89
imp 372 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 21198 18624
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
* 261 17
spec 18644 21218 18669
* 1022 457
s 21220
+ 21221 1
= 21222 5699
imp 21223 89
all 21224
imp 21225 89
+ 5704 21220
= 17 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 21226 21232
imp 21233 89
imp 21234 89
imp 5696 21235
imp 21236 89
imp 21237 89
imp 372 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
* 1222 494
s 21247
+ 21248 1
= 21249 7435
imp 21250 89
all 21251
imp 21252 89
+ 7440 21247
= 17 21254
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
imp 21253 21259
imp 21260 89
imp 21261 89
imp 14480 21262
imp 21263 89
imp 21264 89
imp 372 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
= 240 388
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
imp 386 21278
imp 21279 89
imp 8192 21280
imp 5693 21281
all 21282
all 21283
= 112 21227
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
imp 21226 21289
imp 21290 89
imp 21291 89
imp 21284 21292
imp 21293 89
imp 21294 89
imp 18729 21295
imp 21296 89
imp 21297 89
all 21298
imp 21299 89
spec 21271 5 3721
spec 21298 1 3721
= 379 18819
imp 21303 89
all 21304
imp 21305 89
+ 18824 377
= 457 21307
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
imp 21306 21312
imp 21313 89
spec 18872 58 18876
mp 18836 21315 18885
+ 10103 1
= 21317 18842
imp 21318 89
all 21319
imp 21320 89
+ 18847 2369
= 494 21322
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 21321 21327
imp 21328 89
imp 18905 21329
imp 18890 21330
= 379 18921
imp 21332 89
all 21333
imp 21334 89
+ 18926 377
= 902 21336
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
imp 21335 21341
imp 21342 89
imp 911 21343
imp 1218 21344
all 21345
spec 21346 5 3721
spec 21331 1 21347
mp 1116 21348 3721
mp 18619 21349 19099
mp 21314 21316 21350
intro 21351
mp 1116 21352 19117
mp 395 3721 21353
intro 21354
* 6 17
s 21356
+ 21357 1
= 21358 19126
imp 21359 89
all 21360
imp 21361 89
+ 19131 21356
= 240 21363
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
imp 21362 21368
imp 21369 89
+ 1189 1
= 21371 19142
imp 21372 89
all 21373
imp 21374 89
+ 19147 1188
= 240 21376
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
imp 21375 21381
imp 21382 89
subst 21383 457 1 19337 3721
subst 21370 494 5 19140 21384
mp 395 3721 21385
intro 21386
mp 18817 21355 21387
intro 21388
dne 21389
intro 21390
intro 21391
gen 21392
gen 21393
mp 21183 3721 21394
mp 21198 21395 3721
intro 21396
mp 21201 18815 21397
intro 21398
mp 21204 21302 21399
intro 21400
mp 21300 21301 21401
intro 21402
intro 21403
mp 21211 3721 19361
intro 21405
dne 21406
mp 18623 21404 21407
intro 21408
mp 21198 3721 3721
intro 21410
intro 21411
mp 21211 3721 21412
intro 21413
dne 21414
mp 21198 21409 21415
intro 21416
mp 21212 21417 3721
mp 21273 3721 21418
intro 21419
gen 21420
mp 21214 3721 21421
intro 21422
dne 21423
mp 21246 3721 21424
intro 21425
gen 21426
mp 21217 21219 21427
intro 21428
dne 21429
intro 21430
mp 974 3721 19391
intro 21432
dne 21433
mp 891 21431 21434
intro 21435
mp 972 3721 3721
intro 21437
intro 21438
mp 974 3721 21439
intro 21440
dne 21441
mp 972 21436 21442
intro 21443
mp 975 3721 3721
intro 21445
intro 21446
mp 977 3721 21447
intro 21448
dne 21449
mp 975 21444 21450
intro 21451
mp 977 3721 8607
intro 21453
dne 21454
mp 372 21452 21455
intro 21456
mp 978 21457 3721
mp 21210 3721 21458
intro 21459
gen 21460
mp 980 3721 21461
intro 21462
dne 21463
mp 21180 3721 21464
intro 21465
gen 21466
mp 983 3721 21467
intro 21468
dne 21469
intro 21470
gen 21471
gen 21472
mp 1014 21153 21473
intro 21474
* 261 494
s 21476
= 7 21477
imp 21478 89
all 21479
imp 21480 89
* 1 21477
+ 21482 5
= 902 21483
imp 21484 89
all 21485
imp 21486 89
imp 21487 89
imp 21481 21488
imp 21489 89
imp 21490 89
all 21491
imp 944 89
all 21493
imp 21494 89
= 1036 300
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
imp 298 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
all 21505
spec 455 457 3721
spec 21506 240 21507
spec 21495 5 21508
= 169 21477
imp 21510 89
all 21511
imp 21512 89
+ 21482 17
= 902 21514
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 21513 21519
imp 21520 89
* 238 902
s 21522
= 7 21523
imp 21524 89
all 21525
imp 21526 89
* 1 21523
+ 21528 5
= 935 21529
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
imp 21527 21534
imp 21535 89
* 238 457
s 21537
= 169 21538
imp 21539 89
all 21540
imp 21541 89
* 1 21538
+ 21543 17
= 494 21544
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 21542 21549
imp 21550 89
= 7 21538
imp 21552 89
all 21553
imp 21554 89
+ 21543 5
= 494 21556
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
imp 21555 21561
imp 21562 89
imp 21563 104
imp 21551 21564
* 241 494
s 21566
= 169 21567
imp 21568 89
all 21569
imp 21570 89
* 1 21567
+ 21572 17
= 902 21573
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
imp 21571 21578
imp 21579 89
= 7 21567
imp 21581 89
all 21582
imp 21583 89
+ 21572 5
= 902 21585
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
imp 21584 21590
imp 21591 89
imp 21592 104
imp 21580 21593
all 21594
* 261 902
s 21596
= 169 21597
imp 21598 89
all 21599
imp 21600 89
* 1 21597
+ 21602 17
= 935 21603
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
imp 21601 21608
imp 21609 89
= 7 21597
imp 21611 89
all 21612
imp 21613 89
+ 21602 5
= 935 21615
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
imp 21614 21620
imp 21621 89
imp 21622 104
imp 21610 21623
all 21624
all 21625
= 1036 329
imp 21627 89
all 21628
imp 21629 89
imp 21630 89
imp 327 21631
imp 21632 89
= 1036 341
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
imp 340 21638
imp 21639 89
imp 21640 104
imp 21633 21641
all 21642
all 21643
all 21644
spec 354 240 3721
spec 21645 127 21646
spec 21626 17 21647
spec 21595 1 21648
spec 21565 5 21649
imp 21536 21563
imp 2010 21651
imp 895 18967
all 21653
spec 21654 17 3721
spec 21652 1 21655
mp 2189 21656 3721
mp 21490 21657 3721
mp 8312 21650 21658
mp 8495 21659 3721
subst 21536 1 5 21660 3721
mp 21521 3721 21661
intro 21662
gen 21663
mp 21492 21509 21664
intro 21665
dne 21666
intro 21667
intro 21668
intro 21669
gen 21670
gen 21671
gen 21672
gen 21673
gen 21674
gen 21675
gen 21676
mp 969 21475 21677
intro 21678
imp 672 631
imp 592 21680
all 21681
+ 240 17
+ 21683 1
= 21684 5
imp 21685 89
all 21686
imp 21687 89
imp 21688 89
imp 21682 21689
imp 21690 89
imp 21691 89
imp 592 21692
imp 21693 89
imp 21694 89
all 21695
+ 1312 1
= 21697 5
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
imp 634 21702
imp 21703 89
imp 21704 89
imp 592 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
spec 644 113 3721
spec 21710 5 21711
imp 944 307
imp 498 21713
all 21714
all 21715
imp 21716 89
imp 551 21717
imp 21718 89
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
all 21723
imp 21724 89
imp 911 863
imp 895 21726
all 21727
all 21728
imp 21729 89
all 21730
imp 5540 631
imp 592 21732
all 21733
imp 944 863
imp 498 21735
all 21736
all 21737
imp 21738 89
all 21739
imp 21740 89
imp 3154 21741
imp 21734 21742
imp 592 21743
imp 18966 863
imp 800 21745
all 21746
all 21747
imp 21748 89
all 21749
imp 21750 89
imp 3002 21751
imp 634 21752
imp 592 21753
all 21754
= 1179 808
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
imp 806 21760
imp 21761 89
imp 21762 863
imp 800 21763
all 21764
all 21765
imp 21766 89
all 21767
imp 21768 89
imp 3896 21769
imp 634 21770
imp 592 21771
all 21772
all 21773
spec 876 127 3721
spec 21774 112 21775
spec 21755 17 21776
spec 21744 1 21777
mp 592 21778 3721
mp 21682 21779 3721
= 2436 21683
imp 21781 89
all 21782
imp 21783 89
= 1030 1312
imp 21785 89
all 21786
imp 21787 89
imp 21701 3154
imp 21788 21789
spec 6203 9867 6204
spec 21790 1 21791
= 9867 9867
spec 21782 5 3721
refl 9867
law 21795
mp 21793 21794 21796
intro 21797
mp 21784 21792 21798
mp 21688 21799 3721
mp 3093 21780 21800
imp 18966 307
imp 1116 21802
all 21803
all 21804
imp 21805 89
imp 13727 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
= 239 21111
imp 21815 89
all 21816
imp 21817 89
* 1 21111
+ 21819 127
= 5 21820
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 21818 21825
imp 21826 89
= 127 18612
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
imp 18610 21832
imp 21833 89
= 112 18612
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
imp 18610 21839
imp 21840 89
imp 21834 21841
imp 498 21842
all 21843
all 21844
imp 21845 89
imp 21827 21846
imp 21847 89
imp 21848 89
all 21849
imp 5540 720
imp 592 21851
all 21852
imp 10240 786
imp 592 21854
all 21855
s 11156
= 169 21857
imp 21858 89
all 21859
imp 21860 89
* 1 21857
+ 21862 17
= 5 21863
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
imp 21861 21868
imp 21869 89
= 240 808
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
imp 806 21875
imp 21876 89
imp 21877 822
imp 1116 21878
all 21879
all 21880
imp 21881 89
imp 21870 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
imp 627 21887
imp 21856 21888
imp 782 21889
imp 627 676
imp 592 21891
all 21892
= 5 8488
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
imp 8487 21898
imp 21899 89
= 457 904
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
imp 901 21905
imp 21906 89
= 112 904
imp 21908 89
all 21909
imp 21910 89
imp 21911 89
imp 901 21912
imp 21913 89
imp 21907 21914
imp 800 21915
all 21916
all 21917
imp 21918 89
imp 21900 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
imp 672 21924
imp 21893 21925
imp 668 21926
all 21927
spec 838 1 3721
spec 837 5 21929
spec 21928 112 21930
spec 21890 17 21931
mp 588 21932 3721
mp 21853 21933 3721
= 21697 17
imp 21935 89
all 21936
imp 21937 89
= 113 1312
imp 21939 89
all 21940
imp 21941 89
= 128 10766
imp 21943 89
all 21944
imp 21945 89
+ 10766 1
= 21947 5
imp 21948 89
all 21949
imp 21950 89
imp 21951 848
imp 21946 21952
imp 108 3093
imp 4173 21954
all 21955
spec 125 17 3721
spec 21956 21683 21957
spec 21953 5 21958
+ 17 240
= 21960 21683
spec 21940 240 3721
spec 10994 240 10995
mp 21961 21962 21963
intro 21964
mp 21942 21959 21965
mp 21938 21966 3721
mp 117 21934 21967
= 2719 1627
imp 21969 89
all 21970
imp 21971 89
+ 1632 457
= 17 21973
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 21972 21978
imp 21979 89
imp 18989 307
imp 1622 21981
all 21982
all 21983
imp 21984 89
imp 21980 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
spec 21991 1 3721
imp 944 21841
imp 498 21995
all 21996
all 21997
imp 21998 89
imp 21827 21999
imp 22000 89
spec 21809 17 3721
mp 21827 3721 3721
= 240 18898
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 18896 22008
imp 22009 89
= 127 18898
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
imp 18896 22015
imp 22016 89
imp 22010 22017
imp 8358 22018
= 240 904
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 901 22024
imp 22025 89
imp 21907 22026
imp 1622 22027
all 22028
spec 22029 5 3721
spec 22019 1 22030
mp 498 22031 3721
* 261 935
s 22033
= 7 22034
imp 22035 89
all 22036
imp 22037 89
* 1 22034
+ 22039 5
= 1036 22040
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
imp 22038 22045
imp 22046 89
imp 22047 22010
imp 8358 22048
imp 18989 21907
imp 1622 22050
all 22051
spec 22052 5 3721
spec 22049 1 22053
mp 498 22054 3721
mp 944 22055 3721
mp 21834 22032 22056
intro 22057
intro 22058
gen 22059
gen 22060
mp 21998 22003 22061
intro 22062
mp 22001 22002 22063
intro 22064
mp 21811 21994 22065
intro 22066
intro 22067
mp 21845 3721 3721
intro 22069
intro 22070
mp 21847 3721 22071
intro 22072
dne 22073
mp 21845 22068 22074
intro 22075
intro 22003
intro 22077
mp 21847 3721 22078
intro 22079
dne 22080
mp 21827 22076 22081
intro 22082
mp 21848 22083 3721
mp 21993 3721 22084
intro 22085
gen 22086
mp 21850 21968 22087
intro 22088
dne 22089
mp 21814 3721 22090
intro 22091
gen 22092
mp 21731 21801 22093
intro 22094
dne 22095
intro 22096
mp 21688 3721 3721
intro 22098
intro 22099
mp 21690 3721 22100
intro 22101
dne 22102
mp 21688 22097 22103
intro 22104
mp 21682 3721 3721
intro 22106
intro 22107
mp 21690 3721 22108
intro 22109
dne 22110
mp 21682 22105 22111
intro 22112
mp 21691 3721 3721
intro 22114
intro 22115
mp 21693 3721 22116
intro 22117
dne 22118
mp 21691 22113 22119
intro 22120
mp 592 3721 3721
intro 22122
intro 22123
mp 21693 3721 22124
intro 22125
dne 22126
mp 592 22121 22127
intro 22128
mp 21694 22129 3721
mp 21725 3721 22130
intro 22131
gen 22132
mp 21696 21712 22133
intro 22134
dne 22135
gen 22136
gen 22137
gen 22138
gen 22139
mp 928 21679 22140
intro 22141
imp 911 21841
imp 5401 22143
all 22144
all 22145
imp 22146 89
all 22147
imp 22148 89
imp 627 22149
all 22150
spec 22150 5 3721
spec 92 5 3721
mp 15120 22152 22153
intro 22154
= 169 238
imp 22156 89
all 22157
imp 22158 89
imp 22159 22143
all 22160
all 22161
imp 22162 89
all 22163
imp 22164 89
imp 727 22165
imp 22150 22166
all 22167
imp 376 864
all 22169
all 22170
imp 22171 89
all 22172
imp 22173 89
imp 19608 22174
ind 22150
= 0 300
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
imp 298 22181
imp 22182 89
imp 18619 22183
imp 376 22184
all 22185
all 22186
spec 22172 0 3721
mp 22187 22188 19626
intro 22189
intro 22190
mp 22175 22176 22191
mp 627 3721 3721
= 169 241
imp 22194 89
all 22195
imp 22196 89
imp 944 822
imp 22197 22198
all 22199
all 22200
imp 22201 89
all 22202
imp 22203 89
imp 18905 89
all 22205
imp 911 89
all 22207
imp 22208 89
= 935 300
imp 22210 89
all 22211
imp 22212 89
imp 22213 89
imp 298 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
all 22219
spec 455 240 3721
spec 22220 127 22221
spec 22209 5 22222
imp 18966 21914
imp 462 22224
all 22225
all 22226
imp 22227 89
all 22228
imp 22229 89
* 238 240
s 22231
= 169 22232
imp 22233 89
all 22234
imp 22235 89
* 1 22232
+ 22237 17
= 5 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22236 22243
imp 22244 89
imp 22026 21914
imp 895 22246
all 22247
all 22248
imp 22249 89
imp 22245 22250
imp 22251 89
imp 22252 89
all 22253
= 428 240
imp 22255 89
all 22256
imp 22257 89
= 59 457
imp 22259 89
all 22260
imp 22261 89
imp 5540 22262
imp 592 22263
all 22264
* 241 457
s 22266
= 169 22267
imp 22268 89
all 22269
imp 22270 89
* 1 22267
+ 22272 17
= 5 22273
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
imp 22271 22278
imp 22279 89
= 457 937
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
imp 934 22285
imp 22286 89
= 112 937
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
imp 934 22292
imp 22293 89
imp 22287 22294
imp 498 22295
all 22296
all 22297
imp 22298 89
imp 22280 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
imp 5540 22304
imp 22265 22305
imp 22258 22306
= 428 457
imp 22308 89
all 22309
imp 22310 89
= 59 494
imp 22312 89
all 22313
imp 22314 89
imp 627 22315
imp 592 22316
all 22317
= 5 21514
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 21513 22323
imp 22324 89
= 494 18959
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
imp 18957 22330
imp 22331 89
= 112 18959
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
imp 18957 22337
imp 22338 89
imp 22332 22339
imp 800 22340
all 22341
all 22342
imp 22343 89
imp 22325 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
imp 10240 22349
imp 22318 22350
imp 22311 22351
all 22352
= 902 808
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
imp 806 22358
imp 22359 89
imp 22360 822
imp 800 22361
all 22362
all 22363
imp 22364 89
imp 796 22365
imp 22366 89
imp 22367 89
all 22368
imp 22369 89
imp 627 22370
imp 789 22371
imp 782 22372
all 22373
all 22374
spec 838 5 3721
spec 22375 112 22376
spec 22353 17 22377
spec 22307 1 22378
mp 668 22379 3721
imp 7227 22262
imp 592 22381
spec 22382 1 3721
mp 592 22383 3721
imp 3093 108
imp 4168 22385
spec 125 1 3721
spec 124 112 22387
spec 22386 240 22388
mp 672 22389 3721
mp 14252 22390 3721
mp 10240 22384 22391
intro 22392
intro 22393
gen 22394
mp 679 22380 22395
= 2998 127
imp 22397 89
all 22398
imp 22399 89
imp 3896 108
imp 6159 22401
spec 124 457 22387
spec 22402 112 22403
* 238 494
s 22405
= 7 22406
imp 22407 89
all 22408
imp 22409 89
* 1 22406
+ 22411 5
= 902 22412
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
imp 22410 22417
imp 22418 89
imp 22419 7260
imp 944 7278
all 22421
= 8 1036
imp 22423 89
all 22424
imp 22425 89
imp 21502 22426
all 22427
all 22428
spec 843 457 3721
spec 22429 240 22430
spec 22422 17 22431
spec 22420 1 22432
mp 18905 22433 3721
mp 7227 22404 22434
mp 22400 22435 3721
mp 672 22396 22436
imp 18989 22294
imp 2680 22438
all 22439
all 22440
imp 22441 89
all 22442
imp 22443 89
spec 22442 1 3721
= 5 240
imp 22446 89
= 457 21615
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 21614 22452
imp 22453 89
= 127 21615
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
imp 21614 22459
imp 22460 89
imp 22454 22461
imp 3991 22462
= 240 18959
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
imp 18957 22468
imp 22469 89
imp 22332 22470
imp 1116 22471
all 22472
spec 22473 5 3721
spec 22463 1 22474
mp 895 22475 3721
* 261 1036
s 22477
= 7 22478
imp 22479 89
all 22480
imp 22481 89
* 1 22478
+ 22483 5
= 1179 22484
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
imp 22482 22489
imp 22490 89
imp 22491 22454
imp 3991 22492
imp 19013 22332
imp 1116 22494
all 22495
spec 22496 5 3721
spec 22493 1 22497
mp 895 22498 3721
mp 18966 22499 3721
mp 22026 22476 22500
intro 22501
spec 19105 240 19106
spec 19112 240 19113
mp 462 22504 3721
mp 13426 22503 22505
mp 22447 22506 3721
mp 895 22502 22507
mp 21914 3721 22508
intro 22509
* 6 902
s 22511
= 169 22512
imp 22513 89
all 22514
imp 22515 89
* 1 22512
+ 22517 17
= 127 22518
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
imp 22516 22523
imp 22524 89
subst 4925 5 240 3721 5010
* 458 935
s 22527
= 7 22528
imp 22529 89
all 22530
imp 22531 89
* 1 22528
+ 22533 5
= 1036 22534
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
imp 22532 22539
imp 22540 89
* 1022 902
s 22542
= 7 22543
imp 22544 89
all 22545
imp 22546 89
* 1 22543
+ 22548 5
= 127 22549
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
imp 22547 22554
imp 22555 89
= 239 22528
imp 22557 89
all 22558
imp 22559 89
+ 22533 127
= 1036 22561
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 22560 22566
imp 22567 89
* 1022 1036
s 22569
= 1046 22570
imp 22571 89
all 22572
imp 22573 89
* 1 22570
+ 22575 240
= 1179 22576
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
imp 22574 22581
imp 22582 89
= 7 22570
imp 22584 89
all 22585
imp 22586 89
+ 22575 5
= 1179 22588
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
imp 22587 22593
imp 22594 89
imp 22595 7415
imp 22583 22596
* 1222 1179
s 22598
= 169 22599
imp 22600 89
all 22601
imp 22602 89
* 1 22599
+ 22604 17
= 1084 22605
imp 22606 89
all 22607
imp 22608 89
imp 22609 89
imp 22603 22610
imp 22611 89
= 7 22599
imp 22613 89
all 22614
imp 22615 89
+ 22604 5
= 1084 22617
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
imp 22616 22622
imp 22623 89
imp 22624 104
imp 22612 22625
all 22626
* 261 1084
s 22628
= 169 22629
imp 22630 89
all 22631
imp 22632 89
* 1 22629
+ 22634 17
= 1047 22635
imp 22636 89
all 22637
imp 22638 89
imp 22639 89
imp 22633 22640
imp 22641 89
= 7 22629
imp 22643 89
all 22644
imp 22645 89
+ 22634 5
= 1047 22647
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
imp 22646 22652
imp 22653 89
imp 22654 104
imp 22642 22655
all 22656
all 22657
= 1076 329
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
imp 327 22663
imp 22664 89
= 1076 341
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 340 22670
imp 22671 89
imp 22672 104
imp 22665 22673
all 22674
all 22675
all 22676
spec 354 935 3721
spec 22677 902 22678
spec 22658 240 22679
spec 22627 112 22680
spec 22597 1 22681
mp 22568 22682 3721
mp 22541 22683 3721
subst 22556 112 1 22684 3721
intro 22685
* 6 1036
s 22687
= 169 22688
imp 22689 89
all 22690
imp 22691 89
* 1 22688
+ 22693 17
= 1179 22694
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
imp 22692 22699
imp 22700 89
subst 20725 240 5 22526 20785
subst 22701 5 240 22702 3721
mp 22541 22686 22703
subst 22525 240 5 22526 22704
mp 21914 3721 22705
intro 22706
mp 22447 22510 22707
intro 22708
dne 22709
intro 22710
intro 22711
gen 22712
gen 22713
mp 22227 22445 22714
intro 22715
intro 22716
mp 22249 3721 3721
intro 22718
intro 22719
mp 22251 3721 22720
intro 22721
dne 22722
mp 22249 22717 22723
intro 22724
mp 22245 3721 3721
intro 22726
intro 22727
mp 22251 3721 22728
intro 22729
dne 22730
mp 22245 22725 22731
intro 22732
mp 22252 22733 3721
mp 22444 3721 22734
intro 22735
gen 22736
mp 22254 22437 22737
intro 22738
dne 22739
mp 22230 3721 22740
intro 22741
gen 22742
mp 22206 22223 22743
intro 22744
dne 22745
mp 22204 3721 22746
intro 22747
gen 22748
mp 22148 22193 22749
intro 22750
dne 22751
intro 22752
= 25 168
imp 22754 89
all 22755
imp 22756 89
imp 186 108
imp 22757 22758
spec 124 193 22387
spec 22759 17 22760
spec 102 1 3721
mp 102 22761 22762
mp 727 22763 3721
mp 627 22753 22764
intro 22765
intro 22766
gen 22767
mp 22168 22192 22768
mp 22151 22155 22769
intro 22770
intro 22771
intro 22772
gen 22773
gen 22774
gen 22775
gen 22776
mp 877 22142 22777
intro 22778
mp 304 3721 3721
intro 22780
intro 22781
mp 306 3721 22782
intro 22783
dne 22784
+ 5 299
= 22786 127
spec 4166 299 3721
* 5 323
+ 17 22789
= 22790 1
subst 10224 127 300 3721 10250
= 25 42
spec 15 5 3721
spec 22793 299 22794
subst 22791 300 127 22792 22795
mp 22787 22788 22796
intro 22797
mp 4168 3721 22798
intro 22799
gen 22800
mp 303 22785 22801
intro 22802
dne 22803
intro 22804
gen 22805
gen 22806
gen 22807
gen 22808
mp 844 22779 22809
intro 22810
* 6 240
s 22812
* 22813 1
* 22232 17
s 22815
= 22814 22816
imp 22817 89
all 22818
imp 22819 89
imp 2906 22820
all 22821
imp 22822 89
all 22823
imp 204 676
imp 592 22825
all 22826
* 6 457
s 22828
* 22829 1
* 18892 17
s 22831
= 22830 22832
imp 22833 89
all 22834
imp 22835 89
imp 727 22836
all 22837
imp 22838 89
all 22839
imp 22840 89
imp 22827 22841
imp 668 22842
spec 744 17 3721
spec 22843 5 22844
mp 782 22845 3721
mp 789 22846 3721
= 400 22232
imp 22848 89
all 22849
imp 22850 89
+ 22237 112
= 5 22852
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 22851 22857
imp 22858 89
imp 911 21914
imp 895 22860
all 22861
all 22862
imp 22863 89
imp 22859 22864
imp 22865 89
imp 22866 89
all 22867
imp 22868 89
* 323 5
s 22870
* 322 240
+ 22872 17
* 22871 22873
+ 240 22874
= 22875 329
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
imp 327 22880
imp 22881 89
* 22267 112
s 22883
* 22266 494
+ 22885 127
* 22884 22886
+ 494 22887
= 22888 808
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 806 22893
imp 22894 89
imp 815 22895
imp 800 22896
all 22897
all 22898
imp 22899 89
imp 22882 22900
imp 22901 89
s 308
* 293 127
+ 22904 5
* 22903 22905
+ 127 22906
spec 22867 22907 3721
= 25 322
imp 22909 89
all 22910
imp 22911 89
imp 121 19111
spec 175 5 3721
spec 22913 293 22914
= 128 322
imp 22916 89
all 22917
imp 22918 89
imp 3093 121
imp 14221 22920
imp 108 848
imp 5406 22922
all 22923
spec 125 5 3721
spec 22924 112 22925
spec 22921 293 22926
mp 14025 22927 3721
+ 18781 1
= 22929 322
imp 22930 89
all 22931
imp 22932 89
= 128 18781
imp 22934 89
all 22935
imp 22936 89
* 51 240
= 2436 22938
imp 22939 89
all 22940
imp 22941 89
+ 22938 1
= 22943 5
imp 22944 89
all 22945
imp 22946 89
imp 22947 3093
imp 22942 22948
= 1030 17
imp 22950 89
all 22951
imp 22952 89
imp 108 3154
imp 22953 22954
all 22955
spec 125 112 3721
spec 22956 9882 22957
spec 22949 293 22958
= 112 9882
imp 7415 3093
spec 110 112 3721
spec 22961 9882 22962
= 1 18781
spec 56 112 3721
refl 9882
law 22966
subst 22964 9882 112 22965 22967
mp 22960 22963 22968
mp 22937 22959 22969
= 22943 246
imp 22971 89
all 22972
imp 22973 89
imp 3093 22974
imp 21047 22975
= 428 241
imp 22977 89
all 22978
imp 22979 89
+ 8255 1
= 22981 502
imp 22982 89
all 22983
imp 22984 89
imp 108 22985
imp 22980 22986
all 22987
= 22981 148
imp 22989 89
all 22990
imp 22991 89
imp 108 22992
imp 782 22993
all 22994
all 22995
spec 157 51 3721
spec 22996 168 22997
spec 22988 112 22998
spec 22976 112 22999
mp 21043 23000 21056
spec 92 112 3721
mp 14807 23001 23002
mp 22933 22970 23003
mp 22919 22928 23004
mp 22912 22915 23005
mp 327 3721 23006
* 1 22905
+ 23008 127
* 23009 294
+ 23010 5
= 22907 23011
spec 22877 23009 3721
s 759
* 23014 22873
+ 240 23015
* 1 22873
+ 23017 240
* 23018 323
+ 23019 17
= 23016 23020
* 22232 1
s 23022
* 22231 457
+ 23024 5
* 23023 23025
+ 457 23026
* 1 23025
+ 23028 457
* 23029 22232
+ 23030 5
= 23027 23031
all 23032
* 22267 1
s 23034
* 22266 17
+ 23036 5
* 23035 23037
+ 17 23038
* 1 23037
+ 23040 17
* 23041 22267
+ 23042 5
= 23039 23043
all 23044
all 23045
spec 757 293 3721
spec 23046 127 23047
spec 23033 5 23048
spec 23021 1 23049
mp 23012 23013 23050
intro 23051
mp 22879 23007 23052
intro 23053
mp 22882 3721 23054
* 802 1
= 23056 22887
imp 23057 89
all 23058
imp 23059 89
* 21477 1
= 23061 5
imp 23062 89
all 23063
imp 23064 89
= 6904 21514
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
imp 21513 23070
imp 23071 89
imp 23065 23072
imp 21521 23073
+ 23024 112
* 22816 23075
= 169 21523
imp 23077 89
all 23078
imp 23079 89
+ 21528 17
= 935 23081
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
imp 23080 23086
imp 23087 89
* 21523 1
= 23089 5
imp 23090 89
all 23091
imp 23092 89
+ 935 5
= 23094 23081
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
imp 23080 23099
imp 23100 89
imp 23093 23101
imp 23088 23102
all 23103
= 169 22034
imp 23105 89
all 23106
imp 23107 89
+ 22039 17
= 1036 23109
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 23108 23114
imp 23115 89
* 22034 1
= 23117 5
imp 23118 89
all 23119
imp 23120 89
+ 1036 5
= 23122 23109
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
imp 23108 23127
imp 23128 89
imp 23121 23129
imp 23116 23130
all 23131
all 23132
= 1179 329
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
imp 327 23138
imp 23139 89
+ 1179 5
= 23141 329
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
imp 327 23146
imp 23147 89
imp 763 23148
imp 23140 23149
all 23150
all 23151
all 23152
spec 777 457 3721
spec 23153 240 23154
spec 23133 5 23155
spec 23104 1 23156
spec 23074 23076 23157
mp 815 23158 3721
= 23056 22884
imp 23160 89
all 23161
imp 23162 89
* 458 494
s 23164
* 23165 127
s 23166
= 23061 23167
imp 23168 89
all 23169
imp 23170 89
* 23167 5
= 23061 23172
imp 23173 89
all 23174
imp 23175 89
imp 23171 23176
= 23089 17
imp 23178 89
all 23179
imp 23180 89
= 23089 69
imp 23182 89
all 23183
imp 23184 89
imp 23181 23185
all 23186
spec 612 22813 3721
spec 23187 22816 23188
spec 23177 23075 23189
* 6 494
s 23191
* 23192 1
= 23193 23167
imp 23194 89
all 23195
imp 23196 89
imp 3149 23197
spec 23198 5 3721
mp 800 23199 3721
mp 23163 23190 23200
mp 23060 23159 23201
intro 23202
intro 23203
gen 23204
gen 23205
mp 22899 23055 23206
intro 23207
mp 22902 22908 23208
intro 23209
mp 22869 3721 23210
intro 23211
gen 23212
mp 22824 22847 23213
intro 23214
dne 23215
intro 23216
intro 23217
intro 23218
gen 23219
gen 23220
gen 23221
gen 23222
mp 839 22811 23223
intro 23224
mp 327 3721 3721
intro 23226
intro 23227
mp 335 3721 23228
intro 23229
dne 23230
mp 327 3721 23231
mp 333 3721 3721
intro 23233
intro 23234
mp 335 3721 23235
intro 23236
dne 23237
+ 457 17
= 23239 22852
imp 23240 89
all 23241
imp 23242 89
= 23022 17
imp 23244 89
all 23245
+ 22272 127
= 1505 23247
imp 23248 89
all 23249
imp 23250 89
* 8 22232
+ 23252 112
= 23239 23253
spec 23249 8 3721
* 18 22267
+ 23256 127
= 4143 23257
* 5 22232
+ 23259 112
subst 20613 457 23260 3721 20721
* 17 22267
+ 23262 127
+ 23263 1
= 23264 23257
* 22267 5
= 1 23266
refl 23022
law 23268
subst 23267 23022 17 3721 23269
subst 8071 17 23022 23270 8079
+ 23263 23266
= 23272 1
* 1 16694
+ 1790 112
+ 16695 23275
+ 5 23276
+ 7958 23277
+ 23274 23278
+ 1 23279
= 1 23257
= 23257 1
+ 16695 1790
+ 5 23283
+ 7958 23284
+ 23274 23285
+ 1 23286
+ 23287 112
+ 16714 7416
+ 17 23289
+ 1757 23290
+ 17874 23291
+ 5 23292
+ 23293 127
= 23294 1
+ 23286 112
+ 1 23296
+ 23292 127
+ 5 23298
= 23299 8
= 23298 1
+ 23285 112
+ 23274 23302
+ 23291 127
+ 17874 23304
+ 17874 1
= 23305 23306
= 23304 1
+ 23284 112
+ 7958 23309
+ 23290 127
+ 1757 23311
+ 1757 1
= 23312 23313
= 23311 1
+ 23283 112
+ 5 23316
+ 23289 127
+ 17 23318
= 23319 25
+ 23289 1
+ 7416 1
+ 16714 23322
= 23321 23323
+ 16844 5
+ 23325 1
+ 16844 8
= 23326 23327
all 23328
spec 23 16695 3721
spec 23329 1790 23330
spec 23324 112 23331
refl 23317
law 23333
subst 23320 23316 23276 23332 23334
+ 23290 1
+ 17 23321
= 23336 23337
spec 10937 23283 10938
spec 23338 112 23339
subst 23315 23317 23277 23335 23340
refl 23310
law 23342
subst 23314 23309 23277 23341 23343
+ 23291 1
+ 1757 23336
= 23345 23346
+ 11269 5
+ 23348 1
+ 11269 8
= 23349 23350
all 23351
spec 23 7958 3721
spec 23352 23284 23353
spec 23347 112 23354
subst 23308 23310 23278 23344 23355
refl 23303
law 23357
subst 23307 23302 23278 23356 23358
+ 23292 1
+ 17874 23345
= 23360 23361
+ 17881 5
+ 23363 1
+ 17881 8
= 23364 23365
all 23366
spec 23 23274 3721
spec 23367 23285 23368
spec 23362 112 23369
subst 23301 23303 23279 23359 23370
refl 23297
law 23372
subst 23300 23296 23279 23371 23373
+ 23293 1
+ 5 23360
= 23375 23376
spec 22 23286 10396
spec 23377 112 23378
subst 23295 23297 23280 23374 23379
= 23257 4124
= 23256 1
+ 16694 240
+ 51 23383
* 13 23384
+ 16687 457
+ 51 23386
* 8635 23387
= 23388 1
+ 23274 7958
+ 1 23390
+ 23391 23284
+ 17874 1757
+ 5 23393
+ 23394 23290
= 23395 1
+ 23390 23284
+ 1 23397
+ 23393 23290
+ 5 23399
= 23400 8
+ 23393 1
+ 17874 23313
= 23402 23403
spec 23367 7958 23368
spec 23404 23284 23405
refl 23398
law 23407
subst 23401 23397 23286 23406 23408
+ 23394 1
+ 5 23402
= 23410 23411
spec 22 23390 10396
spec 23412 23284 23413
subst 23396 23398 23287 23409 23414
* 1 23384
* 5 23384
+ 23416 23417
* 5 23387
* 17 23387
+ 23419 23420
= 23421 1
+ 23391 23417
+ 23394 23420
= 23424 23410
= 23420 1
* 5 23383
+ 9802 23427
* 17 23386
+ 10266 23429
= 23430 1
+ 5 23427
+ 17 23429
= 23433 25
+ 16687 1
* 17 23435
+ 16714 70
= 23436 23437
spec 10966 16694 10967
spec 23438 240 23439
refl 23432
law 23441
subst 23434 23427 23283 23440 23442
+ 1 23429
= 23430 23444
refl 23428
law 23446
subst 23445 9802 5 10959 23447
subst 23431 23432 23284 23443 23448
spec 10965 23383 10968
subst 23426 23428 23284 23449 23450
refl 23423
law 23452
subst 23425 23417 23284 23451 23453
+ 1 23420
= 23421 23455
= 23419 1
* 1 23383
+ 52 23458
* 5 23386
+ 9802 23460
= 23461 1
+ 1 23458
+ 5 23460
= 23464 8
* 5 23435
+ 17874 59
= 23466 23467
spec 73 16694 9813
spec 23468 240 23469
refl 23463
law 23471
subst 23465 23458 23390 23470 23472
+ 1 23460
= 23461 23474
refl 23459
law 23476
subst 23475 52 1 9806 23477
subst 23462 23463 23391 23473 23478
spec 9812 23383 9814
subst 23457 23459 23391 23479 23480
refl 23418
law 23482
subst 23456 23416 23391 23481 23483
subst 23422 23423 23392 23454 23484
* 8635 1
+ 59 70
= 23486 23487
spec 79 5 10356
spec 23488 23384 23489
subst 23389 23418 23392 23485 23490
subst 23389 23392 23287 23415 23491
* 13 22232
* 8635 22267
= 23494 23486
= 22267 1
+ 23383 51
+ 23386 51
= 23498 1
+ 16694 7154
+ 16687 428
+ 51 23435
= 23501 23502
+ 16716 8
+ 16716 1
+ 5 23505
= 23504 23506
all 23507
spec 34 16694 3721
spec 23508 51 23509
spec 23503 240 23510
+ 16694 3812
+ 16687 2492
= 23513 23435
refl 23512
law 23515
subst 23514 3812 7154 7159 23516
+ 23386 1
+ 16687 1030
= 23518 23519
+ 16716 5
+ 23521 1
= 23522 23504
all 23523
spec 23 16694 3721
spec 23524 240 23525
spec 23520 51 23526
subst 23499 23512 23500 23517 23527
subst 23499 23500 23384 23511 23528
s 23383
= 1 23498
+ 23383 0
s 23532
+ 23386 0
s 23534
= 23535 193
add0 23383
law 23537
refl 23533
law 23539
subst 23536 23532 23383 23538 23540
addS 23383 0
law 23542
subst 23499 23533 23530 23541 23543
refl 23497
law 23545
subst 23531 23497 23530 23544 23546
= 22267 193
= 22266 1
* 4120 240
* 7154 457
= 23551 1
+ 240 16694
spec 7157 16694 7158
+ 22938 16694
+ 13348 16687
+ 1 16687
= 23556 23557
spec 56 240 3721
refl 23555
law 23560
subst 23558 22938 240 23559 23561
= 17829 17831
spec 9904 127 9905
spec 23563 240 23564
subst 23552 23555 23553 23562 23565
subst 23552 23553 23383 23554 23566
= 22266 7978
= 241 1
spec 18275 51 18276
= 1 3812
= 3812 1
= 7165 193
add0 127
law 23574
refl 10289
law 23576
subst 23573 10288 127 23575 23577
addS 127 0
law 23579
subst 23572 10289 238 23578 23580
refl 3726
law 23582
subst 23571 3726 238 23581 23583
subst 23569 3726 4120 23570 23584
refl 22231
law 23586
subst 23568 238 4120 23585 23587
subst 23549 23550 23383 23567 23588
refl 22232
law 23590
subst 23548 22231 23383 23589 23591
subst 23496 23530 23497 23547 23592
subst 23496 23497 23384 23529 23593
refl 23493
law 23595
subst 23495 22232 23384 23594 23596
= 23256 22272
spec 22793 1 22794
refl 23252
law 23600
subst 23598 8 13 23599 23601
subst 23382 23493 23385 23597 23602
subst 23382 23385 23287 23492 23603
refl 23253
law 23605
subst 23381 23252 23287 23604 23606
subst 23282 23288 23280 23380 23607
subst 23281 23253 23280 23608 23606
+ 23277 23391
+ 7416 127
+ 16714 23611
+ 17 23612
+ 23613 23394
= 23614 1
+ 7958 23276
+ 23274 23616
+ 1 23617
+ 5 23618
+ 1757 23612
+ 17874 23620
+ 5 23621
+ 17 23622
= 23623 1
+ 5 23617
+ 1 23625
+ 17 23621
+ 5 23627
= 23628 8
= 23627 1
+ 5 23616
+ 23274 23631
+ 17 23620
+ 17874 23633
= 23634 23306
+ 17 23313
+ 1757 25
= 23636 23637
+ 5 113
= 10935 23639
all 23640
spec 34 5 3721
spec 23641 7958 23642
spec 23638 23276 23643
refl 23632
law 23645
subst 23635 23631 23278 23644 23646
+ 17 23306
+ 17874 25
= 23648 23649
spec 23641 23274 23642
spec 23650 23616 23651
subst 23630 23632 23279 23647 23652
refl 23626
law 23654
subst 23629 23625 23279 23653 23655
spec 23641 1 23642
spec 32 23617 23657
subst 23624 23626 23280 23656 23658
+ 23276 23391
+ 5 23660
+ 23612 23394
+ 17 23662
= 23663 25
= 23662 1
+ 7958 23275
+ 23274 23666
+ 1 23667
+ 16695 23668
+ 1757 23611
+ 17874 23670
+ 5 23671
+ 16714 23672
= 23673 1
+ 16695 23667
+ 1 23675
+ 16714 23671
+ 5 23677
= 23678 8
= 23677 1
+ 16695 23666
+ 23274 23681
+ 16714 23670
+ 17874 23683
= 23684 23306
+ 16714 23313
+ 16714 1
+ 1757 23687
= 23686 23688
+ 16844 1
+ 5 23690
= 23327 23691
all 23692
spec 34 16695 3721
spec 23693 7958 23694
spec 23689 23275 23695
refl 23682
law 23697
subst 23685 23681 23616 23696 23698
+ 16714 23306
+ 17874 23687
= 23700 23701
spec 23693 23274 23694
spec 23702 23666 23703
subst 23680 23682 23617 23699 23704
refl 23676
law 23706
subst 23679 23675 23617 23705 23707
+ 16714 8
+ 5 23687
= 23709 23710
spec 23693 1 23694
spec 23711 23667 23712
subst 23674 23676 23618 23708 23713
+ 23275 23391
+ 16695 23715
+ 23611 23394
+ 16714 23717
= 23718 23687
= 23717 1
+ 7958 112
+ 23274 23721
+ 1 23722
+ 1790 23723
+ 1757 127
+ 17874 23725
+ 5 23726
+ 7416 23727
= 23728 1
+ 1790 23722
+ 1 23730
+ 7416 23726
+ 5 23732
= 23733 8
= 23732 1
+ 1790 23721
+ 23274 23736
+ 7416 23725
+ 17874 23738
= 23739 23306
+ 7416 23313
+ 1757 23322
= 23741 23742
+ 7512 8
+ 5 16126
= 23744 23745
all 23746
spec 34 1790 3721
spec 23747 7958 23748
spec 23743 112 23749
refl 23737
law 23751
subst 23740 23736 23666 23750 23752
+ 7416 23306
+ 17874 23322
= 23754 23755
spec 23747 23274 23748
spec 23756 23721 23757
subst 23735 23737 23667 23753 23758
refl 23731
law 23760
subst 23734 23730 23667 23759 23761
+ 7416 8
+ 5 23322
= 23763 23764
spec 23747 1 23748
spec 23765 23722 23766
subst 23729 23731 23668 23762 23767
+ 112 23391
+ 1790 23769
+ 127 23394
+ 7416 23771
= 23772 23322
= 23771 1
+ 112 23390
+ 1 23775
+ 127 23393
+ 5 23777
= 23778 8
= 23777 1
+ 112 7958
+ 23274 23781
+ 127 1757
+ 17874 23783
= 23784 23306
spec 4125 7958 4126
refl 23782
law 23787
subst 23785 23781 23721 23786 23788
+ 127 23306
+ 17874 128
= 23790 23791
+ 240 8
+ 5 2436
= 23793 23794
all 23795
spec 34 112 3721
spec 23796 23274 23797
spec 23792 7958 23798
subst 23780 23782 23722 23789 23799
refl 23776
law 23801
subst 23779 23775 23722 23800 23802
spec 23796 1 23797
spec 10330 23390 23804
subst 23774 23776 23723 23803 23805
refl 23770
law 23807
subst 23773 23769 23723 23806 23808
+ 23611 1
+ 7416 128
= 23810 23811
+ 7512 5
+ 23813 1
= 23814 23744
all 23815
spec 23 1790 3721
spec 23816 112 23817
spec 23812 23391 23818
subst 23720 23770 23724 23809 23819
subst 23720 23724 23668 23768 23820
refl 23716
law 23822
subst 23719 23715 23668 23821 23823
+ 23612 1
+ 16714 23810
= 23825 23826
spec 23329 23275 23330
spec 23827 23391 23828
subst 23665 23716 23669 23824 23829
subst 23665 23669 23618 23714 23830
refl 23661
law 23832
subst 23664 23660 23618 23831 23833
+ 23613 1
+ 17 23825
= 23835 23836
spec 10937 23276 10938
spec 23837 23391 23838
subst 23615 23661 23619 23834 23839
subst 23615 23619 23280 23659 23840
+ 23277 23022
+ 23613 23266
= 23843 23835
= 23266 1
* 23384 1
* 23387 5
= 23847 1
* 23383 1
+ 55 23849
* 23386 5
+ 358 23851
= 23852 1
+ 1 23849
+ 5 23851
= 23855 8
= 23851 1
* 16694 1
+ 23858 8811
* 16687 5
+ 23860 9178
= 23861 1
+ 23274 8811
+ 17874 9178
= 23864 23306
refl 23863
law 23866
subst 23865 8811 7958 17222 23867
= 23861 17838
= 23860 1
* 127 7958
* 240 1757
= 23872 1
* 7937 240
* 1790 1
* 5 8811
= 23875 23876
spec 85 127 9760
spec 23877 240 23878
* 5012 240
* 11319 457
= 23881 7978
spec 9154 1 9155
refl 23880
law 23884
subst 23882 5012 7937 23883 23885
= 1 23881
spec 9182 1 9183
spec 17169 240 23888
subst 23887 23880 23871 23889 23885
subst 23873 23880 23874 23886 23890
subst 23873 23874 23274 23879 23891
* 127 8811
* 240 9178
= 23894 8811
refl 23893
law 23896
subst 23895 8811 7958 17222 23897
spec 18042 1 18043
subst 23870 23893 23871 23898 23899
subst 23870 23871 23274 23892 23900
refl 23859
law 23902
subst 23869 23858 23274 23901 23903
subst 23862 23863 23390 23868 23904
* 23386 1
+ 18040 9839
= 23906 23907
* 23521 1
+ 18066 59
= 23909 23910
all 23911
spec 80 16694 3721
spec 23912 240 23913
spec 23908 1 23914
subst 23857 23859 23390 23905 23915
refl 23854
law 23917
subst 23856 23849 23390 23916 23918
+ 1 23851
= 23852 23920
refl 23850
law 23922
subst 23921 55 1 17840 23923
subst 23853 23854 23391 23919 23924
* 23387 1
+ 55 23906
= 23926 23927
spec 9904 23383 9905
spec 23928 1 23929
subst 23848 23850 23391 23925 23930
= 23266 64
subst 23932 22232 23384 23594 23269
subst 23845 23846 23391 23931 23933
refl 23842
law 23935
subst 23844 23022 23391 23934 23936
+ 1 23266
= 23272 23938
= 23263 1
= 23263 4124
= 23262 1
= 23262 70
refl 23259
law 23944
subst 23943 22232 23384 23594 23945
subst 23942 23417 23284 23451 23946
refl 23260
law 23948
subst 23941 23259 23284 23947 23949
subst 23940 23309 23277 23341 23950
+ 23260 23022
refl 23952
law 23953
subst 23939 23260 23277 23951 23954
subst 23273 23842 23610 23937 23955
subst 23273 23610 23280 23841 23956
subst 23273 23280 23253 23609 23957
subst 23265 23022 17 23271 23958
subst 23258 23260 457 23261 23959
mp 23254 23255 23960
intro 23961
mp 23251 3721 23962
intro 23963
gen 23964
mp 23246 3721 23965
intro 23966
dne 23967
mp 23243 3721 23968
intro 23969
gen 23970
mp 332 23238 23971
intro 23972
dne 23973
mp 768 23232 23974
intro 23975
intro 23976
intro 23977
gen 23978
gen 23979
gen 23980
gen 23981
gen 23982
mp 778 23225 23983
intro 23984
+ 4923 17
* 878 23986
+ 112 23987
= 23988 1
* 1 6185
* 112 112
* 17 23991
* 1 23992
+ 5 10255
+ 23993 23994
+ 23990 23995
+ 16684 23996
+ 64 23997
* 5 23986
+ 23999 112
* 24000 238
+ 24001 17
= 1 24002
= 24002 1
+ 23993 10255
+ 23990 24005
+ 16684 24006
+ 64 24007
+ 24008 5
* 5 7208
* 127 127
* 112 24011
* 5 24012
+ 112 7208
+ 24013 24014
+ 24010 24015
+ 9106 24016
+ 6175 24017
+ 24018 17
= 24019 1
+ 24007 5
+ 64 24021
+ 24017 17
+ 6175 24023
= 24024 6176
= 24023 1
+ 24006 5
+ 16684 24027
+ 24016 17
+ 9106 24029
= 24030 16751
= 24029 1
+ 24005 5
+ 23990 24033
+ 24015 17
+ 24010 24035
+ 24010 1
= 24036 24037
= 24035 1
+ 10255 5
+ 23993 24040
+ 24014 17
+ 24013 24042
+ 24013 1
= 24043 24044
= 24042 1
+ 5 6185
+ 17 24047
+ 112 25
+ 17 113
= 24049 24050
spec 10331 5 10332
spec 24051 6185 24052
+ 17 17399
+ 7208 17
+ 112 24055
= 24056 113
= 7209 10270
spec 15 6185 3721
spec 24058 5 24059
refl 24054
law 24061
subst 24057 17399 24047 24060 24062
+ 24014 1
+ 112 7209
= 24064 24065
spec 16154 6185 16155
spec 24066 5 24067
subst 24046 24054 24048 24063 24068
subst 24046 24048 23994 24053 24069
refl 24041
law 24071
subst 24045 24040 23994 24070 24072
+ 24015 1
+ 24013 24064
= 24074 24075
* 240 240
* 127 24077
* 17 24078
+ 24079 5
+ 24080 1
+ 24079 8
= 24081 24082
all 24083
spec 23 23993 3721
spec 24084 10255 24085
spec 24076 5 24086
subst 24039 24041 23995 24073 24087
refl 24034
law 24089
subst 24038 24033 23995 24088 24090
+ 24016 1
+ 24010 24074
= 24092 24093
* 17 16694
+ 24095 5
+ 24096 1
+ 24095 8
= 24097 24098
all 24099
spec 23 23990 3721
spec 24100 24005 24101
spec 24094 5 24102
subst 24032 24034 23996 24091 24103
refl 24028
law 24105
subst 24031 24027 23996 24104 24106
+ 24017 1
+ 9106 24092
= 24108 24109
spec 17124 24006 17125
spec 24110 5 24111
subst 24026 24028 23997 24107 24112
refl 24022
law 24114
subst 24025 24021 23997 24113 24115
+ 24018 1
+ 6175 24108
= 24117 24118
spec 18295 24007 18296
spec 24119 5 24120
subst 24020 24022 23998 24116 24121
= 24002 42
= 24001 1
+ 23990 17
+ 64 24125
* 24126 4118
+ 24010 112
+ 6175 24128
* 24129 4120
= 24130 1
+ 64 16684
+ 24132 24006
+ 6175 9106
+ 24134 1
+ 6175 16751
= 24135 24136
spec 18295 16684 18296
spec 24137 24006 24138
* 64 4118
* 24125 4118
+ 24140 24141
* 6175 4120
* 24128 4120
+ 24143 24144
= 24145 1
+ 24132 24141
+ 24134 24144
= 24148 24135
= 24144 1
+ 23990 23993
+ 24151 10255
+ 24010 24013
+ 24153 1
+ 24010 24044
= 24154 24155
spec 24100 23993 24101
spec 24156 10255 24157
* 23990 4118
+ 24159 10263
* 24010 4120
+ 24161 10264
= 24162 1
+ 24151 10263
+ 24153 10264
= 24165 24154
refl 24164
law 24167
subst 24166 10263 10255 10281 24168
= 24162 10952
= 24161 1
* 23990 51
* 23990 112
+ 24172 24173
* 24010 51
* 24010 127
+ 24175 24176
= 24177 1
+ 23990 24173
+ 24010 24176
= 24180 24037
= 24176 1
* 6185 112
* 1 24183
* 7208 127
* 5 24185
= 24186 59
* 112 5012
= 11565 24188
spec 9137 112 9138
spec 24189 112 24190
refl 24184
law 24192
subst 24187 24183 23992 24191 24193
* 24010 1
* 5 11565
= 24195 24196
spec 85 6185 9760
spec 24197 112 24198
subst 24182 24184 23993 24194 24199
refl 24179
law 24201
subst 24181 24173 23993 24200 24202
+ 1 24176
= 24177 24204
spec 53 23990 3721
refl 24174
law 24207
subst 24205 24172 23990 24206 24208
subst 24178 24179 24151 24203 24209
* 24010 428
+ 24175 24195
= 24211 24212
* 24095 8
* 24095 5
* 24095 1
+ 24215 24216
= 24214 24217
all 24218
spec 74 23990 3721
spec 24219 51 24220
spec 24213 112 24221
subst 24171 24174 24151 24210 24222
refl 24160
law 24224
subst 24170 24159 24151 24223 24225
subst 24163 24164 24152 24169 24226
* 24128 1
+ 24195 601
= 24228 24229
* 24096 1
+ 24216 59
= 24231 24232
all 24233
spec 80 23990 3721
spec 24234 17 24235
spec 24230 4118 24236
subst 24150 24160 24152 24227 24237
subst 24150 24152 24006 24158 24238
refl 24147
law 24240
subst 24149 24141 24006 24239 24241
+ 1 24144
= 24145 24243
= 24143 1
* 64 51
+ 24246 17347
* 6175 51
+ 24248 9109
= 24249 1
+ 64 17347
+ 6175 9109
= 24252 6176
refl 24251
law 24254
subst 24253 17347 16684 17391 24255
+ 1 9109
= 24249 24257
spec 53 64 3721
refl 24247
law 24260
subst 24258 24246 64 24259 24261
subst 24250 24251 24132 24256 24262
* 6175 428
+ 24248 17387
= 24264 24265
spec 18256 51 18257
spec 24266 112 24267
subst 24245 24247 24132 24263 24268
refl 24142
law 24270
subst 24244 24140 24132 24269 24271
subst 24146 24147 24133 24242 24272
* 24129 1
+ 17387 24228
= 24274 24275
spec 17403 24125 17404
spec 24276 4118 24277
subst 24131 24142 24133 24273 24278
subst 24131 24133 24008 24139 24279
* 24126 261
* 24129 238
= 24282 24274
refl 24281
law 24284
subst 24283 261 4118 10302 24285
= 24001 10556
= 24000 1
+ 64 23990
+ 24289 17
+ 6175 24010
+ 24291 1
+ 6175 24037
= 24292 24293
spec 18295 23990 18296
spec 24294 17 24295
= 24000 4143
= 23999 1
* 1 24047
* 5 25
+ 6175 59
= 24300 24301
spec 73 5 9813
spec 24302 6185 24303
= 23999 59
= 23986 1
= 23986 42
refl 747
law 24308
subst 24307 657 6185 10349 24309
subst 24306 17399 24047 24060 24310
refl 750
law 24312
subst 24305 747 24047 24311 24313
subst 24298 24299 24289 24304 24314
refl 751
law 24316
subst 24297 750 24289 24315 24317
subst 24288 24290 24126 24296 24318
refl 752
law 24320
subst 24287 751 24126 24319 24321
subst 24124 24281 24127 24286 24322
subst 24124 24127 24008 24280 24323
refl 753
law 24325
subst 24123 752 24008 24324 24326
subst 24004 24009 23998 24122 24327
subst 24003 753 23998 24328 24326
+ 23993 24047
+ 23990 24330
+ 16684 24331
+ 64 24332
+ 17 24333
+ 17 7208
+ 24013 24335
+ 24010 24336
+ 9106 24337
+ 6175 24338
+ 112 24339
= 24340 1
+ 17 24332
+ 64 24342
+ 112 24338
+ 6175 24344
= 24345 6176
= 24344 1
+ 17 24331
+ 16684 24348
+ 112 24337
+ 9106 24350
= 24351 16751
= 24350 1
+ 17 24330
+ 23990 24354
+ 112 24336
+ 24010 24356
= 24357 24037
= 24356 1
+ 23993 24048
+ 112 24335
+ 24013 24361
= 24362 24044
refl 24360
law 24364
subst 24363 24048 23994 24053 24365
+ 112 24044
+ 24013 113
= 24367 24368
spec 10331 23993 10332
spec 24369 24047 24370
subst 24359 24360 23995 24366 24371
refl 24355
law 24373
subst 24358 24354 23995 24372 24374
+ 112 24037
+ 24010 113
= 24376 24377
spec 10331 23990 10332
spec 24378 24330 24379
subst 24353 24355 23996 24375 24380
refl 24349
law 24382
subst 24352 24348 23996 24381 24383
+ 112 16751
+ 9106 113
= 24385 24386
spec 10331 16684 10332
spec 24387 24331 24388
subst 24347 24349 23997 24384 24389
refl 24343
law 24391
subst 24346 24342 23997 24390 24392
+ 112 6176
+ 6175 113
= 24394 24395
spec 10331 64 10332
spec 24396 24332 24397
subst 24341 24343 23998 24393 24398
= 23988 113
= 23987 1
+ 1 2648
+ 51 24402
* 24403 24047
+ 5 8807
+ 51 24405
* 24406 24335
= 24407 1
+ 16684 24151
+ 64 24409
+ 24047 24410
+ 9106 24153
+ 6175 24412
+ 24335 24413
= 24414 1
+ 23993 6185
+ 23990 24416
+ 16684 24417
+ 64 24418
+ 5 24419
+ 24013 7208
+ 24010 24421
+ 9106 24422
+ 6175 24423
+ 17 24424
= 24425 1
+ 5 24418
+ 64 24427
+ 17 24423
+ 6175 24429
= 24430 6176
= 24429 1
+ 5 24417
+ 16684 24433
+ 17 24422
+ 9106 24435
= 24436 16751
= 24435 1
+ 5 24416
+ 23990 24439
+ 17 24421
+ 24010 24441
= 24442 24037
+ 17 24044
+ 24013 25
= 24444 24445
spec 23641 23993 23642
spec 24446 6185 24447
refl 24440
law 24449
subst 24443 24439 24330 24448 24450
+ 17 24037
+ 24010 25
= 24452 24453
spec 23641 23990 23642
spec 24454 24416 24455
subst 24438 24440 24331 24451 24456
refl 24434
law 24458
subst 24437 24433 24331 24457 24459
+ 17 16751
+ 9106 25
= 24461 24462
spec 23641 16684 23642
spec 24463 24417 24464
subst 24432 24434 24332 24460 24465
refl 24428
law 24467
subst 24431 24427 24332 24466 24468
+ 17 6176
+ 6175 25
= 24470 24471
spec 23641 64 23642
spec 24472 24418 24473
subst 24426 24428 24333 24469 24474
+ 6185 24410
+ 5 24476
+ 7208 24413
+ 17 24478
= 24479 25
= 24478 1
+ 6185 24409
+ 64 24482
+ 7208 24412
+ 6175 24484
= 24485 6176
= 24484 1
+ 6185 24151
+ 16684 24488
+ 7208 24153
+ 9106 24490
= 24491 16751
= 24490 1
+ 6185 23993
+ 23990 24494
+ 7208 24013
+ 24010 24496
= 24497 24037
spec 24058 23993 24059
refl 24495
law 24500
subst 24498 24494 24416 24499 24501
+ 7208 24037
+ 24010 7209
= 24503 24504
+ 16694 8
+ 16694 1
+ 5 24507
= 24506 24508
all 24509
spec 34 6185 3721
spec 24510 23990 24511
spec 24505 23993 24512
subst 24493 24495 24417 24502 24513
refl 24489
law 24515
subst 24492 24488 24417 24514 24516
+ 7208 16751
+ 9106 7209
= 24518 24519
spec 24510 16684 24511
spec 24520 24151 24521
subst 24487 24489 24418 24517 24522
refl 24483
law 24524
subst 24486 24482 24418 24523 24525
+ 7208 6176
+ 6175 7209
= 24527 24528
spec 24510 64 24511
spec 24529 24409 24530
subst 24481 24483 24419 24526 24531
refl 24477
law 24533
subst 24480 24476 24419 24532 24534
+ 24335 1
+ 17 7209
= 24536 24537
spec 10937 6185 10938
spec 24538 24410 24539
subst 24415 24477 24420 24535 24540
subst 24415 24420 24333 24475 24541
* 51 24047
* 24402 24047
+ 24543 24544
* 51 24335
* 24405 24335
+ 24546 24547
= 24548 1
+ 24047 24544
+ 24335 24547
= 24551 24536
= 24547 1
+ 16684 23993
+ 24289 24554
+ 9106 24013
+ 24291 24556
= 24557 1
+ 23990 24554
+ 64 24559
+ 24010 24556
+ 6175 24561
= 24562 6176
+ 24010 16751
+ 9106 24037
= 24564 24565
+ 24095 1
+ 5 24567
= 24098 24568
all 24569
spec 34 23990 3721
spec 24570 16684 24571
spec 24566 23993 24572
refl 24560
law 24574
subst 24563 24559 24409 24573 24575
spec 24294 24554 24295
subst 24558 24560 24410 24576 24577
* 2648 24047
+ 24299 24579
* 5 24335
* 8807 24335
+ 24581 24582
= 24583 1
+ 24289 24579
+ 24291 24582
= 24586 24292
= 24582 1
* 2648 5
* 2648 6185
+ 24589 24590
* 8807 7208
+ 9160 24592
= 24593 1
+ 16684 24590
+ 9106 24592
= 24596 16751
= 24592 1
* 112 6185
* 1 24599
* 127 7208
* 5 24601
= 24602 59
= 24601 1
* 657 112
* 4923 127
= 24606 7937
refl 24605
law 24608
subst 24607 657 6185 10349 24609
= 1 24606
* 4923 1
* 127 601
= 24612 24613
spec 17170 17 17171
spec 24614 112 24615
subst 24611 24605 24599 24616 24609
subst 24604 24605 24183 24610 24617
subst 24604 24183 23992 24191 24618
refl 24600
law 24620
subst 24603 24599 23992 24619 24621
* 8807 1
* 5 5012
= 24623 24624
spec 85 112 9760
spec 24625 6185 24626
subst 24598 24600 23993 24622 24627
refl 24595
law 24629
subst 24597 24590 23993 24628 24630
+ 1 24592
= 24593 24632
= 9160 1
* 1 148
= 9150 59
spec 10347 5 10348
refl 24635
law 24638
subst 24636 148 2711 24637 24639
spec 24625 5 24626
subst 24634 24635 16684 24640 24641
refl 24591
law 24643
subst 24633 24589 16684 24642 24644
subst 24594 24595 24554 24631 24645
* 8807 25
+ 9160 24623
= 24647 24648
* 8812 8
* 8812 5
+ 24651 9161
= 24650 24652
all 24653
spec 74 2648 3721
spec 24654 5 24655
spec 24649 6185 24656
subst 24588 24591 24554 24646 24657
refl 24585
law 24659
subst 24587 24579 24554 24658 24660
+ 1 24582
= 24583 24662
refl 24580
law 24664
subst 24663 24299 24289 24304 24665
subst 24584 24585 24555 24661 24666
* 24405 1
+ 59 24623
= 24668 24669
spec 79 2648 10356
spec 24670 24047 24671
subst 24553 24580 24555 24667 24672
subst 24553 24555 24410 24578 24673
refl 24550
law 24675
subst 24552 24544 24410 24674 24676
+ 1 24547
= 24548 24678
= 24546 1
* 51 6185
+ 358 24681
* 51 7208
+ 8255 24683
= 24684 1
+ 5 24681
+ 17 24683
= 24687 25
spec 56 6185 3721
refl 24686
law 24690
subst 24688 24681 6185 24689 24691
+ 1 24683
= 24684 24693
refl 24682
law 24695
subst 24694 358 5 17470 24696
subst 24685 24686 24047 24692 24697
* 51 25
+ 8255 55
= 24699 24700
spec 17326 5 17327
spec 24701 6185 24702
subst 24680 24682 24047 24698 24703
refl 24545
law 24705
subst 24679 24543 24047 24704 24706
subst 24549 24550 24411 24677 24707
* 24406 1
+ 55 24668
= 24709 24710
spec 9904 24402 9905
spec 24711 24047 24712
subst 24408 24545 24411 24708 24713
subst 24408 24411 24333 24542 24714
* 24403 747
* 24406 23986
= 24717 24709
refl 24716
law 24719
subst 24718 747 24047 24311 24720
* 1 23986
= 23987 24722
= 878 1
+ 24402 51
+ 24405 51
= 24726 1
+ 51 2648
+ 1 24728
spec 10384 2648 10386
+ 2648 51
+ 1 24731
+ 8807 51
+ 5 24733
= 24734 8
+ 8807 1
+ 1 8807
= 24736 24737
spec 15 2648 3721
spec 24738 51 24739
refl 24732
law 24741
subst 24735 24731 24728 24740 24742
+ 24405 1
+ 5 24736
= 24744 24745
spec 22 2648 10396
spec 24746 51 24747
subst 24727 24732 24729 24743 24748
subst 24727 24729 24403 24730 24749
s 24402
= 1 24726
+ 24402 0
s 24753
+ 24405 0
s 24755
= 24756 193
add0 24402
law 24758
refl 24754
law 24760
subst 24757 24753 24402 24759 24761
addS 24402 0
law 24763
subst 24727 24754 24751 24762 24764
refl 24725
law 24766
subst 24752 24725 24751 24765 24767
= 878 193
= 246 1
* 4118 1
* 4120 5
= 24772 1
+ 55 601
+ 358 9133
= 24775 1
+ 1 601
+ 5 9133
= 24778 8
spec 10347 1 10348
refl 24777
law 24781
subst 24779 601 2648 24780 24782
+ 1 9133
= 24775 24784
refl 24774
law 24786
subst 24785 55 1 17840 24787
subst 24776 24777 24402 24783 24788
* 4120 1
+ 55 5012
= 24790 24791
spec 9904 112 9905
spec 24792 1 24793
subst 24773 24774 24402 24789 24794
= 246 64
refl 266
law 24797
subst 24796 261 4118 10302 24798
subst 24770 24771 24402 24795 24799
refl 746
law 24801
subst 24769 266 24402 24800 24802
subst 24724 24751 24725 24768 24803
subst 24724 24725 24403 24750 24804
refl 748
law 24806
subst 24723 746 24403 24805 24807
subst 24401 24716 24404 24721 24808
subst 24401 24404 24333 24715 24809
refl 749
law 24811
subst 24400 748 24333 24810 24812
subst 23989 24334 23998 24399 24813
subst 23989 23998 753 24329 24814
gen 24815
gen 24816
gen 24817
gen 24818
mp 758 23985 24819
intro 24820
imp 727 22820
all 24822
imp 24823 89
all 24824
imp 24825 89
imp 204 24826
all 24827
spec 24827 1 3721
spec 92 1 3721
mp 92 24829 24830
intro 24831
imp 278 22820
all 24833
imp 24834 89
all 24835
imp 24836 89
imp 234 24837
imp 24827 24838
all 24839
imp 1614 736
all 24841
imp 24842 89
all 24843
imp 24844 89
imp 97 24845
ind 24827
* 6 112
s 24848
* 24849 1
* 294 0
s 24851
= 24850 24852
imp 24853 89
all 24854
imp 24855 89
imp 1614 24856
all 24857
spec 24843 0 3721
spec 181 1 3721
imp 97 186
imp 376 24861
all 18459
spec 125 193 3721
spec 24863 0 24864
spec 24862 1 24865
mp 1614 24866 3721
mp 97 24867 13939
mp 180 24860 24868
intro 24869
dne 24870
intro 24871
gen 24872
mp 24858 24859 24873
intro 24874
intro 24875
mp 24846 24847 24876
spec 22759 5 22760
mp 102 24878 22762
mp 234 24879 3721
mp 204 3721 24880
* 22267 17
s 24882
= 22830 24883
imp 24884 89
all 24885
imp 24886 89
imp 14984 24887
all 24888
imp 24889 89
all 24890
imp 24891 89
* 688 5
= 24893 23023
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
all 24898
* 802 5
= 24900 23035
imp 24901 89
all 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 2906 24907
imp 14807 24908
imp 22265 24909
imp 22258 24910
imp 10240 22315
imp 592 24912
all 24913
* 897 5
s 23061
= 24915 24916
imp 24917 89
all 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 234 24923
imp 4168 24924
imp 24914 24925
imp 22311 24926
all 24927
= 428 494
imp 24929 89
all 24930
imp 24931 89
= 59 902
imp 24933 89
all 24934
imp 24935 89
imp 672 24936
imp 592 24937
all 24938
* 930 5
* 21597 1
s 24941
= 24940 24942
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 234 24949
imp 683 24950
imp 24939 24951
imp 24932 24952
all 24953
all 24954
spec 704 112 3721
spec 24955 17 24956
spec 24928 17 24957
spec 24911 5 24958
mp 668 24959 3721
mp 679 24960 3721
spec 92 17 3721
mp 14751 24961 24962
mp 952 24963 3721
= 7 241
imp 24965 89
all 24966
imp 24967 89
* 23165 17
s 24969
= 23193 24970
imp 24971 89
all 24972
imp 24973 89
imp 24968 24974
all 24975
imp 24976 89
all 24977
imp 24978 89
= 7 458
imp 24980 89
all 24981
imp 24982 89
* 22512 1
* 22543 17
s 24985
= 24984 24986
imp 24987 89
all 24988
imp 24989 89
imp 24983 24990
all 24991
imp 24992 89
all 24993
imp 24994 89
* 127 24970
+ 24996 17
* 23165 24997
s 24998
= 23193 24999
imp 25000 89
all 25001
imp 25002 89
imp 24968 25003
all 25004
* 17 23023
+ 25006 1
spec 24993 25007 3721
* 930 1
= 25009 5
imp 25010 89
all 25011
imp 25012 89
s 23266
* 22884 25014
* 112 25014
+ 25016 5
* 22267 25017
s 25018
= 1 24999
* 23165 1
s 25021
* 127 25022
+ 25023 1
* 23165 25024
s 25025
* 23167 25022
= 25026 25027
* 22543 1
s 25029
* 5 25030
+ 25031 1
* 22543 25032
s 25033
* 22543 5
s 25035
* 25036 25030
= 25034 25037
all 25038
spec 715 22267 3721
spec 25039 112 25040
spec 25028 5 25041
refl 25019
law 25043
subst 25020 25019 25015 25042 25044
imp 7414 89
* 23167 24970
= 23193 25047
imp 25048 89
all 25049
imp 25050 89
* 22543 240
s 25052
= 25009 25053
imp 25054 89
all 25055
imp 25056 89
* 25053 5
= 25009 25058
imp 25059 89
all 25060
imp 25061 89
imp 25057 25062
= 23117 17
imp 25064 89
all 25065
imp 25066 89
= 23117 69
imp 25068 89
all 25069
imp 25070 89
imp 25067 25071
all 25072
* 193 457
s 25074
spec 612 25075 3721
spec 25073 22884 25076
spec 25063 25014 25077
= 24984 25053
imp 25079 89
all 25080
imp 25081 89
imp 3149 25082
spec 25083 1 3721
spec 210 1 3721
spec 209 127 25085
spec 615 1 3721
spec 614 127 25087
mp 24968 25088 3721
mp 5540 25086 25089
mp 25046 25090 3721
mp 3088 25084 25091
mp 23197 25078 25092
mp 25051 3721 25093
intro 25094
* 22543 112
s 25096
* 25053 25097
= 24984 25098
imp 25099 89
all 25100
imp 25101 89
subst 5014 1 127 3721 5126
* 458 902
s 25104
* 25105 1
= 25106 5
imp 25107 89
all 25108
imp 25109 89
* 25014 22884
= 1 25047
* 23167 1
* 1 23167
= 25113 25114
spec 66 22884 3721
spec 25115 25014 25116
refl 25015
law 25118
subst 25112 25015 25111 25117 25119
* 21567 1
= 25121 24970
imp 25122 89
all 25123
imp 25124 89
= 25106 25097
imp 25126 89
all 25127
imp 25128 89
* 25097 5
= 25106 25130
imp 25131 89
all 25132
imp 25133 89
imp 25129 25134
* 1022 935
s 25136
* 25137 1
= 25138 17
imp 25139 89
all 25140
imp 25141 89
= 25138 69
imp 25143 89
all 25144
imp 25145 89
imp 25142 25146
all 25147
spec 612 21538 3721
spec 25148 25014 25149
spec 25135 22884 25150
* 21538 17
= 25152 25014
spec 25123 17 3721
mp 25153 25154 3721
intro 25155
mp 25125 25151 25156
subst 25110 25111 25015 25120 25157
subst 25102 127 1 25103 25158
mp 25051 3721 25159
intro 25160
mp 25046 25095 25161
intro 25162
dne 25163
subst 25013 25015 25019 25045 25164
intro 25165
gen 25166
mp 25005 25008 25167
intro 25168
mp 24995 3721 25169
intro 25170
gen 25171
mp 24896 3721 25172
intro 25173
dne 25174
mp 24979 3721 25175
intro 25176
gen 25177
mp 24899 24964 25178
intro 25179
dne 25180
mp 24892 3721 25181
intro 25182
gen 25183
mp 24825 24881 25184
intro 25185
dne 25186
intro 25187
intro 25188
gen 25189
mp 24840 24877 25190
mp 24828 24832 25191
intro 25192
intro 25193
gen 25194
gen 25195
mp 745 24821 25196
intro 25197
s 148
* 17 25199
+ 25200 5
* 112 25201
s 25202
= 25203 1
* 17 17
* 5 25205
* 1 25206
+ 9737 6175
+ 25207 25208
+ 51 25209
s 657
* 25211 25199
= 1 25212
= 25212 1
+ 51 6175
+ 51 9737
* 25215 25216
+ 51 6185
+ 51 2711
* 25218 25219
= 25220 1
+ 25207 6175
+ 25216 25222
* 5 23992
+ 25224 6185
+ 25219 25225
= 25226 1
+ 9737 25222
+ 51 25228
+ 2711 25225
+ 51 25230
= 25231 428
+ 25224 1
+ 2711 25233
+ 25224 9753
= 25234 25235
+ 9105 8
+ 5 10932
= 25237 25238
all 25239
spec 34 9737 3721
spec 25240 25207 25241
spec 25236 6175 25242
refl 25229
law 25244
subst 25232 25228 25209 25243 25245
+ 25219 1
+ 51 9753
= 25247 25248
spec 4138 9737 4139
spec 25249 25222 25250
subst 25227 25229 25210 25246 25251
* 51 25216
* 6175 25216
+ 25253 25254
* 51 25219
* 6185 25219
+ 25256 25257
= 25258 1
+ 25216 25254
+ 25219 25257
= 25261 25247
= 25257 1
+ 6175 25207
+ 1 6185
= 6190 25265
spec 15 6175 3721
spec 25266 25207 25267
* 6175 9737
+ 24248 25269
* 6185 51
* 6185 2711
+ 25271 25272
= 25273 1
+ 6175 25269
+ 6185 25272
= 25276 6190
= 25272 1
* 1 25205
* 5 25279
* 5 23991
* 17 25281
= 25282 1
* 64 25205
spec 17389 25205 17390
* 59 25205
* 69 23991
* 1 23991
= 25287 25288
refl 25286
law 25290
subst 25289 59 64 17425 25291
= 1 25287
spec 84 25205 17430
subst 25293 25286 25280 25294 25291
subst 25283 25286 25284 25292 25295
subst 25283 25284 25207 25285 25296
* 17 9737
* 5 25298
* 112 2711
* 17 25300
= 25301 70
= 25300 1
* 9737 17
spec 9759 17 9761
* 70 17
* 148 112
= 25307 2648
refl 25306
law 25309
subst 25308 70 9737 9766 25310
= 1 25307
spec 9115 17 9771
subst 25312 25306 25298 25313 25310
subst 25303 25306 25304 25311 25314
subst 25303 25304 25279 25305 25315
refl 25299
law 25317
subst 25302 25298 25279 25316 25318
spec 9112 9737 9118
subst 25278 25299 25280 25319 25320
subst 25278 25280 25207 25297 25321
refl 25275
law 25323
subst 25277 25269 25207 25322 25324
+ 1 25272
= 25273 25326
spec 53 6175 3721
refl 25270
law 25329
subst 25327 24248 6175 25328 25330
subst 25274 25275 25264 25325 25331
* 6185 428
+ 25271 9110
= 25333 25334
* 7208 8
* 7208 5
+ 25337 11565
= 25336 25338
all 25339
spec 74 6175 3721
spec 25340 51 25341
spec 25335 9737 25342
subst 25263 25270 25264 25332 25343
subst 25263 25264 25222 25268 25344
refl 25260
law 25346
subst 25262 25254 25222 25345 25347
+ 1 25257
= 25258 25349
= 25256 1
* 51 9737
+ 19479 25352
* 51 2711
+ 19479 25354
= 25355 1
+ 51 25352
+ 51 25354
= 25358 428
spec 56 9737 3721
refl 25357
law 25361
subst 25359 25352 9737 25360 25362
+ 1 25354
= 25355 25364
refl 25353
law 25366
subst 25365 19479 51 19559 25367
subst 25356 25357 25216 25363 25368
* 51 428
+ 19479 55
= 25370 25371
spec 17326 51 17327
spec 25372 9737 25373
subst 25351 25353 25216 25369 25374
refl 25255
law 25376
subst 25350 25253 25216 25375 25377
subst 25259 25260 25223 25348 25378
* 25218 1
+ 55 9110
= 25380 25381
spec 9904 6175 9905
spec 25382 25216 25383
subst 25221 25255 25223 25379 25384
subst 25221 25223 25210 25252 25385
* 25215 706
* 25218 25199
= 25388 25380
= 25199 1
+ 9737 51
+ 1 2711
= 9753 25392
spec 15 9737 3721
spec 25393 51 25394
s 9737
+ 2711 51
= 1 25397
= 25397 1
+ 9737 0
s 25400
+ 2711 0
s 25402
= 25403 193
add0 9737
law 25405
refl 25401
law 25407
subst 25404 25400 9737 25406 25408
addS 9737 0
law 25410
subst 25399 25401 25396 25409 25411
refl 25391
law 25413
subst 25398 25391 25396 25412 25414
= 25199 193
refl 706
law 25417
subst 25416 70 9737 9766 25418
subst 25390 25396 25391 25415 25419
subst 25390 25391 25216 25395 25420
refl 25387
law 25422
subst 25389 706 25216 25421 25423
* 1 25199
= 25212 25425
= 25211 1
+ 6175 51
spec 25266 51 25267
s 6175
+ 6185 51
= 1 25431
= 25431 1
+ 6175 0
s 25434
+ 6185 0
s 25436
= 25437 193
add0 6175
law 25439
refl 25435
law 25441
subst 25438 25434 6175 25440 25442
addS 6175 0
law 25444
subst 25433 25435 25430 25443 25445
refl 25428
law 25447
subst 25432 25428 25430 25446 25448
= 25211 193
refl 711
law 25451
subst 25450 69 6175 9125 25452
subst 25427 25430 25428 25449 25453
subst 25427 25428 25215 25429 25454
refl 712
law 25456
subst 25426 711 25215 25455 25457
subst 25214 25387 25217 25424 25458
subst 25214 25217 25210 25386 25459
subst 25213 712 25210 25460 25457
+ 25209 51
+ 2711 6185
+ 25224 25463
+ 25464 51
= 25465 1
+ 51 25208
+ 25207 25467
+ 25224 428
+ 51 25233
= 25469 25470
* 17 24012
+ 25472 8
+ 25472 1
+ 5 25474
= 25473 25475
all 25476
spec 34 25207 3721
spec 25477 51 25478
spec 25471 25208 25479
+ 25208 51
+ 25207 25481
+ 25463 51
+ 25224 25483
= 25484 25233
= 25483 1
+ 9737 25215
+ 2711 428
= 25488 25248
spec 25240 51 25241
spec 25489 6175 25490
+ 9737 25428
+ 2711 25431
= 25493 9753
refl 25492
law 25495
subst 25494 25428 25215 25429 25496
+ 25463 1
+ 2711 6190
= 25498 25499
+ 9105 5
+ 25501 1
= 25502 25237
all 25503
spec 23 9737 3721
spec 25504 6175 25505
spec 25500 51 25506
subst 25486 25492 25487 25497 25507
subst 25486 25487 25467 25491 25508
refl 25482
law 25510
subst 25485 25481 25467 25509 25511
+ 25464 1
+ 25224 25498
= 25513 25514
+ 25472 5
+ 25516 1
= 25517 25473
all 25518
spec 23 25207 3721
spec 25519 25208 25520
spec 25515 51 25521
subst 25466 25482 25468 25512 25522
subst 25466 25468 25210 25480 25523
s 25209
= 1 25465
+ 25209 0
s 25527
+ 25464 0
s 25529
= 25530 193
add0 25209
law 25532
refl 25528
law 25534
subst 25531 25527 25209 25533 25535
addS 25209 0
law 25537
subst 25466 25528 25525 25536 25538
refl 25462
law 25540
subst 25526 25462 25525 25539 25541
= 25203 193
= 25202 1
* 1 6175
+ 25545 5
+ 1 25546
* 17 25547
* 5 6185
+ 25549 17
+ 5 25550
* 112 25551
= 25552 1
* 17 25546
+ 70 25554
* 112 25550
+ 148 25556
= 25557 1
+ 9737 25554
+ 2711 25556
= 25560 9753
= 25556 1
* 17 25545
+ 25563 69
* 112 25549
+ 25565 657
= 25566 1
+ 25207 69
+ 25224 657
= 25569 25233
refl 25568
law 25571
subst 25570 69 6175 9125 25572
+ 1 657
= 25566 25574
= 25565 1
* 17 6175
* 1 25577
* 5 24599
= 25579 59
= 24599 1
* 6175 17
spec 9112 17 9118
* 69 17
= 24605 2648
refl 25584
law 25586
subst 25585 69 6175 9125 25587
= 1 24605
spec 9132 17 9139
subst 25589 25584 25577 25590 25587
subst 25581 25584 25582 25588 25591
subst 25581 25582 25206 25583 25592
refl 25578
law 25594
subst 25580 25577 25206 25593 25595
* 9737 6175
spec 9759 6175 9761
* 70 6175
* 148 6185
= 25600 23990
refl 25599
law 25602
subst 25601 70 9737 9766 25603
= 1 25600
spec 9115 6175 9771
subst 25605 25599 25563 25606 25603
subst 25576 25599 25597 25604 25607
subst 25576 25597 25578 25598 25608
subst 25576 25578 25207 25596 25609
refl 25564
law 25611
subst 25575 25563 25207 25610 25612
subst 25567 25568 25222 25573 25613
+ 25549 1
* 112 25615
+ 25565 601
= 25616 25617
spec 9791 25545 9792
spec 25618 5 25619
subst 25562 25564 25222 25614 25620
refl 25559
law 25622
subst 25561 25554 25222 25621 25623
+ 1 25556
= 25557 25625
refl 25555
law 25627
subst 25626 70 9737 9766 25628
subst 25558 25559 25228 25624 25629
spec 9787 25546 9793
subst 25553 25555 25228 25630 25631
subst 25553 25228 25209 25243 25632
= 25202 601
= 25201 1
+ 25546 1
+ 25550 5
= 25637 1
+ 25545 13
+ 25549 8
+ 5 25615
= 25640 25641
* 17 7208
+ 25643 8
+ 25643 1
+ 5 25645
= 25644 25646
all 25647
spec 34 25545 3721
spec 25648 1 25649
spec 25642 5 25650
+ 25545 8
+ 25549 18
= 25653 25615
refl 25652
law 25655
subst 25654 8 13 23599 25656
+ 25550 1
+ 25549 25
= 25658 25659
+ 25643 5
+ 25661 1
= 25662 25644
all 25663
spec 23 25545 3721
spec 25664 5 25665
spec 25660 1 25666
subst 25638 25652 25639 25657 25667
subst 25638 25639 25547 25651 25668
= 25201 13
= 25200 1
* 5 25216
* 17 25219
= 25673 1
+ 5 25545
spec 22793 25545 22794
* 5 9737
+ 9802 25677
* 17 2711
+ 10266 25679
= 25680 1
+ 5 25677
+ 17 25679
= 25683 25
= 25679 1
* 64 17
spec 17389 17 17390
* 59 17
* 69 112
= 25689 2648
refl 25688
law 25691
subst 25690 59 64 17425 25692
= 1 25689
spec 84 17 17430
subst 25694 25688 25677 25695 25692
subst 25685 25688 25686 25693 25696
subst 25685 25686 25545 25687 25697
refl 25682
law 25699
subst 25684 25677 25545 25698 25700
+ 1 25679
= 25680 25702
refl 25678
law 25704
subst 25703 9802 5 10959 25705
subst 25681 25682 25675 25701 25706
spec 10965 9737 10968
subst 25674 25678 25675 25707 25708
subst 25674 25675 25546 25676 25709
= 25200 70
refl 707
law 25712
subst 25711 706 25216 25421 25713
subst 25671 25672 25546 25710 25714
refl 708
law 25716
subst 25670 707 25546 25715 25717
subst 25635 25636 25547 25669 25718
refl 709
law 25720
subst 25634 708 25547 25719 25721
subst 25544 25548 25209 25633 25722
refl 710
law 25724
subst 25543 709 25209 25723 25725
subst 25204 25525 25462 25542 25726
subst 25204 25462 25210 25524 25727
subst 25204 25210 712 25461 25728
gen 25729
gen 25730
gen 25731
mp 716 25198 25732
intro 25733
* 18892 5
* 21538 1
s 25736
= 25735 25737
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
all 25742
imp 25743 89
= 58 240
imp 25745 89
all 25746
spec 22264 193 3721
spec 432 1 3721
mp 432 25748 25749
imp 848 186
imp 5401 25751
spec 24863 17 24864
spec 25752 112 25753
+ 193 5
= 25755 17
spec 725 5 3721
+ 6 17
= 25758 1
+ 51 13
+ 168 5
= 1 25761
= 25761 1
+ 4350 5
= 25764 1
+ 51 18
= 25766 428
refl 4136
law 25768
subst 25767 8 13 23599 25769
+ 4350 1
+ 51 25
= 25771 25772
spec 4138 5 4139
spec 25773 1 25774
subst 25765 4136 25760 25770 25775
= 25761 13
= 168 1
+ 5 51
spec 22793 51 22794
= 1 13541
= 13541 1
s 13623
= 13546 193
refl 25783
law 25785
subst 25784 13623 5 15355 25786
addS 5 0
law 25788
subst 25782 25783 6 25787 25789
refl 25779
law 25791
subst 25781 25779 6 25790 25792
subst 25778 25779 4134 25780 25793
refl 7
law 25795
subst 25777 6 4134 25794 25796
subst 25763 4135 25760 25776 25797
subst 25762 7 25760 25798 25796
+ 428 5
spec 4138 1 4139
spec 4137 5 25801
= 25758 42
= 6 1
spec 14 51 8649
= 1 25779
= 25779 1
s 13615
= 25783 193
refl 25808
law 25810
subst 25809 13615 1 13630 25811
addS 1 0
law 25813
subst 25807 25808 193 25812 25814
refl 19585
law 25816
subst 25806 19585 193 25815 25817
subst 25804 19585 428 25805 25818
refl 25755
law 25820
subst 25803 193 428 25819 25821
subst 25759 25800 25760 25802 25822
subst 25759 25760 7 25799 25823
subst 25759 7 17 3721 25824
mp 25756 25757 25825
intro 25826
mp 727 25754 25827
mp 1311 25828 3721
mp 2906 25750 25829
* 22406 5
s 25121
= 25831 25832
imp 25833 89
all 25834
imp 25835 89
imp 25836 89
all 25837
imp 25838 89
* 18892 1
* 18891 18891
* 18891 25841
s 25842
= 25840 25843
imp 25844 89
all 25845
= 428 18891
imp 25847 89
all 25848
imp 25849 89
spec 655 684 3721
spec 21053 240 21054
mp 21043 25852 21056
mp 22311 25853 3721
mp 25850 25851 25854
* 241 902
s 25856
* 25857 5
s 25106
= 25858 25859
imp 25860 89
all 25861
imp 25862 89
imp 25863 89
all 25864
imp 25865 89
* 238 22405
* 10220 25867
+ 25868 5
* 22406 25869
= 25870 25832
imp 25871 89
all 25872
imp 25873 89
* 261 18891
* 2369 25875
+ 25876 1
spec 25864 25877 3721
* 18892 25877
* 21538 25876
s 25880
= 25879 25881
spec 25872 25876 3721
= 25870 1
* 18892 25876
+ 25885 25840
* 22406 25868
+ 25887 25831
= 25888 1
+ 25885 25843
* 22405 22405
* 22405 25891
s 25892
+ 25887 25893
= 25894 1
* 801 25876
s 25896
+ 25885 25897
* 21476 25868
s 25899
+ 25887 25900
= 25901 1
+ 18892 801
* 25903 25876
s 25904
+ 22406 21476
* 25906 25868
s 25907
* 1 25868
s 25909
= 25908 25910
= 1 21567
= 21567 1
+ 261 168
* 25914 457
s 25915
+ 238 261
* 25917 494
s 25918
= 25919 1
+ 18891 801
s 25921
= 1 25906
+ 22406 1
+ 22405 1
s 25925
= 25924 25926
spec 11 18891 3721
spec 25927 801 25928
refl 25903
law 25930
subst 25923 25903 25922 25929 25931
= 25919 193
* 25917 1
+ 249 266
= 25934 25935
+ 241 5
* 25937 1
+ 15464 59
= 25938 25939
all 25940
spec 80 261 3721
spec 25941 168 25942
spec 25936 457 25943
refl 25916
law 25945
subst 25933 25915 25921 25944 25946
subst 25920 25922 25903 25932 25947
s 7419
= 21567 25949
s 1975
= 1 25917
addS 261 17
law 25953
refl 25914
law 25955
subst 25952 25914 25951 25954 25956
= 241 193
+ 238 112
= 1 25959
refl 1975
law 25961
subst 25960 1975 127 3721 25962
refl 238
law 25964
subst 25958 127 1975 25963 25965
subst 23569 25951 25914 25957 25966
refl 21538
law 25968
subst 25950 238 25914 25967 25969
subst 25913 25916 25903 25948 25970
subst 25912 21538 25903 25971 25969
refl 25905
law 25973
subst 25911 25903 21538 25972 25974
+ 25885 25896
s 25976
+ 25887 25899
s 25978
= 25979 193
= 1 25907
* 25906 1
* 22406 1
* 21476 1
+ 25983 25984
= 25982 25985
+ 25857 5
* 25987 1
* 25857 1
+ 25989 59
= 25988 25990
all 25991
spec 80 18892 3721
spec 25992 801 25993
spec 25986 25876 25994
refl 25904
law 25996
subst 25981 25904 25976 25995 25997
refl 25977
law 25999
subst 25980 25976 25904 25998 26000
addS 25885 25896
law 26002
subst 25902 25977 25905 26001 26003
subst 25902 25905 25881 25975 26004
+ 25887 193
= 25894 26006
= 1 25899
= 25899 1
* 168 2369
* 457 25875
* 26010 26011
* 494 25867
* 1 26013
= 26014 25892
* 261 10220
= 1 26016
= 26016 1
* 261 377
* 238 21218
= 26020 249
refl 26019
law 26022
subst 26021 377 457 3721 26023
+ 25549 2711
+ 6175 26025
+ 5 26026
= 1 26020
= 26020 1
+ 5 6175
* 4118 26030
* 4120 10255
= 26032 1
+ 26030 26025
+ 10255 1
+ 17 6190
= 26035 26036
spec 10937 6175 10938
spec 26037 26025 26038
* 51 26030
* 112 26030
+ 26040 26041
* 51 10255
* 127 10255
+ 26043 26044
= 26045 1
+ 26030 26041
+ 10255 26044
= 26048 26035
= 26044 1
+ 2711 25549
= 10932 10957
spec 15 2711 3721
spec 26052 25549 26053
* 112 6175
+ 148 26055
* 127 6185
+ 146 26057
= 26058 1
+ 2711 26055
+ 9105 26057
= 26061 10932
= 26057 1
* 5 657
* 17 4923
= 26065 70
refl 26064
law 26067
subst 26066 657 6185 10349 26068
* 2711 17
* 9105 1
* 17 5012
= 26071 26072
spec 9116 112 9117
spec 26073 17 26074
* 148 17
* 146 112
= 26077 2648
refl 26076
law 26079
subst 26078 148 2711 24637 26080
= 1 26077
* 146 1
* 127 70
= 26083 26084
spec 17170 5 17171
spec 26085 17 26086
subst 26082 26076 26055 26087 26080
subst 26063 26076 26070 26081 26088
subst 26063 26070 26064 26075 26089
subst 26063 26064 25549 26069 26090
refl 26060
law 26092
subst 26062 26055 25549 26091 26093
+ 1 26057
= 26058 26095
refl 26056
law 26097
subst 26096 148 2711 24637 26098
subst 26059 26060 26051 26094 26099
* 127 25
+ 146 5012
= 26101 26102
* 240 8
+ 11319 8811
= 26104 26105
all 26106
spec 74 112 3721
spec 26107 5 26108
spec 26103 6175 26109
subst 26050 26056 26051 26100 26110
subst 26050 26051 26025 26054 26111
refl 26047
law 26113
subst 26049 26041 26025 26112 26114
+ 1 26044
= 26045 26116
= 26043 1
* 51 6175
+ 358 26119
+ 8255 24681
= 26121 1
+ 5 26119
+ 17 24681
= 26124 25
spec 56 6175 3721
refl 26123
law 26127
subst 26125 26119 6175 26126 26128
+ 1 24681
= 26121 26130
refl 26120
law 26132
subst 26131 358 5 17470 26133
subst 26122 26123 26030 26129 26134
spec 24701 6175 24702
subst 26118 26120 26030 26135 26136
refl 26042
law 26138
subst 26117 26040 26030 26137 26139
subst 26046 26047 26034 26115 26140
spec 24792 26030 24793
subst 26033 26042 26034 26141 26142
subst 26033 26034 26027 26039 26143
* 4118 377
* 4120 21218
= 26146 24790
= 21218 1
* 4350 5
* 4118 17
= 26150 1
+ 358 69
+ 8255 657
= 26153 1
+ 5 69
+ 17 657
= 26156 25
refl 26155
law 26158
subst 26157 69 6175 9125 26159
= 26153 25574
refl 26152
law 26162
subst 26161 358 5 17470 26163
subst 26154 26155 26030 26160 26164
= 24771 24774
spec 9904 17 9905
spec 26166 5 26167
subst 26151 26152 26030 26165 26168
= 21218 9737
refl 377
law 26171
subst 26170 168 4350 13559 26172
subst 26148 26149 26030 26169 26173
refl 26145
law 26175
subst 26147 377 26030 26174 26176
* 1 21218
= 26020 26178
subst 26179 261 4118 10302 26023
subst 26029 26145 26031 26177 26180
subst 26029 26031 26027 26144 26181
subst 26028 26019 26027 26182 26023
* 4350 10928
* 4118 10930
= 26185 1
+ 6175 25549
+ 10928 26187
+ 6185 25643
+ 10930 26189
= 26190 1
+ 2711 26187
+ 5 26192
+ 9105 26189
+ 17 26194
= 26195 25
= 26194 1
+ 6175 26051
+ 9105 25643
+ 6185 26199
= 26200 6190
refl 26198
law 26202
subst 26201 26051 26025 26054 26203
+ 9105 6190
+ 6185 10932
= 26205 26206
+ 1854 8
+ 1854 1
+ 5 26209
= 26208 26210
all 26211
spec 34 2711 3721
spec 26212 6175 26213
spec 26207 25549 26214
subst 26197 26198 26026 26204 26215
refl 26193
law 26217
subst 26196 26192 26026 26216 26218
spec 10934 26187 10939
subst 26191 26193 26027 26219 26220
* 51 10928
* 17 10928
+ 26222 26223
* 51 10930
* 112 10930
+ 26225 26226
= 26227 1
+ 10928 26223
+ 10930 26226
= 26230 10931
= 26226 1
+ 69 25679
* 112 9105
+ 657 26234
= 26235 1
+ 6175 25679
+ 6185 26234
= 26238 6190
= 26234 1
* 6175 112
spec 9112 112 9118
* 657 127
= 26243 7937
refl 25689
law 26245
subst 26244 69 6175 9125 26246
= 1 26243
spec 9132 112 9139
subst 26248 25689 25679 26249 26246
subst 26240 25689 26241 26247 26250
subst 26240 26241 25549 26242 26251
refl 26237
law 26253
subst 26239 25679 25549 26252 26254
+ 1 26234
= 26235 26256
refl 26233
law 26258
subst 26257 69 6175 9125 26259
subst 26236 26237 26187 26255 26260
* 112 25
+ 657 601
= 26262 26263
spec 9791 5 9792
spec 26264 2711 26265
subst 26232 26233 26187 26261 26266
refl 26229
law 26268
subst 26231 26223 26187 26267 26269
+ 1 26226
= 26227 26271
= 26225 1
+ 358 25354
* 51 9105
+ 8255 26275
= 26276 1
+ 5 25354
+ 17 26275
= 26279 25
spec 56 2711 3721
refl 26278
law 26282
subst 26280 25354 2711 26281 26283
+ 1 26275
= 26276 26285
refl 26274
law 26287
subst 26286 358 5 17470 26288
subst 26277 26278 10928 26284 26289
spec 24701 2711 24702
subst 26273 26274 10928 26290 26291
refl 26224
law 26293
subst 26272 26222 10928 26292 26294
subst 26228 26229 26188 26270 26295
spec 26166 10928 26167
subst 26186 26224 26188 26296 26297
subst 26186 26188 26027 26221 26298
* 4350 2369
* 4118 10220
= 26301 24771
= 10220 1
* 4118 5
* 4120 17
= 26305 1
+ 358 148
+ 8255 146
= 26308 1
+ 5 148
+ 17 146
= 26311 25
refl 26310
law 26313
subst 26312 148 2711 24637 26314
+ 1 146
= 26308 26316
refl 26307
law 26318
subst 26317 358 5 17470 26319
subst 26309 26310 10928 26315 26320
spec 24792 5 24793
subst 26306 26307 10928 26321 26322
= 10220 9737
refl 2369
law 26325
subst 26324 261 4118 10302 26326
subst 26303 26304 10928 26323 26327
refl 26300
law 26329
subst 26302 2369 10928 26328 26330
* 1 10220
= 26016 26332
refl 26010
law 26334
subst 26333 168 4350 13559 26335
subst 26018 26300 26184 26331 26336
subst 26018 26184 26027 26299 26337
subst 26018 26027 26019 26183 26338
subst 26018 26019 18891 26024 26339
subst 26017 26010 18891 26340 26335
* 22405 1
= 26342 25892
= 1 26013
= 26013 1
* 457 261
* 26346 18891
* 494 238
* 26348 22405
* 1 22405
= 26349 26350
spec 7420 261 7421
refl 26347
law 26353
subst 26351 26346 18891 26352 26354
= 1 26349
* 26348 1
* 494 249
= 26357 26358
spec 13226 261 13227
spec 26359 18891 26360
subst 26356 26347 26011 26361 26354
subst 26345 26347 25841 26355 26362
refl 26011
law 26364
subst 26344 26011 25841 26363 26365
refl 25842
law 26367
subst 26343 25841 26011 26366 26368
subst 26015 18891 26010 26341 26369
* 10220 1
* 21476 26371
* 26016 7418
= 26372 26373
* 21522 59
* 246 11349
= 26375 26376
all 26377
* 8169 59
* 502 70
= 26379 26380
all 26381
all 26382
spec 663 168 3721
spec 26383 457 26384
spec 26378 2369 26385
spec 26374 25875 26386
subst 26009 26012 25842 26370 26387
refl 25896
law 26389
subst 26008 25896 25842 26388 26390
refl 25890
law 26392
subst 26007 25842 25896 26391 26393
subst 25895 25898 25881 26005 26394
+ 25887 1
= 25888 26396
refl 25886
law 26398
subst 26397 25840 25843 3721 26399
subst 25889 25890 25881 26395 26400
+ 25868 1
* 22406 26402
+ 25887 25983
= 26403 26404
* 25857 8
+ 25858 25989
= 26406 26407
all 26408
spec 74 18892 3721
spec 26409 25876 26410
spec 26405 1 26411
subst 25884 25886 25881 26401 26412
mp 25882 25883 26413
intro 26414
mp 25874 25878 26415
intro 26416
mp 25866 3721 26417
intro 26418
gen 26419
mp 25846 25855 26420
intro 26421
dne 26422
mp 25839 3721 26423
intro 26424
gen 26425
mp 25747 25830 26426
intro 26427
dne 26428
mp 25744 3721 26429
intro 26430
gen 26431
mp 233 3721 26432
intro 26433
dne 26434
intro 26435
intro 26436
intro 26437
intro 26438
gen 26439
gen 26440
gen 26441
gen 26442
mp 705 25734 26443
intro 26444
* 4923 69
= 26446 1
* 112 83
* 112 69
* 127 26449
= 26450 1
* 112 17388
* 146 148
= 1 26453
spec 26085 70 26086
refl 659
law 26456
subst 26454 659 26452 26455 26457
= 26450 5012
= 26449 1
* 17 148
= 1 26461
= 26461 1
= 26461 70
refl 17388
law 26465
subst 26464 70 9737 9766 26466
subst 26463 25677 25545 25698 26467
subst 26462 17388 25545 26468 26466
* 17 64
= 26055 1
* 1 69
= 26064 59
refl 26472
law 26474
subst 26473 69 6175 9125 26475
* 9737 5
spec 9759 5 9761
* 70 5
= 26076 9737
refl 26479
law 26481
subst 26480 70 9737 9766 26482
= 1 26076
spec 9115 5 9771
subst 26484 26479 26470 26485 26482
subst 26471 26479 26477 26483 26486
subst 26471 26477 26472 26478 26487
subst 26471 26472 25545 26476 26488
= 26449 601
refl 83
law 26491
subst 26490 59 64 17425 26492
subst 26460 26470 25545 26489 26493
subst 26460 25545 17388 26469 26494
refl 26448
law 26496
subst 26459 83 17388 26495 26497
subst 26451 26452 659 26458 26498
spec 24614 59 24615
subst 26447 26448 659 26499 26500
gen 26501
gen 26502
gen 26503
gen 26504
mp 664 26445 26505
intro 26506
spec 646 1 3721
mp 592 26508 3721
* 17 25205
s 26510
= 529 26511
imp 26512 89
all 26513
imp 26514 89
s 59
* 6 26516
= 26517 650
spec 26513 26516 3721
s 64
* 193 26520
* 1 1
* 1 26522
s 26523
= 26521 26524
subst 4925 5 193 3721 5010
* 6 5
s 26527
* 19124 26528
= 26529 1
+ 26522 26523
+ 26522 26531
+ 26522 26532
+ 1 26533
+ 1 26534
+ 1 26535
+ 51 26536
+ 51 26537
* 193 193
* 193 26539
s 26540
* 6 6
* 6 26542
s 26543
= 1 26544
= 26544 1
+ 26537 51
+ 648 649
+ 648 26548
+ 648 26549
+ 5 26550
+ 5 26551
+ 5 26552
+ 51 26553
+ 26554 51
= 26555 1
+ 26536 51
+ 51 26557
+ 26553 51
+ 51 26559
= 26560 428
= 26559 1
+ 51 26535
+ 1 26563
spec 10384 26535 10386
+ 26535 51
+ 1 26566
+ 26552 51
+ 5 26568
= 26569 8
= 26568 1
+ 51 26534
+ 1 26572
spec 10384 26534 10386
+ 26534 51
+ 1 26575
+ 26551 51
+ 5 26577
= 26578 8
= 26577 1
+ 51 26533
+ 1 26581
spec 10384 26533 10386
+ 26533 51
+ 1 26584
+ 26550 51
+ 5 26586
= 26587 8
= 26586 1
+ 51 26532
+ 26522 26590
+ 648 428
+ 648 1
+ 51 26593
= 26592 26594
+ 25205 8
+ 25205 1
+ 5 26597
= 26596 26598
all 26599
spec 34 26522 3721
spec 26600 51 26601
spec 26595 26532 26602
+ 26532 51
+ 26522 26604
+ 26549 51
+ 648 26606
= 26607 26593
= 26606 1
+ 51 26531
+ 26522 26610
spec 26595 26531 26602
+ 26531 51
+ 26522 26613
+ 26548 51
+ 648 26615
= 26616 26593
= 26615 1
+ 51 26523
+ 26522 26619
spec 26595 26523 26602
+ 26523 51
+ 26522 26622
+ 649 51
+ 648 26624
= 26625 26593
+ 649 1
+ 1 649
= 26627 26628
spec 15 26523 3721
spec 26629 51 26630
refl 26623
law 26632
subst 26626 26622 26619 26631 26633
+ 26548 1
+ 648 26627
= 26635 26636
+ 25205 5
+ 26638 1
= 26639 26596
all 26640
spec 23 26522 3721
spec 26641 26523 26642
spec 26637 51 26643
subst 26618 26623 26620 26634 26644
subst 26618 26620 26610 26621 26645
refl 26614
law 26647
subst 26617 26613 26610 26646 26648
+ 26549 1
+ 648 26635
= 26650 26651
spec 26641 26531 26642
spec 26652 51 26653
subst 26609 26614 26611 26649 26654
subst 26609 26611 26590 26612 26655
refl 26605
law 26657
subst 26608 26604 26590 26656 26658
+ 26550 1
+ 648 26650
= 26660 26661
spec 26641 26532 26642
spec 26662 51 26663
subst 26589 26605 26591 26659 26664
subst 26589 26591 26581 26603 26665
refl 26585
law 26667
subst 26588 26584 26581 26666 26668
+ 26551 1
+ 5 26660
= 26670 26671
spec 22 26533 10396
spec 26672 51 26673
subst 26580 26585 26582 26669 26674
subst 26580 26582 26572 26583 26675
refl 26576
law 26677
subst 26579 26575 26572 26676 26678
+ 26552 1
+ 5 26670
= 26680 26681
spec 22 26534 10396
spec 26682 51 26683
subst 26571 26576 26573 26679 26684
subst 26571 26573 26563 26574 26685
refl 26567
law 26687
subst 26570 26566 26563 26686 26688
+ 26553 1
+ 5 26680
= 26690 26691
spec 22 26535 10396
spec 26692 51 26693
subst 26562 26567 26564 26689 26694
subst 26562 26564 26537 26565 26695
refl 26558
law 26697
subst 26561 26557 26537 26696 26698
+ 26554 1
+ 51 26690
= 26700 26701
spec 4138 26536 4139
spec 26702 51 26703
subst 26556 26558 26538 26699 26704
s 26537
= 1 26555
+ 26537 0
s 26708
+ 26554 0
s 26710
= 26711 193
add0 26537
law 26713
refl 26709
law 26715
subst 26712 26708 26537 26714 26716
addS 26537 0
law 26718
subst 26556 26709 26706 26717 26719
refl 26547
law 26721
subst 26707 26547 26706 26720 26722
= 26544 193
= 26543 1
+ 1 26522
+ 1 26726
+ 51 26727
* 428 26728
+ 5 648
+ 5 26730
+ 51 26731
* 4134 26732
= 26733 1
+ 1 26532
+ 26728 26735
+ 5 26549
+ 26732 26737
= 26738 1
+ 26727 26735
+ 51 26740
+ 26731 26737
+ 51 26742
= 26743 428
= 26742 1
+ 26726 26735
+ 1 26746
+ 26730 26737
+ 5 26748
= 26749 8
= 26748 1
+ 26522 26735
+ 1 26752
+ 648 26737
+ 5 26754
= 26755 8
+ 648 8
+ 5 26593
= 26757 26758
spec 26600 1 26601
spec 26759 26532 26760
refl 26753
law 26762
subst 26756 26752 26534 26761 26763
+ 26730 1
= 26765 26758
spec 22 26522 10396
spec 26766 26735 26767
subst 26751 26753 26535 26764 26768
refl 26747
law 26770
subst 26750 26746 26535 26769 26771
+ 26731 1
+ 5 26765
= 26773 26774
spec 22 26726 10396
spec 26775 26735 26776
subst 26745 26747 26536 26772 26777
refl 26741
law 26779
subst 26744 26740 26536 26778 26780
+ 26732 1
+ 51 26773
= 26782 26783
spec 4138 26727 4139
spec 26784 26735 26785
subst 26739 26741 26537 26781 26786
* 51 26728
* 1 26728
+ 26788 26789
* 51 26732
* 5 26732
+ 26791 26792
= 26793 1
+ 26728 26789
+ 26732 26792
= 26796 26782
= 26792 1
* 1 26727
+ 52 26799
* 5 26731
+ 9802 26801
= 26802 1
+ 1 26799
+ 5 26801
= 26805 8
= 26801 1
* 1 26726
+ 26522 26808
* 5 26730
+ 648 26810
= 26811 26593
* 5 8
+ 648 59
= 26813 26814
spec 73 1 9813
spec 26815 26522 26816
refl 26809
law 26818
subst 26812 26808 26531 26817 26819
spec 26815 26726 26816
subst 26807 26809 26532 26820 26821
refl 26804
law 26823
subst 26806 26799 26532 26822 26824
+ 1 26801
= 26802 26826
refl 26800
law 26828
subst 26827 52 1 9806 26829
subst 26803 26804 26735 26825 26830
spec 9812 26727 9814
subst 26798 26800 26735 26831 26832
refl 26795
law 26834
subst 26797 26789 26735 26833 26835
+ 1 26792
= 26793 26837
= 26791 1
* 51 26727
+ 19479 26840
* 51 26731
+ 19479 26842
= 26843 1
+ 51 26840
+ 51 26842
= 26846 428
= 26842 1
* 51 26726
+ 55 26849
* 51 26730
+ 358 26851
= 26852 1
+ 1 26849
+ 5 26851
= 26855 8
= 26851 1
* 51 26522
+ 55 26858
* 51 648
+ 358 26860
= 26861 1
+ 1 26858
+ 5 26860
= 26864 8
spec 56 26522 3721
refl 26863
law 26867
subst 26865 26858 26522 26866 26868
+ 1 26860
= 26861 26870
refl 26859
law 26872
subst 26871 55 1 17840 26873
subst 26862 26863 26726 26869 26874
spec 17326 1 17327
spec 17325 26522 26876
subst 26857 26859 26726 26875 26877
refl 26854
law 26879
subst 26856 26849 26726 26878 26880
+ 1 26851
= 26852 26882
refl 26850
law 26884
subst 26883 55 1 17840 26885
subst 26853 26854 26727 26881 26886
spec 17325 26726 26876
subst 26848 26850 26727 26887 26888
refl 26845
law 26890
subst 26847 26840 26727 26889 26891
+ 1 26842
= 26843 26893
refl 26841
law 26895
subst 26894 19479 51 19559 26896
subst 26844 26845 26728 26892 26897
spec 25372 26727 25373
subst 26839 26841 26728 26898 26899
refl 26790
law 26901
subst 26838 26788 26728 26900 26902
subst 26794 26795 26736 26836 26903
spec 9904 1 9905
spec 9903 26728 26905
subst 26734 26790 26736 26904 26906
subst 26734 26736 26537 26787 26907
* 428 26539
* 4134 26542
= 26910 9901
= 26542 1
* 428 428
* 4134 4134
= 26914 1
+ 428 26726
spec 4137 26726 25801
* 1 428
+ 25370 26918
* 51 4134
* 5 4134
+ 26920 26921
= 26922 1
+ 428 26918
+ 4134 26921
= 26925 4135
= 26921 1
+ 52 26522
+ 9802 648
+ 1 648
= 26929 26930
refl 26928
law 26932
subst 26931 52 1 9806 26933
spec 9812 1 9814
subst 26927 26928 26726 26934 26935
refl 26924
law 26937
subst 26926 26918 26726 26936 26938
+ 1 26921
= 26922 26940
= 26920 1
+ 19479 358
= 26943 1
+ 51 55
+ 51 358
= 26946 428
refl 26945
law 26948
subst 26947 55 1 17840 26949
+ 1 358
= 26943 26951
refl 25371
law 26953
subst 26952 19479 51 19559 26954
subst 26944 26945 428 26950 26955
spec 25372 1 25373
subst 26942 25371 428 26956 26957
refl 26919
law 26959
subst 26941 25370 428 26958 26960
subst 26923 26924 26916 26939 26961
spec 9903 428 26905
subst 26915 26919 26916 26962 26963
subst 26915 26916 26728 26917 26964
* 428 193
* 4134 6
= 26967 9901
refl 26966
law 26969
subst 26968 193 428 25819 26970
* 1 6
= 26542 26972
refl 26539
law 26974
subst 26973 193 428 25819 26975
subst 26912 26966 26913 26971 26976
subst 26912 26913 26728 26965 26977
refl 26909
law 26979
subst 26911 26539 26728 26978 26980
* 1 26542
= 26543 26982
refl 26540
law 26984
subst 26983 193 428 25819 26985
subst 26725 26909 26729 26981 26986
subst 26725 26729 26537 26908 26987
refl 26541
law 26989
subst 26724 26540 26537 26988 26990
subst 26546 26706 26547 26723 26991
subst 26546 26547 26538 26705 26992
subst 26545 26541 26538 26993 26990
+ 51 428
+ 51 26726
* 26995 26996
+ 51 4134
+ 51 26730
* 26998 26999
= 27000 1
+ 1 26735
+ 51 27002
+ 26996 27003
+ 5 26737
+ 51 27005
+ 26999 27006
= 27007 1
+ 26726 27003
+ 51 27009
+ 26730 27006
+ 51 27011
= 27012 428
= 27011 1
+ 26522 27003
+ 1 27015
+ 648 27006
+ 5 27017
= 27018 8
= 27017 1
+ 26522 27002
+ 51 27021
+ 648 27005
+ 51 27023
= 27024 428
= 27023 1
spec 26759 26735 26760
subst 27026 26753 26535 26764 27027
refl 27022
law 27029
subst 27025 27021 26535 27028 27030
spec 26595 27002 26602
subst 27020 27022 26563 27031 27032
refl 27016
law 27034
subst 27019 27015 26563 27033 27035
spec 26766 27003 26767
subst 27014 27016 26564 27036 27037
subst 27014 26564 26537 26565 27038
refl 27010
law 27040
subst 27013 27009 26537 27039 27041
+ 26999 1
+ 51 26765
= 27043 27044
spec 4138 26726 4139
spec 27045 27003 27046
subst 27008 27010 26538 27042 27047
* 51 26996
* 428 26996
+ 27049 27050
* 51 26999
* 4134 26999
+ 27052 27053
= 27054 1
+ 26996 27050
+ 26999 27053
= 27057 27043
= 27053 1
+ 1 26531
+ 26996 27060
+ 5 26548
+ 26999 27062
= 27063 1
+ 26726 27060
+ 51 27065
+ 26730 27062
+ 51 27067
= 27068 428
= 27067 1
+ 26522 27060
+ 1 27071
+ 648 27062
+ 5 27073
= 27074 8
spec 26759 26531 26760
refl 27072
law 27077
subst 27075 27071 26735 27076 27078
spec 26766 27060 26767
subst 27070 27072 27002 27079 27080
refl 27066
law 27082
subst 27069 27065 27002 27081 27083
spec 27045 27060 27046
subst 27064 27066 27003 27084 27085
* 1 26996
+ 27049 27087
* 5 26999
+ 27052 27089
= 27090 1
+ 26996 27087
+ 26999 27089
= 27093 27043
= 27089 1
+ 52 26808
+ 9802 26810
= 27097 1
+ 1 26808
+ 5 26810
= 27100 8
refl 27099
law 27102
subst 27101 26808 26531 26817 27103
+ 1 26810
= 27097 27105
refl 27096
law 27107
subst 27106 52 1 9806 27108
subst 27098 27099 27060 27104 27109
spec 9812 26726 9814
subst 27095 27096 27060 27110 27111
refl 27092
law 27113
subst 27094 27087 27060 27112 27114
+ 1 27089
= 27090 27116
= 27052 1
+ 19479 26849
+ 19479 26851
= 27120 1
+ 51 26849
+ 51 26851
= 27123 428
refl 27122
law 27125
subst 27124 26849 26726 26878 27126
= 27120 26882
refl 27119
law 27129
subst 27128 19479 51 19559 27130
subst 27121 27122 26996 27127 27131
spec 25372 26726 25373
subst 27118 27119 26996 27132 27133
refl 27088
law 27135
subst 27117 27049 26996 27134 27136
subst 27091 27092 27061 27115 27137
spec 9903 26996 26905
subst 27059 27088 27061 27138 27139
subst 27059 27061 27003 27086 27140
refl 27056
law 27142
subst 27058 27050 27003 27141 27143
+ 1 27053
= 27054 27145
refl 27051
law 27147
subst 27146 27049 26996 27134 27148
subst 27055 27056 27004 27144 27149
* 26998 1
+ 55 9901
= 27151 27152
spec 9904 428 9905
spec 27153 26996 27154
subst 27001 27051 27004 27150 27155
subst 27001 27004 26538 27048 27156
* 193 1
s 27158
* 26995 27159
* 26998 26528
= 27161 27151
= 26528 1
+ 26726 51
+ 26730 51
= 27165 1
+ 51 26522
+ 1 27167
spec 10384 26522 10386
+ 26522 51
+ 1 27170
+ 648 51
+ 5 27172
= 27173 8
= 26593 26930
spec 15 26522 3721
spec 27175 51 27176
refl 27171
law 27178
subst 27174 27170 27167 27177 27179
spec 26766 51 26767
subst 27166 27171 27168 27180 27181
subst 27166 27168 26996 27169 27182
s 26726
= 1 27165
+ 26726 0
s 27186
+ 26730 0
s 27188
= 27189 193
add0 26726
law 27191
refl 27187
law 27193
subst 27190 27186 26726 27192 27194
addS 26726 0
law 27196
subst 27166 27187 27184 27195 27197
refl 27164
law 27199
subst 27185 27164 27184 27198 27200
= 26528 193
= 26527 1
* 428 1
* 4134 5
= 27205 1
+ 55 26522
+ 358 648
= 27208 26930
refl 27207
law 27210
subst 27209 55 1 17840 27211
spec 9903 1 26905
subst 27206 27207 26726 27212 27213
= 26527 64
refl 27158
law 27216
subst 27215 193 428 25819 27217
subst 27203 27204 26726 27214 27218
refl 27159
law 27220
subst 27202 27158 26726 27219 27221
subst 27163 27184 27164 27201 27222
subst 27163 27164 26996 27183 27223
refl 27160
law 27225
subst 27162 27159 26996 27224 27226
* 1 26528
= 26529 27228
s 193
= 19124 1
+ 428 51
+ 4134 51
= 27233 1
+ 51 19585
+ 51 25779
= 27236 428
refl 27235
law 27238
subst 27237 19585 428 25805 27239
spec 4137 51 25801
subst 27234 27235 26995 27240 27241
s 428
= 1 27233
+ 428 0
s 27245
+ 4134 0
s 27247
= 27248 193
add0 428
law 27250
refl 27246
law 27252
subst 27249 27245 428 27251 27253
addS 428 0
law 27255
subst 27234 27246 27243 27254 27256
refl 27232
law 27258
subst 27244 27232 27243 27257 27259
= 19124 193
refl 27230
law 27262
subst 27261 193 428 25819 27263
subst 27231 27243 27232 27260 27264
subst 27231 27232 26995 27242 27265
* 27230 27159
refl 27267
law 27268
subst 27229 27230 26995 27266 27269
subst 26530 27160 26997 27227 27270
subst 26530 26997 26538 27157 27271
subst 26530 26538 26541 26994 27272
subst 26525 193 5 26526 27273
mp 26518 26519 27274
intro 27275
mp 26515 3721 27276
intro 27277
gen 27278
mp 196 26509 27279
intro 27280
dne 27281
intro 27282
gen 27283
mp 656 26507 27284
intro 27285
spec 11170 1 11171
mp 592 27287 3721
mp 11168 27288 13973
intro 27289
mp 192 13985 27290
intro 27291
gen 27292
mp 647 27286 27293
intro 27294
imp 14535 631
imp 592 27296
all 27297
imp 27298 635
imp 27299 89
imp 27300 89
imp 592 27301
imp 27302 89
imp 27303 89
all 27304
imp 27305 89
imp 643 27306
all 27307
imp 13908 631
imp 592 27309
all 27310
imp 27311 200
imp 27312 89
imp 27313 89
imp 592 27314
imp 27315 89
imp 27316 89
all 27317
imp 27318 89
ind 643
= 59 168
imp 27321 89
all 27322
imp 27323 89
imp 13908 27324
imp 592 27325
all 27326
imp 102 89
imp 27327 27328
imp 27329 89
imp 27330 89
imp 432 27331
imp 27332 89
spec 27317 193 3721
mp 432 3721 25749
= 428 0
imp 27336 89
all 27337
imp 27338 89
spec 181 0 3721
imp 108 592
imp 588 27341
all 27342
spec 125 51 3721
spec 27343 1 27344
spec 27342 0 27345
mp 592 27346 3721
mp 13908 27347 3721
mp 27339 27340 27348
intro 27349
dne 27350
intro 27351
intro 27352
gen 27353
mp 27327 3721 27354
mp 102 27355 22762
intro 27356
mp 27330 27335 27357
intro 27358
mp 27333 27334 27359
intro 27360
mp 27319 27320 27361
= 8 238
imp 27363 89
all 27364
imp 27365 89
imp 27366 631
imp 592 27367
all 27368
imp 27369 8643
imp 27370 89
imp 27371 89
imp 592 27372
imp 27373 89
imp 27374 89
all 27375
imp 27376 89
* 5 168
= 428 27378
imp 27379 89
all 27380
imp 27381 89
= 59 10195
imp 27383 89
all 27384
imp 27385 89
imp 14535 27386
imp 592 27387
all 27388
= 113 27378
imp 27390 89
all 27391
imp 27392 89
imp 27393 89
imp 27389 27394
imp 27395 89
imp 27396 89
imp 27382 27397
imp 27398 89
spec 27375 26972 3721
= 428 168
imp 27401 89
all 27402
imp 27403 89
spec 599 1 3721
spec 598 6 27405
mp 592 27406 3721
spec 432 5 3721
mp 27404 27407 27408
mp 27382 3721 27409
= 1 168
imp 27411 89
= 70 112
imp 27413 89
all 27414
imp 27415 89
= 70 148
imp 27417 89
all 27418
imp 27419 89
imp 27416 27420
spec 612 1 3721
spec 611 5 27422
spec 27421 168 27423
imp 672 720
imp 592 27425
spec 27426 1 3721
mp 592 27427 3721
spec 614 17 25087
spec 209 168 25085
mp 14535 27430 3721
mp 27412 27431 3721
mp 278 27429 27432
mp 627 27428 27433
mp 631 27424 27434
mp 27386 3721 27435
intro 27436
= 64 27378
spec 27384 5 3721
= 9737 10195
subst 5014 1 168 3721 5126
= 266 13459
spec 66 168 3721
spec 27442 5 27443
subst 27440 168 1 27441 27444
mp 27438 27439 27445
intro 27446
mp 27386 3721 27447
intro 27448
mp 27412 27437 27449
intro 27450
dne 27451
intro 27452
intro 27453
gen 27454
mp 27389 3721 27455
= 8 27378
imp 27457 89
all 27458
imp 27459 89
spec 21956 1 21957
spec 22923 26972 27461
mp 121 27462 3721
spec 622 1 3721
spec 621 6 27464
mp 27404 27465 27408
mp 27460 27463 27466
mp 27393 27456 27467
intro 27468
mp 27396 27410 27469
intro 27470
mp 27399 27400 27471
intro 27472
intro 27473
mp 121 3721 3721
intro 27475
intro 27476
mp 636 3721 27477
intro 27478
dne 27479
mp 121 27474 27480
intro 27481
mp 634 3721 3721
intro 27483
intro 27484
mp 636 3721 27485
intro 27486
dne 27487
mp 634 27482 27488
intro 27489
mp 637 3721 3721
intro 27491
intro 27492
mp 639 3721 27493
intro 27494
dne 27495
mp 637 27490 27496
intro 27497
mp 639 3721 22124
intro 27499
dne 27500
mp 592 27498 27501
intro 27502
mp 640 27503 3721
mp 27377 3721 27504
intro 27505
gen 27506
mp 642 3721 27507
intro 27508
dne 27509
intro 27510
gen 27511
mp 27308 27362 27512
gen 27513
mp 645 27295 27514
intro 27515
+ 10266 1
= 27517 69
imp 27518 89
all 27519
imp 27520 89
= 25 10266
imp 27522 89
all 27523
imp 27524 89
= 113 10268
imp 27526 89
all 27527
imp 27528 89
+ 10268 1
= 27530 5
imp 27531 89
all 27532
imp 27533 89
imp 27534 121
imp 27529 27535
spec 22924 9802 22925
spec 27536 59 27537
= 5 9802
spec 5862 9802 5863
= 1 10266
refl 9802
law 27542
subst 27541 9802 5 10959 27543
mp 27539 27540 27544
mp 27525 27538 27545
= 27530 148
imp 27547 89
all 27548
imp 27549 89
imp 592 27550
imp 14751 27551
= 147 9133
imp 27553 89
all 27554
imp 27555 89
imp 108 27556
imp 14807 27557
all 27558
+ 9167 1
= 27560 148
imp 27561 89
all 27562
imp 27563 89
imp 108 27564
imp 3205 27565
all 27566
all 27567
spec 157 5 3721
spec 27568 5 27569
spec 27559 51 27570
spec 27552 1 27571
mp 15120 27572 22153
mp 592 27573 3721
mp 27521 27546 27574
intro 27575
gen 27576
gen 27577
mp 623 27516 27578
intro 27579
+ 13541 1
= 27581 25779
imp 27582 89
all 27583
imp 27584 89
= 16152 18
imp 27586 89
all 27587
imp 27588 89
imp 27589 5406
all 27590
spec 166 5 3721
spec 27591 1 27592
spec 164 51 27593
= 169 25779
imp 27595 89
all 27596
imp 27597 89
= 27581 168
imp 27599 89
all 27600
imp 27601 89
+ 3733 1
= 27603 261
imp 27604 89
all 27605
imp 27606 89
= 27603 5
imp 27608 89
all 27609
imp 27610 89
imp 8362 27611
imp 27607 27612
+ 3726 1
= 27614 17
imp 27615 89
all 27616
imp 27617 89
= 27614 5
imp 27619 89
all 27620
imp 27621 89
imp 108 27622
imp 27618 27623
all 27624
spec 125 25779 3721
spec 27625 6 27626
spec 27613 19585 27627
= 25779 6
imp 25782 27611
spec 110 25779 3721
spec 27630 6 27631
refl 6
law 27633
subst 27411 6 4134 25794 27634
subst 25782 4134 6 27635 25780
mp 27629 27632 27636
mp 27602 27628 27637
= 7 25779
imp 27639 89
all 27640
imp 27641 89
= 400 168
imp 27643 89
all 27644
imp 27645 89
imp 186 8362
imp 27646 27647
spec 8375 193 8376
spec 27648 19585 27649
mp 173 27650 3721
= 193 19585
imp 25804 186
spec 110 193 3721
spec 27653 19585 27654
subst 25806 19585 428 25805 25817
subst 25804 428 19585 27656 25819
mp 27652 27655 27657
mp 27642 27651 27658
mp 27598 27638 27659
mp 27585 27594 27660
intro 27661
gen 27662
gen 27663
mp 616 27580 27664
intro 27665
= 5012 657
imp 27667 89
all 27668
imp 27669 89
* 112 64
= 27671 69
spec 27668 64 3721
= 9147 1
* 601 5
= 9166 9737
refl 27675
law 27677
subst 27676 601 17 3721 27678
= 1 9166
spec 17170 1 17171
spec 9136 5 27681
subst 27680 27675 27671 27682 27678
subst 27674 27675 69 27679 27683
mp 27672 27673 27684
intro 27685
mp 27670 3721 27686
intro 27687
gen 27688
mp 604 3721 27689
intro 27690
dne 27691
intro 27692
gen 27693
gen 27694
gen 27695
mp 613 27666 27696
intro 27697
+ 19479 1
= 27699 69
imp 27700 89
all 27701
imp 27702 89
= 428 19479
imp 27704 89
all 27705
imp 27706 89
= 27699 5
imp 27708 89
all 27709
imp 27710 89
imp 27711 592
imp 27707 27712
spec 27343 19479 27344
spec 27713 59 27714
= 51 19479
= 51 1
imp 27717 592
spec 110 51 3721
spec 27718 19479 27719
= 1 19479
refl 19479
law 27722
subst 27721 19479 51 19559 27723
mp 27716 27720 27724
mp 27707 27715 27725
= 27699 148
imp 27727 89
all 27728
imp 27729 89
imp 592 27730
imp 782 27731
= 22981 9133
imp 27733 89
all 27734
imp 27735 89
imp 108 27736
imp 668 27737
all 27738
spec 22996 5 22997
spec 27739 51 27740
spec 27732 1 27741
mp 588 27742 3721
mp 592 27743 3721
mp 27703 27726 27744
intro 27745
intro 27746
gen 27747
gen 27748
mp 600 27698 27749
intro 27750
= 51 388
imp 27752 89
all 27753
imp 27754 89
imp 27755 89
imp 386 27756
imp 27757 89
imp 19450 27758
imp 376 27759
all 27760
all 27761
imp 27762 19469
imp 27763 89
imp 27764 89
imp 19443 27765
imp 27766 89
imp 27767 89
all 27768
imp 27769 89
spec 582 51 3721
= 379 19512
imp 27772 89
all 27773
imp 27774 89
+ 19517 377
= 51 27776
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
imp 27775 27781
imp 27782 89
imp 19508 27783
imp 376 27784
all 27785
all 27786
imp 27787 19530
imp 27788 89
imp 27789 89
imp 19493 27790
imp 27791 89
spec 27768 51 3721
mp 27787 3721 19626
mp 19493 27794 19603
intro 27795
mp 27789 19604 27796
intro 27797
mp 27792 27793 27798
intro 27799
mp 27770 27771 27800
intro 27801
mp 584 27751 27802
intro 27803
imp 204 89
spec 236 1 3721
spec 235 5 27806
mp 27805 27807 3721
mp 186 3721 27808
intro 27809
dne 27810
intro 27811
gen 27812
gen 27813
mp 572 27804 27814
intro 27815
imp 21016 7895
imp 27817 89
imp 27818 89
imp 372 27819
imp 27820 89
imp 27821 89
all 27822
imp 27823 89
imp 27824 89
all 27825
imp 27826 89
imp 21027 104
imp 27827 27828
all 27829
all 27830
imp 567 27831
all 27832
imp 424 104
imp 1676 27834
all 27835
all 27836
ind 567
spec 426 5 3721
mp 1676 27839 3721
subst 4974 51 1 21008 27840
intro 27841
intro 27842
gen 27843
gen 27844
mp 27837 27838 27845
= 17 266
imp 27847 89
imp 1146 27848
imp 27849 89
imp 27850 89
all 27851
imp 21183 7722
imp 27853 89
imp 27854 89
imp 372 27855
imp 27856 89
imp 27857 89
all 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
= 5 249
imp 27864 89
imp 8687 27865
imp 27866 89
imp 27867 89
all 27868
imp 27869 89
imp 27863 27870
spec 538 17 3721
spec 27871 5 27872
mp 27827 27873 3721
= 17 249
imp 27875 89
imp 8687 27876
imp 27877 89
imp 27878 89
all 27879
imp 21183 7698
imp 27881 89
imp 27882 89
imp 372 27883
imp 27884 89
imp 27885 89
all 27886
imp 27887 89
imp 27888 89
all 27889
imp 27890 89
imp 5696 7762
imp 27892 89
imp 27893 89
imp 372 27894
imp 27895 89
imp 27896 89
all 27897
imp 27898 89
imp 27899 89
all 27900
imp 27901 89
= 5 15464
imp 27903 89
imp 11151 27904
imp 27905 89
imp 27906 89
all 27907
imp 27908 89
imp 27902 27909
spec 538 112 3721
spec 27910 5 27911
mp 27891 27912 3721
= 8169 1
mp 27875 3721 3721
intro 27915
intro 27916
mp 27877 3721 27917
intro 27918
dne 27919
subst 8071 17 249 27920 8079
= 8169 15464
imp 11151 4974
imp 1917 27923
imp 4973 104
imp 1372 27925
all 27926
spec 27927 5 3721
spec 27924 1 27928
= 112 246
imp 27930 89
imp 1941 27931
intro 4349
intro 27933
mp 27932 3721 27934
intro 27935
dne 27936
mp 1941 27929 27937
mp 8687 3721 3721
intro 27939
intro 27940
mp 27877 3721 27941
intro 27942
dne 27943
mp 8687 27938 27944
refl 246
law 27946
subst 27922 5 1 27945 27947
subst 27914 249 17 27921 27948
mp 27930 3721 3721
intro 27950
intro 27951
mp 27932 3721 27952
intro 27953
dne 27954
subst 7415 246 17 27949 27955
mp 8069 3721 27956
intro 27957
gen 27958
mp 27880 27913 27959
intro 27960
dne 27961
mp 37 3721 27962
intro 27963
gen 27964
mp 27852 27874 27965
intro 27966
dne 27967
intro 27968
intro 27969
gen 27970
gen 27971
intro 27972
gen 27973
mp 27833 27846 27974
mp 568 27816 27975
intro 27976
imp 27852 89
= 112 249
imp 27979 89
imp 8687 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
= 127 15464
imp 27986 89
imp 11151 27987
imp 27988 89
imp 27989 89
all 27990
imp 27991 89
spec 27990 1 3721
= 457 388
imp 27994 89
all 27995
imp 27996 89
imp 27997 89
imp 386 27998
imp 27999 89
imp 8221 28000
imp 1116 28001
all 28002
all 28003
imp 28004 8245
imp 28005 89
imp 28006 89
imp 8214 28007
imp 28008 89
imp 28009 89
all 28010
imp 28011 89
spec 8685 17 3721
= 379 8271
imp 28014 89
all 28015
imp 28016 89
+ 8276 377
= 240 28018
imp 28019 89
all 28020
imp 28021 89
imp 28022 89
imp 28017 28023
imp 28024 89
imp 959 28025
imp 498 28026
all 28027
all 28028
imp 28029 8184
imp 28030 89
imp 28031 89
imp 8269 28032
imp 28033 89
spec 28010 5 3721
= 21317 8315
imp 28036 89
all 28037
imp 28038 89
+ 8320 2369
= 457 28040
imp 28041 89
all 28042
imp 28043 89
imp 28044 89
imp 28039 28045
imp 28046 89
imp 8312 28047
imp 8299 28048
= 379 8332
imp 28050 89
all 28051
imp 28052 89
+ 8337 377
= 494 28054
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
imp 28053 28059
imp 28060 89
imp 815 28061
imp 5693 28062
all 28063
spec 28064 5 3721
spec 28049 1 28065
mp 2680 28066 8381
mp 959 28067 3721
intro 28068
intro 28069
gen 28070
gen 28071
mp 28029 3721 28072
mp 8183 28073 3721
intro 28074
mp 28031 8295 28075
intro 28076
mp 28034 28035 28077
intro 28078
mp 28012 28013 28079
intro 28080
mp 8687 3721 28081
+ 503 1
= 28083 8399
imp 28084 89
all 28085
imp 28086 89
+ 8404 502
= 112 28088
imp 28089 89
all 28090
imp 28091 89
imp 28092 89
imp 28087 28093
imp 28094 89
spec 8453 249 8522
mp 8424 28096 3721
+ 1121 1
= 28098 8426
imp 28099 89
all 28100
imp 28101 89
+ 8431 1120
= 127 28103
imp 28104 89
all 28105
imp 28106 89
imp 28107 89
imp 28102 28108
imp 28109 89
imp 8547 28110
imp 8532 28111
imp 2680 28026
all 28113
spec 28114 127 3721
spec 28112 1 28115
mp 8528 28116 8566
mp 8183 28117 3721
mp 28095 28097 28118
mp 27979 28082 28119
intro 28120
mp 27982 27993 28121
intro 28122
mp 27992 3721 28123
intro 28124
gen 28125
mp 8185 8199 28126
intro 28127
dne 28128
intro 28129
mp 483 3721 8583
intro 28131
dne 28132
mp 481 28130 28133
intro 28134
mp 465 3721 3721
intro 28136
intro 28137
mp 483 3721 28138
intro 28139
dne 28140
mp 465 28135 28141
intro 28142
mp 484 3721 3721
intro 28144
intro 28145
mp 486 3721 28146
intro 28147
dne 28148
mp 484 28143 28149
intro 28150
mp 486 3721 8607
intro 28152
dne 28153
mp 372 28151 28154
intro 28155
mp 487 28156 3721
mp 27985 3721 28157
intro 28158
gen 28159
mp 489 3721 28160
intro 28161
dne 28162
mp 27978 3721 28163
intro 28164
gen 28165
mp 492 3721 28166
intro 28167
dne 28168
intro 28169
gen 28170
gen 28171
mp 539 27977 28172
intro 28173
imp 316 89
all 28175
+ 759 5
= 28177 17
imp 28178 89
all 28179
imp 28180 89
imp 28181 89
imp 340 28182
imp 28183 89
imp 28184 89
all 28185
imp 28186 89
* 193 5
spec 444 28188 3721
spec 28187 17 28189
imp 348 89
all 28191
imp 28192 89
spec 28191 1 3721
= 28177 240
imp 28195 89
all 28196
imp 28197 89
imp 28198 89
imp 340 28199
imp 28200 89
imp 28201 348
* 685 1
+ 28203 5
= 28204 457
imp 28205 89
all 28206
imp 28207 89
imp 28208 89
imp 18610 28209
imp 28210 89
imp 28211 18619
all 28212
= 309 494
imp 28214 89
all 28215
imp 28216 89
imp 28217 89
imp 298 28218
imp 28219 89
= 494 300
imp 28221 89
all 28222
imp 28223 89
imp 28224 89
imp 298 28225
imp 28226 89
imp 28220 28227
all 28228
all 28229
spec 449 112 3721
spec 28230 17 28231
spec 28213 5 28232
spec 28202 1 28233
mp 316 28234 3721
mp 307 28194 28235
intro 28236
mp 28193 3721 28237
intro 28238
gen 28239
mp 28176 28190 28240
intro 28241
dne 28242
gen 28243
gen 28244
gen 28245
mp 456 28174 28246
intro 28247
mp 298 3721 3721
intro 28249
intro 28250
mp 315 3721 28251
intro 28252
dne 28253
mp 298 3721 28254
mp 313 3721 3721
intro 28256
intro 28257
mp 315 3721 28258
intro 28259
dne 28260
spec 331 1 3721
+ 22870 17
= 28263 42
= 759 328
spec 66 294 3721
spec 28265 1 28266
refl 309
law 28268
subst 28264 308 299 28267 28269
= 1 28263
subst 28271 309 127 3721 28269
subst 4922 309 300 28270 28272
mp 301 28262 28273
intro 28274
mp 333 3721 28275
intro 28276
gen 28277
mp 312 28261 28278
intro 28279
dne 28280
mp 304 28255 28281
intro 28282
intro 28283
gen 28284
gen 28285
gen 28286
gen 28287
mp 450 28248 28288
intro 28289
= 279 168
imp 28291 89
all 28292
imp 28293 89
imp 28294 89
imp 278 28295
imp 28296 89
imp 28297 89
all 28298
imp 28299 89
imp 443 28300
all 28301
= 7 168
imp 28303 89
all 28304
imp 28305 89
+ 529 5
= 28307 0
imp 28308 89
all 28309
imp 28310 89
imp 28311 89
imp 28306 28312
imp 28313 89
imp 28314 89
all 28315
imp 28316 89
ind 443
+ 58 0
= 28319 0
imp 28320 89
all 28321
imp 28322 89
imp 28323 89
imp 432 28324
imp 28325 89
spec 28315 0 3721
* 193 0
+ 28328 0
= 28329 0
spec 28321 0 3721
* 6 0
+ 28332 0
= 28333 1
mul0 193
law 28335
add0 28328
law 28337
subst 28334 28328 0 28336 28338
mp 28330 28331 28339
intro 28340
mp 28323 27335 28341
intro 28342
mp 28326 28327 28343
intro 28344
mp 28317 28318 28345
+ 249 5
= 28347 261
imp 28348 89
all 28349
imp 28350 89
imp 28351 89
imp 14984 28352
imp 28353 89
imp 28354 89
all 28355
imp 28356 89
mp 437 3721 3721
intro 28358
intro 28359
mp 439 3721 28360
intro 28361
dne 28362
+ 15464 5
= 28364 238
imp 28365 89
all 28366
imp 28367 89
imp 28368 89
imp 24968 28369
imp 28370 89
imp 28371 89
all 28372
imp 28373 89
= 6 261
imp 28375 89
= 14467 238
imp 28377 89
all 28378
imp 28379 89
+ 249 168
= 28381 261
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
imp 28380 28386
imp 28387 89
spec 28372 6 3721
imp 25778 89
imp 28390 14530
imp 8362 28391
spec 210 6 3721
spec 28392 261 28393
mp 22159 28394 3721
mp 28376 28395 3721
mp 28380 3721 28396
+ 266 6
= 28398 168
spec 28383 1 3721
+ 246 168
= 28401 1
s 279
+ 246 17
s 28404
= 28405 193
refl 28403
law 28407
subst 28406 279 17 3721 28408
addS 266 5
law 28410
subst 28402 28403 168 28409 28411
mp 28399 28400 28412
intro 28413
mp 28385 28397 28414
intro 28415
mp 28388 28389 28416
intro 28417
mp 28374 3721 28418
intro 28419
+ 249 0
= 28421 261
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
imp 21047 28426
imp 28427 89
spec 28372 0 3721
spec 432 112 3721
mp 21047 3721 28430
* 261 193
+ 28432 0
= 28433 168
spec 28423 193 3721
* 238 6
+ 28436 0
= 28437 1
+ 266 261
+ 246 238
= 28440 1
+ 64 1
+ 64 168
= 28442 28443
= 1 238
subst 27411 6 261 3721 27634
refl 261
law 28447
subst 28445 261 6 28446 28448
+ 58 6
refl 28450
law 28451
subst 28444 6 261 28449 28452
subst 28441 28398 168 28412 28453
mulS 261 1
law 28455
add0 28432
law 28457
subst 28438 28432 28439 28456 28458
subst 28438 28439 168 28454 28459
mp 28434 28435 28460
intro 28461
mp 28425 28431 28462
intro 28463
mp 28428 28429 28464
intro 28465
mp 28374 3721 28466
intro 28467
mp 28376 28420 28468
intro 28469
dne 28470
mp 28374 3721 28471
intro 28472
gen 28473
mp 436 28363 28474
intro 28475
dne 28476
intro 28477
mp 278 3721 3721
intro 28479
intro 28480
mp 439 3721 28481
intro 28482
dne 28483
mp 278 28478 28484
mp 28357 3721 28485
intro 28486
gen 28487
mp 442 3721 28488
intro 28489
dne 28490
intro 28491
gen 28492
mp 28302 28346 28493
gen 28494
mp 445 28290 28495
intro 28496
imp 97 432
spec 175 0 3721
spec 28498 1 28499
mp 97 28500 13939
gen 28501
mp 433 28497 28502
intro 28503
mp 414 3721 19711
intro 28505
dne 28506
mp 412 19708 28507
intro 28508
mp 399 3721 3721
intro 28510
intro 28511
mp 414 3721 28512
intro 28513
dne 28514
mp 399 28509 28515
intro 28516
mp 415 3721 3721
intro 28518
intro 28519
mp 417 3721 28520
intro 28521
dne 28522
mp 415 28517 28523
intro 28524
mp 417 3721 8607
intro 28526
dne 28527
mp 372 28525 28528
intro 28529
mp 418 28530 3721
mp 19640 3721 28531
intro 28532
gen 28533
mp 420 3721 28534
intro 28535
dne 28536
mp 19639 3721 28537
intro 28538
gen 28539
mp 423 3721 28540
intro 28541
dne 28542
intro 28543
gen 28544
mp 427 28504 28545
intro 28546
+ 759 17
= 28548 240
imp 28549 89
all 28550
imp 28551 89
imp 28552 89
imp 327 28553
imp 28554 89
+ 23022 112
= 28556 457
imp 28557 89
all 28558
imp 28559 89
imp 28560 89
imp 22851 28561
imp 28562 89
= 7 22232
imp 28564 89
all 28565
imp 28566 89
+ 23022 5
= 28568 457
imp 28569 89
all 28570
imp 28571 89
imp 28572 89
imp 28567 28573
imp 28574 89
imp 28575 4974
imp 28563 28576
+ 23034 17
= 28578 494
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
imp 22271 28583
imp 28584 89
= 7 22267
imp 28586 89
all 28587
imp 28588 89
+ 23034 5
= 28590 494
imp 28591 89
all 28592
imp 28593 89
imp 28594 89
imp 28589 28595
imp 28596 89
imp 28597 104
imp 28585 28598
all 28599
= 267 902
imp 28601 89
all 28602
imp 28603 89
imp 28604 89
imp 265 28605
imp 28606 89
= 279 902
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 278 28612
imp 28613 89
imp 28614 104
imp 28607 28615
all 28616
all 28617
spec 291 127 3721
spec 28618 293 28619
spec 28600 5 28620
spec 28577 1 28621
+ 22237 5
= 457 28623
imp 28624 89
all 28625
imp 28626 89
imp 28627 89
imp 28567 28628
imp 28629 89
imp 28630 28575
+ 23056 5
= 28632 494
imp 28633 89
all 28634
imp 28635 89
imp 28636 89
imp 806 28637
imp 28638 89
imp 815 28639
all 28640
= 902 300
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
imp 298 28646
imp 28647 89
= 309 902
imp 28649 89
all 28650
imp 28651 89
imp 28652 89
imp 298 28653
imp 28654 89
imp 28648 28655
all 28656
all 28657
spec 320 127 3721
spec 28658 112 28659
spec 28641 17 28660
spec 28631 5 28661
mp 336 28662 3721
mp 28555 28622 28663
spec 28631 1 28661
mp 348 28665 3721
mp 28201 28664 28666
intro 28667
intro 28668
gen 28669
gen 28670
gen 28671
gen 28672
gen 28673
mp 355 28547 28674
intro 28675
mp 306 3721 28251
intro 28677
dne 28678
mp 298 3721 28679
spec 28550 1 3721
= 28263 1
subst 28682 300 127 22792 28270
mp 310 28681 28683
intro 28684
mp 28552 3721 28685
intro 28686
gen 28687
mp 303 22785 28688
intro 28689
dne 28690
mp 313 28680 28691
intro 28692
intro 28693
gen 28694
gen 28695
gen 28696
gen 28697
mp 321 28676 28698
intro 28699
imp 251 89
all 28701
= 247 28404
= 4124 4143
imp 28704 20416
spec 20878 17 20879
spec 28705 246 28706
+ 8169 127
= 28708 1
+ 15464 112
+ 8169 112
= 28710 28711
imp 627 4974
imp 121 28713
spec 214 5 3721
spec 28714 1 28715
= 400 241
imp 28717 89
all 28718
imp 28719 89
+ 502 112
= 28721 457
+ 15464 127
= 28723 457
imp 28724 204
imp 28722 28725
imp 14310 28726
+ 1120 127
= 28728 494
+ 16455 240
= 28730 494
imp 28731 204
imp 28729 28732
imp 14410 28733
all 28734
= 2719 1222
imp 28736 89
all 28737
imp 28738 89
+ 1626 240
= 28740 902
+ 16204 17
= 28742 902
imp 28743 204
imp 28741 28744
imp 28739 28745
all 28746
all 28747
+ 1223 112
= 28749 935
* 1222 1
+ 28751 17
= 28752 935
imp 28753 204
imp 28750 28754
imp 14696 28755
all 28756
all 28757
all 28758
= 247 1036
= 250 1036
imp 28761 204
imp 28760 28762
imp 245 28763
all 28764
all 28765
all 28766
all 28767
spec 259 240 3721
spec 28768 127 28769
spec 28759 17 28770
spec 28748 112 28771
spec 28735 1 28772
spec 28727 5 28773
mp 28720 28774 3721
mp 251 28775 3721
mp 248 28776 3721
mp 108 28716 28777
= 28708 457
= 28710 457
imp 28780 627
imp 28779 28781
imp 10498 28782
+ 1120 240
= 28784 494
+ 16455 127
= 28786 494
imp 28787 204
imp 28785 28788
imp 10591 28789
all 28790
+ 1626 457
= 28792 902
imp 28793 28744
imp 14603 28794
all 28795
all 28796
spec 28759 112 28770
spec 28797 17 28798
spec 28791 5 28799
spec 28783 1 28800
mp 245 28801 3721
mp 248 28802 3721
mp 251 28803 3721
mp 204 28778 28804
subst 4925 5 1 28805 5010
subst 5014 1 5 28806 5126
refl 28404
law 28808
subst 28712 5 1 28807 28809
= 1 28721
refl 250
law 28812
subst 28811 250 240 3721 28813
subst 8796 250 28404 28810 28814
subst 28709 240 28404 28815 3721
mp 28703 28707 28816
mp 8069 3721 28817
intro 28818
gen 28819
mp 28702 3721 28820
intro 28821
dne 28822
mp 37 3721 28823
intro 28824
gen 28825
mp 270 3721 28826
intro 28827
dne 28828
intro 28829
mp 283 3721 3721
intro 28831
intro 28832
mp 285 3721 28833
intro 28834
dne 28835
mp 283 28830 28836
intro 28837
mp 285 3721 28481
intro 28839
dne 28840
mp 278 28838 28841
intro 28842
mp 286 28843 3721
intro 28844
mp 271 3721 3721
intro 28846
intro 28847
mp 273 3721 28848
intro 28849
dne 28850
mp 271 28845 28851
intro 28852
mp 265 3721 3721
intro 28854
intro 28855
mp 273 3721 28856
intro 28857
dne 28858
mp 265 28853 28859
intro 28860
mp 274 28861 3721
intro 28862
intro 28863
gen 28864
gen 28865
gen 28866
gen 28867
mp 292 28700 28868
intro 28869
s 28708
+ 28871 1
= 28872 28708
imp 28873 89
all 28874
imp 28875 89
spec 181 247 3721
+ 28721 1
= 28878 28708
imp 28879 89
all 28880
imp 28881 89
= 28872 28721
imp 28883 89
all 28884
imp 28885 89
+ 8533 240
s 28887
+ 28888 1
+ 8797 127
= 28889 28890
imp 28891 89
all 28892
imp 28893 89
+ 28890 1
= 28895 5
imp 28896 89
all 28897
imp 28898 89
= 28889 5
imp 28900 89
all 28901
imp 28902 89
imp 28899 28903
imp 28894 28904
* 1022 127
+ 28906 457
s 28907
+ 28908 1
= 28909 17
imp 28910 89
all 28911
imp 28912 89
= 28909 5
imp 28914 89
all 28915
imp 28916 89
imp 108 28917
imp 28913 28918
all 28919
s 247
spec 125 28921 3721
spec 28920 250 28922
spec 28905 247 28923
+ 8169 241
+ 28925 1
= 28926 28721
imp 28927 89
all 28928
imp 28929 89
= 28872 28925
imp 28931 89
all 28932
imp 28933 89
+ 8533 458
= 28889 28935
imp 28936 89
all 28937
imp 28938 89
+ 28935 1
= 28940 5
imp 28941 89
all 28942
imp 28943 89
imp 28944 28903
imp 28939 28945
spec 28920 28440 28922
spec 28946 250 28947
+ 8169 238
+ 28949 1
= 28950 28925
imp 28951 89
all 28952
imp 28953 89
= 28872 28949
imp 28955 89
all 28956
imp 28957 89
+ 8533 241
= 28889 28959
imp 28960 89
all 28961
imp 28962 89
+ 28959 1
= 28964 5
imp 28965 89
all 28966
imp 28967 89
imp 28968 28903
imp 28963 28969
+ 246 261
spec 28920 28971 28922
spec 28970 28440 28972
= 28921 28971
= 28871 1
imp 28975 28903
spec 110 28921 3721
spec 28976 28971 28977
= 1 28949
addS 246 112
law 28980
refl 28971
law 28982
subst 28979 28971 28921 28981 28983
mp 28974 28978 28984
mp 28958 28973 28985
+ 8169 1
= 28987 8169
imp 28988 89
all 28989
imp 28990 89
+ 8533 1
= 28992 8533
imp 28993 89
all 28994
imp 28995 89
+ 8533 5
= 28964 28997
imp 28998 89
all 28999
imp 29000 89
imp 11134 29001
imp 28996 29002
+ 28906 1
= 29004 28906
imp 29005 89
all 29006
imp 29007 89
+ 28906 17
+ 29009 1
+ 28906 5
= 29010 29011
imp 29012 89
all 29013
imp 29014 89
imp 108 29015
imp 29008 29016
all 29017
+ 19277 1
= 29019 112
imp 29020 89
all 29021
imp 29022 89
+ 19277 17
+ 29024 1
= 29025 135
imp 29026 89
all 29027
imp 29028 89
imp 108 29029
imp 29023 29030
all 29031
all 29032
spec 144 246 3721
spec 29033 246 29034
spec 29018 261 29035
spec 29003 238 29036
spec 92 246 3721
mp 28991 29037 29038
mp 245 29039 3721
mp 28954 28986 29040
mp 28934 28948 29041
+ 502 1
= 29043 28721
imp 29044 89
all 29045
imp 29046 89
= 28926 502
imp 29048 89
all 29049
imp 29050 89
= 28940 8797
imp 29052 89
all 29053
imp 29054 89
+ 8797 1
= 29056 5
imp 29057 89
all 29058
imp 29059 89
imp 29060 28944
imp 29055 29061
+ 28906 1022
+ 29063 1
= 29064 17
imp 29065 89
all 29066
imp 29067 89
= 29064 5
imp 29069 89
all 29070
imp 29071 89
imp 108 29072
imp 29068 29073
all 29074
spec 125 28440 3721
spec 29075 249 29076
spec 29062 250 29077
* 241 168
+ 29079 1
= 29080 502
imp 29081 89
all 29082
imp 29083 89
= 28926 29079
imp 29085 89
all 29086
imp 29087 89
* 458 261
= 28940 29089
imp 29090 89
all 29091
imp 29092 89
+ 29089 1
= 29094 5
imp 29095 89
all 29096
imp 29097 89
imp 29098 28944
imp 29093 29099
spec 29075 28436 29076
spec 29100 249 29101
= 28440 28436
= 28925 1
imp 29104 28944
spec 110 28440 3721
spec 29105 28436 29106
= 1 29079
mulS 238 5
law 29109
refl 28436
law 29111
subst 29108 28436 28440 29110 29112
mp 29103 29107 29113
mp 29088 29102 29114
= 29094 1120
imp 29116 89
all 29117
imp 29118 89
imp 8362 29119
imp 8532 29120
= 1023 1022
imp 29122 89
all 29123
imp 29124 89
+ 11235 1
= 29126 1626
imp 29127 89
all 29128
imp 29129 89
imp 108 29130
imp 29125 29131
all 29132
* 1222 17
+ 29134 1
= 29135 148
imp 29136 89
all 29137
imp 29138 89
imp 108 29139
imp 10674 29140
all 29141
all 29142
spec 157 238 3721
spec 29143 238 29144
spec 29133 6 29145
spec 29121 1 29146
mp 8528 29147 8566
mp 186 29148 3721
mp 29084 29115 29149
mp 29051 29078 29150
= 250 250
spec 29045 17 3721
mp 29152 29153 28813
intro 29154
mp 29047 29151 29155
mp 28930 29042 29156
mp 28886 28924 29157
= 250 247
= 28721 1
imp 29160 28899
spec 110 250 3721
spec 29161 247 29162
= 1 28708
refl 247
law 29165
subst 29164 247 240 3721 29166
subst 29160 240 247 29167 3721
mp 29159 29163 29168
mp 28882 29158 29169
mp 28876 28877 29170
intro 29171
mp 186 29172 27808
intro 29173
dne 29174
intro 29175
intro 29176
intro 29177
gen 29178
gen 29179
gen 29180
gen 29181
gen 29182
gen 29183
mp 260 28870 29184
intro 29185
imp 5014 89
spec 209 5 25085
mp 204 29188 13594
subst 5014 1 5 3721 5126
mp 104 5864 29190
mp 108 3721 29191
intro 29192
mp 29187 29189 29193
intro 29194
gen 29195
gen 29196
mp 237 29186 29197
intro 29198
= 221 220
* 112 193
= 220 29201
imp 29202 14574
imp 1311 29203
= 29201 221
imp 29205 5528
imp 5406 29206
all 29207
spec 226 5 3721
spec 29208 17 29209
spec 29204 1 29210
mp 683 29211 8647
* 112 6
= 1 29213
refl 220
law 29215
subst 29214 220 221 3721 29216
mp 29200 29212 29217
subst 4925 5 17 29218 5010
mp 37 3721 29219
intro 29220
= 29201 220
imp 29222 8069
imp 132 29223
* 127 193
= 29225 221
= 127 5
imp 29226 29227
imp 4173 29228
all 29229
spec 226 17 3721
spec 29230 5 29231
spec 29224 1 29232
mp 117 29233 3721
mp 222 29234 3721
mp 37 3721 29235
intro 29236
mp 8632 29221 29237
intro 29238
dne 29239
intro 29240
gen 29241
gen 29242
gen 29243
mp 230 29199 29244
intro 29245
= 26972 0
= 127 128
= 1 10288
refl 10286
law 29250
subst 29249 10286 112 10292 29251
subst 29248 0 1 13973 29252
subst 7415 113 17 3721 29253
intro 29254
= 28442 0
= 6176 0
imp 29257 191
spec 218 64 3721
spec 29258 1 29259
+ 6175 5
= 29261 1
= 1 27378
mulS 1 5
law 29264
refl 26972
law 29266
subst 29263 26972 28442 29265 29267
subst 29262 26972 0 3721 29268
mp 29256 29260 29269
mp 191 29255 29270
intro 29271
+ 29213 26972
+ 29213 0
= 29273 29274
+ 1 27378
= 29276 13615
= 27378 0
imp 29277 29278
+ 1 10195
= 29280 13
= 10195 5
imp 29281 29282
all 29283
spec 46 26972 3721
spec 29284 0 29285
spec 29279 29213 29286
* 127 168
+ 29288 27378
= 29289 1
* 113 6
* 9867 168
= 29292 1
* 17 6
* 112 168
= 29295 1
+ 29288 0
= 1 29297
add0 29213
law 29299
refl 29274
law 29301
subst 29298 29274 29213 29300 29302
= 1 29288
refl 29213
law 29305
subst 29304 29213 29294 3721 29306
subst 29296 29213 29274 29303 29307
= 29292 2370
refl 29291
law 29310
subst 29309 113 17 3721 29311
subst 29293 29294 29274 29308 29312
+ 2711 112
+ 64 29314
+ 1 29315
= 1 29292
* 4143 4134
* 10319 4350
= 29319 1
+ 1 64
+ 29321 29314
+ 26030 1
+ 5 6176
= 29323 29324
spec 22 64 10396
spec 29325 29314 29326
* 1 4134
* 112 4134
+ 29328 29329
* 5 4350
* 127 4350
+ 29331 29332
= 29333 1
+ 29321 29329
+ 26030 29332
= 29336 29323
= 29332 1
+ 112 2711
spec 4125 2711 4126
+ 10268 148
* 127 51
+ 29342 146
= 29343 1
+ 112 148
+ 127 146
= 29346 128
refl 29345
law 29348
subst 29347 148 2711 24637 29349
= 29343 26316
spec 53 112 3721
refl 29341
law 29353
subst 29351 10268 112 29352 29354
subst 29344 29345 29339 29350 29355
* 127 428
+ 29342 5012
= 29357 29358
spec 26107 51 26108
spec 29359 5 29360
subst 29338 29341 29339 29356 29361
subst 29338 29339 29314 29340 29362
refl 29335
law 29364
subst 29337 29329 29314 29363 29365
+ 1 29332
= 29333 29367
= 29331 1
+ 52 64
+ 9802 6175
+ 1 6175
= 29371 29372
refl 29370
law 29374
subst 29373 52 1 9806 29375
spec 9812 5 9814
subst 29369 29370 29321 29376 29377
refl 29330
law 29379
subst 29368 29328 29321 29378 29380
subst 29334 29335 29322 29366 29381
spec 10355 4134 10357
subst 29320 29330 29322 29382 29383
subst 29320 29322 29316 29327 29384
* 4143 6
* 10319 168
= 29387 10353
refl 29386
law 29389
subst 29388 6 4134 25794 29390
subst 29309 113 4143 10420 29311
subst 29293 29386 29318 29391 29392
subst 29293 29318 29316 29385 29393
subst 29317 29291 29316 29394 29311
+ 29314 29321
+ 9105 127
+ 29397 26030
= 29398 1
+ 64 112
+ 1 29400
+ 2711 29401
+ 6175 127
+ 5 29403
+ 9105 29404
= 29405 1
+ 2711 29400
+ 1 29407
+ 9105 29403
+ 5 29409
= 29410 8
+ 9105 6176
+ 6175 10932
= 29412 29413
spec 26212 64 26213
spec 29414 112 29415
refl 29408
law 29417
subst 29411 29407 29315 29416 29418
spec 26212 1 26213
spec 25239 29400 29420
subst 29406 29408 29316 29419 29421
+ 112 29321
+ 2711 29423
+ 127 26030
+ 9105 29425
= 29426 10932
= 29425 1
+ 112 64
+ 1 29429
+ 127 6175
+ 5 29431
= 29432 8
spec 4125 64 4126
refl 29430
law 29435
subst 29433 29429 29400 29434 29436
spec 10330 64 23804
subst 29428 29430 29401 29437 29438
refl 29424
law 29440
subst 29427 29423 29401 29439 29441
+ 29397 1
+ 9105 128
= 29443 29444
+ 1854 5
+ 29446 1
= 29447 26208
all 29448
spec 23 2711 3721
spec 29449 112 29450
spec 29445 29321 29451
subst 29399 29424 29402 29442 29452
subst 29399 29402 29316 29422 29453
+ 29314 26972
+ 29397 27378
= 29456 29443
= 27378 1
= 27378 59
subst 29459 6 4134 25794 29267
subst 29458 29328 29321 29378 29460
refl 29455
law 29462
subst 29457 26972 29321 29461 29463
= 29289 29276
= 29288 1
= 29288 5012
subst 29467 6 4134 25794 29306
subst 29466 29329 29314 29363 29468
refl 29273
law 29470
subst 29465 29213 29314 29469 29471
subst 29290 29455 29396 29464 29472
subst 29290 29396 29316 29454 29473
subst 29290 29316 29291 29395 29474
subst 29290 29291 29274 29313 29475
mp 29275 29287 29476
mp 29247 29272 29477
mp 8069 3721 29478
intro 29479
gen 29480
mp 116 3721 29481
intro 29482
dne 29483
intro 29484
intro 29485
gen 29486
gen 29487
gen 29488
mp 227 29246 29489
intro 29490
+ 5 193
= 29492 0
= 193 0
imp 29493 29494
imp 217 29495
all 29496
= 13615 0
imp 29498 1890
ind 217
mp 29499 29500 13636
= 9 0
nz 8
law 29503
s 18
= 29505 1
+ 17 6
= 1 29507
addS 5 1
law 29509
refl 29492
law 29511
subst 29508 29492 9 29510 29512
subst 29506 29492 0 3721 29513
mp 29502 29504 29514
intro 29515
dne 29516
intro 29517
intro 29518
gen 29519
mp 29497 29501 29520
gen 29521
mp 219 29491 29522
intro 29523
spec 19105 1 19106
mp 108 29525 3721
mp 187 29526 3721
mp 186 18461 29527
mp 204 29528 3721
mp 15115 18457 29529
intro 29530
dne 29531
intro 29532
intro 29533
gen 29534
gen 29535
mp 215 29524 29536
intro 29537
spec 1303 1 3721
= 14586 1
= 1 133
refl 135
law 29542
subst 29541 135 17 3721 29543
subst 8071 17 135 29544 8079
= 14586 128
+ 112 193
+ 127 6
= 1 29548
= 29548 1
+ 112 428
+ 127 4134
= 29552 1
+ 51 113
+ 51 9867
= 29555 428
refl 29554
law 29557
subst 29556 113 4143 10420 29558
+ 127 428
= 29560 4132
spec 23796 51 23797
spec 29561 1 29562
subst 29553 29554 10317 29559 29563
= 29548 128
refl 29547
law 29566
subst 29565 193 428 25819 29567
subst 29550 29551 10317 29564 29568
subst 29549 29547 10317 29569 29567
+ 4118 1
+ 4120 5
= 29572 1
spec 4133 1 4140
subst 29573 29554 10317 29559 29574
= 14586 13
refl 400
law 29577
subst 29576 261 4118 10302 29578
subst 29540 29571 10317 29575 29579
subst 29540 10317 29547 29570 29580
subst 29546 193 5 26526 29581
subst 29540 135 17 29545 29582
mp 1264 29539 29583
intro 29584
mp 1305 3721 29585
intro 29586
gen 29587
mp 196 13986 29588
intro 29589
dne 29590
mp 1267 3721 29591
intro 29592
= 112 113
= 1 10286
refl 13545
law 29596
subst 29595 13545 17 13549 29597
subst 29594 0 1 13973 29598
subst 5237 25 5 3721 29599
mp 37 3721 29600
intro 29601
dne 29602
mp 1267 3721 29603
intro 29604
mp 192 29593 29605
intro 29606
dne 29607
mp 1267 3721 29608
intro 29609
gen 29610
mp 107 3721 29611
intro 29612
dne 29613
intro 29614
intro 29615
gen 29616
gen 29617
mp 211 29538 29618
intro 29619
imp 569 14476
all 29621
imp 206 29622
all 29623
imp 97 89
imp 29625 13908
all 29626
ind 206
mp 97 3721 13939
intro 29629
dne 29630
intro 29631
gen 29632
mp 29627 29628 29633
spec 175 1 3721
spec 174 17 29635
spec 8644 1 3721
= 239 6
imp 29638 89
all 29639
imp 29640 89
imp 848 29641
spec 175 17 3721
spec 29642 1 29643
mp 121 29644 3721
subst 8372 193 5 26526 29645
mp 1267 3721 29646
intro 29647
mp 635 29637 29648
mp 627 29636 29649
subst 27366 193 5 26526 29650
mp 13796 3721 29651
intro 29652
gen 29653
mp 196 13986 29654
intro 29655
dne 29656
mp 14476 3721 29657
intro 29658
spec 97 6 3721
subst 14535 0 1 13973 29660
mp 14476 3721 29661
intro 29662
mp 192 29659 29663
intro 29664
dne 29665
intro 29666
gen 29667
intro 29668
gen 29669
mp 29624 29634 29670
mp 207 29620 29671
intro 29672
imp 29494 89
= 6 193
imp 29675 89
all 29676
imp 29677 89
imp 29674 29678
imp 198 29679
all 29680
imp 1890 89
= 0 193
imp 29683 89
all 29684
imp 29685 89
imp 29682 29686
ind 198
mp 1890 3721 13635
intro 29689
dne 29690
intro 29691
mp 29687 29688 29692
= 193 193
spec 29676 1 3721
refl 193
law 29696
mp 29694 29695 29697
intro 29698
intro 29699
intro 29700
gen 29701
mp 29681 29693 29702
mp 199 29673 29703
intro 29704
spec 110 1 3721
spec 109 5 29706
subst 4925 5 1 3721 5010
mp 5014 29707 29708
mp 204 18462 29709
mp 15115 18457 29710
intro 29711
intro 29712
gen 29713
gen 29714
mp 190 29705 29715
intro 29716
nz 1
law 29718
= 29492 13623
+ 1 6
= 29721 13615
= 6 0
imp 29722 29723
+ 1 168
= 29725 13
= 168 5
imp 29726 29727
all 29728
spec 46 193 3721
spec 29729 0 29730
spec 29724 5 29731
= 29507 1
= 1 13545
refl 13623
law 29735
subst 29734 13623 5 15355 29736
subst 25763 5 13623 29737 3721
+ 17 4134
= 29739 1
+ 17 428
= 29741 25772
spec 23641 51 23642
spec 29742 1 29743
subst 29740 4136 25760 25770 29744
= 29507 25
subst 29746 193 428 25819 29512
subst 29733 10383 25760 29745 29747
subst 29733 25760 7 25799 29748
subst 29733 7 13623 29738 29749
mp 29720 29732 29750
mp 29494 29719 29751
mp 89 3721 29752
intro 29753
gen 29754
mp 179 3721 29755
intro 29756
dne 29757
intro 29758
gen 29759
mp 182 29717 29760
intro 29761
spec 27644 1 3721
+ 261 5
= 29764 193
subst 5535 25 5 3721 5547
subst 4925 5 25 29766 5010
= 29764 1
+ 51 42
s 25
s 135
= 1 29771
= 29771 1
+ 42 51
+ 5 112
+ 29775 51
= 29776 1
+ 1 4350
spec 10384 17 10386
+ 1 13541
+ 5 3733
= 29781 8
refl 29780
law 29783
subst 29782 13541 4350 13542 29784
+ 29775 1
= 29786 23639
spec 22 17 10396
spec 29787 51 29788
subst 29777 29780 29778 29785 29789
subst 29777 29778 29769 29779 29790
s 42
= 1 29776
+ 42 0
s 29794
+ 29775 0
s 29796
= 29797 193
add0 42
law 29799
refl 29795
law 29801
subst 29798 29794 42 29800 29802
addS 42 0
law 29804
subst 29777 29795 29792 29803 29805
refl 29774
law 29807
subst 29793 29774 29792 29806 29808
= 29771 193
spec 10994 1 10995
refl 29770
law 29812
subst 29810 25 42 29811 29813
subst 29773 29792 29774 29809 29814
subst 29773 29774 29769 29791 29815
subst 29772 29770 29769 29816 29813
+ 4118 5
= 29818 1
+ 51 135
= 29820 428
refl 25772
law 29822
subst 29821 25 42 29811 29823
= 29571 29554
spec 4138 17 4139
spec 29825 1 29826
subst 29819 25772 29769 29824 29827
= 29764 13
refl 169
law 29830
subst 29829 168 4350 13559 29831
subst 29768 25771 29769 29828 29832
subst 29768 29769 29770 29817 29833
subst 29765 25 5 29767 29834
mp 170 29763 29835
intro 29836
mp 27646 3721 29837
intro 29838
gen 29839
mp 107 3721 29840
intro 29841
dne 29842
intro 29843
gen 29844
gen 29845
mp 176 29762 29846
intro 29847
spec 130 1 3721
+ 113 5
= 29850 18
= 16152 113
= 9867 112
imp 29852 29853
= 21684 8
= 21683 5
imp 29855 29856
all 29857
spec 40 113 3721
spec 29858 17 29859
spec 29854 5 29860
+ 9867 17
= 29862 1
+ 1 29775
+ 133 5
= 1 29865
= 29865 1
+ 17 127
+ 29868 5
= 29869 1
+ 5 4143
spec 32 112 23657
+ 17 9867
= 29873 25
refl 23639
law 29875
subst 29874 113 4143 10420 29876
+ 29868 1
+ 17 128
= 29878 29879
spec 10937 112 10938
spec 29880 1 29881
subst 29870 23639 29871 29877 29882
subst 29870 29871 29864 29872 29883
= 29865 13
spec 4125 5 4126
refl 159
law 29887
subst 29885 135 29775 29886 29888
subst 29867 29786 29864 29884 29889
subst 29866 159 29864 29890 29888
+ 4143 5
+ 10319 17
= 29893 1
+ 1 135
+ 5 133
= 29896 8
refl 29895
law 29898
subst 29897 135 29775 29886 29899
spec 10395 5 10397
subst 29894 29895 29864 29900 29901
= 29862 42
refl 29850
law 29904
subst 29903 113 4143 10420 29905
subst 29863 29892 29864 29902 29906
subst 29863 29864 159 29891 29907
subst 29863 159 18 3721 29908
mp 29851 29861 29909
mp 114 29849 29910
intro 29911
mp 132 3721 29912
intro 29913
gen 29914
mp 162 3721 29915
intro 29916
dne 29917
intro 29918
gen 29919
gen 29920
gen 29921
mp 167 29848 29922
intro 29923
+ 9151 1
= 29925 146
imp 29926 89
all 29927
imp 29928 89
+ 17175 1
= 29930 9151
imp 29931 89
all 29932
imp 29933 89
+ 2711 5012
+ 9151 29935
= 29936 146
spec 29932 29935 3721
+ 9105 64
+ 17175 29939
= 29940 2648
= 1 23239
refl 764
law 29943
subst 29942 764 127 3721 29944
subst 10224 127 764 29945 10250
* 23239 5
+ 9105 29947
+ 17175 29948
* 23239 1
= 29949 29950
subst 10225 113 17 3721 10247
subst 8071 17 113 29952 8079
= 29949 1
+ 2711 1854
+ 7958 29955
+ 64 29956
* 764 113
* 23239 9867
= 1 29959
= 29959 1
+ 5 240
* 29962 4143
+ 17 457
* 29964 10319
= 29965 1
+ 64 2711
+ 7958 1854
+ 29967 29968
+ 6175 9105
+ 1757 7648
+ 29970 29971
= 29972 1
+ 2711 29968
+ 64 29974
+ 9105 29971
+ 6175 29976
= 29977 6176
+ 9105 23313
+ 1757 10932
= 29979 29980
spec 26212 7958 26213
spec 29981 1854 29982
refl 29975
law 29984
subst 29978 29974 29956 29983 29985
+ 29970 1
= 29987 29413
spec 18295 2711 18296
spec 29988 29968 29989
subst 29973 29975 29957 29986 29990
* 5 4143
* 240 4143
+ 29992 29993
* 17 10319
* 457 10319
+ 29995 29996
= 29997 1
+ 29967 29993
+ 29970 29996
= 30000 29987
= 29996 1
+ 8811 9151
+ 9178 17175
= 30004 1
+ 7958 9151
+ 1757 17175
= 30007 23313
refl 30006
law 30009
subst 30008 9151 1854 17178 30010
+ 1 17175
= 30004 30012
refl 30003
law 30014
subst 30013 8811 7958 17222 30015
subst 30005 30006 29968 30011 30016
* 457 8
+ 9178 9839
= 30018 30019
spec 11466 1 11467
spec 30020 112 30021
subst 30002 30003 29968 30017 30022
refl 29999
law 30024
subst 30001 29993 29968 30023 30025
+ 1 29996
= 29997 30027
= 29995 1
+ 59 2711
+ 69 9105
= 30031 10957
refl 30030
law 30033
subst 30032 59 64 17425 30034
spec 72 112 17824
subst 30029 30030 29967 30035 30036
refl 29994
law 30038
subst 30028 29992 29967 30037 30039
subst 29998 29999 29969 30026 30040
* 29964 1
+ 70 9839
= 30042 30043
spec 10981 240 10982
spec 30044 4143 30045
subst 29966 29994 29969 30041 30046
subst 29966 29969 29957 29991 30047
* 29962 113
* 29964 9867
= 30050 30042
refl 30049
law 30052
subst 30051 113 4143 10420 30053
* 1 9867
= 29959 30055
spec 7157 5 7158
refl 29958
law 30058
subst 30056 764 29962 30057 30059
subst 29961 30049 29963 30054 30060
subst 29961 29963 29957 30048 30061
subst 29960 29958 29957 30062 30059
+ 7958 2711
+ 64 30064
+ 1854 30065
+ 1757 9105
+ 6175 30067
+ 7648 30068
= 30069 1
+ 1854 30064
+ 64 30071
+ 7648 30067
+ 6175 30073
= 30074 6176
= 30073 1
+ 1854 2711
+ 7958 30077
+ 7648 9105
+ 1757 30079
= 30080 23313
+ 7648 1
+ 1 7648
= 30082 30083
spec 15 1854 3721
spec 30084 2711 30085
refl 30078
law 30087
subst 30081 30077 29955 30086 30088
+ 7648 23313
+ 1757 30082
= 30090 30091
+ 11242 8
+ 11242 1
+ 5 30094
= 30093 30095
all 30096
spec 34 1854 3721
spec 30097 7958 30098
spec 30092 2711 30099
subst 30076 30078 29956 30089 30100
refl 30072
law 30102
subst 30075 30071 29956 30101 30103
+ 7648 6176
+ 6175 30082
= 30105 30106
spec 30097 64 30098
spec 30107 30064 30108
subst 30070 30072 29957 30104 30109
* 764 1
+ 2711 30111
+ 1854 30112
+ 7648 29948
= 30114 30082
= 29948 1
+ 64 7958
+ 2711 30117
+ 6175 1757
+ 9105 30119
= 30120 1
+ 2711 7958
+ 64 30122
+ 9105 1757
+ 6175 30124
= 30125 6176
spec 26052 7958 26053
refl 30123
law 30128
subst 30126 30122 30064 30127 30129
spec 29414 7958 29415
subst 30121 30123 30065 30130 30131
= 29948 10932
= 29947 1
* 29962 1
* 29964 5
= 30136 1
+ 59 8811
+ 69 9178
= 30139 1
+ 64 8811
+ 6175 9178
= 30142 6176
refl 30141
law 30144
subst 30143 8811 7958 17222 30145
= 30139 17838
refl 30138
law 30148
subst 30147 59 64 17425 30149
subst 30140 30141 30117 30146 30150
spec 30044 1 30045
subst 30137 30138 30117 30151 30152
= 29947 64
refl 30111
law 30155
subst 30154 764 29962 30057 30156
subst 30134 30135 30117 30153 30157
refl 30112
law 30159
subst 30133 30111 30117 30158 30160
subst 30116 30118 30065 30132 30161
refl 30113
law 30163
subst 30115 30112 30065 30162 30164
+ 1 29948
= 29949 30166
+ 9151 30112
refl 30168
law 30169
subst 30167 9151 1854 17178 30170
subst 29954 30113 30066 30165 30171
subst 29954 30066 29957 30110 30172
subst 29954 29957 29958 30063 30173
subst 29951 113 17 29953 30174
subst 29941 764 127 29946 30175
mp 29937 29938 30176
intro 30177
mp 29934 3721 30178
intro 30179
gen 30180
mp 116 3721 30181
intro 30182
dne 30183
mp 29929 3721 30184
intro 30185
gen 30186
mp 131 3721 30187
intro 30188
dne 30189
intro 30190
intro 30191
gen 30192
gen 30193
gen 30194
gen 30195
mp 158 29924 30196
intro 30197
+ 1177 1
= 30199 133
imp 30200 89
all 30201
imp 30202 89
+ 9202 1
= 30204 1177
imp 30205 89
all 30206
imp 30207 89
+ 1177 8
= 30209 133
spec 30206 8 3721
+ 9202 18
= 30212 4143
+ 23239 1
= 30212 30214
= 30212 1
+ 112 240
+ 5 30217
+ 1 30218
+ 764 113
+ 23239 9867
= 1 30221
= 30221 1
+ 29962 4143
+ 29964 10319
= 30225 1
+ 1 30217
+ 5 30227
spec 32 30217 23657
+ 240 4143
+ 5 30230
+ 457 10319
+ 17 30232
= 30233 25
= 30232 1
+ 1 1177
+ 5 9202
= 30237 8
spec 7157 112 7158
refl 30236
law 30240
subst 30238 1177 30217 30239 30241
spec 15847 1 15848
spec 12442 112 30243
subst 30235 30236 30227 30242 30244
refl 30231
law 30246
subst 30234 30230 30227 30245 30247
+ 29964 1
+ 17 1030
= 30249 30250
spec 10937 240 10938
spec 30251 4143 30252
subst 30226 30231 30228 30248 30253
subst 30226 30228 30219 30229 30254
+ 29962 113
+ 29964 9867
= 30257 30249
refl 30256
law 30259
subst 30258 113 4143 10420 30260
+ 1 9867
= 30221 30262
refl 30220
law 30264
subst 30263 764 29962 30057 30265
subst 30223 30256 30224 30261 30266
subst 30223 30224 30219 30255 30267
subst 30222 30220 30219 30268 30265
+ 30217 13
+ 127 457
+ 30271 8635
= 30272 1
+ 1 29962
+ 112 30274
+ 5 29964
+ 127 30276
= 30277 1
+ 112 29962
+ 1 30279
+ 127 29964
+ 5 30281
= 30282 8
+ 127 25
= 30284 29879
spec 23796 5 23797
spec 30285 240 30286
refl 30280
law 30288
subst 30283 30279 30218 30287 30289
spec 10330 29962 23804
subst 30278 30280 30219 30290 30291
+ 240 13
+ 112 30293
+ 457 8635
+ 127 30295
= 30296 128
= 30295 1
+ 1 764
+ 5 23239
= 30300 8
refl 30299
law 30302
subst 30301 764 29962 30057 30303
spec 12442 5 30243
subst 30298 30299 30274 30304 30305
refl 30294
law 30307
subst 30297 30293 30274 30306 30308
+ 30271 1
+ 127 1030
= 30310 30311
+ 764 1
= 30313 23793
all 30314
spec 23 112 3721
spec 30315 240 30316
spec 30312 13 30317
subst 30273 30294 30275 30309 30318
subst 30273 30275 30219 30292 30319
+ 30217 8
+ 30271 18
= 30322 30310
refl 30321
law 30324
subst 30323 8 13 23599 30325
+ 1 18
= 30212 30327
refl 30209
law 30329
subst 30328 1177 30217 30239 30330
subst 30216 30321 30270 30326 30331
subst 30216 30270 30219 30320 30332
subst 30216 30219 30220 30269 30333
subst 30215 113 17 29953 30334
subst 30213 764 127 29946 30335
mp 30210 30211 30336
intro 30337
mp 30208 3721 30338
intro 30339
gen 30340
mp 116 3721 30341
intro 30342
dne 30343
mp 30203 3721 30344
intro 30345
gen 30346
mp 131 3721 30347
intro 30348
dne 30349
intro 30350
intro 30351
gen 30352
gen 30353
gen 30354
gen 30355
mp 145 30198 30356
intro 30357
= 10328 17
spec 3203 8 3721
+ 240 18
= 30361 1
= 30361 13
= 1 21683
subst 30364 9867 112 3721 21796
subst 7414 112 9867 30365 7615
+ 1 10319
+ 21683 5
= 1 30368
= 30368 1
+ 21960 5
= 30371 1
+ 5 4124
spec 32 127 23657
+ 17 764
= 30375 25
spec 18275 1 18276
refl 10329
law 30378
subst 30376 128 4124 30377 30379
+ 21960 1
+ 17 2436
= 30381 30382
spec 10937 127 10938
spec 30383 1 30384
subst 30372 10329 30373 30380 30385
subst 30372 30373 30367 30374 30386
= 30368 13
spec 18275 5 18276
refl 16152
law 30390
subst 30388 9867 10319 30389 30391
subst 30370 10394 30367 30387 30392
subst 30369 16152 30367 30393 30391
+ 127 13
+ 240 8635
= 30396 1
+ 5 21683
= 30398 8
refl 30262
law 30400
subst 30399 9867 10319 30389 30401
spec 12443 1 12444
spec 23795 5 30403
subst 30397 30262 30367 30402 30404
= 30361 2436
refl 10328
law 30407
subst 30406 8 13 23599 30408
subst 30362 30395 30367 30405 30409
subst 30362 30367 16152 30394 30410
subst 30363 9867 112 30366 30411
subst 30362 113 17 29953 30412
mp 30359 30360 30413
intro 30414
mp 3205 3721 30415
intro 30416
gen 30417
mp 116 3721 30418
intro 30419
dne 30420
mp 5406 3721 30421
intro 30422
gen 30423
mp 116 3721 30424
intro 30425
dne 30426
intro 30427
intro 30428
gen 30429
gen 30430
gen 30431
mp 126 30358 30432
intro 30433
spec 106 0 3721
= 13545 1
subst 30436 5 1 3721 15355
mp 13624 30435 30437
intro 30438
intro 30439
gen 30440
gen 30441
mp 111 30434 30442
intro 30443
= 19585 193
spec 100 51 3721
= 1 6
subst 30447 193 428 25819 29697
subst 25807 428 193 30448 25805
mp 30445 30446 30449
intro 30450
gen 30451
mp 103 30444 30452
intro 30453
spec 95 1 3721
spec 3 1 3721
mp 3 30455 30456
intro 30457
gen 30458
mp 98 30454 30459
intro 30460
= 13615 1
spec 90 0 3721
mp 30462 30463 13630
intro 30464
gen 30465
mp 93 30461 30466
intro 30467
* 69 193
* 17 221
= 30469 30470
imp 84 30471
all 30472
* 5 13568
= 1942 30474
ind 84
* 69 0
= 30477 1
* 5 0
* 17 0
= 30480 70
= 1 30479
mul0 1
law 30483
refl 13568
law 30485
subst 30482 13568 0 30484 30486
refl 30479
law 30488
subst 30481 0 13568 30487 30489
= 1 30480
mul0 5
law 30492
subst 30491 30479 0 30493 30489
subst 11168 30479 30474 30490 30494
mul0 59
law 30496
subst 30478 0 30474 30495 30497
mp 30475 30476 30498
* 657 6
= 30500 1
+ 82 69
* 657 5
+ 30503 657
= 30504 1
+ 83 69
+ 26449 657
= 30507 1
+ 59 5
* 17 30509
+ 69 17
* 112 30511
= 30512 601
= 1 29294
mulS 5 1
law 30515
refl 221
law 30517
subst 30514 221 30509 30516 30518
refl 30510
law 30520
subst 30513 30509 221 30519 30521
= 1 30512
+ 69 1
* 112 30524
+ 26449 601
= 30525 30526
spec 9791 59 9792
spec 30527 5 30528
subst 30523 30510 30506 30529 30521
subst 30508 30510 30470 30522 30530
= 30504 25574
refl 30502
law 30533
subst 30532 82 83 3721 30534
subst 30505 30506 30470 30531 30535
mulS 69 1
law 30537
subst 30501 30502 30470 30536 30538
intro 30539
gen 30540
mp 30473 30499 30541
gen 30542
gen 30543
mp 87 30468 30544
intro 30545
* 2826 5
= 30547 1
* 1 18
* 5 2826
= 30550 1
+ 9737 64
+ 2711 6175
= 30553 1
+ 70 64
+ 148 6175
= 30556 10201
spec 66 1 3721
spec 65 5 30558
refl 30555
law 30560
subst 30557 64 59 30559 30561
= 30553 29372
spec 65 17 30558
refl 30552
law 30565
subst 30563 9737 70 30564 30566
subst 30554 30555 77 30562 30567
* 5 113
+ 2711 59
= 30569 30570
spec 73 17 9813
spec 30571 5 30572
subst 30551 30552 77 30568 30573
* 2826 1
* 1 2826
= 30575 30576
spec 66 18 3721
spec 30577 1 30578
subst 30548 30549 77 30574 30579
gen 30580
gen 30581
gen 30582
mp 81 30546 30583
intro 30584
* 17 29492
+ 69 220
= 30586 30587
imp 72 30588
all 30589
* 5 13615
+ 59 30479
= 30591 30592
ind 72
* 17 13623
= 30595 1
= 69 1
+ 59 0
+ 69 0
= 30599 30524
refl 30598
law 30601
subst 30600 0 30479 30494 30602
= 1 30599
add0 59
law 30605
subst 30604 30598 59 30606 30602
subst 30597 30598 30592 30603 30607
= 30595 70
refl 30591
law 30610
subst 30609 13615 1 13630 30611
subst 30596 59 30592 30608 30612
mp 30593 30594 30613
* 112 29507
= 30615 1
* 17 9
* 112 29505
= 30618 1
+ 68 17
* 112 18
+ 30621 112
= 30622 1
+ 71 17
+ 657 148
+ 30625 112
= 30626 1
+ 70 17
+ 69 30628
+ 148 112
+ 657 30630
= 30631 7239
mulS 17 1
law 30633
subst 29214 220 30628 30634 29216
refl 30629
law 30636
subst 30632 30628 220 30635 30637
+ 30625 1
+ 657 10201
= 30639 30640
+ 4923 5
+ 30642 1
+ 4923 8
= 30643 30644
all 30645
spec 23 69 3721
spec 30646 70 30647
spec 30641 17 30648
subst 30627 30629 30587 30638 30649
= 30622 4143
refl 30620
law 30652
subst 30651 68 71 3721 30653
subst 30623 30624 30587 30650 30654
mulS 17 8
law 30656
subst 30619 30620 30587 30655 30657
= 30615 601
refl 30586
law 30660
subst 30659 29492 9 29510 30661
subst 30616 30617 30587 30658 30662
intro 30663
gen 30664
mp 30590 30614 30665
gen 30666
gen 30667
mp 75 30585 30668
intro 30669
= 221 28188
imp 65 30671
all 30672
= 13568 48
ind 65
= 30479 1
subst 30676 0 48 11103 30484
mp 30674 30675 30677
= 29294 1
= 30511 1
+ 64 5
= 1 21356
spec 62 1 3721
spec 61 5 30683
refl 28188
law 30685
subst 30682 28188 30681 30684 30686
= 30511 42
refl 30509
law 30689
subst 30688 59 64 3721 30690
subst 30680 30681 28188 30687 30691
subst 30679 30509 28188 30692 30516
intro 30693
gen 30694
mp 30673 30678 30695
gen 30696
mp 67 30670 30697
intro 30698
* 6 193
+ 221 193
= 30700 30701
imp 61 30702
all 30703
+ 13568 0
= 28328 30705
ind 61
= 28332 1
+ 30479 0
= 1 30709
add0 13568
law 30711
refl 30705
law 30713
subst 30710 30705 13568 30712 30714
subst 11168 13568 30705 30715 30487
subst 30708 0 30705 30716 28336
mp 30706 30707 30717
* 168 6
= 30719 1
+ 377 168
= 30721 1
+ 60 6
+ 69 5
+ 30724 168
= 30725 1
+ 60 5
s 30727
+ 30724 17
s 30729
= 30730 1
+ 30509 1
s 30732
+ 30511 5
s 30734
= 30735 1
+ 30509 193
+ 30511 6
= 30738 29721
refl 30737
law 30740
subst 30739 30509 221 30519 30741
= 1 30738
addS 30509 1
law 30744
subst 30743 30737 30733 30745 30741
subst 30736 30737 30701 30742 30746
= 30730 193
+ 30724 1
+ 30524 5
= 30749 30750
+ 747 1
+ 7239 5
= 30752 30753
all 30754
spec 29 59 3721
spec 30755 1 30756
spec 30751 5 30757
refl 30728
law 30759
subst 30748 30727 30732 30758 30760
subst 30731 30733 30701 30747 30761
addS 60 5
law 30763
subst 30726 30728 30701 30762 30764
= 30721 29725
subst 30766 58 60 3721 28452
subst 30722 30723 30701 30765 30767
mulS 6 1
law 30769
subst 30720 28450 30701 30768 30770
intro 30771
gen 30772
mp 30704 30718 30773
gen 30774
mp 63 30699 30775
intro 30776
* 51 193
= 30778 193
imp 56 30779
all 30780
* 51 0
= 30782 0
ind 56
mul0 51
law 30785
mp 30783 30784 30786
* 51 6
= 30788 1
+ 55 51
+ 358 51
= 30791 1
+ 55 0
s 30793
+ 358 0
s 30795
= 30796 1
s 55
= 359 193
refl 30798
law 30800
subst 30799 55 1 3721 30801
= 30796 193
add0 55
law 30804
refl 30794
law 30806
subst 30803 30793 55 30805 30807
subst 30797 30798 193 30802 30808
addS 55 0
law 30810
subst 30792 30794 193 30809 30811
mulS 51 1
law 30813
subst 30789 30790 193 30812 30814
intro 30815
gen 30816
mp 30781 30787 30817
mp 57 30777 30818
intro 30819
= 9802 1
+ 13568 1
+ 30479 5
= 30823 1
= 30823 13
refl 30822
law 30826
subst 30825 13568 0 30484 30827
subst 30824 2 1 30456 30828
mulS 1 0
law 30830
subst 30821 30822 1 30829 30831
gen 30832
mp 54 30820 30833
intro 30834
* 0 193
= 30836 0
imp 49 30837
all 30838
* 0 0
= 30840 0
ind 49
mul0 0
law 30843
mp 30841 30842 30844
* 0 6
= 30846 1
+ 48 0
+ 11069 0
= 30849 1
add0 48
law 30851
subst 30850 48 0 3721 30852
mulS 0 1
law 30854
subst 30847 30848 0 30853 30855
intro 30856
gen 30857
mp 30839 30845 30858
mp 50 30835 30859
intro 30860
= 113 25
imp 30862 8069
= 128 8
imp 30864 29227
all 30865
spec 40 17 3721
spec 30866 5 30867
spec 30863 1 30868
= 29775 1
subst 30870 13 8 8650 3721
subst 4190 42 8 30871 29811
mp 36 30869 30872
intro 30873
gen 30874
gen 30875
gen 30876
mp 47 30861 30877
intro 30878
+ 17 193
= 30880 29492
imp 30881 37
imp 38 30882
all 30883
= 13623 13615
imp 30885 104
ind 38
subst 30436 13615 1 13630 3721
subst 4974 13623 1 30888 29737
intro 30889
mp 30886 30887 30890
= 29770 9
inj 25 8
law 30893
+ 112 6
= 30895 1
subst 30896 29492 9 29510 3721
= 1 30895
addS 17 1
law 30899
refl 30880
law 30901
subst 30898 30880 29770 30900 30902
subst 29773 30880 9 30897 30903
mp 30892 30894 30904
mp 36 3721 30905
intro 30906
intro 30907
gen 30908
mp 30884 30891 30909
gen 30910
gen 30911
mp 41 30879 30912
intro 30913
+ 112 18
= 30915 1
+ 2826 5
= 30917 1
+ 8635 1
+ 4114 1
= 30920 24050
spec 10937 17 10938
spec 30921 1 30922
= 30917 13
refl 19
law 30925
subst 30924 18 8635 10996 30926
subst 30918 30919 31 30923 30927
= 1 30917
= 5594 24049
spec 16154 5 16155
spec 30930 1 30931
subst 30929 19 20 30932 30926
subst 30916 19 31 30928 30933
gen 30934
gen 30935
gen 30936
mp 35 30914 30937
intro 30938
+ 17 13
+ 135 17
= 1 30941
spec 16154 1 16155
spec 10936 5 30943
refl 26
law 30945
subst 30942 26 30940 30944 30946
= 30915 113
refl 20
law 30949
subst 30948 8 13 23599 30950
subst 30916 30940 26 30947 30951
subst 30918 20 26 30952 30932
gen 30953
gen 30954
gen 30955
mp 30 30939 30956
intro 30957
+ 18 193
+ 17 29492
= 30959 30960
imp 21 30961
all 30962
+ 8 0
+ 5 13615
= 30964 30965
ind 21
+ 18 0
= 30968 1
= 1 13623
refl 13615
law 30971
subst 30970 13615 1 13630 30972
subst 5526 1 13615 30973 14996
add0 8
law 30975
subst 30969 8 30965 30974 30976
mp 30966 30967 30977
+ 2826 6
= 30979 1
s 19
s 30917
= 30982 1
s 20
s 30915
= 30985 1
+ 17 9
+ 112 29505
= 30988 113
refl 30987
law 30990
subst 30989 9 29492 29513 30991
= 1 30988
addS 17 8
law 30994
subst 30993 30987 30984 30995 30991
subst 30986 30987 30960 30992 30996
= 30982 193
refl 30981
law 30999
subst 30998 19 20 3721 31000
subst 30983 30984 30960 30997 31001
addS 18 1
law 31003
subst 30980 30981 30960 31002 31004
intro 31005
gen 31006
mp 30963 30978 31007
gen 31008
gen 31009
mp 24 30958 31010
intro 31011
= 29492 25755
imp 14 31013
all 31014
= 13615 2
ind 14
= 1 19950
refl 2
law 31019
subst 31018 2 1 30456 31020
subst 13624 1 2 31021 13630
mp 31016 31017 31022
s 13
= 1 25758
spec 11 1 3721
spec 10 5 31026
subst 31025 25755 31024 31027 25821
= 29505 193
refl 9
law 31030
subst 31029 8 13 3721 31031
subst 29506 31024 25755 31028 31032
subst 29733 9 25755 31033 29510
intro 31034
gen 31035
mp 31015 31023 31036
gen 31037
mp 16 31012 31038
intro 31039
+ 6 193
s 29492
= 31041 31042
imp 10 31043
all 31044
+ 193 0
= 31046 25808
ind 10
+ 6 0
= 31049 1
subst 29675 1 13615 30973 29697
add0 193
law 31052
subst 31050 193 25808 31051 31053
mp 31047 31048 31054
+ 168 6
= 31056 1
s 7
s 25761
= 31059 1
s 9
s 29505
= 31062 193
refl 31061
law 31064
subst 31063 9 29492 29513 31065
= 31059 193
refl 31058
law 31068
subst 31067 7 9 3721 31069
subst 31060 31061 31042 31066 31070
addS 6 1
law 31072
subst 31057 31058 31042 31071 31073
intro 31074
gen 31075
mp 31045 31055 31076
gen 31077
mp 12 31040 31078
intro 31079
+ 0 193
= 31081 193
imp 3 31082
all 31083
+ 0 0
= 31085 0
ind 3
mp 31086 31087 15059
+ 0 6
= 31089 1
s 2
s 19950
= 31092 193
refl 31091
law 31094
subst 31093 2 1 3721 31095
addS 0 1
law 31097
subst 31090 31091 193 31096 31098
intro 31099
gen 31100
mp 31084 31088 31101
mp 4 31080 31102"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 1 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (n0 + n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + n1)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n7 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (n0 + n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + n1)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
