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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 1 5
s 11
= 4 12
imp 13 7
all 14
imp 15 7
v n2
* 3 12
+ 18 1
= 17 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 16 24
imp 25 7
s 17
+ 27 3
v n9
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 5
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
* 27 5
s 53
+ 54 3
s 27
* 56 36
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 53
= 43 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
imp 52 71
imp 33 72
all 73
all 74
s 43
+ 76 3
v n7
s 78
* 79 5
s 80
= 77 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 43
= 17 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 94 7
imp 75 95
imp 96 7
imp 97 7
imp 26 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
+ 1 3
+ 78 1
v n6
+ 108 109
= 107 110
imp 111 7
all 112
imp 113 7
+ 109 1
v n5
+ 115 116
= 107 117
imp 114 118
+ 110 3
= 120 1
imp 121 7
all 122
imp 123 7
= 3 0
imp 124 125
imp 126 7
imp 119 127
imp 128 7
= 35 109
imp 130 7
all 131
imp 132 7
= 5 0
imp 133 134
+ 109 3
= 136 5
imp 137 7
all 138
imp 139 7
+ 29 36
= 141 43
s 116
+ 143 3
= 144 81
imp 145 7
all 146
imp 147 7
+ 86 116
= 17 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 148 154
imp 155 7
imp 156 7
imp 75 157
imp 158 7
imp 159 7
imp 26 160
imp 161 7
imp 162 7
all 163
imp 164 7
imp 165 7
all 166
imp 167 7
v n14
= 28 169
imp 170 7
all 171
imp 172 7
imp 173 72
all 174
all 175
v n12
s 177
* 178 5
s 179
= 77 180
imp 181 7
all 182
imp 183 7
* 3 180
+ 185 43
= 17 186
imp 187 7
all 188
imp 189 7
imp 190 7
imp 184 191
imp 192 7
imp 193 7
imp 176 194
imp 195 7
imp 196 7
imp 26 197
imp 198 7
imp 199 7
all 200
imp 201 7
imp 202 7
all 203
imp 204 7
v n8
= 28 206
imp 207 7
all 208
imp 209 7
imp 210 72
all 211
all 212
s 36
+ 214 3
s 109
* 216 5
s 217
= 215 218
imp 219 7
all 220
imp 221 7
* 3 218
+ 223 36
= 17 224
imp 225 7
all 226
imp 227 7
imp 228 7
imp 222 229
imp 230 7
imp 231 7
imp 213 232
imp 233 7
imp 234 7
imp 26 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
* 5 3
* 244 116
= 245 17
imp 246 7
imp 243 247
imp 248 7
imp 249 7
imp 205 250
imp 251 7
imp 252 7
imp 168 253
imp 254 7
imp 255 7
imp 142 256
imp 257 7
imp 258 7
all 259
imp 260 7
imp 261 7
all 262
imp 263 7
imp 264 7
all 265
imp 266 7
imp 267 7
all 268
imp 269 7
imp 140 270
imp 271 7
imp 135 272
imp 273 7
imp 274 7
imp 129 275
imp 276 7
imp 277 7
all 278
imp 279 7
= 36 244
imp 281 7
imp 280 282
imp 283 7
imp 284 7
imp 106 285
imp 286 7
imp 287 7
all 288
imp 289 7
imp 290 7
all 291
imp 292 7
= 28 78
imp 294 7
all 295
imp 296 7
+ 206 78
* 5 298
s 299
+ 300 3
= 301 58
imp 302 7
all 303
imp 304 7
+ 63 299
= 43 306
imp 307 7
all 308
imp 309 7
imp 310 7
imp 305 311
imp 312 7
imp 52 313
imp 297 314
all 315
all 316
* 143 5
s 318
= 215 319
imp 320 7
all 321
imp 322 7
* 3 319
+ 324 36
= 17 325
imp 326 7
all 327
imp 328 7
imp 329 7
imp 323 330
imp 331 7
imp 332 7
imp 317 333
imp 334 7
imp 335 7
imp 26 336
imp 337 7
imp 338 7
all 339
imp 340 7
imp 341 7
all 342
imp 343 7
= 28 5
imp 345 7
all 346
imp 347 7
imp 344 348
imp 293 349
all 350
all 351
imp 10 352
all 353
all 354"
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
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
= 0 0
imp 186 990
+ 127 112
= 992 274
v n10
= 169 994
imp 995 89
all 996
imp 997 89
imp 998 924
all 999
all 1000
+ 635 1
s 762
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 274
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 1001 1019
imp 1020 89
imp 1021 89
imp 254 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 169 795
imp 1031 89
all 1032
imp 1033 89
imp 1034 924
all 1035
all 1036
s 591
* 1038 5
s 1039
= 634 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 254 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 762
imp 1066 89
all 1067
imp 1068 89
imp 1069 924
all 1070
all 1071
* 861 5
s 1073
= 737 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 254 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 0
= 1100 17
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
imp 1065 1105
imp 1106 89
imp 1107 89
imp 1030 1108
imp 1109 89
imp 1110 89
imp 993 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 204 1125
imp 1126 89
imp 991 1127
imp 1128 89
imp 186 1129
all 1130
all 1131
+ 274 112
= 1133 584
v n11
= 169 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 924
all 1140
all 1141
s 795
* 1143 5
s 1144
= 1002 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 274
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 254 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 634 1005
imp 1171 89
all 1172
imp 1173 89
+ 1010 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1001 1183
imp 1184 89
imp 1185 89
imp 254 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 127
= 1195 17
+ 1038 1
= 1197 584
imp 1198 89
all 1199
imp 1200 89
= 127 0
imp 1201 1202
+ 584 1
= 1204 591
imp 1205 89
all 1206
imp 1207 89
+ 795 112
= 1209 994
v n15
= 169 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 924
all 1216
all 1217
v n13
s 1219
* 1220 5
s 1221
= 1002 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 274
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 89
imp 1218 1236
imp 1237 89
imp 1238 89
imp 254 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
v n14
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 924
all 1253
all 1254
v n12
s 1256
* 1257 5
s 1258
= 634 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 127
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 254 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
* 59 762
= 1285 17
imp 1286 89
imp 1099 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 1247 1293
imp 1294 89
imp 1295 89
imp 1210 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1208 1310
imp 1311 89
imp 1203 1312
imp 1313 89
imp 1196 1314
imp 1099 1315
imp 1194 1316
imp 1170 1317
imp 1134 1318
all 1319
all 1320
all 1321
all 1322
all 1323
all 1324
all 1325
= 7 0
imp 1327 89
all 1328
imp 1329 89
= 51 0
imp 1330 1331
+ 0 112
= 1333 127
= 1002 1040
imp 1335 89
all 1336
imp 1337 89
+ 1045 274
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 1346 89
imp 1037 1347
imp 1348 89
imp 1349 89
imp 254 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 634 241
imp 1359 89
all 1360
imp 1361 89
+ 246 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 927 1371
imp 1372 89
imp 1373 89
imp 254 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 51
= 1383 17
imp 1384 89
imp 1099 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1334 1394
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
imp 97 1408
imp 1409 89
imp 1332 1410
imp 1411 89
all 1412
imp 186 89
imp 1414 204
all 1415
all 1416
= 737 241
imp 1418 89
all 1419
imp 1420 89
+ 246 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 927 1430
imp 1431 89
imp 1432 89
imp 254 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 1 51
imp 1441 1442
all 1443
= 737 874
imp 1445 89
all 1446
imp 1447 89
+ 879 112
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 955 1457
imp 1458 89
imp 1459 89
imp 254 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 169 591
imp 1469 89
all 1470
imp 1471 89
imp 1472 924
all 1473
all 1474
* 635 5
s 1476
= 737 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 112
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
imp 1475 1491
imp 1492 89
imp 1493 89
imp 254 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
* 168 1
= 5 1503
imp 1504 89
imp 1502 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1468 1510
all 1511
all 1512
= 634 1477
imp 1514 89
all 1515
imp 1516 89
+ 1482 127
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1475 1526
imp 1527 89
imp 1528 89
imp 254 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1502 104
imp 1537 1538
all 1539
all 1540
all 1541
imp 1099 1196
imp 1194 1543
imp 1170 1544
imp 1134 1545
imp 1314 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
all 1553
+ 373 17
= 1555 127
= 1002 127
imp 1557 89
all 1558
imp 1559 89
= 5 0
imp 1560 1561
= 128 274
imp 1563 89
all 1564
imp 1565 89
+ 591 112
= 1567 762
= 169 1219
imp 1569 89
all 1570
imp 1571 89
imp 1572 924
all 1573
all 1574
s 1135
* 1576 5
s 1577
= 1002 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 274
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1575 1592
imp 1593 89
imp 1594 89
imp 254 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 169 1256
imp 1604 89
all 1605
imp 1606 89
imp 1607 924
all 1608
all 1609
s 994
* 1611 5
s 1612
= 634 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 127
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 254 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 59 274
= 1639 17
imp 1640 89
imp 1099 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1603 1647
imp 1648 89
imp 1649 89
imp 1568 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1566 1664
imp 1665 89
imp 1562 1666
imp 1667 89
= 1002 633
imp 1669 89
all 1670
imp 1671 89
imp 1672 191
= 634 274
imp 1674 89
all 1675
imp 1676 89
+ 1038 112
= 1678 762
= 169 1257
imp 1680 89
all 1681
imp 1682 89
imp 1683 924
all 1684
all 1685
s 1611
* 1687 5
s 1688
= 634 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 254 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1196 89
imp 1099 1715
imp 1716 89
imp 1717 89
imp 1714 1718
imp 1719 89
imp 1720 89
imp 1603 1721
imp 1722 89
imp 1723 89
imp 1679 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1677 1738
imp 1739 89
imp 1673 1740
imp 1741 89
s 635
+ 1743 1
= 1744 633
imp 1745 89
all 1746
imp 1747 89
imp 1748 216
= 1678 1003
= 169 1220
imp 1751 89
all 1752
imp 1753 89
imp 1754 924
all 1755
all 1756
s 1576
* 1758 5
s 1759
= 1002 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 274
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1757 1774
imp 1775 89
imp 1776 89
imp 254 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 274 127
* 59 1786
= 1787 17
imp 1788 89
imp 1099 1789
imp 1790 89
imp 1791 89
imp 1714 1792
imp 1793 89
imp 1794 89
imp 1785 1795
imp 1796 89
imp 1797 89
imp 1750 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 639 1812
imp 1813 89
imp 1749 1814
imp 1815 89
imp 1742 1816
imp 1668 1817
imp 1556 1818
all 1819
all 1820
all 1821
all 1822
all 1823
imp 952 235
all 1825
all 1826
= 737 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 191
imp 1194 1718
imp 1833 89
imp 1834 89
imp 1170 1835
imp 1836 89
imp 1837 89
imp 1134 1838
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
imp 447 1852
imp 1853 89
imp 1832 1854
imp 1855 89
imp 1856 191
imp 1831 1857
all 1858
all 1859
all 1860
= 634 112
imp 1862 89
all 1863
imp 1864 89
imp 1865 1561
= 113 127
imp 1867 89
all 1868
imp 1869 89
+ 584 112
= 1871 591
= 1002 1613
imp 1873 89
all 1874
imp 1875 89
+ 1618 274
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1610 1885
imp 1886 89
imp 1887 89
imp 254 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 634 1145
imp 1897 89
all 1898
imp 1899 89
+ 1150 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1142 1909
imp 1910 89
imp 1911 89
imp 254 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1644
imp 1921 89
imp 1922 89
imp 1896 1923
imp 1924 89
imp 1925 89
imp 1872 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1870 1940
imp 1941 89
imp 1866 1942
imp 1943 89
imp 1865 191
imp 1920 1718
imp 1946 89
imp 1947 89
imp 1896 1948
imp 1949 89
imp 1950 89
imp 1872 1951
imp 1952 89
imp 1953 89
all 1954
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
imp 1870 1965
imp 1966 89
imp 1945 1967
imp 1968 89
imp 1969 104
imp 1944 1970
all 1971
all 1972
all 1973
all 1974
imp 180 1331
= 992 127
imp 1065 1388
imp 1978 89
imp 1979 89
imp 1358 1980
imp 1981 89
imp 1982 89
imp 1977 1983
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
imp 92 1997
imp 1998 89
imp 1976 1999
imp 2000 89
all 2001
= 634 373
imp 2003 89
all 2004
imp 2005 89
imp 2006 191
= 737 127
imp 2008 89
all 2009
imp 2010 89
+ 861 112
= 2012 591
= 169 1576
imp 2014 89
all 2015
imp 2016 89
imp 2017 924
all 2018
all 2019
s 1143
* 2021 5
s 2022
= 634 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 254 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1718
imp 2049 89
imp 2050 89
imp 1896 2051
imp 2052 89
imp 2053 89
imp 2013 2054
imp 2055 89
imp 2056 89
all 2057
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
imp 2011 2068
imp 2069 89
imp 2007 2070
imp 2071 89
+ 872 1
= 2073 373
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 737 633
imp 2079 89
all 2080
imp 2081 89
= 2012 1038
= 1002 1689
imp 2084 89
all 2085
imp 2086 89
+ 1694 274
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 1686 2096
imp 2097 89
imp 2098 89
imp 254 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2048 1792
imp 2108 89
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
imp 2083 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2082 2127
imp 2128 89
imp 2078 2129
imp 2130 89
imp 2072 2131
imp 1944 2132
all 2133
all 2134
all 2135
all 2136
imp 1856 89
all 2138
imp 2139 89
all 2140
all 2141
= 634 1074
imp 2143 89
all 2144
imp 2145 89
+ 1079 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 1072 2155
imp 2156 89
imp 2157 89
imp 254 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1560 191
imp 1638 1718
imp 2168 89
imp 2169 89
imp 1603 2170
imp 2171 89
imp 2172 89
imp 1568 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1566 2187
imp 2188 89
imp 2167 2189
imp 2190 89
= 17 59
imp 2192 89
imp 2191 2193
imp 2194 89
imp 2195 89
imp 2166 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
all 2207
all 2208
imp 447 201
imp 117 191
imp 2211 89
imp 2210 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
all 2217
all 2218
imp 1201 191
imp 1284 1718
imp 2221 89
imp 2222 89
imp 1247 2223
imp 2224 89
imp 2225 89
imp 1210 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1208 2240
imp 2241 89
imp 2220 2242
imp 2243 89
= 127 59
imp 2245 89
imp 2244 2246
imp 2247 89
imp 2248 89
imp 1194 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2191 2192
imp 2166 2258
imp 2257 2259
all 2260
all 2261
all 2262
all 2263
all 2264
imp 2077 191
imp 2107 2051
imp 2267 89
imp 2268 89
imp 2083 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2082 2283
imp 2284 89
imp 2266 2285
imp 2286 89
* 373 5
* 1 168
= 2288 2289
imp 2287 2290
imp 1944 2291
all 2292
all 2293
all 2294
all 2295
= 17 0
imp 1560 2297
* 59 584
= 2299 17
imp 2300 89
imp 1099 2301
imp 2302 89
imp 2303 89
imp 1638 2304
imp 2305 89
imp 2306 89
imp 1603 2307
imp 2308 89
imp 2309 89
imp 1568 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 1566 2324
imp 2325 89
imp 2298 2326
imp 2327 89
imp 1672 1561
imp 1714 1644
imp 2330 89
imp 2331 89
imp 1603 2332
imp 2333 89
imp 2334 89
imp 1679 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 1677 2349
imp 2350 89
imp 2329 2351
imp 2352 89
imp 1566 1867
+ 274 1
= 2355 127
imp 2356 89
all 2357
imp 2358 89
imp 2359 191
imp 2360 89
imp 2354 2361
imp 2362 89
* 5 373
= 2364 70
imp 2363 2365
imp 2353 2366
imp 2328 2367
all 2368
all 2369
all 2370
all 2371
all 2372
+ 994 51
= 169 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 924
all 2379
all 2380
+ 762 51
s 2382
* 2383 5
s 2384
= 634 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 127
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2398 89
imp 2381 2399
imp 2400 89
imp 2401 89
imp 254 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
+ 584 51
= 1197 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 191
+ 2411 1
= 2417 591
imp 2418 89
all 2419
imp 2420 89
+ 795 51
+ 2422 112
= 2423 994
+ 1248 51
= 169 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 924
all 2430
all 2431
+ 1256 51
s 2433
* 2434 5
s 2435
= 634 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 127
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2432 2450
imp 2451 89
imp 2452 89
imp 254 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 1718
imp 2462 89
imp 2463 89
imp 1247 2464
imp 2465 89
imp 2466 89
imp 2424 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2421 2481
imp 2482 89
imp 2416 2483
imp 2484 89
imp 2485 2246
imp 2486 89
imp 2487 89
imp 2410 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 135 127
imp 1566 2497
imp 2359 1561
imp 2499 89
imp 2498 2500
imp 2501 89
imp 2244 2193
imp 2503 89
imp 2504 89
imp 1194 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 2192
imp 2502 2514
imp 2496 2515
all 2516
all 2517
all 2518
all 2519
all 2520
= 634 0
imp 2522 89
all 2523
imp 2524 89
imp 2525 191
= 2 127
imp 2527 89
all 2528
imp 2529 89
= 1333 591
imp 1382 1718
imp 2532 89
imp 2533 89
imp 1896 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2530 2551
imp 2552 89
imp 2526 2553
imp 2554 89
imp 2555 2193
imp 2556 89
imp 2557 89
imp 1382 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 1442
all 2567
all 2568
* 5 584
s 2570
+ 2571 1
= 2572 280
imp 2573 89
all 2574
imp 2575 89
+ 285 2570
= 127 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 273 2584
imp 258 2585
all 2586
all 2587
imp 2588 1430
imp 2589 89
imp 2590 89
imp 254 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1442
all 2600
all 2601
imp 2214 354
all 2603
all 2604
all 2605
imp 868 1457
imp 2607 89
imp 2608 89
imp 254 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
* 5 762
s 2618
+ 2619 1
= 2620 280
imp 2621 89
all 2622
imp 2623 89
+ 285 2618
= 127 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 273 2632
imp 1472 2633
all 2634
all 2635
imp 2636 1491
imp 2637 89
imp 2638 89
imp 254 2639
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
imp 2636 1526
imp 2660 89
imp 2661 89
imp 254 2662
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
= 169 1038
imp 2677 89
all 2678
imp 2679 89
imp 2680 2633
all 2681
all 2682
* 1743 5
s 2684
= 737 2685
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
imp 254 2702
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
+ 861 1
= 2719 274
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
= 2355 584
imp 2725 89
all 2726
imp 2727 89
+ 762 112
= 2729 795
= 1002 1259
imp 2731 89
all 2732
imp 2733 89
+ 1264 274
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 1255 2743
imp 2744 89
imp 2745 89
imp 254 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 634 1578
imp 2755 89
all 2756
imp 2757 89
+ 1583 127
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 1575 2767
imp 2768 89
imp 2769 89
imp 254 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1718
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
imp 1065 2807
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
s 146
+ 2822 1
= 2823 148
imp 2824 89
all 2825
imp 2826 89
imp 108 2827
imp 319 2828
imp 1865 2829
all 2830
all 2831
all 2832
all 2833
s 133
+ 2835 1
= 2836 135
imp 2837 89
all 2838
imp 2839 89
imp 108 2840
imp 1865 2841
all 2842
all 2843
all 2844
all 2845
imp 860 235
all 2847
all 2848
imp 235 2849
all 2850
= 169 1143
imp 2852 89
all 2853
imp 2854 89
imp 2855 924
all 2856
all 2857
s 1038
* 2859 5
s 2860
= 634 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 127
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
imp 2874 89
imp 2858 2875
imp 2876 89
imp 2877 89
imp 254 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 2719 635
imp 2887 89
all 2888
imp 2889 89
imp 2890 191
= 1002 584
imp 2892 89
all 2893
imp 2894 89
+ 1003 112
= 2896 795
= 634 1760
imp 2898 89
all 2899
imp 2900 89
+ 1765 127
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2909 89
imp 1757 2910
imp 2911 89
imp 2912 89
imp 254 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1718
imp 2922 89
imp 2923 89
imp 2754 2924
imp 2925 89
imp 2926 89
imp 2897 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2895 2941
imp 2942 89
imp 2891 2943
imp 2944 89
imp 2945 2804
imp 2946 89
imp 2947 89
imp 2886 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2710 186
imp 2956 2957
imp 565 2958
imp 432 2959
all 2960
all 2961
all 2962
all 2963
= 239 112
imp 2965 89
all 2966
imp 2967 89
imp 2647 186
imp 2815 2969
imp 2968 2970
imp 432 2971
all 2972
all 2973
all 2974
all 2975
= 231 992
imp 2977 89
all 2978
imp 2979 89
+ 112 17
= 231 2981
imp 2980 2982
+ 992 1
= 2984 51
imp 2985 89
all 2986
imp 2987 89
imp 2988 191
imp 2989 89
imp 2983 2990
imp 2991 89
imp 495 1561
= 1871 127
imp 1358 1923
imp 2995 89
imp 2996 89
imp 2994 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 121 3011
imp 3012 89
imp 2993 3013
imp 3014 89
imp 3015 89
imp 2992 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
all 3024
all 3025
= 18 112
imp 1870 3027
imp 132 1561
imp 3029 89
imp 3028 3030
imp 3031 89
imp 1870 444
imp 132 191
imp 3034 89
imp 3033 3035
imp 3036 89
imp 3037 104
imp 3032 3038
all 3039
all 3040
all 3041
all 3042
= 231 1786
imp 3044 89
all 3045
imp 3046 89
imp 3047 2977
+ 1786 1
= 3049 51
imp 3050 89
all 3051
imp 3052 89
imp 3053 191
imp 3054 89
imp 3048 3055
imp 3056 89
= 7 127
imp 3058 89
all 3059
imp 3060 89
imp 3061 2297
= 1567 127
imp 1358 2307
imp 3064 89
imp 3065 89
imp 3063 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 707 3080
imp 3081 89
imp 3062 3082
imp 3083 89
imp 3084 89
imp 3057 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 2992 3015
imp 3090 3091
all 3092
all 3093
all 3094
all 3095
imp 3061 1561
imp 1358 1647
imp 3098 89
imp 3099 89
imp 3063 3100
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
imp 707 3114
imp 3115 89
imp 3097 3116
imp 3117 89
imp 3118 89
imp 3057 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 104
imp 3090 3125
all 3126
all 3127
all 3128
all 3129
+ 762 591
= 231 3131
imp 3132 89
all 3133
imp 3134 89
+ 591 584
= 231 3136
imp 3135 3137
+ 3131 1
= 3139 51
imp 3140 89
all 3141
imp 3142 89
imp 3143 191
imp 3144 89
imp 3138 3145
imp 3146 89
= 7 591
imp 3148 89
all 3149
imp 3150 89
imp 3151 1561
+ 591 1
= 3153 5
imp 3154 89
all 3155
imp 3156 89
+ 994 112
= 3158 127
= 634 1222
imp 3160 89
all 3161
imp 3162 89
+ 1227 127
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 89
imp 1218 3172
imp 3173 89
imp 3174 89
imp 254 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 1644
imp 3184 89
imp 3185 89
imp 1358 3186
imp 3187 89
imp 3188 89
imp 3159 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3157 3203
imp 3204 89
imp 3152 3205
imp 3206 89
imp 3207 89
imp 3147 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 2246
imp 3214 89
imp 3215 89
imp 1194 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
+ 584 274
= 231 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 3044
+ 3225 1
= 3231 51
imp 3232 89
all 3233
imp 3234 89
imp 3235 191
imp 3236 89
imp 3230 3237
imp 3238 89
= 7 274
imp 3240 89
all 3241
imp 3242 89
imp 3243 1561
= 2355 5
imp 3245 89
all 3246
imp 3247 89
= 2729 127
imp 2778 1644
imp 3250 89
imp 3251 89
imp 1358 3252
imp 3253 89
imp 3254 89
imp 3249 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3248 3269
imp 3270 89
imp 3244 3271
imp 3272 89
imp 3273 89
imp 3239 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 2192
imp 2166 3280
imp 3224 3281
all 3282
all 3283
all 3284
all 3285
all 3286
imp 3137 89
all 3288
imp 3289 89
imp 3290 3226
+ 3136 1
= 3292 51
imp 3293 89
all 3294
imp 3295 89
imp 3296 191
imp 3297 89
imp 3291 3298
imp 3299 89
= 7 584
imp 3301 89
all 3302
imp 3303 89
imp 3304 1561
= 1204 5
imp 3306 89
all 3307
imp 3308 89
= 1209 127
imp 1284 1644
imp 3311 89
imp 3312 89
imp 1358 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3309 3330
imp 3331 89
imp 3305 3332
imp 3333 89
imp 3334 89
imp 3300 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 2804
imp 3341 89
imp 3342 89
imp 1065 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
= 737 274
imp 3352 89
all 3353
imp 3354 89
imp 3355 191
= 2355 112
imp 3357 89
all 3358
imp 3359 89
= 2729 584
imp 1170 2781
imp 3362 89
imp 3363 89
imp 3361 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3360 3378
imp 3379 89
imp 3356 3380
imp 3381 89
imp 3382 2804
imp 3383 89
imp 3384 89
imp 1065 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 2992 3393
imp 3351 3394
all 3395
all 3396
all 3397
all 3398
imp 201 2214
all 3400
all 3401
all 3402
* 5 3131
s 3404
+ 3405 1
= 3406 280
imp 3407 89
all 3408
imp 3409 89
+ 285 3404
= 127 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3410 3416
imp 3417 89
imp 273 3418
imp 1472 3419
all 3420
all 3421
imp 3422 1491
imp 3423 89
imp 3424 89
imp 254 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
s 3225
+ 3434 1
= 3435 274
imp 3436 89
all 3437
imp 3438 89
imp 3439 191
= 2355 3225
imp 3441 89
all 3442
imp 3443 89
+ 795 762
= 2729 3445
+ 1248 1219
= 169 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 924
all 3452
all 3453
+ 1256 1135
s 3455
* 3456 5
s 3457
= 1002 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 274
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
imp 3471 89
imp 3454 3472
imp 3473 89
imp 3474 89
imp 254 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 2781
imp 3484 89
imp 3485 89
imp 3446 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3444 3500
imp 3501 89
imp 3440 3502
imp 3503 89
imp 3504 2804
imp 3505 89
imp 3506 89
imp 1065 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
= 239 127
imp 3516 89
all 3517
imp 3518 89
s 3136
+ 3520 1
= 3521 584
imp 3522 89
all 3523
imp 3524 89
imp 3525 191
= 1204 3136
imp 3527 89
all 3528
imp 3529 89
+ 994 795
= 1209 3531
+ 1211 1248
= 169 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 924
all 3538
all 3539
+ 1219 1256
s 3541
* 3542 5
s 3543
= 1002 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 274
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
imp 3557 89
imp 3540 3558
imp 3559 89
imp 3560 89
imp 254 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 2223
imp 3570 89
imp 3571 89
imp 3532 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3530 3586
imp 3587 89
imp 3526 3588
imp 3589 89
imp 3590 2246
imp 3591 89
imp 3592 89
imp 1194 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
* 5 3445
s 3602
+ 3603 1
= 3604 280
imp 3605 89
all 3606
imp 3607 89
+ 285 3602
= 127 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
imp 273 3616
imp 1069 3617
all 3618
all 3619
imp 3620 1088
imp 3621 89
imp 3622 89
imp 254 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
= 737 5
imp 3632 89
all 3633
imp 3634 89
imp 3631 3635
imp 3601 3636
imp 3519 3637
imp 3047 3638
= 239 274
imp 3640 89
all 3641
imp 3642 89
s 3131
+ 3644 1
= 3645 591
imp 3646 89
all 3647
imp 3648 89
imp 3649 191
= 3153 3131
imp 3651 89
all 3652
imp 3653 89
+ 1135 994
= 3158 3655
v n16
+ 3657 1211
= 169 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 924
all 3663
all 3664
s 3447
* 3666 5
s 3667
= 1002 3668
imp 3669 89
all 3670
imp 3671 89
* 1 3668
+ 3673 274
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3672 3679
imp 3680 89
imp 3681 89
imp 3665 3682
imp 3683 89
imp 3684 89
imp 254 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3183 1718
imp 3694 89
imp 3695 89
imp 3693 3696
imp 3697 89
imp 3698 89
imp 3656 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3654 3713
imp 3714 89
imp 3650 3715
imp 3716 89
imp 3717 2804
imp 3718 89
imp 3719 89
imp 1920 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
* 5 3531
s 3729
+ 3730 1
= 3731 280
imp 3732 89
all 3733
imp 3734 89
+ 285 3729
= 127 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 273 3743
imp 1034 3744
all 3745
all 3746
= 737 1040
imp 3748 89
all 3749
imp 3750 89
+ 1045 112
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 3747 3760
imp 3761 89
imp 3762 89
imp 254 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 186
imp 3728 3772
imp 3643 3773
imp 3229 3774
all 3775
s 3445
+ 3777 1
= 3778 274
imp 3779 89
all 3780
imp 3781 89
imp 3782 191
= 2355 3445
imp 3784 89
all 3785
imp 3786 89
= 2729 3455
v n17
+ 3789 3657
= 169 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 924
all 3795
all 3796
s 3533
* 3798 5
s 3799
= 1002 3800
imp 3801 89
all 3802
imp 3803 89
* 1 3800
+ 3805 274
= 17 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3804 3811
imp 3812 89
imp 3813 89
imp 3797 3814
imp 3815 89
imp 3816 89
imp 254 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 2781
imp 3826 89
imp 3827 89
imp 3788 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3787 3842
imp 3843 89
imp 3783 3844
imp 3845 89
imp 3846 2804
imp 3847 89
imp 3848 89
imp 1065 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
* 5 3655
s 3858
+ 3859 1
= 3860 280
imp 3861 89
all 3862
imp 3863 89
+ 285 3858
= 127 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 273 3872
imp 1472 3873
all 3874
all 3875
imp 3876 1491
imp 3877 89
imp 3878 89
imp 254 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 186
imp 3857 3888
imp 2968 3889
imp 3290 3890
all 3891
all 3892
hyp
spec 2975 2981 3894
spec 3893 17 3895
spec 3776 5 3896
spec 3639 1 3897
= 113 992
imp 3899 89
all 3900
imp 3901 89
imp 707 235
imp 432 3903
imp 108 235
imp 319 3905
all 3906
spec 125 51 3894
spec 3907 17 3908
spec 3904 2981 3909
= 231 238
imp 3911 89
all 3912
imp 3913 89
= 239 5
imp 3915 89
all 3916
imp 3917 89
imp 3918 235
imp 3914 3919
spec 3907 238 3908
spec 3920 17 3921
spec 102 51 3894
mp 3914 3922 3923
mp 2968 3924 3894
mp 565 3910 3925
+ 17 112
= 3927 2981
spec 3900 112 3894
= 1 992
+ 1 127
= 128 3931
spec 15 112 3894
spec 3932 17 3933
refl 2981
law 3935
subst 3930 2981 3927 3934 3936
mp 3928 3929 3937
intro 3938
mp 3902 3926 3939
mp 2980 3898 3940
mp 2968 3941 3894
+ 127 51
+ 3943 112
= 231 3944
imp 3945 89
all 3946
imp 3947 89
+ 51 2981
+ 112 51
+ 3950 17
= 3949 3951
imp 3948 3952
+ 3944 1
= 3954 51
imp 3955 89
all 3956
imp 3957 89
= 2981 0
imp 3958 3959
imp 3960 89
imp 3953 3961
imp 3962 89
+ 591 51
+ 3964 584
= 231 3965
imp 3966 89
all 3967
imp 3968 89
+ 2411 274
= 231 3970
imp 3969 3971
+ 3965 1
= 3973 51
imp 3974 89
all 3975
imp 3976 89
imp 3977 191
imp 3978 89
imp 3972 3979
imp 3980 89
imp 3981 3335
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 2804
imp 3987 89
imp 3988 89
imp 1065 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
+ 2382 591
= 231 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 3966
+ 3998 1
= 4004 51
imp 4005 89
all 4006
imp 4007 89
imp 4008 191
imp 4009 89
imp 4003 4010
imp 4011 89
imp 4012 3208
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 2246
imp 4018 89
imp 4019 89
imp 1194 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 274 51
+ 4029 127
= 231 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 3945
+ 4030 1
= 4036 51
imp 4037 89
all 4038
imp 4039 89
imp 4040 191
imp 4041 89
imp 4035 4042
imp 4043 89
= 737 584
imp 4045 89
all 4046
imp 4047 89
imp 4048 191
= 1204 112
imp 4050 89
all 4051
imp 4052 89
= 1209 584
imp 1170 2223
imp 4055 89
imp 4056 89
imp 4054 4057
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
imp 4053 4071
imp 4072 89
imp 4049 4073
imp 4074 89
imp 4075 2246
imp 4076 89
imp 4077 89
imp 1194 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4044 4086
imp 4028 4087
+ 2422 762
= 231 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 3999
+ 4089 1
= 4095 51
imp 4096 89
all 4097
imp 4098 89
imp 4099 191
imp 4100 89
imp 4094 4101
imp 4102 89
= 7 762
imp 4104 89
all 4105
imp 4106 89
imp 4107 1561
+ 762 1
= 4109 5
imp 4110 89
all 4111
imp 4112 89
+ 1135 112
= 4114 127
= 169 3657
imp 4116 89
all 4117
imp 4118 89
imp 4119 924
all 4120
all 4121
s 1248
* 4123 5
s 4124
= 634 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 127
= 17 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
imp 4138 89
imp 4122 4139
imp 4140 89
imp 4141 89
imp 254 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 1644
imp 4151 89
imp 4152 89
imp 1358 4153
imp 4154 89
imp 4155 89
imp 4115 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4113 4170
imp 4171 89
imp 4108 4172
imp 4173 89
imp 4174 89
imp 4103 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 2804
imp 4181 89
imp 4182 89
imp 1920 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 3971 89
all 4192
imp 4193 89
imp 4194 4031
+ 3970 1
= 4196 51
imp 4197 89
all 4198
imp 4199 89
imp 4200 191
imp 4201 89
imp 4195 4202
imp 4203 89
= 737 591
imp 4205 89
all 4206
imp 4207 89
imp 4208 191
= 3153 112
imp 4210 89
all 4211
imp 4212 89
= 3158 584
imp 1170 3696
imp 4215 89
imp 4216 89
imp 4214 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4213 4231
imp 4232 89
imp 4209 4233
imp 4234 89
imp 4235 2804
imp 4236 89
imp 4237 89
imp 1920 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4204 4246
imp 4191 4247
all 4248
+ 2374 584
= 231 4250
imp 4251 89
all 4252
imp 4253 89
+ 2422 274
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
imp 4266 3335
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 2804
imp 4272 89
imp 4273 89
imp 1065 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
+ 3964 112
= 231 4283
imp 4284 89
all 4285
imp 4286 89
+ 2411 17
= 231 4288
imp 4287 4289
+ 4283 1
= 4291 51
imp 4292 89
all 4293
imp 4294 89
imp 4295 191
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 3393
imp 4282 4300
all 4301
all 4302
spec 3398 3950 3894
spec 4303 17 4304
spec 4249 5 4305
spec 4088 2981 4306
mp 3997 4307 3894
imp 3945 4044
= 8 4030
= 25 3970
imp 4311 89
all 4312
imp 4313 89
imp 4314 4310
= 4196 17
imp 4316 89
all 4317
imp 4318 89
imp 4319 191
imp 4320 89
imp 4315 4321
imp 4322 89
imp 4310 4323
all 4324
spec 3402 3951 3894
spec 4325 51 4326
spec 4309 2981 4327
+ 51 992
= 4329 1
+ 51 3927
= 1 3944
= 3944 1
+ 51 112
+ 4334 17
+ 51 127
+ 4336 112
= 4337 1
= 4329 231
refl 3949
law 4340
subst 4339 2981 3927 3934 4341
+ 4336 1
+ 51 128
= 4343 4344
+ 51 5
+ 4346 1
+ 51 8
= 4347 4348
all 4349
spec 23 51 3894
spec 4350 112 4351
spec 4345 17 4352
subst 4338 3949 4331 4342 4353
+ 1 112
= 3944 4355
spec 3932 51 3933
refl 3951
law 4358
subst 4356 3950 4334 4357 4359
subst 4333 4335 4331 4354 4360
subst 4332 3951 4331 4361 4359
subst 4330 4331 3951 4362 4342
mp 3952 4328 4363
mp 3963 4308 4364
mp 3515 3942 4365
mp 3433 4366 3894
intro 4367
intro 4368
gen 4369
gen 4370
intro 4371
gen 4372
gen 4373
intro 4374
imp 3037 89
all 4376
= 25 274
imp 4378 89
all 4379
imp 4380 89
imp 4381 433
= 2355 17
imp 4383 89
all 4384
imp 4385 89
imp 4386 191
imp 4387 89
imp 4382 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
spec 2218 17 3894
spec 4393 5 4394
= 25 18
= 13 42
= 5 17
imp 4397 4398
spec 46 1 3894
spec 45 5 4400
spec 4399 17 4401
= 135 1
= 1 2981
refl 18
law 4405
subst 4404 18 112 3894 4406
mp 3033 3894 3894
intro 4408
intro 4409
mp 3036 3894 4410
intro 4411
dne 4412
spec 1868 5 3894
mp 3027 4414 3894
intro 4415
mp 1870 4413 4416
subst 4403 112 18 4407 4417
mp 4396 4402 4418
subst 2363 1 5 4419 3894
mp 3032 3894 4420
intro 4421
gen 4422
mp 4377 4395 4423
intro 4424
dne 4425
intro 4426
gen 4427
gen 4428
gen 4429
mp 3403 4375 4430
intro 4431
imp 1099 89
all 4433
spec 988 17 3894
= 634 584
imp 4436 89
all 4437
imp 4438 89
imp 4439 191
= 1204 127
imp 4441 89
all 4442
imp 4443 89
= 1209 591
imp 1896 2223
imp 4446 89
imp 4447 89
imp 4445 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4444 4462
imp 4463 89
imp 4440 4464
imp 4465 89
imp 4466 2246
imp 4467 89
imp 4468 89
imp 1194 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 3340 89
all 4478
= 231 2729
imp 4480 89
all 4481
imp 4482 89
+ 591 17
= 231 4484
imp 4483 4485
+ 2729 1
= 4487 51
imp 4488 89
all 4489
imp 4490 89
imp 4491 191
imp 4492 89
imp 4486 4493
imp 4494 89
imp 4495 3016
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
spec 3025 127 3894
spec 4503 112 4504
= 1002 591
imp 4506 89
all 4507
imp 4508 89
imp 4509 191
= 3153 274
imp 4511 89
all 4512
imp 4513 89
= 3158 762
imp 1603 3696
imp 4516 89
imp 4517 89
imp 4515 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4514 4532
imp 4533 89
imp 4510 4534
imp 4535 89
= 274 59
imp 4537 89
imp 4536 4538
imp 4539 89
imp 4540 89
imp 1920 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
= 127 70
imp 4550 89
imp 4466 4551
imp 4552 89
imp 4553 89
imp 1030 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
spec 4547 5 3894
spec 4557 1 3894
mp 1065 3894 3894
+ 51 17
= 4563 1786
imp 3229 4564
imp 3235 2297
imp 4566 89
imp 4565 4567
imp 4568 89
imp 3151 2297
imp 3183 2304
imp 4571 89
imp 4572 89
imp 1358 4573
imp 4574 89
imp 4575 89
imp 3159 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 3157 4590
imp 4591 89
imp 4570 4592
imp 4593 89
imp 4594 89
imp 3147 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 3300 3334
imp 4600 4601
= 231 3445
imp 4603 89
all 4604
imp 4605 89
imp 4606 3132
+ 3445 1
= 4608 51
imp 4609 89
all 4610
imp 4611 89
imp 4612 191
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4107 2297
imp 4150 2304
imp 4618 89
imp 4619 89
imp 1358 4620
imp 4621 89
imp 4622 89
imp 4115 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4113 4637
imp 4638 89
imp 4617 4639
imp 4640 89
imp 4641 89
imp 4616 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 3147 3207
imp 4647 4648
all 4649
+ 994 127
= 231 4651
imp 4652 89
all 4653
imp 4654 89
= 231 1209
imp 4655 4656
+ 4651 1
= 4658 51
imp 4659 89
all 4660
imp 4661 89
imp 4662 191
imp 4663 89
imp 4657 4664
imp 4665 89
imp 4666 3085
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4656 89
all 4672
imp 4673 89
+ 762 17
= 231 4675
imp 4674 4676
+ 1209 1
= 4678 51
imp 4679 89
all 4680
imp 4681 89
imp 4682 191
imp 4683 89
imp 4677 4684
imp 4685 89
imp 4686 3015
imp 4671 4687
all 4688
all 4689
spec 3095 274 3894
spec 4690 127 4691
spec 4650 1 4692
spec 4602 17 4693
mp 3340 4694 3894
mp 4569 4695 3894
mp 3382 3894 4696
imp 4616 4175
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 4538
imp 4703 89
imp 4704 89
imp 1920 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
= 231 3531
imp 4714 89
all 4715
imp 4716 89
imp 4717 4603
+ 3531 1
= 4719 51
imp 4720 89
all 4721
imp 4722 89
imp 4723 191
imp 4724 89
imp 4718 4725
imp 4726 89
= 7 795
imp 4728 89
all 4729
imp 4730 89
imp 4731 1561
+ 795 1
= 4733 5
imp 4734 89
all 4735
imp 4736 89
+ 1256 112
= 4738 127
= 169 3789
imp 4740 89
all 4741
imp 4742 89
imp 4743 924
all 4744
all 4745
s 1211
* 4747 5
s 4748
= 634 4749
imp 4750 89
all 4751
imp 4752 89
* 1 4749
+ 4754 127
= 17 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4753 4760
imp 4761 89
imp 4762 89
imp 4746 4763
imp 4764 89
imp 4765 89
imp 254 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 1644
imp 4775 89
imp 4776 89
imp 1358 4777
imp 4778 89
imp 4779 89
imp 4739 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4737 4794
imp 4795 89
imp 4732 4796
imp 4797 89
imp 4798 89
imp 4727 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
= 584 59
imp 4805 89
imp 4804 4806
imp 4807 89
imp 4808 89
imp 1638 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 3213 4550
imp 1030 4818
imp 4817 4819
= 231 3655
imp 4821 89
all 4822
imp 4823 89
imp 4824 4714
+ 3655 1
= 4826 51
imp 4827 89
all 4828
imp 4829 89
imp 4830 191
imp 4831 89
imp 4825 4832
imp 4833 89
= 7 994
imp 4835 89
all 4836
imp 4837 89
imp 4838 1561
+ 994 1
= 4840 5
imp 4841 89
all 4842
imp 4843 89
+ 1219 112
= 4845 127
v n18
= 169 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 924
all 4852
all 4853
s 3657
* 4855 5
s 4856
= 634 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 127
= 17 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
imp 4870 89
imp 4854 4871
imp 4872 89
imp 4873 89
imp 254 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 1644
imp 4883 89
imp 4884 89
imp 1358 4885
imp 4886 89
imp 4887 89
imp 4846 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4844 4902
imp 4903 89
imp 4839 4904
imp 4905 89
imp 4906 89
imp 4834 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
= 591 59
imp 4913 89
imp 4912 4914
imp 4915 89
imp 4916 89
imp 2778 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4702 4537
imp 1920 4926
imp 4925 4927
all 4928
= 231 3455
imp 4930 89
all 4931
imp 4932 89
imp 4933 4821
+ 3455 1
= 4935 51
imp 4936 89
all 4937
imp 4938 89
imp 4939 191
imp 4940 89
imp 4934 4941
imp 4942 89
= 7 1135
imp 4944 89
all 4945
imp 4946 89
imp 4947 1561
+ 1135 1
= 4949 5
imp 4950 89
all 4951
imp 4952 89
+ 1248 112
= 4954 127
v n19
= 169 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 924
all 4961
all 4962
s 3789
* 4964 5
s 4965
= 634 4966
imp 4967 89
all 4968
imp 4969 89
* 1 4966
+ 4971 127
= 17 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4970 4977
imp 4978 89
imp 4979 89
imp 4963 4980
imp 4981 89
imp 4982 89
imp 254 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 1644
imp 4992 89
imp 4993 89
imp 1358 4994
imp 4995 89
imp 4996 89
imp 4955 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 4953 5011
imp 5012 89
imp 4948 5013
imp 5014 89
imp 5015 89
imp 4943 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 2246
imp 5022 89
imp 5023 89
imp 1284 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 4804 2192
imp 1638 5033
imp 5032 5034
all 5035
all 5036
+ 1219 591
= 231 5038
imp 5039 89
all 5040
imp 5041 89
+ 1256 584
= 231 5043
imp 5042 5044
+ 5038 1
= 5046 51
imp 5047 89
all 5048
imp 5049 89
imp 5050 191
imp 5051 89
imp 5045 5052
imp 5053 89
imp 5054 3208
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 2246
imp 5060 89
imp 5061 89
imp 1194 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
+ 1135 274
= 231 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 4652
+ 5071 1
= 5077 51
imp 5078 89
all 5079
imp 5080 89
imp 5081 191
imp 5082 89
imp 5076 5083
imp 5084 89
imp 5085 3274
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 2192
imp 2166 5091
imp 5070 5092
all 5093
all 5094
all 5095
spec 3286 274 3894
spec 5096 127 5097
spec 5037 112 5098
spec 4929 5 5099
spec 4820 1 5100
mp 4713 5101 3894
mp 1065 5102 3894
mp 3340 5103 3894
mp 2803 4697 5104
intro 5105
mp 3384 4562 5106
intro 5107
mp 3387 4561 5108
intro 5109
mp 4559 4560 5110
intro 5111
mp 4549 3894 5112
intro 5113
gen 5114
mp 4479 4505 5115
intro 5116
dne 5117
mp 4477 3894 5118
intro 5119
gen 5120
mp 4434 4435 5121
intro 5122
dne 5123
intro 5124
intro 5125
gen 5126
gen 5127
gen 5128
gen 5129
mp 3399 4432 5130
intro 5131
= 112 69
= 127 421
= 274 1
* 127 112
= 64 5136
= 1 17
= 2719 1005
imp 5139 89
all 5140
imp 5141 89
+ 1010 584
= 17 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 89
imp 1001 5151
imp 5152 89
imp 5153 89
imp 254 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
= 737 1145
imp 5163 89
all 5164
imp 5165 89
+ 1150 112
= 17 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5166 5172
imp 5173 89
imp 5174 89
imp 1142 5175
imp 5176 89
imp 5177 89
imp 254 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
= 17 1
imp 5186 5187
imp 1170 5188
= 737 1613
imp 5190 89
all 5191
imp 5192 89
+ 1618 112
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5193 5199
imp 5200 89
imp 5201 89
imp 1610 5202
imp 5203 89
imp 5204 89
imp 254 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 104
imp 1638 5214
all 5215
spec 1541 274 3894
spec 5216 5 5217
spec 5189 112 5218
mp 1194 5219 3894
mp 5162 5220 3894
refl 5
law 5222
subst 5138 5 112 5221 5223
* 127 1
= 5225 5136
= 1 5
= 112 0
imp 3151 5228
* 59 591
= 5230 17
imp 5231 89
imp 1099 5232
imp 5233 89
imp 5234 89
imp 3183 5235
imp 5236 89
imp 5237 89
imp 1358 5238
imp 5239 89
imp 5240 89
imp 3159 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 3157 5255
imp 5256 89
imp 5229 5257
imp 5258 89
imp 5259 89
imp 3147 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 4702 104
imp 4647 5266
imp 4731 2297
imp 4774 2304
imp 5269 89
imp 5270 89
imp 1358 5271
imp 5272 89
imp 5273 89
imp 4739 5274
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
imp 4737 5288
imp 5289 89
imp 5268 5290
imp 5291 89
imp 5292 89
imp 4727 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 4804 104
imp 5298 5299
all 5300
+ 1135 127
= 231 5302
imp 5303 89
all 5304
imp 5305 89
= 231 3158
imp 5306 5307
+ 5302 1
= 5309 51
imp 5310 89
all 5311
imp 5312 89
imp 5313 191
imp 5314 89
imp 5308 5315
imp 5316 89
imp 5317 3085
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5317 3119
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 104
imp 5322 5328
all 5329
all 5330
spec 3129 584 3894
spec 5331 274 5332
spec 5301 1 5333
spec 5267 17 5334
mp 3213 5335 3894
mp 5265 5336 3894
refl 1
law 5338
subst 5227 1 17 5337 5339
refl 421
law 5341
subst 5226 17 1 5340 5342
subst 5137 112 5 5224 5343
subst 5135 59 421 5344 3894
intro 5345
mp 2245 3894 3894
intro 5347
intro 5348
mp 3214 3894 5349
intro 5350
dne 5351
mp 2245 5346 5352
intro 5353
mp 3213 3894 3894
intro 5355
intro 5356
mp 3214 3894 5357
intro 5358
dne 5359
mp 3213 5354 5360
intro 5361
mp 3215 3894 3894
intro 5363
intro 5364
mp 3217 3894 5365
intro 5366
dne 5367
mp 3215 5362 5368
intro 5369
mp 1194 3894 3894
intro 5371
intro 5372
mp 3217 3894 5373
intro 5374
dne 5375
mp 1194 5370 5376
intro 5377
mp 3218 5378 3894
mp 5134 3894 5379
intro 5380
gen 5381
mp 3220 3894 5382
intro 5383
dne 5384
mp 5133 3894 5385
intro 5386
gen 5387
mp 3223 3894 5388
intro 5389
dne 5390
intro 5391
intro 5392
intro 5393
gen 5394
gen 5395
gen 5396
gen 5397
gen 5398
mp 3287 5132 5399
intro 5400
imp 583 5228
= 2729 274
imp 2778 5235
imp 5404 89
imp 5405 89
imp 1030 5406
imp 5407 89
imp 5408 89
imp 5403 5409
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
imp 5420 89
all 5421
imp 5422 89
imp 4386 5423
imp 5424 89
imp 5402 5425
imp 5426 89
imp 583 191
imp 1030 2781
imp 5429 89
imp 5430 89
imp 5403 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 4386 5445
imp 5446 89
imp 5428 5447
imp 5448 89
= 112 1
imp 5449 5450
imp 5427 5451
imp 4048 1561
imp 1170 3313
imp 5454 89
imp 5455 89
imp 4054 5456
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
imp 5467 89
all 5468
imp 5469 89
imp 4053 5470
imp 5471 89
imp 5453 5472
imp 5473 89
imp 4075 104
imp 5474 5475
all 5476
spec 1974 1 3894
spec 1973 112 5478
spec 5477 17 5479
spec 5452 5 5480
mp 3084 5481 3894
imp 3243 2297
imp 2778 2304
imp 5484 89
imp 5485 89
imp 1358 5486
imp 5487 89
imp 5488 89
imp 3249 5489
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
imp 5500 89
all 5501
imp 5502 89
imp 3248 5503
imp 5504 89
imp 5483 5505
imp 5506 89
imp 5507 89
imp 3239 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 3304 5228
imp 1284 5235
imp 5515 89
imp 5516 89
imp 1358 5517
imp 5518 89
imp 5519 89
imp 3310 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 3309 5534
imp 5535 89
imp 5514 5536
imp 5537 89
imp 5538 89
imp 3300 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 3239 5507
imp 5544 5545
all 4602
+ 795 127
= 231 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 4480
+ 5548 1
= 5554 51
imp 5555 89
all 5556
imp 5557 89
imp 5558 191
imp 5559 89
imp 5553 5560
imp 5561 89
imp 5562 3085
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 4495 3015
imp 5567 5568
all 5569
all 5570
spec 3095 127 3894
spec 5571 112 5572
spec 5547 5 5573
spec 5546 1 5574
mp 5513 5575 3894
mp 3057 5576 3894
mp 3118 5482 5577
intro 5578
mp 3084 3894 3894
intro 5580
intro 5581
mp 3086 3894 5582
intro 5583
dne 5584
mp 3084 5579 5585
intro 5586
mp 3057 3894 3894
intro 5588
intro 5589
mp 3086 3894 5590
intro 5591
dne 5592
mp 3057 5587 5593
intro 5594
mp 3087 5595 3894
mp 37 3894 5596
intro 5597
gen 5598
mp 3089 3894 5599
intro 5600
dne 5601
intro 5602
intro 5603
gen 5604
gen 5605
gen 5606
gen 5607
mp 3130 5401 5608
intro 5609
= 169 127
imp 5611 89
all 5612
imp 5613 89
imp 5614 2297
= 128 17
imp 5616 89
all 5617
imp 5618 89
= 1567 274
imp 1030 2307
imp 5621 89
imp 5622 89
imp 5620 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5619 5637
imp 5638 89
imp 5615 5639
imp 5640 89
imp 3243 5228
imp 1358 5406
imp 5643 89
imp 5644 89
imp 3249 5645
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
imp 3248 5659
imp 5660 89
imp 5642 5661
imp 5662 89
= 4346 992
imp 3047 5664
imp 3053 1561
imp 5666 89
imp 5665 5667
imp 5668 89
= 4346 1786
imp 3229 5670
imp 3235 1561
imp 5672 89
imp 5671 5673
imp 5674 89
imp 3239 104
imp 5675 5676
= 4346 3225
imp 3290 5678
imp 3296 1561
imp 5680 89
imp 5679 5681
imp 5682 89
imp 3300 104
imp 5683 5684
all 5685
= 113 3131
imp 5687 89
all 5688
imp 5689 89
= 18 3136
imp 5690 5691
= 3139 112
imp 5693 89
all 5694
imp 5695 89
imp 5696 1561
imp 5697 89
imp 5692 5698
imp 5699 89
= 25 3136
imp 5690 5701
imp 5696 191
imp 5703 89
imp 5702 5704
imp 5705 89
imp 5706 104
imp 5700 5707
all 5708
all 5709
spec 3042 992 3894
spec 5710 51 5711
spec 5686 1 5712
spec 5677 5 5713
mp 3057 5714 3894
mp 5669 5715 3894
subst 5663 1 5 5716 3894
intro 5717
mp 3084 5718 5585
intro 5719
mp 3057 5720 5593
intro 5721
mp 3087 5722 3894
mp 5641 3894 5723
intro 5724
gen 5725
mp 3089 3894 5726
intro 5727
dne 5728
intro 5729
intro 5730
gen 5731
gen 5732
gen 5733
gen 5734
mp 3096 5610 5735
intro 5736
imp 132 89
= 18 25
= 4355 13
= 112 5
imp 5740 5741
all 5742
spec 46 5 3894
spec 5743 1 5744
spec 44 17 5745
= 2981 1
= 1 135
imp 3248 89
= 8 274
imp 5750 89
all 5751
imp 5752 89
imp 5749 5753
spec 206 112 3894
spec 5754 17 5755
mp 5738 5756 3894
mp 1870 4413 5757
refl 25
law 5759
subst 5748 25 112 5758 5760
mp 3028 3894 3894
intro 5762
intro 5763
mp 3031 3894 5764
intro 5765
dne 5766
mp 1870 5767 5757
subst 5747 112 25 5761 5768
mp 5739 5746 5769
mp 104 3894 5770
intro 5771
mp 3034 3894 3894
intro 5773
intro 5774
mp 3036 3894 5775
intro 5776
dne 5777
mp 132 5778 3894
subst 5227 1 0 5779 5339
mp 3029 3894 3894
intro 5781
intro 5782
mp 3031 3894 5783
intro 5784
dne 5785
mp 132 5786 3894
subst 5187 0 1 5780 5787
mp 104 3894 5788
intro 5789
mp 5738 5772 5790
intro 5791
dne 5792
intro 5793
intro 5794
gen 5795
gen 5796
gen 5797
gen 5798
mp 3043 5737 5799
intro 5800
imp 2982 89
all 5802
imp 5803 89
= 231 18
imp 5804 5805
+ 2981 1
= 5807 51
imp 5808 89
all 5809
imp 5810 89
imp 5811 191
imp 5812 89
imp 5806 5813
imp 5814 89
imp 5815 89
all 5816
= 25 992
imp 5818 89
all 5819
imp 5820 89
= 8 2981
imp 5821 5822
= 2984 17
imp 5824 89
all 5825
imp 5826 89
imp 5827 191
imp 5828 89
imp 5823 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
spec 2218 8 3894
spec 5834 51 5835
imp 3124 89
all 5837
imp 5838 89
imp 812 191
= 1871 274
imp 1030 1948
imp 5842 89
imp 5843 89
imp 5841 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 117 5858
imp 5859 89
imp 5840 5860
imp 5861 89
imp 5862 89
all 5863
spec 2141 1 3894
spec 2140 5 5865
imp 3279 89
all 5867
imp 5868 89
spec 5867 1 3894
= 4346 2981
imp 2980 5871
imp 2988 1561
imp 5873 89
imp 5872 5874
imp 5875 89
imp 5876 5863
imp 5877 89
spec 3122 5 3894
mp 5876 3894 3894
mp 5862 5880 3894
intro 5881
mp 5878 5879 5882
intro 5883
mp 3124 5870 5884
intro 5885
mp 5869 3894 5886
intro 5887
gen 5888
mp 5864 5866 5889
intro 5890
dne 5891
mp 5839 3894 5892
intro 5893
gen 5894
mp 5817 5836 5895
intro 5896
dne 5897
gen 5898
gen 5899
mp 3026 5801 5900
intro 5901
= 112 193
imp 5903 89
all 5904
spec 236 17 3894
mp 565 5906 3925
= 169 635
imp 5908 89
all 5909
imp 5910 89
* 5 795
s 5912
+ 5913 1
= 5914 280
imp 5915 89
all 5916
imp 5917 89
+ 285 5912
= 127 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5918 5924
imp 5925 89
imp 273 5926
imp 5911 5927
all 5928
all 5929
s 373
* 5931 5
s 5932
= 634 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 127
= 17 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
imp 5946 89
imp 5930 5947
imp 5948 89
imp 5949 89
imp 254 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 2680 924
all 5959
all 5960
= 634 2685
imp 5962 89
all 5963
imp 5964 89
+ 2690 127
= 17 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5965 5971
imp 5972 89
imp 5973 89
imp 5961 5974
imp 5975 89
imp 5976 89
imp 254 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
= 1197 373
imp 5986 89
all 5987
imp 5988 89
imp 5989 191
= 2012 994
imp 1247 2051
imp 5992 89
imp 5993 89
imp 5991 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 4208 6008
imp 6009 89
imp 5990 6010
imp 6011 89
imp 6012 2246
imp 6013 89
imp 6014 89
imp 5985 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
= 231 274
imp 6024 89
all 6025
imp 6026 89
= 231 584
imp 6028 89
all 6029
imp 6030 89
= 169 1003
imp 6032 89
all 6033
imp 6034 89
imp 6035 924
all 6036
all 6037
s 861
* 6039 5
s 6040
= 634 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 127
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
imp 6054 89
imp 6038 6055
imp 6056 89
imp 6057 89
imp 254 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
+ 1003 1
= 6067 633
imp 6068 89
all 6069
imp 6070 89
imp 6071 191
= 634 762
imp 6073 89
all 6074
imp 6075 89
= 1678 1135
= 1002 4125
imp 6078 89
all 6079
imp 6080 89
+ 4130 274
= 17 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 6089 89
imp 4122 6090
imp 6091 89
imp 6092 89
imp 254 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 1721
imp 6102 89
imp 6103 89
imp 6077 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6076 6118
imp 6119 89
imp 6072 6120
imp 6121 89
imp 6122 4538
imp 6123 89
imp 6124 89
imp 6066 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
* 5 994
s 6134
+ 6135 1
= 6136 280
imp 6137 89
all 6138
imp 6139 89
+ 285 6134
= 127 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 273 6148
imp 865 6149
all 6150
all 6151
imp 6152 1457
imp 6153 89
imp 6154 89
imp 254 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
= 634 5
imp 6164 89
all 6165
imp 6166 89
imp 6163 6167
imp 6133 6168
imp 319 6169
imp 6031 6170
= 231 591
imp 6172 89
all 6173
imp 6174 89
+ 1143 1
= 6176 635
imp 6177 89
all 6178
imp 6179 89
imp 6180 191
= 1002 795
imp 6182 89
all 6183
imp 6184 89
= 2896 1256
= 1002 4749
imp 6187 89
all 6188
imp 6189 89
+ 4754 274
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6198 89
imp 4746 6199
imp 6200 89
imp 6201 89
imp 254 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 2924
imp 6211 89
imp 6212 89
imp 6186 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6185 6227
imp 6228 89
imp 6181 6229
imp 6230 89
imp 6231 2804
imp 6232 89
imp 6233 89
imp 2886 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
* 5 1135
s 6243
+ 6244 1
= 6245 280
imp 6246 89
all 6247
imp 6248 89
+ 285 6243
= 127 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6249 6255
imp 6256 89
imp 273 6257
imp 2680 6258
all 6259
all 6260
imp 6261 2699
imp 6262 89
imp 6263 89
imp 254 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 186
imp 6242 6273
imp 565 6274
imp 6175 6275
all 6276
= 231 762
imp 6278 89
all 6279
imp 6280 89
+ 1611 1
= 6282 635
imp 6283 89
all 6284
imp 6285 89
imp 6286 191
= 1002 994
imp 6288 89
all 6289
imp 6290 89
= 2896 1219
= 1002 4857
imp 6293 89
all 6294
imp 6295 89
+ 4862 274
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 89
imp 4854 6305
imp 6306 89
imp 6307 89
imp 254 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 2924
imp 6317 89
imp 6318 89
imp 6292 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6291 6333
imp 6334 89
imp 6287 6335
imp 6336 89
imp 6337 2804
imp 6338 89
imp 6339 89
imp 2886 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
* 5 1256
s 6349
+ 6350 1
= 6351 280
imp 6352 89
all 6353
imp 6354 89
+ 285 6349
= 127 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 273 6363
imp 2680 6364
all 6365
all 6366
imp 6367 2699
imp 6368 89
imp 6369 89
imp 254 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 186
imp 6348 6379
imp 565 6380
imp 6281 6381
all 6382
all 6383
spec 2963 127 3894
spec 6384 1 6385
spec 6277 17 6386
spec 6171 5 6387
mp 6027 6388 3894
= 239 6
imp 6390 89
all 6391
imp 6392 89
imp 6393 235
spec 342 51 3894
spec 6394 1 6395
subst 3918 112 193 3894 3894
mp 6393 6396 6397
mp 235 6389 6398
= 6067 112
imp 6400 89
all 6401
imp 6402 89
imp 6403 191
= 113 762
imp 6405 89
all 6406
imp 6407 89
= 1871 1135
imp 6101 1948
imp 6410 89
imp 6411 89
imp 6409 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6408 6426
imp 6427 89
imp 6404 6428
imp 6429 89
imp 6430 4538
imp 6431 89
imp 6432 89
imp 1537 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
subst 6441 112 193 3894 3894
mp 6023 6399 6442
imp 583 6149
all 6444
all 6445
s 2288
= 1002 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 274
= 17 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
imp 6460 89
imp 6446 6461
imp 6462 89
imp 6463 89
imp 254 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
subst 6472 112 193 3894 3894
mp 5958 6443 6473
mp 1831 3894 6474
intro 6475
gen 6476
mp 5905 5907 6477
intro 6478
dne 6479
intro 6480
intro 6481
intro 6482
intro 6483
gen 6484
gen 6485
gen 6486
gen 6487
mp 2976 5902 6488
intro 6489
imp 1069 5927
all 6491
all 6492
imp 6493 1088
imp 6494 89
imp 6495 89
imp 254 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 755 6149
all 6507
all 6508
imp 6509 849
imp 6510 89
imp 6511 89
imp 254 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
spec 907 112 3894
spec 6523 17 6524
= 6067 591
imp 6526 89
all 6527
imp 6528 89
imp 6529 191
= 3153 762
imp 6531 89
all 6532
imp 6533 89
= 3158 1135
imp 6101 3696
imp 6536 89
imp 6537 89
imp 6535 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6534 6552
imp 6553 89
imp 6530 6554
imp 6555 89
imp 6556 2193
imp 6557 89
imp 6558 89
imp 1920 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
= 6176 127
imp 6570 89
all 6571
imp 6572 89
imp 6573 191
= 128 795
imp 6575 89
all 6576
imp 6577 89
= 1567 1256
imp 6210 2170
imp 6580 89
imp 6581 89
imp 6579 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6578 6596
imp 6597 89
imp 6574 6598
imp 6599 89
imp 6600 2193
imp 6601 89
imp 6602 89
imp 2166 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
spec 2208 127 3894
spec 6614 112 6615
imp 1208 2725
= 3153 584
imp 6618 89
all 6619
imp 6620 89
imp 6621 191
imp 6622 89
imp 6617 6623
imp 6624 89
imp 6625 89
all 6626
= 25 762
imp 6628 89
all 6629
imp 6630 89
= 8 591
imp 6631 6632
= 4109 17
imp 6634 89
all 6635
imp 6636 89
imp 6637 191
imp 6638 89
imp 6633 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
spec 2218 274 3894
spec 6644 127 6645
* 5 17
s 6647
+ 6648 1
= 6649 127
imp 6650 89
all 6651
imp 6652 89
= 1002 6648
imp 6654 89
all 6655
imp 6656 89
* 17 112
s 6658
= 2719 6659
imp 6660 89
all 6661
imp 6662 89
+ 6659 1
= 6664 5
imp 6665 89
all 6666
imp 6667 89
= 2719 5
imp 6669 89
all 6670
imp 6671 89
imp 6668 6672
imp 6663 6673
= 1197 17
imp 6675 89
all 6676
imp 6677 89
= 1197 5
imp 6679 89
all 6680
imp 6681 89
imp 108 6682
imp 6678 6683
all 6684
s 64
spec 125 633 3894
spec 6685 6686 6687
spec 6674 112 6688
= 633 6686
= 635 1
imp 6691 6672
spec 110 633 3894
spec 6692 6686 6693
= 635 193
= 6176 762
imp 6696 89
all 6697
imp 6698 89
imp 6699 191
= 4109 795
imp 6701 89
all 6702
imp 6703 89
= 4114 1256
imp 4150 1718
imp 6706 89
imp 6707 89
imp 6210 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6704 6725
imp 6726 89
imp 6700 6727
imp 6728 89
imp 6729 2804
imp 6730 89
imp 6731 89
imp 1638 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
= 169 2433
imp 6741 89
all 6742
imp 6743 89
imp 6744 924
all 6745
all 6746
s 2374
* 6748 5
s 6749
= 634 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 127
= 17 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
imp 6763 89
imp 6747 6764
imp 6765 89
imp 6766 89
imp 254 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
= 6176 2382
imp 6776 89
all 6777
imp 6778 89
imp 6779 191
+ 2382 1
= 6781 795
imp 6782 89
all 6783
imp 6784 89
+ 1135 51
+ 6786 112
= 6787 1256
+ 3657 51
= 169 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 924
all 6794
all 6795
s 2425
* 6797 5
s 6798
= 634 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 127
= 17 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
imp 6812 89
imp 6796 6813
imp 6814 89
imp 6815 89
imp 254 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 1718
imp 6825 89
imp 6826 89
imp 6210 6827
imp 6828 89
imp 6829 89
imp 6788 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6785 6844
imp 6845 89
imp 6780 6846
imp 6847 89
imp 6848 4806
imp 6849 89
imp 6850 89
imp 6775 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
+ 1219 51
= 169 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 924
all 6865
all 6866
s 6786
* 6868 5
s 6869
= 634 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 127
= 17 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
imp 6883 89
imp 6867 6884
imp 6885 89
imp 6886 89
imp 254 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
= 6282 2422
imp 6896 89
all 6897
imp 6898 89
imp 6899 191
+ 2422 1
= 6901 994
imp 6902 89
all 6903
imp 6904 89
+ 2433 112
= 6906 1219
+ 3789 51
= 169 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 924
all 6913
all 6914
+ 1211 51
s 6916
* 6917 5
s 6918
= 634 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 127
= 17 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
imp 6932 89
imp 6915 6933
imp 6934 89
imp 6935 89
imp 254 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 1718
imp 6945 89
imp 6946 89
imp 6316 6947
imp 6948 89
imp 6949 89
imp 6907 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6905 6964
imp 6965 89
imp 6900 6966
imp 6967 89
imp 6968 4914
imp 6969 89
imp 6970 89
imp 6895 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
+ 584 5
= 6980 591
imp 6534 6981
= 4109 591
imp 6983 89
all 6984
imp 6985 89
imp 6986 1561
imp 6987 89
imp 6982 6988
imp 6989 89
= 6282 795
imp 6991 89
all 6992
imp 6993 89
imp 6994 191
= 4733 994
imp 6996 89
all 6997
imp 6998 89
= 4738 1219
imp 4774 1718
imp 7001 89
imp 7002 89
imp 6316 7003
imp 7004 89
imp 7005 89
imp 7000 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 6999 7020
imp 7021 89
imp 6995 7022
imp 7023 89
imp 7024 2193
imp 7025 89
imp 7026 89
imp 2778 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 4537
imp 6990 7036
imp 6979 7037
+ 1576 1
= 7039 2374
imp 7040 89
all 7041
imp 7042 89
imp 7043 191
+ 2374 1
= 7045 1135
imp 7046 89
all 7047
imp 7048 89
+ 6860 112
= 7050 1248
= 1002 4966
imp 7052 89
all 7053
imp 7054 89
+ 4971 274
= 17 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7055 7061
imp 7062 89
imp 7063 89
imp 4963 7064
imp 7065 89
imp 7066 89
imp 254 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
+ 4847 51
= 169 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 924
all 7081
all 7082
s 6789
* 7084 5
s 7085
= 634 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 127
= 17 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
imp 7099 89
imp 7083 7100
imp 7101 89
imp 7102 89
imp 254 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 1718
imp 7112 89
imp 7113 89
imp 7075 7114
imp 7115 89
imp 7116 89
imp 7051 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7049 7131
imp 7132 89
imp 7044 7133
imp 7134 89
= 762 59
imp 7136 89
imp 7135 7137
imp 7138 89
imp 7139 89
imp 2461 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
+ 591 5
= 7149 762
imp 6704 7150
= 4733 762
imp 7152 89
all 7153
imp 7154 89
imp 7155 1561
imp 7156 89
imp 7151 7157
imp 7158 89
= 7039 994
imp 7160 89
all 7161
imp 7162 89
imp 7163 191
= 4840 1135
imp 7165 89
all 7166
imp 7167 89
= 4845 1248
imp 4882 1718
imp 7170 89
imp 7171 89
imp 7075 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7168 7189
imp 7190 89
imp 7164 7191
imp 7192 89
imp 7193 2193
imp 7194 89
imp 7195 89
imp 1284 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 4805
imp 7159 7205
imp 7148 7206
all 7207
= 169 6916
imp 7209 89
all 7210
imp 7211 89
imp 7212 924
all 7213
all 7214
s 6860
* 7216 5
s 7217
= 634 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 127
= 17 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
imp 7231 89
imp 7215 7232
imp 7233 89
imp 7234 89
imp 254 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
+ 1257 1
= 7244 6786
imp 7245 89
all 7246
imp 7247 89
imp 7248 191
+ 6786 1
= 7250 1256
imp 7251 89
all 7252
imp 7253 89
+ 2425 112
= 7255 1211
v n20
= 169 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 924
all 7262
all 7263
s 4847
* 7265 5
s 7266
= 1002 7267
imp 7268 89
all 7269
imp 7270 89
* 1 7267
+ 7272 274
= 17 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7271 7278
imp 7279 89
imp 7280 89
imp 7264 7281
imp 7282 89
imp 7283 89
imp 254 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
+ 4956 51
= 169 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 924
all 7298
all 7299
s 6908
* 7301 5
s 7302
= 634 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 127
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
imp 7316 89
imp 7300 7317
imp 7318 89
imp 7319 89
imp 254 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 1718
imp 7329 89
imp 7330 89
imp 7292 7331
imp 7332 89
imp 7333 89
imp 7256 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7254 7348
imp 7349 89
imp 7249 7350
imp 7351 89
imp 7352 2246
imp 7353 89
imp 7354 89
imp 7243 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
+ 762 5
= 7364 795
imp 6999 7365
= 4840 795
imp 7367 89
all 7368
imp 7369 89
imp 7370 1561
imp 7371 89
imp 7366 7372
imp 7373 89
= 7244 1135
imp 7375 89
all 7376
imp 7377 89
imp 7378 191
= 4949 1256
imp 7380 89
all 7381
imp 7382 89
= 4954 1211
imp 4991 1718
imp 7385 89
imp 7386 89
imp 7292 7387
imp 7388 89
imp 7389 89
imp 7384 7390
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
imp 7401 89
all 7402
imp 7403 89
imp 7383 7404
imp 7405 89
imp 7379 7406
imp 7407 89
imp 7408 2193
imp 7409 89
imp 7410 89
imp 3183 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 2192
imp 7374 7420
imp 7363 7421
all 7422
all 7423
+ 1220 1
= 7425 2411
imp 7426 89
all 7427
imp 7428 89
imp 7429 191
= 2417 1219
imp 7431 89
all 7432
imp 7433 89
= 2423 3657
v n21
= 169 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 924
all 7441
all 7442
s 4956
* 7444 5
s 7445
= 1002 7446
imp 7447 89
all 7448
imp 7449 89
* 1 7446
+ 7451 274
= 17 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7450 7457
imp 7458 89
imp 7459 89
imp 7443 7460
imp 7461 89
imp 7462 89
imp 254 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 2464
imp 7472 89
imp 7473 89
imp 7435 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7434 7488
imp 7489 89
imp 7430 7490
imp 7491 89
imp 7492 2246
imp 7493 89
imp 7494 89
imp 2410 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
= 128 1135
imp 7504 89
all 7505
imp 7506 89
= 135 994
imp 7507 7508
= 4949 127
imp 7510 89
all 7511
imp 7512 89
imp 7513 1561
imp 7514 89
imp 7509 7515
imp 7516 89
= 7425 584
imp 7518 89
all 7519
imp 7520 89
imp 7521 191
= 1204 1219
imp 7523 89
all 7524
imp 7525 89
= 1209 3657
imp 7471 2223
imp 7528 89
imp 7529 89
imp 7527 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7526 7544
imp 7545 89
imp 7522 7546
imp 7547 89
imp 7548 2193
imp 7549 89
imp 7550 89
imp 1194 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 2192
imp 7517 7560
imp 7503 7561
all 7562
all 7563
all 7564
spec 2520 584 3894
spec 7565 274 7566
spec 7424 127 7567
spec 7208 1 7568
spec 7038 5 7569
= 6282 112
imp 7571 89
all 7572
imp 7573 89
imp 7574 191
= 113 994
imp 7576 89
all 7577
imp 7578 89
= 1871 1219
imp 6316 1948
imp 7581 89
imp 7582 89
imp 7580 7583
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
imp 7594 89
all 7595
imp 7596 89
imp 7579 7597
imp 7598 89
imp 7575 7599
imp 7600 89
imp 7601 4914
imp 7602 89
imp 7603 89
imp 1537 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
= 861 1
+ 51 274
= 1 2411
+ 1 584
= 1204 7616
spec 15 274 3894
spec 7617 51 7618
refl 4029
law 7620
subst 7615 4029 7614 7619 7621
= 2411 1
+ 274 0
s 7624
+ 584 0
s 7626
= 7627 193
add0 274
law 7629
refl 7625
law 7631
subst 7628 7624 274 7630 7632
addS 274 0
law 7634
subst 7623 7625 635 7633 7635
subst 7615 4029 635 7636 7621
subst 7613 4029 7614 7619 7637
subst 7613 7614 4029 7622 7638
subst 7612 635 4029 7639 3894
mp 6859 7570 7640
mp 6625 7641 3894
mp 6740 7642 3894
refl 633
law 7644
subst 6695 127 64 7643 7645
mp 6690 6694 7646
mp 6657 6689 7647
* 591 112
+ 7649 1
= 7650 127
imp 7651 89
all 7652
imp 7653 89
= 6649 7649
imp 7655 89
all 7656
imp 7657 89
* 762 127
= 6664 7659
imp 7660 89
all 7661
imp 7662 89
+ 7659 1
= 7664 5
imp 7665 89
all 7666
imp 7667 89
imp 7668 6668
imp 7663 7669
* 112 127
s 7671
+ 7672 1
= 7673 17
imp 7674 89
all 7675
imp 7676 89
= 7673 5
imp 7678 89
all 7679
imp 7680 89
imp 108 7681
imp 7677 7682
all 7683
* 584 17
spec 125 6686 3894
spec 7684 7685 7686
spec 7670 112 7687
s 2711
+ 7689 1
= 7690 7649
imp 7691 89
all 7692
imp 7693 89
= 6649 7689
imp 7695 89
all 7696
imp 7697 89
* 17 127
s 7699
= 6664 7700
imp 7701 89
all 7702
imp 7703 89
+ 7700 1
= 7705 5
imp 7706 89
all 7707
imp 7708 89
imp 7709 6668
imp 7704 7710
* 1 17
s 7712
spec 7684 7713 7686
spec 7711 7685 7714
+ 6647 1
= 7716 2711
imp 7717 89
all 7718
imp 7719 89
+ 6658 1
= 7721 5
imp 7722 89
all 7723
imp 7724 89
= 6664 6
imp 7726 89
all 7727
imp 7728 89
imp 7725 7729
spec 175 64 3894
spec 7730 7712 7731
= 25 17
imp 7733 89
all 7734
imp 7735 89
= 7721 69
imp 7737 89
all 7738
imp 7739 89
imp 121 7740
imp 7736 7741
= 113 112
imp 7743 89
all 7744
imp 7745 89
+ 421 1
= 7747 148
imp 7748 89
all 7749
imp 7750 89
imp 108 7751
imp 7746 7752
all 7753
spec 157 1 3894
spec 156 1 7755
spec 7754 5 7756
spec 7742 17 7757
spec 92 1 3894
mp 92 7758 7759
imp 998 6258
all 7761
all 7762
imp 7763 1019
imp 7764 89
imp 7765 89
imp 254 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7024 2246
imp 7775 89
imp 7776 89
imp 2778 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 1139 6364
all 7786
all 7787
imp 7788 5175
imp 7789 89
imp 7790 89
imp 254 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 121
imp 7785 7800
imp 7193 2804
imp 7802 89
imp 7803 89
imp 1284 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
* 5 1219
s 7813
+ 7814 1
= 7815 280
imp 7816 89
all 7817
imp 7818 89
+ 285 7813
= 127 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 273 7827
imp 1607 7828
all 7829
all 7830
imp 7831 5202
imp 7832 89
imp 7833 89
imp 254 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 108
imp 7812 7843
all 7844
= 7244 274
imp 7846 89
all 7847
imp 7848 89
imp 7849 191
= 2355 1256
imp 7851 89
all 7852
imp 7853 89
= 2729 1211
imp 7292 2781
imp 7856 89
imp 7857 89
imp 7855 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7854 7872
imp 7873 89
imp 7850 7874
imp 7875 89
imp 7876 2804
imp 7877 89
imp 7878 89
imp 1065 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
* 5 1248
s 7888
+ 7889 1
= 7890 280
imp 7891 89
all 7892
imp 7893 89
+ 285 7888
= 127 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
imp 273 7902
imp 1472 7903
all 7904
all 7905
imp 7906 1491
imp 7907 89
imp 7908 89
imp 254 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 108
imp 7887 7918
all 7919
all 7920
spec 2820 584 3894
spec 7921 274 7922
spec 7845 5 7923
spec 7801 17 7924
mp 6740 7925 3894
mp 7774 7926 3894
mp 447 7760 7927
mp 7720 7732 7928
mp 7698 7715 7929
* 762 5
= 7705 7931
imp 7932 89
all 7933
imp 7934 89
imp 707 7935
imp 432 7936
imp 1069 7937
= 737 795
imp 7939 89
all 7940
imp 7941 89
s 421
+ 7943 1
* 795 5
= 7944 7945
imp 7946 89
all 7947
imp 7948 89
imp 108 7949
imp 319 7950
imp 7942 7951
all 7952
spec 2833 1 3894
spec 2832 584 7954
spec 7953 17 7955
spec 7938 17 7956
imp 1208 89
mp 6622 3894 3894
intro 7959
intro 7960
mp 6624 3894 7961
intro 7962
dne 7963
imp 3157 89
imp 6632 89
all 7966
imp 7967 89
imp 7965 7968
spec 206 274 3894
spec 7969 584 7970
mp 7958 7971 3894
mp 6621 7964 7972
subst 5227 1 0 7973 5339
subst 4107 0 1 7974 3894
mp 3151 3894 7975
intro 7976
+ 0 5
s 7978
+ 7979 1
= 7980 591
imp 7981 89
all 7982
imp 7983 89
= 7 7979
imp 7985 89
all 7986
imp 7987 89
+ 0 17
s 7989
= 169 7990
imp 7991 89
all 7992
imp 7993 89
+ 7990 1
= 7995 5
imp 7996 89
all 7997
imp 7998 89
imp 7999 186
imp 7994 8000
imp 108 3635
imp 1831 8002
all 8003
s 2
spec 125 193 3894
spec 8004 8005 8006
spec 8001 584 8007
= 193 8005
= 6 1
imp 8010 186
spec 110 193 3894
spec 8011 8005 8012
= 1 7979
= 7979 1
+ 1 51
spec 15 1 3894
spec 14 51 8017
+ 5 51
= 1 8019
= 8019 1
+ 1 0
s 8022
+ 5 0
s 8024
= 8025 193
add0 1
law 8027
refl 8023
law 8029
subst 8026 8022 1 8028 8030
addS 1 0
law 8032
subst 8021 8023 193 8031 8033
refl 8016
law 8035
subst 8020 8016 193 8034 8036
= 7979 193
spec 3 1 3894
refl 8005
law 8040
subst 8038 2 1 8039 8041
subst 8015 193 8016 8037 8042
subst 8015 8016 231 8018 8043
subst 8014 8005 231 8044 8041
subst 8010 8016 231 8018 8037
subst 8010 231 8005 8045 8046
mp 8009 8013 8047
mp 7988 8008 8048
+ 6980 1
= 8050 591
imp 8051 89
all 8052
imp 8053 89
= 7980 6980
imp 8055 89
all 8056
imp 8057 89
= 7995 4484
imp 8059 89
all 8060
imp 8061 89
+ 4484 1
= 8063 5
imp 8064 89
all 8065
imp 8066 89
imp 8067 7999
imp 8062 8068
s 1333
+ 8070 1
= 8071 17
imp 8072 89
all 8073
imp 8074 89
= 8071 5
imp 8076 89
all 8077
imp 8078 89
imp 108 8079
imp 8075 8080
all 8081
spec 125 8005 3894
spec 8082 2355 8083
spec 8069 584 8084
= 7995 7149
imp 8086 89
all 8087
imp 8088 89
imp 108 8089
imp 6175 8090
= 7995 7364
imp 8092 89
all 8093
imp 8094 89
imp 108 8095
imp 6281 8096
all 8097
= 7995 135
imp 8099 89
all 8100
imp 8101 89
imp 108 8102
imp 565 8103
all 8104
all 8105
spec 2845 0 3894
spec 8106 274 8107
spec 8098 1 8108
spec 8091 1 8109
mp 6031 8110 3894
mp 92 8111 7759
mp 8058 8085 8112
= 6980 1
imp 8114 8067
spec 110 2355 3894
spec 8115 584 8116
mp 6617 3894 3894
intro 8118
intro 8119
mp 6624 3894 8120
intro 8121
dne 8122
mp 1208 8123 3894
mp 2725 8117 8124
mp 8054 8113 8125
mp 7984 8049 8126
mp 3151 3894 8127
intro 8128
mp 7958 7977 8129
intro 8130
dne 8131
mp 3151 7957 8132
imp 7799 235
imp 755 7828
all 8135
all 8136
imp 8137 849
imp 8138 89
imp 8139 89
imp 254 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 235
all 8149
spec 2850 584 3894
mp 6175 8151 3894
spec 8150 274 8152
spec 8134 17 8153
mp 7774 8154 3894
mp 565 8133 8155
spec 92 17 3894
mp 7746 8156 8157
mp 7694 7930 8158
mp 7658 7688 8159
= 7685 112
= 7649 1
imp 8162 7668
spec 110 7685 3894
spec 8163 112 8164
= 1 127
= 127 1
* 17 584
= 1 7649
* 591 1
* 1 591
= 8170 8171
spec 66 584 3894
spec 8172 17 8173
refl 7685
law 8175
subst 8169 7685 8168 8174 8176
= 169 1611
imp 8178 89
all 8179
imp 8180 89
imp 8181 6258
all 8182
all 8183
s 1003
* 8185 5
s 8186
= 2719 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 584
= 17 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
imp 8200 89
imp 8184 8201
imp 8202 89
imp 8203 89
imp 254 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
= 2719 1145
imp 8213 89
all 8214
imp 8215 89
+ 1150 584
= 17 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
imp 8224 89
imp 7788 8225
imp 8226 89
imp 8227 89
imp 254 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 2017 6364
all 8237
all 8238
= 737 2023
imp 8240 89
all 8241
imp 8242 89
+ 2028 112
= 17 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8243 8249
imp 8250 89
imp 8251 89
imp 8239 8252
imp 8253 89
imp 8254 89
imp 254 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
* 112 591
= 1 8264
imp 8263 8265
imp 8236 8266
imp 7831 1627
imp 8268 89
imp 8269 89
imp 254 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 1683 7828
all 8279
all 8280
= 737 1689
imp 8282 89
all 8283
imp 8284 89
+ 1694 112
= 17 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8285 8291
imp 8292 89
imp 8293 89
imp 8281 8294
imp 8295 89
imp 8296 89
imp 254 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
= 1 2618
imp 8305 8306
imp 8278 8307
all 8308
imp 7906 1526
imp 8310 89
imp 8311 89
imp 254 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 2680 7903
all 8321
all 8322
imp 8323 2699
imp 8324 89
imp 8325 89
imp 254 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
= 1 5912
imp 8334 8335
imp 8320 8336
all 8337
all 8338
spec 2717 584 3894
spec 8339 274 8340
spec 8309 17 8341
spec 8267 112 8342
mp 7774 8343 3894
mp 8212 8344 3894
subst 8167 8168 7685 8177 8345
refl 112
law 8347
subst 8166 112 7685 8346 8348
mp 8161 8165 8349
mp 7654 8160 8350
mp 6653 7648 8351
mp 1560 3894 8352
intro 8353
gen 8354
mp 6627 6646 8355
intro 8356
dne 8357
mp 1865 3894 8358
intro 8359
gen 8360
mp 6569 6616 8361
intro 8362
dne 8363
mp 1831 3894 8364
intro 8365
gen 8366
mp 6506 6525 8367
intro 8368
dne 8369
intro 8370
intro 8371
intro 8372
intro 8373
gen 8374
gen 8375
gen 8376
gen 8377
mp 2964 6490 8378
intro 8379
imp 2617 235
all 8381
imp 2848 8382
all 8383
imp 2599 235
all 8385
ind 2848
imp 258 845
all 8388
all 8389
imp 8390 1430
imp 8391 89
imp 8392 89
imp 254 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 1442
spec 2601 5 3894
spec 8402 1 8403
mp 2599 8404 3894
subst 5227 1 51 8405 5339
spec 92 51 3894
subst 235 51 1 8406 8407
intro 8408
gen 8409
mp 8386 8387 8410
* 1 127
= 5 8412
imp 8413 89
imp 6504 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 2710 8419
imp 865 5927
all 8421
all 8422
imp 8423 1457
imp 8424 89
imp 8425 89
imp 254 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 1472 6149
all 8435
all 8436
imp 8437 1491
imp 8438 89
imp 8439 89
imp 254 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
* 1 274
= 5 8449
imp 8450 89
imp 8448 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8434 8456
all 8457
spec 2658 17 3894
spec 8458 5 8459
spec 8420 1 8460
mp 2617 8461 3894
mp 2649 3894 3894
intro 8463
intro 8464
mp 2651 3894 8465
intro 8466
dne 8467
subst 5138 5 2648 8468 5223
spec 326 1 3894
spec 325 112 8470
imp 6504 235
spec 8472 1 3894
mp 2647 3894 3894
intro 8474
intro 8475
mp 2651 3894 8476
intro 8477
dne 8478
mp 2647 8473 8479
mp 235 8471 8480
mp 432 8481 3894
subst 235 2648 5 8469 8482
mp 319 3894 8483
intro 8484
gen 8485
mp 2654 8462 8486
intro 8487
dne 8488
intro 8489
gen 8490
intro 8491
gen 8492
mp 8384 8411 8493
intro 8494
gen 8495
mp 2851 8380 8496
intro 8497
+ 633 17
+ 8499 1
= 8500 135
imp 8501 89
all 8502
imp 8503 89
= 2836 8499
imp 8505 89
all 8506
imp 8507 89
s 1133
+ 8509 1
+ 635 112
= 8510 8511
imp 8512 89
all 8513
imp 8514 89
+ 8511 1
= 8516 5
imp 8517 89
all 8518
imp 8519 89
= 8510 5
imp 8521 89
all 8522
imp 8523 89
imp 8520 8524
imp 8515 8525
+ 584 127
s 8527
+ 8528 1
= 8529 17
imp 8530 89
all 8531
imp 8532 89
= 8529 5
imp 8534 89
all 8535
imp 8536 89
imp 108 8537
imp 8533 8538
all 8539
+ 373 5
s 135
spec 125 8542 3894
spec 8540 8541 8543
spec 8526 25 8544
= 8542 8541
= 2835 1
imp 8547 8524
spec 110 8542 3894
spec 8548 8541 8549
= 1 8499
s 128
= 634 8552
spec 11 112 3894
spec 8553 5 8554
refl 8541
law 8556
subst 8551 8541 8542 8555 8557
mp 8546 8550 8558
mp 8508 8545 8559
+ 127 5
= 8516 8561
imp 8562 89
all 8563
imp 8564 89
imp 121 8565
imp 1560 8566
+ 861 17
+ 8568 1
= 8569 547
imp 8570 89
all 8571
imp 8572 89
imp 108 8573
imp 2723 8574
all 8575
= 1197 112
imp 8577 89
all 8578
imp 8579 89
+ 1038 17
+ 8581 1
= 8582 135
imp 8583 89
all 8584
imp 8585 89
imp 108 8586
imp 8580 8587
all 8588
all 8589
spec 144 373 3894
spec 8590 17 8591
spec 8576 5 8592
spec 8567 1 8593
mp 1865 8594 3894
mp 108 8595 3894
mp 8504 8560 8596
intro 8597
intro 8598
gen 8599
gen 8600
gen 8601
gen 8602
mp 2846 8498 8603
intro 8604
* 633 17
+ 8606 1
= 8607 148
imp 8608 89
all 8609
imp 8610 89
= 2823 8606
imp 8612 89
all 8613
imp 8614 89
* 274 112
s 8616
+ 8617 1
* 635 112
= 8618 8619
imp 8620 89
all 8621
imp 8622 89
+ 8619 1
= 8624 5
imp 8625 89
all 8626
imp 8627 89
= 8618 5
imp 8629 89
all 8630
imp 8631 89
imp 8628 8632
imp 8623 8633
* 584 127
s 8635
+ 8636 1
= 8637 17
imp 8638 89
all 8639
imp 8640 89
= 8637 5
imp 8642 89
all 8643
imp 8644 89
imp 108 8645
imp 8641 8646
all 8647
s 148
spec 125 8649 3894
spec 8648 2288 8650
spec 8634 70 8651
+ 146 51
+ 8653 1
= 8654 8606
imp 8655 89
all 8656
imp 8657 89
= 2823 8653
imp 8659 89
all 8660
imp 8661 89
+ 8616 51
= 8618 8663
imp 8664 89
all 8665
imp 8666 89
+ 8663 1
= 8668 5
imp 8669 89
all 8670
imp 8671 89
imp 8672 8632
imp 8667 8673
+ 148 51
spec 8648 8675 8650
spec 8674 2288 8676
= 8649 8675
= 2822 1
imp 8679 8632
spec 110 8649 3894
spec 8680 8675 8681
+ 51 2711
= 1 8653
= 8653 1
+ 2711 51
+ 7699 1
+ 1 7699
= 8687 8688
spec 15 2711 3894
spec 8689 51 8690
= 8653 8016
= 5225 8412
spec 66 112 3894
spec 8693 5 8694
refl 8675
law 8696
subst 8692 148 2711 8695 8697
subst 8685 8686 8683 8691 8698
subst 8684 8675 8683 8699 8697
+ 7699 51
= 1 8701
= 8701 1
+ 2711 0
s 8704
+ 7699 0
s 8706
= 8707 193
add0 2711
law 8709
refl 8705
law 8711
subst 8708 8704 2711 8710 8712
addS 2711 0
law 8714
subst 8703 8705 7689 8713 8715
refl 8686
law 8717
subst 8702 8686 7689 8716 8718
= 2822 193
refl 8649
law 8721
subst 8720 148 2711 8695 8722
subst 8679 7689 8686 8719 8723
subst 8679 8686 8683 8691 8724
subst 8679 8683 8675 8700 8725
mp 8678 8682 8726
mp 8662 8677 8727
+ 146 17
+ 8729 1
= 8730 8606
imp 8731 89
all 8732
imp 8733 89
= 8654 8729
imp 8735 89
all 8736
imp 8737 89
+ 8616 112
= 8668 8739
imp 8740 89
all 8741
imp 8742 89
+ 8739 1
= 8744 5
imp 8745 89
all 8746
imp 8747 89
imp 8748 8672
imp 8743 8749
+ 8635 51
+ 8751 1
= 8752 17
imp 8753 89
all 8754
imp 8755 89
= 8752 5
imp 8757 89
all 8758
imp 8759 89
imp 108 8760
imp 8756 8761
all 8762
+ 148 5
spec 125 8675 3894
spec 8763 8764 8765
spec 8750 2288 8766
= 147 146
imp 8768 89
all 8769
imp 8770 89
+ 8616 1
= 8772 8616
imp 8773 89
all 8774
imp 8775 89
+ 8616 5
= 8668 8777
imp 8778 89
all 8779
imp 8780 89
imp 235 8781
imp 8776 8782
+ 8635 1
= 8784 8635
imp 8785 89
all 8786
imp 8787 89
+ 8635 17
+ 8789 1
+ 8635 5
= 8790 8791
imp 8792 89
all 8793
imp 8794 89
imp 108 8795
imp 8788 8796
all 8797
* 591 274
+ 8799 1
= 8800 112
imp 8801 89
all 8802
imp 8803 89
+ 8799 17
+ 8805 1
= 8806 135
imp 8807 89
all 8808
imp 8809 89
imp 108 8810
imp 8804 8811
all 8812
all 8813
spec 144 148 3894
spec 8814 148 8815
spec 8798 51 8816
spec 8783 5 8817
spec 92 148 3894
mp 8771 8818 8819
mp 319 8820 3894
mp 8738 8767 8821
= 8764 2288
= 8729 1
imp 8824 8748
spec 110 8764 3894
spec 8825 2288 8826
+ 5 2711
= 1 8606
= 8606 1
* 4334 5
* 4336 17
= 8832 1
+ 240 148
* 51 17
+ 8835 146
= 8836 1
+ 5 148
+ 17 146
= 8839 25
refl 8838
law 8841
subst 8840 148 2711 8695 8842
+ 1 146
= 8836 8844
spec 56 5 3894
refl 8834
law 8847
subst 8845 240 5 8846 8848
subst 8837 8838 8828 8843 8849
* 4336 1
+ 55 5225
= 8851 8852
* 4346 1
+ 55 59
= 8854 8855
all 8856
spec 80 51 3894
spec 8857 112 8858
spec 8853 5 8859
subst 8833 8834 8828 8850 8860
= 8606 7712
= 633 1
= 1 3943
= 3943 1
+ 112 0
s 8866
+ 127 0
s 8868
= 8869 193
add0 112
law 8871
refl 8867
law 8873
subst 8870 8866 112 8872 8874
addS 112 0
law 8876
subst 8865 8867 373 8875 8877
refl 3950
law 8879
subst 8864 3950 373 8878 8880
subst 8863 3950 4334 4357 8881
refl 2288
law 8883
subst 8862 373 4334 8882 8884
subst 8830 8831 8828 8861 8885
subst 8829 2288 8828 8886 8884
+ 2711 5
spec 8689 5 8690
= 8729 42
refl 8764
law 8891
subst 8890 148 2711 8695 8892
subst 8824 8888 8828 8889 8893
subst 8824 8828 2288 8887 8894
mp 8823 8827 8895
mp 8734 8822 8896
mp 8658 8728 8897
mp 8615 8652 8898
* 127 5
= 8624 8900
imp 8901 89
all 8902
imp 8903 89
imp 121 8904
imp 1560 8905
* 861 17
+ 8907 1
* 274 5
= 8908 8909
imp 8910 89
all 8911
imp 8912 89
imp 108 8913
imp 2723 8914
all 8915
* 1038 17
+ 8917 1
= 8918 148
imp 8919 89
all 8920
imp 8921 89
imp 108 8922
imp 8580 8923
all 8924
all 8925
spec 157 373 3894
spec 8926 17 8927
spec 8916 5 8928
spec 8906 1 8929
mp 1865 8930 3894
mp 108 8931 3894
mp 8611 8899 8932
intro 8933
intro 8934
intro 8935
gen 8936
gen 8937
gen 8938
gen 8939
mp 2834 8605 8940
intro 8941
imp 2710 108
imp 2956 8943
all 8944
all 8945
imp 2819 8946
all 8947
= 1002 0
imp 8949 89
all 8950
imp 8951 89
imp 8952 191
= 2 274
imp 8954 89
all 8955
imp 8956 89
= 1333 762
imp 1603 2534
imp 8959 89
imp 8960 89
imp 8958 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8957 8975
imp 8976 89
imp 8953 8977
imp 8978 89
imp 8979 2804
imp 8980 89
imp 8981 89
imp 1382 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8401 108
imp 8990 8991
all 8992
all 8993
ind 2819
imp 5187 121
spec 110 5 3894
spec 8996 1 8997
imp 258 2633
all 8999
all 9000
imp 9001 1430
imp 9002 89
imp 9003 89
imp 254 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 1442
spec 2601 17 3894
spec 9013 1 9014
mp 8401 9015 3894
subst 5227 1 51 9016 5339
= 2719 0
imp 9018 89
all 9019
imp 9020 89
imp 9021 191
= 2 584
imp 9023 89
all 9024
imp 9025 89
= 1333 795
imp 2754 2534
imp 9028 89
imp 9029 89
imp 9027 9030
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
imp 9041 89
all 9042
imp 9043 89
imp 9026 9044
imp 9045 89
imp 9022 9046
imp 9047 89
imp 9048 2193
imp 9049 89
imp 9050 89
imp 1382 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 1442
spec 2568 17 3894
spec 9060 5 9061
mp 8990 9062 3894
subst 5187 51 1 9017 9063
mp 104 8998 9064
intro 9065
intro 9066
gen 9067
gen 9068
mp 8994 8995 9069
= 7716 127
imp 9071 89
all 9072
imp 9073 89
= 2355 6647
imp 9075 89
all 9076
imp 9077 89
= 1204 6658
imp 9079 89
all 9080
imp 9081 89
imp 7725 3309
imp 9082 9083
= 3153 17
imp 9085 89
all 9086
imp 9087 89
imp 108 3157
imp 9088 9089
all 9090
spec 125 127 3894
spec 9091 64 9092
spec 9084 112 9093
= 127 64
imp 5135 3309
spec 110 127 3894
spec 9096 64 9097
mp 9095 9098 7643
mp 9078 9094 9099
= 7716 7649
imp 9101 89
all 9102
imp 9103 89
= 7721 7659
imp 9105 89
all 9106
imp 9107 89
imp 7668 7725
imp 9108 9109
+ 7671 1
= 9111 17
imp 9112 89
all 9113
imp 9114 89
= 9111 5
imp 9116 89
all 9117
imp 9118 89
imp 108 9119
imp 9115 9120
all 9121
spec 125 64 3894
spec 9122 7685 9123
spec 9110 112 9124
= 7721 7931
imp 9126 89
all 9127
imp 9128 89
imp 121 9129
imp 6631 9130
= 113 795
imp 9132 89
all 9133
imp 9134 89
= 7747 7945
imp 9136 89
all 9137
imp 9138 89
imp 108 9139
imp 9135 9140
all 9141
spec 156 584 7755
spec 9142 5 9143
spec 9131 17 9144
imp 6534 1205
imp 6986 191
imp 9147 89
imp 9146 9148
imp 9149 89
= 8 762
imp 9151 89
all 9152
imp 9153 89
imp 9150 9154
= 25 795
imp 9156 89
all 9157
imp 9158 89
imp 9159 9151
= 4733 17
imp 9161 89
all 9162
imp 9163 89
imp 9164 191
imp 9165 89
imp 9160 9166
imp 9167 89
= 8 795
imp 9169 89
all 9170
imp 9171 89
imp 9168 9172
all 9173
spec 2605 584 3894
spec 9174 274 9175
spec 9155 1 9176
mp 6625 9177 3894
mp 7968 9145 9178
spec 7845 5 3894
spec 7801 17 9180
mp 6740 9181 3894
mp 7774 9182 3894
mp 447 9179 9183
mp 9104 9125 9184
mp 7654 9185 8350
mp 9074 9100 9186
mp 2359 3894 9187
intro 9188
gen 9189
mp 6627 6646 9190
intro 9191
dne 9192
mp 132 3894 9193
intro 9194
gen 9195
mp 6569 6616 9196
intro 9197
dne 9198
mp 117 3894 9199
intro 9200
gen 9201
mp 6506 6525 9202
intro 9203
dne 9204
intro 9205
intro 9206
gen 9207
gen 9208
intro 9209
gen 9210
mp 8948 9070 9211
gen 9212
mp 2821 8942 9213
intro 9214
* 127 584
s 9216
+ 9217 1
= 9218 2685
imp 9219 89
all 9220
imp 9221 89
+ 2690 9216
= 17 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9222 9228
imp 9229 89
imp 9230 89
imp 2683 9231
imp 9232 89
imp 9233 89
imp 254 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 6035 5927
all 9243
all 9244
imp 9245 6055
imp 9246 89
imp 9247 89
imp 254 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
= 737 6041
imp 9257 89
all 9258
imp 9259 89
+ 6046 112
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9260 9266
imp 9267 89
imp 9268 89
imp 9245 9269
imp 9270 89
imp 9271 89
imp 254 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 104
imp 9256 9281
imp 2855 6149
all 9283
all 9284
imp 9285 2875
imp 9286 89
imp 9287 89
imp 254 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
= 737 2861
imp 9297 89
all 9298
imp 9299 89
+ 2866 112
= 17 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9300 9306
imp 9307 89
imp 9308 89
imp 9285 9309
imp 9310 89
imp 9311 89
imp 254 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 104
imp 9296 9321
all 9322
imp 1472 6258
all 9324
all 9325
imp 9326 1526
imp 9327 89
imp 9328 89
imp 254 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9326 1491
imp 9338 89
imp 9339 89
imp 254 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 104
imp 9337 9349
all 9350
all 9351
spec 2675 112 3894
spec 9352 168 9353
spec 9323 1 9354
spec 9282 2711 9355
mp 2710 9356 3894
s 8264
+ 9358 1
= 9359 6041
imp 9360 89
all 9361
imp 9362 89
+ 6046 8264
= 17 9364
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 9363 9369
imp 9370 89
imp 9371 89
imp 9245 9372
imp 9373 89
imp 9374 89
imp 254 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 6504 9383
* 112 762
s 9385
+ 9386 1
= 9387 874
imp 9388 89
all 9389
imp 9390 89
+ 879 9385
= 17 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9391 9397
imp 9398 89
imp 9399 89
imp 6152 9400
imp 9401 89
imp 9402 89
imp 254 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 6520 9411
all 9412
spec 902 112 3894
spec 9413 17 9414
spec 9384 5 9415
mp 2670 9416 3894
mp 9242 9357 9417
intro 9418
intro 9419
gen 9420
gen 9421
gen 9422
gen 9423
mp 2718 9215 9424
intro 9425
imp 2683 5974
imp 9427 89
imp 9428 89
imp 254 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 2710 104
imp 9437 9438
all 9439
all 9440
imp 2674 9441
all 9442
imp 8390 1371
imp 9444 89
imp 9445 89
imp 254 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 8401 104
imp 9454 9455
all 9456
all 9457
ind 2674
spec 9013 5 9014
mp 9454 9460 3894
subst 5187 51 1 9017 9461
intro 9462
intro 9463
gen 9464
gen 9465
mp 9458 9459 9466
= 17 8412
imp 9468 89
imp 6504 9469
imp 9470 89
imp 9471 89
all 9472
imp 1034 6149
all 9474
all 9475
imp 9476 3760
imp 9477 89
imp 9478 89
imp 254 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 8451
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9280 9492
* 1 584
= 5 9494
imp 9495 89
imp 9348 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 6163 9501
all 9502
spec 2658 112 3894
spec 9503 17 9504
spec 9493 5 9505
mp 9437 9506 3894
= 17 8449
imp 9508 89
imp 9487 9509
imp 9510 89
imp 9511 89
all 9512
= 737 1005
imp 9514 89
all 9515
imp 9516 89
+ 1010 112
= 17 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9517 9523
imp 9524 89
imp 9525 89
imp 7763 9526
imp 9527 89
imp 9528 89
imp 254 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 9496
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9320 9542
imp 865 6258
all 9544
all 9545
imp 9546 1457
imp 9547 89
imp 9548 89
imp 254 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 1472 6364
all 9558
all 9559
imp 9560 1491
imp 9561 89
imp 9562 89
imp 254 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
= 5 8171
imp 9572 89
imp 9571 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9557 9578
all 9579
spec 2658 127 3894
spec 9580 112 9581
spec 9543 5 9582
mp 9256 9583 3894
= 112 17
= 8168 1
= 1 112
mp 9508 3894 3894
intro 9588
intro 9589
mp 9510 3894 9590
intro 9591
dne 9592
refl 17
law 9594
subst 9587 17 8449 9593 9595
= 8168 9494
imp 9476 1054
imp 9598 89
imp 9599 89
imp 254 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9537 5187
imp 7774 9609
imp 7788 1909
imp 9611 89
imp 9612 89
imp 254 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 7799 104
imp 9621 9622
all 9623
spec 9624 5 3894
spec 9610 1 9625
= 112 275
imp 9627 89
imp 9608 9628
mp 9608 3894 3894
intro 9630
intro 9631
mp 9629 3894 9632
intro 9633
dne 9634
mp 9608 9626 9635
mp 9487 3894 3894
intro 9637
intro 9638
mp 9510 3894 9639
intro 9640
dne 9641
mp 9487 9636 9642
refl 275
law 9644
subst 9597 5 1 9643 9645
subst 9586 8449 17 9596 9646
mp 9627 3894 3894
intro 9648
intro 9649
mp 9629 3894 9650
intro 9651
dne 9652
subst 8167 275 17 9647 9653
mp 9585 3894 9654
intro 9655
gen 9656
mp 9513 9584 9657
intro 9658
dne 9659
mp 37 3894 9660
intro 9661
gen 9662
mp 9473 9507 9663
intro 9664
dne 9665
intro 9666
intro 9667
gen 9668
gen 9669
intro 9670
gen 9671
mp 9443 9467 9672
gen 9673
mp 2676 9426 9674
intro 9675
imp 9473 89
= 112 8449
imp 9678 89
imp 9487 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
* 635 17
s 9685
= 7 9686
imp 9687 89
all 9688
imp 9689 89
* 1 9686
+ 9691 5
= 112 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9690 9697
imp 9698 89
imp 9699 89
all 9700
= 274 266
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 264 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
all 9711
spec 410 5 3894
spec 9712 1 9713
spec 408 112 9714
= 127 9494
imp 9716 89
imp 9537 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
spec 9720 1 3894
= 127 247
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
imp 245 9728
imp 9729 89
= 584 266
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 264 9735
imp 9736 89
= 584 5919
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 5918 9742
imp 9743 89
imp 9737 9744
imp 1069 9745
all 9746
all 9747
= 169 1074
imp 9749 89
all 9750
imp 9751 89
+ 1079 17
= 127 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 9752 9758
imp 9759 89
imp 9760 89
imp 9748 9761
imp 9762 89
imp 9763 89
imp 9730 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
spec 9485 17 3894
s 8835
= 239 9771
imp 9772 89
all 9773
imp 9774 89
* 1 9771
+ 9776 51
= 112 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 9775 9782
imp 9783 89
* 278 127
s 9785
= 2620 9786
imp 9787 89
all 9788
imp 9789 89
* 1 9786
+ 9791 2618
= 274 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9790 9797
imp 9798 89
imp 819 9799
imp 1472 9800
all 9801
all 9802
imp 9803 9700
imp 9804 89
imp 9805 89
imp 9784 9806
imp 9807 89
spec 9767 5 3894
mp 9784 3894 3894
= 737 1003
imp 9811 89
all 9812
imp 9813 89
= 7 456
imp 9815 89
all 9816
imp 9817 89
* 1 456
+ 9819 5
= 584 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9818 9825
imp 9826 89
* 5931 274
s 9828
= 5914 9829
imp 9830 89
all 9831
imp 9832 89
* 1 9829
+ 9834 5912
= 584 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
imp 9827 9842
imp 9814 9843
* 278 584
s 9845
= 6136 9846
imp 9847 89
all 9848
imp 9849 89
* 1 9846
+ 9851 6134
= 591 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9850 9857
imp 9858 89
imp 600 9859
imp 2855 9860
all 9861
spec 9862 5 3894
spec 9844 1 9863
= 3153 1038
imp 9865 89
all 9866
imp 9867 89
= 737 762
imp 9869 89
all 9870
imp 9871 89
imp 4113 3635
imp 9872 9873
= 634 17
imp 9875 89
all 9876
imp 9877 89
imp 108 6167
imp 9878 9879
all 9880
spec 125 6 3894
spec 9881 584 9882
spec 9874 861 9883
mp 1472 9884 3894
spec 102 584 3894
mp 9868 9885 9886
mp 2680 9864 9887
mp 819 9888 3894
intro 9889
intro 9890
gen 9891
gen 9892
mp 9803 3894 9893
mp 9699 9894 3894
intro 9895
mp 9805 9810 9896
intro 9897
mp 9808 9809 9898
intro 9899
mp 9769 9770 9900
intro 9901
mp 9487 3894 9902
* 1743 17
s 9904
= 2572 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 2570
= 112 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
= 634 9905
imp 9919 89
all 9920
imp 9921 89
+ 9910 127
= 112 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
* 6039 112
s 9931
= 1002 9932
imp 9933 89
all 9934
imp 9935 89
* 1 9932
+ 9937 274
= 127 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9936 9943
imp 9944 89
= 7 9932
imp 9946 89
all 9947
imp 9948 89
+ 9937 5
= 127 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 9949 9955
imp 9956 89
imp 9957 8167
imp 9945 9958
* 2859 127
s 9960
= 169 9961
imp 9962 89
all 9963
imp 9964 89
* 1 9961
+ 9966 17
= 274 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9965 9972
imp 9973 89
= 7 9961
imp 9975 89
all 9976
imp 9977 89
+ 9966 5
= 274 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9978 9984
imp 9985 89
imp 9986 104
imp 9974 9987
all 9988
= 169 456
imp 9990 89
all 9991
imp 9992 89
+ 9819 17
= 584 9994
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 9993 9999
imp 10000 89
imp 9827 104
imp 10001 10002
all 10003
all 10004
= 591 534
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 532 10010
imp 10011 89
= 591 689
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 688 10017
imp 10018 89
imp 10019 104
imp 10012 10020
all 10021
all 10022
all 10023
spec 702 17 3894
spec 10024 5 10025
spec 10005 633 10026
spec 9989 112 10027
spec 9959 8449 10028
mp 9930 10029 3894
= 1002 635
imp 10031 89
all 10032
imp 10033 89
= 2719 861
imp 10035 89
all 10036
imp 10037 89
* 861 112
s 10039
= 7 10040
imp 10041 89
all 10042
imp 10043 89
* 1 10040
+ 10045 5
= 127 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 10044 10051
imp 10052 89
= 832 9932
imp 10054 89
all 10055
imp 10056 89
+ 9937 830
= 127 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
imp 10053 10065
imp 10038 10066
imp 2680 9800
all 10068
spec 10069 127 3894
spec 10067 1 10070
spec 92 633 3894
mp 10034 10071 10072
mp 9699 10073 3894
mp 9918 10030 10074
mp 9678 9903 10075
intro 10076
mp 9681 9723 10077
intro 10078
mp 9722 3894 10079
intro 10080
gen 10081
mp 9701 9715 10082
intro 10083
dne 10084
intro 10085
mp 1456 3894 3894
intro 10087
intro 10088
mp 2607 3894 10089
intro 10090
dne 10091
mp 1456 10086 10092
intro 10093
mp 868 3894 3894
intro 10095
intro 10096
mp 2607 3894 10097
intro 10098
dne 10099
mp 868 10094 10100
intro 10101
mp 2608 3894 3894
intro 10103
intro 10104
mp 2610 3894 10105
intro 10106
dne 10107
mp 2608 10102 10108
intro 10109
mp 254 3894 3894
intro 10111
intro 10112
mp 2610 3894 10113
intro 10114
dne 10115
mp 254 10110 10116
intro 10117
mp 2611 10118 3894
mp 9684 3894 10119
intro 10120
gen 10121
mp 2613 3894 10122
intro 10123
dne 10124
mp 9677 3894 10125
intro 10126
gen 10127
mp 2616 3894 10128
intro 10129
dne 10130
intro 10131
gen 10132
gen 10133
gen 10134
mp 2659 9676 10135
intro 10136
imp 117 89
= 13 17
spec 352 5 3894
+ 5 17
= 10141 1
mp 2210 3894 3894
intro 10143
intro 10144
mp 2213 3894 10145
intro 10146
dne 10147
imp 707 89
imp 10149 436
spec 206 17 3894
spec 10150 5 10151
mp 10138 10152 3894
mp 447 10148 10153
spec 14 5 8017
subst 10142 8 17 10154 10155
mp 10139 10140 10156
intro 10157
mp 354 3894 10158
intro 10159
mp 2211 3894 3894
intro 10161
intro 10162
mp 2213 3894 10163
intro 10164
dne 10165
mp 117 10166 3894
subst 5227 1 0 10167 5339
spec 97 17 3894
subst 436 0 1 10168 10169
mp 354 3894 10170
intro 10171
mp 10138 10160 10172
intro 10173
dne 10174
intro 10175
gen 10176
gen 10177
gen 10178
mp 2606 10137 10179
intro 10180
= 5 51
= 17 51
= 634 9771
imp 10184 89
all 10185
imp 10186 89
+ 9776 127
= 112 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10187 10193
imp 10194 89
= 7 9771
imp 10196 89
all 10197
imp 10198 89
+ 9776 5
= 112 10200
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 10199 10205
imp 10206 89
imp 10207 5450
imp 10195 10208
* 51 112
s 10210
= 169 10211
imp 10212 89
all 10213
imp 10214 89
* 1 10211
+ 10216 17
= 127 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10215 10222
imp 10223 89
= 7 10211
imp 10225 89
all 10226
imp 10227 89
+ 10216 5
= 127 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
imp 10236 104
imp 10224 10237
all 10238
= 584 534
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 532 10244
imp 10245 89
= 584 689
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 688 10251
imp 10252 89
imp 10253 104
imp 10246 10254
all 10255
all 10256
all 10257
spec 702 5 3894
spec 10258 1 10259
spec 700 0 10260
spec 10239 17 10261
spec 10209 51 10262
mp 1429 10263 3894
mp 254 10264 3894
intro 10265
mp 1429 3894 3894
intro 10267
intro 10268
mp 2589 3894 10269
intro 10270
dne 10271
mp 1429 10266 10272
intro 10273
mp 2588 3894 3894
intro 10275
intro 10276
mp 2589 3894 10277
intro 10278
dne 10279
mp 2588 10274 10280
intro 10281
mp 2590 3894 3894
intro 10283
intro 10284
mp 2592 3894 10285
intro 10286
dne 10287
mp 2590 10282 10288
intro 10289
mp 2592 3894 10113
intro 10291
dne 10292
mp 254 10290 10293
intro 10294
mp 2593 10295 3894
mp 10183 3894 10296
intro 10297
gen 10298
mp 2595 3894 10299
intro 10300
dne 10301
mp 10182 3894 10302
intro 10303
gen 10304
mp 2598 3894 10305
intro 10306
dne 10307
intro 10308
gen 10309
gen 10310
mp 2602 10181 10311
intro 10312
* 51 51
spec 56 51 3894
imp 258 1331
= 2 17
imp 10317 89
all 10318
imp 10319 89
= 1333 274
imp 1030 1391
imp 10322 89
imp 10323 89
imp 10321 10324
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
imp 10320 10338
imp 10339 89
imp 10316 10340
imp 10341 89
= 737 0
imp 10343 89
all 10344
imp 10345 89
imp 10346 191
= 2 112
imp 10348 89
all 10349
imp 10350 89
= 1333 584
imp 1170 2534
imp 10353 89
imp 10354 89
imp 10352 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10351 10369
imp 10370 89
imp 10347 10371
imp 10372 89
= 5 55
imp 10373 10374
imp 938 10375
imp 8990 10376
imp 9048 2246
imp 10378 89
imp 10379 89
imp 1382 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 2555 2192
imp 1382 10389
imp 10388 10390
all 10391
= 1197 0
imp 10393 89
all 10394
imp 10395 89
imp 10396 191
= 2 591
imp 10398 89
all 10399
imp 10400 89
= 1333 994
imp 1247 2534
imp 10403 89
imp 10404 89
imp 10402 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10401 10419
imp 10420 89
imp 10397 10421
imp 10422 89
imp 10423 2246
imp 10424 89
imp 10425 89
imp 1382 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 8979 2192
imp 1382 10435
imp 10434 10436
all 10437
all 10438
= 6067 584
imp 10440 89
all 10441
imp 10442 89
imp 10443 191
= 1204 762
imp 10445 89
all 10446
imp 10447 89
= 1209 1135
imp 6101 2223
imp 10450 89
imp 10451 89
imp 10449 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10448 10466
imp 10467 89
imp 10444 10468
imp 10469 89
imp 10470 2246
imp 10471 89
imp 10472 89
imp 1194 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
= 2719 127
imp 10482 89
all 10483
imp 10484 89
imp 10485 191
= 128 584
imp 10487 89
all 10488
imp 10489 89
= 1567 795
imp 2754 2170
imp 10492 89
imp 10493 89
imp 10491 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10490 10508
imp 10509 89
imp 10486 10510
imp 10511 89
imp 10512 2192
imp 2166 10513
imp 10481 10514
all 10515
all 10516
all 10517
spec 2264 5 3894
spec 10518 0 10519
spec 10439 1 10520
spec 10392 51 10521
spec 10377 51 10522
mp 2566 10523 3894
mp 938 10524 3894
spec 1412 5 3894
mp 10342 10525 10526
subst 104 10314 51 10315 10527
intro 10528
gen 10529
gen 10530
mp 2569 10313 10531
intro 10532
imp 1037 3760
imp 10534 89
imp 10535 89
imp 254 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
spec 988 112 3894
imp 2244 89
all 10548
= 6067 17
imp 10550 89
all 10551
imp 10552 89
imp 10553 191
= 1133 1135
imp 6101 1835
imp 10556 89
imp 10557 89
imp 10555 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 6631 10572
imp 10573 89
imp 10554 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
spec 2141 274 3894
spec 10579 127 10580
= 6067 3964
imp 10582 89
all 10583
imp 10584 89
imp 10585 191
+ 3964 1
= 10587 762
imp 10588 89
all 10589
imp 10590 89
+ 2374 112
= 10592 1135
imp 7243 1718
imp 10594 89
imp 10595 89
imp 6101 10596
imp 10597 89
imp 10598 89
imp 10593 10599
imp 10600 89
imp 10601 89
all 10602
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
imp 10591 10613
imp 10614 89
imp 10586 10615
imp 10616 89
imp 10617 89
all 10618
= 6176 17
imp 10620 89
all 10621
imp 10622 89
imp 10623 191
= 1133 1256
imp 6210 1835
imp 10626 89
imp 10627 89
imp 10625 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 9159 10642
imp 10643 89
imp 10624 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
spec 2141 584 3894
spec 10649 4029 10650
= 274 5136
= 584 1
* 8907 1
* 1038 112
* 10655 5
= 10656 1
* 1 861
* 17 10658
* 5 1038
* 112 10660
= 10661 1
* 5 127
* 17 10663
* 274 127
= 1 10665
* 274 1
* 17 274
* 112 10668
= 10667 10669
imp 6529 1561
imp 6101 3186
imp 10672 89
imp 10673 89
imp 6535 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 6534 10688
imp 10689 89
imp 10671 10690
imp 10691 89
imp 7024 4538
imp 10693 89
imp 10694 89
imp 2778 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 7193 4806
imp 10704 89
imp 10705 89
imp 1284 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
= 2719 1613
imp 10715 89
all 10716
imp 10717 89
+ 1618 584
= 17 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10718 10724
imp 10725 89
imp 10726 89
imp 1610 10727
imp 10728 89
imp 10729 89
imp 254 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
= 127 328
imp 6729 10739
imp 10738 10740
imp 10714 10741
imp 7408 4914
imp 10743 89
imp 10744 89
imp 3183 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 7024 4537
imp 2778 10754
imp 10753 10755
all 10756
= 7425 1256
imp 10758 89
all 10759
imp 10760 89
imp 10761 191
+ 1256 1
= 10763 1219
imp 10764 89
all 10765
imp 10766 89
+ 1211 112
= 10768 3657
= 634 7267
imp 10770 89
all 10771
imp 10772 89
+ 7272 127
= 17 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
imp 10781 89
imp 7264 10782
imp 10783 89
imp 10784 89
imp 254 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 1718
imp 10794 89
imp 10795 89
imp 7471 10796
imp 10797 89
imp 10798 89
imp 10769 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10767 10813
imp 10814 89
imp 10762 10815
imp 10816 89
imp 10817 2246
imp 10818 89
imp 10819 89
imp 4150 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 7193 2192
imp 1284 10829
imp 10828 10830
all 10831
all 10832
+ 4123 1
= 10834 584
imp 10835 89
all 10836
imp 10837 89
imp 10838 191
= 1204 1248
imp 10840 89
all 10841
imp 10842 89
= 1209 3789
v n22
= 169 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 924
all 10850
all 10851
s 7257
* 10853 5
s 10854
= 1002 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 274
= 17 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
imp 10868 89
imp 10852 10869
imp 10870 89
imp 10871 89
imp 254 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 2223
imp 10881 89
imp 10882 89
imp 10844 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10843 10897
imp 10898 89
imp 10839 10899
imp 10900 89
imp 10901 2246
imp 10902 89
imp 10903 89
imp 1194 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
= 7244 127
imp 10913 89
all 10914
imp 10915 89
imp 10916 191
= 128 1256
imp 10918 89
all 10919
imp 10920 89
= 1567 1211
imp 7292 2170
imp 10923 89
imp 10924 89
imp 10922 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10921 10939
imp 10940 89
imp 10917 10941
imp 10942 89
imp 10943 2192
imp 2166 10944
imp 10912 10945
all 10946
all 10947
all 10948
spec 2264 591 3894
spec 10949 584 10950
spec 10833 112 10951
spec 10757 17 10952
spec 10742 5 10953
mp 10703 10954 3894
mp 1170 10955 3894
mp 10692 10956 3894
subst 8166 112 69 10957 8348
* 274 421
= 10959 1
* 5 7699
= 1 10669
= 10669 1
* 6647 127
* 6658 1
* 17 328
= 10965 10966
* 148 1
* 112 59
= 10968 10969
all 10970
spec 86 5 3894
spec 10971 17 10972
spec 10967 127 10973
* 69 127
* 421 274
= 10976 8449
= 328 2648
spec 66 17 3894
spec 10978 5 10979
refl 10975
law 10981
subst 10977 69 6647 10980 10982
= 1 10976
* 421 1
* 112 70
= 10985 10986
* 8900 1
* 127 59
= 10988 10989
all 10990
spec 86 17 3894
spec 10991 5 10992
spec 10987 127 10993
subst 10984 10975 10664 10994 10982
subst 10963 10975 10964 10983 10995
subst 10963 10964 10961 10974 10996
refl 10664
law 10998
subst 10962 10664 10961 10997 10999
* 127 6647
* 274 6658
= 11002 1
* 5 146
* 17 8616
= 11005 70
= 10667 8449
spec 66 127 3894
spec 11007 17 11008
refl 11004
law 11010
subst 11006 146 7699 11009 11011
* 10663 17
* 10668 1
* 17 10667
= 11014 11015
spec 10971 127 10972
spec 11016 17 11017
* 8900 17
* 274 17
* 11020 112
= 11021 2648
spec 11007 5 11008
refl 11019
law 11024
subst 11022 8900 10663 11023 11025
= 1 11021
* 11020 1
* 274 70
= 11028 11029
* 584 5
* 11031 1
* 584 59
= 11032 11033
all 11034
spec 86 127 3894
spec 11035 5 11036
spec 11030 17 11037
subst 11027 11019 11001 11038 11025
subst 11003 11019 11013 11026 11039
subst 11003 11013 11004 11018 11040
subst 11003 11004 10961 11012 11041
= 10959 10667
* 127 69
refl 11044
law 11045
subst 11043 69 6647 10980 11046
subst 10960 11001 10961 11042 11047
subst 10960 10961 10664 11000 11048
subst 10670 69 112 10958 11049
refl 5136
law 11051
subst 10666 5136 10664 11050 11052
= 10661 328
= 8527 591
imp 6534 11055
imp 6986 1202
imp 11057 89
imp 11056 11058
imp 11059 89
= 6067 1038
imp 11061 89
all 11062
imp 11063 89
imp 11064 191
= 1197 762
imp 11066 89
all 11067
imp 11068 89
+ 1611 112
= 11070 1135
= 169 4747
imp 11072 89
all 11073
imp 11074 89
imp 11075 924
all 11076
all 11077
s 1220
* 11079 5
s 11080
= 634 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 127
= 17 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
imp 11094 89
imp 11078 11095
imp 11096 89
imp 11097 89
imp 254 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 1718
imp 11107 89
imp 11108 89
imp 6101 11109
imp 11110 89
imp 11111 89
imp 11071 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11069 11126
imp 11127 89
imp 11065 11128
imp 11129 89
imp 6699 2297
imp 6210 4620
imp 11132 89
imp 11133 89
imp 6705 11134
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
imp 6704 11148
imp 11149 89
imp 11131 11150
imp 11151 89
= 6176 1003
imp 11153 89
all 11154
imp 11155 89
imp 11156 1561
= 6067 795
imp 11158 89
all 11159
imp 11160 89
+ 1576 112
= 11162 1256
= 169 4855
imp 11164 89
all 11165
imp 11166 89
imp 11167 924
all 11168
all 11169
s 4123
* 11171 5
s 11172
= 634 11173
imp 11174 89
all 11175
imp 11176 89
* 1 11173
+ 11178 127
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11177 11184
imp 11185 89
imp 11186 89
imp 11170 11187
imp 11188 89
imp 11189 89
imp 254 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 1644
imp 11199 89
imp 11200 89
imp 6210 11201
imp 11202 89
imp 11203 89
imp 11163 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11161 11218
imp 11219 89
imp 11157 11220
imp 11221 89
imp 6704 6531
imp 7155 191
imp 11224 89
imp 11223 11225
imp 11226 89
= 10660 70
imp 11227 11228
imp 11222 11229
imp 11152 11230
imp 6994 5228
imp 4774 5235
imp 11233 89
imp 11234 89
imp 6316 11235
imp 11236 89
imp 11237 89
imp 7000 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 6999 11252
imp 11253 89
imp 11232 11254
imp 11255 89
= 6282 1143
imp 11257 89
all 11258
imp 11259 89
imp 11260 1561
= 6176 994
imp 11262 89
all 11263
imp 11264 89
+ 1257 112
= 11266 1219
= 169 4964
imp 11268 89
all 11269
imp 11270 89
imp 11271 924
all 11272
all 11273
s 4747
* 11275 5
s 11276
= 634 11277
imp 11278 89
all 11279
imp 11280 89
* 1 11277
+ 11282 127
= 17 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11281 11288
imp 11289 89
imp 11290 89
imp 11274 11291
imp 11292 89
imp 11293 89
imp 254 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 1644
imp 11303 89
imp 11304 89
imp 6316 11305
imp 11306 89
imp 11307 89
imp 11267 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11265 11322
imp 11323 89
imp 11261 11324
imp 11325 89
imp 6999 6701
imp 7370 191
imp 11328 89
imp 11327 11329
imp 11330 89
* 5 1003
= 11332 328
imp 11331 11333
imp 11326 11334
imp 11256 11335
all 11336
imp 7163 2297
imp 4882 2304
imp 11339 89
imp 11340 89
imp 7075 11341
imp 11342 89
imp 11343 89
imp 7169 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 7168 11358
imp 11359 89
imp 11338 11360
imp 11361 89
= 7039 1611
imp 11363 89
all 11364
imp 11365 89
imp 11366 1561
= 6282 1135
imp 11368 89
all 11369
imp 11370 89
+ 1220 112
= 11372 1248
= 169 7265
imp 11374 89
all 11375
imp 11376 89
imp 11377 924
all 11378
all 11379
s 4855
* 11381 5
s 11382
= 634 11383
imp 11384 89
all 11385
imp 11386 89
* 1 11383
+ 11388 127
= 17 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 11387 11394
imp 11395 89
imp 11396 89
imp 11380 11397
imp 11398 89
imp 11399 89
imp 254 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 1644
imp 11409 89
imp 11410 89
imp 7075 11411
imp 11412 89
imp 11413 89
imp 11373 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11371 11428
imp 11429 89
imp 11367 11430
imp 11431 89
imp 7168 6996
= 4949 994
imp 11434 89
all 11435
imp 11436 89
imp 11437 191
imp 11438 89
imp 11433 11439
imp 11440 89
* 5 1143
= 11442 70
imp 11441 11443
imp 11432 11444
imp 11362 11445
all 11446
all 11447
imp 10916 2297
imp 7292 2307
imp 11450 89
imp 11451 89
imp 10922 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 10921 11466
imp 11467 89
imp 11449 11468
imp 11469 89
= 7244 633
imp 11471 89
all 11472
imp 11473 89
imp 11474 1561
= 634 1256
imp 11476 89
all 11477
imp 11478 89
= 1678 1211
imp 7292 2332
imp 11481 89
imp 11482 89
imp 11480 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11479 11497
imp 11498 89
imp 11475 11499
imp 11500 89
= 113 1135
imp 10921 11502
= 10763 127
imp 11504 89
all 11505
imp 11506 89
imp 11507 191
imp 11508 89
imp 11503 11509
imp 11510 89
imp 11511 2365
imp 11501 11512
imp 11470 11513
all 11514
all 11515
all 11516
spec 2372 591 3894
spec 11517 584 11518
spec 11448 5 11519
spec 11337 1 11520
spec 11231 127 11521
mp 10692 11522 3894
= 6176 5
imp 11524 89
all 11525
imp 11526 89
imp 11527 1561
= 992 1256
imp 1065 1644
imp 11530 89
imp 11531 89
imp 6210 11532
imp 11533 89
imp 11534 89
imp 11529 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 9172 11549
imp 11550 89
imp 11528 11551
imp 11552 89
= 3964 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 3153 11558
spec 15 584 3894
spec 11559 51 11560
= 1 3964
+ 591 0
s 11563
= 11564 193
add0 584
law 11566
refl 7627
law 11568
subst 11565 7626 584 11567 11569
addS 584 0
law 11571
subst 11554 7627 861 11570 11572
refl 2411
law 11574
subst 11562 2411 861 11573 11575
subst 11557 2411 11555 11561 11576
refl 861
law 11578
subst 11556 861 11555 11577 11579
subst 11554 11555 861 11580 11561
subst 11553 2411 861 11581 3894
mp 11130 11523 11582
mp 11060 11583 3894
refl 10659
law 11585
subst 11054 10658 10663 11584 11586
subst 10662 10664 5136 11053 11587
* 1 8168
+ 7712 11589
= 1 10661
+ 1 9494
* 17 11592
+ 5 830
* 112 11594
= 11595 1
* 17 9494
+ 70 11597
* 112 830
+ 148 11599
= 11600 1
+ 7712 11597
+ 2711 11599
+ 2711 1
= 11603 11604
= 11599 1
* 7712 584
* 2711 1
* 5 328
= 11608 11609
spec 86 1 3894
spec 85 17 11611
spec 11610 584 11612
* 70 584
* 148 591
= 11615 8171
spec 10978 1 10979
refl 11614
law 11618
subst 11616 70 7712 11617 11619
= 1 11615
spec 10991 1 10992
spec 10970 584 11622
subst 11621 11614 11597 11623 11619
subst 11606 11614 11607 11620 11624
subst 11606 11607 11589 11613 11625
refl 11602
law 11627
subst 11605 11597 11589 11626 11628
+ 1 11599
= 11600 11630
refl 11598
law 11632
subst 11631 70 7712 11617 11633
subst 11601 11602 11590 11629 11634
* 112 8
+ 148 328
= 11636 11637
* 127 8
+ 8900 5225
= 11639 11640
all 11641
spec 74 17 3894
spec 11642 1 11643
spec 11638 9494 11644
subst 11596 11598 11590 11635 11645
= 10660 1
* 1 11555
+ 51 591
* 5 11649
= 11650 1
+ 52 9494
* 5 51
+ 11653 830
+ 1 830
= 11654 11655
spec 53 1 3894
refl 11652
law 11658
subst 11656 52 1 11657 11659
* 5 231
+ 11653 59
= 11661 11662
spec 74 1 3894
spec 73 51 11664
spec 11663 584 11665
subst 11651 11652 11592 11660 11666
= 10660 59
refl 10658
law 11669
subst 11668 861 11555 11577 11670
subst 11647 11648 11592 11667 11671
subst 11054 10658 11592 11672 11586
subst 10662 11593 11590 11646 11673
subst 11591 10659 11590 11674 11586
+ 17 8168
* 11676 1
+ 112 8264
* 11678 5
= 11679 1
* 8168 1
+ 70 11681
* 8264 5
+ 148 11683
= 11684 1
+ 7712 11681
+ 2711 11683
= 11687 11604
= 11683 1
* 584 1
* 17 11690
* 591 5
* 112 11692
= 11693 328
spec 8172 1 8173
refl 11691
law 11696
subst 11694 11690 9494 11695 11697
* 8264 1
* 112 8170
= 11699 11700
spec 10991 584 10992
spec 11701 1 11702
subst 11689 11691 11597 11698 11703
subst 11689 11597 11589 11626 11704
refl 11686
law 11706
subst 11688 11681 11589 11705 11707
+ 1 11683
= 11684 11709
refl 11682
law 11711
subst 11710 70 7712 11617 11712
subst 11685 11686 11590 11708 11713
* 11678 1
+ 328 11699
= 11715 11716
* 8561 1
+ 5225 59
= 11718 11719
all 11720
spec 80 17 3894
spec 11721 8168 11722
spec 11717 1 11723
subst 11680 11682 11590 11714 11724
= 10656 64
= 10655 1
* 11555 17
* 11649 112
= 11729 1
+ 8835 7685
+ 10210 7649
= 11732 1
+ 17 7685
+ 112 7649
= 11735 113
refl 11734
law 11737
subst 11736 7685 8168 8174 11738
+ 1 7649
= 11732 11740
spec 56 17 3894
refl 11731
law 11743
subst 11741 8835 17 11742 11744
subst 11733 11734 11676 11739 11745
* 11649 1
+ 55 8170
= 11747 11748
spec 8857 584 8858
spec 11749 17 11750
subst 11730 11731 11676 11746 11751
= 10655 2648
refl 8907
law 11754
subst 11753 861 11555 11577 11755
subst 11727 11728 11676 11752 11756
refl 10654
law 11758
subst 11726 8907 11676 11757 11759
subst 10657 11677 11590 11725 11760
subst 10657 11590 10659 11675 11761
subst 10657 10659 5136 11588 11762
= 169 6786
imp 11764 89
all 11765
imp 11766 89
imp 11767 924
all 11768
all 11769
* 1143 274
s 11771
+ 11772 1
s 2422
* 11774 5
s 11775
= 11773 11776
imp 11777 89
all 11778
imp 11779 89
* 1 11776
+ 11781 11771
= 17 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11780 11787
imp 11788 89
imp 11789 89
imp 11770 11790
imp 11791 89
imp 11792 89
imp 254 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
* 1611 584
s 11802
+ 11803 1
= 11804 6750
imp 11805 89
all 11806
imp 11807 89
+ 6755 11802
= 17 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 11808 11814
imp 11815 89
imp 11816 89
imp 6747 11817
imp 11818 89
imp 11819 89
imp 254 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
* 10655 1
= 584 11829
imp 6848 11830
imp 11828 11831
imp 7148 11832
= 795 59
imp 11834 89
imp 7352 11835
imp 11836 89
imp 11837 89
imp 7243 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 6968 4913
imp 6895 11847
imp 11846 11848
all 11849
= 7425 2433
imp 11851 89
all 11852
imp 11853 89
imp 11854 191
+ 2433 1
= 11856 1219
imp 11857 89
all 11858
imp 11859 89
+ 6916 112
= 11861 3657
+ 7257 51
= 169 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 924
all 11868
all 11869
s 7076
* 11871 5
s 11872
= 634 11873
imp 11874 89
all 11875
imp 11876 89
* 1 11873
+ 11878 127
= 17 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 11877 11884
imp 11885 89
imp 11886 89
imp 11870 11887
imp 11888 89
imp 11889 89
imp 254 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 1718
imp 11899 89
imp 11900 89
imp 7471 11901
imp 11902 89
imp 11903 89
imp 11862 11904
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
imp 11860 11918
imp 11919 89
imp 11855 11920
imp 11921 89
imp 11922 2246
imp 11923 89
imp 11924 89
imp 6824 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 7135 2192
imp 2461 11934
imp 11933 11935
all 11936
all 11937
spec 10949 2411 10950
spec 11938 274 11939
spec 11850 8907 11940
spec 11833 1 11941
mp 6979 11942 3894
imp 583 924
all 11944
all 11945
= 11804 6447
imp 11947 89
all 11948
imp 11949 89
+ 6452 11802
= 17 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11950 11956
imp 11957 89
imp 11958 89
imp 11946 11959
imp 11960 89
imp 11961 89
imp 254 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
subst 11562 2411 11555 11561 11575
subst 11557 11555 2411 11971 11577
* 1611 112
s 11973
+ 11974 1
= 11975 1689
imp 11976 89
all 11977
imp 11978 89
+ 1694 11973
= 17 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11979 11985
imp 11986 89
imp 11987 89
imp 1686 11988
imp 11989 89
imp 11990 89
imp 254 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 5213 11999
spec 984 584 3894
spec 12000 17 12001
mp 1170 12002 3894
subst 11970 861 2411 11972 12003
mp 11801 11943 12004
mp 10617 12005 3894
subst 10653 10654 5136 11763 12006
mp 10652 3894 12007
intro 12008
gen 12009
mp 10619 10651 12010
intro 12011
dne 12012
mp 5134 3894 12013
intro 12014
gen 12015
mp 10549 10581 12016
intro 12017
dne 12018
mp 5133 3894 12019
intro 12020
gen 12021
mp 10546 10547 12022
intro 12023
dne 12024
intro 12025
intro 12026
intro 12027
gen 12028
gen 12029
gen 12030
gen 12031
gen 12032
mp 2521 10533 12033
intro 12034
imp 1560 89
* 17 373
+ 2364 12037
+ 70 12037
= 12038 12039
* 17 633
+ 12041 1
+ 148 1
= 12042 12043
= 12041 148
imp 12044 12045
* 112 635
+ 12047 1
= 12048 8
= 12047 5
imp 12049 12050
all 12051
spec 40 2364 3894
spec 12052 70 12053
spec 12046 12037 12054
* 112 633
+ 12041 12056
= 12057 1
* 18 373
* 2981 633
= 12060 1
* 193 112
+ 148 12056
= 12062 12063
= 1 274
= 1 8561
mp 2354 3894 3894
intro 12067
intro 12068
mp 2362 3894 12069
intro 12070
dne 12071
imp 6672 89
= 8 584
imp 12074 89
all 12075
imp 12076 89
imp 12073 12077
spec 1416 127 3894
spec 12078 112 12079
mp 12036 12080 3894
mp 1566 12072 12081
refl 113
law 12083
subst 12066 113 127 12082 12084
refl 127
law 12086
subst 12065 127 113 12085 12087
s 8561
* 12089 112
= 12090 1
+ 17 6658
+ 7712 12092
= 1 12063
= 12063 1
+ 7712 12037
+ 2711 12056
= 12097 11604
= 12056 1
* 17 4334
* 112 4336
= 12101 1
* 17 51
+ 12103 6658
* 112 51
+ 12105 7671
+ 1 7671
= 12106 12107
spec 53 17 3894
refl 12104
law 12110
subst 12108 12103 17 12109 12111
* 112 231
+ 12105 328
= 12113 12114
spec 11642 51 11643
spec 12115 112 12116
subst 12102 12104 12092 12112 12117
= 12056 328
refl 12037
law 12120
subst 12119 373 4334 8882 12121
subst 12099 12100 12092 12118 12122
refl 12096
law 12124
subst 12098 12037 12092 12123 12125
+ 1 12056
= 12063 12127
refl 12039
law 12129
subst 12128 70 7712 11617 12130
subst 12095 12096 12093 12126 12131
subst 12094 12039 12093 12132 12130
+ 51 4355
* 12134 17
+ 5 127
+ 51 12136
* 12137 112
= 12138 1
+ 7712 6658
+ 17 12140
+ 112 11604
+ 2711 113
= 12142 12143
+ 127 8
+ 5 128
= 12145 12146
all 12147
spec 34 17 3894
spec 12148 7712 12149
spec 12144 6658 12150
* 4355 17
+ 8835 12152
* 12136 112
+ 10210 12154
= 12155 1
+ 17 12152
+ 112 12154
= 12158 113
= 12154 1
+ 7712 421
+ 2711 5136
= 12162 11604
spec 8693 17 8694
refl 12161
law 12165
subst 12163 421 6658 12164 12166
* 12136 1
+ 59 5225
= 12168 12169
spec 80 1 3894
spec 79 112 12171
spec 12170 17 12172
subst 12160 12161 12140 12167 12173
refl 12157
law 12175
subst 12159 12152 12140 12174 12176
+ 1 12154
= 12155 12178
refl 12153
law 12180
subst 12179 8835 17 11742 12181
subst 12156 12157 12141 12177 12182
* 12137 1
+ 55 12168
= 12184 12185
spec 8857 4355 8858
spec 12186 17 12187
subst 12139 12153 12141 12183 12188
subst 12139 12141 12093 12151 12189
= 12090 2648
s 113
= 12089 1
+ 4355 51
+ 12136 51
= 12195 1
+ 1 4334
+ 5 231
= 12198 4348
spec 34 1 3894
spec 33 51 12200
spec 12199 112 12201
+ 1 3950
+ 5 3943
= 12204 8
refl 12203
law 12206
subst 12205 3950 4334 4357 12207
+ 12136 1
= 12209 12146
spec 23 1 3894
spec 22 112 12211
spec 12210 51 12212
subst 12196 12203 12197 12208 12213
subst 12196 12197 12134 12202 12214
s 4355
= 1 12195
+ 4355 0
s 12218
+ 12136 0
s 12220
= 12221 193
add0 4355
law 12223
refl 12219
law 12225
subst 12222 12218 4355 12224 12226
addS 4355 0
law 12228
subst 12196 12219 12216 12227 12229
refl 12194
law 12231
subst 12217 12194 12216 12230 12232
= 12089 193
spec 3932 1 3933
refl 12192
law 12236
subst 12234 113 4355 12235 12237
subst 12193 12216 12194 12233 12238
subst 12193 12194 12134 12215 12239
* 12192 17
refl 12241
law 12242
subst 12191 12192 12134 12240 12243
subst 12091 12135 12093 12190 12244
subst 12091 12093 12039 12133 12245
subst 12064 113 127 12088 12246
= 1 8619
= 18 0
imp 1748 12249
* 59 3225
= 12251 17
imp 12252 89
imp 1099 12253
imp 12254 89
imp 12255 89
imp 1714 12256
imp 12257 89
imp 12258 89
imp 1785 12259
imp 12260 89
imp 12261 89
imp 1750 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 639 12276
imp 12277 89
imp 12250 12278
imp 12279 89
imp 2723 5228
imp 2754 5406
imp 12282 89
imp 12283 89
imp 2730 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 2728 12298
imp 12299 89
imp 12281 12300
imp 12301 89
+ 6039 1
= 12303 635
imp 12304 89
all 12305
imp 12306 89
imp 12307 191
= 1002 861
imp 12309 89
all 12310
imp 12311 89
= 2896 1143
= 169 4123
imp 12314 89
all 12315
imp 12316 89
imp 12317 924
all 12318
all 12319
s 1257
* 12321 5
s 12322
= 1002 12323
imp 12324 89
all 12325
imp 12326 89
* 1 12323
+ 12328 274
= 17 12329
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
imp 12327 12334
imp 12335 89
imp 12336 89
imp 12320 12337
imp 12338 89
imp 12339 89
imp 254 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
imp 12348 2924
imp 12349 89
imp 12350 89
imp 12313 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12312 12365
imp 12366 89
imp 12308 12367
imp 12368 89
* 1 633
= 8619 12370
imp 12369 12371
imp 12302 12372
imp 1201 1561
imp 1247 3313
imp 12375 89
imp 12376 89
imp 1210 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 1208 12391
imp 12392 89
imp 12374 12393
imp 12394 89
+ 2859 1
= 12396 861
imp 12397 89
all 12398
imp 12399 89
imp 12400 191
= 2719 1038
imp 12402 89
all 12403
imp 12404 89
+ 1143 112
= 12406 1611
= 1002 11081
imp 12408 89
all 12409
imp 12410 89
+ 11086 274
= 17 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
imp 12419 89
imp 11078 12420
imp 12421 89
imp 12422 89
imp 254 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
= 634 12323
imp 12432 89
all 12433
imp 12434 89
+ 12328 127
= 17 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12435 12441
imp 12442 89
imp 12443 89
imp 12320 12444
imp 12445 89
imp 12446 89
imp 254 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 1718
imp 12456 89
imp 12457 89
imp 12431 12458
imp 12459 89
imp 12460 89
imp 12407 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12405 12475
imp 12476 89
imp 12401 12477
imp 12478 89
* 1 635
= 1073 12480
imp 12479 12481
imp 12395 12482
all 12483
imp 6403 1561
imp 6101 1923
imp 12486 89
imp 12487 89
imp 6409 12488
imp 12489 89
imp 12490 89
all 12491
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
imp 6408 12502
imp 12503 89
imp 12485 12504
imp 12505 89
+ 8185 1
= 12507 373
imp 12508 89
all 12509
imp 12510 89
imp 12511 191
= 2012 1576
= 1002 11173
imp 12514 89
all 12515
imp 12516 89
+ 11178 274
= 17 12518
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 12517 12523
imp 12524 89
imp 12525 89
imp 11170 12526
imp 12527 89
imp 12528 89
imp 254 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 2051
imp 12538 89
imp 12539 89
imp 12513 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 9814 12554
imp 12555 89
imp 12512 12556
imp 12557 89
= 1039 2289
imp 12558 12559
imp 12506 12560
all 12561
all 12562
spec 2295 127 3894
spec 12563 112 12564
spec 12484 17 12565
spec 12373 18 12566
mp 2328 12567 3894
= 113 0
imp 12307 12569
+ 591 127
* 59 12571
= 12572 17
imp 12573 89
imp 1099 12574
imp 12575 89
imp 12576 89
imp 2921 12577
imp 12578 89
imp 12579 89
imp 12348 12580
imp 12581 89
imp 12582 89
imp 12313 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12312 12597
imp 12598 89
imp 12570 12599
imp 12600 89
imp 2945 12601
imp 12302 12602
= 1197 861
imp 12604 89
all 12605
imp 12606 89
imp 12607 191
= 2719 591
imp 12609 89
all 12610
imp 12611 89
= 12406 994
imp 1247 12458
imp 12614 89
imp 12615 89
imp 12613 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12612 12630
imp 12631 89
imp 12608 12632
imp 12633 89
imp 12400 216
imp 12455 1792
imp 12636 89
imp 12637 89
imp 12431 12638
imp 12639 89
imp 12640 89
imp 12407 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12405 12655
imp 12656 89
imp 12635 12657
imp 12658 89
imp 12634 12659
imp 12395 12660
all 12661
= 6067 373
imp 12663 89
all 12664
imp 12665 89
imp 12666 191
= 2012 1135
imp 6101 2051
imp 12669 89
imp 12670 89
imp 12668 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 9872 12685
imp 12686 89
imp 12667 12687
imp 12688 89
imp 12511 216
imp 12537 2110
imp 12691 89
imp 12692 89
imp 12513 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 9814 12707
imp 12708 89
imp 12690 12709
imp 12710 89
imp 12689 12711
imp 12506 12712
all 12713
all 12714
spec 2136 127 3894
spec 12715 112 12716
spec 12662 17 12717
spec 12603 5 12718
mp 2328 12719 3894
mp 2353 12720 3894
mp 12280 12568 12721
refl 8606
law 12723
subst 12248 8606 12059 12722 12724
subst 12061 8606 12039 12247 12725
+ 2711 12092
+ 5 12727
= 1 12060
* 10141 4334
* 3927 4336
= 12731 1
+ 8828 12092
+ 17 7699
+ 12734 1
+ 17 8687
= 12735 12736
+ 112 8
= 159 12738
all 12739
spec 23 5 3894
spec 12740 2711 12741
spec 12737 12092 12742
* 5 4334
+ 12744 12100
* 17 4336
+ 12746 12101
= 12747 1
+ 8828 12100
+ 12734 12101
= 12750 12735
refl 12749
law 12752
subst 12751 12100 12092 12118 12753
+ 1 12101
= 12747 12755
= 12746 1
+ 11653 2711
+ 12103 7699
= 12759 8688
spec 53 5 3894
refl 12758
law 12762
subst 12760 11653 5 12761 12763
* 17 231
+ 12103 70
= 12765 12766
all 11638
spec 74 5 3894
spec 12768 51 12769
spec 12767 112 12770
subst 12757 12758 8828 12764 12771
refl 12745
law 12773
subst 12756 12744 8828 12772 12774
subst 12748 12749 12733 12754 12775
* 3927 1
+ 70 328
= 12777 12778
* 135 1
+ 328 59
= 12780 12781
all 12782
spec 80 5 3894
spec 12783 17 12784
spec 12779 4334 12785
subst 12732 12745 12733 12776 12786
subst 12732 12733 12728 12743 12787
* 10141 373
* 3927 633
= 12790 12777
refl 12789
law 12792
subst 12791 373 4334 8882 12793
= 12060 12370
= 113 4355
spec 15 17 3894
spec 12796 5 12797
refl 12059
law 12799
subst 12795 18 10141 12798 12800
subst 12061 12789 12730 12794 12801
subst 12061 12730 12728 12788 12802
subst 12729 12059 12728 12803 12800
+ 8828 12037
+ 12734 12056
= 12806 12735
refl 12805
law 12808
subst 12807 12037 12092 12123 12809
= 12057 12127
= 12041 1
= 12041 70
refl 2364
law 12814
subst 12813 373 4334 8882 12815
subst 12812 12744 8828 12772 12816
refl 12038
law 12818
subst 12811 2364 8828 12817 12819
subst 12058 12805 12733 12810 12820
subst 12058 12733 12728 12743 12821
subst 12058 12728 12059 12804 12822
subst 12058 12059 12039 12726 12823
mp 12040 12055 12824
mp 2365 3894 12825
intro 12826
= 12041 64
imp 2802 191
imp 2723 12829
imp 6678 191
= 25 591
imp 12832 89
all 12833
imp 12834 89
= 1133 994
imp 1247 1835
imp 12837 89
imp 12838 89
imp 12836 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 12835 12853
imp 12854 89
imp 12831 12855
imp 12856 89
imp 12857 191
imp 6678 12858
all 12859
spec 1860 127 3894
spec 12860 112 12861
spec 12830 17 12862
mp 1560 12863 3894
mp 2328 12864 3894
subst 9587 17 0 12865 9595
* 0 5
= 12370 12867
imp 2945 191
imp 2890 12869
spec 12860 373 12861
spec 12870 5 12871
= 128 633
imp 12873 89
all 12874
imp 12875 89
imp 3248 6672
imp 2723 12877
spec 6685 112 6687
spec 12878 373 12879
mp 1560 12880 3894
spec 102 112 3894
mp 12876 12881 12882
mp 1672 12872 12883
mp 2353 12884 3894
subst 5138 5 0 12885 5223
* 0 633
= 12887 1
= 1 12867
spec 49 1 3894
refl 48
law 12891
subst 12889 48 0 12890 12892
* 0 4334
spec 49 4334 3894
= 12887 48
* 0 373
refl 12897
law 12898
subst 12896 373 4334 8882 12899
subst 12888 12894 0 12895 12900
subst 12888 0 48 12893 12901
subst 12868 0 5 12886 12902
subst 12828 0 17 12866 12903
mp 2365 3894 12904
intro 12905
mp 12036 12827 12906
intro 12907
dne 12908
intro 12909
intro 12910
intro 12911
gen 12912
gen 12913
gen 12914
gen 12915
gen 12916
mp 2373 12035 12917
intro 12918
imp 1865 89
= 1002 5
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 12925 5753
spec 1416 112 3894
spec 12926 17 12927
mp 12920 12928 3894
= 8606 2364
imp 1001 9526
imp 12931 89
imp 12932 89
imp 254 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
spec 988 127 3894
= 8619 12041
* 861 127
= 12946 12047
* 1038 274
* 127 861
= 12948 12949
= 69 193
imp 12951 89
all 12952
= 59 0
imp 12954 89
spec 198 59 3894
= 0 59
= 0 1
imp 12958 89
imp 235 12959
spec 189 0 3894
spec 12960 59 12961
= 231 148
imp 12963 89
all 12964
imp 12965 89
imp 235 12966
imp 565 12967
spec 326 5 3894
spec 12968 1 12969
imp 5213 235
spec 1826 584 3894
spec 12971 5 12972
mp 1920 12973 3894
mp 319 12970 12974
imp 10544 235
spec 1826 112 3894
spec 12976 1 12977
mp 1099 12978 3894
mp 235 12975 12979
mp 323 12962 12980
= 1 69
refl 59
law 12983
subst 12982 59 0 3894 12984
mp 12957 12981 12985
intro 12986
mp 12955 12956 12987
* 1003 584
* 274 1038
= 12989 12990
* 12989 193
* 12990 193
= 12992 12993
* 1143 591
* 12995 193
* 584 1003
* 12997 193
= 12996 12998
= 12995 12997
imp 12999 13000
* 1611 762
* 13002 193
= 13003 221
= 13002 5
imp 13004 13005
all 13006
spec 229 12989 3894
spec 13007 12990 13008
spec 13001 1 13009
* 12995 1
* 12997 1
= 13011 13012
* 12995 421
= 13014 1
* 69 584
* 1003 13016
* 12990 69
* 421 591
* 1143 13019
= 13020 1
* 1003 112
* 1143 127
= 13023 1
* 8917 5
* 13025 274
* 13022 17
* 13027 584
= 13028 1
* 5 10668
* 274 591
* 17 13031
* 5 13032
+ 13030 13033
* 12997 421
= 1 13035
= 13035 1
+ 274 13031
* 13038 6647
* 584 762
+ 584 13040
* 13041 6658
= 13042 1
* 274 6647
* 13031 6647
+ 13044 13045
* 584 6658
* 13040 6658
+ 13047 13048
= 13049 1
+ 13030 13045
* 112 584
* 17 13052
+ 13053 13048
+ 13053 1
= 13054 13055
= 13048 1
* 17 591
* 5 13058
* 274 13059
* 17 9385
* 584 13061
= 13062 1
* 274 13058
* 5 13064
* 584 9385
* 17 13066
= 13067 70
= 13066 1
* 10668 591
* 13052 1
* 112 11690
= 13071 13072
spec 10991 274 10992
spec 13073 591 13074
* 11020 591
* 584 112
* 13077 762
* 1 762
= 13078 13079
= 11690 9494
spec 66 274 3894
spec 13081 17 13082
refl 13076
law 13084
subst 13080 11020 10668 13083 13085
= 1 13078
* 13077 1
* 584 328
= 13088 13089
* 11692 1
* 591 59
= 13091 13092
all 13093
spec 86 274 3894
spec 13094 17 13095
spec 13090 591 13096
subst 13087 13076 13064 13097 13085
subst 13069 13076 13070 13086 13098
subst 13069 13070 13032 13075 13099
refl 13065
law 13101
subst 13068 13064 13032 13100 13102
* 275 13058
= 11681 11691
spec 10971 274 10972
spec 13105 13058 13106
* 8909 13058
* 7685 9385
* 1 9385
= 13109 13110
spec 13081 5 13082
refl 13108
law 13113
subst 13111 8909 275 13112 13114
= 1 13109
* 7685 1
* 584 70
= 13117 13118
spec 13094 5 13095
spec 13119 13058 13120
subst 13116 13108 13060 13121 13114
subst 13063 13108 13104 13115 13122
subst 13063 13104 13065 13107 13123
subst 13063 13065 13033 13103 13124
* 591 6647
* 274 13126
* 762 6658
* 584 13128
= 13129 11690
= 13128 1
* 591 17
* 5 13132
* 762 112
* 17 13134
= 13135 70
* 762 1
= 13137 13079
spec 66 591 3894
spec 13138 17 13139
refl 13133
law 13141
subst 13136 13132 13058 13140 13142
* 830 17
* 17 762
* 13145 1
* 17 13137
= 13146 13147
spec 10971 591 10972
spec 13148 17 13149
* 11692 17
* 762 17
* 13152 112
= 13153 2648
spec 13138 5 13139
refl 13151
law 13156
subst 13154 11692 830 13155 13157
= 1 13153
* 13152 1
* 762 70
= 13160 13161
* 7945 1
* 795 59
= 13163 13164
all 13165
spec 86 591 3894
spec 13166 5 13167
spec 13162 17 13168
subst 13159 13151 13126 13169 13157
subst 13131 13151 13144 13158 13170
subst 13131 13144 13133 13150 13171
subst 13131 13133 13059 13143 13172
refl 13127
law 13174
subst 13130 13126 13059 13173 13175
* 13040 1
* 584 13137
= 13177 13178
spec 13094 591 13095
spec 13179 6647 13180
subst 13057 13127 13060 13176 13181
subst 13057 13060 13033 13125 13182
refl 13051
law 13184
subst 13056 13045 13033 13183 13185
+ 1 13048
= 13049 13187
= 13047 1
* 5 11020
* 17 13077
= 13191 70
refl 13190
law 13193
subst 13192 11020 10668 13083 13194
* 275 17
spec 13105 17 13106
* 8909 17
* 7685 112
= 13199 2648
refl 13198
law 13201
subst 13200 8909 275 13112 13202
= 1 13199
spec 13119 17 13120
subst 13204 13198 13044 13205 13202
subst 13189 13198 13196 13203 13206
subst 13189 13196 13190 13197 13207
subst 13189 13190 13030 13195 13208
refl 13046
law 13210
subst 13188 13044 13030 13209 13211
subst 13050 13051 13034 13186 13212
* 13041 1
+ 11690 13177
= 13214 13215
* 7149 1
+ 8170 59
= 13217 13218
all 13219
spec 80 274 3894
spec 13220 13031 13221
spec 13216 6647 13222
subst 13043 13046 13034 13213 13223
* 13038 69
* 13041 421
= 13226 13214
refl 13225
law 13228
subst 13227 69 6647 10980 13229
* 1 421
= 13035 13231
= 12997 1
* 274 11649
+ 51 762
* 584 13235
= 13236 1
* 274 51
+ 13238 13031
* 584 51
+ 13240 13040
+ 1 13040
= 13241 13242
spec 53 274 3894
refl 13239
law 13245
subst 13243 13238 274 13244 13246
* 584 231
+ 13240 11690
= 13248 13249
* 591 8
+ 11692 8170
= 13251 13252
all 13253
spec 74 274 3894
spec 13254 51 13255
spec 13250 591 13256
subst 13237 13239 13038 13247 13257
= 12997 11690
= 1003 1
+ 1 762
= 4109 13261
spec 15 591 3894
spec 13262 51 13263
= 1 2382
= 2382 1
+ 762 0
s 13267
= 13268 193
add0 591
law 13270
refl 11564
law 13272
subst 13269 11563 591 13271 13273
addS 591 0
law 13275
subst 13266 11564 1038 13274 13276
refl 3964
law 13278
subst 13265 3964 1038 13277 13279
subst 13260 3964 11649 13264 13280
refl 12990
law 13282
subst 13259 1038 11649 13281 13283
subst 13233 13234 13038 13258 13284
refl 13018
law 13286
subst 13232 12990 13038 13285 13287
subst 13037 13225 13039 13230 13288
subst 13037 13039 13034 13224 13289
subst 13036 13018 13034 13290 13287
+ 6647 13059
* 13292 274
+ 6658 13061
* 13294 584
= 13295 1
* 6647 274
* 13059 274
+ 13297 13298
* 6658 584
* 13061 584
+ 13300 13301
= 13302 1
+ 13030 13298
+ 13053 13301
= 13305 13055
= 13301 1
* 13058 274
* 5 13308
* 9385 584
* 17 13310
= 13311 70
= 13310 1
* 17 8799
* 762 584
* 112 13315
= 13316 328
spec 13138 274 13139
refl 13314
law 13319
subst 13317 8799 13031 13318 13320
* 9385 1
* 112 13137
= 13322 13323
spec 10991 591 10992
spec 13324 274 13325
subst 13313 13314 13032 13321 13326
refl 13309
law 13328
subst 13312 13308 13032 13327 13329
* 13061 1
* 17 13322
= 13331 13332
spec 10971 13058 10972
spec 13333 274 13334
subst 13307 13309 13033 13330 13335
refl 13304
law 13337
subst 13306 13298 13033 13336 13338
+ 1 13301
= 13302 13340
spec 10967 274 10973
refl 13299
law 13343
subst 13341 13297 13030 13342 13344
subst 13303 13304 13034 13339 13345
* 13294 1
+ 10965 13331
= 13347 13348
+ 7671 5
* 13350 1
* 7671 1
+ 13352 59
= 13351 13353
all 13354
spec 80 6647 3894
spec 13355 13059 13356
spec 13349 274 13357
subst 13296 13299 13034 13346 13358
= 13028 9494
= 13027 1
+ 17 13058
* 13362 5
+ 112 9385
* 13364 17
= 13365 1
* 13058 5
+ 69 13367
* 9385 17
+ 421 13369
= 13370 1
+ 6647 13367
+ 6658 13369
= 13373 7721
= 13369 1
* 17 830
* 112 13145
= 13377 1
* 6647 591
spec 10967 591 10973
* 69 591
* 421 762
= 13382 13079
refl 13381
law 13384
subst 13383 69 6647 10980 13385
= 1 13382
spec 10987 591 10993
subst 13387 13381 13376 13388 13385
subst 13378 13381 13379 13386 13389
subst 13378 13379 13059 13380 13390
* 17 11692
* 112 13152
= 13393 328
refl 13392
law 13395
subst 13394 11692 830 13155 13396
spec 13324 5 13325
subst 13375 13392 13376 13397 13398
subst 13375 13376 13059 13391 13399
refl 13372
law 13401
subst 13374 13367 13059 13400 13402
+ 1 13369
= 13370 13404
refl 13368
law 13406
subst 13405 69 6647 10980 13407
subst 13371 13372 13292 13403 13408
* 13364 1
+ 328 13322
= 13410 13411
spec 11721 13058 11722
spec 13412 5 13413
subst 13366 13368 13292 13409 13414
= 13027 7712
= 13022 1
* 11649 17
* 13235 112
= 13419 1
+ 8835 13132
+ 10210 13134
= 13422 1
+ 17 13132
+ 112 13134
= 13425 113
refl 13424
law 13427
subst 13426 13132 13058 13140 13428
+ 1 13134
= 13422 13430
refl 13421
law 13432
subst 13431 8835 17 11742 13433
subst 13423 13424 13362 13429 13434
* 13235 1
+ 55 13137
= 13436 13437
spec 8857 591 8858
spec 13438 17 13439
subst 13420 13421 13362 13435 13440
= 13022 2648
refl 8917
law 13443
subst 13442 1038 11649 13281 13444
subst 13417 13418 13362 13441 13445
refl 13025
law 13447
subst 13416 8917 13362 13446 13448
subst 13361 13363 13292 13415 13449
refl 13026
law 13451
subst 13360 13025 13292 13450 13452
subst 13029 13293 13034 13359 13453
subst 13029 13034 13018 13291 13454
= 1 13028
* 1611 274
s 13457
+ 13458 1
= 13459 1689
imp 13460 89
all 13461
imp 13462 89
+ 1694 13457
= 17 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13463 13469
imp 13470 89
imp 13471 89
imp 1686 13472
imp 13473 89
imp 13474 89
imp 254 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
* 1576 584
s 13484
+ 13485 1
= 13486 1760
imp 13487 89
all 13488
imp 13489 89
+ 1765 13484
= 17 13491
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
imp 13490 13496
imp 13497 89
imp 13498 89
imp 1757 13499
imp 13500 89
imp 13501 89
imp 254 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
+ 1038 127
= 13511 1003
+ 2021 1
= 13513 1003
imp 13514 89
all 13515
imp 13516 89
= 274 0
imp 13517 13518
= 6067 1143
imp 13520 89
all 13521
imp 13522 89
= 11162 1257
= 1002 11277
imp 13525 89
all 13526
imp 13527 89
+ 11282 274
= 17 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13528 13534
imp 13535 89
imp 13536 89
imp 11274 13537
imp 13538 89
imp 13539 89
imp 254 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
* 59 795
= 13549 17
imp 13550 89
imp 1099 13551
imp 13552 89
imp 13553 89
imp 11198 13554
imp 13555 89
imp 13556 89
imp 13548 13557
imp 13558 89
imp 13559 89
imp 13524 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13523 13574
imp 13575 89
imp 13519 13576
imp 13577 89
+ 1687 1
= 13579 1143
imp 13580 89
all 13581
imp 13582 89
= 584 0
imp 13583 13584
= 6176 1611
imp 13586 89
all 13587
imp 13588 89
= 11266 1220
= 1002 11383
imp 13591 89
all 13592
imp 13593 89
+ 11388 274
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
imp 13602 89
imp 11380 13603
imp 13604 89
imp 13605 89
imp 254 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
* 59 994
= 13615 17
imp 13616 89
imp 1099 13617
imp 13618 89
imp 13619 89
imp 11302 13620
imp 13621 89
imp 13622 89
imp 13614 13623
imp 13624 89
imp 13625 89
imp 13590 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13589 13640
imp 13641 89
imp 13585 13642
imp 13643 89
+ 1003 274
= 13645 1143
* 1257 591
s 13647
+ 13648 1
= 13649 12323
imp 13650 89
all 13651
imp 13652 89
+ 12328 13647
= 17 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13653 13659
imp 13660 89
imp 13661 89
imp 12320 13662
imp 13663 89
imp 13664 89
imp 254 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
* 13022 1
* 13674 584
= 13675 13023
imp 12941 13676
imp 13510 13677
imp 13673 13678
imp 13646 13679
imp 13644 13680
+ 1758 1
= 13682 1611
imp 13683 89
all 13684
imp 13685 89
= 591 0
imp 13686 13687
= 6282 1576
imp 13689 89
all 13690
imp 13691 89
= 11372 4123
= 169 7444
imp 13694 89
all 13695
imp 13696 89
imp 13697 924
all 13698
all 13699
s 4964
* 13701 5
s 13702
= 1002 13703
imp 13704 89
all 13705
imp 13706 89
* 1 13703
+ 13708 274
= 17 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13707 13714
imp 13715 89
imp 13716 89
imp 13700 13717
imp 13718 89
imp 13719 89
imp 254 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
* 59 1135
= 13729 17
imp 13730 89
imp 1099 13731
imp 13732 89
imp 13733 89
imp 11408 13734
imp 13735 89
imp 13736 89
imp 13728 13737
imp 13738 89
imp 13739 89
imp 13693 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13692 13754
imp 13755 89
imp 13688 13756
imp 13757 89
+ 1143 584
= 13759 1611
* 1220 762
s 13761
+ 13762 1
= 13763 11081
imp 13764 89
all 13765
imp 13766 89
+ 11086 13761
= 17 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13767 13773
imp 13774 89
imp 13775 89
imp 11078 13776
imp 13777 89
imp 13778 89
imp 254 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
= 5230 13457
imp 5186 13788
imp 12455 13789
imp 13787 13790
imp 13760 13791
imp 13758 13792
all 13793
+ 12321 1
= 13795 1576
imp 13796 89
all 13797
imp 13798 89
= 762 0
imp 13799 13800
= 7039 1257
imp 13802 89
all 13803
imp 13804 89
+ 4123 112
= 13806 4747
= 169 10853
imp 13808 89
all 13809
imp 13810 89
imp 13811 924
all 13812
all 13813
s 7265
* 13815 5
s 13816
= 1002 13817
imp 13818 89
all 13819
imp 13820 89
* 1 13817
+ 13822 274
= 17 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13821 13828
imp 13829 89
imp 13830 89
imp 13814 13831
imp 13832 89
imp 13833 89
imp 254 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
= 634 13703
imp 13843 89
all 13844
imp 13845 89
+ 13708 127
= 17 13847
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 13846 13852
imp 13853 89
imp 13854 89
imp 13700 13855
imp 13856 89
imp 13857 89
imp 254 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
* 59 1256
= 13867 17
imp 13868 89
imp 1099 13869
imp 13870 89
imp 13871 89
imp 13866 13872
imp 13873 89
imp 13874 89
imp 13842 13875
imp 13876 89
imp 13877 89
imp 13807 13878
imp 13879 89
imp 13880 89
all 13881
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
imp 13805 13892
imp 13893 89
imp 13801 13894
imp 13895 89
+ 1611 591
= 13897 1576
imp 5213 1286
imp 11106 13899
imp 12537 13900
imp 13898 13901
imp 13896 13902
all 13903
all 13904
+ 11079 1
= 13906 1257
imp 13907 89
all 13908
imp 13909 89
= 795 0
imp 13910 13911
= 7244 1220
imp 13913 89
all 13914
imp 13915 89
+ 4747 112
= 13917 4855
s 7436
= 169 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 924
all 13924
all 13925
s 7444
* 13927 5
s 13928
= 1002 13929
imp 13930 89
all 13931
imp 13932 89
* 1 13929
+ 13934 274
= 17 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13933 13940
imp 13941 89
imp 13942 89
imp 13926 13943
imp 13944 89
imp 13945 89
imp 254 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
= 634 13817
imp 13955 89
all 13956
imp 13957 89
+ 13822 127
= 17 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13958 13964
imp 13965 89
imp 13966 89
imp 13814 13967
imp 13968 89
imp 13969 89
imp 254 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
* 59 1219
= 13979 17
imp 13980 89
imp 1099 13981
imp 13982 89
imp 13983 89
imp 13978 13984
imp 13985 89
imp 13986 89
imp 13954 13987
imp 13988 89
imp 13989 89
imp 13918 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 13916 14004
imp 14005 89
imp 13912 14006
imp 14007 89
imp 1099 13550
imp 11198 14009
imp 13548 14010
imp 13524 14011
imp 14008 14012
all 14013
all 14014
all 14015
+ 11171 1
= 14017 1220
imp 14018 89
all 14019
imp 14020 89
imp 14021 1202
= 7425 4123
imp 14023 89
all 14024
imp 14025 89
+ 4855 112
= 14027 4964
s 10845
= 169 14029
imp 14030 89
all 14031
imp 14032 89
imp 14033 924
all 14034
all 14035
s 10853
* 14037 5
s 14038
= 1002 14039
imp 14040 89
all 14041
imp 14042 89
* 1 14039
+ 14044 274
= 17 14045
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 14043 14050
imp 14051 89
imp 14052 89
imp 14036 14053
imp 14054 89
imp 14055 89
imp 254 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
= 634 13929
imp 14065 89
all 14066
imp 14067 89
+ 13934 127
= 17 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14068 14074
imp 14075 89
imp 14076 89
imp 13926 14077
imp 14078 89
imp 14079 89
imp 254 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 1290
imp 14089 89
imp 14090 89
imp 14064 14091
imp 14092 89
imp 14093 89
imp 14028 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14026 14108
imp 14109 89
imp 14022 14110
imp 14111 89
imp 11302 1543
imp 13614 14113
imp 13590 14114
imp 14112 14115
all 14116
all 14117
all 14118
all 14119
+ 11275 1
= 14121 584
imp 14122 89
all 14123
imp 14124 89
imp 14125 1202
= 1204 4747
imp 14127 89
all 14128
imp 14129 89
= 1209 7265
v n23
s 14132
= 169 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 924
all 14138
all 14139
s 13919
* 14141 5
s 14142
= 1002 14143
imp 14144 89
all 14145
imp 14146 89
* 1 14143
+ 14148 274
= 17 14149
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 14147 14154
imp 14155 89
imp 14156 89
imp 14140 14157
imp 14158 89
imp 14159 89
imp 254 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14168 1293
imp 14169 89
imp 14170 89
imp 14131 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14130 14185
imp 14186 89
imp 14126 14187
imp 14188 89
= 1133 4123
imp 13728 1544
imp 14190 14191
imp 14189 14192
all 14193
all 14194
all 14195
all 14196
all 14197
spec 1553 1003 3894
spec 14198 1038 14199
spec 14120 274 14200
spec 14016 127 14201
spec 13905 13022 14202
spec 13794 8917 14203
spec 13681 5 14204
mp 13578 14205 3894
= 13645 1
s 12571
+ 762 274
s 14209
= 14210 193
refl 14208
law 14212
subst 14211 12571 762 3894 14213
+ 127 591
+ 51 14215
= 1 14210
= 14210 1
+ 14215 51
+ 274 762
+ 14220 51
= 14221 1
+ 127 11649
+ 274 231
+ 51 2355
= 14224 14225
+ 584 8
+ 5 1204
= 14227 14228
all 14229
spec 34 127 3894
spec 14230 51 14231
spec 14226 591 14232
+ 127 3964
+ 274 2382
= 14235 2355
refl 14234
law 14237
subst 14236 3964 11649 13264 14238
+ 14220 1
+ 274 4109
= 14240 14241
= 8050 14227
all 14243
spec 23 127 3894
spec 14244 591 14245
spec 14242 51 14246
subst 14222 14234 14223 14239 14247
subst 14222 14223 14216 14233 14248
s 14215
= 1 14221
+ 14215 0
s 14252
+ 14220 0
s 14254
= 14255 193
add0 14215
law 14257
refl 14253
law 14259
subst 14256 14252 14215 14258 14260
addS 14215 0
law 14262
subst 14222 14253 14250 14261 14263
refl 14219
law 14265
subst 14251 14219 14250 14264 14266
spec 13262 127 13263
subst 14211 12571 14215 14268 14213
subst 14218 14250 14219 14267 14269
subst 14218 14219 14216 14249 14270
subst 14217 14208 14216 14271 14213
+ 11649 127
+ 13235 274
= 14274 1
+ 51 12571
+ 51 14209
= 14277 231
refl 14276
law 14279
subst 14278 12571 14215 14268 14280
+ 13235 1
+ 51 4109
= 14282 14283
spec 4350 591 4351
spec 14284 127 14285
subst 14275 14276 14216 14281 14286
+ 1 274
= 13645 14288
refl 13511
law 14290
subst 14289 1038 11649 13281 14291
subst 14207 14273 14216 14287 14292
subst 14207 14216 14208 14272 14293
subst 14207 14208 1003 14214 14294
mp 13512 14206 14295
= 2719 1578
imp 14297 89
all 14298
imp 14299 89
+ 1583 584
= 17 14301
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
imp 14300 14306
imp 14307 89
imp 14308 89
imp 1575 14309
imp 14310 89
imp 14311 89
imp 254 14312
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
= 737 1259
imp 14321 89
all 14322
imp 14323 89
+ 1264 112
= 17 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 14324 14330
imp 14331 89
imp 14332 89
imp 1255 14333
imp 14334 89
imp 14335 89
imp 254 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
* 1257 112
s 14345
+ 14346 1
= 14347 12323
imp 14348 89
all 14349
imp 14350 89
+ 12328 14345
= 17 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 14351 14357
imp 14358 89
imp 14359 89
imp 12320 14360
imp 14361 89
imp 14362 89
imp 254 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14344 14371
spec 984 762 3894
spec 14372 112 14373
mp 14320 14374 3894
mp 13510 14296 14375
= 737 1578
imp 14377 89
all 14378
imp 14379 89
+ 1583 112
= 17 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14380 14386
imp 14387 89
imp 14388 89
imp 1575 14389
imp 14390 89
imp 14391 89
imp 254 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
* 1576 112
s 14401
+ 14402 1
= 14403 1760
imp 14404 89
all 14405
imp 14406 89
+ 1765 14401
= 17 14408
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 14407 14413
imp 14414 89
imp 14415 89
imp 1757 14416
imp 14417 89
imp 14418 89
imp 254 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14400 14427
spec 984 591 3894
spec 14428 17 14429
mp 1896 14430 3894
mp 13483 14376 14431
mp 1065 14432 3894
subst 13456 13026 13022 14433 13452
subst 13024 13026 13018 13455 14434
* 1143 1
= 13020 14436
= 12571 762
imp 6699 13584
imp 4150 13620
imp 14440 89
imp 14441 89
imp 6210 14442
imp 14443 89
imp 14444 89
imp 6705 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 6704 14459
imp 14460 89
imp 14439 14461
imp 14462 89
imp 6994 13687
imp 4774 13734
imp 14465 89
imp 14466 89
imp 6316 14467
imp 14468 89
imp 14469 89
imp 7000 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 6999 14484
imp 14485 89
imp 14464 14486
imp 14487 89
= 14209 795
= 1197 1259
imp 14490 89
all 14491
imp 14492 89
+ 1264 591
= 17 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14493 14499
imp 14500 89
imp 14501 89
imp 1255 14502
imp 14503 89
imp 14504 89
imp 254 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
* 328 591
= 14514 127
imp 12941 14515
imp 14320 14516
imp 14513 14517
imp 14489 14518
imp 14488 14519
imp 7163 13800
imp 4882 13872
imp 14522 89
imp 14523 89
imp 7075 14524
imp 14525 89
imp 14526 89
imp 7169 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 7168 14541
imp 14542 89
imp 14521 14543
imp 14544 89
+ 795 584
= 14546 994
= 6067 1222
imp 14548 89
all 14549
imp 14550 89
+ 1227 762
= 17 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14551 14557
imp 14558 89
imp 14559 89
imp 1218 14560
imp 14561 89
imp 14562 89
imp 254 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
= 1285 274
imp 5186 14572
imp 1284 14573
imp 14571 14574
imp 14547 14575
imp 14545 14576
all 14577
imp 7378 13911
imp 4991 13984
imp 14580 89
imp 14581 89
imp 7292 14582
imp 14583 89
imp 14584 89
imp 7384 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 7383 14599
imp 14600 89
imp 14579 14601
imp 14602 89
+ 994 591
= 14604 1135
imp 5213 13550
imp 3183 14606
imp 6101 14607
imp 14605 14608
imp 14603 14609
all 14610
all 14611
= 994 0
imp 10761 14613
* 59 1248
= 14615 17
imp 14616 89
imp 1099 14617
imp 14618 89
imp 14619 89
imp 10793 14620
imp 14621 89
imp 14622 89
imp 7471 14623
imp 14624 89
imp 14625 89
imp 10769 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 10767 14640
imp 14641 89
imp 14614 14642
imp 14643 89
imp 1099 13616
imp 4150 14645
imp 6210 14646
imp 6705 14647
imp 14644 14648
all 14649
all 14650
all 14651
= 10834 1219
imp 14653 89
all 14654
imp 14655 89
imp 14656 1202
+ 1219 1
= 14658 1248
imp 14659 89
all 14660
imp 14661 89
+ 3657 112
= 14663 3789
= 634 7446
imp 14665 89
all 14666
imp 14667 89
+ 7451 127
= 17 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14668 14674
imp 14675 89
imp 14676 89
imp 7443 14677
imp 14678 89
imp 14679 89
imp 254 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 1290
imp 14689 89
imp 14690 89
imp 10880 14691
imp 14692 89
imp 14693 89
imp 14664 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14662 14708
imp 14709 89
imp 14657 14710
imp 14711 89
imp 4774 1543
imp 6316 14713
imp 7000 14714
imp 14712 14715
all 14716
all 14717
all 14718
all 14719
+ 4747 1
= 14721 584
imp 14722 89
all 14723
imp 14724 89
imp 14725 1202
= 1204 1211
imp 14727 89
all 14728
imp 14729 89
= 1209 4847
= 169 14132
imp 14732 89
all 14733
imp 14734 89
imp 14735 924
all 14736
all 14737
* 13919 5
s 14739
= 1002 14740
imp 14741 89
all 14742
imp 14743 89
* 1 14740
+ 14745 274
= 17 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14744 14751
imp 14752 89
imp 14753 89
imp 14738 14754
imp 14755 89
imp 14756 89
imp 254 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 1293
imp 14766 89
imp 14767 89
imp 14731 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14730 14782
imp 14783 89
imp 14726 14784
imp 14785 89
= 1133 1248
imp 7075 1544
imp 14787 14788
imp 14786 14789
all 14790
all 14791
all 14792
all 14793
all 14794
spec 1553 762 3894
spec 14795 591 14796
spec 14720 584 14797
spec 14652 127 14798
spec 14612 112 14799
spec 14578 17 14800
spec 14520 5 14801
mp 14463 14802 3894
mp 14438 14803 3894
mp 14320 14804 3894
mp 1896 14805 3894
mp 1065 14806 3894
refl 13017
law 14808
subst 14437 13016 112 14807 14809
subst 13021 13022 13018 14435 14810
* 5 8168
* 17 13040
* 5 14813
+ 14812 14814
= 1 13020
* 13235 14812
+ 51 795
* 17 8264
* 14818 14819
= 14820 1
* 51 14812
* 762 14812
+ 14822 14823
* 51 14819
* 795 14819
+ 14825 14826
= 14827 1
+ 14812 14823
+ 14819 14826
+ 14819 1
= 14830 14831
= 14826 1
* 762 8168
* 5 14834
* 795 8264
* 17 14836
= 14837 70
= 14836 1
* 17 13315
* 795 591
* 112 14841
= 14842 328
* 795 1
* 1 795
= 14844 14845
spec 66 762 3894
spec 14846 584 14847
refl 14840
law 14849
subst 14843 13315 13040 14848 14850
* 13145 584
* 112 795
* 14853 1
* 112 14844
= 14854 14855
spec 10991 762 10992
spec 14856 584 14857
* 13152 584
* 795 112
* 14860 591
= 14861 8171
spec 14846 17 14847
refl 14859
law 14864
subst 14862 13152 13145 14863 14865
= 1 14861
* 14860 1
* 795 328
= 14868 14869
* 994 5
* 14871 1
* 994 59
= 14872 14873
all 14874
spec 86 762 3894
spec 14875 17 14876
spec 14870 584 14877
subst 14867 14859 14834 14878 14865
subst 14839 14859 14852 14866 14879
subst 14839 14852 14840 14858 14880
subst 14839 14840 14813 14851 14881
refl 14835
law 14883
subst 14838 14834 14813 14882 14884
* 2618 8168
* 17 795
* 14887 1
* 17 14844
= 14888 14889
spec 10971 762 10972
spec 14890 8168 14891
* 7931 8168
* 795 17
* 14894 8264
* 1 8264
= 14895 14896
spec 14846 5 14847
refl 14893
law 14899
subst 14897 7931 2618 14898 14900
= 1 14895
* 14894 1
* 795 70
= 14903 14904
spec 14875 5 14876
spec 14905 8168 14906
subst 14902 14893 14823 14907 14900
subst 14833 14893 14886 14901 14908
subst 14833 14886 14835 14892 14909
subst 14833 14835 14814 14885 14910
refl 14829
law 14912
subst 14832 14823 14814 14911 14913
+ 1 14826
= 14827 14915
spec 56 14812 3894
refl 14824
law 14918
subst 14916 14822 14812 14917 14919
subst 14828 14829 14815 14914 14920
* 14818 1
+ 55 14844
= 14922 14923
spec 8857 762 8858
spec 14924 14812 14925
subst 14821 14824 14815 14921 14926
* 13235 13016
* 14818 13019
= 14929 14922
= 13019 1
* 6647 584
spec 10967 584 10973
= 13019 8171
refl 13016
law 14935
subst 14934 69 6647 10980 14936
subst 14931 14932 14812 14933 14937
refl 14928
law 14939
subst 14930 13016 14812 14938 14940
* 1 13019
= 13020 14942
= 1143 1
+ 1 795
= 4733 14945
spec 15 762 3894
spec 14946 51 14947
= 1 2422
= 2422 1
+ 795 0
s 14951
= 14952 193
add0 762
law 14954
refl 13268
law 14956
subst 14953 13267 762 14955 14957
addS 762 0
law 14959
subst 14950 13268 1003 14958 14960
refl 2382
law 14962
subst 14949 2382 1003 14961 14963
subst 14944 2382 13235 14948 14964
subst 14943 1003 13235 14965 14809
subst 13021 14928 14817 14941 14966
subst 13021 14817 14815 14927 14967
subst 14816 13017 14815 14968 14809
* 13041 6647
* 591 795
+ 591 14971
* 14972 6658
= 14973 1
* 584 6647
* 13040 6647
+ 14975 14976
* 591 6658
* 14971 6658
+ 14978 14979
= 14980 1
+ 14812 14976
+ 14819 14979
= 14983 14831
= 14979 1
* 5 13145
* 584 14986
* 17 14853
* 591 14988
= 14989 1
* 584 13145
* 5 14991
* 591 14853
* 17 14993
= 14994 70
= 14993 1
* 8168 762
spec 11701 762 11702
* 7685 762
* 7649 795
= 15000 14845
refl 14999
law 15002
subst 15001 7685 8168 8174 15003
= 1 15000
* 7649 1
* 591 328
= 15006 15007
* 7931 1
* 762 59
= 15009 15010
all 15011
spec 86 584 3894
spec 15012 17 15013
spec 15008 762 15014
subst 15005 14999 14991 15015 15003
subst 14996 14999 14997 15004 15016
subst 14996 14997 14813 14998 15017
refl 14992
law 15019
subst 14995 14991 14813 15018 15020
* 2570 13145
* 13058 1
* 17 8170
= 15023 15024
spec 10971 584 10972
spec 15025 13145 15026
* 11031 13145
* 13132 14853
* 1 14853
= 15029 15030
spec 8172 5 8173
refl 15028
law 15033
subst 15031 11031 2570 15032 15034
= 1 15029
* 13132 1
* 591 70
= 15037 15038
spec 15012 5 15013
spec 15039 13145 15040
subst 15036 15028 14987 15041 15034
subst 14990 15028 15022 15035 15042
subst 14990 15022 14992 15027 15043
subst 14990 14992 14814 15021 15044
* 762 6647
* 584 15046
* 795 6658
* 591 15048
= 15049 8170
= 15048 1
* 5 13152
* 17 14860
= 15053 70
refl 15052
law 15055
subst 15054 13152 13145 14863 15056
* 2618 17
spec 14890 17 14891
* 7931 17
* 14894 112
= 15061 2648
refl 15060
law 15063
subst 15062 7931 2618 14898 15064
= 1 15061
spec 14905 17 14906
subst 15066 15060 15046 15067 15064
subst 15051 15060 15058 15065 15068
subst 15051 15058 15052 15059 15069
subst 15051 15052 14986 15057 15070
refl 15047
law 15072
subst 15050 15046 14986 15071 15073
* 14971 1
* 591 14844
= 15075 15076
spec 15012 762 15013
spec 15077 6647 15078
subst 14985 15047 14987 15074 15079
subst 14985 14987 14814 15045 15080
refl 14982
law 15082
subst 14984 14976 14814 15081 15083
+ 1 14979
= 14980 15085
= 14978 1
* 5 7685
* 17 7649
= 15089 70
refl 15088
law 15091
subst 15090 7685 8168 8174 15092
* 2570 17
spec 15025 17 15026
* 11031 17
* 13132 112
= 15097 2648
refl 15096
law 15099
subst 15098 11031 2570 15032 15100
= 1 15097
spec 15039 17 15040
subst 15102 15096 14975 15103 15100
subst 15087 15096 15094 15101 15104
subst 15087 15094 15088 15095 15105
subst 15087 15088 14812 15093 15106
refl 14977
law 15108
subst 15086 14975 14812 15107 15109
subst 14981 14982 14815 15084 15110
* 14972 1
+ 8170 15075
= 15112 15113
* 7364 1
+ 13137 59
= 15115 15116
all 15117
spec 80 584 3894
spec 15118 13040 15119
spec 15114 6647 15120
subst 14974 14977 14815 15111 15121
* 13041 69
* 14972 421
= 15124 15112
refl 15123
law 15126
subst 15125 69 6647 10980 15127
= 13014 13231
= 12995 1
* 13235 584
* 14818 591
= 15132 1
* 51 584
+ 15134 13315
* 51 591
+ 15136 14841
= 15137 1
+ 584 13315
+ 591 14841
= 15140 3153
refl 15139
law 15142
subst 15141 13315 13040 14848 15143
+ 1 14841
= 15137 15145
spec 56 584 3894
refl 15135
law 15148
subst 15146 15134 584 15147 15149
subst 15138 15139 13041 15144 15150
spec 14924 584 14925
subst 15133 15135 13041 15151 15152
= 12995 8171
refl 12989
law 15155
subst 15154 1003 13235 14965 15156
subst 15130 15131 13041 15153 15157
* 12989 69
refl 15159
law 15160
subst 15129 12989 13041 15158 15161
subst 13015 15123 14970 15128 15162
subst 13015 14970 14815 15122 15163
subst 13015 14815 13017 14969 15164
subst 13015 13017 13018 14811 15165
subst 13013 69 193 3894 15166
mp 12994 13010 15167
mp 12991 3894 15168
intro 15169
gen 15170
mp 12953 12988 15171
intro 15172
dne 15173
mp 12950 3894 15174
intro 15175
gen 15176
mp 4434 4435 15177
intro 15178
dne 15179
mp 12947 3894 15180
intro 15181
gen 15182
mp 12943 12944 15183
intro 15184
dne 15185
mp 12945 3894 15186
intro 15187
gen 15188
mp 12943 12944 15189
intro 15190
dne 15191
mp 12930 3894 15192
intro 15193
gen 15194
mp 1869 12929 15195
intro 15196
dne 15197
mp 2290 3894 15198
intro 15199
= 643 2364
imp 2191 191
imp 1560 15202
= 2719 17
imp 15204 89
all 15205
imp 15206 89
imp 15207 191
= 25 584
imp 15209 89
all 15210
imp 15211 89
= 1133 795
imp 2754 1835
imp 15214 89
imp 15215 89
imp 15213 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15212 15230
imp 15231 89
imp 15208 15232
imp 15233 89
imp 15234 191
imp 15207 15235
all 15236
spec 1860 112 3894
spec 15237 17 15238
spec 15203 5 15239
mp 1865 15240 3894
mp 1944 15241 3894
subst 5138 5 0 15242 5223
* 633 0
* 1 373
= 15244 15245
imp 1748 191
imp 1785 1721
imp 15248 89
imp 15249 89
imp 1750 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 639 15264
imp 15265 89
imp 15247 15266
imp 15267 89
imp 15268 191
imp 1748 15269
= 12303 17
imp 15271 89
all 15272
imp 15273 89
imp 15274 191
= 25 861
imp 15276 89
all 15277
imp 15278 89
= 1133 1143
imp 12348 1835
imp 15281 89
imp 15282 89
imp 15280 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15279 15297
imp 15298 89
imp 15275 15299
imp 15300 89
imp 15301 191
imp 15274 15302
all 15303
spec 1860 373 3894
spec 15304 168 15305
spec 15270 1 15306
= 1744 6
imp 15308 89
all 15309
imp 15310 89
imp 12924 15311
spec 175 373 3894
spec 15312 17 15313
mp 1865 15314 3894
mp 2077 15307 15315
mp 2287 15316 3894
subst 5227 1 0 15317 5339
= 15244 1
* 0 168
= 1 12897
= 12897 1
* 0 4563
spec 49 4563 3894
= 12897 48
= 373 1
+ 17 51
spec 12796 51 12797
= 1 3950
= 3950 1
+ 17 0
s 15331
= 8867 193
add0 17
law 15334
refl 15332
law 15336
subst 15333 15331 17 15335 15337
addS 17 0
law 15339
subst 15330 15332 168 15338 15340
refl 15327
law 15342
subst 15329 15327 168 15341 15343
subst 15326 15327 4563 15328 15344
refl 15320
law 15346
subst 15325 168 4563 15345 15347
subst 15322 15323 0 15324 15348
subst 15321 15320 0 15349 15347
* 4334 0
mul0 4334
law 15352
* 1 0
= 15244 15354
* 373 0
refl 15356
law 15357
subst 15355 373 4334 8882 15358
subst 15319 15351 0 15353 15359
subst 15319 0 15320 15350 15360
subst 15246 0 1 15318 15361
subst 15201 0 5 15243 15362
mp 2290 3894 15363
intro 15364
mp 12920 15200 15365
intro 15366
dne 15367
intro 15368
intro 15369
gen 15370
gen 15371
gen 15372
gen 15373
mp 2296 12919 15374
intro 15375
imp 1201 2297
imp 1284 2304
imp 15378 89
imp 15379 89
imp 1247 15380
imp 15381 89
imp 15382 89
imp 1210 15383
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
imp 1208 15397
imp 15398 89
imp 15377 15399
imp 15400 89
imp 6556 104
imp 10692 15402
imp 6699 1561
imp 6210 4153
imp 15405 89
imp 15406 89
imp 6705 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 6704 15421
imp 15422 89
imp 15404 15423
imp 15424 89
imp 6729 104
imp 15425 15426
all 15427
imp 7574 1561
imp 6316 1923
imp 15430 89
imp 15431 89
imp 7580 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 7579 15446
imp 15447 89
imp 15429 15448
imp 15449 89
imp 7601 104
imp 15450 15451
all 15452
all 15453
spec 1974 584 3894
spec 15454 274 15455
spec 15428 1 15456
spec 15403 17 15457
mp 2244 15458 3894
mp 15401 15459 3894
subst 5227 1 17 15460 5339
subst 5226 17 1 15461 5342
subst 5137 112 5 5224 15462
subst 5135 59 421 15463 3894
intro 15464
mp 2247 3894 5349
intro 15466
dne 15467
mp 2245 15465 15468
intro 15469
mp 2244 3894 3894
intro 15471
intro 15472
mp 2247 3894 15473
intro 15474
dne 15475
mp 2244 15470 15476
intro 15477
mp 2248 3894 3894
intro 15479
intro 15480
mp 2250 3894 15481
intro 15482
dne 15483
mp 2248 15478 15484
intro 15485
mp 2250 3894 5373
intro 15487
dne 15488
mp 1194 15486 15489
intro 15490
mp 2251 15491 3894
mp 5134 3894 15492
intro 15493
gen 15494
mp 2253 3894 15495
intro 15496
dne 15497
mp 5133 3894 15498
intro 15499
gen 15500
mp 2256 3894 15501
intro 15502
dne 15503
intro 15504
intro 15505
intro 15506
gen 15507
gen 15508
gen 15509
gen 15510
gen 15511
mp 2265 15376 15512
intro 15513
imp 362 354
spec 206 5 3894
spec 15515 1 15516
mp 200 15517 3894
imp 4377 89
spec 4376 1 3894
intro 3894
mp 2210 3894 15521
mp 117 3894 3894
intro 15523
dne 15524
intro 15525
mp 2211 15522 15526
intro 15527
mp 2214 15520 15528
intro 15529
mp 15519 3894 15530
intro 15531
gen 15532
mp 203 15518 15533
intro 15534
dne 15535
mp 2217 3894 15536
intro 15537
= 8022 5
imp 204 15539
imp 108 990
imp 15541 89
imp 15540 15542
imp 15543 89
spec 2215 0 3894
= 8024 1
spec 214 1 3894
spec 213 5 15547
mp 204 15548 3894
mp 108 15549 3894
subst 15546 1 5 15550 8028
intro 15551
mp 15540 3894 15552
refl 0
law 15554
intro 15555
mp 15541 15553 15556
intro 15557
mp 15544 15545 15558
intro 15559
mp 2217 3894 15560
intro 15561
mp 200 15538 15562
intro 15563
dne 15564
gen 15565
gen 15566
mp 2219 15514 15567
intro 15568
spec 988 1 3894
imp 2802 2193
imp 15571 89
imp 15572 89
imp 1065 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 1969 89
all 15585
= 1002 17
imp 15587 89
all 15588
imp 15589 89
imp 15590 191
= 1133 762
imp 1603 1835
imp 15593 89
imp 15594 89
imp 15592 15595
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
imp 15606 89
all 15607
imp 15608 89
imp 4381 15609
imp 15610 89
imp 15591 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
spec 2141 17 3894
spec 15616 5 15617
imp 2513 89
all 15619
imp 15620 89
= 421 59
imp 15622 89
imp 2802 15623
imp 15624 89
imp 15625 89
imp 1065 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
spec 15619 59 3894
= 1002 1074
imp 15636 89
all 15637
imp 15638 89
+ 1079 274
= 17 15640
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 15639 15645
imp 15646 89
imp 15647 89
imp 1072 15648
imp 15649 89
imp 15650 89
imp 254 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
= 69 70
imp 15660 89
imp 2191 15661
imp 15662 89
imp 15663 89
imp 15659 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
spec 15632 5 3894
= 59 59
imp 15671 89
imp 1969 15672
imp 15673 89
imp 15674 89
imp 1537 15675
imp 15676 89
spec 15667 1 3894
mp 1537 3894 3894
mp 1969 3894 3894
mp 15671 15680 12984
intro 15681
mp 15674 15679 15682
intro 15683
mp 15677 15678 15684
intro 15685
mp 15669 15670 15686
intro 15687
mp 15634 15635 15688
intro 15689
mp 15621 3894 15690
intro 15691
gen 15692
mp 15586 15618 15693
intro 15694
dne 15695
mp 15584 3894 15696
intro 15697
gen 15698
mp 987 15570 15699
intro 15700
dne 15701
gen 15702
gen 15703
mp 2209 15569 15704
intro 15705
+ 5931 1
= 15707 17
imp 15708 89
all 15709
imp 15710 89
imp 15711 191
= 25 373
imp 15713 89
all 15714
imp 15715 89
= 1133 861
= 1002 2023
imp 15718 89
all 15719
imp 15720 89
+ 2028 274
= 17 15722
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 15721 15727
imp 15728 89
imp 15729 89
imp 2020 15730
imp 15731 89
imp 15732 89
imp 254 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 1835
imp 15742 89
imp 15743 89
imp 15717 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15716 15758
imp 15759 89
imp 15712 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
all 15765
imp 2141 15766
all 15767
imp 319 191
= 25 0
imp 15770 89
all 15771
imp 15772 89
= 1133 0
= 1002 241
imp 15775 89
all 15776
imp 15777 89
+ 246 274
= 17 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15778 15784
imp 15785 89
imp 15786 89
imp 927 15787
imp 15788 89
imp 15789 89
imp 254 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15798 1835
imp 15799 89
imp 15800 89
imp 15774 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15773 15815
imp 15816 89
imp 15769 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
all 15822
ind 2141
imp 235 990
imp 216 89
all 15826
imp 15827 89
= 992 0
imp 15798 1108
imp 15830 89
imp 15831 89
imp 15829 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15828 15846
imp 15847 89
imp 15825 15848
imp 15849 89
spec 15820 0 3894
imp 235 15850
spec 1131 0 3894
spec 15852 1 15853
imp 12959 235
imp 97 15855
spec 210 0 3894
spec 15856 1 15857
spec 97 1 3894
mp 97 15858 15859
subst 191 0 1 3894 15555
mp 191 3894 15861
intro 15862
mp 12959 15860 15863
mp 235 15854 15864
mp 15850 15851 15865
intro 15866
mp 15822 3894 15867
intro 15868
imp 235 1331
imp 15798 1980
imp 15871 89
imp 15872 89
imp 15829 15873
imp 15874 89
imp 15875 89
all 15876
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
imp 15828 15887
imp 15888 89
imp 15870 15889
imp 15890 89
spec 15820 51 3894
subst 5227 1 0 3894 5339
spec 1412 0 3894
subst 15891 0 1 15893 15894
mp 15891 15892 15895
intro 15896
mp 15822 3894 15897
intro 15898
mp 192 15869 15899
intro 15900
dne 15901
gen 15902
mp 15823 15824 15903
spec 198 1 3894
mp 192 15905 3894
= 2073 112
imp 15907 89
all 15908
imp 15909 89
imp 15910 191
= 113 633
imp 15912 89
all 15913
imp 15914 89
= 1871 1038
imp 2107 1948
imp 15917 89
imp 15918 89
imp 15916 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 15915 15933
imp 15934 89
imp 15911 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 9878 191
= 25 127
imp 15942 89
all 15943
imp 15944 89
= 1133 591
imp 1896 1835
imp 15947 89
imp 15948 89
imp 15946 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15945 15963
imp 15964 89
imp 15941 15965
imp 15966 89
imp 15967 89
all 15968
spec 15616 1 3894
= 1744 127
imp 15971 89
all 15972
imp 15973 89
imp 15974 191
= 128 635
imp 15976 89
all 15977
imp 15978 89
= 1567 1003
imp 1785 2170
imp 15981 89
imp 15982 89
imp 15980 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15979 15997
imp 15998 89
imp 15975 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
= 1002 373
imp 16005 89
all 16006
imp 16007 89
imp 16008 191
= 2012 762
imp 1603 2051
imp 16011 89
imp 16012 89
imp 16010 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 3355 16027
imp 16028 89
imp 16009 16029
imp 16030 89
imp 16031 89
all 16032
imp 15234 89
all 16034
imp 16035 89
spec 16036 6 3894
= 12303 274
imp 16038 89
all 16039
imp 16040 89
imp 16041 191
= 2355 861
imp 16043 89
all 16044
imp 16045 89
= 2729 1143
imp 12348 2781
imp 16048 89
imp 16049 89
imp 16047 16050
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
imp 16061 89
all 16062
imp 16063 89
imp 16046 16064
imp 16065 89
imp 16042 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 15974 216
imp 1638 1792
imp 16073 89
imp 16074 89
imp 1785 16075
imp 16076 89
imp 16077 89
imp 15980 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
imp 15979 16092
imp 16093 89
imp 16072 16094
imp 16095 89
spec 16069 8 3894
= 12303 5
imp 16098 89
all 16099
imp 16100 89
imp 16101 12249
= 8 861
imp 16103 89
all 16104
imp 16105 89
= 992 1143
imp 1065 12256
imp 16108 89
imp 16109 89
imp 12348 16110
imp 16111 89
imp 16112 89
imp 16107 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 16106 16127
imp 16128 89
imp 16102 16129
imp 16130 89
subst 8166 112 168 3894 8348
= 1002 112
imp 16133 89
all 16134
imp 16135 89
imp 16136 1561
= 113 274
imp 16138 89
all 16139
imp 16140 89
= 1871 762
imp 1603 1923
imp 16143 89
imp 16144 89
imp 16142 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 16141 16159
imp 16160 89
imp 16137 16161
imp 16162 89
imp 10485 2297
imp 2754 2307
imp 16165 89
imp 16166 89
imp 10491 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 10490 16181
imp 16182 89
imp 16164 16183
imp 16184 89
= 2719 633
imp 16186 89
all 16187
imp 16188 89
imp 16189 191
= 1678 795
imp 2754 1721
imp 16192 89
imp 16193 89
imp 16191 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 4439 16208
imp 16209 89
imp 16190 16210
imp 16211 89
= 12303 633
imp 16213 89
all 16214
imp 16215 89
imp 16216 15770
= 634 861
imp 16218 89
all 16219
imp 16220 89
= 1678 1143
* 59 8527
= 16223 17
imp 16224 89
imp 1099 16225
imp 16226 89
imp 16227 89
imp 1714 16228
imp 16229 89
imp 16230 89
imp 12348 16231
imp 16232 89
imp 16233 89
imp 16222 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16221 16248
imp 16249 89
imp 16217 16250
imp 16251 89
imp 16212 16252
imp 16185 16253
= 1197 274
imp 16255 89
all 16256
imp 16257 89
imp 16258 1561
= 2355 591
imp 16260 89
all 16261
imp 16262 89
= 2729 994
imp 1247 3252
imp 16265 89
imp 16266 89
imp 16264 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16263 16281
imp 16282 89
imp 16259 16283
imp 16284 89
= 1197 635
imp 16286 89
all 16287
imp 16288 89
imp 16289 191
= 2896 994
imp 1247 2924
imp 16292 89
imp 16293 89
imp 16291 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 4509 16308
imp 16309 89
imp 16290 16310
imp 16311 89
= 12396 635
imp 16313 89
all 16314
imp 16315 89
imp 16316 216
= 1002 1038
imp 16318 89
all 16319
imp 16320 89
= 2896 1611
imp 2921 1792
imp 16323 89
imp 16324 89
imp 12431 16325
imp 16326 89
imp 16327 89
imp 16322 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16321 16342
imp 16343 89
imp 16317 16344
imp 16345 89
imp 16312 16346
imp 16285 16347
all 16348
spec 12715 17 12716
spec 16349 5 16350
spec 16254 1 16351
mp 16163 16352 3894
mp 16031 16353 3894
subst 16131 168 112 16132 16354
mp 16096 16097 16355
intro 16356
mp 16071 3894 16357
intro 16358
gen 16359
mp 16033 16037 16360
intro 16361
dne 16362
mp 16004 3894 16363
intro 16364
gen 16365
mp 15969 15970 16366
intro 16367
dne 16368
mp 15940 3894 16369
intro 16370
gen 16371
mp 196 15906 16372
intro 16373
dne 16374
mp 15765 3894 16375
intro 16376
+ 278 1
= 16378 5
imp 16379 89
all 16380
imp 16381 89
imp 16382 1331
= 8 168
imp 16384 89
all 16385
imp 16386 89
= 992 635
imp 8181 924
all 16389
all 16390
= 1002 8187
imp 16392 89
all 16393
imp 16394 89
+ 8192 274
= 17 16396
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
imp 16395 16401
imp 16402 89
imp 16403 89
imp 16391 16404
imp 16405 89
imp 16406 89
imp 254 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16415 1980
imp 16416 89
imp 16417 89
imp 16388 16418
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
imp 16429 89
all 16430
imp 16431 89
imp 16387 16432
imp 16433 89
imp 16383 16434
imp 16435 89
spec 15763 51 3894
= 15707 5
imp 16438 89
all 16439
imp 16440 89
imp 16441 1331
= 8 373
imp 16443 89
all 16444
imp 16445 89
= 992 861
imp 15741 1980
imp 16448 89
imp 16449 89
imp 16447 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16446 16464
imp 16465 89
imp 16442 16466
imp 16467 89
spec 1412 6 3894
subst 16468 0 1 15893 16469
mp 16436 16437 16470
intro 16471
mp 15765 3894 16472
intro 16473
mp 192 16377 16474
intro 16475
dne 16476
gen 16477
intro 16478
gen 16479
mp 15768 15904 16480
mp 2142 15706 16481
intro 16482
imp 9585 89
= 17 112
imp 16485 89
imp 5450 89
imp 16487 6167
imp 707 16488
spec 210 17 3894
spec 16489 112 16490
mp 1870 16491 12929
subst 9587 17 112 3894 9595
mp 9585 3894 16493
intro 16494
mp 16486 16492 16495
+ 633 5
= 16497 274
imp 16498 12603
+ 635 17
= 16500 584
imp 16501 12661
all 16502
= 8568 591
= 12507 1038
imp 16505 89
all 16506
imp 16507 89
imp 16508 216
= 1197 1003
imp 16510 89
all 16511
imp 16512 89
= 11070 1576
imp 11106 1792
imp 16515 89
imp 16516 89
imp 12537 16517
imp 16518 89
imp 16519 89
imp 16514 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16513 16534
imp 16535 89
imp 16509 16536
imp 16537 89
imp 11130 16538
imp 10692 16539
imp 16504 16540
all 16541
all 16542
= 1555 762
imp 6573 1561
imp 6210 1647
imp 16546 89
imp 16547 89
imp 6579 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
imp 6578 16562
imp 16563 89
imp 16545 16564
imp 16565 89
= 6176 633
imp 16567 89
all 16568
imp 16569 89
imp 16570 191
= 634 795
imp 16572 89
all 16573
imp 16574 89
= 1678 1256
imp 6210 1721
imp 16577 89
imp 16578 89
imp 16576 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16575 16593
imp 16594 89
imp 16571 16595
imp 16596 89
= 13513 633
imp 16598 89
all 16599
imp 16600 89
imp 16601 216
= 634 1143
imp 16603 89
all 16604
imp 16605 89
= 1678 1257
imp 13548 1795
imp 16608 89
imp 16609 89
imp 16607 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16606 16624
imp 16625 89
imp 16602 16626
imp 16627 89
imp 16597 16628
imp 16566 16629
imp 16544 16630
all 16631
all 16632
all 16633
spec 1823 127 3894
spec 16634 112 16635
spec 16543 1 16636
spec 16503 17 16637
spec 16499 5 16638
mp 2008 16639 3894
mp 2328 16640 3894
mp 2353 16641 3894
mp 12280 3894 16642
intro 16643
gen 16644
mp 2010 16496 16645
intro 16646
dne 16647
mp 2131 3894 16648
intro 16649
= 1 18
= 13 51
= 737 112
imp 16653 89
all 16654
imp 16655 89
imp 16656 1331
= 1871 584
imp 1920 1388
imp 16659 89
imp 16660 89
imp 1170 16661
imp 16662 89
imp 16663 89
imp 16658 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 7746 16678
imp 16679 89
imp 16657 16680
imp 16681 89
imp 16656 1561
imp 1170 1923
imp 16684 89
imp 16685 89
imp 16658 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 7746 16700
imp 16701 89
imp 16683 16702
imp 16703 89
= 634 127
imp 16705 89
all 16706
imp 16707 89
imp 16708 2297
= 128 127
imp 16710 89
all 16711
imp 16712 89
= 1567 591
imp 1896 2307
imp 16715 89
imp 16716 89
imp 16714 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 16713 16731
imp 16732 89
imp 16709 16733
imp 16734 89
imp 16708 191
imp 1896 2170
imp 16737 89
imp 16738 89
imp 16714 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16713 16753
imp 16754 89
imp 16736 16755
imp 16756 89
imp 16757 5187
imp 16735 16758
= 1002 274
imp 16760 89
all 16761
imp 16762 89
imp 16763 1561
= 2355 274
imp 16765 89
all 16766
imp 16767 89
= 2729 762
imp 1603 3252
imp 16770 89
imp 16771 89
imp 16769 16772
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
imp 16768 16786
imp 16787 89
imp 16764 16788
imp 16789 89
imp 16763 191
imp 1603 2781
imp 16792 89
imp 16793 89
imp 16769 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16768 16808
imp 16809 89
imp 16791 16810
imp 16811 89
imp 16812 104
imp 16790 16813
all 16814
= 2719 112
imp 16816 89
all 16817
imp 16818 89
imp 16819 1561
= 113 584
imp 16821 89
all 16822
imp 16823 89
= 1871 795
imp 2754 1923
imp 16826 89
imp 16827 89
imp 16825 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16824 16842
imp 16843 89
imp 16820 16844
imp 16845 89
imp 16819 191
imp 2754 1948
imp 16848 89
imp 16849 89
imp 16825 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 16824 16864
imp 16865 89
imp 16847 16866
imp 16867 89
imp 16868 104
imp 16846 16869
all 16870
all 16871
spec 1974 17 3894
spec 16872 17 16873
spec 16815 5 16874
spec 16759 51 16875
subst 3084 112 17 3894 3894
mp 16704 16876 16877
spec 2001 17 3894
mp 16682 16878 16879
subst 5138 5 51 16880 5223
= 231 51
imp 1742 191
imp 1672 16883
spec 15237 168 15238
spec 16884 1 16885
= 7 633
imp 16887 89
all 16888
imp 16889 89
subst 8166 112 17 3894 8348
spec 92 168 3894
subst 16890 17 112 16891 16892
mp 2006 16886 16893
mp 2072 16894 3894
subst 5227 1 0 16895 5339
add0 51
law 16897
subst 16882 0 1 16896 16898
subst 16652 51 5 16881 16899
refl 8
law 16901
subst 16651 8 51 16900 16902
imp 16890 1331
= 1678 127
imp 1714 1388
imp 16906 89
imp 16907 89
imp 1358 16908
imp 16909 89
imp 16910 89
imp 16905 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 6167 16925
imp 16926 89
imp 16904 16927
imp 16928 89
= 373 193
refl 168
law 16931
subst 16930 17 112 16891 16932
spec 2001 168 3894
subst 16929 168 373 16933 16934
subst 15268 51 8 16903 16935
mp 2131 3894 16936
intro 16937
mp 16484 16650 16938
intro 16939
dne 16940
mp 2131 3894 16941
intro 16942
= 13 0
= 2 0
= 113 373
imp 16946 89
all 16947
imp 16948 89
imp 707 12924
imp 1560 16950
imp 108 6672
imp 15207 16952
all 16953
spec 125 373 3894
spec 16954 17 16955
spec 16951 168 16956
mp 1865 16957 3894
spec 102 17 3894
mp 16949 16958 16959
mp 2006 16886 16960
mp 2072 16961 3894
subst 5227 1 0 16962 5339
add0 0
law 16964
subst 16945 0 1 16963 16965
subst 16944 0 5 15243 16966
subst 16651 8 0 16967 16902
= 1744 5
imp 16969 89
all 16970
imp 16971 89
imp 16972 990
= 8 635
imp 16974 89
all 16975
imp 16976 89
= 992 1003
imp 1785 1108
imp 16979 89
imp 16980 89
imp 16978 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 16977 16995
imp 16996 89
imp 16973 16997
imp 16998 89
imp 16972 16999
spec 1131 373 3894
spec 17000 168 17001
mp 2077 17002 15315
subst 15268 0 8 16968 17003
mp 2131 3894 17004
intro 17005
mp 12920 16943 17006
intro 17007
dne 17008
intro 17009
intro 17010
gen 17011
gen 17012
gen 17013
gen 17014
mp 2137 16483 17015
intro 17016
= 169 17
imp 17018 89
all 17019
imp 17020 89
imp 17021 1331
= 1133 274
imp 1194 1388
imp 17024 89
imp 17025 89
imp 1030 17026
imp 17027 89
imp 17028 89
imp 17023 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 7736 17043
imp 17044 89
imp 17022 17045
imp 17046 89
* 52 51
= 17048 1
= 8024 5
= 15331 17
= 1383 5
imp 17052 16682
imp 1441 17053
imp 1537 17054
imp 1537 17055
imp 17051 17056
= 8866 112
imp 16708 1331
imp 1638 1388
imp 17060 89
imp 17061 89
imp 1896 17062
imp 17063 89
imp 17064 89
imp 16714 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 16713 17079
imp 17080 89
imp 17059 17081
imp 17082 89
imp 1384 17083
imp 1441 17084
imp 2166 17085
imp 15659 17086
imp 17058 17087
all 17088
= 8868 127
imp 16763 1331
imp 2778 1388
imp 17092 89
imp 17093 89
imp 1603 17094
imp 17095 89
imp 17096 89
imp 16769 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 16768 17111
imp 17112 89
imp 17091 17113
imp 17114 89
imp 1384 17115
imp 1441 17116
imp 1065 17117
imp 1358 17118
imp 17090 17119
all 17120
all 17121
= 2719 584
imp 17123 89
all 17124
imp 17125 89
imp 17126 1331
= 1204 584
imp 17128 89
all 17129
imp 17130 89
= 1209 795
imp 1284 1388
imp 17133 89
imp 17134 89
imp 2754 17135
imp 17136 89
imp 17137 89
imp 17132 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17131 17152
imp 17153 89
imp 17127 17154
imp 17155 89
imp 1384 17156
imp 1099 17157
imp 1194 17158
imp 1030 17159
imp 17023 17160
all 17161
all 17162
all 17163
= 1197 591
imp 17165 89
all 17166
imp 17167 89
imp 17168 1202
= 3153 591
imp 17170 89
all 17171
imp 17172 89
= 3158 994
imp 3183 1290
imp 17175 89
imp 17176 89
imp 1247 17177
imp 17178 89
imp 17179 89
imp 17174 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17173 17194
imp 17195 89
imp 17169 17196
imp 17197 89
imp 1196 17198
imp 1099 17199
imp 1920 17200
imp 1170 17201
imp 16658 17202
all 17203
all 17204
all 17205
all 17206
imp 10443 1202
imp 6101 1293
imp 17209 89
imp 17210 89
imp 10449 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 10448 17225
imp 17226 89
imp 17208 17227
imp 17228 89
imp 1196 17229
imp 1099 17230
imp 1194 17231
imp 1896 17232
imp 15946 17233
all 17234
all 17235
all 17236
all 17237
all 17238
spec 1325 5 3894
spec 17239 5 17240
spec 17207 51 17241
spec 17164 0 17242
spec 17122 1 17243
spec 17089 1 17244
spec 17057 51 17245
add0 5
law 17247
mp 17050 17246 17248
mp 952 17249 3894
mp 952 17250 3894
mp 938 17251 3894
* 11653 51
= 17253 1
= 17253 52
refl 17048
law 17256
subst 17255 52 1 11657 17257
subst 17254 52 1 11657 17258
mp 17049 17252 17259
mp 17047 3894 17260
intro 17261
gen 17262
mp 987 15570 17263
intro 17264
dne 17265
gen 17266
mp 2002 17017 17267
intro 17268
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 17273 17274
* 591 193
= 17276 17273
= 591 584
imp 17277 17278
* 762 193
= 17280 221
= 762 5
imp 17281 17282
all 17283
spec 229 584 3894
spec 17284 274 17285
spec 17279 1 17286
= 8170 11690
* 591 421
= 17289 1
* 274 69
* 69 274
* 421 584
= 17293 1
* 584 421
= 1 17295
= 17295 1
= 17295 11690
refl 17291
law 17299
subst 17298 69 6647 10980 17300
subst 17297 13044 13030 13209 17301
subst 17296 17291 13030 17302 17300
= 17293 9494
refl 17292
law 17305
subst 17304 69 6647 10980 17306
subst 17294 13297 13030 13342 17307
subst 17294 13030 17291 17303 17308
= 1 17293
imp 6699 13518
imp 4150 13554
imp 17312 89
imp 17313 89
imp 6210 17314
imp 17315 89
imp 17316 89
imp 6705 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 6704 17331
imp 17332 89
imp 17311 17333
imp 17334 89
imp 6994 13584
imp 4774 13620
imp 17337 89
imp 17338 89
imp 6316 17339
imp 17340 89
imp 17341 89
imp 7000 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 6999 17356
imp 17357 89
imp 17336 17358
imp 17359 89
* 328 584
= 17361 127
imp 12941 17362
imp 14320 17363
imp 14513 17364
imp 14489 17365
imp 17360 17366
imp 7163 13687
imp 4882 13734
imp 17369 89
imp 17370 89
imp 7075 17371
imp 17372 89
imp 17373 89
imp 7169 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 7168 17388
imp 17389 89
imp 17368 17390
imp 17391 89
= 5230 274
imp 5186 17393
imp 1284 17394
imp 14571 17395
imp 14547 17396
imp 17392 17397
all 17398
imp 7378 13800
imp 4991 13872
imp 17401 89
imp 17402 89
imp 7292 17403
imp 17404 89
imp 17405 89
imp 7384 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 7383 17420
imp 17421 89
imp 17400 17422
imp 17423 89
imp 3183 13899
imp 6101 17425
imp 14605 17426
imp 17424 17427
all 17428
all 17429
imp 10761 13911
imp 10793 13984
imp 17432 89
imp 17433 89
imp 7471 17434
imp 17435 89
imp 17436 89
imp 10769 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 10767 17451
imp 17452 89
imp 17431 17453
imp 17454 89
imp 4150 14009
imp 6210 17456
imp 6705 17457
imp 17455 17458
all 17459
all 17460
all 17461
spec 14720 274 14797
spec 17462 127 17463
spec 17430 112 17464
spec 17399 17 17465
spec 17367 5 17466
mp 17335 17467 3894
mp 14438 17468 3894
mp 14320 17469 3894
mp 1896 17470 3894
mp 1065 17471 3894
subst 17310 17292 112 17472 17306
subst 8167 17292 17291 17309 17473
subst 14931 112 17291 17474 14807
= 1 13019
subst 17476 13016 14812 14938 14936
= 17289 8170
* 584 69
refl 17479
law 17480
subst 17478 69 6647 10980 17481
subst 17290 14975 14812 15107 17482
subst 17290 14812 13016 17477 17483
subst 17290 13016 17291 17475 17484
subst 17288 69 193 3894 17485
mp 17275 17287 17486
mp 17272 3894 17487
intro 17488
gen 17489
mp 12953 12988 17490
intro 17491
dne 17492
mp 17271 3894 17493
intro 17494
gen 17495
mp 4434 4435 17496
intro 17497
dne 17498
mp 17270 3894 17499
intro 17500
gen 17501
mp 12943 12944 17502
intro 17503
dne 17504
mp 9585 3894 17505
intro 17506
gen 17507
mp 12943 12944 17508
intro 17509
dne 17510
mp 37 3894 17511
intro 17512
gen 17513
mp 1869 12929 17514
intro 17515
dne 17516
mp 104 3894 17517
intro 17518
spec 15203 1 15239
mp 1865 17520 3894
mp 1969 17521 3894
subst 5227 1 0 17522 5339
subst 5187 0 1 17523 15242
mp 104 3894 17524
intro 17525
mp 12920 17519 17526
intro 17527
dne 17528
intro 17529
intro 17530
gen 17531
gen 17532
gen 17533
gen 17534
mp 1975 17269 17535
intro 17536
mp 1832 3894 3894
intro 17538
intro 17539
mp 1855 3894 17540
intro 17541
dne 17542
mp 1831 17543 3894
intro 17544
intro 17545
gen 17546
gen 17547
gen 17548
mp 1861 17537 17549
intro 17550
imp 1468 235
all 17552
imp 1826 17553
all 17554
imp 1441 235
all 17556
ind 1826
spec 1443 1 3894
mp 1441 17559 3894
subst 5227 1 51 17560 5339
spec 314 0 3894
subst 235 51 1 17561 17562
intro 17563
gen 17564
mp 17557 17558 17565
imp 5961 2699
imp 17567 89
imp 17568 89
imp 254 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
= 5 378
imp 17578 89
imp 1099 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
imp 17577 17584
spec 1512 5 3894
spec 17585 1 17586
mp 1468 17587 3894
subst 5138 5 1503 3894 5223
= 231 373
imp 17590 89
all 17591
imp 17592 89
= 231 633
imp 17594 89
all 17595
imp 17596 89
= 231 640
imp 17598 89
all 17599
imp 17600 89
imp 235 17601
imp 17597 17602
spec 326 168 3894
spec 17603 1 17604
spec 314 17 3894
mp 17593 17605 17606
imp 1099 235
spec 17608 1 3894
mp 1502 17609 3894
mp 235 17607 17610
subst 235 1503 5 17589 17611
intro 17612
mp 1504 3894 3894
intro 17614
intro 17615
mp 1506 3894 17616
intro 17617
dne 17618
mp 1504 17613 17619
intro 17620
mp 1502 3894 3894
intro 17622
intro 17623
mp 1506 3894 17624
intro 17625
dne 17626
mp 1502 17621 17627
intro 17628
mp 1507 17629 3894
mp 319 3894 17630
intro 17631
gen 17632
mp 1509 17588 17633
intro 17634
dne 17635
intro 17636
gen 17637
intro 17638
gen 17639
mp 17555 17566 17640
mp 1827 17551 17641
intro 17642
imp 12307 12249
imp 2921 12256
imp 17645 89
imp 17646 89
imp 12348 17647
imp 17648 89
imp 17649 89
imp 12313 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 12312 17664
imp 17665 89
imp 17644 17666
imp 17667 89
imp 12400 3959
* 59 3136
= 17670 17
imp 17671 89
imp 1099 17672
imp 17673 89
imp 17674 89
imp 12455 17675
imp 17676 89
imp 17677 89
imp 12431 17678
imp 17679 89
imp 17680 89
imp 12407 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 12405 17695
imp 17696 89
imp 17669 17697
imp 17698 89
imp 16508 15829
* 59 3131
= 17701 17
imp 17702 89
imp 1099 17703
imp 17704 89
imp 17705 89
imp 11106 17706
imp 17707 89
imp 17708 89
imp 12537 17709
imp 17710 89
imp 17711 89
imp 16514 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 16513 17726
imp 17727 89
imp 17700 17728
imp 17729 89
* 635 1
* 1073 17731
* 17732 992
= 17733 8917
s 13022
+ 17735 1
= 17736 8187
imp 17737 89
all 17738
imp 17739 89
+ 8192 13022
= 17 17741
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
imp 17740 17746
imp 17747 89
imp 17748 89
imp 16391 17749
imp 17750 89
imp 17751 89
imp 254 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
s 13023
+ 17761 1
= 17762 2023
imp 17763 89
all 17764
imp 17765 89
+ 2028 13023
= 17 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 17766 17772
imp 17773 89
imp 17774 89
imp 2020 17775
imp 17776 89
imp 17777 89
imp 254 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
+ 861 635
= 17787 1038
+ 1038 861
= 17789 1003
imp 2020 8252
imp 17791 89
imp 17792 89
imp 254 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
* 8917 1
* 17802 1786
= 17803 13022
= 1786 0
imp 13517 17805
* 59 3445
= 17807 17
imp 17808 89
imp 1099 17809
imp 17810 89
imp 17811 89
imp 11198 17812
imp 17813 89
imp 17814 89
imp 13548 17815
imp 17816 89
imp 17817 89
imp 13524 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 13523 17832
imp 17833 89
imp 17806 17834
imp 17835 89
imp 17804 17836
imp 17801 17837
imp 13483 17838
imp 13510 17839
imp 17790 17840
+ 1003 1038
= 17842 1143
imp 1686 8294
imp 17844 89
imp 17845 89
imp 254 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
= 12251 13023
= 3225 0
imp 13583 17856
* 59 3531
= 17858 17
imp 17859 89
imp 1099 17860
imp 17861 89
imp 17862 89
imp 11302 17863
imp 17864 89
imp 17865 89
imp 13614 17866
imp 17867 89
imp 17868 89
imp 13590 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 13589 17883
imp 17884 89
imp 17857 17885
imp 17886 89
imp 17855 17887
imp 17854 17888
imp 2921 17889
imp 13673 17890
imp 17843 17891
all 17892
+ 1143 1003
= 17894 1611
= 737 1760
imp 17896 89
all 17897
imp 17898 89
+ 1765 112
= 17 17900
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 17899 17905
imp 17906 89
imp 17907 89
imp 1757 17908
imp 17909 89
imp 17910 89
imp 254 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
= 3136 0
imp 13686 17920
* 59 3655
= 17922 17
imp 17923 89
imp 1099 17924
imp 17925 89
imp 17926 89
imp 11408 17927
imp 17928 89
imp 17929 89
imp 13728 17930
imp 17931 89
imp 17932 89
imp 13693 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 13692 17947
imp 17948 89
imp 17921 17949
imp 17950 89
imp 17671 17951
imp 17919 17952
imp 12455 17953
imp 12431 17954
imp 17895 17955
all 17956
all 17957
= 3131 0
imp 13799 17959
* 59 3455
= 17961 17
imp 17962 89
imp 1099 17963
imp 17964 89
imp 17965 89
imp 13866 17966
imp 17967 89
imp 17968 89
imp 13842 17969
imp 17970 89
imp 17971 89
imp 13807 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 13805 17986
imp 17987 89
imp 17960 17988
imp 17989 89
imp 17702 17990
imp 1099 17991
imp 11106 17992
imp 12537 17993
imp 16514 17994
all 17995
all 17996
all 17997
imp 13910 1202
imp 13978 1290
imp 18000 89
imp 18001 89
imp 13954 18002
imp 18003 89
imp 18004 89
imp 13918 18005
imp 18006 89
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
imp 13916 18019
imp 18020 89
imp 17999 18021
imp 18022 89
imp 1196 18023
imp 1099 18024
imp 11198 18025
imp 13548 18026
imp 13524 18027
all 18028
all 18029
all 18030
all 18031
= 1133 1220
= 14017 584
imp 18034 89
all 18035
imp 18036 89
imp 18037 1202
= 1204 4123
imp 18039 89
all 18040
imp 18041 89
= 1209 4964
imp 14064 1293
imp 18044 89
imp 18045 89
imp 18043 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 18042 18060
imp 18061 89
imp 18038 18062
imp 18063 89
imp 1196 18064
imp 1099 18065
imp 1194 18066
imp 13614 18067
imp 18033 18068
all 18069
all 18070
all 18071
all 18072
all 18073
spec 1325 1038 3894
spec 18074 861 18075
spec 18032 992 18076
spec 17998 635 18077
spec 17958 8917 18078
spec 17893 1073 18079
spec 17841 17731 18080
= 17789 1
+ 861 274
s 18083
+ 1038 584
s 18085
= 18086 193
refl 18084
law 18088
subst 18087 18083 591 3894 18089
+ 274 584
+ 51 18091
+ 51 18092
= 1 18086
= 18086 1
+ 18092 51
+ 584 591
+ 51 18097
+ 18098 51
= 18099 1
+ 18091 51
+ 51 18101
+ 18097 51
+ 51 18103
= 18104 231
= 18103 1
+ 274 11555
+ 584 231
+ 51 1204
= 18108 18109
+ 591 8
+ 5 3153
= 18111 18112
all 18113
spec 34 274 3894
spec 18114 51 18115
spec 18110 584 18116
+ 274 2411
+ 584 3964
= 18119 1204
refl 18118
law 18121
subst 18120 2411 11555 11561 18122
+ 18097 1
+ 584 3153
= 18124 18125
+ 7149 1
= 18127 18111
all 18128
spec 23 274 3894
spec 18129 584 18130
spec 18126 51 18131
subst 18106 18118 18107 18123 18132
subst 18106 18107 18092 18117 18133
refl 18102
law 18135
subst 18105 18101 18092 18134 18136
+ 18098 1
+ 51 18124
= 18138 18139
spec 4350 18091 4351
spec 18140 51 18141
subst 18100 18102 18093 18137 18142
s 18092
= 1 18099
+ 18092 0
s 18146
+ 18098 0
s 18148
= 18149 193
add0 18092
law 18151
refl 18147
law 18153
subst 18150 18146 18092 18152 18154
addS 18092 0
law 18156
subst 18100 18147 18144 18155 18157
refl 18096
law 18159
subst 18145 18096 18144 18158 18160
= 18085 1
+ 11555 274
+ 11649 584
= 18164 1
+ 51 3225
+ 51 3136
= 18167 231
spec 11559 274 11560
refl 18166
law 18170
subst 18168 3225 18091 18169 18171
+ 11649 1
+ 51 3153
= 18173 18174
spec 4350 584 4351
spec 18175 274 18176
subst 18165 18166 18092 18172 18177
= 18085 7616
refl 18083
law 18180
subst 18179 861 11555 11577 18181
subst 18162 18163 18092 18178 18182
subst 18087 18083 18092 18183 18089
subst 18095 18144 18096 18161 18184
subst 18095 18096 18093 18143 18185
subst 18094 18084 18093 18186 18089
+ 11555 7614
+ 11649 11555
= 18189 1
+ 584 7614
+ 51 18191
+ 591 11555
+ 51 18193
= 18194 231
= 18193 1
+ 591 231
= 18197 18174
+ 762 8
+ 5 4109
= 18199 18200
all 18201
spec 34 584 3894
spec 18202 51 18203
spec 18198 274 18204
subst 18196 18166 18092 18172 18205
refl 18192
law 18207
subst 18195 18191 18092 18206 18208
spec 18175 7614 18176
subst 18190 18192 18093 18209 18210
+ 11555 635
+ 11649 861
= 18213 18173
refl 18212
law 18215
subst 18214 635 7614 7638 18216
+ 1 861
= 17789 18218
refl 17787
law 18220
subst 18219 861 11555 11577 18221
subst 18082 18212 18188 18217 18222
subst 18082 18188 18093 18211 18223
subst 18082 18093 18084 18187 18224
subst 18082 18084 1038 18090 18225
mp 17788 18081 18226
mp 13483 18227 14431
spec 12000 5 12001
mp 1920 18229 3894
mp 17786 18228 18230
* 1143 112
s 18232
+ 18233 1
= 18234 2023
imp 18235 89
all 18236
imp 18237 89
+ 2028 18232
= 17 18239
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 18238 18244
imp 18245 89
imp 18246 89
imp 2020 18247
imp 18248 89
imp 18249 89
imp 254 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 5186 18258
spec 984 274 3894
spec 18259 1 18260
mp 12941 18261 3894
mp 17760 18231 18262
* 8917 1073
* 18264 1786
= 18265 1
* 5 17731
* 18267 127
* 861 18268
* 1073 1
* 18270 112
* 635 18271
+ 18269 18272
* 17 1073
* 18274 274
* 1038 18275
* 13025 127
* 861 18277
+ 18276 18278
= 18279 1
+ 8907 9685
+ 10655 10039
= 18282 12062
= 1 762
= 1 18085
subst 18285 18083 591 3894 18181
refl 591
law 18287
subst 18284 591 18083 18286 18288
= 18282 1
+ 10668 8168
+ 17 18291
+ 17 18292
* 18084 17
* 18086 112
= 1 18295
= 18295 1
* 18093 17
+ 51 18098
* 18299 112
= 18300 1
* 18092 17
+ 8835 18302
* 18098 112
+ 10210 18304
= 18305 1
+ 17 18302
+ 112 18304
= 18308 113
= 18304 1
* 18091 17
+ 8835 18311
* 18097 112
+ 10210 18313
= 18314 1
+ 17 18311
+ 112 18313
= 18317 113
= 18313 1
+ 11020 7685
+ 13077 7649
= 18321 1
+ 10668 7685
+ 13052 7649
+ 13052 1
= 18324 18325
refl 18323
law 18327
subst 18326 7685 8168 8174 18328
= 18321 11740
refl 18320
law 18331
subst 18330 11020 10668 13083 18332
subst 18322 18323 18291 18329 18333
* 18097 1
+ 11690 8170
= 18335 18336
spec 13220 584 13221
spec 18337 17 18338
subst 18319 18320 18291 18334 18339
refl 18316
law 18341
subst 18318 18311 18291 18340 18342
+ 1 18313
= 18314 18344
refl 18312
law 18346
subst 18345 8835 17 11742 18347
subst 18315 18316 18292 18343 18348
* 18098 1
+ 55 18335
= 18350 18351
spec 8857 18091 8858
spec 18352 17 18353
subst 18310 18312 18292 18349 18354
refl 18307
law 18356
subst 18309 18302 18292 18355 18357
+ 1 18304
= 18305 18359
refl 18303
law 18361
subst 18360 8835 17 11742 18362
subst 18306 18307 18293 18358 18363
* 18299 1
+ 55 18350
= 18365 18366
spec 8857 18092 8858
spec 18367 17 18368
subst 18301 18303 18293 18364 18369
= 18295 2648
refl 18294
law 18372
subst 18371 18084 18093 18186 18373
subst 18297 18298 18293 18370 18374
subst 18296 18294 18293 18375 18373
+ 17 10668
+ 11676 18377
+ 112 13052
+ 11678 18379
= 18380 1
+ 8168 18377
+ 17 18382
+ 8264 18379
+ 112 18384
= 18385 113
= 18384 1
+ 8168 10668
+ 17 18388
+ 8264 13052
+ 112 18390
= 18391 113
+ 8264 1
+ 1 8264
= 18393 18394
spec 15 8168 3894
spec 18395 10668 18396
refl 18389
law 18398
subst 18392 18388 18291 18397 18399
+ 8264 113
+ 112 18393
= 18401 18402
* 127 762
+ 18404 8
+ 18404 1
+ 5 18406
= 18405 18407
all 18408
spec 34 8168 3894
spec 18409 17 18410
spec 18403 10668 18411
subst 18387 18389 18292 18400 18412
refl 18383
law 18414
subst 18386 18382 18292 18413 18415
+ 11678 1
= 18417 18402
+ 8561 1
= 18419 12145
all 18420
spec 23 17 3894
spec 18421 8168 18422
spec 18418 18377 18423
subst 18381 18383 18293 18416 18424
+ 11676 9685
+ 11678 10039
= 18427 18417
= 10039 1
* 7614 17
* 11555 112
= 18431 1
+ 8835 11020
+ 10210 13077
= 18434 1
+ 17 11020
+ 112 13077
= 18437 113
refl 18436
law 18439
subst 18438 11020 10668 13083 18440
+ 1 13077
= 18434 18442
refl 18433
law 18444
subst 18443 8835 17 11742 18445
subst 18435 18436 18377 18441 18446
* 11555 1
+ 55 11690
= 18448 18449
spec 8857 274 8858
spec 18450 17 18451
subst 18432 18433 18377 18447 18452
= 10039 2648
refl 9685
law 18455
subst 18454 635 7614 7638 18456
subst 18429 18430 18377 18453 18457
refl 18426
law 18459
subst 18428 9685 18377 18458 18460
+ 1 10039
= 18282 18462
refl 18281
law 18464
subst 18463 8907 11676 11757 18465
subst 18290 18426 18378 18461 18466
subst 18290 18378 18293 18425 18467
subst 18290 18293 18294 18376 18468
subst 18283 18083 591 18289 18469
* 1038 1
+ 18471 18278
= 18472 18282
= 1 18275
+ 584 635
= 18475 591
imp 6529 1202
imp 6101 17177
imp 18478 89
imp 18479 89
imp 6535 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 6534 18494
imp 18495 89
imp 18477 18496
imp 18497 89
+ 591 861
= 18499 762
* 70 274
= 18501 112
imp 17801 18502
imp 1896 18503
imp 14320 18504
imp 18500 18505
imp 17335 18506
+ 762 1038
= 18508 795
= 2299 127
imp 17854 18510
imp 2778 18511
imp 14513 18512
imp 18509 18513
imp 17360 18514
all 18515
+ 795 1003
= 18517 994
imp 17919 5231
imp 1284 18519
imp 1247 18520
imp 18518 18521
imp 17392 18522
all 18523
all 18524
imp 1099 1286
imp 3183 18526
imp 6101 18527
imp 6535 18528
imp 17424 18529
all 18530
all 18531
all 18532
imp 10761 1202
imp 10793 1290
imp 18535 89
imp 18536 89
imp 7471 18537
imp 18538 89
imp 18539 89
imp 10769 18540
imp 18541 89
imp 18542 89
all 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 10767 18554
imp 18555 89
imp 18534 18556
imp 18557 89
imp 4150 1543
imp 6210 18559
imp 6705 18560
imp 18558 18561
all 18562
all 18563
all 18564
all 18565
imp 10838 1202
imp 10880 1293
imp 18568 89
imp 18569 89
imp 10844 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 10843 18584
imp 18585 89
imp 18567 18586
imp 18587 89
= 1133 1219
imp 6316 1544
imp 18589 18590
imp 18588 18591
all 18592
all 18593
all 18594
all 18595
all 18596
spec 1553 591 3894
spec 18597 584 18598
spec 18566 127 18599
spec 18533 635 18600
spec 18525 17 18601
spec 18516 5 18602
spec 18507 17731 18603
mp 18498 18604 3894
= 18499 1
subst 18285 18083 18092 18183 18181
= 18499 3153
refl 18475
law 18609
subst 18608 635 7614 7638 18610
subst 18606 18191 18092 18206 18611
subst 18606 18092 18083 18607 18612
subst 18606 18083 591 3894 18613
mp 18476 18605 18614
mp 1896 18615 3894
mp 1920 18616 3894
mp 17760 18617 18262
refl 18268
law 18619
subst 18474 18268 17 18618 18620
* 861 1
+ 10655 18622
= 18623 18282
= 1 18277
= 18083 591
imp 11064 5228
imp 11106 5235
imp 18628 89
imp 18629 89
imp 6101 18630
imp 18631 89
imp 18632 89
imp 11071 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
imp 11069 18647
imp 18648 89
imp 18627 18649
imp 18650 89
imp 11156 1202
imp 11198 1290
imp 18653 89
imp 18654 89
imp 6210 18655
imp 18656 89
imp 18657 89
imp 11163 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 11161 18672
imp 18673 89
imp 18652 18674
imp 18675 89
= 18085 762
* 17802 127
= 18678 112
imp 5186 18679
imp 13483 18680
imp 14320 18681
imp 18677 18682
imp 18676 18683
imp 11260 13518
imp 11302 13554
imp 18686 89
imp 18687 89
imp 6316 18688
imp 18689 89
imp 18690 89
imp 11267 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 11265 18705
imp 18706 89
imp 18685 18707
imp 18708 89
+ 1003 591
= 18710 795
= 1639 127
imp 5213 18712
imp 2921 18713
imp 14513 18714
imp 18711 18715
imp 18709 18716
all 18717
imp 11366 13584
imp 11408 13620
imp 18720 89
imp 18721 89
imp 7075 18722
imp 18723 89
imp 18724 89
imp 11373 18725
imp 18726 89
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 11371 18739
imp 18740 89
imp 18719 18741
imp 18742 89
+ 1143 762
= 18744 994
imp 14400 2300
imp 12455 18746
imp 1247 18747
imp 18745 18748
imp 18743 18749
all 18750
all 18751
= 7244 1576
imp 18753 89
all 18754
imp 18755 89
imp 18756 13687
= 7039 1256
imp 18758 89
all 18759
imp 18760 89
= 13806 1211
imp 13866 13734
imp 18763 89
imp 18764 89
imp 7292 18765
imp 18766 89
imp 18767 89
imp 18762 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18761 18782
imp 18783 89
imp 18757 18784
imp 18785 89
imp 1099 5231
imp 11106 18787
imp 6101 18788
imp 11071 18789
imp 18786 18790
all 18791
all 18792
all 18793
= 7425 1257
imp 18795 89
all 18796
imp 18797 89
imp 18798 1202
= 7244 1219
imp 18800 89
all 18801
imp 18802 89
= 13917 3657
imp 7471 18002
imp 18805 89
imp 18806 89
imp 18804 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
imp 18803 18821
imp 18822 89
imp 18799 18823
imp 18824 89
imp 11198 1543
imp 6210 18826
imp 11163 18827
imp 18825 18828
all 18829
all 18830
all 18831
all 18832
spec 18597 861 18598
spec 18833 112 18834
spec 18794 274 18835
spec 18752 17 18836
spec 18718 1073 18837
spec 18684 1 18838
mp 18651 18839 3894
mp 18626 18840 3894
mp 1896 18841 3894
mp 17786 18842 18230
mp 12941 18843 3894
refl 18271
law 18845
subst 18625 18271 17 18844 18846
subst 18624 17 18271 18847 18465
subst 18473 17 18268 18621 18848
subst 18280 18281 8917 18470 18849
* 1 2711
* 5 869
* 1 18852
* 274 584
* 112 18854
* 5 18855
* 1 18856
* 5 13052
* 1 18858
* 1 10663
* 127 274
* 5 18861
* 1 18862
* 127 18854
* 5 18864
* 1 18865
* 5 9216
* 1 18867
+ 18866 18868
+ 18863 18869
+ 18860 18870
+ 18859 18871
+ 18857 18872
+ 18853 18873
+ 18851 18874
= 1 18279
+ 18857 18859
+ 18853 18877
+ 18851 18878
+ 18871 18879
* 17 18854
* 5 18881
* 584 591
* 274 18883
* 17 18884
* 5 18885
+ 18886 13033
+ 18882 18887
+ 13030 18888
* 17 9216
* 5 18890
* 127 18883
* 17 18892
* 5 18893
* 127 591
* 17 18895
* 5 18896
+ 18894 18897
+ 18891 18898
+ 10961 18899
+ 18889 18900
= 18901 1
+ 18859 18870
+ 18857 18903
+ 18853 18904
+ 18851 18905
+ 18860 18906
+ 18897 18888
+ 18894 18908
+ 18891 18909
+ 10961 18910
+ 13030 18911
= 18912 1
+ 18860 18905
+ 18851 18914
+ 13030 18910
+ 10961 18916
+ 10961 1
= 18917 18918
= 18916 1
+ 18860 18904
+ 18853 18921
+ 13030 18909
+ 18891 18923
+ 18891 1
= 18924 18925
= 18923 1
+ 18860 18903
+ 18857 18928
+ 13030 18908
+ 18894 18930
+ 18894 1
= 18931 18932
+ 18897 1
+ 13030 18934
+ 13030 1
+ 18897 18936
= 18935 18937
+ 13053 8
+ 5 13055
= 18939 18940
all 18941
spec 34 18860 3894
spec 18942 18859 18943
spec 18938 18870 18944
refl 18929
law 18946
subst 18933 18928 18872 18945 18947
+ 13030 18932
+ 18894 18936
= 18949 18950
spec 18942 18857 18943
spec 18951 18903 18952
subst 18927 18929 18873 18948 18953
refl 18922
law 18955
subst 18926 18921 18873 18954 18956
+ 13030 18925
+ 18891 18936
= 18958 18959
spec 18942 18853 18943
spec 18960 18904 18961
subst 18920 18922 18874 18957 18962
refl 18915
law 18964
subst 18919 18914 18874 18963 18965
+ 13030 18918
+ 10961 18936
= 18967 18968
spec 18942 18851 18943
spec 18969 18905 18970
subst 18913 18915 18875 18966 18971
+ 18870 18879
+ 18860 18973
+ 18888 18900
+ 13030 18975
= 18976 18936
= 18975 1
+ 18859 18869
+ 18857 18979
+ 18853 18980
+ 18851 18981
+ 18863 18982
+ 18897 18887
+ 18894 18984
+ 18891 18985
+ 10961 18986
+ 18882 18987
= 18988 1
+ 18863 18981
+ 18851 18990
+ 18882 18986
+ 10961 18992
= 18993 18918
= 18992 1
+ 18863 18980
+ 18853 18996
+ 18882 18985
+ 18891 18998
= 18999 18925
= 18998 1
+ 18863 18979
+ 18857 19002
+ 18882 18984
+ 18894 19004
= 19005 18932
+ 18882 18934
+ 18882 1
+ 18897 19008
= 19007 19009
* 112 18883
* 17 19011
+ 19012 8
+ 19012 1
+ 5 19014
= 19013 19015
all 19016
spec 34 18863 3894
spec 19017 18859 19018
spec 19010 18869 19019
refl 19003
law 19021
subst 19006 19002 18903 19020 19022
+ 18882 18932
+ 18894 19008
= 19024 19025
spec 19017 18857 19018
spec 19026 18979 19027
subst 19001 19003 18904 19023 19028
refl 18997
law 19030
subst 19000 18996 18904 19029 19031
+ 18882 18925
+ 18891 19008
= 19033 19034
spec 19017 18853 19018
spec 19035 18980 19036
subst 18995 18997 18905 19032 19037
refl 18991
law 19039
subst 18994 18990 18905 19038 19040
+ 18882 18918
+ 10961 19008
= 19042 19043
spec 19017 18851 19018
spec 19044 18981 19045
subst 18989 18991 18906 19041 19046
+ 18869 18879
+ 18863 19048
+ 18887 18900
+ 18882 19050
= 19051 19008
= 19050 1
+ 18859 18868
+ 18857 19054
+ 18853 19055
+ 18851 19056
+ 18866 19057
+ 18897 13033
+ 18894 19059
+ 18891 19060
+ 10961 19061
+ 18886 19062
= 19063 1
+ 18866 19056
+ 18851 19065
+ 18886 19061
+ 10961 19067
= 19068 18918
= 19067 1
+ 18866 19055
+ 18853 19071
+ 18886 19060
+ 18891 19073
= 19074 18925
= 19073 1
+ 18866 19054
+ 18857 19077
+ 18886 19059
+ 18894 19079
= 19080 18932
+ 18886 18934
+ 18886 1
+ 18897 19083
= 19082 19084
* 591 762
* 584 19086
* 112 19087
* 17 19088
+ 19089 8
+ 19089 1
+ 5 19091
= 19090 19092
all 19093
spec 34 18866 3894
spec 19094 18859 19095
spec 19085 18868 19096
refl 19078
law 19098
subst 19081 19077 18979 19097 19099
+ 18886 18932
+ 18894 19083
= 19101 19102
spec 19094 18857 19095
spec 19103 19054 19104
subst 19076 19078 18980 19100 19105
refl 19072
law 19107
subst 19075 19071 18980 19106 19108
+ 18886 18925
+ 18891 19083
= 19110 19111
spec 19094 18853 19095
spec 19112 19055 19113
subst 19070 19072 18981 19109 19114
refl 19066
law 19116
subst 19069 19065 18981 19115 19117
+ 18886 18918
+ 10961 19083
= 19119 19120
spec 19094 18851 19095
spec 19121 19056 19122
subst 19064 19066 18982 19118 19123
+ 18868 18879
+ 18866 19125
+ 13033 18900
+ 18886 19127
= 19128 19083
= 19127 1
+ 18868 18878
+ 18851 19131
+ 13033 18899
+ 10961 19133
= 19134 18918
= 19133 1
+ 18868 18877
+ 18853 19137
+ 13033 18898
+ 18891 19139
= 19140 18925
= 19139 1
+ 18868 18859
+ 18857 19143
+ 13033 18897
+ 18894 19145
= 19146 18932
+ 13033 1
+ 1 13033
= 19148 19149
spec 15 18868 3894
spec 19150 18859 19151
refl 19144
law 19153
subst 19147 19143 19054 19152 19154
+ 13033 18932
+ 18894 19148
= 19156 19157
* 112 13040
* 17 19159
+ 19160 8
+ 19160 1
+ 5 19162
= 19161 19163
all 19164
spec 34 18868 3894
spec 19165 18857 19166
spec 19158 18859 19167
subst 19142 19144 19055 19155 19168
refl 19138
law 19170
subst 19141 19137 19055 19169 19171
+ 13033 18925
+ 18891 19148
= 19173 19174
spec 19165 18853 19166
spec 19175 18877 19176
subst 19136 19138 19056 19172 19177
refl 19132
law 19179
subst 19135 19131 19056 19178 19180
+ 13033 18918
+ 10961 19148
= 19182 19183
spec 19165 18851 19166
spec 19184 18878 19185
subst 19130 19132 19057 19181 19186
refl 19126
law 19188
subst 19129 19125 19057 19187 19189
+ 18887 1
+ 18886 19148
= 19191 19192
+ 19089 5
+ 19194 1
= 19195 19090
all 19196
spec 23 18866 3894
spec 19197 18868 19198
spec 19193 18879 19199
subst 19053 19126 19058 19190 19200
subst 19053 19058 18982 19124 19201
refl 19049
law 19203
subst 19052 19048 18982 19202 19204
+ 18888 1
+ 18882 19191
= 19206 19207
+ 19012 5
+ 19209 1
= 19210 19013
all 19211
spec 23 18863 3894
spec 19212 18869 19213
spec 19208 18879 19214
subst 18978 19049 18983 19205 19215
subst 18978 18983 18906 19047 19216
refl 18974
law 19218
subst 18977 18973 18906 19217 19219
+ 18889 1
+ 13030 19206
= 19221 19222
+ 13053 5
+ 19224 1
= 19225 18939
all 19226
spec 23 18860 3894
spec 19227 18870 19228
spec 19223 18879 19229
subst 18902 18974 18907 19220 19230
subst 18902 18907 18875 18972 19231
+ 18871 18272
+ 18889 18278
= 19234 19221
= 18278 1
+ 18851 18859
* 7614 19237
+ 10961 18897
* 11555 19239
= 19240 1
+ 18853 18857
+ 19237 19242
+ 18891 18894
+ 19239 19244
= 19245 1
+ 18859 19242
+ 18851 19247
+ 18897 19244
+ 10961 19249
= 19250 18918
= 19249 1
+ 18859 18857
+ 18853 19253
+ 18897 18894
+ 18891 19255
= 19256 18925
+ 1 18897
= 18934 19258
spec 15 18859 3894
spec 19259 18857 19260
refl 19254
law 19262
subst 19257 19253 18877 19261 19263
+ 18897 18925
+ 18891 18934
= 19265 19266
* 274 762
* 112 19268
* 17 19269
+ 19270 8
+ 19270 1
+ 5 19272
= 19271 19273
all 19274
spec 34 18859 3894
spec 19275 18853 19276
spec 19267 18857 19277
subst 19252 19254 18878 19264 19278
refl 19248
law 19280
subst 19251 19247 18878 19279 19281
+ 19239 1
+ 10961 18934
= 19283 19284
* 17 869
+ 19286 5
+ 19287 1
+ 19286 8
= 19288 19289
all 19290
spec 23 18851 3894
spec 19291 18859 19292
spec 19285 19242 19293
subst 19246 19248 18879 19282 19294
* 51 19237
* 274 19237
+ 19296 19297
* 51 19239
* 584 19239
+ 19299 19300
= 19301 1
+ 19237 19297
+ 19239 19300
= 19304 19283
= 19300 1
* 274 18851
* 274 18859
+ 19307 19308
* 584 10961
* 584 18897
+ 19310 19311
= 19312 1
+ 18853 19308
+ 18891 19311
= 19315 18925
= 19311 1
* 274 18858
* 1 19318
* 584 18896
* 5 19320
= 19321 59
= 19320 1
* 274 13052
* 5 19324
* 584 18895
* 17 19326
= 19327 70
= 19326 1
* 869 584
* 9216 1
* 127 11690
= 19331 19332
* 8909 1
* 274 59
= 19334 19335
all 19336
spec 86 112 3894
spec 19337 274 19338
spec 19333 584 19339
* 8616 584
* 8635 591
= 19342 8171
spec 13081 112 13082
refl 19341
law 19345
subst 19343 8616 869 19344 19346
= 1 19342
* 8635 1
* 584 5225
= 19349 19350
spec 13094 112 13095
spec 19351 584 19352
subst 19348 19341 19324 19353 19346
subst 19329 19341 19330 19347 19354
subst 19329 19330 18855 19340 19355
refl 19325
law 19357
subst 19328 19324 18855 19356 19358
* 275 13052
spec 13105 13052 13106
* 8909 13052
* 7685 18895
* 1 18895
= 19363 19364
refl 19362
law 19366
subst 19365 8909 275 13112 19367
= 1 19363
spec 13119 13052 13120
subst 19369 19362 19318 19370 19367
subst 19323 19362 19360 19368 19371
subst 19323 19360 19325 19361 19372
subst 19323 19325 18856 19359 19373
refl 19319
law 19375
subst 19322 19318 18856 19374 19376
* 8449 18858
* 2570 1
* 5 11690
= 19379 19380
spec 85 274 11611
spec 19381 18858 19382
* 10667 18858
* 11031 18896
* 1 18896
= 19385 19386
spec 13081 1 13082
refl 19384
law 19389
subst 19387 10667 8449 19388 19390
= 1 19385
spec 13094 1 13095
spec 11034 18858 19393
subst 19392 19384 19308 19394 19390
subst 19317 19384 19378 19391 19395
subst 19317 19378 19319 19383 19396
subst 19317 19319 18857 19377 19397
refl 19314
law 19399
subst 19316 19308 18857 19398 19400
+ 1 19311
= 19312 19402
= 19310 1
* 274 2711
* 1 19405
* 584 7699
* 5 19407
= 19408 59
= 19407 1
* 5 8616
* 17 8635
= 19412 70
refl 19411
law 19414
subst 19413 8616 869 19344 19415
* 275 112
spec 13105 112 13106
* 8909 112
* 7685 127
= 19420 8412
refl 19419
law 19422
subst 19421 8909 275 13112 19423
= 1 19420
spec 13119 112 13120
subst 19425 19419 19405 19426 19423
subst 19410 19419 19417 19424 19427
subst 19410 19417 19411 19418 19428
subst 19410 19411 18852 19416 19429
refl 19406
law 19431
subst 19409 19405 18852 19430 19432
* 8449 2711
spec 19381 2711 19382
* 10667 2711
* 11031 7699
* 1 7699
= 19437 19438
refl 19436
law 19440
subst 19439 10667 8449 19388 19441
= 1 19437
spec 11034 2711 19393
subst 19443 19436 19307 19444 19441
subst 19404 19436 19434 19442 19445
subst 19404 19434 19406 19435 19446
subst 19404 19406 18853 19433 19447
refl 19309
law 19449
subst 19403 19307 18853 19448 19450
subst 19313 19314 19242 19401 19451
* 584 18918
+ 19310 11690
= 19453 19454
spec 13254 18851 13255
spec 19455 18859 19456
subst 19306 19309 19242 19452 19457
refl 19303
law 19459
subst 19305 19297 19242 19458 19460
+ 1 19300
= 19301 19462
= 19299 1
* 51 18851
* 51 18859
+ 19465 19466
* 51 10961
* 51 18897
+ 19468 19469
= 19470 1
+ 18851 19466
+ 10961 19469
= 19473 18918
spec 56 18859 3894
refl 19472
law 19476
subst 19474 19466 18859 19475 19477
+ 1 19469
= 19470 19479
spec 56 18851 3894
refl 19467
law 19482
subst 19480 19465 18851 19481 19483
subst 19471 19472 19237 19478 19484
* 51 18918
+ 19468 55
= 19486 19487
* 51 8
+ 240 55
= 19489 19490
all 19491
spec 74 51 3894
spec 19492 18851 19493
spec 19488 18859 19494
subst 19464 19467 19237 19485 19495
refl 19298
law 19497
subst 19463 19296 19237 19496 19498
subst 19302 19303 19243 19461 19499
spec 18450 19237 18451
subst 19241 19298 19243 19500 19501
subst 19241 19243 18879 19295 19502
* 7614 18271
* 11555 18277
= 19505 18448
= 18277 1
* 1 2570
+ 64 19508
* 19509 112
* 13292 127
= 19511 1
* 64 112
* 19508 112
+ 19513 19514
* 13059 127
+ 10964 19516
= 19517 1
+ 18851 19514
+ 10961 19516
= 19520 18918
= 19516 1
* 2570 112
* 1 19523
* 13058 127
* 5 19525
= 19526 59
= 19525 1
* 5 13077
* 591 127
* 17 19530
= 19531 70
spec 8172 112 8173
refl 19529
law 19534
subst 19532 13077 13052 19533 19535
spec 15025 112 15026
subst 19528 19529 18858 19536 19537
refl 19524
law 19539
subst 19527 19523 18858 19538 19540
* 13059 1
* 5 15023
= 19542 19543
spec 85 2570 11611
spec 19544 112 19545
subst 19522 19524 18859 19541 19546
refl 19519
law 19548
subst 19521 19514 18859 19547 19549
+ 1 19516
= 19517 19551
* 6647 1
* 5 70
= 19553 19554
spec 85 5 11611
spec 19555 112 19556
refl 19515
law 19558
subst 19552 19513 18851 19557 19559
subst 19518 19519 19237 19550 19560
* 13292 1
+ 19553 19542
= 19562 19563
+ 6658 5
* 19565 1
+ 10965 59
= 19566 19567
all 19568
spec 80 64 3894
spec 19569 19508 19570
spec 19564 112 19571
subst 19512 19515 19237 19561 19572
= 18277 8412
= 13025 1
+ 5 2570
* 19576 1
= 13363 1
+ 59 19379
= 13368 1
+ 64 19379
= 13372 7716
= 13367 1
* 5 9494
= 13376 1
* 64 584
spec 19555 584 19556
= 13381 8171
= 70 7712
spec 66 5 3894
spec 19589 1 19590
refl 2299
law 19592
subst 19588 59 64 19591 19593
= 1 13381
spec 10971 1 10972
spec 84 584 19596
subst 19595 2299 19584 19597 19593
subst 19585 2299 19586 19594 19598
subst 19585 19586 19508 19587 19599
= 13392 70
refl 19380
law 19602
subst 19601 11690 9494 11695 19603
spec 15025 1 15026
subst 19583 19380 19584 19604 19605
subst 19583 19584 19508 19600 19606
refl 19581
law 19608
subst 19582 19379 19508 19607 19609
+ 1 13367
= 13368 19611
refl 19579
law 19613
subst 19612 59 64 19591 19614
subst 19580 19581 19509 19610 19615
* 13362 1
+ 70 15023
= 19617 19618
spec 12783 2570 12784
spec 19619 1 19620
subst 19578 19579 19509 19616 19621
= 13025 64
= 8917 1
* 11555 5
= 13418 1
+ 240 11031
= 13421 1
+ 5 11031
= 13424 25
refl 19629
law 19631
subst 19630 11031 2570 15032 19632
+ 1 13132
= 13421 19634
refl 19627
law 19636
subst 19635 240 5 8846 19637
subst 19628 19629 19576 19633 19638
spec 11749 5 11750
subst 19626 19627 19576 19639 19640
= 8917 7712
refl 1073
law 19643
subst 19642 861 11555 11577 19644
subst 19624 19625 19576 19641 19645
refl 18270
law 19647
subst 19623 1073 19576 19646 19648
subst 19575 19577 19509 19622 19649
subst 19574 18270 19509 19650 18846
subst 19507 19510 19237 19573 19651
refl 19504
law 19653
subst 19506 18271 19237 19652 19654
* 1 18277
= 18278 19656
refl 18272
law 19658
subst 19657 635 7614 7638 19659
subst 19236 19504 19238 19655 19660
subst 19236 19238 18879 19503 19661
refl 19233
law 19663
subst 19235 18272 18879 19662 19664
+ 1 18278
= 18279 19666
= 18276 1
+ 18860 18863
* 11555 19669
+ 13030 18882
* 11649 19671
= 19672 1
+ 19669 18869
+ 19671 1
+ 13030 19008
= 19675 19676
spec 19227 18863 19228
spec 19677 18869 19678
* 51 19669
* 584 19669
+ 19680 19681
* 51 19671
* 591 19671
+ 19683 19684
= 19685 1
+ 19669 19681
+ 19671 19684
= 19688 19675
= 19684 1
+ 18868 18866
spec 19150 18866 19151
* 584 18860
* 584 18863
+ 19693 19694
* 591 13030
* 591 18882
+ 19696 19697
= 19698 1
+ 18868 19694
+ 13033 19697
= 19701 19148
= 19697 1
* 584 18862
* 1 19704
* 591 18881
* 5 19706
= 19707 59
= 19706 1
* 584 18861
* 5 19710
* 591 18854
* 17 19712
= 19713 70
= 19712 1
* 584 274
* 127 19716
* 591 584
* 274 19718
= 19719 10667
spec 8172 274 8173
refl 19717
law 19722
subst 19720 19716 18854 19721 19723
* 9216 274
* 13031 1
* 274 8170
= 19726 19727
spec 11035 584 11036
spec 19728 274 19729
* 8635 274
* 8799 584
= 19732 9494
spec 8172 127 8173
refl 19731
law 19735
subst 19733 8635 9216 19734 19736
= 1 19732
* 8799 1
* 591 10667
= 19739 19740
spec 15012 127 15013
spec 19741 274 19742
subst 19738 19731 19710 19743 19736
subst 19715 19731 19725 19737 19744
subst 19715 19725 19717 19730 19745
subst 19715 19717 18864 19724 19746
refl 19711
law 19748
subst 19714 19710 18864 19747 19749
* 2570 18861
spec 15025 18861 15026
* 11031 18861
* 13132 18854
* 1 18854
= 19754 19755
refl 19753
law 19757
subst 19756 11031 2570 15032 19758
= 1 19754
spec 15039 18861 15040
subst 19760 19753 19704 19761 19758
subst 19709 19753 19751 19759 19762
subst 19709 19751 19711 19752 19763
subst 19709 19711 18865 19750 19764
refl 19705
law 19766
subst 19708 19704 18865 19765 19767
* 9494 18862
* 830 1
* 5 8170
= 19770 19771
spec 85 584 11611
spec 19772 18862 19773
* 11690 18862
* 11692 18881
* 1 18881
= 19776 19777
refl 19775
law 19779
subst 19778 11690 9494 11695 19780
= 1 19776
spec 15012 1 15013
spec 13093 18862 19783
subst 19782 19775 19694 19784 19780
subst 19703 19775 19769 19781 19785
subst 19703 19769 19705 19774 19786
subst 19703 19705 18866 19768 19787
refl 19700
law 19789
subst 19702 19694 18866 19788 19790
+ 1 19697
= 19698 19792
= 19696 1
* 584 10663
* 1 19795
* 591 10668
* 5 19797
= 19798 59
= 19797 1
* 5 8635
= 13314 70
refl 19801
law 19803
subst 19802 8635 9216 19734 19804
* 2570 127
spec 15025 127 15026
* 11031 127
* 13132 274
= 19809 8449
refl 19808
law 19811
subst 19810 11031 2570 15032 19812
= 1 19809
spec 15039 127 15040
subst 19814 19808 19795 19815 19812
subst 19800 19808 19806 19813 19816
subst 19800 19806 19801 19807 19817
subst 19800 19801 18867 19805 19818
refl 19796
law 19820
subst 19799 19795 18867 19819 19821
* 9494 10663
spec 19772 10663 19773
* 11690 10663
* 11692 10668
* 1 10668
= 19826 19827
refl 19825
law 19829
subst 19828 11690 9494 11695 19830
= 1 19826
spec 13093 10663 19783
subst 19832 19825 19693 19833 19830
subst 19794 19825 19823 19831 19834
subst 19794 19823 19796 19824 19835
subst 19794 19796 18868 19822 19836
refl 19695
law 19838
subst 19793 19693 18868 19837 19839
subst 19699 19700 19691 19791 19840
* 591 18936
+ 19696 8170
= 19842 19843
* 762 8
+ 7931 13137
= 19845 19846
all 19847
spec 74 584 3894
spec 19848 18860 19849
spec 19844 18863 19850
subst 19690 19695 19691 19841 19851
subst 19690 19691 18869 19692 19852
refl 19687
law 19854
subst 19689 19681 18869 19853 19855
+ 1 19684
= 19685 19857
= 19683 1
* 51 18860
* 51 18863
+ 19860 19861
* 51 13030
* 51 18882
+ 19863 19864
= 19865 1
+ 18860 19861
+ 13030 19864
= 19868 18936
spec 56 18863 3894
refl 19867
law 19871
subst 19869 19861 18863 19870 19872
+ 1 19864
= 19865 19874
spec 56 18860 3894
refl 19862
law 19877
subst 19875 19860 18860 19876 19878
subst 19866 19867 19669 19873 19879
* 51 18936
+ 19863 55
= 19881 19882
spec 19492 18860 19493
spec 19883 18863 19884
subst 19859 19862 19669 19880 19885
refl 19682
law 19887
subst 19858 19680 19669 19886 19888
subst 19686 19687 19674 19856 19889
spec 11749 19669 11750
subst 19673 19682 19674 19890 19891
subst 19673 19674 18871 19679 19892
* 11555 18268
* 11649 18275
= 19895 11747
= 18275 1
* 1 275
+ 64 19898
* 19899 127
+ 6647 14812
* 19901 274
= 19902 1
* 64 127
* 19898 127
+ 19904 19905
* 14812 274
+ 13297 19907
= 19908 1
+ 18860 19905
+ 13030 19907
= 19911 18936
= 19907 1
* 275 127
* 1 19914
* 8168 274
* 5 19916
= 19917 59
= 19916 1
* 5 10665
* 17 19716
= 19921 70
spec 13081 127 13082
refl 19920
law 19924
subst 19922 10665 18861 19923 19925
spec 13105 127 13106
subst 19919 19920 18862 19926 19927
refl 19915
law 19929
subst 19918 19914 18862 19928 19930
* 14812 1
* 5 11681
= 19932 19933
spec 85 275 11611
spec 19934 127 19935
subst 19913 19915 18863 19931 19936
refl 19910
law 19938
subst 19912 19905 18863 19937 19939
+ 1 19907
= 19908 19941
spec 19555 127 19556
refl 19906
law 19944
subst 19942 19904 18860 19943 19945
subst 19909 19910 19669 19940 19946
* 19901 1
+ 19553 19932
= 19948 19949
spec 19569 19898 19570
spec 19950 127 19951
subst 19903 19906 19669 19947 19952
= 18275 8449
= 18274 1
+ 1 8449
* 5 19956
* 17 19576
= 19958 1
* 5 8449
+ 59 19960
* 17 2570
+ 69 19962
= 19963 1
+ 64 19960
+ 6647 19962
= 19966 7716
= 19962 1
* 64 274
spec 19555 274 19556
= 13016 9494
refl 1639
law 19972
subst 19971 59 64 19591 19973
= 1 13016
spec 84 274 19596
subst 19975 1639 19960 19976 19973
subst 19968 1639 19969 19974 19977
subst 19968 19969 19898 19970 19978
refl 19965
law 19980
subst 19967 19960 19898 19979 19981
+ 1 19962
= 19963 19983
refl 19961
law 19985
subst 19984 59 64 19591 19986
subst 19964 19965 19899 19982 19987
spec 12768 1 12769
spec 72 8449 19989
subst 19959 19961 19899 19988 19990
= 18274 70
= 1073 1
* 7614 1
= 19625 1
+ 55 10667
= 19627 1
+ 1 10667
= 19629 8
refl 19998
law 20000
subst 19999 10667 8449 19388 20001
+ 1 11031
= 19627 20003
spec 56 1 3894
refl 19996
law 20006
subst 20004 55 1 20005 20007
subst 19997 19998 19956 20002 20008
spec 18450 1 18451
subst 19995 19996 19956 20009 20010
= 1073 64
refl 17731
law 20013
subst 20012 635 7614 7638 20014
subst 19993 19994 19956 20011 20015
refl 18267
law 20017
subst 19992 17731 19956 20016 20018
subst 19955 19957 19899 19991 20019
subst 19954 18267 19899 20020 18620
subst 19897 19900 19669 19953 20021
refl 19894
law 20023
subst 19896 18268 19669 20022 20024
* 1 18275
= 18276 20026
refl 18269
law 20028
subst 20027 861 11555 11577 20029
subst 19668 19894 19670 20025 20030
subst 19668 19670 18871 19893 20031
refl 18273
law 20033
subst 19667 18269 18871 20032 20034
subst 18280 19233 18880 19665 20035
subst 18280 18880 18875 19232 20036
subst 18876 18273 18875 20037 20034
* 5 18854
* 1 20039
+ 20040 19508
+ 19898 20041
+ 64 20042
+ 112 127
* 20043 20044
* 17 18883
* 5 20046
+ 20047 13059
+ 14812 20048
+ 6647 20049
+ 127 274
* 20050 20051
= 20052 1
+ 18851 18860
+ 20054 18905
+ 10961 13030
+ 20056 18910
= 20057 1
+ 20056 1
= 20059 18968
spec 19291 18860 19292
spec 20060 18905 20061
subst 20058 18915 18875 18966 20062
* 64 20044
* 20042 20044
+ 20064 20065
* 6647 20051
* 20049 20051
+ 20067 20068
= 20069 1
+ 20054 20065
+ 20056 20068
= 20072 20059
= 20068 1
+ 18853 18863
+ 20075 18980
+ 18891 18882
+ 20077 18985
= 20078 1
+ 20077 1
= 20080 19034
* 112 13031
* 17 20082
+ 20083 5
+ 20084 1
+ 20083 8
= 20085 20086
all 20087
spec 23 18853 3894
spec 20088 18863 20089
spec 20081 18980 20090
subst 20079 18997 18905 19032 20091
* 19898 20044
* 20041 20044
+ 20093 20094
* 14812 20051
* 20048 20051
+ 20096 20097
= 20098 1
+ 20075 20094
+ 20077 20097
= 20101 20080
= 20097 1
+ 18857 18866
+ 20104 19054
+ 18894 18886
+ 20106 19059
= 20107 1
+ 20106 1
= 20109 19102
* 274 19086
* 112 20111
* 17 20112
+ 20113 5
+ 20114 1
+ 20113 8
= 20115 20116
all 20117
spec 23 18857 3894
spec 20118 18866 20119
spec 20110 19054 20120
subst 20108 19078 18980 19100 20121
* 20040 20044
* 19508 20044
+ 20123 20124
* 20047 20051
* 13059 20051
+ 20126 20127
= 20128 1
+ 20104 20124
+ 20106 20127
= 20131 20109
= 20127 1
* 19508 127
+ 19514 20134
+ 19516 13298
= 20136 1
+ 18859 20134
+ 18897 13298
= 20139 18934
= 13298 1
* 1 19806
= 13309 59
= 13308 1
subst 20144 19801 18867 19805 19807
refl 20142
law 20146
subst 20143 19806 18867 20145 20147
spec 19544 127 19545
subst 20141 20142 18868 20148 20149
refl 20138
law 20151
subst 20140 20134 18868 20150 20152
+ 1 13298
= 20136 20154
refl 20135
law 20156
subst 20155 19514 18859 19547 20157
subst 20137 20138 19054 20153 20158
* 13059 128
+ 19516 19542
= 20160 20161
* 13061 8
* 13061 5
+ 20164 13331
= 20163 20165
all 20166
spec 74 19508 3894
spec 20167 112 20168
spec 20162 127 20169
subst 20133 20135 19054 20159 20170
refl 20130
law 20172
subst 20132 20124 19054 20171 20173
+ 1 20127
= 20128 20175
= 20126 1
* 20040 112
* 20040 127
+ 20178 20179
* 20047 127
* 20047 274
+ 20181 20182
= 20183 1
+ 18857 20179
+ 18894 20182
= 20186 18932
= 20182 1
* 20039 127
* 1 20189
* 20046 274
* 5 20191
= 20192 59
= 20191 1
* 18854 127
* 5 20195
* 18883 274
* 17 20197
= 20198 70
= 20197 1
* 274 9216
* 584 13031
= 20202 1
* 18861 584
* 18854 1
* 274 11690
= 20205 20206
spec 11035 274 11036
spec 20207 584 20208
* 10665 584
* 19716 591
= 20211 8171
refl 20210
law 20213
subst 20212 10665 18861 19923 20214
= 1 20211
* 19716 1
* 584 10667
= 20217 20218
spec 13094 127 13095
spec 20219 584 20220
subst 20216 20210 20201 20221 20214
subst 20203 20210 20204 20215 20222
subst 20203 20204 18864 20209 20223
* 274 8635
* 584 8799
= 20226 11690
refl 20225
law 20228
subst 20227 8635 9216 19734 20229
* 18883 1
* 584 8170
= 20231 20232
spec 13094 584 13095
spec 20233 127 20234
subst 20200 20225 20201 20230 20235
subst 20200 20201 18864 20224 20236
refl 20196
law 20238
subst 20199 20195 18864 20237 20239
* 20046 1
* 17 20231
= 20241 20242
spec 10971 18854 10972
spec 20243 127 20244
subst 20194 20196 18865 20240 20245
refl 20190
law 20247
subst 20193 20189 18865 20246 20248
* 20047 1
* 5 20241
= 20250 20251
spec 85 20039 11611
spec 20252 127 20253
subst 20188 20190 18866 20249 20254
refl 20185
law 20256
subst 20187 20179 18866 20255 20257
+ 1 20182
= 20183 20259
= 20181 1
* 20039 112
* 1 20262
* 20046 127
* 5 20264
= 20265 59
= 20264 1
* 18854 112
* 5 20268
* 18883 127
* 17 20270
= 20271 70
= 20270 1
* 274 13077
* 584 19530
= 20275 11690
refl 20274
law 20277
subst 20276 13077 13052 19533 20278
spec 20233 112 20234
subst 20273 20274 19324 20279 20280
subst 20273 19324 18855 19356 20281
refl 20269
law 20283
subst 20272 20268 18855 20282 20284
spec 20243 112 20244
subst 20267 20269 18856 20285 20286
refl 20263
law 20288
subst 20266 20262 18856 20287 20289
spec 20252 112 20253
subst 20261 20263 18857 20290 20291
refl 20180
law 20293
subst 20260 20178 18857 20292 20294
subst 20184 20185 20104 20258 20295
* 20047 128
+ 20181 20250
= 20297 20298
* 112 19086
* 17 20300
* 20301 8
* 20301 5
* 20301 1
+ 20303 20304
= 20302 20305
all 20306
spec 74 20040 3894
spec 20307 112 20308
spec 20299 127 20309
subst 20177 20180 20104 20296 20310
refl 20125
law 20312
subst 20176 20123 20104 20311 20313
subst 20129 20130 20105 20174 20314
* 20048 1
+ 20250 19542
= 20316 20317
+ 20301 5
* 20319 1
+ 20304 59
= 20320 20321
all 20322
spec 80 20040 3894
spec 20323 19508 20324
spec 20318 20044 20325
subst 20103 20125 20105 20315 20326
subst 20103 20105 18980 20122 20327
refl 20100
law 20329
subst 20102 20094 18980 20328 20330
+ 1 20097
= 20098 20332
= 20096 1
* 19898 112
+ 20335 19905
* 14812 127
+ 20337 19907
= 20338 1
+ 18853 19905
+ 18891 19907
= 20341 18925
refl 20340
law 20343
subst 20342 19905 18863 19937 20344
= 20338 19941
= 20337 1
* 1 19417
* 8168 127
* 5 20349
= 20350 59
= 20349 1
subst 20352 19411 18852 19416 19418
refl 20348
law 20354
subst 20351 19417 18852 20353 20355
spec 19934 112 19935
subst 20347 20348 18853 20356 20357
refl 20336
law 20359
subst 20346 20335 18853 20358 20360
subst 20339 20340 20075 20345 20361
* 14812 128
+ 20337 19932
= 20363 20364
* 14819 8
* 14819 5
* 14819 1
+ 20367 20368
= 20366 20369
all 20370
spec 74 19898 3894
spec 20371 112 20372
spec 20365 127 20373
subst 20334 20336 20075 20362 20374
refl 20095
law 20376
subst 20333 20093 20075 20375 20377
subst 20099 20100 20076 20331 20378
* 20049 1
+ 19932 20316
= 20380 20381
+ 14819 5
* 20383 1
+ 20368 59
= 20384 20385
all 20386
spec 80 19898 3894
spec 20387 20041 20388
spec 20382 20044 20389
subst 20074 20095 20076 20379 20390
subst 20074 20076 18905 20092 20391
refl 20071
law 20393
subst 20073 20065 18905 20392 20394
+ 1 20068
= 20069 20396
= 20067 1
+ 19513 19904
+ 10964 13297
= 20400 1
+ 18851 19904
+ 10961 13297
= 20403 18918
refl 20402
law 20405
subst 20404 19904 18860 19943 20406
+ 1 13297
= 20400 20408
refl 20399
law 20410
subst 20409 19513 18851 19557 20411
subst 20401 20402 20054 20407 20412
* 6647 128
+ 10964 19553
= 20414 20415
* 6658 8
* 6658 5
+ 20418 10965
= 20417 20419
all 20420
spec 74 64 3894
spec 20421 112 20422
spec 20416 127 20423
subst 20398 20399 20054 20413 20424
refl 20066
law 20426
subst 20397 20064 20054 20425 20427
subst 20070 20071 20055 20395 20428
* 20050 1
+ 19553 20380
= 20430 20431
spec 19569 20042 19570
spec 20432 20044 20433
subst 20053 20066 20055 20429 20434
subst 20053 20055 18875 20063 20435
* 20043 992
* 20050 1786
= 20438 20430
= 2355 14288
spec 15 127 3894
spec 20440 112 20441
refl 20437
law 20443
subst 20439 992 20044 20442 20444
* 1 1786
= 18265 20446
= 18264 1
* 19576 19956
* 13362 19576
= 20450 1
+ 19899 20041
+ 19901 1
+ 14812 1
+ 6647 20454
= 20453 20455
+ 19565 1
+ 6658 8
= 20457 20458
all 20459
spec 23 64 3894
spec 20460 19898 20461
spec 20456 20041 20462
* 2570 19956
+ 19957 20464
* 13058 19576
+ 19958 20466
= 20467 1
+ 19899 20464
+ 19901 20466
= 20470 20453
= 20466 1
+ 19508 20040
+ 13059 1
+ 1 13059
= 20474 20475
spec 15 19508 3894
spec 20476 20040 20477
* 2570 8449
+ 19379 20479
* 13058 2570
+ 13367 20481
= 20482 1
+ 19508 20479
+ 13059 20481
= 20485 20474
= 20481 1
* 5 19755
* 5 18883
* 17 20489
= 20490 1
* 64 18854
spec 19555 18854 19556
* 59 18854
* 69 18883
* 1 18883
= 20495 20496
refl 20494
law 20498
subst 20497 59 64 19591 20499
= 1 20495
spec 84 18854 19596
subst 20501 20494 20488 20502 20499
subst 20491 20494 20492 20500 20503
subst 20491 20492 20040 20493 20504
* 584 8449
* 5 20506
* 591 2570
* 17 20508
= 20509 70
= 20508 1
* 1 19716
* 5 19718
= 20513 59
refl 20512
law 20515
subst 20514 19716 18854 19721 20516
* 9494 274
spec 19772 274 19773
* 11690 274
* 11692 584
= 20521 9494
refl 20520
law 20523
subst 20522 11690 9494 11695 20524
= 1 20521
spec 13093 274 19783
subst 20526 20520 20506 20527 20524
subst 20511 20520 20518 20525 20528
subst 20511 20518 20512 20519 20529
subst 20511 20512 19755 20517 20530
refl 20507
law 20532
subst 20510 20506 19755 20531 20533
spec 15025 8449 15026
subst 20487 20507 20488 20534 20535
subst 20487 20488 20040 20505 20536
refl 20484
law 20538
subst 20486 20479 20040 20537 20539
+ 1 20481
= 20482 20541
refl 20480
law 20543
subst 20542 19379 19508 19607 20544
subst 20483 20484 20473 20540 20545
* 13058 8
+ 13367 15023
= 20547 20548
* 9385 8
* 9385 5
+ 20551 13322
= 20550 20552
all 20553
spec 74 2570 3894
spec 20554 1 20555
spec 20549 8449 20556
subst 20472 20480 20473 20546 20557
subst 20472 20473 20041 20478 20558
refl 20469
law 20560
subst 20471 20464 20041 20559 20561
+ 1 20466
= 20467 20563
refl 20465
law 20565
subst 20564 19957 19899 19991 20566
subst 20468 20469 20452 20562 20567
spec 19619 19956 19620
subst 20451 20465 20452 20568 20569
subst 20451 20452 20043 20463 20570
* 19576 17731
* 13362 1073
= 20573 19617
refl 20572
law 20575
subst 20574 17731 19956 20016 20576
* 1 1073
= 18264 20578
refl 17732
law 20580
subst 20579 1073 19576 19646 20581
subst 20448 20572 20449 20577 20582
subst 20448 20449 20043 20571 20583
refl 17733
law 20585
subst 20447 17732 20043 20584 20586
subst 18266 20437 20045 20445 20587
subst 18266 20045 18875 20436 20588
subst 18266 18875 18273 20038 20589
subst 18266 18273 8917 18850 20590
mp 17734 18263 20591
mp 17730 3894 20592
intro 20593
gen 20594
mp 12943 12944 20595
intro 20596
dne 20597
mp 17699 3894 20598
intro 20599
gen 20600
mp 12943 12944 20601
intro 20602
dne 20603
mp 17668 3894 20604
intro 20605
gen 20606
mp 12943 12944 20607
intro 20608
dne 20609
intro 20610
intro 20611
intro 20612
gen 20613
gen 20614
gen 20615
gen 20616
gen 20617
mp 1824 17643 20618
intro 20619
mp 1311 3894 3894
intro 20621
intro 20622
mp 1313 3894 20623
intro 20624
dne 20625
spec 1206 112 3894
mp 1134 20627 3894
intro 20628
mp 1208 20626 20629
= 17292 112
= 17293 127
* 5136 591
= 20633 274
* 10665 762
= 20635 584
* 19716 795
= 20637 1
= 1 591
= 6176 1222
imp 20640 89
all 20641
imp 20642 89
+ 1227 795
= 17 20644
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 20643 20649
imp 20650 89
imp 20651 89
imp 1218 20652
imp 20653 89
imp 20654 89
imp 254 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
= 6282 4125
imp 20664 89
all 20665
imp 20666 89
+ 4130 994
= 17 20668
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
imp 20667 20673
imp 20674 89
imp 20675 89
imp 4122 20676
imp 20677 89
imp 20678 89
imp 254 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
= 737 4125
imp 20688 89
all 20689
imp 20690 89
+ 4130 112
= 17 20692
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
imp 20691 20697
imp 20698 89
imp 20699 89
imp 4122 20700
imp 20701 89
imp 20702 89
imp 254 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
= 591 1
imp 20711 20712
imp 20687 20713
= 737 4749
imp 20715 89
all 20716
imp 20717 89
+ 4754 112
= 17 20719
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 20718 20724
imp 20725 89
imp 20726 89
imp 4746 20727
imp 20728 89
imp 20729 89
imp 254 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 20738 104
imp 4774 20739
all 20740
spec 1541 994 3894
spec 20741 584 20742
spec 20714 17 20743
mp 20663 20744 3894
mp 1247 20745 3894
refl 584
law 20747
subst 20639 584 17 20746 20748
* 8449 795
= 20750 112
= 1 584
= 6067 1259
imp 20753 89
all 20754
imp 20755 89
+ 1264 762
= 17 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20756 20762
imp 20763 89
imp 20764 89
imp 1255 20765
imp 20766 89
imp 20767 89
imp 254 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
= 737 1222
imp 20777 89
all 20778
imp 20779 89
+ 1227 112
= 17 20781
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 20780 20786
imp 20787 89
imp 20788 89
imp 1218 20789
imp 20790 89
imp 20791 89
imp 254 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 10653
imp 20663 20801
imp 20711 104
imp 4150 20803
all 20804
spec 1541 795 3894
spec 20805 274 20806
spec 20802 5 20807
mp 20776 20808 3894
mp 1284 20809 3894
refl 274
law 20811
subst 20752 274 5 20810 20812
* 70 795
= 20814 112
= 1197 1613
imp 20816 89
all 20817
imp 20818 89
+ 1618 591
= 17 20820
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
imp 20819 20825
imp 20826 89
imp 20827 89
imp 1610 20828
imp 20829 89
imp 20830 89
imp 254 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
= 6067 1578
imp 20840 89
all 20841
imp 20842 89
+ 1583 762
= 17 20844
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20843 20849
imp 20850 89
imp 20851 89
imp 1575 20852
imp 20853 89
imp 20854 89
imp 254 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 14400 5135
imp 20863 20864
imp 14344 104
imp 1284 20866
all 20867
spec 1541 591 3894
spec 20868 127 20869
spec 20865 1 20870
mp 20839 20871 3894
= 634 6447
imp 20873 89
all 20874
imp 20875 89
+ 6452 127
= 17 20877
imp 20878 89
all 20879
imp 20880 89
imp 20881 89
imp 20876 20882
imp 20883 89
imp 20884 89
imp 11946 20885
imp 20886 89
imp 20887 89
imp 254 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
+ 795 591
= 1209 20897
= 3931 13261
= 127 762
imp 20899 20900
= 14288 13
= 274 5
imp 20902 20903
all 20904
spec 46 112 3894
spec 20905 591 20906
spec 20901 795 20907
= 4651 1
+ 994 762
= 1 20910
refl 20897
law 20912
subst 20911 20897 994 3894 20913
subst 20909 994 20897 20914 3894
mp 20898 20908 20915
subst 20896 112 591 20916 3894
mp 5213 20872 20917
subst 12065 127 1 20918 12087
subst 20815 1 127 20919 3894
subst 20751 5 274 20813 20920
subst 20638 17 584 20749 20921
intro 20922
mp 1286 3894 3894
intro 20924
intro 20925
mp 1288 3894 20926
intro 20927
dne 20928
mp 1286 20923 20929
intro 20930
mp 1099 3894 3894
intro 20932
intro 20933
mp 1288 3894 20934
intro 20935
dne 20936
mp 1099 20931 20937
intro 20938
mp 1289 3894 3894
intro 20940
intro 20941
mp 1291 3894 20942
intro 20943
dne 20944
mp 1289 20939 20945
intro 20946
mp 1284 3894 3894
intro 20948
intro 20949
mp 1291 3894 20950
intro 20951
dne 20952
mp 1284 20947 20953
intro 20954
mp 1292 3894 3894
intro 20956
intro 20957
mp 1294 3894 20958
intro 20959
dne 20960
mp 1292 20955 20961
intro 20962
mp 1247 3894 3894
intro 20964
intro 20965
mp 1294 3894 20966
intro 20967
dne 20968
mp 1247 20963 20969
intro 20970
mp 1295 3894 3894
intro 20972
intro 20973
mp 1297 3894 20974
intro 20975
dne 20976
mp 1295 20971 20977
intro 20978
mp 1210 3894 3894
intro 20980
intro 20981
mp 1297 3894 20982
intro 20983
dne 20984
mp 1210 20979 20985
intro 20986
mp 1298 20987 3894
mp 20636 3894 20988
intro 20989
gen 20990
mp 1300 3894 20991
intro 20992
dne 20993
mp 20634 3894 20994
intro 20995
gen 20996
mp 1303 3894 20997
intro 20998
dne 20999
mp 20632 3894 21000
intro 21001
gen 21002
mp 1306 3894 21003
intro 21004
dne 21005
mp 20631 3894 21006
intro 21007
gen 21008
mp 1309 20630 21009
intro 21010
dne 21011
intro 21012
intro 21013
intro 21014
intro 21015
intro 21016
gen 21017
gen 21018
gen 21019
gen 21020
gen 21021
gen 21022
gen 21023
mp 1554 20620 21024
intro 21025
imp 17577 104
imp 5985 21027
all 21028
all 21029
imp 1541 21030
all 21031
imp 1441 104
imp 1382 21033
all 21034
all 21035
ind 1541
spec 1443 5 3894
mp 1382 21038 3894
subst 5187 51 1 17561 21039
intro 21040
intro 21041
gen 21042
gen 21043
mp 21036 21037 21044
= 17 378
imp 21046 89
imp 1099 21047
imp 21048 89
imp 21049 89
all 21050
imp 6038 9269
imp 21052 89
imp 21053 89
imp 254 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
= 5 643
imp 21063 89
imp 10544 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 21062 21069
spec 1512 17 3894
spec 21070 5 21071
mp 5985 21072 3894
= 17 643
imp 21074 89
imp 10544 21075
imp 21076 89
imp 21077 89
all 21078
imp 2858 9309
imp 21080 89
imp 21081 89
imp 254 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
all 21088
imp 21089 89
= 5 17731
imp 21091 89
imp 12941 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21090 21097
spec 1512 112 3894
spec 21098 5 21099
mp 6066 21100 3894
= 9685 1
mp 21074 3894 3894
intro 21103
intro 21104
mp 21076 3894 21105
intro 21106
dne 21107
subst 9587 17 643 21108 9595
= 9685 17731
imp 12941 5187
imp 1030 21111
imp 5186 104
imp 1920 21113
all 21114
spec 21115 5 3894
spec 21112 1 21116
= 112 640
imp 21118 89
imp 1065 21119
intro 4562
intro 21121
mp 21120 3894 21122
intro 21123
dne 21124
mp 1065 21117 21125
mp 10544 3894 3894
intro 21127
intro 21128
mp 21076 3894 21129
intro 21130
dne 21131
mp 10544 21126 21132
refl 640
law 21134
subst 21110 5 1 21133 21135
subst 21102 643 17 21109 21136
mp 21118 3894 3894
intro 21138
intro 21139
mp 21120 3894 21140
intro 21141
dne 21142
subst 8167 640 17 21137 21143
mp 9585 3894 21144
intro 21145
gen 21146
mp 21079 21101 21147
intro 21148
dne 21149
mp 37 3894 21150
intro 21151
gen 21152
mp 21051 21073 21153
intro 21154
dne 21155
intro 21156
intro 21157
gen 21158
gen 21159
intro 21160
gen 21161
mp 21032 21045 21162
mp 1542 21026 21163
intro 21164
imp 21051 89
= 112 643
imp 21167 89
imp 10544 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
= 127 17731
imp 21174 89
imp 12941 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
spec 21178 1 3894
= 584 916
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
imp 915 21186
imp 21187 89
imp 9737 21188
imp 1069 21189
all 21190
all 21191
imp 21192 9761
imp 21193 89
imp 21194 89
imp 9730 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
spec 10542 17 3894
= 911 9786
imp 21202 89
all 21203
imp 21204 89
+ 9791 909
= 274 21206
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 21205 21211
imp 21212 89
imp 819 21213
imp 1472 21214
all 21215
all 21216
imp 21217 9700
imp 21218 89
imp 21219 89
imp 9784 21220
imp 21221 89
spec 21198 5 3894
+ 6447 1
= 21224 9829
imp 21225 89
all 21226
imp 21227 89
+ 9834 2288
= 584 21229
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
imp 21228 21234
imp 21235 89
imp 9827 21236
imp 9814 21237
= 911 9846
imp 21239 89
all 21240
imp 21241 89
+ 9851 909
= 591 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 21242 21248
imp 21249 89
imp 600 21250
imp 2855 21251
all 21252
spec 21253 5 3894
spec 21238 1 21254
mp 2680 21255 9887
mp 819 21256 3894
intro 21257
intro 21258
gen 21259
gen 21260
mp 21217 3894 21261
mp 9699 21262 3894
intro 21263
mp 21219 9810 21264
intro 21265
mp 21222 21223 21266
intro 21267
mp 21200 21201 21268
intro 21269
mp 10544 3894 21270
+ 1477 1
= 21272 9905
imp 21273 89
all 21274
imp 21275 89
+ 9910 1476
= 112 21277
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 21276 21282
imp 21283 89
spec 9959 643 10028
mp 9930 21285 3894
+ 1074 1
= 21287 9932
imp 21288 89
all 21289
imp 21290 89
+ 9937 1073
= 127 21292
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 21291 21297
imp 21298 89
imp 10053 21299
imp 10038 21300
imp 2680 21214
all 21302
spec 21303 127 3894
spec 21301 1 21304
mp 10034 21305 10072
mp 9699 21306 3894
mp 21284 21286 21307
mp 21167 21271 21308
intro 21309
mp 21170 21181 21310
intro 21311
mp 21180 3894 21312
intro 21313
gen 21314
mp 9701 9715 21315
intro 21316
dne 21317
intro 21318
mp 1458 3894 10089
intro 21320
dne 21321
mp 1456 21319 21322
intro 21323
mp 955 3894 3894
intro 21325
intro 21326
mp 1458 3894 21327
intro 21328
dne 21329
mp 955 21324 21330
intro 21331
mp 1459 3894 3894
intro 21333
intro 21334
mp 1461 3894 21335
intro 21336
dne 21337
mp 1459 21332 21338
intro 21339
mp 1461 3894 10113
intro 21341
dne 21342
mp 254 21340 21343
intro 21344
mp 1462 21345 3894
mp 21173 3894 21346
intro 21347
gen 21348
mp 1464 3894 21349
intro 21350
dne 21351
mp 21166 3894 21352
intro 21353
gen 21354
mp 1467 3894 21355
intro 21356
dne 21357
intro 21358
gen 21359
gen 21360
mp 1513 21165 21361
intro 21362
mp 1431 3894 10269
intro 21364
dne 21365
mp 1429 10266 21366
intro 21367
mp 927 3894 3894
intro 21369
intro 21370
mp 1431 3894 21371
intro 21372
dne 21373
mp 927 21368 21374
intro 21375
mp 1432 3894 3894
intro 21377
intro 21378
mp 1434 3894 21379
intro 21380
dne 21381
mp 1432 21376 21382
intro 21383
mp 1434 3894 10113
intro 21385
dne 21386
mp 254 21384 21387
intro 21388
mp 1435 21389 3894
mp 10183 3894 21390
intro 21391
gen 21392
mp 1437 3894 21393
intro 21394
dne 21395
mp 10182 3894 21396
intro 21397
gen 21398
mp 1440 3894 21399
intro 21400
dne 21401
intro 21402
gen 21403
mp 1444 21363 21404
intro 21405
imp 204 89
spec 631 1 3894
spec 630 5 21408
mp 21407 21409 3894
mp 186 3894 21410
intro 21411
dne 21412
intro 21413
gen 21414
gen 21415
mp 1417 21406 21416
intro 21417
* 55 51
= 21419 1
= 7978 5
= 7989 17
= 21419 5
imp 10346 1331
imp 1170 1391
imp 21425 89
imp 21426 89
imp 10352 21427
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
all 21439
imp 21440 89
imp 10351 21441
imp 21442 89
imp 21424 21443
imp 21444 89
imp 21423 21445
imp 1502 21446
imp 938 21447
imp 1537 21448
imp 21422 21449
= 1333 112
imp 2525 1331
imp 1896 1391
imp 21453 89
imp 21454 89
imp 2531 21455
imp 21456 89
imp 21457 89
all 21458
imp 21459 89
imp 21460 89
all 21461
imp 21462 89
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
imp 2530 21469
imp 21470 89
imp 21452 21471
imp 21472 89
imp 1384 21473
imp 1099 21474
imp 1382 21475
imp 15659 21476
imp 21451 21477
all 21478
+ 0 127
= 21480 127
imp 8952 1331
imp 1603 1391
imp 21483 89
imp 21484 89
imp 8958 21485
imp 21486 89
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
all 21497
imp 21498 89
imp 8957 21499
imp 21500 89
imp 21482 21501
imp 21502 89
imp 1384 21503
imp 10544 21504
imp 1382 21505
imp 1358 21506
imp 21481 21507
all 21508
all 21509
imp 9021 1331
imp 2754 1391
imp 21512 89
imp 21513 89
imp 9027 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 9026 21528
imp 21529 89
imp 21511 21530
imp 21531 89
imp 1384 21532
imp 1099 21533
imp 1382 21534
imp 1030 21535
imp 10321 21536
all 21537
all 21538
all 21539
imp 10396 1202
imp 1382 1290
imp 21542 89
imp 21543 89
imp 1247 21544
imp 21545 89
imp 21546 89
imp 10402 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
all 21559
imp 21560 89
imp 10401 21561
imp 21562 89
imp 21541 21563
imp 21564 89
imp 1196 21565
imp 1099 21566
imp 1382 21567
imp 1170 21568
imp 10352 21569
all 21570
all 21571
all 21572
all 21573
spec 17239 0 17240
spec 21574 51 21575
spec 21540 5 21576
spec 21510 1 21577
spec 21479 51 21578
spec 21450 1 21579
spec 3 5 3894
mp 21421 21580 21581
mp 952 21582 3894
mp 938 21583 3894
mp 952 21584 3894
* 240 51
= 21586 1
= 21586 52
refl 21419
law 21589
subst 21588 55 1 20005 21590
subst 21587 52 1 11657 21591
mp 21420 21585 21592
mp 10342 3894 21593
intro 21594
gen 21595
mp 987 15570 21596
intro 21597
dne 21598
gen 21599
mp 1413 21418 21600
intro 21601
spec 181 584 3894
= 6067 5
imp 21604 89
all 21605
imp 21606 89
imp 3157 21607
imp 6529 21608
imp 108 11527
imp 10623 21610
all 21611
spec 125 861 3894
spec 21612 274 21613
spec 21609 584 21614
mp 1201 21615 3894
mp 1208 21616 20629
mp 17168 21603 21617
intro 21618
dne 21619
intro 21620
mp 1203 3894 21621
+ 762 584
= 21623 795
imp 5186 5232
imp 21625 89
imp 21626 89
imp 2778 21627
imp 21628 89
imp 21629 89
imp 2754 21630
imp 21631 89
imp 21632 89
imp 21624 21633
imp 21634 89
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
spec 1308 112 3894
+ 591 274
= 21646 762
= 1197 1578
imp 21648 89
all 21649
imp 21650 89
+ 1583 591
= 17 21652
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 21651 21657
imp 21658 89
imp 21659 89
imp 1575 21660
imp 21661 89
imp 21662 89
imp 254 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 18510 89
imp 12941 21672
imp 21673 89
imp 21674 89
imp 1638 21675
imp 21676 89
imp 21677 89
imp 21671 21678
imp 21679 89
imp 21680 89
imp 21647 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
spec 21642 17 3894
imp 18502 89
imp 10544 21691
imp 21692 89
imp 21693 89
imp 1170 21694
imp 21695 89
imp 21696 89
imp 10738 21697
imp 21698 89
imp 21699 89
imp 11055 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
spec 21687 5 3894
spec 21703 1 3894
mp 1134 3894 3894
mp 1170 3894 3894
mp 1196 20932 3894
intro 21710
mp 1717 5371 21711
intro 21712
mp 1834 21709 21713
intro 21714
mp 1837 21708 21715
intro 21716
mp 1840 21707 21717
intro 21718
mp 21705 21706 21719
intro 21720
mp 21689 21690 21721
intro 21722
mp 21644 21645 21723
intro 21724
intro 21725
mp 1311 21622 21726
intro 21727
intro 21728
intro 21729
intro 21730
intro 21731
intro 21732
gen 21733
gen 21734
gen 21735
gen 21736
gen 21737
gen 21738
gen 21739
mp 1326 21602 21740
intro 21741
mp 991 3894 15556
spec 181 5 3894
spec 9881 1 9882
spec 8003 5 21745
mp 186 21746 3894
mp 204 21747 3894
mp 17021 21744 21748
intro 21749
dne 21750
intro 21751
mp 1126 21743 21752
intro 21753
intro 21754
gen 21755
gen 21756
mp 1132 21742 21757
intro 21758
imp 1468 89
all 21760
imp 21761 89
imp 988 21762
all 21763
imp 1441 89
all 21765
imp 21766 89
ind 988
spec 21765 51 3894
mp 938 21769 3894
intro 21770
mp 21767 21768 21771
imp 17577 89
all 21773
imp 21774 89
spec 21773 58 3894
s 8619
+ 21777 1
= 21778 2685
imp 21779 89
all 21780
imp 21781 89
+ 2690 8619
= 17 21783
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
imp 21782 21788
imp 21789 89
imp 21790 89
imp 5961 21791
imp 21792 89
imp 21793 89
imp 254 21794
imp 21795 89
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
all 21800
imp 21801 89
imp 1502 21802
spec 984 5 3894
spec 21803 1 21804
mp 952 21805 3894
mp 982 21776 21806
intro 21807
mp 21775 3894 21808
intro 21809
gen 21810
mp 987 3894 21811
intro 21812
dne 21813
intro 21814
gen 21815
mp 21764 21772 21816
mp 989 21759 21817
intro 21818
* 635 127
s 21820
+ 21821 1
= 21822 2685
imp 21823 89
all 21824
imp 21825 89
+ 2690 21820
= 17 21827
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
imp 21826 21832
imp 21833 89
imp 21834 89
imp 5961 21835
imp 21836 89
imp 21837 89
imp 254 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
* 861 274
s 21847
+ 21848 1
= 21849 6041
imp 21850 89
all 21851
imp 21852 89
+ 6046 21847
= 17 21854
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
imp 21853 21859
imp 21860 89
imp 21861 89
imp 6038 21862
imp 21863 89
imp 21864 89
imp 254 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
= 7 453
imp 21874 89
all 21875
imp 21876 89
* 1 453
+ 21878 5
= 584 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
imp 21886 273
imp 6035 21887
all 21888
all 21889
imp 21890 89
imp 21861 21891
imp 21892 89
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
all 21897
imp 600 273
imp 2855 21899
all 21900
all 21901
imp 21902 89
imp 9308 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
* 373 17
= 795 764
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
imp 761 21917
imp 21918 89
imp 21919 273
imp 755 21920
all 21921
all 21922
imp 21923 89
imp 751 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
all 21930
imp 21931 89
all 21932
all 21933
spec 787 5 3894
spec 21934 1 21935
spec 785 373 21936
spec 21911 21912 21937
* 1038 584
s 21939
+ 21940 1
= 21941 2861
imp 21942 89
all 21943
imp 21944 89
+ 2866 21939
= 17 21946
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
imp 21945 21951
imp 21952 89
imp 21953 89
imp 2858 21954
imp 21955 89
imp 21956 89
imp 254 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
* 1003 591
s 21966
+ 21967 1
= 21968 8187
imp 21969 89
all 21970
imp 21971 89
+ 8192 21966
= 17 21973
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 21972 21978
imp 21979 89
imp 21980 89
imp 16391 21981
imp 21982 89
imp 21983 89
imp 254 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
= 112 247
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 245 21997
imp 21998 89
= 274 916
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 915 22004
imp 22005 89
imp 9708 22006
imp 2855 22007
all 22008
all 22009
= 112 21946
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
imp 21945 22015
imp 22016 89
imp 22017 89
imp 22010 22018
imp 22019 89
imp 22020 89
imp 21999 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
spec 21990 5 3894
spec 22024 1 3894
= 239 10211
imp 22029 89
all 22030
imp 22031 89
+ 10216 51
= 127 22033
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
imp 22032 22038
imp 22039 89
= 231 861
imp 22041 89
all 22042
imp 22043 89
= 231 1038
imp 22045 89
all 22046
imp 22047 89
* 51 127
s 22049
= 7 22050
imp 22051 89
all 22052
imp 22053 89
* 1 22050
+ 22055 5
= 274 22056
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
imp 22054 22061
imp 22062 89
imp 22063 10207
imp 22048 22064
spec 21889 0 3894
spec 22065 51 22066
spec 314 274 3894
mp 22044 22067 22068
mp 22040 22069 3894
mp 254 3894 22070
= 5 591
imp 22072 89
* 278 274
s 22074
= 911 22075
imp 22076 89
all 22077
imp 22078 89
* 1 22075
+ 22080 909
= 584 22081
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
imp 22079 22086
imp 22087 89
= 16378 1003
imp 22089 89
all 22090
imp 22091 89
= 15707 1143
imp 22093 89
all 22094
imp 22095 89
* 5931 584
s 22097
= 7 22098
imp 22099 89
all 22100
imp 22101 89
* 1 22098
+ 22103 5
= 591 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 22102 22109
imp 22110 89
* 5931 127
s 22112
= 7 22113
imp 22114 89
all 22115
imp 22116 89
* 1 22113
+ 22118 5
= 274 22119
imp 22120 89
all 22121
imp 22122 89
imp 22123 89
imp 22117 22124
imp 22125 89
imp 22111 22126
imp 22096 22127
imp 771 21886
imp 8181 22129
all 22130
spec 22131 6 3894
spec 22128 58 22132
= 15707 6
imp 22134 89
all 22135
imp 22136 89
imp 3635 22137
spec 175 6 3894
spec 22138 591 22139
mp 1069 22140 3894
mp 22092 22133 22141
* 373 584
s 22143
= 7 22144
imp 22145 89
all 22146
imp 22147 89
* 1 22144
+ 22149 5
= 591 22150
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
imp 22148 22155
imp 22156 89
= 21224 22098
imp 22158 89
all 22159
imp 22160 89
+ 22103 2288
= 591 22162
imp 22163 89
all 22164
imp 22165 89
imp 22166 89
imp 22161 22167
imp 22168 89
imp 22157 22169
imp 7942 22170
* 278 591
s 22172
= 911 22173
imp 22174 89
all 22175
imp 22176 89
* 1 22173
+ 22178 909
= 762 22179
imp 22180 89
all 22181
imp 22182 89
imp 22183 89
imp 22177 22184
imp 22185 89
imp 771 22186
imp 998 22187
all 22188
spec 22189 5 3894
spec 22171 1 22190
mp 1069 22191 3894
all 22131
imp 2017 805
all 22194
all 22195
= 737 1143
imp 22197 89
all 22198
imp 22199 89
imp 696 22157
imp 22200 22201
imp 22196 22202
* 168 795
s 22204
= 7 22205
imp 22206 89
all 22207
imp 22208 89
* 1 22205
+ 22210 5
= 994 22211
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
imp 22209 22216
imp 22217 89
imp 22218 771
imp 1683 22219
all 22220
all 22221
imp 21886 771
imp 8181 22223
imp 22222 22224
all 22225
* 168 994
s 22227
= 7 22228
imp 22229 89
all 22230
imp 22231 89
* 1 22228
+ 22233 5
= 1135 22234
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
imp 22232 22239
imp 22240 89
imp 22241 804
imp 583 22242
all 22243
all 22244
imp 600 804
imp 812 22246
imp 22245 22247
all 22248
all 22249
* 168 1135
s 22251
= 7 22252
imp 22253 89
all 22254
imp 22255 89
* 1 22252
+ 22257 5
= 1256 22258
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
imp 22256 22263
imp 22264 89
= 994 593
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
imp 590 22270
imp 22271 89
imp 22265 22272
imp 583 22273
all 22274
all 22275
= 762 715
imp 22277 89
all 22278
imp 22279 89
imp 22280 89
imp 713 22281
imp 22282 89
imp 22283 22218
imp 812 22284
imp 22276 22285
all 22286
all 22287
all 22288
* 168 1256
s 22290
= 7 22291
imp 22292 89
all 22293
imp 22294 89
* 1 22291
+ 22296 5
= 1219 22297
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
imp 22295 22302
imp 22303 89
imp 22304 600
imp 583 22305
all 22306
all 22307
imp 819 22241
imp 812 22309
imp 22308 22310
all 22311
all 22312
all 22313
all 22314
= 1248 797
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 794 22320
imp 22321 89
imp 22322 600
imp 583 22323
all 22324
all 22325
= 1256 593
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 590 22331
imp 22332 89
imp 819 22333
imp 812 22334
imp 22326 22335
all 22336
all 22337
all 22338
all 22339
all 22340
spec 828 274 3894
spec 22341 127 22342
spec 22315 112 22343
spec 22289 17 22344
spec 22250 1038 22345
spec 22226 5 22346
spec 22203 1 22347
mp 22193 22348 3894
mp 6035 22349 3894
mp 273 22350 3894
mp 21886 22192 22351
mp 22088 22142 22352
intro 22353
imp 5187 89
imp 22355 3635
imp 121 22356
spec 210 5 3894
spec 22357 591 22358
= 737 6
imp 22360 89
all 22361
imp 22362 89
imp 22363 121
spec 342 5 3894
spec 22364 591 22365
mp 6035 22366 3894
mp 6631 22359 22367
mp 22073 22368 3894
mp 1069 22354 22369
mp 923 3894 22370
intro 22371
* 6 17
s 22373
+ 22374 1
s 6
* 22376 127
s 22377
= 22375 22378
imp 22379 89
all 22380
imp 22381 89
* 1 22378
+ 22383 22373
= 274 22384
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
imp 22382 22389
imp 22390 89
subst 5138 5 591 3894 5223
+ 1145 1
* 2021 127
s 22394
= 22393 22395
imp 22396 89
all 22397
imp 22398 89
* 1 22395
+ 22400 1144
= 274 22401
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
imp 22399 22406
imp 22407 89
= 7 17735
imp 22409 89
all 22410
imp 22411 89
* 1 17735
+ 22413 5
= 127 22414
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
imp 22412 22419
imp 22420 89
= 1197 17735
imp 22422 89
all 22423
imp 22424 89
+ 22413 591
= 127 22426
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
imp 22425 22431
imp 22432 89
= 6067 17761
imp 22434 89
all 22435
imp 22436 89
* 1 17761
+ 22438 762
= 274 22439
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 22437 22444
imp 22445 89
= 7 17761
imp 22447 89
all 22448
imp 22449 89
+ 22438 5
= 274 22451
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22450 22456
imp 22457 89
imp 22458 20712
imp 22446 22459
= 169 13458
imp 22461 89
all 22462
imp 22463 89
* 1 13458
+ 22465 17
= 584 22466
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
imp 22464 22471
imp 22472 89
= 7 13458
imp 22474 89
all 22475
imp 22476 89
+ 22465 5
= 584 22478
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
imp 22477 22483
imp 22484 89
imp 22485 104
imp 22473 22486
all 22487
= 169 22144
imp 22489 89
all 22490
imp 22491 89
+ 22149 17
= 591 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
imp 22492 22498
imp 22499 89
imp 22157 104
imp 22500 22501
all 22502
all 22503
= 762 534
imp 22505 89
all 22506
imp 22507 89
imp 22508 89
imp 532 22509
imp 22510 89
= 762 689
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
imp 688 22516
imp 22517 89
imp 22518 104
imp 22511 22519
all 22520
all 22521
all 22522
spec 702 112 3894
spec 22523 17 22524
spec 22504 591 22525
spec 22488 584 22526
spec 22460 1 22527
* 1003 274
s 22529
= 1197 22530
imp 22531 89
all 22532
imp 22533 89
* 1 22530
+ 22535 591
= 584 22536
imp 22537 89
all 22538
imp 22539 89
imp 22540 89
imp 22534 22541
imp 22542 89
= 6067 1003
imp 22544 89
all 22545
imp 22546 89
= 6176 1143
imp 22548 89
all 22549
imp 22550 89
* 1143 584
s 22552
= 7 22553
imp 22554 89
all 22555
imp 22556 89
* 1 22553
+ 22558 5
= 591 22559
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
imp 22557 22564
imp 22565 89
imp 22566 22458
imp 22551 22567
spec 22131 591 3894
spec 22568 584 22569
spec 92 1038 3894
mp 22547 22570 22571
mp 22543 22572 3894
mp 22433 22528 22573
= 169 497
imp 22575 89
all 22576
imp 22577 89
* 1 497
+ 22579 17
= 274 22580
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
imp 22578 22585
imp 22586 89
subst 22587 5 591 3894 3894
mp 22421 22574 22588
subst 22408 584 1 22589 3894
subst 22391 591 5 22392 22590
mp 923 3894 22591
intro 22592
mp 22073 22372 22593
intro 22594
dne 22595
intro 22596
intro 22597
gen 22598
gen 22599
mp 6038 3894 22600
mp 21861 22601 3894
intro 22602
mp 21864 22071 22603
intro 22604
mp 21867 22028 22605
intro 22606
mp 22026 22027 22607
intro 22608
intro 22609
mp 21890 3894 3894
intro 22611
intro 22612
mp 21892 3894 22613
intro 22614
dne 22615
mp 21890 22610 22616
intro 22617
mp 21861 3894 3894
intro 22619
intro 22620
mp 21892 3894 22621
intro 22622
dne 22623
mp 21861 22618 22624
intro 22625
mp 21893 22626 3894
mp 21992 3894 22627
intro 22628
gen 22629
mp 21895 3894 22630
intro 22631
dne 22632
mp 21965 3894 22633
intro 22634
gen 22635
mp 21898 21938 22636
intro 22637
dne 22638
intro 22639
mp 751 3894 3894
intro 22641
intro 22642
mp 942 3894 22643
intro 22644
dne 22645
mp 751 22640 22646
intro 22647
mp 941 3894 3894
intro 22649
intro 22650
mp 942 3894 22651
intro 22652
dne 22653
mp 941 22648 22654
intro 22655
mp 943 3894 3894
intro 22657
intro 22658
mp 945 3894 22659
intro 22660
dne 22661
mp 943 22656 22662
intro 22663
mp 945 3894 10113
intro 22665
dne 22666
mp 254 22664 22667
intro 22668
mp 946 22669 3894
mp 21873 3894 22670
intro 22671
gen 22672
mp 948 3894 22673
intro 22674
dne 22675
mp 21846 3894 22676
intro 22677
gen 22678
mp 951 3894 22679
intro 22680
dne 22681
intro 22682
gen 22683
gen 22684
mp 985 21819 22685
intro 22686
= 51 247
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
imp 245 22692
imp 22693 89
= 51 266
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
imp 264 22699
imp 22700 89
= 51 916
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
imp 915 22706
imp 22707 89
imp 22701 22708
imp 258 22709
all 22710
all 22711
imp 22694 89
imp 22712 22713
imp 22714 89
imp 22715 89
imp 22694 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
spec 936 51 3894
s 10314
= 239 22723
imp 22724 89
all 22725
imp 22726 89
* 1 22723
+ 22728 51
= 51 22729
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
imp 22727 22734
imp 22735 89
* 168 51
s 22737
= 7 22738
imp 22739 89
all 22740
imp 22741 89
* 1 22738
+ 22743 5
= 51 22744
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
imp 22742 22749
imp 22750 89
* 278 51
s 22752
= 911 22753
imp 22754 89
all 22755
imp 22756 89
* 1 22753
+ 22758 909
= 51 22759
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
imp 22757 22764
imp 22765 89
imp 22751 22766
imp 258 22767
all 22768
all 22769
imp 22736 89
imp 22770 22771
imp 22772 89
imp 22773 89
imp 22736 22774
imp 22775 89
spec 22719 51 3894
+ 238 0
= 22778 22723
spec 22725 0 3894
= 22778 1
+ 51 51
= 1 22723
= 22723 1
= 1 22782
= 22782 1
+ 51 0
s 22787
= 22788 193
refl 22788
law 22790
subst 22789 22787 51 16898 22791
addS 51 0
law 22793
subst 22786 22788 238 22792 22794
refl 22782
law 22796
subst 22785 22782 238 22795 22797
= 22723 193
refl 22723
law 22800
subst 22799 10314 51 10315 22801
subst 22784 238 22782 22798 22802
subst 22783 22723 22782 22803 22801
+ 22782 0
add0 22782
law 22806
= 22778 8022
refl 22778
law 22809
subst 22808 238 22782 22798 22810
subst 22781 22805 22782 22807 22811
subst 22781 22782 22723 22804 22812
mp 22779 22780 22813
intro 22814
mp 22727 3894 22815
* 0 22723
+ 22817 51
= 51 22818
spec 22731 0 3894
= 1 22818
= 22818 1
+ 0 51
spec 3 51 3894
= 22818 8016
= 22817 1
* 0 22782
spec 49 22782 3894
= 22817 48
refl 22817
law 22830
subst 22829 22723 22782 22803 22831
subst 22826 22827 0 22828 22832
refl 22818
law 22834
subst 22825 22817 0 22833 22835
subst 22822 22823 51 22824 22836
subst 22821 22818 51 22837 22835
mp 22819 22820 22838
intro 22839
mp 22733 22816 22840
intro 22841
mp 22736 3894 22842
imp 97 3635
imp 10346 22844
spec 9881 0 9882
spec 22845 5 22846
mp 258 22847 3894
spec 97 5 3894
mp 10320 22848 22849
mp 17021 21744 22850
intro 22851
dne 22852
intro 22853
intro 22854
gen 22855
gen 22856
mp 22770 3894 22857
mp 22736 22858 22842
intro 22859
mp 22773 22843 22860
intro 22861
mp 22776 22777 22862
intro 22863
mp 22721 22722 22864
intro 22865
mp 938 22687 22866
intro 22867
imp 2617 89
all 22869
imp 22870 89
imp 906 22871
all 22872
imp 2599 89
all 22874
imp 22875 89
ind 906
spec 22874 51 3894
spec 309 1 3894
mp 309 22878 22879
intro 22880
mp 22876 22877 22881
imp 2710 89
all 22883
imp 22884 89
spec 22883 7712 3894
s 13052
+ 22887 1
= 22888 2685
imp 22889 89
all 22890
imp 22891 89
+ 2690 13052
= 17 22893
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 22892 22898
imp 22899 89
imp 22900 89
imp 2683 22901
imp 22902 89
imp 22903 89
imp 254 22904
imp 22905 89
imp 22906 89
all 22907
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
imp 2647 22912
imp 755 5927
all 22914
all 22915
imp 22916 849
imp 22917 89
imp 22918 89
imp 254 22919
imp 22920 89
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
all 22925
imp 22926 89
= 9359 874
imp 22928 89
all 22929
imp 22930 89
+ 879 8264
= 17 22932
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
imp 22931 22937
imp 22938 89
imp 22939 89
imp 8423 22940
imp 22941 89
imp 22942 89
imp 254 22943
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 22927 22951
all 22952
spec 902 17 3894
spec 22953 5 22954
spec 22913 1 22955
mp 860 22956 3894
mp 899 22886 22957
intro 22958
mp 22885 3894 22959
intro 22960
gen 22961
mp 905 3894 22962
intro 22963
dne 22964
intro 22965
gen 22966
mp 22873 22882 22967
gen 22968
mp 908 22868 22969
intro 22970
s 13031
+ 22972 1
= 22973 6041
imp 22974 89
all 22975
imp 22976 89
+ 6046 13031
= 17 22978
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
imp 22977 22983
imp 22984 89
imp 22985 89
imp 9245 22986
imp 22987 89
imp 22988 89
imp 254 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 22985 21891
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
all 23003
spec 21911 7699 21937
s 13040
+ 23006 1
= 23007 2861
imp 23008 89
all 23009
imp 23010 89
+ 2866 13040
= 17 23012
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
imp 23011 23017
imp 23018 89
imp 23019 89
imp 9285 23020
imp 23021 89
imp 23022 89
imp 254 23023
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
s 14971
+ 23032 1
= 23033 8187
imp 23034 89
all 23035
imp 23036 89
+ 8192 14971
= 17 23038
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
imp 23037 23043
imp 23044 89
imp 23045 89
imp 8184 23046
imp 23047 89
imp 23048 89
imp 254 23049
imp 23050 89
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
all 23055
imp 23056 89
= 274 6141
imp 23058 89
all 23059
imp 23060 89
imp 23061 89
imp 6140 23062
imp 23063 89
imp 9708 23064
imp 2855 23065
all 23066
all 23067
= 112 23012
imp 23069 89
all 23070
imp 23071 89
imp 23072 89
imp 23011 23073
imp 23074 89
imp 23075 89
imp 23068 23076
imp 23077 89
imp 23078 89
imp 21999 23079
imp 23080 89
imp 23081 89
all 23082
imp 23083 89
spec 23055 5 3894
spec 23082 1 3894
= 5914 22075
imp 23087 89
all 23088
imp 23089 89
+ 22080 5912
= 584 23091
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
imp 23090 23096
imp 23097 89
spec 22128 13079 22132
mp 22092 23099 22141
= 6136 22098
imp 23101 89
all 23102
imp 23103 89
+ 22103 6134
= 591 23105
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
imp 23104 23110
imp 23111 89
imp 22157 23112
imp 7942 23113
= 6245 22173
imp 23115 89
all 23116
imp 23117 89
+ 22178 6243
= 762 23119
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
imp 23118 23124
imp 23125 89
imp 771 23126
imp 998 23127
all 23128
spec 23129 5 3894
spec 23114 1 23130
mp 1069 23131 3894
mp 21886 23132 22351
mp 23098 23100 23133
intro 23134
mp 1069 23135 22369
mp 5926 3894 23136
intro 23137
* 17 994
s 23139
+ 23140 1
= 23141 22378
imp 23142 89
all 23143
imp 23144 89
+ 22383 23139
= 274 23146
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
imp 23145 23151
imp 23152 89
= 6136 22395
imp 23154 89
all 23155
imp 23156 89
+ 22400 6134
= 274 23158
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
imp 23157 23163
imp 23164 89
subst 23165 584 1 22589 3894
subst 23153 591 5 22392 23166
mp 5926 3894 23167
intro 23168
mp 22073 23138 23169
intro 23170
dne 23171
intro 23172
intro 23173
gen 23174
gen 23175
mp 9245 3894 23176
mp 22985 23177 3894
intro 23178
mp 22988 22071 23179
intro 23180
mp 22991 23086 23181
intro 23182
mp 23084 23085 23183
intro 23184
intro 23185
mp 22998 3894 22613
intro 23187
dne 23188
mp 21890 23186 23189
intro 23190
mp 22985 3894 3894
intro 23192
intro 23193
mp 22998 3894 23194
intro 23195
dne 23196
mp 22985 23191 23197
intro 23198
mp 22999 23199 3894
mp 23057 3894 23200
intro 23201
gen 23202
mp 23001 3894 23203
intro 23204
dne 23205
mp 23031 3894 23206
intro 23207
gen 23208
mp 23004 23005 23209
intro 23210
dne 23211
intro 23212
mp 850 3894 22643
intro 23214
dne 23215
mp 751 23213 23216
intro 23217
mp 848 3894 3894
intro 23219
intro 23220
mp 850 3894 23221
intro 23222
dne 23223
mp 848 23218 23224
intro 23225
mp 851 3894 3894
intro 23227
intro 23228
mp 853 3894 23229
intro 23230
dne 23231
mp 851 23226 23232
intro 23233
mp 853 3894 10113
intro 23235
dne 23236
mp 254 23234 23237
intro 23238
mp 854 23239 3894
mp 22997 3894 23240
intro 23241
gen 23242
mp 856 3894 23243
intro 23244
dne 23245
mp 9242 3894 23246
intro 23247
gen 23248
mp 859 3894 23249
intro 23250
dne 23251
intro 23252
gen 23253
gen 23254
gen 23255
mp 903 22971 23256
intro 23257
* 373 591
s 23259
= 7 23260
imp 23261 89
all 23262
imp 23263 89
* 1 23260
+ 23265 5
= 762 23266
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
imp 23264 23271
imp 23272 89
imp 23273 89
all 23274
imp 804 89
all 23276
imp 23277 89
= 994 266
imp 23279 89
all 23280
imp 23281 89
imp 23282 89
imp 264 23283
imp 23284 89
imp 23285 89
all 23286
imp 23287 89
all 23288
spec 410 584 3894
spec 23289 274 23290
spec 23278 5 23291
= 169 23260
imp 23293 89
all 23294
imp 23295 89
+ 23265 17
= 762 23297
imp 23298 89
all 23299
imp 23300 89
imp 23301 89
imp 23296 23302
imp 23303 89
* 633 762
s 23305
= 7 23306
imp 23307 89
all 23308
imp 23309 89
* 1 23306
+ 23311 5
= 795 23312
imp 23313 89
all 23314
imp 23315 89
imp 23316 89
imp 23310 23317
imp 23318 89
* 633 584
s 23320
= 169 23321
imp 23322 89
all 23323
imp 23324 89
* 1 23321
+ 23326 17
= 591 23327
imp 23328 89
all 23329
imp 23330 89
imp 23331 89
imp 23325 23332
imp 23333 89
= 7 23321
imp 23335 89
all 23336
imp 23337 89
+ 23326 5
= 591 23339
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
imp 23338 23344
imp 23345 89
imp 23346 104
imp 23334 23347
* 635 591
s 23349
= 169 23350
imp 23351 89
all 23352
imp 23353 89
* 1 23350
+ 23355 17
= 762 23356
imp 23357 89
all 23358
imp 23359 89
imp 23360 89
imp 23354 23361
imp 23362 89
= 7 23350
imp 23364 89
all 23365
imp 23366 89
+ 23355 5
= 762 23368
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
imp 23367 23373
imp 23374 89
imp 23375 104
imp 23363 23376
all 23377
* 373 762
s 23379
= 169 23380
imp 23381 89
all 23382
imp 23383 89
* 1 23380
+ 23385 17
= 795 23386
imp 23387 89
all 23388
imp 23389 89
imp 23390 89
imp 23384 23391
imp 23392 89
= 7 23380
imp 23394 89
all 23395
imp 23396 89
+ 23385 5
= 795 23398
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
imp 23397 23403
imp 23404 89
imp 23405 104
imp 23393 23406
all 23407
all 23408
= 994 534
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
imp 532 23414
imp 23415 89
= 994 689
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 688 23421
imp 23422 89
imp 23423 104
imp 23416 23424
all 23425
all 23426
all 23427
spec 702 274 3894
spec 23428 127 23429
spec 23409 17 23430
spec 23378 1 23431
spec 23348 5 23432
imp 23319 23346
imp 1677 23434
imp 755 22219
all 23436
spec 23437 17 3894
spec 23435 1 23438
mp 2011 23439 3894
mp 23273 23440 3894
mp 9827 23433 23441
mp 10001 23442 3894
subst 23319 1 5 23443 3894
mp 23304 3894 23444
intro 23445
gen 23446
mp 23275 23292 23447
intro 23448
dne 23449
intro 23450
intro 23451
intro 23452
gen 23453
gen 23454
gen 23455
gen 23456
gen 23457
gen 23458
gen 23459
mp 829 23258 23460
intro 23461
imp 436 358
imp 235 23463
all 23464
+ 274 17
+ 23466 1
= 23467 5
imp 23468 89
all 23469
imp 23470 89
imp 23471 89
imp 23465 23472
imp 23473 89
imp 23474 89
imp 235 23475
imp 23476 89
imp 23477 89
all 23478
+ 1871 1
= 23480 5
imp 23481 89
all 23482
imp 23483 89
imp 23484 89
imp 361 23485
imp 23486 89
imp 23487 89
imp 235 23488
imp 23489 89
imp 23490 89
all 23491
imp 23492 89
spec 371 113 3894
spec 23493 5 23494
imp 804 273
imp 1472 23496
all 23497
all 23498
imp 23499 89
imp 1525 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
imp 771 722
imp 755 23509
all 23510
all 23511
imp 23512 89
all 23513
imp 5753 358
imp 235 23515
all 23516
imp 804 722
imp 1472 23518
all 23519
all 23520
imp 23521 89
all 23522
imp 23523 89
imp 3309 23524
imp 23517 23525
imp 235 23526
imp 22218 722
imp 583 23528
all 23529
all 23530
imp 23531 89
all 23532
imp 23533 89
imp 3157 23534
imp 361 23535
imp 235 23536
all 23537
= 1135 593
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
imp 590 23543
imp 23544 89
imp 23545 722
imp 583 23546
all 23547
all 23548
imp 23549 89
all 23550
imp 23551 89
imp 4113 23552
imp 361 23553
imp 235 23554
all 23555
all 23556
spec 735 127 3894
spec 23557 112 23558
spec 23538 17 23559
spec 23527 1 23560
mp 235 23561 3894
mp 23465 23562 3894
= 2355 23466
imp 23564 89
all 23565
imp 23566 89
= 1204 1871
imp 23568 89
all 23569
imp 23570 89
imp 23484 3309
imp 23571 23572
spec 9091 8561 9092
spec 23573 1 23574
= 8561 8561
spec 23565 5 3894
refl 8561
law 23578
mp 23576 23577 23579
intro 23580
mp 23567 23575 23581
mp 23471 23582 3894
mp 3248 23563 23583
imp 22218 273
imp 1069 23585
all 23586
all 23587
imp 23588 89
imp 15647 23589
imp 23590 89
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
= 634 21777
imp 23598 89
all 23599
imp 23600 89
* 1 21777
+ 23602 127
= 5 23603
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
imp 23601 23608
imp 23609 89
= 127 21879
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
imp 21877 23615
imp 23616 89
= 112 21879
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 21877 23622
imp 23623 89
imp 23617 23624
imp 1472 23625
all 23626
all 23627
imp 23628 89
imp 23610 23629
imp 23630 89
imp 23631 89
all 23632
imp 5753 488
imp 235 23634
all 23635
imp 12077 569
imp 235 23637
all 23638
s 12946
= 169 23640
imp 23641 89
all 23642
imp 23643 89
* 1 23640
+ 23645 17
= 5 23646
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
imp 23644 23651
imp 23652 89
= 274 593
imp 23654 89
all 23655
imp 23656 89
imp 23657 89
imp 590 23658
imp 23659 89
imp 23660 607
imp 1069 23661
all 23662
all 23663
imp 23664 89
imp 23653 23665
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
imp 354 23670
imp 23639 23671
imp 565 23672
imp 354 440
imp 235 23674
all 23675
= 5 9994
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
imp 9993 23681
imp 23682 89
= 584 764
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
imp 761 23688
imp 23689 89
= 112 764
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
imp 761 23695
imp 23696 89
imp 23690 23697
imp 583 23698
all 23699
all 23700
imp 23701 89
imp 23683 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
imp 436 23707
imp 23676 23708
imp 432 23709
all 23710
spec 623 1 3894
spec 622 5 23712
spec 23711 112 23713
spec 23673 17 23714
mp 319 23715 3894
mp 23636 23716 3894
= 23480 17
imp 23718 89
all 23719
imp 23720 89
= 113 1871
imp 23722 89
all 23723
imp 23724 89
= 128 12571
imp 23726 89
all 23727
imp 23728 89
+ 12571 1
= 23730 5
imp 23731 89
all 23732
imp 23733 89
imp 23734 707
imp 23729 23735
imp 108 3248
imp 4386 23737
all 23738
spec 125 17 3894
spec 23739 23466 23740
spec 23736 5 23741
+ 17 274
= 23743 23466
spec 23723 274 3894
spec 12796 274 12797
mp 23744 23745 23746
intro 23747
mp 23725 23742 23748
mp 23721 23749 3894
mp 117 23717 23750
= 2719 1040
imp 23752 89
all 23753
imp 23754 89
+ 1045 584
= 17 23756
imp 23757 89
all 23758
imp 23759 89
imp 23760 89
imp 23755 23761
imp 23762 89
imp 22241 273
imp 1034 23764
all 23765
all 23766
imp 23767 89
imp 23763 23768
imp 23769 89
imp 23770 89
all 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
spec 23774 1 3894
imp 804 23624
imp 1472 23778
all 23779
all 23780
imp 23781 89
imp 23610 23782
imp 23783 89
spec 23592 17 3894
mp 23610 3894 3894
= 274 22150
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
imp 22148 23791
imp 23792 89
= 127 22150
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
imp 22148 23798
imp 23799 89
imp 23793 23800
imp 9872 23801
= 274 764
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
imp 761 23807
imp 23808 89
imp 23690 23809
imp 1034 23810
all 23811
spec 23812 5 3894
spec 23802 1 23813
mp 1472 23814 3894
* 373 795
s 23816
= 7 23817
imp 23818 89
all 23819
imp 23820 89
* 1 23817
+ 23822 5
= 994 23823
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
imp 23821 23828
imp 23829 89
imp 23830 23793
imp 9872 23831
imp 22241 23690
imp 1034 23833
all 23834
spec 23835 5 3894
spec 23832 1 23836
mp 1472 23837 3894
mp 804 23838 3894
mp 23617 23815 23839
intro 23840
intro 23841
gen 23842
gen 23843
mp 23781 23786 23844
intro 23845
mp 23784 23785 23846
intro 23847
mp 23594 23777 23848
intro 23849
intro 23850
mp 23628 3894 3894
intro 23852
intro 23853
mp 23630 3894 23854
intro 23855
dne 23856
mp 23628 23851 23857
intro 23858
intro 23786
intro 23860
mp 23630 3894 23861
intro 23862
dne 23863
mp 23610 23859 23864
intro 23865
mp 23631 23866 3894
mp 23776 3894 23867
intro 23868
gen 23869
mp 23633 23751 23870
intro 23871
dne 23872
mp 23597 3894 23873
intro 23874
gen 23875
mp 23514 23584 23876
intro 23877
dne 23878
intro 23879
mp 23471 3894 3894
intro 23881
intro 23882
mp 23473 3894 23883
intro 23884
dne 23885
mp 23471 23880 23886
intro 23887
mp 23465 3894 3894
intro 23889
intro 23890
mp 23473 3894 23891
intro 23892
dne 23893
mp 23465 23888 23894
intro 23895
mp 23474 3894 3894
intro 23897
intro 23898
mp 23476 3894 23899
intro 23900
dne 23901
mp 23474 23896 23902
intro 23903
mp 235 3894 3894
intro 23905
intro 23906
mp 23476 3894 23907
intro 23908
dne 23909
mp 235 23904 23910
intro 23911
mp 23477 23912 3894
mp 23508 3894 23913
intro 23914
gen 23915
mp 23479 23495 23916
intro 23917
dne 23918
gen 23919
gen 23920
gen 23921
gen 23922
mp 788 23462 23923
intro 23924
imp 771 23624
imp 5614 23926
all 23927
all 23928
imp 23929 89
all 23930
imp 23931 89
imp 354 23932
all 23933
spec 23933 5 3894
spec 92 5 3894
mp 7736 23935 23936
intro 23937
= 169 633
imp 23939 89
all 23940
imp 23941 89
imp 23942 23926
all 23943
all 23944
imp 23945 89
all 23946
imp 23947 89
imp 495 23948
imp 23933 23949
all 23950
imp 258 723
all 23952
all 23953
imp 23954 89
all 23955
imp 23956 89
imp 10320 23957
ind 23933
= 0 266
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 264 23964
imp 23965 89
imp 21886 23966
imp 258 23967
all 23968
all 23969
spec 23955 0 3894
mp 23970 23971 22857
intro 23972
intro 23973
mp 23958 23959 23974
mp 354 3894 3894
imp 804 607
imp 5911 23977
all 23978
all 23979
imp 23980 89
all 23981
imp 23982 89
imp 22157 89
all 23984
imp 771 89
all 23986
imp 23987 89
= 795 266
imp 23989 89
all 23990
imp 23991 89
imp 23992 89
imp 264 23993
imp 23994 89
imp 23995 89
all 23996
imp 23997 89
all 23998
spec 410 274 3894
spec 23999 127 24000
spec 23988 5 24001
imp 22218 23697
imp 865 24003
all 24004
all 24005
imp 24006 89
all 24007
imp 24008 89
* 633 274
s 24010
= 169 24011
imp 24012 89
all 24013
imp 24014 89
* 1 24011
+ 24016 17
= 5 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24015 24022
imp 24023 89
imp 23809 23697
imp 755 24025
all 24026
all 24027
imp 24028 89
imp 24024 24029
imp 24030 89
imp 24031 89
all 24032
= 59 584
imp 24034 89
all 24035
imp 24036 89
imp 5753 24037
imp 235 24038
all 24039
* 635 584
s 24041
= 169 24042
imp 24043 89
all 24044
imp 24045 89
* 1 24042
+ 24047 17
= 5 24048
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
imp 24046 24053
imp 24054 89
= 584 797
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
imp 794 24060
imp 24061 89
= 112 797
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
imp 794 24067
imp 24068 89
imp 24062 24069
imp 1472 24070
all 24071
all 24072
imp 24073 89
imp 24055 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
imp 5753 24079
imp 24040 24080
imp 6027 24081
= 59 591
imp 24083 89
all 24084
imp 24085 89
imp 354 24086
imp 235 24087
all 24088
= 5 23297
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 23296 24094
imp 24095 89
= 591 22211
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
imp 22209 24101
imp 24102 89
= 112 22211
imp 24104 89
all 24105
imp 24106 89
imp 24107 89
imp 22209 24108
imp 24109 89
imp 24103 24110
imp 583 24111
all 24112
all 24113
imp 24114 89
imp 24096 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 12077 24120
imp 24089 24121
imp 6031 24122
all 24123
= 762 593
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
imp 590 24129
imp 24130 89
imp 24131 607
imp 583 24132
all 24133
all 24134
imp 24135 89
imp 579 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 354 24141
imp 572 24142
imp 565 24143
all 24144
all 24145
spec 623 5 3894
spec 24146 112 24147
spec 24124 17 24148
spec 24082 1 24149
mp 432 24150 3894
imp 7968 24037
imp 235 24152
spec 24153 1 3894
mp 235 24154 3894
imp 3248 108
imp 4381 24156
spec 125 1 3894
spec 124 112 24158
spec 24157 274 24159
mp 436 24160 3894
mp 10490 24161 3894
mp 12077 24155 24162
intro 24163
intro 24164
gen 24165
mp 443 24151 24166
= 3153 127
imp 24168 89
all 24169
imp 24170 89
imp 4113 108
imp 6631 24172
spec 124 584 24158
spec 24173 112 24174
* 633 591
s 24176
= 7 24177
imp 24178 89
all 24179
imp 24180 89
* 1 24177
+ 24182 5
= 762 24183
imp 24184 89
all 24185
imp 24186 89
imp 24187 89
imp 24181 24188
imp 24189 89
imp 24190 9154
imp 804 9172
all 24192
= 8 994
imp 24194 89
all 24195
imp 24196 89
imp 23285 24197
all 24198
all 24199
spec 628 584 3894
spec 24200 274 24201
spec 24193 17 24202
spec 24191 1 24203
mp 22157 24204 3894
mp 7968 24175 24205
mp 24171 24206 3894
mp 436 24167 24207
imp 22241 24069
imp 2680 24209
all 24210
all 24211
imp 24212 89
all 24213
imp 24214 89
spec 24213 1 3894
= 5 274
imp 24217 89
= 584 23398
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
imp 23397 24223
imp 24224 89
= 127 23398
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
imp 23397 24230
imp 24231 89
imp 24225 24232
imp 4208 24233
= 274 22211
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
imp 22209 24239
imp 24240 89
imp 24103 24241
imp 1069 24242
all 24243
spec 24244 5 3894
spec 24234 1 24245
mp 755 24246 3894
* 373 994
s 24248
= 7 24249
imp 24250 89
all 24251
imp 24252 89
* 1 24249
+ 24254 5
= 1135 24255
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
imp 24253 24260
imp 24261 89
imp 24262 24225
imp 4208 24263
imp 22265 24103
imp 1069 24265
all 24266
spec 24267 5 3894
spec 24264 1 24268
mp 755 24269 3894
mp 22218 24270 3894
mp 23809 24247 24271
intro 24272
spec 22357 274 22358
spec 22364 274 22365
mp 865 24275 3894
mp 15212 24274 24276
mp 24218 24277 3894
mp 755 24273 24278
mp 23697 3894 24279
intro 24280
* 6 762
s 24282
= 169 24283
imp 24284 89
all 24285
imp 24286 89
* 1 24283
+ 24288 17
= 127 24289
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
imp 24287 24294
imp 24295 89
subst 5138 5 274 3894 5223
* 861 795
s 24298
= 7 24299
imp 24300 89
all 24301
imp 24302 89
* 1 24299
+ 24304 5
= 994 24305
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
imp 24303 24310
imp 24311 89
* 1038 762
s 24313
= 7 24314
imp 24315 89
all 24316
imp 24317 89
* 1 24314
+ 24319 5
= 127 24320
imp 24321 89
all 24322
imp 24323 89
imp 24324 89
imp 24318 24325
imp 24326 89
= 634 24299
imp 24328 89
all 24329
imp 24330 89
+ 24304 127
= 994 24332
imp 24333 89
all 24334
imp 24335 89
imp 24336 89
imp 24331 24337
imp 24338 89
* 1038 994
s 24340
= 1002 24341
imp 24342 89
all 24343
imp 24344 89
* 1 24341
+ 24346 274
= 1135 24347
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
imp 24345 24352
imp 24353 89
= 7 24341
imp 24355 89
all 24356
imp 24357 89
+ 24346 5
= 1135 24359
imp 24360 89
all 24361
imp 24362 89
imp 24363 89
imp 24358 24364
imp 24365 89
imp 24366 8167
imp 24354 24367
* 1003 1135
s 24369
= 169 24370
imp 24371 89
all 24372
imp 24373 89
* 1 24370
+ 24375 17
= 1256 24376
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
imp 24374 24381
imp 24382 89
= 7 24370
imp 24384 89
all 24385
imp 24386 89
+ 24375 5
= 1256 24388
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
imp 24387 24393
imp 24394 89
imp 24395 104
imp 24383 24396
all 24397
* 373 1256
s 24399
= 169 24400
imp 24401 89
all 24402
imp 24403 89
* 1 24400
+ 24405 17
= 1219 24406
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
imp 24404 24411
imp 24412 89
= 7 24400
imp 24414 89
all 24415
imp 24416 89
+ 24405 5
= 1219 24418
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
imp 24417 24423
imp 24424 89
imp 24425 104
imp 24413 24426
all 24427
all 24428
= 1248 534
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
imp 532 24434
imp 24435 89
= 1248 689
imp 24437 89
all 24438
imp 24439 89
imp 24440 89
imp 688 24441
imp 24442 89
imp 24443 104
imp 24436 24444
all 24445
all 24446
all 24447
spec 702 795 3894
spec 24448 762 24449
spec 24429 274 24450
spec 24398 112 24451
spec 24368 1 24452
mp 24339 24453 3894
mp 24312 24454 3894
subst 24327 112 1 24455 3894
intro 24456
* 6 994
s 24458
= 169 24459
imp 24460 89
all 24461
imp 24462 89
* 1 24459
+ 24464 17
= 1135 24465
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
imp 24463 24470
imp 24471 89
subst 20752 274 5 24297 20812
subst 24472 5 274 24473 3894
mp 24312 24457 24474
subst 24296 274 5 24297 24475
mp 23697 3894 24476
intro 24477
mp 24218 24281 24478
intro 24479
dne 24480
intro 24481
intro 24482
gen 24483
gen 24484
mp 24006 24216 24485
intro 24486
intro 24487
mp 24028 3894 3894
intro 24489
intro 24490
mp 24030 3894 24491
intro 24492
dne 24493
mp 24028 24488 24494
intro 24495
mp 24024 3894 3894
intro 24497
intro 24498
mp 24030 3894 24499
intro 24500
dne 24501
mp 24024 24496 24502
intro 24503
mp 24031 24504 3894
mp 24215 3894 24505
intro 24506
gen 24507
mp 24033 24208 24508
intro 24509
dne 24510
mp 24009 3894 24511
intro 24512
gen 24513
mp 23985 24002 24514
intro 24515
dne 24516
mp 23983 3894 24517
intro 24518
gen 24519
mp 23931 23976 24520
intro 24521
dne 24522
intro 24523
= 25 168
imp 24525 89
all 24526
imp 24527 89
imp 186 108
imp 24528 24529
spec 124 193 24158
spec 24530 17 24531
spec 102 1 3894
mp 102 24532 24533
mp 495 24534 3894
mp 354 24524 24535
intro 24536
intro 24537
gen 24538
mp 23951 23975 24539
mp 23934 23938 24540
intro 24541
intro 24542
intro 24543
gen 24544
gen 24545
gen 24546
gen 24547
mp 736 23925 24548
intro 24549
+ 542 5
= 24551 274
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
imp 688 24556
imp 24557 89
+ 542 17
= 24559 274
imp 24560 89
all 24561
imp 24562 89
imp 24563 89
imp 532 24564
imp 24565 89
= 737 24011
imp 24567 89
all 24568
imp 24569 89
* 24011 1
+ 24571 112
= 24572 584
imp 24573 89
all 24574
imp 24575 89
imp 24576 89
imp 24570 24577
imp 24578 89
= 7 24011
imp 24580 89
all 24581
imp 24582 89
+ 24571 5
= 24584 584
imp 24585 89
all 24586
imp 24587 89
imp 24588 89
imp 24583 24589
imp 24590 89
imp 24591 5187
imp 24579 24592
* 24042 1
+ 24594 17
= 24595 591
imp 24596 89
all 24597
imp 24598 89
imp 24599 89
imp 24046 24600
imp 24601 89
= 7 24042
imp 24603 89
all 24604
imp 24605 89
+ 24594 5
= 24607 591
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
imp 24606 24612
imp 24613 89
imp 24614 104
imp 24602 24615
all 24616
= 659 762
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
imp 658 24622
imp 24623 89
= 379 762
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
imp 377 24629
imp 24630 89
imp 24631 104
imp 24624 24632
all 24633
all 24634
spec 678 127 3894
spec 24635 259 24636
spec 24617 5 24637
spec 24593 1 24638
+ 24016 5
= 584 24640
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 24583 24645
imp 24646 89
imp 24647 24591
* 586 1
+ 24649 5
= 24650 591
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
imp 590 24655
imp 24656 89
imp 600 24657
all 24658
= 762 266
imp 24660 89
all 24661
imp 24662 89
imp 24663 89
imp 264 24664
imp 24665 89
= 393 762
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
imp 264 24671
imp 24672 89
imp 24666 24673
all 24674
all 24675
spec 683 127 3894
spec 24676 112 24677
spec 24659 17 24678
spec 24648 5 24679
mp 541 24680 3894
mp 24566 24639 24681
spec 24648 1 24679
mp 696 24683 3894
mp 24558 24682 24684
intro 24685
intro 24686
gen 24687
gen 24688
gen 24689
gen 24690
gen 24691
mp 703 24550 24692
intro 24693
mp 264 3894 3894
intro 24695
intro 24696
mp 272 3894 24697
intro 24698
dne 24699
mp 264 3894 24700
mp 270 3894 3894
intro 24702
intro 24703
mp 272 3894 24704
intro 24705
dne 24706
spec 24561 1 3894
* 500 5
+ 24709 17
= 24710 1
subst 12065 127 266 3894 12087
= 24710 42
= 542 533
spec 66 260 3894
spec 24714 1 24715
refl 393
law 24717
subst 24713 392 265 24716 24718
subst 24711 266 127 24712 24719
mp 394 24708 24720
intro 24721
mp 24563 3894 24722
intro 24723
gen 24724
mp 269 24707 24725
intro 24726
dne 24727
mp 397 24701 24728
intro 24729
intro 24730
gen 24731
gen 24732
gen 24733
gen 24734
mp 684 24694 24735
intro 24736
imp 645 89
all 24738
+ 640 17
= 641 24740
= 3931 4355
imp 24742 17270
spec 20905 17 20906
spec 24743 640 24744
+ 9685 127
= 24746 1
+ 17731 112
+ 9685 112
= 24748 24749
imp 354 5187
imp 121 24751
spec 214 5 3894
spec 24752 1 24753
= 737 635
imp 24755 89
all 24756
imp 24757 89
+ 1476 112
= 24759 584
+ 17731 127
= 24761 584
imp 24762 204
imp 24760 24763
imp 16221 24764
+ 1073 127
= 24766 591
+ 18622 274
= 24768 591
imp 24769 204
imp 24767 24770
imp 16321 24771
all 24772
= 2719 1003
imp 24774 89
all 24775
imp 24776 89
+ 1039 274
= 24778 762
+ 18471 17
= 24780 762
imp 24781 204
imp 24779 24782
imp 24777 24783
all 24784
all 24785
+ 1004 112
= 24787 795
* 1003 1
+ 24789 17
= 24790 795
imp 24791 204
imp 24788 24792
imp 16606 24793
all 24794
all 24795
all 24796
= 641 994
= 644 994
imp 24799 204
imp 24798 24800
imp 639 24801
all 24802
all 24803
all 24804
all 24805
spec 653 274 3894
spec 24806 127 24807
spec 24797 17 24808
spec 24786 112 24809
spec 24773 1 24810
spec 24765 5 24811
mp 24758 24812 3894
mp 645 24813 3894
mp 642 24814 3894
mp 108 24754 24815
= 24746 584
= 24748 584
imp 24818 354
imp 24817 24819
imp 12312 24820
+ 1073 274
= 24822 591
+ 18622 127
= 24824 591
imp 24825 204
imp 24823 24826
imp 12405 24827
all 24828
+ 1039 584
= 24830 762
imp 24831 24782
imp 16513 24832
all 24833
all 24834
spec 24797 112 24808
spec 24835 17 24836
spec 24829 5 24837
spec 24821 1 24838
mp 639 24839 3894
mp 642 24840 3894
mp 645 24841 3894
mp 204 24816 24842
subst 5138 5 1 24843 5223
subst 5227 1 5 24844 5339
refl 24740
law 24846
subst 24750 5 1 24845 24847
= 1 24759
refl 644
law 24850
subst 24849 644 274 3894 24851
subst 10653 644 24740 24848 24852
subst 24747 274 24740 24853 3894
mp 24741 24745 24854
mp 9585 3894 24855
intro 24856
gen 24857
mp 24739 3894 24858
intro 24859
dne 24860
mp 37 3894 24861
intro 24862
gen 24863
mp 662 3894 24864
intro 24865
dne 24866
intro 24867
mp 670 3894 3894
intro 24869
intro 24870
mp 672 3894 24871
intro 24872
dne 24873
mp 670 24868 24874
intro 24875
mp 377 3894 3894
intro 24877
intro 24878
mp 672 3894 24879
intro 24880
dne 24881
mp 377 24876 24882
intro 24883
mp 673 24884 3894
intro 24885
mp 663 3894 3894
intro 24887
intro 24888
mp 665 3894 24889
intro 24890
dne 24891
mp 663 24886 24892
intro 24893
mp 658 3894 3894
intro 24895
intro 24896
mp 665 3894 24897
intro 24898
dne 24899
mp 658 24894 24900
intro 24901
mp 666 24902 3894
intro 24903
intro 24904
gen 24905
gen 24906
gen 24907
gen 24908
mp 679 24737 24909
intro 24910
s 24746
+ 24912 1
= 24913 24746
imp 24914 89
all 24915
imp 24916 89
spec 181 641 3894
+ 24759 1
= 24919 24746
imp 24920 89
all 24921
imp 24922 89
= 24913 24759
imp 24924 89
all 24925
imp 24926 89
+ 10039 274
s 24928
+ 24929 1
+ 8907 127
= 24930 24931
imp 24932 89
all 24933
imp 24934 89
+ 24931 1
= 24936 5
imp 24937 89
all 24938
imp 24939 89
= 24930 5
imp 24941 89
all 24942
imp 24943 89
imp 24940 24944
imp 24935 24945
* 1038 127
+ 24947 584
s 24948
+ 24949 1
= 24950 17
imp 24951 89
all 24952
imp 24953 89
= 24950 5
imp 24955 89
all 24956
imp 24957 89
imp 108 24958
imp 24954 24959
all 24960
s 641
spec 125 24962 3894
spec 24961 644 24963
spec 24946 641 24964
+ 9685 635
+ 24966 1
= 24967 24759
imp 24968 89
all 24969
imp 24970 89
= 24913 24966
imp 24972 89
all 24973
imp 24974 89
+ 10039 861
= 24930 24976
imp 24977 89
all 24978
imp 24979 89
+ 24976 1
= 24981 5
imp 24982 89
all 24983
imp 24984 89
imp 24985 24944
imp 24980 24986
+ 640 633
spec 24961 24988 24963
spec 24987 644 24989
+ 9685 633
+ 24991 1
= 24992 24966
imp 24993 89
all 24994
imp 24995 89
= 24913 24991
imp 24997 89
all 24998
imp 24999 89
+ 10039 635
= 24930 25001
imp 25002 89
all 25003
imp 25004 89
+ 25001 1
= 25006 5
imp 25007 89
all 25008
imp 25009 89
imp 25010 24944
imp 25005 25011
+ 640 373
spec 24961 25013 24963
spec 25012 24988 25014
= 24962 25013
= 24912 1
imp 25017 24944
spec 110 24962 3894
spec 25018 25013 25019
= 1 24991
addS 640 112
law 25022
refl 25013
law 25024
subst 25021 25013 24962 25023 25025
mp 25016 25020 25026
mp 25000 25015 25027
+ 9685 1
= 25029 9685
imp 25030 89
all 25031
imp 25032 89
+ 10039 1
= 25034 10039
imp 25035 89
all 25036
imp 25037 89
+ 10039 5
= 25006 25039
imp 25040 89
all 25041
imp 25042 89
imp 12924 25043
imp 25038 25044
+ 24947 1
= 25046 24947
imp 25047 89
all 25048
imp 25049 89
+ 24947 17
+ 25051 1
+ 24947 5
= 25052 25053
imp 25054 89
all 25055
imp 25056 89
imp 108 25057
imp 25050 25058
all 25059
+ 22529 1
= 25061 112
imp 25062 89
all 25063
imp 25064 89
+ 22529 17
+ 25066 1
= 25067 135
imp 25068 89
all 25069
imp 25070 89
imp 108 25071
imp 25065 25072
all 25073
all 25074
spec 144 640 3894
spec 25075 640 25076
spec 25060 373 25077
spec 25045 633 25078
spec 92 640 3894
mp 25033 25079 25080
mp 639 25081 3894
mp 24996 25028 25082
mp 24975 24990 25083
+ 1476 1
= 25085 24759
imp 25086 89
all 25087
imp 25088 89
= 24967 1476
imp 25090 89
all 25091
imp 25092 89
= 24981 8907
imp 25094 89
all 25095
imp 25096 89
= 8908 5
imp 25098 89
all 25099
imp 25100 89
imp 25101 24985
imp 25097 25102
+ 24947 1038
+ 25104 1
= 25105 17
imp 25106 89
all 25107
imp 25108 89
= 25105 5
imp 25110 89
all 25111
imp 25112 89
imp 108 25113
imp 25109 25114
all 25115
spec 125 24988 3894
spec 25116 643 25117
spec 25103 644 25118
* 635 168
+ 25120 1
= 25121 1476
imp 25122 89
all 25123
imp 25124 89
= 24967 25120
imp 25126 89
all 25127
imp 25128 89
* 861 373
= 24981 25130
imp 25131 89
all 25132
imp 25133 89
+ 25130 1
= 25135 5
imp 25136 89
all 25137
imp 25138 89
imp 25139 24985
imp 25134 25140
* 633 6
spec 25116 25142 25117
spec 25141 643 25143
= 24988 25142
= 24966 1
imp 25146 24985
spec 110 24988 3894
spec 25147 25142 25148
= 1 25120
mulS 633 5
law 25151
refl 25142
law 25153
subst 25150 25142 24988 25152 25154
mp 25145 25149 25155
mp 25129 25144 25156
= 25135 1073
imp 25158 89
all 25159
imp 25160 89
imp 3635 25161
imp 10038 25162
= 1197 1038
imp 25164 89
all 25165
imp 25166 89
= 8918 1039
imp 25168 89
all 25169
imp 25170 89
imp 108 25171
imp 25167 25172
all 25173
* 1003 17
+ 25175 1
= 25176 148
imp 25177 89
all 25178
imp 25179 89
imp 108 25180
imp 6403 25181
all 25182
all 25183
spec 157 633 3894
spec 25184 633 25185
spec 25174 6 25186
spec 25163 1 25187
mp 10034 25188 10072
mp 186 25189 3894
mp 25125 25157 25190
mp 25093 25119 25191
= 644 644
spec 25087 17 3894
mp 25193 25194 24851
intro 25195
mp 25089 25192 25196
mp 24971 25084 25197
mp 24927 24965 25198
= 644 641
= 24759 1
imp 25201 24940
spec 110 644 3894
spec 25202 641 25203
= 1 24746
refl 641
law 25206
subst 25205 641 274 3894 25207
subst 25201 274 641 25208 3894
mp 25200 25204 25209
mp 24923 25199 25210
mp 24917 24918 25211
intro 25212
mp 186 25213 21410
intro 25214
dne 25215
intro 25216
intro 25217
intro 25218
gen 25219
gen 25220
gen 25221
gen 25222
gen 25223
gen 25224
mp 654 24911 25225
intro 25226
imp 5227 89
spec 210 1 3894
spec 209 5 25229
mp 204 25230 15518
subst 5227 1 5 3894 5339
mp 104 8998 25232
mp 108 3894 25233
intro 25234
mp 25228 25231 25235
intro 25236
gen 25237
gen 25238
mp 632 25227 25239
intro 25240
+ 5 265
= 25242 127
spec 4379 265 3894
* 5 500
+ 17 25245
= 25246 1
= 25 42
spec 15 5 3894
spec 25248 265 25249
subst 25247 266 127 24712 25250
mp 25243 25244 25251
intro 25252
mp 4381 3894 25253
intro 25254
gen 25255
mp 269 24707 25256
intro 25257
dne 25258
intro 25259
gen 25260
gen 25261
gen 25262
gen 25263
mp 629 25241 25264
intro 25265
* 6 274
s 25267
* 25268 1
* 24011 17
s 25270
= 25269 25271
imp 25272 89
all 25273
imp 25274 89
imp 3061 25275
all 25276
imp 25277 89
all 25278
imp 204 440
imp 235 25280
all 25281
* 6 584
s 25283
* 25284 1
* 22144 17
s 25286
= 25285 25287
imp 25288 89
all 25289
imp 25290 89
imp 495 25291
all 25292
imp 25293 89
all 25294
imp 25295 89
imp 25282 25296
imp 432 25297
spec 514 17 3894
spec 25298 5 25299
mp 565 25300 3894
mp 572 25301 3894
+ 24016 112
= 5 25303
imp 25304 89
all 25305
imp 25306 89
imp 25307 89
imp 24570 25308
imp 25309 89
imp 771 23697
imp 755 25311
all 25312
all 25313
imp 25314 89
imp 25310 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
s 24709
* 499 274
+ 25322 17
* 25321 25323
+ 274 25324
= 25325 534
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
imp 532 25330
imp 25331 89
* 24042 112
s 25333
* 24041 591
+ 25335 127
* 25334 25336
+ 591 25337
= 25338 593
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
imp 590 25343
imp 25344 89
imp 600 25345
imp 583 25346
all 25347
all 25348
imp 25349 89
imp 25332 25350
imp 25351 89
s 392
* 259 127
+ 25354 5
* 25353 25355
+ 127 25356
spec 25318 25357 3894
= 25 499
imp 25359 89
all 25360
imp 25361 89
imp 121 22363
spec 175 5 3894
spec 25363 259 25364
= 128 499
imp 25366 89
all 25367
imp 25368 89
imp 3248 121
imp 16141 25370
imp 108 707
imp 5619 25372
all 25373
spec 125 5 3894
spec 25374 112 25375
spec 25371 259 25376
mp 15945 25377 3894
+ 22049 1
= 25379 499
imp 25380 89
all 25381
imp 25382 89
= 128 22049
imp 25384 89
all 25385
imp 25386 89
* 51 274
= 2355 25388
imp 25389 89
all 25390
imp 25391 89
+ 25388 1
= 25393 5
imp 25394 89
all 25395
imp 25396 89
imp 25397 3248
imp 25392 25398
= 1204 17
imp 25400 89
all 25401
imp 25402 89
imp 108 3309
imp 25403 25404
all 25405
spec 125 112 3894
spec 25406 10210 25407
spec 25399 259 25408
= 112 10210
imp 8167 3248
spec 110 112 3894
spec 25411 10210 25412
= 1 22049
spec 56 112 3894
refl 10210
law 25416
subst 25414 10210 112 25415 25417
mp 25410 25413 25418
mp 25387 25409 25419
= 25393 640
imp 25421 89
all 25422
imp 25423 89
imp 3248 25424
imp 17597 25425
= 231 635
imp 25427 89
all 25428
imp 25429 89
+ 8835 1
= 25431 1476
imp 25432 89
all 25433
imp 25434 89
imp 108 25435
imp 25430 25436
all 25437
= 25431 148
imp 25439 89
all 25440
imp 25441 89
imp 108 25442
imp 565 25443
all 25444
all 25445
spec 157 51 3894
spec 25446 168 25447
spec 25438 112 25448
spec 25426 112 25449
mp 17593 25450 17606
spec 92 112 3894
mp 16713 25451 25452
mp 25383 25420 25453
mp 25369 25378 25454
mp 25362 25365 25455
mp 532 3894 25456
* 1 25355
+ 25458 127
* 25459 260
+ 25460 5
= 25357 25461
spec 25327 25459 3894
s 542
* 25464 25323
+ 274 25465
* 1 25323
+ 25467 274
* 25468 500
+ 25469 17
= 25466 25470
s 24571
* 24010 584
+ 25473 5
* 25472 25474
+ 584 25475
* 1 25474
+ 25477 584
* 25478 24011
+ 25479 5
= 25476 25480
all 25481
s 24594
* 24041 17
+ 25484 5
* 25483 25485
+ 17 25486
* 1 25485
+ 25488 17
* 25489 24042
+ 25490 5
= 25487 25491
all 25492
all 25493
spec 527 259 3894
spec 25494 127 25495
spec 25482 5 25496
spec 25471 1 25497
mp 25462 25463 25498
intro 25499
mp 25329 25457 25500
intro 25501
mp 25332 3894 25502
= 24649 25337
imp 25504 89
all 25505
imp 25506 89
* 23260 1
= 25508 5
imp 25509 89
all 25510
imp 25511 89
= 7364 23297
imp 25513 89
all 25514
imp 25515 89
imp 25516 89
imp 23296 25517
imp 25518 89
imp 25512 25519
imp 23304 25520
+ 25473 112
* 25271 25522
= 169 23306
imp 25524 89
all 25525
imp 25526 89
+ 23311 17
= 795 25528
imp 25529 89
all 25530
imp 25531 89
imp 25532 89
imp 25527 25533
imp 25534 89
* 23306 1
= 25536 5
imp 25537 89
all 25538
imp 25539 89
+ 795 5
= 25541 25528
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 25527 25546
imp 25547 89
imp 25540 25548
imp 25535 25549
all 25550
= 169 23817
imp 25552 89
all 25553
imp 25554 89
+ 23822 17
= 994 25556
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 25555 25561
imp 25562 89
* 23817 1
= 25564 5
imp 25565 89
all 25566
imp 25567 89
+ 994 5
= 25569 25556
imp 25570 89
all 25571
imp 25572 89
imp 25573 89
imp 25555 25574
imp 25575 89
imp 25568 25576
imp 25563 25577
all 25578
all 25579
= 1135 534
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
imp 532 25585
imp 25586 89
+ 1135 5
= 25588 534
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
imp 532 25593
imp 25594 89
imp 546 25595
imp 25587 25596
all 25597
all 25598
all 25599
spec 560 584 3894
spec 25600 274 25601
spec 25580 5 25602
spec 25551 1 25603
spec 25521 25523 25604
mp 600 25605 3894
= 24649 25334
imp 25607 89
all 25608
imp 25609 89
* 861 591
s 25611
* 25612 127
s 25613
= 25508 25614
imp 25615 89
all 25616
imp 25617 89
* 25614 5
= 25508 25619
imp 25620 89
all 25621
imp 25622 89
imp 25618 25623
= 25536 17
imp 25625 89
all 25626
imp 25627 89
= 25536 69
imp 25629 89
all 25630
imp 25631 89
imp 25628 25632
all 25633
spec 339 25268 3894
spec 25634 25271 25635
spec 25624 25522 25636
* 6 591
s 25638
* 25639 1
= 25640 25614
imp 25641 89
all 25642
imp 25643 89
imp 3304 25644
spec 25645 5 3894
mp 583 25646 3894
mp 25610 25637 25647
mp 25507 25606 25648
intro 25649
intro 25650
gen 25651
gen 25652
mp 25349 25503 25653
intro 25654
mp 25352 25358 25655
intro 25656
mp 25320 3894 25657
intro 25658
gen 25659
mp 25279 25302 25660
intro 25661
dne 25662
intro 25663
intro 25664
intro 25665
gen 25666
gen 25667
gen 25668
gen 25669
mp 624 25266 25670
intro 25671
mp 532 3894 3894
intro 25673
intro 25674
mp 540 3894 25675
intro 25676
dne 25677
mp 532 3894 25678
mp 538 3894 3894
intro 25680
intro 25681
mp 540 3894 25682
intro 25683
dne 25684
+ 584 17
= 25686 25303
imp 25687 89
all 25688
imp 25689 89
= 24571 17
imp 25691 89
all 25692
+ 24047 127
= 1567 25694
imp 25695 89
all 25696
imp 25697 89
* 8 24011
+ 25699 112
= 25686 25700
spec 25696 8 3894
* 18 24042
+ 25703 127
= 4355 25704
* 5 24011
+ 25706 112
subst 20639 584 25707 3894 20748
* 17 24042
+ 25709 127
+ 25710 1
= 25711 25704
* 24042 5
= 1 25713
refl 24571
law 25715
subst 25714 24571 17 3894 25716
subst 9587 17 24571 25717 9595
+ 25710 25713
= 25719 1
* 1 18861
+ 275 112
+ 18862 25722
+ 5 25723
+ 8449 25724
+ 25721 25725
+ 1 25726
= 1 25704
= 25704 1
+ 18862 275
+ 5 25730
+ 8449 25731
+ 25721 25732
+ 1 25733
+ 25734 112
+ 18881 8168
+ 17 25736
+ 2570 25737
+ 20039 25738
+ 5 25739
+ 25740 127
= 25741 1
+ 25733 112
+ 1 25743
+ 25739 127
+ 5 25745
= 25746 8
= 25745 1
+ 25732 112
+ 25721 25749
+ 25738 127
+ 20039 25751
+ 20039 1
= 25752 25753
= 25751 1
+ 25731 112
+ 8449 25756
+ 25737 127
+ 2570 25758
+ 2570 1
= 25759 25760
= 25758 1
+ 25730 112
+ 5 25763
+ 25736 127
+ 17 25765
= 25766 25
+ 25736 1
+ 8168 1
+ 18881 25769
= 25768 25770
+ 19011 5
+ 25772 1
+ 19011 8
= 25773 25774
all 25775
spec 23 18862 3894
spec 25776 275 25777
spec 25771 112 25778
refl 25764
law 25780
subst 25767 25763 25723 25779 25781
+ 25737 1
+ 17 25768
= 25783 25784
spec 12740 25730 12741
spec 25785 112 25786
subst 25762 25764 25724 25782 25787
refl 25757
law 25789
subst 25761 25756 25724 25788 25790
+ 25738 1
+ 2570 25783
= 25792 25793
+ 13058 5
+ 25795 1
+ 13058 8
= 25796 25797
all 25798
spec 23 8449 3894
spec 25799 25731 25800
spec 25794 112 25801
subst 25755 25757 25725 25791 25802
refl 25750
law 25804
subst 25754 25749 25725 25803 25805
+ 25739 1
+ 20039 25792
= 25807 25808
+ 20046 5
+ 25810 1
+ 20046 8
= 25811 25812
all 25813
spec 23 25721 3894
spec 25814 25732 25815
spec 25809 112 25816
subst 25748 25750 25726 25806 25817
refl 25744
law 25819
subst 25747 25743 25726 25818 25820
+ 25740 1
+ 5 25807
= 25822 25823
spec 22 25733 12211
spec 25824 112 25825
subst 25742 25744 25727 25821 25826
= 25704 3931
= 25703 1
+ 18861 274
+ 51 25830
* 13 25831
+ 18854 584
+ 51 25833
* 10141 25834
= 25835 1
+ 25721 8449
+ 1 25837
+ 25838 25731
+ 20039 2570
+ 5 25840
+ 25841 25737
= 25842 1
+ 25837 25731
+ 1 25844
+ 25840 25737
+ 5 25846
= 25847 8
+ 25840 1
+ 20039 25760
= 25849 25850
spec 25814 8449 25815
spec 25851 25731 25852
refl 25845
law 25854
subst 25848 25844 25733 25853 25855
+ 25841 1
+ 5 25849
= 25857 25858
spec 22 25837 12211
spec 25859 25731 25860
subst 25843 25845 25734 25856 25861
* 1 25831
* 5 25831
+ 25863 25864
* 5 25834
* 17 25834
+ 25866 25867
= 25868 1
+ 25838 25864
+ 25841 25867
= 25871 25857
= 25867 1
* 5 25830
+ 11653 25874
* 17 25833
+ 12103 25876
= 25877 1
+ 5 25874
+ 17 25876
= 25880 25
+ 18854 1
* 17 25882
+ 18881 70
= 25883 25884
spec 12768 18861 12769
spec 25885 274 25886
refl 25879
law 25888
subst 25881 25874 25730 25887 25889
+ 1 25876
= 25877 25891
refl 25875
law 25893
subst 25892 11653 5 12761 25894
subst 25878 25879 25731 25890 25895
spec 12767 25830 12770
subst 25873 25875 25731 25896 25897
refl 25870
law 25899
subst 25872 25864 25731 25898 25900
+ 1 25867
= 25868 25902
= 25866 1
* 1 25830
+ 52 25905
* 5 25833
+ 11653 25907
= 25908 1
+ 1 25905
+ 5 25907
= 25911 8
* 5 25882
+ 20039 59
= 25913 25914
spec 73 18861 11664
spec 25915 274 25916
refl 25910
law 25918
subst 25912 25905 25837 25917 25919
+ 1 25907
= 25908 25921
refl 25906
law 25923
subst 25922 52 1 11657 25924
subst 25909 25910 25838 25920 25925
spec 11663 25830 11665
subst 25904 25906 25838 25926 25927
refl 25865
law 25929
subst 25903 25863 25838 25928 25930
subst 25869 25870 25839 25901 25931
* 10141 1
+ 59 70
= 25933 25934
spec 79 5 12171
spec 25935 25831 25936
subst 25836 25865 25839 25932 25937
subst 25836 25839 25734 25862 25938
* 13 24011
* 10141 24042
= 25941 25933
= 24042 1
+ 25830 51
+ 25833 51
= 25945 1
+ 18861 7614
+ 18854 231
+ 51 25882
= 25948 25949
+ 18883 8
+ 18883 1
+ 5 25952
= 25951 25953
all 25954
spec 34 18861 3894
spec 25955 51 25956
spec 25950 274 25957
+ 18861 4029
+ 18854 2411
= 25960 25882
refl 25959
law 25962
subst 25961 4029 7614 7619 25963
+ 25833 1
+ 18854 1204
= 25965 25966
+ 18883 5
+ 25968 1
= 25969 25951
all 25970
spec 23 18861 3894
spec 25971 274 25972
spec 25967 51 25973
subst 25946 25959 25947 25964 25974
subst 25946 25947 25831 25958 25975
s 25830
= 1 25945
+ 25830 0
s 25979
+ 25833 0
s 25981
= 25982 193
add0 25830
law 25984
refl 25980
law 25986
subst 25983 25979 25830 25985 25987
addS 25830 0
law 25989
subst 25946 25980 25977 25988 25990
refl 25944
law 25992
subst 25978 25944 25977 25991 25993
= 24042 193
= 24041 1
* 4336 274
* 7614 584
= 25998 1
+ 274 18861
spec 7617 18861 7618
+ 25388 18861
+ 15134 18854
+ 1 18854
= 26003 26004
spec 56 274 3894
refl 26002
law 26007
subst 26005 25388 274 26006 26008
= 19994 19996
spec 8857 127 8858
spec 26010 274 26011
subst 25999 26002 26000 26009 26012
subst 25999 26000 25830 26001 26013
= 24041 9494
spec 20440 51 20441
= 1 4029
= 4029 1
= 7625 193
add0 127
law 26020
refl 8869
law 26022
subst 26019 8868 127 26021 26023
addS 127 0
law 26025
subst 26018 8869 633 26024 26026
refl 3943
law 26028
subst 26017 3943 633 26027 26029
subst 6691 3943 4336 26016 26030
refl 24010
law 26032
subst 26015 633 4336 26031 26033
subst 25996 25997 25830 26014 26034
refl 24011
law 26036
subst 25995 24010 25830 26035 26037
subst 25943 25977 25944 25994 26038
subst 25943 25944 25831 25976 26039
refl 25940
law 26041
subst 25942 24011 25831 26040 26042
= 25703 24047
spec 25248 1 25249
refl 25699
law 26046
subst 26044 8 13 26045 26047
subst 25829 25940 25832 26043 26048
subst 25829 25832 25734 25939 26049
refl 25700
law 26051
subst 25828 25699 25734 26050 26052
subst 25729 25735 25727 25827 26053
subst 25728 25700 25727 26054 26052
+ 25724 25838
+ 8168 127
+ 18881 26057
+ 17 26058
+ 26059 25841
= 26060 1
+ 8449 25723
+ 25721 26062
+ 1 26063
+ 5 26064
+ 2570 26058
+ 20039 26066
+ 5 26067
+ 17 26068
= 26069 1
+ 5 26063
+ 1 26071
+ 17 26067
+ 5 26073
= 26074 8
= 26073 1
+ 5 26062
+ 25721 26077
+ 17 26066
+ 20039 26079
= 26080 25753
+ 17 25760
+ 2570 25
= 26082 26083
+ 5 113
= 12738 26085
all 26086
spec 34 5 3894
spec 26087 8449 26088
spec 26084 25723 26089
refl 26078
law 26091
subst 26081 26077 25725 26090 26092
+ 17 25753
+ 20039 25
= 26094 26095
spec 26087 25721 26088
spec 26096 26062 26097
subst 26076 26078 25726 26093 26098
refl 26072
law 26100
subst 26075 26071 25726 26099 26101
spec 26087 1 26088
spec 32 26063 26103
subst 26070 26072 25727 26102 26104
+ 25723 25838
+ 5 26106
+ 26058 25841
+ 17 26108
= 26109 25
= 26108 1
+ 8449 25722
+ 25721 26112
+ 1 26113
+ 18862 26114
+ 2570 26057
+ 20039 26116
+ 5 26117
+ 18881 26118
= 26119 1
+ 18862 26113
+ 1 26121
+ 18881 26117
+ 5 26123
= 26124 8
= 26123 1
+ 18862 26112
+ 25721 26127
+ 18881 26116
+ 20039 26129
= 26130 25753
+ 18881 25760
+ 18881 1
+ 2570 26133
= 26132 26134
+ 19011 1
+ 5 26136
= 25774 26137
all 26138
spec 34 18862 3894
spec 26139 8449 26140
spec 26135 25722 26141
refl 26128
law 26143
subst 26131 26127 26062 26142 26144
+ 18881 25753
+ 20039 26133
= 26146 26147
spec 26139 25721 26140
spec 26148 26112 26149
subst 26126 26128 26063 26145 26150
refl 26122
law 26152
subst 26125 26121 26063 26151 26153
+ 18881 8
+ 5 26133
= 26155 26156
spec 26139 1 26140
spec 26157 26113 26158
subst 26120 26122 26064 26154 26159
+ 25722 25838
+ 18862 26161
+ 26057 25841
+ 18881 26163
= 26164 26133
= 26163 1
+ 8449 112
+ 25721 26167
+ 1 26168
+ 275 26169
+ 2570 127
+ 20039 26171
+ 5 26172
+ 8168 26173
= 26174 1
+ 275 26168
+ 1 26176
+ 8168 26172
+ 5 26178
= 26179 8
= 26178 1
+ 275 26167
+ 25721 26182
+ 8168 26171
+ 20039 26184
= 26185 25753
+ 8168 25760
+ 2570 25769
= 26187 26188
+ 8264 8
+ 5 18393
= 26190 26191
all 26192
spec 34 275 3894
spec 26193 8449 26194
spec 26189 112 26195
refl 26183
law 26197
subst 26186 26182 26112 26196 26198
+ 8168 25753
+ 20039 25769
= 26200 26201
spec 26193 25721 26194
spec 26202 26167 26203
subst 26181 26183 26113 26199 26204
refl 26177
law 26206
subst 26180 26176 26113 26205 26207
+ 8168 8
+ 5 25769
= 26209 26210
spec 26193 1 26194
spec 26211 26168 26212
subst 26175 26177 26114 26208 26213
+ 112 25838
+ 275 26215
+ 127 25841
+ 8168 26217
= 26218 25769
= 26217 1
+ 112 25837
+ 1 26221
+ 127 25840
+ 5 26223
= 26224 8
= 26223 1
+ 112 8449
+ 25721 26227
+ 127 2570
+ 20039 26229
= 26230 25753
spec 3932 8449 3933
refl 26228
law 26233
subst 26231 26227 26167 26232 26234
+ 127 25753
+ 20039 128
= 26236 26237
+ 274 8
+ 5 2355
= 26239 26240
all 26241
spec 34 112 3894
spec 26242 25721 26243
spec 26238 8449 26244
subst 26226 26228 26168 26235 26245
refl 26222
law 26247
subst 26225 26221 26168 26246 26248
spec 26242 1 26243
spec 12147 25837 26250
subst 26220 26222 26169 26249 26251
refl 26216
law 26253
subst 26219 26215 26169 26252 26254
+ 26057 1
+ 8168 128
= 26256 26257
+ 8264 5
+ 26259 1
= 26260 26190
all 26261
spec 23 275 3894
spec 26262 112 26263
spec 26258 25838 26264
subst 26166 26216 26170 26255 26265
subst 26166 26170 26114 26214 26266
refl 26162
law 26268
subst 26165 26161 26114 26267 26269
+ 26058 1
+ 18881 26256
= 26271 26272
spec 25776 25722 25777
spec 26273 25838 26274
subst 26111 26162 26115 26270 26275
subst 26111 26115 26064 26160 26276
refl 26107
law 26278
subst 26110 26106 26064 26277 26279
+ 26059 1
+ 17 26271
= 26281 26282
spec 12740 25723 12741
spec 26283 25838 26284
subst 26061 26107 26065 26280 26285
subst 26061 26065 25727 26105 26286
+ 25724 24571
+ 26059 25713
= 26289 26281
= 25713 1
* 25831 1
* 25834 5
= 26293 1
* 25830 1
+ 55 26295
* 25833 5
+ 240 26297
= 26298 1
+ 1 26295
+ 5 26297
= 26301 8
= 26297 1
* 18861 1
+ 26304 10667
* 18854 5
+ 26306 11031
= 26307 1
+ 25721 10667
+ 20039 11031
= 26310 25753
refl 26309
law 26312
subst 26311 10667 8449 19388 26313
= 26307 20003
= 26306 1
* 127 8449
* 274 2570
= 26318 1
* 8412 274
* 275 1
* 5 10667
= 26321 26322
spec 85 127 11611
spec 26323 274 26324
* 5225 274
* 8909 584
= 26327 9494
spec 11007 1 11008
refl 26326
law 26330
subst 26328 5225 8412 26329 26331
= 1 26327
spec 11035 1 11036
spec 19336 274 26334
subst 26333 26326 26317 26335 26331
subst 26319 26326 26320 26332 26336
subst 26319 26320 25721 26325 26337
* 127 10667
* 274 11031
= 26340 10667
refl 26339
law 26342
subst 26341 10667 8449 19388 26343
spec 20207 1 20208
subst 26316 26339 26317 26344 26345
subst 26316 26317 25721 26338 26346
refl 26305
law 26348
subst 26315 26304 25721 26347 26349
subst 26308 26309 25837 26314 26350
* 25833 1
+ 20205 11690
= 26352 26353
* 25968 1
+ 20231 59
= 26355 26356
all 26357
spec 80 18861 3894
spec 26358 274 26359
spec 26354 1 26360
subst 26303 26305 25837 26351 26361
refl 26300
law 26363
subst 26302 26295 25837 26362 26364
+ 1 26297
= 26298 26366
refl 26296
law 26368
subst 26367 55 1 20005 26369
subst 26299 26300 25838 26365 26370
* 25834 1
+ 55 26352
= 26372 26373
spec 8857 25830 8858
spec 26374 1 26375
subst 26294 26296 25838 26371 26376
= 25713 64
subst 26378 24011 25831 26040 25716
subst 26291 26292 25838 26377 26379
refl 26288
law 26381
subst 26290 24571 25838 26380 26382
+ 1 25713
= 25719 26384
= 25710 1
= 25710 3931
= 25709 1
= 25709 70
refl 25706
law 26390
subst 26389 24011 25831 26040 26391
subst 26388 25864 25731 25898 26392
refl 25707
law 26394
subst 26387 25706 25731 26393 26395
subst 26386 25756 25724 25788 26396
+ 25707 24571
refl 26398
law 26399
subst 26385 25707 25724 26397 26400
subst 25720 26288 26056 26383 26401
subst 25720 26056 25727 26287 26402
subst 25720 25727 25700 26055 26403
subst 25712 24571 17 25718 26404
subst 25705 25707 584 25708 26405
mp 25701 25702 26406
intro 26407
mp 25698 3894 26408
intro 26409
gen 26410
mp 25693 3894 26411
intro 26412
dne 26413
mp 25690 3894 26414
intro 26415
gen 26416
mp 537 25685 26417
intro 26418
dne 26419
mp 551 25679 26420
intro 26421
intro 26422
intro 26423
gen 26424
gen 26425
gen 26426
gen 26427
gen 26428
mp 561 25672 26429
intro 26430
+ 5136 17
* 738 26432
+ 112 26433
= 26434 1
* 1 6658
* 112 112
* 17 26437
* 1 26438
+ 5 12092
+ 26439 26440
+ 26436 26441
+ 18851 26442
+ 64 26443
* 5 26432
+ 26445 112
* 26446 633
+ 26447 17
= 1 26448
= 26448 1
+ 26439 12092
+ 26436 26451
+ 18851 26452
+ 64 26453
+ 26454 5
* 5 7671
* 127 127
* 112 26457
* 5 26458
+ 112 7671
+ 26459 26460
+ 26456 26461
+ 10961 26462
+ 6647 26463
+ 26464 17
= 26465 1
+ 26453 5
+ 64 26467
+ 26463 17
+ 6647 26469
= 26470 7716
= 26469 1
+ 26452 5
+ 18851 26473
+ 26462 17
+ 10961 26475
= 26476 18918
= 26475 1
+ 26451 5
+ 26436 26479
+ 26461 17
+ 26456 26481
+ 26456 1
= 26482 26483
= 26481 1
+ 12092 5
+ 26439 26486
+ 26460 17
+ 26459 26488
+ 26459 1
= 26489 26490
= 26488 1
+ 5 6658
+ 17 26493
+ 112 25
+ 17 113
= 26495 26496
spec 12148 5 12149
spec 26497 6658 26498
+ 17 19565
+ 7671 17
+ 112 26501
= 26502 113
= 9111 12107
spec 15 6658 3894
spec 26504 5 26505
refl 26500
law 26507
subst 26503 19565 26493 26506 26508
+ 26460 1
+ 112 9111
= 26510 26511
spec 18421 6658 18422
spec 26512 5 26513
subst 26492 26500 26494 26509 26514
subst 26492 26494 26440 26499 26515
refl 26487
law 26517
subst 26491 26486 26440 26516 26518
+ 26461 1
+ 26459 26510
= 26520 26521
* 274 274
* 127 26523
* 17 26524
+ 26525 5
+ 26526 1
+ 26525 8
= 26527 26528
all 26529
spec 23 26439 3894
spec 26530 12092 26531
spec 26522 5 26532
subst 26485 26487 26441 26519 26533
refl 26480
law 26535
subst 26484 26479 26441 26534 26536
+ 26462 1
+ 26456 26520
= 26538 26539
* 17 18861
+ 26541 5
+ 26542 1
+ 26541 8
= 26543 26544
all 26545
spec 23 26436 3894
spec 26546 26451 26547
spec 26540 5 26548
subst 26478 26480 26442 26537 26549
refl 26474
law 26551
subst 26477 26473 26442 26550 26552
+ 26463 1
+ 10961 26538
= 26554 26555
spec 19291 26452 19292
spec 26556 5 26557
subst 26472 26474 26443 26553 26558
refl 26468
law 26560
subst 26471 26467 26443 26559 26561
+ 26464 1
+ 6647 26554
= 26563 26564
spec 20460 26453 20461
spec 26565 5 26566
subst 26466 26468 26444 26562 26567
= 26448 42
= 26447 1
+ 26436 17
+ 64 26571
* 26572 4334
+ 26456 112
+ 6647 26574
* 26575 4336
= 26576 1
+ 64 18851
+ 26578 26452
+ 6647 10961
+ 26580 1
+ 6647 18918
= 26581 26582
spec 20460 18851 20461
spec 26583 26452 26584
* 64 4334
* 26571 4334
+ 26586 26587
* 6647 4336
* 26574 4336
+ 26589 26590
= 26591 1
+ 26578 26587
+ 26580 26590
= 26594 26581
= 26590 1
+ 26436 26439
+ 26597 12092
+ 26456 26459
+ 26599 1
+ 26456 26490
= 26600 26601
spec 26546 26439 26547
spec 26602 12092 26603
* 26436 4334
+ 26605 12100
* 26456 4336
+ 26607 12101
= 26608 1
+ 26597 12100
+ 26599 12101
= 26611 26600
refl 26610
law 26613
subst 26612 12100 12092 12118 26614
= 26608 12755
= 26607 1
* 26436 51
* 26436 112
+ 26618 26619
* 26456 51
* 26456 127
+ 26621 26622
= 26623 1
+ 26436 26619
+ 26456 26622
= 26626 26483
= 26622 1
* 6658 112
* 1 26629
* 7671 127
* 5 26631
= 26632 59
* 112 5225
= 13352 26634
spec 10991 112 10992
spec 26635 112 26636
refl 26630
law 26638
subst 26633 26629 26438 26637 26639
* 26456 1
* 5 13352
= 26641 26642
spec 85 6658 11611
spec 26643 112 26644
subst 26628 26630 26439 26640 26645
refl 26625
law 26647
subst 26627 26619 26439 26646 26648
+ 1 26622
= 26623 26650
spec 53 26436 3894
refl 26620
law 26653
subst 26651 26618 26436 26652 26654
subst 26624 26625 26597 26649 26655
* 26456 231
+ 26621 26641
= 26657 26658
* 26541 8
* 26541 5
* 26541 1
+ 26661 26662
= 26660 26663
all 26664
spec 74 26436 3894
spec 26665 51 26666
spec 26659 112 26667
subst 26617 26620 26597 26656 26668
refl 26606
law 26670
subst 26616 26605 26597 26669 26671
subst 26609 26610 26598 26615 26672
* 26574 1
+ 26641 328
= 26674 26675
* 26542 1
+ 26662 59
= 26677 26678
all 26679
spec 80 26436 3894
spec 26680 17 26681
spec 26676 4334 26682
subst 26596 26606 26598 26673 26683
subst 26596 26598 26452 26604 26684
refl 26593
law 26686
subst 26595 26587 26452 26685 26687
+ 1 26590
= 26591 26689
= 26589 1
* 64 51
+ 26692 19513
* 6647 51
+ 26694 10964
= 26695 1
+ 64 19513
+ 6647 10964
= 26698 7716
refl 26697
law 26700
subst 26699 19513 18851 19557 26701
+ 1 10964
= 26695 26703
spec 53 64 3894
refl 26693
law 26706
subst 26704 26692 64 26705 26707
subst 26696 26697 26578 26702 26708
* 6647 231
+ 26694 19553
= 26710 26711
spec 20421 51 20422
spec 26712 112 26713
subst 26691 26693 26578 26709 26714
refl 26588
law 26716
subst 26690 26586 26578 26715 26717
subst 26592 26593 26579 26688 26718
* 26575 1
+ 19553 26674
= 26720 26721
spec 19569 26571 19570
spec 26722 4334 26723
subst 26577 26588 26579 26719 26724
subst 26577 26579 26454 26585 26725
* 26572 373
* 26575 633
= 26728 26720
refl 26727
law 26730
subst 26729 373 4334 8882 26731
= 26447 12370
= 26446 1
+ 64 26436
+ 26735 17
+ 6647 26456
+ 26737 1
+ 6647 26483
= 26738 26739
spec 20460 26436 20461
spec 26740 17 26741
= 26446 4355
= 26445 1
* 1 26493
* 5 25
+ 6647 59
= 26746 26747
spec 73 5 11664
spec 26748 6658 26749
= 26445 59
= 26432 1
= 26432 42
refl 517
law 26754
subst 26753 421 6658 12164 26755
subst 26752 19565 26493 26506 26756
refl 520
law 26758
subst 26751 517 26493 26757 26759
subst 26744 26745 26735 26750 26760
refl 521
law 26762
subst 26743 520 26735 26761 26763
subst 26734 26736 26572 26742 26764
refl 522
law 26766
subst 26733 521 26572 26765 26767
subst 26570 26727 26573 26732 26768
subst 26570 26573 26454 26726 26769
refl 523
law 26771
subst 26569 522 26454 26770 26772
subst 26450 26455 26444 26568 26773
subst 26449 523 26444 26774 26772
+ 26439 26493
+ 26436 26776
+ 18851 26777
+ 64 26778
+ 17 26779
+ 17 7671
+ 26459 26781
+ 26456 26782
+ 10961 26783
+ 6647 26784
+ 112 26785
= 26786 1
+ 17 26778
+ 64 26788
+ 112 26784
+ 6647 26790
= 26791 7716
= 26790 1
+ 17 26777
+ 18851 26794
+ 112 26783
+ 10961 26796
= 26797 18918
= 26796 1
+ 17 26776
+ 26436 26800
+ 112 26782
+ 26456 26802
= 26803 26483
= 26802 1
+ 26439 26494
+ 112 26781
+ 26459 26807
= 26808 26490
refl 26806
law 26810
subst 26809 26494 26440 26499 26811
+ 112 26490
+ 26459 113
= 26813 26814
spec 12148 26439 12149
spec 26815 26493 26816
subst 26805 26806 26441 26812 26817
refl 26801
law 26819
subst 26804 26800 26441 26818 26820
+ 112 26483
+ 26456 113
= 26822 26823
spec 12148 26436 12149
spec 26824 26776 26825
subst 26799 26801 26442 26821 26826
refl 26795
law 26828
subst 26798 26794 26442 26827 26829
+ 112 18918
+ 10961 113
= 26831 26832
spec 12148 18851 12149
spec 26833 26777 26834
subst 26793 26795 26443 26830 26835
refl 26789
law 26837
subst 26792 26788 26443 26836 26838
+ 112 7716
+ 6647 113
= 26840 26841
spec 12148 64 12149
spec 26842 26778 26843
subst 26787 26789 26444 26839 26844
= 26434 113
= 26433 1
+ 1 2648
+ 51 26848
* 26849 26493
+ 5 10663
+ 51 26851
* 26852 26781
= 26853 1
+ 18851 26597
+ 64 26855
+ 26493 26856
+ 10961 26599
+ 6647 26858
+ 26781 26859
= 26860 1
+ 26439 6658
+ 26436 26862
+ 18851 26863
+ 64 26864
+ 5 26865
+ 26459 7671
+ 26456 26867
+ 10961 26868
+ 6647 26869
+ 17 26870
= 26871 1
+ 5 26864
+ 64 26873
+ 17 26869
+ 6647 26875
= 26876 7716
= 26875 1
+ 5 26863
+ 18851 26879
+ 17 26868
+ 10961 26881
= 26882 18918
= 26881 1
+ 5 26862
+ 26436 26885
+ 17 26867
+ 26456 26887
= 26888 26483
+ 17 26490
+ 26459 25
= 26890 26891
spec 26087 26439 26088
spec 26892 6658 26893
refl 26886
law 26895
subst 26889 26885 26776 26894 26896
+ 17 26483
+ 26456 25
= 26898 26899
spec 26087 26436 26088
spec 26900 26862 26901
subst 26884 26886 26777 26897 26902
refl 26880
law 26904
subst 26883 26879 26777 26903 26905
+ 17 18918
+ 10961 25
= 26907 26908
spec 26087 18851 26088
spec 26909 26863 26910
subst 26878 26880 26778 26906 26911
refl 26874
law 26913
subst 26877 26873 26778 26912 26914
+ 17 7716
+ 6647 25
= 26916 26917
spec 26087 64 26088
spec 26918 26864 26919
subst 26872 26874 26779 26915 26920
+ 6658 26856
+ 5 26922
+ 7671 26859
+ 17 26924
= 26925 25
= 26924 1
+ 6658 26855
+ 64 26928
+ 7671 26858
+ 6647 26930
= 26931 7716
= 26930 1
+ 6658 26597
+ 18851 26934
+ 7671 26599
+ 10961 26936
= 26937 18918
= 26936 1
+ 6658 26439
+ 26436 26940
+ 7671 26459
+ 26456 26942
= 26943 26483
spec 26504 26439 26505
refl 26941
law 26946
subst 26944 26940 26862 26945 26947
+ 7671 26483
+ 26456 9111
= 26949 26950
+ 18861 8
+ 18861 1
+ 5 26953
= 26952 26954
all 26955
spec 34 6658 3894
spec 26956 26436 26957
spec 26951 26439 26958
subst 26939 26941 26863 26948 26959
refl 26935
law 26961
subst 26938 26934 26863 26960 26962
+ 7671 18918
+ 10961 9111
= 26964 26965
spec 26956 18851 26957
spec 26966 26597 26967
subst 26933 26935 26864 26963 26968
refl 26929
law 26970
subst 26932 26928 26864 26969 26971
+ 7671 7716
+ 6647 9111
= 26973 26974
spec 26956 64 26957
spec 26975 26855 26976
subst 26927 26929 26865 26972 26977
refl 26923
law 26979
subst 26926 26922 26865 26978 26980
+ 26781 1
+ 17 9111
= 26982 26983
spec 12740 6658 12741
spec 26984 26856 26985
subst 26861 26923 26866 26981 26986
subst 26861 26866 26779 26921 26987
* 51 26493
* 26848 26493
+ 26989 26990
* 51 26781
* 26851 26781
+ 26992 26993
= 26994 1
+ 26493 26990
+ 26781 26993
= 26997 26982
= 26993 1
+ 18851 26439
+ 26735 27000
+ 10961 26459
+ 26737 27002
= 27003 1
+ 26436 27000
+ 64 27005
+ 26456 27002
+ 6647 27007
= 27008 7716
+ 26456 18918
+ 10961 26483
= 27010 27011
+ 26541 1
+ 5 27013
= 26544 27014
all 27015
spec 34 26436 3894
spec 27016 18851 27017
spec 27012 26439 27018
refl 27006
law 27020
subst 27009 27005 26855 27019 27021
spec 26740 27000 26741
subst 27004 27006 26856 27022 27023
* 2648 26493
+ 26745 27025
* 5 26781
* 10663 26781
+ 27027 27028
= 27029 1
+ 26735 27025
+ 26737 27028
= 27032 26738
= 27028 1
* 2648 5
* 2648 6658
+ 27035 27036
* 10663 7671
+ 11013 27038
= 27039 1
+ 18851 27036
+ 10961 27038
= 27042 18918
= 27038 1
* 112 6658
* 1 27045
* 127 7671
* 5 27047
= 27048 59
= 27047 1
* 421 112
* 5136 127
= 27052 8412
refl 27051
law 27054
subst 27053 421 6658 12164 27055
= 1 27052
* 5136 1
* 127 328
= 27058 27059
spec 19337 17 19338
spec 27060 112 27061
subst 27057 27051 27045 27062 27055
subst 27050 27051 26629 27056 27063
subst 27050 26629 26438 26637 27064
refl 27046
law 27066
subst 27049 27045 26438 27065 27067
* 10663 1
* 5 5225
= 27069 27070
spec 85 112 11611
spec 27071 6658 27072
subst 27044 27046 26439 27068 27073
refl 27041
law 27075
subst 27043 27036 26439 27074 27076
+ 1 27038
= 27039 27078
= 11013 1
* 1 148
= 11004 59
refl 27081
law 27083
subst 27082 148 2711 8695 27084
spec 27071 5 27072
subst 27080 27081 18851 27085 27086
refl 27037
law 27088
subst 27079 27035 18851 27087 27089
subst 27040 27041 27000 27077 27090
* 10663 25
+ 11013 27069
= 27092 27093
* 10668 8
* 10668 5
+ 27096 11014
= 27095 27097
all 27098
spec 74 2648 3894
spec 27099 5 27100
spec 27094 6658 27101
subst 27034 27037 27000 27091 27102
refl 27031
law 27104
subst 27033 27025 27000 27103 27105
+ 1 27028
= 27029 27107
refl 27026
law 27109
subst 27108 26745 26735 26750 27110
subst 27030 27031 27001 27106 27111
* 26851 1
+ 59 27069
= 27113 27114
spec 79 2648 12171
spec 27115 26493 27116
subst 26999 27026 27001 27112 27117
subst 26999 27001 26856 27024 27118
refl 26996
law 27120
subst 26998 26990 26856 27119 27121
+ 1 26993
= 26994 27123
= 26992 1
* 51 6658
+ 240 27126
* 51 7671
+ 8835 27128
= 27129 1
+ 5 27126
+ 17 27128
= 27132 25
spec 56 6658 3894
refl 27131
law 27135
subst 27133 27126 6658 27134 27136
+ 1 27128
= 27129 27138
refl 27127
law 27140
subst 27139 240 5 8846 27141
subst 27130 27131 26493 27137 27142
* 51 25
+ 8835 55
= 27144 27145
spec 19492 5 19493
spec 27146 6658 27147
subst 27125 27127 26493 27143 27148
refl 26991
law 27150
subst 27124 26989 26493 27149 27151
subst 26995 26996 26857 27122 27152
* 26852 1
+ 55 27113
= 27154 27155
spec 8857 26848 8858
spec 27156 26493 27157
subst 26854 26991 26857 27153 27158
subst 26854 26857 26779 26988 27159
* 26849 517
* 26852 26432
= 27162 27154
refl 27161
law 27164
subst 27163 517 26493 26757 27165
* 1 26432
= 26433 27167
= 738 1
+ 26848 51
+ 26851 51
= 27171 1
+ 51 2648
+ 1 27173
spec 12199 2648 12201
+ 2648 51
+ 1 27176
+ 10663 51
+ 5 27178
= 27179 8
+ 10663 1
+ 1 10663
= 27181 27182
spec 15 2648 3894
spec 27183 51 27184
refl 27177
law 27186
subst 27180 27176 27173 27185 27187
+ 26851 1
+ 5 27181
= 27189 27190
spec 22 2648 12211
spec 27191 51 27192
subst 27172 27177 27174 27188 27193
subst 27172 27174 26849 27175 27194
s 26848
= 1 27171
+ 26848 0
s 27198
+ 26851 0
s 27200
= 27201 193
add0 26848
law 27203
refl 27199
law 27205
subst 27202 27198 26848 27204 27206
addS 26848 0
law 27208
subst 27172 27199 27196 27207 27209
refl 27170
law 27211
subst 27197 27170 27196 27210 27212
= 738 193
= 640 1
* 4334 1
* 4336 5
= 27217 1
+ 55 328
+ 240 8900
= 27220 1
+ 1 328
+ 5 8900
= 27223 8
spec 8693 1 8694
refl 27222
law 27226
subst 27224 328 2648 27225 27227
+ 1 8900
= 27220 27229
refl 27219
law 27231
subst 27230 55 1 20005 27232
subst 27221 27222 26848 27228 27233
spec 8853 1 8859
subst 27218 27219 26848 27234 27235
= 640 64
refl 378
law 27238
subst 27237 373 4334 8882 27239
subst 27215 27216 26848 27236 27240
refl 516
law 27242
subst 27214 378 26848 27241 27243
subst 27169 27196 27170 27213 27244
subst 27169 27170 26849 27195 27245
refl 518
law 27247
subst 27168 516 26849 27246 27248
subst 26847 27161 26850 27166 27249
subst 26847 26850 26779 27160 27250
refl 519
law 27252
subst 26846 518 26779 27251 27253
subst 26435 26780 26444 26845 27254
subst 26435 26444 523 26775 27255
gen 27256
gen 27257
gen 27258
gen 27259
mp 528 26431 27260
intro 27261
imp 495 25275
all 27263
imp 27264 89
all 27265
imp 27266 89
imp 204 27267
all 27268
spec 27268 1 3894
mp 92 27270 7759
intro 27271
imp 377 25275
all 27273
imp 27274 89
all 27275
imp 27276 89
imp 451 27277
imp 27268 27278
all 27279
imp 1330 506
all 27281
imp 27282 89
all 27283
imp 27284 89
imp 97 27285
ind 27268
* 6 112
s 27288
* 27289 1
* 260 0
s 27291
= 27290 27292
imp 27293 89
all 27294
imp 27295 89
imp 1330 27296
all 27297
spec 27283 0 3894
spec 181 1 3894
imp 97 186
imp 258 27301
spec 8004 0 8006
spec 27302 1 27303
mp 1330 27304 3894
mp 97 27305 15859
mp 180 27300 27306
intro 27307
dne 27308
intro 27309
gen 27310
mp 27298 27299 27311
intro 27312
intro 27313
mp 27286 27287 27314
spec 24530 5 24531
mp 102 27316 24533
mp 451 27317 3894
mp 204 3894 27318
* 24042 17
s 27320
= 25285 27321
imp 27322 89
all 27323
imp 27324 89
imp 16890 27325
all 27326
imp 27327 89
all 27328
imp 27329 89
* 456 5
= 27331 25472
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
all 27336
* 586 5
= 27338 25483
imp 27339 89
all 27340
imp 27341 89
imp 27342 89
all 27343
imp 27344 89
imp 3061 27345
imp 16713 27346
imp 24040 27347
imp 6027 27348
imp 12077 24086
imp 235 27350
all 27351
* 757 5
s 25508
= 27353 27354
imp 27355 89
all 27356
imp 27357 89
imp 27358 89
all 27359
imp 27360 89
imp 451 27361
imp 4381 27362
imp 27352 27363
imp 6031 27364
all 27365
= 59 762
imp 27367 89
all 27368
imp 27369 89
imp 436 27370
imp 235 27371
all 27372
* 790 5
* 23380 1
s 27375
= 27374 27376
imp 27377 89
all 27378
imp 27379 89
imp 27380 89
all 27381
imp 27382 89
imp 451 27383
imp 447 27384
imp 27373 27385
imp 6175 27386
all 27387
all 27388
spec 472 112 3894
spec 27389 17 27390
spec 27366 17 27391
spec 27349 5 27392
mp 432 27393 3894
mp 443 27394 3894
mp 7746 27395 8157
mp 812 27396 3894
= 7 635
imp 27398 89
all 27399
imp 27400 89
* 25612 17
s 27402
= 25640 27403
imp 27404 89
all 27405
imp 27406 89
imp 27401 27407
all 27408
imp 27409 89
all 27410
imp 27411 89
= 7 861
imp 27413 89
all 27414
imp 27415 89
* 24283 1
* 24314 17
s 27418
= 27417 27419
imp 27420 89
all 27421
imp 27422 89
imp 27416 27423
all 27424
imp 27425 89
all 27426
imp 27427 89
* 127 27403
+ 27429 17
* 25612 27430
s 27431
= 25640 27432
imp 27433 89
all 27434
imp 27435 89
imp 27401 27436
all 27437
* 17 25472
+ 27439 1
spec 27426 27440 3894
* 790 1
= 27442 5
imp 27443 89
all 27444
imp 27445 89
s 25713
* 25334 27447
* 112 27447
+ 27449 5
* 24042 27450
s 27451
= 1 27432
* 25612 1
s 27454
* 127 27455
+ 27456 1
* 25612 27457
s 27458
* 25614 27455
= 27459 27460
* 24314 1
s 27462
* 5 27463
+ 27464 1
* 24314 27465
s 27466
* 24314 5
s 27468
* 27469 27463
= 27467 27470
all 27471
spec 483 24042 3894
spec 27472 112 27473
spec 27461 5 27474
refl 27452
law 27476
subst 27453 27452 27448 27475 27477
imp 8166 89
* 25614 27403
= 25640 27480
imp 27481 89
all 27482
imp 27483 89
* 24314 274
s 27485
= 27442 27486
imp 27487 89
all 27488
imp 27489 89
* 27486 5
= 27442 27491
imp 27492 89
all 27493
imp 27494 89
imp 27490 27495
= 25564 17
imp 27497 89
all 27498
imp 27499 89
= 25564 69
imp 27501 89
all 27502
imp 27503 89
imp 27500 27504
all 27505
* 193 584
s 27507
spec 339 27508 3894
spec 27506 25334 27509
spec 27496 27447 27510
= 27417 27486
imp 27512 89
all 27513
imp 27514 89
imp 3304 27515
spec 27516 1 3894
spec 209 127 25229
spec 342 1 3894
spec 341 127 27519
mp 27401 27520 3894
mp 5753 27518 27521
mp 27479 27522 3894
mp 3243 27517 27523
mp 25644 27511 27524
mp 27484 3894 27525
intro 27526
* 24314 112
s 27528
* 27486 27529
= 27417 27530
imp 27531 89
all 27532
imp 27533 89
subst 5227 1 127 3894 5339
* 861 762
s 27536
* 27537 1
= 27538 5
imp 27539 89
all 27540
imp 27541 89
* 27447 25334
= 1 27480
* 25614 1
* 1 25614
= 27545 27546
spec 66 25334 3894
spec 27547 27447 27548
refl 27448
law 27550
subst 27544 27448 27543 27549 27551
* 23350 1
= 27553 27403
imp 27554 89
all 27555
imp 27556 89
= 27538 27529
imp 27558 89
all 27559
imp 27560 89
* 27529 5
= 27538 27562
imp 27563 89
all 27564
imp 27565 89
imp 27561 27566
* 1038 795
s 27568
* 27569 1
= 27570 17
imp 27571 89
all 27572
imp 27573 89
= 27570 69
imp 27575 89
all 27576
imp 27577 89
imp 27574 27578
all 27579
spec 339 23321 3894
spec 27580 27447 27581
spec 27567 25334 27582
* 23321 17
= 27584 27447
spec 27555 17 3894
mp 27585 27586 3894
intro 27587
mp 27557 27583 27588
subst 27542 27543 27448 27552 27589
subst 27534 127 1 27535 27590
mp 27484 3894 27591
intro 27592
mp 27479 27527 27593
intro 27594
dne 27595
subst 27446 27448 27452 27478 27596
intro 27597
gen 27598
mp 27438 27441 27599
intro 27600
mp 27428 3894 27601
intro 27602
gen 27603
mp 27334 3894 27604
intro 27605
dne 27606
mp 27412 3894 27607
intro 27608
gen 27609
mp 27337 27397 27610
intro 27611
dne 27612
mp 27330 3894 27613
intro 27614
gen 27615
mp 27266 27319 27616
intro 27617
dne 27618
intro 27619
intro 27620
gen 27621
mp 27280 27315 27622
mp 27269 27272 27623
intro 27624
intro 27625
gen 27626
gen 27627
mp 515 27262 27628
intro 27629
* 17 8649
+ 27631 5
* 112 27632
s 27633
= 27634 1
* 17 17
* 5 27636
* 1 27637
+ 7712 6647
+ 27638 27639
+ 51 27640
* 7943 8649
= 1 27642
= 27642 1
+ 51 6647
+ 51 7712
* 27645 27646
+ 51 6658
* 27648 8683
= 27649 1
+ 27638 6647
+ 27646 27651
* 5 26438
+ 27653 6658
+ 8683 27654
= 27655 1
+ 7712 27651
+ 51 27657
+ 2711 27654
+ 51 27659
= 27660 231
+ 27653 1
+ 2711 27662
+ 27653 11604
= 27663 27664
+ 7699 8
+ 5 8687
= 27666 27667
all 27668
spec 34 7712 3894
spec 27669 27638 27670
spec 27665 6647 27671
refl 27658
law 27673
subst 27661 27657 27640 27672 27674
+ 8683 1
+ 51 11604
= 27676 27677
spec 4350 7712 4351
spec 27678 27651 27679
subst 27656 27658 27641 27675 27680
* 51 27646
* 6647 27646
+ 27682 27683
* 51 8683
* 6658 8683
+ 27685 27686
= 27687 1
+ 27646 27683
+ 8683 27686
= 27690 27676
= 27686 1
+ 6647 27638
+ 1 6658
= 7721 27694
spec 15 6647 3894
spec 27695 27638 27696
* 6647 7712
+ 26694 27698
* 6658 51
* 6658 2711
+ 27700 27701
= 27702 1
+ 6647 27698
+ 6658 27701
= 27705 7721
= 27701 1
* 1 27636
* 5 27708
* 5 26437
* 17 27710
= 27711 1
* 64 27636
spec 19555 27636 19556
* 59 27636
* 69 26437
* 1 26437
= 27716 27717
refl 27715
law 27719
subst 27718 59 64 19591 27720
= 1 27716
spec 84 27636 19596
subst 27722 27715 27709 27723 27720
subst 27712 27715 27713 27721 27724
subst 27712 27713 27638 27714 27725
* 17 7712
* 5 27727
* 112 2711
* 17 27729
= 27730 70
= 27729 1
* 7712 17
spec 11610 17 11612
* 70 17
* 148 112
= 27736 2648
refl 27735
law 27738
subst 27737 70 7712 11617 27739
= 1 27736
spec 10970 17 11622
subst 27741 27735 27727 27742 27739
subst 27732 27735 27733 27740 27743
subst 27732 27733 27708 27734 27744
refl 27728
law 27746
subst 27731 27727 27708 27745 27747
spec 10967 7712 10973
subst 27707 27728 27709 27748 27749
subst 27707 27709 27638 27726 27750
refl 27704
law 27752
subst 27706 27698 27638 27751 27753
+ 1 27701
= 27702 27755
spec 53 6647 3894
refl 27699
law 27758
subst 27756 26694 6647 27757 27759
subst 27703 27704 27693 27754 27760
* 6658 231
+ 27700 10965
= 27762 27763
* 7671 8
* 7671 5
+ 27766 13352
= 27765 27767
all 27768
spec 74 6647 3894
spec 27769 51 27770
spec 27764 7712 27771
subst 27692 27699 27693 27761 27772
subst 27692 27693 27651 27697 27773
refl 27689
law 27775
subst 27691 27683 27651 27774 27776
+ 1 27686
= 27687 27778
= 27685 1
* 51 7712
+ 10314 27781
* 51 2711
+ 10314 27783
= 27784 1
+ 51 27781
+ 51 27783
= 27787 231
spec 56 7712 3894
refl 27786
law 27790
subst 27788 27781 7712 27789 27791
+ 1 27783
= 27784 27793
refl 27782
law 27795
subst 27794 10314 51 10315 27796
subst 27785 27786 27646 27792 27797
* 51 231
+ 10314 55
= 27799 27800
spec 19492 51 19493
spec 27801 7712 27802
subst 27780 27782 27646 27798 27803
refl 27684
law 27805
subst 27779 27682 27646 27804 27806
subst 27688 27689 27652 27777 27807
* 27648 1
+ 55 10965
= 27809 27810
spec 8857 6647 8858
spec 27811 27646 27812
subst 27650 27684 27652 27808 27813
subst 27650 27652 27641 27681 27814
* 27645 474
* 27648 8649
= 27817 27809
= 8649 1
+ 7712 51
+ 1 2711
= 11604 27821
spec 15 7712 3894
spec 27822 51 27823
= 1 8686
= 8686 1
+ 7712 0
s 27827
= 8705 193
add0 7712
law 27830
refl 27828
law 27832
subst 27829 27827 7712 27831 27833
addS 7712 0
law 27835
subst 27826 27828 7713 27834 27836
refl 27820
law 27838
subst 27825 27820 7713 27837 27839
= 8649 193
refl 474
law 27842
subst 27841 70 7712 11617 27843
subst 27819 7713 27820 27840 27844
subst 27819 27820 27646 27824 27845
refl 27816
law 27847
subst 27818 474 27646 27846 27848
* 1 8649
= 27642 27850
= 7943 1
+ 6647 51
spec 27695 51 27696
+ 6658 51
= 1 27855
= 27855 1
+ 6647 0
s 27858
+ 6658 0
s 27860
= 27861 193
add0 6647
law 27863
refl 27859
law 27865
subst 27862 27858 6647 27864 27866
addS 6647 0
law 27868
subst 27857 27859 6648 27867 27869
refl 27853
law 27871
subst 27856 27853 6648 27870 27872
= 7943 193
refl 479
law 27875
subst 27874 69 6647 10980 27876
subst 27852 6648 27853 27873 27877
subst 27852 27853 27645 27854 27878
refl 480
law 27880
subst 27851 479 27645 27879 27881
subst 27644 27816 27647 27849 27882
subst 27644 27647 27641 27815 27883
subst 27643 480 27641 27884 27881
+ 27640 51
+ 2711 6658
+ 27653 27887
+ 27888 51
= 27889 1
+ 51 27639
+ 27638 27891
+ 27653 231
+ 51 27662
= 27893 27894
* 17 26458
+ 27896 8
+ 27896 1
+ 5 27898
= 27897 27899
all 27900
spec 34 27638 3894
spec 27901 51 27902
spec 27895 27639 27903
+ 27639 51
+ 27638 27905
+ 27887 51
+ 27653 27907
= 27908 27662
= 27907 1
+ 7712 27645
+ 2711 231
= 27912 27677
spec 27669 51 27670
spec 27913 6647 27914
+ 7712 27853
+ 2711 27855
= 27917 11604
refl 27916
law 27919
subst 27918 27853 27645 27854 27920
+ 27887 1
+ 2711 7721
= 27922 27923
+ 7699 5
+ 27925 1
= 27926 27666
all 27927
spec 23 7712 3894
spec 27928 6647 27929
spec 27924 51 27930
subst 27910 27916 27911 27921 27931
subst 27910 27911 27891 27915 27932
refl 27906
law 27934
subst 27909 27905 27891 27933 27935
+ 27888 1
+ 27653 27922
= 27937 27938
+ 27896 5
+ 27940 1
= 27941 27897
all 27942
spec 23 27638 3894
spec 27943 27639 27944
spec 27939 51 27945
subst 27890 27906 27892 27936 27946
subst 27890 27892 27641 27904 27947
s 27640
= 1 27889
+ 27640 0
s 27951
+ 27888 0
s 27953
= 27954 193
add0 27640
law 27956
refl 27952
law 27958
subst 27955 27951 27640 27957 27959
addS 27640 0
law 27961
subst 27890 27952 27949 27960 27962
refl 27886
law 27964
subst 27950 27886 27949 27963 27965
= 27634 193
= 27633 1
* 1 6647
+ 27969 5
+ 1 27970
* 17 27971
* 5 6658
+ 27973 17
+ 5 27974
* 112 27975
= 27976 1
* 17 27970
+ 70 27978
* 112 27974
+ 148 27980
= 27981 1
+ 7712 27978
+ 2711 27980
= 27984 11604
= 27980 1
* 17 27969
+ 27987 69
* 112 27973
+ 27989 421
= 27990 1
+ 27638 69
+ 27653 421
= 27993 27662
refl 27992
law 27995
subst 27994 69 6647 10980 27996
+ 1 421
= 27990 27998
= 27989 1
* 17 6647
* 1 28001
* 5 27045
= 28003 59
= 27045 1
* 6647 17
spec 10967 17 10973
* 69 17
= 27051 2648
refl 28008
law 28010
subst 28009 69 6647 10980 28011
= 1 27051
spec 10987 17 10993
subst 28013 28008 28001 28014 28011
subst 28005 28008 28006 28012 28015
subst 28005 28006 27637 28007 28016
refl 28002
law 28018
subst 28004 28001 27637 28017 28019
* 7712 6647
spec 11610 6647 11612
* 70 6647
* 148 6658
= 28024 26436
refl 28023
law 28026
subst 28025 70 7712 11617 28027
= 1 28024
spec 10970 6647 11622
subst 28029 28023 27987 28030 28027
subst 28000 28023 28021 28028 28031
subst 28000 28021 28002 28022 28032
subst 28000 28002 27638 28020 28033
refl 27988
law 28035
subst 27999 27987 27638 28034 28036
subst 27991 27992 27651 27997 28037
+ 27973 1
* 112 28039
+ 27989 328
= 28040 28041
spec 11642 27969 11643
spec 28042 5 28043
subst 27986 27988 27651 28038 28044
refl 27983
law 28046
subst 27985 27978 27651 28045 28047
+ 1 27980
= 27981 28049
refl 27979
law 28051
subst 28050 70 7712 11617 28052
subst 27982 27983 27657 28048 28053
spec 11638 27970 11644
subst 27977 27979 27657 28054 28055
subst 27977 27657 27640 27672 28056
= 27633 328
= 27632 1
+ 27970 1
+ 27974 5
= 28061 1
+ 27969 13
+ 27973 8
+ 5 28039
= 28064 28065
* 17 7671
+ 28067 8
+ 28067 1
+ 5 28069
= 28068 28070
all 28071
spec 34 27969 3894
spec 28072 1 28073
spec 28066 5 28074
+ 27969 8
+ 27973 18
= 28077 28039
refl 28076
law 28079
subst 28078 8 13 26045 28080
+ 27974 1
+ 27973 25
= 28082 28083
+ 28067 5
+ 28085 1
= 28086 28068
all 28087
spec 23 27969 3894
spec 28088 5 28089
spec 28084 1 28090
subst 28062 28076 28063 28081 28091
subst 28062 28063 27971 28075 28092
= 27632 13
= 27631 1
* 5 27646
* 17 8683
= 28097 1
+ 5 27969
spec 25248 27969 25249
* 5 7712
+ 11653 28101
* 17 2711
+ 12103 28103
= 28104 1
+ 5 28101
+ 17 28103
= 28107 25
= 28103 1
* 64 17
spec 19555 17 19556
* 59 17
* 69 112
= 28113 2648
refl 28112
law 28115
subst 28114 59 64 19591 28116
= 1 28113
spec 84 17 19596
subst 28118 28112 28101 28119 28116
subst 28109 28112 28110 28117 28120
subst 28109 28110 27969 28111 28121
refl 28106
law 28123
subst 28108 28101 27969 28122 28124
+ 1 28103
= 28104 28126
refl 28102
law 28128
subst 28127 11653 5 12761 28129
subst 28105 28106 28099 28125 28130
spec 12767 7712 12770
subst 28098 28102 28099 28131 28132
subst 28098 28099 27970 28100 28133
= 27631 70
refl 475
law 28136
subst 28135 474 27646 27846 28137
subst 28095 28096 27970 28134 28138
refl 476
law 28140
subst 28094 475 27970 28139 28141
subst 28059 28060 27971 28093 28142
refl 477
law 28144
subst 28058 476 27971 28143 28145
subst 27968 27972 27640 28057 28146
refl 478
law 28148
subst 27967 477 27640 28147 28149
subst 27635 27949 27886 27966 28150
subst 27635 27886 27641 27948 28151
subst 27635 27641 480 27885 28152
gen 28153
gen 28154
gen 28155
mp 484 27630 28156
intro 28157
* 22144 5
* 23321 1
s 28160
= 28159 28161
imp 28162 89
all 28163
imp 28164 89
imp 28165 89
all 28166
imp 28167 89
= 58 274
imp 28169 89
all 28170
spec 24039 193 3894
spec 314 1 3894
mp 314 28172 28173
imp 707 186
imp 5614 28175
spec 8004 17 8006
spec 28176 112 28177
+ 193 5
= 28179 17
spec 493 5 3894
+ 6 17
= 28182 1
+ 51 13
+ 168 5
= 1 28185
= 28185 1
+ 4563 5
= 28188 1
+ 51 18
= 28190 231
refl 4348
law 28192
subst 28191 8 13 26045 28193
+ 4563 1
+ 51 25
= 28195 28196
spec 4350 5 4351
spec 28197 1 28198
subst 28189 4348 28184 28194 28199
= 28185 13
= 168 1
spec 25248 51 25249
= 1 15327
= 15327 1
= 15332 193
refl 8025
law 28207
subst 28206 8024 5 17248 28208
addS 5 0
law 28210
subst 28205 8025 6 28209 28211
refl 8019
law 28213
subst 28204 8019 6 28212 28214
subst 28202 8019 4346 28203 28215
refl 7
law 28217
subst 28201 6 4346 28216 28218
subst 28187 4347 28184 28200 28219
subst 28186 7 28184 28220 28218
+ 231 5
spec 4350 1 4351
spec 4349 5 28223
= 28182 42
refl 28179
law 28226
subst 28225 193 231 8046 28227
subst 28183 28222 28184 28224 28228
subst 28183 28184 7 28221 28229
subst 28183 7 17 3894 28230
mp 28180 28181 28231
intro 28232
mp 495 28178 28233
mp 1870 28234 3894
mp 3061 28174 28235
* 24177 5
s 27553
= 28237 28238
imp 28239 89
all 28240
imp 28241 89
imp 28242 89
all 28243
imp 28244 89
* 22144 1
* 22143 22143
* 22143 28247
s 28248
= 28246 28249
imp 28250 89
all 28251
= 231 22143
imp 28253 89
all 28254
imp 28255 89
spec 419 452 3894
spec 17603 274 17604
mp 17593 28258 17606
mp 6031 28259 3894
mp 28256 28257 28260
* 635 762
s 28262
* 28263 5
s 27538
= 28264 28265
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
all 28270
imp 28271 89
* 633 24176
* 8606 28273
+ 28274 5
* 24177 28275
= 28276 28238
imp 28277 89
all 28278
imp 28279 89
* 373 22143
* 2288 28281
+ 28282 1
spec 28270 28283 3894
* 22144 28283
* 23321 28282
s 28286
= 28285 28287
spec 28278 28282 3894
= 28276 1
* 22144 28282
+ 28291 28246
* 24177 28274
+ 28293 28237
= 28294 1
+ 28291 28249
* 24176 24176
* 24176 28297
s 28298
+ 28293 28299
= 28300 1
* 585 28282
s 28302
+ 28291 28303
* 23259 28274
s 28305
+ 28293 28306
= 28307 1
+ 22144 585
* 28309 28282
s 28310
+ 24177 23259
* 28312 28274
s 28313
* 1 28274
s 28315
= 28314 28316
= 1 23350
= 23350 1
+ 373 168
* 28320 584
s 28321
+ 633 373
* 28323 591
s 28324
= 28325 1
+ 22143 585
s 28327
= 1 28312
+ 24177 1
+ 24176 1
s 28331
= 28330 28332
spec 11 22143 3894
spec 28333 585 28334
refl 28309
law 28336
subst 28329 28309 28328 28335 28337
= 28325 193
* 28323 1
+ 643 378
= 28340 28341
+ 635 5
* 28343 1
+ 17731 59
= 28344 28345
all 28346
spec 80 373 3894
spec 28347 168 28348
spec 28342 584 28349
refl 28322
law 28351
subst 28339 28321 28327 28350 28352
subst 28326 28328 28309 28338 28353
s 8171
= 23350 28355
s 1555
= 1 28323
addS 373 17
law 28359
refl 28320
law 28361
subst 28358 28320 28357 28360 28362
+ 633 112
= 1 28364
refl 1555
law 28366
subst 28365 1555 127 3894 28367
subst 6695 127 1555 28368 7645
subst 6691 28357 28320 28363 28369
refl 23321
law 28371
subst 28356 633 28320 28370 28372
subst 28319 28322 28309 28354 28373
subst 28318 23321 28309 28374 28372
refl 28311
law 28376
subst 28317 28309 23321 28375 28377
+ 28291 28302
s 28379
+ 28293 28305
s 28381
= 28382 193
= 1 28313
* 28312 1
* 24177 1
* 23259 1
+ 28386 28387
= 28385 28388
+ 28263 5
* 28390 1
* 28263 1
+ 28392 59
= 28391 28393
all 28394
spec 80 22144 3894
spec 28395 585 28396
spec 28389 28282 28397
refl 28310
law 28399
subst 28384 28310 28379 28398 28400
refl 28380
law 28402
subst 28383 28379 28310 28401 28403
addS 28291 28302
law 28405
subst 28308 28380 28311 28404 28406
subst 28308 28311 28287 28378 28407
+ 28293 193
= 28300 28409
= 1 28305
= 28305 1
* 168 2288
* 584 28281
* 28413 28414
* 591 28273
* 1 28416
= 28417 28298
* 373 8606
= 1 28419
= 28419 1
* 373 909
* 633 21912
= 28423 643
refl 28422
law 28425
subst 28424 909 584 3894 28426
+ 27973 2711
+ 6647 28428
+ 5 28429
= 1 28423
= 28423 1
+ 5 6647
* 4334 28433
* 4336 12092
= 28435 1
+ 28433 28428
+ 12092 1
+ 17 7721
= 28438 28439
spec 12740 6647 12741
spec 28440 28428 28441
* 51 28433
* 112 28433
+ 28443 28444
* 51 12092
* 127 12092
+ 28446 28447
= 28448 1
+ 28433 28444
+ 12092 28447
= 28451 28438
= 28447 1
+ 2711 27973
spec 8689 27973 8690
* 112 6647
+ 148 28456
* 127 6658
+ 146 28458
= 28459 1
+ 2711 28456
+ 7699 28458
= 28462 8687
= 28458 1
* 5 421
* 17 5136
= 28466 70
refl 28465
law 28468
subst 28467 421 6658 12164 28469
* 2711 17
* 7699 1
* 17 5225
= 28472 28473
spec 10971 112 10972
spec 28474 17 28475
* 148 17
* 146 112
= 28478 2648
refl 28477
law 28480
subst 28479 148 2711 8695 28481
= 1 28478
* 146 1
* 127 70
= 28484 28485
spec 19337 5 19338
spec 28486 17 28487
subst 28483 28477 28456 28488 28481
subst 28464 28477 28471 28482 28489
subst 28464 28471 28465 28476 28490
subst 28464 28465 27973 28470 28491
refl 28461
law 28493
subst 28463 28456 27973 28492 28494
+ 1 28458
= 28459 28496
refl 28457
law 28498
subst 28497 148 2711 8695 28499
subst 28460 28461 28454 28495 28500
* 127 25
+ 146 5225
= 28502 28503
* 274 8
+ 8909 10667
= 28505 28506
all 28507
spec 74 112 3894
spec 28508 5 28509
spec 28504 6647 28510
subst 28453 28457 28454 28501 28511
subst 28453 28454 28428 28455 28512
refl 28450
law 28514
subst 28452 28444 28428 28513 28515
+ 1 28447
= 28448 28517
= 28446 1
* 51 6647
+ 240 28520
+ 8835 27126
= 28522 1
+ 5 28520
+ 17 27126
= 28525 25
spec 56 6647 3894
refl 28524
law 28528
subst 28526 28520 6647 28527 28529
+ 1 27126
= 28522 28531
refl 28521
law 28533
subst 28532 240 5 8846 28534
subst 28523 28524 28433 28530 28535
spec 27146 6647 27147
subst 28519 28521 28433 28536 28537
refl 28445
law 28539
subst 28518 28443 28433 28538 28540
subst 28449 28450 28437 28516 28541
spec 8853 28433 8859
subst 28436 28445 28437 28542 28543
subst 28436 28437 28430 28442 28544
* 4334 909
* 4336 21912
= 28547 8851
= 21912 1
* 4563 5
* 4334 17
= 28551 1
+ 240 69
+ 8835 421
= 28554 1
+ 5 69
+ 17 421
= 28557 25
refl 28556
law 28559
subst 28558 69 6647 10980 28560
= 28554 27998
refl 28553
law 28563
subst 28562 240 5 8846 28564
subst 28555 28556 28433 28561 28565
= 27216 27219
spec 8857 17 8858
spec 28567 5 28568
subst 28552 28553 28433 28566 28569
= 21912 7712
refl 909
law 28572
subst 28571 168 4563 15345 28573
subst 28549 28550 28433 28570 28574
refl 28546
law 28576
subst 28548 909 28433 28575 28577
* 1 21912
= 28423 28579
subst 28580 373 4334 8882 28426
subst 28432 28546 28434 28578 28581
subst 28432 28434 28430 28545 28582
subst 28431 28422 28430 28583 28426
* 4563 8828
* 4334 12734
= 28586 1
+ 6647 27973
+ 8828 28588
+ 6658 28067
+ 12734 28590
= 28591 1
+ 2711 28588
+ 5 28593
+ 7699 28590
+ 17 28595
= 28596 25
= 28595 1
+ 6647 28454
+ 7699 28067
+ 6658 28600
= 28601 7721
refl 28599
law 28603
subst 28602 28454 28428 28455 28604
+ 7699 7721
+ 6658 8687
= 28606 28607
+ 869 8
+ 869 1
+ 5 28610
= 28609 28611
all 28612
spec 34 2711 3894
spec 28613 6647 28614
spec 28608 27973 28615
subst 28598 28599 28429 28605 28616
refl 28594
law 28618
subst 28597 28593 28429 28617 28619
spec 12737 28588 12742
subst 28592 28594 28430 28620 28621
* 51 8828
* 17 8828
+ 28623 28624
* 51 12734
* 112 12734
+ 28626 28627
= 28628 1
+ 8828 28624
+ 12734 28627
= 28631 12735
= 28627 1
+ 69 28103
* 112 7699
+ 421 28635
= 28636 1
+ 6647 28103
+ 6658 28635
= 28639 7721
= 28635 1
* 6647 112
spec 10967 112 10973
* 421 127
= 28644 8412
refl 28113
law 28646
subst 28645 69 6647 10980 28647
= 1 28644
spec 10987 112 10993
subst 28649 28113 28103 28650 28647
subst 28641 28113 28642 28648 28651
subst 28641 28642 27973 28643 28652
refl 28638
law 28654
subst 28640 28103 27973 28653 28655
+ 1 28635
= 28636 28657
refl 28634
law 28659
subst 28658 69 6647 10980 28660
subst 28637 28638 28588 28656 28661
* 112 25
+ 421 328
= 28663 28664
spec 11642 5 11643
spec 28665 2711 28666
subst 28633 28634 28588 28662 28667
refl 28630
law 28669
subst 28632 28624 28588 28668 28670
+ 1 28627
= 28628 28672
= 28626 1
+ 240 27783
* 51 7699
+ 8835 28676
= 28677 1
+ 5 27783
+ 17 28676
= 28680 25
spec 56 2711 3894
refl 28679
law 28683
subst 28681 27783 2711 28682 28684
+ 1 28676
= 28677 28686
refl 28675
law 28688
subst 28687 240 5 8846 28689
subst 28678 28679 8828 28685 28690
spec 27146 2711 27147
subst 28674 28675 8828 28691 28692
refl 28625
law 28694
subst 28673 28623 8828 28693 28695
subst 28629 28630 28589 28671 28696
spec 28567 8828 28568
subst 28587 28625 28589 28697 28698
subst 28587 28589 28430 28622 28699
* 4563 2288
* 4334 8606
= 28702 27216
refl 28701
law 28704
subst 28703 2288 8828 8886 28705
* 1 8606
= 28419 28707
refl 28413
law 28709
subst 28708 168 4563 15345 28710
subst 28421 28701 28585 28706 28711
subst 28421 28585 28430 28700 28712
subst 28421 28430 28422 28584 28713
subst 28421 28422 22143 28427 28714
subst 28420 28413 22143 28715 28710
* 24176 1
= 28717 28298
= 1 28416
= 28416 1
* 584 373
* 28721 22143
* 591 633
* 28723 24176
* 1 24176
= 28724 28725
spec 8172 373 8173
refl 28722
law 28728
subst 28726 28721 22143 28727 28729
= 1 28724
* 28723 1
* 591 643
= 28732 28733
spec 15012 373 15013
spec 28734 22143 28735
subst 28731 28722 28414 28736 28729
subst 28720 28722 28247 28730 28737
refl 28414
law 28739
subst 28719 28414 28247 28738 28740
refl 28248
law 28742
subst 28718 28247 28414 28741 28743
subst 28418 22143 28413 28716 28744
* 8606 1
* 23259 28746
* 28419 8170
= 28747 28748
* 23305 59
* 640 13137
= 28750 28751
all 28752
* 9685 59
* 1476 70
= 28754 28755
all 28756
all 28757
spec 427 168 3894
spec 28758 584 28759
spec 28753 2288 28760
spec 28749 28281 28761
subst 28412 28415 28248 28745 28762
refl 28302
law 28764
subst 28411 28302 28248 28763 28765
refl 28296
law 28767
subst 28410 28248 28302 28766 28768
subst 28301 28304 28287 28408 28769
+ 28293 1
= 28294 28771
refl 28292
law 28773
subst 28772 28246 28249 3894 28774
subst 28295 28296 28287 28770 28775
+ 28274 1
* 24177 28777
+ 28293 28386
= 28778 28779
* 28263 8
+ 28264 28392
= 28781 28782
all 28783
spec 74 22144 3894
spec 28784 28282 28785
spec 28780 1 28786
subst 28290 28292 28287 28776 28787
mp 28288 28289 28788
intro 28789
mp 28280 28284 28790
intro 28791
mp 28272 3894 28792
intro 28793
gen 28794
mp 28252 28261 28795
intro 28796
dne 28797
mp 28245 3894 28798
intro 28799
gen 28800
mp 28171 28236 28801
intro 28802
dne 28803
mp 28168 3894 28804
intro 28805
gen 28806
mp 450 3894 28807
intro 28808
dne 28809
intro 28810
intro 28811
intro 28812
intro 28813
gen 28814
gen 28815
gen 28816
gen 28817
mp 473 28158 28818
intro 28819
* 5136 69
= 28821 1
* 112 83
* 112 69
* 127 28824
= 28825 1
* 112 19554
* 146 148
= 1 28828
spec 28486 70 28487
refl 423
law 28831
subst 28829 423 28827 28830 28832
= 28825 5225
= 28824 1
* 17 148
= 1 28836
= 28836 1
= 28836 70
refl 19554
law 28840
subst 28839 70 7712 11617 28841
subst 28838 28101 27969 28122 28842
subst 28837 19554 27969 28843 28841
* 17 64
= 28456 1
* 1 69
= 28465 59
refl 28847
law 28849
subst 28848 69 6647 10980 28850
* 7712 5
spec 11610 5 11612
* 70 5
= 28477 7712
refl 28854
law 28856
subst 28855 70 7712 11617 28857
= 1 28477
spec 10970 5 11622
subst 28859 28854 28845 28860 28857
subst 28846 28854 28852 28858 28861
subst 28846 28852 28847 28853 28862
subst 28846 28847 27969 28851 28863
= 28824 328
refl 83
law 28866
subst 28865 59 64 19591 28867
subst 28835 28845 27969 28864 28868
subst 28835 27969 19554 28844 28869
refl 28823
law 28871
subst 28834 83 19554 28870 28872
subst 28826 28827 423 28833 28873
spec 27060 59 27061
subst 28822 28823 423 28874 28875
gen 28876
gen 28877
gen 28878
gen 28879
mp 428 28820 28880
intro 28881
spec 236 1 3894
mp 235 28883 3894
* 17 27636
s 28885
= 1503 28886
imp 28887 89
all 28888
imp 28889 89
s 59
* 6 28891
= 28892 414
spec 28888 28891 3894
* 193 6686
* 1 1
* 1 28896
s 28897
= 28895 28898
subst 5138 5 193 3894 5223
* 6 5
s 28901
* 22376 28902
= 28903 1
+ 28896 28897
+ 28896 28905
+ 28896 28906
+ 1 28907
+ 1 28908
+ 1 28909
+ 51 28910
+ 51 28911
* 193 193
* 193 28913
s 28914
* 6 6
* 6 28916
s 28917
= 1 28918
= 28918 1
+ 28911 51
+ 412 413
+ 412 28922
+ 412 28923
+ 5 28924
+ 5 28925
+ 5 28926
+ 51 28927
+ 28928 51
= 28929 1
+ 28910 51
+ 51 28931
+ 28927 51
+ 51 28933
= 28934 231
= 28933 1
+ 51 28909
+ 1 28937
spec 12199 28909 12201
+ 28909 51
+ 1 28940
+ 28926 51
+ 5 28942
= 28943 8
= 28942 1
+ 51 28908
+ 1 28946
spec 12199 28908 12201
+ 28908 51
+ 1 28949
+ 28925 51
+ 5 28951
= 28952 8
= 28951 1
+ 51 28907
+ 1 28955
spec 12199 28907 12201
+ 28907 51
+ 1 28958
+ 28924 51
+ 5 28960
= 28961 8
= 28960 1
+ 51 28906
+ 28896 28964
+ 412 231
+ 412 1
+ 51 28967
= 28966 28968
+ 27636 8
+ 27636 1
+ 5 28971
= 28970 28972
all 28973
spec 34 28896 3894
spec 28974 51 28975
spec 28969 28906 28976
+ 28906 51
+ 28896 28978
+ 28923 51
+ 412 28980
= 28981 28967
= 28980 1
+ 51 28905
+ 28896 28984
spec 28969 28905 28976
+ 28905 51
+ 28896 28987
+ 28922 51
+ 412 28989
= 28990 28967
= 28989 1
+ 51 28897
+ 28896 28993
spec 28969 28897 28976
+ 28897 51
+ 28896 28996
+ 413 51
+ 412 28998
= 28999 28967
+ 413 1
+ 1 413
= 29001 29002
spec 15 28897 3894
spec 29003 51 29004
refl 28997
law 29006
subst 29000 28996 28993 29005 29007
+ 28922 1
+ 412 29001
= 29009 29010
+ 27636 5
+ 29012 1
= 29013 28970
all 29014
spec 23 28896 3894
spec 29015 28897 29016
spec 29011 51 29017
subst 28992 28997 28994 29008 29018
subst 28992 28994 28984 28995 29019
refl 28988
law 29021
subst 28991 28987 28984 29020 29022
+ 28923 1
+ 412 29009
= 29024 29025
spec 29015 28905 29016
spec 29026 51 29027
subst 28983 28988 28985 29023 29028
subst 28983 28985 28964 28986 29029
refl 28979
law 29031
subst 28982 28978 28964 29030 29032
+ 28924 1
+ 412 29024
= 29034 29035
spec 29015 28906 29016
spec 29036 51 29037
subst 28963 28979 28965 29033 29038
subst 28963 28965 28955 28977 29039
refl 28959
law 29041
subst 28962 28958 28955 29040 29042
+ 28925 1
+ 5 29034
= 29044 29045
spec 22 28907 12211
spec 29046 51 29047
subst 28954 28959 28956 29043 29048
subst 28954 28956 28946 28957 29049
refl 28950
law 29051
subst 28953 28949 28946 29050 29052
+ 28926 1
+ 5 29044
= 29054 29055
spec 22 28908 12211
spec 29056 51 29057
subst 28945 28950 28947 29053 29058
subst 28945 28947 28937 28948 29059
refl 28941
law 29061
subst 28944 28940 28937 29060 29062
+ 28927 1
+ 5 29054
= 29064 29065
spec 22 28909 12211
spec 29066 51 29067
subst 28936 28941 28938 29063 29068
subst 28936 28938 28911 28939 29069
refl 28932
law 29071
subst 28935 28931 28911 29070 29072
+ 28928 1
+ 51 29064
= 29074 29075
spec 4350 28910 4351
spec 29076 51 29077
subst 28930 28932 28912 29073 29078
s 28911
= 1 28929
+ 28911 0
s 29082
+ 28928 0
s 29084
= 29085 193
add0 28911
law 29087
refl 29083
law 29089
subst 29086 29082 28911 29088 29090
addS 28911 0
law 29092
subst 28930 29083 29080 29091 29093
refl 28921
law 29095
subst 29081 28921 29080 29094 29096
= 28918 193
= 28917 1
+ 1 28896
+ 1 29100
+ 51 29101
* 231 29102
+ 5 412
+ 5 29104
+ 51 29105
* 4346 29106
= 29107 1
+ 1 28906
+ 29102 29109
+ 5 28923
+ 29106 29111
= 29112 1
+ 29101 29109
+ 51 29114
+ 29105 29111
+ 51 29116
= 29117 231
= 29116 1
+ 29100 29109
+ 1 29120
+ 29104 29111
+ 5 29122
= 29123 8
= 29122 1
+ 28896 29109
+ 1 29126
+ 412 29111
+ 5 29128
= 29129 8
+ 412 8
+ 5 28967
= 29131 29132
spec 28974 1 28975
spec 29133 28906 29134
refl 29127
law 29136
subst 29130 29126 28908 29135 29137
+ 29104 1
= 29139 29132
spec 22 28896 12211
spec 29140 29109 29141
subst 29125 29127 28909 29138 29142
refl 29121
law 29144
subst 29124 29120 28909 29143 29145
+ 29105 1
+ 5 29139
= 29147 29148
spec 22 29100 12211
spec 29149 29109 29150
subst 29119 29121 28910 29146 29151
refl 29115
law 29153
subst 29118 29114 28910 29152 29154
+ 29106 1
+ 51 29147
= 29156 29157
spec 4350 29101 4351
spec 29158 29109 29159
subst 29113 29115 28911 29155 29160
* 51 29102
* 1 29102
+ 29162 29163
* 51 29106
* 5 29106
+ 29165 29166
= 29167 1
+ 29102 29163
+ 29106 29166
= 29170 29156
= 29166 1
* 1 29101
+ 52 29173
* 5 29105
+ 11653 29175
= 29176 1
+ 1 29173
+ 5 29175
= 29179 8
= 29175 1
* 1 29100
+ 28896 29182
* 5 29104
+ 412 29184
= 29185 28967
* 5 8
+ 412 59
= 29187 29188
spec 73 1 11664
spec 29189 28896 29190
refl 29183
law 29192
subst 29186 29182 28905 29191 29193
spec 29189 29100 29190
subst 29181 29183 28906 29194 29195
refl 29178
law 29197
subst 29180 29173 28906 29196 29198
+ 1 29175
= 29176 29200
refl 29174
law 29202
subst 29201 52 1 11657 29203
subst 29177 29178 29109 29199 29204
spec 11663 29101 11665
subst 29172 29174 29109 29205 29206
refl 29169
law 29208
subst 29171 29163 29109 29207 29209
+ 1 29166
= 29167 29211
= 29165 1
* 51 29101
+ 10314 29214
* 51 29105
+ 10314 29216
= 29217 1
+ 51 29214
+ 51 29216
= 29220 231
= 29216 1
* 51 29100
+ 55 29223
* 51 29104
+ 240 29225
= 29226 1
+ 1 29223
+ 5 29225
= 29229 8
= 29225 1
* 51 28896
+ 55 29232
* 51 412
+ 240 29234
= 29235 1
+ 1 29232
+ 5 29234
= 29238 8
spec 56 28896 3894
refl 29237
law 29241
subst 29239 29232 28896 29240 29242
+ 1 29234
= 29235 29244
refl 29233
law 29246
subst 29245 55 1 20005 29247
subst 29236 29237 29100 29243 29248
spec 19492 1 19493
spec 19491 28896 29250
subst 29231 29233 29100 29249 29251
refl 29228
law 29253
subst 29230 29223 29100 29252 29254
+ 1 29225
= 29226 29256
refl 29224
law 29258
subst 29257 55 1 20005 29259
subst 29227 29228 29101 29255 29260
spec 19491 29100 29250
subst 29222 29224 29101 29261 29262
refl 29219
law 29264
subst 29221 29214 29101 29263 29265
+ 1 29216
= 29217 29267
refl 29215
law 29269
subst 29268 10314 51 10315 29270
subst 29218 29219 29102 29266 29271
spec 27801 29101 27802
subst 29213 29215 29102 29272 29273
refl 29164
law 29275
subst 29212 29162 29102 29274 29276
subst 29168 29169 29110 29210 29277
spec 8857 1 8858
spec 8856 29102 29279
subst 29108 29164 29110 29278 29280
subst 29108 29110 28911 29161 29281
* 231 28913
* 4346 28916
= 29284 8854
= 28916 1
* 231 231
* 4346 4346
= 29288 1
+ 231 29100
spec 4349 29100 28223
* 1 231
+ 27799 29292
* 51 4346
* 5 4346
+ 29294 29295
= 29296 1
+ 231 29292
+ 4346 29295
= 29299 4347
= 29295 1
+ 52 28896
+ 11653 412
+ 1 412
= 29303 29304
refl 29302
law 29306
subst 29305 52 1 11657 29307
spec 11663 1 11665
subst 29301 29302 29100 29308 29309
refl 29298
law 29311
subst 29300 29292 29100 29310 29312
+ 1 29295
= 29296 29314
= 29294 1
+ 10314 240
= 29317 1
+ 51 55
+ 51 240
= 29320 231
refl 29319
law 29322
subst 29321 55 1 20005 29323
+ 1 240
= 29317 29325
refl 27800
law 29327
subst 29326 10314 51 10315 29328
subst 29318 29319 231 29324 29329
spec 27801 1 27802
subst 29316 27800 231 29330 29331
refl 29293
law 29333
subst 29315 27799 231 29332 29334
subst 29297 29298 29290 29313 29335
spec 8856 231 29279
subst 29289 29293 29290 29336 29337
subst 29289 29290 29102 29291 29338
* 231 193
* 4346 6
= 29341 8854
refl 29340
law 29343
subst 29342 193 231 8046 29344
* 1 6
= 28916 29346
refl 28913
law 29348
subst 29347 193 231 8046 29349
subst 29286 29340 29287 29345 29350
subst 29286 29287 29102 29339 29351
refl 29283
law 29353
subst 29285 28913 29102 29352 29354
* 1 28916
= 28917 29356
refl 28914
law 29358
subst 29357 193 231 8046 29359
subst 29099 29283 29103 29355 29360
subst 29099 29103 28911 29282 29361
refl 28915
law 29363
subst 29098 28914 28911 29362 29364
subst 28920 29080 28921 29097 29365
subst 28920 28921 28912 29079 29366
subst 28919 28915 28912 29367 29364
+ 51 231
+ 51 29100
* 29369 29370
+ 51 4346
+ 51 29104
* 29372 29373
= 29374 1
+ 1 29109
+ 51 29376
+ 29370 29377
+ 5 29111
+ 51 29379
+ 29373 29380
= 29381 1
+ 29100 29377
+ 51 29383
+ 29104 29380
+ 51 29385
= 29386 231
= 29385 1
+ 28896 29377
+ 1 29389
+ 412 29380
+ 5 29391
= 29392 8
= 29391 1
+ 28896 29376
+ 51 29395
+ 412 29379
+ 51 29397
= 29398 231
= 29397 1
spec 29133 29109 29134
subst 29400 29127 28909 29138 29401
refl 29396
law 29403
subst 29399 29395 28909 29402 29404
spec 28969 29376 28976
subst 29394 29396 28937 29405 29406
refl 29390
law 29408
subst 29393 29389 28937 29407 29409
spec 29140 29377 29141
subst 29388 29390 28938 29410 29411
subst 29388 28938 28911 28939 29412
refl 29384
law 29414
subst 29387 29383 28911 29413 29415
+ 29373 1
+ 51 29139
= 29417 29418
spec 4350 29100 4351
spec 29419 29377 29420
subst 29382 29384 28912 29416 29421
* 51 29370
* 231 29370
+ 29423 29424
* 51 29373
* 4346 29373
+ 29426 29427
= 29428 1
+ 29370 29424
+ 29373 29427
= 29431 29417
= 29427 1
+ 1 28905
+ 29370 29434
+ 5 28922
+ 29373 29436
= 29437 1
+ 29100 29434
+ 51 29439
+ 29104 29436
+ 51 29441
= 29442 231
= 29441 1
+ 28896 29434
+ 1 29445
+ 412 29436
+ 5 29447
= 29448 8
spec 29133 28905 29134
refl 29446
law 29451
subst 29449 29445 29109 29450 29452
spec 29140 29434 29141
subst 29444 29446 29376 29453 29454
refl 29440
law 29456
subst 29443 29439 29376 29455 29457
spec 29419 29434 29420
subst 29438 29440 29377 29458 29459
* 1 29370
+ 29423 29461
* 5 29373
+ 29426 29463
= 29464 1
+ 29370 29461
+ 29373 29463
= 29467 29417
= 29463 1
+ 52 29182
+ 11653 29184
= 29471 1
+ 1 29182
+ 5 29184
= 29474 8
refl 29473
law 29476
subst 29475 29182 28905 29191 29477
+ 1 29184
= 29471 29479
refl 29470
law 29481
subst 29480 52 1 11657 29482
subst 29472 29473 29434 29478 29483
spec 11663 29100 11665
subst 29469 29470 29434 29484 29485
refl 29466
law 29487
subst 29468 29461 29434 29486 29488
+ 1 29463
= 29464 29490
= 29426 1
+ 10314 29223
+ 10314 29225
= 29494 1
+ 51 29223
+ 51 29225
= 29497 231
refl 29496
law 29499
subst 29498 29223 29100 29252 29500
= 29494 29256
refl 29493
law 29503
subst 29502 10314 51 10315 29504
subst 29495 29496 29370 29501 29505
spec 27801 29100 27802
subst 29492 29493 29370 29506 29507
refl 29462
law 29509
subst 29491 29423 29370 29508 29510
subst 29465 29466 29435 29489 29511
spec 8856 29370 29279
subst 29433 29462 29435 29512 29513
subst 29433 29435 29377 29460 29514
refl 29430
law 29516
subst 29432 29424 29377 29515 29517
+ 1 29427
= 29428 29519
refl 29425
law 29521
subst 29520 29423 29370 29508 29522
subst 29429 29430 29378 29518 29523
* 29372 1
+ 55 8854
= 29525 29526
spec 8857 231 8858
spec 29527 29370 29528
subst 29375 29425 29378 29524 29529
subst 29375 29378 28912 29422 29530
* 193 1
s 29532
* 29369 29533
* 29372 28902
= 29535 29525
= 28902 1
+ 29100 51
+ 29104 51
= 29539 1
+ 51 28896
+ 1 29541
spec 12199 28896 12201
+ 28896 51
+ 1 29544
+ 412 51
+ 5 29546
= 29547 8
= 28967 29304
spec 15 28896 3894
spec 29549 51 29550
refl 29545
law 29552
subst 29548 29544 29541 29551 29553
spec 29140 51 29141
subst 29540 29545 29542 29554 29555
subst 29540 29542 29370 29543 29556
s 29100
= 1 29539
+ 29100 0
s 29560
+ 29104 0
s 29562
= 29563 193
add0 29100
law 29565
refl 29561
law 29567
subst 29564 29560 29100 29566 29568
addS 29100 0
law 29570
subst 29540 29561 29558 29569 29571
refl 29538
law 29573
subst 29559 29538 29558 29572 29574
= 28902 193
= 28901 1
* 231 1
* 4346 5
= 29579 1
+ 55 28896
+ 240 412
= 29582 29304
refl 29581
law 29584
subst 29583 55 1 20005 29585
spec 8856 1 29279
subst 29580 29581 29100 29586 29587
= 28901 64
refl 29532
law 29590
subst 29589 193 231 8046 29591
subst 29577 29578 29100 29588 29592
refl 29533
law 29594
subst 29576 29532 29100 29593 29595
subst 29537 29558 29538 29575 29596
subst 29537 29538 29370 29557 29597
refl 29534
law 29599
subst 29536 29533 29370 29598 29600
* 1 28902
= 28903 29602
s 193
= 22376 1
+ 231 51
+ 4346 51
= 29607 1
+ 51 8016
+ 51 8019
= 29610 231
refl 29609
law 29612
subst 29611 8016 231 8018 29613
spec 4349 51 28223
subst 29608 29609 29369 29614 29615
s 231
= 1 29607
+ 231 0
s 29619
+ 4346 0
s 29621
= 29622 193
add0 231
law 29624
refl 29620
law 29626
subst 29623 29619 231 29625 29627
addS 231 0
law 29629
subst 29608 29620 29617 29628 29630
refl 29606
law 29632
subst 29618 29606 29617 29631 29633
= 22376 193
refl 29604
law 29636
subst 29635 193 231 8046 29637
subst 29605 29617 29606 29634 29638
subst 29605 29606 29369 29616 29639
* 29604 29533
refl 29641
law 29642
subst 29603 29604 29369 29640 29643
subst 28904 29534 29371 29601 29644
subst 28904 29371 28912 29531 29645
subst 28904 28912 28915 29368 29646
subst 28899 193 5 28900 29647
mp 28893 28894 29648
intro 29649
mp 28890 3894 29650
intro 29651
gen 29652
mp 196 28884 29653
intro 29654
dne 29655
intro 29656
gen 29657
mp 420 28882 29658
intro 29659
imp 400 89
all 29661
= 24551 17
imp 29663 89
all 29664
imp 29665 89
imp 29666 89
imp 688 29667
imp 29668 89
imp 29669 89
all 29670
imp 29671 89
* 193 5
spec 390 29673 3894
spec 29672 17 29674
imp 696 89
all 29676
imp 29677 89
spec 29676 1 3894
imp 24558 696
* 453 1
+ 29681 5
= 29682 584
imp 29683 89
all 29684
imp 29685 89
imp 29686 89
imp 21877 29687
imp 29688 89
imp 29689 21886
all 29690
= 393 591
imp 29692 89
all 29693
imp 29694 89
imp 29695 89
imp 264 29696
imp 29697 89
= 591 266
imp 29699 89
all 29700
imp 29701 89
imp 29702 89
imp 264 29703
imp 29704 89
imp 29698 29705
all 29706
all 29707
spec 404 112 3894
spec 29708 17 29709
spec 29691 5 29710
spec 29680 1 29711
mp 400 29712 3894
mp 273 29679 29713
intro 29714
mp 29678 3894 29715
intro 29716
gen 29717
mp 29662 29675 29718
intro 29719
dne 29720
gen 29721
gen 29722
gen 29723
mp 411 29660 29724
intro 29725
mp 399 3894 24697
intro 29727
dne 29728
mp 264 3894 29729
mp 397 3894 3894
intro 29731
intro 29732
mp 399 3894 29733
intro 29734
dne 29735
spec 536 1 3894
= 1 24710
subst 29738 393 127 3894 24718
subst 5135 393 266 24719 29739
mp 267 29737 29740
intro 29741
mp 538 3894 29742
intro 29743
gen 29744
mp 396 29736 29745
intro 29746
dne 29747
mp 270 29730 29748
intro 29749
intro 29750
gen 29751
gen 29752
gen 29753
gen 29754
mp 405 29726 29755
intro 29756
= 379 168
imp 29758 89
all 29759
imp 29760 89
imp 29761 89
imp 377 29762
imp 29763 89
imp 29764 89
all 29765
imp 29766 89
imp 389 29767
all 29768
= 7 168
imp 29770 89
all 29771
imp 29772 89
+ 1503 5
= 29774 0
imp 29775 89
all 29776
imp 29777 89
imp 29778 89
imp 29773 29779
imp 29780 89
imp 29781 89
all 29782
imp 29783 89
ind 389
+ 58 0
= 29786 0
imp 29787 89
all 29788
imp 29789 89
imp 29790 89
imp 314 29791
imp 29792 89
spec 29782 0 3894
mp 314 3894 28173
* 193 0
+ 29796 0
= 29797 0
spec 29788 0 3894
* 6 0
+ 29800 0
= 29801 1
mul0 193
law 29803
add0 29796
law 29805
subst 29802 29796 0 29804 29806
mp 29798 29799 29807
intro 29808
mp 29790 29795 29809
intro 29810
mp 29793 29794 29811
intro 29812
mp 29784 29785 29813
+ 643 5
= 29815 373
imp 29816 89
all 29817
imp 29818 89
imp 29819 89
imp 16890 29820
imp 29821 89
imp 29822 89
all 29823
imp 29824 89
mp 383 3894 3894
intro 29826
intro 29827
mp 385 3894 29828
intro 29829
dne 29830
+ 17731 5
= 29832 633
imp 29833 89
all 29834
imp 29835 89
imp 29836 89
imp 27401 29837
imp 29838 89
imp 29839 89
all 29840
imp 29841 89
= 6 373
imp 29843 89
= 16378 633
imp 29845 89
all 29846
imp 29847 89
+ 643 168
= 29849 373
imp 29850 89
all 29851
imp 29852 89
imp 29853 89
imp 29848 29854
imp 29855 89
spec 29840 6 3894
imp 28202 89
imp 29858 16441
imp 3635 29859
spec 210 6 3894
spec 29860 373 29861
mp 23942 29862 3894
mp 29844 29863 3894
mp 29848 3894 29864
+ 378 6
= 29866 168
spec 29851 1 3894
+ 640 168
= 29869 1
s 379
s 24740
= 29872 193
refl 29871
law 29874
subst 29873 379 17 3894 29875
addS 378 5
law 29877
subst 29870 29871 168 29876 29878
mp 29867 29868 29879
intro 29880
mp 29853 29865 29881
intro 29882
mp 29856 29857 29883
intro 29884
mp 29842 3894 29885
intro 29886
+ 643 0
= 29888 373
imp 29889 89
all 29890
imp 29891 89
imp 29892 89
imp 17597 29893
imp 29894 89
spec 29840 0 3894
spec 314 112 3894
mp 17597 3894 29897
* 373 193
+ 29899 0
= 29900 168
spec 29890 193 3894
+ 25142 0
= 29903 1
+ 378 373
= 24988 1
+ 64 1
+ 64 168
= 29907 29908
= 1 633
= 1 168
refl 6
law 29912
subst 29911 6 373 3894 29913
refl 373
law 29915
subst 29910 373 6 29914 29916
+ 58 6
refl 29918
law 29919
subst 29909 6 373 29917 29920
subst 29906 29866 168 29879 29921
mulS 373 1
law 29923
add0 29899
law 29925
subst 29904 29899 29905 29924 29926
subst 29904 29905 168 29922 29927
mp 29901 29902 29928
intro 29929
mp 29892 29898 29930
intro 29931
mp 29895 29896 29932
intro 29933
mp 29842 3894 29934
intro 29935
mp 29844 29887 29936
intro 29937
dne 29938
mp 29842 3894 29939
intro 29940
gen 29941
mp 382 29831 29942
intro 29943
dne 29944
intro 29945
mp 385 3894 24879
intro 29947
dne 29948
mp 377 29946 29949
mp 29825 3894 29950
intro 29951
gen 29952
mp 388 3894 29953
intro 29954
dne 29955
intro 29956
gen 29957
mp 29769 29814 29958
gen 29959
mp 391 29757 29960
intro 29961
imp 16446 358
imp 235 29963
all 29964
imp 29965 362
imp 29966 89
imp 29967 89
imp 235 29968
imp 29969 89
imp 29970 89
all 29971
imp 29972 89
imp 370 29973
all 29974
imp 15828 358
imp 235 29976
all 29977
imp 29978 200
imp 29979 89
imp 29980 89
imp 235 29981
imp 29982 89
imp 29983 89
all 29984
imp 29985 89
ind 370
= 59 168
imp 29988 89
all 29989
imp 29990 89
imp 15828 29991
imp 235 29992
all 29993
imp 102 89
imp 29994 29995
imp 29996 89
imp 29997 89
imp 314 29998
imp 29999 89
spec 29984 193 3894
= 231 0
imp 30002 89
all 30003
imp 30004 89
spec 181 0 3894
spec 3907 1 3908
spec 3906 0 30007
mp 235 30008 3894
mp 15828 30009 3894
mp 30005 30006 30010
intro 30011
dne 30012
intro 30013
intro 30014
gen 30015
mp 29994 3894 30016
mp 102 30017 24533
intro 30018
mp 29997 29795 30019
intro 30020
mp 30000 30001 30021
intro 30022
mp 29986 29987 30023
= 8 633
imp 30025 89
all 30026
imp 30027 89
imp 30028 358
imp 235 30029
all 30030
imp 30031 10149
imp 30032 89
imp 30033 89
imp 235 30034
imp 30035 89
imp 30036 89
all 30037
imp 30038 89
* 5 168
= 231 30040
imp 30041 89
all 30042
imp 30043 89
= 59 12037
imp 30045 89
all 30046
imp 30047 89
imp 16446 30048
imp 235 30049
all 30050
= 113 30040
imp 30052 89
all 30053
imp 30054 89
imp 30055 89
imp 30051 30056
imp 30057 89
imp 30058 89
imp 30044 30059
imp 30060 89
spec 30037 29346 3894
= 231 168
imp 30063 89
all 30064
imp 30065 89
spec 325 6 8470
mp 235 30067 3894
spec 314 5 3894
mp 30066 30068 30069
mp 30044 3894 30070
imp 29911 89
= 70 112
imp 30073 89
all 30074
imp 30075 89
= 70 148
imp 30077 89
all 30078
imp 30079 89
imp 30076 30080
spec 339 1 3894
spec 338 5 30082
spec 30081 168 30083
imp 436 488
imp 235 30085
spec 30086 1 3894
mp 235 30087 3894
spec 341 17 27519
spec 209 168 25229
mp 16446 30090 3894
mp 30072 30091 3894
mp 377 30089 30092
mp 354 30088 30093
mp 358 30084 30094
mp 30048 3894 30095
intro 30096
= 64 30040
spec 30046 5 3894
= 7712 12037
subst 5227 1 168 3894 5339
= 378 15245
spec 66 168 3894
spec 30102 5 30103
subst 30100 168 1 30101 30104
mp 30098 30099 30105
intro 30106
mp 30048 3894 30107
intro 30108
mp 30072 30097 30109
intro 30110
dne 30111
intro 30112
intro 30113
gen 30114
mp 30051 3894 30115
= 8 30040
imp 30117 89
all 30118
imp 30119 89
spec 23739 1 23740
spec 25373 29346 30121
mp 121 30122 3894
spec 349 1 3894
spec 348 6 30124
mp 30066 30125 30069
mp 30120 30123 30126
mp 30055 30116 30127
intro 30128
mp 30058 30071 30129
intro 30130
mp 30061 30062 30131
intro 30132
intro 30133
mp 121 3894 3894
intro 30135
intro 30136
mp 363 3894 30137
intro 30138
dne 30139
mp 121 30134 30140
intro 30141
mp 361 3894 3894
intro 30143
intro 30144
mp 363 3894 30145
intro 30146
dne 30147
mp 361 30142 30148
intro 30149
mp 364 3894 3894
intro 30151
intro 30152
mp 366 3894 30153
intro 30154
dne 30155
mp 364 30150 30156
intro 30157
mp 366 3894 23907
intro 30159
dne 30160
mp 235 30158 30161
intro 30162
mp 367 30163 3894
mp 30039 3894 30164
intro 30165
gen 30166
mp 369 3894 30167
intro 30168
dne 30169
intro 30170
gen 30171
mp 29975 30024 30172
gen 30173
mp 372 29962 30174
intro 30175
+ 12103 1
= 30177 69
imp 30178 89
all 30179
imp 30180 89
= 25 12103
imp 30182 89
all 30183
imp 30184 89
= 113 12105
imp 30186 89
all 30187
imp 30188 89
+ 12105 1
= 30190 5
imp 30191 89
all 30192
imp 30193 89
imp 30194 121
imp 30189 30195
spec 25374 11653 25375
spec 30196 59 30197
= 5 11653
spec 8996 11653 8997
= 1 12103
refl 11653
law 30202
subst 30201 11653 5 12761 30203
mp 30199 30200 30204
mp 30185 30198 30205
= 30190 148
imp 30207 89
all 30208
imp 30209 89
imp 235 30210
imp 7746 30211
= 147 8900
imp 30213 89
all 30214
imp 30215 89
imp 108 30216
imp 16713 30217
all 30218
+ 11020 1
= 30220 148
imp 30221 89
all 30222
imp 30223 89
imp 108 30224
imp 3360 30225
all 30226
all 30227
spec 157 5 3894
spec 30228 5 30229
spec 30219 51 30230
spec 30212 1 30231
mp 7736 30232 23936
mp 235 30233 3894
mp 30181 30206 30234
intro 30235
gen 30236
gen 30237
mp 350 30176 30238
intro 30239
+ 15327 1
= 30241 8019
imp 30242 89
all 30243
imp 30244 89
= 18419 18
imp 30246 89
all 30247
imp 30248 89
imp 30249 5619
all 30250
spec 166 5 3894
spec 30251 1 30252
spec 164 51 30253
= 169 8019
imp 30255 89
all 30256
imp 30257 89
= 30241 168
imp 30259 89
all 30260
imp 30261 89
+ 3950 1
= 30263 373
imp 30264 89
all 30265
imp 30266 89
= 30263 5
imp 30268 89
all 30269
imp 30270 89
imp 3635 30271
imp 30267 30272
+ 3943 1
= 30274 17
imp 30275 89
all 30276
imp 30277 89
= 30274 5
imp 30279 89
all 30280
imp 30281 89
imp 108 30282
imp 30278 30283
all 30284
spec 125 8019 3894
spec 30285 6 30286
spec 30273 8016 30287
= 8019 6
imp 28205 30271
spec 110 8019 3894
spec 30290 6 30291
subst 29911 6 4346 28216 29913
subst 28205 4346 6 30293 28203
mp 30289 30292 30294
mp 30262 30288 30295
= 7 8019
imp 30297 89
all 30298
imp 30299 89
= 737 168
imp 30301 89
all 30302
imp 30303 89
imp 186 3635
imp 30304 30305
spec 9881 193 9882
spec 30306 8016 30307
mp 173 30308 3894
= 193 8016
spec 8011 8016 8012
subst 8020 8016 231 8018 8036
subst 8010 231 8016 30312 8046
mp 30310 30311 30313
mp 30300 30309 30314
mp 30258 30296 30315
mp 30245 30254 30316
intro 30317
gen 30318
gen 30319
mp 343 30240 30320
intro 30321
= 5225 421
imp 30323 89
all 30324
imp 30325 89
* 112 64
= 30327 69
spec 30324 64 3894
= 11001 1
* 328 5
= 11019 7712
refl 30331
law 30333
subst 30332 328 17 3894 30334
= 1 11019
spec 19337 1 19338
spec 10990 5 30337
subst 30336 30331 30327 30338 30334
subst 30330 30331 69 30335 30339
mp 30328 30329 30340
intro 30341
mp 30326 3894 30342
intro 30343
gen 30344
mp 331 3894 30345
intro 30346
dne 30347
intro 30348
gen 30349
gen 30350
gen 30351
mp 340 30322 30352
intro 30353
+ 10314 1
= 30355 69
imp 30356 89
all 30357
imp 30358 89
= 231 10314
imp 30360 89
all 30361
imp 30362 89
= 30355 5
imp 30364 89
all 30365
imp 30366 89
imp 30367 235
imp 30363 30368
spec 3907 10314 3908
spec 30369 59 30370
= 51 10314
= 51 1
imp 30373 235
spec 110 51 3894
spec 30374 10314 30375
= 1 10314
refl 10314
law 30378
subst 30377 10314 51 10315 30379
mp 30372 30376 30380
mp 30363 30371 30381
= 30355 148
imp 30383 89
all 30384
imp 30385 89
imp 235 30386
imp 565 30387
= 25431 8900
imp 30389 89
all 30390
imp 30391 89
imp 108 30392
imp 432 30393
all 30394
spec 25446 5 25447
spec 30395 51 30396
spec 30388 1 30397
mp 319 30398 3894
mp 235 30399 3894
mp 30359 30382 30400
intro 30401
intro 30402
gen 30403
gen 30404
mp 327 30354 30405
intro 30406
imp 97 314
spec 175 0 3894
spec 30408 1 30409
mp 97 30410 15859
gen 30411
mp 315 30407 30412
intro 30413
s 10663
+ 30415 1
= 30416 280
imp 30417 89
all 30418
imp 30419 89
+ 285 10663
= 51 30421
imp 30422 89
all 30423
imp 30424 89
imp 30425 89
imp 30420 30426
imp 30427 89
imp 22701 30428
imp 258 30429
all 30430
all 30431
imp 30432 22713
imp 30433 89
imp 30434 89
imp 22694 30435
imp 30436 89
imp 30437 89
all 30438
imp 30439 89
spec 307 51 3894
= 7690 22753
imp 30442 89
all 30443
imp 30444 89
+ 22758 2711
= 51 30446
imp 30447 89
all 30448
imp 30449 89
imp 30450 89
imp 30445 30451
imp 30452 89
imp 22751 30453
imp 258 30454
all 30455
all 30456
imp 30457 22771
imp 30458 89
imp 30459 89
imp 22736 30460
imp 30461 89
spec 30438 51 3894
mp 30457 3894 22857
mp 22736 30464 22842
intro 30465
mp 30459 22843 30466
intro 30467
mp 30462 30463 30468
intro 30469
mp 30440 30441 30470
intro 30471
gen 30472
mp 310 30414 30473
intro 30474
spec 12960 1 12961
mp 235 30476 3894
mp 12958 30477 15893
intro 30478
mp 192 15905 30479
intro 30480
gen 30481
mp 237 30475 30482
intro 30483
= 221 220
* 112 193
= 220 30486
imp 30487 16485
imp 1870 30488
= 30486 221
imp 30490 5741
imp 5619 30491
all 30492
spec 226 5 3894
spec 30493 17 30494
spec 30489 1 30495
mp 447 30496 10153
* 112 6
= 1 30498
refl 220
law 30500
subst 30499 220 221 3894 30501
mp 30485 30497 30502
subst 5138 5 17 30503 5223
mp 37 3894 30504
intro 30505
= 30486 220
imp 30507 9585
imp 132 30508
* 127 193
= 30510 221
= 127 5
imp 30511 30512
imp 4386 30513
all 30514
spec 226 17 3894
spec 30515 5 30516
spec 30509 1 30517
mp 117 30518 3894
mp 222 30519 3894
mp 37 3894 30520
intro 30521
mp 10138 30506 30522
intro 30523
dne 30524
intro 30525
gen 30526
gen 30527
gen 30528
mp 230 30484 30529
intro 30530
= 29346 0
= 127 128
= 1 8868
refl 8866
law 30535
subst 30534 8866 112 8872 30536
subst 30533 0 1 15893 30537
subst 8167 113 17 3894 30538
intro 30539
= 29907 0
= 7716 0
imp 30542 191
spec 218 64 3894
spec 30543 1 30544
+ 6647 5
= 30546 1
= 1 30040
mulS 1 5
law 30549
refl 29346
law 30551
subst 30548 29346 29907 30550 30552
subst 30547 29346 0 3894 30553
mp 30541 30545 30554
mp 191 30540 30555
intro 30556
+ 30498 29346
+ 30498 0
= 30558 30559
+ 1 30040
= 30561 8022
= 30040 0
imp 30562 30563
+ 1 12037
= 30565 13
= 12037 5
imp 30566 30567
all 30568
spec 46 29346 3894
spec 30569 0 30570
spec 30564 30498 30571
* 127 168
+ 30573 30040
= 30574 1
* 113 6
* 8561 168
= 30577 1
* 17 6
* 112 168
= 30580 1
+ 30573 0
= 1 30582
add0 30498
law 30584
refl 30559
law 30586
subst 30583 30559 30498 30585 30587
= 1 30573
refl 30498
law 30590
subst 30589 30498 30579 3894 30591
subst 30581 30498 30559 30588 30592
= 30577 2289
refl 30576
law 30595
subst 30594 113 17 3894 30596
subst 30578 30579 30559 30593 30597
+ 2711 112
+ 64 30599
+ 1 30600
= 1 30577
* 4355 4346
* 12136 4563
= 30604 1
+ 1 64
+ 30606 30599
+ 28433 1
+ 5 7716
= 30608 30609
spec 22 64 12211
spec 30610 30599 30611
* 1 4346
* 112 4346
+ 30613 30614
* 5 4563
* 127 4563
+ 30616 30617
= 30618 1
+ 30606 30614
+ 28433 30617
= 30621 30608
= 30617 1
+ 112 2711
spec 3932 2711 3933
+ 12105 148
* 127 51
+ 30627 146
= 30628 1
+ 112 148
+ 127 146
= 30631 128
refl 30630
law 30633
subst 30632 148 2711 8695 30634
= 30628 8844
spec 53 112 3894
refl 30626
law 30638
subst 30636 12105 112 30637 30639
subst 30629 30630 30624 30635 30640
* 127 231
+ 30627 5225
= 30642 30643
spec 28508 51 28509
spec 30644 5 30645
subst 30623 30626 30624 30641 30646
subst 30623 30624 30599 30625 30647
refl 30620
law 30649
subst 30622 30614 30599 30648 30650
+ 1 30617
= 30618 30652
= 30616 1
+ 52 64
+ 11653 6647
+ 1 6647
= 30656 30657
refl 30655
law 30659
subst 30658 52 1 11657 30660
spec 11663 5 11665
subst 30654 30655 30606 30661 30662
refl 30615
law 30664
subst 30653 30613 30606 30663 30665
subst 30619 30620 30607 30651 30666
spec 12170 4346 12172
subst 30605 30615 30607 30667 30668
subst 30605 30607 30601 30612 30669
* 4355 6
* 12136 168
= 30672 12168
refl 30671
law 30674
subst 30673 6 4346 28216 30675
subst 30594 113 4355 12235 30596
subst 30578 30671 30603 30676 30677
subst 30578 30603 30601 30670 30678
subst 30602 30576 30601 30679 30596
+ 30599 30606
+ 7699 127
+ 30682 28433
= 30683 1
+ 64 112
+ 1 30685
+ 2711 30686
+ 6647 127
+ 5 30688
+ 7699 30689
= 30690 1
+ 2711 30685
+ 1 30692
+ 7699 30688
+ 5 30694
= 30695 8
+ 7699 7716
+ 6647 8687
= 30697 30698
spec 28613 64 28614
spec 30699 112 30700
refl 30693
law 30702
subst 30696 30692 30600 30701 30703
spec 28613 1 28614
spec 27668 30685 30705
subst 30691 30693 30601 30704 30706
+ 112 30606
+ 2711 30708
+ 127 28433
+ 7699 30710
= 30711 8687
= 30710 1
+ 112 64
+ 1 30714
+ 127 6647
+ 5 30716
= 30717 8
spec 3932 64 3933
refl 30715
law 30720
subst 30718 30714 30685 30719 30721
spec 12147 64 26250
subst 30713 30715 30686 30722 30723
refl 30709
law 30725
subst 30712 30708 30686 30724 30726
+ 30682 1
+ 7699 128
= 30728 30729
+ 869 5
+ 30731 1
= 30732 28609
all 30733
spec 23 2711 3894
spec 30734 112 30735
spec 30730 30606 30736
subst 30684 30709 30687 30727 30737
subst 30684 30687 30601 30707 30738
+ 30599 29346
+ 30682 30040
= 30741 30728
= 30040 1
= 30040 59
subst 30744 6 4346 28216 30552
subst 30743 30613 30606 30663 30745
refl 30740
law 30747
subst 30742 29346 30606 30746 30748
= 30574 30561
= 30573 1
= 30573 5225
subst 30752 6 4346 28216 30591
subst 30751 30614 30599 30648 30753
refl 30558
law 30755
subst 30750 30498 30599 30754 30756
subst 30575 30740 30681 30749 30757
subst 30575 30681 30601 30739 30758
subst 30575 30601 30576 30680 30759
subst 30575 30576 30559 30598 30760
mp 30560 30572 30761
mp 30532 30557 30762
mp 9585 3894 30763
intro 30764
gen 30765
mp 116 3894 30766
intro 30767
dne 30768
intro 30769
intro 30770
gen 30771
gen 30772
gen 30773
mp 227 30531 30774
intro 30775
+ 5 193
= 30777 0
= 193 0
imp 30778 30779
imp 217 30780
all 30781
= 8022 0
imp 30783 990
ind 217
mp 30784 30785 15556
= 9 0
nz 8
law 30788
s 18
= 30790 1
+ 17 6
= 1 30792
addS 5 1
law 30794
refl 30777
law 30796
subst 30793 30777 9 30795 30797
subst 30791 30777 0 3894 30798
mp 30787 30789 30799
intro 30800
dne 30801
intro 30802
intro 30803
gen 30804
mp 30782 30786 30805
gen 30806
mp 219 30776 30807
intro 30808
spec 22357 1 22358
mp 108 30810 3894
mp 187 30811 3894
mp 186 21746 30812
mp 204 30813 3894
mp 17021 21744 30814
intro 30815
dne 30816
intro 30817
intro 30818
gen 30819
gen 30820
mp 215 30809 30821
intro 30822
spec 1863 1 3894
= 16497 1
= 1 133
refl 135
law 30827
subst 30826 135 17 3894 30828
subst 9587 17 135 30829 9595
= 16497 128
+ 112 193
+ 127 6
= 1 30833
= 30833 1
+ 112 231
+ 127 4346
= 30837 1
+ 51 113
+ 51 8561
= 30840 231
refl 30839
law 30842
subst 30841 113 4355 12235 30843
+ 127 231
= 30845 4344
spec 26242 51 26243
spec 30846 1 30847
subst 30838 30839 12134 30844 30848
= 30833 128
refl 30832
law 30851
subst 30850 193 231 8046 30852
subst 30835 30836 12134 30849 30853
subst 30834 30832 12134 30854 30852
+ 4334 1
+ 4336 5
= 30857 1
spec 4345 1 4352
subst 30858 30839 12134 30844 30859
= 16497 13
refl 737
law 30862
subst 30861 373 4334 8882 30863
subst 30825 30856 12134 30860 30864
subst 30825 12134 30832 30855 30865
subst 30831 193 5 28900 30866
subst 30825 135 17 30830 30867
mp 1828 30824 30868
intro 30869
mp 1865 3894 30870
intro 30871
gen 30872
mp 196 15906 30873
intro 30874
dne 30875
mp 1831 3894 30876
intro 30877
= 112 113
= 1 8866
refl 15331
law 30881
subst 30880 15331 17 15335 30882
subst 30879 0 1 15893 30883
subst 5450 25 5 3894 30884
mp 37 3894 30885
intro 30886
dne 30887
mp 1831 3894 30888
intro 30889
mp 192 30878 30890
intro 30891
dne 30892
mp 1831 3894 30893
intro 30894
gen 30895
mp 107 3894 30896
intro 30897
dne 30898
intro 30899
intro 30900
gen 30901
gen 30902
mp 211 30823 30903
intro 30904
imp 1414 16387
all 30906
imp 206 30907
all 30908
imp 97 89
imp 30910 15828
all 30911
ind 206
mp 97 3894 15859
intro 30914
dne 30915
intro 30916
gen 30917
mp 30912 30913 30918
spec 175 1 3894
spec 174 17 30920
spec 10150 1 3894
= 634 6
imp 30923 89
all 30924
imp 30925 89
imp 707 30926
spec 175 17 3894
spec 30927 1 30928
mp 121 30929 3894
subst 6167 193 5 28900 30930
mp 1831 3894 30931
intro 30932
mp 362 30922 30933
mp 354 30921 30934
subst 30028 193 5 28900 30935
mp 15716 3894 30936
intro 30937
gen 30938
mp 196 15906 30939
intro 30940
dne 30941
mp 16387 3894 30942
intro 30943
spec 97 6 3894
subst 16446 0 1 15893 30945
mp 16387 3894 30946
intro 30947
mp 192 30944 30948
intro 30949
dne 30950
intro 30951
gen 30952
intro 30953
gen 30954
mp 30909 30919 30955
mp 207 30905 30956
intro 30957
imp 30779 89
= 6 193
imp 30960 89
all 30961
imp 30962 89
imp 30959 30963
imp 198 30964
all 30965
imp 990 89
= 0 193
imp 30968 89
all 30969
imp 30970 89
imp 30967 30971
ind 198
mp 990 3894 15555
intro 30974
dne 30975
intro 30976
mp 30972 30973 30977
= 193 193
spec 30961 1 3894
refl 193
law 30981
mp 30979 30980 30982
intro 30983
intro 30984
intro 30985
gen 30986
mp 30966 30978 30987
mp 199 30958 30988
intro 30989
spec 110 1 3894
spec 109 5 30991
subst 5138 5 1 3894 5223
mp 5227 30992 30993
mp 204 21747 30994
mp 17021 21744 30995
intro 30996
intro 30997
gen 30998
gen 30999
mp 190 30990 31000
intro 31001
nz 1
law 31003
= 30777 8024
+ 1 6
= 31006 8022
= 6 0
imp 31007 31008
+ 1 168
= 31010 13
= 168 5
imp 31011 31012
all 31013
spec 46 193 3894
spec 31014 0 31015
spec 31009 5 31016
= 30792 1
= 1 15331
refl 8024
law 31020
subst 31019 8024 5 17248 31021
subst 28187 5 8024 31022 3894
+ 17 4346
= 31024 1
+ 17 231
= 31026 28196
spec 26087 51 26088
spec 31027 1 31028
subst 31025 4348 28184 28194 31029
= 30792 25
subst 31031 193 231 8046 30797
subst 31018 12198 28184 31030 31032
subst 31018 28184 7 28221 31033
subst 31018 7 8024 31023 31034
mp 31005 31017 31035
mp 30779 31004 31036
mp 89 3894 31037
intro 31038
gen 31039
mp 179 3894 31040
intro 31041
dne 31042
intro 31043
gen 31044
mp 182 31002 31045
intro 31046
spec 30302 1 3894
= 8541 193
subst 5748 25 5 3894 5760
subst 5138 5 25 31050 5223
= 8541 1
+ 51 42
s 25
= 1 8542
= 8542 1
+ 42 51
+ 5 112
+ 31058 51
= 31059 1
+ 1 4563
spec 12199 17 12201
+ 1 15327
+ 5 3950
= 31064 8
refl 31063
law 31066
subst 31065 15327 4563 15328 31067
+ 31058 1
= 31069 26085
spec 22 17 12211
spec 31070 51 31071
subst 31060 31063 31061 31068 31072
subst 31060 31061 31053 31062 31073
s 42
= 1 31059
+ 42 0
s 31077
+ 31058 0
s 31079
= 31080 193
add0 42
law 31082
refl 31078
law 31084
subst 31081 31077 42 31083 31085
addS 42 0
law 31087
subst 31060 31078 31075 31086 31088
refl 31057
law 31090
subst 31076 31057 31075 31089 31091
= 8542 193
spec 12796 1 12797
refl 31054
law 31095
subst 31093 25 42 31094 31096
subst 31056 31075 31057 31092 31097
subst 31056 31057 31053 31074 31098
subst 31055 31054 31053 31099 31096
+ 4334 5
= 31101 1
+ 51 135
= 31103 231
refl 28196
law 31105
subst 31104 25 42 31094 31106
= 30856 30839
spec 4350 17 4351
spec 31108 1 31109
subst 31102 28196 31053 31107 31110
= 8541 13
refl 169
law 31113
subst 31112 168 4563 15345 31114
subst 31052 28195 31053 31111 31115
subst 31052 31053 31054 31100 31116
subst 31049 25 5 31051 31117
mp 170 31048 31118
intro 31119
mp 30304 3894 31120
intro 31121
gen 31122
mp 107 3894 31123
intro 31124
dne 31125
intro 31126
gen 31127
gen 31128
mp 176 31047 31129
intro 31130
spec 130 1 3894
+ 113 5
= 31133 18
= 18419 113
= 8561 112
imp 31135 31136
= 23467 8
= 23466 5
imp 31138 31139
all 31140
spec 40 113 3894
spec 31141 17 31142
spec 31137 5 31143
+ 8561 17
= 31145 1
+ 1 31058
+ 133 5
= 1 31148
= 31148 1
+ 17 127
+ 31151 5
= 31152 1
+ 5 4355
spec 32 112 26103
+ 17 8561
= 31156 25
refl 26085
law 31158
subst 31157 113 4355 12235 31159
+ 31151 1
+ 17 128
= 31161 31162
spec 12740 112 12741
spec 31163 1 31164
subst 31153 26085 31154 31160 31165
subst 31153 31154 31147 31155 31166
= 31148 13
spec 3932 5 3933
refl 159
law 31170
subst 31168 135 31058 31169 31171
subst 31150 31069 31147 31167 31172
subst 31149 159 31147 31173 31171
+ 4355 5
+ 12136 17
= 31176 1
+ 1 135
+ 5 133
= 31179 8
refl 31178
law 31181
subst 31180 135 31058 31169 31182
spec 12210 5 12212
subst 31177 31178 31147 31183 31184
= 31145 42
refl 31133
law 31187
subst 31186 113 4355 12235 31188
subst 31146 31175 31147 31185 31189
subst 31146 31147 159 31174 31190
subst 31146 159 18 3894 31191
mp 31134 31144 31192
mp 114 31132 31193
intro 31194
mp 132 3894 31195
intro 31196
gen 31197
mp 162 3894 31198
intro 31199
dne 31200
intro 31201
gen 31202
gen 31203
gen 31204
mp 167 31131 31205
intro 31206
= 8772 146
imp 31208 89
all 31209
imp 31210 89
= 8784 8616
imp 31212 89
all 31213
imp 31214 89
+ 2711 5225
+ 8616 31216
= 31217 146
spec 31213 31216 3894
+ 7699 64
+ 8635 31220
= 31221 2648
= 1 25686
refl 547
law 31224
subst 31223 547 127 3894 31225
subst 12065 127 547 31226 12087
* 25686 5
+ 7699 31228
+ 8635 31229
* 25686 1
= 31230 31231
subst 12066 113 17 3894 12084
subst 9587 17 113 31233 9595
= 31230 1
+ 2711 869
+ 8449 31236
+ 64 31237
* 547 113
* 25686 8561
= 1 31240
= 31240 1
+ 5 274
* 31243 4355
+ 17 584
* 31245 12136
= 31246 1
+ 64 2711
+ 8449 869
+ 31248 31249
+ 6647 7699
+ 2570 9216
+ 31251 31252
= 31253 1
+ 2711 31249
+ 64 31255
+ 7699 31252
+ 6647 31257
= 31258 7716
+ 7699 25760
+ 2570 8687
= 31260 31261
spec 28613 8449 28614
spec 31262 869 31263
refl 31256
law 31265
subst 31259 31255 31237 31264 31266
+ 31251 1
= 31268 30698
spec 20460 2711 20461
spec 31269 31249 31270
subst 31254 31256 31238 31267 31271
* 5 4355
* 274 4355
+ 31273 31274
* 17 12136
* 584 12136
+ 31276 31277
= 31278 1
+ 31248 31274
+ 31251 31277
= 31281 31268
= 31277 1
+ 10667 8616
+ 11031 8635
= 31285 1
+ 8449 8616
+ 2570 8635
= 31288 25760
refl 31287
law 31290
subst 31289 8616 869 19344 31291
+ 1 8635
= 31285 31293
refl 31284
law 31295
subst 31294 10667 8449 19388 31296
subst 31286 31287 31249 31292 31297
* 584 8
+ 11031 11690
= 31299 31300
spec 13254 1 13255
spec 31301 112 31302
subst 31283 31284 31249 31298 31303
refl 31280
law 31305
subst 31282 31274 31249 31304 31306
+ 1 31277
= 31278 31308
= 31276 1
+ 59 2711
+ 69 7699
= 31312 8688
refl 31311
law 31314
subst 31313 59 64 19591 31315
spec 72 112 19989
subst 31310 31311 31248 31316 31317
refl 31275
law 31319
subst 31309 31273 31248 31318 31320
subst 31279 31280 31250 31307 31321
* 31245 1
+ 70 11690
= 31323 31324
spec 12783 274 12784
spec 31325 4355 31326
subst 31247 31275 31250 31322 31327
subst 31247 31250 31238 31272 31328
* 31243 113
* 31245 8561
= 31331 31323
refl 31330
law 31333
subst 31332 113 4355 12235 31334
* 1 8561
= 31240 31336
spec 7617 5 7618
refl 31239
law 31339
subst 31337 547 31243 31338 31340
subst 31242 31330 31244 31335 31341
subst 31242 31244 31238 31329 31342
subst 31241 31239 31238 31343 31340
+ 8449 2711
+ 64 31345
+ 869 31346
+ 2570 7699
+ 6647 31348
+ 9216 31349
= 31350 1
+ 869 31345
+ 64 31352
+ 9216 31348
+ 6647 31354
= 31355 7716
= 31354 1
+ 869 2711
+ 8449 31358
+ 9216 7699
+ 2570 31360
= 31361 25760
+ 9216 1
+ 1 9216
= 31363 31364
spec 15 869 3894
spec 31365 2711 31366
refl 31359
law 31368
subst 31362 31358 31236 31367 31369
+ 9216 25760
+ 2570 31363
= 31371 31372
+ 13031 8
+ 13031 1
+ 5 31375
= 31374 31376
all 31377
spec 34 869 3894
spec 31378 8449 31379
spec 31373 2711 31380
subst 31357 31359 31237 31370 31381
refl 31353
law 31383
subst 31356 31352 31237 31382 31384
+ 9216 7716
+ 6647 31363
= 31386 31387
spec 31378 64 31379
spec 31388 31345 31389
subst 31351 31353 31238 31385 31390
* 547 1
+ 2711 31392
+ 869 31393
+ 9216 31229
= 31395 31363
= 31229 1
+ 64 8449
+ 2711 31398
+ 6647 2570
+ 7699 31400
= 31401 1
+ 2711 8449
+ 64 31403
+ 7699 2570
+ 6647 31405
= 31406 7716
spec 8689 8449 8690
refl 31404
law 31409
subst 31407 31403 31345 31408 31410
spec 30699 8449 30700
subst 31402 31404 31346 31411 31412
= 31229 8687
= 31228 1
* 31243 1
* 31245 5
= 31417 1
+ 59 10667
+ 69 11031
= 31420 1
+ 64 10667
+ 6647 11031
= 31423 7716
refl 31422
law 31425
subst 31424 10667 8449 19388 31426
= 31420 20003
refl 31419
law 31429
subst 31428 59 64 19591 31430
subst 31421 31422 31398 31427 31431
spec 31325 1 31326
subst 31418 31419 31398 31432 31433
= 31228 64
refl 31392
law 31436
subst 31435 547 31243 31338 31437
subst 31415 31416 31398 31434 31438
refl 31393
law 31440
subst 31414 31392 31398 31439 31441
subst 31397 31399 31346 31413 31442
refl 31394
law 31444
subst 31396 31393 31346 31443 31445
+ 1 31229
= 31230 31447
+ 8616 31393
refl 31449
law 31450
subst 31448 8616 869 19344 31451
subst 31235 31394 31347 31446 31452
subst 31235 31347 31238 31391 31453
subst 31235 31238 31239 31344 31454
subst 31232 113 17 31234 31455
subst 31222 547 127 31227 31456
mp 31218 31219 31457
intro 31458
mp 31215 3894 31459
intro 31460
gen 31461
mp 116 3894 31462
intro 31463
dne 31464
mp 31211 3894 31465
intro 31466
gen 31467
mp 131 3894 31468
intro 31469
dne 31470
intro 31471
intro 31472
gen 31473
gen 31474
gen 31475
gen 31476
mp 158 31207 31477
intro 31478
+ 1133 1
= 31480 133
imp 31481 89
all 31482
imp 31483 89
+ 8527 1
= 31485 1133
imp 31486 89
all 31487
imp 31488 89
+ 1133 8
= 31490 133
spec 31487 8 3894
+ 8527 18
= 31493 4355
+ 25686 1
= 31493 31495
= 31493 1
+ 112 274
+ 5 31498
+ 1 31499
+ 547 113
+ 25686 8561
= 1 31502
= 31502 1
+ 31243 4355
+ 31245 12136
= 31506 1
+ 1 31498
+ 5 31508
spec 32 31498 26103
+ 274 4355
+ 5 31511
+ 584 12136
+ 17 31513
= 31514 25
= 31513 1
+ 1 1133
+ 5 8527
= 31518 8
spec 7617 112 7618
refl 31517
law 31521
subst 31519 1133 31498 31520 31522
spec 18114 1 18115
spec 14229 112 31524
subst 31516 31517 31508 31523 31525
refl 31512
law 31527
subst 31515 31511 31508 31526 31528
+ 31245 1
+ 17 1204
= 31530 31531
spec 12740 274 12741
spec 31532 4355 31533
subst 31507 31512 31509 31529 31534
subst 31507 31509 31500 31510 31535
+ 31243 113
+ 31245 8561
= 31538 31530
refl 31537
law 31540
subst 31539 113 4355 12235 31541
+ 1 8561
= 31502 31543
refl 31501
law 31545
subst 31544 547 31243 31338 31546
subst 31504 31537 31505 31542 31547
subst 31504 31505 31500 31536 31548
subst 31503 31501 31500 31549 31546
+ 31498 13
+ 127 584
+ 31552 10141
= 31553 1
+ 1 31243
+ 112 31555
+ 5 31245
+ 127 31557
= 31558 1
+ 112 31243
+ 1 31560
+ 127 31245
+ 5 31562
= 31563 8
+ 127 25
= 31565 31162
spec 26242 5 26243
spec 31566 274 31567
refl 31561
law 31569
subst 31564 31560 31499 31568 31570
spec 12147 31243 26250
subst 31559 31561 31500 31571 31572
+ 274 13
+ 112 31574
+ 584 10141
+ 127 31576
= 31577 128
= 31576 1
+ 1 547
+ 5 25686
= 31581 8
refl 31580
law 31583
subst 31582 547 31243 31338 31584
spec 14229 5 31524
subst 31579 31580 31555 31585 31586
refl 31575
law 31588
subst 31578 31574 31555 31587 31589
+ 31552 1
+ 127 1204
= 31591 31592
+ 547 1
= 31594 26239
all 31595
spec 23 112 3894
spec 31596 274 31597
spec 31593 13 31598
subst 31554 31575 31556 31590 31599
subst 31554 31556 31500 31573 31600
+ 31498 8
+ 31552 18
= 31603 31591
refl 31602
law 31605
subst 31604 8 13 26045 31606
+ 1 18
= 31493 31608
refl 31490
law 31610
subst 31609 1133 31498 31520 31611
subst 31497 31602 31551 31607 31612
subst 31497 31551 31500 31601 31613
subst 31497 31500 31501 31550 31614
subst 31496 113 17 31234 31615
subst 31494 547 127 31227 31616
mp 31491 31492 31617
intro 31618
mp 31489 3894 31619
intro 31620
gen 31621
mp 116 3894 31622
intro 31623
dne 31624
mp 31484 3894 31625
intro 31626
gen 31627
mp 131 3894 31628
intro 31629
dne 31630
intro 31631
intro 31632
gen 31633
gen 31634
gen 31635
gen 31636
mp 145 31479 31637
intro 31638
= 12145 17
spec 3358 8 3894
+ 274 18
= 31642 1
= 31642 13
= 1 23466
subst 31645 8561 112 3894 23579
subst 8166 112 8561 31646 8348
+ 1 12136
+ 23466 5
= 1 31649
= 31649 1
+ 23743 5
= 31652 1
+ 5 3931
spec 32 127 26103
+ 17 547
= 31656 25
spec 20440 1 20441
refl 12146
law 31659
subst 31657 128 3931 31658 31660
+ 23743 1
+ 17 2355
= 31662 31663
spec 12740 127 12741
spec 31664 1 31665
subst 31653 12146 31654 31661 31666
subst 31653 31654 31648 31655 31667
= 31649 13
spec 20440 5 20441
refl 18419
law 31671
subst 31669 8561 12136 31670 31672
subst 31651 12209 31648 31668 31673
subst 31650 18419 31648 31674 31672
+ 127 13
+ 274 10141
= 31677 1
+ 5 23466
= 31679 8
refl 31543
law 31681
subst 31680 8561 12136 31670 31682
spec 14230 1 14231
spec 26241 5 31684
subst 31678 31543 31648 31683 31685
= 31642 2355
refl 12145
law 31688
subst 31687 8 13 26045 31689
subst 31643 31676 31648 31686 31690
subst 31643 31648 18419 31675 31691
subst 31644 8561 112 31647 31692
subst 31643 113 17 31234 31693
mp 31640 31641 31694
intro 31695
mp 3360 3894 31696
intro 31697
gen 31698
mp 116 3894 31699
intro 31700
dne 31701
mp 5619 3894 31702
intro 31703
gen 31704
mp 116 3894 31705
intro 31706
dne 31707
intro 31708
intro 31709
gen 31710
gen 31711
gen 31712
mp 126 31639 31713
intro 31714
spec 106 0 3894
= 15331 1
subst 31717 5 1 3894 17248
mp 15546 31716 31718
intro 31719
intro 31720
gen 31721
gen 31722
mp 111 31715 31723
intro 31724
= 8016 193
spec 100 51 3894
= 1 6
subst 31728 193 231 8046 30982
subst 8021 231 193 31729 8018
mp 31726 31727 31730
intro 31731
gen 31732
mp 103 31725 31733
intro 31734
spec 95 1 3894
mp 3 31736 8039
intro 31737
gen 31738
mp 98 31735 31739
intro 31740
= 8022 1
spec 90 0 3894
mp 31742 31743 8028
intro 31744
gen 31745
mp 93 31741 31746
intro 31747
* 69 193
* 17 221
= 31749 31750
imp 84 31751
all 31752
* 5 15354
= 1100 31754
ind 84
* 69 0
= 31757 1
* 5 0
* 17 0
= 31760 70
= 1 31759
mul0 1
law 31763
refl 15354
law 31765
subst 31762 15354 0 31764 31766
refl 31759
law 31768
subst 31761 0 15354 31767 31769
= 1 31760
mul0 5
law 31772
subst 31771 31759 0 31773 31769
subst 12958 31759 31754 31770 31774
mul0 59
law 31776
subst 31758 0 31754 31775 31777
mp 31755 31756 31778
* 421 6
= 31780 1
+ 82 69
* 421 5
+ 31783 421
= 31784 1
+ 83 69
+ 28824 421
= 31787 1
+ 59 5
* 17 31789
+ 69 17
* 112 31791
= 31792 328
= 1 30579
mulS 5 1
law 31795
refl 221
law 31797
subst 31794 221 31789 31796 31798
refl 31790
law 31800
subst 31793 31789 221 31799 31801
= 1 31792
+ 69 1
* 112 31804
+ 28824 328
= 31805 31806
spec 11642 59 11643
spec 31807 5 31808
subst 31803 31790 31786 31809 31801
subst 31788 31790 31750 31802 31810
= 31784 27998
refl 31782
law 31813
subst 31812 82 83 3894 31814
subst 31785 31786 31750 31811 31815
mulS 69 1
law 31817
subst 31781 31782 31750 31816 31818
intro 31819
gen 31820
mp 31753 31779 31821
gen 31822
gen 31823
mp 87 31748 31824
intro 31825
* 2981 5
= 31827 1
* 1 18
* 5 2981
= 31830 1
+ 7712 64
+ 2711 6647
= 31833 1
+ 70 64
+ 148 6647
= 31836 12043
spec 66 1 3894
spec 65 5 31838
refl 31835
law 31840
subst 31837 64 59 31839 31841
= 31833 30657
spec 65 17 31838
refl 31832
law 31845
subst 31843 7712 70 31844 31846
subst 31834 31835 77 31842 31847
* 5 113
+ 2711 59
= 31849 31850
spec 73 17 11664
spec 31851 5 31852
subst 31831 31832 77 31848 31853
* 2981 1
* 1 2981
= 31855 31856
spec 66 18 3894
spec 31857 1 31858
subst 31828 31829 77 31854 31859
gen 31860
gen 31861
gen 31862
mp 81 31826 31863
intro 31864
* 17 30777
+ 69 220
= 31866 31867
imp 72 31868
all 31869
* 5 8022
+ 59 31759
= 31871 31872
ind 72
* 17 8024
= 31875 1
= 69 1
+ 59 0
+ 69 0
= 31879 31804
refl 31878
law 31881
subst 31880 0 31759 31774 31882
= 1 31879
add0 59
law 31885
subst 31884 31878 59 31886 31882
subst 31877 31878 31872 31883 31887
= 31875 70
refl 31871
law 31890
subst 31889 8022 1 8028 31891
subst 31876 59 31872 31888 31892
mp 31873 31874 31893
* 112 30792
= 31895 1
* 17 9
* 112 30790
= 31898 1
+ 68 17
* 112 18
+ 31901 112
= 31902 1
+ 71 17
+ 421 148
+ 31905 112
= 31906 1
+ 70 17
+ 69 31908
+ 148 112
+ 421 31910
= 31911 7747
mulS 17 1
law 31913
subst 30499 220 31908 31914 30501
refl 31909
law 31916
subst 31912 31908 220 31915 31917
+ 31905 1
+ 421 12043
= 31919 31920
+ 5136 5
+ 31922 1
+ 5136 8
= 31923 31924
all 31925
spec 23 69 3894
spec 31926 70 31927
spec 31921 17 31928
subst 31907 31909 31867 31918 31929
= 31902 4355
refl 31900
law 31932
subst 31931 68 71 3894 31933
subst 31903 31904 31867 31930 31934
mulS 17 8
law 31936
subst 31899 31900 31867 31935 31937
= 31895 328
refl 31866
law 31940
subst 31939 30777 9 30795 31941
subst 31896 31897 31867 31938 31942
intro 31943
gen 31944
mp 31870 31894 31945
gen 31946
gen 31947
mp 75 31865 31948
intro 31949
= 221 29673
imp 65 31951
all 31952
= 15354 48
ind 65
= 31759 1
subst 31956 0 48 12893 31764
mp 31954 31955 31957
= 30579 1
= 31791 1
+ 64 5
= 1 22373
spec 62 1 3894
spec 61 5 31963
refl 29673
law 31965
subst 31962 29673 31961 31964 31966
= 31791 42
refl 31789
law 31969
subst 31968 59 64 3894 31970
subst 31960 31961 29673 31967 31971
subst 31959 31789 29673 31972 31796
intro 31973
gen 31974
mp 31953 31958 31975
gen 31976
mp 67 31950 31977
intro 31978
* 6 193
+ 221 193
= 31980 31981
imp 61 31982
all 31983
+ 15354 0
= 29796 31985
ind 61
= 29800 1
+ 31759 0
= 1 31989
add0 15354
law 31991
refl 31985
law 31993
subst 31990 31985 15354 31992 31994
subst 12958 15354 31985 31995 31767
subst 31988 0 31985 31996 29804
mp 31986 31987 31997
* 168 6
= 31999 1
+ 909 168
= 32001 1
+ 60 6
+ 69 5
+ 32004 168
= 32005 1
+ 60 5
s 32007
+ 32004 17
s 32009
= 32010 1
+ 31789 1
s 32012
+ 31791 5
s 32014
= 32015 1
+ 31789 193
+ 31791 6
= 32018 31006
refl 32017
law 32020
subst 32019 31789 221 31799 32021
= 1 32018
addS 31789 1
law 32024
subst 32023 32017 32013 32025 32021
subst 32016 32017 31981 32022 32026
= 32010 193
+ 32004 1
+ 31804 5
= 32029 32030
+ 517 1
+ 7747 5
= 32032 32033
all 32034
spec 29 59 3894
spec 32035 1 32036
spec 32031 5 32037
refl 32008
law 32039
subst 32028 32007 32012 32038 32040
subst 32011 32013 31981 32027 32041
addS 60 5
law 32043
subst 32006 32008 31981 32042 32044
= 32001 31010
subst 32046 58 60 3894 29920
subst 32002 32003 31981 32045 32047
mulS 6 1
law 32049
subst 32000 29918 31981 32048 32050
intro 32051
gen 32052
mp 31984 31998 32053
gen 32054
mp 63 31979 32055
intro 32056
* 51 193
= 32058 193
imp 56 32059
all 32060
* 51 0
= 32062 0
ind 56
mul0 51
law 32065
mp 32063 32064 32066
* 51 6
= 32068 1
+ 55 51
+ 240 51
= 32071 1
+ 55 0
s 32073
+ 240 0
s 32075
= 32076 1
s 55
= 241 193
refl 32078
law 32080
subst 32079 55 1 3894 32081
= 32076 193
add0 55
law 32084
refl 32074
law 32086
subst 32083 32073 55 32085 32087
subst 32077 32078 193 32082 32088
addS 55 0
law 32090
subst 32072 32074 193 32089 32091
mulS 51 1
law 32093
subst 32069 32070 193 32092 32094
intro 32095
gen 32096
mp 32061 32067 32097
mp 57 32057 32098
intro 32099
= 11653 1
+ 15354 1
+ 31759 5
= 32103 1
= 32103 13
refl 32102
law 32106
subst 32105 15354 0 31764 32107
subst 32104 2 1 8039 32108
mulS 1 0
law 32110
subst 32101 32102 1 32109 32111
gen 32112
mp 54 32100 32113
intro 32114
* 0 193
= 32116 0
imp 49 32117
all 32118
* 0 0
= 32120 0
ind 49
mul0 0
law 32123
mp 32121 32122 32124
* 0 6
= 32126 1
+ 48 0
+ 12867 0
= 32129 1
add0 48
law 32131
subst 32130 48 0 3894 32132
mulS 0 1
law 32134
subst 32127 32128 0 32133 32135
intro 32136
gen 32137
mp 32119 32125 32138
mp 50 32115 32139
intro 32140
= 113 25
imp 32142 9585
= 128 8
imp 32144 30512
all 32145
spec 40 17 3894
spec 32146 5 32147
spec 32143 1 32148
= 31058 1
subst 32150 13 8 10155 3894
subst 4403 42 8 32151 31094
mp 36 32149 32152
intro 32153
gen 32154
gen 32155
gen 32156
mp 47 32141 32157
intro 32158
+ 17 193
= 32160 30777
imp 32161 37
imp 38 32162
all 32163
= 8024 8022
imp 32165 104
ind 38
subst 31717 8022 1 8028 3894
subst 5187 8024 1 32168 31022
intro 32169
mp 32166 32167 32170
= 31054 9
inj 25 8
law 32173
+ 112 6
= 32175 1
subst 32176 30777 9 30795 3894
= 1 32175
addS 17 1
law 32179
refl 32160
law 32181
subst 32178 32160 31054 32180 32182
subst 31056 32160 9 32177 32183
mp 32172 32174 32184
mp 36 3894 32185
intro 32186
intro 32187
gen 32188
mp 32164 32171 32189
gen 32190
gen 32191
mp 41 32159 32192
intro 32193
+ 112 18
= 32195 1
+ 2981 5
= 32197 1
+ 10141 1
+ 3927 1
= 32200 26496
spec 12740 17 12741
spec 32201 1 32202
= 32197 13
refl 19
law 32205
subst 32204 18 10141 12798 32206
subst 32198 32199 31 32203 32207
= 1 32197
= 5807 26495
spec 18421 5 18422
spec 32210 1 32211
subst 32209 19 20 32212 32206
subst 32196 19 31 32208 32213
gen 32214
gen 32215
gen 32216
mp 35 32194 32217
intro 32218
+ 17 13
+ 135 17
= 1 32221
spec 18421 1 18422
spec 12739 5 32223
refl 26
law 32225
subst 32222 26 32220 32224 32226
= 32195 113
refl 20
law 32229
subst 32228 8 13 26045 32230
subst 32196 32220 26 32227 32231
subst 32198 20 26 32232 32212
gen 32233
gen 32234
gen 32235
mp 30 32219 32236
intro 32237
+ 18 193
+ 17 30777
= 32239 32240
imp 21 32241
all 32242
+ 8 0
+ 5 8022
= 32244 32245
ind 21
+ 18 0
= 32248 1
= 1 8024
refl 8022
law 32251
subst 32250 8022 1 8028 32252
subst 5739 1 8022 32253 16902
add0 8
law 32255
subst 32249 8 32245 32254 32256
mp 32246 32247 32257
+ 2981 6
= 32259 1
s 19
s 32197
= 32262 1
s 20
s 32195
= 32265 1
+ 17 9
+ 112 30790
= 32268 113
refl 32267
law 32270
subst 32269 9 30777 30798 32271
= 1 32268
addS 17 8
law 32274
subst 32273 32267 32264 32275 32271
subst 32266 32267 32240 32272 32276
= 32262 193
refl 32261
law 32279
subst 32278 19 20 3894 32280
subst 32263 32264 32240 32277 32281
addS 18 1
law 32283
subst 32260 32261 32240 32282 32284
intro 32285
gen 32286
mp 32243 32258 32287
gen 32288
gen 32289
mp 24 32238 32290
intro 32291
= 30777 28179
imp 14 32293
all 32294
= 8022 2
ind 14
= 1 7978
refl 2
law 32299
subst 32298 2 1 8039 32300
subst 15546 1 2 32301 8028
mp 32296 32297 32302
s 13
= 1 28182
spec 11 1 3894
spec 10 5 32306
subst 32305 28179 32304 32307 28227
= 30790 193
refl 9
law 32310
subst 32309 8 13 3894 32311
subst 30791 32304 28179 32308 32312
subst 31018 9 28179 32313 30795
intro 32314
gen 32315
mp 32295 32303 32316
gen 32317
mp 16 32292 32318
intro 32319
+ 6 193
s 30777
= 32321 32322
imp 10 32323
all 32324
+ 193 0
= 32326 8023
ind 10
+ 6 0
= 32329 1
subst 30960 1 8022 32253 30982
add0 193
law 32332
subst 32330 193 8023 32331 32333
mp 32327 32328 32334
+ 168 6
= 32336 1
s 7
s 28185
= 32339 1
s 9
s 30790
= 32342 193
refl 32341
law 32344
subst 32343 9 30777 30798 32345
= 32339 193
refl 32338
law 32348
subst 32347 7 9 3894 32349
subst 32340 32341 32322 32346 32350
addS 6 1
law 32352
subst 32337 32338 32322 32351 32353
intro 32354
gen 32355
mp 32325 32335 32356
gen 32357
mp 12 32320 32358
intro 32359
+ 0 193
= 32361 193
imp 3 32362
all 32363
+ 0 0
= 32365 0
ind 3
mp 32366 32367 16965
+ 0 6
= 32369 1
subst 8038 2 1 3894 8041
addS 0 1
law 32372
subst 32370 8005 193 32371 32373
intro 32374
gen 32375
mp 32364 32368 32376
mp 4 32360 32377"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 9 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (n0 + n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + n1)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n7 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (n0 + n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + n1)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) :=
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
