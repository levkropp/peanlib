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
v n10
= 24 300
imp 301 9
all 302
imp 303 9
imp 304 68
all 305
all 306
s 104
* 308 5
s 309
= 73 310
imp 311 9
all 312
imp 313 9
* 3 310
+ 315 39
= 13 316
imp 317 9
all 318
imp 319 9
imp 320 9
imp 314 321
imp 322 9
imp 323 9
imp 307 324
imp 325 9
imp 326 9
imp 22 327
imp 328 9
imp 329 9
all 330
imp 331 9
imp 332 9
all 333
imp 334 9
+ 105 110
= 103 336
imp 337 9
all 338
imp 339 9
+ 111 221
= 103 341
imp 340 342
+ 336 3
= 344 1
imp 345 9
all 346
imp 347 9
imp 348 119
imp 349 9
imp 343 350
imp 351 9
= 31 110
imp 353 9
all 354
imp 355 9
imp 356 128
+ 110 3
= 358 5
imp 359 9
all 360
imp 361 9
+ 300 32
= 363 39
v n15
= 24 365
imp 366 9
all 367
imp 368 9
imp 369 68
all 370
all 371
v n13
s 373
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
imp 372 390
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
imp 401 256
imp 402 9
imp 403 9
imp 174 404
imp 405 9
imp 406 9
imp 364 407
imp 408 9
imp 409 9
all 410
imp 411 9
imp 412 9
all 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
imp 362 421
imp 422 9
imp 357 423
imp 424 9
imp 425 9
imp 352 426
imp 427 9
imp 428 9
all 429
imp 430 9
= 32 250
imp 432 9
imp 431 433
imp 434 9
imp 435 9
imp 335 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 441 9
all 442
imp 443 9
+ 25 300
= 24 445
imp 446 9
all 447
imp 448 9
imp 449 68
all 450
all 451
s 105
* 453 5
s 454
= 73 455
imp 456 9
all 457
imp 458 9
* 3 455
+ 460 39
= 13 461
imp 462 9
all 463
imp 464 9
imp 465 9
imp 459 466
imp 467 9
imp 468 9
imp 452 469
imp 470 9
imp 471 9
imp 22 472
imp 473 9
imp 474 9
all 475
imp 476 9
imp 477 9
all 478
imp 479 9
+ 74 111
= 103 481
imp 482 9
all 483
imp 484 9
+ 110 221
+ 104 486
= 103 487
imp 485 488
+ 481 3
= 490 1
imp 491 9
all 492
imp 493 9
imp 494 119
imp 495 9
imp 489 496
imp 497 9
= 31 111
imp 499 9
all 500
imp 501 9
imp 502 128
+ 111 3
= 504 5
imp 505 9
all 506
imp 507 9
+ 445 32
= 509 39
+ 175 365
= 24 511
imp 512 9
all 513
imp 514 9
imp 515 68
all 516
all 517
+ 183 373
s 519
* 520 5
s 521
= 73 522
imp 523 9
all 524
imp 525 9
* 3 522
+ 527 39
= 13 528
imp 529 9
all 530
imp 531 9
imp 532 9
imp 526 533
imp 534 9
imp 535 9
imp 518 536
imp 537 9
imp 538 9
imp 22 539
imp 540 9
imp 541 9
all 542
imp 543 9
imp 544 9
all 545
imp 546 9
imp 547 256
imp 548 9
imp 549 9
imp 174 550
imp 551 9
imp 552 9
imp 510 553
imp 554 9
imp 555 9
all 556
imp 557 9
imp 558 9
all 559
imp 560 9
imp 561 9
all 562
imp 563 9
imp 564 9
all 565
imp 566 9
imp 508 567
imp 568 9
imp 503 569
imp 570 9
imp 571 9
imp 498 572
imp 573 9
imp 574 9
all 575
imp 576 9
= 13 250
imp 578 9
imp 577 579
imp 580 9
imp 581 9
imp 480 582
imp 583 9
imp 584 9
all 585
imp 586 9
imp 587 9
all 588
imp 589 9
* 13 5
= 591 3
imp 590 592
imp 444 593
imp 299 594
all 595
all 596
all 597
all 598
all 599
all 600"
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
imp 2597 1752
imp 2724 89
imp 2725 89
imp 1818 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 104
imp 2610 2735
all 2736
all 2737
all 2738
all 2739
imp 2536 1752
imp 2741 89
imp 2742 89
imp 1505 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
all 2754
all 2755
imp 2132 191
imp 2162 2106
imp 2758 89
imp 2759 89
imp 2138 2760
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
imp 2771 89
all 2772
imp 2773 89
imp 2137 2774
imp 2775 89
imp 2757 2776
imp 2777 89
* 275 5
* 1 168
= 2779 2780
imp 2778 2781
imp 1412 2782
all 2783
all 2784
all 2785
all 2786
+ 127 51
s 2788
+ 2789 1
+ 112 51
= 2790 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 191
+ 2791 1
= 2797 2788
imp 2798 89
all 2799
imp 2800 89
+ 471 51
+ 2802 112
+ 508 51
= 2803 2804
+ 1094 51
= 169 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 410
all 2811
all 2812
+ 1046 51
s 2814
* 2815 5
s 2816
= 1056 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 254
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2813 2831
imp 2832 89
imp 2833 89
imp 386 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
+ 1189 51
= 169 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 410
all 2848
all 2849
+ 945 51
s 2851
* 2852 5
s 2853
= 253 2854
imp 2855 89
all 2856
imp 2857 89
* 1 2854
+ 2859 127
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2858 2865
imp 2866 89
imp 2867 89
imp 2850 2868
imp 2869 89
imp 2870 89
imp 386 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 1282
imp 2880 89
imp 2881 89
imp 2842 2882
imp 2883 89
imp 2884 89
imp 2805 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2801 2899
imp 2900 89
imp 2796 2901
imp 2902 89
* 2791 5
+ 17 51
* 1 2905
= 2904 2906
imp 2903 2907
imp 1412 2908
all 2909
all 2910
all 2911
all 2912
= 169 2851
imp 2914 89
all 2915
imp 2916 89
imp 2917 410
all 2918
all 2919
s 2804
* 2921 5
s 2922
= 253 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 127
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2920 2937
imp 2938 89
imp 2939 89
imp 386 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
s 2802
+ 2949 1
+ 254 51
= 2950 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 191
+ 2951 1
= 2957 2802
imp 2958 89
all 2959
imp 2960 89
+ 912 51
+ 2962 112
= 2963 2851
+ 1086 51
= 169 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 410
all 2970
all 2971
s 2806
* 2973 5
s 2974
= 1056 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 254
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2972 2989
imp 2990 89
imp 2991 89
imp 386 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
+ 1057 51
= 169 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 410
all 3006
all 3007
s 2843
* 3009 5
s 3010
= 253 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 127
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3024 89
imp 3008 3025
imp 3026 89
imp 3027 89
imp 386 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 1282
imp 3037 89
imp 3038 89
imp 3000 3039
imp 3040 89
imp 3041 89
imp 2964 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 2961 3056
imp 3057 89
imp 2956 3058
imp 3059 89
imp 3060 2599
imp 3061 89
imp 3062 89
imp 2948 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
+ 472 1
= 3072 254
imp 3073 89
all 3074
imp 3075 89
imp 3076 191
= 2476 471
imp 3078 89
all 3079
imp 3080 89
= 2481 945
= 1056 1097
imp 3083 89
all 3084
imp 3085 89
+ 1102 254
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 1093 3095
imp 3096 89
imp 3097 89
imp 386 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 2623
imp 3107 89
imp 3108 89
imp 3082 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3081 3123
imp 3124 89
imp 3077 3125
imp 3126 89
imp 3127 1752
imp 3128 89
imp 3129 89
imp 1818 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
* 2791 1
= 5 3139
imp 3138 3140
imp 3071 3141
all 3142
all 3143
all 3144
all 3145
imp 201 239
all 3147
all 3148
all 3149
imp 1599 1752
imp 3151 89
imp 3152 89
imp 1505 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 191
imp 1277 3162
all 3163
all 3164
all 3165
= 169 1197
imp 3167 89
all 3168
imp 3169 89
imp 3170 410
all 3171
all 3172
s 1032
* 3174 5
s 3175
= 253 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 127
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3173 3190
imp 3191 89
imp 3192 89
imp 386 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
+ 508 472
= 442 3202
imp 3203 89
all 3204
imp 3205 89
+ 471 255
= 442 3207
imp 3206 3208
+ 3202 1
= 3210 51
imp 3211 89
all 3212
imp 3213 89
imp 3214 191
imp 3215 89
imp 3209 3216
imp 3217 89
= 7 472
imp 3219 89
all 3220
imp 3221 89
imp 3222 1316
= 3072 5
imp 3224 89
all 3225
imp 3226 89
+ 1197 112
= 3228 127
s 1086
= 169 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 410
all 3235
all 3236
s 1095
* 3238 5
s 3239
= 253 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 127
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3237 3254
imp 3255 89
imp 3256 89
imp 386 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 1388
imp 3266 89
imp 3267 89
imp 1662 3268
imp 3269 89
imp 3270 89
imp 3229 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3227 3285
imp 3286 89
imp 3223 3287
imp 3288 89
imp 3289 89
imp 3218 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 2599
imp 3296 89
imp 3297 89
imp 3201 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
* 2202 1
= 5 3307
imp 2734 3308
imp 3306 3309
all 3310
all 3311
all 3312
all 3313
+ 945 912
+ 3315 471
= 442 3316
imp 3317 89
all 3318
imp 3319 89
+ 2362 254
= 442 3321
imp 3320 3322
+ 3316 1
= 3324 51
imp 3325 89
all 3326
imp 3327 89
imp 3328 191
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 2592
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 2599
imp 3338 89
imp 3339 89
imp 1818 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
+ 1189 945
= 169 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 410
all 3354
all 3355
+ 945 508
s 3357
* 3358 5
s 3359
= 253 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 127
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
imp 3373 89
imp 3356 3374
imp 3375 89
imp 3376 89
imp 386 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
+ 912 471
+ 945 3386
= 442 3387
imp 3388 89
all 3389
imp 3390 89
+ 508 254
+ 912 3392
= 442 3393
imp 3391 3394
+ 3387 1
= 3396 51
imp 3397 89
all 3398
imp 3399 89
imp 3400 191
imp 3401 89
imp 3395 3402
imp 3403 89
= 7 3386
imp 3405 89
all 3406
imp 3407 89
imp 3408 1316
+ 3386 1
= 3410 5
imp 3411 89
all 3412
imp 3413 89
+ 3349 112
= 3415 127
v n16
+ 3417 1086
= 169 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 410
all 3423
all 3424
+ 1086 1094
s 3426
* 3427 5
s 3428
= 253 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 127
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3425 3443
imp 3444 89
imp 3445 89
imp 386 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 1388
imp 3455 89
imp 3456 89
imp 1662 3457
imp 3458 89
imp 3459 89
imp 3416 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3414 3474
imp 3475 89
imp 3409 3476
imp 3477 89
imp 3478 89
imp 3404 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 1752
imp 3485 89
imp 3486 89
imp 3385 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 148 1
imp 3495 3496
imp 3348 3497
all 3498
all 3499
all 3500
imp 2751 3501
all 3502
all 3503
all 3504
+ 1189 1046
= 169 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 410
all 3511
all 3512
s 3315
* 3514 5
s 3515
= 253 3516
imp 3517 89
all 3518
imp 3519 89
* 1 3516
+ 3521 127
= 17 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3520 3527
imp 3528 89
imp 3529 89
imp 3513 3530
imp 3531 89
imp 3532 89
imp 386 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
+ 945 2362
= 442 3542
imp 3543 89
all 3544
imp 3545 89
+ 912 2367
= 442 3547
imp 3546 3548
+ 3542 1
= 3550 51
imp 3551 89
all 3552
imp 3553 89
imp 3554 191
imp 3555 89
imp 3549 3556
imp 3557 89
= 7 2362
imp 3559 89
all 3560
imp 3561 89
imp 3562 1316
= 2370 5
imp 3564 89
all 3565
imp 3566 89
+ 3506 112
= 3568 127
+ 3417 1048
= 169 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 410
all 3575
all 3576
+ 1086 1057
s 3578
* 3579 5
s 3580
= 253 3581
imp 3582 89
all 3583
imp 3584 89
* 1 3581
+ 3586 127
= 17 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3585 3592
imp 3593 89
imp 3594 89
imp 3577 3595
imp 3596 89
imp 3597 89
imp 386 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 1388
imp 3607 89
imp 3608 89
imp 1662 3609
imp 3610 89
imp 3611 89
imp 3569 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3567 3626
imp 3627 89
imp 3563 3628
imp 3629 89
imp 3630 89
imp 3558 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 1752
imp 3637 89
imp 3638 89
imp 3541 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
+ 3315 508
= 442 3648
imp 3649 89
all 3650
imp 3651 89
+ 2362 471
= 442 3653
imp 3652 3654
+ 3648 1
= 3656 51
imp 3657 89
all 3658
imp 3659 89
imp 3660 191
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 2439
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 2599
imp 3670 89
imp 3671 89
imp 1259 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
+ 1046 945
+ 3681 912
= 442 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 3649
+ 3682 1
= 3688 51
imp 3689 89
all 3690
imp 3691 89
imp 3692 191
imp 3693 89
imp 3687 3694
imp 3695 89
= 7 912
imp 3697 89
all 3698
imp 3699 89
imp 3700 1316
+ 912 1
= 3702 5
imp 3703 89
all 3704
imp 3705 89
+ 1189 112
= 3707 127
= 169 3417
imp 3709 89
all 3710
imp 3711 89
imp 3712 410
all 3713
all 3714
* 3230 5
s 3716
= 253 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 127
= 17 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
imp 3730 89
imp 3715 3731
imp 3732 89
imp 3733 89
imp 386 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 1388
imp 3743 89
imp 3744 89
imp 1662 3745
imp 3746 89
imp 3747 89
imp 3708 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3706 3762
imp 3763 89
imp 3701 3764
imp 3765 89
imp 3766 89
imp 3696 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 1470
imp 3773 89
imp 3774 89
imp 1382 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
+ 1094 1189
= 169 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 410
all 3789
all 3790
s 3681
* 3792 5
s 3793
= 253 3794
imp 3795 89
all 3796
imp 3797 89
* 1 3794
+ 3799 127
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3798 3805
imp 3806 89
imp 3807 89
imp 3791 3808
imp 3809 89
imp 3810 89
imp 386 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
+ 1046 3315
= 442 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 3543
+ 3820 1
= 3826 51
imp 3827 89
all 3828
imp 3829 89
imp 3830 191
imp 3831 89
imp 3825 3832
imp 3833 89
= 7 3315
imp 3835 89
all 3836
imp 3837 89
imp 3838 1316
+ 3315 1
= 3840 5
imp 3841 89
all 3842
imp 3843 89
+ 3784 112
= 3845 127
v n17
+ 3847 3417
= 169 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 410
all 3853
all 3854
+ 1048 1086
s 3856
* 3857 5
s 3858
= 253 3859
imp 3860 89
all 3861
imp 3862 89
* 1 3859
+ 3864 127
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3863 3870
imp 3871 89
imp 3872 89
imp 3855 3873
imp 3874 89
imp 3875 89
imp 386 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 1388
imp 3885 89
imp 3886 89
imp 1662 3887
imp 3888 89
imp 3889 89
imp 3846 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3844 3904
imp 3905 89
imp 3839 3906
imp 3907 89
imp 3908 89
imp 3834 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 1752
imp 3915 89
imp 3916 89
imp 3819 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
= 671 1
imp 3925 3926
imp 3783 3927
+ 3506 945
= 442 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 3683
+ 3929 1
= 3935 51
imp 3936 89
all 3937
imp 3938 89
imp 3939 191
imp 3940 89
imp 3934 3941
imp 3942 89
= 7 945
imp 3944 89
all 3945
imp 3946 89
imp 3947 1316
+ 945 1
= 3949 5
imp 3950 89
all 3951
imp 3952 89
+ 1094 112
= 3954 127
= 169 3847
imp 3956 89
all 3957
imp 3958 89
imp 3959 410
all 3960
all 3961
s 1048
* 3963 5
s 3964
= 253 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 127
= 17 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
imp 3978 89
imp 3962 3979
imp 3980 89
imp 3981 89
imp 386 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 1388
imp 3991 89
imp 3992 89
imp 1662 3993
imp 3994 89
imp 3995 89
imp 3955 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 3953 4010
imp 4011 89
imp 3948 4012
imp 4013 89
imp 4014 89
imp 3943 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 2599
imp 4021 89
imp 4022 89
imp 1575 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
+ 1057 1094
= 169 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 410
all 4037
all 4038
s 3506
* 4040 5
s 4041
= 253 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 127
= 17 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
imp 4055 89
imp 4039 4056
imp 4057 89
imp 4058 89
imp 386 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
+ 1189 3681
= 442 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 3821
+ 4068 1
= 4074 51
imp 4075 89
all 4076
imp 4077 89
imp 4078 191
imp 4079 89
imp 4073 4080
imp 4081 89
= 7 3681
imp 4083 89
all 4084
imp 4085 89
imp 4086 1316
+ 3681 1
= 4088 5
imp 4089 89
all 4090
imp 4091 89
+ 4032 112
= 4093 127
v n18
+ 4095 3847
= 169 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 410
all 4101
all 4102
s 3570
* 4104 5
s 4105
= 253 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 127
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4103 4120
imp 4121 89
imp 4122 89
imp 386 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 1388
imp 4132 89
imp 4133 89
imp 1662 4134
imp 4135 89
imp 4136 89
imp 4094 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4092 4151
imp 4152 89
imp 4087 4153
imp 4154 89
imp 4155 89
imp 4082 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 1752
imp 4162 89
imp 4163 89
imp 4067 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
* 127 5
= 4173 1
imp 4172 4174
imp 4031 4175
all 4176
+ 3784 471
= 442 4178
imp 4179 89
all 4180
imp 4181 89
+ 3506 254
= 442 4183
imp 4182 4184
+ 4178 1
= 4186 51
imp 4187 89
all 4188
imp 4189 89
imp 4190 191
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 2592
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 2599
imp 4200 89
imp 4201 89
imp 1818 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
+ 1086 945
= 169 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 410
all 4216
all 4217
+ 1094 508
s 4219
* 4220 5
s 4221
= 253 4222
imp 4223 89
all 4224
imp 4225 89
* 1 4222
+ 4227 127
= 17 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4226 4233
imp 4234 89
imp 4235 89
imp 4218 4236
imp 4237 89
imp 4238 89
imp 386 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
+ 1189 471
+ 1094 4248
= 442 4249
imp 4250 89
all 4251
imp 4252 89
+ 1046 254
+ 1189 4254
= 442 4255
imp 4253 4256
+ 4249 1
= 4258 51
imp 4259 89
all 4260
imp 4261 89
imp 4262 191
imp 4263 89
imp 4257 4264
imp 4265 89
= 7 4248
imp 4267 89
all 4268
imp 4269 89
imp 4270 1316
+ 4248 1
= 4272 5
imp 4273 89
all 4274
imp 4275 89
+ 4211 112
= 4277 127
v n19
+ 4279 1086
= 169 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 410
all 4285
all 4286
+ 3847 1094
s 4288
* 4289 5
s 4290
= 253 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 127
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
imp 4304 89
imp 4287 4305
imp 4306 89
imp 4307 89
imp 386 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 1388
imp 4317 89
imp 4318 89
imp 1662 4319
imp 4320 89
imp 4321 89
imp 4278 4322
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
imp 4333 89
all 4334
imp 4335 89
imp 4276 4336
imp 4337 89
imp 4271 4338
imp 4339 89
imp 4340 89
imp 4266 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 1752
imp 4347 89
imp 4348 89
imp 4247 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
* 254 5
= 4358 1
imp 4357 4359
imp 4210 4360
all 4361
all 4362
= 442 3315
imp 4364 89
all 4365
imp 4366 89
imp 4367 2363
= 3840 51
imp 4369 89
all 4370
imp 4371 89
imp 4372 191
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 3767
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 1470
imp 4382 89
imp 4383 89
imp 1382 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 442 3681
imp 4393 89
all 4394
imp 4395 89
imp 4396 4364
= 4088 51
imp 4398 89
all 4399
imp 4400 89
imp 4401 191
imp 4402 89
imp 4397 4403
imp 4404 89
imp 4405 4015
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 1752
imp 4411 89
imp 4412 89
imp 1575 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
+ 4032 471
= 442 4422
imp 4423 89
all 4424
imp 4425 89
+ 3784 254
= 442 4427
imp 4426 4428
+ 4422 1
= 4430 51
imp 4431 89
all 4432
imp 4433 89
imp 4434 191
imp 4435 89
imp 4429 4436
imp 4437 89
imp 4438 2592
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 2599
imp 4444 89
imp 4445 89
imp 1818 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
+ 1048 945
= 169 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 410
all 4460
all 4461
+ 1057 508
s 4463
* 4464 5
s 4465
= 253 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 127
= 17 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
imp 4479 89
imp 4462 4480
imp 4481 89
imp 4482 89
imp 386 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
+ 1094 471
+ 1057 4492
= 442 4493
imp 4494 89
all 4495
imp 4496 89
+ 1189 254
+ 1094 4498
= 442 4499
imp 4497 4500
+ 4493 1
= 4502 51
imp 4503 89
all 4504
imp 4505 89
imp 4506 191
imp 4507 89
imp 4501 4508
imp 4509 89
= 7 4492
imp 4511 89
all 4512
imp 4513 89
imp 4514 1316
+ 4492 1
= 4516 5
imp 4517 89
all 4518
imp 4519 89
+ 4455 112
= 4521 127
v n20
+ 4523 1086
= 169 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 410
all 4529
all 4530
+ 4095 1094
s 4532
* 4533 5
s 4534
= 253 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 127
= 17 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
imp 4548 89
imp 4531 4549
imp 4550 89
imp 4551 89
imp 386 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 1388
imp 4561 89
imp 4562 89
imp 1662 4563
imp 4564 89
imp 4565 89
imp 4522 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4520 4580
imp 4581 89
imp 4515 4582
imp 4583 89
imp 4584 89
imp 4510 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 1752
imp 4591 89
imp 4592 89
imp 4491 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 3496
imp 4454 4602
all 4603
all 4604
all 4605
imp 4421 4606
= 442 4498
imp 4608 89
all 4609
imp 4610 89
+ 1046 127
= 442 4612
imp 4611 4613
+ 4498 1
= 4615 51
imp 4616 89
all 4617
imp 4618 89
imp 4619 191
imp 4620 89
imp 4614 4621
imp 4622 89
imp 4623 2531
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 1752
imp 4629 89
imp 4630 89
imp 1505 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
+ 1086 912
+ 4640 471
= 442 4641
imp 4642 89
all 4643
imp 4644 89
+ 4463 254
= 442 4646
imp 4645 4647
+ 4641 1
= 4649 51
imp 4650 89
all 4651
imp 4652 89
imp 4653 191
imp 4654 89
imp 4648 4655
imp 4656 89
imp 4657 2592
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 2599
imp 4663 89
imp 4664 89
imp 1818 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
+ 1086 3386
= 442 4674
imp 4675 89
all 4676
imp 4677 89
+ 1057 3392
= 442 4679
imp 4678 4680
+ 4674 1
= 4682 51
imp 4683 89
all 4684
imp 4685 89
imp 4686 191
imp 4687 89
imp 4681 4688
imp 4689 89
imp 4690 3479
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 1752
imp 4696 89
imp 4697 89
imp 3385 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 3496
imp 4673 4707
all 4708
all 4709
all 4710
imp 4639 4711
all 4712
hyp
spec 3504 254 4714
spec 4713 127 4715
spec 4607 17 4716
mp 4392 4717 4714
spec 4363 112 4718
spec 4177 5 4719
spec 3928 1 4720
mp 3680 4721 4714
mp 3647 4722 4714
intro 4723
intro 4724
intro 4725
gen 4726
gen 4727
gen 4728
gen 4729
gen 4730
gen 4731
intro 4732
+ 3315 472
= 442 4734
imp 4735 89
all 4736
imp 4737 89
+ 2362 255
= 442 4739
imp 4738 4740
+ 4734 1
= 4742 51
imp 4743 89
all 4744
imp 4745 89
imp 4746 191
imp 4747 89
imp 4741 4748
imp 4749 89
imp 4750 3290
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 2599
imp 4756 89
imp 4757 89
imp 3201 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
+ 1189 1197
= 169 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 410
all 4772
all 4773
+ 945 1032
s 4775
* 4776 5
s 4777
= 253 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 127
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4791 89
imp 4774 4792
imp 4793 89
imp 4794 89
imp 386 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
+ 912 472
+ 945 4804
= 442 4805
imp 4806 89
all 4807
imp 4808 89
+ 508 255
+ 912 4810
= 442 4811
imp 4809 4812
+ 4805 1
= 4814 51
imp 4815 89
all 4816
imp 4817 89
imp 4818 191
imp 4819 89
imp 4813 4820
imp 4821 89
= 7 4804
imp 4823 89
all 4824
imp 4825 89
imp 4826 1316
+ 4804 1
= 4828 5
imp 4829 89
all 4830
imp 4831 89
+ 4767 112
= 4833 127
+ 3417 3230
= 169 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 410
all 4840
all 4841
+ 1086 1095
s 4843
* 4844 5
s 4845
= 253 4846
imp 4847 89
all 4848
imp 4849 89
* 1 4846
+ 4851 127
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4850 4857
imp 4858 89
imp 4859 89
imp 4842 4860
imp 4861 89
imp 4862 89
imp 386 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 1388
imp 4872 89
imp 4873 89
imp 1662 4874
imp 4875 89
imp 4876 89
imp 4834 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4832 4891
imp 4892 89
imp 4827 4893
imp 4894 89
imp 4895 89
imp 4822 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 1752
imp 4902 89
imp 4903 89
imp 4803 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 3496
imp 4766 4913
all 4914
all 4915
imp 3500 4916
all 4917
+ 2362 0
= 442 4919
imp 4920 89
all 4921
imp 4922 89
+ 2367 0
= 442 4924
imp 4923 4925
+ 4919 1
= 4927 51
imp 4928 89
all 4929
imp 4930 89
imp 4931 191
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 2704
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 2599
imp 4941 89
imp 4942 89
imp 1686 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
+ 1046 0
= 169 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 410
all 4957
all 4958
+ 912 0
s 4960
* 4961 5
s 4962
= 253 4963
imp 4964 89
all 4965
imp 4966 89
* 1 4963
+ 4968 127
= 17 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4967 4974
imp 4975 89
imp 4976 89
imp 4959 4977
imp 4978 89
imp 4979 89
imp 386 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
+ 508 0
+ 912 4989
= 442 4990
imp 4991 89
all 4992
imp 4993 89
+ 471 0
+ 508 4995
= 442 4996
imp 4994 4997
+ 4990 1
= 4999 51
imp 5000 89
all 5001
imp 5002 89
imp 5003 191
imp 5004 89
imp 4998 5005
imp 5006 89
= 7 4989
imp 5008 89
all 5009
imp 5010 89
imp 5011 1316
+ 4989 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
+ 4952 112
= 5018 127
+ 1048 0
= 169 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 410
all 5025
all 5026
+ 1057 0
s 5028
* 5029 5
s 5030
= 253 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 127
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 5044 89
imp 5027 5045
imp 5046 89
imp 5047 89
imp 386 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 1388
imp 5057 89
imp 5058 89
imp 1662 5059
imp 5060 89
imp 5061 89
imp 5019 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5017 5076
imp 5077 89
imp 5012 5078
imp 5079 89
imp 5080 89
imp 5007 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 1752
imp 5087 89
imp 5088 89
imp 4988 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
= 69 1
imp 5097 5098
imp 4951 5099
all 5100
all 5101
ind 3500
imp 2444 1752
imp 5104 89
imp 5105 89
imp 1259 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
= 254 59
imp 5115 89
imp 4381 5116
imp 5117 89
imp 5118 89
imp 1382 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 4381 1752
imp 5128 89
imp 5129 89
imp 1382 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
= 112 1
imp 5138 5139
imp 5127 5140
imp 4410 2599
imp 5142 89
imp 5143 89
imp 1575 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4421 104
imp 5152 5153
all 5154
= 442 4248
imp 5156 89
all 5157
imp 5158 89
= 442 4254
imp 5159 5160
= 4272 51
imp 5162 89
all 5163
imp 5164 89
imp 5165 191
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 2592
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 2599
imp 5175 89
imp 5176 89
imp 1818 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5174 1752
imp 5186 89
imp 5187 89
imp 1818 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 104
imp 5185 5197
all 5198
all 5199
spec 2739 127 4714
spec 5200 112 5201
spec 5155 17 5202
spec 5141 1 5203
mp 2455 5204 4714
+ 945 127
= 442 5206
imp 5207 89
all 5208
imp 5209 89
= 442 2481
imp 5210 5211
+ 5206 1
= 5213 51
imp 5214 89
all 5215
imp 5216 89
imp 5217 191
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5221 2350
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 2599
imp 5227 89
imp 5228 89
imp 577 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
+ 112 0
add0 112
law 5239
subst 5237 5238 112 5240 4714
mp 5114 5205 5241
= 615 112
= 1 17
+ 3315 0
= 442 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 4920
+ 5245 1
= 5251 51
imp 5252 89
all 5253
imp 5254 89
imp 5255 191
imp 5256 89
imp 5250 5257
imp 5258 89
imp 5259 2704
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 1752
imp 5265 89
imp 5266 89
imp 1686 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 439
spec 2722 1769 4714
spec 5276 5 5277
mp 4951 5278 4714
refl 5
law 5280
subst 5244 5 51 5279 5281
spec 53 17 4714
subst 5243 51 5 5282 5283
subst 3926 17 1 5242 5284
intro 5285
intro 5286
gen 5287
gen 5288
mp 5102 5103 5289
+ 3681 508
= 442 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 3317
+ 5291 1
= 5297 51
imp 5298 89
all 5299
imp 5300 89
imp 5301 191
imp 5302 89
imp 5296 5303
imp 5304 89
imp 5305 2439
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 1752
imp 5311 89
imp 5312 89
imp 1259 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 4184 89
all 5324
imp 5325 89
+ 3681 127
= 442 5327
imp 5326 5328
+ 4183 1
= 5330 51
imp 5331 89
all 5332
imp 5333 89
imp 5334 191
imp 5335 89
imp 5329 5336
imp 5337 89
imp 5338 2531
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 1752
imp 5344 89
imp 5345 89
imp 1505 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
spec 2755 1992 4714
spec 5357 17 5358
= 146 5
+ 1057 1189
= 169 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 410
all 5366
all 5367
s 3349
* 5369 5
s 5370
= 253 5371
imp 5372 89
all 5373
imp 5374 89
* 1 5371
+ 5376 127
= 17 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5375 5382
imp 5383 89
imp 5384 89
imp 5368 5385
imp 5386 89
imp 5387 89
imp 386 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
+ 1046 912
+ 1189 5397
= 442 5398
imp 5399 89
all 5400
imp 5401 89
+ 1046 3357
= 442 5403
imp 5402 5404
+ 5398 1
= 5406 51
imp 5407 89
all 5408
imp 5409 89
imp 5410 191
imp 5411 89
imp 5405 5412
imp 5413 89
= 7 5397
imp 5415 89
all 5416
imp 5417 89
imp 5418 1316
+ 5397 1
= 5420 5
imp 5421 89
all 5422
imp 5423 89
+ 5361 112
= 5425 127
+ 4095 3417
= 169 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 410
all 5432
all 5433
s 3418
* 5435 5
s 5436
= 253 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 127
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
imp 5450 89
imp 5434 5451
imp 5452 89
imp 5453 89
imp 386 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 1388
imp 5463 89
imp 5464 89
imp 1662 5465
imp 5466 89
imp 5467 89
imp 5426 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5424 5482
imp 5483 89
imp 5419 5484
imp 5485 89
imp 5486 89
imp 5414 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 1752
imp 5493 89
imp 5494 89
imp 5396 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
+ 1094 254
= 442 5506
imp 5507 89
all 5508
imp 5509 89
+ 1189 127
= 442 5511
imp 5510 5512
+ 5506 1
= 5514 51
imp 5515 89
all 5516
imp 5517 89
imp 5518 191
imp 5519 89
imp 5513 5520
imp 5521 89
imp 5522 2531
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 1752
imp 5528 89
imp 5529 89
imp 1505 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
spec 2755 471 4714
spec 5541 1187 5542
* 254 112
= 5544 17
* 471 127
= 5546 1
+ 471 127
+ 508 5548
* 5549 4358
* 471 17
* 3393 5551
= 5552 1
* 5549 1
= 1 112
s 5361
= 169 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 410
all 5561
all 5562
s 5369
* 5564 5
s 5565
= 253 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 127
= 17 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
imp 5579 89
imp 5563 5580
imp 5581 89
imp 5582 89
imp 386 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
s 5397
+ 1189 5592
= 442 5593
imp 5594 89
all 5595
imp 5596 89
+ 1046 3358
= 442 5598
imp 5597 5599
+ 5593 1
= 5601 51
imp 5602 89
all 5603
imp 5604 89
imp 5605 191
imp 5606 89
imp 5600 5607
imp 5608 89
= 7 5592
imp 5610 89
all 5611
imp 5612 89
imp 5613 1316
+ 5592 1
= 5615 5
imp 5616 89
all 5617
imp 5618 89
+ 5556 112
= 5620 127
s 5427
= 169 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 410
all 5627
all 5628
s 5435
* 5630 5
s 5631
= 253 5632
imp 5633 89
all 5634
imp 5635 89
* 1 5632
+ 5637 127
= 17 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5636 5643
imp 5644 89
imp 5645 89
imp 5629 5646
imp 5647 89
imp 5648 89
imp 386 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 1388
imp 5658 89
imp 5659 89
imp 1662 5660
imp 5661 89
imp 5662 89
imp 5621 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5619 5677
imp 5678 89
imp 5614 5679
imp 5680 89
imp 5681 89
imp 5609 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 1470
imp 5688 89
imp 5689 89
imp 5591 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
= 169 3427
imp 5699 89
all 5700
imp 5701 89
imp 5702 410
all 5703
all 5704
+ 1094 1046
s 5706
s 5707
* 5708 5
s 5709
= 253 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 127
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 89
imp 5705 5724
imp 5725 89
imp 5726 89
imp 386 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
+ 1094 5369
= 442 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 5594
+ 5736 1
= 5742 51
imp 5743 89
all 5744
imp 5745 89
imp 5746 191
imp 5747 89
imp 5741 5748
imp 5749 89
= 7 5369
imp 5751 89
all 5752
imp 5753 89
imp 5754 1316
+ 5369 1
= 5756 5
imp 5757 89
all 5758
imp 5759 89
+ 3427 112
= 5761 127
+ 4279 3847
s 5763
= 169 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 410
all 5769
all 5770
+ 3847 1048
s 5772
s 5773
* 5774 5
s 5775
= 253 5776
imp 5777 89
all 5778
imp 5779 89
* 1 5776
+ 5781 127
= 17 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
imp 5789 89
imp 5771 5790
imp 5791 89
imp 5792 89
imp 386 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 1388
imp 5802 89
imp 5803 89
imp 1662 5804
imp 5805 89
imp 5806 89
imp 5762 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5760 5821
imp 5822 89
imp 5755 5823
imp 5824 89
imp 5825 89
imp 5750 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 5116
imp 5832 89
imp 5833 89
imp 5735 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
= 169 3426
imp 5843 89
all 5844
imp 5845 89
imp 5846 410
all 5847
all 5848
* 5707 5
s 5850
= 253 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 127
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
imp 5864 89
imp 5849 5865
imp 5866 89
imp 5867 89
imp 386 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
+ 1094 3349
= 442 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 5399
+ 5877 1
= 5883 51
imp 5884 89
all 5885
imp 5886 89
imp 5887 191
imp 5888 89
imp 5882 5889
imp 5890 89
= 7 3349
imp 5892 89
all 5893
imp 5894 89
imp 5895 1316
+ 3349 1
= 5897 5
imp 5898 89
all 5899
imp 5900 89
+ 3426 112
= 5902 127
= 169 5763
imp 5904 89
all 5905
imp 5906 89
imp 5907 410
all 5908
all 5909
* 5773 5
s 5911
= 253 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 127
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 89
imp 5910 5926
imp 5927 89
imp 5928 89
imp 386 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 1388
imp 5938 89
imp 5939 89
imp 1662 5940
imp 5941 89
imp 5942 89
imp 5903 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5901 5957
imp 5958 89
imp 5896 5959
imp 5960 89
imp 5961 89
imp 5891 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 1752
imp 5968 89
imp 5969 89
imp 5876 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
* 3393 1
= 112 5979
imp 5978 5980
imp 5842 5981
+ 1048 1057
s 5983
= 169 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 410
all 5989
all 5990
s 5556
* 5992 5
s 5993
= 253 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 127
= 17 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
imp 6007 89
imp 5991 6008
imp 6009 89
imp 6010 89
imp 386 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
+ 1057 5707
= 442 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 5737
+ 6020 1
= 6026 51
imp 6027 89
all 6028
imp 6029 89
imp 6030 191
imp 6031 89
imp 6025 6032
imp 6033 89
= 7 5707
imp 6035 89
all 6036
imp 6037 89
imp 6038 1316
+ 5707 1
= 6040 5
imp 6041 89
all 6042
imp 6043 89
+ 5984 112
= 6045 127
+ 4523 4095
s 6047
= 169 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 410
all 6053
all 6054
s 5622
* 6056 5
s 6057
= 253 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 127
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
imp 6071 89
imp 6055 6072
imp 6073 89
imp 6074 89
imp 386 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 1388
imp 6084 89
imp 6085 89
imp 1662 6086
imp 6087 89
imp 6088 89
imp 6046 6089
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
imp 6100 89
all 6101
imp 6102 89
imp 6044 6103
imp 6104 89
imp 6039 6105
imp 6106 89
imp 6107 89
imp 6034 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 2599
imp 6114 89
imp 6115 89
imp 6019 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
= 169 5983
imp 6125 89
all 6126
imp 6127 89
imp 6128 410
all 6129
all 6130
* 5556 5
s 6132
= 253 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 127
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 89
imp 6131 6147
imp 6148 89
imp 6149 89
imp 386 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
+ 1057 5706
= 442 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 5878
+ 6159 1
= 6165 51
imp 6166 89
all 6167
imp 6168 89
imp 6169 191
imp 6170 89
imp 6164 6171
imp 6172 89
= 7 5706
imp 6174 89
all 6175
imp 6176 89
imp 6177 1316
+ 5706 1
= 6179 5
imp 6180 89
all 6181
imp 6182 89
+ 5983 112
= 6184 127
= 169 6047
imp 6186 89
all 6187
imp 6188 89
imp 6189 410
all 6190
all 6191
* 5622 5
s 6193
= 253 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 127
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
imp 6207 89
imp 6192 6208
imp 6209 89
imp 6210 89
imp 386 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 1388
imp 6220 89
imp 6221 89
imp 1662 6222
imp 6223 89
imp 6224 89
imp 6185 6225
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
imp 6236 89
all 6237
imp 6238 89
imp 6183 6239
imp 6240 89
imp 6178 6241
imp 6242 89
imp 6243 89
imp 6173 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 1752
imp 6250 89
imp 6251 89
imp 6158 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
* 3387 1
= 5 6261
imp 6260 6262
imp 6124 6263
all 6264
+ 1086 472
= 442 6266
imp 6267 89
all 6268
imp 6269 89
+ 1057 255
= 442 6271
imp 6270 6272
+ 6266 1
= 6274 51
imp 6275 89
all 6276
imp 6277 89
imp 6278 191
imp 6279 89
imp 6273 6280
imp 6281 89
imp 6282 3290
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 2599
imp 6288 89
imp 6289 89
imp 3201 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
+ 1086 471
= 442 6299
imp 6300 89
all 6301
imp 6302 89
+ 1057 254
= 442 6304
imp 6303 6305
+ 6299 1
= 6307 51
imp 6308 89
all 6309
imp 6310 89
imp 6311 191
imp 6312 89
imp 6306 6313
imp 6314 89
imp 6315 2592
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 1752
imp 6321 89
imp 6322 89
imp 1818 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
+ 1046 17
* 6332 1
= 5 6333
imp 6331 6334
imp 6298 6335
all 6336
all 6337
spec 3313 508 4714
spec 6338 5548 6339
spec 6265 17 6340
spec 5982 1 6341
+ 1094 127
= 442 6343
imp 6344 89
all 6345
imp 6346 89
= 442 3707
imp 6347 6348
+ 6343 1
= 6350 51
imp 6351 89
all 6352
imp 6353 89
imp 6354 191
imp 6355 89
imp 6349 6356
imp 6357 89
imp 6358 2350
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 5116
imp 6364 89
imp 6365 89
imp 577 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
+ 471 252
s 5548
= 4810 1
+ 127 471
+ 51 6378
s 3392
= 1 6380
= 6380 1
+ 6378 51
+ 254 508
+ 6384 51
= 6385 1
+ 51 471
+ 127 6387
+ 254 442
+ 51 2476
= 6389 6390
+ 471 8
+ 5 1040
= 6392 6393
all 6394
spec 34 127 4714
spec 6395 51 6396
spec 6391 471 6397
+ 127 2802
+ 254 2804
= 6400 2476
+ 1 508
= 2384 6402
spec 15 471 4714
spec 6403 51 6404
refl 6399
law 6406
subst 6401 2802 6387 6405 6407
+ 6384 1
+ 254 2384
= 6409 6410
+ 471 5
+ 6412 1
= 6413 6392
all 6414
spec 23 127 4714
spec 6415 471 6416
spec 6411 51 6417
subst 6386 6399 6388 6408 6418
subst 6386 6388 6379 6398 6419
s 6378
= 1 6385
+ 6378 0
s 6423
+ 6384 0
s 6425
= 6426 193
add0 6378
law 6428
refl 6424
law 6430
subst 6427 6423 6378 6429 6431
addS 6378 0
law 6433
subst 6386 6424 6421 6432 6434
refl 6383
law 6436
subst 6422 6383 6421 6435 6437
= 6380 193
spec 6403 127 6404
refl 6376
law 6441
subst 6439 5548 6378 6440 6442
subst 6382 6421 6383 6438 6443
subst 6382 6383 6379 6420 6444
subst 6381 6376 6379 6445 6442
+ 51 127
+ 471 6447
+ 51 254
+ 508 6449
= 6450 1
+ 51 5548
+ 51 3392
= 6453 442
refl 6452
law 6455
subst 6454 5548 6378 6440 6456
+ 508 442
+ 51 2384
= 6458 6459
+ 912 8
+ 5 3702
= 6461 6462
all 6463
spec 34 471 4714
spec 6464 51 6465
spec 6460 127 6466
subst 6451 6452 6379 6457 6467
= 4810 2384
= 255 1
+ 1 254
= 2476 6471
spec 15 127 4714
spec 6472 51 6473
= 1 2951
= 2951 1
s 2667
s 2662
= 6478 193
add0 127
law 6480
refl 6477
law 6482
subst 6479 2667 127 6481 6483
addS 127 0
law 6485
subst 6476 6477 252 6484 6486
refl 2788
law 6488
subst 6475 2788 252 6487 6489
subst 6470 2788 6447 6474 6490
refl 6375
law 6492
subst 6469 252 6447 6491 6493
subst 6377 6448 6379 6468 6494
subst 6377 6379 6376 6446 6495
subst 6374 6375 6376 6496 4714
mp 5698 6342 6497
mp 5503 6498 4714
refl 17
law 6500
subst 5555 17 5554 6499 6501
* 3393 5
= 5979 6503
= 1 5551
+ 3506 912
= 442 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 5292
+ 6506 1
= 6512 51
imp 6513 89
all 6514
imp 6515 89
imp 6516 191
imp 6517 89
imp 6511 6518
imp 6519 89
imp 6520 3767
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 2599
imp 6526 89
imp 6527 89
imp 1382 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
+ 3784 945
= 442 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 6507
+ 6537 1
= 6543 51
imp 6544 89
all 6545
imp 6546 89
imp 6547 191
imp 6548 89
imp 6542 6549
imp 6550 89
imp 6551 4015
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 1470
imp 6557 89
imp 6558 89
imp 1575 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
= 5551 1
imp 5978 6568
imp 6567 6569
+ 4032 1046
= 442 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 6538
+ 6571 1
= 6577 51
imp 6578 89
all 6579
imp 6580 89
imp 6581 191
imp 6582 89
imp 6576 6583
imp 6584 89
= 7 1046
imp 6586 89
all 6587
imp 6588 89
imp 6589 1316
+ 1046 1
= 6591 5
imp 6592 89
all 6593
imp 6594 89
+ 1057 112
= 6596 127
= 169 4095
imp 6598 89
all 6599
imp 6600 89
imp 6601 410
all 6602
all 6603
s 3417
* 6605 5
s 6606
= 253 6607
imp 6608 89
all 6609
imp 6610 89
* 1 6607
+ 6612 127
= 17 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
imp 6620 89
imp 6604 6621
imp 6622 89
imp 6623 89
imp 386 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 1388
imp 6633 89
imp 6634 89
imp 1662 6635
imp 6636 89
imp 6637 89
imp 6597 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6595 6652
imp 6653 89
imp 6590 6654
imp 6655 89
imp 6656 89
imp 6585 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 2599
imp 6663 89
imp 6664 89
imp 2506 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
* 508 5
= 6674 1
imp 6260 6675
imp 6673 6676
all 6677
spec 6678 5 4714
spec 6570 1 6679
mp 6536 6680 4714
mp 5503 6681 4714
refl 4358
law 6683
subst 6505 4358 1 6682 6684
refl 5554
law 6686
subst 6504 1 4358 6685 6687
subst 5553 5554 17 6502 6688
* 471 1
= 6690 5552
+ 2367 127
* 6692 5
= 1 127
+ 3506 1232
= 442 6695
imp 6696 89
all 6697
imp 6698 89
+ 3681 1032
= 442 6700
imp 6699 6701
+ 6695 1
= 6703 51
imp 6704 89
all 6705
imp 6706 89
imp 6707 191
imp 6708 89
imp 6702 6709
imp 6710 89
= 7 1232
imp 6712 89
all 6713
imp 6714 89
imp 6715 1316
+ 1232 1
= 6717 5
imp 6718 89
all 6719
imp 6720 89
+ 1524 112
= 6722 127
= 169 6605
imp 6724 89
all 6725
imp 6726 89
imp 6727 410
all 6728
all 6729
s 3230
* 6731 5
s 6732
= 253 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 127
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
imp 6746 89
imp 6730 6747
imp 6748 89
imp 6749 89
imp 386 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 1388
imp 6759 89
imp 6760 89
imp 1662 6761
imp 6762 89
imp 6763 89
imp 6723 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6721 6778
imp 6779 89
imp 6716 6780
imp 6781 89
imp 6782 89
imp 6711 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 5116
imp 6789 89
imp 6790 89
imp 2103 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
+ 3784 1197
= 442 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 6696
+ 6800 1
= 6806 51
imp 6807 89
all 6808
imp 6809 89
imp 6810 191
imp 6811 89
imp 6805 6812
imp 6813 89
= 7 1197
imp 6815 89
all 6816
imp 6817 89
imp 6818 1316
+ 1197 1
= 6820 5
imp 6821 89
all 6822
imp 6823 89
+ 1095 112
= 6825 127
s 3847
= 169 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 410
all 6832
all 6833
s 3963
* 6835 5
s 6836
= 253 6837
imp 6838 89
all 6839
imp 6840 89
* 1 6837
+ 6842 127
= 17 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6841 6848
imp 6849 89
imp 6850 89
imp 6834 6851
imp 6852 89
imp 6853 89
imp 386 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 1388
imp 6863 89
imp 6864 89
imp 1662 6865
imp 6866 89
imp 6867 89
imp 6826 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6824 6882
imp 6883 89
imp 6819 6884
imp 6885 89
imp 6886 89
imp 6814 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
= 471 59
imp 6893 89
imp 6892 6894
imp 6895 89
imp 6896 89
imp 1924 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6556 1752
imp 6906 89
imp 6907 89
imp 1575 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
* 3321 1
= 127 6917
imp 6916 6918
imp 6905 6919
= 253 1966
imp 6921 89
all 6922
imp 6923 89
+ 1971 127
= 17 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 6932 89
imp 1963 6933
imp 6934 89
imp 6935 89
imp 386 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
+ 4032 1331
= 442 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 6801
+ 6945 1
= 6951 51
imp 6952 89
all 6953
imp 6954 89
imp 6955 191
imp 6956 89
imp 6950 6957
imp 6958 89
= 7 1331
imp 6960 89
all 6961
imp 6962 89
imp 6963 1316
+ 1331 1
= 6965 5
imp 6966 89
all 6967
imp 6968 89
+ 1058 112
= 6970 127
s 4095
= 169 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 410
all 6977
all 6978
s 6605
* 6980 5
s 6981
= 253 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 127
= 17 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
imp 6995 89
imp 6979 6996
imp 6997 89
imp 6998 89
imp 386 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 1388
imp 7008 89
imp 7009 89
imp 1662 7010
imp 7011 89
imp 7012 89
imp 6971 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 6969 7027
imp 7028 89
imp 6964 7029
imp 7030 89
imp 7031 89
imp 6959 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 2599
imp 7038 89
imp 7039 89
imp 6944 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 6662 1752
imp 7049 89
imp 7050 89
imp 2506 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
* 3316 1
= 5 7060
imp 7059 7061
imp 7048 7062
all 7063
+ 3578 472
= 442 7065
imp 7066 89
all 7067
imp 7068 89
+ 4032 255
= 442 7070
imp 7069 7071
+ 7065 1
= 7073 51
imp 7074 89
all 7075
imp 7076 89
imp 7077 191
imp 7078 89
imp 7072 7079
imp 7080 89
imp 7081 3290
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 2599
imp 7087 89
imp 7088 89
imp 3201 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
+ 3578 471
= 442 7098
imp 7099 89
all 7100
imp 7101 89
+ 4032 254
= 442 7103
imp 7102 7104
+ 7098 1
= 7106 51
imp 7107 89
all 7108
imp 7109 89
imp 7110 191
imp 7111 89
imp 7105 7112
imp 7113 89
imp 7114 2592
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 1752
imp 7120 89
imp 7121 89
imp 1818 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
+ 3681 17
* 7131 1
= 5 7132
imp 7130 7133
imp 7097 7134
all 7135
all 7136
spec 3313 2367 4714
spec 7137 127 7138
spec 7064 112 7139
spec 6920 5 7140
mp 6799 7141 4714
mp 6536 7142 4714
refl 112
law 7144
subst 6694 112 6693 7143 7145
* 3321 17
* 471 7147
= 7148 1
* 127 254
* 5 7150
* 254 471
* 5 7152
* 254 508
* 5 7154
+ 7153 7155
+ 7151 7156
= 1 5552
+ 471 508
+ 127 7159
* 5 254
* 7160 7161
+ 508 912
+ 254 7163
* 17 471
* 7164 7165
= 7166 1
* 127 7161
* 7159 7161
+ 7168 7169
* 254 7165
* 7163 7165
+ 7171 7172
= 7173 1
+ 7151 7169
* 17 7152
+ 7176 7172
+ 7176 1
= 7177 7178
= 7172 1
* 471 7161
* 508 7161
+ 7181 7182
* 508 7165
* 912 7165
+ 7184 7185
= 7186 1
+ 7153 7182
* 471 508
* 17 7189
+ 7190 7185
+ 7190 1
= 7191 7192
= 7185 1
* 508 254
* 5 7195
* 912 471
* 17 7197
= 7198 70
* 912 1
* 1 912
= 7200 7201
spec 66 508 4714
spec 7202 254 7203
refl 7196
law 7205
subst 7199 7195 7154 7204 7206
* 5 508
* 7208 254
* 17 912
* 7210 1
* 17 7200
= 7211 7212
* 148 1
* 112 59
= 7214 7215
all 7216
spec 86 5 4714
spec 7217 508 7218
spec 7213 254 7219
* 6674 254
* 912 17
* 7222 471
* 1 471
= 7223 7224
spec 7202 5 7203
refl 7221
law 7227
subst 7225 6674 7208 7226 7228
= 1 7223
* 7222 1
* 912 70
= 7231 7232
* 945 5
* 7234 1
* 945 59
= 7235 7236
all 7237
spec 86 508 4714
spec 7238 5 7239
spec 7233 254 7240
subst 7230 7221 7182 7241 7228
subst 7194 7221 7209 7229 7242
subst 7194 7209 7196 7220 7243
subst 7194 7196 7155 7207 7244
refl 7188
law 7246
subst 7193 7182 7155 7245 7247
+ 1 7185
= 7186 7249
= 7184 1
* 471 254
* 5 7252
* 508 471
* 17 7254
= 7255 70
* 508 1
* 1 508
= 7257 7258
spec 66 471 4714
spec 7259 254 7260
refl 7253
law 7262
subst 7256 7252 7152 7261 7263
* 5 471
* 7265 254
* 17 508
* 7267 1
* 17 7257
= 7268 7269
spec 7217 471 7218
spec 7270 254 7271
* 471 5
* 7273 254
* 508 17
* 7275 471
= 7276 7224
spec 7259 5 7260
refl 7274
law 7279
subst 7277 7273 7265 7278 7280
= 1 7276
* 7275 1
* 508 70
= 7283 7284
* 912 5
* 7286 1
* 912 59
= 7287 7288
all 7289
spec 86 471 4714
spec 7290 5 7291
spec 7285 254 7292
subst 7282 7274 7181 7293 7280
subst 7251 7274 7266 7281 7294
subst 7251 7266 7253 7272 7295
subst 7251 7253 7153 7264 7296
refl 7183
law 7298
subst 7250 7181 7153 7297 7299
subst 7187 7188 7156 7248 7300
* 7163 1
+ 7257 7200
= 7302 7303
+ 912 5
* 7305 1
+ 7200 59
= 7306 7307
all 7308
spec 80 471 4714
spec 7309 508 7310
spec 7304 7161 7311
subst 7180 7183 7156 7301 7312
refl 7175
law 7314
subst 7179 7169 7156 7313 7315
+ 1 7172
= 7173 7317
= 7171 1
* 5 127
* 7320 254
* 17 254
* 7322 1
* 254 1
* 17 7324
= 7323 7325
spec 7217 127 7218
spec 7326 254 7327
* 4173 254
* 254 17
* 7330 471
= 7331 7224
* 1 254
= 7324 7333
spec 66 127 4714
spec 7334 5 7335
refl 7329
law 7337
subst 7332 4173 7320 7336 7338
= 1 7331
* 7330 1
* 254 70
= 7341 7342
* 7273 1
* 471 59
= 7344 7345
all 7346
spec 86 127 4714
spec 7347 5 7348
spec 7343 254 7349
subst 7340 7329 7168 7350 7338
subst 7319 7329 7321 7339 7351
subst 7319 7321 7151 7328 7352
refl 7170
law 7354
subst 7318 7168 7151 7353 7355
subst 7174 7175 7157 7316 7356
* 7164 1
+ 7324 7302
= 7358 7359
* 6412 1
+ 6690 59
= 7361 7362
all 7363
spec 80 127 4714
spec 7364 7159 7365
spec 7360 7161 7366
subst 7167 7170 7157 7357 7367
* 7160 4358
* 7164 5551
= 7370 7358
= 6690 7224
spec 66 254 4714
spec 7372 5 7373
refl 7369
law 7375
subst 7371 4358 7161 7374 7376
* 1 5551
= 5552 7378
= 3393 1
+ 508 6378
+ 912 6384
= 7382 1
+ 127 2367
+ 254 2362
= 7385 2476
+ 1 912
= 3702 7387
spec 15 508 4714
spec 7388 471 7389
refl 7384
law 7391
subst 7386 2367 7159 7390 7392
+ 912 2476
+ 254 3702
= 7394 7395
+ 945 8
+ 5 3949
= 7397 7398
all 7399
spec 34 508 4714
spec 7400 127 7401
spec 7396 471 7402
subst 7383 7384 7160 7393 7403
= 3393 3702
refl 5549
law 7406
subst 7405 5548 6378 6440 7407
subst 7380 7381 7160 7404 7408
refl 5550
law 7410
subst 7379 5549 7160 7409 7411
subst 5553 7369 7162 7377 7412
subst 5553 7162 7157 7368 7413
subst 7158 5550 7157 7414 7411
+ 7265 7208
+ 7320 7416
* 254 7417
+ 7267 7210
+ 7322 7419
* 471 7420
= 7421 1
* 254 7320
* 254 7416
+ 7423 7424
* 471 7322
* 471 7419
+ 7426 7427
= 7428 1
+ 7151 7424
+ 7176 7427
= 7431 7178
= 7427 1
* 254 7265
* 254 7208
+ 7434 7435
* 471 7267
* 471 7210
+ 7437 7438
= 7439 1
+ 7153 7435
+ 7190 7438
= 7442 7192
= 7438 1
* 7161 508
* 7165 1
* 17 6690
= 7446 7447
spec 7217 254 7218
spec 7448 508 7449
* 4358 508
* 5551 912
= 7452 7201
refl 7451
law 7454
subst 7453 4358 7161 7374 7455
= 1 7452
* 5551 1
* 471 70
= 7458 7459
* 6674 1
* 508 59
= 7461 7462
all 7463
spec 86 254 4714
spec 7464 5 7465
spec 7460 508 7466
subst 7457 7451 7435 7467 7455
subst 7444 7451 7445 7456 7468
subst 7444 7445 7155 7450 7469
refl 7441
law 7471
subst 7443 7435 7155 7470 7472
+ 1 7438
= 7439 7474
= 7437 1
* 7161 471
spec 7448 471 7449
* 4358 471
* 5551 508
= 7480 7258
refl 7479
law 7482
subst 7481 4358 7161 7374 7483
= 1 7480
spec 7460 471 7466
subst 7485 7479 7434 7486 7483
subst 7476 7479 7477 7484 7487
subst 7476 7477 7153 7478 7488
refl 7436
law 7490
subst 7475 7434 7153 7489 7491
subst 7440 7441 7156 7473 7492
+ 7267 1
* 471 7494
+ 7437 6690
= 7495 7496
* 508 8
+ 6674 7257
= 7498 7499
all 7500
spec 74 254 4714
spec 7501 7265 7502
spec 7497 7208 7503
subst 7433 7436 7156 7493 7504
refl 7430
law 7506
subst 7432 7424 7156 7505 7507
+ 1 7427
= 7428 7509
= 7426 1
* 254 127
* 5 7512
* 17 7252
= 7514 70
spec 7372 127 7373
refl 7513
law 7517
subst 7515 7512 7150 7516 7518
* 7161 127
spec 7448 127 7449
* 4358 127
* 5551 254
= 7523 7333
refl 7522
law 7525
subst 7524 4358 7161 7374 7526
= 1 7523
spec 7460 127 7466
subst 7528 7522 7423 7529 7526
subst 7511 7522 7520 7527 7530
subst 7511 7520 7513 7521 7531
subst 7511 7513 7151 7519 7532
refl 7425
law 7534
subst 7510 7423 7151 7533 7535
subst 7429 7430 7157 7508 7536
+ 7322 1
* 471 7538
+ 7426 6690
= 7539 7540
spec 7501 7320 7502
spec 7541 7416 7542
subst 7422 7425 7157 7537 7543
= 7148 6690
= 7147 1
* 7160 5
* 7164 17
= 7548 1
* 7159 5
+ 4173 7550
* 7163 17
+ 7330 7552
= 7553 1
+ 7320 7550
+ 7322 7552
= 7556 7538
= 7552 1
+ 7273 6674
+ 7275 7222
= 7560 1
+ 7265 6674
+ 7267 7222
= 7563 7494
refl 7562
law 7565
subst 7564 6674 7208 7226 7566
+ 1 7222
= 7560 7568
refl 7559
law 7570
subst 7569 7273 7265 7278 7571
subst 7561 7562 7416 7567 7572
spec 7304 5 7311
subst 7558 7559 7416 7573 7574
refl 7555
law 7576
subst 7557 7550 7416 7575 7577
+ 1 7552
= 7553 7579
refl 7551
law 7581
subst 7580 4173 7320 7336 7582
subst 7554 7555 7417 7578 7583
spec 7360 5 7366
subst 7549 7551 7417 7584 7585
* 1 17
= 7147 7587
= 3321 1
+ 7159 127
+ 7163 254
= 7591 1
+ 127 508
+ 471 7593
+ 508 2476
= 7595 6410
spec 6464 127 6465
spec 7596 508 7597
+ 508 127
+ 471 7599
+ 912 254
+ 508 7601
= 7602 2384
spec 7388 127 7389
refl 7600
law 7605
subst 7603 7599 7593 7604 7606
+ 7163 1
+ 508 3702
= 7608 7609
+ 7305 1
= 7611 6461
all 7612
spec 23 471 4714
spec 7613 508 7614
spec 7610 127 7615
subst 7592 7600 7594 7607 7616
subst 7592 7594 7160 7598 7617
= 3321 6471
refl 6692
law 7620
subst 7619 2367 7159 7390 7621
subst 7589 7590 7160 7618 7622
refl 6693
law 7624
subst 7588 6692 7160 7623 7625
subst 7546 7547 7417 7586 7626
* 254 6693
refl 7628
law 7629
subst 7545 6693 7417 7627 7630
subst 7149 7418 7157 7544 7631
subst 7149 7157 5550 7415 7632
subst 6691 6693 112 7146 7633
subst 5547 5550 17 6689 7634
mp 5545 4714 7635
intro 7636
gen 7637
mp 5505 5543 7638
intro 7639
dne 7640
mp 5360 4714 7641
intro 7642
gen 7643
mp 5323 5359 7644
intro 7645
dne 7646
intro 7647
intro 7648
gen 7649
gen 7650
intro 7651
gen 7652
mp 4918 5290 7653
intro 7654
gen 7655
gen 7656
gen 7657
mp 3505 4733 7658
intro 7659
= 2202 0
imp 7661 89
= 1769 193
imp 7663 89
all 7664
spec 198 2202 4714
mp 7662 7666 4714
* 1769 5
= 17 7668
+ 1 51
* 7670 5
* 1992 17
= 1 7672
+ 5 51
* 7674 17
= 7587 7675
= 1 1992
refl 1769
law 7678
subst 7677 1769 193 4714 7679
* 6 17
= 7681 1
+ 64 5
= 1 7675
= 7675 1
* 442 5
+ 51 5
* 7687 17
= 7688 1
+ 5 64
= 25 42
spec 15 5 4714
spec 7691 64 7692
+ 372 64
* 51 17
* 5 17
+ 7695 7696
+ 1 7696
= 7697 7698
spec 56 5 4714
refl 7694
law 7701
subst 7699 372 5 7700 7702
* 7687 1
+ 55 59
= 7704 7705
all 7706
spec 80 51 4714
spec 7707 1 7708
spec 7706 5 7709
subst 7689 7694 7690 7703 7710
subst 7689 7690 7683 7693 7711
= 7675 7587
spec 15 1 4714
spec 14 51 7714
refl 7671
law 7716
subst 7713 7670 442 7715 7717
subst 7685 7686 7683 7712 7718
subst 7684 7671 7683 7719 7717
= 7681 7587
= 6 1
= 1 7674
= 7674 1
+ 1 0
s 7725
+ 5 0
s 7727
= 7728 193
add0 1
law 7730
refl 7726
law 7732
subst 7729 7725 1 7731 7733
addS 1 0
law 7735
subst 7724 7726 193 7734 7736
refl 7670
law 7738
subst 7723 7670 193 7737 7739
subst 7722 7670 442 7715 7740
* 193 5
refl 7742
law 7743
subst 7721 193 442 7741 7744
subst 7682 7686 7683 7712 7745
subst 7682 7683 7671 7720 7746
subst 7676 193 1769 7680 7747
refl 7668
law 7749
subst 7673 7668 7671 7748 7750
= 414 471
imp 7752 89
all 7753
imp 7754 89
imp 7755 191
= 1040 112
imp 7757 89
all 7758
imp 7759 89
= 1045 471
imp 1224 1447
imp 7762 89
imp 7763 89
imp 7761 7764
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
imp 7775 89
all 7776
imp 7777 89
imp 7760 7778
imp 7779 89
imp 7756 7780
imp 7781 89
imp 7782 2599
imp 7783 89
imp 7784 89
imp 1259 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
= 169 2814
imp 7794 89
all 7795
imp 7796 89
imp 7797 410
all 7798
all 7799
s 2962
* 7801 5
s 7802
= 253 7803
imp 7804 89
all 7805
imp 7806 89
* 1 7803
+ 7808 127
= 17 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7807 7814
imp 7815 89
imp 7816 89
imp 7800 7817
imp 7818 89
imp 7819 89
imp 386 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
s 2791
+ 7829 1
= 7830 2802
imp 7831 89
all 7832
imp 7833 89
imp 7834 191
+ 2802 1
= 7836 2791
imp 7837 89
all 7838
imp 7839 89
+ 2851 112
= 7841 2802
= 1056 2854
imp 7843 89
all 7844
imp 7845 89
+ 2859 254
= 17 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7846 7852
imp 7853 89
imp 7854 89
imp 2850 7855
imp 7856 89
imp 7857 89
imp 386 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
= 253 2975
imp 7867 89
all 7868
imp 7869 89
+ 2980 127
= 17 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7870 7876
imp 7877 89
imp 7878 89
imp 2972 7879
imp 7880 89
imp 7881 89
imp 386 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 1282
imp 7891 89
imp 7892 89
imp 7866 7893
imp 7894 89
imp 7895 89
imp 7842 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7840 7910
imp 7911 89
imp 7835 7912
imp 7913 89
imp 7914 1470
imp 7915 89
imp 7916 89
imp 7828 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
= 2790 2804
imp 7926 89
all 7927
imp 7928 89
imp 7929 191
+ 2804 1
= 7931 2788
imp 7932 89
all 7933
imp 7934 89
+ 2814 112
= 7936 2804
+ 1048 51
= 169 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 410
all 7943
all 7944
s 3001
* 7946 5
s 7947
= 253 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 127
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
imp 7961 89
imp 7945 7962
imp 7963 89
imp 7964 89
imp 386 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 1282
imp 7974 89
imp 7975 89
imp 2842 7976
imp 7977 89
imp 7978 89
imp 7937 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7935 7993
imp 7994 89
imp 7930 7995
imp 7996 89
imp 7997 5116
imp 7998 89
imp 7999 89
imp 2879 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
= 253 508
imp 8009 89
all 8010
imp 8011 89
imp 8012 191
= 2384 127
imp 8014 89
all 8015
imp 8016 89
= 2389 508
imp 2414 1282
imp 8019 89
imp 8020 89
imp 1358 8021
imp 8022 89
imp 8023 89
imp 8018 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8017 8038
imp 8039 89
imp 8013 8040
imp 8041 89
imp 8042 1752
imp 8043 89
imp 8044 89
imp 1382 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
* 7674 1
= 112 8054
imp 8053 8055
imp 8008 8056
= 253 2817
imp 8058 89
all 8059
imp 8060 89
+ 2822 127
= 17 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8061 8067
imp 8068 89
imp 8069 89
imp 2813 8070
imp 8071 89
imp 8072 89
imp 386 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
s 2951
+ 8082 1
= 8083 2962
imp 8084 89
all 8085
imp 8086 89
imp 8087 191
+ 2962 1
= 8089 2951
imp 8090 89
all 8091
imp 8092 89
+ 2843 112
= 8094 2962
= 1056 3011
imp 8096 89
all 8097
imp 8098 89
+ 3016 254
= 17 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
imp 8107 89
imp 3008 8108
imp 8109 89
imp 8110 89
imp 386 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
+ 3417 51
= 169 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 410
all 8125
all 8126
s 2965
* 8128 5
s 8129
= 253 8130
imp 8131 89
all 8132
imp 8133 89
* 1 8130
+ 8135 127
= 17 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8134 8141
imp 8142 89
imp 8143 89
imp 8127 8144
imp 8145 89
imp 8146 89
imp 386 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 1282
imp 8156 89
imp 8157 89
imp 8119 8158
imp 8159 89
imp 8160 89
imp 8095 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8093 8175
imp 8176 89
imp 8088 8177
imp 8178 89
imp 8179 2599
imp 8180 89
imp 8181 89
imp 8081 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
= 1056 912
imp 8191 89
all 8192
imp 8193 89
imp 8194 191
= 3702 254
imp 8196 89
all 8197
imp 8198 89
= 3707 912
imp 3742 1282
imp 8201 89
imp 8202 89
imp 1551 8203
imp 8204 89
imp 8205 89
imp 8200 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8199 8220
imp 8221 89
imp 8195 8222
imp 8223 89
imp 8224 1752
imp 8225 89
imp 8226 89
imp 1575 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
* 2905 1
= 5 8236
imp 8235 8237
imp 8190 8238
all 8239
spec 3145 1 4714
spec 3144 112 8241
spec 8240 17 8242
spec 8057 5 8243
= 414 2804
imp 8245 89
all 8246
imp 8247 89
imp 8248 191
= 7931 112
imp 8250 89
all 8251
imp 8252 89
= 7936 471
imp 1224 7976
imp 8255 89
imp 8256 89
imp 8254 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8253 8271
imp 8272 89
imp 8249 8273
imp 8274 89
imp 8275 5116
imp 8276 89
imp 8277 89
imp 2879 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
subst 7723 7670 442 7715 7739
subst 7722 442 7670 8287 7741
subst 7723 193 1769 7680 8288
s 2362
+ 8290 1
= 8291 112
imp 8292 89
all 8293
imp 8294 89
imp 8295 191
= 113 2362
imp 8297 89
all 8298
imp 8299 89
= 1322 3506
= 1056 3581
imp 8302 89
all 8303
imp 8304 89
+ 3586 254
= 17 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
imp 8313 89
imp 3577 8314
imp 8315 89
imp 8316 89
imp 386 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 1416
imp 8326 89
imp 8327 89
imp 8301 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8300 8342
imp 8343 89
imp 8296 8344
imp 8345 89
imp 8346 5116
imp 8347 89
imp 8348 89
imp 577 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
= 252 1
+ 51 112
= 1 2788
+ 1 127
= 128 8361
spec 15 112 4714
spec 8362 51 8363
refl 2791
law 8365
subst 8360 2791 8359 8364 8366
= 2788 1
s 5238
= 6477 193
refl 8369
law 8371
subst 8370 5238 112 5240 8372
addS 112 0
law 8374
subst 8368 8369 275 8373 8375
subst 8360 2791 275 8376 8366
subst 8358 2791 8359 8364 8377
subst 8358 8359 2791 8367 8378
+ 254 252
= 442 8380
imp 8381 89
all 8382
imp 8383 89
+ 51 1769
+ 127 275
= 8385 8386
imp 8384 8387
+ 8380 1
= 8389 51
imp 8390 89
all 8391
imp 8392 89
= 1769 0
imp 8393 8394
imp 8395 89
imp 8388 8396
imp 8397 89
= 169 1331
imp 8399 89
all 8400
imp 8401 89
imp 8402 410
all 8403
all 8404
s 1232
* 8406 5
s 8407
= 253 8408
imp 8409 89
all 8410
imp 8411 89
* 1 8408
+ 8413 127
= 17 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8412 8419
imp 8420 89
imp 8421 89
imp 8405 8422
imp 8423 89
imp 8424 89
imp 386 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
+ 912 1032
= 442 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 3203
+ 8434 1
= 8440 51
imp 8441 89
all 8442
imp 8443 89
imp 8444 191
imp 8445 89
imp 8439 8446
imp 8447 89
= 7 1032
imp 8449 89
all 8450
imp 8451 89
imp 8452 1316
= 1033 5
imp 8454 89
all 8455
imp 8456 89
+ 1331 112
= 8458 127
= 169 3963
imp 8460 89
all 8461
imp 8462 89
imp 8463 410
all 8464
all 8465
s 1058
* 8467 5
s 8468
= 253 8469
imp 8470 89
all 8471
imp 8472 89
* 1 8469
+ 8474 127
= 17 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8482 89
imp 8466 8483
imp 8484 89
imp 8485 89
imp 386 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 1388
imp 8495 89
imp 8496 89
imp 1662 8497
imp 8498 89
imp 8499 89
imp 8459 8500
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
imp 8511 89
all 8512
imp 8513 89
imp 8457 8514
imp 8515 89
imp 8453 8516
imp 8517 89
imp 8518 89
imp 8448 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 1470
imp 8525 89
imp 8526 89
imp 8433 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
+ 945 1232
= 442 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 8435
+ 8536 1
= 8542 51
imp 8543 89
all 8544
imp 8545 89
imp 8546 191
imp 8547 89
imp 8541 8548
imp 8549 89
imp 8550 6783
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 5116
imp 8556 89
imp 8557 89
imp 2103 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 3208 89
all 8567
imp 8568 89
imp 8569 8381
+ 3207 1
= 8571 51
imp 8572 89
all 8573
imp 8574 89
imp 8575 191
imp 8576 89
imp 8570 8577
imp 8578 89
= 414 1032
imp 8580 89
all 8581
imp 8582 89
imp 8583 191
= 1033 112
imp 8585 89
all 8586
imp 8587 89
= 8458 471
imp 8494 1282
imp 8590 89
imp 8591 89
imp 1224 8592
imp 8593 89
imp 8594 89
imp 8589 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8588 8609
imp 8610 89
imp 8584 8611
imp 8612 89
imp 8613 5116
imp 8614 89
imp 8615 89
imp 2103 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8579 8624
imp 8566 8625
+ 1046 1197
= 442 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 8537
+ 8627 1
= 8633 51
imp 8634 89
all 8635
imp 8636 89
imp 8637 191
imp 8638 89
imp 8632 8639
imp 8640 89
imp 8641 6887
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 2599
imp 8647 89
imp 8648 89
imp 1924 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
= 414 1232
imp 8658 89
all 8659
imp 8660 89
imp 8661 191
= 6717 112
imp 8663 89
all 8664
imp 8665 89
= 6722 471
imp 6758 1282
imp 8668 89
imp 8669 89
imp 1224 8670
imp 8671 89
imp 8672 89
imp 8667 8673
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
imp 8684 89
all 8685
imp 8686 89
imp 8666 8687
imp 8688 89
imp 8662 8689
imp 8690 89
imp 8691 2599
imp 8692 89
imp 8693 89
imp 1924 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 3218 8702
imp 8657 8703
all 8704
imp 5211 89
all 8706
imp 8707 89
+ 508 17
= 442 8709
imp 8708 8710
+ 2481 1
= 8712 51
imp 8713 89
all 8714
imp 8715 89
imp 8716 191
imp 8717 89
imp 8711 8718
imp 8719 89
imp 8720 2655
imp 5185 8721
all 8722
all 8723
spec 2660 127 4714
spec 8724 275 8725
spec 8705 17 8726
spec 8626 1769 8727
mp 8535 8728 4714
imp 8381 8579
= 8 3207
= 25 3202
imp 8732 89
all 8733
imp 8734 89
imp 8735 8731
= 3210 17
imp 8737 89
all 8738
imp 8739 89
imp 8740 191
imp 8741 89
imp 8736 8742
imp 8743 89
imp 8731 8744
all 8745
spec 3149 8386 4714
spec 8746 51 8747
spec 8730 1769 8748
+ 51 1992
= 8750 1
+ 112 127
+ 51 8752
= 1 8380
= 8380 1
+ 127 8359
+ 254 6447
= 8757 1
= 8750 442
spec 6472 112 6473
refl 8385
law 8761
subst 8759 1769 8752 8760 8762
spec 6391 112 6397
subst 8758 8385 8753 8763 8764
= 8380 2476
refl 8386
law 8767
subst 8766 275 8359 8378 8768
subst 8755 8756 8753 8765 8769
subst 8754 8386 8753 8770 8768
subst 8751 8753 8386 8771 8763
mp 8387 8749 8772
mp 8398 8729 8773
subst 8357 275 2791 8379 8774
subst 8286 1769 7670 8289 8775
mp 7925 8244 8776
imp 2444 2599
imp 8778 89
imp 8779 89
imp 1259 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
= 414 508
imp 8789 89
all 8790
imp 8791 89
imp 8792 191
= 2384 112
imp 8794 89
all 8795
imp 8796 89
= 2389 471
imp 1224 8021
imp 8799 89
imp 8800 89
imp 8798 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8797 8815
imp 8816 89
imp 8793 8817
imp 8818 89
imp 8819 1470
imp 8820 89
imp 8821 89
imp 1382 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 2470 8830
imp 4392 8831
= 414 912
imp 8833 89
all 8834
imp 8835 89
imp 8836 191
= 3702 112
imp 8838 89
all 8839
imp 8840 89
= 3707 471
imp 1224 8203
imp 8843 89
imp 8844 89
imp 8842 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8841 8859
imp 8860 89
imp 8837 8861
imp 8862 89
imp 8863 2599
imp 8864 89
imp 8865 89
imp 1575 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 2557 8874
imp 5152 8875
all 8876
spec 8724 112 8725
spec 8877 5 8878
spec 8832 1 8879
mp 8788 8880 4714
imp 2265 2470
= 8 2456
= 25 2367
imp 8884 89
all 8885
imp 8886 89
imp 8887 8883
= 2549 17
imp 8889 89
all 8890
imp 8891 89
imp 8892 191
imp 8893 89
imp 8888 8894
imp 8895 89
imp 8883 8896
all 8897
spec 3149 1769 4714
spec 8898 51 8899
spec 8882 1 8900
= 7687 1
subst 7677 1769 7670 8289 7679
subst 8902 7670 1769 8903 8287
mp 2198 8901 8904
mp 2278 8881 8905
mp 7793 8777 8906
subst 5139 7671 7668 7751 8907
mp 7669 4714 8908
intro 8909
gen 8910
mp 7665 7667 8911
intro 8912
dne 8913
mp 3308 4714 8914
intro 8915
= 17 1
= 1 7668
= 64 0
= 1 1769
refl 2202
law 8921
subst 8920 2202 0 4714 8922
spec 49 1 4714
subst 8919 0 2202 8923 8924
refl 3307
law 8926
subst 8918 3307 0 8925 8927
s 2456
+ 8929 1
= 8930 255
imp 8931 89
all 8932
imp 8933 89
imp 8934 191
= 1056 2456
imp 8936 89
all 8937
imp 8938 89
+ 1232 112
= 8940 3315
= 169 3578
imp 8942 89
all 8943
imp 8944 89
imp 8945 410
all 8946
all 8947
s 3784
* 8949 5
s 8950
= 1056 8951
imp 8952 89
all 8953
imp 8954 89
* 1 8951
+ 8956 254
= 17 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8955 8962
imp 8963 89
imp 8964 89
imp 8948 8965
imp 8966 89
imp 8967 89
imp 386 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 6944 1282
imp 8977 89
imp 8978 89
imp 8976 8979
imp 8980 89
imp 8981 89
imp 8941 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8939 8996
imp 8997 89
imp 8935 8998
imp 8999 89
imp 9000 2599
imp 9001 89
imp 9002 89
imp 3201 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
s 1769
+ 9012 1
= 9013 275
imp 9014 89
all 9015
imp 9016 89
s 1992
+ 9018 1
= 9019 252
imp 9020 89
all 9021
imp 9022 89
s 2367
+ 9024 1
= 9025 472
imp 9026 89
all 9027
imp 9028 89
imp 9029 191
= 3072 2367
imp 9031 89
all 9032
imp 9033 89
= 3228 3681
= 169 3856
imp 9036 89
all 9037
imp 9038 89
imp 9039 410
all 9040
all 9041
s 4032
* 9043 5
s 9044
= 1056 9045
imp 9046 89
all 9047
imp 9048 89
* 1 9045
+ 9050 254
= 17 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9049 9056
imp 9057 89
imp 9058 89
imp 9042 9059
imp 9060 89
imp 9061 89
imp 386 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 3265 1282
imp 9071 89
imp 9072 89
imp 9070 9073
imp 9074 89
imp 9075 89
imp 9035 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9034 9090
imp 9091 89
imp 9030 9092
imp 9093 89
imp 9094 1752
imp 9095 89
imp 9096 89
imp 8433 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 191
imp 9023 9106
= 8930 17
imp 9108 89
all 9109
imp 9110 89
= 8291 127
imp 9112 89
all 9113
imp 9114 89
imp 9115 191
= 128 2362
imp 9117 89
all 9118
imp 9119 89
= 1515 3506
imp 8325 1578
imp 9122 89
imp 9123 89
imp 9121 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9120 9138
imp 9139 89
imp 9116 9140
imp 9141 89
imp 9142 1752
imp 9143 89
imp 9144 89
imp 1505 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 191
imp 9111 9154
all 9155
spec 3165 2202 4714
spec 9156 168 9157
spec 9107 5 9158
= 7 252
imp 9160 89
all 9161
imp 9162 89
spec 446 17 4714
subst 9163 0 2202 8923 9164
mp 9017 9159 9165
= 442 8386
imp 9167 89
all 9168
imp 9169 89
+ 51 2202
+ 112 168
= 9171 9172
imp 9170 9173
+ 8386 1
= 9175 51
imp 9176 89
all 9177
imp 9178 89
imp 9179 7661
imp 9180 89
imp 9174 9181
imp 9182 89
imp 8384 9167
imp 8393 191
imp 9185 89
imp 9184 9186
imp 9187 89
= 414 472
imp 9189 89
all 9190
imp 9191 89
imp 9192 191
= 3072 112
imp 9194 89
all 9195
imp 9196 89
= 3228 471
imp 1224 9073
imp 9199 89
imp 9200 89
imp 9198 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9197 9215
imp 9216 89
imp 9193 9217
imp 9218 89
imp 9219 1470
imp 9220 89
imp 9221 89
imp 8433 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9188 9230
imp 8535 9231
imp 8555 2599
imp 9233 89
imp 9234 89
imp 2103 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 8613 2599
imp 9244 89
imp 9245 89
imp 2103 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 8579 9254
imp 9243 9255
all 9256
+ 1046 471
= 442 9258
imp 9259 89
all 9260
imp 9261 89
+ 945 254
= 442 9263
imp 9262 9264
+ 9258 1
= 9266 51
imp 9267 89
all 9268
imp 9269 89
imp 9270 191
imp 9271 89
imp 9265 9272
imp 9273 89
imp 9274 2592
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 2599
imp 9280 89
imp 9281 89
imp 1818 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
= 442 1515
imp 9291 89
all 9292
imp 9293 89
+ 471 17
= 442 9295
imp 9294 9296
+ 1515 1
= 9298 51
imp 9299 89
all 9300
imp 9301 89
imp 9302 191
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 2655
imp 9290 9307
all 9308
all 9309
spec 2660 112 4714
spec 9310 168 9311
spec 9257 5 9312
spec 9232 2202 9313
mp 3306 9314 4714
imp 9167 9188
= 8 8380
= 25 3207
imp 9318 89
all 9319
imp 9320 89
imp 9321 9317
= 8571 17
imp 9323 89
all 9324
imp 9325 89
imp 9326 191
imp 9327 89
imp 9322 9328
imp 9329 89
imp 9317 9330
all 9331
spec 3149 9172 4714
spec 9332 51 9333
spec 9316 2202 9334
= 8385 1
+ 17 112
+ 51 9337
= 1 8386
= 8386 1
+ 51 17
+ 112 9341
= 8756 1
= 8385 442
spec 8362 17 8363
refl 9171
law 9346
subst 9344 2202 9337 9345 9347
+ 127 442
+ 51 128
= 9349 9350
+ 254 8
+ 5 2476
= 9352 9353
all 9354
spec 34 112 4714
spec 9355 51 9356
spec 9351 17 9357
subst 9343 9171 9338 9348 9358
= 8386 128
= 275 1
+ 1 112
= 113 9362
spec 15 17 4714
spec 9363 51 9364
= 1 2791
= 2791 1
+ 17 0
s 9368
= 8369 193
add0 17
law 9371
refl 9369
law 9373
subst 9370 9368 17 9372 9374
addS 17 0
law 9376
subst 9367 9369 168 9375 9377
refl 2905
law 9379
subst 9366 2905 168 9378 9380
subst 9361 2905 9341 9365 9381
refl 9172
law 9383
subst 9360 168 9341 9382 9384
subst 9340 9342 9338 9359 9385
subst 9339 9172 9338 9386 9384
subst 9336 9338 9172 9387 9348
mp 9173 9335 9388
mp 9183 9315 9389
mp 9011 9166 9390
subst 8917 0 3307 8928 9391
mp 3308 4714 9392
intro 9393
mp 7662 8916 9394
intro 9395
dne 9396
intro 9397
intro 9398
gen 9399
gen 9400
gen 9401
gen 9402
mp 3314 7660 9403
intro 9404
imp 542 89
all 9406
spec 1027 5 4714
* 1 0
mul0 1
law 9410
imp 1315 1767
imp 1382 1824
imp 9413 89
imp 9414 89
imp 1358 9415
imp 9416 89
imp 9417 89
imp 1323 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 1321 9432
imp 9433 89
imp 9412 9434
imp 9435 89
imp 3127 2599
imp 9437 89
imp 9438 89
imp 1818 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
= 6717 508
imp 9448 89
all 9449
imp 9450 89
imp 9451 191
= 2384 912
imp 9453 89
all 9454
imp 9455 89
= 2389 1189
= 1056 3717
imp 9458 89
all 9459
imp 9460 89
+ 3722 254
= 17 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 9461 9467
imp 9468 89
imp 9469 89
imp 3715 9470
imp 9471 89
imp 9472 89
imp 386 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 8021
imp 9482 89
imp 9483 89
imp 9457 9484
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
imp 9456 9498
imp 9499 89
imp 9452 9500
imp 9501 89
imp 9502 5116
imp 9503 89
imp 9504 89
imp 1382 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 3127 2598
imp 1818 9514
imp 9513 9515
all 9516
= 6820 912
imp 9518 89
all 9519
imp 9520 89
imp 9521 191
= 3702 945
imp 9523 89
all 9524
imp 9525 89
= 3707 1094
= 1056 3965
imp 9528 89
all 9529
imp 9530 89
+ 3970 254
= 17 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9531 9537
imp 9538 89
imp 9539 89
imp 3962 9540
imp 9541 89
imp 9542 89
imp 386 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 8203
imp 9552 89
imp 9553 89
imp 9527 9554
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
imp 9565 89
all 9566
imp 9567 89
imp 9526 9568
imp 9569 89
imp 9522 9570
imp 9571 89
imp 9572 1470
imp 9573 89
imp 9574 89
imp 1575 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 1468 1600
imp 1259 9584
imp 9583 9585
all 9586
all 9587
= 6965 471
imp 9589 89
all 9590
imp 9591 89
imp 9592 191
= 1040 1046
imp 9594 89
all 9595
imp 9596 89
= 1045 1057
= 1056 6607
imp 9599 89
all 9600
imp 9601 89
+ 6612 254
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 89
imp 6604 9611
imp 9612 89
imp 9613 89
imp 386 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 1447
imp 9623 89
imp 9624 89
imp 9598 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9597 9639
imp 9640 89
imp 9593 9641
imp 9642 89
imp 9643 1470
imp 9644 89
imp 9645 89
imp 1259 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
= 6717 127
imp 9655 89
all 9656
imp 9657 89
imp 9658 191
= 128 912
imp 9660 89
all 9661
imp 9662 89
= 1515 1189
imp 9481 1578
imp 9665 89
imp 9666 89
imp 9664 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9663 9681
imp 9682 89
imp 9659 9683
imp 9684 89
imp 9685 1600
imp 1505 9686
imp 9654 9687
all 9688
all 9689
all 9690
spec 1607 112 4714
spec 9691 17 9692
spec 9588 5 9693
spec 9517 1 9694
spec 1603 0 9695
mp 9447 9696 4714
mp 542 9697 4714
= 1056 5
imp 9699 89
all 9700
imp 9701 89
imp 9702 1767
= 8 254
imp 9704 89
all 9705
imp 9706 89
= 1769 912
imp 1551 1827
imp 9709 89
imp 9710 89
imp 9708 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9707 9725
imp 9726 89
imp 9703 9727
imp 9728 89
imp 9702 9729
spec 1850 112 4714
spec 9730 17 9731
mp 1315 9732 4714
mp 9436 9698 9733
subst 8917 9409 0 9411 9734
mp 1316 4714 9735
intro 9736
gen 9737
mp 9407 9408 9738
intro 9739
dne 9740
intro 9741
intro 9742
gen 9743
gen 9744
gen 9745
mp 3166 9405 9746
intro 9747
imp 2258 89
all 9749
= 25 254
imp 9751 89
all 9752
imp 9753 89
imp 9754 683
= 2476 17
imp 9756 89
all 9757
imp 9758 89
imp 9759 191
imp 9760 89
imp 9755 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
spec 243 17 4714
spec 9766 5 9767
imp 1514 1318
= 2476 127
imp 9770 89
all 9771
imp 9772 89
imp 9773 191
imp 9774 89
imp 9769 9775
imp 9776 89
= 25 18
= 13 42
= 5 17
imp 9779 9780
spec 46 1 4714
spec 45 5 9782
spec 9781 17 9783
= 135 1
= 1 2202
refl 18
law 9787
subst 9786 18 112 4714 9788
mp 2254 4714 4714
intro 9790
intro 9791
mp 2257 4714 9792
intro 9793
dne 9794
spec 1319 5 4714
mp 2248 9796 4714
intro 9797
mp 1321 9795 9798
subst 9785 112 18 9789 9799
mp 9778 9784 9800
subst 9777 1 5 9801 4714
mp 2253 4714 9802
intro 9803
gen 9804
mp 9750 9768 9805
intro 9806
dne 9807
intro 9808
gen 9809
gen 9810
gen 9811
mp 3150 9748 9812
intro 9813
imp 1156 89
all 9815
spec 1027 17 4714
* 2788 5
= 17 9818
imp 3127 89
all 9820
= 1033 17
imp 9822 89
all 9823
imp 9824 89
imp 9825 191
= 25 508
imp 9827 89
all 9828
imp 9829 89
= 1187 1046
imp 1085 1285
imp 9832 89
imp 9833 89
imp 9831 9834
imp 9835 89
imp 9836 89
all 9837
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
imp 9830 9848
imp 9849 89
imp 9826 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
spec 2196 127 4714
spec 9855 112 9856
* 2951 17
= 112 9858
+ 2921 1
= 9860 2802
imp 9861 89
all 9862
imp 9863 89
imp 9864 191
= 7836 2804
imp 9866 89
all 9867
imp 9868 89
= 7841 2814
= 1056 7948
imp 9871 89
all 9872
imp 9873 89
+ 7953 254
= 17 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9874 9880
imp 9881 89
imp 9882 89
imp 7945 9883
imp 9884 89
imp 9885 89
imp 386 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 7893
imp 9895 89
imp 9896 89
imp 9870 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9869 9911
imp 9912 89
imp 9865 9913
imp 9914 89
imp 9915 89
all 9916
+ 7801 1
= 9918 17
imp 9919 89
all 9920
imp 9921 89
imp 9922 191
= 25 2962
imp 9924 89
all 9925
imp 9926 89
= 1187 2843
= 1056 8130
imp 9929 89
all 9930
imp 9931 89
+ 8135 254
= 17 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9932 9938
imp 9939 89
imp 9940 89
imp 8127 9941
imp 9942 89
imp 9943 89
imp 386 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 1285
imp 9953 89
imp 9954 89
imp 9928 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9927 9969
imp 9970 89
imp 9923 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
spec 2196 2951 4714
spec 9976 2788 9977
* 2802 112
= 127 9979
= 254 1
* 255 17
* 9982 1
* 472 112
* 9984 5
= 9985 1
* 1 255
* 17 9987
* 5 472
* 112 9989
= 9990 1
* 5 2802
* 17 9992
* 2804 127
= 1 9994
* 2804 1
* 17 2804
* 112 9997
= 9996 9998
imp 1037 1316
imp 1085 2570
imp 10001 89
imp 10002 89
imp 1047 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 1044 10017
imp 10018 89
imp 10000 10019
imp 10020 89
imp 9572 5116
imp 10022 89
imp 10023 89
imp 1575 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
= 6965 945
imp 10033 89
all 10034
imp 10035 89
imp 10036 191
= 3949 1046
imp 10038 89
all 10039
imp 10040 89
= 3954 1057
imp 3990 1282
imp 10043 89
imp 10044 89
imp 9622 10045
imp 10046 89
imp 10047 89
imp 10042 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10041 10062
imp 10063 89
imp 10037 10064
imp 10065 89
imp 10066 6894
imp 10067 89
imp 10068 89
imp 2506 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
= 3072 1199
imp 10078 89
all 10079
imp 10080 89
+ 1204 471
= 17 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10081 10087
imp 10088 89
imp 10089 89
imp 1196 10090
imp 10091 89
imp 10092 89
imp 386 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
= 127 615
imp 9502 10102
imp 10101 10103
imp 10077 10104
+ 1524 1
= 10106 1046
imp 10107 89
all 10108
imp 10109 89
imp 10110 191
= 6591 1189
imp 10112 89
all 10113
imp 10114 89
= 6596 1086
= 169 4279
imp 10117 89
all 10118
imp 10119 89
imp 10120 410
all 10121
all 10122
* 6827 5
s 10124
= 1056 10125
imp 10126 89
all 10127
imp 10128 89
* 1 10125
+ 10130 254
= 17 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10129 10136
imp 10137 89
imp 10138 89
imp 10123 10139
imp 10140 89
imp 10141 89
imp 386 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 6632 1282
imp 10151 89
imp 10152 89
imp 10150 10153
imp 10154 89
imp 10155 89
imp 10116 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10115 10170
imp 10171 89
imp 10111 10172
imp 10173 89
= 508 59
imp 10175 89
imp 10174 10176
imp 10177 89
imp 10178 89
imp 1122 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 9572 5115
imp 1575 10188
imp 10187 10189
all 10190
+ 1095 1
= 10192 1189
imp 10193 89
all 10194
imp 10195 89
imp 10196 191
+ 1189 1
= 10198 1094
imp 10199 89
all 10200
imp 10201 89
+ 1086 112
= 10203 1048
= 169 4523
imp 10205 89
all 10206
imp 10207 89
imp 10208 410
all 10209
all 10210
* 6972 5
s 10212
= 1056 10213
imp 10214 89
all 10215
imp 10216 89
* 1 10213
+ 10218 254
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10217 10224
imp 10225 89
imp 10226 89
imp 10211 10227
imp 10228 89
imp 10229 89
imp 386 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
= 253 10125
imp 10239 89
all 10240
imp 10241 89
+ 10130 127
= 17 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
imp 10250 89
imp 10123 10251
imp 10252 89
imp 10253 89
imp 386 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 1282
imp 10263 89
imp 10264 89
imp 10238 10265
imp 10266 89
imp 10267 89
imp 10204 10268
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
imp 10202 10282
imp 10283 89
imp 10197 10284
imp 10285 89
imp 10286 1470
imp 10287 89
imp 10288 89
imp 2414 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10066 1600
imp 2506 10298
imp 10297 10299
all 10300
all 10301
+ 1058 1
= 10303 471
imp 10304 89
all 10305
imp 10306 89
imp 10307 191
= 1040 1057
imp 10309 89
all 10310
imp 10311 89
= 1045 3417
v n21
= 169 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 410
all 10319
all 10320
s 4279
* 10322 5
s 10323
= 1056 10324
imp 10325 89
all 10326
imp 10327 89
* 1 10324
+ 10329 254
= 17 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10328 10335
imp 10336 89
imp 10337 89
imp 10321 10338
imp 10339 89
imp 10340 89
imp 386 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 1447
imp 10350 89
imp 10351 89
imp 10313 10352
imp 10353 89
imp 10354 89
all 10355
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
imp 10312 10366
imp 10367 89
imp 10308 10368
imp 10369 89
imp 10370 1470
imp 10371 89
imp 10372 89
imp 1259 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
= 10106 127
imp 10382 89
all 10383
imp 10384 89
imp 10385 191
= 128 1189
imp 10387 89
all 10388
imp 10389 89
= 1515 1086
imp 10150 1578
imp 10392 89
imp 10393 89
imp 10391 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10390 10408
imp 10409 89
imp 10386 10410
imp 10411 89
imp 10412 1600
imp 1505 10413
imp 10381 10414
all 10415
all 10416
all 10417
spec 1607 471 4714
spec 10418 254 10419
spec 10302 112 10420
spec 10191 17 10421
spec 10105 5 10422
mp 10032 10423 4714
mp 1794 10424 4714
mp 10021 10425 4714
subst 6694 112 69 10426 7145
* 2804 671
= 10428 1
* 5 7165
+ 7696 10430
= 1 9998
= 9998 1
+ 5 7265
* 17 10434
+ 17 7267
* 112 10436
= 10437 1
* 17 7265
+ 69 10439
* 112 7267
+ 671 10441
= 10442 1
+ 7696 10439
* 17 112
+ 10445 10441
+ 10445 1
= 10446 10447
= 10441 1
* 7696 471
* 10445 1
* 17 615
= 10451 10452
spec 7217 17 7218
spec 10453 471 10454
* 69 471
* 671 508
= 10457 7258
* 1 112
= 615 10459
spec 66 17 4714
spec 10460 5 10461
refl 10456
law 10463
subst 10458 69 7696 10462 10464
= 1 10457
* 671 1
* 112 70
= 10467 10468
* 4173 1
* 127 59
= 10470 10471
all 10472
spec 86 17 4714
spec 10473 5 10474
spec 10469 471 10475
subst 10466 10456 10439 10476 10464
subst 10449 10456 10450 10465 10477
subst 10449 10450 10430 10455 10478
refl 10444
law 10480
subst 10448 10439 10430 10479 10481
+ 1 10441
= 10442 10483
refl 10440
law 10485
subst 10484 69 7696 10462 10486
subst 10443 10444 10431 10482 10487
* 112 25
+ 671 615
= 10489 10490
* 127 8
* 127 1
+ 4173 10493
= 10492 10494
all 10495
spec 74 17 4714
spec 10496 5 10497
spec 10491 7265 10498
subst 10438 10440 10431 10488 10499
= 9998 615
= 9997 1
* 5 6387
+ 51 508
* 17 10504
= 10505 1
* 5 51
+ 10507 7265
* 17 51
+ 10509 7267
+ 1 7267
= 10510 10511
spec 53 5 4714
refl 10508
law 10514
subst 10512 10507 5 10513 10515
* 17 442
+ 10509 70
= 10517 10518
* 112 8
+ 148 615
= 10520 10521
all 10522
spec 74 5 4714
spec 10523 51 10524
spec 10519 471 10525
subst 10506 10508 10434 10516 10526
= 9997 70
refl 9992
law 10529
subst 10528 2802 6387 6405 10530
subst 10502 10503 10434 10527 10531
refl 9993
law 10533
subst 10501 9992 10434 10532 10534
subst 10433 10435 10431 10500 10535
subst 10432 9993 10431 10536 10534
* 6387 7696
* 10504 10445
= 10539 1
* 51 7696
* 471 7696
+ 10541 10542
* 51 10445
* 508 10445
+ 10544 10545
= 10546 1
+ 7696 10542
+ 10445 10545
= 10549 10447
= 10545 1
* 5 5551
* 508 112
* 17 10553
= 10554 70
spec 7259 17 7260
refl 10552
law 10557
subst 10555 5551 7165 10556 10558
* 7265 17
spec 7270 17 7271
* 7273 17
* 7275 112
= 10563 10459
refl 10562
law 10565
subst 10564 7273 7265 7278 10566
= 1 10563
spec 7285 17 7292
subst 10568 10562 10542 10569 10566
subst 10551 10562 10560 10567 10570
subst 10551 10560 10552 10561 10571
subst 10551 10552 10430 10559 10572
refl 10548
law 10574
subst 10550 10542 10430 10573 10575
+ 1 10545
= 10546 10577
spec 56 7696 4714
refl 10543
law 10580
subst 10578 10541 7696 10579 10581
subst 10547 10548 10431 10576 10582
* 10504 1
+ 55 7257
= 10584 10585
spec 7707 471 7708
spec 10586 7696 10587
subst 10540 10543 10431 10583 10588
* 6387 69
* 10504 671
= 10591 10584
refl 10590
law 10593
subst 10592 69 7696 10462 10594
* 1 671
= 10428 10596
* 2802 69
refl 10598
law 10599
subst 10597 2802 6387 6405 10600
subst 10429 10590 10538 10595 10601
subst 10429 10538 10431 10589 10602
subst 10429 10431 9993 10537 10603
subst 9999 69 112 10427 10604
refl 9979
law 10606
subst 9995 9979 9993 10605 10607
= 9990 615
= 9989 1
* 1 2951
= 9992 1
* 2802 5
* 2804 17
= 10614 1
= 1 9997
subst 10616 9992 10434 10532 10530
* 6387 5
* 10504 17
= 10619 1
+ 372 7273
+ 7695 7275
= 10622 1
+ 5 7273
+ 17 7275
= 10625 25
refl 10624
law 10627
subst 10626 7273 7265 7278 10628
+ 1 7275
= 10622 10630
refl 10621
law 10632
subst 10631 372 5 7700 10633
subst 10623 10624 10434 10629 10634
spec 10586 5 10587
subst 10620 10621 10434 10635 10636
= 10614 7587
refl 10613
law 10639
subst 10638 2802 6387 6405 10640
subst 10615 10618 10434 10637 10641
subst 10615 10434 9992 10617 10642
= 1 10614
imp 9451 2283
imp 2414 2291
imp 10646 89
imp 10647 89
imp 9481 10648
imp 10649 89
imp 10650 89
imp 9457 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 9456 10665
imp 10666 89
imp 10645 10667
imp 10668 89
= 9918 2804
imp 10670 89
all 10671
imp 10672 89
imp 10673 191
= 7931 2962
imp 10675 89
all 10676
imp 10677 89
= 7936 2843
imp 9952 7976
imp 10680 89
imp 10681 89
imp 10679 10682
imp 10683 89
imp 10684 89
all 10685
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
imp 10678 10696
imp 10697 89
imp 10674 10698
imp 10699 89
* 1 2802
= 10614 10701
imp 10700 10702
imp 10669 10703
imp 9521 1316
imp 9551 3745
imp 10706 89
imp 10707 89
imp 9527 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 9526 10722
imp 10723 89
imp 10705 10724
imp 10725 89
+ 2852 1
= 10727 2962
imp 10728 89
all 10729
imp 10730 89
imp 10731 191
= 8089 2851
imp 10733 89
all 10734
imp 10735 89
= 8094 2806
+ 3847 51
= 169 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 410
all 10743
all 10744
s 7938
* 10746 5
s 10747
= 1056 10748
imp 10749 89
all 10750
imp 10751 89
* 1 10748
+ 10753 254
= 17 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10752 10759
imp 10760 89
imp 10761 89
imp 10745 10762
imp 10763 89
imp 10764 89
imp 386 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 8158
imp 10774 89
imp 10775 89
imp 10737 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10736 10790
imp 10791 89
imp 10732 10792
imp 10793 89
* 2962 5
* 1 2804
= 10795 10796
imp 10794 10797
imp 10726 10798
all 10799
= 6965 112
imp 10801 89
all 10802
imp 10803 89
imp 10804 1316
= 113 1046
imp 10806 89
all 10807
imp 10808 89
= 1322 1057
imp 9622 1391
imp 10811 89
imp 10812 89
imp 10810 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10809 10827
imp 10828 89
imp 10805 10829
imp 10830 89
+ 2815 1
= 10832 2791
imp 10833 89
all 10834
imp 10835 89
imp 10836 191
= 2797 2814
imp 10838 89
all 10839
imp 10840 89
= 2803 3001
+ 4095 51
= 169 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 410
all 10848
all 10849
s 8120
* 10851 5
s 10852
= 1056 10853
imp 10854 89
all 10855
imp 10856 89
* 1 10853
+ 10858 254
= 17 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10857 10864
imp 10865 89
imp 10866 89
imp 10850 10867
imp 10868 89
imp 10869 89
imp 386 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 2882
imp 10879 89
imp 10880 89
imp 10842 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10841 10895
imp 10896 89
imp 10837 10897
imp 10898 89
* 2851 5
= 10900 2906
imp 10899 10901
imp 10831 10902
all 10903
all 10904
spec 2912 471 4714
spec 10905 254 10906
spec 10800 5 10907
spec 10704 1 10908
mp 10021 10909 4714
mp 9915 10910 4714
subst 10644 10613 10611 10911 10640
subst 10612 10613 9992 10643 10912
+ 1 7333
= 1 9992
* 1 6449
= 10503 1
+ 52 7333
+ 1 7265
= 10508 10919
spec 53 1 4714
refl 10918
law 10922
subst 10920 52 1 10921 10923
* 5 442
+ 10507 59
= 10925 10926
spec 74 1 4714
spec 73 51 10928
spec 10927 254 10929
subst 10917 10918 10914 10924 10930
= 9992 59
+ 1 471
= 1040 10933
spec 15 254 4714
spec 10934 51 10935
refl 10611
law 10937
subst 10932 2951 6449 10936 10938
subst 10612 10916 10914 10931 10939
subst 10915 10611 10914 10940 10938
= 9989 59
= 472 1
= 1 2802
= 2802 1
s 4995
= 10946 193
add0 254
law 10948
refl 6478
law 10950
subst 10947 2662 254 10949 10951
addS 254 0
law 10953
subst 10945 6478 255 10952 10954
refl 2951
law 10956
subst 10944 2951 255 10955 10957
subst 10943 2951 6449 10936 10958
refl 9987
law 10960
subst 10942 255 6449 10959 10961
subst 10610 10916 10914 10931 10962
subst 10610 10914 10611 10941 10963
subst 10610 10611 9992 10913 10964
refl 9988
law 10966
subst 10609 9987 9992 10965 10967
subst 9991 9993 9979 10608 10968
* 1 7322
+ 7587 10970
= 1 9990
* 17 10914
* 112 10434
= 10974 1
* 17 7333
+ 70 10976
* 112 7265
+ 148 10978
= 10979 1
+ 7587 10976
* 5 112
+ 10982 10978
+ 10982 1
= 10983 10984
= 10978 1
* 7587 254
* 10982 1
* 5 615
= 10988 10989
spec 86 1 4714
spec 85 17 10991
spec 10990 254 10992
* 70 254
* 148 471
= 10995 7224
spec 10460 1 10461
refl 10994
law 10998
subst 10996 70 7587 10997 10999
= 1 10995
spec 10473 1 10474
spec 7216 254 11002
subst 11001 10994 10976 11003 10999
subst 10986 10994 10987 11000 11004
subst 10986 10987 10970 10993 11005
refl 10981
law 11007
subst 10985 10976 10970 11006 11008
+ 1 10978
= 10979 11010
refl 10977
law 11012
subst 11011 70 7587 10997 11013
subst 10980 10981 10971 11009 11014
spec 10496 1 10497
spec 10522 7333 11016
subst 10975 10977 10971 11015 11017
subst 10609 9987 10914 10963 10967
subst 9991 10973 10971 11018 11019
subst 10972 9988 10971 11020 10967
+ 17 7322
* 11022 1
* 112 471
+ 112 11024
* 11025 5
= 11026 1
+ 70 7323
* 11024 5
+ 148 11029
= 11030 1
+ 7587 7323
+ 10982 11029
= 11033 10984
= 11029 1
* 112 7273
= 11036 615
spec 7372 1 7373
refl 7325
law 11039
subst 11037 7324 7333 11038 11040
* 11024 1
* 112 6690
= 11042 11043
spec 10473 254 10474
spec 11044 1 11045
subst 11035 7325 10976 11041 11046
subst 11035 10976 10970 11006 11047
refl 11032
law 11049
subst 11034 7323 10970 11048 11050
+ 1 11029
= 11030 11052
refl 11028
law 11054
subst 11053 70 7587 10997 11055
subst 11031 11032 10971 11051 11056
* 11025 1
+ 615 11042
= 11058 11059
+ 127 5
* 11061 1
+ 10493 59
= 11062 11063
all 11064
spec 80 17 4714
spec 11065 7322 11066
spec 11060 1 11067
subst 11027 11028 10971 11057 11068
= 9985 64
= 9984 1
* 6449 17
* 6387 112
= 11073 1
+ 7695 7330
* 51 112
* 471 112
+ 11076 11077
= 11078 1
+ 17 7330
+ 112 11077
= 11081 113
spec 7372 17 7373
refl 11080
law 11084
subst 11082 7330 7322 11083 11085
+ 1 11077
= 11078 11087
spec 56 17 4714
refl 11075
law 11090
subst 11088 7695 17 11089 11091
subst 11079 11080 11022 11086 11092
* 6387 1
+ 55 6690
= 11094 11095
spec 7707 254 7708
spec 11096 17 11097
subst 11074 11075 11022 11093 11098
= 9984 10459
refl 9982
law 11101
subst 11100 255 6449 10959 11102
subst 11071 11072 11022 11099 11103
refl 9983
law 11105
subst 11070 9982 11022 11104 11106
subst 9986 11023 10971 11069 11107
subst 9986 10971 9988 11021 11108
subst 9986 9988 9979 10969 11109
* 1232 254
s 11111
+ 11112 1
= 11113 7803
imp 11114 89
all 11115
imp 11116 89
+ 7808 11111
= 17 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 11117 11123
imp 11124 89
imp 11125 89
imp 7800 11126
imp 11127 89
imp 11128 89
imp 386 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 10794 6894
imp 11138 89
imp 11139 89
imp 8081 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
= 10832 2851
imp 11149 89
all 11150
imp 11151 89
imp 11152 191
+ 2851 1
= 11154 2814
imp 11155 89
all 11156
imp 11157 89
+ 2806 112
= 11159 3001
= 253 10748
imp 11161 89
all 11162
imp 11163 89
+ 10753 127
= 17 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11164 11170
imp 11171 89
imp 11172 89
imp 10745 11173
imp 11174 89
imp 11175 89
imp 386 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 1282
imp 11185 89
imp 11186 89
imp 10878 11187
imp 11188 89
imp 11189 89
imp 11160 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11158 11204
imp 11205 89
imp 11153 11206
imp 11207 89
imp 11208 10176
imp 11209 89
imp 11210 89
imp 3036 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
* 1197 471
s 11220
+ 11221 1
= 11222 2854
imp 11223 89
all 11224
imp 11225 89
+ 2859 11220
= 17 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11226 11232
imp 11233 89
imp 11234 89
imp 2850 11235
imp 11236 89
imp 11237 89
imp 386 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
* 9984 1
= 254 11247
imp 10700 11248
imp 11246 11249
imp 11219 11250
+ 3009 1
= 11252 2814
imp 11253 89
all 11254
imp 11255 89
imp 11256 191
+ 2814 1
= 11258 2843
imp 11259 89
all 11260
imp 11261 89
+ 3001 112
= 11263 2965
+ 4279 51
= 169 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 410
all 11270
all 11271
s 10738
* 11273 5
s 11274
= 1056 11275
imp 11276 89
all 11277
imp 11278 89
* 1 11275
+ 11280 254
= 17 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11279 11286
imp 11287 89
imp 11288 89
imp 11272 11289
imp 11290 89
imp 11291 89
imp 386 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
= 253 10853
imp 11301 89
all 11302
imp 11303 89
+ 10858 127
= 17 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
imp 11312 89
imp 10850 11313
imp 11314 89
imp 11315 89
imp 386 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 1282
imp 11325 89
imp 11326 89
imp 11300 11327
imp 11328 89
imp 11329 89
imp 11264 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11262 11344
imp 11345 89
imp 11257 11346
imp 11347 89
= 912 59
imp 11349 89
imp 11348 11350
imp 11351 89
imp 11352 89
imp 7890 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 10794 6893
imp 8081 11362
imp 11361 11363
all 11364
+ 2973 1
= 11366 2843
imp 11367 89
all 11368
imp 11369 89
imp 11370 191
+ 2843 1
= 11372 2806
imp 11373 89
all 11374
imp 11375 89
+ 2965 112
= 11377 7938
+ 4523 51
= 169 11379
imp 11380 89
all 11381
imp 11382 89
imp 11383 410
all 11384
all 11385
s 10843
* 11387 5
s 11388
= 1056 11389
imp 11390 89
all 11391
imp 11392 89
* 1 11389
+ 11394 254
= 17 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11393 11400
imp 11401 89
imp 11402 89
imp 11386 11403
imp 11404 89
imp 11405 89
imp 386 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
= 253 11275
imp 11415 89
all 11416
imp 11417 89
+ 11280 127
= 17 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11418 11424
imp 11425 89
imp 11426 89
imp 11272 11427
imp 11428 89
imp 11429 89
imp 386 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 1282
imp 11439 89
imp 11440 89
imp 11414 11441
imp 11442 89
imp 11443 89
imp 11378 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11376 11458
imp 11459 89
imp 11371 11460
imp 11461 89
imp 11462 1470
imp 11463 89
imp 11464 89
imp 7973 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11208 1600
imp 3036 11474
imp 11473 11475
all 11476
all 11477
+ 7946 1
= 11479 471
imp 11480 89
all 11481
imp 11482 89
imp 11483 191
= 1040 3001
imp 11485 89
all 11486
imp 11487 89
= 1045 8120
+ 10314 51
= 169 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 410
all 11495
all 11496
s 11265
* 11498 5
s 11499
= 1056 11500
imp 11501 89
all 11502
imp 11503 89
* 1 11500
+ 11505 254
= 17 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11504 11511
imp 11512 89
imp 11513 89
imp 11497 11514
imp 11515 89
imp 11516 89
imp 386 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 1447
imp 11526 89
imp 11527 89
imp 11489 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11488 11542
imp 11543 89
imp 11484 11544
imp 11545 89
imp 11546 1470
imp 11547 89
imp 11548 89
imp 1259 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
= 11252 127
imp 11558 89
all 11559
imp 11560 89
imp 11561 191
= 128 2843
imp 11563 89
all 11564
imp 11565 89
= 1515 2965
imp 11300 1578
imp 11568 89
imp 11569 89
imp 11567 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11566 11584
imp 11585 89
imp 11562 11586
imp 11587 89
imp 11588 1600
imp 1505 11589
imp 11557 11590
all 11591
all 11592
all 11593
spec 1607 2802 4714
spec 11594 2951 11595
spec 11478 127 11596
spec 11365 9982 11597
spec 11251 1 11598
mp 11148 11599 4714
imp 810 410
all 11601
all 11602
s 2779
= 11222 11604
imp 11605 89
all 11606
imp 11607 89
* 1 11604
+ 11609 11220
= 17 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11608 11615
imp 11616 89
imp 11617 89
imp 11603 11618
imp 11619 89
imp 11620 89
imp 386 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
subst 10944 2951 6449 10936 10957
subst 10943 6449 2951 11630 10959
= 414 1199
imp 11632 89
all 11633
imp 11634 89
+ 1204 112
= 17 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
imp 11643 89
imp 1196 11644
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
* 1197 112
s 11656
+ 11657 1
= 11658 2078
imp 11659 89
all 11660
imp 11661 89
+ 2083 11656
= 17 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
imp 11670 89
imp 2075 11671
imp 11672 89
imp 11673 89
imp 386 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11655 11682
spec 1023 254 4714
spec 11683 17 11684
mp 1794 11685 4714
subst 11629 255 2951 11631 11686
mp 11137 11600 11687
mp 9915 11688 4714
subst 9981 9983 9979 11110 11689
mp 9980 4714 11690
intro 11691
gen 11692
mp 9917 9978 11693
intro 11694
dne 11695
mp 9859 4714 11696
intro 11697
gen 11698
mp 9821 9857 11699
intro 11700
dne 11701
mp 9819 4714 11702
intro 11703
gen 11704
mp 9816 9817 11705
intro 11706
dne 11707
intro 11708
intro 11709
gen 11710
gen 11711
gen 11712
gen 11713
mp 3146 9814 11714
intro 11715
* 2788 17
= 11717 1
* 252 17
= 11719 1
* 5 275
= 11721 1
+ 1 7587
* 5 2791
= 1 11724
= 11724 1
* 1 9341
* 5 8359
= 11728 1
+ 52 7587
+ 10507 10982
+ 1 10982
= 11731 11732
refl 11730
law 11734
subst 11733 52 1 10921 11735
spec 10927 17 10929
subst 11729 11730 11723 11736 11737
= 11724 59
refl 2906
law 11740
subst 11739 2905 9341 9365 11741
subst 11726 11727 11723 11738 11742
subst 11725 2906 11723 11743 11741
= 11721 59
refl 2780
law 11746
subst 11745 168 9341 9382 11747
subst 11722 11727 11723 11738 11748
subst 11722 11723 2906 11744 11749
imp 1509 2283
imp 1551 2294
imp 11752 89
imp 11753 89
imp 1516 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 1514 11768
imp 11769 89
imp 11751 11770
imp 11771 89
imp 1954 191
imp 1991 1927
imp 11774 89
imp 11775 89
imp 1956 11776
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
imp 259 11790
imp 11791 89
imp 11773 11792
imp 11793 89
* 1 275
= 11719 11795
imp 11794 11796
imp 11772 11797
imp 3076 1316
imp 3106 2509
imp 11800 89
imp 11801 89
imp 3082 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 3081 11816
imp 11817 89
imp 11799 11818
imp 11819 89
s 472
+ 11821 1
= 11822 255
imp 11823 89
all 11824
imp 11825 89
imp 11826 191
= 1056 472
imp 11828 89
all 11829
imp 11830 89
= 8940 1197
= 1056 3240
imp 11833 89
all 11834
imp 11835 89
+ 3245 254
= 17 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11836 11842
imp 11843 89
imp 11844 89
imp 3237 11845
imp 11846 89
imp 11847 89
imp 386 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 8979
imp 11857 89
imp 11858 89
imp 11832 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11831 11873
imp 11874 89
imp 11827 11875
imp 11876 89
* 1 252
= 516 11878
imp 11877 11879
imp 11820 11880
all 11881
imp 8588 1316
= 113 508
imp 11884 89
all 11885
imp 11886 89
= 1322 1046
imp 1085 1391
imp 11889 89
imp 11890 89
imp 11888 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11887 11905
imp 11906 89
imp 11883 11907
imp 11908 89
+ 3174 1
= 11910 275
imp 11911 89
all 11912
imp 11913 89
imp 11914 191
= 2067 1331
= 1056 8469
imp 11917 89
all 11918
imp 11919 89
+ 8474 254
= 17 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11920 11926
imp 11927 89
imp 11928 89
imp 8466 11929
imp 11930 89
imp 11931 89
imp 386 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11940 2106
imp 11941 89
imp 11942 89
imp 11916 11943
imp 11944 89
imp 11945 89
all 11946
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
imp 8583 11957
imp 11958 89
imp 11915 11959
imp 11960 89
= 1130 2780
imp 11961 11962
imp 11909 11963
all 11964
all 11965
spec 2786 112 4714
spec 11966 17 11967
spec 11882 5 11968
spec 11798 1 11969
mp 1412 11970 4714
= 1950 5
imp 11972 89
all 11973
imp 11974 89
imp 11975 1316
= 8 255
imp 11977 89
all 11978
imp 11979 89
= 1769 1232
imp 1818 1388
imp 11982 89
imp 11983 89
imp 1991 11984
imp 11985 89
imp 11986 89
imp 11981 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 11980 12001
imp 12002 89
imp 11976 12003
imp 12004 89
= 1 275
refl 168
law 12007
subst 12006 168 9341 9382 12008
subst 9367 9341 168 12009 9365
= 7 2788
imp 12011 89
all 12012
imp 12013 89
imp 12014 1316
+ 2788 1
= 12016 5
imp 12017 89
all 12018
imp 12019 89
+ 2804 112
= 12021 127
imp 8081 1388
imp 12023 89
imp 12024 89
imp 1662 12025
imp 12026 89
imp 12027 89
imp 12022 12028
imp 12029 89
imp 12030 89
all 12031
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
imp 12020 12042
imp 12043 89
imp 12015 12044
imp 12045 89
= 1 252
refl 275
law 12048
subst 12047 275 8359 8378 12049
subst 8368 8359 275 12050 8364
subst 12046 2791 275 12051 4714
subst 12005 2905 168 12010 12052
mp 2778 11971 12053
subst 11720 2780 2906 11750 12054
+ 5 10982
= 1 11719
* 8359 5
* 6447 17
= 12059 1
+ 372 148
+ 7695 146
= 12062 1
+ 5 148
+ 17 146
= 12065 25
* 1 127
= 10493 12067
spec 66 112 4714
spec 12068 5 12069
refl 12064
law 12071
subst 12066 148 10982 12070 12072
+ 1 146
= 12062 12074
refl 12061
law 12076
subst 12075 372 5 7700 12077
subst 12063 12064 12056 12073 12078
* 6447 1
+ 55 10493
= 12080 12081
spec 7707 112 7708
spec 12082 5 12083
subst 12060 12061 12056 12079 12084
= 11719 7587
refl 2779
law 12087
subst 12086 275 8359 8378 12088
subst 11720 12058 12056 12085 12089
subst 12057 2779 12056 12090 12088
= 11717 7587
refl 2904
law 12093
subst 12092 2791 8359 8364 12094
subst 11718 12058 12056 12085 12095
subst 11718 12056 2779 12091 12096
subst 11718 2779 2906 12055 12097
intro 12098
intro 12099
gen 12100
gen 12101
gen 12102
gen 12103
mp 2913 11716 12104
intro 12105
imp 1315 89
imp 9702 89
imp 12108 9707
spec 585 112 4714
spec 12109 17 12110
mp 12107 12111 4714
= 11719 11721
= 414 1234
imp 12114 89
all 12115
imp 12116 89
+ 1239 112
= 17 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12117 12123
imp 12124 89
imp 12125 89
imp 1231 12126
imp 12127 89
imp 12128 89
imp 386 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
spec 1027 127 4714
* 255 112
* 17 252
= 12141 12142
* 472 127
* 112 255
= 12144 12145
* 1032 254
* 127 472
= 12147 12148
= 69 193
imp 12150 89
all 12151
= 59 0
imp 12153 89
spec 198 59 4714
= 0 59
= 0 1
imp 12157 89
imp 606 12158
spec 189 0 4714
spec 12159 59 12160
= 442 148
imp 12162 89
all 12163
imp 12164 89
imp 606 12165
imp 792 12166
spec 613 5 4714
spec 12167 1 12168
= 414 1333
imp 12170 89
all 12171
imp 12172 89
+ 1338 112
= 17 12174
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 12173 12179
imp 12180 89
imp 12181 89
imp 1330 12182
imp 12183 89
imp 12184 89
imp 386 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 606
spec 1030 471 4714
spec 12194 5 12195
mp 1382 12196 4714
mp 602 12169 12197
= 414 1637
imp 12199 89
all 12200
imp 12201 89
+ 1642 112
= 17 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12202 12208
imp 12209 89
imp 12210 89
imp 1635 12211
imp 12212 89
imp 12213 89
imp 386 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 606
spec 1030 112 4714
spec 12223 1 12224
mp 1156 12225 4714
mp 606 12198 12226
mp 610 12161 12227
= 1 69
refl 59
law 12230
subst 12229 59 0 4714 12231
mp 12156 12228 12232
intro 12233
mp 12154 12155 12234
* 1232 471
* 254 1032
= 12236 12237
* 12236 193
* 12237 193
= 12239 12240
* 1197 508
* 12242 193
* 471 1232
* 12244 193
= 12243 12245
= 12242 12244
imp 12246 12247
* 1331 912
* 12249 193
= 12250 221
= 12249 5
imp 12251 12252
all 12253
spec 229 12236 4714
spec 12254 12237 12255
spec 12248 1 12256
* 12242 1
* 12244 1
= 12258 12259
* 12242 671
= 12261 1
* 1232 10456
* 12237 69
* 1197 10457
= 12265 1
* 1232 112
* 1197 127
= 12268 1
* 1032 17
* 12270 5
* 12271 254
* 12267 17
* 12273 471
= 12274 1
* 5 7322
* 17 7154
* 5 12277
+ 12276 12278
* 12244 671
= 1 12280
= 12280 1
+ 254 7154
* 12283 7696
* 471 912
+ 471 12285
* 12286 10445
= 12287 1
* 254 7696
* 7154 7696
+ 12289 12290
* 471 10445
* 12285 10445
+ 12292 12293
= 12294 1
+ 12276 12290
* 17 11024
+ 12297 12293
+ 12297 1
= 12298 12299
= 12293 1
* 5 7267
* 254 12302
* 112 912
* 17 12304
* 471 12305
= 12306 1
* 254 7267
* 5 12308
* 471 12304
* 17 12310
= 12311 70
= 12310 1
* 7322 508
spec 11044 508 11045
* 7330 508
* 11077 912
= 12317 7201
refl 12316
law 12319
subst 12318 7330 7322 11083 12320
= 1 12317
* 11077 1
* 471 615
= 12323 12324
spec 7464 17 7465
spec 12325 508 12326
subst 12322 12316 12308 12327 12320
subst 12313 12316 12314 12321 12328
subst 12313 12314 12277 12315 12329
refl 12309
law 12331
subst 12312 12308 12277 12330 12332
* 7161 7267
spec 7448 7267 7449
* 4358 7267
* 5551 12304
* 1 12304
= 12337 12338
refl 12336
law 12340
subst 12339 4358 7161 7374 12341
= 1 12337
spec 7460 7267 7466
subst 12343 12336 12303 12344 12341
subst 12307 12336 12334 12342 12345
subst 12307 12334 12309 12335 12346
subst 12307 12309 12278 12333 12347
* 508 7696
* 254 12349
* 912 10445
* 471 12351
= 12352 6690
= 12351 1
* 5 7275
* 912 112
* 17 12356
= 12357 70
spec 7202 17 7203
refl 12355
law 12360
subst 12358 7275 7267 12359 12361
* 7208 17
spec 7213 17 7219
* 6674 17
* 7222 112
= 12366 10459
refl 12365
law 12368
subst 12367 6674 7208 7226 12369
= 1 12366
spec 7233 17 7240
subst 12371 12365 12349 12372 12369
subst 12354 12365 12363 12370 12373
subst 12354 12363 12355 12364 12374
subst 12354 12355 12302 12362 12375
refl 12350
law 12377
subst 12353 12349 12302 12376 12378
* 12285 1
* 471 7200
= 12380 12381
spec 7464 508 7465
spec 12382 7696 12383
subst 12301 12350 12303 12379 12384
subst 12301 12303 12278 12348 12385
refl 12296
law 12387
subst 12300 12290 12278 12386 12388
+ 1 12293
= 12294 12390
= 12292 1
* 5 7330
* 17 11077
= 12394 70
refl 12393
law 12396
subst 12395 7330 7322 11083 12397
* 7161 17
spec 7448 17 7449
* 4358 17
* 5551 112
= 12402 10459
refl 12401
law 12404
subst 12403 4358 7161 7374 12405
= 1 12402
spec 7460 17 7466
subst 12407 12401 12289 12408 12405
subst 12392 12401 12399 12406 12409
subst 12392 12399 12393 12400 12410
subst 12392 12393 12276 12398 12411
refl 12291
law 12413
subst 12391 12289 12276 12412 12414
subst 12295 12296 12279 12389 12415
* 12286 1
+ 6690 12380
= 12417 12418
+ 508 5
* 12420 1
+ 7257 59
= 12421 12422
all 12423
spec 80 254 4714
spec 12424 7154 12425
spec 12419 7696 12426
subst 12288 12291 12279 12416 12427
* 12283 69
* 12286 671
= 12430 12417
refl 12429
law 12432
subst 12431 69 7696 10462 12433
= 12280 10596
= 12244 1
* 254 10504
+ 51 912
* 471 12438
= 12439 1
* 254 51
+ 12441 7154
* 471 51
+ 12443 12285
+ 1 12285
= 12444 12445
spec 53 254 4714
refl 12442
law 12448
subst 12446 12441 254 12447 12449
* 471 442
+ 12443 6690
= 12451 12452
spec 7501 51 7502
spec 12453 508 12454
subst 12440 12442 12283 12450 12455
= 12244 6690
= 1232 1
spec 7388 51 7389
= 1 2962
= 2962 1
s 4989
= 4961 193
add0 508
law 12464
refl 12462
law 12466
subst 12463 4989 508 12465 12467
addS 508 0
law 12469
subst 12461 12462 1032 12468 12470
refl 2804
law 12472
subst 12460 2804 1032 12471 12473
subst 12458 2804 10504 12459 12474
refl 12237
law 12476
subst 12457 1032 10504 12475 12477
subst 12436 12437 12283 12456 12478
refl 12264
law 12480
subst 12435 12237 12283 12479 12481
subst 12282 12429 12284 12434 12482
subst 12282 12284 12279 12428 12483
subst 12281 12264 12279 12484 12481
+ 7696 12302
* 12486 254
+ 10445 12305
* 12488 471
= 12489 1
* 7696 254
* 12302 254
+ 12491 12492
* 10445 471
* 12305 471
+ 12494 12495
= 12496 1
+ 12276 12492
+ 12297 12495
= 12499 12299
= 12495 1
* 7267 254
* 5 12502
* 12304 471
* 17 12504
= 12505 70
= 12504 1
* 17 7195
* 112 7197
= 12509 615
refl 12508
law 12511
subst 12510 7195 7154 7204 12512
* 12304 1
* 112 7200
= 12514 12515
spec 10473 508 10474
spec 12516 254 12517
subst 12507 12508 12277 12513 12518
refl 12503
law 12520
subst 12506 12502 12277 12519 12521
* 12305 1
* 17 12514
= 12523 12524
spec 7217 7267 7218
spec 12525 254 12526
subst 12501 12503 12278 12522 12527
refl 12498
law 12529
subst 12500 12492 12278 12528 12530
+ 1 12495
= 12496 12532
spec 10453 254 10454
refl 12493
law 12535
subst 12533 12491 12276 12534 12536
subst 12497 12498 12279 12531 12537
* 12488 1
+ 10451 12523
= 12539 12540
* 112 127
+ 12542 5
* 12543 1
* 12542 1
+ 12545 59
= 12544 12546
all 12547
spec 80 7696 4714
spec 12548 12302 12549
spec 12541 254 12550
subst 12490 12493 12279 12538 12551
= 12274 7224
= 12273 1
* 10436 5
+ 112 12304
* 12556 17
= 12557 1
* 7267 5
+ 69 12559
* 12304 17
+ 671 12561
= 12562 1
+ 7696 12559
+ 10445 12561
= 12565 10447
= 12561 1
* 17 7208
* 112 7210
= 12569 1
* 7696 508
spec 10453 508 10454
* 69 508
* 671 912
= 12574 7201
refl 12573
law 12576
subst 12575 69 7696 10462 12577
= 1 12574
spec 10469 508 10475
subst 12579 12573 12568 12580 12577
subst 12570 12573 12571 12578 12581
subst 12570 12571 12302 12572 12582
* 17 6674
* 112 7222
= 12585 615
refl 12584
law 12587
subst 12586 6674 7208 7226 12588
spec 12516 5 12517
subst 12567 12584 12568 12589 12590
subst 12567 12568 12302 12583 12591
refl 12564
law 12593
subst 12566 12559 12302 12592 12594
+ 1 12561
= 12562 12596
refl 12560
law 12598
subst 12597 69 7696 10462 12599
subst 12563 12564 12486 12595 12600
* 12556 1
+ 615 12514
= 12602 12603
spec 11065 7267 11066
spec 12604 5 12605
subst 12558 12560 12486 12601 12606
= 12273 7587
= 12267 1
* 12438 112
= 12610 1
+ 11076 12356
= 12612 1
+ 112 12356
= 12614 113
refl 10625
law 12616
subst 12615 7275 7267 12359 12617
+ 1 12356
= 12612 12619
refl 10622
law 12621
subst 12620 7695 17 11089 12622
subst 12613 10625 10436 12618 12623
* 12438 1
+ 55 7200
= 12625 12626
spec 7707 508 7708
spec 12627 17 12628
subst 12611 10622 10436 12624 12629
= 12267 10459
refl 12270
law 12632
subst 12631 1032 10504 12475 12633
subst 12609 10619 10436 12630 12634
refl 12271
law 12636
subst 12608 12270 10436 12635 12637
subst 12554 12555 12486 12607 12638
refl 12272
law 12640
subst 12553 12271 12486 12639 12641
subst 12275 12487 12279 12552 12642
subst 12275 12279 12264 12485 12643
= 1 12274
* 1331 254
s 12646
+ 12647 1
= 12648 1899
imp 12649 89
all 12650
imp 12651 89
+ 1904 12646
= 17 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12652 12658
imp 12659 89
imp 12660 89
imp 1896 12661
imp 12662 89
imp 12663 89
imp 386 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
* 1524 471
s 12673
+ 12674 1
= 12675 1966
imp 12676 89
all 12677
imp 12678 89
+ 1971 12673
= 17 12680
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 12679 12685
imp 12686 89
imp 12687 89
imp 1963 12688
imp 12689 89
imp 12690 89
imp 386 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
+ 1032 127
= 12700 1232
+ 2076 1
= 12702 1232
imp 12703 89
all 12704
imp 12705 89
= 254 0
imp 12706 12707
= 6717 1197
imp 12709 89
all 12710
imp 12711 89
= 6722 1095
= 1056 6837
imp 12714 89
all 12715
imp 12716 89
+ 6842 254
= 17 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12717 12723
imp 12724 89
imp 12725 89
imp 6834 12726
imp 12727 89
imp 12728 89
imp 386 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
* 59 945
= 12738 17
imp 12739 89
imp 1156 12740
imp 12741 89
imp 12742 89
imp 6758 12743
imp 12744 89
imp 12745 89
imp 12737 12746
imp 12747 89
imp 12748 89
imp 12713 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12712 12763
imp 12764 89
imp 12708 12765
imp 12766 89
+ 1897 1
= 12768 1197
imp 12769 89
all 12770
imp 12771 89
= 471 0
imp 12772 12773
= 6820 1331
imp 12775 89
all 12776
imp 12777 89
= 6825 1058
= 1056 6982
imp 12780 89
all 12781
imp 12782 89
+ 6987 254
= 17 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12783 12789
imp 12790 89
imp 12791 89
imp 6979 12792
imp 12793 89
imp 12794 89
imp 386 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
* 59 1046
= 12804 17
imp 12805 89
imp 1156 12806
imp 12807 89
imp 12808 89
imp 6862 12809
imp 12810 89
imp 12811 89
imp 12803 12812
imp 12813 89
imp 12814 89
imp 12779 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12778 12829
imp 12830 89
imp 12774 12831
imp 12832 89
+ 1232 254
= 12834 1197
* 1095 508
s 12836
+ 12837 1
= 12838 3240
imp 12839 89
all 12840
imp 12841 89
+ 3245 12836
= 17 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12842 12848
imp 12849 89
imp 12850 89
imp 3237 12851
imp 12852 89
imp 12853 89
imp 386 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
* 12267 1
* 12863 471
= 12864 12268
imp 12137 12865
imp 12699 12866
imp 12862 12867
imp 12835 12868
imp 12833 12869
+ 1964 1
= 12871 1331
imp 12872 89
all 12873
imp 12874 89
= 508 0
imp 12875 12876
= 6965 1524
imp 12878 89
all 12879
imp 12880 89
= 6970 3230
= 169 10322
imp 12883 89
all 12884
imp 12885 89
imp 12886 410
all 12887
all 12888
s 6827
* 12890 5
s 12891
= 1056 12892
imp 12893 89
all 12894
imp 12895 89
* 1 12892
+ 12897 254
= 17 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12896 12903
imp 12904 89
imp 12905 89
imp 12889 12906
imp 12907 89
imp 12908 89
imp 386 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
* 59 1189
= 12918 17
imp 12919 89
imp 1156 12920
imp 12921 89
imp 12922 89
imp 7007 12923
imp 12924 89
imp 12925 89
imp 12917 12926
imp 12927 89
imp 12928 89
imp 12882 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12881 12943
imp 12944 89
imp 12877 12945
imp 12946 89
+ 1197 471
= 12948 1331
* 1058 912
s 12950
+ 12951 1
= 12952 8469
imp 12953 89
all 12954
imp 12955 89
+ 8474 12950
= 17 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12964 89
imp 8466 12965
imp 12966 89
imp 12967 89
imp 386 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
* 59 508
= 12977 12646
imp 11655 12978
imp 3265 12979
imp 12976 12980
imp 12949 12981
imp 12947 12982
all 12983
+ 3238 1
= 12985 1524
imp 12986 89
all 12987
imp 12988 89
= 912 0
imp 12989 12990
= 10106 1095
imp 12992 89
all 12993
imp 12994 89
+ 3230 112
= 12996 3963
s 4523
= 169 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 410
all 13003
all 13004
s 6972
* 13006 5
s 13007
= 1056 13008
imp 13009 89
all 13010
imp 13011 89
* 1 13008
+ 13013 254
= 17 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13012 13019
imp 13020 89
imp 13021 89
imp 13005 13022
imp 13023 89
imp 13024 89
imp 386 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
= 253 12892
imp 13034 89
all 13035
imp 13036 89
+ 12897 127
= 17 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13037 13043
imp 13044 89
imp 13045 89
imp 12889 13046
imp 13047 89
imp 13048 89
imp 386 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
* 59 1094
= 13058 17
imp 13059 89
imp 1156 13060
imp 13061 89
imp 13062 89
imp 13057 13063
imp 13064 89
imp 13065 89
imp 13033 13066
imp 13067 89
imp 13068 89
imp 12997 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 12995 13083
imp 13084 89
imp 12991 13085
imp 13086 89
+ 1331 508
= 13088 1524
= 1056 6733
imp 13090 89
all 13091
imp 13092 89
+ 6738 254
= 17 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13093 13099
imp 13100 89
imp 13101 89
imp 6730 13102
imp 13103 89
imp 13104 89
imp 386 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 12193 1158
imp 8494 13114
imp 13113 13115
imp 13089 13116
imp 13087 13117
all 13118
all 13119
+ 8467 1
= 13121 1095
imp 13122 89
all 13123
imp 13124 89
= 945 0
imp 13125 13126
= 10192 1058
imp 13128 89
all 13129
imp 13130 89
+ 3963 112
= 13132 6605
s 10314
= 169 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 410
all 13139
all 13140
s 10322
* 13142 5
s 13143
= 1056 13144
imp 13145 89
all 13146
imp 13147 89
* 1 13144
+ 13149 254
= 17 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13148 13155
imp 13156 89
imp 13157 89
imp 13141 13158
imp 13159 89
imp 13160 89
imp 386 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
= 253 13008
imp 13170 89
all 13171
imp 13172 89
+ 13013 127
= 17 13174
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 13173 13179
imp 13180 89
imp 13181 89
imp 13005 13182
imp 13183 89
imp 13184 89
imp 386 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
* 59 1057
= 13194 17
imp 13195 89
imp 1156 13196
imp 13197 89
imp 13198 89
imp 13193 13199
imp 13200 89
imp 13201 89
imp 13169 13202
imp 13203 89
imp 13204 89
imp 13133 13205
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
imp 13216 89
all 13217
imp 13218 89
imp 13131 13219
imp 13220 89
imp 13127 13221
imp 13222 89
imp 1156 12739
imp 6758 13224
imp 12737 13225
imp 12713 13226
imp 13223 13227
all 13228
all 13229
all 13230
+ 6731 1
= 13232 1058
imp 13233 89
all 13234
imp 13235 89
imp 13236 1038
= 10303 3230
imp 13238 89
all 13239
imp 13240 89
+ 6605 112
= 13242 6827
v n22
s 13244
= 169 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 410
all 13250
all 13251
s 12998
* 13253 5
s 13254
= 1056 13255
imp 13256 89
all 13257
imp 13258 89
* 1 13255
+ 13260 254
= 17 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13259 13266
imp 13267 89
imp 13268 89
imp 13252 13269
imp 13270 89
imp 13271 89
imp 386 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
= 253 13144
imp 13281 89
all 13282
imp 13283 89
+ 13149 127
= 17 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13284 13290
imp 13291 89
imp 13292 89
imp 13141 13293
imp 13294 89
imp 13295 89
imp 386 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 1162
imp 13305 89
imp 13306 89
imp 13280 13307
imp 13308 89
imp 13309 89
imp 13243 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13241 13324
imp 13325 89
imp 13237 13326
imp 13327 89
imp 6862 1262
imp 12803 13329
imp 12779 13330
imp 13328 13331
all 13332
all 13333
all 13334
all 13335
+ 6835 1
= 13337 471
imp 13338 89
all 13339
imp 13340 89
imp 13341 1038
= 1040 3963
imp 13343 89
all 13344
imp 13345 89
= 1045 6972
v n23
s 13348
= 169 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 410
all 13354
all 13355
s 13134
* 13357 5
s 13358
= 1056 13359
imp 13360 89
all 13361
imp 13362 89
* 1 13359
+ 13364 254
= 17 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13363 13370
imp 13371 89
imp 13372 89
imp 13356 13373
imp 13374 89
imp 13375 89
imp 386 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 1165
imp 13385 89
imp 13386 89
imp 13347 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13346 13401
imp 13402 89
imp 13342 13403
imp 13404 89
= 1187 3230
imp 12917 1263
imp 13406 13407
imp 13405 13408
all 13409
all 13410
all 13411
all 13412
all 13413
spec 1272 1232 4714
spec 13414 1032 13415
spec 13336 254 13416
spec 13231 127 13417
spec 13120 12267 13418
spec 12984 12270 13419
spec 12870 5 13420
mp 12767 13421 4714
= 12834 1
s 7599
s 7601
= 13425 193
refl 13424
law 13427
subst 13426 7599 912 4714 13428
+ 51 7593
= 1 13425
= 13425 1
+ 7593 51
+ 254 912
+ 13434 51
= 13435 1
+ 127 10504
spec 6391 508 6397
+ 127 2804
+ 254 2962
= 13440 2476
refl 13439
law 13442
subst 13441 2804 10504 12459 13443
+ 13434 1
= 13445 7395
spec 6415 508 6416
spec 13446 51 13447
subst 13436 13439 13437 13444 13448
subst 13436 13437 13430 13438 13449
s 7593
= 1 13435
+ 7593 0
s 13453
+ 13434 0
s 13455
= 13456 193
add0 7593
law 13458
refl 13454
law 13460
subst 13457 13453 7593 13459 13461
addS 7593 0
law 13463
subst 13436 13454 13451 13462 13464
refl 13433
law 13466
subst 13452 13433 13451 13465 13467
subst 13426 7599 7593 7604 13428
subst 13432 13451 13433 13468 13469
subst 13432 13433 13430 13450 13470
subst 13431 13424 13430 13471 13428
+ 10504 127
+ 12438 254
= 13474 1
+ 51 7599
+ 51 7601
= 13477 442
refl 13476
law 13479
subst 13478 7599 7593 7604 13480
+ 12438 1
+ 51 3702
= 13482 13483
+ 7687 1
+ 51 8
= 13485 13486
all 13487
spec 23 51 4714
spec 13488 508 13489
spec 13484 127 13490
subst 13475 13476 13430 13481 13491
= 12834 6471
refl 12700
law 13494
subst 13493 1032 10504 12475 13495
subst 13423 13473 13430 13492 13496
subst 13423 13430 13424 13472 13497
subst 13423 13424 1232 13429 13498
mp 12701 13422 13499
= 3072 1526
imp 13501 89
all 13502
imp 13503 89
+ 1531 471
= 17 13505
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 13504 13510
imp 13511 89
imp 13512 89
imp 1523 13513
imp 13514 89
imp 13515 89
imp 386 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
= 414 1097
imp 13525 89
all 13526
imp 13527 89
+ 1102 112
= 17 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13528 13534
imp 13535 89
imp 13536 89
imp 1093 13537
imp 13538 89
imp 13539 89
imp 386 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
* 1095 112
s 13549
+ 13550 1
= 13551 3240
imp 13552 89
all 13553
imp 13554 89
+ 3245 13549
= 17 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13555 13561
imp 13562 89
imp 13563 89
imp 3237 13564
imp 13565 89
imp 13566 89
imp 386 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13548 13575
spec 1023 912 4714
spec 13576 112 13577
mp 13524 13578 4714
mp 12699 13500 13579
= 414 1526
imp 13581 89
all 13582
imp 13583 89
+ 1531 112
= 17 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13584 13590
imp 13591 89
imp 13592 89
imp 1523 13593
imp 13594 89
imp 13595 89
imp 386 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
* 1524 112
s 13605
+ 13606 1
= 13607 1966
imp 13608 89
all 13609
imp 13610 89
+ 1971 13605
= 17 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13611 13617
imp 13618 89
imp 13619 89
imp 1963 13620
imp 13621 89
imp 13622 89
imp 386 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13604 13631
spec 1023 508 4714
spec 13632 17 13633
mp 1358 13634 4714
mp 12672 13580 13635
mp 1818 13636 4714
subst 12645 12272 12267 13637 12641
subst 12269 12272 12264 12644 13638
* 1197 1
= 12265 13640
= 7599 912
imp 9521 12773
imp 3742 12809
imp 13644 89
imp 13645 89
imp 9551 13646
imp 13647 89
imp 13648 89
imp 9527 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 9526 13663
imp 13664 89
imp 13643 13665
imp 13666 89
imp 10036 12876
imp 3990 12923
imp 13669 89
imp 13670 89
imp 9622 13671
imp 13672 89
imp 13673 89
imp 10042 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 10041 13688
imp 13689 89
imp 13668 13690
imp 13691 89
= 7601 945
= 1033 1097
imp 13694 89
all 13695
imp 13696 89
+ 1102 508
= 17 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 13697 13703
imp 13704 89
imp 13705 89
imp 1093 13706
imp 13707 89
imp 13708 89
imp 386 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
* 615 508
= 13718 127
imp 12137 13719
imp 13524 13720
imp 13717 13721
imp 13693 13722
imp 13692 13723
imp 10110 12990
imp 6632 13063
imp 13726 89
imp 13727 89
imp 10150 13728
imp 13729 89
imp 13730 89
imp 10116 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 10115 13745
imp 13746 89
imp 13725 13747
imp 13748 89
+ 945 471
= 13750 1046
= 6717 1060
imp 13752 89
all 13753
imp 13754 89
+ 1065 912
= 17 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13755 13761
imp 13762 89
imp 13763 89
imp 1055 13764
imp 13765 89
imp 13766 89
imp 386 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
= 1157 254
imp 11655 13776
imp 1122 13777
imp 13775 13778
imp 13751 13779
imp 13749 13780
all 13781
imp 10196 13126
imp 10262 13199
imp 13784 89
imp 13785 89
imp 10238 13786
imp 13787 89
imp 13788 89
imp 10204 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 10202 13803
imp 13804 89
imp 13783 13805
imp 13806 89
+ 1046 508
= 13808 1189
imp 12193 12739
imp 2414 13810
imp 9481 13811
imp 13809 13812
imp 13807 13813
all 13814
all 13815
= 10303 1094
imp 13817 89
all 13818
imp 13819 89
= 1046 0
imp 13820 13821
+ 1094 1
= 13823 1057
imp 13824 89
all 13825
imp 13826 89
+ 1048 112
= 13828 3417
= 253 10213
imp 13830 89
all 13831
imp 13832 89
+ 10218 127
= 17 13834
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 13833 13839
imp 13840 89
imp 13841 89
imp 10211 13842
imp 13843 89
imp 13844 89
imp 386 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
* 59 1086
= 13854 17
imp 13855 89
imp 1156 13856
imp 13857 89
imp 13858 89
imp 13853 13859
imp 13860 89
imp 13861 89
imp 10349 13862
imp 13863 89
imp 13864 89
imp 13829 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13827 13879
imp 13880 89
imp 13822 13881
imp 13882 89
imp 1156 12805
imp 3742 13884
imp 9551 13885
imp 9527 13886
imp 13883 13887
all 13888
all 13889
all 13890
+ 3230 1
= 13892 1057
imp 13893 89
all 13894
imp 13895 89
imp 13896 1038
+ 1057 1
= 13898 1086
imp 13899 89
all 13900
imp 13901 89
+ 3417 112
= 13903 3847
= 169 13244
imp 13905 89
all 13906
imp 13907 89
imp 13908 410
all 13909
all 13910
* 12998 5
s 13912
= 1056 13913
imp 13914 89
all 13915
imp 13916 89
* 1 13913
+ 13918 254
= 17 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 13917 13924
imp 13925 89
imp 13926 89
imp 13911 13927
imp 13928 89
imp 13929 89
imp 386 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
= 253 10324
imp 13939 89
all 13940
imp 13941 89
+ 10329 127
= 17 13943
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 13942 13948
imp 13949 89
imp 13950 89
imp 10321 13951
imp 13952 89
imp 13953 89
imp 386 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 1162
imp 13963 89
imp 13964 89
imp 13938 13965
imp 13966 89
imp 13967 89
imp 13904 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13902 13982
imp 13983 89
imp 13897 13984
imp 13985 89
imp 3990 1262
imp 9622 13987
imp 10042 13988
imp 13986 13989
all 13990
all 13991
all 13992
all 13993
+ 3963 1
= 13995 471
imp 13996 89
all 13997
imp 13998 89
imp 13999 1038
= 1040 1048
imp 14001 89
all 14002
imp 14003 89
= 1045 4095
= 169 13348
imp 14006 89
all 14007
imp 14008 89
imp 14009 410
all 14010
all 14011
* 13134 5
s 14013
= 1056 14014
imp 14015 89
all 14016
imp 14017 89
* 1 14014
+ 14019 254
= 17 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14018 14025
imp 14026 89
imp 14027 89
imp 14012 14028
imp 14029 89
imp 14030 89
imp 386 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 14039 1165
imp 14040 89
imp 14041 89
imp 14005 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14004 14056
imp 14057 89
imp 14000 14058
imp 14059 89
= 1187 1086
imp 10150 1263
imp 14061 14062
imp 14060 14063
all 14064
all 14065
all 14066
all 14067
all 14068
spec 1272 912 4714
spec 14069 508 14070
spec 13994 471 14071
spec 13891 127 14072
spec 13816 112 14073
spec 13782 17 14074
spec 13724 5 14075
mp 13667 14076 4714
mp 13642 14077 4714
mp 13524 14078 4714
mp 1358 14079 4714
mp 1818 14080 4714
refl 12263
law 14082
subst 13641 10456 112 14081 14083
subst 12266 12267 12264 13639 14084
* 17 12285
* 5 14086
+ 10430 14087
= 1 12265
* 12438 10430
+ 51 945
* 112 508
* 17 14092
* 14091 14093
= 14094 1
* 51 10430
* 912 10430
+ 14096 14097
* 51 14093
* 945 14093
+ 14099 14100
= 14101 1
+ 10430 14097
+ 14093 14100
+ 14093 1
= 14104 14105
= 14100 1
* 5 7185
* 945 14092
* 17 14109
= 14110 70
= 14109 1
* 945 508
* 112 14113
= 14114 615
* 945 1
* 1 945
= 14116 14117
spec 66 912 4714
spec 14118 471 14119
refl 7198
law 14121
subst 14115 7197 12285 14120 14122
* 7210 471
* 112 945
* 14125 1
* 112 14116
= 14126 14127
spec 10473 912 10474
spec 14128 471 14129
* 945 112
* 14131 508
= 14132 7258
spec 14118 17 14119
refl 7223
law 14135
subst 14133 7222 7210 14134 14136
= 1 14132
* 14131 1
* 945 615
= 14139 14140
* 1046 5
* 14142 1
* 1046 59
= 14143 14144
all 14145
spec 86 912 4714
spec 14146 17 14147
spec 14141 471 14148
subst 14138 7223 7185 14149 14136
subst 14112 7223 14124 14137 14150
subst 14112 14124 7198 14130 14151
subst 14112 7198 14086 14123 14152
refl 14108
law 14154
subst 14111 7185 14086 14153 14155
* 5 912
* 14157 7165
* 17 945
* 14159 1
* 17 14116
= 14160 14161
spec 7217 912 7218
spec 14162 7165 14163
* 7286 7165
* 945 17
* 14166 14092
* 1 14092
= 14167 14168
spec 14118 5 14119
refl 14165
law 14171
subst 14169 7286 14157 14170 14172
= 1 14167
* 14166 1
* 945 70
= 14175 14176
spec 14146 5 14147
spec 14177 7165 14178
subst 14174 14165 14097 14179 14172
subst 14107 14165 14158 14173 14180
subst 14107 14158 14108 14164 14181
subst 14107 14108 14087 14156 14182
refl 14103
law 14184
subst 14106 14097 14087 14183 14185
+ 1 14100
= 14101 14187
spec 56 10430 4714
refl 14098
law 14190
subst 14188 14096 10430 14189 14191
subst 14102 14103 14088 14186 14192
* 14091 1
+ 55 14116
= 14194 14195
spec 7707 912 7708
spec 14196 10430 14197
subst 14095 14098 14088 14193 14198
* 12438 10456
* 14091 10457
= 14201 14194
= 10457 1
subst 14203 10450 10430 10455 10465
refl 14200
law 14205
subst 14202 10456 10430 14204 14206
* 1 10457
= 12265 14208
= 1197 1
+ 1 945
= 3949 14211
spec 15 912 4714
spec 14212 51 14213
= 1 2851
= 2851 1
+ 945 0
s 14217
= 14218 193
add0 912
law 14220
refl 4961
law 14222
subst 14219 4960 912 14221 14223
addS 912 0
law 14225
subst 14216 4961 1232 14224 14226
refl 2962
law 14228
subst 14215 2962 1232 14227 14229
subst 14210 2962 12438 14214 14230
subst 14209 1232 12438 14231 14083
subst 12266 14200 14090 14207 14232
subst 12266 14090 14088 14199 14233
subst 14089 12263 14088 14234 14083
* 12286 7696
* 508 945
+ 508 14237
* 14238 10445
= 14239 1
* 12285 7696
+ 10542 14241
* 14237 10445
+ 10545 14243
= 14244 1
+ 10430 14241
+ 14093 14243
= 14247 14105
= 14243 1
* 5 7210
* 471 14250
* 17 14125
* 508 14252
= 14253 1
* 5 7438
* 508 14125
* 17 14256
= 14257 70
= 14256 1
* 7165 912
* 14092 1
* 112 7257
= 14261 14262
spec 10473 471 10474
spec 14263 912 14264
* 10553 945
= 14266 14117
refl 7452
law 14268
subst 14267 5551 7165 10556 14269
= 1 14266
* 10553 1
* 508 615
= 14272 14273
spec 7290 17 7291
spec 14274 912 14275
subst 14271 7452 7438 14276 14269
subst 14259 7452 14260 14270 14277
subst 14259 14260 14086 14265 14278
refl 14255
law 14280
subst 14258 7438 14086 14279 14281
* 7265 7210
spec 7270 7210 7271
* 7273 7210
* 7275 14125
* 1 14125
= 14286 14287
refl 14285
law 14289
subst 14288 7273 7265 7278 14290
= 1 14286
spec 7285 7210 7292
subst 14292 14285 14251 14293 14290
subst 14254 14285 14283 14291 14294
subst 14254 14283 14255 14284 14295
subst 14254 14255 14087 14282 14296
* 912 7696
* 471 14298
* 945 10445
* 508 14300
= 14301 7257
= 14300 1
* 5 7222
* 17 14131
= 14305 70
refl 14304
law 14307
subst 14306 7222 7210 14134 14308
* 14157 17
spec 14162 17 14163
* 7286 17
* 14166 112
= 14313 10459
refl 14312
law 14315
subst 14314 7286 14157 14170 14316
= 1 14313
spec 14177 17 14178
subst 14318 14312 14298 14319 14316
subst 14303 14312 14310 14317 14320
subst 14303 14310 14304 14311 14321
subst 14303 14304 14250 14309 14322
refl 14299
law 14324
subst 14302 14298 14250 14323 14325
* 14237 1
* 508 14116
= 14327 14328
spec 7290 912 7291
spec 14329 7696 14330
subst 14249 14299 14251 14326 14331
subst 14249 14251 14087 14297 14332
refl 14246
law 14334
subst 14248 14241 14087 14333 14335
+ 1 14243
= 14244 14337
refl 14242
law 14339
subst 14338 10542 10430 10573 14340
subst 14245 14246 14088 14336 14341
* 14238 1
+ 7257 14327
= 14343 14344
spec 7309 12285 7310
spec 14345 7696 14346
subst 14240 14242 14088 14342 14347
* 12286 69
* 14238 671
= 14350 14343
refl 14349
law 14352
subst 14351 69 7696 10462 14353
= 12261 10596
= 12242 1
* 12438 471
* 14091 508
= 14358 1
* 51 471
+ 14360 7197
* 51 508
+ 14362 14113
= 14363 1
+ 471 7197
+ 508 14113
= 14366 2384
refl 14365
law 14368
subst 14367 7197 12285 14120 14369
+ 1 14113
= 14363 14371
spec 56 471 4714
refl 14361
law 14374
subst 14372 14360 471 14373 14375
subst 14364 14365 12286 14370 14376
spec 14196 471 14197
subst 14359 14361 12286 14377 14378
= 12242 7258
refl 12236
law 14381
subst 14380 1232 12438 14231 14382
subst 14356 14357 12286 14379 14383
* 12236 69
refl 14385
law 14386
subst 14355 12236 12286 14384 14387
subst 12262 14349 14236 14354 14388
subst 12262 14236 14088 14348 14389
subst 12262 14088 12263 14235 14390
subst 12262 12263 12264 14085 14391
subst 12260 69 193 4714 14392
mp 12241 12257 14393
mp 12238 4714 14394
intro 14395
gen 14396
mp 12152 12235 14397
intro 14398
dne 14399
mp 12149 4714 14400
intro 14401
gen 14402
mp 9816 9817 14403
intro 14404
dne 14405
mp 12146 4714 14406
intro 14407
gen 14408
mp 12139 12140 14409
intro 14410
dne 14411
mp 12143 4714 14412
intro 14413
gen 14414
mp 12139 12140 14415
intro 14416
dne 14417
mp 12113 4714 14418
intro 14419
gen 14420
mp 1320 12112 14421
intro 14422
dne 14423
mp 2781 4714 14424
intro 14425
= 263 11721
imp 1599 191
imp 1509 14428
= 3072 17
imp 14430 89
all 14431
imp 14432 89
imp 14433 191
= 25 471
imp 14435 89
all 14436
imp 14437 89
= 1187 945
imp 3106 1285
imp 14440 89
imp 14441 89
imp 14439 14442
imp 14443 89
imp 14444 89
all 14445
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
imp 14438 14456
imp 14457 89
imp 14434 14458
imp 14459 89
imp 14460 191
imp 14433 14461
all 14462
spec 1310 112 4714
spec 14463 17 14464
spec 14429 5 14465
mp 1315 14466 4714
mp 1412 14467 4714
subst 5244 5 0 14468 5281
* 252 0
= 14470 11795
= 1 5
imp 11794 191
imp 1954 14473
= 11822 17
imp 14475 89
all 14476
imp 14477 89
imp 14478 191
= 25 472
imp 14480 89
all 14481
imp 14482 89
= 1187 1197
imp 11856 1285
imp 14485 89
imp 14486 89
imp 14484 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14483 14501
imp 14502 89
imp 14479 14503
imp 14504 89
imp 14505 191
imp 14478 14506
all 14507
spec 1310 275 4714
spec 14508 168 14509
spec 14474 1 14510
= 1950 6
imp 14512 89
all 14513
imp 14514 89
imp 9702 14515
spec 175 275 4714
spec 14516 17 14517
mp 1315 14518 4714
mp 2132 14511 14519
mp 2778 14520 4714
refl 1
law 14522
subst 14472 1 0 14521 14523
= 14470 1
* 0 168
* 0 275
= 1 14527
= 14527 1
* 0 9341
spec 49 9341 4714
= 14527 48
refl 14526
law 14533
subst 14532 168 9341 9382 14534
subst 14529 14530 0 14531 14535
subst 14528 14526 0 14536 14534
* 8359 0
mul0 8359
law 14539
= 14470 9409
* 275 0
refl 14542
law 14543
subst 14541 275 8359 8378 14544
subst 14525 14538 0 14540 14545
subst 14525 0 14526 14537 14546
subst 14471 0 1 14524 14547
subst 14427 0 5 14469 14548
mp 2781 4714 14549
intro 14550
mp 12107 14426 14551
intro 14552
dne 14553
intro 14554
intro 14555
gen 14556
gen 14557
gen 14558
gen 14559
mp 2787 12106 14560
intro 14561
spec 1027 1 4714
imp 2734 89
all 14564
imp 14565 89
imp 2355 89
all 14567
= 442 1322
imp 14569 89
all 14570
imp 14571 89
+ 254 17
= 442 14573
imp 14572 14574
+ 1322 1
= 14576 51
imp 14577 89
all 14578
imp 14579 89
imp 14580 191
imp 14581 89
imp 14575 14582
imp 14583 89
imp 14584 2237
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
spec 2246 17 4714
spec 14592 5 14593
imp 5114 89
all 14595
imp 14596 89
= 671 59
imp 14598 89
imp 2597 14599
imp 14600 89
imp 14601 89
imp 1818 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
spec 14595 59 4714
= 1056 1131
imp 14612 89
all 14613
imp 14614 89
+ 1136 254
= 17 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14615 14621
imp 14622 89
imp 14623 89
imp 1129 14624
imp 14625 89
imp 14626 89
imp 386 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
= 69 70
imp 14636 89
imp 2536 14637
imp 14638 89
imp 14639 89
imp 14635 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
spec 14608 5 4714
= 59 59
imp 14647 89
imp 2355 14648
imp 14649 89
imp 14650 89
imp 577 14651
imp 14652 89
spec 14643 1 4714
mp 577 4714 4714
mp 2355 4714 4714
mp 14647 14656 12231
intro 14657
mp 14650 14655 14658
intro 14659
mp 14653 14654 14660
intro 14661
mp 14645 14646 14662
intro 14663
mp 14610 14611 14664
intro 14665
mp 14597 4714 14666
intro 14667
gen 14668
mp 14568 14594 14669
intro 14670
dne 14671
mp 14566 4714 14672
intro 14673
gen 14674
mp 1026 14563 14675
intro 14676
dne 14677
gen 14678
gen 14679
mp 2756 14562 14680
intro 14681
imp 2597 89
all 14683
imp 8720 2237
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
spec 2246 127 4714
spec 14692 112 14693
= 112 17
= 127 1
imp 4410 5116
imp 14697 89
imp 14698 89
imp 1575 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
= 112 70
imp 2444 14708
imp 1794 14709
imp 14707 14710
= 442 3506
imp 14712 89
all 14713
imp 14714 89
imp 14715 4393
+ 3506 1
= 14717 51
imp 14718 89
all 14719
imp 14720 89
imp 14721 191
imp 14722 89
imp 14716 14723
imp 14724 89
imp 14725 6657
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 6894
imp 14731 89
imp 14732 89
imp 2506 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 4381 1469
imp 1382 14742
imp 14741 14743
all 14744
= 442 3784
imp 14746 89
all 14747
imp 14748 89
imp 14749 14712
+ 3784 1
= 14751 51
imp 14752 89
all 14753
imp 14754 89
imp 14755 191
imp 14756 89
imp 14750 14757
imp 14758 89
= 7 1189
imp 14760 89
all 14761
imp 14762 89
imp 14763 1316
= 10198 5
imp 14765 89
all 14766
imp 14767 89
= 10203 127
imp 10262 1388
imp 14770 89
imp 14771 89
imp 1662 14772
imp 14773 89
imp 14774 89
imp 14769 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14768 14789
imp 14790 89
imp 14764 14791
imp 14792 89
imp 14793 89
imp 14759 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 1470
imp 14800 89
imp 14801 89
imp 1122 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 4410 1600
imp 1575 14811
imp 14810 14812
all 14813
all 14814
= 442 4463
imp 14816 89
all 14817
imp 14818 89
= 442 4492
imp 14819 14820
+ 4463 1
= 14822 51
imp 14823 89
all 14824
imp 14825 89
imp 14826 191
imp 14827 89
imp 14821 14828
imp 14829 89
imp 14830 2439
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 1470
imp 14836 89
imp 14837 89
imp 1259 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 4628 1600
imp 1505 14847
imp 14846 14848
all 14849
all 14850
all 14851
spec 2543 254 4714
spec 14852 127 14853
spec 14815 17 14854
spec 14745 5 14855
spec 14711 1 14856
mp 4392 14857 4714
mp 1818 14858 4714
mp 2597 14859 4714
subst 5555 17 59 14860 6501
imp 4410 6894
imp 14862 89
imp 14863 89
imp 1575 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
= 127 70
imp 2444 14873
imp 1794 14874
imp 14872 14875
imp 14730 10176
imp 14877 89
imp 14878 89
imp 2506 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 4381 5115
imp 1382 14888
imp 14887 14889
all 14890
spec 14815 112 14854
spec 14891 5 14892
spec 14876 1 14893
mp 5127 14894 4714
mp 1818 14895 4714
mp 2597 14896 4714
subst 14696 59 17 14861 14897
mp 14695 4714 14898
intro 14899
gen 14900
mp 14684 14694 14901
intro 14902
dne 14903
mp 37 4714 14904
intro 14905
gen 14906
mp 9816 9817 14907
intro 14908
dne 14909
intro 14910
intro 14911
gen 14912
gen 14913
gen 14914
gen 14915
mp 2740 14682 14916
intro 14917
imp 792 599
= 113 51
imp 14920 89
all 14921
imp 14922 89
imp 14923 191
imp 14924 89
imp 14919 14925
imp 14926 89
imp 14927 89
all 14928
= 25 127
imp 14930 89
all 14931
imp 14932 89
imp 14933 638
= 128 17
imp 14935 89
all 14936
imp 14937 89
imp 14938 191
imp 14939 89
imp 14934 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
spec 243 5 4714
spec 14945 51 14946
= 5 51
= 414 0
imp 14949 89
all 14950
imp 14951 89
imp 14952 191
= 2 112
imp 14954 89
all 14955
imp 14956 89
= 1627 471
imp 1224 1730
imp 14959 89
imp 14960 89
imp 14958 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14957 14975
imp 14976 89
imp 14953 14977
imp 14978 89
imp 14979 2599
imp 14980 89
imp 14981 89
imp 1686 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
spec 1765 1 4714
spec 1764 5 14991
= 442 5238
imp 14993 89
all 14994
imp 14995 89
= 442 9368
imp 14996 14997
+ 5238 1
= 14999 51
imp 15000 89
all 15001
imp 15002 89
imp 15003 191
imp 15004 89
imp 14998 15005
imp 15006 89
= 442 4995
imp 15008 89
all 15009
imp 15010 89
imp 15011 2663
+ 4995 1
= 15013 51
imp 15014 89
all 15015
imp 15016 89
imp 15017 191
imp 15018 89
imp 15012 15019
imp 15020 89
imp 15021 2704
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 2599
imp 15027 89
imp 15028 89
imp 1686 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
= 442 4989
imp 15038 89
all 15039
imp 15040 89
imp 15041 15008
= 5013 51
imp 15043 89
all 15044
imp 15045 89
imp 15046 191
imp 15047 89
imp 15042 15048
imp 15049 89
imp 15050 2704
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 1470
imp 15056 89
imp 15057 89
imp 1686 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 2668 89
all 15067
imp 15068 89
imp 15069 14993
+ 2667 1
= 15071 51
imp 15072 89
all 15073
imp 15074 89
imp 15075 191
imp 15076 89
imp 15070 15077
imp 15078 89
imp 14979 1470
imp 15080 89
imp 15081 89
imp 1686 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15079 15090
imp 15066 15091
= 442 4960
imp 15093 89
all 15094
imp 15095 89
imp 15096 15038
+ 4960 1
= 15098 51
imp 15099 89
all 15100
imp 15101 89
imp 15102 191
imp 15103 89
imp 15097 15104
imp 15105 89
imp 15106 2704
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 2599
imp 15112 89
imp 15113 89
imp 1686 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 2678 14990
imp 15122 15123
all 15124
= 442 13750
imp 15126 89
all 15127
imp 15128 89
= 442 7601
imp 15129 15130
+ 13750 1
= 15132 51
imp 15133 89
all 15134
imp 15135 89
imp 15136 191
imp 15137 89
imp 15131 15138
imp 15139 89
imp 15140 2592
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 2599
imp 15146 89
imp 15147 89
imp 1818 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 14584 2655
imp 15156 15157
all 15158
all 15159
spec 2660 17 4714
spec 15160 0 15161
spec 15125 5 15162
spec 15092 1 15163
mp 15037 15164 4714
imp 606 8902
= 8 51
imp 15167 89
all 15168
imp 15169 89
imp 15170 1316
imp 15171 89
imp 15166 15172
imp 15173 89
= 1 5238
refl 9368
law 15176
subst 15175 9368 17 9372 15177
subst 15174 17 9368 15178 4714
mp 15007 15165 15179
mp 14990 14992 15180
mp 14948 4714 15181
intro 15182
gen 15183
mp 14929 14947 15184
intro 15185
dne 15186
intro 15187
gen 15188
gen 15189
mp 2723 14918 15190
intro 15191
= 253 471
imp 15193 89
all 15194
imp 15195 89
imp 15196 191
= 1040 127
imp 15198 89
all 15199
imp 15200 89
= 1045 508
imp 1358 1447
imp 15203 89
imp 15204 89
imp 15202 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15201 15219
imp 15220 89
imp 15197 15221
imp 15222 89
imp 15223 1470
imp 15224 89
imp 15225 89
imp 1259 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
= 1056 508
imp 15235 89
all 15236
imp 15237 89
imp 15238 191
= 2384 254
imp 15240 89
all 15241
imp 15242 89
= 2389 912
imp 1551 8021
imp 15245 89
imp 15246 89
imp 15244 15247
imp 15248 89
imp 15249 89
all 15250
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
imp 15243 15261
imp 15262 89
imp 15239 15263
imp 15264 89
imp 15265 5116
imp 15266 89
imp 15267 89
imp 1382 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 14873 89
imp 15223 15277
imp 15278 89
imp 15279 89
imp 1794 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
spec 15274 5 4714
spec 15283 1 4714
mp 1818 4714 4714
= 9341 1992
imp 2460 15289
imp 2466 2283
imp 15291 89
imp 15290 15292
imp 15293 89
imp 2382 2283
imp 1662 10648
imp 15296 89
imp 15297 89
imp 2390 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 2388 15312
imp 15313 89
imp 15295 15314
imp 15315 89
imp 15316 89
imp 2378 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 2557 2591
imp 15322 15323
imp 3700 2283
imp 3742 2291
imp 15326 89
imp 15327 89
imp 1662 15328
imp 15329 89
imp 15330 89
imp 3708 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 3706 15345
imp 15346 89
imp 15325 15347
imp 15348 89
imp 15349 89
imp 4376 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 2378 2438
imp 15355 15356
all 15357
imp 4613 89
all 15359
imp 15360 89
= 442 1045
imp 15361 15362
+ 4612 1
= 15364 51
imp 15365 89
all 15366
imp 15367 89
imp 15368 191
imp 15369 89
imp 15363 15370
imp 15371 89
imp 15372 2316
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15362 89
all 15378
imp 15379 89
+ 912 17
= 442 15381
imp 15380 15382
+ 1045 1
= 15384 51
imp 15385 89
all 15386
imp 15387 89
imp 15388 191
imp 15389 89
imp 15383 15390
imp 15391 89
imp 15392 2236
imp 15377 15393
all 15394
all 15395
spec 2326 254 4714
spec 15396 127 15397
spec 15358 1 15398
spec 15324 17 15399
mp 2597 15400 4714
mp 15294 15401 4714
mp 2644 4714 15402
mp 2598 15403 14897
intro 15404
mp 2646 15288 15405
intro 15406
mp 2649 15287 15407
intro 15408
mp 15285 15286 15409
intro 15410
mp 15276 4714 15411
intro 15412
gen 15413
mp 14684 14694 15414
intro 15415
dne 15416
mp 15234 4714 15417
intro 15418
gen 15419
mp 9816 9817 15420
intro 15421
dne 15422
intro 15423
intro 15424
gen 15425
gen 15426
gen 15427
gen 15428
mp 2661 15192 15429
intro 15430
= 112 69
= 127 671
* 127 112
= 64 15434
= 3072 1234
imp 15436 89
all 15437
imp 15438 89
+ 1239 471
= 17 15440
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
imp 15439 15445
imp 15446 89
imp 15447 89
imp 1231 15448
imp 15449 89
imp 15450 89
imp 386 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 11655 8917
imp 1224 15460
imp 12193 104
imp 1575 15462
all 15463
spec 581 254 4714
spec 15464 5 15465
spec 15461 112 15466
mp 1259 15467 4714
mp 15459 15468 4714
subst 5244 5 112 15469 5281
= 10493 15434
= 112 0
imp 2382 15472
= 12977 17
imp 15474 89
imp 1156 15475
imp 15476 89
imp 15477 89
imp 2414 15478
imp 15479 89
imp 15480 89
imp 1662 15481
imp 15482 89
imp 15483 89
imp 2390 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 2388 15498
imp 15499 89
imp 15473 15500
imp 15501 89
imp 15502 89
imp 2378 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 4381 104
imp 15355 15509
imp 3947 2283
imp 3990 2291
imp 15512 89
imp 15513 89
imp 1662 15514
imp 15515 89
imp 15516 89
imp 3955 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 3953 15531
imp 15532 89
imp 15511 15533
imp 15534 89
imp 15535 89
imp 4405 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 4410 104
imp 15541 15542
all 15543
imp 5512 89
all 15545
imp 15546 89
= 442 2389
imp 15547 15548
+ 5511 1
= 15550 51
imp 15551 89
all 15552
imp 15553 89
imp 15554 191
imp 15555 89
imp 15549 15556
imp 15557 89
imp 15558 2316
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 15558 2350
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 104
imp 15563 15569
all 15570
all 15571
spec 2360 471 4714
spec 15572 254 15573
spec 15544 1 15574
spec 15510 17 15575
mp 2444 15576 4714
mp 15508 15577 4714
subst 14472 1 17 15578 14523
refl 671
law 15580
subst 15471 17 1 15579 15581
subst 15435 112 5 15470 15582
subst 9981 59 671 15583 4714
intro 15584
mp 1469 4714 4714
intro 15586
intro 15587
mp 2445 4714 15588
intro 15589
dne 15590
mp 1469 15585 15591
intro 15592
mp 2444 4714 4714
intro 15594
intro 15595
mp 2445 4714 15596
intro 15597
dne 15598
mp 2444 15593 15599
intro 15600
mp 2446 4714 4714
intro 15602
intro 15603
mp 2448 4714 15604
intro 15605
dne 15606
mp 2446 15601 15607
intro 15608
mp 1259 4714 4714
intro 15610
intro 15611
mp 2448 4714 15612
intro 15613
dne 15614
mp 1259 15609 15615
intro 15616
mp 2449 15617 4714
mp 15433 4714 15618
intro 15619
gen 15620
mp 2451 4714 15621
intro 15622
dne 15623
mp 15432 4714 15624
intro 15625
gen 15626
mp 2454 4714 15627
intro 15628
dne 15629
intro 15630
intro 15631
intro 15632
gen 15633
gen 15634
gen 15635
gen 15636
gen 15637
mp 2544 15431 15638
intro 15639
imp 810 15472
= 2481 254
imp 2506 15478
imp 15643 89
imp 15644 89
imp 1794 15645
imp 15646 89
imp 15647 89
imp 15642 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 9759 15662
imp 15663 89
imp 15641 15664
imp 15665 89
imp 810 191
imp 1794 2623
imp 15668 89
imp 15669 89
imp 15642 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 9759 15684
imp 15685 89
imp 15667 15686
imp 15687 89
imp 15688 5139
imp 15666 15689
imp 7755 1316
imp 1224 2570
imp 15692 89
imp 15693 89
imp 7761 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 7760 15708
imp 15709 89
imp 15691 15710
imp 15711 89
imp 7782 104
imp 15712 15713
all 15714
spec 1442 1 4714
spec 1441 112 15716
spec 15715 17 15717
spec 15690 5 15718
mp 2315 15719 4714
imp 2474 2283
imp 2506 2291
imp 15722 89
imp 15723 89
imp 1662 15724
imp 15725 89
imp 15726 89
imp 2482 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 2480 15741
imp 15742 89
imp 15721 15743
imp 15744 89
imp 15745 89
imp 2470 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 2561 15472
imp 1122 15478
imp 15753 89
imp 15754 89
imp 1662 15755
imp 15756 89
imp 15757 89
imp 2567 15758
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
imp 2566 15772
imp 15773 89
imp 15752 15774
imp 15775 89
imp 15776 89
imp 2557 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 2470 15745
imp 15782 15783
all 15324
imp 5221 2316
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 8720 2236
imp 15790 15791
all 15792
all 15793
spec 2326 127 4714
spec 15794 112 15795
spec 15785 5 15796
spec 15784 1 15797
mp 15751 15798 4714
mp 2278 15799 4714
mp 2349 15720 15800
intro 15801
mp 2315 4714 4714
intro 15803
intro 15804
mp 2317 4714 15805
intro 15806
dne 15807
mp 2315 15802 15808
intro 15809
mp 2278 4714 4714
intro 15811
intro 15812
mp 2317 4714 15813
intro 15814
dne 15815
mp 2278 15810 15816
intro 15817
mp 2318 15818 4714
mp 37 4714 15819
intro 15820
gen 15821
mp 2320 4714 15822
intro 15823
dne 15824
intro 15825
intro 15826
gen 15827
gen 15828
gen 15829
gen 15830
mp 2361 15640 15831
intro 15832
= 169 127
imp 15834 89
all 15835
imp 15836 89
imp 15837 2283
= 1515 254
imp 1794 2294
imp 15840 89
imp 15841 89
imp 15839 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 14938 15856
imp 15857 89
imp 15838 15858
imp 15859 89
imp 2474 15472
imp 1662 15645
imp 15862 89
imp 15863 89
imp 2482 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 2480 15878
imp 15879 89
imp 15861 15880
imp 15881 89
= 7687 1769
imp 2268 15883
imp 2274 1316
imp 15885 89
imp 15884 15886
imp 15887 89
= 7687 1992
imp 2460 15889
imp 2466 1316
imp 15891 89
imp 15890 15892
imp 15893 89
imp 2470 104
imp 15894 15895
= 7687 2456
imp 2547 15897
imp 2553 1316
imp 15899 89
imp 15898 15900
imp 15901 89
imp 2557 104
imp 15902 15903
all 15904
= 18 2367
imp 8300 15906
= 2370 112
imp 15908 89
all 15909
imp 15910 89
imp 15911 1316
imp 15912 89
imp 15907 15913
imp 15914 89
imp 8300 8884
imp 15911 191
imp 15917 89
imp 15916 15918
imp 15919 89
imp 15920 104
imp 15915 15921
all 15922
all 15923
spec 2263 1769 4714
spec 15924 51 15925
spec 15905 1 15926
spec 15896 5 15927
mp 2278 15928 4714
mp 15888 15929 4714
subst 15882 1 5 15930 4714
intro 15931
mp 2315 15932 15808
intro 15933
mp 2278 15934 15816
intro 15935
mp 2318 15936 4714
mp 15860 4714 15937
intro 15938
gen 15939
mp 2320 4714 15940
intro 15941
dne 15942
intro 15943
intro 15944
gen 15945
gen 15946
gen 15947
gen 15948
mp 2327 15833 15949
intro 15950
imp 132 89
= 18 25
= 9362 13
= 112 5
imp 15954 15955
all 15956
spec 46 5 4714
spec 15957 1 15958
spec 44 17 15959
= 2202 1
= 1 135
imp 2480 89
imp 15963 9707
spec 206 112 4714
spec 15964 17 15965
mp 15952 15966 4714
mp 1321 9795 15967
refl 25
law 15969
subst 15962 25 112 15968 15970
mp 2249 4714 4714
intro 15972
intro 15973
mp 2252 4714 15974
intro 15975
dne 15976
mp 1321 15977 15967
subst 15961 112 25 15971 15978
mp 15953 15960 15979
mp 104 4714 15980
intro 15981
mp 2255 4714 4714
intro 15983
intro 15984
mp 2257 4714 15985
intro 15986
dne 15987
mp 132 15988 4714
subst 14472 1 0 15989 14523
mp 2250 4714 4714
intro 15991
intro 15992
mp 2252 4714 15993
intro 15994
dne 15995
mp 132 15996 4714
subst 8917 0 1 15990 15997
mp 104 4714 15998
intro 15999
mp 15952 15982 16000
intro 16001
dne 16002
intro 16003
intro 16004
gen 16005
gen 16006
gen 16007
gen 16008
mp 2264 15951 16009
intro 16010
imp 2203 89
all 16012
imp 16013 89
= 442 18
imp 16014 16015
+ 2202 1
= 16017 51
imp 16018 89
all 16019
imp 16020 89
imp 16021 191
imp 16022 89
imp 16016 16023
imp 16024 89
imp 16025 89
all 16026
= 25 1769
imp 16028 89
all 16029
imp 16030 89
= 8 2202
imp 16031 16032
= 2205 17
imp 16034 89
all 16035
imp 16036 89
imp 16037 191
imp 16038 89
imp 16033 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
spec 243 8 4714
spec 16044 51 16045
imp 14568 89
imp 962 191
= 1322 254
imp 1794 1416
imp 16050 89
imp 16051 89
imp 16049 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 117 16066
imp 16067 89
imp 16048 16068
imp 16069 89
imp 16070 89
all 16071
spec 2196 1 4714
spec 2195 5 16073
imp 2536 89
all 16075
imp 16076 89
spec 16075 1 4714
= 7687 2202
imp 2201 16079
imp 2209 1316
imp 16081 89
imp 16080 16082
imp 16083 89
imp 16084 16071
imp 16085 89
spec 2353 5 4714
mp 16084 4714 4714
mp 16070 16088 4714
intro 16089
mp 16086 16087 16090
intro 16091
mp 2355 16078 16092
intro 16093
mp 16077 4714 16094
intro 16095
gen 16096
mp 16072 16074 16097
intro 16098
dne 16099
mp 16047 4714 16100
intro 16101
gen 16102
mp 16027 16046 16103
intro 16104
dne 16105
gen 16106
gen 16107
mp 2247 16011 16108
intro 16109
s 275
+ 16111 1
= 16112 17
imp 16113 89
all 16114
imp 16115 89
imp 16116 191
= 25 275
imp 16118 89
all 16119
imp 16120 89
= 1187 472
= 1056 2078
imp 16123 89
all 16124
imp 16125 89
+ 2083 254
= 17 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 16126 16132
imp 16133 89
imp 16134 89
imp 2075 16135
imp 16136 89
imp 16137 89
imp 386 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 1285
imp 16147 89
imp 16148 89
imp 16122 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16121 16163
imp 16164 89
imp 16117 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
all 16170
imp 2196 16171
all 16172
imp 602 191
= 25 0
imp 16175 89
all 16176
imp 16177 89
= 1187 0
= 1056 373
imp 16180 89
all 16181
imp 16182 89
+ 378 254
= 17 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 89
imp 413 16192
imp 16193 89
imp 16194 89
imp 386 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 1285
imp 16204 89
imp 16205 89
imp 16179 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16178 16220
imp 16221 89
imp 16174 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
all 16227
ind 2196
imp 606 1767
imp 216 89
all 16231
imp 16232 89
imp 16203 1827
imp 16234 89
imp 16235 89
imp 8394 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16233 16250
imp 16251 89
imp 16230 16252
imp 16253 89
spec 16225 0 4714
imp 606 16254
spec 1850 0 4714
spec 16256 1 16257
imp 12158 606
imp 97 16259
spec 210 0 4714
spec 16260 1 16261
spec 97 1 4714
mp 97 16262 16263
refl 0
law 16265
subst 191 0 1 4714 16266
mp 191 4714 16267
intro 16268
mp 12158 16264 16269
mp 606 16258 16270
mp 16254 16255 16271
intro 16272
mp 16227 4714 16273
intro 16274
imp 606 1625
imp 16203 2035
imp 16277 89
imp 16278 89
imp 8394 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16233 16293
imp 16294 89
imp 16276 16295
imp 16296 89
spec 16225 51 4714
subst 14472 1 0 4714 14523
spec 1716 0 4714
subst 16297 0 1 16299 16300
mp 16297 16298 16301
intro 16302
mp 16227 4714 16303
intro 16304
mp 192 16275 16305
intro 16306
dne 16307
gen 16308
mp 16228 16229 16309
spec 198 1 4714
mp 192 16311 4714
= 2128 112
imp 16313 89
all 16314
imp 16315 89
imp 16316 191
= 113 252
imp 16318 89
all 16319
imp 16320 89
= 1322 1032
imp 2162 1416
imp 16323 89
imp 16324 89
imp 16322 16325
imp 16326 89
imp 16327 89
all 16328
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
imp 16321 16339
imp 16340 89
imp 16317 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
= 253 17
imp 16347 89
all 16348
imp 16349 89
imp 16350 191
= 1187 508
imp 1358 1285
imp 16353 89
imp 16354 89
imp 16352 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 14933 16369
imp 16370 89
imp 16351 16371
imp 16372 89
imp 16373 89
all 16374
= 1056 17
imp 16376 89
all 16377
imp 16378 89
imp 16379 191
= 1187 912
imp 1551 1285
imp 16382 89
imp 16383 89
imp 16381 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 9754 16398
imp 16399 89
imp 16380 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
spec 16405 1 4714
= 1950 127
imp 16407 89
all 16408
imp 16409 89
imp 16410 191
= 128 255
imp 16412 89
all 16413
imp 16414 89
= 1515 1232
imp 1991 1578
imp 16417 89
imp 16418 89
imp 16416 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16415 16433
imp 16434 89
imp 16411 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
= 1056 275
imp 16441 89
all 16442
imp 16443 89
imp 16444 191
= 2067 912
imp 1551 2106
imp 16447 89
imp 16448 89
imp 16446 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 2614 16463
imp 16464 89
imp 16445 16465
imp 16466 89
imp 16467 89
all 16468
imp 14460 89
all 16470
imp 16471 89
spec 16472 6 4714
= 11822 254
imp 16474 89
all 16475
imp 16476 89
imp 16477 191
= 2476 472
imp 16479 89
all 16480
imp 16481 89
= 2481 1197
imp 11856 2623
imp 16484 89
imp 16485 89
imp 16483 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16482 16500
imp 16501 89
imp 16478 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16410 216
imp 1575 1998
imp 16509 89
imp 16510 89
imp 1991 16511
imp 16512 89
imp 16513 89
imp 16416 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16415 16528
imp 16529 89
imp 16508 16530
imp 16531 89
spec 16505 8 4714
= 11822 5
imp 16534 89
all 16535
imp 16536 89
= 18 0
imp 16537 16538
= 8 472
imp 16540 89
all 16541
imp 16542 89
= 1769 1197
* 59 2456
= 16545 17
imp 16546 89
imp 1156 16547
imp 16548 89
imp 16549 89
imp 1818 16550
imp 16551 89
imp 16552 89
imp 11856 16553
imp 16554 89
imp 16555 89
imp 16544 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
all 16568
imp 16569 89
imp 16543 16570
imp 16571 89
imp 16539 16572
imp 16573 89
subst 6694 112 168 4714 7145
= 1056 112
imp 16576 89
all 16577
imp 16578 89
imp 16579 1316
= 113 254
imp 16581 89
all 16582
imp 16583 89
= 1322 912
imp 1551 1391
imp 16586 89
imp 16587 89
imp 16585 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16584 16602
imp 16603 89
imp 16580 16604
imp 16605 89
= 3072 127
imp 16607 89
all 16608
imp 16609 89
imp 16610 2283
= 128 471
imp 16612 89
all 16613
imp 16614 89
= 1515 945
imp 3106 2294
imp 16617 89
imp 16618 89
imp 16616 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16615 16633
imp 16634 89
imp 16611 16635
imp 16636 89
= 3072 252
imp 16638 89
all 16639
imp 16640 89
imp 16641 191
= 1888 945
imp 3106 1927
imp 16644 89
imp 16645 89
imp 16643 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 15196 16660
imp 16661 89
imp 16642 16662
imp 16663 89
= 11822 252
imp 16665 89
all 16666
imp 16667 89
imp 16668 16175
= 253 472
imp 16670 89
all 16671
imp 16672 89
= 1888 1197
* 59 5548
= 16675 17
imp 16676 89
imp 1156 16677
imp 16678 89
imp 16679 89
imp 1924 16680
imp 16681 89
imp 16682 89
imp 11856 16683
imp 16684 89
imp 16685 89
imp 16674 16686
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
imp 16673 16700
imp 16701 89
imp 16669 16702
imp 16703 89
imp 16664 16704
imp 16637 16705
= 1033 254
imp 16707 89
all 16708
imp 16709 89
imp 16710 1316
= 2476 508
imp 16712 89
all 16713
imp 16714 89
= 2481 1046
imp 1085 2509
imp 16717 89
imp 16718 89
imp 16716 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16715 16733
imp 16734 89
imp 16711 16735
imp 16736 89
= 1033 255
imp 16738 89
all 16739
imp 16740 89
imp 16741 191
= 8940 1046
imp 1085 8979
imp 16744 89
imp 16745 89
imp 16743 16746
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
all 16758
imp 16759 89
imp 15238 16760
imp 16761 89
imp 16742 16762
imp 16763 89
= 11910 255
imp 16765 89
all 16766
imp 16767 89
imp 16768 216
= 1056 1032
imp 16770 89
all 16771
imp 16772 89
= 8940 1331
imp 6944 1998
imp 16775 89
imp 16776 89
imp 11940 16777
imp 16778 89
imp 16779 89
imp 16774 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 16773 16794
imp 16795 89
imp 16769 16796
imp 16797 89
imp 16764 16798
imp 16737 16799
all 16800
imp 8666 1316
= 113 912
imp 16803 89
all 16804
imp 16805 89
= 1322 1189
imp 9481 1391
imp 16808 89
imp 16809 89
imp 16807 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 16806 16824
imp 16825 89
imp 16802 16826
imp 16827 89
= 6717 275
imp 16829 89
all 16830
imp 16831 89
imp 16832 191
= 2067 1189
imp 9481 2106
imp 16835 89
imp 16836 89
imp 16834 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 8836 16851
imp 16852 89
imp 16833 16853
imp 16854 89
+ 8406 1
= 16856 275
imp 16857 89
all 16858
imp 16859 89
imp 16860 216
= 2067 1524
imp 13113 2165
imp 16863 89
imp 16864 89
imp 16862 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 8661 16879
imp 16880 89
imp 16861 16881
imp 16882 89
imp 16855 16883
imp 16828 16884
all 16885
all 16886
spec 2191 127 4714
spec 16887 17 16888
spec 16801 5 16889
spec 16706 1 16890
mp 16606 16891 4714
mp 16467 16892 4714
subst 16574 168 112 16575 16893
mp 16532 16533 16894
intro 16895
mp 16507 4714 16896
intro 16897
gen 16898
mp 16469 16473 16899
intro 16900
dne 16901
mp 16440 4714 16902
intro 16903
gen 16904
mp 16375 16406 16905
intro 16906
dne 16907
mp 16346 4714 16908
intro 16909
gen 16910
mp 196 16312 16911
intro 16912
dne 16913
mp 16170 4714 16914
intro 16915
+ 394 1
= 16917 5
imp 16918 89
all 16919
imp 16920 89
imp 16921 1625
= 8 168
imp 16923 89
all 16924
imp 16925 89
= 1769 255
= 1056 8408
imp 16928 89
all 16929
imp 16930 89
+ 8413 254
= 17 16932
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 16931 16937
imp 16938 89
imp 16939 89
imp 8405 16940
imp 16941 89
imp 16942 89
imp 386 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16951 2035
imp 16952 89
imp 16953 89
imp 16927 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16926 16968
imp 16969 89
imp 16922 16970
imp 16971 89
spec 16168 51 4714
= 16112 5
imp 16974 89
all 16975
imp 16976 89
imp 16977 1625
= 8 275
imp 16979 89
all 16980
imp 16981 89
= 1769 472
imp 16146 2035
imp 16984 89
imp 16985 89
imp 16983 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 16982 17000
imp 17001 89
imp 16978 17002
imp 17003 89
spec 1716 6 4714
subst 17004 0 1 16299 17005
mp 16972 16973 17006
intro 17007
mp 16170 4714 17008
intro 17009
mp 192 16916 17010
intro 17011
dne 17012
gen 17013
intro 17014
gen 17015
mp 16173 16310 17016
mp 2197 16110 17017
intro 17018
imp 14695 89
= 17 112
imp 17021 89
imp 5139 89
= 253 5
imp 17024 89
all 17025
imp 17026 89
imp 17023 17027
imp 858 17028
spec 210 17 4714
spec 17029 112 17030
mp 1321 17031 12112
subst 5555 17 112 4714 6501
mp 14695 4714 17033
intro 17034
mp 17022 17032 17035
imp 1954 16538
imp 1924 16550
imp 17038 89
imp 17039 89
imp 1991 17040
imp 17041 89
imp 17042 89
imp 1956 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 259 17057
imp 17058 89
imp 17037 17059
imp 17060 89
imp 1882 1316
imp 1924 1388
imp 17063 89
imp 17064 89
imp 1551 17065
imp 17066 89
imp 17067 89
imp 1889 17068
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
imp 17079 89
all 17080
imp 17081 89
imp 1887 17082
imp 17083 89
imp 17062 17084
imp 17085 89
+ 252 5
= 17087 254
imp 3076 15472
imp 3106 15645
imp 17090 89
imp 17091 89
imp 3082 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 3081 17106
imp 17107 89
imp 17089 17108
imp 17109 89
= 3072 255
imp 17111 89
all 17112
imp 17113 89
imp 17114 191
= 1056 471
imp 17116 89
all 17117
imp 17118 89
= 8940 945
imp 3106 8979
imp 17121 89
imp 17122 89
imp 17120 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17119 17137
imp 17138 89
imp 17115 17139
imp 17140 89
= 113 0
imp 11826 17142
* 59 7599
= 17144 17
imp 17145 89
imp 1156 17146
imp 17147 89
imp 17148 89
imp 6944 17149
imp 17150 89
imp 17151 89
imp 11856 17152
imp 17153 89
imp 17154 89
imp 11832 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 11831 17169
imp 17170 89
imp 17143 17171
imp 17172 89
imp 17141 17173
imp 17110 17174
imp 17088 17175
+ 255 17
= 17177 471
= 1033 472
imp 17179 89
all 17180
imp 17181 89
imp 17182 191
= 3072 508
imp 17184 89
all 17185
imp 17186 89
= 3228 1046
imp 1085 9073
imp 17189 89
imp 17190 89
imp 17188 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17187 17205
imp 17206 89
imp 17183 17207
imp 17208 89
= 11910 472
imp 17210 89
all 17211
imp 17212 89
imp 17213 216
= 3072 1032
imp 17215 89
all 17216
imp 17217 89
= 3228 1331
imp 3265 1998
imp 17220 89
imp 17221 89
imp 11940 17222
imp 17223 89
imp 17224 89
imp 17219 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
imp 17218 17239
imp 17240 89
imp 17214 17241
imp 17242 89
imp 17209 17243
imp 10021 17244
imp 17178 17245
all 17246
+ 472 17
= 17248 508
imp 9451 1316
imp 9481 2417
imp 17251 89
imp 17252 89
imp 9457 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 9456 17267
imp 17268 89
imp 17250 17269
imp 17270 89
= 6717 1032
imp 17272 89
all 17273
imp 17274 89
imp 17275 191
= 1033 912
imp 17277 89
all 17278
imp 17279 89
= 8458 1189
imp 9481 8592
imp 17282 89
imp 17283 89
imp 17281 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 17280 17298
imp 17299 89
imp 17276 17300
imp 17301 89
= 16856 1032
imp 17303 89
all 17304
imp 17305 89
imp 17306 216
= 1033 1232
imp 17308 89
all 17309
imp 17310 89
= 8458 1524
imp 8494 1998
imp 17313 89
imp 17314 89
imp 13113 17315
imp 17316 89
imp 17317 89
imp 17312 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17311 17332
imp 17333 89
imp 17307 17334
imp 17335 89
imp 17302 17336
imp 17271 17337
imp 17249 17338
all 17339
all 17340
= 1852 912
= 6820 127
imp 17343 89
all 17344
imp 17345 89
imp 17346 1316
= 128 945
imp 17348 89
all 17349
imp 17350 89
= 1515 1094
imp 9551 1857
imp 17353 89
imp 17354 89
imp 17352 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17351 17369
imp 17370 89
imp 17347 17371
imp 17372 89
= 6820 252
imp 17374 89
all 17375
imp 17376 89
imp 17377 191
= 253 945
imp 17379 89
all 17380
imp 17381 89
= 1888 1094
imp 9551 1927
imp 17384 89
imp 17385 89
imp 17383 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17382 17400
imp 17401 89
imp 17378 17402
imp 17403 89
= 12702 252
imp 17405 89
all 17406
imp 17407 89
imp 17408 216
= 253 1197
imp 17410 89
all 17411
imp 17412 89
= 1888 1095
imp 12737 2001
imp 17415 89
imp 17416 89
imp 17414 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
all 17429
imp 17430 89
imp 17413 17431
imp 17432 89
imp 17409 17433
imp 17434 89
imp 17404 17435
imp 17373 17436
imp 17342 17437
all 17438
all 17439
all 17440
spec 2029 127 4714
spec 17441 112 17442
spec 17341 1 17443
spec 17247 17 17444
spec 17176 5 17445
mp 2063 17446 4714
mp 11772 17447 4714
mp 17086 17448 4714
mp 17061 4714 17449
intro 17450
gen 17451
mp 2065 17036 17452
intro 17453
dne 17454
mp 2186 4714 17455
intro 17456
= 1 18
= 13 51
= 414 112
imp 17460 89
all 17461
imp 17462 89
imp 17463 1625
= 113 112
imp 17465 89
all 17466
imp 17467 89
= 1322 471
imp 1382 1692
imp 17470 89
imp 17471 89
imp 1224 17472
imp 17473 89
imp 17474 89
imp 17469 17475
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 17468 17489
imp 17490 89
imp 17464 17491
imp 17492 89
imp 17463 1316
imp 1224 1391
imp 17495 89
imp 17496 89
imp 17469 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17468 17511
imp 17512 89
imp 17494 17513
imp 17514 89
= 253 127
imp 17516 89
all 17517
imp 17518 89
imp 17519 2283
= 128 127
imp 17521 89
all 17522
imp 17523 89
= 1515 508
imp 1358 2294
imp 17526 89
imp 17527 89
imp 17525 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 17524 17542
imp 17543 89
imp 17520 17544
imp 17545 89
imp 17519 191
imp 1358 1578
imp 17548 89
imp 17549 89
imp 17525 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17524 17564
imp 17565 89
imp 17547 17566
imp 17567 89
imp 17568 8917
imp 17546 17569
= 1056 254
imp 17571 89
all 17572
imp 17573 89
imp 17574 1316
= 2476 254
imp 17576 89
all 17577
imp 17578 89
= 2481 912
imp 1551 2509
imp 17581 89
imp 17582 89
imp 17580 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17579 17597
imp 17598 89
imp 17575 17599
imp 17600 89
imp 17574 191
imp 1551 2623
imp 17603 89
imp 17604 89
imp 17580 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17579 17619
imp 17620 89
imp 17602 17621
imp 17622 89
imp 17623 104
imp 17601 17624
all 17625
imp 9197 1316
= 113 471
imp 17628 89
all 17629
imp 17630 89
= 1322 945
imp 3106 1391
imp 17633 89
imp 17634 89
imp 17632 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 17631 17649
imp 17650 89
imp 17627 17651
imp 17652 89
imp 9197 191
imp 3106 1416
imp 17655 89
imp 17656 89
imp 17632 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 17631 17671
imp 17672 89
imp 17654 17673
imp 17674 89
imp 17675 104
imp 17653 17676
all 17677
all 17678
spec 1442 17 4714
spec 17679 17 17680
spec 17626 5 17681
spec 17570 51 17682
subst 2315 112 17 4714 4714
mp 17515 17683 17684
spec 2056 17 4714
mp 17493 17685 17686
subst 5244 5 51 17687 5281
= 442 51
imp 1948 191
imp 1882 17690
spec 14463 168 14464
spec 17691 1 17692
subst 6694 112 17 4714 7145
spec 92 168 4714
subst 9163 17 112 17694 17695
mp 2061 17693 17696
mp 2127 17697 4714
subst 14472 1 0 17698 14523
add0 51
law 17700
subst 17689 0 1 17699 17701
subst 17459 51 5 17688 17702
refl 8
law 17704
subst 17458 8 51 17703 17705
imp 9163 1625
= 1888 127
imp 1924 1692
imp 17709 89
imp 17710 89
imp 1662 17711
imp 17712 89
imp 17713 89
imp 17708 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17027 17728
imp 17729 89
imp 17707 17730
imp 17731 89
= 275 193
subst 17733 17 112 17694 12008
spec 2056 168 4714
subst 17732 168 275 17734 17735
subst 11794 51 8 17706 17736
mp 2186 4714 17737
intro 17738
mp 17020 17457 17739
intro 17740
dne 17741
mp 2186 4714 17742
intro 17743
= 13 0
= 2 0
= 113 275
imp 17747 89
all 17748
imp 17749 89
imp 858 9702
imp 1509 17751
imp 108 3227
imp 14433 17753
all 17754
spec 125 275 4714
spec 17755 17 17756
spec 17752 168 17757
mp 1315 17758 4714
spec 102 17 4714
mp 17750 17759 17760
mp 2061 17693 17761
mp 2127 17762 4714
subst 14472 1 0 17763 14523
add0 0
law 17765
subst 17746 0 1 17764 17766
subst 17745 0 5 14469 17767
subst 17458 8 0 17768 17705
imp 11975 1767
imp 1991 1827
imp 17771 89
imp 17772 89
imp 11981 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 11980 17787
imp 17788 89
imp 17770 17789
imp 17790 89
imp 11975 17791
spec 1850 275 4714
spec 17792 168 17793
mp 2132 17794 14519
subst 11794 0 8 17769 17795
mp 2186 4714 17796
intro 17797
mp 12107 17744 17798
intro 17799
dne 17800
intro 17801
intro 17802
gen 17803
gen 17804
gen 17805
gen 17806
mp 2192 17019 17807
intro 17808
= 169 17
imp 17810 89
all 17811
imp 17812 89
imp 17813 1625
= 25 17
imp 17815 89
all 17816
imp 17817 89
= 1187 254
imp 1259 1692
imp 17820 89
imp 17821 89
imp 1794 17822
imp 17823 89
imp 17824 89
imp 17819 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17818 17839
imp 17840 89
imp 17814 17841
imp 17842 89
* 52 51
= 17844 1
= 7727 5
= 9368 17
= 1687 5
imp 17848 17493
imp 438 17849
imp 577 17850
imp 577 17851
imp 17847 17852
= 5238 112
imp 17519 1625
imp 1575 1692
imp 17856 89
imp 17857 89
imp 1358 17858
imp 17859 89
imp 17860 89
imp 17525 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17524 17875
imp 17876 89
imp 17855 17877
imp 17878 89
imp 1688 17879
imp 438 17880
imp 1505 17881
imp 14635 17882
imp 17854 17883
all 17884
= 2667 127
imp 17574 1625
imp 2506 1692
imp 17888 89
imp 17889 89
imp 1551 17890
imp 17891 89
imp 17892 89
imp 17580 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17579 17907
imp 17908 89
imp 17887 17909
imp 17910 89
imp 1688 17911
imp 438 17912
imp 1818 17913
imp 1662 17914
imp 17886 17915
all 17916
all 17917
= 3072 471
imp 17919 89
all 17920
imp 17921 89
imp 17922 1625
= 1040 471
imp 17924 89
all 17925
imp 17926 89
= 1045 945
imp 1122 1692
imp 17929 89
imp 17930 89
imp 3106 17931
imp 17932 89
imp 17933 89
imp 17928 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17927 17948
imp 17949 89
imp 17923 17950
imp 17951 89
imp 1688 17952
imp 1156 17953
imp 1259 17954
imp 1794 17955
imp 17819 17956
all 17957
all 17958
all 17959
= 1033 508
imp 17961 89
all 17962
imp 17963 89
imp 17964 1038
= 2384 508
imp 17966 89
all 17967
imp 17968 89
= 2389 1046
imp 2414 1162
imp 17971 89
imp 17972 89
imp 1085 17973
imp 17974 89
imp 17975 89
imp 17970 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17969 17990
imp 17991 89
imp 17965 17992
imp 17993 89
imp 1261 17994
imp 1156 17995
imp 1382 17996
imp 1224 17997
imp 17469 17998
all 17999
all 18000
all 18001
all 18002
= 6717 471
imp 18004 89
all 18005
imp 18006 89
imp 18007 1038
= 1040 912
imp 18009 89
all 18010
imp 18011 89
= 1045 1189
imp 9481 1165
imp 18014 89
imp 18015 89
imp 18013 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18012 18030
imp 18031 89
imp 18008 18032
imp 18033 89
imp 1261 18034
imp 1156 18035
imp 1259 18036
imp 1358 18037
imp 16352 18038
all 18039
all 18040
all 18041
all 18042
all 18043
spec 1619 5 4714
spec 18044 5 18045
spec 18003 51 18046
spec 17960 0 18047
spec 17918 1 18048
spec 17885 1 18049
spec 17853 51 18050
add0 5
law 18052
mp 17846 18051 18053
mp 994 18054 4714
mp 994 18055 4714
mp 598 18056 4714
* 10507 51
= 18058 1
= 18058 52
refl 17844
law 18061
subst 18060 52 1 10921 18062
subst 18059 52 1 10921 18063
mp 17845 18057 18064
mp 17843 4714 18065
intro 18066
gen 18067
mp 1026 14563 18068
intro 18069
dne 18070
gen 18071
mp 2057 17809 18072
intro 18073
imp 11826 16538
imp 6944 16550
imp 18076 89
imp 18077 89
imp 11856 18078
imp 18079 89
imp 18080 89
imp 11832 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 11831 18095
imp 18096 89
imp 18075 18097
imp 18098 89
imp 17213 7661
* 59 2367
= 18101 17
imp 18102 89
imp 1156 18103
imp 18104 89
imp 18105 89
imp 3265 18106
imp 18107 89
imp 18108 89
imp 11940 18109
imp 18110 89
imp 18111 89
imp 17219 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 17218 18126
imp 18127 89
imp 18100 18128
imp 18129 89
imp 17306 8394
* 59 2362
= 18132 17
imp 18133 89
imp 1156 18134
imp 18135 89
imp 18136 89
imp 8494 18137
imp 18138 89
imp 18139 89
imp 13113 18140
imp 18141 89
imp 18142 89
imp 17312 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 17311 18157
imp 18158 89
imp 18131 18159
imp 18160 89
* 255 1
* 1130 18162
* 18163 1769
= 18164 12270
s 12267
+ 18166 1
= 18167 8408
imp 18168 89
all 18169
imp 18170 89
+ 8413 12267
= 17 18172
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 18171 18177
imp 18178 89
imp 18179 89
imp 8405 18180
imp 18181 89
imp 18182 89
imp 386 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
s 12268
+ 18192 1
= 18193 2078
imp 18194 89
all 18195
imp 18196 89
+ 2083 12268
= 17 18198
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
imp 18197 18203
imp 18204 89
imp 18205 89
imp 2075 18206
imp 18207 89
imp 18208 89
imp 386 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
+ 472 255
= 18218 1032
+ 1032 472
= 18220 1232
= 414 2078
imp 18222 89
all 18223
imp 18224 89
+ 2083 112
= 17 18226
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
imp 18225 18231
imp 18232 89
imp 18233 89
imp 2075 18234
imp 18235 89
imp 18236 89
imp 386 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
* 12270 1
* 18246 1992
= 18247 12267
= 1992 0
imp 12706 18249
* 59 3315
= 18251 17
imp 18252 89
imp 1156 18253
imp 18254 89
imp 18255 89
imp 6758 18256
imp 18257 89
imp 18258 89
imp 12737 18259
imp 18260 89
imp 18261 89
imp 12713 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 12712 18276
imp 18277 89
imp 18250 18278
imp 18279 89
imp 18248 18280
imp 18245 18281
imp 12672 18282
imp 12699 18283
imp 18221 18284
+ 1232 1032
= 18286 1197
= 414 1899
imp 18288 89
all 18289
imp 18290 89
+ 1904 112
= 17 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 18291 18297
imp 18298 89
imp 18299 89
imp 1896 18300
imp 18301 89
imp 18302 89
imp 386 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
= 16545 12268
= 2456 0
imp 12772 18313
* 59 3681
= 18315 17
imp 18316 89
imp 1156 18317
imp 18318 89
imp 18319 89
imp 6862 18320
imp 18321 89
imp 18322 89
imp 12803 18323
imp 18324 89
imp 18325 89
imp 12779 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
imp 12778 18340
imp 18341 89
imp 18314 18342
imp 18343 89
imp 18312 18344
imp 18311 18345
imp 6944 18346
imp 12862 18347
imp 18287 18348
all 18349
+ 1197 1232
= 18351 1331
= 414 1966
imp 18353 89
all 18354
imp 18355 89
+ 1971 112
= 17 18357
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 18356 18362
imp 18363 89
imp 18364 89
imp 1963 18365
imp 18366 89
imp 18367 89
imp 386 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
= 2367 0
imp 12875 18377
* 59 3506
= 18379 17
imp 18380 89
imp 1156 18381
imp 18382 89
imp 18383 89
imp 7007 18384
imp 18385 89
imp 18386 89
imp 12917 18387
imp 18388 89
imp 18389 89
imp 12882 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 12881 18404
imp 18405 89
imp 18378 18406
imp 18407 89
imp 18102 18408
imp 18376 18409
imp 3265 18410
imp 11940 18411
imp 18352 18412
all 18413
all 18414
= 2362 0
imp 12989 18416
* 59 3784
= 18418 17
imp 18419 89
imp 1156 18420
imp 18421 89
imp 18422 89
imp 13057 18423
imp 18424 89
imp 18425 89
imp 13033 18426
imp 18427 89
imp 18428 89
imp 12997 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
imp 12995 18443
imp 18444 89
imp 18417 18445
imp 18446 89
imp 18133 18447
imp 1156 18448
imp 8494 18449
imp 13113 18450
imp 17312 18451
all 18452
all 18453
all 18454
imp 13125 1038
imp 13193 1162
imp 18457 89
imp 18458 89
imp 13169 18459
imp 18460 89
imp 18461 89
imp 13133 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 13131 18476
imp 18477 89
imp 18456 18478
imp 18479 89
imp 1261 18480
imp 1156 18481
imp 6758 18482
imp 12737 18483
imp 12713 18484
all 18485
all 18486
all 18487
all 18488
= 1187 1058
= 13232 471
imp 18491 89
all 18492
imp 18493 89
imp 18494 1038
= 1040 3230
imp 18496 89
all 18497
imp 18498 89
= 1045 6827
imp 13280 1165
imp 18501 89
imp 18502 89
imp 18500 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 18499 18517
imp 18518 89
imp 18495 18519
imp 18520 89
imp 1261 18521
imp 1156 18522
imp 1259 18523
imp 12803 18524
imp 18490 18525
all 18526
all 18527
all 18528
all 18529
all 18530
spec 1619 1032 4714
spec 18531 472 18532
spec 18489 1769 18533
spec 18455 255 18534
spec 18415 12270 18535
spec 18350 1130 18536
spec 18285 18162 18537
= 18220 1
+ 472 254
s 18540
+ 1032 471
s 18542
= 18543 193
refl 18541
law 18545
subst 18544 18540 508 4714 18546
+ 254 471
+ 51 18548
+ 51 18549
= 1 18543
= 18543 1
+ 18549 51
+ 51 7159
+ 18554 51
= 18555 1
+ 18548 51
+ 51 18557
+ 7159 51
+ 51 18559
= 18560 442
= 18559 1
+ 254 6387
+ 471 442
+ 51 1040
= 18564 18565
+ 508 8
+ 5 2384
= 18567 18568
all 18569
spec 34 254 4714
spec 18570 51 18571
spec 18566 471 18572
+ 254 2802
+ 471 2804
= 18575 1040
refl 18574
law 18577
subst 18576 2802 6387 6405 18578
+ 7159 1
+ 471 2384
= 18580 18581
+ 12420 1
= 18583 18567
all 18584
spec 23 254 4714
spec 18585 471 18586
spec 18582 51 18587
subst 18562 18574 18563 18579 18588
subst 18562 18563 18549 18573 18589
refl 18558
law 18591
subst 18561 18557 18549 18590 18592
+ 18554 1
+ 51 18580
= 18594 18595
spec 13488 18548 13489
spec 18596 51 18597
subst 18556 18558 18550 18593 18598
s 18549
= 1 18555
+ 18549 0
s 18602
+ 18554 0
s 18604
= 18605 193
add0 18549
law 18607
refl 18603
law 18609
subst 18606 18602 18549 18608 18610
addS 18549 0
law 18612
subst 18556 18603 18600 18611 18613
refl 18553
law 18615
subst 18601 18553 18600 18614 18616
= 18542 1
+ 6387 254
+ 10504 471
= 18620 1
+ 51 2456
+ 51 2367
= 18623 442
spec 6403 254 6404
refl 18622
law 18626
subst 18624 2456 18548 18625 18627
+ 10504 1
= 18629 6459
spec 13488 471 13489
spec 18630 254 18631
subst 18621 18622 18549 18628 18632
= 18542 10933
= 1032 1
= 1 2804
= 2804 1
= 12462 193
add0 471
law 18639
refl 10946
law 18641
subst 18638 4995 471 18640 18642
addS 471 0
law 18644
subst 18637 10946 472 18643 18645
refl 2802
law 18647
subst 18636 2802 472 18646 18648
subst 18635 2802 6387 6405 18649
refl 18540
law 18651
subst 18634 472 6387 18650 18652
subst 18618 18619 18549 18633 18653
subst 18544 18540 18549 18654 18546
subst 18552 18600 18553 18617 18655
subst 18552 18553 18550 18599 18656
subst 18551 18541 18550 18657 18546
+ 6387 6449
+ 10504 6387
= 18660 1
+ 471 6449
+ 51 18662
+ 508 6387
+ 51 18664
= 18665 442
= 18664 1
spec 6460 254 6466
subst 18667 18622 18549 18628 18668
refl 18663
law 18670
subst 18666 18662 18549 18669 18671
spec 18630 6449 18631
subst 18661 18663 18550 18672 18673
+ 6387 255
+ 10504 472
= 18676 18629
refl 18675
law 18678
subst 18677 255 6449 10959 18679
+ 1 472
= 18220 18681
refl 18218
law 18683
subst 18682 472 6387 18650 18684
subst 18539 18675 18659 18680 18685
subst 18539 18659 18550 18674 18686
subst 18539 18550 18541 18658 18687
subst 18539 18541 1032 18547 18688
mp 18219 18538 18689
mp 12672 18690 13635
* 1331 112
s 18692
+ 18693 1
= 18694 1899
imp 18695 89
all 18696
imp 18697 89
+ 1904 18692
= 17 18699
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
imp 18698 18704
imp 18705 89
imp 18706 89
imp 1896 18707
imp 18708 89
imp 18709 89
imp 386 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 12193 18718
spec 1023 471 4714
spec 18719 5 18720
mp 1382 18721 4714
mp 18217 18691 18722
spec 11683 1 11684
mp 12137 18724 4714
mp 18191 18723 18725
* 12270 1130
* 18727 1992
= 18728 1
* 5 18162
* 18730 127
* 472 18731
* 1130 1
* 18733 112
* 255 18734
+ 18732 18735
* 17 1130
* 18737 254
* 1032 18738
* 12271 127
* 472 18740
+ 18739 18741
= 18742 1
* 472 17
+ 18744 9982
* 1032 112
+ 18746 9984
* 193 112
= 18747 18748
= 1 912
= 1 18542
subst 18751 18540 508 4714 18652
refl 508
law 18753
subst 18750 508 18540 18752 18754
= 18747 1
+ 7322 7165
+ 17 18757
+ 17 18758
* 18541 17
* 18543 112
= 1 18761
= 18761 1
* 18550 17
+ 51 18554
* 18765 112
= 18766 1
* 18549 17
+ 7695 18768
* 18554 112
+ 11076 18770
= 18771 1
+ 17 18768
+ 112 18770
= 18774 113
= 18770 1
* 18548 17
+ 7695 18777
* 7159 112
+ 11076 18779
= 18780 1
+ 17 18777
+ 112 18779
= 18783 113
= 18779 1
+ 7330 5551
+ 11077 10553
= 18787 1
+ 7322 5551
+ 11024 10553
+ 11024 1
= 18790 18791
refl 18789
law 18793
subst 18792 5551 7165 10556 18794
+ 1 10553
= 18787 18796
refl 18786
law 18798
subst 18797 7330 7322 11083 18799
subst 18788 18789 18757 18795 18800
* 7159 1
+ 6690 7257
= 18802 18803
spec 12424 471 12425
spec 18804 17 18805
subst 18785 18786 18757 18801 18806
refl 18782
law 18808
subst 18784 18777 18757 18807 18809
+ 1 18779
= 18780 18811
refl 18778
law 18813
subst 18812 7695 17 11089 18814
subst 18781 18782 18758 18810 18815
* 18554 1
+ 55 18802
= 18817 18818
spec 7707 18548 7708
spec 18819 17 18820
subst 18776 18778 18758 18816 18821
refl 18773
law 18823
subst 18775 18768 18758 18822 18824
+ 1 18770
= 18771 18826
refl 18769
law 18828
subst 18827 7695 17 11089 18829
subst 18772 18773 18759 18825 18830
* 18765 1
+ 55 18817
= 18832 18833
spec 7707 18549 7708
spec 18834 17 18835
subst 18767 18769 18759 18831 18836
= 18761 10459
refl 18760
law 18839
subst 18838 18541 18550 18657 18840
subst 18763 18764 18759 18837 18841
subst 18762 18760 18759 18842 18840
+ 17 7165
+ 18844 11022
+ 112 14092
+ 18846 11025
= 18847 1
+ 7165 11022
+ 17 18849
+ 14092 11025
+ 112 18851
= 18852 113
= 18851 1
+ 7165 7322
+ 17 18855
+ 14092 11024
+ 112 18857
= 18858 113
+ 14092 1
+ 1 14092
= 18860 18861
spec 15 7165 4714
spec 18862 7322 18863
refl 18856
law 18865
subst 18859 18855 18757 18864 18866
+ 14092 113
+ 112 18860
= 18868 18869
* 127 912
+ 18871 8
+ 18871 1
+ 5 18873
= 18872 18874
all 18875
spec 34 7165 4714
spec 18876 17 18877
spec 18870 7322 18878
subst 18854 18856 18758 18867 18879
refl 18850
law 18881
subst 18853 18849 18758 18880 18882
+ 18846 1
= 18884 18869
+ 11061 1
+ 127 8
= 18886 18887
all 18888
spec 23 17 4714
spec 18889 7165 18890
spec 18885 11022 18891
subst 18848 18850 18759 18883 18892
+ 18844 9982
+ 18846 9984
= 18895 18884
refl 18894
law 18897
subst 18896 9982 11022 11104 18898
+ 1 9984
= 18747 18900
= 18746 1
* 6387 17
* 10504 112
= 18904 1
+ 7695 5551
+ 11076 10553
= 18907 1
+ 17 5551
+ 112 10553
= 18910 113
refl 18909
law 18912
subst 18911 5551 7165 10556 18913
= 18907 18796
refl 18906
law 18916
subst 18915 7695 17 11089 18917
subst 18908 18909 18844 18914 18918
spec 10586 17 10587
subst 18905 18906 18844 18919 18920
= 18746 10459
refl 18744
law 18923
subst 18922 472 6387 18650 18924
subst 18902 18903 18844 18921 18925
refl 18745
law 18927
subst 18901 18744 18844 18926 18928
subst 18756 18894 18845 18899 18929
subst 18756 18845 18759 18893 18930
subst 18756 18759 18760 18843 18931
subst 18749 18540 508 18755 18932
* 1032 1
+ 18934 18741
= 18935 18747
= 1 18738
= 3207 508
imp 9451 1038
imp 9481 17973
imp 18940 89
imp 18941 89
imp 9457 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 9456 18956
imp 18957 89
imp 18939 18958
imp 18959 89
imp 9521 12707
imp 3742 12743
imp 18962 89
imp 18963 89
imp 9551 18964
imp 18965 89
imp 18966 89
imp 9527 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 9526 18981
imp 18982 89
imp 18961 18983
imp 18984 89
= 3202 912
= 10994 112
imp 18245 18987
imp 1358 18988
imp 13524 18989
imp 18986 18990
imp 18985 18991
imp 10036 12773
imp 3990 12809
imp 18994 89
imp 18995 89
imp 9622 18996
imp 18997 89
imp 18998 89
imp 10042 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 10041 19013
imp 19014 89
imp 18993 19015
imp 19016 89
= 8434 945
= 2286 127
imp 18311 19019
imp 2506 19020
imp 13717 19021
imp 19018 19022
imp 19017 19023
all 19024
imp 10110 12876
imp 6632 12923
imp 19027 89
imp 19028 89
imp 10150 19029
imp 19030 89
imp 19031 89
imp 10116 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 10115 19046
imp 19047 89
imp 19026 19048
imp 19049 89
= 8536 1046
imp 18376 15474
imp 1122 19052
imp 1085 19053
imp 19051 19054
imp 19050 19055
all 19056
all 19057
imp 10196 12990
imp 10262 13063
imp 19060 89
imp 19061 89
imp 10238 19062
imp 19063 89
imp 19064 89
imp 10204 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 10202 19079
imp 19080 89
imp 19059 19081
imp 19082 89
imp 1156 1158
imp 2414 19084
imp 9481 19085
imp 9457 19086
imp 19083 19087
all 19088
all 19089
all 19090
imp 13820 1038
imp 13853 1162
imp 19093 89
imp 19094 89
imp 10349 19095
imp 19096 89
imp 19097 89
imp 13829 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 13827 19112
imp 19113 89
imp 19092 19114
imp 19115 89
imp 3742 1262
imp 9551 19117
imp 9527 19118
imp 19116 19119
all 19120
all 19121
all 19122
all 19123
= 13892 471
imp 19125 89
all 19126
imp 19127 89
imp 19128 1038
= 1040 1086
imp 19130 89
all 19131
imp 19132 89
= 1045 3847
imp 13938 1165
imp 19135 89
imp 19136 89
imp 19134 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 19133 19151
imp 19152 89
imp 19129 19153
imp 19154 89
= 1187 1057
imp 9622 1263
imp 19156 19157
imp 19155 19158
all 19159
all 19160
all 19161
all 19162
all 19163
spec 1272 508 4714
spec 19164 471 19165
spec 19124 127 19166
spec 19091 255 19167
spec 19058 17 19168
spec 19025 5 19169
spec 18992 18162 19170
mp 18960 19171 4714
= 3202 1
subst 18751 18540 18549 18654 18652
= 3202 2384
refl 3207
law 19176
subst 19175 255 6449 10959 19177
subst 19173 18662 18549 18669 19178
subst 19173 18549 18540 19174 19179
subst 19173 18540 508 4714 19180
mp 18938 19172 19181
mp 1358 19182 4714
mp 1382 19183 4714
mp 18191 19184 18725
refl 18731
law 19186
subst 18937 18731 17 19185 19187
* 472 1
+ 18746 19189
= 19190 18747
= 1 18740
= 18540 508
imp 17275 15472
imp 8494 15478
imp 19195 89
imp 19196 89
imp 9481 19197
imp 19198 89
imp 19199 89
imp 17281 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
all 19212
imp 19213 89
imp 17280 19214
imp 19215 89
imp 19194 19216
imp 19217 89
= 6820 1232
imp 19219 89
all 19220
imp 19221 89
imp 19222 1038
= 6717 945
imp 19224 89
all 19225
imp 19226 89
= 6722 1094
imp 6758 1162
imp 19229 89
imp 19230 89
imp 9551 19231
imp 19232 89
imp 19233 89
imp 19228 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
all 19246
imp 19247 89
imp 19227 19248
imp 19249 89
imp 19223 19250
imp 19251 89
= 18542 912
* 18246 127
= 19254 112
imp 11655 19255
imp 12672 19256
imp 13524 19257
imp 19253 19258
imp 19252 19259
= 6965 1197
imp 19261 89
all 19262
imp 19263 89
imp 19264 12707
= 6820 1046
imp 19266 89
all 19267
imp 19268 89
= 6825 1057
imp 6862 12743
imp 19271 89
imp 19272 89
imp 9622 19273
imp 19274 89
imp 19275 89
imp 19270 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19269 19290
imp 19291 89
imp 19265 19292
imp 19293 89
+ 1232 508
= 19295 945
= 1383 127
imp 12193 19297
imp 6944 19298
imp 13717 19299
imp 19296 19300
imp 19294 19301
all 19302
= 10106 1331
imp 19304 89
all 19305
imp 19306 89
imp 19307 12773
= 6965 1189
imp 19309 89
all 19310
imp 19311 89
= 6970 1086
imp 7007 12809
imp 19314 89
imp 19315 89
imp 10150 19316
imp 19317 89
imp 19318 89
imp 19313 19319
imp 19320 89
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19312 19333
imp 19334 89
imp 19308 19335
imp 19336 89
+ 1197 912
= 19338 1046
imp 13604 2287
imp 3265 19340
imp 1085 19341
imp 19339 19342
imp 19337 19343
all 19344
all 19345
= 10192 1524
imp 19347 89
all 19348
imp 19349 89
imp 19350 12876
= 10106 1094
imp 19352 89
all 19353
imp 19354 89
= 12996 1048
imp 13057 12923
imp 19357 89
imp 19358 89
imp 10238 19359
imp 19360 89
imp 19361 89
imp 19356 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 19355 19376
imp 19377 89
imp 19351 19378
imp 19379 89
imp 1156 15474
imp 8494 19381
imp 9481 19382
imp 17281 19383
imp 19380 19384
all 19385
all 19386
all 19387
= 10303 1095
imp 19389 89
all 19390
imp 19391 89
imp 19392 1038
= 10192 1057
imp 19394 89
all 19395
imp 19396 89
= 13132 3417
imp 10349 18459
imp 19399 89
imp 19400 89
imp 19398 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19397 19415
imp 19416 89
imp 19393 19417
imp 19418 89
imp 6758 1262
imp 9551 19420
imp 19228 19421
imp 19419 19422
all 19423
all 19424
all 19425
all 19426
spec 19164 472 19165
spec 19427 112 19428
spec 19388 254 19429
spec 19346 17 19430
spec 19303 1130 19431
spec 19260 1 19432
mp 19218 19433 4714
mp 19193 19434 4714
mp 1358 19435 4714
mp 18217 19436 18722
mp 12137 19437 4714
refl 18734
law 19439
subst 19192 18734 17 19438 19440
subst 19191 17 18734 19441 18928
subst 18936 17 18731 19188 19442
subst 18743 18745 12270 18933 19443
* 1 10982
* 112 254
* 5 19446
* 1 19447
* 112 7152
* 5 19449
* 1 19450
* 5 11024
* 1 19452
* 1 7320
* 1 7151
* 127 7152
* 5 19456
* 1 19457
* 127 471
* 5 19459
* 1 19460
+ 19458 19461
+ 19455 19462
+ 19454 19463
+ 19453 19464
+ 19451 19465
+ 19448 19466
+ 19445 19467
= 1 18742
+ 19451 19453
+ 19448 19470
+ 19445 19471
+ 19464 19472
* 5 7176
* 254 7189
* 17 19475
* 5 19476
+ 19477 12278
+ 19474 19478
+ 12276 19479
* 17 127
* 5 19481
* 17 19459
* 5 19483
* 127 7189
* 17 19485
* 5 19486
* 127 508
* 17 19488
* 5 19489
+ 19487 19490
+ 19484 19491
+ 19482 19492
+ 19480 19493
= 19494 1
+ 19453 19463
+ 19451 19496
+ 19448 19497
+ 19445 19498
+ 19454 19499
+ 19490 19479
+ 19487 19501
+ 19484 19502
+ 19482 19503
+ 12276 19504
= 19505 1
+ 19454 19498
+ 19445 19507
+ 12276 19503
+ 19482 19509
+ 19482 1
= 19510 19511
= 19509 1
+ 19454 19497
+ 19448 19514
+ 12276 19502
+ 19484 19516
+ 19484 1
= 19517 19518
= 19516 1
+ 19454 19496
+ 19451 19521
+ 12276 19501
+ 19487 19523
+ 19487 1
= 19524 19525
+ 19490 1
+ 12276 19527
+ 12276 1
+ 19490 19529
= 19528 19530
+ 12297 8
+ 5 12299
= 19532 19533
all 19534
spec 34 19454 4714
spec 19535 19453 19536
spec 19531 19463 19537
refl 19522
law 19539
subst 19526 19521 19465 19538 19540
+ 12276 19525
+ 19487 19529
= 19542 19543
spec 19535 19451 19536
spec 19544 19496 19545
subst 19520 19522 19466 19541 19546
refl 19515
law 19548
subst 19519 19514 19466 19547 19549
+ 12276 19518
+ 19484 19529
= 19551 19552
spec 19535 19448 19536
spec 19553 19497 19554
subst 19513 19515 19467 19550 19555
refl 19508
law 19557
subst 19512 19507 19467 19556 19558
+ 12276 19511
+ 19482 19529
= 19560 19561
spec 19535 19445 19536
spec 19562 19498 19563
subst 19506 19508 19468 19559 19564
+ 19463 19472
+ 19454 19566
+ 19479 19493
+ 12276 19568
= 19569 19529
= 19568 1
+ 19453 19462
+ 19451 19572
+ 19448 19573
+ 19445 19574
+ 19455 19575
+ 19490 19478
+ 19487 19577
+ 19484 19578
+ 19482 19579
+ 19474 19580
= 19581 1
+ 19455 19574
+ 19445 19583
+ 19474 19579
+ 19482 19585
= 19586 19511
= 19585 1
+ 19455 19573
+ 19448 19589
+ 19474 19578
+ 19484 19591
= 19592 19518
= 19591 1
+ 19455 19572
+ 19451 19595
+ 19474 19577
+ 19487 19597
= 19598 19525
+ 19474 19527
+ 19474 1
+ 19490 19601
= 19600 19602
* 112 7189
* 17 19604
+ 19605 8
+ 19605 1
+ 5 19607
= 19606 19608
all 19609
spec 34 19455 4714
spec 19610 19453 19611
spec 19603 19462 19612
refl 19596
law 19614
subst 19599 19595 19496 19613 19615
+ 19474 19525
+ 19487 19601
= 19617 19618
spec 19610 19451 19611
spec 19619 19572 19620
subst 19594 19596 19497 19616 19621
refl 19590
law 19623
subst 19593 19589 19497 19622 19624
+ 19474 19518
+ 19484 19601
= 19626 19627
spec 19610 19448 19611
spec 19628 19573 19629
subst 19588 19590 19498 19625 19630
refl 19584
law 19632
subst 19587 19583 19498 19631 19633
+ 19474 19511
+ 19482 19601
= 19635 19636
spec 19610 19445 19611
spec 19637 19574 19638
subst 19582 19584 19499 19634 19639
+ 19462 19472
+ 19455 19641
+ 19478 19493
+ 19474 19643
= 19644 19601
= 19643 1
+ 19453 19461
+ 19451 19647
+ 19448 19648
+ 19445 19649
+ 19458 19650
+ 19490 12278
+ 19487 19652
+ 19484 19653
+ 19482 19654
+ 19477 19655
= 19656 1
+ 19458 19649
+ 19445 19658
+ 19477 19654
+ 19482 19660
= 19661 19511
= 19660 1
+ 19458 19648
+ 19448 19664
+ 19477 19653
+ 19484 19666
= 19667 19518
= 19666 1
+ 19458 19647
+ 19451 19670
+ 19477 19652
+ 19487 19672
= 19673 19525
+ 19477 19527
+ 19477 1
+ 19490 19676
= 19675 19677
* 508 912
* 471 19679
* 112 19680
* 17 19681
+ 19682 8
+ 19682 1
+ 5 19684
= 19683 19685
all 19686
spec 34 19458 4714
spec 19687 19453 19688
spec 19678 19461 19689
refl 19671
law 19691
subst 19674 19670 19572 19690 19692
+ 19477 19525
+ 19487 19676
= 19694 19695
spec 19687 19451 19688
spec 19696 19647 19697
subst 19669 19671 19573 19693 19698
refl 19665
law 19700
subst 19668 19664 19573 19699 19701
+ 19477 19518
+ 19484 19676
= 19703 19704
spec 19687 19448 19688
spec 19705 19648 19706
subst 19663 19665 19574 19702 19707
refl 19659
law 19709
subst 19662 19658 19574 19708 19710
+ 19477 19511
+ 19482 19676
= 19712 19713
spec 19687 19445 19688
spec 19714 19649 19715
subst 19657 19659 19575 19711 19716
+ 19461 19472
+ 19458 19718
+ 12278 19493
+ 19477 19720
= 19721 19676
= 19720 1
+ 19461 19471
+ 19445 19724
+ 12278 19492
+ 19482 19726
= 19727 19511
= 19726 1
+ 19461 19470
+ 19448 19730
+ 12278 19491
+ 19484 19732
= 19733 19518
= 19732 1
+ 19461 19453
+ 19451 19736
+ 12278 19490
+ 19487 19738
= 19739 19525
+ 12278 1
+ 1 12278
= 19741 19742
spec 15 19461 4714
spec 19743 19453 19744
refl 19737
law 19746
subst 19740 19736 19647 19745 19747
+ 12278 19525
+ 19487 19741
= 19749 19750
* 112 12285
* 17 19752
+ 19753 8
+ 19753 1
+ 5 19755
= 19754 19756
all 19757
spec 34 19461 4714
spec 19758 19451 19759
spec 19751 19453 19760
subst 19735 19737 19648 19748 19761
refl 19731
law 19763
subst 19734 19730 19648 19762 19764
+ 12278 19518
+ 19484 19741
= 19766 19767
spec 19758 19448 19759
spec 19768 19470 19769
subst 19729 19731 19649 19765 19770
refl 19725
law 19772
subst 19728 19724 19649 19771 19773
+ 12278 19511
+ 19482 19741
= 19775 19776
spec 19758 19445 19759
spec 19777 19471 19778
subst 19723 19725 19650 19774 19779
refl 19719
law 19781
subst 19722 19718 19650 19780 19782
+ 19478 1
+ 19477 19741
= 19784 19785
+ 19682 5
+ 19787 1
= 19788 19683
all 19789
spec 23 19458 4714
spec 19790 19461 19791
spec 19786 19472 19792
subst 19646 19719 19651 19783 19793
subst 19646 19651 19575 19717 19794
refl 19642
law 19796
subst 19645 19641 19575 19795 19797
+ 19479 1
+ 19474 19784
= 19799 19800
+ 19605 5
+ 19802 1
= 19803 19606
all 19804
spec 23 19455 4714
spec 19805 19462 19806
spec 19801 19472 19807
subst 19571 19642 19576 19798 19808
subst 19571 19576 19499 19640 19809
refl 19567
law 19811
subst 19570 19566 19499 19810 19812
+ 19480 1
+ 12276 19799
= 19814 19815
+ 12297 5
+ 19817 1
= 19818 19532
all 19819
spec 23 19454 4714
spec 19820 19463 19821
spec 19816 19472 19822
subst 19495 19567 19500 19813 19823
subst 19495 19500 19468 19565 19824
+ 19464 18735
+ 19480 18741
= 19827 19814
= 18741 1
+ 19445 19453
* 6449 19830
+ 19482 19490
* 6387 19832
= 19833 1
+ 19448 19451
+ 19830 19835
+ 19484 19487
+ 19832 19837
= 19838 1
+ 19453 19835
+ 19445 19840
+ 19490 19837
+ 19482 19842
= 19843 19511
= 19842 1
+ 19453 19451
+ 19448 19846
+ 19490 19487
+ 19484 19848
= 19849 19518
+ 1 19490
= 19527 19851
spec 15 19453 4714
spec 19852 19451 19853
refl 19847
law 19855
subst 19850 19846 19470 19854 19856
+ 19490 19518
+ 19484 19527
= 19858 19859
* 254 912
* 112 19861
* 17 19862
+ 19863 8
+ 19863 1
+ 5 19865
= 19864 19866
all 19867
spec 34 19453 4714
spec 19868 19448 19869
spec 19860 19451 19870
subst 19845 19847 19471 19857 19871
refl 19841
law 19873
subst 19844 19840 19471 19872 19874
+ 19832 1
+ 19482 19527
= 19876 19877
* 17 19446
+ 19879 5
+ 19880 1
+ 19879 8
= 19881 19882
all 19883
spec 23 19445 4714
spec 19884 19453 19885
spec 19878 19835 19886
subst 19839 19841 19472 19875 19887
* 51 19830
* 254 19830
+ 19889 19890
* 51 19832
* 471 19832
+ 19892 19893
= 19894 1
+ 19830 19890
+ 19832 19893
= 19897 19876
= 19893 1
* 254 19445
* 254 19453
+ 19900 19901
* 471 19482
* 471 19490
+ 19903 19904
= 19905 1
+ 19448 19901
+ 19484 19904
= 19908 19518
= 19904 1
* 254 19452
* 1 19911
* 471 19489
* 5 19913
= 19914 59
= 19913 1
* 254 11024
* 5 19917
* 471 19488
* 17 19919
= 19920 70
= 19919 1
* 19446 471
* 19459 1
* 127 6690
= 19924 19925
* 4358 1
* 254 59
= 19927 19928
all 19929
spec 86 112 4714
spec 19930 254 19931
spec 19926 471 19932
* 5544 471
* 5546 508
= 19935 7258
spec 7372 112 7373
refl 19934
law 19938
subst 19936 5544 19446 19937 19939
= 1 19935
* 5546 1
* 471 10493
= 19942 19943
spec 7464 112 7465
spec 19944 471 19945
subst 19941 19934 19917 19946 19939
subst 19922 19934 19923 19940 19947
subst 19922 19923 19449 19933 19948
refl 19918
law 19950
subst 19921 19917 19449 19949 19951
* 7161 11024
spec 7448 11024 7449
* 4358 11024
* 5551 19488
* 1 19488
= 19956 19957
refl 19955
law 19959
subst 19958 4358 7161 7374 19960
= 1 19956
spec 7460 11024 7466
subst 19962 19955 19911 19963 19960
subst 19916 19955 19953 19961 19964
subst 19916 19953 19918 19954 19965
subst 19916 19918 19450 19952 19966
refl 19912
law 19968
subst 19915 19911 19450 19967 19969
* 7333 19452
* 7265 1
* 5 6690
= 19972 19973
spec 85 254 10991
spec 19974 19452 19975
* 7324 19452
* 7273 19489
* 1 19489
= 19978 19979
refl 19977
law 19981
subst 19980 7324 7333 11038 19982
= 1 19978
spec 7464 1 7465
spec 7346 19452 19985
subst 19984 19977 19901 19986 19982
subst 19910 19977 19971 19983 19987
subst 19910 19971 19912 19976 19988
subst 19910 19912 19451 19970 19989
refl 19907
law 19991
subst 19909 19901 19451 19990 19992
+ 1 19904
= 19905 19994
= 19903 1
* 254 10982
* 1 19997
* 471 19481
* 5 19999
= 20000 59
= 19999 1
* 5 5544
* 17 5546
= 20004 70
refl 20003
law 20006
subst 20005 5544 19446 19937 20007
* 7161 112
spec 7448 112 7449
* 4358 112
* 5551 127
= 20012 12067
refl 20011
law 20014
subst 20013 4358 7161 7374 20015
= 1 20012
spec 7460 112 7466
subst 20017 20011 19997 20018 20015
subst 20002 20011 20009 20016 20019
subst 20002 20009 20003 20010 20020
subst 20002 20003 19447 20008 20021
refl 19998
law 20023
subst 20001 19997 19447 20022 20024
* 7333 10982
spec 19974 10982 19975
* 7324 10982
* 7273 19481
* 1 19481
= 20029 20030
refl 20028
law 20032
subst 20031 7324 7333 11038 20033
= 1 20029
spec 7346 10982 19985
subst 20035 20028 19900 20036 20033
subst 19996 20028 20026 20034 20037
subst 19996 20026 19998 20027 20038
subst 19996 19998 19448 20025 20039
refl 19902
law 20041
subst 19995 19900 19448 20040 20042
subst 19906 19907 19835 19993 20043
* 471 19511
+ 19903 6690
= 20045 20046
spec 7501 19445 7502
spec 20047 19453 20048
subst 19899 19902 19835 20044 20049
refl 19896
law 20051
subst 19898 19890 19835 20050 20052
+ 1 19893
= 19894 20054
= 19892 1
* 51 19445
* 51 19453
+ 20057 20058
* 51 19482
* 51 19490
+ 20060 20061
= 20062 1
+ 19445 20058
+ 19482 20061
= 20065 19511
spec 56 19453 4714
refl 20064
law 20068
subst 20066 20058 19453 20067 20069
+ 1 20061
= 20062 20071
spec 56 19445 4714
refl 20059
law 20074
subst 20072 20057 19445 20073 20075
subst 20063 20064 19830 20070 20076
* 51 19511
+ 20060 55
= 20078 20079
* 51 8
+ 372 55
= 20081 20082
all 20083
spec 74 51 4714
spec 20084 19445 20085
spec 20080 19453 20086
subst 20056 20059 19830 20077 20087
refl 19891
law 20089
subst 20055 19889 19830 20088 20090
subst 19895 19896 19836 20053 20091
spec 11096 19830 11097
subst 19834 19891 19836 20092 20093
subst 19834 19836 19472 19888 20094
* 6449 18734
* 6387 18740
= 20097 11094
= 18740 1
* 1 7265
+ 64 20100
* 20101 112
* 12486 127
= 20103 1
* 64 112
* 20100 112
+ 20105 20106
* 7696 127
* 12302 127
+ 20108 20109
= 20110 1
+ 19445 20106
+ 19482 20109
= 20113 19511
= 20109 1
* 7265 112
* 1 20116
* 7267 127
* 5 20118
= 20119 59
= 20118 1
* 5 11077
* 508 127
* 17 20123
= 20124 70
spec 7259 112 7260
refl 20122
law 20127
subst 20125 11077 11024 20126 20128
spec 7270 112 7271
subst 20121 20122 19452 20129 20130
refl 20117
law 20132
subst 20120 20116 19452 20131 20133
* 12302 1
* 5 7268
= 20135 20136
spec 85 7265 10991
spec 20137 112 20138
subst 20115 20117 19453 20134 20139
refl 20112
law 20141
subst 20114 20106 19453 20140 20142
+ 1 20109
= 20110 20144
* 7696 1
* 5 70
= 20146 20147
spec 85 5 10991
spec 20148 112 20149
refl 20107
law 20151
subst 20145 20105 19445 20150 20152
subst 20111 20112 19830 20143 20153
* 12486 1
+ 20146 20135
= 20155 20156
+ 10445 5
* 20158 1
+ 10451 59
= 20159 20160
all 20161
spec 80 64 4714
spec 20162 20100 20163
spec 20157 112 20164
subst 20104 20107 19830 20154 20165
= 18740 12067
= 12271 1
* 10434 1
= 12555 1
+ 59 19972
= 12560 1
+ 64 19972
+ 7696 1
= 12564 20174
= 12559 1
* 5 7224
= 12568 1
* 64 471
spec 20148 471 20149
= 12573 7258
= 70 7587
spec 66 5 4714
spec 20182 1 20183
refl 2286
law 20185
subst 20181 59 64 20184 20186
= 1 12573
spec 7217 1 7218
spec 84 471 20189
subst 20188 2286 20177 20190 20186
subst 20178 2286 20179 20187 20191
subst 20178 20179 20100 20180 20192
= 12584 70
spec 7259 1 7260
refl 19973
law 20196
subst 20194 6690 7224 20195 20197
spec 7270 1 7271
subst 20176 19973 20177 20198 20199
subst 20176 20177 20100 20193 20200
refl 20173
law 20202
subst 20175 19972 20100 20201 20203
+ 1 12559
= 12560 20205
refl 20171
law 20207
subst 20206 59 64 20184 20208
subst 20172 20173 20101 20204 20209
* 10436 1
+ 70 7268
= 20211 20212
* 135 1
+ 615 59
= 20214 20215
all 20216
spec 80 5 4714
spec 20217 7265 20218
spec 20213 1 20219
subst 20170 20171 20101 20210 20220
= 12271 64
= 12270 1
= 12270 7587
refl 1130
law 20225
subst 20224 472 6387 18650 20226
subst 20223 10618 10434 10637 20227
refl 18733
law 20229
subst 20222 1130 10434 20228 20230
subst 20168 20169 20101 20221 20231
subst 20167 18733 20101 20232 19440
subst 20099 20102 19830 20166 20233
refl 20096
law 20235
subst 20098 18734 19830 20234 20236
* 1 18740
= 18741 20238
refl 18735
law 20240
subst 20239 255 6449 10959 20241
subst 19829 20096 19831 20237 20242
subst 19829 19831 19472 20095 20243
refl 19826
law 20245
subst 19828 18735 19472 20244 20246
+ 1 18741
= 18742 20248
= 18739 1
+ 19454 19455
* 6387 20251
+ 12276 19474
* 10504 20253
= 20254 1
+ 20251 19462
+ 20253 1
+ 12276 19601
= 20257 20258
spec 19820 19455 19821
spec 20259 19462 20260
* 51 20251
* 471 20251
+ 20262 20263
* 51 20253
* 508 20253
+ 20265 20266
= 20267 1
+ 20251 20263
+ 20253 20266
= 20270 20257
= 20266 1
+ 19461 19458
spec 19743 19458 19744
* 471 19454
* 471 19455
+ 20275 20276
* 508 12276
* 508 19474
+ 20278 20279
= 20280 1
+ 19461 20276
+ 12278 20279
= 20283 19741
= 20279 1
* 471 7151
* 1 20286
* 508 7176
* 5 20288
= 20289 59
= 20288 1
* 471 7150
* 5 20292
* 508 7152
* 17 20294
= 20295 70
= 20294 1
* 127 7252
* 254 7254
= 20299 7324
refl 20298
law 20301
subst 20300 7252 7152 7261 20302
* 19459 254
* 7154 1
* 254 7257
= 20305 20306
spec 7347 471 7348
spec 20307 254 20308
* 5546 254
* 7195 471
= 20311 7224
spec 7259 127 7260
refl 20310
law 20314
subst 20312 5546 19459 20313 20315
= 1 20311
* 7195 1
* 508 7324
= 20318 20319
spec 7290 127 7291
spec 20320 254 20321
subst 20317 20310 20292 20322 20315
subst 20297 20310 20304 20316 20323
subst 20297 20304 20298 20309 20324
subst 20297 20298 19456 20303 20325
refl 20293
law 20327
subst 20296 20292 19456 20326 20328
* 7265 7150
spec 7270 7150 7271
* 7273 7150
* 7275 7152
* 1 7152
= 20333 20334
refl 20332
law 20336
subst 20335 7273 7265 7278 20337
= 1 20333
spec 7285 7150 7292
subst 20339 20332 20286 20340 20337
subst 20291 20332 20330 20338 20341
subst 20291 20330 20293 20331 20342
subst 20291 20293 19457 20329 20343
refl 20287
law 20345
subst 20290 20286 19457 20344 20346
* 7224 7151
* 7208 1
* 5 7257
= 20349 20350
spec 85 471 10991
spec 20351 7151 20352
* 6690 7151
* 6674 7176
* 1 7176
= 20355 20356
refl 20354
law 20358
subst 20357 6690 7224 20195 20359
= 1 20355
spec 7290 1 7291
spec 7463 7151 20362
subst 20361 20354 20276 20363 20359
subst 20285 20354 20348 20360 20364
subst 20285 20348 20287 20353 20365
subst 20285 20287 19458 20347 20366
refl 20282
law 20368
subst 20284 20276 19458 20367 20369
+ 1 20279
= 20280 20371
= 20278 1
* 471 7320
* 1 20374
* 508 7322
* 5 20376
= 20377 59
= 20376 1
* 5 5546
= 12508 70
refl 20380
law 20382
subst 20381 5546 19459 20313 20383
* 7265 127
spec 7270 127 7271
* 7273 127
* 7275 254
= 20388 7333
refl 20387
law 20390
subst 20389 7273 7265 7278 20391
= 1 20388
spec 7285 127 7292
subst 20393 20387 20374 20394 20391
subst 20379 20387 20385 20392 20395
subst 20379 20385 20380 20386 20396
subst 20379 20380 19460 20384 20397
refl 20375
law 20399
subst 20378 20374 19460 20398 20400
* 7224 7320
spec 20351 7320 20352
* 6690 7320
* 6674 7322
= 20405 10970
refl 20404
law 20407
subst 20406 6690 7224 20195 20408
= 1 20405
spec 7463 7320 20362
subst 20410 20404 20275 20411 20408
subst 20373 20404 20402 20409 20412
subst 20373 20402 20375 20403 20413
subst 20373 20375 19461 20401 20414
refl 20277
law 20416
subst 20372 20275 19461 20415 20417
subst 20281 20282 20273 20370 20418
* 508 19529
+ 20278 7257
= 20420 20421
* 912 8
+ 7286 7200
= 20423 20424
all 20425
spec 74 471 4714
spec 20426 19454 20427
spec 20422 19455 20428
subst 20272 20277 20273 20419 20429
subst 20272 20273 19462 20274 20430
refl 20269
law 20432
subst 20271 20263 19462 20431 20433
+ 1 20266
= 20267 20435
= 20265 1
* 51 19454
* 51 19455
+ 20438 20439
* 51 12276
* 51 19474
+ 20441 20442
= 20443 1
+ 19454 20439
+ 12276 20442
= 20446 19529
spec 56 19455 4714
refl 20445
law 20449
subst 20447 20439 19455 20448 20450
+ 1 20442
= 20443 20452
spec 56 19454 4714
refl 20440
law 20455
subst 20453 20438 19454 20454 20456
subst 20444 20445 20251 20451 20457
* 51 19529
+ 20441 55
= 20459 20460
spec 20084 19454 20085
spec 20461 19455 20462
subst 20437 20440 20251 20458 20463
refl 20264
law 20465
subst 20436 20262 20251 20464 20466
subst 20268 20269 20256 20434 20467
spec 10586 20251 10587
subst 20255 20264 20256 20468 20469
subst 20255 20256 19464 20261 20470
* 6387 18731
* 10504 18738
= 20473 10584
= 18738 1
* 1 7161
+ 64 20476
* 20477 127
* 10431 254
= 20479 1
* 64 127
* 20476 127
+ 20481 20482
* 10430 254
+ 12491 20484
= 20485 1
+ 19454 20482
+ 12276 20484
= 20488 19529
= 20484 1
* 1 7520
* 7165 254
* 5 20492
= 20493 59
= 20492 1
subst 20495 7513 7151 7519 7521
refl 20491
law 20497
subst 20494 7520 7151 20496 20498
* 10430 1
* 5 7446
= 20500 20501
spec 85 7161 10991
spec 20502 127 20503
subst 20490 20491 19455 20499 20504
refl 20487
law 20506
subst 20489 20482 19455 20505 20507
+ 1 20484
= 20485 20509
spec 20148 127 20149
refl 20483
law 20512
subst 20510 20481 19454 20511 20513
subst 20486 20487 20251 20508 20514
* 10431 1
+ 20146 20500
= 20516 20517
spec 20162 20476 20163
spec 20518 127 20519
subst 20480 20483 20251 20515 20520
= 18738 7333
= 18737 1
* 5 10914
= 10435 1
* 5 7333
+ 59 20526
= 10440 1
+ 64 20526
= 10444 20174
= 10439 1
* 64 254
spec 20148 254 20149
= 10456 7224
refl 1383
law 20535
subst 20534 59 64 20184 20536
= 1 10456
spec 84 254 20189
subst 20538 1383 20526 20539 20536
subst 20531 1383 20532 20537 20540
subst 20531 20532 20476 20533 20541
refl 20529
law 20543
subst 20530 20526 20476 20542 20544
+ 1 10439
= 10440 20546
refl 20527
law 20548
subst 20547 59 64 20184 20549
subst 20528 20529 20477 20545 20550
spec 10523 1 10524
spec 72 7333 20552
subst 20525 20527 20477 20551 20553
= 18737 70
= 1130 1
* 6449 1
= 10618 1
+ 55 7324
= 10621 1
+ 1 7324
= 10624 8
refl 20561
law 20563
subst 20562 7324 7333 11038 20564
+ 1 7273
= 10621 20566
spec 56 1 4714
refl 20559
law 20569
subst 20567 55 1 20568 20570
subst 20560 20561 10914 20565 20571
spec 11096 1 11097
subst 20558 20559 10914 20572 20573
= 1130 64
refl 18162
law 20576
subst 20575 255 6449 10959 20577
subst 20556 20557 10914 20574 20578
refl 18730
law 20580
subst 20555 18162 10914 20579 20581
subst 20523 20524 20477 20554 20582
subst 20522 18730 20477 20583 19187
subst 20475 20478 20251 20521 20584
refl 20472
law 20586
subst 20474 18731 20251 20585 20587
* 1 18738
= 18739 20589
refl 18732
law 20591
subst 20590 472 6387 18650 20592
subst 20250 20472 20252 20588 20593
subst 20250 20252 19464 20471 20594
refl 18736
law 20596
subst 20249 18732 19464 20595 20597
subst 18743 19826 19473 20247 20598
subst 18743 19473 19468 19825 20599
subst 19469 18736 19468 20600 20597
* 1 7153
+ 20602 20100
+ 20476 20603
+ 64 20604
* 20605 8752
* 5 7190
+ 20607 12302
+ 10430 20608
+ 7696 20609
+ 127 254
* 20610 20611
= 20612 1
+ 19445 19454
+ 20614 19498
+ 19482 12276
+ 20616 19503
= 20617 1
+ 20616 1
= 20619 19561
spec 19884 19454 19885
spec 20620 19498 20621
subst 20618 19508 19468 19559 20622
* 64 8752
* 20604 8752
+ 20624 20625
* 7696 20611
* 20609 20611
+ 20627 20628
= 20629 1
+ 20614 20625
+ 20616 20628
= 20632 20619
= 20628 1
+ 19448 19455
+ 20635 19573
+ 19484 19474
+ 20637 19578
= 20638 1
+ 20637 1
= 20640 19627
* 112 7154
* 17 20642
+ 20643 5
+ 20644 1
+ 20643 8
= 20645 20646
all 20647
spec 23 19448 4714
spec 20648 19455 20649
spec 20641 19573 20650
subst 20639 19590 19498 19625 20651
* 20476 8752
* 20603 8752
+ 20653 20654
* 10430 20611
* 20608 20611
+ 20656 20657
= 20658 1
+ 20635 20654
+ 20637 20657
= 20661 20640
= 20657 1
+ 19451 19458
+ 20664 19647
+ 19487 19477
+ 20666 19652
= 20667 1
+ 20666 1
= 20669 19695
* 254 19679
* 112 20671
* 17 20672
+ 20673 5
+ 20674 1
+ 20673 8
= 20675 20676
all 20677
spec 23 19451 4714
spec 20678 19458 20679
spec 20670 19647 20680
subst 20668 19671 19573 19693 20681
* 20602 8752
* 20100 8752
+ 20683 20684
* 20607 20611
* 12302 20611
+ 20686 20687
= 20688 1
+ 20664 20684
+ 20666 20687
= 20691 20669
= 20687 1
* 20100 127
+ 20106 20694
+ 20109 12492
= 20696 1
+ 19453 20694
+ 19490 12492
= 20699 19527
= 12492 1
* 1 20385
= 12503 59
= 12502 1
subst 20704 20380 19460 20384 20386
refl 20702
law 20706
subst 20703 20385 19460 20705 20707
spec 20137 127 20138
subst 20701 20702 19461 20708 20709
refl 20698
law 20711
subst 20700 20694 19461 20710 20712
+ 1 12492
= 20696 20714
refl 20695
law 20716
subst 20715 20106 19453 20140 20717
subst 20697 20698 19647 20713 20718
* 12302 128
+ 20109 20135
= 20720 20721
* 12305 8
* 12305 5
+ 20724 12523
= 20723 20725
all 20726
spec 74 20100 4714
spec 20727 112 20728
spec 20722 127 20729
subst 20693 20695 19647 20719 20730
refl 20690
law 20732
subst 20692 20684 19647 20731 20733
+ 1 20687
= 20688 20735
= 20686 1
* 20602 112
* 20602 127
+ 20738 20739
* 20607 127
* 20607 254
+ 20741 20742
= 20743 1
+ 19451 20739
+ 19487 20742
= 20746 19525
= 20742 1
* 7153 127
* 1 20749
* 7190 254
* 5 20751
= 20752 59
= 20751 1
* 7152 127
* 5 20755
* 7189 254
* 17 20757
= 20758 70
= 20757 1
* 254 19459
* 471 7154
= 20762 1
* 7150 471
* 7152 1
* 254 6690
= 20765 20766
spec 7347 254 7348
spec 20767 471 20768
* 7512 471
* 7252 508
= 20771 7258
refl 20770
law 20773
subst 20772 7512 7150 7516 20774
= 1 20771
* 7252 1
* 471 7324
= 20777 20778
spec 7464 127 7465
spec 20779 471 20780
subst 20776 20770 20761 20781 20774
subst 20763 20770 20764 20775 20782
subst 20763 20764 19456 20769 20783
* 254 5546
* 471 7195
= 20786 6690
refl 20785
law 20788
subst 20787 5546 19459 20313 20789
* 7189 1
* 471 7257
= 20791 20792
spec 7464 471 7465
spec 20793 127 20794
subst 20760 20785 20761 20790 20795
subst 20760 20761 19456 20784 20796
refl 20756
law 20798
subst 20759 20755 19456 20797 20799
* 7190 1
* 17 20791
= 20801 20802
spec 7217 7152 7218
spec 20803 127 20804
subst 20754 20756 19457 20800 20805
refl 20750
law 20807
subst 20753 20749 19457 20806 20808
* 20607 1
* 5 20801
= 20810 20811
spec 85 7153 10991
spec 20812 127 20813
subst 20748 20750 19458 20809 20814
refl 20745
law 20816
subst 20747 20739 19458 20815 20817
+ 1 20742
= 20743 20819
= 20741 1
* 7153 112
* 1 20822
* 7190 127
* 5 20824
= 20825 59
= 20824 1
* 7152 112
* 5 20828
* 7189 127
* 17 20830
= 20831 70
= 20830 1
* 254 11077
* 471 20123
= 20835 6690
refl 20834
law 20837
subst 20836 11077 11024 20126 20838
spec 20793 112 20794
subst 20833 20834 19917 20839 20840
subst 20833 19917 19449 19949 20841
refl 20829
law 20843
subst 20832 20828 19449 20842 20844
spec 20803 112 20804
subst 20827 20829 19450 20845 20846
refl 20823
law 20848
subst 20826 20822 19450 20847 20849
spec 20812 112 20813
subst 20821 20823 19451 20850 20851
refl 20740
law 20853
subst 20820 20738 19451 20852 20854
subst 20744 20745 20664 20818 20855
* 20607 128
+ 20741 20810
= 20857 20858
* 112 19679
* 17 20860
* 20861 8
* 20861 5
* 20861 1
+ 20863 20864
= 20862 20865
all 20866
spec 74 20602 4714
spec 20867 112 20868
spec 20859 127 20869
subst 20737 20740 20664 20856 20870
refl 20685
law 20872
subst 20736 20683 20664 20871 20873
subst 20689 20690 20665 20734 20874
* 20608 1
+ 20810 20135
= 20876 20877
+ 20861 5
* 20879 1
+ 20864 59
= 20880 20881
all 20882
spec 80 20602 4714
spec 20883 20100 20884
spec 20878 8752 20885
subst 20663 20685 20665 20875 20886
subst 20663 20665 19573 20682 20887
refl 20660
law 20889
subst 20662 20654 19573 20888 20890
+ 1 20657
= 20658 20892
= 20656 1
* 20476 112
+ 20895 20482
* 10430 127
+ 20897 20484
= 20898 1
+ 19448 20482
+ 19484 20484
= 20901 19518
refl 20900
law 20903
subst 20902 20482 19455 20505 20904
= 20898 20509
= 20897 1
* 1 20009
* 7165 127
* 5 20909
= 20910 59
= 20909 1
subst 20912 20003 19447 20008 20010
refl 20908
law 20914
subst 20911 20009 19447 20913 20915
spec 20502 112 20503
subst 20907 20908 19448 20916 20917
refl 20896
law 20919
subst 20906 20895 19448 20918 20920
subst 20899 20900 20635 20905 20921
* 10430 128
+ 20897 20500
= 20923 20924
* 14093 8
* 14093 5
* 14093 1
+ 20927 20928
= 20926 20929
all 20930
spec 74 20476 4714
spec 20931 112 20932
spec 20925 127 20933
subst 20894 20896 20635 20922 20934
refl 20655
law 20936
subst 20893 20653 20635 20935 20937
subst 20659 20660 20636 20891 20938
* 20609 1
+ 20500 20876
= 20940 20941
+ 14093 5
* 20943 1
+ 20928 59
= 20944 20945
all 20946
spec 80 20476 4714
spec 20947 20603 20948
spec 20942 8752 20949
subst 20634 20655 20636 20939 20950
subst 20634 20636 19498 20652 20951
refl 20631
law 20953
subst 20633 20625 19498 20952 20954
+ 1 20628
= 20629 20956
= 20627 1
+ 20105 20481
+ 20108 12491
= 20960 1
+ 19445 20481
+ 19482 12491
= 20963 19511
refl 20962
law 20965
subst 20964 20481 19454 20511 20966
+ 1 12491
= 20960 20968
refl 20959
law 20970
subst 20969 20105 19445 20150 20971
subst 20961 20962 20614 20967 20972
* 7696 128
+ 20108 20146
= 20974 20975
* 10445 8
* 10445 5
+ 20978 10451
= 20977 20979
all 20980
spec 74 64 4714
spec 20981 112 20982
spec 20976 127 20983
subst 20958 20959 20614 20973 20984
refl 20626
law 20986
subst 20957 20624 20614 20985 20987
subst 20630 20631 20615 20955 20988
* 20610 1
+ 20146 20940
= 20990 20991
spec 20162 20604 20163
spec 20992 8752 20993
subst 20613 20626 20615 20989 20994
subst 20613 20615 19468 20623 20995
* 20605 1769
* 20610 1992
= 20998 20990
refl 20997
law 21000
subst 20999 1769 8752 8760 21001
* 1 1992
= 18728 21003
= 18727 1
* 10434 10914
* 10436 10434
= 21007 1
+ 20477 20603
+ 10431 1
+ 10430 1
+ 7696 21011
= 21010 21012
+ 20158 1
+ 10445 8
= 21014 21015
all 21016
spec 23 64 4714
spec 21017 20476 21018
spec 21013 20603 21019
* 7265 10914
+ 20524 21021
* 7267 10434
+ 10435 21023
= 21024 1
+ 20477 21021
+ 10431 21023
= 21027 21010
= 21023 1
+ 20100 20602
+ 12302 1
+ 1 12302
= 21031 21032
spec 15 20100 4714
spec 21033 20602 21034
* 7265 7333
+ 19972 21036
* 7267 7265
+ 12559 21038
= 21039 1
+ 20100 21036
+ 12302 21038
= 21042 21031
= 21038 1
* 5 20334
* 5 7189
* 17 21046
= 21047 1
* 64 7152
spec 20148 7152 20149
* 59 7152
* 69 7189
* 1 7189
= 21052 21053
refl 21051
law 21055
subst 21054 59 64 20184 21056
= 1 21052
spec 84 7152 20189
subst 21058 21051 21045 21059 21056
subst 21048 21051 21049 21057 21060
subst 21048 21049 20602 21050 21061
* 471 7333
* 5 21063
* 508 7265
* 17 21065
= 21066 70
= 21065 1
* 1 7252
* 5 7254
= 21070 59
refl 21069
law 21072
subst 21071 7252 7152 7261 21073
* 7224 254
spec 20351 254 20352
* 6690 254
* 6674 471
= 21078 7224
refl 21077
law 21080
subst 21079 6690 7224 20195 21081
= 1 21078
spec 7463 254 20362
subst 21083 21077 21063 21084 21081
subst 21068 21077 21075 21082 21085
subst 21068 21075 21069 21076 21086
subst 21068 21069 20334 21074 21087
refl 21064
law 21089
subst 21067 21063 20334 21088 21090
spec 7270 7333 7271
subst 21044 21064 21045 21091 21092
subst 21044 21045 20602 21062 21093
refl 21041
law 21095
subst 21043 21036 20602 21094 21096
+ 1 21038
= 21039 21098
refl 21037
law 21100
subst 21099 19972 20100 20201 21101
subst 21040 21041 21030 21097 21102
* 7267 8
+ 12559 7268
= 21104 21105
* 12304 8
* 12304 5
+ 21108 12514
= 21107 21109
all 21110
spec 74 7265 4714
spec 21111 1 21112
spec 21106 7333 21113
subst 21029 21037 21030 21103 21114
subst 21029 21030 20603 21035 21115
refl 21026
law 21117
subst 21028 21021 20603 21116 21118
+ 1 21023
= 21024 21120
refl 21022
law 21122
subst 21121 20524 20477 20554 21123
subst 21025 21026 21009 21119 21124
spec 20213 10914 20219
subst 21008 21022 21009 21125 21126
subst 21008 21009 20605 21020 21127
* 10434 18162
* 10436 1130
= 21130 20211
refl 21129
law 21132
subst 21131 18162 10914 20579 21133
* 1 1130
= 18727 21135
refl 18163
law 21137
subst 21136 1130 10434 20228 21138
subst 21005 21129 21006 21134 21139
subst 21005 21006 20605 21128 21140
refl 18164
law 21142
subst 21004 18163 20605 21141 21143
subst 18729 20997 20606 21002 21144
subst 18729 20606 19468 20996 21145
subst 18729 19468 18736 20601 21146
subst 18729 18736 12270 19444 21147
mp 18165 18726 21148
mp 18161 4714 21149
intro 21150
gen 21151
mp 12139 12140 21152
intro 21153
dne 21154
mp 18130 4714 21155
intro 21156
gen 21157
mp 12139 12140 21158
intro 21159
dne 21160
mp 18099 4714 21161
intro 21162
gen 21163
mp 12139 12140 21164
intro 21165
dne 21166
intro 21167
intro 21168
intro 21169
gen 21170
gen 21171
gen 21172
gen 21173
gen 21174
mp 2030 18074 21175
intro 21176
intro 16266
mp 1768 4714 21178
spec 181 5 4714
= 414 5
imp 21181 89
all 21182
imp 21183 89
imp 108 21184
imp 1277 21185
imp 108 17027
imp 16350 21187
all 21188
spec 125 6 4714
spec 21189 1 21190
spec 21186 5 21191
mp 186 21192 4714
mp 204 21193 4714
mp 17813 21180 21194
intro 21195
dne 21196
intro 21197
mp 1845 21179 21198
intro 21199
intro 21200
gen 21201
gen 21202
mp 1851 21177 21203
intro 21204
* 51 51
spec 56 51 4714
imp 390 1625
= 2 17
imp 21209 89
all 21210
imp 21211 89
= 1627 254
imp 1794 1695
imp 21214 89
imp 21215 89
imp 21213 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
all 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
imp 21212 21230
imp 21231 89
imp 21208 21232
imp 21233 89
= 1056 0
imp 21235 89
all 21236
imp 21237 89
imp 21238 191
= 2 254
imp 21240 89
all 21241
imp 21242 89
= 1627 912
imp 1551 1730
imp 21245 89
imp 21246 89
imp 21244 21247
imp 21248 89
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 21243 21261
imp 21262 89
imp 21239 21263
imp 21264 89
imp 21265 2599
imp 21266 89
imp 21267 89
imp 1686 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
= 5 55
imp 14979 21277
imp 598 21278
imp 21276 21279
= 3072 0
imp 21281 89
all 21282
imp 21283 89
imp 21284 191
= 2 471
imp 21286 89
all 21287
imp 21288 89
= 1627 945
imp 3106 1730
imp 21291 89
imp 21292 89
imp 21290 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
imp 21289 21307
imp 21308 89
imp 21285 21309
imp 21310 89
imp 21311 1470
imp 21312 89
imp 21313 89
imp 1686 21314
imp 21315 89
imp 21316 89
all 21317
imp 21318 89
imp 21319 89
all 21320
imp 21321 89
imp 1751 1600
imp 1686 21323
imp 21322 21324
all 21325
= 1033 0
imp 21327 89
all 21328
imp 21329 89
imp 21330 191
= 2 508
imp 21332 89
all 21333
imp 21334 89
= 1627 1046
imp 1085 1730
imp 21337 89
imp 21338 89
imp 21336 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
all 21351
imp 21352 89
imp 21335 21353
imp 21354 89
imp 21331 21355
imp 21356 89
imp 21357 1470
imp 21358 89
imp 21359 89
imp 1686 21360
imp 21361 89
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
imp 21265 1600
imp 1686 21369
imp 21368 21370
all 21371
all 21372
imp 18007 191
imp 9481 1447
imp 21375 89
imp 21376 89
imp 18013 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
all 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 18012 21391
imp 21392 89
imp 21374 21393
imp 21394 89
imp 21395 1470
imp 21396 89
imp 21397 89
imp 1259 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 16610 191
imp 3106 1578
imp 21408 89
imp 21409 89
imp 16616 21410
imp 21411 89
imp 21412 89
all 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 16615 21424
imp 21425 89
imp 21407 21426
imp 21427 89
imp 21428 1600
imp 1505 21429
imp 21406 21430
all 21431
all 21432
all 21433
spec 1607 5 4714
spec 21434 0 21435
spec 21373 1 21436
spec 21326 51 21437
spec 21280 51 21438
mp 1763 21439 4714
mp 598 21440 4714
spec 1716 5 4714
mp 21234 21441 21442
subst 104 21206 51 21207 21443
intro 21444
gen 21445
gen 21446
mp 1766 21205 21447
intro 21448
* 55 51
= 21450 1
+ 0 5
= 21452 5
+ 0 17
= 21454 17
= 21450 5
imp 14952 1625
imp 1224 1695
imp 21458 89
imp 21459 89
imp 14958 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
all 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
imp 14957 21474
imp 21475 89
imp 21457 21476
imp 21477 89
imp 21456 21478
imp 542 21479
imp 598 21480
imp 577 21481
imp 21455 21482
= 1627 112
imp 1721 1625
imp 1358 1695
imp 21486 89
imp 21487 89
imp 1727 21488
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
imp 21499 89
all 21500
imp 21501 89
imp 1726 21502
imp 21503 89
imp 21485 21504
imp 21505 89
imp 1688 21506
imp 1156 21507
imp 1686 21508
imp 14635 21509
imp 21484 21510
all 21511
+ 0 127
= 21513 127
imp 21238 1625
imp 1551 1695
imp 21516 89
imp 21517 89
imp 21244 21518
imp 21519 89
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
all 21524
imp 21525 89
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
all 21530
imp 21531 89
imp 21243 21532
imp 21533 89
imp 21515 21534
imp 21535 89
imp 1688 21536
imp 12222 21537
imp 1686 21538
imp 1662 21539
imp 21514 21540
all 21541
all 21542
imp 21284 1625
imp 3106 1695
imp 21545 89
imp 21546 89
imp 21290 21547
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
imp 21289 21561
imp 21562 89
imp 21544 21563
imp 21564 89
imp 1688 21565
imp 1156 21566
imp 1686 21567
imp 1794 21568
imp 21213 21569
all 21570
all 21571
all 21572
imp 21330 1038
imp 1686 1162
imp 21575 89
imp 21576 89
imp 1085 21577
imp 21578 89
imp 21579 89
imp 21336 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21335 21594
imp 21595 89
imp 21574 21596
imp 21597 89
imp 1261 21598
imp 1156 21599
imp 1686 21600
imp 1224 21601
imp 14958 21602
all 21603
all 21604
all 21605
all 21606
spec 18044 0 18045
spec 21607 51 21608
spec 21573 5 21609
spec 21543 1 21610
spec 21512 51 21611
spec 21483 1 21612
spec 3 5 4714
mp 21453 21613 21614
mp 994 21615 4714
mp 598 21616 4714
mp 994 21617 4714
* 372 51
= 21619 1
= 21619 52
refl 21450
law 21622
subst 21621 55 1 20568 21623
subst 21620 52 1 10921 21624
mp 21451 21618 21625
mp 21234 4714 21626
intro 21627
gen 21628
mp 1026 14563 21629
intro 21630
dne 21631
gen 21632
mp 1717 21449 21633
intro 21634
spec 181 471 4714
imp 2388 6721
imp 9451 21637
= 6820 17
imp 21639 89
all 21640
imp 21641 89
imp 108 6824
imp 21642 21643
all 21644
spec 125 472 4714
spec 21645 254 21646
spec 21638 471 21647
mp 1037 21648 4714
spec 1042 112 4714
mp 1188 21650 4714
intro 21651
mp 1044 21649 21652
mp 17964 21636 21653
intro 21654
dne 21655
intro 21656
mp 1039 4714 21657
= 3386 945
imp 11655 15475
imp 21660 89
imp 21661 89
imp 2506 21662
imp 21663 89
imp 21664 89
imp 3106 21665
imp 21666 89
imp 21667 89
imp 21659 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
spec 1180 112 4714
= 3392 912
= 1033 1526
imp 21682 89
all 21683
imp 21684 89
+ 1531 508
= 17 21686
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
imp 21685 21691
imp 21692 89
imp 21693 89
imp 1523 21694
imp 21695 89
imp 21696 89
imp 386 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
imp 19019 89
imp 12137 21706
imp 21707 89
imp 21708 89
imp 1575 21709
imp 21710 89
imp 21711 89
imp 21705 21712
imp 21713 89
imp 21714 89
imp 21681 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
all 21721
imp 21722 89
spec 21677 17 4714
= 5548 508
= 3072 1333
imp 21726 89
all 21727
imp 21728 89
+ 1338 471
= 17 21730
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
imp 21729 21735
imp 21736 89
imp 21737 89
imp 1330 21738
imp 21739 89
imp 21740 89
imp 386 21741
imp 21742 89
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
all 21747
imp 21748 89
imp 18987 89
imp 12222 21750
imp 21751 89
imp 21752 89
imp 1224 21753
imp 21754 89
imp 21755 89
imp 21749 21756
imp 21757 89
imp 21758 89
imp 21725 21759
imp 21760 89
imp 21761 89
all 21762
imp 21763 89
spec 21721 5 4714
spec 21762 1 4714
mp 1188 4714 4714
mp 1224 4714 4714
mp 1156 4714 4714
mp 1261 21769 4714
intro 21770
mp 1281 15610 21771
intro 21772
mp 1284 21768 21773
intro 21774
mp 1287 21767 21775
intro 21776
mp 1290 21766 21777
intro 21778
mp 21764 21765 21779
intro 21780
mp 21723 21724 21781
intro 21782
mp 21679 21680 21783
intro 21784
intro 21785
mp 1183 21658 21786
intro 21787
intro 21788
intro 21789
intro 21790
intro 21791
intro 21792
gen 21793
gen 21794
gen 21795
gen 21796
gen 21797
gen 21798
gen 21799
mp 1620 21635 21800
intro 21801
imp 1037 2283
imp 1122 2291
imp 21804 89
imp 21805 89
imp 1085 21806
imp 21807 89
imp 21808 89
imp 1047 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 1044 21823
imp 21824 89
imp 21803 21825
imp 21826 89
imp 9502 104
imp 17271 21828
imp 9572 104
imp 10726 21830
all 21831
imp 10804 191
imp 9622 1416
imp 21834 89
imp 21835 89
imp 10810 21836
imp 21837 89
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 10809 21850
imp 21851 89
imp 21833 21852
imp 21853 89
imp 21854 104
imp 10831 21855
all 21856
all 21857
spec 1442 471 4714
spec 21858 254 21859
spec 21832 1 21860
spec 21829 17 21861
mp 1468 21862 4714
mp 21827 21863 4714
subst 14472 1 17 21864 14523
subst 15471 17 1 21865 15581
subst 15435 112 5 15470 21866
subst 9981 59 671 21867 4714
intro 21868
mp 1471 4714 15588
intro 21870
dne 21871
mp 1469 21869 21872
intro 21873
mp 1468 4714 4714
intro 21875
intro 21876
mp 1471 4714 21877
intro 21878
dne 21879
mp 1468 21874 21880
intro 21881
mp 1472 4714 4714
intro 21883
intro 21884
mp 1474 4714 21885
intro 21886
dne 21887
mp 1472 21882 21888
intro 21889
mp 1474 4714 15612
intro 21891
dne 21892
mp 1259 21890 21893
intro 21894
mp 1475 21895 4714
mp 15433 4714 21896
intro 21897
gen 21898
mp 1477 4714 21899
intro 21900
dne 21901
mp 15432 4714 21902
intro 21903
gen 21904
mp 1480 4714 21905
intro 21906
dne 21907
intro 21908
intro 21909
intro 21910
gen 21911
gen 21912
gen 21913
gen 21914
gen 21915
mp 1608 21802 21916
intro 21917
= 127 112
= 254 127
= 471 254
* 471 193
* 254 193
= 21922 21923
* 508 193
= 21925 21922
= 508 471
imp 21926 21927
* 912 193
= 21929 221
= 912 5
imp 21930 21931
all 21932
spec 229 471 4714
spec 21933 254 21934
spec 21928 1 21935
= 7257 6690
* 508 671
= 21938 1
* 254 69
* 69 254
* 671 471
= 21942 1
* 471 671
= 1 21944
= 21944 1
= 21944 6690
refl 21940
law 21948
subst 21947 69 7696 10462 21949
subst 21946 12289 12276 12412 21950
subst 21945 21940 12276 21951 21949
= 21942 7224
refl 21941
law 21954
subst 21953 69 7696 10462 21955
subst 21943 12491 12276 12534 21956
subst 21943 12276 21940 21952 21957
= 1 21942
* 615 471
= 21960 127
imp 12137 21961
imp 13524 21962
imp 13717 21963
imp 13693 21964
imp 19017 21965
= 12977 254
imp 11655 21967
imp 1122 21968
imp 13775 21969
imp 13751 21970
imp 19050 21971
all 21972
imp 2414 13114
imp 9481 21974
imp 13809 21975
imp 19083 21976
all 21977
all 21978
imp 13820 13126
imp 13853 13199
imp 21981 89
imp 21982 89
imp 10349 21983
imp 21984 89
imp 21985 89
imp 13829 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 13827 22000
imp 22001 89
imp 21980 22002
imp 22003 89
imp 3742 13224
imp 9551 22005
imp 9527 22006
imp 22004 22007
all 22008
all 22009
all 22010
spec 13994 254 14071
spec 22011 127 22012
spec 21979 112 22013
spec 21973 17 22014
spec 21966 5 22015
mp 18985 22016 4714
mp 13642 22017 4714
mp 13524 22018 4714
mp 1358 22019 4714
mp 1818 22020 4714
subst 21959 21941 112 22021 21955
subst 14696 21941 21940 21958 22022
subst 14203 112 21940 22023 14081
subst 10466 10456 10430 14204 10464
= 21938 7257
* 471 69
refl 22027
law 22028
subst 22026 69 7696 10462 22029
subst 21939 10542 10430 10573 22030
subst 21939 10430 10456 22025 22031
subst 21939 10456 21940 22024 22032
subst 21937 69 193 4714 22033
mp 21924 21936 22034
mp 21921 4714 22035
intro 22036
gen 22037
mp 12152 12235 22038
intro 22039
dne 22040
mp 21920 4714 22041
intro 22042
gen 22043
mp 9816 9817 22044
intro 22045
dne 22046
mp 21919 4714 22047
intro 22048
gen 22049
mp 12139 12140 22050
intro 22051
dne 22052
mp 14695 4714 22053
intro 22054
gen 22055
mp 12139 12140 22056
intro 22057
dne 22058
mp 37 4714 22059
intro 22060
gen 22061
mp 1320 12112 22062
intro 22063
dne 22064
mp 104 4714 22065
intro 22066
spec 14429 1 14465
mp 1315 22068 4714
mp 1437 22069 4714
subst 14472 1 0 22070 14523
subst 8917 0 1 22071 14468
mp 104 4714 22072
intro 22073
mp 12107 22067 22074
intro 22075
dne 22076
intro 22077
intro 22078
gen 22079
gen 22080
gen 22081
gen 22082
mp 1443 21918 22083
intro 22084
mp 1278 4714 4714
intro 22086
intro 22087
mp 1305 4714 22088
intro 22089
dne 22090
mp 1277 22091 4714
intro 22092
intro 22093
gen 22094
gen 22095
gen 22096
mp 1311 22085 22097
intro 22098
mp 1183 4714 4714
intro 22100
intro 22101
mp 1185 4714 22102
intro 22103
dne 22104
mp 1044 22105 21652
= 21941 112
= 21942 127
* 15434 508
= 22109 254
* 7512 912
= 22111 471
* 7252 945
= 22113 1
= 1 508
= 6820 1060
imp 22116 89
all 22117
imp 22118 89
+ 1065 945
= 17 22120
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 22119 22125
imp 22126 89
imp 22127 89
imp 1055 22128
imp 22129 89
imp 22130 89
imp 386 22131
imp 22132 89
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
= 6965 3717
imp 22140 89
all 22141
imp 22142 89
+ 3722 1046
= 17 22144
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
imp 22143 22149
imp 22150 89
imp 22151 89
imp 3715 22152
imp 22153 89
imp 22154 89
imp 386 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
= 414 3717
imp 22164 89
all 22165
imp 22166 89
+ 3722 112
= 17 22168
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
imp 22167 22173
imp 22174 89
imp 22175 89
imp 3715 22176
imp 22177 89
imp 22178 89
imp 386 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
= 508 1
imp 22187 22188
imp 22163 22189
= 414 3965
imp 22191 89
all 22192
imp 22193 89
+ 3970 112
= 17 22195
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 22194 22200
imp 22201 89
imp 22202 89
imp 3962 22203
imp 22204 89
imp 22205 89
imp 386 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 22214 104
imp 3990 22215
all 22216
spec 581 1046 4714
spec 22217 471 22218
spec 22190 17 22219
mp 22139 22220 4714
mp 1085 22221 4714
refl 471
law 22223
subst 22115 471 17 22222 22224
* 7333 945
= 22226 112
= 1 471
= 6717 1097
imp 22229 89
all 22230
imp 22231 89
+ 1102 912
= 17 22233
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 22232 22238
imp 22239 89
imp 22240 89
imp 1093 22241
imp 22242 89
imp 22243 89
imp 386 22244
imp 22245 89
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
= 414 1060
imp 22253 89
all 22254
imp 22255 89
+ 1065 112
= 17 22257
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
imp 22256 22262
imp 22263 89
imp 22264 89
imp 1055 22265
imp 22266 89
imp 22267 89
imp 386 22268
imp 22269 89
imp 22270 89
all 22271
imp 22272 89
imp 22273 89
all 22274
imp 22275 89
= 471 1
imp 22276 22277
imp 22139 22278
imp 22187 104
imp 3742 22280
all 22281
spec 581 945 4714
spec 22282 254 22283
spec 22279 5 22284
mp 22252 22285 4714
mp 1122 22286 4714
refl 254
law 22288
subst 22228 254 5 22287 22289
* 70 945
= 22291 112
= 1 254
= 1033 1333
imp 22294 89
all 22295
imp 22296 89
+ 1338 508
= 17 22298
imp 22299 89
all 22300
imp 22301 89
imp 22302 89
imp 22297 22303
imp 22304 89
imp 22305 89
imp 1330 22306
imp 22307 89
imp 22308 89
imp 386 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
all 22315
imp 22316 89
= 6717 1526
imp 22318 89
all 22319
imp 22320 89
+ 1531 912
= 17 22322
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
imp 22321 22327
imp 22328 89
imp 22329 89
imp 1523 22330
imp 22331 89
imp 22332 89
imp 386 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 13604 9981
imp 22341 22342
imp 13548 104
imp 1122 22344
all 22345
spec 581 508 4714
spec 22346 127 22347
spec 22343 1 22348
mp 22317 22349 4714
= 253 11604
imp 22351 89
all 22352
imp 22353 89
+ 11609 127
= 17 22355
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
imp 22354 22360
imp 22361 89
imp 22362 89
imp 11603 22363
imp 22364 89
imp 22365 89
imp 386 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
= 1045 3357
= 8361 7387
= 127 912
imp 22376 22377
= 6471 13
= 254 5
imp 22379 22380
all 22381
spec 46 112 4714
spec 22382 508 22383
spec 22378 945 22384
= 4612 1
= 1 5397
refl 3357
law 22388
subst 22387 3357 1046 4714 22389
subst 22386 1046 3357 22390 4714
mp 22375 22385 22391
subst 22374 112 508 22392 4714
mp 12193 22350 22393
refl 127
law 22395
subst 22293 127 1 22394 22396
subst 22292 1 127 22397 4714
subst 22227 5 254 22290 22398
subst 22114 17 471 22225 22399
intro 22400
mp 1158 4714 4714
intro 22402
intro 22403
mp 1160 4714 22404
intro 22405
dne 22406
mp 1158 22401 22407
intro 22408
intro 21769
intro 22410
mp 1160 4714 22411
intro 22412
dne 22413
mp 1156 22409 22414
intro 22415
mp 1161 4714 4714
intro 22417
intro 22418
mp 1163 4714 22419
intro 22420
dne 22421
mp 1161 22416 22422
intro 22423
mp 1122 4714 4714
intro 22425
intro 22426
mp 1163 4714 22427
intro 22428
dne 22429
mp 1122 22424 22430
intro 22431
mp 1164 4714 4714
intro 22433
intro 22434
mp 1166 4714 22435
intro 22436
dne 22437
mp 1164 22432 22438
intro 22439
mp 1085 4714 4714
intro 22441
intro 22442
mp 1166 4714 22443
intro 22444
dne 22445
mp 1085 22440 22446
intro 22447
mp 1167 4714 4714
intro 22449
intro 22450
mp 1169 4714 22451
intro 22452
dne 22453
mp 1167 22448 22454
intro 22455
mp 1047 4714 4714
intro 22457
intro 22458
mp 1169 4714 22459
intro 22460
dne 22461
mp 1047 22456 22462
intro 22463
mp 1170 22464 4714
mp 22112 4714 22465
intro 22466
gen 22467
mp 1172 4714 22468
intro 22469
dne 22470
mp 22110 4714 22471
intro 22472
gen 22473
mp 1175 4714 22474
intro 22475
dne 22476
mp 22108 4714 22477
intro 22478
gen 22479
mp 1178 4714 22480
intro 22481
dne 22482
mp 22107 4714 22483
intro 22484
gen 22485
mp 1181 22106 22486
intro 22487
dne 22488
intro 22489
intro 22490
intro 22491
intro 22492
intro 22493
gen 22494
gen 22495
gen 22496
gen 22497
gen 22498
gen 22499
gen 22500
mp 1273 22099 22501
intro 22502
imp 507 606
all 22504
imp 1030 22505
all 22506
imp 438 606
all 22508
ind 1030
spec 440 1 4714
mp 438 22511 4714
subst 14472 1 51 22512 14523
spec 446 0 4714
subst 606 51 1 22513 22514
intro 22515
gen 22516
mp 22509 22510 22517
= 169 1032
imp 22519 89
all 22520
imp 22521 89
imp 22522 410
all 22523
all 22524
* 1949 5
s 22526
= 414 22527
imp 22528 89
all 22529
imp 22530 89
* 1 22527
+ 22532 112
= 17 22533
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
imp 22531 22538
imp 22539 89
imp 22540 89
imp 22525 22541
imp 22542 89
imp 22543 89
imp 386 22544
imp 22545 89
imp 22546 89
all 22547
imp 22548 89
imp 22549 89
all 22550
imp 22551 89
= 5 280
imp 22553 89
imp 1156 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 22552 22559
spec 552 5 4714
spec 22560 1 22561
mp 507 22562 4714
subst 5244 5 543 4714 5281
= 442 275
imp 22565 89
all 22566
imp 22567 89
= 442 252
imp 22569 89
all 22570
imp 22571 89
= 442 260
imp 22573 89
all 22574
imp 22575 89
imp 606 22576
imp 22572 22577
spec 613 168 4714
spec 22578 1 22579
mp 22568 22580 9164
imp 1156 606
spec 22582 1 4714
mp 542 22583 4714
mp 606 22581 22584
subst 606 543 5 22564 22585
intro 22586
mp 544 4714 4714
intro 22588
intro 22589
mp 546 4714 22590
intro 22591
dne 22592
mp 544 22587 22593
intro 22594
mp 542 4714 4714
intro 22596
intro 22597
mp 546 4714 22598
intro 22599
dne 22600
mp 542 22595 22601
intro 22602
mp 547 22603 4714
mp 602 4714 22604
intro 22605
gen 22606
mp 549 22563 22607
intro 22608
dne 22609
intro 22610
gen 22611
intro 22612
gen 22613
mp 22507 22518 22614
mp 1031 22503 22615
intro 22616
imp 507 89
all 22618
imp 22619 89
imp 1027 22620
all 22621
imp 438 89
all 22623
imp 22624 89
ind 1027
spec 22623 51 4714
mp 598 22627 4714
intro 22628
mp 22625 22626 22629
imp 22552 89
all 22631
imp 22632 89
spec 22631 58 4714
s 12141
+ 22635 1
= 22636 22527
imp 22637 89
all 22638
imp 22639 89
+ 22532 12141
= 17 22641
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 22640 22646
imp 22647 89
imp 22648 89
imp 22525 22649
imp 22650 89
imp 22651 89
imp 386 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 542 22660
spec 1023 5 4714
spec 22661 1 22662
mp 994 22663 4714
mp 1021 22634 22664
intro 22665
mp 22633 4714 22666
intro 22667
gen 22668
mp 1026 4714 22669
intro 22670
dne 22671
intro 22672
gen 22673
mp 22622 22630 22674
mp 1028 22617 22675
intro 22676
* 255 127
s 22678
+ 22679 1
= 22680 22527
imp 22681 89
all 22682
imp 22683 89
+ 22532 22678
= 17 22685
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 22684 22690
imp 22691 89
imp 22692 89
imp 22525 22693
imp 22694 89
imp 22695 89
imp 386 22696
imp 22697 89
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
all 22702
imp 22703 89
= 169 1232
imp 22705 89
all 22706
imp 22707 89
imp 22708 410
all 22709
all 22710
* 472 254
s 22712
+ 22713 1
* 11821 5
s 22715
= 22714 22716
imp 22717 89
all 22718
imp 22719 89
* 1 22716
+ 22721 22712
= 17 22722
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
imp 22720 22727
imp 22728 89
imp 22729 89
imp 22711 22730
imp 22731 89
imp 22732 89
imp 386 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
all 22739
imp 22740 89
= 7 695
imp 22742 89
all 22743
imp 22744 89
* 1 695
+ 22746 5
= 471 22747
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
imp 22745 22752
imp 22753 89
imp 22754 321
imp 22708 22755
all 22756
all 22757
imp 22758 89
imp 22729 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
= 414 3176
imp 22767 89
all 22768
imp 22769 89
+ 3181 112
= 17 22771
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
imp 22770 22776
imp 22777 89
imp 825 321
imp 3170 22779
all 22780
all 22781
imp 22782 89
imp 22778 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
* 275 17
= 945 914
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
imp 911 22797
imp 22798 89
imp 22799 321
imp 905 22800
all 22801
all 22802
imp 22803 89
imp 901 22804
imp 22805 89
imp 22806 89
all 22807
imp 22808 89
imp 22809 89
all 22810
imp 22811 89
all 22812
all 22813
spec 937 5 4714
spec 22814 1 22815
spec 935 275 22816
spec 22791 22792 22817
* 1032 471
s 22819
+ 22820 1
= 22821 3176
imp 22822 89
all 22823
imp 22824 89
+ 3181 22819
= 17 22826
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
imp 22825 22831
imp 22832 89
imp 22833 89
imp 3173 22834
imp 22835 89
imp 22836 89
imp 386 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
* 1232 508
s 22846
+ 22847 1
= 22848 8408
imp 22849 89
all 22850
imp 22851 89
+ 8413 22846
= 17 22853
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 22852 22858
imp 22859 89
imp 22860 89
imp 8405 22861
imp 22862 89
imp 22863 89
imp 386 22864
imp 22865 89
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
all 22870
imp 22871 89
= 112 379
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 377 22877
imp 22878 89
= 254 314
imp 22880 89
all 22881
imp 22882 89
imp 22883 89
imp 312 22884
imp 22885 89
= 254 402
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
imp 400 22891
imp 22892 89
imp 22886 22893
imp 3170 22894
all 22895
all 22896
= 112 22826
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
imp 22825 22902
imp 22903 89
imp 22904 89
imp 22897 22905
imp 22906 89
imp 22907 89
imp 22879 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
spec 22870 5 4714
spec 22911 1 4714
s 11076
= 371 22916
imp 22917 89
all 22918
imp 22919 89
* 1 22916
+ 22921 51
= 127 22922
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
imp 22920 22927
imp 22928 89
= 442 472
imp 22930 89
all 22931
imp 22932 89
= 442 1032
imp 22934 89
all 22935
imp 22936 89
* 51 127
s 22938
= 7 22939
imp 22940 89
all 22941
imp 22942 89
* 1 22939
+ 22944 5
= 254 22945
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 22943 22950
imp 22951 89
s 7695
= 7 22953
imp 22954 89
all 22955
imp 22956 89
* 1 22953
+ 22958 5
= 112 22959
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
imp 22957 22964
imp 22965 89
imp 22952 22966
imp 22937 22967
spec 22757 0 4714
spec 22968 51 22969
spec 446 254 4714
mp 22933 22970 22971
mp 22929 22972 4714
mp 386 4714 22973
= 5 508
imp 22975 89
* 394 254
s 22977
= 393 22978
imp 22979 89
all 22980
imp 22981 89
* 1 22978
+ 22983 391
= 471 22984
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
imp 22982 22989
imp 22990 89
= 16917 1232
imp 22992 89
all 22993
imp 22994 89
= 16112 1197
imp 22996 89
all 22997
imp 22998 89
* 16111 471
s 23000
= 7 23001
imp 23002 89
all 23003
imp 23004 89
* 1 23001
+ 23006 5
= 508 23007
imp 23008 89
all 23009
imp 23010 89
imp 23011 89
imp 23005 23012
imp 23013 89
* 16111 127
s 23015
= 7 23016
imp 23017 89
all 23018
imp 23019 89
* 1 23016
+ 23021 5
= 254 23022
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
imp 23020 23027
imp 23028 89
imp 23014 23029
imp 22999 23030
imp 921 22754
imp 8402 23032
all 23033
spec 23034 6 4714
spec 23031 58 23035
= 16112 6
imp 23037 89
all 23038
imp 23039 89
imp 21184 23040
spec 175 6 4714
spec 23041 508 23042
mp 1126 23043 4714
mp 22995 23036 23044
= 414 945
imp 23046 89
all 23047
imp 23048 89
* 275 471
s 23050
= 7 23051
imp 23052 89
all 23053
imp 23054 89
* 1 23051
+ 23056 5
= 508 23057
imp 23058 89
all 23059
imp 23060 89
imp 23061 89
imp 23055 23062
imp 23063 89
+ 11604 1
= 23065 23001
imp 23066 89
all 23067
imp 23068 89
+ 23006 2779
= 508 23070
imp 23071 89
all 23072
imp 23073 89
imp 23074 89
imp 23069 23075
imp 23076 89
imp 23064 23077
imp 23049 23078
* 394 508
s 23080
= 393 23081
imp 23082 89
all 23083
imp 23084 89
* 1 23081
+ 23086 391
= 912 23087
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
imp 23085 23092
imp 23093 89
imp 921 23094
imp 1228 23095
all 23096
spec 23097 5 4714
spec 23079 1 23098
mp 1126 23099 4714
all 23034
imp 2072 955
all 23102
all 23103
= 414 1197
imp 23105 89
all 23106
imp 23107 89
imp 362 23064
imp 23108 23109
imp 23104 23110
* 168 945
s 23112
= 7 23113
imp 23114 89
all 23115
imp 23116 89
* 1 23113
+ 23118 5
= 1046 23119
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
imp 23117 23124
imp 23125 89
imp 23126 921
imp 1893 23127
all 23128
all 23129
imp 22754 921
imp 8402 23131
imp 23130 23132
all 23133
* 168 1046
s 23135
= 7 23136
imp 23137 89
all 23138
imp 23139 89
* 1 23136
+ 23141 5
= 1189 23142
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
imp 23140 23147
imp 23148 89
imp 23149 954
imp 810 23150
all 23151
all 23152
imp 825 954
imp 962 23154
imp 23153 23155
all 23156
all 23157
* 168 1189
s 23159
= 7 23160
imp 23161 89
all 23162
imp 23163 89
* 1 23160
+ 23165 5
= 1094 23166
imp 23167 89
all 23168
imp 23169 89
imp 23170 89
imp 23164 23171
imp 23172 89
= 1046 818
imp 23174 89
all 23175
imp 23176 89
imp 23177 89
imp 816 23178
imp 23179 89
imp 23173 23180
imp 810 23181
all 23182
all 23183
= 912 866
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
imp 864 23189
imp 23190 89
imp 23191 23126
imp 962 23192
imp 23184 23193
all 23194
all 23195
all 23196
* 168 1094
s 23198
= 7 23199
imp 23200 89
all 23201
imp 23202 89
* 1 23199
+ 23204 5
= 1057 23205
imp 23206 89
all 23207
imp 23208 89
imp 23209 89
imp 23203 23210
imp 23211 89
imp 23212 825
imp 810 23213
all 23214
all 23215
imp 969 23149
imp 962 23217
imp 23216 23218
all 23219
all 23220
all 23221
all 23222
= 1086 947
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
imp 944 23228
imp 23229 89
imp 23230 825
imp 810 23231
all 23232
all 23233
= 1094 818
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
imp 816 23239
imp 23240 89
imp 969 23241
imp 962 23242
imp 23234 23243
all 23244
all 23245
all 23246
all 23247
all 23248
spec 978 254 4714
spec 23249 127 23250
spec 23223 112 23251
spec 23197 17 23252
spec 23158 1032 23253
spec 23134 5 23254
spec 23111 1 23255
mp 23101 23256 4714
mp 22708 23257 4714
mp 321 23258 4714
mp 22754 23100 23259
mp 22991 23045 23260
intro 23261
= 25 912
imp 23263 89
all 23264
imp 23265 89
imp 8917 89
imp 23267 21184
imp 121 23268
spec 210 5 4714
spec 23269 508 23270
= 414 6
imp 23272 89
all 23273
imp 23274 89
imp 23275 121
spec 629 5 4714
spec 23276 508 23277
mp 22708 23278 4714
mp 23266 23271 23279
mp 22976 23280 4714
mp 1126 23262 23281
mp 409 4714 23282
intro 23283
s 7681
+ 23285 1
s 6
* 23287 127
s 23288
= 23286 23289
imp 23290 89
all 23291
imp 23292 89
* 1 23289
+ 23294 7681
= 254 23295
imp 23296 89
all 23297
imp 23298 89
imp 23299 89
imp 23293 23300
imp 23301 89
subst 5244 5 508 4714 5281
+ 1199 1
* 2076 127
s 23305
= 23304 23306
imp 23307 89
all 23308
imp 23309 89
* 1 23306
+ 23311 1198
= 254 23312
imp 23313 89
all 23314
imp 23315 89
imp 23316 89
imp 23310 23317
imp 23318 89
= 7 18166
imp 23320 89
all 23321
imp 23322 89
* 1 18166
+ 23324 5
= 127 23325
imp 23326 89
all 23327
imp 23328 89
imp 23329 89
imp 23323 23330
imp 23331 89
= 1033 18166
imp 23333 89
all 23334
imp 23335 89
+ 23324 508
= 127 23337
imp 23338 89
all 23339
imp 23340 89
imp 23341 89
imp 23336 23342
imp 23343 89
= 6717 18192
imp 23345 89
all 23346
imp 23347 89
* 1 18192
+ 23349 912
= 254 23350
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 23348 23355
imp 23356 89
= 7 18192
imp 23358 89
all 23359
imp 23360 89
+ 23349 5
= 254 23362
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
imp 23361 23367
imp 23368 89
imp 23369 22188
imp 23357 23370
= 169 12647
imp 23372 89
all 23373
imp 23374 89
* 1 12647
+ 23376 17
= 471 23377
imp 23378 89
all 23379
imp 23380 89
imp 23381 89
imp 23375 23382
imp 23383 89
= 7 12647
imp 23385 89
all 23386
imp 23387 89
+ 23376 5
= 471 23389
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
imp 23388 23394
imp 23395 89
imp 23396 104
imp 23384 23397
all 23398
= 169 23051
imp 23400 89
all 23401
imp 23402 89
+ 23056 17
= 508 23404
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
imp 23403 23409
imp 23410 89
imp 23064 104
imp 23411 23412
all 23413
all 23414
= 912 343
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
imp 341 23420
imp 23421 89
= 912 355
imp 23423 89
all 23424
imp 23425 89
imp 23426 89
imp 354 23427
imp 23428 89
imp 23429 104
imp 23422 23430
all 23431
all 23432
all 23433
spec 368 112 4714
spec 23434 17 23435
spec 23415 508 23436
spec 23399 471 23437
spec 23371 1 23438
= 1033 11112
imp 23440 89
all 23441
imp 23442 89
* 1 11112
+ 23444 508
= 471 23445
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
imp 23443 23450
imp 23451 89
= 6717 1232
imp 23453 89
all 23454
imp 23455 89
= 6820 1197
imp 23457 89
all 23458
imp 23459 89
= 7 11221
imp 23461 89
all 23462
imp 23463 89
* 1 11221
+ 23465 5
= 508 23466
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
imp 23464 23471
imp 23472 89
imp 23473 23369
imp 23460 23474
spec 23034 508 4714
spec 23475 471 23476
spec 92 1032 4714
mp 23456 23477 23478
mp 23452 23479 4714
mp 23344 23439 23480
= 169 739
imp 23482 89
all 23483
imp 23484 89
* 1 739
+ 23486 17
= 254 23487
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
imp 23485 23492
imp 23493 89
subst 23494 5 508 4714 4714
mp 23332 23481 23495
subst 23319 471 1 23496 4714
subst 23302 508 5 23303 23497
mp 409 4714 23498
intro 23499
mp 22976 23284 23500
intro 23501
dne 23502
intro 23503
intro 23504
gen 23505
gen 23506
mp 22711 4714 23507
mp 22729 23508 4714
intro 23509
mp 22732 22974 23510
intro 23511
mp 22735 22915 23512
intro 23513
mp 22913 22914 23514
intro 23515
intro 23516
mp 22758 4714 4714
intro 23518
intro 23519
mp 22760 4714 23520
intro 23521
dne 23522
mp 22758 23517 23523
intro 23524
mp 22729 4714 4714
intro 23526
intro 23527
mp 22760 4714 23528
intro 23529
dne 23530
mp 22729 23525 23531
intro 23532
mp 22761 23533 4714
mp 22872 4714 23534
intro 23535
gen 23536
mp 22763 4714 23537
intro 23538
dne 23539
mp 22845 4714 23540
intro 23541
gen 23542
mp 22766 22818 23543
intro 23544
dne 23545
intro 23546
mp 901 4714 4714
intro 23548
intro 23549
mp 984 4714 23550
intro 23551
dne 23552
mp 901 23547 23553
intro 23554
mp 982 4714 4714
intro 23556
intro 23557
mp 984 4714 23558
intro 23559
dne 23560
mp 982 23555 23561
intro 23562
mp 985 4714 4714
intro 23564
intro 23565
mp 987 4714 23566
intro 23567
dne 23568
mp 985 23563 23569
intro 23570
mp 386 4714 4714
intro 23572
intro 23573
mp 987 4714 23574
intro 23575
dne 23576
mp 386 23571 23577
intro 23578
mp 988 23579 4714
mp 22741 4714 23580
intro 23581
gen 23582
mp 990 4714 23583
intro 23584
dne 23585
mp 22704 4714 23586
intro 23587
gen 23588
mp 993 4714 23589
intro 23590
dne 23591
intro 23592
gen 23593
gen 23594
mp 1024 22677 23595
intro 23596
* 275 508
s 23598
= 7 23599
imp 23600 89
all 23601
imp 23602 89
* 1 23599
+ 23604 5
= 912 23605
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
imp 23603 23610
imp 23611 89
imp 23612 89
all 23613
imp 954 89
all 23615
imp 23616 89
= 1046 314
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 312 23622
imp 23623 89
imp 23624 89
all 23625
imp 23626 89
all 23627
spec 469 471 4714
spec 23628 254 23629
spec 23617 5 23630
= 169 23599
imp 23632 89
all 23633
imp 23634 89
+ 23604 17
= 912 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 23635 23641
imp 23642 89
* 252 912
s 23644
= 7 23645
imp 23646 89
all 23647
imp 23648 89
* 1 23645
+ 23650 5
= 945 23651
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
imp 23649 23656
imp 23657 89
= 169 698
imp 23659 89
all 23660
imp 23661 89
* 1 698
+ 23663 17
= 471 23664
imp 23665 89
all 23666
imp 23667 89
imp 23668 89
imp 23662 23669
imp 23670 89
= 7 698
imp 23672 89
all 23673
imp 23674 89
+ 23663 5
= 471 23676
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
imp 23675 23681
imp 23682 89
* 252 471
s 23684
= 169 23685
imp 23686 89
all 23687
imp 23688 89
* 1 23685
+ 23690 17
= 508 23691
imp 23692 89
all 23693
imp 23694 89
imp 23695 89
imp 23689 23696
imp 23697 89
= 7 23685
imp 23699 89
all 23700
imp 23701 89
+ 23690 5
= 508 23703
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
imp 23702 23708
imp 23709 89
imp 23710 104
imp 23698 23711
* 255 508
s 23713
= 169 23714
imp 23715 89
all 23716
imp 23717 89
* 1 23714
+ 23719 17
= 912 23720
imp 23721 89
all 23722
imp 23723 89
imp 23724 89
imp 23718 23725
imp 23726 89
= 7 23714
imp 23728 89
all 23729
imp 23730 89
+ 23719 5
= 912 23732
imp 23733 89
all 23734
imp 23735 89
imp 23736 89
imp 23731 23737
imp 23738 89
imp 23739 104
imp 23727 23740
all 23741
* 275 912
s 23743
= 169 23744
imp 23745 89
all 23746
imp 23747 89
* 1 23744
+ 23749 17
= 945 23750
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
imp 23748 23755
imp 23756 89
= 7 23744
imp 23758 89
all 23759
imp 23760 89
+ 23749 5
= 945 23762
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
imp 23761 23767
imp 23768 89
imp 23769 104
imp 23757 23770
all 23771
all 23772
= 1046 343
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
imp 341 23778
imp 23779 89
= 1046 355
imp 23781 89
all 23782
imp 23783 89
imp 23784 89
imp 354 23785
imp 23786 89
imp 23787 104
imp 23780 23788
all 23789
all 23790
all 23791
spec 368 254 4714
spec 23792 127 23793
spec 23773 17 23794
spec 23742 1 23795
spec 23712 5 23796
imp 23658 23710
imp 1887 23798
imp 905 23127
all 23800
spec 23801 17 4714
spec 23799 1 23802
mp 2066 23803 4714
mp 23612 23804 4714
mp 23683 23797 23805
mp 23671 23806 4714
subst 23658 1 5 23807 4714
mp 23643 4714 23808
intro 23809
gen 23810
mp 23614 23631 23811
intro 23812
dne 23813
intro 23814
intro 23815
intro 23816
gen 23817
gen 23818
gen 23819
gen 23820
gen 23821
gen 23822
gen 23823
mp 979 23597 23824
intro 23825
imp 686 645
imp 606 23827
all 23828
+ 14573 1
= 23830 5
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
imp 23829 23835
imp 23836 89
imp 23837 89
imp 606 23838
imp 23839 89
imp 23840 89
all 23841
= 14576 5
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
imp 648 23847
imp 23848 89
imp 23849 89
imp 606 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
spec 658 113 4714
spec 23855 5 23856
imp 954 321
imp 512 23858
all 23859
all 23860
imp 23861 89
imp 565 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
imp 921 873
imp 905 23871
all 23872
all 23873
imp 23874 89
all 23875
imp 9707 645
imp 606 23877
all 23878
imp 954 873
imp 512 23880
all 23881
all 23882
imp 23883 89
all 23884
imp 23885 89
imp 2566 23886
imp 23879 23887
imp 606 23888
imp 23126 873
imp 810 23890
all 23891
all 23892
imp 23893 89
all 23894
imp 23895 89
imp 2388 23896
imp 648 23897
imp 606 23898
all 23899
= 1189 818
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
imp 816 23905
imp 23906 89
imp 23907 873
imp 810 23908
all 23909
all 23910
imp 23911 89
all 23912
imp 23913 89
imp 3706 23914
imp 648 23915
imp 606 23916
all 23917
all 23918
spec 886 127 4714
spec 23919 112 23920
spec 23900 17 23921
spec 23889 1 23922
mp 606 23923 4714
mp 23829 23924 4714
= 2476 14573
imp 23926 89
all 23927
imp 23928 89
= 1040 1322
imp 23930 89
all 23931
imp 23932 89
imp 23846 2566
imp 23933 23934
= 2384 17
imp 23936 89
all 23937
imp 23938 89
imp 108 2388
imp 23939 23940
all 23941
spec 125 127 4714
spec 23942 11061 23943
spec 23935 1 23944
= 11061 11061
spec 23927 5 4714
refl 11061
law 23948
mp 23946 23947 23949
intro 23950
mp 23929 23945 23951
mp 23834 23952 4714
mp 2480 23925 23953
imp 23126 321
imp 1126 23955
all 23956
all 23957
imp 23958 89
imp 14623 23959
imp 23960 89
imp 23961 89
all 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
= 253 22635
imp 23968 89
all 23969
imp 23970 89
* 1 22635
+ 23972 127
= 5 23973
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
imp 23971 23978
imp 23979 89
= 127 22747
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
imp 22745 23985
imp 23986 89
= 112 22747
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
imp 22745 23992
imp 23993 89
imp 23987 23994
imp 512 23995
all 23996
all 23997
imp 23998 89
imp 23980 23999
imp 24000 89
imp 24001 89
all 24002
imp 9707 730
imp 606 24004
all 24005
= 8 471
imp 24007 89
all 24008
imp 24009 89
imp 24010 796
imp 606 24011
all 24012
s 12144
= 169 24014
imp 24015 89
all 24016
imp 24017 89
* 1 24014
+ 24019 17
= 5 24020
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 24018 24025
imp 24026 89
= 254 818
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
imp 816 24032
imp 24033 89
imp 24034 832
imp 1126 24035
all 24036
all 24037
imp 24038 89
imp 24027 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 641 24044
imp 24013 24045
imp 792 24046
imp 641 690
imp 606 24048
all 24049
= 5 23664
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 23662 24055
imp 24056 89
= 471 914
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
imp 911 24062
imp 24063 89
= 112 914
imp 24065 89
all 24066
imp 24067 89
imp 24068 89
imp 911 24069
imp 24070 89
imp 24064 24071
imp 810 24072
all 24073
all 24074
imp 24075 89
imp 24057 24076
imp 24077 89
imp 24078 89
all 24079
imp 24080 89
imp 686 24081
imp 24050 24082
imp 682 24083
all 24084
spec 848 1 4714
spec 847 5 24086
spec 24085 112 24087
spec 24047 17 24088
mp 602 24089 4714
mp 24006 24090 4714
= 14576 17
imp 24092 89
all 24093
imp 24094 89
= 113 1322
imp 24096 89
all 24097
imp 24098 89
= 128 7599
imp 24100 89
all 24101
imp 24102 89
+ 7599 1
= 24104 5
imp 24105 89
all 24106
imp 24107 89
imp 24108 858
imp 24103 24109
imp 108 2480
imp 9759 24111
all 24112
spec 125 17 4714
spec 24113 14573 24114
spec 24110 5 24115
+ 17 254
= 24117 14573
spec 24097 254 4714
spec 9363 254 9364
mp 24118 24119 24120
intro 24121
mp 24099 24116 24122
mp 24095 24123 4714
mp 117 24091 24124
= 3072 1637
imp 24126 89
all 24127
imp 24128 89
+ 1642 471
= 17 24130
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
imp 24129 24135
imp 24136 89
imp 23149 321
imp 1632 24138
all 24139
all 24140
imp 24141 89
imp 24137 24142
imp 24143 89
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
spec 24148 1 4714
imp 954 23994
imp 512 24152
all 24153
all 24154
imp 24155 89
imp 23980 24156
imp 24157 89
spec 23962 17 4714
mp 23980 4714 4714
= 254 23057
imp 24161 89
all 24162
imp 24163 89
imp 24164 89
imp 23055 24165
imp 24166 89
= 127 23057
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
imp 23055 24172
imp 24173 89
imp 24167 24174
imp 8836 24175
= 254 914
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
imp 911 24181
imp 24182 89
imp 24064 24183
imp 1632 24184
all 24185
spec 24186 5 4714
spec 24176 1 24187
mp 512 24188 4714
* 275 945
s 24190
= 7 24191
imp 24192 89
all 24193
imp 24194 89
* 1 24191
+ 24196 5
= 1046 24197
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 24195 24202
imp 24203 89
imp 24204 24167
imp 8836 24205
imp 23149 24064
imp 1632 24207
all 24208
spec 24209 5 4714
spec 24206 1 24210
mp 512 24211 4714
mp 954 24212 4714
mp 23987 24189 24213
intro 24214
intro 24215
gen 24216
gen 24217
mp 24155 24160 24218
intro 24219
mp 24158 24159 24220
intro 24221
mp 23964 24151 24222
intro 24223
intro 24224
mp 23998 4714 4714
intro 24226
intro 24227
mp 24000 4714 24228
intro 24229
dne 24230
mp 23998 24225 24231
intro 24232
intro 24160
intro 24234
mp 24000 4714 24235
intro 24236
dne 24237
mp 23980 24233 24238
intro 24239
mp 24001 24240 4714
mp 24150 4714 24241
intro 24242
gen 24243
mp 24003 24125 24244
intro 24245
dne 24246
mp 23967 4714 24247
intro 24248
gen 24249
mp 23876 23954 24250
intro 24251
dne 24252
intro 24253
mp 23834 4714 4714
intro 24255
intro 24256
mp 23836 4714 24257
intro 24258
dne 24259
mp 23834 24254 24260
intro 24261
mp 23829 4714 4714
intro 24263
intro 24264
mp 23836 4714 24265
intro 24266
dne 24267
mp 23829 24262 24268
intro 24269
mp 23837 4714 4714
intro 24271
intro 24272
mp 23839 4714 24273
intro 24274
dne 24275
mp 23837 24270 24276
intro 24277
mp 606 4714 4714
intro 24279
intro 24280
mp 23839 4714 24281
intro 24282
dne 24283
mp 606 24278 24284
intro 24285
mp 23840 24286 4714
mp 23870 4714 24287
intro 24288
gen 24289
mp 23842 23857 24290
intro 24291
dne 24292
gen 24293
gen 24294
gen 24295
gen 24296
mp 938 23826 24297
intro 24298
imp 921 23994
imp 15837 24300
all 24301
all 24302
imp 24303 89
all 24304
imp 24305 89
imp 641 24306
all 24307
spec 24307 5 4714
spec 92 5 4714
mp 17818 24309 24310
intro 24311
= 169 252
imp 24313 89
all 24314
imp 24315 89
imp 24316 24300
all 24317
all 24318
imp 24319 89
all 24320
imp 24321 89
imp 737 24322
imp 24307 24323
all 24324
imp 390 874
all 24326
all 24327
imp 24328 89
all 24329
imp 24330 89
imp 21212 24331
ind 24307
= 0 314
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 312 24338
imp 24339 89
imp 22754 24340
imp 390 24341
all 24342
all 24343
spec 24329 0 4714
imp 97 21184
imp 14952 24346
spec 21189 0 21190
spec 24347 5 24348
mp 390 24349 4714
spec 97 5 4714
mp 21212 24350 24351
mp 17813 21180 24352
intro 24353
dne 24354
intro 24355
intro 24356
gen 24357
gen 24358
mp 24344 24345 24359
intro 24360
intro 24361
mp 24332 24333 24362
mp 641 4714 4714
= 169 255
imp 24365 89
all 24366
imp 24367 89
imp 954 832
imp 24368 24369
all 24370
all 24371
imp 24372 89
all 24373
imp 24374 89
imp 23064 89
all 24376
imp 921 89
all 24378
imp 24379 89
= 945 314
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
imp 312 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
all 24390
spec 469 254 4714
spec 24391 127 24392
spec 24380 5 24393
imp 23126 24071
imp 476 24395
all 24396
all 24397
imp 24398 89
all 24399
imp 24400 89
* 252 254
s 24402
= 169 24403
imp 24404 89
all 24405
imp 24406 89
* 1 24403
+ 24408 17
= 5 24409
imp 24410 89
all 24411
imp 24412 89
imp 24413 89
imp 24407 24414
imp 24415 89
imp 24183 24071
imp 905 24417
all 24418
all 24419
imp 24420 89
imp 24416 24421
imp 24422 89
imp 24423 89
all 24424
= 442 254
imp 24426 89
all 24427
imp 24428 89
= 59 471
imp 24430 89
all 24431
imp 24432 89
imp 9707 24433
imp 606 24434
all 24435
* 255 471
s 24437
= 169 24438
imp 24439 89
all 24440
imp 24441 89
* 1 24438
+ 24443 17
= 5 24444
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
imp 24442 24449
imp 24450 89
= 471 947
imp 24452 89
all 24453
imp 24454 89
imp 24455 89
imp 944 24456
imp 24457 89
= 112 947
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
imp 944 24463
imp 24464 89
imp 24458 24465
imp 512 24466
all 24467
all 24468
imp 24469 89
imp 24451 24470
imp 24471 89
imp 24472 89
all 24473
imp 24474 89
imp 9707 24475
imp 24436 24476
imp 24429 24477
= 442 471
imp 24479 89
all 24480
imp 24481 89
= 59 508
imp 24483 89
all 24484
imp 24485 89
imp 641 24486
imp 606 24487
all 24488
= 5 23636
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
imp 23635 24494
imp 24495 89
= 508 23119
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
imp 23117 24501
imp 24502 89
= 112 23119
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 23117 24508
imp 24509 89
imp 24503 24510
imp 810 24511
all 24512
all 24513
imp 24514 89
imp 24496 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 24010 24520
imp 24489 24521
imp 24482 24522
all 24523
= 912 818
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
imp 816 24529
imp 24530 89
imp 24531 832
imp 810 24532
all 24533
all 24534
imp 24535 89
imp 806 24536
imp 24537 89
imp 24538 89
all 24539
imp 24540 89
imp 641 24541
imp 799 24542
imp 792 24543
all 24544
all 24545
spec 848 5 4714
spec 24546 112 24547
spec 24524 17 24548
spec 24478 1 24549
mp 682 24550 4714
= 8 508
imp 24552 89
all 24553
imp 24554 89
imp 24555 24433
imp 606 24556
spec 24557 1 4714
mp 606 24558 4714
imp 2480 108
imp 9754 24560
spec 125 1 4714
spec 124 112 24562
spec 24561 254 24563
mp 686 24564 4714
mp 16615 24565 4714
mp 24010 24559 24566
intro 24567
intro 24568
gen 24569
mp 693 24551 24570
imp 3706 108
imp 23266 24572
spec 124 471 24562
spec 24573 112 24574
* 252 508
s 24576
= 7 24577
imp 24578 89
all 24579
imp 24580 89
* 1 24577
+ 24582 5
= 912 24583
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
imp 24581 24588
imp 24589 89
= 8 912
imp 24591 89
all 24592
imp 24593 89
imp 24590 24594
= 8 945
imp 24596 89
all 24597
imp 24598 89
imp 954 24599
all 24600
= 8 1046
imp 24602 89
all 24603
imp 24604 89
imp 23624 24605
all 24606
all 24607
spec 853 471 4714
spec 24608 254 24609
spec 24601 17 24610
spec 24595 1 24611
mp 23064 24612 4714
mp 24555 24575 24613
mp 8017 24614 4714
mp 686 24571 24615
imp 23149 24465
imp 22522 24617
all 24618
all 24619
imp 24620 89
all 24621
imp 24622 89
spec 24621 1 4714
= 5 254
imp 24625 89
= 471 23762
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 23761 24631
imp 24632 89
= 127 23762
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
imp 23761 24638
imp 24639 89
imp 24633 24640
imp 8792 24641
= 254 23119
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
imp 23117 24647
imp 24648 89
imp 24503 24649
imp 1126 24650
all 24651
spec 24652 5 4714
spec 24642 1 24653
mp 905 24654 4714
* 275 1046
s 24656
= 7 24657
imp 24658 89
all 24659
imp 24660 89
* 1 24657
+ 24662 5
= 1189 24663
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
imp 24661 24668
imp 24669 89
imp 24670 24633
imp 8792 24671
imp 23173 24503
imp 1126 24673
all 24674
spec 24675 5 4714
spec 24672 1 24676
mp 905 24677 4714
mp 23126 24678 4714
mp 24183 24655 24679
intro 24680
spec 23269 254 23270
spec 23276 254 23277
mp 476 24683 4714
mp 14438 24682 24684
mp 24626 24685 4714
mp 905 24681 24686
mp 24071 4714 24687
intro 24688
* 6 912
s 24690
= 169 24691
imp 24692 89
all 24693
imp 24694 89
* 1 24691
+ 24696 17
= 127 24697
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
imp 24695 24702
imp 24703 89
subst 5244 5 254 4714 5281
* 472 945
s 24706
= 7 24707
imp 24708 89
all 24709
imp 24710 89
* 1 24707
+ 24712 5
= 1046 24713
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
imp 24711 24718
imp 24719 89
* 1032 912
s 24721
= 7 24722
imp 24723 89
all 24724
imp 24725 89
* 1 24722
+ 24727 5
= 127 24728
imp 24729 89
all 24730
imp 24731 89
imp 24732 89
imp 24726 24733
imp 24734 89
= 253 24707
imp 24736 89
all 24737
imp 24738 89
+ 24712 127
= 1046 24740
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
imp 24739 24745
imp 24746 89
* 1032 1046
s 24748
= 1056 24749
imp 24750 89
all 24751
imp 24752 89
* 1 24749
+ 24754 254
= 1189 24755
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
imp 24753 24760
imp 24761 89
= 7 24749
imp 24763 89
all 24764
imp 24765 89
+ 24754 5
= 1189 24767
imp 24768 89
all 24769
imp 24770 89
imp 24771 89
imp 24766 24772
imp 24773 89
imp 24774 14696
imp 24762 24775
* 1232 1189
s 24777
= 169 24778
imp 24779 89
all 24780
imp 24781 89
* 1 24778
+ 24783 17
= 1094 24784
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
imp 24782 24789
imp 24790 89
= 7 24778
imp 24792 89
all 24793
imp 24794 89
+ 24783 5
= 1094 24796
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
imp 24795 24801
imp 24802 89
imp 24803 104
imp 24791 24804
all 24805
* 275 1094
s 24807
= 169 24808
imp 24809 89
all 24810
imp 24811 89
* 1 24808
+ 24813 17
= 1057 24814
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
imp 24812 24819
imp 24820 89
= 7 24808
imp 24822 89
all 24823
imp 24824 89
+ 24813 5
= 1057 24826
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
imp 24825 24831
imp 24832 89
imp 24833 104
imp 24821 24834
all 24835
all 24836
= 1086 343
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
imp 341 24842
imp 24843 89
= 1086 355
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
imp 354 24849
imp 24850 89
imp 24851 104
imp 24844 24852
all 24853
all 24854
all 24855
spec 368 945 4714
spec 24856 912 24857
spec 24837 254 24858
spec 24806 112 24859
spec 24776 1 24860
mp 24747 24861 4714
mp 24720 24862 4714
subst 24735 112 1 24863 4714
intro 24864
* 6 1046
s 24866
= 169 24867
imp 24868 89
all 24869
imp 24870 89
* 1 24867
+ 24872 17
= 1189 24873
imp 24874 89
all 24875
imp 24876 89
imp 24877 89
imp 24871 24878
imp 24879 89
subst 22228 254 5 24705 22289
subst 24880 5 254 24881 4714
mp 24720 24865 24882
subst 24704 254 5 24705 24883
mp 24071 4714 24884
intro 24885
mp 24626 24689 24886
intro 24887
dne 24888
intro 24889
intro 24890
gen 24891
gen 24892
mp 24398 24624 24893
intro 24894
intro 24895
mp 24420 4714 4714
intro 24897
intro 24898
mp 24422 4714 24899
intro 24900
dne 24901
mp 24420 24896 24902
intro 24903
mp 24416 4714 4714
intro 24905
intro 24906
mp 24422 4714 24907
intro 24908
dne 24909
mp 24416 24904 24910
intro 24911
mp 24423 24912 4714
mp 24623 4714 24913
intro 24914
gen 24915
mp 24425 24616 24916
intro 24917
dne 24918
mp 24401 4714 24919
intro 24920
gen 24921
mp 24377 24394 24922
intro 24923
dne 24924
mp 24375 4714 24925
intro 24926
gen 24927
mp 24305 24364 24928
intro 24929
dne 24930
intro 24931
= 25 168
imp 24933 89
all 24934
imp 24935 89
imp 186 108
imp 24936 24937
spec 124 193 24562
spec 24938 17 24939
spec 102 1 4714
mp 102 24940 24941
mp 737 24942 4714
mp 641 24932 24943
intro 24944
intro 24945
gen 24946
mp 24325 24363 24947
mp 24308 24312 24948
intro 24949
intro 24950
intro 24951
gen 24952
gen 24953
gen 24954
gen 24955
mp 887 24299 24956
intro 24957
mp 318 4714 4714
intro 24959
intro 24960
mp 320 4714 24961
intro 24962
dne 24963
+ 5 313
= 24965 127
spec 9752 313 4714
* 5 337
+ 17 24968
= 24969 1
subst 22293 127 314 4714 22396
spec 7691 313 7692
subst 24970 314 127 24971 24972
mp 24966 24967 24973
intro 24974
mp 9754 4714 24975
intro 24976
gen 24977
mp 317 24964 24978
intro 24979
dne 24980
intro 24981
gen 24982
gen 24983
gen 24984
gen 24985
mp 854 24958 24986
intro 24987
* 6 254
s 24989
* 24990 1
* 24403 17
s 24992
= 24991 24993
imp 24994 89
all 24995
imp 24996 89
imp 2282 24997
all 24998
imp 24999 89
all 25000
imp 204 690
imp 606 25002
all 25003
* 6 471
s 25005
* 25006 1
* 23051 17
s 25008
= 25007 25009
imp 25010 89
all 25011
imp 25012 89
imp 737 25013
all 25014
imp 25015 89
all 25016
imp 25017 89
imp 25004 25018
imp 682 25019
spec 754 17 4714
spec 25020 5 25021
mp 792 25022 4714
mp 799 25023 4714
= 414 24403
imp 25025 89
all 25026
imp 25027 89
+ 24408 112
= 5 25029
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
imp 25028 25034
imp 25035 89
imp 921 24071
imp 905 25037
all 25038
all 25039
imp 25040 89
imp 25036 25041
imp 25042 89
imp 25043 89
all 25044
imp 25045 89
* 337 5
s 25047
* 336 254
+ 25049 17
* 25048 25050
+ 254 25051
= 25052 343
imp 25053 89
all 25054
imp 25055 89
imp 25056 89
imp 341 25057
imp 25058 89
* 24438 112
s 25060
* 24437 508
+ 25062 127
* 25061 25063
+ 508 25064
= 25065 818
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 816 25070
imp 25071 89
imp 825 25072
imp 810 25073
all 25074
all 25075
imp 25076 89
imp 25059 25077
imp 25078 89
s 322
* 307 127
+ 25081 5
* 25080 25082
+ 127 25083
spec 25044 25084 4714
= 25 336
imp 25086 89
all 25087
imp 25088 89
imp 121 23275
spec 175 5 4714
spec 25090 307 25091
= 128 336
imp 25093 89
all 25094
imp 25095 89
imp 2480 121
imp 16584 25097
imp 108 858
imp 14938 25099
all 25100
spec 125 5 4714
spec 25101 112 25102
spec 25098 307 25103
mp 14933 25104 4714
+ 22938 1
= 25106 336
imp 25107 89
all 25108
imp 25109 89
= 128 22938
imp 25111 89
all 25112
imp 25113 89
* 51 254
= 2476 25115
imp 25116 89
all 25117
imp 25118 89
+ 25115 1
= 25120 5
imp 25121 89
all 25122
imp 25123 89
imp 25124 2480
imp 25119 25125
= 1040 17
imp 25127 89
all 25128
imp 25129 89
imp 108 2566
imp 25130 25131
all 25132
spec 125 112 4714
spec 25133 11076 25134
spec 25126 307 25135
= 112 11076
imp 14696 2480
spec 110 112 4714
spec 25138 11076 25139
= 1 22938
spec 56 112 4714
refl 11076
law 25143
subst 25141 11076 112 25142 25144
mp 25137 25140 25145
mp 25114 25136 25146
= 25120 260
imp 25148 89
all 25149
imp 25150 89
imp 2480 25151
imp 22572 25152
= 442 255
imp 25154 89
all 25155
imp 25156 89
+ 7695 1
= 25158 516
imp 25159 89
all 25160
imp 25161 89
imp 108 25162
imp 25157 25163
all 25164
= 25158 148
imp 25166 89
all 25167
imp 25168 89
imp 108 25169
imp 792 25170
all 25171
all 25172
spec 157 51 4714
spec 25173 168 25174
spec 25165 112 25175
spec 25153 112 25176
mp 22568 25177 9164
spec 92 112 4714
mp 17524 25178 25179
mp 25110 25147 25180
mp 25096 25105 25181
mp 25089 25092 25182
mp 341 4714 25183
* 1 25082
+ 25185 127
* 25186 308
+ 25187 5
= 25084 25188
spec 25054 25186 4714
s 769
* 25191 25050
+ 254 25192
* 1 25050
+ 25194 254
* 25195 337
+ 25196 17
= 25193 25197
* 24403 1
s 25199
* 24402 471
+ 25201 5
* 25200 25202
+ 471 25203
* 1 25202
+ 25205 471
* 25206 24403
+ 25207 5
= 25204 25208
all 25209
* 24438 1
s 25211
* 24437 17
+ 25213 5
* 25212 25214
+ 17 25215
* 1 25214
+ 25217 17
* 25218 24438
+ 25219 5
= 25216 25220
all 25221
all 25222
spec 767 307 4714
spec 25223 127 25224
spec 25210 5 25225
spec 25198 1 25226
mp 25189 25190 25227
intro 25228
mp 25056 25184 25229
intro 25230
mp 25059 4714 25231
* 812 1
= 25233 25064
imp 25234 89
all 25235
imp 25236 89
* 23599 1
= 25238 5
imp 25239 89
all 25240
imp 25241 89
= 7305 23636
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
imp 23635 25247
imp 25248 89
imp 25242 25249
imp 23643 25250
+ 25201 112
* 24993 25252
= 169 23645
imp 25254 89
all 25255
imp 25256 89
+ 23650 17
= 945 25258
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
imp 25257 25263
imp 25264 89
* 23645 1
= 25266 5
imp 25267 89
all 25268
imp 25269 89
+ 945 5
= 25271 25258
imp 25272 89
all 25273
imp 25274 89
imp 25275 89
imp 25257 25276
imp 25277 89
imp 25270 25278
imp 25265 25279
all 25280
= 169 24191
imp 25282 89
all 25283
imp 25284 89
+ 24196 17
= 1046 25286
imp 25287 89
all 25288
imp 25289 89
imp 25290 89
imp 25285 25291
imp 25292 89
* 24191 1
= 25294 5
imp 25295 89
all 25296
imp 25297 89
+ 1046 5
= 25299 25286
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
imp 25285 25304
imp 25305 89
imp 25298 25306
imp 25293 25307
all 25308
all 25309
= 1189 343
imp 25311 89
all 25312
imp 25313 89
imp 25314 89
imp 341 25315
imp 25316 89
+ 1189 5
= 25318 343
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
imp 341 25323
imp 25324 89
imp 773 25325
imp 25317 25326
all 25327
all 25328
all 25329
spec 787 471 4714
spec 25330 254 25331
spec 25310 5 25332
spec 25281 1 25333
spec 25251 25253 25334
mp 825 25335 4714
= 25233 25061
imp 25337 89
all 25338
imp 25339 89
* 472 508
s 25341
* 25342 127
s 25343
= 25238 25344
imp 25345 89
all 25346
imp 25347 89
* 25344 5
= 25238 25349
imp 25350 89
all 25351
imp 25352 89
imp 25348 25353
= 25266 17
imp 25355 89
all 25356
imp 25357 89
= 25266 69
imp 25359 89
all 25360
imp 25361 89
imp 25358 25362
all 25363
spec 626 24990 4714
spec 25364 24993 25365
spec 25354 25252 25366
* 6 508
s 25368
* 25369 1
= 25370 25344
imp 25371 89
all 25372
imp 25373 89
imp 2561 25374
spec 25375 5 4714
mp 810 25376 4714
mp 25340 25367 25377
mp 25237 25336 25378
intro 25379
intro 25380
gen 25381
gen 25382
mp 25076 25232 25383
intro 25384
mp 25079 25085 25385
intro 25386
mp 25046 4714 25387
intro 25388
gen 25389
mp 25001 25024 25390
intro 25391
dne 25392
intro 25393
intro 25394
intro 25395
gen 25396
gen 25397
gen 25398
gen 25399
mp 849 24988 25400
intro 25401
mp 341 4714 4714
intro 25403
intro 25404
mp 349 4714 25405
intro 25406
dne 25407
mp 341 4714 25408
mp 347 4714 4714
intro 25410
intro 25411
mp 349 4714 25412
intro 25413
dne 25414
= 9295 25029
imp 25416 89
all 25417
imp 25418 89
= 25199 17
imp 25420 89
all 25421
+ 24443 127
= 1515 25423
imp 25424 89
all 25425
imp 25426 89
* 8 24403
+ 25428 112
= 9295 25429
spec 25425 8 4714
* 18 24438
+ 25432 127
= 9362 25433
* 5 24403
+ 25435 112
subst 22115 471 25436 4714 22224
* 17 24438
+ 25438 127
+ 25439 1
= 25440 25433
* 24438 5
= 1 25442
refl 25199
law 25444
subst 25443 25199 17 4714 25445
subst 5555 17 25199 25446 6501
+ 25439 25442
= 25448 1
* 1 7150
+ 7161 112
+ 7151 25451
+ 5 25452
+ 7333 25453
+ 25450 25454
+ 1 25455
= 1 25433
= 25433 1
+ 7151 7161
+ 5 25459
+ 7333 25460
+ 25450 25461
+ 1 25462
+ 25463 112
+ 7176 7165
+ 17 25465
+ 7265 25466
+ 7153 25467
+ 5 25468
+ 25469 127
= 25470 1
+ 25462 112
+ 1 25472
+ 25468 127
+ 5 25474
= 25475 8
= 25474 1
+ 25461 112
+ 25450 25478
+ 25467 127
+ 7153 25480
+ 7153 1
= 25481 25482
= 25480 1
+ 25460 112
+ 7333 25485
+ 25466 127
+ 7265 25487
+ 7265 1
= 25488 25489
= 25487 1
+ 25459 112
+ 5 25492
+ 25465 127
+ 17 25494
= 25495 25
+ 25465 1
+ 7165 1
+ 7176 25498
= 25497 25499
+ 19604 5
+ 25501 1
+ 19604 8
= 25502 25503
all 25504
spec 23 7151 4714
spec 25505 7161 25506
spec 25500 112 25507
refl 25493
law 25509
subst 25496 25492 25452 25508 25510
+ 25466 1
+ 17 25497
= 25512 25513
+ 112 8
= 159 25515
all 25516
spec 23 5 4714
spec 25517 25459 25518
spec 25514 112 25519
subst 25491 25493 25453 25511 25520
refl 25486
law 25522
subst 25490 25485 25453 25521 25523
+ 25467 1
+ 7265 25512
= 25525 25526
+ 7267 5
+ 25528 1
+ 7267 8
= 25529 25530
all 25531
spec 23 7333 4714
spec 25532 25460 25533
spec 25527 112 25534
subst 25484 25486 25454 25524 25535
refl 25479
law 25537
subst 25483 25478 25454 25536 25538
+ 25468 1
+ 7153 25525
= 25540 25541
+ 7190 5
+ 25543 1
+ 7190 8
= 25544 25545
all 25546
spec 23 25450 4714
spec 25547 25461 25548
spec 25542 112 25549
subst 25477 25479 25455 25539 25550
refl 25473
law 25552
subst 25476 25472 25455 25551 25553
+ 25469 1
+ 5 25540
= 25555 25556
spec 23 1 4714
spec 22 25462 25558
spec 25557 112 25559
subst 25471 25473 25456 25554 25560
= 25433 8361
= 25432 1
+ 7150 254
+ 51 25564
* 13 25565
+ 5 17
+ 7152 471
+ 51 25568
* 25567 25569
= 25570 1
+ 25450 7333
+ 1 25572
+ 25573 25460
+ 7153 7265
+ 5 25575
+ 25576 25466
= 25577 1
+ 25572 25460
+ 1 25579
+ 25575 25466
+ 5 25581
= 25582 8
+ 25575 1
+ 7153 25489
= 25584 25585
spec 25547 7333 25548
spec 25586 25460 25587
refl 25580
law 25589
subst 25583 25579 25462 25588 25590
+ 25576 1
+ 5 25584
= 25592 25593
spec 22 25572 25558
spec 25594 25460 25595
subst 25578 25580 25463 25591 25596
* 1 25565
* 5 25565
+ 25598 25599
* 5 25569
* 17 25569
+ 25601 25602
= 25603 1
+ 25573 25599
+ 25576 25602
= 25606 25592
= 25602 1
* 5 25564
+ 10507 25609
* 17 25568
+ 10509 25611
= 25612 1
+ 5 25609
+ 17 25611
= 25615 25
+ 7152 1
* 17 25617
+ 7176 70
= 25618 25619
spec 10523 7150 10524
spec 25620 254 25621
refl 25614
law 25623
subst 25616 25609 25459 25622 25624
+ 1 25611
= 25612 25626
refl 25610
law 25628
subst 25627 10507 5 10513 25629
subst 25613 25614 25460 25625 25630
spec 10519 25564 10525
subst 25608 25610 25460 25631 25632
refl 25605
law 25634
subst 25607 25599 25460 25633 25635
+ 1 25602
= 25603 25637
= 25601 1
* 1 25564
+ 52 25640
* 5 25568
+ 10507 25642
= 25643 1
+ 1 25640
+ 5 25642
= 25646 8
* 5 25617
+ 7153 59
= 25648 25649
spec 73 7150 10928
spec 25650 254 25651
refl 25645
law 25653
subst 25647 25640 25572 25652 25654
+ 1 25642
= 25643 25656
refl 25641
law 25658
subst 25657 52 1 10921 25659
subst 25644 25645 25573 25655 25660
spec 10927 25564 10929
subst 25639 25641 25573 25661 25662
refl 25600
law 25664
subst 25638 25598 25573 25663 25665
subst 25604 25605 25574 25636 25666
* 25567 1
+ 59 70
= 25668 25669
spec 80 1 4714
spec 79 5 25671
spec 25670 25565 25672
subst 25571 25600 25574 25667 25673
subst 25571 25574 25463 25597 25674
* 13 24403
* 25567 24438
= 25677 25668
= 24438 1
+ 25564 51
+ 25568 51
= 25681 1
+ 7150 6449
+ 7152 442
+ 51 25617
= 25684 25685
+ 7189 8
+ 7189 1
+ 5 25688
= 25687 25689
all 25690
spec 34 7150 4714
spec 25691 51 25692
spec 25686 254 25693
+ 7150 2951
+ 7152 2802
= 25696 25617
refl 25695
law 25698
subst 25697 2951 6449 10936 25699
+ 25568 1
+ 7152 1040
= 25701 25702
+ 7189 5
+ 25704 1
= 25705 25687
all 25706
spec 23 7150 4714
spec 25707 254 25708
spec 25703 51 25709
subst 25682 25695 25683 25700 25710
subst 25682 25683 25565 25694 25711
s 25564
= 1 25681
+ 25564 0
s 25715
+ 25568 0
s 25717
= 25718 193
add0 25564
law 25720
refl 25716
law 25722
subst 25719 25715 25564 25721 25723
addS 25564 0
law 25725
subst 25682 25716 25713 25724 25726
refl 25680
law 25728
subst 25714 25680 25713 25727 25729
= 24438 193
= 24437 1
* 6447 254
* 6449 471
= 25734 1
+ 254 7150
spec 10934 7150 10935
+ 25115 7150
+ 14360 7152
+ 1 7152
= 25739 25740
spec 56 254 4714
refl 25738
law 25743
subst 25741 25115 254 25742 25744
= 20557 20559
spec 7707 127 7708
spec 25746 254 25747
subst 25735 25738 25736 25745 25748
subst 25735 25736 25564 25737 25749
= 24437 7224
refl 24402
law 25752
subst 25751 252 6447 6491 25753
subst 25732 25733 25564 25750 25754
refl 24403
law 25756
subst 25731 24402 25564 25755 25757
subst 25679 25713 25680 25730 25758
subst 25679 25680 25565 25712 25759
refl 25676
law 25761
subst 25678 24403 25565 25760 25762
= 25432 24443
spec 7691 1 7692
refl 25428
law 25766
subst 25764 8 13 25765 25767
subst 25563 25676 25566 25763 25768
subst 25563 25566 25463 25675 25769
refl 25429
law 25771
subst 25562 25428 25463 25770 25772
subst 25458 25464 25456 25561 25773
subst 25457 25429 25456 25774 25772
+ 25453 25573
+ 7165 127
+ 7176 25777
+ 17 25778
+ 25779 25576
= 25780 1
+ 7333 25452
+ 25450 25782
+ 1 25783
+ 5 25784
+ 7265 25778
+ 7153 25786
+ 5 25787
+ 17 25788
= 25789 1
+ 5 25783
+ 1 25791
+ 17 25787
+ 5 25793
= 25794 8
= 25793 1
+ 5 25782
+ 25450 25797
+ 17 25786
+ 7153 25799
= 25800 25482
+ 17 25489
+ 7265 25
= 25802 25803
+ 5 113
= 25515 25805
all 25806
spec 34 5 4714
spec 25807 7333 25808
spec 25804 25452 25809
refl 25798
law 25811
subst 25801 25797 25454 25810 25812
+ 17 25482
+ 7153 25
= 25814 25815
spec 25807 25450 25808
spec 25816 25782 25817
subst 25796 25798 25455 25813 25818
refl 25792
law 25820
subst 25795 25791 25455 25819 25821
spec 25807 1 25808
spec 32 25783 25823
subst 25790 25792 25456 25822 25824
+ 25452 25573
+ 5 25826
+ 25778 25576
+ 17 25828
= 25829 25
= 25828 1
+ 7333 25451
+ 25450 25832
+ 1 25833
+ 7151 25834
+ 7265 25777
+ 7153 25836
+ 5 25837
+ 7176 25838
= 25839 1
+ 7151 25833
+ 1 25841
+ 7176 25837
+ 5 25843
= 25844 8
= 25843 1
+ 7151 25832
+ 25450 25847
+ 7176 25836
+ 7153 25849
= 25850 25482
+ 7176 25489
+ 7265 7178
= 25852 25853
+ 19604 1
+ 5 25855
= 25503 25856
all 25857
spec 34 7151 4714
spec 25858 7333 25859
spec 25854 25451 25860
refl 25848
law 25862
subst 25851 25847 25782 25861 25863
+ 7176 25482
+ 7153 7178
= 25865 25866
spec 25858 25450 25859
spec 25867 25832 25868
subst 25846 25848 25783 25864 25869
refl 25842
law 25871
subst 25845 25841 25783 25870 25872
+ 7176 8
+ 5 7178
= 25874 25875
spec 25858 1 25859
spec 25876 25833 25877
subst 25840 25842 25784 25873 25878
+ 25451 25573
+ 7151 25880
+ 25777 25576
+ 7176 25882
= 25883 7178
= 25882 1
+ 7333 112
+ 25450 25886
+ 1 25887
+ 7161 25888
+ 7265 127
+ 7153 25890
+ 5 25891
+ 7165 25892
= 25893 1
+ 7161 25887
+ 1 25895
+ 7165 25891
+ 5 25897
= 25898 8
= 25897 1
+ 7161 25886
+ 25450 25901
+ 7165 25890
+ 7153 25903
= 25904 25482
+ 7165 25489
+ 7265 25498
= 25906 25907
+ 14092 8
+ 5 18860
= 25909 25910
all 25911
spec 34 7161 4714
spec 25912 7333 25913
spec 25908 112 25914
refl 25902
law 25916
subst 25905 25901 25832 25915 25917
+ 7165 25482
+ 7153 25498
= 25919 25920
spec 25912 25450 25913
spec 25921 25886 25922
subst 25900 25902 25833 25918 25923
refl 25896
law 25925
subst 25899 25895 25833 25924 25926
+ 7165 8
+ 5 25498
= 25928 25929
spec 25912 1 25913
spec 25930 25887 25931
subst 25894 25896 25834 25927 25932
+ 112 25573
+ 7161 25934
+ 127 25576
+ 7165 25936
= 25937 25498
= 25936 1
+ 112 25572
+ 1 25940
+ 127 25575
+ 5 25942
= 25943 8
= 25942 1
+ 112 7333
+ 25450 25946
+ 127 7265
+ 7153 25948
= 25949 25482
spec 8362 7333 8363
refl 25947
law 25952
subst 25950 25946 25886 25951 25953
+ 127 25482
+ 7153 128
= 25955 25956
spec 9355 25450 9356
spec 25957 7333 25958
subst 25945 25947 25887 25954 25959
refl 25941
law 25961
subst 25944 25940 25887 25960 25962
+ 5 128
= 18887 25964
spec 9355 1 9356
spec 25965 25572 25966
subst 25939 25941 25888 25963 25967
refl 25935
law 25969
subst 25938 25934 25888 25968 25970
+ 25777 1
+ 7165 128
= 25972 25973
+ 14092 5
+ 25975 1
= 25976 25909
all 25977
spec 23 7161 4714
spec 25978 112 25979
spec 25974 25573 25980
subst 25885 25935 25889 25971 25981
subst 25885 25889 25834 25933 25982
refl 25881
law 25984
subst 25884 25880 25834 25983 25985
+ 25778 1
+ 7176 25972
= 25987 25988
spec 25505 25451 25506
spec 25989 25573 25990
subst 25831 25881 25835 25986 25991
subst 25831 25835 25784 25879 25992
refl 25827
law 25994
subst 25830 25826 25784 25993 25995
+ 25779 1
+ 17 25987
= 25997 25998
spec 25517 25452 25518
spec 25999 25573 26000
subst 25781 25827 25785 25996 26001
subst 25781 25785 25456 25825 26002
+ 25453 25199
+ 25779 25442
= 26005 25997
= 25442 1
* 25565 1
* 25569 5
= 26009 1
* 25564 1
+ 55 26011
* 25568 5
+ 372 26013
= 26014 1
+ 1 26011
+ 5 26013
= 26017 8
= 26013 1
* 7150 1
+ 26020 7324
* 7152 5
+ 26022 7273
= 26023 1
+ 25450 7324
+ 7153 7273
= 26026 25482
refl 26025
law 26028
subst 26027 7324 7333 11038 26029
= 26023 20566
= 26022 1
* 127 7333
= 7434 1
* 12067 254
* 7161 1
* 5 7324
= 26036 26037
spec 85 127 10991
spec 26038 254 26039
* 10493 254
= 7479 7224
spec 7334 1 7335
refl 26041
law 26044
subst 26042 10493 12067 26043 26045
= 1 7479
spec 7347 1 7348
spec 19929 254 26048
subst 26047 26041 26033 26049 26045
subst 26034 26041 26035 26046 26050
subst 26034 26035 25450 26040 26051
* 127 7324
* 254 7273
= 26054 7324
refl 26053
law 26056
subst 26055 7324 7333 11038 26057
spec 20767 1 20768
subst 26032 26053 26033 26058 26059
subst 26032 26033 25450 26052 26060
refl 26021
law 26062
subst 26031 26020 25450 26061 26063
subst 26024 26025 25572 26030 26064
* 25568 1
+ 20765 6690
= 26066 26067
* 25704 1
+ 20791 59
= 26069 26070
all 26071
spec 80 7150 4714
spec 26072 254 26073
spec 26068 1 26074
subst 26019 26021 25572 26065 26075
refl 26016
law 26077
subst 26018 26011 25572 26076 26078
+ 1 26013
= 26014 26080
refl 26012
law 26082
subst 26081 55 1 20568 26083
subst 26015 26016 25573 26079 26084
* 25569 1
+ 55 26066
= 26086 26087
spec 7707 25564 7708
spec 26088 1 26089
subst 26010 26012 25573 26085 26090
= 25442 64
subst 26092 24403 25565 25760 25445
subst 26007 26008 25573 26091 26093
refl 26004
law 26095
subst 26006 25199 25573 26094 26096
+ 1 25442
= 25448 26098
= 25439 1
= 25439 8361
= 25438 1
= 25438 70
refl 25435
law 26104
subst 26103 24403 25565 25760 26105
subst 26102 25599 25460 25633 26106
refl 25436
law 26108
subst 26101 25435 25460 26107 26109
subst 26100 25485 25453 25521 26110
+ 25436 25199
refl 26112
law 26113
subst 26099 25436 25453 26111 26114
subst 25449 26004 25776 26097 26115
subst 25449 25776 25456 26003 26116
subst 25449 25456 25429 25775 26117
subst 25441 25199 17 25447 26118
subst 25434 25436 471 25437 26119
mp 25430 25431 26120
intro 26121
mp 25427 4714 26122
intro 26123
gen 26124
mp 25422 4714 26125
intro 26126
dne 26127
mp 25419 4714 26128
intro 26129
gen 26130
mp 346 25415 26131
intro 26132
dne 26133
mp 778 25409 26134
intro 26135
intro 26136
intro 26137
gen 26138
gen 26139
gen 26140
gen 26141
gen 26142
mp 788 25402 26143
intro 26144
+ 15434 17
* 888 26146
+ 112 26147
= 26148 1
* 1 10445
* 112 112
* 17 26151
* 1 26152
+ 17 10445
+ 5 26154
+ 26153 26155
+ 26150 26156
+ 19445 26157
+ 64 26158
* 5 26146
+ 26160 112
* 26161 252
+ 26162 17
= 1 26163
= 26163 1
+ 26153 26154
+ 26150 26166
+ 19445 26167
+ 64 26168
+ 26169 5
* 5 12542
* 127 127
* 112 26172
* 5 26173
+ 112 12542
+ 26174 26175
+ 26171 26176
+ 19482 26177
+ 7696 26178
+ 26179 17
= 26180 1
+ 26168 5
+ 64 26182
+ 26178 17
+ 7696 26184
= 26185 20174
= 26184 1
+ 26167 5
+ 19445 26188
+ 26177 17
+ 19482 26190
= 26191 19511
= 26190 1
+ 26166 5
+ 26150 26194
+ 26176 17
+ 26171 26196
+ 26171 1
= 26197 26198
= 26196 1
+ 26154 5
+ 26153 26201
+ 26175 17
+ 26174 26203
+ 26174 1
= 26204 26205
= 26203 1
+ 5 10445
+ 17 26208
+ 112 25
+ 17 113
= 26210 26211
all 25965
spec 34 17 4714
spec 26213 5 26214
spec 26212 10445 26215
+ 17 20158
+ 12542 17
+ 112 26218
= 26219 113
+ 12542 1
+ 1 12542
= 26221 26222
spec 15 10445 4714
spec 26223 5 26224
refl 26217
law 26226
subst 26220 20158 26208 26225 26227
+ 26175 1
+ 112 26221
= 26229 26230
spec 18889 10445 18890
spec 26231 5 26232
subst 26207 26217 26209 26228 26233
subst 26207 26209 26155 26216 26234
refl 26202
law 26236
subst 26206 26201 26155 26235 26237
+ 26176 1
+ 26174 26229
= 26239 26240
* 254 254
* 127 26242
* 17 26243
+ 26244 5
+ 26245 1
+ 26244 8
= 26246 26247
all 26248
spec 23 26153 4714
spec 26249 26154 26250
spec 26241 5 26251
subst 26200 26202 26156 26238 26252
refl 26195
law 26254
subst 26199 26194 26156 26253 26255
+ 26177 1
+ 26171 26239
= 26257 26258
* 17 7150
+ 26260 5
+ 26261 1
+ 26260 8
= 26262 26263
all 26264
spec 23 26150 4714
spec 26265 26166 26266
spec 26259 5 26267
subst 26193 26195 26157 26256 26268
refl 26189
law 26270
subst 26192 26188 26157 26269 26271
+ 26178 1
+ 19482 26257
= 26273 26274
spec 19884 26167 19885
spec 26275 5 26276
subst 26187 26189 26158 26272 26277
refl 26183
law 26279
subst 26186 26182 26158 26278 26280
+ 26179 1
+ 7696 26273
= 26282 26283
spec 21017 26168 21018
spec 26284 5 26285
subst 26181 26183 26159 26281 26286
= 26163 42
= 26162 1
+ 26150 17
+ 64 26290
* 26291 8359
+ 26171 112
+ 7696 26293
* 26294 6447
= 26295 1
+ 64 19445
+ 26297 26167
+ 7696 19482
+ 26299 1
+ 7696 19511
= 26300 26301
spec 21017 19445 21018
spec 26302 26167 26303
* 64 8359
* 26290 8359
+ 26305 26306
* 7696 6447
* 26293 6447
+ 26308 26309
= 26310 1
+ 26297 26306
+ 26299 26309
= 26313 26300
= 26309 1
+ 26150 26153
+ 26316 26154
+ 26171 26174
+ 26318 1
+ 26171 26205
= 26319 26320
spec 26265 26153 26266
spec 26321 26154 26322
* 26150 8359
* 17 8359
+ 26324 26325
* 26171 6447
* 112 6447
+ 26327 26328
= 26329 1
+ 26316 26325
+ 26318 26328
= 26332 26319
= 26328 1
+ 10509 10445
* 112 51
+ 26336 12542
= 26337 26222
refl 26335
law 26339
subst 26338 10509 17 5283 26340
* 112 442
+ 26336 615
= 26342 26343
spec 10496 51 10497
spec 26344 112 26345
subst 26334 26335 26154 26341 26346
refl 26331
law 26348
subst 26333 26325 26154 26347 26349
+ 1 26328
= 26329 26351
= 26327 1
* 26150 51
* 26150 112
+ 26354 26355
* 26171 51
* 26171 127
+ 26357 26358
= 26359 1
+ 26150 26355
+ 26171 26358
= 26362 26198
= 26358 1
* 10445 112
* 1 26365
* 12542 127
* 5 26367
= 26368 59
* 112 10493
= 12545 26370
spec 10473 112 10474
spec 26371 112 26372
refl 26366
law 26374
subst 26369 26365 26152 26373 26375
* 26171 1
* 5 12545
= 26377 26378
spec 85 10445 10991
spec 26379 112 26380
subst 26364 26366 26153 26376 26381
refl 26361
law 26383
subst 26363 26355 26153 26382 26384
+ 1 26358
= 26359 26386
spec 53 26150 4714
refl 26356
law 26389
subst 26387 26354 26150 26388 26390
subst 26360 26361 26316 26385 26391
* 26171 442
+ 26357 26377
= 26393 26394
* 26260 8
* 26260 5
* 26260 1
+ 26397 26398
= 26396 26399
all 26400
spec 74 26150 4714
spec 26401 51 26402
spec 26395 112 26403
subst 26353 26356 26316 26392 26404
refl 26326
law 26406
subst 26352 26324 26316 26405 26407
subst 26330 26331 26317 26350 26408
* 26293 1
+ 26377 615
= 26410 26411
* 26261 1
+ 26398 59
= 26413 26414
all 26415
spec 80 26150 4714
spec 26416 17 26417
spec 26412 8359 26418
subst 26315 26326 26317 26409 26419
subst 26315 26317 26167 26323 26420
refl 26312
law 26422
subst 26314 26306 26167 26421 26423
+ 1 26309
= 26310 26425
= 26308 1
* 64 51
+ 26428 20105
* 7696 51
+ 26430 20108
= 26431 1
+ 64 20105
+ 7696 20108
= 26434 20174
refl 26433
law 26436
subst 26435 20105 19445 20150 26437
+ 1 20108
= 26431 26439
spec 53 64 4714
refl 26429
law 26442
subst 26440 26428 64 26441 26443
subst 26432 26433 26297 26438 26444
* 7696 442
+ 26430 20146
= 26446 26447
spec 20981 51 20982
spec 26448 112 26449
subst 26427 26429 26297 26445 26450
refl 26307
law 26452
subst 26426 26305 26297 26451 26453
subst 26311 26312 26298 26424 26454
* 26294 1
+ 20146 26410
= 26456 26457
spec 20162 26290 20163
spec 26458 8359 26459
subst 26296 26307 26298 26455 26460
subst 26296 26298 26169 26304 26461
* 26291 275
* 26294 252
= 26464 26456
refl 26463
law 26466
subst 26465 275 8359 8378 26467
= 26162 11878
= 26161 1
+ 64 26150
+ 26471 17
+ 7696 26171
+ 26473 1
+ 7696 26198
= 26474 26475
spec 21017 26150 21018
spec 26476 17 26477
= 26161 9362
= 26160 1
* 1 26208
* 5 25
+ 7696 59
= 26482 26483
spec 73 5 10928
spec 26484 10445 26485
= 26160 59
= 26146 1
= 26146 42
spec 12068 17 12069
refl 757
law 26491
subst 26489 671 10445 26490 26492
subst 26488 20158 26208 26225 26493
refl 760
law 26495
subst 26487 757 26208 26494 26496
subst 26480 26481 26471 26486 26497
refl 761
law 26499
subst 26479 760 26471 26498 26500
subst 26470 26472 26291 26478 26501
refl 762
law 26503
subst 26469 761 26291 26502 26504
subst 26289 26463 26292 26468 26505
subst 26289 26292 26169 26462 26506
refl 763
law 26508
subst 26288 762 26169 26507 26509
subst 26165 26170 26159 26287 26510
subst 26164 763 26159 26511 26509
+ 26153 26208
+ 26150 26513
+ 19445 26514
+ 64 26515
+ 17 26516
+ 17 12542
+ 26174 26518
+ 26171 26519
+ 19482 26520
+ 7696 26521
+ 112 26522
= 26523 1
+ 17 26515
+ 64 26525
+ 112 26521
+ 7696 26527
= 26528 20174
= 26527 1
+ 17 26514
+ 19445 26531
+ 112 26520
+ 19482 26533
= 26534 19511
= 26533 1
+ 17 26513
+ 26150 26537
+ 112 26519
+ 26171 26539
= 26540 26198
= 26539 1
+ 26153 26209
+ 112 26518
+ 26174 26544
= 26545 26205
refl 26543
law 26547
subst 26546 26209 26155 26216 26548
+ 112 26205
+ 26174 113
= 26550 26551
spec 26213 26153 26214
spec 26552 26208 26553
subst 26542 26543 26156 26549 26554
refl 26538
law 26556
subst 26541 26537 26156 26555 26557
+ 112 26198
+ 26171 113
= 26559 26560
spec 26213 26150 26214
spec 26561 26513 26562
subst 26536 26538 26157 26558 26563
refl 26532
law 26565
subst 26535 26531 26157 26564 26566
+ 112 19511
+ 19482 113
= 26568 26569
spec 26213 19445 26214
spec 26570 26514 26571
subst 26530 26532 26158 26567 26572
refl 26526
law 26574
subst 26529 26525 26158 26573 26575
+ 112 20174
+ 7696 113
= 26577 26578
spec 26213 64 26214
spec 26579 26515 26580
subst 26524 26526 26159 26576 26581
= 26148 113
= 26147 1
+ 1 10459
+ 51 26585
* 26586 26208
+ 5 7320
+ 51 26588
* 26589 26518
= 26590 1
+ 19445 26316
+ 64 26592
+ 26208 26593
+ 19482 26318
+ 7696 26595
+ 26518 26596
= 26597 1
+ 26153 10445
+ 26150 26599
+ 19445 26600
+ 64 26601
+ 5 26602
+ 26174 12542
+ 26171 26604
+ 19482 26605
+ 7696 26606
+ 17 26607
= 26608 1
+ 5 26601
+ 64 26610
+ 17 26606
+ 7696 26612
= 26613 20174
= 26612 1
+ 5 26600
+ 19445 26616
+ 17 26605
+ 19482 26618
= 26619 19511
= 26618 1
+ 5 26599
+ 26150 26622
+ 17 26604
+ 26171 26624
= 26625 26198
+ 17 26205
+ 26174 25
= 26627 26628
spec 25807 26153 25808
spec 26629 10445 26630
refl 26623
law 26632
subst 26626 26622 26513 26631 26633
+ 17 26198
+ 26171 25
= 26635 26636
spec 25807 26150 25808
spec 26637 26599 26638
subst 26621 26623 26514 26634 26639
refl 26617
law 26641
subst 26620 26616 26514 26640 26642
+ 17 19511
+ 19482 25
= 26644 26645
spec 25807 19445 25808
spec 26646 26600 26647
subst 26615 26617 26515 26643 26648
refl 26611
law 26650
subst 26614 26610 26515 26649 26651
+ 17 20174
+ 7696 25
= 26653 26654
spec 25807 64 25808
spec 26655 26601 26656
subst 26609 26611 26516 26652 26657
+ 10445 26593
+ 5 26659
+ 12542 26596
+ 17 26661
= 26662 25
= 26661 1
+ 10445 26592
+ 64 26665
+ 12542 26595
+ 7696 26667
= 26668 20174
= 26667 1
+ 10445 26316
+ 19445 26671
+ 12542 26318
+ 19482 26673
= 26674 19511
= 26673 1
+ 10445 26153
+ 26150 26677
+ 12542 26174
+ 26171 26679
= 26680 26198
spec 26223 26153 26224
refl 26678
law 26683
subst 26681 26677 26599 26682 26684
+ 12542 26198
+ 26171 26221
= 26686 26687
+ 7150 8
+ 7150 1
+ 5 26690
= 26689 26691
all 26692
spec 34 10445 4714
spec 26693 26150 26694
spec 26688 26153 26695
subst 26676 26678 26600 26685 26696
refl 26672
law 26698
subst 26675 26671 26600 26697 26699
+ 12542 19511
+ 19482 26221
= 26701 26702
spec 26693 19445 26694
spec 26703 26316 26704
subst 26670 26672 26601 26700 26705
refl 26666
law 26707
subst 26669 26665 26601 26706 26708
+ 12542 20174
+ 7696 26221
= 26710 26711
spec 26693 64 26694
spec 26712 26592 26713
subst 26664 26666 26602 26709 26714
refl 26660
law 26716
subst 26663 26659 26602 26715 26717
+ 26518 1
+ 17 26221
= 26719 26720
spec 25517 10445 25518
spec 26721 26593 26722
subst 26598 26660 26603 26718 26723
subst 26598 26603 26516 26658 26724
* 51 26208
* 26585 26208
+ 26726 26727
* 51 26518
* 26588 26518
+ 26729 26730
= 26731 1
+ 26208 26727
+ 26518 26730
= 26734 26719
= 26730 1
+ 19445 26153
+ 26471 26737
+ 19482 26174
+ 26473 26739
= 26740 1
+ 26150 26737
+ 64 26742
+ 26171 26739
+ 7696 26744
= 26745 20174
+ 26171 19511
+ 19482 26198
= 26747 26748
+ 26260 1
+ 5 26750
= 26263 26751
all 26752
spec 34 26150 4714
spec 26753 19445 26754
spec 26749 26153 26755
refl 26743
law 26757
subst 26746 26742 26592 26756 26758
spec 26476 26737 26477
subst 26741 26743 26593 26759 26760
* 10459 26208
+ 26481 26762
* 5 26518
* 7320 26518
+ 26764 26765
= 26766 1
+ 26471 26762
+ 26473 26765
= 26769 26474
= 26765 1
* 10459 5
* 10459 10445
+ 26772 26773
* 7320 17
* 7320 12542
+ 26775 26776
= 26777 1
+ 19445 26773
+ 19482 26776
= 26780 19511
= 26776 1
* 112 10445
* 1 26783
* 127 12542
* 5 26785
= 26786 59
= 26785 1
* 671 112
* 15434 127
= 26790 12067
refl 26789
law 26792
subst 26791 671 10445 26490 26793
= 1 26790
* 15434 1
* 127 615
= 26796 26797
spec 19930 17 19931
spec 26798 112 26799
subst 26795 26789 26783 26800 26793
subst 26788 26789 26365 26794 26801
subst 26788 26365 26152 26373 26802
refl 26784
law 26804
subst 26787 26783 26152 26803 26805
* 7320 1
* 5 10493
= 26807 26808
spec 85 112 10991
spec 26809 10445 26810
subst 26782 26784 26153 26806 26811
refl 26779
law 26813
subst 26781 26773 26153 26812 26814
+ 1 26776
= 26777 26816
= 26775 1
* 1 148
* 5 146
= 26820 59
refl 26819
law 26822
subst 26821 148 10982 12070 26823
spec 26809 5 26810
subst 26818 26819 19445 26824 26825
refl 26774
law 26827
subst 26817 26772 19445 26826 26828
subst 26778 26779 26737 26815 26829
* 7320 25
+ 26775 26807
= 26831 26832
* 7322 8
* 7322 5
+ 26835 7323
= 26834 26836
all 26837
spec 74 10459 4714
spec 26838 5 26839
spec 26833 10445 26840
subst 26771 26774 26737 26830 26841
refl 26768
law 26843
subst 26770 26762 26737 26842 26844
+ 1 26765
= 26766 26846
refl 26763
law 26848
subst 26847 26481 26471 26486 26849
subst 26767 26768 26738 26845 26850
* 26588 1
+ 59 26807
= 26852 26853
spec 79 10459 25671
spec 26854 26208 26855
subst 26736 26763 26738 26851 26856
subst 26736 26738 26593 26761 26857
refl 26733
law 26859
subst 26735 26727 26593 26858 26860
+ 1 26730
= 26731 26862
= 26729 1
+ 372 10544
* 51 12542
+ 7695 26866
= 26867 1
+ 5 10544
+ 17 26866
= 26870 25
spec 56 10445 4714
refl 26869
law 26873
subst 26871 10544 10445 26872 26874
+ 1 26866
= 26867 26876
refl 26865
law 26878
subst 26877 372 5 7700 26879
subst 26868 26869 26208 26875 26880
* 51 25
+ 7695 55
= 26882 26883
spec 20084 5 20085
spec 26884 10445 26885
subst 26864 26865 26208 26881 26886
refl 26728
law 26888
subst 26863 26726 26208 26887 26889
subst 26732 26733 26594 26861 26890
* 26589 1
+ 55 26852
= 26892 26893
spec 7707 26585 7708
spec 26894 26208 26895
subst 26591 26728 26594 26891 26896
subst 26591 26594 26516 26725 26897
* 26586 757
* 26589 26146
= 26900 26892
refl 26899
law 26902
subst 26901 757 26208 26494 26903
* 1 26146
= 26147 26905
= 888 1
+ 26585 51
+ 26588 51
= 26909 1
+ 51 10459
+ 1 26911
+ 5 442
= 26913 13486
spec 34 1 4714
spec 33 51 26915
spec 26914 10459 26916
+ 10459 51
+ 1 26918
+ 7320 51
+ 5 26920
= 26921 8
+ 7320 1
+ 1 7320
= 26923 26924
spec 15 10459 4714
spec 26925 51 26926
refl 26919
law 26928
subst 26922 26918 26911 26927 26929
+ 26588 1
+ 5 26923
= 26931 26932
spec 22 10459 25558
spec 26933 51 26934
subst 26910 26919 26912 26930 26935
subst 26910 26912 26586 26917 26936
s 26585
= 1 26909
+ 26585 0
s 26940
+ 26588 0
s 26942
= 26943 193
add0 26585
law 26945
refl 26941
law 26947
subst 26944 26940 26585 26946 26948
addS 26585 0
law 26950
subst 26910 26941 26938 26949 26951
refl 26908
law 26953
subst 26939 26908 26938 26952 26954
= 888 193
= 260 1
* 8359 1
* 6447 5
= 26959 1
+ 55 615
+ 372 4173
= 26962 1
+ 1 615
+ 5 4173
= 26965 8
spec 12068 1 12069
refl 26964
law 26968
subst 26966 615 10459 26967 26969
+ 1 4173
= 26962 26971
refl 26961
law 26973
subst 26972 55 1 20568 26974
subst 26963 26964 26585 26970 26975
spec 12082 1 12083
subst 26960 26961 26585 26976 26977
= 260 64
refl 280
law 26980
subst 26979 275 8359 8378 26981
subst 26957 26958 26585 26978 26982
refl 756
law 26984
subst 26956 280 26585 26983 26985
subst 26907 26938 26908 26955 26986
subst 26907 26908 26586 26937 26987
refl 758
law 26989
subst 26906 756 26586 26988 26990
subst 26584 26899 26587 26904 26991
subst 26584 26587 26516 26898 26992
refl 759
law 26994
subst 26583 758 26516 26993 26995
subst 26149 26517 26159 26582 26996
subst 26149 26159 763 26512 26997
gen 26998
gen 26999
gen 27000
gen 27001
mp 768 26145 27002
intro 27003
imp 737 24997
all 27005
imp 27006 89
all 27007
imp 27008 89
imp 204 27009
all 27010
spec 27010 1 4714
spec 92 1 4714
mp 92 27012 27013
intro 27014
imp 292 24997
all 27016
imp 27017 89
all 27018
imp 27019 89
imp 248 27020
imp 27010 27021
all 27022
imp 1624 746
all 27024
imp 27025 89
all 27026
imp 27027 89
imp 97 27028
ind 27010
* 6 112
s 27031
* 27032 1
* 308 0
s 27034
= 27033 27035
imp 27036 89
all 27037
imp 27038 89
imp 1624 27039
all 27040
spec 27026 0 4714
spec 181 1 4714
imp 97 186
imp 390 27044
all 21186
spec 125 193 4714
spec 27046 0 27047
spec 27045 1 27048
mp 1624 27049 4714
mp 97 27050 16263
mp 180 27043 27051
intro 27052
dne 27053
intro 27054
gen 27055
mp 27041 27042 27056
intro 27057
intro 27058
mp 27029 27030 27059
spec 24938 5 24939
mp 102 27061 24941
mp 248 27062 4714
mp 204 4714 27063
* 24438 17
s 27065
= 25007 27066
imp 27067 89
all 27068
imp 27069 89
imp 9163 27070
all 27071
imp 27072 89
all 27073
imp 27074 89
* 698 5
= 27076 25200
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
all 27081
* 812 5
= 27083 25212
imp 27084 89
all 27085
imp 27086 89
imp 27087 89
all 27088
imp 27089 89
imp 2282 27090
imp 17524 27091
imp 24436 27092
imp 24429 27093
imp 24010 24486
imp 606 27095
all 27096
* 907 5
s 25238
= 27098 27099
imp 27100 89
all 27101
imp 27102 89
imp 27103 89
all 27104
imp 27105 89
imp 248 27106
imp 9754 27107
imp 27097 27108
imp 24482 27109
all 27110
= 442 508
imp 27112 89
all 27113
imp 27114 89
= 59 912
imp 27116 89
all 27117
imp 27118 89
imp 686 27119
imp 606 27120
all 27121
* 940 5
* 23744 1
s 27124
= 27123 27125
imp 27126 89
all 27127
imp 27128 89
imp 27129 89
all 27130
imp 27131 89
imp 248 27132
imp 234 27133
imp 27122 27134
imp 27115 27135
all 27136
all 27137
spec 714 112 4714
spec 27138 17 27139
spec 27111 17 27140
spec 27094 5 27141
mp 682 27142 4714
mp 693 27143 4714
spec 92 17 4714
mp 17468 27144 27145
mp 962 27146 4714
= 7 255
imp 27148 89
all 27149
imp 27150 89
* 25342 17
s 27152
= 25370 27153
imp 27154 89
all 27155
imp 27156 89
imp 27151 27157
all 27158
imp 27159 89
all 27160
imp 27161 89
* 24691 1
* 24722 17
s 27164
= 27163 27165
imp 27166 89
all 27167
imp 27168 89
imp 3222 27169
all 27170
imp 27171 89
all 27172
imp 27173 89
* 127 27153
+ 27175 17
* 25342 27176
s 27177
= 25370 27178
imp 27179 89
all 27180
imp 27181 89
imp 27151 27182
all 27183
* 17 25200
+ 27185 1
spec 27172 27186 4714
* 940 1
= 27188 5
imp 27189 89
all 27190
imp 27191 89
s 25442
* 25061 27193
* 112 27193
+ 27195 5
* 24438 27196
s 27197
= 1 27178
* 25342 1
s 27200
* 127 27201
+ 27202 1
* 25342 27203
s 27204
* 25344 27201
= 27205 27206
* 24722 1
s 27208
* 5 27209
+ 27210 1
* 24722 27211
s 27212
* 24722 5
s 27214
* 27215 27209
= 27213 27216
all 27217
spec 725 24438 4714
spec 27218 112 27219
spec 27207 5 27220
refl 27198
law 27222
subst 27199 27198 27194 27221 27223
imp 6694 89
* 25344 27153
= 25370 27226
imp 27227 89
all 27228
imp 27229 89
* 24722 254
s 27231
= 27188 27232
imp 27233 89
all 27234
imp 27235 89
* 27232 5
= 27188 27237
imp 27238 89
all 27239
imp 27240 89
imp 27236 27241
= 25294 17
imp 27243 89
all 27244
imp 27245 89
= 25294 69
imp 27247 89
all 27248
imp 27249 89
imp 27246 27250
all 27251
* 193 471
s 27253
spec 626 27254 4714
spec 27252 25061 27255
spec 27242 27193 27256
= 27163 27232
imp 27258 89
all 27259
imp 27260 89
imp 2561 27261
spec 27262 1 4714
spec 210 1 4714
spec 209 127 27264
spec 629 1 4714
spec 628 127 27266
mp 27151 27267 4714
mp 9707 27265 27268
mp 27225 27269 4714
mp 2474 27263 27270
mp 25374 27257 27271
mp 27230 4714 27272
intro 27273
* 24722 112
s 27275
* 27232 27276
= 27163 27277
imp 27278 89
all 27279
imp 27280 89
subst 14472 1 127 4714 14523
* 472 912
s 27283
* 27284 1
= 27285 5
imp 27286 89
all 27287
imp 27288 89
* 27193 25061
= 1 27226
* 25344 1
* 1 25344
= 27292 27293
spec 66 25061 4714
spec 27294 27193 27295
refl 27194
law 27297
subst 27291 27194 27290 27296 27298
* 23714 1
= 27300 27153
imp 27301 89
all 27302
imp 27303 89
= 27285 27276
imp 27305 89
all 27306
imp 27307 89
* 27276 5
= 27285 27309
imp 27310 89
all 27311
imp 27312 89
imp 27308 27313
* 1032 945
s 27315
* 27316 1
= 27317 17
imp 27318 89
all 27319
imp 27320 89
= 27317 69
imp 27322 89
all 27323
imp 27324 89
imp 27321 27325
all 27326
spec 626 23685 4714
spec 27327 27193 27328
spec 27314 25061 27329
* 23685 17
= 27331 27193
spec 27302 17 4714
mp 27332 27333 4714
intro 27334
mp 27304 27330 27335
subst 27289 27290 27194 27299 27336
subst 27281 127 1 27282 27337
mp 27230 4714 27338
intro 27339
mp 27225 27274 27340
intro 27341
dne 27342
subst 27192 27194 27198 27224 27343
intro 27344
gen 27345
mp 27184 27187 27346
intro 27347
mp 27174 4714 27348
intro 27349
gen 27350
mp 27079 4714 27351
intro 27352
dne 27353
mp 27162 4714 27354
intro 27355
gen 27356
mp 27082 27147 27357
intro 27358
dne 27359
mp 27075 4714 27360
intro 27361
gen 27362
mp 27008 27064 27363
intro 27364
dne 27365
intro 27366
intro 27367
gen 27368
mp 27023 27060 27369
mp 27011 27015 27370
intro 27371
intro 27372
gen 27373
gen 27374
mp 755 27004 27375
intro 27376
s 148
* 17 27378
+ 27379 5
* 112 27380
s 27381
= 27382 1
* 17 17
* 5 27384
* 1 27385
+ 7587 7696
+ 27386 27387
+ 51 27388
s 671
* 27390 27378
= 1 27391
= 27391 1
+ 51 7696
+ 51 7587
* 27394 27395
+ 51 10445
+ 51 10982
* 27397 27398
= 27399 1
+ 27386 7696
+ 27395 27401
* 5 26152
+ 27403 10445
+ 27398 27404
= 27405 1
+ 7587 27401
+ 51 27407
+ 10982 27404
+ 51 27409
= 27410 442
+ 27403 1
+ 10982 27412
+ 27403 10984
= 27413 27414
+ 19481 8
+ 19481 1
+ 5 27417
= 27416 27418
all 27419
spec 34 7587 4714
spec 27420 27386 27421
spec 27415 7696 27422
refl 27408
law 27424
subst 27411 27407 27388 27423 27425
+ 27398 1
+ 51 10984
= 27427 27428
spec 13488 7587 13489
spec 27429 27401 27430
subst 27406 27408 27389 27426 27431
* 51 27395
* 7696 27395
+ 27433 27434
* 51 27398
* 10445 27398
+ 27436 27437
= 27438 1
+ 27395 27434
+ 27398 27437
= 27441 27427
= 27437 1
+ 7696 27386
+ 1 10445
= 10447 27445
spec 15 7696 4714
spec 27446 27386 27447
* 7696 7587
+ 26430 27449
* 10445 51
* 10445 10982
+ 27451 27452
= 27453 1
+ 7696 27449
+ 10445 27452
= 27456 10447
= 27452 1
* 1 27384
* 5 27459
* 5 26151
* 17 27461
= 27462 1
* 64 27384
spec 20148 27384 20149
* 59 27384
* 69 26151
* 1 26151
= 27467 27468
refl 27466
law 27470
subst 27469 59 64 20184 27471
= 1 27467
spec 84 27384 20189
subst 27473 27466 27460 27474 27471
subst 27463 27466 27464 27472 27475
subst 27463 27464 27386 27465 27476
* 17 7587
* 5 27478
* 112 10982
* 17 27480
= 27481 70
= 27480 1
* 7587 17
spec 10990 17 10992
* 70 17
* 148 112
= 27487 10459
refl 27486
law 27489
subst 27488 70 7587 10997 27490
= 1 27487
spec 7216 17 11002
subst 27492 27486 27478 27493 27490
subst 27483 27486 27484 27491 27494
subst 27483 27484 27459 27485 27495
refl 27479
law 27497
subst 27482 27478 27459 27496 27498
spec 10453 7587 10454
subst 27458 27479 27460 27499 27500
subst 27458 27460 27386 27477 27501
refl 27455
law 27503
subst 27457 27449 27386 27502 27504
+ 1 27452
= 27453 27506
spec 53 7696 4714
refl 27450
law 27509
subst 27507 26430 7696 27508 27510
subst 27454 27455 27444 27505 27511
* 10445 442
+ 27451 10451
= 27513 27514
* 12542 8
* 12542 5
+ 27517 12545
= 27516 27518
all 27519
spec 74 7696 4714
spec 27520 51 27521
spec 27515 7587 27522
subst 27443 27450 27444 27512 27523
subst 27443 27444 27401 27448 27524
refl 27440
law 27526
subst 27442 27434 27401 27525 27527
+ 1 27437
= 27438 27529
= 27436 1
* 51 7587
+ 21206 27532
* 51 10982
+ 21206 27534
= 27535 1
+ 51 27532
+ 51 27534
= 27538 442
spec 56 7587 4714
refl 27537
law 27541
subst 27539 27532 7587 27540 27542
+ 1 27534
= 27535 27544
refl 27533
law 27546
subst 27545 21206 51 21207 27547
subst 27536 27537 27395 27543 27548
* 51 442
+ 21206 55
= 27550 27551
spec 20084 51 20085
spec 27552 7587 27553
subst 27531 27533 27395 27549 27554
refl 27435
law 27556
subst 27530 27433 27395 27555 27557
subst 27439 27440 27402 27528 27558
* 27397 1
+ 55 10451
= 27560 27561
spec 7707 7696 7708
spec 27562 27395 27563
subst 27400 27435 27402 27559 27564
subst 27400 27402 27389 27432 27565
* 27394 716
* 27397 27378
= 27568 27560
= 27378 1
+ 7587 51
= 10984 11732
spec 15 7587 4714
spec 27572 51 27573
s 7587
+ 10982 51
= 1 27576
= 27576 1
+ 7587 0
s 27579
+ 10982 0
s 27581
= 27582 193
add0 7587
law 27584
refl 27580
law 27586
subst 27583 27579 7587 27585 27587
addS 7587 0
law 27589
subst 27578 27580 27575 27588 27590
refl 27571
law 27592
subst 27577 27571 27575 27591 27593
= 27378 193
refl 716
law 27596
subst 27595 70 7587 10997 27597
subst 27570 27575 27571 27594 27598
subst 27570 27571 27395 27574 27599
refl 27567
law 27601
subst 27569 716 27395 27600 27602
* 1 27378
= 27391 27604
= 27390 1
+ 7696 51
spec 27446 51 27447
s 7696
+ 10445 51
= 1 27610
= 27610 1
+ 7696 0
s 27613
+ 10445 0
s 27615
= 27616 193
add0 7696
law 27618
refl 27614
law 27620
subst 27617 27613 7696 27619 27621
addS 7696 0
law 27623
subst 27612 27614 27609 27622 27624
refl 27607
law 27626
subst 27611 27607 27609 27625 27627
= 27390 193
refl 721
law 27630
subst 27629 69 7696 10462 27631
subst 27606 27609 27607 27628 27632
subst 27606 27607 27394 27608 27633
refl 722
law 27635
subst 27605 721 27394 27634 27636
subst 27393 27567 27396 27603 27637
subst 27393 27396 27389 27566 27638
subst 27392 722 27389 27639 27636
+ 27388 51
+ 10982 10445
+ 27403 27642
+ 27643 51
= 27644 1
+ 51 27387
+ 27386 27646
+ 27403 442
+ 51 27412
= 27648 27649
* 17 26173
+ 27651 8
+ 27651 1
+ 5 27653
= 27652 27654
all 27655
spec 34 27386 4714
spec 27656 51 27657
spec 27650 27387 27658
+ 27387 51
+ 27386 27660
+ 27642 51
+ 27403 27662
= 27663 27412
= 27662 1
+ 7587 27394
+ 10982 442
= 27667 27428
spec 27420 51 27421
spec 27668 7696 27669
+ 7587 27607
+ 10982 27610
= 27672 10984
refl 27671
law 27674
subst 27673 27607 27394 27608 27675
+ 27642 1
+ 10982 10447
= 27677 27678
+ 19481 5
+ 27680 1
= 27681 27416
all 27682
spec 23 7587 4714
spec 27683 7696 27684
spec 27679 51 27685
subst 27665 27671 27666 27676 27686
subst 27665 27666 27646 27670 27687
refl 27661
law 27689
subst 27664 27660 27646 27688 27690
+ 27643 1
+ 27403 27677
= 27692 27693
+ 27651 5
+ 27695 1
= 27696 27652
all 27697
spec 23 27386 4714
spec 27698 27387 27699
spec 27694 51 27700
subst 27645 27661 27647 27691 27701
subst 27645 27647 27389 27659 27702
s 27388
= 1 27644
+ 27388 0
s 27706
+ 27643 0
s 27708
= 27709 193
add0 27388
law 27711
refl 27707
law 27713
subst 27710 27706 27388 27712 27714
addS 27388 0
law 27716
subst 27645 27707 27704 27715 27717
refl 27641
law 27719
subst 27705 27641 27704 27718 27720
= 27382 193
= 27381 1
* 1 7696
+ 27724 5
+ 1 27725
* 17 27726
* 5 10445
+ 27728 17
+ 5 27729
* 112 27730
= 27731 1
* 17 27725
+ 70 27733
* 112 27729
+ 148 27735
= 27736 1
+ 7587 27733
+ 10982 27735
= 27739 10984
= 27735 1
* 17 27724
+ 27742 69
* 112 27728
+ 27744 671
= 27745 1
+ 27386 69
+ 27403 671
= 27748 27412
refl 27747
law 27750
subst 27749 69 7696 10462 27751
+ 1 671
= 27745 27753
= 27744 1
* 17 7696
* 1 27756
* 5 26783
= 27758 59
= 26783 1
* 7696 17
spec 10453 17 10454
* 69 17
= 26789 10459
refl 27763
law 27765
subst 27764 69 7696 10462 27766
= 1 26789
spec 10469 17 10475
subst 27768 27763 27756 27769 27766
subst 27760 27763 27761 27767 27770
subst 27760 27761 27385 27762 27771
refl 27757
law 27773
subst 27759 27756 27385 27772 27774
* 7587 7696
spec 10990 7696 10992
* 70 7696
* 148 10445
= 27779 26150
refl 27778
law 27781
subst 27780 70 7587 10997 27782
= 1 27779
spec 7216 7696 11002
subst 27784 27778 27742 27785 27782
subst 27755 27778 27776 27783 27786
subst 27755 27776 27757 27777 27787
subst 27755 27757 27386 27775 27788
refl 27743
law 27790
subst 27754 27742 27386 27789 27791
subst 27746 27747 27401 27752 27792
+ 27728 1
* 112 27794
+ 27744 615
= 27795 27796
spec 10496 27724 10497
spec 27797 5 27798
subst 27741 27743 27401 27793 27799
refl 27738
law 27801
subst 27740 27733 27401 27800 27802
+ 1 27735
= 27736 27804
refl 27734
law 27806
subst 27805 70 7587 10997 27807
subst 27737 27738 27407 27803 27808
spec 10522 27725 11016
subst 27732 27734 27407 27809 27810
subst 27732 27407 27388 27423 27811
= 27381 615
= 27380 1
+ 27725 1
+ 27729 5
= 27816 1
+ 27724 13
+ 27728 8
+ 5 27794
= 27819 27820
* 17 12542
+ 27822 8
+ 27822 1
+ 5 27824
= 27823 27825
all 27826
spec 34 27724 4714
spec 27827 1 27828
spec 27821 5 27829
+ 27724 8
+ 27728 18
= 27832 27794
refl 27831
law 27834
subst 27833 8 13 25765 27835
+ 27729 1
+ 27728 25
= 27837 27838
+ 27822 5
+ 27840 1
= 27841 27823
all 27842
spec 23 27724 4714
spec 27843 5 27844
spec 27839 1 27845
subst 27817 27831 27818 27836 27846
subst 27817 27818 27726 27830 27847
= 27380 13
= 27379 1
* 5 27395
* 17 27398
= 27852 1
+ 5 27724
spec 7691 27724 7692
* 5 7587
+ 10507 27856
* 17 10982
+ 10509 27858
= 27859 1
+ 5 27856
+ 17 27858
= 27862 25
= 27858 1
* 64 17
spec 20148 17 20149
* 59 17
* 69 112
= 27868 10459
refl 27867
law 27870
subst 27869 59 64 20184 27871
= 1 27868
spec 84 17 20189
subst 27873 27867 27856 27874 27871
subst 27864 27867 27865 27872 27875
subst 27864 27865 27724 27866 27876
refl 27861
law 27878
subst 27863 27856 27724 27877 27879
+ 1 27858
= 27859 27881
refl 27857
law 27883
subst 27882 10507 5 10513 27884
subst 27860 27861 27854 27880 27885
spec 10519 7587 10525
subst 27853 27857 27854 27886 27887
subst 27853 27854 27725 27855 27888
= 27379 70
refl 717
law 27891
subst 27890 716 27395 27600 27892
subst 27850 27851 27725 27889 27893
refl 718
law 27895
subst 27849 717 27725 27894 27896
subst 27814 27815 27726 27848 27897
refl 719
law 27899
subst 27813 718 27726 27898 27900
subst 27723 27727 27388 27812 27901
refl 720
law 27903
subst 27722 719 27388 27902 27904
subst 27383 27704 27641 27721 27905
subst 27383 27641 27389 27703 27906
subst 27383 27389 722 27640 27907
gen 27908
gen 27909
gen 27910
mp 726 27377 27911
intro 27912
* 23051 5
* 23685 1
s 27915
= 27914 27916
imp 27917 89
all 27918
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
= 58 254
imp 27924 89
all 27925
spec 24435 193 4714
spec 446 1 4714
mp 446 27927 27928
imp 858 186
imp 15837 27930
spec 27046 17 27047
spec 27931 112 27932
+ 193 5
= 27934 17
spec 735 5 4714
+ 6 17
= 27937 1
+ 51 13
+ 168 5
= 1 27940
= 27940 1
+ 9341 5
= 27943 1
+ 51 18
= 27945 442
refl 13486
law 27947
subst 27946 8 13 25765 27948
+ 9341 1
+ 51 25
= 27950 27951
spec 13488 5 13489
spec 27952 1 27953
subst 27944 13486 27939 27949 27954
= 27940 13
= 168 1
spec 7691 51 7692
= 1 2905
= 2905 1
= 9369 193
refl 7728
law 27962
subst 27961 7727 5 18053 27963
addS 5 0
law 27965
subst 27960 7728 6 27964 27966
refl 7674
law 27968
subst 27959 7674 6 27967 27969
subst 27957 7674 7687 27958 27970
refl 7
law 27972
subst 27956 6 7687 27971 27973
subst 27942 13485 27939 27955 27974
subst 27941 7 27939 27975 27973
+ 442 5
spec 13488 1 13489
spec 13487 5 27978
= 27937 42
refl 27934
law 27981
subst 27980 193 442 7741 27982
subst 27938 27977 27939 27979 27983
subst 27938 27939 7 27976 27984
subst 27938 7 17 4714 27985
mp 27935 27936 27986
intro 27987
mp 737 27933 27988
mp 1321 27989 4714
mp 2282 27929 27990
* 24577 5
s 27300
= 27992 27993
imp 27994 89
all 27995
imp 27996 89
imp 27997 89
all 27998
imp 27999 89
* 23051 1
* 23050 23050
* 23050 28002
s 28003
= 28001 28004
imp 28005 89
all 28006
= 442 23050
imp 28008 89
all 28009
imp 28010 89
spec 669 694 4714
spec 22578 254 22579
mp 22568 28013 9164
mp 24482 28014 4714
mp 28011 28012 28015
* 255 912
s 28017
* 28018 5
s 27285
= 28019 28020
imp 28021 89
all 28022
imp 28023 89
imp 28024 89
all 28025
imp 28026 89
* 252 24576
* 11719 28028
+ 28029 5
* 24577 28030
= 28031 27993
imp 28032 89
all 28033
imp 28034 89
* 275 23050
* 2779 28036
+ 28037 1
spec 28025 28038 4714
* 23051 28038
* 23685 28037
s 28041
= 28040 28042
spec 28033 28037 4714
= 28031 1
* 23051 28037
+ 28046 28001
* 24577 28029
+ 28048 27992
= 28049 1
+ 28046 28004
* 24576 24576
* 24576 28052
s 28053
+ 28048 28054
= 28055 1
* 811 28037
s 28057
+ 28046 28058
* 23598 28029
s 28060
+ 28048 28061
= 28062 1
+ 23051 811
* 28064 28037
s 28065
+ 24577 23598
* 28067 28029
s 28068
* 1 28029
s 28070
= 28069 28071
= 1 23714
= 23714 1
+ 275 168
* 28075 471
s 28076
+ 252 275
* 28078 508
s 28079
= 28080 1
+ 23050 811
s 28082
= 1 28067
+ 24577 1
+ 24576 1
s 28086
= 28085 28087
spec 11 23050 4714
spec 28088 811 28089
refl 28064
law 28091
subst 28084 28064 28083 28090 28092
= 28080 193
* 28078 1
+ 263 280
= 28095 28096
+ 255 5
* 28098 1
+ 18162 59
= 28099 28100
all 28101
spec 80 275 4714
spec 28102 168 28103
spec 28097 471 28104
refl 28077
law 28106
subst 28094 28076 28082 28105 28107
subst 28081 28083 28064 28093 28108
s 7258
= 23714 28110
s 1852
= 1 28078
addS 275 17
law 28114
refl 28075
law 28116
subst 28113 28075 28112 28115 28117
= 255 193
+ 252 112
= 1 28120
refl 1852
law 28122
subst 28121 1852 127 4714 28123
refl 252
law 28125
subst 28119 127 1852 28124 28126
subst 6470 28112 28075 28118 28127
refl 23685
law 28129
subst 28111 252 28075 28128 28130
subst 28074 28077 28064 28109 28131
subst 28073 23685 28064 28132 28130
refl 28066
law 28134
subst 28072 28064 23685 28133 28135
+ 28046 28057
s 28137
+ 28048 28060
s 28139
= 28140 193
= 1 28068
* 28067 1
* 24577 1
* 23598 1
+ 28144 28145
= 28143 28146
+ 28018 5
* 28148 1
* 28018 1
+ 28150 59
= 28149 28151
all 28152
spec 80 23051 4714
spec 28153 811 28154
spec 28147 28037 28155
refl 28065
law 28157
subst 28142 28065 28137 28156 28158
refl 28138
law 28160
subst 28141 28137 28065 28159 28161
addS 28046 28057
law 28163
subst 28063 28138 28066 28162 28164
subst 28063 28066 28042 28136 28165
+ 28048 193
= 28055 28167
= 1 28060
= 28060 1
* 168 2779
* 471 28036
* 28171 28172
* 508 28028
* 1 28174
= 28175 28053
* 275 11719
= 1 28177
= 28177 1
* 275 391
* 252 22792
= 28181 263
refl 28180
law 28183
subst 28182 391 471 4714 28184
+ 27728 10982
+ 7696 28186
+ 5 28187
= 1 28181
= 28181 1
+ 5 7696
* 8359 28191
* 6447 26154
= 28193 1
+ 28191 28186
+ 26154 1
+ 17 10447
= 28196 28197
spec 25517 7696 25518
spec 28198 28186 28199
* 51 28191
* 112 28191
+ 28201 28202
* 51 26154
* 127 26154
+ 28204 28205
= 28206 1
+ 28191 28202
+ 26154 28205
= 28209 28196
= 28205 1
+ 10982 27728
+ 1 19481
= 27417 28213
spec 15 10982 4714
spec 28214 27728 28215
* 112 7696
+ 148 28217
* 127 10445
+ 146 28219
= 28220 1
+ 10982 28217
+ 19481 28219
= 28223 27417
= 28219 1
* 5 671
* 17 15434
= 28227 70
refl 28226
law 28229
subst 28228 671 10445 26490 28230
* 10982 17
* 19481 1
* 17 10493
= 28233 28234
spec 7217 112 7218
spec 28235 17 28236
* 148 17
* 146 112
= 28239 10459
refl 28238
law 28241
subst 28240 148 10982 12070 28242
= 1 28239
* 146 1
* 127 70
= 28245 28246
spec 19930 5 19931
spec 28247 17 28248
subst 28244 28238 28217 28249 28242
subst 28225 28238 28232 28243 28250
subst 28225 28232 28226 28237 28251
subst 28225 28226 27728 28231 28252
refl 28222
law 28254
subst 28224 28217 27728 28253 28255
+ 1 28219
= 28220 28257
refl 28218
law 28259
subst 28258 148 10982 12070 28260
subst 28221 28222 28212 28256 28261
* 127 25
+ 146 10493
= 28263 28264
* 254 8
+ 4358 7324
= 28266 28267
all 28268
spec 74 112 4714
spec 28269 5 28270
spec 28265 7696 28271
subst 28211 28218 28212 28262 28272
subst 28211 28212 28186 28216 28273
refl 28208
law 28275
subst 28210 28202 28186 28274 28276
+ 1 28205
= 28206 28278
= 28204 1
+ 372 10541
+ 7695 10544
= 28282 1
+ 5 10541
+ 17 10544
= 28285 25
refl 28284
law 28287
subst 28286 10541 7696 10579 28288
+ 1 10544
= 28282 28290
refl 28281
law 28292
subst 28291 372 5 7700 28293
subst 28283 28284 28191 28289 28294
spec 26884 7696 26885
subst 28280 28281 28191 28295 28296
refl 28203
law 28298
subst 28279 28201 28191 28297 28299
subst 28207 28208 28195 28277 28300
spec 12082 28191 12083
subst 28194 28203 28195 28301 28302
subst 28194 28195 28188 28200 28303
* 8359 391
* 6447 22792
= 28306 12080
= 22792 1
* 9341 5
* 8359 17
= 28310 1
+ 372 69
+ 7695 671
= 28313 1
+ 5 69
+ 17 671
= 28316 25
refl 28315
law 28318
subst 28317 69 7696 10462 28319
= 28313 27753
refl 28312
law 28322
subst 28321 372 5 7700 28323
subst 28314 28315 28191 28320 28324
= 26958 26961
spec 7707 17 7708
spec 28326 5 28327
subst 28311 28312 28191 28325 28328
= 22792 7587
refl 391
law 28331
subst 28330 168 9341 9382 28332
subst 28308 28309 28191 28329 28333
refl 28305
law 28335
subst 28307 391 28191 28334 28336
* 1 22792
= 28181 28338
subst 28339 275 8359 8378 28184
subst 28190 28305 28192 28337 28340
subst 28190 28192 28188 28304 28341
subst 28189 28180 28188 28342 28184
* 9341 12056
+ 17 19481
* 8359 28345
= 28346 1
+ 7696 27728
+ 12056 28348
+ 10445 27822
+ 28345 28350
= 28351 1
+ 10982 28348
+ 5 28353
+ 19481 28350
+ 17 28355
= 28356 25
= 28355 1
+ 7696 28212
+ 19481 27822
+ 10445 28360
= 28361 10447
refl 28359
law 28363
subst 28362 28212 28186 28216 28364
+ 19481 10447
+ 10445 27417
= 28366 28367
+ 19446 8
+ 19446 1
+ 5 28370
= 28369 28371
all 28372
spec 34 10982 4714
spec 28373 7696 28374
spec 28368 27728 28375
subst 28358 28359 28187 28365 28376
refl 28354
law 28378
subst 28357 28353 28187 28377 28379
+ 28345 1
+ 17 27417
= 28381 28382
spec 25517 10982 25518
spec 28383 28348 28384
subst 28352 28354 28188 28380 28385
* 51 12056
* 17 12056
+ 28387 28388
* 51 28345
* 112 28345
+ 28390 28391
= 28392 1
+ 12056 28388
+ 28345 28391
= 28395 28381
= 28391 1
+ 69 27858
* 112 19481
+ 671 28399
= 28400 1
+ 7696 27858
+ 10445 28399
= 28403 10447
= 28399 1
* 7696 112
spec 10453 112 10454
* 671 127
= 28408 12067
refl 27868
law 28410
subst 28409 69 7696 10462 28411
= 1 28408
spec 10469 112 10475
subst 28413 27868 27858 28414 28411
subst 28405 27868 28406 28412 28415
subst 28405 28406 27728 28407 28416
refl 28402
law 28418
subst 28404 27858 27728 28417 28419
+ 1 28399
= 28400 28421
refl 28398
law 28423
subst 28422 69 7696 10462 28424
subst 28401 28402 28348 28420 28425
spec 10491 10982 10498
subst 28397 28398 28348 28426 28427
refl 28394
law 28429
subst 28396 28388 28348 28428 28430
+ 1 28391
= 28392 28432
= 28390 1
+ 372 27534
* 51 19481
+ 7695 28436
= 28437 1
+ 5 27534
+ 17 28436
= 28440 25
spec 56 10982 4714
refl 28439
law 28443
subst 28441 27534 10982 28442 28444
+ 1 28436
= 28437 28446
refl 28435
law 28448
subst 28447 372 5 7700 28449
subst 28438 28439 12056 28445 28450
spec 26884 10982 26885
subst 28434 28435 12056 28451 28452
refl 28389
law 28454
subst 28433 28387 12056 28453 28455
subst 28393 28394 28349 28431 28456
spec 28326 12056 28327
subst 28347 28389 28349 28457 28458
subst 28347 28349 28188 28386 28459
* 9341 2779
* 8359 11719
= 28462 26958
refl 28461
law 28464
subst 28463 2779 12056 12090 28465
* 1 11719
= 28177 28467
refl 28171
law 28469
subst 28468 168 9341 9382 28470
subst 28179 28461 28344 28466 28471
subst 28179 28344 28188 28460 28472
subst 28179 28188 28180 28343 28473
subst 28179 28180 23050 28185 28474
subst 28178 28171 23050 28475 28470
* 24576 1
= 28477 28053
= 1 28174
= 28174 1
* 471 275
* 28481 23050
* 508 252
* 28483 24576
* 1 24576
= 28484 28485
spec 7259 275 7260
refl 28482
law 28488
subst 28486 28481 23050 28487 28489
= 1 28484
* 28483 1
* 508 263
= 28492 28493
spec 7290 275 7291
spec 28494 23050 28495
subst 28491 28482 28172 28496 28489
subst 28480 28482 28002 28490 28497
refl 28172
law 28499
subst 28479 28172 28002 28498 28500
refl 28003
law 28502
subst 28478 28002 28172 28501 28503
subst 28176 23050 28171 28476 28504
* 11719 1
* 23598 28506
* 28177 7257
= 28507 28508
* 23644 59
* 260 7200
= 28510 28511
all 28512
* 9982 59
* 516 70
= 28514 28515
all 28516
all 28517
spec 677 168 4714
spec 28518 471 28519
spec 28513 2779 28520
spec 28509 28036 28521
subst 28170 28173 28003 28505 28522
refl 28057
law 28524
subst 28169 28057 28003 28523 28525
refl 28051
law 28527
subst 28168 28003 28057 28526 28528
subst 28056 28059 28042 28166 28529
+ 28048 1
= 28049 28531
refl 28047
law 28533
subst 28532 28001 28004 4714 28534
subst 28050 28051 28042 28530 28535
+ 28029 1
* 24577 28537
+ 28048 28144
= 28538 28539
* 28018 8
+ 28019 28150
= 28541 28542
all 28543
spec 74 23051 4714
spec 28544 28037 28545
spec 28540 1 28546
subst 28045 28047 28042 28536 28547
mp 28043 28044 28548
intro 28549
mp 28035 28039 28550
intro 28551
mp 28027 4714 28552
intro 28553
gen 28554
mp 28007 28016 28555
intro 28556
dne 28557
mp 28000 4714 28558
intro 28559
gen 28560
mp 27926 27991 28561
intro 28562
dne 28563
mp 27923 4714 28564
intro 28565
gen 28566
mp 247 4714 28567
intro 28568
dne 28569
intro 28570
intro 28571
intro 28572
intro 28573
gen 28574
gen 28575
gen 28576
gen 28577
mp 715 27913 28578
intro 28579
* 15434 69
= 28581 1
* 112 83
* 112 69
* 127 28584
= 28585 1
* 112 20147
* 146 148
= 1 28588
spec 28247 70 28248
refl 673
law 28591
subst 28589 673 28587 28590 28592
= 28585 10493
= 28584 1
* 17 148
= 1 28596
= 28596 1
= 28596 70
refl 20147
law 28600
subst 28599 70 7587 10997 28601
subst 28598 27856 27724 27877 28602
subst 28597 20147 27724 28603 28601
* 17 64
= 28217 1
* 1 69
= 28226 59
refl 28607
law 28609
subst 28608 69 7696 10462 28610
* 7587 5
spec 10990 5 10992
* 70 5
= 28238 7587
refl 28614
law 28616
subst 28615 70 7587 10997 28617
= 1 28238
spec 7216 5 11002
subst 28619 28614 28605 28620 28617
subst 28606 28614 28612 28618 28621
subst 28606 28612 28607 28613 28622
subst 28606 28607 27724 28611 28623
= 28584 615
refl 83
law 28626
subst 28625 59 64 20184 28627
subst 28595 28605 27724 28624 28628
subst 28595 27724 20147 28604 28629
refl 28583
law 28631
subst 28594 83 20147 28630 28632
subst 28586 28587 673 28593 28633
spec 26798 59 26799
subst 28582 28583 673 28634 28635
gen 28636
gen 28637
gen 28638
gen 28639
mp 678 28580 28640
intro 28641
spec 660 1 4714
mp 606 28643 4714
* 17 27384
s 28645
= 543 28646
imp 28647 89
all 28648
imp 28649 89
s 59
* 6 28651
= 28652 664
spec 28648 28651 4714
s 64
* 193 28655
* 1 1
* 1 28657
s 28658
= 28656 28659
subst 5244 5 193 4714 5281
* 6 5
s 28662
* 23287 28663
= 28664 1
+ 28657 28658
+ 28657 28666
+ 28657 28667
+ 1 28668
+ 1 28669
+ 1 28670
+ 51 28671
+ 51 28672
* 193 193
* 193 28674
s 28675
* 6 6
* 6 28677
s 28678
= 1 28679
= 28679 1
+ 28672 51
+ 662 663
+ 662 28683
+ 662 28684
+ 5 28685
+ 5 28686
+ 5 28687
+ 51 28688
+ 28689 51
= 28690 1
+ 28671 51
+ 51 28692
+ 28688 51
+ 51 28694
= 28695 442
= 28694 1
+ 51 28670
+ 1 28698
spec 26914 28670 26916
+ 28670 51
+ 1 28701
+ 28687 51
+ 5 28703
= 28704 8
= 28703 1
+ 51 28669
+ 1 28707
spec 26914 28669 26916
+ 28669 51
+ 1 28710
+ 28686 51
+ 5 28712
= 28713 8
= 28712 1
+ 51 28668
+ 1 28716
spec 26914 28668 26916
+ 28668 51
+ 1 28719
+ 28685 51
+ 5 28721
= 28722 8
= 28721 1
+ 51 28667
+ 28657 28725
+ 662 442
+ 662 1
+ 51 28728
= 28727 28729
+ 27384 8
+ 27384 1
+ 5 28732
= 28731 28733
all 28734
spec 34 28657 4714
spec 28735 51 28736
spec 28730 28667 28737
+ 28667 51
+ 28657 28739
+ 28684 51
+ 662 28741
= 28742 28728
= 28741 1
+ 51 28666
+ 28657 28745
spec 28730 28666 28737
+ 28666 51
+ 28657 28748
+ 28683 51
+ 662 28750
= 28751 28728
= 28750 1
+ 51 28658
+ 28657 28754
spec 28730 28658 28737
+ 28658 51
+ 28657 28757
+ 663 51
+ 662 28759
= 28760 28728
+ 663 1
+ 1 663
= 28762 28763
spec 15 28658 4714
spec 28764 51 28765
refl 28758
law 28767
subst 28761 28757 28754 28766 28768
+ 28683 1
+ 662 28762
= 28770 28771
+ 27384 5
+ 28773 1
= 28774 28731
all 28775
spec 23 28657 4714
spec 28776 28658 28777
spec 28772 51 28778
subst 28753 28758 28755 28769 28779
subst 28753 28755 28745 28756 28780
refl 28749
law 28782
subst 28752 28748 28745 28781 28783
+ 28684 1
+ 662 28770
= 28785 28786
spec 28776 28666 28777
spec 28787 51 28788
subst 28744 28749 28746 28784 28789
subst 28744 28746 28725 28747 28790
refl 28740
law 28792
subst 28743 28739 28725 28791 28793
+ 28685 1
+ 662 28785
= 28795 28796
spec 28776 28667 28777
spec 28797 51 28798
subst 28724 28740 28726 28794 28799
subst 28724 28726 28716 28738 28800
refl 28720
law 28802
subst 28723 28719 28716 28801 28803
+ 28686 1
+ 5 28795
= 28805 28806
spec 22 28668 25558
spec 28807 51 28808
subst 28715 28720 28717 28804 28809
subst 28715 28717 28707 28718 28810
refl 28711
law 28812
subst 28714 28710 28707 28811 28813
+ 28687 1
+ 5 28805
= 28815 28816
spec 22 28669 25558
spec 28817 51 28818
subst 28706 28711 28708 28814 28819
subst 28706 28708 28698 28709 28820
refl 28702
law 28822
subst 28705 28701 28698 28821 28823
+ 28688 1
+ 5 28815
= 28825 28826
spec 22 28670 25558
spec 28827 51 28828
subst 28697 28702 28699 28824 28829
subst 28697 28699 28672 28700 28830
refl 28693
law 28832
subst 28696 28692 28672 28831 28833
+ 28689 1
+ 51 28825
= 28835 28836
spec 13488 28671 13489
spec 28837 51 28838
subst 28691 28693 28673 28834 28839
s 28672
= 1 28690
+ 28672 0
s 28843
+ 28689 0
s 28845
= 28846 193
add0 28672
law 28848
refl 28844
law 28850
subst 28847 28843 28672 28849 28851
addS 28672 0
law 28853
subst 28691 28844 28841 28852 28854
refl 28682
law 28856
subst 28842 28682 28841 28855 28857
= 28679 193
= 28678 1
+ 1 28657
+ 1 28861
+ 51 28862
* 442 28863
+ 5 662
+ 5 28865
+ 51 28866
* 7687 28867
= 28868 1
+ 1 28667
+ 28863 28870
+ 5 28684
+ 28867 28872
= 28873 1
+ 28862 28870
+ 51 28875
+ 28866 28872
+ 51 28877
= 28878 442
= 28877 1
+ 28861 28870
+ 1 28881
+ 28865 28872
+ 5 28883
= 28884 8
= 28883 1
+ 28657 28870
+ 1 28887
+ 662 28872
+ 5 28889
= 28890 8
+ 662 8
+ 5 28728
= 28892 28893
spec 28735 1 28736
spec 28894 28667 28895
refl 28888
law 28897
subst 28891 28887 28669 28896 28898
+ 28865 1
= 28900 28893
spec 22 28657 25558
spec 28901 28870 28902
subst 28886 28888 28670 28899 28903
refl 28882
law 28905
subst 28885 28881 28670 28904 28906
+ 28866 1
+ 5 28900
= 28908 28909
spec 22 28861 25558
spec 28910 28870 28911
subst 28880 28882 28671 28907 28912
refl 28876
law 28914
subst 28879 28875 28671 28913 28915
+ 28867 1
+ 51 28908
= 28917 28918
spec 13488 28862 13489
spec 28919 28870 28920
subst 28874 28876 28672 28916 28921
* 51 28863
* 1 28863
+ 28923 28924
* 51 28867
* 5 28867
+ 28926 28927
= 28928 1
+ 28863 28924
+ 28867 28927
= 28931 28917
= 28927 1
* 1 28862
+ 52 28934
* 5 28866
+ 10507 28936
= 28937 1
+ 1 28934
+ 5 28936
= 28940 8
= 28936 1
* 1 28861
+ 28657 28943
* 5 28865
+ 662 28945
= 28946 28728
* 5 8
+ 662 59
= 28948 28949
spec 73 1 10928
spec 28950 28657 28951
refl 28944
law 28953
subst 28947 28943 28666 28952 28954
spec 28950 28861 28951
subst 28942 28944 28667 28955 28956
refl 28939
law 28958
subst 28941 28934 28667 28957 28959
+ 1 28936
= 28937 28961
refl 28935
law 28963
subst 28962 52 1 10921 28964
subst 28938 28939 28870 28960 28965
spec 10927 28862 10929
subst 28933 28935 28870 28966 28967
refl 28930
law 28969
subst 28932 28924 28870 28968 28970
+ 1 28927
= 28928 28972
= 28926 1
* 51 28862
+ 21206 28975
* 51 28866
+ 21206 28977
= 28978 1
+ 51 28975
+ 51 28977
= 28981 442
= 28977 1
* 51 28861
+ 55 28984
* 51 28865
+ 372 28986
= 28987 1
+ 1 28984
+ 5 28986
= 28990 8
= 28986 1
* 51 28657
+ 55 28993
* 51 662
+ 372 28995
= 28996 1
+ 1 28993
+ 5 28995
= 28999 8
spec 56 28657 4714
refl 28998
law 29002
subst 29000 28993 28657 29001 29003
+ 1 28995
= 28996 29005
refl 28994
law 29007
subst 29006 55 1 20568 29008
subst 28997 28998 28861 29004 29009
spec 20084 1 20085
spec 20083 28657 29011
subst 28992 28994 28861 29010 29012
refl 28989
law 29014
subst 28991 28984 28861 29013 29015
+ 1 28986
= 28987 29017
refl 28985
law 29019
subst 29018 55 1 20568 29020
subst 28988 28989 28862 29016 29021
spec 20083 28861 29011
subst 28983 28985 28862 29022 29023
refl 28980
law 29025
subst 28982 28975 28862 29024 29026
+ 1 28977
= 28978 29028
refl 28976
law 29030
subst 29029 21206 51 21207 29031
subst 28979 28980 28863 29027 29032
spec 27552 28862 27553
subst 28974 28976 28863 29033 29034
refl 28925
law 29036
subst 28973 28923 28863 29035 29037
subst 28929 28930 28871 28971 29038
spec 7706 28863 7709
subst 28869 28925 28871 29039 29040
subst 28869 28871 28672 28922 29041
* 442 28674
* 7687 28677
= 29044 7704
= 28677 1
* 442 442
* 7687 7687
= 29048 1
+ 442 28861
spec 13487 28861 27978
* 1 442
+ 27550 29052
* 51 7687
* 5 7687
+ 29054 29055
= 29056 1
+ 442 29052
+ 7687 29055
= 29059 13485
= 29055 1
+ 52 28657
+ 10507 662
+ 1 662
= 29063 29064
refl 29062
law 29066
subst 29065 52 1 10921 29067
spec 10927 1 10929
subst 29061 29062 28861 29068 29069
refl 29058
law 29071
subst 29060 29052 28861 29070 29072
+ 1 29055
= 29056 29074
= 29054 1
+ 21206 372
= 29077 1
+ 51 55
+ 51 372
= 29080 442
refl 29079
law 29082
subst 29081 55 1 20568 29083
+ 1 372
= 29077 29085
refl 27551
law 29087
subst 29086 21206 51 21207 29088
subst 29078 29079 442 29084 29089
spec 27552 1 27553
subst 29076 27551 442 29090 29091
refl 29053
law 29093
subst 29075 27550 442 29092 29094
subst 29057 29058 29050 29073 29095
spec 7706 442 7709
subst 29049 29053 29050 29096 29097
subst 29049 29050 28863 29051 29098
* 442 193
* 7687 6
= 29101 7704
refl 29100
law 29103
subst 29102 193 442 7741 29104
* 1 6
= 28677 29106
refl 28674
law 29108
subst 29107 193 442 7741 29109
subst 29046 29100 29047 29105 29110
subst 29046 29047 28863 29099 29111
refl 29043
law 29113
subst 29045 28674 28863 29112 29114
* 1 28677
= 28678 29116
refl 28675
law 29118
subst 29117 193 442 7741 29119
subst 28860 29043 28864 29115 29120
subst 28860 28864 28672 29042 29121
refl 28676
law 29123
subst 28859 28675 28672 29122 29124
subst 28681 28841 28682 28858 29125
subst 28681 28682 28673 28840 29126
subst 28680 28676 28673 29127 29124
+ 51 442
+ 51 28861
* 29129 29130
+ 51 7687
+ 51 28865
* 29132 29133
= 29134 1
+ 1 28870
+ 51 29136
+ 29130 29137
+ 5 28872
+ 51 29139
+ 29133 29140
= 29141 1
+ 28861 29137
+ 51 29143
+ 28865 29140
+ 51 29145
= 29146 442
= 29145 1
+ 28657 29137
+ 1 29149
+ 662 29140
+ 5 29151
= 29152 8
= 29151 1
+ 28657 29136
+ 51 29155
+ 662 29139
+ 51 29157
= 29158 442
= 29157 1
spec 28894 28870 28895
subst 29160 28888 28670 28899 29161
refl 29156
law 29163
subst 29159 29155 28670 29162 29164
spec 28730 29136 28737
subst 29154 29156 28698 29165 29166
refl 29150
law 29168
subst 29153 29149 28698 29167 29169
spec 28901 29137 28902
subst 29148 29150 28699 29170 29171
subst 29148 28699 28672 28700 29172
refl 29144
law 29174
subst 29147 29143 28672 29173 29175
+ 29133 1
+ 51 28900
= 29177 29178
spec 13488 28861 13489
spec 29179 29137 29180
subst 29142 29144 28673 29176 29181
* 51 29130
* 442 29130
+ 29183 29184
* 51 29133
* 7687 29133
+ 29186 29187
= 29188 1
+ 29130 29184
+ 29133 29187
= 29191 29177
= 29187 1
+ 1 28666
+ 29130 29194
+ 5 28683
+ 29133 29196
= 29197 1
+ 28861 29194
+ 51 29199
+ 28865 29196
+ 51 29201
= 29202 442
= 29201 1
+ 28657 29194
+ 1 29205
+ 662 29196
+ 5 29207
= 29208 8
spec 28894 28666 28895
refl 29206
law 29211
subst 29209 29205 28870 29210 29212
spec 28901 29194 28902
subst 29204 29206 29136 29213 29214
refl 29200
law 29216
subst 29203 29199 29136 29215 29217
spec 29179 29194 29180
subst 29198 29200 29137 29218 29219
* 1 29130
+ 29183 29221
* 5 29133
+ 29186 29223
= 29224 1
+ 29130 29221
+ 29133 29223
= 29227 29177
= 29223 1
+ 52 28943
+ 10507 28945
= 29231 1
+ 1 28943
+ 5 28945
= 29234 8
refl 29233
law 29236
subst 29235 28943 28666 28952 29237
+ 1 28945
= 29231 29239
refl 29230
law 29241
subst 29240 52 1 10921 29242
subst 29232 29233 29194 29238 29243
spec 10927 28861 10929
subst 29229 29230 29194 29244 29245
refl 29226
law 29247
subst 29228 29221 29194 29246 29248
+ 1 29223
= 29224 29250
= 29186 1
+ 21206 28984
+ 21206 28986
= 29254 1
+ 51 28984
+ 51 28986
= 29257 442
refl 29256
law 29259
subst 29258 28984 28861 29013 29260
= 29254 29017
refl 29253
law 29263
subst 29262 21206 51 21207 29264
subst 29255 29256 29130 29261 29265
spec 27552 28861 27553
subst 29252 29253 29130 29266 29267
refl 29222
law 29269
subst 29251 29183 29130 29268 29270
subst 29225 29226 29195 29249 29271
spec 7706 29130 7709
subst 29193 29222 29195 29272 29273
subst 29193 29195 29137 29220 29274
refl 29190
law 29276
subst 29192 29184 29137 29275 29277
+ 1 29187
= 29188 29279
refl 29185
law 29281
subst 29280 29183 29130 29268 29282
subst 29189 29190 29138 29278 29283
* 29132 1
+ 55 7704
= 29285 29286
spec 7707 442 7708
spec 29287 29130 29288
subst 29135 29185 29138 29284 29289
subst 29135 29138 28673 29182 29290
* 193 1
s 29292
* 29129 29293
* 29132 28663
= 29295 29285
= 28663 1
+ 28861 51
+ 28865 51
= 29299 1
+ 51 28657
+ 1 29301
spec 26914 28657 26916
+ 28657 51
+ 1 29304
+ 662 51
+ 5 29306
= 29307 8
= 28728 29064
spec 15 28657 4714
spec 29309 51 29310
refl 29305
law 29312
subst 29308 29304 29301 29311 29313
spec 28901 51 28902
subst 29300 29305 29302 29314 29315
subst 29300 29302 29130 29303 29316
s 28861
= 1 29299
+ 28861 0
s 29320
+ 28865 0
s 29322
= 29323 193
add0 28861
law 29325
refl 29321
law 29327
subst 29324 29320 28861 29326 29328
addS 28861 0
law 29330
subst 29300 29321 29318 29329 29331
refl 29298
law 29333
subst 29319 29298 29318 29332 29334
= 28663 193
= 28662 1
* 442 1
* 7687 5
= 29339 1
+ 55 28657
+ 372 662
= 29342 29064
refl 29341
law 29344
subst 29343 55 1 20568 29345
spec 7706 1 7709
subst 29340 29341 28861 29346 29347
= 28662 64
refl 29292
law 29350
subst 29349 193 442 7741 29351
subst 29337 29338 28861 29348 29352
refl 29293
law 29354
subst 29336 29292 28861 29353 29355
subst 29297 29318 29298 29335 29356
subst 29297 29298 29130 29317 29357
refl 29294
law 29359
subst 29296 29293 29130 29358 29360
* 1 28663
= 28664 29362
s 193
= 23287 1
+ 442 51
+ 7687 51
= 29367 1
+ 51 7670
+ 51 7674
= 29370 442
refl 29369
law 29372
subst 29371 7670 442 7715 29373
spec 13487 51 27978
subst 29368 29369 29129 29374 29375
s 442
= 1 29367
+ 442 0
s 29379
+ 7687 0
s 29381
= 29382 193
add0 442
law 29384
refl 29380
law 29386
subst 29383 29379 442 29385 29387
addS 442 0
law 29389
subst 29368 29380 29377 29388 29390
refl 29366
law 29392
subst 29378 29366 29377 29391 29393
= 23287 193
refl 29364
law 29396
subst 29395 193 442 7741 29397
subst 29365 29377 29366 29394 29398
subst 29365 29366 29129 29376 29399
* 29364 29293
refl 29401
law 29402
subst 29363 29364 29129 29400 29403
subst 28665 29294 29131 29361 29404
subst 28665 29131 28673 29291 29405
subst 28665 28673 28676 29128 29406
subst 28660 193 5 28661 29407
mp 28653 28654 29408
intro 29409
mp 28650 4714 29410
intro 29411
gen 29412
mp 196 28644 29413
intro 29414
dne 29415
intro 29416
gen 29417
mp 670 28642 29418
intro 29419
spec 12159 1 12160
mp 606 29421 4714
mp 12157 29422 16299
intro 29423
mp 192 16311 29424
intro 29425
gen 29426
mp 661 29420 29427
intro 29428
imp 16982 645
imp 606 29430
all 29431
imp 29432 649
imp 29433 89
imp 29434 89
imp 606 29435
imp 29436 89
imp 29437 89
all 29438
imp 29439 89
imp 657 29440
all 29441
imp 16233 645
imp 606 29443
all 29444
imp 29445 200
imp 29446 89
imp 29447 89
imp 606 29448
imp 29449 89
imp 29450 89
all 29451
imp 29452 89
ind 657
= 59 168
imp 29455 89
all 29456
imp 29457 89
imp 16233 29458
imp 606 29459
all 29460
imp 102 89
imp 29461 29462
imp 29463 89
imp 29464 89
imp 446 29465
imp 29466 89
spec 29451 193 4714
mp 446 4714 27928
= 442 0
imp 29470 89
all 29471
imp 29472 89
spec 181 0 4714
imp 108 606
imp 602 29475
all 29476
spec 125 51 4714
spec 29477 1 29478
spec 29476 0 29479
mp 606 29480 4714
mp 16233 29481 4714
mp 29473 29474 29482
intro 29483
dne 29484
intro 29485
intro 29486
gen 29487
mp 29461 4714 29488
mp 102 29489 24941
intro 29490
mp 29464 29469 29491
intro 29492
mp 29467 29468 29493
intro 29494
mp 29453 29454 29495
= 8 252
imp 29497 89
all 29498
imp 29499 89
imp 29500 645
imp 606 29501
all 29502
imp 858 89
imp 29503 29504
imp 29505 89
imp 29506 89
imp 606 29507
imp 29508 89
imp 29509 89
all 29510
imp 29511 89
* 5 168
= 442 29513
imp 29514 89
all 29515
imp 29516 89
* 17 275
= 59 29518
imp 29519 89
all 29520
imp 29521 89
imp 16982 29522
imp 606 29523
all 29524
= 113 29513
imp 29526 89
all 29527
imp 29528 89
imp 29529 89
imp 29525 29530
imp 29531 89
imp 29532 89
imp 29517 29533
imp 29534 89
spec 29510 29106 4714
= 442 168
imp 29537 89
all 29538
imp 29539 89
spec 613 1 4714
spec 612 6 29541
mp 606 29542 4714
spec 446 5 4714
mp 29540 29543 29544
mp 29517 4714 29545
= 1 168
imp 29547 89
= 70 112
imp 29549 89
all 29550
imp 29551 89
= 70 148
imp 29553 89
all 29554
imp 29555 89
imp 29552 29556
spec 626 1 4714
spec 625 5 29558
spec 29557 168 29559
imp 686 730
imp 606 29561
spec 29562 1 4714
mp 606 29563 4714
spec 628 17 27266
spec 209 168 27264
mp 16982 29566 4714
mp 29548 29567 4714
mp 292 29565 29568
mp 641 29564 29569
mp 645 29560 29570
mp 29522 4714 29571
intro 29572
= 64 29513
spec 29520 5 4714
= 7587 29518
subst 14472 1 168 4714 14523
= 280 11795
spec 66 168 4714
spec 29578 5 29579
subst 29576 168 1 29577 29580
mp 29574 29575 29581
intro 29582
mp 29522 4714 29583
intro 29584
mp 29548 29573 29585
intro 29586
dne 29587
intro 29588
intro 29589
gen 29590
mp 29525 4714 29591
= 8 29513
imp 29593 89
all 29594
imp 29595 89
spec 24113 1 24114
spec 25100 29106 29597
mp 121 29598 4714
spec 636 1 4714
spec 635 6 29600
mp 29540 29601 29544
mp 29596 29599 29602
mp 29529 29592 29603
intro 29604
mp 29532 29546 29605
intro 29606
mp 29535 29536 29607
intro 29608
intro 29609
mp 121 4714 4714
intro 29611
intro 29612
mp 650 4714 29613
intro 29614
dne 29615
mp 121 29610 29616
intro 29617
mp 648 4714 4714
intro 29619
intro 29620
mp 650 4714 29621
intro 29622
dne 29623
mp 648 29618 29624
intro 29625
mp 651 4714 4714
intro 29627
intro 29628
mp 653 4714 29629
intro 29630
dne 29631
mp 651 29626 29632
intro 29633
mp 653 4714 24281
intro 29635
dne 29636
mp 606 29634 29637
intro 29638
mp 654 29639 4714
mp 29512 4714 29640
intro 29641
gen 29642
mp 656 4714 29643
intro 29644
dne 29645
intro 29646
gen 29647
mp 29442 29496 29648
gen 29649
mp 659 29429 29650
intro 29651
+ 10509 1
= 29653 69
imp 29654 89
all 29655
imp 29656 89
= 25 10509
imp 29658 89
all 29659
imp 29660 89
= 113 26336
imp 29662 89
all 29663
imp 29664 89
+ 26336 1
= 29666 5
imp 29667 89
all 29668
imp 29669 89
imp 29670 121
imp 29665 29671
spec 25101 10507 25102
spec 29672 59 29673
= 5 10507
imp 8917 121
spec 110 5 4714
spec 29676 10507 29677
= 1 10509
refl 10507
law 29680
subst 29679 10507 5 10513 29681
mp 29675 29678 29682
mp 29661 29674 29683
= 29666 148
imp 29685 89
all 29686
imp 29687 89
imp 606 29688
imp 17468 29689
= 147 4173
imp 29691 89
all 29692
imp 29693 89
imp 108 29694
imp 17524 29695
all 29696
+ 7330 1
= 29698 148
imp 29699 89
all 29700
imp 29701 89
imp 108 29702
imp 2619 29703
all 29704
all 29705
spec 157 5 4714
spec 29706 5 29707
spec 29697 51 29708
spec 29690 1 29709
mp 17818 29710 24310
mp 606 29711 4714
mp 29657 29684 29712
intro 29713
gen 29714
gen 29715
mp 637 29652 29716
intro 29717
+ 2905 1
= 29719 7674
imp 29720 89
all 29721
imp 29722 89
= 18886 18
imp 29724 89
all 29725
imp 29726 89
imp 29727 14938
all 29728
spec 166 5 4714
spec 29729 1 29730
spec 164 51 29731
= 169 7674
imp 29733 89
all 29734
imp 29735 89
= 29719 168
imp 29737 89
all 29738
imp 29739 89
= 2797 275
imp 29741 89
all 29742
imp 29743 89
= 2797 5
imp 29745 89
all 29746
imp 29747 89
imp 21184 29748
imp 29744 29749
= 12016 17
imp 29751 89
all 29752
imp 29753 89
imp 108 12020
imp 29754 29755
all 29756
spec 125 7674 4714
spec 29757 6 29758
spec 29750 7670 29759
= 7674 6
imp 27960 29748
spec 110 7674 4714
spec 29762 6 29763
refl 6
law 29765
subst 29547 6 7687 27971 29766
subst 27960 7687 6 29767 27958
mp 29761 29764 29768
mp 29740 29760 29769
= 7 7674
imp 29771 89
all 29772
imp 29773 89
= 414 168
imp 29775 89
all 29776
imp 29777 89
imp 186 21184
imp 29778 29779
spec 21189 193 21190
spec 29780 7670 29781
mp 173 29782 4714
= 193 7670
imp 7722 186
spec 110 193 4714
spec 29785 7670 29786
mp 29784 29787 8288
mp 29774 29783 29788
mp 29736 29770 29789
mp 29723 29732 29790
intro 29791
gen 29792
gen 29793
mp 630 29718 29794
intro 29795
= 10493 671
imp 29797 89
all 29798
imp 29799 89
* 112 64
= 29801 69
spec 29798 64 4714
* 127 7696
= 29804 1
* 615 5
* 4173 17
= 29807 7587
refl 29806
law 29809
subst 29808 615 17 4714 29810
= 1 29807
spec 19930 1 19931
spec 10472 5 29813
subst 29812 29806 29801 29814 29810
subst 29805 29806 69 29811 29815
mp 29802 29803 29816
intro 29817
mp 29800 4714 29818
intro 29819
gen 29820
mp 618 4714 29821
intro 29822
dne 29823
intro 29824
gen 29825
gen 29826
gen 29827
mp 627 29796 29828
intro 29829
+ 21206 1
= 29831 69
imp 29832 89
all 29833
imp 29834 89
= 442 21206
imp 29836 89
all 29837
imp 29838 89
= 29831 5
imp 29840 89
all 29841
imp 29842 89
imp 29843 606
imp 29839 29844
spec 29477 21206 29478
spec 29845 59 29846
= 51 21206
= 51 1
imp 29849 606
spec 110 51 4714
spec 29850 21206 29851
= 1 21206
refl 21206
law 29854
subst 29853 21206 51 21207 29855
mp 29848 29852 29856
mp 29839 29847 29857
= 29831 148
imp 29859 89
all 29860
imp 29861 89
imp 606 29862
imp 792 29863
= 25158 4173
imp 29865 89
all 29866
imp 29867 89
imp 108 29868
imp 682 29869
all 29870
spec 25173 5 25174
spec 29871 51 29872
spec 29864 1 29873
mp 602 29874 4714
mp 606 29875 4714
mp 29835 29858 29876
intro 29877
intro 29878
gen 29879
gen 29880
mp 614 29830 29881
intro 29882
= 51 379
imp 29884 89
all 29885
imp 29886 89
imp 29887 89
imp 377 29888
imp 29889 89
= 51 314
imp 29891 89
all 29892
imp 29893 89
imp 29894 89
imp 312 29895
imp 29896 89
= 51 402
imp 29898 89
all 29899
imp 29900 89
imp 29901 89
imp 400 29902
imp 29903 89
imp 29897 29904
imp 390 29905
all 29906
all 29907
imp 29890 89
imp 29908 29909
imp 29910 89
imp 29911 89
imp 29890 29912
imp 29913 89
imp 29914 89
all 29915
imp 29916 89
spec 596 51 4714
s 21206
= 371 29919
imp 29920 89
all 29921
imp 29922 89
* 1 29919
+ 29924 51
= 51 29925
imp 29926 89
all 29927
imp 29928 89
imp 29929 89
imp 29923 29930
imp 29931 89
* 168 51
s 29933
= 7 29934
imp 29935 89
all 29936
imp 29937 89
* 1 29934
+ 29939 5
= 51 29940
imp 29941 89
all 29942
imp 29943 89
imp 29944 89
imp 29938 29945
imp 29946 89
* 394 51
s 29948
= 393 29949
imp 29950 89
all 29951
imp 29952 89
* 1 29949
+ 29954 391
= 51 29955
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
imp 29953 29960
imp 29961 89
imp 29947 29962
imp 390 29963
all 29964
all 29965
imp 29932 89
imp 29966 29967
imp 29968 89
imp 29969 89
imp 29932 29970
imp 29971 89
spec 29915 51 4714
+ 370 0
= 29974 29919
spec 29921 0 4714
= 29974 1
+ 51 51
= 1 29919
= 29919 1
= 1 29978
= 29978 1
+ 51 0
s 29983
= 29984 193
refl 29984
law 29986
subst 29985 29983 51 17701 29987
addS 51 0
law 29989
subst 29982 29984 370 29988 29990
refl 29978
law 29992
subst 29981 29978 370 29991 29993
= 29919 193
refl 29919
law 29996
subst 29995 21206 51 21207 29997
subst 29980 370 29978 29994 29998
subst 29979 29919 29978 29999 29997
+ 29978 0
add0 29978
law 30002
= 29974 7725
refl 29974
law 30005
subst 30004 370 29978 29994 30006
subst 29977 30001 29978 30003 30007
subst 29977 29978 29919 30000 30008
mp 29975 29976 30009
intro 30010
mp 29923 4714 30011
* 0 29919
+ 30013 51
= 51 30014
spec 29927 0 4714
= 1 30014
= 30014 1
+ 0 51
spec 3 51 4714
= 30014 7670
= 30013 1
* 0 29978
spec 49 29978 4714
= 30013 48
refl 30013
law 30026
subst 30025 29919 29978 29999 30027
subst 30022 30023 0 30024 30028
refl 30014
law 30030
subst 30021 30013 0 30029 30031
subst 30018 30019 51 30020 30032
subst 30017 30014 51 30033 30031
mp 30015 30016 30034
intro 30035
mp 29929 30012 30036
intro 30037
mp 29932 4714 30038
mp 29966 4714 24359
mp 29932 30040 30038
intro 30041
mp 29969 30039 30042
intro 30043
mp 29972 29973 30044
intro 30045
mp 29917 29918 30046
intro 30047
mp 598 29883 30048
intro 30049
imp 204 89
spec 250 1 4714
spec 249 5 30052
mp 30051 30053 4714
mp 186 4714 30054
intro 30055
dne 30056
intro 30057
gen 30058
gen 30059
mp 586 30050 30060
intro 30061
= 253 22527
imp 30063 89
all 30064
imp 30065 89
+ 22532 127
= 17 30067
imp 30068 89
all 30069
imp 30070 89
imp 30071 89
imp 30066 30072
imp 30073 89
imp 30074 89
imp 22525 30075
imp 30076 89
imp 30077 89
imp 386 30078
imp 30079 89
imp 30080 89
all 30081
imp 30082 89
imp 30083 89
all 30084
imp 30085 89
imp 22552 104
imp 30086 30087
all 30088
all 30089
imp 581 30090
all 30091
imp 438 104
imp 1686 30093
all 30094
all 30095
ind 581
spec 440 5 4714
mp 1686 30098 4714
subst 8917 51 1 22513 30099
intro 30100
intro 30101
gen 30102
gen 30103
mp 30096 30097 30104
= 17 280
imp 30106 89
imp 1156 30107
imp 30108 89
imp 30109 89
all 30110
= 414 22716
imp 30112 89
all 30113
imp 30114 89
+ 22721 112
= 17 30116
imp 30117 89
all 30118
imp 30119 89
imp 30120 89
imp 30115 30121
imp 30122 89
imp 30123 89
imp 22711 30124
imp 30125 89
imp 30126 89
imp 386 30127
imp 30128 89
imp 30129 89
all 30130
imp 30131 89
imp 30132 89
all 30133
imp 30134 89
= 5 263
imp 30136 89
imp 12222 30137
imp 30138 89
imp 30139 89
all 30140
imp 30141 89
imp 30135 30142
spec 552 17 4714
spec 30143 5 30144
mp 30086 30145 4714
= 17 263
imp 30147 89
imp 12222 30148
imp 30149 89
imp 30150 89
all 30151
= 253 22716
imp 30153 89
all 30154
imp 30155 89
+ 22721 127
= 17 30157
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
imp 30156 30162
imp 30163 89
imp 30164 89
imp 22711 30165
imp 30166 89
imp 30167 89
imp 386 30168
imp 30169 89
imp 30170 89
all 30171
imp 30172 89
imp 30173 89
all 30174
imp 30175 89
imp 22778 89
imp 3173 30177
imp 30178 89
imp 30179 89
imp 386 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 30185 89
all 30186
imp 30187 89
= 5 18162
imp 30189 89
imp 12137 30190
imp 30191 89
imp 30192 89
all 30193
imp 30194 89
imp 30188 30195
spec 552 112 4714
spec 30196 5 30197
mp 30176 30198 4714
= 9982 1
mp 30147 4714 4714
intro 30201
intro 30202
mp 30149 4714 30203
intro 30204
dne 30205
subst 5555 17 263 30206 6501
= 9982 18162
imp 12137 8917
imp 1794 30209
imp 11655 104
imp 1382 30211
all 30212
spec 30213 5 4714
spec 30210 1 30214
= 112 260
imp 30216 89
imp 1818 30217
intro 15288
intro 30219
mp 30218 4714 30220
intro 30221
dne 30222
mp 1818 30215 30223
mp 12222 4714 4714
intro 30225
intro 30226
mp 30149 4714 30227
intro 30228
dne 30229
mp 12222 30224 30230
refl 260
law 30232
subst 30208 5 1 30231 30233
subst 30200 263 17 30207 30234
mp 30216 4714 4714
intro 30236
intro 30237
mp 30218 4714 30238
intro 30239
dne 30240
subst 14696 260 17 30235 30241
mp 14695 4714 30242
intro 30243
gen 30244
mp 30152 30199 30245
intro 30246
dne 30247
mp 37 4714 30248
intro 30249
gen 30250
mp 30111 30146 30251
intro 30252
dne 30253
intro 30254
intro 30255
gen 30256
gen 30257
intro 30258
gen 30259
mp 30092 30105 30260
mp 582 30062 30261
intro 30262
imp 30111 89
= 112 263
imp 30265 89
imp 12222 30266
imp 30267 89
imp 30268 89
all 30269
imp 30270 89
s 9982
= 7 30272
imp 30273 89
all 30274
imp 30275 89
* 1 30272
+ 30277 5
= 112 30278
imp 30279 89
all 30280
imp 30281 89
imp 30282 89
imp 30276 30283
imp 30284 89
imp 30285 89
all 30286
imp 22886 89
all 30288
imp 30289 89
all 30290
spec 469 5 4714
spec 30291 1 30292
spec 467 112 30293
= 127 18162
imp 30295 89
imp 12137 30296
imp 30297 89
imp 30298 89
all 30299
imp 30300 89
spec 30299 1 4714
= 127 379
imp 30303 89
all 30304
imp 30305 89
imp 30306 89
imp 377 30307
imp 30308 89
= 471 314
imp 30310 89
all 30311
imp 30312 89
imp 30313 89
imp 312 30314
imp 30315 89
= 471 402
imp 30317 89
all 30318
imp 30319 89
imp 30320 89
imp 400 30321
imp 30322 89
imp 30316 30323
imp 1126 30324
all 30325
all 30326
= 169 1131
imp 30328 89
all 30329
imp 30330 89
+ 1136 17
= 127 30332
imp 30333 89
all 30334
imp 30335 89
imp 30336 89
imp 30331 30337
imp 30338 89
imp 30339 89
imp 30327 30340
imp 30341 89
imp 30342 89
imp 30309 30343
imp 30344 89
imp 30345 89
all 30346
imp 30347 89
spec 12220 17 4714
= 371 22953
imp 30350 89
all 30351
imp 30352 89
+ 22958 51
= 112 30354
imp 30355 89
all 30356
imp 30357 89
imp 30358 89
imp 30353 30359
imp 30360 89
* 394 127
s 30362
= 393 30363
imp 30364 89
all 30365
imp 30366 89
* 1 30363
+ 30368 391
= 254 30369
imp 30370 89
all 30371
imp 30372 89
imp 30373 89
imp 30367 30374
imp 30375 89
imp 969 30376
imp 512 30377
all 30378
all 30379
imp 30380 30286
imp 30381 89
imp 30382 89
imp 30361 30383
imp 30384 89
spec 30346 5 4714
mp 30361 4714 4714
* 16111 254
s 30388
= 23065 30389
imp 30390 89
all 30391
imp 30392 89
* 1 30389
+ 30394 2779
= 471 30395
imp 30396 89
all 30397
imp 30398 89
imp 30399 89
imp 30393 30400
imp 30401 89
imp 23683 30402
imp 8661 30403
* 394 471
s 30405
= 393 30406
imp 30407 89
all 30408
imp 30409 89
* 1 30406
+ 30411 391
= 508 30412
imp 30413 89
all 30414
imp 30415 89
imp 30416 89
imp 30410 30417
imp 30418 89
imp 825 30419
imp 3170 30420
all 30421
spec 30422 5 4714
spec 30404 1 30423
= 2384 1032
imp 30425 89
all 30426
imp 30427 89
imp 3706 21184
imp 8836 30429
spec 21189 471 21190
spec 30430 472 30431
mp 512 30432 4714
spec 102 471 4714
mp 30428 30433 30434
mp 22522 30424 30435
mp 969 30436 4714
intro 30437
intro 30438
gen 30439
gen 30440
mp 30380 4714 30441
mp 30285 30442 4714
intro 30443
mp 30382 30387 30444
intro 30445
mp 30385 30386 30446
intro 30447
mp 30348 30349 30448
intro 30449
mp 12222 4714 30450
+ 517 1
* 1949 17
s 30453
= 30452 30454
imp 30455 89
all 30456
imp 30457 89
* 1 30454
+ 30459 516
= 112 30460
imp 30461 89
all 30462
imp 30463 89
imp 30464 89
imp 30458 30465
imp 30466 89
= 253 30454
imp 30468 89
all 30469
imp 30470 89
+ 30459 127
= 112 30472
imp 30473 89
all 30474
imp 30475 89
imp 30476 89
imp 30471 30477
imp 30478 89
* 11821 112
s 30480
= 1056 30481
imp 30482 89
all 30483
imp 30484 89
* 1 30481
+ 30486 254
= 127 30487
imp 30488 89
all 30489
imp 30490 89
imp 30491 89
imp 30485 30492
imp 30493 89
= 7 30481
imp 30495 89
all 30496
imp 30497 89
+ 30486 5
= 127 30499
imp 30500 89
all 30501
imp 30502 89
imp 30503 89
imp 30498 30504
imp 30505 89
imp 30506 14696
imp 30494 30507
* 3174 127
s 30509
= 169 30510
imp 30511 89
all 30512
imp 30513 89
* 1 30510
+ 30515 17
= 254 30516
imp 30517 89
all 30518
imp 30519 89
imp 30520 89
imp 30514 30521
imp 30522 89
= 7 30510
imp 30524 89
all 30525
imp 30526 89
+ 30515 5
= 254 30528
imp 30529 89
all 30530
imp 30531 89
imp 30532 89
imp 30527 30533
imp 30534 89
imp 30535 104
imp 30523 30536
all 30537
imp 23683 104
imp 23671 30539
all 30540
all 30541
= 508 343
imp 30543 89
all 30544
imp 30545 89
imp 30546 89
imp 341 30547
imp 30548 89
= 508 355
imp 30550 89
all 30551
imp 30552 89
imp 30553 89
imp 354 30554
imp 30555 89
imp 30556 104
imp 30549 30557
all 30558
all 30559
all 30560
spec 368 17 4714
spec 30561 5 30562
spec 30542 252 30563
spec 30538 112 30564
spec 30508 263 30565
mp 30479 30566 4714
= 1056 255
imp 30568 89
all 30569
imp 30570 89
= 3072 472
imp 30572 89
all 30573
imp 30574 89
s 9984
= 7 30576
imp 30577 89
all 30578
imp 30579 89
* 1 30576
+ 30581 5
= 127 30582
imp 30583 89
all 30584
imp 30585 89
imp 30586 89
imp 30580 30587
imp 30588 89
+ 1131 1
= 30590 30481
imp 30591 89
all 30592
imp 30593 89
+ 30486 1130
= 127 30595
imp 30596 89
all 30597
imp 30598 89
imp 30599 89
imp 30594 30600
imp 30601 89
imp 30589 30602
imp 30575 30603
imp 22522 30377
all 30605
spec 30606 127 4714
spec 30604 1 30607
spec 92 252 4714
mp 30571 30608 30609
mp 30285 30610 4714
mp 30467 30567 30611
mp 30265 30451 30612
intro 30613
mp 30268 30302 30614
intro 30615
mp 30301 4714 30616
intro 30617
gen 30618
mp 30287 30294 30619
intro 30620
dne 30621
intro 30622
mp 495 4714 4714
intro 30624
intro 30625
mp 497 4714 30626
intro 30627
dne 30628
mp 495 30623 30629
intro 30630
mp 479 4714 4714
intro 30632
intro 30633
mp 497 4714 30634
intro 30635
dne 30636
mp 479 30631 30637
intro 30638
mp 498 4714 4714
intro 30640
intro 30641
mp 500 4714 30642
intro 30643
dne 30644
mp 498 30639 30645
intro 30646
mp 500 4714 23574
intro 30648
dne 30649
mp 386 30647 30650
intro 30651
mp 501 30652 4714
mp 30271 4714 30653
intro 30654
gen 30655
mp 503 4714 30656
intro 30657
dne 30658
mp 30264 4714 30659
intro 30660
gen 30661
mp 506 4714 30662
intro 30663
dne 30664
intro 30665
gen 30666
gen 30667
mp 553 30263 30668
intro 30669
imp 330 89
all 30671
+ 769 5
= 30673 17
imp 30674 89
all 30675
imp 30676 89
imp 30677 89
imp 354 30678
imp 30679 89
imp 30680 89
all 30681
imp 30682 89
spec 458 7742 4714
spec 30683 17 30684
imp 362 89
all 30686
imp 30687 89
spec 30686 1 4714
= 30673 254
imp 30690 89
all 30691
imp 30692 89
imp 30693 89
imp 354 30694
imp 30695 89
imp 30696 362
* 695 1
+ 30698 5
= 30699 471
imp 30700 89
all 30701
imp 30702 89
imp 30703 89
imp 22745 30704
imp 30705 89
imp 30706 22754
all 30707
= 323 508
imp 30709 89
all 30710
imp 30711 89
imp 30712 89
imp 312 30713
imp 30714 89
= 508 314
imp 30716 89
all 30717
imp 30718 89
imp 30719 89
imp 312 30720
imp 30721 89
imp 30715 30722
all 30723
all 30724
spec 463 112 4714
spec 30725 17 30726
spec 30708 5 30727
spec 30697 1 30728
mp 330 30729 4714
mp 321 30689 30730
intro 30731
mp 30688 4714 30732
intro 30733
gen 30734
mp 30672 30685 30735
intro 30736
dne 30737
gen 30738
gen 30739
gen 30740
mp 470 30670 30741
intro 30742
mp 312 4714 4714
intro 30744
intro 30745
mp 329 4714 30746
intro 30747
dne 30748
mp 312 4714 30749
mp 327 4714 4714
intro 30751
intro 30752
mp 329 4714 30753
intro 30754
dne 30755
spec 345 1 4714
+ 25047 17
= 30758 42
= 769 342
spec 66 308 4714
spec 30760 1 30761
refl 323
law 30763
subst 30759 322 313 30762 30764
= 1 30758
subst 30766 323 127 4714 30764
subst 9981 323 314 30765 30767
mp 315 30757 30768
intro 30769
mp 347 4714 30770
intro 30771
gen 30772
mp 326 30756 30773
intro 30774
dne 30775
mp 318 30750 30776
intro 30777
intro 30778
gen 30779
gen 30780
gen 30781
gen 30782
mp 464 30743 30783
intro 30784
= 293 168
imp 30786 89
all 30787
imp 30788 89
imp 30789 89
imp 292 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
imp 457 30795
all 30796
= 7 168
imp 30798 89
all 30799
imp 30800 89
+ 543 5
= 30802 0
imp 30803 89
all 30804
imp 30805 89
imp 30806 89
imp 30801 30807
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
ind 457
+ 58 0
= 30814 0
imp 30815 89
all 30816
imp 30817 89
imp 30818 89
imp 446 30819
imp 30820 89
spec 30810 0 4714
* 193 0
+ 30823 0
= 30824 0
spec 30816 0 4714
* 6 0
+ 30827 0
= 30828 1
mul0 193
law 30830
add0 30823
law 30832
subst 30829 30823 0 30831 30833
mp 30825 30826 30834
intro 30835
mp 30818 29469 30836
intro 30837
mp 30821 30822 30838
intro 30839
mp 30812 30813 30840
+ 263 5
= 30842 275
imp 30843 89
all 30844
imp 30845 89
imp 30846 89
imp 9163 30847
imp 30848 89
imp 30849 89
all 30850
imp 30851 89
mp 451 4714 4714
intro 30853
intro 30854
mp 453 4714 30855
intro 30856
dne 30857
+ 18162 5
= 30859 252
imp 30860 89
all 30861
imp 30862 89
imp 30863 89
imp 27151 30864
imp 30865 89
imp 30866 89
all 30867
imp 30868 89
= 6 275
imp 30870 89
= 16917 252
imp 30872 89
all 30873
imp 30874 89
+ 263 168
= 30876 275
imp 30877 89
all 30878
imp 30879 89
imp 30880 89
imp 30875 30881
imp 30882 89
spec 30867 6 4714
imp 27957 89
imp 30885 16977
imp 21184 30886
spec 210 6 4714
spec 30887 275 30888
mp 24316 30889 4714
mp 30871 30890 4714
mp 30875 4714 30891
+ 280 6
= 30893 168
spec 30878 1 4714
+ 260 168
= 30896 1
s 293
+ 260 17
s 30899
= 30900 193
refl 30898
law 30902
subst 30901 293 17 4714 30903
addS 280 5
law 30905
subst 30897 30898 168 30904 30906
mp 30894 30895 30907
intro 30908
mp 30880 30892 30909
intro 30910
mp 30883 30884 30911
intro 30912
mp 30869 4714 30913
intro 30914
+ 263 0
= 30916 275
imp 30917 89
all 30918
imp 30919 89
imp 30920 89
imp 22572 30921
imp 30922 89
spec 30867 0 4714
spec 446 112 4714
mp 22572 4714 30925
* 275 193
+ 30927 0
= 30928 168
spec 30918 193 4714
* 252 6
+ 30931 0
= 30932 1
+ 280 275
+ 260 252
= 30935 1
+ 64 1
+ 64 168
= 30937 30938
subst 29547 6 275 4714 29766
subst 12047 275 6 30940 12049
+ 58 6
refl 30942
law 30943
subst 30939 6 275 30941 30944
subst 30936 30893 168 30907 30945
mulS 275 1
law 30947
add0 30927
law 30949
subst 30933 30927 30934 30948 30950
subst 30933 30934 168 30946 30951
mp 30929 30930 30952
intro 30953
mp 30920 30926 30954
intro 30955
mp 30923 30924 30956
intro 30957
mp 30869 4714 30958
intro 30959
mp 30871 30915 30960
intro 30961
dne 30962
mp 30869 4714 30963
intro 30964
gen 30965
mp 450 30858 30966
intro 30967
dne 30968
intro 30969
mp 292 4714 4714
intro 30971
intro 30972
mp 453 4714 30973
intro 30974
dne 30975
mp 292 30970 30976
mp 30852 4714 30977
intro 30978
gen 30979
mp 456 4714 30980
intro 30981
dne 30982
intro 30983
gen 30984
mp 30797 30841 30985
gen 30986
mp 459 30785 30987
intro 30988
imp 97 446
spec 175 0 4714
spec 30990 1 30991
mp 97 30992 16263
gen 30993
mp 447 30989 30994
intro 30995
= 17 51
= 253 22953
imp 30998 89
all 30999
imp 31000 89
+ 22958 127
= 112 31002
imp 31003 89
all 31004
imp 31005 89
imp 31006 89
imp 31001 31007
imp 31008 89
imp 22966 5139
imp 31009 31010
= 169 22916
imp 31012 89
all 31013
imp 31014 89
+ 22921 17
= 127 31016
imp 31017 89
all 31018
imp 31019 89
imp 31020 89
imp 31015 31021
imp 31022 89
= 7 22916
imp 31024 89
all 31025
imp 31026 89
+ 22921 5
= 127 31028
imp 31029 89
all 31030
imp 31031 89
imp 31032 89
imp 31027 31033
imp 31034 89
imp 31035 104
imp 31023 31036
all 31037
= 471 343
imp 31039 89
all 31040
imp 31041 89
imp 31042 89
imp 341 31043
imp 31044 89
= 471 355
imp 31046 89
all 31047
imp 31048 89
imp 31049 89
imp 354 31050
imp 31051 89
imp 31052 104
imp 31045 31053
all 31054
all 31055
all 31056
spec 368 5 4714
spec 31057 1 31058
spec 366 0 31059
spec 31038 17 31060
spec 31011 51 31061
mp 426 31062 4714
mp 386 31063 4714
intro 31064
mp 426 4714 4714
intro 31066
intro 31067
mp 428 4714 31068
intro 31069
dne 31070
mp 426 31065 31071
intro 31072
mp 413 4714 4714
intro 31074
intro 31075
mp 428 4714 31076
intro 31077
dne 31078
mp 413 31073 31079
intro 31080
mp 429 4714 4714
intro 31082
intro 31083
mp 431 4714 31084
intro 31085
dne 31086
mp 429 31081 31087
intro 31088
mp 431 4714 23574
intro 31090
dne 31091
mp 386 31089 31092
intro 31093
mp 432 31094 4714
mp 30997 4714 31095
intro 31096
gen 31097
mp 434 4714 31098
intro 31099
dne 31100
mp 14948 4714 31101
intro 31102
gen 31103
mp 437 4714 31104
intro 31105
dne 31106
intro 31107
gen 31108
mp 441 30996 31109
intro 31110
+ 769 17
= 31112 254
imp 31113 89
all 31114
imp 31115 89
imp 31116 89
imp 341 31117
imp 31118 89
+ 25199 112
= 31120 471
imp 31121 89
all 31122
imp 31123 89
imp 31124 89
imp 25028 31125
imp 31126 89
= 7 24403
imp 31128 89
all 31129
imp 31130 89
+ 25199 5
= 31132 471
imp 31133 89
all 31134
imp 31135 89
imp 31136 89
imp 31131 31137
imp 31138 89
imp 31139 8917
imp 31127 31140
+ 25211 17
= 31142 508
imp 31143 89
all 31144
imp 31145 89
imp 31146 89
imp 24442 31147
imp 31148 89
= 7 24438
imp 31150 89
all 31151
imp 31152 89
+ 25211 5
= 31154 508
imp 31155 89
all 31156
imp 31157 89
imp 31158 89
imp 31153 31159
imp 31160 89
imp 31161 104
imp 31149 31162
all 31163
= 281 912
imp 31165 89
all 31166
imp 31167 89
imp 31168 89
imp 279 31169
imp 31170 89
= 293 912
imp 31172 89
all 31173
imp 31174 89
imp 31175 89
imp 292 31176
imp 31177 89
imp 31178 104
imp 31171 31179
all 31180
all 31181
spec 305 127 4714
spec 31182 307 31183
spec 31164 5 31184
spec 31141 1 31185
+ 24408 5
= 471 31187
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
imp 31131 31192
imp 31193 89
imp 31194 31139
+ 25233 5
= 31196 508
imp 31197 89
all 31198
imp 31199 89
imp 31200 89
imp 816 31201
imp 31202 89
imp 825 31203
all 31204
= 912 314
imp 31206 89
all 31207
imp 31208 89
imp 31209 89
imp 312 31210
imp 31211 89
= 323 912
imp 31213 89
all 31214
imp 31215 89
imp 31216 89
imp 312 31217
imp 31218 89
imp 31212 31219
all 31220
all 31221
spec 334 127 4714
spec 31222 112 31223
spec 31205 17 31224
spec 31195 5 31225
mp 350 31226 4714
mp 31119 31186 31227
spec 31195 1 31225
mp 362 31229 4714
mp 30696 31228 31230
intro 31231
intro 31232
gen 31233
gen 31234
gen 31235
gen 31236
gen 31237
mp 369 31111 31238
intro 31239
mp 320 4714 30746
intro 31241
dne 31242
mp 312 4714 31243
spec 31114 1 4714
= 30758 1
subst 31246 314 127 24971 30765
mp 324 31245 31247
intro 31248
mp 31116 4714 31249
intro 31250
gen 31251
mp 317 24964 31252
intro 31253
dne 31254
mp 327 31244 31255
intro 31256
intro 31257
gen 31258
gen 31259
gen 31260
gen 31261
mp 335 31240 31262
intro 31263
imp 265 89
all 31265
= 261 30899
= 8361 9362
imp 31268 21919
spec 22382 17 22383
spec 31269 260 31270
+ 9982 127
= 31272 1
+ 18162 112
+ 9982 112
= 31274 31275
imp 641 8917
imp 121 31277
spec 214 5 4714
spec 31278 1 31279
= 414 255
imp 31281 89
all 31282
imp 31283 89
+ 516 112
= 31285 471
+ 18162 127
= 31287 471
imp 31288 204
imp 31286 31289
imp 16673 31290
+ 1130 127
= 31292 508
+ 19189 254
= 31294 508
imp 31295 204
imp 31293 31296
imp 16773 31297
all 31298
= 3072 1232
imp 31300 89
all 31301
imp 31302 89
+ 1636 254
= 31304 912
+ 18934 17
= 31306 912
imp 31307 204
imp 31305 31308
imp 31303 31309
all 31310
all 31311
+ 1233 112
= 31313 945
* 1232 1
+ 31315 17
= 31316 945
imp 31317 204
imp 31314 31318
imp 17413 31319
all 31320
all 31321
all 31322
= 261 1046
= 264 1046
imp 31325 204
imp 31324 31326
imp 259 31327
all 31328
all 31329
all 31330
all 31331
spec 273 254 4714
spec 31332 127 31333
spec 31323 17 31334
spec 31312 112 31335
spec 31299 1 31336
spec 31291 5 31337
mp 31284 31338 4714
mp 265 31339 4714
mp 262 31340 4714
mp 108 31280 31341
= 31272 471
= 31274 471
imp 31344 641
imp 31343 31345
imp 11831 31346
+ 1130 254
= 31348 508
+ 19189 127
= 31350 508
imp 31351 204
imp 31349 31352
imp 17218 31353
all 31354
+ 1636 471
= 31356 912
imp 31357 31308
imp 17311 31358
all 31359
all 31360
spec 31323 112 31334
spec 31361 17 31362
spec 31355 5 31363
spec 31347 1 31364
mp 259 31365 4714
mp 262 31366 4714
mp 265 31367 4714
mp 204 31342 31368
subst 5244 5 1 31369 5281
subst 14472 1 5 31370 14523
refl 30899
law 31372
subst 31276 5 1 31371 31373
= 1 31285
refl 264
law 31376
subst 31375 264 254 4714 31377
subst 22277 264 30899 31374 31378
subst 31273 254 30899 31379 4714
mp 31267 31271 31380
mp 14695 4714 31381
intro 31382
gen 31383
mp 31266 4714 31384
intro 31385
dne 31386
mp 37 4714 31387
intro 31388
gen 31389
mp 284 4714 31390
intro 31391
dne 31392
intro 31393
mp 297 4714 4714
intro 31395
intro 31396
mp 299 4714 31397
intro 31398
dne 31399
mp 297 31394 31400
intro 31401
mp 299 4714 30973
intro 31403
dne 31404
mp 292 31402 31405
intro 31406
mp 300 31407 4714
intro 31408
mp 285 4714 4714
intro 31410
intro 31411
mp 287 4714 31412
intro 31413
dne 31414
mp 285 31409 31415
intro 31416
mp 279 4714 4714
intro 31418
intro 31419
mp 287 4714 31420
intro 31421
dne 31422
mp 279 31417 31423
intro 31424
mp 288 31425 4714
intro 31426
intro 31427
gen 31428
gen 31429
gen 31430
gen 31431
mp 306 31264 31432
intro 31433
s 31272
+ 31435 1
= 31436 31272
imp 31437 89
all 31438
imp 31439 89
spec 181 261 4714
+ 31285 1
= 31442 31272
imp 31443 89
all 31444
imp 31445 89
= 31436 31285
imp 31447 89
all 31448
imp 31449 89
+ 9984 254
s 31451
+ 31452 1
+ 18744 127
= 31453 31454
imp 31455 89
all 31456
imp 31457 89
+ 31454 1
= 31459 5
imp 31460 89
all 31461
imp 31462 89
= 31453 5
imp 31464 89
all 31465
imp 31466 89
imp 31463 31467
imp 31458 31468
* 1032 127
+ 31470 471
s 31471
+ 31472 1
= 31473 17
imp 31474 89
all 31475
imp 31476 89
= 31473 5
imp 31478 89
all 31479
imp 31480 89
imp 108 31481
imp 31477 31482
all 31483
s 261
spec 125 31485 4714
spec 31484 264 31486
spec 31469 261 31487
+ 9982 255
+ 31489 1
= 31490 31285
imp 31491 89
all 31492
imp 31493 89
= 31436 31489
imp 31495 89
all 31496
imp 31497 89
+ 9984 472
= 31453 31499
imp 31500 89
all 31501
imp 31502 89
+ 31499 1
= 31504 5
imp 31505 89
all 31506
imp 31507 89
imp 31508 31467
imp 31503 31509
spec 31484 30935 31486
spec 31510 264 31511
+ 9982 252
+ 31513 1
= 31514 31489
imp 31515 89
all 31516
imp 31517 89
= 31436 31513
imp 31519 89
all 31520
imp 31521 89
+ 9984 255
= 31453 31523
imp 31524 89
all 31525
imp 31526 89
+ 31523 1
= 31528 5
imp 31529 89
all 31530
imp 31531 89
imp 31532 31467
imp 31527 31533
+ 260 275
spec 31484 31535 31486
spec 31534 30935 31536
= 31485 31535
= 31435 1
imp 31539 31467
spec 110 31485 4714
spec 31540 31535 31541
= 1 31513
addS 260 112
law 31544
refl 31535
law 31546
subst 31543 31535 31485 31545 31547
mp 31538 31542 31548
mp 31522 31537 31549
+ 9982 1
= 31551 9982
imp 31552 89
all 31553
imp 31554 89
+ 9984 1
= 31556 9984
imp 31557 89
all 31558
imp 31559 89
+ 9984 5
= 31528 31561
imp 31562 89
all 31563
imp 31564 89
imp 9702 31565
imp 31560 31566
+ 31470 1
= 31568 31470
imp 31569 89
all 31570
imp 31571 89
+ 31470 17
+ 31573 1
+ 31470 5
= 31574 31575
imp 31576 89
all 31577
imp 31578 89
imp 108 31579
imp 31572 31580
all 31581
+ 11111 1
= 31583 112
imp 31584 89
all 31585
imp 31586 89
+ 11111 17
+ 31588 1
= 31589 135
imp 31590 89
all 31591
imp 31592 89
imp 108 31593
imp 31587 31594
all 31595
all 31596
spec 144 260 4714
spec 31597 260 31598
spec 31582 275 31599
spec 31567 252 31600
spec 92 260 4714
mp 31555 31601 31602
mp 259 31603 4714
mp 31518 31550 31604
mp 31498 31512 31605
+ 516 1
= 31607 31285
imp 31608 89
all 31609
imp 31610 89
= 31490 516
imp 31612 89
all 31613
imp 31614 89
= 31504 18744
imp 31616 89
all 31617
imp 31618 89
+ 18744 1
= 31620 5
imp 31621 89
all 31622
imp 31623 89
imp 31624 31508
imp 31619 31625
+ 31470 1032
+ 31627 1
= 31628 17
imp 31629 89
all 31630
imp 31631 89
= 31628 5
imp 31633 89
all 31634
imp 31635 89
imp 108 31636
imp 31632 31637
all 31638
spec 125 30935 4714
spec 31639 263 31640
spec 31626 264 31641
* 255 168
+ 31643 1
= 31644 516
imp 31645 89
all 31646
imp 31647 89
= 31490 31643
imp 31649 89
all 31650
imp 31651 89
* 472 275
= 31504 31653
imp 31654 89
all 31655
imp 31656 89
+ 31653 1
= 31658 5
imp 31659 89
all 31660
imp 31661 89
imp 31662 31508
imp 31657 31663
spec 31639 30931 31640
spec 31664 263 31665
= 30935 30931
= 31489 1
imp 31668 31508
spec 110 30935 4714
spec 31669 30931 31670
= 1 31643
mulS 252 5
law 31673
refl 30931
law 31675
subst 31672 30931 30935 31674 31676
mp 31667 31671 31677
mp 31652 31666 31678
= 31658 1130
imp 31680 89
all 31681
imp 31682 89
imp 21184 31683
imp 30575 31684
= 1033 1032
imp 31686 89
all 31687
imp 31688 89
+ 12270 1
= 31690 1636
imp 31691 89
all 31692
imp 31693 89
imp 108 31694
imp 31689 31695
all 31696
* 1232 17
+ 31698 1
= 31699 148
imp 31700 89
all 31701
imp 31702 89
imp 108 31703
imp 8666 31704
all 31705
all 31706
spec 157 252 4714
spec 31707 252 31708
spec 31697 6 31709
spec 31685 1 31710
mp 30571 31711 30609
mp 186 31712 4714
mp 31648 31679 31713
mp 31615 31642 31714
= 264 264
spec 31609 17 4714
mp 31716 31717 31377
intro 31718
mp 31611 31715 31719
mp 31494 31606 31720
mp 31450 31488 31721
= 264 261
= 31285 1
imp 31724 31463
spec 110 264 4714
spec 31725 261 31726
= 1 31272
refl 261
law 31729
subst 31728 261 254 4714 31730
subst 31724 254 261 31731 4714
mp 31723 31727 31732
mp 31446 31722 31733
mp 31440 31441 31734
intro 31735
mp 186 31736 30054
intro 31737
dne 31738
intro 31739
intro 31740
intro 31741
gen 31742
gen 31743
gen 31744
gen 31745
gen 31746
gen 31747
mp 274 31434 31748
intro 31749
imp 14472 89
spec 209 5 27264
imp 649 641
spec 206 5 4714
spec 31753 1 31754
mp 200 31755 4714
mp 204 31752 31756
spec 29676 1 29677
subst 14472 1 5 4714 14523
mp 104 31758 31759
mp 108 4714 31760
intro 31761
mp 31751 31757 31762
intro 31763
gen 31764
gen 31765
mp 251 31750 31766
intro 31767
imp 9750 89
spec 9749 1 4714
intro 4714
mp 235 4714 31771
mp 117 4714 4714
intro 31773
dne 31774
intro 31775
mp 236 31772 31776
intro 31777
mp 239 31770 31778
intro 31779
mp 31769 4714 31780
intro 31781
gen 31782
mp 203 31756 31783
intro 31784
dne 31785
mp 242 4714 31786
intro 31787
= 7725 5
imp 204 31789
imp 108 1767
imp 31791 89
imp 31790 31792
imp 31793 89
spec 240 0 4714
= 7727 1
spec 214 1 4714
spec 213 5 31797
mp 204 31798 4714
mp 108 31799 4714
subst 31796 1 5 31800 7731
intro 31801
mp 31790 4714 31802
mp 31791 31803 21178
intro 31804
mp 31794 31795 31805
intro 31806
mp 242 4714 31807
intro 31808
mp 200 31788 31809
intro 31810
dne 31811
gen 31812
gen 31813
mp 244 31768 31814
intro 31815
imp 117 89
= 221 220
* 112 193
= 220 31819
imp 31820 17021
imp 1321 31821
= 31819 221
imp 31823 15955
imp 14938 31824
all 31825
spec 226 5 4714
spec 31826 17 31827
spec 31822 1 31828
imp 29504 686
spec 206 17 4714
spec 31830 5 31831
mp 31817 31832 4714
mp 234 31829 31833
* 112 6
= 1 31835
refl 220
law 31837
subst 31836 220 221 4714 31838
mp 31818 31834 31839
subst 5244 5 17 31840 5281
mp 37 4714 31841
intro 31842
= 31819 220
imp 31844 14695
imp 132 31845
* 127 193
= 31847 221
= 127 5
imp 31848 31849
imp 9759 31850
all 31851
spec 226 17 4714
spec 31852 5 31853
spec 31846 1 31854
mp 117 31855 4714
mp 222 31856 4714
mp 37 4714 31857
intro 31858
mp 31817 31843 31859
intro 31860
dne 31861
intro 31862
gen 31863
gen 31864
gen 31865
mp 230 31816 31866
intro 31867
= 29106 0
= 127 128
= 1 2667
refl 5238
law 31872
subst 31871 5238 112 5240 31873
subst 31870 0 1 16299 31874
subst 14696 113 17 4714 31875
intro 31876
= 30937 0
= 20174 0
imp 31879 191
spec 218 64 4714
spec 31880 1 31881
+ 7696 5
= 31883 1
= 1 29513
mulS 1 5
law 31886
refl 29106
law 31888
subst 31885 29106 30937 31887 31889
subst 31884 29106 0 4714 31890
mp 31878 31882 31891
mp 191 31877 31892
intro 31893
+ 31835 29106
+ 31835 0
= 31895 31896
+ 1 29513
= 31898 7725
= 29513 0
imp 31899 31900
+ 1 29518
= 31902 13
= 29518 5
imp 31903 31904
all 31905
spec 46 29106 4714
spec 31906 0 31907
spec 31901 31835 31908
* 127 168
+ 31910 29513
= 31911 1
* 113 6
* 11061 168
= 31914 1
* 17 6
* 112 168
= 31917 1
+ 31910 0
= 1 31919
add0 31835
law 31921
refl 31896
law 31923
subst 31920 31896 31835 31922 31924
= 1 31910
refl 31835
law 31927
subst 31926 31835 31916 4714 31928
subst 31918 31835 31896 31925 31929
= 31914 2780
refl 31913
law 31932
subst 31931 113 17 4714 31933
subst 31915 31916 31896 31930 31934
+ 10982 112
+ 64 31936
+ 1 31937
= 1 31914
* 9362 7687
+ 5 127
* 31941 9341
= 31942 1
+ 1 64
+ 31944 31936
+ 28191 1
+ 5 20174
= 31946 31947
spec 22 64 25558
spec 31948 31936 31949
* 1 7687
* 112 7687
+ 31951 31952
* 5 9341
* 127 9341
+ 31954 31955
= 31956 1
+ 31944 31952
+ 28191 31955
= 31959 31946
= 31955 1
+ 112 10982
spec 8362 10982 8363
+ 26336 148
* 127 51
+ 31965 146
= 31966 1
+ 112 148
+ 127 146
= 31969 128
refl 31968
law 31971
subst 31970 148 10982 12070 31972
= 31966 12074
spec 53 112 4714
refl 31964
law 31976
subst 31974 26336 112 31975 31977
subst 31967 31968 31962 31973 31978
* 127 442
+ 31965 10493
= 31980 31981
spec 28269 51 28270
spec 31982 5 31983
subst 31961 31964 31962 31979 31984
subst 31961 31962 31936 31963 31985
refl 31958
law 31987
subst 31960 31952 31936 31986 31988
+ 1 31955
= 31956 31990
= 31954 1
+ 52 64
+ 10507 7696
= 31994 7698
refl 31993
law 31996
subst 31995 52 1 10921 31997
spec 10927 5 10929
subst 31992 31993 31944 31998 31999
refl 31953
law 32001
subst 31991 31951 31944 32000 32002
subst 31957 31958 31945 31989 32003
* 31941 1
+ 59 10493
= 32005 32006
spec 79 112 25671
spec 32007 7687 32008
subst 31943 31953 31945 32004 32009
subst 31943 31945 31938 31950 32010
* 9362 6
* 31941 168
= 32013 32005
refl 32012
law 32015
subst 32014 6 7687 27971 32016
spec 8362 1 8363
subst 31931 113 9362 32018 31933
subst 31915 32012 31940 32017 32019
subst 31915 31940 31938 32011 32020
subst 31939 31913 31938 32021 31933
+ 31936 31944
+ 19481 127
+ 32024 28191
= 32025 1
+ 64 112
+ 1 32027
+ 10982 32028
+ 7696 127
+ 5 32030
+ 19481 32031
= 32032 1
+ 10982 32027
+ 1 32034
+ 19481 32030
+ 5 32036
= 32037 8
+ 19481 20174
+ 7696 27417
= 32039 32040
spec 28373 64 28374
spec 32041 112 32042
refl 32035
law 32044
subst 32038 32034 31937 32043 32045
spec 28373 1 28374
spec 27419 32027 32047
subst 32033 32035 31938 32046 32048
+ 112 31944
+ 10982 32050
+ 127 28191
+ 19481 32052
= 32053 27417
= 32052 1
+ 112 64
+ 1 32056
+ 127 7696
+ 5 32058
= 32059 8
spec 8362 64 8363
refl 32057
law 32062
subst 32060 32056 32027 32061 32063
spec 25965 64 25966
subst 32055 32057 32028 32064 32065
refl 32051
law 32067
subst 32054 32050 32028 32066 32068
+ 32024 1
+ 19481 128
= 32070 32071
+ 19446 5
+ 32073 1
= 32074 28369
all 32075
spec 23 10982 4714
spec 32076 112 32077
spec 32072 31944 32078
subst 32026 32051 32029 32069 32079
subst 32026 32029 31938 32049 32080
+ 31936 29106
+ 32024 29513
= 32083 32070
= 29513 1
= 29513 59
subst 32086 6 7687 27971 31889
subst 32085 31951 31944 32000 32087
refl 32082
law 32089
subst 32084 29106 31944 32088 32090
= 31911 31898
= 31910 1
= 31910 10493
subst 32094 6 7687 27971 31928
subst 32093 31952 31936 31986 32095
refl 31895
law 32097
subst 32092 31835 31936 32096 32098
subst 31912 32082 32023 32091 32099
subst 31912 32023 31938 32081 32100
subst 31912 31938 31913 32022 32101
subst 31912 31913 31896 31935 32102
mp 31897 31909 32103
mp 31869 31894 32104
mp 14695 4714 32105
intro 32106
gen 32107
mp 116 4714 32108
intro 32109
dne 32110
intro 32111
intro 32112
gen 32113
gen 32114
gen 32115
mp 227 31868 32116
intro 32117
+ 5 193
= 32119 0
= 193 0
imp 32120 32121
imp 217 32122
all 32123
= 7725 0
imp 32125 1767
ind 217
mp 32126 32127 21178
= 9 0
nz 8
law 32130
s 18
= 32132 1
+ 17 6
= 1 32134
addS 5 1
law 32136
refl 32119
law 32138
subst 32135 32119 9 32137 32139
subst 32133 32119 0 4714 32140
mp 32129 32131 32141
intro 32142
dne 32143
intro 32144
intro 32145
gen 32146
mp 32124 32128 32147
gen 32148
mp 219 32118 32149
intro 32150
spec 23269 1 23270
mp 108 32152 4714
mp 187 32153 4714
mp 186 21192 32154
mp 204 32155 4714
mp 17813 21180 32156
intro 32157
dne 32158
intro 32159
intro 32160
gen 32161
gen 32162
mp 215 32151 32163
intro 32164
spec 1313 1 4714
= 17087 1
= 1 133
refl 135
law 32169
subst 32168 135 17 4714 32170
subst 5555 17 135 32171 6501
= 17087 128
+ 51 9362
+ 112 193
+ 127 6
= 1 32176
= 32176 1
+ 112 442
+ 127 7687
= 32180 1
+ 51 113
+ 51 11061
= 32183 442
refl 32182
law 32185
subst 32184 113 9362 32018 32186
spec 9351 1 9357
subst 32181 32182 32174 32187 32188
= 32176 128
refl 32175
law 32191
subst 32190 193 442 7741 32192
subst 32178 32179 32174 32189 32193
subst 32177 32175 32174 32194 32192
+ 8359 1
+ 6447 5
= 32197 1
+ 6447 1
= 32199 9350
spec 13488 112 13489
spec 32200 1 32201
subst 32198 32182 32174 32187 32202
= 17087 13
refl 414
law 32205
subst 32204 275 8359 8378 32206
subst 32167 32196 32174 32203 32207
subst 32167 32174 32175 32195 32208
subst 32173 193 5 28661 32209
subst 32167 135 17 32172 32210
mp 1274 32166 32211
intro 32212
mp 1315 4714 32213
intro 32214
gen 32215
mp 196 16312 32216
intro 32217
dne 32218
mp 1277 4714 32219
intro 32220
= 112 113
subst 32222 0 1 16299 15178
subst 5139 25 5 4714 32223
mp 37 4714 32224
intro 32225
dne 32226
mp 1277 4714 32227
intro 32228
mp 192 32221 32229
intro 32230
dne 32231
mp 1277 4714 32232
intro 32233
gen 32234
mp 107 4714 32235
intro 32236
dne 32237
intro 32238
intro 32239
gen 32240
gen 32241
mp 211 32165 32242
intro 32243
imp 583 16926
all 32245
imp 206 32246
all 32247
imp 97 89
imp 32249 16233
all 32250
ind 206
mp 97 4714 16263
intro 32253
dne 32254
intro 32255
gen 32256
mp 32251 32252 32257
spec 175 1 4714
spec 174 17 32259
spec 31830 1 4714
= 253 6
imp 32262 89
all 32263
imp 32264 89
imp 858 32265
spec 175 17 4714
spec 32266 1 32267
mp 121 32268 4714
subst 17027 193 5 28661 32269
mp 1277 4714 32270
intro 32271
mp 649 32261 32272
mp 641 32260 32273
subst 29500 193 5 28661 32274
mp 16121 4714 32275
intro 32276
gen 32277
mp 196 16312 32278
intro 32279
dne 32280
mp 16926 4714 32281
intro 32282
spec 97 6 4714
subst 16982 0 1 16299 32284
mp 16926 4714 32285
intro 32286
mp 192 32283 32287
intro 32288
dne 32289
intro 32290
gen 32291
intro 32292
gen 32293
mp 32248 32258 32294
mp 207 32244 32295
intro 32296
imp 32121 89
= 6 193
imp 32299 89
all 32300
imp 32301 89
imp 32298 32302
imp 198 32303
all 32304
imp 1767 89
= 0 193
imp 32307 89
all 32308
imp 32309 89
imp 32306 32310
ind 198
mp 1767 4714 16266
intro 32313
dne 32314
intro 32315
mp 32311 32312 32316
= 193 193
spec 32300 1 4714
refl 193
law 32320
mp 32318 32319 32321
intro 32322
intro 32323
intro 32324
gen 32325
mp 32305 32317 32326
mp 199 32297 32327
intro 32328
spec 110 1 4714
spec 109 5 32330
subst 5244 5 1 4714 5281
mp 14472 32331 32332
mp 204 21193 32333
mp 17813 21180 32334
intro 32335
intro 32336
gen 32337
gen 32338
mp 190 32329 32339
intro 32340
nz 1
law 32342
= 32119 7727
+ 1 6
= 32345 7725
= 6 0
imp 32346 32347
+ 1 168
= 32349 13
= 168 5
imp 32350 32351
all 32352
spec 46 193 4714
spec 32353 0 32354
spec 32348 5 32355
= 32134 1
= 1 9368
refl 7727
law 32359
subst 32358 7727 5 18053 32360
subst 27942 5 7727 32361 4714
+ 17 7687
= 32363 1
+ 17 442
= 32365 27951
spec 25807 51 25808
spec 32366 1 32367
subst 32364 13486 27939 27949 32368
= 32134 25
subst 32370 193 442 7741 32139
subst 32357 26913 27939 32369 32371
subst 32357 27939 7 27976 32372
subst 32357 7 7727 32362 32373
mp 32344 32356 32374
mp 32121 32343 32375
mp 89 4714 32376
intro 32377
gen 32378
mp 179 4714 32379
intro 32380
dne 32381
intro 32382
gen 32383
mp 182 32341 32384
intro 32385
spec 29776 1 4714
+ 275 5
= 32388 193
subst 15962 25 5 4714 15970
subst 5244 5 25 32390 5281
= 32388 1
+ 51 42
s 25
s 135
= 1 32395
= 32395 1
+ 42 51
+ 5 112
+ 32399 51
= 32400 1
+ 1 9341
spec 26914 17 26916
+ 1 2905
+ 5 2791
= 32405 8
refl 32404
law 32407
subst 32406 2905 9341 9365 32408
+ 32399 1
= 32410 25805
spec 22 17 25558
spec 32411 51 32412
subst 32401 32404 32402 32409 32413
subst 32401 32402 32393 32403 32414
s 42
= 1 32400
+ 42 0
s 32418
+ 32399 0
s 32420
= 32421 193
add0 42
law 32423
refl 32419
law 32425
subst 32422 32418 42 32424 32426
addS 42 0
law 32428
subst 32401 32419 32416 32427 32429
refl 32398
law 32431
subst 32417 32398 32416 32430 32432
= 32395 193
spec 9363 1 9364
refl 32394
law 32436
subst 32434 25 42 32435 32437
subst 32397 32416 32398 32433 32438
subst 32397 32398 32393 32415 32439
subst 32396 32394 32393 32440 32437
+ 8359 5
= 32442 1
+ 51 135
= 32444 442
refl 27951
law 32446
subst 32445 25 42 32435 32447
= 32196 32182
spec 13488 17 13489
spec 32449 1 32450
subst 32443 27951 32393 32448 32451
= 32388 13
refl 169
law 32454
subst 32453 168 9341 9382 32455
subst 32392 27950 32393 32452 32456
subst 32392 32393 32394 32441 32457
subst 32389 25 5 32391 32458
mp 170 32387 32459
intro 32460
mp 29778 4714 32461
intro 32462
gen 32463
mp 107 4714 32464
intro 32465
dne 32466
intro 32467
gen 32468
gen 32469
mp 176 32386 32470
intro 32471
spec 130 1 4714
+ 113 5
= 32474 18
= 18886 113
= 11061 112
imp 32476 32477
= 23830 8
= 14573 5
imp 32479 32480
all 32481
spec 40 113 4714
spec 32482 17 32483
spec 32478 5 32484
+ 11061 17
= 32486 1
+ 1 32399
+ 133 5
= 1 32489
= 32489 1
+ 17 127
+ 32492 5
= 32493 1
+ 5 9362
spec 32 112 25823
+ 17 11061
= 32497 25
refl 25805
law 32499
subst 32498 113 9362 32018 32500
+ 32492 1
+ 17 128
= 32502 32503
spec 25517 112 25518
spec 32504 1 32505
subst 32494 25805 32495 32501 32506
subst 32494 32495 32488 32496 32507
= 32489 13
spec 8362 5 8363
refl 159
law 32511
subst 32509 135 32399 32510 32512
subst 32491 32410 32488 32508 32513
subst 32490 159 32488 32514 32512
+ 9362 5
+ 31941 17
= 32517 1
+ 1 135
+ 5 133
= 32520 8
refl 32519
law 32522
subst 32521 135 32399 32510 32523
+ 31941 1
= 32525 25964
spec 22 112 25558
spec 32526 5 32527
subst 32518 32519 32488 32524 32528
= 32486 42
refl 32474
law 32531
subst 32530 113 9362 32018 32532
subst 32487 32516 32488 32529 32533
subst 32487 32488 159 32515 32534
subst 32487 159 18 4714 32535
mp 32475 32485 32536
mp 114 32473 32537
intro 32538
mp 132 4714 32539
intro 32540
gen 32541
mp 162 4714 32542
intro 32543
dne 32544
intro 32545
gen 32546
gen 32547
gen 32548
mp 167 32472 32549
intro 32550
+ 5544 1
= 32552 146
imp 32553 89
all 32554
imp 32555 89
+ 5546 1
= 32557 5544
imp 32558 89
all 32559
imp 32560 89
+ 10982 10493
+ 5544 32562
= 32563 146
spec 32559 32562 4714
+ 19481 64
+ 5546 32566
= 32567 10459
= 1 9295
refl 774
law 32570
subst 32569 774 127 4714 32571
subst 22293 127 774 32572 22396
* 9295 5
+ 19481 32574
+ 5546 32575
* 9295 1
= 32576 32577
= 1 11061
refl 113
law 32580
subst 32579 113 17 4714 32581
subst 5555 17 113 32582 6501
= 32576 1
+ 10982 19446
+ 7333 32585
+ 64 32586
* 774 113
* 9295 11061
= 1 32589
= 32589 1
+ 5 254
* 32592 9362
+ 17 471
* 32594 31941
= 32595 1
+ 64 10982
+ 7333 19446
+ 32597 32598
+ 7696 19481
+ 7265 19459
+ 32600 32601
= 32602 1
+ 10982 32598
+ 64 32604
+ 19481 32601
+ 7696 32606
= 32607 20174
+ 19481 25489
+ 7265 27417
= 32609 32610
spec 28373 7333 28374
spec 32611 19446 32612
refl 32605
law 32614
subst 32608 32604 32586 32613 32615
+ 32600 1
= 32617 32040
spec 21017 10982 21018
spec 32618 32598 32619
subst 32603 32605 32587 32616 32620
* 5 9362
* 254 9362
+ 32622 32623
* 17 31941
* 471 31941
+ 32625 32626
= 32627 1
+ 32597 32623
+ 32600 32626
= 32630 32617
= 32626 1
+ 7324 5544
+ 7273 5546
= 32634 1
+ 7333 5544
+ 7265 5546
= 32637 25489
refl 32636
law 32639
subst 32638 5544 19446 19937 32640
+ 1 5546
= 32634 32642
refl 32633
law 32644
subst 32643 7324 7333 11038 32645
subst 32635 32636 32598 32641 32646
* 471 8
+ 7273 6690
= 32648 32649
spec 7501 1 7502
spec 32650 112 32651
subst 32632 32633 32598 32647 32652
refl 32629
law 32654
subst 32631 32623 32598 32653 32655
+ 1 32626
= 32627 32657
= 32625 1
+ 59 10982
+ 69 19481
= 32661 28213
refl 32660
law 32663
subst 32662 59 64 20184 32664
spec 72 112 20552
subst 32659 32660 32597 32665 32666
refl 32624
law 32668
subst 32658 32622 32597 32667 32669
subst 32628 32629 32599 32656 32670
* 32594 1
+ 70 6690
= 32672 32673
spec 20217 254 20218
spec 32674 9362 32675
subst 32596 32624 32599 32671 32676
subst 32596 32599 32587 32621 32677
* 32592 113
* 32594 11061
= 32680 32672
refl 32679
law 32682
subst 32681 113 9362 32018 32683
* 1 11061
= 32589 32685
spec 10934 5 10935
refl 32588
law 32688
subst 32686 774 32592 32687 32689
subst 32591 32679 32593 32684 32690
subst 32591 32593 32587 32678 32691
subst 32590 32588 32587 32692 32689
+ 7333 10982
+ 64 32694
+ 19446 32695
+ 7265 19481
+ 7696 32697
+ 19459 32698
= 32699 1
+ 19446 32694
+ 64 32701
+ 19459 32697
+ 7696 32703
= 32704 20174
= 32703 1
+ 19446 10982
+ 7333 32707
+ 19459 19481
+ 7265 32709
= 32710 25489
+ 19459 1
+ 1 19459
= 32712 32713
spec 15 19446 4714
spec 32714 10982 32715
refl 32708
law 32717
subst 32711 32707 32585 32716 32718
+ 19459 25489
+ 7265 32712
= 32720 32721
+ 7154 8
+ 7154 1
+ 5 32724
= 32723 32725
all 32726
spec 34 19446 4714
spec 32727 7333 32728
spec 32722 10982 32729
subst 32706 32708 32586 32719 32730
refl 32702
law 32732
subst 32705 32701 32586 32731 32733
+ 19459 20174
+ 7696 32712
= 32735 32736
spec 32727 64 32728
spec 32737 32694 32738
subst 32700 32702 32587 32734 32739
* 774 1
+ 10982 32741
+ 19446 32742
+ 19459 32575
= 32744 32712
= 32575 1
+ 64 7333
+ 10982 32747
+ 7696 7265
+ 19481 32749
= 32750 1
+ 10982 7333
+ 64 32752
+ 19481 7265
+ 7696 32754
= 32755 20174
spec 28214 7333 28215
refl 32753
law 32758
subst 32756 32752 32694 32757 32759
spec 32041 7333 32042
subst 32751 32753 32695 32760 32761
= 32575 27417
= 32574 1
* 32592 1
* 32594 5
= 32766 1
+ 59 7324
+ 69 7273
= 32769 1
+ 64 7324
+ 7696 7273
= 32772 20174
refl 32771
law 32774
subst 32773 7324 7333 11038 32775
= 32769 20566
refl 32768
law 32778
subst 32777 59 64 20184 32779
subst 32770 32771 32747 32776 32780
spec 32674 1 32675
subst 32767 32768 32747 32781 32782
= 32574 64
refl 32741
law 32785
subst 32784 774 32592 32687 32786
subst 32764 32765 32747 32783 32787
refl 32742
law 32789
subst 32763 32741 32747 32788 32790
subst 32746 32748 32695 32762 32791
refl 32743
law 32793
subst 32745 32742 32695 32792 32794
+ 1 32575
= 32576 32796
+ 5544 32742
refl 32798
law 32799
subst 32797 5544 19446 19937 32800
subst 32584 32743 32696 32795 32801
subst 32584 32696 32587 32740 32802
subst 32584 32587 32588 32693 32803
subst 32578 113 17 32583 32804
subst 32568 774 127 32573 32805
mp 32564 32565 32806
intro 32807
mp 32561 4714 32808
intro 32809
gen 32810
mp 116 4714 32811
intro 32812
dne 32813
mp 32556 4714 32814
intro 32815
gen 32816
mp 131 4714 32817
intro 32818
dne 32819
intro 32820
intro 32821
gen 32822
gen 32823
gen 32824
gen 32825
mp 158 32551 32826
intro 32827
+ 1187 1
= 32829 133
imp 32830 89
all 32831
imp 32832 89
+ 5548 1
= 32834 1187
imp 32835 89
all 32836
imp 32837 89
+ 1187 8
= 32839 133
spec 32836 8 4714
+ 5548 18
= 32842 9362
+ 9295 1
= 32842 32844
= 32842 1
+ 112 254
+ 5 32847
+ 1 32848
+ 774 113
+ 9295 11061
= 1 32851
= 32851 1
+ 32592 9362
+ 32594 31941
= 32855 1
+ 1 32847
+ 5 32857
spec 32 32847 25823
+ 254 9362
+ 5 32860
+ 471 31941
+ 17 32862
= 32863 25
= 32862 1
+ 1 1187
+ 5 5548
= 32867 8
spec 10934 112 10935
refl 32866
law 32870
subst 32868 1187 32847 32869 32871
spec 18570 1 18571
spec 6394 112 32873
subst 32865 32866 32857 32872 32874
refl 32861
law 32876
subst 32864 32860 32857 32875 32877
+ 32594 1
+ 17 1040
= 32879 32880
spec 25517 254 25518
spec 32881 9362 32882
subst 32856 32861 32858 32878 32883
subst 32856 32858 32849 32859 32884
+ 32592 113
+ 32594 11061
= 32887 32879
refl 32886
law 32889
subst 32888 113 9362 32018 32890
+ 1 11061
= 32851 32892
refl 32850
law 32894
subst 32893 774 32592 32687 32895
subst 32853 32886 32854 32891 32896
subst 32853 32854 32849 32885 32897
subst 32852 32850 32849 32898 32895
+ 32847 13
+ 6378 25567
= 32901 1
+ 1 32592
+ 112 32903
+ 5 32594
+ 127 32905
= 32906 1
+ 112 32592
+ 1 32908
+ 127 32594
+ 5 32910
= 32911 8
+ 127 25
= 32913 32503
spec 9355 5 9356
spec 32914 254 32915
refl 32909
law 32917
subst 32912 32908 32848 32916 32918
spec 25965 32592 25966
subst 32907 32909 32849 32919 32920
+ 254 13
+ 112 32922
+ 471 25567
+ 127 32924
= 32925 128
= 32924 1
+ 1 774
+ 5 9295
= 32929 8
refl 32928
law 32931
subst 32930 774 32592 32687 32932
spec 6394 5 32873
subst 32927 32928 32903 32933 32934
refl 32923
law 32936
subst 32926 32922 32903 32935 32937
+ 6378 1
+ 127 1040
= 32939 32940
+ 774 1
= 32942 9352
all 32943
spec 23 112 4714
spec 32944 254 32945
spec 32941 13 32946
subst 32902 32923 32904 32938 32947
subst 32902 32904 32849 32921 32948
+ 32847 8
+ 6378 18
= 32951 32939
refl 32950
law 32953
subst 32952 8 13 25765 32954
+ 1 18
= 32842 32956
refl 32839
law 32958
subst 32957 1187 32847 32869 32959
subst 32846 32950 32900 32955 32960
subst 32846 32900 32849 32949 32961
subst 32846 32849 32850 32899 32962
subst 32845 113 17 32583 32963
subst 32843 774 127 32573 32964
mp 32840 32841 32965
intro 32966
mp 32838 4714 32967
intro 32968
gen 32969
mp 116 4714 32970
intro 32971
dne 32972
mp 32833 4714 32973
intro 32974
gen 32975
mp 131 4714 32976
intro 32977
dne 32978
intro 32979
intro 32980
gen 32981
gen 32982
gen 32983
gen 32984
mp 145 32828 32985
intro 32986
= 18887 17
spec 2617 8 4714
+ 254 18
= 32990 1
= 32990 13
= 1 14573
subst 32993 11061 112 4714 23949
subst 6694 112 11061 32994 7145
+ 1 31941
+ 14573 5
= 1 32997
= 32997 1
+ 24117 5
= 33000 1
+ 5 8361
spec 32 127 25823
+ 17 774
= 33004 25
spec 6472 1 6473
refl 25964
law 33007
subst 33005 128 8361 33006 33008
+ 24117 1
+ 17 2476
= 33010 33011
spec 25517 127 25518
spec 33012 1 33013
subst 33001 25964 33002 33009 33014
subst 33001 33002 32996 33003 33015
= 32997 13
spec 6472 5 6473
refl 18886
law 33019
subst 33017 11061 31941 33018 33020
subst 32999 32525 32996 33016 33021
subst 32998 18886 32996 33022 33020
+ 127 13
+ 254 25567
= 33025 1
+ 5 14573
= 33027 8
refl 32892
law 33029
subst 33028 11061 31941 33018 33030
spec 6395 1 6396
spec 9354 5 33032
subst 33026 32892 32996 33031 33033
= 32990 2476
refl 18887
law 33036
subst 33035 8 13 25765 33037
subst 32991 33024 32996 33034 33038
subst 32991 32996 18886 33023 33039
subst 32992 11061 112 32995 33040
subst 32991 113 17 32583 33041
mp 32988 32989 33042
intro 33043
mp 2619 4714 33044
intro 33045
gen 33046
mp 116 4714 33047
intro 33048
dne 33049
mp 14938 4714 33050
intro 33051
gen 33052
mp 116 4714 33053
intro 33054
dne 33055
intro 33056
intro 33057
gen 33058
gen 33059
gen 33060
mp 126 32987 33061
intro 33062
spec 106 0 4714
= 9368 1
subst 33065 5 1 4714 18053
mp 31796 33064 33066
intro 33067
intro 33068
gen 33069
gen 33070
mp 111 33063 33071
intro 33072
= 7670 193
spec 100 51 4714
= 1 6
subst 33076 193 442 7741 32321
subst 7724 442 193 33077 7715
mp 33074 33075 33078
intro 33079
gen 33080
mp 103 33073 33081
intro 33082
spec 95 1 4714
spec 3 1 4714
mp 3 33084 33085
intro 33086
gen 33087
mp 98 33083 33088
intro 33089
= 7725 1
spec 90 0 4714
mp 33091 33092 7731
intro 33093
gen 33094
mp 93 33090 33095
intro 33096
* 69 193
* 17 221
= 33098 33099
imp 84 33100
all 33101
* 5 9409
= 1819 33103
ind 84
* 69 0
= 33106 1
* 5 0
* 17 0
= 33109 70
= 1 33108
refl 9409
law 33112
subst 33111 9409 0 9411 33113
refl 33108
law 33115
subst 33110 0 9409 33114 33116
= 1 33109
mul0 5
law 33119
subst 33118 33108 0 33120 33116
subst 12157 33108 33103 33117 33121
mul0 59
law 33123
subst 33107 0 33103 33122 33124
mp 33104 33105 33125
* 671 6
= 33127 1
+ 82 69
* 671 5
+ 33130 671
= 33131 1
+ 83 69
+ 28584 671
= 33134 1
+ 59 5
* 17 33136
+ 69 17
* 112 33138
= 33139 615
= 1 31916
mulS 5 1
law 33142
refl 221
law 33144
subst 33141 221 33136 33143 33145
refl 33137
law 33147
subst 33140 33136 221 33146 33148
= 1 33139
+ 69 1
* 112 33151
+ 28584 615
= 33152 33153
spec 10496 59 10497
spec 33154 5 33155
subst 33150 33137 33133 33156 33148
subst 33135 33137 33099 33149 33157
= 33131 27753
refl 33129
law 33160
subst 33159 82 83 4714 33161
subst 33132 33133 33099 33158 33162
mulS 69 1
law 33164
subst 33128 33129 33099 33163 33165
intro 33166
gen 33167
mp 33102 33126 33168
gen 33169
gen 33170
mp 87 33097 33171
intro 33172
* 2202 5
= 33174 1
* 1 18
* 5 2202
= 33177 1
+ 7587 64
+ 10982 7696
= 33180 1
+ 70 64
+ 148 7696
+ 148 1
= 33183 33184
spec 66 1 4714
spec 65 5 33186
refl 33182
law 33188
subst 33185 64 59 33187 33189
= 33180 7698
spec 65 17 33186
refl 33179
law 33193
subst 33191 7587 70 33192 33194
subst 33181 33182 77 33190 33195
* 5 113
+ 10982 59
= 33197 33198
spec 73 17 10928
spec 33199 5 33200
subst 33178 33179 77 33196 33201
* 1 2202
= 3307 33203
spec 66 18 4714
spec 33204 1 33205
subst 33175 33176 77 33202 33206
gen 33207
gen 33208
gen 33209
mp 81 33173 33210
intro 33211
* 17 32119
+ 69 220
= 33213 33214
imp 72 33215
all 33216
* 5 7725
+ 59 33108
= 33218 33219
ind 72
* 17 7727
= 33222 1
+ 59 0
+ 69 0
= 33225 33151
refl 33224
law 33227
subst 33226 0 33108 33121 33228
= 1 33225
add0 59
law 33231
subst 33230 33224 59 33232 33228
subst 5098 33224 33219 33229 33233
= 33222 70
refl 33218
law 33236
subst 33235 7725 1 7731 33237
subst 33223 59 33219 33234 33238
mp 33220 33221 33239
* 112 32134
= 33241 1
* 17 9
* 112 32132
= 33244 1
+ 68 17
* 112 18
+ 33247 112
= 33248 1
+ 71 17
+ 671 148
+ 33251 112
= 33252 1
+ 70 17
+ 69 33254
+ 148 112
+ 671 33256
+ 671 1
= 33257 33258
mulS 17 1
law 33260
subst 31836 220 33254 33261 31838
refl 33255
law 33263
subst 33259 33254 220 33262 33264
+ 33251 1
+ 671 33184
= 33266 33267
+ 15434 5
+ 33269 1
+ 15434 8
= 33270 33271
all 33272
spec 23 69 4714
spec 33273 70 33274
spec 33268 17 33275
subst 33253 33255 33214 33265 33276
= 33248 9362
refl 33246
law 33279
subst 33278 68 71 4714 33280
subst 33249 33250 33214 33277 33281
mulS 17 8
law 33283
subst 33245 33246 33214 33282 33284
= 33241 615
refl 33213
law 33287
subst 33286 32119 9 32137 33288
subst 33242 33243 33214 33285 33289
intro 33290
gen 33291
mp 33217 33240 33292
gen 33293
gen 33294
mp 75 33212 33295
intro 33296
= 221 7742
imp 65 33298
all 33299
= 9409 48
ind 65
= 33108 1
* 0 5
= 1 33304
refl 48
law 33306
subst 33305 48 0 8924 33307
subst 33303 0 48 33308 9411
mp 33301 33302 33309
= 31916 1
= 33138 1
= 1 7681
spec 62 1 4714
spec 61 5 33314
subst 33313 7742 7683 33315 7744
= 33138 42
refl 33136
law 33318
subst 33317 59 64 4714 33319
subst 33312 7683 7742 33316 33320
subst 33311 33136 7742 33321 33143
intro 33322
gen 33323
mp 33300 33310 33324
gen 33325
mp 67 33297 33326
intro 33327
* 6 193
+ 221 193
= 33329 33330
imp 61 33331
all 33332
+ 9409 0
= 30823 33334
ind 61
= 30827 1
+ 33108 0
= 1 33338
add0 9409
law 33340
refl 33334
law 33342
subst 33339 33334 9409 33341 33343
subst 12157 9409 33334 33344 33114
subst 33337 0 33334 33345 30831
mp 33335 33336 33346
* 168 6
= 33348 1
+ 391 168
= 33350 1
+ 60 6
+ 69 5
+ 33353 168
= 33354 1
+ 60 5
s 33356
+ 33353 17
s 33358
= 33359 1
+ 33136 1
s 33361
+ 33138 5
s 33363
= 33364 1
+ 33136 193
+ 33138 6
= 33367 32345
refl 33366
law 33369
subst 33368 33136 221 33146 33370
= 1 33367
addS 33136 1
law 33373
subst 33372 33366 33362 33374 33370
subst 33365 33366 33330 33371 33375
= 33359 193
+ 33353 1
+ 33151 5
= 33378 33379
+ 757 1
+ 33258 5
= 33381 33382
all 33383
spec 29 59 4714
spec 33384 1 33385
spec 33380 5 33386
refl 33357
law 33388
subst 33377 33356 33361 33387 33389
subst 33360 33362 33330 33376 33390
addS 60 5
law 33392
subst 33355 33357 33330 33391 33393
= 33350 32349
subst 33395 58 60 4714 30944
subst 33351 33352 33330 33394 33396
mulS 6 1
law 33398
subst 33349 30942 33330 33397 33399
intro 33400
gen 33401
mp 33333 33347 33402
gen 33403
mp 63 33328 33404
intro 33405
* 51 193
= 33407 193
imp 56 33408
all 33409
* 51 0
= 33411 0
ind 56
mul0 51
law 33414
mp 33412 33413 33415
* 51 6
= 33417 1
+ 55 51
+ 372 51
= 33420 1
+ 55 0
s 33422
+ 372 0
s 33424
= 33425 1
s 55
= 373 193
refl 33427
law 33429
subst 33428 55 1 4714 33430
= 33425 193
add0 55
law 33433
refl 33423
law 33435
subst 33432 33422 55 33434 33436
subst 33426 33427 193 33431 33437
addS 55 0
law 33439
subst 33421 33423 193 33438 33440
mulS 51 1
law 33442
subst 33418 33419 193 33441 33443
intro 33444
gen 33445
mp 33410 33416 33446
mp 57 33406 33447
intro 33448
= 10507 1
+ 9409 1
+ 33108 5
= 33452 1
= 33452 13
refl 33451
law 33455
subst 33454 9409 0 9411 33456
subst 33453 2 1 33085 33457
mulS 1 0
law 33459
subst 33450 33451 1 33458 33460
gen 33461
mp 54 33449 33462
intro 33463
* 0 193
= 33465 0
imp 49 33466
all 33467
* 0 0
= 33469 0
ind 49
mul0 0
law 33472
mp 33470 33471 33473
* 0 6
= 33475 1
+ 48 0
+ 33304 0
= 33478 1
add0 48
law 33480
subst 33479 48 0 4714 33481
mulS 0 1
law 33483
subst 33476 33477 0 33482 33484
intro 33485
gen 33486
mp 33468 33474 33487
mp 50 33464 33488
intro 33489
= 113 25
imp 33491 14695
= 128 8
imp 33493 31849
all 33494
spec 40 17 4714
spec 33495 5 33496
spec 33492 1 33497
= 32399 1
spec 14 5 7714
subst 33499 13 8 33500 4714
subst 9785 42 8 33501 32435
mp 36 33498 33502
intro 33503
gen 33504
gen 33505
gen 33506
mp 47 33490 33507
intro 33508
+ 17 193
= 33510 32119
imp 33511 37
imp 38 33512
all 33513
= 7727 7725
imp 33515 104
ind 38
subst 33065 7725 1 7731 4714
subst 8917 7727 1 33518 32361
intro 33519
mp 33516 33517 33520
= 32394 9
inj 25 8
law 33523
+ 112 6
= 33525 1
subst 33526 32119 9 32137 4714
= 1 33525
addS 17 1
law 33529
refl 33510
law 33531
subst 33528 33510 32394 33530 33532
subst 32397 33510 9 33527 33533
mp 33522 33524 33534
mp 36 4714 33535
intro 33536
intro 33537
gen 33538
mp 33514 33521 33539
gen 33540
gen 33541
mp 41 33509 33542
intro 33543
+ 112 18
= 33545 1
+ 2202 5
= 33547 1
+ 25567 1
+ 9337 1
= 33550 26211
spec 25517 17 25518
spec 33551 1 33552
= 33547 13
spec 9363 5 9364
refl 19
law 33556
subst 33554 18 25567 33555 33557
subst 33548 33549 31 33553 33558
= 1 33547
= 16017 26210
spec 18889 5 18890
spec 33561 1 33562
subst 33560 19 20 33563 33557
subst 33546 19 31 33559 33564
gen 33565
gen 33566
gen 33567
mp 35 33544 33568
intro 33569
+ 17 13
+ 135 17
= 1 33572
spec 18889 1 18890
spec 25516 5 33574
refl 26
law 33576
subst 33573 26 33571 33575 33577
= 33545 113
refl 20
law 33580
subst 33579 8 13 25765 33581
subst 33546 33571 26 33578 33582
subst 33548 20 26 33583 33563
gen 33584
gen 33585
gen 33586
mp 30 33570 33587
intro 33588
+ 18 193
+ 17 32119
= 33590 33591
imp 21 33592
all 33593
+ 8 0
+ 5 7725
= 33595 33596
ind 21
+ 18 0
= 33599 1
= 1 7727
refl 7725
law 33602
subst 33601 7725 1 7731 33603
subst 15953 1 7725 33604 17705
add0 8
law 33606
subst 33600 8 33596 33605 33607
mp 33597 33598 33608
+ 2202 6
= 33610 1
s 19
s 33547
= 33613 1
s 20
s 33545
= 33616 1
+ 17 9
+ 112 32132
= 33619 113
refl 33618
law 33621
subst 33620 9 32119 32140 33622
= 1 33619
addS 17 8
law 33625
subst 33624 33618 33615 33626 33622
subst 33617 33618 33591 33623 33627
= 33613 193
refl 33612
law 33630
subst 33629 19 20 4714 33631
subst 33614 33615 33591 33628 33632
addS 18 1
law 33634
subst 33611 33612 33591 33633 33635
intro 33636
gen 33637
mp 33594 33609 33638
gen 33639
gen 33640
mp 24 33589 33641
intro 33642
= 32119 27934
imp 14 33644
all 33645
= 7725 2
ind 14
= 1 21452
refl 2
law 33650
subst 33649 2 1 33085 33651
subst 31796 1 2 33652 7731
mp 33647 33648 33653
s 13
= 1 27937
spec 11 1 4714
spec 10 5 33657
subst 33656 27934 33655 33658 27982
= 32132 193
refl 9
law 33661
subst 33660 8 13 4714 33662
subst 32133 33655 27934 33659 33663
subst 32357 9 27934 33664 32137
intro 33665
gen 33666
mp 33646 33654 33667
gen 33668
mp 16 33643 33669
intro 33670
+ 6 193
s 32119
= 33672 33673
imp 10 33674
all 33675
+ 193 0
= 33677 7726
ind 10
+ 6 0
= 33680 1
subst 32299 1 7725 33604 32321
add0 193
law 33683
subst 33681 193 7726 33682 33684
mp 33678 33679 33685
+ 168 6
= 33687 1
s 7
s 27940
= 33690 1
s 9
s 32132
= 33693 193
refl 33692
law 33695
subst 33694 9 32119 32140 33696
= 33690 193
refl 33689
law 33699
subst 33698 7 9 4714 33700
subst 33691 33692 33673 33697 33701
addS 6 1
law 33703
subst 33688 33689 33673 33702 33704
intro 33705
gen 33706
mp 33676 33686 33707
gen 33708
mp 12 33671 33709
intro 33710
+ 0 193
= 33712 193
imp 3 33713
all 33714
+ 0 0
= 33716 0
ind 3
mp 33717 33718 17766
+ 0 6
= 33720 1
s 2
s 21452
= 33723 193
refl 33722
law 33725
subst 33724 2 1 4714 33726
addS 0 1
law 33728
subst 33721 33722 193 33727 33729
intro 33730
gen 33731
mp 33715 33719 33732
mp 4 33711 33733"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 2 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n8) = (n0 + n1))) → ((((∀ n9 : Nat, ((((n0 + n1) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n0 + n1) + n2)) → False)) → False) → (((Nat.succ 0) + n8) = ((n0 + n1) + n2))) → ((((∀ n9 : Nat, (((((n0 + n1) + n2) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n2 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n2 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n1 + n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + n2)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n2)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (n1 + n2))) → False)) → False) → (((Nat.succ 0) + n8) = (n0 + (n1 + n2)))) → ((((∀ n9 : Nat, ((((n0 + (n1 + n2)) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (n1 + n2)) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, ((((n1 + n2) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((n1 + n2) + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n1 + n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n4) = n5)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + n1))) → (((Nat.succ 0) + n8) = (n0 + n1))) ∧ ((∃ n9 : Nat, (((n0 + n1) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n3 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n0 + n1) + n2))) → (((Nat.succ 0) + n8) = ((n0 + n1) + n2))) ∧ ((∃ n9 : Nat, ((((n0 + n1) + n2) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n2 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n4 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n1 + n2))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + n2)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n2)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (n1 + n2)))) → (((Nat.succ 0) + n8) = (n0 + (n1 + n2)))) ∧ ((∃ n9 : Nat, (((n0 + (n1 + n2)) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (n1 + n2))) → (n7 = 0)) ∧ ((∃ n9 : Nat, (((n1 + n2) + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((n1 + n2) + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n1 + n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n5 = (n6 * n7)))))) → ((n3 * n4) = n5)))))))))) :=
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
