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
  peanis_table% "v n6
v n0
+ 0 1
v n7
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
v n4
+ 9 10
= 11 0
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 10 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
v n3
+ 9 25
= 26 0
imp 8 27
= 25 19
imp 18 29
imp 30 5
imp 28 31
imp 32 5
s 19
s 34
+ 35 1
v n1
* 34 37
s 38
= 36 39
imp 40 5
all 41
imp 42 5
v n2
* 1 39
+ 45 34
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
s 44
+ 54 1
v n12
= 55 56
imp 57 5
all 58
imp 59 5
s 37
+ 61 1
* 54 25
s 63
= 62 64
imp 65 5
all 66
imp 67 5
* 1 64
+ 69 37
= 10 70
imp 71 5
all 72
imp 73 5
imp 74 5
imp 68 75
imp 76 5
* 54 37
s 78
+ 79 1
s 54
* 81 25
s 82
= 80 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 78
= 10 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 77 96
imp 60 97
all 98
all 99
s 10
+ 101 1
v n10
s 103
* 104 37
s 105
= 102 106
imp 107 5
all 108
imp 109 5
* 1 106
+ 111 10
= 44 112
imp 113 5
all 114
imp 115 5
imp 116 5
imp 110 117
imp 118 5
imp 119 5
imp 100 120
imp 121 5
imp 122 5
imp 53 123
imp 124 5
imp 125 5
all 126
imp 127 5
imp 128 5
all 129
imp 130 5
+ 34 1
+ 3 34
v n9
+ 133 134
= 132 135
imp 136 5
all 137
imp 138 5
+ 0 34
v n8
+ 140 141
= 132 142
imp 139 143
+ 135 1
= 145 34
imp 146 5
all 147
imp 148 5
= 1 19
imp 149 150
imp 151 5
imp 144 152
imp 153 5
= 62 134
imp 155 5
all 156
imp 157 5
= 37 19
imp 158 159
+ 134 1
= 161 37
imp 162 5
all 163
imp 164 5
+ 56 25
= 166 10
= 55 134
imp 168 5
all 169
imp 170 5
imp 171 97
all 172
all 173
s 9
+ 175 1
s 3
* 177 37
s 178
= 176 179
imp 180 5
all 181
imp 182 5
* 1 179
+ 184 9
= 44 185
imp 186 5
all 187
imp 188 5
imp 189 5
imp 183 190
imp 191 5
imp 192 5
imp 174 193
imp 194 5
imp 195 5
imp 53 196
imp 197 5
imp 198 5
all 199
imp 200 5
imp 201 5
all 202
imp 203 5
v n17
= 55 205
imp 206 5
all 207
imp 208 5
imp 209 97
all 210
all 211
v n15
s 213
* 214 37
s 215
= 102 216
imp 217 5
all 218
imp 219 5
* 1 216
+ 221 10
= 44 222
imp 223 5
all 224
imp 225 5
imp 226 5
imp 220 227
imp 228 5
imp 229 5
imp 212 230
imp 231 5
imp 232 5
imp 53 233
imp 234 5
imp 235 5
all 236
imp 237 5
imp 238 5
all 239
imp 240 5
= 55 141
imp 242 5
all 243
imp 244 5
imp 245 97
all 246
all 247
s 25
+ 249 1
s 0
* 251 37
s 252
= 250 253
imp 254 5
all 255
imp 256 5
* 1 253
+ 258 25
= 44 259
imp 260 5
all 261
imp 262 5
imp 263 5
imp 257 264
imp 265 5
imp 266 5
imp 248 267
imp 268 5
imp 269 5
imp 53 270
imp 271 5
imp 272 5
all 273
imp 274 5
imp 275 5
all 276
imp 277 5
* 37 1
* 279 9
= 280 44
imp 281 5
imp 278 282
imp 283 5
imp 284 5
imp 241 285
imp 286 5
imp 287 5
imp 204 288
imp 289 5
imp 290 5
imp 167 291
imp 292 5
imp 293 5
all 294
imp 295 5
imp 296 5
all 297
imp 298 5
imp 299 5
all 300
imp 301 5
imp 302 5
all 303
imp 304 5
imp 165 305
imp 306 5
imp 160 307
imp 308 5
imp 309 5
imp 154 310
imp 311 5
imp 312 5
all 313
imp 314 5
= 10 279
imp 316 5
imp 315 317
imp 318 5
imp 319 5
imp 131 320
imp 321 5
imp 322 5
all 323
imp 324 5
imp 325 5
all 326
imp 327 5
+ 9 37
= 329 0
imp 8 330
imp 18 159
imp 332 5
imp 331 333
imp 334 5
+ 56 34
= 55 336
imp 337 5
all 338
imp 339 5
imp 340 97
all 341
all 342
+ 103 34
s 344
* 345 37
s 346
= 102 347
imp 348 5
all 349
imp 350 5
* 1 347
+ 352 10
= 44 353
imp 354 5
all 355
imp 356 5
imp 357 5
imp 351 358
imp 359 5
imp 360 5
imp 343 361
imp 362 5
imp 363 5
imp 53 364
imp 365 5
imp 366 5
all 367
imp 368 5
imp 369 5
all 370
imp 371 5
+ 134 34
+ 9 373
= 132 374
imp 375 5
all 376
imp 377 5
+ 141 34
+ 10 379
= 132 380
imp 378 381
+ 374 1
= 383 34
imp 384 5
all 385
imp 386 5
imp 387 150
imp 388 5
imp 382 389
imp 390 5
= 62 373
imp 392 5
all 393
imp 394 5
imp 395 159
+ 373 1
= 397 37
imp 398 5
all 399
imp 400 5
+ 336 25
= 402 10
+ 205 34
= 55 404
imp 405 5
all 406
imp 407 5
imp 408 97
all 409
all 410
+ 213 34
s 412
* 413 37
s 414
= 102 415
imp 416 5
all 417
imp 418 5
* 1 415
+ 420 10
= 44 421
imp 422 5
all 423
imp 424 5
imp 425 5
imp 419 426
imp 427 5
imp 428 5
imp 411 429
imp 430 5
imp 431 5
imp 53 432
imp 433 5
imp 434 5
all 435
imp 436 5
imp 437 5
all 438
imp 439 5
imp 440 285
imp 441 5
imp 442 5
imp 204 443
imp 444 5
imp 445 5
imp 403 446
imp 447 5
imp 448 5
all 449
imp 450 5
imp 451 5
all 452
imp 453 5
imp 454 5
all 455
imp 456 5
imp 457 5
all 458
imp 459 5
imp 401 460
imp 461 5
imp 396 462
imp 463 5
imp 464 5
imp 391 465
imp 466 5
imp 467 5
all 468
imp 469 5
= 44 279
imp 471 5
imp 470 472
imp 473 5
imp 474 5
imp 372 475
imp 476 5
imp 477 5
all 478
imp 479 5
imp 480 5
all 481
imp 482 5
* 10 44
= 484 1
imp 483 485
imp 335 486
imp 328 487
imp 33 488
imp 24 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496"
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
= 113 127
imp 231 89
all 232
imp 233 89
= 18 112
imp 234 235
= 5 0
imp 132 237
imp 238 89
imp 236 239
imp 240 89
= 25 112
imp 234 242
imp 132 191
imp 244 89
imp 243 245
imp 246 89
imp 247 104
imp 241 248
all 249
all 250
all 251
all 252
s 51
+ 254 1
* 51 5
s 256
= 255 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 51
= 17 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
= 169 0
imp 271 89
all 272
imp 273 89
* 168 112
s 275
= 7 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 5
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
* 168 5
s 290
+ 291 1
s 168
* 293 112
s 294
= 292 295
imp 296 89
all 297
imp 298 89
* 1 295
+ 300 290
= 127 301
imp 302 89
all 303
imp 304 89
imp 305 89
imp 299 306
imp 307 89
imp 289 308
imp 274 309
all 310
all 311
imp 270 89
imp 312 313
imp 314 89
imp 315 89
imp 270 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
+ 51 1
= 325 6
imp 326 89
all 327
imp 328 89
all 329
= 325 17
imp 331 89
all 332
imp 333 89
= 325 5
imp 335 89
all 336
imp 337 89
= 325 69
imp 339 89
all 340
imp 341 89
imp 338 342
imp 334 343
all 344
all 345
* 112 1
= 347 17
imp 348 89
all 349
imp 350 89
= 347 69
imp 352 89
all 353
imp 354 89
imp 351 355
all 356
all 357
all 358
imp 173 108
all 360
all 361
= 25 69
imp 363 89
all 364
imp 365 89
imp 338 366
all 367
all 368
= 8 112
imp 370 89
all 371
imp 372 89
= 59 17
imp 374 89
all 375
imp 376 89
imp 373 377
imp 338 378
all 379
imp 121 89
imp 380 381
imp 382 89
imp 383 89
imp 338 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
s 112
= 7 392
imp 393 89
all 394
imp 395 89
* 392 1
+ 397 5
= 398 17
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
all 406
imp 407 89
all 408
all 409
* 276 1
+ 411 5
= 412 127
imp 413 89
all 414
imp 415 89
imp 416 89
imp 280 417
imp 418 89
imp 419 289
all 420
all 421
all 422
all 423
imp 289 89
all 425
imp 426 89
all 427
all 428
all 429
imp 338 197
all 431
* 5 5
* 5 433
s 434
= 58 435
imp 436 89
all 437
imp 438 89
imp 338 439
all 440
* 112 17
* 442 59
* 148 70
= 443 444
all 445
all 446
all 447
all 448
= 325 127
imp 450 89
all 451
imp 452 89
= 8 127
imp 454 89
all 455
imp 456 89
v n5
= 59 458
imp 459 89
all 460
imp 461 89
imp 457 462
imp 338 463
all 464
imp 242 89
all 466
imp 467 89
= 7 17
imp 469 89
all 470
imp 471 89
* 168 458
s 473
* 474 5
* 392 458
s 476
* 477 1
s 478
= 475 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 472 486
imp 468 487
imp 465 488
imp 453 489
all 490
all 491
all 492
all 493
s 70
* 5 495
+ 496 1
* 17 497
s 498
s 69
* 500 495
= 499 501
all 502
all 503
all 504
= 59 112
imp 506 89
all 507
imp 508 89
imp 204 509
imp 338 510
all 511
= 7 112
imp 513 89
all 514
imp 515 89
* 6 127
s 517
* 518 1
* 392 127
s 520
* 521 17
s 522
= 519 523
imp 524 89
all 525
imp 526 89
imp 516 527
all 528
imp 529 89
all 530
imp 531 89
imp 512 532
imp 334 533
all 534
all 535
s 397
+ 442 5
* 537 538
+ 17 539
* 1 538
+ 541 17
* 542 392
+ 543 5
= 540 544
all 545
all 546
all 547
all 548
= 169 521
imp 550 89
all 551
imp 552 89
* 1 521
+ 554 17
= 458 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
* 521 1
= 563 5
imp 564 89
all 565
imp 566 89
+ 458 5
= 568 555
imp 569 89
all 570
imp 571 89
imp 572 89
imp 553 573
imp 574 89
imp 567 575
imp 562 576
all 577
all 578
all 579
all 580
all 581
= 325 112
imp 583 89
all 584
imp 585 89
= 59 127
imp 587 89
all 588
imp 589 89
imp 373 590
imp 338 591
all 592
= 5 555
imp 594 89
all 595
imp 596 89
imp 597 89
imp 553 598
imp 599 89
= 169 458
imp 601 89
all 602
imp 603 89
v n6
* 168 605
s 606
= 7 607
imp 608 89
all 609
imp 610 89
v n7
* 1 607
+ 613 5
= 612 614
imp 615 89
all 616
imp 617 89
imp 618 89
imp 611 619
imp 620 89
= 112 614
imp 622 89
all 623
imp 624 89
imp 625 89
imp 611 626
imp 627 89
imp 621 628
imp 604 629
all 630
all 631
imp 632 89
imp 600 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 373 638
imp 593 639
imp 586 640
all 641
all 642
all 643
all 644
imp 289 457
all 646
all 647
all 648
all 649
imp 200 472
all 651
all 652
s 127
+ 654 1
s 458
= 655 656
imp 657 89
all 658
imp 659 89
* 654 5
+ 661 112
= 662 458
* 654 1
+ 664 17
= 665 458
imp 666 204
imp 663 667
imp 660 668
all 669
all 670
all 671
all 672
all 673
all 674
= 169 392
imp 676 89
all 677
imp 678 89
+ 397 17
= 680 127
imp 681 89
all 682
imp 683 89
imp 684 89
imp 679 685
imp 686 89
= 398 127
imp 688 89
all 689
imp 690 89
imp 691 89
imp 396 692
imp 693 89
imp 694 104
imp 687 695
all 696
all 697
all 698
all 699
imp 289 419
all 701
all 702
all 703
all 704
= 7 521
imp 706 89
all 707
imp 708 89
+ 554 5
= 458 710
imp 711 89
all 712
imp 713 89
imp 714 89
imp 709 715
imp 716 89
imp 717 104
imp 562 718
all 719
all 720
all 721
all 722
all 723
= 128 5
imp 725 89
all 726
imp 727 89
* 168 127
s 729
= 7 730
imp 731 89
all 732
imp 733 89
* 1 730
+ 735 5
= 112 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 734 741
imp 742 89
imp 621 743
imp 604 744
all 745
all 746
imp 747 89
all 748
imp 749 89
imp 728 750
imp 380 751
imp 338 752
all 753
all 754
all 755
all 756
+ 392 1
s 661
= 758 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 112
= 17 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 169 605
imp 773 89
all 774
imp 775 89
* 168 612
s 777
= 7 778
imp 779 89
all 780
imp 781 89
v n8
* 1 778
+ 784 5
= 783 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 782 790
imp 791 89
imp 792 289
imp 776 793
all 794
all 795
imp 796 89
imp 772 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 802 89
all 803
imp 804 89
all 805
all 806
all 807
all 808
* 168 783
s 810
= 7 811
imp 812 89
all 813
imp 814 89
v n9
* 1 811
+ 817 5
= 816 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 815 823
imp 824 89
imp 825 621
imp 604 826
all 827
all 828
= 169 112
imp 830 89
all 831
imp 832 89
= 458 736
imp 834 89
all 835
imp 836 89
imp 837 89
imp 734 838
imp 839 89
imp 840 621
imp 833 841
imp 829 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
imp 776 309
all 851
all 852
imp 772 89
imp 853 854
imp 855 89
imp 856 89
imp 270 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 605
= 169 866
imp 867 89
all 868
imp 869 89
imp 870 309
all 871
all 872
* 654 112
s 874
+ 875 1
s 654
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 270 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
imp 865 89
all 908
imp 909 89
all 910
= 0 0
imp 186 912
+ 127 112
= 914 458
v n10
= 169 916
imp 917 89
all 918
imp 919 89
imp 920 309
all 921
all 922
+ 656 1
s 783
* 925 5
s 926
= 924 927
imp 928 89
all 929
imp 930 89
* 1 927
+ 932 458
= 17 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 931 938
imp 939 89
imp 940 89
imp 923 941
imp 942 89
imp 943 89
imp 270 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
= 169 816
imp 953 89
all 954
imp 955 89
imp 956 309
all 957
all 958
s 612
* 960 5
s 961
= 655 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 127
= 17 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 959 976
imp 977 89
imp 978 89
imp 270 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 783
imp 988 89
all 989
imp 990 89
imp 991 309
all 992
all 993
* 866 5
s 995
= 758 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 112
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 1009 89
imp 994 1010
imp 1011 89
imp 1012 89
imp 270 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
* 59 0
= 1022 17
imp 1023 89
imp 1021 1024
imp 1025 89
imp 1026 89
imp 987 1027
imp 1028 89
imp 1029 89
imp 952 1030
imp 1031 89
imp 1032 89
imp 915 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 204 1047
imp 1048 89
imp 913 1049
imp 1050 89
imp 186 1051
all 1052
all 1053
+ 458 112
= 1055 605
v n11
= 169 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 309
all 1062
all 1063
s 816
* 1065 5
s 1066
= 924 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 458
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
imp 1080 89
imp 1064 1081
imp 1082 89
imp 1083 89
imp 270 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 655 927
imp 1093 89
all 1094
imp 1095 89
+ 932 127
= 17 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 1104 89
imp 923 1105
imp 1106 89
imp 1107 89
imp 270 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
* 59 127
= 1117 17
+ 960 1
= 1119 605
imp 1120 89
all 1121
imp 1122 89
= 127 0
imp 1123 1124
+ 605 1
= 1126 612
imp 1127 89
all 1128
imp 1129 89
+ 816 112
= 1131 916
v n15
= 169 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 309
all 1138
all 1139
v n13
s 1141
* 1142 5
s 1143
= 924 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 458
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1140 1158
imp 1159 89
imp 1160 89
imp 270 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
v n14
= 169 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 309
all 1175
all 1176
v n12
s 1178
* 1179 5
s 1180
= 655 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 127
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
imp 1194 89
imp 1177 1195
imp 1196 89
imp 1197 89
imp 270 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
* 59 783
= 1207 17
imp 1208 89
imp 1021 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 89
imp 1169 1215
imp 1216 89
imp 1217 89
imp 1132 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1130 1232
imp 1233 89
imp 1125 1234
imp 1235 89
imp 1118 1236
imp 1021 1237
imp 1116 1238
imp 1092 1239
imp 1056 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
= 7 0
imp 1249 89
all 1250
imp 1251 89
= 51 0
imp 1252 1253
+ 0 112
= 1255 127
= 924 962
imp 1257 89
all 1258
imp 1259 89
+ 967 458
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 89
imp 959 1269
imp 1270 89
imp 1271 89
imp 270 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
= 655 257
imp 1281 89
all 1282
imp 1283 89
+ 262 127
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 312 1293
imp 1294 89
imp 1295 89
imp 270 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
* 59 51
= 1305 17
imp 1306 89
imp 1021 1307
imp 1308 89
imp 1309 89
imp 1304 1310
imp 1311 89
imp 1312 89
imp 1280 1313
imp 1314 89
imp 1315 89
imp 1256 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 97 1330
imp 1331 89
imp 1254 1332
imp 1333 89
all 1334
imp 186 89
imp 1336 204
all 1337
all 1338
= 758 257
imp 1340 89
all 1341
imp 1342 89
+ 262 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 312 1352
imp 1353 89
imp 1354 89
imp 270 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
= 1 51
imp 1363 1364
all 1365
= 758 879
imp 1367 89
all 1368
imp 1369 89
+ 884 112
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 1378 89
imp 873 1379
imp 1380 89
imp 1381 89
imp 270 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
= 169 612
imp 1391 89
all 1392
imp 1393 89
imp 1394 309
all 1395
all 1396
* 656 5
s 1398
= 758 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 112
= 17 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
imp 1397 1413
imp 1414 89
imp 1415 89
imp 270 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
* 168 1
= 5 1425
imp 1426 89
imp 1424 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1390 1432
all 1433
all 1434
= 655 1399
imp 1436 89
all 1437
imp 1438 89
+ 1404 127
= 17 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 89
imp 1397 1448
imp 1449 89
imp 1450 89
imp 270 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1424 104
imp 1459 1460
all 1461
all 1462
all 1463
imp 1021 1118
imp 1116 1465
imp 1092 1466
imp 1056 1467
imp 1236 1468
all 1469
all 1470
all 1471
all 1472
all 1473
all 1474
all 1475
+ 392 17
= 1477 127
= 924 127
imp 1479 89
all 1480
imp 1481 89
imp 1482 237
= 128 458
imp 1484 89
all 1485
imp 1486 89
+ 612 112
= 1488 783
= 169 1141
imp 1490 89
all 1491
imp 1492 89
imp 1493 309
all 1494
all 1495
s 1057
* 1497 5
s 1498
= 924 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 458
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 89
imp 1496 1513
imp 1514 89
imp 1515 89
imp 270 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
= 169 1178
imp 1525 89
all 1526
imp 1527 89
imp 1528 309
all 1529
all 1530
s 916
* 1532 5
s 1533
= 655 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 127
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
imp 1547 89
imp 1531 1548
imp 1549 89
imp 1550 89
imp 270 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
* 59 458
= 1560 17
imp 1561 89
imp 1021 1562
imp 1563 89
imp 1564 89
imp 1559 1565
imp 1566 89
imp 1567 89
imp 1524 1568
imp 1569 89
imp 1570 89
imp 1489 1571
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
imp 1487 1585
imp 1586 89
imp 1483 1587
imp 1588 89
= 924 654
imp 1590 89
all 1591
imp 1592 89
imp 1593 191
= 655 458
imp 1595 89
all 1596
imp 1597 89
+ 960 112
= 1599 783
= 169 1179
imp 1601 89
all 1602
imp 1603 89
imp 1604 309
all 1605
all 1606
s 1532
* 1608 5
s 1609
= 655 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 127
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
imp 1623 89
imp 1607 1624
imp 1625 89
imp 1626 89
imp 270 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1118 89
imp 1021 1636
imp 1637 89
imp 1638 89
imp 1635 1639
imp 1640 89
imp 1641 89
imp 1524 1642
imp 1643 89
imp 1644 89
imp 1600 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1598 1659
imp 1660 89
imp 1594 1661
imp 1662 89
s 656
+ 1664 1
= 1665 654
imp 1666 89
all 1667
imp 1668 89
imp 1669 216
= 1599 925
= 169 1142
imp 1672 89
all 1673
imp 1674 89
imp 1675 309
all 1676
all 1677
s 1497
* 1679 5
s 1680
= 924 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 458
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1678 1695
imp 1696 89
imp 1697 89
imp 270 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
+ 458 127
* 59 1707
= 1708 17
imp 1709 89
imp 1021 1710
imp 1711 89
imp 1712 89
imp 1635 1713
imp 1714 89
imp 1715 89
imp 1706 1716
imp 1717 89
imp 1718 89
imp 1671 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 660 1733
imp 1734 89
imp 1670 1735
imp 1736 89
imp 1663 1737
imp 1589 1738
imp 1478 1739
all 1740
all 1741
all 1742
all 1743
all 1744
imp 865 338
all 1746
all 1747
= 758 17
imp 1749 89
all 1750
imp 1751 89
imp 1752 191
imp 1116 1639
imp 1754 89
imp 1755 89
imp 1092 1756
imp 1757 89
imp 1758 89
imp 1056 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 468 1773
imp 1774 89
imp 1753 1775
imp 1776 89
imp 1777 191
imp 1752 1778
all 1779
all 1780
all 1781
= 655 112
imp 1783 89
all 1784
imp 1785 89
imp 1786 237
+ 605 112
= 1788 612
= 924 1534
imp 1790 89
all 1791
imp 1792 89
+ 1539 458
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 89
imp 1531 1802
imp 1803 89
imp 1804 89
imp 270 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
= 655 1067
imp 1814 89
all 1815
imp 1816 89
+ 1072 127
= 17 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1817 1823
imp 1824 89
imp 1825 89
imp 1064 1826
imp 1827 89
imp 1828 89
imp 270 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 1565
imp 1838 89
imp 1839 89
imp 1813 1840
imp 1841 89
imp 1842 89
imp 1789 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 234 1857
imp 1858 89
imp 1787 1859
imp 1860 89
imp 1786 191
imp 1837 1639
imp 1863 89
imp 1864 89
imp 1813 1865
imp 1866 89
imp 1867 89
imp 1789 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 234 1882
imp 1883 89
imp 1862 1884
imp 1885 89
imp 1886 104
imp 1861 1887
all 1888
all 1889
all 1890
all 1891
imp 180 1253
= 914 127
imp 987 1310
imp 1895 89
imp 1896 89
imp 1280 1897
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
imp 92 1914
imp 1915 89
imp 1893 1916
imp 1917 89
all 1918
= 655 392
imp 1920 89
all 1921
imp 1922 89
imp 1923 191
= 758 127
imp 1925 89
all 1926
imp 1927 89
+ 866 112
= 1929 612
= 169 1497
imp 1931 89
all 1932
imp 1933 89
imp 1934 309
all 1935
all 1936
s 1065
* 1938 5
s 1939
= 655 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 127
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
imp 1953 89
imp 1937 1954
imp 1955 89
imp 1956 89
imp 270 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 1639
imp 1966 89
imp 1967 89
imp 1813 1968
imp 1969 89
imp 1970 89
imp 1930 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1928 1985
imp 1986 89
imp 1924 1987
imp 1988 89
+ 877 1
= 1990 392
imp 1991 89
all 1992
imp 1993 89
imp 1994 216
= 758 654
imp 1996 89
all 1997
imp 1998 89
= 1929 960
= 924 1610
imp 2001 89
all 2002
imp 2003 89
+ 1615 458
= 17 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2004 2010
imp 2011 89
imp 2012 89
imp 1607 2013
imp 2014 89
imp 2015 89
imp 270 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1965 1713
imp 2025 89
imp 2026 89
imp 2024 2027
imp 2028 89
imp 2029 89
imp 2000 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1999 2044
imp 2045 89
imp 1995 2046
imp 2047 89
imp 1989 2048
imp 1861 2049
all 2050
all 2051
all 2052
all 2053
imp 1777 89
all 2055
imp 2056 89
all 2057
all 2058
imp 1123 191
imp 1206 1639
imp 2061 89
imp 2062 89
imp 1169 2063
imp 2064 89
imp 2065 89
imp 1132 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 1130 2080
imp 2081 89
imp 2060 2082
imp 2083 89
= 127 59
imp 2085 89
imp 2084 2086
imp 2087 89
imp 2088 89
imp 1116 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 655 996
imp 2098 89
all 2099
imp 2100 89
+ 1001 127
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
imp 2109 89
imp 994 2110
imp 2111 89
imp 2112 89
imp 270 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 1482 191
imp 1559 1639
imp 2123 89
imp 2124 89
imp 1524 2125
imp 2126 89
imp 2127 89
imp 1489 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 1487 2142
imp 2143 89
imp 2122 2144
imp 2145 89
= 17 59
imp 2146 2147
imp 2121 2148
imp 2097 2149
all 2150
all 2151
all 2152
all 2153
all 2154
imp 1994 191
imp 2024 1968
imp 2157 89
imp 2158 89
imp 2000 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 1999 2173
imp 2174 89
imp 2156 2175
imp 2176 89
* 392 5
* 1 168
= 2178 2179
imp 2177 2180
imp 1861 2181
all 2182
all 2183
all 2184
all 2185
= 17 0
imp 1482 2187
* 59 605
= 2189 17
imp 2190 89
imp 1021 2191
imp 2192 89
imp 2193 89
imp 1559 2194
imp 2195 89
imp 2196 89
imp 1524 2197
imp 2198 89
imp 2199 89
imp 1489 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 1487 2214
imp 2215 89
imp 2188 2216
imp 2217 89
imp 1593 237
imp 1635 1565
imp 2220 89
imp 2221 89
imp 1524 2222
imp 2223 89
imp 2224 89
imp 1600 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 1598 2239
imp 2240 89
imp 2219 2241
imp 2242 89
imp 1487 231
+ 458 1
= 2245 127
imp 2246 89
all 2247
imp 2248 89
imp 2249 191
imp 2250 89
imp 2244 2251
imp 2252 89
* 5 392
= 2254 70
imp 2253 2255
imp 2243 2256
imp 2218 2257
all 2258
all 2259
all 2260
all 2261
all 2262
+ 916 51
= 169 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 309
all 2269
all 2270
+ 783 51
s 2272
* 2273 5
s 2274
= 655 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 127
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
imp 2288 89
imp 2271 2289
imp 2290 89
imp 2291 89
imp 270 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
+ 605 51
= 1119 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 191
+ 2301 1
= 2307 612
imp 2308 89
all 2309
imp 2310 89
+ 816 51
+ 2312 112
= 2313 916
+ 1170 51
= 169 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 309
all 2320
all 2321
+ 1178 51
s 2323
* 2324 5
s 2325
= 655 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 127
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 2339 89
imp 2322 2340
imp 2341 89
imp 2342 89
imp 270 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 1639
imp 2352 89
imp 2353 89
imp 1169 2354
imp 2355 89
imp 2356 89
imp 2314 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2311 2371
imp 2372 89
imp 2306 2373
imp 2374 89
imp 2375 2086
imp 2376 89
imp 2377 89
imp 2300 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 135 127
imp 1487 2387
imp 2249 237
imp 2389 89
imp 2388 2390
imp 2391 89
imp 2147 89
imp 2084 2393
imp 2394 89
imp 2395 89
imp 1116 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 2147
imp 2392 2405
imp 2386 2406
all 2407
all 2408
all 2409
all 2410
all 2411
imp 468 201
imp 117 191
imp 2414 89
imp 2413 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
all 2420
all 2421
= 325 914
imp 2423 89
all 2424
imp 2425 89
+ 112 17
= 325 2427
imp 2426 2428
+ 914 1
= 2430 51
imp 2431 89
all 2432
imp 2433 89
imp 2434 191
imp 2435 89
imp 2429 2436
imp 2437 89
imp 516 237
= 1788 127
imp 1280 1840
imp 2441 89
imp 2442 89
imp 2440 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 121 2457
imp 2458 89
imp 2439 2459
imp 2460 89
imp 2461 89
imp 2438 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
all 2470
all 2471
= 325 1707
imp 2473 89
all 2474
imp 2475 89
imp 2476 2423
+ 1707 1
= 2478 51
imp 2479 89
all 2480
imp 2481 89
imp 2482 191
imp 2483 89
imp 2477 2484
imp 2485 89
= 7 127
imp 2487 89
all 2488
imp 2489 89
imp 2490 2187
= 1488 127
imp 1280 2197
imp 2493 89
imp 2494 89
imp 2492 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 728 2509
imp 2510 89
imp 2491 2511
imp 2512 89
imp 2513 89
imp 2486 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2438 2461
imp 2519 2520
all 2521
all 2522
all 2523
all 2524
imp 2490 237
imp 1280 1568
imp 2527 89
imp 2528 89
imp 2492 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 728 2543
imp 2544 89
imp 2526 2545
imp 2546 89
imp 2547 89
imp 2486 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 104
imp 2519 2554
all 2555
all 2556
all 2557
all 2558
+ 783 612
= 325 2560
imp 2561 89
all 2562
imp 2563 89
+ 612 605
= 325 2565
imp 2564 2566
+ 2560 1
= 2568 51
imp 2569 89
all 2570
imp 2571 89
imp 2572 191
imp 2573 89
imp 2567 2574
imp 2575 89
= 7 612
imp 2577 89
all 2578
imp 2579 89
imp 2580 237
+ 612 1
= 2582 5
imp 2583 89
all 2584
imp 2585 89
+ 916 112
= 2587 127
= 655 1144
imp 2589 89
all 2590
imp 2591 89
+ 1149 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2592 2598
imp 2599 89
imp 2600 89
imp 1140 2601
imp 2602 89
imp 2603 89
imp 270 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 1565
imp 2613 89
imp 2614 89
imp 1280 2615
imp 2616 89
imp 2617 89
imp 2588 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2586 2632
imp 2633 89
imp 2581 2634
imp 2635 89
imp 2636 89
imp 2576 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 2086
imp 2643 89
imp 2644 89
imp 1116 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
+ 605 458
= 325 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 2473
+ 2654 1
= 2660 51
imp 2661 89
all 2662
imp 2663 89
imp 2664 191
imp 2665 89
imp 2659 2666
imp 2667 89
= 7 458
imp 2669 89
all 2670
imp 2671 89
imp 2672 237
= 2245 5
imp 2674 89
all 2675
imp 2676 89
+ 783 112
= 2678 127
= 655 1499
imp 2680 89
all 2681
imp 2682 89
+ 1504 127
= 17 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 2691 89
imp 1496 2692
imp 2693 89
imp 2694 89
imp 270 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 1565
imp 2704 89
imp 2705 89
imp 1280 2706
imp 2707 89
imp 2708 89
imp 2679 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2677 2723
imp 2724 89
imp 2673 2725
imp 2726 89
imp 2727 89
imp 2668 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 2147
imp 2121 2734
imp 2653 2735
all 2736
all 2737
all 2738
all 2739
all 2740
imp 2566 89
all 2742
imp 2743 89
imp 2744 2655
+ 2565 1
= 2746 51
imp 2747 89
all 2748
imp 2749 89
imp 2750 191
imp 2751 89
imp 2745 2752
imp 2753 89
= 7 605
imp 2755 89
all 2756
imp 2757 89
imp 2758 237
= 1126 5
imp 2760 89
all 2761
imp 2762 89
= 1131 127
imp 1206 1565
imp 2765 89
imp 2766 89
imp 1280 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2763 2784
imp 2785 89
imp 2759 2786
imp 2787 89
imp 2788 89
imp 2754 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
= 112 59
imp 2795 89
imp 2794 2796
imp 2797 89
imp 2798 89
imp 987 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
= 758 458
imp 2808 89
all 2809
imp 2810 89
imp 2811 191
= 2245 112
imp 2813 89
all 2814
imp 2815 89
= 2678 605
imp 2703 1639
imp 2818 89
imp 2819 89
imp 1092 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2816 2837
imp 2838 89
imp 2812 2839
imp 2840 89
imp 2841 2796
imp 2842 89
imp 2843 89
imp 987 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2438 2852
imp 2807 2853
all 2854
all 2855
all 2856
all 2857
imp 201 2417
all 2859
all 2860
all 2861
= 169 2312
imp 2863 89
all 2864
imp 2865 89
imp 2866 309
all 2867
all 2868
+ 612 51
s 2870
* 2871 5
s 2872
= 655 2873
imp 2874 89
all 2875
imp 2876 89
* 1 2873
+ 2878 127
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 89
imp 2869 2887
imp 2888 89
imp 2889 89
imp 270 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
+ 612 2301
= 325 2899
imp 2900 89
all 2901
imp 2902 89
+ 458 51
+ 605 2904
= 325 2905
imp 2903 2906
+ 2899 1
= 2908 51
imp 2909 89
all 2910
imp 2911 89
imp 2912 191
imp 2913 89
imp 2907 2914
imp 2915 89
= 7 2301
imp 2917 89
all 2918
imp 2919 89
imp 2920 237
= 2307 5
imp 2922 89
all 2923
imp 2924 89
= 2313 127
imp 2351 1565
imp 2927 89
imp 2928 89
imp 1280 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2925 2946
imp 2947 89
imp 2921 2948
imp 2949 89
imp 2950 89
imp 2916 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 2796
imp 2957 89
imp 2958 89
imp 2898 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
+ 960 605
= 325 2968
imp 2969 89
all 2970
imp 2971 89
+ 866 458
= 325 2973
imp 2972 2974
+ 2968 1
= 2976 51
imp 2977 89
all 2978
imp 2979 89
imp 2980 191
imp 2981 89
imp 2975 2982
imp 2983 89
imp 2984 2789
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 2393
imp 2990 89
imp 2991 89
imp 987 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 5 347
imp 3000 3001
imp 2967 3002
all 3003
all 3004
all 3005
all 3006
* 458 112
= 3008 1
* 5 17
= 1 5
+ 656 816
= 325 3012
imp 3013 89
all 3014
imp 3015 89
+ 654 783
= 325 3017
imp 3016 3018
+ 3012 1
= 3020 51
imp 3021 89
all 3022
imp 3023 89
imp 3024 191
imp 3025 89
imp 3019 3026
imp 3027 89
= 7 816
imp 3029 89
all 3030
imp 3031 89
imp 3032 237
+ 816 1
= 3034 5
imp 3035 89
all 3036
imp 3037 89
+ 1178 112
= 3039 127
v n17
= 169 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 309
all 3046
all 3047
s 1133
* 3049 5
s 3050
= 655 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 127
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3048 3065
imp 3066 89
imp 3067 89
imp 270 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 1565
imp 3077 89
imp 3078 89
imp 1280 3079
imp 3080 89
imp 3081 89
imp 3040 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3038 3096
imp 3097 89
imp 3033 3098
imp 3099 89
imp 3100 89
imp 3028 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 2086
imp 3107 89
imp 3108 89
imp 1559 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
= 169 2323
imp 3118 89
all 3119
imp 3120 89
imp 3121 309
all 3122
all 3123
s 2264
* 3125 5
s 3126
= 655 3127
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
imp 270 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
+ 458 2312
= 325 3153
imp 3154 89
all 3155
imp 3156 89
+ 127 2272
= 325 3158
imp 3157 3159
+ 3153 1
= 3161 51
imp 3162 89
all 3163
imp 3164 89
imp 3165 191
imp 3166 89
imp 3160 3167
imp 3168 89
= 7 2312
imp 3170 89
all 3171
imp 3172 89
imp 3173 237
+ 2312 1
= 3175 5
imp 3176 89
all 3177
imp 3178 89
+ 2323 112
= 3180 127
+ 3041 51
= 169 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 309
all 3187
all 3188
+ 1133 51
s 3190
* 3191 5
s 3192
= 655 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 127
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3189 3207
imp 3208 89
imp 3209 89
imp 270 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 1565
imp 3219 89
imp 3220 89
imp 1280 3221
imp 3222 89
imp 3223 89
imp 3181 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3179 3238
imp 3239 89
imp 3174 3240
imp 3241 89
imp 3242 89
imp 3169 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 2393
imp 3249 89
imp 3250 89
imp 3152 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
+ 1141 51
= 169 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 309
all 3265
all 3266
+ 1057 51
s 3268
* 3269 5
s 3270
= 655 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 127
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
imp 3284 89
imp 3267 3285
imp 3286 89
imp 3287 89
imp 270 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
+ 605 2264
= 325 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 3154
+ 3297 1
= 3303 51
imp 3304 89
all 3305
imp 3306 89
imp 3307 191
imp 3308 89
imp 3302 3309
imp 3310 89
= 7 2264
imp 3312 89
all 3313
imp 3314 89
imp 3315 237
+ 2264 1
= 3317 5
imp 3318 89
all 3319
imp 3320 89
+ 3260 112
= 3322 127
v n18
+ 3324 51
= 169 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 309
all 3330
all 3331
v n16
+ 3333 51
s 3334
* 3335 5
s 3336
= 655 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 127
= 17 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
imp 3350 89
imp 3332 3351
imp 3352 89
imp 3353 89
imp 270 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 1565
imp 3363 89
imp 3364 89
imp 1280 3365
imp 3366 89
imp 3367 89
imp 3323 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3321 3382
imp 3383 89
imp 3316 3384
imp 3385 89
imp 3386 89
imp 3311 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 2796
imp 3393 89
imp 3394 89
imp 3296 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
+ 866 916
= 325 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 3013
+ 3404 1
= 3410 51
imp 3411 89
all 3412
imp 3413 89
imp 3414 191
imp 3415 89
imp 3409 3416
imp 3417 89
= 7 916
imp 3419 89
all 3420
imp 3421 89
imp 3422 237
+ 916 1
= 3424 5
imp 3425 89
all 3426
imp 3427 89
+ 1141 112
= 3429 127
= 169 3324
imp 3431 89
all 3432
imp 3433 89
imp 3434 309
all 3435
all 3436
s 3333
* 3438 5
s 3439
= 655 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 127
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
imp 3437 3454
imp 3455 89
imp 3456 89
imp 270 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 1565
imp 3466 89
imp 3467 89
imp 1280 3468
imp 3469 89
imp 3470 89
imp 3430 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3428 3485
imp 3486 89
imp 3423 3487
imp 3488 89
imp 3489 89
imp 3418 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 2393
imp 3496 89
imp 3497 89
imp 2703 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
= 5 70
imp 3506 3507
imp 3403 3508
+ 612 3268
= 325 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 3298
+ 3510 1
= 3516 51
imp 3517 89
all 3518
imp 3519 89
imp 3520 191
imp 3521 89
imp 3515 3522
imp 3523 89
= 7 3268
imp 3525 89
all 3526
imp 3527 89
imp 3528 237
+ 3268 1
= 3530 5
imp 3531 89
all 3532
imp 3533 89
+ 2315 112
= 3535 127
v n19
+ 3537 51
= 169 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 309
all 3543
all 3544
s 3182
* 3546 5
s 3547
= 655 3548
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
imp 270 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 1565
imp 3574 89
imp 3575 89
imp 1280 3576
imp 3577 89
imp 3578 89
imp 3536 3579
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
imp 3534 3593
imp 3594 89
imp 3529 3595
imp 3596 89
imp 3597 89
imp 3524 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 2796
imp 3604 89
imp 3605 89
imp 2351 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
+ 960 1057
= 325 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 3405
+ 3615 1
= 3621 51
imp 3622 89
all 3623
imp 3624 89
imp 3625 191
imp 3626 89
imp 3620 3627
imp 3628 89
= 7 1057
imp 3630 89
all 3631
imp 3632 89
imp 3633 237
+ 1057 1
= 3635 5
imp 3636 89
all 3637
imp 3638 89
+ 1170 112
= 3640 127
= 169 3537
imp 3642 89
all 3643
imp 3644 89
imp 3645 309
all 3646
all 3647
s 3041
* 3649 5
s 3650
= 655 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 127
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 89
imp 3648 3665
imp 3666 89
imp 3667 89
imp 270 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 1565
imp 3677 89
imp 3678 89
imp 1280 3679
imp 3680 89
imp 3681 89
imp 3641 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3639 3696
imp 3697 89
imp 3634 3698
imp 3699 89
imp 3700 89
imp 3629 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 2393
imp 3707 89
imp 3708 89
imp 1206 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 3001
imp 3614 3718
all 3719
+ 783 2301
= 325 3721
imp 3722 89
all 3723
imp 3724 89
+ 612 2904
= 325 3726
imp 3725 3727
+ 3721 1
= 3729 51
imp 3730 89
all 3731
imp 3732 89
imp 3733 191
imp 3734 89
imp 3728 3735
imp 3736 89
imp 3737 2951
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 2796
imp 3743 89
imp 3744 89
imp 2898 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
+ 925 605
= 325 3754
imp 3755 89
all 3756
imp 3757 89
+ 960 458
= 325 3759
imp 3758 3760
+ 3754 1
= 3762 51
imp 3763 89
all 3764
imp 3765 89
imp 3766 191
imp 3767 89
imp 3761 3768
imp 3769 89
imp 3770 2789
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 2393
imp 3776 89
imp 3777 89
imp 987 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
* 127 1
= 5 3787
imp 3786 3788
imp 3753 3789
all 3790
all 3791
hyp
spec 3006 5 3793
spec 3792 458 3794
spec 3720 1 3795
spec 3509 17 3796
mp 3259 3797 3793
+ 127 916
= 325 3799
imp 3800 89
all 3801
imp 3802 89
+ 112 816
= 325 3804
imp 3803 3805
+ 3799 1
= 3807 51
imp 3808 89
all 3809
imp 3810 89
imp 3811 191
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 3490
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
= 458 59
imp 3821 89
imp 3820 3822
imp 3823 89
imp 3824 89
imp 2703 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
+ 112 51
+ 1 51
= 3835 168
= 1 127
= 568 605
imp 1130 3838
= 2582 605
imp 3840 89
all 3841
imp 3842 89
imp 3843 237
imp 3844 89
imp 3839 3845
imp 3846 89
imp 1130 1056
= 112 0
imp 3843 3849
imp 3850 89
imp 3848 3851
imp 3852 89
= 2582 783
imp 3854 89
all 3855
imp 3856 89
+ 605 127
= 3858 612
imp 3857 3859
+ 783 1
= 3861 612
imp 3862 89
all 3863
imp 3864 89
imp 3865 1124
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3857 1127
imp 3865 191
imp 3871 89
imp 3870 3872
imp 3873 89
= 127 1
imp 3874 3875
imp 3869 3876
= 3861 816
imp 3878 89
all 3879
imp 3880 89
+ 612 5
= 3882 783
imp 3881 3883
= 3034 783
imp 3885 89
all 3886
imp 3887 89
imp 3888 237
imp 3889 89
imp 3884 3890
imp 3891 89
imp 3881 3854
imp 3888 191
imp 3894 89
imp 3893 3895
imp 3896 89
imp 3897 104
imp 3892 3898
all 3899
= 113 916
imp 3901 89
all 3902
imp 3903 89
= 18 816
imp 3904 3905
= 3424 112
imp 3907 89
all 3908
imp 3909 89
imp 3910 237
imp 3911 89
imp 3906 3912
imp 3913 89
= 25 816
imp 3904 3915
imp 3910 191
imp 3917 89
imp 3916 3918
imp 3919 89
imp 3920 104
imp 3914 3921
all 3922
all 3923
spec 252 605 3793
spec 3924 458 3925
spec 3900 112 3926
spec 3877 5 3927
mp 3853 3928 3793
mp 3847 3929 3793
refl 112
law 3931
subst 3837 112 5 3930 3932
+ 17 51
= 3934 1
+ 51 5
= 1 168
= 168 1
+ 5 51
= 25 42
spec 15 5 3793
spec 3940 51 3941
= 1 3934
+ 5 0
s 3944
+ 17 0
s 3946
= 3947 193
add0 5
law 3949
refl 3945
law 3951
subst 3948 3944 5 3950 3952
addS 5 0
law 3954
subst 3935 3945 6 3953 3955
refl 3939
law 3957
subst 3943 3939 6 3956 3958
subst 3938 3939 3936 3942 3959
refl 6
law 3961
subst 3937 6 3936 3960 3962
subst 3935 3936 6 3963 3942
subst 3836 5 112 3933 3964
subst 3833 3834 6 3965 3793
mp 3117 3798 3966
refl 1
law 3968
subst 3011 1 3010 3967 3969
* 1 112
* 17 112
= 3971 3972
= 1 458
= 1707 605
imp 1130 3975
imp 3843 1124
imp 3977 89
imp 3976 3978
imp 3979 89
= 2654 612
imp 3857 3981
= 458 0
imp 3865 3983
imp 3984 89
imp 3982 3985
imp 3986 89
= 458 1
imp 3874 3988
imp 3987 3989
spec 3900 127 3926
spec 3990 5 3991
mp 3980 3992 3793
mp 3847 3993 3793
refl 127
law 3995
subst 3974 127 5 3994 3996
refl 3010
law 3998
subst 3973 5 127 3997 3999
subst 3009 3010 1 3970 4000
intro 4001
intro 4002
intro 4003
intro 4004
intro 4005
gen 4006
gen 4007
gen 4008
gen 4009
gen 4010
gen 4011
gen 4012
intro 4013
s 2654
+ 4015 1
= 4016 458
imp 4017 89
all 4018
imp 4019 89
imp 4020 191
= 2245 2654
imp 4022 89
all 4023
imp 4024 89
+ 816 783
= 2678 4026
+ 1170 1141
= 169 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 309
all 4033
all 4034
+ 1178 1057
s 4036
* 4037 5
s 4038
= 924 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 458
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 89
imp 4035 4053
imp 4054 89
imp 4055 89
imp 270 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 2820
imp 4065 89
imp 4066 89
imp 4027 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4025 4081
imp 4082 89
imp 4021 4083
imp 4084 89
imp 4085 2393
imp 4086 89
imp 4087 89
imp 987 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
= 113 914
imp 4097 89
all 4098
imp 4099 89
+ 17 112
= 4101 2427
imp 4100 4102
= 2430 112
imp 4104 89
all 4105
imp 4106 89
imp 4107 3849
imp 4108 89
imp 4103 4109
imp 4110 89
= 4016 2904
imp 4112 89
all 4113
imp 4114 89
imp 4115 191
+ 2904 1
= 4117 2654
imp 4118 89
all 4119
imp 4120 89
+ 2272 112
= 4122 4026
imp 3296 1639
imp 4124 89
imp 4125 89
imp 4064 4126
imp 4127 89
imp 4128 89
imp 4123 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4121 4143
imp 4144 89
imp 4116 4145
imp 4146 89
imp 4147 2796
imp 4148 89
imp 4149 89
imp 2898 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
s 2565
+ 4159 1
= 4160 2301
imp 4161 89
all 4162
imp 4163 89
imp 4164 191
= 2307 2565
imp 4166 89
all 4167
imp 4168 89
+ 916 816
= 2313 4170
+ 1133 1170
= 169 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 309
all 4177
all 4178
+ 1141 1178
s 4180
* 4181 5
s 4182
= 924 4183
imp 4184 89
all 4185
imp 4186 89
* 1 4183
+ 4188 458
= 17 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4187 4194
imp 4195 89
imp 4196 89
imp 4179 4197
imp 4198 89
imp 4199 89
imp 270 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 2354
imp 4209 89
imp 4210 89
imp 4171 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4169 4225
imp 4226 89
imp 4165 4227
imp 4228 89
imp 4229 2086
imp 4230 89
imp 4231 89
imp 2300 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
= 128 1707
imp 4241 89
all 4242
imp 4243 89
+ 112 127
= 4245 914
imp 4244 4246
= 2478 127
imp 4248 89
all 4249
imp 4250 89
imp 4251 1124
imp 4252 89
imp 4247 4253
imp 4254 89
= 4160 605
imp 4256 89
all 4257
imp 4258 89
imp 4259 191
= 1126 2565
imp 4261 89
all 4262
imp 4263 89
= 1131 4170
imp 4208 2063
imp 4266 89
imp 4267 89
imp 4265 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4264 4282
imp 4283 89
imp 4260 4284
imp 4285 89
imp 4286 2393
imp 4287 89
imp 4288 89
imp 1116 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
= 17 3787
imp 4297 4298
imp 4255 4299
imp 4240 4300
= 169 3268
imp 4302 89
all 4303
imp 4304 89
imp 4305 309
all 4306
all 4307
s 2312
* 4309 5
s 4310
= 655 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 127
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4308 4325
imp 4326 89
imp 4327 89
imp 270 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
s 2560
+ 4337 1
= 4338 2870
imp 4339 89
all 4340
imp 4341 89
imp 4342 191
+ 2870 1
= 4344 2560
imp 4345 89
all 4346
imp 4347 89
+ 2264 112
+ 1057 916
= 4349 4350
+ 3333 1133
= 169 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 309
all 4357
all 4358
s 4028
* 4360 5
s 4361
= 924 4362
imp 4363 89
all 4364
imp 4365 89
* 1 4362
+ 4367 458
= 17 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4366 4373
imp 4374 89
imp 4375 89
imp 4359 4376
imp 4377 89
imp 4378 89
imp 270 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
= 169 3190
imp 4388 89
all 4389
imp 4390 89
imp 4391 309
all 4392
all 4393
s 3260
* 4395 5
s 4396
= 655 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 127
= 17 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
imp 4410 89
imp 4394 4411
imp 4412 89
imp 4413 89
imp 270 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 1639
imp 4423 89
imp 4424 89
imp 4387 4425
imp 4426 89
imp 4427 89
imp 4351 4428
imp 4429 89
imp 4430 89
all 4431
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
imp 4348 4442
imp 4443 89
imp 4343 4444
imp 4445 89
imp 4446 3822
imp 4447 89
imp 4448 89
imp 4336 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
+ 127 5
= 4458 1707
imp 4025 4459
= 2660 458
imp 4461 89
all 4462
imp 4463 89
imp 4464 237
imp 4465 89
imp 4460 4466
imp 4467 89
= 4338 612
imp 4469 89
all 4470
imp 4471 89
imp 4472 191
= 2582 2560
imp 4474 89
all 4475
imp 4476 89
= 2587 4350
imp 2612 1639
imp 4479 89
imp 4480 89
imp 4387 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4477 4498
imp 4499 89
imp 4473 4500
imp 4501 89
imp 4502 2393
imp 4503 89
imp 4504 89
imp 1837 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 2795
imp 4468 4514
imp 4457 4515
all 4516
s 4026
+ 4518 1
= 4519 2272
imp 4520 89
all 4521
imp 4522 89
imp 4523 191
+ 2272 1
= 4525 4026
imp 4526 89
all 4527
imp 4528 89
+ 3268 112
= 4530 4036
+ 3041 3333
= 169 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 309
all 4537
all 4538
s 4172
* 4540 5
s 4541
= 924 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 458
= 17 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 4555 89
imp 4539 4556
imp 4557 89
imp 4558 89
imp 270 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
= 169 3334
imp 4568 89
all 4569
imp 4570 89
imp 4571 309
all 4572
all 4573
s 2315
* 4575 5
s 4576
= 655 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 127
= 17 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
imp 4590 89
imp 4574 4591
imp 4592 89
imp 4593 89
imp 270 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 1639
imp 4603 89
imp 4604 89
imp 4567 4605
imp 4606 89
imp 4607 89
imp 4531 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4529 4622
imp 4623 89
imp 4524 4624
imp 4625 89
imp 4626 2086
imp 4627 89
imp 4628 89
imp 3152 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
= 568 2654
imp 4264 4638
= 2746 605
imp 4640 89
all 4641
imp 4642 89
imp 4643 237
imp 4644 89
imp 4639 4645
imp 4646 89
= 4519 783
imp 4648 89
all 4649
imp 4650 89
imp 4651 191
= 3861 4026
imp 4653 89
all 4654
imp 4655 89
+ 1057 112
= 4657 4036
= 169 3333
imp 4659 89
all 4660
imp 4661 89
imp 4662 309
all 4663
all 4664
s 1170
* 4666 5
s 4667
= 655 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 127
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
imp 4681 89
imp 4665 4682
imp 4683 89
imp 4684 89
imp 270 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 1639
imp 4694 89
imp 4695 89
imp 4567 4696
imp 4697 89
imp 4698 89
imp 4658 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4656 4713
imp 4714 89
imp 4652 4715
imp 4716 89
imp 4717 2393
imp 4718 89
imp 4719 89
imp 1559 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 2147
imp 4647 4729
imp 4637 4730
all 4731
all 4732
s 4170
+ 4734 1
= 4735 2301
imp 4736 89
all 4737
imp 4738 89
imp 4739 191
= 2307 4170
imp 4741 89
all 4742
imp 4743 89
= 2313 4180
+ 3324 3041
= 169 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 309
all 4751
all 4752
s 4352
* 4754 5
s 4755
= 924 4756
imp 4757 89
all 4758
imp 4759 89
* 1 4756
+ 4761 458
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4760 4767
imp 4768 89
imp 4769 89
imp 4753 4770
imp 4771 89
imp 4772 89
imp 270 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 2354
imp 4782 89
imp 4783 89
imp 4745 4784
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
imp 4744 4798
imp 4799 89
imp 4740 4800
imp 4801 89
imp 4802 2086
imp 4803 89
imp 4804 89
imp 2300 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
= 128 2560
imp 4814 89
all 4815
imp 4816 89
= 135 2565
imp 4817 4818
= 2568 127
imp 4820 89
all 4821
imp 4822 89
imp 4823 237
imp 4824 89
imp 4819 4825
imp 4826 89
= 4735 605
imp 4828 89
all 4829
imp 4830 89
imp 4831 191
= 1126 4170
imp 4833 89
all 4834
imp 4835 89
= 1131 4180
imp 4781 2063
imp 4838 89
imp 4839 89
imp 4837 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4836 4854
imp 4855 89
imp 4832 4856
imp 4857 89
imp 4858 2393
imp 4859 89
imp 4860 89
imp 1116 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 2147
imp 4827 4870
imp 4813 4871
all 4872
all 4873
all 4874
spec 2411 2427 3793
spec 4875 17 4876
spec 4733 5 4877
spec 4517 112 4878
spec 4301 1 4879
+ 127 3834
= 325 4881
imp 4882 89
all 4883
imp 4884 89
+ 51 2427
+ 112 3934
= 4886 4887
imp 4885 4888
+ 4881 1
= 4890 51
imp 4891 89
all 4892
imp 4893 89
= 2427 0
imp 4894 4895
imp 4896 89
imp 4889 4897
imp 4898 89
+ 783 2870
= 325 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 2900
+ 4900 1
= 4906 51
imp 4907 89
all 4908
imp 4909 89
imp 4910 191
imp 4911 89
imp 4905 4912
imp 4913 89
= 7 2870
imp 4915 89
all 4916
imp 4917 89
imp 4918 237
= 4344 5
imp 4920 89
all 4921
imp 4922 89
= 4349 127
imp 4422 1565
imp 4925 89
imp 4926 89
imp 1280 4927
imp 4928 89
imp 4929 89
imp 4924 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4923 4944
imp 4945 89
imp 4919 4946
imp 4947 89
imp 4948 89
imp 4914 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 2086
imp 4955 89
imp 4956 89
imp 2300 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
+ 127 51
+ 458 4966
= 325 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 4882
+ 4967 1
= 4973 51
imp 4974 89
all 4975
imp 4976 89
imp 4977 191
imp 4978 89
imp 4972 4979
imp 4980 89
= 758 2301
imp 4982 89
all 4983
imp 4984 89
imp 4985 191
= 2307 112
imp 4987 89
all 4988
imp 4989 89
= 2313 605
imp 1092 2354
imp 4992 89
imp 4993 89
imp 4991 4994
imp 4995 89
imp 4996 89
all 4997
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
imp 4990 5008
imp 5009 89
imp 4986 5010
imp 5011 89
imp 5012 2086
imp 5013 89
imp 5014 89
imp 2300 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 4981 5023
imp 4965 5024
+ 816 2272
= 325 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 4901
+ 5026 1
= 5032 51
imp 5033 89
all 5034
imp 5035 89
imp 5036 191
imp 5037 89
imp 5031 5038
imp 5039 89
= 7 2272
imp 5041 89
all 5042
imp 5043 89
imp 5044 237
= 4525 5
imp 5046 89
all 5047
imp 5048 89
= 4530 127
imp 4602 1565
imp 5051 89
imp 5052 89
imp 1280 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5049 5070
imp 5071 89
imp 5045 5072
imp 5073 89
imp 5074 89
imp 5040 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 2796
imp 5081 89
imp 5082 89
imp 4336 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 2906 89
all 5092
imp 5093 89
imp 5094 4968
+ 2905 1
= 5096 51
imp 5097 89
all 5098
imp 5099 89
imp 5100 191
imp 5101 89
imp 5095 5102
imp 5103 89
= 758 2870
imp 5105 89
all 5106
imp 5107 89
imp 5108 191
= 4344 112
imp 5110 89
all 5111
imp 5112 89
= 4349 605
imp 1092 4425
imp 5115 89
imp 5116 89
imp 5114 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5113 5131
imp 5132 89
imp 5109 5133
imp 5134 89
imp 5135 2796
imp 5136 89
imp 5137 89
imp 4336 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5104 5146
imp 5091 5147
all 5148
+ 916 605
= 325 5150
imp 5151 89
all 5152
imp 5153 89
+ 816 458
= 325 5155
imp 5154 5156
+ 5150 1
= 5158 51
imp 5159 89
all 5160
imp 5161 89
imp 5162 191
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 2789
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 2796
imp 5172 89
imp 5173 89
imp 987 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
= 325 1488
imp 5183 89
all 5184
imp 5185 89
+ 605 17
= 325 5187
imp 5186 5188
+ 1488 1
= 5190 51
imp 5191 89
all 5192
imp 5193 89
imp 5194 191
imp 5195 89
imp 5189 5196
imp 5197 89
imp 5198 2852
imp 5182 5199
all 5200
all 5201
spec 2857 112 3793
spec 5202 3934 5203
spec 5149 5 5204
spec 5025 2427 5205
mp 2967 5206 3793
imp 4882 4981
= 8 4967
= 25 2905
imp 5210 89
all 5211
imp 5212 89
imp 5213 5209
= 5096 17
imp 5215 89
all 5216
imp 5217 89
imp 5218 191
imp 5219 89
imp 5214 5220
imp 5221 89
imp 5209 5222
all 5223
spec 2861 4887 3793
spec 5224 51 5225
spec 5208 2427 5226
+ 51 914
= 5228 1
+ 51 4101
= 1 4881
= 4881 1
+ 51 17
+ 112 5233
+ 51 112
+ 127 5235
= 5236 1
= 5228 325
+ 1 127
= 128 5239
spec 15 112 3793
spec 5240 17 5241
refl 4886
law 5243
subst 5238 2427 4101 5242 5244
+ 127 325
+ 51 128
= 5246 5247
+ 458 8
+ 5 2245
= 5249 5250
all 5251
spec 34 112 3793
spec 5252 51 5253
spec 5248 17 5254
subst 5237 4886 5230 5245 5255
= 4881 128
+ 1 112
= 113 5258
spec 15 17 3793
spec 5259 51 5260
refl 4887
law 5262
subst 5257 3934 5233 5261 5263
subst 5232 5234 5230 5256 5264
subst 5231 4887 5230 5265 5263
subst 5229 5230 4887 5266 5245
mp 4888 5227 5267
mp 4899 5207 5268
mp 4158 4880 5269
imp 4244 4097
imp 4251 191
imp 5272 89
imp 5271 5273
imp 5274 89
imp 4097 5275
= 8 1707
= 25 2654
imp 5278 89
all 5279
imp 5280 89
imp 5281 5277
= 2660 17
imp 5283 89
all 5284
imp 5285 89
imp 5286 191
imp 5287 89
imp 5282 5288
imp 5289 89
imp 5277 5290
all 5291
spec 2861 2427 3793
spec 5292 17 5293
spec 5276 112 5294
= 1 914
refl 2427
law 5297
subst 5296 2427 4101 5242 5298
mp 4102 5295 5299
mp 4111 5270 5300
+ 654 112
= 325 5302
imp 5303 89
all 5304
imp 5305 89
= 4886 1477
imp 5306 5307
+ 5302 1
= 5309 51
imp 5310 89
all 5311
imp 5312 89
imp 5313 4895
imp 5314 89
imp 5308 5315
imp 5316 89
+ 925 612
= 325 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 2969
+ 5318 1
= 5324 51
imp 5325 89
all 5326
imp 5327 89
imp 5328 191
imp 5329 89
imp 5323 5330
imp 5331 89
imp 5332 2637
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 2796
imp 5338 89
imp 5339 89
imp 1116 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
+ 656 127
= 325 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 5303
+ 5349 1
= 5355 51
imp 5356 89
all 5357
imp 5358 89
imp 5359 191
imp 5360 89
imp 5354 5361
imp 5362 89
= 758 605
imp 5364 89
all 5365
imp 5366 89
imp 5367 191
= 1126 112
imp 5369 89
all 5370
imp 5371 89
= 1131 605
imp 1092 2063
imp 5374 89
imp 5375 89
imp 5373 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5372 5390
imp 5391 89
imp 5368 5392
imp 5393 89
imp 5394 2796
imp 5395 89
imp 5396 89
imp 1116 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5363 5405
imp 5348 5406
+ 1065 783
= 325 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 5319
+ 5408 1
= 5414 51
imp 5415 89
all 5416
imp 5417 89
imp 5418 191
imp 5419 89
imp 5413 5420
imp 5421 89
= 7 783
imp 5423 89
all 5424
imp 5425 89
imp 5426 237
= 3861 5
imp 5428 89
all 5429
imp 5430 89
= 4657 127
imp 4693 1565
imp 5433 89
imp 5434 89
imp 1280 5435
imp 5436 89
imp 5437 89
imp 5432 5438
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
imp 5431 5452
imp 5453 89
imp 5427 5454
imp 5455 89
imp 5456 89
imp 5422 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 2796
imp 5463 89
imp 5464 89
imp 1837 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 2974 89
all 5474
imp 5475 89
imp 5476 5350
+ 2973 1
= 5478 51
imp 5479 89
all 5480
imp 5481 89
imp 5482 191
imp 5483 89
imp 5477 5484
imp 5485 89
= 758 612
imp 5487 89
all 5488
imp 5489 89
imp 5490 191
= 2582 112
imp 5492 89
all 5493
imp 5494 89
= 2587 605
imp 1092 4481
imp 5497 89
imp 5498 89
imp 5496 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5495 5513
imp 5514 89
imp 5491 5515
imp 5516 89
imp 5517 2796
imp 5518 89
imp 5519 89
imp 1837 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5486 5528
imp 5473 5529
all 5530
+ 1532 605
= 325 5532
imp 5533 89
all 5534
imp 5535 89
+ 1065 458
= 325 5537
imp 5536 5538
+ 5532 1
= 5540 51
imp 5541 89
all 5542
imp 5543 89
imp 5544 191
imp 5545 89
imp 5539 5546
imp 5547 89
imp 5548 2789
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 2796
imp 5554 89
imp 5555 89
imp 987 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
= 325 1599
imp 5565 89
all 5566
imp 5567 89
+ 866 17
= 325 5569
imp 5568 5570
+ 1599 1
= 5572 51
imp 5573 89
all 5574
imp 5575 89
imp 5576 191
imp 5577 89
imp 5571 5578
imp 5579 89
imp 5580 2852
imp 5564 5581
all 5582
all 5583
spec 2857 392 3793
spec 5584 17 5585
spec 5531 1 5586
spec 5407 2427 5587
mp 3000 5588 3793
imp 5303 5363
= 8 5349
= 25 2973
imp 5592 89
all 5593
imp 5594 89
imp 5595 5591
= 5478 17
imp 5597 89
all 5598
imp 5599 89
imp 5600 191
imp 5601 89
imp 5596 5602
imp 5603 89
imp 5591 5604
all 5605
spec 2861 1477 3793
spec 5606 51 5607
spec 5590 2427 5608
= 1 5302
= 5302 1
+ 5235 17
+ 51 127
+ 5613 112
= 5614 1
+ 5613 1
= 5616 5247
+ 3936 1
+ 51 8
= 5618 5619
all 5620
spec 23 51 3793
spec 5621 112 5622
spec 5617 17 5623
subst 5615 4886 5230 5245 5624
= 5302 5258
= 654 1
spec 5240 51 5241
= 1 4966
= 4966 1
+ 112 0
s 5631
+ 127 0
s 5633
= 5634 193
add0 112
law 5636
refl 5632
law 5638
subst 5635 5631 112 5637 5639
addS 112 0
law 5641
subst 5630 5632 392 5640 5642
refl 3834
law 5644
subst 5629 3834 392 5643 5645
subst 5627 3834 5235 5628 5646
refl 1477
law 5648
subst 5626 392 5235 5647 5649
subst 5611 5612 5230 5625 5650
subst 5610 1477 5230 5651 5649
subst 5229 5230 1477 5652 5245
mp 5307 5609 5653
mp 5317 5589 5654
mp 4096 5301 5655
intro 5656
intro 5657
gen 5658
gen 5659
gen 5660
gen 5661
mp 3007 4014 5662
intro 5663
imp 247 89
all 5665
= 25 458
imp 5667 89
all 5668
imp 5669 89
imp 5670 454
= 2245 17
imp 5672 89
all 5673
imp 5674 89
imp 5675 191
imp 5676 89
imp 5671 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
spec 2421 17 3793
spec 5682 5 5683
= 25 18
= 13 42
= 5 17
imp 5686 5687
spec 46 1 3793
spec 45 5 5689
spec 5688 17 5690
= 135 1
= 1 2427
refl 18
law 5694
subst 5693 18 112 3793 5695
mp 243 3793 3793
intro 5697
intro 5698
mp 246 3793 5699
intro 5700
dne 5701
spec 232 5 3793
mp 235 5703 3793
intro 5704
mp 234 5702 5705
subst 5692 112 18 5696 5706
mp 5685 5691 5707
subst 2253 1 5 5708 3793
mp 241 3793 5709
intro 5710
gen 5711
mp 5666 5684 5712
intro 5713
dne 5714
intro 5715
gen 5716
gen 5717
gen 5718
mp 2862 5664 5719
intro 5720
imp 1021 89
all 5722
spec 910 17 3793
= 655 605
imp 5725 89
all 5726
imp 5727 89
imp 5728 191
= 1126 127
imp 5730 89
all 5731
imp 5732 89
= 1131 612
imp 1813 2063
imp 5735 89
imp 5736 89
imp 5734 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5733 5751
imp 5752 89
imp 5729 5753
imp 5754 89
imp 5755 2086
imp 5756 89
imp 5757 89
imp 1116 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 2794 89
all 5767
= 325 2678
imp 5769 89
all 5770
imp 5771 89
+ 612 17
= 325 5773
imp 5772 5774
+ 2678 1
= 5776 51
imp 5777 89
all 5778
imp 5779 89
imp 5780 191
imp 5781 89
imp 5775 5782
imp 5783 89
imp 5784 2462
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
spec 2471 127 3793
spec 5792 112 5793
= 924 612
imp 5795 89
all 5796
imp 5797 89
imp 5798 191
= 2582 458
imp 5800 89
all 5801
imp 5802 89
= 2587 783
imp 1524 4481
imp 5805 89
imp 5806 89
imp 5804 5807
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
imp 5803 5821
imp 5822 89
imp 5799 5823
imp 5824 89
imp 5825 3822
imp 5826 89
imp 5827 89
imp 1837 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
= 127 70
imp 5837 89
imp 5755 5838
imp 5839 89
imp 5840 89
imp 952 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
spec 5834 5 3793
spec 5844 1 3793
mp 987 3793 3793
= 5233 1707
imp 2658 5850
imp 2664 2187
imp 5852 89
imp 5851 5853
imp 5854 89
imp 2580 2187
imp 2612 2194
imp 5857 89
imp 5858 89
imp 1280 5859
imp 5860 89
imp 5861 89
imp 2588 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 2586 5876
imp 5877 89
imp 5856 5878
imp 5879 89
imp 5880 89
imp 2576 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 2754 2788
imp 5886 5887
= 325 4026
imp 5889 89
all 5890
imp 5891 89
imp 5892 2561
+ 4026 1
= 5894 51
imp 5895 89
all 5896
imp 5897 89
imp 5898 191
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5426 2187
imp 4693 2194
imp 5904 89
imp 5905 89
imp 1280 5906
imp 5907 89
imp 5908 89
imp 5432 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5431 5923
imp 5924 89
imp 5903 5925
imp 5926 89
imp 5927 89
imp 5902 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 2576 2636
imp 5933 5934
all 5935
+ 916 127
= 325 5937
imp 5938 89
all 5939
imp 5940 89
= 325 1131
imp 5941 5942
+ 5937 1
= 5944 51
imp 5945 89
all 5946
imp 5947 89
imp 5948 191
imp 5949 89
imp 5943 5950
imp 5951 89
imp 5952 2514
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5942 89
all 5958
imp 5959 89
+ 783 17
= 325 5961
imp 5960 5962
+ 1131 1
= 5964 51
imp 5965 89
all 5966
imp 5967 89
imp 5968 191
imp 5969 89
imp 5963 5970
imp 5971 89
imp 5972 2461
imp 5957 5973
all 5974
all 5975
spec 2524 458 3793
spec 5976 127 5977
spec 5936 1 5978
spec 5888 17 5979
mp 2794 5980 3793
mp 5855 5981 3793
mp 2841 3793 5982
imp 5902 5457
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 3822
imp 5989 89
imp 5990 89
imp 1837 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
= 325 4170
imp 6000 89
all 6001
imp 6002 89
imp 6003 5889
+ 4170 1
= 6005 51
imp 6006 89
all 6007
imp 6008 89
imp 6009 191
imp 6010 89
imp 6004 6011
imp 6012 89
imp 6013 3101
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
= 605 59
imp 6019 89
imp 6018 6020
imp 6021 89
imp 6022 89
imp 1559 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 2642 5837
imp 952 6032
imp 6031 6033
= 325 4350
imp 6035 89
all 6036
imp 6037 89
imp 6038 6000
+ 4350 1
= 6040 51
imp 6041 89
all 6042
imp 6043 89
imp 6044 191
imp 6045 89
imp 6039 6046
imp 6047 89
imp 6048 3490
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
= 612 59
imp 6054 89
imp 6053 6055
imp 6056 89
imp 6057 89
imp 2703 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 5988 3821
imp 1837 6067
imp 6066 6068
all 6069
= 325 4036
imp 6071 89
all 6072
imp 6073 89
imp 6074 6035
+ 4036 1
= 6076 51
imp 6077 89
all 6078
imp 6079 89
imp 6080 191
imp 6081 89
imp 6075 6082
imp 6083 89
imp 6084 3701
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 2086
imp 6090 89
imp 6091 89
imp 1206 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6018 2147
imp 1559 6101
imp 6100 6102
all 6103
all 6104
+ 1141 612
= 325 6106
imp 6107 89
all 6108
imp 6109 89
+ 1178 605
= 325 6111
imp 6110 6112
+ 6106 1
= 6114 51
imp 6115 89
all 6116
imp 6117 89
imp 6118 191
imp 6119 89
imp 6113 6120
imp 6121 89
imp 6122 2637
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 2086
imp 6128 89
imp 6129 89
imp 1116 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
+ 1057 458
= 325 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 5938
+ 6139 1
= 6145 51
imp 6146 89
all 6147
imp 6148 89
imp 6149 191
imp 6150 89
imp 6144 6151
imp 6152 89
imp 6153 2728
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 2147
imp 2121 6159
imp 6138 6160
all 6161
all 6162
all 6163
spec 2740 458 3793
spec 6164 127 6165
spec 6105 112 6166
spec 6070 5 6167
spec 6034 1 6168
mp 5999 6169 3793
mp 987 6170 3793
mp 2794 6171 3793
mp 2795 5983 6172
intro 6173
mp 2843 5849 6174
intro 6175
mp 2846 5848 6176
intro 6177
mp 5846 5847 6178
intro 6179
mp 5836 3793 6180
intro 6181
gen 6182
mp 5768 5794 6183
intro 6184
dne 6185
mp 5766 3793 6186
intro 6187
gen 6188
mp 5723 5724 6189
intro 6190
dne 6191
intro 6192
intro 6193
gen 6194
gen 6195
gen 6196
gen 6197
mp 2858 5721 6198
intro 6199
= 112 69
= 127 442
* 127 112
= 64 6203
= 1 17
+ 866 1
= 6206 927
imp 6207 89
all 6208
imp 6209 89
+ 932 605
= 17 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6210 6216
imp 6217 89
imp 6218 89
imp 923 6219
imp 6220 89
imp 6221 89
imp 270 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
= 758 1067
imp 6231 89
all 6232
imp 6233 89
+ 1072 112
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 89
imp 1064 6243
imp 6244 89
imp 6245 89
imp 270 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 17 1
imp 6254 6255
imp 1092 6256
= 758 1534
imp 6258 89
all 6259
imp 6260 89
+ 1539 112
= 17 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 89
imp 1531 6270
imp 6271 89
imp 6272 89
imp 270 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 104
imp 1559 6282
all 6283
spec 1463 458 3793
spec 6284 5 6285
spec 6257 112 6286
mp 1116 6287 3793
mp 6230 6288 3793
refl 5
law 6290
subst 6205 5 112 6289 6291
= 3787 6203
imp 2580 3849
* 59 612
= 6295 17
imp 6296 89
imp 1021 6297
imp 6298 89
imp 6299 89
imp 2612 6300
imp 6301 89
imp 6302 89
imp 1280 6303
imp 6304 89
imp 6305 89
imp 2588 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 2586 6320
imp 6321 89
imp 6294 6322
imp 6323 89
imp 6324 89
imp 2576 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 5988 104
imp 5933 6331
imp 3032 2187
imp 3076 2194
imp 6334 89
imp 6335 89
imp 1280 6336
imp 6337 89
imp 6338 89
imp 3040 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 3038 6353
imp 6354 89
imp 6333 6355
imp 6356 89
imp 6357 89
imp 6013 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6018 104
imp 6363 6364
all 6365
+ 1057 127
= 325 6367
imp 6368 89
all 6369
imp 6370 89
= 325 2587
imp 6371 6372
+ 6367 1
= 6374 51
imp 6375 89
all 6376
imp 6377 89
imp 6378 191
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 2514
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6382 2548
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 104
imp 6387 6393
all 6394
all 6395
spec 2558 605 3793
spec 6396 458 6397
spec 6366 1 6398
spec 6332 17 6399
mp 2642 6400 3793
mp 6330 6401 3793
subst 3011 1 17 6402 3969
refl 442
law 6404
subst 6293 17 1 6403 6405
subst 6204 112 5 6292 6406
subst 3988 59 442 6407 3793
intro 6408
mp 2085 3793 3793
intro 6410
intro 6411
mp 2643 3793 6412
intro 6413
dne 6414
mp 2085 6409 6415
intro 6416
mp 2642 3793 3793
intro 6418
intro 6419
mp 2643 3793 6420
intro 6421
dne 6422
mp 2642 6417 6423
intro 6424
mp 2644 3793 3793
intro 6426
intro 6427
mp 2646 3793 6428
intro 6429
dne 6430
mp 2644 6425 6431
intro 6432
mp 1116 3793 3793
intro 6434
intro 6435
mp 2646 3793 6436
intro 6437
dne 6438
mp 1116 6433 6439
intro 6440
mp 2647 6441 3793
mp 6202 3793 6442
intro 6443
gen 6444
mp 2649 3793 6445
intro 6446
dne 6447
mp 6201 3793 6448
intro 6449
gen 6450
mp 2652 3793 6451
intro 6452
dne 6453
intro 6454
intro 6455
intro 6456
gen 6457
gen 6458
gen 6459
gen 6460
gen 6461
mp 2741 6200 6462
intro 6463
imp 604 3849
= 2678 458
imp 2703 6300
imp 6467 89
imp 6468 89
imp 952 6469
imp 6470 89
imp 6471 89
imp 6466 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 5675 6486
imp 6487 89
imp 6465 6488
imp 6489 89
imp 604 191
imp 952 2820
imp 6492 89
imp 6493 89
imp 6466 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 5675 6508
imp 6509 89
imp 6491 6510
imp 6511 89
= 112 1
imp 6512 6513
imp 6490 6514
imp 5367 237
imp 1092 2767
imp 6517 89
imp 6518 89
imp 5373 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 5372 6533
imp 6534 89
imp 6516 6535
imp 6536 89
imp 5394 104
imp 6537 6538
all 6539
spec 1891 1 3793
spec 1890 112 6541
spec 6540 17 6542
spec 6515 5 6543
mp 2513 6544 3793
imp 2672 2187
imp 2703 2194
imp 6547 89
imp 6548 89
imp 1280 6549
imp 6550 89
imp 6551 89
imp 2679 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 2677 6566
imp 6567 89
imp 6546 6568
imp 6569 89
imp 6570 89
imp 2668 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 2758 3849
imp 1206 6300
imp 6578 89
imp 6579 89
imp 1280 6580
imp 6581 89
imp 6582 89
imp 2764 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 2763 6597
imp 6598 89
imp 6577 6599
imp 6600 89
imp 6601 89
imp 2754 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 2668 6570
imp 6607 6608
all 5888
+ 816 127
= 325 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 5769
+ 6611 1
= 6617 51
imp 6618 89
all 6619
imp 6620 89
imp 6621 191
imp 6622 89
imp 6616 6623
imp 6624 89
imp 6625 2514
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 5784 2461
imp 6630 6631
all 6632
all 6633
spec 2524 127 3793
spec 6634 112 6635
spec 6610 5 6636
spec 6609 1 6637
mp 6576 6638 3793
mp 2486 6639 3793
mp 2547 6545 6640
intro 6641
mp 2513 3793 3793
intro 6643
intro 6644
mp 2515 3793 6645
intro 6646
dne 6647
mp 2513 6642 6648
intro 6649
mp 2486 3793 3793
intro 6651
intro 6652
mp 2515 3793 6653
intro 6654
dne 6655
mp 2486 6650 6656
intro 6657
mp 2516 6658 3793
mp 37 3793 6659
intro 6660
gen 6661
mp 2518 3793 6662
intro 6663
dne 6664
intro 6665
intro 6666
gen 6667
gen 6668
gen 6669
gen 6670
mp 2559 6464 6671
intro 6672
= 169 127
imp 6674 89
all 6675
imp 6676 89
imp 6677 2187
= 128 17
imp 6679 89
all 6680
imp 6681 89
= 1488 458
imp 952 2197
imp 6684 89
imp 6685 89
imp 6683 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6682 6700
imp 6701 89
imp 6678 6702
imp 6703 89
imp 2672 3849
imp 1280 6469
imp 6706 89
imp 6707 89
imp 2679 6708
imp 6709 89
imp 6710 89
all 6711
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
imp 2677 6722
imp 6723 89
imp 6705 6724
imp 6725 89
= 3936 914
imp 2476 6727
imp 2482 237
imp 6729 89
imp 6728 6730
imp 6731 89
= 3936 1707
imp 2658 6733
imp 2664 237
imp 6735 89
imp 6734 6736
imp 6737 89
imp 2668 104
imp 6738 6739
= 3936 2654
imp 2744 6741
imp 2750 237
imp 6743 89
imp 6742 6744
imp 6745 89
imp 2754 104
imp 6746 6747
all 6748
= 113 2560
imp 6750 89
all 6751
imp 6752 89
= 18 2565
imp 6753 6754
= 2568 112
imp 6756 89
all 6757
imp 6758 89
imp 6759 237
imp 6760 89
imp 6755 6761
imp 6762 89
= 25 2565
imp 6753 6764
imp 6759 191
imp 6766 89
imp 6765 6767
imp 6768 89
imp 6769 104
imp 6763 6770
all 6771
all 6772
spec 252 914 3793
spec 6773 51 6774
spec 6749 1 6775
spec 6740 5 6776
mp 2486 6777 3793
mp 6732 6778 3793
subst 6726 1 5 6779 3793
intro 6780
mp 2513 6781 6648
intro 6782
mp 2486 6783 6656
intro 6784
mp 2516 6785 3793
mp 6704 3793 6786
intro 6787
gen 6788
mp 2518 3793 6789
intro 6790
dne 6791
intro 6792
intro 6793
gen 6794
gen 6795
gen 6796
gen 6797
mp 2525 6673 6798
intro 6799
imp 2428 89
all 6801
imp 6802 89
= 325 18
imp 6803 6804
+ 2427 1
= 6806 51
imp 6807 89
all 6808
imp 6809 89
imp 6810 191
imp 6811 89
imp 6805 6812
imp 6813 89
imp 6814 89
all 6815
= 25 914
imp 6817 89
all 6818
imp 6819 89
= 8 2427
imp 6820 6821
= 2430 17
imp 6823 89
all 6824
imp 6825 89
imp 6826 191
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
spec 2421 8 3793
spec 6833 51 6834
imp 2553 89
all 6836
imp 6837 89
imp 833 191
= 1788 458
imp 952 1865
imp 6841 89
imp 6842 89
imp 6840 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 117 6857
imp 6858 89
imp 6839 6859
imp 6860 89
imp 6861 89
all 6862
spec 2058 1 3793
spec 2057 5 6864
imp 2733 89
all 6866
imp 6867 89
spec 6866 1 3793
= 3936 2427
imp 2426 6870
imp 2434 237
imp 6872 89
imp 6871 6873
imp 6874 89
imp 6875 6862
imp 6876 89
spec 2551 5 3793
mp 6875 3793 3793
mp 6861 6879 3793
intro 6880
mp 6877 6878 6881
intro 6882
mp 2553 6869 6883
intro 6884
mp 6868 3793 6885
intro 6886
gen 6887
mp 6863 6865 6888
intro 6889
dne 6890
mp 6838 3793 6891
intro 6892
gen 6893
mp 6816 6835 6894
intro 6895
dne 6896
gen 6897
gen 6898
mp 2472 6800 6899
intro 6900
imp 381 373
spec 206 5 3793
spec 6902 1 6903
mp 200 6904 3793
imp 5666 89
spec 5665 1 3793
intro 3793
mp 2413 3793 6908
mp 117 3793 3793
intro 6910
dne 6911
intro 6912
mp 2414 6909 6913
intro 6914
mp 2417 6907 6915
intro 6916
mp 6906 3793 6917
intro 6918
gen 6919
mp 203 6905 6920
intro 6921
dne 6922
mp 2420 3793 6923
intro 6924
+ 1 0
= 6926 5
imp 204 6927
imp 108 912
imp 6929 89
imp 6928 6930
imp 6931 89
spec 2418 0 3793
= 3944 1
spec 214 1 3793
spec 213 5 6935
mp 204 6936 3793
mp 108 6937 3793
add0 1
law 6939
subst 6934 1 5 6938 6940
intro 6941
mp 6928 3793 6942
refl 0
law 6944
intro 6945
mp 6929 6943 6946
intro 6947
mp 6932 6933 6948
intro 6949
mp 2420 3793 6950
intro 6951
mp 200 6925 6952
intro 6953
dne 6954
gen 6955
gen 6956
mp 2422 6901 6957
intro 6958
= 758 962
imp 6960 89
all 6961
imp 6962 89
+ 967 112
= 17 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 6971 89
imp 959 6972
imp 6973 89
imp 6974 89
imp 270 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
spec 910 112 3793
imp 2084 89
all 6987
+ 925 1
= 6989 17
imp 6990 89
all 6991
imp 6992 89
imp 6993 191
= 25 783
imp 6995 89
all 6996
imp 6997 89
= 1055 1057
= 924 4668
imp 7000 89
all 7001
imp 7002 89
+ 4673 458
= 17 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
imp 7011 89
imp 4665 7012
imp 7013 89
imp 7014 89
imp 270 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 1756
imp 7024 89
imp 7025 89
imp 6999 7026
imp 7027 89
imp 7028 89
all 7029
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
imp 6998 7040
imp 7041 89
imp 6994 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
spec 2058 458 3793
spec 7047 127 7048
= 6989 2870
imp 7050 89
all 7051
imp 7052 89
imp 7053 191
= 4344 783
imp 7055 89
all 7056
imp 7057 89
= 4349 1057
imp 7023 4425
imp 7060 89
imp 7061 89
imp 7059 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7058 7076
imp 7077 89
imp 7054 7078
imp 7079 89
imp 7080 89
all 7081
+ 1065 1
= 7083 17
imp 7084 89
all 7085
imp 7086 89
imp 7087 191
imp 3915 89
all 7089
imp 7090 89
= 1055 1178
= 924 3051
imp 7093 89
all 7094
imp 7095 89
+ 3056 458
= 17 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7096 7102
imp 7103 89
imp 7104 89
imp 3048 7105
imp 7106 89
imp 7107 89
imp 270 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 1756
imp 7117 89
imp 7118 89
imp 7092 7119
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
imp 7091 7133
imp 7134 89
imp 7088 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
spec 2058 605 3793
spec 7140 2904 7141
= 458 6203
= 605 1
* 866 17
* 7145 1
* 960 112
* 7147 5
= 7148 1
* 1 866
* 17 7150
* 5 960
* 112 7152
= 7153 1
* 5 127
* 17 7155
* 458 127
= 1 7157
* 458 1
* 17 458
* 112 7160
= 7159 7161
= 6989 612
imp 7163 89
all 7164
imp 7165 89
imp 7166 237
= 2587 1057
imp 7023 2615
imp 7169 89
imp 7170 89
imp 7168 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 3857 7185
imp 7186 89
imp 7167 7187
imp 7188 89
+ 1532 1
= 7190 816
imp 7191 89
all 7192
imp 7193 89
imp 7194 191
= 3034 916
imp 7196 89
all 7197
imp 7198 89
= 3039 1141
= 924 3440
imp 7201 89
all 7202
imp 7203 89
+ 3445 458
= 17 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
imp 7212 89
imp 3437 7213
imp 7214 89
imp 7215 89
imp 270 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 3076 1639
imp 7225 89
imp 7226 89
imp 7224 7227
imp 7228 89
imp 7229 89
imp 7200 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7199 7244
imp 7245 89
imp 7195 7246
imp 7247 89
imp 7248 3822
imp 7249 89
imp 7250 89
imp 2703 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
+ 1497 1
= 7260 916
imp 7261 89
all 7262
imp 7263 89
imp 7264 191
= 3424 1057
imp 7266 89
all 7267
imp 7268 89
= 3429 1170
= 924 3651
imp 7271 89
all 7272
imp 7273 89
+ 3656 458
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7282 89
imp 3648 7283
imp 7284 89
imp 7285 89
imp 270 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 3465 1639
imp 7295 89
imp 7296 89
imp 7294 7297
imp 7298 89
imp 7299 89
imp 7270 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7269 7314
imp 7315 89
imp 7265 7316
imp 7317 89
imp 7318 6020
imp 7319 89
imp 7320 89
imp 1206 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
= 6206 1534
imp 7330 89
all 7331
imp 7332 89
+ 1539 605
= 17 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7341 89
imp 1531 7342
imp 7343 89
imp 7344 89
imp 270 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
= 7083 783
imp 7354 89
all 7355
imp 7356 89
imp 7357 191
= 4657 1178
imp 7116 4696
imp 7360 89
imp 7361 89
imp 7359 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 3881 7376
imp 7377 89
imp 7358 7378
imp 7379 89
= 127 347
imp 7380 7381
imp 7353 7382
imp 7329 7383
+ 1179 1
= 7385 1057
imp 7386 89
all 7387
imp 7388 89
imp 7389 191
= 3635 1178
imp 7391 89
all 7392
imp 7393 89
= 3640 1133
v n20
= 169 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 309
all 7401
all 7402
s 3324
* 7404 5
s 7405
= 924 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 458
= 17 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
imp 7419 89
imp 7403 7420
imp 7421 89
imp 7422 89
imp 270 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 3676 1639
imp 7432 89
imp 7433 89
imp 7431 7434
imp 7435 89
imp 7436 89
imp 7395 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7394 7451
imp 7452 89
imp 7390 7453
imp 7454 89
imp 7455 6055
imp 7456 89
imp 7457 89
imp 2612 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7248 3821
imp 2703 7467
imp 7466 7468
all 7469
+ 1142 1
= 7471 1178
imp 7472 89
all 7473
imp 7474 89
imp 7475 191
+ 1178 1
= 7477 1141
imp 7478 89
all 7479
imp 7480 89
+ 1133 112
= 7482 3333
v n21
= 169 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 309
all 7489
all 7490
s 3537
* 7492 5
s 7493
= 924 7494
imp 7495 89
all 7496
imp 7497 89
* 1 7494
+ 7499 458
= 17 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
imp 7507 89
imp 7491 7508
imp 7509 89
imp 7510 89
imp 270 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
= 655 7406
imp 7520 89
all 7521
imp 7522 89
+ 7411 127
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 89
imp 7403 7532
imp 7533 89
imp 7534 89
imp 270 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 1639
imp 7544 89
imp 7545 89
imp 7519 7546
imp 7547 89
imp 7548 89
imp 7483 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7481 7563
imp 7564 89
imp 7476 7565
imp 7566 89
imp 7567 2086
imp 7568 89
imp 7569 89
imp 4693 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7318 2147
imp 1206 7579
imp 7578 7580
all 7581
all 7582
+ 4666 1
= 7584 605
imp 7585 89
all 7586
imp 7587 89
imp 7588 191
= 1126 1170
imp 7590 89
all 7591
imp 7592 89
= 1131 3041
v n22
= 169 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 309
all 7600
all 7601
s 7396
* 7603 5
s 7604
= 924 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 458
= 17 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
imp 7618 89
imp 7602 7619
imp 7620 89
imp 7621 89
imp 270 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 2063
imp 7631 89
imp 7632 89
imp 7594 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7593 7647
imp 7648 89
imp 7589 7649
imp 7650 89
imp 7651 2086
imp 7652 89
imp 7653 89
imp 1116 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 7385 127
imp 7663 89
all 7664
imp 7665 89
imp 7666 191
= 128 1178
imp 7668 89
all 7669
imp 7670 89
= 1488 1133
imp 7431 2125
imp 7673 89
imp 7674 89
imp 7672 7675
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
imp 7686 89
all 7687
imp 7688 89
imp 7671 7689
imp 7690 89
imp 7667 7691
imp 7692 89
imp 7693 2147
imp 2121 7694
imp 7662 7695
all 7696
all 7697
all 7698
spec 2154 612 3793
spec 7699 605 7700
spec 7583 112 7701
spec 7470 17 7702
spec 7384 5 7703
mp 7259 7704 3793
mp 1092 7705 3793
mp 7189 7706 3793
subst 3837 112 69 7707 3932
* 458 442
= 7709 1
* 17 127
* 5 7711
= 1 7161
= 7161 1
* 3010 127
* 3972 1
* 17 347
= 7716 7717
* 148 1
* 112 59
= 7719 7720
all 7721
spec 86 5 3793
spec 7722 17 7723
spec 7718 127 7724
* 69 127
* 442 458
* 1 458
= 7727 7728
= 347 3971
spec 66 17 3793
spec 7730 5 7731
refl 7726
law 7733
subst 7729 69 3010 7732 7734
= 1 7727
* 442 1
* 112 70
= 7737 7738
* 127 5
* 7740 1
* 127 59
= 7741 7742
all 7743
spec 86 17 3793
spec 7744 5 7745
spec 7739 127 7746
subst 7736 7726 7156 7747 7734
subst 7714 7726 7715 7735 7748
subst 7714 7715 7712 7725 7749
refl 7156
law 7751
subst 7713 7156 7712 7750 7752
* 127 3010
* 458 3972
= 7755 1
* 5 146
* 17 3008
= 7758 70
= 7159 7728
spec 66 127 3793
spec 7760 17 7761
refl 7757
law 7763
subst 7759 146 7711 7762 7764
* 7155 17
* 7160 1
* 17 7159
= 7767 7768
spec 7722 127 7723
spec 7769 17 7770
* 7740 17
* 458 17
* 7773 112
= 7774 3971
spec 7760 5 7761
refl 7772
law 7777
subst 7775 7740 7155 7776 7778
= 1 7774
* 7773 1
* 458 70
= 7781 7782
* 605 5
* 7784 1
* 605 59
= 7785 7786
all 7787
spec 86 127 3793
spec 7788 5 7789
spec 7783 17 7790
subst 7780 7772 7754 7791 7778
subst 7756 7772 7766 7779 7792
subst 7756 7766 7757 7771 7793
subst 7756 7757 7712 7765 7794
= 7709 7159
* 127 69
refl 7797
law 7798
subst 7796 69 3010 7732 7799
subst 7710 7754 7712 7795 7800
subst 7710 7712 7156 7753 7801
subst 7162 69 112 7708 7802
refl 6203
law 7804
subst 7158 6203 7156 7803 7805
= 7153 347
= 6989 960
imp 7808 89
all 7809
imp 7810 89
imp 7811 191
= 1119 783
imp 7813 89
all 7814
imp 7815 89
+ 1532 112
= 7817 1057
= 169 3049
imp 7819 89
all 7820
imp 7821 89
imp 7822 309
all 7823
all 7824
s 1142
* 7826 5
s 7827
= 655 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 127
= 17 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
imp 7841 89
imp 7825 7842
imp 7843 89
imp 7844 89
imp 270 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 1639
imp 7854 89
imp 7855 89
imp 7023 7856
imp 7857 89
imp 7858 89
imp 7818 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7816 7873
imp 7874 89
imp 7812 7875
imp 7876 89
imp 7357 2187
imp 7116 5906
imp 7879 89
imp 7880 89
imp 7359 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 3881 7895
imp 7896 89
imp 7878 7897
imp 7898 89
= 7083 925
imp 7900 89
all 7901
imp 7902 89
imp 7903 237
= 6989 816
imp 7905 89
all 7906
imp 7907 89
+ 1497 112
= 7909 1178
= 169 3438
imp 7911 89
all 7912
imp 7913 89
imp 7914 309
all 7915
all 7916
s 4666
* 7918 5
s 7919
= 655 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 127
= 17 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
imp 7933 89
imp 7917 7934
imp 7935 89
imp 7936 89
imp 270 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 1565
imp 7946 89
imp 7947 89
imp 7116 7948
imp 7949 89
imp 7950 89
imp 7910 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7908 7965
imp 7966 89
imp 7904 7967
imp 7968 89
= 7152 70
imp 3897 7970
imp 7969 7971
imp 7899 7972
imp 7194 3849
imp 3076 6300
imp 7975 89
imp 7976 89
imp 7224 7977
imp 7978 89
imp 7979 89
imp 7200 7980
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
imp 7991 89
all 7992
imp 7993 89
imp 7199 7994
imp 7995 89
imp 7974 7996
imp 7997 89
= 7190 1065
imp 7999 89
all 8000
imp 8001 89
imp 8002 237
= 7083 916
imp 8004 89
all 8005
imp 8006 89
+ 1179 112
= 8008 1141
= 169 3649
imp 8010 89
all 8011
imp 8012 89
imp 8013 309
all 8014
all 8015
s 3049
* 8017 5
s 8018
= 655 8019
imp 8020 89
all 8021
imp 8022 89
* 1 8019
+ 8024 127
= 17 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8023 8030
imp 8031 89
imp 8032 89
imp 8016 8033
imp 8034 89
imp 8035 89
imp 270 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 1565
imp 8045 89
imp 8046 89
imp 7224 8047
imp 8048 89
imp 8049 89
imp 8009 8050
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
imp 8061 89
all 8062
imp 8063 89
imp 8007 8064
imp 8065 89
imp 8003 8066
imp 8067 89
imp 7199 3878
= 3424 816
imp 8070 89
all 8071
imp 8072 89
imp 8073 191
imp 8074 89
imp 8069 8075
imp 8076 89
* 5 925
= 8078 347
imp 8077 8079
imp 8068 8080
imp 7998 8081
all 8082
imp 7264 2187
imp 3465 2194
imp 8085 89
imp 8086 89
imp 7294 8087
imp 8088 89
imp 8089 89
imp 7270 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 7269 8104
imp 8105 89
imp 8084 8106
imp 8107 89
= 7260 1532
imp 8109 89
all 8110
imp 8111 89
imp 8112 237
= 7190 1057
imp 8114 89
all 8115
imp 8116 89
+ 1142 112
= 8118 1170
= 169 7404
imp 8120 89
all 8121
imp 8122 89
imp 8123 309
all 8124
all 8125
s 3438
* 8127 5
s 8128
= 655 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 127
= 17 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
imp 8142 89
imp 8126 8143
imp 8144 89
imp 8145 89
imp 270 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 1565
imp 8155 89
imp 8156 89
imp 7294 8157
imp 8158 89
imp 8159 89
imp 8119 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8117 8174
imp 8175 89
imp 8113 8176
imp 8177 89
imp 7269 7196
= 3635 916
imp 8180 89
all 8181
imp 8182 89
imp 8183 191
imp 8184 89
imp 8179 8185
imp 8186 89
* 5 1065
= 8188 70
imp 8187 8189
imp 8178 8190
imp 8108 8191
all 8192
all 8193
imp 7666 2187
imp 7431 2197
imp 8196 89
imp 8197 89
imp 7672 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 7671 8212
imp 8213 89
imp 8195 8214
imp 8215 89
= 7385 654
imp 8217 89
all 8218
imp 8219 89
imp 8220 237
= 655 1178
imp 8222 89
all 8223
imp 8224 89
= 1599 1133
imp 7431 2222
imp 8227 89
imp 8228 89
imp 8226 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8225 8243
imp 8244 89
imp 8221 8245
imp 8246 89
= 113 1057
imp 7671 8248
= 7477 127
imp 8250 89
all 8251
imp 8252 89
imp 8253 191
imp 8254 89
imp 8249 8255
imp 8256 89
imp 8257 2255
imp 8247 8258
imp 8216 8259
all 8260
all 8261
all 8262
spec 2262 612 3793
spec 8263 605 8264
spec 8194 5 8265
spec 8083 1 8266
spec 7973 127 8267
mp 7189 8268 3793
= 7083 5
imp 8270 89
all 8271
imp 8272 89
imp 8273 237
= 8 816
imp 8275 89
all 8276
imp 8277 89
= 914 1178
imp 987 1565
imp 8280 89
imp 8281 89
imp 7116 8282
imp 8283 89
imp 8284 89
imp 8279 8285
imp 8286 89
imp 8287 89
all 8288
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
imp 8278 8299
imp 8300 89
imp 8274 8301
imp 8302 89
= 2870 1
+ 51 605
= 1 960
= 960 1
+ 1 612
= 2582 8308
spec 15 605 3793
spec 8309 51 8310
= 1 2870
+ 605 0
s 8313
+ 612 0
s 8315
= 8316 193
add0 605
law 8318
refl 8314
law 8320
subst 8317 8313 605 8319 8321
addS 605 0
law 8323
subst 8304 8314 866 8322 8324
refl 2301
law 8326
subst 8312 2301 866 8325 8327
subst 8307 2301 8305 8311 8328
refl 866
law 8330
subst 8306 866 8305 8329 8331
subst 8304 8305 866 8332 8311
subst 8303 2301 866 8333 3793
mp 7877 8269 8334
mp 3869 8335 3793
refl 7151
law 8337
subst 7807 7150 7155 8336 8338
subst 7154 7156 6203 7806 8339
* 1 17
* 17 605
* 1 8342
+ 8341 8343
= 1 7153
* 1 605
+ 1 8346
* 17 8347
* 5 612
+ 5 8349
* 112 8350
= 8351 1
* 17 8346
+ 70 8353
* 112 8349
+ 148 8355
= 8356 1
+ 8341 8353
* 5 112
+ 8359 8355
+ 8359 1
= 8360 8361
= 8355 1
* 8341 605
* 8359 1
* 5 347
= 8365 8366
spec 86 1 3793
spec 85 17 8368
spec 8367 605 8369
* 70 605
* 148 612
* 1 612
= 8372 8373
spec 7730 1 7731
refl 8371
law 8376
subst 8374 70 8341 8375 8377
= 1 8372
spec 7744 1 7745
spec 7721 605 8380
subst 8379 8371 8353 8381 8377
subst 8363 8371 8364 8378 8382
subst 8363 8364 8343 8370 8383
refl 8358
law 8385
subst 8362 8353 8343 8384 8386
+ 1 8355
= 8356 8388
refl 8354
law 8390
subst 8389 70 8341 8375 8391
subst 8357 8358 8344 8387 8392
* 112 8
+ 148 347
= 8394 8395
* 127 8
+ 7740 3787
= 8397 8398
all 8399
spec 74 17 3793
spec 8400 1 8401
spec 8396 8346 8402
subst 8352 8354 8344 8393 8403
= 7152 1
* 1 8305
+ 51 612
* 5 8407
= 8408 1
+ 52 8346
* 5 51
+ 8411 8349
+ 1 8349
= 8412 8413
spec 53 1 3793
refl 8410
law 8416
subst 8414 52 1 8415 8417
* 5 325
+ 8411 59
= 8419 8420
spec 74 1 3793
spec 73 51 8422
spec 8421 605 8423
subst 8409 8410 8347 8418 8424
= 7152 59
refl 7150
law 8427
subst 8426 866 8305 8329 8428
subst 8405 8406 8347 8425 8429
subst 7807 7150 8347 8430 8338
subst 7154 8348 8344 8404 8431
subst 8345 7151 8344 8432 8338
+ 17 8342
* 8434 1
* 112 612
+ 112 8436
* 8437 5
= 8438 1
* 8342 1
+ 70 8440
* 8436 5
+ 148 8442
= 8443 1
+ 8341 8440
+ 8359 8442
= 8446 8361
= 8442 1
* 605 1
* 17 8449
* 612 5
* 112 8451
= 8452 347
* 612 1
= 8454 8373
spec 66 605 3793
spec 8455 1 8456
refl 8450
law 8458
subst 8453 8449 8346 8457 8459
* 8436 1
* 112 8454
= 8461 8462
spec 7744 605 7745
spec 8463 1 8464
subst 8448 8450 8353 8460 8465
subst 8448 8353 8343 8384 8466
refl 8445
law 8468
subst 8447 8440 8343 8467 8469
+ 1 8442
= 8443 8471
refl 8441
law 8473
subst 8472 70 8341 8375 8474
subst 8444 8445 8344 8470 8475
* 8437 1
+ 347 8461
= 8477 8478
* 4458 1
+ 3787 59
= 8480 8481
all 8482
spec 80 17 3793
spec 8483 8342 8484
spec 8479 1 8485
subst 8439 8441 8344 8476 8486
= 7148 64
= 7147 1
* 8305 17
* 8407 112
= 8491 1
* 51 17
* 605 17
+ 8493 8494
* 51 112
* 612 112
+ 8496 8497
= 8498 1
+ 17 8494
+ 112 8497
= 8501 113
spec 8455 17 8456
refl 8500
law 8504
subst 8502 8494 8342 8503 8505
+ 1 8497
= 8498 8507
spec 56 17 3793
refl 8495
law 8510
subst 8508 8493 17 8509 8511
subst 8499 8500 8434 8506 8512
* 8407 1
+ 55 8454
= 8514 8515
* 3936 1
+ 55 59
= 8517 8518
all 8519
spec 80 51 3793
spec 8520 605 8521
spec 8516 17 8522
subst 8492 8495 8434 8513 8523
= 7147 3971
refl 7145
law 8526
subst 8525 866 8305 8329 8527
subst 8489 8490 8434 8524 8528
refl 7146
law 8530
subst 8488 7145 8434 8529 8531
subst 7149 8435 8344 8487 8532
subst 7149 8344 7151 8433 8533
subst 7149 7151 6203 8340 8534
* 1065 458
s 8536
+ 8537 1
= 8538 4311
imp 8539 89
all 8540
imp 8541 89
+ 4316 8536
= 17 8543
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 8542 8548
imp 8549 89
imp 8550 89
imp 4308 8551
imp 8552 89
imp 8553 89
imp 270 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
= 7190 2312
imp 8563 89
all 8564
imp 8565 89
imp 8566 191
= 3175 916
imp 8568 89
all 8569
imp 8570 89
= 3180 1141
imp 3218 1639
imp 8573 89
imp 8574 89
imp 7224 8575
imp 8576 89
imp 8577 89
imp 8572 8578
imp 8579 89
imp 8580 89
all 8581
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
imp 8571 8592
imp 8593 89
imp 8567 8594
imp 8595 89
imp 8596 6055
imp 8597 89
imp 8598 89
imp 3296 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
= 7260 2264
imp 8608 89
all 8609
imp 8610 89
imp 8611 191
= 3317 1057
imp 8613 89
all 8614
imp 8615 89
= 3322 1170
imp 3362 1639
imp 8618 89
imp 8619 89
imp 7294 8620
imp 8621 89
imp 8622 89
imp 8617 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8616 8637
imp 8638 89
imp 8612 8639
imp 8640 89
= 783 59
imp 8642 89
imp 8641 8643
imp 8644 89
imp 8645 89
imp 2351 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
* 1532 605
s 8655
+ 8656 1
= 8657 3127
imp 8658 89
all 8659
imp 8660 89
+ 3132 8655
= 17 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8661 8667
imp 8668 89
imp 8669 89
imp 3124 8670
imp 8671 89
imp 8672 89
imp 270 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
= 7083 2272
imp 8682 89
all 8683
imp 8684 89
imp 8685 191
= 4525 816
imp 8687 89
all 8688
imp 8689 89
= 4530 1178
imp 7116 4605
imp 8692 89
imp 8693 89
imp 8691 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8690 8708
imp 8709 89
imp 8686 8710
imp 8711 89
* 7147 1
= 605 8713
imp 8712 8714
imp 8681 8715
imp 8654 8716
= 7385 3268
imp 8718 89
all 8719
imp 8720 89
imp 8721 191
= 3530 1178
imp 8723 89
all 8724
imp 8725 89
= 3535 1133
imp 3573 1639
imp 8728 89
imp 8729 89
imp 7431 8730
imp 8731 89
imp 8732 89
imp 8727 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8726 8747
imp 8748 89
imp 8722 8749
imp 8750 89
= 816 59
imp 8752 89
imp 8751 8753
imp 8754 89
imp 8755 89
imp 4422 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8596 6054
imp 3296 8765
imp 8764 8766
all 8767
= 7471 2323
imp 8769 89
all 8770
imp 8771 89
imp 8772 191
+ 2323 1
= 8774 1141
imp 8775 89
all 8776
imp 8777 89
+ 3190 112
= 8779 3333
+ 7396 51
= 169 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 309
all 8786
all 8787
s 3325
* 8789 5
s 8790
= 655 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 127
= 17 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
imp 8804 89
imp 8788 8805
imp 8806 89
imp 8807 89
imp 270 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 1639
imp 8817 89
imp 8818 89
imp 7519 8819
imp 8820 89
imp 8821 89
imp 8780 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8778 8836
imp 8837 89
imp 8773 8838
imp 8839 89
imp 8840 2086
imp 8841 89
imp 8842 89
imp 4602 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8641 2147
imp 2351 8852
imp 8851 8853
all 8854
all 8855
spec 7699 2301 7700
spec 8856 458 8857
spec 8768 7145 8858
spec 8717 1 8859
mp 8607 8860 3793
imp 604 309
all 8862
all 8863
s 2178
= 8657 8865
imp 8866 89
all 8867
imp 8868 89
* 1 8865
+ 8870 8655
= 17 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8869 8876
imp 8877 89
imp 8878 89
imp 8864 8879
imp 8880 89
imp 8881 89
imp 270 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
subst 8312 2301 8305 8311 8327
subst 8307 8305 2301 8891 8329
* 1532 112
s 8893
+ 8894 1
= 8895 1610
imp 8896 89
all 8897
imp 8898 89
+ 1615 8893
= 17 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 89
imp 1607 8908
imp 8909 89
imp 8910 89
imp 270 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 6281 8919
spec 906 605 3793
spec 8920 17 8921
mp 1092 8922 3793
subst 8890 866 2301 8892 8923
mp 8562 8861 8924
mp 7080 8925 3793
subst 7144 7146 6203 8535 8926
mp 7143 3793 8927
intro 8928
gen 8929
mp 7082 7142 8930
intro 8931
dne 8932
mp 6202 3793 8933
intro 8934
gen 8935
mp 6988 7049 8936
intro 8937
dne 8938
mp 6201 3793 8939
intro 8940
gen 8941
mp 6985 6986 8942
intro 8943
dne 8944
intro 8945
intro 8946
intro 8947
gen 8948
gen 8949
gen 8950
gen 8951
gen 8952
mp 2412 6959 8953
intro 8954
imp 1482 89
* 17 392
+ 2254 8957
+ 70 8957
= 8958 8959
* 17 654
+ 8961 1
+ 148 1
= 8962 8963
= 8961 148
imp 8964 8965
* 112 656
+ 8967 1
= 8968 8
= 8967 5
imp 8969 8970
all 8971
spec 40 2254 3793
spec 8972 70 8973
spec 8966 8957 8974
* 112 654
+ 8961 8976
= 8977 1
* 18 392
* 2427 654
= 8980 1
* 654 17
* 193 112
+ 148 8976
= 8983 8984
= 1 4458
mp 2244 3793 3793
intro 8987
intro 8988
mp 2252 3793 8989
intro 8990
dne 8991
= 6206 5
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
= 8 605
imp 8998 89
all 8999
imp 9000 89
imp 8997 9001
spec 1338 127 3793
spec 9002 112 9003
mp 8956 9004 3793
mp 1487 8992 9005
refl 113
law 9007
subst 8986 113 127 9006 9008
subst 3974 127 113 9009 3996
s 4458
* 9011 112
= 9012 1
+ 17 3972
+ 8341 9014
= 1 8984
= 8984 1
+ 8341 8957
+ 8359 8976
= 9019 8361
= 8976 1
* 17 5235
* 112 5613
= 9023 1
* 17 51
+ 9025 3972
* 112 51
* 112 127
+ 9027 9028
+ 1 9028
= 9029 9030
spec 53 17 3793
refl 9026
law 9033
subst 9031 9025 17 9032 9034
* 112 325
+ 9027 347
= 9036 9037
spec 8400 51 8401
spec 9038 112 9039
subst 9024 9026 9014 9035 9040
= 8976 347
refl 8957
law 9043
subst 9042 392 5235 5647 9044
subst 9021 9022 9014 9041 9045
refl 9018
law 9047
subst 9020 8957 9014 9046 9048
+ 1 8976
= 8984 9050
refl 8959
law 9052
subst 9051 70 8341 8375 9053
subst 9017 9018 9015 9049 9054
subst 9016 8959 9015 9055 9053
+ 51 5258
* 9057 17
+ 5 127
+ 51 9059
* 9060 112
= 9061 1
+ 8341 3972
+ 17 9063
+ 112 8361
+ 8359 113
= 9065 9066
+ 127 8
+ 5 128
= 9068 9069
all 9070
spec 34 17 3793
spec 9071 8341 9072
spec 9067 3972 9073
* 5258 17
+ 8493 9075
* 9059 112
+ 8496 9077
= 9078 1
+ 17 9075
+ 112 9077
= 9081 113
= 9077 1
+ 8341 442
+ 8359 6203
= 9085 8361
* 1 127
= 3787 9087
spec 66 112 3793
spec 9088 17 9089
refl 9084
law 9091
subst 9086 442 3972 9090 9092
* 9059 1
+ 59 3787
= 9094 9095
spec 80 1 3793
spec 79 112 9097
spec 9096 17 9098
subst 9083 9084 9063 9093 9099
refl 9080
law 9101
subst 9082 9075 9063 9100 9102
+ 1 9077
= 9078 9104
refl 9076
law 9106
subst 9105 8493 17 8509 9107
subst 9079 9080 9064 9103 9108
* 9060 1
+ 55 9094
= 9110 9111
spec 8520 5258 8521
spec 9112 17 9113
subst 9062 9076 9064 9109 9114
subst 9062 9064 9015 9074 9115
= 9012 3971
s 113
= 9011 1
+ 5258 51
+ 9059 51
= 9121 1
+ 1 5235
+ 5 325
= 9124 5619
spec 34 1 3793
spec 33 51 9126
spec 9125 112 9127
+ 1 3834
+ 5 4966
= 9130 8
refl 9129
law 9132
subst 9131 3834 5235 5628 9133
+ 9059 1
= 9135 9069
spec 23 1 3793
spec 22 112 9137
spec 9136 51 9138
subst 9122 9129 9123 9134 9139
subst 9122 9123 9057 9128 9140
s 5258
= 1 9121
+ 5258 0
s 9144
+ 9059 0
s 9146
= 9147 193
add0 5258
law 9149
refl 9145
law 9151
subst 9148 9144 5258 9150 9152
addS 5258 0
law 9154
subst 9122 9145 9142 9153 9155
refl 9120
law 9157
subst 9143 9120 9142 9156 9158
= 9011 193
spec 5240 1 5241
refl 9118
law 9162
subst 9160 113 5258 9161 9163
subst 9119 9142 9120 9159 9164
subst 9119 9120 9057 9141 9165
* 9118 17
refl 9167
law 9168
subst 9117 9118 9057 9166 9169
subst 9013 9058 9015 9116 9170
subst 9013 9015 8959 9056 9171
subst 8985 113 127 9010 9172
* 656 112
= 1 9174
= 18 0
imp 1669 9176
* 59 2654
= 9178 17
imp 9179 89
imp 1021 9180
imp 9181 89
imp 9182 89
imp 1635 9183
imp 9184 89
imp 9185 89
imp 1706 9186
imp 9187 89
imp 9188 89
imp 1671 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 660 9203
imp 9204 89
imp 9177 9205
imp 9206 89
= 6206 458
imp 9208 89
all 9209
imp 9210 89
imp 9211 3849
= 2245 605
imp 9213 89
all 9214
imp 9215 89
= 2678 816
= 924 1181
imp 9218 89
all 9219
imp 9220 89
+ 1186 458
= 17 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9221 9227
imp 9228 89
imp 9229 89
imp 1177 9230
imp 9231 89
imp 9232 89
imp 270 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 6469
imp 9242 89
imp 9243 89
imp 9217 9244
imp 9245 89
imp 9246 89
all 9247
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
imp 9216 9258
imp 9259 89
imp 9212 9260
imp 9261 89
s 866
+ 9263 1
= 9264 656
imp 9265 89
all 9266
imp 9267 89
imp 9268 191
= 924 866
imp 9270 89
all 9271
imp 9272 89
+ 925 112
= 9274 1065
= 169 4666
imp 9276 89
all 9277
imp 9278 89
imp 9279 309
all 9280
all 9281
s 1179
* 9283 5
s 9284
= 924 9285
imp 9286 89
all 9287
imp 9288 89
* 1 9285
+ 9290 458
= 17 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9289 9296
imp 9297 89
imp 9298 89
imp 9282 9299
imp 9300 89
imp 9301 89
imp 270 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
= 655 1681
imp 9311 89
all 9312
imp 9313 89
+ 1686 127
= 17 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9314 9320
imp 9321 89
imp 9322 89
imp 1678 9323
imp 9324 89
imp 9325 89
imp 270 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 1639
imp 9335 89
imp 9336 89
imp 9310 9337
imp 9338 89
imp 9339 89
imp 9275 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9273 9354
imp 9355 89
imp 9269 9356
imp 9357 89
* 1 654
= 9174 9359
imp 9358 9360
imp 9262 9361
imp 1123 237
imp 1169 2767
imp 9364 89
imp 9365 89
imp 1132 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 1130 9380
imp 9381 89
imp 9363 9382
imp 9383 89
s 960
+ 9385 1
= 9386 866
imp 9387 89
all 9388
imp 9389 89
imp 9390 191
= 6206 960
imp 9392 89
all 9393
imp 9394 89
+ 1065 112
= 9396 1532
= 924 7828
imp 9398 89
all 9399
imp 9400 89
+ 7833 458
= 17 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
imp 9409 89
imp 7825 9410
imp 9411 89
imp 9412 89
imp 270 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
= 655 9285
imp 9422 89
all 9423
imp 9424 89
+ 9290 127
= 17 9426
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 9425 9431
imp 9432 89
imp 9433 89
imp 9282 9434
imp 9435 89
imp 9436 89
imp 270 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 1639
imp 9446 89
imp 9447 89
imp 9421 9448
imp 9449 89
imp 9450 89
imp 9397 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9395 9465
imp 9466 89
imp 9391 9467
imp 9468 89
* 1 656
= 995 9470
imp 9469 9471
imp 9384 9472
all 9473
= 6989 112
imp 9475 89
all 9476
imp 9477 89
imp 9478 237
= 113 783
imp 9480 89
all 9481
imp 9482 89
= 1788 1057
imp 7023 1840
imp 9485 89
imp 9486 89
imp 9484 9487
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
imp 9498 89
all 9499
imp 9500 89
imp 9483 9501
imp 9502 89
imp 9479 9503
imp 9504 89
s 925
+ 9506 1
= 9507 392
imp 9508 89
all 9509
imp 9510 89
imp 9511 191
= 758 925
imp 9513 89
all 9514
imp 9515 89
= 1929 1497
= 924 7920
imp 9518 89
all 9519
imp 9520 89
+ 7925 458
= 17 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9521 9527
imp 9528 89
imp 9529 89
imp 7917 9530
imp 9531 89
imp 9532 89
imp 270 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 1968
imp 9542 89
imp 9543 89
imp 9517 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9516 9558
imp 9559 89
imp 9512 9560
imp 9561 89
= 961 2179
imp 9562 9563
imp 9505 9564
all 9565
all 9566
spec 2185 127 3793
spec 9567 112 9568
spec 9474 17 9569
spec 9362 18 9570
mp 2218 9571 3793
= 6206 656
imp 9573 89
all 9574
imp 9575 89
imp 9576 191
= 924 605
imp 9578 89
all 9579
imp 9580 89
= 9274 816
imp 9241 9337
imp 9583 89
imp 9584 89
imp 9582 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9581 9599
imp 9600 89
imp 9577 9601
imp 9602 89
= 113 0
imp 9268 9604
+ 612 127
* 59 9606
= 9607 17
imp 9608 89
imp 1021 9609
imp 9610 89
imp 9611 89
imp 9334 9612
imp 9613 89
imp 9614 89
imp 9310 9615
imp 9616 89
imp 9617 89
imp 9275 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9273 9632
imp 9633 89
imp 9605 9634
imp 9635 89
imp 9603 9636
imp 9262 9637
= 1119 866
imp 9639 89
all 9640
imp 9641 89
imp 9642 191
= 6206 612
imp 9644 89
all 9645
imp 9646 89
= 9396 916
imp 1169 9448
imp 9649 89
imp 9650 89
imp 9648 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9647 9665
imp 9666 89
imp 9643 9667
imp 9668 89
imp 9390 216
imp 9445 1713
imp 9671 89
imp 9672 89
imp 9421 9673
imp 9674 89
imp 9675 89
imp 9397 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9395 9690
imp 9691 89
imp 9670 9692
imp 9693 89
imp 9669 9694
imp 9384 9695
all 9696
= 6989 392
imp 9698 89
all 9699
imp 9700 89
imp 9701 191
= 758 783
imp 9703 89
all 9704
imp 9705 89
= 1929 1057
imp 7023 1968
imp 9708 89
imp 9709 89
imp 9707 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9706 9724
imp 9725 89
imp 9702 9726
imp 9727 89
imp 9511 216
imp 9541 2027
imp 9730 89
imp 9731 89
imp 9517 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9516 9746
imp 9747 89
imp 9729 9748
imp 9749 89
imp 9728 9750
imp 9505 9751
all 9752
all 9753
spec 2053 127 3793
spec 9754 112 9755
spec 9697 17 9756
spec 9638 5 9757
mp 2218 9758 3793
mp 2243 9759 3793
mp 9207 9572 9760
refl 8982
law 9762
subst 9175 8982 8979 9761 9763
subst 8981 8982 8959 9173 9764
+ 8359 9014
+ 5 9766
= 1 8980
+ 5 17
* 9769 5235
* 4101 5613
= 9771 1
+ 5 8359
+ 9773 9014
+ 17 7711
+ 9775 1
+ 7711 1
+ 17 9777
= 9776 9778
+ 112 8
= 159 9780
all 9781
spec 23 5 3793
spec 9782 8359 9783
spec 9779 9014 9784
* 5 5235
+ 9786 9022
* 17 5613
+ 9788 9023
= 9789 1
+ 9773 9022
+ 9775 9023
= 9792 9776
refl 9791
law 9794
subst 9793 9022 9014 9041 9795
+ 1 9023
= 9789 9797
= 9788 1
+ 8411 8359
+ 9025 7711
+ 1 7711
= 9801 9802
spec 53 5 3793
refl 9800
law 9805
subst 9803 8411 5 9804 9806
* 17 325
+ 9025 70
= 9808 9809
all 8396
spec 74 5 3793
spec 9811 51 9812
spec 9810 112 9813
subst 9799 9800 9773 9807 9814
refl 9787
law 9816
subst 9798 9786 9773 9815 9817
subst 9790 9791 9774 9796 9818
* 4101 1
+ 70 347
= 9820 9821
* 135 1
+ 347 59
= 9823 9824
all 9825
spec 80 5 3793
spec 9826 17 9827
spec 9822 5235 9828
subst 9772 9787 9774 9819 9829
subst 9772 9774 9767 9785 9830
* 9769 392
* 4101 654
= 9833 9820
refl 9832
law 9835
subst 9834 392 5235 5647 9836
= 8980 9359
spec 5259 5 5260
refl 8979
law 9840
subst 9838 18 9769 9839 9841
subst 8981 9832 9770 9837 9842
subst 8981 9770 9767 9831 9843
subst 9768 8979 9767 9844 9841
+ 9773 8957
+ 9775 8976
= 9847 9776
refl 9846
law 9849
subst 9848 8957 9014 9046 9850
= 8977 9050
= 8961 1
= 8961 70
refl 2254
law 9855
subst 9854 392 5235 5647 9856
subst 9853 9786 9773 9815 9857
refl 8958
law 9859
subst 9852 2254 9773 9858 9860
subst 8978 9846 9774 9851 9861
subst 8978 9774 9767 9785 9862
subst 8978 9767 8979 9845 9863
subst 8978 8979 8959 9765 9864
mp 8960 8975 9865
mp 2255 3793 9866
intro 9867
= 8961 64
= 1 112
imp 9211 191
imp 9241 2820
imp 9872 89
imp 9873 89
imp 9217 9874
imp 9875 89
imp 9876 89
all 9877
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
imp 9216 9888
imp 9889 89
imp 9871 9890
imp 9891 89
imp 9892 191
imp 9211 9893
= 1119 17
imp 9895 89
all 9896
imp 9897 89
imp 9898 191
= 25 612
imp 9900 89
all 9901
imp 9902 89
= 1055 916
imp 1169 1756
imp 9905 89
imp 9906 89
imp 9904 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9903 9921
imp 9922 89
imp 9899 9923
imp 9924 89
imp 9925 191
imp 9898 9926
all 9927
spec 1781 127 3793
spec 9928 112 9929
spec 9894 17 9930
mp 1482 9931 3793
mp 2218 9932 3793
refl 17
law 9934
subst 9870 17 0 9933 9935
* 0 5
= 9359 9937
imp 9603 191
imp 9576 9939
spec 9928 392 9929
spec 9940 5 9941
= 128 654
imp 9943 89
all 9944
imp 9945 89
imp 2677 8996
imp 9211 9947
= 1119 5
imp 9949 89
all 9950
imp 9951 89
imp 108 9952
imp 9898 9953
all 9954
spec 125 654 3793
spec 9955 112 9956
spec 9948 392 9957
mp 1482 9958 3793
spec 102 112 3793
mp 9946 9959 9960
mp 1593 9942 9961
mp 2243 9962 3793
subst 6205 5 0 9963 6291
* 0 654
= 9965 1
= 1 9937
spec 49 1 3793
refl 48
law 9969
subst 9967 48 0 9968 9970
* 0 5235
spec 49 5235 3793
= 9965 48
* 0 392
refl 9975
law 9976
subst 9974 392 5235 5647 9977
subst 9966 9972 0 9973 9978
subst 9966 0 48 9971 9979
subst 9938 0 5 9964 9980
subst 9869 0 17 9936 9981
mp 2255 3793 9982
intro 9983
mp 8956 9868 9984
intro 9985
dne 9986
intro 9987
intro 9988
intro 9989
gen 9990
gen 9991
gen 9992
gen 9993
gen 9994
mp 2263 8955 9995
intro 9996
imp 1786 89
= 924 5
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
= 8 458
imp 10004 89
all 10005
imp 10006 89
imp 10003 10007
spec 1338 112 3793
spec 10008 17 10009
mp 9998 10010 3793
= 8982 2254
= 758 927
imp 10013 89
all 10014
imp 10015 89
+ 932 112
= 17 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
imp 10024 89
imp 923 10025
imp 10026 89
imp 10027 89
imp 270 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
spec 910 127 3793
= 9174 8961
* 866 127
= 10041 8967
* 960 458
* 127 866
= 10043 10044
= 69 193
imp 10046 89
all 10047
= 59 0
imp 10049 89
spec 198 59 3793
= 0 59
= 0 1
imp 10053 89
imp 338 10054
spec 189 0 3793
spec 10055 59 10056
= 325 148
imp 10058 89
all 10059
imp 10060 89
imp 338 10061
imp 586 10062
spec 345 5 3793
spec 10063 1 10064
imp 6281 338
spec 1747 605 3793
spec 10066 5 10067
mp 1837 10068 3793
mp 334 10065 10069
imp 6983 338
spec 1747 112 3793
spec 10071 1 10072
mp 1021 10073 3793
mp 338 10070 10074
mp 342 10057 10075
= 1 69
refl 59
law 10078
subst 10077 59 0 3793 10079
mp 10052 10076 10080
intro 10081
mp 10050 10051 10082
* 925 605
* 458 960
= 10084 10085
* 10084 193
* 10085 193
= 10087 10088
* 1065 612
* 10090 193
* 605 925
* 10092 193
= 10091 10093
= 10090 10092
imp 10094 10095
* 1532 783
* 10097 193
= 10098 221
= 10097 5
imp 10099 10100
all 10101
spec 229 10084 3793
spec 10102 10085 10103
spec 10096 1 10104
* 10090 1
* 10092 1
= 10106 10107
* 10090 442
= 10109 1
* 69 605
* 925 10111
* 10085 69
* 442 612
* 1065 10114
= 10115 1
* 925 112
* 1065 127
= 10118 1
* 960 17
* 10120 5
* 10121 458
* 10117 17
* 10123 605
= 10124 1
* 5 7160
* 458 612
* 17 10127
* 5 10128
+ 10126 10129
* 10092 442
= 1 10131
= 10131 1
+ 458 10127
* 10134 3010
* 605 783
+ 605 10136
* 10137 3972
= 10138 1
* 458 3010
* 10127 3010
+ 10140 10141
* 605 3972
* 10136 3972
+ 10143 10144
= 10145 1
+ 10126 10141
* 112 605
* 17 10148
+ 10149 10144
+ 10149 1
= 10150 10151
= 10144 1
* 17 612
* 5 10154
* 458 10155
* 112 783
* 17 10157
* 605 10158
= 10159 1
* 458 10154
* 5 10161
* 605 10157
* 17 10163
= 10164 70
= 10163 1
* 7160 612
* 10148 1
* 112 8449
= 10168 10169
spec 7744 458 7745
spec 10170 612 10171
* 7773 612
* 605 112
* 10174 783
* 1 783
= 10175 10176
= 8449 8346
spec 66 458 3793
spec 10178 17 10179
refl 10173
law 10181
subst 10177 7773 7160 10180 10182
= 1 10175
* 10174 1
* 605 347
= 10185 10186
* 8451 1
* 612 59
= 10188 10189
all 10190
spec 86 458 3793
spec 10191 17 10192
spec 10187 612 10193
subst 10184 10173 10161 10194 10182
subst 10166 10173 10167 10183 10195
subst 10166 10167 10128 10172 10196
refl 10162
law 10198
subst 10165 10161 10128 10197 10199
* 5 458
* 10201 10154
= 8440 8450
spec 7722 458 7723
spec 10203 10154 10204
* 458 5
* 10206 10154
* 8494 10157
* 1 10157
= 10208 10209
spec 10178 5 10179
refl 10207
law 10212
subst 10210 10206 10201 10211 10213
= 1 10208
* 8494 1
* 605 70
= 10216 10217
spec 10191 5 10192
spec 10218 10154 10219
subst 10215 10207 10156 10220 10213
subst 10160 10207 10202 10214 10221
subst 10160 10202 10162 10205 10222
subst 10160 10162 10129 10200 10223
* 612 3010
* 458 10225
* 783 3972
* 605 10227
= 10228 8449
= 10227 1
* 612 17
* 5 10231
* 783 112
* 17 10233
= 10234 70
* 783 1
= 10236 10176
spec 66 612 3793
spec 10237 17 10238
refl 10232
law 10240
subst 10235 10231 10154 10239 10241
* 8349 17
* 17 783
* 10244 1
* 17 10236
= 10245 10246
spec 7722 612 7723
spec 10247 17 10248
* 8451 17
* 783 17
* 10251 112
= 10252 3971
spec 10237 5 10238
refl 10250
law 10255
subst 10253 8451 8349 10254 10256
= 1 10252
* 10251 1
* 783 70
= 10259 10260
* 816 5
* 10262 1
* 816 59
= 10263 10264
all 10265
spec 86 612 3793
spec 10266 5 10267
spec 10261 17 10268
subst 10258 10250 10225 10269 10256
subst 10230 10250 10243 10257 10270
subst 10230 10243 10232 10249 10271
subst 10230 10232 10155 10242 10272
refl 10226
law 10274
subst 10229 10225 10155 10273 10275
* 10136 1
* 605 10236
= 10277 10278
spec 10191 612 10192
spec 10279 3010 10280
subst 10153 10226 10156 10276 10281
subst 10153 10156 10129 10224 10282
refl 10147
law 10284
subst 10152 10141 10129 10283 10285
+ 1 10144
= 10145 10287
= 10143 1
* 5 7773
* 17 10174
= 10291 70
refl 10290
law 10293
subst 10292 7773 7160 10180 10294
* 10201 17
spec 10203 17 10204
* 10206 17
* 8494 112
= 10299 3971
refl 10298
law 10301
subst 10300 10206 10201 10211 10302
= 1 10299
spec 10218 17 10219
subst 10304 10298 10140 10305 10302
subst 10289 10298 10296 10303 10306
subst 10289 10296 10290 10297 10307
subst 10289 10290 10126 10295 10308
refl 10142
law 10310
subst 10288 10140 10126 10309 10311
subst 10146 10147 10130 10286 10312
* 10137 1
+ 8449 10277
= 10314 10315
* 3882 1
+ 8454 59
= 10317 10318
all 10319
spec 80 458 3793
spec 10320 10127 10321
spec 10316 3010 10322
subst 10139 10142 10130 10313 10323
* 10134 69
* 10137 442
= 10326 10314
refl 10325
law 10328
subst 10327 69 3010 7732 10329
* 1 442
= 10131 10331
= 10092 1
* 458 8407
+ 51 783
* 605 10335
= 10336 1
* 458 51
+ 10338 10127
* 605 51
+ 10340 10136
+ 1 10136
= 10341 10342
spec 53 458 3793
refl 10339
law 10345
subst 10343 10338 458 10344 10346
* 605 325
+ 10340 8449
= 10348 10349
* 612 8
+ 8451 8454
= 10351 10352
all 10353
spec 74 458 3793
spec 10354 51 10355
spec 10350 612 10356
subst 10337 10339 10134 10347 10357
= 10092 8449
= 925 1
+ 1 783
= 3861 10361
spec 15 612 3793
spec 10362 51 10363
= 1 2272
= 2272 1
+ 783 0
s 10367
= 10368 193
add0 612
law 10370
refl 8316
law 10372
subst 10369 8315 612 10371 10373
addS 612 0
law 10375
subst 10366 8316 960 10374 10376
refl 2870
law 10378
subst 10365 2870 960 10377 10379
subst 10360 2870 8407 10364 10380
refl 10085
law 10382
subst 10359 960 8407 10381 10383
subst 10333 10334 10134 10358 10384
refl 10113
law 10386
subst 10332 10085 10134 10385 10387
subst 10133 10325 10135 10330 10388
subst 10133 10135 10130 10324 10389
subst 10132 10113 10130 10390 10387
+ 3010 10155
* 10392 458
+ 3972 10158
* 10394 605
= 10395 1
* 3010 458
* 10155 458
+ 10397 10398
* 3972 605
* 10158 605
+ 10400 10401
= 10402 1
+ 10126 10398
+ 10149 10401
= 10405 10151
= 10401 1
* 10154 458
* 5 10408
* 10157 605
* 17 10410
= 10411 70
= 10410 1
* 612 458
* 17 10414
* 783 605
* 112 10416
= 10417 347
spec 10237 458 10238
refl 10415
law 10420
subst 10418 10414 10127 10419 10421
* 10157 1
* 112 10236
= 10423 10424
spec 7744 612 7745
spec 10425 458 10426
subst 10413 10415 10128 10422 10427
refl 10409
law 10429
subst 10412 10408 10128 10428 10430
* 10158 1
* 17 10423
= 10432 10433
spec 7722 10154 7723
spec 10434 458 10435
subst 10407 10409 10129 10431 10436
refl 10404
law 10438
subst 10406 10398 10129 10437 10439
+ 1 10401
= 10402 10441
spec 7718 458 7724
refl 10399
law 10444
subst 10442 10397 10126 10443 10445
subst 10403 10404 10130 10440 10446
* 10394 1
+ 7716 10432
= 10448 10449
+ 9028 5
* 10451 1
* 9028 1
+ 10453 59
= 10452 10454
all 10455
spec 80 3010 3793
spec 10456 10155 10457
spec 10450 458 10458
subst 10396 10399 10130 10447 10459
= 10124 8346
= 10123 1
+ 17 10154
* 10463 5
+ 112 10157
* 10465 17
= 10466 1
* 10154 5
+ 69 10468
* 10157 17
+ 442 10470
= 10471 1
+ 3010 10468
+ 3972 10470
+ 3972 1
= 10474 10475
= 10470 1
* 17 8349
* 112 10244
= 10479 1
* 3010 612
spec 7718 612 7724
* 69 612
* 442 783
= 10484 10176
refl 10483
law 10486
subst 10485 69 3010 7732 10487
= 1 10484
spec 7739 612 7746
subst 10489 10483 10478 10490 10487
subst 10480 10483 10481 10488 10491
subst 10480 10481 10155 10482 10492
* 17 8451
* 112 10251
= 10495 347
refl 10494
law 10497
subst 10496 8451 8349 10254 10498
spec 10425 5 10426
subst 10477 10494 10478 10499 10500
subst 10477 10478 10155 10493 10501
refl 10473
law 10503
subst 10476 10468 10155 10502 10504
+ 1 10470
= 10471 10506
refl 10469
law 10508
subst 10507 69 3010 7732 10509
subst 10472 10473 10392 10505 10510
* 10465 1
+ 347 10423
= 10512 10513
spec 8483 10154 8484
spec 10514 5 10515
subst 10467 10469 10392 10511 10516
= 10123 8341
= 10117 1
* 8407 17
* 10335 112
= 10521 1
+ 8493 10231
+ 8496 10233
= 10524 1
+ 17 10231
+ 112 10233
= 10527 113
refl 10526
law 10529
subst 10528 10231 10154 10239 10530
+ 1 10233
= 10524 10532
refl 10523
law 10534
subst 10533 8493 17 8509 10535
subst 10525 10526 10463 10531 10536
* 10335 1
+ 55 10236
= 10538 10539
spec 8520 612 8521
spec 10540 17 10541
subst 10522 10523 10463 10537 10542
= 10117 3971
refl 10120
law 10545
subst 10544 960 8407 10381 10546
subst 10519 10520 10463 10543 10547
refl 10121
law 10549
subst 10518 10120 10463 10548 10550
subst 10462 10464 10392 10517 10551
refl 10122
law 10553
subst 10461 10121 10392 10552 10554
subst 10125 10393 10130 10460 10555
subst 10125 10130 10113 10391 10556
= 1 10124
* 1532 458
s 10559
+ 10560 1
= 10561 1610
imp 10562 89
all 10563
imp 10564 89
+ 1615 10559
= 17 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10565 10571
imp 10572 89
imp 10573 89
imp 1607 10574
imp 10575 89
imp 10576 89
imp 270 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
* 1497 605
s 10586
+ 10587 1
= 10588 1681
imp 10589 89
all 10590
imp 10591 89
+ 1686 10586
= 17 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 10592 10598
imp 10599 89
imp 10600 89
imp 1678 10601
imp 10602 89
imp 10603 89
imp 270 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
+ 960 127
= 10613 925
+ 1938 1
= 10615 925
imp 10616 89
all 10617
imp 10618 89
imp 10619 3983
= 6989 1065
imp 10621 89
all 10622
imp 10623 89
= 7909 1179
= 924 8019
imp 10626 89
all 10627
imp 10628 89
+ 8024 458
= 17 10630
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 10629 10635
imp 10636 89
imp 10637 89
imp 8016 10638
imp 10639 89
imp 10640 89
imp 270 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
* 59 816
= 10650 17
imp 10651 89
imp 1021 10652
imp 10653 89
imp 10654 89
imp 7945 10655
imp 10656 89
imp 10657 89
imp 10649 10658
imp 10659 89
imp 10660 89
imp 10625 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10624 10675
imp 10676 89
imp 10620 10677
imp 10678 89
+ 1608 1
= 10680 1065
imp 10681 89
all 10682
imp 10683 89
= 605 0
imp 10684 10685
= 7083 1532
imp 10687 89
all 10688
imp 10689 89
= 8008 1142
= 924 8129
imp 10692 89
all 10693
imp 10694 89
+ 8134 458
= 17 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10703 89
imp 8126 10704
imp 10705 89
imp 10706 89
imp 270 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
* 59 916
= 10716 17
imp 10717 89
imp 1021 10718
imp 10719 89
imp 10720 89
imp 8044 10721
imp 10722 89
imp 10723 89
imp 10715 10724
imp 10725 89
imp 10726 89
imp 10691 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10690 10741
imp 10742 89
imp 10686 10743
imp 10744 89
+ 925 458
= 10746 1065
* 1179 612
s 10748
+ 10749 1
= 10750 9285
imp 10751 89
all 10752
imp 10753 89
+ 9290 10748
= 17 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10754 10760
imp 10761 89
imp 10762 89
imp 9282 10763
imp 10764 89
imp 10765 89
imp 270 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
* 10117 1
* 10775 605
= 10776 10118
imp 10036 10777
imp 10612 10778
imp 10774 10779
imp 10747 10780
imp 10745 10781
+ 1679 1
= 10783 1532
imp 10784 89
all 10785
imp 10786 89
= 612 0
imp 10787 10788
= 7190 1497
imp 10790 89
all 10791
imp 10792 89
= 8118 4666
= 169 7492
imp 10795 89
all 10796
imp 10797 89
imp 10798 309
all 10799
all 10800
s 3649
* 10802 5
s 10803
= 924 10804
imp 10805 89
all 10806
imp 10807 89
* 1 10804
+ 10809 458
= 17 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10808 10815
imp 10816 89
imp 10817 89
imp 10801 10818
imp 10819 89
imp 10820 89
imp 270 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
* 59 1057
= 10830 17
imp 10831 89
imp 1021 10832
imp 10833 89
imp 10834 89
imp 8154 10835
imp 10836 89
imp 10837 89
imp 10829 10838
imp 10839 89
imp 10840 89
imp 10794 10841
imp 10842 89
imp 10843 89
all 10844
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
imp 10793 10855
imp 10856 89
imp 10789 10857
imp 10858 89
+ 1065 605
= 10860 1532
* 1142 783
s 10862
+ 10863 1
= 10864 7828
imp 10865 89
all 10866
imp 10867 89
+ 7833 10862
= 17 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10868 10874
imp 10875 89
imp 10876 89
imp 7825 10877
imp 10878 89
imp 10879 89
imp 270 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
= 6295 10559
imp 6254 10889
imp 9445 10890
imp 10888 10891
imp 10861 10892
imp 10859 10893
all 10894
+ 9283 1
= 10896 1497
imp 10897 89
all 10898
imp 10899 89
= 783 0
imp 10900 10901
= 7260 1179
imp 10903 89
all 10904
imp 10905 89
+ 4666 112
= 10907 3049
= 169 7603
imp 10909 89
all 10910
imp 10911 89
imp 10912 309
all 10913
all 10914
s 7404
* 10916 5
s 10917
= 924 10918
imp 10919 89
all 10920
imp 10921 89
* 1 10918
+ 10923 458
= 17 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10922 10929
imp 10930 89
imp 10931 89
imp 10915 10932
imp 10933 89
imp 10934 89
imp 270 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
= 655 10804
imp 10944 89
all 10945
imp 10946 89
+ 10809 127
= 17 10948
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10947 10953
imp 10954 89
imp 10955 89
imp 10801 10956
imp 10957 89
imp 10958 89
imp 270 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
* 59 1178
= 10968 17
imp 10969 89
imp 1021 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
imp 10975 89
imp 10943 10976
imp 10977 89
imp 10978 89
imp 10908 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10906 10993
imp 10994 89
imp 10902 10995
imp 10996 89
+ 1532 612
= 10998 1497
imp 6281 1208
imp 7853 11000
imp 9541 11001
imp 10999 11002
imp 10997 11003
all 11004
all 11005
+ 7826 1
= 11007 1179
imp 11008 89
all 11009
imp 11010 89
= 816 0
imp 11011 11012
= 7385 1142
imp 11014 89
all 11015
imp 11016 89
+ 3049 112
= 11018 3438
s 7484
= 169 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 309
all 11025
all 11026
s 7492
* 11028 5
s 11029
= 924 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 458
= 17 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
imp 11043 89
imp 11027 11044
imp 11045 89
imp 11046 89
imp 270 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
= 655 10918
imp 11056 89
all 11057
imp 11058 89
+ 10923 127
= 17 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11059 11065
imp 11066 89
imp 11067 89
imp 10915 11068
imp 11069 89
imp 11070 89
imp 270 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
* 59 1141
= 11080 17
imp 11081 89
imp 1021 11082
imp 11083 89
imp 11084 89
imp 11079 11085
imp 11086 89
imp 11087 89
imp 11055 11088
imp 11089 89
imp 11090 89
imp 11019 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11017 11105
imp 11106 89
imp 11013 11107
imp 11108 89
imp 1021 10651
imp 7945 11110
imp 10649 11111
imp 10625 11112
imp 11109 11113
all 11114
all 11115
all 11116
+ 7918 1
= 11118 1142
imp 11119 89
all 11120
imp 11121 89
imp 11122 1124
= 7471 4666
imp 11124 89
all 11125
imp 11126 89
+ 3438 112
= 11128 3649
s 7595
= 169 11130
imp 11131 89
all 11132
imp 11133 89
imp 11134 309
all 11135
all 11136
s 7603
* 11138 5
s 11139
= 924 11140
imp 11141 89
all 11142
imp 11143 89
* 1 11140
+ 11145 458
= 17 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11144 11151
imp 11152 89
imp 11153 89
imp 11137 11154
imp 11155 89
imp 11156 89
imp 270 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
= 655 11030
imp 11166 89
all 11167
imp 11168 89
+ 11035 127
= 17 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11169 11175
imp 11176 89
imp 11177 89
imp 11027 11178
imp 11179 89
imp 11180 89
imp 270 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 1212
imp 11190 89
imp 11191 89
imp 11165 11192
imp 11193 89
imp 11194 89
imp 11129 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11127 11209
imp 11210 89
imp 11123 11211
imp 11212 89
imp 8044 1465
imp 10715 11214
imp 10691 11215
imp 11213 11216
all 11217
all 11218
all 11219
all 11220
+ 8017 1
= 11222 605
imp 11223 89
all 11224
imp 11225 89
imp 11226 1124
= 1126 3049
imp 11228 89
all 11229
imp 11230 89
= 1131 7404
v n23
s 11233
= 169 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 309
all 11239
all 11240
s 11020
* 11242 5
s 11243
= 924 11244
imp 11245 89
all 11246
imp 11247 89
* 1 11244
+ 11249 458
= 17 11250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11248 11255
imp 11256 89
imp 11257 89
imp 11241 11258
imp 11259 89
imp 11260 89
imp 270 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 1215
imp 11270 89
imp 11271 89
imp 11232 11272
imp 11273 89
imp 11274 89
all 11275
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
imp 11231 11286
imp 11287 89
imp 11227 11288
imp 11289 89
= 1055 4666
imp 10829 1466
imp 11291 11292
imp 11290 11293
all 11294
all 11295
all 11296
all 11297
all 11298
spec 1475 925 3793
spec 11299 960 11300
spec 11221 458 11301
spec 11117 127 11302
spec 11006 10117 11303
spec 10895 10120 11304
spec 10782 5 11305
mp 10679 11306 3793
= 10746 1
s 9606
+ 783 458
s 11310
= 11311 193
refl 11309
law 11313
subst 11312 9606 783 3793 11314
+ 127 612
+ 51 11316
= 1 11311
= 11311 1
+ 11316 51
+ 458 783
+ 11321 51
= 11322 1
+ 127 8407
+ 458 325
+ 51 2245
= 11325 11326
+ 605 8
+ 5 1126
= 11328 11329
all 11330
spec 34 127 3793
spec 11331 51 11332
spec 11327 612 11333
+ 127 2870
+ 458 2272
= 11336 2245
refl 11335
law 11338
subst 11337 2870 8407 10364 11339
+ 11321 1
+ 458 3861
= 11341 11342
+ 605 5
+ 11344 1
= 11345 11328
all 11346
spec 23 127 3793
spec 11347 612 11348
spec 11343 51 11349
subst 11323 11335 11324 11340 11350
subst 11323 11324 11317 11334 11351
s 11316
= 1 11322
+ 11316 0
s 11355
+ 11321 0
s 11357
= 11358 193
add0 11316
law 11360
refl 11356
law 11362
subst 11359 11355 11316 11361 11363
addS 11316 0
law 11365
subst 11323 11356 11353 11364 11366
refl 11320
law 11368
subst 11354 11320 11353 11367 11369
spec 10362 127 10363
subst 11312 9606 11316 11371 11314
subst 11319 11353 11320 11370 11372
subst 11319 11320 11317 11352 11373
subst 11318 11309 11317 11374 11314
+ 8407 127
+ 10335 458
= 11377 1
+ 51 9606
+ 51 11310
= 11380 325
refl 11379
law 11382
subst 11381 9606 11316 11371 11383
+ 10335 1
+ 51 3861
= 11385 11386
spec 5621 612 5622
spec 11387 127 11388
subst 11378 11379 11317 11384 11389
+ 1 458
= 10746 11391
refl 10613
law 11393
subst 11392 960 8407 10381 11394
subst 11308 11376 11317 11390 11395
subst 11308 11317 11309 11375 11396
subst 11308 11309 925 11315 11397
mp 10614 11307 11398
= 6206 1499
imp 11400 89
all 11401
imp 11402 89
+ 1504 605
= 17 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11403 11409
imp 11410 89
imp 11411 89
imp 1496 11412
imp 11413 89
imp 11414 89
imp 270 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
= 758 1181
imp 11424 89
all 11425
imp 11426 89
+ 1186 112
= 17 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 89
imp 1177 11436
imp 11437 89
imp 11438 89
imp 270 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
* 1179 112
s 11448
+ 11449 1
= 11450 9285
imp 11451 89
all 11452
imp 11453 89
+ 9290 11448
= 17 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 9282 11463
imp 11464 89
imp 11465 89
imp 270 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11447 11474
spec 906 783 3793
spec 11475 112 11476
mp 11423 11477 3793
mp 10612 11399 11478
= 758 1499
imp 11480 89
all 11481
imp 11482 89
+ 1504 112
= 17 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11483 11489
imp 11490 89
imp 11491 89
imp 1496 11492
imp 11493 89
imp 11494 89
imp 270 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
* 1497 112
s 11504
+ 11505 1
= 11506 1681
imp 11507 89
all 11508
imp 11509 89
+ 1686 11504
= 17 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11510 11516
imp 11517 89
imp 11518 89
imp 1678 11519
imp 11520 89
imp 11521 89
imp 270 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11503 11530
spec 906 612 3793
spec 11531 17 11532
mp 1813 11533 3793
mp 10585 11479 11534
mp 987 11535 3793
subst 10558 10122 10117 11536 10554
subst 10119 10122 10113 10557 11537
* 1065 1
= 10115 11539
= 9606 783
imp 7357 10685
imp 4693 10721
imp 11543 89
imp 11544 89
imp 7116 11545
imp 11546 89
imp 11547 89
imp 7359 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 3881 11562
imp 11563 89
imp 11542 11564
imp 11565 89
imp 7194 10788
imp 3076 10835
imp 11568 89
imp 11569 89
imp 7224 11570
imp 11571 89
imp 11572 89
imp 7200 11573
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
imp 11584 89
all 11585
imp 11586 89
imp 7199 11587
imp 11588 89
imp 11567 11589
imp 11590 89
= 11310 816
= 1119 1181
imp 11593 89
all 11594
imp 11595 89
+ 1186 612
= 17 11597
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
imp 11596 11602
imp 11603 89
imp 11604 89
imp 1177 11605
imp 11606 89
imp 11607 89
imp 270 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
* 347 612
= 11617 127
imp 10036 11618
imp 11423 11619
imp 11616 11620
imp 11592 11621
imp 11591 11622
imp 7264 10901
imp 3465 10973
imp 11625 89
imp 11626 89
imp 7294 11627
imp 11628 89
imp 11629 89
imp 7270 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 7269 11644
imp 11645 89
imp 11624 11646
imp 11647 89
+ 816 605
= 11649 916
= 6989 1144
imp 11651 89
all 11652
imp 11653 89
+ 1149 783
= 17 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11654 11660
imp 11661 89
imp 11662 89
imp 1140 11663
imp 11664 89
imp 11665 89
imp 270 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
= 1207 458
imp 6254 11675
imp 1206 11676
imp 11674 11677
imp 11650 11678
imp 11648 11679
all 11680
imp 7389 11012
imp 3676 11085
imp 11683 89
imp 11684 89
imp 7431 11685
imp 11686 89
imp 11687 89
imp 7395 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 7394 11702
imp 11703 89
imp 11682 11704
imp 11705 89
+ 916 612
= 11707 1057
imp 6281 10651
imp 2612 11709
imp 7023 11710
imp 11708 11711
imp 11706 11712
all 11713
all 11714
= 916 0
imp 7475 11716
* 59 1170
= 11718 17
imp 11719 89
imp 1021 11720
imp 11721 89
imp 11722 89
imp 7543 11723
imp 11724 89
imp 11725 89
imp 7519 11726
imp 11727 89
imp 11728 89
imp 7483 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 7481 11743
imp 11744 89
imp 11717 11745
imp 11746 89
imp 1021 10717
imp 4693 11748
imp 7116 11749
imp 7359 11750
imp 11747 11751
all 11752
all 11753
all 11754
= 7584 1141
imp 11756 89
all 11757
imp 11758 89
imp 11759 1124
+ 1141 1
= 11761 1170
imp 11762 89
all 11763
imp 11764 89
+ 3333 112
= 11766 3041
= 655 7494
imp 11768 89
all 11769
imp 11770 89
+ 7499 127
= 17 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 11771 11777
imp 11778 89
imp 11779 89
imp 7491 11780
imp 11781 89
imp 11782 89
imp 270 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 1212
imp 11792 89
imp 11793 89
imp 7630 11794
imp 11795 89
imp 11796 89
imp 11767 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11765 11811
imp 11812 89
imp 11760 11813
imp 11814 89
imp 3076 1465
imp 7224 11816
imp 7200 11817
imp 11815 11818
all 11819
all 11820
all 11821
all 11822
+ 3049 1
= 11824 605
imp 11825 89
all 11826
imp 11827 89
imp 11828 1124
= 1126 1133
imp 11830 89
all 11831
imp 11832 89
= 1131 3324
= 169 11233
imp 11835 89
all 11836
imp 11837 89
imp 11838 309
all 11839
all 11840
* 11020 5
s 11842
= 924 11843
imp 11844 89
all 11845
imp 11846 89
* 1 11843
+ 11848 458
= 17 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11847 11854
imp 11855 89
imp 11856 89
imp 11841 11857
imp 11858 89
imp 11859 89
imp 270 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 1215
imp 11869 89
imp 11870 89
imp 11834 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11833 11885
imp 11886 89
imp 11829 11887
imp 11888 89
= 1055 1170
imp 7294 1466
imp 11890 11891
imp 11889 11892
all 11893
all 11894
all 11895
all 11896
all 11897
spec 1475 783 3793
spec 11898 612 11899
spec 11823 605 11900
spec 11755 127 11901
spec 11715 112 11902
spec 11681 17 11903
spec 11623 5 11904
mp 11566 11905 3793
mp 11541 11906 3793
mp 11423 11907 3793
mp 1813 11908 3793
mp 987 11909 3793
refl 10112
law 11911
subst 11540 10111 112 11910 11912
subst 10116 10117 10113 11538 11913
* 5 8342
* 17 10136
* 5 11916
+ 11915 11917
= 1 10115
* 10335 11915
+ 51 816
* 17 8436
* 11921 11922
= 11923 1
* 51 11915
* 783 11915
+ 11925 11926
* 51 11922
* 816 11922
+ 11928 11929
= 11930 1
+ 11915 11926
+ 11922 11929
+ 11922 1
= 11933 11934
= 11929 1
* 783 8342
* 5 11937
* 816 8436
* 17 11939
= 11940 70
= 11939 1
* 17 10416
* 816 612
* 112 11944
= 11945 347
* 816 1
* 1 816
= 11947 11948
spec 66 783 3793
spec 11949 605 11950
refl 11943
law 11952
subst 11946 10416 10136 11951 11953
* 10244 605
* 112 816
* 11956 1
* 112 11947
= 11957 11958
spec 7744 783 7745
spec 11959 605 11960
* 10251 605
* 816 112
* 11963 612
= 11964 8373
spec 11949 17 11950
refl 11962
law 11967
subst 11965 10251 10244 11966 11968
= 1 11964
* 11963 1
* 816 347
= 11971 11972
* 916 5
* 11974 1
* 916 59
= 11975 11976
all 11977
spec 86 783 3793
spec 11978 17 11979
spec 11973 605 11980
subst 11970 11962 11937 11981 11968
subst 11942 11962 11955 11969 11982
subst 11942 11955 11943 11961 11983
subst 11942 11943 11916 11954 11984
refl 11938
law 11986
subst 11941 11937 11916 11985 11987
* 5 783
* 11989 8342
* 17 816
* 11991 1
* 17 11947
= 11992 11993
spec 7722 783 7723
spec 11994 8342 11995
* 783 5
* 11997 8342
* 816 17
* 11999 8436
* 1 8436
= 12000 12001
spec 11949 5 11950
refl 11998
law 12004
subst 12002 11997 11989 12003 12005
= 1 12000
* 11999 1
* 816 70
= 12008 12009
spec 11978 5 11979
spec 12010 8342 12011
subst 12007 11998 11926 12012 12005
subst 11936 11998 11990 12006 12013
subst 11936 11990 11938 11996 12014
subst 11936 11938 11917 11988 12015
refl 11932
law 12017
subst 11935 11926 11917 12016 12018
+ 1 11929
= 11930 12020
spec 56 11915 3793
refl 11927
law 12023
subst 12021 11925 11915 12022 12024
subst 11931 11932 11918 12019 12025
* 11921 1
+ 55 11947
= 12027 12028
spec 8520 783 8521
spec 12029 11915 12030
subst 11924 11927 11918 12026 12031
* 10335 10111
* 11921 10114
= 12034 12027
= 10114 1
* 3010 605
spec 7718 605 7724
= 10114 8373
refl 10111
law 12040
subst 12039 69 3010 7732 12041
subst 12036 12037 11915 12038 12042
refl 12033
law 12044
subst 12035 10111 11915 12043 12045
* 1 10114
= 10115 12047
= 1065 1
+ 1 816
= 3034 12050
spec 15 783 3793
spec 12051 51 12052
= 1 2312
= 2312 1
+ 816 0
s 12056
= 12057 193
add0 783
law 12059
refl 10368
law 12061
subst 12058 10367 783 12060 12062
addS 783 0
law 12064
subst 12055 10368 925 12063 12065
refl 2272
law 12067
subst 12054 2272 925 12066 12068
subst 12049 2272 10335 12053 12069
subst 12048 925 10335 12070 11912
subst 10116 12033 11920 12046 12071
subst 10116 11920 11918 12032 12072
subst 11919 10112 11918 12073 11912
* 10137 3010
* 612 816
+ 612 12076
* 12077 3972
= 12078 1
* 605 3010
* 10136 3010
+ 12080 12081
* 612 3972
* 12076 3972
+ 12083 12084
= 12085 1
+ 11915 12081
+ 11922 12084
= 12088 11934
= 12084 1
* 5 10244
* 605 12091
* 17 11956
* 612 12093
= 12094 1
* 605 10244
* 5 12096
* 612 11956
* 17 12098
= 12099 70
= 12098 1
* 8342 783
spec 8463 783 8464
* 8494 783
* 8497 816
= 12105 11948
refl 12104
law 12107
subst 12106 8494 8342 8503 12108
= 1 12105
* 8497 1
* 612 347
= 12111 12112
* 11997 1
* 783 59
= 12114 12115
all 12116
spec 86 605 3793
spec 12117 17 12118
spec 12113 783 12119
subst 12110 12104 12096 12120 12108
subst 12101 12104 12102 12109 12121
subst 12101 12102 11916 12103 12122
refl 12097
law 12124
subst 12100 12096 11916 12123 12125
* 5 605
* 12127 10244
* 10154 1
* 17 8454
= 12129 12130
spec 7722 605 7723
spec 12131 10244 12132
* 7784 10244
* 10231 11956
* 1 11956
= 12135 12136
spec 8455 5 8456
refl 12134
law 12139
subst 12137 7784 12127 12138 12140
= 1 12135
* 10231 1
* 612 70
= 12143 12144
spec 12117 5 12118
spec 12145 10244 12146
subst 12142 12134 12092 12147 12140
subst 12095 12134 12128 12141 12148
subst 12095 12128 12097 12133 12149
subst 12095 12097 11917 12126 12150
* 783 3010
* 605 12152
* 816 3972
* 612 12154
= 12155 8454
= 12154 1
* 5 10251
* 17 11963
= 12159 70
refl 12158
law 12161
subst 12160 10251 10244 11966 12162
* 11989 17
spec 11994 17 11995
* 11997 17
* 11999 112
= 12167 3971
refl 12166
law 12169
subst 12168 11997 11989 12003 12170
= 1 12167
spec 12010 17 12011
subst 12172 12166 12152 12173 12170
subst 12157 12166 12164 12171 12174
subst 12157 12164 12158 12165 12175
subst 12157 12158 12091 12163 12176
refl 12153
law 12178
subst 12156 12152 12091 12177 12179
* 12076 1
* 612 11947
= 12181 12182
spec 12117 783 12118
spec 12183 3010 12184
subst 12090 12153 12092 12180 12185
subst 12090 12092 11917 12151 12186
refl 12087
law 12188
subst 12089 12081 11917 12187 12189
+ 1 12084
= 12085 12191
= 12083 1
* 5 8494
* 17 8497
= 12195 70
refl 12194
law 12197
subst 12196 8494 8342 8503 12198
* 12127 17
spec 12131 17 12132
* 7784 17
* 10231 112
= 12203 3971
refl 12202
law 12205
subst 12204 7784 12127 12138 12206
= 1 12203
spec 12145 17 12146
subst 12208 12202 12080 12209 12206
subst 12193 12202 12200 12207 12210
subst 12193 12200 12194 12201 12211
subst 12193 12194 11915 12199 12212
refl 12082
law 12214
subst 12192 12080 11915 12213 12215
subst 12086 12087 11918 12190 12216
* 12077 1
+ 8454 12181
= 12218 12219
+ 783 5
* 12221 1
+ 10236 59
= 12222 12223
all 12224
spec 80 605 3793
spec 12225 10136 12226
spec 12220 3010 12227
subst 12079 12082 11918 12217 12228
* 10137 69
* 12077 442
= 12231 12218
refl 12230
law 12233
subst 12232 69 3010 7732 12234
= 10109 10331
= 10090 1
* 10335 605
* 11921 612
= 12239 1
* 51 605
+ 12241 10416
* 51 612
+ 12243 11944
= 12244 1
+ 605 10416
+ 612 11944
= 12247 2582
refl 12246
law 12249
subst 12248 10416 10136 11951 12250
+ 1 11944
= 12244 12252
spec 56 605 3793
refl 12242
law 12255
subst 12253 12241 605 12254 12256
subst 12245 12246 10137 12251 12257
spec 12029 605 12030
subst 12240 12242 10137 12258 12259
= 10090 8373
refl 10084
law 12262
subst 12261 925 10335 12070 12263
subst 12237 12238 10137 12260 12264
* 10084 69
refl 12266
law 12267
subst 12236 10084 10137 12265 12268
subst 10110 12230 12075 12235 12269
subst 10110 12075 11918 12229 12270
subst 10110 11918 10112 12074 12271
subst 10110 10112 10113 11914 12272
subst 10108 69 193 3793 12273
mp 10089 10105 12274
mp 10086 3793 12275
intro 12276
gen 12277
mp 10048 10083 12278
intro 12279
dne 12280
mp 10045 3793 12281
intro 12282
gen 12283
mp 5723 5724 12284
intro 12285
dne 12286
mp 10042 3793 12287
intro 12288
gen 12289
mp 10038 10039 12290
intro 12291
dne 12292
mp 10040 3793 12293
intro 12294
gen 12295
mp 10038 10039 12296
intro 12297
dne 12298
mp 10012 3793 12299
intro 12300
gen 12301
mp 233 10011 12302
intro 12303
dne 12304
mp 2180 3793 12305
intro 12306
= 664 2254
imp 2146 191
imp 1482 12309
= 6206 17
imp 12311 89
all 12312
imp 12313 89
imp 12314 191
= 25 605
imp 12316 89
all 12317
imp 12318 89
= 1055 816
imp 9241 1756
imp 12321 89
imp 12322 89
imp 12320 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12319 12337
imp 12338 89
imp 12315 12339
imp 12340 89
imp 12341 191
imp 12314 12342
all 12343
spec 1781 112 3793
spec 12344 17 12345
spec 12310 5 12346
mp 1786 12347 3793
mp 1861 12348 3793
subst 6205 5 0 12349 6291
* 654 0
* 1 392
= 12351 12352
imp 1669 191
imp 1706 1642
imp 12355 89
imp 12356 89
imp 1671 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 660 12371
imp 12372 89
imp 12354 12373
imp 12374 89
imp 12375 191
imp 1669 12376
= 9264 17
imp 12378 89
all 12379
imp 12380 89
imp 12381 191
= 25 866
imp 12383 89
all 12384
imp 12385 89
= 1055 1065
imp 9310 1756
imp 12388 89
imp 12389 89
imp 12387 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12386 12404
imp 12405 89
imp 12382 12406
imp 12407 89
imp 12408 191
imp 12381 12409
all 12410
spec 1781 392 3793
spec 12411 168 12412
spec 12377 1 12413
= 1665 6
imp 12415 89
all 12416
imp 12417 89
imp 10002 12418
spec 175 392 3793
spec 12419 17 12420
mp 1786 12421 3793
mp 1994 12414 12422
mp 2177 12423 3793
subst 3011 1 0 12424 3969
= 12351 1
* 0 168
= 1 9975
= 9975 1
* 0 5233
spec 49 5233 3793
= 9975 48
= 392 1
= 1 3834
= 3834 1
= 5632 193
add0 17
law 12437
refl 3947
law 12439
subst 12436 3946 17 12438 12440
addS 17 0
law 12442
subst 12435 3947 168 12441 12443
refl 3934
law 12445
subst 12434 3934 168 12444 12446
subst 12433 3934 5233 5261 12447
refl 12427
law 12449
subst 12432 168 5233 12448 12450
subst 12429 12430 0 12431 12451
subst 12428 12427 0 12452 12450
* 5235 0
mul0 5235
law 12455
* 1 0
= 12351 12457
* 392 0
refl 12459
law 12460
subst 12458 392 5235 5647 12461
subst 12426 12454 0 12456 12462
subst 12426 0 12427 12453 12463
subst 12353 0 1 12425 12464
subst 12308 0 5 12350 12465
mp 2180 3793 12466
intro 12467
mp 9998 12307 12468
intro 12469
dne 12470
intro 12471
intro 12472
gen 12473
gen 12474
gen 12475
gen 12476
mp 2186 9997 12477
intro 12478
imp 1123 2187
imp 1206 2194
imp 12481 89
imp 12482 89
imp 1169 12483
imp 12484 89
imp 12485 89
imp 1132 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 1130 12500
imp 12501 89
imp 12480 12502
imp 12503 89
imp 7166 191
imp 7023 4481
imp 12506 89
imp 12507 89
imp 7168 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 3857 12522
imp 12523 89
imp 12505 12524
imp 12525 89
imp 12526 104
imp 7189 12527
imp 7357 237
imp 7116 5435
imp 12530 89
imp 12531 89
imp 7359 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 3881 12546
imp 12547 89
imp 12529 12548
imp 12549 89
imp 7380 104
imp 12550 12551
all 12552
= 7190 112
imp 12554 89
all 12555
imp 12556 89
imp 12557 237
= 1788 1141
imp 7224 1840
imp 12560 89
imp 12561 89
imp 12559 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 3904 12576
imp 12577 89
imp 12558 12578
imp 12579 89
imp 12557 191
imp 7224 1865
imp 12582 89
imp 12583 89
imp 12559 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 3904 12598
imp 12599 89
imp 12581 12600
imp 12601 89
imp 12602 104
imp 12580 12603
all 12604
all 12605
spec 1891 605 3793
spec 12606 458 12607
spec 12553 1 12608
spec 12528 17 12609
mp 2084 12610 3793
mp 12504 12611 3793
subst 3011 1 17 12612 3969
subst 6293 17 1 12613 6405
subst 6204 112 5 6292 12614
subst 3988 59 442 12615 3793
intro 12616
mp 2087 3793 6412
intro 12618
dne 12619
mp 2085 12617 12620
intro 12621
mp 2084 3793 3793
intro 12623
intro 12624
mp 2087 3793 12625
intro 12626
dne 12627
mp 2084 12622 12628
intro 12629
mp 2088 3793 3793
intro 12631
intro 12632
mp 2090 3793 12633
intro 12634
dne 12635
mp 2088 12630 12636
intro 12637
mp 2090 3793 6436
intro 12639
dne 12640
mp 1116 12638 12641
intro 12642
mp 2091 12643 3793
mp 6202 3793 12644
intro 12645
gen 12646
mp 2093 3793 12647
intro 12648
dne 12649
mp 6201 3793 12650
intro 12651
gen 12652
mp 2096 3793 12653
intro 12654
dne 12655
intro 12656
intro 12657
intro 12658
gen 12659
gen 12660
gen 12661
gen 12662
gen 12663
mp 2155 12479 12664
intro 12665
s 392
+ 12667 1
= 12668 17
imp 12669 89
all 12670
imp 12671 89
imp 12672 191
= 25 392
imp 12674 89
all 12675
imp 12676 89
= 1055 866
= 924 1940
imp 12679 89
all 12680
imp 12681 89
+ 1945 458
= 17 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12682 12688
imp 12689 89
imp 12690 89
imp 1937 12691
imp 12692 89
imp 12693 89
imp 270 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 12702 1756
imp 12703 89
imp 12704 89
imp 12678 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12677 12719
imp 12720 89
imp 12673 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
all 12726
imp 2058 12727
all 12728
imp 334 191
= 25 0
imp 12731 89
all 12732
imp 12733 89
= 1055 0
= 924 257
imp 12736 89
all 12737
imp 12738 89
+ 262 458
= 17 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12739 12745
imp 12746 89
imp 12747 89
imp 312 12748
imp 12749 89
imp 12750 89
imp 270 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 1756
imp 12760 89
imp 12761 89
imp 12735 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12734 12776
imp 12777 89
imp 12730 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
all 12783
ind 2058
imp 338 912
imp 216 89
all 12787
imp 12788 89
= 914 0
imp 12759 1030
imp 12791 89
imp 12792 89
imp 12790 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12789 12807
imp 12808 89
imp 12786 12809
imp 12810 89
spec 12781 0 3793
imp 338 12811
spec 1053 0 3793
spec 12813 1 12814
imp 10054 338
imp 97 12816
spec 210 0 3793
spec 12817 1 12818
spec 97 1 3793
mp 97 12819 12820
subst 191 0 1 3793 6945
mp 191 3793 12822
intro 12823
mp 10054 12821 12824
mp 338 12815 12825
mp 12811 12812 12826
intro 12827
mp 12783 3793 12828
intro 12829
imp 338 1253
imp 12759 1897
imp 12832 89
imp 12833 89
imp 12790 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12789 12848
imp 12849 89
imp 12831 12850
imp 12851 89
spec 12781 51 3793
subst 3011 1 0 3793 3969
spec 1334 0 3793
subst 12852 0 1 12854 12855
mp 12852 12853 12856
intro 12857
mp 12783 3793 12858
intro 12859
mp 192 12830 12860
intro 12861
dne 12862
gen 12863
mp 12784 12785 12864
spec 198 1 3793
mp 192 12866 3793
= 1990 112
imp 12868 89
all 12869
imp 12870 89
imp 12871 191
= 113 654
imp 12873 89
all 12874
imp 12875 89
= 1788 960
imp 2024 1865
imp 12878 89
imp 12879 89
imp 12877 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12876 12894
imp 12895 89
imp 12872 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
= 655 17
imp 12902 89
all 12903
imp 12904 89
imp 12905 191
= 25 127
imp 12907 89
all 12908
imp 12909 89
= 1055 612
imp 1813 1756
imp 12912 89
imp 12913 89
imp 12911 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12910 12928
imp 12929 89
imp 12906 12930
imp 12931 89
imp 12932 89
all 12933
= 924 17
imp 12935 89
all 12936
imp 12937 89
imp 12938 191
= 1055 783
imp 1524 1756
imp 12941 89
imp 12942 89
imp 12940 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 5670 12957
imp 12958 89
imp 12939 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
spec 12964 1 3793
= 1665 127
imp 12966 89
all 12967
imp 12968 89
imp 12969 191
= 128 656
imp 12971 89
all 12972
imp 12973 89
= 1488 925
imp 1706 2125
imp 12976 89
imp 12977 89
imp 12975 12978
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
imp 12989 89
all 12990
imp 12991 89
imp 12974 12992
imp 12993 89
imp 12970 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
= 924 392
imp 13000 89
all 13001
imp 13002 89
imp 13003 191
= 1929 783
imp 1524 1968
imp 13006 89
imp 13007 89
imp 13005 13008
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
imp 13019 89
all 13020
imp 13021 89
imp 2811 13022
imp 13023 89
imp 13004 13024
imp 13025 89
imp 13026 89
all 13027
imp 12341 89
all 13029
imp 13030 89
spec 13031 6 3793
= 9264 458
imp 13033 89
all 13034
imp 13035 89
imp 13036 191
= 2245 866
imp 13038 89
all 13039
imp 13040 89
= 2678 1065
imp 9310 2820
imp 13043 89
imp 13044 89
imp 13042 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13041 13059
imp 13060 89
imp 13037 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 12969 216
imp 1559 1713
imp 13068 89
imp 13069 89
imp 1706 13070
imp 13071 89
imp 13072 89
imp 12975 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 12974 13087
imp 13088 89
imp 13067 13089
imp 13090 89
spec 13064 8 3793
= 9264 5
imp 13093 89
all 13094
imp 13095 89
imp 13096 9176
= 8 866
imp 13098 89
all 13099
imp 13100 89
= 914 1065
imp 987 9183
imp 13103 89
imp 13104 89
imp 9310 13105
imp 13106 89
imp 13107 89
imp 13102 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13101 13122
imp 13123 89
imp 13097 13124
imp 13125 89
subst 3837 112 168 3793 3932
= 924 112
imp 13128 89
all 13129
imp 13130 89
imp 13131 237
= 113 458
imp 13133 89
all 13134
imp 13135 89
= 1788 783
imp 1524 1840
imp 13138 89
imp 13139 89
imp 13137 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13136 13154
imp 13155 89
imp 13132 13156
imp 13157 89
= 6206 127
imp 13159 89
all 13160
imp 13161 89
imp 13162 2187
= 128 605
imp 13164 89
all 13165
imp 13166 89
= 1488 816
imp 9241 2197
imp 13169 89
imp 13170 89
imp 13168 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13167 13185
imp 13186 89
imp 13163 13187
imp 13188 89
= 6206 654
imp 13190 89
all 13191
imp 13192 89
imp 13193 191
= 1599 816
imp 9241 1642
imp 13196 89
imp 13197 89
imp 13195 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 5728 13212
imp 13213 89
imp 13194 13214
imp 13215 89
= 9264 654
imp 13217 89
all 13218
imp 13219 89
imp 13220 12731
= 655 866
imp 13222 89
all 13223
imp 13224 89
= 1599 1065
* 59 3858
= 13227 17
imp 13228 89
imp 1021 13229
imp 13230 89
imp 13231 89
imp 1635 13232
imp 13233 89
imp 13234 89
imp 9310 13235
imp 13236 89
imp 13237 89
imp 13226 13238
imp 13239 89
imp 13240 89
all 13241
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
imp 13225 13252
imp 13253 89
imp 13221 13254
imp 13255 89
imp 13216 13256
imp 13189 13257
= 1119 458
imp 13259 89
all 13260
imp 13261 89
imp 13262 237
= 2245 612
imp 13264 89
all 13265
imp 13266 89
= 2678 916
imp 1169 2706
imp 13269 89
imp 13270 89
imp 13268 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13267 13285
imp 13286 89
imp 13263 13287
imp 13288 89
= 1119 656
imp 13290 89
all 13291
imp 13292 89
imp 13293 191
= 9274 916
imp 1169 9337
imp 13296 89
imp 13297 89
imp 13295 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 5798 13312
imp 13313 89
imp 13294 13314
imp 13315 89
= 9386 656
imp 13317 89
all 13318
imp 13319 89
imp 13320 216
= 924 960
imp 13322 89
all 13323
imp 13324 89
= 9274 1532
imp 9334 1713
imp 13327 89
imp 13328 89
imp 9421 13329
imp 13330 89
imp 13331 89
imp 13326 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13325 13346
imp 13347 89
imp 13321 13348
imp 13349 89
imp 13316 13350
imp 13289 13351
all 13352
spec 9754 17 9755
spec 13353 5 13354
spec 13258 1 13355
mp 13158 13356 3793
mp 13026 13357 3793
subst 13126 168 112 13127 13358
mp 13091 13092 13359
intro 13360
mp 13066 3793 13361
intro 13362
gen 13363
mp 13028 13032 13364
intro 13365
dne 13366
mp 12999 3793 13367
intro 13368
gen 13369
mp 12934 12965 13370
intro 13371
dne 13372
mp 12901 3793 13373
intro 13374
gen 13375
mp 196 12867 13376
intro 13377
dne 13378
mp 12726 3793 13379
intro 13380
+ 293 1
= 13382 5
imp 13383 89
all 13384
imp 13385 89
imp 13386 1253
= 8 168
imp 13388 89
all 13389
imp 13390 89
= 914 656
= 169 1532
imp 13393 89
all 13394
imp 13395 89
imp 13396 309
all 13397
all 13398
* 9506 5
s 13400
= 924 13401
imp 13402 89
all 13403
imp 13404 89
* 1 13401
+ 13406 458
= 17 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 13405 13412
imp 13413 89
imp 13414 89
imp 13399 13415
imp 13416 89
imp 13417 89
imp 270 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 1897
imp 13427 89
imp 13428 89
imp 13392 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13391 13443
imp 13444 89
imp 13387 13445
imp 13446 89
spec 12724 51 3793
= 12668 5
imp 13449 89
all 13450
imp 13451 89
imp 13452 1253
= 8 392
imp 13454 89
all 13455
imp 13456 89
= 914 866
imp 12702 1897
imp 13459 89
imp 13460 89
imp 13458 13461
imp 13462 89
imp 13463 89
all 13464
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
imp 13457 13475
imp 13476 89
imp 13453 13477
imp 13478 89
spec 1334 6 3793
subst 13479 0 1 12854 13480
mp 13447 13448 13481
intro 13482
mp 12726 3793 13483
intro 13484
mp 192 13381 13485
intro 13486
dne 13487
gen 13488
intro 13489
gen 13490
mp 12729 12865 13491
mp 2059 12666 13492
intro 13493
= 112 17
imp 13495 89
= 17 112
imp 13497 89
imp 6513 89
= 655 5
imp 13500 89
all 13501
imp 13502 89
imp 13499 13503
imp 728 13504
spec 210 17 3793
spec 13505 112 13506
mp 234 13507 10011
subst 9870 17 112 3793 9935
mp 13495 3793 13509
intro 13510
mp 13498 13508 13511
+ 654 5
= 13513 458
imp 13514 9638
+ 656 17
= 13516 605
imp 13517 9696
all 13518
= 5569 612
= 9507 960
imp 13521 89
all 13522
imp 13523 89
imp 13524 216
= 1119 925
imp 13526 89
all 13527
imp 13528 89
= 7817 1497
imp 7853 1713
imp 13531 89
imp 13532 89
imp 9541 13533
imp 13534 89
imp 13535 89
imp 13530 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13529 13550
imp 13551 89
imp 13525 13552
imp 13553 89
imp 7877 13554
imp 7189 13555
imp 13520 13556
all 13557
all 13558
= 1477 783
= 7083 127
imp 13561 89
all 13562
imp 13563 89
imp 13564 237
= 128 816
imp 13566 89
all 13567
imp 13568 89
= 1488 1178
imp 7116 1568
imp 13571 89
imp 13572 89
imp 13570 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 13569 13587
imp 13588 89
imp 13565 13589
imp 13590 89
= 7083 654
imp 13592 89
all 13593
imp 13594 89
imp 13595 191
= 655 816
imp 13597 89
all 13598
imp 13599 89
= 1599 1178
imp 7116 1642
imp 13602 89
imp 13603 89
imp 13601 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13600 13618
imp 13619 89
imp 13596 13620
imp 13621 89
= 10615 654
imp 13623 89
all 13624
imp 13625 89
imp 13626 216
= 655 1065
imp 13628 89
all 13629
imp 13630 89
= 1599 1179
imp 10649 1716
imp 13633 89
imp 13634 89
imp 13632 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13631 13649
imp 13650 89
imp 13627 13651
imp 13652 89
imp 13622 13653
imp 13591 13654
imp 13560 13655
all 13656
all 13657
all 13658
spec 1744 127 3793
spec 13659 112 13660
spec 13559 1 13661
spec 13519 17 13662
spec 13515 5 13663
mp 1925 13664 3793
mp 2218 13665 3793
mp 2243 13666 3793
mp 9207 3793 13667
intro 13668
gen 13669
mp 1927 13512 13670
intro 13671
dne 13672
mp 2048 3793 13673
intro 13674
= 1 18
= 13 51
= 758 112
imp 13678 89
all 13679
imp 13680 89
imp 13681 1253
= 113 112
imp 13683 89
all 13684
imp 13685 89
= 1788 605
imp 1837 1310
imp 13688 89
imp 13689 89
imp 1092 13690
imp 13691 89
imp 13692 89
imp 13687 13693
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
imp 13686 13707
imp 13708 89
imp 13682 13709
imp 13710 89
imp 13681 237
imp 1092 1840
imp 13713 89
imp 13714 89
imp 13687 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13686 13729
imp 13730 89
imp 13712 13731
imp 13732 89
= 655 127
imp 13734 89
all 13735
imp 13736 89
imp 13737 2187
= 128 127
imp 13739 89
all 13740
imp 13741 89
= 1488 612
imp 1813 2197
imp 13744 89
imp 13745 89
imp 13743 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13742 13760
imp 13761 89
imp 13738 13762
imp 13763 89
imp 13737 191
imp 1813 2125
imp 13766 89
imp 13767 89
imp 13743 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
imp 13742 13782
imp 13783 89
imp 13765 13784
imp 13785 89
imp 13786 6255
imp 13764 13787
= 924 458
imp 13789 89
all 13790
imp 13791 89
imp 13792 237
= 2245 458
imp 13794 89
all 13795
imp 13796 89
= 2678 783
imp 1524 2706
imp 13799 89
imp 13800 89
imp 13798 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13797 13815
imp 13816 89
imp 13793 13817
imp 13818 89
imp 13792 191
imp 1524 2820
imp 13821 89
imp 13822 89
imp 13798 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13797 13837
imp 13838 89
imp 13820 13839
imp 13840 89
imp 13841 104
imp 13819 13842
all 13843
= 6206 112
imp 13845 89
all 13846
imp 13847 89
imp 13848 237
= 113 605
imp 13850 89
all 13851
imp 13852 89
= 1788 816
imp 9241 1840
imp 13855 89
imp 13856 89
imp 13854 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 13853 13871
imp 13872 89
imp 13849 13873
imp 13874 89
imp 13848 191
imp 9241 1865
imp 13877 89
imp 13878 89
imp 13854 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 13853 13893
imp 13894 89
imp 13876 13895
imp 13896 89
imp 13897 104
imp 13875 13898
all 13899
all 13900
spec 1891 17 3793
spec 13901 17 13902
spec 13844 5 13903
spec 13788 51 13904
subst 2513 112 17 3793 3793
mp 13733 13905 13906
spec 1918 17 3793
mp 13711 13907 13908
subst 6205 5 51 13909 6291
= 325 51
imp 1663 191
imp 1593 13912
spec 12344 168 12345
spec 13913 1 13914
= 7 654
imp 13916 89
all 13917
imp 13918 89
subst 3837 112 17 3793 3932
spec 92 168 3793
subst 13919 17 112 13920 13921
mp 1923 13915 13922
mp 1989 13923 3793
subst 3011 1 0 13924 3969
add0 51
law 13926
subst 13911 0 1 13925 13927
subst 13677 51 5 13910 13928
refl 8
law 13930
subst 13676 8 51 13929 13931
imp 13919 1253
= 1599 127
imp 1635 1310
imp 13935 89
imp 13936 89
imp 1280 13937
imp 13938 89
imp 13939 89
imp 13934 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13503 13954
imp 13955 89
imp 13933 13956
imp 13957 89
= 392 193
refl 168
law 13960
subst 13959 17 112 13920 13961
spec 1918 168 3793
subst 13958 168 392 13962 13963
subst 12375 51 8 13932 13964
mp 2048 3793 13965
intro 13966
mp 13496 13675 13967
intro 13968
dne 13969
mp 2048 3793 13970
intro 13971
= 13 0
= 2 0
= 113 392
imp 13975 89
all 13976
imp 13977 89
imp 728 10002
imp 1482 13979
imp 108 8996
imp 12314 13981
all 13982
spec 125 392 3793
spec 13983 17 13984
spec 13980 168 13985
mp 1786 13986 3793
spec 102 17 3793
mp 13978 13987 13988
mp 1923 13915 13989
mp 1989 13990 3793
subst 3011 1 0 13991 3969
add0 0
law 13993
subst 13974 0 1 13992 13994
subst 13973 0 5 12350 13995
subst 13676 8 0 13996 13931
= 1665 5
imp 13998 89
all 13999
imp 14000 89
imp 14001 912
= 8 656
imp 14003 89
all 14004
imp 14005 89
= 914 925
imp 1706 1030
imp 14008 89
imp 14009 89
imp 14007 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14006 14024
imp 14025 89
imp 14002 14026
imp 14027 89
imp 14001 14028
spec 1053 392 3793
spec 14029 168 14030
mp 1994 14031 12422
subst 12375 0 8 13997 14032
mp 2048 3793 14033
intro 14034
mp 9998 13972 14035
intro 14036
dne 14037
intro 14038
intro 14039
gen 14040
gen 14041
gen 14042
gen 14043
mp 2054 13494 14044
intro 14045
spec 910 1 3793
= 169 17
imp 14048 89
all 14049
imp 14050 89
imp 14051 1253
= 25 17
imp 14053 89
all 14054
imp 14055 89
= 1055 458
imp 1116 1310
imp 14058 89
imp 14059 89
imp 952 14060
imp 14061 89
imp 14062 89
imp 14057 14063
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
imp 14056 14077
imp 14078 89
imp 14052 14079
imp 14080 89
* 52 51
= 14082 1
= 3944 5
= 3946 17
= 1305 5
imp 14086 13711
imp 1363 14087
imp 1459 14088
imp 1459 14089
imp 14085 14090
= 5631 112
= 924 996
imp 14093 89
all 14094
imp 14095 89
+ 1001 458
= 17 14097
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14096 14102
imp 14103 89
imp 14104 89
imp 994 14105
imp 14106 89
imp 14107 89
imp 270 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
imp 13737 1253
imp 1559 1310
imp 14118 89
imp 14119 89
imp 1813 14120
imp 14121 89
imp 14122 89
imp 13743 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 13742 14137
imp 14138 89
imp 14117 14139
imp 14140 89
imp 1306 14141
imp 1363 14142
imp 2121 14143
imp 14116 14144
imp 14092 14145
all 14146
= 5633 127
imp 13792 1253
imp 2703 1310
imp 14150 89
imp 14151 89
imp 1524 14152
imp 14153 89
imp 14154 89
imp 13798 14155
imp 14156 89
imp 14157 89
all 14158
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
imp 13797 14169
imp 14170 89
imp 14149 14171
imp 14172 89
imp 1306 14173
imp 1363 14174
imp 987 14175
imp 1280 14176
imp 14148 14177
all 14178
all 14179
= 6206 605
imp 14181 89
all 14182
imp 14183 89
imp 14184 1253
= 1126 605
imp 14186 89
all 14187
imp 14188 89
= 1131 816
imp 1206 1310
imp 14191 89
imp 14192 89
imp 9241 14193
imp 14194 89
imp 14195 89
imp 14190 14196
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
imp 14207 89
all 14208
imp 14209 89
imp 14189 14210
imp 14211 89
imp 14185 14212
imp 14213 89
imp 1306 14214
imp 1021 14215
imp 1116 14216
imp 952 14217
imp 14057 14218
all 14219
all 14220
all 14221
= 1119 612
imp 14223 89
all 14224
imp 14225 89
imp 14226 1124
= 2582 612
imp 14228 89
all 14229
imp 14230 89
= 2587 916
imp 2612 1212
imp 14233 89
imp 14234 89
imp 1169 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14231 14252
imp 14253 89
imp 14227 14254
imp 14255 89
imp 1118 14256
imp 1021 14257
imp 1837 14258
imp 1092 14259
imp 13687 14260
all 14261
all 14262
all 14263
all 14264
= 6989 605
imp 14266 89
all 14267
imp 14268 89
imp 14269 1124
= 1126 783
imp 14271 89
all 14272
imp 14273 89
= 1131 1057
imp 7023 1215
imp 14276 89
imp 14277 89
imp 14275 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 14274 14292
imp 14293 89
imp 14270 14294
imp 14295 89
imp 1118 14296
imp 1021 14297
imp 1116 14298
imp 1813 14299
imp 12911 14300
all 14301
all 14302
all 14303
all 14304
all 14305
spec 1247 5 3793
spec 14306 5 14307
spec 14265 51 14308
spec 14222 0 14309
spec 14180 1 14310
spec 14147 1 14311
spec 14091 51 14312
mp 14084 14313 3950
mp 865 14314 3793
mp 865 14315 3793
mp 324 14316 3793
* 8411 51
= 14318 1
= 14318 52
refl 14082
law 14321
subst 14320 52 1 8415 14322
subst 14319 52 1 8415 14323
mp 14083 14317 14324
mp 14081 3793 14325
intro 14326
gen 14327
mp 909 14047 14328
intro 14329
dne 14330
gen 14331
mp 1919 14046 14332
intro 14333
= 127 112
= 458 127
= 605 458
* 605 193
* 458 193
= 14338 14339
* 612 193
= 14341 14338
= 612 605
imp 14342 14343
* 783 193
= 14345 221
= 783 5
imp 14346 14347
all 14348
spec 229 605 3793
spec 14349 458 14350
spec 14344 1 14351
= 8454 8449
* 612 442
= 14354 1
* 458 69
* 69 458
* 442 605
= 14358 1
* 605 442
= 1 14360
= 14360 1
= 14360 8449
refl 14356
law 14364
subst 14363 69 3010 7732 14365
subst 14362 10140 10126 10309 14366
subst 14361 14356 10126 14367 14365
= 14358 8346
refl 14357
law 14370
subst 14369 69 3010 7732 14371
subst 14359 10397 10126 10443 14372
subst 14359 10126 14356 14368 14373
= 1 14358
imp 7357 3983
imp 4693 10655
imp 14377 89
imp 14378 89
imp 7116 14379
imp 14380 89
imp 14381 89
imp 7359 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 3881 14396
imp 14397 89
imp 14376 14398
imp 14399 89
imp 7194 10685
imp 3076 10721
imp 14402 89
imp 14403 89
imp 7224 14404
imp 14405 89
imp 14406 89
imp 7200 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 7199 14421
imp 14422 89
imp 14401 14423
imp 14424 89
* 347 605
= 14426 127
imp 10036 14427
imp 11423 14428
imp 11616 14429
imp 11592 14430
imp 14425 14431
imp 7264 10788
imp 3465 10835
imp 14434 89
imp 14435 89
imp 7294 14436
imp 14437 89
imp 14438 89
imp 7270 14439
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
imp 14450 89
all 14451
imp 14452 89
imp 7269 14453
imp 14454 89
imp 14433 14455
imp 14456 89
= 6295 458
imp 6254 14458
imp 1206 14459
imp 11674 14460
imp 11650 14461
imp 14457 14462
all 14463
imp 7389 10901
imp 3676 10973
imp 14466 89
imp 14467 89
imp 7431 14468
imp 14469 89
imp 14470 89
imp 7395 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 7394 14485
imp 14486 89
imp 14465 14487
imp 14488 89
imp 2612 11000
imp 7023 14490
imp 11708 14491
imp 14489 14492
all 14493
all 14494
imp 7475 11012
imp 7543 11085
imp 14497 89
imp 14498 89
imp 7519 14499
imp 14500 89
imp 14501 89
imp 7483 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 7481 14516
imp 14517 89
imp 14496 14518
imp 14519 89
imp 4693 11110
imp 7116 14521
imp 7359 14522
imp 14520 14523
all 14524
all 14525
all 14526
spec 11823 458 11900
spec 14527 127 14528
spec 14495 112 14529
spec 14464 17 14530
spec 14432 5 14531
mp 14400 14532 3793
mp 11541 14533 3793
mp 11423 14534 3793
mp 1813 14535 3793
mp 987 14536 3793
subst 14375 14357 112 14537 14371
subst 3875 14357 14356 14374 14538
subst 12036 112 14356 14539 11910
= 1 10114
subst 14541 10111 11915 12043 12041
= 14354 8454
* 605 69
refl 14544
law 14545
subst 14543 69 3010 7732 14546
subst 14355 12080 11915 12213 14547
subst 14355 11915 10111 14542 14548
subst 14355 10111 14356 14540 14549
subst 14353 69 193 3793 14550
mp 14340 14352 14551
mp 14337 3793 14552
intro 14553
gen 14554
mp 10048 10083 14555
intro 14556
dne 14557
mp 14336 3793 14558
intro 14559
gen 14560
mp 5723 5724 14561
intro 14562
dne 14563
mp 14335 3793 14564
intro 14565
gen 14566
mp 10038 10039 14567
intro 14568
dne 14569
mp 13495 3793 14570
intro 14571
gen 14572
mp 10038 10039 14573
intro 14574
dne 14575
mp 37 3793 14576
intro 14577
gen 14578
mp 233 10011 14579
intro 14580
dne 14581
mp 104 3793 14582
intro 14583
spec 12310 1 12346
mp 1786 14585 3793
mp 1886 14586 3793
subst 3011 1 0 14587 3969
subst 6255 0 1 14588 12349
mp 104 3793 14589
intro 14590
mp 9998 14584 14591
intro 14592
dne 14593
intro 14594
intro 14595
gen 14596
gen 14597
gen 14598
gen 14599
mp 1892 14334 14600
intro 14601
mp 1753 3793 3793
intro 14603
intro 14604
mp 1776 3793 14605
intro 14606
dne 14607
mp 1752 14608 3793
intro 14609
intro 14610
gen 14611
gen 14612
gen 14613
mp 1782 14602 14614
intro 14615
imp 1390 338
all 14617
imp 1747 14618
all 14619
imp 1363 338
all 14621
ind 1747
spec 1365 1 3793
mp 1363 14624 3793
subst 3011 1 51 14625 3969
spec 329 0 3793
subst 338 51 1 14626 14627
intro 14628
gen 14629
mp 14622 14623 14630
= 169 960
imp 14632 89
all 14633
imp 14634 89
imp 14635 309
all 14636
all 14637
* 1664 5
s 14639
= 758 14640
imp 14641 89
all 14642
imp 14643 89
* 1 14640
+ 14645 112
= 17 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14644 14651
imp 14652 89
imp 14653 89
imp 14638 14654
imp 14655 89
imp 14656 89
imp 270 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
= 5 397
imp 14666 89
imp 1021 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14665 14672
spec 1434 5 3793
spec 14673 1 14674
mp 1390 14675 3793
subst 6205 5 1425 3793 6291
= 325 392
imp 14678 89
all 14679
imp 14680 89
= 325 654
imp 14682 89
all 14683
imp 14684 89
= 325 661
imp 14686 89
all 14687
imp 14688 89
imp 338 14689
imp 14685 14690
spec 345 168 3793
spec 14691 1 14692
spec 329 17 3793
mp 14681 14693 14694
imp 1021 338
spec 14696 1 3793
mp 1424 14697 3793
mp 338 14695 14698
subst 338 1425 5 14677 14699
intro 14700
mp 1426 3793 3793
intro 14702
intro 14703
mp 1428 3793 14704
intro 14705
dne 14706
mp 1426 14701 14707
intro 14708
mp 1424 3793 3793
intro 14710
intro 14711
mp 1428 3793 14712
intro 14713
dne 14714
mp 1424 14709 14715
intro 14716
mp 1429 14717 3793
mp 334 3793 14718
intro 14719
gen 14720
mp 1431 14676 14721
intro 14722
dne 14723
intro 14724
gen 14725
intro 14726
gen 14727
mp 14620 14631 14728
mp 1748 14616 14729
intro 14730
imp 9268 9176
imp 9334 9183
imp 14733 89
imp 14734 89
imp 9310 14735
imp 14736 89
imp 14737 89
imp 9275 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 9273 14752
imp 14753 89
imp 14732 14754
imp 14755 89
imp 9390 4895
* 59 2565
= 14758 17
imp 14759 89
imp 1021 14760
imp 14761 89
imp 14762 89
imp 9445 14763
imp 14764 89
imp 14765 89
imp 9421 14766
imp 14767 89
imp 14768 89
imp 9397 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 9395 14783
imp 14784 89
imp 14757 14785
imp 14786 89
imp 13524 12790
* 59 2560
= 14789 17
imp 14790 89
imp 1021 14791
imp 14792 89
imp 14793 89
imp 7853 14794
imp 14795 89
imp 14796 89
imp 9541 14797
imp 14798 89
imp 14799 89
imp 13530 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 13529 14814
imp 14815 89
imp 14788 14816
imp 14817 89
* 656 1
* 995 14819
* 14820 914
= 14821 10120
s 10117
+ 14823 1
= 14824 13401
imp 14825 89
all 14826
imp 14827 89
+ 13406 10117
= 17 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14828 14834
imp 14835 89
imp 14836 89
imp 13399 14837
imp 14838 89
imp 14839 89
imp 270 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
s 10118
+ 14849 1
= 14850 1940
imp 14851 89
all 14852
imp 14853 89
+ 1945 10118
= 17 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
imp 14862 89
imp 1937 14863
imp 14864 89
imp 14865 89
imp 270 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
+ 866 656
= 14875 960
+ 960 866
= 14877 925
= 758 1940
imp 14879 89
all 14880
imp 14881 89
+ 1945 112
= 17 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14882 14888
imp 14889 89
imp 14890 89
imp 1937 14891
imp 14892 89
imp 14893 89
imp 270 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
* 10120 1
* 14903 1707
= 14904 10117
= 1707 0
imp 10619 14906
* 59 4026
= 14908 17
imp 14909 89
imp 1021 14910
imp 14911 89
imp 14912 89
imp 7945 14913
imp 14914 89
imp 14915 89
imp 10649 14916
imp 14917 89
imp 14918 89
imp 10625 14919
imp 14920 89
imp 14921 89
all 14922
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
imp 10624 14933
imp 14934 89
imp 14907 14935
imp 14936 89
imp 14905 14937
imp 14902 14938
imp 10585 14939
imp 10612 14940
imp 14878 14941
+ 925 960
= 14943 1065
= 758 1610
imp 14945 89
all 14946
imp 14947 89
+ 1615 112
= 17 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14948 14954
imp 14955 89
imp 14956 89
imp 1607 14957
imp 14958 89
imp 14959 89
imp 270 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
= 9178 10118
= 2654 0
imp 10684 14970
* 59 4170
= 14972 17
imp 14973 89
imp 1021 14974
imp 14975 89
imp 14976 89
imp 8044 14977
imp 14978 89
imp 14979 89
imp 10715 14980
imp 14981 89
imp 14982 89
imp 10691 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 10690 14997
imp 14998 89
imp 14971 14999
imp 15000 89
imp 14969 15001
imp 14968 15002
imp 9334 15003
imp 10774 15004
imp 14944 15005
all 15006
+ 1065 925
= 15008 1532
= 758 1681
imp 15010 89
all 15011
imp 15012 89
+ 1686 112
= 17 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15013 15019
imp 15020 89
imp 15021 89
imp 1678 15022
imp 15023 89
imp 15024 89
imp 270 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
= 2565 0
imp 10787 15034
* 59 4350
= 15036 17
imp 15037 89
imp 1021 15038
imp 15039 89
imp 15040 89
imp 8154 15041
imp 15042 89
imp 15043 89
imp 10829 15044
imp 15045 89
imp 15046 89
imp 10794 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 10793 15061
imp 15062 89
imp 15035 15063
imp 15064 89
imp 14759 15065
imp 15033 15066
imp 9445 15067
imp 9421 15068
imp 15009 15069
all 15070
all 15071
= 2560 0
imp 10900 15073
* 59 4036
= 15075 17
imp 15076 89
imp 1021 15077
imp 15078 89
imp 15079 89
imp 10967 15080
imp 15081 89
imp 15082 89
imp 10943 15083
imp 15084 89
imp 15085 89
imp 10908 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 10906 15100
imp 15101 89
imp 15074 15102
imp 15103 89
imp 14790 15104
imp 1021 15105
imp 7853 15106
imp 9541 15107
imp 13530 15108
all 15109
all 15110
all 15111
imp 11011 1124
imp 11079 1212
imp 15114 89
imp 15115 89
imp 11055 15116
imp 15117 89
imp 15118 89
imp 11019 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 11017 15133
imp 15134 89
imp 15113 15135
imp 15136 89
imp 1118 15137
imp 1021 15138
imp 7945 15139
imp 10649 15140
imp 10625 15141
all 15142
all 15143
all 15144
all 15145
= 1055 1142
= 11118 605
imp 15148 89
all 15149
imp 15150 89
imp 15151 1124
= 1126 4666
imp 15153 89
all 15154
imp 15155 89
= 1131 3649
imp 11165 1215
imp 15158 89
imp 15159 89
imp 15157 15160
imp 15161 89
imp 15162 89
all 15163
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
imp 15156 15174
imp 15175 89
imp 15152 15176
imp 15177 89
imp 1118 15178
imp 1021 15179
imp 1116 15180
imp 10715 15181
imp 15147 15182
all 15183
all 15184
all 15185
all 15186
all 15187
spec 1247 960 3793
spec 15188 866 15189
spec 15146 914 15190
spec 15112 656 15191
spec 15072 10120 15192
spec 15007 995 15193
spec 14942 14819 15194
= 14877 1
s 2973
s 2968
= 15198 193
refl 15197
law 15200
subst 15199 2973 612 3793 15201
+ 458 605
+ 51 15203
+ 51 15204
= 1 15198
= 15198 1
+ 15204 51
+ 605 612
+ 51 15209
+ 15210 51
= 15211 1
+ 15203 51
+ 51 15213
+ 15209 51
+ 51 15215
= 15216 325
= 15215 1
+ 458 8305
+ 605 325
+ 51 1126
= 15220 15221
+ 612 8
+ 5 2582
= 15223 15224
all 15225
spec 34 458 3793
spec 15226 51 15227
spec 15222 605 15228
+ 458 2301
+ 605 2870
= 15231 1126
refl 15230
law 15233
subst 15232 2301 8305 8311 15234
+ 15209 1
+ 605 2582
= 15236 15237
+ 3882 1
= 15239 15223
all 15240
spec 23 458 3793
spec 15241 605 15242
spec 15238 51 15243
subst 15218 15230 15219 15235 15244
subst 15218 15219 15204 15229 15245
refl 15214
law 15247
subst 15217 15213 15204 15246 15248
+ 15210 1
+ 51 15236
= 15250 15251
spec 5621 15203 5622
spec 15252 51 15253
subst 15212 15214 15205 15249 15254
s 15204
= 1 15211
+ 15204 0
s 15258
+ 15210 0
s 15260
= 15261 193
add0 15204
law 15263
refl 15259
law 15265
subst 15262 15258 15204 15264 15266
addS 15204 0
law 15268
subst 15212 15259 15256 15267 15269
refl 15208
law 15271
subst 15257 15208 15256 15270 15272
= 2968 1
+ 8305 458
+ 8407 605
= 15276 1
+ 51 2654
+ 51 2565
= 15279 325
spec 8309 458 8310
refl 15278
law 15282
subst 15280 2654 15203 15281 15283
+ 8407 1
+ 51 2582
= 15285 15286
spec 5621 605 5622
spec 15287 458 15288
subst 15277 15278 15204 15284 15289
+ 1 605
= 2968 15291
refl 2973
law 15293
subst 15292 866 8305 8329 15294
subst 15274 15275 15204 15290 15295
subst 15199 2973 15204 15296 15201
subst 15207 15256 15208 15273 15297
subst 15207 15208 15205 15255 15298
subst 15206 15197 15205 15299 15201
+ 51 458
+ 8305 15301
+ 8407 8305
= 15303 1
+ 605 15301
+ 51 15305
+ 612 8305
+ 51 15307
= 15308 325
= 15307 1
+ 612 325
= 15311 15286
+ 783 8
+ 5 3861
= 15313 15314
all 15315
spec 34 605 3793
spec 15316 51 15317
spec 15312 458 15318
subst 15310 15278 15204 15284 15319
refl 15306
law 15321
subst 15309 15305 15204 15320 15322
spec 15287 15301 15288
subst 15304 15306 15205 15323 15324
+ 8305 656
+ 8407 866
= 15327 15285
= 866 1
= 1126 15291
spec 15 458 3793
spec 15330 51 15331
= 1 2301
= 2301 1
+ 458 0
s 15335
= 8314 193
add0 458
law 15338
refl 15336
law 15340
subst 15337 15335 458 15339 15341
addS 458 0
law 15343
subst 15334 15336 656 15342 15344
refl 2904
law 15346
subst 15333 2904 656 15345 15347
subst 15329 2904 15301 15332 15348
refl 15326
law 15350
subst 15328 656 15301 15349 15351
+ 1 866
= 14877 15353
refl 14875
law 15355
subst 15354 866 8305 8329 15356
subst 15196 15326 15302 15352 15357
subst 15196 15302 15205 15325 15358
subst 15196 15205 15197 15300 15359
subst 15196 15197 960 15202 15360
mp 14876 15195 15361
mp 10585 15362 11534
spec 8920 5 8921
mp 1837 15364 3793
mp 14874 15363 15365
* 1065 112
s 15367
+ 15368 1
= 15369 1940
imp 15370 89
all 15371
imp 15372 89
+ 1945 15367
= 17 15374
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 15373 15379
imp 15380 89
imp 15381 89
imp 1937 15382
imp 15383 89
imp 15384 89
imp 270 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 6254 15393
spec 906 458 3793
spec 15394 1 15395
mp 10036 15396 3793
mp 14848 15366 15397
* 10120 995
* 15399 1707
= 15400 1
* 5 14819
* 15402 127
* 866 15403
* 995 1
* 15405 112
* 656 15406
+ 15404 15407
* 17 995
* 15409 458
* 960 15410
* 10121 127
* 866 15412
+ 15411 15413
= 15414 1
* 656 17
+ 7145 15416
* 866 112
+ 7147 15418
= 15419 8983
= 1 783
= 1 2968
subst 15422 2973 612 3793 15294
refl 612
law 15424
subst 15421 612 2973 15423 15425
= 15419 1
+ 7160 8342
+ 17 15428
+ 17 15429
* 15197 17
* 15198 112
= 1 15432
= 15432 1
* 15205 17
+ 51 15210
* 15436 112
= 15437 1
* 15204 17
+ 8493 15439
* 15210 112
+ 8496 15441
= 15442 1
+ 17 15439
+ 112 15441
= 15445 113
= 15441 1
* 15203 17
+ 8493 15448
* 15209 112
+ 8496 15450
= 15451 1
+ 17 15448
+ 112 15450
= 15454 113
= 15450 1
+ 7773 8494
+ 10174 8497
= 15458 1
+ 7160 8494
+ 10148 8497
+ 10148 1
= 15461 15462
refl 15460
law 15464
subst 15463 8494 8342 8503 15465
= 15458 8507
refl 15457
law 15468
subst 15467 7773 7160 10180 15469
subst 15459 15460 15428 15466 15470
* 15209 1
+ 8449 8454
= 15472 15473
spec 10320 605 10321
spec 15474 17 15475
subst 15456 15457 15428 15471 15476
refl 15453
law 15478
subst 15455 15448 15428 15477 15479
+ 1 15450
= 15451 15481
refl 15449
law 15483
subst 15482 8493 17 8509 15484
subst 15452 15453 15429 15480 15485
* 15210 1
+ 55 15472
= 15487 15488
spec 8520 15203 8521
spec 15489 17 15490
subst 15447 15449 15429 15486 15491
refl 15444
law 15493
subst 15446 15439 15429 15492 15494
+ 1 15441
= 15442 15496
refl 15440
law 15498
subst 15497 8493 17 8509 15499
subst 15443 15444 15430 15495 15500
* 15436 1
+ 55 15487
= 15502 15503
spec 8520 15204 8521
spec 15504 17 15505
subst 15438 15440 15430 15501 15506
= 15432 3971
refl 15431
law 15509
subst 15508 15197 15205 15299 15510
subst 15434 15435 15430 15507 15511
subst 15433 15431 15430 15512 15510
+ 17 7160
+ 8434 15514
+ 112 10148
+ 8437 15516
= 15517 1
+ 8342 15514
+ 17 15519
+ 8436 15516
+ 112 15521
= 15522 113
= 15521 1
+ 8342 7160
+ 17 15525
+ 8436 10148
+ 112 15527
= 15528 113
+ 8436 1
+ 1 8436
= 15530 15531
spec 15 8342 3793
spec 15532 7160 15533
refl 15526
law 15535
subst 15529 15525 15428 15534 15536
+ 8436 113
+ 112 15530
= 15538 15539
* 127 783
+ 15541 8
+ 15541 1
+ 5 15543
= 15542 15544
all 15545
spec 34 8342 3793
spec 15546 17 15547
spec 15540 7160 15548
subst 15524 15526 15429 15537 15549
refl 15520
law 15551
subst 15523 15519 15429 15550 15552
+ 8437 1
= 15554 15539
+ 4458 1
= 15556 9068
all 15557
spec 23 17 3793
spec 15558 8342 15559
spec 15555 15514 15560
subst 15518 15520 15430 15553 15561
+ 8434 15416
+ 8437 15418
= 15564 15554
= 15418 1
* 15301 17
* 8305 112
= 15568 1
+ 8493 7773
+ 8496 10174
= 15571 1
+ 17 7773
+ 112 10174
= 15574 113
refl 15573
law 15576
subst 15575 7773 7160 10180 15577
+ 1 10174
= 15571 15579
refl 15570
law 15581
subst 15580 8493 17 8509 15582
subst 15572 15573 15514 15578 15583
* 8305 1
+ 55 8449
= 15585 15586
spec 8520 458 8521
spec 15587 17 15588
subst 15569 15570 15514 15584 15589
= 15418 3971
refl 15416
law 15592
subst 15591 656 15301 15349 15593
subst 15566 15567 15514 15590 15594
refl 15563
law 15596
subst 15565 15416 15514 15595 15597
+ 1 15418
= 15419 15599
refl 15417
law 15601
subst 15600 7145 8434 8529 15602
subst 15427 15563 15515 15598 15603
subst 15427 15515 15430 15562 15604
subst 15427 15430 15431 15513 15605
subst 15420 2973 612 15426 15606
* 960 1
+ 15608 15413
= 15609 15419
= 1 15410
+ 605 656
= 15612 612
imp 7166 1124
imp 7023 14235
imp 15615 89
imp 15616 89
imp 7168 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 3857 15631
imp 15632 89
imp 15614 15633
imp 15634 89
+ 612 866
= 15636 783
* 70 458
= 15638 112
imp 14902 15639
imp 1813 15640
imp 11423 15641
imp 15637 15642
imp 14400 15643
+ 783 960
= 15645 816
= 2189 127
imp 14968 15647
imp 2703 15648
imp 11616 15649
imp 15646 15650
imp 14425 15651
all 15652
+ 816 925
= 15654 916
imp 15033 6296
imp 1206 15656
imp 1169 15657
imp 15655 15658
imp 14457 15659
all 15660
all 15661
imp 1021 1208
imp 2612 15663
imp 7023 15664
imp 7168 15665
imp 14489 15666
all 15667
all 15668
all 15669
imp 7475 1124
imp 7543 1212
imp 15672 89
imp 15673 89
imp 7519 15674
imp 15675 89
imp 15676 89
imp 7483 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 7481 15691
imp 15692 89
imp 15671 15693
imp 15694 89
imp 4693 1465
imp 7116 15696
imp 7359 15697
imp 15695 15698
all 15699
all 15700
all 15701
all 15702
imp 7588 1124
imp 7630 1215
imp 15705 89
imp 15706 89
imp 7594 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 7593 15721
imp 15722 89
imp 15704 15723
imp 15724 89
= 1055 1141
imp 7224 1466
imp 15726 15727
imp 15725 15728
all 15729
all 15730
all 15731
all 15732
all 15733
spec 1475 612 3793
spec 15734 605 15735
spec 15703 127 15736
spec 15670 656 15737
spec 15662 17 15738
spec 15653 5 15739
spec 15644 14819 15740
mp 15635 15741 3793
= 15636 1
subst 15422 2973 15204 15296 15294
= 15636 2582
refl 15612
law 15746
subst 15745 656 15301 15349 15747
subst 15743 15305 15204 15320 15748
subst 15743 15204 2973 15744 15749
subst 15743 2973 612 3793 15750
mp 15613 15742 15751
mp 1813 15752 3793
mp 1837 15753 3793
mp 14848 15754 15397
refl 15403
law 15756
subst 15611 15403 17 15755 15757
* 866 1
+ 7147 15759
= 15760 15419
= 1 15412
= 2973 612
imp 7811 3849
imp 7853 6300
imp 15765 89
imp 15766 89
imp 7023 15767
imp 15768 89
imp 15769 89
imp 7818 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 7816 15784
imp 15785 89
imp 15764 15786
imp 15787 89
imp 7903 1124
imp 7945 1212
imp 15790 89
imp 15791 89
imp 7116 15792
imp 15793 89
imp 15794 89
imp 7910 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 7908 15809
imp 15810 89
imp 15789 15811
imp 15812 89
= 2968 783
* 14903 127
= 15815 112
imp 6254 15816
imp 10585 15817
imp 11423 15818
imp 15814 15819
imp 15813 15820
imp 8002 3983
imp 8044 10655
imp 15823 89
imp 15824 89
imp 7224 15825
imp 15826 89
imp 15827 89
imp 8009 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 8007 15842
imp 15843 89
imp 15822 15844
imp 15845 89
= 5318 816
= 1560 127
imp 6281 15848
imp 9334 15849
imp 11616 15850
imp 15847 15851
imp 15846 15852
all 15853
imp 8112 10685
imp 8154 10721
imp 15856 89
imp 15857 89
imp 7294 15858
imp 15859 89
imp 15860 89
imp 8119 15861
imp 15862 89
imp 15863 89
all 15864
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
imp 8117 15875
imp 15876 89
imp 15855 15877
imp 15878 89
= 5408 916
imp 11503 2190
imp 9445 15881
imp 1169 15882
imp 15880 15883
imp 15879 15884
all 15885
all 15886
= 7385 1497
imp 15888 89
all 15889
imp 15890 89
imp 15891 10788
= 7260 1178
imp 15893 89
all 15894
imp 15895 89
= 10907 1133
imp 10967 10835
imp 15898 89
imp 15899 89
imp 7431 15900
imp 15901 89
imp 15902 89
imp 15897 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15896 15917
imp 15918 89
imp 15892 15919
imp 15920 89
imp 1021 6296
imp 7853 15922
imp 7023 15923
imp 7818 15924
imp 15921 15925
all 15926
all 15927
all 15928
= 7471 1179
imp 15930 89
all 15931
imp 15932 89
imp 15933 1124
= 7385 1141
imp 15935 89
all 15936
imp 15937 89
= 11018 3333
imp 7519 15116
imp 15940 89
imp 15941 89
imp 15939 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15938 15956
imp 15957 89
imp 15934 15958
imp 15959 89
imp 7945 1465
imp 7116 15961
imp 7910 15962
imp 15960 15963
all 15964
all 15965
all 15966
all 15967
spec 15734 866 15735
spec 15968 112 15969
spec 15929 458 15970
spec 15887 17 15971
spec 15854 995 15972
spec 15821 1 15973
mp 15788 15974 3793
mp 15763 15975 3793
mp 1813 15976 3793
mp 14874 15977 15365
mp 10036 15978 3793
refl 15406
law 15980
subst 15762 15406 17 15979 15981
subst 15761 17 15406 15982 15602
subst 15610 17 15403 15758 15983
subst 15415 15417 10120 15607 15984
* 1 8359
* 112 458
* 5 15987
* 1 15988
* 458 605
* 112 15990
* 5 15991
* 1 15992
* 5 10148
* 1 15994
* 1 7155
* 127 458
* 5 15997
* 1 15998
* 127 15990
* 5 16000
* 1 16001
* 127 605
* 5 16003
* 1 16004
+ 16002 16005
+ 15999 16006
+ 15996 16007
+ 15995 16008
+ 15993 16009
+ 15989 16010
+ 15986 16011
= 1 15414
+ 15993 15995
+ 15989 16014
+ 15986 16015
+ 16008 16016
* 17 15990
* 5 16018
* 605 612
* 458 16020
* 17 16021
* 5 16022
+ 16023 10129
+ 16019 16024
+ 10126 16025
* 17 16003
* 5 16027
* 127 16020
* 17 16029
* 5 16030
* 127 612
* 17 16032
* 5 16033
+ 16031 16034
+ 16028 16035
+ 7712 16036
+ 16026 16037
= 16038 1
+ 15995 16007
+ 15993 16040
+ 15989 16041
+ 15986 16042
+ 15996 16043
+ 16034 16025
+ 16031 16045
+ 16028 16046
+ 7712 16047
+ 10126 16048
= 16049 1
+ 15996 16042
+ 15986 16051
+ 10126 16047
+ 7712 16053
+ 7712 1
= 16054 16055
= 16053 1
+ 15996 16041
+ 15989 16058
+ 10126 16046
+ 16028 16060
+ 16028 1
= 16061 16062
= 16060 1
+ 15996 16040
+ 15993 16065
+ 10126 16045
+ 16031 16067
+ 16031 1
= 16068 16069
+ 16034 1
+ 10126 16071
+ 10126 1
+ 16034 16073
= 16072 16074
+ 10149 8
+ 5 10151
= 16076 16077
all 16078
spec 34 15996 3793
spec 16079 15995 16080
spec 16075 16007 16081
refl 16066
law 16083
subst 16070 16065 16009 16082 16084
+ 10126 16069
+ 16031 16073
= 16086 16087
spec 16079 15993 16080
spec 16088 16040 16089
subst 16064 16066 16010 16085 16090
refl 16059
law 16092
subst 16063 16058 16010 16091 16093
+ 10126 16062
+ 16028 16073
= 16095 16096
spec 16079 15989 16080
spec 16097 16041 16098
subst 16057 16059 16011 16094 16099
refl 16052
law 16101
subst 16056 16051 16011 16100 16102
+ 10126 16055
+ 7712 16073
= 16104 16105
spec 16079 15986 16080
spec 16106 16042 16107
subst 16050 16052 16012 16103 16108
+ 16007 16016
+ 15996 16110
+ 16025 16037
+ 10126 16112
= 16113 16073
= 16112 1
+ 15995 16006
+ 15993 16116
+ 15989 16117
+ 15986 16118
+ 15999 16119
+ 16034 16024
+ 16031 16121
+ 16028 16122
+ 7712 16123
+ 16019 16124
= 16125 1
+ 15999 16118
+ 15986 16127
+ 16019 16123
+ 7712 16129
= 16130 16055
= 16129 1
+ 15999 16117
+ 15989 16133
+ 16019 16122
+ 16028 16135
= 16136 16062
= 16135 1
+ 15999 16116
+ 15993 16139
+ 16019 16121
+ 16031 16141
= 16142 16069
+ 16019 16071
+ 16019 1
+ 16034 16145
= 16144 16146
* 112 16020
* 17 16148
+ 16149 8
+ 16149 1
+ 5 16151
= 16150 16152
all 16153
spec 34 15999 3793
spec 16154 15995 16155
spec 16147 16006 16156
refl 16140
law 16158
subst 16143 16139 16040 16157 16159
+ 16019 16069
+ 16031 16145
= 16161 16162
spec 16154 15993 16155
spec 16163 16116 16164
subst 16138 16140 16041 16160 16165
refl 16134
law 16167
subst 16137 16133 16041 16166 16168
+ 16019 16062
+ 16028 16145
= 16170 16171
spec 16154 15989 16155
spec 16172 16117 16173
subst 16132 16134 16042 16169 16174
refl 16128
law 16176
subst 16131 16127 16042 16175 16177
+ 16019 16055
+ 7712 16145
= 16179 16180
spec 16154 15986 16155
spec 16181 16118 16182
subst 16126 16128 16043 16178 16183
+ 16006 16016
+ 15999 16185
+ 16024 16037
+ 16019 16187
= 16188 16145
= 16187 1
+ 15995 16005
+ 15993 16191
+ 15989 16192
+ 15986 16193
+ 16002 16194
+ 16034 10129
+ 16031 16196
+ 16028 16197
+ 7712 16198
+ 16023 16199
= 16200 1
+ 16002 16193
+ 15986 16202
+ 16023 16198
+ 7712 16204
= 16205 16055
= 16204 1
+ 16002 16192
+ 15989 16208
+ 16023 16197
+ 16028 16210
= 16211 16062
= 16210 1
+ 16002 16191
+ 15993 16214
+ 16023 16196
+ 16031 16216
= 16217 16069
+ 16023 16071
+ 16023 1
+ 16034 16220
= 16219 16221
* 612 783
* 605 16223
* 112 16224
* 17 16225
+ 16226 8
+ 16226 1
+ 5 16228
= 16227 16229
all 16230
spec 34 16002 3793
spec 16231 15995 16232
spec 16222 16005 16233
refl 16215
law 16235
subst 16218 16214 16116 16234 16236
+ 16023 16069
+ 16031 16220
= 16238 16239
spec 16231 15993 16232
spec 16240 16191 16241
subst 16213 16215 16117 16237 16242
refl 16209
law 16244
subst 16212 16208 16117 16243 16245
+ 16023 16062
+ 16028 16220
= 16247 16248
spec 16231 15989 16232
spec 16249 16192 16250
subst 16207 16209 16118 16246 16251
refl 16203
law 16253
subst 16206 16202 16118 16252 16254
+ 16023 16055
+ 7712 16220
= 16256 16257
spec 16231 15986 16232
spec 16258 16193 16259
subst 16201 16203 16119 16255 16260
+ 16005 16016
+ 16002 16262
+ 10129 16037
+ 16023 16264
= 16265 16220
= 16264 1
+ 16005 16015
+ 15986 16268
+ 10129 16036
+ 7712 16270
= 16271 16055
= 16270 1
+ 16005 16014
+ 15989 16274
+ 10129 16035
+ 16028 16276
= 16277 16062
= 16276 1
+ 16005 15995
+ 15993 16280
+ 10129 16034
+ 16031 16282
= 16283 16069
+ 10129 1
+ 1 10129
= 16285 16286
spec 15 16005 3793
spec 16287 15995 16288
refl 16281
law 16290
subst 16284 16280 16191 16289 16291
+ 10129 16069
+ 16031 16285
= 16293 16294
* 112 10136
* 17 16296
+ 16297 8
+ 16297 1
+ 5 16299
= 16298 16300
all 16301
spec 34 16005 3793
spec 16302 15993 16303
spec 16295 15995 16304
subst 16279 16281 16192 16292 16305
refl 16275
law 16307
subst 16278 16274 16192 16306 16308
+ 10129 16062
+ 16028 16285
= 16310 16311
spec 16302 15989 16303
spec 16312 16014 16313
subst 16273 16275 16193 16309 16314
refl 16269
law 16316
subst 16272 16268 16193 16315 16317
+ 10129 16055
+ 7712 16285
= 16319 16320
spec 16302 15986 16303
spec 16321 16015 16322
subst 16267 16269 16194 16318 16323
refl 16263
law 16325
subst 16266 16262 16194 16324 16326
+ 16024 1
+ 16023 16285
= 16328 16329
+ 16226 5
+ 16331 1
= 16332 16227
all 16333
spec 23 16002 3793
spec 16334 16005 16335
spec 16330 16016 16336
subst 16190 16263 16195 16327 16337
subst 16190 16195 16119 16261 16338
refl 16186
law 16340
subst 16189 16185 16119 16339 16341
+ 16025 1
+ 16019 16328
= 16343 16344
+ 16149 5
+ 16346 1
= 16347 16150
all 16348
spec 23 15999 3793
spec 16349 16006 16350
spec 16345 16016 16351
subst 16115 16186 16120 16342 16352
subst 16115 16120 16043 16184 16353
refl 16111
law 16355
subst 16114 16110 16043 16354 16356
+ 16026 1
+ 10126 16343
= 16358 16359
+ 10149 5
+ 16361 1
= 16362 16076
all 16363
spec 23 15996 3793
spec 16364 16007 16365
spec 16360 16016 16366
subst 16039 16111 16044 16357 16367
subst 16039 16044 16012 16109 16368
+ 16008 15407
+ 16026 15413
= 16371 16358
= 15413 1
+ 15986 15995
* 15301 16374
+ 7712 16034
* 8305 16376
= 16377 1
+ 15989 15993
+ 16374 16379
+ 16028 16031
+ 16376 16381
= 16382 1
+ 15995 16379
+ 15986 16384
+ 16034 16381
+ 7712 16386
= 16387 16055
= 16386 1
+ 15995 15993
+ 15989 16390
+ 16034 16031
+ 16028 16392
= 16393 16062
+ 1 16034
= 16071 16395
spec 15 15995 3793
spec 16396 15993 16397
refl 16391
law 16399
subst 16394 16390 16014 16398 16400
+ 16034 16062
+ 16028 16071
= 16402 16403
* 458 783
* 112 16405
* 17 16406
+ 16407 8
+ 16407 1
+ 5 16409
= 16408 16410
all 16411
spec 34 15995 3793
spec 16412 15989 16413
spec 16404 15993 16414
subst 16389 16391 16015 16401 16415
refl 16385
law 16417
subst 16388 16384 16015 16416 16418
+ 16376 1
+ 7712 16071
= 16420 16421
* 17 15987
+ 16423 5
+ 16424 1
+ 16423 8
= 16425 16426
all 16427
spec 23 15986 3793
spec 16428 15995 16429
spec 16422 16379 16430
subst 16383 16385 16016 16419 16431
* 51 16374
* 458 16374
+ 16433 16434
* 51 16376
* 605 16376
+ 16436 16437
= 16438 1
+ 16374 16434
+ 16376 16437
= 16441 16420
= 16437 1
* 458 15986
* 458 15995
+ 16444 16445
* 605 7712
* 605 16034
+ 16447 16448
= 16449 1
+ 15989 16445
+ 16028 16448
= 16452 16062
= 16448 1
* 458 15994
* 1 16455
* 605 16033
* 5 16457
= 16458 59
= 16457 1
* 458 10148
* 5 16461
* 605 16032
* 17 16463
= 16464 70
= 16463 1
* 15987 605
* 16003 1
* 127 8449
= 16468 16469
* 10206 1
* 458 59
= 16471 16472
all 16473
spec 86 112 3793
spec 16474 458 16475
spec 16470 605 16476
* 3008 605
* 605 127
* 16479 612
= 16480 8373
spec 10178 112 10179
refl 16478
law 16483
subst 16481 3008 15987 16482 16484
= 1 16480
* 16479 1
* 605 3787
= 16487 16488
spec 10191 112 10192
spec 16489 605 16490
subst 16486 16478 16461 16491 16484
subst 16466 16478 16467 16485 16492
subst 16466 16467 15991 16477 16493
refl 16462
law 16495
subst 16465 16461 15991 16494 16496
* 10201 10148
spec 10203 10148 10204
* 10206 10148
* 8494 16032
* 1 16032
= 16501 16502
refl 16500
law 16504
subst 16503 10206 10201 10211 16505
= 1 16501
spec 10218 10148 10219
subst 16507 16500 16455 16508 16505
subst 16460 16500 16498 16506 16509
subst 16460 16498 16462 16499 16510
subst 16460 16462 15992 16497 16511
refl 16456
law 16513
subst 16459 16455 15992 16512 16514
* 7728 15994
* 12127 1
* 5 8449
= 16517 16518
spec 85 458 8368
spec 16519 15994 16520
* 7159 15994
* 7784 16033
* 1 16033
= 16523 16524
spec 10178 1 10179
refl 16522
law 16527
subst 16525 7159 7728 16526 16528
= 1 16523
spec 10191 1 10192
spec 7787 15994 16531
subst 16530 16522 16445 16532 16528
subst 16454 16522 16516 16529 16533
subst 16454 16516 16456 16521 16534
subst 16454 16456 15993 16515 16535
refl 16451
law 16537
subst 16453 16445 15993 16536 16538
+ 1 16448
= 16449 16540
= 16447 1
* 458 8359
* 1 16543
* 605 7711
* 5 16545
= 16546 59
= 16545 1
* 5 3008
* 17 16479
= 16550 70
refl 16549
law 16552
subst 16551 3008 15987 16482 16553
* 10201 112
spec 10203 112 10204
* 10206 112
* 8494 127
= 16558 9087
refl 16557
law 16560
subst 16559 10206 10201 10211 16561
= 1 16558
spec 10218 112 10219
subst 16563 16557 16543 16564 16561
subst 16548 16557 16555 16562 16565
subst 16548 16555 16549 16556 16566
subst 16548 16549 15988 16554 16567
refl 16544
law 16569
subst 16547 16543 15988 16568 16570
* 7728 8359
spec 16519 8359 16520
* 7159 8359
* 7784 7711
* 1 7711
= 16575 16576
refl 16574
law 16578
subst 16577 7159 7728 16526 16579
= 1 16575
spec 7787 8359 16531
subst 16581 16574 16444 16582 16579
subst 16542 16574 16572 16580 16583
subst 16542 16572 16544 16573 16584
subst 16542 16544 15989 16571 16585
refl 16446
law 16587
subst 16541 16444 15989 16586 16588
subst 16450 16451 16379 16539 16589
* 605 16055
+ 16447 8449
= 16591 16592
spec 10354 15986 10355
spec 16593 15995 16594
subst 16443 16446 16379 16590 16595
refl 16440
law 16597
subst 16442 16434 16379 16596 16598
+ 1 16437
= 16438 16600
= 16436 1
* 51 15986
* 51 15995
+ 16603 16604
* 51 7712
* 51 16034
+ 16606 16607
= 16608 1
+ 15986 16604
+ 7712 16607
= 16611 16055
spec 56 15995 3793
refl 16610
law 16614
subst 16612 16604 15995 16613 16615
+ 1 16607
= 16608 16617
spec 56 15986 3793
refl 16605
law 16620
subst 16618 16603 15986 16619 16621
subst 16609 16610 16374 16616 16622
* 51 16055
+ 16606 55
= 16624 16625
* 51 8
+ 256 55
= 16627 16628
all 16629
spec 74 51 3793
spec 16630 15986 16631
spec 16626 15995 16632
subst 16602 16605 16374 16623 16633
refl 16435
law 16635
subst 16601 16433 16374 16634 16636
subst 16439 16440 16380 16599 16637
spec 15587 16374 15588
subst 16378 16435 16380 16638 16639
subst 16378 16380 16016 16432 16640
* 15301 15406
* 8305 15412
= 16643 15585
= 15412 1
* 1 12127
+ 64 16646
* 16647 112
* 10392 127
= 16649 1
* 64 112
* 16646 112
+ 16651 16652
* 10155 127
+ 7715 16654
= 16655 1
+ 15986 16652
+ 7712 16654
= 16658 16055
= 16654 1
* 12127 112
* 1 16661
* 10154 127
* 5 16663
= 16664 59
= 16663 1
* 5 10174
* 612 127
* 17 16668
= 16669 70
spec 8455 112 8456
refl 16667
law 16672
subst 16670 10174 10148 16671 16673
spec 12131 112 12132
subst 16666 16667 15994 16674 16675
refl 16662
law 16677
subst 16665 16661 15994 16676 16678
* 10155 1
* 5 12129
= 16680 16681
spec 85 12127 8368
spec 16682 112 16683
subst 16660 16662 15995 16679 16684
refl 16657
law 16686
subst 16659 16652 15995 16685 16687
+ 1 16654
= 16655 16689
* 3010 1
* 5 70
= 16691 16692
spec 85 5 8368
spec 16693 112 16694
refl 16653
law 16696
subst 16690 16651 15986 16695 16697
subst 16656 16657 16374 16688 16698
* 10392 1
+ 16691 16680
= 16700 16701
+ 3972 5
* 16703 1
+ 7716 59
= 16704 16705
all 16706
spec 80 64 3793
spec 16707 16646 16708
spec 16702 112 16709
subst 16650 16653 16374 16699 16710
= 15412 9087
= 10121 1
+ 5 12127
* 16714 1
= 10464 1
+ 59 16517
= 10469 1
+ 64 16517
+ 3010 1
= 10473 16720
= 10468 1
* 5 8346
= 10478 1
* 64 605
spec 16693 605 16694
= 10483 8373
= 70 8341
spec 66 5 3793
spec 16728 1 16729
refl 2189
law 16731
subst 16727 59 64 16730 16732
= 1 10483
spec 7722 1 7723
spec 84 605 16735
subst 16734 2189 16723 16736 16732
subst 16724 2189 16725 16733 16737
subst 16724 16725 16646 16726 16738
= 10494 70
refl 16518
law 16741
subst 16740 8449 8346 8457 16742
spec 12131 1 12132
subst 16722 16518 16723 16743 16744
subst 16722 16723 16646 16739 16745
refl 16719
law 16747
subst 16721 16517 16646 16746 16748
+ 1 10468
= 10469 16750
refl 16717
law 16752
subst 16751 59 64 16730 16753
subst 16718 16719 16647 16749 16754
* 10463 1
+ 70 12129
= 16756 16757
spec 9826 12127 9827
spec 16758 1 16759
subst 16716 16717 16647 16755 16760
= 10121 64
= 10120 1
* 8305 5
= 10520 1
+ 256 7784
= 10523 1
+ 5 7784
= 10526 25
refl 16768
law 16770
subst 16769 7784 12127 12138 16771
+ 1 10231
= 10523 16773
spec 56 5 3793
refl 16766
law 16776
subst 16774 256 5 16775 16777
subst 16767 16768 16714 16772 16778
spec 8516 5 8522
subst 16765 16766 16714 16779 16780
= 10120 8341
refl 995
law 16783
subst 16782 866 8305 8329 16784
subst 16763 16764 16714 16781 16785
refl 15405
law 16787
subst 16762 995 16714 16786 16788
subst 16713 16715 16647 16761 16789
subst 16712 15405 16647 16790 15981
subst 16645 16648 16374 16711 16791
refl 16642
law 16793
subst 16644 15406 16374 16792 16794
* 1 15412
= 15413 16796
refl 15407
law 16798
subst 16797 656 15301 15349 16799
subst 16373 16642 16375 16795 16800
subst 16373 16375 16016 16641 16801
refl 16370
law 16803
subst 16372 15407 16016 16802 16804
+ 1 15413
= 15414 16806
= 15411 1
+ 15996 15999
* 8305 16809
+ 10126 16019
* 8407 16811
= 16812 1
+ 16809 16006
+ 16811 1
+ 10126 16145
= 16815 16816
spec 16364 15999 16365
spec 16817 16006 16818
* 51 16809
* 605 16809
+ 16820 16821
* 51 16811
* 612 16811
+ 16823 16824
= 16825 1
+ 16809 16821
+ 16811 16824
= 16828 16815
= 16824 1
+ 16005 16002
spec 16287 16002 16288
* 605 15996
* 605 15999
+ 16833 16834
* 612 10126
* 612 16019
+ 16836 16837
= 16838 1
+ 16005 16834
+ 10129 16837
= 16841 16285
= 16837 1
* 605 15998
* 1 16844
* 612 16018
* 5 16846
= 16847 59
= 16846 1
* 605 15997
* 5 16850
* 612 15990
* 17 16852
= 16853 70
= 16852 1
* 605 458
* 127 16856
* 612 605
* 458 16858
= 16859 7159
spec 8455 458 8456
refl 16857
law 16862
subst 16860 16856 15990 16861 16863
* 16003 458
* 10127 1
* 458 8454
= 16866 16867
spec 7788 605 7789
spec 16868 458 16869
* 16479 458
* 10414 605
= 16872 8346
spec 8455 127 8456
refl 16871
law 16875
subst 16873 16479 16003 16874 16876
= 1 16872
* 10414 1
* 612 7159
= 16879 16880
spec 12117 127 12118
spec 16881 458 16882
subst 16878 16871 16850 16883 16876
subst 16855 16871 16865 16877 16884
subst 16855 16865 16857 16870 16885
subst 16855 16857 16000 16864 16886
refl 16851
law 16888
subst 16854 16850 16000 16887 16889
* 12127 15997
spec 12131 15997 12132
* 7784 15997
* 10231 15990
* 1 15990
= 16894 16895
refl 16893
law 16897
subst 16896 7784 12127 12138 16898
= 1 16894
spec 12145 15997 12146
subst 16900 16893 16844 16901 16898
subst 16849 16893 16891 16899 16902
subst 16849 16891 16851 16892 16903
subst 16849 16851 16001 16890 16904
refl 16845
law 16906
subst 16848 16844 16001 16905 16907
* 8346 15998
* 8349 1
* 5 8454
= 16910 16911
spec 85 605 8368
spec 16912 15998 16913
* 8449 15998
* 8451 16018
* 1 16018
= 16916 16917
refl 16915
law 16919
subst 16918 8449 8346 8457 16920
= 1 16916
spec 12117 1 12118
spec 10190 15998 16923
subst 16922 16915 16834 16924 16920
subst 16843 16915 16909 16921 16925
subst 16843 16909 16845 16914 16926
subst 16843 16845 16002 16908 16927
refl 16840
law 16929
subst 16842 16834 16002 16928 16930
+ 1 16837
= 16838 16932
= 16836 1
* 605 7155
* 1 16935
* 612 7160
* 5 16937
= 16938 59
= 16937 1
* 5 16479
= 10415 70
refl 16941
law 16943
subst 16942 16479 16003 16874 16944
* 12127 127
spec 12131 127 12132
* 7784 127
* 10231 458
= 16949 7728
refl 16948
law 16951
subst 16950 7784 12127 12138 16952
= 1 16949
spec 12145 127 12146
subst 16954 16948 16935 16955 16952
subst 16940 16948 16946 16953 16956
subst 16940 16946 16941 16947 16957
subst 16940 16941 16004 16945 16958
refl 16936
law 16960
subst 16939 16935 16004 16959 16961
* 8346 7155
spec 16912 7155 16913
* 8449 7155
* 8451 7160
* 1 7160
= 16966 16967
refl 16965
law 16969
subst 16968 8449 8346 8457 16970
= 1 16966
spec 10190 7155 16923
subst 16972 16965 16833 16973 16970
subst 16934 16965 16963 16971 16974
subst 16934 16963 16936 16964 16975
subst 16934 16936 16005 16962 16976
refl 16835
law 16978
subst 16933 16833 16005 16977 16979
subst 16839 16840 16831 16931 16980
* 612 16073
+ 16836 8454
= 16982 16983
* 783 8
+ 11997 10236
= 16985 16986
all 16987
spec 74 605 3793
spec 16988 15996 16989
spec 16984 15999 16990
subst 16830 16835 16831 16981 16991
subst 16830 16831 16006 16832 16992
refl 16827
law 16994
subst 16829 16821 16006 16993 16995
+ 1 16824
= 16825 16997
= 16823 1
* 51 15996
* 51 15999
+ 17000 17001
* 51 10126
* 51 16019
+ 17003 17004
= 17005 1
+ 15996 17001
+ 10126 17004
= 17008 16073
spec 56 15999 3793
refl 17007
law 17011
subst 17009 17001 15999 17010 17012
+ 1 17004
= 17005 17014
spec 56 15996 3793
refl 17002
law 17017
subst 17015 17000 15996 17016 17018
subst 17006 17007 16809 17013 17019
* 51 16073
+ 17003 55
= 17021 17022
spec 16630 15996 16631
spec 17023 15999 17024
subst 16999 17002 16809 17020 17025
refl 16822
law 17027
subst 16998 16820 16809 17026 17028
subst 16826 16827 16814 16996 17029
spec 8516 16809 8522
subst 16813 16822 16814 17030 17031
subst 16813 16814 16008 16819 17032
* 8305 15403
* 8407 15410
= 17035 8514
= 15410 1
* 1 10201
+ 64 17038
* 17039 127
+ 3010 11915
* 17041 458
= 17042 1
* 64 127
* 17038 127
+ 17044 17045
* 11915 458
+ 10397 17047
= 17048 1
+ 15996 17045
+ 10126 17047
= 17051 16073
= 17047 1
* 10201 127
* 1 17054
* 8342 458
* 5 17056
= 17057 59
= 17056 1
* 5 7157
* 17 16856
= 17061 70
spec 10178 127 10179
refl 17060
law 17064
subst 17062 7157 15997 17063 17065
spec 10203 127 10204
subst 17059 17060 15998 17066 17067
refl 17055
law 17069
subst 17058 17054 15998 17068 17070
* 11915 1
* 5 8440
= 17072 17073
spec 85 10201 8368
spec 17074 127 17075
subst 17053 17055 15999 17071 17076
refl 17050
law 17078
subst 17052 17045 15999 17077 17079
+ 1 17047
= 17048 17081
spec 16693 127 16694
refl 17046
law 17084
subst 17082 17044 15996 17083 17085
subst 17049 17050 16809 17080 17086
* 17041 1
+ 16691 17072
= 17088 17089
spec 16707 17038 16708
spec 17090 127 17091
subst 17043 17046 16809 17087 17092
= 15410 7728
= 15409 1
+ 1 7728
* 5 17096
* 17 16714
= 17098 1
* 5 7728
+ 59 17100
* 17 12127
+ 69 17102
= 17103 1
+ 64 17100
+ 3010 17102
= 17106 16720
= 17102 1
* 64 458
spec 16693 458 16694
= 10111 8346
refl 1560
law 17112
subst 17111 59 64 16730 17113
= 1 10111
spec 84 458 16735
subst 17115 1560 17100 17116 17113
subst 17108 1560 17109 17114 17117
subst 17108 17109 17038 17110 17118
refl 17105
law 17120
subst 17107 17100 17038 17119 17121
+ 1 17102
= 17103 17123
refl 17101
law 17125
subst 17124 59 64 16730 17126
subst 17104 17105 17039 17122 17127
spec 9811 1 9812
spec 72 7728 17129
subst 17099 17101 17039 17128 17130
= 15409 70
= 995 1
* 15301 1
= 16764 1
+ 55 7159
= 16766 1
+ 1 7159
= 16768 8
refl 17138
law 17140
subst 17139 7159 7728 16526 17141
+ 1 7784
= 16766 17143
spec 56 1 3793
refl 17136
law 17146
subst 17144 55 1 17145 17147
subst 17137 17138 17096 17142 17148
spec 15587 1 15588
subst 17135 17136 17096 17149 17150
= 995 64
refl 14819
law 17153
subst 17152 656 15301 15349 17154
subst 17133 17134 17096 17151 17155
refl 15402
law 17157
subst 17132 14819 17096 17156 17158
subst 17095 17097 17039 17131 17159
subst 17094 15402 17039 17160 15757
subst 17037 17040 16809 17093 17161
refl 17034
law 17163
subst 17036 15403 16809 17162 17164
* 1 15410
= 15411 17166
refl 15404
law 17168
subst 17167 866 8305 8329 17169
subst 16808 17034 16810 17165 17170
subst 16808 16810 16008 17033 17171
refl 15408
law 17173
subst 16807 15404 16008 17172 17174
subst 15415 16370 16017 16805 17175
subst 15415 16017 16012 16369 17176
subst 16013 15408 16012 17177 17174
* 5 15990
* 1 17179
+ 17180 16646
+ 17038 17181
+ 64 17182
* 17183 4245
* 17 16020
* 5 17185
+ 17186 10155
+ 11915 17187
+ 3010 17188
+ 127 458
* 17189 17190
= 17191 1
+ 15986 15996
+ 17193 16042
+ 7712 10126
+ 17195 16047
= 17196 1
+ 17195 1
= 17198 16105
spec 16428 15996 16429
spec 17199 16042 17200
subst 17197 16052 16012 16103 17201
* 64 4245
* 17182 4245
+ 17203 17204
* 3010 17190
* 17188 17190
+ 17206 17207
= 17208 1
+ 17193 17204
+ 17195 17207
= 17211 17198
= 17207 1
+ 15989 15999
+ 17214 16117
+ 16028 16019
+ 17216 16122
= 17217 1
+ 17216 1
= 17219 16171
* 112 10127
* 17 17221
+ 17222 5
+ 17223 1
+ 17222 8
= 17224 17225
all 17226
spec 23 15989 3793
spec 17227 15999 17228
spec 17220 16117 17229
subst 17218 16134 16042 16169 17230
* 17038 4245
* 17181 4245
+ 17232 17233
* 11915 17190
* 17187 17190
+ 17235 17236
= 17237 1
+ 17214 17233
+ 17216 17236
= 17240 17219
= 17236 1
+ 15993 16002
+ 17243 16191
+ 16031 16023
+ 17245 16196
= 17246 1
+ 17245 1
= 17248 16239
* 458 16223
* 112 17250
* 17 17251
+ 17252 5
+ 17253 1
+ 17252 8
= 17254 17255
all 17256
spec 23 15993 3793
spec 17257 16002 17258
spec 17249 16191 17259
subst 17247 16215 16117 16237 17260
* 17180 4245
* 16646 4245
+ 17262 17263
* 17186 17190
* 10155 17190
+ 17265 17266
= 17267 1
+ 17243 17263
+ 17245 17266
= 17270 17248
= 17266 1
* 16646 127
+ 16652 17273
+ 16654 10398
= 17275 1
+ 15995 17273
+ 16034 10398
= 17278 16071
= 10398 1
* 1 16946
= 10409 59
= 10408 1
subst 17283 16941 16004 16945 16947
refl 17281
law 17285
subst 17282 16946 16004 17284 17286
spec 16682 127 16683
subst 17280 17281 16005 17287 17288
refl 17277
law 17290
subst 17279 17273 16005 17289 17291
+ 1 10398
= 17275 17293
refl 17274
law 17295
subst 17294 16652 15995 16685 17296
subst 17276 17277 16191 17292 17297
* 10155 128
+ 16654 16680
= 17299 17300
* 10158 8
* 10158 5
+ 17303 10432
= 17302 17304
all 17305
spec 74 16646 3793
spec 17306 112 17307
spec 17301 127 17308
subst 17272 17274 16191 17298 17309
refl 17269
law 17311
subst 17271 17263 16191 17310 17312
+ 1 17266
= 17267 17314
= 17265 1
* 17180 112
* 17180 127
+ 17317 17318
* 17186 127
* 17186 458
+ 17320 17321
= 17322 1
+ 15993 17318
+ 16031 17321
= 17325 16069
= 17321 1
* 17179 127
* 1 17328
* 17185 458
* 5 17330
= 17331 59
= 17330 1
* 15990 127
* 5 17334
* 16020 458
* 17 17336
= 17337 70
= 17336 1
* 458 16003
* 605 10127
= 17341 1
* 15997 605
* 15990 1
* 458 8449
= 17344 17345
spec 7788 458 7789
spec 17346 605 17347
* 7157 605
* 16856 612
= 17350 8373
refl 17349
law 17352
subst 17351 7157 15997 17063 17353
= 1 17350
* 16856 1
* 605 7159
= 17356 17357
spec 10191 127 10192
spec 17358 605 17359
subst 17355 17349 17340 17360 17353
subst 17342 17349 17343 17354 17361
subst 17342 17343 16000 17348 17362
* 458 16479
* 605 10414
= 17365 8449
refl 17364
law 17367
subst 17366 16479 16003 16874 17368
* 16020 1
* 605 8454
= 17370 17371
spec 10191 605 10192
spec 17372 127 17373
subst 17339 17364 17340 17369 17374
subst 17339 17340 16000 17363 17375
refl 17335
law 17377
subst 17338 17334 16000 17376 17378
* 17185 1
* 17 17370
= 17380 17381
spec 7722 15990 7723
spec 17382 127 17383
subst 17333 17335 16001 17379 17384
refl 17329
law 17386
subst 17332 17328 16001 17385 17387
* 17186 1
* 5 17380
= 17389 17390
spec 85 17179 8368
spec 17391 127 17392
subst 17327 17329 16002 17388 17393
refl 17324
law 17395
subst 17326 17318 16002 17394 17396
+ 1 17321
= 17322 17398
= 17320 1
* 17179 112
* 1 17401
* 17185 127
* 5 17403
= 17404 59
= 17403 1
* 15990 112
* 5 17407
* 16020 127
* 17 17409
= 17410 70
= 17409 1
* 458 10174
* 605 16668
= 17414 8449
refl 17413
law 17416
subst 17415 10174 10148 16671 17417
spec 17372 112 17373
subst 17412 17413 16461 17418 17419
subst 17412 16461 15991 16494 17420
refl 17408
law 17422
subst 17411 17407 15991 17421 17423
spec 17382 112 17383
subst 17406 17408 15992 17424 17425
refl 17402
law 17427
subst 17405 17401 15992 17426 17428
spec 17391 112 17392
subst 17400 17402 15993 17429 17430
refl 17319
law 17432
subst 17399 17317 15993 17431 17433
subst 17323 17324 17243 17397 17434
* 17186 128
+ 17320 17389
= 17436 17437
* 112 16223
* 17 17439
* 17440 8
* 17440 5
* 17440 1
+ 17442 17443
= 17441 17444
all 17445
spec 74 17180 3793
spec 17446 112 17447
spec 17438 127 17448
subst 17316 17319 17243 17435 17449
refl 17264
law 17451
subst 17315 17262 17243 17450 17452
subst 17268 17269 17244 17313 17453
* 17187 1
+ 17389 16680
= 17455 17456
+ 17440 5
* 17458 1
+ 17443 59
= 17459 17460
all 17461
spec 80 17180 3793
spec 17462 16646 17463
spec 17457 4245 17464
subst 17242 17264 17244 17454 17465
subst 17242 17244 16117 17261 17466
refl 17239
law 17468
subst 17241 17233 16117 17467 17469
+ 1 17236
= 17237 17471
= 17235 1
* 17038 112
+ 17474 17045
* 11915 127
+ 17476 17047
= 17477 1
+ 15989 17045
+ 16028 17047
= 17480 16062
refl 17479
law 17482
subst 17481 17045 15999 17077 17483
= 17477 17081
= 17476 1
* 1 16555
* 8342 127
* 5 17488
= 17489 59
= 17488 1
subst 17491 16549 15988 16554 16556
refl 17487
law 17493
subst 17490 16555 15988 17492 17494
spec 17074 112 17075
subst 17486 17487 15989 17495 17496
refl 17475
law 17498
subst 17485 17474 15989 17497 17499
subst 17478 17479 17214 17484 17500
* 11915 128
+ 17476 17072
= 17502 17503
* 11922 8
* 11922 5
* 11922 1
+ 17506 17507
= 17505 17508
all 17509
spec 74 17038 3793
spec 17510 112 17511
spec 17504 127 17512
subst 17473 17475 17214 17501 17513
refl 17234
law 17515
subst 17472 17232 17214 17514 17516
subst 17238 17239 17215 17470 17517
* 17188 1
+ 17072 17455
= 17519 17520
+ 11922 5
* 17522 1
+ 17507 59
= 17523 17524
all 17525
spec 80 17038 3793
spec 17526 17181 17527
spec 17521 4245 17528
subst 17213 17234 17215 17518 17529
subst 17213 17215 16042 17231 17530
refl 17210
law 17532
subst 17212 17204 16042 17531 17533
+ 1 17207
= 17208 17535
= 17206 1
+ 16651 17044
+ 7715 10397
= 17539 1
+ 15986 17044
+ 7712 10397
= 17542 16055
refl 17541
law 17544
subst 17543 17044 15996 17083 17545
+ 1 10397
= 17539 17547
refl 17538
law 17549
subst 17548 16651 15986 16695 17550
subst 17540 17541 17193 17546 17551
* 3010 128
+ 7715 16691
= 17553 17554
* 3972 8
* 3972 5
+ 17557 7716
= 17556 17558
all 17559
spec 74 64 3793
spec 17560 112 17561
spec 17555 127 17562
subst 17537 17538 17193 17552 17563
refl 17205
law 17565
subst 17536 17203 17193 17564 17566
subst 17209 17210 17194 17534 17567
* 17189 1
+ 16691 17519
= 17569 17570
spec 16707 17182 16708
spec 17571 4245 17572
subst 17192 17205 17194 17568 17573
subst 17192 17194 16012 17202 17574
* 17183 914
* 17189 1707
= 17577 17569
= 2245 11391
spec 15 127 3793
spec 17579 112 17580
refl 17576
law 17582
subst 17578 914 4245 17581 17583
* 1 1707
= 15400 17585
= 15399 1
* 16714 17096
* 10463 16714
= 17589 1
+ 17039 17181
+ 17041 1
+ 11915 1
+ 3010 17593
= 17592 17594
+ 16703 1
+ 3972 8
= 17596 17597
all 17598
spec 23 64 3793
spec 17599 17038 17600
spec 17595 17181 17601
* 12127 17096
+ 17097 17603
* 10154 16714
+ 17098 17605
= 17606 1
+ 17039 17603
+ 17041 17605
= 17609 17592
= 17605 1
+ 16646 17180
+ 10155 1
+ 1 10155
= 17613 17614
spec 15 16646 3793
spec 17615 17180 17616
* 12127 7728
+ 16517 17618
* 10154 12127
+ 10468 17620
= 17621 1
+ 16646 17618
+ 10155 17620
= 17624 17613
= 17620 1
* 5 16895
* 5 16020
* 17 17628
= 17629 1
* 64 15990
spec 16693 15990 16694
* 59 15990
* 69 16020
* 1 16020
= 17634 17635
refl 17633
law 17637
subst 17636 59 64 16730 17638
= 1 17634
spec 84 15990 16735
subst 17640 17633 17627 17641 17638
subst 17630 17633 17631 17639 17642
subst 17630 17631 17180 17632 17643
* 605 7728
* 5 17645
* 612 12127
* 17 17647
= 17648 70
= 17647 1
* 1 16856
* 5 16858
= 17652 59
refl 17651
law 17654
subst 17653 16856 15990 16861 17655
* 8346 458
spec 16912 458 16913
* 8449 458
* 8451 605
= 17660 8346
refl 17659
law 17662
subst 17661 8449 8346 8457 17663
= 1 17660
spec 10190 458 16923
subst 17665 17659 17645 17666 17663
subst 17650 17659 17657 17664 17667
subst 17650 17657 17651 17658 17668
subst 17650 17651 16895 17656 17669
refl 17646
law 17671
subst 17649 17645 16895 17670 17672
spec 12131 7728 12132
subst 17626 17646 17627 17673 17674
subst 17626 17627 17180 17644 17675
refl 17623
law 17677
subst 17625 17618 17180 17676 17678
+ 1 17620
= 17621 17680
refl 17619
law 17682
subst 17681 16517 16646 16746 17683
subst 17622 17623 17612 17679 17684
* 10154 8
+ 10468 12129
= 17686 17687
* 10157 8
* 10157 5
+ 17690 10423
= 17689 17691
all 17692
spec 74 12127 3793
spec 17693 1 17694
spec 17688 7728 17695
subst 17611 17619 17612 17685 17696
subst 17611 17612 17181 17617 17697
refl 17608
law 17699
subst 17610 17603 17181 17698 17700
+ 1 17605
= 17606 17702
refl 17604
law 17704
subst 17703 17097 17039 17131 17705
subst 17607 17608 17591 17701 17706
spec 16758 17096 16759
subst 17590 17604 17591 17707 17708
subst 17590 17591 17183 17602 17709
* 16714 14819
* 10463 995
= 17712 16756
refl 17711
law 17714
subst 17713 14819 17096 17156 17715
* 1 995
= 15399 17717
refl 14820
law 17719
subst 17718 995 16714 16786 17720
subst 17587 17711 17588 17716 17721
subst 17587 17588 17183 17710 17722
refl 14821
law 17724
subst 17586 14820 17183 17723 17725
subst 15401 17576 17184 17584 17726
subst 15401 17184 16012 17575 17727
subst 15401 16012 15408 17178 17728
subst 15401 15408 10120 15985 17729
mp 14822 15398 17730
mp 14818 3793 17731
intro 17732
gen 17733
mp 10038 10039 17734
intro 17735
dne 17736
mp 14787 3793 17737
intro 17738
gen 17739
mp 10038 10039 17740
intro 17741
dne 17742
mp 14756 3793 17743
intro 17744
gen 17745
mp 10038 10039 17746
intro 17747
dne 17748
intro 17749
intro 17750
intro 17751
gen 17752
gen 17753
gen 17754
gen 17755
gen 17756
mp 1745 14731 17757
intro 17758
mp 1233 3793 3793
intro 17760
intro 17761
mp 1235 3793 17762
intro 17763
dne 17764
spec 1128 112 3793
mp 1056 17766 3793
intro 17767
mp 1130 17765 17768
= 14357 112
= 14358 127
* 6203 612
= 17772 458
* 7157 783
= 17774 605
* 16856 816
= 17776 1
= 1 612
= 7083 1144
imp 17779 89
all 17780
imp 17781 89
+ 1149 816
= 17 17783
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
imp 17782 17788
imp 17789 89
imp 17790 89
imp 1140 17791
imp 17792 89
imp 17793 89
imp 270 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
= 7190 4668
imp 17803 89
all 17804
imp 17805 89
+ 4673 916
= 17 17807
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17806 17812
imp 17813 89
imp 17814 89
imp 4665 17815
imp 17816 89
imp 17817 89
imp 270 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
= 758 4668
imp 17827 89
all 17828
imp 17829 89
+ 4673 112
= 17 17831
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
imp 17830 17836
imp 17837 89
imp 17838 89
imp 4665 17839
imp 17840 89
imp 17841 89
imp 270 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
= 612 1
imp 17850 17851
imp 17826 17852
= 758 3051
imp 17854 89
all 17855
imp 17856 89
+ 3056 112
= 17 17858
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
imp 17857 17863
imp 17864 89
imp 17865 89
imp 3048 17866
imp 17867 89
imp 17868 89
imp 270 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 104
imp 3076 17878
all 17879
spec 1463 916 3793
spec 17880 605 17881
spec 17853 17 17882
mp 17802 17883 3793
mp 1169 17884 3793
refl 605
law 17886
subst 17778 605 17 17885 17887
* 7728 816
= 17889 112
= 1 605
= 6989 1181
imp 17892 89
all 17893
imp 17894 89
+ 1186 783
= 17 17896
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
imp 17895 17901
imp 17902 89
imp 17903 89
imp 1177 17904
imp 17905 89
imp 17906 89
imp 270 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
= 758 1144
imp 17916 89
all 17917
imp 17918 89
+ 1149 112
= 17 17920
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
imp 17919 17925
imp 17926 89
imp 17927 89
imp 1140 17928
imp 17929 89
imp 17930 89
imp 270 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 7144
imp 17802 17940
imp 17850 104
imp 4693 17942
all 17943
spec 1463 816 3793
spec 17944 458 17945
spec 17941 5 17946
mp 17915 17947 3793
mp 1206 17948 3793
refl 458
law 17950
subst 17891 458 5 17949 17951
* 70 816
= 17953 112
= 1119 1534
imp 17955 89
all 17956
imp 17957 89
+ 1539 612
= 17 17959
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 17958 17964
imp 17965 89
imp 17966 89
imp 1531 17967
imp 17968 89
imp 17969 89
imp 270 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
= 6989 1499
imp 17979 89
all 17980
imp 17981 89
+ 1504 783
= 17 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 17982 17988
imp 17989 89
imp 17990 89
imp 1496 17991
imp 17992 89
imp 17993 89
imp 270 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
imp 11503 3988
imp 18002 18003
imp 11447 104
imp 1206 18005
all 18006
spec 1463 612 3793
spec 18007 127 18008
spec 18004 1 18009
mp 17978 18010 3793
= 655 8865
imp 18012 89
all 18013
imp 18014 89
+ 8870 127
= 17 18016
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 18015 18021
imp 18022 89
imp 18023 89
imp 8864 18024
imp 18025 89
imp 18026 89
imp 270 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
+ 816 612
= 1131 18036
= 5239 10361
= 127 783
imp 18038 18039
= 11391 13
= 458 5
imp 18041 18042
all 18043
spec 46 112 3793
spec 18044 612 18045
spec 18040 816 18046
= 5937 1
+ 916 783
= 1 18049
refl 18036
law 18051
subst 18050 18036 916 3793 18052
subst 18048 916 18036 18053 3793
mp 18037 18047 18054
subst 18035 112 612 18055 3793
mp 6281 18011 18056
subst 3974 127 1 18057 3996
subst 17954 1 127 18058 3793
subst 17890 5 458 17952 18059
subst 17777 17 605 17888 18060
intro 18061
mp 1208 3793 3793
intro 18063
intro 18064
mp 1210 3793 18065
intro 18066
dne 18067
mp 1208 18062 18068
intro 18069
mp 1021 3793 3793
intro 18071
intro 18072
mp 1210 3793 18073
intro 18074
dne 18075
mp 1021 18070 18076
intro 18077
mp 1211 3793 3793
intro 18079
intro 18080
mp 1213 3793 18081
intro 18082
dne 18083
mp 1211 18078 18084
intro 18085
mp 1206 3793 3793
intro 18087
intro 18088
mp 1213 3793 18089
intro 18090
dne 18091
mp 1206 18086 18092
intro 18093
mp 1214 3793 3793
intro 18095
intro 18096
mp 1216 3793 18097
intro 18098
dne 18099
mp 1214 18094 18100
intro 18101
mp 1169 3793 3793
intro 18103
intro 18104
mp 1216 3793 18105
intro 18106
dne 18107
mp 1169 18102 18108
intro 18109
mp 1217 3793 3793
intro 18111
intro 18112
mp 1219 3793 18113
intro 18114
dne 18115
mp 1217 18110 18116
intro 18117
mp 1132 3793 3793
intro 18119
intro 18120
mp 1219 3793 18121
intro 18122
dne 18123
mp 1132 18118 18124
intro 18125
mp 1220 18126 3793
mp 17775 3793 18127
intro 18128
gen 18129
mp 1222 3793 18130
intro 18131
dne 18132
mp 17773 3793 18133
intro 18134
gen 18135
mp 1225 3793 18136
intro 18137
dne 18138
mp 17771 3793 18139
intro 18140
gen 18141
mp 1228 3793 18142
intro 18143
dne 18144
mp 17770 3793 18145
intro 18146
gen 18147
mp 1231 17769 18148
intro 18149
dne 18150
intro 18151
intro 18152
intro 18153
intro 18154
intro 18155
gen 18156
gen 18157
gen 18158
gen 18159
gen 18160
gen 18161
gen 18162
mp 1476 17759 18163
intro 18164
= 655 14640
imp 18166 89
all 18167
imp 18168 89
+ 14645 127
= 17 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18169 18175
imp 18176 89
imp 18177 89
imp 14638 18178
imp 18179 89
imp 18180 89
imp 270 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 14665 104
imp 18189 18190
all 18191
all 18192
imp 1463 18193
all 18194
imp 1363 104
imp 1304 18196
all 18197
all 18198
ind 1463
spec 1365 5 3793
mp 1304 18201 3793
subst 6255 51 1 14626 18202
intro 18203
intro 18204
gen 18205
gen 18206
mp 18199 18200 18207
= 17 397
imp 18209 89
imp 1021 18210
imp 18211 89
imp 18212 89
all 18213
= 169 925
imp 18215 89
all 18216
imp 18217 89
imp 18218 309
all 18219
all 18220
* 9263 5
s 18222
= 758 18223
imp 18224 89
all 18225
imp 18226 89
* 1 18223
+ 18228 112
= 17 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18227 18234
imp 18235 89
imp 18236 89
imp 18221 18237
imp 18238 89
imp 18239 89
imp 270 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
= 5 664
imp 18249 89
imp 6983 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18248 18255
spec 1434 17 3793
spec 18256 5 18257
mp 18189 18258 3793
= 17 664
imp 18260 89
imp 6983 18261
imp 18262 89
imp 18263 89
all 18264
= 655 18223
imp 18266 89
all 18267
imp 18268 89
+ 18228 127
= 17 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18269 18275
imp 18276 89
imp 18277 89
imp 18221 18278
imp 18279 89
imp 18280 89
imp 270 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
= 169 1065
imp 18290 89
all 18291
imp 18292 89
imp 18293 309
all 18294
all 18295
* 9385 5
s 18297
= 758 18298
imp 18299 89
all 18300
imp 18301 89
* 1 18298
+ 18303 112
= 17 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18302 18309
imp 18310 89
imp 18311 89
imp 18296 18312
imp 18313 89
imp 18314 89
imp 270 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
= 5 14819
imp 18324 89
imp 10036 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18323 18330
spec 1434 112 3793
spec 18331 5 18332
mp 18289 18333 3793
= 15416 1
mp 18260 3793 3793
intro 18336
intro 18337
mp 18262 3793 18338
intro 18339
dne 18340
subst 9870 17 664 18341 9935
= 15416 14819
imp 10036 6255
imp 952 18344
imp 6254 104
imp 1837 18346
all 18347
spec 18348 5 3793
spec 18345 1 18349
= 112 661
imp 18351 89
imp 987 18352
intro 5849
intro 18354
mp 18353 3793 18355
intro 18356
dne 18357
mp 987 18350 18358
mp 6983 3793 3793
intro 18360
intro 18361
mp 18262 3793 18362
intro 18363
dne 18364
mp 6983 18359 18365
refl 661
law 18367
subst 18343 5 1 18366 18368
subst 18335 664 17 18342 18369
mp 18351 3793 3793
intro 18371
intro 18372
mp 18353 3793 18373
intro 18374
dne 18375
subst 3875 661 17 18370 18376
mp 13495 3793 18377
intro 18378
gen 18379
mp 18265 18334 18380
intro 18381
dne 18382
mp 37 3793 18383
intro 18384
gen 18385
mp 18214 18259 18386
intro 18387
dne 18388
intro 18389
intro 18390
gen 18391
gen 18392
intro 18393
gen 18394
mp 18195 18208 18395
mp 1464 18165 18396
intro 18397
imp 18214 89
= 112 664
imp 18400 89
imp 6983 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
s 15416
= 7 18407
imp 18408 89
all 18409
imp 18410 89
* 1 18407
+ 18412 5
= 112 18413
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
imp 18411 18418
imp 18419 89
imp 18420 89
all 18421
= 458 282
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
imp 280 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
all 18432
spec 429 5 3793
spec 18433 1 18434
spec 427 112 18435
= 127 14819
imp 18437 89
imp 10036 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
spec 18441 1 3793
= 127 263
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 261 18449
imp 18450 89
= 605 282
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
imp 280 18456
imp 18457 89
= 605 301
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
imp 299 18463
imp 18464 89
imp 18458 18465
imp 991 18466
all 18467
all 18468
= 169 996
imp 18470 89
all 18471
imp 18472 89
+ 1001 17
= 127 18474
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
imp 18473 18479
imp 18480 89
imp 18481 89
imp 18469 18482
imp 18483 89
imp 18484 89
imp 18451 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
spec 6981 17 3793
s 8493
= 255 18492
imp 18493 89
all 18494
imp 18495 89
* 1 18492
+ 18497 51
= 112 18498
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
imp 18496 18503
imp 18504 89
* 293 127
s 18506
= 292 18507
imp 18508 89
all 18509
imp 18510 89
* 1 18507
+ 18512 290
= 458 18513
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
imp 18511 18518
imp 18519 89
imp 840 18520
imp 1394 18521
all 18522
all 18523
imp 18524 18421
imp 18525 89
imp 18526 89
imp 18505 18527
imp 18528 89
spec 18488 5 3793
mp 18505 3793 3793
= 7 477
imp 18532 89
all 18533
imp 18534 89
* 1 477
+ 18536 5
= 605 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18535 18542
imp 18543 89
+ 8865 1
* 12667 458
s 18546
= 18545 18547
imp 18548 89
all 18549
imp 18550 89
* 1 18547
+ 18552 2178
= 605 18553
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 18551 18558
imp 18559 89
imp 18544 18560
imp 9516 18561
* 293 605
s 18563
= 292 18564
imp 18565 89
all 18566
imp 18567 89
* 1 18564
+ 18569 290
= 612 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 18568 18575
imp 18576 89
imp 621 18577
imp 18293 18578
all 18579
spec 18580 5 3793
spec 18562 1 18581
= 2582 960
imp 18583 89
all 18584
imp 18585 89
= 758 5
imp 18587 89
all 18588
imp 18589 89
imp 5431 18590
imp 9706 18591
imp 108 13503
imp 12905 18593
all 18594
spec 125 6 3793
spec 18595 605 18596
spec 18592 866 18597
mp 1394 18598 3793
spec 102 605 3793
mp 18586 18599 18600
mp 14635 18582 18601
mp 840 18602 3793
intro 18603
intro 18604
gen 18605
gen 18606
mp 18524 3793 18607
mp 18420 18608 3793
intro 18609
mp 18526 18531 18610
intro 18611
mp 18529 18530 18612
intro 18613
mp 18490 18491 18614
intro 18615
mp 6983 3793 18616
+ 1399 1
* 1664 17
s 18619
= 18618 18620
imp 18621 89
all 18622
imp 18623 89
* 1 18620
+ 18625 1398
= 112 18626
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
imp 18624 18631
imp 18632 89
= 655 18620
imp 18634 89
all 18635
imp 18636 89
+ 18625 127
= 112 18638
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 18637 18643
imp 18644 89
* 9263 112
s 18646
= 924 18647
imp 18648 89
all 18649
imp 18650 89
* 1 18647
+ 18652 458
= 127 18653
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
imp 18651 18658
imp 18659 89
= 7 18647
imp 18661 89
all 18662
imp 18663 89
+ 18652 5
= 127 18665
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
imp 18664 18670
imp 18671 89
imp 18672 3875
imp 18660 18673
* 9385 127
s 18675
= 169 18676
imp 18677 89
all 18678
imp 18679 89
* 1 18676
+ 18681 17
= 458 18682
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
imp 18680 18687
imp 18688 89
= 7 18676
imp 18690 89
all 18691
imp 18692 89
+ 18681 5
= 458 18694
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
imp 18693 18699
imp 18700 89
imp 18701 104
imp 18689 18702
all 18703
= 169 477
imp 18705 89
all 18706
imp 18707 89
+ 18536 17
= 605 18709
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
imp 18708 18714
imp 18715 89
imp 18544 104
imp 18716 18717
all 18718
all 18719
= 612 555
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 553 18725
imp 18726 89
= 612 710
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
imp 709 18732
imp 18733 89
imp 18734 104
imp 18727 18735
all 18736
all 18737
all 18738
spec 723 17 3793
spec 18739 5 18740
spec 18720 654 18741
spec 18704 112 18742
spec 18674 664 18743
mp 18645 18744 3793
= 924 656
imp 18746 89
all 18747
imp 18748 89
= 6206 866
imp 18750 89
all 18751
imp 18752 89
s 15418
= 7 18754
imp 18755 89
all 18756
imp 18757 89
* 1 18754
+ 18759 5
= 127 18760
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 18758 18765
imp 18766 89
+ 996 1
= 18768 18647
imp 18769 89
all 18770
imp 18771 89
+ 18652 995
= 127 18773
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
imp 18772 18778
imp 18779 89
imp 18767 18780
imp 18753 18781
imp 14635 18521
all 18783
spec 18784 127 3793
spec 18782 1 18785
spec 92 654 3793
mp 18749 18786 18787
mp 18420 18788 3793
mp 18633 18745 18789
mp 18400 18617 18790
intro 18791
mp 18403 18444 18792
intro 18793
mp 18443 3793 18794
intro 18795
gen 18796
mp 18422 18436 18797
intro 18798
dne 18799
intro 18800
mp 1378 3793 3793
intro 18802
intro 18803
mp 1380 3793 18804
intro 18805
dne 18806
mp 1378 18801 18807
intro 18808
mp 873 3793 3793
intro 18810
intro 18811
mp 1380 3793 18812
intro 18813
dne 18814
mp 873 18809 18815
intro 18816
mp 1381 3793 3793
intro 18818
intro 18819
mp 1383 3793 18820
intro 18821
dne 18822
mp 1381 18817 18823
intro 18824
mp 270 3793 3793
intro 18826
intro 18827
mp 1383 3793 18828
intro 18829
dne 18830
mp 270 18825 18831
intro 18832
mp 1384 18833 3793
mp 18406 3793 18834
intro 18835
gen 18836
mp 1386 3793 18837
intro 18838
dne 18839
mp 18399 3793 18840
intro 18841
gen 18842
mp 1389 3793 18843
intro 18844
dne 18845
intro 18846
gen 18847
gen 18848
mp 1435 18398 18849
intro 18850
= 5 51
= 17 51
= 655 18492
imp 18854 89
all 18855
imp 18856 89
+ 18497 127
= 112 18858
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 18857 18863
imp 18864 89
= 7 18492
imp 18866 89
all 18867
imp 18868 89
+ 18497 5
= 112 18870
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
imp 18869 18875
imp 18876 89
imp 18877 6513
imp 18865 18878
s 8496
= 169 18880
imp 18881 89
all 18882
imp 18883 89
* 1 18880
+ 18885 17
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
imp 18905 104
imp 18893 18906
all 18907
= 605 555
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 553 18913
imp 18914 89
= 605 710
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 709 18920
imp 18921 89
imp 18922 104
imp 18915 18923
all 18924
all 18925
all 18926
spec 723 5 3793
spec 18927 1 18928
spec 721 0 18929
spec 18908 17 18930
spec 18879 51 18931
mp 1351 18932 3793
mp 270 18933 3793
intro 18934
mp 1351 3793 3793
intro 18936
intro 18937
mp 1353 3793 18938
intro 18939
dne 18940
mp 1351 18935 18941
intro 18942
mp 312 3793 3793
intro 18944
intro 18945
mp 1353 3793 18946
intro 18947
dne 18948
mp 312 18943 18949
intro 18950
mp 1354 3793 3793
intro 18952
intro 18953
mp 1356 3793 18954
intro 18955
dne 18956
mp 1354 18951 18957
intro 18958
mp 1356 3793 18828
intro 18960
dne 18961
mp 270 18959 18962
intro 18963
mp 1357 18964 3793
mp 18853 3793 18965
intro 18966
gen 18967
mp 1359 3793 18968
intro 18969
dne 18970
mp 18852 3793 18971
intro 18972
gen 18973
mp 1362 3793 18974
intro 18975
dne 18976
intro 18977
gen 18978
mp 1366 18851 18979
intro 18980
imp 204 89
spec 652 1 3793
spec 651 5 18983
mp 18982 18984 3793
mp 186 3793 18985
intro 18986
dne 18987
intro 18988
gen 18989
gen 18990
mp 1339 18981 18991
intro 18992
imp 274 1253
= 2 17
imp 18995 89
all 18996
imp 18997 89
= 1255 458
imp 952 1313
imp 19000 89
imp 19001 89
imp 18999 19002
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
imp 19013 89
all 19014
imp 19015 89
imp 18998 19016
imp 19017 89
imp 18994 19018
imp 19019 89
* 55 51
= 19021 1
+ 0 5
= 19023 5
+ 0 17
= 19025 17
= 19021 5
= 758 0
imp 19028 89
all 19029
imp 19030 89
imp 19031 1253
= 2 112
imp 19033 89
all 19034
imp 19035 89
= 1255 605
imp 1092 1313
imp 19038 89
imp 19039 89
imp 19037 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19036 19054
imp 19055 89
imp 19032 19056
imp 19057 89
imp 19027 19058
imp 1424 19059
imp 324 19060
imp 1459 19061
imp 19026 19062
= 1255 112
= 655 0
imp 19065 89
all 19066
imp 19067 89
imp 19068 1253
= 2 127
imp 19070 89
all 19071
imp 19072 89
= 1255 612
imp 1813 1313
imp 19075 89
imp 19076 89
imp 19074 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 19073 19091
imp 19092 89
imp 19069 19093
imp 19094 89
imp 1306 19095
imp 1021 19096
imp 1304 19097
imp 14116 19098
imp 19064 19099
all 19100
+ 0 127
= 19102 127
= 924 0
imp 19104 89
all 19105
imp 19106 89
imp 19107 1253
= 2 458
imp 19109 89
all 19110
imp 19111 89
= 1255 783
imp 1524 1313
imp 19114 89
imp 19115 89
imp 19113 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19112 19130
imp 19131 89
imp 19108 19132
imp 19133 89
imp 1306 19134
imp 6983 19135
imp 1304 19136
imp 1280 19137
imp 19103 19138
all 19139
all 19140
= 6206 0
imp 19142 89
all 19143
imp 19144 89
imp 19145 1253
= 2 605
imp 19147 89
all 19148
imp 19149 89
= 1255 816
imp 9241 1313
imp 19152 89
imp 19153 89
imp 19151 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 19150 19168
imp 19169 89
imp 19146 19170
imp 19171 89
imp 1306 19172
imp 1021 19173
imp 1304 19174
imp 952 19175
imp 18999 19176
all 19177
all 19178
all 19179
= 1119 0
imp 19181 89
all 19182
imp 19183 89
imp 19184 1124
= 2 612
imp 19186 89
all 19187
imp 19188 89
= 1255 916
imp 1304 1212
imp 19191 89
imp 19192 89
imp 1169 19193
imp 19194 89
imp 19195 89
imp 19190 19196
imp 19197 89
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19189 19210
imp 19211 89
imp 19185 19212
imp 19213 89
imp 1118 19214
imp 1021 19215
imp 1304 19216
imp 1092 19217
imp 19037 19218
all 19219
all 19220
all 19221
all 19222
spec 14306 0 14307
spec 19223 51 19224
spec 19180 5 19225
spec 19141 1 19226
spec 19101 51 19227
spec 19063 1 19228
spec 3 5 3793
mp 19024 19229 19230
mp 865 19231 3793
mp 324 19232 3793
mp 865 19233 3793
* 256 51
= 19235 1
= 19235 52
refl 19021
law 19238
subst 19237 55 1 17145 19239
subst 19236 52 1 8415 19240
mp 19022 19234 19241
mp 19020 3793 19242
intro 19243
gen 19244
mp 909 14047 19245
intro 19246
dne 19247
gen 19248
mp 1335 18993 19249
intro 19250
spec 181 605 3793
= 6989 5
imp 19253 89
all 19254
imp 19255 89
imp 2586 19256
imp 7166 19257
imp 108 8273
imp 7087 19259
all 19260
spec 125 866 3793
spec 19261 458 19262
spec 19258 605 19263
mp 1123 19264 3793
mp 1130 19265 17768
mp 14226 19252 19266
intro 19267
dne 19268
intro 19269
mp 1125 3793 19270
+ 783 605
= 19272 816
imp 6254 6297
imp 19274 89
imp 19275 89
imp 2703 19276
imp 19277 89
imp 19278 89
imp 9241 19279
imp 19280 89
imp 19281 89
imp 19273 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
spec 1230 112 3793
+ 612 458
= 19295 783
= 1119 1499
imp 19297 89
all 19298
imp 19299 89
+ 1504 612
= 17 19301
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
imp 19300 19306
imp 19307 89
imp 19308 89
imp 1496 19309
imp 19310 89
imp 19311 89
imp 270 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 15647 89
imp 10036 19321
imp 19322 89
imp 19323 89
imp 1559 19324
imp 19325 89
imp 19326 89
imp 19320 19327
imp 19328 89
imp 19329 89
imp 19296 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
spec 19291 17 3793
imp 15639 89
imp 6983 19340
imp 19341 89
imp 19342 89
imp 1092 19343
imp 19344 89
imp 19345 89
imp 7353 19346
imp 19347 89
imp 19348 89
imp 3859 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
spec 19336 5 3793
spec 19352 1 3793
mp 1056 3793 3793
mp 1092 3793 3793
mp 1118 18071 3793
intro 19359
mp 1638 6434 19360
intro 19361
mp 1755 19358 19362
intro 19363
mp 1758 19357 19364
intro 19365
mp 1761 19356 19366
intro 19367
mp 19354 19355 19368
intro 19369
mp 19338 19339 19370
intro 19371
mp 19293 19294 19372
intro 19373
intro 19374
mp 1233 19271 19375
intro 19376
intro 19377
intro 19378
intro 19379
intro 19380
intro 19381
gen 19382
gen 19383
gen 19384
gen 19385
gen 19386
gen 19387
gen 19388
mp 1248 19251 19389
intro 19390
mp 913 3793 6946
spec 181 5 3793
imp 108 18590
imp 1752 19394
spec 18595 1 18596
spec 19395 5 19396
mp 186 19397 3793
mp 204 19398 3793
mp 14051 19393 19399
intro 19400
dne 19401
intro 19402
mp 1048 19392 19403
intro 19404
intro 19405
gen 19406
gen 19407
mp 1054 19391 19408
intro 19409
imp 1390 89
all 19411
imp 19412 89
imp 910 19413
all 19414
imp 1363 89
all 19416
imp 19417 89
ind 910
spec 19416 51 3793
mp 324 19420 3793
intro 19421
mp 19418 19419 19422
imp 14665 89
all 19424
imp 19425 89
spec 19424 58 3793
s 9174
+ 19428 1
= 19429 14640
imp 19430 89
all 19431
imp 19432 89
+ 14645 9174
= 17 19434
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
imp 19433 19439
imp 19440 89
imp 19441 89
imp 14638 19442
imp 19443 89
imp 19444 89
imp 270 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
all 19451
imp 19452 89
imp 1424 19453
spec 906 5 3793
spec 19454 1 19455
mp 865 19456 3793
mp 904 19427 19457
intro 19458
mp 19426 3793 19459
intro 19460
gen 19461
mp 909 3793 19462
intro 19463
dne 19464
intro 19465
gen 19466
mp 19415 19423 19467
mp 911 19410 19468
intro 19469
* 656 127
s 19471
+ 19472 1
= 19473 14640
imp 19474 89
all 19475
imp 19476 89
+ 14645 19471
= 17 19478
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
imp 19477 19483
imp 19484 89
imp 19485 89
imp 14638 19486
imp 19487 89
imp 19488 89
imp 270 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
* 866 458
s 19498
+ 19499 1
= 19500 18223
imp 19501 89
all 19502
imp 19503 89
+ 18228 19498
= 17 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19504 19510
imp 19511 89
imp 19512 89
imp 18221 19513
imp 19514 89
imp 19515 89
imp 270 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
= 7 474
imp 19525 89
all 19526
imp 19527 89
* 1 474
+ 19529 5
= 605 19530
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
imp 19528 19535
imp 19536 89
imp 19537 289
imp 18218 19538
all 19539
all 19540
imp 19541 89
imp 19512 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
all 19548
imp 621 289
imp 18293 19550
all 19551
all 19552
imp 19553 89
imp 18311 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
* 392 17
= 816 785
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 782 19568
imp 19569 89
imp 19570 289
imp 776 19571
all 19572
all 19573
imp 19574 89
imp 772 19575
imp 19576 89
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
all 19581
imp 19582 89
all 19583
all 19584
spec 808 5 3793
spec 19585 1 19586
spec 806 392 19587
spec 19562 19563 19588
* 960 605
s 19590
+ 19591 1
= 19592 18298
imp 19593 89
all 19594
imp 19595 89
+ 18303 19590
= 17 19597
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 19596 19602
imp 19603 89
imp 19604 89
imp 18296 19605
imp 19606 89
imp 19607 89
imp 270 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
* 925 612
s 19617
+ 19618 1
= 19619 13401
imp 19620 89
all 19621
imp 19622 89
+ 13406 19617
= 17 19624
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
imp 19623 19629
imp 19630 89
imp 19631 89
imp 13399 19632
imp 19633 89
imp 19634 89
imp 270 19635
imp 19636 89
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
= 112 263
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
imp 261 19648
imp 19649 89
= 458 301
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
imp 299 19655
imp 19656 89
imp 18429 19657
imp 18293 19658
all 19659
all 19660
= 112 19597
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 19596 19666
imp 19667 89
imp 19668 89
imp 19661 19669
imp 19670 89
imp 19671 89
imp 19650 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
spec 19641 5 3793
spec 19675 1 3793
= 255 18880
imp 19680 89
all 19681
imp 19682 89
+ 18885 51
= 127 19684
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 19683 19689
imp 19690 89
= 325 866
imp 19692 89
all 19693
imp 19694 89
= 325 960
imp 19696 89
all 19697
imp 19698 89
* 51 127
s 19700
= 7 19701
imp 19702 89
all 19703
imp 19704 89
* 1 19701
+ 19706 5
= 458 19707
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
imp 19705 19712
imp 19713 89
imp 19714 18877
imp 19699 19715
spec 19540 0 3793
spec 19716 51 19717
spec 329 458 3793
mp 19695 19718 19719
mp 19691 19720 3793
mp 270 3793 19721
= 5 612
imp 19723 89
* 293 458
s 19725
= 292 19726
imp 19727 89
all 19728
imp 19729 89
* 1 19726
+ 19731 290
= 605 19732
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 19730 19737
imp 19738 89
= 13382 925
imp 19740 89
all 19741
imp 19742 89
= 12668 1065
imp 19744 89
all 19745
imp 19746 89
* 12667 605
s 19748
= 7 19749
imp 19750 89
all 19751
imp 19752 89
* 1 19749
+ 19754 5
= 612 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19753 19760
imp 19761 89
* 12667 127
s 19763
= 7 19764
imp 19765 89
all 19766
imp 19767 89
* 1 19764
+ 19769 5
= 458 19770
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 19768 19775
imp 19776 89
imp 19762 19777
imp 19747 19778
imp 792 19537
imp 13396 19780
all 19781
spec 19782 6 3793
spec 19779 58 19783
= 12668 6
imp 19785 89
all 19786
imp 19787 89
imp 18590 19788
spec 175 6 3793
spec 19789 612 19790
mp 991 19791 3793
mp 19743 19784 19792
= 758 816
imp 19794 89
all 19795
imp 19796 89
* 392 605
s 19798
= 7 19799
imp 19800 89
all 19801
imp 19802 89
* 1 19799
+ 19804 5
= 612 19805
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 19803 19810
imp 19811 89
= 18545 19749
imp 19813 89
all 19814
imp 19815 89
+ 19754 2178
= 612 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19816 19822
imp 19823 89
imp 19812 19824
imp 19797 19825
* 293 612
s 19827
= 292 19828
imp 19829 89
all 19830
imp 19831 89
* 1 19828
+ 19833 290
= 783 19834
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 19832 19839
imp 19840 89
imp 792 19841
imp 920 19842
all 19843
spec 19844 5 3793
spec 19826 1 19845
mp 991 19846 3793
all 19782
imp 1934 826
all 19849
all 19850
= 758 1065
imp 19852 89
all 19853
imp 19854 89
imp 717 19812
imp 19855 19856
imp 19851 19857
* 168 816
s 19859
= 7 19860
imp 19861 89
all 19862
imp 19863 89
* 1 19860
+ 19865 5
= 916 19866
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
imp 19864 19871
imp 19872 89
imp 19873 792
imp 1604 19874
all 19875
all 19876
imp 19537 792
imp 13396 19878
imp 19877 19879
all 19880
* 168 916
s 19882
= 7 19883
imp 19884 89
all 19885
imp 19886 89
* 1 19883
+ 19888 5
= 1057 19889
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
imp 19887 19894
imp 19895 89
imp 19896 825
imp 604 19897
all 19898
all 19899
imp 621 825
imp 833 19901
imp 19900 19902
all 19903
all 19904
* 168 1057
s 19906
= 7 19907
imp 19908 89
all 19909
imp 19910 89
* 1 19907
+ 19912 5
= 1178 19913
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 19911 19918
imp 19919 89
= 916 614
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
imp 611 19925
imp 19926 89
imp 19920 19927
imp 604 19928
all 19929
all 19930
= 783 736
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 734 19936
imp 19937 89
imp 19938 19873
imp 833 19939
imp 19931 19940
all 19941
all 19942
all 19943
* 168 1178
s 19945
= 7 19946
imp 19947 89
all 19948
imp 19949 89
* 1 19946
+ 19951 5
= 1141 19952
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
imp 19950 19957
imp 19958 89
imp 19959 621
imp 604 19960
all 19961
all 19962
imp 840 19896
imp 833 19964
imp 19963 19965
all 19966
all 19967
all 19968
all 19969
= 1170 818
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
imp 815 19975
imp 19976 89
imp 19977 621
imp 604 19978
all 19979
all 19980
= 1178 614
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
imp 611 19986
imp 19987 89
imp 840 19988
imp 833 19989
imp 19981 19990
all 19991
all 19992
all 19993
all 19994
all 19995
spec 849 458 3793
spec 19996 127 19997
spec 19970 112 19998
spec 19944 17 19999
spec 19905 960 20000
spec 19881 5 20001
spec 19858 1 20002
mp 19848 20003 3793
mp 18218 20004 3793
mp 289 20005 3793
mp 19537 19847 20006
mp 19739 19793 20007
intro 20008
imp 6255 89
imp 20010 18590
imp 121 20011
spec 210 5 3793
spec 20012 612 20013
= 758 6
imp 20015 89
all 20016
imp 20017 89
imp 20018 121
spec 361 5 3793
spec 20019 612 20020
mp 18218 20021 3793
mp 6998 20014 20022
mp 19724 20023 3793
mp 991 20009 20024
mp 308 3793 20025
intro 20026
* 6 17
s 20028
+ 20029 1
s 6
* 20031 127
s 20032
= 20030 20033
imp 20034 89
all 20035
imp 20036 89
* 1 20033
+ 20038 20028
= 458 20039
imp 20040 89
all 20041
imp 20042 89
imp 20043 89
imp 20037 20044
imp 20045 89
subst 6205 5 612 3793 6291
+ 1067 1
* 1938 127
s 20049
= 20048 20050
imp 20051 89
all 20052
imp 20053 89
* 1 20050
+ 20055 1066
= 458 20056
imp 20057 89
all 20058
imp 20059 89
imp 20060 89
imp 20054 20061
imp 20062 89
= 7 14823
imp 20064 89
all 20065
imp 20066 89
* 1 14823
+ 20068 5
= 127 20069
imp 20070 89
all 20071
imp 20072 89
imp 20073 89
imp 20067 20074
imp 20075 89
= 1119 14823
imp 20077 89
all 20078
imp 20079 89
+ 20068 612
= 127 20081
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20080 20086
imp 20087 89
= 6989 14849
imp 20089 89
all 20090
imp 20091 89
* 1 14849
+ 20093 783
= 458 20094
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 20092 20099
imp 20100 89
= 7 14849
imp 20102 89
all 20103
imp 20104 89
+ 20093 5
= 458 20106
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
imp 20105 20111
imp 20112 89
imp 20113 17851
imp 20101 20114
= 169 10560
imp 20116 89
all 20117
imp 20118 89
* 1 10560
+ 20120 17
= 605 20121
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
imp 20119 20126
imp 20127 89
= 7 10560
imp 20129 89
all 20130
imp 20131 89
+ 20120 5
= 605 20133
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
imp 20132 20138
imp 20139 89
imp 20140 104
imp 20128 20141
all 20142
= 169 19799
imp 20144 89
all 20145
imp 20146 89
+ 19804 17
= 612 20148
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
imp 20147 20153
imp 20154 89
imp 19812 104
imp 20155 20156
all 20157
all 20158
= 783 555
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
imp 553 20164
imp 20165 89
= 783 710
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 709 20171
imp 20172 89
imp 20173 104
imp 20166 20174
all 20175
all 20176
all 20177
spec 723 112 3793
spec 20178 17 20179
spec 20159 612 20180
spec 20143 605 20181
spec 20115 1 20182
* 925 458
s 20184
= 1119 20185
imp 20186 89
all 20187
imp 20188 89
* 1 20185
+ 20190 612
= 605 20191
imp 20192 89
all 20193
imp 20194 89
imp 20195 89
imp 20189 20196
imp 20197 89
= 6989 925
imp 20199 89
all 20200
imp 20201 89
= 7083 1065
imp 20203 89
all 20204
imp 20205 89
* 1065 605
s 20207
= 7 20208
imp 20209 89
all 20210
imp 20211 89
* 1 20208
+ 20213 5
= 612 20214
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
imp 20212 20219
imp 20220 89
imp 20221 20113
imp 20206 20222
spec 19782 612 3793
spec 20223 605 20224
spec 92 960 3793
mp 20202 20225 20226
mp 20198 20227 3793
mp 20088 20183 20228
= 169 518
imp 20230 89
all 20231
imp 20232 89
* 1 518
+ 20234 17
= 458 20235
imp 20236 89
all 20237
imp 20238 89
imp 20239 89
imp 20233 20240
imp 20241 89
subst 20242 5 612 3793 3793
mp 20076 20229 20243
subst 20063 605 1 20244 3793
subst 20046 612 5 20047 20245
mp 308 3793 20246
intro 20247
mp 19724 20027 20248
intro 20249
dne 20250
intro 20251
intro 20252
gen 20253
gen 20254
mp 18221 3793 20255
mp 19512 20256 3793
intro 20257
mp 19515 19722 20258
intro 20259
mp 19518 19679 20260
intro 20261
mp 19677 19678 20262
intro 20263
intro 20264
mp 19541 3793 3793
intro 20266
intro 20267
mp 19543 3793 20268
intro 20269
dne 20270
mp 19541 20265 20271
intro 20272
mp 19512 3793 3793
intro 20274
intro 20275
mp 19543 3793 20276
intro 20277
dne 20278
mp 19512 20273 20279
intro 20280
mp 19544 20281 3793
mp 19643 3793 20282
intro 20283
gen 20284
mp 19546 3793 20285
intro 20286
dne 20287
mp 19616 3793 20288
intro 20289
gen 20290
mp 19549 19589 20291
intro 20292
dne 20293
intro 20294
mp 772 3793 3793
intro 20296
intro 20297
mp 855 3793 20298
intro 20299
dne 20300
mp 772 20295 20301
intro 20302
mp 853 3793 3793
intro 20304
intro 20305
mp 855 3793 20306
intro 20307
dne 20308
mp 853 20303 20309
intro 20310
mp 856 3793 3793
intro 20312
intro 20313
mp 858 3793 20314
intro 20315
dne 20316
mp 856 20311 20317
intro 20318
mp 858 3793 18828
intro 20320
dne 20321
mp 270 20319 20322
intro 20323
mp 859 20324 3793
mp 19524 3793 20325
intro 20326
gen 20327
mp 861 3793 20328
intro 20329
dne 20330
mp 19497 3793 20331
intro 20332
gen 20333
mp 864 3793 20334
intro 20335
dne 20336
intro 20337
gen 20338
gen 20339
mp 907 19470 20340
intro 20341
* 392 612
s 20343
= 7 20344
imp 20345 89
all 20346
imp 20347 89
* 1 20344
+ 20349 5
= 783 20350
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20348 20355
imp 20356 89
imp 20357 89
all 20358
imp 825 89
all 20360
imp 20361 89
= 916 282
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 280 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
all 20372
spec 429 605 3793
spec 20373 458 20374
spec 20362 5 20375
= 169 20344
imp 20377 89
all 20378
imp 20379 89
+ 20349 17
= 783 20381
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
imp 20380 20386
imp 20387 89
* 654 783
s 20389
= 7 20390
imp 20391 89
all 20392
imp 20393 89
* 1 20390
+ 20395 5
= 816 20396
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
imp 20394 20401
imp 20402 89
* 654 605
s 20404
= 169 20405
imp 20406 89
all 20407
imp 20408 89
* 1 20405
+ 20410 17
= 612 20411
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
imp 20409 20416
imp 20417 89
= 7 20405
imp 20419 89
all 20420
imp 20421 89
+ 20410 5
= 612 20423
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
imp 20422 20428
imp 20429 89
imp 20430 104
imp 20418 20431
* 656 612
s 20433
= 169 20434
imp 20435 89
all 20436
imp 20437 89
* 1 20434
+ 20439 17
= 783 20440
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
imp 20438 20445
imp 20446 89
= 7 20434
imp 20448 89
all 20449
imp 20450 89
+ 20439 5
= 783 20452
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
imp 20451 20457
imp 20458 89
imp 20459 104
imp 20447 20460
all 20461
* 392 783
s 20463
= 169 20464
imp 20465 89
all 20466
imp 20467 89
* 1 20464
+ 20469 17
= 816 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20468 20475
imp 20476 89
= 7 20464
imp 20478 89
all 20479
imp 20480 89
+ 20469 5
= 816 20482
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
imp 20481 20487
imp 20488 89
imp 20489 104
imp 20477 20490
all 20491
all 20492
= 916 555
imp 20494 89
all 20495
imp 20496 89
imp 20497 89
imp 553 20498
imp 20499 89
= 916 710
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
imp 709 20505
imp 20506 89
imp 20507 104
imp 20500 20508
all 20509
all 20510
all 20511
spec 723 458 3793
spec 20512 127 20513
spec 20493 17 20514
spec 20462 1 20515
spec 20432 5 20516
imp 20403 20430
imp 1598 20518
imp 776 19874
all 20520
spec 20521 17 3793
spec 20519 1 20522
mp 1928 20523 3793
mp 20357 20524 3793
mp 18544 20517 20525
mp 18716 20526 3793
subst 20403 1 5 20527 3793
mp 20388 3793 20528
intro 20529
gen 20530
mp 20359 20376 20531
intro 20532
dne 20533
intro 20534
intro 20535
intro 20536
gen 20537
gen 20538
gen 20539
gen 20540
gen 20541
gen 20542
gen 20543
mp 850 20342 20544
intro 20545
imp 457 377
imp 338 20547
all 20548
+ 458 17
+ 20550 1
= 20551 5
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20549 20556
imp 20557 89
imp 20558 89
imp 338 20559
imp 20560 89
imp 20561 89
all 20562
+ 1788 1
= 20564 5
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
imp 380 20569
imp 20570 89
imp 20571 89
imp 338 20572
imp 20573 89
imp 20574 89
all 20575
imp 20576 89
spec 390 113 3793
spec 20577 5 20578
imp 825 289
imp 1394 20580
all 20581
all 20582
imp 20583 89
imp 1447 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
imp 792 743
imp 776 20593
all 20594
all 20595
imp 20596 89
all 20597
imp 10007 377
imp 338 20599
all 20600
imp 825 743
imp 1394 20602
all 20603
all 20604
imp 20605 89
all 20606
imp 20607 89
imp 2763 20608
imp 20601 20609
imp 338 20610
imp 19873 743
imp 604 20612
all 20613
all 20614
imp 20615 89
all 20616
imp 20617 89
imp 2586 20618
imp 380 20619
imp 338 20620
all 20621
= 1057 614
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 611 20627
imp 20628 89
imp 20629 743
imp 604 20630
all 20631
all 20632
imp 20633 89
all 20634
imp 20635 89
imp 5431 20636
imp 380 20637
imp 338 20638
all 20639
all 20640
spec 756 127 3793
spec 20641 112 20642
spec 20622 17 20643
spec 20611 1 20644
mp 338 20645 3793
mp 20549 20646 3793
= 2245 20550
imp 20648 89
all 20649
imp 20650 89
= 1126 1788
imp 20652 89
all 20653
imp 20654 89
imp 20568 2763
imp 20655 20656
= 2582 17
imp 20658 89
all 20659
imp 20660 89
imp 108 2586
imp 20661 20662
all 20663
spec 125 127 3793
spec 20664 4458 20665
spec 20657 1 20666
= 4458 4458
spec 20649 5 3793
refl 4458
law 20670
mp 20668 20669 20671
intro 20672
mp 20651 20667 20673
mp 20555 20674 3793
mp 2677 20647 20675
imp 19873 289
imp 991 20677
all 20678
all 20679
imp 20680 89
imp 14104 20681
imp 20682 89
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
all 20687
imp 20688 89
= 655 19428
imp 20690 89
all 20691
imp 20692 89
* 1 19428
+ 20694 127
= 5 20695
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
imp 20693 20700
imp 20701 89
= 127 19530
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
imp 19528 20707
imp 20708 89
= 112 19530
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 19528 20714
imp 20715 89
imp 20709 20716
imp 1394 20717
all 20718
all 20719
imp 20720 89
imp 20702 20721
imp 20722 89
imp 20723 89
all 20724
imp 10007 509
imp 338 20726
all 20727
imp 9001 590
imp 338 20729
all 20730
s 10041
= 169 20732
imp 20733 89
all 20734
imp 20735 89
* 1 20732
+ 20737 17
= 5 20738
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
imp 20736 20743
imp 20744 89
= 458 614
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
imp 611 20750
imp 20751 89
imp 20752 628
imp 991 20753
all 20754
all 20755
imp 20756 89
imp 20745 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 373 20762
imp 20731 20763
imp 586 20764
imp 373 462
imp 338 20766
all 20767
= 5 18709
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
imp 18708 20773
imp 20774 89
= 605 785
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
imp 782 20780
imp 20781 89
= 112 785
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
imp 782 20787
imp 20788 89
imp 20782 20789
imp 604 20790
all 20791
all 20792
imp 20793 89
imp 20775 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 457 20799
imp 20768 20800
imp 453 20801
all 20802
spec 644 1 3793
spec 643 5 20804
spec 20803 112 20805
spec 20765 17 20806
mp 334 20807 3793
mp 20728 20808 3793
= 20564 17
imp 20810 89
all 20811
imp 20812 89
= 113 1788
imp 20814 89
all 20815
imp 20816 89
= 128 9606
imp 20818 89
all 20819
imp 20820 89
+ 9606 1
= 20822 5
imp 20823 89
all 20824
imp 20825 89
imp 20826 728
imp 20821 20827
imp 108 2677
imp 5675 20829
all 20830
spec 125 17 3793
spec 20831 20550 20832
spec 20828 5 20833
+ 17 458
= 20835 20550
spec 20815 458 3793
spec 5259 458 5260
mp 20836 20837 20838
intro 20839
mp 20817 20834 20840
mp 20813 20841 3793
mp 117 20809 20842
= 6206 962
imp 20844 89
all 20845
imp 20846 89
+ 967 605
= 17 20848
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
imp 20847 20853
imp 20854 89
imp 19896 289
imp 956 20856
all 20857
all 20858
imp 20859 89
imp 20855 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
spec 20866 1 3793
imp 825 20716
imp 1394 20870
all 20871
all 20872
imp 20873 89
imp 20702 20874
imp 20875 89
spec 20684 17 3793
mp 20702 3793 3793
= 458 19805
imp 20879 89
all 20880
imp 20881 89
imp 20882 89
imp 19803 20883
imp 20884 89
= 127 19805
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
imp 19803 20890
imp 20891 89
imp 20885 20892
imp 9706 20893
= 458 785
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
imp 782 20899
imp 20900 89
imp 20782 20901
imp 956 20902
all 20903
spec 20904 5 3793
spec 20894 1 20905
mp 1394 20906 3793
* 392 816
s 20908
= 7 20909
imp 20910 89
all 20911
imp 20912 89
* 1 20909
+ 20914 5
= 916 20915
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
imp 20913 20920
imp 20921 89
imp 20922 20885
imp 9706 20923
imp 19896 20782
imp 956 20925
all 20926
spec 20927 5 3793
spec 20924 1 20928
mp 1394 20929 3793
mp 825 20930 3793
mp 20709 20907 20931
intro 20932
intro 20933
gen 20934
gen 20935
mp 20873 20878 20936
intro 20937
mp 20876 20877 20938
intro 20939
mp 20686 20869 20940
intro 20941
intro 20942
mp 20720 3793 3793
intro 20944
intro 20945
mp 20722 3793 20946
intro 20947
dne 20948
mp 20720 20943 20949
intro 20950
intro 20878
intro 20952
mp 20722 3793 20953
intro 20954
dne 20955
mp 20702 20951 20956
intro 20957
mp 20723 20958 3793
mp 20868 3793 20959
intro 20960
gen 20961
mp 20725 20843 20962
intro 20963
dne 20964
mp 20689 3793 20965
intro 20966
gen 20967
mp 20598 20676 20968
intro 20969
dne 20970
intro 20971
mp 20555 3793 3793
intro 20973
intro 20974
mp 20557 3793 20975
intro 20976
dne 20977
mp 20555 20972 20978
intro 20979
mp 20549 3793 3793
intro 20981
intro 20982
mp 20557 3793 20983
intro 20984
dne 20985
mp 20549 20980 20986
intro 20987
mp 20558 3793 3793
intro 20989
intro 20990
mp 20560 3793 20991
intro 20992
dne 20993
mp 20558 20988 20994
intro 20995
mp 338 3793 3793
intro 20997
intro 20998
mp 20560 3793 20999
intro 21000
dne 21001
mp 338 20996 21002
intro 21003
mp 20561 21004 3793
mp 20592 3793 21005
intro 21006
gen 21007
mp 20563 20579 21008
intro 21009
dne 21010
gen 21011
gen 21012
gen 21013
gen 21014
mp 809 20546 21015
intro 21016
imp 792 20716
imp 6677 21018
all 21019
all 21020
imp 21021 89
all 21022
imp 21023 89
imp 373 21024
all 21025
spec 21025 5 3793
spec 92 5 3793
mp 14056 21027 21028
intro 21029
= 169 654
imp 21031 89
all 21032
imp 21033 89
imp 21034 21018
all 21035
all 21036
imp 21037 89
all 21038
imp 21039 89
imp 516 21040
imp 21025 21041
all 21042
imp 274 744
all 21044
all 21045
imp 21046 89
all 21047
imp 21048 89
imp 18998 21049
ind 21025
= 0 282
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
imp 280 21056
imp 21057 89
imp 19537 21058
imp 274 21059
all 21060
all 21061
spec 21047 0 3793
imp 97 18590
imp 19031 21064
spec 18595 0 18596
spec 21065 5 21066
mp 274 21067 3793
spec 97 5 3793
mp 18998 21068 21069
mp 14051 19393 21070
intro 21071
dne 21072
intro 21073
intro 21074
gen 21075
gen 21076
mp 21062 21063 21077
intro 21078
intro 21079
mp 21050 21051 21080
mp 373 3793 3793
= 169 656
imp 21083 89
all 21084
imp 21085 89
imp 825 628
imp 21086 21087
all 21088
all 21089
imp 21090 89
all 21091
imp 21092 89
imp 19812 89
all 21094
imp 792 89
all 21096
imp 21097 89
= 816 282
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
imp 280 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
all 21108
spec 429 458 3793
spec 21109 127 21110
spec 21098 5 21111
imp 19873 20789
imp 870 21113
all 21114
all 21115
imp 21116 89
all 21117
imp 21118 89
* 654 458
s 21120
= 169 21121
imp 21122 89
all 21123
imp 21124 89
* 1 21121
+ 21126 17
= 5 21127
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
imp 21125 21132
imp 21133 89
imp 20901 20789
imp 776 21135
all 21136
all 21137
imp 21138 89
imp 21134 21139
imp 21140 89
imp 21141 89
all 21142
= 325 458
imp 21144 89
all 21145
imp 21146 89
= 59 605
imp 21148 89
all 21149
imp 21150 89
imp 10007 21151
imp 338 21152
all 21153
* 656 605
s 21155
= 169 21156
imp 21157 89
all 21158
imp 21159 89
* 1 21156
+ 21161 17
= 5 21162
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
imp 21160 21167
imp 21168 89
= 605 818
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 815 21174
imp 21175 89
= 112 818
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 815 21181
imp 21182 89
imp 21176 21183
imp 1394 21184
all 21185
all 21186
imp 21187 89
imp 21169 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 10007 21193
imp 21154 21194
imp 21147 21195
= 325 605
imp 21197 89
all 21198
imp 21199 89
= 59 612
imp 21201 89
all 21202
imp 21203 89
imp 373 21204
imp 338 21205
all 21206
= 5 20381
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 20380 21212
imp 21213 89
= 612 19866
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
imp 19864 21219
imp 21220 89
= 112 19866
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
imp 19864 21226
imp 21227 89
imp 21221 21228
imp 604 21229
all 21230
all 21231
imp 21232 89
imp 21214 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
imp 9001 21238
imp 21207 21239
imp 21200 21240
all 21241
= 783 614
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
imp 611 21247
imp 21248 89
imp 21249 628
imp 604 21250
all 21251
all 21252
imp 21253 89
imp 600 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
imp 373 21259
imp 593 21260
imp 586 21261
all 21262
all 21263
spec 644 5 3793
spec 21264 112 21265
spec 21242 17 21266
spec 21196 1 21267
mp 453 21268 3793
= 8 612
imp 21270 89
all 21271
imp 21272 89
imp 21273 21151
imp 338 21274
spec 21275 1 3793
mp 338 21276 3793
imp 2677 108
imp 5670 21278
spec 125 1 3793
spec 124 112 21280
spec 21279 458 21281
mp 457 21282 3793
mp 13167 21283 3793
mp 9001 21277 21284
intro 21285
intro 21286
gen 21287
mp 465 21269 21288
= 2582 127
imp 21290 89
all 21291
imp 21292 89
imp 5431 108
imp 6998 21294
spec 124 605 21280
spec 21295 112 21296
* 654 612
s 21298
= 7 21299
imp 21300 89
all 21301
imp 21302 89
* 1 21299
+ 21304 5
= 783 21305
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 21303 21310
imp 21311 89
= 8 783
imp 21313 89
all 21314
imp 21315 89
imp 21312 21316
imp 825 8278
all 21318
= 8 916
imp 21320 89
all 21321
imp 21322 89
imp 20369 21323
all 21324
all 21325
spec 649 605 3793
spec 21326 458 21327
spec 21319 17 21328
spec 21317 1 21329
mp 19812 21330 3793
mp 21273 21297 21331
mp 21293 21332 3793
mp 457 21289 21333
imp 19896 21183
imp 14635 21335
all 21336
all 21337
imp 21338 89
all 21339
imp 21340 89
spec 21339 1 3793
= 5 458
imp 21343 89
= 605 20482
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 20481 21349
imp 21350 89
= 127 20482
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
imp 20481 21356
imp 21357 89
imp 21351 21358
imp 5490 21359
= 458 19866
imp 21361 89
all 21362
imp 21363 89
imp 21364 89
imp 19864 21365
imp 21366 89
imp 21221 21367
imp 991 21368
all 21369
spec 21370 5 3793
spec 21360 1 21371
mp 776 21372 3793
* 392 916
s 21374
= 7 21375
imp 21376 89
all 21377
imp 21378 89
* 1 21375
+ 21380 5
= 1057 21381
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
imp 21379 21386
imp 21387 89
imp 21388 21351
imp 5490 21389
imp 19920 21221
imp 991 21391
all 21392
spec 21393 5 3793
spec 21390 1 21394
mp 776 21395 3793
mp 19873 21396 3793
mp 20901 21373 21397
intro 21398
spec 20012 458 20013
spec 20019 458 20020
mp 870 21401 3793
mp 12319 21400 21402
mp 21344 21403 3793
mp 776 21399 21404
mp 20789 3793 21405
intro 21406
* 6 783
s 21408
= 169 21409
imp 21410 89
all 21411
imp 21412 89
* 1 21409
+ 21414 17
= 127 21415
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
imp 21413 21420
imp 21421 89
subst 6205 5 458 3793 6291
* 866 816
s 21424
= 7 21425
imp 21426 89
all 21427
imp 21428 89
* 1 21425
+ 21430 5
= 916 21431
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
imp 21429 21436
imp 21437 89
* 960 783
s 21439
= 7 21440
imp 21441 89
all 21442
imp 21443 89
* 1 21440
+ 21445 5
= 127 21446
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21444 21451
imp 21452 89
= 655 21425
imp 21454 89
all 21455
imp 21456 89
+ 21430 127
= 916 21458
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 21457 21463
imp 21464 89
* 960 916
s 21466
= 924 21467
imp 21468 89
all 21469
imp 21470 89
* 1 21467
+ 21472 458
= 1057 21473
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
imp 21471 21478
imp 21479 89
= 7 21467
imp 21481 89
all 21482
imp 21483 89
+ 21472 5
= 1057 21485
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
imp 21484 21490
imp 21491 89
imp 21492 3875
imp 21480 21493
* 925 1057
s 21495
= 169 21496
imp 21497 89
all 21498
imp 21499 89
* 1 21496
+ 21501 17
= 1178 21502
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
imp 21500 21507
imp 21508 89
= 7 21496
imp 21510 89
all 21511
imp 21512 89
+ 21501 5
= 1178 21514
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 21513 21519
imp 21520 89
imp 21521 104
imp 21509 21522
all 21523
* 392 1178
s 21525
= 169 21526
imp 21527 89
all 21528
imp 21529 89
* 1 21526
+ 21531 17
= 1141 21532
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
imp 21530 21537
imp 21538 89
= 7 21526
imp 21540 89
all 21541
imp 21542 89
+ 21531 5
= 1141 21544
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 21543 21549
imp 21550 89
imp 21551 104
imp 21539 21552
all 21553
all 21554
= 1170 555
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 553 21560
imp 21561 89
= 1170 710
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
imp 709 21567
imp 21568 89
imp 21569 104
imp 21562 21570
all 21571
all 21572
all 21573
spec 723 816 3793
spec 21574 783 21575
spec 21555 458 21576
spec 21524 112 21577
spec 21494 1 21578
mp 21465 21579 3793
mp 21438 21580 3793
subst 21453 112 1 21581 3793
intro 21582
* 6 916
s 21584
= 169 21585
imp 21586 89
all 21587
imp 21588 89
* 1 21585
+ 21590 17
= 1057 21591
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
imp 21589 21596
imp 21597 89
subst 17891 458 5 21423 17951
subst 21598 5 458 21599 3793
mp 21438 21583 21600
subst 21422 458 5 21423 21601
mp 20789 3793 21602
intro 21603
mp 21344 21407 21604
intro 21605
dne 21606
intro 21607
intro 21608
gen 21609
gen 21610
mp 21116 21342 21611
intro 21612
intro 21613
mp 21138 3793 3793
intro 21615
intro 21616
mp 21140 3793 21617
intro 21618
dne 21619
mp 21138 21614 21620
intro 21621
mp 21134 3793 3793
intro 21623
intro 21624
mp 21140 3793 21625
intro 21626
dne 21627
mp 21134 21622 21628
intro 21629
mp 21141 21630 3793
mp 21341 3793 21631
intro 21632
gen 21633
mp 21143 21334 21634
intro 21635
dne 21636
mp 21119 3793 21637
intro 21638
gen 21639
mp 21095 21112 21640
intro 21641
dne 21642
mp 21093 3793 21643
intro 21644
gen 21645
mp 21023 21082 21646
intro 21647
dne 21648
intro 21649
= 25 168
imp 21651 89
all 21652
imp 21653 89
imp 186 108
imp 21654 21655
spec 124 193 21280
spec 21656 17 21657
spec 102 1 3793
mp 102 21658 21659
mp 516 21660 3793
mp 373 21650 21661
intro 21662
intro 21663
gen 21664
mp 21043 21081 21665
mp 21026 21030 21666
intro 21667
intro 21668
intro 21669
gen 21670
gen 21671
gen 21672
gen 21673
mp 757 21017 21674
intro 21675
+ 563 5
= 21677 458
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
imp 709 21682
imp 21683 89
+ 563 17
= 21685 458
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
imp 553 21690
imp 21691 89
= 758 21121
imp 21693 89
all 21694
imp 21695 89
* 21121 1
+ 21697 112
= 21698 605
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
imp 21696 21703
imp 21704 89
= 7 21121
imp 21706 89
all 21707
imp 21708 89
+ 21697 5
= 21710 605
imp 21711 89
all 21712
imp 21713 89
imp 21714 89
imp 21709 21715
imp 21716 89
imp 21717 6255
imp 21705 21718
* 21156 1
+ 21720 17
= 21721 612
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
imp 21160 21726
imp 21727 89
= 7 21156
imp 21729 89
all 21730
imp 21731 89
+ 21720 5
= 21733 612
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
imp 21732 21738
imp 21739 89
imp 21740 104
imp 21728 21741
all 21742
= 680 783
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
imp 679 21748
imp 21749 89
= 398 783
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
imp 396 21755
imp 21756 89
imp 21757 104
imp 21750 21758
all 21759
all 21760
spec 699 127 3793
spec 21761 275 21762
spec 21743 5 21763
spec 21719 1 21764
+ 21126 5
= 605 21766
imp 21767 89
all 21768
imp 21769 89
imp 21770 89
imp 21709 21771
imp 21772 89
imp 21773 21717
* 607 1
+ 21775 5
= 21776 612
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 611 21781
imp 21782 89
imp 621 21783
all 21784
= 783 282
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
imp 280 21790
imp 21791 89
= 412 783
imp 21793 89
all 21794
imp 21795 89
imp 21796 89
imp 280 21797
imp 21798 89
imp 21792 21799
all 21800
all 21801
spec 704 127 3793
spec 21802 112 21803
spec 21785 17 21804
spec 21774 5 21805
mp 562 21806 3793
mp 21692 21765 21807
spec 21774 1 21805
mp 717 21809 3793
mp 21684 21808 21810
intro 21811
intro 21812
gen 21813
gen 21814
gen 21815
gen 21816
gen 21817
mp 724 21676 21818
intro 21819
mp 280 3793 3793
intro 21821
intro 21822
mp 288 3793 21823
intro 21824
dne 21825
mp 280 3793 21826
mp 286 3793 3793
intro 21828
intro 21829
mp 288 3793 21830
intro 21831
dne 21832
spec 21687 1 3793
* 521 5
+ 21835 17
= 21836 1
subst 3974 127 282 3793 3996
= 21836 42
= 563 554
spec 66 276 3793
spec 21840 1 21841
refl 412
law 21843
subst 21839 411 281 21842 21844
subst 21837 282 127 21838 21845
mp 413 21834 21846
intro 21847
mp 21689 3793 21848
intro 21849
gen 21850
mp 285 21833 21851
intro 21852
dne 21853
mp 416 21827 21854
intro 21855
intro 21856
gen 21857
gen 21858
gen 21859
gen 21860
mp 705 21820 21861
intro 21862
imp 666 89
all 21864
+ 661 17
= 662 21866
= 5239 5258
imp 21868 14335
spec 18044 17 18045
spec 21869 661 21870
+ 15416 127
= 21872 1
+ 14819 112
+ 15416 112
= 21874 21875
imp 373 6255
imp 121 21877
spec 214 5 3793
spec 21878 1 21879
= 758 656
imp 21881 89
all 21882
imp 21883 89
+ 1398 112
= 21885 605
+ 14819 127
= 21887 605
imp 21888 204
imp 21886 21889
imp 13225 21890
+ 995 127
= 21892 612
+ 15759 458
= 21894 612
imp 21895 204
imp 21893 21896
imp 13325 21897
all 21898
= 6206 925
imp 21900 89
all 21901
imp 21902 89
+ 961 458
= 21904 783
+ 15608 17
= 21906 783
imp 21907 204
imp 21905 21908
imp 21903 21909
all 21910
all 21911
+ 926 112
= 21913 816
* 925 1
+ 21915 17
= 21916 816
imp 21917 204
imp 21914 21918
imp 13631 21919
all 21920
all 21921
all 21922
= 662 916
= 665 916
imp 21925 204
imp 21924 21926
imp 660 21927
all 21928
all 21929
all 21930
all 21931
spec 674 458 3793
spec 21932 127 21933
spec 21923 17 21934
spec 21912 112 21935
spec 21899 1 21936
spec 21891 5 21937
mp 21884 21938 3793
mp 666 21939 3793
mp 663 21940 3793
mp 108 21880 21941
= 21872 605
= 21874 605
imp 21944 373
imp 21943 21945
imp 9273 21946
+ 995 458
= 21948 612
+ 15759 127
= 21950 612
imp 21951 204
imp 21949 21952
imp 9395 21953
all 21954
+ 961 605
= 21956 783
imp 21957 21908
imp 13529 21958
all 21959
all 21960
spec 21923 112 21934
spec 21961 17 21962
spec 21955 5 21963
spec 21947 1 21964
mp 660 21965 3793
mp 663 21966 3793
mp 666 21967 3793
mp 204 21942 21968
subst 6205 5 1 21969 6291
subst 3011 1 5 21970 3969
refl 21866
law 21972
subst 21876 5 1 21971 21973
= 1 21885
refl 665
law 21976
subst 21975 665 458 3793 21977
subst 7144 665 21866 21974 21978
subst 21873 458 21866 21979 3793
mp 21867 21871 21980
mp 13495 3793 21981
intro 21982
gen 21983
mp 21865 3793 21984
intro 21985
dne 21986
mp 37 3793 21987
intro 21988
gen 21989
mp 683 3793 21990
intro 21991
dne 21992
intro 21993
mp 691 3793 3793
intro 21995
intro 21996
mp 693 3793 21997
intro 21998
dne 21999
mp 691 21994 22000
intro 22001
mp 396 3793 3793
intro 22003
intro 22004
mp 693 3793 22005
intro 22006
dne 22007
mp 396 22002 22008
intro 22009
mp 694 22010 3793
intro 22011
mp 684 3793 3793
intro 22013
intro 22014
mp 686 3793 22015
intro 22016
dne 22017
mp 684 22012 22018
intro 22019
mp 679 3793 3793
intro 22021
intro 22022
mp 686 3793 22023
intro 22024
dne 22025
mp 679 22020 22026
intro 22027
mp 687 22028 3793
intro 22029
intro 22030
gen 22031
gen 22032
gen 22033
gen 22034
mp 700 21863 22035
intro 22036
s 21872
+ 22038 1
= 22039 21872
imp 22040 89
all 22041
imp 22042 89
spec 181 662 3793
+ 21885 1
= 22045 21872
imp 22046 89
all 22047
imp 22048 89
= 22039 21885
imp 22050 89
all 22051
imp 22052 89
+ 15418 458
s 22054
+ 22055 1
+ 7145 127
= 22056 22057
imp 22058 89
all 22059
imp 22060 89
+ 22057 1
= 22062 5
imp 22063 89
all 22064
imp 22065 89
= 22056 5
imp 22067 89
all 22068
imp 22069 89
imp 22066 22070
imp 22061 22071
* 960 127
+ 22073 605
s 22074
+ 22075 1
= 22076 17
imp 22077 89
all 22078
imp 22079 89
= 22076 5
imp 22081 89
all 22082
imp 22083 89
imp 108 22084
imp 22080 22085
all 22086
s 662
spec 125 22088 3793
spec 22087 665 22089
spec 22072 662 22090
+ 15416 656
+ 22092 1
= 22093 21885
imp 22094 89
all 22095
imp 22096 89
= 22039 22092
imp 22098 89
all 22099
imp 22100 89
+ 15418 866
= 22056 22102
imp 22103 89
all 22104
imp 22105 89
+ 22102 1
= 22107 5
imp 22108 89
all 22109
imp 22110 89
imp 22111 22070
imp 22106 22112
+ 661 654
spec 22087 22114 22089
spec 22113 665 22115
+ 15416 654
+ 22117 1
= 22118 22092
imp 22119 89
all 22120
imp 22121 89
= 22039 22117
imp 22123 89
all 22124
imp 22125 89
+ 15418 656
= 22056 22127
imp 22128 89
all 22129
imp 22130 89
+ 22127 1
= 22132 5
imp 22133 89
all 22134
imp 22135 89
imp 22136 22070
imp 22131 22137
+ 661 392
spec 22087 22139 22089
spec 22138 22114 22140
= 22088 22139
= 22038 1
imp 22143 22070
spec 110 22088 3793
spec 22144 22139 22145
= 1 22117
addS 661 112
law 22148
refl 22139
law 22150
subst 22147 22139 22088 22149 22151
mp 22142 22146 22152
mp 22126 22141 22153
+ 15416 1
= 22155 15416
imp 22156 89
all 22157
imp 22158 89
+ 15418 1
= 22160 15418
imp 22161 89
all 22162
imp 22163 89
+ 15418 5
= 22132 22165
imp 22166 89
all 22167
imp 22168 89
imp 10002 22169
imp 22164 22170
+ 22073 1
= 22172 22073
imp 22173 89
all 22174
imp 22175 89
+ 22073 17
+ 22177 1
+ 22073 5
= 22178 22179
imp 22180 89
all 22181
imp 22182 89
imp 108 22183
imp 22176 22184
all 22185
+ 20184 1
= 22187 112
imp 22188 89
all 22189
imp 22190 89
+ 20184 17
+ 22192 1
= 22193 135
imp 22194 89
all 22195
imp 22196 89
imp 108 22197
imp 22191 22198
all 22199
all 22200
spec 144 661 3793
spec 22201 661 22202
spec 22186 392 22203
spec 22171 654 22204
spec 92 661 3793
mp 22159 22205 22206
mp 660 22207 3793
mp 22122 22154 22208
mp 22101 22116 22209
+ 1398 1
= 22211 21885
imp 22212 89
all 22213
imp 22214 89
= 22093 1398
imp 22216 89
all 22217
imp 22218 89
= 22107 7145
imp 22220 89
all 22221
imp 22222 89
+ 7145 1
= 22224 5
imp 22225 89
all 22226
imp 22227 89
imp 22228 22111
imp 22223 22229
+ 22073 960
+ 22231 1
= 22232 17
imp 22233 89
all 22234
imp 22235 89
= 22232 5
imp 22237 89
all 22238
imp 22239 89
imp 108 22240
imp 22236 22241
all 22242
spec 125 22114 3793
spec 22243 664 22244
spec 22230 665 22245
* 656 168
+ 22247 1
= 22248 1398
imp 22249 89
all 22250
imp 22251 89
= 22093 22247
imp 22253 89
all 22254
imp 22255 89
* 866 392
= 22107 22257
imp 22258 89
all 22259
imp 22260 89
+ 22257 1
= 22262 5
imp 22263 89
all 22264
imp 22265 89
imp 22266 22111
imp 22261 22267
* 654 6
spec 22243 22269 22244
spec 22268 664 22270
= 22114 22269
= 22092 1
imp 22273 22111
spec 110 22114 3793
spec 22274 22269 22275
= 1 22247
mulS 654 5
law 22278
refl 22269
law 22280
subst 22277 22269 22114 22279 22281
mp 22272 22276 22282
mp 22256 22271 22283
= 22262 995
imp 22285 89
all 22286
imp 22287 89
imp 18590 22288
imp 18753 22289
= 1119 960
imp 22291 89
all 22292
imp 22293 89
+ 10120 1
= 22295 961
imp 22296 89
all 22297
imp 22298 89
imp 108 22299
imp 22294 22300
all 22301
* 925 17
+ 22303 1
= 22304 148
imp 22305 89
all 22306
imp 22307 89
imp 108 22308
imp 9478 22309
all 22310
all 22311
spec 157 654 3793
spec 22312 654 22313
spec 22302 6 22314
spec 22290 1 22315
mp 18749 22316 18787
mp 186 22317 3793
mp 22252 22284 22318
mp 22219 22246 22319
= 665 665
spec 22213 17 3793
mp 22321 22322 21977
intro 22323
mp 22215 22320 22324
mp 22097 22210 22325
mp 22053 22091 22326
= 665 662
= 21885 1
imp 22329 22066
spec 110 665 3793
spec 22330 662 22331
= 1 21872
refl 662
law 22334
subst 22333 662 458 3793 22335
subst 22329 458 662 22336 3793
mp 22328 22332 22337
mp 22049 22327 22338
mp 22043 22044 22339
intro 22340
mp 186 22341 18985
intro 22342
dne 22343
intro 22344
intro 22345
intro 22346
gen 22347
gen 22348
gen 22349
gen 22350
gen 22351
gen 22352
mp 675 22037 22353
intro 22354
imp 3011 89
spec 210 1 3793
spec 209 5 22357
mp 204 22358 6905
imp 6255 121
spec 110 5 3793
spec 22360 1 22361
subst 3011 1 5 3793 3969
mp 104 22362 22363
mp 108 3793 22364
intro 22365
mp 22356 22359 22366
intro 22367
gen 22368
gen 22369
mp 653 22355 22370
intro 22371
+ 5 281
= 22373 127
spec 5668 281 3793
* 5 521
+ 17 22376
= 22377 1
spec 3940 281 3941
subst 22378 282 127 21838 22379
mp 22374 22375 22380
intro 22381
mp 5670 3793 22382
intro 22383
gen 22384
mp 285 21833 22385
intro 22386
dne 22387
intro 22388
gen 22389
gen 22390
gen 22391
gen 22392
mp 650 22372 22393
intro 22394
* 6 458
s 22396
* 22397 1
* 21121 17
s 22399
= 22398 22400
imp 22401 89
all 22402
imp 22403 89
imp 2490 22404
all 22405
imp 22406 89
all 22407
imp 204 462
imp 338 22409
all 22410
* 6 605
s 22412
* 22413 1
* 19799 17
s 22415
= 22414 22416
imp 22417 89
all 22418
imp 22419 89
imp 516 22420
all 22421
imp 22422 89
all 22423
imp 22424 89
imp 22411 22425
imp 453 22426
spec 535 17 3793
spec 22427 5 22428
mp 586 22429 3793
mp 593 22430 3793
+ 21126 112
= 5 22432
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
imp 21696 22437
imp 22438 89
imp 792 20789
imp 776 22440
all 22441
all 22442
imp 22443 89
imp 22439 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
s 21835
* 520 458
+ 22451 17
* 22450 22452
+ 458 22453
= 22454 555
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
imp 553 22459
imp 22460 89
* 21156 112
s 22462
* 21155 612
+ 22464 127
* 22463 22465
+ 612 22466
= 22467 614
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
imp 611 22472
imp 22473 89
imp 621 22474
imp 604 22475
all 22476
all 22477
imp 22478 89
imp 22461 22479
imp 22480 89
s 411
* 275 127
+ 22483 5
* 22482 22484
+ 127 22485
spec 22447 22486 3793
= 25 520
imp 22488 89
all 22489
imp 22490 89
imp 121 20018
spec 175 5 3793
spec 22492 275 22493
= 128 520
imp 22495 89
all 22496
imp 22497 89
imp 2677 121
imp 13136 22499
imp 108 728
imp 6682 22501
all 22502
spec 125 5 3793
spec 22503 112 22504
spec 22500 275 22505
mp 12910 22506 3793
+ 19700 1
= 22508 520
imp 22509 89
all 22510
imp 22511 89
= 128 19700
imp 22513 89
all 22514
imp 22515 89
* 51 458
= 2245 22517
imp 22518 89
all 22519
imp 22520 89
+ 22517 1
= 22522 5
imp 22523 89
all 22524
imp 22525 89
imp 22526 2677
imp 22521 22527
= 1126 17
imp 22529 89
all 22530
imp 22531 89
imp 108 2763
imp 22532 22533
all 22534
spec 125 112 3793
spec 22535 8496 22536
spec 22528 275 22537
= 112 8496
imp 3875 2677
spec 110 112 3793
spec 22540 8496 22541
= 1 19700
spec 56 112 3793
refl 8496
law 22545
subst 22543 8496 112 22544 22546
mp 22539 22542 22547
mp 22516 22538 22548
= 22522 661
imp 22550 89
all 22551
imp 22552 89
imp 2677 22553
imp 14685 22554
= 325 656
imp 22556 89
all 22557
imp 22558 89
+ 8493 1
= 22560 1398
imp 22561 89
all 22562
imp 22563 89
imp 108 22564
imp 22559 22565
all 22566
= 22560 148
imp 22568 89
all 22569
imp 22570 89
imp 108 22571
imp 586 22572
all 22573
all 22574
spec 157 51 3793
spec 22575 168 22576
spec 22567 112 22577
spec 22555 112 22578
mp 14681 22579 14694
spec 92 112 3793
mp 13742 22580 22581
mp 22512 22549 22582
mp 22498 22507 22583
mp 22491 22494 22584
mp 553 3793 22585
* 1 22484
+ 22587 127
* 22588 276
+ 22589 5
= 22486 22590
spec 22456 22588 3793
s 563
* 22593 22452
+ 458 22594
* 1 22452
+ 22596 458
* 22597 521
+ 22598 17
= 22595 22599
s 21697
* 21120 605
+ 22602 5
* 22601 22603
+ 605 22604
* 1 22603
+ 22606 605
* 22607 21121
+ 22608 5
= 22605 22609
all 22610
s 21720
* 21155 17
+ 22613 5
* 22612 22614
+ 17 22615
* 1 22614
+ 22617 17
* 22618 21156
+ 22619 5
= 22616 22620
all 22621
all 22622
spec 548 275 3793
spec 22623 127 22624
spec 22611 5 22625
spec 22600 1 22626
mp 22591 22592 22627
intro 22628
mp 22458 22586 22629
intro 22630
mp 22461 3793 22631
= 21775 22466
imp 22633 89
all 22634
imp 22635 89
* 20344 1
= 22637 5
imp 22638 89
all 22639
imp 22640 89
= 12221 20381
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 20380 22646
imp 22647 89
imp 22641 22648
imp 20388 22649
+ 22602 112
* 22400 22651
= 169 20390
imp 22653 89
all 22654
imp 22655 89
+ 20395 17
= 816 22657
imp 22658 89
all 22659
imp 22660 89
imp 22661 89
imp 22656 22662
imp 22663 89
* 20390 1
= 22665 5
imp 22666 89
all 22667
imp 22668 89
+ 816 5
= 22670 22657
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
imp 22656 22675
imp 22676 89
imp 22669 22677
imp 22664 22678
all 22679
= 169 20909
imp 22681 89
all 22682
imp 22683 89
+ 20914 17
= 916 22685
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 22684 22690
imp 22691 89
* 20909 1
= 22693 5
imp 22694 89
all 22695
imp 22696 89
+ 916 5
= 22698 22685
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
imp 22684 22703
imp 22704 89
imp 22697 22705
imp 22692 22706
all 22707
all 22708
= 1057 555
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
imp 553 22714
imp 22715 89
+ 1057 5
= 22717 555
imp 22718 89
all 22719
imp 22720 89
imp 22721 89
imp 553 22722
imp 22723 89
imp 567 22724
imp 22716 22725
all 22726
all 22727
all 22728
spec 581 605 3793
spec 22729 458 22730
spec 22709 5 22731
spec 22680 1 22732
spec 22650 22652 22733
mp 621 22734 3793
= 21775 22463
imp 22736 89
all 22737
imp 22738 89
* 866 612
s 22740
* 22741 127
s 22742
= 22637 22743
imp 22744 89
all 22745
imp 22746 89
* 22743 5
= 22637 22748
imp 22749 89
all 22750
imp 22751 89
imp 22747 22752
= 22665 17
imp 22754 89
all 22755
imp 22756 89
= 22665 69
imp 22758 89
all 22759
imp 22760 89
imp 22757 22761
all 22762
spec 358 22397 3793
spec 22763 22400 22764
spec 22753 22651 22765
* 6 612
s 22767
* 22768 1
= 22769 22743
imp 22770 89
all 22771
imp 22772 89
imp 2758 22773
spec 22774 5 3793
mp 604 22775 3793
mp 22739 22766 22776
mp 22636 22735 22777
intro 22778
intro 22779
gen 22780
gen 22781
mp 22478 22632 22782
intro 22783
mp 22481 22487 22784
intro 22785
mp 22449 3793 22786
intro 22787
gen 22788
mp 22408 22431 22789
intro 22790
dne 22791
intro 22792
intro 22793
intro 22794
gen 22795
gen 22796
gen 22797
gen 22798
mp 645 22395 22799
intro 22800
mp 553 3793 3793
intro 22802
intro 22803
mp 561 3793 22804
intro 22805
dne 22806
mp 553 3793 22807
mp 559 3793 3793
intro 22809
intro 22810
mp 561 3793 22811
intro 22812
dne 22813
= 5187 22432
imp 22815 89
all 22816
imp 22817 89
= 21697 17
imp 22819 89
all 22820
+ 21161 127
= 1488 22822
imp 22823 89
all 22824
imp 22825 89
* 8 21121
+ 22827 112
= 5187 22828
spec 22824 8 3793
* 18 21156
+ 22831 127
= 5258 22832
* 5 21121
+ 22834 112
subst 17778 605 22835 3793 17887
* 17 21156
+ 22837 127
+ 22838 1
= 22839 22832
* 21156 5
= 1 22841
refl 21697
law 22843
subst 22842 21697 17 3793 22844
subst 9870 17 21697 22845 9935
+ 22838 22841
= 22847 1
* 1 15997
+ 10201 112
+ 15998 22850
+ 5 22851
+ 7728 22852
+ 22849 22853
+ 1 22854
= 1 22832
= 22832 1
+ 15998 10201
+ 5 22858
+ 7728 22859
+ 22849 22860
+ 1 22861
+ 22862 112
+ 16018 8342
+ 17 22864
+ 12127 22865
+ 17179 22866
+ 5 22867
+ 22868 127
= 22869 1
+ 22861 112
+ 1 22871
+ 22867 127
+ 5 22873
= 22874 8
= 22873 1
+ 22860 112
+ 22849 22877
+ 22866 127
+ 17179 22879
+ 17179 1
= 22880 22881
= 22879 1
+ 22859 112
+ 7728 22884
+ 22865 127
+ 12127 22886
+ 12127 1
= 22887 22888
= 22886 1
+ 22858 112
+ 5 22891
+ 22864 127
+ 17 22893
= 22894 25
+ 22864 1
+ 8342 1
+ 16018 22897
= 22896 22898
+ 16148 5
+ 22900 1
+ 16148 8
= 22901 22902
all 22903
spec 23 15998 3793
spec 22904 10201 22905
spec 22899 112 22906
refl 22892
law 22908
subst 22895 22891 22851 22907 22909
+ 22865 1
+ 17 22896
= 22911 22912
spec 9782 22858 9783
spec 22913 112 22914
subst 22890 22892 22852 22910 22915
refl 22885
law 22917
subst 22889 22884 22852 22916 22918
+ 22866 1
+ 12127 22911
= 22920 22921
+ 10154 5
+ 22923 1
+ 10154 8
= 22924 22925
all 22926
spec 23 7728 3793
spec 22927 22859 22928
spec 22922 112 22929
subst 22883 22885 22853 22919 22930
refl 22878
law 22932
subst 22882 22877 22853 22931 22933
+ 22867 1
+ 17179 22920
= 22935 22936
+ 17185 5
+ 22938 1
+ 17185 8
= 22939 22940
all 22941
spec 23 22849 3793
spec 22942 22860 22943
spec 22937 112 22944
subst 22876 22878 22854 22934 22945
refl 22872
law 22947
subst 22875 22871 22854 22946 22948
+ 22868 1
+ 5 22935
= 22950 22951
spec 22 22861 9137
spec 22952 112 22953
subst 22870 22872 22855 22949 22954
= 22832 5239
= 22831 1
+ 15997 458
+ 51 22958
* 13 22959
+ 15990 605
+ 51 22961
* 9769 22962
= 22963 1
+ 22849 7728
+ 1 22965
+ 22966 22859
+ 17179 12127
+ 5 22968
+ 22969 22865
= 22970 1
+ 22965 22859
+ 1 22972
+ 22968 22865
+ 5 22974
= 22975 8
+ 22968 1
+ 17179 22888
= 22977 22978
spec 22942 7728 22943
spec 22979 22859 22980
refl 22973
law 22982
subst 22976 22972 22861 22981 22983
+ 22969 1
+ 5 22977
= 22985 22986
spec 22 22965 9137
spec 22987 22859 22988
subst 22971 22973 22862 22984 22989
* 1 22959
* 5 22959
+ 22991 22992
* 5 22962
* 17 22962
+ 22994 22995
= 22996 1
+ 22966 22992
+ 22969 22995
= 22999 22985
= 22995 1
* 5 22958
+ 8411 23002
* 17 22961
+ 9025 23004
= 23005 1
+ 5 23002
+ 17 23004
= 23008 25
+ 15990 1
* 17 23010
+ 16018 70
= 23011 23012
spec 9811 15997 9812
spec 23013 458 23014
refl 23007
law 23016
subst 23009 23002 22858 23015 23017
+ 1 23004
= 23005 23019
refl 23003
law 23021
subst 23020 8411 5 9804 23022
subst 23006 23007 22859 23018 23023
spec 9810 22958 9813
subst 23001 23003 22859 23024 23025
refl 22998
law 23027
subst 23000 22992 22859 23026 23028
+ 1 22995
= 22996 23030
= 22994 1
* 1 22958
+ 52 23033
* 5 22961
+ 8411 23035
= 23036 1
+ 1 23033
+ 5 23035
= 23039 8
* 5 23010
+ 17179 59
= 23041 23042
spec 73 15997 8422
spec 23043 458 23044
refl 23038
law 23046
subst 23040 23033 22965 23045 23047
+ 1 23035
= 23036 23049
refl 23034
law 23051
subst 23050 52 1 8415 23052
subst 23037 23038 22966 23048 23053
spec 8421 22958 8423
subst 23032 23034 22966 23054 23055
refl 22993
law 23057
subst 23031 22991 22966 23056 23058
subst 22997 22998 22967 23029 23059
* 9769 1
+ 59 70
= 23061 23062
spec 79 5 9097
spec 23063 22959 23064
subst 22964 22993 22967 23060 23065
subst 22964 22967 22862 22990 23066
* 13 21121
* 9769 21156
= 23069 23061
= 21156 1
+ 22958 51
+ 22961 51
= 23073 1
+ 15997 15301
+ 15990 325
+ 51 23010
= 23076 23077
+ 16020 8
+ 16020 1
+ 5 23080
= 23079 23081
all 23082
spec 34 15997 3793
spec 23083 51 23084
spec 23078 458 23085
+ 15997 2904
+ 15990 2301
= 23088 23010
refl 23087
law 23090
subst 23089 2904 15301 15332 23091
+ 22961 1
+ 15990 1126
= 23093 23094
+ 16020 5
+ 23096 1
= 23097 23079
all 23098
spec 23 15997 3793
spec 23099 458 23100
spec 23095 51 23101
subst 23074 23087 23075 23092 23102
subst 23074 23075 22959 23086 23103
s 22958
= 1 23073
+ 22958 0
s 23107
+ 22961 0
s 23109
= 23110 193
add0 22958
law 23112
refl 23108
law 23114
subst 23111 23107 22958 23113 23115
addS 22958 0
law 23117
subst 23074 23108 23105 23116 23118
refl 23072
law 23120
subst 23106 23072 23105 23119 23121
= 21156 193
= 21155 1
* 5613 458
* 15301 605
= 23126 1
+ 458 15997
spec 15330 15997 15331
+ 22517 15997
+ 12241 15990
+ 1 15990
= 23131 23132
spec 56 458 3793
refl 23130
law 23135
subst 23133 22517 458 23134 23136
= 17134 17136
spec 8520 127 8521
spec 23138 458 23139
subst 23127 23130 23128 23137 23140
subst 23127 23128 22958 23129 23141
= 21155 8346
= 656 1
spec 17579 51 17580
= 1 2904
= 2904 1
= 15336 193
add0 127
law 23149
refl 5634
law 23151
subst 23148 5633 127 23150 23152
addS 127 0
law 23154
subst 23147 5634 654 23153 23155
refl 4966
law 23157
subst 23146 4966 654 23156 23158
subst 23144 4966 5613 23145 23159
refl 21120
law 23161
subst 23143 654 5613 23160 23162
subst 23124 23125 22958 23142 23163
refl 21121
law 23165
subst 23123 21120 22958 23164 23166
subst 23071 23105 23072 23122 23167
subst 23071 23072 22959 23104 23168
refl 23068
law 23170
subst 23070 21121 22959 23169 23171
= 22831 21161
spec 3940 1 3941
refl 22827
law 23175
subst 23173 8 13 23174 23176
subst 22957 23068 22960 23172 23177
subst 22957 22960 22862 23067 23178
refl 22828
law 23180
subst 22956 22827 22862 23179 23181
subst 22857 22863 22855 22955 23182
subst 22856 22828 22855 23183 23181
+ 22852 22966
+ 8342 127
+ 16018 23186
+ 17 23187
+ 23188 22969
= 23189 1
+ 7728 22851
+ 22849 23191
+ 1 23192
+ 5 23193
+ 12127 23187
+ 17179 23195
+ 5 23196
+ 17 23197
= 23198 1
+ 5 23192
+ 1 23200
+ 17 23196
+ 5 23202
= 23203 8
= 23202 1
+ 5 23191
+ 22849 23206
+ 17 23195
+ 17179 23208
= 23209 22881
+ 17 22888
+ 12127 25
= 23211 23212
+ 5 113
= 9780 23214
all 23215
spec 34 5 3793
spec 23216 7728 23217
spec 23213 22851 23218
refl 23207
law 23220
subst 23210 23206 22853 23219 23221
+ 17 22881
+ 17179 25
= 23223 23224
spec 23216 22849 23217
spec 23225 23191 23226
subst 23205 23207 22854 23222 23227
refl 23201
law 23229
subst 23204 23200 22854 23228 23230
spec 23216 1 23217
spec 32 23192 23232
subst 23199 23201 22855 23231 23233
+ 22851 22966
+ 5 23235
+ 23187 22969
+ 17 23237
= 23238 25
= 23237 1
+ 7728 22850
+ 22849 23241
+ 1 23242
+ 15998 23243
+ 12127 23186
+ 17179 23245
+ 5 23246
+ 16018 23247
= 23248 1
+ 15998 23242
+ 1 23250
+ 16018 23246
+ 5 23252
= 23253 8
= 23252 1
+ 15998 23241
+ 22849 23256
+ 16018 23245
+ 17179 23258
= 23259 22881
+ 16018 22888
+ 16018 1
+ 12127 23262
= 23261 23263
+ 16148 1
+ 5 23265
= 22902 23266
all 23267
spec 34 15998 3793
spec 23268 7728 23269
spec 23264 22850 23270
refl 23257
law 23272
subst 23260 23256 23191 23271 23273
+ 16018 22881
+ 17179 23262
= 23275 23276
spec 23268 22849 23269
spec 23277 23241 23278
subst 23255 23257 23192 23274 23279
refl 23251
law 23281
subst 23254 23250 23192 23280 23282
+ 16018 8
+ 5 23262
= 23284 23285
spec 23268 1 23269
spec 23286 23242 23287
subst 23249 23251 23193 23283 23288
+ 22850 22966
+ 15998 23290
+ 23186 22969
+ 16018 23292
= 23293 23262
= 23292 1
+ 7728 112
+ 22849 23296
+ 1 23297
+ 10201 23298
+ 12127 127
+ 17179 23300
+ 5 23301
+ 8342 23302
= 23303 1
+ 10201 23297
+ 1 23305
+ 8342 23301
+ 5 23307
= 23308 8
= 23307 1
+ 10201 23296
+ 22849 23311
+ 8342 23300
+ 17179 23313
= 23314 22881
+ 8342 22888
+ 12127 22897
= 23316 23317
+ 8436 8
+ 5 15530
= 23319 23320
all 23321
spec 34 10201 3793
spec 23322 7728 23323
spec 23318 112 23324
refl 23312
law 23326
subst 23315 23311 23241 23325 23327
+ 8342 22881
+ 17179 22897
= 23329 23330
spec 23322 22849 23323
spec 23331 23296 23332
subst 23310 23312 23242 23328 23333
refl 23306
law 23335
subst 23309 23305 23242 23334 23336
+ 8342 8
+ 5 22897
= 23338 23339
spec 23322 1 23323
spec 23340 23297 23341
subst 23304 23306 23243 23337 23342
+ 112 22966
+ 10201 23344
+ 127 22969
+ 8342 23346
= 23347 22897
= 23346 1
+ 112 22965
+ 1 23350
+ 127 22968
+ 5 23352
= 23353 8
= 23352 1
+ 112 7728
+ 22849 23356
+ 127 12127
+ 17179 23358
= 23359 22881
spec 5240 7728 5241
refl 23357
law 23362
subst 23360 23356 23296 23361 23363
+ 127 22881
+ 17179 128
= 23365 23366
spec 5252 22849 5253
spec 23367 7728 23368
subst 23355 23357 23297 23364 23369
refl 23351
law 23371
subst 23354 23350 23297 23370 23372
spec 5252 1 5253
spec 9070 22965 23374
subst 23349 23351 23298 23373 23375
refl 23345
law 23377
subst 23348 23344 23298 23376 23378
+ 23186 1
+ 8342 128
= 23380 23381
+ 8436 5
+ 23383 1
= 23384 23319
all 23385
spec 23 10201 3793
spec 23386 112 23387
spec 23382 22966 23388
subst 23295 23345 23299 23379 23389
subst 23295 23299 23243 23343 23390
refl 23291
law 23392
subst 23294 23290 23243 23391 23393
+ 23187 1
+ 16018 23380
= 23395 23396
spec 22904 22850 22905
spec 23397 22966 23398
subst 23240 23291 23244 23394 23399
subst 23240 23244 23193 23289 23400
refl 23236
law 23402
subst 23239 23235 23193 23401 23403
+ 23188 1
+ 17 23395
= 23405 23406
spec 9782 22851 9783
spec 23407 22966 23408
subst 23190 23236 23194 23404 23409
subst 23190 23194 22855 23234 23410
+ 22852 21697
+ 23188 22841
= 23413 23405
= 22841 1
* 22959 1
* 22962 5
= 23417 1
* 22958 1
+ 55 23419
* 22961 5
+ 256 23421
= 23422 1
+ 1 23419
+ 5 23421
= 23425 8
= 23421 1
* 15997 1
+ 23428 7159
* 15990 5
+ 23430 7784
= 23431 1
+ 22849 7159
+ 17179 7784
= 23434 22881
refl 23433
law 23436
subst 23435 7159 7728 16526 23437
= 23431 17143
= 23430 1
* 127 7728
* 458 12127
= 23442 1
* 9087 458
* 10201 1
* 5 7159
= 23445 23446
spec 85 127 8368
spec 23447 458 23448
* 3787 458
* 10206 605
= 23451 8346
spec 7760 1 7761
refl 23450
law 23454
subst 23452 3787 9087 23453 23455
= 1 23451
spec 7788 1 7789
spec 16473 458 23458
subst 23457 23450 23441 23459 23455
subst 23443 23450 23444 23456 23460
subst 23443 23444 22849 23449 23461
* 127 7159
* 458 7784
= 23464 7159
refl 23463
law 23466
subst 23465 7159 7728 16526 23467
spec 17346 1 17347
subst 23440 23463 23441 23468 23469
subst 23440 23441 22849 23462 23470
refl 23429
law 23472
subst 23439 23428 22849 23471 23473
subst 23432 23433 22965 23438 23474
* 22961 1
+ 17344 8449
= 23476 23477
* 23096 1
+ 17370 59
= 23479 23480
all 23481
spec 80 15997 3793
spec 23482 458 23483
spec 23478 1 23484
subst 23427 23429 22965 23475 23485
refl 23424
law 23487
subst 23426 23419 22965 23486 23488
+ 1 23421
= 23422 23490
refl 23420
law 23492
subst 23491 55 1 17145 23493
subst 23423 23424 22966 23489 23494
* 22962 1
+ 55 23476
= 23496 23497
spec 8520 22958 8521
spec 23498 1 23499
subst 23418 23420 22966 23495 23500
= 22841 64
subst 23502 21121 22959 23169 22844
subst 23415 23416 22966 23501 23503
refl 23412
law 23505
subst 23414 21697 22966 23504 23506
+ 1 22841
= 22847 23508
= 22838 1
= 22838 5239
= 22837 1
= 22837 70
refl 22834
law 23514
subst 23513 21121 22959 23169 23515
subst 23512 22992 22859 23026 23516
refl 22835
law 23518
subst 23511 22834 22859 23517 23519
subst 23510 22884 22852 22916 23520
+ 22835 21697
refl 23522
law 23523
subst 23509 22835 22852 23521 23524
subst 22848 23412 23185 23507 23525
subst 22848 23185 22855 23411 23526
subst 22848 22855 22828 23184 23527
subst 22840 21697 17 22846 23528
subst 22833 22835 605 22836 23529
mp 22829 22830 23530
intro 23531
mp 22826 3793 23532
intro 23533
gen 23534
mp 22821 3793 23535
intro 23536
dne 23537
mp 22818 3793 23538
intro 23539
gen 23540
mp 558 22814 23541
intro 23542
dne 23543
mp 572 22808 23544
intro 23545
intro 23546
intro 23547
gen 23548
gen 23549
gen 23550
gen 23551
gen 23552
mp 582 22801 23553
intro 23554
+ 6203 17
* 759 23556
+ 112 23557
= 23558 1
* 1 3972
* 112 112
* 17 23561
* 1 23562
+ 5 9014
+ 23563 23564
+ 23560 23565
+ 15986 23566
+ 64 23567
* 5 23556
+ 23569 112
* 23570 654
+ 23571 17
= 1 23572
= 23572 1
+ 23563 9014
+ 23560 23575
+ 15986 23576
+ 64 23577
+ 23578 5
* 5 9028
* 127 127
* 112 23581
* 5 23582
+ 112 9028
+ 23583 23584
+ 23580 23585
+ 7712 23586
+ 3010 23587
+ 23588 17
= 23589 1
+ 23577 5
+ 64 23591
+ 23587 17
+ 3010 23593
= 23594 16720
= 23593 1
+ 23576 5
+ 15986 23597
+ 23586 17
+ 7712 23599
= 23600 16055
= 23599 1
+ 23575 5
+ 23560 23603
+ 23585 17
+ 23580 23605
+ 23580 1
= 23606 23607
= 23605 1
+ 9014 5
+ 23563 23610
+ 23584 17
+ 23583 23612
+ 23583 1
= 23613 23614
= 23612 1
+ 5 3972
+ 17 23617
+ 112 25
+ 17 113
= 23619 23620
spec 9071 5 9072
spec 23621 3972 23622
+ 17 16703
+ 9028 17
+ 112 23625
= 23626 113
+ 9028 1
= 23628 9030
spec 15 3972 3793
spec 23629 5 23630
refl 23624
law 23632
subst 23627 16703 23617 23631 23633
+ 23584 1
+ 112 23628
= 23635 23636
spec 15558 3972 15559
spec 23637 5 23638
subst 23616 23624 23618 23634 23639
subst 23616 23618 23564 23623 23640
refl 23611
law 23642
subst 23615 23610 23564 23641 23643
+ 23585 1
+ 23583 23635
= 23645 23646
* 458 458
* 127 23648
* 17 23649
+ 23650 5
+ 23651 1
+ 23650 8
= 23652 23653
all 23654
spec 23 23563 3793
spec 23655 9014 23656
spec 23647 5 23657
subst 23609 23611 23565 23644 23658
refl 23604
law 23660
subst 23608 23603 23565 23659 23661
+ 23586 1
+ 23580 23645
= 23663 23664
* 17 15997
+ 23666 5
+ 23667 1
+ 23666 8
= 23668 23669
all 23670
spec 23 23560 3793
spec 23671 23575 23672
spec 23665 5 23673
subst 23602 23604 23566 23662 23674
refl 23598
law 23676
subst 23601 23597 23566 23675 23677
+ 23587 1
+ 7712 23663
= 23679 23680
spec 16428 23576 16429
spec 23681 5 23682
subst 23596 23598 23567 23678 23683
refl 23592
law 23685
subst 23595 23591 23567 23684 23686
+ 23588 1
+ 3010 23679
= 23688 23689
spec 17599 23577 17600
spec 23690 5 23691
subst 23590 23592 23568 23687 23692
= 23572 42
= 23571 1
+ 23560 17
+ 64 23696
* 23697 5235
+ 23580 112
+ 3010 23699
* 23700 5613
= 23701 1
+ 64 15986
+ 23703 23576
+ 3010 7712
+ 23705 1
+ 3010 16055
= 23706 23707
spec 17599 15986 17600
spec 23708 23576 23709
* 64 5235
* 23696 5235
+ 23711 23712
* 3010 5613
* 23699 5613
+ 23714 23715
= 23716 1
+ 23703 23712
+ 23705 23715
= 23719 23706
= 23715 1
+ 23560 23563
+ 23722 9014
+ 23580 23583
+ 23724 1
+ 23580 23614
= 23725 23726
spec 23671 23563 23672
spec 23727 9014 23728
* 23560 5235
+ 23730 9022
* 23580 5613
+ 23732 9023
= 23733 1
+ 23722 9022
+ 23724 9023
= 23736 23725
refl 23735
law 23738
subst 23737 9022 9014 9041 23739
= 23733 9797
= 23732 1
* 23560 51
* 23560 112
+ 23743 23744
* 23580 51
* 23580 127
+ 23746 23747
= 23748 1
+ 23560 23744
+ 23580 23747
= 23751 23607
= 23747 1
* 3972 112
* 1 23754
* 9028 127
* 5 23756
= 23757 59
* 112 3787
= 10453 23759
spec 7744 112 7745
spec 23760 112 23761
refl 23755
law 23763
subst 23758 23754 23562 23762 23764
* 23580 1
* 5 10453
= 23766 23767
spec 85 3972 8368
spec 23768 112 23769
subst 23753 23755 23563 23765 23770
refl 23750
law 23772
subst 23752 23744 23563 23771 23773
+ 1 23747
= 23748 23775
spec 53 23560 3793
refl 23745
law 23778
subst 23776 23743 23560 23777 23779
subst 23749 23750 23722 23774 23780
* 23580 325
+ 23746 23766
= 23782 23783
* 23666 8
* 23666 5
* 23666 1
+ 23786 23787
= 23785 23788
all 23789
spec 74 23560 3793
spec 23790 51 23791
spec 23784 112 23792
subst 23742 23745 23722 23781 23793
refl 23731
law 23795
subst 23741 23730 23722 23794 23796
subst 23734 23735 23723 23740 23797
* 23699 1
+ 23766 347
= 23799 23800
* 23667 1
+ 23787 59
= 23802 23803
all 23804
spec 80 23560 3793
spec 23805 17 23806
spec 23801 5235 23807
subst 23721 23731 23723 23798 23808
subst 23721 23723 23576 23729 23809
refl 23718
law 23811
subst 23720 23712 23576 23810 23812
+ 1 23715
= 23716 23814
= 23714 1
* 64 51
+ 23817 16651
* 3010 51
+ 23819 7715
= 23820 1
+ 64 16651
+ 3010 7715
= 23823 16720
refl 23822
law 23825
subst 23824 16651 15986 16695 23826
+ 1 7715
= 23820 23828
spec 53 64 3793
refl 23818
law 23831
subst 23829 23817 64 23830 23832
subst 23821 23822 23703 23827 23833
* 3010 325
+ 23819 16691
= 23835 23836
spec 17560 51 17561
spec 23837 112 23838
subst 23816 23818 23703 23834 23839
refl 23713
law 23841
subst 23815 23711 23703 23840 23842
subst 23717 23718 23704 23813 23843
* 23700 1
+ 16691 23799
= 23845 23846
spec 16707 23696 16708
spec 23847 5235 23848
subst 23702 23713 23704 23844 23849
subst 23702 23704 23578 23710 23850
* 23697 392
* 23700 654
= 23853 23845
refl 23852
law 23855
subst 23854 392 5235 5647 23856
= 23571 9359
= 23570 1
+ 64 23560
+ 23860 17
+ 3010 23580
+ 23862 1
+ 3010 23607
= 23863 23864
spec 17599 23560 17600
spec 23865 17 23866
= 23570 5258
= 23569 1
* 1 23617
* 5 25
+ 3010 59
= 23871 23872
spec 73 5 8422
spec 23873 3972 23874
= 23569 59
= 23556 1
= 23556 42
refl 538
law 23879
subst 23878 442 3972 9090 23880
subst 23877 16703 23617 23631 23881
refl 541
law 23883
subst 23876 538 23617 23882 23884
subst 23869 23870 23860 23875 23885
refl 542
law 23887
subst 23868 541 23860 23886 23888
subst 23859 23861 23697 23867 23889
refl 543
law 23891
subst 23858 542 23697 23890 23892
subst 23695 23852 23698 23857 23893
subst 23695 23698 23578 23851 23894
refl 544
law 23896
subst 23694 543 23578 23895 23897
subst 23574 23579 23568 23693 23898
subst 23573 544 23568 23899 23897
+ 23563 23617
+ 23560 23901
+ 15986 23902
+ 64 23903
+ 17 23904
+ 17 9028
+ 23583 23906
+ 23580 23907
+ 7712 23908
+ 3010 23909
+ 112 23910
= 23911 1
+ 17 23903
+ 64 23913
+ 112 23909
+ 3010 23915
= 23916 16720
= 23915 1
+ 17 23902
+ 15986 23919
+ 112 23908
+ 7712 23921
= 23922 16055
= 23921 1
+ 17 23901
+ 23560 23925
+ 112 23907
+ 23580 23927
= 23928 23607
= 23927 1
+ 23563 23618
+ 112 23906
+ 23583 23932
= 23933 23614
refl 23931
law 23935
subst 23934 23618 23564 23623 23936
+ 112 23614
+ 23583 113
= 23938 23939
spec 9071 23563 9072
spec 23940 23617 23941
subst 23930 23931 23565 23937 23942
refl 23926
law 23944
subst 23929 23925 23565 23943 23945
+ 112 23607
+ 23580 113
= 23947 23948
spec 9071 23560 9072
spec 23949 23901 23950
subst 23924 23926 23566 23946 23951
refl 23920
law 23953
subst 23923 23919 23566 23952 23954
+ 112 16055
+ 7712 113
= 23956 23957
spec 9071 15986 9072
spec 23958 23902 23959
subst 23918 23920 23567 23955 23960
refl 23914
law 23962
subst 23917 23913 23567 23961 23963
+ 112 16720
+ 3010 113
= 23965 23966
spec 9071 64 9072
spec 23967 23903 23968
subst 23912 23914 23568 23964 23969
= 23558 113
= 23557 1
+ 1 3971
+ 51 23973
* 23974 23617
+ 5 7155
+ 51 23976
* 23977 23906
= 23978 1
+ 15986 23722
+ 64 23980
+ 23617 23981
+ 7712 23724
+ 3010 23983
+ 23906 23984
= 23985 1
+ 23563 3972
+ 23560 23987
+ 15986 23988
+ 64 23989
+ 5 23990
+ 23583 9028
+ 23580 23992
+ 7712 23993
+ 3010 23994
+ 17 23995
= 23996 1
+ 5 23989
+ 64 23998
+ 17 23994
+ 3010 24000
= 24001 16720
= 24000 1
+ 5 23988
+ 15986 24004
+ 17 23993
+ 7712 24006
= 24007 16055
= 24006 1
+ 5 23987
+ 23560 24010
+ 17 23992
+ 23580 24012
= 24013 23607
+ 17 23614
+ 23583 25
= 24015 24016
spec 23216 23563 23217
spec 24017 3972 24018
refl 24011
law 24020
subst 24014 24010 23901 24019 24021
+ 17 23607
+ 23580 25
= 24023 24024
spec 23216 23560 23217
spec 24025 23987 24026
subst 24009 24011 23902 24022 24027
refl 24005
law 24029
subst 24008 24004 23902 24028 24030
+ 17 16055
+ 7712 25
= 24032 24033
spec 23216 15986 23217
spec 24034 23988 24035
subst 24003 24005 23903 24031 24036
refl 23999
law 24038
subst 24002 23998 23903 24037 24039
+ 17 16720
+ 3010 25
= 24041 24042
spec 23216 64 23217
spec 24043 23989 24044
subst 23997 23999 23904 24040 24045
+ 3972 23981
+ 5 24047
+ 9028 23984
+ 17 24049
= 24050 25
= 24049 1
+ 3972 23980
+ 64 24053
+ 9028 23983
+ 3010 24055
= 24056 16720
= 24055 1
+ 3972 23722
+ 15986 24059
+ 9028 23724
+ 7712 24061
= 24062 16055
= 24061 1
+ 3972 23563
+ 23560 24065
+ 9028 23583
+ 23580 24067
= 24068 23607
spec 23629 23563 23630
refl 24066
law 24071
subst 24069 24065 23987 24070 24072
+ 9028 23607
+ 23580 23628
= 24074 24075
+ 15997 8
+ 15997 1
+ 5 24078
= 24077 24079
all 24080
spec 34 3972 3793
spec 24081 23560 24082
spec 24076 23563 24083
subst 24064 24066 23988 24073 24084
refl 24060
law 24086
subst 24063 24059 23988 24085 24087
+ 9028 16055
+ 7712 23628
= 24089 24090
spec 24081 15986 24082
spec 24091 23722 24092
subst 24058 24060 23989 24088 24093
refl 24054
law 24095
subst 24057 24053 23989 24094 24096
+ 9028 16720
+ 3010 23628
= 24098 24099
spec 24081 64 24082
spec 24100 23980 24101
subst 24052 24054 23990 24097 24102
refl 24048
law 24104
subst 24051 24047 23990 24103 24105
+ 23906 1
+ 17 23628
= 24107 24108
spec 9782 3972 9783
spec 24109 23981 24110
subst 23986 24048 23991 24106 24111
subst 23986 23991 23904 24046 24112
* 51 23617
* 23973 23617
+ 24114 24115
* 51 23906
* 23976 23906
+ 24117 24118
= 24119 1
+ 23617 24115
+ 23906 24118
= 24122 24107
= 24118 1
+ 15986 23563
+ 23860 24125
+ 7712 23583
+ 23862 24127
= 24128 1
+ 23560 24125
+ 64 24130
+ 23580 24127
+ 3010 24132
= 24133 16720
+ 23580 16055
+ 7712 23607
= 24135 24136
+ 23666 1
+ 5 24138
= 23669 24139
all 24140
spec 34 23560 3793
spec 24141 15986 24142
spec 24137 23563 24143
refl 24131
law 24145
subst 24134 24130 23980 24144 24146
spec 23865 24125 23866
subst 24129 24131 23981 24147 24148
* 3971 23617
+ 23870 24150
* 5 23906
* 7155 23906
+ 24152 24153
= 24154 1
+ 23860 24150
+ 23862 24153
= 24157 23863
= 24153 1
* 3971 5
* 3971 3972
+ 24160 24161
* 7155 9028
+ 7766 24163
= 24164 1
+ 15986 24161
+ 7712 24163
= 24167 16055
= 24163 1
* 112 3972
* 1 24170
* 127 9028
* 5 24172
= 24173 59
= 24172 1
* 442 112
* 6203 127
= 24177 9087
refl 24176
law 24179
subst 24178 442 3972 9090 24180
= 1 24177
* 6203 1
* 127 347
= 24183 24184
spec 16474 17 16475
spec 24185 112 24186
subst 24182 24176 24170 24187 24180
subst 24175 24176 23754 24181 24188
subst 24175 23754 23562 23762 24189
refl 24171
law 24191
subst 24174 24170 23562 24190 24192
* 7155 1
* 5 3787
= 24194 24195
spec 85 112 8368
spec 24196 3972 24197
subst 24169 24171 23563 24193 24198
refl 24166
law 24200
subst 24168 24161 23563 24199 24201
+ 1 24163
= 24164 24203
= 7766 1
* 1 148
= 7757 59
spec 9088 5 9089
refl 24206
law 24209
subst 24207 148 8359 24208 24210
spec 24196 5 24197
subst 24205 24206 15986 24211 24212
refl 24162
law 24214
subst 24204 24160 15986 24213 24215
subst 24165 24166 24125 24202 24216
* 7155 25
+ 7766 24194
= 24218 24219
* 7160 8
* 7160 5
+ 24222 7767
= 24221 24223
all 24224
spec 74 3971 3793
spec 24225 5 24226
spec 24220 3972 24227
subst 24159 24162 24125 24217 24228
refl 24156
law 24230
subst 24158 24150 24125 24229 24231
+ 1 24153
= 24154 24233
refl 24151
law 24235
subst 24234 23870 23860 23875 24236
subst 24155 24156 24126 24232 24237
* 23976 1
+ 59 24194
= 24239 24240
spec 79 3971 9097
spec 24241 23617 24242
subst 24124 24151 24126 24238 24243
subst 24124 24126 23981 24149 24244
refl 24121
law 24246
subst 24123 24115 23981 24245 24247
+ 1 24118
= 24119 24249
= 24117 1
* 51 3972
+ 256 24252
* 51 9028
+ 8493 24254
= 24255 1
+ 5 24252
+ 17 24254
= 24258 25
spec 56 3972 3793
refl 24257
law 24261
subst 24259 24252 3972 24260 24262
+ 1 24254
= 24255 24264
refl 24253
law 24266
subst 24265 256 5 16775 24267
subst 24256 24257 23617 24263 24268
* 51 25
+ 8493 55
= 24270 24271
spec 16630 5 16631
spec 24272 3972 24273
subst 24251 24253 23617 24269 24274
refl 24116
law 24276
subst 24250 24114 23617 24275 24277
subst 24120 24121 23982 24248 24278
* 23977 1
+ 55 24239
= 24280 24281
spec 8520 23973 8521
spec 24282 23617 24283
subst 23979 24116 23982 24279 24284
subst 23979 23982 23904 24113 24285
* 23974 538
* 23977 23556
= 24288 24280
refl 24287
law 24290
subst 24289 538 23617 23882 24291
* 1 23556
= 23557 24293
= 759 1
+ 23973 51
+ 23976 51
= 24297 1
+ 51 3971
+ 1 24299
spec 9125 3971 9127
+ 3971 51
+ 1 24302
+ 7155 51
+ 5 24304
= 24305 8
+ 7155 1
+ 1 7155
= 24307 24308
spec 15 3971 3793
spec 24309 51 24310
refl 24303
law 24312
subst 24306 24302 24299 24311 24313
+ 23976 1
+ 5 24307
= 24315 24316
spec 22 3971 9137
spec 24317 51 24318
subst 24298 24303 24300 24314 24319
subst 24298 24300 23974 24301 24320
s 23973
= 1 24297
+ 23973 0
s 24324
+ 23976 0
s 24326
= 24327 193
add0 23973
law 24329
refl 24325
law 24331
subst 24328 24324 23973 24330 24332
addS 23973 0
law 24334
subst 24298 24325 24322 24333 24335
refl 24296
law 24337
subst 24323 24296 24322 24336 24338
= 759 193
= 661 1
* 5235 1
* 5613 5
= 24343 1
+ 55 347
+ 256 7740
= 24346 1
+ 1 347
+ 5 7740
= 24349 8
spec 9088 1 9089
refl 24348
law 24352
subst 24350 347 3971 24351 24353
+ 1 7740
= 24346 24355
refl 24345
law 24357
subst 24356 55 1 17145 24358
subst 24347 24348 23973 24354 24359
* 5613 1
+ 55 3787
= 24361 24362
spec 8520 112 8521
spec 24363 1 24364
subst 24344 24345 23973 24360 24365
= 661 64
refl 397
law 24368
subst 24367 392 5235 5647 24369
subst 24341 24342 23973 24366 24370
refl 537
law 24372
subst 24340 397 23973 24371 24373
subst 24295 24322 24296 24339 24374
subst 24295 24296 23974 24321 24375
refl 539
law 24377
subst 24294 537 23974 24376 24378
subst 23972 24287 23975 24292 24379
subst 23972 23975 23904 24286 24380
refl 540
law 24382
subst 23971 539 23904 24381 24383
subst 23559 23905 23568 23970 24384
subst 23559 23568 544 23900 24385
gen 24386
gen 24387
gen 24388
gen 24389
mp 549 23555 24390
intro 24391
imp 516 22404
all 24393
imp 24394 89
all 24395
imp 24396 89
imp 204 24397
all 24398
spec 24398 1 3793
spec 92 1 3793
mp 92 24400 24401
intro 24402
imp 396 22404
all 24404
imp 24405 89
all 24406
imp 24407 89
imp 472 24408
imp 24398 24409
all 24410
imp 1252 527
all 24412
imp 24413 89
all 24414
imp 24415 89
imp 97 24416
ind 24398
* 6 112
s 24419
* 24420 1
* 276 0
s 24422
= 24421 24423
imp 24424 89
all 24425
imp 24426 89
imp 1252 24427
all 24428
spec 24414 0 3793
spec 181 1 3793
imp 97 186
imp 274 24432
all 19395
spec 125 193 3793
spec 24434 0 24435
spec 24433 1 24436
mp 1252 24437 3793
mp 97 24438 12820
mp 180 24431 24439
intro 24440
dne 24441
intro 24442
gen 24443
mp 24429 24430 24444
intro 24445
intro 24446
mp 24417 24418 24447
spec 21656 5 21657
mp 102 24449 21659
mp 472 24450 3793
mp 204 3793 24451
* 21156 17
s 24453
= 22414 24454
imp 24455 89
all 24456
imp 24457 89
imp 13919 24458
all 24459
imp 24460 89
all 24461
imp 24462 89
* 477 5
= 24464 22601
imp 24465 89
all 24466
imp 24467 89
imp 24468 89
all 24469
* 607 5
= 24471 22612
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
imp 2490 24478
imp 13742 24479
imp 21154 24480
imp 21147 24481
imp 9001 21204
imp 338 24483
all 24484
* 778 5
s 22637
= 24486 24487
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
all 24492
imp 24493 89
imp 472 24494
imp 5670 24495
imp 24485 24496
imp 21200 24497
all 24498
= 325 612
imp 24500 89
all 24501
imp 24502 89
= 59 783
imp 24504 89
all 24505
imp 24506 89
imp 457 24507
imp 338 24508
all 24509
* 811 5
* 20464 1
s 24512
= 24511 24513
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 472 24520
imp 468 24521
imp 24510 24522
imp 24503 24523
all 24524
all 24525
spec 493 112 3793
spec 24526 17 24527
spec 24499 17 24528
spec 24482 5 24529
mp 453 24530 3793
mp 465 24531 3793
spec 92 17 3793
mp 13686 24532 24533
mp 833 24534 3793
= 7 656
imp 24536 89
all 24537
imp 24538 89
* 22741 17
s 24540
= 22769 24541
imp 24542 89
all 24543
imp 24544 89
imp 24539 24545
all 24546
imp 24547 89
all 24548
imp 24549 89
= 7 866
imp 24551 89
all 24552
imp 24553 89
* 21409 1
* 21440 17
s 24556
= 24555 24557
imp 24558 89
all 24559
imp 24560 89
imp 24554 24561
all 24562
imp 24563 89
all 24564
imp 24565 89
* 127 24541
+ 24567 17
* 22741 24568
s 24569
= 22769 24570
imp 24571 89
all 24572
imp 24573 89
imp 24539 24574
all 24575
* 17 22601
+ 24577 1
spec 24564 24578 3793
* 811 1
= 24580 5
imp 24581 89
all 24582
imp 24583 89
s 22841
* 22463 24585
* 112 24585
+ 24587 5
* 21156 24588
s 24589
= 1 24570
* 22741 1
s 24592
* 127 24593
+ 24594 1
* 22741 24595
s 24596
* 22743 24593
= 24597 24598
* 21440 1
s 24600
* 5 24601
+ 24602 1
* 21440 24603
s 24604
* 21440 5
s 24606
* 24607 24601
= 24605 24608
all 24609
spec 504 21156 3793
spec 24610 112 24611
spec 24599 5 24612
refl 24590
law 24614
subst 24591 24590 24586 24613 24615
imp 3837 89
* 22743 24541
= 22769 24618
imp 24619 89
all 24620
imp 24621 89
* 21440 458
s 24623
= 24580 24624
imp 24625 89
all 24626
imp 24627 89
* 24624 5
= 24580 24629
imp 24630 89
all 24631
imp 24632 89
imp 24628 24633
= 22693 17
imp 24635 89
all 24636
imp 24637 89
= 22693 69
imp 24639 89
all 24640
imp 24641 89
imp 24638 24642
all 24643
* 193 605
s 24645
spec 358 24646 3793
spec 24644 22463 24647
spec 24634 24585 24648
= 24555 24624
imp 24650 89
all 24651
imp 24652 89
imp 2758 24653
spec 24654 1 3793
spec 209 127 22357
spec 361 1 3793
spec 360 127 24657
mp 24539 24658 3793
mp 10007 24656 24659
mp 24617 24660 3793
mp 2672 24655 24661
mp 22773 24649 24662
mp 24622 3793 24663
intro 24664
* 21440 112
s 24666
* 24624 24667
= 24555 24668
imp 24669 89
all 24670
imp 24671 89
subst 3011 1 127 3793 3969
* 866 783
s 24674
* 24675 1
= 24676 5
imp 24677 89
all 24678
imp 24679 89
* 24585 22463
= 1 24618
* 22743 1
* 1 22743
= 24683 24684
spec 66 22463 3793
spec 24685 24585 24686
refl 24586
law 24688
subst 24682 24586 24681 24687 24689
* 20434 1
= 24691 24541
imp 24692 89
all 24693
imp 24694 89
= 24676 24667
imp 24696 89
all 24697
imp 24698 89
* 24667 5
= 24676 24700
imp 24701 89
all 24702
imp 24703 89
imp 24699 24704
* 960 816
s 24706
* 24707 1
= 24708 17
imp 24709 89
all 24710
imp 24711 89
= 24708 69
imp 24713 89
all 24714
imp 24715 89
imp 24712 24716
all 24717
spec 358 20405 3793
spec 24718 24585 24719
spec 24705 22463 24720
* 20405 17
= 24722 24585
spec 24693 17 3793
mp 24723 24724 3793
intro 24725
mp 24695 24721 24726
subst 24680 24681 24586 24690 24727
subst 24672 127 1 24673 24728
mp 24622 3793 24729
intro 24730
mp 24617 24665 24731
intro 24732
dne 24733
subst 24584 24586 24590 24616 24734
intro 24735
gen 24736
mp 24576 24579 24737
intro 24738
mp 24566 3793 24739
intro 24740
gen 24741
mp 24467 3793 24742
intro 24743
dne 24744
mp 24550 3793 24745
intro 24746
gen 24747
mp 24470 24535 24748
intro 24749
dne 24750
mp 24463 3793 24751
intro 24752
gen 24753
mp 24396 24452 24754
intro 24755
dne 24756
intro 24757
intro 24758
gen 24759
mp 24411 24448 24760
mp 24399 24403 24761
intro 24762
intro 24763
gen 24764
gen 24765
mp 536 24392 24766
intro 24767
s 148
* 17 24769
+ 24770 5
* 112 24771
s 24772
= 24773 1
* 17 17
* 5 24775
* 1 24776
+ 8341 3010
+ 24777 24778
+ 51 24779
s 442
* 24781 24769
= 1 24782
= 24782 1
+ 51 3010
+ 51 8341
* 24785 24786
+ 51 3972
+ 51 8359
* 24788 24789
= 24790 1
+ 24777 3010
+ 24786 24792
* 5 23562
+ 24794 3972
+ 24789 24795
= 24796 1
+ 8341 24792
+ 51 24798
+ 8359 24795
+ 51 24800
= 24801 325
+ 24794 1
+ 8359 24803
+ 24794 8361
= 24804 24805
+ 7711 8
+ 5 9777
= 24807 24808
all 24809
spec 34 8341 3793
spec 24810 24777 24811
spec 24806 3010 24812
refl 24799
law 24814
subst 24802 24798 24779 24813 24815
+ 24789 1
+ 51 8361
= 24817 24818
spec 5621 8341 5622
spec 24819 24792 24820
subst 24797 24799 24780 24816 24821
* 51 24786
* 3010 24786
+ 24823 24824
* 51 24789
* 3972 24789
+ 24826 24827
= 24828 1
+ 24786 24824
+ 24789 24827
= 24831 24817
= 24827 1
+ 3010 24777
+ 1 3972
= 10475 24835
spec 15 3010 3793
spec 24836 24777 24837
* 3010 8341
+ 23819 24839
* 3972 51
* 3972 8359
+ 24841 24842
= 24843 1
+ 3010 24839
+ 3972 24842
= 24846 10475
= 24842 1
* 1 24775
* 5 24849
* 5 23561
* 17 24851
= 24852 1
* 64 24775
spec 16693 24775 16694
* 59 24775
* 69 23561
* 1 23561
= 24857 24858
refl 24856
law 24860
subst 24859 59 64 16730 24861
= 1 24857
spec 84 24775 16735
subst 24863 24856 24850 24864 24861
subst 24853 24856 24854 24862 24865
subst 24853 24854 24777 24855 24866
* 17 8341
* 5 24868
* 112 8359
* 17 24870
= 24871 70
= 24870 1
* 8341 17
spec 8367 17 8369
* 70 17
* 148 112
= 24877 3971
refl 24876
law 24879
subst 24878 70 8341 8375 24880
= 1 24877
spec 7721 17 8380
subst 24882 24876 24868 24883 24880
subst 24873 24876 24874 24881 24884
subst 24873 24874 24849 24875 24885
refl 24869
law 24887
subst 24872 24868 24849 24886 24888
spec 7718 8341 7724
subst 24848 24869 24850 24889 24890
subst 24848 24850 24777 24867 24891
refl 24845
law 24893
subst 24847 24839 24777 24892 24894
+ 1 24842
= 24843 24896
spec 53 3010 3793
refl 24840
law 24899
subst 24897 23819 3010 24898 24900
subst 24844 24845 24834 24895 24901
* 3972 325
+ 24841 7716
= 24903 24904
* 9028 8
* 9028 5
+ 24907 10453
= 24906 24908
all 24909
spec 74 3010 3793
spec 24910 51 24911
spec 24905 8341 24912
subst 24833 24840 24834 24902 24913
subst 24833 24834 24792 24838 24914
refl 24830
law 24916
subst 24832 24824 24792 24915 24917
+ 1 24827
= 24828 24919
= 24826 1
* 51 51
* 51 8341
+ 24922 24923
* 51 8359
+ 24922 24925
= 24926 1
+ 51 24923
+ 51 24925
= 24929 325
spec 56 8341 3793
refl 24928
law 24932
subst 24930 24923 8341 24931 24933
+ 1 24925
= 24926 24935
spec 56 51 3793
refl 24924
law 24938
subst 24936 24922 51 24937 24939
subst 24927 24928 24786 24934 24940
* 51 325
+ 24922 55
= 24942 24943
spec 16630 51 16631
spec 24944 8341 24945
subst 24921 24924 24786 24941 24946
refl 24825
law 24948
subst 24920 24823 24786 24947 24949
subst 24829 24830 24793 24918 24950
* 24788 1
+ 55 7716
= 24952 24953
spec 8520 3010 8521
spec 24954 24786 24955
subst 24791 24825 24793 24951 24956
subst 24791 24793 24780 24822 24957
* 24785 495
* 24788 24769
= 24960 24952
= 24769 1
+ 8341 51
+ 1 8359
= 8361 24964
spec 15 8341 3793
spec 24965 51 24966
s 8341
+ 8359 51
= 1 24969
= 24969 1
+ 8341 0
s 24972
+ 8359 0
s 24974
= 24975 193
add0 8341
law 24977
refl 24973
law 24979
subst 24976 24972 8341 24978 24980
addS 8341 0
law 24982
subst 24971 24973 24968 24981 24983
refl 24963
law 24985
subst 24970 24963 24968 24984 24986
= 24769 193
refl 495
law 24989
subst 24988 70 8341 8375 24990
subst 24962 24968 24963 24987 24991
subst 24962 24963 24786 24967 24992
refl 24959
law 24994
subst 24961 495 24786 24993 24995
* 1 24769
= 24782 24997
= 24781 1
+ 3010 51
spec 24836 51 24837
s 3010
+ 3972 51
= 1 25003
= 25003 1
+ 3010 0
s 25006
+ 3972 0
s 25008
= 25009 193
add0 3010
law 25011
refl 25007
law 25013
subst 25010 25006 3010 25012 25014
addS 3010 0
law 25016
subst 25005 25007 25002 25015 25017
refl 25000
law 25019
subst 25004 25000 25002 25018 25020
= 24781 193
refl 500
law 25023
subst 25022 69 3010 7732 25024
subst 24999 25002 25000 25021 25025
subst 24999 25000 24785 25001 25026
refl 501
law 25028
subst 24998 500 24785 25027 25029
subst 24784 24959 24787 24996 25030
subst 24784 24787 24780 24958 25031
subst 24783 501 24780 25032 25029
+ 24779 51
+ 8359 3972
+ 24794 25035
+ 25036 51
= 25037 1
+ 51 24778
+ 24777 25039
+ 24794 325
+ 51 24803
= 25041 25042
* 17 23582
+ 25044 8
+ 25044 1
+ 5 25046
= 25045 25047
all 25048
spec 34 24777 3793
spec 25049 51 25050
spec 25043 24778 25051
+ 24778 51
+ 24777 25053
+ 25035 51
+ 24794 25055
= 25056 24803
= 25055 1
+ 8341 24785
+ 8359 325
= 25060 24818
spec 24810 51 24811
spec 25061 3010 25062
+ 8341 25000
+ 8359 25003
= 25065 8361
refl 25064
law 25067
subst 25066 25000 24785 25001 25068
+ 25035 1
+ 8359 10475
= 25070 25071
+ 7711 5
+ 25073 1
= 25074 24807
all 25075
spec 23 8341 3793
spec 25076 3010 25077
spec 25072 51 25078
subst 25058 25064 25059 25069 25079
subst 25058 25059 25039 25063 25080
refl 25054
law 25082
subst 25057 25053 25039 25081 25083
+ 25036 1
+ 24794 25070
= 25085 25086
+ 25044 5
+ 25088 1
= 25089 25045
all 25090
spec 23 24777 3793
spec 25091 24778 25092
spec 25087 51 25093
subst 25038 25054 25040 25084 25094
subst 25038 25040 24780 25052 25095
s 24779
= 1 25037
+ 24779 0
s 25099
+ 25036 0
s 25101
= 25102 193
add0 24779
law 25104
refl 25100
law 25106
subst 25103 25099 24779 25105 25107
addS 24779 0
law 25109
subst 25038 25100 25097 25108 25110
refl 25034
law 25112
subst 25098 25034 25097 25111 25113
= 24773 193
= 24772 1
* 1 3010
+ 25117 5
+ 1 25118
* 17 25119
* 5 3972
+ 25121 17
+ 5 25122
* 112 25123
= 25124 1
* 17 25118
+ 70 25126
* 112 25122
+ 148 25128
= 25129 1
+ 8341 25126
+ 8359 25128
= 25132 8361
= 25128 1
* 17 25117
+ 25135 69
* 112 25121
+ 25137 442
= 25138 1
+ 24777 69
+ 24794 442
= 25141 24803
refl 25140
law 25143
subst 25142 69 3010 7732 25144
+ 1 442
= 25138 25146
= 25137 1
* 17 3010
* 1 25149
* 5 24170
= 25151 59
= 24170 1
* 3010 17
spec 7718 17 7724
* 69 17
= 24176 3971
refl 25156
law 25158
subst 25157 69 3010 7732 25159
= 1 24176
spec 7739 17 7746
subst 25161 25156 25149 25162 25159
subst 25153 25156 25154 25160 25163
subst 25153 25154 24776 25155 25164
refl 25150
law 25166
subst 25152 25149 24776 25165 25167
* 8341 3010
spec 8367 3010 8369
* 70 3010
* 148 3972
= 25172 23560
refl 25171
law 25174
subst 25173 70 8341 8375 25175
= 1 25172
spec 7721 3010 8380
subst 25177 25171 25135 25178 25175
subst 25148 25171 25169 25176 25179
subst 25148 25169 25150 25170 25180
subst 25148 25150 24777 25168 25181
refl 25136
law 25183
subst 25147 25135 24777 25182 25184
subst 25139 25140 24792 25145 25185
+ 25121 1
* 112 25187
+ 25137 347
= 25188 25189
spec 8400 25117 8401
spec 25190 5 25191
subst 25134 25136 24792 25186 25192
refl 25131
law 25194
subst 25133 25126 24792 25193 25195
+ 1 25128
= 25129 25197
refl 25127
law 25199
subst 25198 70 8341 8375 25200
subst 25130 25131 24798 25196 25201
spec 8396 25118 8402
subst 25125 25127 24798 25202 25203
subst 25125 24798 24779 24813 25204
= 24772 347
= 24771 1
+ 25118 1
+ 25122 5
= 25209 1
+ 25117 13
+ 25121 8
+ 5 25187
= 25212 25213
* 17 9028
+ 25215 8
+ 25215 1
+ 5 25217
= 25216 25218
all 25219
spec 34 25117 3793
spec 25220 1 25221
spec 25214 5 25222
+ 25117 8
+ 25121 18
= 25225 25187
refl 25224
law 25227
subst 25226 8 13 23174 25228
+ 25122 1
+ 25121 25
= 25230 25231
+ 25215 5
+ 25233 1
= 25234 25216
all 25235
spec 23 25117 3793
spec 25236 5 25237
spec 25232 1 25238
subst 25210 25224 25211 25229 25239
subst 25210 25211 25119 25223 25240
= 24771 13
= 24770 1
* 5 24786
* 17 24789
= 25245 1
+ 5 25117
spec 3940 25117 3941
* 5 8341
+ 8411 25249
* 17 8359
+ 9025 25251
= 25252 1
+ 5 25249
+ 17 25251
= 25255 25
= 25251 1
* 64 17
spec 16693 17 16694
* 59 17
* 69 112
= 25261 3971
refl 25260
law 25263
subst 25262 59 64 16730 25264
= 1 25261
spec 84 17 16735
subst 25266 25260 25249 25267 25264
subst 25257 25260 25258 25265 25268
subst 25257 25258 25117 25259 25269
refl 25254
law 25271
subst 25256 25249 25117 25270 25272
+ 1 25251
= 25252 25274
refl 25250
law 25276
subst 25275 8411 5 9804 25277
subst 25253 25254 25247 25273 25278
spec 9810 8341 9813
subst 25246 25250 25247 25279 25280
subst 25246 25247 25118 25248 25281
= 24770 70
refl 496
law 25284
subst 25283 495 24786 24993 25285
subst 25243 25244 25118 25282 25286
refl 497
law 25288
subst 25242 496 25118 25287 25289
subst 25207 25208 25119 25241 25290
refl 498
law 25292
subst 25206 497 25119 25291 25293
subst 25116 25120 24779 25205 25294
refl 499
law 25296
subst 25115 498 24779 25295 25297
subst 24774 25097 25034 25114 25298
subst 24774 25034 24780 25096 25299
subst 24774 24780 501 25033 25300
gen 25301
gen 25302
gen 25303
mp 505 24768 25304
intro 25305
* 19799 5
* 20405 1
s 25308
= 25307 25309
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
= 58 458
imp 25317 89
all 25318
spec 21153 193 3793
spec 329 1 3793
mp 329 25320 25321
imp 728 186
imp 6677 25323
spec 24434 17 24435
spec 25324 112 25325
+ 193 5
= 25327 17
spec 514 5 3793
+ 6 17
= 25330 1
+ 51 13
+ 168 5
= 1 25333
= 25333 1
+ 5233 5
= 25336 1
+ 51 18
= 25338 325
refl 5619
law 25340
subst 25339 8 13 23174 25341
+ 5233 1
+ 51 25
= 25343 25344
spec 5621 5 5622
spec 25345 1 25346
subst 25337 5619 25332 25342 25347
= 25333 13
refl 7
law 25350
subst 25349 6 3936 3960 25351
subst 25335 5618 25332 25348 25352
subst 25334 7 25332 25353 25351
+ 325 5
spec 5621 1 5622
spec 5620 5 25356
= 25330 42
= 6 1
spec 15 1 3793
spec 14 51 25360
= 1 3939
= 3939 1
s 6926
= 3945 193
refl 25364
law 25366
subst 25365 6926 1 6940 25367
addS 1 0
law 25369
subst 25363 25364 193 25368 25370
refl 3835
law 25372
subst 25362 3835 193 25371 25373
subst 25359 3835 325 25361 25374
refl 25327
law 25376
subst 25358 193 325 25375 25377
subst 25331 25355 25332 25357 25378
subst 25331 25332 7 25354 25379
subst 25331 7 17 3793 25380
mp 25328 25329 25381
intro 25382
mp 516 25326 25383
mp 234 25384 3793
mp 2490 25322 25385
* 21299 5
s 24691
= 25387 25388
imp 25389 89
all 25390
imp 25391 89
imp 25392 89
all 25393
imp 25394 89
* 19799 1
* 19798 19798
* 19798 25397
s 25398
= 25396 25399
imp 25400 89
all 25401
= 325 19798
imp 25403 89
all 25404
imp 25405 89
spec 440 473 3793
spec 14691 458 14692
mp 14681 25408 14694
mp 21200 25409 3793
mp 25406 25407 25410
* 656 783
s 25412
* 25413 5
s 24676
= 25414 25415
imp 25416 89
all 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
* 654 21298
* 8982 25423
+ 25424 5
* 21299 25425
= 25426 25388
imp 25427 89
all 25428
imp 25429 89
* 392 19798
* 2178 25431
+ 25432 1
spec 25420 25433 3793
* 19799 25433
* 20405 25432
s 25436
= 25435 25437
spec 25428 25432 3793
= 25426 1
* 19799 25432
+ 25441 25396
* 21299 25424
+ 25443 25387
= 25444 1
+ 25441 25399
* 21298 21298
* 21298 25447
s 25448
+ 25443 25449
= 25450 1
* 606 25432
s 25452
+ 25441 25453
* 20343 25424
s 25455
+ 25443 25456
= 25457 1
+ 19799 606
* 25459 25432
s 25460
+ 21299 20343
* 25462 25424
s 25463
* 1 25424
s 25465
= 25464 25466
= 1 20434
= 20434 1
+ 392 168
* 25470 605
s 25471
+ 654 392
* 25473 612
s 25474
= 25475 1
+ 19798 606
s 25477
= 1 25462
+ 21299 1
+ 21298 1
s 25481
= 25480 25482
spec 11 19798 3793
spec 25483 606 25484
refl 25459
law 25486
subst 25479 25459 25478 25485 25487
= 25475 193
* 25473 1
+ 664 397
= 25490 25491
+ 656 5
* 25493 1
+ 14819 59
= 25494 25495
all 25496
spec 80 392 3793
spec 25497 168 25498
spec 25492 605 25499
refl 25472
law 25501
subst 25489 25471 25477 25500 25502
subst 25476 25478 25459 25488 25503
s 8373
= 20434 25505
s 1477
= 1 25473
addS 392 17
law 25509
refl 25470
law 25511
subst 25508 25470 25507 25510 25512
= 656 193
subst 5610 1477 127 3793 5649
refl 654
law 25516
subst 25514 127 1477 25515 25517
subst 23144 25507 25470 25513 25518
refl 20405
law 25520
subst 25506 654 25470 25519 25521
subst 25469 25472 25459 25504 25522
subst 25468 20405 25459 25523 25521
refl 25461
law 25525
subst 25467 25459 20405 25524 25526
+ 25441 25452
s 25528
+ 25443 25455
s 25530
= 25531 193
= 1 25463
* 25462 1
* 21299 1
* 20343 1
+ 25535 25536
= 25534 25537
+ 25413 5
* 25539 1
* 25413 1
+ 25541 59
= 25540 25542
all 25543
spec 80 19799 3793
spec 25544 606 25545
spec 25538 25432 25546
refl 25460
law 25548
subst 25533 25460 25528 25547 25549
refl 25529
law 25551
subst 25532 25528 25460 25550 25552
addS 25441 25452
law 25554
subst 25458 25529 25461 25553 25555
subst 25458 25461 25437 25527 25556
+ 25443 193
= 25450 25558
= 1 25455
= 25455 1
* 168 2178
* 605 25431
* 25562 25563
* 612 25423
* 1 25565
= 25566 25448
* 392 8982
= 1 25568
= 25568 1
* 392 290
* 654 19563
= 25572 664
refl 25571
law 25574
subst 25573 290 605 3793 25575
+ 25121 8359
+ 3010 25577
+ 5 25578
= 1 25572
= 25572 1
+ 5 3010
* 5235 25582
* 5613 9014
= 25584 1
+ 25582 25577
+ 9014 1
+ 17 10475
= 25587 25588
spec 9782 3010 9783
spec 25589 25577 25590
* 51 25582
* 112 25582
+ 25592 25593
* 51 9014
* 127 9014
+ 25595 25596
= 25597 1
+ 25582 25593
+ 9014 25596
= 25600 25587
= 25596 1
+ 8359 25121
= 9777 9802
spec 15 8359 3793
spec 25604 25121 25605
* 112 3010
+ 148 25607
* 127 3972
+ 146 25609
= 25610 1
+ 8359 25607
+ 7711 25609
= 25613 9777
= 25609 1
* 5 442
* 17 6203
= 25617 70
refl 25616
law 25619
subst 25618 442 3972 9090 25620
* 8359 17
* 7711 1
* 17 3787
= 25623 25624
spec 7722 112 7723
spec 25625 17 25626
* 148 17
* 146 112
= 25629 3971
refl 25628
law 25631
subst 25630 148 8359 24208 25632
= 1 25629
* 146 1
* 127 70
= 25635 25636
spec 16474 5 16475
spec 25637 17 25638
subst 25634 25628 25607 25639 25632
subst 25615 25628 25622 25633 25640
subst 25615 25622 25616 25627 25641
subst 25615 25616 25121 25621 25642
refl 25612
law 25644
subst 25614 25607 25121 25643 25645
+ 1 25609
= 25610 25647
refl 25608
law 25649
subst 25648 148 8359 24208 25650
subst 25611 25612 25603 25646 25651
* 127 25
+ 146 3787
= 25653 25654
* 458 8
+ 10206 7159
= 25656 25657
all 25658
spec 74 112 3793
spec 25659 5 25660
spec 25655 3010 25661
subst 25602 25608 25603 25652 25662
subst 25602 25603 25577 25606 25663
refl 25599
law 25665
subst 25601 25593 25577 25664 25666
+ 1 25596
= 25597 25668
= 25595 1
* 51 3010
+ 256 25671
+ 8493 24252
= 25673 1
+ 5 25671
+ 17 24252
= 25676 25
spec 56 3010 3793
refl 25675
law 25679
subst 25677 25671 3010 25678 25680
+ 1 24252
= 25673 25682
refl 25672
law 25684
subst 25683 256 5 16775 25685
subst 25674 25675 25582 25681 25686
spec 24272 3010 24273
subst 25670 25672 25582 25687 25688
refl 25594
law 25690
subst 25669 25592 25582 25689 25691
subst 25598 25599 25586 25667 25692
spec 24363 25582 24364
subst 25585 25594 25586 25693 25694
subst 25585 25586 25579 25591 25695
* 5235 290
* 5613 19563
= 25698 24361
= 19563 1
* 5233 5
* 5235 17
= 25702 1
+ 256 69
+ 8493 442
= 25705 1
+ 5 69
+ 17 442
= 25708 25
refl 25707
law 25710
subst 25709 69 3010 7732 25711
= 25705 25146
refl 25704
law 25714
subst 25713 256 5 16775 25715
subst 25706 25707 25582 25712 25716
= 24342 24345
spec 8520 17 8521
spec 25718 5 25719
subst 25703 25704 25582 25717 25720
= 19563 8341
refl 290
law 25723
subst 25722 168 5233 12448 25724
subst 25700 25701 25582 25721 25725
refl 25697
law 25727
subst 25699 290 25582 25726 25728
* 1 19563
= 25572 25730
subst 25731 392 5235 5647 25575
subst 25581 25697 25583 25729 25732
subst 25581 25583 25579 25696 25733
subst 25580 25571 25579 25734 25575
* 5233 9773
* 5235 9775
= 25737 1
+ 3010 25121
+ 9773 25739
+ 3972 25215
+ 9775 25741
= 25742 1
+ 8359 25739
+ 5 25744
+ 7711 25741
+ 17 25746
= 25747 25
= 25746 1
+ 3010 25603
+ 7711 25215
+ 3972 25751
= 25752 10475
refl 25750
law 25754
subst 25753 25603 25577 25606 25755
+ 7711 10475
+ 3972 9777
= 25757 25758
+ 15987 8
+ 15987 1
+ 5 25761
= 25760 25762
all 25763
spec 34 8359 3793
spec 25764 3010 25765
spec 25759 25121 25766
subst 25749 25750 25578 25756 25767
refl 25745
law 25769
subst 25748 25744 25578 25768 25770
spec 9779 25739 9784
subst 25743 25745 25579 25771 25772
* 51 9773
* 17 9773
+ 25774 25775
* 51 9775
* 112 9775
+ 25777 25778
= 25779 1
+ 9773 25775
+ 9775 25778
= 25782 9776
= 25778 1
+ 69 25251
* 112 7711
+ 442 25786
= 25787 1
+ 3010 25251
+ 3972 25786
= 25790 10475
= 25786 1
* 3010 112
spec 7718 112 7724
* 442 127
= 25795 9087
refl 25261
law 25797
subst 25796 69 3010 7732 25798
= 1 25795
spec 7739 112 7746
subst 25800 25261 25251 25801 25798
subst 25792 25261 25793 25799 25802
subst 25792 25793 25121 25794 25803
refl 25789
law 25805
subst 25791 25251 25121 25804 25806
+ 1 25786
= 25787 25808
refl 25785
law 25810
subst 25809 69 3010 7732 25811
subst 25788 25789 25739 25807 25812
* 112 25
+ 442 347
= 25814 25815
spec 8400 5 8401
spec 25816 8359 25817
subst 25784 25785 25739 25813 25818
refl 25781
law 25820
subst 25783 25775 25739 25819 25821
+ 1 25778
= 25779 25823
= 25777 1
+ 256 24925
* 51 7711
+ 8493 25827
= 25828 1
+ 5 24925
+ 17 25827
= 25831 25
spec 56 8359 3793
refl 25830
law 25834
subst 25832 24925 8359 25833 25835
+ 1 25827
= 25828 25837
refl 25826
law 25839
subst 25838 256 5 16775 25840
subst 25829 25830 9773 25836 25841
spec 24272 8359 24273
subst 25825 25826 9773 25842 25843
refl 25776
law 25845
subst 25824 25774 9773 25844 25846
subst 25780 25781 25740 25822 25847
spec 25718 9773 25719
subst 25738 25776 25740 25848 25849
subst 25738 25740 25579 25773 25850
* 5233 2178
* 5235 8982
= 25853 24342
= 8982 1
* 5235 5
* 5613 17
= 25857 1
+ 256 148
+ 8493 146
= 25860 1
+ 5 148
+ 17 146
= 25863 25
refl 25862
law 25865
subst 25864 148 8359 24208 25866
+ 1 146
= 25860 25868
refl 25859
law 25870
subst 25869 256 5 16775 25871
subst 25861 25862 9773 25867 25872
spec 24363 5 24364
subst 25858 25859 9773 25873 25874
= 8982 8341
refl 2178
law 25877
subst 25876 392 5235 5647 25878
subst 25855 25856 9773 25875 25879
refl 25852
law 25881
subst 25854 2178 9773 25880 25882
* 1 8982
= 25568 25884
refl 25562
law 25886
subst 25885 168 5233 12448 25887
subst 25570 25852 25736 25883 25888
subst 25570 25736 25579 25851 25889
subst 25570 25579 25571 25735 25890
subst 25570 25571 19798 25576 25891
subst 25569 25562 19798 25892 25887
* 21298 1
= 25894 25448
= 1 25565
= 25565 1
* 605 392
* 25898 19798
* 612 654
* 25900 21298
* 1 21298
= 25901 25902
spec 8455 392 8456
refl 25899
law 25905
subst 25903 25898 19798 25904 25906
= 1 25901
* 25900 1
* 612 664
= 25909 25910
spec 12117 392 12118
spec 25911 19798 25912
subst 25908 25899 25563 25913 25906
subst 25897 25899 25397 25907 25914
refl 25563
law 25916
subst 25896 25563 25397 25915 25917
refl 25398
law 25919
subst 25895 25397 25563 25918 25920
subst 25567 19798 25562 25893 25921
* 8982 1
* 20343 25923
* 25568 8454
= 25924 25925
* 20389 59
* 661 10236
= 25927 25928
all 25929
* 15416 59
* 1398 70
= 25931 25932
all 25933
all 25934
spec 448 168 3793
spec 25935 605 25936
spec 25930 2178 25937
spec 25926 25431 25938
subst 25561 25564 25398 25922 25939
refl 25452
law 25941
subst 25560 25452 25398 25940 25942
refl 25446
law 25944
subst 25559 25398 25452 25943 25945
subst 25451 25454 25437 25557 25946
+ 25443 1
= 25444 25948
refl 25442
law 25950
subst 25949 25396 25399 3793 25951
subst 25445 25446 25437 25947 25952
+ 25424 1
* 21299 25954
+ 25443 25535
= 25955 25956
* 25413 8
+ 25414 25541
= 25958 25959
all 25960
spec 74 19799 3793
spec 25961 25432 25962
spec 25957 1 25963
subst 25440 25442 25437 25953 25964
mp 25438 25439 25965
intro 25966
mp 25430 25434 25967
intro 25968
mp 25422 3793 25969
intro 25970
gen 25971
mp 25402 25411 25972
intro 25973
dne 25974
mp 25395 3793 25975
intro 25976
gen 25977
mp 25319 25386 25978
intro 25979
dne 25980
mp 25316 3793 25981
intro 25982
gen 25983
mp 471 3793 25984
intro 25985
dne 25986
intro 25987
intro 25988
intro 25989
intro 25990
gen 25991
gen 25992
gen 25993
gen 25994
mp 494 25306 25995
intro 25996
* 6203 69
= 25998 1
* 112 83
* 112 69
* 127 26001
= 26002 1
* 112 16692
* 146 148
= 1 26005
spec 25637 70 25638
refl 444
law 26008
subst 26006 444 26004 26007 26009
= 26002 3787
= 26001 1
* 17 148
= 1 26013
= 26013 1
= 26013 70
refl 16692
law 26017
subst 26016 70 8341 8375 26018
subst 26015 25249 25117 25270 26019
subst 26014 16692 25117 26020 26018
* 17 64
= 25607 1
* 1 69
= 25616 59
refl 26024
law 26026
subst 26025 69 3010 7732 26027
* 8341 5
spec 8367 5 8369
* 70 5
= 25628 8341
refl 26031
law 26033
subst 26032 70 8341 8375 26034
= 1 25628
spec 7721 5 8380
subst 26036 26031 26022 26037 26034
subst 26023 26031 26029 26035 26038
subst 26023 26029 26024 26030 26039
subst 26023 26024 25117 26028 26040
= 26001 347
refl 83
law 26043
subst 26042 59 64 16730 26044
subst 26012 26022 25117 26041 26045
subst 26012 25117 16692 26021 26046
refl 26000
law 26048
subst 26011 83 16692 26047 26049
subst 26003 26004 444 26010 26050
spec 24185 59 24186
subst 25999 26000 444 26051 26052
gen 26053
gen 26054
gen 26055
gen 26056
mp 449 25997 26057
intro 26058
spec 431 1 3793
mp 338 26060 3793
* 17 24775
s 26062
= 1425 26063
imp 26064 89
all 26065
imp 26066 89
s 59
* 6 26068
= 26069 435
spec 26065 26068 3793
s 64
* 193 26072
* 1 1
* 1 26074
s 26075
= 26073 26076
subst 6205 5 193 3793 6291
* 6 5
s 26079
* 20031 26080
= 26081 1
+ 26074 26075
+ 26074 26083
+ 26074 26084
+ 1 26085
+ 1 26086
+ 1 26087
+ 51 26088
+ 51 26089
* 193 193
* 193 26091
s 26092
* 6 6
* 6 26094
s 26095
= 1 26096
= 26096 1
+ 26089 51
+ 433 434
+ 433 26100
+ 433 26101
+ 5 26102
+ 5 26103
+ 5 26104
+ 51 26105
+ 26106 51
= 26107 1
+ 26088 51
+ 51 26109
+ 26105 51
+ 51 26111
= 26112 325
= 26111 1
+ 51 26087
+ 1 26115
spec 9125 26087 9127
+ 26087 51
+ 1 26118
+ 26104 51
+ 5 26120
= 26121 8
= 26120 1
+ 51 26086
+ 1 26124
spec 9125 26086 9127
+ 26086 51
+ 1 26127
+ 26103 51
+ 5 26129
= 26130 8
= 26129 1
+ 51 26085
+ 1 26133
spec 9125 26085 9127
+ 26085 51
+ 1 26136
+ 26102 51
+ 5 26138
= 26139 8
= 26138 1
+ 51 26084
+ 26074 26142
+ 433 325
+ 433 1
+ 51 26145
= 26144 26146
+ 24775 8
+ 24775 1
+ 5 26149
= 26148 26150
all 26151
spec 34 26074 3793
spec 26152 51 26153
spec 26147 26084 26154
+ 26084 51
+ 26074 26156
+ 26101 51
+ 433 26158
= 26159 26145
= 26158 1
+ 51 26083
+ 26074 26162
spec 26147 26083 26154
+ 26083 51
+ 26074 26165
+ 26100 51
+ 433 26167
= 26168 26145
= 26167 1
+ 51 26075
+ 26074 26171
spec 26147 26075 26154
+ 26075 51
+ 26074 26174
+ 434 51
+ 433 26176
= 26177 26145
+ 434 1
+ 1 434
= 26179 26180
spec 15 26075 3793
spec 26181 51 26182
refl 26175
law 26184
subst 26178 26174 26171 26183 26185
+ 26100 1
+ 433 26179
= 26187 26188
+ 24775 5
+ 26190 1
= 26191 26148
all 26192
spec 23 26074 3793
spec 26193 26075 26194
spec 26189 51 26195
subst 26170 26175 26172 26186 26196
subst 26170 26172 26162 26173 26197
refl 26166
law 26199
subst 26169 26165 26162 26198 26200
+ 26101 1
+ 433 26187
= 26202 26203
spec 26193 26083 26194
spec 26204 51 26205
subst 26161 26166 26163 26201 26206
subst 26161 26163 26142 26164 26207
refl 26157
law 26209
subst 26160 26156 26142 26208 26210
+ 26102 1
+ 433 26202
= 26212 26213
spec 26193 26084 26194
spec 26214 51 26215
subst 26141 26157 26143 26211 26216
subst 26141 26143 26133 26155 26217
refl 26137
law 26219
subst 26140 26136 26133 26218 26220
+ 26103 1
+ 5 26212
= 26222 26223
spec 22 26085 9137
spec 26224 51 26225
subst 26132 26137 26134 26221 26226
subst 26132 26134 26124 26135 26227
refl 26128
law 26229
subst 26131 26127 26124 26228 26230
+ 26104 1
+ 5 26222
= 26232 26233
spec 22 26086 9137
spec 26234 51 26235
subst 26123 26128 26125 26231 26236
subst 26123 26125 26115 26126 26237
refl 26119
law 26239
subst 26122 26118 26115 26238 26240
+ 26105 1
+ 5 26232
= 26242 26243
spec 22 26087 9137
spec 26244 51 26245
subst 26114 26119 26116 26241 26246
subst 26114 26116 26089 26117 26247
refl 26110
law 26249
subst 26113 26109 26089 26248 26250
+ 26106 1
+ 51 26242
= 26252 26253
spec 5621 26088 5622
spec 26254 51 26255
subst 26108 26110 26090 26251 26256
s 26089
= 1 26107
+ 26089 0
s 26260
+ 26106 0
s 26262
= 26263 193
add0 26089
law 26265
refl 26261
law 26267
subst 26264 26260 26089 26266 26268
addS 26089 0
law 26270
subst 26108 26261 26258 26269 26271
refl 26099
law 26273
subst 26259 26099 26258 26272 26274
= 26096 193
= 26095 1
+ 1 26074
+ 1 26278
+ 51 26279
* 325 26280
+ 5 433
+ 5 26282
+ 51 26283
* 3936 26284
= 26285 1
+ 1 26084
+ 26280 26287
+ 5 26101
+ 26284 26289
= 26290 1
+ 26279 26287
+ 51 26292
+ 26283 26289
+ 51 26294
= 26295 325
= 26294 1
+ 26278 26287
+ 1 26298
+ 26282 26289
+ 5 26300
= 26301 8
= 26300 1
+ 26074 26287
+ 1 26304
+ 433 26289
+ 5 26306
= 26307 8
+ 433 8
+ 5 26145
= 26309 26310
spec 26152 1 26153
spec 26311 26084 26312
refl 26305
law 26314
subst 26308 26304 26086 26313 26315
+ 26282 1
= 26317 26310
spec 22 26074 9137
spec 26318 26287 26319
subst 26303 26305 26087 26316 26320
refl 26299
law 26322
subst 26302 26298 26087 26321 26323
+ 26283 1
+ 5 26317
= 26325 26326
spec 22 26278 9137
spec 26327 26287 26328
subst 26297 26299 26088 26324 26329
refl 26293
law 26331
subst 26296 26292 26088 26330 26332
+ 26284 1
+ 51 26325
= 26334 26335
spec 5621 26279 5622
spec 26336 26287 26337
subst 26291 26293 26089 26333 26338
* 51 26280
* 1 26280
+ 26340 26341
* 51 26284
* 5 26284
+ 26343 26344
= 26345 1
+ 26280 26341
+ 26284 26344
= 26348 26334
= 26344 1
* 1 26279
+ 52 26351
* 5 26283
+ 8411 26353
= 26354 1
+ 1 26351
+ 5 26353
= 26357 8
= 26353 1
* 1 26278
+ 26074 26360
* 5 26282
+ 433 26362
= 26363 26145
* 5 8
+ 433 59
= 26365 26366
spec 73 1 8422
spec 26367 26074 26368
refl 26361
law 26370
subst 26364 26360 26083 26369 26371
spec 26367 26278 26368
subst 26359 26361 26084 26372 26373
refl 26356
law 26375
subst 26358 26351 26084 26374 26376
+ 1 26353
= 26354 26378
refl 26352
law 26380
subst 26379 52 1 8415 26381
subst 26355 26356 26287 26377 26382
spec 8421 26279 8423
subst 26350 26352 26287 26383 26384
refl 26347
law 26386
subst 26349 26341 26287 26385 26387
+ 1 26344
= 26345 26389
= 26343 1
* 51 26279
+ 24922 26392
* 51 26283
+ 24922 26394
= 26395 1
+ 51 26392
+ 51 26394
= 26398 325
= 26394 1
* 51 26278
+ 55 26401
* 51 26282
+ 256 26403
= 26404 1
+ 1 26401
+ 5 26403
= 26407 8
= 26403 1
* 51 26074
+ 55 26410
* 51 433
+ 256 26412
= 26413 1
+ 1 26410
+ 5 26412
= 26416 8
spec 56 26074 3793
refl 26415
law 26419
subst 26417 26410 26074 26418 26420
+ 1 26412
= 26413 26422
refl 26411
law 26424
subst 26423 55 1 17145 26425
subst 26414 26415 26278 26421 26426
spec 16630 1 16631
spec 16629 26074 26428
subst 26409 26411 26278 26427 26429
refl 26406
law 26431
subst 26408 26401 26278 26430 26432
+ 1 26403
= 26404 26434
refl 26402
law 26436
subst 26435 55 1 17145 26437
subst 26405 26406 26279 26433 26438
spec 16629 26278 26428
subst 26400 26402 26279 26439 26440
refl 26397
law 26442
subst 26399 26392 26279 26441 26443
+ 1 26394
= 26395 26445
refl 26393
law 26447
subst 26446 24922 51 24937 26448
subst 26396 26397 26280 26444 26449
spec 24944 26279 24945
subst 26391 26393 26280 26450 26451
refl 26342
law 26453
subst 26390 26340 26280 26452 26454
subst 26346 26347 26288 26388 26455
spec 8520 1 8521
spec 8519 26280 26457
subst 26286 26342 26288 26456 26458
subst 26286 26288 26089 26339 26459
* 325 26091
* 3936 26094
= 26462 8517
= 26094 1
* 325 325
* 3936 3936
= 26466 1
+ 325 26278
spec 5620 26278 25356
* 1 325
+ 24942 26470
* 51 3936
* 5 3936
+ 26472 26473
= 26474 1
+ 325 26470
+ 3936 26473
= 26477 5618
= 26473 1
+ 52 26074
+ 8411 433
+ 1 433
= 26481 26482
refl 26480
law 26484
subst 26483 52 1 8415 26485
spec 8421 1 8423
subst 26479 26480 26278 26486 26487
refl 26476
law 26489
subst 26478 26470 26278 26488 26490
+ 1 26473
= 26474 26492
= 26472 1
+ 24922 256
= 26495 1
+ 51 55
+ 51 256
= 26498 325
refl 26497
law 26500
subst 26499 55 1 17145 26501
+ 1 256
= 26495 26503
refl 24943
law 26505
subst 26504 24922 51 24937 26506
subst 26496 26497 325 26502 26507
spec 24944 1 24945
subst 26494 24943 325 26508 26509
refl 26471
law 26511
subst 26493 24942 325 26510 26512
subst 26475 26476 26468 26491 26513
spec 8519 325 26457
subst 26467 26471 26468 26514 26515
subst 26467 26468 26280 26469 26516
* 325 193
* 3936 6
= 26519 8517
refl 26518
law 26521
subst 26520 193 325 25375 26522
* 1 6
= 26094 26524
refl 26091
law 26526
subst 26525 193 325 25375 26527
subst 26464 26518 26465 26523 26528
subst 26464 26465 26280 26517 26529
refl 26461
law 26531
subst 26463 26091 26280 26530 26532
* 1 26094
= 26095 26534
refl 26092
law 26536
subst 26535 193 325 25375 26537
subst 26277 26461 26281 26533 26538
subst 26277 26281 26089 26460 26539
refl 26093
law 26541
subst 26276 26092 26089 26540 26542
subst 26098 26258 26099 26275 26543
subst 26098 26099 26090 26257 26544
subst 26097 26093 26090 26545 26542
+ 51 325
+ 51 26278
* 26547 26548
+ 51 3936
+ 51 26282
* 26550 26551
= 26552 1
+ 1 26287
+ 51 26554
+ 26548 26555
+ 5 26289
+ 51 26557
+ 26551 26558
= 26559 1
+ 26278 26555
+ 51 26561
+ 26282 26558
+ 51 26563
= 26564 325
= 26563 1
+ 26074 26555
+ 1 26567
+ 433 26558
+ 5 26569
= 26570 8
= 26569 1
+ 26074 26554
+ 51 26573
+ 433 26557
+ 51 26575
= 26576 325
= 26575 1
spec 26311 26287 26312
subst 26578 26305 26087 26316 26579
refl 26574
law 26581
subst 26577 26573 26087 26580 26582
spec 26147 26554 26154
subst 26572 26574 26115 26583 26584
refl 26568
law 26586
subst 26571 26567 26115 26585 26587
spec 26318 26555 26319
subst 26566 26568 26116 26588 26589
subst 26566 26116 26089 26117 26590
refl 26562
law 26592
subst 26565 26561 26089 26591 26593
+ 26551 1
+ 51 26317
= 26595 26596
spec 5621 26278 5622
spec 26597 26555 26598
subst 26560 26562 26090 26594 26599
* 51 26548
* 325 26548
+ 26601 26602
* 51 26551
* 3936 26551
+ 26604 26605
= 26606 1
+ 26548 26602
+ 26551 26605
= 26609 26595
= 26605 1
+ 1 26083
+ 26548 26612
+ 5 26100
+ 26551 26614
= 26615 1
+ 26278 26612
+ 51 26617
+ 26282 26614
+ 51 26619
= 26620 325
= 26619 1
+ 26074 26612
+ 1 26623
+ 433 26614
+ 5 26625
= 26626 8
spec 26311 26083 26312
refl 26624
law 26629
subst 26627 26623 26287 26628 26630
spec 26318 26612 26319
subst 26622 26624 26554 26631 26632
refl 26618
law 26634
subst 26621 26617 26554 26633 26635
spec 26597 26612 26598
subst 26616 26618 26555 26636 26637
* 1 26548
+ 26601 26639
* 5 26551
+ 26604 26641
= 26642 1
+ 26548 26639
+ 26551 26641
= 26645 26595
= 26641 1
+ 52 26360
+ 8411 26362
= 26649 1
+ 1 26360
+ 5 26362
= 26652 8
refl 26651
law 26654
subst 26653 26360 26083 26369 26655
+ 1 26362
= 26649 26657
refl 26648
law 26659
subst 26658 52 1 8415 26660
subst 26650 26651 26612 26656 26661
spec 8421 26278 8423
subst 26647 26648 26612 26662 26663
refl 26644
law 26665
subst 26646 26639 26612 26664 26666
+ 1 26641
= 26642 26668
= 26604 1
+ 24922 26401
+ 24922 26403
= 26672 1
+ 51 26401
+ 51 26403
= 26675 325
refl 26674
law 26677
subst 26676 26401 26278 26430 26678
= 26672 26434
refl 26671
law 26681
subst 26680 24922 51 24937 26682
subst 26673 26674 26548 26679 26683
spec 24944 26278 24945
subst 26670 26671 26548 26684 26685
refl 26640
law 26687
subst 26669 26601 26548 26686 26688
subst 26643 26644 26613 26667 26689
spec 8519 26548 26457
subst 26611 26640 26613 26690 26691
subst 26611 26613 26555 26638 26692
refl 26608
law 26694
subst 26610 26602 26555 26693 26695
+ 1 26605
= 26606 26697
refl 26603
law 26699
subst 26698 26601 26548 26686 26700
subst 26607 26608 26556 26696 26701
* 26550 1
+ 55 8517
= 26703 26704
spec 8520 325 8521
spec 26705 26548 26706
subst 26553 26603 26556 26702 26707
subst 26553 26556 26090 26600 26708
* 193 1
s 26710
* 26547 26711
* 26550 26080
= 26713 26703
= 26080 1
+ 26278 51
+ 26282 51
= 26717 1
+ 51 26074
+ 1 26719
spec 9125 26074 9127
+ 26074 51
+ 1 26722
+ 433 51
+ 5 26724
= 26725 8
= 26145 26482
spec 15 26074 3793
spec 26727 51 26728
refl 26723
law 26730
subst 26726 26722 26719 26729 26731
spec 26318 51 26319
subst 26718 26723 26720 26732 26733
subst 26718 26720 26548 26721 26734
s 26278
= 1 26717
+ 26278 0
s 26738
+ 26282 0
s 26740
= 26741 193
add0 26278
law 26743
refl 26739
law 26745
subst 26742 26738 26278 26744 26746
addS 26278 0
law 26748
subst 26718 26739 26736 26747 26749
refl 26716
law 26751
subst 26737 26716 26736 26750 26752
= 26080 193
= 26079 1
* 325 1
* 3936 5
= 26757 1
+ 55 26074
+ 256 433
= 26760 26482
refl 26759
law 26762
subst 26761 55 1 17145 26763
spec 8519 1 26457
subst 26758 26759 26278 26764 26765
= 26079 64
refl 26710
law 26768
subst 26767 193 325 25375 26769
subst 26755 26756 26278 26766 26770
refl 26711
law 26772
subst 26754 26710 26278 26771 26773
subst 26715 26736 26716 26753 26774
subst 26715 26716 26548 26735 26775
refl 26712
law 26777
subst 26714 26711 26548 26776 26778
* 1 26080
= 26081 26780
s 193
= 20031 1
+ 325 51
+ 3936 51
= 26785 1
+ 51 3835
+ 51 3939
= 26788 325
refl 26787
law 26790
subst 26789 3835 325 25361 26791
spec 5620 51 25356
subst 26786 26787 26547 26792 26793
s 325
= 1 26785
+ 325 0
s 26797
+ 3936 0
s 26799
= 26800 193
add0 325
law 26802
refl 26798
law 26804
subst 26801 26797 325 26803 26805
addS 325 0
law 26807
subst 26786 26798 26795 26806 26808
refl 26784
law 26810
subst 26796 26784 26795 26809 26811
= 20031 193
refl 26782
law 26814
subst 26813 193 325 25375 26815
subst 26783 26795 26784 26812 26816
subst 26783 26784 26547 26794 26817
* 26782 26711
refl 26819
law 26820
subst 26781 26782 26547 26818 26821
subst 26082 26712 26549 26779 26822
subst 26082 26549 26090 26709 26823
subst 26082 26090 26093 26546 26824
subst 26077 193 5 26078 26825
mp 26070 26071 26826
intro 26827
mp 26067 3793 26828
intro 26829
gen 26830
mp 196 26061 26831
intro 26832
dne 26833
intro 26834
gen 26835
mp 441 26059 26836
intro 26837
spec 10055 1 10056
mp 338 26839 3793
mp 10053 26840 12854
intro 26841
mp 192 12866 26842
intro 26843
gen 26844
mp 432 26838 26845
intro 26846
imp 419 89
all 26848
= 21677 17
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
imp 709 26854
imp 26855 89
imp 26856 89
all 26857
imp 26858 89
* 193 5
spec 409 26860 3793
spec 26859 17 26861
imp 717 89
all 26863
imp 26864 89
spec 26863 1 3793
imp 21684 717
* 474 1
+ 26868 5
= 26869 605
imp 26870 89
all 26871
imp 26872 89
imp 26873 89
imp 19528 26874
imp 26875 89
imp 26876 19537
all 26877
= 412 612
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
imp 280 26883
imp 26884 89
= 612 282
imp 26886 89
all 26887
imp 26888 89
imp 26889 89
imp 280 26890
imp 26891 89
imp 26885 26892
all 26893
all 26894
spec 423 112 3793
spec 26895 17 26896
spec 26878 5 26897
spec 26867 1 26898
mp 419 26899 3793
mp 289 26866 26900
intro 26901
mp 26865 3793 26902
intro 26903
gen 26904
mp 26849 26862 26905
intro 26906
dne 26907
gen 26908
gen 26909
gen 26910
mp 430 26847 26911
intro 26912
mp 418 3793 21823
intro 26914
dne 26915
mp 280 3793 26916
mp 416 3793 3793
intro 26918
intro 26919
mp 418 3793 26920
intro 26921
dne 26922
spec 557 1 3793
= 1 21836
subst 26925 412 127 3793 21844
subst 3988 412 282 21845 26926
mp 283 26924 26927
intro 26928
mp 559 3793 26929
intro 26930
gen 26931
mp 415 26923 26932
intro 26933
dne 26934
mp 286 26917 26935
intro 26936
intro 26937
gen 26938
gen 26939
gen 26940
gen 26941
mp 424 26913 26942
intro 26943
= 398 168
imp 26945 89
all 26946
imp 26947 89
imp 26948 89
imp 396 26949
imp 26950 89
imp 26951 89
all 26952
imp 26953 89
imp 408 26954
all 26955
= 7 168
imp 26957 89
all 26958
imp 26959 89
+ 1425 5
= 26961 0
imp 26962 89
all 26963
imp 26964 89
imp 26965 89
imp 26960 26966
imp 26967 89
imp 26968 89
all 26969
imp 26970 89
ind 408
+ 58 0
= 26973 0
imp 26974 89
all 26975
imp 26976 89
imp 26977 89
imp 329 26978
imp 26979 89
spec 26969 0 3793
mp 329 3793 25321
* 193 0
+ 26983 0
= 26984 0
spec 26975 0 3793
* 6 0
+ 26987 0
= 26988 1
mul0 193
law 26990
add0 26983
law 26992
subst 26989 26983 0 26991 26993
mp 26985 26986 26994
intro 26995
mp 26977 26982 26996
intro 26997
mp 26980 26981 26998
intro 26999
mp 26971 26972 27000
+ 664 5
= 27002 392
imp 27003 89
all 27004
imp 27005 89
imp 27006 89
imp 13919 27007
imp 27008 89
imp 27009 89
all 27010
imp 27011 89
mp 402 3793 3793
intro 27013
intro 27014
mp 404 3793 27015
intro 27016
dne 27017
+ 14819 5
= 27019 654
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
imp 24539 27024
imp 27025 89
imp 27026 89
all 27027
imp 27028 89
= 6 392
imp 27030 89
= 13382 654
imp 27032 89
all 27033
imp 27034 89
+ 664 168
= 27036 392
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
imp 27035 27041
imp 27042 89
spec 27027 6 3793
imp 3938 89
imp 27045 13452
imp 18590 27046
spec 210 6 3793
spec 27047 392 27048
mp 21034 27049 3793
mp 27031 27050 3793
mp 27035 3793 27051
+ 397 6
= 27053 168
spec 27038 1 3793
+ 661 168
= 27056 1
s 398
s 21866
= 27059 193
refl 27058
law 27061
subst 27060 398 17 3793 27062
addS 397 5
law 27064
subst 27057 27058 168 27063 27065
mp 27054 27055 27066
intro 27067
mp 27040 27052 27068
intro 27069
mp 27043 27044 27070
intro 27071
mp 27029 3793 27072
intro 27073
+ 664 0
= 27075 392
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
imp 14685 27080
imp 27081 89
spec 27027 0 3793
spec 329 112 3793
mp 14685 3793 27084
* 392 193
+ 27086 0
= 27087 168
spec 27077 193 3793
+ 22269 0
= 27090 1
+ 397 392
= 22114 1
+ 64 1
+ 64 168
= 27094 27095
= 1 654
subst 3937 6 392 3793 3962
refl 392
law 27099
subst 27097 392 6 27098 27100
+ 58 6
refl 27102
law 27103
subst 27096 6 392 27101 27104
subst 27093 27053 168 27066 27105
mulS 392 1
law 27107
add0 27086
law 27109
subst 27091 27086 27092 27108 27110
subst 27091 27092 168 27106 27111
mp 27088 27089 27112
intro 27113
mp 27079 27085 27114
intro 27115
mp 27082 27083 27116
intro 27117
mp 27029 3793 27118
intro 27119
mp 27031 27074 27120
intro 27121
dne 27122
mp 27029 3793 27123
intro 27124
gen 27125
mp 401 27018 27126
intro 27127
dne 27128
intro 27129
mp 404 3793 22005
intro 27131
dne 27132
mp 396 27130 27133
mp 27012 3793 27134
intro 27135
gen 27136
mp 407 3793 27137
intro 27138
dne 27139
intro 27140
gen 27141
mp 26956 27001 27142
gen 27143
mp 410 26944 27144
intro 27145
imp 13457 377
imp 338 27147
all 27148
imp 27149 381
imp 27150 89
imp 27151 89
imp 338 27152
imp 27153 89
imp 27154 89
all 27155
imp 27156 89
imp 389 27157
all 27158
imp 12789 377
imp 338 27160
all 27161
imp 27162 200
imp 27163 89
imp 27164 89
imp 338 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
ind 389
= 59 168
imp 27172 89
all 27173
imp 27174 89
imp 12789 27175
imp 338 27176
all 27177
imp 102 89
imp 27178 27179
imp 27180 89
imp 27181 89
imp 329 27182
imp 27183 89
spec 27168 193 3793
= 325 0
imp 27186 89
all 27187
imp 27188 89
spec 181 0 3793
imp 108 338
imp 334 27191
all 27192
spec 125 51 3793
spec 27193 1 27194
spec 27192 0 27195
mp 338 27196 3793
mp 12789 27197 3793
mp 27189 27190 27198
intro 27199
dne 27200
intro 27201
intro 27202
gen 27203
mp 27178 3793 27204
mp 102 27205 21659
intro 27206
mp 27181 26982 27207
intro 27208
mp 27184 27185 27209
intro 27210
mp 27170 27171 27211
= 8 654
imp 27213 89
all 27214
imp 27215 89
imp 27216 377
imp 338 27217
all 27218
imp 728 89
imp 27219 27220
imp 27221 89
imp 27222 89
imp 338 27223
imp 27224 89
imp 27225 89
all 27226
imp 27227 89
* 5 168
= 325 27229
imp 27230 89
all 27231
imp 27232 89
= 59 8957
imp 27234 89
all 27235
imp 27236 89
imp 13457 27237
imp 338 27238
all 27239
= 113 27229
imp 27241 89
all 27242
imp 27243 89
imp 27244 89
imp 27240 27245
imp 27246 89
imp 27247 89
imp 27233 27248
imp 27249 89
spec 27226 26524 3793
= 325 168
imp 27252 89
all 27253
imp 27254 89
spec 345 1 3793
spec 344 6 27256
mp 338 27257 3793
spec 329 5 3793
mp 27255 27258 27259
mp 27233 3793 27260
imp 3937 89
= 70 112
imp 27263 89
all 27264
imp 27265 89
= 70 148
imp 27267 89
all 27268
imp 27269 89
imp 27266 27270
spec 358 1 3793
spec 357 5 27272
spec 27271 168 27273
imp 457 509
imp 338 27275
spec 27276 1 3793
mp 338 27277 3793
spec 360 17 24657
spec 209 168 22357
mp 13457 27280 3793
mp 27262 27281 3793
mp 396 27279 27282
mp 373 27278 27283
mp 377 27274 27284
mp 27237 3793 27285
intro 27286
= 64 27229
spec 27235 5 3793
= 8341 8957
subst 3011 1 168 3793 3969
= 397 12352
spec 66 168 3793
spec 27292 5 27293
subst 27290 168 1 27291 27294
mp 27288 27289 27295
intro 27296
mp 27237 3793 27297
intro 27298
mp 27262 27287 27299
intro 27300
dne 27301
intro 27302
intro 27303
gen 27304
mp 27240 3793 27305
= 8 27229
imp 27307 89
all 27308
imp 27309 89
spec 20831 1 20832
spec 22502 26524 27311
mp 121 27312 3793
spec 368 1 3793
spec 367 6 27314
mp 27255 27315 27259
mp 27310 27313 27316
mp 27244 27306 27317
intro 27318
mp 27247 27261 27319
intro 27320
mp 27250 27251 27321
intro 27322
intro 27323
mp 121 3793 3793
intro 27325
intro 27326
mp 382 3793 27327
intro 27328
dne 27329
mp 121 27324 27330
intro 27331
mp 380 3793 3793
intro 27333
intro 27334
mp 382 3793 27335
intro 27336
dne 27337
mp 380 27332 27338
intro 27339
mp 383 3793 3793
intro 27341
intro 27342
mp 385 3793 27343
intro 27344
dne 27345
mp 383 27340 27346
intro 27347
mp 385 3793 20999
intro 27349
dne 27350
mp 338 27348 27351
intro 27352
mp 386 27353 3793
mp 27228 3793 27354
intro 27355
gen 27356
mp 388 3793 27357
intro 27358
dne 27359
intro 27360
gen 27361
mp 27159 27212 27362
gen 27363
mp 391 27146 27364
intro 27365
+ 9025 1
= 27367 69
imp 27368 89
all 27369
imp 27370 89
= 25 9025
imp 27372 89
all 27373
imp 27374 89
= 113 9027
imp 27376 89
all 27377
imp 27378 89
+ 9027 1
= 27380 5
imp 27381 89
all 27382
imp 27383 89
imp 27384 121
imp 27379 27385
spec 22503 8411 22504
spec 27386 59 27387
= 5 8411
spec 22360 8411 22361
= 1 9025
refl 8411
law 27392
subst 27391 8411 5 9804 27393
mp 27389 27390 27394
mp 27375 27388 27395
= 27380 148
imp 27397 89
all 27398
imp 27399 89
imp 338 27400
imp 13686 27401
= 147 7740
imp 27403 89
all 27404
imp 27405 89
imp 108 27406
imp 13742 27407
all 27408
+ 7773 1
= 27410 148
imp 27411 89
all 27412
imp 27413 89
imp 108 27414
imp 2816 27415
all 27416
all 27417
spec 157 5 3793
spec 27418 5 27419
spec 27409 51 27420
spec 27402 1 27421
mp 14056 27422 21028
mp 338 27423 3793
mp 27371 27396 27424
intro 27425
gen 27426
gen 27427
mp 369 27366 27428
intro 27429
+ 3934 1
= 27431 3939
imp 27432 89
all 27433
imp 27434 89
= 15556 18
imp 27436 89
all 27437
imp 27438 89
imp 27439 6682
all 27440
spec 166 5 3793
spec 27441 1 27442
spec 164 51 27443
= 169 3939
imp 27445 89
all 27446
imp 27447 89
= 27431 168
imp 27449 89
all 27450
imp 27451 89
+ 3834 1
= 27453 392
imp 27454 89
all 27455
imp 27456 89
= 27453 5
imp 27458 89
all 27459
imp 27460 89
imp 18590 27461
imp 27457 27462
+ 4966 1
= 27464 17
imp 27465 89
all 27466
imp 27467 89
= 27464 5
imp 27469 89
all 27470
imp 27471 89
imp 108 27472
imp 27468 27473
all 27474
spec 125 3939 3793
spec 27475 6 27476
spec 27463 3835 27477
= 3939 6
imp 3935 27461
spec 110 3939 3793
spec 27480 6 27481
mp 27479 27482 3964
mp 27452 27478 27483
= 7 3939
imp 27485 89
all 27486
imp 27487 89
= 758 168
imp 27489 89
all 27490
imp 27491 89
imp 186 18590
imp 27492 27493
spec 18595 193 18596
spec 27494 3835 27495
mp 173 27496 3793
= 193 3835
imp 25359 186
spec 110 193 3793
spec 27499 3835 27500
subst 25362 3835 325 25361 25373
subst 25359 325 3835 27502 25375
mp 27498 27501 27503
mp 27488 27497 27504
mp 27448 27484 27505
mp 27435 27444 27506
intro 27507
gen 27508
gen 27509
mp 362 27430 27510
intro 27511
= 3787 442
imp 27513 89
all 27514
imp 27515 89
* 112 64
= 27517 69
spec 27514 64 3793
= 7754 1
* 347 5
= 7772 8341
refl 27521
law 27523
subst 27522 347 17 3793 27524
= 1 7772
spec 16474 1 16475
spec 7743 5 27527
subst 27526 27521 27517 27528 27524
subst 27520 27521 69 27525 27529
mp 27518 27519 27530
intro 27531
mp 27516 3793 27532
intro 27533
gen 27534
mp 350 3793 27535
intro 27536
dne 27537
intro 27538
gen 27539
gen 27540
gen 27541
mp 359 27512 27542
intro 27543
+ 24922 1
= 27545 69
imp 27546 89
all 27547
imp 27548 89
= 325 24922
imp 27550 89
all 27551
imp 27552 89
= 27545 5
imp 27554 89
all 27555
imp 27556 89
imp 27557 338
imp 27553 27558
spec 27193 24922 27194
spec 27559 59 27560
= 51 24922
= 51 1
imp 27563 338
spec 110 51 3793
spec 27564 24922 27565
= 1 24922
refl 24922
law 27568
subst 27567 24922 51 24937 27569
mp 27562 27566 27570
mp 27553 27561 27571
= 27545 148
imp 27573 89
all 27574
imp 27575 89
imp 338 27576
imp 586 27577
= 22560 7740
imp 27579 89
all 27580
imp 27581 89
imp 108 27582
imp 453 27583
all 27584
spec 22575 5 22576
spec 27585 51 27586
spec 27578 1 27587
mp 334 27588 3793
mp 338 27589 3793
mp 27549 27572 27590
intro 27591
intro 27592
gen 27593
gen 27594
mp 346 27544 27595
intro 27596
imp 97 329
spec 175 0 3793
spec 27598 1 27599
mp 97 27600 12820
gen 27601
mp 330 27597 27602
intro 27603
= 51 263
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
imp 261 27609
imp 27610 89
= 51 282
imp 27612 89
all 27613
imp 27614 89
imp 27615 89
imp 280 27616
imp 27617 89
= 51 301
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
imp 299 27623
imp 27624 89
imp 27618 27625
imp 274 27626
all 27627
all 27628
imp 27611 89
imp 27629 27630
imp 27631 89
imp 27632 89
imp 27611 27633
imp 27634 89
imp 27635 89
all 27636
imp 27637 89
spec 322 51 3793
s 24922
= 255 27640
imp 27641 89
all 27642
imp 27643 89
* 1 27640
+ 27645 51
= 51 27646
imp 27647 89
all 27648
imp 27649 89
imp 27650 89
imp 27644 27651
imp 27652 89
* 168 51
s 27654
= 7 27655
imp 27656 89
all 27657
imp 27658 89
* 1 27655
+ 27660 5
= 51 27661
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
imp 27659 27666
imp 27667 89
* 293 51
s 27669
= 292 27670
imp 27671 89
all 27672
imp 27673 89
* 1 27670
+ 27675 290
= 51 27676
imp 27677 89
all 27678
imp 27679 89
imp 27680 89
imp 27674 27681
imp 27682 89
imp 27668 27683
imp 274 27684
all 27685
all 27686
imp 27653 89
imp 27687 27688
imp 27689 89
imp 27690 89
imp 27653 27691
imp 27692 89
spec 27636 51 3793
+ 254 0
= 27695 27640
spec 27642 0 3793
= 27695 1
+ 51 51
= 1 27640
= 27640 1
= 1 27699
= 27699 1
+ 51 0
s 27704
= 27705 193
refl 27705
law 27707
subst 27706 27704 51 13927 27708
addS 51 0
law 27710
subst 27703 27705 254 27709 27711
refl 27699
law 27713
subst 27702 27699 254 27712 27714
= 27640 193
refl 27640
law 27717
subst 27716 24922 51 24937 27718
subst 27701 254 27699 27715 27719
subst 27700 27640 27699 27720 27718
+ 27699 0
add0 27699
law 27723
= 27695 6926
refl 27695
law 27726
subst 27725 254 27699 27715 27727
subst 27698 27722 27699 27724 27728
subst 27698 27699 27640 27721 27729
mp 27696 27697 27730
intro 27731
mp 27644 3793 27732
* 0 27640
+ 27734 51
= 51 27735
spec 27648 0 3793
= 1 27735
= 27735 1
+ 0 51
spec 3 51 3793
= 27735 3835
= 27734 1
* 0 27699
spec 49 27699 3793
= 27734 48
refl 27734
law 27747
subst 27746 27640 27699 27720 27748
subst 27743 27744 0 27745 27749
refl 27735
law 27751
subst 27742 27734 0 27750 27752
subst 27739 27740 51 27741 27753
subst 27738 27735 51 27754 27752
mp 27736 27737 27755
intro 27756
mp 27650 27733 27757
intro 27758
mp 27653 3793 27759
mp 27687 3793 21077
mp 27653 27761 27759
intro 27762
mp 27690 27760 27763
intro 27764
mp 27693 27694 27765
intro 27766
mp 27638 27639 27767
intro 27768
mp 324 27604 27769
intro 27770
imp 132 89
= 18 25
= 5258 13
= 112 5
imp 27774 27775
all 27776
spec 46 5 3793
spec 27777 1 27778
spec 44 17 27779
= 2427 1
= 1 135
imp 2677 89
imp 27783 10007
spec 206 112 3793
spec 27784 17 27785
mp 27772 27786 3793
mp 234 5702 27787
refl 25
law 27789
subst 27782 25 112 27788 27790
mp 236 3793 3793
intro 27792
intro 27793
mp 240 3793 27794
intro 27795
dne 27796
mp 234 27797 27787
subst 27781 112 25 27791 27798
mp 27773 27780 27799
mp 104 3793 27800
intro 27801
mp 244 3793 3793
intro 27803
intro 27804
mp 246 3793 27805
intro 27806
dne 27807
mp 132 27808 3793
subst 3011 1 0 27809 3969
mp 238 3793 3793
intro 27811
intro 27812
mp 240 3793 27813
intro 27814
dne 27815
mp 132 27816 3793
subst 6255 0 1 27810 27817
mp 104 3793 27818
intro 27819
mp 27772 27802 27820
intro 27821
dne 27822
intro 27823
intro 27824
gen 27825
gen 27826
gen 27827
gen 27828
mp 253 27771 27829
intro 27830
imp 117 89
= 221 220
* 112 193
= 220 27834
imp 27835 13497
imp 234 27836
= 27834 221
imp 27838 27775
imp 6682 27839
all 27840
spec 226 5 3793
spec 27841 17 27842
spec 27837 1 27843
imp 27220 457
spec 206 17 3793
spec 27845 5 27846
mp 27832 27847 3793
mp 468 27844 27848
* 112 6
= 1 27850
refl 220
law 27852
subst 27851 220 221 3793 27853
mp 27833 27849 27854
subst 6205 5 17 27855 6291
mp 37 3793 27856
intro 27857
= 27834 220
imp 27859 13495
imp 132 27860
* 127 193
= 27862 221
= 127 5
imp 27863 27864
imp 5675 27865
all 27866
spec 226 17 3793
spec 27867 5 27868
spec 27861 1 27869
mp 117 27870 3793
mp 222 27871 3793
mp 37 3793 27872
intro 27873
mp 27832 27858 27874
intro 27875
dne 27876
intro 27877
gen 27878
gen 27879
gen 27880
mp 230 27831 27881
intro 27882
= 26524 0
= 127 128
= 1 5633
refl 5631
law 27887
subst 27886 5631 112 5637 27888
subst 27885 0 1 12854 27889
subst 3875 113 17 3793 27890
intro 27891
= 27094 0
= 16720 0
imp 27894 191
spec 218 64 3793
spec 27895 1 27896
+ 3010 5
= 27898 1
= 1 27229
mulS 1 5
law 27901
refl 26524
law 27903
subst 27900 26524 27094 27902 27904
subst 27899 26524 0 3793 27905
mp 27893 27897 27906
mp 191 27892 27907
intro 27908
+ 27850 26524
+ 27850 0
= 27910 27911
+ 1 27229
= 27913 6926
= 27229 0
imp 27914 27915
+ 1 8957
= 27917 13
= 8957 5
imp 27918 27919
all 27920
spec 46 26524 3793
spec 27921 0 27922
spec 27916 27850 27923
* 127 168
+ 27925 27229
= 27926 1
* 113 6
* 4458 168
= 27929 1
* 17 6
* 112 168
= 27932 1
+ 27925 0
= 1 27934
add0 27850
law 27936
refl 27911
law 27938
subst 27935 27911 27850 27937 27939
= 1 27925
refl 27850
law 27942
subst 27941 27850 27931 3793 27943
subst 27933 27850 27911 27940 27944
= 27929 2179
refl 27928
law 27947
subst 27946 113 17 3793 27948
subst 27930 27931 27911 27945 27949
+ 8359 112
+ 64 27951
+ 1 27952
= 1 27929
* 5258 3936
* 9059 5233
= 27956 1
+ 1 64
+ 27958 27951
+ 25582 1
+ 5 16720
= 27960 27961
spec 22 64 9137
spec 27962 27951 27963
* 1 3936
* 112 3936
+ 27965 27966
* 5 5233
* 127 5233
+ 27968 27969
= 27970 1
+ 27958 27966
+ 25582 27969
= 27973 27960
= 27969 1
+ 112 8359
spec 5240 8359 5241
+ 9027 148
* 127 51
+ 27979 146
= 27980 1
+ 112 148
+ 127 146
= 27983 128
refl 27982
law 27985
subst 27984 148 8359 24208 27986
= 27980 25868
spec 53 112 3793
refl 27978
law 27990
subst 27988 9027 112 27989 27991
subst 27981 27982 27976 27987 27992
* 127 325
+ 27979 3787
= 27994 27995
spec 25659 51 25660
spec 27996 5 27997
subst 27975 27978 27976 27993 27998
subst 27975 27976 27951 27977 27999
refl 27972
law 28001
subst 27974 27966 27951 28000 28002
+ 1 27969
= 27970 28004
= 27968 1
+ 52 64
+ 8411 3010
+ 1 3010
= 28008 28009
refl 28007
law 28011
subst 28010 52 1 8415 28012
spec 8421 5 8423
subst 28006 28007 27958 28013 28014
refl 27967
law 28016
subst 28005 27965 27958 28015 28017
subst 27971 27972 27959 28003 28018
spec 9096 3936 9098
subst 27957 27967 27959 28019 28020
subst 27957 27959 27953 27964 28021
* 5258 6
* 9059 168
= 28024 9094
refl 28023
law 28026
subst 28025 6 3936 3960 28027
subst 27946 113 5258 9161 27948
subst 27930 28023 27955 28028 28029
subst 27930 27955 27953 28022 28030
subst 27954 27928 27953 28031 27948
+ 27951 27958
+ 7711 127
+ 28034 25582
= 28035 1
+ 64 112
+ 1 28037
+ 8359 28038
+ 3010 127
+ 5 28040
+ 7711 28041
= 28042 1
+ 8359 28037
+ 1 28044
+ 7711 28040
+ 5 28046
= 28047 8
+ 7711 16720
+ 3010 9777
= 28049 28050
spec 25764 64 25765
spec 28051 112 28052
refl 28045
law 28054
subst 28048 28044 27952 28053 28055
spec 25764 1 25765
spec 24809 28037 28057
subst 28043 28045 27953 28056 28058
+ 112 27958
+ 8359 28060
+ 127 25582
+ 7711 28062
= 28063 9777
= 28062 1
+ 112 64
+ 1 28066
+ 127 3010
+ 5 28068
= 28069 8
spec 5240 64 5241
refl 28067
law 28072
subst 28070 28066 28037 28071 28073
spec 9070 64 23374
subst 28065 28067 28038 28074 28075
refl 28061
law 28077
subst 28064 28060 28038 28076 28078
+ 28034 1
+ 7711 128
= 28080 28081
+ 15987 5
+ 28083 1
= 28084 25760
all 28085
spec 23 8359 3793
spec 28086 112 28087
spec 28082 27958 28088
subst 28036 28061 28039 28079 28089
subst 28036 28039 27953 28059 28090
+ 27951 26524
+ 28034 27229
= 28093 28080
= 27229 1
= 27229 59
subst 28096 6 3936 3960 27904
subst 28095 27965 27958 28015 28097
refl 28092
law 28099
subst 28094 26524 27958 28098 28100
= 27926 27913
= 27925 1
= 27925 3787
subst 28104 6 3936 3960 27943
subst 28103 27966 27951 28000 28105
refl 27910
law 28107
subst 28102 27850 27951 28106 28108
subst 27927 28092 28033 28101 28109
subst 27927 28033 27953 28091 28110
subst 27927 27953 27928 28032 28111
subst 27927 27928 27911 27950 28112
mp 27912 27924 28113
mp 27884 27909 28114
mp 13495 3793 28115
intro 28116
gen 28117
mp 116 3793 28118
intro 28119
dne 28120
intro 28121
intro 28122
gen 28123
gen 28124
gen 28125
mp 227 27883 28126
intro 28127
+ 5 193
= 28129 0
= 193 0
imp 28130 28131
imp 217 28132
all 28133
= 6926 0
imp 28135 912
ind 217
mp 28136 28137 6946
= 9 0
nz 8
law 28140
s 18
= 28142 1
+ 17 6
= 1 28144
addS 5 1
law 28146
refl 28129
law 28148
subst 28145 28129 9 28147 28149
subst 28143 28129 0 3793 28150
mp 28139 28141 28151
intro 28152
dne 28153
intro 28154
intro 28155
gen 28156
mp 28134 28138 28157
gen 28158
mp 219 28128 28159
intro 28160
spec 20012 1 20013
mp 108 28162 3793
mp 187 28163 3793
mp 186 19397 28164
mp 204 28165 3793
mp 14051 19393 28166
intro 28167
dne 28168
intro 28169
intro 28170
gen 28171
gen 28172
mp 215 28161 28173
intro 28174
spec 1784 1 3793
= 13513 1
= 1 133
refl 135
law 28179
subst 28178 135 17 3793 28180
subst 9870 17 135 28181 9935
= 13513 128
+ 112 193
+ 127 6
= 1 28185
= 28185 1
+ 112 325
+ 127 3936
= 28189 1
+ 51 113
+ 51 4458
= 28192 325
refl 28191
law 28194
subst 28193 113 5258 9161 28195
spec 5248 1 5254
subst 28190 28191 9057 28196 28197
= 28185 128
refl 28184
law 28200
subst 28199 193 325 25375 28201
subst 28187 28188 9057 28198 28202
subst 28186 28184 9057 28203 28201
+ 5235 1
+ 5613 5
= 28206 1
spec 5617 1 5623
subst 28207 28191 9057 28196 28208
= 13513 13
refl 758
law 28211
subst 28210 392 5235 5647 28212
subst 28177 28205 9057 28209 28213
subst 28177 9057 28184 28204 28214
subst 28183 193 5 26078 28215
subst 28177 135 17 28182 28216
mp 1749 28176 28217
intro 28218
mp 1786 3793 28219
intro 28220
gen 28221
mp 196 12867 28222
intro 28223
dne 28224
mp 1752 3793 28225
intro 28226
= 112 113
= 1 5631
refl 3946
law 28230
subst 28229 3946 17 12438 28231
subst 28228 0 1 12854 28232
subst 6513 25 5 3793 28233
mp 37 3793 28234
intro 28235
dne 28236
mp 1752 3793 28237
intro 28238
mp 192 28227 28239
intro 28240
dne 28241
mp 1752 3793 28242
intro 28243
gen 28244
mp 107 3793 28245
intro 28246
dne 28247
intro 28248
intro 28249
gen 28250
gen 28251
mp 211 28175 28252
intro 28253
imp 1336 13391
all 28255
imp 206 28256
all 28257
imp 97 89
imp 28259 12789
all 28260
ind 206
mp 97 3793 12820
intro 28263
dne 28264
intro 28265
gen 28266
mp 28261 28262 28267
spec 175 1 3793
spec 174 17 28269
spec 27845 1 3793
= 655 6
imp 28272 89
all 28273
imp 28274 89
imp 728 28275
spec 175 17 3793
spec 28276 1 28277
mp 121 28278 3793
subst 13503 193 5 26078 28279
mp 1752 3793 28280
intro 28281
mp 381 28271 28282
mp 373 28270 28283
subst 27216 193 5 26078 28284
mp 12677 3793 28285
intro 28286
gen 28287
mp 196 12867 28288
intro 28289
dne 28290
mp 13391 3793 28291
intro 28292
spec 97 6 3793
subst 13457 0 1 12854 28294
mp 13391 3793 28295
intro 28296
mp 192 28293 28297
intro 28298
dne 28299
intro 28300
gen 28301
intro 28302
gen 28303
mp 28258 28268 28304
mp 207 28254 28305
intro 28306
imp 28131 89
= 6 193
imp 28309 89
all 28310
imp 28311 89
imp 28308 28312
imp 198 28313
all 28314
imp 912 89
= 0 193
imp 28317 89
all 28318
imp 28319 89
imp 28316 28320
ind 198
mp 912 3793 6945
intro 28323
dne 28324
intro 28325
mp 28321 28322 28326
= 193 193
spec 28310 1 3793
refl 193
law 28330
mp 28328 28329 28331
intro 28332
intro 28333
intro 28334
gen 28335
mp 28315 28327 28336
mp 199 28307 28337
intro 28338
spec 110 1 3793
spec 109 5 28340
subst 6205 5 1 3793 6291
mp 3011 28341 28342
mp 204 19398 28343
mp 14051 19393 28344
intro 28345
intro 28346
gen 28347
gen 28348
mp 190 28339 28349
intro 28350
nz 1
law 28352
= 28129 3944
+ 1 6
= 28355 6926
= 6 0
imp 28356 28357
+ 1 168
= 28359 13
= 168 5
imp 28360 28361
all 28362
spec 46 193 3793
spec 28363 0 28364
spec 28358 5 28365
= 28144 1
= 1 3946
refl 3944
law 28369
subst 28368 3944 5 3950 28370
subst 25335 5 3944 28371 3793
+ 17 3936
= 28373 1
+ 17 325
= 28375 25344
spec 23216 51 23217
spec 28376 1 28377
subst 28374 5619 25332 25342 28378
= 28144 25
subst 28380 193 325 25375 28149
subst 28367 9124 25332 28379 28381
subst 28367 25332 7 25354 28382
subst 28367 7 3944 28372 28383
mp 28354 28366 28384
mp 28131 28353 28385
mp 89 3793 28386
intro 28387
gen 28388
mp 179 3793 28389
intro 28390
dne 28391
intro 28392
gen 28393
mp 182 28351 28394
intro 28395
spec 27490 1 3793
+ 392 5
= 28398 193
subst 27782 25 5 3793 27790
subst 6205 5 25 28400 6291
= 28398 1
+ 51 42
s 25
s 135
= 1 28405
= 28405 1
+ 42 51
+ 5 112
+ 28409 51
= 28410 1
+ 1 5233
spec 9125 17 9127
+ 1 3934
+ 5 3834
= 28415 8
refl 28414
law 28417
subst 28416 3934 5233 5261 28418
+ 28409 1
= 28420 23214
spec 22 17 9137
spec 28421 51 28422
subst 28411 28414 28412 28419 28423
subst 28411 28412 28403 28413 28424
s 42
= 1 28410
+ 42 0
s 28428
+ 28409 0
s 28430
= 28431 193
add0 42
law 28433
refl 28429
law 28435
subst 28432 28428 42 28434 28436
addS 42 0
law 28438
subst 28411 28429 28426 28437 28439
refl 28408
law 28441
subst 28427 28408 28426 28440 28442
= 28405 193
spec 5259 1 5260
refl 28404
law 28446
subst 28444 25 42 28445 28447
subst 28407 28426 28408 28443 28448
subst 28407 28408 28403 28425 28449
subst 28406 28404 28403 28450 28447
+ 5235 5
= 28452 1
+ 51 135
= 28454 325
refl 25344
law 28456
subst 28455 25 42 28445 28457
= 28205 28191
spec 5621 17 5622
spec 28459 1 28460
subst 28453 25344 28403 28458 28461
= 28398 13
refl 169
law 28464
subst 28463 168 5233 12448 28465
subst 28402 25343 28403 28462 28466
subst 28402 28403 28404 28451 28467
subst 28399 25 5 28401 28468
mp 170 28397 28469
intro 28470
mp 27492 3793 28471
intro 28472
gen 28473
mp 107 3793 28474
intro 28475
dne 28476
intro 28477
gen 28478
gen 28479
mp 176 28396 28480
intro 28481
spec 130 1 3793
+ 113 5
= 28484 18
= 15556 113
= 4458 112
imp 28486 28487
= 20551 8
= 20550 5
imp 28489 28490
all 28491
spec 40 113 3793
spec 28492 17 28493
spec 28488 5 28494
+ 4458 17
= 28496 1
+ 1 28409
+ 133 5
= 1 28499
= 28499 1
+ 17 127
+ 28502 5
= 28503 1
+ 5 5258
spec 32 112 23232
+ 17 4458
= 28507 25
refl 23214
law 28509
subst 28508 113 5258 9161 28510
+ 28502 1
+ 17 128
= 28512 28513
spec 9782 112 9783
spec 28514 1 28515
subst 28504 23214 28505 28511 28516
subst 28504 28505 28498 28506 28517
= 28499 13
spec 5240 5 5241
refl 159
law 28521
subst 28519 135 28409 28520 28522
subst 28501 28420 28498 28518 28523
subst 28500 159 28498 28524 28522
+ 5258 5
+ 9059 17
= 28527 1
+ 1 135
+ 5 133
= 28530 8
refl 28529
law 28532
subst 28531 135 28409 28520 28533
spec 9136 5 9138
subst 28528 28529 28498 28534 28535
= 28496 42
refl 28484
law 28538
subst 28537 113 5258 9161 28539
subst 28497 28526 28498 28536 28540
subst 28497 28498 159 28525 28541
subst 28497 159 18 3793 28542
mp 28485 28495 28543
mp 114 28483 28544
intro 28545
mp 132 3793 28546
intro 28547
gen 28548
mp 162 3793 28549
intro 28550
dne 28551
intro 28552
gen 28553
gen 28554
gen 28555
mp 167 28482 28556
intro 28557
+ 3008 1
= 28559 146
imp 28560 89
all 28561
imp 28562 89
+ 16479 1
= 28564 3008
imp 28565 89
all 28566
imp 28567 89
+ 8359 3787
+ 3008 28569
= 28570 146
spec 28566 28569 3793
+ 7711 64
+ 16479 28573
= 28574 3971
= 1 5187
refl 568
law 28577
subst 28576 568 127 3793 28578
subst 3974 127 568 28579 3996
* 5187 5
+ 7711 28581
+ 16479 28582
* 5187 1
= 28583 28584
subst 8986 113 17 3793 9008
subst 9870 17 113 28586 9935
= 28583 1
+ 8359 15987
+ 7728 28589
+ 64 28590
* 568 113
* 5187 4458
= 1 28593
= 28593 1
+ 5 458
* 28596 5258
+ 17 605
* 28598 9059
= 28599 1
+ 64 8359
+ 7728 15987
+ 28601 28602
+ 3010 7711
+ 12127 16003
+ 28604 28605
= 28606 1
+ 8359 28602
+ 64 28608
+ 7711 28605
+ 3010 28610
= 28611 16720
+ 7711 22888
+ 12127 9777
= 28613 28614
spec 25764 7728 25765
spec 28615 15987 28616
refl 28609
law 28618
subst 28612 28608 28590 28617 28619
+ 28604 1
= 28621 28050
spec 17599 8359 17600
spec 28622 28602 28623
subst 28607 28609 28591 28620 28624
* 5 5258
* 458 5258
+ 28626 28627
* 17 9059
* 605 9059
+ 28629 28630
= 28631 1
+ 28601 28627
+ 28604 28630
= 28634 28621
= 28630 1
+ 7159 3008
+ 7784 16479
= 28638 1
+ 7728 3008
+ 12127 16479
= 28641 22888
refl 28640
law 28643
subst 28642 3008 15987 16482 28644
+ 1 16479
= 28638 28646
refl 28637
law 28648
subst 28647 7159 7728 16526 28649
subst 28639 28640 28602 28645 28650
* 605 8
+ 7784 8449
= 28652 28653
spec 10354 1 10355
spec 28654 112 28655
subst 28636 28637 28602 28651 28656
refl 28633
law 28658
subst 28635 28627 28602 28657 28659
+ 1 28630
= 28631 28661
= 28629 1
+ 59 8359
+ 69 7711
= 28665 9802
refl 28664
law 28667
subst 28666 59 64 16730 28668
spec 72 112 17129
subst 28663 28664 28601 28669 28670
refl 28628
law 28672
subst 28662 28626 28601 28671 28673
subst 28632 28633 28603 28660 28674
* 28598 1
+ 70 8449
= 28676 28677
spec 9826 458 9827
spec 28678 5258 28679
subst 28600 28628 28603 28675 28680
subst 28600 28603 28591 28625 28681
* 28596 113
* 28598 4458
= 28684 28676
refl 28683
law 28686
subst 28685 113 5258 9161 28687
* 1 4458
= 28593 28689
spec 15330 5 15331
refl 28592
law 28692
subst 28690 568 28596 28691 28693
subst 28595 28683 28597 28688 28694
subst 28595 28597 28591 28682 28695
subst 28594 28592 28591 28696 28693
+ 7728 8359
+ 64 28698
+ 15987 28699
+ 12127 7711
+ 3010 28701
+ 16003 28702
= 28703 1
+ 15987 28698
+ 64 28705
+ 16003 28701
+ 3010 28707
= 28708 16720
= 28707 1
+ 15987 8359
+ 7728 28711
+ 16003 7711
+ 12127 28713
= 28714 22888
+ 16003 1
+ 1 16003
= 28716 28717
spec 15 15987 3793
spec 28718 8359 28719
refl 28712
law 28721
subst 28715 28711 28589 28720 28722
+ 16003 22888
+ 12127 28716
= 28724 28725
+ 10127 8
+ 10127 1
+ 5 28728
= 28727 28729
all 28730
spec 34 15987 3793
spec 28731 7728 28732
spec 28726 8359 28733
subst 28710 28712 28590 28723 28734
refl 28706
law 28736
subst 28709 28705 28590 28735 28737
+ 16003 16720
+ 3010 28716
= 28739 28740
spec 28731 64 28732
spec 28741 28698 28742
subst 28704 28706 28591 28738 28743
* 568 1
+ 8359 28745
+ 15987 28746
+ 16003 28582
= 28748 28716
= 28582 1
+ 64 7728
+ 8359 28751
+ 3010 12127
+ 7711 28753
= 28754 1
+ 8359 7728
+ 64 28756
+ 7711 12127
+ 3010 28758
= 28759 16720
spec 25604 7728 25605
refl 28757
law 28762
subst 28760 28756 28698 28761 28763
spec 28051 7728 28052
subst 28755 28757 28699 28764 28765
= 28582 9777
= 28581 1
* 28596 1
* 28598 5
= 28770 1
+ 59 7159
+ 69 7784
= 28773 1
+ 64 7159
+ 3010 7784
= 28776 16720
refl 28775
law 28778
subst 28777 7159 7728 16526 28779
= 28773 17143
refl 28772
law 28782
subst 28781 59 64 16730 28783
subst 28774 28775 28751 28780 28784
spec 28678 1 28679
subst 28771 28772 28751 28785 28786
= 28581 64
refl 28745
law 28789
subst 28788 568 28596 28691 28790
subst 28768 28769 28751 28787 28791
refl 28746
law 28793
subst 28767 28745 28751 28792 28794
subst 28750 28752 28699 28766 28795
refl 28747
law 28797
subst 28749 28746 28699 28796 28798
+ 1 28582
= 28583 28800
+ 3008 28746
refl 28802
law 28803
subst 28801 3008 15987 16482 28804
subst 28588 28747 28700 28799 28805
subst 28588 28700 28591 28744 28806
subst 28588 28591 28592 28697 28807
subst 28585 113 17 28587 28808
subst 28575 568 127 28580 28809
mp 28571 28572 28810
intro 28811
mp 28568 3793 28812
intro 28813
gen 28814
mp 116 3793 28815
intro 28816
dne 28817
mp 28563 3793 28818
intro 28819
gen 28820
mp 131 3793 28821
intro 28822
dne 28823
intro 28824
intro 28825
gen 28826
gen 28827
gen 28828
gen 28829
mp 158 28558 28830
intro 28831
+ 1055 1
= 28833 133
imp 28834 89
all 28835
imp 28836 89
+ 3858 1
= 28838 1055
imp 28839 89
all 28840
imp 28841 89
+ 1055 8
= 28843 133
spec 28840 8 3793
+ 3858 18
= 28846 5258
+ 5187 1
= 28846 28848
= 28846 1
+ 112 458
+ 5 28851
+ 1 28852
+ 568 113
+ 5187 4458
= 1 28855
= 28855 1
+ 28596 5258
+ 28598 9059
= 28859 1
+ 1 28851
+ 5 28861
spec 32 28851 23232
+ 458 5258
+ 5 28864
+ 605 9059
+ 17 28866
= 28867 25
= 28866 1
+ 1 1055
+ 5 3858
= 28871 8
spec 15330 112 15331
refl 28870
law 28874
subst 28872 1055 28851 28873 28875
spec 15226 1 15227
spec 11330 112 28877
subst 28869 28870 28861 28876 28878
refl 28865
law 28880
subst 28868 28864 28861 28879 28881
+ 28598 1
+ 17 1126
= 28883 28884
spec 9782 458 9783
spec 28885 5258 28886
subst 28860 28865 28862 28882 28887
subst 28860 28862 28853 28863 28888
+ 28596 113
+ 28598 4458
= 28891 28883
refl 28890
law 28893
subst 28892 113 5258 9161 28894
+ 1 4458
= 28855 28896
refl 28854
law 28898
subst 28897 568 28596 28691 28899
subst 28857 28890 28858 28895 28900
subst 28857 28858 28853 28889 28901
subst 28856 28854 28853 28902 28899
+ 28851 13
+ 127 605
+ 28905 9769
= 28906 1
+ 1 28596
+ 112 28908
+ 5 28598
+ 127 28910
= 28911 1
+ 112 28596
+ 1 28913
+ 127 28598
+ 5 28915
= 28916 8
+ 127 25
= 28918 28513
spec 5252 5 5253
spec 28919 458 28920
refl 28914
law 28922
subst 28917 28913 28852 28921 28923
spec 9070 28596 23374
subst 28912 28914 28853 28924 28925
+ 458 13
+ 112 28927
+ 605 9769
+ 127 28929
= 28930 128
= 28929 1
+ 1 568
+ 5 5187
= 28934 8
refl 28933
law 28936
subst 28935 568 28596 28691 28937
spec 11330 5 28877
subst 28932 28933 28908 28938 28939
refl 28928
law 28941
subst 28931 28927 28908 28940 28942
+ 28905 1
+ 127 1126
= 28944 28945
+ 568 1
= 28947 5249
all 28948
spec 23 112 3793
spec 28949 458 28950
spec 28946 13 28951
subst 28907 28928 28909 28943 28952
subst 28907 28909 28853 28926 28953
+ 28851 8
+ 28905 18
= 28956 28944
refl 28955
law 28958
subst 28957 8 13 23174 28959
+ 1 18
= 28846 28961
refl 28843
law 28963
subst 28962 1055 28851 28873 28964
subst 28850 28955 28904 28960 28965
subst 28850 28904 28853 28954 28966
subst 28850 28853 28854 28903 28967
subst 28849 113 17 28587 28968
subst 28847 568 127 28580 28969
mp 28844 28845 28970
intro 28971
mp 28842 3793 28972
intro 28973
gen 28974
mp 116 3793 28975
intro 28976
dne 28977
mp 28837 3793 28978
intro 28979
gen 28980
mp 131 3793 28981
intro 28982
dne 28983
intro 28984
intro 28985
gen 28986
gen 28987
gen 28988
gen 28989
mp 145 28832 28990
intro 28991
= 9068 17
spec 2814 8 3793
+ 458 18
= 28995 1
= 28995 13
= 1 20550
subst 28998 4458 112 3793 20671
subst 3837 112 4458 28999 3932
+ 1 9059
+ 20550 5
= 1 29002
= 29002 1
+ 20835 5
= 29005 1
+ 5 5239
spec 32 127 23232
+ 17 568
= 29009 25
spec 17579 1 17580
refl 9069
law 29012
subst 29010 128 5239 29011 29013
+ 20835 1
+ 17 2245
= 29015 29016
spec 9782 127 9783
spec 29017 1 29018
subst 29006 9069 29007 29014 29019
subst 29006 29007 29001 29008 29020
= 29002 13
spec 17579 5 17580
refl 15556
law 29024
subst 29022 4458 9059 29023 29025
subst 29004 9135 29001 29021 29026
subst 29003 15556 29001 29027 29025
+ 127 13
+ 458 9769
= 29030 1
+ 5 20550
= 29032 8
refl 28896
law 29034
subst 29033 4458 9059 29023 29035
spec 11331 1 11332
spec 5251 5 29037
subst 29031 28896 29001 29036 29038
= 28995 2245
refl 9068
law 29041
subst 29040 8 13 23174 29042
subst 28996 29029 29001 29039 29043
subst 28996 29001 15556 29028 29044
subst 28997 4458 112 29000 29045
subst 28996 113 17 28587 29046
mp 28993 28994 29047
intro 29048
mp 2816 3793 29049
intro 29050
gen 29051
mp 116 3793 29052
intro 29053
dne 29054
mp 6682 3793 29055
intro 29056
gen 29057
mp 116 3793 29058
intro 29059
dne 29060
intro 29061
intro 29062
gen 29063
gen 29064
gen 29065
mp 126 28992 29066
intro 29067
spec 106 0 3793
= 3946 1
subst 29070 5 1 3793 3950
mp 6934 29069 29071
intro 29072
intro 29073
gen 29074
gen 29075
mp 111 29068 29076
intro 29077
= 3835 193
spec 100 51 3793
= 1 6
subst 29081 193 325 25375 28331
subst 25363 325 193 29082 25361
mp 29079 29080 29083
intro 29084
gen 29085
mp 103 29078 29086
intro 29087
spec 95 1 3793
spec 3 1 3793
mp 3 29089 29090
intro 29091
gen 29092
mp 98 29088 29093
intro 29094
= 6926 1
spec 90 0 3793
mp 29096 29097 6940
intro 29098
gen 29099
mp 93 29095 29100
intro 29101
* 69 193
* 17 221
= 29103 29104
imp 84 29105
all 29106
* 5 12457
= 1022 29108
ind 84
* 69 0
= 29111 1
* 5 0
* 17 0
= 29114 70
= 1 29113
mul0 1
law 29117
refl 12457
law 29119
subst 29116 12457 0 29118 29120
refl 29113
law 29122
subst 29115 0 12457 29121 29123
= 1 29114
mul0 5
law 29126
subst 29125 29113 0 29127 29123
subst 10053 29113 29108 29124 29128
mul0 59
law 29130
subst 29112 0 29108 29129 29131
mp 29109 29110 29132
* 442 6
= 29134 1
+ 82 69
* 442 5
+ 29137 442
= 29138 1
+ 83 69
+ 26001 442
= 29141 1
+ 59 5
* 17 29143
+ 69 17
* 112 29145
= 29146 347
= 1 27931
mulS 5 1
law 29149
refl 221
law 29151
subst 29148 221 29143 29150 29152
refl 29144
law 29154
subst 29147 29143 221 29153 29155
= 1 29146
+ 69 1
* 112 29158
+ 26001 347
= 29159 29160
spec 8400 59 8401
spec 29161 5 29162
subst 29157 29144 29140 29163 29155
subst 29142 29144 29104 29156 29164
= 29138 25146
refl 29136
law 29167
subst 29166 82 83 3793 29168
subst 29139 29140 29104 29165 29169
mulS 69 1
law 29171
subst 29135 29136 29104 29170 29172
intro 29173
gen 29174
mp 29107 29133 29175
gen 29176
gen 29177
mp 87 29102 29178
intro 29179
* 2427 5
= 29181 1
* 1 18
* 5 2427
= 29184 1
+ 8341 64
+ 8359 3010
= 29187 1
+ 70 64
+ 148 3010
= 29190 8963
spec 66 1 3793
spec 65 5 29192
refl 29189
law 29194
subst 29191 64 59 29193 29195
= 29187 28009
spec 65 17 29192
refl 29186
law 29199
subst 29197 8341 70 29198 29200
subst 29188 29189 77 29196 29201
* 5 113
+ 8359 59
= 29203 29204
spec 73 17 8422
spec 29205 5 29206
subst 29185 29186 77 29202 29207
* 2427 1
* 1 2427
= 29209 29210
spec 66 18 3793
spec 29211 1 29212
subst 29182 29183 77 29208 29213
gen 29214
gen 29215
gen 29216
mp 81 29180 29217
intro 29218
* 17 28129
+ 69 220
= 29220 29221
imp 72 29222
all 29223
* 5 6926
+ 59 29113
= 29225 29226
ind 72
* 17 3944
= 29229 1
= 69 1
+ 59 0
+ 69 0
= 29233 29158
refl 29232
law 29235
subst 29234 0 29113 29128 29236
= 1 29233
add0 59
law 29239
subst 29238 29232 59 29240 29236
subst 29231 29232 29226 29237 29241
= 29229 70
refl 29225
law 29244
subst 29243 6926 1 6940 29245
subst 29230 59 29226 29242 29246
mp 29227 29228 29247
* 112 28144
= 29249 1
* 17 9
* 112 28142
= 29252 1
+ 68 17
* 112 18
+ 29255 112
= 29256 1
+ 71 17
+ 442 148
+ 29259 112
= 29260 1
+ 70 17
+ 69 29262
+ 148 112
+ 442 29264
+ 442 1
= 29265 29266
mulS 17 1
law 29268
subst 27851 220 29262 29269 27853
refl 29263
law 29271
subst 29267 29262 220 29270 29272
+ 29259 1
+ 442 8963
= 29274 29275
+ 6203 5
+ 29277 1
+ 6203 8
= 29278 29279
all 29280
spec 23 69 3793
spec 29281 70 29282
spec 29276 17 29283
subst 29261 29263 29221 29273 29284
= 29256 5258
refl 29254
law 29287
subst 29286 68 71 3793 29288
subst 29257 29258 29221 29285 29289
mulS 17 8
law 29291
subst 29253 29254 29221 29290 29292
= 29249 347
refl 29220
law 29295
subst 29294 28129 9 28147 29296
subst 29250 29251 29221 29293 29297
intro 29298
gen 29299
mp 29224 29248 29300
gen 29301
gen 29302
mp 75 29219 29303
intro 29304
= 221 26860
imp 65 29306
all 29307
= 12457 48
ind 65
= 29113 1
subst 29311 0 48 9971 29118
mp 29309 29310 29312
= 27931 1
= 29145 1
+ 64 5
= 1 20028
spec 62 1 3793
spec 61 5 29318
refl 26860
law 29320
subst 29317 26860 29316 29319 29321
= 29145 42
refl 29143
law 29324
subst 29323 59 64 3793 29325
subst 29315 29316 26860 29322 29326
subst 29314 29143 26860 29327 29150
intro 29328
gen 29329
mp 29308 29313 29330
gen 29331
mp 67 29305 29332
intro 29333
* 6 193
+ 221 193
= 29335 29336
imp 61 29337
all 29338
+ 12457 0
= 26983 29340
ind 61
= 26987 1
+ 29113 0
= 1 29344
add0 12457
law 29346
refl 29340
law 29348
subst 29345 29340 12457 29347 29349
subst 10053 12457 29340 29350 29121
subst 29343 0 29340 29351 26991
mp 29341 29342 29352
* 168 6
= 29354 1
+ 290 168
= 29356 1
+ 60 6
+ 69 5
+ 29359 168
= 29360 1
+ 60 5
s 29362
+ 29359 17
s 29364
= 29365 1
+ 29143 1
s 29367
+ 29145 5
s 29369
= 29370 1
+ 29143 193
+ 29145 6
= 29373 28355
refl 29372
law 29375
subst 29374 29143 221 29153 29376
= 1 29373
addS 29143 1
law 29379
subst 29378 29372 29368 29380 29376
subst 29371 29372 29336 29377 29381
= 29365 193
+ 29359 1
+ 29158 5
= 29384 29385
+ 538 1
+ 29266 5
= 29387 29388
all 29389
spec 29 59 3793
spec 29390 1 29391
spec 29386 5 29392
refl 29363
law 29394
subst 29383 29362 29367 29393 29395
subst 29366 29368 29336 29382 29396
addS 60 5
law 29398
subst 29361 29363 29336 29397 29399
= 29356 28359
subst 29401 58 60 3793 27104
subst 29357 29358 29336 29400 29402
mulS 6 1
law 29404
subst 29355 27102 29336 29403 29405
intro 29406
gen 29407
mp 29339 29353 29408
gen 29409
mp 63 29334 29410
intro 29411
* 51 193
= 29413 193
imp 56 29414
all 29415
* 51 0
= 29417 0
ind 56
mul0 51
law 29420
mp 29418 29419 29421
* 51 6
= 29423 1
+ 55 51
+ 256 51
= 29426 1
+ 55 0
s 29428
+ 256 0
s 29430
= 29431 1
s 55
= 257 193
refl 29433
law 29435
subst 29434 55 1 3793 29436
= 29431 193
add0 55
law 29439
refl 29429
law 29441
subst 29438 29428 55 29440 29442
subst 29432 29433 193 29437 29443
addS 55 0
law 29445
subst 29427 29429 193 29444 29446
mulS 51 1
law 29448
subst 29424 29425 193 29447 29449
intro 29450
gen 29451
mp 29416 29422 29452
mp 57 29412 29453
intro 29454
= 8411 1
+ 12457 1
+ 29113 5
= 29458 1
= 29458 13
refl 29457
law 29461
subst 29460 12457 0 29118 29462
subst 29459 2 1 29090 29463
mulS 1 0
law 29465
subst 29456 29457 1 29464 29466
gen 29467
mp 54 29455 29468
intro 29469
* 0 193
= 29471 0
imp 49 29472
all 29473
* 0 0
= 29475 0
ind 49
mul0 0
law 29478
mp 29476 29477 29479
* 0 6
= 29481 1
+ 48 0
+ 9937 0
= 29484 1
add0 48
law 29486
subst 29485 48 0 3793 29487
mulS 0 1
law 29489
subst 29482 29483 0 29488 29490
intro 29491
gen 29492
mp 29474 29480 29493
mp 50 29470 29494
intro 29495
= 113 25
imp 29497 13495
= 128 8
imp 29499 27864
all 29500
spec 40 17 3793
spec 29501 5 29502
spec 29498 1 29503
= 28409 1
spec 14 5 25360
subst 29505 13 8 29506 3793
subst 5692 42 8 29507 28445
mp 36 29504 29508
intro 29509
gen 29510
gen 29511
gen 29512
mp 47 29496 29513
intro 29514
+ 17 193
= 29516 28129
imp 29517 37
imp 38 29518
all 29519
= 3944 6926
imp 29521 104
ind 38
subst 29070 6926 1 6940 3793
subst 6255 3944 1 29524 28371
intro 29525
mp 29522 29523 29526
= 28404 9
inj 25 8
law 29529
+ 112 6
= 29531 1
subst 29532 28129 9 28147 3793
= 1 29531
addS 17 1
law 29535
refl 29516
law 29537
subst 29534 29516 28404 29536 29538
subst 28407 29516 9 29533 29539
mp 29528 29530 29540
mp 36 3793 29541
intro 29542
intro 29543
gen 29544
mp 29520 29527 29545
gen 29546
gen 29547
mp 41 29515 29548
intro 29549
+ 112 18
= 29551 1
+ 2427 5
= 29553 1
+ 9769 1
+ 4101 1
= 29556 23620
spec 9782 17 9783
spec 29557 1 29558
= 29553 13
refl 19
law 29561
subst 29560 18 9769 9839 29562
subst 29554 29555 31 29559 29563
= 1 29553
= 6806 23619
spec 15558 5 15559
spec 29566 1 29567
subst 29565 19 20 29568 29562
subst 29552 19 31 29564 29569
gen 29570
gen 29571
gen 29572
mp 35 29550 29573
intro 29574
+ 17 13
+ 135 17
= 1 29577
spec 15558 1 15559
spec 9781 5 29579
refl 26
law 29581
subst 29578 26 29576 29580 29582
= 29551 113
refl 20
law 29585
subst 29584 8 13 23174 29586
subst 29552 29576 26 29583 29587
subst 29554 20 26 29588 29568
gen 29589
gen 29590
gen 29591
mp 30 29575 29592
intro 29593
+ 18 193
+ 17 28129
= 29595 29596
imp 21 29597
all 29598
+ 8 0
+ 5 6926
= 29600 29601
ind 21
+ 18 0
= 29604 1
= 1 3944
refl 6926
law 29607
subst 29606 6926 1 6940 29608
subst 27773 1 6926 29609 13931
add0 8
law 29611
subst 29605 8 29601 29610 29612
mp 29602 29603 29613
+ 2427 6
= 29615 1
s 19
s 29553
= 29618 1
s 20
s 29551
= 29621 1
+ 17 9
+ 112 28142
= 29624 113
refl 29623
law 29626
subst 29625 9 28129 28150 29627
= 1 29624
addS 17 8
law 29630
subst 29629 29623 29620 29631 29627
subst 29622 29623 29596 29628 29632
= 29618 193
refl 29617
law 29635
subst 29634 19 20 3793 29636
subst 29619 29620 29596 29633 29637
addS 18 1
law 29639
subst 29616 29617 29596 29638 29640
intro 29641
gen 29642
mp 29599 29614 29643
gen 29644
gen 29645
mp 24 29594 29646
intro 29647
= 28129 25327
imp 14 29649
all 29650
= 6926 2
ind 14
= 1 19023
refl 2
law 29655
subst 29654 2 1 29090 29656
subst 6934 1 2 29657 6940
mp 29652 29653 29658
s 13
= 1 25330
spec 11 1 3793
spec 10 5 29662
subst 29661 25327 29660 29663 25377
= 28142 193
refl 9
law 29666
subst 29665 8 13 3793 29667
subst 28143 29660 25327 29664 29668
subst 28367 9 25327 29669 28147
intro 29670
gen 29671
mp 29651 29659 29672
gen 29673
mp 16 29648 29674
intro 29675
+ 6 193
s 28129
= 29677 29678
imp 10 29679
all 29680
+ 193 0
= 29682 25364
ind 10
+ 6 0
= 29685 1
subst 28309 1 6926 29609 28331
add0 193
law 29688
subst 29686 193 25364 29687 29689
mp 29683 29684 29690
+ 168 6
= 29692 1
s 7
s 25333
= 29695 1
s 9
s 28142
= 29698 193
refl 29697
law 29700
subst 29699 9 28129 28150 29701
= 29695 193
refl 29694
law 29704
subst 29703 7 9 3793 29705
subst 29696 29697 29678 29702 29706
addS 6 1
law 29708
subst 29693 29694 29678 29707 29709
intro 29710
gen 29711
mp 29681 29691 29712
gen 29713
mp 12 29676 29714
intro 29715
+ 0 193
= 29717 193
imp 3 29718
all 29719
+ 0 0
= 29721 0
ind 3
mp 29722 29723 13994
+ 0 6
= 29725 1
s 2
s 19023
= 29728 193
refl 29727
law 29730
subst 29729 2 1 3793 29731
addS 0 1
law 29733
subst 29726 29727 193 29732 29734
intro 29735
gen 29736
mp 29720 29724 29737
mp 4 29716 29738"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 5 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = ((n3 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n9) = ((n3 + (Nat.succ 0)) + n1))) → ((((∀ n10 : Nat, (((((n3 + (Nat.succ 0)) + n1) + n10) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = n9) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n9) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n5) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (n5 + (n1 + (Nat.succ 0)))) → False)) → False) → (((Nat.succ 0) + n9) = (n5 + (n1 + (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((n5 + (n1 + (Nat.succ 0))) + n10) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (n1 + (Nat.succ 0))) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, ((((n1 + (Nat.succ 0)) + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((n1 + (Nat.succ 0)) + n10) = n9) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n9) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n4) = n6))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n2 = 0))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n3 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = ((n3 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n9) = ((n3 + (Nat.succ 0)) + n1))) ∧ ((∃ n10 : Nat, ((((n3 + (Nat.succ 0)) + n1) + n10) = (Nat.succ 0))) → (n9 = 0))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = n1)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = n9)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = n9) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n9)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))))) ∧ (n4 = (n7 * n8)))))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n5) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n5 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n1 + (Nat.succ 0)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = (n5 + (n1 + (Nat.succ 0))))) → (((Nat.succ 0) + n9) = (n5 + (n1 + (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n5 + (n1 + (Nat.succ 0))) + n10) = (Nat.succ 0))) → (n9 = 0))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (n1 + (Nat.succ 0)))) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((n1 + (Nat.succ 0)) + n10) = n9)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((n1 + (Nat.succ 0)) + n10) = n9) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n9)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (n1 + (Nat.succ 0)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))))) ∧ (n6 = (n7 * n8)))))) → ((n2 * n4) = n6))))))))))))) :=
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
