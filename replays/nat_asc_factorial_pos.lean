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
v n8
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
v n6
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
v n5
+ 104 105
= 103 106
imp 107 9
all 108
imp 109 9
+ 105 1
+ 111 39
= 103 112
imp 110 113
+ 106 3
= 115 1
imp 116 9
all 117
imp 118 9
= 3 0
imp 119 120
imp 121 9
imp 114 122
imp 123 9
= 31 105
imp 125 9
all 126
imp 127 9
= 5 0
imp 128 129
+ 105 3
= 131 5
imp 132 9
all 133
imp 134 9
+ 25 32
= 136 39
v n9
= 24 138
imp 139 9
all 140
imp 141 9
imp 142 68
all 143
all 144
s 105
+ 146 3
v n7
s 148
* 149 5
s 150
= 147 151
imp 152 9
all 153
imp 154 9
* 3 151
+ 156 105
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
v n13
= 24 177
imp 178 9
all 179
imp 180 9
imp 181 68
all 182
all 183
v n11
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
s 32
+ 214 3
= 215 77
imp 216 9
all 217
imp 218 9
+ 82 32
= 13 220
imp 221 9
all 222
imp 223 9
imp 224 9
imp 219 225
imp 226 9
imp 227 9
imp 71 228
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
* 240 105
= 241 13
imp 242 9
imp 239 243
imp 244 9
imp 245 9
imp 213 246
imp 247 9
imp 248 9
imp 176 249
imp 250 9
imp 251 9
imp 137 252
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
imp 135 266
imp 267 9
imp 130 268
imp 269 9
imp 270 9
imp 124 271
imp 272 9
imp 273 9
all 274
imp 275 9
= 13 240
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
= 103 5
imp 290 9
all 291
imp 292 9
imp 289 293
all 294
all 295
all 296"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 785 1712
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
imp 987 469
all 1725
all 1726
= 374 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
imp 1756 469
imp 598 2043
all 2044
all 2045
all 2046
imp 1101 191
imp 1184 1618
imp 2049 89
imp 2050 89
imp 1147 2051
imp 2052 89
imp 2053 89
imp 1110 2054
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
imp 1108 2068
imp 2069 89
imp 2048 2070
imp 2071 89
= 127 59
imp 2073 89
imp 2072 2074
imp 2075 89
imp 2076 89
imp 1094 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
= 336 378
imp 2086 89
all 2087
imp 2088 89
+ 383 127
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
imp 2097 89
imp 372 2098
imp 2099 89
imp 2100 89
imp 252 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 1460 191
imp 1538 1618
imp 2111 89
imp 2112 89
imp 1503 2113
imp 2114 89
imp 2115 89
imp 1468 2116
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
imp 2127 89
all 2128
imp 2129 89
imp 1466 2130
imp 2131 89
imp 2110 2132
imp 2133 89
= 17 59
imp 2134 2135
imp 2109 2136
imp 2085 2137
all 2138
all 2139
all 2140
all 2141
all 2142
+ 376 1
= 2144 234
imp 2145 89
all 2146
imp 2147 89
imp 2148 191
+ 234 1
= 2150 375
imp 2151 89
all 2152
imp 2153 89
+ 298 112
= 2155 327
= 297 1159
imp 2157 89
all 2158
imp 2159 89
+ 1164 234
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 89
imp 1155 2169
imp 2170 89
imp 2171 89
imp 252 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
= 336 1478
imp 2181 89
all 2182
imp 2183 89
+ 1483 127
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 89
imp 1475 2193
imp 2194 89
imp 2195 89
imp 252 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 1618
imp 2205 89
imp 2206 89
imp 2180 2207
imp 2208 89
imp 2209 89
imp 2156 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2154 2224
imp 2225 89
imp 2149 2226
imp 2227 89
imp 2135 89
imp 2228 2229
imp 2230 89
imp 2231 89
imp 365 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 108
imp 1844 2241
all 2242
all 2243
all 2244
all 2245
imp 2134 2229
imp 2247 89
imp 2248 89
imp 2109 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 469
imp 598 2258
all 2259
all 2260
all 2261
imp 598 201
imp 117 191
imp 2264 89
imp 2263 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
all 2270
all 2271
= 456 233
imp 2273 89
all 2274
imp 2275 89
+ 112 17
= 456 2277
imp 2276 2278
+ 233 1
= 2280 51
imp 2281 89
all 2282
imp 2283 89
imp 2284 191
imp 2285 89
imp 2279 2286
imp 2287 89
imp 646 1461
= 1771 127
imp 1258 1823
imp 2291 89
imp 2292 89
imp 2290 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 121 2307
imp 2308 89
imp 2289 2309
imp 2310 89
imp 2311 89
imp 2288 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
all 2320
all 2321
= 18 112
imp 1770 2323
imp 132 1461
imp 2325 89
imp 2324 2326
imp 2327 89
imp 1770 595
imp 132 191
imp 2330 89
imp 2329 2331
imp 2332 89
imp 2333 104
imp 2328 2334
all 2335
all 2336
all 2337
all 2338
= 456 1686
imp 2340 89
all 2341
imp 2342 89
imp 2343 2273
+ 1686 1
= 2345 51
imp 2346 89
all 2347
imp 2348 89
imp 2349 191
imp 2350 89
imp 2344 2351
imp 2352 89
= 7 127
imp 2354 89
all 2355
imp 2356 89
= 17 0
imp 2357 2358
= 1467 127
* 59 375
= 2361 17
imp 2362 89
imp 403 2363
imp 2364 89
imp 2365 89
imp 1538 2366
imp 2367 89
imp 2368 89
imp 1258 2369
imp 2370 89
imp 2371 89
imp 2360 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 853 2386
imp 2387 89
imp 2359 2388
imp 2389 89
imp 2390 89
imp 2353 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2288 2311
imp 2396 2397
all 2398
all 2399
all 2400
all 2401
imp 2357 1461
imp 1258 1547
imp 2404 89
imp 2405 89
imp 2360 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 853 2420
imp 2421 89
imp 2403 2422
imp 2423 89
imp 2424 89
imp 2353 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 104
imp 2396 2431
all 2432
all 2433
all 2434
all 2435
+ 298 337
= 456 2437
imp 2438 89
all 2439
imp 2440 89
+ 337 375
= 456 2442
imp 2441 2443
+ 2437 1
= 2445 51
imp 2446 89
all 2447
imp 2448 89
imp 2449 191
imp 2450 89
imp 2444 2451
imp 2452 89
= 7 337
imp 2454 89
all 2455
imp 2456 89
imp 2457 1461
+ 337 1
= 2459 5
imp 2460 89
all 2461
imp 2462 89
+ 253 112
= 2464 127
= 336 1122
imp 2466 89
all 2467
imp 2468 89
+ 1127 127
= 17 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
imp 2477 89
imp 1118 2478
imp 2479 89
imp 2480 89
imp 252 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 1544
imp 2490 89
imp 2491 89
imp 1258 2492
imp 2493 89
imp 2494 89
imp 2465 2495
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
imp 2463 2509
imp 2510 89
imp 2458 2511
imp 2512 89
imp 2513 89
imp 2453 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 2074
imp 2520 89
imp 2521 89
imp 1094 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
+ 375 234
= 456 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 2340
+ 2531 1
= 2537 51
imp 2538 89
all 2539
imp 2540 89
imp 2541 191
imp 2542 89
imp 2536 2543
imp 2544 89
= 7 234
imp 2546 89
all 2547
imp 2548 89
imp 2549 1461
= 2150 5
imp 2551 89
all 2552
imp 2553 89
= 2155 127
imp 2204 1544
imp 2556 89
imp 2557 89
imp 1258 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2554 2575
imp 2576 89
imp 2550 2577
imp 2578 89
imp 2579 89
imp 2545 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 2135
imp 2109 2586
imp 2530 2587
all 2588
all 2589
all 2590
all 2591
all 2592
imp 2443 89
all 2594
imp 2595 89
imp 2596 2532
+ 2442 1
= 2598 51
imp 2599 89
all 2600
imp 2601 89
imp 2602 191
imp 2603 89
imp 2597 2604
imp 2605 89
= 7 375
imp 2607 89
all 2608
imp 2609 89
imp 2610 1461
= 1104 5
imp 2612 89
all 2613
imp 2614 89
= 1109 127
imp 1184 1544
imp 2617 89
imp 2618 89
imp 1258 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2615 2636
imp 2637 89
imp 2611 2638
imp 2639 89
imp 2640 89
imp 2606 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
= 112 59
imp 2647 89
imp 2646 2648
imp 2649 89
imp 2650 89
imp 365 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 374 234
imp 2660 89
all 2661
imp 2662 89
imp 2663 191
= 2150 112
imp 2665 89
all 2666
imp 2667 89
= 2155 375
imp 1070 2207
imp 2670 89
imp 2671 89
imp 2669 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2668 2686
imp 2687 89
imp 2664 2688
imp 2689 89
imp 2690 2648
imp 2691 89
imp 2692 89
imp 365 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2288 2701
imp 2659 2702
all 2703
all 2704
all 2705
all 2706
imp 201 2267
all 2708
all 2709
all 2710
s 1686
+ 2712 1
= 2713 127
imp 2714 89
all 2715
imp 2716 89
imp 2717 191
= 128 1686
imp 2719 89
all 2720
imp 2721 89
= 1467 2437
+ 1119 1156
= 169 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 292
all 2729
all 2730
+ 1035 253
s 2732
* 2733 5
s 2734
= 297 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 234
= 17 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 89
imp 2731 2749
imp 2750 89
imp 2751 89
imp 252 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 2113
imp 2761 89
imp 2762 89
imp 2723 2763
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
imp 2774 89
all 2775
imp 2776 89
imp 2722 2777
imp 2778 89
imp 2718 2779
imp 2780 89
imp 2781 2229
imp 2782 89
imp 2783 89
imp 2109 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
= 25 2277
imp 2793 89
all 2794
imp 2795 89
= 113 233
imp 2797 89
all 2798
imp 2799 89
s 2531
+ 2801 1
= 2802 234
imp 2803 89
all 2804
imp 2805 89
imp 2806 191
= 2150 2531
imp 2808 89
all 2809
imp 2810 89
+ 327 298
= 2155 2812
+ 1148 1119
= 169 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 292
all 2819
all 2820
+ 1156 1035
s 2822
* 2823 5
s 2824
= 297 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 234
= 17 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2838 89
imp 2821 2839
imp 2840 89
imp 2841 89
imp 252 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 2207
imp 2851 89
imp 2852 89
imp 2813 2853
imp 2854 89
imp 2855 89
all 2856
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
imp 2811 2867
imp 2868 89
imp 2807 2869
imp 2870 89
imp 2871 2229
imp 2872 89
imp 2873 89
imp 365 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 469
imp 2800 2883
= 25 1686
imp 2885 89
all 2886
imp 2887 89
s 2442
+ 2889 1
= 2890 127
imp 2891 89
all 2892
imp 2893 89
imp 2894 191
= 128 2442
imp 2896 89
all 2897
imp 2898 89
+ 253 327
= 1467 2900
+ 1111 1148
= 169 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 292
all 2907
all 2908
s 2724
* 2910 5
s 2911
= 297 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 234
= 17 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
imp 2925 89
imp 2909 2926
imp 2927 89
imp 2928 89
imp 252 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 2113
imp 2938 89
imp 2939 89
imp 2901 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2899 2954
imp 2955 89
imp 2895 2956
imp 2957 89
imp 2958 2229
imp 2959 89
imp 2960 89
imp 2109 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 469
imp 2888 2970
all 2971
hyp
spec 2261 18 2973
spec 2972 5 2974
spec 2884 1 2975
+ 5 17
= 2977 18
spec 2794 17 2973
= 1 2277
+ 1 112
= 113 2981
spec 15 17 2973
spec 2982 5 2983
refl 18
law 2985
subst 2980 18 2977 2984 2986
mp 2978 2979 2987
intro 2988
mp 2796 2976 2989
+ 112 51
+ 2991 17
= 456 2992
imp 2993 89
all 2994
imp 2995 89
+ 51 18
+ 17 51
+ 2998 5
= 2997 2999
imp 2996 3000
+ 2992 1
= 3002 51
imp 3003 89
all 3004
imp 3005 89
= 18 0
imp 3006 3007
imp 3008 89
imp 3001 3009
imp 3010 89
+ 375 51
+ 3012 234
= 456 3013
imp 3014 89
all 3015
imp 3016 89
+ 234 51
+ 3018 127
= 456 3019
imp 3017 3020
+ 3013 1
= 3022 51
imp 3023 89
all 3024
imp 3025 89
imp 3026 191
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 2580
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 2229
imp 3036 89
imp 3037 89
imp 2109 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
+ 337 51
+ 3047 375
= 456 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 3014
+ 3048 1
= 3054 51
imp 3055 89
all 3056
imp 3057 89
imp 3058 191
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 2641
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 2648
imp 3068 89
imp 3069 89
imp 365 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
+ 127 51
+ 3079 112
= 456 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 2993
+ 3080 1
= 3086 51
imp 3087 89
all 3088
imp 3089 89
imp 3090 191
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 2701
imp 3078 3095
+ 298 51
+ 3097 337
= 456 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 3049
+ 3098 1
= 3104 51
imp 3105 89
all 3106
imp 3107 89
imp 3108 191
imp 3109 89
imp 3103 3110
imp 3111 89
imp 3112 2514
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 2648
imp 3118 89
imp 3119 89
imp 1094 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3020 89
all 3129
imp 3130 89
imp 3131 3081
+ 3019 1
= 3133 51
imp 3134 89
all 3135
imp 3136 89
imp 3137 191
imp 3138 89
imp 3132 3139
imp 3140 89
= 374 375
imp 3142 89
all 3143
imp 3144 89
imp 3145 191
= 1104 112
imp 3147 89
all 3148
imp 3149 89
= 1109 375
imp 1070 2051
imp 3152 89
imp 3153 89
imp 3151 3154
imp 3155 89
imp 3156 89
all 3157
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
imp 3150 3168
imp 3169 89
imp 3146 3170
imp 3171 89
imp 3172 2648
imp 3173 89
imp 3174 89
imp 1094 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3141 3183
imp 3128 3184
all 3185
+ 327 51
+ 3187 375
= 456 3188
imp 3189 89
all 3190
imp 3191 89
+ 3097 234
= 456 3193
imp 3192 3194
+ 3188 1
= 3196 51
imp 3197 89
all 3198
imp 3199 89
imp 3200 191
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 2641
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 2648
imp 3210 89
imp 3211 89
imp 365 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
+ 3012 112
= 456 3221
imp 3222 89
all 3223
imp 3224 89
+ 3018 17
= 456 3226
imp 3225 3227
+ 3221 1
= 3229 51
imp 3230 89
all 3231
imp 3232 89
imp 3233 191
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 2701
imp 3220 3238
all 3239
all 3240
spec 2706 2998 2973
spec 3241 5 3242
spec 3186 1 3243
spec 3096 18 3244
mp 3046 3245 2973
imp 2993 3094
= 8 3080
= 25 3019
imp 3249 89
all 3250
imp 3251 89
imp 3252 3248
= 3133 17
imp 3254 89
all 3255
imp 3256 89
imp 3257 191
imp 3258 89
imp 3253 3259
imp 3260 89
imp 3248 3261
all 3262
spec 2710 2999 2973
spec 3263 51 3264
spec 3247 18 3265
+ 51 2277
= 3267 1
+ 51 2977
= 1 2992
= 2992 1
+ 51 17
+ 3272 5
+ 51 112
+ 3274 17
= 3275 1
= 3267 456
refl 2997
law 3278
subst 3277 18 2977 2984 3279
+ 3274 1
+ 51 113
= 3281 3282
+ 51 5
+ 3284 1
+ 51 8
= 3285 3286
all 3287
spec 23 51 2973
spec 3288 17 3289
spec 3283 5 3290
subst 3276 2997 3269 3280 3291
= 2992 42
spec 2982 51 2983
refl 2999
law 3295
subst 3293 2998 3272 3294 3296
subst 3271 3273 3269 3292 3297
subst 3270 2999 3269 3298 3296
subst 3268 3269 2999 3299 3280
mp 3000 3266 3300
mp 3011 3246 3301
mp 2792 2990 3302
intro 3303
gen 3304
gen 3305
gen 3306
intro 3307
imp 2333 89
all 3309
= 25 234
imp 3311 89
all 3312
imp 3313 89
imp 3314 584
= 2150 17
imp 3316 89
all 3317
imp 3318 89
imp 3319 191
imp 3320 89
imp 3315 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
spec 2271 17 2973
spec 3326 5 3327
imp 1466 1767
= 2150 127
imp 3330 89
all 3331
imp 3332 89
imp 3333 191
imp 3334 89
imp 3329 3335
imp 3336 89
= 25 18
= 13 42
= 5 17
imp 3339 3340
spec 46 1 2973
spec 45 5 3342
spec 3341 17 3343
= 135 1
subst 2980 18 112 2973 2986
mp 2329 2973 2973
intro 3347
intro 3348
mp 2332 2973 3349
intro 3350
dne 3351
spec 1768 5 2973
mp 2323 3353 2973
intro 3354
mp 1770 3352 3355
subst 3345 112 18 3346 3356
mp 3338 3344 3357
subst 3337 1 5 3358 2973
mp 2328 2973 3359
intro 3360
gen 3361
mp 3310 3328 3362
intro 3363
dne 3364
intro 3365
gen 3366
gen 3367
gen 3368
mp 2711 3308 3369
intro 3370
imp 403 89
all 3372
spec 1031 17 2973
= 336 375
imp 3375 89
all 3376
imp 3377 89
imp 3378 191
= 1104 127
imp 3380 89
all 3381
imp 3382 89
= 1109 337
imp 1796 2051
imp 3385 89
imp 3386 89
imp 3384 3387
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
imp 3383 3401
imp 3402 89
imp 3379 3403
imp 3404 89
imp 3405 2074
imp 3406 89
imp 3407 89
imp 1094 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 2646 89
all 3417
= 456 2155
imp 3419 89
all 3420
imp 3421 89
+ 337 17
= 456 3423
imp 3422 3424
+ 2155 1
= 3426 51
imp 3427 89
all 3428
imp 3429 89
imp 3430 191
imp 3431 89
imp 3425 3432
imp 3433 89
imp 3434 2312
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
spec 2321 127 2973
spec 3442 112 3443
= 297 337
imp 3445 89
all 3446
imp 3447 89
imp 3448 191
= 2459 234
imp 3450 89
all 3451
imp 3452 89
= 2464 298
imp 2489 1618
imp 3455 89
imp 3456 89
imp 1503 3457
imp 3458 89
imp 3459 89
imp 3454 3460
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
imp 3453 3474
imp 3475 89
imp 3449 3476
imp 3477 89
= 234 59
imp 3479 89
imp 3478 3480
imp 3481 89
imp 3482 89
imp 1820 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
= 127 70
imp 3492 89
imp 3405 3493
imp 3494 89
imp 3495 89
imp 326 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
spec 3489 5 2973
spec 3499 1 2973
mp 365 2973 2973
= 3272 1686
imp 2535 3505
imp 2541 2358
imp 3507 89
imp 3506 3508
imp 3509 89
imp 2457 2358
imp 2489 2366
imp 3512 89
imp 3513 89
imp 1258 3514
imp 3515 89
imp 3516 89
imp 2465 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 2463 3531
imp 3532 89
imp 3511 3533
imp 3534 89
imp 3535 89
imp 2453 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 2606 2640
imp 3541 3542
= 456 2812
imp 3544 89
all 3545
imp 3546 89
imp 3547 2438
+ 2812 1
= 3549 51
imp 3550 89
all 3551
imp 3552 89
imp 3553 191
imp 3554 89
imp 3548 3555
imp 3556 89
= 7 298
imp 3558 89
all 3559
imp 3560 89
imp 3561 2358
+ 298 1
= 3563 5
imp 3564 89
all 3565
imp 3566 89
+ 1035 112
= 3568 127
v n16
= 169 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 292
all 3575
all 3576
s 1148
* 3578 5
s 3579
= 336 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 127
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3593 89
imp 3577 3594
imp 3595 89
imp 3596 89
imp 252 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 2366
imp 3606 89
imp 3607 89
imp 1258 3608
imp 3609 89
imp 3610 89
imp 3569 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3567 3625
imp 3626 89
imp 3562 3627
imp 3628 89
imp 3629 89
imp 3557 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 2453 2513
imp 3635 3636
all 3637
+ 253 127
= 456 3639
imp 3640 89
all 3641
imp 3642 89
= 456 1109
imp 3643 3644
+ 3639 1
= 3646 51
imp 3647 89
all 3648
imp 3649 89
imp 3650 191
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 2391
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3644 89
all 3660
imp 3661 89
+ 298 17
= 456 3663
imp 3662 3664
+ 1109 1
= 3666 51
imp 3667 89
all 3668
imp 3669 89
imp 3670 191
imp 3671 89
imp 3665 3672
imp 3673 89
imp 3674 2311
imp 3659 3675
all 3676
all 3677
spec 2401 234 2973
spec 3678 127 3679
spec 3638 1 3680
spec 3543 17 3681
mp 2646 3682 2973
mp 3510 3683 2973
mp 2690 2973 3684
imp 3561 1461
imp 3605 1544
imp 3687 89
imp 3688 89
imp 1258 3689
imp 3690 89
imp 3691 89
imp 3569 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3567 3706
imp 3707 89
imp 3686 3708
imp 3709 89
imp 3710 89
imp 3557 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 3480
imp 3717 89
imp 3718 89
imp 1820 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
= 456 2900
imp 3728 89
all 3729
imp 3730 89
imp 3731 3544
+ 2900 1
= 3733 51
imp 3734 89
all 3735
imp 3736 89
imp 3737 191
imp 3738 89
imp 3732 3739
imp 3740 89
= 7 327
imp 3742 89
all 3743
imp 3744 89
imp 3745 1461
+ 327 1
= 3747 5
imp 3748 89
all 3749
imp 3750 89
+ 1156 112
= 3752 127
v n17
= 169 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 292
all 3759
all 3760
s 1111
* 3762 5
s 3763
= 336 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 127
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3761 3778
imp 3779 89
imp 3780 89
imp 252 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 1544
imp 3790 89
imp 3791 89
imp 1258 3792
imp 3793 89
imp 3794 89
imp 3753 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3751 3809
imp 3810 89
imp 3746 3811
imp 3812 89
imp 3813 89
imp 3741 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
= 375 59
imp 3820 89
imp 3819 3821
imp 3822 89
imp 3823 89
imp 1538 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 2519 3492
imp 326 3833
imp 3832 3834
= 456 2732
imp 3836 89
all 3837
imp 3838 89
imp 3839 3728
+ 2732 1
= 3841 51
imp 3842 89
all 3843
imp 3844 89
imp 3845 191
imp 3846 89
imp 3840 3847
imp 3848 89
= 7 253
imp 3850 89
all 3851
imp 3852 89
imp 3853 1461
+ 253 1
= 3855 5
imp 3856 89
all 3857
imp 3858 89
+ 1119 112
= 3860 127
v n18
= 169 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 292
all 3867
all 3868
s 3570
* 3870 5
s 3871
= 336 3872
imp 3873 89
all 3874
imp 3875 89
* 1 3872
+ 3877 127
= 17 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3876 3883
imp 3884 89
imp 3885 89
imp 3869 3886
imp 3887 89
imp 3888 89
imp 252 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 1544
imp 3898 89
imp 3899 89
imp 1258 3900
imp 3901 89
imp 3902 89
imp 3861 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3859 3917
imp 3918 89
imp 3854 3919
imp 3920 89
imp 3921 89
imp 3849 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
= 337 59
imp 3928 89
imp 3927 3929
imp 3930 89
imp 3931 89
imp 2204 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3716 3479
imp 1820 3941
imp 3940 3942
all 3943
= 456 2822
imp 3945 89
all 3946
imp 3947 89
imp 3948 3836
+ 2822 1
= 3950 51
imp 3951 89
all 3952
imp 3953 89
imp 3954 191
imp 3955 89
imp 3949 3956
imp 3957 89
= 7 1035
imp 3959 89
all 3960
imp 3961 89
imp 3962 1461
+ 1035 1
= 3964 5
imp 3965 89
all 3966
imp 3967 89
+ 1148 112
= 3969 127
v n19
= 169 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 292
all 3976
all 3977
s 3754
* 3979 5
s 3980
= 336 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 127
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
imp 3994 89
imp 3978 3995
imp 3996 89
imp 3997 89
imp 252 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 1544
imp 4007 89
imp 4008 89
imp 1258 4009
imp 4010 89
imp 4011 89
imp 3970 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 3968 4026
imp 4027 89
imp 3963 4028
imp 4029 89
imp 4030 89
imp 3958 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 2074
imp 4037 89
imp 4038 89
imp 1184 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 3819 2135
imp 1538 4048
imp 4047 4049
all 4050
all 4051
+ 1119 337
= 456 4053
imp 4054 89
all 4055
imp 4056 89
+ 1156 375
= 456 4058
imp 4057 4059
+ 4053 1
= 4061 51
imp 4062 89
all 4063
imp 4064 89
imp 4065 191
imp 4066 89
imp 4060 4067
imp 4068 89
imp 4069 2514
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 2074
imp 4075 89
imp 4076 89
imp 1094 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
+ 1035 234
= 456 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 3640
+ 4086 1
= 4092 51
imp 4093 89
all 4094
imp 4095 89
imp 4096 191
imp 4097 89
imp 4091 4098
imp 4099 89
imp 4100 2580
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 2135
imp 2109 4106
imp 4085 4107
all 4108
all 4109
all 4110
spec 2592 234 2973
spec 4111 127 4112
spec 4052 112 4113
spec 3944 5 4114
spec 3835 1 4115
mp 3727 4116 2973
mp 365 4117 2973
mp 2646 4118 2973
mp 2647 3685 4119
intro 4120
mp 2692 3504 4121
intro 4122
mp 2695 3503 4123
intro 4124
mp 3501 3502 4125
intro 4126
mp 3491 2973 4127
intro 4128
gen 4129
mp 3418 3444 4130
intro 4131
dne 4132
mp 3416 2973 4133
intro 4134
gen 4135
mp 3373 3374 4136
intro 4137
dne 4138
intro 4139
intro 4140
gen 4141
gen 4142
gen 4143
gen 4144
mp 2707 3371 4145
intro 4146
= 112 69
= 127 572
= 234 1
* 127 112
= 64 4151
= 1 17
= 2144 301
imp 4154 89
all 4155
imp 4156 89
+ 306 375
= 17 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4157 4163
imp 4164 89
imp 4165 89
imp 295 4166
imp 4167 89
imp 4168 89
imp 252 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
= 374 1045
imp 4178 89
all 4179
imp 4180 89
+ 1050 112
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 89
imp 1042 4190
imp 4191 89
imp 4192 89
imp 252 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
= 17 1
imp 4201 4202
imp 1070 4203
= 374 1513
imp 4205 89
all 4206
imp 4207 89
+ 1518 112
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 4216 89
imp 1510 4217
imp 4218 89
imp 4219 89
imp 252 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 104
imp 1538 4229
all 4230
spec 1441 234 2973
spec 4231 5 4232
spec 4204 112 4233
mp 1094 4234 2973
mp 4177 4235 2973
refl 5
law 4237
subst 4153 5 112 4236 4238
* 127 1
= 4240 4151
= 1 5
= 112 0
imp 2457 4243
* 59 337
= 4245 17
imp 4246 89
imp 403 4247
imp 4248 89
imp 4249 89
imp 2489 4250
imp 4251 89
imp 4252 89
imp 1258 4253
imp 4254 89
imp 4255 89
imp 2465 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 2463 4270
imp 4271 89
imp 4244 4272
imp 4273 89
imp 4274 89
imp 2453 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 3716 104
imp 3635 4281
imp 3745 2358
imp 3789 2366
imp 4284 89
imp 4285 89
imp 1258 4286
imp 4287 89
imp 4288 89
imp 3753 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 3751 4303
imp 4304 89
imp 4283 4305
imp 4306 89
imp 4307 89
imp 3741 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 3819 104
imp 4313 4314
all 4315
+ 1035 127
= 456 4317
imp 4318 89
all 4319
imp 4320 89
= 456 2464
imp 4321 4322
+ 4317 1
= 4324 51
imp 4325 89
all 4326
imp 4327 89
imp 4328 191
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4332 2391
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4332 2425
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 104
imp 4337 4343
all 4344
all 4345
spec 2435 375 2973
spec 4346 234 4347
spec 4316 1 4348
spec 4282 17 4349
mp 2519 4350 2973
mp 4280 4351 2973
refl 1
law 4353
subst 4242 1 17 4352 4354
refl 572
law 4356
subst 4241 17 1 4355 4357
subst 4152 112 5 4239 4358
subst 4150 59 572 4359 2973
intro 4360
mp 2073 2973 2973
intro 4362
intro 4363
mp 2520 2973 4364
intro 4365
dne 4366
mp 2073 4361 4367
intro 4368
mp 2519 2973 2973
intro 4370
intro 4371
mp 2520 2973 4372
intro 4373
dne 4374
mp 2519 4369 4375
intro 4376
mp 2521 2973 2973
intro 4378
intro 4379
mp 2523 2973 4380
intro 4381
dne 4382
mp 2521 4377 4383
intro 4384
mp 1094 2973 2973
intro 4386
intro 4387
mp 2523 2973 4388
intro 4389
dne 4390
mp 1094 4385 4391
intro 4392
mp 2524 4393 2973
mp 4149 2973 4394
intro 4395
gen 4396
mp 2526 2973 4397
intro 4398
dne 4399
mp 4148 2973 4400
intro 4401
gen 4402
mp 2529 2973 4403
intro 4404
dne 4405
intro 4406
intro 4407
intro 4408
gen 4409
gen 4410
gen 4411
gen 4412
gen 4413
mp 2593 4147 4414
intro 4415
imp 734 4243
= 2155 234
imp 2204 4250
imp 4419 89
imp 4420 89
imp 326 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 3319 4438
imp 4439 89
imp 4417 4440
imp 4441 89
imp 734 191
imp 326 2207
imp 4444 89
imp 4445 89
imp 4418 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 3319 4460
imp 4461 89
imp 4443 4462
imp 4463 89
= 112 1
imp 4464 4465
imp 4442 4466
imp 3145 1461
imp 1070 2619
imp 4469 89
imp 4470 89
imp 3151 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 3150 4485
imp 4486 89
imp 4468 4487
imp 4488 89
imp 3172 104
imp 4489 4490
all 4491
spec 1874 1 2973
spec 1873 112 4493
spec 4492 17 4494
spec 4467 5 4495
mp 2390 4496 2973
imp 2549 2358
imp 2204 2366
imp 4499 89
imp 4500 89
imp 1258 4501
imp 4502 89
imp 4503 89
imp 2555 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 2554 4518
imp 4519 89
imp 4498 4520
imp 4521 89
imp 4522 89
imp 2545 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 2610 4243
imp 1184 4250
imp 4530 89
imp 4531 89
imp 1258 4532
imp 4533 89
imp 4534 89
imp 2616 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 2615 4549
imp 4550 89
imp 4529 4551
imp 4552 89
imp 4553 89
imp 2606 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 2545 4522
imp 4559 4560
all 3543
+ 327 127
= 456 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 3419
+ 4563 1
= 4569 51
imp 4570 89
all 4571
imp 4572 89
imp 4573 191
imp 4574 89
imp 4568 4575
imp 4576 89
imp 4577 2391
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 3434 2311
imp 4582 4583
all 4584
all 4585
spec 2401 127 2973
spec 4586 112 4587
spec 4562 5 4588
spec 4561 1 4589
mp 4528 4590 2973
mp 2353 4591 2973
mp 2424 4497 4592
intro 4593
mp 2390 2973 2973
intro 4595
intro 4596
mp 2392 2973 4597
intro 4598
dne 4599
mp 2390 4594 4600
intro 4601
mp 2353 2973 2973
intro 4603
intro 4604
mp 2392 2973 4605
intro 4606
dne 4607
mp 2353 4602 4608
intro 4609
mp 2393 4610 2973
mp 37 2973 4611
intro 4612
gen 4613
mp 2395 2973 4614
intro 4615
dne 4616
intro 4617
intro 4618
gen 4619
gen 4620
gen 4621
gen 4622
mp 2436 4416 4623
intro 4624
= 169 127
imp 4626 89
all 4627
imp 4628 89
imp 4629 2358
= 128 17
imp 4631 89
all 4632
imp 4633 89
= 1467 234
imp 326 2369
imp 4636 89
imp 4637 89
imp 4635 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4634 4652
imp 4653 89
imp 4630 4654
imp 4655 89
imp 2549 4243
imp 1258 4421
imp 4658 89
imp 4659 89
imp 2555 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 2554 4674
imp 4675 89
imp 4657 4676
imp 4677 89
= 3284 233
imp 2343 4679
imp 2349 1461
imp 4681 89
imp 4680 4682
imp 4683 89
= 3284 1686
imp 2535 4685
imp 2541 1461
imp 4687 89
imp 4686 4688
imp 4689 89
imp 2545 104
imp 4690 4691
= 3284 2531
imp 2596 4693
imp 2602 1461
imp 4695 89
imp 4694 4696
imp 4697 89
imp 2606 104
imp 4698 4699
all 4700
= 113 2437
imp 4702 89
all 4703
imp 4704 89
= 18 2442
imp 4705 4706
= 2445 112
imp 4708 89
all 4709
imp 4710 89
imp 4711 1461
imp 4712 89
imp 4707 4713
imp 4714 89
= 25 2442
imp 4705 4716
imp 4711 191
imp 4718 89
imp 4717 4719
imp 4720 89
imp 4721 104
imp 4715 4722
all 4723
all 4724
spec 2338 233 2973
spec 4725 51 4726
spec 4701 1 4727
spec 4692 5 4728
mp 2353 4729 2973
mp 4684 4730 2973
subst 4678 1 5 4731 2973
intro 4732
mp 2390 4733 4600
intro 4734
mp 2353 4735 4608
intro 4736
mp 2393 4737 2973
mp 4656 2973 4738
intro 4739
gen 4740
mp 2395 2973 4741
intro 4742
dne 4743
intro 4744
intro 4745
gen 4746
gen 4747
gen 4748
gen 4749
mp 2402 4625 4750
intro 4751
imp 132 89
= 18 25
= 2981 13
= 112 5
imp 4755 4756
all 4757
spec 46 5 2973
spec 4758 1 4759
spec 44 17 4760
= 2277 1
= 1 135
imp 2554 89
= 8 234
imp 4765 89
all 4766
imp 4767 89
imp 4764 4768
spec 206 112 2973
spec 4769 17 4770
mp 4753 4771 2973
mp 1770 3352 4772
refl 25
law 4774
subst 4763 25 112 4773 4775
mp 2324 2973 2973
intro 4777
intro 4778
mp 2327 2973 4779
intro 4780
dne 4781
mp 1770 4782 4772
subst 4762 112 25 4776 4783
mp 4754 4761 4784
mp 104 2973 4785
intro 4786
mp 2330 2973 2973
intro 4788
intro 4789
mp 2332 2973 4790
intro 4791
dne 4792
mp 132 4793 2973
subst 4242 1 0 4794 4354
mp 2325 2973 2973
intro 4796
intro 4797
mp 2327 2973 4798
intro 4799
dne 4800
mp 132 4801 2973
subst 4202 0 1 4795 4802
mp 104 2973 4803
intro 4804
mp 4753 4787 4805
intro 4806
dne 4807
intro 4808
intro 4809
gen 4810
gen 4811
gen 4812
gen 4813
mp 2339 4752 4814
intro 4815
imp 2278 89
all 4817
imp 4818 89
= 456 18
imp 4819 4820
+ 2277 1
= 4822 51
imp 4823 89
all 4824
imp 4825 89
imp 4826 191
imp 4827 89
imp 4821 4828
imp 4829 89
imp 4830 89
all 4831
= 25 233
imp 4833 89
all 4834
imp 4835 89
= 8 2277
imp 4836 4837
= 2280 17
imp 4839 89
all 4840
imp 4841 89
imp 4842 191
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
spec 2271 8 2973
spec 4849 51 4850
imp 2430 89
all 4852
imp 4853 89
imp 955 191
= 1771 234
imp 326 1848
imp 4857 89
imp 4858 89
imp 4856 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 117 4873
imp 4874 89
imp 4855 4875
imp 4876 89
imp 4877 89
all 4878
spec 2041 1 2973
spec 2040 5 4880
imp 2585 89
all 4882
imp 4883 89
spec 4882 1 2973
= 3284 2277
imp 2276 4886
imp 2284 1461
imp 4888 89
imp 4887 4889
imp 4890 89
imp 4891 4878
imp 4892 89
spec 2428 5 2973
mp 4891 2973 2973
mp 4877 4895 2973
intro 4896
mp 4893 4894 4897
intro 4898
mp 2430 4885 4899
intro 4900
mp 4884 2973 4901
intro 4902
gen 4903
mp 4879 4881 4904
intro 4905
dne 4906
mp 4854 2973 4907
intro 4908
gen 4909
mp 4832 4851 4910
intro 4911
dne 4912
gen 4913
gen 4914
mp 2322 4816 4915
intro 4916
imp 512 504
spec 206 5 2973
spec 4918 1 4919
mp 200 4920 2973
imp 3310 89
spec 3309 1 2973
intro 2973
mp 2263 2973 4924
mp 117 2973 2973
intro 4926
dne 4927
intro 4928
mp 2264 4925 4929
intro 4930
mp 2267 4923 4931
intro 4932
mp 4922 2973 4933
intro 4934
gen 4935
mp 203 4921 4936
intro 4937
dne 4938
mp 2270 2973 4939
intro 4940
+ 1 0
= 4942 5
imp 204 4943
imp 108 231
imp 4945 89
imp 4944 4946
imp 4947 89
spec 2268 0 2973
+ 5 0
= 4950 1
spec 214 1 2973
spec 213 5 4952
mp 204 4953 2973
mp 108 4954 2973
add0 1
law 4956
subst 4951 1 5 4955 4957
intro 4958
mp 4944 2973 4959
refl 0
law 4961
intro 4962
mp 4945 4960 4963
intro 4964
mp 4948 4949 4965
intro 4966
mp 2270 2973 4967
intro 4968
mp 200 4941 4969
intro 4970
dne 4971
gen 4972
gen 4973
mp 2272 4917 4974
intro 4975
imp 1869 89
all 4977
= 297 17
imp 4979 89
all 4980
imp 4981 89
imp 4982 191
= 1033 298
imp 1503 1735
imp 4985 89
imp 4986 89
imp 4984 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 3314 5001
imp 5002 89
imp 4983 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
spec 2041 17 2973
spec 5008 5 5009
imp 108 469
imp 465 5011
all 5012
spec 125 51 2973
spec 5013 1 5014
spec 5012 5 5015
imp 2134 469
imp 1466 5017
= 25 375
imp 5019 89
all 5020
imp 5021 89
= 2144 17
imp 5023 89
all 5024
imp 5025 89
imp 5026 191
= 1033 327
imp 2180 1735
imp 5029 89
imp 5030 89
imp 5028 5031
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
imp 5042 89
all 5043
imp 5044 89
imp 5022 5045
imp 5046 89
imp 5027 5047
imp 5048 89
imp 5049 469
imp 5022 5050
all 5051
spec 2046 112 2973
spec 5052 17 5053
spec 5018 1 5054
mp 1770 5055 2973
mp 1869 5056 2973
mp 469 5016 5057
imp 2228 2648
imp 5059 89
imp 5060 89
imp 365 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 2072 2229
imp 5070 89
imp 5071 89
imp 1094 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 108
imp 1568 5081
imp 2148 1461
imp 2180 2558
imp 5084 89
imp 5085 89
imp 2156 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 2154 5100
imp 5101 89
imp 5083 5102
imp 5103 89
+ 299 1
= 5105 337
imp 5106 89
all 5107
imp 5108 89
imp 5109 191
= 2459 298
imp 5111 89
all 5112
imp 5113 89
= 2464 1035
= 297 3580
imp 5116 89
all 5117
imp 5118 89
+ 3585 234
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
imp 5127 89
imp 3577 5128
imp 5129 89
imp 5130 89
imp 252 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 3457
imp 5140 89
imp 5141 89
imp 5115 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5114 5156
imp 5157 89
imp 5110 5158
imp 5159 89
imp 5160 2229
imp 5161 89
imp 5162 89
imp 1820 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 108
imp 5104 5172
all 5173
= 1097 112
imp 5175 89
all 5176
imp 5177 89
imp 5178 1461
= 113 337
imp 5180 89
all 5181
imp 5182 89
= 1771 253
imp 1147 1823
imp 5185 89
imp 5186 89
imp 5184 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5183 5201
imp 5202 89
imp 5179 5203
imp 5204 89
+ 1043 1
= 5206 234
imp 5207 89
all 5208
imp 5209 89
imp 5210 191
= 2150 327
imp 5212 89
all 5213
imp 5214 89
= 2155 1156
= 297 3764
imp 5217 89
all 5218
imp 5219 89
+ 3769 234
= 17 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5220 5226
imp 5227 89
imp 5228 89
imp 3761 5229
imp 5230 89
imp 5231 89
imp 252 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 2207
imp 5241 89
imp 5242 89
imp 5216 5243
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
imp 5215 5257
imp 5258 89
imp 5211 5259
imp 5260 89
imp 5261 2229
imp 5262 89
imp 5263 89
imp 365 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 108
imp 5205 5273
all 5274
all 5275
spec 2245 112 2973
spec 5276 17 5277
spec 5174 1 5278
spec 5082 5 5279
mp 1869 5280 2973
mp 5069 5281 2973
mp 204 5058 5282
mp 465 2973 5283
intro 5284
gen 5285
mp 4978 5010 5286
intro 5287
dne 5288
intro 5289
intro 5290
gen 5291
gen 5292
gen 5293
mp 2262 4976 5294
intro 5295
* 51 112
+ 5297 1
= 5298 17
imp 5299 89
all 5300
imp 5301 89
= 113 5297
imp 5303 89
all 5304
imp 5305 89
* 51 127
= 128 5307
imp 5308 89
all 5309
imp 5310 89
+ 5307 1
= 5312 5
imp 5313 89
all 5314
imp 5315 89
imp 5316 853
imp 5311 5317
imp 108 2554
imp 3319 5319
all 5320
* 51 17
spec 125 17 2973
spec 5321 5322 5323
spec 5318 5 5324
= 17 5322
imp 4465 853
spec 110 17 2973
spec 5327 5322 5328
= 1 5297
spec 56 17 2973
refl 5322
law 5332
subst 5330 5322 17 5331 5333
mp 5326 5329 5334
mp 5306 5325 5335
* 5 112
+ 5337 1
= 5338 17
imp 5339 89
all 5340
imp 5341 89
= 5298 5337
imp 5343 89
all 5344
imp 5345 89
* 17 127
= 5312 5347
imp 5348 89
all 5349
imp 5350 89
+ 5347 1
= 5352 5
imp 5353 89
all 5354
imp 5355 89
imp 5356 5316
imp 5351 5357
* 51 234
+ 5359 1
= 5360 17
imp 5361 89
all 5362
imp 5363 89
= 5360 5
imp 5365 89
all 5366
imp 5367 89
imp 108 5368
imp 5364 5369
all 5370
* 1 17
spec 125 5322 2973
spec 5371 5372 5373
spec 5358 5 5374
= 113 112
imp 5376 89
all 5377
imp 5378 89
= 5312 69
imp 5380 89
all 5381
imp 5382 89
imp 853 5383
imp 465 5384
+ 5322 1
= 5386 148
imp 5387 89
all 5388
imp 5389 89
imp 108 5390
imp 716 5391
all 5392
all 5393
spec 157 51 2973
spec 5394 1 5395
spec 5393 17 5396
spec 5385 17 5397
= 374 340
imp 5399 89
all 5400
imp 5401 89
+ 345 112
= 17 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 5410 89
imp 334 5411
imp 5412 89
imp 5413 89
imp 252 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 469
spec 1726 112 2973
spec 5423 1 5424
mp 403 5425 2973
mp 469 5398 5426
spec 92 17 2973
mp 5379 5427 5428
mp 5346 5375 5429
= 5372 5
= 5337 1
imp 5432 5356
spec 110 5372 2973
spec 5433 5 5434
imp 1460 2358
imp 1503 2369
imp 5437 89
imp 5438 89
imp 1468 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 1466 5453
imp 5454 89
imp 5436 5455
imp 5456 89
imp 2072 2648
imp 5458 89
imp 5459 89
imp 1094 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5160 2074
imp 5469 89
imp 5470 89
imp 1820 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 2228 2135
imp 365 5480
imp 5479 5481
= 5206 298
imp 5483 89
all 5484
imp 5485 89
imp 5486 191
= 3563 327
imp 5488 89
all 5489
imp 5490 89
= 3568 1156
imp 3605 1618
imp 5493 89
imp 5494 89
imp 5240 5495
imp 5496 89
imp 5497 89
imp 5492 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5491 5512
imp 5513 89
imp 5487 5514
imp 5515 89
imp 5516 3480
imp 5517 89
imp 5518 89
imp 1538 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 2072 2647
imp 1094 5528
imp 5527 5529
all 5530
+ 1511 1
= 5532 327
imp 5533 89
all 5534
imp 5535 89
imp 5536 191
= 3747 253
imp 5538 89
all 5539
imp 5540 89
= 3752 1119
= 297 3872
imp 5543 89
all 5544
imp 5545 89
+ 3877 234
= 17 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5546 5552
imp 5553 89
imp 5554 89
imp 3869 5555
imp 5556 89
imp 5557 89
imp 252 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 3789 1618
imp 5567 89
imp 5568 89
imp 5566 5569
imp 5570 89
imp 5571 89
imp 5542 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5541 5586
imp 5587 89
imp 5537 5588
imp 5589 89
imp 5590 2074
imp 5591 89
imp 5592 89
imp 2204 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5160 2135
imp 1820 5602
imp 5601 5603
all 5604
all 5605
+ 1476 1
= 5607 375
imp 5608 89
all 5609
imp 5610 89
imp 5611 191
= 1104 1035
imp 5613 89
all 5614
imp 5615 89
= 1109 1148
= 297 3981
imp 5618 89
all 5619
imp 5620 89
+ 3986 234
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
imp 5629 89
imp 3978 5630
imp 5631 89
imp 5632 89
imp 252 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 2051
imp 5642 89
imp 5643 89
imp 5617 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5616 5658
imp 5659 89
imp 5612 5660
imp 5661 89
imp 5662 2074
imp 5663 89
imp 5664 89
imp 1094 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
= 5206 127
imp 5674 89
all 5675
imp 5676 89
imp 5677 191
= 128 327
imp 5679 89
all 5680
imp 5681 89
= 1467 1156
imp 5240 2113
imp 5684 89
imp 5685 89
imp 5683 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5682 5700
imp 5701 89
imp 5678 5702
imp 5703 89
imp 5704 2135
imp 2109 5705
imp 5673 5706
all 5707
all 5708
all 5709
spec 2142 127 2973
spec 5710 112 5711
spec 5606 5 5712
spec 5531 1 5713
spec 5482 17 5714
mp 5468 5715 2973
mp 403 5716 2973
mp 5457 5717 2973
subst 4153 5 5372 5718 4238
mp 5431 5435 5719
mp 5342 5430 5720
mp 5302 5336 5721
mp 117 2973 5722
intro 5723
gen 5724
mp 3373 3374 5725
intro 5726
dne 5727
intro 5728
intro 5729
gen 5730
gen 5731
gen 5732
gen 5733
mp 2246 5296 5734
intro 5735
imp 1101 2358
imp 1184 2366
imp 5738 89
imp 5739 89
imp 1147 5740
imp 5741 89
imp 5742 89
imp 1110 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 1108 5757
imp 5758 89
imp 5737 5759
imp 5760 89
imp 5109 1461
imp 5139 2492
imp 5763 89
imp 5764 89
imp 5115 5765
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
imp 5114 5779
imp 5780 89
imp 5762 5781
imp 5782 89
imp 5160 104
imp 5783 5784
imp 5486 1461
imp 5240 3689
imp 5787 89
imp 5788 89
imp 5492 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5491 5803
imp 5804 89
imp 5786 5805
imp 5806 89
imp 5516 104
imp 5807 5808
all 5809
= 5532 112
imp 5811 89
all 5812
imp 5813 89
imp 5814 1461
= 113 253
imp 5816 89
all 5817
imp 5818 89
= 1771 1119
imp 5566 1823
imp 5821 89
imp 5822 89
imp 5820 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5819 5837
imp 5838 89
imp 5815 5839
imp 5840 89
imp 5814 191
imp 5566 1848
imp 5843 89
imp 5844 89
imp 5820 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5819 5859
imp 5860 89
imp 5842 5861
imp 5862 89
imp 5863 104
imp 5841 5864
all 5865
all 5866
spec 1874 375 2973
spec 5867 234 5868
spec 5810 1 5869
spec 5785 17 5870
mp 2072 5871 2973
mp 5761 5872 2973
subst 4242 1 17 5873 4354
subst 4241 17 1 5874 4357
subst 4152 112 5 4239 5875
subst 4150 59 572 5876 2973
intro 5877
mp 2075 2973 4364
intro 5879
dne 5880
mp 2073 5878 5881
intro 5882
mp 2072 2973 2973
intro 5884
intro 5885
mp 2075 2973 5886
intro 5887
dne 5888
mp 2072 5883 5889
intro 5890
mp 2076 2973 2973
intro 5892
intro 5893
mp 2078 2973 5894
intro 5895
dne 5896
mp 2076 5891 5897
intro 5898
mp 2078 2973 4388
intro 5900
dne 5901
mp 1094 5899 5902
intro 5903
mp 2079 5904 2973
mp 4149 2973 5905
intro 5906
gen 5907
mp 2081 2973 5908
intro 5909
dne 5910
mp 4148 2973 5911
intro 5912
gen 5913
mp 2084 2973 5914
intro 5915
dne 5916
intro 5917
intro 5918
intro 5919
gen 5920
gen 5921
gen 5922
gen 5923
gen 5924
mp 2143 5736 5925
intro 5926
imp 5422 89
all 5928
spec 1031 112 2973
= 456 234
imp 5931 89
all 5932
imp 5933 89
= 0 127
imp 5935 89
= 2 234
imp 5937 89
all 5938
imp 5939 89
= 0 1
imp 5941 89
imp 5942 469
imp 97 5943
spec 210 0 2973
spec 5944 127 5945
spec 97 127 2973
mp 5940 5946 5947
= 0 17
imp 469 5942
spec 189 0 2973
spec 5950 17 5951
imp 4228 469
spec 1726 375 2973
spec 5953 17 5954
mp 1070 5955 2973
mp 716 5952 5956
= 1 112
refl 17
law 5959
subst 5958 17 0 2973 5960
mp 5949 5957 5961
intro 5962
= 82 0
= 1 234
refl 127
law 5966
subst 5965 127 0 2973 5967
* 69 0
= 5969 1
* 64 0
mul0 64
law 5972
* 1 0
= 5969 5974
= 70 5372
spec 66 5 2973
spec 5976 1 5977
refl 404
law 5979
subst 5975 59 64 5978 5980
subst 5970 5971 0 5973 5981
subst 5964 0 127 5968 5982
* 69 234
= 1 5984
= 234 0
imp 5109 5986
* 59 327
= 5988 17
imp 5989 89
imp 403 5990
imp 5991 89
imp 5992 89
imp 2489 5993
imp 5994 89
imp 5995 89
imp 5139 5996
imp 5997 89
imp 5998 89
imp 5115 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 5114 6013
imp 6014 89
imp 5987 6015
imp 6016 89
+ 375 127
= 6018 337
= 2144 1513
imp 6020 89
all 6021
imp 6022 89
+ 1518 375
= 17 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 6031 89
imp 1510 6032
imp 6033 89
imp 6034 89
imp 252 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
* 70 234
= 6044 112
imp 5422 6045
imp 1070 6046
imp 6043 6047
imp 6019 6048
imp 6017 6049
= 375 0
imp 5486 6051
* 59 253
= 6053 17
imp 6054 89
imp 403 6055
imp 6056 89
imp 6057 89
imp 3605 6058
imp 6059 89
imp 6060 89
imp 5240 6061
imp 6062 89
imp 6063 89
imp 5492 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 5491 6078
imp 6079 89
imp 6052 6080
imp 6081 89
+ 337 234
= 6083 298
= 1097 1478
imp 6085 89
all 6086
imp 6087 89
+ 1483 337
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 89
imp 1475 6097
imp 6098 89
imp 6099 89
imp 252 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
= 374 301
imp 6109 89
all 6110
imp 6111 89
+ 306 112
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 295 6121
imp 6122 89
imp 6123 89
imp 252 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
= 2361 127
imp 6132 6133
imp 1538 6134
imp 6108 6135
imp 6084 6136
imp 6082 6137
all 6138
= 337 0
imp 5536 6140
* 59 1035
= 6142 17
imp 6143 89
imp 403 6144
imp 6145 89
imp 6146 89
imp 3789 6147
imp 6148 89
imp 6149 89
imp 5566 6150
imp 6151 89
imp 6152 89
imp 5542 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 5541 6167
imp 6168 89
imp 6141 6169
imp 6170 89
+ 298 375
= 6172 327
imp 4201 4246
imp 2204 6174
imp 2180 6175
imp 6173 6176
imp 6171 6177
all 6178
all 6179
= 5607 253
imp 6181 89
all 6182
imp 6183 89
= 298 0
imp 6184 6185
= 3855 1035
imp 6187 89
all 6188
imp 6189 89
= 3860 1148
* 59 1156
= 6192 17
imp 6193 89
imp 403 6194
imp 6195 89
imp 6196 89
imp 3897 6197
imp 6198 89
imp 6199 89
imp 5641 6200
imp 6201 89
imp 6202 89
imp 6191 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6190 6217
imp 6218 89
imp 6186 6219
imp 6220 89
imp 403 1186
imp 1184 6222
imp 1147 6223
imp 1110 6224
imp 6221 6225
all 6226
all 6227
all 6228
+ 1157 1
= 6230 1035
imp 6231 89
all 6232
imp 6233 89
imp 6234 1102
= 3964 1156
imp 6236 89
all 6237
imp 6238 89
= 3969 1111
v n20
= 169 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 292
all 6246
all 6247
s 3862
* 6249 5
s 6250
= 297 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 234
= 17 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
imp 6264 89
imp 6248 6265
imp 6266 89
imp 6267 89
imp 252 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 4006 1190
imp 6277 89
imp 6278 89
imp 6276 6279
imp 6280 89
imp 6281 89
imp 6240 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6239 6296
imp 6297 89
imp 6235 6298
imp 6299 89
imp 2489 1443
imp 5139 6301
imp 5115 6302
imp 6300 6303
all 6304
all 6305
all 6306
all 6307
+ 1120 1
= 6309 375
imp 6310 89
all 6311
imp 6312 89
imp 6313 1102
= 1104 1119
imp 6315 89
all 6316
imp 6317 89
= 1109 3570
v n21
= 169 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 292
all 6325
all 6326
s 3971
* 6328 5
s 6329
= 297 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 234
= 17 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
imp 6343 89
imp 6327 6344
imp 6345 89
imp 6346 89
imp 252 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 1193
imp 6356 89
imp 6357 89
imp 6319 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6318 6372
imp 6373 89
imp 6314 6374
imp 6375 89
= 1033 1156
imp 5240 1444
imp 6377 6378
imp 6376 6379
all 6380
all 6381
all 6382
all 6383
all 6384
spec 1453 375 2973
spec 6385 234 6386
spec 6308 127 6387
spec 6229 112 6388
spec 6180 17 6389
spec 6139 5 6390
spec 6050 1 6391
mp 1214 6392 2973
mp 1034 6393 2973
mp 1070 6394 2973
mp 1094 6395 2973
mp 403 6396 2973
refl 1095
law 6398
subst 5985 1095 17 6397 6399
subst 4465 1095 0 5983 6400
mp 2358 5963 6401
intro 6402
subst 191 0 127 2973 4962
mp 1102 6403 6404
intro 6405
mp 5936 5948 6406
mp 5934 2973 6407
intro 6408
gen 6409
mp 3373 3374 6410
intro 6411
dne 6412
mp 583 2973 6413
intro 6414
gen 6415
mp 5929 5930 6416
intro 6417
dne 6418
mp 716 2973 6419
intro 6420
gen 6421
mp 5929 5930 6422
intro 6423
dne 6424
mp 465 2973 6425
intro 6426
gen 6427
mp 597 2973 6428
intro 6429
dne 6430
intro 6431
intro 6432
gen 6433
gen 6434
gen 6435
mp 2047 5927 6436
intro 6437
s 373
+ 6439 1
= 6440 17
imp 6441 89
all 6442
imp 6443 89
imp 6444 191
= 25 373
imp 6446 89
all 6447
imp 6448 89
= 1033 376
= 297 1923
imp 6451 89
all 6452
imp 6453 89
+ 1928 234
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
imp 6462 89
imp 1920 6463
imp 6464 89
imp 6465 89
imp 252 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 1735
imp 6475 89
imp 6476 89
imp 6450 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6449 6491
imp 6492 89
imp 6445 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
all 6498
imp 2041 6499
all 6500
imp 465 191
= 25 0
imp 6503 89
all 6504
imp 6505 89
= 1033 0
= 297 239
imp 6508 89
all 6509
imp 6510 89
+ 244 234
= 17 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6511 6517
imp 6518 89
imp 6519 89
imp 443 6520
imp 6521 89
imp 6522 89
imp 252 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 1735
imp 6532 89
imp 6533 89
imp 6507 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6506 6548
imp 6549 89
imp 6502 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
all 6555
ind 2041
imp 469 231
imp 216 89
all 6559
imp 6560 89
= 233 0
imp 6531 412
imp 6563 89
imp 6564 89
imp 6562 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6561 6579
imp 6580 89
imp 6558 6581
imp 6582 89
spec 6553 0 2973
imp 469 6583
spec 435 0 2973
spec 6585 1 6586
spec 5944 1 5945
spec 97 1 2973
mp 97 6588 6589
subst 191 0 1 2973 4962
mp 191 2973 6591
intro 6592
mp 5942 6590 6593
mp 469 6587 6594
mp 6583 6584 6595
intro 6596
mp 6555 2973 6597
intro 6598
imp 469 1231
imp 6531 1880
imp 6601 89
imp 6602 89
imp 6562 6603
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
imp 6614 89
all 6615
imp 6616 89
imp 6561 6617
imp 6618 89
imp 6600 6619
imp 6620 89
spec 6553 51 2973
subst 4242 1 0 2973 4354
spec 1312 0 2973
subst 6621 0 1 6623 6624
mp 6621 6622 6625
intro 6626
mp 6555 2973 6627
intro 6628
mp 192 6599 6629
intro 6630
dne 6631
gen 6632
mp 6556 6557 6633
spec 198 1 2973
mp 192 6635 2973
= 1973 112
imp 6637 89
all 6638
imp 6639 89
imp 6640 191
= 113 335
imp 6642 89
all 6643
imp 6644 89
= 1771 338
imp 2007 1848
imp 6647 89
imp 6648 89
imp 6646 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6645 6663
imp 6664 89
imp 6641 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
= 336 17
imp 6671 89
all 6672
imp 6673 89
imp 6674 191
= 25 127
imp 6676 89
all 6677
imp 6678 89
= 1033 337
imp 1796 1735
imp 6681 89
imp 6682 89
imp 6680 6683
imp 6684 89
imp 6685 89
all 6686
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
imp 6679 6697
imp 6698 89
imp 6675 6699
imp 6700 89
imp 6701 89
all 6702
spec 5008 1 2973
= 1644 127
imp 6705 89
all 6706
imp 6707 89
imp 6708 191
= 128 296
imp 6710 89
all 6711
imp 6712 89
= 1467 299
imp 1685 2113
imp 6715 89
imp 6716 89
imp 6714 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6713 6731
imp 6732 89
imp 6709 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
= 297 373
imp 6739 89
all 6740
imp 6741 89
imp 6742 191
= 1912 298
imp 1503 1951
imp 6745 89
imp 6746 89
imp 6744 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 2663 6761
imp 6762 89
imp 6743 6763
imp 6764 89
imp 6765 89
all 6766
imp 5049 89
all 6768
imp 6769 89
spec 6770 6 2973
s 376
+ 6772 1
= 6773 234
imp 6774 89
all 6775
imp 6776 89
imp 6777 191
= 2150 376
imp 6779 89
all 6780
imp 6781 89
= 2155 1043
= 169 3578
imp 6784 89
all 6785
imp 6786 89
imp 6787 292
all 6788
all 6789
s 1157
* 6791 5
s 6792
= 297 6793
imp 6794 89
all 6795
imp 6796 89
* 1 6793
+ 6798 234
= 17 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6797 6804
imp 6805 89
imp 6806 89
imp 6790 6807
imp 6808 89
imp 6809 89
imp 252 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 2207
imp 6819 89
imp 6820 89
imp 6783 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6782 6835
imp 6836 89
imp 6778 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6708 216
imp 1538 1692
imp 6844 89
imp 6845 89
imp 1685 6846
imp 6847 89
imp 6848 89
imp 6714 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6713 6863
imp 6864 89
imp 6843 6865
imp 6866 89
spec 6840 8 2973
= 6773 5
imp 6869 89
all 6870
imp 6871 89
imp 6872 3007
= 8 376
imp 6874 89
all 6875
imp 6876 89
= 233 1043
* 59 2531
= 6879 17
imp 6880 89
imp 403 6881
imp 6882 89
imp 6883 89
imp 365 6884
imp 6885 89
imp 6886 89
imp 6818 6887
imp 6888 89
imp 6889 89
imp 6878 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6877 6904
imp 6905 89
imp 6873 6906
imp 6907 89
= 1 127
refl 112
law 6910
subst 6909 112 168 2973 6911
= 297 112
imp 6913 89
all 6914
imp 6915 89
imp 6916 1461
= 113 234
imp 6918 89
all 6919
imp 6920 89
= 1771 298
imp 1503 1823
imp 6923 89
imp 6924 89
imp 6922 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6921 6939
imp 6940 89
imp 6917 6941
imp 6942 89
= 2144 127
imp 6944 89
all 6945
imp 6946 89
imp 6947 2358
= 128 375
imp 6949 89
all 6950
imp 6951 89
= 1467 327
imp 2180 2369
imp 6954 89
imp 6955 89
imp 6953 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6952 6970
imp 6971 89
imp 6948 6972
imp 6973 89
= 2144 335
imp 6975 89
all 6976
imp 6977 89
imp 6978 191
= 1578 327
imp 2180 1621
imp 6981 89
imp 6982 89
imp 6980 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 3378 6997
imp 6998 89
imp 6979 6999
imp 7000 89
= 6773 335
imp 7002 89
all 7003
imp 7004 89
imp 7005 6503
= 336 376
imp 7007 89
all 7008
imp 7009 89
= 1578 1043
* 59 6018
= 7012 17
imp 7013 89
imp 403 7014
imp 7015 89
imp 7016 89
imp 1614 7017
imp 7018 89
imp 7019 89
imp 6818 7020
imp 7021 89
imp 7022 89
imp 7011 7023
imp 7024 89
imp 7025 89
all 7026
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
imp 7010 7037
imp 7038 89
imp 7006 7039
imp 7040 89
imp 7001 7041
imp 6974 7042
= 1097 234
imp 7044 89
all 7045
imp 7046 89
imp 7047 1461
= 2150 337
imp 7049 89
all 7050
imp 7051 89
= 2155 253
imp 1147 2558
imp 7054 89
imp 7055 89
imp 7053 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7052 7070
imp 7071 89
imp 7048 7072
imp 7073 89
= 1097 296
imp 7075 89
all 7076
imp 7077 89
imp 7078 191
+ 299 112
= 7080 253
= 336 1660
imp 7082 89
all 7083
imp 7084 89
+ 1665 127
= 17 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7085 7091
imp 7092 89
imp 7093 89
imp 1657 7094
imp 7095 89
imp 7096 89
imp 252 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 1618
imp 7106 89
imp 7107 89
imp 1147 7108
imp 7109 89
imp 7110 89
imp 7081 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 3448 7125
imp 7126 89
imp 7079 7127
imp 7128 89
s 338
+ 7130 1
= 7131 296
imp 7132 89
all 7133
imp 7134 89
imp 7135 216
= 297 338
imp 7137 89
all 7138
imp 7139 89
= 7080 1511
= 169 3762
imp 7142 89
all 7143
imp 7144 89
imp 7145 292
all 7146
all 7147
s 1120
* 7149 5
s 7150
= 297 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 234
= 17 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
imp 7164 89
imp 7148 7165
imp 7166 89
imp 7167 89
imp 252 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7105 1692
imp 7177 89
imp 7178 89
imp 7176 7179
imp 7180 89
imp 7181 89
imp 7141 7182
imp 7183 89
imp 7184 89
all 7185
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
imp 7140 7196
imp 7197 89
imp 7136 7198
imp 7199 89
imp 7129 7200
imp 7074 7201
all 7202
= 5105 112
imp 7204 89
all 7205
imp 7206 89
imp 7207 1461
= 113 298
imp 7209 89
all 7210
imp 7211 89
= 1771 1035
imp 5139 1823
imp 7214 89
imp 7215 89
imp 7213 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7212 7230
imp 7231 89
imp 7208 7232
imp 7233 89
= 5105 373
imp 7235 89
all 7236
imp 7237 89
imp 7238 191
= 374 298
imp 7240 89
all 7241
imp 7242 89
= 1912 1035
imp 5139 1951
imp 7245 89
imp 7246 89
imp 7244 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7243 7261
imp 7262 89
imp 7239 7263
imp 7264 89
s 299
+ 7266 1
= 7267 373
imp 7268 89
all 7269
imp 7270 89
imp 7271 216
= 374 299
imp 7273 89
all 7274
imp 7275 89
= 1912 1476
= 169 3870
imp 7278 89
all 7279
imp 7280 89
imp 7281 292
all 7282
all 7283
s 3578
* 7285 5
s 7286
= 297 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 234
= 17 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
imp 7300 89
imp 7284 7301
imp 7302 89
imp 7303 89
imp 252 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 2010
imp 7313 89
imp 7314 89
imp 7277 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7276 7329
imp 7330 89
imp 7272 7331
imp 7332 89
imp 7265 7333
imp 7234 7334
all 7335
all 7336
spec 2036 127 2973
spec 7337 17 7338
spec 7203 5 7339
spec 7043 1 7340
mp 6943 7341 2973
mp 6765 7342 2973
subst 6908 168 112 6912 7343
mp 6867 6868 7344
intro 7345
mp 6842 2973 7346
intro 7347
gen 7348
mp 6767 6771 7349
intro 7350
dne 7351
mp 6738 2973 7352
intro 7353
gen 7354
mp 6703 6704 7355
intro 7356
dne 7357
mp 6670 2973 7358
intro 7359
gen 7360
mp 196 6636 7361
intro 7362
dne 7363
mp 6498 2973 7364
intro 7365
+ 276 1
= 7367 5
imp 7368 89
all 7369
imp 7370 89
imp 7371 1231
= 8 168
imp 7373 89
all 7374
imp 7375 89
= 233 296
= 169 1511
imp 7378 89
all 7379
imp 7380 89
imp 7381 292
all 7382
all 7383
* 7266 5
s 7385
= 297 7386
imp 7387 89
all 7388
imp 7389 89
* 1 7386
+ 7391 234
= 17 7392
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 7390 7397
imp 7398 89
imp 7399 89
imp 7384 7400
imp 7401 89
imp 7402 89
imp 252 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 1880
imp 7412 89
imp 7413 89
imp 7377 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7376 7428
imp 7429 89
imp 7372 7430
imp 7431 89
spec 6496 51 2973
= 6440 5
imp 7434 89
all 7435
imp 7436 89
imp 7437 1231
= 8 373
imp 7439 89
all 7440
imp 7441 89
= 233 376
imp 6474 1880
imp 7444 89
imp 7445 89
imp 7443 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7442 7460
imp 7461 89
imp 7438 7462
imp 7463 89
spec 1312 6 2973
subst 7464 0 1 6623 7465
mp 7432 7433 7466
intro 7467
mp 6498 2973 7468
intro 7469
mp 192 7366 7470
intro 7471
dne 7472
gen 7473
intro 7474
gen 7475
mp 6501 6634 7476
mp 2042 6438 7477
intro 7478
imp 1765 89
= 112 17
imp 7481 89
= 17 112
imp 7483 89
imp 4465 89
= 336 5
imp 7486 89
all 7487
imp 7488 89
imp 7485 7489
imp 853 7490
spec 210 17 2973
spec 7491 112 7492
= 297 5
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7498 4768
spec 1316 112 2973
spec 7499 17 7500
mp 7480 7501 2973
mp 1770 7493 7502
subst 5958 17 112 2973 5960
mp 7481 2973 7504
intro 7505
mp 7484 7503 7506
imp 1648 3007
imp 1614 6884
imp 7509 89
imp 7510 89
imp 1685 7511
imp 7512 89
imp 7513 89
imp 1650 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 785 7528
imp 7529 89
imp 7508 7530
imp 7531 89
imp 1572 1461
imp 1614 1544
imp 7534 89
imp 7535 89
imp 1503 7536
imp 7537 89
imp 7538 89
imp 1579 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 1577 7553
imp 7554 89
imp 7533 7555
imp 7556 89
+ 335 5
= 7558 234
imp 2148 4243
imp 2180 4421
imp 7561 89
imp 7562 89
imp 2156 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 2154 7577
imp 7578 89
imp 7560 7579
imp 7580 89
= 2144 296
imp 7582 89
all 7583
imp 7584 89
imp 7585 191
= 297 375
imp 7587 89
all 7588
imp 7589 89
= 7080 327
imp 2180 7108
imp 7592 89
imp 7593 89
imp 7591 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7590 7608
imp 7609 89
imp 7586 7610
imp 7611 89
= 6773 296
imp 7613 89
all 7614
imp 7615 89
= 113 0
imp 7616 7617
= 297 376
imp 7619 89
all 7620
imp 7621 89
= 7080 1043
+ 337 127
* 59 7624
= 7625 17
imp 7626 89
imp 403 7627
imp 7628 89
imp 7629 89
imp 7105 7630
imp 7631 89
imp 7632 89
imp 6818 7633
imp 7634 89
imp 7635 89
imp 7623 7636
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
imp 7647 89
all 7648
imp 7649 89
imp 7622 7650
imp 7651 89
imp 7618 7652
imp 7653 89
imp 7612 7654
imp 7581 7655
imp 7559 7656
+ 296 17
= 7658 375
imp 1101 1461
imp 1147 2619
imp 7661 89
imp 7662 89
imp 1110 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 1108 7677
imp 7678 89
imp 7660 7679
imp 7680 89
= 1097 376
imp 7682 89
all 7683
imp 7684 89
imp 7685 191
= 2144 337
imp 7687 89
all 7688
imp 7689 89
+ 1043 112
= 7691 253
= 336 6793
imp 7693 89
all 7694
imp 7695 89
+ 6798 127
= 17 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7696 7702
imp 7703 89
imp 7704 89
imp 6790 7705
imp 7706 89
imp 7707 89
imp 252 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 1618
imp 7717 89
imp 7718 89
imp 1147 7719
imp 7720 89
imp 7721 89
imp 7692 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7690 7736
imp 7737 89
imp 7686 7738
imp 7739 89
= 7131 376
imp 7741 89
all 7742
imp 7743 89
imp 7744 216
= 2144 338
imp 7746 89
all 7747
imp 7748 89
= 7691 1511
imp 7716 1692
imp 7751 89
imp 7752 89
imp 7176 7753
imp 7754 89
imp 7755 89
imp 7750 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7749 7770
imp 7771 89
imp 7745 7772
imp 7773 89
imp 7740 7774
imp 7681 7775
imp 7659 7776
all 7777
+ 376 17
= 7779 337
= 5105 338
imp 7781 89
all 7782
imp 7783 89
imp 7784 191
= 1097 298
imp 7786 89
all 7787
imp 7788 89
+ 1511 112
= 7790 1035
= 336 7151
imp 7792 89
all 7793
imp 7794 89
+ 7156 127
= 17 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
imp 7803 89
imp 7148 7804
imp 7805 89
imp 7806 89
imp 252 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 1618
imp 7816 89
imp 7817 89
imp 5139 7818
imp 7819 89
imp 7820 89
imp 7791 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7789 7835
imp 7836 89
imp 7785 7837
imp 7838 89
= 7267 338
imp 7840 89
all 7841
imp 7842 89
imp 7843 216
= 1097 299
imp 7845 89
all 7846
imp 7847 89
= 7790 1476
imp 7815 1692
imp 7850 89
imp 7851 89
imp 7312 7852
imp 7853 89
imp 7854 89
imp 7849 7855
imp 7856 89
imp 7857 89
all 7858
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
imp 7848 7869
imp 7870 89
imp 7844 7871
imp 7872 89
imp 7839 7873
imp 5783 7874
imp 7780 7875
all 7876
all 7877
= 1455 298
imp 5677 1461
imp 5240 1547
imp 7881 89
imp 7882 89
imp 5683 7883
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
imp 5682 7897
imp 7898 89
imp 7880 7899
imp 7900 89
= 5206 335
imp 7902 89
all 7903
imp 7904 89
imp 7905 191
= 336 327
imp 7907 89
all 7908
imp 7909 89
= 1578 1156
imp 5240 1621
imp 7912 89
imp 7913 89
imp 7911 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7910 7928
imp 7929 89
imp 7906 7930
imp 7931 89
+ 1921 1
= 7933 335
imp 7934 89
all 7935
imp 7936 89
imp 7937 216
= 336 1043
imp 7939 89
all 7940
imp 7941 89
= 1578 1157
= 169 3979
imp 7944 89
all 7945
imp 7946 89
imp 7947 292
all 7948
all 7949
s 3762
* 7951 5
s 7952
= 297 7953
imp 7954 89
all 7955
imp 7956 89
* 1 7953
+ 7958 234
= 17 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
imp 7966 89
imp 7950 7967
imp 7968 89
imp 7969 89
imp 252 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 1695
imp 7979 89
imp 7980 89
imp 7943 7981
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
imp 7992 89
all 7993
imp 7994 89
imp 7942 7995
imp 7996 89
imp 7938 7997
imp 7998 89
imp 7932 7999
imp 7901 8000
imp 7879 8001
all 8002
all 8003
all 8004
spec 1723 127 2973
spec 8005 112 8006
spec 7878 1 8007
spec 7778 17 8008
spec 7657 5 8009
mp 1908 8010 2973
mp 5457 8011 2973
mp 7557 8012 2973
mp 7532 2973 8013
intro 8014
gen 8015
mp 1910 7507 8016
intro 8017
dne 8018
mp 2031 2973 8019
intro 8020
imp 1648 191
imp 1685 1621
imp 8023 89
imp 8024 89
imp 1650 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 785 8039
imp 8040 89
imp 8022 8041
imp 8042 89
= 1 18
= 13 51
= 374 112
imp 8046 89
all 8047
imp 8048 89
imp 8049 1231
= 1771 375
imp 1820 1288
imp 8052 89
imp 8053 89
imp 1070 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 5379 8071
imp 8072 89
imp 8050 8073
imp 8074 89
imp 8049 1461
imp 1070 1823
imp 8077 89
imp 8078 89
imp 8051 8079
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
imp 8090 89
all 8091
imp 8092 89
imp 5379 8093
imp 8094 89
imp 8076 8095
imp 8096 89
= 336 127
imp 8098 89
all 8099
imp 8100 89
imp 8101 2358
= 128 127
imp 8103 89
all 8104
imp 8105 89
= 1467 337
imp 1796 2369
imp 8108 89
imp 8109 89
imp 8107 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8106 8124
imp 8125 89
imp 8102 8126
imp 8127 89
imp 8101 191
imp 1796 2113
imp 8130 89
imp 8131 89
imp 8107 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8106 8146
imp 8147 89
imp 8129 8148
imp 8149 89
imp 8150 4202
imp 8128 8151
= 297 234
imp 8153 89
all 8154
imp 8155 89
imp 8156 1461
= 2150 234
imp 8158 89
all 8159
imp 8160 89
= 2155 298
imp 1503 2558
imp 8163 89
imp 8164 89
imp 8162 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8161 8179
imp 8180 89
imp 8157 8181
imp 8182 89
imp 8156 191
imp 1503 2207
imp 8185 89
imp 8186 89
imp 8162 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8161 8201
imp 8202 89
imp 8184 8203
imp 8204 89
imp 8205 104
imp 8183 8206
all 8207
= 2144 112
imp 8209 89
all 8210
imp 8211 89
imp 8212 1461
= 113 375
imp 8214 89
all 8215
imp 8216 89
= 1771 327
imp 2180 1823
imp 8219 89
imp 8220 89
imp 8218 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8217 8235
imp 8236 89
imp 8213 8237
imp 8238 89
imp 8212 191
imp 2180 1848
imp 8241 89
imp 8242 89
imp 8218 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8217 8257
imp 8258 89
imp 8240 8259
imp 8260 89
imp 8261 104
imp 8239 8262
all 8263
all 8264
spec 1874 17 2973
spec 8265 17 8266
spec 8208 5 8267
spec 8152 51 8268
subst 2390 112 17 2973 2973
mp 8097 8269 8270
spec 1901 17 2973
mp 8075 8271 8272
subst 4153 5 51 8273 4238
= 456 51
imp 1642 191
imp 1572 8276
imp 5049 191
imp 5026 8278
all 8279
spec 1760 112 2973
spec 8280 168 8281
spec 8277 1 8282
= 7 335
imp 8284 89
all 8285
imp 8286 89
subst 6909 112 17 2973 6911
spec 92 168 2973
subst 8287 17 112 8288 8289
mp 1906 8283 8290
mp 1972 8291 2973
subst 4242 1 0 8292 4354
add0 51
law 8294
subst 8275 0 1 8293 8295
subst 8045 51 5 8274 8296
refl 8
law 8298
subst 8044 8 51 8297 8299
imp 8287 1231
= 1578 127
imp 1614 1288
imp 8303 89
imp 8304 89
imp 1258 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 7489 8322
imp 8323 89
imp 8301 8324
imp 8325 89
= 373 193
refl 168
law 8328
subst 8327 17 112 8288 8329
spec 1901 168 2973
subst 8326 168 373 8330 8331
subst 8043 51 8 8300 8332
mp 2031 2973 8333
intro 8334
mp 7482 8021 8335
intro 8336
dne 8337
mp 2031 2973 8338
intro 8339
= 13 0
imp 2134 191
imp 1460 8342
spec 8280 17 8281
spec 8343 5 8344
mp 1765 8345 2973
mp 1844 8346 2973
subst 4153 5 0 8347 4238
= 2 0
= 113 373
imp 8350 89
all 8351
imp 8352 89
imp 853 7497
imp 1460 8354
= 2144 5
imp 8356 89
all 8357
imp 8358 89
imp 108 8359
imp 5026 8360
all 8361
spec 125 373 2973
spec 8362 17 8363
spec 8355 168 8364
mp 1765 8365 2973
spec 102 17 2973
mp 8353 8366 8367
mp 1906 8283 8368
mp 1972 8369 2973
subst 4242 1 0 8370 4354
add0 0
law 8372
subst 8349 0 1 8371 8373
subst 8341 0 5 8348 8374
subst 8044 8 0 8375 8299
= 1644 5
imp 8377 89
all 8378
imp 8379 89
imp 8380 231
= 8 296
imp 8382 89
all 8383
imp 8384 89
= 233 299
imp 1685 412
imp 8387 89
imp 8388 89
imp 8386 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8385 8403
imp 8404 89
imp 8381 8405
imp 8406 89
imp 8380 8407
spec 435 373 2973
spec 8408 168 8409
= 1644 6
imp 8411 89
all 8412
imp 8413 89
imp 7497 8414
spec 175 373 2973
spec 8415 17 8416
mp 1765 8417 2973
mp 1977 8410 8418
subst 8043 0 8 8376 8419
mp 2031 2973 8420
intro 8421
mp 7480 8340 8422
intro 8423
dne 8424
intro 8425
intro 8426
gen 8427
gen 8428
gen 8429
gen 8430
mp 2037 7479 8431
intro 8432
spec 1031 1 2973
= 169 17
imp 8435 89
all 8436
imp 8437 89
imp 8438 1231
= 25 17
imp 8440 89
all 8441
imp 8442 89
= 1033 234
imp 1094 1288
imp 8445 89
imp 8446 89
imp 326 8447
imp 8448 89
imp 8449 89
imp 8444 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8443 8464
imp 8465 89
imp 8439 8466
imp 8467 89
* 52 51
= 8469 1
= 4950 5
+ 17 0
= 8472 17
= 1283 5
imp 8474 8075
imp 1341 8475
imp 1437 8476
imp 1437 8477
imp 8473 8478
+ 112 0
= 8480 112
= 297 378
imp 8482 89
all 8483
imp 8484 89
+ 383 234
= 17 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 8493 89
imp 372 8494
imp 8495 89
imp 8496 89
imp 252 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8101 1231
imp 1538 1288
imp 8507 89
imp 8508 89
imp 1796 8509
imp 8510 89
imp 8511 89
imp 8107 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8106 8526
imp 8527 89
imp 8506 8528
imp 8529 89
imp 1284 8530
imp 1341 8531
imp 2109 8532
imp 8505 8533
imp 8481 8534
all 8535
+ 127 0
= 8537 127
imp 8156 1231
imp 2204 1288
imp 8540 89
imp 8541 89
imp 1503 8542
imp 8543 89
imp 8544 89
imp 8162 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8161 8559
imp 8560 89
imp 8539 8561
imp 8562 89
imp 1284 8563
imp 1341 8564
imp 365 8565
imp 1258 8566
imp 8538 8567
all 8568
all 8569
= 2144 375
imp 8571 89
all 8572
imp 8573 89
imp 8574 1231
= 1104 375
imp 8576 89
all 8577
imp 8578 89
= 1109 327
imp 1184 1288
imp 8581 89
imp 8582 89
imp 2180 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8579 8600
imp 8601 89
imp 8575 8602
imp 8603 89
imp 1284 8604
imp 403 8605
imp 1094 8606
imp 326 8607
imp 8444 8608
all 8609
all 8610
all 8611
= 1097 337
imp 8613 89
all 8614
imp 8615 89
imp 8616 1102
= 2459 337
imp 8618 89
all 8619
imp 8620 89
= 2464 253
imp 2489 1190
imp 8623 89
imp 8624 89
imp 1147 8625
imp 8626 89
imp 8627 89
imp 8622 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8621 8642
imp 8643 89
imp 8617 8644
imp 8645 89
imp 1096 8646
imp 403 8647
imp 1820 8648
imp 1070 8649
imp 8051 8650
all 8651
all 8652
all 8653
all 8654
= 5105 375
imp 8656 89
all 8657
imp 8658 89
imp 8659 1102
= 1104 298
imp 8661 89
all 8662
imp 8663 89
= 1109 1035
imp 5139 1193
imp 8666 89
imp 8667 89
imp 8665 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8664 8682
imp 8683 89
imp 8660 8684
imp 8685 89
imp 1096 8686
imp 403 8687
imp 1094 8688
imp 1796 8689
imp 6680 8690
all 8691
all 8692
all 8693
all 8694
all 8695
spec 1225 5 2973
spec 8696 5 8697
spec 8655 51 8698
spec 8612 0 8699
spec 8570 1 8700
spec 8536 1 8701
spec 8479 51 8702
add0 5
law 8704
mp 8471 8703 8705
mp 987 8706 2973
mp 987 8707 2973
mp 455 8708 2973
* 5 51
* 8710 51
= 8711 1
spec 53 1 2973
= 8711 52
refl 8469
law 8715
subst 8714 52 1 8713 8716
subst 8712 52 1 8713 8717
mp 8470 8709 8718
mp 8468 2973 8719
intro 8720
gen 8721
mp 1030 8434 8722
intro 8723
dne 8724
gen 8725
mp 1902 8433 8726
intro 8727
imp 6132 89
all 8729
spec 1031 127 2973
= 127 112
= 234 127
= 69 193
imp 8734 89
all 8735
= 59 0
imp 8737 89
spec 198 59 2973
= 0 59
spec 5950 59 5951
= 456 148
imp 8742 89
all 8743
imp 8744 89
imp 469 8745
imp 716 8746
spec 476 5 2973
spec 8747 1 8748
spec 5953 5 5954
mp 1820 8750 2973
mp 465 8749 8751
mp 469 8752 5426
mp 473 8741 8753
= 1 69
refl 59
law 8756
subst 8755 59 0 2973 8757
mp 8740 8754 8758
intro 8759
mp 8738 8739 8760
= 375 234
* 375 193
* 234 193
= 8763 8764
* 337 193
= 8766 8763
= 337 375
imp 8767 8768
* 298 193
= 8770 221
= 298 5
imp 8771 8772
all 8773
spec 229 375 2973
spec 8774 234 8775
spec 8769 1 8776
* 337 1
* 375 1
= 8778 8779
* 337 572
= 8781 1
* 69 375
* 234 69
* 572 337
= 8785 1
= 127 1
* 572 375
= 8788 1
* 17 234
* 5 8790
* 375 572
= 1 8792
= 8792 1
* 5 17
* 234 8795
* 17 112
* 375 8797
= 8798 1
* 234 17
* 5 8800
* 375 112
* 17 8802
= 8803 70
* 1 375
= 8779 8805
spec 66 234 2973
spec 8806 17 8807
refl 8801
law 8809
subst 8804 8800 8790 8808 8810
* 5 234
* 8812 17
* 17 375
* 8814 1
* 17 8779
= 8815 8816
* 148 1
* 112 59
= 8818 8819
all 8820
spec 86 5 2973
spec 8821 234 8822
spec 8817 17 8823
* 234 5
* 8825 17
* 375 17
* 8827 112
* 1 112
= 8828 8829
spec 8806 5 8807
refl 8826
law 8832
subst 8830 8825 8812 8831 8833
= 1 8828
* 8827 1
* 375 70
= 8836 8837
* 337 5
* 8839 1
* 337 59
= 8840 8841
all 8842
spec 86 234 2973
spec 8843 5 8844
spec 8838 17 8845
subst 8835 8826 8796 8846 8833
subst 8799 8826 8813 8834 8847
subst 8799 8813 8801 8824 8848
subst 8799 8801 8791 8811 8849
= 8792 8779
= 478 8829
spec 66 17 2973
spec 8852 5 8853
refl 8784
law 8855
subst 8851 69 8795 8854 8856
subst 8794 8796 8791 8850 8857
subst 8793 8784 8791 8858 8856
* 8795 234
* 8797 1
* 17 478
= 8861 8862
spec 8821 17 8822
spec 8863 234 8864
= 8788 8805
refl 5984
law 8867
subst 8866 69 8795 8854 8868
subst 8789 8860 8791 8865 8869
subst 8789 8791 8784 8859 8870
= 1 8788
= 2144 1478
imp 8873 89
all 8874
imp 8875 89
+ 1483 375
= 17 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 1475 8885
imp 8886 89
imp 8887 89
imp 252 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
= 7624 298
imp 5486 5986
imp 3605 5993
imp 8899 89
imp 8900 89
imp 5240 8901
imp 8902 89
imp 8903 89
imp 5492 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 5491 8918
imp 8919 89
imp 8898 8920
imp 8921 89
imp 5536 6051
imp 3789 6058
imp 8924 89
imp 8925 89
imp 5566 8926
imp 8927 89
imp 8928 89
imp 5542 8929
imp 8930 89
imp 8931 89
all 8932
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
imp 5541 8943
imp 8944 89
imp 8923 8945
imp 8946 89
+ 298 234
= 8948 327
= 1097 1159
imp 8950 89
all 8951
imp 8952 89
+ 1164 337
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
imp 8961 89
imp 1155 8962
imp 8963 89
imp 8964 89
imp 252 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
* 478 375
= 8974 127
imp 6132 8975
imp 8896 8976
imp 8973 8977
imp 8949 8978
imp 8947 8979
imp 6184 6140
imp 3897 6147
imp 8982 89
imp 8983 89
imp 5641 8984
imp 8985 89
imp 8986 89
imp 6191 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 6190 9001
imp 9002 89
imp 8981 9003
imp 9004 89
+ 327 375
= 9006 253
= 5105 1122
imp 9008 89
all 9009
imp 9010 89
+ 1127 298
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
imp 9019 89
imp 1118 9020
imp 9021 89
imp 9022 89
imp 252 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
= 4245 234
imp 4201 9032
imp 1184 9033
imp 9031 9034
imp 9007 9035
imp 9005 9036
all 9037
imp 6234 6185
imp 4006 6197
imp 9040 89
imp 9041 89
imp 6276 9042
imp 9043 89
imp 9044 89
imp 6240 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 6239 9059
imp 9060 89
imp 9039 9061
imp 9062 89
+ 253 337
= 9064 1035
imp 4228 1186
imp 2489 9066
imp 5139 9067
imp 9065 9068
imp 9063 9069
all 9070
all 9071
= 6309 1156
imp 9073 89
all 9074
imp 9075 89
= 327 0
imp 9076 9077
+ 1156 1
= 9079 1119
imp 9080 89
all 9081
imp 9082 89
+ 1111 112
= 9084 3570
= 336 6251
imp 9086 89
all 9087
imp 9088 89
+ 6256 127
= 17 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9089 9095
imp 9096 89
imp 9097 89
imp 6248 9098
imp 9099 89
imp 9100 89
imp 252 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
* 59 1119
= 9110 17
imp 9111 89
imp 403 9112
imp 9113 89
imp 9114 89
imp 9109 9115
imp 9116 89
imp 9117 89
imp 6355 9118
imp 9119 89
imp 9120 89
imp 9085 9121
imp 9122 89
imp 9123 89
all 9124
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
imp 9083 9135
imp 9136 89
imp 9078 9137
imp 9138 89
imp 403 5989
imp 3605 9140
imp 5240 9141
imp 5492 9142
imp 9139 9143
all 9144
all 9145
all 9146
+ 3578 1
= 9148 1119
imp 9149 89
all 9150
imp 9151 89
imp 9152 1102
+ 1119 1
= 9154 1148
imp 9155 89
all 9156
imp 9157 89
+ 3570 112
= 9159 3754
v n22
= 169 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 292
all 9166
all 9167
s 6241
* 9169 5
s 9170
= 297 9171
imp 9172 89
all 9173
imp 9174 89
* 1 9171
+ 9176 234
= 17 9177
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9175 9182
imp 9183 89
imp 9184 89
imp 9168 9185
imp 9186 89
imp 9187 89
imp 252 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
= 336 6330
imp 9197 89
all 9198
imp 9199 89
+ 6335 127
= 17 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9200 9206
imp 9207 89
imp 9208 89
imp 6327 9209
imp 9210 89
imp 9211 89
imp 252 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 1190
imp 9221 89
imp 9222 89
imp 9196 9223
imp 9224 89
imp 9225 89
imp 9160 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9158 9240
imp 9241 89
imp 9153 9242
imp 9243 89
imp 3789 1443
imp 5566 9245
imp 5542 9246
imp 9244 9247
all 9248
all 9249
all 9250
all 9251
+ 3762 1
= 9253 375
imp 9254 89
all 9255
imp 9256 89
imp 9257 1102
= 1104 1111
imp 9259 89
all 9260
imp 9261 89
= 1109 3862
v n23
= 169 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 292
all 9269
all 9270
s 6320
* 9272 5
s 9273
= 297 9274
imp 9275 89
all 9276
imp 9277 89
* 1 9274
+ 9279 234
= 17 9280
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9278 9285
imp 9286 89
imp 9287 89
imp 9271 9288
imp 9289 89
imp 9290 89
imp 252 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 1193
imp 9300 89
imp 9301 89
imp 9263 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9262 9316
imp 9317 89
imp 9258 9318
imp 9319 89
= 1033 1148
imp 5641 1444
imp 9321 9322
imp 9320 9323
all 9324
all 9325
all 9326
all 9327
all 9328
spec 1453 298 2973
spec 9329 337 9330
spec 9252 234 9331
spec 9147 127 9332
spec 9072 112 9333
spec 9038 17 9334
spec 8980 5 9335
mp 8922 9336 2973
mp 8897 9337 2973
mp 8896 9338 2973
mp 1796 9339 2973
mp 365 9340 2973
subst 8872 5984 112 9341 8868
subst 8787 5984 8784 8871 9342
* 478 337
= 9344 127
imp 6132 9345
imp 8896 9346
imp 8973 9347
imp 8949 9348
imp 6171 9349
= 1185 234
imp 4201 9351
imp 1184 9352
imp 9031 9353
imp 9007 9354
imp 6221 9355
all 9356
imp 6234 9077
imp 4006 9115
imp 9359 89
imp 9360 89
imp 6276 9361
imp 9362 89
imp 9363 89
imp 6240 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 6239 9378
imp 9379 89
imp 9358 9380
imp 9381 89
imp 4228 5989
imp 2489 9383
imp 5139 9384
imp 9065 9385
imp 9382 9386
all 9387
all 9388
= 253 0
imp 9076 9390
* 59 1148
= 9392 17
imp 9393 89
imp 403 9394
imp 9395 89
imp 9396 89
imp 9109 9397
imp 9398 89
imp 9399 89
imp 6355 9400
imp 9401 89
imp 9402 89
imp 9085 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9083 9417
imp 9418 89
imp 9391 9419
imp 9420 89
imp 403 6054
imp 3605 9422
imp 5240 9423
imp 5492 9424
imp 9421 9425
all 9426
all 9427
all 9428
spec 9252 375 9331
spec 9429 127 9430
spec 9389 112 9431
spec 9357 17 9432
spec 9350 5 9433
mp 6082 9434 2973
mp 8897 9435 2973
mp 8896 9436 2973
mp 1796 9437 2973
mp 365 9438 2973
subst 8786 112 8784 9343 9439
* 5 8814
= 1 8785
* 8795 375
spec 8863 375 8864
* 1 337
= 8785 9445
refl 8783
law 9447
subst 9446 69 8795 8854 9448
subst 8786 9443 9441 9444 9449
subst 9442 8783 9441 9450 9448
* 375 8795
* 337 8797
= 9453 1
* 5 8827
* 337 112
* 17 9456
= 9457 70
= 8778 9445
spec 66 375 2973
spec 9459 17 9460
refl 9455
law 9462
subst 9458 8827 8814 9461 9463
* 5 375
* 9465 17
* 17 337
* 9467 1
* 17 8778
= 9468 9469
spec 8821 375 8822
spec 9470 17 9471
* 375 5
* 9473 17
* 337 17
* 9475 112
= 9476 8829
spec 9459 5 9460
refl 9474
law 9479
subst 9477 9473 9465 9478 9480
= 1 9476
* 9475 1
* 337 70
= 9483 9484
* 298 5
* 9486 1
* 298 59
= 9487 9488
all 9489
spec 86 375 2973
spec 9490 5 9491
spec 9485 17 9492
subst 9482 9474 9452 9493 9480
subst 9454 9474 9466 9481 9494
subst 9454 9466 9455 9472 9495
subst 9454 9455 9441 9464 9496
= 8781 8778
* 375 69
refl 9499
law 9500
subst 9498 69 8795 8854 9501
subst 8782 9452 9441 9497 9502
subst 8782 9441 8783 9451 9503
subst 8782 8783 8784 9440 9504
subst 8780 69 193 2973 9505
mp 8765 8777 9506
mp 8762 2973 9507
intro 9508
gen 9509
mp 8736 8761 9510
intro 9511
dne 9512
mp 8733 2973 9513
intro 9514
gen 9515
mp 3373 3374 9516
intro 9517
dne 9518
mp 8732 2973 9519
intro 9520
gen 9521
mp 8730 8731 9522
intro 9523
dne 9524
mp 7481 2973 9525
intro 9526
gen 9527
mp 8730 8731 9528
intro 9529
dne 9530
mp 37 2973 9531
intro 9532
gen 9533
mp 1769 7502 9534
intro 9535
dne 9536
mp 104 2973 9537
intro 9538
spec 8343 1 8344
mp 1765 9540 2973
mp 1869 9541 2973
subst 4242 1 0 9542 4354
subst 4202 0 1 9543 8347
mp 104 2973 9544
intro 9545
mp 7480 9539 9546
intro 9547
dne 9548
intro 9549
intro 9550
gen 9551
gen 9552
gen 9553
gen 9554
mp 1875 8728 9555
intro 9556
mp 1732 2973 2973
intro 9558
intro 9559
mp 1755 2973 9560
intro 9561
dne 9562
mp 1731 9563 2973
intro 9564
intro 9565
gen 9566
gen 9567
gen 9568
mp 1761 9557 9569
intro 9570
imp 1368 469
all 9572
imp 1726 9573
all 9574
imp 1341 469
all 9576
ind 1726
spec 1343 1 2973
mp 1341 9579 2973
subst 4242 1 51 9580 4354
spec 460 0 2973
subst 469 51 1 9581 9582
intro 9583
gen 9584
mp 9577 9578 9585
= 169 338
imp 9587 89
all 9588
imp 9589 89
imp 9590 292
all 9591
all 9592
* 1643 5
s 9594
= 374 9595
imp 9596 89
all 9597
imp 9598 89
* 1 9595
+ 9600 112
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9599 9606
imp 9607 89
imp 9608 89
imp 9593 9609
imp 9610 89
imp 9611 89
imp 252 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
= 5 527
imp 9621 89
imp 403 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9620 9627
spec 1412 5 2973
spec 9628 1 9629
mp 1368 9630 2973
subst 4153 5 1403 2973 4238
= 456 373
imp 9633 89
all 9634
imp 9635 89
= 456 335
imp 9637 89
all 9638
imp 9639 89
= 456 786
imp 9641 89
all 9642
imp 9643 89
imp 469 9644
imp 9640 9645
spec 476 168 2973
spec 9646 1 9647
spec 460 17 2973
mp 9636 9648 9649
imp 403 469
spec 9651 1 2973
mp 1402 9652 2973
mp 469 9650 9653
subst 469 1403 5 9632 9654
intro 9655
mp 1404 2973 2973
intro 9657
intro 9658
mp 1406 2973 9659
intro 9660
dne 9661
mp 1404 9656 9662
intro 9663
mp 1402 2973 2973
intro 9665
intro 9666
mp 1406 2973 9667
intro 9668
dne 9669
mp 1402 9664 9670
intro 9671
mp 1407 9672 2973
mp 465 2973 9673
intro 9674
gen 9675
mp 1409 9631 9676
intro 9677
dne 9678
intro 9679
gen 9680
intro 9681
gen 9682
mp 9575 9586 9683
mp 1727 9571 9684
intro 9685
imp 7616 3007
imp 7105 6884
imp 9688 89
imp 9689 89
imp 6818 9690
imp 9691 89
imp 9692 89
imp 7623 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 7622 9707
imp 9708 89
imp 9687 9709
imp 9710 89
= 2277 0
imp 7744 9712
* 59 2442
= 9714 17
imp 9715 89
imp 403 9716
imp 9717 89
imp 9718 89
imp 7716 9719
imp 9720 89
imp 9721 89
imp 7176 9722
imp 9723 89
imp 9724 89
imp 7750 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 7749 9739
imp 9740 89
imp 9713 9741
imp 9742 89
imp 7843 6562
* 59 2437
= 9745 17
imp 9746 89
imp 403 9747
imp 9748 89
imp 9749 89
imp 7815 9750
imp 9751 89
imp 9752 89
imp 7312 9753
imp 9754 89
imp 9755 89
imp 7849 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 7848 9770
imp 9771 89
imp 9744 9772
imp 9773 89
* 296 1
* 377 9775
* 9776 233
* 338 17
= 9777 9778
* 299 112
s 9780
+ 9781 1
= 9782 7386
imp 9783 89
all 9784
imp 9785 89
+ 7391 9780
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 9794 89
imp 7384 9795
imp 9796 89
imp 9797 89
imp 252 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
* 1043 127
s 9807
+ 9808 1
= 9809 1923
imp 9810 89
all 9811
imp 9812 89
+ 1928 9807
= 17 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9813 9819
imp 9820 89
imp 9821 89
imp 1920 9822
imp 9823 89
imp 9824 89
imp 252 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
* 1511 234
s 9834
+ 9835 1
= 9836 1589
imp 9837 89
all 9838
imp 9839 89
+ 1594 9834
= 17 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9840 9846
imp 9847 89
imp 9848 89
imp 1586 9849
imp 9850 89
imp 9851 89
imp 252 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
+ 376 296
= 9861 338
+ 338 376
= 9863 299
* 1476 375
s 9865
+ 9866 1
= 9867 1660
imp 9868 89
all 9869
imp 9870 89
+ 1665 9865
= 17 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9871 9877
imp 9878 89
imp 9879 89
imp 1657 9880
imp 9881 89
imp 9882 89
imp 252 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
= 374 1923
imp 9892 89
all 9893
imp 9894 89
+ 1928 112
= 17 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9895 9901
imp 9902 89
imp 9903 89
imp 1920 9904
imp 9905 89
imp 9906 89
imp 252 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
* 9778 1
* 9916 1686
= 9917 9780
= 7933 299
imp 9919 89
all 9920
imp 9921 89
= 1686 0
imp 9922 9923
= 5105 1043
imp 9925 89
all 9926
imp 9927 89
+ 1476 112
= 9929 1157
= 336 7287
imp 9931 89
all 9932
imp 9933 89
+ 7292 127
= 17 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9934 9940
imp 9941 89
imp 9942 89
imp 7284 9943
imp 9944 89
imp 9945 89
imp 252 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
* 59 2812
= 9955 17
imp 9956 89
imp 403 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
imp 9962 89
imp 7978 9963
imp 9964 89
imp 9965 89
imp 9930 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9928 9980
imp 9981 89
imp 9924 9982
imp 9983 89
imp 9918 9984
imp 9915 9985
imp 9860 9986
imp 9891 9987
imp 9864 9988
+ 299 338
= 9990 1043
* 1157 337
s 9992
+ 9993 1
= 9994 6793
imp 9995 89
all 9996
imp 9997 89
+ 6798 9992
= 17 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9998 10004
imp 10005 89
imp 10006 89
imp 6790 10007
imp 10008 89
imp 10009 89
imp 252 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
= 374 1589
imp 10019 89
all 10020
imp 10021 89
+ 1594 112
= 17 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10022 10028
imp 10029 89
imp 10030 89
imp 1586 10031
imp 10032 89
imp 10033 89
imp 252 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
= 6879 9807
+ 1587 1
= 10044 1043
imp 10045 89
all 10046
imp 10047 89
= 2531 0
imp 10048 10049
= 5206 1511
imp 10051 89
all 10052
imp 10053 89
+ 1157 112
= 10055 1120
= 169 6249
imp 10057 89
all 10058
imp 10059 89
imp 10060 292
all 10061
all 10062
s 3870
* 10064 5
s 10065
= 297 10066
imp 10067 89
all 10068
imp 10069 89
* 1 10066
+ 10071 234
= 17 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10070 10077
imp 10078 89
imp 10079 89
imp 10063 10080
imp 10081 89
imp 10082 89
imp 252 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
= 336 7953
imp 10092 89
all 10093
imp 10094 89
+ 7958 127
= 17 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10095 10101
imp 10102 89
imp 10103 89
imp 7950 10104
imp 10105 89
imp 10106 89
imp 252 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
* 59 2900
= 10116 17
imp 10117 89
imp 403 10118
imp 10119 89
imp 10120 89
imp 10115 10121
imp 10122 89
imp 10123 89
imp 10091 10124
imp 10125 89
imp 10126 89
imp 10056 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10054 10141
imp 10142 89
imp 10050 10143
imp 10144 89
imp 10043 10145
imp 10042 10146
imp 7105 10147
imp 10018 10148
imp 9991 10149
all 10150
+ 1043 299
= 10152 1511
= 374 1660
imp 10154 89
all 10155
imp 10156 89
+ 1665 112
= 17 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10157 10163
imp 10164 89
imp 10165 89
imp 1657 10166
imp 10167 89
imp 10168 89
imp 252 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
+ 1658 1
= 10178 1511
imp 10179 89
all 10180
imp 10181 89
= 2442 0
imp 10182 10183
= 5532 1476
imp 10185 89
all 10186
imp 10187 89
+ 1120 112
= 10189 3578
= 169 6328
imp 10191 89
all 10192
imp 10193 89
imp 10194 292
all 10195
all 10196
s 3979
* 10198 5
s 10199
= 297 10200
imp 10201 89
all 10202
imp 10203 89
* 1 10200
+ 10205 234
= 17 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10204 10211
imp 10212 89
imp 10213 89
imp 10197 10214
imp 10215 89
imp 10216 89
imp 252 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
= 336 10066
imp 10226 89
all 10227
imp 10228 89
+ 10071 127
= 17 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10229 10235
imp 10236 89
imp 10237 89
imp 10063 10238
imp 10239 89
imp 10240 89
imp 252 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
* 59 2732
= 10250 17
imp 10251 89
imp 403 10252
imp 10253 89
imp 10254 89
imp 10249 10255
imp 10256 89
imp 10257 89
imp 10225 10258
imp 10259 89
imp 10260 89
imp 10190 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10188 10275
imp 10276 89
imp 10184 10277
imp 10278 89
imp 9715 10279
imp 10177 10280
imp 7716 10281
imp 7176 10282
imp 10153 10283
all 10284
all 10285
+ 6791 1
= 10287 1476
imp 10288 89
all 10289
imp 10290 89
= 2437 0
imp 10291 10292
= 5607 1157
imp 10294 89
all 10295
imp 10296 89
+ 3578 112
= 10298 3762
= 169 9169
imp 10300 89
all 10301
imp 10302 89
imp 10303 292
all 10304
all 10305
s 6249
* 10307 5
s 10308
= 297 10309
imp 10310 89
all 10311
imp 10312 89
* 1 10309
+ 10314 234
= 17 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10313 10320
imp 10321 89
imp 10322 89
imp 10306 10323
imp 10324 89
imp 10325 89
imp 252 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
= 336 10200
imp 10335 89
all 10336
imp 10337 89
+ 10205 127
= 17 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10338 10344
imp 10345 89
imp 10346 89
imp 10197 10347
imp 10348 89
imp 10349 89
imp 252 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
* 59 2822
= 10359 17
imp 10360 89
imp 403 10361
imp 10362 89
imp 10363 89
imp 10358 10364
imp 10365 89
imp 10366 89
imp 10334 10367
imp 10368 89
imp 10369 89
imp 10299 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10297 10384
imp 10385 89
imp 10293 10386
imp 10387 89
imp 9746 10388
imp 403 10389
imp 7815 10390
imp 7312 10391
imp 7849 10392
all 10393
all 10394
all 10395
+ 7149 1
= 10397 1157
imp 10398 89
all 10399
imp 10400 89
imp 10401 1102
= 6230 1120
imp 10403 89
all 10404
imp 10405 89
+ 3762 112
= 10407 3870
= 169 9272
imp 10409 89
all 10410
imp 10411 89
imp 10412 292
all 10413
all 10414
s 6328
* 10416 5
s 10417
= 297 10418
imp 10419 89
all 10420
imp 10421 89
* 1 10418
+ 10423 234
= 17 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10422 10429
imp 10430 89
imp 10431 89
imp 10415 10432
imp 10433 89
imp 10434 89
imp 252 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
= 336 10309
imp 10444 89
all 10445
imp 10446 89
+ 10314 127
= 17 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10447 10453
imp 10454 89
imp 10455 89
imp 10306 10456
imp 10457 89
imp 10458 89
imp 252 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 1190
imp 10468 89
imp 10469 89
imp 10443 10470
imp 10471 89
imp 10472 89
imp 10408 10473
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
imp 10484 89
all 10485
imp 10486 89
imp 10406 10487
imp 10488 89
imp 10402 10489
imp 10490 89
imp 1096 10491
imp 403 10492
imp 9954 10493
imp 7978 10494
imp 9930 10495
all 10496
all 10497
all 10498
all 10499
= 1033 1120
+ 7285 1
= 10502 375
imp 10503 89
all 10504
imp 10505 89
imp 10506 1102
= 1104 3578
imp 10508 89
all 10509
imp 10510 89
= 1109 3979
s 9161
= 169 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 292
all 10518
all 10519
s 9169
* 10521 5
s 10522
= 297 10523
imp 10524 89
all 10525
imp 10526 89
* 1 10523
+ 10528 234
= 17 10529
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 10527 10534
imp 10535 89
imp 10536 89
imp 10520 10537
imp 10538 89
imp 10539 89
imp 252 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 1193
imp 10549 89
imp 10550 89
imp 10512 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10511 10565
imp 10566 89
imp 10507 10567
imp 10568 89
imp 1096 10569
imp 403 10570
imp 1094 10571
imp 10091 10572
imp 10501 10573
all 10574
all 10575
all 10576
all 10577
all 10578
spec 1225 338 2973
spec 10579 376 10580
spec 10500 233 10581
spec 10396 296 10582
spec 10286 9778 10583
spec 10151 377 10584
spec 9989 9775 10585
= 9863 1
+ 376 234
s 10588
+ 338 375
s 10590
= 10591 193
refl 10589
law 10593
subst 10592 10588 337 2973 10594
+ 234 375
+ 51 10596
+ 51 10597
= 1 10591
= 10591 1
+ 10597 51
+ 375 337
+ 51 10602
+ 10603 51
= 10604 1
+ 10596 51
+ 51 10606
+ 10602 51
+ 51 10608
= 10609 456
= 10608 1
+ 51 375
+ 234 10612
+ 375 456
+ 51 1104
= 10614 10615
+ 337 8
+ 5 2459
= 10617 10618
all 10619
spec 34 234 2973
spec 10620 51 10621
spec 10616 375 10622
+ 234 3012
+ 375 3047
= 10625 1104
+ 1 337
= 2459 10627
spec 15 375 2973
spec 10628 51 10629
refl 10624
law 10631
subst 10626 3012 10612 10630 10632
+ 10602 1
+ 375 2459
= 10634 10635
+ 337 5
+ 10637 1
= 10638 10617
all 10639
spec 23 234 2973
spec 10640 375 10641
spec 10636 51 10642
subst 10611 10624 10613 10633 10643
subst 10611 10613 10597 10623 10644
refl 10607
law 10646
subst 10610 10606 10597 10645 10647
+ 10603 1
+ 51 10634
= 10649 10650
spec 3288 10596 3289
spec 10651 51 10652
subst 10605 10607 10598 10648 10653
s 10597
= 1 10604
+ 10597 0
s 10657
+ 10603 0
s 10659
= 10660 193
add0 10597
law 10662
refl 10658
law 10664
subst 10661 10657 10597 10663 10665
addS 10597 0
law 10667
subst 10605 10658 10655 10666 10668
refl 10601
law 10670
subst 10656 10601 10655 10669 10671
= 10590 1
+ 10612 234
+ 51 337
+ 10675 375
= 10676 1
+ 51 2531
+ 51 2442
= 10679 456
spec 10628 234 10629
refl 10678
law 10682
subst 10680 2531 10596 10681 10683
+ 10675 1
+ 51 2459
= 10685 10686
spec 3288 375 3289
spec 10687 234 10688
subst 10677 10678 10597 10684 10689
+ 1 375
= 10590 10691
= 338 1
= 1 3047
= 3047 1
+ 375 0
s 10696
+ 337 0
s 10698
= 10699 193
add0 375
law 10701
refl 10697
law 10703
subst 10700 10696 375 10702 10704
addS 375 0
law 10706
subst 10695 10697 376 10705 10707
refl 3012
law 10709
subst 10694 3012 376 10708 10710
subst 10693 3012 10612 10630 10711
refl 10588
law 10713
subst 10692 376 10612 10712 10714
subst 10673 10674 10597 10690 10715
subst 10592 10588 10597 10716 10594
subst 10600 10655 10601 10672 10717
subst 10600 10601 10598 10654 10718
subst 10599 10589 10598 10719 10594
+ 51 234
+ 10612 10721
+ 10675 10612
= 10723 1
+ 375 10721
+ 51 10725
+ 337 10612
+ 51 10727
= 10728 456
= 10727 1
+ 337 456
= 10731 10686
+ 298 8
+ 5 3563
= 10733 10734
all 10735
spec 34 375 2973
spec 10736 51 10737
spec 10732 234 10738
subst 10730 10678 10597 10684 10739
refl 10726
law 10741
subst 10729 10725 10597 10740 10742
spec 10687 10721 10688
subst 10724 10726 10598 10743 10744
+ 10612 296
+ 10675 376
= 10747 10685
= 376 1
= 1104 10691
spec 15 234 2973
spec 10750 51 10751
= 1 3012
= 3012 1
+ 234 0
s 10755
= 10697 193
add0 234
law 10758
refl 10756
law 10760
subst 10757 10755 234 10759 10761
addS 234 0
law 10763
subst 10754 10756 296 10762 10764
refl 3018
law 10766
subst 10753 3018 296 10765 10767
subst 10749 3018 10721 10752 10768
refl 10746
law 10770
subst 10748 296 10721 10769 10771
+ 1 376
= 9863 10773
refl 9861
law 10775
subst 10774 376 10612 10712 10776
subst 10587 10746 10722 10772 10777
subst 10587 10722 10598 10745 10778
subst 10587 10598 10589 10720 10779
subst 10587 10589 338 10595 10780
mp 9862 10586 10781
= 374 1478
imp 10783 89
all 10784
imp 10785 89
+ 1483 112
= 17 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 10786 10792
imp 10793 89
imp 10794 89
imp 1475 10795
imp 10796 89
imp 10797 89
imp 252 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
* 1476 112
s 10807
+ 10808 1
= 10809 1660
imp 10810 89
all 10811
imp 10812 89
+ 1665 10807
= 17 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10813 10819
imp 10820 89
imp 10821 89
imp 1657 10822
imp 10823 89
imp 10824 89
imp 252 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10806 10833
spec 1027 337 2973
spec 10834 17 10835
mp 1796 10836 2973
mp 9860 10782 10837
* 1511 112
s 10839
+ 10840 1
= 10841 1589
imp 10842 89
all 10843
imp 10844 89
+ 1594 10839
= 17 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10845 10851
imp 10852 89
imp 10853 89
imp 1586 10854
imp 10855 89
imp 10856 89
imp 252 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 4228 10865
spec 1027 375 2973
spec 10866 5 10867
mp 1820 10868 2973
mp 9833 10838 10869
* 1043 112
s 10871
+ 10872 1
= 10873 1923
imp 10874 89
all 10875
imp 10876 89
+ 1928 10871
= 17 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10877 10883
imp 10884 89
imp 10885 89
imp 1920 10886
imp 10887 89
imp 10888 89
imp 252 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 4201 10897
spec 1027 234 2973
spec 10898 1 10899
mp 6132 10900 2973
mp 9806 10870 10901
* 9778 377
* 10903 1686
= 10904 1
* 5 9775
* 10906 127
* 376 10907
* 377 1
* 10909 112
* 296 10910
+ 10908 10911
* 17 377
* 10913 234
* 338 10914
* 9778 5
* 10916 127
* 376 10917
+ 10915 10918
= 10919 1
* 376 17
* 296 17
+ 10921 10922
* 338 112
* 376 112
+ 10924 10925
* 193 112
= 10926 10927
= 1 298
= 1 10590
subst 10930 10588 337 2973 10714
refl 337
law 10932
subst 10929 337 10588 10931 10933
= 10926 1
+ 8790 8814
+ 17 10936
+ 17 10937
* 10589 17
* 10591 112
= 1 10940
= 10940 1
* 10598 17
+ 51 10603
* 10944 112
= 10945 1
* 10597 17
+ 5322 10947
* 10603 112
+ 5297 10949
= 10950 1
+ 17 10947
+ 112 10949
= 10953 113
= 10949 1
* 10596 17
+ 5322 10956
* 10602 112
+ 5297 10958
= 10959 1
+ 17 10956
+ 112 10958
= 10962 113
= 10958 1
+ 8800 8827
+ 8802 9456
= 10966 1
+ 8790 8827
* 112 375
+ 10969 9456
+ 10969 1
= 10970 10971
refl 10968
law 10973
subst 10972 8827 8814 9461 10974
+ 1 9456
= 10966 10976
refl 10965
law 10978
subst 10977 8800 8790 8808 10979
subst 10967 10968 10936 10975 10980
* 10602 1
+ 8779 8778
= 10982 10983
* 10637 1
+ 8778 59
= 10985 10986
all 10987
spec 80 234 2973
spec 10988 375 10989
spec 10984 17 10990
subst 10964 10965 10936 10981 10991
refl 10961
law 10993
subst 10963 10956 10936 10992 10994
+ 1 10958
= 10959 10996
refl 10957
law 10998
subst 10997 5322 17 5331 10999
subst 10960 10961 10937 10995 11000
* 10603 1
+ 55 10982
= 11002 11003
* 3284 1
+ 55 59
= 11005 11006
all 11007
spec 80 51 2973
spec 11008 10596 11009
spec 11004 17 11010
subst 10955 10957 10937 11001 11011
refl 10952
law 11013
subst 10954 10947 10937 11012 11014
+ 1 10949
= 10950 11016
refl 10948
law 11018
subst 11017 5322 17 5331 11019
subst 10951 10952 10938 11015 11020
* 10944 1
+ 55 11002
= 11022 11023
spec 11008 10597 11009
spec 11024 17 11025
subst 10946 10948 10938 11021 11026
= 10940 8829
refl 10939
law 11029
subst 11028 10589 10598 10719 11030
subst 10942 10943 10938 11027 11031
subst 10941 10939 10938 11032 11030
+ 17 8814
+ 17 8790
+ 11034 11035
* 112 337
+ 112 11037
+ 112 10969
+ 11038 11039
= 11040 1
+ 8814 11035
+ 17 11042
+ 11037 11039
+ 112 11044
= 11045 113
= 11044 1
+ 8814 8790
+ 17 11048
+ 11037 10969
+ 112 11050
= 11051 113
+ 11037 1
+ 1 11037
= 11053 11054
spec 15 8814 2973
spec 11055 8790 11056
refl 11049
law 11058
subst 11052 11048 10936 11057 11059
+ 11037 113
+ 112 11053
= 11061 11062
* 127 298
+ 11064 8
+ 11064 1
+ 5 11066
= 11065 11067
all 11068
spec 34 8814 2973
spec 11069 17 11070
spec 11063 8790 11071
subst 11047 11049 10937 11060 11072
refl 11043
law 11074
subst 11046 11042 10937 11073 11075
+ 11038 1
= 11077 11062
+ 127 5
+ 11079 1
+ 127 8
= 11080 11081
all 11082
spec 23 17 2973
spec 11083 8814 11084
spec 11078 11035 11085
subst 11041 11043 10938 11076 11086
+ 11034 10922
+ 11038 10925
= 11089 11077
= 10925 1
* 10721 17
* 10612 112
= 11093 1
+ 5322 8800
+ 5297 8802
= 11096 1
+ 17 8800
+ 112 8802
= 11099 113
refl 11098
law 11101
subst 11100 8800 8790 8808 11102
+ 1 8802
= 11096 11104
refl 11095
law 11106
subst 11105 5322 17 5331 11107
subst 11097 11098 11035 11103 11108
* 10612 1
+ 55 8779
= 11110 11111
spec 11008 234 11009
spec 11112 17 11113
subst 11094 11095 11035 11109 11114
= 10925 8829
refl 10922
law 11117
subst 11116 296 10721 10769 11118
subst 11091 11092 11035 11115 11119
refl 11088
law 11121
subst 11090 10922 11035 11120 11122
+ 1 10925
= 10926 11124
= 10924 1
* 10612 17
* 10675 112
= 11128 1
+ 5322 8827
+ 5297 9456
= 11131 1
+ 17 8827
+ 112 9456
= 11134 113
refl 11133
law 11136
subst 11135 8827 8814 9461 11137
= 11131 10976
refl 11130
law 11140
subst 11139 5322 17 5331 11141
subst 11132 11133 11034 11138 11142
* 10675 1
+ 55 8778
= 11144 11145
spec 11008 375 11009
spec 11146 17 11147
subst 11129 11130 11034 11143 11148
= 10924 8829
refl 10921
law 11151
subst 11150 376 10612 10712 11152
subst 11126 11127 11034 11149 11153
refl 10923
law 11155
subst 11125 10921 11034 11154 11156
subst 10935 11088 11036 11123 11157
subst 10935 11036 10938 11087 11158
subst 10935 10938 10939 11033 11159
subst 10928 10588 337 10934 11160
* 338 1
+ 11162 10918
= 11163 10926
= 1 10914
+ 375 296
= 11166 337
imp 5109 1102
imp 5139 8625
imp 11169 89
imp 11170 89
imp 5115 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 5114 11185
imp 11186 89
imp 11168 11187
imp 11188 89
+ 337 376
= 11190 298
imp 9915 6045
imp 1796 11192
imp 8896 11193
imp 11191 11194
imp 8922 11195
+ 298 338
= 11197 327
imp 10042 6133
imp 2204 11199
imp 8973 11200
imp 11198 11201
imp 8947 11202
all 11203
+ 327 299
= 11205 253
imp 10177 4246
imp 1184 11207
imp 1147 11208
imp 11206 11209
imp 9005 11210
all 11211
all 11212
imp 2489 6222
imp 5139 11214
imp 5115 11215
imp 9063 11216
all 11217
all 11218
all 11219
imp 9076 1102
imp 9109 1190
imp 11222 89
imp 11223 89
imp 6355 11224
imp 11225 89
imp 11226 89
imp 9085 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 9083 11241
imp 11242 89
imp 11221 11243
imp 11244 89
imp 3605 1443
imp 5240 11246
imp 5492 11247
imp 11245 11248
all 11249
all 11250
all 11251
all 11252
= 9148 375
imp 11254 89
all 11255
imp 11256 89
imp 11257 1102
= 1104 1148
imp 11259 89
all 11260
imp 11261 89
= 1109 3754
imp 9196 1193
imp 11264 89
imp 11265 89
imp 11263 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11262 11280
imp 11281 89
imp 11258 11282
imp 11283 89
= 1033 1119
imp 5566 1444
imp 11285 11286
imp 11284 11287
all 11288
all 11289
all 11290
all 11291
all 11292
spec 1453 337 2973
spec 11293 375 11294
spec 11253 127 11295
spec 11220 296 11296
spec 11213 17 11297
spec 11204 5 11298
spec 11196 9775 11299
mp 11189 11300 2973
= 11190 1
subst 10930 10588 10597 10716 10714
= 11190 2459
refl 11166
law 11305
subst 11304 296 10721 10769 11306
subst 11302 10725 10597 10740 11307
subst 11302 10597 10588 11303 11308
subst 11302 10588 337 2973 11309
mp 11167 11301 11310
mp 1796 11311 2973
mp 1820 11312 2973
mp 9806 11313 10901
refl 10907
law 11315
subst 11165 10907 17 11314 11316
* 376 1
+ 10924 11318
= 11319 10926
= 1 10917
= 10588 337
imp 7784 4243
imp 7815 4250
imp 11324 89
imp 11325 89
imp 5139 11326
imp 11327 89
imp 11328 89
imp 7791 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 7789 11343
imp 11344 89
imp 11323 11345
imp 11346 89
= 5206 299
imp 11348 89
all 11349
imp 11350 89
imp 11351 1102
= 5105 327
imp 11353 89
all 11354
imp 11355 89
= 9929 1156
imp 9954 1190
imp 11358 89
imp 11359 89
imp 5240 11360
imp 11361 89
imp 11362 89
imp 11357 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 11356 11377
imp 11378 89
imp 11352 11379
imp 11380 89
= 10590 298
* 9916 127
= 11383 112
imp 4201 11384
imp 9860 11385
imp 8896 11386
imp 11382 11387
imp 11381 11388
= 5532 1043
imp 11390 89
all 11391
imp 11392 89
imp 11393 5986
= 5206 253
imp 11395 89
all 11396
imp 11397 89
= 10055 1119
imp 10115 5993
imp 11400 89
imp 11401 89
imp 5566 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11398 11419
imp 11420 89
imp 11394 11421
imp 11422 89
+ 299 337
= 11424 327
= 1539 127
imp 4228 11426
imp 7105 11427
imp 8973 11428
imp 11425 11429
imp 11423 11430
all 11431
= 5607 1511
imp 11433 89
all 11434
imp 11435 89
imp 11436 6051
= 5532 1035
imp 11438 89
all 11439
imp 11440 89
= 10189 1148
imp 10249 6058
imp 11443 89
imp 11444 89
imp 5641 11445
imp 11446 89
imp 11447 89
imp 11442 11448
imp 11449 89
imp 11450 89
all 11451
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
imp 11441 11462
imp 11463 89
imp 11437 11464
imp 11465 89
+ 1043 298
= 11467 253
imp 10806 2362
imp 7716 11469
imp 1147 11470
imp 11468 11471
imp 11466 11472
all 11473
all 11474
= 6230 1476
imp 11476 89
all 11477
imp 11478 89
imp 11479 6140
= 5607 1156
imp 11481 89
all 11482
imp 11483 89
= 10298 1111
imp 10358 6147
imp 11486 89
imp 11487 89
imp 6276 11488
imp 11489 89
imp 11490 89
imp 11485 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11484 11505
imp 11506 89
imp 11480 11507
imp 11508 89
imp 403 4246
imp 7815 11510
imp 5139 11511
imp 7791 11512
imp 11509 11513
all 11514
all 11515
all 11516
= 6309 1157
imp 11518 89
all 11519
imp 11520 89
imp 11521 1102
= 6230 1119
imp 11523 89
all 11524
imp 11525 89
= 10407 3570
imp 6355 10470
imp 11528 89
imp 11529 89
imp 11527 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11526 11544
imp 11545 89
imp 11522 11546
imp 11547 89
imp 9954 1443
imp 5240 11549
imp 11357 11550
imp 11548 11551
all 11552
all 11553
all 11554
all 11555
spec 11293 376 11294
spec 11556 112 11557
spec 11517 234 11558
spec 11475 17 11559
spec 11432 377 11560
spec 11389 1 11561
mp 11347 11562 2973
mp 11322 11563 2973
mp 1796 11564 2973
mp 9833 11565 10869
mp 6132 11566 2973
refl 10910
law 11568
subst 11321 10910 17 11567 11569
subst 11320 17 10910 11570 11156
subst 11164 17 10907 11317 11571
subst 10920 10923 9778 11161 11572
* 1 5337
* 112 234
* 5 11575
* 1 11576
* 234 375
* 112 11578
* 5 11579
* 1 11580
* 5 10969
* 1 11582
* 5 127
* 1 11584
* 127 234
* 5 11586
* 1 11587
* 127 11578
* 5 11589
* 1 11590
* 127 375
* 5 11592
* 1 11593
+ 11591 11594
+ 11588 11595
+ 11585 11596
+ 11583 11597
+ 11581 11598
+ 11577 11599
+ 11574 11600
= 1 10919
+ 11581 11583
+ 11577 11603
+ 11574 11604
+ 11597 11605
* 17 11578
* 5 11607
* 375 337
* 234 11609
* 17 11610
* 5 11611
* 234 337
* 17 11613
* 5 11614
+ 11612 11615
+ 11608 11616
+ 8791 11617
* 5 5347
* 17 11592
* 5 11620
* 127 11609
* 17 11622
* 5 11623
* 127 337
* 17 11625
* 5 11626
+ 11624 11627
+ 11621 11628
+ 11619 11629
+ 11618 11630
= 11631 1
+ 11583 11596
+ 11581 11633
+ 11577 11634
+ 11574 11635
+ 11585 11636
+ 11627 11617
+ 11624 11638
+ 11621 11639
+ 11619 11640
+ 8791 11641
= 11642 1
+ 11585 11635
+ 11574 11644
+ 8791 11640
+ 11619 11646
+ 11619 1
= 11647 11648
= 11646 1
+ 11585 11634
+ 11577 11651
+ 8791 11639
+ 11621 11653
+ 11621 1
= 11654 11655
= 11653 1
+ 11585 11633
+ 11581 11658
+ 8791 11638
+ 11624 11660
+ 11624 1
= 11661 11662
+ 11627 1
+ 8791 11664
+ 8791 1
+ 11627 11666
= 11665 11667
* 17 10969
+ 11669 8
+ 11669 1
+ 5 11671
= 11670 11672
all 11673
spec 34 11585 2973
spec 11674 11583 11675
spec 11668 11596 11676
refl 11659
law 11678
subst 11663 11658 11598 11677 11679
+ 8791 11662
+ 11624 11666
= 11681 11682
spec 11674 11581 11675
spec 11683 11633 11684
subst 11657 11659 11599 11680 11685
refl 11652
law 11687
subst 11656 11651 11599 11686 11688
+ 8791 11655
+ 11621 11666
= 11690 11691
spec 11674 11577 11675
spec 11692 11634 11693
subst 11650 11652 11600 11689 11694
refl 11645
law 11696
subst 11649 11644 11600 11695 11697
+ 8791 11648
+ 11619 11666
= 11699 11700
spec 11674 11574 11675
spec 11701 11635 11702
subst 11643 11645 11601 11698 11703
+ 11596 11605
+ 11585 11705
+ 11617 11630
+ 8791 11707
= 11708 11666
= 11707 1
+ 11583 11595
+ 11581 11711
+ 11577 11712
+ 11574 11713
+ 11588 11714
+ 11627 11616
+ 11624 11716
+ 11621 11717
+ 11619 11718
+ 11608 11719
= 11720 1
+ 11588 11713
+ 11574 11722
+ 11608 11718
+ 11619 11724
= 11725 11648
= 11724 1
+ 11588 11712
+ 11577 11728
+ 11608 11717
+ 11621 11730
= 11731 11655
= 11730 1
+ 11588 11711
+ 11581 11734
+ 11608 11716
+ 11624 11736
= 11737 11662
+ 11608 11664
+ 11608 1
+ 11627 11740
= 11739 11741
* 112 11609
* 17 11743
+ 11744 8
+ 11744 1
+ 5 11746
= 11745 11747
all 11748
spec 34 11588 2973
spec 11749 11583 11750
spec 11742 11595 11751
refl 11735
law 11753
subst 11738 11734 11633 11752 11754
+ 11608 11662
+ 11624 11740
= 11756 11757
spec 11749 11581 11750
spec 11758 11711 11759
subst 11733 11735 11634 11755 11760
refl 11729
law 11762
subst 11732 11728 11634 11761 11763
+ 11608 11655
+ 11621 11740
= 11765 11766
spec 11749 11577 11750
spec 11767 11712 11768
subst 11727 11729 11635 11764 11769
refl 11723
law 11771
subst 11726 11722 11635 11770 11772
+ 11608 11648
+ 11619 11740
= 11774 11775
spec 11749 11574 11750
spec 11776 11713 11777
subst 11721 11723 11636 11773 11778
+ 11595 11605
+ 11588 11780
+ 11616 11630
+ 11608 11782
= 11783 11740
= 11782 1
+ 11583 11594
+ 11581 11786
+ 11577 11787
+ 11574 11788
+ 11591 11789
+ 11627 11615
+ 11624 11791
+ 11621 11792
+ 11619 11793
+ 11612 11794
= 11795 1
+ 11591 11788
+ 11574 11797
+ 11612 11793
+ 11619 11799
= 11800 11648
= 11799 1
+ 11591 11787
+ 11577 11803
+ 11612 11792
+ 11621 11805
= 11806 11655
= 11805 1
+ 11591 11786
+ 11581 11809
+ 11612 11791
+ 11624 11811
= 11812 11662
+ 11612 11664
+ 11612 1
+ 11627 11815
= 11814 11816
* 337 298
* 375 11818
* 112 11819
* 17 11820
+ 11821 8
+ 11821 1
+ 5 11823
= 11822 11824
all 11825
spec 34 11591 2973
spec 11826 11583 11827
spec 11817 11594 11828
refl 11810
law 11830
subst 11813 11809 11711 11829 11831
+ 11612 11662
+ 11624 11815
= 11833 11834
spec 11826 11581 11827
spec 11835 11786 11836
subst 11808 11810 11712 11832 11837
refl 11804
law 11839
subst 11807 11803 11712 11838 11840
+ 11612 11655
+ 11621 11815
= 11842 11843
spec 11826 11577 11827
spec 11844 11787 11845
subst 11802 11804 11713 11841 11846
refl 11798
law 11848
subst 11801 11797 11713 11847 11849
+ 11612 11648
+ 11619 11815
= 11851 11852
spec 11826 11574 11827
spec 11853 11788 11854
subst 11796 11798 11714 11850 11855
+ 11594 11605
+ 11591 11857
+ 11615 11630
+ 11612 11859
= 11860 11815
= 11859 1
+ 11594 11604
+ 11574 11863
+ 11615 11629
+ 11619 11865
= 11866 11648
= 11865 1
+ 11594 11603
+ 11577 11869
+ 11615 11628
+ 11621 11871
= 11872 11655
= 11871 1
+ 11594 11583
+ 11581 11875
+ 11615 11627
+ 11624 11877
= 11878 11662
+ 11615 1
+ 1 11615
= 11880 11881
spec 15 11594 2973
spec 11882 11583 11883
refl 11876
law 11885
subst 11879 11875 11786 11884 11886
+ 11615 11662
+ 11624 11880
= 11888 11889
* 375 298
* 112 11891
* 17 11892
+ 11893 8
+ 11893 1
+ 5 11895
= 11894 11896
all 11897
spec 34 11594 2973
spec 11898 11581 11899
spec 11890 11583 11900
subst 11874 11876 11787 11887 11901
refl 11870
law 11903
subst 11873 11869 11787 11902 11904
+ 11615 11655
+ 11621 11880
= 11906 11907
spec 11898 11577 11899
spec 11908 11603 11909
subst 11868 11870 11788 11905 11910
refl 11864
law 11912
subst 11867 11863 11788 11911 11913
+ 11615 11648
+ 11619 11880
= 11915 11916
spec 11898 11574 11899
spec 11917 11604 11918
subst 11862 11864 11789 11914 11919
refl 11858
law 11921
subst 11861 11857 11789 11920 11922
+ 11616 1
+ 11612 11880
= 11924 11925
+ 11821 5
+ 11927 1
= 11928 11822
all 11929
spec 23 11591 2973
spec 11930 11594 11931
spec 11926 11605 11932
subst 11785 11858 11790 11923 11933
subst 11785 11790 11714 11856 11934
refl 11781
law 11936
subst 11784 11780 11714 11935 11937
+ 11617 1
+ 11608 11924
= 11939 11940
+ 11744 5
+ 11942 1
= 11943 11745
all 11944
spec 23 11588 2973
spec 11945 11595 11946
spec 11941 11605 11947
subst 11710 11781 11715 11938 11948
subst 11710 11715 11636 11779 11949
refl 11706
law 11951
subst 11709 11705 11636 11950 11952
+ 11618 1
+ 8791 11939
= 11954 11955
+ 11669 5
+ 11957 1
= 11958 11670
all 11959
spec 23 11585 2973
spec 11960 11596 11961
spec 11956 11605 11962
subst 11632 11706 11637 11953 11963
subst 11632 11637 11601 11704 11964
+ 11597 10911
+ 11618 10918
= 11967 11954
= 10918 1
+ 11574 11583
* 10721 11970
+ 11619 11627
* 10612 11972
= 11973 1
+ 11577 11581
+ 11970 11975
+ 11621 11624
+ 11972 11977
= 11978 1
+ 11583 11975
+ 11574 11980
+ 11627 11977
+ 11619 11982
= 11983 11648
= 11982 1
+ 11583 11581
+ 11577 11986
+ 11627 11624
+ 11621 11988
= 11989 11655
+ 1 11627
= 11664 11991
spec 15 11583 2973
spec 11992 11581 11993
refl 11987
law 11995
subst 11990 11986 11603 11994 11996
+ 11627 11655
+ 11621 11664
= 11998 11999
* 234 298
* 112 12001
* 17 12002
+ 12003 8
+ 12003 1
+ 5 12005
= 12004 12006
all 12007
spec 34 11583 2973
spec 12008 11577 12009
spec 12000 11581 12010
subst 11985 11987 11604 11997 12011
refl 11981
law 12013
subst 11984 11980 11604 12012 12014
+ 11972 1
+ 11619 11664
= 12016 12017
* 17 11575
+ 12019 5
+ 12020 1
+ 12019 8
= 12021 12022
all 12023
spec 23 11574 2973
spec 12024 11583 12025
spec 12018 11975 12026
subst 11979 11981 11605 12015 12027
* 51 11970
* 234 11970
+ 12029 12030
* 51 11972
* 375 11972
+ 12032 12033
= 12034 1
+ 11970 12030
+ 11972 12033
= 12037 12016
= 12033 1
* 234 11574
* 234 11583
+ 12040 12041
* 375 11619
* 375 11627
+ 12043 12044
= 12045 1
+ 11577 12041
+ 11621 12044
= 12048 11655
= 12044 1
* 234 11582
* 1 12051
* 375 11626
* 5 12053
= 12054 59
= 12053 1
* 234 10969
* 5 12057
* 375 11625
* 17 12059
= 12060 70
= 12059 1
* 11575 375
* 11592 1
* 127 8779
= 12064 12065
* 8825 1
* 234 59
= 12067 12068
all 12069
spec 86 112 2973
spec 12070 234 12071
spec 12066 375 12072
* 234 112
* 12074 375
* 375 127
* 12076 337
= 12077 9445
spec 8806 112 8807
refl 12075
law 12080
subst 12078 12074 11575 12079 12081
= 1 12077
* 12076 1
* 375 4240
= 12084 12085
spec 8843 112 8844
spec 12086 375 12087
subst 12083 12075 12057 12088 12081
subst 12062 12075 12063 12082 12089
subst 12062 12063 11579 12073 12090
refl 12058
law 12092
subst 12061 12057 11579 12091 12093
* 8812 10969
spec 8817 10969 8823
* 8825 10969
* 8827 11625
* 1 11625
= 12098 12099
refl 12097
law 12101
subst 12100 8825 8812 8831 12102
= 1 12098
spec 8838 10969 8845
subst 12104 12097 12051 12105 12102
subst 12056 12097 12095 12103 12106
subst 12056 12095 12058 12096 12107
subst 12056 12058 11580 12094 12108
refl 12052
law 12110
subst 12055 12051 11580 12109 12111
* 1 234
* 12113 11582
* 9465 1
* 5 8779
= 12115 12116
spec 86 1 2973
spec 85 234 12118
spec 12117 11582 12119
* 234 1
* 12121 11582
* 9473 11626
* 1 11626
= 12123 12124
spec 8806 1 8807
refl 12122
law 12127
subst 12125 12121 12113 12126 12128
= 1 12123
* 9473 1
* 375 59
= 12131 12132
spec 8843 1 8844
spec 12133 11582 12134
subst 12130 12122 12041 12135 12128
subst 12050 12122 12114 12129 12136
subst 12050 12114 12052 12120 12137
subst 12050 12052 11581 12112 12138
refl 12047
law 12140
subst 12049 12041 11581 12139 12141
+ 1 12044
= 12045 12143
= 12043 1
* 234 5337
* 1 12146
* 375 5347
* 5 12148
= 12149 59
= 12148 1
* 5 12074
* 17 12076
= 12153 70
refl 12152
law 12155
subst 12154 12074 11575 12079 12156
* 8812 112
spec 8817 112 8823
* 8825 112
* 8827 127
* 1 127
= 12161 12162
refl 12160
law 12164
subst 12163 8825 8812 8831 12165
= 1 12161
spec 8838 112 8845
subst 12167 12160 12146 12168 12165
subst 12151 12160 12158 12166 12169
subst 12151 12158 12152 12159 12170
subst 12151 12152 11576 12157 12171
refl 12147
law 12173
subst 12150 12146 11576 12172 12174
* 12113 5337
spec 12117 5337 12119
* 12121 5337
* 9473 5347
* 1 5347
= 12179 12180
refl 12178
law 12182
subst 12181 12121 12113 12126 12183
= 1 12179
spec 12133 5337 12134
subst 12185 12178 12040 12186 12183
subst 12145 12178 12176 12184 12187
subst 12145 12176 12147 12177 12188
subst 12145 12147 11577 12175 12189
refl 12042
law 12191
subst 12144 12040 11577 12190 12192
subst 12046 12047 11975 12142 12193
* 375 11648
+ 12043 8779
= 12195 12196
* 337 8
+ 8839 8778
= 12198 12199
all 12200
spec 74 234 2973
spec 12201 11574 12202
spec 12197 11583 12203
subst 12039 12042 11975 12194 12204
refl 12036
law 12206
subst 12038 12030 11975 12205 12207
+ 1 12033
= 12034 12209
= 12032 1
* 51 11574
* 51 11583
+ 12212 12213
* 51 11619
* 51 11627
+ 12215 12216
= 12217 1
+ 11574 12213
+ 11619 12216
= 12220 11648
spec 56 11583 2973
refl 12219
law 12223
subst 12221 12213 11583 12222 12224
+ 1 12216
= 12217 12226
spec 56 11574 2973
refl 12214
law 12229
subst 12227 12212 11574 12228 12230
subst 12218 12219 11970 12225 12231
* 51 11648
+ 12215 55
= 12233 12234
* 51 8
+ 238 55
= 12236 12237
all 12238
spec 74 51 2973
spec 12239 11574 12240
spec 12235 11583 12241
subst 12211 12214 11970 12232 12242
refl 12031
law 12244
subst 12210 12029 11970 12243 12245
subst 12035 12036 11976 12208 12246
spec 11112 11970 11113
subst 11974 12031 11976 12247 12248
subst 11974 11976 11605 12028 12249
* 10721 10910
* 10612 10917
= 12252 11110
= 10917 1
* 1 9465
+ 64 12255
* 12256 112
* 5 9467
+ 8795 12258
* 12259 127
= 12260 1
* 64 112
* 12255 112
+ 12262 12263
* 8795 127
* 12258 127
+ 12265 12266
= 12267 1
+ 11574 12263
+ 11619 12266
= 12270 11648
= 12266 1
* 9465 112
* 1 12273
* 9467 127
* 5 12275
= 12276 59
= 12275 1
* 5 8802
* 337 127
* 17 12280
= 12281 70
spec 9459 112 9460
refl 12279
law 12284
subst 12282 8802 10969 12283 12285
spec 9470 112 9471
subst 12278 12279 11582 12286 12287
refl 12274
law 12289
subst 12277 12273 11582 12288 12290
* 12258 1
* 5 9468
= 12292 12293
spec 85 9465 12118
spec 12294 112 12295
subst 12272 12274 11583 12291 12296
refl 12269
law 12298
subst 12271 12263 11583 12297 12299
+ 1 12266
= 12267 12301
* 8795 1
* 5 70
= 12303 12304
spec 85 5 12118
spec 12305 112 12306
refl 12264
law 12308
subst 12302 12262 11574 12307 12309
subst 12268 12269 11970 12300 12310
* 12259 1
+ 12303 12292
= 12312 12313
+ 8797 5
* 12315 1
+ 8861 59
= 12316 12317
all 12318
spec 80 64 2973
spec 12319 12255 12320
spec 12314 112 12321
subst 12261 12264 11970 12311 12322
= 10917 12162
= 10916 1
+ 5 9465
* 12326 1
+ 17 9467
* 12328 5
= 12329 1
+ 59 12115
* 9467 5
+ 69 12332
= 12333 1
+ 64 12115
+ 8795 12332
+ 8795 1
= 12336 12337
= 12332 1
* 5 8805
* 5 337
* 17 12341
= 12342 1
* 64 375
spec 12305 375 12306
* 69 337
= 12346 9445
refl 2361
law 12348
subst 12347 59 64 5978 12349
= 1 12346
spec 8821 1 8822
spec 84 375 12352
subst 12351 2361 12340 12353 12349
subst 12343 2361 12344 12350 12354
subst 12343 12344 12255 12345 12355
* 17 8839
= 12357 70
spec 9459 1 9460
refl 12116
law 12360
subst 12358 8779 8805 12359 12361
spec 9470 1 9471
subst 12339 12116 12340 12362 12363
subst 12339 12340 12255 12356 12364
refl 12335
law 12366
subst 12338 12115 12255 12365 12367
+ 1 12332
= 12333 12369
refl 12331
law 12371
subst 12370 59 64 5978 12372
subst 12334 12335 12256 12368 12373
* 12328 1
+ 70 9468
= 12375 12376
* 135 1
+ 478 59
= 12378 12379
all 12380
spec 80 5 2973
spec 12381 9465 12382
spec 12377 1 12383
subst 12330 12331 12256 12374 12384
= 10916 64
= 9778 1
* 10612 5
* 10675 17
= 12389 1
+ 238 9473
+ 5322 9475
= 12392 1
+ 5 9473
+ 17 9475
= 12395 25
refl 12394
law 12397
subst 12396 9473 9465 9478 12398
+ 1 9475
= 12392 12400
spec 56 5 2973
refl 12391
law 12403
subst 12401 238 5 12402 12404
subst 12393 12394 12326 12399 12405
spec 11146 5 11147
subst 12390 12391 12326 12406 12407
= 9778 5372
refl 377
law 12410
subst 12409 376 10612 10712 12411
subst 12387 12388 12326 12408 12412
refl 10909
law 12414
subst 12386 377 12326 12413 12415
subst 12325 12327 12256 12385 12416
subst 12324 10909 12256 12417 11569
subst 12254 12257 11970 12323 12418
refl 12251
law 12420
subst 12253 10910 11970 12419 12421
* 1 10917
= 10918 12423
refl 10911
law 12425
subst 12424 296 10721 10769 12426
subst 11969 12251 11971 12422 12427
subst 11969 11971 11605 12250 12428
refl 11966
law 12430
subst 11968 10911 11605 12429 12431
+ 1 10918
= 10919 12433
= 10915 1
+ 11585 11588
* 10612 12436
+ 8791 11608
* 10675 12438
= 12439 1
+ 12436 11595
+ 12438 1
+ 8791 11740
= 12442 12443
spec 11960 11588 11961
spec 12444 11595 12445
* 51 12436
* 375 12436
+ 12447 12448
* 51 12438
* 337 12438
+ 12450 12451
= 12452 1
+ 12436 12448
+ 12438 12451
= 12455 12442
= 12451 1
+ 11594 11591
spec 11882 11591 11883
* 375 11585
* 375 11588
+ 12460 12461
* 337 8791
* 337 11608
+ 12463 12464
= 12465 1
+ 11594 12461
+ 11615 12464
= 12468 11880
= 12464 1
* 375 11587
* 1 12471
* 337 11607
* 5 12473
= 12474 59
= 12473 1
* 375 11586
* 5 12477
* 337 11578
* 17 12479
= 12480 70
= 12479 1
* 375 234
* 127 12483
* 337 375
* 234 12485
= 12486 12121
spec 9459 234 9460
refl 12484
law 12489
subst 12487 12483 11578 12488 12490
* 11592 234
* 11613 1
* 234 8778
= 12493 12494
all 12133
spec 86 127 2973
spec 12496 375 12497
spec 12495 234 12498
* 12076 234
* 337 234
* 12501 375
= 12502 8805
spec 9459 127 9460
refl 12500
law 12505
subst 12503 12076 11592 12504 12506
= 1 12502
* 12501 1
* 337 12121
= 12509 12510
spec 9490 127 9491
spec 12511 234 12512
subst 12508 12500 12477 12513 12506
subst 12482 12500 12492 12507 12514
subst 12482 12492 12484 12499 12515
subst 12482 12484 11589 12491 12516
refl 12478
law 12518
subst 12481 12477 11589 12517 12519
* 9465 11586
spec 9470 11586 9471
* 9473 11586
* 9475 11578
* 1 11578
= 12524 12525
refl 12523
law 12527
subst 12526 9473 9465 9478 12528
= 1 12524
spec 9485 11586 9492
subst 12530 12523 12471 12531 12528
subst 12476 12523 12521 12529 12532
subst 12476 12521 12478 12522 12533
subst 12476 12478 11590 12520 12534
refl 12472
law 12536
subst 12475 12471 11590 12535 12537
* 8805 11587
* 12341 1
* 5 8778
= 12540 12541
spec 85 375 12118
spec 12542 11587 12543
* 8779 11587
* 8839 11607
* 1 11607
= 12546 12547
refl 12545
law 12549
subst 12548 8779 8805 12359 12550
= 1 12546
spec 9490 1 9491
spec 8842 11587 12553
subst 12552 12545 12461 12554 12550
subst 12470 12545 12539 12551 12555
subst 12470 12539 12472 12544 12556
subst 12470 12472 11591 12538 12557
refl 12467
law 12559
subst 12469 12461 11591 12558 12560
+ 1 12464
= 12465 12562
= 12463 1
* 375 11584
* 1 12565
* 337 8790
* 5 12567
= 12568 59
= 12567 1
* 5 12076
* 17 12501
= 12572 70
refl 12571
law 12574
subst 12573 12076 11592 12504 12575
* 9465 127
spec 9470 127 9471
* 9473 127
* 9475 234
= 12580 12113
refl 12579
law 12582
subst 12581 9473 9465 9478 12583
= 1 12580
spec 9485 127 9492
subst 12585 12579 12565 12586 12583
subst 12570 12579 12577 12584 12587
subst 12570 12577 12571 12578 12588
subst 12570 12571 11593 12576 12589
refl 12566
law 12591
subst 12569 12565 11593 12590 12592
* 8805 11584
spec 12542 11584 12543
* 8779 11584
* 8839 8790
* 1 8790
= 12597 12598
refl 12596
law 12600
subst 12599 8779 8805 12359 12601
= 1 12597
spec 8842 11584 12553
subst 12603 12596 12460 12604 12601
subst 12564 12596 12594 12602 12605
subst 12564 12594 12566 12595 12606
subst 12564 12566 11594 12593 12607
refl 12462
law 12609
subst 12563 12460 11594 12608 12610
subst 12466 12467 12458 12561 12611
* 337 11666
+ 12463 8778
= 12613 12614
* 298 8
* 298 1
+ 9486 12617
= 12616 12618
all 12619
spec 74 375 2973
spec 12620 11585 12621
spec 12615 11588 12622
subst 12457 12462 12458 12612 12623
subst 12457 12458 11595 12459 12624
refl 12454
law 12626
subst 12456 12448 11595 12625 12627
+ 1 12451
= 12452 12629
= 12450 1
* 51 11585
* 51 11588
+ 12632 12633
* 51 8791
* 51 11608
+ 12635 12636
= 12637 1
+ 11585 12633
+ 8791 12636
= 12640 11666
spec 56 11588 2973
refl 12639
law 12643
subst 12641 12633 11588 12642 12644
+ 1 12636
= 12637 12646
spec 56 11585 2973
refl 12634
law 12649
subst 12647 12632 11585 12648 12650
subst 12638 12639 12436 12645 12651
* 51 11666
+ 12635 55
= 12653 12654
spec 12239 11585 12240
spec 12655 11588 12656
subst 12631 12634 12436 12652 12657
refl 12449
law 12659
subst 12630 12447 12436 12658 12660
subst 12453 12454 12441 12628 12661
spec 11146 12436 11147
subst 12440 12449 12441 12662 12663
subst 12440 12441 11597 12446 12664
* 10612 10907
* 10675 10914
= 12667 11144
= 10914 1
* 1 8812
+ 64 12670
* 12671 127
+ 8795 9441
* 12673 234
= 12674 1
* 64 127
* 12670 127
+ 12676 12677
* 9441 234
+ 8860 12679
= 12680 1
+ 11585 12677
+ 8791 12679
= 12683 11666
= 12679 1
* 8812 127
* 1 12686
* 8814 234
* 5 12688
= 12689 59
= 12688 1
* 234 127
* 5 12692
* 17 12483
= 12694 70
spec 8806 127 8807
refl 12693
law 12697
subst 12695 12692 11586 12696 12698
spec 8817 127 8823
subst 12691 12693 11587 12699 12700
refl 12687
law 12702
subst 12690 12686 11587 12701 12703
* 9441 1
* 5 8815
= 12705 12706
spec 85 8812 12118
spec 12707 127 12708
subst 12685 12687 11588 12704 12709
refl 12682
law 12711
subst 12684 12677 11588 12710 12712
+ 1 12679
= 12680 12714
spec 12305 127 12306
refl 12678
law 12717
subst 12715 12676 11585 12716 12718
subst 12681 12682 12436 12713 12719
* 12673 1
+ 12303 12705
= 12721 12722
spec 12319 12670 12320
spec 12723 127 12724
subst 12675 12678 12436 12720 12725
= 10914 12113
= 10913 1
+ 1 12113
* 5 12729
* 17 12326
= 12731 1
* 5 12113
+ 59 12733
* 17 9465
+ 69 12735
= 12736 1
+ 64 12733
+ 8795 12735
= 12739 12337
= 12735 1
* 64 234
spec 12305 234 12306
= 8783 8805
refl 1539
law 12745
subst 12744 59 64 5978 12746
= 1 8783
spec 84 234 12352
subst 12748 1539 12733 12749 12746
subst 12741 1539 12742 12747 12750
subst 12741 12742 12670 12743 12751
refl 12738
law 12753
subst 12740 12733 12670 12752 12754
+ 1 12735
= 12736 12756
refl 12734
law 12758
subst 12757 59 64 5978 12759
subst 12737 12738 12671 12755 12760
* 112 8
+ 148 478
= 12762 12763
all 12764
spec 74 5 2973
spec 12765 1 12766
spec 72 12113 12767
subst 12732 12734 12671 12761 12768
= 10913 70
= 377 1
* 10721 1
= 12388 1
+ 55 12121
= 12391 1
+ 1 12121
= 12394 8
refl 12776
law 12778
subst 12777 12121 12113 12126 12779
+ 1 9473
= 12391 12781
spec 56 1 2973
refl 12774
law 12784
subst 12782 55 1 12783 12785
subst 12775 12776 12729 12780 12786
spec 11112 1 11113
subst 12773 12774 12729 12787 12788
= 377 64
refl 9775
law 12791
subst 12790 296 10721 10769 12792
subst 12771 12772 12729 12789 12793
refl 10906
law 12795
subst 12770 9775 12729 12794 12796
subst 12728 12730 12671 12769 12797
subst 12727 10906 12671 12798 11316
subst 12669 12672 12436 12726 12799
refl 12666
law 12801
subst 12668 10907 12436 12800 12802
* 1 10914
= 10915 12804
refl 10908
law 12806
subst 12805 376 10612 10712 12807
subst 12435 12666 12437 12803 12808
subst 12435 12437 11597 12665 12809
refl 10912
law 12811
subst 12434 10908 11597 12810 12812
subst 10920 11966 11606 12432 12813
subst 10920 11606 11601 11965 12814
subst 11602 10912 11601 12815 12812
* 5 11578
* 1 12817
+ 12818 12255
+ 12670 12819
+ 64 12820
+ 112 127
* 12821 12822
* 17 11609
* 5 12824
+ 12825 12258
+ 9441 12826
+ 8795 12827
+ 127 234
* 12828 12829
= 12830 1
+ 11574 11585
+ 12832 11635
+ 11619 8791
+ 12834 11640
= 12835 1
+ 12834 1
= 12837 11700
spec 12024 11585 12025
spec 12838 11635 12839
subst 12836 11645 11601 11698 12840
* 64 12822
* 12820 12822
+ 12842 12843
* 8795 12829
* 12827 12829
+ 12845 12846
= 12847 1
+ 12832 12843
+ 12834 12846
= 12850 12837
= 12846 1
+ 11577 11588
+ 12853 11712
+ 11621 11608
+ 12855 11717
= 12856 1
+ 12855 1
= 12858 11766
* 112 11613
* 17 12860
+ 12861 5
+ 12862 1
+ 12861 8
= 12863 12864
all 12865
spec 23 11577 2973
spec 12866 11588 12867
spec 12859 11712 12868
subst 12857 11729 11635 11764 12869
* 12670 12822
* 12819 12822
+ 12871 12872
* 9441 12829
* 12826 12829
+ 12874 12875
= 12876 1
+ 12853 12872
+ 12855 12875
= 12879 12858
= 12875 1
+ 11581 11591
+ 12882 11786
+ 11624 11612
+ 12884 11791
= 12885 1
+ 12884 1
= 12887 11834
* 234 11818
* 112 12889
* 17 12890
+ 12891 5
+ 12892 1
+ 12891 8
= 12893 12894
all 12895
spec 23 11581 2973
spec 12896 11591 12897
spec 12888 11786 12898
subst 12886 11810 11712 11832 12899
* 12818 12822
* 12255 12822
+ 12901 12902
* 12825 12829
* 12258 12829
+ 12904 12905
= 12906 1
+ 12882 12902
+ 12884 12905
= 12909 12887
= 12905 1
* 12255 127
+ 12263 12912
* 12258 234
+ 12266 12914
= 12915 1
+ 11583 12912
+ 11627 12914
= 12918 11664
= 12914 1
* 1 12577
* 9467 234
* 5 12922
= 12923 59
= 12922 1
subst 12925 12571 11593 12576 12578
refl 12921
law 12927
subst 12924 12577 11593 12926 12928
spec 12294 127 12295
subst 12920 12921 11594 12929 12930
refl 12917
law 12932
subst 12919 12912 11594 12931 12933
+ 1 12914
= 12915 12935
refl 12913
law 12937
subst 12936 12263 11583 12297 12938
subst 12916 12917 11786 12934 12939
* 12258 128
+ 12266 12292
= 12941 12942
* 112 298
* 17 12944
* 12945 8
* 12945 5
* 12945 1
+ 12947 12948
= 12946 12949
all 12950
spec 74 12255 2973
spec 12951 112 12952
spec 12943 127 12953
subst 12911 12913 11786 12940 12954
refl 12908
law 12956
subst 12910 12902 11786 12955 12957
+ 1 12905
= 12906 12959
= 12904 1
* 12818 112
* 12818 127
+ 12962 12963
* 12825 127
* 12825 234
+ 12965 12966
= 12967 1
+ 11581 12963
+ 11624 12966
= 12970 11662
= 12966 1
* 12817 127
* 1 12973
* 12824 234
* 5 12975
= 12976 59
= 12975 1
* 11578 127
* 5 12979
* 11609 234
* 17 12981
= 12982 70
= 12981 1
* 234 11592
* 375 11613
= 12986 1
* 11586 375
* 11578 1
* 234 8779
= 12989 12990
spec 12496 234 12497
spec 12991 375 12992
* 12692 375
* 12483 337
= 12995 9445
refl 12994
law 12997
subst 12996 12692 11586 12696 12998
= 1 12995
* 12483 1
* 375 12121
= 13001 13002
spec 8843 127 8844
spec 13003 375 13004
subst 13000 12994 12985 13005 12998
subst 12987 12994 12988 12999 13006
subst 12987 12988 11589 12993 13007
* 234 12076
* 375 12501
= 13010 8779
refl 13009
law 13012
subst 13011 12076 11592 12504 13013
* 11609 1
* 375 8778
= 13015 13016
spec 8843 375 8844
spec 13017 127 13018
subst 12984 13009 12985 13014 13019
subst 12984 12985 11589 13008 13020
refl 12980
law 13022
subst 12983 12979 11589 13021 13023
* 12824 1
* 17 13015
= 13025 13026
spec 8821 11578 8822
spec 13027 127 13028
subst 12978 12980 11590 13024 13029
refl 12974
law 13031
subst 12977 12973 11590 13030 13032
* 12825 1
* 5 13025
= 13034 13035
spec 85 12817 12118
spec 13036 127 13037
subst 12972 12974 11591 13033 13038
refl 12969
law 13040
subst 12971 12963 11591 13039 13041
+ 1 12966
= 12967 13043
= 12965 1
* 12817 112
* 1 13046
* 12824 127
* 5 13048
= 13049 59
= 13048 1
* 11578 112
* 5 13052
* 11609 127
* 17 13054
= 13055 70
= 13054 1
* 234 8802
* 375 12280
= 13059 8779
refl 13058
law 13061
subst 13060 8802 10969 12283 13062
spec 13017 112 13018
subst 13057 13058 12057 13063 13064
subst 13057 12057 11579 12091 13065
refl 13053
law 13067
subst 13056 13052 11579 13066 13068
spec 13027 112 13028
subst 13051 13053 11580 13069 13070
refl 13047
law 13072
subst 13050 13046 11580 13071 13073
spec 13036 112 13037
subst 13045 13047 11581 13074 13075
refl 12964
law 13077
subst 13044 12962 11581 13076 13078
subst 12968 12969 12882 13042 13079
* 12825 128
+ 12965 13034
= 13081 13082
* 112 11818
* 17 13084
* 13085 8
* 13085 5
* 13085 1
+ 13087 13088
= 13086 13089
all 13090
spec 74 12818 2973
spec 13091 112 13092
spec 13083 127 13093
subst 12961 12964 12882 13080 13094
refl 12903
law 13096
subst 12960 12901 12882 13095 13097
subst 12907 12908 12883 12958 13098
* 12826 1
+ 13034 12292
= 13100 13101
+ 13085 5
* 13103 1
+ 13088 59
= 13104 13105
all 13106
spec 80 12818 2973
spec 13107 12255 13108
spec 13102 12822 13109
subst 12881 12903 12883 13099 13110
subst 12881 12883 11712 12900 13111
refl 12878
law 13113
subst 12880 12872 11712 13112 13114
+ 1 12875
= 12876 13116
= 12874 1
* 12670 112
+ 13119 12677
* 9441 127
+ 13121 12679
= 13122 1
+ 11577 12677
+ 11621 12679
= 13125 11655
refl 13124
law 13127
subst 13126 12677 11588 12710 13128
= 13122 12714
= 13121 1
* 1 12158
* 8814 127
* 5 13133
= 13134 59
= 13133 1
subst 13136 12152 11576 12157 12159
refl 13132
law 13138
subst 13135 12158 11576 13137 13139
spec 12707 112 12708
subst 13131 13132 11577 13140 13141
refl 13120
law 13143
subst 13130 13119 11577 13142 13144
subst 13123 13124 12853 13129 13145
* 9441 128
+ 13121 12705
= 13147 13148
* 17 11037
* 13150 8
* 13150 5
* 13150 1
+ 13152 13153
= 13151 13154
all 13155
spec 74 12670 2973
spec 13156 112 13157
spec 13149 127 13158
subst 13118 13120 12853 13146 13159
refl 12873
law 13161
subst 13117 12871 12853 13160 13162
subst 12877 12878 12854 13115 13163
* 12827 1
+ 12705 13100
= 13165 13166
+ 13150 5
* 13168 1
+ 13153 59
= 13169 13170
all 13171
spec 80 12670 2973
spec 13172 12819 13173
spec 13167 12822 13174
subst 12852 12873 12854 13164 13175
subst 12852 12854 11635 12870 13176
refl 12849
law 13178
subst 12851 12843 11635 13177 13179
+ 1 12846
= 12847 13181
= 12845 1
+ 12262 12676
+ 12265 8860
= 13185 1
+ 11574 12676
+ 11619 8860
= 13188 11648
refl 13187
law 13190
subst 13189 12676 11585 12716 13191
+ 1 8860
= 13185 13193
refl 13184
law 13195
subst 13194 12262 11574 12307 13196
subst 13186 13187 12832 13192 13197
* 8795 128
+ 12265 12303
= 13199 13200
* 8797 8
* 8797 5
+ 13203 8861
= 13202 13204
all 13205
spec 74 64 2973
spec 13206 112 13207
spec 13201 127 13208
subst 13183 13184 12832 13198 13209
refl 12844
law 13211
subst 13182 12842 12832 13210 13212
subst 12848 12849 12833 13180 13213
* 12828 1
+ 12303 13165
= 13215 13216
spec 12319 12820 12320
spec 13217 12822 13218
subst 12831 12844 12833 13214 13219
subst 12831 12833 11601 12841 13220
* 12821 233
* 12828 1686
= 13223 13215
+ 1 234
= 2150 13225
spec 15 127 2973
spec 13226 112 13227
refl 13222
law 13229
subst 13224 233 12822 13228 13230
* 1 1686
= 10904 13232
= 10903 1
* 12326 12729
* 12328 12326
= 13236 1
+ 12671 12819
+ 12673 1
+ 9441 1
+ 8795 13240
= 13239 13241
+ 12315 1
+ 8797 8
= 13243 13244
all 13245
spec 23 64 2973
spec 13246 12670 13247
spec 13242 12819 13248
* 9465 12729
+ 12730 13250
* 9467 12326
+ 12731 13252
= 13253 1
+ 12671 13250
+ 12673 13252
= 13256 13239
= 13252 1
+ 12255 12818
+ 12258 1
+ 1 12258
= 13260 13261
spec 15 12255 2973
spec 13262 12818 13263
* 9465 12113
+ 12115 13265
* 9467 9465
+ 12332 13267
= 13268 1
+ 12255 13265
+ 12258 13267
= 13271 13260
= 13267 1
* 5 12525
* 5 11609
* 17 13275
= 13276 1
* 64 11578
spec 12305 11578 12306
* 59 11578
* 69 11609
* 1 11609
= 13281 13282
refl 13280
law 13284
subst 13283 59 64 5978 13285
= 1 13281
spec 84 11578 12352
subst 13287 13280 13274 13288 13285
subst 13277 13280 13278 13286 13289
subst 13277 13278 12818 13279 13290
* 375 12113
* 5 13292
* 337 9465
* 17 13294
= 13295 70
= 13294 1
* 1 12483
* 5 12485
= 13299 59
refl 13298
law 13301
subst 13300 12483 11578 12488 13302
* 8805 234
spec 12542 234 12543
* 8779 234
* 8839 375
= 13307 8805
refl 13306
law 13309
subst 13308 8779 8805 12359 13310
= 1 13307
spec 8842 234 12553
subst 13312 13306 13292 13313 13310
subst 13297 13306 13304 13311 13314
subst 13297 13304 13298 13305 13315
subst 13297 13298 12525 13303 13316
refl 13293
law 13318
subst 13296 13292 12525 13317 13319
spec 9470 12113 9471
subst 13273 13293 13274 13320 13321
subst 13273 13274 12818 13291 13322
refl 13270
law 13324
subst 13272 13265 12818 13323 13325
+ 1 13267
= 13268 13327
refl 13266
law 13329
subst 13328 12115 12255 12365 13330
subst 13269 13270 13259 13326 13331
* 9467 8
+ 12332 9468
= 13333 13334
* 12944 8
* 12944 5
* 12944 1
+ 13337 13338
= 13336 13339
all 13340
spec 74 9465 2973
spec 13341 1 13342
spec 13335 12113 13343
subst 13258 13266 13259 13332 13344
subst 13258 13259 12819 13264 13345
refl 13255
law 13347
subst 13257 13250 12819 13346 13348
+ 1 13252
= 13253 13350
refl 13251
law 13352
subst 13351 12730 12671 12769 13353
subst 13254 13255 13238 13349 13354
spec 12377 12729 12383
subst 13237 13251 13238 13355 13356
subst 13237 13238 12821 13249 13357
* 12326 9775
* 12328 377
= 13360 12375
refl 13359
law 13362
subst 13361 9775 12729 12794 13363
* 1 377
= 10903 13365
refl 9776
law 13367
subst 13366 377 12326 12413 13368
subst 13234 13359 13235 13364 13369
subst 13234 13235 12821 13358 13370
refl 9777
law 13372
subst 13233 9776 12821 13371 13373
subst 10905 13222 12823 13231 13374
subst 10905 12823 11601 13221 13375
subst 10905 11601 10912 12816 13376
subst 10905 10912 9778 11573 13377
mp 9779 10902 13378
mp 9774 2973 13379
intro 13380
gen 13381
mp 8730 8731 13382
intro 13383
dne 13384
mp 9743 2973 13385
intro 13386
gen 13387
mp 8730 8731 13388
intro 13389
dne 13390
mp 9711 2973 13391
intro 13392
gen 13393
mp 8730 8731 13394
intro 13395
dne 13396
intro 13397
intro 13398
intro 13399
gen 13400
gen 13401
gen 13402
gen 13403
gen 13404
mp 1724 9686 13405
intro 13406
mp 1211 2973 2973
intro 13408
intro 13409
mp 1213 2973 13410
intro 13411
dne 13412
spec 1106 112 2973
mp 1034 13414 2973
intro 13415
mp 1108 13413 13416
= 5984 112
= 8788 127
* 4151 337
= 13420 234
* 12692 298
= 13422 375
* 12483 327
= 13424 1
= 1 337
= 5206 1122
imp 13427 89
all 13428
imp 13429 89
+ 1127 327
= 17 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13430 13436
imp 13437 89
imp 13438 89
imp 1118 13439
imp 13440 89
imp 13441 89
imp 252 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
= 5532 3580
imp 13451 89
all 13452
imp 13453 89
+ 3585 253
= 17 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13454 13460
imp 13461 89
imp 13462 89
imp 3577 13463
imp 13464 89
imp 13465 89
imp 252 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
= 374 3580
imp 13475 89
all 13476
imp 13477 89
+ 3585 112
= 17 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13478 13484
imp 13485 89
imp 13486 89
imp 3577 13487
imp 13488 89
imp 13489 89
imp 252 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
= 337 1
imp 13498 13499
imp 13474 13500
= 374 3764
imp 13502 89
all 13503
imp 13504 89
+ 3769 112
= 17 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
imp 13513 89
imp 3761 13514
imp 13515 89
imp 13516 89
imp 252 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 104
imp 3789 13526
all 13527
spec 1441 253 2973
spec 13528 375 13529
spec 13501 17 13530
mp 13450 13531 2973
mp 1147 13532 2973
refl 375
law 13534
subst 13426 375 17 13533 13535
* 12113 327
= 13537 112
= 1 375
= 5105 1159
imp 13540 89
all 13541
imp 13542 89
+ 1164 298
= 17 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13543 13549
imp 13550 89
imp 13551 89
imp 1155 13552
imp 13553 89
imp 13554 89
imp 252 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
= 374 1122
imp 13564 89
all 13565
imp 13566 89
+ 1127 112
= 17 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13575 89
imp 1118 13576
imp 13577 89
imp 13578 89
imp 252 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
= 375 1
imp 13587 13588
imp 13450 13589
imp 13498 104
imp 3605 13591
all 13592
spec 1441 327 2973
spec 13593 234 13594
spec 13590 5 13595
mp 13563 13596 2973
mp 1184 13597 2973
refl 234
law 13599
subst 13539 234 5 13598 13600
* 70 327
= 13602 112
= 1097 1513
imp 13604 89
all 13605
imp 13606 89
+ 1518 337
= 17 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 13607 13613
imp 13614 89
imp 13615 89
imp 1510 13616
imp 13617 89
imp 13618 89
imp 252 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
= 5105 1478
imp 13628 89
all 13629
imp 13630 89
+ 1483 298
= 17 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13631 13637
imp 13638 89
imp 13639 89
imp 1475 13640
imp 13641 89
imp 13642 89
imp 252 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 10806 4150
imp 13651 13652
= 374 1159
imp 13654 89
all 13655
imp 13656 89
+ 1164 112
= 17 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
imp 13665 89
imp 1155 13666
imp 13667 89
imp 13668 89
imp 252 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 104
imp 1184 13678
all 13679
spec 1441 337 2973
spec 13680 127 13681
spec 13653 1 13682
mp 13627 13683 2973
imp 734 292
all 13685
all 13686
* 373 5
s 13688
= 336 13689
imp 13690 89
all 13691
imp 13692 89
* 1 13689
+ 13694 127
= 17 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 13693 13700
imp 13701 89
imp 13702 89
imp 13687 13703
imp 13704 89
imp 13705 89
imp 252 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
+ 327 337
= 1109 13715
+ 1 127
+ 1 298
= 13717 13718
= 127 298
imp 13719 13720
= 13225 13
= 234 5
imp 13722 13723
all 13724
spec 46 112 2973
spec 13725 337 13726
spec 13721 327 13727
= 3639 1
+ 253 298
= 1 13730
refl 13715
law 13732
subst 13731 13715 253 2973 13733
subst 13729 253 13715 13734 2973
mp 13716 13728 13735
subst 13714 112 337 13736 2973
mp 4228 13684 13737
subst 5965 127 1 13738 5967
subst 13603 1 127 13739 2973
subst 13538 5 234 13601 13740
subst 13425 17 375 13536 13741
intro 13742
mp 1186 2973 2973
intro 13744
intro 13745
mp 1188 2973 13746
intro 13747
dne 13748
mp 1186 13743 13749
intro 13750
mp 403 2973 2973
intro 13752
intro 13753
mp 1188 2973 13754
intro 13755
dne 13756
mp 403 13751 13757
intro 13758
mp 1189 2973 2973
intro 13760
intro 13761
mp 1191 2973 13762
intro 13763
dne 13764
mp 1189 13759 13765
intro 13766
mp 1184 2973 2973
intro 13768
intro 13769
mp 1191 2973 13770
intro 13771
dne 13772
mp 1184 13767 13773
intro 13774
mp 1192 2973 2973
intro 13776
intro 13777
mp 1194 2973 13778
intro 13779
dne 13780
mp 1192 13775 13781
intro 13782
mp 1147 2973 2973
intro 13784
intro 13785
mp 1194 2973 13786
intro 13787
dne 13788
mp 1147 13783 13789
intro 13790
mp 1195 2973 2973
intro 13792
intro 13793
mp 1197 2973 13794
intro 13795
dne 13796
mp 1195 13791 13797
intro 13798
mp 1110 2973 2973
intro 13800
intro 13801
mp 1197 2973 13802
intro 13803
dne 13804
mp 1110 13799 13805
intro 13806
mp 1198 13807 2973
mp 13423 2973 13808
intro 13809
gen 13810
mp 1200 2973 13811
intro 13812
dne 13813
mp 13421 2973 13814
intro 13815
gen 13816
mp 1203 2973 13817
intro 13818
dne 13819
mp 13419 2973 13820
intro 13821
gen 13822
mp 1206 2973 13823
intro 13824
dne 13825
mp 13418 2973 13826
intro 13827
gen 13828
mp 1209 13417 13829
intro 13830
dne 13831
intro 13832
intro 13833
intro 13834
intro 13835
intro 13836
gen 13837
gen 13838
gen 13839
gen 13840
gen 13841
gen 13842
gen 13843
mp 1454 13407 13844
intro 13845
= 336 9595
imp 13847 89
all 13848
imp 13849 89
+ 9600 127
= 17 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13850 13856
imp 13857 89
imp 13858 89
imp 9593 13859
imp 13860 89
imp 13861 89
imp 252 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 9620 104
imp 13870 13871
all 13872
all 13873
imp 1441 13874
all 13875
imp 1341 104
imp 1282 13877
all 13878
all 13879
ind 1441
spec 1343 5 2973
mp 1282 13882 2973
subst 4202 51 1 9581 13883
intro 13884
intro 13885
gen 13886
gen 13887
mp 13880 13881 13888
= 17 527
imp 13890 89
imp 403 13891
imp 13892 89
imp 13893 89
all 13894
= 169 299
imp 13896 89
all 13897
imp 13898 89
imp 13899 292
all 13900
all 13901
* 6772 5
s 13903
= 374 13904
imp 13905 89
all 13906
imp 13907 89
* 1 13904
+ 13909 112
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13908 13915
imp 13916 89
imp 13917 89
imp 13902 13918
imp 13919 89
imp 13920 89
imp 252 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
= 5 789
imp 13930 89
imp 5422 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13929 13936
spec 1412 17 2973
spec 13937 5 13938
mp 13870 13939 2973
= 17 789
imp 13941 89
imp 5422 13942
imp 13943 89
imp 13944 89
all 13945
= 336 13904
imp 13947 89
all 13948
imp 13949 89
+ 13909 127
= 17 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13950 13956
imp 13957 89
imp 13958 89
imp 13902 13959
imp 13960 89
imp 13961 89
imp 252 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
= 169 1043
imp 13971 89
all 13972
imp 13973 89
imp 13974 292
all 13975
all 13976
* 7130 5
s 13978
= 374 13979
imp 13980 89
all 13981
imp 13982 89
* 1 13979
+ 13984 112
= 17 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13983 13990
imp 13991 89
imp 13992 89
imp 13977 13993
imp 13994 89
imp 13995 89
imp 252 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
= 5 9775
imp 14005 89
imp 6132 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14004 14011
spec 1412 112 2973
spec 14012 5 14013
mp 13970 14014 2973
= 10922 1
mp 13941 2973 2973
intro 14017
intro 14018
mp 13943 2973 14019
intro 14020
dne 14021
subst 5958 17 789 14022 5960
= 10922 9775
imp 6132 4202
imp 326 14025
imp 4201 104
imp 1820 14027
all 14028
spec 14029 5 2973
spec 14026 1 14030
= 112 786
imp 14032 89
imp 365 14033
intro 3504
intro 14035
mp 14034 2973 14036
intro 14037
dne 14038
mp 365 14031 14039
mp 5422 2973 2973
intro 14041
intro 14042
mp 13943 2973 14043
intro 14044
dne 14045
mp 5422 14040 14046
refl 786
law 14048
subst 14024 5 1 14047 14049
subst 14016 789 17 14023 14050
mp 14032 2973 2973
intro 14052
intro 14053
mp 14034 2973 14054
intro 14055
dne 14056
subst 8787 786 17 14051 14057
mp 7481 2973 14058
intro 14059
gen 14060
mp 13946 14015 14061
intro 14062
dne 14063
mp 37 2973 14064
intro 14065
gen 14066
mp 13895 13940 14067
intro 14068
dne 14069
intro 14070
intro 14071
gen 14072
gen 14073
intro 14074
gen 14075
mp 13876 13889 14076
mp 1442 13846 14077
intro 14078
imp 13895 89
= 112 789
imp 14081 89
imp 5422 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
s 10922
= 7 14088
imp 14089 89
all 14090
imp 14091 89
* 1 14088
+ 14093 5
= 112 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14092 14099
imp 14100 89
imp 14101 89
all 14102
= 234 265
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 263 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
all 14113
spec 559 5 2973
spec 14114 1 14115
spec 557 112 14116
= 127 9775
imp 14118 89
imp 6132 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
spec 14122 1 2973
= 127 245
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 243 14130
imp 14131 89
= 375 265
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 263 14137
imp 14138 89
= 375 284
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 282 14144
imp 14145 89
imp 14139 14146
imp 369 14147
all 14148
all 14149
= 169 378
imp 14151 89
all 14152
imp 14153 89
+ 383 17
= 127 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14154 14160
imp 14161 89
imp 14162 89
imp 14150 14163
imp 14164 89
imp 14165 89
imp 14132 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
spec 5420 17 2973
s 5322
= 237 14173
imp 14174 89
all 14175
imp 14176 89
* 1 14173
+ 14178 51
= 112 14179
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14177 14184
imp 14185 89
* 276 127
s 14187
= 275 14188
imp 14189 89
all 14190
imp 14191 89
* 1 14188
+ 14193 273
= 234 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14192 14199
imp 14200 89
imp 962 14201
imp 1372 14202
all 14203
all 14204
imp 14205 14102
imp 14206 89
imp 14207 89
imp 14186 14208
imp 14209 89
spec 14169 5 2973
mp 14186 2973 2973
= 7 607
imp 14213 89
all 14214
imp 14215 89
* 1 607
+ 14217 5
= 375 14218
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 14216 14223
imp 14224 89
+ 13689 1
* 6439 234
s 14227
= 14226 14228
imp 14229 89
all 14230
imp 14231 89
* 1 14228
+ 14233 13688
= 375 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14232 14239
imp 14240 89
imp 14225 14241
imp 7276 14242
* 276 375
s 14244
= 275 14245
imp 14246 89
all 14247
imp 14248 89
* 1 14245
+ 14250 273
= 337 14251
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 14249 14256
imp 14257 89
imp 749 14258
imp 13974 14259
all 14260
spec 14261 5 2973
spec 14243 1 14262
= 2459 338
imp 14264 89
all 14265
imp 14266 89
= 374 5
imp 14268 89
all 14269
imp 14270 89
imp 3567 14271
imp 7243 14272
imp 108 7489
imp 6674 14274
all 14275
spec 125 6 2973
spec 14276 375 14277
spec 14273 376 14278
mp 1372 14279 2973
spec 102 375 2973
mp 14267 14280 14281
mp 9590 14263 14282
mp 962 14283 2973
intro 14284
intro 14285
gen 14286
gen 14287
mp 14205 2973 14288
mp 14101 14289 2973
intro 14290
mp 14207 14212 14291
intro 14292
mp 14210 14211 14293
intro 14294
mp 14171 14172 14295
intro 14296
mp 5422 2973 14297
+ 1377 1
* 1643 17
s 14300
= 14299 14301
imp 14302 89
all 14303
imp 14304 89
* 1 14301
+ 14306 1376
= 112 14307
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 14305 14312
imp 14313 89
= 336 14301
imp 14315 89
all 14316
imp 14317 89
+ 14306 127
= 112 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14318 14324
imp 14325 89
* 6772 112
s 14327
= 297 14328
imp 14329 89
all 14330
imp 14331 89
* 1 14328
+ 14333 234
= 127 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14332 14339
imp 14340 89
= 7 14328
imp 14342 89
all 14343
imp 14344 89
+ 14333 5
= 127 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14345 14351
imp 14352 89
imp 14353 8787
imp 14341 14354
* 7130 127
s 14356
= 169 14357
imp 14358 89
all 14359
imp 14360 89
* 1 14357
+ 14362 17
= 234 14363
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
imp 14361 14368
imp 14369 89
= 7 14357
imp 14371 89
all 14372
imp 14373 89
+ 14362 5
= 234 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 14374 14380
imp 14381 89
imp 14382 104
imp 14370 14383
all 14384
= 169 607
imp 14386 89
all 14387
imp 14388 89
+ 14217 17
= 375 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14389 14395
imp 14396 89
imp 14225 104
imp 14397 14398
all 14399
all 14400
= 337 685
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 683 14406
imp 14407 89
= 337 835
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 834 14413
imp 14414 89
imp 14415 104
imp 14408 14416
all 14417
all 14418
all 14419
spec 848 17 2973
spec 14420 5 14421
spec 14401 335 14422
spec 14385 112 14423
spec 14355 789 14424
mp 14326 14425 2973
= 297 296
imp 14427 89
all 14428
imp 14429 89
= 2144 376
imp 14431 89
all 14432
imp 14433 89
s 10925
= 7 14435
imp 14436 89
all 14437
imp 14438 89
* 1 14435
+ 14440 5
= 127 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 14439 14446
imp 14447 89
+ 378 1
= 14449 14328
imp 14450 89
all 14451
imp 14452 89
+ 14333 377
= 127 14454
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 14453 14459
imp 14460 89
imp 14448 14461
imp 14434 14462
imp 9590 14202
all 14464
spec 14465 127 2973
spec 14463 1 14466
spec 92 335 2973
mp 14430 14467 14468
mp 14101 14469 2973
mp 14314 14426 14470
mp 14081 14298 14471
intro 14472
mp 14084 14125 14473
intro 14474
mp 14124 2973 14475
intro 14476
gen 14477
mp 14103 14117 14478
intro 14479
dne 14480
intro 14481
mp 1356 2973 2973
intro 14483
intro 14484
mp 1358 2973 14485
intro 14486
dne 14487
mp 1356 14482 14488
intro 14489
mp 994 2973 2973
intro 14491
intro 14492
mp 1358 2973 14493
intro 14494
dne 14495
mp 994 14490 14496
intro 14497
mp 1359 2973 2973
intro 14499
intro 14500
mp 1361 2973 14501
intro 14502
dne 14503
mp 1359 14498 14504
intro 14505
mp 252 2973 2973
intro 14507
intro 14508
mp 1361 2973 14509
intro 14510
dne 14511
mp 252 14506 14512
intro 14513
mp 1362 14514 2973
mp 14087 2973 14515
intro 14516
gen 14517
mp 1364 2973 14518
intro 14519
dne 14520
mp 14080 2973 14521
intro 14522
gen 14523
mp 1367 2973 14524
intro 14525
dne 14526
intro 14527
gen 14528
gen 14529
mp 1413 14079 14530
intro 14531
= 5 51
= 17 51
= 336 14173
imp 14535 89
all 14536
imp 14537 89
+ 14178 127
= 112 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14538 14544
imp 14545 89
= 7 14173
imp 14547 89
all 14548
imp 14549 89
+ 14178 5
= 112 14551
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 14550 14556
imp 14557 89
imp 14558 4465
imp 14546 14559
s 5297
= 169 14561
imp 14562 89
all 14563
imp 14564 89
* 1 14561
+ 14566 17
= 127 14567
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14565 14572
imp 14573 89
= 7 14561
imp 14575 89
all 14576
imp 14577 89
+ 14566 5
= 127 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14578 14584
imp 14585 89
imp 14586 104
imp 14574 14587
all 14588
= 375 685
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 683 14594
imp 14595 89
= 375 835
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 834 14601
imp 14602 89
imp 14603 104
imp 14596 14604
all 14605
all 14606
all 14607
spec 848 5 2973
spec 14608 1 14609
spec 846 0 14610
spec 14589 17 14611
spec 14560 51 14612
mp 1329 14613 2973
mp 252 14614 2973
intro 14615
mp 1329 2973 2973
intro 14617
intro 14618
mp 1331 2973 14619
intro 14620
dne 14621
mp 1329 14616 14622
intro 14623
mp 443 2973 2973
intro 14625
intro 14626
mp 1331 2973 14627
intro 14628
dne 14629
mp 443 14624 14630
intro 14631
mp 1332 2973 2973
intro 14633
intro 14634
mp 1334 2973 14635
intro 14636
dne 14637
mp 1332 14632 14638
intro 14639
mp 1334 2973 14509
intro 14641
dne 14642
mp 252 14640 14643
intro 14644
mp 1335 14645 2973
mp 14534 2973 14646
intro 14647
gen 14648
mp 1337 2973 14649
intro 14650
dne 14651
mp 14533 2973 14652
intro 14653
gen 14654
mp 1340 2973 14655
intro 14656
dne 14657
intro 14658
gen 14659
mp 1344 14532 14660
intro 14661
imp 204 89
spec 780 1 2973
spec 779 5 14664
mp 14663 14665 2973
mp 186 2973 14666
intro 14667
dne 14668
intro 14669
gen 14670
gen 14671
mp 1317 14662 14672
intro 14673
imp 440 1231
= 2 17
imp 14676 89
all 14677
imp 14678 89
= 1233 234
imp 326 1291
imp 14681 89
imp 14682 89
imp 14680 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14679 14697
imp 14698 89
imp 14675 14699
imp 14700 89
* 55 51
= 14702 1
+ 0 5
= 14704 5
+ 0 17
= 14706 17
= 14702 5
= 374 0
imp 14709 89
all 14710
imp 14711 89
imp 14712 1231
= 2 112
imp 14714 89
all 14715
imp 14716 89
= 1233 375
imp 1070 1291
imp 14719 89
imp 14720 89
imp 14718 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14717 14735
imp 14736 89
imp 14713 14737
imp 14738 89
imp 14708 14739
imp 1402 14740
imp 455 14741
imp 1437 14742
imp 14707 14743
= 1233 112
= 336 0
imp 14746 89
all 14747
imp 14748 89
imp 14749 1231
= 2 127
imp 14751 89
all 14752
imp 14753 89
= 1233 337
imp 1796 1291
imp 14756 89
imp 14757 89
imp 14755 14758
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
imp 14754 14772
imp 14773 89
imp 14750 14774
imp 14775 89
imp 1284 14776
imp 403 14777
imp 1282 14778
imp 8505 14779
imp 14745 14780
all 14781
+ 0 127
= 14783 127
= 297 0
imp 14785 89
all 14786
imp 14787 89
imp 14788 1231
= 1233 298
imp 1503 1291
imp 14791 89
imp 14792 89
imp 14790 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 5940 14807
imp 14808 89
imp 14789 14809
imp 14810 89
imp 1284 14811
imp 5422 14812
imp 1282 14813
imp 1258 14814
imp 14784 14815
all 14816
all 14817
= 2144 0
imp 14819 89
all 14820
imp 14821 89
imp 14822 1231
= 2 375
imp 14824 89
all 14825
imp 14826 89
= 1233 327
imp 2180 1291
imp 14829 89
imp 14830 89
imp 14828 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14827 14845
imp 14846 89
imp 14823 14847
imp 14848 89
imp 1284 14849
imp 403 14850
imp 1282 14851
imp 326 14852
imp 14680 14853
all 14854
all 14855
all 14856
= 1097 0
imp 14858 89
all 14859
imp 14860 89
imp 14861 1102
= 2 337
imp 14863 89
all 14864
imp 14865 89
= 1233 253
imp 1282 1190
imp 14868 89
imp 14869 89
imp 1147 14870
imp 14871 89
imp 14872 89
imp 14867 14873
imp 14874 89
imp 14875 89
all 14876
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
imp 14866 14887
imp 14888 89
imp 14862 14889
imp 14890 89
imp 1096 14891
imp 403 14892
imp 1282 14893
imp 1070 14894
imp 14718 14895
all 14896
all 14897
all 14898
all 14899
spec 8696 0 8697
spec 14900 51 14901
spec 14857 5 14902
spec 14818 1 14903
spec 14782 51 14904
spec 14744 1 14905
spec 3 5 2973
mp 14705 14906 14907
mp 987 14908 2973
mp 455 14909 2973
mp 987 14910 2973
* 238 51
= 14912 1
= 14912 52
refl 14702
law 14915
subst 14914 55 1 12783 14916
subst 14913 52 1 8713 14917
mp 14703 14911 14918
mp 14701 2973 14919
intro 14920
gen 14921
mp 1030 8434 14922
intro 14923
dne 14924
gen 14925
mp 1313 14674 14926
intro 14927
spec 181 375 2973
= 5105 5
imp 14930 89
all 14931
imp 14932 89
imp 2463 14933
imp 5109 14934
= 5206 17
imp 14936 89
all 14937
imp 14938 89
= 5206 5
imp 14940 89
all 14941
imp 14942 89
imp 108 14943
imp 14939 14944
all 14945
spec 125 376 2973
spec 14946 234 14947
spec 14935 375 14948
mp 1101 14949 2973
mp 1108 14950 13416
mp 8616 14929 14951
intro 14952
dne 14953
intro 14954
mp 1103 2973 14955
imp 4201 4247
imp 14957 89
imp 14958 89
imp 2204 14959
imp 14960 89
imp 14961 89
imp 2180 14962
imp 14963 89
imp 14964 89
imp 6173 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
spec 1208 112 2973
imp 6133 89
imp 6132 14978
imp 14979 89
imp 14980 89
imp 1538 14981
imp 14982 89
imp 14983 89
imp 6108 14984
imp 14985 89
imp 14986 89
imp 6084 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
spec 14974 17 2973
imp 6045 89
imp 5422 14997
imp 14998 89
imp 14999 89
imp 1070 15000
imp 15001 89
imp 15002 89
imp 6043 15003
imp 15004 89
imp 15005 89
imp 6019 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
spec 14993 5 2973
spec 15009 1 2973
mp 1034 2973 2973
mp 1070 2973 2973
mp 1096 13752 2973
intro 15016
mp 1617 4386 15017
intro 15018
mp 1734 15015 15019
intro 15020
mp 1737 15014 15021
intro 15022
mp 1740 15013 15023
intro 15024
mp 15011 15012 15025
intro 15026
mp 14995 14996 15027
intro 15028
mp 14976 14977 15029
intro 15030
intro 15031
mp 1211 14956 15032
intro 15033
intro 15034
intro 15035
intro 15036
intro 15037
intro 15038
gen 15039
gen 15040
gen 15041
gen 15042
gen 15043
gen 15044
gen 15045
mp 1226 14928 15046
intro 15047
imp 1368 89
all 15049
imp 15050 89
imp 1031 15051
all 15052
imp 1341 89
all 15054
imp 15055 89
ind 1031
spec 15054 51 2973
mp 455 15058 2973
intro 15059
mp 15056 15057 15060
imp 9620 89
all 15062
imp 15063 89
spec 15062 58 2973
* 296 112
s 15066
+ 15067 1
= 15068 9595
imp 15069 89
all 15070
imp 15071 89
+ 9600 15066
= 17 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15072 15078
imp 15079 89
imp 15080 89
imp 9593 15081
imp 15082 89
imp 15083 89
imp 252 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 1402 15092
spec 1027 5 2973
spec 15093 1 15094
mp 987 15095 2973
mp 1025 15065 15096
intro 15097
mp 15064 2973 15098
intro 15099
gen 15100
mp 1030 2973 15101
intro 15102
dne 15103
intro 15104
gen 15105
mp 15053 15061 15106
mp 1032 15048 15107
intro 15108
* 296 127
s 15110
+ 15111 1
= 15112 9595
imp 15113 89
all 15114
imp 15115 89
+ 9600 15110
= 17 15117
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 15116 15122
imp 15123 89
imp 15124 89
imp 9593 15125
imp 15126 89
imp 15127 89
imp 252 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
* 376 234
s 15137
+ 15138 1
= 15139 13904
imp 15140 89
all 15141
imp 15142 89
+ 13909 15137
= 17 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15143 15149
imp 15150 89
imp 15151 89
imp 13902 15152
imp 15153 89
imp 15154 89
imp 252 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
= 7 604
imp 15164 89
all 15165
imp 15166 89
* 1 604
+ 15168 5
= 375 15169
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 15167 15174
imp 15175 89
imp 15176 272
imp 13899 15177
all 15178
all 15179
imp 15180 89
imp 15151 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 749 272
imp 13974 15189
all 15190
all 15191
imp 15192 89
imp 13992 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
* 373 17
= 327 908
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 906 15207
imp 15208 89
imp 15209 272
imp 900 15210
all 15211
all 15212
imp 15213 89
imp 896 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
all 15222
all 15223
spec 931 5 2973
spec 15224 1 15225
spec 929 373 15226
spec 15201 15202 15227
* 338 375
s 15229
+ 15230 1
= 15231 13979
imp 15232 89
all 15233
imp 15234 89
+ 13984 15229
= 17 15236
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 15235 15241
imp 15242 89
imp 15243 89
imp 13977 15244
imp 15245 89
imp 15246 89
imp 252 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
* 299 337
s 15256
+ 15257 1
= 15258 7386
imp 15259 89
all 15260
imp 15261 89
+ 7391 15256
= 17 15263
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
imp 15262 15268
imp 15269 89
imp 15270 89
imp 7384 15271
imp 15272 89
imp 15273 89
imp 252 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
= 112 245
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 243 15287
imp 15288 89
= 234 284
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
imp 282 15294
imp 15295 89
imp 14110 15296
imp 13974 15297
all 15298
all 15299
= 112 15236
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15235 15305
imp 15306 89
imp 15307 89
imp 15300 15308
imp 15309 89
imp 15310 89
imp 15289 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
spec 15280 5 2973
spec 15314 1 2973
= 237 14561
imp 15319 89
all 15320
imp 15321 89
+ 14566 51
= 127 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15322 15328
imp 15329 89
= 456 376
imp 15331 89
all 15332
imp 15333 89
= 456 338
imp 15335 89
all 15336
imp 15337 89
s 5307
= 7 15339
imp 15340 89
all 15341
imp 15342 89
* 1 15339
+ 15344 5
= 234 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 15343 15350
imp 15351 89
imp 15352 14558
imp 15338 15353
spec 15179 0 2973
spec 15354 51 15355
spec 460 234 2973
mp 15334 15356 15357
mp 15330 15358 2973
mp 252 2973 15359
= 5 337
imp 15361 89
* 276 234
s 15363
= 275 15364
imp 15365 89
all 15366
imp 15367 89
* 1 15364
+ 15369 273
= 375 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15368 15375
imp 15376 89
= 7367 299
imp 15378 89
all 15379
imp 15380 89
= 6440 1043
imp 15382 89
all 15383
imp 15384 89
* 6439 375
s 15386
= 7 15387
imp 15388 89
all 15389
imp 15390 89
* 1 15387
+ 15392 5
= 337 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 15391 15398
imp 15399 89
* 6439 127
s 15401
= 7 15402
imp 15403 89
all 15404
imp 15405 89
* 1 15402
+ 15407 5
= 234 15408
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 15406 15413
imp 15414 89
imp 15400 15415
imp 15385 15416
imp 915 15176
imp 7381 15418
all 15419
spec 15420 6 2973
spec 15417 58 15421
= 6440 6
imp 15423 89
all 15424
imp 15425 89
imp 14271 15426
spec 175 6 2973
spec 15427 337 15428
mp 369 15429 2973
mp 15381 15422 15430
= 374 327
imp 15432 89
all 15433
imp 15434 89
* 373 375
s 15436
= 7 15437
imp 15438 89
all 15439
imp 15440 89
* 1 15437
+ 15442 5
= 337 15443
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 15441 15448
imp 15449 89
= 14226 15387
imp 15451 89
all 15452
imp 15453 89
+ 15392 13688
= 337 15455
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 15454 15460
imp 15461 89
imp 15450 15462
imp 15435 15463
* 276 337
s 15465
= 275 15466
imp 15467 89
all 15468
imp 15469 89
* 1 15466
+ 15471 273
= 298 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15470 15477
imp 15478 89
imp 915 15479
imp 257 15480
all 15481
spec 15482 5 2973
spec 15464 1 15483
mp 369 15484 2973
all 15420
imp 1917 948
all 15487
all 15488
= 374 1043
imp 15490 89
all 15491
imp 15492 89
imp 842 15450
imp 15493 15494
imp 15489 15495
* 168 327
s 15497
= 7 15498
imp 15499 89
all 15500
imp 15501 89
* 1 15498
+ 15503 5
= 253 15504
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 15502 15509
imp 15510 89
imp 15511 915
imp 1583 15512
all 15513
all 15514
imp 15176 915
imp 7381 15516
imp 15515 15517
all 15518
* 168 253
s 15520
= 7 15521
imp 15522 89
all 15523
imp 15524 89
* 1 15521
+ 15526 5
= 1035 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
imp 15525 15532
imp 15533 89
imp 15534 947
imp 734 15535
all 15536
all 15537
imp 749 947
imp 955 15539
imp 15538 15540
all 15541
all 15542
* 168 1035
s 15544
= 7 15545
imp 15546 89
all 15547
imp 15548 89
* 1 15545
+ 15550 5
= 1156 15551
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
imp 15549 15556
imp 15557 89
= 253 742
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 740 15563
imp 15564 89
imp 15558 15565
imp 734 15566
all 15567
all 15568
= 298 861
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 859 15574
imp 15575 89
imp 15576 15511
imp 955 15577
imp 15569 15578
all 15579
all 15580
all 15581
* 168 1156
s 15583
= 7 15584
imp 15585 89
all 15586
imp 15587 89
* 1 15584
+ 15589 5
= 1119 15590
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
imp 15588 15595
imp 15596 89
imp 15597 749
imp 734 15598
all 15599
all 15600
imp 962 15534
imp 955 15602
imp 15601 15603
all 15604
all 15605
all 15606
all 15607
= 1148 940
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 938 15613
imp 15614 89
imp 15615 749
imp 734 15616
all 15617
all 15618
= 1156 742
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 740 15624
imp 15625 89
imp 962 15626
imp 955 15627
imp 15619 15628
all 15629
all 15630
all 15631
all 15632
all 15633
spec 971 234 2973
spec 15634 127 15635
spec 15608 112 15636
spec 15582 17 15637
spec 15543 338 15638
spec 15519 5 15639
spec 15496 1 15640
mp 15486 15641 2973
mp 13899 15642 2973
mp 272 15643 2973
mp 15176 15485 15644
mp 15377 15431 15645
intro 15646
= 25 298
imp 15648 89
all 15649
imp 15650 89
imp 4202 89
imp 15652 14271
imp 121 15653
spec 210 5 2973
spec 15654 337 15655
= 374 6
imp 15657 89
all 15658
imp 15659 89
imp 15660 121
spec 492 5 2973
spec 15661 337 15662
mp 13899 15663 2973
mp 15651 15656 15664
mp 15362 15665 2973
mp 369 15647 15666
mp 291 2973 15667
intro 15668
* 6 17
s 15670
+ 15671 1
s 6
* 15673 127
s 15674
= 15672 15675
imp 15676 89
all 15677
imp 15678 89
* 1 15675
+ 15680 15670
= 234 15681
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 15679 15686
imp 15687 89
subst 4153 5 337 2973 4238
+ 1045 1
* 1921 127
s 15691
= 15690 15692
imp 15693 89
all 15694
imp 15695 89
* 1 15692
+ 15697 1044
= 234 15698
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 15696 15703
imp 15704 89
= 7 9781
imp 15706 89
all 15707
imp 15708 89
* 1 9781
+ 15710 5
= 127 15711
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 15709 15716
imp 15717 89
= 1097 9781
imp 15719 89
all 15720
imp 15721 89
+ 15710 337
= 127 15723
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 15722 15728
imp 15729 89
= 5105 9808
imp 15731 89
all 15732
imp 15733 89
* 1 9808
+ 15735 298
= 234 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15734 15741
imp 15742 89
= 7 9808
imp 15744 89
all 15745
imp 15746 89
+ 15735 5
= 234 15748
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 15747 15753
imp 15754 89
imp 15755 13499
imp 15743 15756
= 169 9835
imp 15758 89
all 15759
imp 15760 89
* 1 9835
+ 15762 17
= 375 15763
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15761 15768
imp 15769 89
= 7 9835
imp 15771 89
all 15772
imp 15773 89
+ 15762 5
= 375 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15774 15780
imp 15781 89
imp 15782 104
imp 15770 15783
all 15784
= 169 15437
imp 15786 89
all 15787
imp 15788 89
+ 15442 17
= 337 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15789 15795
imp 15796 89
imp 15450 104
imp 15797 15798
all 15799
all 15800
= 298 685
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 683 15806
imp 15807 89
= 298 835
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 834 15813
imp 15814 89
imp 15815 104
imp 15808 15816
all 15817
all 15818
all 15819
spec 848 112 2973
spec 15820 17 15821
spec 15801 337 15822
spec 15785 375 15823
spec 15757 1 15824
* 299 234
s 15826
= 1097 15827
imp 15828 89
all 15829
imp 15830 89
* 1 15827
+ 15832 337
= 375 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15831 15838
imp 15839 89
= 5105 299
imp 15841 89
all 15842
imp 15843 89
= 5206 1043
imp 15845 89
all 15846
imp 15847 89
* 1043 375
s 15849
= 7 15850
imp 15851 89
all 15852
imp 15853 89
* 1 15850
+ 15855 5
= 337 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15854 15861
imp 15862 89
imp 15863 15755
imp 15848 15864
spec 15420 337 2973
spec 15865 375 15866
spec 92 338 2973
mp 15844 15867 15868
mp 15840 15869 2973
mp 15730 15825 15870
= 169 648
imp 15872 89
all 15873
imp 15874 89
* 1 648
+ 15876 17
= 234 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15875 15882
imp 15883 89
subst 15884 5 337 2973 2973
mp 15718 15871 15885
subst 15705 375 1 15886 2973
subst 15688 337 5 15689 15887
mp 291 2973 15888
intro 15889
mp 15362 15669 15890
intro 15891
dne 15892
intro 15893
intro 15894
gen 15895
gen 15896
mp 13902 2973 15897
mp 15151 15898 2973
intro 15899
mp 15154 15360 15900
intro 15901
mp 15157 15318 15902
intro 15903
mp 15316 15317 15904
intro 15905
intro 15906
mp 15180 2973 2973
intro 15908
intro 15909
mp 15182 2973 15910
intro 15911
dne 15912
mp 15180 15907 15913
intro 15914
mp 15151 2973 2973
intro 15916
intro 15917
mp 15182 2973 15918
intro 15919
dne 15920
mp 15151 15915 15921
intro 15922
mp 15183 15923 2973
mp 15282 2973 15924
intro 15925
gen 15926
mp 15185 2973 15927
intro 15928
dne 15929
mp 15255 2973 15930
intro 15931
gen 15932
mp 15188 15228 15933
intro 15934
dne 15935
intro 15936
mp 896 2973 2973
intro 15938
intro 15939
mp 977 2973 15940
intro 15941
dne 15942
mp 896 15937 15943
intro 15944
mp 975 2973 2973
intro 15946
intro 15947
mp 977 2973 15948
intro 15949
dne 15950
mp 975 15945 15951
intro 15952
mp 978 2973 2973
intro 15954
intro 15955
mp 980 2973 15956
intro 15957
dne 15958
mp 978 15953 15959
intro 15960
mp 980 2973 14509
intro 15962
dne 15963
mp 252 15961 15964
intro 15965
mp 981 15966 2973
mp 15163 2973 15967
intro 15968
gen 15969
mp 983 2973 15970
intro 15971
dne 15972
mp 15136 2973 15973
intro 15974
gen 15975
mp 986 2973 15976
intro 15977
dne 15978
intro 15979
gen 15980
gen 15981
mp 1028 15109 15982
intro 15983
* 373 337
s 15985
= 7 15986
imp 15987 89
all 15988
imp 15989 89
* 1 15986
+ 15991 5
= 298 15992
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15990 15997
imp 15998 89
imp 15999 89
all 16000
imp 947 89
all 16002
imp 16003 89
= 253 265
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 263 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
all 16014
spec 559 375 2973
spec 16015 234 16016
spec 16004 5 16017
= 169 15986
imp 16019 89
all 16020
imp 16021 89
+ 15991 17
= 298 16023
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 16022 16028
imp 16029 89
* 335 298
s 16031
= 7 16032
imp 16033 89
all 16034
imp 16035 89
* 1 16032
+ 16037 5
= 327 16038
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 16036 16043
imp 16044 89
* 335 375
s 16046
= 169 16047
imp 16048 89
all 16049
imp 16050 89
* 1 16047
+ 16052 17
= 337 16053
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
imp 16051 16058
imp 16059 89
= 7 16047
imp 16061 89
all 16062
imp 16063 89
+ 16052 5
= 337 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 104
imp 16060 16073
* 296 337
s 16075
= 169 16076
imp 16077 89
all 16078
imp 16079 89
* 1 16076
+ 16081 17
= 298 16082
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 16080 16087
imp 16088 89
= 7 16076
imp 16090 89
all 16091
imp 16092 89
+ 16081 5
= 298 16094
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 16093 16099
imp 16100 89
imp 16101 104
imp 16089 16102
all 16103
* 373 298
s 16105
= 169 16106
imp 16107 89
all 16108
imp 16109 89
* 1 16106
+ 16111 17
= 327 16112
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16110 16117
imp 16118 89
= 7 16106
imp 16120 89
all 16121
imp 16122 89
+ 16111 5
= 327 16124
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
imp 16123 16129
imp 16130 89
imp 16131 104
imp 16119 16132
all 16133
all 16134
= 253 685
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 683 16140
imp 16141 89
= 253 835
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
imp 834 16147
imp 16148 89
imp 16149 104
imp 16142 16150
all 16151
all 16152
all 16153
spec 848 234 2973
spec 16154 127 16155
spec 16135 17 16156
spec 16104 1 16157
spec 16074 5 16158
imp 16045 16072
imp 1577 16160
imp 900 15512
all 16162
spec 16163 17 2973
spec 16161 1 16164
mp 1911 16165 2973
mp 15999 16166 2973
mp 14225 16159 16167
mp 14397 16168 2973
subst 16045 1 5 16169 2973
mp 16030 2973 16170
intro 16171
gen 16172
mp 16001 16018 16173
intro 16174
dne 16175
intro 16176
intro 16177
intro 16178
gen 16179
gen 16180
gen 16181
gen 16182
gen 16183
gen 16184
gen 16185
mp 972 15984 16186
intro 16187
imp 587 508
imp 469 16189
all 16190
+ 234 17
+ 16192 1
= 16193 5
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 16191 16198
imp 16199 89
imp 16200 89
imp 469 16201
imp 16202 89
imp 16203 89
all 16204
+ 1771 1
= 16206 5
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 511 16211
imp 16212 89
imp 16213 89
imp 469 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
spec 521 113 2973
spec 16219 5 16220
imp 947 272
imp 1372 16222
all 16223
all 16224
imp 16225 89
imp 1425 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 915 868
imp 900 16235
all 16236
all 16237
imp 16238 89
all 16239
imp 4768 508
imp 469 16241
all 16242
imp 947 868
imp 1372 16244
all 16245
all 16246
imp 16247 89
all 16248
imp 16249 89
imp 2615 16250
imp 16243 16251
imp 469 16252
imp 15511 868
imp 734 16254
all 16255
all 16256
imp 16257 89
all 16258
imp 16259 89
imp 2463 16260
imp 511 16261
imp 469 16262
all 16263
= 1035 742
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
imp 740 16269
imp 16270 89
imp 16271 868
imp 734 16272
all 16273
all 16274
imp 16275 89
all 16276
imp 16277 89
imp 3567 16278
imp 511 16279
imp 469 16280
all 16281
all 16282
spec 881 127 2973
spec 16283 112 16284
spec 16264 17 16285
spec 16253 1 16286
mp 469 16287 2973
mp 16191 16288 2973
= 2150 16192
imp 16290 89
all 16291
imp 16292 89
= 1104 1771
imp 16294 89
all 16295
imp 16296 89
imp 16210 2615
imp 16297 16298
= 2459 17
imp 16300 89
all 16301
imp 16302 89
imp 108 2463
imp 16303 16304
all 16305
spec 125 127 2973
spec 16306 11079 16307
spec 16299 1 16308
= 11079 11079
spec 16291 5 2973
refl 11079
law 16312
mp 16310 16311 16313
intro 16314
mp 16293 16309 16315
mp 16197 16316 2973
mp 2554 16289 16317
imp 15511 272
imp 369 16319
all 16320
all 16321
imp 16322 89
imp 8493 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
= 336 15067
imp 16332 89
all 16333
imp 16334 89
* 1 15067
+ 16336 127
= 5 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16335 16342
imp 16343 89
= 127 15169
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
imp 15167 16349
imp 16350 89
= 112 15169
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
imp 15167 16356
imp 16357 89
imp 16351 16358
imp 1372 16359
all 16360
all 16361
imp 16362 89
imp 16344 16363
imp 16364 89
imp 16365 89
all 16366
imp 4768 639
imp 469 16368
all 16369
= 8 375
imp 16371 89
all 16372
imp 16373 89
imp 16374 720
imp 469 16375
all 16376
* 376 127
s 16378
= 169 16379
imp 16380 89
all 16381
imp 16382 89
* 1 16379
+ 16384 17
= 5 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16383 16390
imp 16391 89
= 234 742
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 740 16397
imp 16398 89
imp 16399 756
imp 369 16400
all 16401
all 16402
imp 16403 89
imp 16392 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 504 16409
imp 16377 16410
imp 716 16411
imp 504 591
imp 469 16413
all 16414
= 5 14390
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 14389 16420
imp 16421 89
= 375 908
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
imp 906 16427
imp 16428 89
= 112 908
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 906 16434
imp 16435 89
imp 16429 16436
imp 734 16437
all 16438
all 16439
imp 16440 89
imp 16422 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 587 16446
imp 16415 16447
imp 583 16448
all 16449
spec 772 1 2973
spec 771 5 16451
spec 16450 112 16452
spec 16412 17 16453
mp 465 16454 2973
mp 16370 16455 2973
= 16206 17
imp 16457 89
all 16458
imp 16459 89
= 113 1771
imp 16461 89
all 16462
imp 16463 89
= 128 7624
imp 16465 89
all 16466
imp 16467 89
+ 7624 1
= 16469 5
imp 16470 89
all 16471
imp 16472 89
imp 16473 853
imp 16468 16474
spec 5321 16192 5323
spec 16475 5 16476
+ 17 234
= 16478 16192
spec 16462 234 2973
spec 2982 234 2983
mp 16479 16480 16481
intro 16482
mp 16464 16477 16483
mp 16460 16484 2973
mp 117 16456 16485
= 2144 340
imp 16487 89
all 16488
imp 16489 89
+ 345 375
= 17 16491
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 16490 16496
imp 16497 89
imp 15534 272
imp 331 16499
all 16500
all 16501
imp 16502 89
imp 16498 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
spec 16509 1 2973
imp 947 16358
imp 1372 16513
all 16514
all 16515
imp 16516 89
imp 16344 16517
imp 16518 89
spec 16326 17 2973
mp 16344 2973 2973
= 234 15443
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 15441 16526
imp 16527 89
= 127 15443
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 15441 16533
imp 16534 89
imp 16528 16535
imp 7243 16536
= 234 908
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 906 16542
imp 16543 89
imp 16429 16544
imp 331 16545
all 16546
spec 16547 5 2973
spec 16537 1 16548
mp 1372 16549 2973
* 373 327
s 16551
= 7 16552
imp 16553 89
all 16554
imp 16555 89
* 1 16552
+ 16557 5
= 253 16558
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 16556 16563
imp 16564 89
imp 16565 16528
imp 7243 16566
imp 15534 16429
imp 331 16568
all 16569
spec 16570 5 2973
spec 16567 1 16571
mp 1372 16572 2973
mp 947 16573 2973
mp 16351 16550 16574
intro 16575
intro 16576
gen 16577
gen 16578
mp 16516 16521 16579
intro 16580
mp 16519 16520 16581
intro 16582
mp 16328 16512 16583
intro 16584
intro 16585
mp 16362 2973 2973
intro 16587
intro 16588
mp 16364 2973 16589
intro 16590
dne 16591
mp 16362 16586 16592
intro 16593
intro 16521
intro 16595
mp 16364 2973 16596
intro 16597
dne 16598
mp 16344 16594 16599
intro 16600
mp 16365 16601 2973
mp 16511 2973 16602
intro 16603
gen 16604
mp 16367 16486 16605
intro 16606
dne 16607
mp 16331 2973 16608
intro 16609
gen 16610
mp 16240 16318 16611
intro 16612
dne 16613
intro 16614
mp 16197 2973 2973
intro 16616
intro 16617
mp 16199 2973 16618
intro 16619
dne 16620
mp 16197 16615 16621
intro 16622
mp 16191 2973 2973
intro 16624
intro 16625
mp 16199 2973 16626
intro 16627
dne 16628
mp 16191 16623 16629
intro 16630
mp 16200 2973 2973
intro 16632
intro 16633
mp 16202 2973 16634
intro 16635
dne 16636
mp 16200 16631 16637
intro 16638
mp 469 2973 2973
intro 16640
intro 16641
mp 16202 2973 16642
intro 16643
dne 16644
mp 469 16639 16645
intro 16646
mp 16203 16647 2973
mp 16234 2973 16648
intro 16649
gen 16650
mp 16205 16221 16651
intro 16652
dne 16653
gen 16654
gen 16655
gen 16656
gen 16657
mp 932 16188 16658
intro 16659
imp 915 16358
imp 4629 16661
all 16662
all 16663
imp 16664 89
all 16665
imp 16666 89
imp 504 16667
all 16668
spec 16668 5 2973
spec 92 5 2973
mp 8443 16670 16671
intro 16672
= 169 335
imp 16674 89
all 16675
imp 16676 89
imp 16677 16661
all 16678
all 16679
imp 16680 89
all 16681
imp 16682 89
imp 646 16683
imp 16668 16684
all 16685
imp 440 869
all 16687
all 16688
imp 16689 89
all 16690
imp 16691 89
imp 14679 16692
ind 16668
= 0 265
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 263 16699
imp 16700 89
imp 15176 16701
imp 440 16702
all 16703
all 16704
spec 16690 0 2973
spec 181 5 2973
imp 97 14271
imp 14712 16708
spec 14276 0 14277
spec 16709 5 16710
mp 440 16711 2973
spec 97 5 2973
mp 14679 16712 16713
mp 8438 16707 16714
intro 16715
dne 16716
intro 16717
intro 16718
gen 16719
gen 16720
mp 16705 16706 16721
intro 16722
intro 16723
mp 16693 16694 16724
mp 504 2973 2973
= 169 296
imp 16727 89
all 16728
imp 16729 89
imp 947 756
imp 16730 16731
all 16732
all 16733
imp 16734 89
all 16735
imp 16736 89
imp 15450 89
all 16738
imp 915 89
all 16740
imp 16741 89
= 327 265
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 263 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
all 16752
spec 559 234 2973
spec 16753 127 16754
spec 16742 5 16755
imp 15511 16436
imp 991 16757
all 16758
all 16759
imp 16760 89
all 16761
imp 16762 89
* 335 234
s 16764
= 169 16765
imp 16766 89
all 16767
imp 16768 89
* 1 16765
+ 16770 17
= 5 16771
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
imp 16769 16776
imp 16777 89
imp 16544 16436
imp 900 16779
all 16780
all 16781
imp 16782 89
imp 16778 16783
imp 16784 89
imp 16785 89
all 16786
= 59 375
imp 16788 89
all 16789
imp 16790 89
imp 4768 16791
imp 469 16792
all 16793
* 296 375
s 16795
= 169 16796
imp 16797 89
all 16798
imp 16799 89
* 1 16796
+ 16801 17
= 5 16802
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 16800 16807
imp 16808 89
= 375 940
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 938 16814
imp 16815 89
= 112 940
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
imp 938 16821
imp 16822 89
imp 16816 16823
imp 1372 16824
all 16825
all 16826
imp 16827 89
imp 16809 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 4768 16833
imp 16794 16834
imp 5934 16835
= 456 375
imp 16837 89
all 16838
imp 16839 89
= 59 337
imp 16841 89
all 16842
imp 16843 89
imp 504 16844
imp 469 16845
all 16846
= 5 16023
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 16022 16852
imp 16853 89
= 337 15504
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 15502 16859
imp 16860 89
= 112 15504
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 15502 16866
imp 16867 89
imp 16861 16868
imp 734 16869
all 16870
all 16871
imp 16872 89
imp 16854 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16374 16878
imp 16847 16879
imp 16840 16880
all 16881
= 298 742
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 740 16887
imp 16888 89
imp 16889 756
imp 734 16890
all 16891
all 16892
imp 16893 89
imp 730 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 504 16899
imp 723 16900
imp 716 16901
all 16902
all 16903
spec 772 5 2973
spec 16904 112 16905
spec 16882 17 16906
spec 16836 1 16907
mp 583 16908 2973
= 8 337
imp 16910 89
all 16911
imp 16912 89
imp 16913 16791
imp 469 16914
spec 16915 1 2973
mp 469 16916 2973
imp 2554 108
imp 3314 16918
spec 125 1 2973
spec 124 112 16920
spec 16919 234 16921
mp 587 16922 2973
mp 6952 16923 2973
mp 16374 16917 16924
intro 16925
intro 16926
gen 16927
mp 594 16909 16928
= 2459 127
imp 16930 89
all 16931
imp 16932 89
imp 3567 108
imp 15651 16934
spec 124 375 16920
spec 16935 112 16936
* 335 337
s 16938
= 7 16939
imp 16940 89
all 16941
imp 16942 89
* 1 16939
+ 16944 5
= 298 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16943 16950
imp 16951 89
= 8 298
imp 16953 89
all 16954
imp 16955 89
imp 16952 16956
= 8 327
imp 16958 89
all 16959
imp 16960 89
imp 947 16961
all 16962
= 8 253
imp 16964 89
all 16965
imp 16966 89
imp 16011 16967
all 16968
all 16969
spec 777 375 2973
spec 16970 234 16971
spec 16963 17 16972
spec 16957 1 16973
mp 15450 16974 2973
mp 16913 16937 16975
mp 16933 16976 2973
mp 587 16929 16977
imp 15534 16823
imp 9590 16979
all 16980
all 16981
imp 16982 89
all 16983
imp 16984 89
spec 16983 1 2973
= 5 234
imp 16987 89
= 374 337
imp 16989 89
all 16990
imp 16991 89
= 375 16124
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
imp 16123 16997
imp 16998 89
= 127 16124
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16123 17004
imp 17005 89
imp 16999 17006
imp 16992 17007
= 234 15504
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 15502 17013
imp 17014 89
imp 16861 17015
imp 369 17016
all 17017
spec 17018 5 2973
spec 17008 1 17019
mp 900 17020 2973
* 373 253
s 17022
= 7 17023
imp 17024 89
all 17025
imp 17026 89
* 1 17023
+ 17028 5
= 1035 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 17027 17034
imp 17035 89
imp 17036 16999
imp 16992 17037
imp 15558 16861
imp 369 17039
all 17040
spec 17041 5 2973
spec 17038 1 17042
mp 900 17043 2973
mp 15511 17044 2973
mp 16544 17021 17045
intro 17046
spec 15654 234 15655
spec 15661 234 15662
mp 991 17049 2973
mp 5022 17048 17050
mp 16988 17051 2973
mp 900 17047 17052
mp 16436 2973 17053
intro 17054
* 6 298
s 17056
= 169 17057
imp 17058 89
all 17059
imp 17060 89
* 1 17057
+ 17062 17
= 127 17063
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
imp 17061 17068
imp 17069 89
subst 4153 5 234 2973 4238
* 376 327
s 17072
= 7 17073
imp 17074 89
all 17075
imp 17076 89
* 1 17073
+ 17078 5
= 253 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
* 338 298
s 17087
= 7 17088
imp 17089 89
all 17090
imp 17091 89
* 1 17088
+ 17093 5
= 127 17094
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
imp 17092 17099
imp 17100 89
= 336 17073
imp 17102 89
all 17103
imp 17104 89
+ 17078 127
= 253 17106
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
imp 17105 17111
imp 17112 89
* 338 253
s 17114
= 297 17115
imp 17116 89
all 17117
imp 17118 89
* 1 17115
+ 17120 234
= 1035 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
imp 17119 17126
imp 17127 89
= 7 17115
imp 17129 89
all 17130
imp 17131 89
+ 17120 5
= 1035 17133
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
imp 17132 17138
imp 17139 89
imp 17140 8787
imp 17128 17141
* 299 1035
s 17143
= 169 17144
imp 17145 89
all 17146
imp 17147 89
* 1 17144
+ 17149 17
= 1156 17150
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 17148 17155
imp 17156 89
= 7 17144
imp 17158 89
all 17159
imp 17160 89
+ 17149 5
= 1156 17162
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 17161 17167
imp 17168 89
imp 17169 104
imp 17157 17170
all 17171
* 373 1156
s 17173
= 169 17174
imp 17175 89
all 17176
imp 17177 89
* 1 17174
+ 17179 17
= 1119 17180
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17178 17185
imp 17186 89
= 7 17174
imp 17188 89
all 17189
imp 17190 89
+ 17179 5
= 1119 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17191 17197
imp 17198 89
imp 17199 104
imp 17187 17200
all 17201
all 17202
= 1148 685
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 683 17208
imp 17209 89
= 1148 835
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 834 17215
imp 17216 89
imp 17217 104
imp 17210 17218
all 17219
all 17220
all 17221
spec 848 327 2973
spec 17222 298 17223
spec 17203 234 17224
spec 17172 112 17225
spec 17142 1 17226
mp 17113 17227 2973
mp 17086 17228 2973
subst 17101 112 1 17229 2973
intro 17230
* 6 253
s 17232
= 169 17233
imp 17234 89
all 17235
imp 17236 89
* 1 17233
+ 17238 17
= 1035 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17237 17244
imp 17245 89
subst 13539 234 5 17071 13600
subst 17246 5 234 17247 2973
mp 17086 17231 17248
subst 17070 234 5 17071 17249
mp 16436 2973 17250
intro 17251
mp 16988 17055 17252
intro 17253
dne 17254
intro 17255
intro 17256
gen 17257
gen 17258
mp 16760 16986 17259
intro 17260
intro 17261
mp 16782 2973 2973
intro 17263
intro 17264
mp 16784 2973 17265
intro 17266
dne 17267
mp 16782 17262 17268
intro 17269
mp 16778 2973 2973
intro 17271
intro 17272
mp 16784 2973 17273
intro 17274
dne 17275
mp 16778 17270 17276
intro 17277
mp 16785 17278 2973
mp 16985 2973 17279
intro 17280
gen 17281
mp 16787 16978 17282
intro 17283
dne 17284
mp 16763 2973 17285
intro 17286
gen 17287
mp 16739 16756 17288
intro 17289
dne 17290
mp 16737 2973 17291
intro 17292
gen 17293
mp 16666 16726 17294
intro 17295
dne 17296
intro 17297
= 25 168
imp 17299 89
all 17300
imp 17301 89
imp 186 108
imp 17302 17303
spec 124 193 16920
spec 17304 17 17305
spec 102 1 2973
mp 102 17306 17307
mp 646 17308 2973
mp 504 17298 17309
intro 17310
intro 17311
gen 17312
mp 16686 16725 17313
mp 16669 16673 17314
intro 17315
intro 17316
intro 17317
gen 17318
gen 17319
gen 17320
gen 17321
mp 882 16660 17322
intro 17323
+ 693 5
= 17325 234
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 834 17330
imp 17331 89
+ 693 17
= 17333 234
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
imp 683 17338
imp 17339 89
= 374 16765
imp 17341 89
all 17342
imp 17343 89
* 16765 1
+ 17345 112
= 17346 375
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 17344 17351
imp 17352 89
= 7 16765
imp 17354 89
all 17355
imp 17356 89
+ 17345 5
= 17358 375
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 17357 17363
imp 17364 89
imp 17365 4202
imp 17353 17366
* 16796 1
+ 17368 17
= 17369 337
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 16800 17374
imp 17375 89
= 7 16796
imp 17377 89
all 17378
imp 17379 89
+ 17368 5
= 17381 337
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
imp 17388 104
imp 17376 17389
all 17390
= 805 298
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
imp 804 17396
imp 17397 89
= 528 298
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 526 17403
imp 17404 89
imp 17405 104
imp 17398 17406
all 17407
all 17408
spec 824 127 2973
spec 17409 258 17410
spec 17391 5 17411
spec 17367 1 17412
+ 16770 5
= 375 17414
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
imp 17357 17419
imp 17420 89
imp 17421 17365
* 736 1
+ 17423 5
= 17424 337
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 740 17429
imp 17430 89
imp 749 17431
all 17432
= 298 265
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
imp 263 17438
imp 17439 89
= 542 298
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 263 17445
imp 17446 89
imp 17440 17447
all 17448
all 17449
spec 829 127 2973
spec 17450 112 17451
spec 17433 17 17452
spec 17422 5 17453
mp 692 17454 2973
mp 17340 17413 17455
spec 17422 1 17453
mp 842 17457 2973
mp 17332 17456 17458
intro 17459
intro 17460
gen 17461
gen 17462
gen 17463
gen 17464
gen 17465
mp 849 17324 17466
intro 17467
mp 263 2973 2973
intro 17469
intro 17470
mp 271 2973 17471
intro 17472
dne 17473
mp 263 2973 17474
mp 269 2973 2973
intro 17476
intro 17477
mp 271 2973 17478
intro 17479
dne 17480
spec 17335 1 2973
* 651 5
+ 17483 17
= 17484 1
subst 5965 127 265 2973 5967
= 17484 42
= 693 684
spec 66 259 2973
spec 17488 1 17489
refl 542
law 17491
subst 17487 541 264 17490 17492
subst 17485 265 127 17486 17493
mp 543 17482 17494
intro 17495
mp 17337 2973 17496
intro 17497
gen 17498
mp 268 17481 17499
intro 17500
dne 17501
mp 546 17475 17502
intro 17503
intro 17504
gen 17505
gen 17506
gen 17507
gen 17508
mp 830 17468 17509
intro 17510
imp 791 89
all 17512
+ 786 17
= 787 17514
= 13717 2981
imp 17516 8732
spec 13725 17 13726
spec 17517 786 17518
+ 10922 127
= 17520 1
+ 9775 112
+ 10922 112
= 17522 17523
imp 504 4202
imp 121 17525
spec 214 5 2973
spec 17526 1 17527
= 374 296
imp 17529 89
all 17530
imp 17531 89
+ 1376 112
= 17533 375
+ 9775 127
= 17535 375
imp 17536 204
imp 17534 17537
imp 7010 17538
+ 377 127
= 17540 337
+ 11318 234
= 17542 337
imp 17543 204
imp 17541 17544
imp 7140 17545
all 17546
= 2144 299
imp 17548 89
all 17549
imp 17550 89
+ 339 234
= 17552 298
+ 11162 17
= 17554 298
imp 17555 204
imp 17553 17556
imp 17551 17557
all 17558
all 17559
+ 300 112
= 17561 327
* 299 1
+ 17563 17
= 17564 327
imp 17565 204
imp 17562 17566
imp 7942 17567
all 17568
all 17569
all 17570
= 787 253
= 790 253
imp 17573 204
imp 17572 17574
imp 785 17575
all 17576
all 17577
all 17578
all 17579
spec 799 234 2973
spec 17580 127 17581
spec 17571 17 17582
spec 17560 112 17583
spec 17547 1 17584
spec 17539 5 17585
mp 17532 17586 2973
mp 791 17587 2973
mp 788 17588 2973
mp 108 17528 17589
= 17520 375
= 17522 375
imp 17592 504
imp 17591 17593
imp 7622 17594
+ 377 234
= 17596 337
+ 11318 127
= 17598 337
imp 17599 204
imp 17597 17600
imp 7749 17601
all 17602
+ 339 375
= 17604 298
imp 17605 17556
imp 7848 17606
all 17607
all 17608
spec 17571 112 17582
spec 17609 17 17610
spec 17603 5 17611
spec 17595 1 17612
mp 785 17613 2973
mp 788 17614 2973
mp 791 17615 2973
mp 204 17590 17616
subst 4153 5 1 17617 4238
subst 4242 1 5 17618 4354
refl 17514
law 17620
subst 17524 5 1 17619 17621
= 1 17533
refl 790
law 17624
subst 17623 790 234 2973 17625
subst 13588 790 17514 17622 17626
subst 17521 234 17514 17627 2973
mp 17515 17519 17628
mp 7481 2973 17629
intro 17630
gen 17631
mp 17513 2973 17632
intro 17633
dne 17634
mp 37 2973 17635
intro 17636
gen 17637
mp 808 2973 17638
intro 17639
dne 17640
intro 17641
mp 816 2973 2973
intro 17643
intro 17644
mp 818 2973 17645
intro 17646
dne 17647
mp 816 17642 17648
intro 17649
mp 526 2973 2973
intro 17651
intro 17652
mp 818 2973 17653
intro 17654
dne 17655
mp 526 17650 17656
intro 17657
mp 819 17658 2973
intro 17659
mp 809 2973 2973
intro 17661
intro 17662
mp 811 2973 17663
intro 17664
dne 17665
mp 809 17660 17666
intro 17667
mp 804 2973 2973
intro 17669
intro 17670
mp 811 2973 17671
intro 17672
dne 17673
mp 804 17668 17674
intro 17675
mp 812 17676 2973
intro 17677
intro 17678
gen 17679
gen 17680
gen 17681
gen 17682
mp 825 17511 17683
intro 17684
s 17520
+ 17686 1
= 17687 17520
imp 17688 89
all 17689
imp 17690 89
spec 181 787 2973
+ 17533 1
= 17693 17520
imp 17694 89
all 17695
imp 17696 89
= 17687 17533
imp 17698 89
all 17699
imp 17700 89
+ 10925 234
s 17702
+ 17703 1
+ 10921 127
= 17704 17705
imp 17706 89
all 17707
imp 17708 89
+ 17705 1
= 17710 5
imp 17711 89
all 17712
imp 17713 89
= 17704 5
imp 17715 89
all 17716
imp 17717 89
imp 17714 17718
imp 17709 17719
* 338 127
+ 17721 375
s 17722
+ 17723 1
= 17724 17
imp 17725 89
all 17726
imp 17727 89
= 17724 5
imp 17729 89
all 17730
imp 17731 89
imp 108 17732
imp 17728 17733
all 17734
s 787
spec 125 17736 2973
spec 17735 790 17737
spec 17720 787 17738
+ 10922 296
+ 17740 1
= 17741 17533
imp 17742 89
all 17743
imp 17744 89
= 17687 17740
imp 17746 89
all 17747
imp 17748 89
+ 10925 376
= 17704 17750
imp 17751 89
all 17752
imp 17753 89
+ 17750 1
= 17755 5
imp 17756 89
all 17757
imp 17758 89
imp 17759 17718
imp 17754 17760
+ 786 335
spec 17735 17762 17737
spec 17761 790 17763
+ 10922 335
+ 17765 1
= 17766 17740
imp 17767 89
all 17768
imp 17769 89
= 17687 17765
imp 17771 89
all 17772
imp 17773 89
+ 10925 296
= 17704 17775
imp 17776 89
all 17777
imp 17778 89
+ 17775 1
= 17780 5
imp 17781 89
all 17782
imp 17783 89
imp 17784 17718
imp 17779 17785
+ 786 373
spec 17735 17787 17737
spec 17786 17762 17788
= 17736 17787
= 17686 1
imp 17791 17718
spec 110 17736 2973
spec 17792 17787 17793
= 1 17765
addS 786 112
law 17796
refl 17787
law 17798
subst 17795 17787 17736 17797 17799
mp 17790 17794 17800
mp 17774 17789 17801
+ 10922 1
= 17803 10922
imp 17804 89
all 17805
imp 17806 89
+ 10925 1
= 17808 10925
imp 17809 89
all 17810
imp 17811 89
+ 10925 5
= 17780 17813
imp 17814 89
all 17815
imp 17816 89
imp 7497 17817
imp 17812 17818
+ 17721 1
= 17820 17721
imp 17821 89
all 17822
imp 17823 89
+ 17721 17
+ 17825 1
+ 17721 5
= 17826 17827
imp 17828 89
all 17829
imp 17830 89
imp 108 17831
imp 17824 17832
all 17833
+ 15826 1
= 17835 112
imp 17836 89
all 17837
imp 17838 89
+ 15826 17
+ 17840 1
= 17841 135
imp 17842 89
all 17843
imp 17844 89
imp 108 17845
imp 17839 17846
all 17847
all 17848
spec 144 786 2973
spec 17849 786 17850
spec 17834 373 17851
spec 17819 335 17852
spec 92 786 2973
mp 17807 17853 17854
mp 785 17855 2973
mp 17770 17802 17856
mp 17749 17764 17857
+ 1376 1
= 17859 17533
imp 17860 89
all 17861
imp 17862 89
= 17741 1376
imp 17864 89
all 17865
imp 17866 89
= 17755 10921
imp 17868 89
all 17869
imp 17870 89
+ 10921 1
= 17872 5
imp 17873 89
all 17874
imp 17875 89
imp 17876 17759
imp 17871 17877
+ 17721 338
+ 17879 1
= 17880 17
imp 17881 89
all 17882
imp 17883 89
= 17880 5
imp 17885 89
all 17886
imp 17887 89
imp 108 17888
imp 17884 17889
all 17890
spec 125 17762 2973
spec 17891 789 17892
spec 17878 790 17893
* 296 168
+ 17895 1
= 17896 1376
imp 17897 89
all 17898
imp 17899 89
= 17741 17895
imp 17901 89
all 17902
imp 17903 89
* 376 373
= 17755 17905
imp 17906 89
all 17907
imp 17908 89
+ 17905 1
= 17910 5
imp 17911 89
all 17912
imp 17913 89
imp 17914 17759
imp 17909 17915
* 335 6
spec 17891 17917 17892
spec 17916 789 17918
= 17762 17917
= 17740 1
imp 17921 17759
spec 110 17762 2973
spec 17922 17917 17923
= 1 17895
mulS 335 5
law 17926
refl 17917
law 17928
subst 17925 17917 17762 17927 17929
mp 17920 17924 17930
mp 17904 17919 17931
= 17910 377
imp 17933 89
all 17934
imp 17935 89
imp 14271 17936
imp 14434 17937
= 1097 338
imp 17939 89
all 17940
imp 17941 89
+ 9778 1
= 17943 339
imp 17944 89
all 17945
imp 17946 89
imp 108 17947
imp 17942 17948
all 17949
* 299 17
+ 17951 1
= 17952 148
imp 17953 89
all 17954
imp 17955 89
imp 108 17956
imp 7207 17957
all 17958
all 17959
spec 157 335 2973
spec 17960 335 17961
spec 17950 6 17962
spec 17938 1 17963
mp 14430 17964 14468
mp 186 17965 2973
mp 17900 17932 17966
mp 17867 17894 17967
= 790 790
spec 17861 17 2973
mp 17969 17970 17625
intro 17971
mp 17863 17968 17972
mp 17745 17858 17973
mp 17701 17739 17974
= 790 787
= 17533 1
imp 17977 17714
spec 110 790 2973
spec 17978 787 17979
= 1 17520
refl 787
law 17982
subst 17981 787 234 2973 17983
subst 17977 234 787 17984 2973
mp 17976 17980 17985
mp 17697 17975 17986
mp 17691 17692 17987
intro 17988
mp 186 17989 14666
intro 17990
dne 17991
intro 17992
intro 17993
intro 17994
gen 17995
gen 17996
gen 17997
gen 17998
gen 17999
gen 18000
mp 800 17685 18001
intro 18002
imp 4242 89
spec 210 1 2973
spec 209 5 18005
mp 204 18006 4921
imp 4202 121
spec 110 5 2973
spec 18008 1 18009
subst 4242 1 5 2973 4354
mp 104 18010 18011
mp 108 2973 18012
intro 18013
mp 18004 18007 18014
intro 18015
gen 18016
gen 18017
mp 781 18003 18018
intro 18019
+ 5 264
= 18021 127
spec 3312 264 2973
* 5 651
+ 17 18024
= 18025 1
= 25 42
spec 15 5 2973
spec 18027 264 18028
subst 18026 265 127 17486 18029
mp 18022 18023 18030
intro 18031
mp 3314 2973 18032
intro 18033
gen 18034
mp 268 17481 18035
intro 18036
dne 18037
intro 18038
gen 18039
gen 18040
gen 18041
gen 18042
mp 778 18020 18043
intro 18044
* 6 234
s 18046
* 18047 1
* 16765 17
s 18049
= 18048 18050
imp 18051 89
all 18052
imp 18053 89
imp 2357 18054
all 18055
imp 18056 89
all 18057
imp 204 591
imp 469 18059
all 18060
* 6 375
s 18062
* 18063 1
* 15437 17
s 18065
= 18064 18066
imp 18067 89
all 18068
imp 18069 89
imp 646 18070
all 18071
imp 18072 89
all 18073
imp 18074 89
imp 18061 18075
imp 583 18076
spec 665 17 2973
spec 18077 5 18078
mp 716 18079 2973
mp 723 18080 2973
+ 16770 112
= 5 18082
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 17344 18087
imp 18088 89
imp 915 16436
imp 900 18090
all 18091
all 18092
imp 18093 89
imp 18089 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
s 17483
* 650 234
+ 18101 17
* 18100 18102
+ 234 18103
= 18104 685
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
imp 683 18109
imp 18110 89
* 16796 112
s 18112
* 16795 337
+ 18114 127
* 18113 18115
+ 337 18116
= 18117 742
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 740 18122
imp 18123 89
imp 749 18124
imp 734 18125
all 18126
all 18127
imp 18128 89
imp 18111 18129
imp 18130 89
s 541
* 258 127
+ 18133 5
* 18132 18134
+ 127 18135
spec 18097 18136 2973
= 25 650
imp 18138 89
all 18139
imp 18140 89
imp 121 15660
spec 175 5 2973
spec 18142 258 18143
= 128 650
imp 18145 89
all 18146
imp 18147 89
imp 2554 121
imp 6921 18149
imp 108 853
imp 4634 18151
all 18152
spec 125 5 2973
spec 18153 112 18154
spec 18150 258 18155
mp 6679 18156 2973
= 5312 650
imp 18158 89
all 18159
imp 18160 89
= 2150 5359
imp 18162 89
all 18163
imp 18164 89
imp 5368 2554
imp 18165 18166
= 1104 17
imp 18168 89
all 18169
imp 18170 89
imp 108 2615
imp 18171 18172
all 18173
spec 125 112 2973
spec 18174 5297 18175
spec 18167 258 18176
= 112 5297
imp 8787 2554
spec 110 112 2973
spec 18179 5297 18180
= 1 5307
spec 56 112 2973
refl 5297
law 18184
subst 18182 5297 112 18183 18185
mp 18178 18181 18186
mp 5311 18177 18187
= 5360 786
imp 18189 89
all 18190
imp 18191 89
imp 2554 18192
imp 9640 18193
= 456 296
imp 18195 89
all 18196
imp 18197 89
= 5386 1376
imp 18199 89
all 18200
imp 18201 89
imp 108 18202
imp 18198 18203
all 18204
spec 5394 168 5395
spec 18205 112 18206
spec 18194 112 18207
mp 9636 18208 9649
spec 92 112 2973
mp 8106 18209 18210
mp 18161 18188 18211
mp 18148 18157 18212
mp 18141 18144 18213
mp 683 2973 18214
* 1 18134
+ 18216 127
* 18217 259
+ 18218 5
= 18136 18219
spec 18106 18217 2973
s 693
* 18222 18102
+ 234 18223
* 1 18102
+ 18225 234
* 18226 651
+ 18227 17
= 18224 18228
s 17345
* 16764 375
+ 18231 5
* 18230 18232
+ 375 18233
* 1 18232
+ 18235 375
* 18236 16765
+ 18237 5
= 18234 18238
all 18239
s 17368
* 16795 17
+ 18242 5
* 18241 18243
+ 17 18244
* 1 18243
+ 18246 17
* 18247 16796
+ 18248 5
= 18245 18249
all 18250
all 18251
spec 678 258 2973
spec 18252 127 18253
spec 18240 5 18254
spec 18229 1 18255
mp 18220 18221 18256
intro 18257
mp 18108 18215 18258
intro 18259
mp 18111 2973 18260
= 17423 18116
imp 18262 89
all 18263
imp 18264 89
* 15986 1
= 18266 5
imp 18267 89
all 18268
imp 18269 89
+ 298 5
= 18271 16023
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
imp 16022 18276
imp 18277 89
imp 18270 18278
imp 16030 18279
+ 18231 112
* 18050 18281
= 169 16032
imp 18283 89
all 18284
imp 18285 89
+ 16037 17
= 327 18287
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18286 18292
imp 18293 89
* 16032 1
= 18295 5
imp 18296 89
all 18297
imp 18298 89
+ 327 5
= 18300 18287
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
imp 18286 18305
imp 18306 89
imp 18299 18307
imp 18294 18308
all 18309
= 169 16552
imp 18311 89
all 18312
imp 18313 89
+ 16557 17
= 253 18315
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
imp 18314 18320
imp 18321 89
* 16552 1
= 18323 5
imp 18324 89
all 18325
imp 18326 89
+ 253 5
= 18328 18315
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
imp 18314 18333
imp 18334 89
imp 18327 18335
imp 18322 18336
all 18337
all 18338
= 1035 685
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
imp 683 18344
imp 18345 89
+ 1035 5
= 18347 685
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
imp 683 18352
imp 18353 89
imp 697 18354
imp 18346 18355
all 18356
all 18357
all 18358
spec 711 375 2973
spec 18359 234 18360
spec 18339 5 18361
spec 18310 1 18362
spec 18280 18282 18363
mp 749 18364 2973
= 17423 18113
imp 18366 89
all 18367
imp 18368 89
* 376 337
s 18370
* 18371 127
s 18372
= 18266 18373
imp 18374 89
all 18375
imp 18376 89
* 18373 5
= 18266 18378
imp 18379 89
all 18380
imp 18381 89
imp 18377 18382
= 18295 17
imp 18384 89
all 18385
imp 18386 89
= 18295 69
imp 18388 89
all 18389
imp 18390 89
imp 18387 18391
all 18392
spec 489 18047 2973
spec 18393 18050 18394
spec 18383 18281 18395
* 6 337
s 18397
* 18398 1
= 18399 18373
imp 18400 89
all 18401
imp 18402 89
imp 2610 18403
spec 18404 5 2973
mp 734 18405 2973
mp 18369 18396 18406
mp 18265 18365 18407
intro 18408
intro 18409
gen 18410
gen 18411
mp 18128 18261 18412
intro 18413
mp 18131 18137 18414
intro 18415
mp 18099 2973 18416
intro 18417
gen 18418
mp 18058 18081 18419
intro 18420
dne 18421
intro 18422
intro 18423
intro 18424
gen 18425
gen 18426
gen 18427
gen 18428
mp 773 18045 18429
intro 18430
mp 683 2973 2973
intro 18432
intro 18433
mp 691 2973 18434
intro 18435
dne 18436
mp 683 2973 18437
mp 689 2973 2973
intro 18439
intro 18440
mp 691 2973 18441
intro 18442
dne 18443
+ 375 17
= 18445 18082
imp 18446 89
all 18447
imp 18448 89
= 17345 17
imp 18450 89
all 18451
+ 16801 127
= 1467 18453
imp 18454 89
all 18455
imp 18456 89
* 8 16765
+ 18458 112
= 18445 18459
spec 18455 8 2973
* 18 16796
+ 18462 127
= 2981 18463
* 5 16765
+ 18465 112
subst 13426 375 18466 2973 13535
* 17 16796
+ 18468 127
+ 18469 1
= 18470 18463
* 16796 5
= 1 18472
refl 17345
law 18474
subst 18473 17345 17 2973 18475
subst 5958 17 17345 18476 5960
+ 18469 18472
= 18478 1
* 1 11586
+ 8812 112
+ 11587 18481
+ 5 18482
+ 12113 18483
+ 18480 18484
+ 1 18485
= 1 18463
= 18463 1
+ 11587 8812
+ 5 18489
+ 12113 18490
+ 18480 18491
+ 1 18492
+ 18493 112
+ 11607 8814
+ 17 18495
+ 9465 18496
+ 12817 18497
+ 5 18498
+ 18499 127
= 18500 1
+ 18492 112
+ 1 18502
+ 18498 127
+ 5 18504
= 18505 8
= 18504 1
+ 18491 112
+ 18480 18508
+ 18497 127
+ 12817 18510
+ 12817 1
= 18511 18512
= 18510 1
+ 18490 112
+ 12113 18515
+ 18496 127
+ 9465 18517
+ 9465 1
= 18518 18519
= 18517 1
+ 18489 112
+ 5 18522
+ 18495 127
+ 17 18524
= 18525 25
+ 18495 1
+ 8814 1
+ 11607 18528
= 18527 18529
+ 11743 5
+ 18531 1
+ 11743 8
= 18532 18533
all 18534
spec 23 11587 2973
spec 18535 8812 18536
spec 18530 112 18537
refl 18523
law 18539
subst 18526 18522 18482 18538 18540
+ 18496 1
+ 17 18527
= 18542 18543
+ 112 8
= 159 18545
all 18546
spec 23 5 2973
spec 18547 18489 18548
spec 18544 112 18549
subst 18521 18523 18483 18541 18550
refl 18516
law 18552
subst 18520 18515 18483 18551 18553
+ 18497 1
+ 9465 18542
= 18555 18556
+ 9467 5
+ 18558 1
+ 9467 8
= 18559 18560
all 18561
spec 23 12113 2973
spec 18562 18490 18563
spec 18557 112 18564
subst 18514 18516 18484 18554 18565
refl 18509
law 18567
subst 18513 18508 18484 18566 18568
+ 18498 1
+ 12817 18555
= 18570 18571
+ 12824 5
+ 18573 1
+ 12824 8
= 18574 18575
all 18576
spec 23 18480 2973
spec 18577 18491 18578
spec 18572 112 18579
subst 18507 18509 18485 18569 18580
refl 18503
law 18582
subst 18506 18502 18485 18581 18583
+ 18499 1
+ 5 18570
= 18585 18586
spec 23 1 2973
spec 22 18492 18588
spec 18587 112 18589
subst 18501 18503 18486 18584 18590
= 18463 13717
= 18462 1
+ 11586 234
+ 51 18594
* 13 18595
+ 11578 375
+ 51 18597
* 2977 18598
= 18599 1
+ 18480 12113
+ 1 18601
+ 18602 18490
+ 12817 9465
+ 5 18604
+ 18605 18496
= 18606 1
+ 18601 18490
+ 1 18608
+ 18604 18496
+ 5 18610
= 18611 8
+ 18604 1
+ 12817 18519
= 18613 18614
spec 18577 12113 18578
spec 18615 18490 18616
refl 18609
law 18618
subst 18612 18608 18492 18617 18619
+ 18605 1
+ 5 18613
= 18621 18622
spec 22 18601 18588
spec 18623 18490 18624
subst 18607 18609 18493 18620 18625
* 1 18595
* 5 18595
+ 18627 18628
* 5 18598
* 17 18598
+ 18630 18631
= 18632 1
+ 18602 18628
+ 18605 18631
= 18635 18621
= 18631 1
* 5 18594
+ 8710 18638
* 17 51
* 17 18597
+ 18640 18641
= 18642 1
+ 5 18638
+ 17 18641
= 18645 25
+ 11578 1
* 17 18647
+ 11607 70
= 18648 18649
spec 12765 11586 12766
spec 18650 234 18651
refl 18644
law 18653
subst 18646 18638 18489 18652 18654
+ 1 18641
= 18642 18656
spec 53 5 2973
refl 18639
law 18659
subst 18657 8710 5 18658 18660
subst 18643 18644 18490 18655 18661
* 17 456
+ 18640 70
= 18663 18664
spec 12765 51 12766
spec 18665 18594 18666
subst 18637 18639 18490 18662 18667
refl 18634
law 18669
subst 18636 18628 18490 18668 18670
+ 1 18631
= 18632 18672
= 18630 1
* 1 18594
+ 52 18675
* 5 18597
+ 8710 18677
= 18678 1
+ 1 18675
+ 5 18677
= 18681 8
* 5 18647
+ 12817 59
= 18683 18684
spec 74 1 2973
spec 73 11586 18686
spec 18685 234 18687
refl 18680
law 18689
subst 18682 18675 18601 18688 18690
+ 1 18677
= 18678 18692
refl 18676
law 18694
subst 18693 52 1 8713 18695
subst 18679 18680 18602 18691 18696
* 5 456
+ 8710 59
= 18698 18699
spec 73 51 18686
spec 18700 18594 18701
subst 18674 18676 18602 18697 18702
refl 18629
law 18704
subst 18673 18627 18602 18703 18705
subst 18633 18634 18603 18671 18706
* 2977 1
+ 59 70
= 18708 18709
spec 80 1 2973
spec 79 5 18711
spec 18710 18595 18712
subst 18600 18629 18603 18707 18713
subst 18600 18603 18493 18626 18714
* 13 16765
* 2977 16796
= 18717 18708
= 16796 1
+ 18594 51
+ 18597 51
= 18721 1
+ 11586 10721
+ 11578 456
+ 51 18647
= 18724 18725
+ 11609 8
+ 11609 1
+ 5 18728
= 18727 18729
all 18730
spec 34 11586 2973
spec 18731 51 18732
spec 18726 234 18733
+ 11586 3018
+ 11578 3012
= 18736 18647
refl 18735
law 18738
subst 18737 3018 10721 10752 18739
+ 18597 1
+ 11578 1104
= 18741 18742
+ 11609 5
+ 18744 1
= 18745 18727
all 18746
spec 23 11586 2973
spec 18747 234 18748
spec 18743 51 18749
subst 18722 18735 18723 18740 18750
subst 18722 18723 18595 18734 18751
s 18594
= 1 18721
+ 18594 0
s 18755
+ 18597 0
s 18757
= 18758 193
add0 18594
law 18760
refl 18756
law 18762
subst 18759 18755 18594 18761 18763
addS 18594 0
law 18765
subst 18722 18756 18753 18764 18766
refl 18720
law 18768
subst 18754 18720 18753 18767 18769
= 16796 193
= 16795 1
+ 51 127
* 18773 234
* 10721 375
= 18775 1
+ 234 11586
spec 10750 11586 10751
+ 5359 11586
* 51 375
+ 18780 11578
+ 1 11578
= 18781 18782
spec 56 234 2973
refl 18779
law 18785
subst 18783 5359 234 18784 18786
= 12772 12774
spec 11008 127 11009
spec 18788 234 18789
subst 18776 18779 18777 18787 18790
subst 18776 18777 18594 18778 18791
= 16795 8805
= 296 1
spec 13226 51 13227
= 1 3018
= 3018 1
s 8537
= 10756 193
add0 127
law 18800
refl 18798
law 18802
subst 18799 8537 127 18801 18803
addS 127 0
law 18805
subst 18797 18798 335 18804 18806
refl 3079
law 18808
subst 18796 3079 335 18807 18809
subst 18794 3079 18773 18795 18810
refl 16764
law 18812
subst 18793 335 18773 18811 18813
subst 18772 18774 18594 18792 18814
refl 16765
law 18816
subst 18771 16764 18594 18815 18817
subst 18719 18753 18720 18770 18818
subst 18719 18720 18595 18752 18819
refl 18716
law 18821
subst 18718 16765 18595 18820 18822
= 18462 16801
spec 18027 1 18028
refl 18458
law 18826
subst 18824 8 13 18825 18827
subst 18593 18716 18596 18823 18828
subst 18593 18596 18493 18715 18829
refl 18459
law 18831
subst 18592 18458 18493 18830 18832
subst 18488 18494 18486 18591 18833
subst 18487 18459 18486 18834 18832
+ 18483 18602
+ 8814 127
+ 11607 18837
+ 17 18838
+ 18839 18605
= 18840 1
+ 12113 18482
+ 18480 18842
+ 1 18843
+ 5 18844
+ 9465 18838
+ 12817 18846
+ 5 18847
+ 17 18848
= 18849 1
+ 5 18843
+ 1 18851
+ 17 18847
+ 5 18853
= 18854 8
= 18853 1
+ 5 18842
+ 18480 18857
+ 17 18846
+ 12817 18859
= 18860 18512
+ 17 18519
+ 9465 25
= 18862 18863
+ 5 113
= 18545 18865
all 18866
spec 34 5 2973
spec 18867 12113 18868
spec 18864 18482 18869
refl 18858
law 18871
subst 18861 18857 18484 18870 18872
+ 17 18512
+ 12817 25
= 18874 18875
spec 18867 18480 18868
spec 18876 18842 18877
subst 18856 18858 18485 18873 18878
refl 18852
law 18880
subst 18855 18851 18485 18879 18881
spec 18867 1 18868
spec 32 18843 18883
subst 18850 18852 18486 18882 18884
+ 18482 18602
+ 5 18886
+ 18838 18605
+ 17 18888
= 18889 25
= 18888 1
+ 12113 18481
+ 18480 18892
+ 1 18893
+ 11587 18894
+ 9465 18837
+ 12817 18896
+ 5 18897
+ 11607 18898
= 18899 1
+ 11587 18893
+ 1 18901
+ 11607 18897
+ 5 18903
= 18904 8
= 18903 1
+ 11587 18892
+ 18480 18907
+ 11607 18896
+ 12817 18909
= 18910 18512
+ 11607 18519
+ 11607 1
+ 9465 18913
= 18912 18914
+ 11743 1
+ 5 18916
= 18533 18917
all 18918
spec 34 11587 2973
spec 18919 12113 18920
spec 18915 18481 18921
refl 18908
law 18923
subst 18911 18907 18842 18922 18924
+ 11607 18512
+ 12817 18913
= 18926 18927
spec 18919 18480 18920
spec 18928 18892 18929
subst 18906 18908 18843 18925 18930
refl 18902
law 18932
subst 18905 18901 18843 18931 18933
+ 11607 8
+ 5 18913
= 18935 18936
spec 18919 1 18920
spec 18937 18893 18938
subst 18900 18902 18844 18934 18939
+ 18481 18602
+ 11587 18941
+ 18837 18605
+ 11607 18943
= 18944 18913
= 18943 1
+ 12113 112
+ 18480 18947
+ 1 18948
+ 8812 18949
+ 9465 127
+ 12817 18951
+ 5 18952
+ 8814 18953
= 18954 1
+ 8812 18948
+ 1 18956
+ 8814 18952
+ 5 18958
= 18959 8
= 18958 1
+ 8812 18947
+ 18480 18962
+ 8814 18951
+ 12817 18964
= 18965 18512
+ 8814 18519
+ 9465 18528
= 18967 18968
+ 11037 8
+ 5 11053
= 18970 18971
all 18972
spec 34 8812 2973
spec 18973 12113 18974
spec 18969 112 18975
refl 18963
law 18977
subst 18966 18962 18892 18976 18978
+ 8814 18512
+ 12817 18528
= 18980 18981
spec 18973 18480 18974
spec 18982 18947 18983
subst 18961 18963 18893 18979 18984
refl 18957
law 18986
subst 18960 18956 18893 18985 18987
+ 8814 8
+ 5 18528
= 18989 18990
spec 18973 1 18974
spec 18991 18948 18992
subst 18955 18957 18894 18988 18993
+ 112 18602
+ 8812 18995
+ 127 18605
+ 8814 18997
= 18998 18528
= 18997 1
+ 112 18601
+ 1 19001
+ 127 18604
+ 5 19003
= 19004 8
= 19003 1
+ 112 12113
+ 18480 19007
+ 127 9465
+ 12817 19009
= 19010 18512
= 128 13717
spec 15 112 2973
spec 19012 12113 19013
refl 19008
law 19015
subst 19011 19007 18947 19014 19016
+ 127 18512
+ 12817 128
= 19018 19019
+ 234 8
+ 5 2150
= 19021 19022
all 19023
spec 34 112 2973
spec 19024 18480 19025
spec 19020 12113 19026
subst 19006 19008 18948 19017 19027
refl 19002
law 19029
subst 19005 19001 18948 19028 19030
+ 5 128
= 11081 19032
spec 19024 1 19025
spec 19033 18601 19034
subst 19000 19002 18949 19031 19035
refl 18996
law 19037
subst 18999 18995 18949 19036 19038
+ 18837 1
+ 8814 128
= 19040 19041
+ 11037 5
+ 19043 1
= 19044 18970
all 19045
spec 23 8812 2973
spec 19046 112 19047
spec 19042 18602 19048
subst 18946 18996 18950 19039 19049
subst 18946 18950 18894 18994 19050
refl 18942
law 19052
subst 18945 18941 18894 19051 19053
+ 18838 1
+ 11607 19040
= 19055 19056
spec 18535 18481 18536
spec 19057 18602 19058
subst 18891 18942 18895 19054 19059
subst 18891 18895 18844 18940 19060
refl 18887
law 19062
subst 18890 18886 18844 19061 19063
+ 18839 1
+ 17 19055
= 19065 19066
spec 18547 18482 18548
spec 19067 18602 19068
subst 18841 18887 18845 19064 19069
subst 18841 18845 18486 18885 19070
+ 18483 17345
+ 18839 18472
= 19073 19065
= 18472 1
* 18595 1
* 18598 5
= 19077 1
* 18594 1
+ 55 19079
* 18597 5
+ 238 19081
= 19082 1
+ 1 19079
+ 5 19081
= 19085 8
= 19081 1
* 11586 1
+ 19088 12121
* 11578 5
+ 19090 9473
= 19091 1
+ 18480 12121
+ 12817 9473
= 19094 18512
refl 19093
law 19096
subst 19095 12121 12113 12126 19097
= 19091 12781
= 19090 1
* 127 12113
* 234 9465
= 19102 1
* 12162 234
* 8812 1
* 5 12121
= 19105 19106
spec 85 127 12118
spec 19107 234 19108
* 4240 234
* 8825 375
= 19111 8805
= 12121 12113
spec 66 127 2973
spec 19113 1 19114
refl 19110
law 19116
subst 19112 4240 12162 19115 19117
= 1 19111
spec 12496 1 12497
spec 12069 234 19120
subst 19119 19110 19101 19121 19117
subst 19103 19110 19104 19118 19122
subst 19103 19104 18480 19109 19123
* 127 12121
* 234 9473
= 19126 12121
refl 19125
law 19128
subst 19127 12121 12113 12126 19129
spec 12991 1 12992
subst 19100 19125 19101 19130 19131
subst 19100 19101 18480 19124 19132
refl 19089
law 19134
subst 19099 19088 18480 19133 19135
subst 19092 19093 18601 19098 19136
* 18597 1
+ 12989 8779
= 19138 19139
* 18744 1
+ 13015 59
= 19141 19142
all 19143
spec 80 11586 2973
spec 19144 234 19145
spec 19140 1 19146
subst 19087 19089 18601 19137 19147
refl 19084
law 19149
subst 19086 19079 18601 19148 19150
+ 1 19081
= 19082 19152
refl 19080
law 19154
subst 19153 55 1 12783 19155
subst 19083 19084 18602 19151 19156
* 18598 1
+ 55 19138
= 19158 19159
spec 11008 18594 11009
spec 19160 1 19161
subst 19078 19080 18602 19157 19162
= 18472 64
subst 19164 16765 18595 18820 18475
subst 19075 19076 18602 19163 19165
refl 19072
law 19167
subst 19074 17345 18602 19166 19168
+ 1 18472
= 18478 19170
= 18469 1
= 18469 13717
= 18468 1
= 18468 70
refl 18465
law 19176
subst 19175 16765 18595 18820 19177
subst 19174 18628 18490 18668 19178
refl 18466
law 19180
subst 19173 18465 18490 19179 19181
subst 19172 18515 18483 18551 19182
+ 18466 17345
refl 19184
law 19185
subst 19171 18466 18483 19183 19186
subst 18479 19072 18836 19169 19187
subst 18479 18836 18486 19071 19188
subst 18479 18486 18459 18835 19189
subst 18471 17345 17 18477 19190
subst 18464 18466 375 18467 19191
mp 18460 18461 19192
intro 19193
mp 18457 2973 19194
intro 19195
gen 19196
mp 18452 2973 19197
intro 19198
dne 19199
mp 18449 2973 19200
intro 19201
gen 19202
mp 688 18444 19203
intro 19204
dne 19205
mp 702 18438 19206
intro 19207
intro 19208
intro 19209
gen 19210
gen 19211
gen 19212
gen 19213
gen 19214
mp 712 18431 19215
intro 19216
+ 4151 17
* 883 19218
+ 112 19219
= 19220 1
* 1 8797
* 112 112
* 17 19223
* 1 19224
+ 17 8797
+ 5 19226
+ 19225 19227
+ 19222 19228
+ 11574 19229
+ 64 19230
* 5 19218
+ 19232 112
* 19233 335
+ 19234 17
= 1 19235
= 19235 1
+ 19225 19226
+ 19222 19238
+ 11574 19239
+ 64 19240
+ 19241 5
* 112 127
* 5 19243
* 127 127
* 112 19245
* 5 19246
+ 112 19243
+ 19247 19248
+ 19244 19249
+ 11619 19250
+ 8795 19251
+ 19252 17
= 19253 1
+ 19240 5
+ 64 19255
+ 19251 17
+ 8795 19257
= 19258 12337
= 19257 1
+ 19239 5
+ 11574 19261
+ 19250 17
+ 11619 19263
= 19264 11648
= 19263 1
+ 19238 5
+ 19222 19267
+ 19249 17
+ 19244 19269
+ 19244 1
= 19270 19271
= 19269 1
+ 19226 5
+ 19225 19274
+ 19248 17
+ 19247 19276
+ 19247 1
= 19277 19278
= 19276 1
+ 5 8797
+ 17 19281
+ 112 25
+ 17 113
= 19283 19284
all 19033
spec 34 17 2973
spec 19286 5 19287
spec 19285 8797 19288
+ 17 12315
+ 19243 17
+ 112 19291
= 19292 113
+ 19243 1
+ 1 19243
= 19294 19295
spec 15 8797 2973
spec 19296 5 19297
refl 19290
law 19299
subst 19293 12315 19281 19298 19300
+ 19248 1
+ 112 19294
= 19302 19303
spec 11083 8797 11084
spec 19304 5 19305
subst 19280 19290 19282 19301 19306
subst 19280 19282 19227 19289 19307
refl 19275
law 19309
subst 19279 19274 19227 19308 19310
+ 19249 1
+ 19247 19302
= 19312 19313
* 234 234
* 127 19315
* 17 19316
+ 19317 5
+ 19318 1
+ 19317 8
= 19319 19320
all 19321
spec 23 19225 2973
spec 19322 19226 19323
spec 19314 5 19324
subst 19273 19275 19228 19311 19325
refl 19268
law 19327
subst 19272 19267 19228 19326 19328
+ 19250 1
+ 19244 19312
= 19330 19331
* 17 11586
+ 19333 5
+ 19334 1
+ 19333 8
= 19335 19336
all 19337
spec 23 19222 2973
spec 19338 19238 19339
spec 19332 5 19340
subst 19266 19268 19229 19329 19341
refl 19262
law 19343
subst 19265 19261 19229 19342 19344
+ 19251 1
+ 11619 19330
= 19346 19347
spec 12024 19239 12025
spec 19348 5 19349
subst 19260 19262 19230 19345 19350
refl 19256
law 19352
subst 19259 19255 19230 19351 19353
+ 19252 1
+ 8795 19346
= 19355 19356
spec 13246 19240 13247
spec 19357 5 19358
subst 19254 19256 19231 19354 19359
= 19235 42
= 19234 1
+ 19222 17
+ 64 19363
* 19364 3274
+ 19244 112
+ 8795 19366
* 19367 18773
= 19368 1
+ 64 11574
+ 19370 19239
+ 8795 11619
+ 19372 1
+ 8795 11648
= 19373 19374
spec 13246 11574 13247
spec 19375 19239 19376
* 64 3274
* 19363 3274
+ 19378 19379
* 8795 18773
* 19366 18773
+ 19381 19382
= 19383 1
+ 19370 19379
+ 19372 19382
= 19386 19373
= 19382 1
+ 19222 19225
+ 19389 19226
+ 19244 19247
+ 19391 1
+ 19244 19278
= 19392 19393
spec 19338 19225 19339
spec 19394 19226 19395
* 19222 3274
* 17 3274
+ 19397 19398
* 19244 18773
* 112 18773
+ 19400 19401
= 19402 1
+ 19389 19398
+ 19391 19401
= 19405 19392
= 19401 1
+ 18640 8797
* 112 51
+ 19409 19243
= 19410 19295
spec 53 17 2973
refl 19408
law 19413
subst 19411 18640 17 19412 19414
* 112 456
+ 19409 478
= 19416 19417
* 127 8
* 127 5
+ 19420 4240
= 19419 19421
all 19422
spec 74 17 2973
spec 19423 51 19424
spec 19418 112 19425
subst 19407 19408 19226 19415 19426
refl 19404
law 19428
subst 19406 19398 19226 19427 19429
+ 1 19401
= 19402 19431
= 19400 1
* 19222 51
* 19222 112
+ 19434 19435
* 19244 51
* 19244 127
+ 19437 19438
= 19439 1
+ 19222 19435
+ 19244 19438
= 19442 19271
= 19438 1
* 8797 112
* 1 19445
* 19243 127
* 5 19447
= 19448 59
* 19243 1
* 112 4240
= 19450 19451
* 19420 1
* 127 59
= 19453 19454
all 19455
spec 86 17 2973
spec 19456 112 19457
spec 19452 112 19458
refl 19446
law 19460
subst 19449 19445 19224 19459 19461
* 19244 1
* 5 19450
= 19463 19464
spec 85 8797 12118
spec 19465 112 19466
subst 19444 19446 19225 19462 19467
refl 19441
law 19469
subst 19443 19435 19225 19468 19470
+ 1 19438
= 19439 19472
spec 53 19222 2973
refl 19436
law 19475
subst 19473 19434 19222 19474 19476
subst 19440 19441 19389 19471 19477
* 19244 456
+ 19437 19463
= 19479 19480
* 19333 8
* 19333 5
* 19333 1
+ 19483 19484
= 19482 19485
all 19486
spec 74 19222 2973
spec 19487 51 19488
spec 19481 112 19489
subst 19433 19436 19389 19478 19490
refl 19399
law 19492
subst 19432 19397 19389 19491 19493
subst 19403 19404 19390 19430 19494
* 19366 1
+ 19463 478
= 19496 19497
* 19334 1
+ 19484 59
= 19499 19500
all 19501
spec 80 19222 2973
spec 19502 17 19503
spec 19498 3274 19504
subst 19388 19399 19390 19495 19505
subst 19388 19390 19239 19396 19506
refl 19385
law 19508
subst 19387 19379 19239 19507 19509
+ 1 19382
= 19383 19511
= 19381 1
* 64 51
+ 19514 12262
* 8795 51
+ 19516 12265
= 19517 1
+ 64 12262
+ 8795 12265
= 19520 12337
refl 19519
law 19522
subst 19521 12262 11574 12307 19523
+ 1 12265
= 19517 19525
spec 53 64 2973
refl 19515
law 19528
subst 19526 19514 64 19527 19529
subst 19518 19519 19370 19524 19530
* 8795 456
+ 19516 12303
= 19532 19533
spec 13206 51 13207
spec 19534 112 19535
subst 19513 19515 19370 19531 19536
refl 19380
law 19538
subst 19512 19378 19370 19537 19539
subst 19384 19385 19371 19510 19540
* 19367 1
+ 12303 19496
= 19542 19543
spec 12319 19363 12320
spec 19544 3274 19545
subst 19369 19380 19371 19541 19546
subst 19369 19371 19241 19377 19547
* 19364 373
* 19367 335
= 19550 19542
= 335 1
spec 19012 51 19013
= 1 3079
= 3079 1
s 8480
= 18798 193
add0 112
law 19558
refl 19556
law 19560
subst 19557 8480 112 19559 19561
addS 112 0
law 19563
subst 19555 19556 373 19562 19564
refl 2991
law 19566
subst 19554 2991 373 19565 19567
subst 19552 2991 3274 19553 19568
refl 19549
law 19570
subst 19551 373 3274 19569 19571
* 1 335
= 19234 19573
= 19233 1
+ 64 19222
+ 19576 17
+ 8795 19244
+ 19578 1
+ 8795 19271
= 19579 19580
spec 13246 19222 13247
spec 19581 17 19582
= 19233 2981
= 19232 1
* 1 19281
* 5 25
+ 8795 59
= 19587 19588
spec 73 5 18686
spec 19589 8797 19590
= 19232 59
= 19218 1
= 19218 42
= 4240 12162
spec 66 112 2973
spec 19595 17 19596
refl 668
law 19598
subst 19594 572 8797 19597 19599
subst 19593 12315 19281 19298 19600
refl 671
law 19602
subst 19592 668 19281 19601 19603
subst 19585 19586 19576 19591 19604
refl 672
law 19606
subst 19584 671 19576 19605 19607
subst 19575 19577 19364 19583 19608
refl 673
law 19610
subst 19574 672 19364 19609 19611
subst 19362 19549 19365 19572 19612
subst 19362 19365 19241 19548 19613
refl 674
law 19615
subst 19361 673 19241 19614 19616
subst 19237 19242 19231 19360 19617
subst 19236 674 19231 19618 19616
+ 19225 19281
+ 19222 19620
+ 11574 19621
+ 64 19622
+ 17 19623
+ 17 19243
+ 19247 19625
+ 19244 19626
+ 11619 19627
+ 8795 19628
+ 112 19629
= 19630 1
+ 17 19622
+ 64 19632
+ 112 19628
+ 8795 19634
= 19635 12337
= 19634 1
+ 17 19621
+ 11574 19638
+ 112 19627
+ 11619 19640
= 19641 11648
= 19640 1
+ 17 19620
+ 19222 19644
+ 112 19626
+ 19244 19646
= 19647 19271
= 19646 1
+ 19225 19282
+ 112 19625
+ 19247 19651
= 19652 19278
refl 19650
law 19654
subst 19653 19282 19227 19289 19655
+ 112 19278
+ 19247 113
= 19657 19658
spec 19286 19225 19287
spec 19659 19281 19660
subst 19649 19650 19228 19656 19661
refl 19645
law 19663
subst 19648 19644 19228 19662 19664
+ 112 19271
+ 19244 113
= 19666 19667
spec 19286 19222 19287
spec 19668 19620 19669
subst 19643 19645 19229 19665 19670
refl 19639
law 19672
subst 19642 19638 19229 19671 19673
+ 112 11648
+ 11619 113
= 19675 19676
spec 19286 11574 19287
spec 19677 19621 19678
subst 19637 19639 19230 19674 19679
refl 19633
law 19681
subst 19636 19632 19230 19680 19682
+ 112 12337
+ 8795 113
= 19684 19685
spec 19286 64 19287
spec 19686 19622 19687
subst 19631 19633 19231 19683 19688
= 19220 113
= 19219 1
+ 1 8829
+ 51 19692
* 19693 19281
+ 5 11584
+ 51 19695
* 19696 19625
= 19697 1
+ 11574 19389
+ 64 19699
+ 19281 19700
+ 11619 19391
+ 8795 19702
+ 19625 19703
= 19704 1
+ 19225 8797
+ 19222 19706
+ 11574 19707
+ 64 19708
+ 5 19709
+ 19247 19243
+ 19244 19711
+ 11619 19712
+ 8795 19713
+ 17 19714
= 19715 1
+ 5 19708
+ 64 19717
+ 17 19713
+ 8795 19719
= 19720 12337
= 19719 1
+ 5 19707
+ 11574 19723
+ 17 19712
+ 11619 19725
= 19726 11648
= 19725 1
+ 5 19706
+ 19222 19729
+ 17 19711
+ 19244 19731
= 19732 19271
+ 17 19278
+ 19247 25
= 19734 19735
spec 18867 19225 18868
spec 19736 8797 19737
refl 19730
law 19739
subst 19733 19729 19620 19738 19740
+ 17 19271
+ 19244 25
= 19742 19743
spec 18867 19222 18868
spec 19744 19706 19745
subst 19728 19730 19621 19741 19746
refl 19724
law 19748
subst 19727 19723 19621 19747 19749
+ 17 11648
+ 11619 25
= 19751 19752
spec 18867 11574 18868
spec 19753 19707 19754
subst 19722 19724 19622 19750 19755
refl 19718
law 19757
subst 19721 19717 19622 19756 19758
+ 17 12337
+ 8795 25
= 19760 19761
spec 18867 64 18868
spec 19762 19708 19763
subst 19716 19718 19623 19759 19764
+ 8797 19700
+ 5 19766
+ 19243 19703
+ 17 19768
= 19769 25
= 19768 1
+ 8797 19699
+ 64 19772
+ 19243 19702
+ 8795 19774
= 19775 12337
= 19774 1
+ 8797 19389
+ 11574 19778
+ 19243 19391
+ 11619 19780
= 19781 11648
= 19780 1
+ 8797 19225
+ 19222 19784
+ 19243 19247
+ 19244 19786
= 19787 19271
spec 19296 19225 19297
refl 19785
law 19790
subst 19788 19784 19706 19789 19791
+ 19243 19271
+ 19244 19294
= 19793 19794
+ 11586 8
+ 11586 1
+ 5 19797
= 19796 19798
all 19799
spec 34 8797 2973
spec 19800 19222 19801
spec 19795 19225 19802
subst 19783 19785 19707 19792 19803
refl 19779
law 19805
subst 19782 19778 19707 19804 19806
+ 19243 11648
+ 11619 19294
= 19808 19809
spec 19800 11574 19801
spec 19810 19389 19811
subst 19777 19779 19708 19807 19812
refl 19773
law 19814
subst 19776 19772 19708 19813 19815
+ 19243 12337
+ 8795 19294
= 19817 19818
spec 19800 64 19801
spec 19819 19699 19820
subst 19771 19773 19709 19816 19821
refl 19767
law 19823
subst 19770 19766 19709 19822 19824
+ 19625 1
+ 17 19294
= 19826 19827
spec 18547 8797 18548
spec 19828 19700 19829
subst 19705 19767 19710 19825 19830
subst 19705 19710 19623 19765 19831
* 51 19281
* 19692 19281
+ 19833 19834
* 51 19625
* 19695 19625
+ 19836 19837
= 19838 1
+ 19281 19834
+ 19625 19837
= 19841 19826
= 19837 1
+ 11574 19225
+ 19576 19844
+ 11619 19247
+ 19578 19846
= 19847 1
+ 19222 19844
+ 64 19849
+ 19244 19846
+ 8795 19851
= 19852 12337
+ 19244 11648
+ 11619 19271
= 19854 19855
+ 19333 1
+ 5 19857
= 19336 19858
all 19859
spec 34 19222 2973
spec 19860 11574 19861
spec 19856 19225 19862
refl 19850
law 19864
subst 19853 19849 19699 19863 19865
spec 19581 19844 19582
subst 19848 19850 19700 19866 19867
* 8829 19281
+ 19586 19869
* 5 19625
* 11584 19625
+ 19871 19872
= 19873 1
+ 19576 19869
+ 19578 19872
= 19876 19579
= 19872 1
* 8829 5
* 8829 8797
+ 19879 19880
* 11584 17
* 11584 19243
+ 19882 19883
= 19884 1
+ 11574 19880
+ 11619 19883
= 19887 11648
= 19883 1
* 112 8797
* 1 19890
* 127 19243
* 5 19892
= 19893 59
= 19892 1
* 572 112
* 4151 127
= 19897 12162
refl 19896
law 19899
subst 19898 572 8797 19597 19900
= 1 19897
* 4151 1
* 127 478
= 19903 19904
spec 12070 17 12071
spec 19905 112 19906
subst 19902 19896 19890 19907 19900
subst 19895 19896 19445 19901 19908
subst 19895 19445 19224 19459 19909
refl 19891
law 19911
subst 19894 19890 19224 19910 19912
* 11584 1
* 5 4240
= 19914 19915
spec 85 112 12118
spec 19916 8797 19917
subst 19889 19891 19225 19913 19918
refl 19886
law 19920
subst 19888 19880 19225 19919 19921
+ 1 19883
= 19884 19923
= 19882 1
* 1 148
* 5 146
= 19927 59
spec 19595 5 19596
refl 19926
law 19930
subst 19928 148 5337 19929 19931
spec 19916 5 19917
subst 19925 19926 11574 19932 19933
refl 19881
law 19935
subst 19924 19879 11574 19934 19936
subst 19885 19886 19844 19922 19937
* 11584 25
+ 19882 19914
= 19939 19940
* 8790 8
* 8790 5
* 8790 1
+ 19943 19944
= 19942 19945
all 19946
spec 74 8829 2973
spec 19947 5 19948
spec 19941 8797 19949
subst 19878 19881 19844 19938 19950
refl 19875
law 19952
subst 19877 19869 19844 19951 19953
+ 1 19872
= 19873 19955
refl 19870
law 19957
subst 19956 19586 19576 19591 19958
subst 19874 19875 19845 19954 19959
* 19695 1
+ 59 19914
= 19961 19962
spec 79 8829 18711
spec 19963 19281 19964
subst 19843 19870 19845 19960 19965
subst 19843 19845 19700 19868 19966
refl 19840
law 19968
subst 19842 19834 19700 19967 19969
+ 1 19837
= 19838 19971
= 19836 1
* 51 8797
+ 238 19974
* 51 19243
+ 5322 19976
= 19977 1
+ 5 19974
+ 17 19976
= 19980 25
spec 56 8797 2973
refl 19979
law 19983
subst 19981 19974 8797 19982 19984
+ 1 19976
= 19977 19986
refl 19975
law 19988
subst 19987 238 5 12402 19989
subst 19978 19979 19281 19985 19990
* 51 25
+ 5322 55
= 19992 19993
spec 12239 5 12240
spec 19994 8797 19995
subst 19973 19975 19281 19991 19996
refl 19835
law 19998
subst 19972 19833 19281 19997 19999
subst 19839 19840 19701 19970 20000
* 19696 1
+ 55 19961
= 20002 20003
spec 11008 19692 11009
spec 20004 19281 20005
subst 19698 19835 19701 20001 20006
subst 19698 19701 19623 19832 20007
* 19693 668
* 19696 19218
= 20010 20002
refl 20009
law 20012
subst 20011 668 19281 19601 20013
* 1 19218
= 19219 20015
= 883 1
+ 19692 51
+ 19695 51
= 20019 1
+ 51 8829
+ 1 20021
+ 5 456
= 20023 3286
spec 34 1 2973
spec 33 51 20025
spec 20024 8829 20026
+ 8829 51
+ 1 20028
+ 11584 51
+ 5 20030
= 20031 8
+ 11584 1
+ 1 11584
= 20033 20034
spec 15 8829 2973
spec 20035 51 20036
refl 20029
law 20038
subst 20032 20028 20021 20037 20039
+ 19695 1
+ 5 20033
= 20041 20042
spec 22 8829 18588
spec 20043 51 20044
subst 20020 20029 20022 20040 20045
subst 20020 20022 19693 20027 20046
s 19692
= 1 20019
+ 19692 0
s 20050
+ 19695 0
s 20052
= 20053 193
add0 19692
law 20055
refl 20051
law 20057
subst 20054 20050 19692 20056 20058
addS 19692 0
law 20060
subst 20020 20051 20048 20059 20061
refl 20018
law 20063
subst 20049 20018 20048 20062 20064
= 883 193
= 786 1
* 3274 1
* 18773 5
= 20069 1
+ 55 478
+ 238 19420
= 20072 1
+ 1 478
+ 5 19420
= 20075 8
spec 19595 1 19596
refl 20074
law 20078
subst 20076 478 8829 20077 20079
+ 1 19420
= 20072 20081
refl 20071
law 20083
subst 20082 55 1 12783 20084
subst 20073 20074 19692 20080 20085
* 18773 1
+ 55 4240
= 20087 20088
spec 11008 112 11009
spec 20089 1 20090
subst 20070 20071 19692 20086 20091
= 786 64
refl 527
law 20094
subst 20093 373 3274 19569 20095
subst 20067 20068 19692 20092 20096
refl 667
law 20098
subst 20066 527 19692 20097 20099
subst 20017 20048 20018 20065 20100
subst 20017 20018 19693 20047 20101
refl 669
law 20103
subst 20016 667 19693 20102 20104
subst 19691 20009 19694 20014 20105
subst 19691 19694 19623 20008 20106
refl 670
law 20108
subst 19690 669 19623 20107 20109
subst 19221 19624 19231 19689 20110
subst 19221 19231 674 19619 20111
gen 20112
gen 20113
gen 20114
gen 20115
mp 679 19217 20116
intro 20117
imp 646 18054
all 20119
imp 20120 89
all 20121
imp 20122 89
imp 204 20123
all 20124
spec 20124 1 2973
spec 92 1 2973
mp 92 20126 20127
intro 20128
imp 526 18054
all 20130
imp 20131 89
all 20132
imp 20133 89
imp 602 20134
imp 20124 20135
all 20136
imp 1230 657
all 20138
imp 20139 89
all 20140
imp 20141 89
imp 97 20142
ind 20124
* 6 112
s 20145
* 20146 1
* 259 0
s 20148
= 20147 20149
imp 20150 89
all 20151
imp 20152 89
imp 1230 20153
all 20154
spec 20140 0 2973
spec 181 1 2973
imp 97 186
imp 440 20158
imp 108 14271
imp 1731 20160
all 20161
spec 125 193 2973
spec 20162 0 20163
spec 20159 1 20164
mp 1230 20165 2973
mp 97 20166 6589
mp 180 20157 20167
intro 20168
dne 20169
intro 20170
gen 20171
mp 20155 20156 20172
intro 20173
intro 20174
mp 20143 20144 20175
spec 17304 5 17305
mp 102 20177 17307
mp 602 20178 2973
mp 204 2973 20179
* 16796 17
s 20181
= 18064 20182
imp 20183 89
all 20184
imp 20185 89
imp 8287 20186
all 20187
imp 20188 89
all 20189
imp 20190 89
* 607 5
= 20192 18230
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
* 736 5
= 20199 18241
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 2357 20206
imp 8106 20207
imp 16794 20208
imp 5934 20209
imp 16374 16844
imp 469 20211
all 20212
* 902 5
s 18266
= 20214 20215
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
all 20220
imp 20221 89
imp 602 20222
imp 3314 20223
imp 20213 20224
imp 16840 20225
all 20226
= 456 337
imp 20228 89
all 20229
imp 20230 89
= 59 298
imp 20232 89
all 20233
imp 20234 89
imp 587 20235
imp 469 20236
all 20237
* 934 5
* 16106 1
s 20240
= 20239 20241
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 602 20248
imp 598 20249
imp 20238 20250
imp 20231 20251
all 20252
all 20253
spec 623 112 2973
spec 20254 17 20255
spec 20227 17 20256
spec 20210 5 20257
mp 583 20258 2973
mp 594 20259 2973
mp 5379 20260 5428
mp 955 20261 2973
= 7 296
imp 20263 89
all 20264
imp 20265 89
* 18371 17
s 20267
= 18399 20268
imp 20269 89
all 20270
imp 20271 89
imp 20266 20272
all 20273
imp 20274 89
all 20275
imp 20276 89
= 7 376
imp 20278 89
all 20279
imp 20280 89
* 17057 1
* 17088 17
s 20283
= 20282 20284
imp 20285 89
all 20286
imp 20287 89
imp 20281 20288
all 20289
imp 20290 89
all 20291
imp 20292 89
* 127 20268
+ 20294 17
* 18371 20295
s 20296
= 18399 20297
imp 20298 89
all 20299
imp 20300 89
imp 20266 20301
all 20302
* 17 18230
+ 20304 1
spec 20291 20305 2973
* 934 1
= 20307 5
imp 20308 89
all 20309
imp 20310 89
s 18472
* 18113 20312
* 112 20312
+ 20314 5
* 16796 20315
s 20316
= 1 20297
* 18371 1
s 20319
* 127 20320
+ 20321 1
* 18371 20322
s 20323
* 18373 20320
= 20324 20325
* 17088 1
s 20327
* 5 20328
+ 20329 1
* 17088 20330
s 20331
* 17088 5
s 20333
* 20334 20328
= 20332 20335
all 20336
spec 634 16796 2973
spec 20337 112 20338
spec 20326 5 20339
refl 20317
law 20341
subst 20318 20317 20313 20340 20342
imp 6909 89
* 18373 20268
= 18399 20345
imp 20346 89
all 20347
imp 20348 89
* 17088 234
s 20350
= 20307 20351
imp 20352 89
all 20353
imp 20354 89
* 20351 5
= 20307 20356
imp 20357 89
all 20358
imp 20359 89
imp 20355 20360
= 18323 17
imp 20362 89
all 20363
imp 20364 89
= 18323 69
imp 20366 89
all 20367
imp 20368 89
imp 20365 20369
all 20370
* 193 375
s 20372
spec 489 20373 2973
spec 20371 18113 20374
spec 20361 20312 20375
= 20282 20351
imp 20377 89
all 20378
imp 20379 89
imp 2610 20380
spec 20381 1 2973
spec 209 127 18005
spec 492 1 2973
spec 491 127 20384
mp 20266 20385 2973
mp 4768 20383 20386
mp 20344 20387 2973
mp 2549 20382 20388
mp 18403 20376 20389
mp 20349 2973 20390
intro 20391
* 17088 112
s 20393
* 20351 20394
= 20282 20395
imp 20396 89
all 20397
imp 20398 89
subst 4242 1 127 2973 4354
* 376 298
s 20401
* 20402 1
= 20403 5
imp 20404 89
all 20405
imp 20406 89
* 20312 18113
= 1 20345
* 18373 1
* 1 18373
= 20410 20411
spec 66 18113 2973
spec 20412 20312 20413
refl 20313
law 20415
subst 20409 20313 20408 20414 20416
* 16076 1
= 20418 20268
imp 20419 89
all 20420
imp 20421 89
= 20403 20394
imp 20423 89
all 20424
imp 20425 89
* 20394 5
= 20403 20427
imp 20428 89
all 20429
imp 20430 89
imp 20426 20431
* 338 327
s 20433
* 20434 1
= 20435 17
imp 20436 89
all 20437
imp 20438 89
= 20435 69
imp 20440 89
all 20441
imp 20442 89
imp 20439 20443
all 20444
spec 489 16047 2973
spec 20445 20312 20446
spec 20432 18113 20447
* 16047 17
= 20449 20312
spec 20420 17 2973
mp 20450 20451 2973
intro 20452
mp 20422 20448 20453
subst 20407 20408 20313 20417 20454
subst 20399 127 1 20400 20455
mp 20349 2973 20456
intro 20457
mp 20344 20392 20458
intro 20459
dne 20460
subst 20311 20313 20317 20343 20461
intro 20462
gen 20463
mp 20303 20306 20464
intro 20465
mp 20293 2973 20466
intro 20467
gen 20468
mp 20195 2973 20469
intro 20470
dne 20471
mp 20277 2973 20472
intro 20473
gen 20474
mp 20198 20262 20475
intro 20476
dne 20477
mp 20191 2973 20478
intro 20479
gen 20480
mp 20122 20180 20481
intro 20482
dne 20483
intro 20484
intro 20485
gen 20486
mp 20137 20176 20487
mp 20125 20129 20488
intro 20489
intro 20490
gen 20491
gen 20492
mp 666 20118 20493
intro 20494
s 148
* 17 20496
+ 20497 5
* 112 20498
s 20499
= 20500 1
* 17 17
* 5 20502
* 1 20503
+ 5372 8795
+ 20504 20505
+ 51 20506
s 572
* 20508 20496
= 1 20509
= 20509 1
+ 51 8795
+ 51 5372
* 20512 20513
+ 51 8797
+ 51 5337
* 20515 20516
= 20517 1
+ 20504 8795
+ 20513 20519
* 5 19224
+ 20521 8797
+ 20516 20522
= 20523 1
+ 5372 20519
+ 51 20525
+ 5337 20522
+ 51 20527
= 20528 456
+ 20521 1
+ 5337 20530
+ 20521 5338
= 20531 20532
+ 5347 8
+ 5 5352
= 20534 20535
all 20536
spec 34 5372 2973
spec 20537 20504 20538
spec 20533 8795 20539
refl 20526
law 20541
subst 20529 20525 20506 20540 20542
+ 20516 1
+ 51 5338
= 20544 20545
spec 3288 5372 3289
spec 20546 20519 20547
subst 20524 20526 20507 20543 20548
* 51 20513
* 8795 20513
+ 20550 20551
* 51 20516
* 8797 20516
+ 20553 20554
= 20555 1
+ 20513 20551
+ 20516 20554
= 20558 20544
= 20554 1
+ 8795 20504
+ 8797 1
+ 1 8797
= 20562 20563
spec 15 8795 2973
spec 20564 20504 20565
* 8795 5372
+ 19516 20567
* 8797 51
* 8797 5337
+ 20569 20570
= 20571 1
+ 8795 20567
+ 8797 20570
= 20574 20562
= 20570 1
* 1 20502
* 5 20577
* 5 19223
* 17 20579
= 20580 1
* 64 20502
spec 12305 20502 12306
* 59 20502
* 69 19223
* 1 19223
= 20585 20586
refl 20584
law 20588
subst 20587 59 64 5978 20589
= 1 20585
spec 84 20502 12352
subst 20591 20584 20578 20592 20589
subst 20581 20584 20582 20590 20593
subst 20581 20582 20504 20583 20594
* 17 5372
* 5 20596
* 112 5337
* 17 20598
= 20599 70
= 20598 1
* 5372 17
* 5337 1
* 5 478
= 20603 20604
spec 85 17 12118
spec 20605 17 20606
* 70 17
* 148 112
= 20609 8829
spec 8852 1 8853
refl 20608
law 20612
subst 20610 70 5372 20611 20613
= 1 20609
spec 19456 1 19457
spec 8820 17 20616
subst 20615 20608 20596 20617 20613
subst 20601 20608 20602 20614 20618
subst 20601 20602 20577 20607 20619
refl 20597
law 20621
subst 20600 20596 20577 20620 20622
spec 8863 5372 8864
subst 20576 20597 20578 20623 20624
subst 20576 20578 20504 20595 20625
refl 20573
law 20627
subst 20575 20567 20504 20626 20628
+ 1 20570
= 20571 20630
spec 53 8795 2973
refl 20568
law 20633
subst 20631 19516 8795 20632 20634
subst 20572 20573 20561 20629 20635
* 8797 456
+ 20569 8861
= 20637 20638
* 19243 8
* 19243 5
+ 20641 19450
= 20640 20642
all 20643
spec 74 8795 2973
spec 20644 51 20645
spec 20639 5372 20646
subst 20560 20568 20561 20636 20647
subst 20560 20561 20519 20566 20648
refl 20557
law 20650
subst 20559 20551 20519 20649 20651
+ 1 20554
= 20555 20653
= 20553 1
* 51 51
* 51 5372
+ 20656 20657
* 51 5337
+ 20656 20659
= 20660 1
+ 51 20657
+ 51 20659
= 20663 456
spec 56 5372 2973
refl 20662
law 20666
subst 20664 20657 5372 20665 20667
+ 1 20659
= 20660 20669
spec 56 51 2973
refl 20658
law 20672
subst 20670 20656 51 20671 20673
subst 20661 20662 20513 20668 20674
* 51 456
+ 20656 55
= 20676 20677
spec 12239 51 12240
spec 20678 5372 20679
subst 20655 20658 20513 20675 20680
refl 20552
law 20682
subst 20654 20550 20513 20681 20683
subst 20556 20557 20520 20652 20684
* 20515 1
+ 55 8861
= 20686 20687
spec 11008 8795 11009
spec 20688 20513 20689
subst 20518 20552 20520 20685 20690
subst 20518 20520 20507 20549 20691
* 20512 625
* 20515 20496
= 20694 20686
= 20496 1
+ 5372 51
+ 1 5337
= 5338 20698
spec 15 5372 2973
spec 20699 51 20700
s 5372
+ 5337 51
= 1 20703
= 20703 1
+ 5372 0
s 20706
+ 5337 0
s 20708
= 20709 193
add0 5372
law 20711
refl 20707
law 20713
subst 20710 20706 5372 20712 20714
addS 5372 0
law 20716
subst 20705 20707 20702 20715 20717
refl 20697
law 20719
subst 20704 20697 20702 20718 20720
= 20496 193
refl 625
law 20723
subst 20722 70 5372 20611 20724
subst 20696 20702 20697 20721 20725
subst 20696 20697 20513 20701 20726
refl 20693
law 20728
subst 20695 625 20513 20727 20729
* 1 20496
= 20509 20731
= 20508 1
+ 8795 51
spec 20564 51 20565
s 8795
+ 8797 51
= 1 20737
= 20737 1
+ 8795 0
s 20740
+ 8797 0
s 20742
= 20743 193
add0 8795
law 20745
refl 20741
law 20747
subst 20744 20740 8795 20746 20748
addS 8795 0
law 20750
subst 20739 20741 20736 20749 20751
refl 20734
law 20753
subst 20738 20734 20736 20752 20754
= 20508 193
refl 630
law 20757
subst 20756 69 8795 8854 20758
subst 20733 20736 20734 20755 20759
subst 20733 20734 20512 20735 20760
refl 631
law 20762
subst 20732 630 20512 20761 20763
subst 20511 20693 20514 20730 20764
subst 20511 20514 20507 20692 20765
subst 20510 631 20507 20766 20763
+ 20506 51
+ 5337 8797
+ 20521 20769
+ 20770 51
= 20771 1
+ 51 20505
+ 20504 20773
+ 20521 456
+ 51 20530
= 20775 20776
* 17 19246
+ 20778 8
+ 20778 1
+ 5 20780
= 20779 20781
all 20782
spec 34 20504 2973
spec 20783 51 20784
spec 20777 20505 20785
+ 20505 51
+ 20504 20787
+ 20769 51
+ 20521 20789
= 20790 20530
= 20789 1
+ 5372 20512
+ 5337 456
= 20794 20545
spec 20537 51 20538
spec 20795 8795 20796
+ 5372 20734
+ 5337 20737
= 20799 5338
refl 20798
law 20801
subst 20800 20734 20512 20735 20802
+ 20769 1
+ 5337 20562
= 20804 20805
+ 5347 5
+ 20807 1
= 20808 20534
all 20809
spec 23 5372 2973
spec 20810 8795 20811
spec 20806 51 20812
subst 20792 20798 20793 20803 20813
subst 20792 20793 20773 20797 20814
refl 20788
law 20816
subst 20791 20787 20773 20815 20817
+ 20770 1
+ 20521 20804
= 20819 20820
+ 20778 5
+ 20822 1
= 20823 20779
all 20824
spec 23 20504 2973
spec 20825 20505 20826
spec 20821 51 20827
subst 20772 20788 20774 20818 20828
subst 20772 20774 20507 20786 20829
s 20506
= 1 20771
+ 20506 0
s 20833
+ 20770 0
s 20835
= 20836 193
add0 20506
law 20838
refl 20834
law 20840
subst 20837 20833 20506 20839 20841
addS 20506 0
law 20843
subst 20772 20834 20831 20842 20844
refl 20768
law 20846
subst 20832 20768 20831 20845 20847
= 20500 193
= 20499 1
* 1 8795
+ 20851 5
+ 1 20852
* 17 20853
* 5 8797
+ 20855 17
+ 5 20856
* 112 20857
= 20858 1
* 17 20852
+ 70 20860
* 112 20856
+ 148 20862
= 20863 1
+ 5372 20860
+ 5337 20862
= 20866 5338
= 20862 1
* 17 20851
+ 20869 69
* 112 20855
+ 20871 572
= 20872 1
+ 20504 69
+ 20521 572
= 20875 20530
refl 20874
law 20877
subst 20876 69 8795 8854 20878
+ 1 572
= 20872 20880
= 20871 1
* 17 8795
* 1 20883
* 5 19890
= 20885 59
= 19890 1
* 8795 17
spec 8863 17 8864
* 69 17
= 19896 8829
refl 20890
law 20892
subst 20891 69 8795 8854 20893
= 1 19896
* 572 1
* 112 70
= 20896 20897
spec 19456 5 19457
spec 20898 17 20899
subst 20895 20890 20883 20900 20893
subst 20887 20890 20888 20894 20901
subst 20887 20888 20503 20889 20902
refl 20884
law 20904
subst 20886 20883 20503 20903 20905
* 5372 8795
spec 20605 8795 20606
* 70 8795
* 148 8797
= 20910 19222
refl 20909
law 20912
subst 20911 70 5372 20611 20913
= 1 20910
spec 8820 8795 20616
subst 20915 20909 20869 20916 20913
subst 20882 20909 20907 20914 20917
subst 20882 20907 20884 20908 20918
subst 20882 20884 20504 20906 20919
refl 20870
law 20921
subst 20881 20869 20504 20920 20922
subst 20873 20874 20519 20879 20923
+ 20855 1
* 112 20925
+ 20871 478
= 20926 20927
spec 19423 20851 19424
spec 20928 5 20929
subst 20868 20870 20519 20924 20930
refl 20865
law 20932
subst 20867 20860 20519 20931 20933
+ 1 20862
= 20863 20935
refl 20861
law 20937
subst 20936 70 5372 20611 20938
subst 20864 20865 20525 20934 20939
spec 19423 1 19424
spec 12764 20852 20941
subst 20859 20861 20525 20940 20942
subst 20859 20525 20506 20540 20943
= 20499 478
= 20498 1
+ 20852 1
+ 20856 5
= 20948 1
+ 20851 13
+ 20855 8
+ 5 20925
= 20951 20952
* 17 19243
+ 20954 8
+ 20954 1
+ 5 20956
= 20955 20957
all 20958
spec 34 20851 2973
spec 20959 1 20960
spec 20953 5 20961
+ 20851 8
+ 20855 18
= 20964 20925
refl 20963
law 20966
subst 20965 8 13 18825 20967
+ 20856 1
+ 20855 25
= 20969 20970
+ 20954 5
+ 20972 1
= 20973 20955
all 20974
spec 23 20851 2973
spec 20975 5 20976
spec 20971 1 20977
subst 20949 20963 20950 20968 20978
subst 20949 20950 20853 20962 20979
= 20498 13
= 20497 1
* 5 20513
* 17 20516
= 20984 1
+ 5 20851
spec 18027 20851 18028
* 5 5372
+ 8710 20988
* 17 5337
+ 18640 20990
= 20991 1
+ 5 20988
+ 17 20990
= 20994 25
= 20990 1
* 64 17
spec 12305 17 12306
* 59 17
* 69 112
= 21000 8829
refl 20999
law 21002
subst 21001 59 64 5978 21003
= 1 21000
spec 84 17 12352
subst 21005 20999 20988 21006 21003
subst 20996 20999 20997 21004 21007
subst 20996 20997 20851 20998 21008
refl 20993
law 21010
subst 20995 20988 20851 21009 21011
+ 1 20990
= 20991 21013
refl 20989
law 21015
subst 21014 8710 5 18658 21016
subst 20992 20993 20986 21012 21017
spec 18665 5372 18666
subst 20985 20989 20986 21018 21019
subst 20985 20986 20852 20987 21020
= 20497 70
refl 626
law 21023
subst 21022 625 20513 20727 21024
subst 20982 20983 20852 21021 21025
refl 627
law 21027
subst 20981 626 20852 21026 21028
subst 20946 20947 20853 20980 21029
refl 628
law 21031
subst 20945 627 20853 21030 21032
subst 20850 20854 20506 20944 21033
refl 629
law 21035
subst 20849 628 20506 21034 21036
subst 20501 20831 20768 20848 21037
subst 20501 20768 20507 20830 21038
subst 20501 20507 631 20767 21039
gen 21040
gen 21041
gen 21042
mp 635 20495 21043
intro 21044
* 15437 5
* 16047 1
s 21047
= 21046 21048
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
= 58 234
imp 21056 89
all 21057
spec 16793 193 2973
spec 460 1 2973
mp 460 21059 21060
imp 853 186
imp 4629 21062
spec 20162 17 20163
spec 21063 112 21064
+ 193 5
= 21066 17
spec 644 5 2973
+ 6 17
= 21069 1
+ 51 13
+ 168 5
= 1 21072
= 21072 1
= 3273 1
= 2997 456
refl 3286
law 21077
subst 21076 8 13 18825 21078
+ 3272 1
+ 51 25
= 21080 21081
spec 3288 5 3289
spec 21082 1 21083
subst 21075 3286 21071 21079 21084
= 21072 13
= 168 1
+ 5 51
spec 18027 51 18028
= 1 2998
= 2998 1
s 4950
s 8472
= 21093 193
refl 21092
law 21095
subst 21094 4950 5 8705 21096
addS 5 0
law 21098
subst 21091 21092 6 21097 21099
refl 21088
law 21101
subst 21090 21088 6 21100 21102
subst 21087 21088 3284 21089 21103
refl 7
law 21105
subst 21086 6 3284 21104 21106
subst 21074 3285 21071 21085 21107
subst 21073 7 21071 21108 21106
+ 456 5
spec 3288 1 3289
spec 3287 5 21111
= 21069 42
= 6 1
+ 1 51
spec 15 1 2973
spec 14 51 21116
= 1 21088
= 21088 1
s 4942
= 21092 193
refl 21120
law 21122
subst 21121 4942 1 4957 21123
addS 1 0
law 21125
subst 21119 21120 193 21124 21126
refl 21115
law 21128
subst 21118 21115 193 21127 21129
subst 21114 21115 456 21117 21130
refl 21066
law 21132
subst 21113 193 456 21131 21133
subst 21070 21110 21071 21112 21134
subst 21070 21071 7 21109 21135
subst 21070 7 17 2973 21136
mp 21067 21068 21137
intro 21138
mp 646 21065 21139
mp 1770 21140 2973
mp 2357 21061 21141
* 16939 5
s 20418
= 21143 21144
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
all 21149
imp 21150 89
* 15437 1
* 15436 15436
* 15436 21153
s 21154
= 21152 21155
imp 21156 89
all 21157
= 456 15436
imp 21159 89
all 21160
imp 21161 89
spec 570 603 2973
spec 9646 234 9647
mp 9636 21164 9649
mp 16840 21165 2973
mp 21162 21163 21166
* 296 298
s 21168
* 21169 5
s 20403
= 21170 21171
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
all 21176
imp 21177 89
* 335 17
* 335 16938
* 21179 21180
+ 21181 5
* 16939 21182
= 21183 21144
imp 21184 89
all 21185
imp 21186 89
* 373 15436
* 13688 21188
+ 21189 1
spec 21176 21190 2973
* 15437 21190
* 16047 21189
s 21193
= 21192 21194
spec 21185 21189 2973
= 21183 1
* 15437 21189
+ 21198 21152
* 16939 21181
+ 21200 21143
= 21201 1
+ 21198 21155
* 16938 16938
* 16938 21204
s 21205
+ 21200 21206
= 21207 1
* 735 21189
s 21209
+ 21198 21210
* 15985 21181
s 21212
+ 21200 21213
= 21214 1
+ 15437 735
* 21216 21189
s 21217
+ 16939 15985
* 21219 21181
s 21220
* 1 21181
s 21222
= 21221 21223
= 1 16076
= 16076 1
+ 373 168
* 21227 375
s 21228
+ 335 373
* 21230 337
s 21231
= 21232 1
+ 15436 735
s 21234
= 1 21219
+ 16939 1
+ 16938 1
s 21238
= 21237 21239
spec 11 15436 2973
spec 21240 735 21241
refl 21216
law 21243
subst 21236 21216 21235 21242 21244
= 21232 193
* 21230 1
+ 789 527
= 21247 21248
+ 296 5
* 21250 1
+ 9775 59
= 21251 21252
all 21253
spec 80 373 2973
spec 21254 168 21255
spec 21249 375 21256
refl 21229
law 21258
subst 21246 21228 21234 21257 21259
subst 21233 21235 21216 21245 21260
s 9445
= 16076 21262
s 1455
= 1 21230
addS 373 17
law 21266
refl 21227
law 21268
subst 21265 21227 21264 21267 21269
= 296 193
+ 335 112
= 1 21272
refl 1455
law 21274
subst 21273 1455 127 2973 21275
refl 335
law 21277
subst 21271 127 1455 21276 21278
subst 18794 21264 21227 21270 21279
refl 16047
law 21281
subst 21263 335 21227 21280 21282
subst 21226 21229 21216 21261 21283
subst 21225 16047 21216 21284 21282
refl 21218
law 21286
subst 21224 21216 16047 21285 21287
+ 21198 21209
s 21289
+ 21200 21212
s 21291
= 21292 193
= 1 21220
* 21219 1
* 16939 1
* 15985 1
+ 21296 21297
= 21295 21298
+ 21169 5
* 21300 1
* 21169 1
+ 21302 59
= 21301 21303
all 21304
spec 80 15437 2973
spec 21305 735 21306
spec 21299 21189 21307
refl 21217
law 21309
subst 21294 21217 21289 21308 21310
refl 21290
law 21312
subst 21293 21289 21217 21311 21313
addS 21198 21209
law 21315
subst 21215 21290 21218 21314 21316
subst 21215 21218 21194 21288 21317
+ 21200 193
= 21207 21319
= 1 21212
= 21212 1
* 168 13688
* 375 21188
* 21323 21324
* 337 21180
* 1 21326
= 21327 21205
* 373 21179
= 1 21329
= 21329 1
* 373 273
* 335 15202
= 21333 789
refl 21332
law 21335
subst 21334 273 375 2973 21336
+ 20855 5337
+ 8795 21338
+ 5 21339
= 1 21333
= 21333 1
+ 5 8795
* 3274 21343
* 18773 19226
= 21345 1
+ 21343 21338
+ 19226 1
+ 17 20562
= 21348 21349
spec 18547 8795 18548
spec 21350 21338 21351
* 51 21343
* 112 21343
+ 21353 21354
* 51 19226
* 127 19226
+ 21356 21357
= 21358 1
+ 21343 21354
+ 19226 21357
= 21361 21348
= 21357 1
+ 5337 20855
+ 1 5347
= 5352 21365
spec 15 5337 2973
spec 21366 20855 21367
* 112 8795
+ 148 21369
* 127 8797
+ 146 21371
= 21372 1
+ 5337 21369
+ 5347 21371
= 21375 5352
= 21371 1
* 5 572
* 17 4151
= 21379 70
refl 21378
law 21381
subst 21380 572 8797 19597 21382
* 5337 17
* 5347 1
* 17 4240
= 21385 21386
spec 8821 112 8822
spec 21387 17 21388
* 148 17
* 146 112
= 21391 8829
refl 21390
law 21393
subst 21392 148 5337 19929 21394
= 1 21391
* 146 1
* 127 70
= 21397 21398
spec 12070 5 12071
spec 21399 17 21400
subst 21396 21390 21369 21401 21394
subst 21377 21390 21384 21395 21402
subst 21377 21384 21378 21389 21403
subst 21377 21378 20855 21383 21404
refl 21374
law 21406
subst 21376 21369 20855 21405 21407
+ 1 21371
= 21372 21409
refl 21370
law 21411
subst 21410 148 5337 19929 21412
subst 21373 21374 21364 21408 21413
* 127 25
+ 146 4240
= 21415 21416
* 234 8
+ 8825 12121
= 21418 21419
all 21420
spec 74 112 2973
spec 21421 5 21422
spec 21417 8795 21423
subst 21363 21370 21364 21414 21424
subst 21363 21364 21338 21368 21425
refl 21360
law 21427
subst 21362 21354 21338 21426 21428
+ 1 21357
= 21358 21430
= 21356 1
* 51 8795
+ 238 21433
+ 5322 19974
= 21435 1
+ 5 21433
+ 17 19974
= 21438 25
spec 56 8795 2973
refl 21437
law 21441
subst 21439 21433 8795 21440 21442
+ 1 19974
= 21435 21444
refl 21434
law 21446
subst 21445 238 5 12402 21447
subst 21436 21437 21343 21443 21448
spec 19994 8795 19995
subst 21432 21434 21343 21449 21450
refl 21355
law 21452
subst 21431 21353 21343 21451 21453
subst 21359 21360 21347 21429 21454
spec 20089 21343 20090
subst 21346 21355 21347 21455 21456
subst 21346 21347 21340 21352 21457
* 3274 273
* 18773 15202
= 21460 20087
= 15202 1
* 3272 5
* 3274 17
= 21464 1
+ 238 69
+ 5322 572
= 21467 1
+ 5 69
+ 17 572
= 21470 25
refl 21469
law 21472
subst 21471 69 8795 8854 21473
= 21467 20880
refl 21466
law 21476
subst 21475 238 5 12402 21477
subst 21468 21469 21343 21474 21478
= 20068 20071
spec 11008 17 11009
spec 21480 5 21481
subst 21465 21466 21343 21479 21482
= 15202 5372
= 373 1
= 1 2991
= 2991 1
= 19556 193
add0 17
law 21489
refl 21093
law 21491
subst 21488 8472 17 21490 21492
addS 17 0
law 21494
subst 21487 21093 168 21493 21495
refl 2998
law 21497
subst 21486 2998 168 21496 21498
subst 21485 2998 3272 3294 21499
refl 273
law 21501
subst 21484 168 3272 21500 21502
subst 21462 21463 21343 21483 21503
refl 21459
law 21505
subst 21461 273 21343 21504 21506
* 1 15202
= 21333 21508
subst 21509 373 3274 19569 21336
subst 21342 21459 21344 21507 21510
subst 21342 21344 21340 21458 21511
subst 21341 21332 21340 21512 21336
+ 5 5337
* 3272 21514
+ 17 5347
* 3274 21516
= 21517 1
+ 8795 20855
+ 21514 21519
+ 8797 20954
+ 21516 21521
= 21522 1
+ 5337 21519
+ 5 21524
+ 5347 21521
+ 17 21526
= 21527 25
= 21526 1
+ 8795 21364
+ 5347 20954
+ 8797 21531
= 21532 20562
refl 21530
law 21534
subst 21533 21364 21338 21368 21535
+ 5347 20562
+ 8797 5352
= 21537 21538
+ 11575 8
+ 11575 1
+ 5 21541
= 21540 21542
all 21543
spec 34 5337 2973
spec 21544 8795 21545
spec 21539 20855 21546
subst 21529 21530 21339 21536 21547
refl 21525
law 21549
subst 21528 21524 21339 21548 21550
+ 21516 1
+ 17 5352
= 21552 21553
spec 18547 5337 18548
spec 21554 21519 21555
subst 21523 21525 21340 21551 21556
* 51 21514
* 17 21514
+ 21558 21559
* 51 21516
* 112 21516
+ 21561 21562
= 21563 1
+ 21514 21559
+ 21516 21562
= 21566 21552
= 21562 1
+ 69 20990
* 112 5347
+ 572 21570
= 21571 1
+ 8795 20990
+ 8797 21570
= 21574 20562
= 21570 1
* 8795 112
spec 8863 112 8864
* 572 127
= 21579 12162
refl 21000
law 21581
subst 21580 69 8795 8854 21582
= 1 21579
spec 20898 112 20899
subst 21584 21000 20990 21585 21582
subst 21576 21000 21577 21583 21586
subst 21576 21577 20855 21578 21587
refl 21573
law 21589
subst 21575 20990 20855 21588 21590
+ 1 21570
= 21571 21592
refl 21569
law 21594
subst 21593 69 8795 8854 21595
subst 21572 21573 21519 21591 21596
* 112 25
+ 572 478
= 21598 21599
spec 19423 5 19424
spec 21600 5337 21601
subst 21568 21569 21519 21597 21602
refl 21565
law 21604
subst 21567 21559 21519 21603 21605
+ 1 21562
= 21563 21607
= 21561 1
+ 238 20659
* 51 5347
+ 5322 21611
= 21612 1
+ 5 20659
+ 17 21611
= 21615 25
spec 56 5337 2973
refl 21614
law 21618
subst 21616 20659 5337 21617 21619
+ 1 21611
= 21612 21621
refl 21610
law 21623
subst 21622 238 5 12402 21624
subst 21613 21614 21514 21620 21625
spec 19994 5337 19995
subst 21609 21610 21514 21626 21627
refl 21560
law 21629
subst 21608 21558 21514 21628 21630
subst 21564 21565 21520 21606 21631
spec 21480 21514 21481
subst 21518 21560 21520 21632 21633
subst 21518 21520 21340 21557 21634
* 3272 13688
* 3274 21179
= 21637 20068
= 21179 1
* 3274 5
* 18773 17
= 21641 1
+ 238 148
+ 5322 146
= 21644 1
+ 5 148
+ 17 146
= 21647 25
refl 21646
law 21649
subst 21648 148 5337 19929 21650
+ 1 146
= 21644 21652
refl 21643
law 21654
subst 21653 238 5 12402 21655
subst 21645 21646 21514 21651 21656
spec 20089 5 20090
subst 21642 21643 21514 21657 21658
= 21179 5372
refl 13688
law 21661
subst 21660 373 3274 19569 21662
subst 21639 21640 21514 21659 21663
refl 21636
law 21665
subst 21638 13688 21514 21664 21666
* 1 21179
= 21329 21668
refl 21323
law 21670
subst 21669 168 3272 21500 21671
subst 21331 21636 21515 21667 21672
subst 21331 21515 21340 21635 21673
subst 21331 21340 21332 21513 21674
subst 21331 21332 15436 21337 21675
subst 21330 21323 15436 21676 21671
* 16938 1
= 21678 21205
= 1 21326
= 21326 1
* 375 373
* 21682 15436
* 337 335
* 21684 16938
* 1 16938
= 21685 21686
spec 9459 373 9460
refl 21683
law 21689
subst 21687 21682 15436 21688 21690
= 1 21685
* 21684 1
* 337 789
= 21693 21694
spec 9490 373 9491
spec 21695 15436 21696
subst 21692 21683 21324 21697 21690
subst 21681 21683 21153 21691 21698
refl 21324
law 21700
subst 21680 21324 21153 21699 21701
refl 21154
law 21703
subst 21679 21153 21324 21702 21704
subst 21328 15436 21323 21677 21705
* 21179 1
* 15985 21707
* 21329 8778
= 21708 21709
* 16031 59
* 786 12617
= 21711 21712
all 21713
* 10922 59
* 1376 70
= 21715 21716
all 21717
all 21718
spec 578 168 2973
spec 21719 375 21720
spec 21714 13688 21721
spec 21710 21188 21722
subst 21322 21325 21154 21706 21723
refl 21209
law 21725
subst 21321 21209 21154 21724 21726
refl 21203
law 21728
subst 21320 21154 21209 21727 21729
subst 21208 21211 21194 21318 21730
+ 21200 1
= 21201 21732
refl 21199
law 21734
subst 21733 21152 21155 2973 21735
subst 21202 21203 21194 21731 21736
+ 21181 1
* 16939 21738
+ 21200 21296
= 21739 21740
* 21169 8
+ 21170 21302
= 21742 21743
all 21744
spec 74 15437 2973
spec 21745 21189 21746
spec 21741 1 21747
subst 21197 21199 21194 21737 21748
mp 21195 21196 21749
intro 21750
mp 21187 21191 21751
intro 21752
mp 21178 2973 21753
intro 21754
gen 21755
mp 21158 21167 21756
intro 21757
dne 21758
mp 21151 2973 21759
intro 21760
gen 21761
mp 21058 21142 21762
intro 21763
dne 21764
mp 21055 2973 21765
intro 21766
gen 21767
mp 601 2973 21768
intro 21769
dne 21770
intro 21771
intro 21772
intro 21773
intro 21774
gen 21775
gen 21776
gen 21777
gen 21778
mp 624 21045 21779
intro 21780
* 4151 69
= 21782 1
* 112 83
* 112 69
* 127 21785
= 21786 1
* 112 12304
* 146 148
= 1 21789
spec 21399 70 21400
refl 574
law 21792
subst 21790 574 21788 21791 21793
= 21786 4240
= 21785 1
* 17 148
= 1 21797
= 21797 1
= 21797 70
refl 12304
law 21801
subst 21800 70 5372 20611 21802
subst 21799 20988 20851 21009 21803
subst 21798 12304 20851 21804 21802
* 17 64
= 21369 1
* 1 69
= 21378 59
refl 21808
law 21810
subst 21809 69 8795 8854 21811
* 5372 5
spec 20605 5 20606
* 70 5
= 21390 5372
refl 21815
law 21817
subst 21816 70 5372 20611 21818
= 1 21390
spec 8820 5 20616
subst 21820 21815 21806 21821 21818
subst 21807 21815 21813 21819 21822
subst 21807 21813 21808 21814 21823
subst 21807 21808 20851 21812 21824
= 21785 478
refl 83
law 21827
subst 21826 59 64 5978 21828
subst 21796 21806 20851 21825 21829
subst 21796 20851 12304 21805 21830
refl 21784
law 21832
subst 21795 83 12304 21831 21833
subst 21787 21788 574 21794 21834
spec 19905 59 19906
subst 21783 21784 574 21835 21836
gen 21837
gen 21838
gen 21839
gen 21840
mp 579 21781 21841
intro 21842
spec 561 1 2973
mp 469 21844 2973
* 17 20502
s 21846
= 1403 21847
imp 21848 89
all 21849
imp 21850 89
s 59
* 6 21852
= 21853 565
spec 21849 21852 2973
s 64
* 193 21856
* 1 1
* 1 21858
s 21859
= 21857 21860
subst 4153 5 193 2973 4238
* 6 5
s 21863
* 15673 21864
= 21865 1
+ 21858 21859
+ 21858 21867
+ 21858 21868
+ 1 21869
+ 1 21870
+ 1 21871
+ 51 21872
+ 51 21873
* 193 193
* 193 21875
s 21876
* 6 6
* 6 21878
s 21879
= 1 21880
= 21880 1
+ 21873 51
+ 563 564
+ 563 21884
+ 563 21885
+ 5 21886
+ 5 21887
+ 5 21888
+ 51 21889
+ 21890 51
= 21891 1
+ 21872 51
+ 51 21893
+ 21889 51
+ 51 21895
= 21896 456
= 21895 1
+ 51 21871
+ 1 21899
spec 20024 21871 20026
+ 21871 51
+ 1 21902
+ 21888 51
+ 5 21904
= 21905 8
= 21904 1
+ 51 21870
+ 1 21908
spec 20024 21870 20026
+ 21870 51
+ 1 21911
+ 21887 51
+ 5 21913
= 21914 8
= 21913 1
+ 51 21869
+ 1 21917
spec 20024 21869 20026
+ 21869 51
+ 1 21920
+ 21886 51
+ 5 21922
= 21923 8
= 21922 1
+ 51 21868
+ 21858 21926
+ 563 456
+ 563 1
+ 51 21929
= 21928 21930
+ 20502 8
+ 20502 1
+ 5 21933
= 21932 21934
all 21935
spec 34 21858 2973
spec 21936 51 21937
spec 21931 21868 21938
+ 21868 51
+ 21858 21940
+ 21885 51
+ 563 21942
= 21943 21929
= 21942 1
+ 51 21867
+ 21858 21946
spec 21931 21867 21938
+ 21867 51
+ 21858 21949
+ 21884 51
+ 563 21951
= 21952 21929
= 21951 1
+ 51 21859
+ 21858 21955
spec 21931 21859 21938
+ 21859 51
+ 21858 21958
+ 564 51
+ 563 21960
= 21961 21929
+ 564 1
+ 1 564
= 21963 21964
spec 15 21859 2973
spec 21965 51 21966
refl 21959
law 21968
subst 21962 21958 21955 21967 21969
+ 21884 1
+ 563 21963
= 21971 21972
+ 20502 5
+ 21974 1
= 21975 21932
all 21976
spec 23 21858 2973
spec 21977 21859 21978
spec 21973 51 21979
subst 21954 21959 21956 21970 21980
subst 21954 21956 21946 21957 21981
refl 21950
law 21983
subst 21953 21949 21946 21982 21984
+ 21885 1
+ 563 21971
= 21986 21987
spec 21977 21867 21978
spec 21988 51 21989
subst 21945 21950 21947 21985 21990
subst 21945 21947 21926 21948 21991
refl 21941
law 21993
subst 21944 21940 21926 21992 21994
+ 21886 1
+ 563 21986
= 21996 21997
spec 21977 21868 21978
spec 21998 51 21999
subst 21925 21941 21927 21995 22000
subst 21925 21927 21917 21939 22001
refl 21921
law 22003
subst 21924 21920 21917 22002 22004
+ 21887 1
+ 5 21996
= 22006 22007
spec 22 21869 18588
spec 22008 51 22009
subst 21916 21921 21918 22005 22010
subst 21916 21918 21908 21919 22011
refl 21912
law 22013
subst 21915 21911 21908 22012 22014
+ 21888 1
+ 5 22006
= 22016 22017
spec 22 21870 18588
spec 22018 51 22019
subst 21907 21912 21909 22015 22020
subst 21907 21909 21899 21910 22021
refl 21903
law 22023
subst 21906 21902 21899 22022 22024
+ 21889 1
+ 5 22016
= 22026 22027
spec 22 21871 18588
spec 22028 51 22029
subst 21898 21903 21900 22025 22030
subst 21898 21900 21873 21901 22031
refl 21894
law 22033
subst 21897 21893 21873 22032 22034
+ 21890 1
+ 51 22026
= 22036 22037
spec 3288 21872 3289
spec 22038 51 22039
subst 21892 21894 21874 22035 22040
s 21873
= 1 21891
+ 21873 0
s 22044
+ 21890 0
s 22046
= 22047 193
add0 21873
law 22049
refl 22045
law 22051
subst 22048 22044 21873 22050 22052
addS 21873 0
law 22054
subst 21892 22045 22042 22053 22055
refl 21883
law 22057
subst 22043 21883 22042 22056 22058
= 21880 193
= 21879 1
+ 1 21858
+ 1 22062
+ 51 22063
* 456 22064
+ 5 563
+ 5 22066
+ 51 22067
* 3284 22068
= 22069 1
+ 1 21868
+ 22064 22071
+ 5 21885
+ 22068 22073
= 22074 1
+ 22063 22071
+ 51 22076
+ 22067 22073
+ 51 22078
= 22079 456
= 22078 1
+ 22062 22071
+ 1 22082
+ 22066 22073
+ 5 22084
= 22085 8
= 22084 1
+ 21858 22071
+ 1 22088
+ 563 22073
+ 5 22090
= 22091 8
+ 563 8
+ 5 21929
= 22093 22094
spec 21936 1 21937
spec 22095 21868 22096
refl 22089
law 22098
subst 22092 22088 21870 22097 22099
+ 22066 1
= 22101 22094
spec 22 21858 18588
spec 22102 22071 22103
subst 22087 22089 21871 22100 22104
refl 22083
law 22106
subst 22086 22082 21871 22105 22107
+ 22067 1
+ 5 22101
= 22109 22110
spec 22 22062 18588
spec 22111 22071 22112
subst 22081 22083 21872 22108 22113
refl 22077
law 22115
subst 22080 22076 21872 22114 22116
+ 22068 1
+ 51 22109
= 22118 22119
spec 3288 22063 3289
spec 22120 22071 22121
subst 22075 22077 21873 22117 22122
* 51 22064
* 1 22064
+ 22124 22125
* 51 22068
* 5 22068
+ 22127 22128
= 22129 1
+ 22064 22125
+ 22068 22128
= 22132 22118
= 22128 1
* 1 22063
+ 52 22135
* 5 22067
+ 8710 22137
= 22138 1
+ 1 22135
+ 5 22137
= 22141 8
= 22137 1
* 1 22062
+ 21858 22144
* 5 22066
+ 563 22146
= 22147 21929
* 5 8
+ 563 59
= 22149 22150
spec 73 1 18686
spec 22151 21858 22152
refl 22145
law 22154
subst 22148 22144 21867 22153 22155
spec 22151 22062 22152
subst 22143 22145 21868 22156 22157
refl 22140
law 22159
subst 22142 22135 21868 22158 22160
+ 1 22137
= 22138 22162
refl 22136
law 22164
subst 22163 52 1 8713 22165
subst 22139 22140 22071 22161 22166
spec 18700 22063 18701
subst 22134 22136 22071 22167 22168
refl 22131
law 22170
subst 22133 22125 22071 22169 22171
+ 1 22128
= 22129 22173
= 22127 1
* 51 22063
+ 20656 22176
* 51 22067
+ 20656 22178
= 22179 1
+ 51 22176
+ 51 22178
= 22182 456
= 22178 1
* 51 22062
+ 55 22185
* 51 22066
+ 238 22187
= 22188 1
+ 1 22185
+ 5 22187
= 22191 8
= 22187 1
* 51 21858
+ 55 22194
* 51 563
+ 238 22196
= 22197 1
+ 1 22194
+ 5 22196
= 22200 8
spec 56 21858 2973
refl 22199
law 22203
subst 22201 22194 21858 22202 22204
+ 1 22196
= 22197 22206
refl 22195
law 22208
subst 22207 55 1 12783 22209
subst 22198 22199 22062 22205 22210
spec 12239 1 12240
spec 12238 21858 22212
subst 22193 22195 22062 22211 22213
refl 22190
law 22215
subst 22192 22185 22062 22214 22216
+ 1 22187
= 22188 22218
refl 22186
law 22220
subst 22219 55 1 12783 22221
subst 22189 22190 22063 22217 22222
spec 12238 22062 22212
subst 22184 22186 22063 22223 22224
refl 22181
law 22226
subst 22183 22176 22063 22225 22227
+ 1 22178
= 22179 22229
refl 22177
law 22231
subst 22230 20656 51 20671 22232
subst 22180 22181 22064 22228 22233
spec 20678 22063 20679
subst 22175 22177 22064 22234 22235
refl 22126
law 22237
subst 22174 22124 22064 22236 22238
subst 22130 22131 22072 22172 22239
spec 11008 1 11009
spec 11007 22064 22241
subst 22070 22126 22072 22240 22242
subst 22070 22072 21873 22123 22243
* 456 21875
* 3284 21878
= 22246 11005
= 21878 1
* 456 456
* 3284 3284
= 22250 1
+ 456 22062
spec 3287 22062 21111
* 1 456
+ 20676 22254
* 51 3284
* 5 3284
+ 22256 22257
= 22258 1
+ 456 22254
+ 3284 22257
= 22261 3285
= 22257 1
+ 52 21858
+ 8710 563
+ 1 563
= 22265 22266
refl 22264
law 22268
subst 22267 52 1 8713 22269
spec 18700 1 18701
subst 22263 22264 22062 22270 22271
refl 22260
law 22273
subst 22262 22254 22062 22272 22274
+ 1 22257
= 22258 22276
= 22256 1
+ 20656 238
= 22279 1
+ 51 55
+ 51 238
= 22282 456
refl 22281
law 22284
subst 22283 55 1 12783 22285
+ 1 238
= 22279 22287
refl 20677
law 22289
subst 22288 20656 51 20671 22290
subst 22280 22281 456 22286 22291
spec 20678 1 20679
subst 22278 20677 456 22292 22293
refl 22255
law 22295
subst 22277 20676 456 22294 22296
subst 22259 22260 22252 22275 22297
spec 11007 456 22241
subst 22251 22255 22252 22298 22299
subst 22251 22252 22064 22253 22300
* 456 193
* 3284 6
= 22303 11005
refl 22302
law 22305
subst 22304 193 456 21131 22306
* 1 6
= 21878 22308
refl 21875
law 22310
subst 22309 193 456 21131 22311
subst 22248 22302 22249 22307 22312
subst 22248 22249 22064 22301 22313
refl 22245
law 22315
subst 22247 21875 22064 22314 22316
* 1 21878
= 21879 22318
refl 21876
law 22320
subst 22319 193 456 21131 22321
subst 22061 22245 22065 22317 22322
subst 22061 22065 21873 22244 22323
refl 21877
law 22325
subst 22060 21876 21873 22324 22326
subst 21882 22042 21883 22059 22327
subst 21882 21883 21874 22041 22328
subst 21881 21877 21874 22329 22326
+ 51 456
+ 51 22062
* 22331 22332
+ 51 3284
+ 51 22066
* 22334 22335
= 22336 1
+ 1 22071
+ 51 22338
+ 22332 22339
+ 5 22073
+ 51 22341
+ 22335 22342
= 22343 1
+ 22062 22339
+ 51 22345
+ 22066 22342
+ 51 22347
= 22348 456
= 22347 1
+ 21858 22339
+ 1 22351
+ 563 22342
+ 5 22353
= 22354 8
= 22353 1
+ 21858 22338
+ 51 22357
+ 563 22341
+ 51 22359
= 22360 456
= 22359 1
spec 22095 22071 22096
subst 22362 22089 21871 22100 22363
refl 22358
law 22365
subst 22361 22357 21871 22364 22366
spec 21931 22338 21938
subst 22356 22358 21899 22367 22368
refl 22352
law 22370
subst 22355 22351 21899 22369 22371
spec 22102 22339 22103
subst 22350 22352 21900 22372 22373
subst 22350 21900 21873 21901 22374
refl 22346
law 22376
subst 22349 22345 21873 22375 22377
+ 22335 1
+ 51 22101
= 22379 22380
spec 3288 22062 3289
spec 22381 22339 22382
subst 22344 22346 21874 22378 22383
* 51 22332
* 456 22332
+ 22385 22386
* 51 22335
* 3284 22335
+ 22388 22389
= 22390 1
+ 22332 22386
+ 22335 22389
= 22393 22379
= 22389 1
+ 1 21867
+ 22332 22396
+ 5 21884
+ 22335 22398
= 22399 1
+ 22062 22396
+ 51 22401
+ 22066 22398
+ 51 22403
= 22404 456
= 22403 1
+ 21858 22396
+ 1 22407
+ 563 22398
+ 5 22409
= 22410 8
spec 22095 21867 22096
refl 22408
law 22413
subst 22411 22407 22071 22412 22414
spec 22102 22396 22103
subst 22406 22408 22338 22415 22416
refl 22402
law 22418
subst 22405 22401 22338 22417 22419
spec 22381 22396 22382
subst 22400 22402 22339 22420 22421
* 1 22332
+ 22385 22423
* 5 22335
+ 22388 22425
= 22426 1
+ 22332 22423
+ 22335 22425
= 22429 22379
= 22425 1
+ 52 22144
+ 8710 22146
= 22433 1
+ 1 22144
+ 5 22146
= 22436 8
refl 22435
law 22438
subst 22437 22144 21867 22153 22439
+ 1 22146
= 22433 22441
refl 22432
law 22443
subst 22442 52 1 8713 22444
subst 22434 22435 22396 22440 22445
spec 18700 22062 18701
subst 22431 22432 22396 22446 22447
refl 22428
law 22449
subst 22430 22423 22396 22448 22450
+ 1 22425
= 22426 22452
= 22388 1
+ 20656 22185
+ 20656 22187
= 22456 1
+ 51 22185
+ 51 22187
= 22459 456
refl 22458
law 22461
subst 22460 22185 22062 22214 22462
= 22456 22218
refl 22455
law 22465
subst 22464 20656 51 20671 22466
subst 22457 22458 22332 22463 22467
spec 20678 22062 20679
subst 22454 22455 22332 22468 22469
refl 22424
law 22471
subst 22453 22385 22332 22470 22472
subst 22427 22428 22397 22451 22473
spec 11007 22332 22241
subst 22395 22424 22397 22474 22475
subst 22395 22397 22339 22422 22476
refl 22392
law 22478
subst 22394 22386 22339 22477 22479
+ 1 22389
= 22390 22481
refl 22387
law 22483
subst 22482 22385 22332 22470 22484
subst 22391 22392 22340 22480 22485
* 22334 1
+ 55 11005
= 22487 22488
spec 11008 456 11009
spec 22489 22332 22490
subst 22337 22387 22340 22486 22491
subst 22337 22340 21874 22384 22492
* 193 1
s 22494
* 22331 22495
* 22334 21864
= 22497 22487
= 21864 1
+ 22062 51
+ 22066 51
= 22501 1
+ 51 21858
+ 1 22503
spec 20024 21858 20026
+ 21858 51
+ 1 22506
+ 563 51
+ 5 22508
= 22509 8
= 21929 22266
spec 15 21858 2973
spec 22511 51 22512
refl 22507
law 22514
subst 22510 22506 22503 22513 22515
spec 22102 51 22103
subst 22502 22507 22504 22516 22517
subst 22502 22504 22332 22505 22518
s 22062
= 1 22501
+ 22062 0
s 22522
+ 22066 0
s 22524
= 22525 193
add0 22062
law 22527
refl 22523
law 22529
subst 22526 22522 22062 22528 22530
addS 22062 0
law 22532
subst 22502 22523 22520 22531 22533
refl 22500
law 22535
subst 22521 22500 22520 22534 22536
= 21864 193
= 21863 1
* 456 1
* 3284 5
= 22541 1
+ 55 21858
+ 238 563
= 22544 22266
refl 22543
law 22546
subst 22545 55 1 12783 22547
spec 11007 1 22241
subst 22542 22543 22062 22548 22549
= 21863 64
refl 22494
law 22552
subst 22551 193 456 21131 22553
subst 22539 22540 22062 22550 22554
refl 22495
law 22556
subst 22538 22494 22062 22555 22557
subst 22499 22520 22500 22537 22558
subst 22499 22500 22332 22519 22559
refl 22496
law 22561
subst 22498 22495 22332 22560 22562
* 1 21864
= 21865 22564
s 193
= 15673 1
+ 456 51
+ 3284 51
= 22569 1
+ 51 21115
+ 51 21088
= 22572 456
refl 22571
law 22574
subst 22573 21115 456 21117 22575
spec 3287 51 21111
subst 22570 22571 22331 22576 22577
s 456
= 1 22569
+ 456 0
s 22581
+ 3284 0
s 22583
= 22584 193
add0 456
law 22586
refl 22582
law 22588
subst 22585 22581 456 22587 22589
addS 456 0
law 22591
subst 22570 22582 22579 22590 22592
refl 22568
law 22594
subst 22580 22568 22579 22593 22595
= 15673 193
refl 22566
law 22598
subst 22597 193 456 21131 22599
subst 22567 22579 22568 22596 22600
subst 22567 22568 22331 22578 22601
* 22566 22495
refl 22603
law 22604
subst 22565 22566 22331 22602 22605
subst 21866 22496 22333 22563 22606
subst 21866 22333 21874 22493 22607
subst 21866 21874 21877 22330 22608
subst 21861 193 5 21862 22609
mp 21854 21855 22610
intro 22611
mp 21851 2973 22612
intro 22613
gen 22614
mp 196 21845 22615
intro 22616
dne 22617
intro 22618
gen 22619
mp 571 21843 22620
intro 22621
spec 5950 1 5951
mp 469 22623 2973
mp 5941 22624 6623
intro 22625
mp 192 6635 22626
intro 22627
gen 22628
mp 562 22622 22629
intro 22630
imp 549 89
all 22632
= 17325 17
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
imp 834 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
* 193 5
spec 539 22644 2973
spec 22643 17 22645
imp 842 89
all 22647
imp 22648 89
spec 22647 1 2973
imp 17332 842
* 604 1
+ 22652 5
= 22653 375
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
imp 15167 22658
imp 22659 89
imp 22660 15176
all 22661
= 542 337
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
imp 263 22667
imp 22668 89
= 337 265
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
imp 263 22674
imp 22675 89
imp 22669 22676
all 22677
all 22678
spec 553 112 2973
spec 22679 17 22680
spec 22662 5 22681
spec 22651 1 22682
mp 549 22683 2973
mp 272 22650 22684
intro 22685
mp 22649 2973 22686
intro 22687
gen 22688
mp 22633 22646 22689
intro 22690
dne 22691
gen 22692
gen 22693
gen 22694
mp 560 22631 22695
intro 22696
mp 548 2973 17471
intro 22698
dne 22699
mp 263 2973 22700
mp 546 2973 2973
intro 22702
intro 22703
mp 548 2973 22704
intro 22705
dne 22706
spec 687 1 2973
= 1 17484
subst 22709 542 127 2973 17492
subst 4150 542 265 17493 22710
mp 266 22708 22711
intro 22712
mp 689 2973 22713
intro 22714
gen 22715
mp 545 22707 22716
intro 22717
dne 22718
mp 269 22701 22719
intro 22720
intro 22721
gen 22722
gen 22723
gen 22724
gen 22725
mp 554 22697 22726
intro 22727
= 528 168
imp 22729 89
all 22730
imp 22731 89
imp 22732 89
imp 526 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 538 22738
all 22739
= 7 168
imp 22741 89
all 22742
imp 22743 89
+ 1403 5
= 22745 0
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
imp 22744 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
ind 538
+ 58 0
= 22757 0
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
imp 460 22762
imp 22763 89
spec 22753 0 2973
mp 460 2973 21060
* 193 0
+ 22767 0
= 22768 0
spec 22759 0 2973
* 6 0
+ 22771 0
= 22772 1
mul0 193
law 22774
add0 22767
law 22776
subst 22773 22767 0 22775 22777
mp 22769 22770 22778
intro 22779
mp 22761 22766 22780
intro 22781
mp 22764 22765 22782
intro 22783
mp 22755 22756 22784
+ 789 5
= 22786 373
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
imp 8287 22791
imp 22792 89
imp 22793 89
all 22794
imp 22795 89
mp 532 2973 2973
intro 22797
intro 22798
mp 534 2973 22799
intro 22800
dne 22801
+ 9775 5
= 22803 335
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
imp 20266 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
= 6 373
imp 22814 89
= 7367 335
imp 22816 89
all 22817
imp 22818 89
+ 789 168
= 22820 373
imp 22821 89
all 22822
imp 22823 89
imp 22824 89
imp 22819 22825
imp 22826 89
spec 22811 6 2973
imp 21087 89
imp 22829 7437
imp 14271 22830
spec 210 6 2973
spec 22831 373 22832
mp 16677 22833 2973
mp 22815 22834 2973
mp 22819 2973 22835
+ 527 6
= 22837 168
spec 22822 1 2973
+ 786 168
= 22840 1
s 528
s 17514
= 22843 193
refl 22842
law 22845
subst 22844 528 17 2973 22846
addS 527 5
law 22848
subst 22841 22842 168 22847 22849
mp 22838 22839 22850
intro 22851
mp 22824 22836 22852
intro 22853
mp 22827 22828 22854
intro 22855
mp 22813 2973 22856
intro 22857
+ 789 0
= 22859 373
imp 22860 89
all 22861
imp 22862 89
imp 22863 89
imp 9640 22864
imp 22865 89
spec 22811 0 2973
spec 460 112 2973
mp 9640 2973 22868
* 373 193
+ 22870 0
= 22871 168
spec 22861 193 2973
+ 17917 0
= 22874 1
+ 527 373
= 17762 1
+ 64 1
+ 64 168
= 22878 22879
= 1 335
= 1 168
refl 6
law 22883
subst 22882 6 373 2973 22884
refl 373
law 22886
subst 22881 373 6 22885 22887
+ 58 6
refl 22889
law 22890
subst 22880 6 373 22888 22891
subst 22877 22837 168 22850 22892
mulS 373 1
law 22894
add0 22870
law 22896
subst 22875 22870 22876 22895 22897
subst 22875 22876 168 22893 22898
mp 22872 22873 22899
intro 22900
mp 22863 22869 22901
intro 22902
mp 22866 22867 22903
intro 22904
mp 22813 2973 22905
intro 22906
mp 22815 22858 22907
intro 22908
dne 22909
mp 22813 2973 22910
intro 22911
gen 22912
mp 531 22802 22913
intro 22914
dne 22915
intro 22916
mp 534 2973 17653
intro 22918
dne 22919
mp 526 22917 22920
mp 22796 2973 22921
intro 22922
gen 22923
mp 537 2973 22924
intro 22925
dne 22926
intro 22927
gen 22928
mp 22740 22785 22929
gen 22930
mp 540 22728 22931
intro 22932
imp 7442 508
imp 469 22934
all 22935
imp 22936 512
imp 22937 89
imp 22938 89
imp 469 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 520 22944
all 22945
imp 6561 508
imp 469 22947
all 22948
imp 22949 200
imp 22950 89
imp 22951 89
imp 469 22952
imp 22953 89
imp 22954 89
all 22955
imp 22956 89
ind 520
= 59 168
imp 22959 89
all 22960
imp 22961 89
imp 6561 22962
imp 469 22963
all 22964
imp 102 89
imp 22965 22966
imp 22967 89
imp 22968 89
imp 460 22969
imp 22970 89
spec 22955 193 2973
= 456 0
imp 22973 89
all 22974
imp 22975 89
spec 181 0 2973
spec 5012 0 5015
mp 469 22978 2973
mp 6561 22979 2973
mp 22976 22977 22980
intro 22981
dne 22982
intro 22983
intro 22984
gen 22985
mp 22965 2973 22986
mp 102 22987 17307
intro 22988
mp 22968 22766 22989
intro 22990
mp 22971 22972 22991
intro 22992
mp 22957 22958 22993
= 8 335
imp 22995 89
all 22996
imp 22997 89
imp 22998 508
imp 469 22999
all 23000
imp 853 89
imp 23001 23002
imp 23003 89
imp 23004 89
imp 469 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
* 5 168
= 456 23011
imp 23012 89
all 23013
imp 23014 89
* 17 373
= 59 23016
imp 23017 89
all 23018
imp 23019 89
imp 7442 23020
imp 469 23021
all 23022
= 113 23011
imp 23024 89
all 23025
imp 23026 89
imp 23027 89
imp 23023 23028
imp 23029 89
imp 23030 89
imp 23015 23031
imp 23032 89
spec 23008 22308 2973
= 456 168
imp 23035 89
all 23036
imp 23037 89
spec 476 1 2973
spec 475 6 23039
mp 469 23040 2973
spec 460 5 2973
mp 23038 23041 23042
mp 23015 2973 23043
imp 22882 89
= 70 112
imp 23046 89
all 23047
imp 23048 89
= 70 148
imp 23050 89
all 23051
imp 23052 89
imp 23049 23053
spec 489 1 2973
spec 488 5 23055
spec 23054 168 23056
imp 587 639
imp 469 23058
spec 23059 1 2973
mp 469 23060 2973
spec 491 17 20384
spec 209 168 18005
mp 7442 23063 2973
mp 23045 23064 2973
mp 526 23062 23065
mp 504 23061 23066
mp 508 23057 23067
mp 23020 2973 23068
intro 23069
= 64 23011
spec 23018 5 2973
= 5372 23016
subst 4242 1 168 2973 4354
* 1 373
= 527 23075
spec 66 168 2973
spec 23076 5 23077
subst 23073 168 1 23074 23078
mp 23071 23072 23079
intro 23080
mp 23020 2973 23081
intro 23082
mp 23045 23070 23083
intro 23084
dne 23085
intro 23086
intro 23087
gen 23088
mp 23023 2973 23089
= 8 23011
imp 23091 89
all 23092
imp 23093 89
spec 5321 1 5323
spec 18152 22308 23095
mp 121 23096 2973
spec 499 1 2973
spec 498 6 23098
mp 23038 23099 23042
mp 23094 23097 23100
mp 23027 23090 23101
intro 23102
mp 23030 23044 23103
intro 23104
mp 23033 23034 23105
intro 23106
intro 23107
mp 121 2973 2973
intro 23109
intro 23110
mp 513 2973 23111
intro 23112
dne 23113
mp 121 23108 23114
intro 23115
mp 511 2973 2973
intro 23117
intro 23118
mp 513 2973 23119
intro 23120
dne 23121
mp 511 23116 23122
intro 23123
mp 514 2973 2973
intro 23125
intro 23126
mp 516 2973 23127
intro 23128
dne 23129
mp 514 23124 23130
intro 23131
mp 516 2973 16642
intro 23133
dne 23134
mp 469 23132 23135
intro 23136
mp 517 23137 2973
mp 23010 2973 23138
intro 23139
gen 23140
mp 519 2973 23141
intro 23142
dne 23143
intro 23144
gen 23145
mp 22946 22994 23146
gen 23147
mp 522 22933 23148
intro 23149
+ 18640 1
= 23151 69
imp 23152 89
all 23153
imp 23154 89
= 25 18640
imp 23156 89
all 23157
imp 23158 89
= 113 19409
imp 23160 89
all 23161
imp 23162 89
+ 19409 1
= 23164 5
imp 23165 89
all 23166
imp 23167 89
imp 23168 121
imp 23163 23169
spec 18153 8710 18154
spec 23170 59 23171
= 5 8710
spec 18008 8710 18009
= 1 18640
refl 8710
law 23176
subst 23175 8710 5 18658 23177
mp 23173 23174 23178
mp 23159 23172 23179
= 23164 148
imp 23181 89
all 23182
imp 23183 89
imp 469 23184
imp 5379 23185
= 147 19420
imp 23187 89
all 23188
imp 23189 89
imp 108 23190
imp 8106 23191
all 23192
+ 8800 1
= 23194 148
imp 23195 89
all 23196
imp 23197 89
imp 108 23198
imp 2668 23199
all 23200
all 23201
spec 157 5 2973
spec 23202 5 23203
spec 23193 51 23204
spec 23186 1 23205
mp 8443 23206 16671
mp 469 23207 2973
mp 23155 23180 23208
intro 23209
gen 23210
gen 23211
mp 500 23150 23212
intro 23213
+ 2998 1
= 23215 21088
imp 23216 89
all 23217
imp 23218 89
= 11080 18
imp 23220 89
all 23221
imp 23222 89
imp 23223 4634
all 23224
spec 166 5 2973
spec 23225 1 23226
spec 164 51 23227
= 169 21088
imp 23229 89
all 23230
imp 23231 89
= 23215 168
imp 23233 89
all 23234
imp 23235 89
+ 2991 1
= 23237 373
imp 23238 89
all 23239
imp 23240 89
= 23237 5
imp 23242 89
all 23243
imp 23244 89
imp 14271 23245
imp 23241 23246
+ 3079 1
= 23248 17
imp 23249 89
all 23250
imp 23251 89
= 23248 5
imp 23253 89
all 23254
imp 23255 89
imp 108 23256
imp 23252 23257
all 23258
spec 125 21088 2973
spec 23259 6 23260
spec 23247 21115 23261
= 21088 6
imp 21091 23245
spec 110 21088 2973
spec 23264 6 23265
subst 22882 6 3284 21104 22884
subst 21091 3284 6 23267 21089
mp 23263 23266 23268
mp 23236 23262 23269
= 7 21088
imp 23271 89
all 23272
imp 23273 89
= 374 168
imp 23275 89
all 23276
imp 23277 89
imp 186 14271
imp 23278 23279
spec 14276 193 14277
spec 23280 21115 23281
mp 173 23282 2973
= 193 21115
imp 21114 186
spec 110 193 2973
spec 23285 21115 23286
subst 21118 21115 456 21117 21129
subst 21114 456 21115 23288 21131
mp 23284 23287 23289
mp 23274 23283 23290
mp 23232 23270 23291
mp 23219 23228 23292
intro 23293
gen 23294
gen 23295
mp 493 23214 23296
intro 23297
= 4240 572
imp 23299 89
all 23300
imp 23301 89
* 112 64
= 23303 69
spec 23300 64 2973
* 127 8795
= 23306 1
* 478 5
* 19420 17
= 23309 5372
refl 23308
law 23311
subst 23310 478 17 2973 23312
= 1 23309
spec 12070 1 12071
spec 19455 5 23315
subst 23314 23308 23303 23316 23312
subst 23307 23308 69 23313 23317
mp 23304 23305 23318
intro 23319
mp 23302 2973 23320
intro 23321
gen 23322
mp 481 2973 23323
intro 23324
dne 23325
intro 23326
gen 23327
gen 23328
gen 23329
mp 490 23298 23330
intro 23331
+ 20656 1
= 23333 69
imp 23334 89
all 23335
imp 23336 89
= 456 20656
imp 23338 89
all 23339
imp 23340 89
= 23333 5
imp 23342 89
all 23343
imp 23344 89
imp 23345 469
imp 23341 23346
spec 5013 20656 5014
spec 23347 59 23348
= 51 20656
= 51 1
imp 23351 469
spec 110 51 2973
spec 23352 20656 23353
= 1 20656
refl 20656
law 23356
subst 23355 20656 51 20671 23357
mp 23350 23354 23358
mp 23341 23349 23359
= 23333 148
imp 23361 89
all 23362
imp 23363 89
imp 469 23364
imp 716 23365
= 5386 19420
imp 23367 89
all 23368
imp 23369 89
imp 108 23370
imp 583 23371
all 23372
spec 5394 5 5395
spec 23373 51 23374
spec 23366 1 23375
mp 465 23376 2973
mp 469 23377 2973
mp 23337 23360 23378
intro 23379
intro 23380
gen 23381
gen 23382
mp 477 23332 23383
intro 23384
imp 97 460
spec 175 0 2973
spec 23386 1 23387
mp 97 23388 6589
gen 23389
mp 461 23385 23390
intro 23391
= 51 245
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
imp 243 23397
imp 23398 89
= 51 265
imp 23400 89
all 23401
imp 23402 89
imp 23403 89
imp 263 23404
imp 23405 89
= 51 284
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
imp 282 23411
imp 23412 89
imp 23406 23413
imp 440 23414
all 23415
all 23416
imp 23399 89
imp 23417 23418
imp 23419 89
imp 23420 89
imp 23399 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
spec 453 51 2973
s 20656
= 237 23428
imp 23429 89
all 23430
imp 23431 89
* 1 23428
+ 23433 51
= 51 23434
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
imp 23432 23439
imp 23440 89
* 168 51
s 23442
= 7 23443
imp 23444 89
all 23445
imp 23446 89
* 1 23443
+ 23448 5
= 51 23449
imp 23450 89
all 23451
imp 23452 89
imp 23453 89
imp 23447 23454
imp 23455 89
* 276 51
s 23457
= 275 23458
imp 23459 89
all 23460
imp 23461 89
* 1 23458
+ 23463 273
= 51 23464
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
imp 23462 23469
imp 23470 89
imp 23456 23471
imp 440 23472
all 23473
all 23474
imp 23441 89
imp 23475 23476
imp 23477 89
imp 23478 89
imp 23441 23479
imp 23480 89
spec 23424 51 2973
+ 236 0
= 23483 23428
spec 23430 0 2973
= 23483 1
+ 51 51
= 1 23428
= 23428 1
= 1 23487
= 23487 1
+ 51 0
s 23492
= 23493 193
refl 23493
law 23495
subst 23494 23492 51 8295 23496
addS 51 0
law 23498
subst 23491 23493 236 23497 23499
refl 23487
law 23501
subst 23490 23487 236 23500 23502
= 23428 193
refl 23428
law 23505
subst 23504 20656 51 20671 23506
subst 23489 236 23487 23503 23507
subst 23488 23428 23487 23508 23506
+ 23487 0
add0 23487
law 23511
= 23483 4942
refl 23483
law 23514
subst 23513 236 23487 23503 23515
subst 23486 23510 23487 23512 23516
subst 23486 23487 23428 23509 23517
mp 23484 23485 23518
intro 23519
mp 23432 2973 23520
* 0 23428
+ 23522 51
= 51 23523
spec 23436 0 2973
= 1 23523
= 23523 1
+ 0 51
spec 3 51 2973
= 23523 21115
= 23522 1
* 0 23487
spec 49 23487 2973
= 23522 48
refl 23522
law 23535
subst 23534 23428 23487 23508 23536
subst 23531 23532 0 23533 23537
refl 23523
law 23539
subst 23530 23522 0 23538 23540
subst 23527 23528 51 23529 23541
subst 23526 23523 51 23542 23540
mp 23524 23525 23543
intro 23544
mp 23438 23521 23545
intro 23546
mp 23441 2973 23547
mp 23475 2973 16721
mp 23441 23549 23547
intro 23550
mp 23478 23548 23551
intro 23552
mp 23481 23482 23553
intro 23554
mp 23426 23427 23555
intro 23556
mp 455 23392 23557
intro 23558
mp 232 2973 4963
spec 14276 1 14277
spec 20161 5 23561
mp 186 23562 2973
mp 204 23563 2973
mp 8438 16707 23564
intro 23565
dne 23566
intro 23567
mp 430 23560 23568
intro 23569
intro 23570
gen 23571
gen 23572
mp 436 23559 23573
intro 23574
imp 117 89
= 221 220
* 112 193
= 220 23578
imp 23579 7483
imp 1770 23580
= 23578 221
imp 23582 4756
imp 4634 23583
all 23584
spec 226 5 2973
spec 23585 17 23586
spec 23581 1 23587
imp 23002 587
spec 206 17 2973
spec 23589 5 23590
mp 23576 23591 2973
mp 598 23588 23592
* 112 6
= 1 23594
refl 220
law 23596
subst 23595 220 221 2973 23597
mp 23577 23593 23598
subst 4153 5 17 23599 4238
mp 37 2973 23600
intro 23601
= 23578 220
imp 23603 7481
imp 132 23604
* 127 193
= 23606 221
= 127 5
imp 23607 23608
imp 3319 23609
all 23610
spec 226 17 2973
spec 23611 5 23612
spec 23605 1 23613
mp 117 23614 2973
mp 222 23615 2973
mp 37 2973 23616
intro 23617
mp 23576 23602 23618
intro 23619
dne 23620
intro 23621
gen 23622
gen 23623
gen 23624
mp 230 23575 23625
intro 23626
= 22308 0
= 127 128
= 1 8537
refl 8480
law 23631
subst 23630 8480 112 19559 23632
subst 23629 0 1 6623 23633
subst 8787 113 17 2973 23634
intro 23635
= 22878 0
= 12337 0
imp 23638 191
spec 218 64 2973
spec 23639 1 23640
+ 8795 5
= 23642 1
= 1 23011
mulS 1 5
law 23645
refl 22308
law 23647
subst 23644 22308 22878 23646 23648
subst 23643 22308 0 2973 23649
mp 23637 23641 23650
mp 191 23636 23651
intro 23652
+ 23594 22308
+ 23594 0
= 23654 23655
+ 1 23011
= 23657 4942
= 23011 0
imp 23658 23659
+ 1 23016
= 23661 13
= 23016 5
imp 23662 23663
all 23664
spec 46 22308 2973
spec 23665 0 23666
spec 23660 23594 23667
* 127 168
+ 23669 23011
= 23670 1
* 113 6
* 11079 168
= 23673 1
* 17 6
* 112 168
= 23676 1
+ 23669 0
= 1 23678
add0 23594
law 23680
refl 23655
law 23682
subst 23679 23655 23594 23681 23683
= 1 23669
refl 23594
law 23686
subst 23685 23594 23675 2973 23687
subst 23677 23594 23655 23684 23688
* 1 168
= 23673 23690
refl 23672
law 23692
subst 23691 113 17 2973 23693
subst 23674 23675 23655 23689 23694
+ 5337 112
+ 64 23696
+ 1 23697
= 1 23673
* 2981 3284
+ 5 127
* 23701 3272
= 23702 1
+ 1 64
+ 23704 23696
+ 21343 1
+ 5 12337
= 23706 23707
spec 22 64 18588
spec 23708 23696 23709
* 1 3284
* 112 3284
+ 23711 23712
* 5 3272
* 127 3272
+ 23714 23715
= 23716 1
+ 23704 23712
+ 21343 23715
= 23719 23706
= 23715 1
+ 112 5337
spec 19012 5337 19013
+ 19409 148
* 127 51
+ 23725 146
= 23726 1
+ 112 148
+ 127 146
= 23729 128
refl 23728
law 23731
subst 23730 148 5337 19929 23732
= 23726 21652
spec 53 112 2973
refl 23724
law 23736
subst 23734 19409 112 23735 23737
subst 23727 23728 23722 23733 23738
* 127 456
+ 23725 4240
= 23740 23741
spec 21421 51 21422
spec 23742 5 23743
subst 23721 23724 23722 23739 23744
subst 23721 23722 23696 23723 23745
refl 23718
law 23747
subst 23720 23712 23696 23746 23748
+ 1 23715
= 23716 23750
= 23714 1
+ 52 64
+ 8710 8795
+ 1 8795
= 23754 23755
refl 23753
law 23757
subst 23756 52 1 8713 23758
spec 18700 5 18701
subst 23752 23753 23704 23759 23760
refl 23713
law 23762
subst 23751 23711 23704 23761 23763
subst 23717 23718 23705 23749 23764
* 23701 1
+ 59 4240
= 23766 23767
spec 79 112 18711
spec 23768 3284 23769
subst 23703 23713 23705 23765 23770
subst 23703 23705 23698 23710 23771
* 2981 6
* 23701 168
= 23774 23766
refl 23773
law 23776
subst 23775 6 3284 21104 23777
spec 19012 1 19013
subst 23691 113 2981 23779 23693
subst 23674 23773 23700 23778 23780
subst 23674 23700 23698 23772 23781
subst 23699 23672 23698 23782 23693
+ 23696 23704
+ 5347 127
+ 23785 21343
= 23786 1
+ 64 112
+ 1 23788
+ 5337 23789
+ 8795 127
+ 5 23791
+ 5347 23792
= 23793 1
+ 5337 23788
+ 1 23795
+ 5347 23791
+ 5 23797
= 23798 8
+ 5347 12337
+ 8795 5352
= 23800 23801
spec 21544 64 21545
spec 23802 112 23803
refl 23796
law 23805
subst 23799 23795 23697 23804 23806
spec 21544 1 21545
spec 20536 23788 23808
subst 23794 23796 23698 23807 23809
+ 112 23704
+ 5337 23811
+ 127 21343
+ 5347 23813
= 23814 5352
= 23813 1
+ 112 64
+ 1 23817
+ 127 8795
+ 5 23819
= 23820 8
spec 19012 64 19013
refl 23818
law 23823
subst 23821 23817 23788 23822 23824
spec 19033 64 19034
subst 23816 23818 23789 23825 23826
refl 23812
law 23828
subst 23815 23811 23789 23827 23829
+ 23785 1
+ 5347 128
= 23831 23832
+ 11575 5
+ 23834 1
= 23835 21540
all 23836
spec 23 5337 2973
spec 23837 112 23838
spec 23833 23704 23839
subst 23787 23812 23790 23830 23840
subst 23787 23790 23698 23810 23841
+ 23696 22308
+ 23785 23011
= 23844 23831
= 23011 1
= 23011 59
subst 23847 6 3284 21104 23648
subst 23846 23711 23704 23761 23848
refl 23843
law 23850
subst 23845 22308 23704 23849 23851
= 23670 23657
= 23669 1
= 23669 4240
subst 23855 6 3284 21104 23687
subst 23854 23712 23696 23746 23856
refl 23654
law 23858
subst 23853 23594 23696 23857 23859
subst 23671 23843 23784 23852 23860
subst 23671 23784 23698 23842 23861
subst 23671 23698 23672 23783 23862
subst 23671 23672 23655 23695 23863
mp 23656 23668 23864
mp 23628 23653 23865
mp 7481 2973 23866
intro 23867
gen 23868
mp 116 2973 23869
intro 23870
dne 23871
intro 23872
intro 23873
gen 23874
gen 23875
gen 23876
mp 227 23627 23877
intro 23878
+ 5 193
= 23880 0
= 193 0
imp 23881 23882
imp 217 23883
all 23884
= 4942 0
imp 23886 231
ind 217
mp 23887 23888 4963
= 9 0
nz 8
law 23891
s 18
= 23893 1
+ 17 6
= 1 23895
addS 5 1
law 23897
refl 23880
law 23899
subst 23896 23880 9 23898 23900
subst 23894 23880 0 2973 23901
mp 23890 23892 23902
intro 23903
dne 23904
intro 23905
intro 23906
gen 23907
mp 23885 23889 23908
gen 23909
mp 219 23879 23910
intro 23911
spec 15654 1 15655
mp 108 23913 2973
mp 187 23914 2973
mp 186 23562 23915
mp 204 23916 2973
mp 8438 16707 23917
intro 23918
dne 23919
intro 23920
intro 23921
gen 23922
gen 23923
mp 215 23912 23924
intro 23925
spec 1763 1 2973
= 7558 1
= 1 133
refl 135
law 23930
subst 23929 135 17 2973 23931
subst 5958 17 135 23932 5960
= 7558 128
+ 51 2981
+ 112 193
+ 127 6
= 1 23937
= 23937 1
+ 112 456
+ 127 3284
= 23941 1
+ 51 11079
= 23943 456
refl 3282
law 23945
subst 23944 113 2981 23779 23946
+ 127 456
+ 51 128
= 23948 23949
spec 19024 51 19025
spec 23950 1 23951
subst 23942 3282 23935 23947 23952
= 23937 128
refl 23936
law 23955
subst 23954 193 456 21131 23956
subst 23939 23940 23935 23953 23957
subst 23938 23936 23935 23958 23956
+ 18773 5
= 23960 1
+ 18773 1
= 23962 23949
spec 3288 112 3289
spec 23963 1 23964
subst 23961 3282 23935 23947 23965
= 7558 13
refl 374
law 23968
subst 23967 373 3274 19569 23969
subst 23928 3281 23935 23966 23970
subst 23928 23935 23936 23959 23971
subst 23934 193 5 21862 23972
subst 23928 135 17 23933 23973
mp 1728 23927 23974
intro 23975
mp 1765 2973 23976
intro 23977
gen 23978
mp 196 6636 23979
intro 23980
dne 23981
mp 1731 2973 23982
intro 23983
= 112 113
= 1 8480
refl 8472
law 23987
subst 23986 8472 17 21490 23988
subst 23985 0 1 6623 23989
subst 4465 25 5 2973 23990
mp 37 2973 23991
intro 23992
dne 23993
mp 1731 2973 23994
intro 23995
mp 192 23984 23996
intro 23997
dne 23998
mp 1731 2973 23999
intro 24000
gen 24001
mp 107 2973 24002
intro 24003
dne 24004
intro 24005
intro 24006
gen 24007
gen 24008
mp 211 23926 24009
intro 24010
imp 1314 7376
all 24012
imp 206 24013
all 24014
imp 97 89
imp 24016 6561
all 24017
ind 206
mp 97 2973 6589
intro 24020
dne 24021
intro 24022
gen 24023
mp 24018 24019 24024
spec 175 1 2973
spec 174 17 24026
spec 23589 1 2973
= 336 6
imp 24029 89
all 24030
imp 24031 89
imp 853 24032
spec 175 17 2973
spec 24033 1 24034
mp 121 24035 2973
subst 7489 193 5 21862 24036
mp 1731 2973 24037
intro 24038
mp 512 24028 24039
mp 504 24027 24040
subst 22998 193 5 21862 24041
mp 6449 2973 24042
intro 24043
gen 24044
mp 196 6636 24045
intro 24046
dne 24047
mp 7376 2973 24048
intro 24049
spec 97 6 2973
subst 7442 0 1 6623 24051
mp 7376 2973 24052
intro 24053
mp 192 24050 24054
intro 24055
dne 24056
intro 24057
gen 24058
intro 24059
gen 24060
mp 24015 24025 24061
mp 207 24011 24062
intro 24063
imp 23882 89
= 6 193
imp 24066 89
all 24067
imp 24068 89
imp 24065 24069
imp 198 24070
all 24071
imp 231 89
= 0 193
imp 24074 89
all 24075
imp 24076 89
imp 24073 24077
ind 198
mp 231 2973 4962
intro 24080
dne 24081
intro 24082
mp 24078 24079 24083
= 193 193
spec 24067 1 2973
refl 193
law 24087
mp 24085 24086 24088
intro 24089
intro 24090
intro 24091
gen 24092
mp 24072 24084 24093
mp 199 24064 24094
intro 24095
spec 110 1 2973
spec 109 5 24097
subst 4153 5 1 2973 4238
mp 4242 24098 24099
mp 204 23563 24100
mp 8438 16707 24101
intro 24102
intro 24103
gen 24104
gen 24105
mp 190 24096 24106
intro 24107
nz 1
law 24109
= 23880 4950
+ 1 6
= 24112 4942
= 6 0
imp 24113 24114
+ 1 168
= 24116 13
= 168 5
imp 24117 24118
all 24119
spec 46 193 2973
spec 24120 0 24121
spec 24115 5 24122
= 23895 1
= 1 8472
refl 4950
law 24126
subst 24125 4950 5 8705 24127
subst 21074 5 4950 24128 2973
+ 17 3284
= 24130 1
+ 17 456
= 24132 21081
spec 18867 51 18868
spec 24133 1 24134
subst 24131 3286 21071 21079 24135
= 23895 25
subst 24137 193 456 21131 23900
subst 24124 20023 21071 24136 24138
subst 24124 21071 7 21109 24139
subst 24124 7 4950 24129 24140
mp 24111 24123 24141
mp 23882 24110 24142
mp 89 2973 24143
intro 24144
gen 24145
mp 179 2973 24146
intro 24147
dne 24148
intro 24149
gen 24150
mp 182 24108 24151
intro 24152
spec 23276 1 2973
+ 373 5
= 24155 193
subst 4763 25 5 2973 4775
subst 4153 5 25 24157 4238
= 24155 1
+ 51 42
s 25
s 135
= 1 24162
= 24162 1
+ 42 51
+ 5 112
+ 24166 51
= 24167 1
+ 1 3272
spec 20024 17 20026
+ 1 2998
+ 5 2991
= 24172 8
refl 24171
law 24174
subst 24173 2998 3272 3294 24175
+ 24166 1
= 24177 18865
spec 22 17 18588
spec 24178 51 24179
subst 24168 24171 24169 24176 24180
subst 24168 24169 24160 24170 24181
s 42
= 1 24167
+ 42 0
s 24185
+ 24166 0
s 24187
= 24188 193
add0 42
law 24190
refl 24186
law 24192
subst 24189 24185 42 24191 24193
addS 42 0
law 24195
subst 24168 24186 24183 24194 24196
refl 24165
law 24198
subst 24184 24165 24183 24197 24199
= 24162 193
spec 2982 1 2983
refl 24161
law 24203
subst 24201 25 42 24202 24204
subst 24164 24183 24165 24200 24205
subst 24164 24165 24160 24182 24206
subst 24163 24161 24160 24207 24204
+ 3274 5
= 24209 1
+ 51 135
= 24211 456
refl 21081
law 24213
subst 24212 25 42 24202 24214
spec 3283 1 3290
subst 24210 21081 24160 24215 24216
= 24155 13
refl 169
law 24219
subst 24218 168 3272 21500 24220
subst 24159 21080 24160 24217 24221
subst 24159 24160 24161 24208 24222
subst 24156 25 5 24158 24223
mp 170 24154 24224
intro 24225
mp 23278 2973 24226
intro 24227
gen 24228
mp 107 2973 24229
intro 24230
dne 24231
intro 24232
gen 24233
gen 24234
mp 176 24153 24235
intro 24236
spec 130 1 2973
+ 113 5
= 24239 18
= 11080 113
= 11079 112
imp 24241 24242
= 16193 8
= 16192 5
imp 24244 24245
all 24246
spec 40 113 2973
spec 24247 17 24248
spec 24243 5 24249
+ 11079 17
= 24251 1
+ 1 24166
+ 133 5
= 1 24254
= 24254 1
+ 17 127
+ 24257 5
= 24258 1
+ 5 2981
spec 32 112 18883
+ 17 11079
= 24262 25
refl 18865
law 24264
subst 24263 113 2981 23779 24265
+ 24257 1
+ 17 128
= 24267 24268
spec 18547 112 18548
spec 24269 1 24270
subst 24259 18865 24260 24266 24271
subst 24259 24260 24253 24261 24272
= 24254 13
spec 19012 5 19013
refl 159
law 24276
subst 24274 135 24166 24275 24277
subst 24256 24177 24253 24273 24278
subst 24255 159 24253 24279 24277
+ 2981 5
+ 23701 17
= 24282 1
+ 1 135
+ 5 133
= 24285 8
refl 24284
law 24287
subst 24286 135 24166 24275 24288
+ 23701 1
= 24290 19032
spec 22 112 18588
spec 24291 5 24292
subst 24283 24284 24253 24289 24293
= 24251 42
refl 24239
law 24296
subst 24295 113 2981 23779 24297
subst 24252 24281 24253 24294 24298
subst 24252 24253 159 24280 24299
subst 24252 159 18 2973 24300
mp 24240 24250 24301
mp 114 24238 24302
intro 24303
mp 132 2973 24304
intro 24305
gen 24306
mp 162 2973 24307
intro 24308
dne 24309
intro 24310
gen 24311
gen 24312
gen 24313
mp 167 24237 24314
intro 24315
+ 12074 1
= 24317 146
imp 24318 89
all 24319
imp 24320 89
+ 12076 1
= 24322 12074
imp 24323 89
all 24324
imp 24325 89
+ 5337 4240
+ 12074 24327
= 24328 146
spec 24324 24327 2973
+ 5347 64
+ 12076 24331
= 24332 8829
= 1 18445
refl 698
law 24335
subst 24334 698 127 2973 24336
subst 5965 127 698 24337 5967
* 18445 5
+ 5347 24339
+ 12076 24340
* 18445 1
= 24341 24342
= 1 11079
refl 113
law 24345
subst 24344 113 17 2973 24346
subst 5958 17 113 24347 5960
= 24341 1
+ 5337 11575
+ 12113 24350
+ 64 24351
* 698 113
* 18445 11079
= 1 24354
= 24354 1
+ 5 234
* 24357 2981
+ 17 375
* 24359 23701
= 24360 1
+ 64 5337
+ 12113 11575
+ 24362 24363
+ 8795 5347
+ 9465 11592
+ 24365 24366
= 24367 1
+ 5337 24363
+ 64 24369
+ 5347 24366
+ 8795 24371
= 24372 12337
+ 5347 18519
+ 9465 5352
= 24374 24375
spec 21544 12113 21545
spec 24376 11575 24377
refl 24370
law 24379
subst 24373 24369 24351 24378 24380
+ 24365 1
= 24382 23801
spec 13246 5337 13247
spec 24383 24363 24384
subst 24368 24370 24352 24381 24385
* 5 2981
* 234 2981
+ 24387 24388
* 17 23701
* 375 23701
+ 24390 24391
= 24392 1
+ 24362 24388
+ 24365 24391
= 24395 24382
= 24391 1
+ 12121 12074
+ 9473 12076
= 24399 1
+ 12113 12074
+ 9465 12076
= 24402 18519
refl 24401
law 24404
subst 24403 12074 11575 12079 24405
+ 1 12076
= 24399 24407
refl 24398
law 24409
subst 24408 12121 12113 12126 24410
subst 24400 24401 24363 24406 24411
* 375 8
+ 9473 8779
= 24413 24414
spec 12201 1 12202
spec 24415 112 24416
subst 24397 24398 24363 24412 24417
refl 24394
law 24419
subst 24396 24388 24363 24418 24420
+ 1 24391
= 24392 24422
= 24390 1
+ 59 5337
+ 69 5347
= 24426 21365
refl 24425
law 24428
subst 24427 59 64 5978 24429
spec 72 112 12767
subst 24424 24425 24362 24430 24431
refl 24389
law 24433
subst 24423 24387 24362 24432 24434
subst 24393 24394 24364 24421 24435
* 24359 1
+ 70 8779
= 24437 24438
spec 12381 234 12382
spec 24439 2981 24440
subst 24361 24389 24364 24436 24441
subst 24361 24364 24352 24386 24442
* 24357 113
* 24359 11079
= 24445 24437
refl 24444
law 24447
subst 24446 113 2981 23779 24448
* 1 11079
= 24354 24450
spec 10750 5 10751
refl 24353
law 24453
subst 24451 698 24357 24452 24454
subst 24356 24444 24358 24449 24455
subst 24356 24358 24352 24443 24456
subst 24355 24353 24352 24457 24454
+ 12113 5337
+ 64 24459
+ 11575 24460
+ 9465 5347
+ 8795 24462
+ 11592 24463
= 24464 1
+ 11575 24459
+ 64 24466
+ 11592 24462
+ 8795 24468
= 24469 12337
= 24468 1
+ 11575 5337
+ 12113 24472
+ 11592 5347
+ 9465 24474
= 24475 18519
+ 11592 1
+ 1 11592
= 24477 24478
spec 15 11575 2973
spec 24479 5337 24480
refl 24473
law 24482
subst 24476 24472 24350 24481 24483
+ 11592 18519
+ 9465 24477
= 24485 24486
+ 11613 8
+ 11613 1
+ 5 24489
= 24488 24490
all 24491
spec 34 11575 2973
spec 24492 12113 24493
spec 24487 5337 24494
subst 24471 24473 24351 24484 24495
refl 24467
law 24497
subst 24470 24466 24351 24496 24498
+ 11592 12337
+ 8795 24477
= 24500 24501
spec 24492 64 24493
spec 24502 24459 24503
subst 24465 24467 24352 24499 24504
* 698 1
+ 5337 24506
+ 11575 24507
+ 11592 24340
= 24509 24477
= 24340 1
+ 64 12113
+ 5337 24512
+ 8795 9465
+ 5347 24514
= 24515 1
+ 5337 12113
+ 64 24517
+ 5347 9465
+ 8795 24519
= 24520 12337
spec 21366 12113 21367
refl 24518
law 24523
subst 24521 24517 24459 24522 24524
spec 23802 12113 23803
subst 24516 24518 24460 24525 24526
= 24340 5352
= 24339 1
* 24357 1
* 24359 5
= 24531 1
+ 59 12121
+ 69 9473
= 24534 1
+ 64 12121
+ 8795 9473
= 24537 12337
refl 24536
law 24539
subst 24538 12121 12113 12126 24540
= 24534 12781
refl 24533
law 24543
subst 24542 59 64 5978 24544
subst 24535 24536 24512 24541 24545
spec 24439 1 24440
subst 24532 24533 24512 24546 24547
= 24339 64
refl 24506
law 24550
subst 24549 698 24357 24452 24551
subst 24529 24530 24512 24548 24552
refl 24507
law 24554
subst 24528 24506 24512 24553 24555
subst 24511 24513 24460 24527 24556
refl 24508
law 24558
subst 24510 24507 24460 24557 24559
+ 1 24340
= 24341 24561
+ 12074 24507
refl 24563
law 24564
subst 24562 12074 11575 12079 24565
subst 24349 24508 24461 24560 24566
subst 24349 24461 24352 24505 24567
subst 24349 24352 24353 24458 24568
subst 24343 113 17 24348 24569
subst 24333 698 127 24338 24570
mp 24329 24330 24571
intro 24572
mp 24326 2973 24573
intro 24574
gen 24575
mp 116 2973 24576
intro 24577
dne 24578
mp 24321 2973 24579
intro 24580
gen 24581
mp 131 2973 24582
intro 24583
dne 24584
intro 24585
intro 24586
gen 24587
gen 24588
gen 24589
gen 24590
mp 158 24316 24591
intro 24592
+ 1033 1
= 24594 133
imp 24595 89
all 24596
imp 24597 89
+ 6018 1
= 24599 1033
imp 24600 89
all 24601
imp 24602 89
+ 1033 8
= 24604 133
spec 24601 8 2973
+ 6018 18
= 24607 2981
+ 18445 1
= 24607 24609
= 24607 1
+ 112 234
+ 5 24612
+ 1 24613
+ 698 113
+ 18445 11079
= 1 24616
= 24616 1
+ 24357 2981
+ 24359 23701
= 24620 1
+ 1 24612
+ 5 24622
spec 32 24612 18883
+ 234 2981
+ 5 24625
+ 375 23701
+ 17 24627
= 24628 25
= 24627 1
+ 1 1033
+ 5 6018
= 24632 8
spec 10750 112 10751
refl 24631
law 24635
subst 24633 1033 24612 24634 24636
+ 375 8
+ 5 1104
= 24638 24639
spec 10620 1 10621
spec 24640 112 24641
subst 24630 24631 24622 24637 24642
refl 24626
law 24644
subst 24629 24625 24622 24643 24645
+ 24359 1
+ 17 1104
= 24647 24648
spec 18547 234 18548
spec 24649 2981 24650
subst 24621 24626 24623 24646 24651
subst 24621 24623 24614 24624 24652
+ 24357 113
+ 24359 11079
= 24655 24647
refl 24654
law 24657
subst 24656 113 2981 23779 24658
+ 1 11079
= 24616 24660
refl 24615
law 24662
subst 24661 698 24357 24452 24663
subst 24618 24654 24619 24659 24664
subst 24618 24619 24614 24653 24665
subst 24617 24615 24614 24666 24663
+ 24612 13
+ 127 375
+ 24669 2977
= 24670 1
+ 1 24357
+ 112 24672
+ 5 24359
+ 127 24674
= 24675 1
+ 112 24357
+ 1 24677
+ 127 24359
+ 5 24679
= 24680 8
+ 127 25
= 24682 24268
spec 19024 5 19025
spec 24683 234 24684
refl 24678
law 24686
subst 24681 24677 24613 24685 24687
spec 19033 24357 19034
subst 24676 24678 24614 24688 24689
+ 234 13
+ 112 24691
+ 375 2977
+ 127 24693
= 24694 128
= 24693 1
+ 1 698
+ 5 18445
= 24698 8
refl 24697
law 24700
subst 24699 698 24357 24452 24701
spec 24640 5 24641
subst 24696 24697 24672 24702 24703
refl 24692
law 24705
subst 24695 24691 24672 24704 24706
+ 24669 1
+ 127 1104
= 24708 24709
+ 698 1
= 24711 19021
all 24712
spec 23 112 2973
spec 24713 234 24714
spec 24710 13 24715
subst 24671 24692 24673 24707 24716
subst 24671 24673 24614 24690 24717
+ 24612 8
+ 24669 18
= 24720 24708
refl 24719
law 24722
subst 24721 8 13 18825 24723
+ 1 18
= 24607 24725
refl 24604
law 24727
subst 24726 1033 24612 24634 24728
subst 24611 24719 24668 24724 24729
subst 24611 24668 24614 24718 24730
subst 24611 24614 24615 24667 24731
subst 24610 113 17 24348 24732
subst 24608 698 127 24338 24733
mp 24605 24606 24734
intro 24735
mp 24603 2973 24736
intro 24737
gen 24738
mp 116 2973 24739
intro 24740
dne 24741
mp 24598 2973 24742
intro 24743
gen 24744
mp 131 2973 24745
intro 24746
dne 24747
intro 24748
intro 24749
gen 24750
gen 24751
gen 24752
gen 24753
mp 145 24593 24754
intro 24755
= 11081 17
spec 2666 8 2973
+ 234 18
= 24759 1
= 24759 13
= 1 16192
subst 24762 11079 112 2973 16313
subst 6909 112 11079 24763 6911
+ 1 23701
+ 16192 5
= 1 24766
= 24766 1
+ 16478 5
= 24769 1
+ 5 13717
spec 32 127 18883
+ 17 698
= 24773 25
spec 13226 1 13227
refl 19032
law 24776
subst 24774 128 13717 24775 24777
+ 16478 1
+ 17 2150
= 24779 24780
spec 18547 127 18548
spec 24781 1 24782
subst 24770 19032 24771 24778 24783
subst 24770 24771 24765 24772 24784
= 24766 13
spec 13226 5 13227
refl 11080
law 24788
subst 24786 11079 23701 24787 24789
subst 24768 24290 24765 24785 24790
subst 24767 11080 24765 24791 24789
+ 127 13
+ 234 2977
= 24794 1
+ 5 16192
= 24796 8
refl 24660
law 24798
subst 24797 11079 23701 24787 24799
all 24640
spec 34 127 2973
spec 24801 1 24802
spec 19023 5 24803
subst 24795 24660 24765 24800 24804
= 24759 2150
refl 11081
law 24807
subst 24806 8 13 18825 24808
subst 24760 24793 24765 24805 24809
subst 24760 24765 11080 24792 24810
subst 24761 11079 112 24764 24811
subst 24760 113 17 24348 24812
mp 24757 24758 24813
intro 24814
mp 2668 2973 24815
intro 24816
gen 24817
mp 116 2973 24818
intro 24819
dne 24820
mp 4634 2973 24821
intro 24822
gen 24823
mp 116 2973 24824
intro 24825
dne 24826
intro 24827
intro 24828
gen 24829
gen 24830
gen 24831
mp 126 24756 24832
intro 24833
spec 106 0 2973
= 8472 1
subst 24836 5 1 2973 8705
mp 4951 24835 24837
intro 24838
intro 24839
gen 24840
gen 24841
mp 111 24834 24842
intro 24843
= 21115 193
spec 100 51 2973
= 1 6
subst 24847 193 456 21131 24088
subst 21119 456 193 24848 21117
mp 24845 24846 24849
intro 24850
gen 24851
mp 103 24844 24852
intro 24853
spec 95 1 2973
spec 3 1 2973
mp 3 24855 24856
intro 24857
gen 24858
mp 98 24854 24859
intro 24860
= 4942 1
spec 90 0 2973
mp 24862 24863 4957
intro 24864
gen 24865
mp 93 24861 24866
intro 24867
* 69 193
* 17 221
= 24869 24870
imp 84 24871
all 24872
* 5 5974
= 404 24874
ind 84
* 5 0
* 17 0
= 24878 70
= 1 24877
mul0 1
law 24881
refl 5974
law 24883
subst 24880 5974 0 24882 24884
refl 24877
law 24886
subst 24879 0 5974 24885 24887
= 1 24878
mul0 5
law 24890
subst 24889 24877 0 24891 24887
subst 5941 24877 24874 24888 24892
mul0 59
law 24894
subst 5970 0 24874 24893 24895
mp 24875 24876 24896
* 572 6
= 24898 1
+ 82 69
* 572 5
+ 24901 572
= 24902 1
+ 83 69
+ 21785 572
= 24905 1
+ 59 5
* 17 24907
+ 69 17
* 112 24909
= 24910 478
= 1 23675
mulS 5 1
law 24913
refl 221
law 24915
subst 24912 221 24907 24914 24916
refl 24908
law 24918
subst 24911 24907 221 24917 24919
= 1 24910
+ 69 1
* 112 24922
+ 21785 478
= 24923 24924
spec 19423 59 19424
spec 24925 5 24926
subst 24921 24908 24904 24927 24919
subst 24906 24908 24870 24920 24928
= 24902 20880
refl 24900
law 24931
subst 24930 82 83 2973 24932
subst 24903 24904 24870 24929 24933
mulS 69 1
law 24935
subst 24899 24900 24870 24934 24936
intro 24937
gen 24938
mp 24873 24897 24939
gen 24940
gen 24941
mp 87 24868 24942
intro 24943
* 2277 5
= 24945 1
* 1 18
* 5 2277
= 24948 1
+ 5372 64
+ 5337 8795
= 24951 1
+ 70 64
+ 148 8795
+ 148 1
= 24954 24955
spec 66 1 2973
spec 65 5 24957
refl 24953
law 24959
subst 24956 64 59 24958 24960
= 24951 23755
spec 65 17 24957
refl 24950
law 24964
subst 24962 5372 70 24963 24965
subst 24952 24953 77 24961 24966
* 5 113
+ 5337 59
= 24968 24969
spec 73 17 18686
spec 24970 5 24971
subst 24949 24950 77 24967 24972
* 2277 1
* 1 2277
= 24974 24975
spec 66 18 2973
spec 24976 1 24977
subst 24946 24947 77 24973 24978
gen 24979
gen 24980
gen 24981
mp 81 24944 24982
intro 24983
* 17 23880
+ 69 220
= 24985 24986
imp 72 24987
all 24988
* 5 4942
+ 59 24877
= 24990 24991
ind 72
* 17 4950
= 24994 1
= 69 1
+ 59 0
+ 69 0
= 24998 24922
refl 24997
law 25000
subst 24999 0 24877 24892 25001
= 1 24998
add0 59
law 25004
subst 25003 24997 59 25005 25001
subst 24996 24997 24991 25002 25006
= 24994 70
refl 24990
law 25009
subst 25008 4942 1 4957 25010
subst 24995 59 24991 25007 25011
mp 24992 24993 25012
* 112 23895
= 25014 1
* 17 9
* 112 23893
= 25017 1
+ 68 17
* 112 18
+ 25020 112
= 25021 1
+ 71 17
+ 572 148
+ 25024 112
= 25025 1
+ 70 17
+ 69 25027
+ 148 112
+ 572 25029
+ 572 1
= 25030 25031
mulS 17 1
law 25033
subst 23595 220 25027 25034 23597
refl 25028
law 25036
subst 25032 25027 220 25035 25037
+ 25024 1
+ 572 24955
= 25039 25040
+ 4151 5
+ 25042 1
+ 4151 8
= 25043 25044
all 25045
spec 23 69 2973
spec 25046 70 25047
spec 25041 17 25048
subst 25026 25028 24986 25038 25049
= 25021 2981
refl 25019
law 25052
subst 25051 68 71 2973 25053
subst 25022 25023 24986 25050 25054
mulS 17 8
law 25056
subst 25018 25019 24986 25055 25057
= 25014 478
refl 24985
law 25060
subst 25059 23880 9 23898 25061
subst 25015 25016 24986 25058 25062
intro 25063
gen 25064
mp 24989 25013 25065
gen 25066
gen 25067
mp 75 24984 25068
intro 25069
= 221 22644
imp 65 25071
all 25072
= 5974 48
ind 65
= 24877 1
* 0 5
= 1 25077
spec 49 1 2973
refl 48
law 25080
subst 25078 48 0 25079 25081
subst 25076 0 48 25082 24882
mp 25074 25075 25083
= 23675 1
= 24909 1
+ 64 5
= 1 15670
spec 62 1 2973
spec 61 5 25089
refl 22644
law 25091
subst 25088 22644 25087 25090 25092
= 24909 42
refl 24907
law 25095
subst 25094 59 64 2973 25096
subst 25086 25087 22644 25093 25097
subst 25085 24907 22644 25098 24914
intro 25099
gen 25100
mp 25073 25084 25101
gen 25102
mp 67 25070 25103
intro 25104
* 6 193
+ 221 193
= 25106 25107
imp 61 25108
all 25109
+ 5974 0
= 22767 25111
ind 61
= 22771 1
+ 24877 0
= 1 25115
add0 5974
law 25117
refl 25111
law 25119
subst 25116 25111 5974 25118 25120
subst 5941 5974 25111 25121 24885
subst 25114 0 25111 25122 22775
mp 25112 25113 25123
* 168 6
= 25125 1
+ 273 168
= 25127 1
+ 60 6
+ 69 5
+ 25130 168
= 25131 1
+ 60 5
s 25133
+ 25130 17
s 25135
= 25136 1
+ 24907 1
s 25138
+ 24909 5
s 25140
= 25141 1
+ 24907 193
+ 24909 6
= 25144 24112
refl 25143
law 25146
subst 25145 24907 221 24917 25147
= 1 25144
addS 24907 1
law 25150
subst 25149 25143 25139 25151 25147
subst 25142 25143 25107 25148 25152
= 25136 193
+ 25130 1
+ 24922 5
= 25155 25156
+ 668 1
+ 25031 5
= 25158 25159
all 25160
spec 29 59 2973
spec 25161 1 25162
spec 25157 5 25163
refl 25134
law 25165
subst 25154 25133 25138 25164 25166
subst 25137 25139 25107 25153 25167
addS 60 5
law 25169
subst 25132 25134 25107 25168 25170
= 25127 24116
subst 25172 58 60 2973 22891
subst 25128 25129 25107 25171 25173
mulS 6 1
law 25175
subst 25126 22889 25107 25174 25176
intro 25177
gen 25178
mp 25110 25124 25179
gen 25180
mp 63 25105 25181
intro 25182
* 51 193
= 25184 193
imp 56 25185
all 25186
* 51 0
= 25188 0
ind 56
mul0 51
law 25191
mp 25189 25190 25192
* 51 6
= 25194 1
+ 55 51
+ 238 51
= 25197 1
+ 55 0
s 25199
+ 238 0
s 25201
= 25202 1
s 55
= 239 193
refl 25204
law 25206
subst 25205 55 1 2973 25207
= 25202 193
add0 55
law 25210
refl 25200
law 25212
subst 25209 25199 55 25211 25213
subst 25203 25204 193 25208 25214
addS 55 0
law 25216
subst 25198 25200 193 25215 25217
mulS 51 1
law 25219
subst 25195 25196 193 25218 25220
intro 25221
gen 25222
mp 25187 25193 25223
mp 57 25183 25224
intro 25225
= 8710 1
+ 5974 1
+ 24877 5
= 25229 1
= 25229 13
refl 25228
law 25232
subst 25231 5974 0 24882 25233
subst 25230 2 1 24856 25234
mulS 1 0
law 25236
subst 25227 25228 1 25235 25237
gen 25238
mp 54 25226 25239
intro 25240
* 0 193
= 25242 0
imp 49 25243
all 25244
* 0 0
= 25246 0
ind 49
mul0 0
law 25249
mp 25247 25248 25250
* 0 6
= 25252 1
+ 48 0
+ 25077 0
= 25255 1
add0 48
law 25257
subst 25256 48 0 2973 25258
mulS 0 1
law 25260
subst 25253 25254 0 25259 25261
intro 25262
gen 25263
mp 25245 25251 25264
mp 50 25241 25265
intro 25266
= 113 25
imp 25268 7481
= 128 8
imp 25270 23608
all 25271
spec 40 17 2973
spec 25272 5 25273
spec 25269 1 25274
= 24166 1
spec 14 5 21116
subst 25276 13 8 25277 2973
subst 3345 42 8 25278 24202
mp 36 25275 25279
intro 25280
gen 25281
gen 25282
gen 25283
mp 47 25267 25284
intro 25285
+ 17 193
= 25287 23880
imp 25288 37
imp 38 25289
all 25290
= 4950 4942
imp 25292 104
ind 38
subst 24836 4942 1 4957 2973
subst 4202 4950 1 25295 24128
intro 25296
mp 25293 25294 25297
= 24161 9
inj 25 8
law 25300
+ 112 6
= 25302 1
subst 25303 23880 9 23898 2973
= 1 25302
addS 17 1
law 25306
refl 25287
law 25308
subst 25305 25287 24161 25307 25309
subst 24164 25287 9 25304 25310
mp 25299 25301 25311
mp 36 2973 25312
intro 25313
intro 25314
gen 25315
mp 25291 25298 25316
gen 25317
gen 25318
mp 41 25286 25319
intro 25320
+ 112 18
= 25322 1
+ 2277 5
= 25324 1
+ 2977 1
+ 17 112
+ 25327 1
= 25328 19284
spec 18547 17 18548
spec 25329 1 25330
= 25324 13
refl 19
law 25333
subst 25332 18 2977 2984 25334
subst 25325 25326 31 25331 25335
= 1 25324
= 4822 19283
spec 11083 5 11084
spec 25338 1 25339
subst 25337 19 20 25340 25334
subst 25323 19 31 25336 25341
gen 25342
gen 25343
gen 25344
mp 35 25321 25345
intro 25346
+ 17 13
+ 135 17
= 1 25349
spec 11083 1 11084
spec 18546 5 25351
refl 26
law 25353
subst 25350 26 25348 25352 25354
= 25322 113
refl 20
law 25357
subst 25356 8 13 18825 25358
subst 25323 25348 26 25355 25359
subst 25325 20 26 25360 25340
gen 25361
gen 25362
gen 25363
mp 30 25347 25364
intro 25365
+ 18 193
+ 17 23880
= 25367 25368
imp 21 25369
all 25370
+ 8 0
+ 5 4942
= 25372 25373
ind 21
+ 18 0
= 25376 1
= 1 4950
refl 4942
law 25379
subst 25378 4942 1 4957 25380
subst 4754 1 4942 25381 8299
add0 8
law 25383
subst 25377 8 25373 25382 25384
mp 25374 25375 25385
+ 2277 6
= 25387 1
s 19
s 25324
= 25390 1
s 20
s 25322
= 25393 1
+ 17 9
+ 112 23893
= 25396 113
refl 25395
law 25398
subst 25397 9 23880 23901 25399
= 1 25396
addS 17 8
law 25402
subst 25401 25395 25392 25403 25399
subst 25394 25395 25368 25400 25404
= 25390 193
refl 25389
law 25407
subst 25406 19 20 2973 25408
subst 25391 25392 25368 25405 25409
addS 18 1
law 25411
subst 25388 25389 25368 25410 25412
intro 25413
gen 25414
mp 25371 25386 25415
gen 25416
gen 25417
mp 24 25366 25418
intro 25419
= 23880 21066
imp 14 25421
all 25422
= 4942 2
ind 14
= 1 14704
refl 2
law 25427
subst 25426 2 1 24856 25428
subst 4951 1 2 25429 4957
mp 25424 25425 25430
s 13
= 1 21069
spec 11 1 2973
spec 10 5 25434
subst 25433 21066 25432 25435 21133
= 23893 193
refl 9
law 25438
subst 25437 8 13 2973 25439
subst 23894 25432 21066 25436 25440
subst 24124 9 21066 25441 23898
intro 25442
gen 25443
mp 25423 25431 25444
gen 25445
mp 16 25420 25446
intro 25447
+ 6 193
s 23880
= 25449 25450
imp 10 25451
all 25452
+ 193 0
= 25454 21120
ind 10
+ 6 0
= 25457 1
subst 24066 1 4942 25381 24088
add0 193
law 25460
subst 25458 193 21120 25459 25461
mp 25455 25456 25462
+ 168 6
= 25464 1
s 7
s 21072
= 25467 1
s 9
s 23893
= 25470 193
refl 25469
law 25472
subst 25471 9 23880 23901 25473
= 25467 193
refl 25466
law 25476
subst 25475 7 9 2973 25477
subst 25468 25469 25450 25474 25478
addS 6 1
law 25480
subst 25465 25466 25450 25479 25481
intro 25482
gen 25483
mp 25453 25463 25484
gen 25485
mp 12 25448 25486
intro 25487
+ 0 193
= 25489 193
imp 3 25490
all 25491
+ 0 0
= 25493 0
ind 3
mp 25494 25495 8373
+ 0 6
= 25497 1
s 2
s 14704
= 25500 193
refl 25499
law 25502
subst 25501 2 1 2973 25503
addS 0 1
law 25505
subst 25498 25499 193 25504 25506
intro 25507
gen 25508
mp 25492 25496 25509
mp 4 25488 25510"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 11 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))))) ∧ (n2 = (n3 * n4)))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))) :=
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
