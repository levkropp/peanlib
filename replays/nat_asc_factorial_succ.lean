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
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n7
s 75
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
+ 1 3
v n6
s 106
+ 75 107
= 105 108
imp 109 9
all 110
imp 111 9
v n5
s 113
+ 106 114
= 105 115
imp 112 116
+ 108 3
= 118 1
imp 119 9
all 120
imp 121 9
= 3 0
imp 122 123
imp 124 9
imp 117 125
imp 126 9
= 32 107
imp 128 9
all 129
imp 130 9
= 5 0
imp 131 132
+ 107 3
= 134 5
imp 135 9
all 136
imp 137 9
+ 26 33
= 139 40
= 24 25
imp 141 9
all 142
imp 143 9
imp 144 69
all 145
all 146
+ 114 3
* 76 5
s 149
= 148 150
imp 151 9
all 152
imp 153 9
* 3 150
+ 155 113
= 13 156
imp 157 9
all 158
imp 159 9
imp 160 9
imp 154 161
imp 162 9
imp 163 9
imp 147 164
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
v n14
s 176
= 24 177
imp 178 9
all 179
imp 180 9
imp 181 69
all 182
all 183
v n12
s 185
s 186
* 187 5
s 188
= 74 189
imp 190 9
all 191
imp 192 9
* 3 189
+ 194 40
= 13 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 193 200
imp 201 9
imp 202 9
imp 184 203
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
v n8
= 24 215
imp 216 9
all 217
imp 218 9
imp 219 69
all 220
all 221
s 33
+ 223 3
* 107 5
s 225
= 224 226
imp 227 9
all 228
imp 229 9
* 3 226
+ 231 33
= 13 232
imp 233 9
all 234
imp 235 9
imp 236 9
imp 230 237
imp 238 9
imp 239 9
imp 222 240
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
* 252 113
= 253 13
imp 254 9
imp 251 255
imp 256 9
imp 257 9
imp 214 258
imp 259 9
imp 260 9
imp 175 261
imp 262 9
imp 263 9
imp 140 264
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
imp 138 278
imp 279 9
imp 133 280
imp 281 9
imp 282 9
imp 127 283
imp 284 9
imp 285 9
all 286
imp 287 9
= 33 252
imp 289 9
imp 288 290
imp 291 9
imp 292 9
imp 104 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
= 74 150
imp 302 9
all 303
imp 304 9
+ 155 40
= 13 306
imp 307 9
all 308
imp 309 9
imp 310 9
imp 305 311
imp 312 9
imp 313 9
imp 147 314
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
+ 75 106
= 105 326
imp 327 9
all 328
imp 329 9
+ 106 113
= 105 331
imp 330 332
+ 326 3
= 334 1
imp 335 9
all 336
imp 337 9
imp 338 123
imp 339 9
imp 333 340
imp 341 9
= 32 106
imp 343 9
all 344
imp 345 9
imp 346 132
+ 106 3
= 348 5
imp 349 9
all 350
imp 351 9
+ 25 33
= 353 40
= 24 176
imp 355 9
all 356
imp 357 9
imp 358 69
all 359
all 360
* 186 5
s 362
= 74 363
imp 364 9
all 365
imp 366 9
* 3 363
+ 368 40
= 13 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 367 374
imp 375 9
imp 376 9
imp 361 377
imp 378 9
imp 379 9
imp 22 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 385 9
all 386
imp 387 9
imp 388 258
imp 389 9
imp 390 9
imp 175 391
imp 392 9
imp 393 9
imp 354 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 405 9
all 406
imp 407 9
imp 352 408
imp 409 9
imp 347 410
imp 411 9
imp 412 9
imp 342 413
imp 414 9
imp 415 9
all 416
imp 417 9
= 13 252
imp 419 9
imp 418 420
imp 421 9
imp 422 9
imp 325 423
imp 424 9
imp 425 9
all 426
imp 427 9
imp 428 9
all 429
imp 430 9
+ 33 13
* 432 3
= 5 433
imp 431 434
imp 301 435
all 436
all 437
all 438
all 439"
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
imp 1977 191
imp 2007 1951
imp 2140 89
imp 2141 89
imp 1983 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1982 2156
imp 2157 89
imp 2139 2158
imp 2159 89
* 369 5
* 1 168
= 2161 2162
imp 2160 2163
imp 1844 2164
all 2165
all 2166
all 2167
all 2168
+ 127 51
s 2170
+ 2171 1
+ 112 51
= 2172 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 191
+ 2173 1
= 2179 2170
imp 2180 89
all 2181
imp 2182 89
+ 583 51
+ 2184 112
+ 590 51
= 2185 2186
+ 1156 51
= 169 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 286
all 2193
all 2194
+ 894 51
s 2196
* 2197 5
s 2198
= 902 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 435
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2195 2213
imp 2214 89
imp 2215 89
imp 247 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
+ 1035 51
= 169 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 286
all 2230
all 2231
+ 794 51
s 2233
* 2234 5
s 2235
= 633 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 127
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
imp 2249 89
imp 2232 2250
imp 2251 89
imp 2252 89
imp 247 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 1618
imp 2262 89
imp 2263 89
imp 2224 2264
imp 2265 89
imp 2266 89
imp 2187 2267
imp 2268 89
imp 2269 89
all 2270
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
imp 2183 2281
imp 2282 89
imp 2178 2283
imp 2284 89
* 2173 5
+ 17 51
* 1 2287
= 2286 2288
imp 2285 2289
imp 1844 2290
all 2291
all 2292
all 2293
all 2294
= 169 2233
imp 2296 89
all 2297
imp 2298 89
imp 2299 286
all 2300
all 2301
s 2186
* 2303 5
s 2304
= 633 2305
imp 2306 89
all 2307
imp 2308 89
* 1 2305
+ 2310 127
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
imp 2318 89
imp 2302 2319
imp 2320 89
imp 2321 89
imp 247 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
s 2184
+ 2331 1
+ 435 51
= 2332 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 191
+ 2333 1
= 2339 2184
imp 2340 89
all 2341
imp 2342 89
+ 761 51
+ 2344 112
= 2345 2233
+ 1148 51
= 169 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 286
all 2352
all 2353
s 2188
* 2355 5
s 2356
= 902 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 435
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
imp 2354 2371
imp 2372 89
imp 2373 89
imp 247 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
+ 1119 51
= 169 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 286
all 2388
all 2389
s 2225
* 2391 5
s 2392
= 633 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 127
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
imp 2406 89
imp 2390 2407
imp 2408 89
imp 2409 89
imp 247 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 1618
imp 2419 89
imp 2420 89
imp 2382 2421
imp 2422 89
imp 2423 89
imp 2346 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2343 2438
imp 2439 89
imp 2338 2440
imp 2441 89
= 112 59
imp 2443 89
imp 2442 2444
imp 2445 89
imp 2446 89
imp 2330 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
+ 844 1
= 2456 435
imp 2457 89
all 2458
imp 2459 89
imp 2460 191
+ 435 1
= 2462 583
imp 2463 89
all 2464
imp 2465 89
+ 761 112
= 2467 794
= 902 1159
imp 2469 89
all 2470
imp 2471 89
+ 1164 435
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2472 2478
imp 2479 89
imp 2480 89
imp 1155 2481
imp 2482 89
imp 2483 89
imp 247 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 633 1478
imp 2493 89
all 2494
imp 2495 89
+ 1483 127
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2496 2502
imp 2503 89
imp 2504 89
imp 1475 2505
imp 2506 89
imp 2507 89
imp 247 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 1618
imp 2517 89
imp 2518 89
imp 2492 2519
imp 2520 89
imp 2521 89
imp 2468 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2466 2536
imp 2537 89
imp 2461 2538
imp 2539 89
imp 2130 89
imp 2540 2541
imp 2542 89
imp 2543 89
imp 965 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
* 2173 1
= 5 2553
imp 2552 2554
imp 2455 2555
all 2556
all 2557
all 2558
all 2559
imp 446 201
imp 117 191
imp 2562 89
imp 2561 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
all 2568
all 2569
= 302 892
imp 2571 89
all 2572
imp 2573 89
+ 112 17
= 302 2575
imp 2574 2576
+ 892 1
= 2578 51
imp 2579 89
all 2580
imp 2581 89
imp 2582 191
imp 2583 89
imp 2577 2584
imp 2585 89
imp 494 1461
= 1771 127
imp 1258 1823
imp 2589 89
imp 2590 89
imp 2588 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 121 2605
imp 2606 89
imp 2587 2607
imp 2608 89
imp 2609 89
imp 2586 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
all 2618
all 2619
= 18 112
imp 1770 2621
imp 132 1461
imp 2623 89
imp 2622 2624
imp 2625 89
imp 1770 443
imp 132 191
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2631 104
imp 2626 2632
all 2633
all 2634
all 2635
all 2636
= 302 1686
imp 2638 89
all 2639
imp 2640 89
imp 2641 2571
+ 1686 1
= 2643 51
imp 2644 89
all 2645
imp 2646 89
imp 2647 191
imp 2648 89
imp 2642 2649
imp 2650 89
= 7 127
imp 2652 89
all 2653
imp 2654 89
= 17 0
imp 2655 2656
= 1467 127
* 59 583
= 2659 17
imp 2660 89
imp 999 2661
imp 2662 89
imp 2663 89
imp 1538 2664
imp 2665 89
imp 2666 89
imp 1258 2667
imp 2668 89
imp 2669 89
imp 2658 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 706 2684
imp 2685 89
imp 2657 2686
imp 2687 89
imp 2688 89
imp 2651 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2586 2609
imp 2694 2695
all 2696
all 2697
all 2698
all 2699
imp 2655 1461
imp 1258 1547
imp 2702 89
imp 2703 89
imp 2658 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 706 2718
imp 2719 89
imp 2701 2720
imp 2721 89
imp 2722 89
imp 2651 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 104
imp 2694 2729
all 2730
all 2731
all 2732
all 2733
+ 761 590
= 302 2735
imp 2736 89
all 2737
imp 2738 89
+ 590 583
= 302 2740
imp 2739 2741
+ 2735 1
= 2743 51
imp 2744 89
all 2745
imp 2746 89
imp 2747 191
imp 2748 89
imp 2742 2749
imp 2750 89
= 7 590
imp 2752 89
all 2753
imp 2754 89
imp 2755 1461
+ 590 1
= 2757 5
imp 2758 89
all 2759
imp 2760 89
+ 894 112
= 2762 127
= 633 1122
imp 2764 89
all 2765
imp 2766 89
+ 1127 127
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 1118 2776
imp 2777 89
imp 2778 89
imp 247 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 1544
imp 2788 89
imp 2789 89
imp 1258 2790
imp 2791 89
imp 2792 89
imp 2763 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2761 2807
imp 2808 89
imp 2756 2809
imp 2810 89
imp 2811 89
imp 2751 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 2069
imp 2818 89
imp 2819 89
imp 1094 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
+ 583 435
= 302 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 2638
+ 2829 1
= 2835 51
imp 2836 89
all 2837
imp 2838 89
imp 2839 191
imp 2840 89
imp 2834 2841
imp 2842 89
= 7 435
imp 2844 89
all 2845
imp 2846 89
imp 2847 1461
= 2462 5
imp 2849 89
all 2850
imp 2851 89
= 2467 127
imp 2516 1544
imp 2854 89
imp 2855 89
imp 1258 2856
imp 2857 89
imp 2858 89
imp 2853 2859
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
imp 2870 89
all 2871
imp 2872 89
imp 2852 2873
imp 2874 89
imp 2848 2875
imp 2876 89
imp 2877 89
imp 2843 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 2130
imp 2104 2884
imp 2828 2885
all 2886
all 2887
all 2888
all 2889
all 2890
imp 2741 89
all 2892
imp 2893 89
imp 2894 2830
+ 2740 1
= 2896 51
imp 2897 89
all 2898
imp 2899 89
imp 2900 191
imp 2901 89
imp 2895 2902
imp 2903 89
= 7 583
imp 2905 89
all 2906
imp 2907 89
imp 2908 1461
= 1104 5
imp 2910 89
all 2911
imp 2912 89
= 1109 127
imp 1184 1544
imp 2915 89
imp 2916 89
imp 1258 2917
imp 2918 89
imp 2919 89
imp 2914 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2913 2934
imp 2935 89
imp 2909 2936
imp 2937 89
imp 2938 89
imp 2904 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 2444
imp 2945 89
imp 2946 89
imp 965 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
= 736 435
imp 2956 89
all 2957
imp 2958 89
imp 2959 191
= 2462 112
imp 2961 89
all 2962
imp 2963 89
= 2467 583
imp 1070 2519
imp 2966 89
imp 2967 89
imp 2965 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2964 2982
imp 2983 89
imp 2960 2984
imp 2985 89
imp 2986 2444
imp 2987 89
imp 2988 89
imp 965 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2586 2997
imp 2955 2998
all 2999
all 3000
all 3001
all 3002
imp 201 2565
all 3004
all 3005
all 3006
imp 2129 2541
imp 3008 89
imp 3009 89
imp 2104 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 191
imp 1731 3019
all 3020
all 3021
all 3022
= 2575 0
imp 3024 89
* 2575 1
= 5 3026
hyp
= 892 193
imp 3029 89
all 3030
spec 198 2575 3028
mp 3025 3032 3028
* 892 5
= 17 3034
= 112 1
+ 1 51
* 3037 5
* 1686 17
= 1 3039
* 1 17
+ 5 51
* 3042 17
= 3041 3043
= 1 1686
refl 892
law 3046
subst 3045 892 193 3028 3047
* 6 17
= 3049 1
+ 64 5
= 1 3043
= 3043 1
* 302 5
+ 51 5
* 3055 17
= 3056 1
+ 5 64
= 25 42
spec 15 5 3028
spec 3059 64 3060
+ 233 64
* 51 17
* 5 17
+ 3063 3064
+ 1 3064
= 3065 3066
spec 56 5 3028
refl 3062
law 3069
subst 3067 233 5 3068 3070
* 3055 1
+ 55 59
= 3072 3073
all 3074
spec 80 51 3028
spec 3075 1 3076
spec 3074 5 3077
subst 3057 3062 3058 3071 3078
subst 3057 3058 3051 3061 3079
= 3043 3041
spec 15 1 3028
spec 14 51 3082
refl 3038
law 3084
subst 3081 3037 302 3083 3085
subst 3053 3054 3051 3080 3086
subst 3052 3038 3051 3087 3085
= 3049 3041
= 6 1
= 1 3042
= 3042 1
+ 1 0
s 3093
+ 5 0
s 3095
= 3096 193
add0 1
law 3098
refl 3094
law 3100
subst 3097 3093 1 3099 3101
addS 1 0
law 3103
subst 3092 3094 193 3102 3104
refl 3037
law 3106
subst 3091 3037 193 3105 3107
subst 3090 3037 302 3083 3108
* 193 5
refl 3110
law 3111
subst 3089 193 302 3109 3112
subst 3050 3054 3051 3080 3113
subst 3050 3051 3038 3088 3114
subst 3044 193 892 3048 3115
refl 3034
law 3117
subst 3040 3034 3038 3116 3118
= 736 583
imp 3120 89
all 3121
imp 3122 89
imp 3123 191
= 1104 112
imp 3125 89
all 3126
imp 3127 89
= 1109 583
imp 1070 2046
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
imp 3150 2444
imp 3151 89
imp 3152 89
imp 1094 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
= 169 2196
imp 3162 89
all 3163
imp 3164 89
imp 3165 286
all 3166
all 3167
s 2344
* 3169 5
s 3170
= 633 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 127
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3168 3185
imp 3186 89
imp 3187 89
imp 247 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
s 2173
+ 3197 1
= 3198 2184
imp 3199 89
all 3200
imp 3201 89
imp 3202 191
+ 2184 1
= 3204 2173
imp 3205 89
all 3206
imp 3207 89
+ 2233 112
= 3209 2184
= 902 2236
imp 3211 89
all 3212
imp 3213 89
+ 2241 435
= 17 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3214 3220
imp 3221 89
imp 3222 89
imp 2232 3223
imp 3224 89
imp 3225 89
imp 247 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
= 633 2357
imp 3235 89
all 3236
imp 3237 89
+ 2362 127
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3238 3244
imp 3245 89
imp 3246 89
imp 2354 3247
imp 3248 89
imp 3249 89
imp 247 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 1618
imp 3259 89
imp 3260 89
imp 3234 3261
imp 3262 89
imp 3263 89
imp 3210 3264
imp 3265 89
imp 3266 89
all 3267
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
imp 3208 3278
imp 3279 89
imp 3203 3280
imp 3281 89
imp 3282 2069
imp 3283 89
imp 3284 89
imp 3196 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
= 2172 2186
imp 3294 89
all 3295
imp 3296 89
imp 3297 191
+ 2186 1
= 3299 2170
imp 3300 89
all 3301
imp 3302 89
+ 2196 112
= 3304 2186
+ 1111 51
= 169 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 286
all 3311
all 3312
s 2383
* 3314 5
s 3315
= 633 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 127
= 17 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
imp 3329 89
imp 3313 3330
imp 3331 89
imp 3332 89
imp 247 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 1618
imp 3342 89
imp 3343 89
imp 2224 3344
imp 3345 89
imp 3346 89
imp 3305 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3303 3361
imp 3362 89
imp 3298 3363
imp 3364 89
= 435 59
imp 3366 89
imp 3365 3367
imp 3368 89
imp 3369 89
imp 2261 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
= 633 590
imp 3379 89
all 3380
imp 3381 89
imp 3382 191
= 2757 127
imp 3384 89
all 3385
imp 3386 89
= 2762 590
imp 2787 1618
imp 3389 89
imp 3390 89
imp 1796 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3387 3408
imp 3409 89
imp 3383 3410
imp 3411 89
imp 3412 2541
imp 3413 89
imp 3414 89
imp 1820 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
* 3042 1
= 112 3424
imp 3423 3425
imp 3378 3426
= 633 2199
imp 3428 89
all 3429
imp 3430 89
+ 2204 127
= 17 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3431 3437
imp 3438 89
imp 3439 89
imp 2195 3440
imp 3441 89
imp 3442 89
imp 247 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
s 2333
+ 3452 1
= 3453 2344
imp 3454 89
all 3455
imp 3456 89
imp 3457 191
+ 2344 1
= 3459 2333
imp 3460 89
all 3461
imp 3462 89
+ 2225 112
= 3464 2344
= 902 2393
imp 3466 89
all 3467
imp 3468 89
+ 2398 435
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 2390 3478
imp 3479 89
imp 3480 89
imp 247 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
v n16
+ 3490 51
= 169 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 286
all 3496
all 3497
s 2347
* 3499 5
s 3500
= 633 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 127
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3514 89
imp 3498 3515
imp 3516 89
imp 3517 89
imp 247 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 1618
imp 3527 89
imp 3528 89
imp 3489 3529
imp 3530 89
imp 3531 89
imp 3465 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3463 3546
imp 3547 89
imp 3458 3548
imp 3549 89
imp 3550 2444
imp 3551 89
imp 3552 89
imp 3451 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
= 902 761
imp 3562 89
all 3563
imp 3564 89
imp 3565 191
+ 761 1
= 3567 435
imp 3568 89
all 3569
imp 3570 89
+ 1035 112
= 3572 761
= 169 3490
imp 3574 89
all 3575
imp 3576 89
imp 3577 286
all 3578
all 3579
s 1148
* 3581 5
s 3582
= 633 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 127
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
imp 3596 89
imp 3580 3597
imp 3598 89
imp 3599 89
imp 247 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 1618
imp 3609 89
imp 3610 89
imp 1503 3611
imp 3612 89
imp 3613 89
imp 3573 3614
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
imp 3625 89
all 3626
imp 3627 89
imp 3571 3628
imp 3629 89
imp 3566 3630
imp 3631 89
imp 3632 2541
imp 3633 89
imp 3634 89
imp 1538 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
* 2287 1
= 5 3644
imp 3643 3645
imp 3561 3646
all 3647
spec 2559 1 3028
spec 2558 112 3649
spec 3648 17 3650
spec 3427 5 3651
= 736 2186
imp 3653 89
all 3654
imp 3655 89
imp 3656 191
= 3299 112
imp 3658 89
all 3659
imp 3660 89
= 3304 583
imp 1070 3344
imp 3663 89
imp 3664 89
imp 3662 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3661 3679
imp 3680 89
imp 3657 3681
imp 3682 89
imp 3683 3367
imp 3684 89
imp 3685 89
imp 2261 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
subst 3091 3037 302 3083 3107
subst 3090 302 3037 3695 3109
subst 3091 193 892 3048 3696
s 2735
+ 3698 1
= 3699 112
imp 3700 89
all 3701
imp 3702 89
imp 3703 191
= 113 2735
imp 3705 89
all 3706
imp 3707 89
+ 1035 894
= 1771 3709
+ 3490 1111
= 169 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 286
all 3716
all 3717
+ 1148 1119
s 3719
* 3720 5
s 3721
= 902 3722
imp 3723 89
all 3724
imp 3725 89
* 1 3722
+ 3727 435
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
imp 3735 89
imp 3718 3736
imp 3737 89
imp 3738 89
imp 247 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 1848
imp 3748 89
imp 3749 89
imp 3710 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3708 3764
imp 3765 89
imp 3704 3766
imp 3767 89
imp 3768 3367
imp 3769 89
imp 3770 89
imp 1437 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
= 632 1
+ 51 112
= 1 2170
+ 1 127
= 128 3783
spec 15 112 3028
spec 3784 51 3785
refl 2173
law 3787
subst 3782 2173 3781 3786 3788
= 2170 1
+ 112 0
s 3791
+ 127 0
s 3793
= 3794 193
add0 112
law 3796
refl 3792
law 3798
subst 3795 3791 112 3797 3799
addS 112 0
law 3801
subst 3790 3792 369 3800 3802
subst 3782 2173 369 3803 3788
subst 3780 2173 3781 3786 3804
subst 3780 3781 2173 3789 3805
+ 435 632
= 302 3807
imp 3808 89
all 3809
imp 3810 89
+ 51 892
+ 127 369
= 3812 3813
imp 3811 3814
+ 3807 1
= 3816 51
imp 3817 89
all 3818
imp 3819 89
= 892 0
imp 3820 3821
imp 3822 89
imp 3815 3823
imp 3824 89
= 169 1511
imp 3826 89
all 3827
imp 3828 89
imp 3829 286
all 3830
all 3831
s 903
* 3833 5
s 3834
= 633 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 127
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3848 89
imp 3832 3849
imp 3850 89
imp 3851 89
imp 247 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
+ 761 938
= 302 3861
imp 3862 89
all 3863
imp 3864 89
+ 590 844
= 302 3866
imp 3865 3867
+ 3861 1
= 3869 51
imp 3870 89
all 3871
imp 3872 89
imp 3873 191
imp 3874 89
imp 3868 3875
imp 3876 89
= 7 938
imp 3878 89
all 3879
imp 3880 89
imp 3881 1461
= 1097 5
imp 3883 89
all 3884
imp 3885 89
+ 1511 112
= 3887 127
s 1111
= 169 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 286
all 3894
all 3895
s 1120
* 3897 5
s 3898
= 633 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 127
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
imp 3912 89
imp 3896 3913
imp 3914 89
imp 3915 89
imp 247 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 1544
imp 3925 89
imp 3926 89
imp 1258 3927
imp 3928 89
imp 3929 89
imp 3888 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3886 3944
imp 3945 89
imp 3882 3946
imp 3947 89
imp 3948 89
imp 3877 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 2069
imp 3955 89
imp 3956 89
imp 3860 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
+ 794 903
= 302 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 3862
+ 3966 1
= 3972 51
imp 3973 89
all 3974
imp 3975 89
imp 3976 191
imp 3977 89
imp 3971 3978
imp 3979 89
= 7 903
imp 3981 89
all 3982
imp 3983 89
imp 3984 1461
+ 903 1
= 3986 5
imp 3987 89
all 3988
imp 3989 89
+ 1476 112
= 3991 127
s 3490
= 169 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 286
all 3998
all 3999
s 3581
* 4001 5
s 4002
= 633 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 127
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 4000 4017
imp 4018 89
imp 4019 89
imp 247 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 1544
imp 4029 89
imp 4030 89
imp 1258 4031
imp 4032 89
imp 4033 89
imp 3992 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 3990 4048
imp 4049 89
imp 3985 4050
imp 4051 89
imp 4052 89
imp 3980 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 3367
imp 4059 89
imp 4060 89
imp 1948 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
+ 583 634
= 302 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 3808
+ 4070 1
= 4076 51
imp 4077 89
all 4078
imp 4079 89
imp 4080 191
imp 4081 89
imp 4075 4082
imp 4083 89
= 736 938
imp 4085 89
all 4086
imp 4087 89
imp 4088 191
= 1097 112
imp 4090 89
all 4091
imp 4092 89
= 3887 583
imp 3924 1618
imp 4095 89
imp 4096 89
imp 1070 4097
imp 4098 89
imp 4099 89
imp 4094 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4093 4114
imp 4115 89
imp 4089 4116
imp 4117 89
imp 4118 3367
imp 4119 89
imp 4120 89
imp 1948 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4084 4129
imp 4069 4130
+ 894 1043
= 302 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 3967
+ 4132 1
= 4138 51
imp 4139 89
all 4140
imp 4141 89
imp 4142 191
imp 4143 89
imp 4137 4144
imp 4145 89
= 7 1043
imp 4147 89
all 4148
imp 4149 89
imp 4150 1461
+ 1043 1
= 4152 5
imp 4153 89
all 4154
imp 4155 89
+ 1157 112
= 4157 127
v n17
s 4159
= 169 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 286
all 4165
all 4166
s 3889
* 4168 5
s 4169
= 633 4170
imp 4171 89
all 4172
imp 4173 89
* 1 4170
+ 4175 127
= 17 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4174 4181
imp 4182 89
imp 4183 89
imp 4167 4184
imp 4185 89
imp 4186 89
imp 247 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 1544
imp 4196 89
imp 4197 89
imp 1258 4198
imp 4199 89
imp 4200 89
imp 4158 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4156 4215
imp 4216 89
imp 4151 4217
imp 4218 89
imp 4219 89
imp 4146 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 2444
imp 4226 89
imp 4227 89
imp 1614 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 3867 89
all 4237
imp 4238 89
imp 4239 4071
+ 3866 1
= 4241 51
imp 4242 89
all 4243
imp 4244 89
imp 4245 191
imp 4246 89
imp 4240 4247
imp 4248 89
= 736 903
imp 4250 89
all 4251
imp 4252 89
imp 4253 191
= 3986 112
imp 4255 89
all 4256
imp 4257 89
= 3991 583
imp 4028 1618
imp 4260 89
imp 4261 89
imp 1070 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
imp 4267 89
all 4268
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
imp 4258 4279
imp 4280 89
imp 4254 4281
imp 4282 89
imp 4283 2444
imp 4284 89
imp 4285 89
imp 1614 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4249 4294
imp 4236 4295
all 4296
+ 1035 583
= 302 4298
imp 4299 89
all 4300
imp 4301 89
+ 894 435
= 302 4303
imp 4302 4304
+ 4298 1
= 4306 51
imp 4307 89
all 4308
imp 4309 89
imp 4310 191
imp 4311 89
imp 4305 4312
imp 4313 89
imp 4314 2939
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 2444
imp 4320 89
imp 4321 89
imp 965 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
= 302 2467
imp 4331 89
all 4332
imp 4333 89
+ 590 17
= 302 4335
imp 4334 4336
+ 2467 1
= 4338 51
imp 4339 89
all 4340
imp 4341 89
imp 4342 191
imp 4343 89
imp 4337 4344
imp 4345 89
imp 4346 2997
imp 4330 4347
all 4348
all 4349
spec 3002 127 3028
spec 4350 369 4351
spec 4297 17 4352
spec 4131 892 4353
mp 3965 4354 3028
imp 3808 4084
= 8 4070
= 25 3866
imp 4358 89
all 4359
imp 4360 89
imp 4361 4357
= 4241 17
imp 4363 89
all 4364
imp 4365 89
imp 4366 191
imp 4367 89
imp 4362 4368
imp 4369 89
imp 4357 4370
all 4371
spec 3006 3813 3028
spec 4372 51 4373
spec 4356 892 4374
+ 51 1686
= 4376 1
+ 112 127
+ 51 4378
= 1 3807
= 3807 1
+ 127 3781
+ 51 127
+ 435 4383
= 4384 1
= 4376 302
+ 1 435
= 2462 4387
spec 15 127 3028
spec 4388 112 4389
refl 3812
law 4391
subst 4386 892 4378 4390 4392
+ 435 302
+ 51 2462
= 4394 4395
+ 583 8
+ 5 1104
= 4397 4398
all 4399
spec 34 127 3028
spec 4400 51 4401
spec 4396 112 4402
subst 4385 3812 4379 4393 4403
= 3807 2462
refl 3813
law 4406
subst 4405 369 3781 3805 4407
subst 4381 4382 4379 4404 4408
subst 4380 3813 4379 4409 4407
subst 4377 4379 3813 4410 4393
mp 3814 4375 4411
mp 3825 4355 4412
subst 3779 369 2173 3806 4413
subst 3694 892 3037 3697 4414
mp 3293 3652 4415
imp 2817 2444
imp 4417 89
imp 4418 89
imp 1094 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
+ 794 761
= 302 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 2736
+ 4428 1
= 4434 51
imp 4435 89
all 4436
imp 4437 89
imp 4438 191
imp 4439 89
imp 4433 4440
imp 4441 89
= 7 761
imp 4443 89
all 4444
imp 4445 89
imp 4446 1461
= 3567 5
imp 4448 89
all 4449
imp 4450 89
= 3572 127
imp 3608 1544
imp 4453 89
imp 4454 89
imp 1258 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4451 4472
imp 4473 89
imp 4447 4474
imp 4475 89
imp 4476 89
imp 4442 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 2069
imp 4483 89
imp 4484 89
imp 1820 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
= 736 590
imp 4494 89
all 4495
imp 4496 89
imp 4497 191
= 2757 112
imp 4499 89
all 4500
imp 4501 89
= 2762 583
imp 1070 3391
imp 4504 89
imp 4505 89
imp 4503 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4502 4520
imp 4521 89
imp 4498 4522
imp 4523 89
imp 4524 2069
imp 4525 89
imp 4526 89
imp 1820 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 2843 4535
imp 4493 4536
+ 894 794
= 302 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 4429
+ 4538 1
= 4544 51
imp 4545 89
all 4546
imp 4547 89
imp 4548 191
imp 4549 89
imp 4543 4550
imp 4551 89
= 7 794
imp 4553 89
all 4554
imp 4555 89
imp 4556 1461
+ 794 1
= 4558 5
imp 4559 89
all 4560
imp 4561 89
+ 1156 112
= 4563 127
= 169 4159
imp 4565 89
all 4566
imp 4567 89
imp 4568 286
all 4569
all 4570
* 3889 5
s 4572
= 633 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 127
= 17 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
imp 4586 89
imp 4571 4587
imp 4588 89
imp 4589 89
imp 247 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 1544
imp 4599 89
imp 4600 89
imp 1258 4601
imp 4602 89
imp 4603 89
imp 4564 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4562 4618
imp 4619 89
imp 4557 4620
imp 4621 89
imp 4622 89
imp 4552 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 2444
imp 4629 89
imp 4630 89
imp 1538 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
= 736 761
imp 4640 89
all 4641
imp 4642 89
imp 4643 191
= 3567 112
imp 4645 89
all 4646
imp 4647 89
= 3572 583
imp 1070 3611
imp 4650 89
imp 4651 89
imp 4649 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4648 4666
imp 4667 89
imp 4644 4668
imp 4669 89
imp 4670 2444
imp 4671 89
imp 4672 89
imp 1538 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 2904 4681
imp 4639 4682
all 4683
spec 4350 112 4351
spec 4684 5 4685
spec 4537 1 4686
mp 4427 4687 3028
imp 2638 2843
= 8 2829
= 25 2740
imp 4691 89
all 4692
imp 4693 89
imp 4694 4690
= 2896 17
imp 4696 89
all 4697
imp 4698 89
imp 4699 191
imp 4700 89
imp 4695 4701
imp 4702 89
imp 4690 4703
all 4704
spec 3006 892 3028
spec 4705 51 4706
spec 4689 1 4707
= 3055 1
subst 3045 892 3037 3697 3047
subst 4709 3037 892 4710 3695
mp 2571 4708 4711
mp 2651 4688 4712
mp 3161 4416 4713
subst 3036 3038 3034 3119 4714
mp 3035 3028 4715
intro 4716
gen 4717
mp 3031 3033 4718
intro 4719
dne 4720
mp 3027 3028 4721
intro 4722
= 17 1
= 1 3034
= 64 0
= 1 892
refl 2575
law 4728
subst 4727 2575 0 3028 4729
spec 49 1 3028
subst 4726 0 2575 4730 4731
refl 3026
law 4733
subst 4725 3026 0 4732 4734
= 169 1043
imp 4736 89
all 4737
imp 4738 89
imp 4739 286
all 4740
all 4741
s 938
* 4743 5
s 4744
= 633 4745
imp 4746 89
all 4747
imp 4748 89
* 1 4745
+ 4750 127
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4749 4756
imp 4757 89
imp 4758 89
imp 4742 4759
imp 4760 89
imp 4761 89
imp 247 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
s 2829
+ 4771 1
= 4772 634
imp 4773 89
all 4774
imp 4775 89
imp 4776 191
= 902 2829
imp 4778 89
all 4779
imp 4780 89
+ 903 112
= 4782 4428
= 169 3719
imp 4784 89
all 4785
imp 4786 89
imp 4787 286
all 4788
all 4789
+ 1156 1035
s 4791
* 4792 5
s 4793
= 902 4794
imp 4795 89
all 4796
imp 4797 89
* 1 4794
+ 4799 435
= 17 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4798 4805
imp 4806 89
imp 4807 89
imp 4790 4808
imp 4809 89
imp 4810 89
imp 247 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
= 633 1660
imp 4820 89
all 4821
imp 4822 89
+ 1665 127
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 89
imp 1657 4832
imp 4833 89
imp 4834 89
imp 247 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 1618
imp 4844 89
imp 4845 89
imp 4819 4846
imp 4847 89
imp 4848 89
imp 4783 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4781 4863
imp 4864 89
imp 4777 4865
imp 4866 89
imp 4867 2444
imp 4868 89
imp 4869 89
imp 4770 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
s 892
+ 4879 1
= 4880 369
imp 4881 89
all 4882
imp 4883 89
s 1686
+ 4885 1
= 4886 632
imp 4887 89
all 4888
imp 4889 89
s 2740
+ 4891 1
= 4892 844
imp 4893 89
all 4894
imp 4895 89
imp 4896 191
= 2456 2740
imp 4898 89
all 4899
imp 4900 89
+ 1043 112
= 4902 4538
+ 1111 1148
= 169 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 286
all 4909
all 4910
+ 1119 1156
s 4912
* 4913 5
s 4914
= 902 4915
imp 4916 89
all 4917
imp 4918 89
* 1 4915
+ 4920 435
= 17 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
imp 4928 89
imp 4911 4929
imp 4930 89
imp 4931 89
imp 247 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
= 169 3581
imp 4941 89
all 4942
imp 4943 89
imp 4944 286
all 4945
all 4946
s 1157
* 4948 5
s 4949
= 633 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 127
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
imp 4963 89
imp 4947 4964
imp 4965 89
imp 4966 89
imp 247 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 1618
imp 4976 89
imp 4977 89
imp 4940 4978
imp 4979 89
imp 4980 89
imp 4903 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4901 4995
imp 4996 89
imp 4897 4997
imp 4998 89
imp 4999 2541
imp 5000 89
imp 5001 89
imp 3860 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 191
imp 4890 5011
= 4772 17
imp 5013 89
all 5014
imp 5015 89
= 3699 127
imp 5017 89
all 5018
imp 5019 89
imp 5020 191
= 128 2735
imp 5022 89
all 5023
imp 5024 89
= 1467 3709
imp 3747 2108
imp 5027 89
imp 5028 89
imp 5026 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5025 5043
imp 5044 89
imp 5021 5045
imp 5046 89
imp 5047 2541
imp 5048 89
imp 5049 89
imp 2104 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 191
imp 5016 5059
all 5060
spec 3022 2575 3028
spec 5061 168 5062
spec 5012 5 5063
= 7 632
imp 5065 89
all 5066
imp 5067 89
spec 306 17 3028
subst 5068 0 2575 4730 5069
mp 4884 5064 5070
= 302 3813
imp 5072 89
all 5073
imp 5074 89
+ 51 2575
+ 112 168
= 5076 5077
imp 5075 5078
+ 3813 1
= 5080 51
imp 5081 89
all 5082
imp 5083 89
imp 5084 3024
imp 5085 89
imp 5079 5086
imp 5087 89
= 7 844
imp 5089 89
all 5090
imp 5091 89
imp 5092 1461
= 2456 5
imp 5094 89
all 5095
imp 5096 89
= 4902 127
imp 4975 1544
imp 5099 89
imp 5100 89
imp 1258 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5097 5118
imp 5119 89
imp 5093 5120
imp 5121 89
imp 5122 89
imp 4249 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 2444
imp 5129 89
imp 5130 89
imp 4770 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 3811 5072
imp 3820 191
imp 5141 89
imp 5140 5142
imp 5143 89
= 736 844
imp 5145 89
all 5146
imp 5147 89
imp 5148 191
= 2456 112
imp 5150 89
all 5151
imp 5152 89
= 4902 583
imp 1070 4978
imp 5155 89
imp 5156 89
imp 5154 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5153 5171
imp 5172 89
imp 5149 5173
imp 5174 89
imp 5175 2069
imp 5176 89
imp 5177 89
imp 3860 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5144 5186
imp 3965 5187
imp 4058 2444
imp 5189 89
imp 5190 89
imp 1948 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 4118 2444
imp 5200 89
imp 5201 89
imp 1948 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 4084 5210
imp 5199 5211
all 5212
+ 894 583
= 302 5214
imp 5215 89
all 5216
imp 5217 89
+ 794 435
= 302 5219
imp 5218 5220
+ 5214 1
= 5222 51
imp 5223 89
all 5224
imp 5225 89
imp 5226 191
imp 5227 89
imp 5221 5228
imp 5229 89
imp 5230 2939
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 2444
imp 5236 89
imp 5237 89
imp 965 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
= 302 1467
imp 5247 89
all 5248
imp 5249 89
+ 583 17
= 302 5251
imp 5250 5252
+ 1467 1
= 5254 51
imp 5255 89
all 5256
imp 5257 89
imp 5258 191
imp 5259 89
imp 5253 5260
imp 5261 89
imp 5262 2997
imp 5246 5263
all 5264
all 5265
spec 3002 112 3028
spec 5266 168 5267
spec 5213 5 5268
spec 5188 2575 5269
mp 5139 5270 3028
imp 5072 5144
= 8 3807
= 25 4070
imp 5274 89
all 5275
imp 5276 89
imp 5277 5273
= 4076 17
imp 5279 89
all 5280
imp 5281 89
imp 5282 191
imp 5283 89
imp 5278 5284
imp 5285 89
imp 5273 5286
all 5287
spec 3006 5077 3028
spec 5288 51 5289
spec 5272 2575 5290
= 3812 1
+ 17 112
+ 51 5293
= 1 3813
= 3813 1
+ 51 17
+ 112 5297
= 4382 1
= 3812 302
spec 3784 17 3785
refl 5076
law 5302
subst 5300 2575 5293 5301 5303
+ 127 302
+ 51 128
= 5305 5306
+ 435 8
+ 5 2462
= 5308 5309
all 5310
spec 34 112 3028
spec 5311 51 5312
spec 5307 17 5313
subst 5299 5076 5294 5304 5314
= 3813 128
= 369 1
+ 1 112
= 113 5318
spec 15 17 3028
spec 5319 51 5320
= 1 2173
= 2173 1
+ 17 0
s 5324
= 3792 193
add0 17
law 5327
refl 5325
law 5329
subst 5326 5324 17 5328 5330
addS 17 0
law 5332
subst 5323 5325 168 5331 5333
refl 2287
law 5335
subst 5322 2287 168 5334 5336
subst 5317 2287 5297 5321 5337
refl 5077
law 5339
subst 5316 168 5297 5338 5340
subst 5296 5298 5294 5315 5341
subst 5295 5077 5294 5342 5340
subst 5292 5294 5077 5343 5304
mp 5078 5291 5344
mp 5088 5271 5345
mp 4878 5071 5346
subst 4724 0 3026 4735 5347
mp 3027 3028 5348
intro 5349
mp 3025 4723 5350
intro 5351
dne 5352
intro 5353
intro 5354
gen 5355
gen 5356
gen 5357
gen 5358
intro 5359
imp 1402 89
all 5361
spec 888 5 3028
* 1 0
mul0 1
law 5365
imp 1765 890
imp 1820 1005
imp 5368 89
imp 5369 89
imp 1796 5370
imp 5371 89
imp 5372 89
imp 1772 5373
imp 5374 89
imp 5375 89
all 5376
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
imp 1770 5387
imp 5388 89
imp 5367 5389
imp 5390 89
imp 2540 2444
imp 5392 89
imp 5393 89
imp 965 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
= 3986 590
imp 5403 89
all 5404
imp 5405 89
imp 5406 191
= 2757 761
imp 5408 89
all 5409
imp 5410 89
= 2762 1035
= 902 3583
imp 5413 89
all 5414
imp 5415 89
+ 3588 435
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5416 5422
imp 5423 89
imp 5424 89
imp 3580 5425
imp 5426 89
imp 5427 89
imp 247 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 3391
imp 5437 89
imp 5438 89
imp 5412 5439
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
imp 5411 5453
imp 5454 89
imp 5407 5455
imp 5456 89
imp 5457 3367
imp 5458 89
imp 5459 89
imp 1820 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 2540 2443
imp 965 5469
imp 5468 5470
all 5471
= 4152 761
imp 5473 89
all 5474
imp 5475 89
imp 5476 191
= 3567 794
imp 5478 89
all 5479
imp 5480 89
= 3572 1156
= 902 4573
imp 5483 89
all 5484
imp 5485 89
+ 4578 435
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 4571 5495
imp 5496 89
imp 5497 89
imp 247 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 3611
imp 5507 89
imp 5508 89
imp 5482 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5481 5523
imp 5524 89
imp 5477 5525
imp 5526 89
imp 5527 2069
imp 5528 89
imp 5529 89
imp 1538 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 2067 2130
imp 1094 5539
imp 5538 5540
all 5541
all 5542
+ 1511 1
= 5544 583
imp 5545 89
all 5546
imp 5547 89
imp 5548 191
= 1104 894
imp 5550 89
all 5551
imp 5552 89
= 1109 1119
v n18
= 169 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 286
all 5560
all 5561
* 3993 5
s 5563
= 902 5564
imp 5565 89
all 5566
imp 5567 89
* 1 5564
+ 5569 435
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5568 5575
imp 5576 89
imp 5577 89
imp 5562 5578
imp 5579 89
imp 5580 89
imp 247 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 2046
imp 5590 89
imp 5591 89
imp 5554 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5553 5606
imp 5607 89
imp 5549 5608
imp 5609 89
imp 5610 2069
imp 5611 89
imp 5612 89
imp 1094 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 3986 127
imp 5622 89
all 5623
imp 5624 89
imp 5625 191
= 128 761
imp 5627 89
all 5628
imp 5629 89
= 1467 1035
imp 5436 2108
imp 5632 89
imp 5633 89
imp 5631 5634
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
imp 5645 89
all 5646
imp 5647 89
imp 5630 5648
imp 5649 89
imp 5626 5650
imp 5651 89
imp 5652 2130
imp 2104 5653
imp 5621 5654
all 5655
all 5656
all 5657
spec 2137 112 3028
spec 5658 17 5659
spec 5543 5 5660
spec 5472 1 5661
spec 2133 0 5662
mp 5402 5663 3028
mp 1402 5664 3028
= 902 5
imp 5666 89
all 5667
imp 5668 89
imp 5669 890
= 8 435
imp 5671 89
all 5672
imp 5673 89
= 892 761
imp 1503 1008
imp 5676 89
imp 5677 89
imp 5675 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5674 5692
imp 5693 89
imp 5670 5694
imp 5695 89
imp 5669 5696
spec 1031 112 3028
spec 5697 17 5698
mp 1765 5699 3028
mp 5391 5665 5700
subst 4724 5364 0 5366 5701
mp 1461 3028 5702
intro 5703
gen 5704
mp 5362 5363 5705
intro 5706
dne 5707
intro 5708
intro 5709
gen 5710
gen 5711
gen 5712
mp 3023 5360 5713
intro 5714
imp 2631 89
all 5716
= 25 435
imp 5718 89
all 5719
imp 5720 89
imp 5721 431
= 2462 17
imp 5723 89
all 5724
imp 5725 89
imp 5726 191
imp 5727 89
imp 5722 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
spec 2569 17 3028
spec 5733 5 5734
imp 1466 1767
= 2462 127
imp 5737 89
all 5738
imp 5739 89
imp 5740 191
imp 5741 89
imp 5736 5742
imp 5743 89
= 25 18
= 13 42
= 5 17
imp 5746 5747
spec 46 1 3028
spec 45 5 5749
spec 5748 17 5750
= 135 1
= 1 2575
refl 18
law 5754
subst 5753 18 112 3028 5755
mp 2627 3028 3028
intro 5757
intro 5758
mp 2630 3028 5759
intro 5760
dne 5761
spec 1768 5 3028
mp 2621 5763 3028
intro 5764
mp 1770 5762 5765
subst 5752 112 18 5756 5766
mp 5745 5751 5767
subst 5744 1 5 5768 3028
mp 2626 3028 5769
intro 5770
gen 5771
mp 5717 5735 5772
intro 5773
dne 5774
intro 5775
gen 5776
gen 5777
gen 5778
mp 3007 5715 5779
intro 5780
imp 999 89
all 5782
spec 888 17 3028
= 633 583
imp 5785 89
all 5786
imp 5787 89
imp 5788 191
= 1104 127
imp 5790 89
all 5791
imp 5792 89
= 1109 590
imp 1796 2046
imp 5795 89
imp 5796 89
imp 5794 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5793 5811
imp 5812 89
imp 5789 5813
imp 5814 89
imp 5815 2069
imp 5816 89
imp 5817 89
imp 1094 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 2944 89
all 5827
imp 4346 2610
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
spec 2619 127 3028
spec 5836 112 5837
= 902 590
imp 5839 89
all 5840
imp 5841 89
imp 5842 191
= 2757 435
imp 5844 89
all 5845
imp 5846 89
= 2762 761
imp 1503 3391
imp 5849 89
imp 5850 89
imp 5848 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5847 5865
imp 5866 89
imp 5843 5867
imp 5868 89
imp 5869 3367
imp 5870 89
imp 5871 89
imp 1820 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
= 127 70
imp 5881 89
imp 5815 5882
imp 5883 89
imp 5884 89
imp 930 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
spec 5878 5 3028
spec 5888 1 3028
mp 965 3028 3028
= 5297 1686
imp 2833 5894
imp 2839 2656
imp 5896 89
imp 5895 5897
imp 5898 89
imp 2755 2656
imp 2787 2664
imp 5901 89
imp 5902 89
imp 1258 5903
imp 5904 89
imp 5905 89
imp 2763 5906
imp 5907 89
imp 5908 89
all 5909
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
imp 2761 5920
imp 5921 89
imp 5900 5922
imp 5923 89
imp 5924 89
imp 2751 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 2904 2938
imp 5930 5931
imp 4446 2656
imp 3608 2664
imp 5934 89
imp 5935 89
imp 1258 5936
imp 5937 89
imp 5938 89
imp 4452 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 4451 5953
imp 5954 89
imp 5933 5955
imp 5956 89
imp 5957 89
imp 4442 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 2751 2811
imp 5963 5964
all 5965
+ 894 127
= 302 5967
imp 5968 89
all 5969
imp 5970 89
= 302 1109
imp 5971 5972
+ 5967 1
= 5974 51
imp 5975 89
all 5976
imp 5977 89
imp 5978 191
imp 5979 89
imp 5973 5980
imp 5981 89
imp 5982 2689
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5972 89
all 5988
imp 5989 89
+ 761 17
= 302 5991
imp 5990 5992
+ 1109 1
= 5994 51
imp 5995 89
all 5996
imp 5997 89
imp 5998 191
imp 5999 89
imp 5993 6000
imp 6001 89
imp 6002 2609
imp 5987 6003
all 6004
all 6005
spec 2699 435 3028
spec 6006 127 6007
spec 5966 1 6008
spec 5932 17 6009
mp 2944 6010 3028
mp 5899 6011 3028
mp 2986 3028 6012
imp 4482 3367
imp 6014 89
imp 6015 89
imp 1820 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 583 59
imp 6025 89
imp 4628 6026
imp 6027 89
imp 6028 89
imp 1538 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 2817 5881
imp 930 6038
imp 6037 6039
= 302 3709
imp 6041 89
all 6042
imp 6043 89
imp 6044 4539
+ 3709 1
= 6046 51
imp 6047 89
all 6048
imp 6049 89
imp 6050 191
imp 6051 89
imp 6045 6052
imp 6053 89
= 7 894
imp 6055 89
all 6056
imp 6057 89
imp 6058 1461
+ 894 1
= 6060 5
imp 6061 89
all 6062
imp 6063 89
+ 1119 112
= 6065 127
= 633 5564
imp 6067 89
all 6068
imp 6069 89
+ 5569 127
= 17 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
imp 6078 89
imp 5562 6079
imp 6080 89
imp 6081 89
imp 247 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 1544
imp 6091 89
imp 6092 89
imp 1258 6093
imp 6094 89
imp 6095 89
imp 6066 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6064 6110
imp 6111 89
imp 6059 6112
imp 6113 89
imp 6114 89
imp 6054 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
= 590 59
imp 6121 89
imp 6120 6122
imp 6123 89
imp 6124 89
imp 2516 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 4482 3366
imp 1820 6134
imp 6133 6135
all 6136
= 302 4791
imp 6138 89
all 6139
imp 6140 89
imp 6141 6041
+ 4791 1
= 6143 51
imp 6144 89
all 6145
imp 6146 89
imp 6147 191
imp 6148 89
imp 6142 6149
imp 6150 89
= 7 1035
imp 6152 89
all 6153
imp 6154 89
imp 6155 1461
+ 1035 1
= 6157 5
imp 6158 89
all 6159
imp 6160 89
+ 1148 112
= 6162 127
v n19
= 169 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 286
all 6169
all 6170
* 4160 5
s 6172
= 633 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 127
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
imp 6186 89
imp 6171 6187
imp 6188 89
imp 6189 89
imp 247 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 1544
imp 6199 89
imp 6200 89
imp 1258 6201
imp 6202 89
imp 6203 89
imp 6163 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6161 6218
imp 6219 89
imp 6156 6220
imp 6221 89
imp 6222 89
imp 6151 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 2069
imp 6229 89
imp 6230 89
imp 1184 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 4628 2130
imp 1538 6240
imp 6239 6241
all 6242
all 6243
+ 1119 590
= 302 6245
imp 6246 89
all 6247
imp 6248 89
+ 1156 583
= 302 6250
imp 6249 6251
+ 6245 1
= 6253 51
imp 6254 89
all 6255
imp 6256 89
imp 6257 191
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6261 2812
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 2069
imp 6267 89
imp 6268 89
imp 1094 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
+ 1035 435
= 302 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 5968
+ 6278 1
= 6284 51
imp 6285 89
all 6286
imp 6287 89
imp 6288 191
imp 6289 89
imp 6283 6290
imp 6291 89
imp 6292 2878
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 2130
imp 2104 6298
imp 6277 6299
all 6300
all 6301
all 6302
spec 2890 435 3028
spec 6303 127 6304
spec 6244 112 6305
spec 6137 5 6306
spec 6040 1 6307
mp 6024 6308 3028
mp 965 6309 3028
mp 2944 6310 3028
mp 2443 6013 6311
intro 6312
mp 2988 5893 6313
intro 6314
mp 2991 5892 6315
intro 6316
mp 5890 5891 6317
intro 6318
mp 5880 3028 6319
intro 6320
gen 6321
mp 5828 5838 6322
intro 6323
dne 6324
mp 5826 3028 6325
intro 6326
gen 6327
mp 5783 5784 6328
intro 6329
dne 6330
intro 6331
intro 6332
gen 6333
gen 6334
gen 6335
gen 6336
mp 3003 5781 6337
intro 6338
= 112 69
= 127 419
= 435 1
* 127 112
= 64 6343
= 1 17
= 2456 905
imp 6346 89
all 6347
imp 6348 89
+ 910 583
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 6357 89
imp 901 6358
imp 6359 89
imp 6360 89
imp 247 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
= 736 1045
imp 6370 89
all 6371
imp 6372 89
+ 1050 112
= 17 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6373 6379
imp 6380 89
imp 6381 89
imp 1042 6382
imp 6383 89
imp 6384 89
imp 247 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 4724
imp 1070 6394
= 736 1513
imp 6396 89
all 6397
imp 6398 89
+ 1518 112
= 17 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 6407 89
imp 1510 6408
imp 6409 89
imp 6410 89
imp 247 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 104
imp 1538 6420
all 6421
spec 1441 435 3028
spec 6422 5 6423
spec 6395 112 6424
mp 1094 6425 3028
mp 6369 6426 3028
refl 5
law 6428
subst 6345 5 112 6427 6429
* 127 1
= 6431 6343
= 1 5
= 112 0
imp 2755 6434
* 59 590
= 6436 17
imp 6437 89
imp 999 6438
imp 6439 89
imp 6440 89
imp 2787 6441
imp 6442 89
imp 6443 89
imp 1258 6444
imp 6445 89
imp 6446 89
imp 2763 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 2761 6461
imp 6462 89
imp 6435 6463
imp 6464 89
imp 6465 89
imp 2751 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 4482 104
imp 5963 6472
imp 4556 2656
imp 4598 2664
imp 6475 89
imp 6476 89
imp 1258 6477
imp 6478 89
imp 6479 89
imp 4564 6480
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
imp 6491 89
all 6492
imp 6493 89
imp 4562 6494
imp 6495 89
imp 6474 6496
imp 6497 89
imp 6498 89
imp 4552 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 4628 104
imp 6504 6505
all 6506
+ 1035 127
= 302 6508
imp 6509 89
all 6510
imp 6511 89
= 302 2762
imp 6512 6513
+ 6508 1
= 6515 51
imp 6516 89
all 6517
imp 6518 89
imp 6519 191
imp 6520 89
imp 6514 6521
imp 6522 89
imp 6523 2689
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6523 2723
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 104
imp 6528 6534
all 6535
all 6536
spec 2733 583 3028
spec 6537 435 6538
spec 6507 1 6539
spec 6473 17 6540
mp 2817 6541 3028
mp 6471 6542 3028
refl 1
law 6544
subst 6433 1 17 6543 6545
refl 419
law 6547
subst 6432 17 1 6546 6548
subst 6344 112 5 6430 6549
subst 6342 59 419 6550 3028
intro 6551
mp 2068 3028 3028
intro 6553
intro 6554
mp 2818 3028 6555
intro 6556
dne 6557
mp 2068 6552 6558
intro 6559
mp 2817 3028 3028
intro 6561
intro 6562
mp 2818 3028 6563
intro 6564
dne 6565
mp 2817 6560 6566
intro 6567
mp 2819 3028 3028
intro 6569
intro 6570
mp 2821 3028 6571
intro 6572
dne 6573
mp 2819 6568 6574
intro 6575
mp 1094 3028 3028
intro 6577
intro 6578
mp 2821 3028 6579
intro 6580
dne 6581
mp 1094 6576 6582
intro 6583
mp 2822 6584 3028
mp 6341 3028 6585
intro 6586
gen 6587
mp 2824 3028 6588
intro 6589
dne 6590
mp 6340 3028 6591
intro 6592
gen 6593
mp 2827 3028 6594
intro 6595
dne 6596
intro 6597
intro 6598
intro 6599
gen 6600
gen 6601
gen 6602
gen 6603
gen 6604
mp 2891 6339 6605
intro 6606
imp 582 6434
= 2467 435
imp 2516 6441
imp 6610 89
imp 6611 89
imp 930 6612
imp 6613 89
imp 6614 89
imp 6609 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 5726 6629
imp 6630 89
imp 6608 6631
imp 6632 89
imp 582 191
imp 930 2519
imp 6635 89
imp 6636 89
imp 6609 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 5726 6651
imp 6652 89
imp 6634 6653
imp 6654 89
imp 6655 3036
imp 6633 6656
imp 3123 1461
imp 1070 2917
imp 6659 89
imp 6660 89
imp 3129 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 3128 6675
imp 6676 89
imp 6658 6677
imp 6678 89
imp 3150 104
imp 6679 6680
all 6681
spec 1874 1 3028
spec 1873 112 6683
spec 6682 17 6684
spec 6657 5 6685
mp 2688 6686 3028
imp 2847 2656
imp 2516 2664
imp 6689 89
imp 6690 89
imp 1258 6691
imp 6692 89
imp 6693 89
imp 2853 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 2852 6708
imp 6709 89
imp 6688 6710
imp 6711 89
imp 6712 89
imp 2843 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 2908 6434
imp 1184 6441
imp 6720 89
imp 6721 89
imp 1258 6722
imp 6723 89
imp 6724 89
imp 2914 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 2913 6739
imp 6740 89
imp 6719 6741
imp 6742 89
imp 6743 89
imp 2904 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 2843 6712
imp 6749 6750
all 5932
+ 794 127
= 302 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 4331
+ 6753 1
= 6759 51
imp 6760 89
all 6761
imp 6762 89
imp 6763 191
imp 6764 89
imp 6758 6765
imp 6766 89
imp 6767 2689
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 4346 2609
imp 6772 6773
all 6774
all 6775
spec 2699 127 3028
spec 6776 112 6777
spec 6752 5 6778
spec 6751 1 6779
mp 6718 6780 3028
mp 2651 6781 3028
mp 2722 6687 6782
intro 6783
mp 2688 3028 3028
intro 6785
intro 6786
mp 2690 3028 6787
intro 6788
dne 6789
mp 2688 6784 6790
intro 6791
mp 2651 3028 3028
intro 6793
intro 6794
mp 2690 3028 6795
intro 6796
dne 6797
mp 2651 6792 6798
intro 6799
mp 2691 6800 3028
mp 37 3028 6801
intro 6802
gen 6803
mp 2693 3028 6804
intro 6805
dne 6806
intro 6807
intro 6808
gen 6809
gen 6810
gen 6811
gen 6812
mp 2734 6607 6813
intro 6814
= 169 127
imp 6816 89
all 6817
imp 6818 89
imp 6819 2656
= 128 17
imp 6821 89
all 6822
imp 6823 89
= 1467 435
imp 930 2667
imp 6826 89
imp 6827 89
imp 6825 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6824 6842
imp 6843 89
imp 6820 6844
imp 6845 89
imp 2847 6434
imp 1258 6612
imp 6848 89
imp 6849 89
imp 2853 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 2852 6864
imp 6865 89
imp 6847 6866
imp 6867 89
= 3055 892
imp 2641 6869
imp 2647 1461
imp 6871 89
imp 6870 6872
imp 6873 89
= 3055 1686
imp 2833 6875
imp 2839 1461
imp 6877 89
imp 6876 6878
imp 6879 89
imp 2843 104
imp 6880 6881
= 3055 2829
imp 2894 6883
imp 2900 1461
imp 6885 89
imp 6884 6886
imp 6887 89
imp 2904 104
imp 6888 6889
all 6890
= 18 2740
imp 3708 6892
= 2743 112
imp 6894 89
all 6895
imp 6896 89
imp 6897 1461
imp 6898 89
imp 6893 6899
imp 6900 89
imp 3708 4691
imp 6897 191
imp 6903 89
imp 6902 6904
imp 6905 89
imp 6906 104
imp 6901 6907
all 6908
all 6909
spec 2636 892 3028
spec 6910 51 6911
spec 6891 1 6912
spec 6882 5 6913
mp 2651 6914 3028
mp 6874 6915 3028
subst 6868 1 5 6916 3028
intro 6917
mp 2688 6918 6790
intro 6919
mp 2651 6920 6798
intro 6921
mp 2691 6922 3028
mp 6846 3028 6923
intro 6924
gen 6925
mp 2693 3028 6926
intro 6927
dne 6928
intro 6929
intro 6930
gen 6931
gen 6932
gen 6933
gen 6934
mp 2700 6815 6935
intro 6936
imp 132 89
= 18 25
= 5318 13
= 112 5
imp 6940 6941
all 6942
spec 46 5 3028
spec 6943 1 6944
spec 44 17 6945
= 2575 1
= 1 135
imp 2852 89
imp 6949 5674
spec 206 112 3028
spec 6950 17 6951
mp 6938 6952 3028
mp 1770 5762 6953
refl 25
law 6955
subst 6948 25 112 6954 6956
mp 2622 3028 3028
intro 6958
intro 6959
mp 2625 3028 6960
intro 6961
dne 6962
mp 1770 6963 6953
subst 6947 112 25 6957 6964
mp 6939 6946 6965
mp 104 3028 6966
intro 6967
mp 2628 3028 3028
intro 6969
intro 6970
mp 2630 3028 6971
intro 6972
dne 6973
mp 132 6974 3028
subst 6433 1 0 6975 6545
mp 2623 3028 3028
intro 6977
intro 6978
mp 2625 3028 6979
intro 6980
dne 6981
mp 132 6982 3028
subst 4724 0 1 6976 6983
mp 104 3028 6984
intro 6985
mp 6938 6968 6986
intro 6987
dne 6988
intro 6989
intro 6990
gen 6991
gen 6992
gen 6993
gen 6994
mp 2637 6937 6995
intro 6996
imp 2576 89
all 6998
imp 6999 89
= 302 18
imp 7000 7001
+ 2575 1
= 7003 51
imp 7004 89
all 7005
imp 7006 89
imp 7007 191
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 89
all 7012
= 25 892
imp 7014 89
all 7015
imp 7016 89
= 8 2575
imp 7017 7018
= 2578 17
imp 7020 89
all 7021
imp 7022 89
imp 7023 191
imp 7024 89
imp 7019 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
spec 2569 8 3028
spec 7030 51 7031
imp 2728 89
all 7033
imp 7034 89
imp 811 191
= 1771 435
imp 930 1848
imp 7038 89
imp 7039 89
imp 7037 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 117 7054
imp 7055 89
imp 7036 7056
imp 7057 89
imp 7058 89
all 7059
spec 2041 1 3028
spec 2040 5 7061
imp 2883 89
all 7063
imp 7064 89
spec 7063 1 3028
= 3055 2575
imp 2574 7067
imp 2582 1461
imp 7069 89
imp 7068 7070
imp 7071 89
imp 7072 7059
imp 7073 89
spec 2726 5 3028
mp 7072 3028 3028
mp 7058 7076 3028
intro 7077
mp 7074 7075 7078
intro 7079
mp 2728 7066 7080
intro 7081
mp 7065 3028 7082
intro 7083
gen 7084
mp 7060 7062 7085
intro 7086
dne 7087
mp 7035 3028 7088
intro 7089
gen 7090
mp 7013 7032 7091
intro 7092
dne 7093
gen 7094
gen 7095
mp 2620 6997 7096
intro 7097
imp 358 350
spec 206 5 3028
spec 7099 1 7100
mp 200 7101 3028
imp 5717 89
spec 5716 1 3028
intro 3028
mp 2561 3028 7105
mp 117 3028 3028
intro 7107
dne 7108
intro 7109
mp 2562 7106 7110
intro 7111
mp 2565 7104 7112
intro 7113
mp 7103 3028 7114
intro 7115
gen 7116
mp 203 7102 7117
intro 7118
dne 7119
mp 2568 3028 7120
intro 7121
= 3093 5
imp 204 7123
imp 108 890
imp 7125 89
imp 7124 7126
imp 7127 89
spec 2566 0 3028
= 3095 1
spec 214 1 3028
spec 213 5 7131
mp 204 7132 3028
mp 108 7133 3028
subst 7130 1 5 7134 3099
intro 7135
mp 7124 3028 7136
refl 0
law 7138
intro 7139
mp 7125 7137 7140
intro 7141
mp 7128 7129 7142
intro 7143
mp 2568 3028 7144
intro 7145
mp 200 7122 7146
intro 7147
dne 7148
gen 7149
gen 7150
mp 2570 7098 7151
intro 7152
* 2170 5
= 17 7154
imp 2540 89
all 7156
= 1097 17
imp 7158 89
all 7159
imp 7160 89
imp 7161 191
= 25 590
imp 7163 89
all 7164
imp 7165 89
= 1033 894
imp 1147 1735
imp 7168 89
imp 7169 89
imp 7167 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7166 7184
imp 7185 89
imp 7162 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
spec 2041 127 3028
spec 7191 112 7192
* 2333 17
= 112 7194
+ 2303 1
= 7196 2184
imp 7197 89
all 7198
imp 7199 89
imp 7200 191
= 3204 2186
imp 7202 89
all 7203
imp 7204 89
= 3209 2196
= 902 3316
imp 7207 89
all 7208
imp 7209 89
+ 3321 435
= 17 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7210 7216
imp 7217 89
imp 7218 89
imp 3313 7219
imp 7220 89
imp 7221 89
imp 247 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 3261
imp 7231 89
imp 7232 89
imp 7206 7233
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
imp 7244 89
all 7245
imp 7246 89
imp 7205 7247
imp 7248 89
imp 7201 7249
imp 7250 89
imp 7251 89
all 7252
+ 3169 1
= 7254 17
imp 7255 89
all 7256
imp 7257 89
imp 7258 191
= 25 2344
imp 7260 89
all 7261
imp 7262 89
= 1033 2225
= 902 3501
imp 7265 89
all 7266
imp 7267 89
+ 3506 435
= 17 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7268 7274
imp 7275 89
imp 7276 89
imp 3498 7277
imp 7278 89
imp 7279 89
imp 247 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 1735
imp 7289 89
imp 7290 89
imp 7264 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7263 7305
imp 7306 89
imp 7259 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
spec 2041 2333 3028
spec 7312 2170 7313
* 2184 112
= 127 7315
* 634 17
* 7317 1
* 844 112
* 7319 5
= 7320 1
* 1 634
* 17 7322
* 5 844
* 112 7324
= 7325 1
* 5 2184
* 17 7327
* 2186 127
= 1 7329
* 2186 1
* 17 2186
* 112 7332
= 7331 7333
= 1 127
imp 1101 1461
imp 1147 2917
imp 7337 89
imp 7338 89
imp 1110 7339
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
imp 7350 89
all 7351
imp 7352 89
imp 1108 7353
imp 7354 89
imp 7336 7355
imp 7356 89
imp 5527 3367
imp 7358 89
imp 7359 89
imp 1538 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
= 5544 794
imp 7369 89
all 7370
imp 7371 89
imp 7372 191
= 4558 894
imp 7374 89
all 7375
imp 7376 89
= 4563 1119
imp 4598 1618
imp 7379 89
imp 7380 89
imp 5589 7381
imp 7382 89
imp 7383 89
imp 7378 7384
imp 7385 89
imp 7386 89
all 7387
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
imp 7377 7398
imp 7399 89
imp 7373 7400
imp 7401 89
imp 7402 6026
imp 7403 89
imp 7404 89
imp 2516 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
= 2456 1045
imp 7414 89
all 7415
imp 7416 89
+ 1050 583
= 17 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7417 7423
imp 7424 89
imp 7425 89
imp 1042 7426
imp 7427 89
imp 7428 89
imp 247 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
= 127 324
imp 5457 7438
imp 7437 7439
imp 7413 7440
+ 1476 1
= 7442 894
imp 7443 89
all 7444
imp 7445 89
imp 7446 191
= 6060 1035
imp 7448 89
all 7449
imp 7450 89
= 6065 1148
= 902 6173
imp 7453 89
all 7454
imp 7455 89
+ 6178 435
= 17 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7456 7462
imp 7463 89
imp 7464 89
imp 6171 7465
imp 7466 89
imp 7467 89
imp 247 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 6090 1618
imp 7477 89
imp 7478 89
imp 7476 7479
imp 7480 89
imp 7481 89
imp 7452 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7451 7496
imp 7497 89
imp 7447 7498
imp 7499 89
imp 7500 6122
imp 7501 89
imp 7502 89
imp 1184 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 5527 3366
imp 1538 7512
imp 7511 7513
all 7514
+ 1157 1
= 7516 1035
imp 7517 89
all 7518
imp 7519 89
imp 7520 191
= 6157 1156
imp 7522 89
all 7523
imp 7524 89
= 6162 1111
v n20
= 169 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 286
all 7532
all 7533
s 5555
* 7535 5
s 7536
= 902 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 435
= 17 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
imp 7550 89
imp 7534 7551
imp 7552 89
imp 7553 89
imp 247 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 6198 1618
imp 7563 89
imp 7564 89
imp 7562 7565
imp 7566 89
imp 7567 89
imp 7526 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7525 7582
imp 7583 89
imp 7521 7584
imp 7585 89
imp 7586 2069
imp 7587 89
imp 7588 89
imp 2787 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7402 2130
imp 2516 7598
imp 7597 7599
all 7600
all 7601
+ 1120 1
= 7603 583
imp 7604 89
all 7605
imp 7606 89
imp 7607 191
= 1104 1119
imp 7609 89
all 7610
imp 7611 89
= 1109 3490
v n21
= 169 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 286
all 7619
all 7620
s 6164
* 7622 5
s 7623
= 902 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 435
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
imp 7637 89
imp 7621 7638
imp 7639 89
imp 7640 89
imp 247 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 2046
imp 7650 89
imp 7651 89
imp 7613 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7612 7666
imp 7667 89
imp 7608 7668
imp 7669 89
imp 7670 2069
imp 7671 89
imp 7672 89
imp 1094 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
= 7442 127
imp 7682 89
all 7683
imp 7684 89
imp 7685 191
= 128 1035
imp 7687 89
all 7688
imp 7689 89
= 1467 1148
imp 7476 2108
imp 7692 89
imp 7693 89
imp 7691 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7690 7708
imp 7709 89
imp 7686 7710
imp 7711 89
imp 7712 2130
imp 2104 7713
imp 7681 7714
all 7715
all 7716
all 7717
spec 2137 583 3028
spec 7718 435 7719
spec 7602 112 7720
spec 7515 17 7721
spec 7441 5 7722
mp 7368 7723 3028
mp 930 7724 3028
mp 7357 7725 3028
refl 112
law 7727
subst 7335 112 69 7726 7728
* 2186 419
= 7730 1
* 17 583
* 5 7732
+ 3064 7733
= 1 7333
= 7333 1
* 5 583
+ 5 7737
* 17 7738
* 17 590
+ 17 7740
* 112 7741
= 7742 1
* 17 7737
+ 69 7744
* 112 7740
+ 419 7746
= 7747 1
+ 3064 7744
* 17 112
+ 7750 7746
+ 7750 1
= 7751 7752
= 7746 1
* 3064 583
* 7750 1
* 17 324
= 7756 7757
* 148 1
* 112 59
= 7759 7760
all 7761
spec 86 5 3028
spec 7762 17 7763
spec 7758 583 7764
* 69 583
* 419 590
* 1 590
= 7767 7768
* 1 112
= 324 7770
spec 66 17 3028
spec 7771 5 7772
refl 7766
law 7774
subst 7769 69 3064 7773 7775
= 1 7767
* 419 1
* 112 70
= 7778 7779
* 127 5
* 7781 1
* 127 59
= 7782 7783
all 7784
spec 86 17 3028
spec 7785 5 7786
spec 7780 583 7787
subst 7777 7766 7744 7788 7775
subst 7754 7766 7755 7776 7789
subst 7754 7755 7733 7765 7790
refl 7749
law 7792
subst 7753 7744 7733 7791 7793
+ 1 7746
= 7747 7795
refl 7745
law 7797
subst 7796 69 3064 7773 7798
subst 7748 7749 7734 7794 7799
* 112 25
+ 419 324
= 7801 7802
* 127 8
+ 7781 6431
= 7804 7805
all 7806
spec 74 17 3028
spec 7807 5 7808
spec 7803 7737 7809
subst 7743 7745 7734 7800 7810
= 7333 324
= 7332 1
+ 51 583
* 5 7814
+ 51 590
* 17 7816
= 7817 1
* 5 51
+ 7819 7737
* 17 51
+ 7821 7740
+ 1 7740
= 7822 7823
spec 53 5 3028
refl 7820
law 7826
subst 7824 7819 5 7825 7827
* 17 302
+ 7821 70
= 7829 7830
* 112 8
+ 148 324
= 7832 7833
all 7834
spec 74 5 3028
spec 7835 51 7836
spec 7831 583 7837
subst 7818 7820 7738 7828 7838
= 7332 70
+ 1 590
= 2757 7841
spec 15 583 3028
spec 7842 51 7843
refl 7327
law 7845
subst 7840 2184 7814 7844 7846
subst 7813 7815 7738 7839 7847
refl 7328
law 7849
subst 7812 7327 7738 7848 7850
subst 7736 7739 7734 7811 7851
subst 7735 7328 7734 7852 7850
* 7814 3064
* 7816 7750
= 7855 1
* 51 3064
* 583 3064
+ 7857 7858
* 51 7750
* 590 7750
+ 7860 7861
= 7862 1
+ 3064 7858
+ 7750 7861
= 7865 7752
= 7861 1
* 583 17
* 5 7868
* 590 112
* 17 7870
= 7871 70
* 590 1
= 7873 7768
spec 66 583 3028
spec 7874 17 7875
refl 7869
law 7877
subst 7872 7868 7732 7876 7878
* 7737 17
* 7740 1
* 17 7873
= 7881 7882
spec 7762 583 7763
spec 7883 17 7884
* 583 5
* 7886 17
* 590 17
* 7888 112
= 7889 7770
spec 7874 5 7875
refl 7887
law 7892
subst 7890 7886 7737 7891 7893
= 1 7889
* 7888 1
* 590 70
= 7896 7897
* 761 5
* 7899 1
* 761 59
= 7900 7901
all 7902
spec 86 583 3028
spec 7903 5 7904
spec 7898 17 7905
subst 7895 7887 7858 7906 7893
subst 7867 7887 7880 7894 7907
subst 7867 7880 7869 7885 7908
subst 7867 7869 7733 7879 7909
refl 7864
law 7911
subst 7866 7858 7733 7910 7912
+ 1 7861
= 7862 7914
spec 56 3064 3028
refl 7859
law 7917
subst 7915 7857 3064 7916 7918
subst 7863 7864 7734 7913 7919
* 7816 1
+ 55 7873
= 7921 7922
spec 3075 583 3076
spec 7923 3064 7924
subst 7856 7859 7734 7920 7925
* 7814 69
* 7816 419
= 7928 7921
refl 7927
law 7930
subst 7929 69 3064 7773 7931
* 1 419
= 7730 7933
* 2184 69
refl 7935
law 7936
subst 7934 2184 7814 7844 7937
subst 7731 7927 7854 7932 7938
subst 7731 7854 7734 7926 7939
subst 7731 7734 7328 7853 7940
subst 7334 69 112 7729 7941
refl 7315
law 7943
subst 7330 7315 7328 7942 7944
= 7325 324
= 7324 1
* 1 2333
= 7327 1
* 2184 5
* 2186 17
= 7951 1
= 1 7332
subst 7953 7327 7738 7848 7846
* 7814 5
* 7816 17
= 7956 1
+ 233 7886
+ 3063 7888
= 7959 1
+ 5 7886
+ 17 7888
= 7962 25
refl 7961
law 7964
subst 7963 7886 7737 7891 7965
+ 1 7888
= 7959 7967
refl 7958
law 7969
subst 7968 233 5 3068 7970
subst 7960 7961 7738 7966 7971
spec 7923 5 7924
subst 7957 7958 7738 7972 7973
= 7951 3041
refl 7950
law 7976
subst 7975 2184 7814 7844 7977
subst 7952 7955 7738 7974 7978
subst 7952 7738 7327 7954 7979
= 1 7951
imp 5406 2656
imp 5436 5903
imp 7983 89
imp 7984 89
imp 5412 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 5411 7999
imp 8000 89
imp 7982 8001
imp 8002 89
= 7254 2186
imp 8004 89
all 8005
imp 8006 89
imp 8007 191
= 3299 2344
imp 8009 89
all 8010
imp 8011 89
= 3304 2225
imp 7288 3344
imp 8014 89
imp 8015 89
imp 8013 8016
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
imp 8012 8030
imp 8031 89
imp 8008 8032
imp 8033 89
* 1 2184
= 7951 8035
imp 8034 8036
imp 8003 8037
imp 5476 1461
imp 5506 4455
imp 8040 89
imp 8041 89
imp 5482 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 5481 8056
imp 8057 89
imp 8039 8058
imp 8059 89
+ 2234 1
= 8061 2344
imp 8062 89
all 8063
imp 8064 89
imp 8065 191
= 3459 2233
imp 8067 89
all 8068
imp 8069 89
= 3464 2188
+ 4159 51
= 169 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 286
all 8077
all 8078
s 3306
* 8080 5
s 8081
= 902 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 435
= 17 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
imp 8095 89
imp 8079 8096
imp 8097 89
imp 8098 89
imp 247 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 3529
imp 8108 89
imp 8109 89
imp 8071 8110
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
imp 8070 8124
imp 8125 89
imp 8066 8126
imp 8127 89
* 2344 5
* 1 2186
= 8129 8130
imp 8128 8131
imp 8060 8132
all 8133
= 5544 112
imp 8135 89
all 8136
imp 8137 89
imp 8138 1461
= 113 894
imp 8140 89
all 8141
imp 8142 89
= 1771 1119
imp 5589 1823
imp 8145 89
imp 8146 89
imp 8144 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8143 8161
imp 8162 89
imp 8139 8163
imp 8164 89
+ 2197 1
= 8166 2173
imp 8167 89
all 8168
imp 8169 89
imp 8170 191
= 2179 2196
imp 8172 89
all 8173
imp 8174 89
= 2185 2383
+ 5555 51
= 169 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 286
all 8182
all 8183
s 3491
* 8185 5
s 8186
= 902 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 435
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
imp 247 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 2264
imp 8213 89
imp 8214 89
imp 8176 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8175 8229
imp 8230 89
imp 8171 8231
imp 8232 89
* 2233 5
= 8234 2288
imp 8233 8235
imp 8165 8236
all 8237
all 8238
spec 2294 583 3028
spec 8239 435 8240
spec 8134 5 8241
spec 8038 1 8242
mp 7357 8243 3028
mp 7251 8244 3028
subst 7981 7950 7948 8245 7977
subst 7949 7950 7327 7980 8246
* 1 435
+ 1 8248
= 1 7327
+ 51 435
* 1 8251
= 7815 1
+ 52 8248
+ 1 7737
= 7820 8255
spec 53 1 3028
refl 8254
law 8258
subst 8256 52 1 8257 8259
* 5 302
+ 7819 59
= 8261 8262
spec 74 1 3028
spec 73 51 8264
spec 8263 435 8265
subst 8253 8254 8249 8260 8266
= 7327 59
+ 1 583
= 1104 8269
spec 15 435 3028
spec 8270 51 8271
refl 7948
law 8273
subst 8268 2333 8251 8272 8274
subst 7949 8252 8249 8267 8275
subst 8250 7948 8249 8276 8274
= 7324 59
= 844 1
= 1 2184
= 2184 1
+ 435 0
s 8282
+ 583 0
s 8284
= 8285 193
add0 435
law 8287
refl 8283
law 8289
subst 8286 8282 435 8288 8290
addS 435 0
law 8292
subst 8281 8283 634 8291 8293
refl 2333
law 8295
subst 8280 2333 634 8294 8296
subst 8279 2333 8251 8272 8297
refl 7322
law 8299
subst 8278 634 8251 8298 8300
subst 7947 8252 8249 8267 8301
subst 7947 8249 7948 8277 8302
subst 7947 7948 7327 8247 8303
refl 7323
law 8305
subst 7946 7322 7327 8304 8306
subst 7326 7328 7315 7945 8307
* 17 435
* 1 8309
+ 3041 8310
= 1 7325
* 17 8249
* 112 7738
= 8314 1
* 17 8248
+ 70 8316
* 112 7737
+ 148 8318
= 8319 1
+ 3041 8316
* 5 112
+ 8322 8318
+ 8322 1
= 8323 8324
= 8318 1
* 3041 435
* 8322 1
* 5 324
= 8328 8329
spec 86 1 3028
spec 85 17 8331
spec 8330 435 8332
* 70 435
* 148 583
* 1 583
= 8335 8336
spec 7771 1 7772
refl 8334
law 8339
subst 8337 70 3041 8338 8340
= 1 8335
spec 7785 1 7786
spec 7761 435 8343
subst 8342 8334 8316 8344 8340
subst 8326 8334 8327 8341 8345
subst 8326 8327 8310 8333 8346
refl 8321
law 8348
subst 8325 8316 8310 8347 8349
+ 1 8318
= 8319 8351
refl 8317
law 8353
subst 8352 70 3041 8338 8354
subst 8320 8321 8311 8350 8355
spec 7807 1 7808
spec 7834 8248 8357
subst 8315 8317 8311 8356 8358
subst 7946 7322 8249 8302 8306
subst 7326 8313 8311 8359 8360
subst 8312 7323 8311 8361 8306
+ 17 8309
* 8363 1
* 112 583
+ 112 8365
* 8366 5
= 8367 1
* 8309 1
+ 70 8369
* 8365 5
+ 148 8371
= 8372 1
+ 3041 8369
+ 8322 8371
= 8375 8324
= 8371 1
* 435 1
* 17 8378
* 112 7886
= 8380 324
* 583 1
= 8382 8336
spec 66 435 3028
spec 8383 1 8384
refl 8379
law 8386
subst 8381 8378 8248 8385 8387
* 8365 1
* 112 8382
= 8389 8390
spec 7785 435 7786
spec 8391 1 8392
subst 8377 8379 8316 8388 8393
subst 8377 8316 8310 8347 8394
refl 8374
law 8396
subst 8376 8369 8310 8395 8397
+ 1 8371
= 8372 8399
refl 8370
law 8401
subst 8400 70 3041 8338 8402
subst 8373 8374 8311 8398 8403
* 8366 1
+ 324 8389
= 8405 8406
+ 127 5
* 8408 1
+ 6431 59
= 8409 8410
all 8411
spec 80 17 3028
spec 8412 8309 8413
spec 8407 1 8414
subst 8368 8370 8311 8404 8415
= 7320 64
= 7319 1
* 8251 17
* 7814 112
= 8420 1
* 435 17
+ 3063 8422
* 51 112
* 583 112
+ 8424 8425
= 8426 1
+ 17 8422
+ 112 8425
= 8429 113
spec 8383 17 8384
refl 8428
law 8432
subst 8430 8422 8309 8431 8433
+ 1 8425
= 8426 8435
spec 56 17 3028
refl 8423
law 8438
subst 8436 3063 17 8437 8439
subst 8427 8428 8363 8434 8440
* 7814 1
+ 55 8382
= 8442 8443
spec 3075 435 3076
spec 8444 17 8445
subst 8421 8423 8363 8441 8446
= 7319 7770
refl 7317
law 8449
subst 8448 634 8251 8298 8450
subst 8418 8419 8363 8447 8451
refl 7318
law 8453
subst 8417 7317 8363 8452 8454
subst 7321 8364 8311 8416 8455
subst 7321 8311 7323 8362 8456
subst 7321 7323 7315 8308 8457
* 903 435
s 8459
+ 8460 1
= 8461 3171
imp 8462 89
all 8463
imp 8464 89
+ 3176 8459
= 17 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8465 8471
imp 8472 89
imp 8473 89
imp 3168 8474
imp 8475 89
imp 8476 89
imp 247 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8128 6026
imp 8486 89
imp 8487 89
imp 3451 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
= 8166 2233
imp 8497 89
all 8498
imp 8499 89
imp 8500 191
+ 2233 1
= 8502 2196
imp 8503 89
all 8504
imp 8505 89
+ 2188 112
= 8507 2383
= 633 8082
imp 8509 89
all 8510
imp 8511 89
+ 8087 127
= 17 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8512 8518
imp 8519 89
imp 8520 89
imp 8079 8521
imp 8522 89
imp 8523 89
imp 247 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 1618
imp 8533 89
imp 8534 89
imp 8212 8535
imp 8536 89
imp 8537 89
imp 8508 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8506 8552
imp 8553 89
imp 8501 8554
imp 8555 89
imp 8556 6122
imp 8557 89
imp 8558 89
imp 2418 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
* 1043 583
s 8568
+ 8569 1
= 8570 2236
imp 8571 89
all 8572
imp 8573 89
+ 2241 8568
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
imp 8582 89
imp 2232 8583
imp 8584 89
imp 8585 89
imp 247 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
* 7319 1
= 435 8595
imp 8034 8596
imp 8594 8597
imp 8567 8598
+ 2391 1
= 8600 2196
imp 8601 89
all 8602
imp 8603 89
imp 8604 191
+ 2196 1
= 8606 2225
imp 8607 89
all 8608
imp 8609 89
+ 2383 112
= 8611 2347
+ 6164 51
= 169 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 286
all 8618
all 8619
s 8072
* 8621 5
s 8622
= 902 8623
imp 8624 89
all 8625
imp 8626 89
* 1 8623
+ 8628 435
= 17 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 8627 8634
imp 8635 89
imp 8636 89
imp 8620 8637
imp 8638 89
imp 8639 89
imp 247 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
= 633 8187
imp 8649 89
all 8650
imp 8651 89
+ 8192 127
= 17 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8652 8658
imp 8659 89
imp 8660 89
imp 8184 8661
imp 8662 89
imp 8663 89
imp 247 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 1618
imp 8673 89
imp 8674 89
imp 8648 8675
imp 8676 89
imp 8677 89
imp 8612 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8610 8692
imp 8693 89
imp 8605 8694
imp 8695 89
= 761 59
imp 8697 89
imp 8696 8698
imp 8699 89
imp 8700 89
imp 3258 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8128 6025
imp 3451 8710
imp 8709 8711
all 8712
+ 2355 1
= 8714 2225
imp 8715 89
all 8716
imp 8717 89
imp 8718 191
+ 2225 1
= 8720 2188
imp 8721 89
all 8722
imp 8723 89
+ 2347 112
= 8725 3306
+ 7527 51
= 169 8727
imp 8728 89
all 8729
imp 8730 89
imp 8731 286
all 8732
all 8733
s 8177
* 8735 5
s 8736
= 902 8737
imp 8738 89
all 8739
imp 8740 89
* 1 8737
+ 8742 435
= 17 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8741 8748
imp 8749 89
imp 8750 89
imp 8734 8751
imp 8752 89
imp 8753 89
imp 247 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
= 633 8623
imp 8763 89
all 8764
imp 8765 89
+ 8628 127
= 17 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8766 8772
imp 8773 89
imp 8774 89
imp 8620 8775
imp 8776 89
imp 8777 89
imp 247 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 1618
imp 8787 89
imp 8788 89
imp 8762 8789
imp 8790 89
imp 8791 89
imp 8726 8792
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
imp 8724 8806
imp 8807 89
imp 8719 8808
imp 8809 89
imp 8810 2069
imp 8811 89
imp 8812 89
imp 3341 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8556 2130
imp 2418 8822
imp 8821 8823
all 8824
all 8825
+ 3314 1
= 8827 583
imp 8828 89
all 8829
imp 8830 89
imp 8831 191
= 1104 2383
imp 8833 89
all 8834
imp 8835 89
= 1109 3491
+ 7614 51
= 169 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 286
all 8843
all 8844
s 8613
* 8846 5
s 8847
= 902 8848
imp 8849 89
all 8850
imp 8851 89
* 1 8848
+ 8853 435
= 17 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8852 8859
imp 8860 89
imp 8861 89
imp 8845 8862
imp 8863 89
imp 8864 89
imp 247 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 2046
imp 8874 89
imp 8875 89
imp 8837 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8836 8890
imp 8891 89
imp 8832 8892
imp 8893 89
imp 8894 2069
imp 8895 89
imp 8896 89
imp 1094 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
= 8600 127
imp 8906 89
all 8907
imp 8908 89
imp 8909 191
= 128 2225
imp 8911 89
all 8912
imp 8913 89
= 1467 2347
imp 8648 2108
imp 8916 89
imp 8917 89
imp 8915 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8914 8932
imp 8933 89
imp 8910 8934
imp 8935 89
imp 8936 2130
imp 2104 8937
imp 8905 8938
all 8939
all 8940
all 8941
spec 2137 2184 3028
spec 8942 2333 8943
spec 8826 127 8944
spec 8713 7317 8945
spec 8599 1 8946
mp 8496 8947 3028
imp 582 286
all 8949
all 8950
s 2161
= 8570 8952
imp 8953 89
all 8954
imp 8955 89
* 1 8952
+ 8957 8568
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8956 8963
imp 8964 89
imp 8965 89
imp 8951 8966
imp 8967 89
imp 8968 89
imp 247 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
subst 8280 2333 8251 8272 8296
subst 8279 8251 2333 8978 8298
* 1043 112
s 8980
+ 8981 1
= 8982 1923
imp 8983 89
all 8984
imp 8985 89
+ 1928 8980
= 17 8987
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 8986 8992
imp 8993 89
imp 8994 89
imp 1920 8995
imp 8996 89
imp 8997 89
imp 247 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 6393 9006
spec 884 435 3028
spec 9007 17 9008
mp 930 9009 3028
subst 8977 634 2333 8979 9010
mp 8485 8948 9011
mp 7251 9012 3028
subst 6342 7318 7315 8458 9013
mp 7316 3028 9014
intro 9015
gen 9016
mp 7253 7314 9017
intro 9018
dne 9019
mp 7195 3028 9020
intro 9021
gen 9022
mp 7157 7193 9023
intro 9024
dne 9025
mp 7155 3028 9026
intro 9027
gen 9028
mp 5783 5784 9029
intro 9030
dne 9031
intro 9032
intro 9033
gen 9034
gen 9035
gen 9036
gen 9037
mp 2560 7153 9038
intro 9039
* 2170 17
= 9041 1
* 632 17
= 9043 1
* 5 369
= 9045 1
+ 1 3041
* 5 2173
= 1 9048
= 9048 1
* 1 5297
* 5 3781
= 9052 1
+ 52 3041
+ 7819 8322
+ 1 8322
= 9055 9056
refl 9054
law 9058
subst 9057 52 1 8257 9059
spec 8263 17 8265
subst 9053 9054 9047 9060 9061
= 9048 59
refl 2288
law 9064
subst 9063 2287 5297 5321 9065
subst 9050 9051 9047 9062 9066
subst 9049 2288 9047 9067 9065
= 9045 59
refl 2162
law 9070
subst 9069 168 5297 5338 9071
subst 9046 9051 9047 9062 9072
subst 9046 9047 2288 9068 9073
imp 1460 2656
imp 1503 2667
imp 9076 89
imp 9077 89
imp 1468 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 1466 9092
imp 9093 89
imp 9075 9094
imp 9095 89
imp 1648 191
imp 1685 1621
imp 9098 89
imp 9099 89
imp 1650 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 638 9114
imp 9115 89
imp 9097 9116
imp 9117 89
* 1 369
= 9043 9119
imp 9118 9120
imp 9096 9121
imp 2460 1461
imp 2492 2856
imp 9124 89
imp 9125 89
imp 2468 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 2466 9140
imp 9141 89
imp 9123 9142
imp 9143 89
s 844
+ 9145 1
= 9146 634
imp 9147 89
all 9148
imp 9149 89
imp 9150 191
= 902 844
imp 9152 89
all 9153
imp 9154 89
= 4782 1043
= 902 4950
imp 9157 89
all 9158
imp 9159 89
+ 4955 435
= 17 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9160 9166
imp 9167 89
imp 9168 89
imp 4947 9169
imp 9170 89
imp 9171 89
imp 247 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 4846
imp 9181 89
imp 9182 89
imp 9156 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9155 9197
imp 9198 89
imp 9151 9199
imp 9200 89
* 1 632
= 1376 9202
imp 9201 9203
imp 9144 9204
all 9205
imp 4093 1461
= 113 590
imp 9208 89
all 9209
imp 9210 89
= 1771 894
imp 1147 1823
imp 9213 89
imp 9214 89
imp 9212 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9211 9229
imp 9230 89
imp 9207 9231
imp 9232 89
+ 4743 1
= 9234 369
imp 9235 89
all 9236
imp 9237 89
imp 9238 191
= 1912 1511
= 902 3899
imp 9241 89
all 9242
imp 9243 89
+ 3904 435
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
imp 9252 89
imp 3896 9253
imp 9254 89
imp 9255 89
imp 247 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 1951
imp 9265 89
imp 9266 89
imp 9240 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 4088 9281
imp 9282 89
imp 9239 9283
imp 9284 89
= 973 2162
imp 9285 9286
imp 9233 9287
all 9288
all 9289
spec 2168 112 3028
spec 9290 17 9291
spec 9206 5 9292
spec 9122 1 9293
mp 1844 9294 3028
= 1644 5
imp 9296 89
all 9297
imp 9298 89
imp 9299 1461
= 8 634
imp 9301 89
all 9302
imp 9303 89
= 892 903
imp 965 1544
imp 9306 89
imp 9307 89
imp 1685 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9304 9325
imp 9326 89
imp 9300 9327
imp 9328 89
= 1 369
refl 168
law 9331
subst 9330 168 5297 5338 9332
subst 5323 5297 168 9333 5321
= 7 2170
imp 9335 89
all 9336
imp 9337 89
imp 9338 1461
+ 2170 1
= 9340 5
imp 9341 89
all 9342
imp 9343 89
+ 2186 112
= 9345 127
imp 3451 1544
imp 9347 89
imp 9348 89
imp 1258 9349
imp 9350 89
imp 9351 89
imp 9346 9352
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
imp 9344 9366
imp 9367 89
imp 9339 9368
imp 9369 89
= 1 632
refl 369
law 9372
subst 9371 369 3781 3805 9373
subst 3790 3781 369 9374 3786
subst 9370 2173 369 9375 3028
subst 9329 2287 168 9334 9376
mp 2160 9295 9377
subst 9044 2162 2288 9074 9378
+ 5 8322
= 1 9043
* 3781 5
* 4383 17
= 9383 1
+ 233 148
+ 3063 146
= 9386 1
+ 5 148
+ 17 146
= 9389 25
* 1 127
= 6431 9391
spec 66 112 3028
spec 9392 5 9393
refl 9388
law 9395
subst 9390 148 8322 9394 9396
+ 1 146
= 9386 9398
refl 9385
law 9400
subst 9399 233 5 3068 9401
subst 9387 9388 9380 9397 9402
* 4383 1
+ 55 6431
= 9404 9405
spec 3075 112 3076
spec 9406 5 9407
subst 9384 9385 9380 9403 9408
= 9043 3041
refl 2161
law 9411
subst 9410 369 3781 3805 9412
subst 9044 9382 9380 9409 9413
subst 9381 2161 9380 9414 9412
= 9041 3041
refl 2286
law 9417
subst 9416 2173 3781 3786 9418
subst 9042 9382 9380 9409 9419
subst 9042 9380 2161 9415 9420
subst 9042 2161 2288 9379 9421
intro 9422
intro 9423
gen 9424
gen 9425
gen 9426
gen 9427
mp 2295 9040 9428
intro 9429
imp 1765 89
imp 5669 89
imp 9432 5674
spec 1316 112 3028
spec 9433 17 9434
mp 9431 9435 3028
= 9043 9045
= 736 905
imp 9438 89
all 9439
imp 9440 89
+ 910 112
= 17 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
imp 9449 89
imp 901 9450
imp 9451 89
imp 9452 89
imp 247 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
spec 888 127 3028
* 634 112
* 17 632
= 9465 9466
* 844 127
* 112 634
= 9468 9469
* 938 435
* 127 844
= 9471 9472
= 69 193
imp 9474 89
all 9475
= 59 0
imp 9477 89
spec 198 59 3028
= 0 59
= 0 1
imp 9481 89
imp 315 9482
spec 189 0 3028
spec 9483 59 9484
= 302 148
imp 9486 89
all 9487
imp 9488 89
imp 315 9489
imp 564 9490
spec 322 5 3028
spec 9491 1 9492
imp 6419 315
spec 1726 583 3028
spec 9494 5 9495
mp 1820 9496 3028
mp 311 9493 9497
= 736 940
imp 9499 89
all 9500
imp 9501 89
+ 945 112
= 17 9503
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9502 9508
imp 9509 89
imp 9510 89
imp 937 9511
imp 9512 89
imp 9513 89
imp 247 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 315
spec 1726 112 3028
spec 9523 1 9524
mp 999 9525 3028
mp 315 9498 9526
mp 319 9485 9527
= 1 69
refl 59
law 9530
subst 9529 59 0 3028 9531
mp 9480 9528 9532
intro 9533
mp 9478 9479 9534
* 903 583
* 435 938
= 9536 9537
* 9536 193
* 9537 193
= 9539 9540
* 1043 590
* 9542 193
* 583 903
* 9544 193
= 9543 9545
= 9542 9544
imp 9546 9547
* 1511 761
* 9549 193
= 9550 221
= 9549 5
imp 9551 9552
all 9553
spec 229 9536 3028
spec 9554 9537 9555
spec 9548 1 9556
* 9542 1
* 9544 1
= 9558 9559
* 9542 419
= 9561 1
* 903 7766
* 9537 69
* 1043 7767
= 9565 1
* 903 112
* 1043 127
= 9568 1
* 938 17
* 9570 5
* 9571 435
* 9567 17
* 9573 583
= 9574 1
* 5 8309
* 435 590
* 17 9577
* 5 9578
+ 9576 9579
* 9544 419
= 1 9581
= 9581 1
+ 435 9577
* 9584 3064
* 583 761
+ 583 9586
* 9587 7750
= 9588 1
* 435 3064
* 9577 3064
+ 9590 9591
* 583 7750
* 9586 7750
+ 9593 9594
= 9595 1
+ 9576 9591
* 17 8365
+ 9598 9594
+ 9598 1
= 9599 9600
= 9594 1
* 5 7740
* 435 9603
* 112 761
* 17 9605
* 583 9606
= 9607 1
* 435 7740
* 5 9609
* 583 9605
* 17 9611
= 9612 70
= 9611 1
* 8309 590
spec 8391 590 8392
* 8422 590
* 8425 761
* 1 761
= 9618 9619
refl 9617
law 9621
subst 9620 8422 8309 8431 9622
= 1 9618
* 8425 1
* 583 324
= 9625 9626
* 590 5
* 9628 1
* 590 59
= 9629 9630
all 9631
spec 86 435 3028
spec 9632 17 9633
spec 9627 590 9634
subst 9624 9617 9609 9635 9622
subst 9614 9617 9615 9623 9636
subst 9614 9615 9578 9616 9637
refl 9610
law 9639
subst 9613 9609 9578 9638 9640
* 5 435
* 9642 7740
* 7732 1
* 17 8382
= 9644 9645
spec 7762 435 7763
spec 9646 7740 9647
* 435 5
* 9649 7740
* 7868 9605
* 1 9605
= 9651 9652
spec 8383 5 8384
refl 9650
law 9655
subst 9653 9649 9642 9654 9656
= 1 9651
* 7868 1
* 583 70
= 9659 9660
spec 9632 5 9633
spec 9661 7740 9662
subst 9658 9650 9604 9663 9656
subst 9608 9650 9643 9657 9664
subst 9608 9643 9610 9648 9665
subst 9608 9610 9579 9641 9666
* 590 3064
* 435 9668
* 761 7750
* 583 9670
= 9671 8382
= 9670 1
* 5 7888
* 761 112
* 17 9675
= 9676 70
* 761 1
= 9678 9619
spec 66 590 3028
spec 9679 17 9680
refl 9674
law 9682
subst 9677 7888 7740 9681 9683
* 5 590
* 9685 17
* 17 761
* 9687 1
* 17 9678
= 9688 9689
spec 7762 590 7763
spec 9690 17 9691
* 9628 17
* 761 17
* 9694 112
= 9695 7770
spec 9679 5 9680
refl 9693
law 9698
subst 9696 9628 9685 9697 9699
= 1 9695
* 9694 1
* 761 70
= 9702 9703
* 794 5
* 9705 1
* 794 59
= 9706 9707
all 9708
spec 86 590 3028
spec 9709 5 9710
spec 9704 17 9711
subst 9701 9693 9668 9712 9699
subst 9673 9693 9686 9700 9713
subst 9673 9686 9674 9692 9714
subst 9673 9674 9603 9684 9715
refl 9669
law 9717
subst 9672 9668 9603 9716 9718
* 9586 1
* 583 9678
= 9720 9721
spec 9632 590 9633
spec 9722 3064 9723
subst 9602 9669 9604 9719 9724
subst 9602 9604 9579 9667 9725
refl 9597
law 9727
subst 9601 9591 9579 9726 9728
+ 1 9594
= 9595 9730
= 9593 1
* 5 8422
* 17 8425
= 9734 70
refl 9733
law 9736
subst 9735 8422 8309 8431 9737
* 9642 17
spec 9646 17 9647
* 9649 17
* 7868 112
= 9742 7770
refl 9741
law 9744
subst 9743 9649 9642 9654 9745
= 1 9742
spec 9661 17 9662
subst 9747 9741 9590 9748 9745
subst 9732 9741 9739 9746 9749
subst 9732 9739 9733 9740 9750
subst 9732 9733 9576 9738 9751
refl 9592
law 9753
subst 9731 9590 9576 9752 9754
subst 9596 9597 9580 9729 9755
* 9587 1
+ 8382 9720
= 9757 9758
+ 590 5
* 9760 1
+ 7873 59
= 9761 9762
all 9763
spec 80 435 3028
spec 9764 9577 9765
spec 9759 3064 9766
subst 9589 9592 9580 9756 9767
* 9584 69
* 9587 419
= 9770 9757
refl 9769
law 9772
subst 9771 69 3064 7773 9773
= 9581 7933
= 9544 1
* 435 7816
+ 51 761
* 583 9778
= 9779 1
* 435 51
+ 9781 9577
* 583 51
+ 9783 9586
+ 1 9586
= 9784 9785
spec 53 435 3028
refl 9782
law 9788
subst 9786 9781 435 9787 9789
* 583 302
+ 9783 8382
= 9791 9792
* 590 8
+ 9628 7873
= 9794 9795
all 9796
spec 74 435 3028
spec 9797 51 9798
spec 9793 590 9799
subst 9780 9782 9584 9790 9800
= 9544 8382
= 903 1
+ 1 761
= 3567 9804
spec 15 590 3028
spec 9805 51 9806
= 1 2344
= 2344 1
+ 590 0
s 9810
+ 761 0
s 9812
= 9813 193
add0 590
law 9815
refl 9811
law 9817
subst 9814 9810 590 9816 9818
addS 590 0
law 9820
subst 9809 9811 938 9819 9821
refl 2186
law 9823
subst 9808 2186 938 9822 9824
subst 9803 2186 7816 9807 9825
refl 9537
law 9827
subst 9802 938 7816 9826 9828
subst 9776 9777 9584 9801 9829
refl 9564
law 9831
subst 9775 9537 9584 9830 9832
subst 9583 9769 9585 9774 9833
subst 9583 9585 9580 9768 9834
subst 9582 9564 9580 9835 9832
+ 3064 9603
* 9837 435
+ 7750 9606
* 9839 583
= 9840 1
* 3064 435
* 9603 435
+ 9842 9843
* 7750 583
* 9606 583
+ 9845 9846
= 9847 1
+ 9576 9843
+ 9598 9846
= 9850 9600
= 9846 1
* 7740 435
* 5 9853
* 9605 583
* 17 9855
= 9856 70
= 9855 1
* 590 435
* 17 9859
* 761 583
* 112 9861
= 9862 324
spec 9679 435 9680
refl 9860
law 9865
subst 9863 9859 9577 9864 9866
* 9605 1
* 112 9678
= 9868 9869
spec 7785 590 7786
spec 9870 435 9871
subst 9858 9860 9578 9867 9872
refl 9854
law 9874
subst 9857 9853 9578 9873 9875
* 9606 1
* 17 9868
= 9877 9878
spec 7762 7740 7763
spec 9879 435 9880
subst 9852 9854 9579 9876 9881
refl 9849
law 9883
subst 9851 9843 9579 9882 9884
+ 1 9846
= 9847 9886
spec 7758 435 7764
refl 9844
law 9889
subst 9887 9842 9576 9888 9890
subst 9848 9849 9580 9885 9891
* 9839 1
+ 7756 9877
= 9893 9894
* 112 127
+ 9896 5
* 9897 1
* 9896 1
+ 9899 59
= 9898 9900
all 9901
spec 80 3064 3028
spec 9902 9603 9903
spec 9895 435 9904
subst 9841 9844 9580 9892 9905
= 9574 8336
= 9573 1
* 7741 5
+ 112 9605
* 9910 17
= 9911 1
* 7740 5
+ 69 9913
* 9605 17
+ 419 9915
= 9916 1
+ 3064 9913
+ 7750 9915
= 9919 7752
= 9915 1
* 17 9685
* 112 9687
= 9923 1
* 3064 590
spec 7758 590 7764
* 69 590
* 419 761
= 9928 9619
refl 9927
law 9930
subst 9929 69 3064 7773 9931
= 1 9928
spec 7780 590 7787
subst 9933 9927 9922 9934 9931
subst 9924 9927 9925 9932 9935
subst 9924 9925 9603 9926 9936
* 17 9628
* 112 9694
= 9939 324
refl 9938
law 9941
subst 9940 9628 9685 9697 9942
spec 9870 5 9871
subst 9921 9938 9922 9943 9944
subst 9921 9922 9603 9937 9945
refl 9918
law 9947
subst 9920 9913 9603 9946 9948
+ 1 9915
= 9916 9950
refl 9914
law 9952
subst 9951 69 3064 7773 9953
subst 9917 9918 9837 9949 9954
* 9910 1
+ 324 9868
= 9956 9957
spec 8412 7740 8413
spec 9958 5 9959
subst 9912 9914 9837 9955 9960
= 9573 3041
= 9567 1
* 9778 112
= 9964 1
+ 8424 9675
= 9966 1
+ 112 9675
= 9968 113
refl 7962
law 9970
subst 9969 7888 7740 9681 9971
+ 1 9675
= 9966 9973
refl 7959
law 9975
subst 9974 3063 17 8437 9976
subst 9967 7962 7741 9972 9977
* 9778 1
+ 55 9678
= 9979 9980
spec 3075 590 3076
spec 9981 17 9982
subst 9965 7959 7741 9978 9983
= 9567 7770
refl 9570
law 9986
subst 9985 938 7816 9826 9987
subst 9963 7956 7741 9984 9988
refl 9571
law 9990
subst 9962 9570 7741 9989 9991
subst 9908 9909 9837 9961 9992
refl 9572
law 9994
subst 9907 9571 9837 9993 9995
subst 9575 9838 9580 9906 9996
subst 9575 9580 9564 9836 9997
= 1 9574
* 1511 435
s 10000
+ 10001 1
= 10002 1589
imp 10003 89
all 10004
imp 10005 89
+ 1594 10000
= 17 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10006 10012
imp 10013 89
imp 10014 89
imp 1586 10015
imp 10016 89
imp 10017 89
imp 247 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
* 1476 583
s 10027
+ 10028 1
= 10029 1660
imp 10030 89
all 10031
imp 10032 89
+ 1665 10027
= 17 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10033 10039
imp 10040 89
imp 10041 89
imp 1657 10042
imp 10043 89
imp 10044 89
imp 247 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
+ 938 127
= 10054 903
+ 1921 1
= 10056 903
imp 10057 89
all 10058
imp 10059 89
= 435 0
imp 10060 10061
= 3986 1043
imp 10063 89
all 10064
imp 10065 89
= 3991 1157
= 902 4170
imp 10068 89
all 10069
imp 10070 89
+ 4175 435
= 17 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
imp 10079 89
imp 4167 10080
imp 10081 89
imp 10082 89
imp 247 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
* 59 794
= 10092 17
imp 10093 89
imp 999 10094
imp 10095 89
imp 10096 89
imp 4028 10097
imp 10098 89
imp 10099 89
imp 10091 10100
imp 10101 89
imp 10102 89
imp 10067 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10066 10117
imp 10118 89
imp 10062 10119
imp 10120 89
+ 1587 1
= 10122 1043
imp 10123 89
all 10124
imp 10125 89
= 583 0
imp 10126 10127
= 4152 1511
imp 10129 89
all 10130
imp 10131 89
= 4157 1120
= 169 7535
imp 10134 89
all 10135
imp 10136 89
imp 10137 286
all 10138
all 10139
s 3993
* 10141 5
s 10142
= 902 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 435
= 17 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
imp 10156 89
imp 10140 10157
imp 10158 89
imp 10159 89
imp 247 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
* 59 894
= 10169 17
imp 10170 89
imp 999 10171
imp 10172 89
imp 10173 89
imp 4195 10174
imp 10175 89
imp 10176 89
imp 10168 10177
imp 10178 89
imp 10179 89
imp 10133 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10132 10194
imp 10195 89
imp 10128 10196
imp 10197 89
+ 903 435
= 10199 1043
* 1157 590
s 10201
+ 10202 1
= 10203 4950
imp 10204 89
all 10205
imp 10206 89
+ 4955 10201
= 17 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10207 10213
imp 10214 89
imp 10215 89
imp 4947 10216
imp 10217 89
imp 10218 89
imp 247 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
* 9567 1
* 10228 583
= 10229 9568
imp 9461 10230
imp 10053 10231
imp 10227 10232
imp 10200 10233
imp 10198 10234
+ 1658 1
= 10236 1511
imp 10237 89
all 10238
imp 10239 89
= 590 0
imp 10240 10241
= 5544 1476
imp 10243 89
all 10244
imp 10245 89
+ 1120 112
= 10247 3581
= 169 7622
imp 10249 89
all 10250
imp 10251 89
imp 10252 286
all 10253
all 10254
s 4160
* 10256 5
s 10257
= 902 10258
imp 10259 89
all 10260
imp 10261 89
* 1 10258
+ 10263 435
= 17 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10262 10269
imp 10270 89
imp 10271 89
imp 10255 10272
imp 10273 89
imp 10274 89
imp 247 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
= 633 10143
imp 10284 89
all 10285
imp 10286 89
+ 10148 127
= 17 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10287 10293
imp 10294 89
imp 10295 89
imp 10140 10296
imp 10297 89
imp 10298 89
imp 247 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
* 59 1035
= 10308 17
imp 10309 89
imp 999 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 89
imp 10283 10316
imp 10317 89
imp 10318 89
imp 10248 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10246 10333
imp 10334 89
imp 10242 10335
imp 10336 89
+ 1043 583
= 10338 1511
* 1120 761
s 10340
+ 10341 1
= 10342 3899
imp 10343 89
all 10344
imp 10345 89
+ 3904 10340
= 17 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10346 10352
imp 10353 89
imp 10354 89
imp 3896 10355
imp 10356 89
imp 10357 89
imp 247 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
= 6436 10000
imp 6393 10367
imp 4975 10368
imp 10366 10369
imp 10339 10370
imp 10337 10371
all 10372
+ 4948 1
= 10374 1476
imp 10375 89
all 10376
imp 10377 89
= 761 0
imp 10378 10379
= 7442 1157
imp 10381 89
all 10382
imp 10383 89
+ 3581 112
= 10385 3889
s 7527
= 169 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 286
all 10392
all 10393
s 7535
* 10395 5
s 10396
= 902 10397
imp 10398 89
all 10399
imp 10400 89
* 1 10397
+ 10402 435
= 17 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10401 10408
imp 10409 89
imp 10410 89
imp 10394 10411
imp 10412 89
imp 10413 89
imp 247 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
= 633 10258
imp 10423 89
all 10424
imp 10425 89
+ 10263 127
= 17 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10426 10432
imp 10433 89
imp 10434 89
imp 10255 10435
imp 10436 89
imp 10437 89
imp 247 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
* 59 1156
= 10447 17
imp 10448 89
imp 999 10449
imp 10450 89
imp 10451 89
imp 10446 10452
imp 10453 89
imp 10454 89
imp 10422 10455
imp 10456 89
imp 10457 89
imp 10386 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10384 10472
imp 10473 89
imp 10380 10474
imp 10475 89
+ 1511 590
= 10477 1476
= 902 4003
imp 10479 89
all 10480
imp 10481 89
+ 4008 435
= 17 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10482 10488
imp 10489 89
imp 10490 89
imp 4000 10491
imp 10492 89
imp 10493 89
imp 247 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 6419 1186
imp 3924 10503
imp 10502 10504
imp 10478 10505
imp 10476 10506
all 10507
all 10508
+ 3897 1
= 10510 1157
imp 10511 89
all 10512
imp 10513 89
= 794 0
imp 10514 10515
= 7516 1120
imp 10517 89
all 10518
imp 10519 89
+ 3889 112
= 10521 3993
s 7614
= 169 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 286
all 10528
all 10529
s 7622
* 10531 5
s 10532
= 902 10533
imp 10534 89
all 10535
imp 10536 89
* 1 10533
+ 10538 435
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10537 10544
imp 10545 89
imp 10546 89
imp 10530 10547
imp 10548 89
imp 10549 89
imp 247 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
= 633 10397
imp 10559 89
all 10560
imp 10561 89
+ 10402 127
= 17 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10562 10568
imp 10569 89
imp 10570 89
imp 10394 10571
imp 10572 89
imp 10573 89
imp 247 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
* 59 1119
= 10583 17
imp 10584 89
imp 999 10585
imp 10586 89
imp 10587 89
imp 10582 10588
imp 10589 89
imp 10590 89
imp 10558 10591
imp 10592 89
imp 10593 89
imp 10522 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10520 10608
imp 10609 89
imp 10516 10610
imp 10611 89
imp 999 10093
imp 4028 10613
imp 10091 10614
imp 10067 10615
imp 10612 10616
all 10617
all 10618
all 10619
+ 4001 1
= 10621 1120
imp 10622 89
all 10623
imp 10624 89
imp 10625 1102
= 7603 3581
imp 10627 89
all 10628
imp 10629 89
+ 3993 112
= 10631 4160
v n22
s 10633
= 169 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 286
all 10639
all 10640
s 10387
* 10642 5
s 10643
= 902 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 435
= 17 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
imp 10657 89
imp 10641 10658
imp 10659 89
imp 10660 89
imp 247 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
= 633 10533
imp 10670 89
all 10671
imp 10672 89
+ 10538 127
= 17 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10673 10679
imp 10680 89
imp 10681 89
imp 10530 10682
imp 10683 89
imp 10684 89
imp 247 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 1190
imp 10694 89
imp 10695 89
imp 10669 10696
imp 10697 89
imp 10698 89
imp 10632 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10630 10713
imp 10714 89
imp 10626 10715
imp 10716 89
imp 4195 1443
imp 10168 10718
imp 10133 10719
imp 10717 10720
all 10721
all 10722
all 10723
all 10724
+ 4168 1
= 10726 583
imp 10727 89
all 10728
imp 10729 89
imp 10730 1102
= 1104 3889
imp 10732 89
all 10733
imp 10734 89
= 1109 7535
v n23
s 10737
= 169 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 286
all 10743
all 10744
s 10523
* 10746 5
s 10747
= 902 10748
imp 10749 89
all 10750
imp 10751 89
* 1 10748
+ 10753 435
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
imp 247 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 1193
imp 10774 89
imp 10775 89
imp 10736 10776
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
imp 10735 10790
imp 10791 89
imp 10731 10792
imp 10793 89
= 1033 3581
imp 10283 1444
imp 10795 10796
imp 10794 10797
all 10798
all 10799
all 10800
all 10801
all 10802
spec 1453 903 3028
spec 10803 938 10804
spec 10725 435 10805
spec 10620 127 10806
spec 10509 9567 10807
spec 10373 9570 10808
spec 10235 5 10809
mp 10121 10810 3028
= 10199 1
+ 590 127
s 10813
+ 761 435
s 10815
= 10816 193
refl 10814
law 10818
subst 10817 10813 761 3028 10819
+ 127 590
+ 51 10821
= 1 10816
= 10816 1
+ 10821 51
+ 435 761
+ 10826 51
= 10827 1
+ 127 7816
spec 4396 590 4402
+ 127 2186
+ 435 2344
= 10832 2462
refl 10831
law 10834
subst 10833 2186 7816 9807 10835
+ 10826 1
+ 435 3567
= 10837 10838
+ 583 5
+ 10840 1
= 10841 4397
all 10842
spec 23 127 3028
spec 10843 590 10844
spec 10839 51 10845
subst 10828 10831 10829 10836 10846
subst 10828 10829 10822 10830 10847
s 10821
= 1 10827
+ 10821 0
s 10851
+ 10826 0
s 10853
= 10854 193
add0 10821
law 10856
refl 10852
law 10858
subst 10855 10851 10821 10857 10859
addS 10821 0
law 10861
subst 10828 10852 10849 10860 10862
refl 10825
law 10864
subst 10850 10825 10849 10863 10865
spec 9805 127 9806
subst 10817 10813 10821 10867 10819
subst 10824 10849 10825 10866 10868
subst 10824 10825 10822 10848 10869
subst 10823 10814 10822 10870 10819
+ 7816 127
+ 9778 435
= 10873 1
+ 51 10813
+ 51 10815
= 10876 302
refl 10875
law 10878
subst 10877 10813 10821 10867 10879
+ 9778 1
+ 51 3567
= 10881 10882
+ 3055 1
+ 51 8
= 10884 10885
all 10886
spec 23 51 3028
spec 10887 590 10888
spec 10883 127 10889
subst 10874 10875 10822 10880 10890
= 10199 4387
refl 10054
law 10893
subst 10892 938 7816 9826 10894
subst 10812 10872 10822 10891 10895
subst 10812 10822 10814 10871 10896
subst 10812 10814 903 10820 10897
mp 10055 10811 10898
= 2456 1478
imp 10900 89
all 10901
imp 10902 89
+ 1483 583
= 17 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10903 10909
imp 10910 89
imp 10911 89
imp 1475 10912
imp 10913 89
imp 10914 89
imp 247 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
= 736 1159
imp 10924 89
all 10925
imp 10926 89
+ 1164 112
= 17 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10927 10933
imp 10934 89
imp 10935 89
imp 1155 10936
imp 10937 89
imp 10938 89
imp 247 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
* 1157 112
s 10948
+ 10949 1
= 10950 4950
imp 10951 89
all 10952
imp 10953 89
+ 4955 10948
= 17 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
imp 10962 89
imp 4947 10963
imp 10964 89
imp 10965 89
imp 247 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10947 10974
spec 884 761 3028
spec 10975 112 10976
mp 10923 10977 3028
mp 10053 10899 10978
= 736 1478
imp 10980 89
all 10981
imp 10982 89
+ 1483 112
= 17 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10983 10989
imp 10990 89
imp 10991 89
imp 1475 10992
imp 10993 89
imp 10994 89
imp 247 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
* 1476 112
s 11004
+ 11005 1
= 11006 1660
imp 11007 89
all 11008
imp 11009 89
+ 1665 11004
= 17 11011
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
imp 11010 11016
imp 11017 89
imp 11018 89
imp 1657 11019
imp 11020 89
imp 11021 89
imp 247 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11003 11030
spec 884 590 3028
spec 11031 17 11032
mp 1796 11033 3028
mp 10026 10979 11034
mp 965 11035 3028
subst 9999 9572 9567 11036 9995
subst 9569 9572 9564 9998 11037
* 1043 1
= 9565 11039
= 10813 761
imp 5476 10127
imp 3608 10174
imp 11043 89
imp 11044 89
imp 5506 11045
imp 11046 89
imp 11047 89
imp 5482 11048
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
imp 5481 11062
imp 11063 89
imp 11042 11064
imp 11065 89
imp 7372 10241
imp 4598 10313
imp 11068 89
imp 11069 89
imp 5589 11070
imp 11071 89
imp 11072 89
imp 7378 11073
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
imp 11084 89
all 11085
imp 11086 89
imp 7377 11087
imp 11088 89
imp 11067 11089
imp 11090 89
= 10815 794
= 1097 1159
imp 11093 89
all 11094
imp 11095 89
+ 1164 590
= 17 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
imp 11104 89
imp 1155 11105
imp 11106 89
imp 11107 89
imp 247 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
* 324 590
= 11117 127
imp 9461 11118
imp 10923 11119
imp 11116 11120
imp 11092 11121
imp 11091 11122
imp 7446 10379
imp 6090 10452
imp 11125 89
imp 11126 89
imp 7476 11127
imp 11128 89
imp 11129 89
imp 7452 11130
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
imp 11141 89
all 11142
imp 11143 89
imp 7451 11144
imp 11145 89
imp 11124 11146
imp 11147 89
+ 794 583
= 11149 894
= 3986 1122
imp 11151 89
all 11152
imp 11153 89
+ 1127 761
= 17 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11154 11160
imp 11161 89
imp 11162 89
imp 1118 11163
imp 11164 89
imp 11165 89
imp 247 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
= 1185 435
imp 6393 11175
imp 1184 11176
imp 11174 11177
imp 11150 11178
imp 11148 11179
all 11180
imp 7520 10515
imp 6198 10588
imp 11183 89
imp 11184 89
imp 7562 11185
imp 11186 89
imp 11187 89
imp 7526 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 7525 11202
imp 11203 89
imp 11182 11204
imp 11205 89
+ 894 590
= 11207 1035
imp 6419 10093
imp 2787 11209
imp 5436 11210
imp 11208 11211
imp 11206 11212
all 11213
all 11214
= 7603 1156
imp 11216 89
all 11217
imp 11218 89
= 894 0
imp 11219 11220
+ 1156 1
= 11222 1119
imp 11223 89
all 11224
imp 11225 89
+ 1111 112
= 11227 3490
= 633 7537
imp 11229 89
all 11230
imp 11231 89
+ 7542 127
= 17 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11232 11238
imp 11239 89
imp 11240 89
imp 7534 11241
imp 11242 89
imp 11243 89
imp 247 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
* 59 1148
= 11253 17
imp 11254 89
imp 999 11255
imp 11256 89
imp 11257 89
imp 11252 11258
imp 11259 89
imp 11260 89
imp 7649 11261
imp 11262 89
imp 11263 89
imp 11228 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11226 11278
imp 11279 89
imp 11221 11280
imp 11281 89
imp 999 10170
imp 3608 11283
imp 5506 11284
imp 5482 11285
imp 11282 11286
all 11287
all 11288
all 11289
+ 3581 1
= 11291 1119
imp 11292 89
all 11293
imp 11294 89
imp 11295 1102
+ 1119 1
= 11297 1148
imp 11298 89
all 11299
imp 11300 89
+ 3490 112
= 11302 4159
= 169 10633
imp 11304 89
all 11305
imp 11306 89
imp 11307 286
all 11308
all 11309
* 10387 5
s 11311
= 902 11312
imp 11313 89
all 11314
imp 11315 89
* 1 11312
+ 11317 435
= 17 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
imp 11325 89
imp 11310 11326
imp 11327 89
imp 11328 89
imp 247 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
= 633 7624
imp 11338 89
all 11339
imp 11340 89
+ 7629 127
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
imp 7621 11350
imp 11351 89
imp 11352 89
imp 247 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 1190
imp 11362 89
imp 11363 89
imp 11337 11364
imp 11365 89
imp 11366 89
imp 11303 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11301 11381
imp 11382 89
imp 11296 11383
imp 11384 89
imp 4598 1443
imp 5589 11386
imp 7378 11387
imp 11385 11388
all 11389
all 11390
all 11391
all 11392
+ 3889 1
= 11394 583
imp 11395 89
all 11396
imp 11397 89
imp 11398 1102
= 1104 1111
imp 11400 89
all 11401
imp 11402 89
= 1109 5555
= 169 10737
imp 11405 89
all 11406
imp 11407 89
imp 11408 286
all 11409
all 11410
* 10523 5
s 11412
= 902 11413
imp 11414 89
all 11415
imp 11416 89
* 1 11413
+ 11418 435
= 17 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11417 11424
imp 11425 89
imp 11426 89
imp 11411 11427
imp 11428 89
imp 11429 89
imp 247 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 1193
imp 11439 89
imp 11440 89
imp 11404 11441
imp 11442 89
imp 11443 89
all 11444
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
imp 11403 11455
imp 11456 89
imp 11399 11457
imp 11458 89
= 1033 1148
imp 7476 1444
imp 11460 11461
imp 11459 11462
all 11463
all 11464
all 11465
all 11466
all 11467
spec 1453 761 3028
spec 11468 590 11469
spec 11393 583 11470
spec 11290 127 11471
spec 11215 112 11472
spec 11181 17 11473
spec 11123 5 11474
mp 11066 11475 3028
mp 11041 11476 3028
mp 10923 11477 3028
mp 1796 11478 3028
mp 965 11479 3028
refl 9563
law 11481
subst 11040 7766 112 11480 11482
subst 9566 9567 9564 11038 11483
* 17 9586
* 5 11485
+ 7733 11486
= 1 9565
* 9778 7733
+ 51 794
* 112 590
* 17 11491
* 11490 11492
= 11493 1
* 51 7733
* 761 7733
+ 11495 11496
* 51 11492
* 794 11492
+ 11498 11499
= 11500 1
+ 7733 11496
+ 11492 11499
+ 11492 1
= 11503 11504
= 11499 1
* 761 7732
* 5 11507
* 794 11491
* 17 11509
= 11510 70
= 11509 1
* 17 9861
* 794 590
* 112 11514
= 11515 324
* 794 1
* 1 794
= 11517 11518
spec 66 761 3028
spec 11519 583 11520
refl 11513
law 11522
subst 11516 9861 9586 11521 11523
* 9687 583
* 112 794
* 11526 1
* 112 11517
= 11527 11528
spec 7785 761 7786
spec 11529 583 11530
* 9694 583
* 794 112
* 11533 590
= 11534 7768
spec 11519 17 11520
refl 11532
law 11537
subst 11535 9694 9687 11536 11538
= 1 11534
* 11533 1
* 794 324
= 11541 11542
* 894 5
* 11544 1
* 894 59
= 11545 11546
all 11547
spec 86 761 3028
spec 11548 17 11549
spec 11543 583 11550
subst 11540 11532 11507 11551 11538
subst 11512 11532 11525 11539 11552
subst 11512 11525 11513 11531 11553
subst 11512 11513 11485 11524 11554
refl 11508
law 11556
subst 11511 11507 11485 11555 11557
* 5 761
* 11559 7732
* 17 794
* 11561 1
* 17 11517
= 11562 11563
spec 7762 761 7763
spec 11564 7732 11565
* 7899 7732
* 794 17
* 11568 11491
* 1 11491
= 11569 11570
spec 11519 5 11520
refl 11567
law 11573
subst 11571 7899 11559 11572 11574
= 1 11569
* 11568 1
* 794 70
= 11577 11578
spec 11548 5 11549
spec 11579 7732 11580
subst 11576 11567 11496 11581 11574
subst 11506 11567 11560 11575 11582
subst 11506 11560 11508 11566 11583
subst 11506 11508 11486 11558 11584
refl 11502
law 11586
subst 11505 11496 11486 11585 11587
+ 1 11499
= 11500 11589
spec 56 7733 3028
refl 11497
law 11592
subst 11590 11495 7733 11591 11593
subst 11501 11502 11487 11588 11594
* 11490 1
+ 55 11517
= 11596 11597
spec 3075 761 3076
spec 11598 7733 11599
subst 11494 11497 11487 11595 11600
* 9778 7766
* 11490 7767
= 11603 11596
= 7767 1
subst 11605 7755 7733 7765 7776
refl 11602
law 11607
subst 11604 7766 7733 11606 11608
* 1 7767
= 9565 11610
= 1043 1
+ 1 794
= 4558 11613
spec 15 761 3028
spec 11614 51 11615
= 1 2233
= 2233 1
+ 794 0
s 11619
= 11620 193
add0 761
law 11622
refl 9813
law 11624
subst 11621 9812 761 11623 11625
addS 761 0
law 11627
subst 11618 9813 903 11626 11628
refl 2344
law 11630
subst 11617 2344 903 11629 11631
subst 11612 2344 9778 11616 11632
subst 11611 903 9778 11633 11482
subst 9566 11602 11489 11609 11634
subst 9566 11489 11487 11601 11635
subst 11488 9563 11487 11636 11482
* 9587 3064
* 590 794
+ 590 11639
* 11640 7750
= 11641 1
* 9586 3064
+ 7858 11643
* 11639 7750
+ 7861 11645
= 11646 1
+ 7733 11643
+ 11492 11645
= 11649 11504
= 11645 1
* 5 9687
* 583 11652
* 17 11526
* 590 11654
= 11655 1
* 583 9687
* 5 11657
* 590 11526
* 17 11659
= 11660 70
= 11659 1
* 7732 761
* 11491 1
* 112 7873
= 11664 11665
spec 7785 583 7786
spec 11666 761 11667
* 7868 761
* 7870 794
= 11670 11518
refl 11669
law 11672
subst 11671 7868 7732 7876 11673
= 1 11670
* 7870 1
* 590 324
= 11676 11677
spec 7903 17 7904
spec 11678 761 11679
subst 11675 11669 11657 11680 11673
subst 11662 11669 11663 11674 11681
subst 11662 11663 11485 11668 11682
refl 11658
law 11684
subst 11661 11657 11485 11683 11685
* 7737 9687
spec 7883 9687 7884
* 7886 9687
* 7888 11526
* 1 11526
= 11690 11691
refl 11689
law 11693
subst 11692 7886 7737 7891 11694
= 1 11690
spec 7898 9687 7905
subst 11696 11689 11653 11697 11694
subst 11656 11689 11687 11695 11698
subst 11656 11687 11658 11688 11699
subst 11656 11658 11486 11686 11700
* 761 3064
* 583 11702
* 794 7750
* 590 11704
= 11705 7873
= 11704 1
* 5 9694
* 17 11533
= 11709 70
refl 11708
law 11711
subst 11710 9694 9687 11536 11712
* 11559 17
spec 11564 17 11565
* 7899 17
* 11568 112
= 11717 7770
refl 11716
law 11719
subst 11718 7899 11559 11572 11720
= 1 11717
spec 11579 17 11580
subst 11722 11716 11702 11723 11720
subst 11707 11716 11714 11721 11724
subst 11707 11714 11708 11715 11725
subst 11707 11708 11652 11713 11726
refl 11703
law 11728
subst 11706 11702 11652 11727 11729
* 11639 1
* 590 11517
= 11731 11732
spec 7903 761 7904
spec 11733 3064 11734
subst 11651 11703 11653 11730 11735
subst 11651 11653 11486 11701 11736
refl 11648
law 11738
subst 11650 11643 11486 11737 11739
+ 1 11645
= 11646 11741
refl 11644
law 11743
subst 11742 7858 7733 7910 11744
subst 11647 11648 11487 11740 11745
* 11640 1
+ 7873 11731
= 11747 11748
+ 761 5
* 11750 1
+ 9678 59
= 11751 11752
all 11753
spec 80 583 3028
spec 11754 9586 11755
spec 11749 3064 11756
subst 11642 11644 11487 11746 11757
* 9587 69
* 11640 419
= 11760 11747
refl 11759
law 11762
subst 11761 69 3064 7773 11763
= 9561 7933
= 9542 1
* 9778 583
* 11490 590
= 11768 1
* 51 583
+ 11770 9861
* 51 590
+ 11772 11514
= 11773 1
+ 583 9861
+ 590 11514
= 11776 2757
refl 11775
law 11778
subst 11777 9861 9586 11521 11779
+ 1 11514
= 11773 11781
spec 56 583 3028
refl 11771
law 11784
subst 11782 11770 583 11783 11785
subst 11774 11775 9587 11780 11786
spec 11598 583 11599
subst 11769 11771 9587 11787 11788
= 9542 7768
refl 9536
law 11791
subst 11790 903 9778 11633 11792
subst 11766 11767 9587 11789 11793
* 9536 69
refl 11795
law 11796
subst 11765 9536 9587 11794 11797
subst 9562 11759 11638 11764 11798
subst 9562 11638 11487 11758 11799
subst 9562 11487 9563 11637 11800
subst 9562 9563 9564 11484 11801
subst 9560 69 193 3028 11802
mp 9541 9557 11803
mp 9538 3028 11804
intro 11805
gen 11806
mp 9476 9535 11807
intro 11808
dne 11809
mp 9473 3028 11810
intro 11811
gen 11812
mp 5783 5784 11813
intro 11814
dne 11815
mp 9470 3028 11816
intro 11817
gen 11818
mp 9463 9464 11819
intro 11820
dne 11821
mp 9467 3028 11822
intro 11823
gen 11824
mp 9463 9464 11825
intro 11826
dne 11827
mp 9437 3028 11828
intro 11829
gen 11830
mp 1769 9436 11831
intro 11832
dne 11833
mp 2163 3028 11834
intro 11835
= 642 9045
imp 2129 191
imp 1460 11838
= 2456 17
imp 11840 89
all 11841
imp 11842 89
imp 11843 191
= 25 583
imp 11845 89
all 11846
imp 11847 89
= 1033 794
imp 2492 1735
imp 11850 89
imp 11851 89
imp 11849 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11848 11866
imp 11867 89
imp 11844 11868
imp 11869 89
imp 11870 191
imp 11843 11871
all 11872
spec 1760 112 3028
spec 11873 17 11874
spec 11839 5 11875
mp 1765 11876 3028
mp 1844 11877 3028
subst 6345 5 0 11878 6429
* 632 0
= 11880 9119
imp 9118 191
imp 1648 11882
= 9146 17
imp 11884 89
all 11885
imp 11886 89
imp 11887 191
= 25 844
imp 11889 89
all 11890
imp 11891 89
= 1033 1043
imp 9180 1735
imp 11894 89
imp 11895 89
imp 11893 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11892 11910
imp 11911 89
imp 11888 11912
imp 11913 89
imp 11914 191
imp 11887 11915
all 11916
spec 1760 369 3028
spec 11917 168 11918
spec 11883 1 11919
= 1644 6
imp 11921 89
all 11922
imp 11923 89
imp 5669 11924
spec 175 369 3028
spec 11925 17 11926
mp 1765 11927 3028
mp 1977 11920 11928
mp 2160 11929 3028
subst 6433 1 0 11930 6545
= 11880 1
* 0 168
* 0 369
= 1 11934
= 11934 1
* 0 5297
spec 49 5297 3028
= 11934 48
refl 11933
law 11940
subst 11939 168 5297 5338 11941
subst 11936 11937 0 11938 11942
subst 11935 11933 0 11943 11941
* 3781 0
mul0 3781
law 11946
= 11880 5364
* 369 0
refl 11949
law 11950
subst 11948 369 3781 3805 11951
subst 11932 11945 0 11947 11952
subst 11932 0 11933 11944 11953
subst 11881 0 1 11931 11954
subst 11837 0 5 11879 11955
mp 2163 3028 11956
intro 11957
mp 9431 11836 11958
intro 11959
dne 11960
intro 11961
intro 11962
gen 11963
gen 11964
gen 11965
gen 11966
mp 2169 9430 11967
intro 11968
imp 1101 2656
imp 1184 2664
imp 11971 89
imp 11972 89
imp 1147 11973
imp 11974 89
imp 11975 89
imp 1110 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 1108 11990
imp 11991 89
imp 11970 11992
imp 11993 89
imp 5406 1461
imp 5436 2790
imp 11996 89
imp 11997 89
imp 5412 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 5411 12012
imp 12013 89
imp 11995 12014
imp 12015 89
imp 5457 104
imp 12016 12017
imp 5527 104
imp 8060 12019
all 12020
imp 8138 191
imp 5589 1848
imp 12023 89
imp 12024 89
imp 8144 12025
imp 12026 89
imp 12027 89
all 12028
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
imp 8143 12039
imp 12040 89
imp 12022 12041
imp 12042 89
imp 12043 104
imp 8165 12044
all 12045
all 12046
spec 1874 583 3028
spec 12047 435 12048
spec 12021 1 12049
spec 12018 17 12050
mp 2067 12051 3028
mp 11994 12052 3028
subst 6433 1 17 12053 6545
subst 6432 17 1 12054 6548
subst 6344 112 5 6430 12055
subst 6342 59 419 12056 3028
intro 12057
mp 2070 3028 6555
intro 12059
dne 12060
mp 2068 12058 12061
intro 12062
mp 2067 3028 3028
intro 12064
intro 12065
mp 2070 3028 12066
intro 12067
dne 12068
mp 2067 12063 12069
intro 12070
mp 2071 3028 3028
intro 12072
intro 12073
mp 2073 3028 12074
intro 12075
dne 12076
mp 2071 12071 12077
intro 12078
mp 2073 3028 6579
intro 12080
dne 12081
mp 1094 12079 12082
intro 12083
mp 2074 12084 3028
mp 6341 3028 12085
intro 12086
gen 12087
mp 2076 3028 12088
intro 12089
dne 12090
mp 6340 3028 12091
intro 12092
gen 12093
mp 2079 3028 12094
intro 12095
dne 12096
intro 12097
intro 12098
intro 12099
gen 12100
gen 12101
gen 12102
gen 12103
gen 12104
mp 2138 11969 12105
intro 12106
s 369
+ 12108 1
= 12109 17
imp 12110 89
all 12111
imp 12112 89
imp 12113 191
= 25 369
imp 12115 89
all 12116
imp 12117 89
= 1033 844
= 902 1923
imp 12120 89
all 12121
imp 12122 89
+ 1928 435
= 17 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12123 12129
imp 12130 89
imp 12131 89
imp 1920 12132
imp 12133 89
imp 12134 89
imp 247 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 1735
imp 12144 89
imp 12145 89
imp 12119 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12118 12160
imp 12161 89
imp 12114 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
all 12167
imp 2041 12168
all 12169
imp 311 191
= 25 0
imp 12172 89
all 12173
imp 12174 89
= 1033 0
= 902 234
imp 12177 89
all 12178
imp 12179 89
+ 239 435
= 17 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12180 12186
imp 12187 89
imp 12188 89
imp 289 12189
imp 12190 89
imp 12191 89
imp 247 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 1735
imp 12201 89
imp 12202 89
imp 12176 12203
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
imp 12175 12217
imp 12218 89
imp 12171 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
all 12224
ind 2041
imp 315 890
imp 216 89
all 12228
imp 12229 89
imp 12200 1008
imp 12231 89
imp 12232 89
imp 3821 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12230 12247
imp 12248 89
imp 12227 12249
imp 12250 89
spec 12222 0 3028
imp 315 12251
spec 1031 0 3028
spec 12253 1 12254
imp 9482 315
imp 97 12256
spec 210 0 3028
spec 12257 1 12258
spec 97 1 3028
mp 97 12259 12260
subst 191 0 1 3028 7139
mp 191 3028 12262
intro 12263
mp 9482 12261 12264
mp 315 12255 12265
mp 12251 12252 12266
intro 12267
mp 12224 3028 12268
intro 12269
imp 315 1231
imp 12200 1880
imp 12272 89
imp 12273 89
imp 3821 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12230 12288
imp 12289 89
imp 12271 12290
imp 12291 89
spec 12222 51 3028
subst 6433 1 0 3028 6545
spec 1312 0 3028
subst 12292 0 1 12294 12295
mp 12292 12293 12296
intro 12297
mp 12224 3028 12298
intro 12299
mp 192 12270 12300
intro 12301
dne 12302
gen 12303
mp 12225 12226 12304
spec 198 1 3028
mp 192 12306 3028
= 1973 112
imp 12308 89
all 12309
imp 12310 89
imp 12311 191
= 113 632
imp 12313 89
all 12314
imp 12315 89
= 1771 938
imp 2007 1848
imp 12318 89
imp 12319 89
imp 12317 12320
imp 12321 89
imp 12322 89
all 12323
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
imp 12316 12334
imp 12335 89
imp 12312 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
= 633 17
imp 12342 89
all 12343
imp 12344 89
imp 12345 191
= 25 127
imp 12347 89
all 12348
imp 12349 89
= 1033 590
imp 1796 1735
imp 12352 89
imp 12353 89
imp 12351 12354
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
imp 12365 89
all 12366
imp 12367 89
imp 12350 12368
imp 12369 89
imp 12346 12370
imp 12371 89
imp 12372 89
all 12373
= 902 17
imp 12375 89
all 12376
imp 12377 89
imp 12378 191
= 1033 761
imp 1503 1735
imp 12381 89
imp 12382 89
imp 12380 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 5721 12397
imp 12398 89
imp 12379 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
spec 12404 1 3028
= 1644 127
imp 12406 89
all 12407
imp 12408 89
imp 12409 191
= 128 634
imp 12411 89
all 12412
imp 12413 89
= 1467 903
imp 1685 2108
imp 12416 89
imp 12417 89
imp 12415 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12414 12432
imp 12433 89
imp 12410 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
= 902 369
imp 12440 89
all 12441
imp 12442 89
imp 12443 191
= 1912 761
imp 1503 1951
imp 12446 89
imp 12447 89
imp 12445 12448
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
imp 2959 12462
imp 12463 89
imp 12444 12464
imp 12465 89
imp 12466 89
all 12467
imp 11870 89
all 12469
imp 12470 89
spec 12471 6 3028
= 9146 435
imp 12473 89
all 12474
imp 12475 89
imp 12476 191
= 2462 844
imp 12478 89
all 12479
imp 12480 89
= 2467 1043
imp 9180 2519
imp 12483 89
imp 12484 89
imp 12482 12485
imp 12486 89
imp 12487 89
all 12488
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
imp 12481 12499
imp 12500 89
imp 12477 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12409 216
imp 1538 1692
imp 12508 89
imp 12509 89
imp 1685 12510
imp 12511 89
imp 12512 89
imp 12415 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12414 12527
imp 12528 89
imp 12507 12529
imp 12530 89
spec 12504 8 3028
= 9146 5
imp 12533 89
all 12534
imp 12535 89
= 18 0
imp 12536 12537
= 8 844
imp 12539 89
all 12540
imp 12541 89
= 892 1043
* 59 2829
= 12544 17
imp 12545 89
imp 999 12546
imp 12547 89
imp 12548 89
imp 965 12549
imp 12550 89
imp 12551 89
imp 9180 12552
imp 12553 89
imp 12554 89
imp 12543 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12542 12569
imp 12570 89
imp 12538 12571
imp 12572 89
subst 7335 112 168 3028 7728
= 902 112
imp 12575 89
all 12576
imp 12577 89
imp 12578 1461
= 113 435
imp 12580 89
all 12581
imp 12582 89
= 1771 761
imp 1503 1823
imp 12585 89
imp 12586 89
imp 12584 12587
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
imp 12598 89
all 12599
imp 12600 89
imp 12583 12601
imp 12602 89
imp 12579 12603
imp 12604 89
= 2456 127
imp 12606 89
all 12607
imp 12608 89
imp 12609 2656
= 128 583
imp 12611 89
all 12612
imp 12613 89
= 1467 794
imp 2492 2667
imp 12616 89
imp 12617 89
imp 12615 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12614 12632
imp 12633 89
imp 12610 12634
imp 12635 89
= 2456 632
imp 12637 89
all 12638
imp 12639 89
imp 12640 191
= 1578 794
imp 2492 1621
imp 12643 89
imp 12644 89
imp 12642 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 5788 12659
imp 12660 89
imp 12641 12661
imp 12662 89
= 9146 632
imp 12664 89
all 12665
imp 12666 89
imp 12667 12172
= 633 844
imp 12669 89
all 12670
imp 12671 89
= 1578 1043
+ 583 127
* 59 12674
= 12675 17
imp 12676 89
imp 999 12677
imp 12678 89
imp 12679 89
imp 1614 12680
imp 12681 89
imp 12682 89
imp 9180 12683
imp 12684 89
imp 12685 89
imp 12673 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12672 12700
imp 12701 89
imp 12668 12702
imp 12703 89
imp 12663 12704
imp 12636 12705
= 1097 435
imp 12707 89
all 12708
imp 12709 89
imp 12710 1461
= 2462 590
imp 12712 89
all 12713
imp 12714 89
= 2467 894
imp 1147 2856
imp 12717 89
imp 12718 89
imp 12716 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12715 12733
imp 12734 89
imp 12711 12735
imp 12736 89
= 1097 634
imp 12738 89
all 12739
imp 12740 89
imp 12741 191
= 4782 894
imp 1147 4846
imp 12744 89
imp 12745 89
imp 12743 12746
imp 12747 89
imp 12748 89
all 12749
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
imp 5842 12760
imp 12761 89
imp 12742 12762
imp 12763 89
= 9234 634
imp 12765 89
all 12766
imp 12767 89
imp 12768 216
= 902 938
imp 12770 89
all 12771
imp 12772 89
= 4782 1511
imp 4843 1692
imp 12775 89
imp 12776 89
imp 9264 12777
imp 12778 89
imp 12779 89
imp 12774 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12773 12794
imp 12795 89
imp 12769 12796
imp 12797 89
imp 12764 12798
imp 12737 12799
all 12800
imp 4258 1461
= 113 761
imp 12803 89
all 12804
imp 12805 89
= 1771 1035
imp 5436 1823
imp 12808 89
imp 12809 89
imp 12807 12810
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
imp 12821 89
all 12822
imp 12823 89
imp 12806 12824
imp 12825 89
imp 12802 12826
imp 12827 89
= 3986 369
imp 12829 89
all 12830
imp 12831 89
imp 12832 191
= 1912 1035
imp 5436 1951
imp 12835 89
imp 12836 89
imp 12834 12837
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
imp 12848 89
all 12849
imp 12850 89
imp 4643 12851
imp 12852 89
imp 12833 12853
imp 12854 89
+ 3833 1
= 12856 369
imp 12857 89
all 12858
imp 12859 89
imp 12860 216
= 1912 1476
imp 10502 2010
imp 12863 89
imp 12864 89
imp 12862 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 4253 12879
imp 12880 89
imp 12861 12881
imp 12882 89
imp 12855 12883
imp 12828 12884
all 12885
all 12886
spec 2036 127 3028
spec 12887 17 12888
spec 12801 5 12889
spec 12706 1 12890
mp 12605 12891 3028
mp 12466 12892 3028
subst 12573 168 112 12574 12893
mp 12531 12532 12894
intro 12895
mp 12506 3028 12896
intro 12897
gen 12898
mp 12468 12472 12899
intro 12900
dne 12901
mp 12439 3028 12902
intro 12903
gen 12904
mp 12374 12405 12905
intro 12906
dne 12907
mp 12341 3028 12908
intro 12909
gen 12910
mp 196 12307 12911
intro 12912
dne 12913
mp 12167 3028 12914
intro 12915
+ 270 1
= 12917 5
imp 12918 89
all 12919
imp 12920 89
imp 12921 1231
= 8 168
imp 12923 89
all 12924
imp 12925 89
= 892 634
= 902 3835
imp 12928 89
all 12929
imp 12930 89
+ 3840 435
= 17 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12931 12937
imp 12938 89
imp 12939 89
imp 3832 12940
imp 12941 89
imp 12942 89
imp 247 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 1880
imp 12952 89
imp 12953 89
imp 12927 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12926 12968
imp 12969 89
imp 12922 12970
imp 12971 89
spec 12165 51 3028
= 12109 5
imp 12974 89
all 12975
imp 12976 89
imp 12977 1231
= 8 369
imp 12979 89
all 12980
imp 12981 89
= 892 844
imp 12143 1880
imp 12984 89
imp 12985 89
imp 12983 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 12982 13000
imp 13001 89
imp 12978 13002
imp 13003 89
spec 1312 6 3028
subst 13004 0 1 12294 13005
mp 12972 12973 13006
intro 13007
mp 12167 3028 13008
intro 13009
mp 192 12916 13010
intro 13011
dne 13012
gen 13013
intro 13014
gen 13015
mp 12170 12305 13016
mp 2042 12107 13017
intro 13018
= 112 17
imp 13020 89
= 17 112
imp 13022 89
imp 3036 89
= 633 5
imp 13025 89
all 13026
imp 13027 89
imp 13024 13028
imp 706 13029
spec 210 17 3028
spec 13030 112 13031
mp 1770 13032 9436
= 1 112
refl 17
law 13035
subst 13034 17 112 3028 13036
mp 13020 3028 13037
intro 13038
mp 13023 13033 13039
imp 1648 12537
imp 1614 12549
imp 13042 89
imp 13043 89
imp 1685 13044
imp 13045 89
imp 13046 89
imp 1650 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 638 13061
imp 13062 89
imp 13041 13063
imp 13064 89
imp 1572 1461
imp 1614 1544
imp 13067 89
imp 13068 89
imp 1503 13069
imp 13070 89
imp 13071 89
imp 1579 13072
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
imp 13083 89
all 13084
imp 13085 89
imp 1577 13086
imp 13087 89
imp 13066 13088
imp 13089 89
+ 632 5
= 13091 435
imp 2460 6434
imp 2492 6612
imp 13094 89
imp 13095 89
imp 2468 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 2466 13110
imp 13111 89
imp 13093 13112
imp 13113 89
= 2456 634
imp 13115 89
all 13116
imp 13117 89
imp 13118 191
= 902 583
imp 13120 89
all 13121
imp 13122 89
= 4782 794
imp 2492 4846
imp 13125 89
imp 13126 89
imp 13124 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13123 13141
imp 13142 89
imp 13119 13143
imp 13144 89
= 113 0
imp 9150 13146
* 59 10813
= 13148 17
imp 13149 89
imp 999 13150
imp 13151 89
imp 13152 89
imp 4843 13153
imp 13154 89
imp 13155 89
imp 9180 13156
imp 13157 89
imp 13158 89
imp 9156 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 9155 13173
imp 13174 89
imp 13147 13175
imp 13176 89
imp 13145 13177
imp 13114 13178
imp 13092 13179
+ 634 17
= 13181 583
= 1097 844
imp 13183 89
all 13184
imp 13185 89
imp 13186 191
= 2456 590
imp 13188 89
all 13189
imp 13190 89
= 4902 894
imp 1147 4978
imp 13193 89
imp 13194 89
imp 13192 13195
imp 13196 89
imp 13197 89
all 13198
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
imp 13191 13209
imp 13210 89
imp 13187 13211
imp 13212 89
= 9234 844
imp 13214 89
all 13215
imp 13216 89
imp 13217 216
= 2456 938
imp 13219 89
all 13220
imp 13221 89
= 4902 1511
imp 4975 1692
imp 13224 89
imp 13225 89
imp 9264 13226
imp 13227 89
imp 13228 89
imp 13223 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13222 13243
imp 13244 89
imp 13218 13245
imp 13246 89
imp 13213 13247
imp 7357 13248
imp 13182 13249
all 13250
+ 844 17
= 13252 590
= 3986 938
imp 13254 89
all 13255
imp 13256 89
imp 13257 191
= 1097 761
imp 13259 89
all 13260
imp 13261 89
= 3887 1035
imp 5436 4097
imp 13264 89
imp 13265 89
imp 13263 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13262 13280
imp 13281 89
imp 13258 13282
imp 13283 89
= 12856 938
imp 13285 89
all 13286
imp 13287 89
imp 13288 216
= 1097 903
imp 13290 89
all 13291
imp 13292 89
= 3887 1476
imp 3924 1692
imp 13295 89
imp 13296 89
imp 10502 13297
imp 13298 89
imp 13299 89
imp 13294 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13293 13314
imp 13315 89
imp 13289 13316
imp 13317 89
imp 13284 13318
imp 12016 13319
imp 13253 13320
all 13321
all 13322
= 1455 761
= 4152 127
imp 13325 89
all 13326
imp 13327 89
imp 13328 1461
= 128 794
imp 13330 89
all 13331
imp 13332 89
= 1467 1156
imp 5506 1547
imp 13335 89
imp 13336 89
imp 13334 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13333 13351
imp 13352 89
imp 13329 13353
imp 13354 89
= 4152 632
imp 13356 89
all 13357
imp 13358 89
imp 13359 191
= 633 794
imp 13361 89
all 13362
imp 13363 89
= 1578 1156
imp 5506 1621
imp 13366 89
imp 13367 89
imp 13365 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13364 13382
imp 13383 89
imp 13360 13384
imp 13385 89
= 10056 632
imp 13387 89
all 13388
imp 13389 89
imp 13390 216
= 633 1043
imp 13392 89
all 13393
imp 13394 89
= 1578 1157
imp 10091 1695
imp 13397 89
imp 13398 89
imp 13396 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13395 13413
imp 13414 89
imp 13391 13415
imp 13416 89
imp 13386 13417
imp 13355 13418
imp 13324 13419
all 13420
all 13421
all 13422
spec 1723 127 3028
spec 13423 112 13424
spec 13323 1 13425
spec 13251 17 13426
spec 13180 5 13427
mp 1908 13428 3028
mp 9096 13429 3028
mp 13090 13430 3028
mp 13065 3028 13431
intro 13432
gen 13433
mp 1910 13040 13434
intro 13435
dne 13436
mp 2031 3028 13437
intro 13438
= 1 18
= 13 51
= 736 112
imp 13442 89
all 13443
imp 13444 89
imp 13445 1231
= 113 112
imp 13447 89
all 13448
imp 13449 89
= 1771 583
imp 1820 1288
imp 13452 89
imp 13453 89
imp 1070 13454
imp 13455 89
imp 13456 89
imp 13451 13457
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
imp 13450 13471
imp 13472 89
imp 13446 13473
imp 13474 89
imp 13445 1461
imp 1070 1823
imp 13477 89
imp 13478 89
imp 13451 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13450 13493
imp 13494 89
imp 13476 13495
imp 13496 89
= 633 127
imp 13498 89
all 13499
imp 13500 89
imp 13501 2656
= 128 127
imp 13503 89
all 13504
imp 13505 89
= 1467 590
imp 1796 2667
imp 13508 89
imp 13509 89
imp 13507 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13506 13524
imp 13525 89
imp 13502 13526
imp 13527 89
imp 13501 191
imp 1796 2108
imp 13530 89
imp 13531 89
imp 13507 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13506 13546
imp 13547 89
imp 13529 13548
imp 13549 89
imp 13550 4724
imp 13528 13551
= 902 435
imp 13553 89
all 13554
imp 13555 89
imp 13556 1461
= 2462 435
imp 13558 89
all 13559
imp 13560 89
= 2467 761
imp 1503 2856
imp 13563 89
imp 13564 89
imp 13562 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13561 13579
imp 13580 89
imp 13557 13581
imp 13582 89
imp 13556 191
imp 1503 2519
imp 13585 89
imp 13586 89
imp 13562 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13561 13601
imp 13602 89
imp 13584 13603
imp 13604 89
imp 13605 104
imp 13583 13606
all 13607
imp 5153 1461
= 113 583
imp 13610 89
all 13611
imp 13612 89
= 1771 794
imp 2492 1823
imp 13615 89
imp 13616 89
imp 13614 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13613 13631
imp 13632 89
imp 13609 13633
imp 13634 89
imp 5153 191
imp 2492 1848
imp 13637 89
imp 13638 89
imp 13614 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13613 13653
imp 13654 89
imp 13636 13655
imp 13656 89
imp 13657 104
imp 13635 13658
all 13659
all 13660
spec 1874 17 3028
spec 13661 17 13662
spec 13608 5 13663
spec 13552 51 13664
subst 2688 112 17 3028 3028
mp 13497 13665 13666
spec 1901 17 3028
mp 13475 13667 13668
subst 6345 5 51 13669 6429
= 302 51
imp 1642 191
imp 1572 13672
spec 11873 168 11874
spec 13673 1 13674
subst 7335 112 17 3028 7728
spec 92 168 3028
subst 5068 17 112 13676 13677
mp 1906 13675 13678
mp 1972 13679 3028
subst 6433 1 0 13680 6545
add0 51
law 13682
subst 13671 0 1 13681 13683
subst 13441 51 5 13670 13684
refl 8
law 13686
subst 13440 8 51 13685 13687
imp 5068 1231
= 1578 127
imp 1614 1288
imp 13691 89
imp 13692 89
imp 1258 13693
imp 13694 89
imp 13695 89
imp 13690 13696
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
imp 13707 89
all 13708
imp 13709 89
imp 13028 13710
imp 13711 89
imp 13689 13712
imp 13713 89
= 369 193
subst 13715 17 112 13676 9332
spec 1901 168 3028
subst 13714 168 369 13716 13717
subst 9118 51 8 13688 13718
mp 2031 3028 13719
intro 13720
mp 13021 13439 13721
intro 13722
dne 13723
mp 2031 3028 13724
intro 13725
= 13 0
= 2 0
= 113 369
imp 13729 89
all 13730
imp 13731 89
imp 706 5669
imp 1460 13733
imp 108 5097
imp 11843 13735
all 13736
spec 125 369 3028
spec 13737 17 13738
spec 13734 168 13739
mp 1765 13740 3028
spec 102 17 3028
mp 13732 13741 13742
mp 1906 13675 13743
mp 1972 13744 3028
subst 6433 1 0 13745 6545
add0 0
law 13747
subst 13728 0 1 13746 13748
subst 13727 0 5 11879 13749
subst 13440 8 0 13750 13687
imp 9299 890
imp 1685 1008
imp 13753 89
imp 13754 89
imp 9305 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 9304 13769
imp 13770 89
imp 13752 13771
imp 13772 89
imp 9299 13773
spec 1031 369 3028
spec 13774 168 13775
mp 1977 13776 11928
subst 9118 0 8 13751 13777
mp 2031 3028 13778
intro 13779
mp 9431 13726 13780
intro 13781
dne 13782
intro 13783
intro 13784
gen 13785
gen 13786
gen 13787
gen 13788
mp 2037 13019 13789
intro 13790
spec 888 1 3028
= 169 17
imp 13793 89
all 13794
imp 13795 89
imp 13796 1231
= 25 17
imp 13798 89
all 13799
imp 13800 89
= 1033 435
imp 1094 1288
imp 13803 89
imp 13804 89
imp 930 13805
imp 13806 89
imp 13807 89
imp 13802 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13801 13822
imp 13823 89
imp 13797 13824
imp 13825 89
* 52 51
= 13827 1
= 3095 5
= 5324 17
= 1283 5
imp 13831 13475
imp 1341 13832
imp 1437 13833
imp 1437 13834
imp 13830 13835
= 3791 112
= 902 974
imp 13838 89
all 13839
imp 13840 89
+ 979 435
= 17 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13841 13847
imp 13848 89
imp 13849 89
imp 972 13850
imp 13851 89
imp 13852 89
imp 247 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13501 1231
imp 1538 1288
imp 13863 89
imp 13864 89
imp 1796 13865
imp 13866 89
imp 13867 89
imp 13507 13868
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
imp 13879 89
all 13880
imp 13881 89
imp 13506 13882
imp 13883 89
imp 13862 13884
imp 13885 89
imp 1284 13886
imp 1341 13887
imp 2104 13888
imp 13861 13889
imp 13837 13890
all 13891
= 3793 127
imp 13556 1231
imp 2516 1288
imp 13895 89
imp 13896 89
imp 1503 13897
imp 13898 89
imp 13899 89
imp 13562 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13561 13914
imp 13915 89
imp 13894 13916
imp 13917 89
imp 1284 13918
imp 1341 13919
imp 965 13920
imp 1258 13921
imp 13893 13922
all 13923
all 13924
= 2456 583
imp 13926 89
all 13927
imp 13928 89
imp 13929 1231
= 1104 583
imp 13931 89
all 13932
imp 13933 89
= 1109 794
imp 1184 1288
imp 13936 89
imp 13937 89
imp 2492 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13934 13955
imp 13956 89
imp 13930 13957
imp 13958 89
imp 1284 13959
imp 999 13960
imp 1094 13961
imp 930 13962
imp 13802 13963
all 13964
all 13965
all 13966
= 1097 590
imp 13968 89
all 13969
imp 13970 89
imp 13971 1102
= 2757 590
imp 13973 89
all 13974
imp 13975 89
= 2762 894
imp 2787 1190
imp 13978 89
imp 13979 89
imp 1147 13980
imp 13981 89
imp 13982 89
imp 13977 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13976 13997
imp 13998 89
imp 13972 13999
imp 14000 89
imp 1096 14001
imp 999 14002
imp 1820 14003
imp 1070 14004
imp 13451 14005
all 14006
all 14007
all 14008
all 14009
= 3986 583
imp 14011 89
all 14012
imp 14013 89
imp 14014 1102
= 1104 761
imp 14016 89
all 14017
imp 14018 89
= 1109 1035
imp 5436 1193
imp 14021 89
imp 14022 89
imp 14020 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14019 14037
imp 14038 89
imp 14015 14039
imp 14040 89
imp 1096 14041
imp 999 14042
imp 1094 14043
imp 1796 14044
imp 12351 14045
all 14046
all 14047
all 14048
all 14049
all 14050
spec 1225 5 3028
spec 14051 5 14052
spec 14010 51 14053
spec 13967 0 14054
spec 13925 1 14055
spec 13892 1 14056
spec 13836 51 14057
add0 5
law 14059
mp 13829 14058 14060
mp 843 14061 3028
mp 843 14062 3028
mp 301 14063 3028
* 7819 51
= 14065 1
= 14065 52
refl 13827
law 14068
subst 14067 52 1 8257 14069
subst 14066 52 1 8257 14070
mp 13828 14064 14071
mp 13826 3028 14072
intro 14073
gen 14074
mp 887 13792 14075
intro 14076
dne 14077
gen 14078
mp 1902 13791 14079
intro 14080
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 14085 14086
* 590 193
= 14088 14085
= 590 583
imp 14089 14090
* 761 193
= 14092 221
= 761 5
imp 14093 14094
all 14095
spec 229 583 3028
spec 14096 435 14097
spec 14091 1 14098
= 7873 8382
* 590 419
= 14101 1
* 435 69
= 127 1
* 69 435
* 419 583
= 14106 1
* 583 419
= 1 14108
= 14108 1
= 14108 8382
refl 14103
law 14112
subst 14111 69 3064 7773 14113
subst 14110 9590 9576 9752 14114
subst 14109 14103 9576 14115 14113
= 14106 8336
refl 14105
law 14118
subst 14117 69 3064 7773 14119
subst 14107 9842 9576 9888 14120
subst 14107 9576 14103 14116 14121
= 1 14106
imp 5476 10061
imp 3608 10097
imp 14125 89
imp 14126 89
imp 5506 14127
imp 14128 89
imp 14129 89
imp 5482 14130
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
imp 5481 14144
imp 14145 89
imp 14124 14146
imp 14147 89
imp 7372 10127
imp 4598 10174
imp 14150 89
imp 14151 89
imp 5589 14152
imp 14153 89
imp 14154 89
imp 7378 14155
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
imp 7377 14169
imp 14170 89
imp 14149 14171
imp 14172 89
* 324 583
= 14174 127
imp 9461 14175
imp 10923 14176
imp 11116 14177
imp 11092 14178
imp 14173 14179
imp 7446 10241
imp 6090 10313
imp 14182 89
imp 14183 89
imp 7476 14184
imp 14185 89
imp 14186 89
imp 7452 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 7451 14201
imp 14202 89
imp 14181 14203
imp 14204 89
= 6436 435
imp 6393 14206
imp 1184 14207
imp 11174 14208
imp 11150 14209
imp 14205 14210
all 14211
imp 7520 10379
imp 6198 10452
imp 14214 89
imp 14215 89
imp 7562 14216
imp 14217 89
imp 14218 89
imp 7526 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 7525 14233
imp 14234 89
imp 14213 14235
imp 14236 89
imp 2787 10503
imp 5436 14238
imp 11208 14239
imp 14237 14240
all 14241
all 14242
imp 11219 10515
imp 11252 10588
imp 14245 89
imp 14246 89
imp 7649 14247
imp 14248 89
imp 14249 89
imp 11228 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 11226 14264
imp 14265 89
imp 14244 14266
imp 14267 89
imp 3608 10613
imp 5506 14269
imp 5482 14270
imp 14268 14271
all 14272
all 14273
all 14274
spec 11393 435 11470
spec 14275 127 14276
spec 14243 112 14277
spec 14212 17 14278
spec 14180 5 14279
mp 14148 14280 3028
mp 11041 14281 3028
mp 10923 14282 3028
mp 1796 14283 3028
mp 965 14284 3028
subst 14123 14105 112 14285 14119
subst 14104 14105 14103 14122 14286
subst 11605 112 14103 14287 11480
subst 7777 7766 7733 11606 7775
= 14101 7873
* 583 69
refl 14291
law 14292
subst 14290 69 3064 7773 14293
subst 14102 7858 7733 7910 14294
subst 14102 7733 7766 14289 14295
subst 14102 7766 14103 14288 14296
subst 14100 69 193 3028 14297
mp 14087 14099 14298
mp 14084 3028 14299
intro 14300
gen 14301
mp 9476 9535 14302
intro 14303
dne 14304
mp 14083 3028 14305
intro 14306
gen 14307
mp 5783 5784 14308
intro 14309
dne 14310
mp 14082 3028 14311
intro 14312
gen 14313
mp 9463 9464 14314
intro 14315
dne 14316
mp 13020 3028 14317
intro 14318
gen 14319
mp 9463 9464 14320
intro 14321
dne 14322
mp 37 3028 14323
intro 14324
gen 14325
mp 1769 9436 14326
intro 14327
dne 14328
mp 104 3028 14329
intro 14330
spec 11839 1 11875
mp 1765 14332 3028
mp 1869 14333 3028
subst 6433 1 0 14334 6545
subst 4724 0 1 14335 11878
mp 104 3028 14336
intro 14337
mp 9431 14331 14338
intro 14339
dne 14340
intro 14341
intro 14342
gen 14343
gen 14344
gen 14345
gen 14346
mp 1875 14081 14347
intro 14348
mp 1732 3028 3028
intro 14350
intro 14351
mp 1755 3028 14352
intro 14353
dne 14354
mp 1731 14355 3028
intro 14356
intro 14357
gen 14358
gen 14359
gen 14360
mp 1761 14349 14361
intro 14362
imp 1368 315
all 14364
imp 1726 14365
all 14366
imp 1341 315
all 14368
ind 1726
spec 1343 1 3028
mp 1341 14371 3028
subst 6433 1 51 14372 6545
spec 306 0 3028
subst 315 51 1 14373 14374
intro 14375
gen 14376
mp 14369 14370 14377
= 169 938
imp 14379 89
all 14380
imp 14381 89
imp 14382 286
all 14383
all 14384
* 1643 5
s 14386
= 736 14387
imp 14388 89
all 14389
imp 14390 89
* 1 14387
+ 14392 112
= 17 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14391 14398
imp 14399 89
imp 14400 89
imp 14385 14401
imp 14402 89
imp 14403 89
imp 247 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
= 5 374
imp 14413 89
imp 999 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14412 14419
spec 1412 5 3028
spec 14420 1 14421
mp 1368 14422 3028
subst 6345 5 1403 3028 6429
= 302 369
imp 14425 89
all 14426
imp 14427 89
= 302 632
imp 14429 89
all 14430
imp 14431 89
= 302 639
imp 14433 89
all 14434
imp 14435 89
imp 315 14436
imp 14432 14437
spec 322 168 3028
spec 14438 1 14439
mp 14428 14440 5069
imp 999 315
spec 14442 1 3028
mp 1402 14443 3028
mp 315 14441 14444
subst 315 1403 5 14424 14445
intro 14446
mp 1404 3028 3028
intro 14448
intro 14449
mp 1406 3028 14450
intro 14451
dne 14452
mp 1404 14447 14453
intro 14454
mp 1402 3028 3028
intro 14456
intro 14457
mp 1406 3028 14458
intro 14459
dne 14460
mp 1402 14455 14461
intro 14462
mp 1407 14463 3028
mp 311 3028 14464
intro 14465
gen 14466
mp 1409 14423 14467
intro 14468
dne 14469
intro 14470
gen 14471
intro 14472
gen 14473
mp 14367 14378 14474
mp 1727 14363 14475
intro 14476
imp 9150 12537
imp 4843 12549
imp 14479 89
imp 14480 89
imp 9180 14481
imp 14482 89
imp 14483 89
imp 9156 14484
imp 14485 89
imp 14486 89
all 14487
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
imp 9155 14498
imp 14499 89
imp 14478 14500
imp 14501 89
imp 13217 3024
* 59 2740
= 14504 17
imp 14505 89
imp 999 14506
imp 14507 89
imp 14508 89
imp 4975 14509
imp 14510 89
imp 14511 89
imp 9264 14512
imp 14513 89
imp 14514 89
imp 13223 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 13222 14529
imp 14530 89
imp 14503 14531
imp 14532 89
imp 13288 3821
* 59 2735
= 14535 17
imp 14536 89
imp 999 14537
imp 14538 89
imp 14539 89
imp 3924 14540
imp 14541 89
imp 14542 89
imp 10502 14543
imp 14544 89
imp 14545 89
imp 13294 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 13293 14560
imp 14561 89
imp 14534 14562
imp 14563 89
* 634 1
* 973 14565
* 14566 892
= 14567 9570
s 9567
+ 14569 1
= 14570 3835
imp 14571 89
all 14572
imp 14573 89
+ 3840 9567
= 17 14575
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 14574 14580
imp 14581 89
imp 14582 89
imp 3832 14583
imp 14584 89
imp 14585 89
imp 247 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
s 9568
+ 14595 1
= 14596 1923
imp 14597 89
all 14598
imp 14599 89
+ 1928 9568
= 17 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14600 14606
imp 14607 89
imp 14608 89
imp 1920 14609
imp 14610 89
imp 14611 89
imp 247 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
+ 844 634
= 14621 938
+ 938 844
= 14623 903
= 736 1923
imp 14625 89
all 14626
imp 14627 89
+ 1928 112
= 17 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14628 14634
imp 14635 89
imp 14636 89
imp 1920 14637
imp 14638 89
imp 14639 89
imp 247 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
* 9570 1
* 14649 1686
= 14650 9567
= 1686 0
imp 10060 14652
* 59 4428
= 14654 17
imp 14655 89
imp 999 14656
imp 14657 89
imp 14658 89
imp 4028 14659
imp 14660 89
imp 14661 89
imp 10091 14662
imp 14663 89
imp 14664 89
imp 10067 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 10066 14679
imp 14680 89
imp 14653 14681
imp 14682 89
imp 14651 14683
imp 14648 14684
imp 10026 14685
imp 10053 14686
imp 14624 14687
+ 903 938
= 14689 1043
= 736 1589
imp 14691 89
all 14692
imp 14693 89
+ 1594 112
= 17 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 14694 14700
imp 14701 89
imp 14702 89
imp 1586 14703
imp 14704 89
imp 14705 89
imp 247 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
= 12544 9568
= 2829 0
imp 10126 14716
* 59 4538
= 14718 17
imp 14719 89
imp 999 14720
imp 14721 89
imp 14722 89
imp 4195 14723
imp 14724 89
imp 14725 89
imp 10168 14726
imp 14727 89
imp 14728 89
imp 10133 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 10132 14743
imp 14744 89
imp 14717 14745
imp 14746 89
imp 14715 14747
imp 14714 14748
imp 4843 14749
imp 10227 14750
imp 14690 14751
all 14752
+ 1043 903
= 14754 1511
= 736 1660
imp 14756 89
all 14757
imp 14758 89
+ 1665 112
= 17 14760
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14759 14765
imp 14766 89
imp 14767 89
imp 1657 14768
imp 14769 89
imp 14770 89
imp 247 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
= 2740 0
imp 10240 14780
* 59 3709
= 14782 17
imp 14783 89
imp 999 14784
imp 14785 89
imp 14786 89
imp 10307 14787
imp 14788 89
imp 14789 89
imp 10283 14790
imp 14791 89
imp 14792 89
imp 10248 14793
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
imp 10246 14807
imp 14808 89
imp 14781 14809
imp 14810 89
imp 14505 14811
imp 14779 14812
imp 4975 14813
imp 9264 14814
imp 14755 14815
all 14816
all 14817
= 2735 0
imp 10378 14819
* 59 4791
= 14821 17
imp 14822 89
imp 999 14823
imp 14824 89
imp 14825 89
imp 10446 14826
imp 14827 89
imp 14828 89
imp 10422 14829
imp 14830 89
imp 14831 89
imp 10386 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 10384 14846
imp 14847 89
imp 14820 14848
imp 14849 89
imp 14536 14850
imp 999 14851
imp 3924 14852
imp 10502 14853
imp 13294 14854
all 14855
all 14856
all 14857
imp 10514 1102
imp 10582 1190
imp 14860 89
imp 14861 89
imp 10558 14862
imp 14863 89
imp 14864 89
imp 10522 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 10520 14879
imp 14880 89
imp 14859 14881
imp 14882 89
imp 1096 14883
imp 999 14884
imp 4028 14885
imp 10091 14886
imp 10067 14887
all 14888
all 14889
all 14890
all 14891
= 1033 1120
= 10621 583
imp 14894 89
all 14895
imp 14896 89
imp 14897 1102
= 1104 3581
imp 14899 89
all 14900
imp 14901 89
= 1109 4160
imp 10669 1193
imp 14904 89
imp 14905 89
imp 14903 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14902 14920
imp 14921 89
imp 14898 14922
imp 14923 89
imp 1096 14924
imp 999 14925
imp 1094 14926
imp 10168 14927
imp 14893 14928
all 14929
all 14930
all 14931
all 14932
all 14933
spec 1225 938 3028
spec 14934 844 14935
spec 14892 892 14936
spec 14858 634 14937
spec 14818 9570 14938
spec 14753 973 14939
spec 14688 14565 14940
= 14623 1
+ 844 435
s 14943
+ 938 583
s 14945
= 14946 193
refl 14944
law 14948
subst 14947 14943 590 3028 14949
+ 435 583
+ 51 14951
+ 51 14952
= 1 14946
= 14946 1
+ 14952 51
+ 583 590
+ 51 14957
+ 14958 51
= 14959 1
+ 14951 51
+ 51 14961
+ 14957 51
+ 51 14963
= 14964 302
= 14963 1
+ 435 7814
+ 583 302
+ 51 1104
= 14968 14969
+ 590 8
+ 5 2757
= 14971 14972
all 14973
spec 34 435 3028
spec 14974 51 14975
spec 14970 583 14976
+ 435 2184
+ 583 2186
= 14979 1104
refl 14978
law 14981
subst 14980 2184 7814 7844 14982
+ 14957 1
+ 583 2757
= 14984 14985
+ 9760 1
= 14987 14971
all 14988
spec 23 435 3028
spec 14989 583 14990
spec 14986 51 14991
subst 14966 14978 14967 14983 14992
subst 14966 14967 14952 14977 14993
refl 14962
law 14995
subst 14965 14961 14952 14994 14996
+ 14958 1
+ 51 14984
= 14998 14999
spec 10887 14951 10888
spec 15000 51 15001
subst 14960 14962 14953 14997 15002
s 14952
= 1 14959
+ 14952 0
s 15006
+ 14958 0
s 15008
= 15009 193
add0 14952
law 15011
refl 15007
law 15013
subst 15010 15006 14952 15012 15014
addS 14952 0
law 15016
subst 14960 15007 15004 15015 15017
refl 14956
law 15019
subst 15005 14956 15004 15018 15020
= 14945 1
+ 7814 435
+ 7816 583
= 15024 1
+ 51 2829
+ 51 2740
= 15027 302
spec 7842 435 7843
refl 15026
law 15030
subst 15028 2829 14951 15029 15031
+ 7816 1
+ 51 2757
= 15033 15034
spec 10887 583 10888
spec 15035 435 15036
subst 15025 15026 14952 15032 15037
= 14945 8269
= 938 1
= 1 2186
= 2186 1
= 9811 193
add0 583
law 15044
refl 8285
law 15046
subst 15043 8284 583 15045 15047
addS 583 0
law 15049
subst 15042 8285 844 15048 15050
refl 2184
law 15052
subst 15041 2184 844 15051 15053
subst 15040 2184 7814 7844 15054
refl 14943
law 15056
subst 15039 844 7814 15055 15057
subst 15022 15023 14952 15038 15058
subst 14947 14943 14952 15059 14949
subst 14955 15004 14956 15021 15060
subst 14955 14956 14953 15003 15061
subst 14954 14944 14953 15062 14949
+ 7814 8251
+ 7816 7814
= 15065 1
+ 583 8251
+ 51 15067
+ 590 7814
+ 51 15069
= 15070 302
= 15069 1
+ 590 302
= 15073 15034
+ 761 8
+ 5 3567
= 15075 15076
all 15077
spec 34 583 3028
spec 15078 51 15079
spec 15074 435 15080
subst 15072 15026 14952 15032 15081
refl 15068
law 15083
subst 15071 15067 14952 15082 15084
spec 15035 8251 15036
subst 15066 15068 14953 15085 15086
+ 7814 634
+ 7816 844
= 15089 15033
refl 15088
law 15091
subst 15090 634 8251 8298 15092
+ 1 844
= 14623 15094
refl 14621
law 15096
subst 15095 844 7814 15055 15097
subst 14942 15088 15064 15093 15098
subst 14942 15064 14953 15087 15099
subst 14942 14953 14944 15063 15100
subst 14942 14944 938 14950 15101
mp 14622 14941 15102
mp 10026 15103 11034
* 1511 112
s 15105
+ 15106 1
= 15107 1589
imp 15108 89
all 15109
imp 15110 89
+ 1594 15105
= 17 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15111 15117
imp 15118 89
imp 15119 89
imp 1586 15120
imp 15121 89
imp 15122 89
imp 247 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 6419 15131
spec 884 583 3028
spec 15132 5 15133
mp 1820 15134 3028
mp 14620 15104 15135
spec 9007 1 9008
mp 9461 15137 3028
mp 14594 15136 15138
* 9570 973
* 15140 1686
= 15141 1
* 5 14565
* 15143 127
* 844 15144
* 973 1
* 15146 112
* 634 15147
+ 15145 15148
* 17 973
* 15150 435
* 938 15151
* 9571 127
* 844 15153
+ 15152 15154
= 15155 1
* 844 17
+ 15157 7317
* 938 112
+ 15159 7319
* 193 112
= 15160 15161
= 1 761
= 1 14945
subst 15164 14943 590 3028 15057
refl 590
law 15166
subst 15163 590 14943 15165 15167
= 15160 1
+ 8309 7732
+ 17 15170
+ 17 15171
* 14944 17
* 14946 112
= 1 15174
= 15174 1
* 14953 17
+ 51 14958
* 15178 112
= 15179 1
* 14952 17
+ 3063 15181
* 14958 112
+ 8424 15183
= 15184 1
+ 17 15181
+ 112 15183
= 15187 113
= 15183 1
* 14951 17
+ 3063 15190
* 14957 112
+ 8424 15192
= 15193 1
+ 17 15190
+ 112 15192
= 15196 113
= 15192 1
+ 8422 7868
+ 8425 7870
= 15200 1
+ 8309 7868
+ 8365 7870
+ 8365 1
= 15203 15204
refl 15202
law 15206
subst 15205 7868 7732 7876 15207
+ 1 7870
= 15200 15209
refl 15199
law 15211
subst 15210 8422 8309 8431 15212
subst 15201 15202 15170 15208 15213
* 14957 1
+ 8382 7873
= 15215 15216
spec 9764 583 9765
spec 15217 17 15218
subst 15198 15199 15170 15214 15219
refl 15195
law 15221
subst 15197 15190 15170 15220 15222
+ 1 15192
= 15193 15224
refl 15191
law 15226
subst 15225 3063 17 8437 15227
subst 15194 15195 15171 15223 15228
* 14958 1
+ 55 15215
= 15230 15231
spec 3075 14951 3076
spec 15232 17 15233
subst 15189 15191 15171 15229 15234
refl 15186
law 15236
subst 15188 15181 15171 15235 15237
+ 1 15183
= 15184 15239
refl 15182
law 15241
subst 15240 3063 17 8437 15242
subst 15185 15186 15172 15238 15243
* 15178 1
+ 55 15230
= 15245 15246
spec 3075 14952 3076
spec 15247 17 15248
subst 15180 15182 15172 15244 15249
= 15174 7770
refl 15173
law 15252
subst 15251 14944 14953 15062 15253
subst 15176 15177 15172 15250 15254
subst 15175 15173 15172 15255 15253
+ 17 7732
+ 15257 8363
+ 112 11491
+ 15259 8366
= 15260 1
+ 7732 8363
+ 17 15262
+ 11491 8366
+ 112 15264
= 15265 113
= 15264 1
+ 7732 8309
+ 17 15268
+ 11491 8365
+ 112 15270
= 15271 113
+ 11491 1
+ 1 11491
= 15273 15274
spec 15 7732 3028
spec 15275 8309 15276
refl 15269
law 15278
subst 15272 15268 15170 15277 15279
+ 11491 113
+ 112 15273
= 15281 15282
* 127 761
+ 15284 8
+ 15284 1
+ 5 15286
= 15285 15287
all 15288
spec 34 7732 3028
spec 15289 17 15290
spec 15283 8309 15291
subst 15267 15269 15171 15280 15292
refl 15263
law 15294
subst 15266 15262 15171 15293 15295
+ 15259 1
= 15297 15282
+ 8408 1
+ 127 8
= 15299 15300
all 15301
spec 23 17 3028
spec 15302 7732 15303
spec 15298 8363 15304
subst 15261 15263 15172 15296 15305
+ 15257 7317
+ 15259 7319
= 15308 15297
refl 15307
law 15310
subst 15309 7317 8363 8452 15311
+ 1 7319
= 15160 15313
= 15159 1
* 7814 17
* 7816 112
= 15317 1
+ 3063 7868
+ 8424 7870
= 15320 1
+ 17 7868
+ 112 7870
= 15323 113
refl 15322
law 15325
subst 15324 7868 7732 7876 15326
= 15320 15209
refl 15319
law 15329
subst 15328 3063 17 8437 15330
subst 15321 15322 15257 15327 15331
spec 7923 17 7924
subst 15318 15319 15257 15332 15333
= 15159 7770
refl 15157
law 15336
subst 15335 844 7814 15055 15337
subst 15315 15316 15257 15334 15338
refl 15158
law 15340
subst 15314 15157 15257 15339 15341
subst 15169 15307 15258 15312 15342
subst 15169 15258 15172 15306 15343
subst 15169 15172 15173 15256 15344
subst 15162 14943 590 15168 15345
* 938 1
+ 15347 15154
= 15348 15160
= 1 15151
= 4070 590
imp 5406 1102
imp 5436 13980
imp 15353 89
imp 15354 89
imp 5412 15355
imp 15356 89
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 5411 15369
imp 15370 89
imp 15352 15371
imp 15372 89
= 3866 761
= 8334 112
imp 14648 15375
imp 1796 15376
imp 10923 15377
imp 15374 15378
imp 14148 15379
= 3861 794
= 2659 127
imp 14714 15382
imp 2516 15383
imp 11116 15384
imp 15381 15385
imp 14173 15386
all 15387
= 3966 894
imp 14779 6437
imp 1184 15390
imp 1147 15391
imp 15389 15392
imp 14205 15393
all 15394
all 15395
imp 999 1186
imp 2787 15397
imp 5436 15398
imp 5412 15399
imp 14237 15400
all 15401
all 15402
all 15403
imp 11219 1102
imp 11252 1190
imp 15406 89
imp 15407 89
imp 7649 15408
imp 15409 89
imp 15410 89
imp 11228 15411
imp 15412 89
imp 15413 89
all 15414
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
imp 11226 15425
imp 15426 89
imp 15405 15427
imp 15428 89
imp 3608 1443
imp 5506 15430
imp 5482 15431
imp 15429 15432
all 15433
all 15434
all 15435
all 15436
= 11291 583
imp 15438 89
all 15439
imp 15440 89
imp 15441 1102
= 1104 1148
imp 15443 89
all 15444
imp 15445 89
= 1109 4159
imp 11337 1193
imp 15448 89
imp 15449 89
imp 15447 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15446 15464
imp 15465 89
imp 15442 15466
imp 15467 89
= 1033 1119
imp 5589 1444
imp 15469 15470
imp 15468 15471
all 15472
all 15473
all 15474
all 15475
all 15476
spec 1453 590 3028
spec 15477 583 15478
spec 15437 127 15479
spec 15404 634 15480
spec 15396 17 15481
spec 15388 5 15482
spec 15380 14565 15483
mp 15373 15484 3028
= 3866 1
subst 15164 14943 14952 15059 15057
= 3866 2757
refl 4070
law 15489
subst 15488 634 8251 8298 15490
subst 15486 15067 14952 15082 15491
subst 15486 14952 14943 15487 15492
subst 15486 14943 590 3028 15493
mp 15351 15485 15494
mp 1796 15495 3028
mp 1820 15496 3028
mp 14594 15497 15138
refl 15144
law 15499
subst 15350 15144 17 15498 15500
* 844 1
+ 15159 15502
= 15503 15160
= 1 15153
= 14943 590
imp 13257 6434
imp 3924 6441
imp 15508 89
imp 15509 89
imp 5436 15510
imp 15511 89
imp 15512 89
imp 13263 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 13262 15527
imp 15528 89
imp 15507 15529
imp 15530 89
= 4152 903
imp 15532 89
all 15533
imp 15534 89
imp 15535 1102
= 3986 794
imp 15537 89
all 15538
imp 15539 89
= 3991 1156
imp 4028 1190
imp 15542 89
imp 15543 89
imp 5506 15544
imp 15545 89
imp 15546 89
imp 15541 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
imp 15540 15561
imp 15562 89
imp 15536 15563
imp 15564 89
= 14945 761
* 14649 127
= 15567 112
imp 6393 15568
imp 10026 15569
imp 10923 15570
imp 15566 15571
imp 15565 15572
= 5544 1043
imp 15574 89
all 15575
imp 15576 89
imp 15577 10061
= 4152 894
imp 15579 89
all 15580
imp 15581 89
= 4157 1119
imp 4195 10097
imp 15584 89
imp 15585 89
imp 5589 15586
imp 15587 89
imp 15588 89
imp 15583 15589
imp 15590 89
imp 15591 89
all 15592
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
imp 15582 15603
imp 15604 89
imp 15578 15605
imp 15606 89
+ 903 590
= 15608 794
= 1539 127
imp 6419 15610
imp 4843 15611
imp 11116 15612
imp 15609 15613
imp 15607 15614
all 15615
= 7442 1511
imp 15617 89
all 15618
imp 15619 89
imp 15620 10127
= 5544 1035
imp 15622 89
all 15623
imp 15624 89
= 10247 1148
imp 10307 10174
imp 15627 89
imp 15628 89
imp 7476 15629
imp 15630 89
imp 15631 89
imp 15626 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15625 15646
imp 15647 89
imp 15621 15648
imp 15649 89
+ 1043 761
= 15651 894
imp 11003 2660
imp 4975 15653
imp 1147 15654
imp 15652 15655
imp 15650 15656
all 15657
all 15658
= 7516 1476
imp 15660 89
all 15661
imp 15662 89
imp 15663 10241
= 7442 1156
imp 15665 89
all 15666
imp 15667 89
= 10385 1111
imp 10446 10313
imp 15670 89
imp 15671 89
imp 7562 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 15668 15689
imp 15690 89
imp 15664 15691
imp 15692 89
imp 999 6437
imp 3924 15694
imp 5436 15695
imp 13263 15696
imp 15693 15697
all 15698
all 15699
all 15700
= 7603 1157
imp 15702 89
all 15703
imp 15704 89
imp 15705 1102
= 7516 1119
imp 15707 89
all 15708
imp 15709 89
= 10521 3490
imp 7649 14862
imp 15712 89
imp 15713 89
imp 15711 15714
imp 15715 89
imp 15716 89
all 15717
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
imp 15710 15728
imp 15729 89
imp 15706 15730
imp 15731 89
imp 4028 1443
imp 5506 15733
imp 15541 15734
imp 15732 15735
all 15736
all 15737
all 15738
all 15739
spec 15477 844 15478
spec 15740 112 15741
spec 15701 435 15742
spec 15659 17 15743
spec 15616 973 15744
spec 15573 1 15745
mp 15531 15746 3028
mp 15506 15747 3028
mp 1796 15748 3028
mp 14620 15749 15135
mp 9461 15750 3028
refl 15147
law 15752
subst 15505 15147 17 15751 15753
subst 15504 17 15147 15754 15341
subst 15349 17 15144 15501 15755
subst 15156 15158 9570 15346 15756
* 1 8322
* 112 435
* 5 15759
* 1 15760
* 435 583
* 112 15762
* 5 15763
* 1 15764
* 5 8365
* 1 15766
* 5 127
* 1 15768
* 127 435
* 5 15770
* 1 15771
* 127 15762
* 5 15773
* 1 15774
* 127 583
* 5 15776
* 1 15777
+ 15775 15778
+ 15772 15779
+ 15769 15780
+ 15767 15781
+ 15765 15782
+ 15761 15783
+ 15758 15784
= 1 15155
+ 15765 15767
+ 15761 15787
+ 15758 15788
+ 15781 15789
* 17 15762
* 5 15791
* 583 590
* 435 15793
* 17 15794
* 5 15795
+ 15796 9579
+ 15792 15797
+ 9576 15798
* 17 127
* 5 15800
* 17 15776
* 5 15802
* 127 15793
* 17 15804
* 5 15805
* 127 590
* 17 15807
* 5 15808
+ 15806 15809
+ 15803 15810
+ 15801 15811
+ 15799 15812
= 15813 1
+ 15767 15780
+ 15765 15815
+ 15761 15816
+ 15758 15817
+ 15769 15818
+ 15809 15798
+ 15806 15820
+ 15803 15821
+ 15801 15822
+ 9576 15823
= 15824 1
+ 15769 15817
+ 15758 15826
+ 9576 15822
+ 15801 15828
+ 15801 1
= 15829 15830
= 15828 1
+ 15769 15816
+ 15761 15833
+ 9576 15821
+ 15803 15835
+ 15803 1
= 15836 15837
= 15835 1
+ 15769 15815
+ 15765 15840
+ 9576 15820
+ 15806 15842
+ 15806 1
= 15843 15844
+ 15809 1
+ 9576 15846
+ 9576 1
+ 15809 15848
= 15847 15849
+ 9598 8
+ 5 9600
= 15851 15852
all 15853
spec 34 15769 3028
spec 15854 15767 15855
spec 15850 15780 15856
refl 15841
law 15858
subst 15845 15840 15782 15857 15859
+ 9576 15844
+ 15806 15848
= 15861 15862
spec 15854 15765 15855
spec 15863 15815 15864
subst 15839 15841 15783 15860 15865
refl 15834
law 15867
subst 15838 15833 15783 15866 15868
+ 9576 15837
+ 15803 15848
= 15870 15871
spec 15854 15761 15855
spec 15872 15816 15873
subst 15832 15834 15784 15869 15874
refl 15827
law 15876
subst 15831 15826 15784 15875 15877
+ 9576 15830
+ 15801 15848
= 15879 15880
spec 15854 15758 15855
spec 15881 15817 15882
subst 15825 15827 15785 15878 15883
+ 15780 15789
+ 15769 15885
+ 15798 15812
+ 9576 15887
= 15888 15848
= 15887 1
+ 15767 15779
+ 15765 15891
+ 15761 15892
+ 15758 15893
+ 15772 15894
+ 15809 15797
+ 15806 15896
+ 15803 15897
+ 15801 15898
+ 15792 15899
= 15900 1
+ 15772 15893
+ 15758 15902
+ 15792 15898
+ 15801 15904
= 15905 15830
= 15904 1
+ 15772 15892
+ 15761 15908
+ 15792 15897
+ 15803 15910
= 15911 15837
= 15910 1
+ 15772 15891
+ 15765 15914
+ 15792 15896
+ 15806 15916
= 15917 15844
+ 15792 15846
+ 15792 1
+ 15809 15920
= 15919 15921
* 112 15793
* 17 15923
+ 15924 8
+ 15924 1
+ 5 15926
= 15925 15927
all 15928
spec 34 15772 3028
spec 15929 15767 15930
spec 15922 15779 15931
refl 15915
law 15933
subst 15918 15914 15815 15932 15934
+ 15792 15844
+ 15806 15920
= 15936 15937
spec 15929 15765 15930
spec 15938 15891 15939
subst 15913 15915 15816 15935 15940
refl 15909
law 15942
subst 15912 15908 15816 15941 15943
+ 15792 15837
+ 15803 15920
= 15945 15946
spec 15929 15761 15930
spec 15947 15892 15948
subst 15907 15909 15817 15944 15949
refl 15903
law 15951
subst 15906 15902 15817 15950 15952
+ 15792 15830
+ 15801 15920
= 15954 15955
spec 15929 15758 15930
spec 15956 15893 15957
subst 15901 15903 15818 15953 15958
+ 15779 15789
+ 15772 15960
+ 15797 15812
+ 15792 15962
= 15963 15920
= 15962 1
+ 15767 15778
+ 15765 15966
+ 15761 15967
+ 15758 15968
+ 15775 15969
+ 15809 9579
+ 15806 15971
+ 15803 15972
+ 15801 15973
+ 15796 15974
= 15975 1
+ 15775 15968
+ 15758 15977
+ 15796 15973
+ 15801 15979
= 15980 15830
= 15979 1
+ 15775 15967
+ 15761 15983
+ 15796 15972
+ 15803 15985
= 15986 15837
= 15985 1
+ 15775 15966
+ 15765 15989
+ 15796 15971
+ 15806 15991
= 15992 15844
+ 15796 15846
+ 15796 1
+ 15809 15995
= 15994 15996
* 590 761
* 583 15998
* 112 15999
* 17 16000
+ 16001 8
+ 16001 1
+ 5 16003
= 16002 16004
all 16005
spec 34 15775 3028
spec 16006 15767 16007
spec 15997 15778 16008
refl 15990
law 16010
subst 15993 15989 15891 16009 16011
+ 15796 15844
+ 15806 15995
= 16013 16014
spec 16006 15765 16007
spec 16015 15966 16016
subst 15988 15990 15892 16012 16017
refl 15984
law 16019
subst 15987 15983 15892 16018 16020
+ 15796 15837
+ 15803 15995
= 16022 16023
spec 16006 15761 16007
spec 16024 15967 16025
subst 15982 15984 15893 16021 16026
refl 15978
law 16028
subst 15981 15977 15893 16027 16029
+ 15796 15830
+ 15801 15995
= 16031 16032
spec 16006 15758 16007
spec 16033 15968 16034
subst 15976 15978 15894 16030 16035
+ 15778 15789
+ 15775 16037
+ 9579 15812
+ 15796 16039
= 16040 15995
= 16039 1
+ 15778 15788
+ 15758 16043
+ 9579 15811
+ 15801 16045
= 16046 15830
= 16045 1
+ 15778 15787
+ 15761 16049
+ 9579 15810
+ 15803 16051
= 16052 15837
= 16051 1
+ 15778 15767
+ 15765 16055
+ 9579 15809
+ 15806 16057
= 16058 15844
+ 9579 1
+ 1 9579
= 16060 16061
spec 15 15778 3028
spec 16062 15767 16063
refl 16056
law 16065
subst 16059 16055 15966 16064 16066
+ 9579 15844
+ 15806 16060
= 16068 16069
* 112 9586
* 17 16071
+ 16072 8
+ 16072 1
+ 5 16074
= 16073 16075
all 16076
spec 34 15778 3028
spec 16077 15765 16078
spec 16070 15767 16079
subst 16054 16056 15967 16067 16080
refl 16050
law 16082
subst 16053 16049 15967 16081 16083
+ 9579 15837
+ 15803 16060
= 16085 16086
spec 16077 15761 16078
spec 16087 15787 16088
subst 16048 16050 15968 16084 16089
refl 16044
law 16091
subst 16047 16043 15968 16090 16092
+ 9579 15830
+ 15801 16060
= 16094 16095
spec 16077 15758 16078
spec 16096 15788 16097
subst 16042 16044 15969 16093 16098
refl 16038
law 16100
subst 16041 16037 15969 16099 16101
+ 15797 1
+ 15796 16060
= 16103 16104
+ 16001 5
+ 16106 1
= 16107 16002
all 16108
spec 23 15775 3028
spec 16109 15778 16110
spec 16105 15789 16111
subst 15965 16038 15970 16102 16112
subst 15965 15970 15894 16036 16113
refl 15961
law 16115
subst 15964 15960 15894 16114 16116
+ 15798 1
+ 15792 16103
= 16118 16119
+ 15924 5
+ 16121 1
= 16122 15925
all 16123
spec 23 15772 3028
spec 16124 15779 16125
spec 16120 15789 16126
subst 15890 15961 15895 16117 16127
subst 15890 15895 15818 15959 16128
refl 15886
law 16130
subst 15889 15885 15818 16129 16131
+ 15799 1
+ 9576 16118
= 16133 16134
+ 9598 5
+ 16136 1
= 16137 15851
all 16138
spec 23 15769 3028
spec 16139 15780 16140
spec 16135 15789 16141
subst 15814 15886 15819 16132 16142
subst 15814 15819 15785 15884 16143
+ 15781 15148
+ 15799 15154
= 16146 16133
= 15154 1
+ 15758 15767
* 8251 16149
+ 15801 15809
* 7814 16151
= 16152 1
+ 15761 15765
+ 16149 16154
+ 15803 15806
+ 16151 16156
= 16157 1
+ 15767 16154
+ 15758 16159
+ 15809 16156
+ 15801 16161
= 16162 15830
= 16161 1
+ 15767 15765
+ 15761 16165
+ 15809 15806
+ 15803 16167
= 16168 15837
+ 1 15809
= 15846 16170
spec 15 15767 3028
spec 16171 15765 16172
refl 16166
law 16174
subst 16169 16165 15787 16173 16175
+ 15809 15837
+ 15803 15846
= 16177 16178
* 435 761
* 112 16180
* 17 16181
+ 16182 8
+ 16182 1
+ 5 16184
= 16183 16185
all 16186
spec 34 15767 3028
spec 16187 15761 16188
spec 16179 15765 16189
subst 16164 16166 15788 16176 16190
refl 16160
law 16192
subst 16163 16159 15788 16191 16193
+ 16151 1
+ 15801 15846
= 16195 16196
* 17 15759
+ 16198 5
+ 16199 1
+ 16198 8
= 16200 16201
all 16202
spec 23 15758 3028
spec 16203 15767 16204
spec 16197 16154 16205
subst 16158 16160 15789 16194 16206
* 51 16149
* 435 16149
+ 16208 16209
* 51 16151
* 583 16151
+ 16211 16212
= 16213 1
+ 16149 16209
+ 16151 16212
= 16216 16195
= 16212 1
* 435 15758
* 435 15767
+ 16219 16220
* 583 15801
* 583 15809
+ 16222 16223
= 16224 1
+ 15761 16220
+ 15803 16223
= 16227 15837
= 16223 1
* 435 15766
* 1 16230
* 583 15808
* 5 16232
= 16233 59
= 16232 1
* 435 8365
* 5 16236
* 583 15807
* 17 16238
= 16239 70
= 16238 1
* 15759 583
* 15776 1
* 127 8382
= 16243 16244
* 9649 1
* 435 59
= 16246 16247
all 16248
spec 86 112 3028
spec 16249 435 16250
spec 16245 583 16251
* 435 112
* 16253 583
* 583 127
* 16255 590
= 16256 7768
spec 8383 112 8384
refl 16254
law 16259
subst 16257 16253 15759 16258 16260
= 1 16256
* 16255 1
* 583 6431
= 16263 16264
spec 9632 112 9633
spec 16265 583 16266
subst 16262 16254 16236 16267 16260
subst 16241 16254 16242 16261 16268
subst 16241 16242 15763 16252 16269
refl 16237
law 16271
subst 16240 16236 15763 16270 16272
* 9642 8365
spec 9646 8365 9647
* 9649 8365
* 7868 15807
* 1 15807
= 16277 16278
refl 16276
law 16280
subst 16279 9649 9642 9654 16281
= 1 16277
spec 9661 8365 9662
subst 16283 16276 16230 16284 16281
subst 16235 16276 16274 16282 16285
subst 16235 16274 16237 16275 16286
subst 16235 16237 15764 16273 16287
refl 16231
law 16289
subst 16234 16230 15764 16288 16290
* 8248 15766
* 7737 1
* 5 8382
= 16293 16294
spec 85 435 8331
spec 16295 15766 16296
* 8378 15766
* 7886 15808
* 1 15808
= 16299 16300
refl 16298
law 16302
subst 16301 8378 8248 8385 16303
= 1 16299
* 7886 1
* 583 59
= 16306 16307
spec 9632 1 9633
spec 16308 15766 16309
subst 16305 16298 16220 16310 16303
subst 16229 16298 16292 16304 16311
subst 16229 16292 16231 16297 16312
subst 16229 16231 15765 16291 16313
refl 16226
law 16315
subst 16228 16220 15765 16314 16316
+ 1 16223
= 16224 16318
= 16222 1
* 435 8322
* 1 16321
* 583 15800
* 5 16323
= 16324 59
= 16323 1
* 5 16253
* 17 16255
= 16328 70
refl 16327
law 16330
subst 16329 16253 15759 16258 16331
* 9642 112
spec 9646 112 9647
* 9649 112
* 7868 127
= 16336 9391
refl 16335
law 16338
subst 16337 9649 9642 9654 16339
= 1 16336
spec 9661 112 9662
subst 16341 16335 16321 16342 16339
subst 16326 16335 16333 16340 16343
subst 16326 16333 16327 16334 16344
subst 16326 16327 15760 16332 16345
refl 16322
law 16347
subst 16325 16321 15760 16346 16348
* 8248 8322
spec 16295 8322 16296
* 8378 8322
* 7886 15800
* 1 15800
= 16353 16354
refl 16352
law 16356
subst 16355 8378 8248 8385 16357
= 1 16353
spec 16308 8322 16309
subst 16359 16352 16219 16360 16357
subst 16320 16352 16350 16358 16361
subst 16320 16350 16322 16351 16362
subst 16320 16322 15761 16349 16363
refl 16221
law 16365
subst 16319 16219 15761 16364 16366
subst 16225 16226 16154 16317 16367
* 583 15830
+ 16222 8382
= 16369 16370
spec 9797 15758 9798
spec 16371 15767 16372
subst 16218 16221 16154 16368 16373
refl 16215
law 16375
subst 16217 16209 16154 16374 16376
+ 1 16212
= 16213 16378
= 16211 1
* 51 15758
* 51 15767
+ 16381 16382
* 51 15801
* 51 15809
+ 16384 16385
= 16386 1
+ 15758 16382
+ 15801 16385
= 16389 15830
spec 56 15767 3028
refl 16388
law 16392
subst 16390 16382 15767 16391 16393
+ 1 16385
= 16386 16395
spec 56 15758 3028
refl 16383
law 16398
subst 16396 16381 15758 16397 16399
subst 16387 16388 16149 16394 16400
* 51 15830
+ 16384 55
= 16402 16403
* 51 8
+ 233 55
= 16405 16406
all 16407
spec 74 51 3028
spec 16408 15758 16409
spec 16404 15767 16410
subst 16380 16383 16149 16401 16411
refl 16210
law 16413
subst 16379 16208 16149 16412 16414
subst 16214 16215 16155 16377 16415
spec 8444 16149 8445
subst 16153 16210 16155 16416 16417
subst 16153 16155 15789 16207 16418
* 8251 15147
* 7814 15153
= 16421 8442
= 15153 1
* 1 7737
+ 64 16424
* 16425 112
* 9837 127
= 16427 1
* 64 112
* 16424 112
+ 16429 16430
* 3064 127
* 9603 127
+ 16432 16433
= 16434 1
+ 15758 16430
+ 15801 16433
= 16437 15830
= 16433 1
* 7737 112
* 1 16440
* 7740 127
* 5 16442
= 16443 59
= 16442 1
* 5 8425
* 590 127
* 17 16447
= 16448 70
spec 7874 112 7875
refl 16446
law 16451
subst 16449 8425 8365 16450 16452
spec 7883 112 7884
subst 16445 16446 15766 16453 16454
refl 16441
law 16456
subst 16444 16440 15766 16455 16457
* 9603 1
* 5 7881
= 16459 16460
spec 85 7737 8331
spec 16461 112 16462
subst 16439 16441 15767 16458 16463
refl 16436
law 16465
subst 16438 16430 15767 16464 16466
+ 1 16433
= 16434 16468
* 3064 1
* 5 70
= 16470 16471
spec 85 5 8331
spec 16472 112 16473
refl 16431
law 16475
subst 16469 16429 15758 16474 16476
subst 16435 16436 16149 16467 16477
* 9837 1
+ 16470 16459
= 16479 16480
+ 7750 5
* 16482 1
+ 7756 59
= 16483 16484
all 16485
spec 80 64 3028
spec 16486 16424 16487
spec 16481 112 16488
subst 16428 16431 16149 16478 16489
= 15153 9391
= 9571 1
* 7738 1
= 9909 1
+ 59 16293
= 9914 1
+ 64 16293
+ 3064 1
= 9918 16498
= 9913 1
* 5 8336
= 9922 1
* 64 583
spec 16472 583 16473
= 9927 7768
= 70 3041
spec 66 5 3028
spec 16506 1 16507
refl 2659
law 16509
subst 16505 59 64 16508 16510
= 1 9927
spec 7762 1 7763
spec 84 583 16513
subst 16512 2659 16501 16514 16510
subst 16502 2659 16503 16511 16515
subst 16502 16503 16424 16504 16516
= 9938 70
spec 7874 1 7875
refl 16294
law 16520
subst 16518 8382 8336 16519 16521
spec 7883 1 7884
subst 16500 16294 16501 16522 16523
subst 16500 16501 16424 16517 16524
refl 16497
law 16526
subst 16499 16293 16424 16525 16527
+ 1 9913
= 9914 16529
refl 16495
law 16531
subst 16530 59 64 16508 16532
subst 16496 16497 16425 16528 16533
* 7741 1
+ 70 7881
= 16535 16536
* 135 1
+ 324 59
= 16538 16539
all 16540
spec 80 5 3028
spec 16541 7737 16542
spec 16537 1 16543
subst 16494 16495 16425 16534 16544
= 9571 64
= 9570 1
= 9570 3041
refl 973
law 16549
subst 16548 844 7814 15055 16550
subst 16547 7955 7738 7974 16551
refl 15146
law 16553
subst 16546 973 7738 16552 16554
subst 16492 16493 16425 16545 16555
subst 16491 15146 16425 16556 15753
subst 16423 16426 16149 16490 16557
refl 16420
law 16559
subst 16422 15147 16149 16558 16560
* 1 15153
= 15154 16562
refl 15148
law 16564
subst 16563 634 8251 8298 16565
subst 16148 16420 16150 16561 16566
subst 16148 16150 15789 16419 16567
refl 16145
law 16569
subst 16147 15148 15789 16568 16570
+ 1 15154
= 15155 16572
= 15152 1
+ 15769 15772
* 7814 16575
+ 9576 15792
* 7816 16577
= 16578 1
+ 16575 15779
+ 16577 1
+ 9576 15920
= 16581 16582
spec 16139 15772 16140
spec 16583 15779 16584
* 51 16575
* 583 16575
+ 16586 16587
* 51 16577
* 590 16577
+ 16589 16590
= 16591 1
+ 16575 16587
+ 16577 16590
= 16594 16581
= 16590 1
+ 15778 15775
spec 16062 15775 16063
* 583 15769
* 583 15772
+ 16599 16600
* 590 9576
* 590 15792
+ 16602 16603
= 16604 1
+ 15778 16600
+ 9579 16603
= 16607 16060
= 16603 1
* 583 15771
* 1 16610
* 590 15791
* 5 16612
= 16613 59
= 16612 1
* 583 15770
* 5 16616
* 590 15762
* 17 16618
= 16619 70
= 16618 1
* 583 435
* 127 16622
* 590 583
* 435 16624
= 16625 8378
spec 7874 435 7875
refl 16623
law 16628
subst 16626 16622 15762 16627 16629
* 15776 435
* 9577 1
* 435 7873
= 16632 16633
all 16308
spec 86 127 3028
spec 16635 583 16636
spec 16634 435 16637
* 16255 435
* 9859 583
= 16640 8336
spec 7874 127 7875
refl 16639
law 16643
subst 16641 16255 15776 16642 16644
= 1 16640
* 9859 1
* 590 8378
= 16647 16648
spec 7903 127 7904
spec 16649 435 16650
subst 16646 16639 16616 16651 16644
subst 16621 16639 16631 16645 16652
subst 16621 16631 16623 16638 16653
subst 16621 16623 15773 16630 16654
refl 16617
law 16656
subst 16620 16616 15773 16655 16657
* 7737 15770
spec 7883 15770 7884
* 7886 15770
* 7888 15762
* 1 15762
= 16662 16663
refl 16661
law 16665
subst 16664 7886 7737 7891 16666
= 1 16662
spec 7898 15770 7905
subst 16668 16661 16610 16669 16666
subst 16615 16661 16659 16667 16670
subst 16615 16659 16617 16660 16671
subst 16615 16617 15774 16658 16672
refl 16611
law 16674
subst 16614 16610 15774 16673 16675
* 8336 15771
* 9685 1
* 5 7873
= 16678 16679
spec 85 583 8331
spec 16680 15771 16681
* 8382 15771
* 9628 15791
* 1 15791
= 16684 16685
refl 16683
law 16687
subst 16686 8382 8336 16519 16688
= 1 16684
spec 7903 1 7904
spec 9631 15771 16691
subst 16690 16683 16600 16692 16688
subst 16609 16683 16677 16689 16693
subst 16609 16677 16611 16682 16694
subst 16609 16611 15775 16676 16695
refl 16606
law 16697
subst 16608 16600 15775 16696 16698
+ 1 16603
= 16604 16700
= 16602 1
* 583 15768
* 1 16703
* 590 8309
* 5 16705
= 16706 59
= 16705 1
* 5 16255
= 9860 70
refl 16709
law 16711
subst 16710 16255 15776 16642 16712
* 7737 127
spec 7883 127 7884
* 7886 127
* 7888 435
= 16717 8248
refl 16716
law 16719
subst 16718 7886 7737 7891 16720
= 1 16717
spec 7898 127 7905
subst 16722 16716 16703 16723 16720
subst 16708 16716 16714 16721 16724
subst 16708 16714 16709 16715 16725
subst 16708 16709 15777 16713 16726
refl 16704
law 16728
subst 16707 16703 15777 16727 16729
* 8336 15768
spec 16680 15768 16681
* 8382 15768
* 9628 8309
= 16734 8310
refl 16733
law 16736
subst 16735 8382 8336 16519 16737
= 1 16734
spec 9631 15768 16691
subst 16739 16733 16599 16740 16737
subst 16702 16733 16731 16738 16741
subst 16702 16731 16704 16732 16742
subst 16702 16704 15778 16730 16743
refl 16601
law 16745
subst 16701 16599 15778 16744 16746
subst 16605 16606 16597 16699 16747
* 590 15848
+ 16602 7873
= 16749 16750
* 761 8
+ 7899 9678
= 16752 16753
all 16754
spec 74 583 3028
spec 16755 15769 16756
spec 16751 15772 16757
subst 16596 16601 16597 16748 16758
subst 16596 16597 15779 16598 16759
refl 16593
law 16761
subst 16595 16587 15779 16760 16762
+ 1 16590
= 16591 16764
= 16589 1
* 51 15769
* 51 15772
+ 16767 16768
* 51 9576
* 51 15792
+ 16770 16771
= 16772 1
+ 15769 16768
+ 9576 16771
= 16775 15848
spec 56 15772 3028
refl 16774
law 16778
subst 16776 16768 15772 16777 16779
+ 1 16771
= 16772 16781
spec 56 15769 3028
refl 16769
law 16784
subst 16782 16767 15769 16783 16785
subst 16773 16774 16575 16780 16786
* 51 15848
+ 16770 55
= 16788 16789
spec 16408 15769 16409
spec 16790 15772 16791
subst 16766 16769 16575 16787 16792
refl 16588
law 16794
subst 16765 16586 16575 16793 16795
subst 16592 16593 16580 16763 16796
spec 7923 16575 7924
subst 16579 16588 16580 16797 16798
subst 16579 16580 15781 16585 16799
* 7814 15144
* 7816 15151
= 16802 7921
= 15151 1
* 1 9642
+ 64 16805
* 16806 127
* 7734 435
= 16808 1
* 64 127
* 16805 127
+ 16810 16811
* 7733 435
+ 9842 16813
= 16814 1
+ 15769 16811
+ 9576 16813
= 16817 15848
= 16813 1
* 9642 127
* 1 16820
* 7732 435
* 5 16822
= 16823 59
= 16822 1
* 435 127
* 5 16826
* 17 16622
= 16828 70
spec 8383 127 8384
refl 16827
law 16831
subst 16829 16826 15770 16830 16832
spec 9646 127 9647
subst 16825 16827 15771 16833 16834
refl 16821
law 16836
subst 16824 16820 15771 16835 16837
* 7733 1
* 5 9644
= 16839 16840
spec 85 9642 8331
spec 16841 127 16842
subst 16819 16821 15772 16838 16843
refl 16816
law 16845
subst 16818 16811 15772 16844 16846
+ 1 16813
= 16814 16848
spec 16472 127 16473
refl 16812
law 16851
subst 16849 16810 15769 16850 16852
subst 16815 16816 16575 16847 16853
* 7734 1
+ 16470 16839
= 16855 16856
spec 16486 16805 16487
spec 16857 127 16858
subst 16809 16812 16575 16854 16859
= 15151 8248
= 15150 1
* 5 8249
= 7739 1
* 5 8248
+ 59 16865
= 7745 1
+ 64 16865
= 7749 16498
= 7744 1
* 64 435
spec 16472 435 16473
= 7766 8336
refl 1539
law 16874
subst 16873 59 64 16508 16875
= 1 7766
spec 84 435 16513
subst 16877 1539 16865 16878 16875
subst 16870 1539 16871 16876 16879
subst 16870 16871 16805 16872 16880
refl 16868
law 16882
subst 16869 16865 16805 16881 16883
+ 1 7744
= 7745 16885
refl 16866
law 16887
subst 16886 59 64 16508 16888
subst 16867 16868 16806 16884 16889
spec 7835 1 7836
spec 72 8248 16891
subst 16864 16866 16806 16890 16892
= 15150 70
= 973 1
* 8251 1
= 7955 1
+ 55 8378
= 7958 1
+ 1 8378
= 7961 8
refl 16900
law 16902
subst 16901 8378 8248 8385 16903
+ 1 7886
= 7958 16905
spec 56 1 3028
refl 16898
law 16908
subst 16906 55 1 16907 16909
subst 16899 16900 8249 16904 16910
spec 8444 1 8445
subst 16897 16898 8249 16911 16912
= 973 64
refl 14565
law 16915
subst 16914 634 8251 8298 16916
subst 16895 16896 8249 16913 16917
refl 15143
law 16919
subst 16894 14565 8249 16918 16920
subst 16862 16863 16806 16893 16921
subst 16861 15143 16806 16922 15500
subst 16804 16807 16575 16860 16923
refl 16801
law 16925
subst 16803 15144 16575 16924 16926
* 1 15151
= 15152 16928
refl 15145
law 16930
subst 16929 844 7814 15055 16931
subst 16574 16801 16576 16927 16932
subst 16574 16576 15781 16800 16933
refl 15149
law 16935
subst 16573 15145 15781 16934 16936
subst 15156 16145 15790 16571 16937
subst 15156 15790 15785 16144 16938
subst 15786 15149 15785 16939 16936
* 5 15762
* 1 16941
+ 16942 16424
+ 16805 16943
+ 64 16944
* 16945 4378
* 17 15793
* 5 16947
+ 16948 9603
+ 7733 16949
+ 3064 16950
+ 127 435
* 16951 16952
= 16953 1
+ 15758 15769
+ 16955 15817
+ 15801 9576
+ 16957 15822
= 16958 1
+ 16957 1
= 16960 15880
spec 16203 15769 16204
spec 16961 15817 16962
subst 16959 15827 15785 15878 16963
* 64 4378
* 16944 4378
+ 16965 16966
* 3064 16952
* 16950 16952
+ 16968 16969
= 16970 1
+ 16955 16966
+ 16957 16969
= 16973 16960
= 16969 1
+ 15761 15772
+ 16976 15892
+ 15803 15792
+ 16978 15897
= 16979 1
+ 16978 1
= 16981 15946
* 112 9577
* 17 16983
+ 16984 5
+ 16985 1
+ 16984 8
= 16986 16987
all 16988
spec 23 15761 3028
spec 16989 15772 16990
spec 16982 15892 16991
subst 16980 15909 15817 15944 16992
* 16805 4378
* 16943 4378
+ 16994 16995
* 7733 16952
* 16949 16952
+ 16997 16998
= 16999 1
+ 16976 16995
+ 16978 16998
= 17002 16981
= 16998 1
+ 15765 15775
+ 17005 15966
+ 15806 15796
+ 17007 15971
= 17008 1
+ 17007 1
= 17010 16014
* 435 15998
* 112 17012
* 17 17013
+ 17014 5
+ 17015 1
+ 17014 8
= 17016 17017
all 17018
spec 23 15765 3028
spec 17019 15775 17020
spec 17011 15966 17021
subst 17009 15990 15892 16012 17022
* 16942 4378
* 16424 4378
+ 17024 17025
* 16948 16952
* 9603 16952
+ 17027 17028
= 17029 1
+ 17005 17025
+ 17007 17028
= 17032 17010
= 17028 1
* 16424 127
+ 16430 17035
+ 16433 9843
= 17037 1
+ 15767 17035
+ 15809 9843
= 17040 15846
= 9843 1
* 1 16714
= 9854 59
= 9853 1
subst 17045 16709 15777 16713 16715
refl 17043
law 17047
subst 17044 16714 15777 17046 17048
spec 16461 127 16462
subst 17042 17043 15778 17049 17050
refl 17039
law 17052
subst 17041 17035 15778 17051 17053
+ 1 9843
= 17037 17055
refl 17036
law 17057
subst 17056 16430 15767 16464 17058
subst 17038 17039 15966 17054 17059
* 9603 128
+ 16433 16459
= 17061 17062
* 9606 8
* 9606 5
+ 17065 9877
= 17064 17066
all 17067
spec 74 16424 3028
spec 17068 112 17069
spec 17063 127 17070
subst 17034 17036 15966 17060 17071
refl 17031
law 17073
subst 17033 17025 15966 17072 17074
+ 1 17028
= 17029 17076
= 17027 1
* 16942 112
* 16942 127
+ 17079 17080
* 16948 127
* 16948 435
+ 17082 17083
= 17084 1
+ 15765 17080
+ 15806 17083
= 17087 15844
= 17083 1
* 16941 127
* 1 17090
* 16947 435
* 5 17092
= 17093 59
= 17092 1
* 15762 127
* 5 17096
* 15793 435
* 17 17098
= 17099 70
= 17098 1
* 435 15776
* 583 9577
= 17103 1
* 15770 583
* 15762 1
* 435 8382
= 17106 17107
spec 16635 435 16636
spec 17108 583 17109
* 16826 583
* 16622 590
= 17112 7768
refl 17111
law 17114
subst 17113 16826 15770 16830 17115
= 1 17112
* 16622 1
* 583 8378
= 17118 17119
spec 9632 127 9633
spec 17120 583 17121
subst 17117 17111 17102 17122 17115
subst 17104 17111 17105 17116 17123
subst 17104 17105 15773 17110 17124
* 435 16255
* 583 9859
= 17127 8382
refl 17126
law 17129
subst 17128 16255 15776 16642 17130
* 15793 1
* 583 7873
= 17132 17133
spec 9632 583 9633
spec 17134 127 17135
subst 17101 17126 17102 17131 17136
subst 17101 17102 15773 17125 17137
refl 17097
law 17139
subst 17100 17096 15773 17138 17140
* 16947 1
* 17 17132
= 17142 17143
spec 7762 15762 7763
spec 17144 127 17145
subst 17095 17097 15774 17141 17146
refl 17091
law 17148
subst 17094 17090 15774 17147 17149
* 16948 1
* 5 17142
= 17151 17152
spec 85 16941 8331
spec 17153 127 17154
subst 17089 17091 15775 17150 17155
refl 17086
law 17157
subst 17088 17080 15775 17156 17158
+ 1 17083
= 17084 17160
= 17082 1
* 16941 112
* 1 17163
* 16947 127
* 5 17165
= 17166 59
= 17165 1
* 15762 112
* 5 17169
* 15793 127
* 17 17171
= 17172 70
= 17171 1
* 435 8425
* 583 16447
= 17176 8382
refl 17175
law 17178
subst 17177 8425 8365 16450 17179
spec 17134 112 17135
subst 17174 17175 16236 17180 17181
subst 17174 16236 15763 16270 17182
refl 17170
law 17184
subst 17173 17169 15763 17183 17185
spec 17144 112 17145
subst 17168 17170 15764 17186 17187
refl 17164
law 17189
subst 17167 17163 15764 17188 17190
spec 17153 112 17154
subst 17162 17164 15765 17191 17192
refl 17081
law 17194
subst 17161 17079 15765 17193 17195
subst 17085 17086 17005 17159 17196
* 16948 128
+ 17082 17151
= 17198 17199
* 112 15998
* 17 17201
* 17202 8
* 17202 5
* 17202 1
+ 17204 17205
= 17203 17206
all 17207
spec 74 16942 3028
spec 17208 112 17209
spec 17200 127 17210
subst 17078 17081 17005 17197 17211
refl 17026
law 17213
subst 17077 17024 17005 17212 17214
subst 17030 17031 17006 17075 17215
* 16949 1
+ 17151 16459
= 17217 17218
+ 17202 5
* 17220 1
+ 17205 59
= 17221 17222
all 17223
spec 80 16942 3028
spec 17224 16424 17225
spec 17219 4378 17226
subst 17004 17026 17006 17216 17227
subst 17004 17006 15892 17023 17228
refl 17001
law 17230
subst 17003 16995 15892 17229 17231
+ 1 16998
= 16999 17233
= 16997 1
* 16805 112
+ 17236 16811
* 7733 127
+ 17238 16813
= 17239 1
+ 15761 16811
+ 15803 16813
= 17242 15837
refl 17241
law 17244
subst 17243 16811 15772 16844 17245
= 17239 16848
= 17238 1
* 1 16333
* 7732 127
* 5 17250
= 17251 59
= 17250 1
subst 17253 16327 15760 16332 16334
refl 17249
law 17255
subst 17252 16333 15760 17254 17256
spec 16841 112 16842
subst 17248 17249 15761 17257 17258
refl 17237
law 17260
subst 17247 17236 15761 17259 17261
subst 17240 17241 16976 17246 17262
* 7733 128
+ 17238 16839
= 17264 17265
* 11492 8
* 11492 5
* 11492 1
+ 17268 17269
= 17267 17270
all 17271
spec 74 16805 3028
spec 17272 112 17273
spec 17266 127 17274
subst 17235 17237 16976 17263 17275
refl 16996
law 17277
subst 17234 16994 16976 17276 17278
subst 17000 17001 16977 17232 17279
* 16950 1
+ 16839 17217
= 17281 17282
+ 11492 5
* 17284 1
+ 17269 59
= 17285 17286
all 17287
spec 80 16805 3028
spec 17288 16943 17289
spec 17283 4378 17290
subst 16975 16996 16977 17280 17291
subst 16975 16977 15817 16993 17292
refl 16972
law 17294
subst 16974 16966 15817 17293 17295
+ 1 16969
= 16970 17297
= 16968 1
+ 16429 16810
+ 16432 9842
= 17301 1
+ 15758 16810
+ 15801 9842
= 17304 15830
refl 17303
law 17306
subst 17305 16810 15769 16850 17307
+ 1 9842
= 17301 17309
refl 17300
law 17311
subst 17310 16429 15758 16474 17312
subst 17302 17303 16955 17308 17313
* 3064 128
+ 16432 16470
= 17315 17316
* 7750 8
* 7750 5
+ 17319 7756
= 17318 17320
all 17321
spec 74 64 3028
spec 17322 112 17323
spec 17317 127 17324
subst 17299 17300 16955 17314 17325
refl 16967
law 17327
subst 17298 16965 16955 17326 17328
subst 16971 16972 16956 17296 17329
* 16951 1
+ 16470 17281
= 17331 17332
spec 16486 16944 16487
spec 17333 4378 17334
subst 16954 16967 16956 17330 17335
subst 16954 16956 15785 16964 17336
* 16945 892
* 16951 1686
= 17339 17331
refl 17338
law 17341
subst 17340 892 4378 4390 17342
* 1 1686
= 15141 17344
= 15140 1
* 7738 8249
* 7741 7738
= 17348 1
+ 16806 16943
+ 7734 1
+ 7733 1
+ 3064 17352
= 17351 17353
+ 16482 1
+ 7750 8
= 17355 17356
all 17357
spec 23 64 3028
spec 17358 16805 17359
spec 17354 16943 17360
* 7737 8249
+ 16863 17362
* 7740 7738
+ 7739 17364
= 17365 1
+ 16806 17362
+ 7734 17364
= 17368 17351
= 17364 1
+ 16424 16942
+ 9603 1
+ 1 9603
= 17372 17373
spec 15 16424 3028
spec 17374 16942 17375
* 7737 8248
+ 16293 17377
* 7740 7737
+ 9913 17379
= 17380 1
+ 16424 17377
+ 9603 17379
= 17383 17372
= 17379 1
* 5 16663
* 5 15793
* 17 17387
= 17388 1
* 64 15762
spec 16472 15762 16473
* 59 15762
* 69 15793
* 1 15793
= 17393 17394
refl 17392
law 17396
subst 17395 59 64 16508 17397
= 1 17393
spec 84 15762 16513
subst 17399 17392 17386 17400 17397
subst 17389 17392 17390 17398 17401
subst 17389 17390 16942 17391 17402
* 583 8248
* 5 17404
* 590 7737
* 17 17406
= 17407 70
= 17406 1
* 1 16622
* 5 16624
= 17411 59
refl 17410
law 17413
subst 17412 16622 15762 16627 17414
* 8336 435
spec 16680 435 16681
* 8382 435
* 9628 583
= 17419 8336
refl 17418
law 17421
subst 17420 8382 8336 16519 17422
= 1 17419
spec 9631 435 16691
subst 17424 17418 17404 17425 17422
subst 17409 17418 17416 17423 17426
subst 17409 17416 17410 17417 17427
subst 17409 17410 16663 17415 17428
refl 17405
law 17430
subst 17408 17404 16663 17429 17431
spec 7883 8248 7884
subst 17385 17405 17386 17432 17433
subst 17385 17386 16942 17403 17434
refl 17382
law 17436
subst 17384 17377 16942 17435 17437
+ 1 17379
= 17380 17439
refl 17378
law 17441
subst 17440 16293 16424 16525 17442
subst 17381 17382 17371 17438 17443
* 7740 8
+ 9913 7881
= 17445 17446
* 9605 8
* 9605 5
+ 17449 9868
= 17448 17450
all 17451
spec 74 7737 3028
spec 17452 1 17453
spec 17447 8248 17454
subst 17370 17378 17371 17444 17455
subst 17370 17371 16943 17376 17456
refl 17367
law 17458
subst 17369 17362 16943 17457 17459
+ 1 17364
= 17365 17461
refl 17363
law 17463
subst 17462 16863 16806 16893 17464
subst 17366 17367 17350 17460 17465
spec 16537 8249 16543
subst 17349 17363 17350 17466 17467
subst 17349 17350 16945 17361 17468
* 7738 14565
* 7741 973
= 17471 16535
refl 17470
law 17473
subst 17472 14565 8249 16918 17474
* 1 973
= 15140 17476
refl 14566
law 17478
subst 17477 973 7738 16552 17479
subst 17346 17470 17347 17475 17480
subst 17346 17347 16945 17469 17481
refl 14567
law 17483
subst 17345 14566 16945 17482 17484
subst 15142 17338 16946 17343 17485
subst 15142 16946 15785 17337 17486
subst 15142 15785 15149 16940 17487
subst 15142 15149 9570 15757 17488
mp 14568 15139 17489
mp 14564 3028 17490
intro 17491
gen 17492
mp 9463 9464 17493
intro 17494
dne 17495
mp 14533 3028 17496
intro 17497
gen 17498
mp 9463 9464 17499
intro 17500
dne 17501
mp 14502 3028 17502
intro 17503
gen 17504
mp 9463 9464 17505
intro 17506
dne 17507
intro 17508
intro 17509
intro 17510
gen 17511
gen 17512
gen 17513
gen 17514
gen 17515
mp 1724 14477 17516
intro 17517
mp 1211 3028 3028
intro 17519
intro 17520
mp 1213 3028 17521
intro 17522
dne 17523
spec 1106 112 3028
mp 1034 17525 3028
intro 17526
mp 1108 17524 17527
= 14105 112
= 14106 127
* 6343 590
= 17531 435
* 16826 761
= 17533 583
* 16622 794
= 17535 1
= 1 590
= 4152 1122
imp 17538 89
all 17539
imp 17540 89
+ 1127 794
= 17 17542
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 17541 17547
imp 17548 89
imp 17549 89
imp 1118 17550
imp 17551 89
imp 17552 89
imp 247 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
= 5544 3583
imp 17562 89
all 17563
imp 17564 89
+ 3588 894
= 17 17566
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 17565 17571
imp 17572 89
imp 17573 89
imp 3580 17574
imp 17575 89
imp 17576 89
imp 247 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
= 736 3583
imp 17586 89
all 17587
imp 17588 89
+ 3588 112
= 17 17590
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 17589 17595
imp 17596 89
imp 17597 89
imp 3580 17598
imp 17599 89
imp 17600 89
imp 247 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
= 590 1
imp 17609 17610
imp 17585 17611
= 736 4573
imp 17613 89
all 17614
imp 17615 89
+ 4578 112
= 17 17617
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17616 17622
imp 17623 89
imp 17624 89
imp 4571 17625
imp 17626 89
imp 17627 89
imp 247 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 104
imp 4598 17637
all 17638
spec 1441 894 3028
spec 17639 583 17640
spec 17612 17 17641
mp 17561 17642 3028
mp 1147 17643 3028
refl 583
law 17645
subst 17537 583 17 17644 17646
* 8248 794
= 17648 112
= 1 583
= 3986 1159
imp 17651 89
all 17652
imp 17653 89
+ 1164 761
= 17 17655
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
imp 17654 17660
imp 17661 89
imp 17662 89
imp 1155 17663
imp 17664 89
imp 17665 89
imp 247 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
= 736 1122
imp 17675 89
all 17676
imp 17677 89
+ 1127 112
= 17 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 17678 17684
imp 17685 89
imp 17686 89
imp 1118 17687
imp 17688 89
imp 17689 89
imp 247 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
= 583 1
imp 17698 17699
imp 17561 17700
imp 17609 104
imp 3608 17702
all 17703
spec 1441 794 3028
spec 17704 435 17705
spec 17701 5 17706
mp 17674 17707 3028
mp 1184 17708 3028
refl 435
law 17710
subst 17650 435 5 17709 17711
* 70 794
= 17713 112
= 1 435
= 1097 1513
imp 17716 89
all 17717
imp 17718 89
+ 1518 590
= 17 17720
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 17719 17725
imp 17726 89
imp 17727 89
imp 1510 17728
imp 17729 89
imp 17730 89
imp 247 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
= 3986 1478
imp 17740 89
all 17741
imp 17742 89
+ 1483 761
= 17 17744
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
imp 17743 17749
imp 17750 89
imp 17751 89
imp 1475 17752
imp 17753 89
imp 17754 89
imp 247 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 11003 6342
imp 17763 17764
imp 10947 104
imp 1184 17766
all 17767
spec 1441 590 3028
spec 17768 127 17769
spec 17765 1 17770
mp 17739 17771 3028
= 633 8952
imp 17773 89
all 17774
imp 17775 89
+ 8957 127
= 17 17777
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
imp 17776 17782
imp 17783 89
imp 17784 89
imp 8951 17785
imp 17786 89
imp 17787 89
imp 247 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
+ 794 590
= 1109 17797
= 3783 9804
= 127 761
imp 17799 17800
= 4387 13
= 435 5
imp 17802 17803
all 17804
spec 46 112 3028
spec 17805 590 17806
spec 17801 794 17807
= 5967 1
+ 894 761
= 1 17810
refl 17797
law 17812
subst 17811 17797 894 3028 17813
subst 17809 894 17797 17814 3028
mp 17798 17808 17815
subst 17796 112 590 17816 3028
mp 6419 17772 17817
refl 127
law 17819
subst 17715 127 1 17818 17820
subst 17714 1 127 17821 3028
subst 17649 5 435 17712 17822
subst 17536 17 583 17647 17823
intro 17824
mp 1186 3028 3028
intro 17826
intro 17827
mp 1188 3028 17828
intro 17829
dne 17830
mp 1186 17825 17831
intro 17832
mp 999 3028 3028
intro 17834
intro 17835
mp 1188 3028 17836
intro 17837
dne 17838
mp 999 17833 17839
intro 17840
mp 1189 3028 3028
intro 17842
intro 17843
mp 1191 3028 17844
intro 17845
dne 17846
mp 1189 17841 17847
intro 17848
mp 1184 3028 3028
intro 17850
intro 17851
mp 1191 3028 17852
intro 17853
dne 17854
mp 1184 17849 17855
intro 17856
mp 1192 3028 3028
intro 17858
intro 17859
mp 1194 3028 17860
intro 17861
dne 17862
mp 1192 17857 17863
intro 17864
mp 1147 3028 3028
intro 17866
intro 17867
mp 1194 3028 17868
intro 17869
dne 17870
mp 1147 17865 17871
intro 17872
mp 1195 3028 3028
intro 17874
intro 17875
mp 1197 3028 17876
intro 17877
dne 17878
mp 1195 17873 17879
intro 17880
mp 1110 3028 3028
intro 17882
intro 17883
mp 1197 3028 17884
intro 17885
dne 17886
mp 1110 17881 17887
intro 17888
mp 1198 17889 3028
mp 17534 3028 17890
intro 17891
gen 17892
mp 1200 3028 17893
intro 17894
dne 17895
mp 17532 3028 17896
intro 17897
gen 17898
mp 1203 3028 17899
intro 17900
dne 17901
mp 17530 3028 17902
intro 17903
gen 17904
mp 1206 3028 17905
intro 17906
dne 17907
mp 17529 3028 17908
intro 17909
gen 17910
mp 1209 17528 17911
intro 17912
dne 17913
intro 17914
intro 17915
intro 17916
intro 17917
intro 17918
gen 17919
gen 17920
gen 17921
gen 17922
gen 17923
gen 17924
gen 17925
mp 1454 17518 17926
intro 17927
= 633 14387
imp 17929 89
all 17930
imp 17931 89
+ 14392 127
= 17 17933
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
imp 17932 17938
imp 17939 89
imp 17940 89
imp 14385 17941
imp 17942 89
imp 17943 89
imp 247 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 14412 104
imp 17952 17953
all 17954
all 17955
imp 1441 17956
all 17957
imp 1341 104
imp 1282 17959
all 17960
all 17961
ind 1441
spec 1343 5 3028
mp 1282 17964 3028
subst 4724 51 1 14373 17965
intro 17966
intro 17967
gen 17968
gen 17969
mp 17962 17963 17970
= 17 374
imp 17972 89
imp 999 17973
imp 17974 89
imp 17975 89
all 17976
= 169 903
imp 17978 89
all 17979
imp 17980 89
imp 17981 286
all 17982
all 17983
* 9145 5
s 17985
= 736 17986
imp 17987 89
all 17988
imp 17989 89
* 1 17986
+ 17991 112
= 17 17992
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
imp 17990 17997
imp 17998 89
imp 17999 89
imp 17984 18000
imp 18001 89
imp 18002 89
imp 247 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
= 5 642
imp 18012 89
imp 9522 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18011 18018
spec 1412 17 3028
spec 18019 5 18020
mp 17952 18021 3028
= 17 642
imp 18023 89
imp 9522 18024
imp 18025 89
imp 18026 89
all 18027
= 633 17986
imp 18029 89
all 18030
imp 18031 89
+ 17991 127
= 17 18033
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 18032 18038
imp 18039 89
imp 18040 89
imp 17984 18041
imp 18042 89
imp 18043 89
imp 247 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
= 736 4745
imp 18053 89
all 18054
imp 18055 89
+ 4750 112
= 17 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18056 18062
imp 18063 89
imp 18064 89
imp 4742 18065
imp 18066 89
imp 18067 89
imp 247 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
= 5 14565
imp 18077 89
imp 9461 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18076 18083
spec 1412 112 3028
spec 18084 5 18085
mp 18052 18086 3028
= 7317 1
mp 18023 3028 3028
intro 18089
intro 18090
mp 18025 3028 18091
intro 18092
dne 18093
subst 13034 17 642 18094 13036
= 7317 14565
imp 9461 4724
imp 930 18097
imp 6393 104
imp 1820 18099
all 18100
spec 18101 5 3028
spec 18098 1 18102
= 112 639
imp 18104 89
imp 965 18105
intro 5893
intro 18107
mp 18106 3028 18108
intro 18109
dne 18110
mp 965 18103 18111
mp 9522 3028 3028
intro 18113
intro 18114
mp 18025 3028 18115
intro 18116
dne 18117
mp 9522 18112 18118
refl 639
law 18120
subst 18096 5 1 18119 18121
subst 18088 642 17 18095 18122
mp 18104 3028 3028
intro 18124
intro 18125
mp 18106 3028 18126
intro 18127
dne 18128
subst 14104 639 17 18123 18129
mp 13020 3028 18130
intro 18131
gen 18132
mp 18028 18087 18133
intro 18134
dne 18135
mp 37 3028 18136
intro 18137
gen 18138
mp 17977 18022 18139
intro 18140
dne 18141
intro 18142
intro 18143
gen 18144
gen 18145
intro 18146
gen 18147
mp 17958 17971 18148
mp 1442 17928 18149
intro 18150
imp 17977 89
= 112 642
imp 18153 89
imp 9522 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
s 7317
= 7 18160
imp 18161 89
all 18162
imp 18163 89
* 1 18160
+ 18165 5
= 112 18166
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
imp 18164 18171
imp 18172 89
imp 18173 89
all 18174
= 435 259
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
imp 257 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
all 18185
spec 406 5 3028
spec 18186 1 18187
spec 404 112 18188
= 127 14565
imp 18190 89
imp 9461 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
spec 18194 1 3028
= 127 240
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 238 18202
imp 18203 89
= 583 259
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 257 18209
imp 18210 89
= 583 278
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 276 18216
imp 18217 89
imp 18211 18218
imp 969 18219
all 18220
all 18221
= 169 974
imp 18223 89
all 18224
imp 18225 89
+ 979 17
= 127 18227
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
imp 18226 18232
imp 18233 89
imp 18234 89
imp 18222 18235
imp 18236 89
imp 18237 89
imp 18204 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
spec 9520 17 3028
s 3063
= 232 18245
imp 18246 89
all 18247
imp 18248 89
* 1 18245
+ 18250 51
= 112 18251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 18249 18256
imp 18257 89
* 270 127
s 18259
= 269 18260
imp 18261 89
all 18262
imp 18263 89
* 1 18260
+ 18265 267
= 435 18266
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 18264 18271
imp 18272 89
imp 818 18273
imp 1372 18274
all 18275
all 18276
imp 18277 18174
imp 18278 89
imp 18279 89
imp 18258 18280
imp 18281 89
spec 18241 5 3028
mp 18258 3028 3028
= 7 455
imp 18285 89
all 18286
imp 18287 89
* 1 455
+ 18289 5
= 583 18290
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 18288 18295
imp 18296 89
+ 8952 1
* 12108 435
s 18299
= 18298 18300
imp 18301 89
all 18302
imp 18303 89
* 1 18300
+ 18305 2161
= 583 18306
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
imp 18304 18311
imp 18312 89
imp 18297 18313
imp 4253 18314
* 270 583
s 18316
= 269 18317
imp 18318 89
all 18319
imp 18320 89
* 1 18317
+ 18322 267
= 590 18323
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 18321 18328
imp 18329 89
imp 599 18330
imp 4739 18331
all 18332
spec 18333 5 3028
spec 18315 1 18334
= 2757 938
imp 18336 89
all 18337
imp 18338 89
= 736 5
imp 18340 89
all 18341
imp 18342 89
imp 4451 18343
imp 4643 18344
imp 108 13028
imp 12345 18346
all 18347
spec 125 6 3028
spec 18348 583 18349
spec 18345 844 18350
mp 1372 18351 3028
spec 102 583 3028
mp 18339 18352 18353
mp 14382 18335 18354
mp 818 18355 3028
intro 18356
intro 18357
gen 18358
gen 18359
mp 18277 3028 18360
mp 18173 18361 3028
intro 18362
mp 18279 18284 18363
intro 18364
mp 18282 18283 18365
intro 18366
mp 18243 18244 18367
intro 18368
mp 9522 3028 18369
+ 1377 1
* 1643 17
s 18372
= 18371 18373
imp 18374 89
all 18375
imp 18376 89
* 1 18373
+ 18378 1376
= 112 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 18377 18384
imp 18385 89
= 633 18373
imp 18387 89
all 18388
imp 18389 89
+ 18378 127
= 112 18391
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
imp 18390 18396
imp 18397 89
* 9145 112
s 18399
= 902 18400
imp 18401 89
all 18402
imp 18403 89
* 1 18400
+ 18405 435
= 127 18406
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
imp 18404 18411
imp 18412 89
= 7 18400
imp 18414 89
all 18415
imp 18416 89
+ 18405 5
= 127 18418
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
imp 18417 18423
imp 18424 89
imp 18425 14104
imp 18413 18426
* 4743 127
s 18428
= 169 18429
imp 18430 89
all 18431
imp 18432 89
* 1 18429
+ 18434 17
= 435 18435
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 18433 18440
imp 18441 89
= 7 18429
imp 18443 89
all 18444
imp 18445 89
+ 18434 5
= 435 18447
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
imp 18446 18452
imp 18453 89
imp 18454 104
imp 18442 18455
all 18456
= 169 455
imp 18458 89
all 18459
imp 18460 89
+ 18289 17
= 583 18462
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
imp 18461 18467
imp 18468 89
imp 18297 104
imp 18469 18470
all 18471
all 18472
= 590 533
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 531 18478
imp 18479 89
= 590 688
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 687 18485
imp 18486 89
imp 18487 104
imp 18480 18488
all 18489
all 18490
all 18491
spec 701 17 3028
spec 18492 5 18493
spec 18473 632 18494
spec 18457 112 18495
spec 18427 642 18496
mp 18398 18497 3028
= 902 634
imp 18499 89
all 18500
imp 18501 89
= 2456 844
imp 18503 89
all 18504
imp 18505 89
s 7319
= 7 18507
imp 18508 89
all 18509
imp 18510 89
* 1 18507
+ 18512 5
= 127 18513
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
imp 18511 18518
imp 18519 89
+ 974 1
= 18521 18400
imp 18522 89
all 18523
imp 18524 89
+ 18405 973
= 127 18526
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
imp 18525 18531
imp 18532 89
imp 18520 18533
imp 18506 18534
imp 14382 18274
all 18536
spec 18537 127 3028
spec 18535 1 18538
spec 92 632 3028
mp 18502 18539 18540
mp 18173 18541 3028
mp 18386 18498 18542
mp 18153 18370 18543
intro 18544
mp 18156 18197 18545
intro 18546
mp 18196 3028 18547
intro 18548
gen 18549
mp 18175 18189 18550
intro 18551
dne 18552
intro 18553
mp 1356 3028 3028
intro 18555
intro 18556
mp 1358 3028 18557
intro 18558
dne 18559
mp 1356 18554 18560
intro 18561
mp 851 3028 3028
intro 18563
intro 18564
mp 1358 3028 18565
intro 18566
dne 18567
mp 851 18562 18568
intro 18569
mp 1359 3028 3028
intro 18571
intro 18572
mp 1361 3028 18573
intro 18574
dne 18575
mp 1359 18570 18576
intro 18577
mp 247 3028 3028
intro 18579
intro 18580
mp 1361 3028 18581
intro 18582
dne 18583
mp 247 18578 18584
intro 18585
mp 1362 18586 3028
mp 18159 3028 18587
intro 18588
gen 18589
mp 1364 3028 18590
intro 18591
dne 18592
mp 18152 3028 18593
intro 18594
gen 18595
mp 1367 3028 18596
intro 18597
dne 18598
intro 18599
gen 18600
gen 18601
mp 1413 18151 18602
intro 18603
= 5 51
= 17 51
= 633 18245
imp 18607 89
all 18608
imp 18609 89
+ 18250 127
= 112 18611
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
imp 18610 18616
imp 18617 89
= 7 18245
imp 18619 89
all 18620
imp 18621 89
+ 18250 5
= 112 18623
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
imp 18622 18628
imp 18629 89
imp 18630 3036
imp 18618 18631
s 8424
= 169 18633
imp 18634 89
all 18635
imp 18636 89
* 1 18633
+ 18638 17
= 127 18639
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18637 18644
imp 18645 89
= 7 18633
imp 18647 89
all 18648
imp 18649 89
+ 18638 5
= 127 18651
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
imp 18650 18656
imp 18657 89
imp 18658 104
imp 18646 18659
all 18660
= 583 533
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 531 18666
imp 18667 89
= 583 688
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 687 18673
imp 18674 89
imp 18675 104
imp 18668 18676
all 18677
all 18678
all 18679
spec 701 5 3028
spec 18680 1 18681
spec 699 0 18682
spec 18661 17 18683
spec 18632 51 18684
mp 1329 18685 3028
mp 247 18686 3028
intro 18687
mp 1329 3028 3028
intro 18689
intro 18690
mp 1331 3028 18691
intro 18692
dne 18693
mp 1329 18688 18694
intro 18695
mp 289 3028 3028
intro 18697
intro 18698
mp 1331 3028 18699
intro 18700
dne 18701
mp 289 18696 18702
intro 18703
mp 1332 3028 3028
intro 18705
intro 18706
mp 1334 3028 18707
intro 18708
dne 18709
mp 1332 18704 18710
intro 18711
mp 1334 3028 18581
intro 18713
dne 18714
mp 247 18712 18715
intro 18716
mp 1335 18717 3028
mp 18606 3028 18718
intro 18719
gen 18720
mp 1337 3028 18721
intro 18722
dne 18723
mp 18605 3028 18724
intro 18725
gen 18726
mp 1340 3028 18727
intro 18728
dne 18729
intro 18730
gen 18731
mp 1344 18604 18732
intro 18733
imp 204 89
spec 630 1 3028
spec 629 5 18736
mp 18735 18737 3028
mp 186 3028 18738
intro 18739
dne 18740
intro 18741
gen 18742
gen 18743
mp 1317 18734 18744
intro 18745
imp 251 1231
= 2 17
imp 18748 89
all 18749
imp 18750 89
= 1233 435
imp 930 1291
imp 18753 89
imp 18754 89
imp 18752 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 18766 89
all 18767
imp 18768 89
imp 18751 18769
imp 18770 89
imp 18747 18771
imp 18772 89
* 55 51
= 18774 1
+ 0 5
= 18776 5
+ 0 17
= 18778 17
= 18774 5
= 736 0
imp 18781 89
all 18782
imp 18783 89
imp 18784 1231
= 2 112
imp 18786 89
all 18787
imp 18788 89
= 1233 583
imp 1070 1291
imp 18791 89
imp 18792 89
imp 18790 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18789 18807
imp 18808 89
imp 18785 18809
imp 18810 89
imp 18780 18811
imp 1402 18812
imp 301 18813
imp 1437 18814
imp 18779 18815
= 1233 112
= 633 0
imp 18818 89
all 18819
imp 18820 89
imp 18821 1231
= 2 127
imp 18823 89
all 18824
imp 18825 89
= 1233 590
imp 1796 1291
imp 18828 89
imp 18829 89
imp 18827 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18826 18844
imp 18845 89
imp 18822 18846
imp 18847 89
imp 1284 18848
imp 999 18849
imp 1282 18850
imp 13861 18851
imp 18817 18852
all 18853
+ 0 127
= 18855 127
= 902 0
imp 18857 89
all 18858
imp 18859 89
imp 18860 1231
= 2 435
imp 18862 89
all 18863
imp 18864 89
= 1233 761
imp 1503 1291
imp 18867 89
imp 18868 89
imp 18866 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18865 18883
imp 18884 89
imp 18861 18885
imp 18886 89
imp 1284 18887
imp 9522 18888
imp 1282 18889
imp 1258 18890
imp 18856 18891
all 18892
all 18893
= 2456 0
imp 18895 89
all 18896
imp 18897 89
imp 18898 1231
= 2 583
imp 18900 89
all 18901
imp 18902 89
= 1233 794
imp 2492 1291
imp 18905 89
imp 18906 89
imp 18904 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 18903 18921
imp 18922 89
imp 18899 18923
imp 18924 89
imp 1284 18925
imp 999 18926
imp 1282 18927
imp 930 18928
imp 18752 18929
all 18930
all 18931
all 18932
= 1097 0
imp 18934 89
all 18935
imp 18936 89
imp 18937 1102
= 2 590
imp 18939 89
all 18940
imp 18941 89
= 1233 894
imp 1282 1190
imp 18944 89
imp 18945 89
imp 1147 18946
imp 18947 89
imp 18948 89
imp 18943 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18942 18963
imp 18964 89
imp 18938 18965
imp 18966 89
imp 1096 18967
imp 999 18968
imp 1282 18969
imp 1070 18970
imp 18790 18971
all 18972
all 18973
all 18974
all 18975
spec 14051 0 14052
spec 18976 51 18977
spec 18933 5 18978
spec 18894 1 18979
spec 18854 51 18980
spec 18816 1 18981
spec 3 5 3028
mp 18777 18982 18983
mp 843 18984 3028
mp 301 18985 3028
mp 843 18986 3028
* 233 51
= 18988 1
= 18988 52
refl 18774
law 18991
subst 18990 55 1 16907 18992
subst 18989 52 1 8257 18993
mp 18775 18987 18994
mp 18773 3028 18995
intro 18996
gen 18997
mp 887 13792 18998
intro 18999
dne 19000
gen 19001
mp 1313 18746 19002
intro 19003
spec 181 583 3028
imp 2761 3990
imp 5406 19006
= 4152 17
imp 19008 89
all 19009
imp 19010 89
imp 108 4156
imp 19011 19012
all 19013
spec 125 844 3028
spec 19014 435 19015
spec 19007 583 19016
mp 1101 19017 3028
mp 1108 19018 17527
mp 13971 19005 19019
intro 19020
dne 19021
intro 19022
mp 1103 3028 19023
+ 761 583
= 19025 794
imp 6393 6438
imp 19027 89
imp 19028 89
imp 2516 19029
imp 19030 89
imp 19031 89
imp 2492 19032
imp 19033 89
imp 19034 89
imp 19026 19035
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
spec 1208 112 3028
+ 590 435
= 19048 761
= 1097 1478
imp 19050 89
all 19051
imp 19052 89
+ 1483 590
= 17 19054
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 19053 19059
imp 19060 89
imp 19061 89
imp 1475 19062
imp 19063 89
imp 19064 89
imp 247 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 15382 89
imp 9461 19074
imp 19075 89
imp 19076 89
imp 1538 19077
imp 19078 89
imp 19079 89
imp 19073 19080
imp 19081 89
imp 19082 89
imp 19049 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
spec 19044 17 3028
= 12674 590
= 2456 1513
imp 19094 89
all 19095
imp 19096 89
+ 1518 583
= 17 19098
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
imp 19097 19103
imp 19104 89
imp 19105 89
imp 1510 19106
imp 19107 89
imp 19108 89
imp 247 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 15375 89
imp 9522 19118
imp 19119 89
imp 19120 89
imp 1070 19121
imp 19122 89
imp 19123 89
imp 19117 19124
imp 19125 89
imp 19126 89
imp 19093 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
spec 19089 5 3028
spec 19130 1 3028
mp 1034 3028 3028
mp 1070 3028 3028
mp 1096 17834 3028
intro 19137
mp 1617 6577 19138
intro 19139
mp 1734 19136 19140
intro 19141
mp 1737 19135 19142
intro 19143
mp 1740 19134 19144
intro 19145
mp 19132 19133 19146
intro 19147
mp 19091 19092 19148
intro 19149
mp 19046 19047 19150
intro 19151
intro 19152
mp 1211 19024 19153
intro 19154
intro 19155
intro 19156
intro 19157
intro 19158
intro 19159
gen 19160
gen 19161
gen 19162
gen 19163
gen 19164
gen 19165
gen 19166
mp 1226 19004 19167
intro 19168
mp 891 3028 7140
spec 181 5 3028
imp 108 18343
imp 1731 19172
spec 18348 1 18349
spec 19173 5 19174
mp 186 19175 3028
mp 204 19176 3028
mp 13796 19171 19177
intro 19178
dne 19179
intro 19180
mp 1026 19170 19181
intro 19182
intro 19183
gen 19184
gen 19185
mp 1032 19169 19186
intro 19187
imp 1368 89
all 19189
imp 19190 89
imp 888 19191
all 19192
imp 1341 89
all 19194
imp 19195 89
ind 888
spec 19194 51 3028
mp 301 19198 3028
intro 19199
mp 19196 19197 19200
imp 14412 89
all 19202
imp 19203 89
spec 19202 58 3028
s 9465
+ 19206 1
= 19207 14387
imp 19208 89
all 19209
imp 19210 89
+ 14392 9465
= 17 19212
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 19211 19217
imp 19218 89
imp 19219 89
imp 14385 19220
imp 19221 89
imp 19222 89
imp 247 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 1402 19231
spec 884 5 3028
spec 19232 1 19233
mp 843 19234 3028
mp 882 19205 19235
intro 19236
mp 19204 3028 19237
intro 19238
gen 19239
mp 887 3028 19240
intro 19241
dne 19242
intro 19243
gen 19244
mp 19193 19201 19245
mp 889 19188 19246
intro 19247
* 634 127
s 19249
+ 19250 1
= 19251 14387
imp 19252 89
all 19253
imp 19254 89
+ 14392 19249
= 17 19256
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 19255 19261
imp 19262 89
imp 19263 89
imp 14385 19264
imp 19265 89
imp 19266 89
imp 247 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
* 844 435
s 19276
+ 19277 1
= 19278 17986
imp 19279 89
all 19280
imp 19281 89
+ 17991 19276
= 17 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19282 19288
imp 19289 89
imp 19290 89
imp 17984 19291
imp 19292 89
imp 19293 89
imp 247 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
= 7 452
imp 19303 89
all 19304
imp 19305 89
* 1 452
+ 19307 5
= 583 19308
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
imp 19306 19313
imp 19314 89
imp 19315 266
imp 17981 19316
all 19317
all 19318
imp 19319 89
imp 19290 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
all 19326
imp 599 266
imp 4739 19328
all 19329
all 19330
imp 19331 89
imp 18064 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
* 369 17
= 794 763
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 760 19346
imp 19347 89
imp 19348 266
imp 754 19349
all 19350
all 19351
imp 19352 89
imp 750 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
all 19359
imp 19360 89
all 19361
all 19362
spec 786 5 3028
spec 19363 1 19364
spec 784 369 19365
spec 19340 19341 19366
* 938 583
s 19368
+ 19369 1
= 19370 4745
imp 19371 89
all 19372
imp 19373 89
+ 4750 19368
= 17 19375
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
imp 19374 19380
imp 19381 89
imp 19382 89
imp 4742 19383
imp 19384 89
imp 19385 89
imp 247 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
* 903 590
s 19395
+ 19396 1
= 19397 3835
imp 19398 89
all 19399
imp 19400 89
+ 3840 19395
= 17 19402
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
imp 19401 19407
imp 19408 89
imp 19409 89
imp 3832 19410
imp 19411 89
imp 19412 89
imp 247 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
= 112 240
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
imp 238 19426
imp 19427 89
= 435 278
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
imp 276 19433
imp 19434 89
imp 18182 19435
imp 4739 19436
all 19437
all 19438
= 112 19375
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
imp 19374 19444
imp 19445 89
imp 19446 89
imp 19439 19447
imp 19448 89
imp 19449 89
imp 19428 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
spec 19419 5 3028
spec 19453 1 3028
= 232 18633
imp 19458 89
all 19459
imp 19460 89
+ 18638 51
= 127 19462
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
imp 19461 19467
imp 19468 89
= 302 844
imp 19470 89
all 19471
imp 19472 89
= 302 938
imp 19474 89
all 19475
imp 19476 89
* 51 127
s 19478
= 7 19479
imp 19480 89
all 19481
imp 19482 89
* 1 19479
+ 19484 5
= 435 19485
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
imp 19483 19490
imp 19491 89
imp 19492 18630
imp 19477 19493
spec 19318 0 3028
spec 19494 51 19495
spec 306 435 3028
mp 19473 19496 19497
mp 19469 19498 3028
mp 247 3028 19499
= 5 590
imp 19501 89
* 270 435
s 19503
= 269 19504
imp 19505 89
all 19506
imp 19507 89
* 1 19504
+ 19509 267
= 583 19510
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
imp 19508 19515
imp 19516 89
= 12917 903
imp 19518 89
all 19519
imp 19520 89
= 12109 1043
imp 19522 89
all 19523
imp 19524 89
* 12108 583
s 19526
= 7 19527
imp 19528 89
all 19529
imp 19530 89
* 1 19527
+ 19532 5
= 590 19533
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
imp 19531 19538
imp 19539 89
* 12108 127
s 19541
= 7 19542
imp 19543 89
all 19544
imp 19545 89
* 1 19542
+ 19547 5
= 435 19548
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
imp 19546 19553
imp 19554 89
imp 19540 19555
imp 19525 19556
imp 770 19315
imp 3829 19558
all 19559
spec 19560 6 3028
spec 19557 58 19561
= 12109 6
imp 19563 89
all 19564
imp 19565 89
imp 18343 19566
spec 175 6 3028
spec 19567 590 19568
mp 969 19569 3028
mp 19521 19562 19570
= 736 794
imp 19572 89
all 19573
imp 19574 89
* 369 583
s 19576
= 7 19577
imp 19578 89
all 19579
imp 19580 89
* 1 19577
+ 19582 5
= 590 19583
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
imp 19581 19588
imp 19589 89
= 18298 19527
imp 19591 89
all 19592
imp 19593 89
+ 19532 2161
= 590 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19594 19600
imp 19601 89
imp 19590 19602
imp 19575 19603
* 270 590
s 19605
= 269 19606
imp 19607 89
all 19608
imp 19609 89
* 1 19606
+ 19611 267
= 761 19612
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
imp 19610 19617
imp 19618 89
imp 770 19619
imp 898 19620
all 19621
spec 19622 5 3028
spec 19604 1 19623
mp 969 19624 3028
all 19560
imp 1917 804
all 19627
all 19628
= 736 1043
imp 19630 89
all 19631
imp 19632 89
imp 695 19590
imp 19633 19634
imp 19629 19635
* 168 794
s 19637
= 7 19638
imp 19639 89
all 19640
imp 19641 89
* 1 19638
+ 19643 5
= 894 19644
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
imp 19642 19649
imp 19650 89
imp 19651 770
imp 1583 19652
all 19653
all 19654
imp 19315 770
imp 3829 19656
imp 19655 19657
all 19658
* 168 894
s 19660
= 7 19661
imp 19662 89
all 19663
imp 19664 89
* 1 19661
+ 19666 5
= 1035 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19665 19672
imp 19673 89
imp 19674 803
imp 582 19675
all 19676
all 19677
imp 599 803
imp 811 19679
imp 19678 19680
all 19681
all 19682
* 168 1035
s 19684
= 7 19685
imp 19686 89
all 19687
imp 19688 89
* 1 19685
+ 19690 5
= 1156 19691
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19689 19696
imp 19697 89
= 894 592
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 589 19703
imp 19704 89
imp 19698 19705
imp 582 19706
all 19707
all 19708
= 761 714
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
imp 712 19714
imp 19715 89
imp 19716 19651
imp 811 19717
imp 19709 19718
all 19719
all 19720
all 19721
* 168 1156
s 19723
= 7 19724
imp 19725 89
all 19726
imp 19727 89
* 1 19724
+ 19729 5
= 1119 19730
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
imp 19728 19735
imp 19736 89
imp 19737 599
imp 582 19738
all 19739
all 19740
imp 818 19674
imp 811 19742
imp 19741 19743
all 19744
all 19745
all 19746
all 19747
= 1148 796
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
imp 793 19753
imp 19754 89
imp 19755 599
imp 582 19756
all 19757
all 19758
= 1156 592
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 589 19764
imp 19765 89
imp 818 19766
imp 811 19767
imp 19759 19768
all 19769
all 19770
all 19771
all 19772
all 19773
spec 827 435 3028
spec 19774 127 19775
spec 19748 112 19776
spec 19722 17 19777
spec 19683 938 19778
spec 19659 5 19779
spec 19636 1 19780
mp 19626 19781 3028
mp 17981 19782 3028
mp 266 19783 3028
mp 19315 19625 19784
mp 19517 19571 19785
intro 19786
= 25 761
imp 19788 89
all 19789
imp 19790 89
imp 4724 89
imp 19792 18343
imp 121 19793
spec 210 5 3028
spec 19794 590 19795
= 736 6
imp 19797 89
all 19798
imp 19799 89
imp 19800 121
spec 338 5 3028
spec 19801 590 19802
mp 17981 19803 3028
mp 19791 19796 19804
mp 19502 19805 3028
mp 969 19787 19806
mp 285 3028 19807
intro 19808
s 3049
+ 19810 1
s 6
* 19812 127
s 19813
= 19811 19814
imp 19815 89
all 19816
imp 19817 89
* 1 19814
+ 19819 3049
= 435 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 19818 19825
imp 19826 89
subst 6345 5 590 3028 6429
+ 1045 1
* 1921 127
s 19830
= 19829 19831
imp 19832 89
all 19833
imp 19834 89
* 1 19831
+ 19836 1044
= 435 19837
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
imp 19835 19842
imp 19843 89
= 7 14569
imp 19845 89
all 19846
imp 19847 89
* 1 14569
+ 19849 5
= 127 19850
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
imp 19848 19855
imp 19856 89
= 1097 14569
imp 19858 89
all 19859
imp 19860 89
+ 19849 590
= 127 19862
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
imp 19861 19867
imp 19868 89
= 3986 14595
imp 19870 89
all 19871
imp 19872 89
* 1 14595
+ 19874 761
= 435 19875
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
imp 19873 19880
imp 19881 89
= 7 14595
imp 19883 89
all 19884
imp 19885 89
+ 19874 5
= 435 19887
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
imp 19886 19892
imp 19893 89
imp 19894 17610
imp 19882 19895
= 169 10001
imp 19897 89
all 19898
imp 19899 89
* 1 10001
+ 19901 17
= 583 19902
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
imp 19900 19907
imp 19908 89
= 7 10001
imp 19910 89
all 19911
imp 19912 89
+ 19901 5
= 583 19914
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 19913 19919
imp 19920 89
imp 19921 104
imp 19909 19922
all 19923
= 169 19577
imp 19925 89
all 19926
imp 19927 89
+ 19582 17
= 590 19929
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 19928 19934
imp 19935 89
imp 19590 104
imp 19936 19937
all 19938
all 19939
= 761 533
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 531 19945
imp 19946 89
= 761 688
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
imp 687 19952
imp 19953 89
imp 19954 104
imp 19947 19955
all 19956
all 19957
all 19958
spec 701 112 3028
spec 19959 17 19960
spec 19940 590 19961
spec 19924 583 19962
spec 19896 1 19963
= 1097 8460
imp 19965 89
all 19966
imp 19967 89
* 1 8460
+ 19969 590
= 583 19970
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
imp 19968 19975
imp 19976 89
= 3986 903
imp 19978 89
all 19979
imp 19980 89
= 4152 1043
imp 19982 89
all 19983
imp 19984 89
= 7 8569
imp 19986 89
all 19987
imp 19988 89
* 1 8569
+ 19990 5
= 590 19991
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19989 19996
imp 19997 89
imp 19998 19894
imp 19985 19999
spec 19560 590 3028
spec 20000 583 20001
spec 92 938 3028
mp 19981 20002 20003
mp 19977 20004 3028
mp 19869 19964 20005
= 169 496
imp 20007 89
all 20008
imp 20009 89
* 1 496
+ 20011 17
= 435 20012
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20010 20017
imp 20018 89
subst 20019 5 590 3028 3028
mp 19857 20006 20020
subst 19844 583 1 20021 3028
subst 19827 590 5 19828 20022
mp 285 3028 20023
intro 20024
mp 19502 19809 20025
intro 20026
dne 20027
intro 20028
intro 20029
gen 20030
gen 20031
mp 17984 3028 20032
mp 19290 20033 3028
intro 20034
mp 19293 19500 20035
intro 20036
mp 19296 19457 20037
intro 20038
mp 19455 19456 20039
intro 20040
intro 20041
mp 19319 3028 3028
intro 20043
intro 20044
mp 19321 3028 20045
intro 20046
dne 20047
mp 19319 20042 20048
intro 20049
mp 19290 3028 3028
intro 20051
intro 20052
mp 19321 3028 20053
intro 20054
dne 20055
mp 19290 20050 20056
intro 20057
mp 19322 20058 3028
mp 19421 3028 20059
intro 20060
gen 20061
mp 19324 3028 20062
intro 20063
dne 20064
mp 19394 3028 20065
intro 20066
gen 20067
mp 19327 19367 20068
intro 20069
dne 20070
intro 20071
mp 750 3028 3028
intro 20073
intro 20074
mp 833 3028 20075
intro 20076
dne 20077
mp 750 20072 20078
intro 20079
mp 831 3028 3028
intro 20081
intro 20082
mp 833 3028 20083
intro 20084
dne 20085
mp 831 20080 20086
intro 20087
mp 834 3028 3028
intro 20089
intro 20090
mp 836 3028 20091
intro 20092
dne 20093
mp 834 20088 20094
intro 20095
mp 836 3028 18581
intro 20097
dne 20098
mp 247 20096 20099
intro 20100
mp 837 20101 3028
mp 19302 3028 20102
intro 20103
gen 20104
mp 839 3028 20105
intro 20106
dne 20107
mp 19275 3028 20108
intro 20109
gen 20110
mp 842 3028 20111
intro 20112
dne 20113
intro 20114
gen 20115
gen 20116
mp 885 19248 20117
intro 20118
* 369 590
s 20120
= 7 20121
imp 20122 89
all 20123
imp 20124 89
* 1 20121
+ 20126 5
= 761 20127
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 20125 20132
imp 20133 89
imp 20134 89
all 20135
imp 803 89
all 20137
imp 20138 89
= 894 259
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
imp 257 20144
imp 20145 89
imp 20146 89
all 20147
imp 20148 89
all 20149
spec 406 583 3028
spec 20150 435 20151
spec 20139 5 20152
= 169 20121
imp 20154 89
all 20155
imp 20156 89
+ 20126 17
= 761 20158
imp 20159 89
all 20160
imp 20161 89
imp 20162 89
imp 20157 20163
imp 20164 89
* 632 761
s 20166
= 7 20167
imp 20168 89
all 20169
imp 20170 89
* 1 20167
+ 20172 5
= 794 20173
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 20171 20178
imp 20179 89
* 632 583
s 20181
= 169 20182
imp 20183 89
all 20184
imp 20185 89
* 1 20182
+ 20187 17
= 590 20188
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
imp 20186 20193
imp 20194 89
= 7 20182
imp 20196 89
all 20197
imp 20198 89
+ 20187 5
= 590 20200
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
imp 20199 20205
imp 20206 89
imp 20207 104
imp 20195 20208
* 634 590
s 20210
= 169 20211
imp 20212 89
all 20213
imp 20214 89
* 1 20211
+ 20216 17
= 761 20217
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
imp 20215 20222
imp 20223 89
= 7 20211
imp 20225 89
all 20226
imp 20227 89
+ 20216 5
= 761 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20228 20234
imp 20235 89
imp 20236 104
imp 20224 20237
all 20238
* 369 761
s 20240
= 169 20241
imp 20242 89
all 20243
imp 20244 89
* 1 20241
+ 20246 17
= 794 20247
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
imp 20245 20252
imp 20253 89
= 7 20241
imp 20255 89
all 20256
imp 20257 89
+ 20246 5
= 794 20259
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
imp 20258 20264
imp 20265 89
imp 20266 104
imp 20254 20267
all 20268
all 20269
= 894 533
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
imp 531 20275
imp 20276 89
= 894 688
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
imp 687 20282
imp 20283 89
imp 20284 104
imp 20277 20285
all 20286
all 20287
all 20288
spec 701 435 3028
spec 20289 127 20290
spec 20270 17 20291
spec 20239 1 20292
spec 20209 5 20293
imp 20180 20207
imp 1577 20295
imp 754 19652
all 20297
spec 20298 17 3028
spec 20296 1 20299
mp 1911 20300 3028
mp 20134 20301 3028
mp 18297 20294 20302
mp 18469 20303 3028
subst 20180 1 5 20304 3028
mp 20165 3028 20305
intro 20306
gen 20307
mp 20136 20153 20308
intro 20309
dne 20310
intro 20311
intro 20312
intro 20313
gen 20314
gen 20315
gen 20316
gen 20317
gen 20318
gen 20319
gen 20320
mp 828 20119 20321
intro 20322
imp 434 354
imp 315 20324
all 20325
+ 435 17
+ 20327 1
= 20328 5
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
imp 20326 20333
imp 20334 89
imp 20335 89
imp 315 20336
imp 20337 89
imp 20338 89
all 20339
+ 1771 1
= 20341 5
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
imp 357 20346
imp 20347 89
imp 20348 89
imp 315 20349
imp 20350 89
imp 20351 89
all 20352
imp 20353 89
spec 367 113 3028
spec 20354 5 20355
imp 803 266
imp 1372 20357
all 20358
all 20359
imp 20360 89
imp 1425 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 770 721
imp 754 20370
all 20371
all 20372
imp 20373 89
all 20374
imp 5674 354
imp 315 20376
all 20377
imp 803 721
imp 1372 20379
all 20380
all 20381
imp 20382 89
all 20383
imp 20384 89
imp 2913 20385
imp 20378 20386
imp 315 20387
imp 19651 721
imp 582 20389
all 20390
all 20391
imp 20392 89
all 20393
imp 20394 89
imp 2761 20395
imp 357 20396
imp 315 20397
all 20398
= 1035 592
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 589 20404
imp 20405 89
imp 20406 721
imp 582 20407
all 20408
all 20409
imp 20410 89
all 20411
imp 20412 89
imp 4451 20413
imp 357 20414
imp 315 20415
all 20416
all 20417
spec 734 127 3028
spec 20418 112 20419
spec 20399 17 20420
spec 20388 1 20421
mp 315 20422 3028
mp 20326 20423 3028
= 2462 20327
imp 20425 89
all 20426
imp 20427 89
= 1104 1771
imp 20429 89
all 20430
imp 20431 89
imp 20345 2913
imp 20432 20433
= 2757 17
imp 20435 89
all 20436
imp 20437 89
imp 108 2761
imp 20438 20439
all 20440
spec 125 127 3028
spec 20441 8408 20442
spec 20434 1 20443
= 8408 8408
spec 20426 5 3028
refl 8408
law 20447
mp 20445 20446 20448
intro 20449
mp 20428 20444 20450
mp 20332 20451 3028
mp 2852 20424 20452
imp 19651 266
imp 969 20454
all 20455
all 20456
imp 20457 89
imp 13849 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
= 633 19206
imp 20467 89
all 20468
imp 20469 89
* 1 19206
+ 20471 127
= 5 20472
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
imp 20470 20477
imp 20478 89
= 127 19308
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
imp 19306 20484
imp 20485 89
= 112 19308
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
imp 19306 20491
imp 20492 89
imp 20486 20493
imp 1372 20494
all 20495
all 20496
imp 20497 89
imp 20479 20498
imp 20499 89
imp 20500 89
all 20501
imp 5674 487
imp 315 20503
all 20504
= 8 583
imp 20506 89
all 20507
imp 20508 89
imp 20509 568
imp 315 20510
all 20511
s 9468
= 169 20513
imp 20514 89
all 20515
imp 20516 89
* 1 20513
+ 20518 17
= 5 20519
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
imp 20517 20524
imp 20525 89
= 435 592
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
imp 589 20531
imp 20532 89
imp 20533 606
imp 969 20534
all 20535
all 20536
imp 20537 89
imp 20526 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
imp 350 20543
imp 20512 20544
imp 564 20545
imp 350 439
imp 315 20547
all 20548
= 5 18462
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
imp 18461 20554
imp 20555 89
= 583 763
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
imp 760 20561
imp 20562 89
= 112 763
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
imp 760 20568
imp 20569 89
imp 20563 20570
imp 582 20571
all 20572
all 20573
imp 20574 89
imp 20556 20575
imp 20576 89
imp 20577 89
all 20578
imp 20579 89
imp 434 20580
imp 20549 20581
imp 430 20582
all 20583
spec 622 1 3028
spec 621 5 20585
spec 20584 112 20586
spec 20546 17 20587
mp 311 20588 3028
mp 20505 20589 3028
= 20341 17
imp 20591 89
all 20592
imp 20593 89
= 113 1771
imp 20595 89
all 20596
imp 20597 89
= 128 10813
imp 20599 89
all 20600
imp 20601 89
+ 10813 1
= 20603 5
imp 20604 89
all 20605
imp 20606 89
imp 20607 706
imp 20602 20608
imp 108 2852
imp 5726 20610
all 20611
spec 125 17 3028
spec 20612 20327 20613
spec 20609 5 20614
+ 17 435
= 20616 20327
spec 20596 435 3028
spec 5319 435 5320
mp 20617 20618 20619
intro 20620
mp 20598 20615 20621
mp 20594 20622 3028
mp 117 20590 20623
= 2456 940
imp 20625 89
all 20626
imp 20627 89
+ 945 583
= 17 20629
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
imp 20628 20634
imp 20635 89
imp 19674 266
imp 934 20637
all 20638
all 20639
imp 20640 89
imp 20636 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
spec 20647 1 3028
imp 803 20493
imp 1372 20651
all 20652
all 20653
imp 20654 89
imp 20479 20655
imp 20656 89
spec 20461 17 3028
mp 20479 3028 3028
= 435 19583
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
imp 19581 20664
imp 20665 89
= 127 19583
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 19581 20671
imp 20672 89
imp 20666 20673
imp 4643 20674
= 435 763
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
imp 760 20680
imp 20681 89
imp 20563 20682
imp 934 20683
all 20684
spec 20685 5 3028
spec 20675 1 20686
mp 1372 20687 3028
* 369 794
s 20689
= 7 20690
imp 20691 89
all 20692
imp 20693 89
* 1 20690
+ 20695 5
= 894 20696
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
imp 20694 20701
imp 20702 89
imp 20703 20666
imp 4643 20704
imp 19674 20563
imp 934 20706
all 20707
spec 20708 5 3028
spec 20705 1 20709
mp 1372 20710 3028
mp 803 20711 3028
mp 20486 20688 20712
intro 20713
intro 20714
gen 20715
gen 20716
mp 20654 20659 20717
intro 20718
mp 20657 20658 20719
intro 20720
mp 20463 20650 20721
intro 20722
intro 20723
mp 20497 3028 3028
intro 20725
intro 20726
mp 20499 3028 20727
intro 20728
dne 20729
mp 20497 20724 20730
intro 20731
intro 20659
intro 20733
mp 20499 3028 20734
intro 20735
dne 20736
mp 20479 20732 20737
intro 20738
mp 20500 20739 3028
mp 20649 3028 20740
intro 20741
gen 20742
mp 20502 20624 20743
intro 20744
dne 20745
mp 20466 3028 20746
intro 20747
gen 20748
mp 20375 20453 20749
intro 20750
dne 20751
intro 20752
mp 20332 3028 3028
intro 20754
intro 20755
mp 20334 3028 20756
intro 20757
dne 20758
mp 20332 20753 20759
intro 20760
mp 20326 3028 3028
intro 20762
intro 20763
mp 20334 3028 20764
intro 20765
dne 20766
mp 20326 20761 20767
intro 20768
mp 20335 3028 3028
intro 20770
intro 20771
mp 20337 3028 20772
intro 20773
dne 20774
mp 20335 20769 20775
intro 20776
mp 315 3028 3028
intro 20778
intro 20779
mp 20337 3028 20780
intro 20781
dne 20782
mp 315 20777 20783
intro 20784
mp 20338 20785 3028
mp 20369 3028 20786
intro 20787
gen 20788
mp 20340 20356 20789
intro 20790
dne 20791
gen 20792
gen 20793
gen 20794
gen 20795
mp 787 20323 20796
intro 20797
imp 770 20493
imp 6819 20799
all 20800
all 20801
imp 20802 89
all 20803
imp 20804 89
imp 350 20805
all 20806
spec 20806 5 3028
spec 92 5 3028
mp 13801 20808 20809
intro 20810
= 169 632
imp 20812 89
all 20813
imp 20814 89
imp 20815 20799
all 20816
all 20817
imp 20818 89
all 20819
imp 20820 89
imp 494 20821
imp 20806 20822
all 20823
imp 251 722
all 20825
all 20826
imp 20827 89
all 20828
imp 20829 89
imp 18751 20830
ind 20806
= 0 259
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
imp 257 20837
imp 20838 89
imp 19315 20839
imp 251 20840
all 20841
all 20842
spec 20828 0 3028
imp 97 18343
imp 18784 20845
spec 18348 0 18349
spec 20846 5 20847
mp 251 20848 3028
spec 97 5 3028
mp 18751 20849 20850
mp 13796 19171 20851
intro 20852
dne 20853
intro 20854
intro 20855
gen 20856
gen 20857
mp 20843 20844 20858
intro 20859
intro 20860
mp 20831 20832 20861
mp 350 3028 3028
= 169 634
imp 20864 89
all 20865
imp 20866 89
imp 803 606
imp 20867 20868
all 20869
all 20870
imp 20871 89
all 20872
imp 20873 89
imp 19590 89
all 20875
imp 770 89
all 20877
imp 20878 89
= 794 259
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
imp 257 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
all 20889
spec 406 435 3028
spec 20890 127 20891
spec 20879 5 20892
imp 19651 20570
imp 848 20894
all 20895
all 20896
imp 20897 89
all 20898
imp 20899 89
* 632 435
s 20901
= 169 20902
imp 20903 89
all 20904
imp 20905 89
* 1 20902
+ 20907 17
= 5 20908
imp 20909 89
all 20910
imp 20911 89
imp 20912 89
imp 20906 20913
imp 20914 89
imp 20682 20570
imp 754 20916
all 20917
all 20918
imp 20919 89
imp 20915 20920
imp 20921 89
imp 20922 89
all 20923
= 302 435
imp 20925 89
all 20926
imp 20927 89
= 59 583
imp 20929 89
all 20930
imp 20931 89
imp 5674 20932
imp 315 20933
all 20934
* 634 583
s 20936
= 169 20937
imp 20938 89
all 20939
imp 20940 89
* 1 20937
+ 20942 17
= 5 20943
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
imp 20941 20948
imp 20949 89
= 583 796
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 793 20955
imp 20956 89
= 112 796
imp 20958 89
all 20959
imp 20960 89
imp 20961 89
imp 793 20962
imp 20963 89
imp 20957 20964
imp 1372 20965
all 20966
all 20967
imp 20968 89
imp 20950 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
imp 5674 20974
imp 20935 20975
imp 20928 20976
= 302 583
imp 20978 89
all 20979
imp 20980 89
= 59 590
imp 20982 89
all 20983
imp 20984 89
imp 350 20985
imp 315 20986
all 20987
= 5 20158
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
imp 20157 20993
imp 20994 89
= 590 19644
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 19642 21000
imp 21001 89
= 112 19644
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 19642 21007
imp 21008 89
imp 21002 21009
imp 582 21010
all 21011
all 21012
imp 21013 89
imp 20995 21014
imp 21015 89
imp 21016 89
all 21017
imp 21018 89
imp 20509 21019
imp 20988 21020
imp 20981 21021
all 21022
= 761 592
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
imp 589 21028
imp 21029 89
imp 21030 606
imp 582 21031
all 21032
all 21033
imp 21034 89
imp 578 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 350 21040
imp 571 21041
imp 564 21042
all 21043
all 21044
spec 622 5 3028
spec 21045 112 21046
spec 21023 17 21047
spec 20977 1 21048
mp 430 21049 3028
= 8 590
imp 21051 89
all 21052
imp 21053 89
imp 21054 20932
imp 315 21055
spec 21056 1 3028
mp 315 21057 3028
imp 2852 108
imp 5721 21059
spec 125 1 3028
spec 124 112 21061
spec 21060 435 21062
mp 434 21063 3028
mp 12614 21064 3028
mp 20509 21058 21065
intro 21066
intro 21067
gen 21068
mp 442 21050 21069
imp 4451 108
imp 19791 21071
spec 124 583 21061
spec 21072 112 21073
* 632 590
s 21075
= 7 21076
imp 21077 89
all 21078
imp 21079 89
* 1 21076
+ 21081 5
= 761 21082
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
imp 21080 21087
imp 21088 89
= 8 761
imp 21090 89
all 21091
imp 21092 89
imp 21089 21093
= 8 794
imp 21095 89
all 21096
imp 21097 89
imp 803 21098
all 21099
= 8 894
imp 21101 89
all 21102
imp 21103 89
imp 20146 21104
all 21105
all 21106
spec 627 583 3028
spec 21107 435 21108
spec 21100 17 21109
spec 21094 1 21110
mp 19590 21111 3028
mp 21054 21074 21112
mp 3387 21113 3028
mp 434 21070 21114
imp 19674 20964
imp 14382 21116
all 21117
all 21118
imp 21119 89
all 21120
imp 21121 89
spec 21120 1 3028
= 5 435
imp 21124 89
= 583 20259
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 20258 21130
imp 21131 89
= 127 20259
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 20258 21137
imp 21138 89
imp 21132 21139
imp 4497 21140
= 435 19644
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
imp 19642 21146
imp 21147 89
imp 21002 21148
imp 969 21149
all 21150
spec 21151 5 3028
spec 21141 1 21152
mp 754 21153 3028
* 369 894
s 21155
= 7 21156
imp 21157 89
all 21158
imp 21159 89
* 1 21156
+ 21161 5
= 1035 21162
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
imp 21160 21167
imp 21168 89
imp 21169 21132
imp 4497 21170
imp 19698 21002
imp 969 21172
all 21173
spec 21174 5 3028
spec 21171 1 21175
mp 754 21176 3028
mp 19651 21177 3028
mp 20682 21154 21178
intro 21179
spec 19794 435 19795
spec 19801 435 19802
mp 848 21182 3028
mp 11848 21181 21183
mp 21125 21184 3028
mp 754 21180 21185
mp 20570 3028 21186
intro 21187
* 6 761
s 21189
= 169 21190
imp 21191 89
all 21192
imp 21193 89
* 1 21190
+ 21195 17
= 127 21196
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
imp 21194 21201
imp 21202 89
subst 6345 5 435 3028 6429
* 844 794
s 21205
= 7 21206
imp 21207 89
all 21208
imp 21209 89
* 1 21206
+ 21211 5
= 894 21212
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
imp 21210 21217
imp 21218 89
* 938 761
s 21220
= 7 21221
imp 21222 89
all 21223
imp 21224 89
* 1 21221
+ 21226 5
= 127 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 21225 21232
imp 21233 89
= 633 21206
imp 21235 89
all 21236
imp 21237 89
+ 21211 127
= 894 21239
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
imp 21238 21244
imp 21245 89
* 938 894
s 21247
= 902 21248
imp 21249 89
all 21250
imp 21251 89
* 1 21248
+ 21253 435
= 1035 21254
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
imp 21252 21259
imp 21260 89
= 7 21248
imp 21262 89
all 21263
imp 21264 89
+ 21253 5
= 1035 21266
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
imp 21265 21271
imp 21272 89
imp 21273 14104
imp 21261 21274
* 903 1035
s 21276
= 169 21277
imp 21278 89
all 21279
imp 21280 89
* 1 21277
+ 21282 17
= 1156 21283
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 21281 21288
imp 21289 89
= 7 21277
imp 21291 89
all 21292
imp 21293 89
+ 21282 5
= 1156 21295
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
imp 21294 21300
imp 21301 89
imp 21302 104
imp 21290 21303
all 21304
* 369 1156
s 21306
= 169 21307
imp 21308 89
all 21309
imp 21310 89
* 1 21307
+ 21312 17
= 1119 21313
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
imp 21311 21318
imp 21319 89
= 7 21307
imp 21321 89
all 21322
imp 21323 89
+ 21312 5
= 1119 21325
imp 21326 89
all 21327
imp 21328 89
imp 21329 89
imp 21324 21330
imp 21331 89
imp 21332 104
imp 21320 21333
all 21334
all 21335
= 1148 533
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
imp 531 21341
imp 21342 89
= 1148 688
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 687 21348
imp 21349 89
imp 21350 104
imp 21343 21351
all 21352
all 21353
all 21354
spec 701 794 3028
spec 21355 761 21356
spec 21336 435 21357
spec 21305 112 21358
spec 21275 1 21359
mp 21246 21360 3028
mp 21219 21361 3028
subst 21234 112 1 21362 3028
intro 21363
* 6 894
s 21365
= 169 21366
imp 21367 89
all 21368
imp 21369 89
* 1 21366
+ 21371 17
= 1035 21372
imp 21373 89
all 21374
imp 21375 89
imp 21376 89
imp 21370 21377
imp 21378 89
subst 17650 435 5 21204 17711
subst 21379 5 435 21380 3028
mp 21219 21364 21381
subst 21203 435 5 21204 21382
mp 20570 3028 21383
intro 21384
mp 21125 21188 21385
intro 21386
dne 21387
intro 21388
intro 21389
gen 21390
gen 21391
mp 20897 21123 21392
intro 21393
intro 21394
mp 20919 3028 3028
intro 21396
intro 21397
mp 20921 3028 21398
intro 21399
dne 21400
mp 20919 21395 21401
intro 21402
mp 20915 3028 3028
intro 21404
intro 21405
mp 20921 3028 21406
intro 21407
dne 21408
mp 20915 21403 21409
intro 21410
mp 20922 21411 3028
mp 21122 3028 21412
intro 21413
gen 21414
mp 20924 21115 21415
intro 21416
dne 21417
mp 20900 3028 21418
intro 21419
gen 21420
mp 20876 20893 21421
intro 21422
dne 21423
mp 20874 3028 21424
intro 21425
gen 21426
mp 20804 20863 21427
intro 21428
dne 21429
intro 21430
= 25 168
imp 21432 89
all 21433
imp 21434 89
imp 186 108
imp 21435 21436
spec 124 193 21061
spec 21437 17 21438
spec 102 1 3028
mp 102 21439 21440
mp 494 21441 3028
mp 350 21431 21442
intro 21443
intro 21444
gen 21445
mp 20824 20862 21446
mp 20807 20811 21447
intro 21448
intro 21449
intro 21450
gen 21451
gen 21452
gen 21453
gen 21454
mp 735 20798 21455
intro 21456
+ 541 5
= 21458 435
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 687 21463
imp 21464 89
+ 541 17
= 21466 435
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 531 21471
imp 21472 89
= 736 20902
imp 21474 89
all 21475
imp 21476 89
* 20902 1
+ 21478 112
= 21479 583
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
imp 21477 21484
imp 21485 89
= 7 20902
imp 21487 89
all 21488
imp 21489 89
+ 21478 5
= 21491 583
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
imp 21490 21496
imp 21497 89
imp 21498 4724
imp 21486 21499
* 20937 1
+ 21501 17
= 21502 590
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
imp 20941 21507
imp 21508 89
= 7 20937
imp 21510 89
all 21511
imp 21512 89
+ 21501 5
= 21514 590
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 21513 21519
imp 21520 89
imp 21521 104
imp 21509 21522
all 21523
= 658 761
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
imp 657 21529
imp 21530 89
= 375 761
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
imp 373 21536
imp 21537 89
imp 21538 104
imp 21531 21539
all 21540
all 21541
spec 677 127 3028
spec 21542 252 21543
spec 21524 5 21544
spec 21500 1 21545
+ 20907 5
= 583 21547
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
imp 21490 21552
imp 21553 89
imp 21554 21498
* 585 1
+ 21556 5
= 21557 590
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 589 21562
imp 21563 89
imp 599 21564
all 21565
= 761 259
imp 21567 89
all 21568
imp 21569 89
imp 21570 89
imp 257 21571
imp 21572 89
= 389 761
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
imp 257 21578
imp 21579 89
imp 21573 21580
all 21581
all 21582
spec 682 127 3028
spec 21583 112 21584
spec 21566 17 21585
spec 21555 5 21586
mp 540 21587 3028
mp 21473 21546 21588
spec 21555 1 21586
mp 695 21590 3028
mp 21465 21589 21591
intro 21592
intro 21593
gen 21594
gen 21595
gen 21596
gen 21597
gen 21598
mp 702 21457 21599
intro 21600
mp 257 3028 3028
intro 21602
intro 21603
mp 265 3028 21604
intro 21605
dne 21606
mp 257 3028 21607
mp 263 3028 3028
intro 21609
intro 21610
mp 265 3028 21611
intro 21612
dne 21613
spec 21468 1 3028
* 499 5
+ 21616 17
= 21617 1
subst 17715 127 259 3028 17820
= 21617 42
= 541 532
spec 66 253 3028
spec 21621 1 21622
refl 389
law 21624
subst 21620 388 258 21623 21625
subst 21618 259 127 21619 21626
mp 390 21615 21627
intro 21628
mp 21470 3028 21629
intro 21630
gen 21631
mp 262 21614 21632
intro 21633
dne 21634
mp 393 21608 21635
intro 21636
intro 21637
gen 21638
gen 21639
gen 21640
gen 21641
mp 683 21601 21642
intro 21643
imp 644 89
all 21645
+ 639 17
= 640 21647
= 3783 5318
imp 21649 14082
spec 17805 17 17806
spec 21650 639 21651
+ 7317 127
= 21653 1
+ 14565 112
+ 7317 112
= 21655 21656
imp 350 4724
imp 121 21658
spec 214 5 3028
spec 21659 1 21660
= 736 634
imp 21662 89
all 21663
imp 21664 89
+ 1376 112
= 21666 583
+ 14565 127
= 21668 583
imp 21669 204
imp 21667 21670
imp 12672 21671
+ 973 127
= 21673 590
+ 15502 435
= 21675 590
imp 21676 204
imp 21674 21677
imp 12773 21678
all 21679
= 2456 903
imp 21681 89
all 21682
imp 21683 89
+ 939 435
= 21685 761
+ 15347 17
= 21687 761
imp 21688 204
imp 21686 21689
imp 21684 21690
all 21691
all 21692
+ 904 112
= 21694 794
* 903 1
+ 21696 17
= 21697 794
imp 21698 204
imp 21695 21699
imp 13395 21700
all 21701
all 21702
all 21703
= 640 894
= 643 894
imp 21706 204
imp 21705 21707
imp 638 21708
all 21709
all 21710
all 21711
all 21712
spec 652 435 3028
spec 21713 127 21714
spec 21704 17 21715
spec 21693 112 21716
spec 21680 1 21717
spec 21672 5 21718
mp 21665 21719 3028
mp 644 21720 3028
mp 641 21721 3028
mp 108 21661 21722
= 21653 583
= 21655 583
imp 21725 350
imp 21724 21726
imp 9155 21727
+ 973 435
= 21729 590
+ 15502 127
= 21731 590
imp 21732 204
imp 21730 21733
imp 13222 21734
all 21735
+ 939 583
= 21737 761
imp 21738 21689
imp 13293 21739
all 21740
all 21741
spec 21704 112 21715
spec 21742 17 21743
spec 21736 5 21744
spec 21728 1 21745
mp 638 21746 3028
mp 641 21747 3028
mp 644 21748 3028
mp 204 21723 21749
subst 6345 5 1 21750 6429
subst 6433 1 5 21751 6545
refl 21647
law 21753
subst 21657 5 1 21752 21754
= 1 21666
refl 643
law 21757
subst 21756 643 435 3028 21758
subst 17699 643 21647 21755 21759
subst 21654 435 21647 21760 3028
mp 21648 21652 21761
mp 13020 3028 21762
intro 21763
gen 21764
mp 21646 3028 21765
intro 21766
dne 21767
mp 37 3028 21768
intro 21769
gen 21770
mp 661 3028 21771
intro 21772
dne 21773
intro 21774
mp 669 3028 3028
intro 21776
intro 21777
mp 671 3028 21778
intro 21779
dne 21780
mp 669 21775 21781
intro 21782
mp 373 3028 3028
intro 21784
intro 21785
mp 671 3028 21786
intro 21787
dne 21788
mp 373 21783 21789
intro 21790
mp 672 21791 3028
intro 21792
mp 662 3028 3028
intro 21794
intro 21795
mp 664 3028 21796
intro 21797
dne 21798
mp 662 21793 21799
intro 21800
mp 657 3028 3028
intro 21802
intro 21803
mp 664 3028 21804
intro 21805
dne 21806
mp 657 21801 21807
intro 21808
mp 665 21809 3028
intro 21810
intro 21811
gen 21812
gen 21813
gen 21814
gen 21815
mp 678 21644 21816
intro 21817
s 21653
+ 21819 1
= 21820 21653
imp 21821 89
all 21822
imp 21823 89
spec 181 640 3028
+ 21666 1
= 21826 21653
imp 21827 89
all 21828
imp 21829 89
= 21820 21666
imp 21831 89
all 21832
imp 21833 89
+ 7319 435
s 21835
+ 21836 1
+ 15157 127
= 21837 21838
imp 21839 89
all 21840
imp 21841 89
+ 21838 1
= 21843 5
imp 21844 89
all 21845
imp 21846 89
= 21837 5
imp 21848 89
all 21849
imp 21850 89
imp 21847 21851
imp 21842 21852
* 938 127
+ 21854 583
s 21855
+ 21856 1
= 21857 17
imp 21858 89
all 21859
imp 21860 89
= 21857 5
imp 21862 89
all 21863
imp 21864 89
imp 108 21865
imp 21861 21866
all 21867
s 640
spec 125 21869 3028
spec 21868 643 21870
spec 21853 640 21871
+ 7317 634
+ 21873 1
= 21874 21666
imp 21875 89
all 21876
imp 21877 89
= 21820 21873
imp 21879 89
all 21880
imp 21881 89
+ 7319 844
= 21837 21883
imp 21884 89
all 21885
imp 21886 89
+ 21883 1
= 21888 5
imp 21889 89
all 21890
imp 21891 89
imp 21892 21851
imp 21887 21893
+ 639 632
spec 21868 21895 21870
spec 21894 643 21896
+ 7317 632
+ 21898 1
= 21899 21873
imp 21900 89
all 21901
imp 21902 89
= 21820 21898
imp 21904 89
all 21905
imp 21906 89
+ 7319 634
= 21837 21908
imp 21909 89
all 21910
imp 21911 89
+ 21908 1
= 21913 5
imp 21914 89
all 21915
imp 21916 89
imp 21917 21851
imp 21912 21918
+ 639 369
spec 21868 21920 21870
spec 21919 21895 21921
= 21869 21920
= 21819 1
imp 21924 21851
spec 110 21869 3028
spec 21925 21920 21926
= 1 21898
addS 639 112
law 21929
refl 21920
law 21931
subst 21928 21920 21869 21930 21932
mp 21923 21927 21933
mp 21907 21922 21934
+ 7317 1
= 21936 7317
imp 21937 89
all 21938
imp 21939 89
+ 7319 1
= 21941 7319
imp 21942 89
all 21943
imp 21944 89
+ 7319 5
= 21913 21946
imp 21947 89
all 21948
imp 21949 89
imp 5669 21950
imp 21945 21951
+ 21854 1
= 21953 21854
imp 21954 89
all 21955
imp 21956 89
+ 21854 17
+ 21958 1
+ 21854 5
= 21959 21960
imp 21961 89
all 21962
imp 21963 89
imp 108 21964
imp 21957 21965
all 21966
+ 8459 1
= 21968 112
imp 21969 89
all 21970
imp 21971 89
+ 8459 17
+ 21973 1
= 21974 135
imp 21975 89
all 21976
imp 21977 89
imp 108 21978
imp 21972 21979
all 21980
all 21981
spec 144 639 3028
spec 21982 639 21983
spec 21967 369 21984
spec 21952 632 21985
spec 92 639 3028
mp 21940 21986 21987
mp 638 21988 3028
mp 21903 21935 21989
mp 21882 21897 21990
+ 1376 1
= 21992 21666
imp 21993 89
all 21994
imp 21995 89
= 21874 1376
imp 21997 89
all 21998
imp 21999 89
= 21888 15157
imp 22001 89
all 22002
imp 22003 89
+ 15157 1
= 22005 5
imp 22006 89
all 22007
imp 22008 89
imp 22009 21892
imp 22004 22010
+ 21854 938
+ 22012 1
= 22013 17
imp 22014 89
all 22015
imp 22016 89
= 22013 5
imp 22018 89
all 22019
imp 22020 89
imp 108 22021
imp 22017 22022
all 22023
spec 125 21895 3028
spec 22024 642 22025
spec 22011 643 22026
* 634 168
+ 22028 1
= 22029 1376
imp 22030 89
all 22031
imp 22032 89
= 21874 22028
imp 22034 89
all 22035
imp 22036 89
* 844 369
= 21888 22038
imp 22039 89
all 22040
imp 22041 89
+ 22038 1
= 22043 5
imp 22044 89
all 22045
imp 22046 89
imp 22047 21892
imp 22042 22048
* 632 6
spec 22024 22050 22025
spec 22049 642 22051
= 21895 22050
= 21873 1
imp 22054 21892
spec 110 21895 3028
spec 22055 22050 22056
= 1 22028
mulS 632 5
law 22059
refl 22050
law 22061
subst 22058 22050 21895 22060 22062
mp 22053 22057 22063
mp 22037 22052 22064
= 22043 973
imp 22066 89
all 22067
imp 22068 89
imp 18343 22069
imp 18506 22070
= 1097 938
imp 22072 89
all 22073
imp 22074 89
+ 9570 1
= 22076 939
imp 22077 89
all 22078
imp 22079 89
imp 108 22080
imp 22075 22081
all 22082
* 903 17
+ 22084 1
= 22085 148
imp 22086 89
all 22087
imp 22088 89
imp 108 22089
imp 4258 22090
all 22091
all 22092
spec 157 632 3028
spec 22093 632 22094
spec 22083 6 22095
spec 22071 1 22096
mp 18502 22097 18540
mp 186 22098 3028
mp 22033 22065 22099
mp 22000 22027 22100
= 643 643
spec 21994 17 3028
mp 22102 22103 21758
intro 22104
mp 21996 22101 22105
mp 21878 21991 22106
mp 21834 21872 22107
= 643 640
= 21666 1
imp 22110 21847
spec 110 643 3028
spec 22111 640 22112
= 1 21653
refl 640
law 22115
subst 22114 640 435 3028 22116
subst 22110 435 640 22117 3028
mp 22109 22113 22118
mp 21830 22108 22119
mp 21824 21825 22120
intro 22121
mp 186 22122 18738
intro 22123
dne 22124
intro 22125
intro 22126
intro 22127
gen 22128
gen 22129
gen 22130
gen 22131
gen 22132
gen 22133
mp 653 21818 22134
intro 22135
imp 6433 89
spec 210 1 3028
spec 209 5 22138
mp 204 22139 7102
imp 4724 121
spec 110 5 3028
spec 22141 1 22142
subst 6433 1 5 3028 6545
mp 104 22143 22144
mp 108 3028 22145
intro 22146
mp 22137 22140 22147
intro 22148
gen 22149
gen 22150
mp 631 22136 22151
intro 22152
+ 5 258
= 22154 127
spec 5719 258 3028
* 5 499
+ 17 22157
= 22158 1
spec 3059 258 3060
subst 22159 259 127 21619 22160
mp 22155 22156 22161
intro 22162
mp 5721 3028 22163
intro 22164
gen 22165
mp 262 21614 22166
intro 22167
dne 22168
intro 22169
gen 22170
gen 22171
gen 22172
gen 22173
mp 628 22153 22174
intro 22175
* 6 435
s 22177
* 22178 1
* 20902 17
s 22180
= 22179 22181
imp 22182 89
all 22183
imp 22184 89
imp 2655 22185
all 22186
imp 22187 89
all 22188
imp 204 439
imp 315 22190
all 22191
* 6 583
s 22193
* 22194 1
* 19577 17
s 22196
= 22195 22197
imp 22198 89
all 22199
imp 22200 89
imp 494 22201
all 22202
imp 22203 89
all 22204
imp 22205 89
imp 22192 22206
imp 430 22207
spec 513 17 3028
spec 22208 5 22209
mp 564 22210 3028
mp 571 22211 3028
+ 20907 112
= 5 22213
imp 22214 89
all 22215
imp 22216 89
imp 22217 89
imp 21477 22218
imp 22219 89
imp 770 20570
imp 754 22221
all 22222
all 22223
imp 22224 89
imp 22220 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
s 21616
* 498 435
+ 22232 17
* 22231 22233
+ 435 22234
= 22235 533
imp 22236 89
all 22237
imp 22238 89
imp 22239 89
imp 531 22240
imp 22241 89
* 20937 112
s 22243
* 20936 590
+ 22245 127
* 22244 22246
+ 590 22247
= 22248 592
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
imp 589 22253
imp 22254 89
imp 599 22255
imp 582 22256
all 22257
all 22258
imp 22259 89
imp 22242 22260
imp 22261 89
s 388
* 252 127
+ 22264 5
* 22263 22265
+ 127 22266
spec 22228 22267 3028
= 25 498
imp 22269 89
all 22270
imp 22271 89
imp 121 19800
spec 175 5 3028
spec 22273 252 22274
= 128 498
imp 22276 89
all 22277
imp 22278 89
imp 2852 121
imp 12583 22280
imp 108 706
imp 6824 22282
all 22283
spec 125 5 3028
spec 22284 112 22285
spec 22281 252 22286
mp 12350 22287 3028
+ 19478 1
= 22289 498
imp 22290 89
all 22291
imp 22292 89
= 128 19478
imp 22294 89
all 22295
imp 22296 89
* 51 435
= 2462 22298
imp 22299 89
all 22300
imp 22301 89
+ 22298 1
= 22303 5
imp 22304 89
all 22305
imp 22306 89
imp 22307 2852
imp 22302 22308
= 1104 17
imp 22310 89
all 22311
imp 22312 89
imp 108 2913
imp 22313 22314
all 22315
spec 125 112 3028
spec 22316 8424 22317
spec 22309 252 22318
= 112 8424
imp 14104 2852
spec 110 112 3028
spec 22321 8424 22322
= 1 19478
spec 56 112 3028
refl 8424
law 22326
subst 22324 8424 112 22325 22327
mp 22320 22323 22328
mp 22297 22319 22329
= 22303 639
imp 22331 89
all 22332
imp 22333 89
imp 2852 22334
imp 14432 22335
= 302 634
imp 22337 89
all 22338
imp 22339 89
+ 3063 1
= 22341 1376
imp 22342 89
all 22343
imp 22344 89
imp 108 22345
imp 22340 22346
all 22347
= 22341 148
imp 22349 89
all 22350
imp 22351 89
imp 108 22352
imp 564 22353
all 22354
all 22355
spec 157 51 3028
spec 22356 168 22357
spec 22348 112 22358
spec 22336 112 22359
mp 14428 22360 5069
spec 92 112 3028
mp 13506 22361 22362
mp 22293 22330 22363
mp 22279 22288 22364
mp 22272 22275 22365
mp 531 3028 22366
* 1 22265
+ 22368 127
* 22369 253
+ 22370 5
= 22267 22371
spec 22237 22369 3028
s 541
* 22374 22233
+ 435 22375
* 1 22233
+ 22377 435
* 22378 499
+ 22379 17
= 22376 22380
s 21478
* 20901 583
+ 22383 5
* 22382 22384
+ 583 22385
* 1 22384
+ 22387 583
* 22388 20902
+ 22389 5
= 22386 22390
all 22391
s 21501
* 20936 17
+ 22394 5
* 22393 22395
+ 17 22396
* 1 22395
+ 22398 17
* 22399 20937
+ 22400 5
= 22397 22401
all 22402
all 22403
spec 526 252 3028
spec 22404 127 22405
spec 22392 5 22406
spec 22381 1 22407
mp 22372 22373 22408
intro 22409
mp 22239 22367 22410
intro 22411
mp 22242 3028 22412
= 21556 22247
imp 22414 89
all 22415
imp 22416 89
* 20121 1
= 22418 5
imp 22419 89
all 22420
imp 22421 89
= 11750 20158
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
imp 20157 22427
imp 22428 89
imp 22422 22429
imp 20165 22430
+ 22383 112
* 22181 22432
= 169 20167
imp 22434 89
all 22435
imp 22436 89
+ 20172 17
= 794 22438
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
imp 22437 22443
imp 22444 89
* 20167 1
= 22446 5
imp 22447 89
all 22448
imp 22449 89
+ 794 5
= 22451 22438
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22437 22456
imp 22457 89
imp 22450 22458
imp 22445 22459
all 22460
= 169 20690
imp 22462 89
all 22463
imp 22464 89
+ 20695 17
= 894 22466
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
imp 22465 22471
imp 22472 89
* 20690 1
= 22474 5
imp 22475 89
all 22476
imp 22477 89
+ 894 5
= 22479 22466
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
imp 22465 22484
imp 22485 89
imp 22478 22486
imp 22473 22487
all 22488
all 22489
= 1035 533
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 531 22495
imp 22496 89
+ 1035 5
= 22498 533
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 531 22503
imp 22504 89
imp 545 22505
imp 22497 22506
all 22507
all 22508
all 22509
spec 559 583 3028
spec 22510 435 22511
spec 22490 5 22512
spec 22461 1 22513
spec 22431 22433 22514
mp 599 22515 3028
= 21556 22244
imp 22517 89
all 22518
imp 22519 89
* 844 590
s 22521
* 22522 127
s 22523
= 22418 22524
imp 22525 89
all 22526
imp 22527 89
* 22524 5
= 22418 22529
imp 22530 89
all 22531
imp 22532 89
imp 22528 22533
= 22446 17
imp 22535 89
all 22536
imp 22537 89
= 22446 69
imp 22539 89
all 22540
imp 22541 89
imp 22538 22542
all 22543
spec 335 22178 3028
spec 22544 22181 22545
spec 22534 22432 22546
* 6 590
s 22548
* 22549 1
= 22550 22524
imp 22551 89
all 22552
imp 22553 89
imp 2908 22554
spec 22555 5 3028
mp 582 22556 3028
mp 22520 22547 22557
mp 22417 22516 22558
intro 22559
intro 22560
gen 22561
gen 22562
mp 22259 22413 22563
intro 22564
mp 22262 22268 22565
intro 22566
mp 22230 3028 22567
intro 22568
gen 22569
mp 22189 22212 22570
intro 22571
dne 22572
intro 22573
intro 22574
intro 22575
gen 22576
gen 22577
gen 22578
gen 22579
mp 623 22176 22580
intro 22581
mp 531 3028 3028
intro 22583
intro 22584
mp 539 3028 22585
intro 22586
dne 22587
mp 531 3028 22588
mp 537 3028 3028
intro 22590
intro 22591
mp 539 3028 22592
intro 22593
dne 22594
= 5251 22213
imp 22596 89
all 22597
imp 22598 89
= 21478 17
imp 22600 89
all 22601
+ 20942 127
= 1467 22603
imp 22604 89
all 22605
imp 22606 89
* 8 20902
+ 22608 112
= 5251 22609
spec 22605 8 3028
* 18 20937
+ 22612 127
= 5318 22613
* 5 20902
+ 22615 112
subst 17537 583 22616 3028 17646
* 17 20937
+ 22618 127
+ 22619 1
= 22620 22613
* 20937 5
= 1 22622
refl 21478
law 22624
subst 22623 21478 17 3028 22625
subst 13034 17 21478 22626 13036
+ 22619 22622
= 22628 1
* 1 15770
+ 9642 112
+ 15771 22631
+ 5 22632
+ 8248 22633
+ 22630 22634
+ 1 22635
= 1 22613
= 22613 1
+ 15771 9642
+ 5 22639
+ 8248 22640
+ 22630 22641
+ 1 22642
+ 22643 112
+ 15791 7732
+ 17 22645
+ 7737 22646
+ 16941 22647
+ 5 22648
+ 22649 127
= 22650 1
+ 22642 112
+ 1 22652
+ 22648 127
+ 5 22654
= 22655 8
= 22654 1
+ 22641 112
+ 22630 22658
+ 22647 127
+ 16941 22660
+ 16941 1
= 22661 22662
= 22660 1
+ 22640 112
+ 8248 22665
+ 22646 127
+ 7737 22667
+ 7737 1
= 22668 22669
= 22667 1
+ 22639 112
+ 5 22672
+ 22645 127
+ 17 22674
= 22675 25
+ 22645 1
+ 7732 1
+ 15791 22678
= 22677 22679
+ 15923 5
+ 22681 1
+ 15923 8
= 22682 22683
all 22684
spec 23 15771 3028
spec 22685 9642 22686
spec 22680 112 22687
refl 22673
law 22689
subst 22676 22672 22632 22688 22690
+ 22646 1
+ 17 22677
= 22692 22693
+ 112 8
= 159 22695
all 22696
spec 23 5 3028
spec 22697 22639 22698
spec 22694 112 22699
subst 22671 22673 22633 22691 22700
refl 22666
law 22702
subst 22670 22665 22633 22701 22703
+ 22647 1
+ 7737 22692
= 22705 22706
+ 7740 5
+ 22708 1
+ 7740 8
= 22709 22710
all 22711
spec 23 8248 3028
spec 22712 22640 22713
spec 22707 112 22714
subst 22664 22666 22634 22704 22715
refl 22659
law 22717
subst 22663 22658 22634 22716 22718
+ 22648 1
+ 16941 22705
= 22720 22721
+ 16947 5
+ 22723 1
+ 16947 8
= 22724 22725
all 22726
spec 23 22630 3028
spec 22727 22641 22728
spec 22722 112 22729
subst 22657 22659 22635 22719 22730
refl 22653
law 22732
subst 22656 22652 22635 22731 22733
+ 22649 1
+ 5 22720
= 22735 22736
spec 23 1 3028
spec 22 22642 22738
spec 22737 112 22739
subst 22651 22653 22636 22734 22740
= 22613 3783
= 22612 1
+ 15770 435
+ 51 22744
* 13 22745
+ 5 17
+ 15762 583
+ 51 22748
* 22747 22749
= 22750 1
+ 22630 8248
+ 1 22752
+ 22753 22640
+ 16941 7737
+ 5 22755
+ 22756 22646
= 22757 1
+ 22752 22640
+ 1 22759
+ 22755 22646
+ 5 22761
= 22762 8
+ 22755 1
+ 16941 22669
= 22764 22765
spec 22727 8248 22728
spec 22766 22640 22767
refl 22760
law 22769
subst 22763 22759 22642 22768 22770
+ 22756 1
+ 5 22764
= 22772 22773
spec 22 22752 22738
spec 22774 22640 22775
subst 22758 22760 22643 22771 22776
* 1 22745
* 5 22745
+ 22778 22779
* 5 22749
* 17 22749
+ 22781 22782
= 22783 1
+ 22753 22779
+ 22756 22782
= 22786 22772
= 22782 1
* 5 22744
+ 7819 22789
* 17 22748
+ 7821 22791
= 22792 1
+ 5 22789
+ 17 22791
= 22795 25
+ 15762 1
* 17 22797
+ 15791 70
= 22798 22799
spec 7835 15770 7836
spec 22800 435 22801
refl 22794
law 22803
subst 22796 22789 22639 22802 22804
+ 1 22791
= 22792 22806
refl 22790
law 22808
subst 22807 7819 5 7825 22809
subst 22793 22794 22640 22805 22810
spec 7831 22744 7837
subst 22788 22790 22640 22811 22812
refl 22785
law 22814
subst 22787 22779 22640 22813 22815
+ 1 22782
= 22783 22817
= 22781 1
* 1 22744
+ 52 22820
* 5 22748
+ 7819 22822
= 22823 1
+ 1 22820
+ 5 22822
= 22826 8
* 5 22797
+ 16941 59
= 22828 22829
spec 73 15770 8264
spec 22830 435 22831
refl 22825
law 22833
subst 22827 22820 22752 22832 22834
+ 1 22822
= 22823 22836
refl 22821
law 22838
subst 22837 52 1 8257 22839
subst 22824 22825 22753 22835 22840
spec 8263 22744 8265
subst 22819 22821 22753 22841 22842
refl 22780
law 22844
subst 22818 22778 22753 22843 22845
subst 22784 22785 22754 22816 22846
* 22747 1
+ 59 70
= 22848 22849
spec 80 1 3028
spec 79 5 22851
spec 22850 22745 22852
subst 22751 22780 22754 22847 22853
subst 22751 22754 22643 22777 22854
* 13 20902
* 22747 20937
= 22857 22848
= 20937 1
+ 22744 51
+ 22748 51
= 22861 1
+ 15770 8251
+ 15762 302
+ 51 22797
= 22864 22865
+ 15793 8
+ 15793 1
+ 5 22868
= 22867 22869
all 22870
spec 34 15770 3028
spec 22871 51 22872
spec 22866 435 22873
+ 15770 2333
+ 15762 2184
= 22876 22797
refl 22875
law 22878
subst 22877 2333 8251 8272 22879
+ 22748 1
+ 15762 1104
= 22881 22882
+ 15793 5
+ 22884 1
= 22885 22867
all 22886
spec 23 15770 3028
spec 22887 435 22888
spec 22883 51 22889
subst 22862 22875 22863 22880 22890
subst 22862 22863 22745 22874 22891
s 22744
= 1 22861
+ 22744 0
s 22895
+ 22748 0
s 22897
= 22898 193
add0 22744
law 22900
refl 22896
law 22902
subst 22899 22895 22744 22901 22903
addS 22744 0
law 22905
subst 22862 22896 22893 22904 22906
refl 22860
law 22908
subst 22894 22860 22893 22907 22909
= 20937 193
= 20936 1
* 4383 435
* 8251 583
= 22914 1
+ 435 15770
spec 8270 15770 8271
+ 22298 15770
+ 11770 15762
+ 1 15762
= 22919 22920
spec 56 435 3028
refl 22918
law 22923
subst 22921 22298 435 22922 22924
= 16896 16898
spec 3075 127 3076
spec 22926 435 22927
subst 22915 22918 22916 22925 22928
subst 22915 22916 22744 22917 22929
= 20936 8336
= 634 1
spec 4388 51 4389
= 1 2333
= 2333 1
= 8283 193
add0 127
law 22937
refl 3794
law 22939
subst 22936 3793 127 22938 22940
addS 127 0
law 22942
subst 22935 3794 632 22941 22943
refl 2170
law 22945
subst 22934 2170 632 22944 22946
subst 22932 2170 4383 22933 22947
refl 20901
law 22949
subst 22931 632 4383 22948 22950
subst 22912 22913 22744 22930 22951
refl 20902
law 22953
subst 22911 20901 22744 22952 22954
subst 22859 22893 22860 22910 22955
subst 22859 22860 22745 22892 22956
refl 22856
law 22958
subst 22858 20902 22745 22957 22959
= 22612 20942
spec 3059 1 3060
refl 22608
law 22963
subst 22961 8 13 22962 22964
subst 22743 22856 22746 22960 22965
subst 22743 22746 22643 22855 22966
refl 22609
law 22968
subst 22742 22608 22643 22967 22969
subst 22638 22644 22636 22741 22970
subst 22637 22609 22636 22971 22969
+ 22633 22753
+ 7732 127
+ 15791 22974
+ 17 22975
+ 22976 22756
= 22977 1
+ 8248 22632
+ 22630 22979
+ 1 22980
+ 5 22981
+ 7737 22975
+ 16941 22983
+ 5 22984
+ 17 22985
= 22986 1
+ 5 22980
+ 1 22988
+ 17 22984
+ 5 22990
= 22991 8
= 22990 1
+ 5 22979
+ 22630 22994
+ 17 22983
+ 16941 22996
= 22997 22662
+ 17 22669
+ 7737 25
= 22999 23000
+ 5 113
= 22695 23002
all 23003
spec 34 5 3028
spec 23004 8248 23005
spec 23001 22632 23006
refl 22995
law 23008
subst 22998 22994 22634 23007 23009
+ 17 22662
+ 16941 25
= 23011 23012
spec 23004 22630 23005
spec 23013 22979 23014
subst 22993 22995 22635 23010 23015
refl 22989
law 23017
subst 22992 22988 22635 23016 23018
spec 23004 1 23005
spec 32 22980 23020
subst 22987 22989 22636 23019 23021
+ 22632 22753
+ 5 23023
+ 22975 22756
+ 17 23025
= 23026 25
= 23025 1
+ 8248 22631
+ 22630 23029
+ 1 23030
+ 15771 23031
+ 7737 22974
+ 16941 23033
+ 5 23034
+ 15791 23035
= 23036 1
+ 15771 23030
+ 1 23038
+ 15791 23034
+ 5 23040
= 23041 8
= 23040 1
+ 15771 23029
+ 22630 23044
+ 15791 23033
+ 16941 23046
= 23047 22662
+ 15791 22669
+ 15791 1
+ 7737 23050
= 23049 23051
+ 15923 1
+ 5 23053
= 22683 23054
all 23055
spec 34 15771 3028
spec 23056 8248 23057
spec 23052 22631 23058
refl 23045
law 23060
subst 23048 23044 22979 23059 23061
+ 15791 22662
+ 16941 23050
= 23063 23064
spec 23056 22630 23057
spec 23065 23029 23066
subst 23043 23045 22980 23062 23067
refl 23039
law 23069
subst 23042 23038 22980 23068 23070
+ 15791 8
+ 5 23050
= 23072 23073
spec 23056 1 23057
spec 23074 23030 23075
subst 23037 23039 22981 23071 23076
+ 22631 22753
+ 15771 23078
+ 22974 22756
+ 15791 23080
= 23081 23050
= 23080 1
+ 8248 112
+ 22630 23084
+ 1 23085
+ 9642 23086
+ 7737 127
+ 16941 23088
+ 5 23089
+ 7732 23090
= 23091 1
+ 9642 23085
+ 1 23093
+ 7732 23089
+ 5 23095
= 23096 8
= 23095 1
+ 9642 23084
+ 22630 23099
+ 7732 23088
+ 16941 23101
= 23102 22662
+ 7732 22669
+ 7737 22678
= 23104 23105
+ 11491 8
+ 5 15273
= 23107 23108
all 23109
spec 34 9642 3028
spec 23110 8248 23111
spec 23106 112 23112
refl 23100
law 23114
subst 23103 23099 23029 23113 23115
+ 7732 22662
+ 16941 22678
= 23117 23118
spec 23110 22630 23111
spec 23119 23084 23120
subst 23098 23100 23030 23116 23121
refl 23094
law 23123
subst 23097 23093 23030 23122 23124
+ 7732 8
+ 5 22678
= 23126 23127
spec 23110 1 23111
spec 23128 23085 23129
subst 23092 23094 23031 23125 23130
+ 112 22753
+ 9642 23132
+ 127 22756
+ 7732 23134
= 23135 22678
= 23134 1
+ 112 22752
+ 1 23138
+ 127 22755
+ 5 23140
= 23141 8
= 23140 1
+ 112 8248
+ 22630 23144
+ 127 7737
+ 16941 23146
= 23147 22662
spec 3784 8248 3785
refl 23145
law 23150
subst 23148 23144 23084 23149 23151
+ 127 22662
+ 16941 128
= 23153 23154
spec 5311 22630 5312
spec 23155 8248 23156
subst 23143 23145 23085 23152 23157
refl 23139
law 23159
subst 23142 23138 23085 23158 23160
+ 5 128
= 15300 23162
spec 5311 1 5312
spec 23163 22752 23164
subst 23137 23139 23086 23161 23165
refl 23133
law 23167
subst 23136 23132 23086 23166 23168
+ 22974 1
+ 7732 128
= 23170 23171
+ 11491 5
+ 23173 1
= 23174 23107
all 23175
spec 23 9642 3028
spec 23176 112 23177
spec 23172 22753 23178
subst 23083 23133 23087 23169 23179
subst 23083 23087 23031 23131 23180
refl 23079
law 23182
subst 23082 23078 23031 23181 23183
+ 22975 1
+ 15791 23170
= 23185 23186
spec 22685 22631 22686
spec 23187 22753 23188
subst 23028 23079 23032 23184 23189
subst 23028 23032 22981 23077 23190
refl 23024
law 23192
subst 23027 23023 22981 23191 23193
+ 22976 1
+ 17 23185
= 23195 23196
spec 22697 22632 22698
spec 23197 22753 23198
subst 22978 23024 22982 23194 23199
subst 22978 22982 22636 23022 23200
+ 22633 21478
+ 22976 22622
= 23203 23195
= 22622 1
* 22745 1
* 22749 5
= 23207 1
* 22744 1
+ 55 23209
* 22748 5
+ 233 23211
= 23212 1
+ 1 23209
+ 5 23211
= 23215 8
= 23211 1
* 15770 1
+ 23218 8378
* 15762 5
+ 23220 7886
= 23221 1
+ 22630 8378
+ 16941 7886
= 23224 22662
refl 23223
law 23226
subst 23225 8378 8248 8385 23227
= 23221 16905
= 23220 1
* 127 8248
* 435 7737
= 23232 1
* 9391 435
* 9642 1
* 5 8378
= 23235 23236
spec 85 127 8331
spec 23237 435 23238
* 6431 435
* 9649 583
= 23241 8336
= 8378 8248
spec 66 127 3028
spec 23243 1 23244
refl 23240
law 23246
subst 23242 6431 9391 23245 23247
= 1 23241
spec 16635 1 16636
spec 16248 435 23250
subst 23249 23240 23231 23251 23247
subst 23233 23240 23234 23248 23252
subst 23233 23234 22630 23239 23253
* 127 8378
* 435 7886
= 23256 8378
refl 23255
law 23258
subst 23257 8378 8248 8385 23259
spec 17108 1 17109
subst 23230 23255 23231 23260 23261
subst 23230 23231 22630 23254 23262
refl 23219
law 23264
subst 23229 23218 22630 23263 23265
subst 23222 23223 22752 23228 23266
* 22748 1
+ 17106 8382
= 23268 23269
* 22884 1
+ 17132 59
= 23271 23272
all 23273
spec 80 15770 3028
spec 23274 435 23275
spec 23270 1 23276
subst 23217 23219 22752 23267 23277
refl 23214
law 23279
subst 23216 23209 22752 23278 23280
+ 1 23211
= 23212 23282
refl 23210
law 23284
subst 23283 55 1 16907 23285
subst 23213 23214 22753 23281 23286
* 22749 1
+ 55 23268
= 23288 23289
spec 3075 22744 3076
spec 23290 1 23291
subst 23208 23210 22753 23287 23292
= 22622 64
subst 23294 20902 22745 22957 22625
subst 23205 23206 22753 23293 23295
refl 23202
law 23297
subst 23204 21478 22753 23296 23298
+ 1 22622
= 22628 23300
= 22619 1
= 22619 3783
= 22618 1
= 22618 70
refl 22615
law 23306
subst 23305 20902 22745 22957 23307
subst 23304 22779 22640 22813 23308
refl 22616
law 23310
subst 23303 22615 22640 23309 23311
subst 23302 22665 22633 22701 23312
+ 22616 21478
refl 23314
law 23315
subst 23301 22616 22633 23313 23316
subst 22629 23202 22973 23299 23317
subst 22629 22973 22636 23201 23318
subst 22629 22636 22609 22972 23319
subst 22621 21478 17 22627 23320
subst 22614 22616 583 22617 23321
mp 22610 22611 23322
intro 23323
mp 22607 3028 23324
intro 23325
gen 23326
mp 22602 3028 23327
intro 23328
dne 23329
mp 22599 3028 23330
intro 23331
gen 23332
mp 536 22595 23333
intro 23334
dne 23335
mp 550 22589 23336
intro 23337
intro 23338
intro 23339
gen 23340
gen 23341
gen 23342
gen 23343
gen 23344
mp 560 22582 23345
intro 23346
+ 6343 17
* 737 23348
+ 112 23349
= 23350 1
* 1 7750
* 112 112
* 17 23353
* 1 23354
+ 17 7750
+ 5 23356
+ 23355 23357
+ 23352 23358
+ 15758 23359
+ 64 23360
* 5 23348
+ 23362 112
* 23363 632
+ 23364 17
= 1 23365
= 23365 1
+ 23355 23356
+ 23352 23368
+ 15758 23369
+ 64 23370
+ 23371 5
* 5 9896
* 127 127
* 112 23374
* 5 23375
+ 112 9896
+ 23376 23377
+ 23373 23378
+ 15801 23379
+ 3064 23380
+ 23381 17
= 23382 1
+ 23370 5
+ 64 23384
+ 23380 17
+ 3064 23386
= 23387 16498
= 23386 1
+ 23369 5
+ 15758 23390
+ 23379 17
+ 15801 23392
= 23393 15830
= 23392 1
+ 23368 5
+ 23352 23396
+ 23378 17
+ 23373 23398
+ 23373 1
= 23399 23400
= 23398 1
+ 23356 5
+ 23355 23403
+ 23377 17
+ 23376 23405
+ 23376 1
= 23406 23407
= 23405 1
+ 5 7750
+ 17 23410
+ 112 25
+ 17 113
= 23412 23413
all 23163
spec 34 17 3028
spec 23415 5 23416
spec 23414 7750 23417
+ 17 16482
+ 9896 17
+ 112 23420
= 23421 113
+ 9896 1
+ 1 9896
= 23423 23424
spec 15 7750 3028
spec 23425 5 23426
refl 23419
law 23428
subst 23422 16482 23410 23427 23429
+ 23377 1
+ 112 23423
= 23431 23432
spec 15302 7750 15303
spec 23433 5 23434
subst 23409 23419 23411 23430 23435
subst 23409 23411 23357 23418 23436
refl 23404
law 23438
subst 23408 23403 23357 23437 23439
+ 23378 1
+ 23376 23431
= 23441 23442
* 435 435
* 127 23444
* 17 23445
+ 23446 5
+ 23447 1
+ 23446 8
= 23448 23449
all 23450
spec 23 23355 3028
spec 23451 23356 23452
spec 23443 5 23453
subst 23402 23404 23358 23440 23454
refl 23397
law 23456
subst 23401 23396 23358 23455 23457
+ 23379 1
+ 23373 23441
= 23459 23460
* 17 15770
+ 23462 5
+ 23463 1
+ 23462 8
= 23464 23465
all 23466
spec 23 23352 3028
spec 23467 23368 23468
spec 23461 5 23469
subst 23395 23397 23359 23458 23470
refl 23391
law 23472
subst 23394 23390 23359 23471 23473
+ 23380 1
+ 15801 23459
= 23475 23476
spec 16203 23369 16204
spec 23477 5 23478
subst 23389 23391 23360 23474 23479
refl 23385
law 23481
subst 23388 23384 23360 23480 23482
+ 23381 1
+ 3064 23475
= 23484 23485
spec 17358 23370 17359
spec 23486 5 23487
subst 23383 23385 23361 23483 23488
= 23365 42
= 23364 1
+ 23352 17
+ 64 23492
* 23493 3781
+ 23373 112
+ 3064 23495
* 23496 4383
= 23497 1
+ 64 15758
+ 23499 23369
+ 3064 15801
+ 23501 1
+ 3064 15830
= 23502 23503
spec 17358 15758 17359
spec 23504 23369 23505
* 64 3781
* 23492 3781
+ 23507 23508
* 3064 4383
* 23495 4383
+ 23510 23511
= 23512 1
+ 23499 23508
+ 23501 23511
= 23515 23502
= 23511 1
+ 23352 23355
+ 23518 23356
+ 23373 23376
+ 23520 1
+ 23373 23407
= 23521 23522
spec 23467 23355 23468
spec 23523 23356 23524
* 23352 3781
* 17 3781
+ 23526 23527
* 23373 4383
* 112 4383
+ 23529 23530
= 23531 1
+ 23518 23527
+ 23520 23530
= 23534 23521
= 23530 1
+ 7821 7750
* 112 51
+ 23538 9896
= 23539 23424
spec 53 17 3028
refl 23537
law 23542
subst 23540 7821 17 23541 23543
* 112 302
+ 23538 324
= 23545 23546
spec 7807 51 7808
spec 23547 112 23548
subst 23536 23537 23356 23544 23549
refl 23533
law 23551
subst 23535 23527 23356 23550 23552
+ 1 23530
= 23531 23554
= 23529 1
* 23352 51
* 23352 112
+ 23557 23558
* 23373 51
* 23373 127
+ 23560 23561
= 23562 1
+ 23352 23558
+ 23373 23561
= 23565 23400
= 23561 1
* 7750 112
* 1 23568
* 9896 127
* 5 23570
= 23571 59
* 112 6431
= 9899 23573
spec 7785 112 7786
spec 23574 112 23575
refl 23569
law 23577
subst 23572 23568 23354 23576 23578
* 23373 1
* 5 9899
= 23580 23581
spec 85 7750 8331
spec 23582 112 23583
subst 23567 23569 23355 23579 23584
refl 23564
law 23586
subst 23566 23558 23355 23585 23587
+ 1 23561
= 23562 23589
spec 53 23352 3028
refl 23559
law 23592
subst 23590 23557 23352 23591 23593
subst 23563 23564 23518 23588 23594
* 23373 302
+ 23560 23580
= 23596 23597
* 23462 8
* 23462 5
* 23462 1
+ 23600 23601
= 23599 23602
all 23603
spec 74 23352 3028
spec 23604 51 23605
spec 23598 112 23606
subst 23556 23559 23518 23595 23607
refl 23528
law 23609
subst 23555 23526 23518 23608 23610
subst 23532 23533 23519 23553 23611
* 23495 1
+ 23580 324
= 23613 23614
* 23463 1
+ 23601 59
= 23616 23617
all 23618
spec 80 23352 3028
spec 23619 17 23620
spec 23615 3781 23621
subst 23517 23528 23519 23612 23622
subst 23517 23519 23369 23525 23623
refl 23514
law 23625
subst 23516 23508 23369 23624 23626
+ 1 23511
= 23512 23628
= 23510 1
* 64 51
+ 23631 16429
* 3064 51
+ 23633 16432
= 23634 1
+ 64 16429
+ 3064 16432
= 23637 16498
refl 23636
law 23639
subst 23638 16429 15758 16474 23640
+ 1 16432
= 23634 23642
spec 53 64 3028
refl 23632
law 23645
subst 23643 23631 64 23644 23646
subst 23635 23636 23499 23641 23647
* 3064 302
+ 23633 16470
= 23649 23650
spec 17322 51 17323
spec 23651 112 23652
subst 23630 23632 23499 23648 23653
refl 23509
law 23655
subst 23629 23507 23499 23654 23656
subst 23513 23514 23500 23627 23657
* 23496 1
+ 16470 23613
= 23659 23660
spec 16486 23492 16487
spec 23661 3781 23662
subst 23498 23509 23500 23658 23663
subst 23498 23500 23371 23506 23664
* 23493 369
* 23496 632
= 23667 23659
refl 23666
law 23669
subst 23668 369 3781 3805 23670
= 23364 9202
= 23363 1
+ 64 23352
+ 23674 17
+ 3064 23373
+ 23676 1
+ 3064 23400
= 23677 23678
spec 17358 23352 17359
spec 23679 17 23680
= 23363 5318
= 23362 1
* 1 23410
* 5 25
+ 3064 59
= 23685 23686
spec 73 5 8264
spec 23687 7750 23688
= 23362 59
= 23348 1
= 23348 42
spec 9392 17 9393
refl 516
law 23694
subst 23692 419 7750 23693 23695
subst 23691 16482 23410 23427 23696
refl 519
law 23698
subst 23690 516 23410 23697 23699
subst 23683 23684 23674 23689 23700
refl 520
law 23702
subst 23682 519 23674 23701 23703
subst 23673 23675 23493 23681 23704
refl 521
law 23706
subst 23672 520 23493 23705 23707
subst 23491 23666 23494 23671 23708
subst 23491 23494 23371 23665 23709
refl 522
law 23711
subst 23490 521 23371 23710 23712
subst 23367 23372 23361 23489 23713
subst 23366 522 23361 23714 23712
+ 23355 23410
+ 23352 23716
+ 15758 23717
+ 64 23718
+ 17 23719
+ 17 9896
+ 23376 23721
+ 23373 23722
+ 15801 23723
+ 3064 23724
+ 112 23725
= 23726 1
+ 17 23718
+ 64 23728
+ 112 23724
+ 3064 23730
= 23731 16498
= 23730 1
+ 17 23717
+ 15758 23734
+ 112 23723
+ 15801 23736
= 23737 15830
= 23736 1
+ 17 23716
+ 23352 23740
+ 112 23722
+ 23373 23742
= 23743 23400
= 23742 1
+ 23355 23411
+ 112 23721
+ 23376 23747
= 23748 23407
refl 23746
law 23750
subst 23749 23411 23357 23418 23751
+ 112 23407
+ 23376 113
= 23753 23754
spec 23415 23355 23416
spec 23755 23410 23756
subst 23745 23746 23358 23752 23757
refl 23741
law 23759
subst 23744 23740 23358 23758 23760
+ 112 23400
+ 23373 113
= 23762 23763
spec 23415 23352 23416
spec 23764 23716 23765
subst 23739 23741 23359 23761 23766
refl 23735
law 23768
subst 23738 23734 23359 23767 23769
+ 112 15830
+ 15801 113
= 23771 23772
spec 23415 15758 23416
spec 23773 23717 23774
subst 23733 23735 23360 23770 23775
refl 23729
law 23777
subst 23732 23728 23360 23776 23778
+ 112 16498
+ 3064 113
= 23780 23781
spec 23415 64 23416
spec 23782 23718 23783
subst 23727 23729 23361 23779 23784
= 23350 113
= 23349 1
+ 1 7770
+ 51 23788
* 23789 23410
+ 5 15768
+ 51 23791
* 23792 23721
= 23793 1
+ 15758 23518
+ 64 23795
+ 23410 23796
+ 15801 23520
+ 3064 23798
+ 23721 23799
= 23800 1
+ 23355 7750
+ 23352 23802
+ 15758 23803
+ 64 23804
+ 5 23805
+ 23376 9896
+ 23373 23807
+ 15801 23808
+ 3064 23809
+ 17 23810
= 23811 1
+ 5 23804
+ 64 23813
+ 17 23809
+ 3064 23815
= 23816 16498
= 23815 1
+ 5 23803
+ 15758 23819
+ 17 23808
+ 15801 23821
= 23822 15830
= 23821 1
+ 5 23802
+ 23352 23825
+ 17 23807
+ 23373 23827
= 23828 23400
+ 17 23407
+ 23376 25
= 23830 23831
spec 23004 23355 23005
spec 23832 7750 23833
refl 23826
law 23835
subst 23829 23825 23716 23834 23836
+ 17 23400
+ 23373 25
= 23838 23839
spec 23004 23352 23005
spec 23840 23802 23841
subst 23824 23826 23717 23837 23842
refl 23820
law 23844
subst 23823 23819 23717 23843 23845
+ 17 15830
+ 15801 25
= 23847 23848
spec 23004 15758 23005
spec 23849 23803 23850
subst 23818 23820 23718 23846 23851
refl 23814
law 23853
subst 23817 23813 23718 23852 23854
+ 17 16498
+ 3064 25
= 23856 23857
spec 23004 64 23005
spec 23858 23804 23859
subst 23812 23814 23719 23855 23860
+ 7750 23796
+ 5 23862
+ 9896 23799
+ 17 23864
= 23865 25
= 23864 1
+ 7750 23795
+ 64 23868
+ 9896 23798
+ 3064 23870
= 23871 16498
= 23870 1
+ 7750 23518
+ 15758 23874
+ 9896 23520
+ 15801 23876
= 23877 15830
= 23876 1
+ 7750 23355
+ 23352 23880
+ 9896 23376
+ 23373 23882
= 23883 23400
spec 23425 23355 23426
refl 23881
law 23886
subst 23884 23880 23802 23885 23887
+ 9896 23400
+ 23373 23423
= 23889 23890
+ 15770 8
+ 15770 1
+ 5 23893
= 23892 23894
all 23895
spec 34 7750 3028
spec 23896 23352 23897
spec 23891 23355 23898
subst 23879 23881 23803 23888 23899
refl 23875
law 23901
subst 23878 23874 23803 23900 23902
+ 9896 15830
+ 15801 23423
= 23904 23905
spec 23896 15758 23897
spec 23906 23518 23907
subst 23873 23875 23804 23903 23908
refl 23869
law 23910
subst 23872 23868 23804 23909 23911
+ 9896 16498
+ 3064 23423
= 23913 23914
spec 23896 64 23897
spec 23915 23795 23916
subst 23867 23869 23805 23912 23917
refl 23863
law 23919
subst 23866 23862 23805 23918 23920
+ 23721 1
+ 17 23423
= 23922 23923
spec 22697 7750 22698
spec 23924 23796 23925
subst 23801 23863 23806 23921 23926
subst 23801 23806 23719 23861 23927
* 51 23410
* 23788 23410
+ 23929 23930
* 51 23721
* 23791 23721
+ 23932 23933
= 23934 1
+ 23410 23930
+ 23721 23933
= 23937 23922
= 23933 1
+ 15758 23355
+ 23674 23940
+ 15801 23376
+ 23676 23942
= 23943 1
+ 23352 23940
+ 64 23945
+ 23373 23942
+ 3064 23947
= 23948 16498
+ 23373 15830
+ 15801 23400
= 23950 23951
+ 23462 1
+ 5 23953
= 23465 23954
all 23955
spec 34 23352 3028
spec 23956 15758 23957
spec 23952 23355 23958
refl 23946
law 23960
subst 23949 23945 23795 23959 23961
spec 23679 23940 23680
subst 23944 23946 23796 23962 23963
* 7770 23410
+ 23684 23965
* 5 23721
* 15768 23721
+ 23967 23968
= 23969 1
+ 23674 23965
+ 23676 23968
= 23972 23677
= 23968 1
* 7770 5
* 7770 7750
+ 23975 23976
* 15768 17
* 15768 9896
+ 23978 23979
= 23980 1
+ 15758 23976
+ 15801 23979
= 23983 15830
= 23979 1
* 112 7750
* 1 23986
* 127 9896
* 5 23988
= 23989 59
= 23988 1
* 419 112
* 6343 127
= 23993 9391
refl 23992
law 23995
subst 23994 419 7750 23693 23996
= 1 23993
* 6343 1
* 127 324
= 23999 24000
spec 16249 17 16250
spec 24001 112 24002
subst 23998 23992 23986 24003 23996
subst 23991 23992 23568 23997 24004
subst 23991 23568 23354 23576 24005
refl 23987
law 24007
subst 23990 23986 23354 24006 24008
* 15768 1
* 5 6431
= 24010 24011
spec 85 112 8331
spec 24012 7750 24013
subst 23985 23987 23355 24009 24014
refl 23982
law 24016
subst 23984 23976 23355 24015 24017
+ 1 23979
= 23980 24019
= 23978 1
* 1 148
* 5 146
= 24023 59
refl 24022
law 24025
subst 24024 148 8322 9394 24026
spec 24012 5 24013
subst 24021 24022 15758 24027 24028
refl 23977
law 24030
subst 24020 23975 15758 24029 24031
subst 23981 23982 23940 24018 24032
* 15768 25
+ 23978 24010
= 24034 24035
* 8309 8
* 8309 5
+ 24038 8369
= 24037 24039
all 24040
spec 74 7770 3028
spec 24041 5 24042
spec 24036 7750 24043
subst 23974 23977 23940 24033 24044
refl 23971
law 24046
subst 23973 23965 23940 24045 24047
+ 1 23968
= 23969 24049
refl 23966
law 24051
subst 24050 23684 23674 23689 24052
subst 23970 23971 23941 24048 24053
* 23791 1
+ 59 24010
= 24055 24056
spec 79 7770 22851
spec 24057 23410 24058
subst 23939 23966 23941 24054 24059
subst 23939 23941 23796 23964 24060
refl 23936
law 24062
subst 23938 23930 23796 24061 24063
+ 1 23933
= 23934 24065
= 23932 1
+ 233 7860
* 51 9896
+ 3063 24069
= 24070 1
+ 5 7860
+ 17 24069
= 24073 25
spec 56 7750 3028
refl 24072
law 24076
subst 24074 7860 7750 24075 24077
+ 1 24069
= 24070 24079
refl 24068
law 24081
subst 24080 233 5 3068 24082
subst 24071 24072 23410 24078 24083
* 51 25
+ 3063 55
= 24085 24086
spec 16408 5 16409
spec 24087 7750 24088
subst 24067 24068 23410 24084 24089
refl 23931
law 24091
subst 24066 23929 23410 24090 24092
subst 23935 23936 23797 24064 24093
* 23792 1
+ 55 24055
= 24095 24096
spec 3075 23788 3076
spec 24097 23410 24098
subst 23794 23931 23797 24094 24099
subst 23794 23797 23719 23928 24100
* 23789 516
* 23792 23348
= 24103 24095
refl 24102
law 24105
subst 24104 516 23410 23697 24106
* 1 23348
= 23349 24108
= 737 1
+ 23788 51
+ 23791 51
= 24112 1
+ 51 7770
+ 1 24114
+ 5 302
= 24116 10885
spec 34 1 3028
spec 33 51 24118
spec 24117 7770 24119
+ 7770 51
+ 1 24121
+ 15768 51
+ 5 24123
= 24124 8
+ 15768 1
+ 1 15768
= 24126 24127
spec 15 7770 3028
spec 24128 51 24129
refl 24122
law 24131
subst 24125 24121 24114 24130 24132
+ 23791 1
+ 5 24126
= 24134 24135
spec 22 7770 22738
spec 24136 51 24137
subst 24113 24122 24115 24133 24138
subst 24113 24115 23789 24120 24139
s 23788
= 1 24112
+ 23788 0
s 24143
+ 23791 0
s 24145
= 24146 193
add0 23788
law 24148
refl 24144
law 24150
subst 24147 24143 23788 24149 24151
addS 23788 0
law 24153
subst 24113 24144 24141 24152 24154
refl 24111
law 24156
subst 24142 24111 24141 24155 24157
= 737 193
= 639 1
* 3781 1
* 4383 5
= 24162 1
+ 55 324
+ 233 7781
= 24165 1
+ 1 324
+ 5 7781
= 24168 8
spec 9392 1 9393
refl 24167
law 24171
subst 24169 324 7770 24170 24172
+ 1 7781
= 24165 24174
refl 24164
law 24176
subst 24175 55 1 16907 24177
subst 24166 24167 23788 24173 24178
spec 9406 1 9407
subst 24163 24164 23788 24179 24180
= 639 64
refl 374
law 24183
subst 24182 369 3781 3805 24184
subst 24160 24161 23788 24181 24185
refl 515
law 24187
subst 24159 374 23788 24186 24188
subst 24110 24141 24111 24158 24189
subst 24110 24111 23789 24140 24190
refl 517
law 24192
subst 24109 515 23789 24191 24193
subst 23787 24102 23790 24107 24194
subst 23787 23790 23719 24101 24195
refl 518
law 24197
subst 23786 517 23719 24196 24198
subst 23351 23720 23361 23785 24199
subst 23351 23361 522 23715 24200
gen 24201
gen 24202
gen 24203
gen 24204
mp 527 23347 24205
intro 24206
imp 494 22185
all 24208
imp 24209 89
all 24210
imp 24211 89
imp 204 24212
all 24213
spec 24213 1 3028
spec 92 1 3028
mp 92 24215 24216
intro 24217
imp 373 22185
all 24219
imp 24220 89
all 24221
imp 24222 89
imp 450 24223
imp 24213 24224
all 24225
imp 1230 505
all 24227
imp 24228 89
all 24229
imp 24230 89
imp 97 24231
ind 24213
* 6 112
s 24234
* 24235 1
* 253 0
s 24237
= 24236 24238
imp 24239 89
all 24240
imp 24241 89
imp 1230 24242
all 24243
spec 24229 0 3028
spec 181 1 3028
imp 97 186
imp 251 24247
all 19173
spec 125 193 3028
spec 24249 0 24250
spec 24248 1 24251
mp 1230 24252 3028
mp 97 24253 12260
mp 180 24246 24254
intro 24255
dne 24256
intro 24257
gen 24258
mp 24244 24245 24259
intro 24260
intro 24261
mp 24232 24233 24262
spec 21437 5 21438
mp 102 24264 21440
mp 450 24265 3028
mp 204 3028 24266
* 20937 17
s 24268
= 22195 24269
imp 24270 89
all 24271
imp 24272 89
imp 5068 24273
all 24274
imp 24275 89
all 24276
imp 24277 89
* 455 5
= 24279 22382
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
* 585 5
= 24286 22393
imp 24287 89
all 24288
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 2655 24293
imp 13506 24294
imp 20935 24295
imp 20928 24296
imp 20509 20985
imp 315 24298
all 24299
* 756 5
s 22418
= 24301 24302
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
all 24307
imp 24308 89
imp 450 24309
imp 5721 24310
imp 24300 24311
imp 20981 24312
all 24313
= 302 590
imp 24315 89
all 24316
imp 24317 89
= 59 761
imp 24319 89
all 24320
imp 24321 89
imp 434 24322
imp 315 24323
all 24324
* 789 5
* 20241 1
s 24327
= 24326 24328
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
imp 450 24335
imp 446 24336
imp 24325 24337
imp 24318 24338
all 24339
all 24340
spec 471 112 3028
spec 24341 17 24342
spec 24314 17 24343
spec 24297 5 24344
mp 430 24345 3028
mp 442 24346 3028
spec 92 17 3028
mp 13450 24347 24348
mp 811 24349 3028
= 7 634
imp 24351 89
all 24352
imp 24353 89
* 22522 17
s 24355
= 22550 24356
imp 24357 89
all 24358
imp 24359 89
imp 24354 24360
all 24361
imp 24362 89
all 24363
imp 24364 89
* 21190 1
* 21221 17
s 24367
= 24366 24368
imp 24369 89
all 24370
imp 24371 89
imp 5092 24372
all 24373
imp 24374 89
all 24375
imp 24376 89
* 127 24356
+ 24378 17
* 22522 24379
s 24380
= 22550 24381
imp 24382 89
all 24383
imp 24384 89
imp 24354 24385
all 24386
* 17 22382
+ 24388 1
spec 24375 24389 3028
* 789 1
= 24391 5
imp 24392 89
all 24393
imp 24394 89
s 22622
* 22244 24396
* 112 24396
+ 24398 5
* 20937 24399
s 24400
= 1 24381
* 22522 1
s 24403
* 127 24404
+ 24405 1
* 22522 24406
s 24407
* 22524 24404
= 24408 24409
* 21221 1
s 24411
* 5 24412
+ 24413 1
* 21221 24414
s 24415
* 21221 5
s 24417
* 24418 24412
= 24416 24419
all 24420
spec 482 20937 3028
spec 24421 112 24422
spec 24410 5 24423
refl 24401
law 24425
subst 24402 24401 24397 24424 24426
imp 7335 89
* 22524 24356
= 22550 24429
imp 24430 89
all 24431
imp 24432 89
* 21221 435
s 24434
= 24391 24435
imp 24436 89
all 24437
imp 24438 89
* 24435 5
= 24391 24440
imp 24441 89
all 24442
imp 24443 89
imp 24439 24444
= 22474 17
imp 24446 89
all 24447
imp 24448 89
= 22474 69
imp 24450 89
all 24451
imp 24452 89
imp 24449 24453
all 24454
* 193 583
s 24456
spec 335 24457 3028
spec 24455 22244 24458
spec 24445 24396 24459
= 24366 24435
imp 24461 89
all 24462
imp 24463 89
imp 2908 24464
spec 24465 1 3028
spec 209 127 22138
spec 338 1 3028
spec 337 127 24468
mp 24354 24469 3028
mp 5674 24467 24470
mp 24428 24471 3028
mp 2847 24466 24472
mp 22554 24460 24473
mp 24433 3028 24474
intro 24475
* 21221 112
s 24477
* 24435 24478
= 24366 24479
imp 24480 89
all 24481
imp 24482 89
subst 6433 1 127 3028 6545
* 844 761
s 24485
* 24486 1
= 24487 5
imp 24488 89
all 24489
imp 24490 89
* 24396 22244
= 1 24429
* 22524 1
* 1 22524
= 24494 24495
spec 66 22244 3028
spec 24496 24396 24497
refl 24397
law 24499
subst 24493 24397 24492 24498 24500
* 20211 1
= 24502 24356
imp 24503 89
all 24504
imp 24505 89
= 24487 24478
imp 24507 89
all 24508
imp 24509 89
* 24478 5
= 24487 24511
imp 24512 89
all 24513
imp 24514 89
imp 24510 24515
* 938 794
s 24517
* 24518 1
= 24519 17
imp 24520 89
all 24521
imp 24522 89
= 24519 69
imp 24524 89
all 24525
imp 24526 89
imp 24523 24527
all 24528
spec 335 20182 3028
spec 24529 24396 24530
spec 24516 22244 24531
* 20182 17
= 24533 24396
spec 24504 17 3028
mp 24534 24535 3028
intro 24536
mp 24506 24532 24537
subst 24491 24492 24397 24501 24538
subst 24483 127 1 24484 24539
mp 24433 3028 24540
intro 24541
mp 24428 24476 24542
intro 24543
dne 24544
subst 24395 24397 24401 24427 24545
intro 24546
gen 24547
mp 24387 24390 24548
intro 24549
mp 24377 3028 24550
intro 24551
gen 24552
mp 24282 3028 24553
intro 24554
dne 24555
mp 24365 3028 24556
intro 24557
gen 24558
mp 24285 24350 24559
intro 24560
dne 24561
mp 24278 3028 24562
intro 24563
gen 24564
mp 24211 24267 24565
intro 24566
dne 24567
intro 24568
intro 24569
gen 24570
mp 24226 24263 24571
mp 24214 24218 24572
intro 24573
intro 24574
gen 24575
gen 24576
mp 514 24207 24577
intro 24578
s 148
* 17 24580
+ 24581 5
* 112 24582
s 24583
= 24584 1
* 17 17
* 5 24586
* 1 24587
+ 3041 3064
+ 24588 24589
+ 51 24590
s 419
* 24592 24580
= 1 24593
= 24593 1
+ 51 3064
+ 51 3041
* 24596 24597
+ 51 7750
+ 51 8322
* 24599 24600
= 24601 1
+ 24588 3064
+ 24597 24603
* 5 23354
+ 24605 7750
+ 24600 24606
= 24607 1
+ 3041 24603
+ 51 24609
+ 8322 24606
+ 51 24611
= 24612 302
+ 24605 1
+ 8322 24614
+ 24605 8324
= 24615 24616
+ 15800 8
+ 15800 1
+ 5 24619
= 24618 24620
all 24621
spec 34 3041 3028
spec 24622 24588 24623
spec 24617 3064 24624
refl 24610
law 24626
subst 24613 24609 24590 24625 24627
+ 24600 1
+ 51 8324
= 24629 24630
spec 10887 3041 10888
spec 24631 24603 24632
subst 24608 24610 24591 24628 24633
* 51 24597
* 3064 24597
+ 24635 24636
* 51 24600
* 7750 24600
+ 24638 24639
= 24640 1
+ 24597 24636
+ 24600 24639
= 24643 24629
= 24639 1
+ 3064 24588
+ 1 7750
= 7752 24647
spec 15 3064 3028
spec 24648 24588 24649
* 3064 3041
+ 23633 24651
* 7750 51
* 7750 8322
+ 24653 24654
= 24655 1
+ 3064 24651
+ 7750 24654
= 24658 7752
= 24654 1
* 1 24586
* 5 24661
* 5 23353
* 17 24663
= 24664 1
* 64 24586
spec 16472 24586 16473
* 59 24586
* 69 23353
* 1 23353
= 24669 24670
refl 24668
law 24672
subst 24671 59 64 16508 24673
= 1 24669
spec 84 24586 16513
subst 24675 24668 24662 24676 24673
subst 24665 24668 24666 24674 24677
subst 24665 24666 24588 24667 24678
* 17 3041
* 5 24680
* 112 8322
* 17 24682
= 24683 70
= 24682 1
* 3041 17
spec 8330 17 8332
* 70 17
* 148 112
= 24689 7770
refl 24688
law 24691
subst 24690 70 3041 8338 24692
= 1 24689
spec 7761 17 8343
subst 24694 24688 24680 24695 24692
subst 24685 24688 24686 24693 24696
subst 24685 24686 24661 24687 24697
refl 24681
law 24699
subst 24684 24680 24661 24698 24700
spec 7758 3041 7764
subst 24660 24681 24662 24701 24702
subst 24660 24662 24588 24679 24703
refl 24657
law 24705
subst 24659 24651 24588 24704 24706
+ 1 24654
= 24655 24708
spec 53 3064 3028
refl 24652
law 24711
subst 24709 23633 3064 24710 24712
subst 24656 24657 24646 24707 24713
* 7750 302
+ 24653 7756
= 24715 24716
* 9896 8
* 9896 5
+ 24719 9899
= 24718 24720
all 24721
spec 74 3064 3028
spec 24722 51 24723
spec 24717 3041 24724
subst 24645 24652 24646 24714 24725
subst 24645 24646 24603 24650 24726
refl 24642
law 24728
subst 24644 24636 24603 24727 24729
+ 1 24639
= 24640 24731
= 24638 1
* 51 51
* 51 3041
+ 24734 24735
* 51 8322
+ 24734 24737
= 24738 1
+ 51 24735
+ 51 24737
= 24741 302
spec 56 3041 3028
refl 24740
law 24744
subst 24742 24735 3041 24743 24745
+ 1 24737
= 24738 24747
spec 56 51 3028
refl 24736
law 24750
subst 24748 24734 51 24749 24751
subst 24739 24740 24597 24746 24752
* 51 302
+ 24734 55
= 24754 24755
spec 16408 51 16409
spec 24756 3041 24757
subst 24733 24736 24597 24753 24758
refl 24637
law 24760
subst 24732 24635 24597 24759 24761
subst 24641 24642 24604 24730 24762
* 24599 1
+ 55 7756
= 24764 24765
spec 3075 3064 3076
spec 24766 24597 24767
subst 24602 24637 24604 24763 24768
subst 24602 24604 24591 24634 24769
* 24596 473
* 24599 24580
= 24772 24764
= 24580 1
+ 3041 51
= 8324 9056
spec 15 3041 3028
spec 24776 51 24777
s 3041
+ 8322 51
= 1 24780
= 24780 1
+ 3041 0
s 24783
+ 8322 0
s 24785
= 24786 193
add0 3041
law 24788
refl 24784
law 24790
subst 24787 24783 3041 24789 24791
addS 3041 0
law 24793
subst 24782 24784 24779 24792 24794
refl 24775
law 24796
subst 24781 24775 24779 24795 24797
= 24580 193
refl 473
law 24800
subst 24799 70 3041 8338 24801
subst 24774 24779 24775 24798 24802
subst 24774 24775 24597 24778 24803
refl 24771
law 24805
subst 24773 473 24597 24804 24806
* 1 24580
= 24593 24808
= 24592 1
+ 3064 51
spec 24648 51 24649
s 3064
+ 7750 51
= 1 24814
= 24814 1
+ 3064 0
s 24817
+ 7750 0
s 24819
= 24820 193
add0 3064
law 24822
refl 24818
law 24824
subst 24821 24817 3064 24823 24825
addS 3064 0
law 24827
subst 24816 24818 24813 24826 24828
refl 24811
law 24830
subst 24815 24811 24813 24829 24831
= 24592 193
refl 478
law 24834
subst 24833 69 3064 7773 24835
subst 24810 24813 24811 24832 24836
subst 24810 24811 24596 24812 24837
refl 479
law 24839
subst 24809 478 24596 24838 24840
subst 24595 24771 24598 24807 24841
subst 24595 24598 24591 24770 24842
subst 24594 479 24591 24843 24840
+ 24590 51
+ 8322 7750
+ 24605 24846
+ 24847 51
= 24848 1
+ 51 24589
+ 24588 24850
+ 24605 302
+ 51 24614
= 24852 24853
* 17 23375
+ 24855 8
+ 24855 1
+ 5 24857
= 24856 24858
all 24859
spec 34 24588 3028
spec 24860 51 24861
spec 24854 24589 24862
+ 24589 51
+ 24588 24864
+ 24846 51
+ 24605 24866
= 24867 24614
= 24866 1
+ 3041 24596
+ 8322 302
= 24871 24630
spec 24622 51 24623
spec 24872 3064 24873
+ 3041 24811
+ 8322 24814
= 24876 8324
refl 24875
law 24878
subst 24877 24811 24596 24812 24879
+ 24846 1
+ 8322 7752
= 24881 24882
+ 15800 5
+ 24884 1
= 24885 24618
all 24886
spec 23 3041 3028
spec 24887 3064 24888
spec 24883 51 24889
subst 24869 24875 24870 24880 24890
subst 24869 24870 24850 24874 24891
refl 24865
law 24893
subst 24868 24864 24850 24892 24894
+ 24847 1
+ 24605 24881
= 24896 24897
+ 24855 5
+ 24899 1
= 24900 24856
all 24901
spec 23 24588 3028
spec 24902 24589 24903
spec 24898 51 24904
subst 24849 24865 24851 24895 24905
subst 24849 24851 24591 24863 24906
s 24590
= 1 24848
+ 24590 0
s 24910
+ 24847 0
s 24912
= 24913 193
add0 24590
law 24915
refl 24911
law 24917
subst 24914 24910 24590 24916 24918
addS 24590 0
law 24920
subst 24849 24911 24908 24919 24921
refl 24845
law 24923
subst 24909 24845 24908 24922 24924
= 24584 193
= 24583 1
* 1 3064
+ 24928 5
+ 1 24929
* 17 24930
* 5 7750
+ 24932 17
+ 5 24933
* 112 24934
= 24935 1
* 17 24929
+ 70 24937
* 112 24933
+ 148 24939
= 24940 1
+ 3041 24937
+ 8322 24939
= 24943 8324
= 24939 1
* 17 24928
+ 24946 69
* 112 24932
+ 24948 419
= 24949 1
+ 24588 69
+ 24605 419
= 24952 24614
refl 24951
law 24954
subst 24953 69 3064 7773 24955
+ 1 419
= 24949 24957
= 24948 1
* 17 3064
* 1 24960
* 5 23986
= 24962 59
= 23986 1
* 3064 17
spec 7758 17 7764
* 69 17
= 23992 7770
refl 24967
law 24969
subst 24968 69 3064 7773 24970
= 1 23992
spec 7780 17 7787
subst 24972 24967 24960 24973 24970
subst 24964 24967 24965 24971 24974
subst 24964 24965 24587 24966 24975
refl 24961
law 24977
subst 24963 24960 24587 24976 24978
* 3041 3064
spec 8330 3064 8332
* 70 3064
* 148 7750
= 24983 23352
refl 24982
law 24985
subst 24984 70 3041 8338 24986
= 1 24983
spec 7761 3064 8343
subst 24988 24982 24946 24989 24986
subst 24959 24982 24980 24987 24990
subst 24959 24980 24961 24981 24991
subst 24959 24961 24588 24979 24992
refl 24947
law 24994
subst 24958 24946 24588 24993 24995
subst 24950 24951 24603 24956 24996
+ 24932 1
* 112 24998
+ 24948 324
= 24999 25000
spec 7807 24928 7808
spec 25001 5 25002
subst 24945 24947 24603 24997 25003
refl 24942
law 25005
subst 24944 24937 24603 25004 25006
+ 1 24939
= 24940 25008
refl 24938
law 25010
subst 25009 70 3041 8338 25011
subst 24941 24942 24609 25007 25012
spec 7834 24929 8357
subst 24936 24938 24609 25013 25014
subst 24936 24609 24590 24625 25015
= 24583 324
= 24582 1
+ 24929 1
+ 24933 5
= 25020 1
+ 24928 13
+ 24932 8
+ 5 24998
= 25023 25024
* 17 9896
+ 25026 8
+ 25026 1
+ 5 25028
= 25027 25029
all 25030
spec 34 24928 3028
spec 25031 1 25032
spec 25025 5 25033
+ 24928 8
+ 24932 18
= 25036 24998
refl 25035
law 25038
subst 25037 8 13 22962 25039
+ 24933 1
+ 24932 25
= 25041 25042
+ 25026 5
+ 25044 1
= 25045 25027
all 25046
spec 23 24928 3028
spec 25047 5 25048
spec 25043 1 25049
subst 25021 25035 25022 25040 25050
subst 25021 25022 24930 25034 25051
= 24582 13
= 24581 1
* 5 24597
* 17 24600
= 25056 1
+ 5 24928
spec 3059 24928 3060
* 5 3041
+ 7819 25060
* 17 8322
+ 7821 25062
= 25063 1
+ 5 25060
+ 17 25062
= 25066 25
= 25062 1
* 64 17
spec 16472 17 16473
* 59 17
* 69 112
= 25072 7770
refl 25071
law 25074
subst 25073 59 64 16508 25075
= 1 25072
spec 84 17 16513
subst 25077 25071 25060 25078 25075
subst 25068 25071 25069 25076 25079
subst 25068 25069 24928 25070 25080
refl 25065
law 25082
subst 25067 25060 24928 25081 25083
+ 1 25062
= 25063 25085
refl 25061
law 25087
subst 25086 7819 5 7825 25088
subst 25064 25065 25058 25084 25089
spec 7831 3041 7837
subst 25057 25061 25058 25090 25091
subst 25057 25058 24929 25059 25092
= 24581 70
refl 474
law 25095
subst 25094 473 24597 24804 25096
subst 25054 25055 24929 25093 25097
refl 475
law 25099
subst 25053 474 24929 25098 25100
subst 25018 25019 24930 25052 25101
refl 476
law 25103
subst 25017 475 24930 25102 25104
subst 24927 24931 24590 25016 25105
refl 477
law 25107
subst 24926 476 24590 25106 25108
subst 24585 24908 24845 24925 25109
subst 24585 24845 24591 24907 25110
subst 24585 24591 479 24844 25111
gen 25112
gen 25113
gen 25114
mp 483 24579 25115
intro 25116
* 19577 5
* 20182 1
s 25119
= 25118 25120
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
all 25125
imp 25126 89
= 58 435
imp 25128 89
all 25129
spec 20934 193 3028
spec 306 1 3028
mp 306 25131 25132
imp 706 186
imp 6819 25134
spec 24249 17 24250
spec 25135 112 25136
+ 193 5
= 25138 17
spec 492 5 3028
+ 6 17
= 25141 1
+ 51 13
+ 168 5
= 1 25144
= 25144 1
+ 5297 5
= 25147 1
+ 51 18
= 25149 302
refl 10885
law 25151
subst 25150 8 13 22962 25152
+ 5297 1
+ 51 25
= 25154 25155
spec 10887 5 10888
spec 25156 1 25157
subst 25148 10885 25143 25153 25158
= 25144 13
= 168 1
spec 3059 51 3060
= 1 2287
= 2287 1
= 5325 193
refl 3096
law 25166
subst 25165 3095 5 14060 25167
addS 5 0
law 25169
subst 25164 3096 6 25168 25170
refl 3042
law 25172
subst 25163 3042 6 25171 25173
subst 25161 3042 3055 25162 25174
refl 7
law 25176
subst 25160 6 3055 25175 25177
subst 25146 10884 25143 25159 25178
subst 25145 7 25143 25179 25177
+ 302 5
spec 10887 1 10888
spec 10886 5 25182
= 25141 42
refl 25138
law 25185
subst 25184 193 302 3109 25186
subst 25142 25181 25143 25183 25187
subst 25142 25143 7 25180 25188
subst 25142 7 17 3028 25189
mp 25139 25140 25190
intro 25191
mp 494 25137 25192
mp 1770 25193 3028
mp 2655 25133 25194
* 21076 5
s 24502
= 25196 25197
imp 25198 89
all 25199
imp 25200 89
imp 25201 89
all 25202
imp 25203 89
* 19577 1
* 19576 19576
* 19576 25206
s 25207
= 25205 25208
imp 25209 89
all 25210
= 302 19576
imp 25212 89
all 25213
imp 25214 89
spec 417 451 3028
spec 14438 435 14439
mp 14428 25217 5069
mp 20981 25218 3028
mp 25215 25216 25219
* 634 761
s 25221
* 25222 5
s 24487
= 25223 25224
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
* 632 21075
* 9043 25232
+ 25233 5
* 21076 25234
= 25235 25197
imp 25236 89
all 25237
imp 25238 89
* 369 19576
* 2161 25240
+ 25241 1
spec 25229 25242 3028
* 19577 25242
* 20182 25241
s 25245
= 25244 25246
spec 25237 25241 3028
= 25235 1
* 19577 25241
+ 25250 25205
* 21076 25233
+ 25252 25196
= 25253 1
+ 25250 25208
* 21075 21075
* 21075 25256
s 25257
+ 25252 25258
= 25259 1
* 584 25241
s 25261
+ 25250 25262
* 20120 25233
s 25264
+ 25252 25265
= 25266 1
+ 19577 584
* 25268 25241
s 25269
+ 21076 20120
* 25271 25233
s 25272
* 1 25233
s 25274
= 25273 25275
= 1 20211
= 20211 1
+ 369 168
* 25279 583
s 25280
+ 632 369
* 25282 590
s 25283
= 25284 1
+ 19576 584
s 25286
= 1 25271
+ 21076 1
+ 21075 1
s 25290
= 25289 25291
spec 11 19576 3028
spec 25292 584 25293
refl 25268
law 25295
subst 25288 25268 25287 25294 25296
= 25284 193
* 25282 1
+ 642 374
= 25299 25300
+ 634 5
* 25302 1
+ 14565 59
= 25303 25304
all 25305
spec 80 369 3028
spec 25306 168 25307
spec 25301 583 25308
refl 25281
law 25310
subst 25298 25280 25286 25309 25311
subst 25285 25287 25268 25297 25312
s 7768
= 20211 25314
s 1455
= 1 25282
addS 369 17
law 25318
refl 25279
law 25320
subst 25317 25279 25316 25319 25321
= 634 193
+ 632 112
= 1 25324
refl 1455
law 25326
subst 25325 1455 127 3028 25327
refl 632
law 25329
subst 25323 127 1455 25328 25330
subst 22932 25316 25279 25322 25331
refl 20182
law 25333
subst 25315 632 25279 25332 25334
subst 25278 25281 25268 25313 25335
subst 25277 20182 25268 25336 25334
refl 25270
law 25338
subst 25276 25268 20182 25337 25339
+ 25250 25261
s 25341
+ 25252 25264
s 25343
= 25344 193
= 1 25272
* 25271 1
* 21076 1
* 20120 1
+ 25348 25349
= 25347 25350
+ 25222 5
* 25352 1
* 25222 1
+ 25354 59
= 25353 25355
all 25356
spec 80 19577 3028
spec 25357 584 25358
spec 25351 25241 25359
refl 25269
law 25361
subst 25346 25269 25341 25360 25362
refl 25342
law 25364
subst 25345 25341 25269 25363 25365
addS 25250 25261
law 25367
subst 25267 25342 25270 25366 25368
subst 25267 25270 25246 25340 25369
+ 25252 193
= 25259 25371
= 1 25264
= 25264 1
* 168 2161
* 583 25240
* 25375 25376
* 590 25232
* 1 25378
= 25379 25257
* 369 9043
= 1 25381
= 25381 1
* 369 267
* 632 19341
= 25385 642
refl 25384
law 25387
subst 25386 267 583 3028 25388
+ 24932 8322
+ 3064 25390
+ 5 25391
= 1 25385
= 25385 1
+ 5 3064
* 3781 25395
* 4383 23356
= 25397 1
+ 25395 25390
+ 23356 1
+ 17 7752
= 25400 25401
spec 22697 3064 22698
spec 25402 25390 25403
* 51 25395
* 112 25395
+ 25405 25406
* 51 23356
* 127 23356
+ 25408 25409
= 25410 1
+ 25395 25406
+ 23356 25409
= 25413 25400
= 25409 1
+ 8322 24932
+ 1 15800
= 24619 25417
spec 15 8322 3028
spec 25418 24932 25419
* 112 3064
+ 148 25421
* 127 7750
+ 146 25423
= 25424 1
+ 8322 25421
+ 15800 25423
= 25427 24619
= 25423 1
* 5 419
* 17 6343
= 25431 70
refl 25430
law 25433
subst 25432 419 7750 23693 25434
* 8322 17
* 15800 1
* 17 6431
= 25437 25438
spec 7762 112 7763
spec 25439 17 25440
* 148 17
* 146 112
= 25443 7770
refl 25442
law 25445
subst 25444 148 8322 9394 25446
= 1 25443
* 146 1
* 127 70
= 25449 25450
spec 16249 5 16250
spec 25451 17 25452
subst 25448 25442 25421 25453 25446
subst 25429 25442 25436 25447 25454
subst 25429 25436 25430 25441 25455
subst 25429 25430 24932 25435 25456
refl 25426
law 25458
subst 25428 25421 24932 25457 25459
+ 1 25423
= 25424 25461
refl 25422
law 25463
subst 25462 148 8322 9394 25464
subst 25425 25426 25416 25460 25465
* 127 25
+ 146 6431
= 25467 25468
* 435 8
+ 9649 8378
= 25470 25471
all 25472
spec 74 112 3028
spec 25473 5 25474
spec 25469 3064 25475
subst 25415 25422 25416 25466 25476
subst 25415 25416 25390 25420 25477
refl 25412
law 25479
subst 25414 25406 25390 25478 25480
+ 1 25409
= 25410 25482
= 25408 1
+ 233 7857
+ 3063 7860
= 25486 1
+ 5 7857
+ 17 7860
= 25489 25
refl 25488
law 25491
subst 25490 7857 3064 7916 25492
+ 1 7860
= 25486 25494
refl 25485
law 25496
subst 25495 233 5 3068 25497
subst 25487 25488 25395 25493 25498
spec 24087 3064 24088
subst 25484 25485 25395 25499 25500
refl 25407
law 25502
subst 25483 25405 25395 25501 25503
subst 25411 25412 25399 25481 25504
spec 9406 25395 9407
subst 25398 25407 25399 25505 25506
subst 25398 25399 25392 25404 25507
* 3781 267
* 4383 19341
= 25510 9404
= 19341 1
* 5297 5
* 3781 17
= 25514 1
+ 233 69
+ 3063 419
= 25517 1
+ 5 69
+ 17 419
= 25520 25
refl 25519
law 25522
subst 25521 69 3064 7773 25523
= 25517 24957
refl 25516
law 25526
subst 25525 233 5 3068 25527
subst 25518 25519 25395 25524 25528
= 24161 24164
spec 3075 17 3076
spec 25530 5 25531
subst 25515 25516 25395 25529 25532
= 19341 3041
refl 267
law 25535
subst 25534 168 5297 5338 25536
subst 25512 25513 25395 25533 25537
refl 25509
law 25539
subst 25511 267 25395 25538 25540
* 1 19341
= 25385 25542
subst 25543 369 3781 3805 25388
subst 25394 25509 25396 25541 25544
subst 25394 25396 25392 25508 25545
subst 25393 25384 25392 25546 25388
* 5297 9380
+ 17 15800
* 3781 25549
= 25550 1
+ 3064 24932
+ 9380 25552
+ 7750 25026
+ 25549 25554
= 25555 1
+ 8322 25552
+ 5 25557
+ 15800 25554
+ 17 25559
= 25560 25
= 25559 1
+ 3064 25416
+ 15800 25026
+ 7750 25564
= 25565 7752
refl 25563
law 25567
subst 25566 25416 25390 25420 25568
+ 15800 7752
+ 7750 24619
= 25570 25571
+ 15759 8
+ 15759 1
+ 5 25574
= 25573 25575
all 25576
spec 34 8322 3028
spec 25577 3064 25578
spec 25572 24932 25579
subst 25562 25563 25391 25569 25580
refl 25558
law 25582
subst 25561 25557 25391 25581 25583
+ 25549 1
+ 17 24619
= 25585 25586
spec 22697 8322 22698
spec 25587 25552 25588
subst 25556 25558 25392 25584 25589
* 51 9380
* 17 9380
+ 25591 25592
* 51 25549
* 112 25549
+ 25594 25595
= 25596 1
+ 9380 25592
+ 25549 25595
= 25599 25585
= 25595 1
+ 69 25062
* 112 15800
+ 419 25603
= 25604 1
+ 3064 25062
+ 7750 25603
= 25607 7752
= 25603 1
* 3064 112
spec 7758 112 7764
* 419 127
= 25612 9391
refl 25072
law 25614
subst 25613 69 3064 7773 25615
= 1 25612
spec 7780 112 7787
subst 25617 25072 25062 25618 25615
subst 25609 25072 25610 25616 25619
subst 25609 25610 24932 25611 25620
refl 25606
law 25622
subst 25608 25062 24932 25621 25623
+ 1 25603
= 25604 25625
refl 25602
law 25627
subst 25626 69 3064 7773 25628
subst 25605 25606 25552 25624 25629
spec 7803 8322 7809
subst 25601 25602 25552 25630 25631
refl 25598
law 25633
subst 25600 25592 25552 25632 25634
+ 1 25595
= 25596 25636
= 25594 1
+ 233 24737
* 51 15800
+ 3063 25640
= 25641 1
+ 5 24737
+ 17 25640
= 25644 25
spec 56 8322 3028
refl 25643
law 25647
subst 25645 24737 8322 25646 25648
+ 1 25640
= 25641 25650
refl 25639
law 25652
subst 25651 233 5 3068 25653
subst 25642 25643 9380 25649 25654
spec 24087 8322 24088
subst 25638 25639 9380 25655 25656
refl 25593
law 25658
subst 25637 25591 9380 25657 25659
subst 25597 25598 25553 25635 25660
spec 25530 9380 25531
subst 25551 25593 25553 25661 25662
subst 25551 25553 25392 25590 25663
* 5297 2161
* 3781 9043
= 25666 24161
refl 25665
law 25668
subst 25667 2161 9380 9414 25669
* 1 9043
= 25381 25671
refl 25375
law 25673
subst 25672 168 5297 5338 25674
subst 25383 25665 25548 25670 25675
subst 25383 25548 25392 25664 25676
subst 25383 25392 25384 25547 25677
subst 25383 25384 19576 25389 25678
subst 25382 25375 19576 25679 25674
* 21075 1
= 25681 25257
= 1 25378
= 25378 1
* 583 369
* 25685 19576
* 590 632
* 25687 21075
* 1 21075
= 25688 25689
spec 7874 369 7875
refl 25686
law 25692
subst 25690 25685 19576 25691 25693
= 1 25688
* 25687 1
* 590 642
= 25696 25697
spec 7903 369 7904
spec 25698 19576 25699
subst 25695 25686 25376 25700 25693
subst 25684 25686 25206 25694 25701
refl 25376
law 25703
subst 25683 25376 25206 25702 25704
refl 25207
law 25706
subst 25682 25206 25376 25705 25707
subst 25380 19576 25375 25680 25708
* 9043 1
* 20120 25710
* 25381 7873
= 25711 25712
* 20166 59
* 639 9678
= 25714 25715
all 25716
* 7317 59
* 1376 70
= 25718 25719
all 25720
all 25721
spec 425 168 3028
spec 25722 583 25723
spec 25717 2161 25724
spec 25713 25240 25725
subst 25374 25377 25207 25709 25726
refl 25261
law 25728
subst 25373 25261 25207 25727 25729
refl 25255
law 25731
subst 25372 25207 25261 25730 25732
subst 25260 25263 25246 25370 25733
+ 25252 1
= 25253 25735
refl 25251
law 25737
subst 25736 25205 25208 3028 25738
subst 25254 25255 25246 25734 25739
+ 25233 1
* 21076 25741
+ 25252 25348
= 25742 25743
* 25222 8
+ 25223 25354
= 25745 25746
all 25747
spec 74 19577 3028
spec 25748 25241 25749
spec 25744 1 25750
subst 25249 25251 25246 25740 25751
mp 25247 25248 25752
intro 25753
mp 25239 25243 25754
intro 25755
mp 25231 3028 25756
intro 25757
gen 25758
mp 25211 25220 25759
intro 25760
dne 25761
mp 25204 3028 25762
intro 25763
gen 25764
mp 25130 25195 25765
intro 25766
dne 25767
mp 25127 3028 25768
intro 25769
gen 25770
mp 449 3028 25771
intro 25772
dne 25773
intro 25774
intro 25775
intro 25776
intro 25777
gen 25778
gen 25779
gen 25780
gen 25781
mp 472 25117 25782
intro 25783
* 6343 69
= 25785 1
* 112 83
* 112 69
* 127 25788
= 25789 1
* 112 16471
* 146 148
= 1 25792
spec 25451 70 25452
refl 421
law 25795
subst 25793 421 25791 25794 25796
= 25789 6431
= 25788 1
* 17 148
= 1 25800
= 25800 1
= 25800 70
refl 16471
law 25804
subst 25803 70 3041 8338 25805
subst 25802 25060 24928 25081 25806
subst 25801 16471 24928 25807 25805
* 17 64
= 25421 1
* 1 69
= 25430 59
refl 25811
law 25813
subst 25812 69 3064 7773 25814
* 3041 5
spec 8330 5 8332
* 70 5
= 25442 3041
refl 25818
law 25820
subst 25819 70 3041 8338 25821
= 1 25442
spec 7761 5 8343
subst 25823 25818 25809 25824 25821
subst 25810 25818 25816 25822 25825
subst 25810 25816 25811 25817 25826
subst 25810 25811 24928 25815 25827
= 25788 324
refl 83
law 25830
subst 25829 59 64 16508 25831
subst 25799 25809 24928 25828 25832
subst 25799 24928 16471 25808 25833
refl 25787
law 25835
subst 25798 83 16471 25834 25836
subst 25790 25791 421 25797 25837
spec 24001 59 24002
subst 25786 25787 421 25838 25839
gen 25840
gen 25841
gen 25842
gen 25843
mp 426 25784 25844
intro 25845
spec 408 1 3028
mp 315 25847 3028
* 17 24586
s 25849
= 1403 25850
imp 25851 89
all 25852
imp 25853 89
s 59
* 6 25855
= 25856 412
spec 25852 25855 3028
s 64
* 193 25859
* 1 1
* 1 25861
s 25862
= 25860 25863
subst 6345 5 193 3028 6429
* 6 5
s 25866
* 19812 25867
= 25868 1
+ 25861 25862
+ 25861 25870
+ 25861 25871
+ 1 25872
+ 1 25873
+ 1 25874
+ 51 25875
+ 51 25876
* 193 193
* 193 25878
s 25879
* 6 6
* 6 25881
s 25882
= 1 25883
= 25883 1
+ 25876 51
+ 410 411
+ 410 25887
+ 410 25888
+ 5 25889
+ 5 25890
+ 5 25891
+ 51 25892
+ 25893 51
= 25894 1
+ 25875 51
+ 51 25896
+ 25892 51
+ 51 25898
= 25899 302
= 25898 1
+ 51 25874
+ 1 25902
spec 24117 25874 24119
+ 25874 51
+ 1 25905
+ 25891 51
+ 5 25907
= 25908 8
= 25907 1
+ 51 25873
+ 1 25911
spec 24117 25873 24119
+ 25873 51
+ 1 25914
+ 25890 51
+ 5 25916
= 25917 8
= 25916 1
+ 51 25872
+ 1 25920
spec 24117 25872 24119
+ 25872 51
+ 1 25923
+ 25889 51
+ 5 25925
= 25926 8
= 25925 1
+ 51 25871
+ 25861 25929
+ 410 302
+ 410 1
+ 51 25932
= 25931 25933
+ 24586 8
+ 24586 1
+ 5 25936
= 25935 25937
all 25938
spec 34 25861 3028
spec 25939 51 25940
spec 25934 25871 25941
+ 25871 51
+ 25861 25943
+ 25888 51
+ 410 25945
= 25946 25932
= 25945 1
+ 51 25870
+ 25861 25949
spec 25934 25870 25941
+ 25870 51
+ 25861 25952
+ 25887 51
+ 410 25954
= 25955 25932
= 25954 1
+ 51 25862
+ 25861 25958
spec 25934 25862 25941
+ 25862 51
+ 25861 25961
+ 411 51
+ 410 25963
= 25964 25932
+ 411 1
+ 1 411
= 25966 25967
spec 15 25862 3028
spec 25968 51 25969
refl 25962
law 25971
subst 25965 25961 25958 25970 25972
+ 25887 1
+ 410 25966
= 25974 25975
+ 24586 5
+ 25977 1
= 25978 25935
all 25979
spec 23 25861 3028
spec 25980 25862 25981
spec 25976 51 25982
subst 25957 25962 25959 25973 25983
subst 25957 25959 25949 25960 25984
refl 25953
law 25986
subst 25956 25952 25949 25985 25987
+ 25888 1
+ 410 25974
= 25989 25990
spec 25980 25870 25981
spec 25991 51 25992
subst 25948 25953 25950 25988 25993
subst 25948 25950 25929 25951 25994
refl 25944
law 25996
subst 25947 25943 25929 25995 25997
+ 25889 1
+ 410 25989
= 25999 26000
spec 25980 25871 25981
spec 26001 51 26002
subst 25928 25944 25930 25998 26003
subst 25928 25930 25920 25942 26004
refl 25924
law 26006
subst 25927 25923 25920 26005 26007
+ 25890 1
+ 5 25999
= 26009 26010
spec 22 25872 22738
spec 26011 51 26012
subst 25919 25924 25921 26008 26013
subst 25919 25921 25911 25922 26014
refl 25915
law 26016
subst 25918 25914 25911 26015 26017
+ 25891 1
+ 5 26009
= 26019 26020
spec 22 25873 22738
spec 26021 51 26022
subst 25910 25915 25912 26018 26023
subst 25910 25912 25902 25913 26024
refl 25906
law 26026
subst 25909 25905 25902 26025 26027
+ 25892 1
+ 5 26019
= 26029 26030
spec 22 25874 22738
spec 26031 51 26032
subst 25901 25906 25903 26028 26033
subst 25901 25903 25876 25904 26034
refl 25897
law 26036
subst 25900 25896 25876 26035 26037
+ 25893 1
+ 51 26029
= 26039 26040
spec 10887 25875 10888
spec 26041 51 26042
subst 25895 25897 25877 26038 26043
s 25876
= 1 25894
+ 25876 0
s 26047
+ 25893 0
s 26049
= 26050 193
add0 25876
law 26052
refl 26048
law 26054
subst 26051 26047 25876 26053 26055
addS 25876 0
law 26057
subst 25895 26048 26045 26056 26058
refl 25886
law 26060
subst 26046 25886 26045 26059 26061
= 25883 193
= 25882 1
+ 1 25861
+ 1 26065
+ 51 26066
* 302 26067
+ 5 410
+ 5 26069
+ 51 26070
* 3055 26071
= 26072 1
+ 1 25871
+ 26067 26074
+ 5 25888
+ 26071 26076
= 26077 1
+ 26066 26074
+ 51 26079
+ 26070 26076
+ 51 26081
= 26082 302
= 26081 1
+ 26065 26074
+ 1 26085
+ 26069 26076
+ 5 26087
= 26088 8
= 26087 1
+ 25861 26074
+ 1 26091
+ 410 26076
+ 5 26093
= 26094 8
+ 410 8
+ 5 25932
= 26096 26097
spec 25939 1 25940
spec 26098 25871 26099
refl 26092
law 26101
subst 26095 26091 25873 26100 26102
+ 26069 1
= 26104 26097
spec 22 25861 22738
spec 26105 26074 26106
subst 26090 26092 25874 26103 26107
refl 26086
law 26109
subst 26089 26085 25874 26108 26110
+ 26070 1
+ 5 26104
= 26112 26113
spec 22 26065 22738
spec 26114 26074 26115
subst 26084 26086 25875 26111 26116
refl 26080
law 26118
subst 26083 26079 25875 26117 26119
+ 26071 1
+ 51 26112
= 26121 26122
spec 10887 26066 10888
spec 26123 26074 26124
subst 26078 26080 25876 26120 26125
* 51 26067
* 1 26067
+ 26127 26128
* 51 26071
* 5 26071
+ 26130 26131
= 26132 1
+ 26067 26128
+ 26071 26131
= 26135 26121
= 26131 1
* 1 26066
+ 52 26138
* 5 26070
+ 7819 26140
= 26141 1
+ 1 26138
+ 5 26140
= 26144 8
= 26140 1
* 1 26065
+ 25861 26147
* 5 26069
+ 410 26149
= 26150 25932
* 5 8
+ 410 59
= 26152 26153
spec 73 1 8264
spec 26154 25861 26155
refl 26148
law 26157
subst 26151 26147 25870 26156 26158
spec 26154 26065 26155
subst 26146 26148 25871 26159 26160
refl 26143
law 26162
subst 26145 26138 25871 26161 26163
+ 1 26140
= 26141 26165
refl 26139
law 26167
subst 26166 52 1 8257 26168
subst 26142 26143 26074 26164 26169
spec 8263 26066 8265
subst 26137 26139 26074 26170 26171
refl 26134
law 26173
subst 26136 26128 26074 26172 26174
+ 1 26131
= 26132 26176
= 26130 1
* 51 26066
+ 24734 26179
* 51 26070
+ 24734 26181
= 26182 1
+ 51 26179
+ 51 26181
= 26185 302
= 26181 1
* 51 26065
+ 55 26188
* 51 26069
+ 233 26190
= 26191 1
+ 1 26188
+ 5 26190
= 26194 8
= 26190 1
* 51 25861
+ 55 26197
* 51 410
+ 233 26199
= 26200 1
+ 1 26197
+ 5 26199
= 26203 8
spec 56 25861 3028
refl 26202
law 26206
subst 26204 26197 25861 26205 26207
+ 1 26199
= 26200 26209
refl 26198
law 26211
subst 26210 55 1 16907 26212
subst 26201 26202 26065 26208 26213
spec 16408 1 16409
spec 16407 25861 26215
subst 26196 26198 26065 26214 26216
refl 26193
law 26218
subst 26195 26188 26065 26217 26219
+ 1 26190
= 26191 26221
refl 26189
law 26223
subst 26222 55 1 16907 26224
subst 26192 26193 26066 26220 26225
spec 16407 26065 26215
subst 26187 26189 26066 26226 26227
refl 26184
law 26229
subst 26186 26179 26066 26228 26230
+ 1 26181
= 26182 26232
refl 26180
law 26234
subst 26233 24734 51 24749 26235
subst 26183 26184 26067 26231 26236
spec 24756 26066 24757
subst 26178 26180 26067 26237 26238
refl 26129
law 26240
subst 26177 26127 26067 26239 26241
subst 26133 26134 26075 26175 26242
spec 3074 26067 3077
subst 26073 26129 26075 26243 26244
subst 26073 26075 25876 26126 26245
* 302 25878
* 3055 25881
= 26248 3072
= 25881 1
* 302 302
* 3055 3055
= 26252 1
+ 302 26065
spec 10886 26065 25182
* 1 302
+ 24754 26256
* 51 3055
* 5 3055
+ 26258 26259
= 26260 1
+ 302 26256
+ 3055 26259
= 26263 10884
= 26259 1
+ 52 25861
+ 7819 410
+ 1 410
= 26267 26268
refl 26266
law 26270
subst 26269 52 1 8257 26271
spec 8263 1 8265
subst 26265 26266 26065 26272 26273
refl 26262
law 26275
subst 26264 26256 26065 26274 26276
+ 1 26259
= 26260 26278
= 26258 1
+ 24734 233
= 26281 1
+ 51 55
+ 51 233
= 26284 302
refl 26283
law 26286
subst 26285 55 1 16907 26287
+ 1 233
= 26281 26289
refl 24755
law 26291
subst 26290 24734 51 24749 26292
subst 26282 26283 302 26288 26293
spec 24756 1 24757
subst 26280 24755 302 26294 26295
refl 26257
law 26297
subst 26279 24754 302 26296 26298
subst 26261 26262 26254 26277 26299
spec 3074 302 3077
subst 26253 26257 26254 26300 26301
subst 26253 26254 26067 26255 26302
* 302 193
* 3055 6
= 26305 3072
refl 26304
law 26307
subst 26306 193 302 3109 26308
* 1 6
= 25881 26310
refl 25878
law 26312
subst 26311 193 302 3109 26313
subst 26250 26304 26251 26309 26314
subst 26250 26251 26067 26303 26315
refl 26247
law 26317
subst 26249 25878 26067 26316 26318
* 1 25881
= 25882 26320
refl 25879
law 26322
subst 26321 193 302 3109 26323
subst 26064 26247 26068 26319 26324
subst 26064 26068 25876 26246 26325
refl 25880
law 26327
subst 26063 25879 25876 26326 26328
subst 25885 26045 25886 26062 26329
subst 25885 25886 25877 26044 26330
subst 25884 25880 25877 26331 26328
+ 51 302
+ 51 26065
* 26333 26334
+ 51 3055
+ 51 26069
* 26336 26337
= 26338 1
+ 1 26074
+ 51 26340
+ 26334 26341
+ 5 26076
+ 51 26343
+ 26337 26344
= 26345 1
+ 26065 26341
+ 51 26347
+ 26069 26344
+ 51 26349
= 26350 302
= 26349 1
+ 25861 26341
+ 1 26353
+ 410 26344
+ 5 26355
= 26356 8
= 26355 1
+ 25861 26340
+ 51 26359
+ 410 26343
+ 51 26361
= 26362 302
= 26361 1
spec 26098 26074 26099
subst 26364 26092 25874 26103 26365
refl 26360
law 26367
subst 26363 26359 25874 26366 26368
spec 25934 26340 25941
subst 26358 26360 25902 26369 26370
refl 26354
law 26372
subst 26357 26353 25902 26371 26373
spec 26105 26341 26106
subst 26352 26354 25903 26374 26375
subst 26352 25903 25876 25904 26376
refl 26348
law 26378
subst 26351 26347 25876 26377 26379
+ 26337 1
+ 51 26104
= 26381 26382
spec 10887 26065 10888
spec 26383 26341 26384
subst 26346 26348 25877 26380 26385
* 51 26334
* 302 26334
+ 26387 26388
* 51 26337
* 3055 26337
+ 26390 26391
= 26392 1
+ 26334 26388
+ 26337 26391
= 26395 26381
= 26391 1
+ 1 25870
+ 26334 26398
+ 5 25887
+ 26337 26400
= 26401 1
+ 26065 26398
+ 51 26403
+ 26069 26400
+ 51 26405
= 26406 302
= 26405 1
+ 25861 26398
+ 1 26409
+ 410 26400
+ 5 26411
= 26412 8
spec 26098 25870 26099
refl 26410
law 26415
subst 26413 26409 26074 26414 26416
spec 26105 26398 26106
subst 26408 26410 26340 26417 26418
refl 26404
law 26420
subst 26407 26403 26340 26419 26421
spec 26383 26398 26384
subst 26402 26404 26341 26422 26423
* 1 26334
+ 26387 26425
* 5 26337
+ 26390 26427
= 26428 1
+ 26334 26425
+ 26337 26427
= 26431 26381
= 26427 1
+ 52 26147
+ 7819 26149
= 26435 1
+ 1 26147
+ 5 26149
= 26438 8
refl 26437
law 26440
subst 26439 26147 25870 26156 26441
+ 1 26149
= 26435 26443
refl 26434
law 26445
subst 26444 52 1 8257 26446
subst 26436 26437 26398 26442 26447
spec 8263 26065 8265
subst 26433 26434 26398 26448 26449
refl 26430
law 26451
subst 26432 26425 26398 26450 26452
+ 1 26427
= 26428 26454
= 26390 1
+ 24734 26188
+ 24734 26190
= 26458 1
+ 51 26188
+ 51 26190
= 26461 302
refl 26460
law 26463
subst 26462 26188 26065 26217 26464
= 26458 26221
refl 26457
law 26467
subst 26466 24734 51 24749 26468
subst 26459 26460 26334 26465 26469
spec 24756 26065 24757
subst 26456 26457 26334 26470 26471
refl 26426
law 26473
subst 26455 26387 26334 26472 26474
subst 26429 26430 26399 26453 26475
spec 3074 26334 3077
subst 26397 26426 26399 26476 26477
subst 26397 26399 26341 26424 26478
refl 26394
law 26480
subst 26396 26388 26341 26479 26481
+ 1 26391
= 26392 26483
refl 26389
law 26485
subst 26484 26387 26334 26472 26486
subst 26393 26394 26342 26482 26487
* 26336 1
+ 55 3072
= 26489 26490
spec 3075 302 3076
spec 26491 26334 26492
subst 26339 26389 26342 26488 26493
subst 26339 26342 25877 26386 26494
* 193 1
s 26496
* 26333 26497
* 26336 25867
= 26499 26489
= 25867 1
+ 26065 51
+ 26069 51
= 26503 1
+ 51 25861
+ 1 26505
spec 24117 25861 24119
+ 25861 51
+ 1 26508
+ 410 51
+ 5 26510
= 26511 8
= 25932 26268
spec 15 25861 3028
spec 26513 51 26514
refl 26509
law 26516
subst 26512 26508 26505 26515 26517
spec 26105 51 26106
subst 26504 26509 26506 26518 26519
subst 26504 26506 26334 26507 26520
s 26065
= 1 26503
+ 26065 0
s 26524
+ 26069 0
s 26526
= 26527 193
add0 26065
law 26529
refl 26525
law 26531
subst 26528 26524 26065 26530 26532
addS 26065 0
law 26534
subst 26504 26525 26522 26533 26535
refl 26502
law 26537
subst 26523 26502 26522 26536 26538
= 25867 193
= 25866 1
* 302 1
* 3055 5
= 26543 1
+ 55 25861
+ 233 410
= 26546 26268
refl 26545
law 26548
subst 26547 55 1 16907 26549
spec 3074 1 3077
subst 26544 26545 26065 26550 26551
= 25866 64
refl 26496
law 26554
subst 26553 193 302 3109 26555
subst 26541 26542 26065 26552 26556
refl 26497
law 26558
subst 26540 26496 26065 26557 26559
subst 26501 26522 26502 26539 26560
subst 26501 26502 26334 26521 26561
refl 26498
law 26563
subst 26500 26497 26334 26562 26564
* 1 25867
= 25868 26566
s 193
= 19812 1
+ 302 51
+ 3055 51
= 26571 1
+ 51 3037
+ 51 3042
= 26574 302
refl 26573
law 26576
subst 26575 3037 302 3083 26577
spec 10886 51 25182
subst 26572 26573 26333 26578 26579
s 302
= 1 26571
+ 302 0
s 26583
+ 3055 0
s 26585
= 26586 193
add0 302
law 26588
refl 26584
law 26590
subst 26587 26583 302 26589 26591
addS 302 0
law 26593
subst 26572 26584 26581 26592 26594
refl 26570
law 26596
subst 26582 26570 26581 26595 26597
= 19812 193
refl 26568
law 26600
subst 26599 193 302 3109 26601
subst 26569 26581 26570 26598 26602
subst 26569 26570 26333 26580 26603
* 26568 26497
refl 26605
law 26606
subst 26567 26568 26333 26604 26607
subst 25869 26498 26335 26565 26608
subst 25869 26335 25877 26495 26609
subst 25869 25877 25880 26332 26610
subst 25864 193 5 25865 26611
mp 25857 25858 26612
intro 26613
mp 25854 3028 26614
intro 26615
gen 26616
mp 196 25848 26617
intro 26618
dne 26619
intro 26620
gen 26621
mp 418 25846 26622
intro 26623
spec 9483 1 9484
mp 315 26625 3028
mp 9481 26626 12294
intro 26627
mp 192 12306 26628
intro 26629
gen 26630
mp 409 26624 26631
intro 26632
imp 396 89
all 26634
= 21458 17
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
imp 687 26640
imp 26641 89
imp 26642 89
all 26643
imp 26644 89
spec 386 3110 3028
spec 26645 17 26646
imp 695 89
all 26648
imp 26649 89
spec 26648 1 3028
imp 21465 695
* 452 1
+ 26653 5
= 26654 583
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
imp 19306 26659
imp 26660 89
imp 26661 19315
all 26662
= 389 590
imp 26664 89
all 26665
imp 26666 89
imp 26667 89
imp 257 26668
imp 26669 89
= 590 259
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
imp 257 26675
imp 26676 89
imp 26670 26677
all 26678
all 26679
spec 400 112 3028
spec 26680 17 26681
spec 26663 5 26682
spec 26652 1 26683
mp 396 26684 3028
mp 266 26651 26685
intro 26686
mp 26650 3028 26687
intro 26688
gen 26689
mp 26635 26647 26690
intro 26691
dne 26692
gen 26693
gen 26694
gen 26695
mp 407 26633 26696
intro 26697
mp 395 3028 21604
intro 26699
dne 26700
mp 257 3028 26701
mp 393 3028 3028
intro 26703
intro 26704
mp 395 3028 26705
intro 26706
dne 26707
spec 535 1 3028
= 1 21617
subst 26710 389 127 3028 21625
subst 6342 389 259 21626 26711
mp 260 26709 26712
intro 26713
mp 537 3028 26714
intro 26715
gen 26716
mp 392 26708 26717
intro 26718
dne 26719
mp 263 26702 26720
intro 26721
intro 26722
gen 26723
gen 26724
gen 26725
gen 26726
mp 401 26698 26727
intro 26728
= 375 168
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
imp 373 26734
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 385 26739
all 26740
= 7 168
imp 26742 89
all 26743
imp 26744 89
+ 1403 5
= 26746 0
imp 26747 89
all 26748
imp 26749 89
imp 26750 89
imp 26745 26751
imp 26752 89
imp 26753 89
all 26754
imp 26755 89
ind 385
+ 58 0
= 26758 0
imp 26759 89
all 26760
imp 26761 89
imp 26762 89
imp 306 26763
imp 26764 89
spec 26754 0 3028
mp 306 3028 25132
* 193 0
+ 26768 0
= 26769 0
spec 26760 0 3028
* 6 0
+ 26772 0
= 26773 1
mul0 193
law 26775
add0 26768
law 26777
subst 26774 26768 0 26776 26778
mp 26770 26771 26779
intro 26780
mp 26762 26767 26781
intro 26782
mp 26765 26766 26783
intro 26784
mp 26756 26757 26785
+ 642 5
= 26787 369
imp 26788 89
all 26789
imp 26790 89
imp 26791 89
imp 5068 26792
imp 26793 89
imp 26794 89
all 26795
imp 26796 89
mp 379 3028 3028
intro 26798
intro 26799
mp 381 3028 26800
intro 26801
dne 26802
+ 14565 5
= 26804 632
imp 26805 89
all 26806
imp 26807 89
imp 26808 89
imp 24354 26809
imp 26810 89
imp 26811 89
all 26812
imp 26813 89
= 6 369
imp 26815 89
= 12917 632
imp 26817 89
all 26818
imp 26819 89
+ 642 168
= 26821 369
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
imp 26820 26826
imp 26827 89
spec 26812 6 3028
imp 25161 89
imp 26830 12977
imp 18343 26831
spec 210 6 3028
spec 26832 369 26833
mp 20815 26834 3028
mp 26816 26835 3028
mp 26820 3028 26836
+ 374 6
= 26838 168
spec 26823 1 3028
+ 639 168
= 26841 1
s 375
s 21647
= 26844 193
refl 26843
law 26846
subst 26845 375 17 3028 26847
addS 374 5
law 26849
subst 26842 26843 168 26848 26850
mp 26839 26840 26851
intro 26852
mp 26825 26837 26853
intro 26854
mp 26828 26829 26855
intro 26856
mp 26814 3028 26857
intro 26858
+ 642 0
= 26860 369
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
imp 14432 26865
imp 26866 89
spec 26812 0 3028
spec 306 112 3028
mp 14432 3028 26869
* 369 193
+ 26871 0
= 26872 168
spec 26862 193 3028
+ 22050 0
= 26875 1
+ 374 369
= 21895 1
+ 64 1
+ 64 168
= 26879 26880
= 1 168
refl 6
law 26883
subst 26882 6 369 3028 26884
subst 9371 369 6 26885 9373
+ 58 6
refl 26887
law 26888
subst 26881 6 369 26886 26889
subst 26878 26838 168 26851 26890
mulS 369 1
law 26892
add0 26871
law 26894
subst 26876 26871 26877 26893 26895
subst 26876 26877 168 26891 26896
mp 26873 26874 26897
intro 26898
mp 26864 26870 26899
intro 26900
mp 26867 26868 26901
intro 26902
mp 26814 3028 26903
intro 26904
mp 26816 26859 26905
intro 26906
dne 26907
mp 26814 3028 26908
intro 26909
gen 26910
mp 378 26803 26911
intro 26912
dne 26913
intro 26914
mp 381 3028 21786
intro 26916
dne 26917
mp 373 26915 26918
mp 26797 3028 26919
intro 26920
gen 26921
mp 384 3028 26922
intro 26923
dne 26924
intro 26925
gen 26926
mp 26741 26786 26927
gen 26928
mp 387 26729 26929
intro 26930
imp 12982 354
imp 315 26932
all 26933
imp 26934 358
imp 26935 89
imp 26936 89
imp 315 26937
imp 26938 89
imp 26939 89
all 26940
imp 26941 89
imp 366 26942
all 26943
imp 12230 354
imp 315 26945
all 26946
imp 26947 200
imp 26948 89
imp 26949 89
imp 315 26950
imp 26951 89
imp 26952 89
all 26953
imp 26954 89
ind 366
= 59 168
imp 26957 89
all 26958
imp 26959 89
imp 12230 26960
imp 315 26961
all 26962
imp 102 89
imp 26963 26964
imp 26965 89
imp 26966 89
imp 306 26967
imp 26968 89
spec 26953 193 3028
= 302 0
imp 26971 89
all 26972
imp 26973 89
spec 181 0 3028
imp 108 315
imp 311 26976
all 26977
spec 125 51 3028
spec 26978 1 26979
spec 26977 0 26980
mp 315 26981 3028
mp 12230 26982 3028
mp 26974 26975 26983
intro 26984
dne 26985
intro 26986
intro 26987
gen 26988
mp 26963 3028 26989
mp 102 26990 21440
intro 26991
mp 26966 26767 26992
intro 26993
mp 26969 26970 26994
intro 26995
mp 26955 26956 26996
= 8 632
imp 26998 89
all 26999
imp 27000 89
imp 27001 354
imp 315 27002
all 27003
imp 706 89
imp 27004 27005
imp 27006 89
imp 27007 89
imp 315 27008
imp 27009 89
imp 27010 89
all 27011
imp 27012 89
* 5 168
= 302 27014
imp 27015 89
all 27016
imp 27017 89
* 17 369
= 59 27019
imp 27020 89
all 27021
imp 27022 89
imp 12982 27023
imp 315 27024
all 27025
= 113 27014
imp 27027 89
all 27028
imp 27029 89
imp 27030 89
imp 27026 27031
imp 27032 89
imp 27033 89
imp 27018 27034
imp 27035 89
spec 27011 26310 3028
= 302 168
imp 27038 89
all 27039
imp 27040 89
spec 322 1 3028
spec 321 6 27042
mp 315 27043 3028
spec 306 5 3028
mp 27041 27044 27045
mp 27018 3028 27046
imp 26882 89
= 70 112
imp 27049 89
all 27050
imp 27051 89
= 70 148
imp 27053 89
all 27054
imp 27055 89
imp 27052 27056
spec 335 1 3028
spec 334 5 27058
spec 27057 168 27059
imp 434 487
imp 315 27061
spec 27062 1 3028
mp 315 27063 3028
spec 337 17 24468
spec 209 168 22138
mp 12982 27066 3028
mp 27048 27067 3028
mp 373 27065 27068
mp 350 27064 27069
mp 354 27060 27070
mp 27023 3028 27071
intro 27072
= 64 27014
spec 27021 5 3028
= 3041 27019
subst 6433 1 168 3028 6545
= 374 9119
spec 66 168 3028
spec 27078 5 27079
subst 27076 168 1 27077 27080
mp 27074 27075 27081
intro 27082
mp 27023 3028 27083
intro 27084
mp 27048 27073 27085
intro 27086
dne 27087
intro 27088
intro 27089
gen 27090
mp 27026 3028 27091
= 8 27014
imp 27093 89
all 27094
imp 27095 89
spec 20612 1 20613
spec 22283 26310 27097
mp 121 27098 3028
spec 345 1 3028
spec 344 6 27100
mp 27041 27101 27045
mp 27096 27099 27102
mp 27030 27092 27103
intro 27104
mp 27033 27047 27105
intro 27106
mp 27036 27037 27107
intro 27108
intro 27109
mp 121 3028 3028
intro 27111
intro 27112
mp 359 3028 27113
intro 27114
dne 27115
mp 121 27110 27116
intro 27117
mp 357 3028 3028
intro 27119
intro 27120
mp 359 3028 27121
intro 27122
dne 27123
mp 357 27118 27124
intro 27125
mp 360 3028 3028
intro 27127
intro 27128
mp 362 3028 27129
intro 27130
dne 27131
mp 360 27126 27132
intro 27133
mp 362 3028 20780
intro 27135
dne 27136
mp 315 27134 27137
intro 27138
mp 363 27139 3028
mp 27013 3028 27140
intro 27141
gen 27142
mp 365 3028 27143
intro 27144
dne 27145
intro 27146
gen 27147
mp 26944 26997 27148
gen 27149
mp 368 26931 27150
intro 27151
+ 7821 1
= 27153 69
imp 27154 89
all 27155
imp 27156 89
= 25 7821
imp 27158 89
all 27159
imp 27160 89
= 113 23538
imp 27162 89
all 27163
imp 27164 89
+ 23538 1
= 27166 5
imp 27167 89
all 27168
imp 27169 89
imp 27170 121
imp 27165 27171
spec 22284 7819 22285
spec 27172 59 27173
= 5 7819
spec 22141 7819 22142
= 1 7821
refl 7819
law 27178
subst 27177 7819 5 7825 27179
mp 27175 27176 27180
mp 27161 27174 27181
= 27166 148
imp 27183 89
all 27184
imp 27185 89
imp 315 27186
imp 13450 27187
= 147 7781
imp 27189 89
all 27190
imp 27191 89
imp 108 27192
imp 13506 27193
all 27194
+ 8422 1
= 27196 148
imp 27197 89
all 27198
imp 27199 89
imp 108 27200
imp 2964 27201
all 27202
all 27203
spec 157 5 3028
spec 27204 5 27205
spec 27195 51 27206
spec 27188 1 27207
mp 13801 27208 20809
mp 315 27209 3028
mp 27157 27182 27210
intro 27211
gen 27212
gen 27213
mp 346 27152 27214
intro 27215
+ 2287 1
= 27217 3042
imp 27218 89
all 27219
imp 27220 89
= 15299 18
imp 27222 89
all 27223
imp 27224 89
imp 27225 6824
all 27226
spec 166 5 3028
spec 27227 1 27228
spec 164 51 27229
= 169 3042
imp 27231 89
all 27232
imp 27233 89
= 27217 168
imp 27235 89
all 27236
imp 27237 89
= 2179 369
imp 27239 89
all 27240
imp 27241 89
= 2179 5
imp 27243 89
all 27244
imp 27245 89
imp 18343 27246
imp 27242 27247
= 9340 17
imp 27249 89
all 27250
imp 27251 89
imp 108 9344
imp 27252 27253
all 27254
spec 125 3042 3028
spec 27255 6 27256
spec 27248 3037 27257
= 3042 6
imp 25164 27246
spec 110 3042 3028
spec 27260 6 27261
subst 26882 6 3055 25175 26884
subst 25164 3055 6 27263 25162
mp 27259 27262 27264
mp 27238 27258 27265
= 7 3042
imp 27267 89
all 27268
imp 27269 89
= 736 168
imp 27271 89
all 27272
imp 27273 89
imp 186 18343
imp 27274 27275
spec 18348 193 18349
spec 27276 3037 27277
mp 173 27278 3028
= 193 3037
imp 3090 186
spec 110 193 3028
spec 27281 3037 27282
mp 27280 27283 3696
mp 27270 27279 27284
mp 27234 27266 27285
mp 27221 27230 27286
intro 27287
gen 27288
gen 27289
mp 339 27216 27290
intro 27291
= 6431 419
imp 27293 89
all 27294
imp 27295 89
* 112 64
= 27297 69
spec 27294 64 3028
* 127 3064
= 27300 1
* 324 5
* 7781 17
= 27303 3041
refl 27302
law 27305
subst 27304 324 17 3028 27306
= 1 27303
spec 16249 1 16250
spec 7784 5 27309
subst 27308 27302 27297 27310 27306
subst 27301 27302 69 27307 27311
mp 27298 27299 27312
intro 27313
mp 27296 3028 27314
intro 27315
gen 27316
mp 327 3028 27317
intro 27318
dne 27319
intro 27320
gen 27321
gen 27322
gen 27323
mp 336 27292 27324
intro 27325
+ 24734 1
= 27327 69
imp 27328 89
all 27329
imp 27330 89
= 302 24734
imp 27332 89
all 27333
imp 27334 89
= 27327 5
imp 27336 89
all 27337
imp 27338 89
imp 27339 315
imp 27335 27340
spec 26978 24734 26979
spec 27341 59 27342
= 51 24734
= 51 1
imp 27345 315
spec 110 51 3028
spec 27346 24734 27347
= 1 24734
refl 24734
law 27350
subst 27349 24734 51 24749 27351
mp 27344 27348 27352
mp 27335 27343 27353
= 27327 148
imp 27355 89
all 27356
imp 27357 89
imp 315 27358
imp 564 27359
= 22341 7781
imp 27361 89
all 27362
imp 27363 89
imp 108 27364
imp 430 27365
all 27366
spec 22356 5 22357
spec 27367 51 27368
spec 27360 1 27369
mp 311 27370 3028
mp 315 27371 3028
mp 27331 27354 27372
intro 27373
intro 27374
gen 27375
gen 27376
mp 323 27326 27377
intro 27378
imp 97 306
spec 175 0 3028
spec 27380 1 27381
mp 97 27382 12260
gen 27383
mp 307 27379 27384
intro 27385
= 51 240
imp 27387 89
all 27388
imp 27389 89
imp 27390 89
imp 238 27391
imp 27392 89
= 51 259
imp 27394 89
all 27395
imp 27396 89
imp 27397 89
imp 257 27398
imp 27399 89
= 51 278
imp 27401 89
all 27402
imp 27403 89
imp 27404 89
imp 276 27405
imp 27406 89
imp 27400 27407
imp 251 27408
all 27409
all 27410
imp 27393 89
imp 27411 27412
imp 27413 89
imp 27414 89
imp 27393 27415
imp 27416 89
imp 27417 89
all 27418
imp 27419 89
spec 299 51 3028
s 24734
= 232 27422
imp 27423 89
all 27424
imp 27425 89
* 1 27422
+ 27427 51
= 51 27428
imp 27429 89
all 27430
imp 27431 89
imp 27432 89
imp 27426 27433
imp 27434 89
* 168 51
s 27436
= 7 27437
imp 27438 89
all 27439
imp 27440 89
* 1 27437
+ 27442 5
= 51 27443
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
imp 27441 27448
imp 27449 89
* 270 51
s 27451
= 269 27452
imp 27453 89
all 27454
imp 27455 89
* 1 27452
+ 27457 267
= 51 27458
imp 27459 89
all 27460
imp 27461 89
imp 27462 89
imp 27456 27463
imp 27464 89
imp 27450 27465
imp 251 27466
all 27467
all 27468
imp 27435 89
imp 27469 27470
imp 27471 89
imp 27472 89
imp 27435 27473
imp 27474 89
spec 27418 51 3028
+ 231 0
= 27477 27422
spec 27424 0 3028
= 27477 1
+ 51 51
= 1 27422
= 27422 1
= 1 27481
= 27481 1
+ 51 0
s 27486
= 27487 193
refl 27487
law 27489
subst 27488 27486 51 13683 27490
addS 51 0
law 27492
subst 27485 27487 231 27491 27493
refl 27481
law 27495
subst 27484 27481 231 27494 27496
= 27422 193
refl 27422
law 27499
subst 27498 24734 51 24749 27500
subst 27483 231 27481 27497 27501
subst 27482 27422 27481 27502 27500
+ 27481 0
add0 27481
law 27505
= 27477 3093
refl 27477
law 27508
subst 27507 231 27481 27497 27509
subst 27480 27504 27481 27506 27510
subst 27480 27481 27422 27503 27511
mp 27478 27479 27512
intro 27513
mp 27426 3028 27514
* 0 27422
+ 27516 51
= 51 27517
spec 27430 0 3028
= 1 27517
= 27517 1
+ 0 51
spec 3 51 3028
= 27517 3037
= 27516 1
* 0 27481
spec 49 27481 3028
= 27516 48
refl 27516
law 27529
subst 27528 27422 27481 27502 27530
subst 27525 27526 0 27527 27531
refl 27517
law 27533
subst 27524 27516 0 27532 27534
subst 27521 27522 51 27523 27535
subst 27520 27517 51 27536 27534
mp 27518 27519 27537
intro 27538
mp 27432 27515 27539
intro 27540
mp 27435 3028 27541
mp 27469 3028 20858
mp 27435 27543 27541
intro 27544
mp 27472 27542 27545
intro 27546
mp 27475 27476 27547
intro 27548
mp 27420 27421 27549
intro 27550
mp 301 27386 27551
intro 27552
imp 117 89
= 221 220
* 112 193
= 220 27556
imp 27557 13022
imp 1770 27558
= 27556 221
imp 27560 6941
imp 6824 27561
all 27562
spec 226 5 3028
spec 27563 17 27564
spec 27559 1 27565
imp 27005 434
spec 206 17 3028
spec 27567 5 27568
mp 27554 27569 3028
mp 446 27566 27570
* 112 6
= 1 27572
refl 220
law 27574
subst 27573 220 221 3028 27575
mp 27555 27571 27576
subst 6345 5 17 27577 6429
mp 37 3028 27578
intro 27579
= 27556 220
imp 27581 13020
imp 132 27582
* 127 193
= 27584 221
= 127 5
imp 27585 27586
imp 5726 27587
all 27588
spec 226 17 3028
spec 27589 5 27590
spec 27583 1 27591
mp 117 27592 3028
mp 222 27593 3028
mp 37 3028 27594
intro 27595
mp 27554 27580 27596
intro 27597
dne 27598
intro 27599
gen 27600
gen 27601
gen 27602
mp 230 27553 27603
intro 27604
= 26310 0
= 127 128
= 1 3793
refl 3791
law 27609
subst 27608 3791 112 3797 27610
subst 27607 0 1 12294 27611
subst 14104 113 17 3028 27612
intro 27613
= 26879 0
= 16498 0
imp 27616 191
spec 218 64 3028
spec 27617 1 27618
+ 3064 5
= 27620 1
= 1 27014
mulS 1 5
law 27623
refl 26310
law 27625
subst 27622 26310 26879 27624 27626
subst 27621 26310 0 3028 27627
mp 27615 27619 27628
mp 191 27614 27629
intro 27630
+ 27572 26310
+ 27572 0
= 27632 27633
+ 1 27014
= 27635 3093
= 27014 0
imp 27636 27637
+ 1 27019
= 27639 13
= 27019 5
imp 27640 27641
all 27642
spec 46 26310 3028
spec 27643 0 27644
spec 27638 27572 27645
* 127 168
+ 27647 27014
= 27648 1
* 113 6
* 8408 168
= 27651 1
* 17 6
* 112 168
= 27654 1
+ 27647 0
= 1 27656
add0 27572
law 27658
refl 27633
law 27660
subst 27657 27633 27572 27659 27661
= 1 27647
refl 27572
law 27664
subst 27663 27572 27653 3028 27665
subst 27655 27572 27633 27662 27666
= 27651 2162
refl 27650
law 27669
subst 27668 113 17 3028 27670
subst 27652 27653 27633 27667 27671
+ 8322 112
+ 64 27673
+ 1 27674
= 1 27651
* 5318 3055
+ 5 127
* 27678 5297
= 27679 1
+ 1 64
+ 27681 27673
+ 25395 1
+ 5 16498
= 27683 27684
spec 22 64 22738
spec 27685 27673 27686
* 1 3055
* 112 3055
+ 27688 27689
* 5 5297
* 127 5297
+ 27691 27692
= 27693 1
+ 27681 27689
+ 25395 27692
= 27696 27683
= 27692 1
+ 112 8322
spec 3784 8322 3785
+ 23538 148
* 127 51
+ 27702 146
= 27703 1
+ 112 148
+ 127 146
= 27706 128
refl 27705
law 27708
subst 27707 148 8322 9394 27709
= 27703 9398
spec 53 112 3028
refl 27701
law 27713
subst 27711 23538 112 27712 27714
subst 27704 27705 27699 27710 27715
* 127 302
+ 27702 6431
= 27717 27718
spec 25473 51 25474
spec 27719 5 27720
subst 27698 27701 27699 27716 27721
subst 27698 27699 27673 27700 27722
refl 27695
law 27724
subst 27697 27689 27673 27723 27725
+ 1 27692
= 27693 27727
= 27691 1
+ 52 64
+ 7819 3064
= 27731 3066
refl 27730
law 27733
subst 27732 52 1 8257 27734
spec 8263 5 8265
subst 27729 27730 27681 27735 27736
refl 27690
law 27738
subst 27728 27688 27681 27737 27739
subst 27694 27695 27682 27726 27740
* 27678 1
+ 59 6431
= 27742 27743
spec 79 112 22851
spec 27744 3055 27745
subst 27680 27690 27682 27741 27746
subst 27680 27682 27675 27687 27747
* 5318 6
* 27678 168
= 27750 27742
refl 27749
law 27752
subst 27751 6 3055 25175 27753
spec 3784 1 3785
subst 27668 113 5318 27755 27670
subst 27652 27749 27677 27754 27756
subst 27652 27677 27675 27748 27757
subst 27676 27650 27675 27758 27670
+ 27673 27681
+ 15800 127
+ 27761 25395
= 27762 1
+ 64 112
+ 1 27764
+ 8322 27765
+ 3064 127
+ 5 27767
+ 15800 27768
= 27769 1
+ 8322 27764
+ 1 27771
+ 15800 27767
+ 5 27773
= 27774 8
+ 15800 16498
+ 3064 24619
= 27776 27777
spec 25577 64 25578
spec 27778 112 27779
refl 27772
law 27781
subst 27775 27771 27674 27780 27782
spec 25577 1 25578
spec 24621 27764 27784
subst 27770 27772 27675 27783 27785
+ 112 27681
+ 8322 27787
+ 127 25395
+ 15800 27789
= 27790 24619
= 27789 1
+ 112 64
+ 1 27793
+ 127 3064
+ 5 27795
= 27796 8
spec 3784 64 3785
refl 27794
law 27799
subst 27797 27793 27764 27798 27800
spec 23163 64 23164
subst 27792 27794 27765 27801 27802
refl 27788
law 27804
subst 27791 27787 27765 27803 27805
+ 27761 1
+ 15800 128
= 27807 27808
+ 15759 5
+ 27810 1
= 27811 25573
all 27812
spec 23 8322 3028
spec 27813 112 27814
spec 27809 27681 27815
subst 27763 27788 27766 27806 27816
subst 27763 27766 27675 27786 27817
+ 27673 26310
+ 27761 27014
= 27820 27807
= 27014 1
= 27014 59
subst 27823 6 3055 25175 27626
subst 27822 27688 27681 27737 27824
refl 27819
law 27826
subst 27821 26310 27681 27825 27827
= 27648 27635
= 27647 1
= 27647 6431
subst 27831 6 3055 25175 27665
subst 27830 27689 27673 27723 27832
refl 27632
law 27834
subst 27829 27572 27673 27833 27835
subst 27649 27819 27760 27828 27836
subst 27649 27760 27675 27818 27837
subst 27649 27675 27650 27759 27838
subst 27649 27650 27633 27672 27839
mp 27634 27646 27840
mp 27606 27631 27841
mp 13020 3028 27842
intro 27843
gen 27844
mp 116 3028 27845
intro 27846
dne 27847
intro 27848
intro 27849
gen 27850
gen 27851
gen 27852
mp 227 27605 27853
intro 27854
+ 5 193
= 27856 0
= 193 0
imp 27857 27858
imp 217 27859
all 27860
= 3093 0
imp 27862 890
ind 217
mp 27863 27864 7140
= 9 0
nz 8
law 27867
s 18
= 27869 1
+ 17 6
= 1 27871
addS 5 1
law 27873
refl 27856
law 27875
subst 27872 27856 9 27874 27876
subst 27870 27856 0 3028 27877
mp 27866 27868 27878
intro 27879
dne 27880
intro 27881
intro 27882
gen 27883
mp 27861 27865 27884
gen 27885
mp 219 27855 27886
intro 27887
spec 19794 1 19795
mp 108 27889 3028
mp 187 27890 3028
mp 186 19175 27891
mp 204 27892 3028
mp 13796 19171 27893
intro 27894
dne 27895
intro 27896
intro 27897
gen 27898
gen 27899
mp 215 27888 27900
intro 27901
spec 1763 1 3028
= 13091 1
= 1 133
refl 135
law 27906
subst 27905 135 17 3028 27907
subst 13034 17 135 27908 13036
= 13091 128
+ 51 5318
+ 112 193
+ 127 6
= 1 27913
= 27913 1
+ 112 302
+ 127 3055
= 27917 1
+ 51 113
+ 51 8408
= 27920 302
refl 27919
law 27922
subst 27921 113 5318 27755 27923
spec 5307 1 5313
subst 27918 27919 27911 27924 27925
= 27913 128
refl 27912
law 27928
subst 27927 193 302 3109 27929
subst 27915 27916 27911 27926 27930
subst 27914 27912 27911 27931 27929
+ 3781 1
+ 4383 5
= 27934 1
+ 4383 1
= 27936 5306
spec 10887 112 10888
spec 27937 1 27938
subst 27935 27919 27911 27924 27939
= 13091 13
refl 736
law 27942
subst 27941 369 3781 3805 27943
subst 27904 27933 27911 27940 27944
subst 27904 27911 27912 27932 27945
subst 27910 193 5 25865 27946
subst 27904 135 17 27909 27947
mp 1728 27903 27948
intro 27949
mp 1765 3028 27950
intro 27951
gen 27952
mp 196 12307 27953
intro 27954
dne 27955
mp 1731 3028 27956
intro 27957
= 112 113
= 1 3791
refl 5324
law 27961
subst 27960 5324 17 5328 27962
subst 27959 0 1 12294 27963
subst 3036 25 5 3028 27964
mp 37 3028 27965
intro 27966
dne 27967
mp 1731 3028 27968
intro 27969
mp 192 27958 27970
intro 27971
dne 27972
mp 1731 3028 27973
intro 27974
gen 27975
mp 107 3028 27976
intro 27977
dne 27978
intro 27979
intro 27980
gen 27981
gen 27982
mp 211 27902 27983
intro 27984
imp 1314 12926
all 27986
imp 206 27987
all 27988
imp 97 89
imp 27990 12230
all 27991
ind 206
mp 97 3028 12260
intro 27994
dne 27995
intro 27996
gen 27997
mp 27992 27993 27998
spec 175 1 3028
spec 174 17 28000
spec 27567 1 3028
= 633 6
imp 28003 89
all 28004
imp 28005 89
imp 706 28006
spec 175 17 3028
spec 28007 1 28008
mp 121 28009 3028
subst 13028 193 5 25865 28010
mp 1731 3028 28011
intro 28012
mp 358 28002 28013
mp 350 28001 28014
subst 27001 193 5 25865 28015
mp 12118 3028 28016
intro 28017
gen 28018
mp 196 12307 28019
intro 28020
dne 28021
mp 12926 3028 28022
intro 28023
spec 97 6 3028
subst 12982 0 1 12294 28025
mp 12926 3028 28026
intro 28027
mp 192 28024 28028
intro 28029
dne 28030
intro 28031
gen 28032
intro 28033
gen 28034
mp 27989 27999 28035
mp 207 27985 28036
intro 28037
imp 27858 89
= 6 193
imp 28040 89
all 28041
imp 28042 89
imp 28039 28043
imp 198 28044
all 28045
imp 890 89
= 0 193
imp 28048 89
all 28049
imp 28050 89
imp 28047 28051
ind 198
mp 890 3028 7139
intro 28054
dne 28055
intro 28056
mp 28052 28053 28057
= 193 193
spec 28041 1 3028
refl 193
law 28061
mp 28059 28060 28062
intro 28063
intro 28064
intro 28065
gen 28066
mp 28046 28058 28067
mp 199 28038 28068
intro 28069
spec 110 1 3028
spec 109 5 28071
subst 6345 5 1 3028 6429
mp 6433 28072 28073
mp 204 19176 28074
mp 13796 19171 28075
intro 28076
intro 28077
gen 28078
gen 28079
mp 190 28070 28080
intro 28081
nz 1
law 28083
= 27856 3095
+ 1 6
= 28086 3093
= 6 0
imp 28087 28088
+ 1 168
= 28090 13
= 168 5
imp 28091 28092
all 28093
spec 46 193 3028
spec 28094 0 28095
spec 28089 5 28096
= 27871 1
= 1 5324
refl 3095
law 28100
subst 28099 3095 5 14060 28101
subst 25146 5 3095 28102 3028
+ 17 3055
= 28104 1
+ 17 302
= 28106 25155
spec 23004 51 23005
spec 28107 1 28108
subst 28105 10885 25143 25153 28109
= 27871 25
subst 28111 193 302 3109 27876
subst 28098 24116 25143 28110 28112
subst 28098 25143 7 25180 28113
subst 28098 7 3095 28103 28114
mp 28085 28097 28115
mp 27858 28084 28116
mp 89 3028 28117
intro 28118
gen 28119
mp 179 3028 28120
intro 28121
dne 28122
intro 28123
gen 28124
mp 182 28082 28125
intro 28126
spec 27272 1 3028
+ 369 5
= 28129 193
subst 6948 25 5 3028 6956
subst 6345 5 25 28131 6429
= 28129 1
+ 51 42
s 25
s 135
= 1 28136
= 28136 1
+ 42 51
+ 5 112
+ 28140 51
= 28141 1
+ 1 5297
spec 24117 17 24119
+ 1 2287
+ 5 2173
= 28146 8
refl 28145
law 28148
subst 28147 2287 5297 5321 28149
+ 28140 1
= 28151 23002
spec 22 17 22738
spec 28152 51 28153
subst 28142 28145 28143 28150 28154
subst 28142 28143 28134 28144 28155
s 42
= 1 28141
+ 42 0
s 28159
+ 28140 0
s 28161
= 28162 193
add0 42
law 28164
refl 28160
law 28166
subst 28163 28159 42 28165 28167
addS 42 0
law 28169
subst 28142 28160 28157 28168 28170
refl 28139
law 28172
subst 28158 28139 28157 28171 28173
= 28136 193
spec 5319 1 5320
refl 28135
law 28177
subst 28175 25 42 28176 28178
subst 28138 28157 28139 28174 28179
subst 28138 28139 28134 28156 28180
subst 28137 28135 28134 28181 28178
+ 3781 5
= 28183 1
+ 51 135
= 28185 302
refl 25155
law 28187
subst 28186 25 42 28176 28188
= 27933 27919
spec 10887 17 10888
spec 28190 1 28191
subst 28184 25155 28134 28189 28192
= 28129 13
refl 169
law 28195
subst 28194 168 5297 5338 28196
subst 28133 25154 28134 28193 28197
subst 28133 28134 28135 28182 28198
subst 28130 25 5 28132 28199
mp 170 28128 28200
intro 28201
mp 27274 3028 28202
intro 28203
gen 28204
mp 107 3028 28205
intro 28206
dne 28207
intro 28208
gen 28209
gen 28210
mp 176 28127 28211
intro 28212
spec 130 1 3028
+ 113 5
= 28215 18
= 15299 113
= 8408 112
imp 28217 28218
= 20328 8
= 20327 5
imp 28220 28221
all 28222
spec 40 113 3028
spec 28223 17 28224
spec 28219 5 28225
+ 8408 17
= 28227 1
+ 1 28140
+ 133 5
= 1 28230
= 28230 1
+ 17 127
+ 28233 5
= 28234 1
+ 5 5318
spec 32 112 23020
+ 17 8408
= 28238 25
refl 23002
law 28240
subst 28239 113 5318 27755 28241
+ 28233 1
+ 17 128
= 28243 28244
spec 22697 112 22698
spec 28245 1 28246
subst 28235 23002 28236 28242 28247
subst 28235 28236 28229 28237 28248
= 28230 13
spec 3784 5 3785
refl 159
law 28252
subst 28250 135 28140 28251 28253
subst 28232 28151 28229 28249 28254
subst 28231 159 28229 28255 28253
+ 5318 5
+ 27678 17
= 28258 1
+ 1 135
+ 5 133
= 28261 8
refl 28260
law 28263
subst 28262 135 28140 28251 28264
+ 27678 1
= 28266 23162
spec 22 112 22738
spec 28267 5 28268
subst 28259 28260 28229 28265 28269
= 28227 42
refl 28215
law 28272
subst 28271 113 5318 27755 28273
subst 28228 28257 28229 28270 28274
subst 28228 28229 159 28256 28275
subst 28228 159 18 3028 28276
mp 28216 28226 28277
mp 114 28214 28278
intro 28279
mp 132 3028 28280
intro 28281
gen 28282
mp 162 3028 28283
intro 28284
dne 28285
intro 28286
gen 28287
gen 28288
gen 28289
mp 167 28213 28290
intro 28291
+ 16253 1
= 28293 146
imp 28294 89
all 28295
imp 28296 89
+ 16255 1
= 28298 16253
imp 28299 89
all 28300
imp 28301 89
+ 8322 6431
+ 16253 28303
= 28304 146
spec 28300 28303 3028
+ 15800 64
+ 16255 28307
= 28308 7770
= 1 5251
refl 546
law 28311
subst 28310 546 127 3028 28312
subst 17715 127 546 28313 17820
* 5251 5
+ 15800 28315
+ 16255 28316
* 5251 1
= 28317 28318
= 1 8408
refl 113
law 28321
subst 28320 113 17 3028 28322
subst 13034 17 113 28323 13036
= 28317 1
+ 8322 15759
+ 8248 28326
+ 64 28327
* 546 113
* 5251 8408
= 1 28330
= 28330 1
+ 5 435
* 28333 5318
+ 17 583
* 28335 27678
= 28336 1
+ 64 8322
+ 8248 15759
+ 28338 28339
+ 3064 15800
+ 7737 15776
+ 28341 28342
= 28343 1
+ 8322 28339
+ 64 28345
+ 15800 28342
+ 3064 28347
= 28348 16498
+ 15800 22669
+ 7737 24619
= 28350 28351
spec 25577 8248 25578
spec 28352 15759 28353
refl 28346
law 28355
subst 28349 28345 28327 28354 28356
+ 28341 1
= 28358 27777
spec 17358 8322 17359
spec 28359 28339 28360
subst 28344 28346 28328 28357 28361
* 5 5318
* 435 5318
+ 28363 28364
* 17 27678
* 583 27678
+ 28366 28367
= 28368 1
+ 28338 28364
+ 28341 28367
= 28371 28358
= 28367 1
+ 8378 16253
+ 7886 16255
= 28375 1
+ 8248 16253
+ 7737 16255
= 28378 22669
refl 28377
law 28380
subst 28379 16253 15759 16258 28381
+ 1 16255
= 28375 28383
refl 28374
law 28385
subst 28384 8378 8248 8385 28386
subst 28376 28377 28339 28382 28387
* 583 8
+ 7886 8382
= 28389 28390
spec 9797 1 9798
spec 28391 112 28392
subst 28373 28374 28339 28388 28393
refl 28370
law 28395
subst 28372 28364 28339 28394 28396
+ 1 28367
= 28368 28398
= 28366 1
+ 59 8322
+ 69 15800
= 28402 25417
refl 28401
law 28404
subst 28403 59 64 16508 28405
spec 72 112 16891
subst 28400 28401 28338 28406 28407
refl 28365
law 28409
subst 28399 28363 28338 28408 28410
subst 28369 28370 28340 28397 28411
* 28335 1
+ 70 8382
= 28413 28414
spec 16541 435 16542
spec 28415 5318 28416
subst 28337 28365 28340 28412 28417
subst 28337 28340 28328 28362 28418
* 28333 113
* 28335 8408
= 28421 28413
refl 28420
law 28423
subst 28422 113 5318 27755 28424
* 1 8408
= 28330 28426
spec 8270 5 8271
refl 28329
law 28429
subst 28427 546 28333 28428 28430
subst 28332 28420 28334 28425 28431
subst 28332 28334 28328 28419 28432
subst 28331 28329 28328 28433 28430
+ 8248 8322
+ 64 28435
+ 15759 28436
+ 7737 15800
+ 3064 28438
+ 15776 28439
= 28440 1
+ 15759 28435
+ 64 28442
+ 15776 28438
+ 3064 28444
= 28445 16498
= 28444 1
+ 15759 8322
+ 8248 28448
+ 15776 15800
+ 7737 28450
= 28451 22669
+ 15776 1
+ 1 15776
= 28453 28454
spec 15 15759 3028
spec 28455 8322 28456
refl 28449
law 28458
subst 28452 28448 28326 28457 28459
+ 15776 22669
+ 7737 28453
= 28461 28462
+ 9577 8
+ 9577 1
+ 5 28465
= 28464 28466
all 28467
spec 34 15759 3028
spec 28468 8248 28469
spec 28463 8322 28470
subst 28447 28449 28327 28460 28471
refl 28443
law 28473
subst 28446 28442 28327 28472 28474
+ 15776 16498
+ 3064 28453
= 28476 28477
spec 28468 64 28469
spec 28478 28435 28479
subst 28441 28443 28328 28475 28480
* 546 1
+ 8322 28482
+ 15759 28483
+ 15776 28316
= 28485 28453
= 28316 1
+ 64 8248
+ 8322 28488
+ 3064 7737
+ 15800 28490
= 28491 1
+ 8322 8248
+ 64 28493
+ 15800 7737
+ 3064 28495
= 28496 16498
spec 25418 8248 25419
refl 28494
law 28499
subst 28497 28493 28435 28498 28500
spec 27778 8248 27779
subst 28492 28494 28436 28501 28502
= 28316 24619
= 28315 1
* 28333 1
* 28335 5
= 28507 1
+ 59 8378
+ 69 7886
= 28510 1
+ 64 8378
+ 3064 7886
= 28513 16498
refl 28512
law 28515
subst 28514 8378 8248 8385 28516
= 28510 16905
refl 28509
law 28519
subst 28518 59 64 16508 28520
subst 28511 28512 28488 28517 28521
spec 28415 1 28416
subst 28508 28509 28488 28522 28523
= 28315 64
refl 28482
law 28526
subst 28525 546 28333 28428 28527
subst 28505 28506 28488 28524 28528
refl 28483
law 28530
subst 28504 28482 28488 28529 28531
subst 28487 28489 28436 28503 28532
refl 28484
law 28534
subst 28486 28483 28436 28533 28535
+ 1 28316
= 28317 28537
+ 16253 28483
refl 28539
law 28540
subst 28538 16253 15759 16258 28541
subst 28325 28484 28437 28536 28542
subst 28325 28437 28328 28481 28543
subst 28325 28328 28329 28434 28544
subst 28319 113 17 28324 28545
subst 28309 546 127 28314 28546
mp 28305 28306 28547
intro 28548
mp 28302 3028 28549
intro 28550
gen 28551
mp 116 3028 28552
intro 28553
dne 28554
mp 28297 3028 28555
intro 28556
gen 28557
mp 131 3028 28558
intro 28559
dne 28560
intro 28561
intro 28562
gen 28563
gen 28564
gen 28565
gen 28566
mp 158 28292 28567
intro 28568
+ 1033 1
= 28570 133
imp 28571 89
all 28572
imp 28573 89
+ 12674 1
= 28575 1033
imp 28576 89
all 28577
imp 28578 89
+ 1033 8
= 28580 133
spec 28577 8 3028
+ 12674 18
= 28583 5318
+ 5251 1
= 28583 28585
= 28583 1
+ 112 435
+ 5 28588
+ 1 28589
+ 546 113
+ 5251 8408
= 1 28592
= 28592 1
+ 28333 5318
+ 28335 27678
= 28596 1
+ 1 28588
+ 5 28598
spec 32 28588 23020
+ 435 5318
+ 5 28601
+ 583 27678
+ 17 28603
= 28604 25
= 28603 1
+ 1 1033
+ 5 12674
= 28608 8
spec 8270 112 8271
refl 28607
law 28611
subst 28609 1033 28588 28610 28612
spec 14974 1 14975
spec 4399 112 28614
subst 28606 28607 28598 28613 28615
refl 28602
law 28617
subst 28605 28601 28598 28616 28618
+ 28335 1
+ 17 1104
= 28620 28621
spec 22697 435 22698
spec 28622 5318 28623
subst 28597 28602 28599 28619 28624
subst 28597 28599 28590 28600 28625
+ 28333 113
+ 28335 8408
= 28628 28620
refl 28627
law 28630
subst 28629 113 5318 27755 28631
+ 1 8408
= 28592 28633
refl 28591
law 28635
subst 28634 546 28333 28428 28636
subst 28594 28627 28595 28632 28637
subst 28594 28595 28590 28626 28638
subst 28593 28591 28590 28639 28636
+ 28588 13
+ 127 583
+ 28642 22747
= 28643 1
+ 1 28333
+ 112 28645
+ 5 28335
+ 127 28647
= 28648 1
+ 112 28333
+ 1 28650
+ 127 28335
+ 5 28652
= 28653 8
+ 127 25
= 28655 28244
spec 5311 5 5312
spec 28656 435 28657
refl 28651
law 28659
subst 28654 28650 28589 28658 28660
spec 23163 28333 23164
subst 28649 28651 28590 28661 28662
+ 435 13
+ 112 28664
+ 583 22747
+ 127 28666
= 28667 128
= 28666 1
+ 1 546
+ 5 5251
= 28671 8
refl 28670
law 28673
subst 28672 546 28333 28428 28674
spec 4399 5 28614
subst 28669 28670 28645 28675 28676
refl 28665
law 28678
subst 28668 28664 28645 28677 28679
+ 28642 1
+ 127 1104
= 28681 28682
+ 546 1
= 28684 5308
all 28685
spec 23 112 3028
spec 28686 435 28687
spec 28683 13 28688
subst 28644 28665 28646 28680 28689
subst 28644 28646 28590 28663 28690
+ 28588 8
+ 28642 18
= 28693 28681
refl 28692
law 28695
subst 28694 8 13 22962 28696
+ 1 18
= 28583 28698
refl 28580
law 28700
subst 28699 1033 28588 28610 28701
subst 28587 28692 28641 28697 28702
subst 28587 28641 28590 28691 28703
subst 28587 28590 28591 28640 28704
subst 28586 113 17 28324 28705
subst 28584 546 127 28314 28706
mp 28581 28582 28707
intro 28708
mp 28579 3028 28709
intro 28710
gen 28711
mp 116 3028 28712
intro 28713
dne 28714
mp 28574 3028 28715
intro 28716
gen 28717
mp 131 3028 28718
intro 28719
dne 28720
intro 28721
intro 28722
gen 28723
gen 28724
gen 28725
gen 28726
mp 145 28569 28727
intro 28728
= 15300 17
spec 2962 8 3028
+ 435 18
= 28732 1
= 28732 13
= 1 20327
subst 28735 8408 112 3028 20448
subst 7335 112 8408 28736 7728
+ 1 27678
+ 20327 5
= 1 28739
= 28739 1
+ 20616 5
= 28742 1
+ 5 3783
spec 32 127 23020
+ 17 546
= 28746 25
spec 4388 1 4389
refl 23162
law 28749
subst 28747 128 3783 28748 28750
+ 20616 1
+ 17 2462
= 28752 28753
spec 22697 127 22698
spec 28754 1 28755
subst 28743 23162 28744 28751 28756
subst 28743 28744 28738 28745 28757
= 28739 13
spec 4388 5 4389
refl 15299
law 28761
subst 28759 8408 27678 28760 28762
subst 28741 28266 28738 28758 28763
subst 28740 15299 28738 28764 28762
+ 127 13
+ 435 22747
= 28767 1
+ 5 20327
= 28769 8
refl 28633
law 28771
subst 28770 8408 27678 28760 28772
spec 4400 1 4401
spec 5310 5 28774
subst 28768 28633 28738 28773 28775
= 28732 2462
refl 15300
law 28778
subst 28777 8 13 22962 28779
subst 28733 28766 28738 28776 28780
subst 28733 28738 15299 28765 28781
subst 28734 8408 112 28737 28782
subst 28733 113 17 28324 28783
mp 28730 28731 28784
intro 28785
mp 2964 3028 28786
intro 28787
gen 28788
mp 116 3028 28789
intro 28790
dne 28791
mp 6824 3028 28792
intro 28793
gen 28794
mp 116 3028 28795
intro 28796
dne 28797
intro 28798
intro 28799
gen 28800
gen 28801
gen 28802
mp 126 28729 28803
intro 28804
spec 106 0 3028
= 5324 1
subst 28807 5 1 3028 14060
mp 7130 28806 28808
intro 28809
intro 28810
gen 28811
gen 28812
mp 111 28805 28813
intro 28814
= 3037 193
spec 100 51 3028
= 1 6
subst 28818 193 302 3109 28062
subst 3092 302 193 28819 3083
mp 28816 28817 28820
intro 28821
gen 28822
mp 103 28815 28823
intro 28824
spec 95 1 3028
spec 3 1 3028
mp 3 28826 28827
intro 28828
gen 28829
mp 98 28825 28830
intro 28831
= 3093 1
spec 90 0 3028
mp 28833 28834 3099
intro 28835
gen 28836
mp 93 28832 28837
intro 28838
* 69 193
* 17 221
= 28840 28841
imp 84 28842
all 28843
* 5 5364
= 1000 28845
ind 84
* 69 0
= 28848 1
* 5 0
* 17 0
= 28851 70
= 1 28850
refl 5364
law 28854
subst 28853 5364 0 5366 28855
refl 28850
law 28857
subst 28852 0 5364 28856 28858
= 1 28851
mul0 5
law 28861
subst 28860 28850 0 28862 28858
subst 9481 28850 28845 28859 28863
mul0 59
law 28865
subst 28849 0 28845 28864 28866
mp 28846 28847 28867
* 419 6
= 28869 1
+ 82 69
* 419 5
+ 28872 419
= 28873 1
+ 83 69
+ 25788 419
= 28876 1
+ 59 5
* 17 28878
+ 69 17
* 112 28880
= 28881 324
= 1 27653
mulS 5 1
law 28884
refl 221
law 28886
subst 28883 221 28878 28885 28887
refl 28879
law 28889
subst 28882 28878 221 28888 28890
= 1 28881
+ 69 1
* 112 28893
+ 25788 324
= 28894 28895
spec 7807 59 7808
spec 28896 5 28897
subst 28892 28879 28875 28898 28890
subst 28877 28879 28841 28891 28899
= 28873 24957
refl 28871
law 28902
subst 28901 82 83 3028 28903
subst 28874 28875 28841 28900 28904
mulS 69 1
law 28906
subst 28870 28871 28841 28905 28907
intro 28908
gen 28909
mp 28844 28868 28910
gen 28911
gen 28912
mp 87 28839 28913
intro 28914
* 2575 5
= 28916 1
* 1 18
* 5 2575
= 28919 1
+ 3041 64
+ 8322 3064
= 28922 1
+ 70 64
+ 148 3064
+ 148 1
= 28925 28926
spec 66 1 3028
spec 65 5 28928
refl 28924
law 28930
subst 28927 64 59 28929 28931
= 28922 3066
spec 65 17 28928
refl 28921
law 28935
subst 28933 3041 70 28934 28936
subst 28923 28924 77 28932 28937
* 5 113
+ 8322 59
= 28939 28940
spec 73 17 8264
spec 28941 5 28942
subst 28920 28921 77 28938 28943
* 1 2575
= 3026 28945
spec 66 18 3028
spec 28946 1 28947
subst 28917 28918 77 28944 28948
gen 28949
gen 28950
gen 28951
mp 81 28915 28952
intro 28953
* 17 27856
+ 69 220
= 28955 28956
imp 72 28957
all 28958
* 5 3093
+ 59 28850
= 28960 28961
ind 72
* 17 3095
= 28964 1
= 69 1
+ 59 0
+ 69 0
= 28968 28893
refl 28967
law 28970
subst 28969 0 28850 28863 28971
= 1 28968
add0 59
law 28974
subst 28973 28967 59 28975 28971
subst 28966 28967 28961 28972 28976
= 28964 70
refl 28960
law 28979
subst 28978 3093 1 3099 28980
subst 28965 59 28961 28977 28981
mp 28962 28963 28982
* 112 27871
= 28984 1
* 17 9
* 112 27869
= 28987 1
+ 68 17
* 112 18
+ 28990 112
= 28991 1
+ 71 17
+ 419 148
+ 28994 112
= 28995 1
+ 70 17
+ 69 28997
+ 148 112
+ 419 28999
+ 419 1
= 29000 29001
mulS 17 1
law 29003
subst 27573 220 28997 29004 27575
refl 28998
law 29006
subst 29002 28997 220 29005 29007
+ 28994 1
+ 419 28926
= 29009 29010
+ 6343 5
+ 29012 1
+ 6343 8
= 29013 29014
all 29015
spec 23 69 3028
spec 29016 70 29017
spec 29011 17 29018
subst 28996 28998 28956 29008 29019
= 28991 5318
refl 28989
law 29022
subst 29021 68 71 3028 29023
subst 28992 28993 28956 29020 29024
mulS 17 8
law 29026
subst 28988 28989 28956 29025 29027
= 28984 324
refl 28955
law 29030
subst 29029 27856 9 27874 29031
subst 28985 28986 28956 29028 29032
intro 29033
gen 29034
mp 28959 28983 29035
gen 29036
gen 29037
mp 75 28954 29038
intro 29039
= 221 3110
imp 65 29041
all 29042
= 5364 48
ind 65
= 28850 1
* 0 5
= 1 29047
refl 48
law 29049
subst 29048 48 0 4731 29050
subst 29046 0 48 29051 5366
mp 29044 29045 29052
= 27653 1
= 28880 1
= 1 3049
spec 62 1 3028
spec 61 5 29057
subst 29056 3110 3051 29058 3112
= 28880 42
refl 28878
law 29061
subst 29060 59 64 3028 29062
subst 29055 3051 3110 29059 29063
subst 29054 28878 3110 29064 28885
intro 29065
gen 29066
mp 29043 29053 29067
gen 29068
mp 67 29040 29069
intro 29070
* 6 193
+ 221 193
= 29072 29073
imp 61 29074
all 29075
+ 5364 0
= 26768 29077
ind 61
= 26772 1
+ 28850 0
= 1 29081
add0 5364
law 29083
refl 29077
law 29085
subst 29082 29077 5364 29084 29086
subst 9481 5364 29077 29087 28856
subst 29080 0 29077 29088 26776
mp 29078 29079 29089
* 168 6
= 29091 1
+ 267 168
= 29093 1
+ 60 6
+ 69 5
+ 29096 168
= 29097 1
+ 60 5
s 29099
+ 29096 17
s 29101
= 29102 1
+ 28878 1
s 29104
+ 28880 5
s 29106
= 29107 1
+ 28878 193
+ 28880 6
= 29110 28086
refl 29109
law 29112
subst 29111 28878 221 28888 29113
= 1 29110
addS 28878 1
law 29116
subst 29115 29109 29105 29117 29113
subst 29108 29109 29073 29114 29118
= 29102 193
+ 29096 1
+ 28893 5
= 29121 29122
+ 516 1
+ 29001 5
= 29124 29125
all 29126
spec 29 59 3028
spec 29127 1 29128
spec 29123 5 29129
refl 29100
law 29131
subst 29120 29099 29104 29130 29132
subst 29103 29105 29073 29119 29133
addS 60 5
law 29135
subst 29098 29100 29073 29134 29136
= 29093 28090
subst 29138 58 60 3028 26889
subst 29094 29095 29073 29137 29139
mulS 6 1
law 29141
subst 29092 26887 29073 29140 29142
intro 29143
gen 29144
mp 29076 29090 29145
gen 29146
mp 63 29071 29147
intro 29148
* 51 193
= 29150 193
imp 56 29151
all 29152
* 51 0
= 29154 0
ind 56
mul0 51
law 29157
mp 29155 29156 29158
* 51 6
= 29160 1
+ 55 51
+ 233 51
= 29163 1
+ 55 0
s 29165
+ 233 0
s 29167
= 29168 1
s 55
= 234 193
refl 29170
law 29172
subst 29171 55 1 3028 29173
= 29168 193
add0 55
law 29176
refl 29166
law 29178
subst 29175 29165 55 29177 29179
subst 29169 29170 193 29174 29180
addS 55 0
law 29182
subst 29164 29166 193 29181 29183
mulS 51 1
law 29185
subst 29161 29162 193 29184 29186
intro 29187
gen 29188
mp 29153 29159 29189
mp 57 29149 29190
intro 29191
= 7819 1
+ 5364 1
+ 28850 5
= 29195 1
= 29195 13
refl 29194
law 29198
subst 29197 5364 0 5366 29199
subst 29196 2 1 28827 29200
mulS 1 0
law 29202
subst 29193 29194 1 29201 29203
gen 29204
mp 54 29192 29205
intro 29206
* 0 193
= 29208 0
imp 49 29209
all 29210
* 0 0
= 29212 0
ind 49
mul0 0
law 29215
mp 29213 29214 29216
* 0 6
= 29218 1
+ 48 0
+ 29047 0
= 29221 1
add0 48
law 29223
subst 29222 48 0 3028 29224
mulS 0 1
law 29226
subst 29219 29220 0 29225 29227
intro 29228
gen 29229
mp 29211 29217 29230
mp 50 29207 29231
intro 29232
= 113 25
imp 29234 13020
= 128 8
imp 29236 27586
all 29237
spec 40 17 3028
spec 29238 5 29239
spec 29235 1 29240
= 28140 1
spec 14 5 3082
subst 29242 13 8 29243 3028
subst 5752 42 8 29244 28176
mp 36 29241 29245
intro 29246
gen 29247
gen 29248
gen 29249
mp 47 29233 29250
intro 29251
+ 17 193
= 29253 27856
imp 29254 37
imp 38 29255
all 29256
= 3095 3093
imp 29258 104
ind 38
subst 28807 3093 1 3099 3028
subst 4724 3095 1 29261 28102
intro 29262
mp 29259 29260 29263
= 28135 9
inj 25 8
law 29266
+ 112 6
= 29268 1
subst 29269 27856 9 27874 3028
= 1 29268
addS 17 1
law 29272
refl 29253
law 29274
subst 29271 29253 28135 29273 29275
subst 28138 29253 9 29270 29276
mp 29265 29267 29277
mp 36 3028 29278
intro 29279
intro 29280
gen 29281
mp 29257 29264 29282
gen 29283
gen 29284
mp 41 29252 29285
intro 29286
+ 112 18
= 29288 1
+ 2575 5
= 29290 1
+ 22747 1
+ 5293 1
= 29293 23413
spec 22697 17 22698
spec 29294 1 29295
= 29290 13
spec 5319 5 5320
refl 19
law 29299
subst 29297 18 22747 29298 29300
subst 29291 29292 31 29296 29301
= 1 29290
= 7003 23412
spec 15302 5 15303
spec 29304 1 29305
subst 29303 19 20 29306 29300
subst 29289 19 31 29302 29307
gen 29308
gen 29309
gen 29310
mp 35 29287 29311
intro 29312
+ 17 13
+ 135 17
= 1 29315
spec 15302 1 15303
spec 22696 5 29317
refl 26
law 29319
subst 29316 26 29314 29318 29320
= 29288 113
refl 20
law 29323
subst 29322 8 13 22962 29324
subst 29289 29314 26 29321 29325
subst 29291 20 26 29326 29306
gen 29327
gen 29328
gen 29329
mp 30 29313 29330
intro 29331
+ 18 193
+ 17 27856
= 29333 29334
imp 21 29335
all 29336
+ 8 0
+ 5 3093
= 29338 29339
ind 21
+ 18 0
= 29342 1
= 1 3095
refl 3093
law 29345
subst 29344 3093 1 3099 29346
subst 6939 1 3093 29347 13687
add0 8
law 29349
subst 29343 8 29339 29348 29350
mp 29340 29341 29351
+ 2575 6
= 29353 1
s 19
s 29290
= 29356 1
s 20
s 29288
= 29359 1
+ 17 9
+ 112 27869
= 29362 113
refl 29361
law 29364
subst 29363 9 27856 27877 29365
= 1 29362
addS 17 8
law 29368
subst 29367 29361 29358 29369 29365
subst 29360 29361 29334 29366 29370
= 29356 193
refl 29355
law 29373
subst 29372 19 20 3028 29374
subst 29357 29358 29334 29371 29375
addS 18 1
law 29377
subst 29354 29355 29334 29376 29378
intro 29379
gen 29380
mp 29337 29352 29381
gen 29382
gen 29383
mp 24 29332 29384
intro 29385
= 27856 25138
imp 14 29387
all 29388
= 3093 2
ind 14
= 1 18776
refl 2
law 29393
subst 29392 2 1 28827 29394
subst 7130 1 2 29395 3099
mp 29390 29391 29396
s 13
= 1 25141
spec 11 1 3028
spec 10 5 29400
subst 29399 25138 29398 29401 25186
= 27869 193
refl 9
law 29404
subst 29403 8 13 3028 29405
subst 27870 29398 25138 29402 29406
subst 28098 9 25138 29407 27874
intro 29408
gen 29409
mp 29389 29397 29410
gen 29411
mp 16 29386 29412
intro 29413
+ 6 193
s 27856
= 29415 29416
imp 10 29417
all 29418
+ 193 0
= 29420 3094
ind 10
+ 6 0
= 29423 1
subst 28040 1 3093 29347 28062
add0 193
law 29426
subst 29424 193 3094 29425 29427
mp 29421 29422 29428
+ 168 6
= 29430 1
s 7
s 25144
= 29433 1
s 9
s 27869
= 29436 193
refl 29435
law 29438
subst 29437 9 27856 27877 29439
= 29433 193
refl 29432
law 29442
subst 29441 7 9 3028 29443
subst 29434 29435 29416 29440 29444
addS 6 1
law 29446
subst 29431 29432 29416 29445 29447
intro 29448
gen 29449
mp 29419 29429 29450
gen 29451
mp 12 29414 29452
intro 29453
+ 0 193
= 29455 193
imp 3 29456
all 29457
+ 0 0
= 29459 0
ind 3
mp 29460 29461 13748
+ 0 6
= 29463 1
s 2
s 18776
= 29466 193
refl 29465
law 29468
subst 29467 2 1 3028 29469
addS 0 1
law 29471
subst 29464 29465 193 29470 29472
intro 29473
gen 29474
mp 29458 29462 29475
mp 4 29454 29476"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 5 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + (Nat.succ n1))) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + (Nat.succ n1)))) → ((((∀ n7 : Nat, ((((n0 + (Nat.succ n1)) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((Nat.succ n1) + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = ((n0 + n1) * n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + (Nat.succ n1)))) → (((Nat.succ 0) + n6) = (n0 + (Nat.succ n1)))) ∧ ((∃ n7 : Nat, (((n0 + (Nat.succ n1)) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((Nat.succ n1) + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n1))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (n2 = ((n0 + n1) * n3)))))))) :=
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
