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
= 24 0
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
* 23 5
s 48
+ 49 3
s 23
* 51 31
s 52
= 50 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 48
= 38 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
imp 47 66
imp 28 67
all 68
all 69
s 38
+ 71 3
= 72 7
imp 73 9
all 74
imp 75 9
+ 14 38
= 13 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 76 82
imp 83 9
imp 84 9
imp 70 85
imp 86 9
imp 87 9
imp 22 88
imp 89 9
imp 90 9
all 91
imp 92 9
imp 93 9
all 94
imp 95 9
+ 1 3
v n5
+ 98 0
= 97 99
imp 100 9
all 101
imp 102 9
+ 38 0
= 97 104
imp 103 105
+ 99 3
= 107 1
imp 108 9
all 109
imp 110 9
= 3 0
imp 111 112
imp 113 9
imp 106 114
imp 115 9
= 30 0
imp 117 9
all 118
imp 119 9
= 5 0
imp 120 121
+ 0 3
= 123 5
imp 124 9
all 125
imp 126 9
+ 0 31
= 128 38
v n9
= 24 130
imp 131 9
all 132
imp 133 9
imp 134 67
all 135
all 136
s 98
+ 138 3
v n7
s 140
* 141 5
s 142
= 139 143
imp 144 9
all 145
imp 146 9
* 3 143
+ 148 98
= 13 149
imp 150 9
all 151
imp 152 9
imp 153 9
imp 147 154
imp 155 9
imp 156 9
imp 137 157
imp 158 9
imp 159 9
imp 22 160
imp 161 9
imp 162 9
all 163
imp 164 9
imp 165 9
all 166
imp 167 9
v n8
= 24 169
imp 170 9
all 171
imp 172 9
imp 173 67
all 174
all 175
s 31
+ 177 3
v n6
s 179
* 180 5
s 181
= 178 182
imp 183 9
all 184
imp 185 9
* 3 182
+ 187 31
= 13 188
imp 189 9
all 190
imp 191 9
imp 192 9
imp 186 193
imp 194 9
imp 195 9
imp 176 196
imp 197 9
imp 198 9
imp 22 199
imp 200 9
imp 201 9
all 202
imp 203 9
imp 204 9
all 205
imp 206 9
* 5 3
* 208 98
= 209 13
imp 210 9
imp 207 211
imp 212 9
imp 213 9
imp 96 214
imp 215 9
imp 216 9
imp 168 217
imp 218 9
imp 219 9
imp 129 220
imp 221 9
imp 222 9
all 223
imp 224 9
imp 225 9
all 226
imp 227 9
imp 228 9
all 229
imp 230 9
imp 231 9
all 232
imp 233 9
imp 127 234
imp 235 9
imp 122 236
imp 237 9
imp 238 9
imp 116 239
imp 240 9
imp 241 9
all 242
imp 243 9
= 13 208
imp 245 9
imp 244 246
imp 247 9
imp 248 9
imp 96 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 254 9
all 255
imp 256 9
= 3 1
imp 257 258
all 259
all 260"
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
imp 792 599
= 113 51
imp 2663 89
all 2664
imp 2665 89
imp 2666 191
imp 2667 89
imp 2662 2668
imp 2669 89
imp 2670 89
all 2671
= 25 127
imp 2673 89
all 2674
imp 2675 89
imp 2676 638
= 128 17
imp 2678 89
all 2679
imp 2680 89
imp 2681 191
imp 2682 89
imp 2677 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
hyp
spec 243 5 2689
spec 2688 51 2690
= 5 51
= 414 0
imp 2693 89
all 2694
imp 2695 89
imp 2696 191
= 2 112
imp 2698 89
all 2699
imp 2700 89
= 1627 471
imp 1224 1730
imp 2703 89
imp 2704 89
imp 2702 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2701 2719
imp 2720 89
imp 2697 2721
imp 2722 89
imp 2723 2599
imp 2724 89
imp 2725 89
imp 1686 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
spec 1765 1 2689
spec 1764 5 2735
+ 112 0
= 442 2737
imp 2738 89
all 2739
imp 2740 89
+ 17 0
= 442 2742
imp 2741 2743
+ 2737 1
= 2745 51
imp 2746 89
all 2747
imp 2748 89
imp 2749 191
imp 2750 89
imp 2744 2751
imp 2752 89
+ 471 0
= 442 2754
imp 2755 89
all 2756
imp 2757 89
+ 254 0
= 442 2759
imp 2758 2760
+ 2754 1
= 2762 51
imp 2763 89
all 2764
imp 2765 89
imp 2766 191
imp 2767 89
imp 2761 2768
imp 2769 89
imp 1624 1316
imp 1686 1388
imp 2772 89
imp 2773 89
imp 1662 2774
imp 2775 89
imp 2776 89
imp 1628 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 97 2791
imp 2792 89
imp 2771 2793
imp 2794 89
imp 2795 89
imp 2770 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 2599
imp 2802 89
imp 2803 89
imp 1686 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
+ 508 0
= 442 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 2755
+ 2813 1
= 2819 51
imp 2820 89
all 2821
imp 2822 89
imp 2823 191
imp 2824 89
imp 2818 2825
imp 2826 89
imp 2827 2796
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 1470
imp 2833 89
imp 2834 89
imp 1686 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
+ 127 0
= 442 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 2738
+ 2844 1
= 2850 51
imp 2851 89
all 2852
imp 2853 89
imp 2854 191
imp 2855 89
imp 2849 2856
imp 2857 89
imp 2723 1470
imp 2859 89
imp 2860 89
imp 1686 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2858 2869
imp 2843 2870
+ 912 0
= 442 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 2814
+ 2872 1
= 2878 51
imp 2879 89
all 2880
imp 2881 89
imp 2882 191
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 2796
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 2599
imp 2892 89
imp 2893 89
imp 1686 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2760 89
all 2903
imp 2904 89
imp 2905 2845
+ 2759 1
= 2907 51
imp 2908 89
all 2909
imp 2910 89
imp 2911 191
imp 2912 89
imp 2906 2913
imp 2914 89
imp 2915 2734
imp 2902 2916
all 2917
+ 945 471
= 442 2919
imp 2920 89
all 2921
imp 2922 89
+ 912 254
= 442 2924
imp 2923 2925
+ 2919 1
= 2927 51
imp 2928 89
all 2929
imp 2930 89
imp 2931 191
imp 2932 89
imp 2926 2933
imp 2934 89
imp 2935 2592
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 2599
imp 2941 89
imp 2942 89
imp 1818 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
= 442 1322
imp 2952 89
all 2953
imp 2954 89
+ 254 17
= 442 2956
imp 2955 2957
+ 1322 1
= 2959 51
imp 2960 89
all 2961
imp 2962 89
imp 2963 191
imp 2964 89
imp 2958 2965
imp 2966 89
imp 2967 2655
imp 2951 2968
all 2969
all 2970
spec 2660 17 2689
spec 2971 0 2972
spec 2918 5 2973
spec 2871 1 2974
mp 2812 2975 2689
+ 51 5
= 2977 1
imp 606 2978
= 8 51
imp 2980 89
all 2981
imp 2982 89
imp 2983 1316
imp 2984 89
imp 2979 2985
imp 2986 89
= 1 2737
add0 17
law 2989
refl 2742
law 2991
subst 2988 2742 17 2990 2992
subst 2987 17 2742 2993 2689
mp 2753 2976 2994
mp 2734 2736 2995
mp 2692 2689 2996
intro 2997
gen 2998
mp 2672 2691 2999
intro 3000
dne 3001
intro 3002
gen 3003
gen 3004
intro 3005
imp 1156 89
all 3007
spec 1027 17 2689
= 253 471
imp 3010 89
all 3011
imp 3012 89
imp 3013 191
= 1040 127
imp 3015 89
all 3016
imp 3017 89
= 1045 508
imp 1358 1447
imp 3020 89
imp 3021 89
imp 3019 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3018 3036
imp 3037 89
imp 3014 3038
imp 3039 89
imp 3040 1470
imp 3041 89
imp 3042 89
imp 1259 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 2597 89
all 3052
= 442 2481
imp 3054 89
all 3055
imp 3056 89
+ 508 17
= 442 3058
imp 3057 3059
+ 2481 1
= 3061 51
imp 3062 89
all 3063
imp 3064 89
imp 3065 191
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 2237
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
spec 2246 127 2689
spec 3077 112 3078
= 1056 508
imp 3080 89
all 3081
imp 3082 89
imp 3083 191
= 2384 254
imp 3085 89
all 3086
imp 3087 89
= 2389 912
imp 2414 1282
imp 3090 89
imp 3091 89
imp 1551 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
imp 3097 89
all 3098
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
imp 3088 3109
imp 3110 89
imp 3084 3111
imp 3112 89
= 254 59
imp 3114 89
imp 3113 3115
imp 3116 89
imp 3117 89
imp 1382 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
= 127 70
imp 3127 89
imp 3040 3128
imp 3129 89
imp 3130 89
imp 1794 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
spec 3124 5 2689
spec 3134 1 2689
mp 1818 2689 2689
+ 51 17
= 3140 1992
imp 2460 3141
imp 2466 2283
imp 3143 89
imp 3142 3144
imp 3145 89
imp 2382 2283
imp 2414 2291
imp 3148 89
imp 3149 89
imp 1662 3150
imp 3151 89
imp 3152 89
imp 2390 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 2388 3167
imp 3168 89
imp 3147 3169
imp 3170 89
imp 3171 89
imp 2378 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 2557 2591
imp 3177 3178
+ 945 912
= 442 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 2363
+ 3180 1
= 3186 51
imp 3187 89
all 3188
imp 3189 89
imp 3190 191
imp 3191 89
imp 3185 3192
imp 3193 89
= 7 912
imp 3195 89
all 3196
imp 3197 89
imp 3198 2283
+ 912 1
= 3200 5
imp 3201 89
all 3202
imp 3203 89
+ 1189 112
= 3205 127
v n16
= 169 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 410
all 3212
all 3213
s 1086
* 3215 5
s 3216
= 253 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 127
= 17 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
imp 3230 89
imp 3214 3231
imp 3232 89
imp 3233 89
imp 386 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 2291
imp 3243 89
imp 3244 89
imp 1662 3245
imp 3246 89
imp 3247 89
imp 3206 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3204 3262
imp 3263 89
imp 3199 3264
imp 3265 89
imp 3266 89
imp 3194 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 2378 2438
imp 3272 3273
all 3274
+ 1046 127
= 442 3276
imp 3277 89
all 3278
imp 3279 89
= 442 1045
imp 3280 3281
+ 3276 1
= 3283 51
imp 3284 89
all 3285
imp 3286 89
imp 3287 191
imp 3288 89
imp 3282 3289
imp 3290 89
imp 3291 2316
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3281 89
all 3297
imp 3298 89
+ 912 17
= 442 3300
imp 3299 3301
+ 1045 1
= 3303 51
imp 3304 89
all 3305
imp 3306 89
imp 3307 191
imp 3308 89
imp 3302 3309
imp 3310 89
imp 3311 2236
imp 3296 3312
all 3313
all 3314
spec 2326 254 2689
spec 3315 127 3316
spec 3275 1 3317
spec 3179 17 3318
mp 2597 3319 2689
mp 3146 3320 2689
mp 2644 2689 3321
imp 3198 1316
imp 3242 1388
imp 3324 89
imp 3325 89
imp 1662 3326
imp 3327 89
imp 3328 89
imp 3206 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3204 3343
imp 3344 89
imp 3323 3345
imp 3346 89
imp 3347 89
imp 3194 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 3115
imp 3354 89
imp 3355 89
imp 1382 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
+ 1046 945
= 442 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 3181
+ 3365 1
= 3371 51
imp 3372 89
all 3373
imp 3374 89
imp 3375 191
imp 3376 89
imp 3370 3377
imp 3378 89
= 7 945
imp 3380 89
all 3381
imp 3382 89
imp 3383 1316
+ 945 1
= 3385 5
imp 3386 89
all 3387
imp 3388 89
+ 1094 112
= 3390 127
v n17
= 169 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 410
all 3397
all 3398
s 1048
* 3400 5
s 3401
= 253 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 127
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3399 3416
imp 3417 89
imp 3418 89
imp 386 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 1388
imp 3428 89
imp 3429 89
imp 1662 3430
imp 3431 89
imp 3432 89
imp 3391 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3389 3447
imp 3448 89
imp 3384 3449
imp 3450 89
imp 3451 89
imp 3379 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 471 59
imp 3458 89
imp 3457 3459
imp 3460 89
imp 3461 89
imp 1575 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 2444 3127
imp 1794 3471
imp 3470 3472
+ 1189 1046
= 442 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 3366
+ 3474 1
= 3480 51
imp 3481 89
all 3482
imp 3483 89
imp 3484 191
imp 3485 89
imp 3479 3486
imp 3487 89
= 7 1046
imp 3489 89
all 3490
imp 3491 89
imp 3492 1316
+ 1046 1
= 3494 5
imp 3495 89
all 3496
imp 3497 89
+ 1057 112
= 3499 127
v n18
= 169 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 410
all 3506
all 3507
s 3207
* 3509 5
s 3510
= 253 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 127
= 17 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
imp 3524 89
imp 3508 3525
imp 3526 89
imp 3527 89
imp 386 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 1388
imp 3537 89
imp 3538 89
imp 1662 3539
imp 3540 89
imp 3541 89
imp 3500 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3498 3556
imp 3557 89
imp 3493 3558
imp 3559 89
imp 3560 89
imp 3488 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
= 508 59
imp 3567 89
imp 3566 3568
imp 3569 89
imp 3570 89
imp 2506 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3353 3114
imp 1382 3580
imp 3579 3581
all 3582
+ 1094 1189
= 442 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 3475
+ 3584 1
= 3590 51
imp 3591 89
all 3592
imp 3593 89
imp 3594 191
imp 3595 89
imp 3589 3596
imp 3597 89
= 7 1189
imp 3599 89
all 3600
imp 3601 89
imp 3602 1316
+ 1189 1
= 3604 5
imp 3605 89
all 3606
imp 3607 89
+ 1086 112
= 3609 127
v n19
= 169 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 410
all 3616
all 3617
s 3392
* 3619 5
s 3620
= 253 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 127
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
imp 3634 89
imp 3618 3635
imp 3636 89
imp 3637 89
imp 386 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 1388
imp 3647 89
imp 3648 89
imp 1662 3649
imp 3650 89
imp 3651 89
imp 3610 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3608 3666
imp 3667 89
imp 3603 3668
imp 3669 89
imp 3670 89
imp 3598 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 1470
imp 3677 89
imp 3678 89
imp 1122 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3457 1600
imp 1575 3688
imp 3687 3689
all 3690
all 3691
+ 1057 508
= 442 3693
imp 3694 89
all 3695
imp 3696 89
+ 1094 471
= 442 3698
imp 3697 3699
+ 3693 1
= 3701 51
imp 3702 89
all 3703
imp 3704 89
imp 3705 191
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3709 2439
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 1470
imp 3715 89
imp 3716 89
imp 1259 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
+ 1189 254
= 442 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 3277
+ 3726 1
= 3732 51
imp 3733 89
all 3734
imp 3735 89
imp 3736 191
imp 3737 89
imp 3731 3738
imp 3739 89
imp 3740 2531
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 1600
imp 1505 3746
imp 3725 3747
all 3748
all 3749
all 3750
spec 2543 254 2689
spec 3751 127 3752
spec 3692 112 3753
spec 3583 5 3754
spec 3473 1 3755
mp 3364 3756 2689
mp 1818 3757 2689
mp 2597 3758 2689
mp 2598 3322 3759
intro 3760
mp 2646 3139 3761
intro 3762
mp 2649 3138 3763
intro 3764
mp 3136 3137 3765
intro 3766
mp 3126 2689 3767
intro 3768
gen 3769
mp 3053 3079 3770
intro 3771
dne 3772
mp 3051 2689 3773
intro 3774
gen 3775
mp 3008 3009 3776
intro 3777
dne 3778
intro 3779
intro 3780
gen 3781
gen 3782
gen 3783
gen 3784
mp 2661 3006 3785
intro 3786
= 112 69
= 127 671
= 254 1
* 127 112
= 64 3791
= 1 17
+ 472 1
= 3794 1234
imp 3795 89
all 3796
imp 3797 89
+ 1239 471
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 3806 89
imp 1231 3807
imp 3808 89
imp 3809 89
imp 386 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
= 414 1199
imp 3819 89
all 3820
imp 3821 89
+ 1204 112
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 89
imp 1196 3831
imp 3832 89
imp 3833 89
imp 386 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
= 17 1
imp 3842 3843
imp 1224 3844
= 414 1333
imp 3846 89
all 3847
imp 3848 89
+ 1338 112
= 17 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
imp 3857 89
imp 1330 3858
imp 3859 89
imp 3860 89
imp 386 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 104
imp 1575 3870
all 3871
spec 581 254 2689
spec 3872 5 3873
spec 3845 112 3874
mp 1259 3875 2689
mp 3818 3876 2689
refl 5
law 3878
subst 3793 5 112 3877 3879
* 127 1
= 3881 3791
= 1 5
= 112 0
imp 2382 3884
* 59 508
= 3886 17
imp 3887 89
imp 1156 3888
imp 3889 89
imp 3890 89
imp 2414 3891
imp 3892 89
imp 3893 89
imp 1662 3894
imp 3895 89
imp 3896 89
imp 2390 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 2388 3911
imp 3912 89
imp 3885 3913
imp 3914 89
imp 3915 89
imp 2378 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3353 104
imp 3272 3922
imp 3383 2283
imp 3427 2291
imp 3925 89
imp 3926 89
imp 1662 3927
imp 3928 89
imp 3929 89
imp 3391 3930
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
imp 3389 3944
imp 3945 89
imp 3924 3946
imp 3947 89
imp 3948 89
imp 3379 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3457 104
imp 3954 3955
all 3956
+ 1189 127
= 442 3958
imp 3959 89
all 3960
imp 3961 89
= 442 2389
imp 3962 3963
+ 3958 1
= 3965 51
imp 3966 89
all 3967
imp 3968 89
imp 3969 191
imp 3970 89
imp 3964 3971
imp 3972 89
imp 3973 2316
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3973 2350
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 104
imp 3978 3984
all 3985
all 3986
spec 2360 471 2689
spec 3987 254 3988
spec 3957 1 3989
spec 3923 17 3990
mp 2444 3991 2689
mp 3921 3992 2689
refl 1
law 3994
subst 3883 1 17 3993 3995
refl 671
law 3997
subst 3882 17 1 3996 3998
subst 3792 112 5 3880 3999
subst 3790 59 671 4000 2689
intro 4001
mp 1469 2689 2689
intro 4003
intro 4004
mp 2445 2689 4005
intro 4006
dne 4007
mp 1469 4002 4008
intro 4009
mp 2444 2689 2689
intro 4011
intro 4012
mp 2445 2689 4013
intro 4014
dne 4015
mp 2444 4010 4016
intro 4017
mp 2446 2689 2689
intro 4019
intro 4020
mp 2448 2689 4021
intro 4022
dne 4023
mp 2446 4018 4024
intro 4025
mp 1259 2689 2689
intro 4027
intro 4028
mp 2448 2689 4029
intro 4030
dne 4031
mp 1259 4026 4032
intro 4033
mp 2449 4034 2689
mp 3789 2689 4035
intro 4036
gen 4037
mp 2451 2689 4038
intro 4039
dne 4040
mp 3788 2689 4041
intro 4042
gen 4043
mp 2454 2689 4044
intro 4045
dne 4046
intro 4047
intro 4048
intro 4049
gen 4050
gen 4051
gen 4052
gen 4053
gen 4054
mp 2544 3787 4055
intro 4056
imp 810 3884
= 2476 17
imp 4059 89
all 4060
imp 4061 89
= 2481 254
imp 2506 3891
imp 4064 89
imp 4065 89
imp 1794 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4062 4083
imp 4084 89
imp 4058 4085
imp 4086 89
imp 810 191
imp 1794 2623
imp 4089 89
imp 4090 89
imp 4063 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4062 4105
imp 4106 89
imp 4088 4107
imp 4108 89
= 112 1
imp 4109 4110
imp 4087 4111
= 414 471
imp 4113 89
all 4114
imp 4115 89
imp 4116 1316
= 1040 112
imp 4118 89
all 4119
imp 4120 89
= 1045 471
imp 1224 2570
imp 4123 89
imp 4124 89
imp 4122 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4121 4139
imp 4140 89
imp 4117 4141
imp 4142 89
imp 4116 191
imp 1224 1447
imp 4145 89
imp 4146 89
imp 4122 4147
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
imp 4158 89
all 4159
imp 4160 89
imp 4121 4161
imp 4162 89
imp 4144 4163
imp 4164 89
imp 4165 104
imp 4143 4166
all 4167
spec 1442 1 2689
spec 1441 112 4169
spec 4168 17 4170
spec 4112 5 4171
mp 2315 4172 2689
imp 2474 2283
imp 2506 2291
imp 4175 89
imp 4176 89
imp 1662 4177
imp 4178 89
imp 4179 89
imp 2482 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 2480 4194
imp 4195 89
imp 4174 4196
imp 4197 89
imp 4198 89
imp 2470 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 2561 3884
imp 1122 3891
imp 4206 89
imp 4207 89
imp 1662 4208
imp 4209 89
imp 4210 89
imp 2567 4211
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
imp 2566 4225
imp 4226 89
imp 4205 4227
imp 4228 89
imp 4229 89
imp 2557 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 2470 4198
imp 4235 4236
all 3179
+ 945 127
= 442 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 3054
+ 4239 1
= 4245 51
imp 4246 89
all 4247
imp 4248 89
imp 4249 191
imp 4250 89
imp 4244 4251
imp 4252 89
imp 4253 2316
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 3069 2236
imp 4258 4259
all 4260
all 4261
spec 2326 127 2689
spec 4262 112 4263
spec 4238 5 4264
spec 4237 1 4265
mp 4204 4266 2689
mp 2278 4267 2689
mp 2349 4173 4268
intro 4269
mp 2315 2689 2689
intro 4271
intro 4272
mp 2317 2689 4273
intro 4274
dne 4275
mp 2315 4270 4276
intro 4277
mp 2278 2689 2689
intro 4279
intro 4280
mp 2317 2689 4281
intro 4282
dne 4283
mp 2278 4278 4284
intro 4285
mp 2318 4286 2689
mp 37 2689 4287
intro 4288
gen 4289
mp 2320 2689 4290
intro 4291
dne 4292
intro 4293
intro 4294
gen 4295
gen 4296
gen 4297
gen 4298
mp 2361 4057 4299
intro 4300
= 169 127
imp 4302 89
all 4303
imp 4304 89
imp 4305 2283
= 1515 254
imp 1794 2294
imp 4308 89
imp 4309 89
imp 4307 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 2681 4324
imp 4325 89
imp 4306 4326
imp 4327 89
imp 2474 3884
imp 1662 4066
imp 4330 89
imp 4331 89
imp 2482 4332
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
imp 2480 4346
imp 4347 89
imp 4329 4348
imp 4349 89
= 2977 1769
imp 2268 4351
imp 2274 1316
imp 4353 89
imp 4352 4354
imp 4355 89
= 2977 1992
imp 2460 4357
imp 2466 1316
imp 4359 89
imp 4358 4360
imp 4361 89
imp 2470 104
imp 4362 4363
= 2977 2456
imp 2547 4365
imp 2553 1316
imp 4367 89
imp 4366 4368
imp 4369 89
imp 2557 104
imp 4370 4371
all 4372
= 113 2362
imp 4374 89
all 4375
imp 4376 89
= 18 2367
imp 4377 4378
= 2370 112
imp 4380 89
all 4381
imp 4382 89
imp 4383 1316
imp 4384 89
imp 4379 4385
imp 4386 89
= 25 2367
imp 4377 4388
imp 4383 191
imp 4390 89
imp 4389 4391
imp 4392 89
imp 4393 104
imp 4387 4394
all 4395
all 4396
spec 2263 1769 2689
spec 4397 51 4398
spec 4373 1 4399
spec 4364 5 4400
mp 2278 4401 2689
mp 4356 4402 2689
subst 4350 1 5 4403 2689
intro 4404
mp 2315 4405 4276
intro 4406
mp 2278 4407 4284
intro 4408
mp 2318 4409 2689
mp 4328 2689 4410
intro 4411
gen 4412
mp 2320 2689 4413
intro 4414
dne 4415
intro 4416
intro 4417
gen 4418
gen 4419
gen 4420
gen 4421
mp 2327 4301 4422
intro 4423
imp 132 89
= 18 25
+ 1 112
= 4427 13
= 112 5
imp 4428 4429
all 4430
spec 46 5 2689
spec 4431 1 4432
spec 44 17 4433
= 2202 1
= 1 135
mp 2254 2689 2689
intro 4437
intro 4438
mp 2257 2689 4439
intro 4440
dne 4441
imp 2480 89
= 8 254
imp 4444 89
all 4445
imp 4446 89
imp 4443 4447
spec 206 112 2689
spec 4448 17 4449
mp 4425 4450 2689
mp 1321 4442 4451
refl 25
law 4453
subst 4436 25 112 4452 4454
mp 2249 2689 2689
intro 4456
intro 4457
mp 2252 2689 4458
intro 4459
dne 4460
mp 1321 4461 4451
subst 4435 112 25 4455 4462
mp 4426 4434 4463
mp 104 2689 4464
intro 4465
mp 2255 2689 2689
intro 4467
intro 4468
mp 2257 2689 4469
intro 4470
dne 4471
mp 132 4472 2689
subst 3883 1 0 4473 3995
mp 2250 2689 2689
intro 4475
intro 4476
mp 2252 2689 4477
intro 4478
dne 4479
mp 132 4480 2689
subst 3843 0 1 4474 4481
mp 104 2689 4482
intro 4483
mp 4425 4466 4484
intro 4485
dne 4486
intro 4487
intro 4488
gen 4489
gen 4490
gen 4491
gen 4492
mp 2264 4424 4493
intro 4494
imp 2203 89
all 4496
imp 4497 89
= 442 18
imp 4498 4499
+ 2202 1
= 4501 51
imp 4502 89
all 4503
imp 4504 89
imp 4505 191
imp 4506 89
imp 4500 4507
imp 4508 89
imp 4509 89
all 4510
= 25 1769
imp 4512 89
all 4513
imp 4514 89
= 8 2202
imp 4515 4516
= 2205 17
imp 4518 89
all 4519
imp 4520 89
imp 4521 191
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
spec 243 8 2689
spec 4528 51 4529
imp 2355 89
all 4531
imp 4532 89
imp 962 191
= 1322 254
imp 1794 1416
imp 4536 89
imp 4537 89
imp 4535 4538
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
imp 4549 89
all 4550
imp 4551 89
imp 117 4552
imp 4553 89
imp 4534 4554
imp 4555 89
imp 4556 89
all 4557
spec 2196 1 2689
spec 2195 5 4559
imp 2536 89
all 4561
imp 4562 89
spec 4561 1 2689
= 2977 2202
imp 2201 4565
imp 2209 1316
imp 4567 89
imp 4566 4568
imp 4569 89
imp 4570 4557
imp 4571 89
spec 2353 5 2689
mp 4570 2689 2689
mp 4556 4574 2689
intro 4575
mp 4572 4573 4576
intro 4577
mp 2355 4564 4578
intro 4579
mp 4563 2689 4580
intro 4581
gen 4582
mp 4558 4560 4583
intro 4584
dne 4585
mp 4533 2689 4586
intro 4587
gen 4588
mp 4511 4530 4589
intro 4590
dne 4591
gen 4592
gen 4593
mp 2247 4495 4594
intro 4595
s 275
+ 4597 1
= 4598 17
imp 4599 89
all 4600
imp 4601 89
imp 4602 191
= 25 275
imp 4604 89
all 4605
imp 4606 89
= 1187 472
= 1056 2078
imp 4609 89
all 4610
imp 4611 89
+ 2083 254
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
imp 4620 89
imp 2075 4621
imp 4622 89
imp 4623 89
imp 386 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 1285
imp 4633 89
imp 4634 89
imp 4608 4635
imp 4636 89
imp 4637 89
all 4638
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
imp 4607 4649
imp 4650 89
imp 4603 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
all 4656
imp 2196 4657
all 4658
imp 602 191
= 25 0
imp 4661 89
all 4662
imp 4663 89
= 1187 0
= 1056 373
imp 4666 89
all 4667
imp 4668 89
+ 378 254
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
imp 4677 89
imp 413 4678
imp 4679 89
imp 4680 89
imp 386 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 1285
imp 4690 89
imp 4691 89
imp 4665 4692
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
imp 4703 89
all 4704
imp 4705 89
imp 4664 4706
imp 4707 89
imp 4660 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
all 4713
ind 2196
imp 606 1767
imp 216 89
all 4717
imp 4718 89
= 1769 0
imp 4689 1827
imp 4721 89
imp 4722 89
imp 4720 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4719 4737
imp 4738 89
imp 4716 4739
imp 4740 89
spec 4711 0 2689
imp 606 4741
spec 1850 0 2689
spec 4743 1 4744
= 0 1
imp 4746 89
imp 4747 606
imp 97 4748
spec 210 0 2689
spec 4749 1 4750
spec 97 1 2689
mp 97 4751 4752
refl 0
law 4754
subst 191 0 1 2689 4755
mp 191 2689 4756
intro 4757
mp 4747 4753 4758
mp 606 4745 4759
mp 4741 4742 4760
intro 4761
mp 4713 2689 4762
intro 4763
imp 606 1625
imp 4689 2035
imp 4766 89
imp 4767 89
imp 4720 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4719 4782
imp 4783 89
imp 4765 4784
imp 4785 89
spec 4711 51 2689
subst 3883 1 0 2689 3995
spec 1716 0 2689
subst 4786 0 1 4788 4789
mp 4786 4787 4790
intro 4791
mp 4713 2689 4792
intro 4793
mp 192 4764 4794
intro 4795
dne 4796
gen 4797
mp 4714 4715 4798
spec 198 1 2689
mp 192 4800 2689
= 2128 112
imp 4802 89
all 4803
imp 4804 89
imp 4805 191
= 113 252
imp 4807 89
all 4808
imp 4809 89
= 1322 1032
imp 2162 1416
imp 4812 89
imp 4813 89
imp 4811 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4810 4828
imp 4829 89
imp 4806 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
= 253 17
imp 4836 89
all 4837
imp 4838 89
imp 4839 191
= 1187 508
imp 1358 1285
imp 4842 89
imp 4843 89
imp 4841 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 2676 4858
imp 4859 89
imp 4840 4860
imp 4861 89
imp 4862 89
all 4863
= 1056 17
imp 4865 89
all 4866
imp 4867 89
imp 4868 191
= 25 254
imp 4870 89
all 4871
imp 4872 89
= 1187 912
imp 1551 1285
imp 4875 89
imp 4876 89
imp 4874 4877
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
imp 4873 4891
imp 4892 89
imp 4869 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
spec 4898 1 2689
= 1950 127
imp 4900 89
all 4901
imp 4902 89
imp 4903 191
= 128 255
imp 4905 89
all 4906
imp 4907 89
= 1515 1232
imp 1991 1578
imp 4910 89
imp 4911 89
imp 4909 4912
imp 4913 89
imp 4914 89
all 4915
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
imp 4908 4926
imp 4927 89
imp 4904 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
= 1056 275
imp 4934 89
all 4935
imp 4936 89
imp 4937 191
= 2067 912
imp 1551 2106
imp 4940 89
imp 4941 89
imp 4939 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 2614 4956
imp 4957 89
imp 4938 4958
imp 4959 89
imp 4960 89
all 4961
= 3794 17
imp 4963 89
all 4964
imp 4965 89
imp 4966 191
= 25 471
imp 4968 89
all 4969
imp 4970 89
= 1187 945
= 1056 1097
imp 4973 89
all 4974
imp 4975 89
+ 1102 254
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 89
imp 1093 4985
imp 4986 89
imp 4987 89
imp 386 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 1285
imp 4997 89
imp 4998 89
imp 4972 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 4971 5013
imp 5014 89
imp 4967 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
spec 5020 6 2689
s 472
+ 5022 1
= 5023 254
imp 5024 89
all 5025
imp 5026 89
imp 5027 191
= 2476 472
imp 5029 89
all 5030
imp 5031 89
= 2481 1197
= 169 3215
imp 5034 89
all 5035
imp 5036 89
imp 5037 410
all 5038
all 5039
s 1095
* 5041 5
s 5042
= 1056 5043
imp 5044 89
all 5045
imp 5046 89
* 1 5043
+ 5048 254
= 17 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5047 5054
imp 5055 89
imp 5056 89
imp 5040 5057
imp 5058 89
imp 5059 89
imp 386 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 2623
imp 5069 89
imp 5070 89
imp 5033 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5032 5085
imp 5086 89
imp 5028 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 4903 216
imp 1575 1998
imp 5094 89
imp 5095 89
imp 1991 5096
imp 5097 89
imp 5098 89
imp 4909 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 4908 5113
imp 5114 89
imp 5093 5115
imp 5116 89
spec 5090 8 2689
= 5023 5
imp 5119 89
all 5120
imp 5121 89
= 18 0
imp 5122 5123
= 8 472
imp 5125 89
all 5126
imp 5127 89
= 1769 1197
* 59 2456
= 5130 17
imp 5131 89
imp 1156 5132
imp 5133 89
imp 5134 89
imp 1818 5135
imp 5136 89
imp 5137 89
imp 5068 5138
imp 5139 89
imp 5140 89
imp 5129 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5128 5155
imp 5156 89
imp 5124 5157
imp 5158 89
= 1 127
refl 112
law 5161
subst 5160 112 168 2689 5162
= 1056 112
imp 5164 89
all 5165
imp 5166 89
imp 5167 1316
= 113 254
imp 5169 89
all 5170
imp 5171 89
= 1322 912
imp 1551 1391
imp 5174 89
imp 5175 89
imp 5173 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5172 5190
imp 5191 89
imp 5168 5192
imp 5193 89
= 3794 127
imp 5195 89
all 5196
imp 5197 89
imp 5198 2283
= 128 471
imp 5200 89
all 5201
imp 5202 89
= 1515 945
imp 4996 2294
imp 5205 89
imp 5206 89
imp 5204 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5203 5221
imp 5222 89
imp 5199 5223
imp 5224 89
= 3794 252
imp 5226 89
all 5227
imp 5228 89
imp 5229 191
= 1888 945
imp 4996 1927
imp 5232 89
imp 5233 89
imp 5231 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 3013 5248
imp 5249 89
imp 5230 5250
imp 5251 89
= 5023 252
imp 5253 89
all 5254
imp 5255 89
imp 5256 4661
= 253 472
imp 5258 89
all 5259
imp 5260 89
= 1888 1197
+ 471 127
* 59 5263
= 5264 17
imp 5265 89
imp 1156 5266
imp 5267 89
imp 5268 89
imp 1924 5269
imp 5270 89
imp 5271 89
imp 5068 5272
imp 5273 89
imp 5274 89
imp 5262 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5261 5289
imp 5290 89
imp 5257 5291
imp 5292 89
imp 5252 5293
imp 5225 5294
= 1033 254
imp 5296 89
all 5297
imp 5298 89
imp 5299 1316
= 2476 508
imp 5301 89
all 5302
imp 5303 89
= 2481 1046
imp 1085 2509
imp 5306 89
imp 5307 89
imp 5305 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5304 5322
imp 5323 89
imp 5300 5324
imp 5325 89
= 1033 255
imp 5327 89
all 5328
imp 5329 89
imp 5330 191
+ 1232 112
= 5332 1046
= 253 1966
imp 5334 89
all 5335
imp 5336 89
+ 1971 127
= 17 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5337 5343
imp 5344 89
imp 5345 89
imp 1963 5346
imp 5347 89
imp 5348 89
imp 386 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 1282
imp 5358 89
imp 5359 89
imp 1085 5360
imp 5361 89
imp 5362 89
imp 5333 5363
imp 5364 89
imp 5365 89
all 5366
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
imp 3083 5377
imp 5378 89
imp 5331 5379
imp 5380 89
s 1032
+ 5382 1
= 5383 255
imp 5384 89
all 5385
imp 5386 89
imp 5387 216
= 1056 1032
imp 5389 89
all 5390
imp 5391 89
= 5332 1331
= 169 3400
imp 5394 89
all 5395
imp 5396 89
imp 5397 410
all 5398
all 5399
s 1058
* 5401 5
s 5402
= 1056 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 254
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 89
imp 5400 5417
imp 5418 89
imp 5419 89
imp 386 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5357 1998
imp 5429 89
imp 5430 89
imp 5428 5431
imp 5432 89
imp 5433 89
imp 5393 5434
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
imp 5445 89
all 5446
imp 5447 89
imp 5392 5448
imp 5449 89
imp 5388 5450
imp 5451 89
imp 5381 5452
imp 5326 5453
all 5454
+ 1232 1
= 5456 112
imp 5457 89
all 5458
imp 5459 89
imp 5460 1316
= 113 912
imp 5462 89
all 5463
imp 5464 89
= 1322 1189
= 1056 3217
imp 5467 89
all 5468
imp 5469 89
+ 3222 254
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 3214 5479
imp 5480 89
imp 5481 89
imp 386 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 1391
imp 5491 89
imp 5492 89
imp 5466 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5465 5507
imp 5508 89
imp 5461 5509
imp 5510 89
= 5456 275
imp 5512 89
all 5513
imp 5514 89
imp 5515 191
= 414 912
imp 5517 89
all 5518
imp 5519 89
= 2067 1189
imp 5490 2106
imp 5522 89
imp 5523 89
imp 5521 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5520 5538
imp 5539 89
imp 5516 5540
imp 5541 89
s 1232
+ 5543 1
= 5544 275
imp 5545 89
all 5546
imp 5547 89
imp 5548 216
= 414 1232
imp 5550 89
all 5551
imp 5552 89
= 2067 1524
= 169 3509
imp 5555 89
all 5556
imp 5557 89
imp 5558 410
all 5559
all 5560
s 3215
* 5562 5
s 5563
= 1056 5564
imp 5565 89
all 5566
imp 5567 89
* 1 5564
+ 5569 254
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5568 5575
imp 5576 89
imp 5577 89
imp 5561 5578
imp 5579 89
imp 5580 89
imp 386 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 2165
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
imp 5542 5610
imp 5511 5611
all 5612
all 5613
spec 2191 127 2689
spec 5614 17 5615
spec 5455 5 5616
spec 5295 1 5617
mp 5194 5618 2689
mp 4960 5619 2689
subst 5159 168 112 5163 5620
mp 5117 5118 5621
intro 5622
mp 5092 2689 5623
intro 5624
gen 5625
mp 4962 5021 5626
intro 5627
dne 5628
mp 4933 2689 5629
intro 5630
gen 5631
mp 4864 4899 5632
intro 5633
dne 5634
mp 4835 2689 5635
intro 5636
gen 5637
mp 196 4801 5638
intro 5639
dne 5640
mp 4656 2689 5641
intro 5642
+ 394 1
= 5644 5
imp 5645 89
all 5646
imp 5647 89
imp 5648 1625
= 8 168
imp 5650 89
all 5651
imp 5652 89
= 1769 255
= 169 1331
imp 5655 89
all 5656
imp 5657 89
imp 5658 410
all 5659
all 5660
* 5543 5
s 5662
= 1056 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 254
= 17 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
imp 5676 89
imp 5661 5677
imp 5678 89
imp 5679 89
imp 386 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 2035
imp 5689 89
imp 5690 89
imp 5654 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5653 5705
imp 5706 89
imp 5649 5707
imp 5708 89
spec 4654 51 2689
= 4598 5
imp 5711 89
all 5712
imp 5713 89
imp 5714 1625
= 8 275
imp 5716 89
all 5717
imp 5718 89
= 1769 472
imp 4632 2035
imp 5721 89
imp 5722 89
imp 5720 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5719 5737
imp 5738 89
imp 5715 5739
imp 5740 89
spec 1716 6 2689
subst 5741 0 1 4788 5742
mp 5709 5710 5743
intro 5744
mp 4656 2689 5745
intro 5746
mp 192 5643 5747
intro 5748
dne 5749
gen 5750
intro 5751
gen 5752
mp 4659 4799 5753
mp 2197 4596 5754
intro 5755
imp 1315 89
= 112 17
imp 5758 89
= 17 112
imp 5760 89
imp 4110 89
= 253 5
imp 5763 89
all 5764
imp 5765 89
imp 5762 5766
imp 858 5767
spec 210 17 2689
spec 5768 112 5769
= 1056 5
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5775 4447
spec 585 112 2689
spec 5776 17 5777
mp 5757 5778 2689
mp 1321 5770 5779
= 1 112
refl 17
law 5782
subst 5781 17 112 2689 5783
mp 5758 2689 5784
intro 5785
mp 5761 5780 5786
imp 1954 5123
imp 1924 5135
imp 5789 89
imp 5790 89
imp 1991 5791
imp 5792 89
imp 5793 89
imp 1956 5794
imp 5795 89
imp 5796 89
all 5797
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
imp 259 5808
imp 5809 89
imp 5788 5810
imp 5811 89
imp 1882 1316
imp 1924 1388
imp 5814 89
imp 5815 89
imp 1551 5816
imp 5817 89
imp 5818 89
imp 1889 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 1887 5833
imp 5834 89
imp 5813 5835
imp 5836 89
imp 1509 2283
imp 1551 2294
imp 5839 89
imp 5840 89
imp 1516 5841
imp 5842 89
imp 5843 89
all 5844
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
imp 1514 5855
imp 5856 89
imp 5838 5857
imp 5858 89
+ 252 5
= 5860 254
= 3794 254
imp 5862 89
all 5863
imp 5864 89
imp 5865 3884
= 2476 471
imp 5867 89
all 5868
imp 5869 89
= 2481 945
imp 4996 4066
imp 5872 89
imp 5873 89
imp 5871 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5870 5888
imp 5889 89
imp 5866 5890
imp 5891 89
= 3794 255
imp 5893 89
all 5894
imp 5895 89
imp 5896 191
= 1056 471
imp 5898 89
all 5899
imp 5900 89
= 5332 945
imp 4996 5360
imp 5903 89
imp 5904 89
imp 5902 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5901 5919
imp 5920 89
imp 5897 5921
imp 5922 89
= 5023 255
imp 5924 89
all 5925
imp 5926 89
= 113 0
imp 5927 5928
= 1056 472
imp 5930 89
all 5931
imp 5932 89
= 5332 1197
+ 508 127
* 59 5935
= 5936 17
imp 5937 89
imp 1156 5938
imp 5939 89
imp 5940 89
imp 5357 5941
imp 5942 89
imp 5943 89
imp 5068 5944
imp 5945 89
imp 5946 89
imp 5934 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5933 5961
imp 5962 89
imp 5929 5963
imp 5964 89
imp 5923 5965
imp 5892 5966
imp 5861 5967
+ 255 17
= 5969 471
imp 1037 1316
imp 1085 2570
imp 5972 89
imp 5973 89
imp 1047 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 1044 5988
imp 5989 89
imp 5971 5990
imp 5991 89
= 1033 472
imp 5993 89
all 5994
imp 5995 89
imp 5996 191
= 3794 508
imp 5998 89
all 5999
imp 6000 89
+ 1197 112
= 6002 1046
= 253 5043
imp 6004 89
all 6005
imp 6006 89
+ 5048 127
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6007 6013
imp 6014 89
imp 6015 89
imp 5040 6016
imp 6017 89
imp 6018 89
imp 386 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 1282
imp 6028 89
imp 6029 89
imp 1085 6030
imp 6031 89
imp 6032 89
imp 6003 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6001 6047
imp 6048 89
imp 5997 6049
imp 6050 89
= 5383 472
imp 6052 89
all 6053
imp 6054 89
imp 6055 216
= 3794 1032
imp 6057 89
all 6058
imp 6059 89
= 6002 1331
imp 6027 1998
imp 6062 89
imp 6063 89
imp 5428 6064
imp 6065 89
imp 6066 89
imp 6061 6067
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
imp 6078 89
all 6079
imp 6080 89
imp 6060 6081
imp 6082 89
imp 6056 6083
imp 6084 89
imp 6051 6085
imp 5992 6086
imp 5970 6087
all 6088
+ 472 17
= 6090 508
= 5456 508
imp 6092 89
all 6093
imp 6094 89
imp 6095 1316
= 2384 912
imp 6097 89
all 6098
imp 6099 89
= 2389 1189
imp 5490 2417
imp 6102 89
imp 6103 89
imp 6101 6104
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
imp 6100 6118
imp 6119 89
imp 6096 6120
imp 6121 89
= 5456 1032
imp 6123 89
all 6124
imp 6125 89
imp 6126 191
= 1033 912
imp 6128 89
all 6129
imp 6130 89
+ 1331 112
= 6132 1189
= 253 5403
imp 6134 89
all 6135
imp 6136 89
+ 5408 127
= 17 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6137 6143
imp 6144 89
imp 6145 89
imp 5400 6146
imp 6147 89
imp 6148 89
imp 386 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 1282
imp 6158 89
imp 6159 89
imp 5490 6160
imp 6161 89
imp 6162 89
imp 6133 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6131 6177
imp 6178 89
imp 6127 6179
imp 6180 89
= 5544 1032
imp 6182 89
all 6183
imp 6184 89
imp 6185 216
= 1033 1232
imp 6187 89
all 6188
imp 6189 89
= 6132 1524
imp 6157 1998
imp 6192 89
imp 6193 89
imp 5589 6194
imp 6195 89
imp 6196 89
imp 6191 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6190 6211
imp 6212 89
imp 6186 6213
imp 6214 89
imp 6181 6215
imp 6122 6216
imp 6091 6217
all 6218
all 6219
= 1852 912
+ 1197 1
= 6222 127
imp 6223 89
all 6224
imp 6225 89
imp 6226 1316
= 128 945
imp 6228 89
all 6229
imp 6230 89
= 1515 1094
= 1056 3402
imp 6233 89
all 6234
imp 6235 89
+ 3407 254
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 6244 89
imp 3399 6245
imp 6246 89
imp 6247 89
imp 386 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 1857
imp 6257 89
imp 6258 89
imp 6232 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6231 6273
imp 6274 89
imp 6227 6275
imp 6276 89
= 6222 252
imp 6278 89
all 6279
imp 6280 89
imp 6281 191
= 253 945
imp 6283 89
all 6284
imp 6285 89
= 1888 1094
imp 6256 1927
imp 6288 89
imp 6289 89
imp 6287 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6286 6304
imp 6305 89
imp 6282 6306
imp 6307 89
+ 2076 1
= 6309 252
imp 6310 89
all 6311
imp 6312 89
imp 6313 216
= 253 1197
imp 6315 89
all 6316
imp 6317 89
= 1888 1095
= 169 3619
imp 6320 89
all 6321
imp 6322 89
imp 6323 410
all 6324
all 6325
s 3400
* 6327 5
s 6328
= 1056 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 254
= 17 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
imp 6342 89
imp 6326 6343
imp 6344 89
imp 6345 89
imp 386 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 2001
imp 6355 89
imp 6356 89
imp 6319 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6318 6371
imp 6372 89
imp 6314 6373
imp 6374 89
imp 6308 6375
imp 6277 6376
imp 6221 6377
all 6378
all 6379
all 6380
spec 2029 127 2689
spec 6381 112 6382
spec 6220 1 6383
spec 6089 17 6384
spec 5968 5 6385
mp 2063 6386 2689
mp 5859 6387 2689
mp 5837 6388 2689
mp 5812 2689 6389
intro 6390
gen 6391
mp 2065 5787 6392
intro 6393
dne 6394
mp 2186 2689 6395
intro 6396
imp 1954 191
imp 1991 1927
imp 6399 89
imp 6400 89
imp 1956 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 259 6415
imp 6416 89
imp 6398 6417
imp 6418 89
= 1 18
= 13 51
= 414 112
imp 6422 89
all 6423
imp 6424 89
imp 6425 1625
= 113 112
imp 6427 89
all 6428
imp 6429 89
= 1322 471
imp 1382 1692
imp 6432 89
imp 6433 89
imp 1224 6434
imp 6435 89
imp 6436 89
imp 6431 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6430 6451
imp 6452 89
imp 6426 6453
imp 6454 89
imp 6425 1316
imp 1224 1391
imp 6457 89
imp 6458 89
imp 6431 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6430 6473
imp 6474 89
imp 6456 6475
imp 6476 89
= 253 127
imp 6478 89
all 6479
imp 6480 89
imp 6481 2283
= 128 127
imp 6483 89
all 6484
imp 6485 89
= 1515 508
imp 1358 2294
imp 6488 89
imp 6489 89
imp 6487 6490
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
imp 6486 6504
imp 6505 89
imp 6482 6506
imp 6507 89
imp 6481 191
imp 1358 1578
imp 6510 89
imp 6511 89
imp 6487 6512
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
imp 6523 89
all 6524
imp 6525 89
imp 6486 6526
imp 6527 89
imp 6509 6528
imp 6529 89
imp 6530 3843
imp 6508 6531
= 1056 254
imp 6533 89
all 6534
imp 6535 89
imp 6536 1316
= 2476 254
imp 6538 89
all 6539
imp 6540 89
= 2481 912
imp 1551 2509
imp 6543 89
imp 6544 89
imp 6542 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6541 6559
imp 6560 89
imp 6537 6561
imp 6562 89
imp 6536 191
imp 1551 2623
imp 6565 89
imp 6566 89
imp 6542 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6541 6581
imp 6582 89
imp 6564 6583
imp 6584 89
imp 6585 104
imp 6563 6586
all 6587
= 3794 112
imp 6589 89
all 6590
imp 6591 89
imp 6592 1316
= 113 471
imp 6594 89
all 6595
imp 6596 89
= 1322 945
imp 4996 1391
imp 6599 89
imp 6600 89
imp 6598 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6597 6615
imp 6616 89
imp 6593 6617
imp 6618 89
imp 6592 191
imp 4996 1416
imp 6621 89
imp 6622 89
imp 6598 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6597 6637
imp 6638 89
imp 6620 6639
imp 6640 89
imp 6641 104
imp 6619 6642
all 6643
all 6644
spec 1442 17 2689
spec 6645 17 6646
spec 6588 5 6647
spec 6532 51 6648
subst 2315 112 17 2689 2689
mp 6477 6649 6650
spec 2056 17 2689
mp 6455 6651 6652
subst 3793 5 51 6653 3879
= 442 51
imp 1948 191
imp 1882 6656
imp 5017 191
imp 4966 6658
all 6659
spec 1310 112 2689
spec 6660 168 6661
spec 6657 1 6662
= 7 252
imp 6664 89
all 6665
imp 6666 89
subst 5160 112 17 2689 5162
spec 92 168 2689
subst 6667 17 112 6668 6669
mp 2061 6663 6670
mp 2127 6671 2689
subst 3883 1 0 6672 3995
add0 51
law 6674
subst 6655 0 1 6673 6675
subst 6421 51 5 6654 6676
refl 8
law 6678
subst 6420 8 51 6677 6679
imp 6667 1625
= 1888 127
imp 1924 1692
imp 6683 89
imp 6684 89
imp 1662 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 5766 6702
imp 6703 89
imp 6681 6704
imp 6705 89
= 275 193
refl 168
law 6708
subst 6707 17 112 6668 6709
spec 2056 168 2689
subst 6706 168 275 6710 6711
subst 6419 51 8 6680 6712
mp 2186 2689 6713
intro 6714
mp 5759 6397 6715
intro 6716
dne 6717
mp 2186 2689 6718
intro 6719
= 13 0
imp 1599 191
imp 1509 6722
spec 6660 17 6661
spec 6723 5 6724
mp 1315 6725 2689
mp 1412 6726 2689
subst 3793 5 0 6727 3879
= 2 0
= 113 275
imp 6730 89
all 6731
imp 6732 89
imp 858 5774
imp 1509 6734
= 3794 5
imp 6736 89
all 6737
imp 6738 89
imp 108 6739
imp 4966 6740
all 6741
spec 125 275 2689
spec 6742 17 6743
spec 6735 168 6744
mp 1315 6745 2689
spec 102 17 2689
mp 6733 6746 6747
mp 2061 6663 6748
mp 2127 6749 2689
subst 3883 1 0 6750 3995
add0 0
law 6752
subst 6729 0 1 6751 6753
subst 6721 0 5 6728 6754
subst 6420 8 0 6755 6679
= 1950 5
imp 6757 89
all 6758
imp 6759 89
imp 6760 1767
= 8 255
imp 6762 89
all 6763
imp 6764 89
= 1769 1232
imp 1991 1827
imp 6767 89
imp 6768 89
imp 6766 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6765 6783
imp 6784 89
imp 6761 6785
imp 6786 89
imp 6760 6787
spec 1850 275 2689
spec 6788 168 6789
= 1950 6
imp 6791 89
all 6792
imp 6793 89
imp 5774 6794
spec 175 275 2689
spec 6795 17 6796
mp 1315 6797 2689
mp 2132 6790 6798
subst 6419 0 8 6756 6799
mp 2186 2689 6800
intro 6801
mp 5757 6720 6802
intro 6803
dne 6804
intro 6805
intro 6806
gen 6807
gen 6808
gen 6809
gen 6810
mp 2192 5756 6811
intro 6812
spec 1027 1 2689
= 169 17
imp 6815 89
all 6816
imp 6817 89
imp 6818 1625
= 25 17
imp 6820 89
all 6821
imp 6822 89
= 1187 254
imp 1259 1692
imp 6825 89
imp 6826 89
imp 1794 6827
imp 6828 89
imp 6829 89
imp 6824 6830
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
imp 6823 6844
imp 6845 89
imp 6819 6846
imp 6847 89
* 52 51
= 6849 1
+ 5 0
= 6851 5
= 2742 17
= 1687 5
imp 6854 6455
imp 438 6855
imp 577 6856
imp 577 6857
imp 6853 6858
= 2737 112
= 1056 1131
imp 6861 89
all 6862
imp 6863 89
+ 1136 254
= 17 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6864 6870
imp 6871 89
imp 6872 89
imp 1129 6873
imp 6874 89
imp 6875 89
imp 386 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6481 1625
imp 1575 1692
imp 6886 89
imp 6887 89
imp 1358 6888
imp 6889 89
imp 6890 89
imp 6487 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6486 6905
imp 6906 89
imp 6885 6907
imp 6908 89
imp 1688 6909
imp 438 6910
imp 1505 6911
imp 6884 6912
imp 6860 6913
all 6914
= 2844 127
imp 6536 1625
imp 2506 1692
imp 6918 89
imp 6919 89
imp 1551 6920
imp 6921 89
imp 6922 89
imp 6542 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6541 6937
imp 6938 89
imp 6917 6939
imp 6940 89
imp 1688 6941
imp 438 6942
imp 1818 6943
imp 1662 6944
imp 6916 6945
all 6946
all 6947
= 3794 471
imp 6949 89
all 6950
imp 6951 89
imp 6952 1625
= 1040 471
imp 6954 89
all 6955
imp 6956 89
= 1045 945
imp 1122 1692
imp 6959 89
imp 6960 89
imp 4996 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6957 6978
imp 6979 89
imp 6953 6980
imp 6981 89
imp 1688 6982
imp 1156 6983
imp 1259 6984
imp 1794 6985
imp 6824 6986
all 6987
all 6988
all 6989
= 1033 508
imp 6991 89
all 6992
imp 6993 89
imp 6994 1038
= 2384 508
imp 6996 89
all 6997
imp 6998 89
= 2389 1046
imp 2414 1162
imp 7001 89
imp 7002 89
imp 1085 7003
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
imp 1261 7024
imp 1156 7025
imp 1382 7026
imp 1224 7027
imp 6431 7028
all 7029
all 7030
all 7031
all 7032
= 5456 471
imp 7034 89
all 7035
imp 7036 89
imp 7037 1038
= 1040 912
imp 7039 89
all 7040
imp 7041 89
= 1045 1189
imp 5490 1165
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
imp 1261 7064
imp 1156 7065
imp 1259 7066
imp 1358 7067
imp 4841 7068
all 7069
all 7070
all 7071
all 7072
all 7073
spec 1619 5 2689
spec 7074 5 7075
spec 7033 51 7076
spec 6990 0 7077
spec 6948 1 7078
spec 6915 1 7079
spec 6859 51 7080
add0 5
law 7082
mp 6852 7081 7083
mp 994 7084 2689
mp 994 7085 2689
mp 598 7086 2689
* 5 51
* 7088 51
= 7089 1
spec 53 1 2689
= 7089 52
refl 6849
law 7093
subst 7092 52 1 7091 7094
subst 7090 52 1 7091 7095
mp 6850 7087 7096
mp 6848 2689 7097
intro 7098
gen 7099
mp 1026 6814 7100
intro 7101
dne 7102
gen 7103
mp 2057 6813 7104
intro 7105
= 414 1234
imp 7107 89
all 7108
imp 7109 89
+ 1239 112
= 17 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7110 7116
imp 7117 89
imp 7118 89
imp 1231 7119
imp 7120 89
imp 7121 89
imp 386 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
spec 1027 127 2689
imp 5927 5123
imp 5357 5135
imp 7135 89
imp 7136 89
imp 5068 7137
imp 7138 89
imp 7139 89
imp 5934 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 5933 7154
imp 7155 89
imp 7134 7156
imp 7157 89
= 2202 0
imp 6055 7159
* 59 2367
= 7161 17
imp 7162 89
imp 1156 7163
imp 7164 89
imp 7165 89
imp 6027 7166
imp 7167 89
imp 7168 89
imp 5428 7169
imp 7170 89
imp 7171 89
imp 6061 7172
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
imp 7183 89
all 7184
imp 7185 89
imp 6060 7186
imp 7187 89
imp 7160 7188
imp 7189 89
imp 6185 4720
* 59 2362
= 7192 17
imp 7193 89
imp 1156 7194
imp 7195 89
imp 7196 89
imp 6157 7197
imp 7198 89
imp 7199 89
imp 5589 7200
imp 7201 89
imp 7202 89
imp 6191 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 6190 7217
imp 7218 89
imp 7191 7219
imp 7220 89
* 255 1
* 1130 7222
* 7223 1769
* 1032 17
= 7224 7225
* 1232 112
s 7227
+ 7228 1
= 7229 5663
imp 7230 89
all 7231
imp 7232 89
+ 5668 7227
= 17 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7233 7239
imp 7240 89
imp 7241 89
imp 5661 7242
imp 7243 89
imp 7244 89
imp 386 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
* 1197 127
s 7254
+ 7255 1
= 7256 2078
imp 7257 89
all 7258
imp 7259 89
+ 2083 7254
= 17 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7260 7266
imp 7267 89
imp 7268 89
imp 2075 7269
imp 7270 89
imp 7271 89
imp 386 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
* 1331 254
s 7281
+ 7282 1
= 7283 1899
imp 7284 89
all 7285
imp 7286 89
+ 1904 7281
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 89
imp 1896 7296
imp 7297 89
imp 7298 89
imp 386 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
+ 472 255
= 7308 1032
+ 1032 472
= 7310 1232
* 1524 471
s 7312
+ 7313 1
= 7314 1966
imp 7315 89
all 7316
imp 7317 89
+ 1971 7312
= 17 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
imp 7326 89
imp 1963 7327
imp 7328 89
imp 7329 89
imp 386 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
= 414 2078
imp 7339 89
all 7340
imp 7341 89
+ 2083 112
= 17 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7342 7348
imp 7349 89
imp 7350 89
imp 2075 7351
imp 7352 89
imp 7353 89
imp 386 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
* 7225 1
* 7363 1992
= 7364 7227
= 6309 1232
imp 7366 89
all 7367
imp 7368 89
= 1992 0
imp 7369 7370
= 5456 1197
imp 7372 89
all 7373
imp 7374 89
+ 1524 112
= 7376 1095
= 253 5564
imp 7378 89
all 7379
imp 7380 89
+ 5569 127
= 17 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
imp 7389 89
imp 5561 7390
imp 7391 89
imp 7392 89
imp 386 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
* 59 3180
= 7402 17
imp 7403 89
imp 1156 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 7409 89
imp 6354 7410
imp 7411 89
imp 7412 89
imp 7377 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7375 7427
imp 7428 89
imp 7371 7429
imp 7430 89
imp 7365 7431
imp 7362 7432
imp 7307 7433
imp 7338 7434
imp 7311 7435
+ 1232 1032
= 7437 1197
* 1095 508
s 7439
+ 7440 1
= 7441 5043
imp 7442 89
all 7443
imp 7444 89
+ 5048 7439
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7445 7451
imp 7452 89
imp 7453 89
imp 5040 7454
imp 7455 89
imp 7456 89
imp 386 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
= 414 1899
imp 7466 89
all 7467
imp 7468 89
+ 1904 112
= 17 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7469 7475
imp 7476 89
imp 7477 89
imp 1896 7478
imp 7479 89
imp 7480 89
imp 386 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
= 5130 7254
+ 1897 1
= 7491 1197
imp 7492 89
all 7493
imp 7494 89
= 2456 0
imp 7495 7496
= 6222 1331
imp 7498 89
all 7499
imp 7500 89
+ 1095 112
= 7502 1058
s 3501
= 169 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 410
all 7509
all 7510
s 3509
* 7512 5
s 7513
= 1056 7514
imp 7515 89
all 7516
imp 7517 89
* 1 7514
+ 7519 254
= 17 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7518 7525
imp 7526 89
imp 7527 89
imp 7511 7528
imp 7529 89
imp 7530 89
imp 386 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
= 253 6329
imp 7540 89
all 7541
imp 7542 89
+ 6334 127
= 17 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7543 7549
imp 7550 89
imp 7551 89
imp 6326 7552
imp 7553 89
imp 7554 89
imp 386 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
* 59 3365
= 7564 17
imp 7565 89
imp 1156 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
imp 7571 89
imp 7539 7572
imp 7573 89
imp 7574 89
imp 7503 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7501 7589
imp 7590 89
imp 7497 7591
imp 7592 89
imp 7490 7593
imp 7489 7594
imp 5357 7595
imp 7465 7596
imp 7438 7597
all 7598
+ 1197 1232
= 7600 1331
= 414 1966
imp 7602 89
all 7603
imp 7604 89
+ 1971 112
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
imp 7613 89
imp 1963 7614
imp 7615 89
imp 7616 89
imp 386 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
+ 1964 1
= 7626 1331
imp 7627 89
all 7628
imp 7629 89
= 2367 0
imp 7630 7631
+ 1331 1
= 7633 1524
imp 7634 89
all 7635
imp 7636 89
+ 1058 112
= 7638 3215
s 3611
= 169 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 410
all 7645
all 7646
s 3619
* 7648 5
s 7649
= 1056 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 254
= 17 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
imp 7663 89
imp 7647 7664
imp 7665 89
imp 7666 89
imp 386 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
= 253 7514
imp 7676 89
all 7677
imp 7678 89
+ 7519 127
= 17 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7679 7685
imp 7686 89
imp 7687 89
imp 7511 7688
imp 7689 89
imp 7690 89
imp 386 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
* 59 3474
= 7700 17
imp 7701 89
imp 1156 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 89
imp 7675 7708
imp 7709 89
imp 7710 89
imp 7639 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7637 7725
imp 7726 89
imp 7632 7727
imp 7728 89
imp 7162 7729
imp 7625 7730
imp 6027 7731
imp 5428 7732
imp 7601 7733
all 7734
all 7735
+ 5041 1
= 7737 1524
imp 7738 89
all 7739
imp 7740 89
= 2362 0
imp 7741 7742
+ 1524 1
= 7744 1095
imp 7745 89
all 7746
imp 7747 89
+ 3215 112
= 7749 3400
v n20
s 7751
= 169 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 410
all 7757
all 7758
s 7504
* 7760 5
s 7761
= 1056 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 254
= 17 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
imp 7775 89
imp 7759 7776
imp 7777 89
imp 7778 89
imp 386 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
= 253 7650
imp 7788 89
all 7789
imp 7790 89
+ 7655 127
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7791 7797
imp 7798 89
imp 7799 89
imp 7647 7800
imp 7801 89
imp 7802 89
imp 386 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
* 59 3584
= 7812 17
imp 7813 89
imp 1156 7814
imp 7815 89
imp 7816 89
imp 7811 7817
imp 7818 89
imp 7819 89
imp 7787 7820
imp 7821 89
imp 7822 89
imp 7750 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7748 7837
imp 7838 89
imp 7743 7839
imp 7840 89
imp 7193 7841
imp 1156 7842
imp 6157 7843
imp 5589 7844
imp 6191 7845
all 7846
all 7847
all 7848
+ 5401 1
= 7850 1095
imp 7851 89
all 7852
imp 7853 89
imp 7854 1038
+ 1095 1
= 7856 1058
imp 7857 89
all 7858
imp 7859 89
+ 3400 112
= 7861 3509
v n21
s 7863
= 169 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 410
all 7869
all 7870
s 7640
* 7872 5
s 7873
= 1056 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 254
= 17 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
imp 7887 89
imp 7871 7888
imp 7889 89
imp 7890 89
imp 386 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
= 253 7762
imp 7900 89
all 7901
imp 7902 89
+ 7767 127
= 17 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7903 7909
imp 7910 89
imp 7911 89
imp 7759 7912
imp 7913 89
imp 7914 89
imp 386 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 1162
imp 7924 89
imp 7925 89
imp 7899 7926
imp 7927 89
imp 7928 89
imp 7862 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7860 7943
imp 7944 89
imp 7855 7945
imp 7946 89
imp 1261 7947
imp 1156 7948
imp 7401 7949
imp 6354 7950
imp 7377 7951
all 7952
all 7953
all 7954
all 7955
= 1187 1058
+ 5562 1
= 7958 471
imp 7959 89
all 7960
imp 7961 89
imp 7962 1038
= 1040 3215
imp 7964 89
all 7965
imp 7966 89
= 1045 3619
v n22
s 7969
= 169 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 410
all 7975
all 7976
s 7752
* 7978 5
s 7979
= 1056 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 254
= 17 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
imp 7993 89
imp 7977 7994
imp 7995 89
imp 7996 89
imp 386 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 1165
imp 8006 89
imp 8007 89
imp 7968 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 7967 8022
imp 8023 89
imp 7963 8024
imp 8025 89
imp 1261 8026
imp 1156 8027
imp 1259 8028
imp 7539 8029
imp 7957 8030
all 8031
all 8032
all 8033
all 8034
all 8035
spec 1619 1032 2689
spec 8036 472 8037
spec 7956 1769 8038
spec 7849 255 8039
spec 7736 7225 8040
spec 7599 1130 8041
spec 7436 7222 8042
= 7310 1
+ 472 254
s 8045
+ 1032 471
s 8047
= 8048 193
refl 8046
law 8050
subst 8049 8045 508 2689 8051
+ 254 471
+ 51 8053
+ 51 8054
= 1 8048
= 8048 1
+ 8054 51
+ 471 508
+ 51 8059
+ 8060 51
= 8061 1
+ 8053 51
+ 51 8063
+ 8059 51
+ 51 8065
= 8066 442
= 8065 1
+ 51 471
+ 254 8069
+ 471 442
+ 51 1040
= 8071 8072
+ 508 8
+ 5 2384
= 8074 8075
all 8076
spec 34 254 2689
spec 8077 51 8078
spec 8073 471 8079
+ 471 51
+ 254 8081
+ 508 51
+ 471 8083
= 8084 1040
+ 1 508
= 2384 8086
spec 15 471 2689
spec 8087 51 8088
refl 8082
law 8090
subst 8085 8081 8069 8089 8091
+ 8059 1
+ 471 2384
= 8093 8094
+ 508 5
+ 8096 1
= 8097 8074
all 8098
spec 23 254 2689
spec 8099 471 8100
spec 8095 51 8101
subst 8068 8082 8070 8092 8102
subst 8068 8070 8054 8080 8103
refl 8064
law 8105
subst 8067 8063 8054 8104 8106
+ 8060 1
+ 51 8093
= 8108 8109
+ 2977 1
+ 51 8
= 8111 8112
all 8113
spec 23 51 2689
spec 8114 8053 8115
spec 8110 51 8116
subst 8062 8064 8055 8107 8117
s 8054
= 1 8061
+ 8054 0
s 8121
+ 8060 0
s 8123
= 8124 193
add0 8054
law 8126
refl 8122
law 8128
subst 8125 8121 8054 8127 8129
addS 8054 0
law 8131
subst 8062 8122 8119 8130 8132
refl 8058
law 8134
subst 8120 8058 8119 8133 8135
= 8047 1
+ 8069 254
+ 51 508
+ 8139 471
= 8140 1
+ 51 2456
+ 51 2367
= 8143 442
spec 8087 254 8088
refl 8142
law 8146
subst 8144 2456 8053 8145 8147
+ 8139 1
+ 51 2384
= 8149 8150
spec 8114 471 8115
spec 8151 254 8152
subst 8141 8142 8054 8148 8153
+ 1 471
= 8047 8155
= 1032 1
= 1 8083
= 8083 1
s 2754
s 2813
= 8161 193
add0 471
law 8163
refl 8160
law 8165
subst 8162 2754 471 8164 8166
addS 471 0
law 8168
subst 8159 8160 472 8167 8169
refl 8081
law 8171
subst 8158 8081 472 8170 8172
subst 8157 8081 8069 8089 8173
refl 8045
law 8175
subst 8156 472 8069 8174 8176
subst 8137 8138 8054 8154 8177
subst 8049 8045 8054 8178 8051
subst 8057 8119 8058 8136 8179
subst 8057 8058 8055 8118 8180
subst 8056 8046 8055 8181 8051
+ 51 254
+ 8069 8183
+ 8139 8069
= 8185 1
+ 471 8183
+ 51 8187
+ 508 8069
+ 51 8189
= 8190 442
= 8189 1
+ 508 442
= 8193 8150
+ 912 8
+ 5 3200
= 8195 8196
all 8197
spec 34 471 2689
spec 8198 51 8199
spec 8194 254 8200
subst 8192 8142 8054 8148 8201
refl 8188
law 8203
subst 8191 8187 8054 8202 8204
spec 8151 8183 8152
subst 8186 8188 8055 8205 8206
+ 8069 255
+ 8139 472
= 8209 8149
= 472 1
+ 254 51
= 1040 8155
spec 15 254 2689
spec 8213 51 8214
= 1 8081
= 8081 1
s 2759
= 8160 193
add0 254
law 8220
refl 8218
law 8222
subst 8219 2759 254 8221 8223
addS 254 0
law 8225
subst 8217 8218 255 8224 8226
refl 8212
law 8228
subst 8216 8212 255 8227 8229
subst 8211 8212 8183 8215 8230
refl 8208
law 8232
subst 8210 255 8183 8231 8233
+ 1 472
= 7310 8235
refl 7308
law 8237
subst 8236 472 8069 8174 8238
subst 8044 8208 8184 8234 8239
subst 8044 8184 8055 8207 8240
subst 8044 8055 8046 8182 8241
subst 8044 8046 1032 8052 8242
mp 7309 8043 8243
= 414 1526
imp 8245 89
all 8246
imp 8247 89
+ 1531 112
= 17 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8256 89
imp 1523 8257
imp 8258 89
imp 8259 89
imp 386 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
* 1524 112
s 8269
+ 8270 1
= 8271 1966
imp 8272 89
all 8273
imp 8274 89
+ 1971 8269
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
imp 1963 8284
imp 8285 89
imp 8286 89
imp 386 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8268 8295
spec 1023 508 2689
spec 8296 17 8297
mp 1358 8298 2689
mp 7307 8244 8299
* 1331 112
s 8301
+ 8302 1
= 8303 1899
imp 8304 89
all 8305
imp 8306 89
+ 1904 8301
= 17 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
imp 8315 89
imp 1896 8316
imp 8317 89
imp 8318 89
imp 386 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 3869 8327
spec 1023 471 2689
spec 8328 5 8329
mp 1382 8330 2689
mp 7280 8300 8331
* 1197 112
s 8333
+ 8334 1
= 8335 2078
imp 8336 89
all 8337
imp 8338 89
+ 2083 8333
= 17 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8339 8345
imp 8346 89
imp 8347 89
imp 2075 8348
imp 8349 89
imp 8350 89
imp 386 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 3842 8359
spec 1023 254 2689
spec 8360 1 8361
mp 7130 8362 2689
mp 7253 8332 8363
* 7225 1130
* 8365 1992
= 8366 1
* 5 7222
* 8368 127
* 472 8369
* 1130 1
* 8371 112
* 255 8372
+ 8370 8373
* 17 1130
* 8375 254
* 1032 8376
* 7225 5
* 8378 127
* 472 8379
+ 8377 8380
= 8381 1
* 472 17
* 255 17
+ 8383 8384
* 1032 112
* 472 112
+ 8386 8387
* 193 112
= 8388 8389
= 1 912
= 1 8047
subst 8392 8045 508 2689 8176
refl 508
law 8394
subst 8391 508 8045 8393 8395
= 8388 1
* 17 254
* 17 471
+ 8398 8399
+ 17 8400
+ 17 8401
* 8046 17
* 8048 112
= 1 8404
= 8404 1
* 8055 17
+ 51 8060
* 8408 112
= 8409 1
* 51 17
* 8054 17
+ 8411 8412
* 51 112
* 8060 112
+ 8414 8415
= 8416 1
+ 17 8412
+ 112 8415
= 8419 113
= 8415 1
* 8053 17
+ 8411 8422
* 8059 112
+ 8414 8424
= 8425 1
+ 17 8422
+ 112 8424
= 8428 113
= 8424 1
* 254 17
* 471 17
+ 8431 8432
* 471 112
* 508 112
+ 8434 8435
= 8436 1
+ 8398 8432
* 112 471
+ 8439 8435
+ 8439 1
= 8440 8441
* 508 1
* 1 508
= 8443 8444
spec 66 471 2689
spec 8445 17 8446
refl 8438
law 8448
subst 8442 8432 8399 8447 8449
+ 1 8435
= 8436 8451
* 471 1
* 1 471
= 8453 8454
spec 66 254 2689
spec 8455 17 8456
refl 8433
law 8458
subst 8452 8431 8398 8457 8459
subst 8437 8438 8400 8450 8460
* 8059 1
+ 8453 8443
= 8462 8463
* 8096 1
+ 8443 59
= 8465 8466
all 8467
spec 80 254 2689
spec 8468 471 8469
spec 8464 17 8470
subst 8430 8433 8400 8461 8471
refl 8427
law 8473
subst 8429 8422 8400 8472 8474
+ 1 8424
= 8425 8476
spec 56 17 2689
refl 8423
law 8479
subst 8477 8411 17 8478 8480
subst 8426 8427 8401 8475 8481
* 8060 1
+ 55 8462
= 8483 8484
* 2977 1
+ 55 59
= 8486 8487
all 8488
spec 80 51 2689
spec 8489 8053 8490
spec 8485 17 8491
subst 8421 8423 8401 8482 8492
refl 8418
law 8494
subst 8420 8412 8401 8493 8495
+ 1 8415
= 8416 8497
refl 8413
law 8499
subst 8498 8411 17 8478 8500
subst 8417 8418 8402 8496 8501
* 8408 1
+ 55 8483
= 8503 8504
spec 8489 8054 8490
spec 8505 17 8506
subst 8410 8413 8402 8502 8507
* 1 112
= 8404 8509
refl 8403
law 8511
subst 8510 8046 8055 8181 8512
subst 8406 8407 8402 8508 8513
subst 8405 8403 8402 8514 8512
+ 17 8399
+ 17 8398
+ 8516 8517
* 112 508
+ 112 8519
+ 112 8439
+ 8520 8521
= 8522 1
+ 8399 8517
+ 17 8524
+ 8519 8521
+ 112 8526
= 8527 113
= 8526 1
+ 8399 8398
+ 17 8530
+ 8519 8439
+ 112 8532
= 8533 113
+ 8519 1
+ 1 8519
= 8535 8536
spec 15 8399 2689
spec 8537 8398 8538
refl 8531
law 8540
subst 8534 8530 8400 8539 8541
+ 8519 113
+ 112 8535
= 8543 8544
* 127 912
+ 8546 8
+ 8546 1
+ 5 8548
= 8547 8549
all 8550
spec 34 8399 2689
spec 8551 17 8552
spec 8545 8398 8553
subst 8529 8531 8401 8542 8554
refl 8525
law 8556
subst 8528 8524 8401 8555 8557
+ 8520 1
= 8559 8544
+ 127 5
+ 8561 1
+ 127 8
= 8562 8563
all 8564
spec 23 17 2689
spec 8565 8399 8566
spec 8560 8517 8567
subst 8523 8525 8402 8558 8568
+ 8516 8384
+ 8520 8387
= 8571 8559
= 8387 1
* 8183 17
* 8069 112
= 8575 1
+ 8411 8431
+ 8414 8434
= 8578 1
+ 17 8431
+ 112 8434
= 8581 113
refl 8580
law 8583
subst 8582 8431 8398 8457 8584
+ 1 8434
= 8578 8586
refl 8577
law 8588
subst 8587 8411 17 8478 8589
subst 8579 8580 8517 8585 8590
* 8069 1
+ 55 8453
= 8592 8593
spec 8489 254 8490
spec 8594 17 8595
subst 8576 8577 8517 8591 8596
= 8387 8509
refl 8384
law 8599
subst 8598 255 8183 8231 8600
subst 8573 8574 8517 8597 8601
refl 8570
law 8603
subst 8572 8384 8517 8602 8604
+ 1 8387
= 8388 8606
= 8386 1
* 8069 17
* 8139 112
= 8610 1
+ 8411 8432
+ 8414 8435
= 8613 1
+ 17 8432
+ 112 8435
= 8616 113
refl 8615
law 8618
subst 8617 8432 8399 8447 8619
= 8613 8451
refl 8612
law 8622
subst 8621 8411 17 8478 8623
subst 8614 8615 8516 8620 8624
* 8139 1
+ 55 8443
= 8626 8627
spec 8489 471 8490
spec 8628 17 8629
subst 8611 8612 8516 8625 8630
= 8386 8509
refl 8383
law 8633
subst 8632 472 8069 8174 8634
subst 8608 8609 8516 8631 8635
refl 8385
law 8637
subst 8607 8383 8516 8636 8638
subst 8397 8570 8518 8605 8639
subst 8397 8518 8402 8569 8640
subst 8397 8402 8403 8515 8641
subst 8390 8045 508 8396 8642
* 1032 1
+ 8644 8380
= 8645 8388
= 1 8376
+ 471 255
= 8648 508
imp 6095 1038
imp 5490 7003
imp 8651 89
imp 8652 89
imp 6101 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 6100 8667
imp 8668 89
imp 8650 8669
imp 8670 89
= 6222 912
imp 8672 89
all 8673
imp 8674 89
= 254 0
imp 8675 8676
= 3200 945
imp 8678 89
all 8679
imp 8680 89
= 3205 1094
* 59 945
= 8683 17
imp 8684 89
imp 1156 8685
imp 8686 89
imp 8687 89
imp 3242 8688
imp 8689 89
imp 8690 89
imp 6256 8691
imp 8692 89
imp 8693 89
imp 8682 8694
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
imp 8681 8708
imp 8709 89
imp 8677 8710
imp 8711 89
+ 508 472
= 8713 912
= 3794 1526
imp 8715 89
all 8716
imp 8717 89
+ 1531 471
= 17 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
imp 8726 89
imp 1523 8727
imp 8728 89
imp 8729 89
imp 386 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
* 70 254
= 8739 112
imp 7362 8740
imp 1358 8741
imp 8738 8742
imp 8714 8743
imp 8712 8744
= 7633 945
imp 8746 89
all 8747
imp 8748 89
= 471 0
imp 8749 8750
= 3385 1046
imp 8752 89
all 8753
imp 8754 89
= 3390 1057
= 1056 3511
imp 8757 89
all 8758
imp 8759 89
+ 3516 254
= 17 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8760 8766
imp 8767 89
imp 8768 89
imp 3508 8769
imp 8770 89
imp 8771 89
imp 386 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
* 59 1046
= 8781 17
imp 8782 89
imp 1156 8783
imp 8784 89
imp 8785 89
imp 3427 8786
imp 8787 89
imp 8788 89
imp 8780 8789
imp 8790 89
imp 8791 89
imp 8756 8792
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
imp 8755 8806
imp 8807 89
imp 8751 8808
imp 8809 89
+ 912 1032
= 8811 945
= 1033 1097
imp 8813 89
all 8814
imp 8815 89
+ 1102 508
= 17 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8816 8822
imp 8823 89
imp 8824 89
imp 1093 8825
imp 8826 89
imp 8827 89
imp 386 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
= 2286 127
imp 7489 8837
imp 2506 8838
imp 8836 8839
imp 8812 8840
imp 8810 8841
all 8842
= 7744 1046
imp 8844 89
all 8845
imp 8846 89
= 508 0
imp 8847 8848
= 3494 1189
imp 8850 89
all 8851
imp 8852 89
= 3499 1086
= 1056 3621
imp 8855 89
all 8856
imp 8857 89
+ 3626 254
= 17 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8858 8864
imp 8865 89
imp 8866 89
imp 3618 8867
imp 8868 89
imp 8869 89
imp 386 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
* 59 1189
= 8879 17
imp 8880 89
imp 1156 8881
imp 8882 89
imp 8883 89
imp 3536 8884
imp 8885 89
imp 8886 89
imp 8878 8887
imp 8888 89
imp 8889 89
imp 8854 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8853 8904
imp 8905 89
imp 8849 8906
imp 8907 89
+ 945 1232
= 8909 1046
imp 7625 3887
imp 1122 8911
imp 1085 8912
imp 8910 8913
imp 8908 8914
all 8915
all 8916
= 7856 1189
imp 8918 89
all 8919
imp 8920 89
= 912 0
imp 8921 8922
= 3604 1094
imp 8924 89
all 8925
imp 8926 89
= 3609 1048
= 169 7751
imp 8929 89
all 8930
imp 8931 89
imp 8932 410
all 8933
all 8934
* 7504 5
s 8936
= 1056 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 254
= 17 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
imp 8950 89
imp 8935 8951
imp 8952 89
imp 8953 89
imp 386 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
* 59 1094
= 8963 17
imp 8964 89
imp 1156 8965
imp 8966 89
imp 8967 89
imp 3646 8968
imp 8969 89
imp 8970 89
imp 8962 8971
imp 8972 89
imp 8973 89
imp 8928 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8927 8988
imp 8989 89
imp 8923 8990
imp 8991 89
imp 1156 1158
imp 2414 8993
imp 5490 8994
imp 6101 8995
imp 8992 8996
all 8997
all 8998
all 8999
+ 1058 1
= 9001 1094
imp 9002 89
all 9003
imp 9004 89
imp 9005 1038
+ 1094 1
= 9007 1057
imp 9008 89
all 9009
imp 9010 89
+ 1048 112
= 9012 3207
= 169 7863
imp 9014 89
all 9015
imp 9016 89
imp 9017 410
all 9018
all 9019
* 7640 5
s 9021
= 1056 9022
imp 9023 89
all 9024
imp 9025 89
* 1 9022
+ 9027 254
= 17 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9026 9033
imp 9034 89
imp 9035 89
imp 9020 9036
imp 9037 89
imp 9038 89
imp 386 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
= 253 8937
imp 9048 89
all 9049
imp 9050 89
+ 8942 127
= 17 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
imp 9059 89
imp 8935 9060
imp 9061 89
imp 9062 89
imp 386 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 1162
imp 9072 89
imp 9073 89
imp 9047 9074
imp 9075 89
imp 9076 89
imp 9013 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9011 9091
imp 9092 89
imp 9006 9093
imp 9094 89
imp 3242 1262
imp 6256 9096
imp 8682 9097
imp 9095 9098
all 9099
all 9100
all 9101
all 9102
+ 3215 1
= 9104 471
imp 9105 89
all 9106
imp 9107 89
imp 9108 1038
= 1040 1086
imp 9110 89
all 9111
imp 9112 89
= 1045 3392
= 169 7969
imp 9115 89
all 9116
imp 9117 89
imp 9118 410
all 9119
all 9120
* 7752 5
s 9122
= 1056 9123
imp 9124 89
all 9125
imp 9126 89
* 1 9123
+ 9128 254
= 17 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9127 9134
imp 9135 89
imp 9136 89
imp 9121 9137
imp 9138 89
imp 9139 89
imp 386 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 1165
imp 9149 89
imp 9150 89
imp 9114 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9113 9165
imp 9166 89
imp 9109 9167
imp 9168 89
= 1187 1057
imp 8780 1263
imp 9170 9171
imp 9169 9172
all 9173
all 9174
all 9175
all 9176
all 9177
spec 1272 508 2689
spec 9178 471 9179
spec 9103 127 9180
spec 9000 255 9181
spec 8917 17 9182
spec 8843 5 9183
spec 8745 7222 9184
mp 8671 9185 2689
= 8713 1
subst 8392 8045 8054 8178 8176
= 8713 2384
refl 8648
law 9190
subst 9189 255 8183 8231 9191
subst 9187 8187 8054 8202 9192
subst 9187 8054 8045 9188 9193
subst 9187 8045 508 2689 9194
mp 8649 9186 9195
mp 1358 9196 2689
mp 1382 9197 2689
mp 7253 9198 8363
refl 8369
law 9200
subst 8647 8369 17 9199 9201
* 472 1
+ 8386 9203
= 9204 8388
= 1 8379
= 8045 508
imp 6126 3884
imp 6157 3891
imp 9209 89
imp 9210 89
imp 5490 9211
imp 9212 89
imp 9213 89
imp 6133 9214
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
imp 9225 89
all 9226
imp 9227 89
imp 6131 9228
imp 9229 89
imp 9208 9230
imp 9231 89
= 6222 1232
imp 9233 89
all 9234
imp 9235 89
imp 9236 1038
= 5456 945
imp 9238 89
all 9239
imp 9240 89
= 7376 1094
imp 7401 1162
imp 9243 89
imp 9244 89
imp 6256 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9241 9262
imp 9263 89
imp 9237 9264
imp 9265 89
= 8047 912
* 7363 127
= 9268 112
imp 3842 9269
imp 7307 9270
imp 8738 9271
imp 9267 9272
imp 9266 9273
= 7633 1197
imp 9275 89
all 9276
imp 9277 89
imp 9278 8676
= 6222 1046
imp 9280 89
all 9281
imp 9282 89
= 7502 1057
imp 7563 8688
imp 9285 89
imp 9286 89
imp 8780 9287
imp 9288 89
imp 9289 89
imp 9284 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9283 9304
imp 9305 89
imp 9279 9306
imp 9307 89
+ 1232 508
= 9309 945
= 1383 127
imp 3869 9311
imp 5357 9312
imp 8836 9313
imp 9310 9314
imp 9308 9315
all 9316
= 7744 1331
imp 9318 89
all 9319
imp 9320 89
imp 9321 8750
= 7633 1189
imp 9323 89
all 9324
imp 9325 89
= 7638 1086
imp 7699 8786
imp 9328 89
imp 9329 89
imp 8878 9330
imp 9331 89
imp 9332 89
imp 9327 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9326 9347
imp 9348 89
imp 9322 9349
imp 9350 89
+ 1197 912
= 9352 1046
imp 8268 2287
imp 6027 9354
imp 1085 9355
imp 9353 9356
imp 9351 9357
all 9358
all 9359
= 7856 1524
imp 9361 89
all 9362
imp 9363 89
imp 9364 8848
= 7744 1094
imp 9366 89
all 9367
imp 9368 89
= 7749 1048
imp 7811 8884
imp 9371 89
imp 9372 89
imp 8962 9373
imp 9374 89
imp 9375 89
imp 9370 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9369 9390
imp 9391 89
imp 9365 9392
imp 9393 89
imp 1156 3887
imp 6157 9395
imp 5490 9396
imp 6133 9397
imp 9394 9398
all 9399
all 9400
all 9401
= 9001 1095
imp 9403 89
all 9404
imp 9405 89
imp 9406 1038
= 7856 1057
imp 9408 89
all 9409
imp 9410 89
= 7861 3207
imp 9047 7926
imp 9413 89
imp 9414 89
imp 9412 9415
imp 9416 89
imp 9417 89
all 9418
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
imp 9411 9429
imp 9430 89
imp 9407 9431
imp 9432 89
imp 7401 1262
imp 6256 9434
imp 9242 9435
imp 9433 9436
all 9437
all 9438
all 9439
all 9440
spec 9178 472 9179
spec 9441 112 9442
spec 9402 254 9443
spec 9360 17 9444
spec 9317 1130 9445
spec 9274 1 9446
mp 9232 9447 2689
mp 9207 9448 2689
mp 1358 9449 2689
mp 7280 9450 8331
mp 7130 9451 2689
refl 8372
law 9453
subst 9206 8372 17 9452 9454
subst 9205 17 8372 9455 8638
subst 8646 17 8369 9202 9456
subst 8382 8385 7225 8643 9457
* 5 112
* 1 9459
* 112 254
* 5 9461
* 1 9462
* 254 471
* 112 9464
* 5 9465
* 1 9466
* 5 8439
* 1 9468
* 5 127
* 1 9470
* 127 254
* 5 9472
* 1 9473
* 127 9464
* 5 9475
* 1 9476
* 127 471
* 5 9478
* 1 9479
+ 9477 9480
+ 9474 9481
+ 9471 9482
+ 9469 9483
+ 9467 9484
+ 9463 9485
+ 9460 9486
= 1 8381
+ 9467 9469
+ 9463 9489
+ 9460 9490
+ 9483 9491
* 5 8398
* 17 9464
* 5 9494
* 471 508
* 254 9496
* 17 9497
* 5 9498
* 254 508
* 17 9500
* 5 9501
+ 9499 9502
+ 9495 9503
+ 9493 9504
* 17 127
* 5 9506
* 17 9478
* 5 9508
* 127 9496
* 17 9510
* 5 9511
* 127 508
* 17 9513
* 5 9514
+ 9512 9515
+ 9509 9516
+ 9507 9517
+ 9505 9518
= 9519 1
+ 9469 9482
+ 9467 9521
+ 9463 9522
+ 9460 9523
+ 9471 9524
+ 9515 9504
+ 9512 9526
+ 9509 9527
+ 9507 9528
+ 9493 9529
= 9530 1
+ 9471 9523
+ 9460 9532
+ 9493 9528
+ 9507 9534
+ 9507 1
= 9535 9536
= 9534 1
+ 9471 9522
+ 9463 9539
+ 9493 9527
+ 9509 9541
+ 9509 1
= 9542 9543
= 9541 1
+ 9471 9521
+ 9467 9546
+ 9493 9526
+ 9512 9548
+ 9512 1
= 9549 9550
+ 9515 1
+ 9493 9552
+ 9493 1
+ 9515 9554
= 9553 9555
* 17 8439
+ 9557 8
+ 9557 1
+ 5 9559
= 9558 9560
all 9561
spec 34 9471 2689
spec 9562 9469 9563
spec 9556 9482 9564
refl 9547
law 9566
subst 9551 9546 9484 9565 9567
+ 9493 9550
+ 9512 9554
= 9569 9570
spec 9562 9467 9563
spec 9571 9521 9572
subst 9545 9547 9485 9568 9573
refl 9540
law 9575
subst 9544 9539 9485 9574 9576
+ 9493 9543
+ 9509 9554
= 9578 9579
spec 9562 9463 9563
spec 9580 9522 9581
subst 9538 9540 9486 9577 9582
refl 9533
law 9584
subst 9537 9532 9486 9583 9585
+ 9493 9536
+ 9507 9554
= 9587 9588
spec 9562 9460 9563
spec 9589 9523 9590
subst 9531 9533 9487 9586 9591
+ 9482 9491
+ 9471 9593
+ 9504 9518
+ 9493 9595
= 9596 9554
= 9595 1
+ 9469 9481
+ 9467 9599
+ 9463 9600
+ 9460 9601
+ 9474 9602
+ 9515 9503
+ 9512 9604
+ 9509 9605
+ 9507 9606
+ 9495 9607
= 9608 1
+ 9474 9601
+ 9460 9610
+ 9495 9606
+ 9507 9612
= 9613 9536
= 9612 1
+ 9474 9600
+ 9463 9616
+ 9495 9605
+ 9509 9618
= 9619 9543
= 9618 1
+ 9474 9599
+ 9467 9622
+ 9495 9604
+ 9512 9624
= 9625 9550
+ 9495 9552
+ 9495 1
+ 9515 9628
= 9627 9629
* 112 9496
* 17 9631
+ 9632 8
+ 9632 1
+ 5 9634
= 9633 9635
all 9636
spec 34 9474 2689
spec 9637 9469 9638
spec 9630 9481 9639
refl 9623
law 9641
subst 9626 9622 9521 9640 9642
+ 9495 9550
+ 9512 9628
= 9644 9645
spec 9637 9467 9638
spec 9646 9599 9647
subst 9621 9623 9522 9643 9648
refl 9617
law 9650
subst 9620 9616 9522 9649 9651
+ 9495 9543
+ 9509 9628
= 9653 9654
spec 9637 9463 9638
spec 9655 9600 9656
subst 9615 9617 9523 9652 9657
refl 9611
law 9659
subst 9614 9610 9523 9658 9660
+ 9495 9536
+ 9507 9628
= 9662 9663
spec 9637 9460 9638
spec 9664 9601 9665
subst 9609 9611 9524 9661 9666
+ 9481 9491
+ 9474 9668
+ 9503 9518
+ 9495 9670
= 9671 9628
= 9670 1
+ 9469 9480
+ 9467 9674
+ 9463 9675
+ 9460 9676
+ 9477 9677
+ 9515 9502
+ 9512 9679
+ 9509 9680
+ 9507 9681
+ 9499 9682
= 9683 1
+ 9477 9676
+ 9460 9685
+ 9499 9681
+ 9507 9687
= 9688 9536
= 9687 1
+ 9477 9675
+ 9463 9691
+ 9499 9680
+ 9509 9693
= 9694 9543
= 9693 1
+ 9477 9674
+ 9467 9697
+ 9499 9679
+ 9512 9699
= 9700 9550
+ 9499 9552
+ 9499 1
+ 9515 9703
= 9702 9704
* 508 912
* 471 9706
* 112 9707
* 17 9708
+ 9709 8
+ 9709 1
+ 5 9711
= 9710 9712
all 9713
spec 34 9477 2689
spec 9714 9469 9715
spec 9705 9480 9716
refl 9698
law 9718
subst 9701 9697 9599 9717 9719
+ 9499 9550
+ 9512 9703
= 9721 9722
spec 9714 9467 9715
spec 9723 9674 9724
subst 9696 9698 9600 9720 9725
refl 9692
law 9727
subst 9695 9691 9600 9726 9728
+ 9499 9543
+ 9509 9703
= 9730 9731
spec 9714 9463 9715
spec 9732 9675 9733
subst 9690 9692 9601 9729 9734
refl 9686
law 9736
subst 9689 9685 9601 9735 9737
+ 9499 9536
+ 9507 9703
= 9739 9740
spec 9714 9460 9715
spec 9741 9676 9742
subst 9684 9686 9602 9738 9743
+ 9480 9491
+ 9477 9745
+ 9502 9518
+ 9499 9747
= 9748 9703
= 9747 1
+ 9480 9490
+ 9460 9751
+ 9502 9517
+ 9507 9753
= 9754 9536
= 9753 1
+ 9480 9489
+ 9463 9757
+ 9502 9516
+ 9509 9759
= 9760 9543
= 9759 1
+ 9480 9469
+ 9467 9763
+ 9502 9515
+ 9512 9765
= 9766 9550
+ 9502 1
+ 1 9502
= 9768 9769
spec 15 9480 2689
spec 9770 9469 9771
refl 9764
law 9773
subst 9767 9763 9674 9772 9774
+ 9502 9550
+ 9512 9768
= 9776 9777
* 471 912
* 112 9779
* 17 9780
+ 9781 8
+ 9781 1
+ 5 9783
= 9782 9784
all 9785
spec 34 9480 2689
spec 9786 9467 9787
spec 9778 9469 9788
subst 9762 9764 9675 9775 9789
refl 9758
law 9791
subst 9761 9757 9675 9790 9792
+ 9502 9543
+ 9509 9768
= 9794 9795
spec 9786 9463 9787
spec 9796 9489 9797
subst 9756 9758 9676 9793 9798
refl 9752
law 9800
subst 9755 9751 9676 9799 9801
+ 9502 9536
+ 9507 9768
= 9803 9804
spec 9786 9460 9787
spec 9805 9490 9806
subst 9750 9752 9677 9802 9807
refl 9746
law 9809
subst 9749 9745 9677 9808 9810
+ 9503 1
+ 9499 9768
= 9812 9813
+ 9709 5
+ 9815 1
= 9816 9710
all 9817
spec 23 9477 2689
spec 9818 9480 9819
spec 9814 9491 9820
subst 9673 9746 9678 9811 9821
subst 9673 9678 9602 9744 9822
refl 9669
law 9824
subst 9672 9668 9602 9823 9825
+ 9504 1
+ 9495 9812
= 9827 9828
+ 9632 5
+ 9830 1
= 9831 9633
all 9832
spec 23 9474 2689
spec 9833 9481 9834
spec 9829 9491 9835
subst 9598 9669 9603 9826 9836
subst 9598 9603 9524 9667 9837
refl 9594
law 9839
subst 9597 9593 9524 9838 9840
+ 9505 1
+ 9493 9827
= 9842 9843
+ 9557 5
+ 9845 1
= 9846 9558
all 9847
spec 23 9471 2689
spec 9848 9482 9849
spec 9844 9491 9850
subst 9520 9594 9525 9841 9851
subst 9520 9525 9487 9592 9852
+ 9483 8373
+ 9505 8380
= 9855 9842
= 8380 1
+ 9460 9469
* 8183 9858
+ 9507 9515
* 8069 9860
= 9861 1
+ 9463 9467
+ 9858 9863
+ 9509 9512
+ 9860 9865
= 9866 1
+ 9469 9863
+ 9460 9868
+ 9515 9865
+ 9507 9870
= 9871 9536
= 9870 1
+ 9469 9467
+ 9463 9874
+ 9515 9512
+ 9509 9876
= 9877 9543
+ 1 9515
= 9552 9879
spec 15 9469 2689
spec 9880 9467 9881
refl 9875
law 9883
subst 9878 9874 9489 9882 9884
+ 9515 9543
+ 9509 9552
= 9886 9887
* 254 912
* 112 9889
* 17 9890
+ 9891 8
+ 9891 1
+ 5 9893
= 9892 9894
all 9895
spec 34 9469 2689
spec 9896 9463 9897
spec 9888 9467 9898
subst 9873 9875 9490 9885 9899
refl 9869
law 9901
subst 9872 9868 9490 9900 9902
+ 9860 1
+ 9507 9552
= 9904 9905
* 17 9461
+ 9907 5
+ 9908 1
+ 9907 8
= 9909 9910
all 9911
spec 23 9460 2689
spec 9912 9469 9913
spec 9906 9863 9914
subst 9867 9869 9491 9903 9915
* 51 9858
* 254 9858
+ 9917 9918
* 51 9860
* 471 9860
+ 9920 9921
= 9922 1
+ 9858 9918
+ 9860 9921
= 9925 9904
= 9921 1
* 254 9460
* 254 9469
+ 9928 9929
* 471 9507
* 471 9515
+ 9931 9932
= 9933 1
+ 9463 9929
+ 9509 9932
= 9936 9543
= 9932 1
* 254 9468
* 1 9939
* 471 9514
* 5 9941
= 9942 59
= 9941 1
* 254 8439
* 5 9945
* 471 9513
* 17 9947
= 9948 70
= 9947 1
* 9461 471
* 9478 1
* 127 8453
= 9952 9953
* 254 5
* 9955 1
* 254 59
= 9956 9957
all 9958
spec 86 112 2689
spec 9959 254 9960
spec 9954 471 9961
* 254 112
* 9963 471
* 471 127
* 9965 508
= 9966 8444
spec 8455 112 8456
refl 9964
law 9969
subst 9967 9963 9461 9968 9970
= 1 9966
* 9965 1
* 471 3881
= 9973 9974
* 508 5
* 9976 1
* 508 59
= 9977 9978
all 9979
spec 86 254 2689
spec 9980 112 9981
spec 9975 471 9982
subst 9972 9964 9945 9983 9970
subst 9950 9964 9951 9971 9984
subst 9950 9951 9465 9962 9985
refl 9946
law 9987
subst 9949 9945 9465 9986 9988
* 5 254
* 9990 8439
* 8399 1
* 17 8453
= 9992 9993
* 148 1
* 112 59
= 9995 9996
all 9997
spec 86 5 2689
spec 9998 254 9999
spec 9994 8439 10000
* 9955 8439
* 8432 9513
* 1 9513
= 10003 10004
spec 8455 5 8456
refl 10002
law 10007
subst 10005 9955 9990 10006 10008
= 1 10003
* 8432 1
* 471 70
= 10011 10012
spec 9980 5 9981
spec 10013 8439 10014
subst 10010 10002 9939 10015 10008
subst 9944 10002 9991 10009 10016
subst 9944 9991 9946 10001 10017
subst 9944 9946 9466 9989 10018
refl 9940
law 10020
subst 9943 9939 9466 10019 10021
* 1 254
* 10023 9468
* 5 471
* 10025 1
* 5 8453
= 10026 10027
spec 86 1 2689
spec 85 254 10029
spec 10028 9468 10030
* 254 1
* 10032 9468
* 471 5
* 10034 9514
* 1 9514
= 10035 10036
spec 8455 1 8456
refl 10033
law 10039
subst 10037 10032 10023 10038 10040
= 1 10035
* 10034 1
* 471 59
= 10043 10044
spec 9980 1 9981
spec 10045 9468 10046
subst 10042 10033 9929 10047 10040
subst 9938 10033 10024 10041 10048
subst 9938 10024 9940 10031 10049
subst 9938 9940 9467 10022 10050
refl 9935
law 10052
subst 9937 9929 9467 10051 10053
+ 1 9932
= 9933 10055
= 9931 1
* 254 9459
* 1 10058
* 471 9506
* 5 10060
= 10061 59
= 10060 1
* 5 9963
* 17 9965
= 10065 70
refl 10064
law 10067
subst 10066 9963 9461 9968 10068
* 9990 112
spec 9994 112 10000
* 9955 112
* 8432 127
* 1 127
= 10073 10074
refl 10072
law 10076
subst 10075 9955 9990 10006 10077
= 1 10073
spec 10013 112 10014
subst 10079 10072 10058 10080 10077
subst 10063 10072 10070 10078 10081
subst 10063 10070 10064 10071 10082
subst 10063 10064 9462 10069 10083
refl 10059
law 10085
subst 10062 10058 9462 10084 10086
* 10023 9459
spec 10028 9459 10030
* 10032 9459
* 10034 9506
* 1 9506
= 10091 10092
refl 10090
law 10094
subst 10093 10032 10023 10038 10095
= 1 10091
spec 10045 9459 10046
subst 10097 10090 9928 10098 10095
subst 10057 10090 10088 10096 10099
subst 10057 10088 10059 10089 10100
subst 10057 10059 9463 10087 10101
refl 9930
law 10103
subst 10056 9928 9463 10102 10104
subst 9934 9935 9863 10054 10105
* 471 9536
+ 9931 8453
= 10107 10108
* 508 8
+ 9976 8443
= 10110 10111
all 10112
spec 74 254 2689
spec 10113 9460 10114
spec 10109 9469 10115
subst 9927 9930 9863 10106 10116
refl 9924
law 10118
subst 9926 9918 9863 10117 10119
+ 1 9921
= 9922 10121
= 9920 1
* 51 9460
* 51 9469
+ 10124 10125
* 51 9507
* 51 9515
+ 10127 10128
= 10129 1
+ 9460 10125
+ 9507 10128
= 10132 9536
spec 56 9469 2689
refl 10131
law 10135
subst 10133 10125 9469 10134 10136
+ 1 10128
= 10129 10138
spec 56 9460 2689
refl 10126
law 10141
subst 10139 10124 9460 10140 10142
subst 10130 10131 9858 10137 10143
* 51 9536
+ 10127 55
= 10145 10146
* 51 8
+ 372 55
= 10148 10149
all 10150
spec 74 51 2689
spec 10151 9460 10152
spec 10147 9469 10153
subst 10123 10126 9858 10144 10154
refl 9919
law 10156
subst 10122 9917 9858 10155 10157
subst 9923 9924 9864 10120 10158
spec 8594 9858 8595
subst 9862 9919 9864 10159 10160
subst 9862 9864 9491 9916 10161
* 8183 8372
* 8069 8379
= 10164 8592
= 8379 1
* 1 10025
+ 64 10167
* 10168 112
* 5 17
* 17 508
* 5 10171
+ 10170 10172
* 10173 127
= 10174 1
* 64 112
* 10167 112
+ 10176 10177
* 10170 127
* 10172 127
+ 10179 10180
= 10181 1
+ 9460 10177
+ 9507 10180
= 10184 9536
= 10180 1
* 10025 112
* 1 10187
* 10171 127
* 5 10189
= 10190 59
= 10189 1
* 5 8434
* 508 127
* 17 10194
= 10195 70
spec 8445 112 8446
refl 10193
law 10198
subst 10196 8434 8439 10197 10199
* 10171 1
* 17 8443
= 10201 10202
spec 9998 471 9999
spec 10203 112 10204
subst 10192 10193 9468 10200 10205
refl 10188
law 10207
subst 10191 10187 9468 10206 10208
* 10172 1
* 5 10201
= 10210 10211
spec 85 10025 10029
spec 10212 112 10213
subst 10186 10188 9469 10209 10214
refl 10183
law 10216
subst 10185 10177 9469 10215 10217
+ 1 10180
= 10181 10219
* 10170 1
* 5 70
= 10221 10222
spec 85 5 10029
spec 10223 112 10224
refl 10178
law 10226
subst 10220 10176 9460 10225 10227
subst 10182 10183 9858 10218 10228
* 10173 1
+ 10221 10210
= 10230 10231
* 17 112
+ 10233 5
* 10234 1
* 10233 1
+ 10236 59
= 10235 10237
all 10238
spec 80 64 2689
spec 10239 10167 10240
spec 10232 112 10241
subst 10175 10178 9858 10229 10242
= 8379 10074
= 8378 1
+ 5 10025
* 10246 1
+ 17 10171
* 10248 5
= 10249 1
+ 59 10026
* 10171 5
+ 69 10252
= 10253 1
+ 64 10026
+ 10170 10252
+ 10170 1
= 10256 10257
= 10252 1
* 5 8454
* 5 508
* 17 10261
= 10262 1
* 64 471
spec 10223 471 10224
* 69 508
= 10266 8444
* 1 17
= 70 10268
spec 66 5 2689
spec 10269 1 10270
refl 2286
law 10272
subst 10267 59 64 10271 10273
= 1 10266
spec 9998 1 9999
spec 84 471 10276
subst 10275 2286 10260 10277 10273
subst 10263 2286 10264 10274 10278
subst 10263 10264 10167 10265 10279
* 17 9976
= 10281 70
spec 8445 1 8446
refl 10027
law 10284
subst 10282 8453 8454 10283 10285
spec 10203 1 10204
subst 10259 10027 10260 10286 10287
subst 10259 10260 10167 10280 10288
refl 10255
law 10290
subst 10258 10026 10167 10289 10291
+ 1 10252
= 10253 10293
refl 10251
law 10295
subst 10294 59 64 10271 10296
subst 10254 10255 10168 10292 10297
* 10248 1
+ 70 10201
= 10299 10300
* 135 1
+ 615 59
= 10302 10303
all 10304
spec 80 5 2689
spec 10305 10025 10306
spec 10301 1 10307
subst 10250 10251 10168 10298 10308
= 8378 64
= 7225 1
* 8069 5
* 8139 17
= 10313 1
+ 372 10034
* 508 17
+ 8411 10316
= 10317 1
+ 5 10034
+ 17 10316
= 10320 25
spec 8445 5 8446
refl 10319
law 10323
subst 10321 10034 10025 10322 10324
+ 1 10316
= 10317 10326
spec 56 5 2689
refl 10315
law 10329
subst 10327 372 5 10328 10330
subst 10318 10319 10246 10325 10331
spec 8628 5 8629
subst 10314 10315 10246 10332 10333
= 7225 10268
refl 1130
law 10336
subst 10335 472 8069 8174 10337
subst 10311 10312 10246 10334 10338
refl 8371
law 10340
subst 10310 1130 10246 10339 10341
subst 10245 10247 10168 10309 10342
subst 10244 8371 10168 10343 9454
subst 10166 10169 9858 10243 10344
refl 10163
law 10346
subst 10165 8372 9858 10345 10347
* 1 8379
= 8380 10349
refl 8373
law 10351
subst 10350 255 8183 8231 10352
subst 9857 10163 9859 10348 10353
subst 9857 9859 9491 10162 10354
refl 9854
law 10356
subst 9856 8373 9491 10355 10357
+ 1 8380
= 8381 10359
= 8377 1
+ 9471 9474
* 8069 10362
+ 9493 9495
* 8139 10364
= 10365 1
+ 10362 9481
+ 10364 1
+ 9493 9628
= 10368 10369
spec 9848 9474 9849
spec 10370 9481 10371
* 51 10362
* 471 10362
+ 10373 10374
* 51 10364
* 508 10364
+ 10376 10377
= 10378 1
+ 10362 10374
+ 10364 10377
= 10381 10368
= 10377 1
+ 9480 9477
spec 9770 9477 9771
* 471 9471
* 471 9474
+ 10386 10387
* 508 9493
* 508 9495
+ 10389 10390
= 10391 1
+ 9480 10387
+ 9502 10390
= 10394 9768
= 10390 1
* 471 9473
* 1 10397
* 508 9494
* 5 10399
= 10400 59
= 10399 1
* 471 9472
* 5 10403
* 508 9464
* 17 10405
= 10406 70
= 10405 1
* 471 254
* 127 10409
* 508 471
* 254 10411
= 10412 10032
spec 8445 254 8446
refl 10410
law 10415
subst 10413 10409 9464 10414 10416
* 9478 254
* 9500 1
* 254 8443
= 10419 10420
all 10045
spec 86 127 2689
spec 10422 471 10423
spec 10421 254 10424
* 9965 254
* 508 254
* 10427 471
= 10428 8454
spec 8445 127 8446
refl 10426
law 10431
subst 10429 9965 9478 10430 10432
= 1 10428
* 10427 1
* 508 10032
= 10435 10436
* 912 5
* 10438 1
* 912 59
= 10439 10440
all 10441
spec 86 471 2689
spec 10442 127 10443
spec 10437 254 10444
subst 10434 10426 10403 10445 10432
subst 10408 10426 10418 10433 10446
subst 10408 10418 10410 10425 10447
subst 10408 10410 9475 10417 10448
refl 10404
law 10450
subst 10407 10403 9475 10449 10451
* 10025 9472
spec 10203 9472 10204
* 10034 9472
* 10316 9464
* 1 9464
= 10456 10457
refl 10455
law 10459
subst 10458 10034 10025 10322 10460
= 1 10456
* 10316 1
* 508 70
= 10463 10464
spec 10442 5 10443
spec 10465 9472 10466
subst 10462 10455 10397 10467 10460
subst 10402 10455 10453 10461 10468
subst 10402 10453 10404 10454 10469
subst 10402 10404 9476 10452 10470
refl 10398
law 10472
subst 10401 10397 9476 10471 10473
* 8454 9473
* 10261 1
* 5 8443
= 10476 10477
spec 85 471 10029
spec 10478 9473 10479
* 8453 9473
* 9976 9494
* 1 9494
= 10482 10483
refl 10481
law 10485
subst 10484 8453 8454 10283 10486
= 1 10482
spec 10442 1 10443
spec 9979 9473 10489
subst 10488 10481 10387 10490 10486
subst 10396 10481 10475 10487 10491
subst 10396 10475 10398 10480 10492
subst 10396 10398 9477 10474 10493
refl 10393
law 10495
subst 10395 10387 9477 10494 10496
+ 1 10390
= 10391 10498
= 10389 1
* 471 9470
* 1 10501
* 508 8398
* 5 10503
= 10504 59
= 10503 1
* 5 9965
* 17 10427
= 10508 70
refl 10507
law 10510
subst 10509 9965 9478 10430 10511
* 10025 127
spec 10203 127 10204
* 10034 127
* 10316 254
= 10516 10023
refl 10515
law 10518
subst 10517 10034 10025 10322 10519
= 1 10516
spec 10465 127 10466
subst 10521 10515 10501 10522 10519
subst 10506 10515 10513 10520 10523
subst 10506 10513 10507 10514 10524
subst 10506 10507 9479 10512 10525
refl 10502
law 10527
subst 10505 10501 9479 10526 10528
* 8454 9470
spec 10478 9470 10479
* 8453 9470
* 9976 8398
* 1 8398
= 10533 10534
refl 10532
law 10536
subst 10535 8453 8454 10283 10537
= 1 10533
spec 9979 9470 10489
subst 10539 10532 10386 10540 10537
subst 10500 10532 10530 10538 10541
subst 10500 10530 10502 10531 10542
subst 10500 10502 9480 10529 10543
refl 10388
law 10545
subst 10499 10386 9480 10544 10546
subst 10392 10393 10384 10497 10547
* 508 9554
+ 10389 8443
= 10549 10550
* 912 8
* 912 1
+ 10438 10553
= 10552 10554
all 10555
spec 74 471 2689
spec 10556 9471 10557
spec 10551 9474 10558
subst 10383 10388 10384 10548 10559
subst 10383 10384 9481 10385 10560
refl 10380
law 10562
subst 10382 10374 9481 10561 10563
+ 1 10377
= 10378 10565
= 10376 1
* 51 9471
* 51 9474
+ 10568 10569
* 51 9493
* 51 9495
+ 10571 10572
= 10573 1
+ 9471 10569
+ 9493 10572
= 10576 9554
spec 56 9474 2689
refl 10575
law 10579
subst 10577 10569 9474 10578 10580
+ 1 10572
= 10573 10582
spec 56 9471 2689
refl 10570
law 10585
subst 10583 10568 9471 10584 10586
subst 10574 10575 10362 10581 10587
* 51 9554
+ 10571 55
= 10589 10590
spec 10151 9471 10152
spec 10591 9474 10592
subst 10567 10570 10362 10588 10593
refl 10375
law 10595
subst 10566 10373 10362 10594 10596
subst 10379 10380 10367 10564 10597
spec 8628 10362 8629
subst 10366 10375 10367 10598 10599
subst 10366 10367 9483 10372 10600
* 8069 8369
* 8139 8376
= 10603 8626
= 8376 1
* 1 9990
+ 64 10606
* 10607 127
* 5 8399
+ 10170 10609
* 10610 254
= 10611 1
* 64 127
* 10606 127
+ 10613 10614
* 10170 254
* 10609 254
+ 10616 10617
= 10618 1
+ 9471 10614
+ 9493 10617
= 10621 9554
= 10617 1
* 9990 127
* 1 10624
* 8399 254
* 5 10626
= 10627 59
= 10626 1
* 254 127
* 5 10630
* 17 10409
= 10632 70
spec 8455 127 8456
refl 10631
law 10635
subst 10633 10630 9472 10634 10636
spec 9994 127 10000
subst 10629 10631 9473 10637 10638
refl 10625
law 10640
subst 10628 10624 9473 10639 10641
* 10609 1
* 5 9992
= 10643 10644
spec 85 9990 10029
spec 10645 127 10646
subst 10623 10625 9474 10642 10647
refl 10620
law 10649
subst 10622 10614 9474 10648 10650
+ 1 10617
= 10618 10652
spec 10223 127 10224
refl 10615
law 10655
subst 10653 10613 9471 10654 10656
subst 10619 10620 10362 10651 10657
* 10610 1
+ 10221 10643
= 10659 10660
spec 10239 10606 10240
spec 10661 127 10662
subst 10612 10615 10362 10658 10663
= 8376 10023
= 8375 1
+ 1 10023
* 5 10667
* 17 10246
= 10669 1
* 5 10023
+ 59 10671
* 17 10025
+ 69 10673
= 10674 1
+ 64 10671
+ 10170 10673
= 10677 10257
= 10673 1
* 64 254
spec 10223 254 10224
* 69 471
= 10682 8454
refl 1383
law 10684
subst 10683 59 64 10271 10685
= 1 10682
spec 84 254 10276
subst 10687 1383 10671 10688 10685
subst 10679 1383 10680 10686 10689
subst 10679 10680 10606 10681 10690
refl 10676
law 10692
subst 10678 10671 10606 10691 10693
+ 1 10673
= 10674 10695
refl 10672
law 10697
subst 10696 59 64 10271 10698
subst 10675 10676 10607 10694 10699
* 112 8
+ 148 615
= 10701 10702
all 10703
spec 74 5 2689
spec 10704 1 10705
spec 72 10023 10706
subst 10670 10672 10607 10700 10707
= 8375 70
= 1130 1
* 8183 1
= 10312 1
+ 55 10032
= 10315 1
+ 1 10032
= 10319 8
refl 10715
law 10717
subst 10716 10032 10023 10038 10718
+ 1 10034
= 10315 10720
spec 56 1 2689
refl 10713
law 10723
subst 10721 55 1 10722 10724
subst 10714 10715 10667 10719 10725
spec 8594 1 8595
subst 10712 10713 10667 10726 10727
= 1130 64
refl 7222
law 10730
subst 10729 255 8183 8231 10731
subst 10710 10711 10667 10728 10732
refl 8368
law 10734
subst 10709 7222 10667 10733 10735
subst 10666 10668 10607 10708 10736
subst 10665 8368 10607 10737 9201
subst 10605 10608 10362 10664 10738
refl 10602
law 10740
subst 10604 8369 10362 10739 10741
* 1 8376
= 8377 10743
refl 8370
law 10745
subst 10744 472 8069 8174 10746
subst 10361 10602 10363 10742 10747
subst 10361 10363 9483 10601 10748
refl 8374
law 10750
subst 10360 8370 9483 10749 10751
subst 8382 9854 9492 10358 10752
subst 8382 9492 9487 9853 10753
subst 9488 8374 9487 10754 10751
* 5 9464
* 1 10756
+ 10757 10167
+ 10606 10758
+ 64 10759
+ 112 127
* 10760 10761
* 17 9496
* 5 10763
+ 10764 10172
+ 10609 10765
+ 10170 10766
+ 127 254
* 10767 10768
= 10769 1
+ 9460 9471
+ 10771 9523
+ 9507 9493
+ 10773 9528
= 10774 1
+ 10773 1
= 10776 9588
spec 9912 9471 9913
spec 10777 9523 10778
subst 10775 9533 9487 9586 10779
* 64 10761
* 10759 10761
+ 10781 10782
* 10170 10768
* 10766 10768
+ 10784 10785
= 10786 1
+ 10771 10782
+ 10773 10785
= 10789 10776
= 10785 1
+ 9463 9474
+ 10792 9600
+ 9509 9495
+ 10794 9605
= 10795 1
+ 10794 1
= 10797 9654
* 112 9500
* 17 10799
+ 10800 5
+ 10801 1
+ 10800 8
= 10802 10803
all 10804
spec 23 9463 2689
spec 10805 9474 10806
spec 10798 9600 10807
subst 10796 9617 9523 9652 10808
* 10606 10761
* 10758 10761
+ 10810 10811
* 10609 10768
* 10765 10768
+ 10813 10814
= 10815 1
+ 10792 10811
+ 10794 10814
= 10818 10797
= 10814 1
+ 9467 9477
+ 10821 9674
+ 9512 9499
+ 10823 9679
= 10824 1
+ 10823 1
= 10826 9722
* 254 9706
* 112 10828
* 17 10829
+ 10830 5
+ 10831 1
+ 10830 8
= 10832 10833
all 10834
spec 23 9467 2689
spec 10835 9477 10836
spec 10827 9674 10837
subst 10825 9698 9600 9720 10838
* 10757 10761
* 10167 10761
+ 10840 10841
* 10764 10768
* 10172 10768
+ 10843 10844
= 10845 1
+ 10821 10841
+ 10823 10844
= 10848 10826
= 10844 1
* 10167 127
+ 10177 10851
* 10172 254
+ 10180 10853
= 10854 1
+ 9469 10851
+ 9515 10853
= 10857 9552
= 10853 1
* 1 10513
* 10171 254
* 5 10861
= 10862 59
= 10861 1
subst 10864 10507 9479 10512 10514
refl 10860
law 10866
subst 10863 10513 9479 10865 10867
spec 10212 127 10213
subst 10859 10860 9480 10868 10869
refl 10856
law 10871
subst 10858 10851 9480 10870 10872
+ 1 10853
= 10854 10874
refl 10852
law 10876
subst 10875 10177 9469 10215 10877
subst 10855 10856 9674 10873 10878
* 10172 128
+ 10180 10210
= 10880 10881
* 112 912
* 17 10883
* 10884 8
* 10884 5
* 10884 1
+ 10886 10887
= 10885 10888
all 10889
spec 74 10167 2689
spec 10890 112 10891
spec 10882 127 10892
subst 10850 10852 9674 10879 10893
refl 10847
law 10895
subst 10849 10841 9674 10894 10896
+ 1 10844
= 10845 10898
= 10843 1
* 10757 112
* 10757 127
+ 10901 10902
* 10764 127
* 10764 254
+ 10904 10905
= 10906 1
+ 9467 10902
+ 9512 10905
= 10909 9550
= 10905 1
* 10756 127
* 1 10912
* 10763 254
* 5 10914
= 10915 59
= 10914 1
* 9464 127
* 5 10918
* 9496 254
* 17 10920
= 10921 70
= 10920 1
* 254 9478
* 471 9500
= 10925 1
* 9472 471
* 9464 1
* 254 8453
= 10928 10929
spec 10422 254 10423
spec 10930 471 10931
* 10630 471
* 10409 508
= 10934 8444
refl 10933
law 10936
subst 10935 10630 9472 10634 10937
= 1 10934
* 10409 1
* 471 10032
= 10940 10941
spec 9980 127 9981
spec 10942 471 10943
subst 10939 10933 10924 10944 10937
subst 10926 10933 10927 10938 10945
subst 10926 10927 9475 10932 10946
* 254 9965
* 471 10427
= 10949 8453
refl 10948
law 10951
subst 10950 9965 9478 10430 10952
* 9496 1
* 471 8443
= 10954 10955
spec 9980 471 9981
spec 10956 127 10957
subst 10923 10948 10924 10953 10958
subst 10923 10924 9475 10947 10959
refl 10919
law 10961
subst 10922 10918 9475 10960 10962
* 10763 1
* 17 10954
= 10964 10965
spec 9998 9464 9999
spec 10966 127 10967
subst 10917 10919 9476 10963 10968
refl 10913
law 10970
subst 10916 10912 9476 10969 10971
* 10764 1
* 5 10964
= 10973 10974
spec 85 10756 10029
spec 10975 127 10976
subst 10911 10913 9477 10972 10977
refl 10908
law 10979
subst 10910 10902 9477 10978 10980
+ 1 10905
= 10906 10982
= 10904 1
* 10756 112
* 1 10985
* 10763 127
* 5 10987
= 10988 59
= 10987 1
* 9464 112
* 5 10991
* 9496 127
* 17 10993
= 10994 70
= 10993 1
* 254 8434
* 471 10194
= 10998 8453
refl 10997
law 11000
subst 10999 8434 8439 10197 11001
spec 10956 112 10957
subst 10996 10997 9945 11002 11003
subst 10996 9945 9465 9986 11004
refl 10992
law 11006
subst 10995 10991 9465 11005 11007
spec 10966 112 10967
subst 10990 10992 9466 11008 11009
refl 10986
law 11011
subst 10989 10985 9466 11010 11012
spec 10975 112 10976
subst 10984 10986 9467 11013 11014
refl 10903
law 11016
subst 10983 10901 9467 11015 11017
subst 10907 10908 10821 10981 11018
* 10764 128
+ 10904 10973
= 11020 11021
* 112 9706
* 17 11023
* 11024 8
* 11024 5
* 11024 1
+ 11026 11027
= 11025 11028
all 11029
spec 74 10757 2689
spec 11030 112 11031
spec 11022 127 11032
subst 10900 10903 10821 11019 11033
refl 10842
law 11035
subst 10899 10840 10821 11034 11036
subst 10846 10847 10822 10897 11037
* 10765 1
+ 10973 10210
= 11039 11040
+ 11024 5
* 11042 1
+ 11027 59
= 11043 11044
all 11045
spec 80 10757 2689
spec 11046 10167 11047
spec 11041 10761 11048
subst 10820 10842 10822 11038 11049
subst 10820 10822 9600 10839 11050
refl 10817
law 11052
subst 10819 10811 9600 11051 11053
+ 1 10814
= 10815 11055
= 10813 1
* 10606 112
+ 11058 10614
* 10609 127
+ 11060 10617
= 11061 1
+ 9463 10614
+ 9509 10617
= 11064 9543
refl 11063
law 11066
subst 11065 10614 9474 10648 11067
= 11061 10652
= 11060 1
* 1 10070
* 8399 127
* 5 11072
= 11073 59
= 11072 1
subst 11075 10064 9462 10069 10071
refl 11071
law 11077
subst 11074 10070 9462 11076 11078
spec 10645 112 10646
subst 11070 11071 9463 11079 11080
refl 11059
law 11082
subst 11069 11058 9463 11081 11083
subst 11062 11063 10792 11068 11084
* 10609 128
+ 11060 10643
= 11086 11087
* 17 8519
* 11089 8
* 11089 5
* 11089 1
+ 11091 11092
= 11090 11093
all 11094
spec 74 10606 2689
spec 11095 112 11096
spec 11088 127 11097
subst 11057 11059 10792 11085 11098
refl 10812
law 11100
subst 11056 10810 10792 11099 11101
subst 10816 10817 10793 11054 11102
* 10766 1
+ 10643 11039
= 11104 11105
+ 11089 5
* 11107 1
+ 11092 59
= 11108 11109
all 11110
spec 80 10606 2689
spec 11111 10758 11112
spec 11106 10761 11113
subst 10791 10812 10793 11103 11114
subst 10791 10793 9523 10809 11115
refl 10788
law 11117
subst 10790 10782 9523 11116 11118
+ 1 10785
= 10786 11120
= 10784 1
+ 10176 10613
+ 10179 10616
= 11124 1
+ 9460 10613
+ 9507 10616
= 11127 9536
refl 11126
law 11129
subst 11128 10613 9471 10654 11130
+ 1 10616
= 11124 11132
refl 11123
law 11134
subst 11133 10176 9460 10225 11135
subst 11125 11126 10771 11131 11136
* 10170 128
+ 10179 10221
= 11138 11139
* 10233 8
* 10233 5
+ 11142 10236
= 11141 11143
all 11144
spec 74 64 2689
spec 11145 112 11146
spec 11140 127 11147
subst 11122 11123 10771 11137 11148
refl 10783
law 11150
subst 11121 10781 10771 11149 11151
subst 10787 10788 10772 11119 11152
* 10767 1
+ 10221 11104
= 11154 11155
spec 10239 10759 10240
spec 11156 10761 11157
subst 10770 10783 10772 11153 11158
subst 10770 10772 9487 10780 11159
* 10760 1769
* 10767 1992
= 11162 11154
+ 1 254
= 2476 11164
spec 15 127 2689
spec 11165 112 11166
refl 11161
law 11168
subst 11163 1769 10761 11167 11169
* 1 1992
= 8366 11171
= 8365 1
* 10246 10667
* 10248 10246
= 11175 1
+ 10607 10758
+ 10610 1
+ 10609 1
+ 10170 11179
= 11178 11180
+ 10234 1
+ 10233 8
= 11182 11183
all 11184
spec 23 64 2689
spec 11185 10606 11186
spec 11181 10758 11187
* 10025 10667
+ 10668 11189
* 10171 10246
+ 10669 11191
= 11192 1
+ 10607 11189
+ 10610 11191
= 11195 11178
= 11191 1
+ 10167 10757
+ 10172 1
+ 1 10172
= 11199 11200
spec 15 10167 2689
spec 11201 10757 11202
* 10025 10023
+ 10026 11204
* 10171 10025
+ 10252 11206
= 11207 1
+ 10167 11204
+ 10172 11206
= 11210 11199
= 11206 1
* 5 10457
* 5 9496
* 17 11214
= 11215 1
* 64 9464
spec 10223 9464 10224
* 59 9464
* 69 9496
* 1 9496
= 11220 11221
refl 11219
law 11223
subst 11222 59 64 10271 11224
= 1 11220
spec 84 9464 10276
subst 11226 11219 11213 11227 11224
subst 11216 11219 11217 11225 11228
subst 11216 11217 10757 11218 11229
* 471 10023
* 5 11231
* 508 10025
* 17 11233
= 11234 70
= 11233 1
* 1 10409
* 5 10411
= 11238 59
refl 11237
law 11240
subst 11239 10409 9464 10414 11241
* 8454 254
spec 10478 254 10479
* 8453 254
* 9976 471
= 11246 8454
refl 11245
law 11248
subst 11247 8453 8454 10283 11249
= 1 11246
spec 9979 254 10489
subst 11251 11245 11231 11252 11249
subst 11236 11245 11243 11250 11253
subst 11236 11243 11237 11244 11254
subst 11236 11237 10457 11242 11255
refl 11232
law 11257
subst 11235 11231 10457 11256 11258
spec 10203 10023 10204
subst 11212 11232 11213 11259 11260
subst 11212 11213 10757 11230 11261
refl 11209
law 11263
subst 11211 11204 10757 11262 11264
+ 1 11206
= 11207 11266
refl 11205
law 11268
subst 11267 10026 10167 10289 11269
subst 11208 11209 11198 11265 11270
* 10171 8
+ 10252 10201
= 11272 11273
* 10883 8
* 10883 5
* 10883 1
+ 11276 11277
= 11275 11278
all 11279
spec 74 10025 2689
spec 11280 1 11281
spec 11274 10023 11282
subst 11197 11205 11198 11271 11283
subst 11197 11198 10758 11203 11284
refl 11194
law 11286
subst 11196 11189 10758 11285 11287
+ 1 11191
= 11192 11289
refl 11190
law 11291
subst 11290 10668 10607 10708 11292
subst 11193 11194 11177 11288 11293
spec 10301 10667 10307
subst 11176 11190 11177 11294 11295
subst 11176 11177 10760 11188 11296
* 10246 7222
* 10248 1130
= 11299 10299
refl 11298
law 11301
subst 11300 7222 10667 10733 11302
* 1 1130
= 8365 11304
refl 7223
law 11306
subst 11305 1130 10246 10339 11307
subst 11173 11298 11174 11303 11308
subst 11173 11174 10760 11297 11309
refl 7224
law 11311
subst 11172 7223 10760 11310 11312
subst 8367 11161 10762 11170 11313
subst 8367 10762 9487 11160 11314
subst 8367 9487 8374 10755 11315
subst 8367 8374 7225 9458 11316
mp 7226 8364 11317
mp 7221 2689 11318
intro 11319
gen 11320
mp 7132 7133 11321
intro 11322
dne 11323
mp 7190 2689 11324
intro 11325
gen 11326
mp 7132 7133 11327
intro 11328
dne 11329
mp 7158 2689 11330
intro 11331
gen 11332
mp 7132 7133 11333
intro 11334
dne 11335
intro 11336
intro 11337
intro 11338
gen 11339
gen 11340
gen 11341
gen 11342
gen 11343
mp 2030 7106 11344
intro 11345
intro 4755
mp 1768 2689 11347
spec 181 5 2689
= 414 5
imp 11350 89
all 11351
imp 11352 89
imp 108 11353
imp 1277 11354
imp 108 5766
imp 4839 11356
all 11357
spec 125 6 2689
spec 11358 1 11359
spec 11355 5 11360
mp 186 11361 2689
mp 204 11362 2689
mp 6818 11349 11363
intro 11364
dne 11365
intro 11366
mp 1845 11348 11367
intro 11368
intro 11369
gen 11370
gen 11371
mp 1851 11346 11372
intro 11373
* 51 51
spec 56 51 2689
imp 390 1625
= 2 17
imp 11378 89
all 11379
imp 11380 89
= 1627 254
imp 1794 1695
imp 11383 89
imp 11384 89
imp 11382 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11381 11399
imp 11400 89
imp 11377 11401
imp 11402 89
= 1056 0
imp 11404 89
all 11405
imp 11406 89
imp 11407 191
= 2 254
imp 11409 89
all 11410
imp 11411 89
= 1627 912
imp 1551 1730
imp 11414 89
imp 11415 89
imp 11413 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11412 11430
imp 11431 89
imp 11408 11432
imp 11433 89
imp 11434 2599
imp 11435 89
imp 11436 89
imp 1686 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
= 5 55
imp 2723 11446
imp 598 11447
imp 11445 11448
= 3794 0
imp 11450 89
all 11451
imp 11452 89
imp 11453 191
= 2 471
imp 11455 89
all 11456
imp 11457 89
= 1627 945
imp 4996 1730
imp 11460 89
imp 11461 89
imp 11459 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11458 11476
imp 11477 89
imp 11454 11478
imp 11479 89
imp 11480 1470
imp 11481 89
imp 11482 89
imp 1686 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 1751 1600
imp 1686 11492
imp 11491 11493
all 11494
= 1033 0
imp 11496 89
all 11497
imp 11498 89
imp 11499 191
= 2 508
imp 11501 89
all 11502
imp 11503 89
= 1627 1046
imp 1085 1730
imp 11506 89
imp 11507 89
imp 11505 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11504 11522
imp 11523 89
imp 11500 11524
imp 11525 89
imp 11526 1470
imp 11527 89
imp 11528 89
imp 1686 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11434 1600
imp 1686 11538
imp 11537 11539
all 11540
all 11541
imp 7037 191
imp 5490 1447
imp 11544 89
imp 11545 89
imp 7043 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 7042 11560
imp 11561 89
imp 11543 11562
imp 11563 89
imp 11564 1470
imp 11565 89
imp 11566 89
imp 1259 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 5198 191
imp 4996 1578
imp 11577 89
imp 11578 89
imp 5204 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 5203 11593
imp 11594 89
imp 11576 11595
imp 11596 89
imp 11597 1600
imp 1505 11598
imp 11575 11599
all 11600
all 11601
all 11602
spec 1607 5 2689
spec 11603 0 11604
spec 11542 1 11605
spec 11495 51 11606
spec 11449 51 11607
mp 1763 11608 2689
mp 598 11609 2689
spec 1716 5 2689
mp 11403 11610 11611
subst 104 11375 51 11376 11612
intro 11613
gen 11614
gen 11615
mp 1766 11374 11616
intro 11617
* 55 51
= 11619 1
+ 0 5
= 11621 5
+ 0 17
= 11623 17
= 11619 5
imp 2696 1625
imp 1224 1695
imp 11627 89
imp 11628 89
imp 2702 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 2701 11643
imp 11644 89
imp 11626 11645
imp 11646 89
imp 11625 11647
imp 542 11648
imp 598 11649
imp 577 11650
imp 11624 11651
= 1627 112
imp 1721 1625
imp 1358 1695
imp 11655 89
imp 11656 89
imp 1727 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 1726 11671
imp 11672 89
imp 11654 11673
imp 11674 89
imp 1688 11675
imp 1156 11676
imp 1686 11677
imp 6884 11678
imp 11653 11679
all 11680
+ 0 127
= 11682 127
= 414 1637
imp 11684 89
all 11685
imp 11686 89
+ 1642 112
= 17 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 11687 11693
imp 11694 89
imp 11695 89
imp 1635 11696
imp 11697 89
imp 11698 89
imp 386 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11407 1625
imp 1551 1695
imp 11709 89
imp 11710 89
imp 11413 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11412 11725
imp 11726 89
imp 11708 11727
imp 11728 89
imp 1688 11729
imp 11707 11730
imp 1686 11731
imp 1662 11732
imp 11683 11733
all 11734
all 11735
imp 11453 1625
imp 4996 1695
imp 11738 89
imp 11739 89
imp 11459 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11458 11754
imp 11755 89
imp 11737 11756
imp 11757 89
imp 1688 11758
imp 1156 11759
imp 1686 11760
imp 1794 11761
imp 11382 11762
all 11763
all 11764
all 11765
imp 11499 1038
imp 1686 1162
imp 11768 89
imp 11769 89
imp 1085 11770
imp 11771 89
imp 11772 89
imp 11505 11773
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
imp 11504 11787
imp 11788 89
imp 11767 11789
imp 11790 89
imp 1261 11791
imp 1156 11792
imp 1686 11793
imp 1224 11794
imp 2702 11795
all 11796
all 11797
all 11798
all 11799
spec 7074 0 7075
spec 11800 51 11801
spec 11766 5 11802
spec 11736 1 11803
spec 11681 51 11804
spec 11652 1 11805
spec 3 5 2689
mp 11622 11806 11807
mp 994 11808 2689
mp 598 11809 2689
mp 994 11810 2689
* 372 51
= 11812 1
= 11812 52
refl 11619
law 11815
subst 11814 55 1 10722 11816
subst 11813 52 1 7091 11817
mp 11620 11811 11818
mp 11403 2689 11819
intro 11820
gen 11821
mp 1026 6814 11822
intro 11823
dne 11824
gen 11825
mp 1717 11618 11826
intro 11827
spec 181 471 2689
= 5456 5
imp 11830 89
all 11831
imp 11832 89
imp 2388 11833
imp 6095 11834
= 6222 17
imp 11836 89
all 11837
imp 11838 89
= 6222 5
imp 11840 89
all 11841
imp 11842 89
imp 108 11843
imp 11839 11844
all 11845
spec 125 472 2689
spec 11846 254 11847
spec 11835 471 11848
mp 1037 11849 2689
spec 1042 112 2689
mp 1188 11851 2689
intro 11852
mp 1044 11850 11853
mp 6994 11829 11854
intro 11855
dne 11856
intro 11857
mp 1039 2689 11858
+ 912 471
= 11860 945
imp 3842 3888
imp 11862 89
imp 11863 89
imp 2506 11864
imp 11865 89
imp 11866 89
imp 4996 11867
imp 11868 89
imp 11869 89
imp 11861 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
spec 1180 112 2689
+ 508 254
= 11883 912
= 1033 1526
imp 11885 89
all 11886
imp 11887 89
+ 1531 508
= 17 11889
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 11888 11894
imp 11895 89
imp 11896 89
imp 1523 11897
imp 11898 89
imp 11899 89
imp 386 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 8837 89
imp 7130 11909
imp 11910 89
imp 11911 89
imp 1575 11912
imp 11913 89
imp 11914 89
imp 11908 11915
imp 11916 89
imp 11917 89
imp 11884 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
spec 11879 17 2689
= 5263 508
= 3794 1333
imp 11929 89
all 11930
imp 11931 89
+ 1338 471
= 17 11933
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11932 11938
imp 11939 89
imp 11940 89
imp 1330 11941
imp 11942 89
imp 11943 89
imp 386 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 8740 89
imp 11707 11953
imp 11954 89
imp 11955 89
imp 1224 11956
imp 11957 89
imp 11958 89
imp 11952 11959
imp 11960 89
imp 11961 89
imp 11928 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
spec 11924 5 2689
spec 11965 1 2689
mp 1188 2689 2689
mp 1224 2689 2689
mp 1156 2689 2689
mp 1261 11972 2689
intro 11973
mp 1281 4027 11974
intro 11975
mp 1284 11971 11976
intro 11977
mp 1287 11970 11978
intro 11979
mp 1290 11969 11980
intro 11981
mp 11967 11968 11982
intro 11983
mp 11926 11927 11984
intro 11985
mp 11881 11882 11986
intro 11987
intro 11988
mp 1183 11859 11989
intro 11990
intro 11991
intro 11992
intro 11993
intro 11994
intro 11995
gen 11996
gen 11997
gen 11998
gen 11999
gen 12000
gen 12001
gen 12002
mp 1620 11828 12003
intro 12004
imp 1037 2283
imp 1122 2291
imp 12007 89
imp 12008 89
imp 1085 12009
imp 12010 89
imp 12011 89
imp 1047 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 1044 12026
imp 12027 89
imp 12006 12028
imp 12029 89
imp 6095 191
imp 5490 3092
imp 12032 89
imp 12033 89
imp 6101 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 6100 12048
imp 12049 89
imp 12031 12050
imp 12051 89
imp 12052 104
imp 6122 12053
imp 8675 1316
imp 6256 3326
imp 12056 89
imp 12057 89
imp 8682 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 8681 12072
imp 12073 89
imp 12055 12074
imp 12075 89
imp 8675 191
imp 3242 1282
imp 12078 89
imp 12079 89
imp 6256 12080
imp 12081 89
imp 12082 89
imp 8682 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 8681 12097
imp 12098 89
imp 12077 12099
imp 12100 89
imp 12101 104
imp 12076 12102
all 12103
= 7633 112
imp 12105 89
all 12106
imp 12107 89
imp 12108 1316
= 113 1046
imp 12110 89
all 12111
imp 12112 89
= 1322 1057
imp 8780 1391
imp 12115 89
imp 12116 89
imp 12114 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12113 12131
imp 12132 89
imp 12109 12133
imp 12134 89
imp 12108 191
imp 8780 1416
imp 12137 89
imp 12138 89
imp 12114 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12113 12153
imp 12154 89
imp 12136 12155
imp 12156 89
imp 12157 104
imp 12135 12158
all 12159
all 12160
spec 1442 471 2689
spec 12161 254 12162
spec 12104 1 12163
spec 12054 17 12164
mp 1468 12165 2689
mp 12030 12166 2689
subst 3883 1 17 12167 3995
subst 3882 17 1 12168 3998
subst 3792 112 5 3880 12169
subst 3790 59 671 12170 2689
intro 12171
mp 1471 2689 4005
intro 12173
dne 12174
mp 1469 12172 12175
intro 12176
mp 1468 2689 2689
intro 12178
intro 12179
mp 1471 2689 12180
intro 12181
dne 12182
mp 1468 12177 12183
intro 12184
mp 1472 2689 2689
intro 12186
intro 12187
mp 1474 2689 12188
intro 12189
dne 12190
mp 1472 12185 12191
intro 12192
mp 1474 2689 4029
intro 12194
dne 12195
mp 1259 12193 12196
intro 12197
mp 1475 12198 2689
mp 3789 2689 12199
intro 12200
gen 12201
mp 1477 2689 12202
intro 12203
dne 12204
mp 3788 2689 12205
intro 12206
gen 12207
mp 1480 2689 12208
intro 12209
dne 12210
intro 12211
intro 12212
intro 12213
gen 12214
gen 12215
gen 12216
gen 12217
gen 12218
mp 1608 12005 12219
intro 12220
= 127 112
= 254 127
= 69 193
imp 12224 89
all 12225
= 59 0
imp 12227 89
spec 198 59 2689
= 0 59
imp 606 4747
spec 189 0 2689
spec 12231 59 12232
= 442 148
imp 12234 89
all 12235
imp 12236 89
imp 606 12237
imp 792 12238
spec 613 5 2689
spec 12239 1 12240
imp 3869 606
spec 1030 471 2689
spec 12242 5 12243
mp 1382 12244 2689
mp 602 12241 12245
imp 11707 606
spec 1030 112 2689
spec 12247 1 12248
mp 1156 12249 2689
mp 606 12246 12250
mp 610 12233 12251
= 1 69
refl 59
law 12254
subst 12253 59 0 2689 12255
mp 12230 12252 12256
intro 12257
mp 12228 12229 12258
= 471 254
* 471 193
* 254 193
= 12261 12262
* 508 193
= 12264 12261
= 508 471
imp 12265 12266
* 912 193
= 12268 221
= 912 5
imp 12269 12270
all 12271
spec 229 471 2689
spec 12272 254 12273
spec 12267 1 12274
= 8443 8453
* 508 671
= 12277 1
* 254 69
* 671 508
= 12280 1
= 127 1
* 69 254
* 671 471
= 12284 1
* 471 671
= 1 12286
= 12286 1
* 254 10170
* 471 10233
= 12290 1
* 5 8431
* 17 8434
= 12293 70
refl 12292
law 12295
subst 12294 8431 8398 8457 12296
* 9990 17
spec 9994 17 10000
* 9955 17
* 8432 112
= 12301 8509
refl 12300
law 12303
subst 12302 9955 9990 10006 12304
= 1 12301
spec 10013 17 10014
subst 12306 12300 12289 12307 12304
subst 12291 12300 12298 12305 12308
subst 12291 12298 12292 12299 12309
subst 12291 12292 9493 12297 12310
= 12286 8453
= 615 8509
spec 66 17 2689
spec 12313 5 12314
refl 12279
law 12316
subst 12312 69 10170 12315 12317
subst 12288 12289 9493 12311 12318
subst 12287 12279 9493 12319 12317
* 17 615
= 10236 12321
spec 9998 17 9999
spec 12322 254 12323
= 12284 8454
refl 12283
law 12326
subst 12325 69 10170 12315 12327
subst 12285 10616 9493 12324 12328
subst 12285 9493 12279 12320 12329
= 1 12284
= 5935 912
= 2924 945
* 615 471
= 12334 127
imp 7130 12335
imp 8738 12336
imp 8836 12337
imp 12333 12338
imp 8810 12339
= 2919 1046
= 5456 1060
imp 12342 89
all 12343
imp 12344 89
+ 1065 912
= 17 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 12345 12351
imp 12352 89
imp 12353 89
imp 1055 12354
imp 12355 89
imp 12356 89
imp 386 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
= 3886 254
imp 3842 12366
imp 1122 12367
imp 12365 12368
imp 12341 12369
imp 8908 12370
all 12371
+ 1046 508
= 12373 1189
imp 3869 1158
imp 2414 12375
imp 5490 12376
imp 12374 12377
imp 8992 12378
all 12379
all 12380
= 945 0
imp 9005 12382
* 59 1057
= 12384 17
imp 12385 89
imp 1156 12386
imp 12387 89
imp 12388 89
imp 9071 12389
imp 12390 89
imp 12391 89
imp 9047 12392
imp 12393 89
imp 12394 89
imp 9013 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 9011 12409
imp 12410 89
imp 12383 12411
imp 12412 89
imp 1156 8684
imp 3242 12414
imp 6256 12415
imp 8682 12416
imp 12413 12417
all 12418
all 12419
all 12420
= 9104 1057
imp 12422 89
all 12423
imp 12424 89
imp 12425 1038
+ 1057 1
= 12427 1086
imp 12428 89
all 12429
imp 12430 89
+ 3207 112
= 12432 3392
= 253 9022
imp 12434 89
all 12435
imp 12436 89
+ 9027 127
= 17 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12437 12443
imp 12444 89
imp 12445 89
imp 9020 12446
imp 12447 89
imp 12448 89
imp 386 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 1162
imp 12458 89
imp 12459 89
imp 9148 12460
imp 12461 89
imp 12462 89
imp 12433 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12431 12477
imp 12478 89
imp 12426 12479
imp 12480 89
imp 3427 1262
imp 8780 12482
imp 8756 12483
imp 12481 12484
all 12485
all 12486
all 12487
all 12488
+ 3400 1
= 12490 471
imp 12491 89
all 12492
imp 12493 89
imp 12494 1038
= 1040 1048
imp 12496 89
all 12497
imp 12498 89
= 1045 3501
v n23
= 169 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 410
all 12506
all 12507
* 7864 5
s 12509
= 1056 12510
imp 12511 89
all 12512
imp 12513 89
* 1 12510
+ 12515 254
= 17 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12514 12521
imp 12522 89
imp 12523 89
imp 12508 12524
imp 12525 89
imp 12526 89
imp 386 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 1165
imp 12536 89
imp 12537 89
imp 12500 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12499 12552
imp 12553 89
imp 12495 12554
imp 12555 89
= 1187 1086
imp 8878 1263
imp 12557 12558
imp 12556 12559
all 12560
all 12561
all 12562
all 12563
all 12564
spec 1272 912 2689
spec 12565 508 12566
spec 12489 254 12567
spec 12421 127 12568
spec 12381 112 12569
spec 12372 17 12570
spec 12340 5 12571
mp 8712 12572 2689
mp 12332 12573 2689
mp 8738 12574 2689
mp 1358 12575 2689
mp 1818 12576 2689
subst 12331 12283 112 12577 12327
subst 12282 12283 12279 12330 12578
imp 8675 8750
imp 3242 8786
imp 12581 89
imp 12582 89
imp 6256 12583
imp 12584 89
imp 12585 89
imp 8682 12586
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
imp 12597 89
all 12598
imp 12599 89
imp 8681 12600
imp 12601 89
imp 12580 12602
imp 12603 89
imp 8749 8848
imp 3427 8884
imp 12606 89
imp 12607 89
imp 8780 12608
imp 12609 89
imp 12610 89
imp 8756 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 8755 12625
imp 12626 89
imp 12605 12627
imp 12628 89
* 615 508
= 12630 127
imp 7130 12631
imp 8738 12632
imp 8836 12633
imp 12333 12634
imp 12629 12635
imp 8847 8922
imp 3536 8968
imp 12638 89
imp 12639 89
imp 8878 12640
imp 12641 89
imp 12642 89
imp 8854 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 8853 12657
imp 12658 89
imp 12637 12659
imp 12660 89
= 1157 254
imp 3842 12662
imp 1122 12663
imp 12365 12664
imp 12341 12665
imp 12661 12666
all 12667
imp 8921 12382
imp 3646 12389
imp 12670 89
imp 12671 89
imp 8962 12672
imp 12673 89
imp 12674 89
imp 8928 12675
imp 12676 89
imp 12677 89
all 12678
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
imp 8927 12689
imp 12690 89
imp 12669 12691
imp 12692 89
imp 3869 8684
imp 2414 12694
imp 5490 12695
imp 12374 12696
imp 12693 12697
all 12698
all 12699
= 1046 0
imp 9005 12701
* 59 1086
= 12703 17
imp 12704 89
imp 1156 12705
imp 12706 89
imp 12707 89
imp 9071 12708
imp 12709 89
imp 12710 89
imp 9047 12711
imp 12712 89
imp 12713 89
imp 9013 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 9011 12728
imp 12729 89
imp 12702 12730
imp 12731 89
imp 1156 8782
imp 3242 12733
imp 6256 12734
imp 8682 12735
imp 12732 12736
all 12737
all 12738
all 12739
spec 12489 471 12567
spec 12740 127 12741
spec 12700 112 12742
spec 12668 17 12743
spec 12636 5 12744
mp 12604 12745 2689
mp 12332 12746 2689
mp 8738 12747 2689
mp 1358 12748 2689
mp 1818 12749 2689
subst 12281 112 12279 12579 12750
= 1 12280
* 10170 471
spec 12322 471 12323
= 12280 8444
refl 10682
law 12756
subst 12755 69 10170 12315 12757
subst 12281 12753 10609 12754 12758
subst 12752 10682 10609 12759 12757
* 471 10170
* 508 10233
= 12762 1
* 5 8432
* 17 8435
= 12765 70
refl 12764
law 12767
subst 12766 8432 8399 8447 12768
* 10025 17
spec 10203 17 10204
* 10034 17
* 10316 112
= 12773 8509
refl 12772
law 12775
subst 12774 10034 10025 10322 12776
= 1 12773
spec 10465 17 10466
subst 12778 12772 12761 12779 12776
subst 12763 12772 12770 12777 12780
subst 12763 12770 12764 12771 12781
subst 12763 12764 10609 12769 12782
= 12277 8443
* 471 69
refl 12785
law 12786
subst 12784 69 10170 12315 12787
subst 12278 12761 10609 12783 12788
subst 12278 10609 10682 12760 12789
subst 12278 10682 12279 12751 12790
subst 12276 69 193 2689 12791
mp 12263 12275 12792
mp 12260 2689 12793
intro 12794
gen 12795
mp 12226 12259 12796
intro 12797
dne 12798
mp 12223 2689 12799
intro 12800
gen 12801
mp 3008 3009 12802
intro 12803
dne 12804
mp 12222 2689 12805
intro 12806
gen 12807
mp 7132 7133 12808
intro 12809
dne 12810
mp 5758 2689 12811
intro 12812
gen 12813
mp 7132 7133 12814
intro 12815
dne 12816
mp 37 2689 12817
intro 12818
gen 12819
mp 1320 5779 12820
intro 12821
dne 12822
mp 104 2689 12823
intro 12824
spec 6723 1 6724
mp 1315 12826 2689
mp 1437 12827 2689
subst 3883 1 0 12828 3995
subst 3843 0 1 12829 6727
mp 104 2689 12830
intro 12831
mp 5757 12825 12832
intro 12833
dne 12834
intro 12835
intro 12836
gen 12837
gen 12838
gen 12839
gen 12840
mp 1443 12221 12841
intro 12842
mp 1278 2689 2689
intro 12844
intro 12845
mp 1305 2689 12846
intro 12847
dne 12848
mp 1277 12849 2689
intro 12850
intro 12851
gen 12852
gen 12853
gen 12854
mp 1311 12843 12855
intro 12856
mp 1183 2689 2689
intro 12858
intro 12859
mp 1185 2689 12860
intro 12861
dne 12862
mp 1044 12863 11853
= 12283 112
= 12284 127
* 3791 508
= 12867 254
* 10630 912
= 12869 471
* 10409 945
= 12871 1
= 1 508
= 6222 1060
imp 12874 89
all 12875
imp 12876 89
+ 1065 945
= 17 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 12877 12883
imp 12884 89
imp 12885 89
imp 1055 12886
imp 12887 89
imp 12888 89
imp 386 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
= 7633 3217
imp 12898 89
all 12899
imp 12900 89
+ 3222 1046
= 17 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12901 12907
imp 12908 89
imp 12909 89
imp 3214 12910
imp 12911 89
imp 12912 89
imp 386 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
= 414 3217
imp 12922 89
all 12923
imp 12924 89
+ 3222 112
= 17 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
imp 12933 89
imp 3214 12934
imp 12935 89
imp 12936 89
imp 386 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
= 508 1
imp 12945 12946
imp 12921 12947
= 414 3402
imp 12949 89
all 12950
imp 12951 89
+ 3407 112
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12952 12958
imp 12959 89
imp 12960 89
imp 3399 12961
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
imp 12972 104
imp 3427 12973
all 12974
spec 581 1046 2689
spec 12975 471 12976
spec 12948 17 12977
mp 12897 12978 2689
mp 1085 12979 2689
refl 471
law 12981
subst 12873 471 17 12980 12982
* 10023 945
= 12984 112
= 1 471
= 5456 1097
imp 12987 89
all 12988
imp 12989 89
+ 1102 912
= 17 12991
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 12990 12996
imp 12997 89
imp 12998 89
imp 1093 12999
imp 13000 89
imp 13001 89
imp 386 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
= 414 1060
imp 13011 89
all 13012
imp 13013 89
+ 1065 112
= 17 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13014 13020
imp 13021 89
imp 13022 89
imp 1055 13023
imp 13024 89
imp 13025 89
imp 386 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
= 471 1
imp 13034 13035
imp 12897 13036
imp 12945 104
imp 3242 13038
all 13039
spec 581 945 2689
spec 13040 254 13041
spec 13037 5 13042
mp 13010 13043 2689
mp 1122 13044 2689
refl 254
law 13046
subst 12986 254 5 13045 13047
* 70 945
= 13049 112
= 1 254
= 1033 1333
imp 13052 89
all 13053
imp 13054 89
+ 1338 508
= 17 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 13055 13061
imp 13062 89
imp 13063 89
imp 1330 13064
imp 13065 89
imp 13066 89
imp 386 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
= 5456 1526
imp 13076 89
all 13077
imp 13078 89
+ 1531 912
= 17 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13079 13085
imp 13086 89
imp 13087 89
imp 1523 13088
imp 13089 89
imp 13090 89
imp 386 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 8268 3790
imp 13099 13100
= 414 1097
imp 13102 89
all 13103
imp 13104 89
+ 1102 112
= 17 13106
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
imp 13105 13111
imp 13112 89
imp 13113 89
imp 1093 13114
imp 13115 89
imp 13116 89
imp 386 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 104
imp 1122 13126
all 13127
spec 581 508 2689
spec 13128 127 13129
spec 13101 1 13130
mp 13075 13131 2689
imp 810 410
all 13133
all 13134
* 275 5
s 13136
= 253 13137
imp 13138 89
all 13139
imp 13140 89
* 1 13137
+ 13142 127
= 17 13143
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
imp 13141 13148
imp 13149 89
imp 13150 89
imp 13135 13151
imp 13152 89
imp 13153 89
imp 386 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
+ 945 508
= 1045 13163
+ 1 127
+ 1 912
= 13165 13166
= 127 912
imp 13167 13168
= 11164 13
= 254 5
imp 13170 13171
all 13172
spec 46 112 2689
spec 13173 508 13174
spec 13169 945 13175
= 3276 1
+ 1046 912
= 1 13178
refl 13163
law 13180
subst 13179 13163 1046 2689 13181
subst 13177 1046 13163 13182 2689
mp 13164 13176 13183
subst 13162 112 508 13184 2689
mp 3869 13132 13185
refl 127
law 13187
subst 13051 127 1 13186 13188
subst 13050 1 127 13189 2689
subst 12985 5 254 13048 13190
subst 12872 17 471 12983 13191
intro 13192
mp 1158 2689 2689
intro 13194
intro 13195
mp 1160 2689 13196
intro 13197
dne 13198
mp 1158 13193 13199
intro 13200
intro 11972
intro 13202
mp 1160 2689 13203
intro 13204
dne 13205
mp 1156 13201 13206
intro 13207
mp 1161 2689 2689
intro 13209
intro 13210
mp 1163 2689 13211
intro 13212
dne 13213
mp 1161 13208 13214
intro 13215
mp 1122 2689 2689
intro 13217
intro 13218
mp 1163 2689 13219
intro 13220
dne 13221
mp 1122 13216 13222
intro 13223
mp 1164 2689 2689
intro 13225
intro 13226
mp 1166 2689 13227
intro 13228
dne 13229
mp 1164 13224 13230
intro 13231
mp 1085 2689 2689
intro 13233
intro 13234
mp 1166 2689 13235
intro 13236
dne 13237
mp 1085 13232 13238
intro 13239
mp 1167 2689 2689
intro 13241
intro 13242
mp 1169 2689 13243
intro 13244
dne 13245
mp 1167 13240 13246
intro 13247
mp 1047 2689 2689
intro 13249
intro 13250
mp 1169 2689 13251
intro 13252
dne 13253
mp 1047 13248 13254
intro 13255
mp 1170 13256 2689
mp 12870 2689 13257
intro 13258
gen 13259
mp 1172 2689 13260
intro 13261
dne 13262
mp 12868 2689 13263
intro 13264
gen 13265
mp 1175 2689 13266
intro 13267
dne 13268
mp 12866 2689 13269
intro 13270
gen 13271
mp 1178 2689 13272
intro 13273
dne 13274
mp 12865 2689 13275
intro 13276
gen 13277
mp 1181 12864 13278
intro 13279
dne 13280
intro 13281
intro 13282
intro 13283
intro 13284
intro 13285
gen 13286
gen 13287
gen 13288
gen 13289
gen 13290
gen 13291
gen 13292
mp 1273 12857 13293
intro 13294
imp 507 606
all 13296
imp 1030 13297
all 13298
imp 438 606
all 13300
ind 1030
spec 440 1 2689
mp 438 13303 2689
subst 3883 1 51 13304 3995
spec 446 0 2689
subst 606 51 1 13305 13306
intro 13307
gen 13308
mp 13301 13302 13309
= 169 1032
imp 13311 89
all 13312
imp 13313 89
imp 13314 410
all 13315
all 13316
* 1949 5
s 13318
= 414 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 112
= 17 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
imp 13332 89
imp 13317 13333
imp 13334 89
imp 13335 89
imp 386 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
= 5 280
imp 13345 89
imp 1156 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13344 13351
spec 552 5 2689
spec 13352 1 13353
mp 507 13354 2689
subst 3793 5 543 2689 3879
= 442 275
imp 13357 89
all 13358
imp 13359 89
= 442 252
imp 13361 89
all 13362
imp 13363 89
= 442 260
imp 13365 89
all 13366
imp 13367 89
imp 606 13368
imp 13364 13369
spec 613 168 2689
spec 13370 1 13371
spec 446 17 2689
mp 13360 13372 13373
imp 1156 606
spec 13375 1 2689
mp 542 13376 2689
mp 606 13374 13377
subst 606 543 5 13356 13378
intro 13379
mp 544 2689 2689
intro 13381
intro 13382
mp 546 2689 13383
intro 13384
dne 13385
mp 544 13380 13386
intro 13387
mp 542 2689 2689
intro 13389
intro 13390
mp 546 2689 13391
intro 13392
dne 13393
mp 542 13388 13394
intro 13395
mp 547 13396 2689
mp 602 2689 13397
intro 13398
gen 13399
mp 549 13355 13400
intro 13401
dne 13402
intro 13403
gen 13404
intro 13405
gen 13406
mp 13299 13310 13407
mp 1031 13295 13408
intro 13409
imp 507 89
all 13411
imp 13412 89
imp 1027 13413
all 13414
imp 438 89
all 13416
imp 13417 89
ind 1027
spec 13416 51 2689
mp 598 13420 2689
intro 13421
mp 13418 13419 13422
imp 13344 89
all 13424
imp 13425 89
spec 13424 58 2689
* 255 112
s 13428
+ 13429 1
= 13430 13319
imp 13431 89
all 13432
imp 13433 89
+ 13324 13428
= 17 13435
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13434 13440
imp 13441 89
imp 13442 89
imp 13317 13443
imp 13444 89
imp 13445 89
imp 386 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 542 13454
spec 1023 5 2689
spec 13455 1 13456
mp 994 13457 2689
mp 1021 13427 13458
intro 13459
mp 13426 2689 13460
intro 13461
gen 13462
mp 1026 2689 13463
intro 13464
dne 13465
intro 13466
gen 13467
mp 13415 13423 13468
mp 1028 13410 13469
intro 13470
* 255 127
s 13472
+ 13473 1
= 13474 13319
imp 13475 89
all 13476
imp 13477 89
+ 13324 13472
= 17 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13478 13484
imp 13485 89
imp 13486 89
imp 13317 13487
imp 13488 89
imp 13489 89
imp 386 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
= 169 1232
imp 13499 89
all 13500
imp 13501 89
imp 13502 410
all 13503
all 13504
* 472 254
s 13506
+ 13507 1
* 5022 5
s 13509
= 13508 13510
imp 13511 89
all 13512
imp 13513 89
* 1 13510
+ 13515 13506
= 17 13516
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 13514 13521
imp 13522 89
imp 13523 89
imp 13505 13524
imp 13525 89
imp 13526 89
imp 386 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
= 7 695
imp 13536 89
all 13537
imp 13538 89
* 1 695
+ 13540 5
= 471 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13539 13546
imp 13547 89
imp 13548 321
imp 13502 13549
all 13550
all 13551
imp 13552 89
imp 13523 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
* 5382 5
s 13561
= 414 13562
imp 13563 89
all 13564
imp 13565 89
* 1 13562
+ 13567 112
= 17 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13566 13573
imp 13574 89
= 169 1197
imp 13576 89
all 13577
imp 13578 89
imp 825 321
imp 13579 13580
all 13581
all 13582
imp 13583 89
imp 13575 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
* 275 17
= 945 914
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 911 13598
imp 13599 89
imp 13600 321
imp 905 13601
all 13602
all 13603
imp 13604 89
imp 901 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
all 13613
all 13614
spec 937 5 2689
spec 13615 1 13616
spec 935 275 13617
spec 13592 13593 13618
imp 13579 410
all 13620
all 13621
* 1032 471
s 13623
+ 13624 1
= 13625 13562
imp 13626 89
all 13627
imp 13628 89
+ 13567 13623
= 17 13630
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 13629 13635
imp 13636 89
imp 13637 89
imp 13622 13638
imp 13639 89
imp 13640 89
imp 386 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
* 1232 508
s 13650
+ 13651 1
= 13652 5663
imp 13653 89
all 13654
imp 13655 89
+ 5668 13650
= 17 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13656 13662
imp 13663 89
imp 13664 89
imp 5661 13665
imp 13666 89
imp 13667 89
imp 386 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
= 112 379
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 377 13681
imp 13682 89
= 254 314
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 312 13688
imp 13689 89
= 254 402
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 400 13695
imp 13696 89
imp 13690 13697
imp 13579 13698
all 13699
all 13700
= 112 13630
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 13629 13706
imp 13707 89
imp 13708 89
imp 13701 13709
imp 13710 89
imp 13711 89
imp 13683 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
spec 13674 5 2689
spec 13715 1 2689
s 8414
= 371 13720
imp 13721 89
all 13722
imp 13723 89
* 1 13720
+ 13725 51
= 127 13726
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 13724 13731
imp 13732 89
= 442 472
imp 13734 89
all 13735
imp 13736 89
= 442 1032
imp 13738 89
all 13739
imp 13740 89
* 51 127
s 13742
= 7 13743
imp 13744 89
all 13745
imp 13746 89
* 1 13743
+ 13748 5
= 254 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13747 13754
imp 13755 89
s 8411
= 7 13757
imp 13758 89
all 13759
imp 13760 89
* 1 13757
+ 13762 5
= 112 13763
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13761 13768
imp 13769 89
imp 13756 13770
imp 13741 13771
spec 13551 0 2689
spec 13772 51 13773
spec 446 254 2689
mp 13737 13774 13775
mp 13733 13776 2689
mp 386 2689 13777
= 5 508
imp 13779 89
* 394 254
s 13781
= 393 13782
imp 13783 89
all 13784
imp 13785 89
* 1 13782
+ 13787 391
= 471 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 13786 13793
imp 13794 89
= 5644 1232
imp 13796 89
all 13797
imp 13798 89
= 4598 1197
imp 13800 89
all 13801
imp 13802 89
* 4597 471
s 13804
= 7 13805
imp 13806 89
all 13807
imp 13808 89
* 1 13805
+ 13810 5
= 508 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13809 13816
imp 13817 89
* 4597 127
s 13819
= 7 13820
imp 13821 89
all 13822
imp 13823 89
* 1 13820
+ 13825 5
= 254 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13824 13831
imp 13832 89
imp 13818 13833
imp 13803 13834
imp 921 13548
imp 5658 13836
all 13837
spec 13838 6 2689
spec 13835 58 13839
= 4598 6
imp 13841 89
all 13842
imp 13843 89
imp 11353 13844
spec 175 6 2689
spec 13845 508 13846
mp 1126 13847 2689
mp 13799 13840 13848
= 414 945
imp 13850 89
all 13851
imp 13852 89
* 275 471
s 13854
= 7 13855
imp 13856 89
all 13857
imp 13858 89
* 1 13855
+ 13860 5
= 508 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13859 13866
imp 13867 89
+ 13137 1
= 13869 13805
imp 13870 89
all 13871
imp 13872 89
+ 13810 13136
= 508 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 13873 13879
imp 13880 89
imp 13868 13881
imp 13853 13882
* 394 508
s 13884
= 393 13885
imp 13886 89
all 13887
imp 13888 89
* 1 13885
+ 13890 391
= 912 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13889 13896
imp 13897 89
imp 921 13898
imp 1228 13899
all 13900
spec 13901 5 2689
spec 13883 1 13902
mp 1126 13903 2689
all 13838
imp 2072 955
all 13906
all 13907
= 414 1197
imp 13909 89
all 13910
imp 13911 89
imp 362 13868
imp 13912 13913
imp 13908 13914
* 168 945
s 13916
= 7 13917
imp 13918 89
all 13919
imp 13920 89
* 1 13917
+ 13922 5
= 1046 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13921 13928
imp 13929 89
imp 13930 921
imp 1893 13931
all 13932
all 13933
imp 13548 921
imp 5658 13935
imp 13934 13936
all 13937
* 168 1046
s 13939
= 7 13940
imp 13941 89
all 13942
imp 13943 89
* 1 13940
+ 13945 5
= 1189 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13944 13951
imp 13952 89
imp 13953 954
imp 810 13954
all 13955
all 13956
imp 825 954
imp 962 13958
imp 13957 13959
all 13960
all 13961
* 168 1189
s 13963
= 7 13964
imp 13965 89
all 13966
imp 13967 89
* 1 13964
+ 13969 5
= 1094 13970
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
imp 13968 13975
imp 13976 89
= 1046 818
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 816 13982
imp 13983 89
imp 13977 13984
imp 810 13985
all 13986
all 13987
= 912 866
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 864 13993
imp 13994 89
imp 13995 13930
imp 962 13996
imp 13988 13997
all 13998
all 13999
all 14000
* 168 1094
s 14002
= 7 14003
imp 14004 89
all 14005
imp 14006 89
* 1 14003
+ 14008 5
= 1057 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
imp 14016 825
imp 810 14017
all 14018
all 14019
imp 969 13953
imp 962 14021
imp 14020 14022
all 14023
all 14024
all 14025
all 14026
= 1086 947
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 944 14032
imp 14033 89
imp 14034 825
imp 810 14035
all 14036
all 14037
= 1094 818
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 816 14043
imp 14044 89
imp 969 14045
imp 962 14046
imp 14038 14047
all 14048
all 14049
all 14050
all 14051
all 14052
spec 978 254 2689
spec 14053 127 14054
spec 14027 112 14055
spec 14001 17 14056
spec 13962 1032 14057
spec 13938 5 14058
spec 13915 1 14059
mp 13905 14060 2689
mp 13502 14061 2689
mp 321 14062 2689
mp 13548 13904 14063
mp 13795 13849 14064
intro 14065
= 25 912
imp 14067 89
all 14068
imp 14069 89
imp 3843 89
imp 14071 11353
imp 121 14072
spec 210 5 2689
spec 14073 508 14074
= 414 6
imp 14076 89
all 14077
imp 14078 89
imp 14079 121
spec 629 5 2689
spec 14080 508 14081
mp 13502 14082 2689
mp 14070 14075 14083
mp 13780 14084 2689
mp 1126 14066 14085
mp 409 2689 14086
intro 14087
* 6 17
s 14089
+ 14090 1
s 6
* 14092 127
s 14093
= 14091 14094
imp 14095 89
all 14096
imp 14097 89
* 1 14094
+ 14099 14089
= 254 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14098 14105
imp 14106 89
subst 3793 5 508 2689 3879
+ 1199 1
* 2076 127
s 14110
= 14109 14111
imp 14112 89
all 14113
imp 14114 89
* 1 14111
+ 14116 1198
= 254 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14115 14122
imp 14123 89
= 7 7228
imp 14125 89
all 14126
imp 14127 89
* 1 7228
+ 14129 5
= 127 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 14128 14135
imp 14136 89
= 1033 7228
imp 14138 89
all 14139
imp 14140 89
+ 14129 508
= 127 14142
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 14141 14147
imp 14148 89
= 5456 7255
imp 14150 89
all 14151
imp 14152 89
* 1 7255
+ 14154 912
= 254 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14153 14160
imp 14161 89
= 7 7255
imp 14163 89
all 14164
imp 14165 89
+ 14154 5
= 254 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 14166 14172
imp 14173 89
imp 14174 12946
imp 14162 14175
= 169 7282
imp 14177 89
all 14178
imp 14179 89
* 1 7282
+ 14181 17
= 471 14182
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 14180 14187
imp 14188 89
= 7 7282
imp 14190 89
all 14191
imp 14192 89
+ 14181 5
= 471 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14193 14199
imp 14200 89
imp 14201 104
imp 14189 14202
all 14203
= 169 13855
imp 14205 89
all 14206
imp 14207 89
+ 13860 17
= 508 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14208 14214
imp 14215 89
imp 13868 104
imp 14216 14217
all 14218
all 14219
= 912 343
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 341 14225
imp 14226 89
= 912 355
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 354 14232
imp 14233 89
imp 14234 104
imp 14227 14235
all 14236
all 14237
all 14238
spec 368 112 2689
spec 14239 17 14240
spec 14220 508 14241
spec 14204 471 14242
spec 14176 1 14243
* 1232 254
s 14245
= 1033 14246
imp 14247 89
all 14248
imp 14249 89
* 1 14246
+ 14251 508
= 471 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14250 14257
imp 14258 89
= 5456 1232
imp 14260 89
all 14261
imp 14262 89
= 6222 1197
imp 14264 89
all 14265
imp 14266 89
* 1197 471
s 14268
= 7 14269
imp 14270 89
all 14271
imp 14272 89
* 1 14269
+ 14274 5
= 508 14275
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 14273 14280
imp 14281 89
imp 14282 14174
imp 14267 14283
spec 13838 508 2689
spec 14284 471 14285
spec 92 1032 2689
mp 14263 14286 14287
mp 14259 14288 2689
mp 14149 14244 14289
= 169 739
imp 14291 89
all 14292
imp 14293 89
* 1 739
+ 14295 17
= 254 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14294 14301
imp 14302 89
subst 14303 5 508 2689 2689
mp 14137 14290 14304
subst 14124 471 1 14305 2689
subst 14107 508 5 14108 14306
mp 409 2689 14307
intro 14308
mp 13780 14088 14309
intro 14310
dne 14311
intro 14312
intro 14313
gen 14314
gen 14315
mp 13505 2689 14316
mp 13523 14317 2689
intro 14318
mp 13526 13778 14319
intro 14320
mp 13529 13719 14321
intro 14322
mp 13717 13718 14323
intro 14324
intro 14325
mp 13552 2689 2689
intro 14327
intro 14328
mp 13554 2689 14329
intro 14330
dne 14331
mp 13552 14326 14332
intro 14333
mp 13523 2689 2689
intro 14335
intro 14336
mp 13554 2689 14337
intro 14338
dne 14339
mp 13523 14334 14340
intro 14341
mp 13555 14342 2689
mp 13676 2689 14343
intro 14344
gen 14345
mp 13557 2689 14346
intro 14347
dne 14348
mp 13649 2689 14349
intro 14350
gen 14351
mp 13560 13619 14352
intro 14353
dne 14354
intro 14355
mp 901 2689 2689
intro 14357
intro 14358
mp 984 2689 14359
intro 14360
dne 14361
mp 901 14356 14362
intro 14363
mp 982 2689 2689
intro 14365
intro 14366
mp 984 2689 14367
intro 14368
dne 14369
mp 982 14364 14370
intro 14371
mp 985 2689 2689
intro 14373
intro 14374
mp 987 2689 14375
intro 14376
dne 14377
mp 985 14372 14378
intro 14379
mp 386 2689 2689
intro 14381
intro 14382
mp 987 2689 14383
intro 14384
dne 14385
mp 386 14380 14386
intro 14387
mp 988 14388 2689
mp 13535 2689 14389
intro 14390
gen 14391
mp 990 2689 14392
intro 14393
dne 14394
mp 13498 2689 14395
intro 14396
gen 14397
mp 993 2689 14398
intro 14399
dne 14400
intro 14401
gen 14402
gen 14403
mp 1024 13471 14404
intro 14405
* 275 508
s 14407
= 7 14408
imp 14409 89
all 14410
imp 14411 89
* 1 14408
+ 14413 5
= 912 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14412 14419
imp 14420 89
imp 14421 89
all 14422
imp 954 89
all 14424
imp 14425 89
= 1046 314
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 312 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
all 14436
spec 469 471 2689
spec 14437 254 14438
spec 14426 5 14439
= 169 14408
imp 14441 89
all 14442
imp 14443 89
+ 14413 17
= 912 14445
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 14444 14450
imp 14451 89
* 252 912
s 14453
= 7 14454
imp 14455 89
all 14456
imp 14457 89
* 1 14454
+ 14459 5
= 945 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14458 14465
imp 14466 89
= 169 698
imp 14468 89
all 14469
imp 14470 89
* 1 698
+ 14472 17
= 471 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 14471 14478
imp 14479 89
= 7 698
imp 14481 89
all 14482
imp 14483 89
+ 14472 5
= 471 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14484 14490
imp 14491 89
* 252 471
s 14493
= 169 14494
imp 14495 89
all 14496
imp 14497 89
* 1 14494
+ 14499 17
= 508 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14498 14505
imp 14506 89
= 7 14494
imp 14508 89
all 14509
imp 14510 89
+ 14499 5
= 508 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14511 14517
imp 14518 89
imp 14519 104
imp 14507 14520
* 255 508
s 14522
= 169 14523
imp 14524 89
all 14525
imp 14526 89
* 1 14523
+ 14528 17
= 912 14529
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 14527 14534
imp 14535 89
= 7 14523
imp 14537 89
all 14538
imp 14539 89
+ 14528 5
= 912 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14540 14546
imp 14547 89
imp 14548 104
imp 14536 14549
all 14550
* 275 912
s 14552
= 169 14553
imp 14554 89
all 14555
imp 14556 89
* 1 14553
+ 14558 17
= 945 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14557 14564
imp 14565 89
= 7 14553
imp 14567 89
all 14568
imp 14569 89
+ 14558 5
= 945 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
imp 14578 104
imp 14566 14579
all 14580
all 14581
= 1046 343
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 341 14587
imp 14588 89
= 1046 355
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 354 14594
imp 14595 89
imp 14596 104
imp 14589 14597
all 14598
all 14599
all 14600
spec 368 254 2689
spec 14601 127 14602
spec 14582 17 14603
spec 14551 1 14604
spec 14521 5 14605
imp 14467 14519
imp 1887 14607
imp 905 13931
all 14609
spec 14610 17 2689
spec 14608 1 14611
mp 2066 14612 2689
mp 14421 14613 2689
mp 14492 14606 14614
mp 14480 14615 2689
subst 14467 1 5 14616 2689
mp 14452 2689 14617
intro 14618
gen 14619
mp 14423 14440 14620
intro 14621
dne 14622
intro 14623
intro 14624
intro 14625
gen 14626
gen 14627
gen 14628
gen 14629
gen 14630
gen 14631
gen 14632
mp 979 14406 14633
intro 14634
imp 686 645
imp 606 14636
all 14637
+ 2956 1
= 14639 5
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14638 14644
imp 14645 89
imp 14646 89
imp 606 14647
imp 14648 89
imp 14649 89
all 14650
= 2959 5
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 648 14656
imp 14657 89
imp 14658 89
imp 606 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
spec 658 113 2689
spec 14664 5 14665
imp 954 321
imp 512 14667
all 14668
all 14669
imp 14670 89
imp 565 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 921 873
imp 905 14680
all 14681
all 14682
imp 14683 89
all 14684
imp 4447 645
imp 606 14686
all 14687
imp 954 873
imp 512 14689
all 14690
all 14691
imp 14692 89
all 14693
imp 14694 89
imp 2566 14695
imp 14688 14696
imp 606 14697
imp 13930 873
imp 810 14699
all 14700
all 14701
imp 14702 89
all 14703
imp 14704 89
imp 2388 14705
imp 648 14706
imp 606 14707
all 14708
= 1189 818
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 816 14714
imp 14715 89
imp 14716 873
imp 810 14717
all 14718
all 14719
imp 14720 89
all 14721
imp 14722 89
imp 3204 14723
imp 648 14724
imp 606 14725
all 14726
all 14727
spec 886 127 2689
spec 14728 112 14729
spec 14709 17 14730
spec 14698 1 14731
mp 606 14732 2689
mp 14638 14733 2689
= 2476 2956
imp 14735 89
all 14736
imp 14737 89
= 1040 1322
imp 14739 89
all 14740
imp 14741 89
imp 14655 2566
imp 14742 14743
= 2384 17
imp 14745 89
all 14746
imp 14747 89
imp 108 2388
imp 14748 14749
all 14750
spec 125 127 2689
spec 14751 8561 14752
spec 14744 1 14753
= 8561 8561
spec 14736 5 2689
refl 8561
law 14757
mp 14755 14756 14758
intro 14759
mp 14738 14754 14760
mp 14643 14761 2689
mp 2480 14734 14762
imp 13930 321
imp 1126 14764
all 14765
all 14766
imp 14767 89
imp 6872 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
= 253 13429
imp 14777 89
all 14778
imp 14779 89
* 1 13429
+ 14781 127
= 5 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 14780 14787
imp 14788 89
= 127 13541
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 13539 14794
imp 14795 89
= 112 13541
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 13539 14801
imp 14802 89
imp 14796 14803
imp 512 14804
all 14805
all 14806
imp 14807 89
imp 14789 14808
imp 14809 89
imp 14810 89
all 14811
imp 4447 730
imp 606 14813
all 14814
= 8 471
imp 14816 89
all 14817
imp 14818 89
imp 14819 796
imp 606 14820
all 14821
* 472 127
s 14823
= 169 14824
imp 14825 89
all 14826
imp 14827 89
* 1 14824
+ 14829 17
= 5 14830
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
imp 14828 14835
imp 14836 89
= 254 818
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 816 14842
imp 14843 89
imp 14844 832
imp 1126 14845
all 14846
all 14847
imp 14848 89
imp 14837 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 641 14854
imp 14822 14855
imp 792 14856
imp 641 690
imp 606 14858
all 14859
= 5 14473
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14471 14865
imp 14866 89
= 471 914
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 911 14872
imp 14873 89
= 112 914
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
imp 911 14879
imp 14880 89
imp 14874 14881
imp 810 14882
all 14883
all 14884
imp 14885 89
imp 14867 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 686 14891
imp 14860 14892
imp 682 14893
all 14894
spec 848 1 2689
spec 847 5 14896
spec 14895 112 14897
spec 14857 17 14898
mp 602 14899 2689
mp 14815 14900 2689
= 2959 17
imp 14902 89
all 14903
imp 14904 89
= 113 1322
imp 14906 89
all 14907
imp 14908 89
= 128 5935
imp 14910 89
all 14911
imp 14912 89
+ 5935 1
= 14914 5
imp 14915 89
all 14916
imp 14917 89
imp 14918 858
imp 14913 14919
imp 108 2480
imp 4062 14921
all 14922
spec 125 17 2689
spec 14923 2956 14924
spec 14920 5 14925
+ 17 254
= 14927 2956
spec 14907 254 2689
= 113 4427
spec 15 17 2689
spec 14930 254 14931
mp 14928 14929 14932
intro 14933
mp 14909 14926 14934
mp 14905 14935 2689
mp 117 14901 14936
= 3794 1637
imp 14938 89
all 14939
imp 14940 89
+ 1642 471
= 17 14942
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 14941 14947
imp 14948 89
imp 13953 321
imp 1632 14950
all 14951
all 14952
imp 14953 89
imp 14949 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
spec 14960 1 2689
imp 954 14803
imp 512 14964
all 14965
all 14966
imp 14967 89
imp 14789 14968
imp 14969 89
spec 14771 17 2689
mp 14789 2689 2689
= 254 13861
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 13859 14977
imp 14978 89
= 127 13861
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 13859 14984
imp 14985 89
imp 14979 14986
imp 5520 14987
= 254 914
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 911 14993
imp 14994 89
imp 14874 14995
imp 1632 14996
all 14997
spec 14998 5 2689
spec 14988 1 14999
mp 512 15000 2689
* 275 945
s 15002
= 7 15003
imp 15004 89
all 15005
imp 15006 89
* 1 15003
+ 15008 5
= 1046 15009
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 15007 15014
imp 15015 89
imp 15016 14979
imp 5520 15017
imp 13953 14874
imp 1632 15019
all 15020
spec 15021 5 2689
spec 15018 1 15022
mp 512 15023 2689
mp 954 15024 2689
mp 14796 15001 15025
intro 15026
intro 15027
gen 15028
gen 15029
mp 14967 14972 15030
intro 15031
mp 14970 14971 15032
intro 15033
mp 14773 14963 15034
intro 15035
intro 15036
mp 14807 2689 2689
intro 15038
intro 15039
mp 14809 2689 15040
intro 15041
dne 15042
mp 14807 15037 15043
intro 15044
intro 14972
intro 15046
mp 14809 2689 15047
intro 15048
dne 15049
mp 14789 15045 15050
intro 15051
mp 14810 15052 2689
mp 14962 2689 15053
intro 15054
gen 15055
mp 14812 14937 15056
intro 15057
dne 15058
mp 14776 2689 15059
intro 15060
gen 15061
mp 14685 14763 15062
intro 15063
dne 15064
intro 15065
mp 14643 2689 2689
intro 15067
intro 15068
mp 14645 2689 15069
intro 15070
dne 15071
mp 14643 15066 15072
intro 15073
mp 14638 2689 2689
intro 15075
intro 15076
mp 14645 2689 15077
intro 15078
dne 15079
mp 14638 15074 15080
intro 15081
mp 14646 2689 2689
intro 15083
intro 15084
mp 14648 2689 15085
intro 15086
dne 15087
mp 14646 15082 15088
intro 15089
mp 606 2689 2689
intro 15091
intro 15092
mp 14648 2689 15093
intro 15094
dne 15095
mp 606 15090 15096
intro 15097
mp 14649 15098 2689
mp 14679 2689 15099
intro 15100
gen 15101
mp 14651 14666 15102
intro 15103
dne 15104
gen 15105
gen 15106
gen 15107
gen 15108
mp 938 14635 15109
intro 15110
imp 921 14803
imp 4305 15112
all 15113
all 15114
imp 15115 89
all 15116
imp 15117 89
imp 641 15118
all 15119
spec 15119 5 2689
spec 92 5 2689
mp 6823 15121 15122
intro 15123
= 169 252
imp 15125 89
all 15126
imp 15127 89
imp 15128 15112
all 15129
all 15130
imp 15131 89
all 15132
imp 15133 89
imp 737 15134
imp 15119 15135
all 15136
imp 390 874
all 15138
all 15139
imp 15140 89
all 15141
imp 15142 89
imp 11381 15143
ind 15119
= 0 314
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 312 15150
imp 15151 89
imp 13548 15152
imp 390 15153
all 15154
all 15155
spec 15141 0 2689
imp 97 11353
imp 2696 15158
spec 11358 0 11359
spec 15159 5 15160
mp 390 15161 2689
spec 97 5 2689
mp 11381 15162 15163
mp 6818 11349 15164
intro 15165
dne 15166
intro 15167
intro 15168
gen 15169
gen 15170
mp 15156 15157 15171
intro 15172
intro 15173
mp 15144 15145 15174
mp 641 2689 2689
= 169 255
imp 15177 89
all 15178
imp 15179 89
imp 954 832
imp 15180 15181
all 15182
all 15183
imp 15184 89
all 15185
imp 15186 89
imp 13868 89
all 15188
imp 921 89
all 15190
imp 15191 89
= 945 314
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 312 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
all 15202
spec 469 254 2689
spec 15203 127 15204
spec 15192 5 15205
imp 13930 14881
imp 476 15207
all 15208
all 15209
imp 15210 89
all 15211
imp 15212 89
* 252 254
s 15214
= 169 15215
imp 15216 89
all 15217
imp 15218 89
* 1 15215
+ 15220 17
= 5 15221
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 15219 15226
imp 15227 89
imp 14995 14881
imp 905 15229
all 15230
all 15231
imp 15232 89
imp 15228 15233
imp 15234 89
imp 15235 89
all 15236
= 442 254
imp 15238 89
all 15239
imp 15240 89
= 59 471
imp 15242 89
all 15243
imp 15244 89
imp 4447 15245
imp 606 15246
all 15247
* 255 471
s 15249
= 169 15250
imp 15251 89
all 15252
imp 15253 89
* 1 15250
+ 15255 17
= 5 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 15254 15261
imp 15262 89
= 471 947
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
imp 944 15268
imp 15269 89
= 112 947
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 944 15275
imp 15276 89
imp 15270 15277
imp 512 15278
all 15279
all 15280
imp 15281 89
imp 15263 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 4447 15287
imp 15248 15288
imp 15241 15289
= 442 471
imp 15291 89
all 15292
imp 15293 89
= 59 508
imp 15295 89
all 15296
imp 15297 89
imp 641 15298
imp 606 15299
all 15300
= 5 14445
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 14444 15306
imp 15307 89
= 508 13923
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 13921 15313
imp 15314 89
= 112 13923
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 13921 15320
imp 15321 89
imp 15315 15322
imp 810 15323
all 15324
all 15325
imp 15326 89
imp 15308 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 14819 15332
imp 15301 15333
imp 15294 15334
all 15335
= 912 818
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 816 15341
imp 15342 89
imp 15343 832
imp 810 15344
all 15345
all 15346
imp 15347 89
imp 806 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 641 15353
imp 799 15354
imp 792 15355
all 15356
all 15357
spec 848 5 2689
spec 15358 112 15359
spec 15336 17 15360
spec 15290 1 15361
mp 682 15362 2689
= 8 508
imp 15364 89
all 15365
imp 15366 89
imp 15367 15245
imp 606 15368
spec 15369 1 2689
mp 606 15370 2689
imp 2480 108
imp 4873 15372
spec 125 1 2689
spec 124 112 15374
spec 15373 254 15375
mp 686 15376 2689
mp 5203 15377 2689
mp 14819 15371 15378
intro 15379
intro 15380
gen 15381
mp 693 15363 15382
= 2384 127
imp 15384 89
all 15385
imp 15386 89
imp 3204 108
imp 14070 15388
spec 124 471 15374
spec 15389 112 15390
* 252 508
s 15392
= 7 15393
imp 15394 89
all 15395
imp 15396 89
* 1 15393
+ 15398 5
= 912 15399
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15397 15404
imp 15405 89
= 8 912
imp 15407 89
all 15408
imp 15409 89
imp 15406 15410
= 8 945
imp 15412 89
all 15413
imp 15414 89
imp 954 15415
all 15416
= 8 1046
imp 15418 89
all 15419
imp 15420 89
imp 14433 15421
all 15422
all 15423
spec 853 471 2689
spec 15424 254 15425
spec 15417 17 15426
spec 15411 1 15427
mp 13868 15428 2689
mp 15367 15391 15429
mp 15387 15430 2689
mp 686 15383 15431
imp 13953 15277
imp 13314 15433
all 15434
all 15435
imp 15436 89
all 15437
imp 15438 89
spec 15437 1 2689
= 5 254
imp 15441 89
= 414 508
imp 15443 89
all 15444
imp 15445 89
= 471 14571
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 14570 15451
imp 15452 89
= 127 14571
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 14570 15458
imp 15459 89
imp 15453 15460
imp 15446 15461
= 254 13923
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 13921 15467
imp 15468 89
imp 15315 15469
imp 1126 15470
all 15471
spec 15472 5 2689
spec 15462 1 15473
mp 905 15474 2689
* 275 1046
s 15476
= 7 15477
imp 15478 89
all 15479
imp 15480 89
* 1 15477
+ 15482 5
= 1189 15483
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 15481 15488
imp 15489 89
imp 15490 15453
imp 15446 15491
imp 13977 15315
imp 1126 15493
all 15494
spec 15495 5 2689
spec 15492 1 15496
mp 905 15497 2689
mp 13930 15498 2689
mp 14995 15475 15499
intro 15500
spec 14073 254 14074
spec 14080 254 14081
mp 476 15503 2689
mp 4971 15502 15504
mp 15442 15505 2689
mp 905 15501 15506
mp 14881 2689 15507
intro 15508
* 6 912
s 15510
= 169 15511
imp 15512 89
all 15513
imp 15514 89
* 1 15511
+ 15516 17
= 127 15517
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 15515 15522
imp 15523 89
subst 3793 5 254 2689 3879
* 472 945
s 15526
= 7 15527
imp 15528 89
all 15529
imp 15530 89
* 1 15527
+ 15532 5
= 1046 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 15531 15538
imp 15539 89
* 1032 912
s 15541
= 7 15542
imp 15543 89
all 15544
imp 15545 89
* 1 15542
+ 15547 5
= 127 15548
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
imp 15546 15553
imp 15554 89
= 253 15527
imp 15556 89
all 15557
imp 15558 89
+ 15532 127
= 1046 15560
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 15559 15565
imp 15566 89
* 1032 1046
s 15568
= 1056 15569
imp 15570 89
all 15571
imp 15572 89
* 1 15569
+ 15574 254
= 1189 15575
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
imp 15573 15580
imp 15581 89
= 7 15569
imp 15583 89
all 15584
imp 15585 89
+ 15574 5
= 1189 15587
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
imp 15586 15592
imp 15593 89
imp 15594 12282
imp 15582 15595
* 1232 1189
s 15597
= 169 15598
imp 15599 89
all 15600
imp 15601 89
* 1 15598
+ 15603 17
= 1094 15604
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 15602 15609
imp 15610 89
= 7 15598
imp 15612 89
all 15613
imp 15614 89
+ 15603 5
= 1094 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 15615 15621
imp 15622 89
imp 15623 104
imp 15611 15624
all 15625
* 275 1094
s 15627
= 169 15628
imp 15629 89
all 15630
imp 15631 89
* 1 15628
+ 15633 17
= 1057 15634
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 15632 15639
imp 15640 89
= 7 15628
imp 15642 89
all 15643
imp 15644 89
+ 15633 5
= 1057 15646
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 15645 15651
imp 15652 89
imp 15653 104
imp 15641 15654
all 15655
all 15656
= 1086 343
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 341 15662
imp 15663 89
= 1086 355
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 354 15669
imp 15670 89
imp 15671 104
imp 15664 15672
all 15673
all 15674
all 15675
spec 368 945 2689
spec 15676 912 15677
spec 15657 254 15678
spec 15626 112 15679
spec 15596 1 15680
mp 15567 15681 2689
mp 15540 15682 2689
subst 15555 112 1 15683 2689
intro 15684
* 6 1046
s 15686
= 169 15687
imp 15688 89
all 15689
imp 15690 89
* 1 15687
+ 15692 17
= 1189 15693
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 15691 15698
imp 15699 89
subst 12986 254 5 15525 13047
subst 15700 5 254 15701 2689
mp 15540 15685 15702
subst 15524 254 5 15525 15703
mp 14881 2689 15704
intro 15705
mp 15442 15509 15706
intro 15707
dne 15708
intro 15709
intro 15710
gen 15711
gen 15712
mp 15210 15440 15713
intro 15714
intro 15715
mp 15232 2689 2689
intro 15717
intro 15718
mp 15234 2689 15719
intro 15720
dne 15721
mp 15232 15716 15722
intro 15723
mp 15228 2689 2689
intro 15725
intro 15726
mp 15234 2689 15727
intro 15728
dne 15729
mp 15228 15724 15730
intro 15731
mp 15235 15732 2689
mp 15439 2689 15733
intro 15734
gen 15735
mp 15237 15432 15736
intro 15737
dne 15738
mp 15213 2689 15739
intro 15740
gen 15741
mp 15189 15206 15742
intro 15743
dne 15744
mp 15187 2689 15745
intro 15746
gen 15747
mp 15117 15176 15748
intro 15749
dne 15750
intro 15751
= 25 168
imp 15753 89
all 15754
imp 15755 89
imp 186 108
imp 15756 15757
spec 124 193 15374
spec 15758 17 15759
spec 102 1 2689
mp 102 15760 15761
mp 737 15762 2689
mp 641 15752 15763
intro 15764
intro 15765
gen 15766
mp 15137 15175 15767
mp 15120 15124 15768
intro 15769
intro 15770
intro 15771
gen 15772
gen 15773
gen 15774
gen 15775
mp 887 15111 15776
intro 15777
mp 318 2689 2689
intro 15779
intro 15780
mp 320 2689 15781
intro 15782
dne 15783
+ 5 313
= 15785 127
spec 4871 313 2689
* 5 337
+ 17 15788
= 15789 1
subst 13051 127 314 2689 13188
= 25 42
spec 15 5 2689
spec 15792 313 15793
subst 15790 314 127 15791 15794
mp 15786 15787 15795
intro 15796
mp 4873 2689 15797
intro 15798
gen 15799
mp 317 15784 15800
intro 15801
dne 15802
intro 15803
gen 15804
gen 15805
gen 15806
gen 15807
mp 854 15778 15808
intro 15809
* 6 254
s 15811
* 15812 1
* 15215 17
s 15814
= 15813 15815
imp 15816 89
all 15817
imp 15818 89
imp 2282 15819
all 15820
imp 15821 89
all 15822
imp 204 690
imp 606 15824
all 15825
* 6 471
s 15827
* 15828 1
* 13855 17
s 15830
= 15829 15831
imp 15832 89
all 15833
imp 15834 89
imp 737 15835
all 15836
imp 15837 89
all 15838
imp 15839 89
imp 15826 15840
imp 682 15841
spec 754 17 2689
spec 15842 5 15843
mp 792 15844 2689
mp 799 15845 2689
= 414 15215
imp 15847 89
all 15848
imp 15849 89
+ 15220 112
= 5 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 15850 15856
imp 15857 89
imp 921 14881
imp 905 15859
all 15860
all 15861
imp 15862 89
imp 15858 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
* 337 5
s 15869
* 336 254
+ 15871 17
* 15870 15872
+ 254 15873
= 15874 343
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 341 15879
imp 15880 89
* 15250 112
s 15882
* 15249 508
+ 15884 127
* 15883 15885
+ 508 15886
= 15887 818
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 816 15892
imp 15893 89
imp 825 15894
imp 810 15895
all 15896
all 15897
imp 15898 89
imp 15881 15899
imp 15900 89
s 322
* 307 127
+ 15903 5
* 15902 15904
+ 127 15905
spec 15866 15906 2689
= 25 336
imp 15908 89
all 15909
imp 15910 89
imp 121 14079
spec 175 5 2689
spec 15912 307 15913
= 128 336
imp 15915 89
all 15916
imp 15917 89
imp 2480 121
imp 5172 15919
imp 108 858
imp 2681 15921
all 15922
spec 125 5 2689
spec 15923 112 15924
spec 15920 307 15925
mp 2676 15926 2689
+ 13742 1
= 15928 336
imp 15929 89
all 15930
imp 15931 89
= 128 13742
imp 15933 89
all 15934
imp 15935 89
* 51 254
= 2476 15937
imp 15938 89
all 15939
imp 15940 89
+ 15937 1
= 15942 5
imp 15943 89
all 15944
imp 15945 89
imp 15946 2480
imp 15941 15947
= 1040 17
imp 15949 89
all 15950
imp 15951 89
imp 108 2566
imp 15952 15953
all 15954
spec 125 112 2689
spec 15955 8414 15956
spec 15948 307 15957
= 112 8414
imp 12282 2480
spec 110 112 2689
spec 15960 8414 15961
= 1 13742
spec 56 112 2689
refl 8414
law 15965
subst 15963 8414 112 15964 15966
mp 15959 15962 15967
mp 15936 15958 15968
= 15942 260
imp 15970 89
all 15971
imp 15972 89
imp 2480 15973
imp 13364 15974
= 442 255
imp 15976 89
all 15977
imp 15978 89
+ 8411 1
= 15980 516
imp 15981 89
all 15982
imp 15983 89
imp 108 15984
imp 15979 15985
all 15986
= 15980 148
imp 15988 89
all 15989
imp 15990 89
imp 108 15991
imp 792 15992
all 15993
all 15994
spec 157 51 2689
spec 15995 168 15996
spec 15987 112 15997
spec 15975 112 15998
mp 13360 15999 13373
spec 92 112 2689
mp 6486 16000 16001
mp 15932 15969 16002
mp 15918 15927 16003
mp 15911 15914 16004
mp 341 2689 16005
* 1 15904
+ 16007 127
* 16008 308
+ 16009 5
= 15906 16010
spec 15876 16008 2689
s 769
* 16013 15872
+ 254 16014
* 1 15872
+ 16016 254
* 16017 337
+ 16018 17
= 16015 16019
* 15215 1
s 16021
* 15214 471
+ 16023 5
* 16022 16024
+ 471 16025
* 1 16024
+ 16027 471
* 16028 15215
+ 16029 5
= 16026 16030
all 16031
* 15250 1
s 16033
* 15249 17
+ 16035 5
* 16034 16036
+ 17 16037
* 1 16036
+ 16039 17
* 16040 15250
+ 16041 5
= 16038 16042
all 16043
all 16044
spec 767 307 2689
spec 16045 127 16046
spec 16032 5 16047
spec 16020 1 16048
mp 16011 16012 16049
intro 16050
mp 15878 16006 16051
intro 16052
mp 15881 2689 16053
* 812 1
= 16055 15886
imp 16056 89
all 16057
imp 16058 89
* 14408 1
= 16060 5
imp 16061 89
all 16062
imp 16063 89
+ 912 5
= 16065 14445
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 14444 16070
imp 16071 89
imp 16064 16072
imp 14452 16073
+ 16023 112
* 15815 16075
= 169 14454
imp 16077 89
all 16078
imp 16079 89
+ 14459 17
= 945 16081
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 16080 16086
imp 16087 89
* 14454 1
= 16089 5
imp 16090 89
all 16091
imp 16092 89
+ 945 5
= 16094 16081
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 16080 16099
imp 16100 89
imp 16093 16101
imp 16088 16102
all 16103
= 169 15003
imp 16105 89
all 16106
imp 16107 89
+ 15008 17
= 1046 16109
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 16108 16114
imp 16115 89
* 15003 1
= 16117 5
imp 16118 89
all 16119
imp 16120 89
+ 1046 5
= 16122 16109
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16108 16127
imp 16128 89
imp 16121 16129
imp 16116 16130
all 16131
all 16132
= 1189 343
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 341 16138
imp 16139 89
+ 1189 5
= 16141 343
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 341 16146
imp 16147 89
imp 773 16148
imp 16140 16149
all 16150
all 16151
all 16152
spec 787 471 2689
spec 16153 254 16154
spec 16133 5 16155
spec 16104 1 16156
spec 16074 16076 16157
mp 825 16158 2689
= 16055 15883
imp 16160 89
all 16161
imp 16162 89
* 472 508
s 16164
* 16165 127
s 16166
= 16060 16167
imp 16168 89
all 16169
imp 16170 89
* 16167 5
= 16060 16172
imp 16173 89
all 16174
imp 16175 89
imp 16171 16176
= 16089 17
imp 16178 89
all 16179
imp 16180 89
= 16089 69
imp 16182 89
all 16183
imp 16184 89
imp 16181 16185
all 16186
spec 626 15812 2689
spec 16187 15815 16188
spec 16177 16075 16189
* 6 508
s 16191
* 16192 1
= 16193 16167
imp 16194 89
all 16195
imp 16196 89
imp 2561 16197
spec 16198 5 2689
mp 810 16199 2689
mp 16163 16190 16200
mp 16059 16159 16201
intro 16202
intro 16203
gen 16204
gen 16205
mp 15898 16054 16206
intro 16207
mp 15901 15907 16208
intro 16209
mp 15868 2689 16210
intro 16211
gen 16212
mp 15823 15846 16213
intro 16214
dne 16215
intro 16216
intro 16217
intro 16218
gen 16219
gen 16220
gen 16221
gen 16222
mp 849 15810 16223
intro 16224
mp 341 2689 2689
intro 16226
intro 16227
mp 349 2689 16228
intro 16229
dne 16230
mp 341 2689 16231
mp 347 2689 2689
intro 16233
intro 16234
mp 349 2689 16235
intro 16236
dne 16237
+ 471 17
= 16239 15851
imp 16240 89
all 16241
imp 16242 89
= 16021 17
imp 16244 89
all 16245
+ 15255 127
= 1515 16247
imp 16248 89
all 16249
imp 16250 89
* 8 15215
+ 16252 112
= 16239 16253
spec 16249 8 2689
* 18 15250
+ 16256 127
= 4427 16257
* 5 15215
+ 16259 112
subst 12873 471 16260 2689 12982
* 17 15250
+ 16262 127
+ 16263 1
= 16264 16257
* 15250 5
= 1 16266
refl 16021
law 16268
subst 16267 16021 17 2689 16269
subst 5781 17 16021 16270 5783
+ 16263 16266
= 16272 1
* 1 9472
+ 9990 112
+ 9473 16275
+ 5 16276
+ 10023 16277
+ 16274 16278
+ 1 16279
= 1 16257
= 16257 1
+ 9473 9990
+ 5 16283
+ 10023 16284
+ 16274 16285
+ 1 16286
+ 16287 112
+ 9494 8399
+ 17 16289
+ 10025 16290
+ 10756 16291
+ 5 16292
+ 16293 127
= 16294 1
+ 16286 112
+ 1 16296
+ 16292 127
+ 5 16298
= 16299 8
= 16298 1
+ 16285 112
+ 16274 16302
+ 16291 127
+ 10756 16304
+ 10756 1
= 16305 16306
= 16304 1
+ 16284 112
+ 10023 16309
+ 16290 127
+ 10025 16311
+ 10025 1
= 16312 16313
= 16311 1
+ 16283 112
+ 5 16316
+ 16289 127
+ 17 16318
= 16319 25
+ 16289 1
+ 8399 1
+ 9494 16322
= 16321 16323
+ 9631 5
+ 16325 1
+ 9631 8
= 16326 16327
all 16328
spec 23 9473 2689
spec 16329 9990 16330
spec 16324 112 16331
refl 16317
law 16333
subst 16320 16316 16276 16332 16334
+ 16290 1
+ 17 16321
= 16336 16337
+ 112 8
= 159 16339
all 16340
spec 23 5 2689
spec 16341 16283 16342
spec 16338 112 16343
subst 16315 16317 16277 16335 16344
refl 16310
law 16346
subst 16314 16309 16277 16345 16347
+ 16291 1
+ 10025 16336
= 16349 16350
+ 10171 5
+ 16352 1
+ 10171 8
= 16353 16354
all 16355
spec 23 10023 2689
spec 16356 16284 16357
spec 16351 112 16358
subst 16308 16310 16278 16348 16359
refl 16303
law 16361
subst 16307 16302 16278 16360 16362
+ 16292 1
+ 10756 16349
= 16364 16365
+ 10763 5
+ 16367 1
+ 10763 8
= 16368 16369
all 16370
spec 23 16274 2689
spec 16371 16285 16372
spec 16366 112 16373
subst 16301 16303 16279 16363 16374
refl 16297
law 16376
subst 16300 16296 16279 16375 16377
+ 16293 1
+ 5 16364
= 16379 16380
spec 23 1 2689
spec 22 16286 16382
spec 16381 112 16383
subst 16295 16297 16280 16378 16384
= 16257 13165
= 16256 1
+ 9472 254
+ 51 16388
* 13 16389
+ 5 17
+ 9464 471
+ 51 16392
* 16391 16393
= 16394 1
+ 16274 10023
+ 1 16396
+ 16397 16284
+ 10756 10025
+ 5 16399
+ 16400 16290
= 16401 1
+ 16396 16284
+ 1 16403
+ 16399 16290
+ 5 16405
= 16406 8
+ 16399 1
+ 10756 16313
= 16408 16409
spec 16371 10023 16372
spec 16410 16284 16411
refl 16404
law 16413
subst 16407 16403 16286 16412 16414
+ 16400 1
+ 5 16408
= 16416 16417
spec 22 16396 16382
spec 16418 16284 16419
subst 16402 16404 16287 16415 16420
* 1 16389
* 5 16389
+ 16422 16423
* 5 16393
* 17 16393
+ 16425 16426
= 16427 1
+ 16397 16423
+ 16400 16426
= 16430 16416
= 16426 1
* 5 16388
+ 7088 16433
* 17 51
* 17 16392
+ 16435 16436
= 16437 1
+ 5 16433
+ 17 16436
= 16440 25
+ 9464 1
* 17 16442
+ 9494 70
= 16443 16444
spec 10704 9472 10705
spec 16445 254 16446
refl 16439
law 16448
subst 16441 16433 16283 16447 16449
+ 1 16436
= 16437 16451
spec 53 5 2689
refl 16434
law 16454
subst 16452 7088 5 16453 16455
subst 16438 16439 16284 16450 16456
* 17 442
+ 16435 70
= 16458 16459
spec 10704 51 10705
spec 16460 16388 16461
subst 16432 16434 16284 16457 16462
refl 16429
law 16464
subst 16431 16423 16284 16463 16465
+ 1 16426
= 16427 16467
= 16425 1
* 1 16388
+ 52 16470
* 5 16392
+ 7088 16472
= 16473 1
+ 1 16470
+ 5 16472
= 16476 8
* 5 16442
+ 10756 59
= 16478 16479
spec 74 1 2689
spec 73 9472 16481
spec 16480 254 16482
refl 16475
law 16484
subst 16477 16470 16396 16483 16485
+ 1 16472
= 16473 16487
refl 16471
law 16489
subst 16488 52 1 7091 16490
subst 16474 16475 16397 16486 16491
* 5 442
+ 7088 59
= 16493 16494
spec 73 51 16481
spec 16495 16388 16496
subst 16469 16471 16397 16492 16497
refl 16424
law 16499
subst 16468 16422 16397 16498 16500
subst 16428 16429 16398 16466 16501
* 16391 1
+ 59 70
= 16503 16504
spec 80 1 2689
spec 79 5 16506
spec 16505 16389 16507
subst 16395 16424 16398 16502 16508
subst 16395 16398 16287 16421 16509
* 13 15215
* 16391 15250
= 16512 16503
= 15250 1
+ 16388 51
+ 16392 51
= 16516 1
+ 9472 8183
+ 9464 442
+ 51 16442
= 16519 16520
+ 9496 8
+ 9496 1
+ 5 16523
= 16522 16524
all 16525
spec 34 9472 2689
spec 16526 51 16527
spec 16521 254 16528
+ 9472 8212
+ 9464 8081
= 16531 16442
refl 16530
law 16533
subst 16532 8212 8183 8215 16534
+ 16392 1
+ 9464 1040
= 16536 16537
+ 9496 5
+ 16539 1
= 16540 16522
all 16541
spec 23 9472 2689
spec 16542 254 16543
spec 16538 51 16544
subst 16517 16530 16518 16535 16545
subst 16517 16518 16389 16529 16546
s 16388
= 1 16516
+ 16388 0
s 16550
+ 16392 0
s 16552
= 16553 193
add0 16388
law 16555
refl 16551
law 16557
subst 16554 16550 16388 16556 16558
addS 16388 0
law 16560
subst 16517 16551 16548 16559 16561
refl 16515
law 16563
subst 16549 16515 16548 16562 16564
= 15250 193
= 15249 1
+ 51 127
* 16568 254
* 8183 471
= 16570 1
+ 254 9472
spec 8213 9472 8214
+ 15937 9472
* 51 471
+ 16575 9464
+ 1 9464
= 16576 16577
spec 56 254 2689
refl 16574
law 16580
subst 16578 15937 254 16579 16581
= 10711 10713
spec 8489 127 8490
spec 16583 254 16584
subst 16571 16574 16572 16582 16585
subst 16571 16572 16388 16573 16586
= 15249 8454
= 255 1
+ 127 51
spec 11165 51 11166
= 1 8212
= 8212 1
s 2844
= 8218 193
add0 127
law 16596
refl 16594
law 16598
subst 16595 2844 127 16597 16599
addS 127 0
law 16601
subst 16593 16594 252 16600 16602
refl 16590
law 16604
subst 16592 16590 252 16603 16605
subst 16589 16590 16568 16591 16606
refl 15214
law 16608
subst 16588 252 16568 16607 16609
subst 16567 16569 16388 16587 16610
refl 15215
law 16612
subst 16566 15214 16388 16611 16613
subst 16514 16548 16515 16565 16614
subst 16514 16515 16389 16547 16615
refl 16511
law 16617
subst 16513 15215 16389 16616 16618
= 16256 15255
spec 15792 1 15793
refl 16252
law 16622
subst 16620 8 13 16621 16623
subst 16387 16511 16390 16619 16624
subst 16387 16390 16287 16510 16625
refl 16253
law 16627
subst 16386 16252 16287 16626 16628
subst 16282 16288 16280 16385 16629
subst 16281 16253 16280 16630 16628
+ 16277 16397
+ 8399 127
+ 9494 16633
+ 17 16634
+ 16635 16400
= 16636 1
+ 10023 16276
+ 16274 16638
+ 1 16639
+ 5 16640
+ 10025 16634
+ 10756 16642
+ 5 16643
+ 17 16644
= 16645 1
+ 5 16639
+ 1 16647
+ 17 16643
+ 5 16649
= 16650 8
= 16649 1
+ 5 16638
+ 16274 16653
+ 17 16642
+ 10756 16655
= 16656 16306
+ 17 16313
+ 10025 25
= 16658 16659
+ 5 113
= 16339 16661
all 16662
spec 34 5 2689
spec 16663 10023 16664
spec 16660 16276 16665
refl 16654
law 16667
subst 16657 16653 16278 16666 16668
+ 17 16306
+ 10756 25
= 16670 16671
spec 16663 16274 16664
spec 16672 16638 16673
subst 16652 16654 16279 16669 16674
refl 16648
law 16676
subst 16651 16647 16279 16675 16677
spec 16663 1 16664
spec 32 16639 16679
subst 16646 16648 16280 16678 16680
+ 16276 16397
+ 5 16682
+ 16634 16400
+ 17 16684
= 16685 25
= 16684 1
+ 10023 16275
+ 16274 16688
+ 1 16689
+ 9473 16690
+ 10025 16633
+ 10756 16692
+ 5 16693
+ 9494 16694
= 16695 1
+ 9473 16689
+ 1 16697
+ 9494 16693
+ 5 16699
= 16700 8
= 16699 1
+ 9473 16688
+ 16274 16703
+ 9494 16692
+ 10756 16705
= 16706 16306
+ 9494 16313
+ 9494 1
+ 10025 16709
= 16708 16710
+ 9631 1
+ 5 16712
= 16327 16713
all 16714
spec 34 9473 2689
spec 16715 10023 16716
spec 16711 16275 16717
refl 16704
law 16719
subst 16707 16703 16638 16718 16720
+ 9494 16306
+ 10756 16709
= 16722 16723
spec 16715 16274 16716
spec 16724 16688 16725
subst 16702 16704 16639 16721 16726
refl 16698
law 16728
subst 16701 16697 16639 16727 16729
+ 9494 8
+ 5 16709
= 16731 16732
spec 16715 1 16716
spec 16733 16689 16734
subst 16696 16698 16640 16730 16735
+ 16275 16397
+ 9473 16737
+ 16633 16400
+ 9494 16739
= 16740 16709
= 16739 1
+ 10023 112
+ 16274 16743
+ 1 16744
+ 9990 16745
+ 10025 127
+ 10756 16747
+ 5 16748
+ 8399 16749
= 16750 1
+ 9990 16744
+ 1 16752
+ 8399 16748
+ 5 16754
= 16755 8
= 16754 1
+ 9990 16743
+ 16274 16758
+ 8399 16747
+ 10756 16760
= 16761 16306
+ 8399 16313
+ 10025 16322
= 16763 16764
+ 8519 8
+ 5 8535
= 16766 16767
all 16768
spec 34 9990 2689
spec 16769 10023 16770
spec 16765 112 16771
refl 16759
law 16773
subst 16762 16758 16688 16772 16774
+ 8399 16306
+ 10756 16322
= 16776 16777
spec 16769 16274 16770
spec 16778 16743 16779
subst 16757 16759 16689 16775 16780
refl 16753
law 16782
subst 16756 16752 16689 16781 16783
+ 8399 8
+ 5 16322
= 16785 16786
spec 16769 1 16770
spec 16787 16744 16788
subst 16751 16753 16690 16784 16789
+ 112 16397
+ 9990 16791
+ 127 16400
+ 8399 16793
= 16794 16322
= 16793 1
+ 112 16396
+ 1 16797
+ 127 16399
+ 5 16799
= 16800 8
= 16799 1
+ 112 10023
+ 16274 16803
+ 127 10025
+ 10756 16805
= 16806 16306
= 128 13165
spec 15 112 2689
spec 16808 10023 16809
refl 16804
law 16811
subst 16807 16803 16743 16810 16812
+ 127 16306
+ 10756 128
= 16814 16815
+ 254 8
+ 5 2476
= 16817 16818
all 16819
spec 34 112 2689
spec 16820 16274 16821
spec 16816 10023 16822
subst 16802 16804 16744 16813 16823
refl 16798
law 16825
subst 16801 16797 16744 16824 16826
+ 5 128
= 8563 16828
spec 16820 1 16821
spec 16829 16396 16830
subst 16796 16798 16745 16827 16831
refl 16792
law 16833
subst 16795 16791 16745 16832 16834
+ 16633 1
+ 8399 128
= 16836 16837
+ 8519 5
+ 16839 1
= 16840 16766
all 16841
spec 23 9990 2689
spec 16842 112 16843
spec 16838 16397 16844
subst 16742 16792 16746 16835 16845
subst 16742 16746 16690 16790 16846
refl 16738
law 16848
subst 16741 16737 16690 16847 16849
+ 16634 1
+ 9494 16836
= 16851 16852
spec 16329 16275 16330
spec 16853 16397 16854
subst 16687 16738 16691 16850 16855
subst 16687 16691 16640 16736 16856
refl 16683
law 16858
subst 16686 16682 16640 16857 16859
+ 16635 1
+ 17 16851
= 16861 16862
spec 16341 16276 16342
spec 16863 16397 16864
subst 16637 16683 16641 16860 16865
subst 16637 16641 16280 16681 16866
+ 16277 16021
+ 16635 16266
= 16869 16861
= 16266 1
* 16389 1
* 16393 5
= 16873 1
* 16388 1
+ 55 16875
* 16392 5
+ 372 16877
= 16878 1
+ 1 16875
+ 5 16877
= 16881 8
= 16877 1
* 9472 1
+ 16884 10032
* 9464 5
+ 16886 10034
= 16887 1
+ 16274 10032
+ 10756 10034
= 16890 16306
refl 16889
law 16892
subst 16891 10032 10023 10038 16893
= 16887 10720
= 16886 1
* 127 10023
* 254 10025
= 16898 1
* 10074 254
* 9990 1
* 5 10032
= 16901 16902
spec 85 127 10029
spec 16903 254 16904
* 3881 254
* 9955 471
= 16907 8454
= 10032 10023
spec 66 127 2689
spec 16909 1 16910
refl 16906
law 16912
subst 16908 3881 10074 16911 16913
= 1 16907
spec 10422 1 10423
spec 9958 254 16916
subst 16915 16906 16897 16917 16913
subst 16899 16906 16900 16914 16918
subst 16899 16900 16274 16905 16919
* 127 10032
* 254 10034
= 16922 10032
refl 16921
law 16924
subst 16923 10032 10023 10038 16925
spec 10930 1 10931
subst 16896 16921 16897 16926 16927
subst 16896 16897 16274 16920 16928
refl 16885
law 16930
subst 16895 16884 16274 16929 16931
subst 16888 16889 16396 16894 16932
* 16392 1
+ 10928 8453
= 16934 16935
* 16539 1
+ 10954 59
= 16937 16938
all 16939
spec 80 9472 2689
spec 16940 254 16941
spec 16936 1 16942
subst 16883 16885 16396 16933 16943
refl 16880
law 16945
subst 16882 16875 16396 16944 16946
+ 1 16877
= 16878 16948
refl 16876
law 16950
subst 16949 55 1 10722 16951
subst 16879 16880 16397 16947 16952
* 16393 1
+ 55 16934
= 16954 16955
spec 8489 16388 8490
spec 16956 1 16957
subst 16874 16876 16397 16953 16958
= 16266 64
subst 16960 15215 16389 16616 16269
subst 16871 16872 16397 16959 16961
refl 16868
law 16963
subst 16870 16021 16397 16962 16964
+ 1 16266
= 16272 16966
= 16263 1
= 16263 13165
= 16262 1
= 16262 70
refl 16259
law 16972
subst 16971 15215 16389 16616 16973
subst 16970 16423 16284 16463 16974
refl 16260
law 16976
subst 16969 16259 16284 16975 16977
subst 16968 16309 16277 16345 16978
+ 16260 16021
refl 16980
law 16981
subst 16967 16260 16277 16979 16982
subst 16273 16868 16632 16965 16983
subst 16273 16632 16280 16867 16984
subst 16273 16280 16253 16631 16985
subst 16265 16021 17 16271 16986
subst 16258 16260 471 16261 16987
mp 16254 16255 16988
intro 16989
mp 16251 2689 16990
intro 16991
gen 16992
mp 16246 2689 16993
intro 16994
dne 16995
mp 16243 2689 16996
intro 16997
gen 16998
mp 346 16238 16999
intro 17000
dne 17001
mp 778 16232 17002
intro 17003
intro 17004
intro 17005
gen 17006
gen 17007
gen 17008
gen 17009
gen 17010
mp 788 16225 17011
intro 17012
+ 3791 17
* 888 17014
+ 112 17015
= 17016 1
* 1 10233
* 112 112
* 17 17019
* 1 17020
+ 17 10233
+ 5 17022
+ 17021 17023
+ 17018 17024
+ 9460 17025
+ 64 17026
* 5 17014
+ 17028 112
* 17029 252
+ 17030 17
= 1 17031
= 17031 1
+ 17021 17022
+ 17018 17034
+ 9460 17035
+ 64 17036
+ 17037 5
* 112 127
* 5 17039
* 127 127
* 112 17041
* 5 17042
+ 112 17039
+ 17043 17044
+ 17040 17045
+ 9507 17046
+ 10170 17047
+ 17048 17
= 17049 1
+ 17036 5
+ 64 17051
+ 17047 17
+ 10170 17053
= 17054 10257
= 17053 1
+ 17035 5
+ 9460 17057
+ 17046 17
+ 9507 17059
= 17060 9536
= 17059 1
+ 17034 5
+ 17018 17063
+ 17045 17
+ 17040 17065
+ 17040 1
= 17066 17067
= 17065 1
+ 17022 5
+ 17021 17070
+ 17044 17
+ 17043 17072
+ 17043 1
= 17073 17074
= 17072 1
+ 5 10233
+ 17 17077
+ 112 25
+ 17 113
= 17079 17080
all 16829
spec 34 17 2689
spec 17082 5 17083
spec 17081 10233 17084
+ 17 10234
+ 17039 17
+ 112 17087
= 17088 113
+ 17039 1
+ 1 17039
= 17090 17091
spec 15 10233 2689
spec 17092 5 17093
refl 17086
law 17095
subst 17089 10234 17077 17094 17096
+ 17044 1
+ 112 17090
= 17098 17099
spec 8565 10233 8566
spec 17100 5 17101
subst 17076 17086 17078 17097 17102
subst 17076 17078 17023 17085 17103
refl 17071
law 17105
subst 17075 17070 17023 17104 17106
+ 17045 1
+ 17043 17098
= 17108 17109
* 254 254
* 127 17111
* 17 17112
+ 17113 5
+ 17114 1
+ 17113 8
= 17115 17116
all 17117
spec 23 17021 2689
spec 17118 17022 17119
spec 17110 5 17120
subst 17069 17071 17024 17107 17121
refl 17064
law 17123
subst 17068 17063 17024 17122 17124
+ 17046 1
+ 17040 17108
= 17126 17127
* 17 9472
+ 17129 5
+ 17130 1
+ 17129 8
= 17131 17132
all 17133
spec 23 17018 2689
spec 17134 17034 17135
spec 17128 5 17136
subst 17062 17064 17025 17125 17137
refl 17058
law 17139
subst 17061 17057 17025 17138 17140
+ 17047 1
+ 9507 17126
= 17142 17143
spec 9912 17035 9913
spec 17144 5 17145
subst 17056 17058 17026 17141 17146
refl 17052
law 17148
subst 17055 17051 17026 17147 17149
+ 17048 1
+ 10170 17142
= 17151 17152
spec 11185 17036 11186
spec 17153 5 17154
subst 17050 17052 17027 17150 17155
= 17031 42
= 17030 1
+ 17018 17
+ 64 17159
+ 51 112
* 17160 17161
+ 17040 112
+ 10170 17163
* 17164 16568
= 17165 1
+ 64 9460
+ 17167 17035
+ 10170 9507
+ 17169 1
+ 10170 9536
= 17170 17171
spec 11185 9460 11186
spec 17172 17035 17173
* 64 17161
* 17159 17161
+ 17175 17176
* 10170 16568
* 17163 16568
+ 17178 17179
= 17180 1
+ 17167 17176
+ 17169 17179
= 17183 17170
= 17179 1
+ 17018 17021
+ 17186 17022
+ 17040 17043
+ 17188 1
+ 17040 17074
= 17189 17190
spec 17134 17021 17135
spec 17191 17022 17192
* 17018 17161
* 17 17161
+ 17194 17195
* 17040 16568
* 112 16568
+ 17197 17198
= 17199 1
+ 17186 17195
+ 17188 17198
= 17202 17189
= 17198 1
+ 16435 10233
* 112 51
+ 17206 17039
= 17207 17091
spec 53 17 2689
refl 17205
law 17210
subst 17208 16435 17 17209 17211
* 112 442
+ 17206 615
= 17213 17214
* 127 8
* 127 5
+ 17217 3881
= 17216 17218
all 17219
spec 74 17 2689
spec 17220 51 17221
spec 17215 112 17222
subst 17204 17205 17022 17212 17223
refl 17201
law 17225
subst 17203 17195 17022 17224 17226
+ 1 17198
= 17199 17228
= 17197 1
* 17018 51
* 17018 112
+ 17231 17232
* 17040 51
* 17040 127
+ 17234 17235
= 17236 1
+ 17018 17232
+ 17040 17235
= 17239 17067
= 17235 1
* 10233 112
* 1 17242
* 17039 127
* 5 17244
= 17245 59
* 17039 1
* 112 3881
= 17247 17248
* 17217 1
* 127 59
= 17250 17251
all 17252
spec 86 17 2689
spec 17253 112 17254
spec 17249 112 17255
refl 17243
law 17257
subst 17246 17242 17020 17256 17258
* 17040 1
* 5 17247
= 17260 17261
spec 85 10233 10029
spec 17262 112 17263
subst 17241 17243 17021 17259 17264
refl 17238
law 17266
subst 17240 17232 17021 17265 17267
+ 1 17235
= 17236 17269
spec 53 17018 2689
refl 17233
law 17272
subst 17270 17231 17018 17271 17273
subst 17237 17238 17186 17268 17274
* 17040 442
+ 17234 17260
= 17276 17277
* 17129 8
* 17129 5
* 17129 1
+ 17280 17281
= 17279 17282
all 17283
spec 74 17018 2689
spec 17284 51 17285
spec 17278 112 17286
subst 17230 17233 17186 17275 17287
refl 17196
law 17289
subst 17229 17194 17186 17288 17290
subst 17200 17201 17187 17227 17291
* 17163 1
+ 17260 615
= 17293 17294
* 17130 1
+ 17281 59
= 17296 17297
all 17298
spec 80 17018 2689
spec 17299 17 17300
spec 17295 17161 17301
subst 17185 17196 17187 17292 17302
subst 17185 17187 17035 17193 17303
refl 17182
law 17305
subst 17184 17176 17035 17304 17306
+ 1 17179
= 17180 17308
= 17178 1
* 64 51
+ 17311 10176
* 10170 51
+ 17313 10179
= 17314 1
+ 64 10176
+ 10170 10179
= 17317 10257
refl 17316
law 17319
subst 17318 10176 9460 10225 17320
+ 1 10179
= 17314 17322
spec 53 64 2689
refl 17312
law 17325
subst 17323 17311 64 17324 17326
subst 17315 17316 17167 17321 17327
* 10170 442
+ 17313 10221
= 17329 17330
spec 11145 51 11146
spec 17331 112 17332
subst 17310 17312 17167 17328 17333
refl 17177
law 17335
subst 17309 17175 17167 17334 17336
subst 17181 17182 17168 17307 17337
* 17164 1
+ 10221 17293
= 17339 17340
spec 10239 17159 10240
spec 17341 17161 17342
subst 17166 17177 17168 17338 17343
subst 17166 17168 17037 17174 17344
* 17160 275
* 17164 252
= 17347 17339
= 252 1
+ 112 51
spec 16808 51 16809
= 1 16590
= 16590 1
s 2737
= 16594 193
add0 112
law 17356
refl 17354
law 17358
subst 17355 2737 112 17357 17359
addS 112 0
law 17361
subst 17353 17354 275 17360 17362
refl 17350
law 17364
subst 17352 17350 275 17363 17365
subst 17349 17350 17161 17351 17366
refl 17346
law 17368
subst 17348 275 17161 17367 17369
* 1 252
= 17030 17371
= 17029 1
+ 64 17018
+ 17374 17
+ 10170 17040
+ 17376 1
+ 10170 17067
= 17377 17378
spec 11185 17018 11186
spec 17379 17 17380
= 17029 4427
= 17028 1
* 1 17077
* 5 25
+ 10170 59
= 17385 17386
spec 73 5 16481
spec 17387 10233 17388
= 17028 59
= 17014 1
= 17014 42
= 3881 10074
spec 66 112 2689
spec 17393 17 17394
refl 757
law 17396
subst 17392 671 10233 17395 17397
subst 17391 10234 17077 17094 17398
refl 760
law 17400
subst 17390 757 17077 17399 17401
subst 17383 17384 17374 17389 17402
refl 761
law 17404
subst 17382 760 17374 17403 17405
subst 17373 17375 17160 17381 17406
refl 762
law 17408
subst 17372 761 17160 17407 17409
subst 17158 17346 17162 17370 17410
subst 17158 17162 17037 17345 17411
refl 763
law 17413
subst 17157 762 17037 17412 17414
subst 17033 17038 17027 17156 17415
subst 17032 763 17027 17416 17414
+ 17021 17077
+ 17018 17418
+ 9460 17419
+ 64 17420
+ 17 17421
+ 17 17039
+ 17043 17423
+ 17040 17424
+ 9507 17425
+ 10170 17426
+ 112 17427
= 17428 1
+ 17 17420
+ 64 17430
+ 112 17426
+ 10170 17432
= 17433 10257
= 17432 1
+ 17 17419
+ 9460 17436
+ 112 17425
+ 9507 17438
= 17439 9536
= 17438 1
+ 17 17418
+ 17018 17442
+ 112 17424
+ 17040 17444
= 17445 17067
= 17444 1
+ 17021 17078
+ 112 17423
+ 17043 17449
= 17450 17074
refl 17448
law 17452
subst 17451 17078 17023 17085 17453
+ 112 17074
+ 17043 113
= 17455 17456
spec 17082 17021 17083
spec 17457 17077 17458
subst 17447 17448 17024 17454 17459
refl 17443
law 17461
subst 17446 17442 17024 17460 17462
+ 112 17067
+ 17040 113
= 17464 17465
spec 17082 17018 17083
spec 17466 17418 17467
subst 17441 17443 17025 17463 17468
refl 17437
law 17470
subst 17440 17436 17025 17469 17471
+ 112 9536
+ 9507 113
= 17473 17474
spec 17082 9460 17083
spec 17475 17419 17476
subst 17435 17437 17026 17472 17477
refl 17431
law 17479
subst 17434 17430 17026 17478 17480
+ 112 10257
+ 10170 113
= 17482 17483
spec 17082 64 17083
spec 17484 17420 17485
subst 17429 17431 17027 17481 17486
= 17016 113
= 17015 1
+ 1 8509
+ 51 17490
* 17491 17077
+ 5 9470
+ 51 17493
* 17494 17423
= 17495 1
+ 9460 17186
+ 64 17497
+ 17077 17498
+ 9507 17188
+ 10170 17500
+ 17423 17501
= 17502 1
+ 17021 10233
+ 17018 17504
+ 9460 17505
+ 64 17506
+ 5 17507
+ 17043 17039
+ 17040 17509
+ 9507 17510
+ 10170 17511
+ 17 17512
= 17513 1
+ 5 17506
+ 64 17515
+ 17 17511
+ 10170 17517
= 17518 10257
= 17517 1
+ 5 17505
+ 9460 17521
+ 17 17510
+ 9507 17523
= 17524 9536
= 17523 1
+ 5 17504
+ 17018 17527
+ 17 17509
+ 17040 17529
= 17530 17067
+ 17 17074
+ 17043 25
= 17532 17533
spec 16663 17021 16664
spec 17534 10233 17535
refl 17528
law 17537
subst 17531 17527 17418 17536 17538
+ 17 17067
+ 17040 25
= 17540 17541
spec 16663 17018 16664
spec 17542 17504 17543
subst 17526 17528 17419 17539 17544
refl 17522
law 17546
subst 17525 17521 17419 17545 17547
+ 17 9536
+ 9507 25
= 17549 17550
spec 16663 9460 16664
spec 17551 17505 17552
subst 17520 17522 17420 17548 17553
refl 17516
law 17555
subst 17519 17515 17420 17554 17556
+ 17 10257
+ 10170 25
= 17558 17559
spec 16663 64 16664
spec 17560 17506 17561
subst 17514 17516 17421 17557 17562
+ 10233 17498
+ 5 17564
+ 17039 17501
+ 17 17566
= 17567 25
= 17566 1
+ 10233 17497
+ 64 17570
+ 17039 17500
+ 10170 17572
= 17573 10257
= 17572 1
+ 10233 17186
+ 9460 17576
+ 17039 17188
+ 9507 17578
= 17579 9536
= 17578 1
+ 10233 17021
+ 17018 17582
+ 17039 17043
+ 17040 17584
= 17585 17067
spec 17092 17021 17093
refl 17583
law 17588
subst 17586 17582 17504 17587 17589
+ 17039 17067
+ 17040 17090
= 17591 17592
+ 9472 8
+ 9472 1
+ 5 17595
= 17594 17596
all 17597
spec 34 10233 2689
spec 17598 17018 17599
spec 17593 17021 17600
subst 17581 17583 17505 17590 17601
refl 17577
law 17603
subst 17580 17576 17505 17602 17604
+ 17039 9536
+ 9507 17090
= 17606 17607
spec 17598 9460 17599
spec 17608 17186 17609
subst 17575 17577 17506 17605 17610
refl 17571
law 17612
subst 17574 17570 17506 17611 17613
+ 17039 10257
+ 10170 17090
= 17615 17616
spec 17598 64 17599
spec 17617 17497 17618
subst 17569 17571 17507 17614 17619
refl 17565
law 17621
subst 17568 17564 17507 17620 17622
+ 17423 1
+ 17 17090
= 17624 17625
spec 16341 10233 16342
spec 17626 17498 17627
subst 17503 17565 17508 17623 17628
subst 17503 17508 17421 17563 17629
* 51 17077
* 17490 17077
+ 17631 17632
* 51 17423
* 17493 17423
+ 17634 17635
= 17636 1
+ 17077 17632
+ 17423 17635
= 17639 17624
= 17635 1
+ 9460 17021
+ 17374 17642
+ 9507 17043
+ 17376 17644
= 17645 1
+ 17018 17642
+ 64 17647
+ 17040 17644
+ 10170 17649
= 17650 10257
+ 17040 9536
+ 9507 17067
= 17652 17653
+ 17129 1
+ 5 17655
= 17132 17656
all 17657
spec 34 17018 2689
spec 17658 9460 17659
spec 17654 17021 17660
refl 17648
law 17662
subst 17651 17647 17497 17661 17663
spec 17379 17642 17380
subst 17646 17648 17498 17664 17665
* 8509 17077
+ 17384 17667
* 5 17423
* 9470 17423
+ 17669 17670
= 17671 1
+ 17374 17667
+ 17376 17670
= 17674 17377
= 17670 1
* 8509 5
* 8509 10233
+ 17677 17678
* 9470 17
* 9470 17039
+ 17680 17681
= 17682 1
+ 9460 17678
+ 9507 17681
= 17685 9536
= 17681 1
* 112 10233
* 1 17688
* 127 17039
* 5 17690
= 17691 59
= 17690 1
* 671 112
* 3791 127
= 17695 10074
refl 17694
law 17697
subst 17696 671 10233 17395 17698
= 1 17695
* 3791 1
* 127 615
= 17701 17702
spec 9959 17 9960
spec 17703 112 17704
subst 17700 17694 17688 17705 17698
subst 17693 17694 17242 17699 17706
subst 17693 17242 17020 17256 17707
refl 17689
law 17709
subst 17692 17688 17020 17708 17710
* 9470 1
* 5 3881
= 17712 17713
spec 85 112 10029
spec 17714 10233 17715
subst 17687 17689 17021 17711 17716
refl 17684
law 17718
subst 17686 17678 17021 17717 17719
+ 1 17681
= 17682 17721
= 17680 1
* 1 148
* 5 146
= 17725 59
spec 17393 5 17394
refl 17724
law 17728
subst 17726 148 9459 17727 17729
spec 17714 5 17715
subst 17723 17724 9460 17730 17731
refl 17679
law 17733
subst 17722 17677 9460 17732 17734
subst 17683 17684 17642 17720 17735
* 9470 25
+ 17680 17712
= 17737 17738
* 8398 8
* 8398 5
* 8398 1
+ 17741 17742
= 17740 17743
all 17744
spec 74 8509 2689
spec 17745 5 17746
spec 17739 10233 17747
subst 17676 17679 17642 17736 17748
refl 17673
law 17750
subst 17675 17667 17642 17749 17751
+ 1 17670
= 17671 17753
refl 17668
law 17755
subst 17754 17384 17374 17389 17756
subst 17672 17673 17643 17752 17757
* 17493 1
+ 59 17712
= 17759 17760
spec 79 8509 16506
spec 17761 17077 17762
subst 17641 17668 17643 17758 17763
subst 17641 17643 17498 17666 17764
refl 17638
law 17766
subst 17640 17632 17498 17765 17767
+ 1 17635
= 17636 17769
= 17634 1
* 51 10233
+ 372 17772
* 51 17039
+ 8411 17774
= 17775 1
+ 5 17772
+ 17 17774
= 17778 25
spec 56 10233 2689
refl 17777
law 17781
subst 17779 17772 10233 17780 17782
+ 1 17774
= 17775 17784
refl 17773
law 17786
subst 17785 372 5 10328 17787
subst 17776 17777 17077 17783 17788
* 51 25
+ 8411 55
= 17790 17791
spec 10151 5 10152
spec 17792 10233 17793
subst 17771 17773 17077 17789 17794
refl 17633
law 17796
subst 17770 17631 17077 17795 17797
subst 17637 17638 17499 17768 17798
* 17494 1
+ 55 17759
= 17800 17801
spec 8489 17490 8490
spec 17802 17077 17803
subst 17496 17633 17499 17799 17804
subst 17496 17499 17421 17630 17805
* 17491 757
* 17494 17014
= 17808 17800
refl 17807
law 17810
subst 17809 757 17077 17399 17811
* 1 17014
= 17015 17813
= 888 1
+ 17490 51
+ 17493 51
= 17817 1
+ 51 8509
+ 1 17819
+ 5 442
= 17821 8112
spec 34 1 2689
spec 33 51 17823
spec 17822 8509 17824
+ 8509 51
+ 1 17826
+ 9470 51
+ 5 17828
= 17829 8
+ 9470 1
+ 1 9470
= 17831 17832
spec 15 8509 2689
spec 17833 51 17834
refl 17827
law 17836
subst 17830 17826 17819 17835 17837
+ 17493 1
+ 5 17831
= 17839 17840
spec 22 8509 16382
spec 17841 51 17842
subst 17818 17827 17820 17838 17843
subst 17818 17820 17491 17825 17844
s 17490
= 1 17817
+ 17490 0
s 17848
+ 17493 0
s 17850
= 17851 193
add0 17490
law 17853
refl 17849
law 17855
subst 17852 17848 17490 17854 17856
addS 17490 0
law 17858
subst 17818 17849 17846 17857 17859
refl 17816
law 17861
subst 17847 17816 17846 17860 17862
= 888 193
= 260 1
* 17161 1
* 16568 5
= 17867 1
+ 55 615
+ 372 17217
= 17870 1
+ 1 615
+ 5 17217
= 17873 8
spec 17393 1 17394
refl 17872
law 17876
subst 17874 615 8509 17875 17877
+ 1 17217
= 17870 17879
refl 17869
law 17881
subst 17880 55 1 10722 17882
subst 17871 17872 17490 17878 17883
* 16568 1
+ 55 3881
= 17885 17886
spec 8489 112 8490
spec 17887 1 17888
subst 17868 17869 17490 17884 17889
= 260 64
refl 280
law 17892
subst 17891 275 17161 17367 17893
subst 17865 17866 17490 17890 17894
refl 756
law 17896
subst 17864 280 17490 17895 17897
subst 17815 17846 17816 17863 17898
subst 17815 17816 17491 17845 17899
refl 758
law 17901
subst 17814 756 17491 17900 17902
subst 17489 17807 17492 17812 17903
subst 17489 17492 17421 17806 17904
refl 759
law 17906
subst 17488 758 17421 17905 17907
subst 17017 17422 17027 17487 17908
subst 17017 17027 763 17417 17909
gen 17910
gen 17911
gen 17912
gen 17913
mp 768 17013 17914
intro 17915
imp 737 15819
all 17917
imp 17918 89
all 17919
imp 17920 89
imp 204 17921
all 17922
spec 17922 1 2689
spec 92 1 2689
mp 92 17924 17925
intro 17926
imp 292 15819
all 17928
imp 17929 89
all 17930
imp 17931 89
imp 248 17932
imp 17922 17933
all 17934
imp 1624 746
all 17936
imp 17937 89
all 17938
imp 17939 89
imp 97 17940
ind 17922
* 6 112
s 17943
* 17944 1
* 308 0
s 17946
= 17945 17947
imp 17948 89
all 17949
imp 17950 89
imp 1624 17951
all 17952
spec 17938 0 2689
spec 181 1 2689
imp 97 186
imp 390 17956
all 11355
spec 125 193 2689
spec 17958 0 17959
spec 17957 1 17960
mp 1624 17961 2689
mp 97 17962 4752
mp 180 17955 17963
intro 17964
dne 17965
intro 17966
gen 17967
mp 17953 17954 17968
intro 17969
intro 17970
mp 17941 17942 17971
spec 15758 5 15759
mp 102 17973 15761
mp 248 17974 2689
mp 204 2689 17975
* 15250 17
s 17977
= 15829 17978
imp 17979 89
all 17980
imp 17981 89
imp 6667 17982
all 17983
imp 17984 89
all 17985
imp 17986 89
* 698 5
= 17988 16022
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
* 812 5
= 17995 16034
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
imp 2282 18002
imp 6486 18003
imp 15248 18004
imp 15241 18005
imp 14819 15298
imp 606 18007
all 18008
* 907 5
s 16060
= 18010 18011
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 248 18018
imp 4873 18019
imp 18009 18020
imp 15294 18021
all 18022
= 442 508
imp 18024 89
all 18025
imp 18026 89
= 59 912
imp 18028 89
all 18029
imp 18030 89
imp 686 18031
imp 606 18032
all 18033
* 940 5
* 14553 1
s 18036
= 18035 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 248 18044
imp 234 18045
imp 18034 18046
imp 18027 18047
all 18048
all 18049
spec 714 112 2689
spec 18050 17 18051
spec 18023 17 18052
spec 18006 5 18053
mp 682 18054 2689
mp 693 18055 2689
spec 92 17 2689
mp 6430 18056 18057
mp 962 18058 2689
= 7 255
imp 18060 89
all 18061
imp 18062 89
* 16165 17
s 18064
= 16193 18065
imp 18066 89
all 18067
imp 18068 89
imp 18063 18069
all 18070
imp 18071 89
all 18072
imp 18073 89
= 7 472
imp 18075 89
all 18076
imp 18077 89
* 15511 1
* 15542 17
s 18080
= 18079 18081
imp 18082 89
all 18083
imp 18084 89
imp 18078 18085
all 18086
imp 18087 89
all 18088
imp 18089 89
* 127 18065
+ 18091 17
* 16165 18092
s 18093
= 16193 18094
imp 18095 89
all 18096
imp 18097 89
imp 18063 18098
all 18099
* 17 16022
+ 18101 1
spec 18088 18102 2689
* 940 1
= 18104 5
imp 18105 89
all 18106
imp 18107 89
s 16266
* 15883 18109
* 112 18109
+ 18111 5
* 15250 18112
s 18113
= 1 18094
* 16165 1
s 18116
* 127 18117
+ 18118 1
* 16165 18119
s 18120
* 16167 18117
= 18121 18122
* 15542 1
s 18124
* 5 18125
+ 18126 1
* 15542 18127
s 18128
* 15542 5
s 18130
* 18131 18125
= 18129 18132
all 18133
spec 725 15250 2689
spec 18134 112 18135
spec 18123 5 18136
refl 18114
law 18138
subst 18115 18114 18110 18137 18139
imp 5160 89
* 16167 18065
= 16193 18142
imp 18143 89
all 18144
imp 18145 89
* 15542 254
s 18147
= 18104 18148
imp 18149 89
all 18150
imp 18151 89
* 18148 5
= 18104 18153
imp 18154 89
all 18155
imp 18156 89
imp 18152 18157
= 16117 17
imp 18159 89
all 18160
imp 18161 89
= 16117 69
imp 18163 89
all 18164
imp 18165 89
imp 18162 18166
all 18167
* 193 471
s 18169
spec 626 18170 2689
spec 18168 15883 18171
spec 18158 18109 18172
= 18079 18148
imp 18174 89
all 18175
imp 18176 89
imp 2561 18177
spec 18178 1 2689
spec 210 1 2689
spec 209 127 18180
spec 629 1 2689
spec 628 127 18182
mp 18063 18183 2689
mp 4447 18181 18184
mp 18141 18185 2689
mp 2474 18179 18186
mp 16197 18173 18187
mp 18146 2689 18188
intro 18189
* 15542 112
s 18191
* 18148 18192
= 18079 18193
imp 18194 89
all 18195
imp 18196 89
subst 3883 1 127 2689 3995
* 472 912
s 18199
* 18200 1
= 18201 5
imp 18202 89
all 18203
imp 18204 89
* 18109 15883
= 1 18142
* 16167 1
* 1 16167
= 18208 18209
spec 66 15883 2689
spec 18210 18109 18211
refl 18110
law 18213
subst 18207 18110 18206 18212 18214
* 14523 1
= 18216 18065
imp 18217 89
all 18218
imp 18219 89
= 18201 18192
imp 18221 89
all 18222
imp 18223 89
* 18192 5
= 18201 18225
imp 18226 89
all 18227
imp 18228 89
imp 18224 18229
* 1032 945
s 18231
* 18232 1
= 18233 17
imp 18234 89
all 18235
imp 18236 89
= 18233 69
imp 18238 89
all 18239
imp 18240 89
imp 18237 18241
all 18242
spec 626 14494 2689
spec 18243 18109 18244
spec 18230 15883 18245
* 14494 17
= 18247 18109
spec 18218 17 2689
mp 18248 18249 2689
intro 18250
mp 18220 18246 18251
subst 18205 18206 18110 18215 18252
subst 18197 127 1 18198 18253
mp 18146 2689 18254
intro 18255
mp 18141 18190 18256
intro 18257
dne 18258
subst 18108 18110 18114 18140 18259
intro 18260
gen 18261
mp 18100 18103 18262
intro 18263
mp 18090 2689 18264
intro 18265
gen 18266
mp 17991 2689 18267
intro 18268
dne 18269
mp 18074 2689 18270
intro 18271
gen 18272
mp 17994 18059 18273
intro 18274
dne 18275
mp 17987 2689 18276
intro 18277
gen 18278
mp 17920 17976 18279
intro 18280
dne 18281
intro 18282
intro 18283
gen 18284
mp 17935 17972 18285
mp 17923 17927 18286
intro 18287
intro 18288
gen 18289
gen 18290
mp 755 17916 18291
intro 18292
s 148
* 17 18294
+ 18295 5
* 112 18296
s 18297
= 18298 1
* 17 17
* 5 18300
* 1 18301
+ 10268 10170
+ 18302 18303
+ 51 18304
s 671
* 18306 18294
= 1 18307
= 18307 1
+ 51 10170
+ 51 10268
* 18310 18311
+ 51 10233
+ 51 9459
* 18313 18314
= 18315 1
+ 18302 10170
+ 18311 18317
* 5 17020
+ 18319 10233
+ 18314 18320
= 18321 1
+ 10268 18317
+ 51 18323
+ 9459 18320
+ 51 18325
= 18326 442
+ 18319 1
+ 9459 18328
+ 9459 1
+ 18319 18330
= 18329 18331
+ 9506 8
+ 9506 1
+ 5 18334
= 18333 18335
all 18336
spec 34 10268 2689
spec 18337 18302 18338
spec 18332 10170 18339
refl 18324
law 18341
subst 18327 18323 18304 18340 18342
+ 18314 1
+ 51 18330
= 18344 18345
spec 8114 10268 8115
spec 18346 18317 18347
subst 18322 18324 18305 18343 18348
* 51 18311
* 10170 18311
+ 18350 18351
* 51 18314
* 10233 18314
+ 18353 18354
= 18355 1
+ 18311 18351
+ 18314 18354
= 18358 18344
= 18354 1
+ 10170 18302
+ 10233 1
+ 1 10233
= 18362 18363
spec 15 10170 2689
spec 18364 18302 18365
* 10170 10268
+ 17313 18367
* 10233 51
* 10233 9459
+ 18369 18370
= 18371 1
+ 10170 18367
+ 10233 18370
= 18374 18362
= 18370 1
* 1 18300
* 5 18377
* 5 17019
* 17 18379
= 18380 1
* 64 18300
spec 10223 18300 10224
* 59 18300
* 69 17019
* 1 17019
= 18385 18386
refl 18384
law 18388
subst 18387 59 64 10271 18389
= 1 18385
spec 84 18300 10276
subst 18391 18384 18378 18392 18389
subst 18381 18384 18382 18390 18393
subst 18381 18382 18302 18383 18394
* 17 10268
* 5 18396
* 112 9459
* 17 18398
= 18399 70
= 18398 1
* 10268 17
* 9459 1
* 5 615
= 18403 18404
spec 85 17 10029
spec 18405 17 18406
* 70 17
* 148 112
= 18409 8509
spec 12313 1 12314
refl 18408
law 18412
subst 18410 70 10268 18411 18413
= 1 18409
spec 17253 1 17254
spec 9997 17 18416
subst 18415 18408 18396 18417 18413
subst 18401 18408 18402 18414 18418
subst 18401 18402 18377 18407 18419
refl 18397
law 18421
subst 18400 18396 18377 18420 18422
spec 12322 10268 12323
subst 18376 18397 18378 18423 18424
subst 18376 18378 18302 18395 18425
refl 18373
law 18427
subst 18375 18367 18302 18426 18428
+ 1 18370
= 18371 18430
spec 53 10170 2689
refl 18368
law 18433
subst 18431 17313 10170 18432 18434
subst 18372 18373 18361 18429 18435
* 10233 442
+ 18369 10236
= 18437 18438
* 17039 8
* 17039 5
+ 18441 17247
= 18440 18442
all 18443
spec 74 10170 2689
spec 18444 51 18445
spec 18439 10268 18446
subst 18360 18368 18361 18436 18447
subst 18360 18361 18317 18366 18448
refl 18357
law 18450
subst 18359 18351 18317 18449 18451
+ 1 18354
= 18355 18453
= 18353 1
* 51 10268
+ 11375 18456
* 51 9459
+ 11375 18458
= 18459 1
+ 51 18456
+ 51 18458
= 18462 442
spec 56 10268 2689
refl 18461
law 18465
subst 18463 18456 10268 18464 18466
+ 1 18458
= 18459 18468
refl 18457
law 18470
subst 18469 11375 51 11376 18471
subst 18460 18461 18311 18467 18472
* 51 442
+ 11375 55
= 18474 18475
spec 10151 51 10152
spec 18476 10268 18477
subst 18455 18457 18311 18473 18478
refl 18352
law 18480
subst 18454 18350 18311 18479 18481
subst 18356 18357 18318 18452 18482
* 18313 1
+ 55 10236
= 18484 18485
spec 8489 10170 8490
spec 18486 18311 18487
subst 18316 18352 18318 18483 18488
subst 18316 18318 18305 18349 18489
* 18310 716
* 18313 18294
= 18492 18484
= 18294 1
+ 10268 51
+ 1 9459
= 18330 18496
spec 15 10268 2689
spec 18497 51 18498
s 10268
+ 9459 51
= 1 18501
= 18501 1
+ 10268 0
s 18504
+ 9459 0
s 18506
= 18507 193
add0 10268
law 18509
refl 18505
law 18511
subst 18508 18504 10268 18510 18512
addS 10268 0
law 18514
subst 18503 18505 18500 18513 18515
refl 18495
law 18517
subst 18502 18495 18500 18516 18518
= 18294 193
refl 716
law 18521
subst 18520 70 10268 18411 18522
subst 18494 18500 18495 18519 18523
subst 18494 18495 18311 18499 18524
refl 18491
law 18526
subst 18493 716 18311 18525 18527
* 1 18294
= 18307 18529
= 18306 1
+ 10170 51
spec 18364 51 18365
s 10170
+ 10233 51
= 1 18535
= 18535 1
+ 10170 0
s 18538
+ 10233 0
s 18540
= 18541 193
add0 10170
law 18543
refl 18539
law 18545
subst 18542 18538 10170 18544 18546
addS 10170 0
law 18548
subst 18537 18539 18534 18547 18549
refl 18532
law 18551
subst 18536 18532 18534 18550 18552
= 18306 193
refl 721
law 18555
subst 18554 69 10170 12315 18556
subst 18531 18534 18532 18553 18557
subst 18531 18532 18310 18533 18558
refl 722
law 18560
subst 18530 721 18310 18559 18561
subst 18309 18491 18312 18528 18562
subst 18309 18312 18305 18490 18563
subst 18308 722 18305 18564 18561
+ 18304 51
+ 9459 10233
+ 18319 18567
+ 18568 51
= 18569 1
+ 51 18303
+ 18302 18571
+ 18319 442
+ 51 18328
= 18573 18574
* 17 17042
+ 18576 8
+ 18576 1
+ 5 18578
= 18577 18579
all 18580
spec 34 18302 2689
spec 18581 51 18582
spec 18575 18303 18583
+ 18303 51
+ 18302 18585
+ 18567 51
+ 18319 18587
= 18588 18328
= 18587 1
+ 10268 18310
+ 9459 442
= 18592 18345
spec 18337 51 18338
spec 18593 10170 18594
+ 10268 18532
+ 9459 18535
= 18597 18330
refl 18596
law 18599
subst 18598 18532 18310 18533 18600
+ 18567 1
+ 9459 18362
= 18602 18603
+ 9506 5
+ 18605 1
= 18606 18333
all 18607
spec 23 10268 2689
spec 18608 10170 18609
spec 18604 51 18610
subst 18590 18596 18591 18601 18611
subst 18590 18591 18571 18595 18612
refl 18586
law 18614
subst 18589 18585 18571 18613 18615
+ 18568 1
+ 18319 18602
= 18617 18618
+ 18576 5
+ 18620 1
= 18621 18577
all 18622
spec 23 18302 2689
spec 18623 18303 18624
spec 18619 51 18625
subst 18570 18586 18572 18616 18626
subst 18570 18572 18305 18584 18627
s 18304
= 1 18569
+ 18304 0
s 18631
+ 18568 0
s 18633
= 18634 193
add0 18304
law 18636
refl 18632
law 18638
subst 18635 18631 18304 18637 18639
addS 18304 0
law 18641
subst 18570 18632 18629 18640 18642
refl 18566
law 18644
subst 18630 18566 18629 18643 18645
= 18298 193
= 18297 1
* 1 10170
+ 18649 5
+ 1 18650
* 17 18651
* 5 10233
+ 18653 17
+ 5 18654
* 112 18655
= 18656 1
* 17 18650
+ 70 18658
* 112 18654
+ 148 18660
= 18661 1
+ 10268 18658
+ 9459 18660
= 18664 18330
= 18660 1
* 17 18649
+ 18667 69
* 112 18653
+ 18669 671
= 18670 1
+ 18302 69
+ 18319 671
= 18673 18328
refl 18672
law 18675
subst 18674 69 10170 12315 18676
+ 1 671
= 18670 18678
= 18669 1
* 17 10170
* 1 18681
* 5 17688
= 18683 59
= 17688 1
* 10170 17
spec 12322 17 12323
* 69 17
= 17694 8509
refl 18688
law 18690
subst 18689 69 10170 12315 18691
= 1 17694
* 671 1
* 112 70
= 18694 18695
spec 17253 5 17254
spec 18696 17 18697
subst 18693 18688 18681 18698 18691
subst 18685 18688 18686 18692 18699
subst 18685 18686 18301 18687 18700
refl 18682
law 18702
subst 18684 18681 18301 18701 18703
* 10268 10170
spec 18405 10170 18406
* 70 10170
* 148 10233
= 18708 17018
refl 18707
law 18710
subst 18709 70 10268 18411 18711
= 1 18708
spec 9997 10170 18416
subst 18713 18707 18667 18714 18711
subst 18680 18707 18705 18712 18715
subst 18680 18705 18682 18706 18716
subst 18680 18682 18302 18704 18717
refl 18668
law 18719
subst 18679 18667 18302 18718 18720
subst 18671 18672 18317 18677 18721
+ 18653 1
* 112 18723
+ 18669 615
= 18724 18725
spec 17220 18649 17221
spec 18726 5 18727
subst 18666 18668 18317 18722 18728
refl 18663
law 18730
subst 18665 18658 18317 18729 18731
+ 1 18660
= 18661 18733
refl 18659
law 18735
subst 18734 70 10268 18411 18736
subst 18662 18663 18323 18732 18737
spec 17220 1 17221
spec 10703 18650 18739
subst 18657 18659 18323 18738 18740
subst 18657 18323 18304 18340 18741
= 18297 615
= 18296 1
+ 18650 1
+ 18654 5
= 18746 1
+ 18649 13
+ 18653 8
+ 5 18723
= 18749 18750
* 17 17039
+ 18752 8
+ 18752 1
+ 5 18754
= 18753 18755
all 18756
spec 34 18649 2689
spec 18757 1 18758
spec 18751 5 18759
+ 18649 8
+ 18653 18
= 18762 18723
refl 18761
law 18764
subst 18763 8 13 16621 18765
+ 18654 1
+ 18653 25
= 18767 18768
+ 18752 5
+ 18770 1
= 18771 18753
all 18772
spec 23 18649 2689
spec 18773 5 18774
spec 18769 1 18775
subst 18747 18761 18748 18766 18776
subst 18747 18748 18651 18760 18777
= 18296 13
= 18295 1
* 5 18311
* 17 18314
= 18782 1
+ 5 18649
spec 15792 18649 15793
* 5 10268
+ 7088 18786
* 17 9459
+ 16435 18788
= 18789 1
+ 5 18786
+ 17 18788
= 18792 25
= 18788 1
* 64 17
spec 10223 17 10224
* 59 17
* 69 112
= 18798 8509
refl 18797
law 18800
subst 18799 59 64 10271 18801
= 1 18798
spec 84 17 10276
subst 18803 18797 18786 18804 18801
subst 18794 18797 18795 18802 18805
subst 18794 18795 18649 18796 18806
refl 18791
law 18808
subst 18793 18786 18649 18807 18809
+ 1 18788
= 18789 18811
refl 18787
law 18813
subst 18812 7088 5 16453 18814
subst 18790 18791 18784 18810 18815
spec 16460 10268 16461
subst 18783 18787 18784 18816 18817
subst 18783 18784 18650 18785 18818
= 18295 70
refl 717
law 18821
subst 18820 716 18311 18525 18822
subst 18780 18781 18650 18819 18823
refl 718
law 18825
subst 18779 717 18650 18824 18826
subst 18744 18745 18651 18778 18827
refl 719
law 18829
subst 18743 718 18651 18828 18830
subst 18648 18652 18304 18742 18831
refl 720
law 18833
subst 18647 719 18304 18832 18834
subst 18299 18629 18566 18646 18835
subst 18299 18566 18305 18628 18836
subst 18299 18305 722 18565 18837
gen 18838
gen 18839
gen 18840
mp 726 18293 18841
intro 18842
* 13855 5
* 14494 1
s 18845
= 18844 18846
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
all 18851
imp 18852 89
= 58 254
imp 18854 89
all 18855
spec 15247 193 2689
spec 446 1 2689
mp 446 18857 18858
imp 858 186
imp 4305 18860
spec 17958 17 17959
spec 18861 112 18862
+ 193 5
= 18864 17
spec 735 5 2689
+ 6 17
= 18867 1
+ 51 13
+ 168 5
= 1 18870
= 18870 1
+ 3140 5
= 18873 1
+ 51 18
= 18875 442
refl 8112
law 18877
subst 18876 8 13 16621 18878
+ 3140 1
+ 51 25
= 18880 18881
spec 8114 5 8115
spec 18882 1 18883
subst 18874 8112 18869 18879 18884
= 18870 13
= 168 1
+ 5 51
spec 15792 51 15793
+ 17 51
= 1 18890
= 18890 1
s 6851
s 2742
= 18894 193
refl 18893
law 18896
subst 18895 6851 5 7083 18897
addS 5 0
law 18899
subst 18892 18893 6 18898 18900
refl 18888
law 18902
subst 18891 18888 6 18901 18903
subst 18887 18888 2977 18889 18904
refl 7
law 18906
subst 18886 6 2977 18905 18907
subst 18872 8111 18869 18885 18908
subst 18871 7 18869 18909 18907
+ 442 5
spec 8114 1 8115
spec 8113 5 18912
= 18867 42
= 6 1
+ 1 51
spec 15 1 2689
spec 14 51 18917
= 1 18888
= 18888 1
+ 1 0
s 18921
= 18893 193
add0 1
law 18924
refl 18922
law 18926
subst 18923 18921 1 18925 18927
addS 1 0
law 18929
subst 18920 18922 193 18928 18930
refl 18916
law 18932
subst 18919 18916 193 18931 18933
subst 18915 18916 442 18918 18934
refl 18864
law 18936
subst 18914 193 442 18935 18937
subst 18868 18911 18869 18913 18938
subst 18868 18869 7 18910 18939
subst 18868 7 17 2689 18940
mp 18865 18866 18941
intro 18942
mp 737 18863 18943
mp 1321 18944 2689
mp 2282 18859 18945
* 15393 5
s 18216
= 18947 18948
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
* 13855 1
* 13854 13854
* 13854 18957
s 18958
= 18956 18959
imp 18960 89
all 18961
= 442 13854
imp 18963 89
all 18964
imp 18965 89
spec 669 694 2689
spec 13370 254 13371
mp 13360 18968 13373
mp 15294 18969 2689
mp 18966 18967 18970
* 255 912
s 18972
* 18973 5
s 18201
= 18974 18975
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
* 252 17
* 252 15392
* 18983 18984
+ 18985 5
* 15393 18986
= 18987 18948
imp 18988 89
all 18989
imp 18990 89
* 275 13854
* 13136 18992
+ 18993 1
spec 18980 18994 2689
* 13855 18994
* 14494 18993
s 18997
= 18996 18998
spec 18989 18993 2689
= 18987 1
* 13855 18993
+ 19002 18956
* 15393 18985
+ 19004 18947
= 19005 1
+ 19002 18959
* 15392 15392
* 15392 19008
s 19009
+ 19004 19010
= 19011 1
* 811 18993
s 19013
+ 19002 19014
* 14407 18985
s 19016
+ 19004 19017
= 19018 1
+ 13855 811
* 19020 18993
s 19021
+ 15393 14407
* 19023 18985
s 19024
* 1 18985
s 19026
= 19025 19027
= 1 14523
= 14523 1
+ 275 168
* 19031 471
s 19032
+ 252 275
* 19034 508
s 19035
= 19036 1
+ 13854 811
s 19038
= 1 19023
+ 15393 1
+ 15392 1
s 19042
= 19041 19043
spec 11 13854 2689
spec 19044 811 19045
refl 19020
law 19047
subst 19040 19020 19039 19046 19048
= 19036 193
* 19034 1
+ 263 280
= 19051 19052
+ 255 5
* 19054 1
+ 7222 59
= 19055 19056
all 19057
spec 80 275 2689
spec 19058 168 19059
spec 19053 471 19060
refl 19033
law 19062
subst 19050 19032 19038 19061 19063
subst 19037 19039 19020 19049 19064
s 8444
= 14523 19066
s 1852
= 1 19034
addS 275 17
law 19070
refl 19031
law 19072
subst 19069 19031 19068 19071 19073
= 255 193
+ 252 112
= 1 19076
refl 1852
law 19078
subst 19077 1852 127 2689 19079
refl 252
law 19081
subst 19075 127 1852 19080 19082
subst 16589 19068 19031 19074 19083
refl 14494
law 19085
subst 19067 252 19031 19084 19086
subst 19030 19033 19020 19065 19087
subst 19029 14494 19020 19088 19086
refl 19022
law 19090
subst 19028 19020 14494 19089 19091
+ 19002 19013
s 19093
+ 19004 19016
s 19095
= 19096 193
= 1 19024
* 19023 1
* 15393 1
* 14407 1
+ 19100 19101
= 19099 19102
+ 18973 5
* 19104 1
* 18973 1
+ 19106 59
= 19105 19107
all 19108
spec 80 13855 2689
spec 19109 811 19110
spec 19103 18993 19111
refl 19021
law 19113
subst 19098 19021 19093 19112 19114
refl 19094
law 19116
subst 19097 19093 19021 19115 19117
addS 19002 19013
law 19119
subst 19019 19094 19022 19118 19120
subst 19019 19022 18998 19092 19121
+ 19004 193
= 19011 19123
= 1 19016
= 19016 1
* 168 13136
* 471 18992
* 19127 19128
* 508 18984
* 1 19130
= 19131 19009
* 275 18983
= 1 19133
= 19133 1
* 275 391
* 252 13593
= 19137 263
refl 19136
law 19139
subst 19138 391 471 2689 19140
+ 18653 9459
+ 10170 19142
+ 5 19143
= 1 19137
= 19137 1
+ 5 10170
* 17161 19147
* 16568 17022
= 19149 1
+ 19147 19142
+ 17022 1
+ 17 18362
= 19152 19153
spec 16341 10170 16342
spec 19154 19142 19155
* 51 19147
* 112 19147
+ 19157 19158
* 51 17022
* 127 17022
+ 19160 19161
= 19162 1
+ 19147 19158
+ 17022 19161
= 19165 19152
= 19161 1
+ 9459 18653
+ 1 9506
= 18334 19169
spec 15 9459 2689
spec 19170 18653 19171
* 112 10170
+ 148 19173
* 127 10233
+ 146 19175
= 19176 1
+ 9459 19173
+ 9506 19175
= 19179 18334
= 19175 1
* 5 671
* 17 3791
= 19183 70
refl 19182
law 19185
subst 19184 671 10233 17395 19186
* 9459 17
* 9506 1
* 17 3881
= 19189 19190
spec 9998 112 9999
spec 19191 17 19192
* 148 17
* 146 112
= 19195 8509
refl 19194
law 19197
subst 19196 148 9459 17727 19198
= 1 19195
* 146 1
* 127 70
= 19201 19202
spec 9959 5 9960
spec 19203 17 19204
subst 19200 19194 19173 19205 19198
subst 19181 19194 19188 19199 19206
subst 19181 19188 19182 19193 19207
subst 19181 19182 18653 19187 19208
refl 19178
law 19210
subst 19180 19173 18653 19209 19211
+ 1 19175
= 19176 19213
refl 19174
law 19215
subst 19214 148 9459 17727 19216
subst 19177 19178 19168 19212 19217
* 127 25
+ 146 3881
= 19219 19220
* 254 8
+ 9955 10032
= 19222 19223
all 19224
spec 74 112 2689
spec 19225 5 19226
spec 19221 10170 19227
subst 19167 19174 19168 19218 19228
subst 19167 19168 19142 19172 19229
refl 19164
law 19231
subst 19166 19158 19142 19230 19232
+ 1 19161
= 19162 19234
= 19160 1
* 51 10170
+ 372 19237
+ 8411 17772
= 19239 1
+ 5 19237
+ 17 17772
= 19242 25
spec 56 10170 2689
refl 19241
law 19245
subst 19243 19237 10170 19244 19246
+ 1 17772
= 19239 19248
refl 19238
law 19250
subst 19249 372 5 10328 19251
subst 19240 19241 19147 19247 19252
spec 17792 10170 17793
subst 19236 19238 19147 19253 19254
refl 19159
law 19256
subst 19235 19157 19147 19255 19257
subst 19163 19164 19151 19233 19258
spec 17887 19147 17888
subst 19150 19159 19151 19259 19260
subst 19150 19151 19144 19156 19261
* 17161 391
* 16568 13593
= 19264 17885
= 13593 1
* 3140 5
* 17161 17
= 19268 1
+ 372 69
+ 8411 671
= 19271 1
+ 5 69
+ 17 671
= 19274 25
refl 19273
law 19276
subst 19275 69 10170 12315 19277
= 19271 18678
refl 19270
law 19280
subst 19279 372 5 10328 19281
subst 19272 19273 19147 19278 19282
= 17866 17869
spec 8489 17 8490
spec 19284 5 19285
subst 19269 19270 19147 19283 19286
= 13593 10268
= 275 1
spec 14930 51 14931
= 1 17350
= 17350 1
= 17354 193
refl 18894
law 19294
subst 19293 2742 17 2990 19295
addS 17 0
law 19297
subst 19292 18894 168 19296 19298
refl 18890
law 19300
subst 19291 18890 168 19299 19301
subst 19289 18890 3140 19290 19302
refl 391
law 19304
subst 19288 168 3140 19303 19305
subst 19266 19267 19147 19287 19306
refl 19263
law 19308
subst 19265 391 19147 19307 19309
* 1 13593
= 19137 19311
subst 19312 275 17161 17367 19140
subst 19146 19263 19148 19310 19313
subst 19146 19148 19144 19262 19314
subst 19145 19136 19144 19315 19140
+ 5 9459
* 3140 19317
+ 17 9506
* 17161 19319
= 19320 1
+ 10170 18653
+ 19317 19322
+ 10233 18752
+ 19319 19324
= 19325 1
+ 9459 19322
+ 5 19327
+ 9506 19324
+ 17 19329
= 19330 25
= 19329 1
+ 10170 19168
+ 9506 18752
+ 10233 19334
= 19335 18362
refl 19333
law 19337
subst 19336 19168 19142 19172 19338
+ 9506 18362
+ 10233 18334
= 19340 19341
+ 9461 8
+ 9461 1
+ 5 19344
= 19343 19345
all 19346
spec 34 9459 2689
spec 19347 10170 19348
spec 19342 18653 19349
subst 19332 19333 19143 19339 19350
refl 19328
law 19352
subst 19331 19327 19143 19351 19353
+ 19319 1
+ 17 18334
= 19355 19356
spec 16341 9459 16342
spec 19357 19322 19358
subst 19326 19328 19144 19354 19359
* 51 19317
* 17 19317
+ 19361 19362
* 51 19319
* 112 19319
+ 19364 19365
= 19366 1
+ 19317 19362
+ 19319 19365
= 19369 19355
= 19365 1
+ 69 18788
* 112 9506
+ 671 19373
= 19374 1
+ 10170 18788
+ 10233 19373
= 19377 18362
= 19373 1
* 10170 112
spec 12322 112 12323
* 671 127
= 19382 10074
refl 18798
law 19384
subst 19383 69 10170 12315 19385
= 1 19382
spec 18696 112 18697
subst 19387 18798 18788 19388 19385
subst 19379 18798 19380 19386 19389
subst 19379 19380 18653 19381 19390
refl 19376
law 19392
subst 19378 18788 18653 19391 19393
+ 1 19373
= 19374 19395
refl 19372
law 19397
subst 19396 69 10170 12315 19398
subst 19375 19376 19322 19394 19399
* 112 25
+ 671 615
= 19401 19402
spec 17220 5 17221
spec 19403 9459 19404
subst 19371 19372 19322 19400 19405
refl 19368
law 19407
subst 19370 19362 19322 19406 19408
+ 1 19365
= 19366 19410
= 19364 1
+ 372 18458
* 51 9506
+ 8411 19414
= 19415 1
+ 5 18458
+ 17 19414
= 19418 25
spec 56 9459 2689
refl 19417
law 19421
subst 19419 18458 9459 19420 19422
+ 1 19414
= 19415 19424
refl 19413
law 19426
subst 19425 372 5 10328 19427
subst 19416 19417 19317 19423 19428
spec 17792 9459 17793
subst 19412 19413 19317 19429 19430
refl 19363
law 19432
subst 19411 19361 19317 19431 19433
subst 19367 19368 19323 19409 19434
spec 19284 19317 19285
subst 19321 19363 19323 19435 19436
subst 19321 19323 19144 19360 19437
* 3140 13136
* 17161 18983
= 19440 17866
= 18983 1
* 17161 5
* 16568 17
= 19444 1
+ 372 148
+ 8411 146
= 19447 1
+ 5 148
+ 17 146
= 19450 25
refl 19449
law 19452
subst 19451 148 9459 17727 19453
+ 1 146
= 19447 19455
refl 19446
law 19457
subst 19456 372 5 10328 19458
subst 19448 19449 19317 19454 19459
spec 17887 5 17888
subst 19445 19446 19317 19460 19461
= 18983 10268
refl 13136
law 19464
subst 19463 275 17161 17367 19465
subst 19442 19443 19317 19462 19466
refl 19439
law 19468
subst 19441 13136 19317 19467 19469
* 1 18983
= 19133 19471
refl 19127
law 19473
subst 19472 168 3140 19303 19474
subst 19135 19439 19318 19470 19475
subst 19135 19318 19144 19438 19476
subst 19135 19144 19136 19316 19477
subst 19135 19136 13854 19141 19478
subst 19134 19127 13854 19479 19474
* 15392 1
= 19481 19009
= 1 19130
= 19130 1
* 471 275
* 19485 13854
* 508 252
* 19487 15392
* 1 15392
= 19488 19489
spec 8445 275 8446
refl 19486
law 19492
subst 19490 19485 13854 19491 19493
= 1 19488
* 19487 1
* 508 263
= 19496 19497
spec 10442 275 10443
spec 19498 13854 19499
subst 19495 19486 19128 19500 19493
subst 19484 19486 18957 19494 19501
refl 19128
law 19503
subst 19483 19128 18957 19502 19504
refl 18958
law 19506
subst 19482 18957 19128 19505 19507
subst 19132 13854 19127 19480 19508
* 18983 1
* 14407 19510
* 19133 8443
= 19511 19512
* 14453 59
* 260 10553
= 19514 19515
all 19516
* 8384 59
* 516 70
= 19518 19519
all 19520
all 19521
spec 677 168 2689
spec 19522 471 19523
spec 19517 13136 19524
spec 19513 18992 19525
subst 19126 19129 18958 19509 19526
refl 19013
law 19528
subst 19125 19013 18958 19527 19529
refl 19007
law 19531
subst 19124 18958 19013 19530 19532
subst 19012 19015 18998 19122 19533
+ 19004 1
= 19005 19535
refl 19003
law 19537
subst 19536 18956 18959 2689 19538
subst 19006 19007 18998 19534 19539
+ 18985 1
* 15393 19541
+ 19004 19100
= 19542 19543
* 18973 8
+ 18974 19106
= 19545 19546
all 19547
spec 74 13855 2689
spec 19548 18993 19549
spec 19544 1 19550
subst 19001 19003 18998 19540 19551
mp 18999 19000 19552
intro 19553
mp 18991 18995 19554
intro 19555
mp 18982 2689 19556
intro 19557
gen 19558
mp 18962 18971 19559
intro 19560
dne 19561
mp 18955 2689 19562
intro 19563
gen 19564
mp 18856 18946 19565
intro 19566
dne 19567
mp 18853 2689 19568
intro 19569
gen 19570
mp 247 2689 19571
intro 19572
dne 19573
intro 19574
intro 19575
intro 19576
intro 19577
gen 19578
gen 19579
gen 19580
gen 19581
mp 715 18843 19582
intro 19583
* 3791 69
= 19585 1
* 112 83
* 112 69
* 127 19588
= 19589 1
* 112 10222
* 146 148
= 1 19592
spec 19203 70 19204
refl 673
law 19595
subst 19593 673 19591 19594 19596
= 19589 3881
= 19588 1
* 17 148
= 1 19600
= 19600 1
= 19600 70
refl 10222
law 19604
subst 19603 70 10268 18411 19605
subst 19602 18786 18649 18807 19606
subst 19601 10222 18649 19607 19605
* 17 64
= 19173 1
* 1 69
= 19182 59
refl 19611
law 19613
subst 19612 69 10170 12315 19614
* 10268 5
spec 18405 5 18406
* 70 5
= 19194 10268
refl 19618
law 19620
subst 19619 70 10268 18411 19621
= 1 19194
spec 9997 5 18416
subst 19623 19618 19609 19624 19621
subst 19610 19618 19616 19622 19625
subst 19610 19616 19611 19617 19626
subst 19610 19611 18649 19615 19627
= 19588 615
refl 83
law 19630
subst 19629 59 64 10271 19631
subst 19599 19609 18649 19628 19632
subst 19599 18649 10222 19608 19633
refl 19587
law 19635
subst 19598 83 10222 19634 19636
subst 19590 19591 673 19597 19637
spec 17703 59 17704
subst 19586 19587 673 19638 19639
gen 19640
gen 19641
gen 19642
gen 19643
mp 678 19584 19644
intro 19645
spec 660 1 2689
mp 606 19647 2689
* 17 18300
s 19649
= 543 19650
imp 19651 89
all 19652
imp 19653 89
s 59
* 6 19655
= 19656 664
spec 19652 19655 2689
s 64
* 193 19659
* 1 1
* 1 19661
s 19662
= 19660 19663
subst 3793 5 193 2689 3879
* 6 5
s 19666
* 14092 19667
= 19668 1
+ 19661 19662
+ 19661 19670
+ 19661 19671
+ 1 19672
+ 1 19673
+ 1 19674
+ 51 19675
+ 51 19676
* 193 193
* 193 19678
s 19679
* 6 6
* 6 19681
s 19682
= 1 19683
= 19683 1
+ 19676 51
+ 662 663
+ 662 19687
+ 662 19688
+ 5 19689
+ 5 19690
+ 5 19691
+ 51 19692
+ 19693 51
= 19694 1
+ 19675 51
+ 51 19696
+ 19692 51
+ 51 19698
= 19699 442
= 19698 1
+ 51 19674
+ 1 19702
spec 17822 19674 17824
+ 19674 51
+ 1 19705
+ 19691 51
+ 5 19707
= 19708 8
= 19707 1
+ 51 19673
+ 1 19711
spec 17822 19673 17824
+ 19673 51
+ 1 19714
+ 19690 51
+ 5 19716
= 19717 8
= 19716 1
+ 51 19672
+ 1 19720
spec 17822 19672 17824
+ 19672 51
+ 1 19723
+ 19689 51
+ 5 19725
= 19726 8
= 19725 1
+ 51 19671
+ 19661 19729
+ 662 442
+ 662 1
+ 51 19732
= 19731 19733
+ 18300 8
+ 18300 1
+ 5 19736
= 19735 19737
all 19738
spec 34 19661 2689
spec 19739 51 19740
spec 19734 19671 19741
+ 19671 51
+ 19661 19743
+ 19688 51
+ 662 19745
= 19746 19732
= 19745 1
+ 51 19670
+ 19661 19749
spec 19734 19670 19741
+ 19670 51
+ 19661 19752
+ 19687 51
+ 662 19754
= 19755 19732
= 19754 1
+ 51 19662
+ 19661 19758
spec 19734 19662 19741
+ 19662 51
+ 19661 19761
+ 663 51
+ 662 19763
= 19764 19732
+ 663 1
+ 1 663
= 19766 19767
spec 15 19662 2689
spec 19768 51 19769
refl 19762
law 19771
subst 19765 19761 19758 19770 19772
+ 19687 1
+ 662 19766
= 19774 19775
+ 18300 5
+ 19777 1
= 19778 19735
all 19779
spec 23 19661 2689
spec 19780 19662 19781
spec 19776 51 19782
subst 19757 19762 19759 19773 19783
subst 19757 19759 19749 19760 19784
refl 19753
law 19786
subst 19756 19752 19749 19785 19787
+ 19688 1
+ 662 19774
= 19789 19790
spec 19780 19670 19781
spec 19791 51 19792
subst 19748 19753 19750 19788 19793
subst 19748 19750 19729 19751 19794
refl 19744
law 19796
subst 19747 19743 19729 19795 19797
+ 19689 1
+ 662 19789
= 19799 19800
spec 19780 19671 19781
spec 19801 51 19802
subst 19728 19744 19730 19798 19803
subst 19728 19730 19720 19742 19804
refl 19724
law 19806
subst 19727 19723 19720 19805 19807
+ 19690 1
+ 5 19799
= 19809 19810
spec 22 19672 16382
spec 19811 51 19812
subst 19719 19724 19721 19808 19813
subst 19719 19721 19711 19722 19814
refl 19715
law 19816
subst 19718 19714 19711 19815 19817
+ 19691 1
+ 5 19809
= 19819 19820
spec 22 19673 16382
spec 19821 51 19822
subst 19710 19715 19712 19818 19823
subst 19710 19712 19702 19713 19824
refl 19706
law 19826
subst 19709 19705 19702 19825 19827
+ 19692 1
+ 5 19819
= 19829 19830
spec 22 19674 16382
spec 19831 51 19832
subst 19701 19706 19703 19828 19833
subst 19701 19703 19676 19704 19834
refl 19697
law 19836
subst 19700 19696 19676 19835 19837
+ 19693 1
+ 51 19829
= 19839 19840
spec 8114 19675 8115
spec 19841 51 19842
subst 19695 19697 19677 19838 19843
s 19676
= 1 19694
+ 19676 0
s 19847
+ 19693 0
s 19849
= 19850 193
add0 19676
law 19852
refl 19848
law 19854
subst 19851 19847 19676 19853 19855
addS 19676 0
law 19857
subst 19695 19848 19845 19856 19858
refl 19686
law 19860
subst 19846 19686 19845 19859 19861
= 19683 193
= 19682 1
+ 1 19661
+ 1 19865
+ 51 19866
* 442 19867
+ 5 662
+ 5 19869
+ 51 19870
* 2977 19871
= 19872 1
+ 1 19671
+ 19867 19874
+ 5 19688
+ 19871 19876
= 19877 1
+ 19866 19874
+ 51 19879
+ 19870 19876
+ 51 19881
= 19882 442
= 19881 1
+ 19865 19874
+ 1 19885
+ 19869 19876
+ 5 19887
= 19888 8
= 19887 1
+ 19661 19874
+ 1 19891
+ 662 19876
+ 5 19893
= 19894 8
+ 662 8
+ 5 19732
= 19896 19897
spec 19739 1 19740
spec 19898 19671 19899
refl 19892
law 19901
subst 19895 19891 19673 19900 19902
+ 19869 1
= 19904 19897
spec 22 19661 16382
spec 19905 19874 19906
subst 19890 19892 19674 19903 19907
refl 19886
law 19909
subst 19889 19885 19674 19908 19910
+ 19870 1
+ 5 19904
= 19912 19913
spec 22 19865 16382
spec 19914 19874 19915
subst 19884 19886 19675 19911 19916
refl 19880
law 19918
subst 19883 19879 19675 19917 19919
+ 19871 1
+ 51 19912
= 19921 19922
spec 8114 19866 8115
spec 19923 19874 19924
subst 19878 19880 19676 19920 19925
* 51 19867
* 1 19867
+ 19927 19928
* 51 19871
* 5 19871
+ 19930 19931
= 19932 1
+ 19867 19928
+ 19871 19931
= 19935 19921
= 19931 1
* 1 19866
+ 52 19938
* 5 19870
+ 7088 19940
= 19941 1
+ 1 19938
+ 5 19940
= 19944 8
= 19940 1
* 1 19865
+ 19661 19947
* 5 19869
+ 662 19949
= 19950 19732
* 5 8
+ 662 59
= 19952 19953
spec 73 1 16481
spec 19954 19661 19955
refl 19948
law 19957
subst 19951 19947 19670 19956 19958
spec 19954 19865 19955
subst 19946 19948 19671 19959 19960
refl 19943
law 19962
subst 19945 19938 19671 19961 19963
+ 1 19940
= 19941 19965
refl 19939
law 19967
subst 19966 52 1 7091 19968
subst 19942 19943 19874 19964 19969
spec 16495 19866 16496
subst 19937 19939 19874 19970 19971
refl 19934
law 19973
subst 19936 19928 19874 19972 19974
+ 1 19931
= 19932 19976
= 19930 1
* 51 19866
+ 11375 19979
* 51 19870
+ 11375 19981
= 19982 1
+ 51 19979
+ 51 19981
= 19985 442
= 19981 1
* 51 19865
+ 55 19988
* 51 19869
+ 372 19990
= 19991 1
+ 1 19988
+ 5 19990
= 19994 8
= 19990 1
* 51 19661
+ 55 19997
* 51 662
+ 372 19999
= 20000 1
+ 1 19997
+ 5 19999
= 20003 8
spec 56 19661 2689
refl 20002
law 20006
subst 20004 19997 19661 20005 20007
+ 1 19999
= 20000 20009
refl 19998
law 20011
subst 20010 55 1 10722 20012
subst 20001 20002 19865 20008 20013
spec 10151 1 10152
spec 10150 19661 20015
subst 19996 19998 19865 20014 20016
refl 19993
law 20018
subst 19995 19988 19865 20017 20019
+ 1 19990
= 19991 20021
refl 19989
law 20023
subst 20022 55 1 10722 20024
subst 19992 19993 19866 20020 20025
spec 10150 19865 20015
subst 19987 19989 19866 20026 20027
refl 19984
law 20029
subst 19986 19979 19866 20028 20030
+ 1 19981
= 19982 20032
refl 19980
law 20034
subst 20033 11375 51 11376 20035
subst 19983 19984 19867 20031 20036
spec 18476 19866 18477
subst 19978 19980 19867 20037 20038
refl 19929
law 20040
subst 19977 19927 19867 20039 20041
subst 19933 19934 19875 19975 20042
spec 8489 1 8490
spec 8488 19867 20044
subst 19873 19929 19875 20043 20045
subst 19873 19875 19676 19926 20046
* 442 19678
* 2977 19681
= 20049 8486
= 19681 1
* 442 442
* 2977 2977
= 20053 1
+ 442 19865
spec 8113 19865 18912
* 1 442
+ 18474 20057
* 51 2977
* 5 2977
+ 20059 20060
= 20061 1
+ 442 20057
+ 2977 20060
= 20064 8111
= 20060 1
+ 52 19661
+ 7088 662
+ 1 662
= 20068 20069
refl 20067
law 20071
subst 20070 52 1 7091 20072
spec 16495 1 16496
subst 20066 20067 19865 20073 20074
refl 20063
law 20076
subst 20065 20057 19865 20075 20077
+ 1 20060
= 20061 20079
= 20059 1
+ 11375 372
= 20082 1
+ 51 55
+ 51 372
= 20085 442
refl 20084
law 20087
subst 20086 55 1 10722 20088
+ 1 372
= 20082 20090
refl 18475
law 20092
subst 20091 11375 51 11376 20093
subst 20083 20084 442 20089 20094
spec 18476 1 18477
subst 20081 18475 442 20095 20096
refl 20058
law 20098
subst 20080 18474 442 20097 20099
subst 20062 20063 20055 20078 20100
spec 8488 442 20044
subst 20054 20058 20055 20101 20102
subst 20054 20055 19867 20056 20103
* 442 193
* 2977 6
= 20106 8486
refl 20105
law 20108
subst 20107 193 442 18935 20109
* 1 6
= 19681 20111
refl 19678
law 20113
subst 20112 193 442 18935 20114
subst 20051 20105 20052 20110 20115
subst 20051 20052 19867 20104 20116
refl 20048
law 20118
subst 20050 19678 19867 20117 20119
* 1 19681
= 19682 20121
refl 19679
law 20123
subst 20122 193 442 18935 20124
subst 19864 20048 19868 20120 20125
subst 19864 19868 19676 20047 20126
refl 19680
law 20128
subst 19863 19679 19676 20127 20129
subst 19685 19845 19686 19862 20130
subst 19685 19686 19677 19844 20131
subst 19684 19680 19677 20132 20129
+ 51 442
+ 51 19865
* 20134 20135
+ 51 2977
+ 51 19869
* 20137 20138
= 20139 1
+ 1 19874
+ 51 20141
+ 20135 20142
+ 5 19876
+ 51 20144
+ 20138 20145
= 20146 1
+ 19865 20142
+ 51 20148
+ 19869 20145
+ 51 20150
= 20151 442
= 20150 1
+ 19661 20142
+ 1 20154
+ 662 20145
+ 5 20156
= 20157 8
= 20156 1
+ 19661 20141
+ 51 20160
+ 662 20144
+ 51 20162
= 20163 442
= 20162 1
spec 19898 19874 19899
subst 20165 19892 19674 19903 20166
refl 20161
law 20168
subst 20164 20160 19674 20167 20169
spec 19734 20141 19741
subst 20159 20161 19702 20170 20171
refl 20155
law 20173
subst 20158 20154 19702 20172 20174
spec 19905 20142 19906
subst 20153 20155 19703 20175 20176
subst 20153 19703 19676 19704 20177
refl 20149
law 20179
subst 20152 20148 19676 20178 20180
+ 20138 1
+ 51 19904
= 20182 20183
spec 8114 19865 8115
spec 20184 20142 20185
subst 20147 20149 19677 20181 20186
* 51 20135
* 442 20135
+ 20188 20189
* 51 20138
* 2977 20138
+ 20191 20192
= 20193 1
+ 20135 20189
+ 20138 20192
= 20196 20182
= 20192 1
+ 1 19670
+ 20135 20199
+ 5 19687
+ 20138 20201
= 20202 1
+ 19865 20199
+ 51 20204
+ 19869 20201
+ 51 20206
= 20207 442
= 20206 1
+ 19661 20199
+ 1 20210
+ 662 20201
+ 5 20212
= 20213 8
spec 19898 19670 19899
refl 20211
law 20216
subst 20214 20210 19874 20215 20217
spec 19905 20199 19906
subst 20209 20211 20141 20218 20219
refl 20205
law 20221
subst 20208 20204 20141 20220 20222
spec 20184 20199 20185
subst 20203 20205 20142 20223 20224
* 1 20135
+ 20188 20226
* 5 20138
+ 20191 20228
= 20229 1
+ 20135 20226
+ 20138 20228
= 20232 20182
= 20228 1
+ 52 19947
+ 7088 19949
= 20236 1
+ 1 19947
+ 5 19949
= 20239 8
refl 20238
law 20241
subst 20240 19947 19670 19956 20242
+ 1 19949
= 20236 20244
refl 20235
law 20246
subst 20245 52 1 7091 20247
subst 20237 20238 20199 20243 20248
spec 16495 19865 16496
subst 20234 20235 20199 20249 20250
refl 20231
law 20252
subst 20233 20226 20199 20251 20253
+ 1 20228
= 20229 20255
= 20191 1
+ 11375 19988
+ 11375 19990
= 20259 1
+ 51 19988
+ 51 19990
= 20262 442
refl 20261
law 20264
subst 20263 19988 19865 20017 20265
= 20259 20021
refl 20258
law 20268
subst 20267 11375 51 11376 20269
subst 20260 20261 20135 20266 20270
spec 18476 19865 18477
subst 20257 20258 20135 20271 20272
refl 20227
law 20274
subst 20256 20188 20135 20273 20275
subst 20230 20231 20200 20254 20276
spec 8488 20135 20044
subst 20198 20227 20200 20277 20278
subst 20198 20200 20142 20225 20279
refl 20195
law 20281
subst 20197 20189 20142 20280 20282
+ 1 20192
= 20193 20284
refl 20190
law 20286
subst 20285 20188 20135 20273 20287
subst 20194 20195 20143 20283 20288
* 20137 1
+ 55 8486
= 20290 20291
spec 8489 442 8490
spec 20292 20135 20293
subst 20140 20190 20143 20289 20294
subst 20140 20143 19677 20187 20295
* 193 1
s 20297
* 20134 20298
* 20137 19667
= 20300 20290
= 19667 1
+ 19865 51
+ 19869 51
= 20304 1
+ 51 19661
+ 1 20306
spec 17822 19661 17824
+ 19661 51
+ 1 20309
+ 662 51
+ 5 20311
= 20312 8
= 19732 20069
spec 15 19661 2689
spec 20314 51 20315
refl 20310
law 20317
subst 20313 20309 20306 20316 20318
spec 19905 51 19906
subst 20305 20310 20307 20319 20320
subst 20305 20307 20135 20308 20321
s 19865
= 1 20304
+ 19865 0
s 20325
+ 19869 0
s 20327
= 20328 193
add0 19865
law 20330
refl 20326
law 20332
subst 20329 20325 19865 20331 20333
addS 19865 0
law 20335
subst 20305 20326 20323 20334 20336
refl 20303
law 20338
subst 20324 20303 20323 20337 20339
= 19667 193
= 19666 1
* 442 1
* 2977 5
= 20344 1
+ 55 19661
+ 372 662
= 20347 20069
refl 20346
law 20349
subst 20348 55 1 10722 20350
spec 8488 1 20044
subst 20345 20346 19865 20351 20352
= 19666 64
refl 20297
law 20355
subst 20354 193 442 18935 20356
subst 20342 20343 19865 20353 20357
refl 20298
law 20359
subst 20341 20297 19865 20358 20360
subst 20302 20323 20303 20340 20361
subst 20302 20303 20135 20322 20362
refl 20299
law 20364
subst 20301 20298 20135 20363 20365
* 1 19667
= 19668 20367
s 193
= 14092 1
+ 442 51
+ 2977 51
= 20372 1
+ 51 18916
+ 51 18888
= 20375 442
refl 20374
law 20377
subst 20376 18916 442 18918 20378
spec 8113 51 18912
subst 20373 20374 20134 20379 20380
s 442
= 1 20372
+ 442 0
s 20384
+ 2977 0
s 20386
= 20387 193
add0 442
law 20389
refl 20385
law 20391
subst 20388 20384 442 20390 20392
addS 442 0
law 20394
subst 20373 20385 20382 20393 20395
refl 20371
law 20397
subst 20383 20371 20382 20396 20398
= 14092 193
refl 20369
law 20401
subst 20400 193 442 18935 20402
subst 20370 20382 20371 20399 20403
subst 20370 20371 20134 20381 20404
* 20369 20298
refl 20406
law 20407
subst 20368 20369 20134 20405 20408
subst 19669 20299 20136 20366 20409
subst 19669 20136 19677 20296 20410
subst 19669 19677 19680 20133 20411
subst 19664 193 5 19665 20412
mp 19657 19658 20413
intro 20414
mp 19654 2689 20415
intro 20416
gen 20417
mp 196 19648 20418
intro 20419
dne 20420
intro 20421
gen 20422
mp 670 19646 20423
intro 20424
spec 12231 1 12232
mp 606 20426 2689
mp 4746 20427 4788
intro 20428
mp 192 4800 20429
intro 20430
gen 20431
mp 661 20425 20432
intro 20433
imp 5719 645
imp 606 20435
all 20436
imp 20437 649
imp 20438 89
imp 20439 89
imp 606 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 657 20445
all 20446
imp 4719 645
imp 606 20448
all 20449
imp 20450 200
imp 20451 89
imp 20452 89
imp 606 20453
imp 20454 89
imp 20455 89
all 20456
imp 20457 89
ind 657
= 59 168
imp 20460 89
all 20461
imp 20462 89
imp 4719 20463
imp 606 20464
all 20465
imp 102 89
imp 20466 20467
imp 20468 89
imp 20469 89
imp 446 20470
imp 20471 89
spec 20456 193 2689
mp 446 2689 18858
= 442 0
imp 20475 89
all 20476
imp 20477 89
spec 181 0 2689
imp 108 606
imp 602 20480
all 20481
spec 125 51 2689
spec 20482 1 20483
spec 20481 0 20484
mp 606 20485 2689
mp 4719 20486 2689
mp 20478 20479 20487
intro 20488
dne 20489
intro 20490
intro 20491
gen 20492
mp 20466 2689 20493
mp 102 20494 15761
intro 20495
mp 20469 20474 20496
intro 20497
mp 20472 20473 20498
intro 20499
mp 20458 20459 20500
= 8 252
imp 20502 89
all 20503
imp 20504 89
imp 20505 645
imp 606 20506
all 20507
imp 858 89
imp 20508 20509
imp 20510 89
imp 20511 89
imp 606 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
* 5 168
= 442 20518
imp 20519 89
all 20520
imp 20521 89
* 17 275
= 59 20523
imp 20524 89
all 20525
imp 20526 89
imp 5719 20527
imp 606 20528
all 20529
= 113 20518
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
imp 20530 20535
imp 20536 89
imp 20537 89
imp 20522 20538
imp 20539 89
spec 20515 20111 2689
= 442 168
imp 20542 89
all 20543
imp 20544 89
spec 613 1 2689
spec 612 6 20546
mp 606 20547 2689
spec 446 5 2689
mp 20545 20548 20549
mp 20522 2689 20550
= 1 168
imp 20552 89
= 70 112
imp 20554 89
all 20555
imp 20556 89
= 70 148
imp 20558 89
all 20559
imp 20560 89
imp 20557 20561
spec 626 1 2689
spec 625 5 20563
spec 20562 168 20564
imp 686 730
imp 606 20566
spec 20567 1 2689
mp 606 20568 2689
spec 628 17 18182
spec 209 168 18180
mp 5719 20571 2689
mp 20553 20572 2689
mp 292 20570 20573
mp 641 20569 20574
mp 645 20565 20575
mp 20527 2689 20576
intro 20577
= 64 20518
spec 20525 5 2689
= 10268 20523
subst 3883 1 168 2689 3995
* 1 275
= 280 20583
spec 66 168 2689
spec 20584 5 20585
subst 20581 168 1 20582 20586
mp 20579 20580 20587
intro 20588
mp 20527 2689 20589
intro 20590
mp 20553 20578 20591
intro 20592
dne 20593
intro 20594
intro 20595
gen 20596
mp 20530 2689 20597
= 8 20518
imp 20599 89
all 20600
imp 20601 89
spec 14923 1 14924
spec 15922 20111 20603
mp 121 20604 2689
spec 636 1 2689
spec 635 6 20606
mp 20545 20607 20549
mp 20602 20605 20608
mp 20534 20598 20609
intro 20610
mp 20537 20551 20611
intro 20612
mp 20540 20541 20613
intro 20614
intro 20615
mp 121 2689 2689
intro 20617
intro 20618
mp 650 2689 20619
intro 20620
dne 20621
mp 121 20616 20622
intro 20623
mp 648 2689 2689
intro 20625
intro 20626
mp 650 2689 20627
intro 20628
dne 20629
mp 648 20624 20630
intro 20631
mp 651 2689 2689
intro 20633
intro 20634
mp 653 2689 20635
intro 20636
dne 20637
mp 651 20632 20638
intro 20639
mp 653 2689 15093
intro 20641
dne 20642
mp 606 20640 20643
intro 20644
mp 654 20645 2689
mp 20517 2689 20646
intro 20647
gen 20648
mp 656 2689 20649
intro 20650
dne 20651
intro 20652
gen 20653
mp 20447 20501 20654
gen 20655
mp 659 20434 20656
intro 20657
+ 16435 1
= 20659 69
imp 20660 89
all 20661
imp 20662 89
= 25 16435
imp 20664 89
all 20665
imp 20666 89
= 113 17206
imp 20668 89
all 20669
imp 20670 89
+ 17206 1
= 20672 5
imp 20673 89
all 20674
imp 20675 89
imp 20676 121
imp 20671 20677
spec 15923 7088 15924
spec 20678 59 20679
= 5 7088
imp 3843 121
spec 110 5 2689
spec 20682 7088 20683
= 1 16435
refl 7088
law 20686
subst 20685 7088 5 16453 20687
mp 20681 20684 20688
mp 20667 20680 20689
= 20672 148
imp 20691 89
all 20692
imp 20693 89
imp 606 20694
imp 6430 20695
= 147 17217
imp 20697 89
all 20698
imp 20699 89
imp 108 20700
imp 6486 20701
all 20702
+ 8431 1
= 20704 148
imp 20705 89
all 20706
imp 20707 89
imp 108 20708
imp 2619 20709
all 20710
all 20711
spec 157 5 2689
spec 20712 5 20713
spec 20703 51 20714
spec 20696 1 20715
mp 6823 20716 15122
mp 606 20717 2689
mp 20663 20690 20718
intro 20719
gen 20720
gen 20721
mp 637 20658 20722
intro 20723
+ 18890 1
= 20725 18888
imp 20726 89
all 20727
imp 20728 89
= 8562 18
imp 20730 89
all 20731
imp 20732 89
imp 20733 2681
all 20734
spec 166 5 2689
spec 20735 1 20736
spec 164 51 20737
= 169 18888
imp 20739 89
all 20740
imp 20741 89
= 20725 168
imp 20743 89
all 20744
imp 20745 89
+ 17350 1
= 20747 275
imp 20748 89
all 20749
imp 20750 89
= 20747 5
imp 20752 89
all 20753
imp 20754 89
imp 11353 20755
imp 20751 20756
+ 16590 1
= 20758 17
imp 20759 89
all 20760
imp 20761 89
= 20758 5
imp 20763 89
all 20764
imp 20765 89
imp 108 20766
imp 20762 20767
all 20768
spec 125 18888 2689
spec 20769 6 20770
spec 20757 18916 20771
= 18888 6
imp 18892 20755
spec 110 18888 2689
spec 20774 6 20775
refl 6
law 20777
subst 20552 6 2977 18905 20778
subst 18892 2977 6 20779 18889
mp 20773 20776 20780
mp 20746 20772 20781
= 7 18888
imp 20783 89
all 20784
imp 20785 89
= 414 168
imp 20787 89
all 20788
imp 20789 89
imp 186 11353
imp 20790 20791
spec 11358 193 11359
spec 20792 18916 20793
mp 173 20794 2689
= 193 18916
imp 18915 186
spec 110 193 2689
spec 20797 18916 20798
subst 18919 18916 442 18918 18933
subst 18915 442 18916 20800 18935
mp 20796 20799 20801
mp 20786 20795 20802
mp 20742 20782 20803
mp 20729 20738 20804
intro 20805
gen 20806
gen 20807
mp 630 20724 20808
intro 20809
= 3881 671
imp 20811 89
all 20812
imp 20813 89
* 112 64
= 20815 69
spec 20812 64 2689
* 127 10170
= 20818 1
* 615 5
* 17217 17
= 20821 10268
refl 20820
law 20823
subst 20822 615 17 2689 20824
= 1 20821
spec 9959 1 9960
spec 17252 5 20827
subst 20826 20820 20815 20828 20824
subst 20819 20820 69 20825 20829
mp 20816 20817 20830
intro 20831
mp 20814 2689 20832
intro 20833
gen 20834
mp 618 2689 20835
intro 20836
dne 20837
intro 20838
gen 20839
gen 20840
gen 20841
mp 627 20810 20842
intro 20843
+ 11375 1
= 20845 69
imp 20846 89
all 20847
imp 20848 89
= 442 11375
imp 20850 89
all 20851
imp 20852 89
= 20845 5
imp 20854 89
all 20855
imp 20856 89
imp 20857 606
imp 20853 20858
spec 20482 11375 20483
spec 20859 59 20860
= 51 11375
= 51 1
imp 20863 606
spec 110 51 2689
spec 20864 11375 20865
= 1 11375
refl 11375
law 20868
subst 20867 11375 51 11376 20869
mp 20862 20866 20870
mp 20853 20861 20871
= 20845 148
imp 20873 89
all 20874
imp 20875 89
imp 606 20876
imp 792 20877
= 15980 17217
imp 20879 89
all 20880
imp 20881 89
imp 108 20882
imp 682 20883
all 20884
spec 15995 5 15996
spec 20885 51 20886
spec 20878 1 20887
mp 602 20888 2689
mp 606 20889 2689
mp 20849 20872 20890
intro 20891
intro 20892
gen 20893
gen 20894
mp 614 20844 20895
intro 20896
= 51 379
imp 20898 89
all 20899
imp 20900 89
imp 20901 89
imp 377 20902
imp 20903 89
= 51 314
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 312 20909
imp 20910 89
= 51 402
imp 20912 89
all 20913
imp 20914 89
imp 20915 89
imp 400 20916
imp 20917 89
imp 20911 20918
imp 390 20919
all 20920
all 20921
imp 20904 89
imp 20922 20923
imp 20924 89
imp 20925 89
imp 20904 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
spec 596 51 2689
s 11375
= 371 20933
imp 20934 89
all 20935
imp 20936 89
* 1 20933
+ 20938 51
= 51 20939
imp 20940 89
all 20941
imp 20942 89
imp 20943 89
imp 20937 20944
imp 20945 89
* 168 51
s 20947
= 7 20948
imp 20949 89
all 20950
imp 20951 89
* 1 20948
+ 20953 5
= 51 20954
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 20952 20959
imp 20960 89
* 394 51
s 20962
= 393 20963
imp 20964 89
all 20965
imp 20966 89
* 1 20963
+ 20968 391
= 51 20969
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 20967 20974
imp 20975 89
imp 20961 20976
imp 390 20977
all 20978
all 20979
imp 20946 89
imp 20980 20981
imp 20982 89
imp 20983 89
imp 20946 20984
imp 20985 89
spec 20929 51 2689
+ 370 0
= 20988 20933
spec 20935 0 2689
= 20988 1
+ 51 51
= 1 20933
= 20933 1
= 1 20992
= 20992 1
+ 51 0
s 20997
= 20998 193
refl 20998
law 21000
subst 20999 20997 51 6675 21001
addS 51 0
law 21003
subst 20996 20998 370 21002 21004
refl 20992
law 21006
subst 20995 20992 370 21005 21007
= 20933 193
refl 20933
law 21010
subst 21009 11375 51 11376 21011
subst 20994 370 20992 21008 21012
subst 20993 20933 20992 21013 21011
+ 20992 0
add0 20992
law 21016
= 20988 18921
refl 20988
law 21019
subst 21018 370 20992 21008 21020
subst 20991 21015 20992 21017 21021
subst 20991 20992 20933 21014 21022
mp 20989 20990 21023
intro 21024
mp 20937 2689 21025
* 0 20933
+ 21027 51
= 51 21028
spec 20941 0 2689
= 1 21028
= 21028 1
+ 0 51
spec 3 51 2689
= 21028 18916
= 21027 1
* 0 20992
spec 49 20992 2689
= 21027 48
refl 21027
law 21040
subst 21039 20933 20992 21013 21041
subst 21036 21037 0 21038 21042
refl 21028
law 21044
subst 21035 21027 0 21043 21045
subst 21032 21033 51 21034 21046
subst 21031 21028 51 21047 21045
mp 21029 21030 21048
intro 21049
mp 20943 21026 21050
intro 21051
mp 20946 2689 21052
mp 20980 2689 15171
mp 20946 21054 21052
intro 21055
mp 20983 21053 21056
intro 21057
mp 20986 20987 21058
intro 21059
mp 20931 20932 21060
intro 21061
mp 598 20897 21062
intro 21063
imp 204 89
spec 250 1 2689
spec 249 5 21066
mp 21065 21067 2689
mp 186 2689 21068
intro 21069
dne 21070
intro 21071
gen 21072
gen 21073
mp 586 21064 21074
intro 21075
= 253 13319
imp 21077 89
all 21078
imp 21079 89
+ 13324 127
= 17 21081
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
imp 21080 21086
imp 21087 89
imp 21088 89
imp 13317 21089
imp 21090 89
imp 21091 89
imp 386 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 13344 104
imp 21100 21101
all 21102
all 21103
imp 581 21104
all 21105
imp 438 104
imp 1686 21107
all 21108
all 21109
ind 581
spec 440 5 2689
mp 1686 21112 2689
subst 3843 51 1 13305 21113
intro 21114
intro 21115
gen 21116
gen 21117
mp 21110 21111 21118
= 17 280
imp 21120 89
imp 1156 21121
imp 21122 89
imp 21123 89
all 21124
= 414 13510
imp 21126 89
all 21127
imp 21128 89
+ 13515 112
= 17 21130
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
imp 21129 21135
imp 21136 89
imp 21137 89
imp 13505 21138
imp 21139 89
imp 21140 89
imp 386 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
= 5 263
imp 21150 89
imp 11707 21151
imp 21152 89
imp 21153 89
all 21154
imp 21155 89
imp 21149 21156
spec 552 17 2689
spec 21157 5 21158
mp 21100 21159 2689
= 17 263
imp 21161 89
imp 11707 21162
imp 21163 89
imp 21164 89
all 21165
= 253 13510
imp 21167 89
all 21168
imp 21169 89
+ 13515 127
= 17 21171
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
imp 21170 21176
imp 21177 89
imp 21178 89
imp 13505 21179
imp 21180 89
imp 21181 89
imp 386 21182
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
imp 21187 89
all 21188
imp 21189 89
imp 13575 89
imp 13622 21191
imp 21192 89
imp 21193 89
imp 386 21194
imp 21195 89
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
= 5 7222
imp 21203 89
imp 7130 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21202 21209
spec 552 112 2689
spec 21210 5 21211
mp 21190 21212 2689
= 8384 1
mp 21161 2689 2689
intro 21215
intro 21216
mp 21163 2689 21217
intro 21218
dne 21219
subst 5781 17 263 21220 5783
= 8384 7222
imp 7130 3843
imp 1794 21223
imp 3842 104
imp 1382 21225
all 21226
spec 21227 5 2689
spec 21224 1 21228
= 112 260
imp 21230 89
imp 1818 21231
intro 3139
intro 21233
mp 21232 2689 21234
intro 21235
dne 21236
mp 1818 21229 21237
mp 11707 2689 2689
intro 21239
intro 21240
mp 21163 2689 21241
intro 21242
dne 21243
mp 11707 21238 21244
refl 260
law 21246
subst 21222 5 1 21245 21247
subst 21214 263 17 21221 21248
mp 21230 2689 2689
intro 21250
intro 21251
mp 21232 2689 21252
intro 21253
dne 21254
subst 12282 260 17 21249 21255
mp 5758 2689 21256
intro 21257
gen 21258
mp 21166 21213 21259
intro 21260
dne 21261
mp 37 2689 21262
intro 21263
gen 21264
mp 21125 21160 21265
intro 21266
dne 21267
intro 21268
intro 21269
gen 21270
gen 21271
intro 21272
gen 21273
mp 21106 21119 21274
mp 582 21076 21275
intro 21276
imp 21125 89
= 112 263
imp 21279 89
imp 11707 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
s 8384
= 7 21286
imp 21287 89
all 21288
imp 21289 89
* 1 21286
+ 21291 5
= 112 21292
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 21290 21297
imp 21298 89
imp 21299 89
all 21300
imp 13690 89
all 21302
imp 21303 89
all 21304
spec 469 5 2689
spec 21305 1 21306
spec 467 112 21307
= 127 7222
imp 21309 89
imp 7130 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
spec 21313 1 2689
= 127 379
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
imp 377 21321
imp 21322 89
= 471 314
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 312 21328
imp 21329 89
= 471 402
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
imp 400 21335
imp 21336 89
imp 21330 21337
imp 1126 21338
all 21339
all 21340
= 169 1131
imp 21342 89
all 21343
imp 21344 89
+ 1136 17
= 127 21346
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 21345 21351
imp 21352 89
imp 21353 89
imp 21341 21354
imp 21355 89
imp 21356 89
imp 21323 21357
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
spec 11705 17 2689
= 371 13757
imp 21364 89
all 21365
imp 21366 89
+ 13762 51
= 112 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21367 21373
imp 21374 89
* 394 127
s 21376
= 393 21377
imp 21378 89
all 21379
imp 21380 89
* 1 21377
+ 21382 391
= 254 21383
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
imp 21381 21388
imp 21389 89
imp 969 21390
imp 512 21391
all 21392
all 21393
imp 21394 21300
imp 21395 89
imp 21396 89
imp 21375 21397
imp 21398 89
spec 21360 5 2689
mp 21375 2689 2689
* 4597 254
s 21402
= 13869 21403
imp 21404 89
all 21405
imp 21406 89
* 1 21403
+ 21408 13136
= 471 21409
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
imp 21407 21414
imp 21415 89
imp 14492 21416
imp 5553 21417
* 394 471
s 21419
= 393 21420
imp 21421 89
all 21422
imp 21423 89
* 1 21420
+ 21425 391
= 508 21426
imp 21427 89
all 21428
imp 21429 89
imp 21430 89
imp 21424 21431
imp 21432 89
imp 825 21433
imp 13579 21434
all 21435
spec 21436 5 2689
spec 21418 1 21437
= 2384 1032
imp 21439 89
all 21440
imp 21441 89
imp 3204 11353
imp 5520 21443
spec 11358 471 11359
spec 21444 472 21445
mp 512 21446 2689
spec 102 471 2689
mp 21442 21447 21448
mp 13314 21438 21449
mp 969 21450 2689
intro 21451
intro 21452
gen 21453
gen 21454
mp 21394 2689 21455
mp 21299 21456 2689
intro 21457
mp 21396 21401 21458
intro 21459
mp 21399 21400 21460
intro 21461
mp 21362 21363 21462
intro 21463
mp 11707 2689 21464
+ 517 1
* 1949 17
s 21467
= 21466 21468
imp 21469 89
all 21470
imp 21471 89
* 1 21468
+ 21473 516
= 112 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21472 21479
imp 21480 89
= 253 21468
imp 21482 89
all 21483
imp 21484 89
+ 21473 127
= 112 21486
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
imp 21485 21491
imp 21492 89
* 5022 112
s 21494
= 1056 21495
imp 21496 89
all 21497
imp 21498 89
* 1 21495
+ 21500 254
= 127 21501
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
imp 21499 21506
imp 21507 89
= 7 21495
imp 21509 89
all 21510
imp 21511 89
+ 21500 5
= 127 21513
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
imp 21512 21518
imp 21519 89
imp 21520 12282
imp 21508 21521
* 5382 127
s 21523
= 169 21524
imp 21525 89
all 21526
imp 21527 89
* 1 21524
+ 21529 17
= 254 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 21528 21535
imp 21536 89
= 7 21524
imp 21538 89
all 21539
imp 21540 89
+ 21529 5
= 254 21542
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
imp 21541 21547
imp 21548 89
imp 21549 104
imp 21537 21550
all 21551
imp 14492 104
imp 14480 21553
all 21554
all 21555
= 508 343
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
imp 341 21561
imp 21562 89
= 508 355
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 354 21568
imp 21569 89
imp 21570 104
imp 21563 21571
all 21572
all 21573
all 21574
spec 368 17 2689
spec 21575 5 21576
spec 21556 252 21577
spec 21552 112 21578
spec 21522 263 21579
mp 21493 21580 2689
= 1056 255
imp 21582 89
all 21583
imp 21584 89
= 3794 472
imp 21586 89
all 21587
imp 21588 89
s 8387
= 7 21590
imp 21591 89
all 21592
imp 21593 89
* 1 21590
+ 21595 5
= 127 21596
imp 21597 89
all 21598
imp 21599 89
imp 21600 89
imp 21594 21601
imp 21602 89
+ 1131 1
= 21604 21495
imp 21605 89
all 21606
imp 21607 89
+ 21500 1130
= 127 21609
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
imp 21608 21614
imp 21615 89
imp 21603 21616
imp 21589 21617
imp 13314 21391
all 21619
spec 21620 127 2689
spec 21618 1 21621
spec 92 252 2689
mp 21585 21622 21623
mp 21299 21624 2689
mp 21481 21581 21625
mp 21279 21465 21626
intro 21627
mp 21282 21316 21628
intro 21629
mp 21315 2689 21630
intro 21631
gen 21632
mp 21301 21308 21633
intro 21634
dne 21635
intro 21636
mp 495 2689 2689
intro 21638
intro 21639
mp 497 2689 21640
intro 21641
dne 21642
mp 495 21637 21643
intro 21644
mp 479 2689 2689
intro 21646
intro 21647
mp 497 2689 21648
intro 21649
dne 21650
mp 479 21645 21651
intro 21652
mp 498 2689 2689
intro 21654
intro 21655
mp 500 2689 21656
intro 21657
dne 21658
mp 498 21653 21659
intro 21660
mp 500 2689 14383
intro 21662
dne 21663
mp 386 21661 21664
intro 21665
mp 501 21666 2689
mp 21285 2689 21667
intro 21668
gen 21669
mp 503 2689 21670
intro 21671
dne 21672
mp 21278 2689 21673
intro 21674
gen 21675
mp 506 2689 21676
intro 21677
dne 21678
intro 21679
gen 21680
gen 21681
mp 553 21277 21682
intro 21683
imp 330 89
all 21685
+ 769 5
= 21687 17
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
imp 354 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
* 193 5
spec 458 21698 2689
spec 21697 17 21699
imp 362 89
all 21701
imp 21702 89
spec 21701 1 2689
= 21687 254
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
imp 354 21709
imp 21710 89
imp 21711 362
* 695 1
+ 21713 5
= 21714 471
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 13539 21719
imp 21720 89
imp 21721 13548
all 21722
= 323 508
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
imp 312 21728
imp 21729 89
= 508 314
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
imp 312 21735
imp 21736 89
imp 21730 21737
all 21738
all 21739
spec 463 112 2689
spec 21740 17 21741
spec 21723 5 21742
spec 21712 1 21743
mp 330 21744 2689
mp 321 21704 21745
intro 21746
mp 21703 2689 21747
intro 21748
gen 21749
mp 21686 21700 21750
intro 21751
dne 21752
gen 21753
gen 21754
gen 21755
mp 470 21684 21756
intro 21757
mp 312 2689 2689
intro 21759
intro 21760
mp 329 2689 21761
intro 21762
dne 21763
mp 312 2689 21764
mp 327 2689 2689
intro 21766
intro 21767
mp 329 2689 21768
intro 21769
dne 21770
spec 345 1 2689
+ 15869 17
= 21773 42
= 769 342
spec 66 308 2689
spec 21775 1 21776
refl 323
law 21778
subst 21774 322 313 21777 21779
= 1 21773
subst 21781 323 127 2689 21779
subst 3790 323 314 21780 21782
mp 315 21772 21783
intro 21784
mp 347 2689 21785
intro 21786
gen 21787
mp 326 21771 21788
intro 21789
dne 21790
mp 318 21765 21791
intro 21792
intro 21793
gen 21794
gen 21795
gen 21796
gen 21797
mp 464 21758 21798
intro 21799
= 293 168
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
imp 292 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
imp 457 21810
all 21811
= 7 168
imp 21813 89
all 21814
imp 21815 89
+ 543 5
= 21817 0
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
imp 21816 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
ind 457
+ 58 0
= 21829 0
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
imp 446 21834
imp 21835 89
spec 21825 0 2689
* 193 0
+ 21838 0
= 21839 0
spec 21831 0 2689
* 6 0
+ 21842 0
= 21843 1
mul0 193
law 21845
add0 21838
law 21847
subst 21844 21838 0 21846 21848
mp 21840 21841 21849
intro 21850
mp 21833 20474 21851
intro 21852
mp 21836 21837 21853
intro 21854
mp 21827 21828 21855
+ 263 5
= 21857 275
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 6667 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
mp 451 2689 2689
intro 21868
intro 21869
mp 453 2689 21870
intro 21871
dne 21872
+ 7222 5
= 21874 252
imp 21875 89
all 21876
imp 21877 89
imp 21878 89
imp 18063 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
= 6 275
imp 21885 89
= 5644 252
imp 21887 89
all 21888
imp 21889 89
+ 263 168
= 21891 275
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
imp 21890 21896
imp 21897 89
spec 21882 6 2689
imp 18887 89
imp 21900 5714
imp 11353 21901
spec 210 6 2689
spec 21902 275 21903
mp 15128 21904 2689
mp 21886 21905 2689
mp 21890 2689 21906
+ 280 6
= 21908 168
spec 21893 1 2689
+ 260 168
= 21911 1
s 293
+ 260 17
s 21914
= 21915 193
refl 21913
law 21917
subst 21916 293 17 2689 21918
addS 280 5
law 21920
subst 21912 21913 168 21919 21921
mp 21909 21910 21922
intro 21923
mp 21895 21907 21924
intro 21925
mp 21898 21899 21926
intro 21927
mp 21884 2689 21928
intro 21929
+ 263 0
= 21931 275
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
imp 13364 21936
imp 21937 89
spec 21882 0 2689
spec 446 112 2689
mp 13364 2689 21940
* 275 193
+ 21942 0
= 21943 168
spec 21933 193 2689
* 252 6
+ 21946 0
= 21947 1
+ 280 275
+ 260 252
= 21950 1
+ 64 1
+ 64 168
= 21952 21953
= 1 252
subst 20552 6 275 2689 20778
refl 275
law 21957
subst 21955 275 6 21956 21958
+ 58 6
refl 21960
law 21961
subst 21954 6 275 21959 21962
subst 21951 21908 168 21922 21963
mulS 275 1
law 21965
add0 21942
law 21967
subst 21948 21942 21949 21966 21968
subst 21948 21949 168 21964 21969
mp 21944 21945 21970
intro 21971
mp 21935 21941 21972
intro 21973
mp 21938 21939 21974
intro 21975
mp 21884 2689 21976
intro 21977
mp 21886 21930 21978
intro 21979
dne 21980
mp 21884 2689 21981
intro 21982
gen 21983
mp 450 21873 21984
intro 21985
dne 21986
intro 21987
mp 292 2689 2689
intro 21989
intro 21990
mp 453 2689 21991
intro 21992
dne 21993
mp 292 21988 21994
mp 21867 2689 21995
intro 21996
gen 21997
mp 456 2689 21998
intro 21999
dne 22000
intro 22001
gen 22002
mp 21812 21856 22003
gen 22004
mp 459 21800 22005
intro 22006
imp 97 446
spec 175 0 2689
spec 22008 1 22009
mp 97 22010 4752
gen 22011
mp 447 22007 22012
intro 22013
= 17 51
= 253 13757
imp 22016 89
all 22017
imp 22018 89
+ 13762 127
= 112 22020
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
imp 22019 22025
imp 22026 89
imp 13770 4110
imp 22027 22028
= 169 13720
imp 22030 89
all 22031
imp 22032 89
+ 13725 17
= 127 22034
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
imp 22033 22039
imp 22040 89
= 7 13720
imp 22042 89
all 22043
imp 22044 89
+ 13725 5
= 127 22046
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
imp 22045 22051
imp 22052 89
imp 22053 104
imp 22041 22054
all 22055
= 471 343
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
imp 341 22061
imp 22062 89
= 471 355
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
imp 354 22068
imp 22069 89
imp 22070 104
imp 22063 22071
all 22072
all 22073
all 22074
spec 368 5 2689
spec 22075 1 22076
spec 366 0 22077
spec 22056 17 22078
spec 22029 51 22079
mp 426 22080 2689
mp 386 22081 2689
intro 22082
mp 426 2689 2689
intro 22084
intro 22085
mp 428 2689 22086
intro 22087
dne 22088
mp 426 22083 22089
intro 22090
mp 413 2689 2689
intro 22092
intro 22093
mp 428 2689 22094
intro 22095
dne 22096
mp 413 22091 22097
intro 22098
mp 429 2689 2689
intro 22100
intro 22101
mp 431 2689 22102
intro 22103
dne 22104
mp 429 22099 22105
intro 22106
mp 431 2689 14383
intro 22108
dne 22109
mp 386 22107 22110
intro 22111
mp 432 22112 2689
mp 22015 2689 22113
intro 22114
gen 22115
mp 434 2689 22116
intro 22117
dne 22118
mp 2692 2689 22119
intro 22120
gen 22121
mp 437 2689 22122
intro 22123
dne 22124
intro 22125
gen 22126
mp 441 22014 22127
intro 22128
+ 769 17
= 22130 254
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
imp 341 22135
imp 22136 89
+ 16021 112
= 22138 471
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 15850 22143
imp 22144 89
= 7 15215
imp 22146 89
all 22147
imp 22148 89
+ 16021 5
= 22150 471
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
imp 22149 22155
imp 22156 89
imp 22157 3843
imp 22145 22158
+ 16033 17
= 22160 508
imp 22161 89
all 22162
imp 22163 89
imp 22164 89
imp 15254 22165
imp 22166 89
= 7 15250
imp 22168 89
all 22169
imp 22170 89
+ 16033 5
= 22172 508
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
imp 22171 22177
imp 22178 89
imp 22179 104
imp 22167 22180
all 22181
= 281 912
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
imp 279 22187
imp 22188 89
= 293 912
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 292 22194
imp 22195 89
imp 22196 104
imp 22189 22197
all 22198
all 22199
spec 305 127 2689
spec 22200 307 22201
spec 22182 5 22202
spec 22159 1 22203
+ 15220 5
= 471 22205
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 22149 22210
imp 22211 89
imp 22212 22157
+ 16055 5
= 22214 508
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
imp 816 22219
imp 22220 89
imp 825 22221
all 22222
= 912 314
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
imp 312 22228
imp 22229 89
= 323 912
imp 22231 89
all 22232
imp 22233 89
imp 22234 89
imp 312 22235
imp 22236 89
imp 22230 22237
all 22238
all 22239
spec 334 127 2689
spec 22240 112 22241
spec 22223 17 22242
spec 22213 5 22243
mp 350 22244 2689
mp 22137 22204 22245
spec 22213 1 22243
mp 362 22247 2689
mp 21711 22246 22248
intro 22249
intro 22250
gen 22251
gen 22252
gen 22253
gen 22254
gen 22255
mp 369 22129 22256
intro 22257
mp 320 2689 21761
intro 22259
dne 22260
mp 312 2689 22261
spec 22132 1 2689
= 21773 1
subst 22264 314 127 15791 21780
mp 324 22263 22265
intro 22266
mp 22134 2689 22267
intro 22268
gen 22269
mp 317 15784 22270
intro 22271
dne 22272
mp 327 22262 22273
intro 22274
intro 22275
gen 22276
gen 22277
gen 22278
gen 22279
mp 335 22258 22280
intro 22281
imp 265 89
all 22283
= 261 21914
= 13165 4427
imp 22286 12222
spec 13173 17 13174
spec 22287 260 22288
+ 8384 127
= 22290 1
+ 7222 112
+ 8384 112
= 22292 22293
imp 641 3843
imp 121 22295
spec 214 5 2689
spec 22296 1 22297
= 414 255
imp 22299 89
all 22300
imp 22301 89
+ 516 112
= 22303 471
+ 7222 127
= 22305 471
imp 22306 204
imp 22304 22307
imp 5261 22308
+ 1130 127
= 22310 508
+ 9203 254
= 22312 508
imp 22313 204
imp 22311 22314
imp 5392 22315
all 22316
= 3794 1232
imp 22318 89
all 22319
imp 22320 89
+ 1636 254
= 22322 912
+ 8644 17
= 22324 912
imp 22325 204
imp 22323 22326
imp 22321 22327
all 22328
all 22329
+ 1233 112
= 22331 945
* 1232 1
+ 22333 17
= 22334 945
imp 22335 204
imp 22332 22336
imp 6318 22337
all 22338
all 22339
all 22340
= 261 1046
= 264 1046
imp 22343 204
imp 22342 22344
imp 259 22345
all 22346
all 22347
all 22348
all 22349
spec 273 254 2689
spec 22350 127 22351
spec 22341 17 22352
spec 22330 112 22353
spec 22317 1 22354
spec 22309 5 22355
mp 22302 22356 2689
mp 265 22357 2689
mp 262 22358 2689
mp 108 22298 22359
= 22290 471
= 22292 471
imp 22362 641
imp 22361 22363
imp 5933 22364
+ 1130 254
= 22366 508
+ 9203 127
= 22368 508
imp 22369 204
imp 22367 22370
imp 6060 22371
all 22372
+ 1636 471
= 22374 912
imp 22375 22326
imp 6190 22376
all 22377
all 22378
spec 22341 112 22352
spec 22379 17 22380
spec 22373 5 22381
spec 22365 1 22382
mp 259 22383 2689
mp 262 22384 2689
mp 265 22385 2689
mp 204 22360 22386
subst 3793 5 1 22387 3879
subst 3883 1 5 22388 3995
refl 21914
law 22390
subst 22294 5 1 22389 22391
= 1 22303
refl 264
law 22394
subst 22393 264 254 2689 22395
subst 13035 264 21914 22392 22396
subst 22291 254 21914 22397 2689
mp 22285 22289 22398
mp 5758 2689 22399
intro 22400
gen 22401
mp 22284 2689 22402
intro 22403
dne 22404
mp 37 2689 22405
intro 22406
gen 22407
mp 284 2689 22408
intro 22409
dne 22410
intro 22411
mp 297 2689 2689
intro 22413
intro 22414
mp 299 2689 22415
intro 22416
dne 22417
mp 297 22412 22418
intro 22419
mp 299 2689 21991
intro 22421
dne 22422
mp 292 22420 22423
intro 22424
mp 300 22425 2689
intro 22426
mp 285 2689 2689
intro 22428
intro 22429
mp 287 2689 22430
intro 22431
dne 22432
mp 285 22427 22433
intro 22434
mp 279 2689 2689
intro 22436
intro 22437
mp 287 2689 22438
intro 22439
dne 22440
mp 279 22435 22441
intro 22442
mp 288 22443 2689
intro 22444
intro 22445
gen 22446
gen 22447
gen 22448
gen 22449
mp 306 22282 22450
intro 22451
s 22290
+ 22453 1
= 22454 22290
imp 22455 89
all 22456
imp 22457 89
spec 181 261 2689
+ 22303 1
= 22460 22290
imp 22461 89
all 22462
imp 22463 89
= 22454 22303
imp 22465 89
all 22466
imp 22467 89
+ 8387 254
s 22469
+ 22470 1
+ 8383 127
= 22471 22472
imp 22473 89
all 22474
imp 22475 89
+ 22472 1
= 22477 5
imp 22478 89
all 22479
imp 22480 89
= 22471 5
imp 22482 89
all 22483
imp 22484 89
imp 22481 22485
imp 22476 22486
* 1032 127
+ 22488 471
s 22489
+ 22490 1
= 22491 17
imp 22492 89
all 22493
imp 22494 89
= 22491 5
imp 22496 89
all 22497
imp 22498 89
imp 108 22499
imp 22495 22500
all 22501
s 261
spec 125 22503 2689
spec 22502 264 22504
spec 22487 261 22505
+ 8384 255
+ 22507 1
= 22508 22303
imp 22509 89
all 22510
imp 22511 89
= 22454 22507
imp 22513 89
all 22514
imp 22515 89
+ 8387 472
= 22471 22517
imp 22518 89
all 22519
imp 22520 89
+ 22517 1
= 22522 5
imp 22523 89
all 22524
imp 22525 89
imp 22526 22485
imp 22521 22527
spec 22502 21950 22504
spec 22528 264 22529
+ 8384 252
+ 22531 1
= 22532 22507
imp 22533 89
all 22534
imp 22535 89
= 22454 22531
imp 22537 89
all 22538
imp 22539 89
+ 8387 255
= 22471 22541
imp 22542 89
all 22543
imp 22544 89
+ 22541 1
= 22546 5
imp 22547 89
all 22548
imp 22549 89
imp 22550 22485
imp 22545 22551
+ 260 275
spec 22502 22553 22504
spec 22552 21950 22554
= 22503 22553
= 22453 1
imp 22557 22485
spec 110 22503 2689
spec 22558 22553 22559
= 1 22531
addS 260 112
law 22562
refl 22553
law 22564
subst 22561 22553 22503 22563 22565
mp 22556 22560 22566
mp 22540 22555 22567
+ 8384 1
= 22569 8384
imp 22570 89
all 22571
imp 22572 89
+ 8387 1
= 22574 8387
imp 22575 89
all 22576
imp 22577 89
+ 8387 5
= 22546 22579
imp 22580 89
all 22581
imp 22582 89
imp 5774 22583
imp 22578 22584
+ 22488 1
= 22586 22488
imp 22587 89
all 22588
imp 22589 89
+ 22488 17
+ 22591 1
+ 22488 5
= 22592 22593
imp 22594 89
all 22595
imp 22596 89
imp 108 22597
imp 22590 22598
all 22599
+ 14245 1
= 22601 112
imp 22602 89
all 22603
imp 22604 89
+ 14245 17
+ 22606 1
= 22607 135
imp 22608 89
all 22609
imp 22610 89
imp 108 22611
imp 22605 22612
all 22613
all 22614
spec 144 260 2689
spec 22615 260 22616
spec 22600 275 22617
spec 22585 252 22618
spec 92 260 2689
mp 22573 22619 22620
mp 259 22621 2689
mp 22536 22568 22622
mp 22516 22530 22623
+ 516 1
= 22625 22303
imp 22626 89
all 22627
imp 22628 89
= 22508 516
imp 22630 89
all 22631
imp 22632 89
= 22522 8383
imp 22634 89
all 22635
imp 22636 89
+ 8383 1
= 22638 5
imp 22639 89
all 22640
imp 22641 89
imp 22642 22526
imp 22637 22643
+ 22488 1032
+ 22645 1
= 22646 17
imp 22647 89
all 22648
imp 22649 89
= 22646 5
imp 22651 89
all 22652
imp 22653 89
imp 108 22654
imp 22650 22655
all 22656
spec 125 21950 2689
spec 22657 263 22658
spec 22644 264 22659
* 255 168
+ 22661 1
= 22662 516
imp 22663 89
all 22664
imp 22665 89
= 22508 22661
imp 22667 89
all 22668
imp 22669 89
* 472 275
= 22522 22671
imp 22672 89
all 22673
imp 22674 89
+ 22671 1
= 22676 5
imp 22677 89
all 22678
imp 22679 89
imp 22680 22526
imp 22675 22681
spec 22657 21946 22658
spec 22682 263 22683
= 21950 21946
= 22507 1
imp 22686 22526
spec 110 21950 2689
spec 22687 21946 22688
= 1 22661
mulS 252 5
law 22691
refl 21946
law 22693
subst 22690 21946 21950 22692 22694
mp 22685 22689 22695
mp 22670 22684 22696
= 22676 1130
imp 22698 89
all 22699
imp 22700 89
imp 11353 22701
imp 21589 22702
= 1033 1032
imp 22704 89
all 22705
imp 22706 89
+ 7225 1
= 22708 1636
imp 22709 89
all 22710
imp 22711 89
imp 108 22712
imp 22707 22713
all 22714
* 1232 17
+ 22716 1
= 22717 148
imp 22718 89
all 22719
imp 22720 89
imp 108 22721
imp 5460 22722
all 22723
all 22724
spec 157 252 2689
spec 22725 252 22726
spec 22715 6 22727
spec 22703 1 22728
mp 21585 22729 21623
mp 186 22730 2689
mp 22666 22697 22731
mp 22633 22660 22732
= 264 264
spec 22627 17 2689
mp 22734 22735 22395
intro 22736
mp 22629 22733 22737
mp 22512 22624 22738
mp 22468 22506 22739
= 264 261
= 22303 1
imp 22742 22481
spec 110 264 2689
spec 22743 261 22744
= 1 22290
refl 261
law 22747
subst 22746 261 254 2689 22748
subst 22742 254 261 22749 2689
mp 22741 22745 22750
mp 22464 22740 22751
mp 22458 22459 22752
intro 22753
mp 186 22754 21068
intro 22755
dne 22756
intro 22757
intro 22758
intro 22759
gen 22760
gen 22761
gen 22762
gen 22763
gen 22764
gen 22765
mp 274 22452 22766
intro 22767
imp 3883 89
spec 209 5 18180
imp 649 641
spec 206 5 2689
spec 22771 1 22772
mp 200 22773 2689
mp 204 22770 22774
spec 20682 1 20683
subst 3883 1 5 2689 3995
mp 104 22776 22777
mp 108 2689 22778
intro 22779
mp 22769 22775 22780
intro 22781
gen 22782
gen 22783
mp 251 22768 22784
intro 22785
imp 2258 89
all 22787
imp 22788 89
spec 22787 1 2689
intro 2689
mp 235 2689 22791
mp 117 2689 2689
intro 22793
dne 22794
intro 22795
mp 236 22792 22796
intro 22797
mp 239 22790 22798
intro 22799
mp 22789 2689 22800
intro 22801
gen 22802
mp 203 22774 22803
intro 22804
dne 22805
mp 242 2689 22806
intro 22807
= 18921 5
imp 204 22809
imp 108 1767
imp 22811 89
imp 22810 22812
imp 22813 89
spec 240 0 2689
= 6851 1
spec 214 1 2689
spec 213 5 22817
mp 204 22818 2689
mp 108 22819 2689
subst 22816 1 5 22820 18925
intro 22821
mp 22810 2689 22822
mp 22811 22823 11347
intro 22824
mp 22814 22815 22825
intro 22826
mp 242 2689 22827
intro 22828
mp 200 22808 22829
intro 22830
dne 22831
gen 22832
gen 22833
mp 244 22786 22834
intro 22835
imp 117 89
= 221 220
* 112 193
= 220 22839
imp 22840 5760
imp 1321 22841
= 22839 221
imp 22843 4429
imp 2681 22844
all 22845
spec 226 5 2689
spec 22846 17 22847
spec 22842 1 22848
imp 20509 686
spec 206 17 2689
spec 22850 5 22851
mp 22837 22852 2689
mp 234 22849 22853
* 112 6
= 1 22855
refl 220
law 22857
subst 22856 220 221 2689 22858
mp 22838 22854 22859
subst 3793 5 17 22860 3879
mp 37 2689 22861
intro 22862
= 22839 220
imp 22864 5758
imp 132 22865
* 127 193
= 22867 221
= 127 5
imp 22868 22869
imp 4062 22870
all 22871
spec 226 17 2689
spec 22872 5 22873
spec 22866 1 22874
mp 117 22875 2689
mp 222 22876 2689
mp 37 2689 22877
intro 22878
mp 22837 22863 22879
intro 22880
dne 22881
intro 22882
gen 22883
gen 22884
gen 22885
mp 230 22836 22886
intro 22887
= 20111 0
= 127 128
= 1 2844
refl 2737
law 22892
subst 22891 2737 112 17357 22893
subst 22890 0 1 4788 22894
subst 12282 113 17 2689 22895
intro 22896
= 21952 0
= 10257 0
imp 22899 191
spec 218 64 2689
spec 22900 1 22901
+ 10170 5
= 22903 1
= 1 20518
mulS 1 5
law 22906
refl 20111
law 22908
subst 22905 20111 21952 22907 22909
subst 22904 20111 0 2689 22910
mp 22898 22902 22911
mp 191 22897 22912
intro 22913
+ 22855 20111
+ 22855 0
= 22915 22916
+ 1 20518
= 22918 18921
= 20518 0
imp 22919 22920
+ 1 20523
= 22922 13
= 20523 5
imp 22923 22924
all 22925
spec 46 20111 2689
spec 22926 0 22927
spec 22921 22855 22928
* 127 168
+ 22930 20518
= 22931 1
* 113 6
* 8561 168
= 22934 1
* 17 6
* 112 168
= 22937 1
+ 22930 0
= 1 22939
add0 22855
law 22941
refl 22916
law 22943
subst 22940 22916 22855 22942 22944
= 1 22930
refl 22855
law 22947
subst 22946 22855 22936 2689 22948
subst 22938 22855 22916 22945 22949
* 1 168
= 22934 22951
refl 22933
law 22953
subst 22952 113 17 2689 22954
subst 22935 22936 22916 22950 22955
+ 9459 112
+ 64 22957
+ 1 22958
= 1 22934
* 4427 2977
+ 5 127
* 22962 3140
= 22963 1
+ 1 64
+ 22965 22957
+ 19147 1
+ 5 10257
= 22967 22968
spec 22 64 16382
spec 22969 22957 22970
* 1 2977
* 112 2977
+ 22972 22973
* 5 3140
* 127 3140
+ 22975 22976
= 22977 1
+ 22965 22973
+ 19147 22976
= 22980 22967
= 22976 1
+ 112 9459
spec 16808 9459 16809
+ 17206 148
* 127 51
+ 22986 146
= 22987 1
+ 112 148
+ 127 146
= 22990 128
refl 22989
law 22992
subst 22991 148 9459 17727 22993
= 22987 19455
spec 53 112 2689
refl 22985
law 22997
subst 22995 17206 112 22996 22998
subst 22988 22989 22983 22994 22999
* 127 442
+ 22986 3881
= 23001 23002
spec 19225 51 19226
spec 23003 5 23004
subst 22982 22985 22983 23000 23005
subst 22982 22983 22957 22984 23006
refl 22979
law 23008
subst 22981 22973 22957 23007 23009
+ 1 22976
= 22977 23011
= 22975 1
+ 52 64
+ 7088 10170
+ 1 10170
= 23015 23016
refl 23014
law 23018
subst 23017 52 1 7091 23019
spec 16495 5 16496
subst 23013 23014 22965 23020 23021
refl 22974
law 23023
subst 23012 22972 22965 23022 23024
subst 22978 22979 22966 23010 23025
* 22962 1
+ 59 3881
= 23027 23028
spec 79 112 16506
spec 23029 2977 23030
subst 22964 22974 22966 23026 23031
subst 22964 22966 22959 22971 23032
* 4427 6
* 22962 168
= 23035 23027
refl 23034
law 23037
subst 23036 6 2977 18905 23038
spec 16808 1 16809
subst 22952 113 4427 23040 22954
subst 22935 23034 22961 23039 23041
subst 22935 22961 22959 23033 23042
subst 22960 22933 22959 23043 22954
+ 22957 22965
+ 9506 127
+ 23046 19147
= 23047 1
+ 64 112
+ 1 23049
+ 9459 23050
+ 10170 127
+ 5 23052
+ 9506 23053
= 23054 1
+ 9459 23049
+ 1 23056
+ 9506 23052
+ 5 23058
= 23059 8
+ 9506 10257
+ 10170 18334
= 23061 23062
spec 19347 64 19348
spec 23063 112 23064
refl 23057
law 23066
subst 23060 23056 22958 23065 23067
spec 19347 1 19348
spec 18336 23049 23069
subst 23055 23057 22959 23068 23070
+ 112 22965
+ 9459 23072
+ 127 19147
+ 9506 23074
= 23075 18334
= 23074 1
+ 112 64
+ 1 23078
+ 127 10170
+ 5 23080
= 23081 8
spec 16808 64 16809
refl 23079
law 23084
subst 23082 23078 23049 23083 23085
spec 16829 64 16830
subst 23077 23079 23050 23086 23087
refl 23073
law 23089
subst 23076 23072 23050 23088 23090
+ 23046 1
+ 9506 128
= 23092 23093
+ 9461 5
+ 23095 1
= 23096 19343
all 23097
spec 23 9459 2689
spec 23098 112 23099
spec 23094 22965 23100
subst 23048 23073 23051 23091 23101
subst 23048 23051 22959 23071 23102
+ 22957 20111
+ 23046 20518
= 23105 23092
= 20518 1
= 20518 59
subst 23108 6 2977 18905 22909
subst 23107 22972 22965 23022 23109
refl 23104
law 23111
subst 23106 20111 22965 23110 23112
= 22931 22918
= 22930 1
= 22930 3881
subst 23116 6 2977 18905 22948
subst 23115 22973 22957 23007 23117
refl 22915
law 23119
subst 23114 22855 22957 23118 23120
subst 22932 23104 23045 23113 23121
subst 22932 23045 22959 23103 23122
subst 22932 22959 22933 23044 23123
subst 22932 22933 22916 22956 23124
mp 22917 22929 23125
mp 22889 22914 23126
mp 5758 2689 23127
intro 23128
gen 23129
mp 116 2689 23130
intro 23131
dne 23132
intro 23133
intro 23134
gen 23135
gen 23136
gen 23137
mp 227 22888 23138
intro 23139
+ 5 193
= 23141 0
= 193 0
imp 23142 23143
imp 217 23144
all 23145
= 18921 0
imp 23147 1767
ind 217
mp 23148 23149 11347
= 9 0
nz 8
law 23152
s 18
= 23154 1
+ 17 6
= 1 23156
addS 5 1
law 23158
refl 23141
law 23160
subst 23157 23141 9 23159 23161
subst 23155 23141 0 2689 23162
mp 23151 23153 23163
intro 23164
dne 23165
intro 23166
intro 23167
gen 23168
mp 23146 23150 23169
gen 23170
mp 219 23140 23171
intro 23172
spec 14073 1 14074
mp 108 23174 2689
mp 187 23175 2689
mp 186 11361 23176
mp 204 23177 2689
mp 6818 11349 23178
intro 23179
dne 23180
intro 23181
intro 23182
gen 23183
gen 23184
mp 215 23173 23185
intro 23186
spec 1313 1 2689
= 5860 1
= 1 133
refl 135
law 23191
subst 23190 135 17 2689 23192
subst 5781 17 135 23193 5783
= 5860 128
+ 51 4427
+ 112 193
+ 127 6
= 1 23198
= 23198 1
+ 112 442
+ 127 2977
= 23202 1
+ 51 113
+ 51 8561
= 23205 442
refl 23204
law 23207
subst 23206 113 4427 23040 23208
+ 127 442
+ 51 128
= 23210 23211
spec 16820 51 16821
spec 23212 1 23213
subst 23203 23204 23196 23209 23214
= 23198 128
refl 23197
law 23217
subst 23216 193 442 18935 23218
subst 23200 23201 23196 23215 23219
subst 23199 23197 23196 23220 23218
+ 17161 1
+ 16568 5
= 23223 1
+ 16568 1
= 23225 23211
spec 8114 112 8115
spec 23226 1 23227
subst 23224 23204 23196 23209 23228
= 5860 13
refl 414
law 23231
subst 23230 275 17161 17367 23232
subst 23189 23222 23196 23229 23233
subst 23189 23196 23197 23221 23234
subst 23195 193 5 19665 23235
subst 23189 135 17 23194 23236
mp 1274 23188 23237
intro 23238
mp 1315 2689 23239
intro 23240
gen 23241
mp 196 4801 23242
intro 23243
dne 23244
mp 1277 2689 23245
intro 23246
= 112 113
subst 23248 0 1 4788 2993
subst 4110 25 5 2689 23249
mp 37 2689 23250
intro 23251
dne 23252
mp 1277 2689 23253
intro 23254
mp 192 23247 23255
intro 23256
dne 23257
mp 1277 2689 23258
intro 23259
gen 23260
mp 107 2689 23261
intro 23262
dne 23263
intro 23264
intro 23265
gen 23266
gen 23267
mp 211 23187 23268
intro 23269
imp 583 5653
all 23271
imp 206 23272
all 23273
imp 97 89
imp 23275 4719
all 23276
ind 206
mp 97 2689 4752
intro 23279
dne 23280
intro 23281
gen 23282
mp 23277 23278 23283
spec 175 1 2689
spec 174 17 23285
spec 22850 1 2689
= 253 6
imp 23288 89
all 23289
imp 23290 89
imp 858 23291
spec 175 17 2689
spec 23292 1 23293
mp 121 23294 2689
subst 5766 193 5 19665 23295
mp 1277 2689 23296
intro 23297
mp 649 23287 23298
mp 641 23286 23299
subst 20505 193 5 19665 23300
mp 4607 2689 23301
intro 23302
gen 23303
mp 196 4801 23304
intro 23305
dne 23306
mp 5653 2689 23307
intro 23308
spec 97 6 2689
subst 5719 0 1 4788 23310
mp 5653 2689 23311
intro 23312
mp 192 23309 23313
intro 23314
dne 23315
intro 23316
gen 23317
intro 23318
gen 23319
mp 23274 23284 23320
mp 207 23270 23321
intro 23322
imp 23143 89
= 6 193
imp 23325 89
all 23326
imp 23327 89
imp 23324 23328
imp 198 23329
all 23330
imp 1767 89
= 0 193
imp 23333 89
all 23334
imp 23335 89
imp 23332 23336
ind 198
mp 1767 2689 4755
intro 23339
dne 23340
intro 23341
mp 23337 23338 23342
= 193 193
spec 23326 1 2689
refl 193
law 23346
mp 23344 23345 23347
intro 23348
intro 23349
intro 23350
gen 23351
mp 23331 23343 23352
mp 199 23323 23353
intro 23354
spec 110 1 2689
spec 109 5 23356
subst 3793 5 1 2689 3879
mp 3883 23357 23358
mp 204 11362 23359
mp 6818 11349 23360
intro 23361
intro 23362
gen 23363
gen 23364
mp 190 23355 23365
intro 23366
nz 1
law 23368
= 23141 6851
+ 1 6
= 23371 18921
= 6 0
imp 23372 23373
+ 1 168
= 23375 13
= 168 5
imp 23376 23377
all 23378
spec 46 193 2689
spec 23379 0 23380
spec 23374 5 23381
= 23156 1
= 1 2742
refl 6851
law 23385
subst 23384 6851 5 7083 23386
subst 18872 5 6851 23387 2689
+ 17 2977
= 23389 1
+ 17 442
= 23391 18881
spec 16663 51 16664
spec 23392 1 23393
subst 23390 8112 18869 18879 23394
= 23156 25
subst 23396 193 442 18935 23161
subst 23383 17821 18869 23395 23397
subst 23383 18869 7 18910 23398
subst 23383 7 6851 23388 23399
mp 23370 23382 23400
mp 23143 23369 23401
mp 89 2689 23402
intro 23403
gen 23404
mp 179 2689 23405
intro 23406
dne 23407
intro 23408
gen 23409
mp 182 23367 23410
intro 23411
spec 20788 1 2689
+ 275 5
= 23414 193
subst 4436 25 5 2689 4454
subst 3793 5 25 23416 3879
= 23414 1
+ 51 42
s 25
s 135
= 1 23421
= 23421 1
+ 42 51
+ 5 112
+ 23425 51
= 23426 1
+ 1 3140
spec 17822 17 17824
+ 1 18890
+ 5 17350
= 23431 8
refl 23430
law 23433
subst 23432 18890 3140 19290 23434
+ 23425 1
= 23436 16661
spec 22 17 16382
spec 23437 51 23438
subst 23427 23430 23428 23435 23439
subst 23427 23428 23419 23429 23440
s 42
= 1 23426
+ 42 0
s 23444
+ 23425 0
s 23446
= 23447 193
add0 42
law 23449
refl 23445
law 23451
subst 23448 23444 42 23450 23452
addS 42 0
law 23454
subst 23427 23445 23442 23453 23455
refl 23424
law 23457
subst 23443 23424 23442 23456 23458
= 23421 193
spec 14930 1 14931
refl 23420
law 23462
subst 23460 25 42 23461 23463
subst 23423 23442 23424 23459 23464
subst 23423 23424 23419 23441 23465
subst 23422 23420 23419 23466 23463
+ 17161 5
= 23468 1
+ 51 135
= 23470 442
refl 18881
law 23472
subst 23471 25 42 23461 23473
= 23222 23204
spec 8114 17 8115
spec 23475 1 23476
subst 23469 18881 23419 23474 23477
= 23414 13
refl 169
law 23480
subst 23479 168 3140 19303 23481
subst 23418 18880 23419 23478 23482
subst 23418 23419 23420 23467 23483
subst 23415 25 5 23417 23484
mp 170 23413 23485
intro 23486
mp 20790 2689 23487
intro 23488
gen 23489
mp 107 2689 23490
intro 23491
dne 23492
intro 23493
gen 23494
gen 23495
mp 176 23412 23496
intro 23497
spec 130 1 2689
+ 113 5
= 23500 18
= 8562 113
= 8561 112
imp 23502 23503
= 14639 8
= 2956 5
imp 23505 23506
all 23507
spec 40 113 2689
spec 23508 17 23509
spec 23504 5 23510
+ 8561 17
= 23512 1
+ 1 23425
+ 133 5
= 1 23515
= 23515 1
+ 17 127
+ 23518 5
= 23519 1
+ 5 4427
spec 32 112 16679
+ 17 8561
= 23523 25
refl 16661
law 23525
subst 23524 113 4427 23040 23526
+ 23518 1
+ 17 128
= 23528 23529
spec 16341 112 16342
spec 23530 1 23531
subst 23520 16661 23521 23527 23532
subst 23520 23521 23514 23522 23533
= 23515 13
spec 16808 5 16809
refl 159
law 23537
subst 23535 135 23425 23536 23538
subst 23517 23436 23514 23534 23539
subst 23516 159 23514 23540 23538
+ 4427 5
+ 22962 17
= 23543 1
+ 1 135
+ 5 133
= 23546 8
refl 23545
law 23548
subst 23547 135 23425 23536 23549
+ 22962 1
= 23551 16828
spec 22 112 16382
spec 23552 5 23553
subst 23544 23545 23514 23550 23554
= 23512 42
refl 23500
law 23557
subst 23556 113 4427 23040 23558
subst 23513 23542 23514 23555 23559
subst 23513 23514 159 23541 23560
subst 23513 159 18 2689 23561
mp 23501 23511 23562
mp 114 23499 23563
intro 23564
mp 132 2689 23565
intro 23566
gen 23567
mp 162 2689 23568
intro 23569
dne 23570
intro 23571
gen 23572
gen 23573
gen 23574
mp 167 23498 23575
intro 23576
+ 9963 1
= 23578 146
imp 23579 89
all 23580
imp 23581 89
+ 9965 1
= 23583 9963
imp 23584 89
all 23585
imp 23586 89
+ 9459 3881
+ 9963 23588
= 23589 146
spec 23585 23588 2689
+ 9506 64
+ 9965 23592
= 23593 8509
= 1 16239
refl 774
law 23596
subst 23595 774 127 2689 23597
subst 13051 127 774 23598 13188
* 16239 5
+ 9506 23600
+ 9965 23601
* 16239 1
= 23602 23603
= 1 8561
refl 113
law 23606
subst 23605 113 17 2689 23607
subst 5781 17 113 23608 5783
= 23602 1
+ 9459 9461
+ 10023 23611
+ 64 23612
* 774 113
* 16239 8561
= 1 23615
= 23615 1
+ 5 254
* 23618 4427
+ 17 471
* 23620 22962
= 23621 1
+ 64 9459
+ 10023 9461
+ 23623 23624
+ 10170 9506
+ 10025 9478
+ 23626 23627
= 23628 1
+ 9459 23624
+ 64 23630
+ 9506 23627
+ 10170 23632
= 23633 10257
+ 9506 16313
+ 10025 18334
= 23635 23636
spec 19347 10023 19348
spec 23637 9461 23638
refl 23631
law 23640
subst 23634 23630 23612 23639 23641
+ 23626 1
= 23643 23062
spec 11185 9459 11186
spec 23644 23624 23645
subst 23629 23631 23613 23642 23646
* 5 4427
* 254 4427
+ 23648 23649
* 17 22962
* 471 22962
+ 23651 23652
= 23653 1
+ 23623 23649
+ 23626 23652
= 23656 23643
= 23652 1
+ 10032 9963
+ 10034 9965
= 23660 1
+ 10023 9963
+ 10025 9965
= 23663 16313
refl 23662
law 23665
subst 23664 9963 9461 9968 23666
+ 1 9965
= 23660 23668
refl 23659
law 23670
subst 23669 10032 10023 10038 23671
subst 23661 23662 23624 23667 23672
* 471 8
+ 10034 8453
= 23674 23675
spec 10113 1 10114
spec 23676 112 23677
subst 23658 23659 23624 23673 23678
refl 23655
law 23680
subst 23657 23649 23624 23679 23681
+ 1 23652
= 23653 23683
= 23651 1
+ 59 9459
+ 69 9506
= 23687 19169
refl 23686
law 23689
subst 23688 59 64 10271 23690
spec 72 112 10706
subst 23685 23686 23623 23691 23692
refl 23650
law 23694
subst 23684 23648 23623 23693 23695
subst 23654 23655 23625 23682 23696
* 23620 1
+ 70 8453
= 23698 23699
spec 10305 254 10306
spec 23700 4427 23701
subst 23622 23650 23625 23697 23702
subst 23622 23625 23613 23647 23703
* 23618 113
* 23620 8561
= 23706 23698
refl 23705
law 23708
subst 23707 113 4427 23040 23709
* 1 8561
= 23615 23711
spec 8213 5 8214
refl 23614
law 23714
subst 23712 774 23618 23713 23715
subst 23617 23705 23619 23710 23716
subst 23617 23619 23613 23704 23717
subst 23616 23614 23613 23718 23715
+ 10023 9459
+ 64 23720
+ 9461 23721
+ 10025 9506
+ 10170 23723
+ 9478 23724
= 23725 1
+ 9461 23720
+ 64 23727
+ 9478 23723
+ 10170 23729
= 23730 10257
= 23729 1
+ 9461 9459
+ 10023 23733
+ 9478 9506
+ 10025 23735
= 23736 16313
+ 9478 1
+ 1 9478
= 23738 23739
spec 15 9461 2689
spec 23740 9459 23741
refl 23734
law 23743
subst 23737 23733 23611 23742 23744
+ 9478 16313
+ 10025 23738
= 23746 23747
+ 9500 8
+ 9500 1
+ 5 23750
= 23749 23751
all 23752
spec 34 9461 2689
spec 23753 10023 23754
spec 23748 9459 23755
subst 23732 23734 23612 23745 23756
refl 23728
law 23758
subst 23731 23727 23612 23757 23759
+ 9478 10257
+ 10170 23738
= 23761 23762
spec 23753 64 23754
spec 23763 23720 23764
subst 23726 23728 23613 23760 23765
* 774 1
+ 9459 23767
+ 9461 23768
+ 9478 23601
= 23770 23738
= 23601 1
+ 64 10023
+ 9459 23773
+ 10170 10025
+ 9506 23775
= 23776 1
+ 9459 10023
+ 64 23778
+ 9506 10025
+ 10170 23780
= 23781 10257
spec 19170 10023 19171
refl 23779
law 23784
subst 23782 23778 23720 23783 23785
spec 23063 10023 23064
subst 23777 23779 23721 23786 23787
= 23601 18334
= 23600 1
* 23618 1
* 23620 5
= 23792 1
+ 59 10032
+ 69 10034
= 23795 1
+ 64 10032
+ 10170 10034
= 23798 10257
refl 23797
law 23800
subst 23799 10032 10023 10038 23801
= 23795 10720
refl 23794
law 23804
subst 23803 59 64 10271 23805
subst 23796 23797 23773 23802 23806
spec 23700 1 23701
subst 23793 23794 23773 23807 23808
= 23600 64
refl 23767
law 23811
subst 23810 774 23618 23713 23812
subst 23790 23791 23773 23809 23813
refl 23768
law 23815
subst 23789 23767 23773 23814 23816
subst 23772 23774 23721 23788 23817
refl 23769
law 23819
subst 23771 23768 23721 23818 23820
+ 1 23601
= 23602 23822
+ 9963 23768
refl 23824
law 23825
subst 23823 9963 9461 9968 23826
subst 23610 23769 23722 23821 23827
subst 23610 23722 23613 23766 23828
subst 23610 23613 23614 23719 23829
subst 23604 113 17 23609 23830
subst 23594 774 127 23599 23831
mp 23590 23591 23832
intro 23833
mp 23587 2689 23834
intro 23835
gen 23836
mp 116 2689 23837
intro 23838
dne 23839
mp 23582 2689 23840
intro 23841
gen 23842
mp 131 2689 23843
intro 23844
dne 23845
intro 23846
intro 23847
gen 23848
gen 23849
gen 23850
gen 23851
mp 158 23577 23852
intro 23853
+ 1187 1
= 23855 133
imp 23856 89
all 23857
imp 23858 89
+ 5263 1
= 23860 1187
imp 23861 89
all 23862
imp 23863 89
+ 1187 8
= 23865 133
spec 23862 8 2689
+ 5263 18
= 23868 4427
+ 16239 1
= 23868 23870
= 23868 1
+ 112 254
+ 5 23873
+ 1 23874
+ 774 113
+ 16239 8561
= 1 23877
= 23877 1
+ 23618 4427
+ 23620 22962
= 23881 1
+ 1 23873
+ 5 23883
spec 32 23873 16679
+ 254 4427
+ 5 23886
+ 471 22962
+ 17 23888
= 23889 25
= 23888 1
+ 1 1187
+ 5 5263
= 23893 8
spec 8213 112 8214
refl 23892
law 23896
subst 23894 1187 23873 23895 23897
+ 471 8
+ 5 1040
= 23899 23900
spec 8077 1 8078
spec 23901 112 23902
subst 23891 23892 23883 23898 23903
refl 23887
law 23905
subst 23890 23886 23883 23904 23906
+ 23620 1
+ 17 1040
= 23908 23909
spec 16341 254 16342
spec 23910 4427 23911
subst 23882 23887 23884 23907 23912
subst 23882 23884 23875 23885 23913
+ 23618 113
+ 23620 8561
= 23916 23908
refl 23915
law 23918
subst 23917 113 4427 23040 23919
+ 1 8561
= 23877 23921
refl 23876
law 23923
subst 23922 774 23618 23713 23924
subst 23879 23915 23880 23920 23925
subst 23879 23880 23875 23914 23926
subst 23878 23876 23875 23927 23924
+ 23873 13
+ 127 471
+ 23930 16391
= 23931 1
+ 1 23618
+ 112 23933
+ 5 23620
+ 127 23935
= 23936 1
+ 112 23618
+ 1 23938
+ 127 23620
+ 5 23940
= 23941 8
+ 127 25
= 23943 23529
spec 16820 5 16821
spec 23944 254 23945
refl 23939
law 23947
subst 23942 23938 23874 23946 23948
spec 16829 23618 16830
subst 23937 23939 23875 23949 23950
+ 254 13
+ 112 23952
+ 471 16391
+ 127 23954
= 23955 128
= 23954 1
+ 1 774
+ 5 16239
= 23959 8
refl 23958
law 23961
subst 23960 774 23618 23713 23962
spec 23901 5 23902
subst 23957 23958 23933 23963 23964
refl 23953
law 23966
subst 23956 23952 23933 23965 23967
+ 23930 1
+ 127 1040
= 23969 23970
+ 774 1
= 23972 16817
all 23973
spec 23 112 2689
spec 23974 254 23975
spec 23971 13 23976
subst 23932 23953 23934 23968 23977
subst 23932 23934 23875 23951 23978
+ 23873 8
+ 23930 18
= 23981 23969
refl 23980
law 23983
subst 23982 8 13 16621 23984
+ 1 18
= 23868 23986
refl 23865
law 23988
subst 23987 1187 23873 23895 23989
subst 23872 23980 23929 23985 23990
subst 23872 23929 23875 23979 23991
subst 23872 23875 23876 23928 23992
subst 23871 113 17 23609 23993
subst 23869 774 127 23599 23994
mp 23866 23867 23995
intro 23996
mp 23864 2689 23997
intro 23998
gen 23999
mp 116 2689 24000
intro 24001
dne 24002
mp 23859 2689 24003
intro 24004
gen 24005
mp 131 2689 24006
intro 24007
dne 24008
intro 24009
intro 24010
gen 24011
gen 24012
gen 24013
gen 24014
mp 145 23854 24015
intro 24016
= 8563 17
spec 2617 8 2689
+ 254 18
= 24020 1
= 24020 13
= 1 2956
subst 24023 8561 112 2689 14758
subst 5160 112 8561 24024 5162
+ 1 22962
+ 2956 5
= 1 24027
= 24027 1
+ 14927 5
= 24030 1
+ 5 13165
spec 32 127 16679
+ 17 774
= 24034 25
spec 11165 1 11166
refl 16828
law 24037
subst 24035 128 13165 24036 24038
+ 14927 1
+ 17 2476
= 24040 24041
spec 16341 127 16342
spec 24042 1 24043
subst 24031 16828 24032 24039 24044
subst 24031 24032 24026 24033 24045
= 24027 13
spec 11165 5 11166
refl 8562
law 24049
subst 24047 8561 22962 24048 24050
subst 24029 23551 24026 24046 24051
subst 24028 8562 24026 24052 24050
+ 127 13
+ 254 16391
= 24055 1
+ 5 2956
= 24057 8
refl 23921
law 24059
subst 24058 8561 22962 24048 24060
all 23901
spec 34 127 2689
spec 24062 1 24063
spec 16819 5 24064
subst 24056 23921 24026 24061 24065
= 24020 2476
refl 8563
law 24068
subst 24067 8 13 16621 24069
subst 24021 24054 24026 24066 24070
subst 24021 24026 8562 24053 24071
subst 24022 8561 112 24025 24072
subst 24021 113 17 23609 24073
mp 24018 24019 24074
intro 24075
mp 2619 2689 24076
intro 24077
gen 24078
mp 116 2689 24079
intro 24080
dne 24081
mp 2681 2689 24082
intro 24083
gen 24084
mp 116 2689 24085
intro 24086
dne 24087
intro 24088
intro 24089
gen 24090
gen 24091
gen 24092
mp 126 24017 24093
intro 24094
spec 106 0 2689
= 2742 1
subst 24097 5 1 2689 7083
mp 22816 24096 24098
intro 24099
intro 24100
gen 24101
gen 24102
mp 111 24095 24103
intro 24104
= 18916 193
spec 100 51 2689
= 1 6
subst 24108 193 442 18935 23347
subst 18920 442 193 24109 18918
mp 24106 24107 24110
intro 24111
gen 24112
mp 103 24105 24113
intro 24114
spec 95 1 2689
spec 3 1 2689
mp 3 24116 24117
intro 24118
gen 24119
mp 98 24115 24120
intro 24121
= 18921 1
spec 90 0 2689
mp 24123 24124 18925
intro 24125
gen 24126
mp 93 24122 24127
intro 24128
* 69 193
* 17 221
= 24130 24131
imp 84 24132
all 24133
* 1 0
* 5 24135
= 1819 24136
ind 84
* 69 0
= 24139 1
* 5 0
* 17 0
= 24142 70
= 1 24141
mul0 1
law 24145
refl 24135
law 24147
subst 24144 24135 0 24146 24148
refl 24141
law 24150
subst 24143 0 24135 24149 24151
= 1 24142
mul0 5
law 24154
subst 24153 24141 0 24155 24151
subst 4746 24141 24136 24152 24156
mul0 59
law 24158
subst 24140 0 24136 24157 24159
mp 24137 24138 24160
* 671 6
= 24162 1
+ 82 69
* 671 5
+ 24165 671
= 24166 1
+ 83 69
+ 19588 671
= 24169 1
+ 59 5
* 17 24171
+ 69 17
* 112 24173
= 24174 615
= 1 22936
mulS 5 1
law 24177
refl 221
law 24179
subst 24176 221 24171 24178 24180
refl 24172
law 24182
subst 24175 24171 221 24181 24183
= 1 24174
+ 69 1
* 112 24186
+ 19588 615
= 24187 24188
spec 17220 59 17221
spec 24189 5 24190
subst 24185 24172 24168 24191 24183
subst 24170 24172 24131 24184 24192
= 24166 18678
refl 24164
law 24195
subst 24194 82 83 2689 24196
subst 24167 24168 24131 24193 24197
mulS 69 1
law 24199
subst 24163 24164 24131 24198 24200
intro 24201
gen 24202
mp 24134 24161 24203
gen 24204
gen 24205
mp 87 24129 24206
intro 24207
* 2202 5
= 24209 1
* 1 18
* 5 2202
= 24212 1
+ 10268 64
+ 9459 10170
= 24215 1
+ 70 64
+ 148 10170
+ 148 1
= 24218 24219
spec 66 1 2689
spec 65 5 24221
refl 24217
law 24223
subst 24220 64 59 24222 24224
= 24215 23016
spec 65 17 24221
refl 24214
law 24228
subst 24226 10268 70 24227 24229
subst 24216 24217 77 24225 24230
* 5 113
+ 9459 59
= 24232 24233
spec 73 17 16481
spec 24234 5 24235
subst 24213 24214 77 24231 24236
* 2202 1
* 1 2202
= 24238 24239
spec 66 18 2689
spec 24240 1 24241
subst 24210 24211 77 24237 24242
gen 24243
gen 24244
gen 24245
mp 81 24208 24246
intro 24247
* 17 23141
+ 69 220
= 24249 24250
imp 72 24251
all 24252
* 5 18921
+ 59 24141
= 24254 24255
ind 72
* 17 6851
= 24258 1
= 69 1
+ 59 0
+ 69 0
= 24262 24186
refl 24261
law 24264
subst 24263 0 24141 24156 24265
= 1 24262
add0 59
law 24268
subst 24267 24261 59 24269 24265
subst 24260 24261 24255 24266 24270
= 24258 70
refl 24254
law 24273
subst 24272 18921 1 18925 24274
subst 24259 59 24255 24271 24275
mp 24256 24257 24276
* 112 23156
= 24278 1
* 17 9
* 112 23154
= 24281 1
+ 68 17
* 112 18
+ 24284 112
= 24285 1
+ 71 17
+ 671 148
+ 24288 112
= 24289 1
+ 70 17
+ 69 24291
+ 148 112
+ 671 24293
+ 671 1
= 24294 24295
mulS 17 1
law 24297
subst 22856 220 24291 24298 22858
refl 24292
law 24300
subst 24296 24291 220 24299 24301
+ 24288 1
+ 671 24219
= 24303 24304
+ 3791 5
+ 24306 1
+ 3791 8
= 24307 24308
all 24309
spec 23 69 2689
spec 24310 70 24311
spec 24305 17 24312
subst 24290 24292 24250 24302 24313
= 24285 4427
refl 24283
law 24316
subst 24315 68 71 2689 24317
subst 24286 24287 24250 24314 24318
mulS 17 8
law 24320
subst 24282 24283 24250 24319 24321
= 24278 615
refl 24249
law 24324
subst 24323 23141 9 23159 24325
subst 24279 24280 24250 24322 24326
intro 24327
gen 24328
mp 24253 24277 24329
gen 24330
gen 24331
mp 75 24248 24332
intro 24333
= 221 21698
imp 65 24335
all 24336
= 24135 48
ind 65
= 24141 1
* 0 5
= 1 24341
spec 49 1 2689
refl 48
law 24344
subst 24342 48 0 24343 24345
subst 24340 0 48 24346 24146
mp 24338 24339 24347
= 22936 1
= 24173 1
+ 64 5
= 1 14089
spec 62 1 2689
spec 61 5 24353
refl 21698
law 24355
subst 24352 21698 24351 24354 24356
= 24173 42
refl 24171
law 24359
subst 24358 59 64 2689 24360
subst 24350 24351 21698 24357 24361
subst 24349 24171 21698 24362 24178
intro 24363
gen 24364
mp 24337 24348 24365
gen 24366
mp 67 24334 24367
intro 24368
* 6 193
+ 221 193
= 24370 24371
imp 61 24372
all 24373
+ 24135 0
= 21838 24375
ind 61
= 21842 1
+ 24141 0
= 1 24379
add0 24135
law 24381
refl 24375
law 24383
subst 24380 24375 24135 24382 24384
subst 4746 24135 24375 24385 24149
subst 24378 0 24375 24386 21846
mp 24376 24377 24387
* 168 6
= 24389 1
+ 391 168
= 24391 1
+ 60 6
+ 69 5
+ 24394 168
= 24395 1
+ 60 5
s 24397
+ 24394 17
s 24399
= 24400 1
+ 24171 1
s 24402
+ 24173 5
s 24404
= 24405 1
+ 24171 193
+ 24173 6
= 24408 23371
refl 24407
law 24410
subst 24409 24171 221 24181 24411
= 1 24408
addS 24171 1
law 24414
subst 24413 24407 24403 24415 24411
subst 24406 24407 24371 24412 24416
= 24400 193
+ 24394 1
+ 24186 5
= 24419 24420
+ 757 1
+ 24295 5
= 24422 24423
all 24424
spec 29 59 2689
spec 24425 1 24426
spec 24421 5 24427
refl 24398
law 24429
subst 24418 24397 24402 24428 24430
subst 24401 24403 24371 24417 24431
addS 60 5
law 24433
subst 24396 24398 24371 24432 24434
= 24391 23375
subst 24436 58 60 2689 21962
subst 24392 24393 24371 24435 24437
mulS 6 1
law 24439
subst 24390 21960 24371 24438 24440
intro 24441
gen 24442
mp 24374 24388 24443
gen 24444
mp 63 24369 24445
intro 24446
* 51 193
= 24448 193
imp 56 24449
all 24450
* 51 0
= 24452 0
ind 56
mul0 51
law 24455
mp 24453 24454 24456
* 51 6
= 24458 1
+ 55 51
+ 372 51
= 24461 1
+ 55 0
s 24463
+ 372 0
s 24465
= 24466 1
s 55
= 373 193
refl 24468
law 24470
subst 24469 55 1 2689 24471
= 24466 193
add0 55
law 24474
refl 24464
law 24476
subst 24473 24463 55 24475 24477
subst 24467 24468 193 24472 24478
addS 55 0
law 24480
subst 24462 24464 193 24479 24481
mulS 51 1
law 24483
subst 24459 24460 193 24482 24484
intro 24485
gen 24486
mp 24451 24457 24487
mp 57 24447 24488
intro 24489
= 7088 1
+ 24135 1
+ 24141 5
= 24493 1
= 24493 13
refl 24492
law 24496
subst 24495 24135 0 24146 24497
subst 24494 2 1 24117 24498
mulS 1 0
law 24500
subst 24491 24492 1 24499 24501
gen 24502
mp 54 24490 24503
intro 24504
* 0 193
= 24506 0
imp 49 24507
all 24508
* 0 0
= 24510 0
ind 49
mul0 0
law 24513
mp 24511 24512 24514
* 0 6
= 24516 1
+ 48 0
+ 24341 0
= 24519 1
add0 48
law 24521
subst 24520 48 0 2689 24522
mulS 0 1
law 24524
subst 24517 24518 0 24523 24525
intro 24526
gen 24527
mp 24509 24515 24528
mp 50 24505 24529
intro 24530
= 113 25
imp 24532 5758
= 128 8
imp 24534 22869
all 24535
spec 40 17 2689
spec 24536 5 24537
spec 24533 1 24538
= 135 1
= 23425 1
spec 14 5 18917
subst 24541 13 8 24542 2689
subst 24540 42 8 24543 23461
mp 36 24539 24544
intro 24545
gen 24546
gen 24547
gen 24548
mp 47 24531 24549
intro 24550
+ 17 193
= 24552 23141
imp 24553 37
imp 38 24554
all 24555
= 6851 18921
imp 24557 104
ind 38
subst 24097 18921 1 18925 2689
subst 3843 6851 1 24560 23387
intro 24561
mp 24558 24559 24562
= 23420 9
inj 25 8
law 24565
+ 112 6
= 24567 1
subst 24568 23141 9 23159 2689
= 1 24567
addS 17 1
law 24571
refl 24552
law 24573
subst 24570 24552 23420 24572 24574
subst 23423 24552 9 24569 24575
mp 24564 24566 24576
mp 36 2689 24577
intro 24578
intro 24579
gen 24580
mp 24556 24563 24581
gen 24582
gen 24583
mp 41 24551 24584
intro 24585
+ 112 18
= 24587 1
+ 2202 5
= 24589 1
+ 16391 1
+ 17 112
+ 24592 1
= 24593 17080
spec 16341 17 16342
spec 24594 1 24595
= 24589 13
spec 14930 5 14931
refl 19
law 24599
subst 24597 18 16391 24598 24600
subst 24590 24591 31 24596 24601
= 1 24589
= 4501 17079
spec 8565 5 8566
spec 24604 1 24605
subst 24603 19 20 24606 24600
subst 24588 19 31 24602 24607
gen 24608
gen 24609
gen 24610
mp 35 24586 24611
intro 24612
+ 17 13
+ 135 17
= 1 24615
spec 8565 1 8566
spec 16340 5 24617
refl 26
law 24619
subst 24616 26 24614 24618 24620
= 24587 113
refl 20
law 24623
subst 24622 8 13 16621 24624
subst 24588 24614 26 24621 24625
subst 24590 20 26 24626 24606
gen 24627
gen 24628
gen 24629
mp 30 24613 24630
intro 24631
+ 18 193
+ 17 23141
= 24633 24634
imp 21 24635
all 24636
+ 8 0
+ 5 18921
= 24638 24639
ind 21
+ 18 0
= 24642 1
= 1 6851
refl 18921
law 24645
subst 24644 18921 1 18925 24646
subst 4426 1 18921 24647 6679
add0 8
law 24649
subst 24643 8 24639 24648 24650
mp 24640 24641 24651
+ 2202 6
= 24653 1
s 19
s 24589
= 24656 1
s 20
s 24587
= 24659 1
+ 17 9
+ 112 23154
= 24662 113
refl 24661
law 24664
subst 24663 9 23141 23162 24665
= 1 24662
addS 17 8
law 24668
subst 24667 24661 24658 24669 24665
subst 24660 24661 24634 24666 24670
= 24656 193
refl 24655
law 24673
subst 24672 19 20 2689 24674
subst 24657 24658 24634 24671 24675
addS 18 1
law 24677
subst 24654 24655 24634 24676 24678
intro 24679
gen 24680
mp 24637 24652 24681
gen 24682
gen 24683
mp 24 24632 24684
intro 24685
= 23141 18864
imp 14 24687
all 24688
= 18921 2
ind 14
= 1 11621
refl 2
law 24693
subst 24692 2 1 24117 24694
subst 22816 1 2 24695 18925
mp 24690 24691 24696
s 13
= 1 18867
spec 11 1 2689
spec 10 5 24700
subst 24699 18864 24698 24701 18937
= 23154 193
refl 9
law 24704
subst 24703 8 13 2689 24705
subst 23155 24698 18864 24702 24706
subst 23383 9 18864 24707 23159
intro 24708
gen 24709
mp 24689 24697 24710
gen 24711
mp 16 24686 24712
intro 24713
+ 6 193
s 23141
= 24715 24716
imp 10 24717
all 24718
+ 193 0
= 24720 18922
ind 10
+ 6 0
= 24723 1
subst 23325 1 18921 24647 23347
add0 193
law 24726
subst 24724 193 18922 24725 24727
mp 24721 24722 24728
+ 168 6
= 24730 1
s 7
s 18870
= 24733 1
s 9
s 23154
= 24736 193
refl 24735
law 24738
subst 24737 9 23141 23162 24739
= 24733 193
refl 24732
law 24742
subst 24741 7 9 2689 24743
subst 24734 24735 24716 24740 24744
addS 6 1
law 24746
subst 24731 24732 24716 24745 24747
intro 24748
gen 24749
mp 24719 24729 24750
gen 24751
mp 12 24714 24752
intro 24753
+ 0 193
= 24755 193
imp 3 24756
all 24757
+ 0 0
= 24759 0
ind 3
mp 24760 24761 6753
+ 0 6
= 24763 1
s 2
s 11621
= 24766 193
refl 24765
law 24768
subst 24767 2 1 2689 24769
addS 0 1
law 24771
subst 24764 24765 193 24770 24772
intro 24773
gen 24774
mp 24758 24762 24775
mp 4 24754 24776"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = 0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + 0)) → False)) → False) → (((Nat.succ 0) + n4) = (n0 + 0))) → ((((∀ n5 : Nat, ((((n0 + 0) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = 0) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((0 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((0 + n5) = n4) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = 0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = 0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)))))))) ∧ ((∃ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + 0))) → (((Nat.succ 0) + n4) = (n0 + 0))) ∧ ((∃ n5 : Nat, (((n0 + 0) + n5) = (Nat.succ 0))) → (n4 = 0))) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = 0)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((0 + n5) = n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((0 + n5) = n4) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = 0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))))) ∧ (n1 = (n2 * n3)))))) → (n1 = (Nat.succ 0))))) :=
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
