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
v n3
* 2 3
s 4
v n0
+ 5 6
= 7 3
bot
imp 8 9
all 10
imp 11 9
v n1
= 13 0
imp 12 14
+ 3 6
= 16 4
imp 17 9
all 18
imp 19 9
v n6
+ 21 3
* 2 21
= 22 23
+ 2 6
* 1 13
s 26
= 25 27
imp 28 9
all 29
imp 30 9
v n2
* 6 27
+ 33 1
= 32 34
imp 35 9
all 36
imp 37 9
imp 38 9
imp 31 39
imp 40 9
s 32
+ 42 6
v n11
* 2 44
= 43 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 6
* 42 3
s 52
= 51 53
imp 54 9
all 55
imp 56 9
v n4
* 6 53
+ 59 13
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
* 42 13
s 68
+ 69 6
s 42
* 71 3
s 72
= 70 73
imp 74 9
all 75
imp 76 9
* 6 73
+ 78 68
= 58 79
imp 80 9
all 81
imp 82 9
imp 83 9
imp 77 84
imp 85 9
imp 67 86
imp 49 87
all 88
all 89
v n5
s 91
+ 92 6
v n9
* 2 94
s 95
* 96 13
s 97
= 93 98
imp 99 9
all 100
imp 101 9
* 6 98
+ 103 91
= 32 104
imp 105 9
all 106
imp 107 9
imp 108 9
imp 102 109
imp 110 9
imp 111 9
imp 90 112
imp 113 9
imp 114 9
imp 41 115
imp 116 9
imp 117 9
all 118
imp 119 9
imp 120 9
all 121
imp 122 9
= 43 44
imp 124 9
all 125
imp 126 9
imp 127 87
all 128
all 129
s 58
+ 131 6
s 94
* 133 13
s 134
= 132 135
imp 136 9
all 137
imp 138 9
* 6 135
+ 140 58
= 32 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 130 149
imp 150 9
imp 151 9
imp 41 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
v n8
= 43 161
imp 162 9
all 163
imp 164 9
imp 165 87
all 166
all 167
s 3
+ 169 6
s 21
* 171 13
s 172
= 170 173
imp 174 9
all 175
imp 176 9
* 6 173
+ 178 3
= 32 179
imp 180 9
all 181
imp 182 9
imp 183 9
imp 177 184
imp 185 9
imp 186 9
imp 168 187
imp 188 9
imp 189 9
imp 41 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 195 9
all 196
imp 197 9
* 13 6
* 199 91
= 200 32
imp 201 9
imp 198 202
imp 203 9
imp 204 9
imp 160 205
imp 206 9
imp 207 9
imp 123 208
imp 209 9
imp 210 9
imp 24 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
imp 20 225
imp 226 9
imp 15 227
imp 228 9
= 6 0
imp 12 230
* 199 58
= 232 32
imp 233 9
imp 198 234
imp 235 9
imp 236 9
imp 160 237
imp 238 9
imp 239 9
imp 123 240
imp 241 9
imp 242 9
imp 24 243
imp 244 9
imp 245 9
all 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 254 9
all 255
imp 256 9
imp 20 257
imp 258 9
imp 231 259
imp 260 9
= 13 6
imp 261 262
imp 229 263
all 264
all 265
all 266"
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
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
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
imp 258 1067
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
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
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
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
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
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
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
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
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
imp 258 1206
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
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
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
imp 258 1241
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
= 740 17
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
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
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
+ 1328 446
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
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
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
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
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
* 242 112
s 1434
+ 1435 1
= 1436 112
imp 1437 89
all 1438
imp 1439 89
imp 1440 1306
= 113 1434
imp 1442 89
all 1443
imp 1444 89
* 242 590
= 1312 1446
* 242 1179
= 169 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 297
all 1453
all 1454
* 242 798
s 1456
* 1457 5
s 1458
= 1046 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 446
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
imp 1472 89
imp 1455 1473
imp 1474 89
imp 1475 89
imp 258 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 1381
imp 1485 89
imp 1486 89
imp 1447 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1445 1501
imp 1502 89
imp 1441 1503
imp 1504 89
imp 1440 191
imp 1484 1406
imp 1507 89
imp 1508 89
imp 1447 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1445 1523
imp 1524 89
imp 1506 1525
imp 1526 89
imp 1527 104
imp 1505 1528
all 1529
all 1530
all 1531
* 242 127
s 1533
+ 1534 1
= 1535 127
imp 1536 89
all 1537
imp 1538 89
= 17 0
imp 1539 1540
= 128 1533
imp 1542 89
all 1543
imp 1544 89
+ 597 112
* 242 597
= 1546 1547
* 242 1084
= 169 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 297
all 1554
all 1555
* 242 1036
s 1557
* 1558 5
s 1559
= 1046 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 446
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 1556 1574
imp 1575 89
imp 1576 89
imp 258 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 637 1323
imp 1586 89
all 1587
imp 1588 89
+ 1328 127
= 17 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
imp 1597 89
imp 1320 1598
imp 1599 89
imp 1600 89
imp 258 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
* 59 590
= 1610 17
imp 1611 89
imp 1146 1612
imp 1613 89
imp 1614 89
imp 1609 1615
imp 1616 89
imp 1617 89
imp 1585 1618
imp 1619 89
imp 1620 89
imp 1548 1621
imp 1622 89
imp 1623 89
all 1624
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
imp 1545 1635
imp 1636 89
imp 1541 1637
imp 1638 89
imp 1539 191
imp 1609 1272
imp 1641 89
imp 1642 89
imp 1585 1643
imp 1644 89
imp 1645 89
imp 1548 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1545 1660
imp 1661 89
imp 1640 1662
imp 1663 89
= 17 1
imp 1664 1665
imp 1639 1666
* 242 446
s 1668
+ 1669 1
= 1670 446
imp 1671 89
all 1672
imp 1673 89
imp 1674 1306
+ 446 1
= 1676 1668
imp 1677 89
all 1678
imp 1679 89
+ 765 112
* 242 765
= 1681 1682
* 242 1047
= 169 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 297
all 1689
all 1690
s 1448
* 1692 5
s 1693
= 1046 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 446
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
imp 1707 89
imp 1691 1708
imp 1709 89
imp 1710 89
imp 258 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
= 169 1047
imp 1720 89
all 1721
imp 1722 89
imp 1723 297
all 1724
all 1725
s 1179
* 1727 5
s 1728
= 637 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 127
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
imp 1742 89
imp 1726 1743
imp 1744 89
imp 1745 89
imp 258 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 1378
imp 1755 89
imp 1756 89
imp 1719 1757
imp 1758 89
imp 1759 89
imp 1683 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1680 1774
imp 1775 89
imp 1675 1776
imp 1777 89
imp 1674 191
imp 1754 1272
imp 1780 89
imp 1781 89
imp 1719 1782
imp 1783 89
imp 1784 89
imp 1683 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1680 1799
imp 1800 89
imp 1779 1801
imp 1802 89
imp 1803 104
imp 1778 1804
all 1805
hyp
spec 1531 17 1807
spec 1806 5 1808
spec 1667 1 1809
mp 1505 1810 1807
mp 1527 1811 1807
intro 1812
intro 1813
gen 1814
gen 1815
gen 1816
intro 1817
s 1446
+ 1819 1
= 1820 112
imp 1821 89
all 1822
imp 1823 89
imp 1824 1306
= 113 1446
imp 1826 89
all 1827
imp 1828 89
= 1312 1456
* 242 1076
= 169 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 297
all 1836
all 1837
s 1549
* 1839 5
s 1840
= 1046 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 446
= 17 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
imp 1854 89
imp 1838 1855
imp 1856 89
imp 1857 89
imp 258 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 1381
imp 1867 89
imp 1868 89
imp 1830 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1829 1883
imp 1884 89
imp 1825 1885
imp 1886 89
imp 1824 191
imp 1866 1406
imp 1889 89
imp 1890 89
imp 1830 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1829 1905
imp 1906 89
imp 1888 1907
imp 1908 89
imp 1909 104
imp 1887 1910
all 1911
all 1912
* 242 17
spec 1432 1914 1807
spec 1913 17 1915
spec 1806 5 1916
spec 1667 1 1917
mp 1505 1918 1807
mp 1527 1919 1807
intro 1920
intro 1921
gen 1922
gen 1923
gen 1924
mp 1532 1818 1925
intro 1926
imp 1305 89
= 1046 5
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
= 8 446
imp 1934 89
all 1935
imp 1936 89
imp 1933 1937
spec 240 112 1807
spec 1938 17 1939
mp 1928 1940 1807
= 740 1224
imp 1942 89
all 1943
imp 1944 89
+ 1229 112
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
imp 1953 89
imp 1221 1954
imp 1955 89
imp 1956 89
imp 258 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
spec 892 127 1807
= 112 17
= 127 112
imp 1146 89
all 1971
spec 892 17 1807
= 446 127
= 69 193
imp 1975 89
all 1976
= 59 0
imp 1978 89
spec 198 59 1807
= 0 59
= 0 1
imp 1982 89
imp 326 1983
spec 189 0 1807
spec 1984 59 1985
= 313 148
imp 1987 89
all 1988
imp 1989 89
imp 326 1990
imp 571 1991
spec 333 5 1807
spec 1992 1 1993
= 740 1323
imp 1995 89
all 1996
imp 1997 89
+ 1328 112
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
imp 2006 89
imp 1320 2007
imp 2008 89
imp 2009 89
imp 258 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 326
spec 991 590 1807
spec 2019 5 2020
mp 1372 2021 1807
mp 322 1994 2022
= 169 798
imp 2024 89
all 2025
imp 2026 89
imp 2027 297
all 2028
all 2029
* 1022 5
s 2031
= 740 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 112
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
imp 2045 89
imp 2030 2046
imp 2047 89
imp 2048 89
imp 258 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 326
spec 991 112 1807
spec 2058 1 2059
mp 1146 2060 1807
mp 326 2023 2061
mp 330 1986 2062
= 1 69
refl 59
law 2065
subst 2064 59 0 1807 2066
mp 1981 2063 2067
intro 2068
mp 1979 1980 2069
= 590 446
* 590 193
* 446 193
= 2072 2073
* 597 193
= 2075 2072
= 597 590
imp 2076 2077
* 765 193
= 2079 221
= 765 5
imp 2080 2081
all 2082
spec 229 590 1807
spec 2083 446 2084
spec 2078 1 2085
* 597 1
* 590 1
= 2087 2088
* 597 430
= 2090 1
* 69 590
* 446 69
* 430 597
= 2094 1
= 127 1
* 69 446
* 430 590
= 2098 1
* 17 446
* 5 2100
* 590 430
= 1 2102
= 2102 1
* 5 17
* 446 2105
* 17 112
* 590 2107
= 2108 1
* 446 17
* 5 2110
* 590 112
* 17 2112
= 2113 70
* 1 590
= 2088 2115
spec 66 446 1807
spec 2116 17 2117
refl 2111
law 2119
subst 2114 2110 2100 2118 2120
* 5 446
* 2122 17
* 17 590
* 2124 1
* 17 2088
= 2125 2126
* 148 1
* 112 59
= 2128 2129
all 2130
spec 86 5 1807
spec 2131 446 2132
spec 2127 17 2133
* 446 5
* 2135 17
* 590 17
* 2137 112
* 1 112
= 2138 2139
spec 2116 5 2117
refl 2136
law 2142
subst 2140 2135 2122 2141 2143
= 1 2138
* 2137 1
* 590 70
= 2146 2147
* 597 5
* 2149 1
* 597 59
= 2150 2151
all 2152
spec 86 446 1807
spec 2153 5 2154
spec 2148 17 2155
subst 2145 2136 2106 2156 2143
subst 2109 2136 2123 2144 2157
subst 2109 2123 2111 2134 2158
subst 2109 2111 2101 2121 2159
= 2102 2088
= 335 2139
spec 66 17 1807
spec 2162 5 2163
refl 2093
law 2165
subst 2161 69 2105 2164 2166
subst 2104 2106 2101 2160 2167
subst 2103 2093 2101 2168 2166
* 2105 446
* 2107 1
* 17 335
= 2171 2172
spec 2131 17 2132
spec 2173 446 2174
= 2098 2115
refl 2097
law 2177
subst 2176 69 2105 2164 2178
subst 2099 2170 2101 2175 2179
subst 2099 2101 2093 2169 2180
= 1 2098
= 637 2032
imp 2183 89
all 2184
imp 2185 89
+ 2037 127
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
imp 2194 89
imp 2030 2195
imp 2196 89
imp 2197 89
imp 258 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
+ 848 1
= 2207 1729
imp 2208 89
all 2209
imp 2210 89
+ 1734 590
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2219 89
imp 1726 2220
imp 2221 89
imp 2222 89
imp 258 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
+ 597 127
= 2232 765
+ 1187 1
= 2234 765
imp 2235 89
all 2236
imp 2237 89
= 446 0
imp 2238 2239
+ 765 1
= 2241 798
imp 2242 89
all 2243
imp 2244 89
+ 1179 112
= 2246 1084
v n17
= 169 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 297
all 2253
all 2254
s 1038
* 2256 5
s 2257
= 1046 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 446
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
imp 2271 89
imp 2255 2272
imp 2273 89
imp 2274 89
imp 258 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
v n16
= 169 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 297
all 2289
all 2290
s 1076
* 2292 5
s 2293
= 637 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 127
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 89
imp 2291 2308
imp 2309 89
imp 2310 89
imp 258 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
* 59 798
= 2320 17
imp 2321 89
imp 1146 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
imp 2327 89
imp 2283 2328
imp 2329 89
imp 2330 89
imp 2247 2331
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
imp 2245 2345
imp 2346 89
imp 2240 2347
imp 2348 89
+ 1321 1
= 2350 798
imp 2351 89
all 2352
imp 2353 89
= 590 0
imp 2354 2355
+ 798 1
= 2357 1036
imp 2358 89
all 2359
imp 2360 89
+ 1084 112
= 2362 1047
v n18
= 169 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 297
all 2369
all 2370
s 2284
* 2372 5
s 2373
= 1046 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 446
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2387 89
imp 2371 2388
imp 2389 89
imp 2390 89
imp 258 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
= 637 2258
imp 2400 89
all 2401
imp 2402 89
+ 2263 127
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2411 89
imp 2255 2412
imp 2413 89
imp 2414 89
imp 258 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
* 59 1036
= 2424 17
imp 2425 89
imp 1146 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 89
imp 2399 2432
imp 2433 89
imp 2434 89
imp 2363 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2361 2449
imp 2450 89
imp 2356 2451
imp 2452 89
+ 765 446
= 2454 798
= 1023 1087
imp 2456 89
all 2457
imp 2458 89
+ 1092 597
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 2467 89
imp 1083 2468
imp 2469 89
imp 2470 89
imp 258 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
* 335 590
= 2480 127
imp 1965 2481
imp 2231 2482
imp 2479 2483
imp 2455 2484
imp 2453 2485
+ 1727 1
= 2487 1036
imp 2488 89
all 2489
imp 2490 89
= 597 0
imp 2491 2492
+ 1036 1
= 2494 1179
imp 2495 89
all 2496
imp 2497 89
+ 1047 112
= 2499 1076
v n19
= 169 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 297
all 2506
all 2507
s 2248
* 2509 5
s 2510
= 1046 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 446
= 17 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
imp 2524 89
imp 2508 2525
imp 2526 89
imp 2527 89
imp 258 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
= 637 2374
imp 2537 89
all 2538
imp 2539 89
+ 2379 127
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 89
imp 2371 2549
imp 2550 89
imp 2551 89
imp 258 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
* 59 1179
= 2561 17
imp 2562 89
imp 1146 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
imp 2568 89
imp 2536 2569
imp 2570 89
imp 2571 89
imp 2500 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2498 2586
imp 2587 89
imp 2493 2588
imp 2589 89
+ 798 590
= 2591 1036
+ 1222 1
= 2593 1050
imp 2594 89
all 2595
imp 2596 89
+ 1055 765
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 1045 2606
imp 2607 89
imp 2608 89
imp 258 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 740 1189
imp 2618 89
all 2619
imp 2620 89
+ 1194 112
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 1186 2630
imp 2631 89
imp 2632 89
imp 258 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
* 59 597
= 2642 446
imp 2641 2643
imp 1112 2644
imp 2617 2645
imp 2592 2646
imp 2590 2647
all 2648
+ 1085 1
= 2650 1179
imp 2651 89
all 2652
imp 2653 89
= 765 0
imp 2654 2655
+ 1179 1
= 2657 1084
imp 2658 89
all 2659
imp 2660 89
+ 1076 112
= 2662 1038
v n20
= 169 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 297
all 2669
all 2670
s 2364
* 2672 5
s 2673
= 1046 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 446
= 17 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
imp 2687 89
imp 2671 2688
imp 2689 89
imp 2690 89
imp 258 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
= 637 2511
imp 2700 89
all 2701
imp 2702 89
+ 2516 127
= 17 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2703 2709
imp 2710 89
imp 2711 89
imp 2508 2712
imp 2713 89
imp 2714 89
imp 258 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
* 59 1084
= 2724 17
imp 2725 89
imp 1146 2726
imp 2727 89
imp 2728 89
imp 2723 2729
imp 2730 89
imp 2731 89
imp 2699 2732
imp 2733 89
imp 2734 89
imp 2663 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2661 2749
imp 2750 89
imp 2656 2751
imp 2752 89
+ 1036 597
= 2754 1179
= 1046 2294
imp 2756 89
all 2757
imp 2758 89
+ 2299 446
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 2767 89
imp 2291 2768
imp 2769 89
imp 2770 89
imp 258 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
= 637 1050
imp 2780 89
all 2781
imp 2782 89
+ 1055 127
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 89
imp 1045 2792
imp 2793 89
imp 2794 89
imp 258 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2018 1148
imp 2803 2804
imp 2779 2805
imp 2755 2806
imp 2753 2807
all 2808
all 2809
+ 1048 1
= 2811 1084
imp 2812 89
all 2813
imp 2814 89
= 798 0
imp 2815 2816
+ 1084 1
= 2818 1047
imp 2819 89
all 2820
imp 2821 89
+ 1038 112
= 2823 2284
v n21
= 169 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 297
all 2830
all 2831
s 2501
* 2833 5
s 2834
= 1046 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 446
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 89
imp 2832 2849
imp 2850 89
imp 2851 89
imp 258 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
= 637 2674
imp 2861 89
all 2862
imp 2863 89
+ 2679 127
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
imp 2872 89
imp 2671 2873
imp 2874 89
imp 2875 89
imp 258 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
* 59 1047
= 2885 17
imp 2886 89
imp 1146 2887
imp 2888 89
imp 2889 89
imp 2884 2890
imp 2891 89
imp 2892 89
imp 2860 2893
imp 2894 89
imp 2895 89
imp 2824 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2822 2910
imp 2911 89
imp 2817 2912
imp 2913 89
imp 1146 2321
imp 2319 2915
imp 2283 2916
imp 2247 2917
imp 2914 2918
all 2919
all 2920
all 2921
+ 2292 1
= 2923 1047
imp 2924 89
all 2925
imp 2926 89
imp 2927 1028
+ 1047 1
= 2929 1076
imp 2930 89
all 2931
imp 2932 89
+ 2284 112
= 2934 2248
v n22
= 169 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 297
all 2941
all 2942
s 2664
* 2944 5
s 2945
= 1046 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 446
= 17 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
imp 2959 89
imp 2943 2960
imp 2961 89
imp 2962 89
imp 258 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
= 637 2835
imp 2972 89
all 2973
imp 2974 89
+ 2840 127
= 17 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2975 2981
imp 2982 89
imp 2983 89
imp 2832 2984
imp 2985 89
imp 2986 89
imp 258 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 1152
imp 2996 89
imp 2997 89
imp 2971 2998
imp 2999 89
imp 3000 89
imp 2935 3001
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
imp 2933 3015
imp 3016 89
imp 2928 3017
imp 3018 89
imp 2423 1252
imp 2399 3020
imp 2363 3021
imp 3019 3022
all 3023
all 3024
all 3025
all 3026
+ 2256 1
= 3028 590
imp 3029 89
all 3030
imp 3031 89
imp 3032 1028
= 1030 1038
imp 3034 89
all 3035
imp 3036 89
= 1035 2364
v n23
= 169 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 297
all 3044
all 3045
s 2825
* 3047 5
s 3048
= 1046 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 446
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3046 3063
imp 3064 89
imp 3065 89
imp 258 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 1155
imp 3075 89
imp 3076 89
imp 3038 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3037 3091
imp 3092 89
imp 3033 3093
imp 3094 89
= 1177 1076
imp 2536 1253
imp 3096 3097
imp 3095 3098
all 3099
all 3100
all 3101
all 3102
all 3103
spec 1262 765 1807
spec 3104 597 3105
spec 3027 446 3106
spec 2922 127 3107
spec 2810 112 3108
spec 2649 17 3109
spec 2486 5 3110
mp 2349 3111 1807
mp 2233 3112 1807
mp 2231 3113 1807
mp 1348 3114 1807
mp 2206 3115 1807
subst 2182 2097 112 3116 2178
subst 2096 2097 2093 2181 3117
imp 2238 2355
imp 2319 2429
imp 3120 89
imp 3121 89
imp 2283 3122
imp 3123 89
imp 3124 89
imp 2247 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 2245 3139
imp 3140 89
imp 3119 3141
imp 3142 89
imp 2354 2492
imp 2423 2566
imp 3145 89
imp 3146 89
imp 2399 3147
imp 3148 89
imp 3149 89
imp 2363 3150
imp 3151 89
imp 3152 89
all 3153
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
imp 2361 3164
imp 3165 89
imp 3144 3166
imp 3167 89
* 335 597
= 3169 127
imp 1965 3170
imp 2231 3171
imp 2479 3172
imp 2455 3173
imp 3168 3174
imp 2491 2655
imp 2560 2729
imp 3177 89
imp 3178 89
imp 2536 3179
imp 3180 89
imp 3181 89
imp 2500 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 2498 3196
imp 3197 89
imp 3176 3198
imp 3199 89
= 1147 446
imp 2641 3201
imp 1112 3202
imp 2617 3203
imp 2592 3204
imp 3200 3205
all 3206
imp 2654 2816
imp 2723 2890
imp 3209 89
imp 3210 89
imp 2699 3211
imp 3212 89
imp 3213 89
imp 2663 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 2661 3228
imp 3229 89
imp 3208 3230
imp 3231 89
imp 2018 2321
imp 2803 3233
imp 2779 3234
imp 2755 3235
imp 3232 3236
all 3237
all 3238
= 1036 0
imp 2815 3240
* 59 1076
= 3242 17
imp 3243 89
imp 1146 3244
imp 3245 89
imp 3246 89
imp 2884 3247
imp 3248 89
imp 3249 89
imp 2860 3250
imp 3251 89
imp 3252 89
imp 2824 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 2822 3267
imp 3268 89
imp 3241 3269
imp 3270 89
imp 1146 2425
imp 2319 3272
imp 2283 3273
imp 2247 3274
imp 3271 3275
all 3276
all 3277
all 3278
spec 3027 590 3106
spec 3279 127 3280
spec 3239 112 3281
spec 3207 17 3282
spec 3175 5 3283
mp 3143 3284 1807
mp 2233 3285 1807
mp 2231 3286 1807
mp 1348 3287 1807
mp 2206 3288 1807
subst 2095 112 2093 3118 3289
* 5 2124
= 1 2094
* 2105 590
spec 2173 590 2174
* 1 597
= 2094 3295
refl 2092
law 3297
subst 3296 69 2105 2164 3298
subst 2095 3293 3291 3294 3299
subst 3292 2092 3291 3300 3298
* 590 2105
* 597 2107
= 3303 1
* 5 2137
* 597 112
* 17 3306
= 3307 70
= 2087 3295
spec 66 590 1807
spec 3309 17 3310
refl 3305
law 3312
subst 3308 2137 2124 3311 3313
* 5 590
* 3315 17
* 17 597
* 3317 1
* 17 2087
= 3318 3319
spec 2131 590 2132
spec 3320 17 3321
* 590 5
* 3323 17
* 597 17
* 3325 112
= 3326 2139
spec 3309 5 3310
refl 3324
law 3329
subst 3327 3323 3315 3328 3330
= 1 3326
* 3325 1
* 597 70
= 3333 3334
* 765 5
* 3336 1
* 765 59
= 3337 3338
all 3339
spec 86 590 1807
spec 3340 5 3341
spec 3335 17 3342
subst 3332 3324 3302 3343 3330
subst 3304 3324 3316 3331 3344
subst 3304 3316 3305 3322 3345
subst 3304 3305 3291 3314 3346
= 2090 2087
* 590 69
refl 3349
law 3350
subst 3348 69 2105 2164 3351
subst 2091 3302 3291 3347 3352
subst 2091 3291 2092 3301 3353
subst 2091 2092 2093 3290 3354
subst 2089 69 193 1807 3355
mp 2074 2086 3356
mp 2071 1807 3357
intro 3358
gen 3359
mp 1977 2070 3360
intro 3361
dne 3362
mp 1974 1807 3363
intro 3364
gen 3365
mp 1972 1973 3366
intro 3367
dne 3368
mp 1970 1807 3369
intro 3370
gen 3371
mp 1967 1968 3372
intro 3373
dne 3374
mp 1969 1807 3375
intro 3376
gen 3377
mp 1967 1968 3378
intro 3379
dne 3380
mp 37 1807 3381
intro 3382
gen 3383
mp 1310 1941 3384
intro 3385
dne 3386
mp 104 1807 3387
intro 3388
= 1 5
= 1046 127
imp 3391 89
all 3392
imp 3393 89
imp 3394 191
= 128 446
imp 3396 89
all 3397
imp 3398 89
= 1546 765
= 1046 1729
imp 3401 89
all 3402
imp 3403 89
+ 1734 446
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3404 3410
imp 3411 89
imp 3412 89
imp 1726 3413
imp 3414 89
imp 3415 89
imp 258 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 1643
imp 3425 89
imp 3426 89
imp 3400 3427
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
imp 3399 3441
imp 3442 89
imp 3395 3443
imp 3444 89
imp 3445 191
imp 3394 3446
= 2207 17
imp 3448 89
all 3449
imp 3450 89
imp 3451 191
= 25 590
imp 3453 89
all 3454
imp 3455 89
= 1177 798
= 1046 1087
imp 3458 89
all 3459
imp 3460 89
+ 1092 446
= 17 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3461 3467
imp 3468 89
imp 3469 89
imp 1083 3470
imp 3471 89
imp 3472 89
imp 258 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 1275
imp 3482 89
imp 3483 89
imp 3457 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3456 3498
imp 3499 89
imp 3452 3500
imp 3501 89
imp 3502 191
imp 3451 3503
all 3504
spec 1300 112 1807
spec 3505 17 3506
spec 3447 1 3507
mp 1305 3508 1807
mp 1427 3509 1807
refl 1
law 3511
subst 3390 1 0 3510 3512
spec 3447 5 3507
mp 1305 3514 1807
mp 1402 3515 1807
subst 1665 0 1 3513 3516
mp 104 1807 3517
intro 3518
mp 1928 3389 3519
intro 3520
dne 3521
intro 3522
intro 3523
gen 3524
gen 3525
gen 3526
gen 3527
mp 1433 1927 3528
intro 3529
mp 1268 1807 1807
intro 3531
intro 3532
mp 1295 1807 3533
intro 3534
dne 3535
mp 1267 3536 1807
intro 3537
intro 3538
gen 3539
gen 3540
gen 3541
mp 1301 3530 3542
intro 3543
mp 1173 1807 1807
intro 3545
intro 3546
mp 1175 1807 3547
intro 3548
dne 3549
spec 1032 112 1807
mp 1178 3551 1807
intro 3552
mp 1034 3550 3553
= 2097 112
= 2098 127
* 127 112
* 3557 597
= 3558 446
* 446 127
* 3560 765
= 3561 590
* 590 446
* 3563 798
= 3564 1
= 1 597
= 2234 1050
imp 3567 89
all 3568
imp 3569 89
+ 1055 798
= 17 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
imp 3578 89
imp 1045 3579
imp 3580 89
imp 3581 89
imp 258 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
= 2350 2294
imp 3591 89
all 3592
imp 3593 89
+ 2299 1036
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 89
imp 2291 3603
imp 3604 89
imp 3605 89
imp 258 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
= 740 2294
imp 3615 89
all 3616
imp 3617 89
+ 2299 112
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3618 3624
imp 3625 89
imp 3626 89
imp 2291 3627
imp 3628 89
imp 3629 89
imp 258 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
= 597 1
imp 3638 3639
imp 3614 3640
= 740 2258
imp 3642 89
all 3643
imp 3644 89
+ 2263 112
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 3653 89
imp 2255 3654
imp 3655 89
imp 3656 89
imp 258 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 104
imp 2423 3666
all 3667
spec 1020 1036 1807
spec 3668 590 3669
spec 3641 17 3670
mp 3590 3671 1807
mp 1075 3672 1807
refl 590
law 3674
subst 3566 590 17 3673 3675
* 1 446
* 3677 798
= 3678 112
= 1 590
= 2593 1087
imp 3681 89
all 3682
imp 3683 89
+ 1092 765
= 17 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3684 3690
imp 3691 89
imp 3692 89
imp 1083 3693
imp 3694 89
imp 3695 89
imp 258 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 740 1050
imp 3705 89
all 3706
imp 3707 89
+ 1055 112
= 17 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
imp 3716 89
imp 1045 3717
imp 3718 89
imp 3719 89
imp 258 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
= 590 1
imp 3728 3729
imp 3590 3730
imp 3638 104
imp 2319 3732
all 3733
spec 1020 798 1807
spec 3734 446 3735
spec 3731 5 3736
mp 3704 3737 1807
mp 1112 3738 1807
refl 446
law 3740
subst 3680 446 5 3739 3741
* 70 798
= 3743 112
= 1 446
= 1023 1323
imp 3746 89
all 3747
imp 3748 89
+ 1328 597
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3749 3755
imp 3756 89
imp 3757 89
imp 1320 3758
imp 3759 89
imp 3760 89
imp 258 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 2593 1729
imp 3770 89
all 3771
imp 3772 89
+ 1734 765
= 17 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
imp 3781 89
imp 1726 3782
imp 3783 89
imp 3784 89
imp 258 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
= 740 1729
imp 3794 89
all 3795
imp 3796 89
+ 1734 112
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 3805 89
imp 1726 3806
imp 3807 89
imp 3808 89
imp 258 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
= 446 1
imp 3817 3818
imp 3793 3819
= 740 1087
imp 3821 89
all 3822
imp 3823 89
+ 1092 112
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 89
imp 1083 3833
imp 3834 89
imp 3835 89
imp 258 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 104
imp 1112 3845
all 3846
spec 1020 597 1807
spec 3847 127 3848
spec 3820 1 3849
mp 3769 3850 1807
imp 589 297
all 3852
all 3853
* 380 5
s 3855
= 637 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 127
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3869 89
imp 3854 3870
imp 3871 89
imp 3872 89
imp 258 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
+ 798 597
= 1035 3882
+ 1 127
+ 1 765
= 3884 3885
= 127 765
imp 3886 3887
+ 1 446
= 3889 13
= 446 5
imp 3890 3891
all 3892
spec 46 112 1807
spec 3893 597 3894
spec 3888 798 3895
+ 1036 127
= 3897 1
+ 1036 765
= 1 3899
refl 3882
law 3901
subst 3900 3882 1036 1807 3902
subst 3898 1036 3882 3903 1807
mp 3883 3896 3904
subst 3881 112 597 3905 1807
mp 2018 3851 3906
refl 127
law 3908
subst 3745 127 1 3907 3909
subst 3744 1 127 3910 1807
subst 3679 5 446 3742 3911
subst 3565 17 590 3676 3912
intro 3913
mp 1148 1807 1807
intro 3915
intro 3916
mp 1150 1807 3917
intro 3918
dne 3919
mp 1148 3914 3920
intro 3921
mp 1146 1807 1807
intro 3923
intro 3924
mp 1150 1807 3925
intro 3926
dne 3927
mp 1146 3922 3928
intro 3929
mp 1151 1807 1807
intro 3931
intro 3932
mp 1153 1807 3933
intro 3934
dne 3935
mp 1151 3930 3936
intro 3937
mp 1112 1807 1807
intro 3939
intro 3940
mp 1153 1807 3941
intro 3942
dne 3943
mp 1112 3938 3944
intro 3945
mp 1154 1807 1807
intro 3947
intro 3948
mp 1156 1807 3949
intro 3950
dne 3951
mp 1154 3946 3952
intro 3953
mp 1075 1807 1807
intro 3955
intro 3956
mp 1156 1807 3957
intro 3958
dne 3959
mp 1075 3954 3960
intro 3961
mp 1157 1807 1807
intro 3963
intro 3964
mp 1159 1807 3965
intro 3966
dne 3967
mp 1157 3962 3968
intro 3969
mp 1037 1807 1807
intro 3971
intro 3972
mp 1159 1807 3973
intro 3974
dne 3975
mp 1037 3970 3976
intro 3977
mp 1160 3978 1807
mp 3562 1807 3979
intro 3980
gen 3981
mp 1162 1807 3982
intro 3983
dne 3984
mp 3559 1807 3985
intro 3986
gen 3987
mp 1165 1807 3988
intro 3989
dne 3990
mp 3556 1807 3991
intro 3992
gen 3993
mp 1168 1807 3994
intro 3995
dne 3996
mp 3555 1807 3997
intro 3998
gen 3999
mp 1171 3554 4000
intro 4001
dne 4002
intro 4003
intro 4004
intro 4005
intro 4006
intro 4007
gen 4008
gen 4009
gen 4010
gen 4011
gen 4012
gen 4013
gen 4014
mp 1263 3544 4015
intro 4016
= 169 1022
imp 4018 89
all 4019
imp 4020 89
imp 4021 297
all 4022
all 4023
s 638
* 4025 5
s 4026
= 637 4027
imp 4028 89
all 4029
imp 4030 89
* 1 4027
+ 4032 127
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
imp 4040 89
imp 4024 4041
imp 4042 89
imp 4043 89
imp 258 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
= 740 4027
imp 4053 89
all 4054
imp 4055 89
+ 4032 112
= 17 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
imp 4064 89
imp 4024 4065
imp 4066 89
imp 4067 89
imp 258 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 104
imp 4052 4077
all 4078
all 4079
imp 1020 4080
all 4081
= 637 245
imp 4083 89
all 4084
imp 4085 89
+ 250 127
= 17 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4086 4092
imp 4093 89
imp 4094 89
imp 300 4095
imp 4096 89
imp 4097 89
imp 258 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 917 104
imp 4106 4107
all 4108
all 4109
ind 1020
spec 919 1 1807
mp 917 4112 1807
subst 3390 1 51 4113 3512
spec 919 5 1807
mp 4106 4115 1807
subst 1665 51 1 4114 4116
intro 4117
intro 4118
gen 4119
gen 4120
mp 4110 4111 4121
= 17 385
imp 4123 89
imp 1146 4124
imp 4125 89
imp 4126 89
all 4127
= 169 1222
imp 4129 89
all 4130
imp 4131 89
imp 4132 297
all 4133
all 4134
s 848
* 4136 5
s 4137
= 740 4138
imp 4139 89
all 4140
imp 4141 89
* 1 4138
+ 4143 112
= 17 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4142 4149
imp 4150 89
imp 4151 89
imp 4135 4152
imp 4153 89
imp 4154 89
imp 258 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
= 5 646
imp 4164 89
imp 2057 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4163 4170
spec 988 17 1807
spec 4171 5 4172
mp 4052 4173 1807
= 17 646
imp 4175 89
imp 2057 4176
imp 4177 89
imp 4178 89
all 4179
= 637 4138
imp 4181 89
all 4182
imp 4183 89
+ 4143 127
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4184 4190
imp 4191 89
imp 4192 89
imp 4135 4193
imp 4194 89
imp 4195 89
imp 258 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
= 169 1187
imp 4205 89
all 4206
imp 4207 89
imp 4208 297
all 4209
all 4210
s 1022
* 4212 5
s 4213
= 740 4214
imp 4215 89
all 4216
imp 4217 89
* 1 4214
+ 4219 112
= 17 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4218 4225
imp 4226 89
imp 4227 89
imp 4211 4228
imp 4229 89
imp 4230 89
imp 258 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
* 638 1
= 5 4240
imp 4241 89
imp 1965 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4239 4247
spec 988 112 1807
spec 4248 5 4249
mp 4204 4250 1807
* 638 17
= 4252 1
= 1 112
mp 4175 1807 1807
intro 4255
intro 4256
mp 4177 1807 4257
intro 4258
dne 4259
refl 17
law 4261
subst 4254 17 646 4260 4262
= 4252 4240
= 1046 1224
imp 4265 89
all 4266
imp 4267 89
+ 1229 446
= 17 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
imp 4276 89
imp 1221 4277
imp 4278 89
imp 4279 89
imp 258 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 1965 1665
imp 4288 4289
imp 2641 104
imp 1372 4291
all 4292
spec 4293 5 1807
spec 4290 1 4294
= 112 643
imp 4296 89
imp 2206 4297
mp 2206 1807 1807
intro 4299
intro 4300
mp 4298 1807 4301
intro 4302
dne 4303
mp 2206 4295 4304
mp 2057 1807 1807
intro 4306
intro 4307
mp 4177 1807 4308
intro 4309
dne 4310
mp 2057 4305 4311
refl 643
law 4313
subst 4264 5 1 4312 4314
subst 4253 646 17 4263 4315
mp 4296 1807 1807
intro 4317
intro 4318
mp 4298 1807 4319
intro 4320
dne 4321
subst 2096 643 17 4316 4322
mp 1969 1807 4323
intro 4324
gen 4325
mp 4180 4251 4326
intro 4327
dne 4328
mp 37 1807 4329
intro 4330
gen 4331
mp 4128 4174 4332
intro 4333
dne 4334
intro 4335
intro 4336
gen 4337
gen 4338
intro 4339
gen 4340
mp 4082 4122 4341
mp 1021 4017 4342
intro 4343
imp 944 326
all 4345
imp 991 4346
all 4347
imp 917 326
all 4349
ind 991
spec 317 0 1807
subst 326 51 1 4114 4352
intro 4353
gen 4354
mp 4350 4351 4355
= 5 385
imp 4357 89
imp 1146 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4076 4363
spec 988 5 1807
spec 4364 1 4365
mp 944 4366 1807
= 1 17
refl 5
law 4369
subst 4368 5 979 1807 4370
= 313 380
imp 4372 89
all 4373
imp 4374 89
= 313 636
imp 4376 89
all 4377
imp 4378 89
= 313 643
imp 4380 89
all 4381
imp 4382 89
imp 326 4383
imp 4379 4384
spec 333 168 1807
spec 4385 1 4386
spec 317 17 1807
mp 4375 4387 4388
imp 1146 326
spec 4390 1 1807
mp 978 4391 1807
mp 326 4389 4392
subst 326 979 5 4371 4393
intro 4394
mp 980 1807 1807
intro 4396
intro 4397
mp 982 1807 4398
intro 4399
dne 4400
mp 980 4395 4401
intro 4402
mp 978 1807 1807
intro 4404
intro 4405
mp 982 1807 4406
intro 4407
dne 4408
mp 978 4403 4409
intro 4410
mp 983 4411 1807
mp 322 1807 4412
intro 4413
gen 4414
mp 985 4367 4415
intro 4416
dne 4417
intro 4418
gen 4419
intro 4420
gen 4421
mp 4348 4356 4422
mp 992 4344 4423
intro 4424
imp 4128 89
= 112 646
imp 4427 89
imp 2057 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
s 4252
= 7 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 5
= 112 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
imp 4447 89
all 4448
= 446 270
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 268 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
all 4459
spec 417 5 1807
spec 4460 1 4461
spec 415 112 4462
= 127 4240
imp 4464 89
imp 1965 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
spec 4468 1 1807
= 127 251
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 249 4476
imp 4477 89
= 590 270
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 268 4483
imp 4484 89
= 590 289
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 287 4490
imp 4491 89
imp 4485 4492
imp 1116 4493
all 4494
all 4495
= 169 1121
imp 4497 89
all 4498
imp 4499 89
+ 1126 17
= 127 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 4508 89
imp 4496 4509
imp 4510 89
imp 4511 89
imp 4478 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
spec 2055 17 1807
* 51 17
s 4519
= 243 4520
imp 4521 89
all 4522
imp 4523 89
* 1 4520
+ 4525 51
= 112 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4524 4531
imp 4532 89
* 281 127
s 4534
= 280 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 278
= 446 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
imp 822 4548
imp 948 4549
all 4550
all 4551
imp 4552 4448
imp 4553 89
imp 4554 89
imp 4533 4555
imp 4556 89
spec 4515 5 1807
mp 4533 1807 1807
= 740 1222
imp 4560 89
all 4561
imp 4562 89
= 7 462
imp 4564 89
all 4565
imp 4566 89
* 1 462
+ 4568 5
= 590 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
+ 3856 1
s 380
* 4578 446
s 4579
= 4577 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 3855
= 590 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 4576 4593
imp 4563 4594
* 281 590
s 4596
= 280 4597
imp 4598 89
all 4599
imp 4600 89
* 1 4597
+ 4602 278
= 597 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4601 4608
imp 4609 89
imp 606 4610
imp 4208 4611
all 4612
spec 4613 5 1807
spec 4595 1 4614
+ 597 1
= 4616 1022
imp 4617 89
all 4618
imp 4619 89
= 740 765
imp 4621 89
all 4622
imp 4623 89
= 2241 5
imp 4625 89
all 4626
imp 4627 89
= 740 5
imp 4629 89
all 4630
imp 4631 89
imp 4628 4632
imp 4624 4633
= 637 17
imp 4635 89
all 4636
imp 4637 89
= 637 5
imp 4639 89
all 4640
imp 4641 89
imp 108 4642
imp 4638 4643
all 4644
spec 125 6 1807
spec 4645 590 4646
spec 4634 848 4647
mp 948 4648 1807
spec 102 590 1807
mp 4620 4649 4650
mp 4021 4615 4651
mp 822 4652 1807
intro 4653
intro 4654
gen 4655
gen 4656
mp 4552 1807 4657
mp 4447 4658 1807
intro 4659
mp 4554 4559 4660
intro 4661
mp 4557 4558 4662
intro 4663
mp 4517 4518 4664
intro 4665
mp 2057 1807 4666
+ 953 1
* 4025 17
s 4669
= 4668 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 952
= 112 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
= 637 4670
imp 4684 89
all 4685
imp 4686 89
+ 4675 127
= 112 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
* 4136 112
s 4696
= 1046 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 446
= 127 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
= 7 4697
imp 4711 89
all 4712
imp 4713 89
+ 4702 5
= 127 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 2096
imp 4710 4723
* 4212 127
s 4725
= 169 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 17
= 446 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
= 7 4726
imp 4740 89
all 4741
imp 4742 89
+ 4731 5
= 446 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4751 104
imp 4739 4752
all 4753
= 169 462
imp 4755 89
all 4756
imp 4757 89
+ 4568 17
= 590 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
imp 4576 104
imp 4766 4767
all 4768
all 4769
= 597 540
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 538 4775
imp 4776 89
= 597 692
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 691 4782
imp 4783 89
imp 4784 104
imp 4777 4785
all 4786
all 4787
all 4788
spec 705 17 1807
spec 4789 5 4790
spec 4770 636 4791
spec 4754 112 4792
spec 4724 646 4793
mp 4695 4794 1807
= 1046 638
imp 4796 89
all 4797
imp 4798 89
= 2207 848
imp 4800 89
all 4801
imp 4802 89
* 848 112
s 4804
= 7 4805
imp 4806 89
all 4807
imp 4808 89
* 1 4805
+ 4810 5
= 127 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
+ 1121 1
= 4819 4697
imp 4820 89
all 4821
imp 4822 89
+ 4702 1120
= 127 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4818 4831
imp 4803 4832
imp 4021 4549
all 4834
spec 4835 127 1807
spec 4833 1 4836
spec 92 636 1807
mp 4799 4837 4838
mp 4447 4839 1807
mp 4683 4795 4840
mp 4427 4667 4841
intro 4842
mp 4430 4471 4843
intro 4844
mp 4470 1807 4845
intro 4846
gen 4847
mp 4449 4463 4848
intro 4849
dne 4850
intro 4851
mp 932 1807 1807
intro 4853
intro 4854
mp 934 1807 4855
intro 4856
dne 4857
mp 932 4852 4858
intro 4859
mp 855 1807 1807
intro 4861
intro 4862
mp 934 1807 4863
intro 4864
dne 4865
mp 855 4860 4866
intro 4867
mp 935 1807 1807
intro 4869
intro 4870
mp 937 1807 4871
intro 4872
dne 4873
mp 935 4868 4874
intro 4875
mp 258 1807 1807
intro 4877
intro 4878
mp 937 1807 4879
intro 4880
dne 4881
mp 258 4876 4882
intro 4883
mp 938 4884 1807
mp 4433 1807 4885
intro 4886
gen 4887
mp 940 1807 4888
intro 4889
dne 4890
mp 4426 1807 4891
intro 4892
gen 4893
mp 943 1807 4894
intro 4895
dne 4896
intro 4897
gen 4898
gen 4899
mp 989 4425 4900
intro 4901
= 5 51
= 17 51
= 637 4520
imp 4905 89
all 4906
imp 4907 89
+ 4525 127
= 112 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4908 4914
imp 4915 89
= 7 4520
imp 4917 89
all 4918
imp 4919 89
+ 4525 5
= 112 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
= 112 1
imp 4928 4929
imp 4916 4930
* 51 112
s 4932
= 169 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 17
= 127 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
= 7 4933
imp 4947 89
all 4948
imp 4949 89
+ 4938 5
= 127 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 104
imp 4946 4959
all 4960
= 590 540
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 538 4966
imp 4967 89
= 590 692
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 691 4973
imp 4974 89
imp 4975 104
imp 4968 4976
all 4977
all 4978
all 4979
spec 705 5 1807
spec 4980 1 4981
spec 703 0 4982
spec 4961 17 4983
spec 4931 51 4984
mp 905 4985 1807
mp 258 4986 1807
intro 4987
mp 905 1807 1807
intro 4989
intro 4990
mp 907 1807 4991
intro 4992
dne 4993
mp 905 4988 4994
intro 4995
mp 300 1807 1807
intro 4997
intro 4998
mp 907 1807 4999
intro 5000
dne 5001
mp 300 4996 5002
intro 5003
mp 908 1807 1807
intro 5005
intro 5006
mp 910 1807 5007
intro 5008
dne 5009
mp 908 5004 5010
intro 5011
mp 910 1807 4879
intro 5013
dne 5014
mp 258 5012 5015
intro 5016
mp 911 5017 1807
mp 4904 1807 5018
intro 5019
gen 5020
mp 913 1807 5021
intro 5022
dne 5023
mp 4903 1807 5024
intro 5025
gen 5026
mp 916 1807 5027
intro 5028
dne 5029
intro 5030
gen 5031
mp 920 4902 5032
intro 5033
imp 944 89
all 5035
imp 5036 89
imp 892 5037
all 5038
imp 917 89
all 5040
imp 5041 89
ind 892
spec 5040 51 1807
mp 312 5044 1807
intro 5045
mp 5042 5043 5046
imp 4076 89
all 5048
imp 5049 89
spec 5048 58 1807
* 638 112
s 5052
+ 5053 1
= 5054 4027
imp 5055 89
all 5056
imp 5057 89
+ 4032 5052
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5058 5064
imp 5065 89
imp 5066 89
imp 4024 5067
imp 5068 89
imp 5069 89
imp 258 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 978 5078
spec 888 5 1807
spec 5079 1 5080
mp 847 5081 1807
mp 886 5051 5082
intro 5083
mp 5050 1807 5084
intro 5085
gen 5086
mp 891 1807 5087
intro 5088
dne 5089
intro 5090
gen 5091
mp 5039 5047 5092
mp 893 5034 5093
intro 5094
* 638 127
s 5096
+ 5097 1
= 5098 4027
imp 5099 89
all 5100
imp 5101 89
+ 4032 5096
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 4024 5111
imp 5112 89
imp 5113 89
imp 258 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
* 848 446
s 5123
+ 5124 1
= 5125 4138
imp 5126 89
all 5127
imp 5128 89
+ 4143 5123
= 17 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5129 5135
imp 5136 89
imp 5137 89
imp 4135 5138
imp 5139 89
imp 5140 89
imp 258 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
= 7 459
imp 5150 89
all 5151
imp 5152 89
* 1 459
+ 5154 5
= 590 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
imp 5162 277
imp 4132 5163
all 5164
all 5165
imp 5166 89
imp 5137 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 606 277
imp 4208 5175
all 5176
all 5177
imp 5178 89
imp 4227 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
* 380 17
= 798 767
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 764 5193
imp 5194 89
imp 5195 277
imp 758 5196
all 5197
all 5198
imp 5199 89
imp 754 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
all 5208
all 5209
spec 790 5 1807
spec 5210 1 5211
spec 788 380 5212
spec 5187 5188 5213
* 1022 590
s 5215
+ 5216 1
= 5217 4214
imp 5218 89
all 5219
imp 5220 89
+ 4219 5215
= 17 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5221 5227
imp 5228 89
imp 5229 89
imp 4211 5230
imp 5231 89
imp 5232 89
imp 258 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
= 169 1321
imp 5242 89
all 5243
imp 5244 89
imp 5245 297
all 5246
all 5247
* 1222 597
s 5249
+ 5250 1
s 1222
* 5252 5
s 5253
= 5251 5254
imp 5255 89
all 5256
imp 5257 89
* 1 5254
+ 5259 5249
= 17 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5258 5265
imp 5266 89
imp 5267 89
imp 5248 5268
imp 5269 89
imp 5270 89
imp 258 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
= 112 251
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 249 5284
imp 5285 89
= 446 289
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 287 5291
imp 5292 89
imp 4456 5293
imp 4208 5294
all 5295
all 5296
= 112 5222
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5221 5302
imp 5303 89
imp 5304 89
imp 5297 5305
imp 5306 89
imp 5307 89
imp 5286 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
spec 5277 5 1807
spec 5311 1 1807
= 243 4933
imp 5316 89
all 5317
imp 5318 89
+ 4938 51
= 127 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
= 313 848
imp 5328 89
all 5329
imp 5330 89
= 313 1022
imp 5332 89
all 5333
imp 5334 89
* 51 127
s 5336
= 7 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 5
= 446 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
imp 5350 4928
imp 5335 5351
spec 5165 0 1807
spec 5352 51 5353
spec 317 446 1807
mp 5331 5354 5355
mp 5327 5356 1807
mp 258 1807 5357
= 5 597
imp 5359 89
* 281 446
s 5361
= 280 5362
imp 5363 89
all 5364
imp 5365 89
* 1 5362
+ 5367 278
= 590 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5366 5373
imp 5374 89
+ 281 1
= 5376 1222
imp 5377 89
all 5378
imp 5379 89
+ 4578 1
= 5381 1187
imp 5382 89
all 5383
imp 5384 89
* 4578 590
s 5386
= 7 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 5
= 597 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
* 4578 127
s 5401
= 7 5402
imp 5403 89
all 5404
imp 5405 89
* 1 5402
+ 5407 5
= 446 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
imp 5400 5415
imp 5385 5416
imp 774 5162
imp 5245 5418
all 5419
spec 5420 6 1807
spec 5417 58 5421
= 5381 6
imp 5423 89
all 5424
imp 5425 89
imp 4632 5426
spec 175 6 1807
spec 5427 597 5428
mp 1116 5429 1807
mp 5380 5422 5430
= 740 798
imp 5432 89
all 5433
imp 5434 89
* 380 590
s 5436
= 7 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 5
= 597 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
= 4577 5387
imp 5451 89
all 5452
imp 5453 89
+ 5392 3855
= 597 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 5450 5462
imp 5435 5463
* 281 597
s 5465
= 280 5466
imp 5467 89
all 5468
imp 5469 89
* 1 5466
+ 5471 278
= 765 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5470 5477
imp 5478 89
imp 774 5479
imp 1218 5480
all 5481
spec 5482 5 1807
spec 5464 1 5483
mp 1116 5484 1807
all 5420
= 169 1727
imp 5487 89
all 5488
imp 5489 89
imp 5490 808
all 5491
all 5492
= 740 1187
imp 5494 89
all 5495
imp 5496 89
imp 699 5450
imp 5497 5498
imp 5493 5499
= 169 1085
imp 5501 89
all 5502
imp 5503 89
* 168 798
s 5505
= 7 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 5
= 1036 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
imp 5519 774
imp 5504 5520
all 5521
all 5522
imp 5162 774
imp 5245 5524
imp 5523 5525
all 5526
* 168 1036
s 5528
= 7 5529
imp 5530 89
all 5531
imp 5532 89
* 1 5529
+ 5534 5
= 1179 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5533 5540
imp 5541 89
imp 5542 807
imp 589 5543
all 5544
all 5545
imp 606 807
imp 815 5547
imp 5546 5548
all 5549
all 5550
* 168 1179
s 5552
= 7 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 5
= 1084 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
= 1036 599
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 596 5571
imp 5572 89
imp 5566 5573
imp 589 5574
all 5575
all 5576
= 765 718
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 716 5582
imp 5583 89
imp 5584 5519
imp 815 5585
imp 5577 5586
all 5587
all 5588
all 5589
* 168 1084
s 5591
= 7 5592
imp 5593 89
all 5594
imp 5595 89
* 1 5592
+ 5597 5
= 1047 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5596 5603
imp 5604 89
imp 5605 606
imp 589 5606
all 5607
all 5608
imp 822 5542
imp 815 5610
imp 5609 5611
all 5612
all 5613
all 5614
all 5615
= 1076 800
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 797 5621
imp 5622 89
imp 5623 606
imp 589 5624
all 5625
all 5626
= 1084 599
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 596 5632
imp 5633 89
imp 822 5634
imp 815 5635
imp 5627 5636
all 5637
all 5638
all 5639
all 5640
all 5641
spec 831 446 1807
spec 5642 127 5643
spec 5616 112 5644
spec 5590 17 5645
spec 5551 1022 5646
spec 5527 5 5647
spec 5500 1 5648
mp 5486 5649 1807
mp 4132 5650 1807
mp 277 5651 1807
mp 5162 5485 5652
mp 5375 5431 5653
intro 5654
= 25 765
imp 5656 89
all 5657
imp 5658 89
imp 1665 89
imp 5660 4632
imp 121 5661
spec 210 5 1807
spec 5662 597 5663
= 740 6
imp 5665 89
all 5666
imp 5667 89
imp 5668 121
spec 349 5 1807
spec 5669 597 5670
mp 4132 5671 1807
mp 5659 5664 5672
mp 5360 5673 1807
mp 1116 5655 5674
mp 296 1807 5675
intro 5676
* 6 17
s 5678
+ 5679 1
s 6
* 5681 127
s 5682
= 5680 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 5678
= 446 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
subst 4368 5 597 1807 4370
+ 1189 1
s 1187
* 5699 127
s 5700
= 5698 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 1188
= 446 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
* 1222 112
s 5715
= 7 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 5
= 127 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
= 1023 5716
imp 5730 89
all 5731
imp 5732 89
+ 5721 597
= 127 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
* 1187 127
s 5742
= 2593 5743
imp 5744 89
all 5745
imp 5746 89
* 1 5743
+ 5748 765
= 446 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5747 5754
imp 5755 89
= 7 5743
imp 5757 89
all 5758
imp 5759 89
+ 5748 5
= 446 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5760 5766
imp 5767 89
imp 5768 3639
imp 5756 5769
* 1321 446
s 5771
= 169 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 17
= 590 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
= 7 5772
imp 5786 89
all 5787
imp 5788 89
+ 5777 5
= 590 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5789 5795
imp 5796 89
imp 5797 104
imp 5785 5798
all 5799
= 169 5437
imp 5801 89
all 5802
imp 5803 89
+ 5442 17
= 597 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
imp 5450 104
imp 5812 5813
all 5814
all 5815
= 765 540
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 538 5821
imp 5822 89
= 765 692
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 691 5828
imp 5829 89
imp 5830 104
imp 5823 5831
all 5832
all 5833
all 5834
spec 705 112 1807
spec 5835 17 5836
spec 5816 597 5837
spec 5800 590 5838
spec 5770 1 5839
* 1222 446
s 5841
= 1023 5842
imp 5843 89
all 5844
imp 5845 89
* 1 5842
+ 5847 597
= 590 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5846 5853
imp 5854 89
= 2593 1222
imp 5856 89
all 5857
imp 5858 89
= 2234 1187
imp 5860 89
all 5861
imp 5862 89
* 1187 590
s 5864
= 7 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 5
= 597 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
imp 5878 5768
imp 5863 5879
spec 5420 597 1807
spec 5880 590 5881
spec 92 1022 1807
mp 5859 5882 5883
mp 5855 5884 1807
mp 5741 5840 5885
= 169 503
imp 5887 89
all 5888
imp 5889 89
* 1 503
+ 5891 17
= 446 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
subst 5899 5 597 1807 1807
mp 5729 5886 5900
subst 5714 590 1 5901 1807
subst 5696 597 5 5697 5902
mp 296 1807 5903
intro 5904
mp 5360 5677 5905
intro 5906
dne 5907
intro 5908
intro 5909
gen 5910
gen 5911
mp 4135 1807 5912
mp 5137 5913 1807
intro 5914
mp 5140 5358 5915
intro 5916
mp 5143 5315 5917
intro 5918
mp 5313 5314 5919
intro 5920
intro 5921
mp 5166 1807 1807
intro 5923
intro 5924
mp 5168 1807 5925
intro 5926
dne 5927
mp 5166 5922 5928
intro 5929
mp 5137 1807 1807
intro 5931
intro 5932
mp 5168 1807 5933
intro 5934
dne 5935
mp 5137 5930 5936
intro 5937
mp 5169 5938 1807
mp 5279 1807 5939
intro 5940
gen 5941
mp 5171 1807 5942
intro 5943
dne 5944
mp 5241 1807 5945
intro 5946
gen 5947
mp 5174 5214 5948
intro 5949
dne 5950
intro 5951
mp 754 1807 1807
intro 5953
intro 5954
mp 837 1807 5955
intro 5956
dne 5957
mp 754 5952 5958
intro 5959
mp 835 1807 1807
intro 5961
intro 5962
mp 837 1807 5963
intro 5964
dne 5965
mp 835 5960 5966
intro 5967
mp 838 1807 1807
intro 5969
intro 5970
mp 840 1807 5971
intro 5972
dne 5973
mp 838 5968 5974
intro 5975
mp 840 1807 4879
intro 5977
dne 5978
mp 258 5976 5979
intro 5980
mp 841 5981 1807
mp 5149 1807 5982
intro 5983
gen 5984
mp 843 1807 5985
intro 5986
dne 5987
mp 5122 1807 5988
intro 5989
gen 5990
mp 846 1807 5991
intro 5992
dne 5993
intro 5994
gen 5995
gen 5996
mp 889 5095 5997
intro 5998
* 380 597
s 6000
= 7 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 5
= 765 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
imp 6014 89
all 6015
imp 807 89
all 6017
imp 6018 89
= 1036 270
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 268 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
all 6029
spec 417 590 1807
spec 6030 446 6031
spec 6019 5 6032
= 169 6001
imp 6034 89
all 6035
imp 6036 89
+ 6006 17
= 765 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
* 636 765
s 6046
= 7 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 5
= 798 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
* 636 590
s 6061
= 169 6062
imp 6063 89
all 6064
imp 6065 89
* 1 6062
+ 6067 17
= 597 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
= 7 6062
imp 6076 89
all 6077
imp 6078 89
+ 6067 5
= 597 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 104
imp 6075 6088
* 638 597
s 6090
= 169 6091
imp 6092 89
all 6093
imp 6094 89
* 1 6091
+ 6096 17
= 765 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
= 7 6091
imp 6105 89
all 6106
imp 6107 89
+ 6096 5
= 765 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 104
imp 6104 6117
all 6118
* 380 765
s 6120
= 169 6121
imp 6122 89
all 6123
imp 6124 89
* 1 6121
+ 6126 17
= 798 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6125 6132
imp 6133 89
= 7 6121
imp 6135 89
all 6136
imp 6137 89
+ 6126 5
= 798 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6138 6144
imp 6145 89
imp 6146 104
imp 6134 6147
all 6148
all 6149
= 1036 540
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 538 6155
imp 6156 89
= 1036 692
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 691 6162
imp 6163 89
imp 6164 104
imp 6157 6165
all 6166
all 6167
all 6168
spec 705 446 1807
spec 6169 127 6170
spec 6150 17 6171
spec 6119 1 6172
spec 6089 5 6173
= 740 127
imp 6175 89
all 6176
imp 6177 89
= 637 446
imp 6179 89
all 6180
imp 6181 89
imp 6060 6087
imp 6182 6183
imp 758 5520
all 6185
spec 6186 17 1807
spec 6184 1 6187
mp 6178 6188 1807
mp 6014 6189 1807
mp 4576 6174 6190
mp 4766 6191 1807
subst 6060 1 5 6192 1807
mp 6045 1807 6193
intro 6194
gen 6195
mp 6016 6033 6196
intro 6197
dne 6198
intro 6199
intro 6200
intro 6201
gen 6202
gen 6203
gen 6204
gen 6205
gen 6206
gen 6207
gen 6208
mp 832 5999 6209
intro 6210
imp 445 365
imp 326 6212
all 6213
+ 446 17
+ 6215 1
= 6216 5
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6223 89
imp 326 6224
imp 6225 89
imp 6226 89
all 6227
+ 1312 1
= 6229 5
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 368 6234
imp 6235 89
imp 6236 89
imp 326 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
spec 378 113 1807
spec 6242 5 6243
imp 807 277
imp 948 6245
all 6246
all 6247
imp 6248 89
imp 1004 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 774 725
imp 758 6258
all 6259
all 6260
imp 6261 89
all 6262
= 1676 5
imp 6264 89
all 6265
imp 6266 89
imp 1937 365
imp 326 6268
all 6269
= 1030 5
imp 6271 89
all 6272
imp 6273 89
imp 807 725
imp 948 6275
all 6276
all 6277
imp 6278 89
all 6279
imp 6280 89
imp 6274 6281
imp 6270 6282
imp 326 6283
= 4616 5
imp 6285 89
all 6286
imp 6287 89
imp 5519 725
imp 589 6289
all 6290
all 6291
imp 6292 89
all 6293
imp 6294 89
imp 6288 6295
imp 368 6296
imp 326 6297
all 6298
= 1179 599
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 596 6304
imp 6305 89
imp 6306 725
imp 589 6307
all 6308
all 6309
imp 6310 89
all 6311
imp 6312 89
imp 4628 6313
imp 368 6314
imp 326 6315
all 6316
all 6317
spec 738 127 1807
spec 6318 112 6319
spec 6299 17 6320
spec 6284 1 6321
mp 326 6322 1807
mp 6214 6323 1807
= 1676 6215
imp 6325 89
all 6326
imp 6327 89
= 1030 1312
imp 6329 89
all 6330
imp 6331 89
imp 6233 6274
imp 6332 6333
= 4616 17
imp 6335 89
all 6336
imp 6337 89
imp 108 6288
imp 6338 6339
all 6340
+ 127 5
spec 125 127 1807
spec 6341 6342 6343
spec 6334 1 6344
= 6342 6342
spec 6326 5 1807
refl 6342
law 6348
mp 6346 6347 6349
intro 6350
mp 6328 6345 6351
mp 6220 6352 1807
mp 6267 6324 6353
= 1046 1121
imp 6355 89
all 6356
imp 6357 89
+ 1126 446
= 17 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 5519 277
imp 1116 6367
all 6368
all 6369
imp 6370 89
imp 6366 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
= 637 5053
imp 6380 89
all 6381
imp 6382 89
* 1 5053
+ 6384 127
= 5 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
= 127 5155
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 5153 6397
imp 6398 89
= 112 5155
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 5153 6404
imp 6405 89
imp 6399 6406
imp 948 6407
all 6408
all 6409
imp 6410 89
imp 6392 6411
imp 6412 89
imp 6413 89
all 6414
imp 1937 494
imp 326 6416
all 6417
= 8 590
imp 6419 89
all 6420
imp 6421 89
imp 6422 575
imp 326 6423
all 6424
* 848 127
s 6426
= 169 6427
imp 6428 89
all 6429
imp 6430 89
* 1 6427
+ 6432 17
= 5 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6431 6438
imp 6439 89
= 446 599
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 596 6445
imp 6446 89
imp 6447 613
imp 1116 6448
all 6449
all 6450
imp 6451 89
imp 6440 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 361 6457
imp 6425 6458
imp 571 6459
imp 361 450
imp 326 6461
all 6462
= 5 4759
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 4758 6468
imp 6469 89
= 590 767
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 764 6475
imp 6476 89
= 112 767
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 764 6482
imp 6483 89
imp 6477 6484
imp 589 6485
all 6486
all 6487
imp 6488 89
imp 6470 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 445 6494
imp 6463 6495
imp 441 6496
all 6497
spec 629 1 1807
spec 628 5 6499
spec 6498 112 6500
spec 6460 17 6501
mp 322 6502 1807
mp 6418 6503 1807
= 6229 17
imp 6505 89
all 6506
imp 6507 89
= 113 1312
imp 6509 89
all 6510
imp 6511 89
= 128 2232
imp 6513 89
all 6514
imp 6515 89
+ 2232 1
= 6517 5
imp 6518 89
all 6519
imp 6520 89
imp 6521 710
imp 6516 6522
= 1676 17
imp 6524 89
all 6525
imp 6526 89
imp 108 6267
imp 6527 6528
all 6529
spec 125 17 1807
spec 6530 6215 6531
spec 6523 5 6532
+ 17 446
= 6534 6215
spec 6510 446 1807
+ 1 112
= 113 6537
spec 15 17 1807
spec 6538 446 6539
mp 6535 6536 6540
intro 6541
mp 6512 6533 6542
mp 6508 6543 1807
mp 117 6504 6544
= 2207 2032
imp 6546 89
all 6547
imp 6548 89
+ 2037 590
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 5542 277
imp 2027 6558
all 6559
all 6560
imp 6561 89
imp 6557 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
spec 6568 1 1807
imp 807 6406
imp 948 6572
all 6573
all 6574
imp 6575 89
imp 6392 6576
imp 6577 89
spec 6374 17 1807
mp 6392 1807 1807
= 446 5443
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 5441 6585
imp 6586 89
= 127 5443
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 5441 6592
imp 6593 89
imp 6587 6594
imp 4624 6595
= 446 767
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 764 6601
imp 6602 89
imp 6477 6603
imp 2027 6604
all 6605
spec 6606 5 1807
spec 6596 1 6607
mp 948 6608 1807
* 380 798
s 6610
= 7 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 5
= 1036 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 6587
imp 4624 6625
imp 5542 6477
imp 2027 6627
all 6628
spec 6629 5 1807
spec 6626 1 6630
mp 948 6631 1807
mp 807 6632 1807
mp 6399 6609 6633
intro 6634
intro 6635
gen 6636
gen 6637
mp 6575 6580 6638
intro 6639
mp 6578 6579 6640
intro 6641
mp 6376 6571 6642
intro 6643
intro 6644
mp 6410 1807 1807
intro 6646
intro 6647
mp 6412 1807 6648
intro 6649
dne 6650
mp 6410 6645 6651
intro 6652
intro 6580
intro 6654
mp 6412 1807 6655
intro 6656
dne 6657
mp 6392 6653 6658
intro 6659
mp 6413 6660 1807
mp 6570 1807 6661
intro 6662
gen 6663
mp 6415 6545 6664
intro 6665
dne 6666
mp 6379 1807 6667
intro 6668
gen 6669
mp 6263 6354 6670
intro 6671
dne 6672
intro 6673
mp 6220 1807 1807
intro 6675
intro 6676
mp 6222 1807 6677
intro 6678
dne 6679
mp 6220 6674 6680
intro 6681
mp 6214 1807 1807
intro 6683
intro 6684
mp 6222 1807 6685
intro 6686
dne 6687
mp 6214 6682 6688
intro 6689
mp 6223 1807 1807
intro 6691
intro 6692
mp 6225 1807 6693
intro 6694
dne 6695
mp 6223 6690 6696
intro 6697
mp 326 1807 1807
intro 6699
intro 6700
mp 6225 1807 6701
intro 6702
dne 6703
mp 326 6698 6704
intro 6705
mp 6226 6706 1807
mp 6257 1807 6707
intro 6708
gen 6709
mp 6228 6244 6710
intro 6711
dne 6712
gen 6713
gen 6714
gen 6715
gen 6716
mp 791 6211 6717
intro 6718
= 169 127
imp 6720 89
all 6721
imp 6722 89
imp 774 6406
imp 6723 6724
all 6725
all 6726
imp 6727 89
all 6728
imp 6729 89
imp 361 6730
all 6731
= 25 17
imp 6733 89
all 6734
imp 6735 89
spec 6731 5 1807
spec 92 5 1807
mp 6736 6737 6738
intro 6739
= 169 636
imp 6741 89
all 6742
imp 6743 89
imp 6744 6724
all 6745
all 6746
imp 6747 89
all 6748
imp 6749 89
imp 501 6750
imp 6731 6751
all 6752
= 2 17
imp 6754 89
all 6755
imp 6756 89
imp 262 726
all 6758
all 6759
imp 6760 89
all 6761
imp 6762 89
imp 6757 6763
ind 6731
= 0 270
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 268 6770
imp 6771 89
imp 5162 6772
imp 262 6773
all 6774
all 6775
spec 6761 0 1807
= 169 17
imp 6778 89
all 6779
imp 6780 89
spec 181 5 1807
= 740 0
imp 6783 89
all 6784
imp 6785 89
imp 97 4632
imp 6786 6787
spec 4645 0 4646
spec 6788 5 6789
mp 262 6790 1807
spec 97 5 1807
mp 6757 6791 6792
mp 6781 6782 6793
intro 6794
dne 6795
intro 6796
intro 6797
gen 6798
gen 6799
mp 6776 6777 6800
intro 6801
intro 6802
mp 6764 6765 6803
mp 361 1807 1807
= 169 638
imp 6806 89
all 6807
imp 6808 89
imp 807 613
imp 6809 6810
all 6811
all 6812
imp 6813 89
all 6814
imp 6815 89
imp 5450 89
all 6817
imp 774 89
all 6819
imp 6820 89
= 798 270
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 268 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
all 6831
spec 417 446 1807
spec 6832 127 6833
spec 6821 5 6834
imp 5519 6484
imp 852 6836
all 6837
all 6838
imp 6839 89
all 6840
imp 6841 89
* 636 446
s 6843
= 169 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 17
= 5 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6603 6484
imp 758 6858
all 6859
all 6860
imp 6861 89
imp 6857 6862
imp 6863 89
imp 6864 89
all 6865
= 313 446
imp 6867 89
all 6868
imp 6869 89
= 59 590
imp 6871 89
all 6872
imp 6873 89
imp 1937 6874
imp 326 6875
all 6876
* 638 590
s 6878
= 169 6879
imp 6880 89
all 6881
imp 6882 89
* 1 6879
+ 6884 17
= 5 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6883 6890
imp 6891 89
= 590 800
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 797 6897
imp 6898 89
= 112 800
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 797 6904
imp 6905 89
imp 6899 6906
imp 948 6907
all 6908
all 6909
imp 6910 89
imp 6892 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 1937 6916
imp 6877 6917
imp 6870 6918
= 313 590
imp 6920 89
all 6921
imp 6922 89
= 59 597
imp 6924 89
all 6925
imp 6926 89
imp 361 6927
imp 326 6928
all 6929
= 5 6038
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6037 6935
imp 6936 89
= 597 5512
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 5510 6942
imp 6943 89
= 112 5512
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 5510 6949
imp 6950 89
imp 6944 6951
imp 589 6952
all 6953
all 6954
imp 6955 89
imp 6937 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6422 6961
imp 6930 6962
imp 6923 6963
all 6964
= 765 599
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 596 6970
imp 6971 89
imp 6972 613
imp 589 6973
all 6974
all 6975
imp 6976 89
imp 585 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 361 6982
imp 578 6983
imp 571 6984
all 6985
all 6986
spec 629 5 1807
spec 6987 112 6988
spec 6965 17 6989
spec 6919 1 6990
mp 441 6991 1807
= 8 597
imp 6993 89
all 6994
imp 6995 89
imp 6996 6874
imp 326 6997
spec 6998 1 1807
mp 326 6999 1807
= 128 590
imp 7001 89
all 7002
imp 7003 89
= 25 446
imp 7005 89
all 7006
imp 7007 89
imp 6267 108
imp 7008 7009
spec 125 1 1807
spec 124 112 7011
spec 7010 446 7012
mp 445 7013 1807
mp 7004 7014 1807
mp 6422 7000 7015
intro 7016
intro 7017
gen 7018
mp 453 6992 7019
= 4616 127
imp 7021 89
all 7022
imp 7023 89
imp 4628 108
imp 5659 7025
spec 124 590 7011
spec 7026 112 7027
* 636 597
s 7029
= 7 7030
imp 7031 89
all 7032
imp 7033 89
* 1 7030
+ 7035 5
= 765 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7034 7041
imp 7042 89
= 8 765
imp 7044 89
all 7045
imp 7046 89
imp 7043 7047
= 8 798
imp 7049 89
all 7050
imp 7051 89
imp 807 7052
all 7053
= 8 1036
imp 7055 89
all 7056
imp 7057 89
imp 6026 7058
all 7059
all 7060
spec 634 590 1807
spec 7061 446 7062
spec 7054 17 7063
spec 7048 1 7064
mp 5450 7065 1807
mp 6996 7028 7066
mp 7024 7067 1807
mp 445 7020 7068
imp 5542 6906
imp 4021 7070
all 7071
all 7072
imp 7073 89
all 7074
imp 7075 89
spec 7074 1 1807
= 5 446
imp 7078 89
= 740 597
imp 7080 89
all 7081
imp 7082 89
= 590 6139
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 6138 7088
imp 7089 89
= 127 6139
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 6138 7095
imp 7096 89
imp 7090 7097
imp 7083 7098
= 446 5512
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 5510 7104
imp 7105 89
imp 6944 7106
imp 1116 7107
all 7108
spec 7109 5 1807
spec 7099 1 7110
mp 758 7111 1807
* 380 1036
s 7113
= 7 7114
imp 7115 89
all 7116
imp 7117 89
* 1 7114
+ 7119 5
= 1179 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7118 7125
imp 7126 89
imp 7127 7090
imp 7083 7128
imp 5566 6944
imp 1116 7130
all 7131
spec 7132 5 1807
spec 7129 1 7133
mp 758 7134 1807
mp 5519 7135 1807
mp 6603 7112 7136
intro 7137
spec 5662 446 5663
spec 5669 446 5670
mp 852 7140 1807
mp 3456 7139 7141
mp 7079 7142 1807
mp 758 7138 7143
mp 6484 1807 7144
intro 7145
* 6 765
s 7147
= 169 7148
imp 7149 89
all 7150
imp 7151 89
* 1 7148
+ 7153 17
= 127 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7152 7159
imp 7160 89
subst 4368 5 446 1807 4370
* 848 798
s 7163
= 7 7164
imp 7165 89
all 7166
imp 7167 89
* 1 7164
+ 7169 5
= 1036 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7168 7175
imp 7176 89
* 1022 765
s 7178
= 7 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 5
= 127 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
= 637 7164
imp 7193 89
all 7194
imp 7195 89
+ 7169 127
= 1036 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7196 7202
imp 7203 89
* 1022 1036
s 7205
= 1046 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 446
= 1179 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
= 7 7206
imp 7220 89
all 7221
imp 7222 89
+ 7211 5
= 1179 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7223 7229
imp 7230 89
imp 7231 2096
imp 7219 7232
* 1222 1179
s 7234
= 169 7235
imp 7236 89
all 7237
imp 7238 89
* 1 7235
+ 7240 17
= 1084 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
= 7 7235
imp 7249 89
all 7250
imp 7251 89
+ 7240 5
= 1084 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 7260 104
imp 7248 7261
all 7262
* 380 1084
s 7264
= 169 7265
imp 7266 89
all 7267
imp 7268 89
* 1 7265
+ 7270 17
= 1047 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7269 7276
imp 7277 89
= 7 7265
imp 7279 89
all 7280
imp 7281 89
+ 7270 5
= 1047 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
imp 7290 104
imp 7278 7291
all 7292
all 7293
= 1076 540
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 538 7299
imp 7300 89
= 1076 692
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 691 7306
imp 7307 89
imp 7308 104
imp 7301 7309
all 7310
all 7311
all 7312
spec 705 798 1807
spec 7313 765 7314
spec 7294 446 7315
spec 7263 112 7316
spec 7233 1 7317
mp 7204 7318 1807
mp 7177 7319 1807
subst 7192 112 1 7320 1807
intro 7321
* 6 1036
s 7323
= 169 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 17
= 1179 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
subst 3680 446 5 7162 3741
subst 7337 5 446 7338 1807
mp 7177 7322 7339
subst 7161 446 5 7162 7340
mp 6484 1807 7341
intro 7342
mp 7079 7146 7343
intro 7344
dne 7345
intro 7346
intro 7347
gen 7348
gen 7349
mp 6839 7077 7350
intro 7351
intro 7352
mp 6861 1807 1807
intro 7354
intro 7355
mp 6863 1807 7356
intro 7357
dne 7358
mp 6861 7353 7359
intro 7360
mp 6857 1807 1807
intro 7362
intro 7363
mp 6863 1807 7364
intro 7365
dne 7366
mp 6857 7361 7367
intro 7368
mp 6864 7369 1807
mp 7076 1807 7370
intro 7371
gen 7372
mp 6866 7069 7373
intro 7374
dne 7375
mp 6842 1807 7376
intro 7377
gen 7378
mp 6818 6835 7379
intro 7380
dne 7381
mp 6816 1807 7382
intro 7383
gen 7384
mp 6729 6805 7385
intro 7386
dne 7387
intro 7388
= 25 168
imp 7390 89
all 7391
imp 7392 89
imp 186 108
imp 7393 7394
spec 124 193 7011
spec 7395 17 7396
spec 102 1 1807
mp 102 7397 7398
mp 501 7399 1807
mp 361 7389 7400
intro 7401
intro 7402
gen 7403
mp 6753 6804 7404
mp 6732 6740 7405
intro 7406
intro 7407
intro 7408
gen 7409
gen 7410
gen 7411
gen 7412
mp 739 6719 7413
intro 7414
+ 548 5
= 7416 446
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 691 7421
imp 7422 89
+ 548 17
= 7424 446
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 538 7429
imp 7430 89
= 740 6844
imp 7432 89
all 7433
imp 7434 89
* 6844 1
+ 7436 112
= 7437 590
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7435 7442
imp 7443 89
= 7 6844
imp 7445 89
all 7446
imp 7447 89
+ 7436 5
= 7449 590
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7448 7454
imp 7455 89
imp 7456 1665
imp 7444 7457
* 6879 1
+ 7459 17
= 7460 597
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 6883 7465
imp 7466 89
= 7 6879
imp 7468 89
all 7469
imp 7470 89
+ 7459 5
= 7472 597
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
imp 7479 104
imp 7467 7480
all 7481
= 662 765
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 661 7487
imp 7488 89
= 386 765
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 384 7494
imp 7495 89
imp 7496 104
imp 7489 7497
all 7498
all 7499
spec 681 127 1807
spec 7500 263 7501
spec 7482 5 7502
spec 7458 1 7503
+ 6849 5
= 590 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 7448 7510
imp 7511 89
imp 7512 7456
* 592 1
+ 7514 5
= 7515 597
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 596 7520
imp 7521 89
imp 606 7522
all 7523
= 765 270
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 268 7529
imp 7530 89
= 400 765
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 268 7536
imp 7537 89
imp 7531 7538
all 7539
all 7540
spec 686 127 1807
spec 7541 112 7542
spec 7524 17 7543
spec 7513 5 7544
mp 547 7545 1807
mp 7431 7504 7546
spec 7513 1 7544
mp 699 7548 1807
mp 7423 7547 7549
intro 7550
intro 7551
gen 7552
gen 7553
gen 7554
gen 7555
gen 7556
mp 706 7415 7557
intro 7558
mp 268 1807 1807
intro 7560
intro 7561
mp 276 1807 7562
intro 7563
dne 7564
mp 268 1807 7565
mp 274 1807 1807
intro 7567
intro 7568
mp 276 1807 7569
intro 7570
dne 7571
spec 7426 1 1807
* 506 5
+ 7574 17
= 7575 1
subst 3745 127 270 1807 3909
= 7575 42
= 548 539
spec 66 264 1807
spec 7579 1 7580
refl 400
law 7582
subst 7578 399 269 7581 7583
subst 7576 270 127 7577 7584
mp 401 7573 7585
intro 7586
mp 7428 1807 7587
intro 7588
gen 7589
mp 273 7572 7590
intro 7591
dne 7592
mp 404 7566 7593
intro 7594
intro 7595
gen 7596
gen 7597
gen 7598
gen 7599
mp 687 7559 7600
intro 7601
imp 648 89
all 7603
+ 643 17
= 644 7605
= 3884 6537
imp 7607 1970
spec 3893 17 3894
spec 7608 643 7609
+ 4252 127
= 7611 1
+ 4240 112
+ 4252 112
= 7613 7614
imp 361 1665
imp 121 7616
spec 214 5 1807
spec 7617 1 7618
= 740 638
imp 7620 89
all 7621
imp 7622 89
= 637 848
imp 7624 89
all 7625
imp 7626 89
+ 952 112
= 7628 590
+ 4240 127
= 7630 590
imp 7631 204
imp 7629 7632
imp 7627 7633
= 1046 1022
imp 7635 89
all 7636
imp 7637 89
+ 1120 127
= 7639 597
* 848 1
+ 7641 446
= 7642 597
imp 7643 204
imp 7640 7644
imp 7638 7645
all 7646
= 2207 1222
imp 7648 89
all 7649
imp 7650 89
+ 2031 446
= 7652 765
* 1022 1
+ 7654 17
= 7655 765
imp 7656 204
imp 7653 7657
imp 7651 7658
all 7659
all 7660
= 637 1187
imp 7662 89
all 7663
imp 7664 89
+ 1223 112
= 7666 798
* 1222 1
+ 7668 17
= 7669 798
imp 7670 204
imp 7667 7671
imp 7665 7672
all 7673
all 7674
all 7675
= 644 1036
= 647 1036
imp 7678 204
imp 7677 7679
imp 642 7680
all 7681
all 7682
all 7683
all 7684
spec 656 446 1807
spec 7685 127 7686
spec 7676 17 7687
spec 7661 112 7688
spec 7647 1 7689
spec 7634 5 7690
mp 7623 7691 1807
mp 648 7692 1807
mp 645 7693 1807
mp 108 7619 7694
= 1046 848
imp 7696 89
all 7697
imp 7698 89
= 7611 590
= 7613 590
imp 7701 361
imp 7700 7702
imp 7699 7703
= 2207 1022
imp 7705 89
all 7706
imp 7707 89
+ 1120 446
= 7709 597
+ 7641 127
= 7711 597
imp 7712 204
imp 7710 7713
imp 7708 7714
all 7715
= 1023 1222
imp 7717 89
all 7718
imp 7719 89
+ 2031 590
= 7721 765
imp 7722 7657
imp 7720 7723
all 7724
all 7725
spec 7676 112 7687
spec 7726 17 7727
spec 7716 5 7728
spec 7704 1 7729
mp 642 7730 1807
mp 645 7731 1807
mp 648 7732 1807
mp 204 7695 7733
subst 4368 5 1 7734 4370
subst 3390 1 5 7735 3512
refl 7605
law 7737
subst 7615 5 1 7736 7738
= 1 7628
refl 647
law 7741
subst 7740 647 446 1807 7742
subst 3729 647 7605 7739 7743
subst 7612 446 7605 7744 1807
mp 7606 7610 7745
mp 1969 1807 7746
intro 7747
gen 7748
mp 7604 1807 7749
intro 7750
dne 7751
mp 37 1807 7752
intro 7753
gen 7754
mp 665 1807 7755
intro 7756
dne 7757
intro 7758
mp 673 1807 1807
intro 7760
intro 7761
mp 675 1807 7762
intro 7763
dne 7764
mp 673 7759 7765
intro 7766
mp 384 1807 1807
intro 7768
intro 7769
mp 675 1807 7770
intro 7771
dne 7772
mp 384 7767 7773
intro 7774
mp 676 7775 1807
intro 7776
mp 666 1807 1807
intro 7778
intro 7779
mp 668 1807 7780
intro 7781
dne 7782
mp 666 7777 7783
intro 7784
mp 661 1807 1807
intro 7786
intro 7787
mp 668 1807 7788
intro 7789
dne 7790
mp 661 7785 7791
intro 7792
mp 669 7793 1807
intro 7794
intro 7795
gen 7796
gen 7797
gen 7798
gen 7799
mp 682 7602 7800
intro 7801
s 7611
+ 7803 1
= 7804 7611
imp 7805 89
all 7806
imp 7807 89
spec 181 644 1807
+ 7628 1
= 7810 7611
imp 7811 89
all 7812
imp 7813 89
= 7804 7628
imp 7815 89
all 7816
imp 7817 89
+ 4804 446
s 7819
+ 7820 1
* 848 17
+ 7822 127
= 7821 7823
imp 7824 89
all 7825
imp 7826 89
+ 7823 1
= 7828 5
imp 7829 89
all 7830
imp 7831 89
= 7821 5
imp 7833 89
all 7834
imp 7835 89
imp 7832 7836
imp 7827 7837
* 1022 127
+ 7839 590
s 7840
+ 7841 1
= 7842 17
imp 7843 89
all 7844
imp 7845 89
= 7842 5
imp 7847 89
all 7848
imp 7849 89
imp 108 7850
imp 7846 7851
all 7852
s 644
spec 125 7854 1807
spec 7853 647 7855
spec 7838 644 7856
+ 4252 638
+ 7858 1
= 7859 7628
imp 7860 89
all 7861
imp 7862 89
= 7804 7858
imp 7864 89
all 7865
imp 7866 89
+ 4804 848
= 7821 7868
imp 7869 89
all 7870
imp 7871 89
+ 7868 1
= 7873 5
imp 7874 89
all 7875
imp 7876 89
imp 7877 7836
imp 7872 7878
+ 643 636
spec 7853 7880 7855
spec 7879 647 7881
+ 4252 636
+ 7883 1
= 7884 7858
imp 7885 89
all 7886
imp 7887 89
= 7804 7883
imp 7889 89
all 7890
imp 7891 89
+ 4804 638
= 7821 7893
imp 7894 89
all 7895
imp 7896 89
+ 7893 1
= 7898 5
imp 7899 89
all 7900
imp 7901 89
imp 7902 7836
imp 7897 7903
+ 643 380
spec 7853 7905 7855
spec 7904 7880 7906
= 7854 7905
= 7803 1
imp 7909 7836
spec 110 7854 1807
spec 7910 7905 7911
= 1 7883
addS 643 112
law 7914
refl 7905
law 7916
subst 7913 7905 7854 7915 7917
mp 7908 7912 7918
mp 7892 7907 7919
+ 4252 1
= 7921 4252
imp 7922 89
all 7923
imp 7924 89
+ 4804 1
= 7926 4804
imp 7927 89
all 7928
imp 7929 89
+ 4804 5
= 7898 7931
imp 7932 89
all 7933
imp 7934 89
imp 1932 7935
imp 7930 7936
+ 7839 1
= 7938 7839
imp 7939 89
all 7940
imp 7941 89
+ 7839 17
+ 7943 1
+ 7839 5
= 7944 7945
imp 7946 89
all 7947
imp 7948 89
imp 108 7949
imp 7942 7950
all 7951
+ 5841 1
= 7953 112
imp 7954 89
all 7955
imp 7956 89
+ 5841 17
+ 7958 1
= 7959 135
imp 7960 89
all 7961
imp 7962 89
imp 108 7963
imp 7957 7964
all 7965
all 7966
spec 144 643 1807
spec 7967 643 7968
spec 7952 380 7969
spec 7937 636 7970
spec 92 643 1807
mp 7925 7971 7972
mp 642 7973 1807
mp 7888 7920 7974
mp 7867 7882 7975
+ 952 1
= 7977 7628
imp 7978 89
all 7979
imp 7980 89
= 7859 952
imp 7982 89
all 7983
imp 7984 89
= 7873 7822
imp 7986 89
all 7987
imp 7988 89
+ 7822 1
= 7990 5
imp 7991 89
all 7992
imp 7993 89
imp 7994 7877
imp 7989 7995
+ 7839 1022
+ 7997 1
= 7998 17
imp 7999 89
all 8000
imp 8001 89
= 7998 5
imp 8003 89
all 8004
imp 8005 89
imp 108 8006
imp 8002 8007
all 8008
spec 125 7880 1807
spec 8009 646 8010
spec 7996 647 8011
* 638 168
+ 8013 1
= 8014 952
imp 8015 89
all 8016
imp 8017 89
= 7859 8013
imp 8019 89
all 8020
imp 8021 89
* 848 380
= 7873 8023
imp 8024 89
all 8025
imp 8026 89
+ 8023 1
= 8028 5
imp 8029 89
all 8030
imp 8031 89
imp 8032 7877
imp 8027 8033
* 636 6
spec 8009 8035 8010
spec 8034 646 8036
= 7880 8035
= 7858 1
imp 8039 7877
spec 110 7880 1807
spec 8040 8035 8041
= 1 8013
mulS 636 5
law 8044
refl 8035
law 8046
subst 8043 8035 7880 8045 8047
mp 8038 8042 8048
mp 8022 8037 8049
= 8028 1120
imp 8051 89
all 8052
imp 8053 89
imp 4632 8054
imp 4803 8055
= 1023 1022
imp 8057 89
all 8058
imp 8059 89
* 1022 17
+ 8061 1
= 8062 2031
imp 8063 89
all 8064
imp 8065 89
imp 108 8066
imp 8060 8067
all 8068
= 2593 112
imp 8070 89
all 8071
imp 8072 89
* 1222 17
+ 8074 1
= 8075 148
imp 8076 89
all 8077
imp 8078 89
imp 108 8079
imp 8073 8080
all 8081
all 8082
spec 157 636 1807
spec 8083 636 8084
spec 8069 6 8085
spec 8056 1 8086
mp 4799 8087 4838
mp 186 8088 1807
mp 8018 8050 8089
mp 7985 8012 8090
= 647 647
spec 7979 17 1807
mp 8092 8093 7742
intro 8094
mp 7981 8091 8095
mp 7863 7976 8096
mp 7818 7857 8097
= 647 644
= 7628 1
imp 8100 7832
spec 110 647 1807
spec 8101 644 8102
= 1 7611
refl 644
law 8105
subst 8104 644 446 1807 8106
subst 8100 446 644 8107 1807
mp 8099 8103 8108
mp 7814 8098 8109
mp 7808 7809 8110
intro 8111
imp 204 89
spec 236 1 1807
spec 235 5 8114
mp 8113 8115 1807
mp 186 8112 8116
intro 8117
dne 8118
intro 8119
intro 8120
intro 8121
gen 8122
gen 8123
gen 8124
gen 8125
gen 8126
gen 8127
mp 657 7802 8128
intro 8129
+ 5 269
= 8131 127
spec 7006 269 1807
* 5 506
+ 17 8134
= 8135 1
= 25 42
spec 15 5 1807
spec 8137 269 8138
subst 8136 270 127 7577 8139
mp 8132 8133 8140
intro 8141
mp 7008 1807 8142
intro 8143
gen 8144
mp 273 7572 8145
intro 8146
dne 8147
intro 8148
gen 8149
gen 8150
gen 8151
gen 8152
mp 635 8130 8153
intro 8154
= 7 127
imp 8156 89
all 8157
imp 8158 89
* 6 446
s 8160
* 8161 1
* 6844 17
s 8163
= 8162 8164
imp 8165 89
all 8166
imp 8167 89
imp 8159 8168
all 8169
imp 8170 89
all 8171
imp 204 450
imp 326 8173
all 8174
* 6 590
s 8176
* 8177 1
* 5437 17
s 8179
= 8178 8180
imp 8181 89
all 8182
imp 8183 89
imp 501 8184
all 8185
imp 8186 89
all 8187
imp 8188 89
imp 8175 8189
imp 441 8190
spec 520 17 1807
spec 8191 5 8192
mp 571 8193 1807
mp 578 8194 1807
+ 6849 112
= 5 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 7435 8201
imp 8202 89
imp 774 6484
imp 758 8204
all 8205
all 8206
imp 8207 89
imp 8203 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
s 7574
* 505 446
+ 8215 17
* 8214 8216
+ 446 8217
= 8218 540
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 538 8223
imp 8224 89
* 6879 112
s 8226
* 6878 597
+ 8228 127
* 8227 8229
+ 597 8230
= 8231 599
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 596 8236
imp 8237 89
imp 606 8238
imp 589 8239
all 8240
all 8241
imp 8242 89
imp 8225 8243
imp 8244 89
s 399
* 263 127
+ 8247 5
* 8246 8248
+ 127 8249
spec 8211 8250 1807
= 25 505
imp 8252 89
all 8253
imp 8254 89
imp 121 5668
spec 175 5 1807
spec 8256 263 8257
= 128 505
imp 8259 89
all 8260
imp 8261 89
= 25 127
imp 8263 89
all 8264
imp 8265 89
= 113 446
imp 8267 89
all 8268
imp 8269 89
imp 6267 121
imp 8270 8271
= 128 17
imp 8273 89
all 8274
imp 8275 89
imp 108 710
imp 8276 8277
all 8278
spec 125 5 1807
spec 8279 112 8280
spec 8272 263 8281
mp 8266 8282 1807
+ 5336 1
= 8284 505
imp 8285 89
all 8286
imp 8287 89
= 128 5336
imp 8289 89
all 8290
imp 8291 89
* 51 446
= 1676 8293
imp 8294 89
all 8295
imp 8296 89
+ 8293 1
= 8298 5
imp 8299 89
all 8300
imp 8301 89
imp 8302 6267
imp 8297 8303
= 1030 17
imp 8305 89
all 8306
imp 8307 89
imp 108 6274
imp 8308 8309
all 8310
spec 125 112 1807
spec 8311 4932 8312
spec 8304 263 8313
= 112 4932
imp 2096 6267
spec 110 112 1807
spec 8316 4932 8317
= 1 5336
spec 56 112 1807
refl 4932
law 8321
subst 8319 4932 112 8320 8322
mp 8315 8318 8323
mp 8292 8314 8324
= 128 127
imp 8326 89
all 8327
imp 8328 89
= 8298 643
imp 8330 89
all 8331
imp 8332 89
imp 6267 8333
imp 4379 8334
= 313 638
imp 8336 89
all 8337
imp 8338 89
+ 4519 1
= 8340 952
imp 8341 89
all 8342
imp 8343 89
imp 108 8344
imp 8339 8345
all 8346
= 8340 148
imp 8348 89
all 8349
imp 8350 89
imp 108 8351
imp 571 8352
all 8353
all 8354
spec 157 51 1807
spec 8355 168 8356
spec 8347 112 8357
spec 8335 112 8358
mp 4375 8359 4388
spec 92 112 1807
mp 8329 8360 8361
mp 8288 8325 8362
mp 8262 8283 8363
mp 8255 8258 8364
mp 538 1807 8365
* 1 8248
+ 8367 127
* 8368 264
+ 8369 5
= 8250 8370
spec 8220 8368 1807
s 548
* 8373 8216
+ 446 8374
* 1 8216
+ 8376 446
* 8377 506
+ 8378 17
= 8375 8379
s 7436
* 6843 590
+ 8382 5
* 8381 8383
+ 590 8384
* 1 8383
+ 8386 590
* 8387 6844
+ 8388 5
= 8385 8389
all 8390
s 7459
* 6878 17
+ 8393 5
* 8392 8394
+ 17 8395
* 1 8394
+ 8397 17
* 8398 6879
+ 8399 5
= 8396 8400
all 8401
all 8402
spec 533 263 1807
spec 8403 127 8404
spec 8391 5 8405
spec 8380 1 8406
mp 8371 8372 8407
intro 8408
mp 8222 8366 8409
intro 8410
mp 8225 1807 8411
= 7514 8230
imp 8413 89
all 8414
imp 8415 89
* 6001 1
= 8417 5
imp 8418 89
all 8419
imp 8420 89
+ 765 5
= 8422 6038
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 6037 8427
imp 8428 89
imp 8421 8429
imp 6045 8430
+ 8382 112
* 8164 8432
= 169 6047
imp 8434 89
all 8435
imp 8436 89
+ 6052 17
= 798 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8437 8443
imp 8444 89
* 6047 1
= 8446 5
imp 8447 89
all 8448
imp 8449 89
+ 798 5
= 8451 8438
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8437 8456
imp 8457 89
imp 8450 8458
imp 8445 8459
all 8460
= 169 6611
imp 8462 89
all 8463
imp 8464 89
+ 6616 17
= 1036 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8465 8471
imp 8472 89
* 6611 1
= 8474 5
imp 8475 89
all 8476
imp 8477 89
+ 1036 5
= 8479 8466
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8465 8484
imp 8485 89
imp 8478 8486
imp 8473 8487
all 8488
all 8489
= 1179 540
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 538 8495
imp 8496 89
+ 1179 5
= 8498 540
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 538 8503
imp 8504 89
imp 552 8505
imp 8497 8506
all 8507
all 8508
all 8509
spec 566 590 1807
spec 8510 446 8511
spec 8490 5 8512
spec 8461 1 8513
spec 8431 8433 8514
mp 606 8515 1807
= 7514 8227
imp 8517 89
all 8518
imp 8519 89
* 848 597
s 8521
* 8522 127
s 8523
= 8417 8524
imp 8525 89
all 8526
imp 8527 89
* 8524 5
= 8417 8529
imp 8530 89
all 8531
imp 8532 89
imp 8528 8533
= 8446 17
imp 8535 89
all 8536
imp 8537 89
= 8446 69
imp 8539 89
all 8540
imp 8541 89
imp 8538 8542
all 8543
spec 346 8161 1807
spec 8544 8164 8545
spec 8534 8432 8546
= 7 590
imp 8548 89
all 8549
imp 8550 89
* 6 597
s 8552
* 8553 1
= 8554 8524
imp 8555 89
all 8556
imp 8557 89
imp 8551 8558
spec 8559 5 1807
mp 589 8560 1807
mp 8520 8547 8561
mp 8416 8516 8562
intro 8563
intro 8564
gen 8565
gen 8566
mp 8242 8412 8567
intro 8568
mp 8245 8251 8569
intro 8570
mp 8213 1807 8571
intro 8572
gen 8573
mp 8172 8195 8574
intro 8575
dne 8576
intro 8577
intro 8578
intro 8579
gen 8580
gen 8581
gen 8582
gen 8583
mp 630 8155 8584
intro 8585
mp 538 1807 1807
intro 8587
intro 8588
mp 546 1807 8589
intro 8590
dne 8591
mp 538 1807 8592
mp 544 1807 1807
intro 8594
intro 8595
mp 546 1807 8596
intro 8597
dne 8598
+ 590 17
= 8600 8196
imp 8601 89
all 8602
imp 8603 89
= 7436 17
imp 8605 89
all 8606
+ 6884 127
= 1546 8608
imp 8609 89
all 8610
imp 8611 89
* 8 6844
+ 8613 112
= 8600 8614
spec 8610 8 1807
* 18 6879
+ 8617 127
= 6537 8618
* 5 6844
+ 8620 112
subst 3566 590 8621 1807 3675
* 17 6879
+ 8623 127
+ 8624 1
= 8625 8618
* 6879 5
= 1 8627
refl 7436
law 8629
subst 8628 7436 17 1807 8630
subst 4254 17 7436 8631 4262
+ 8624 8627
= 8633 1
* 127 446
* 1 8635
* 5 8635
+ 2122 112
+ 8637 8638
+ 5 8639
+ 3677 8640
+ 8636 8641
+ 1 8642
= 1 8618
= 8618 1
+ 8637 2122
+ 5 8646
+ 3677 8647
+ 8636 8648
+ 1 8649
+ 8650 112
* 446 590
* 5 8652
* 17 8652
+ 8654 2124
+ 17 8655
+ 3315 8656
+ 8653 8657
+ 5 8658
+ 8659 127
= 8660 1
+ 8649 112
+ 1 8662
+ 8658 127
+ 5 8664
= 8665 8
= 8664 1
+ 8648 112
+ 8636 8668
+ 8657 127
+ 8653 8670
+ 8653 1
= 8671 8672
= 8670 1
+ 8647 112
+ 3677 8675
+ 8656 127
+ 3315 8677
+ 3315 1
= 8678 8679
= 8677 1
+ 8646 112
+ 5 8682
+ 8655 127
+ 17 8684
= 8685 25
+ 8655 1
+ 2124 1
+ 8654 8688
= 8687 8689
* 590 597
* 112 8691
+ 8692 5
+ 8693 1
+ 8692 8
= 8694 8695
all 8696
spec 23 8637 1807
spec 8697 2122 8698
spec 8690 112 8699
refl 8683
law 8701
subst 8686 8682 8639 8700 8702
+ 8656 1
+ 17 8687
= 8704 8705
+ 112 8
= 159 8707
all 8708
spec 23 5 1807
spec 8709 8646 8710
spec 8706 112 8711
subst 8681 8683 8640 8703 8712
refl 8676
law 8714
subst 8680 8675 8640 8713 8715
+ 8657 1
+ 3315 8704
= 8717 8718
+ 3317 5
+ 8720 1
+ 3317 8
= 8721 8722
all 8723
spec 23 3677 1807
spec 8724 8647 8725
spec 8719 112 8726
subst 8674 8676 8641 8716 8727
refl 8669
law 8729
subst 8673 8668 8641 8728 8730
+ 8658 1
+ 8653 8717
= 8732 8733
* 17 8691
+ 8735 5
+ 8736 1
+ 8735 8
= 8737 8738
all 8739
spec 23 8636 1807
spec 8740 8648 8741
spec 8734 112 8742
subst 8667 8669 8642 8731 8743
refl 8663
law 8745
subst 8666 8662 8642 8744 8746
+ 8659 1
+ 5 8732
= 8748 8749
spec 23 1 1807
spec 22 8649 8751
spec 8750 112 8752
subst 8661 8663 8643 8747 8753
= 8618 3884
= 8617 1
+ 8635 446
+ 51 8757
* 13 8758
+ 5 17
+ 8652 590
+ 51 8761
* 8760 8762
= 8763 1
+ 8636 3677
+ 1 8765
+ 8766 8647
+ 8653 3315
+ 5 8768
+ 8769 8656
= 8770 1
+ 8765 8647
+ 1 8772
+ 8768 8656
+ 5 8774
= 8775 8
+ 8768 1
+ 8653 8679
= 8777 8778
spec 8740 3677 8741
spec 8779 8647 8780
refl 8773
law 8782
subst 8776 8772 8649 8781 8783
+ 8769 1
+ 5 8777
= 8785 8786
spec 22 8765 8751
spec 8787 8647 8788
subst 8771 8773 8650 8784 8789
* 1 8758
* 5 8758
+ 8791 8792
* 5 8762
* 17 8762
+ 8794 8795
= 8796 1
+ 8766 8792
+ 8769 8795
= 8799 8785
= 8795 1
* 5 51
* 5 8757
+ 8802 8803
* 17 51
* 17 8761
+ 8805 8806
= 8807 1
+ 5 8803
+ 17 8806
= 8810 25
+ 8652 1
* 17 8812
+ 8654 70
= 8813 8814
* 112 8
+ 148 335
= 8816 8817
all 8818
spec 74 5 1807
spec 8819 8635 8820
spec 8815 446 8821
refl 8809
law 8823
subst 8811 8803 8646 8822 8824
+ 1 8806
= 8807 8826
spec 53 5 1807
refl 8804
law 8829
subst 8827 8802 5 8828 8830
subst 8808 8809 8647 8825 8831
* 17 313
+ 8805 70
= 8833 8834
spec 8819 51 8820
spec 8835 8757 8836
subst 8801 8804 8647 8832 8837
refl 8798
law 8839
subst 8800 8792 8647 8838 8840
+ 1 8795
= 8796 8842
= 8794 1
* 1 8757
+ 52 8845
* 5 8761
+ 8802 8847
= 8848 1
+ 1 8845
+ 5 8847
= 8851 8
* 5 8812
+ 8653 59
= 8853 8854
spec 74 1 1807
spec 73 8635 8856
spec 8855 446 8857
refl 8850
law 8859
subst 8852 8845 8765 8858 8860
+ 1 8847
= 8848 8862
spec 53 1 1807
refl 8846
law 8865
subst 8863 52 1 8864 8866
subst 8849 8850 8766 8861 8867
* 5 313
+ 8802 59
= 8869 8870
spec 73 51 8856
spec 8871 8757 8872
subst 8844 8846 8766 8868 8873
refl 8793
law 8875
subst 8843 8791 8766 8874 8876
subst 8797 8798 8767 8841 8877
* 8760 1
+ 59 70
= 8879 8880
spec 80 1 1807
spec 79 5 8882
spec 8881 8758 8883
subst 8764 8793 8767 8878 8884
subst 8764 8767 8650 8790 8885
* 13 6844
* 8760 6879
= 8888 8879
= 6879 1
+ 8757 51
+ 8761 51
= 8892 1
+ 51 446
+ 8635 8894
+ 8652 313
+ 51 8812
= 8896 8897
+ 8691 8
+ 8691 1
+ 5 8900
= 8899 8901
all 8902
spec 34 8635 1807
spec 8903 51 8904
spec 8898 446 8905
+ 446 51
+ 8635 8907
+ 590 51
+ 8652 8909
= 8910 8812
+ 1 590
= 1030 8912
spec 15 446 1807
spec 8913 51 8914
refl 8908
law 8916
subst 8911 8907 8894 8915 8917
+ 8761 1
+ 8652 1030
= 8919 8920
+ 8691 5
+ 8922 1
= 8923 8899
all 8924
spec 23 8635 1807
spec 8925 446 8926
spec 8921 51 8927
subst 8893 8908 8895 8918 8928
subst 8893 8895 8758 8906 8929
s 8757
= 1 8892
+ 8757 0
s 8933
+ 8761 0
s 8935
= 8936 193
add0 8757
law 8938
refl 8934
law 8940
subst 8937 8933 8757 8939 8941
addS 8757 0
law 8943
subst 8893 8934 8931 8942 8944
refl 8891
law 8946
subst 8932 8891 8931 8945 8947
= 6879 193
= 6878 1
+ 51 127
* 8951 446
* 8894 590
= 8953 1
+ 446 8635
spec 8913 8635 8914
+ 8293 8635
* 51 590
+ 8958 8652
+ 1 8652
= 8959 8960
spec 56 446 1807
refl 8957
law 8963
subst 8961 8293 446 8962 8964
* 8894 1
* 446 1
+ 55 8967
= 8966 8968
+ 51 5
* 8970 1
+ 55 59
= 8971 8972
all 8973
spec 80 51 1807
spec 8974 127 8975
spec 8969 446 8976
subst 8954 8957 8955 8965 8977
subst 8954 8955 8757 8956 8978
= 6878 2115
= 638 1
+ 127 51
= 1676 3889
spec 15 127 1807
spec 8983 51 8984
= 1 8907
= 8907 1
+ 127 0
s 8988
+ 446 0
s 8990
= 8991 193
add0 127
law 8993
refl 8989
law 8995
subst 8992 8988 127 8994 8996
addS 127 0
law 8998
subst 8987 8989 636 8997 8999
refl 8982
law 9001
subst 8986 8982 636 9000 9002
subst 8981 8982 8951 8985 9003
refl 6843
law 9005
subst 8980 636 8951 9004 9006
subst 8950 8952 8757 8979 9007
refl 6844
law 9009
subst 8949 6843 8757 9008 9010
subst 8890 8931 8891 8948 9011
subst 8890 8891 8758 8930 9012
refl 8887
law 9014
subst 8889 6844 8758 9013 9015
= 8617 6884
spec 8137 1 8138
refl 8613
law 9019
subst 9017 8 13 9018 9020
subst 8756 8887 8759 9016 9021
subst 8756 8759 8650 8886 9022
refl 8614
law 9024
subst 8755 8613 8650 9023 9025
subst 8645 8651 8643 8754 9026
subst 8644 8614 8643 9027 9025
+ 8640 8766
+ 2124 127
+ 8654 9030
+ 17 9031
+ 9032 8769
= 9033 1
+ 3677 8639
+ 8636 9035
+ 1 9036
+ 5 9037
+ 3315 9031
+ 8653 9039
+ 5 9040
+ 17 9041
= 9042 1
+ 5 9036
+ 1 9044
+ 17 9040
+ 5 9046
= 9047 8
= 9046 1
+ 5 9035
+ 8636 9050
+ 17 9039
+ 8653 9052
= 9053 8672
+ 17 8679
+ 3315 25
= 9055 9056
+ 5 113
= 8707 9058
all 9059
spec 34 5 1807
spec 9060 3677 9061
spec 9057 8639 9062
refl 9051
law 9064
subst 9054 9050 8641 9063 9065
+ 17 8672
+ 8653 25
= 9067 9068
spec 9060 8636 9061
spec 9069 9035 9070
subst 9049 9051 8642 9066 9071
refl 9045
law 9073
subst 9048 9044 8642 9072 9074
spec 9060 1 9061
spec 32 9036 9076
subst 9043 9045 8643 9075 9077
+ 8639 8766
+ 5 9079
+ 9031 8769
+ 17 9081
= 9082 25
= 9081 1
+ 3677 8638
+ 8636 9085
+ 1 9086
+ 8637 9087
+ 3315 9030
+ 8653 9089
+ 5 9090
+ 8654 9091
= 9092 1
+ 8637 9086
+ 1 9094
+ 8654 9090
+ 5 9096
= 9097 8
= 9096 1
+ 8637 9085
+ 8636 9100
+ 8654 9089
+ 8653 9102
= 9103 8672
+ 8654 8679
+ 8654 1
+ 3315 9106
= 9105 9107
+ 8692 1
+ 5 9109
= 8695 9110
all 9111
spec 34 8637 1807
spec 9112 3677 9113
spec 9108 8638 9114
refl 9101
law 9116
subst 9104 9100 9035 9115 9117
+ 8654 8672
+ 8653 9106
= 9119 9120
spec 9112 8636 9113
spec 9121 9085 9122
subst 9099 9101 9036 9118 9123
refl 9095
law 9125
subst 9098 9094 9036 9124 9126
+ 8654 8
+ 5 9106
= 9128 9129
spec 9112 1 9113
spec 9130 9086 9131
subst 9093 9095 9037 9127 9132
+ 8638 8766
+ 8637 9134
+ 9030 8769
+ 8654 9136
= 9137 9106
= 9136 1
+ 3677 112
+ 8636 9140
+ 1 9141
+ 2122 9142
+ 3315 127
+ 8653 9144
+ 5 9145
+ 2124 9146
= 9147 1
+ 2122 9141
+ 1 9149
+ 2124 9145
+ 5 9151
= 9152 8
= 9151 1
+ 2122 9140
+ 8636 9155
+ 2124 9144
+ 8653 9157
= 9158 8672
+ 2124 8679
+ 3315 8688
= 9160 9161
* 112 597
+ 9163 8
+ 9163 1
+ 5 9165
= 9164 9166
all 9167
spec 34 2122 1807
spec 9168 3677 9169
spec 9162 112 9170
refl 9156
law 9172
subst 9159 9155 9085 9171 9173
+ 2124 8672
+ 8653 8688
= 9175 9176
spec 9168 8636 9169
spec 9177 9140 9178
subst 9154 9156 9086 9174 9179
refl 9150
law 9181
subst 9153 9149 9086 9180 9182
+ 2124 8
+ 5 8688
= 9184 9185
spec 9168 1 9169
spec 9186 9141 9187
subst 9148 9150 9087 9183 9188
+ 112 8766
+ 2122 9190
+ 127 8769
+ 2124 9192
= 9193 8688
= 9192 1
+ 112 8765
+ 1 9196
+ 127 8768
+ 5 9198
= 9199 8
= 9198 1
+ 112 3677
+ 8636 9202
+ 127 3315
+ 8653 9204
= 9205 8672
= 128 3884
spec 15 112 1807
spec 9207 3677 9208
refl 9203
law 9210
subst 9206 9202 9140 9209 9211
+ 127 8672
+ 8653 128
= 9213 9214
+ 446 8
+ 5 1676
= 9216 9217
all 9218
spec 34 112 1807
spec 9219 8636 9220
spec 9215 3677 9221
subst 9201 9203 9141 9212 9222
refl 9197
law 9224
subst 9200 9196 9141 9223 9225
+ 127 8
+ 5 128
= 9227 9228
spec 9219 1 9220
spec 9229 8765 9230
subst 9195 9197 9142 9226 9231
refl 9191
law 9233
subst 9194 9190 9142 9232 9234
+ 9030 1
+ 2124 128
= 9236 9237
+ 9163 5
+ 9239 1
= 9240 9164
all 9241
spec 23 2122 1807
spec 9242 112 9243
spec 9238 8766 9244
subst 9139 9191 9143 9235 9245
subst 9139 9143 9087 9189 9246
refl 9135
law 9248
subst 9138 9134 9087 9247 9249
+ 9031 1
+ 8654 9236
= 9251 9252
spec 8697 8638 8698
spec 9253 8766 9254
subst 9084 9135 9088 9250 9255
subst 9084 9088 9037 9133 9256
refl 9080
law 9258
subst 9083 9079 9037 9257 9259
+ 9032 1
+ 17 9251
= 9261 9262
spec 8709 8639 8710
spec 9263 8766 9264
subst 9034 9080 9038 9260 9265
subst 9034 9038 8643 9078 9266
+ 8640 7436
+ 9032 8627
= 9269 9261
= 8627 1
* 8758 1
* 8762 5
= 9273 1
* 8757 1
+ 55 9275
* 8761 5
+ 244 9277
= 9278 1
+ 1 9275
+ 5 9277
= 9281 8
= 9277 1
* 8635 1
+ 9284 8967
* 8652 5
+ 9286 3323
= 9287 1
+ 8636 8967
+ 8653 3323
= 9290 8672
spec 2116 1 2117
refl 9289
law 9293
subst 9291 8967 3677 9292 9294
+ 1 3323
= 9287 9296
= 9286 1
* 127 3677
* 446 3315
= 9300 1
* 1 127
* 9302 446
* 2122 1
* 5 8967
= 9304 9305
spec 86 1 1807
spec 85 127 9307
spec 9306 446 9308
* 127 1
* 9310 446
* 2135 590
= 9312 2115
= 8967 3677
spec 66 127 1807
spec 9314 1 9315
refl 9311
law 9317
subst 9313 9310 9302 9316 9318
= 1 9312
* 2135 1
* 446 59
= 9321 9322
* 3323 1
* 590 59
= 9324 9325
all 9326
spec 86 127 1807
spec 9327 1 9328
spec 9323 446 9329
subst 9320 9311 9299 9330 9318
subst 9301 9311 9303 9319 9331
subst 9301 9303 8636 9309 9332
* 127 8967
* 446 3323
= 9335 8967
refl 9334
law 9337
subst 9336 8967 3677 9292 9338
* 8652 1
* 446 2088
= 9340 9341
spec 9327 446 9328
spec 9342 1 9343
subst 9298 9334 9299 9339 9344
subst 9298 9299 8636 9333 9345
refl 9285
law 9347
subst 9297 9284 8636 9346 9348
subst 9288 9289 8765 9295 9349
* 8761 1
+ 9340 2088
= 9351 9352
* 8922 1
* 8691 1
+ 9355 59
= 9354 9356
all 9357
spec 80 8635 1807
spec 9358 446 9359
spec 9353 1 9360
subst 9283 9285 8765 9350 9361
refl 9280
law 9363
subst 9282 9275 8765 9362 9364
+ 1 9277
= 9278 9366
spec 56 1 1807
refl 9276
law 9369
subst 9367 55 1 9368 9370
subst 9279 9280 8766 9365 9371
* 8762 1
+ 55 9351
= 9373 9374
spec 8974 8757 8975
spec 9375 1 9376
subst 9274 9276 8766 9372 9377
= 8627 64
subst 9379 6844 8758 9013 8630
subst 9271 9272 8766 9378 9380
refl 9268
law 9382
subst 9270 7436 8766 9381 9383
+ 1 8627
= 8633 9385
= 8624 1
= 8624 3884
= 8623 1
= 8623 70
refl 8620
law 9391
subst 9390 6844 8758 9013 9392
subst 9389 8792 8647 8838 9393
refl 8621
law 9395
subst 9388 8620 8647 9394 9396
subst 9387 8675 8640 8713 9397
+ 8621 7436
refl 9399
law 9400
subst 9386 8621 8640 9398 9401
subst 8634 9268 9029 9384 9402
subst 8634 9029 8643 9267 9403
subst 8634 8643 8614 9028 9404
subst 8626 7436 17 8632 9405
subst 8619 8621 590 8622 9406
mp 8615 8616 9407
intro 9408
mp 8612 1807 9409
intro 9410
gen 9411
mp 8607 1807 9412
intro 9413
dne 9414
mp 8604 1807 9415
intro 9416
gen 9417
mp 543 8599 9418
intro 9419
dne 9420
mp 557 8593 9421
intro 9422
intro 9423
intro 9424
gen 9425
gen 9426
gen 9427
gen 9428
gen 9429
mp 567 8586 9430
intro 9431
+ 3557 17
* 741 9433
+ 112 9434
= 9435 1
* 5 112
* 1 9437
* 1 2107
* 112 112
* 17 9440
* 1 9441
+ 17 2107
+ 5 9443
+ 9442 9444
+ 9439 9445
+ 9438 9446
+ 64 9447
* 5 9433
+ 9449 112
* 9450 636
+ 9451 17
= 1 9452
= 9452 1
+ 9442 9443
+ 9439 9455
+ 9438 9456
+ 64 9457
+ 9458 5
* 17 127
* 5 9460
* 112 127
* 5 9462
* 127 127
* 112 9464
* 5 9465
+ 112 9462
+ 9466 9467
+ 9463 9468
+ 9461 9469
+ 2105 9470
+ 9471 17
= 9472 1
+ 9457 5
+ 64 9474
+ 9470 17
+ 2105 9476
+ 2105 1
= 9477 9478
= 9476 1
+ 9456 5
+ 9438 9481
+ 9469 17
+ 9461 9483
+ 9461 1
= 9484 9485
= 9483 1
+ 9455 5
+ 9439 9488
+ 9468 17
+ 9463 9490
+ 9463 1
= 9491 9492
= 9490 1
+ 9443 5
+ 9442 9495
+ 9467 17
+ 9466 9497
+ 9466 1
= 9498 9499
= 9497 1
+ 5 2107
+ 17 9502
+ 112 25
+ 17 113
= 9504 9505
all 9229
spec 34 17 1807
spec 9507 5 9508
spec 9506 2107 9509
+ 2107 5
+ 17 9511
+ 9462 17
+ 112 9513
= 9514 113
+ 9462 1
+ 1 9462
= 9516 9517
spec 15 2107 1807
spec 9518 5 9519
refl 9512
law 9521
subst 9515 9511 9502 9520 9522
+ 9467 1
+ 112 9516
= 9524 9525
+ 6342 1
= 9527 9227
all 9528
spec 23 17 1807
spec 9529 2107 9530
spec 9526 5 9531
subst 9501 9512 9503 9523 9532
subst 9501 9503 9444 9510 9533
refl 9496
law 9535
subst 9500 9495 9444 9534 9536
+ 9468 1
+ 9466 9524
= 9538 9539
* 446 446
* 127 9541
* 17 9542
+ 9543 5
+ 9544 1
+ 9543 8
= 9545 9546
all 9547
spec 23 9442 1807
spec 9548 9443 9549
spec 9540 5 9550
subst 9494 9496 9445 9537 9551
refl 9489
law 9553
subst 9493 9488 9445 9552 9554
+ 9469 1
+ 9463 9538
= 9556 9557
* 17 8635
+ 9559 5
+ 9560 1
+ 9559 8
= 9561 9562
all 9563
spec 23 9439 1807
spec 9564 9455 9565
spec 9558 5 9566
subst 9487 9489 9446 9555 9567
refl 9482
law 9569
subst 9486 9481 9446 9568 9570
+ 9470 1
+ 9461 9556
= 9572 9573
* 112 446
* 17 9575
+ 9576 5
+ 9577 1
+ 9576 8
= 9578 9579
all 9580
spec 23 9438 1807
spec 9581 9456 9582
spec 9574 5 9583
subst 9480 9482 9447 9571 9584
refl 9475
law 9586
subst 9479 9474 9447 9585 9587
+ 9471 1
+ 2105 9572
= 9589 9590
+ 9511 1
+ 2107 8
= 9592 9593
all 9594
spec 23 64 1807
spec 9595 9457 9596
spec 9591 5 9597
subst 9473 9475 9448 9588 9598
= 9452 42
= 9451 1
+ 9439 17
+ 64 9602
+ 51 112
* 9603 9604
+ 9463 112
+ 2105 9606
* 9607 8951
= 9608 1
+ 64 9438
+ 9610 9456
+ 2105 9461
+ 9612 1
+ 2105 9485
= 9613 9614
spec 9595 9438 9596
spec 9615 9456 9616
* 64 9604
* 9602 9604
+ 9618 9619
* 2105 8951
* 9606 8951
+ 9621 9622
= 9623 1
+ 9610 9619
+ 9612 9622
= 9626 9613
= 9622 1
+ 9439 9442
+ 9629 9443
+ 9463 9466
+ 9631 1
+ 9463 9499
= 9632 9633
spec 9564 9442 9565
spec 9634 9443 9635
* 9439 9604
* 17 9604
+ 9637 9638
* 9463 8951
* 112 8951
+ 9640 9641
= 9642 1
+ 9629 9638
+ 9631 9641
= 9645 9632
= 9641 1
+ 8805 2107
* 112 51
+ 9649 9462
= 9650 9517
spec 53 17 1807
refl 9648
law 9653
subst 9651 8805 17 9652 9654
* 112 313
+ 9649 335
= 9656 9657
* 127 8
* 127 5
+ 9660 9310
= 9659 9661
all 9662
spec 74 17 1807
spec 9663 51 9664
spec 9658 112 9665
subst 9647 9648 9443 9655 9666
refl 9644
law 9668
subst 9646 9638 9443 9667 9669
+ 1 9641
= 9642 9671
= 9640 1
* 9439 51
* 9439 112
+ 9674 9675
* 9463 51
* 9463 127
+ 9677 9678
= 9679 1
+ 9439 9675
+ 9463 9678
= 9682 9492
= 9678 1
* 2107 112
* 1 9685
* 9462 127
* 5 9687
= 9688 59
* 9462 1
* 112 9310
= 9690 9691
* 9660 1
* 127 59
= 9693 9694
all 9695
spec 86 17 1807
spec 9696 112 9697
spec 9692 112 9698
refl 9686
law 9700
subst 9689 9685 9441 9699 9701
* 9463 1
* 5 9690
= 9703 9704
spec 85 2107 9307
spec 9705 112 9706
subst 9684 9686 9442 9702 9707
refl 9681
law 9709
subst 9683 9675 9442 9708 9710
+ 1 9678
= 9679 9712
spec 53 9439 1807
refl 9676
law 9715
subst 9713 9674 9439 9714 9716
subst 9680 9681 9629 9711 9717
* 9463 313
+ 9677 9703
= 9719 9720
* 9559 8
* 9559 5
* 9559 1
+ 9723 9724
= 9722 9725
all 9726
spec 74 9439 1807
spec 9727 51 9728
spec 9721 112 9729
subst 9673 9676 9629 9718 9730
refl 9639
law 9732
subst 9672 9637 9629 9731 9733
subst 9643 9644 9630 9670 9734
* 9606 1
+ 9703 335
= 9736 9737
* 9560 1
+ 9724 59
= 9739 9740
all 9741
spec 80 9439 1807
spec 9742 17 9743
spec 9738 9604 9744
subst 9628 9639 9630 9735 9745
subst 9628 9630 9456 9636 9746
refl 9625
law 9748
subst 9627 9619 9456 9747 9749
+ 1 9622
= 9623 9751
= 9621 1
* 64 51
* 64 112
+ 9754 9755
* 2105 51
* 2105 127
+ 9757 9758
= 9759 1
+ 64 9755
+ 2105 9758
= 9762 9478
* 2105 1
* 5 70
= 9764 9765
spec 85 5 9307
spec 9766 112 9767
refl 9761
law 9769
subst 9763 9755 9438 9768 9770
+ 1 9758
= 9759 9772
spec 53 64 1807
refl 9756
law 9775
subst 9773 9754 64 9774 9776
subst 9760 9761 9610 9771 9777
* 2105 313
+ 9757 9764
= 9779 9780
* 2107 8
* 2107 5
+ 9783 2171
= 9782 9784
all 9785
spec 74 64 1807
spec 9786 51 9787
spec 9781 112 9788
subst 9753 9756 9610 9778 9789
refl 9620
law 9791
subst 9752 9618 9610 9790 9792
subst 9624 9625 9611 9750 9793
* 9607 1
+ 9764 9736
= 9795 9796
* 9511 1
+ 2171 59
= 9798 9799
all 9800
spec 80 64 1807
spec 9801 9602 9802
spec 9797 9604 9803
subst 9609 9620 9611 9794 9804
subst 9609 9611 9458 9617 9805
* 9603 380
* 9607 636
= 9808 9795
= 636 1
+ 112 51
spec 9207 51 9208
= 1 8982
= 8982 1
+ 112 0
s 9815
= 8989 193
add0 112
law 9818
refl 9816
law 9820
subst 9817 9815 112 9819 9821
addS 112 0
law 9823
subst 9814 9816 380 9822 9824
refl 9811
law 9826
subst 9813 9811 380 9825 9827
subst 9810 9811 9604 9812 9828
refl 9807
law 9830
subst 9809 380 9604 9829 9831
* 1 636
= 9451 9833
= 9450 1
+ 64 9439
+ 9836 17
+ 2105 9463
+ 9838 1
+ 2105 9492
= 9839 9840
spec 9595 9439 9596
spec 9841 17 9842
= 9450 6537
= 9449 1
* 1 9502
* 5 25
+ 2105 59
= 9847 9848
spec 73 5 8856
spec 9849 2107 9850
= 9449 59
= 9433 1
= 9433 42
= 9310 9302
spec 66 112 1807
spec 9855 17 9856
refl 523
law 9858
subst 9854 430 2107 9857 9859
subst 9853 9511 9502 9520 9860
refl 526
law 9862
subst 9852 523 9502 9861 9863
subst 9845 9846 9836 9851 9864
refl 527
law 9866
subst 9844 526 9836 9865 9867
subst 9835 9837 9603 9843 9868
refl 528
law 9870
subst 9834 527 9603 9869 9871
subst 9601 9807 9605 9832 9872
subst 9601 9605 9458 9806 9873
refl 529
law 9875
subst 9600 528 9458 9874 9876
subst 9454 9459 9448 9599 9877
subst 9453 529 9448 9878 9876
+ 9442 9502
+ 9439 9880
+ 9438 9881
+ 64 9882
+ 17 9883
+ 17 9462
+ 9466 9885
+ 9463 9886
+ 9461 9887
+ 2105 9888
+ 112 9889
= 9890 1
+ 17 9882
+ 64 9892
+ 112 9888
+ 2105 9894
= 9895 9478
= 9894 1
+ 17 9881
+ 9438 9898
+ 112 9887
+ 9461 9900
= 9901 9485
= 9900 1
+ 17 9880
+ 9439 9904
+ 112 9886
+ 9463 9906
= 9907 9492
= 9906 1
+ 9442 9503
+ 112 9885
+ 9466 9911
= 9912 9499
refl 9910
law 9914
subst 9913 9503 9444 9510 9915
+ 112 9499
+ 9466 113
= 9917 9918
spec 9507 9442 9508
spec 9919 9502 9920
subst 9909 9910 9445 9916 9921
refl 9905
law 9923
subst 9908 9904 9445 9922 9924
+ 112 9492
+ 9463 113
= 9926 9927
spec 9507 9439 9508
spec 9928 9880 9929
subst 9903 9905 9446 9925 9930
refl 9899
law 9932
subst 9902 9898 9446 9931 9933
+ 112 9485
+ 9461 113
= 9935 9936
spec 9507 9438 9508
spec 9937 9881 9938
subst 9897 9899 9447 9934 9939
refl 9893
law 9941
subst 9896 9892 9447 9940 9942
+ 112 9478
+ 2105 113
= 9944 9945
spec 9507 64 9508
spec 9946 9882 9947
subst 9891 9893 9448 9943 9948
= 9435 113
= 9434 1
+ 1 2139
+ 51 9952
* 9953 9502
* 5 127
+ 5 9955
+ 51 9956
* 9957 9885
= 9958 1
+ 9438 9629
+ 64 9960
+ 9502 9961
+ 9461 9631
+ 2105 9963
+ 9885 9964
= 9965 1
+ 9442 2107
+ 9439 9967
+ 9438 9968
+ 64 9969
+ 5 9970
+ 9466 9462
+ 9463 9972
+ 9461 9973
+ 2105 9974
+ 17 9975
= 9976 1
+ 5 9969
+ 64 9978
+ 17 9974
+ 2105 9980
= 9981 9478
= 9980 1
+ 5 9968
+ 9438 9984
+ 17 9973
+ 9461 9986
= 9987 9485
= 9986 1
+ 5 9967
+ 9439 9990
+ 17 9972
+ 9463 9992
= 9993 9492
+ 17 9499
+ 9466 25
= 9995 9996
spec 9060 9442 9061
spec 9997 2107 9998
refl 9991
law 10000
subst 9994 9990 9880 9999 10001
+ 17 9492
+ 9463 25
= 10003 10004
spec 9060 9439 9061
spec 10005 9967 10006
subst 9989 9991 9881 10002 10007
refl 9985
law 10009
subst 9988 9984 9881 10008 10010
+ 17 9485
+ 9461 25
= 10012 10013
spec 9060 9438 9061
spec 10014 9968 10015
subst 9983 9985 9882 10011 10016
refl 9979
law 10018
subst 9982 9978 9882 10017 10019
+ 17 9478
+ 2105 25
= 10021 10022
spec 9060 64 9061
spec 10023 9969 10024
subst 9977 9979 9883 10020 10025
+ 2107 9961
+ 5 10027
+ 9462 9964
+ 17 10029
= 10030 25
= 10029 1
+ 2107 9960
+ 64 10033
+ 9462 9963
+ 2105 10035
= 10036 9478
= 10035 1
+ 2107 9629
+ 9438 10039
+ 9462 9631
+ 9461 10041
= 10042 9485
= 10041 1
+ 2107 9442
+ 9439 10045
+ 9462 9466
+ 9463 10047
= 10048 9492
spec 9518 9442 9519
refl 10046
law 10051
subst 10049 10045 9967 10050 10052
+ 9462 9492
+ 9463 9516
= 10054 10055
+ 8635 8
+ 8635 1
+ 5 10058
= 10057 10059
all 10060
spec 34 2107 1807
spec 10061 9439 10062
spec 10056 9442 10063
subst 10044 10046 9968 10053 10064
refl 10040
law 10066
subst 10043 10039 9968 10065 10067
+ 9462 9485
+ 9461 9516
= 10069 10070
spec 10061 9438 10062
spec 10071 9629 10072
subst 10038 10040 9969 10068 10073
refl 10034
law 10075
subst 10037 10033 9969 10074 10076
+ 9462 9478
+ 2105 9516
= 10078 10079
spec 10061 64 10062
spec 10080 9960 10081
subst 10032 10034 9970 10077 10082
refl 10028
law 10084
subst 10031 10027 9970 10083 10085
+ 9885 1
+ 17 9516
= 10087 10088
spec 8709 2107 8710
spec 10089 9961 10090
subst 9966 10028 9971 10086 10091
subst 9966 9971 9883 10026 10092
* 51 9502
* 9952 9502
+ 10094 10095
* 51 9885
* 9956 9885
+ 10097 10098
= 10099 1
+ 9502 10095
+ 9885 10098
= 10102 10087
= 10098 1
+ 9438 9442
+ 9836 10105
+ 9461 9466
+ 9838 10107
= 10108 1
+ 9439 10105
+ 64 10110
+ 9463 10107
+ 2105 10112
= 10113 9478
+ 9463 9485
+ 9461 9492
= 10115 10116
+ 9559 1
+ 5 10118
= 9562 10119
all 10120
spec 34 9439 1807
spec 10121 9438 10122
spec 10117 9442 10123
refl 10111
law 10125
subst 10114 10110 9960 10124 10126
spec 9841 10105 9842
subst 10109 10111 9961 10127 10128
* 2139 9502
+ 9846 10130
* 5 9885
* 9955 9885
+ 10132 10133
= 10134 1
+ 9836 10130
+ 9838 10133
= 10137 9839
= 10133 1
* 2139 5
* 2139 2107
+ 10140 10141
* 9955 17
* 9955 9462
+ 10143 10144
= 10145 1
+ 9438 10141
+ 9461 10144
= 10148 9485
= 10144 1
* 112 2107
* 1 10151
* 127 9462
* 5 10153
= 10154 59
= 10153 1
* 430 112
* 3557 127
= 10158 9302
refl 10157
law 10160
subst 10159 430 2107 9857 10161
= 1 10158
* 3557 1
* 127 335
= 10164 10165
all 9323
spec 86 112 1807
spec 10167 17 10168
spec 10166 112 10169
subst 10163 10157 10151 10170 10161
subst 10156 10157 9685 10162 10171
subst 10156 9685 9441 9699 10172
refl 10152
law 10174
subst 10155 10151 9441 10173 10175
* 9955 1
* 5 9310
= 10177 10178
spec 85 112 9307
spec 10179 2107 10180
subst 10150 10152 9442 10176 10181
refl 10147
law 10183
subst 10149 10141 9442 10182 10184
+ 1 10144
= 10145 10186
= 10143 1
* 1 148
* 5 146
= 10190 59
spec 9855 5 9856
refl 10189
law 10193
subst 10191 148 9437 10192 10194
spec 10179 5 10180
subst 10188 10189 9438 10195 10196
refl 10142
law 10198
subst 10187 10140 9438 10197 10199
subst 10146 10147 10105 10185 10200
* 9955 25
+ 10143 10177
= 10202 10203
* 2100 8
* 2100 5
* 2100 1
+ 10206 10207
= 10205 10208
all 10209
spec 74 2139 1807
spec 10210 5 10211
spec 10204 2107 10212
subst 10139 10142 10105 10201 10213
refl 10136
law 10215
subst 10138 10130 10105 10214 10216
+ 1 10133
= 10134 10218
refl 10131
law 10220
subst 10219 9846 9836 9851 10221
subst 10135 10136 10106 10217 10222
* 9956 1
+ 59 10177
= 10224 10225
spec 79 2139 8882
spec 10226 9502 10227
subst 10104 10131 10106 10223 10228
subst 10104 10106 9961 10129 10229
refl 10101
law 10231
subst 10103 10095 9961 10230 10232
+ 1 10098
= 10099 10234
= 10097 1
* 51 2107
+ 244 10237
* 51 9462
+ 4519 10239
= 10240 1
+ 5 10237
+ 17 10239
= 10243 25
spec 56 2107 1807
refl 10242
law 10246
subst 10244 10237 2107 10245 10247
+ 1 10239
= 10240 10249
spec 56 5 1807
refl 10238
law 10252
subst 10250 244 5 10251 10253
subst 10241 10242 9502 10248 10254
* 51 25
+ 4519 55
= 10256 10257
* 51 8
+ 244 55
= 10259 10260
all 10261
spec 74 51 1807
spec 10262 5 10263
spec 10258 2107 10264
subst 10236 10238 9502 10255 10265
refl 10096
law 10267
subst 10235 10094 9502 10266 10268
subst 10100 10101 9962 10233 10269
* 9957 1
+ 55 10224
= 10271 10272
spec 8974 9952 8975
spec 10273 9502 10274
subst 9959 10096 9962 10270 10275
subst 9959 9962 9883 10093 10276
* 9953 523
* 9957 9433
= 10279 10271
refl 10278
law 10281
subst 10280 523 9502 9861 10282
* 1 9433
= 9434 10284
= 741 1
+ 9952 51
+ 9956 51
= 10288 1
+ 51 2139
+ 1 10290
+ 5 313
+ 51 8
= 10292 10293
spec 34 1 1807
spec 33 51 10295
spec 10294 2139 10296
+ 2139 51
+ 1 10298
+ 9955 51
+ 5 10300
= 10301 8
+ 9955 1
+ 1 9955
= 10303 10304
spec 15 2139 1807
spec 10305 51 10306
refl 10299
law 10308
subst 10302 10298 10290 10307 10309
+ 9956 1
+ 5 10303
= 10311 10312
spec 22 2139 8751
spec 10313 51 10314
subst 10289 10299 10291 10310 10315
subst 10289 10291 9953 10297 10316
s 9952
= 1 10288
+ 9952 0
s 10320
+ 9956 0
s 10322
= 10323 193
add0 9952
law 10325
refl 10321
law 10327
subst 10324 10320 9952 10326 10328
addS 9952 0
law 10330
subst 10289 10321 10318 10329 10331
refl 10287
law 10333
subst 10319 10287 10318 10332 10334
= 741 193
= 643 1
* 9604 1
* 8951 5
= 10339 1
+ 55 335
+ 244 9660
= 10342 1
+ 1 335
+ 5 9660
= 10345 8
spec 9855 1 9856
refl 10344
law 10348
subst 10346 335 2139 10347 10349
+ 1 9660
= 10342 10351
refl 10341
law 10353
subst 10352 55 1 9368 10354
subst 10343 10344 9952 10350 10355
* 8951 1
+ 55 9310
= 10357 10358
spec 8974 112 8975
spec 10359 1 10360
subst 10340 10341 9952 10356 10361
= 643 64
refl 385
law 10364
subst 10363 380 9604 9829 10365
subst 10337 10338 9952 10362 10366
refl 522
law 10368
subst 10336 385 9952 10367 10369
subst 10286 10318 10287 10335 10370
subst 10286 10287 9953 10317 10371
refl 524
law 10373
subst 10285 522 9953 10372 10374
subst 9951 10278 9954 10283 10375
subst 9951 9954 9883 10277 10376
refl 525
law 10378
subst 9950 524 9883 10377 10379
subst 9436 9884 9448 9949 10380
subst 9436 9448 529 9879 10381
gen 10382
gen 10383
gen 10384
gen 10385
mp 534 9432 10386
intro 10387
imp 501 8168
all 10389
imp 10390 89
all 10391
imp 10392 89
imp 204 10393
all 10394
spec 10394 1 1807
spec 92 1 1807
mp 92 10396 10397
intro 10398
imp 384 8168
all 10400
imp 10401 89
all 10402
imp 10403 89
imp 234 10404
imp 10394 10405
all 10406
= 7 0
imp 10408 89
all 10409
imp 10410 89
imp 10411 512
all 10412
imp 10413 89
all 10414
imp 10415 89
imp 97 10416
ind 10394
* 6 112
s 10419
* 10420 1
* 264 0
s 10422
= 10421 10423
imp 10424 89
all 10425
imp 10426 89
imp 10411 10427
all 10428
spec 10414 0 1807
spec 181 1 1807
imp 97 186
imp 262 10432
imp 108 4632
imp 1267 10434
all 10435
spec 125 193 1807
spec 10436 0 10437
spec 10433 1 10438
mp 10411 10439 1807
spec 97 1 1807
mp 97 10440 10441
mp 180 10431 10442
intro 10443
dne 10444
intro 10445
gen 10446
mp 10429 10430 10447
intro 10448
intro 10449
mp 10417 10418 10450
spec 7395 5 7396
mp 102 10452 7398
mp 234 10453 1807
mp 204 1807 10454
= 7 636
imp 10456 89
all 10457
imp 10458 89
* 6879 17
s 10460
= 8178 10461
imp 10462 89
all 10463
imp 10464 89
imp 10459 10465
all 10466
imp 10467 89
all 10468
imp 10469 89
* 462 5
= 10471 8381
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
= 113 112
imp 10478 89
all 10479
imp 10480 89
* 592 5
= 10482 8392
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 8159 10489
imp 8329 10490
imp 6877 10491
imp 6870 10492
imp 6422 6927
imp 326 10494
all 10495
* 760 5
s 8417
= 10497 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 234 10505
imp 7008 10506
imp 10496 10507
imp 6923 10508
all 10509
= 313 597
imp 10511 89
all 10512
imp 10513 89
= 59 765
imp 10515 89
all 10516
imp 10517 89
imp 445 10518
imp 326 10519
all 10520
* 793 5
* 6121 1
s 10523
= 10522 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 234 10531
imp 457 10532
imp 10521 10533
imp 10514 10534
all 10535
all 10536
spec 478 112 1807
spec 10537 17 10538
spec 10510 17 10539
spec 10493 5 10540
mp 441 10541 1807
mp 453 10542 1807
spec 92 17 1807
mp 10481 10543 10544
mp 815 10545 1807
= 7 638
imp 10547 89
all 10548
imp 10549 89
* 8522 17
s 10551
= 8554 10552
imp 10553 89
all 10554
imp 10555 89
imp 10550 10556
all 10557
imp 10558 89
all 10559
imp 10560 89
= 7 848
imp 10562 89
all 10563
imp 10564 89
* 7148 1
* 7179 17
s 10567
= 10566 10568
imp 10569 89
all 10570
imp 10571 89
imp 10565 10572
all 10573
imp 10574 89
all 10575
imp 10576 89
* 127 10552
+ 10578 17
* 8522 10579
s 10580
= 8554 10581
imp 10582 89
all 10583
imp 10584 89
imp 10550 10585
all 10586
* 17 8381
+ 10588 1
spec 10575 10589 1807
* 793 1
= 10591 5
imp 10592 89
all 10593
imp 10594 89
s 8627
* 8227 10596
* 112 10596
+ 10598 5
* 6879 10599
s 10600
= 1 10581
* 8522 1
s 10603
* 127 10604
+ 10605 1
* 8522 10606
s 10607
* 8524 10604
= 10608 10609
* 7179 1
s 10611
* 5 10612
+ 10613 1
* 7179 10614
s 10615
* 7179 5
s 10617
* 10618 10612
= 10616 10619
all 10620
spec 489 6879 1807
spec 10621 112 10622
spec 10610 5 10623
refl 10601
law 10625
subst 10602 10601 10597 10624 10626
= 1 127
imp 10628 89
* 8524 10552
= 8554 10630
imp 10631 89
all 10632
imp 10633 89
* 7179 446
s 10635
= 10591 10636
imp 10637 89
all 10638
imp 10639 89
* 10636 5
= 10591 10641
imp 10642 89
all 10643
imp 10644 89
imp 10640 10645
= 8474 17
imp 10647 89
all 10648
imp 10649 89
= 8474 69
imp 10651 89
all 10652
imp 10653 89
imp 10650 10654
all 10655
* 193 590
s 10657
spec 346 10658 1807
spec 10656 8227 10659
spec 10646 10596 10660
= 7 446
imp 10662 89
all 10663
imp 10664 89
= 10566 10636
imp 10666 89
all 10667
imp 10668 89
imp 8551 10669
spec 10670 1 1807
spec 210 1 1807
spec 209 127 10672
spec 349 1 1807
spec 348 127 10674
mp 10550 10675 1807
mp 1937 10673 10676
mp 10629 10677 1807
mp 10665 10671 10678
mp 8558 10661 10679
mp 10634 1807 10680
intro 10681
* 7179 112
s 10683
* 10636 10684
= 10566 10685
imp 10686 89
all 10687
imp 10688 89
subst 3390 1 127 1807 3512
* 848 765
s 10691
* 10692 1
= 10693 5
imp 10694 89
all 10695
imp 10696 89
* 10596 8227
= 1 10630
* 8524 1
* 1 8524
= 10700 10701
spec 66 8227 1807
spec 10702 10596 10703
refl 10597
law 10705
subst 10699 10597 10698 10704 10706
* 6091 1
= 10708 10552
imp 10709 89
all 10710
imp 10711 89
= 10693 10684
imp 10713 89
all 10714
imp 10715 89
* 10684 5
= 10693 10717
imp 10718 89
all 10719
imp 10720 89
imp 10716 10721
* 1022 798
s 10723
* 10724 1
= 10725 17
imp 10726 89
all 10727
imp 10728 89
= 10725 69
imp 10730 89
all 10731
imp 10732 89
imp 10729 10733
all 10734
spec 346 6062 1807
spec 10735 10596 10736
spec 10722 8227 10737
* 6062 17
= 10739 10596
spec 10710 17 1807
mp 10740 10741 1807
intro 10742
mp 10712 10738 10743
subst 10697 10698 10597 10707 10744
subst 10689 127 1 10690 10745
mp 10634 1807 10746
intro 10747
mp 10629 10682 10748
intro 10749
dne 10750
subst 10595 10597 10601 10627 10751
intro 10752
gen 10753
mp 10587 10590 10754
intro 10755
mp 10577 1807 10756
intro 10757
gen 10758
mp 10474 1807 10759
intro 10760
dne 10761
mp 10561 1807 10762
intro 10763
gen 10764
mp 10477 10546 10765
intro 10766
dne 10767
mp 10470 1807 10768
intro 10769
gen 10770
mp 10392 10455 10771
intro 10772
dne 10773
intro 10774
intro 10775
gen 10776
mp 10407 10451 10777
mp 10395 10399 10778
intro 10779
intro 10780
gen 10781
gen 10782
mp 521 10388 10783
intro 10784
s 148
* 17 10786
+ 10787 5
* 112 10788
s 10789
= 10790 1
* 17 17
* 5 10792
* 1 10793
* 1 17
+ 10795 2105
+ 10794 10796
+ 51 10797
s 430
* 10799 10786
= 1 10800
= 10800 1
+ 51 2105
+ 51 10795
* 10803 10804
+ 51 2107
+ 51 9437
* 10806 10807
= 10808 1
+ 10794 2105
+ 10804 10810
* 5 9441
+ 10812 2107
+ 10807 10813
= 10814 1
+ 10795 10810
+ 51 10816
+ 9437 10813
+ 51 10818
= 10819 313
+ 10812 1
+ 9437 10821
+ 9437 1
+ 10812 10823
= 10822 10824
+ 9460 8
+ 9460 1
+ 5 10827
= 10826 10828
all 10829
spec 34 10795 1807
spec 10830 10794 10831
spec 10825 2105 10832
refl 10817
law 10834
subst 10820 10816 10797 10833 10835
+ 10807 1
+ 51 10823
= 10837 10838
+ 8970 1
= 10840 10293
all 10841
spec 23 51 1807
spec 10842 10795 10843
spec 10839 10810 10844
subst 10815 10817 10798 10836 10845
* 51 10804
* 2105 10804
+ 10847 10848
* 51 10807
* 2107 10807
+ 10850 10851
= 10852 1
+ 10804 10848
+ 10807 10851
= 10855 10837
= 10851 1
+ 2105 10794
+ 2107 1
+ 1 2107
= 10859 10860
spec 15 2105 1807
spec 10861 10794 10862
* 2105 10795
+ 9757 10864
* 2107 51
* 2107 9437
+ 10866 10867
= 10868 1
+ 2105 10864
+ 2107 10867
= 10871 10859
= 10867 1
* 1 10792
* 5 10874
* 5 9440
* 17 10876
= 10877 1
* 64 10792
spec 9766 10792 9767
* 59 10792
* 69 9440
* 1 9440
= 10882 10883
= 70 10795
spec 66 5 1807
spec 10885 1 10886
refl 10881
law 10888
subst 10884 59 64 10887 10889
= 1 10882
spec 2131 1 2132
spec 84 10792 10892
subst 10891 10881 10875 10893 10889
subst 10878 10881 10879 10890 10894
subst 10878 10879 10794 10880 10895
* 17 10795
* 5 10897
* 112 9437
* 17 10899
= 10900 70
= 10899 1
* 10795 17
* 9437 1
* 5 335
= 10904 10905
spec 85 17 9307
spec 10906 17 10907
* 70 17
* 148 112
= 10910 2139
spec 2162 1 2163
refl 10909
law 10913
subst 10911 70 10795 10912 10914
= 1 10910
spec 9696 1 9697
spec 2130 17 10917
subst 10916 10909 10897 10918 10914
subst 10902 10909 10903 10915 10919
subst 10902 10903 10874 10908 10920
refl 10898
law 10922
subst 10901 10897 10874 10921 10923
spec 2173 10795 2174
subst 10873 10898 10875 10924 10925
subst 10873 10875 10794 10896 10926
refl 10870
law 10928
subst 10872 10864 10794 10927 10929
+ 1 10867
= 10868 10931
spec 53 2105 1807
refl 10865
law 10934
subst 10932 9757 2105 10933 10935
subst 10869 10870 10858 10930 10936
* 2107 313
+ 10866 2171
= 10938 10939
* 9462 8
* 9462 5
+ 10942 9690
= 10941 10943
all 10944
spec 74 2105 1807
spec 10945 51 10946
spec 10940 10795 10947
subst 10857 10865 10858 10937 10948
subst 10857 10858 10810 10863 10949
refl 10854
law 10951
subst 10856 10848 10810 10950 10952
+ 1 10851
= 10852 10954
= 10850 1
* 51 51
* 51 10795
+ 10957 10958
* 51 9437
+ 10957 10960
= 10961 1
+ 51 10958
+ 51 10960
= 10964 313
spec 56 10795 1807
refl 10963
law 10967
subst 10965 10958 10795 10966 10968
+ 1 10960
= 10961 10970
spec 56 51 1807
refl 10959
law 10973
subst 10971 10957 51 10972 10974
subst 10962 10963 10804 10969 10975
* 51 313
+ 10957 55
= 10977 10978
spec 10262 51 10263
spec 10979 10795 10980
subst 10956 10959 10804 10976 10981
refl 10849
law 10983
subst 10955 10847 10804 10982 10984
subst 10853 10854 10811 10953 10985
* 10806 1
+ 55 2171
= 10987 10988
spec 8974 2105 8975
spec 10989 10804 10990
subst 10809 10849 10811 10986 10991
subst 10809 10811 10798 10846 10992
* 10803 480
* 10806 10786
= 10995 10987
= 10786 1
+ 10795 51
+ 1 9437
= 10823 10999
spec 15 10795 1807
spec 11000 51 11001
s 10795
+ 9437 51
= 1 11004
= 11004 1
+ 10795 0
s 11007
+ 9437 0
s 11009
= 11010 193
add0 10795
law 11012
refl 11008
law 11014
subst 11011 11007 10795 11013 11015
addS 10795 0
law 11017
subst 11006 11008 11003 11016 11018
refl 10998
law 11020
subst 11005 10998 11003 11019 11021
= 10786 193
refl 480
law 11024
subst 11023 70 10795 10912 11025
subst 10997 11003 10998 11022 11026
subst 10997 10998 10804 11002 11027
refl 10994
law 11029
subst 10996 480 10804 11028 11030
* 1 10786
= 10800 11032
= 10799 1
+ 2105 51
spec 10861 51 10862
s 2105
+ 2107 51
= 1 11038
= 11038 1
+ 2105 0
s 11041
+ 2107 0
s 11043
= 11044 193
add0 2105
law 11046
refl 11042
law 11048
subst 11045 11041 2105 11047 11049
addS 2105 0
law 11051
subst 11040 11042 11037 11050 11052
refl 11035
law 11054
subst 11039 11035 11037 11053 11055
= 10799 193
refl 485
law 11058
subst 11057 69 2105 2164 11059
subst 11034 11037 11035 11056 11060
subst 11034 11035 10803 11036 11061
refl 486
law 11063
subst 11033 485 10803 11062 11064
subst 10802 10994 10805 11031 11065
subst 10802 10805 10798 10993 11066
subst 10801 486 10798 11067 11064
+ 10797 51
+ 9437 2107
+ 10812 11070
+ 11071 51
= 11072 1
+ 51 10796
+ 10794 11074
+ 10812 313
+ 51 10821
= 11076 11077
* 17 9465
+ 11079 8
+ 11079 1
+ 5 11081
= 11080 11082
all 11083
spec 34 10794 1807
spec 11084 51 11085
spec 11078 10796 11086
+ 10796 51
+ 10794 11088
+ 11070 51
+ 10812 11090
= 11091 10821
= 11090 1
+ 10795 10803
+ 9437 313
= 11095 10838
spec 10830 51 10831
spec 11096 2105 11097
+ 10795 11035
+ 9437 11038
= 11100 10823
refl 11099
law 11102
subst 11101 11035 10803 11036 11103
+ 11070 1
+ 9437 10859
= 11105 11106
+ 9460 5
+ 11108 1
= 11109 10826
all 11110
spec 23 10795 1807
spec 11111 2105 11112
spec 11107 51 11113
subst 11093 11099 11094 11104 11114
subst 11093 11094 11074 11098 11115
refl 11089
law 11117
subst 11092 11088 11074 11116 11118
+ 11071 1
+ 10812 11105
= 11120 11121
+ 11079 5
+ 11123 1
= 11124 11080
all 11125
spec 23 10794 1807
spec 11126 10796 11127
spec 11122 51 11128
subst 11073 11089 11075 11119 11129
subst 11073 11075 10798 11087 11130
s 10797
= 1 11072
+ 10797 0
s 11134
+ 11071 0
s 11136
= 11137 193
add0 10797
law 11139
refl 11135
law 11141
subst 11138 11134 10797 11140 11142
addS 10797 0
law 11144
subst 11073 11135 11132 11143 11145
refl 11069
law 11147
subst 11133 11069 11132 11146 11148
= 10790 193
= 10789 1
* 1 2105
+ 11152 5
+ 1 11153
* 17 11154
* 5 2107
+ 11156 17
+ 5 11157
* 112 11158
= 11159 1
* 17 11153
+ 70 11161
* 112 11157
+ 148 11163
= 11164 1
+ 10795 11161
+ 9437 11163
= 11167 10823
= 11163 1
* 17 11152
+ 11170 69
* 112 11156
+ 11172 430
= 11173 1
+ 10794 69
+ 10812 430
= 11176 10821
refl 11175
law 11178
subst 11177 69 2105 2164 11179
+ 1 430
= 11173 11181
= 11172 1
* 17 2105
* 1 11184
* 5 10151
= 11186 59
= 10151 1
* 2105 17
spec 2173 17 2174
* 69 17
= 10157 2139
refl 11191
law 11193
subst 11192 69 2105 2164 11194
= 1 10157
* 430 1
* 112 70
= 11197 11198
spec 9696 5 9697
spec 11199 17 11200
subst 11196 11191 11184 11201 11194
subst 11188 11191 11189 11195 11202
subst 11188 11189 10793 11190 11203
refl 11185
law 11205
subst 11187 11184 10793 11204 11206
* 10795 2105
spec 10906 2105 10907
* 70 2105
* 148 2107
= 11211 9439
refl 11210
law 11213
subst 11212 70 10795 10912 11214
= 1 11211
spec 2130 2105 10917
subst 11216 11210 11170 11217 11214
subst 11183 11210 11208 11215 11218
subst 11183 11208 11185 11209 11219
subst 11183 11185 10794 11207 11220
refl 11171
law 11222
subst 11182 11170 10794 11221 11223
subst 11174 11175 10810 11180 11224
+ 11156 1
* 112 11226
+ 11172 335
= 11227 11228
spec 9663 11152 9664
spec 11229 5 11230
subst 11169 11171 10810 11225 11231
refl 11166
law 11233
subst 11168 11161 10810 11232 11234
+ 1 11163
= 11164 11236
refl 11162
law 11238
subst 11237 70 10795 10912 11239
subst 11165 11166 10816 11235 11240
spec 9663 1 9664
spec 8818 11153 11242
subst 11160 11162 10816 11241 11243
subst 11160 10816 10797 10833 11244
= 10789 335
= 10788 1
+ 11153 1
+ 11157 5
= 11249 1
+ 11152 13
+ 11156 8
+ 5 11226
= 11252 11253
* 17 9462
+ 11255 8
+ 11255 1
+ 5 11257
= 11256 11258
all 11259
spec 34 11152 1807
spec 11260 1 11261
spec 11254 5 11262
+ 11152 8
+ 11156 18
= 11265 11226
refl 11264
law 11267
subst 11266 8 13 9018 11268
+ 11157 1
+ 11156 25
= 11270 11271
+ 11255 5
+ 11273 1
= 11274 11256
all 11275
spec 23 11152 1807
spec 11276 5 11277
spec 11272 1 11278
subst 11250 11264 11251 11269 11279
subst 11250 11251 11154 11263 11280
= 10788 13
= 10787 1
* 5 10804
* 17 10807
= 11285 1
+ 5 11152
spec 8137 11152 8138
* 5 10795
+ 8802 11289
* 17 9437
+ 8805 11291
= 11292 1
+ 5 11289
+ 17 11291
= 11295 25
= 11291 1
* 64 17
spec 9766 17 9767
* 59 17
* 69 112
= 11301 2139
refl 11300
law 11303
subst 11302 59 64 10887 11304
= 1 11301
spec 84 17 10892
subst 11306 11300 11289 11307 11304
subst 11297 11300 11298 11305 11308
subst 11297 11298 11152 11299 11309
refl 11294
law 11311
subst 11296 11289 11152 11310 11312
+ 1 11291
= 11292 11314
refl 11290
law 11316
subst 11315 8802 5 8828 11317
subst 11293 11294 11287 11313 11318
spec 8835 10795 8836
subst 11286 11290 11287 11319 11320
subst 11286 11287 11153 11288 11321
= 10787 70
refl 481
law 11324
subst 11323 480 10804 11028 11325
subst 11283 11284 11153 11322 11326
refl 482
law 11328
subst 11282 481 11153 11327 11329
subst 11247 11248 11154 11281 11330
refl 483
law 11332
subst 11246 482 11154 11331 11333
subst 11151 11155 10797 11245 11334
refl 484
law 11336
subst 11150 483 10797 11335 11337
subst 10791 11132 11069 11149 11338
subst 10791 11069 10798 11131 11339
subst 10791 10798 486 11068 11340
gen 11341
gen 11342
gen 11343
mp 490 10785 11344
intro 11345
* 5437 5
* 6062 1
s 11348
= 11347 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
= 58 446
imp 11357 89
all 11358
spec 6876 193 1807
spec 317 1 1807
mp 317 11360 11361
imp 710 186
imp 6723 11363
spec 10436 17 10437
spec 11364 112 11365
+ 193 5
= 11367 17
spec 499 5 1807
+ 6 17
= 11370 1
+ 51 13
+ 168 5
= 1 11373
= 11373 1
+ 51 17
+ 11376 5
= 11377 1
+ 51 18
= 11379 313
refl 10293
law 11381
subst 11380 8 13 9018 11382
+ 11376 1
+ 51 25
= 11384 11385
spec 10842 5 10843
spec 11386 1 11387
subst 11378 10293 11372 11383 11388
= 11373 13
= 168 1
+ 5 51
spec 8137 51 8138
+ 17 51
= 1 11394
= 11394 1
+ 5 0
s 11397
+ 17 0
s 11399
= 11400 193
add0 5
law 11402
refl 11398
law 11404
subst 11401 11397 5 11403 11405
addS 5 0
law 11407
subst 11396 11398 6 11406 11408
refl 11392
law 11410
subst 11395 11392 6 11409 11411
subst 11391 11392 8970 11393 11412
refl 7
law 11414
subst 11390 6 8970 11413 11415
subst 11375 10840 11372 11389 11416
subst 11374 7 11372 11417 11415
+ 313 5
spec 10842 1 10843
spec 10841 5 11420
= 11370 42
= 6 1
+ 1 51
spec 15 1 1807
spec 14 51 11425
= 1 11392
= 11392 1
+ 1 0
s 11429
= 11398 193
add0 1
law 11432
refl 11430
law 11434
subst 11431 11429 1 11433 11435
addS 1 0
law 11437
subst 11428 11430 193 11436 11438
refl 11424
law 11440
subst 11427 11424 193 11439 11441
subst 11423 11424 313 11426 11442
refl 11367
law 11444
subst 11422 193 313 11443 11445
subst 11371 11419 11372 11421 11446
subst 11371 11372 7 11418 11447
subst 11371 7 17 1807 11448
mp 11368 11369 11449
intro 11450
mp 501 11366 11451
mp 1311 11452 1807
mp 8159 11362 11453
* 7030 5
s 10708
= 11455 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
* 5437 1
* 5436 5436
* 5436 11465
s 11466
= 11464 11467
imp 11468 89
all 11469
= 313 5436
imp 11471 89
all 11472
imp 11473 89
spec 428 458 1807
spec 4385 446 4386
mp 4375 11476 4388
mp 6923 11477 1807
mp 11474 11475 11478
* 638 765
s 11480
* 11481 5
s 10693
= 11482 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
* 636 17
* 636 7029
* 11491 11492
+ 11493 5
* 7030 11494
= 11495 11456
imp 11496 89
all 11497
imp 11498 89
* 380 5436
* 3855 11500
+ 11501 1
spec 11488 11502 1807
* 5437 11502
* 6062 11501
s 11505
= 11504 11506
spec 11497 11501 1807
= 11495 1
* 5437 11501
+ 11510 11464
* 7030 11493
+ 11512 11455
= 11513 1
+ 11510 11467
* 7029 7029
* 7029 11516
s 11517
+ 11512 11518
= 11519 1
* 591 11501
s 11521
+ 11510 11522
* 6000 11493
s 11524
+ 11512 11525
= 11526 1
+ 5437 591
* 11528 11501
s 11529
+ 7030 6000
* 11531 11493
s 11532
* 1 11493
s 11534
= 11533 11535
= 1 6091
= 6091 1
+ 380 168
* 11539 590
s 11540
+ 636 380
* 11542 597
s 11543
= 11544 1
+ 5436 591
s 11546
= 1 11531
+ 7030 1
+ 7029 1
s 11550
= 11549 11551
spec 11 5436 1807
spec 11552 591 11553
refl 11528
law 11555
subst 11548 11528 11547 11554 11556
= 11544 193
* 11542 1
+ 646 385
= 11559 11560
+ 638 5
* 11562 1
+ 4240 59
= 11563 11564
all 11565
spec 80 380 1807
spec 11566 168 11567
spec 11561 590 11568
refl 11541
law 11570
subst 11558 11540 11546 11569 11571
subst 11545 11547 11528 11557 11572
s 3295
= 6091 11574
+ 380 17
s 11576
= 1 11542
addS 380 17
law 11579
refl 11539
law 11581
subst 11578 11539 11577 11580 11582
= 638 193
+ 636 112
= 1 11585
refl 11576
law 11587
subst 11586 11576 127 1807 11588
refl 636
law 11590
subst 11584 127 11576 11589 11591
subst 8981 11577 11539 11583 11592
refl 6062
law 11594
subst 11575 636 11539 11593 11595
subst 11538 11541 11528 11573 11596
subst 11537 6062 11528 11597 11595
refl 11530
law 11599
subst 11536 11528 6062 11598 11600
+ 11510 11521
s 11602
+ 11512 11524
s 11604
= 11605 193
= 1 11532
* 11531 1
* 7030 1
* 6000 1
+ 11609 11610
= 11608 11611
+ 11481 5
* 11613 1
* 11481 1
+ 11615 59
= 11614 11616
all 11617
spec 80 5437 1807
spec 11618 591 11619
spec 11612 11501 11620
refl 11529
law 11622
subst 11607 11529 11602 11621 11623
refl 11603
law 11625
subst 11606 11602 11529 11624 11626
addS 11510 11521
law 11628
subst 11527 11603 11530 11627 11629
subst 11527 11530 11506 11601 11630
+ 11512 193
= 11519 11632
= 1 11524
= 11524 1
* 168 3855
* 590 11500
* 11636 11637
* 597 11492
* 1 11639
= 11640 11517
* 380 11491
= 1 11642
= 11642 1
* 380 278
* 636 5188
= 11646 646
refl 11645
law 11648
subst 11647 278 590 1807 11649
+ 11156 9437
+ 2105 11651
+ 5 11652
= 1 11646
= 11646 1
+ 5 2105
* 9604 11656
* 8951 9443
= 11658 1
+ 11656 11651
+ 9443 1
+ 17 10859
= 11661 11662
spec 8709 2105 8710
spec 11663 11651 11664
* 51 11656
* 112 11656
+ 11666 11667
* 51 9443
* 127 9443
+ 11669 11670
= 11671 1
+ 11656 11667
+ 9443 11670
= 11674 11661
= 11670 1
+ 9437 11156
+ 1 9460
= 10827 11678
spec 15 9437 1807
spec 11679 11156 11680
* 112 2105
+ 148 11682
* 127 2107
+ 146 11684
= 11685 1
+ 9437 11682
+ 9460 11684
= 11688 10827
= 11684 1
* 5 430
* 17 3557
= 11692 70
refl 11691
law 11694
subst 11693 430 2107 9857 11695
* 9437 17
* 9460 1
* 17 9310
= 11698 11699
spec 2131 112 2132
spec 11700 17 11701
* 148 17
* 146 112
= 11704 2139
refl 11703
law 11706
subst 11705 148 9437 10192 11707
= 1 11704
* 146 1
* 127 70
= 11710 11711
spec 10167 5 10168
spec 11712 17 11713
subst 11709 11703 11682 11714 11707
subst 11690 11703 11697 11708 11715
subst 11690 11697 11691 11702 11716
subst 11690 11691 11156 11696 11717
refl 11687
law 11719
subst 11689 11682 11156 11718 11720
+ 1 11684
= 11685 11722
refl 11683
law 11724
subst 11723 148 9437 10192 11725
subst 11686 11687 11677 11721 11726
* 127 25
+ 146 9310
= 11728 11729
* 446 8
+ 2135 8967
= 11731 11732
all 11733
spec 74 112 1807
spec 11734 5 11735
spec 11730 2105 11736
subst 11676 11683 11677 11727 11737
subst 11676 11677 11651 11681 11738
refl 11673
law 11740
subst 11675 11667 11651 11739 11741
+ 1 11670
= 11671 11743
= 11669 1
* 51 2105
+ 244 11746
+ 4519 10237
= 11748 1
+ 5 11746
+ 17 10237
= 11751 25
spec 56 2105 1807
refl 11750
law 11754
subst 11752 11746 2105 11753 11755
+ 1 10237
= 11748 11757
refl 11747
law 11759
subst 11758 244 5 10251 11760
subst 11749 11750 11656 11756 11761
spec 10258 2105 10264
subst 11745 11747 11656 11762 11763
refl 11668
law 11765
subst 11744 11666 11656 11764 11766
subst 11672 11673 11660 11742 11767
spec 10359 11656 10360
subst 11659 11668 11660 11768 11769
subst 11659 11660 11653 11665 11770
* 9604 278
* 8951 5188
= 11773 10357
= 5188 1
* 11376 5
* 9604 17
= 11777 1
+ 244 69
+ 4519 430
= 11780 1
+ 5 69
+ 17 430
= 11783 25
refl 11782
law 11785
subst 11784 69 2105 2164 11786
= 11780 11181
refl 11779
law 11789
subst 11788 244 5 10251 11790
subst 11781 11782 11656 11787 11791
= 10338 10341
spec 8974 17 8975
spec 11793 5 11794
subst 11778 11779 11656 11792 11795
= 5188 10795
= 380 1
spec 6538 51 6539
= 1 9811
= 9811 1
= 9816 193
add0 17
law 11803
refl 11400
law 11805
subst 11802 11399 17 11804 11806
addS 17 0
law 11808
subst 11801 11400 168 11807 11809
refl 11394
law 11811
subst 11800 11394 168 11810 11812
subst 11798 11394 11376 11799 11813
refl 278
law 11815
subst 11797 168 11376 11814 11816
subst 11775 11776 11656 11796 11817
refl 11772
law 11819
subst 11774 278 11656 11818 11820
* 1 5188
= 11646 11822
subst 11823 380 9604 9829 11649
subst 11655 11772 11657 11821 11824
subst 11655 11657 11653 11771 11825
subst 11654 11645 11653 11826 11649
+ 5 9437
* 11376 11828
+ 17 9460
* 9604 11830
= 11831 1
+ 2105 11156
+ 11828 11833
+ 2107 11255
+ 11830 11835
= 11836 1
+ 9437 11833
+ 5 11838
+ 9460 11835
+ 17 11840
= 11841 25
= 11840 1
+ 2105 11677
+ 9460 11255
+ 2107 11845
= 11846 10859
refl 11844
law 11848
subst 11847 11677 11651 11681 11849
+ 9460 10859
+ 2107 10827
= 11851 11852
+ 9575 8
+ 9575 1
+ 5 11855
= 11854 11856
all 11857
spec 34 9437 1807
spec 11858 2105 11859
spec 11853 11156 11860
subst 11843 11844 11652 11850 11861
refl 11839
law 11863
subst 11842 11838 11652 11862 11864
+ 11830 1
+ 17 10827
= 11866 11867
spec 8709 9437 8710
spec 11868 11833 11869
subst 11837 11839 11653 11865 11870
* 51 11828
* 17 11828
+ 11872 11873
* 51 11830
* 112 11830
+ 11875 11876
= 11877 1
+ 11828 11873
+ 11830 11876
= 11880 11866
= 11876 1
+ 69 11291
* 112 9460
+ 430 11884
= 11885 1
+ 2105 11291
+ 2107 11884
= 11888 10859
= 11884 1
* 2105 112
spec 2173 112 2174
* 430 127
= 11893 9302
refl 11301
law 11895
subst 11894 69 2105 2164 11896
= 1 11893
spec 11199 112 11200
subst 11898 11301 11291 11899 11896
subst 11890 11301 11891 11897 11900
subst 11890 11891 11156 11892 11901
refl 11887
law 11903
subst 11889 11291 11156 11902 11904
+ 1 11884
= 11885 11906
refl 11883
law 11908
subst 11907 69 2105 2164 11909
subst 11886 11887 11833 11905 11910
* 112 25
+ 430 335
= 11912 11913
spec 9663 5 9664
spec 11914 9437 11915
subst 11882 11883 11833 11911 11916
refl 11879
law 11918
subst 11881 11873 11833 11917 11919
+ 1 11876
= 11877 11921
= 11875 1
+ 244 10960
* 51 9460
+ 4519 11925
= 11926 1
+ 5 10960
+ 17 11925
= 11929 25
spec 56 9437 1807
refl 11928
law 11932
subst 11930 10960 9437 11931 11933
+ 1 11925
= 11926 11935
refl 11924
law 11937
subst 11936 244 5 10251 11938
subst 11927 11928 11828 11934 11939
spec 10258 9437 10264
subst 11923 11924 11828 11940 11941
refl 11874
law 11943
subst 11922 11872 11828 11942 11944
subst 11878 11879 11834 11920 11945
spec 11793 11828 11794
subst 11832 11874 11834 11946 11947
subst 11832 11834 11653 11871 11948
* 11376 3855
* 9604 11491
= 11951 10338
= 11491 1
* 9604 5
* 8951 17
= 11955 1
+ 244 148
+ 4519 146
= 11958 1
+ 5 148
+ 17 146
= 11961 25
refl 11960
law 11963
subst 11962 148 9437 10192 11964
+ 1 146
= 11958 11966
refl 11957
law 11968
subst 11967 244 5 10251 11969
subst 11959 11960 11828 11965 11970
spec 10359 5 10360
subst 11956 11957 11828 11971 11972
= 11491 10795
refl 3855
law 11975
subst 11974 380 9604 9829 11976
subst 11953 11954 11828 11973 11977
refl 11950
law 11979
subst 11952 3855 11828 11978 11980
* 1 11491
= 11642 11982
refl 11636
law 11984
subst 11983 168 11376 11814 11985
subst 11644 11950 11829 11981 11986
subst 11644 11829 11653 11949 11987
subst 11644 11653 11645 11827 11988
subst 11644 11645 5436 11650 11989
subst 11643 11636 5436 11990 11985
* 7029 1
= 11992 11517
= 1 11639
= 11639 1
* 590 380
* 11996 5436
* 597 636
* 11998 7029
* 1 7029
= 11999 12000
spec 3309 380 3310
refl 11997
law 12003
subst 12001 11996 5436 12002 12004
= 1 11999
* 11998 1
* 597 646
= 12007 12008
spec 3340 380 3341
spec 12009 5436 12010
subst 12006 11997 11637 12011 12004
subst 11995 11997 11465 12005 12012
refl 11637
law 12014
subst 11994 11637 11465 12013 12015
refl 11466
law 12017
subst 11993 11465 11637 12016 12018
subst 11641 5436 11636 11991 12019
* 11491 1
* 6000 12021
* 11642 2087
= 12022 12023
* 6046 59
* 765 1
* 643 12026
= 12025 12027
all 12028
* 4252 59
* 952 70
= 12030 12031
all 12032
all 12033
spec 436 168 1807
spec 12034 590 12035
spec 12029 3855 12036
spec 12024 11500 12037
subst 11635 11638 11466 12020 12038
refl 11521
law 12040
subst 11634 11521 11466 12039 12041
refl 11515
law 12043
subst 11633 11466 11521 12042 12044
subst 11520 11523 11506 11631 12045
+ 11512 1
= 11513 12047
refl 11511
law 12049
subst 12048 11464 11467 1807 12050
subst 11514 11515 11506 12046 12051
+ 11493 1
* 7030 12053
+ 11512 11609
= 12054 12055
* 11481 8
+ 11482 11615
= 12057 12058
all 12059
spec 74 5437 1807
spec 12060 11501 12061
spec 12056 1 12062
subst 11509 11511 11506 12052 12063
mp 11507 11508 12064
intro 12065
mp 11499 11503 12066
intro 12067
mp 11490 1807 12068
intro 12069
gen 12070
mp 11470 11479 12071
intro 12072
dne 12073
mp 11463 1807 12074
intro 12075
gen 12076
mp 11359 11454 12077
intro 12078
dne 12079
mp 11356 1807 12080
intro 12081
gen 12082
mp 233 1807 12083
intro 12084
dne 12085
intro 12086
intro 12087
intro 12088
intro 12089
gen 12090
gen 12091
gen 12092
gen 12093
mp 479 11346 12094
intro 12095
* 3557 69
= 12097 1
* 112 83
* 112 69
* 127 12100
= 12101 1
* 112 9765
* 146 148
= 1 12104
spec 11712 70 11713
refl 432
law 12107
subst 12105 432 12103 12106 12108
= 12101 9310
= 12100 1
* 17 148
= 1 12112
= 12112 1
= 12112 70
refl 9765
law 12116
subst 12115 70 10795 10912 12117
subst 12114 11289 11152 11310 12118
subst 12113 9765 11152 12119 12117
* 17 64
= 11682 1
* 1 69
= 11691 59
refl 12123
law 12125
subst 12124 69 2105 2164 12126
* 10795 5
spec 10906 5 10907
* 70 5
= 11703 10795
refl 12130
law 12132
subst 12131 70 10795 10912 12133
= 1 11703
spec 2130 5 10917
subst 12135 12130 12121 12136 12133
subst 12122 12130 12128 12134 12137
subst 12122 12128 12123 12129 12138
subst 12122 12123 11152 12127 12139
= 12100 335
refl 83
law 12142
subst 12141 59 64 10887 12143
subst 12111 12121 11152 12140 12144
subst 12111 11152 9765 12120 12145
refl 12099
law 12147
subst 12110 83 9765 12146 12148
subst 12102 12103 432 12109 12149
spec 10166 59 10169
subst 12098 12099 432 12150 12151
gen 12152
gen 12153
gen 12154
gen 12155
mp 437 12096 12156
intro 12157
spec 419 1 1807
mp 326 12159 1807
* 17 10792
s 12161
= 979 12162
imp 12163 89
all 12164
imp 12165 89
s 59
* 6 12167
= 12168 423
spec 12164 12167 1807
s 64
* 193 12171
* 1 1
* 1 12173
s 12174
= 12172 12175
subst 4368 5 193 1807 4370
* 6 5
s 12178
* 5681 12179
= 12180 1
+ 12173 12174
+ 12173 12182
+ 12173 12183
+ 1 12184
+ 1 12185
+ 1 12186
+ 51 12187
+ 51 12188
* 193 193
* 193 12190
s 12191
* 6 6
* 6 12193
s 12194
= 1 12195
= 12195 1
+ 12188 51
+ 421 422
+ 421 12199
+ 421 12200
+ 5 12201
+ 5 12202
+ 5 12203
+ 51 12204
+ 12205 51
= 12206 1
+ 12187 51
+ 51 12208
+ 12204 51
+ 51 12210
= 12211 313
= 12210 1
+ 51 12186
+ 1 12214
spec 10294 12186 10296
+ 12186 51
+ 1 12217
+ 12203 51
+ 5 12219
= 12220 8
= 12219 1
+ 51 12185
+ 1 12223
spec 10294 12185 10296
+ 12185 51
+ 1 12226
+ 12202 51
+ 5 12228
= 12229 8
= 12228 1
+ 51 12184
+ 1 12232
spec 10294 12184 10296
+ 12184 51
+ 1 12235
+ 12201 51
+ 5 12237
= 12238 8
= 12237 1
+ 51 12183
+ 12173 12241
+ 421 313
+ 421 1
+ 51 12244
= 12243 12245
+ 10792 8
+ 10792 1
+ 5 12248
= 12247 12249
all 12250
spec 34 12173 1807
spec 12251 51 12252
spec 12246 12183 12253
+ 12183 51
+ 12173 12255
+ 12200 51
+ 421 12257
= 12258 12244
= 12257 1
+ 51 12182
+ 12173 12261
spec 12246 12182 12253
+ 12182 51
+ 12173 12264
+ 12199 51
+ 421 12266
= 12267 12244
= 12266 1
+ 51 12174
+ 12173 12270
spec 12246 12174 12253
+ 12174 51
+ 12173 12273
+ 422 51
+ 421 12275
= 12276 12244
+ 422 1
+ 1 422
= 12278 12279
spec 15 12174 1807
spec 12280 51 12281
refl 12274
law 12283
subst 12277 12273 12270 12282 12284
+ 12199 1
+ 421 12278
= 12286 12287
+ 10792 5
+ 12289 1
= 12290 12247
all 12291
spec 23 12173 1807
spec 12292 12174 12293
spec 12288 51 12294
subst 12269 12274 12271 12285 12295
subst 12269 12271 12261 12272 12296
refl 12265
law 12298
subst 12268 12264 12261 12297 12299
+ 12200 1
+ 421 12286
= 12301 12302
spec 12292 12182 12293
spec 12303 51 12304
subst 12260 12265 12262 12300 12305
subst 12260 12262 12241 12263 12306
refl 12256
law 12308
subst 12259 12255 12241 12307 12309
+ 12201 1
+ 421 12301
= 12311 12312
spec 12292 12183 12293
spec 12313 51 12314
subst 12240 12256 12242 12310 12315
subst 12240 12242 12232 12254 12316
refl 12236
law 12318
subst 12239 12235 12232 12317 12319
+ 12202 1
+ 5 12311
= 12321 12322
spec 22 12184 8751
spec 12323 51 12324
subst 12231 12236 12233 12320 12325
subst 12231 12233 12223 12234 12326
refl 12227
law 12328
subst 12230 12226 12223 12327 12329
+ 12203 1
+ 5 12321
= 12331 12332
spec 22 12185 8751
spec 12333 51 12334
subst 12222 12227 12224 12330 12335
subst 12222 12224 12214 12225 12336
refl 12218
law 12338
subst 12221 12217 12214 12337 12339
+ 12204 1
+ 5 12331
= 12341 12342
spec 22 12186 8751
spec 12343 51 12344
subst 12213 12218 12215 12340 12345
subst 12213 12215 12188 12216 12346
refl 12209
law 12348
subst 12212 12208 12188 12347 12349
+ 12205 1
+ 51 12341
= 12351 12352
spec 10842 12187 10843
spec 12353 51 12354
subst 12207 12209 12189 12350 12355
s 12188
= 1 12206
+ 12188 0
s 12359
+ 12205 0
s 12361
= 12362 193
add0 12188
law 12364
refl 12360
law 12366
subst 12363 12359 12188 12365 12367
addS 12188 0
law 12369
subst 12207 12360 12357 12368 12370
refl 12198
law 12372
subst 12358 12198 12357 12371 12373
= 12195 193
= 12194 1
+ 1 12173
+ 1 12377
+ 51 12378
* 313 12379
+ 5 421
+ 5 12381
+ 51 12382
* 8970 12383
= 12384 1
+ 1 12183
+ 12379 12386
+ 5 12200
+ 12383 12388
= 12389 1
+ 12378 12386
+ 51 12391
+ 12382 12388
+ 51 12393
= 12394 313
= 12393 1
+ 12377 12386
+ 1 12397
+ 12381 12388
+ 5 12399
= 12400 8
= 12399 1
+ 12173 12386
+ 1 12403
+ 421 12388
+ 5 12405
= 12406 8
+ 421 8
+ 5 12244
= 12408 12409
spec 12251 1 12252
spec 12410 12183 12411
refl 12404
law 12413
subst 12407 12403 12185 12412 12414
+ 12381 1
= 12416 12409
spec 22 12173 8751
spec 12417 12386 12418
subst 12402 12404 12186 12415 12419
refl 12398
law 12421
subst 12401 12397 12186 12420 12422
+ 12382 1
+ 5 12416
= 12424 12425
spec 22 12377 8751
spec 12426 12386 12427
subst 12396 12398 12187 12423 12428
refl 12392
law 12430
subst 12395 12391 12187 12429 12431
+ 12383 1
+ 51 12424
= 12433 12434
spec 10842 12378 10843
spec 12435 12386 12436
subst 12390 12392 12188 12432 12437
* 51 12379
* 1 12379
+ 12439 12440
* 51 12383
* 5 12383
+ 12442 12443
= 12444 1
+ 12379 12440
+ 12383 12443
= 12447 12433
= 12443 1
* 1 12378
+ 52 12450
* 5 12382
+ 8802 12452
= 12453 1
+ 1 12450
+ 5 12452
= 12456 8
= 12452 1
* 1 12377
+ 12173 12459
* 5 12381
+ 421 12461
= 12462 12244
* 5 8
+ 421 59
= 12464 12465
spec 73 1 8856
spec 12466 12173 12467
refl 12460
law 12469
subst 12463 12459 12182 12468 12470
spec 12466 12377 12467
subst 12458 12460 12183 12471 12472
refl 12455
law 12474
subst 12457 12450 12183 12473 12475
+ 1 12452
= 12453 12477
refl 12451
law 12479
subst 12478 52 1 8864 12480
subst 12454 12455 12386 12476 12481
spec 8871 12378 8872
subst 12449 12451 12386 12482 12483
refl 12446
law 12485
subst 12448 12440 12386 12484 12486
+ 1 12443
= 12444 12488
= 12442 1
* 51 12378
+ 10957 12491
* 51 12382
+ 10957 12493
= 12494 1
+ 51 12491
+ 51 12493
= 12497 313
= 12493 1
* 51 12377
+ 55 12500
* 51 12381
+ 244 12502
= 12503 1
+ 1 12500
+ 5 12502
= 12506 8
= 12502 1
* 51 12173
+ 55 12509
* 51 421
+ 244 12511
= 12512 1
+ 1 12509
+ 5 12511
= 12515 8
spec 56 12173 1807
refl 12514
law 12518
subst 12516 12509 12173 12517 12519
+ 1 12511
= 12512 12521
refl 12510
law 12523
subst 12522 55 1 9368 12524
subst 12513 12514 12377 12520 12525
spec 10262 1 10263
spec 10261 12173 12527
subst 12508 12510 12377 12526 12528
refl 12505
law 12530
subst 12507 12500 12377 12529 12531
+ 1 12502
= 12503 12533
refl 12501
law 12535
subst 12534 55 1 9368 12536
subst 12504 12505 12378 12532 12537
spec 10261 12377 12527
subst 12499 12501 12378 12538 12539
refl 12496
law 12541
subst 12498 12491 12378 12540 12542
+ 1 12493
= 12494 12544
refl 12492
law 12546
subst 12545 10957 51 10972 12547
subst 12495 12496 12379 12543 12548
spec 10979 12378 10980
subst 12490 12492 12379 12549 12550
refl 12441
law 12552
subst 12489 12439 12379 12551 12553
subst 12445 12446 12387 12487 12554
spec 8974 1 8975
spec 8973 12379 12556
subst 12385 12441 12387 12555 12557
subst 12385 12387 12188 12438 12558
* 313 12190
* 8970 12193
= 12561 8971
= 12193 1
* 313 313
* 8970 8970
= 12565 1
+ 313 12377
spec 10841 12377 11420
* 1 313
+ 10977 12569
* 51 8970
* 5 8970
+ 12571 12572
= 12573 1
+ 313 12569
+ 8970 12572
= 12576 10840
= 12572 1
+ 52 12173
+ 8802 421
+ 1 421
= 12580 12581
refl 12579
law 12583
subst 12582 52 1 8864 12584
spec 8871 1 8872
subst 12578 12579 12377 12585 12586
refl 12575
law 12588
subst 12577 12569 12377 12587 12589
+ 1 12572
= 12573 12591
= 12571 1
+ 10957 244
= 12594 1
+ 51 55
+ 51 244
= 12597 313
refl 12596
law 12599
subst 12598 55 1 9368 12600
+ 1 244
= 12594 12602
refl 10978
law 12604
subst 12603 10957 51 10972 12605
subst 12595 12596 313 12601 12606
spec 10979 1 10980
subst 12593 10978 313 12607 12608
refl 12570
law 12610
subst 12592 10977 313 12609 12611
subst 12574 12575 12567 12590 12612
spec 8973 313 12556
subst 12566 12570 12567 12613 12614
subst 12566 12567 12379 12568 12615
* 313 193
* 8970 6
= 12618 8971
refl 12617
law 12620
subst 12619 193 313 11443 12621
* 1 6
= 12193 12623
refl 12190
law 12625
subst 12624 193 313 11443 12626
subst 12563 12617 12564 12622 12627
subst 12563 12564 12379 12616 12628
refl 12560
law 12630
subst 12562 12190 12379 12629 12631
* 1 12193
= 12194 12633
refl 12191
law 12635
subst 12634 193 313 11443 12636
subst 12376 12560 12380 12632 12637
subst 12376 12380 12188 12559 12638
refl 12192
law 12640
subst 12375 12191 12188 12639 12641
subst 12197 12357 12198 12374 12642
subst 12197 12198 12189 12356 12643
subst 12196 12192 12189 12644 12641
+ 51 313
+ 51 12377
* 12646 12647
+ 51 8970
+ 51 12381
* 12649 12650
= 12651 1
+ 1 12386
+ 51 12653
+ 12647 12654
+ 5 12388
+ 51 12656
+ 12650 12657
= 12658 1
+ 12377 12654
+ 51 12660
+ 12381 12657
+ 51 12662
= 12663 313
= 12662 1
+ 12173 12654
+ 1 12666
+ 421 12657
+ 5 12668
= 12669 8
= 12668 1
+ 12173 12653
+ 51 12672
+ 421 12656
+ 51 12674
= 12675 313
= 12674 1
spec 12410 12386 12411
subst 12677 12404 12186 12415 12678
refl 12673
law 12680
subst 12676 12672 12186 12679 12681
spec 12246 12653 12253
subst 12671 12673 12214 12682 12683
refl 12667
law 12685
subst 12670 12666 12214 12684 12686
spec 12417 12654 12418
subst 12665 12667 12215 12687 12688
subst 12665 12215 12188 12216 12689
refl 12661
law 12691
subst 12664 12660 12188 12690 12692
+ 12650 1
+ 51 12416
= 12694 12695
spec 10842 12377 10843
spec 12696 12654 12697
subst 12659 12661 12189 12693 12698
* 51 12647
* 313 12647
+ 12700 12701
* 51 12650
* 8970 12650
+ 12703 12704
= 12705 1
+ 12647 12701
+ 12650 12704
= 12708 12694
= 12704 1
+ 1 12182
+ 12647 12711
+ 5 12199
+ 12650 12713
= 12714 1
+ 12377 12711
+ 51 12716
+ 12381 12713
+ 51 12718
= 12719 313
= 12718 1
+ 12173 12711
+ 1 12722
+ 421 12713
+ 5 12724
= 12725 8
spec 12410 12182 12411
refl 12723
law 12728
subst 12726 12722 12386 12727 12729
spec 12417 12711 12418
subst 12721 12723 12653 12730 12731
refl 12717
law 12733
subst 12720 12716 12653 12732 12734
spec 12696 12711 12697
subst 12715 12717 12654 12735 12736
* 1 12647
+ 12700 12738
* 5 12650
+ 12703 12740
= 12741 1
+ 12647 12738
+ 12650 12740
= 12744 12694
= 12740 1
+ 52 12459
+ 8802 12461
= 12748 1
+ 1 12459
+ 5 12461
= 12751 8
refl 12750
law 12753
subst 12752 12459 12182 12468 12754
+ 1 12461
= 12748 12756
refl 12747
law 12758
subst 12757 52 1 8864 12759
subst 12749 12750 12711 12755 12760
spec 8871 12377 8872
subst 12746 12747 12711 12761 12762
refl 12743
law 12764
subst 12745 12738 12711 12763 12765
+ 1 12740
= 12741 12767
= 12703 1
+ 10957 12500
+ 10957 12502
= 12771 1
+ 51 12500
+ 51 12502
= 12774 313
refl 12773
law 12776
subst 12775 12500 12377 12529 12777
= 12771 12533
refl 12770
law 12780
subst 12779 10957 51 10972 12781
subst 12772 12773 12647 12778 12782
spec 10979 12377 10980
subst 12769 12770 12647 12783 12784
refl 12739
law 12786
subst 12768 12700 12647 12785 12787
subst 12742 12743 12712 12766 12788
spec 8973 12647 12556
subst 12710 12739 12712 12789 12790
subst 12710 12712 12654 12737 12791
refl 12707
law 12793
subst 12709 12701 12654 12792 12794
+ 1 12704
= 12705 12796
refl 12702
law 12798
subst 12797 12700 12647 12785 12799
subst 12706 12707 12655 12795 12800
* 12649 1
+ 55 8971
= 12802 12803
spec 8974 313 8975
spec 12804 12647 12805
subst 12652 12702 12655 12801 12806
subst 12652 12655 12189 12699 12807
* 193 1
s 12809
* 12646 12810
* 12649 12179
= 12812 12802
= 12179 1
+ 12377 51
+ 12381 51
= 12816 1
+ 51 12173
+ 1 12818
spec 10294 12173 10296
+ 12173 51
+ 1 12821
+ 421 51
+ 5 12823
= 12824 8
= 12244 12581
spec 15 12173 1807
spec 12826 51 12827
refl 12822
law 12829
subst 12825 12821 12818 12828 12830
spec 12417 51 12418
subst 12817 12822 12819 12831 12832
subst 12817 12819 12647 12820 12833
s 12377
= 1 12816
+ 12377 0
s 12837
+ 12381 0
s 12839
= 12840 193
add0 12377
law 12842
refl 12838
law 12844
subst 12841 12837 12377 12843 12845
addS 12377 0
law 12847
subst 12817 12838 12835 12846 12848
refl 12815
law 12850
subst 12836 12815 12835 12849 12851
= 12179 193
= 12178 1
* 313 1
* 8970 5
= 12856 1
+ 55 12173
+ 244 421
= 12859 12581
refl 12858
law 12861
subst 12860 55 1 9368 12862
spec 8973 1 12556
subst 12857 12858 12377 12863 12864
= 12178 64
refl 12809
law 12867
subst 12866 193 313 11443 12868
subst 12854 12855 12377 12865 12869
refl 12810
law 12871
subst 12853 12809 12377 12870 12872
subst 12814 12835 12815 12852 12873
subst 12814 12815 12647 12834 12874
refl 12811
law 12876
subst 12813 12810 12647 12875 12877
* 1 12179
= 12180 12879
s 193
= 5681 1
+ 313 51
+ 8970 51
= 12884 1
+ 51 11424
+ 51 11392
= 12887 313
refl 12886
law 12889
subst 12888 11424 313 11426 12890
spec 10841 51 11420
subst 12885 12886 12646 12891 12892
s 313
= 1 12884
+ 313 0
s 12896
+ 8970 0
s 12898
= 12899 193
add0 313
law 12901
refl 12897
law 12903
subst 12900 12896 313 12902 12904
addS 313 0
law 12906
subst 12885 12897 12894 12905 12907
refl 12883
law 12909
subst 12895 12883 12894 12908 12910
= 5681 193
refl 12881
law 12913
subst 12912 193 313 11443 12914
subst 12882 12894 12883 12911 12915
subst 12882 12883 12646 12893 12916
* 12881 12810
refl 12918
law 12919
subst 12880 12881 12646 12917 12920
subst 12181 12811 12648 12878 12921
subst 12181 12648 12189 12808 12922
subst 12181 12189 12192 12645 12923
subst 12176 193 5 12177 12924
mp 12169 12170 12925
intro 12926
mp 12166 1807 12927
intro 12928
gen 12929
mp 196 12160 12930
intro 12931
dne 12932
intro 12933
gen 12934
mp 429 12158 12935
intro 12936
spec 198 1 1807
spec 1984 1 1985
mp 326 12939 1807
subst 3390 1 0 1807 3512
mp 1982 12940 12941
intro 12942
mp 192 12938 12943
intro 12944
gen 12945
mp 420 12937 12946
intro 12947
imp 407 89
all 12949
= 7416 17
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
imp 691 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
* 193 5
spec 397 12961 1807
spec 12960 17 12962
imp 699 89
all 12964
imp 12965 89
spec 12964 1 1807
imp 7423 699
* 459 1
+ 12969 5
= 12970 590
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 5153 12975
imp 12976 89
imp 12977 5162
all 12978
= 400 597
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 268 12984
imp 12985 89
= 597 270
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 268 12991
imp 12992 89
imp 12986 12993
all 12994
all 12995
spec 411 112 1807
spec 12996 17 12997
spec 12979 5 12998
spec 12968 1 12999
mp 407 13000 1807
mp 277 12967 13001
intro 13002
mp 12966 1807 13003
intro 13004
gen 13005
mp 12950 12963 13006
intro 13007
dne 13008
gen 13009
gen 13010
gen 13011
mp 418 12948 13012
intro 13013
mp 406 1807 7562
intro 13015
dne 13016
mp 268 1807 13017
mp 404 1807 1807
intro 13019
intro 13020
mp 406 1807 13021
intro 13022
dne 13023
spec 542 1 1807
= 1 7575
subst 13026 400 127 1807 7583
subst 3818 400 270 7584 13027
mp 271 13025 13028
intro 13029
mp 544 1807 13030
intro 13031
gen 13032
mp 403 13024 13033
intro 13034
dne 13035
mp 274 13018 13036
intro 13037
intro 13038
gen 13039
gen 13040
gen 13041
gen 13042
mp 412 13014 13043
intro 13044
= 386 168
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 384 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 396 13055
all 13056
= 7 168
imp 13058 89
all 13059
imp 13060 89
+ 979 5
= 13062 0
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13061 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
ind 396
+ 58 0
= 13074 0
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 317 13079
imp 13080 89
spec 13070 0 1807
mp 317 1807 11361
* 193 0
+ 13084 0
= 13085 0
spec 13076 0 1807
* 6 0
+ 13088 0
= 13089 1
mul0 193
law 13091
add0 13084
law 13093
subst 13090 13084 0 13092 13094
mp 13086 13087 13095
intro 13096
mp 13078 13083 13097
intro 13098
mp 13081 13082 13099
intro 13100
mp 13072 13073 13101
+ 646 5
= 13103 380
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 10459 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
mp 390 1807 1807
intro 13114
intro 13115
mp 392 1807 13116
intro 13117
dne 13118
+ 4240 5
= 13120 636
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 10550 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
= 6 380
imp 13131 89
= 5376 636
imp 13133 89
all 13134
imp 13135 89
+ 646 168
= 13137 380
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13136 13142
imp 13143 89
spec 13128 6 1807
imp 11391 89
= 5381 5
imp 13147 89
all 13148
imp 13149 89
imp 13146 13150
imp 4632 13151
spec 210 6 1807
spec 13152 380 13153
mp 6744 13154 1807
mp 13132 13155 1807
mp 13136 1807 13156
+ 385 6
= 13158 168
spec 13139 1 1807
+ 643 168
= 13161 1
s 386
s 7605
= 13164 193
refl 13163
law 13166
subst 13165 386 17 1807 13167
addS 385 5
law 13169
subst 13162 13163 168 13168 13170
mp 13159 13160 13171
intro 13172
mp 13141 13157 13173
intro 13174
mp 13144 13145 13175
intro 13176
mp 13130 1807 13177
intro 13178
+ 646 0
= 13180 380
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 4379 13185
imp 13186 89
spec 13128 0 1807
spec 317 112 1807
mp 4379 1807 13189
* 380 193
+ 13191 0
= 13192 168
spec 13182 193 1807
+ 8035 0
= 13195 1
+ 385 380
= 7880 1
+ 64 1
+ 64 168
= 13199 13200
= 1 636
= 1 168
refl 6
law 13204
subst 13203 6 380 1807 13205
refl 380
law 13207
subst 13202 380 6 13206 13208
+ 58 6
refl 13210
law 13211
subst 13201 6 380 13209 13212
subst 13198 13158 168 13171 13213
mulS 380 1
law 13215
add0 13191
law 13217
subst 13196 13191 13197 13216 13218
subst 13196 13197 168 13214 13219
mp 13193 13194 13220
intro 13221
mp 13184 13190 13222
intro 13223
mp 13187 13188 13224
intro 13225
mp 13130 1807 13226
intro 13227
mp 13132 13179 13228
intro 13229
dne 13230
mp 13130 1807 13231
intro 13232
gen 13233
mp 389 13119 13234
intro 13235
dne 13236
intro 13237
mp 392 1807 7770
intro 13239
dne 13240
mp 384 13238 13241
mp 13113 1807 13242
intro 13243
gen 13244
mp 395 1807 13245
intro 13246
dne 13247
intro 13248
gen 13249
mp 13057 13102 13250
gen 13251
mp 398 13045 13252
intro 13253
= 8 380
imp 13255 89
all 13256
imp 13257 89
imp 13258 365
imp 326 13259
all 13260
imp 13261 369
imp 13262 89
imp 13263 89
imp 326 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 377 13269
all 13270
imp 216 89
all 13272
imp 13273 89
imp 13274 365
imp 326 13275
all 13276
imp 13277 200
imp 13278 89
imp 13279 89
imp 326 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
ind 377
= 59 168
imp 13287 89
all 13288
imp 13289 89
imp 13274 13290
imp 326 13291
all 13292
imp 102 89
imp 13293 13294
imp 13295 89
imp 13296 89
imp 317 13297
imp 13298 89
spec 13283 193 1807
= 313 0
imp 13301 89
all 13302
imp 13303 89
spec 181 0 1807
imp 108 326
imp 322 13306
all 13307
spec 125 51 1807
spec 13308 1 13309
spec 13307 0 13310
mp 326 13311 1807
mp 13274 13312 1807
mp 13304 13305 13313
intro 13314
dne 13315
intro 13316
intro 13317
gen 13318
mp 13293 1807 13319
mp 102 13320 7398
intro 13321
mp 13296 13083 13322
intro 13323
mp 13299 13300 13324
intro 13325
mp 13285 13286 13326
= 8 636
imp 13328 89
all 13329
imp 13330 89
imp 13331 365
imp 326 13332
all 13333
imp 710 89
imp 13334 13335
imp 13336 89
imp 13337 89
imp 326 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
* 5 168
= 313 13344
imp 13345 89
all 13346
imp 13347 89
* 17 380
= 59 13349
imp 13350 89
all 13351
imp 13352 89
imp 13258 13353
imp 326 13354
all 13355
= 113 13344
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 13356 13361
imp 13362 89
imp 13363 89
imp 13348 13364
imp 13365 89
spec 13341 12623 1807
= 313 168
imp 13368 89
all 13369
imp 13370 89
spec 333 1 1807
spec 332 6 13372
mp 326 13373 1807
spec 317 5 1807
mp 13371 13374 13375
mp 13348 1807 13376
imp 13203 89
= 70 112
imp 13379 89
all 13380
imp 13381 89
= 70 148
imp 13383 89
all 13384
imp 13385 89
imp 13382 13386
spec 346 1 1807
spec 345 5 13388
spec 13387 168 13389
imp 445 494
imp 326 13391
spec 13392 1 1807
mp 326 13393 1807
spec 348 17 10674
spec 209 168 10672
mp 13258 13396 1807
mp 13378 13397 1807
mp 384 13395 13398
mp 361 13394 13399
mp 365 13390 13400
mp 13353 1807 13401
intro 13402
= 64 13344
spec 13351 5 1807
= 10795 13349
subst 3390 1 168 1807 3512
* 1 380
= 385 13408
spec 66 168 1807
spec 13409 5 13410
subst 13406 168 1 13407 13411
mp 13404 13405 13412
intro 13413
mp 13353 1807 13414
intro 13415
mp 13378 13403 13416
intro 13417
dne 13418
intro 13419
intro 13420
gen 13421
mp 13356 1807 13422
= 8 13344
imp 13424 89
all 13425
imp 13426 89
spec 6530 1 6531
spec 8278 12623 13428
mp 121 13429 1807
spec 356 1 1807
spec 355 6 13431
mp 13371 13432 13375
mp 13427 13430 13433
mp 13360 13423 13434
intro 13435
mp 13363 13377 13436
intro 13437
mp 13366 13367 13438
intro 13439
intro 13440
mp 121 1807 1807
intro 13442
intro 13443
mp 370 1807 13444
intro 13445
dne 13446
mp 121 13441 13447
intro 13448
mp 368 1807 1807
intro 13450
intro 13451
mp 370 1807 13452
intro 13453
dne 13454
mp 368 13449 13455
intro 13456
mp 371 1807 1807
intro 13458
intro 13459
mp 373 1807 13460
intro 13461
dne 13462
mp 371 13457 13463
intro 13464
mp 373 1807 6701
intro 13466
dne 13467
mp 326 13465 13468
intro 13469
mp 374 13470 1807
mp 13343 1807 13471
intro 13472
gen 13473
mp 376 1807 13474
intro 13475
dne 13476
intro 13477
gen 13478
mp 13271 13327 13479
gen 13480
mp 379 13254 13481
intro 13482
+ 8805 1
= 13484 69
imp 13485 89
all 13486
imp 13487 89
= 25 8805
imp 13489 89
all 13490
imp 13491 89
= 113 9649
imp 13493 89
all 13494
imp 13495 89
+ 9649 1
= 13497 5
imp 13498 89
all 13499
imp 13500 89
imp 13501 121
imp 13496 13502
spec 8279 8802 8280
spec 13503 59 13504
= 5 8802
imp 1665 121
spec 110 5 1807
spec 13507 8802 13508
= 1 8805
refl 8802
law 13511
subst 13510 8802 5 8828 13512
mp 13506 13509 13513
mp 13492 13505 13514
= 13497 148
imp 13516 89
all 13517
imp 13518 89
imp 326 13519
imp 10481 13520
= 147 9660
imp 13522 89
all 13523
imp 13524 89
imp 108 13525
imp 8329 13526
all 13527
= 1676 112
imp 13529 89
all 13530
imp 13531 89
+ 2110 1
= 13533 148
imp 13534 89
all 13535
imp 13536 89
imp 108 13537
imp 13532 13538
all 13539
all 13540
spec 157 5 1807
spec 13541 5 13542
spec 13528 51 13543
spec 13521 1 13544
mp 6736 13545 6738
mp 326 13546 1807
mp 13488 13515 13547
intro 13548
gen 13549
gen 13550
mp 357 13483 13551
intro 13552
+ 11394 1
= 13554 11392
imp 13555 89
all 13556
imp 13557 89
= 9527 18
imp 13559 89
all 13560
imp 13561 89
imp 13562 8276
all 13563
spec 166 5 1807
spec 13564 1 13565
spec 164 51 13566
= 169 11392
imp 13568 89
all 13569
imp 13570 89
= 13554 168
imp 13572 89
all 13573
imp 13574 89
+ 9811 1
= 13576 380
imp 13577 89
all 13578
imp 13579 89
= 13576 5
imp 13581 89
all 13582
imp 13583 89
imp 4632 13584
imp 13580 13585
+ 8982 1
= 13587 17
imp 13588 89
all 13589
imp 13590 89
= 13587 5
imp 13592 89
all 13593
imp 13594 89
imp 108 13595
imp 13591 13596
all 13597
spec 125 11392 1807
spec 13598 6 13599
spec 13586 11424 13600
= 11392 6
imp 11396 13584
spec 110 11392 1807
spec 13603 6 13604
subst 13203 6 8970 11413 13205
subst 11396 8970 6 13606 11393
mp 13602 13605 13607
mp 13575 13601 13608
= 7 11392
imp 13610 89
all 13611
imp 13612 89
= 740 168
imp 13614 89
all 13615
imp 13616 89
imp 186 4632
imp 13617 13618
spec 4645 193 4646
spec 13619 11424 13620
mp 173 13621 1807
= 193 11424
imp 11423 186
spec 110 193 1807
spec 13624 11424 13625
subst 11427 11424 313 11426 11441
subst 11423 313 11424 13627 11443
mp 13623 13626 13628
mp 13613 13622 13629
mp 13571 13609 13630
mp 13558 13567 13631
intro 13632
gen 13633
gen 13634
mp 350 13553 13635
intro 13636
= 9310 430
imp 13638 89
all 13639
imp 13640 89
* 112 64
= 13642 69
spec 13639 64 1807
* 127 2105
= 13645 1
* 335 5
* 9660 17
= 13648 10795
refl 13647
law 13650
subst 13649 335 17 1807 13651
= 1 13648
spec 10167 1 10168
spec 9695 5 13654
subst 13653 13647 13642 13655 13651
subst 13646 13647 69 13652 13656
mp 13643 13644 13657
intro 13658
mp 13641 1807 13659
intro 13660
gen 13661
mp 338 1807 13662
intro 13663
dne 13664
intro 13665
gen 13666
gen 13667
gen 13668
mp 347 13637 13669
intro 13670
+ 10957 1
= 13672 69
imp 13673 89
all 13674
imp 13675 89
= 313 10957
imp 13677 89
all 13678
imp 13679 89
= 13672 5
imp 13681 89
all 13682
imp 13683 89
imp 13684 326
imp 13680 13685
spec 13308 10957 13309
spec 13686 59 13687
= 51 10957
= 51 1
imp 13690 326
spec 110 51 1807
spec 13691 10957 13692
= 1 10957
refl 10957
law 13695
subst 13694 10957 51 10972 13696
mp 13689 13693 13697
mp 13680 13688 13698
= 13672 148
imp 13700 89
all 13701
imp 13702 89
imp 326 13703
imp 571 13704
= 8340 9660
imp 13706 89
all 13707
imp 13708 89
imp 108 13709
imp 441 13710
all 13711
spec 8355 5 8356
spec 13712 51 13713
spec 13705 1 13714
mp 322 13715 1807
mp 326 13716 1807
mp 13676 13699 13717
intro 13718
intro 13719
gen 13720
gen 13721
mp 334 13671 13722
intro 13723
imp 97 317
spec 175 0 1807
spec 13725 1 13726
mp 97 13727 10441
gen 13728
mp 318 13724 13729
intro 13730
= 51 251
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 249 13736
imp 13737 89
= 51 270
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 268 13743
imp 13744 89
= 51 289
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 287 13750
imp 13751 89
imp 13745 13752
imp 262 13753
all 13754
all 13755
imp 13738 89
imp 13756 13757
imp 13758 89
imp 13759 89
imp 13738 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
spec 310 51 1807
s 10957
= 243 13767
imp 13768 89
all 13769
imp 13770 89
* 1 13767
+ 13772 51
= 51 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 13771 13778
imp 13779 89
* 168 51
s 13781
= 7 13782
imp 13783 89
all 13784
imp 13785 89
* 1 13782
+ 13787 5
= 51 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 13786 13793
imp 13794 89
* 281 51
s 13796
= 280 13797
imp 13798 89
all 13799
imp 13800 89
* 1 13797
+ 13802 278
= 51 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13801 13808
imp 13809 89
imp 13795 13810
imp 262 13811
all 13812
all 13813
imp 13780 89
imp 13814 13815
imp 13816 89
imp 13817 89
imp 13780 13818
imp 13819 89
spec 13763 51 1807
+ 242 0
= 13822 13767
spec 13769 0 1807
= 13822 1
+ 51 51
= 1 13767
= 13767 1
= 1 13826
= 13826 1
+ 51 0
s 13831
= 13832 193
add0 51
law 13834
refl 13832
law 13836
subst 13833 13831 51 13835 13837
addS 51 0
law 13839
subst 13830 13832 242 13838 13840
refl 13826
law 13842
subst 13829 13826 242 13841 13843
= 13767 193
refl 13767
law 13846
subst 13845 10957 51 10972 13847
subst 13828 242 13826 13844 13848
subst 13827 13767 13826 13849 13847
+ 13826 0
add0 13826
law 13852
= 13822 11429
refl 13822
law 13855
subst 13854 242 13826 13844 13856
subst 13825 13851 13826 13853 13857
subst 13825 13826 13767 13850 13858
mp 13823 13824 13859
intro 13860
mp 13771 1807 13861
* 0 13767
+ 13863 51
= 51 13864
spec 13775 0 1807
= 1 13864
= 13864 1
+ 0 51
spec 3 51 1807
= 13864 11424
= 13863 1
* 0 13826
spec 49 13826 1807
= 13863 48
refl 13863
law 13876
subst 13875 13767 13826 13849 13877
subst 13872 13873 0 13874 13878
refl 13864
law 13880
subst 13871 13863 0 13879 13881
subst 13868 13869 51 13870 13882
subst 13867 13864 51 13883 13881
mp 13865 13866 13884
intro 13885
mp 13777 13862 13886
intro 13887
mp 13780 1807 13888
mp 13814 1807 6800
mp 13780 13890 13888
intro 13891
mp 13817 13889 13892
intro 13893
mp 13820 13821 13894
intro 13895
mp 13765 13766 13896
intro 13897
mp 312 13731 13898
intro 13899
mp 186 1807 8116
intro 13901
dne 13902
intro 13903
gen 13904
gen 13905
mp 241 13900 13906
intro 13907
imp 3390 89
spec 209 5 10672
imp 369 361
spec 206 5 1807
spec 13911 1 13912
mp 200 13913 1807
mp 204 13910 13914
spec 13507 1 13508
subst 3390 1 5 1807 3512
mp 104 13916 13917
mp 108 1807 13918
intro 13919
mp 13909 13915 13920
intro 13921
gen 13922
gen 13923
mp 237 13908 13924
intro 13925
imp 117 89
= 221 220
* 112 193
= 220 13929
= 17 112
imp 13930 13931
imp 1311 13932
= 13929 221
= 112 5
imp 13934 13935
imp 8276 13936
all 13937
spec 226 5 1807
spec 13938 17 13939
spec 13933 1 13940
imp 13335 445
spec 206 17 1807
spec 13942 5 13943
mp 13927 13944 1807
mp 457 13941 13945
* 112 6
= 1 13947
refl 220
law 13949
subst 13948 220 221 1807 13950
mp 13928 13946 13951
subst 4368 5 17 13952 4370
mp 37 1807 13953
intro 13954
= 13929 220
imp 13956 1969
imp 132 13957
* 127 193
= 13959 221
= 127 5
imp 13960 13961
imp 6527 13962
all 13963
spec 226 17 1807
spec 13964 5 13965
spec 13958 1 13966
mp 117 13967 1807
mp 222 13968 1807
mp 37 1807 13969
intro 13970
mp 13927 13955 13971
intro 13972
dne 13973
intro 13974
gen 13975
gen 13976
gen 13977
mp 230 13926 13978
intro 13979
= 12623 0
= 127 128
= 1 8988
refl 9815
law 13984
subst 13983 9815 112 9819 13985
subst 13982 0 1 12941 13986
subst 2096 113 17 1807 13987
intro 13988
= 13199 0
= 9478 0
imp 13991 191
spec 218 64 1807
spec 13992 1 13993
+ 2105 5
= 13995 1
= 1 13344
mulS 1 5
law 13998
refl 12623
law 14000
subst 13997 12623 13199 13999 14001
subst 13996 12623 0 1807 14002
mp 13990 13994 14003
mp 191 13989 14004
intro 14005
+ 13947 12623
+ 13947 0
= 14007 14008
+ 1 13344
= 14010 11429
= 13344 0
imp 14011 14012
+ 1 13349
= 14014 13
= 13349 5
imp 14015 14016
all 14017
spec 46 12623 1807
spec 14018 0 14019
spec 14013 13947 14020
* 127 168
+ 14022 13344
= 14023 1
* 113 6
* 6342 168
= 14026 1
* 17 6
* 112 168
= 14029 1
+ 14022 0
= 1 14031
add0 13947
law 14033
refl 14008
law 14035
subst 14032 14008 13947 14034 14036
= 1 14022
refl 13947
law 14039
subst 14038 13947 14028 1807 14040
subst 14030 13947 14008 14037 14041
* 1 168
= 14026 14043
refl 14025
law 14045
subst 14044 113 17 1807 14046
subst 14027 14028 14008 14042 14047
+ 9437 112
+ 64 14049
+ 1 14050
= 1 14026
* 6537 8970
+ 5 127
* 14054 11376
= 14055 1
+ 1 64
+ 14057 14049
+ 11656 1
+ 5 9478
= 14059 14060
spec 22 64 8751
spec 14061 14049 14062
* 1 8970
* 112 8970
+ 14064 14065
* 5 11376
* 127 11376
+ 14067 14068
= 14069 1
+ 14057 14065
+ 11656 14068
= 14072 14059
= 14068 1
+ 112 9437
spec 9207 9437 9208
+ 9649 148
* 127 51
+ 14078 146
= 14079 1
+ 112 148
+ 127 146
= 14082 128
refl 14081
law 14084
subst 14083 148 9437 10192 14085
= 14079 11966
spec 53 112 1807
refl 14077
law 14089
subst 14087 9649 112 14088 14090
subst 14080 14081 14075 14086 14091
* 127 313
+ 14078 9310
= 14093 14094
spec 11734 51 11735
spec 14095 5 14096
subst 14074 14077 14075 14092 14097
subst 14074 14075 14049 14076 14098
refl 14071
law 14100
subst 14073 14065 14049 14099 14101
+ 1 14068
= 14069 14103
= 14067 1
+ 52 64
+ 8802 2105
+ 1 2105
= 14107 14108
refl 14106
law 14110
subst 14109 52 1 8864 14111
spec 8871 5 8872
subst 14105 14106 14057 14112 14113
refl 14066
law 14115
subst 14104 14064 14057 14114 14116
subst 14070 14071 14058 14102 14117
* 14054 1
+ 59 9310
= 14119 14120
spec 79 112 8882
spec 14121 8970 14122
subst 14056 14066 14058 14118 14123
subst 14056 14058 14051 14063 14124
* 6537 6
* 14054 168
= 14127 14119
refl 14126
law 14129
subst 14128 6 8970 11413 14130
spec 9207 1 9208
subst 14044 113 6537 14132 14046
subst 14027 14126 14053 14131 14133
subst 14027 14053 14051 14125 14134
subst 14052 14025 14051 14135 14046
+ 14049 14057
+ 9460 127
+ 14138 11656
= 14139 1
+ 64 112
+ 1 14141
+ 9437 14142
+ 2105 127
+ 5 14144
+ 9460 14145
= 14146 1
+ 9437 14141
+ 1 14148
+ 9460 14144
+ 5 14150
= 14151 8
+ 9460 9478
+ 2105 10827
= 14153 14154
spec 11858 64 11859
spec 14155 112 14156
refl 14149
law 14158
subst 14152 14148 14050 14157 14159
spec 11858 1 11859
spec 10829 14141 14161
subst 14147 14149 14051 14160 14162
+ 112 14057
+ 9437 14164
+ 127 11656
+ 9460 14166
= 14167 10827
= 14166 1
+ 112 64
+ 1 14170
+ 127 2105
+ 5 14172
= 14173 8
spec 9207 64 9208
refl 14171
law 14176
subst 14174 14170 14141 14175 14177
spec 9229 64 9230
subst 14169 14171 14142 14178 14179
refl 14165
law 14181
subst 14168 14164 14142 14180 14182
+ 14138 1
+ 9460 128
= 14184 14185
+ 9575 5
+ 14187 1
= 14188 11854
all 14189
spec 23 9437 1807
spec 14190 112 14191
spec 14186 14057 14192
subst 14140 14165 14143 14183 14193
subst 14140 14143 14051 14163 14194
+ 14049 12623
+ 14138 13344
= 14197 14184
= 13344 1
= 13344 59
subst 14200 6 8970 11413 14001
subst 14199 14064 14057 14114 14201
refl 14196
law 14203
subst 14198 12623 14057 14202 14204
= 14023 14010
= 14022 1
= 14022 9310
subst 14208 6 8970 11413 14040
subst 14207 14065 14049 14099 14209
refl 14007
law 14211
subst 14206 13947 14049 14210 14212
subst 14024 14196 14137 14205 14213
subst 14024 14137 14051 14195 14214
subst 14024 14051 14025 14136 14215
subst 14024 14025 14008 14048 14216
mp 14009 14021 14217
mp 13981 14006 14218
mp 1969 1807 14219
intro 14220
gen 14221
mp 116 1807 14222
intro 14223
dne 14224
intro 14225
intro 14226
gen 14227
gen 14228
gen 14229
mp 227 13980 14230
intro 14231
+ 5 193
= 14233 0
= 193 0
imp 14234 14235
imp 217 14236
all 14237
= 11429 0
= 0 0
imp 14239 14240
ind 217
refl 0
law 14243
intro 14244
mp 14241 14242 14245
= 9 0
nz 8
law 14248
s 18
= 14250 1
+ 17 6
= 1 14252
addS 5 1
law 14254
refl 14233
law 14256
subst 14253 14233 9 14255 14257
subst 14251 14233 0 1807 14258
mp 14247 14249 14259
intro 14260
dne 14261
intro 14262
intro 14263
gen 14264
mp 14238 14246 14265
gen 14266
mp 219 14232 14267
intro 14268
spec 4645 1 4646
spec 10435 5 14270
spec 5662 1 5663
mp 108 14272 1807
mp 187 14273 1807
mp 186 14271 14274
mp 204 14275 1807
mp 6781 6782 14276
intro 14277
dne 14278
intro 14279
intro 14280
gen 14281
gen 14282
mp 215 14269 14283
intro 14284
mp 192 12938 1807
spec 1303 1 1807
+ 636 5
= 14288 1
= 1 133
refl 135
law 14291
subst 14290 135 17 1807 14292
subst 4254 17 135 14293 4262
= 14288 128
+ 51 6537
+ 112 193
+ 127 6
= 1 14298
= 14298 1
+ 112 313
+ 127 8970
= 14302 1
+ 51 113
+ 51 6342
= 14305 313
refl 14304
law 14307
subst 14306 113 6537 14132 14308
+ 127 313
+ 51 128
= 14310 14311
spec 9219 51 9220
spec 14312 1 14313
subst 14303 14304 14296 14309 14314
= 14298 128
refl 14297
law 14317
subst 14316 193 313 11443 14318
subst 14300 14301 14296 14315 14319
subst 14299 14297 14296 14320 14318
+ 9604 1
+ 8951 5
= 14323 1
+ 8951 1
= 14325 14311
spec 10842 112 10843
spec 14326 1 14327
subst 14324 14304 14296 14309 14328
= 14288 13
refl 740
law 14331
subst 14330 380 9604 9829 14332
subst 14289 14322 14296 14329 14333
subst 14289 14296 14297 14321 14334
subst 14295 193 5 12177 14335
subst 14289 135 17 14294 14336
mp 1264 14287 14337
intro 14338
mp 1305 1807 14339
intro 14340
gen 14341
mp 196 14286 14342
intro 14343
dne 14344
mp 1267 1807 14345
intro 14346
= 112 113
= 1 9815
refl 11399
law 14350
subst 14349 11399 17 11804 14351
subst 14348 0 1 12941 14352
subst 4929 25 5 1807 14353
mp 37 1807 14354
intro 14355
dne 14356
mp 1267 1807 14357
intro 14358
mp 192 14347 14359
intro 14360
dne 14361
mp 1267 1807 14362
intro 14363
gen 14364
mp 107 1807 14365
intro 14366
dne 14367
intro 14368
intro 14369
gen 14370
gen 14371
mp 211 14285 14372
intro 14373
= 8 168
imp 14375 89
all 14376
imp 14377 89
imp 238 14378
all 14379
imp 206 14380
all 14381
imp 97 89
imp 14383 13274
all 14384
ind 206
mp 97 1807 10441
intro 14387
dne 14388
intro 14389
gen 14390
mp 14385 14386 14391
= 25 380
imp 14393 89
all 14394
imp 14395 89
spec 175 1 1807
spec 174 17 14397
spec 13942 1 1807
= 637 6
imp 14400 89
all 14401
imp 14402 89
imp 710 14403
spec 175 17 1807
spec 14404 1 14405
mp 121 14406 1807
subst 4642 193 5 12177 14407
mp 1267 1807 14408
intro 14409
mp 369 14399 14410
mp 361 14398 14411
subst 13331 193 5 12177 14412
mp 14396 1807 14413
intro 14414
gen 14415
mp 196 14286 14416
intro 14417
dne 14418
mp 14378 1807 14419
intro 14420
spec 97 6 1807
subst 13258 0 1 12941 14422
mp 14378 1807 14423
intro 14424
mp 192 14421 14425
intro 14426
dne 14427
intro 14428
gen 14429
intro 14430
gen 14431
mp 14382 14392 14432
mp 207 14374 14433
intro 14434
imp 14235 89
= 6 193
imp 14437 89
all 14438
imp 14439 89
imp 14436 14440
imp 198 14441
all 14442
imp 14240 89
= 0 193
imp 14445 89
all 14446
imp 14447 89
imp 14444 14448
ind 198
mp 14240 1807 14244
intro 14451
dne 14452
intro 14453
mp 14449 14450 14454
= 193 193
spec 14438 1 1807
refl 193
law 14458
mp 14456 14457 14459
intro 14460
intro 14461
intro 14462
gen 14463
mp 14443 14455 14464
mp 199 14435 14465
intro 14466
mp 186 14271 1807
spec 110 1 1807
spec 109 5 14469
subst 4368 5 1 1807 4370
mp 3390 14470 14471
mp 204 14468 14472
mp 6781 6782 14473
intro 14474
intro 14475
gen 14476
gen 14477
mp 190 14467 14478
intro 14479
nz 1
law 14481
= 14233 11397
+ 1 6
= 14484 11429
= 6 0
imp 14485 14486
+ 1 168
= 14488 13
= 168 5
imp 14489 14490
all 14491
spec 46 193 1807
spec 14492 0 14493
spec 14487 5 14494
= 14252 1
= 1 11399
refl 11397
law 14498
subst 14497 11397 5 11403 14499
subst 11375 5 11397 14500 1807
+ 17 8970
= 14502 1
+ 17 313
= 14504 11385
spec 9060 51 9061
spec 14505 1 14506
subst 14503 10293 11372 11383 14507
= 14252 25
subst 14509 193 313 11443 14257
subst 14496 10292 11372 14508 14510
subst 14496 11372 7 11418 14511
subst 14496 7 11397 14501 14512
mp 14483 14495 14513
mp 14235 14482 14514
mp 89 1807 14515
intro 14516
gen 14517
mp 179 1807 14518
intro 14519
dne 14520
intro 14521
gen 14522
mp 182 14480 14523
intro 14524
spec 13615 1 1807
+ 380 5
= 14527 193
= 1 135
refl 25
law 14530
subst 14529 25 5 1807 14531
subst 4368 5 25 14532 4370
= 14527 1
+ 51 42
s 25
s 135
= 1 14537
= 14537 1
+ 42 51
+ 5 112
+ 14541 51
= 14542 1
+ 1 11376
spec 10294 17 10296
+ 1 11394
+ 5 9811
= 14547 8
refl 14546
law 14549
subst 14548 11394 11376 11799 14550
+ 14541 1
= 14552 9058
spec 22 17 8751
spec 14553 51 14554
subst 14543 14546 14544 14551 14555
subst 14543 14544 14535 14545 14556
s 42
= 1 14542
+ 42 0
s 14560
+ 14541 0
s 14562
= 14563 193
add0 42
law 14565
refl 14561
law 14567
subst 14564 14560 42 14566 14568
addS 42 0
law 14570
subst 14543 14561 14558 14569 14571
refl 14540
law 14573
subst 14559 14540 14558 14572 14574
= 14537 193
spec 6538 1 6539
refl 14536
law 14578
subst 14576 25 42 14577 14579
subst 14539 14558 14540 14575 14580
subst 14539 14540 14535 14557 14581
subst 14538 14536 14535 14582 14579
+ 9604 5
= 14584 1
+ 51 135
= 14586 313
refl 11385
law 14588
subst 14587 25 42 14577 14589
= 14322 14304
spec 10842 17 10843
spec 14591 1 14592
subst 14585 11385 14535 14590 14593
= 14527 13
refl 169
law 14596
subst 14595 168 11376 11814 14597
subst 14534 11384 14535 14594 14598
subst 14534 14535 14536 14583 14599
subst 14528 25 5 14533 14600
mp 170 14526 14601
intro 14602
mp 13617 1807 14603
intro 14604
gen 14605
mp 107 1807 14606
intro 14607
dne 14608
intro 14609
gen 14610
gen 14611
mp 176 14525 14612
intro 14613
spec 130 1 1807
+ 113 5
= 14616 18
= 9527 113
= 6342 112
imp 14618 14619
= 6216 8
= 6215 5
imp 14621 14622
all 14623
spec 40 113 1807
spec 14624 17 14625
spec 14620 5 14626
+ 6342 17
= 14628 1
+ 1 14541
+ 133 5
= 1 14631
= 14631 1
+ 17 127
+ 14634 5
= 14635 1
+ 5 6537
spec 32 112 9076
+ 17 6342
= 14639 25
refl 9058
law 14641
subst 14640 113 6537 14132 14642
+ 14634 1
+ 17 128
= 14644 14645
spec 8709 112 8710
spec 14646 1 14647
subst 14636 9058 14637 14643 14648
subst 14636 14637 14630 14638 14649
= 14631 13
spec 9207 5 9208
refl 159
law 14653
subst 14651 135 14541 14652 14654
subst 14633 14552 14630 14650 14655
subst 14632 159 14630 14656 14654
+ 6537 5
+ 14054 17
= 14659 1
+ 1 135
+ 5 133
= 14662 8
refl 14661
law 14664
subst 14663 135 14541 14652 14665
+ 14054 1
= 14667 9228
spec 22 112 8751
spec 14668 5 14669
subst 14660 14661 14630 14666 14670
= 14628 42
refl 14616
law 14673
subst 14672 113 6537 14132 14674
subst 14629 14658 14630 14671 14675
subst 14629 14630 159 14657 14676
subst 14629 159 18 1807 14677
mp 14617 14627 14678
mp 114 14615 14679
intro 14680
mp 132 1807 14681
intro 14682
gen 14683
mp 162 1807 14684
intro 14685
dne 14686
intro 14687
gen 14688
gen 14689
gen 14690
mp 167 14614 14691
intro 14692
* 446 112
+ 14694 1
= 14695 146
imp 14696 89
all 14697
imp 14698 89
* 590 127
+ 14700 1
= 14701 14694
imp 14702 89
all 14703
imp 14704 89
+ 9437 9310
+ 14694 14706
= 14707 146
spec 14703 14706 1807
+ 9460 64
+ 14700 14710
= 14711 2139
= 1 8600
refl 553
law 14714
subst 14713 553 127 1807 14715
subst 3745 127 553 14716 3909
* 8600 5
+ 9460 14718
+ 14700 14719
* 8600 1
= 14720 14721
= 1 6342
refl 113
law 14724
subst 14723 113 17 1807 14725
subst 4254 17 113 14726 4262
= 14720 1
+ 9437 9575
+ 3677 14729
+ 64 14730
* 553 113
* 8600 6342
= 1 14733
= 14733 1
+ 5 446
* 14736 6537
+ 17 590
* 14738 14054
= 14739 1
+ 64 9437
+ 3677 9575
+ 14741 14742
+ 2105 9460
* 127 590
+ 3315 14745
+ 14744 14746
= 14747 1
+ 9437 14742
+ 64 14749
+ 9460 14746
+ 2105 14751
= 14752 9478
+ 9460 8679
+ 3315 10827
= 14754 14755
spec 11858 3677 11859
spec 14756 9575 14757
refl 14750
law 14759
subst 14753 14749 14730 14758 14760
+ 14744 1
= 14762 14154
spec 9595 9437 9596
spec 14763 14742 14764
subst 14748 14750 14731 14761 14765
* 5 6537
* 446 6537
+ 14767 14768
* 17 14054
* 590 14054
+ 14770 14771
= 14772 1
+ 14741 14768
+ 14744 14771
= 14775 14762
= 14771 1
+ 8967 14694
+ 3323 14700
= 14779 1
+ 3677 14694
+ 3315 14700
= 14782 8679
spec 2116 112 2117
refl 14781
law 14785
subst 14783 14694 9575 14784 14786
+ 1 14700
= 14779 14788
refl 14778
law 14790
subst 14789 8967 3677 9292 14791
subst 14780 14781 14742 14787 14792
* 590 8
+ 3323 2088
= 14794 14795
* 597 8
+ 2149 2087
= 14797 14798
all 14799
spec 74 446 1807
spec 14800 1 14801
spec 14796 112 14802
subst 14777 14778 14742 14793 14803
refl 14774
law 14805
subst 14776 14768 14742 14804 14806
+ 1 14771
= 14772 14808
= 14770 1
+ 59 9437
+ 69 9460
= 14812 11678
refl 14811
law 14814
subst 14813 59 64 10887 14815
spec 8819 1 8820
spec 72 112 14817
subst 14810 14811 14741 14816 14818
refl 14769
law 14820
subst 14809 14767 14741 14819 14821
subst 14773 14774 14743 14807 14822
* 14738 1
+ 70 2088
= 14824 14825
* 135 1
+ 335 59
= 14827 14828
all 14829
spec 80 5 1807
spec 14830 446 14831
spec 14826 6537 14832
subst 14740 14769 14743 14823 14833
subst 14740 14743 14731 14766 14834
* 14736 113
* 14738 6342
= 14837 14824
refl 14836
law 14839
subst 14838 113 6537 14132 14840
* 1 6342
= 14733 14842
spec 8913 5 8914
refl 14732
law 14845
subst 14843 553 14736 14844 14846
subst 14735 14836 14737 14841 14847
subst 14735 14737 14731 14835 14848
subst 14734 14732 14731 14849 14846
+ 3677 9437
+ 64 14851
+ 9575 14852
+ 3315 9460
+ 2105 14854
+ 14745 14855
= 14856 1
+ 9575 14851
+ 64 14858
+ 14745 14854
+ 2105 14860
= 14861 9478
= 14860 1
+ 9575 9437
+ 3677 14864
+ 14745 9460
+ 3315 14866
= 14867 8679
+ 14745 1
+ 1 14745
= 14869 14870
spec 15 9575 1807
spec 14871 9437 14872
refl 14865
law 14874
subst 14868 14864 14729 14873 14875
+ 14745 8679
+ 3315 14869
= 14877 14878
* 446 597
+ 14880 8
+ 14880 1
+ 5 14882
= 14881 14883
all 14884
spec 34 9575 1807
spec 14885 3677 14886
spec 14879 9437 14887
subst 14863 14865 14730 14876 14888
refl 14859
law 14890
subst 14862 14858 14730 14889 14891
+ 14745 9478
+ 2105 14869
= 14893 14894
spec 14885 64 14886
spec 14895 14851 14896
subst 14857 14859 14731 14892 14897
* 553 1
+ 9437 14899
+ 9575 14900
+ 14745 14719
= 14902 14869
= 14719 1
+ 64 3677
+ 9437 14905
+ 2105 3315
+ 9460 14907
= 14908 1
+ 9437 3677
+ 64 14910
+ 9460 3315
+ 2105 14912
= 14913 9478
spec 11679 3677 11680
refl 14911
law 14916
subst 14914 14910 14851 14915 14917
spec 14155 3677 14156
subst 14909 14911 14852 14918 14919
= 14719 10827
= 14718 1
* 14736 1
* 14738 5
= 14924 1
+ 59 8967
+ 69 3323
= 14927 1
+ 64 8967
+ 2105 3323
= 14930 9478
refl 14929
law 14932
subst 14931 8967 3677 9292 14933
= 14927 9296
refl 14926
law 14936
subst 14935 59 64 10887 14937
subst 14928 14929 14905 14934 14938
spec 14826 1 14832
subst 14925 14926 14905 14939 14940
= 14718 64
refl 14899
law 14943
subst 14942 553 14736 14844 14944
subst 14922 14923 14905 14941 14945
refl 14900
law 14947
subst 14921 14899 14905 14946 14948
subst 14904 14906 14852 14920 14949
refl 14901
law 14951
subst 14903 14900 14852 14950 14952
+ 1 14719
= 14720 14954
+ 14694 14900
refl 14956
law 14957
subst 14955 14694 9575 14784 14958
subst 14728 14901 14853 14953 14959
subst 14728 14853 14731 14898 14960
subst 14728 14731 14732 14850 14961
subst 14722 113 17 14727 14962
subst 14712 553 127 14717 14963
mp 14708 14709 14964
intro 14965
mp 14705 1807 14966
intro 14967
gen 14968
mp 116 1807 14969
intro 14970
dne 14971
mp 14699 1807 14972
intro 14973
gen 14974
mp 131 1807 14975
intro 14976
dne 14977
intro 14978
intro 14979
gen 14980
gen 14981
gen 14982
gen 14983
mp 158 14693 14984
intro 14985
+ 1177 1
= 14987 133
imp 14988 89
all 14989
imp 14990 89
+ 590 127
+ 14992 1
= 14993 1177
imp 14994 89
all 14995
imp 14996 89
+ 1177 8
= 14998 133
spec 14995 8 1807
+ 14992 18
= 15001 6537
+ 8600 1
= 15001 15003
= 15001 1
+ 112 446
+ 5 15006
+ 1 15007
+ 553 113
+ 8600 6342
= 1 15010
= 15010 1
+ 14736 6537
+ 14738 14054
= 15014 1
+ 1 15006
+ 5 15016
spec 32 15006 9076
+ 446 6537
+ 5 15019
+ 590 14054
+ 17 15021
= 15022 25
= 15021 1
+ 1 1177
+ 5 14992
= 15026 8
spec 8913 112 8914
refl 15025
law 15029
subst 15027 1177 15006 15028 15030
+ 590 8
+ 5 1030
= 15032 15033
+ 597 8
+ 5 4616
= 15035 15036
all 15037
spec 34 446 1807
spec 15038 1 15039
spec 15034 112 15040
subst 15024 15025 15016 15031 15041
refl 15020
law 15043
subst 15023 15019 15016 15042 15044
+ 14738 1
+ 17 1030
= 15046 15047
spec 8709 446 8710
spec 15048 6537 15049
subst 15015 15020 15017 15045 15050
subst 15015 15017 15008 15018 15051
+ 14736 113
+ 14738 6342
= 15054 15046
refl 15053
law 15056
subst 15055 113 6537 14132 15057
+ 1 6342
= 15010 15059
refl 15009
law 15061
subst 15060 553 14736 14844 15062
subst 15012 15053 15013 15058 15063
subst 15012 15013 15008 15052 15064
subst 15011 15009 15008 15065 15062
+ 15006 13
+ 127 590
+ 15068 8760
= 15069 1
+ 1 14736
+ 112 15071
+ 5 14738
+ 127 15073
= 15074 1
+ 112 14736
+ 1 15076
+ 127 14738
+ 5 15078
= 15079 8
+ 127 25
= 15081 14645
spec 9219 5 9220
spec 15082 446 15083
refl 15077
law 15085
subst 15080 15076 15007 15084 15086
spec 9229 14736 9230
subst 15075 15077 15008 15087 15088
+ 446 13
+ 112 15090
+ 590 8760
+ 127 15092
= 15093 128
= 15092 1
+ 1 553
+ 5 8600
= 15097 8
refl 15096
law 15099
subst 15098 553 14736 14844 15100
spec 15034 5 15040
subst 15095 15096 15071 15101 15102
refl 15091
law 15104
subst 15094 15090 15071 15103 15105
+ 15068 1
+ 127 1030
= 15107 15108
+ 553 1
= 15110 9216
all 15111
spec 23 112 1807
spec 15112 446 15113
spec 15109 13 15114
subst 15070 15091 15072 15106 15115
subst 15070 15072 15008 15089 15116
+ 15006 8
+ 15068 18
= 15119 15107
refl 15118
law 15121
subst 15120 8 13 9018 15122
+ 1 18
= 15001 15124
refl 14998
law 15126
subst 15125 1177 15006 15028 15127
subst 15005 15118 15067 15123 15128
subst 15005 15067 15008 15117 15129
subst 15005 15008 15009 15066 15130
subst 15004 113 17 14727 15131
subst 15002 553 127 14717 15132
mp 14999 15000 15133
intro 15134
mp 14997 1807 15135
intro 15136
gen 15137
mp 116 1807 15138
intro 15139
dne 15140
mp 14991 1807 15141
intro 15142
gen 15143
mp 131 1807 15144
intro 15145
dne 15146
intro 15147
intro 15148
gen 15149
gen 15150
gen 15151
gen 15152
mp 145 14986 15153
intro 15154
= 9227 17
spec 13530 8 1807
+ 446 18
= 15158 1
= 15158 13
= 1 6215
subst 15161 6342 112 1807 6349
refl 112
law 15163
subst 10628 112 6342 15162 15164
+ 1 14054
+ 6215 5
= 1 15167
= 15167 1
+ 6534 5
= 15170 1
+ 5 3884
spec 32 127 9076
+ 17 553
= 15174 25
spec 8983 1 8984
refl 9228
law 15177
subst 15175 128 3884 15176 15178
+ 6534 1
+ 17 1676
= 15180 15181
spec 8709 127 8710
spec 15182 1 15183
subst 15171 9228 15172 15179 15184
subst 15171 15172 15166 15173 15185
= 15167 13
spec 8983 5 8984
refl 9527
law 15189
subst 15187 6342 14054 15188 15190
subst 15169 14667 15166 15186 15191
subst 15168 9527 15166 15192 15190
+ 127 13
+ 446 8760
= 15195 1
+ 5 6215
= 15197 8
refl 15059
law 15199
subst 15198 6342 14054 15188 15200
all 15034
spec 34 127 1807
spec 15202 1 15203
spec 9218 5 15204
subst 15196 15059 15166 15201 15205
= 15158 1676
refl 9227
law 15208
subst 15207 8 13 9018 15209
subst 15159 15194 15166 15206 15210
subst 15159 15166 9527 15193 15211
subst 15160 6342 112 15165 15212
subst 15159 113 17 14727 15213
mp 15156 15157 15214
intro 15215
mp 13532 1807 15216
intro 15217
gen 15218
mp 116 1807 15219
intro 15220
dne 15221
mp 8276 1807 15222
intro 15223
gen 15224
mp 116 1807 15225
intro 15226
dne 15227
intro 15228
intro 15229
gen 15230
gen 15231
gen 15232
mp 126 15155 15233
intro 15234
= 11397 1
spec 106 0 1807
= 11399 1
subst 15238 5 1 1807 11403
mp 15236 15237 15239
intro 15240
intro 15241
gen 15242
gen 15243
mp 111 15235 15244
intro 15245
= 11424 193
spec 100 51 1807
= 1 6
subst 15249 193 313 11443 14459
subst 11428 313 193 15250 11426
mp 15247 15248 15251
intro 15252
gen 15253
mp 103 15246 15254
intro 15255
spec 95 1 1807
spec 3 1 1807
mp 3 15257 15258
intro 15259
gen 15260
mp 98 15256 15261
intro 15262
= 11429 1
spec 90 0 1807
mp 15264 15265 11433
intro 15266
gen 15267
mp 93 15263 15268
intro 15269
* 69 193
* 17 221
= 15271 15272
imp 84 15273
all 15274
* 59 0
* 1 0
* 5 15277
= 15276 15278
ind 84
* 69 0
= 15281 1
* 5 0
* 17 0
= 15284 70
= 1 15283
mul0 1
law 15287
refl 15277
law 15289
subst 15286 15277 0 15288 15290
refl 15283
law 15292
subst 15285 0 15277 15291 15293
= 1 15284
mul0 5
law 15296
subst 15295 15283 0 15297 15293
subst 1982 15283 15278 15294 15298
mul0 59
law 15300
subst 15282 0 15278 15299 15301
mp 15279 15280 15302
* 430 6
= 15304 1
+ 82 69
* 430 5
+ 15307 430
= 15308 1
+ 83 69
+ 12100 430
= 15311 1
+ 59 5
* 17 15313
+ 69 17
* 112 15315
= 15316 335
= 1 14028
mulS 5 1
law 15319
refl 221
law 15321
subst 15318 221 15313 15320 15322
refl 15314
law 15324
subst 15317 15313 221 15323 15325
= 1 15316
+ 69 1
* 112 15328
+ 12100 335
= 15329 15330
spec 9663 59 9664
spec 15331 5 15332
subst 15327 15314 15310 15333 15325
subst 15312 15314 15272 15326 15334
= 15308 11181
refl 15306
law 15337
subst 15336 82 83 1807 15338
subst 15309 15310 15272 15335 15339
mulS 69 1
law 15341
subst 15305 15306 15272 15340 15342
intro 15343
gen 15344
mp 15275 15303 15345
gen 15346
gen 15347
mp 87 15270 15348
intro 15349
+ 112 17
* 15351 5
= 15352 1
* 1 18
* 5 15351
= 15355 1
+ 10795 64
+ 9437 2105
= 15358 1
+ 70 64
+ 148 2105
+ 148 1
= 15361 15362
spec 66 1 1807
spec 65 5 15364
refl 15360
law 15366
subst 15363 64 59 15365 15367
= 15358 14108
spec 65 17 15364
refl 15357
law 15371
subst 15369 10795 70 15370 15372
subst 15359 15360 77 15368 15373
* 5 113
+ 9437 59
= 15375 15376
spec 73 17 8856
spec 15377 5 15378
subst 15356 15357 77 15374 15379
* 15351 1
* 1 15351
= 15381 15382
spec 66 18 1807
spec 15383 1 15384
subst 15353 15354 77 15380 15385
gen 15386
gen 15387
gen 15388
mp 81 15350 15389
intro 15390
* 17 14233
+ 69 220
= 15392 15393
imp 72 15394
all 15395
* 5 11429
+ 59 15283
= 15397 15398
ind 72
* 17 11397
= 15401 1
= 69 1
+ 59 0
+ 69 0
= 15405 15328
refl 15404
law 15407
subst 15406 0 15283 15298 15408
= 1 15405
add0 59
law 15411
subst 15410 15404 59 15412 15408
subst 15403 15404 15398 15409 15413
= 15401 70
refl 15397
law 15416
subst 15415 11429 1 11433 15417
subst 15402 59 15398 15414 15418
mp 15399 15400 15419
* 112 14252
= 15421 1
* 17 9
* 112 14250
= 15424 1
+ 68 17
* 112 18
+ 15427 112
= 15428 1
+ 71 17
+ 430 148
+ 15431 112
= 15432 1
+ 70 17
+ 69 15434
+ 148 112
+ 430 15436
+ 430 1
= 15437 15438
mulS 17 1
law 15440
subst 13948 220 15434 15441 13950
refl 15435
law 15443
subst 15439 15434 220 15442 15444
+ 15431 1
+ 430 15362
= 15446 15447
+ 3557 5
+ 15449 1
+ 3557 8
= 15450 15451
all 15452
spec 23 69 1807
spec 15453 70 15454
spec 15448 17 15455
subst 15433 15435 15393 15445 15456
= 15428 6537
refl 15426
law 15459
subst 15458 68 71 1807 15460
subst 15429 15430 15393 15457 15461
mulS 17 8
law 15463
subst 15425 15426 15393 15462 15464
= 15421 335
refl 15392
law 15467
subst 15466 14233 9 14255 15468
subst 15422 15423 15393 15465 15469
intro 15470
gen 15471
mp 15396 15420 15472
gen 15473
gen 15474
mp 75 15391 15475
intro 15476
= 221 12961
imp 65 15478
all 15479
= 15277 48
ind 65
= 15283 1
* 0 5
= 1 15484
spec 49 1 1807
refl 48
law 15487
subst 15485 48 0 15486 15488
subst 15483 0 48 15489 15288
mp 15481 15482 15490
= 14028 1
= 15315 1
+ 64 5
= 1 5678
spec 62 1 1807
spec 61 5 15496
refl 12961
law 15498
subst 15495 12961 15494 15497 15499
= 15315 42
refl 15313
law 15502
subst 15501 59 64 1807 15503
subst 15493 15494 12961 15500 15504
subst 15492 15313 12961 15505 15320
intro 15506
gen 15507
mp 15480 15491 15508
gen 15509
mp 67 15477 15510
intro 15511
* 6 193
+ 221 193
= 15513 15514
imp 61 15515
all 15516
+ 15277 0
= 13084 15518
ind 61
= 13088 1
+ 15283 0
= 1 15522
add0 15277
law 15524
refl 15518
law 15526
subst 15523 15518 15277 15525 15527
subst 1982 15277 15518 15528 15291
subst 15521 0 15518 15529 13092
mp 15519 15520 15530
* 168 6
= 15532 1
+ 278 168
= 15534 1
+ 60 6
+ 69 5
+ 15537 168
= 15538 1
+ 60 5
s 15540
+ 15537 17
s 15542
= 15543 1
+ 15313 1
s 15545
+ 15315 5
s 15547
= 15548 1
+ 15313 193
+ 15315 6
= 15551 14484
refl 15550
law 15553
subst 15552 15313 221 15323 15554
= 1 15551
addS 15313 1
law 15557
subst 15556 15550 15546 15558 15554
subst 15549 15550 15514 15555 15559
= 15543 193
+ 15537 1
+ 15328 5
= 15562 15563
+ 523 1
+ 15438 5
= 15565 15566
all 15567
spec 29 59 1807
spec 15568 1 15569
spec 15564 5 15570
refl 15541
law 15572
subst 15561 15540 15545 15571 15573
subst 15544 15546 15514 15560 15574
addS 60 5
law 15576
subst 15539 15541 15514 15575 15577
= 15534 14488
subst 15579 58 60 1807 13212
subst 15535 15536 15514 15578 15580
mulS 6 1
law 15582
subst 15533 13210 15514 15581 15583
intro 15584
gen 15585
mp 15517 15531 15586
gen 15587
mp 63 15512 15588
intro 15589
* 51 193
= 15591 193
imp 56 15592
all 15593
* 51 0
= 15595 0
ind 56
mul0 51
law 15598
mp 15596 15597 15599
* 51 6
= 15601 1
+ 55 51
+ 244 51
= 15604 1
+ 55 0
s 15606
+ 244 0
s 15608
= 15609 1
s 55
= 245 193
refl 15611
law 15613
subst 15612 55 1 1807 15614
= 15609 193
add0 55
law 15617
refl 15607
law 15619
subst 15616 15606 55 15618 15620
subst 15610 15611 193 15615 15621
addS 55 0
law 15623
subst 15605 15607 193 15622 15624
mulS 51 1
law 15626
subst 15602 15603 193 15625 15627
intro 15628
gen 15629
mp 15594 15600 15630
mp 57 15590 15631
intro 15632
= 8802 1
+ 15277 1
+ 15283 5
= 15636 1
= 15636 13
refl 15635
law 15639
subst 15638 15277 0 15288 15640
subst 15637 2 1 15258 15641
mulS 1 0
law 15643
subst 15634 15635 1 15642 15644
gen 15645
mp 54 15633 15646
intro 15647
* 0 193
= 15649 0
imp 49 15650
all 15651
* 0 0
= 15653 0
ind 49
mul0 0
law 15656
mp 15654 15655 15657
* 0 6
= 15659 1
+ 48 0
+ 15484 0
= 15662 1
add0 48
law 15664
subst 15663 48 0 1807 15665
mulS 0 1
law 15667
subst 15660 15661 0 15666 15668
intro 15669
gen 15670
mp 15652 15658 15671
mp 50 15648 15672
intro 15673
= 113 25
imp 15675 1969
= 128 8
imp 15677 13961
all 15678
spec 40 17 1807
spec 15679 5 15680
spec 15676 1 15681
= 135 1
= 14541 1
spec 14 5 11425
subst 15684 13 8 15685 1807
subst 15683 42 8 15686 14577
mp 36 15682 15687
intro 15688
gen 15689
gen 15690
gen 15691
mp 47 15674 15692
intro 15693
+ 17 193
= 15695 14233
imp 15696 37
imp 38 15697
all 15698
= 11397 11429
imp 15700 104
ind 38
subst 15238 11429 1 11433 1807
subst 1665 11397 1 15703 14500
intro 15704
mp 15701 15702 15705
= 14536 9
inj 25 8
law 15708
+ 112 6
= 15710 1
subst 15711 14233 9 14255 1807
= 1 15710
addS 17 1
law 15714
refl 15695
law 15716
subst 15713 15695 14536 15715 15717
subst 14539 15695 9 15712 15718
mp 15707 15709 15719
mp 36 1807 15720
intro 15721
intro 15722
gen 15723
mp 15699 15706 15724
gen 15725
gen 15726
mp 41 15694 15727
intro 15728
+ 112 18
= 15730 1
+ 15351 5
= 15732 1
+ 8760 1
+ 17 112
+ 15735 1
= 15736 9505
spec 8709 17 8710
spec 15737 1 15738
= 15732 13
spec 6538 5 6539
refl 19
law 15742
subst 15740 18 8760 15741 15743
subst 15733 15734 31 15739 15744
= 1 15732
+ 15351 1
= 15747 9504
spec 9529 5 9530
spec 15748 1 15749
subst 15746 19 20 15750 15743
subst 15731 19 31 15745 15751
gen 15752
gen 15753
gen 15754
mp 35 15729 15755
intro 15756
+ 17 13
+ 135 17
= 1 15759
spec 9529 1 9530
spec 8708 5 15761
refl 26
law 15763
subst 15760 26 15758 15762 15764
= 15730 113
refl 20
law 15767
subst 15766 8 13 9018 15768
subst 15731 15758 26 15765 15769
subst 15733 20 26 15770 15750
gen 15771
gen 15772
gen 15773
mp 30 15757 15774
intro 15775
+ 18 193
+ 17 14233
= 15777 15778
imp 21 15779
all 15780
+ 8 0
+ 5 11429
= 15782 15783
ind 21
+ 18 0
= 15786 1
= 18 25
= 1 11397
refl 11429
law 15790
subst 15789 11429 1 11433 15791
refl 8
law 15793
subst 15788 1 11429 15792 15794
add0 8
law 15796
subst 15787 8 15783 15795 15797
mp 15784 15785 15798
+ 15351 6
= 15800 1
s 19
s 15732
= 15803 1
s 20
s 15730
= 15806 1
+ 17 9
+ 112 14250
= 15809 113
refl 15808
law 15811
subst 15810 9 14233 14258 15812
= 1 15809
addS 17 8
law 15815
subst 15814 15808 15805 15816 15812
subst 15807 15808 15778 15813 15817
= 15803 193
refl 15802
law 15820
subst 15819 19 20 1807 15821
subst 15804 15805 15778 15818 15822
addS 18 1
law 15824
subst 15801 15802 15778 15823 15825
intro 15826
gen 15827
mp 15781 15799 15828
gen 15829
gen 15830
mp 24 15776 15831
intro 15832
= 14233 11367
imp 14 15834
all 15835
= 11429 2
ind 14
+ 0 5
= 1 15839
refl 2
law 15841
subst 15840 2 1 15258 15842
subst 15236 1 2 15843 11433
mp 15837 15838 15844
s 13
= 1 11370
spec 11 1 1807
spec 10 5 15848
subst 15847 11367 15846 15849 11445
= 14250 193
refl 9
law 15852
subst 15851 8 13 1807 15853
subst 14251 15846 11367 15850 15854
subst 14496 9 11367 15855 14255
intro 15856
gen 15857
mp 15836 15845 15858
gen 15859
mp 16 15833 15860
intro 15861
+ 6 193
s 14233
= 15863 15864
imp 10 15865
all 15866
+ 193 0
= 15868 11430
ind 10
+ 6 0
= 15871 1
subst 14437 1 11429 15792 14459
add0 193
law 15874
subst 15872 193 11430 15873 15875
mp 15869 15870 15876
+ 168 6
= 15878 1
s 7
s 11373
= 15881 1
s 9
s 14250
= 15884 193
refl 15883
law 15886
subst 15885 9 14233 14258 15887
= 15881 193
refl 15880
law 15890
subst 15889 7 9 1807 15891
subst 15882 15883 15864 15888 15892
addS 6 1
law 15894
subst 15879 15880 15864 15893 15895
intro 15896
gen 15897
mp 15867 15877 15898
gen 15899
mp 12 15862 15900
intro 15901
+ 0 193
= 15903 193
imp 3 15904
all 15905
+ 0 0
= 15907 0
ind 3
add0 0
law 15910
mp 15908 15909 15911
+ 0 6
= 15913 1
s 2
s 15839
= 15916 193
refl 15915
law 15918
subst 15917 2 1 1807 15919
addS 0 1
law 15921
subst 15914 15915 193 15920 15922
intro 15923
gen 15924
mp 15906 15912 15925
mp 4 15902 15926"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n1 = n2)))))) :=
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
