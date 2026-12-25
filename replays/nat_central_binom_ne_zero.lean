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
v n2
* 2 3
s 4
v n0
+ 5 6
= 7 3
bot
imp 8 9
all 10
imp 11 9
= 6 0
imp 12 13
+ 3 6
= 15 4
imp 16 9
all 17
imp 18 9
v n5
v n3
+ 20 21
* 2 20
= 22 23
+ 2 6
v n1
* 1 26
s 27
= 25 28
imp 29 9
all 30
imp 31 9
* 6 28
+ 33 1
= 3 34
imp 35 9
all 36
imp 37 9
imp 38 9
imp 32 39
imp 40 9
s 3
+ 42 6
v n10
* 2 44
= 43 45
imp 46 9
all 47
imp 48 9
s 26
+ 50 6
* 42 21
s 52
= 51 53
imp 54 9
all 55
imp 56 9
v n4
* 6 53
+ 59 26
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
* 42 26
s 68
+ 69 6
s 42
* 71 21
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
s 20
+ 91 6
v n8
* 2 93
s 94
* 95 26
s 96
= 92 97
imp 98 9
all 99
imp 100 9
* 6 97
+ 102 20
= 3 103
imp 104 9
all 105
imp 106 9
imp 107 9
imp 101 108
imp 109 9
imp 110 9
imp 90 111
imp 112 9
imp 113 9
imp 41 114
imp 115 9
imp 116 9
all 117
imp 118 9
imp 119 9
all 120
imp 121 9
= 43 44
imp 123 9
all 124
imp 125 9
imp 126 87
all 127
all 128
s 58
+ 130 6
s 93
* 132 26
s 133
= 131 134
imp 135 9
all 136
imp 137 9
* 6 134
+ 139 58
= 3 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 129 148
imp 149 9
imp 150 9
imp 41 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
= 43 93
imp 160 9
all 161
imp 162 9
imp 163 87
all 164
all 165
s 21
+ 167 6
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 9
all 174
imp 175 9
* 6 172
+ 177 21
= 3 178
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 185 9
imp 166 186
imp 187 9
imp 188 9
imp 41 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
* 26 6
* 198 58
= 199 3
imp 200 9
imp 197 201
imp 202 9
imp 203 9
imp 159 204
imp 205 9
imp 206 9
imp 122 207
imp 208 9
imp 209 9
imp 24 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
imp 218 9
all 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 19 224
imp 225 9
imp 14 226
imp 227 9
imp 228 13
all 229
imp 230 9
all 231"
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
* 236 17
s 2048
+ 2049 1
= 2050 17
imp 2051 89
all 2052
imp 2053 89
imp 2054 191
= 25 2048
imp 2056 89
all 2057
imp 2058 89
* 236 234
= 1033 2060
* 236 253
= 169 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 292
all 2067
all 2068
* 236 298
s 2070
* 2071 5
s 2072
= 297 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 234
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 89
imp 2069 2087
imp 2088 89
imp 2089 89
imp 252 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 1735
imp 2099 89
imp 2100 89
imp 2061 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2059 2115
imp 2116 89
imp 2055 2117
imp 2118 89
imp 2119 469
all 2120
all 2121
imp 2119 89
all 2123
* 236 112
s 2125
+ 2126 1
= 2127 17
imp 2128 89
all 2129
imp 2130 89
imp 2131 191
= 25 2125
imp 2133 89
all 2134
imp 2135 89
* 236 375
= 1033 2137
* 236 1035
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 292
all 2144
all 2145
* 236 327
s 2147
* 2148 5
s 2149
= 297 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 234
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 2146 2164
imp 2165 89
imp 2166 89
imp 252 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 1735
imp 2176 89
imp 2177 89
imp 2138 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2136 2192
imp 2193 89
imp 2132 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
* 236 1
hyp
spec 2041 2200 2201
spec 2199 1 2202
= 0 1
imp 2204 89
imp 469 2205
spec 189 0 2201
spec 2206 1 2207
= 2127 112
imp 2209 89
all 2210
imp 2211 89
imp 2212 191
= 113 2125
imp 2214 89
all 2215
imp 2216 89
= 1771 2137
imp 2175 1848
imp 2219 89
imp 2220 89
imp 2218 2221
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
imp 2232 89
all 2233
imp 2234 89
imp 2217 2235
imp 2236 89
imp 2213 2237
imp 2238 89
imp 2239 469
spec 2121 5 2201
spec 2240 1 2241
mp 2119 2242 2201
mp 469 2208 2243
= 1 5
refl 1
law 2246
subst 2245 1 0 2201 2247
mp 2204 2244 2248
intro 2249
imp 2239 191
spec 2251 1 2201
mp 2119 2252 2201
mp 191 2250 2253
mp 89 2201 2254
intro 2255
gen 2256
mp 2124 2203 2257
intro 2258
dne 2259
intro 2260
gen 2261
intro 2262
imp 2217 2240
* 236 127
= 25 2265
imp 2266 89
all 2267
imp 2268 89
s 2265
+ 2270 1
= 2271 17
imp 2272 89
all 2273
imp 2274 89
imp 2275 191
* 236 337
= 1033 2277
* 236 1156
= 169 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 292
all 2284
all 2285
s 2062
* 2287 5
s 2288
= 297 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 234
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 89
imp 2286 2303
imp 2304 89
imp 2305 89
imp 252 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 1735
imp 2315 89
imp 2316 89
imp 2278 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2269 2331
imp 2332 89
imp 2276 2333
imp 2334 89
imp 2335 469
imp 2269 2336
all 2337
* 236 5
spec 2046 2339 2201
spec 2338 5 2340
spec 2264 1 2341
+ 5 5
= 2343 2339
spec 2057 5 2201
= 1 2048
= 2048 1
+ 51 51
* 2348 5
* 2348 17
= 2350 1
+ 238 238
* 51 17
+ 2353 2353
= 2354 1
+ 5 238
+ 17 2353
= 2357 25
spec 56 5 2201
refl 2356
law 2360
subst 2358 238 5 2359 2361
+ 1 2353
= 2354 2363
refl 2352
law 2365
subst 2364 238 5 2359 2366
subst 2355 2356 2343 2362 2367
* 2348 1
+ 55 55
= 2369 2370
+ 51 5
* 2372 1
+ 55 59
= 2373 2374
all 2375
spec 80 51 2201
spec 2376 51 2377
spec 2371 5 2378
subst 2351 2352 2343 2368 2379
* 1 17
= 2048 2381
= 1 2348
= 2348 1
+ 51 0
s 2385
= 2386 193
add0 51
law 2388
refl 2386
law 2390
subst 2387 2385 51 2389 2391
addS 51 0
law 2393
subst 2384 2386 236 2392 2394
refl 2348
law 2396
subst 2383 2348 236 2395 2397
refl 2339
law 2399
subst 2382 236 2348 2398 2400
subst 2347 2349 2343 2380 2401
subst 2346 2339 2343 2402 2400
mp 2344 2345 2403
intro 2404
mp 2059 2342 2405
mp 2119 2406 2201
intro 2407
gen 2408
gen 2409
mp 2122 2263 2410
intro 2411
= 374 340
imp 2413 89
all 2414
imp 2415 89
+ 345 112
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
imp 2424 89
imp 334 2425
imp 2426 89
imp 2427 89
imp 252 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
spec 1031 112 2201
imp 403 89
all 2440
spec 1031 17 2201
= 456 234
imp 2443 89
all 2444
imp 2445 89
= 0 127
imp 2447 89
= 2 234
imp 2449 89
all 2450
imp 2451 89
imp 2205 469
imp 97 2453
spec 210 0 2201
spec 2454 127 2455
spec 97 127 2201
mp 2452 2456 2457
= 17 0
= 0 17
spec 2206 17 2207
= 374 1513
imp 2462 89
all 2463
imp 2464 89
+ 1518 112
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 89
imp 1510 2474
imp 2475 89
imp 2476 89
imp 252 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 469
spec 1726 375 2201
spec 2486 17 2487
mp 1070 2488 2201
mp 716 2461 2489
= 1 112
refl 17
law 2492
subst 2491 17 0 2201 2493
mp 2460 2490 2494
intro 2495
= 112 1
= 82 0
= 1 234
refl 127
law 2500
subst 2499 127 0 2201 2501
* 69 0
= 2503 1
* 64 0
mul0 64
law 2506
* 1 0
= 2503 2508
= 70 2381
spec 66 5 2201
spec 2510 1 2511
refl 404
law 2513
subst 2509 59 64 2512 2514
subst 2504 2505 0 2507 2515
subst 2498 0 127 2502 2516
* 69 234
= 1 2518
+ 299 1
= 2520 337
imp 2521 89
all 2522
imp 2523 89
= 234 0
imp 2524 2525
+ 337 1
= 2527 298
imp 2528 89
all 2529
imp 2530 89
+ 253 112
= 2532 1035
v n16
= 169 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 292
all 2539
all 2540
s 1148
* 2542 5
s 2543
= 297 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 234
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 89
imp 2541 2558
imp 2559 89
imp 2560 89
imp 252 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
= 336 1122
imp 2570 89
all 2571
imp 2572 89
+ 1127 127
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 89
imp 1118 2582
imp 2583 89
imp 2584 89
imp 252 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
* 59 327
= 2594 17
imp 2595 89
imp 403 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
imp 2601 89
imp 2569 2602
imp 2603 89
imp 2604 89
imp 2533 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2531 2619
imp 2620 89
imp 2526 2621
imp 2622 89
+ 375 127
= 2624 337
+ 376 1
= 2626 1513
imp 2627 89
all 2628
imp 2629 89
+ 1518 375
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
imp 2638 89
imp 1510 2639
imp 2640 89
imp 2641 89
imp 252 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
* 70 234
= 2651 112
imp 2436 2652
imp 1070 2653
imp 2650 2654
imp 2625 2655
imp 2623 2656
+ 1043 1
= 2658 298
imp 2659 89
all 2660
imp 2661 89
= 375 0
imp 2662 2663
+ 298 1
= 2665 327
imp 2666 89
all 2667
imp 2668 89
+ 1035 112
= 2670 1156
v n17
= 169 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 292
all 2677
all 2678
s 1111
* 2680 5
s 2681
= 297 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 234
= 17 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 89
imp 2679 2696
imp 2697 89
imp 2698 89
imp 252 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
= 336 2544
imp 2708 89
all 2709
imp 2710 89
+ 2549 127
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 2541 2720
imp 2721 89
imp 2722 89
imp 252 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
* 59 253
= 2732 17
imp 2733 89
imp 403 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
imp 2707 2740
imp 2741 89
imp 2742 89
imp 2671 2743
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
imp 2754 89
all 2755
imp 2756 89
imp 2669 2757
imp 2758 89
imp 2664 2759
imp 2760 89
+ 337 234
= 2762 298
= 1097 1478
imp 2764 89
all 2765
imp 2766 89
+ 1483 337
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 1475 2776
imp 2777 89
imp 2778 89
imp 252 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
= 374 301
imp 2788 89
all 2789
imp 2790 89
+ 306 112
= 17 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2791 2797
imp 2798 89
imp 2799 89
imp 295 2800
imp 2801 89
imp 2802 89
imp 252 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
* 59 375
= 2812 127
imp 2811 2813
imp 1538 2814
imp 2787 2815
imp 2763 2816
imp 2761 2817
all 2818
+ 1511 1
= 2820 327
imp 2821 89
all 2822
imp 2823 89
= 337 0
imp 2824 2825
+ 327 1
= 2827 253
imp 2828 89
all 2829
imp 2830 89
+ 1156 112
= 2832 1119
v n18
= 169 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 292
all 2839
all 2840
s 2534
* 2842 5
s 2843
= 297 2844
imp 2845 89
all 2846
imp 2847 89
* 1 2844
+ 2849 234
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2848 2855
imp 2856 89
imp 2857 89
imp 2841 2858
imp 2859 89
imp 2860 89
imp 252 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
= 336 2682
imp 2870 89
all 2871
imp 2872 89
+ 2687 127
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 2679 2882
imp 2883 89
imp 2884 89
imp 252 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
* 59 1035
= 2894 17
imp 2895 89
imp 403 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 2869 2902
imp 2903 89
imp 2904 89
imp 2833 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2831 2919
imp 2920 89
imp 2826 2921
imp 2922 89
+ 298 375
= 2924 327
= 297 1159
imp 2926 89
all 2927
imp 2928 89
+ 1164 234
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 2937 89
imp 1155 2938
imp 2939 89
imp 2940 89
imp 252 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 336 1478
imp 2950 89
all 2951
imp 2952 89
+ 1483 127
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
imp 2961 89
imp 1475 2962
imp 2963 89
imp 2964 89
imp 252 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
= 374 1045
imp 2974 89
all 2975
imp 2976 89
+ 1050 112
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 1042 2986
imp 2987 89
imp 2988 89
imp 252 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
* 59 337
= 2998 17
imp 2997 2999
imp 2973 3000
imp 2949 3001
imp 2925 3002
imp 2923 3003
all 3004
all 3005
+ 1476 1
= 3007 253
imp 3008 89
all 3009
imp 3010 89
= 298 0
imp 3011 3012
+ 253 1
= 3014 1035
imp 3015 89
all 3016
imp 3017 89
+ 1119 112
= 3019 1148
v n19
= 169 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 292
all 3026
all 3027
s 2672
* 3029 5
s 3030
= 297 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 234
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3028 3045
imp 3046 89
imp 3047 89
imp 252 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 336 2844
imp 3057 89
all 3058
imp 3059 89
+ 2849 127
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 89
imp 2841 3069
imp 3070 89
imp 3071 89
imp 252 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
* 59 1156
= 3081 17
imp 3082 89
imp 403 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 3088 89
imp 3056 3089
imp 3090 89
imp 3091 89
imp 3020 3092
imp 3093 89
imp 3094 89
all 3095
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
imp 3018 3106
imp 3107 89
imp 3013 3108
imp 3109 89
imp 403 1186
imp 1184 3111
imp 1147 3112
imp 1110 3113
imp 3110 3114
all 3115
all 3116
all 3117
+ 1157 1
= 3119 1035
imp 3120 89
all 3121
imp 3122 89
imp 3123 1102
+ 1035 1
= 3125 1156
imp 3126 89
all 3127
imp 3128 89
+ 1148 112
= 3130 1111
v n20
= 169 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 292
all 3137
all 3138
s 2834
* 3140 5
s 3141
= 297 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 234
= 17 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
imp 3155 89
imp 3139 3156
imp 3157 89
imp 3158 89
imp 252 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
= 336 3031
imp 3168 89
all 3169
imp 3170 89
+ 3036 127
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 89
imp 3028 3180
imp 3181 89
imp 3182 89
imp 252 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 1190
imp 3192 89
imp 3193 89
imp 3167 3194
imp 3195 89
imp 3196 89
imp 3131 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3129 3211
imp 3212 89
imp 3124 3213
imp 3214 89
imp 2593 1443
imp 2569 3216
imp 2533 3217
imp 3215 3218
all 3219
all 3220
all 3221
all 3222
+ 1120 1
= 3224 375
imp 3225 89
all 3226
imp 3227 89
imp 3228 1102
= 1104 1119
imp 3230 89
all 3231
imp 3232 89
= 1109 2534
v n21
= 169 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 292
all 3240
all 3241
s 3021
* 3243 5
s 3244
= 297 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 234
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 3242 3259
imp 3260 89
imp 3261 89
imp 252 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 1193
imp 3271 89
imp 3272 89
imp 3234 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3233 3287
imp 3288 89
imp 3229 3289
imp 3290 89
= 1033 1156
imp 2707 1444
imp 3292 3293
imp 3291 3294
all 3295
all 3296
all 3297
all 3298
all 3299
spec 1453 375 2201
spec 3300 234 3301
spec 3223 127 3302
spec 3118 112 3303
spec 3006 17 3304
spec 2819 5 3305
spec 2657 1 3306
mp 1214 3307 2201
mp 1034 3308 2201
mp 1070 3309 2201
mp 1094 3310 2201
mp 403 3311 2201
refl 1095
law 3313
subst 2519 1095 17 3312 3314
subst 2497 1095 0 2517 3315
mp 2459 2496 3316
intro 3317
refl 0
law 3319
subst 191 0 127 2201 3320
mp 1102 3318 3321
intro 3322
mp 2448 2458 3323
mp 2446 2201 3324
intro 3325
gen 3326
mp 2441 2442 3327
intro 3328
dne 3329
mp 583 2201 3330
intro 3331
gen 3332
mp 2438 2439 3333
intro 3334
dne 3335
mp 716 2201 3336
intro 3337
gen 3338
mp 2438 2439 3339
intro 3340
dne 3341
mp 465 2201 3342
intro 3343
gen 3344
mp 597 2201 3345
intro 3346
dne 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
mp 2047 2412 3353
intro 3354
s 373
+ 3356 1
= 3357 17
imp 3358 89
all 3359
imp 3360 89
imp 3361 191
= 25 373
imp 3363 89
all 3364
imp 3365 89
= 1033 376
= 297 1923
imp 3368 89
all 3369
imp 3370 89
+ 1928 234
= 17 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
imp 3379 89
imp 1920 3380
imp 3381 89
imp 3382 89
imp 252 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 1735
imp 3392 89
imp 3393 89
imp 3367 3394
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
imp 3366 3408
imp 3409 89
imp 3362 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
all 3415
imp 2041 3416
all 3417
imp 465 191
= 25 0
imp 3420 89
all 3421
imp 3422 89
= 1033 0
= 297 239
imp 3425 89
all 3426
imp 3427 89
+ 244 234
= 17 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 89
imp 443 3437
imp 3438 89
imp 3439 89
imp 252 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 1735
imp 3449 89
imp 3450 89
imp 3424 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3423 3465
imp 3466 89
imp 3419 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
all 3472
ind 2041
imp 469 231
imp 216 89
all 3476
imp 3477 89
= 233 0
imp 3448 412
imp 3480 89
imp 3481 89
imp 3479 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3478 3496
imp 3497 89
imp 3475 3498
imp 3499 89
spec 3470 0 2201
imp 469 3500
spec 435 0 2201
spec 3502 1 3503
spec 2454 1 2455
spec 97 1 2201
mp 97 3505 3506
subst 191 0 1 2201 3320
mp 191 2201 3508
intro 3509
mp 2205 3507 3510
mp 469 3504 3511
mp 3500 3501 3512
intro 3513
mp 3472 2201 3514
intro 3515
imp 469 1231
imp 3448 1880
imp 3518 89
imp 3519 89
imp 3479 3520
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
imp 3531 89
all 3532
imp 3533 89
imp 3478 3534
imp 3535 89
imp 3517 3536
imp 3537 89
spec 3470 51 2201
spec 1312 0 2201
subst 3538 0 1 2248 3540
mp 3538 3539 3541
intro 3542
mp 3472 2201 3543
intro 3544
mp 192 3516 3545
intro 3546
dne 3547
gen 3548
mp 3473 3474 3549
spec 198 1 2201
mp 192 3551 2201
= 1973 112
imp 3553 89
all 3554
imp 3555 89
imp 3556 191
= 113 335
imp 3558 89
all 3559
imp 3560 89
= 1771 338
imp 2007 1848
imp 3563 89
imp 3564 89
imp 3562 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3561 3579
imp 3580 89
imp 3557 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
= 336 17
imp 3587 89
all 3588
imp 3589 89
imp 3590 191
= 25 127
imp 3592 89
all 3593
imp 3594 89
= 1033 337
imp 1796 1735
imp 3597 89
imp 3598 89
imp 3596 3599
imp 3600 89
imp 3601 89
all 3602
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
imp 3595 3613
imp 3614 89
imp 3591 3615
imp 3616 89
imp 3617 89
all 3618
= 297 17
imp 3620 89
all 3621
imp 3622 89
imp 3623 191
= 25 234
imp 3625 89
all 3626
imp 3627 89
= 1033 298
imp 1503 1735
imp 3630 89
imp 3631 89
imp 3629 3632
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
imp 3628 3646
imp 3647 89
imp 3624 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
spec 3653 1 2201
= 1644 127
imp 3655 89
all 3656
imp 3657 89
imp 3658 191
= 128 296
imp 3660 89
all 3661
imp 3662 89
= 1467 299
imp 1538 1618
imp 3665 89
imp 3666 89
imp 1685 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3663 3684
imp 3685 89
imp 3659 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
= 297 373
imp 3692 89
all 3693
imp 3694 89
imp 3695 191
= 374 234
imp 3697 89
all 3698
imp 3699 89
= 1912 298
imp 1503 1951
imp 3702 89
imp 3703 89
imp 3701 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3700 3718
imp 3719 89
imp 3696 3720
imp 3721 89
imp 3722 89
all 3723
= 2626 17
imp 3725 89
all 3726
imp 3727 89
imp 3728 191
= 25 375
imp 3730 89
all 3731
imp 3732 89
= 1033 327
imp 2949 1735
imp 3735 89
imp 3736 89
imp 3734 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3733 3751
imp 3752 89
imp 3729 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
spec 3758 6 2201
s 376
+ 3760 1
= 3761 234
imp 3762 89
all 3763
imp 3764 89
imp 3765 191
+ 234 1
= 3767 376
imp 3768 89
all 3769
imp 3770 89
+ 298 112
= 3772 1043
= 169 2542
imp 3774 89
all 3775
imp 3776 89
imp 3777 292
all 3778
all 3779
s 1157
* 3781 5
s 3782
= 297 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 234
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
imp 3796 89
imp 3780 3797
imp 3798 89
imp 3799 89
imp 252 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 2973 1618
imp 3809 89
imp 3810 89
imp 3808 3811
imp 3812 89
imp 3813 89
imp 3773 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3771 3828
imp 3829 89
imp 3766 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3658 216
imp 1538 1692
imp 3837 89
imp 3838 89
imp 1685 3839
imp 3840 89
imp 3841 89
imp 3664 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3663 3856
imp 3857 89
imp 3836 3858
imp 3859 89
spec 3833 8 2201
= 3761 5
imp 3862 89
all 3863
imp 3864 89
= 18 0
imp 3865 3866
= 8 376
imp 3868 89
all 3869
imp 3870 89
= 233 1043
+ 375 234
* 59 3873
= 3874 17
imp 3875 89
imp 403 3876
imp 3877 89
imp 3878 89
imp 365 3879
imp 3880 89
imp 3881 89
imp 3808 3882
imp 3883 89
imp 3884 89
imp 3872 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3871 3899
imp 3900 89
imp 3867 3901
imp 3902 89
= 1 127
refl 112
law 3905
subst 3904 112 168 2201 3906
= 297 112
imp 3908 89
all 3909
imp 3910 89
imp 3911 1461
= 113 234
imp 3913 89
all 3914
imp 3915 89
= 1771 298
imp 1503 1823
imp 3918 89
imp 3919 89
imp 3917 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3916 3934
imp 3935 89
imp 3912 3936
imp 3937 89
= 2626 127
imp 3939 89
all 3940
imp 3941 89
imp 3942 2459
= 128 375
imp 3944 89
all 3945
imp 3946 89
= 1467 327
= 2812 17
imp 3949 89
imp 403 3950
imp 3951 89
imp 3952 89
imp 1538 3953
imp 3954 89
imp 3955 89
imp 2949 3956
imp 3957 89
imp 3958 89
imp 3948 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3947 3973
imp 3974 89
imp 3943 3975
imp 3976 89
= 2626 335
imp 3978 89
all 3979
imp 3980 89
imp 3981 191
= 336 375
imp 3983 89
all 3984
imp 3985 89
= 1578 327
imp 2949 1621
imp 3988 89
imp 3989 89
imp 3987 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 3986 4004
imp 4005 89
imp 3982 4006
imp 4007 89
= 3761 335
imp 4009 89
all 4010
imp 4011 89
imp 4012 3420
= 336 376
imp 4014 89
all 4015
imp 4016 89
= 1578 1043
* 59 2624
= 4019 17
imp 4020 89
imp 403 4021
imp 4022 89
imp 4023 89
imp 1614 4024
imp 4025 89
imp 4026 89
imp 3808 4027
imp 4028 89
imp 4029 89
imp 4018 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4017 4044
imp 4045 89
imp 4013 4046
imp 4047 89
imp 4008 4048
imp 3977 4049
= 1097 234
imp 4051 89
all 4052
imp 4053 89
imp 4054 1461
= 3767 337
imp 4056 89
all 4057
imp 4058 89
= 3772 253
imp 2973 1544
imp 4061 89
imp 4062 89
imp 1147 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
imp 4068 89
all 4069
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
imp 4059 4080
imp 4081 89
imp 4055 4082
imp 4083 89
= 1097 296
imp 4085 89
all 4086
imp 4087 89
imp 4088 191
= 297 337
imp 4090 89
all 4091
imp 4092 89
+ 299 112
= 4094 253
= 336 1660
imp 4096 89
all 4097
imp 4098 89
+ 1665 127
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
imp 4107 89
imp 1657 4108
imp 4109 89
imp 4110 89
imp 252 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 1618
imp 4120 89
imp 4121 89
imp 1147 4122
imp 4123 89
imp 4124 89
imp 4095 4125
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
imp 4093 4139
imp 4140 89
imp 4089 4141
imp 4142 89
s 338
+ 4144 1
= 4145 296
imp 4146 89
all 4147
imp 4148 89
imp 4149 216
= 297 338
imp 4151 89
all 4152
imp 4153 89
= 4094 1511
= 169 2680
imp 4156 89
all 4157
imp 4158 89
imp 4159 292
all 4160
all 4161
s 1120
* 4163 5
s 4164
= 297 4165
imp 4166 89
all 4167
imp 4168 89
* 1 4165
+ 4170 234
= 17 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
imp 4178 89
imp 4162 4179
imp 4180 89
imp 4181 89
imp 252 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4119 1692
imp 4191 89
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
imp 4155 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4154 4210
imp 4211 89
imp 4150 4212
imp 4213 89
imp 4143 4214
imp 4084 4215
all 4216
= 2520 112
imp 4218 89
all 4219
imp 4220 89
imp 4221 1461
= 113 298
imp 4223 89
all 4224
imp 4225 89
= 1771 1035
imp 2569 1823
imp 4228 89
imp 4229 89
imp 4227 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4226 4244
imp 4245 89
imp 4222 4246
imp 4247 89
= 2520 373
imp 4249 89
all 4250
imp 4251 89
imp 4252 191
= 374 298
imp 4254 89
all 4255
imp 4256 89
= 1912 1035
imp 2569 1951
imp 4259 89
imp 4260 89
imp 4258 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4257 4275
imp 4276 89
imp 4253 4277
imp 4278 89
s 299
+ 4280 1
= 4281 373
imp 4282 89
all 4283
imp 4284 89
imp 4285 216
= 374 299
imp 4287 89
all 4288
imp 4289 89
= 1912 1476
= 169 2842
imp 4292 89
all 4293
imp 4294 89
imp 4295 292
all 4296
all 4297
s 2542
* 4299 5
s 4300
= 297 4301
imp 4302 89
all 4303
imp 4304 89
* 1 4301
+ 4306 234
= 17 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4305 4312
imp 4313 89
imp 4314 89
imp 4298 4315
imp 4316 89
imp 4317 89
imp 252 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 2010
imp 4327 89
imp 4328 89
imp 4291 4329
imp 4330 89
imp 4331 89
all 4332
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
imp 4290 4343
imp 4344 89
imp 4286 4345
imp 4346 89
imp 4279 4347
imp 4248 4348
all 4349
all 4350
spec 2036 127 2201
spec 4351 17 4352
spec 4217 5 4353
spec 4050 1 4354
mp 3938 4355 2201
mp 3722 4356 2201
subst 3903 168 112 3907 4357
mp 3860 3861 4358
intro 4359
mp 3835 2201 4360
intro 4361
gen 4362
mp 3724 3759 4363
intro 4364
dne 4365
mp 3691 2201 4366
intro 4367
gen 4368
mp 3619 3654 4369
intro 4370
dne 4371
mp 3586 2201 4372
intro 4373
gen 4374
mp 196 3552 4375
intro 4376
dne 4377
mp 3415 2201 4378
intro 4379
+ 276 1
= 4381 5
imp 4382 89
all 4383
imp 4384 89
imp 4385 1231
= 8 168
imp 4387 89
all 4388
imp 4389 89
= 233 296
= 169 1511
imp 4392 89
all 4393
imp 4394 89
imp 4395 292
all 4396
all 4397
* 4280 5
s 4399
= 297 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 234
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
imp 252 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 1880
imp 4426 89
imp 4427 89
imp 4391 4428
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
imp 4390 4442
imp 4443 89
imp 4386 4444
imp 4445 89
spec 3413 51 2201
= 3357 5
imp 4448 89
all 4449
imp 4450 89
imp 4451 1231
= 8 373
imp 4453 89
all 4454
imp 4455 89
= 233 376
imp 3391 1880
imp 4458 89
imp 4459 89
imp 4457 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4456 4474
imp 4475 89
imp 4452 4476
imp 4477 89
spec 1312 6 2201
subst 4478 0 1 2248 4479
mp 4446 4447 4480
intro 4481
mp 3415 2201 4482
intro 4483
mp 192 4380 4484
intro 4485
dne 4486
gen 4487
intro 4488
gen 4489
mp 3418 3550 4490
mp 2042 3355 4491
intro 4492
imp 1765 89
= 112 17
imp 4495 89
= 17 112
imp 4497 89
imp 2497 89
= 336 5
imp 4500 89
all 4501
imp 4502 89
imp 4499 4503
imp 853 4504
spec 210 17 2201
spec 4505 112 4506
= 297 5
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
= 8 234
imp 4513 89
all 4514
imp 4515 89
imp 4512 4516
spec 1316 112 2201
spec 4517 17 4518
mp 4494 4519 2201
mp 1770 4507 4520
subst 2491 17 112 2201 2493
mp 4495 2201 4522
intro 4523
mp 4498 4521 4524
imp 1648 3866
imp 1614 3879
imp 4527 89
imp 4528 89
imp 1685 4529
imp 4530 89
imp 4531 89
imp 1650 4532
imp 4533 89
imp 4534 89
all 4535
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
imp 785 4546
imp 4547 89
imp 4526 4548
imp 4549 89
imp 1572 1461
imp 1614 1544
imp 4552 89
imp 4553 89
imp 1503 4554
imp 4555 89
imp 4556 89
imp 1579 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 1577 4571
imp 4572 89
imp 4551 4573
imp 4574 89
imp 1460 2459
imp 1503 3956
imp 4577 89
imp 4578 89
imp 1468 4579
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
imp 4590 89
all 4591
imp 4592 89
imp 1466 4593
imp 4594 89
imp 4576 4595
imp 4596 89
+ 335 5
= 4598 234
= 2626 234
imp 4600 89
all 4601
imp 4602 89
= 112 0
imp 4603 4604
= 3767 375
imp 4606 89
all 4607
imp 4608 89
= 3772 327
imp 2999 89
imp 403 4611
imp 4612 89
imp 4613 89
imp 2973 4614
imp 4615 89
imp 4616 89
imp 2949 4617
imp 4618 89
imp 4619 89
imp 4610 4620
imp 4621 89
imp 4622 89
all 4623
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
imp 4609 4634
imp 4635 89
imp 4605 4636
imp 4637 89
= 2626 296
imp 4639 89
all 4640
imp 4641 89
imp 4642 191
= 297 375
imp 4644 89
all 4645
imp 4646 89
= 4094 327
imp 2949 4122
imp 4649 89
imp 4650 89
imp 4648 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4647 4665
imp 4666 89
imp 4643 4667
imp 4668 89
= 3761 296
imp 4670 89
all 4671
imp 4672 89
= 113 0
imp 4673 4674
= 297 376
imp 4676 89
all 4677
imp 4678 89
= 4094 1043
+ 337 127
* 59 4681
= 4682 17
imp 4683 89
imp 403 4684
imp 4685 89
imp 4686 89
imp 4119 4687
imp 4688 89
imp 4689 89
imp 3808 4690
imp 4691 89
imp 4692 89
imp 4680 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4679 4707
imp 4708 89
imp 4675 4709
imp 4710 89
imp 4669 4711
imp 4638 4712
imp 4599 4713
+ 296 17
= 4715 375
imp 1101 1461
imp 1184 1544
imp 4718 89
imp 4719 89
imp 1147 4720
imp 4721 89
imp 4722 89
imp 1110 4723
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
imp 1108 4737
imp 4738 89
imp 4717 4739
imp 4740 89
= 1097 376
imp 4742 89
all 4743
imp 4744 89
imp 4745 191
= 2626 337
imp 4747 89
all 4748
imp 4749 89
+ 1043 112
= 4751 253
= 336 3783
imp 4753 89
all 4754
imp 4755 89
+ 3788 127
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4756 4762
imp 4763 89
imp 4764 89
imp 3780 4765
imp 4766 89
imp 4767 89
imp 252 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 1618
imp 4777 89
imp 4778 89
imp 1147 4779
imp 4780 89
imp 4781 89
imp 4752 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4750 4796
imp 4797 89
imp 4746 4798
imp 4799 89
= 4145 376
imp 4801 89
all 4802
imp 4803 89
imp 4804 216
= 2626 338
imp 4806 89
all 4807
imp 4808 89
= 4751 1511
imp 4776 1692
imp 4811 89
imp 4812 89
imp 4190 4813
imp 4814 89
imp 4815 89
imp 4810 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4809 4830
imp 4831 89
imp 4805 4832
imp 4833 89
imp 4800 4834
imp 4741 4835
imp 4716 4836
all 4837
+ 376 17
= 4839 337
imp 2524 1461
imp 2593 1544
imp 4842 89
imp 4843 89
imp 2569 4844
imp 4845 89
imp 4846 89
imp 2533 4847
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
imp 4858 89
all 4859
imp 4860 89
imp 2531 4861
imp 4862 89
imp 4841 4863
imp 4864 89
= 2520 338
imp 4866 89
all 4867
imp 4868 89
imp 4869 191
= 1097 298
imp 4871 89
all 4872
imp 4873 89
+ 1511 112
= 4875 1035
= 336 4165
imp 4877 89
all 4878
imp 4879 89
+ 4170 127
= 17 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4880 4886
imp 4887 89
imp 4888 89
imp 4162 4889
imp 4890 89
imp 4891 89
imp 252 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 1618
imp 4901 89
imp 4902 89
imp 2569 4903
imp 4904 89
imp 4905 89
imp 4876 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4874 4920
imp 4921 89
imp 4870 4922
imp 4923 89
= 4281 338
imp 4925 89
all 4926
imp 4927 89
imp 4928 216
= 1097 299
imp 4930 89
all 4931
imp 4932 89
= 4875 1476
imp 4900 1692
imp 4935 89
imp 4936 89
imp 4326 4937
imp 4938 89
imp 4939 89
imp 4934 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4933 4954
imp 4955 89
imp 4929 4956
imp 4957 89
imp 4924 4958
imp 4865 4959
imp 4840 4960
all 4961
all 4962
= 1455 298
= 2658 127
imp 4965 89
all 4966
imp 4967 89
imp 4968 1461
= 128 327
imp 4970 89
all 4971
imp 4972 89
= 1467 1156
imp 2707 1547
imp 4975 89
imp 4976 89
imp 4974 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4973 4991
imp 4992 89
imp 4969 4993
imp 4994 89
= 2658 335
imp 4996 89
all 4997
imp 4998 89
imp 4999 191
= 336 327
imp 5001 89
all 5002
imp 5003 89
= 1578 1156
imp 2707 1621
imp 5006 89
imp 5007 89
imp 5005 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5004 5022
imp 5023 89
imp 5000 5024
imp 5025 89
+ 1921 1
= 5027 335
imp 5028 89
all 5029
imp 5030 89
imp 5031 216
= 336 1043
imp 5033 89
all 5034
imp 5035 89
= 1578 1157
= 169 3029
imp 5038 89
all 5039
imp 5040 89
imp 5041 292
all 5042
all 5043
s 2680
* 5045 5
s 5046
= 297 5047
imp 5048 89
all 5049
imp 5050 89
* 1 5047
+ 5052 234
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5051 5058
imp 5059 89
imp 5060 89
imp 5044 5061
imp 5062 89
imp 5063 89
imp 252 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 1695
imp 5073 89
imp 5074 89
imp 5037 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5036 5089
imp 5090 89
imp 5032 5091
imp 5092 89
imp 5026 5093
imp 4995 5094
imp 4964 5095
all 5096
all 5097
all 5098
spec 1723 127 2201
spec 5099 112 5100
spec 4963 1 5101
spec 4838 17 5102
spec 4714 5 5103
mp 1908 5104 2201
mp 4597 5105 2201
mp 4575 5106 2201
mp 4550 2201 5107
intro 5108
gen 5109
mp 1910 4525 5110
intro 5111
dne 5112
mp 2031 2201 5113
intro 5114
imp 1648 191
imp 1685 1621
imp 5117 89
imp 5118 89
imp 1650 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 785 5133
imp 5134 89
imp 5116 5135
imp 5136 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 5141 89
all 5142
imp 5143 89
imp 5144 1231
= 113 112
imp 5146 89
all 5147
imp 5148 89
= 1771 375
imp 1820 1288
imp 5151 89
imp 5152 89
imp 1070 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5149 5170
imp 5171 89
imp 5145 5172
imp 5173 89
imp 5144 1461
imp 1070 1823
imp 5176 89
imp 5177 89
imp 5150 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5149 5192
imp 5193 89
imp 5175 5194
imp 5195 89
= 336 127
imp 5197 89
all 5198
imp 5199 89
imp 5200 2459
= 128 127
imp 5202 89
all 5203
imp 5204 89
= 1467 337
imp 1796 3956
imp 5207 89
imp 5208 89
imp 5206 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5205 5223
imp 5224 89
imp 5201 5225
imp 5226 89
imp 5200 191
imp 1796 3667
imp 5229 89
imp 5230 89
imp 5206 5231
imp 5232 89
imp 5233 89
all 5234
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
imp 5205 5245
imp 5246 89
imp 5228 5247
imp 5248 89
= 17 1
imp 5249 5250
imp 5227 5251
= 297 234
imp 5253 89
all 5254
imp 5255 89
imp 5256 1461
= 3767 234
imp 5258 89
all 5259
imp 5260 89
= 3772 298
imp 1503 4063
imp 5263 89
imp 5264 89
imp 5262 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5261 5279
imp 5280 89
imp 5257 5281
imp 5282 89
imp 5256 191
imp 1503 3811
imp 5285 89
imp 5286 89
imp 5262 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5261 5301
imp 5302 89
imp 5284 5303
imp 5304 89
imp 5305 104
imp 5283 5306
all 5307
= 2626 112
imp 5309 89
all 5310
imp 5311 89
imp 5312 1461
= 113 375
imp 5314 89
all 5315
imp 5316 89
= 1771 327
imp 2949 1823
imp 5319 89
imp 5320 89
imp 5318 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5317 5335
imp 5336 89
imp 5313 5337
imp 5338 89
imp 5312 191
imp 2949 1848
imp 5341 89
imp 5342 89
imp 5318 5343
imp 5344 89
imp 5345 89
all 5346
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
imp 5317 5357
imp 5358 89
imp 5340 5359
imp 5360 89
imp 5361 104
imp 5339 5362
all 5363
all 5364
spec 1874 17 2201
spec 5365 17 5366
spec 5308 5 5367
spec 5252 51 5368
= 7 127
imp 5370 89
all 5371
imp 5372 89
imp 5373 2459
= 1467 127
imp 1258 3956
imp 5376 89
imp 5377 89
imp 5375 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 853 5392
imp 5393 89
imp 5374 5394
imp 5395 89
subst 5396 112 17 2201 2201
mp 5196 5369 5397
spec 1901 17 2201
mp 5174 5398 5399
refl 5
law 5401
subst 5140 5 51 5400 5402
= 456 51
imp 1642 191
imp 1572 5405
imp 3755 191
imp 3728 5407
all 5408
spec 1760 112 2201
spec 5409 168 5410
spec 5406 1 5411
= 7 335
imp 5413 89
all 5414
imp 5415 89
subst 3904 112 17 2201 3906
spec 92 168 2201
subst 5416 17 112 5417 5418
mp 1906 5412 5419
mp 1972 5420 2201
subst 2245 1 0 5421 2247
subst 5404 0 1 5422 2389
subst 5139 51 5 5403 5423
refl 8
law 5425
subst 5138 8 51 5424 5426
imp 5416 1231
= 1578 127
imp 1614 1288
imp 5430 89
imp 5431 89
imp 1258 5432
imp 5433 89
imp 5434 89
imp 5429 5435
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
imp 5446 89
all 5447
imp 5448 89
imp 4503 5449
imp 5450 89
imp 5428 5451
imp 5452 89
= 373 193
refl 168
law 5455
subst 5454 17 112 5417 5456
spec 1901 168 2201
subst 5453 168 373 5457 5458
subst 5137 51 8 5427 5459
mp 2031 2201 5460
intro 5461
mp 4496 5115 5462
intro 5463
dne 5464
mp 2031 2201 5465
intro 5466
= 13 0
imp 1460 191
imp 1503 3667
imp 5470 89
imp 5471 89
imp 1468 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 1466 5486
imp 5487 89
imp 5469 5488
imp 5489 89
imp 5490 191
imp 1460 5491
spec 5409 17 5410
spec 5492 5 5493
mp 1765 5494 2201
mp 1844 5495 2201
subst 5140 5 0 5496 5402
= 2 0
= 113 373
imp 5499 89
all 5500
imp 5501 89
imp 853 4511
imp 1460 5503
= 2626 5
imp 5505 89
all 5506
imp 5507 89
imp 108 5508
imp 3728 5509
all 5510
spec 125 373 2201
spec 5511 17 5512
spec 5504 168 5513
mp 1765 5514 2201
spec 102 17 2201
mp 5502 5515 5516
mp 1906 5412 5517
mp 1972 5518 2201
subst 2245 1 0 5519 2247
add0 0
law 5521
subst 5498 0 1 5520 5522
subst 5468 0 5 5497 5523
subst 5138 8 0 5524 5426
= 1644 5
imp 5526 89
all 5527
imp 5528 89
imp 5529 231
= 8 296
imp 5531 89
all 5532
imp 5533 89
= 233 299
imp 1685 412
imp 5536 89
imp 5537 89
imp 5535 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5534 5552
imp 5553 89
imp 5530 5554
imp 5555 89
imp 5529 5556
spec 435 373 2201
spec 5557 168 5558
= 1644 6
imp 5560 89
all 5561
imp 5562 89
imp 4511 5563
spec 175 373 2201
spec 5564 17 5565
mp 1765 5566 2201
mp 1977 5559 5567
subst 5137 0 8 5525 5568
mp 2031 2201 5569
intro 5570
mp 4494 5467 5571
intro 5572
dne 5573
intro 5574
intro 5575
gen 5576
gen 5577
gen 5578
gen 5579
mp 2037 4493 5580
intro 5581
spec 1031 1 2201
= 169 17
imp 5584 89
all 5585
imp 5586 89
imp 5587 1231
= 25 17
imp 5589 89
all 5590
imp 5591 89
= 1033 234
imp 1094 1288
imp 5594 89
imp 5595 89
imp 326 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5592 5613
imp 5614 89
imp 5588 5615
imp 5616 89
* 52 51
= 5618 1
+ 5 0
= 5620 5
+ 17 0
= 5622 17
= 1283 5
imp 5624 5174
imp 1341 5625
imp 1437 5626
imp 1437 5627
imp 5623 5628
+ 112 0
= 5630 112
= 297 378
imp 5632 89
all 5633
imp 5634 89
+ 383 234
= 17 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
imp 5643 89
imp 372 5644
imp 5645 89
imp 5646 89
imp 252 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
= 336 378
imp 5656 89
all 5657
imp 5658 89
+ 383 127
= 17 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
imp 5667 89
imp 372 5668
imp 5669 89
imp 5670 89
imp 252 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5200 1231
imp 1538 1288
imp 5681 89
imp 5682 89
imp 1796 5683
imp 5684 89
imp 5685 89
imp 5206 5686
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
imp 5205 5700
imp 5701 89
imp 5680 5702
imp 5703 89
imp 1284 5704
imp 1341 5705
imp 5679 5706
imp 5655 5707
imp 5631 5708
all 5709
+ 127 0
= 5711 127
imp 5256 1231
imp 2973 1288
imp 5714 89
imp 5715 89
imp 1503 5716
imp 5717 89
imp 5718 89
imp 5262 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5261 5733
imp 5734 89
imp 5713 5735
imp 5736 89
imp 1284 5737
imp 1341 5738
imp 365 5739
imp 1258 5740
imp 5712 5741
all 5742
all 5743
= 2626 375
imp 5745 89
all 5746
imp 5747 89
imp 5748 1231
= 1104 375
imp 5750 89
all 5751
imp 5752 89
= 1109 327
imp 1184 1288
imp 5755 89
imp 5756 89
imp 2949 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5753 5774
imp 5775 89
imp 5749 5776
imp 5777 89
imp 1284 5778
imp 403 5779
imp 1094 5780
imp 326 5781
imp 5593 5782
all 5783
all 5784
all 5785
= 1097 337
imp 5787 89
all 5788
imp 5789 89
imp 5790 1102
= 2527 337
imp 5792 89
all 5793
imp 5794 89
= 2532 253
imp 2593 1190
imp 5797 89
imp 5798 89
imp 1147 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5795 5816
imp 5817 89
imp 5791 5818
imp 5819 89
imp 1096 5820
imp 403 5821
imp 1820 5822
imp 1070 5823
imp 5150 5824
all 5825
all 5826
all 5827
all 5828
= 2520 375
imp 5830 89
all 5831
imp 5832 89
imp 5833 1102
= 1104 298
imp 5835 89
all 5836
imp 5837 89
= 1109 1035
imp 2569 1193
imp 5840 89
imp 5841 89
imp 5839 5842
imp 5843 89
imp 5844 89
all 5845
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
imp 5838 5856
imp 5857 89
imp 5834 5858
imp 5859 89
imp 1096 5860
imp 403 5861
imp 1094 5862
imp 1796 5863
imp 3596 5864
all 5865
all 5866
all 5867
all 5868
all 5869
spec 1225 5 2201
spec 5870 5 5871
spec 5829 51 5872
spec 5786 0 5873
spec 5744 1 5874
spec 5710 1 5875
spec 5629 51 5876
add0 5
law 5878
mp 5621 5877 5879
mp 987 5880 2201
mp 987 5881 2201
mp 455 5882 2201
* 5 51
* 5884 51
= 5885 1
spec 53 1 2201
= 5885 52
refl 5618
law 5889
subst 5888 52 1 5887 5890
subst 5886 52 1 5887 5891
mp 5619 5883 5892
mp 5617 2201 5893
intro 5894
gen 5895
mp 1030 5583 5896
intro 5897
dne 5898
gen 5899
mp 1902 5582 5900
intro 5901
imp 2811 89
all 5903
spec 1031 127 2201
= 127 112
= 234 127
= 69 193
imp 5908 89
all 5909
= 59 0
imp 5911 89
spec 198 59 2201
= 0 59
spec 2206 59 2207
= 456 148
imp 5916 89
all 5917
imp 5918 89
imp 469 5919
imp 716 5920
spec 476 5 2201
spec 5921 1 5922
spec 2486 5 2487
mp 1820 5924 2201
mp 465 5923 5925
imp 2436 469
spec 1726 112 2201
spec 5927 1 5928
mp 403 5929 2201
mp 469 5926 5930
mp 473 5915 5931
= 1 69
refl 59
law 5934
subst 5933 59 0 2201 5935
mp 5914 5932 5936
intro 5937
mp 5912 5913 5938
= 375 234
* 375 193
* 234 193
= 5941 5942
* 337 193
= 5944 5941
= 337 375
imp 5945 5946
* 298 193
= 5948 221
= 298 5
imp 5949 5950
all 5951
spec 229 375 2201
spec 5952 234 5953
spec 5947 1 5954
* 337 1
* 375 1
= 5956 5957
* 337 572
= 5959 1
* 69 375
* 234 69
* 572 337
= 5963 1
= 127 1
* 572 375
= 5966 1
* 17 234
* 5 5968
* 375 572
= 1 5970
= 5970 1
* 5 17
* 234 5973
* 17 112
* 375 5975
= 5976 1
* 234 17
* 5 5978
* 375 112
* 17 5980
= 5981 70
* 1 375
= 5957 5983
spec 66 234 2201
spec 5984 17 5985
refl 5979
law 5987
subst 5982 5978 5968 5986 5988
* 5 234
* 5990 17
* 17 375
* 5992 1
* 17 5957
= 5993 5994
* 148 1
* 112 59
= 5996 5997
all 5998
spec 86 5 2201
spec 5999 234 6000
spec 5995 17 6001
* 234 5
* 6003 17
* 375 17
* 6005 112
* 1 112
= 6006 6007
spec 5984 5 5985
refl 6004
law 6010
subst 6008 6003 5990 6009 6011
= 1 6006
* 6005 1
* 375 70
= 6014 6015
* 337 5
* 6017 1
* 337 59
= 6018 6019
all 6020
spec 86 234 2201
spec 6021 5 6022
spec 6016 17 6023
subst 6013 6004 5974 6024 6011
subst 5977 6004 5991 6012 6025
subst 5977 5991 5979 6002 6026
subst 5977 5979 5969 5989 6027
= 5970 5957
= 478 6007
spec 66 17 2201
spec 6030 5 6031
refl 5962
law 6033
subst 6029 69 5973 6032 6034
subst 5972 5974 5969 6028 6035
subst 5971 5962 5969 6036 6034
* 5973 234
* 5975 1
* 17 478
= 6039 6040
spec 5999 17 6000
spec 6041 234 6042
= 5966 5983
refl 2518
law 6045
subst 6044 69 5973 6032 6046
subst 5967 6038 5969 6043 6047
subst 5967 5969 5962 6037 6048
= 1 5966
= 2626 1478
imp 6051 89
all 6052
imp 6053 89
+ 1483 375
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 6062 89
imp 1475 6063
imp 6064 89
imp 6065 89
imp 252 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
= 4681 298
imp 2662 2525
imp 2731 2599
imp 6077 89
imp 6078 89
imp 2707 6079
imp 6080 89
imp 6081 89
imp 2671 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 2669 6096
imp 6097 89
imp 6076 6098
imp 6099 89
imp 2824 2663
imp 2893 2737
imp 6102 89
imp 6103 89
imp 2869 6104
imp 6105 89
imp 6106 89
imp 2833 6107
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
imp 6118 89
all 6119
imp 6120 89
imp 2831 6121
imp 6122 89
imp 6101 6123
imp 6124 89
+ 298 234
= 6126 327
= 1097 1159
imp 6128 89
all 6129
imp 6130 89
+ 1164 337
= 17 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6131 6137
imp 6138 89
imp 6139 89
imp 1155 6140
imp 6141 89
imp 6142 89
imp 252 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
* 478 375
= 6152 127
imp 2811 6153
imp 6074 6154
imp 6151 6155
imp 6127 6156
imp 6125 6157
imp 3011 2825
imp 3080 2899
imp 6160 89
imp 6161 89
imp 3056 6162
imp 6163 89
imp 6164 89
imp 3020 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 3018 6179
imp 6180 89
imp 6159 6181
imp 6182 89
+ 327 375
= 6184 253
= 2520 1122
imp 6186 89
all 6187
imp 6188 89
+ 1127 298
= 17 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6189 6195
imp 6196 89
imp 6197 89
imp 1118 6198
imp 6199 89
imp 6200 89
imp 252 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
= 2998 234
imp 2997 6210
imp 1184 6211
imp 6209 6212
imp 6185 6213
imp 6183 6214
all 6215
imp 3123 3012
imp 3191 3086
imp 6218 89
imp 6219 89
imp 3167 6220
imp 6221 89
imp 6222 89
imp 3131 6223
imp 6224 89
imp 6225 89
all 6226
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
imp 3129 6237
imp 6238 89
imp 6217 6239
imp 6240 89
+ 253 337
= 6242 1035
imp 2485 1186
imp 2593 6244
imp 2569 6245
imp 6243 6246
imp 6241 6247
all 6248
all 6249
= 3224 1156
imp 6251 89
all 6252
imp 6253 89
= 327 0
imp 6254 6255
+ 1156 1
= 6257 1119
imp 6258 89
all 6259
imp 6260 89
+ 1111 112
= 6262 2534
= 336 3142
imp 6264 89
all 6265
imp 6266 89
+ 3147 127
= 17 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6267 6273
imp 6274 89
imp 6275 89
imp 3139 6276
imp 6277 89
imp 6278 89
imp 252 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
* 59 1119
= 6288 17
imp 6289 89
imp 403 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6295 89
imp 3270 6296
imp 6297 89
imp 6298 89
imp 6263 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6261 6313
imp 6314 89
imp 6256 6315
imp 6316 89
imp 403 2595
imp 2731 6318
imp 2707 6319
imp 2671 6320
imp 6317 6321
all 6322
all 6323
all 6324
+ 2542 1
= 6326 1119
imp 6327 89
all 6328
imp 6329 89
imp 6330 1102
+ 1119 1
= 6332 1148
imp 6333 89
all 6334
imp 6335 89
+ 2534 112
= 6337 2672
v n22
= 169 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 292
all 6344
all 6345
s 3132
* 6347 5
s 6348
= 297 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 234
= 17 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
imp 6362 89
imp 6346 6363
imp 6364 89
imp 6365 89
imp 252 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
= 336 3245
imp 6375 89
all 6376
imp 6377 89
+ 3250 127
= 17 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6378 6384
imp 6385 89
imp 6386 89
imp 3242 6387
imp 6388 89
imp 6389 89
imp 252 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 1190
imp 6399 89
imp 6400 89
imp 6374 6401
imp 6402 89
imp 6403 89
imp 6338 6404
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
imp 6415 89
all 6416
imp 6417 89
imp 6336 6418
imp 6419 89
imp 6331 6420
imp 6421 89
imp 2893 1443
imp 2869 6423
imp 2833 6424
imp 6422 6425
all 6426
all 6427
all 6428
all 6429
+ 2680 1
= 6431 375
imp 6432 89
all 6433
imp 6434 89
imp 6435 1102
= 1104 1111
imp 6437 89
all 6438
imp 6439 89
= 1109 2834
v n23
= 169 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 292
all 6447
all 6448
s 3235
* 6450 5
s 6451
= 297 6452
imp 6453 89
all 6454
imp 6455 89
* 1 6452
+ 6457 234
= 17 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6456 6463
imp 6464 89
imp 6465 89
imp 6449 6466
imp 6467 89
imp 6468 89
imp 252 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 1193
imp 6478 89
imp 6479 89
imp 6441 6480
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
imp 6440 6494
imp 6495 89
imp 6436 6496
imp 6497 89
= 1033 1148
imp 3056 1444
imp 6499 6500
imp 6498 6501
all 6502
all 6503
all 6504
all 6505
all 6506
spec 1453 298 2201
spec 6507 337 6508
spec 6430 234 6509
spec 6325 127 6510
spec 6250 112 6511
spec 6216 17 6512
spec 6158 5 6513
mp 6100 6514 2201
mp 6075 6515 2201
mp 6074 6516 2201
mp 1796 6517 2201
mp 365 6518 2201
subst 6050 2518 112 6519 6046
subst 5965 2518 5962 6049 6520
* 478 337
= 6522 127
imp 2811 6523
imp 6074 6524
imp 6151 6525
imp 6127 6526
imp 2923 6527
= 1185 234
imp 2997 6529
imp 1184 6530
imp 6209 6531
imp 6185 6532
imp 3110 6533
all 6534
imp 3123 6255
imp 3191 6293
imp 6537 89
imp 6538 89
imp 3167 6539
imp 6540 89
imp 6541 89
imp 3131 6542
imp 6543 89
imp 6544 89
all 6545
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
imp 3129 6556
imp 6557 89
imp 6536 6558
imp 6559 89
imp 2485 2595
imp 2593 6561
imp 2569 6562
imp 6243 6563
imp 6560 6564
all 6565
all 6566
= 253 0
imp 6254 6568
* 59 1148
= 6570 17
imp 6571 89
imp 403 6572
imp 6573 89
imp 6574 89
imp 6287 6575
imp 6576 89
imp 6577 89
imp 3270 6578
imp 6579 89
imp 6580 89
imp 6263 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6261 6595
imp 6596 89
imp 6569 6597
imp 6598 89
imp 403 2733
imp 2731 6600
imp 2707 6601
imp 2671 6602
imp 6599 6603
all 6604
all 6605
all 6606
spec 6430 375 6509
spec 6607 127 6608
spec 6567 112 6609
spec 6535 17 6610
spec 6528 5 6611
mp 2761 6612 2201
mp 6075 6613 2201
mp 6074 6614 2201
mp 1796 6615 2201
mp 365 6616 2201
subst 5964 112 5962 6521 6617
* 5 5992
= 1 5963
* 5973 375
spec 6041 375 6042
* 1 337
= 5963 6623
refl 5961
law 6625
subst 6624 69 5973 6032 6626
subst 5964 6621 6619 6622 6627
subst 6620 5961 6619 6628 6626
* 375 5973
* 337 5975
= 6631 1
* 5 6005
* 337 112
* 17 6634
= 6635 70
= 5956 6623
spec 66 375 2201
spec 6637 17 6638
refl 6633
law 6640
subst 6636 6005 5992 6639 6641
* 5 375
* 6643 17
* 17 337
* 6645 1
* 17 5956
= 6646 6647
spec 5999 375 6000
spec 6648 17 6649
* 375 5
* 6651 17
* 337 17
* 6653 112
= 6654 6007
spec 6637 5 6638
refl 6652
law 6657
subst 6655 6651 6643 6656 6658
= 1 6654
* 6653 1
* 337 70
= 6661 6662
* 298 5
* 6664 1
* 298 59
= 6665 6666
all 6667
spec 86 375 2201
spec 6668 5 6669
spec 6663 17 6670
subst 6660 6652 6630 6671 6658
subst 6632 6652 6644 6659 6672
subst 6632 6644 6633 6650 6673
subst 6632 6633 6619 6642 6674
= 5959 5956
* 375 69
refl 6677
law 6678
subst 6676 69 5973 6032 6679
subst 5960 6630 6619 6675 6680
subst 5960 6619 5961 6629 6681
subst 5960 5961 5962 6618 6682
subst 5958 69 193 2201 6683
mp 5943 5955 6684
mp 5940 2201 6685
intro 6686
gen 6687
mp 5910 5939 6688
intro 6689
dne 6690
mp 5907 2201 6691
intro 6692
gen 6693
mp 2441 2442 6694
intro 6695
dne 6696
mp 5906 2201 6697
intro 6698
gen 6699
mp 5904 5905 6700
intro 6701
dne 6702
mp 4495 2201 6703
intro 6704
gen 6705
mp 5904 5905 6706
intro 6707
dne 6708
mp 37 2201 6709
intro 6710
gen 6711
mp 1769 4520 6712
intro 6713
dne 6714
mp 104 2201 6715
intro 6716
spec 5492 1 5493
mp 1765 6718 2201
mp 1869 6719 2201
subst 2245 1 0 6720 2247
subst 5250 0 1 6721 5496
mp 104 2201 6722
intro 6723
mp 4494 6717 6724
intro 6725
dne 6726
intro 6727
intro 6728
gen 6729
gen 6730
gen 6731
gen 6732
mp 1875 5902 6733
intro 6734
mp 1732 2201 2201
intro 6736
intro 6737
mp 1755 2201 6738
intro 6739
dne 6740
mp 1731 6741 2201
intro 6742
intro 6743
gen 6744
gen 6745
gen 6746
mp 1761 6735 6747
intro 6748
imp 1368 469
all 6750
imp 1726 6751
all 6752
imp 1341 469
all 6754
ind 1726
spec 1343 1 2201
mp 1341 6757 2201
subst 2245 1 51 6758 2247
spec 460 0 2201
subst 469 51 1 6759 6760
intro 6761
gen 6762
mp 6755 6756 6763
= 169 338
imp 6765 89
all 6766
imp 6767 89
imp 6768 292
all 6769
all 6770
* 1643 5
s 6772
= 374 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 112
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
imp 6786 89
imp 6771 6787
imp 6788 89
imp 6789 89
imp 252 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
= 5 527
imp 6799 89
imp 403 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6798 6805
spec 1412 5 2201
spec 6806 1 6807
mp 1368 6808 2201
subst 5140 5 1403 2201 5402
= 456 373
imp 6811 89
all 6812
imp 6813 89
= 456 335
imp 6815 89
all 6816
imp 6817 89
= 456 786
imp 6819 89
all 6820
imp 6821 89
imp 469 6822
imp 6818 6823
spec 476 168 2201
spec 6824 1 6825
spec 460 17 2201
mp 6814 6826 6827
imp 403 469
spec 6829 1 2201
mp 1402 6830 2201
mp 469 6828 6831
subst 469 1403 5 6810 6832
intro 6833
mp 1404 2201 2201
intro 6835
intro 6836
mp 1406 2201 6837
intro 6838
dne 6839
mp 1404 6834 6840
intro 6841
mp 1402 2201 2201
intro 6843
intro 6844
mp 1406 2201 6845
intro 6846
dne 6847
mp 1402 6842 6848
intro 6849
mp 1407 6850 2201
mp 465 2201 6851
intro 6852
gen 6853
mp 1409 6809 6854
intro 6855
dne 6856
intro 6857
gen 6858
intro 6859
gen 6860
mp 6753 6764 6861
mp 1727 6749 6862
intro 6863
imp 4673 3866
imp 4119 3879
imp 6866 89
imp 6867 89
imp 3808 6868
imp 6869 89
imp 6870 89
imp 4680 6871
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
imp 6882 89
all 6883
imp 6884 89
imp 4679 6885
imp 6886 89
imp 6865 6887
imp 6888 89
+ 112 17
= 6890 0
imp 4804 6891
+ 337 375
* 59 6893
= 6894 17
imp 6895 89
imp 403 6896
imp 6897 89
imp 6898 89
imp 4776 6899
imp 6900 89
imp 6901 89
imp 4190 6902
imp 6903 89
imp 6904 89
imp 4810 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 4809 6919
imp 6920 89
imp 6892 6921
imp 6922 89
imp 4928 3479
+ 298 337
* 59 6925
= 6926 17
imp 6927 89
imp 403 6928
imp 6929 89
imp 6930 89
imp 4900 6931
imp 6932 89
imp 6933 89
imp 4326 6934
imp 6935 89
imp 6936 89
imp 4934 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 4933 6951
imp 6952 89
imp 6924 6953
imp 6954 89
* 296 1
* 377 6956
* 6957 233
* 338 17
= 6958 6959
* 299 112
s 6961
+ 6962 1
= 6963 4400
imp 6964 89
all 6965
imp 6966 89
+ 4405 6961
= 17 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6967 6973
imp 6974 89
imp 6975 89
imp 4398 6976
imp 6977 89
imp 6978 89
imp 252 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
* 1043 127
s 6988
+ 6989 1
= 6990 1923
imp 6991 89
all 6992
imp 6993 89
+ 1928 6988
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 89
imp 1920 7003
imp 7004 89
imp 7005 89
imp 252 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
* 1511 234
s 7015
+ 7016 1
= 7017 1589
imp 7018 89
all 7019
imp 7020 89
+ 1594 7015
= 17 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7021 7027
imp 7028 89
imp 7029 89
imp 1586 7030
imp 7031 89
imp 7032 89
imp 252 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
+ 376 296
= 7042 338
+ 338 376
= 7044 299
* 1476 375
s 7046
+ 7047 1
= 7048 1660
imp 7049 89
all 7050
imp 7051 89
+ 1665 7046
= 17 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7052 7058
imp 7059 89
imp 7060 89
imp 1657 7061
imp 7062 89
imp 7063 89
imp 252 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
= 374 1923
imp 7073 89
all 7074
imp 7075 89
+ 1928 112
= 17 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7076 7082
imp 7083 89
imp 7084 89
imp 1920 7085
imp 7086 89
imp 7087 89
imp 252 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
* 6959 1
* 7097 1686
= 7098 6961
= 5027 299
imp 7100 89
all 7101
imp 7102 89
= 1686 0
imp 7103 7104
= 2520 1043
imp 7106 89
all 7107
imp 7108 89
+ 1476 112
= 7110 1157
= 336 4301
imp 7112 89
all 7113
imp 7114 89
+ 4306 127
= 17 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
imp 7123 89
imp 4298 7124
imp 7125 89
imp 7126 89
imp 252 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
+ 327 298
* 59 7136
= 7137 17
imp 7138 89
imp 403 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
imp 7144 89
imp 5072 7145
imp 7146 89
imp 7147 89
imp 7111 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7109 7162
imp 7163 89
imp 7105 7164
imp 7165 89
imp 7099 7166
imp 7096 7167
imp 7041 7168
imp 7072 7169
imp 7045 7170
+ 299 338
= 7172 1043
* 1157 337
s 7174
+ 7175 1
= 7176 3783
imp 7177 89
all 7178
imp 7179 89
+ 3788 7174
= 17 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7180 7186
imp 7187 89
imp 7188 89
imp 3780 7189
imp 7190 89
imp 7191 89
imp 252 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
= 374 1589
imp 7201 89
all 7202
imp 7203 89
+ 1594 112
= 17 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
imp 7212 89
imp 1586 7213
imp 7214 89
imp 7215 89
imp 252 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
= 3874 6988
+ 1587 1
= 7226 1043
imp 7227 89
all 7228
imp 7229 89
= 3873 0
imp 7230 7231
= 2658 1511
imp 7233 89
all 7234
imp 7235 89
+ 1157 112
= 7237 1120
= 169 3140
imp 7239 89
all 7240
imp 7241 89
imp 7242 292
all 7243
all 7244
s 2842
* 7246 5
s 7247
= 297 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 234
= 17 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
imp 7261 89
imp 7245 7262
imp 7263 89
imp 7264 89
imp 252 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
= 336 5047
imp 7274 89
all 7275
imp 7276 89
+ 5052 127
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 5044 7286
imp 7287 89
imp 7288 89
imp 252 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
+ 253 327
* 59 7298
= 7299 17
imp 7300 89
imp 403 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
imp 7306 89
imp 7273 7307
imp 7308 89
imp 7309 89
imp 7238 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7236 7324
imp 7325 89
imp 7232 7326
imp 7327 89
imp 7225 7328
imp 7224 7329
imp 4119 7330
imp 7200 7331
imp 7173 7332
all 7333
+ 1043 299
= 7335 1511
= 374 1660
imp 7337 89
all 7338
imp 7339 89
+ 1665 112
= 17 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7340 7346
imp 7347 89
imp 7348 89
imp 1657 7349
imp 7350 89
imp 7351 89
imp 252 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
+ 1658 1
= 7361 1511
imp 7362 89
all 7363
imp 7364 89
= 6893 0
imp 7365 7366
= 2820 1476
imp 7368 89
all 7369
imp 7370 89
+ 1120 112
= 7372 2542
= 169 3243
imp 7374 89
all 7375
imp 7376 89
imp 7377 292
all 7378
all 7379
s 3029
* 7381 5
s 7382
= 297 7383
imp 7384 89
all 7385
imp 7386 89
* 1 7383
+ 7388 234
= 17 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7387 7394
imp 7395 89
imp 7396 89
imp 7380 7397
imp 7398 89
imp 7399 89
imp 252 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
= 336 7248
imp 7409 89
all 7410
imp 7411 89
+ 7253 127
= 17 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7412 7418
imp 7419 89
imp 7420 89
imp 7245 7421
imp 7422 89
imp 7423 89
imp 252 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
+ 1035 253
* 59 7433
= 7434 17
imp 7435 89
imp 403 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7441 89
imp 7408 7442
imp 7443 89
imp 7444 89
imp 7373 7445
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
imp 7371 7459
imp 7460 89
imp 7367 7461
imp 7462 89
imp 6895 7463
imp 7360 7464
imp 4776 7465
imp 4190 7466
imp 7336 7467
all 7468
all 7469
+ 3781 1
= 7471 1476
imp 7472 89
all 7473
imp 7474 89
= 6925 0
imp 7475 7476
= 3007 1157
imp 7478 89
all 7479
imp 7480 89
+ 2542 112
= 7482 2680
= 169 6347
imp 7484 89
all 7485
imp 7486 89
imp 7487 292
all 7488
all 7489
s 3140
* 7491 5
s 7492
= 297 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 234
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7506 89
imp 7490 7507
imp 7508 89
imp 7509 89
imp 252 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
= 336 7383
imp 7519 89
all 7520
imp 7521 89
+ 7388 127
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7522 7528
imp 7529 89
imp 7530 89
imp 7380 7531
imp 7532 89
imp 7533 89
imp 252 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
+ 1156 1035
* 59 7543
= 7544 17
imp 7545 89
imp 403 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
imp 7551 89
imp 7518 7552
imp 7553 89
imp 7554 89
imp 7483 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7481 7569
imp 7570 89
imp 7477 7571
imp 7572 89
imp 6927 7573
imp 403 7574
imp 4900 7575
imp 4326 7576
imp 4934 7577
all 7578
all 7579
all 7580
+ 4163 1
= 7582 1157
imp 7583 89
all 7584
imp 7585 89
imp 7586 1102
= 3119 1120
imp 7588 89
all 7589
imp 7590 89
+ 2680 112
= 7592 2842
= 169 6450
imp 7594 89
all 7595
imp 7596 89
imp 7597 292
all 7598
all 7599
s 3243
* 7601 5
s 7602
= 297 7603
imp 7604 89
all 7605
imp 7606 89
* 1 7603
+ 7608 234
= 17 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7607 7614
imp 7615 89
imp 7616 89
imp 7600 7617
imp 7618 89
imp 7619 89
imp 252 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
= 336 7493
imp 7629 89
all 7630
imp 7631 89
+ 7498 127
= 17 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 89
imp 7490 7641
imp 7642 89
imp 7643 89
imp 252 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 1190
imp 7653 89
imp 7654 89
imp 7628 7655
imp 7656 89
imp 7657 89
imp 7593 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7591 7672
imp 7673 89
imp 7587 7674
imp 7675 89
imp 1096 7676
imp 403 7677
imp 7135 7678
imp 5072 7679
imp 7111 7680
all 7681
all 7682
all 7683
all 7684
= 1033 1120
+ 4299 1
= 7687 375
imp 7688 89
all 7689
imp 7690 89
imp 7691 1102
= 1104 2542
imp 7693 89
all 7694
imp 7695 89
= 1109 3029
s 6339
= 169 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 292
all 7703
all 7704
s 6347
* 7706 5
s 7707
= 297 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 234
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
imp 7721 89
imp 7705 7722
imp 7723 89
imp 7724 89
imp 252 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 1193
imp 7734 89
imp 7735 89
imp 7697 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7696 7750
imp 7751 89
imp 7692 7752
imp 7753 89
imp 1096 7754
imp 403 7755
imp 1094 7756
imp 7273 7757
imp 7686 7758
all 7759
all 7760
all 7761
all 7762
all 7763
spec 1225 338 2201
spec 7764 376 7765
spec 7685 233 7766
spec 7581 296 7767
spec 7470 6959 7768
spec 7334 377 7769
spec 7171 6956 7770
= 7044 1
+ 376 234
s 7773
+ 338 375
s 7775
= 7776 193
refl 7774
law 7778
subst 7777 7773 337 2201 7779
+ 234 375
+ 51 7781
+ 51 7782
= 1 7776
= 7776 1
+ 7782 51
+ 375 337
+ 51 7787
+ 7788 51
= 7789 1
+ 7781 51
+ 51 7791
+ 7787 51
+ 51 7793
= 7794 456
= 7793 1
+ 51 375
+ 234 7797
+ 375 456
+ 51 1104
= 7799 7800
+ 337 8
+ 5 2527
= 7802 7803
all 7804
spec 34 234 2201
spec 7805 51 7806
spec 7801 375 7807
+ 375 51
+ 234 7809
+ 337 51
+ 375 7811
= 7812 1104
+ 1 337
= 2527 7814
spec 15 375 2201
spec 7815 51 7816
refl 7810
law 7818
subst 7813 7809 7797 7817 7819
+ 7787 1
+ 375 2527
= 7821 7822
+ 337 5
+ 7824 1
= 7825 7802
all 7826
spec 23 234 2201
spec 7827 375 7828
spec 7823 51 7829
subst 7796 7810 7798 7820 7830
subst 7796 7798 7782 7808 7831
refl 7792
law 7833
subst 7795 7791 7782 7832 7834
+ 7788 1
+ 51 7821
= 7836 7837
+ 2372 1
+ 51 8
= 7839 7840
all 7841
spec 23 51 2201
spec 7842 7781 7843
spec 7838 51 7844
subst 7790 7792 7783 7835 7845
s 7782
= 1 7789
+ 7782 0
s 7849
+ 7788 0
s 7851
= 7852 193
add0 7782
law 7854
refl 7850
law 7856
subst 7853 7849 7782 7855 7857
addS 7782 0
law 7859
subst 7790 7850 7847 7858 7860
refl 7786
law 7862
subst 7848 7786 7847 7861 7863
= 7775 1
+ 7797 234
+ 51 337
+ 7867 375
= 7868 1
+ 51 3873
+ 51 6893
= 7871 456
spec 7815 234 7816
refl 7870
law 7874
subst 7872 3873 7781 7873 7875
+ 7867 1
+ 51 2527
= 7877 7878
spec 7842 375 7843
spec 7879 234 7880
subst 7869 7870 7782 7876 7881
+ 1 375
= 7775 7883
= 338 1
= 1 7811
= 7811 1
+ 375 0
s 7888
+ 337 0
s 7890
= 7891 193
add0 375
law 7893
refl 7889
law 7895
subst 7892 7888 375 7894 7896
addS 375 0
law 7898
subst 7887 7889 376 7897 7899
refl 7809
law 7901
subst 7886 7809 376 7900 7902
subst 7885 7809 7797 7817 7903
refl 7773
law 7905
subst 7884 376 7797 7904 7906
subst 7865 7866 7782 7882 7907
subst 7777 7773 7782 7908 7779
subst 7785 7847 7786 7864 7909
subst 7785 7786 7783 7846 7910
subst 7784 7774 7783 7911 7779
+ 51 234
+ 7797 7913
+ 7867 7797
= 7915 1
+ 375 7913
+ 51 7917
+ 337 7797
+ 51 7919
= 7920 456
= 7919 1
+ 337 456
= 7923 7878
+ 298 8
+ 5 2665
= 7925 7926
all 7927
spec 34 375 2201
spec 7928 51 7929
spec 7924 234 7930
subst 7922 7870 7782 7876 7931
refl 7918
law 7933
subst 7921 7917 7782 7932 7934
spec 7879 7913 7880
subst 7916 7918 7783 7935 7936
+ 7797 296
+ 7867 376
= 7939 7877
= 376 1
+ 234 51
= 1104 7883
spec 15 234 2201
spec 7943 51 7944
= 1 7809
= 7809 1
+ 234 0
s 7948
= 7889 193
add0 234
law 7951
refl 7949
law 7953
subst 7950 7948 234 7952 7954
addS 234 0
law 7956
subst 7947 7949 296 7955 7957
refl 7942
law 7959
subst 7946 7942 296 7958 7960
subst 7941 7942 7913 7945 7961
refl 7938
law 7963
subst 7940 296 7913 7962 7964
+ 1 376
= 7044 7966
refl 7042
law 7968
subst 7967 376 7797 7904 7969
subst 7772 7938 7914 7965 7970
subst 7772 7914 7783 7937 7971
subst 7772 7783 7774 7912 7972
subst 7772 7774 338 7780 7973
mp 7043 7771 7974
= 374 1478
imp 7976 89
all 7977
imp 7978 89
+ 1483 112
= 17 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7979 7985
imp 7986 89
imp 7987 89
imp 1475 7988
imp 7989 89
imp 7990 89
imp 252 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
* 1476 112
s 8000
+ 8001 1
= 8002 1660
imp 8003 89
all 8004
imp 8005 89
+ 1665 8000
= 17 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8006 8012
imp 8013 89
imp 8014 89
imp 1657 8015
imp 8016 89
imp 8017 89
imp 252 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 7999 8026
spec 1027 337 2201
spec 8027 17 8028
mp 1796 8029 2201
mp 7041 7975 8030
* 1511 112
s 8032
+ 8033 1
= 8034 1589
imp 8035 89
all 8036
imp 8037 89
+ 1594 8032
= 17 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8038 8044
imp 8045 89
imp 8046 89
imp 1586 8047
imp 8048 89
imp 8049 89
imp 252 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 2485 8058
spec 1027 375 2201
spec 8059 5 8060
mp 1820 8061 2201
mp 7014 8031 8062
* 1043 112
s 8064
+ 8065 1
= 8066 1923
imp 8067 89
all 8068
imp 8069 89
+ 1928 8064
= 17 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8070 8076
imp 8077 89
imp 8078 89
imp 1920 8079
imp 8080 89
imp 8081 89
imp 252 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 2997 8090
spec 1027 234 2201
spec 8091 1 8092
mp 2811 8093 2201
mp 6987 8063 8094
* 6959 377
* 8096 1686
= 8097 1
* 5 6956
* 8099 127
* 376 8100
* 377 1
* 8102 112
* 296 8103
+ 8101 8104
* 17 377
* 8106 234
* 338 8107
* 6959 5
* 8109 127
* 376 8110
+ 8108 8111
= 8112 1
* 376 17
* 296 17
+ 8114 8115
* 338 112
* 376 112
+ 8117 8118
* 193 112
= 8119 8120
= 1 298
= 1 7775
subst 8123 7773 337 2201 7906
refl 337
law 8125
subst 8122 337 7773 8124 8126
= 8119 1
+ 5968 5992
+ 17 8129
+ 17 8130
* 7774 17
* 7776 112
= 1 8133
= 8133 1
* 7783 17
+ 51 7788
* 8137 112
= 8138 1
* 7782 17
+ 2353 8140
* 51 112
* 7788 112
+ 8142 8143
= 8144 1
+ 17 8140
+ 112 8143
= 8147 113
= 8143 1
* 7781 17
+ 2353 8150
* 7787 112
+ 8142 8152
= 8153 1
+ 17 8150
+ 112 8152
= 8156 113
= 8152 1
+ 5978 6005
+ 5980 6634
= 8160 1
+ 5968 6005
* 112 375
+ 8163 6634
+ 8163 1
= 8164 8165
refl 8162
law 8167
subst 8166 6005 5992 6639 8168
+ 1 6634
= 8160 8170
refl 8159
law 8172
subst 8171 5978 5968 5986 8173
subst 8161 8162 8129 8169 8174
* 7787 1
+ 5957 5956
= 8176 8177
* 7824 1
+ 5956 59
= 8179 8180
all 8181
spec 80 234 2201
spec 8182 375 8183
spec 8178 17 8184
subst 8158 8159 8129 8175 8185
refl 8155
law 8187
subst 8157 8150 8129 8186 8188
+ 1 8152
= 8153 8190
spec 56 17 2201
refl 8151
law 8193
subst 8191 2353 17 8192 8194
subst 8154 8155 8130 8189 8195
* 7788 1
+ 55 8176
= 8197 8198
spec 2376 7781 2377
spec 8199 17 8200
subst 8149 8151 8130 8196 8201
refl 8146
law 8203
subst 8148 8140 8130 8202 8204
+ 1 8143
= 8144 8206
refl 8141
law 8208
subst 8207 2353 17 8192 8209
subst 8145 8146 8131 8205 8210
* 8137 1
+ 55 8197
= 8212 8213
spec 2376 7782 2377
spec 8214 17 8215
subst 8139 8141 8131 8211 8216
= 8133 6007
refl 8132
law 8219
subst 8218 7774 7783 7911 8220
subst 8135 8136 8131 8217 8221
subst 8134 8132 8131 8222 8220
+ 17 5992
+ 17 5968
+ 8224 8225
* 112 337
+ 112 8227
+ 112 8163
+ 8228 8229
= 8230 1
+ 5992 8225
+ 17 8232
+ 8227 8229
+ 112 8234
= 8235 113
= 8234 1
+ 5992 5968
+ 17 8238
+ 8227 8163
+ 112 8240
= 8241 113
+ 8227 1
+ 1 8227
= 8243 8244
spec 15 5992 2201
spec 8245 5968 8246
refl 8239
law 8248
subst 8242 8238 8129 8247 8249
+ 8227 113
+ 112 8243
= 8251 8252
* 127 298
+ 8254 8
+ 8254 1
+ 5 8256
= 8255 8257
all 8258
spec 34 5992 2201
spec 8259 17 8260
spec 8253 5968 8261
subst 8237 8239 8130 8250 8262
refl 8233
law 8264
subst 8236 8232 8130 8263 8265
+ 8228 1
= 8267 8252
+ 127 5
+ 8269 1
+ 127 8
= 8270 8271
all 8272
spec 23 17 2201
spec 8273 5992 8274
spec 8268 8225 8275
subst 8231 8233 8131 8266 8276
+ 8224 8115
+ 8228 8118
= 8279 8267
= 8118 1
* 7913 17
* 7797 112
= 8283 1
+ 2353 5978
+ 8142 5980
= 8286 1
+ 17 5978
+ 112 5980
= 8289 113
refl 8288
law 8291
subst 8290 5978 5968 5986 8292
+ 1 5980
= 8286 8294
refl 8285
law 8296
subst 8295 2353 17 8192 8297
subst 8287 8288 8225 8293 8298
* 7797 1
+ 55 5957
= 8300 8301
spec 2376 234 2377
spec 8302 17 8303
subst 8284 8285 8225 8299 8304
= 8118 6007
refl 8115
law 8307
subst 8306 296 7913 7962 8308
subst 8281 8282 8225 8305 8309
refl 8278
law 8311
subst 8280 8115 8225 8310 8312
+ 1 8118
= 8119 8314
= 8117 1
* 7797 17
* 7867 112
= 8318 1
+ 2353 6005
+ 8142 6634
= 8321 1
+ 17 6005
+ 112 6634
= 8324 113
refl 8323
law 8326
subst 8325 6005 5992 6639 8327
= 8321 8170
refl 8320
law 8330
subst 8329 2353 17 8192 8331
subst 8322 8323 8224 8328 8332
* 7867 1
+ 55 5956
= 8334 8335
spec 2376 375 2377
spec 8336 17 8337
subst 8319 8320 8224 8333 8338
= 8117 6007
refl 8114
law 8341
subst 8340 376 7797 7904 8342
subst 8316 8317 8224 8339 8343
refl 8116
law 8345
subst 8315 8114 8224 8344 8346
subst 8128 8278 8226 8313 8347
subst 8128 8226 8131 8277 8348
subst 8128 8131 8132 8223 8349
subst 8121 7773 337 8127 8350
* 338 1
+ 8352 8111
= 8353 8119
= 1 8107
+ 375 296
= 8356 337
imp 2524 1102
imp 2569 5799
imp 8359 89
imp 8360 89
imp 2533 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 2531 8375
imp 8376 89
imp 8358 8377
imp 8378 89
+ 337 376
= 8380 298
imp 7096 2652
imp 1796 8382
imp 6074 8383
imp 8381 8384
imp 6100 8385
+ 298 338
= 8387 327
imp 7224 2813
imp 2973 8389
imp 6151 8390
imp 8388 8391
imp 6125 8392
all 8393
+ 327 299
= 8395 253
imp 7360 2999
imp 1184 8397
imp 1147 8398
imp 8396 8399
imp 6183 8400
all 8401
all 8402
imp 2593 3111
imp 2569 8404
imp 2533 8405
imp 6241 8406
all 8407
all 8408
all 8409
imp 6254 1102
imp 6287 1190
imp 8412 89
imp 8413 89
imp 3270 8414
imp 8415 89
imp 8416 89
imp 6263 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 6261 8431
imp 8432 89
imp 8411 8433
imp 8434 89
imp 2731 1443
imp 2707 8436
imp 2671 8437
imp 8435 8438
all 8439
all 8440
all 8441
all 8442
= 6326 375
imp 8444 89
all 8445
imp 8446 89
imp 8447 1102
= 1104 1148
imp 8449 89
all 8450
imp 8451 89
= 1109 2672
imp 6374 1193
imp 8454 89
imp 8455 89
imp 8453 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8452 8470
imp 8471 89
imp 8448 8472
imp 8473 89
= 1033 1119
imp 2869 1444
imp 8475 8476
imp 8474 8477
all 8478
all 8479
all 8480
all 8481
all 8482
spec 1453 337 2201
spec 8483 375 8484
spec 8443 127 8485
spec 8410 296 8486
spec 8403 17 8487
spec 8394 5 8488
spec 8386 6956 8489
mp 8379 8490 2201
= 8380 1
subst 8123 7773 7782 7908 7906
= 8380 2527
refl 8356
law 8495
subst 8494 296 7913 7962 8496
subst 8492 7917 7782 7932 8497
subst 8492 7782 7773 8493 8498
subst 8492 7773 337 2201 8499
mp 8357 8491 8500
mp 1796 8501 2201
mp 1820 8502 2201
mp 6987 8503 8094
refl 8100
law 8505
subst 8355 8100 17 8504 8506
* 376 1
+ 8117 8508
= 8509 8119
= 1 8110
= 7773 337
imp 4869 4604
imp 4900 4614
imp 8514 89
imp 8515 89
imp 2569 8516
imp 8517 89
imp 8518 89
imp 4876 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 4874 8533
imp 8534 89
imp 8513 8535
imp 8536 89
= 2658 299
imp 8538 89
all 8539
imp 8540 89
imp 8541 1102
= 2520 327
imp 8543 89
all 8544
imp 8545 89
= 7110 1156
imp 7135 1190
imp 8548 89
imp 8549 89
imp 2707 8550
imp 8551 89
imp 8552 89
imp 8547 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8546 8567
imp 8568 89
imp 8542 8569
imp 8570 89
= 7775 298
* 7097 127
= 8573 112
imp 2997 8574
imp 7041 8575
imp 6074 8576
imp 8572 8577
imp 8571 8578
= 2820 1043
imp 8580 89
all 8581
imp 8582 89
imp 8583 2525
= 2658 253
imp 8585 89
all 8586
imp 8587 89
= 7237 1119
imp 7297 2599
imp 8590 89
imp 8591 89
imp 2869 8592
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
+ 299 337
= 8614 327
= 1539 127
imp 2485 8616
imp 4119 8617
imp 6151 8618
imp 8615 8619
imp 8613 8620
all 8621
= 3007 1511
imp 8623 89
all 8624
imp 8625 89
imp 8626 2663
= 2820 1035
imp 8628 89
all 8629
imp 8630 89
= 7372 1148
imp 7432 2737
imp 8633 89
imp 8634 89
imp 3056 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8631 8652
imp 8653 89
imp 8627 8654
imp 8655 89
+ 1043 298
= 8657 253
imp 7999 3949
imp 4776 8659
imp 1147 8660
imp 8658 8661
imp 8656 8662
all 8663
all 8664
= 3119 1476
imp 8666 89
all 8667
imp 8668 89
imp 8669 2825
= 3007 1156
imp 8671 89
all 8672
imp 8673 89
= 7482 1111
imp 7542 2899
imp 8676 89
imp 8677 89
imp 3167 8678
imp 8679 89
imp 8680 89
imp 8675 8681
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
imp 8692 89
all 8693
imp 8694 89
imp 8674 8695
imp 8696 89
imp 8670 8697
imp 8698 89
imp 403 2999
imp 4900 8700
imp 2569 8701
imp 4876 8702
imp 8699 8703
all 8704
all 8705
all 8706
= 3224 1157
imp 8708 89
all 8709
imp 8710 89
imp 8711 1102
= 3119 1119
imp 8713 89
all 8714
imp 8715 89
= 7592 2534
imp 3270 7655
imp 8718 89
imp 8719 89
imp 8717 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8716 8734
imp 8735 89
imp 8712 8736
imp 8737 89
imp 7135 1443
imp 2707 8739
imp 8547 8740
imp 8738 8741
all 8742
all 8743
all 8744
all 8745
spec 8483 376 8484
spec 8746 112 8747
spec 8707 234 8748
spec 8665 17 8749
spec 8622 377 8750
spec 8579 1 8751
mp 8537 8752 2201
mp 8512 8753 2201
mp 1796 8754 2201
mp 7014 8755 8062
mp 2811 8756 2201
refl 8103
law 8758
subst 8511 8103 17 8757 8759
subst 8510 17 8103 8760 8346
subst 8354 17 8100 8507 8761
subst 8113 8116 6959 8351 8762
* 5 112
* 1 8764
* 112 234
* 5 8766
* 1 8767
* 234 375
* 112 8769
* 5 8770
* 1 8771
* 5 8163
* 1 8773
* 5 127
* 1 8775
* 127 234
* 5 8777
* 1 8778
* 127 8769
* 5 8780
* 1 8781
* 127 375
* 5 8783
* 1 8784
+ 8782 8785
+ 8779 8786
+ 8776 8787
+ 8774 8788
+ 8772 8789
+ 8768 8790
+ 8765 8791
= 1 8112
+ 8772 8774
+ 8768 8794
+ 8765 8795
+ 8788 8796
* 17 8769
* 5 8798
* 375 337
* 234 8800
* 17 8801
* 5 8802
* 234 337
* 17 8804
* 5 8805
+ 8803 8806
+ 8799 8807
+ 5969 8808
* 17 127
* 5 8810
* 17 8783
* 5 8812
* 127 8800
* 17 8814
* 5 8815
* 127 337
* 17 8817
* 5 8818
+ 8816 8819
+ 8813 8820
+ 8811 8821
+ 8809 8822
= 8823 1
+ 8774 8787
+ 8772 8825
+ 8768 8826
+ 8765 8827
+ 8776 8828
+ 8819 8808
+ 8816 8830
+ 8813 8831
+ 8811 8832
+ 5969 8833
= 8834 1
+ 8776 8827
+ 8765 8836
+ 5969 8832
+ 8811 8838
+ 8811 1
= 8839 8840
= 8838 1
+ 8776 8826
+ 8768 8843
+ 5969 8831
+ 8813 8845
+ 8813 1
= 8846 8847
= 8845 1
+ 8776 8825
+ 8772 8850
+ 5969 8830
+ 8816 8852
+ 8816 1
= 8853 8854
+ 8819 1
+ 5969 8856
+ 5969 1
+ 8819 8858
= 8857 8859
* 17 8163
+ 8861 8
+ 8861 1
+ 5 8863
= 8862 8864
all 8865
spec 34 8776 2201
spec 8866 8774 8867
spec 8860 8787 8868
refl 8851
law 8870
subst 8855 8850 8789 8869 8871
+ 5969 8854
+ 8816 8858
= 8873 8874
spec 8866 8772 8867
spec 8875 8825 8876
subst 8849 8851 8790 8872 8877
refl 8844
law 8879
subst 8848 8843 8790 8878 8880
+ 5969 8847
+ 8813 8858
= 8882 8883
spec 8866 8768 8867
spec 8884 8826 8885
subst 8842 8844 8791 8881 8886
refl 8837
law 8888
subst 8841 8836 8791 8887 8889
+ 5969 8840
+ 8811 8858
= 8891 8892
spec 8866 8765 8867
spec 8893 8827 8894
subst 8835 8837 8792 8890 8895
+ 8787 8796
+ 8776 8897
+ 8808 8822
+ 5969 8899
= 8900 8858
= 8899 1
+ 8774 8786
+ 8772 8903
+ 8768 8904
+ 8765 8905
+ 8779 8906
+ 8819 8807
+ 8816 8908
+ 8813 8909
+ 8811 8910
+ 8799 8911
= 8912 1
+ 8779 8905
+ 8765 8914
+ 8799 8910
+ 8811 8916
= 8917 8840
= 8916 1
+ 8779 8904
+ 8768 8920
+ 8799 8909
+ 8813 8922
= 8923 8847
= 8922 1
+ 8779 8903
+ 8772 8926
+ 8799 8908
+ 8816 8928
= 8929 8854
+ 8799 8856
+ 8799 1
+ 8819 8932
= 8931 8933
* 112 8800
* 17 8935
+ 8936 8
+ 8936 1
+ 5 8938
= 8937 8939
all 8940
spec 34 8779 2201
spec 8941 8774 8942
spec 8934 8786 8943
refl 8927
law 8945
subst 8930 8926 8825 8944 8946
+ 8799 8854
+ 8816 8932
= 8948 8949
spec 8941 8772 8942
spec 8950 8903 8951
subst 8925 8927 8826 8947 8952
refl 8921
law 8954
subst 8924 8920 8826 8953 8955
+ 8799 8847
+ 8813 8932
= 8957 8958
spec 8941 8768 8942
spec 8959 8904 8960
subst 8919 8921 8827 8956 8961
refl 8915
law 8963
subst 8918 8914 8827 8962 8964
+ 8799 8840
+ 8811 8932
= 8966 8967
spec 8941 8765 8942
spec 8968 8905 8969
subst 8913 8915 8828 8965 8970
+ 8786 8796
+ 8779 8972
+ 8807 8822
+ 8799 8974
= 8975 8932
= 8974 1
+ 8774 8785
+ 8772 8978
+ 8768 8979
+ 8765 8980
+ 8782 8981
+ 8819 8806
+ 8816 8983
+ 8813 8984
+ 8811 8985
+ 8803 8986
= 8987 1
+ 8782 8980
+ 8765 8989
+ 8803 8985
+ 8811 8991
= 8992 8840
= 8991 1
+ 8782 8979
+ 8768 8995
+ 8803 8984
+ 8813 8997
= 8998 8847
= 8997 1
+ 8782 8978
+ 8772 9001
+ 8803 8983
+ 8816 9003
= 9004 8854
+ 8803 8856
+ 8803 1
+ 8819 9007
= 9006 9008
* 337 298
* 375 9010
* 112 9011
* 17 9012
+ 9013 8
+ 9013 1
+ 5 9015
= 9014 9016
all 9017
spec 34 8782 2201
spec 9018 8774 9019
spec 9009 8785 9020
refl 9002
law 9022
subst 9005 9001 8903 9021 9023
+ 8803 8854
+ 8816 9007
= 9025 9026
spec 9018 8772 9019
spec 9027 8978 9028
subst 9000 9002 8904 9024 9029
refl 8996
law 9031
subst 8999 8995 8904 9030 9032
+ 8803 8847
+ 8813 9007
= 9034 9035
spec 9018 8768 9019
spec 9036 8979 9037
subst 8994 8996 8905 9033 9038
refl 8990
law 9040
subst 8993 8989 8905 9039 9041
+ 8803 8840
+ 8811 9007
= 9043 9044
spec 9018 8765 9019
spec 9045 8980 9046
subst 8988 8990 8906 9042 9047
+ 8785 8796
+ 8782 9049
+ 8806 8822
+ 8803 9051
= 9052 9007
= 9051 1
+ 8785 8795
+ 8765 9055
+ 8806 8821
+ 8811 9057
= 9058 8840
= 9057 1
+ 8785 8794
+ 8768 9061
+ 8806 8820
+ 8813 9063
= 9064 8847
= 9063 1
+ 8785 8774
+ 8772 9067
+ 8806 8819
+ 8816 9069
= 9070 8854
+ 8806 1
+ 1 8806
= 9072 9073
spec 15 8785 2201
spec 9074 8774 9075
refl 9068
law 9077
subst 9071 9067 8978 9076 9078
+ 8806 8854
+ 8816 9072
= 9080 9081
* 375 298
* 112 9083
* 17 9084
+ 9085 8
+ 9085 1
+ 5 9087
= 9086 9088
all 9089
spec 34 8785 2201
spec 9090 8772 9091
spec 9082 8774 9092
subst 9066 9068 8979 9079 9093
refl 9062
law 9095
subst 9065 9061 8979 9094 9096
+ 8806 8847
+ 8813 9072
= 9098 9099
spec 9090 8768 9091
spec 9100 8794 9101
subst 9060 9062 8980 9097 9102
refl 9056
law 9104
subst 9059 9055 8980 9103 9105
+ 8806 8840
+ 8811 9072
= 9107 9108
spec 9090 8765 9091
spec 9109 8795 9110
subst 9054 9056 8981 9106 9111
refl 9050
law 9113
subst 9053 9049 8981 9112 9114
+ 8807 1
+ 8803 9072
= 9116 9117
+ 9013 5
+ 9119 1
= 9120 9014
all 9121
spec 23 8782 2201
spec 9122 8785 9123
spec 9118 8796 9124
subst 8977 9050 8982 9115 9125
subst 8977 8982 8906 9048 9126
refl 8973
law 9128
subst 8976 8972 8906 9127 9129
+ 8808 1
+ 8799 9116
= 9131 9132
+ 8936 5
+ 9134 1
= 9135 8937
all 9136
spec 23 8779 2201
spec 9137 8786 9138
spec 9133 8796 9139
subst 8902 8973 8907 9130 9140
subst 8902 8907 8828 8971 9141
refl 8898
law 9143
subst 8901 8897 8828 9142 9144
+ 8809 1
+ 5969 9131
= 9146 9147
+ 8861 5
+ 9149 1
= 9150 8862
all 9151
spec 23 8776 2201
spec 9152 8787 9153
spec 9148 8796 9154
subst 8824 8898 8829 9145 9155
subst 8824 8829 8792 8896 9156
+ 8788 8104
+ 8809 8111
= 9159 9146
= 8111 1
+ 8765 8774
* 7913 9162
+ 8811 8819
* 7797 9164
= 9165 1
+ 8768 8772
+ 9162 9167
+ 8813 8816
+ 9164 9169
= 9170 1
+ 8774 9167
+ 8765 9172
+ 8819 9169
+ 8811 9174
= 9175 8840
= 9174 1
+ 8774 8772
+ 8768 9178
+ 8819 8816
+ 8813 9180
= 9181 8847
+ 1 8819
= 8856 9183
spec 15 8774 2201
spec 9184 8772 9185
refl 9179
law 9187
subst 9182 9178 8794 9186 9188
+ 8819 8847
+ 8813 8856
= 9190 9191
* 234 298
* 112 9193
* 17 9194
+ 9195 8
+ 9195 1
+ 5 9197
= 9196 9198
all 9199
spec 34 8774 2201
spec 9200 8768 9201
spec 9192 8772 9202
subst 9177 9179 8795 9189 9203
refl 9173
law 9205
subst 9176 9172 8795 9204 9206
+ 9164 1
+ 8811 8856
= 9208 9209
* 17 8766
+ 9211 5
+ 9212 1
+ 9211 8
= 9213 9214
all 9215
spec 23 8765 2201
spec 9216 8774 9217
spec 9210 9167 9218
subst 9171 9173 8796 9207 9219
* 51 9162
* 234 9162
+ 9221 9222
* 51 9164
* 375 9164
+ 9224 9225
= 9226 1
+ 9162 9222
+ 9164 9225
= 9229 9208
= 9225 1
* 234 8765
* 234 8774
+ 9232 9233
* 375 8811
* 375 8819
+ 9235 9236
= 9237 1
+ 8768 9233
+ 8813 9236
= 9240 8847
= 9236 1
* 234 8773
* 1 9243
* 375 8818
* 5 9245
= 9246 59
= 9245 1
* 234 8163
* 5 9249
* 375 8817
* 17 9251
= 9252 70
= 9251 1
* 8766 375
* 8783 1
* 127 5957
= 9256 9257
* 6003 1
* 234 59
= 9259 9260
all 9261
spec 86 112 2201
spec 9262 234 9263
spec 9258 375 9264
* 234 112
* 9266 375
* 375 127
* 9268 337
= 9269 6623
spec 5984 112 5985
refl 9267
law 9272
subst 9270 9266 8766 9271 9273
= 1 9269
* 9268 1
* 127 1
* 375 9277
= 9276 9278
spec 6021 112 6022
spec 9279 375 9280
subst 9275 9267 9249 9281 9273
subst 9254 9267 9255 9274 9282
subst 9254 9255 8770 9265 9283
refl 9250
law 9285
subst 9253 9249 8770 9284 9286
* 5990 8163
spec 5995 8163 6001
* 6003 8163
* 6005 8817
* 1 8817
= 9291 9292
refl 9290
law 9294
subst 9293 6003 5990 6009 9295
= 1 9291
spec 6016 8163 6023
subst 9297 9290 9243 9298 9295
subst 9248 9290 9288 9296 9299
subst 9248 9288 9250 9289 9300
subst 9248 9250 8771 9287 9301
refl 9244
law 9303
subst 9247 9243 8771 9302 9304
* 1 234
* 9306 8773
* 6643 1
* 5 5957
= 9308 9309
spec 86 1 2201
spec 85 234 9311
spec 9310 8773 9312
* 234 1
* 9314 8773
* 6651 8818
* 1 8818
= 9316 9317
spec 5984 1 5985
refl 9315
law 9320
subst 9318 9314 9306 9319 9321
= 1 9316
* 6651 1
* 375 59
= 9324 9325
spec 6021 1 6022
spec 9326 8773 9327
subst 9323 9315 9233 9328 9321
subst 9242 9315 9307 9322 9329
subst 9242 9307 9244 9313 9330
subst 9242 9244 8772 9305 9331
refl 9239
law 9333
subst 9241 9233 8772 9332 9334
+ 1 9236
= 9237 9336
= 9235 1
* 234 8764
* 1 9339
* 375 8810
* 5 9341
= 9342 59
= 9341 1
* 5 9266
* 17 9268
= 9346 70
refl 9345
law 9348
subst 9347 9266 8766 9271 9349
* 5990 112
spec 5995 112 6001
* 6003 112
* 6005 127
* 1 127
= 9354 9355
refl 9353
law 9357
subst 9356 6003 5990 6009 9358
= 1 9354
spec 6016 112 6023
subst 9360 9353 9339 9361 9358
subst 9344 9353 9351 9359 9362
subst 9344 9351 9345 9352 9363
subst 9344 9345 8767 9350 9364
refl 9340
law 9366
subst 9343 9339 8767 9365 9367
* 9306 8764
spec 9310 8764 9312
* 9314 8764
* 6651 8810
* 1 8810
= 9372 9373
refl 9371
law 9375
subst 9374 9314 9306 9319 9376
= 1 9372
spec 9326 8764 9327
subst 9378 9371 9232 9379 9376
subst 9338 9371 9369 9377 9380
subst 9338 9369 9340 9370 9381
subst 9338 9340 8768 9368 9382
refl 9234
law 9384
subst 9337 9232 8768 9383 9385
subst 9238 9239 9167 9335 9386
* 375 8840
+ 9235 5957
= 9388 9389
* 337 8
+ 6017 5956
= 9391 9392
all 9393
spec 74 234 2201
spec 9394 8765 9395
spec 9390 8774 9396
subst 9231 9234 9167 9387 9397
refl 9228
law 9399
subst 9230 9222 9167 9398 9400
+ 1 9225
= 9226 9402
= 9224 1
* 51 8765
* 51 8774
+ 9405 9406
* 51 8811
* 51 8819
+ 9408 9409
= 9410 1
+ 8765 9406
+ 8811 9409
= 9413 8840
spec 56 8774 2201
refl 9412
law 9416
subst 9414 9406 8774 9415 9417
+ 1 9409
= 9410 9419
spec 56 8765 2201
refl 9407
law 9422
subst 9420 9405 8765 9421 9423
subst 9411 9412 9162 9418 9424
* 51 8840
+ 9408 55
= 9426 9427
* 51 8
+ 238 55
= 9429 9430
all 9431
spec 74 51 2201
spec 9432 8765 9433
spec 9428 8774 9434
subst 9404 9407 9162 9425 9435
refl 9223
law 9437
subst 9403 9221 9162 9436 9438
subst 9227 9228 9168 9401 9439
spec 8302 9162 8303
subst 9166 9223 9168 9440 9441
subst 9166 9168 8796 9220 9442
* 7913 8103
* 7797 8110
= 9445 8300
= 8110 1
* 1 6643
+ 64 9448
* 9449 112
* 5 6645
+ 5973 9451
* 9452 127
= 9453 1
* 64 112
* 9448 112
+ 9455 9456
* 5973 127
* 9451 127
+ 9458 9459
= 9460 1
+ 8765 9456
+ 8811 9459
= 9463 8840
= 9459 1
* 6643 112
* 1 9466
* 6645 127
* 5 9468
= 9469 59
= 9468 1
* 5 5980
* 337 127
* 17 9473
= 9474 70
spec 6637 112 6638
refl 9472
law 9477
subst 9475 5980 8163 9476 9478
spec 6648 112 6649
subst 9471 9472 8773 9479 9480
refl 9467
law 9482
subst 9470 9466 8773 9481 9483
* 9451 1
* 5 6646
= 9485 9486
spec 85 6643 9311
spec 9487 112 9488
subst 9465 9467 8774 9484 9489
refl 9462
law 9491
subst 9464 9456 8774 9490 9492
+ 1 9459
= 9460 9494
* 5973 1
* 5 70
= 9496 9497
spec 85 5 9311
spec 9498 112 9499
refl 9457
law 9501
subst 9495 9455 8765 9500 9502
subst 9461 9462 9162 9493 9503
* 9452 1
+ 9496 9485
= 9505 9506
+ 5975 5
* 9508 1
+ 6039 59
= 9509 9510
all 9511
spec 80 64 2201
spec 9512 9448 9513
spec 9507 112 9514
subst 9454 9457 9162 9504 9515
= 8110 9355
= 8109 1
+ 5 6643
* 9519 1
+ 17 6645
* 9521 5
= 9522 1
+ 59 9308
* 6645 5
+ 69 9525
= 9526 1
+ 64 9308
+ 5973 9525
+ 5973 1
= 9529 9530
= 9525 1
* 5 5983
* 5 337
* 17 9534
= 9535 1
* 64 375
spec 9498 375 9499
* 69 337
= 9539 6623
refl 2812
law 9541
subst 9540 59 64 2512 9542
= 1 9539
spec 5999 1 6000
spec 84 375 9545
subst 9544 2812 9533 9546 9542
subst 9536 2812 9537 9543 9547
subst 9536 9537 9448 9538 9548
* 17 6017
= 9550 70
spec 6637 1 6638
refl 9309
law 9553
subst 9551 5957 5983 9552 9554
spec 6648 1 6649
subst 9532 9309 9533 9555 9556
subst 9532 9533 9448 9549 9557
refl 9528
law 9559
subst 9531 9308 9448 9558 9560
+ 1 9525
= 9526 9562
refl 9524
law 9564
subst 9563 59 64 2512 9565
subst 9527 9528 9449 9561 9566
* 9521 1
+ 70 6646
= 9568 9569
* 135 1
+ 478 59
= 9571 9572
all 9573
spec 80 5 2201
spec 9574 6643 9575
spec 9570 1 9576
subst 9523 9524 9449 9567 9577
= 8109 64
= 6959 1
* 7797 5
* 7867 17
= 9582 1
+ 238 6651
+ 2353 6653
= 9585 1
+ 5 6651
+ 17 6653
= 9588 25
refl 9587
law 9590
subst 9589 6651 6643 6656 9591
+ 1 6653
= 9585 9593
refl 9584
law 9595
subst 9594 238 5 2359 9596
subst 9586 9587 9519 9592 9597
spec 8336 5 8337
subst 9583 9584 9519 9598 9599
= 6959 2381
refl 377
law 9602
subst 9601 376 7797 7904 9603
subst 9580 9581 9519 9600 9604
refl 8102
law 9606
subst 9579 377 9519 9605 9607
subst 9518 9520 9449 9578 9608
subst 9517 8102 9449 9609 8759
subst 9447 9450 9162 9516 9610
refl 9444
law 9612
subst 9446 8103 9162 9611 9613
* 1 8110
= 8111 9615
refl 8104
law 9617
subst 9616 296 7913 7962 9618
subst 9161 9444 9163 9614 9619
subst 9161 9163 8796 9443 9620
refl 9158
law 9622
subst 9160 8104 8796 9621 9623
+ 1 8111
= 8112 9625
= 8108 1
+ 8776 8779
* 7797 9628
+ 5969 8799
* 7867 9630
= 9631 1
+ 9628 8786
+ 9630 1
+ 5969 8932
= 9634 9635
spec 9152 8779 9153
spec 9636 8786 9637
* 51 9628
* 375 9628
+ 9639 9640
* 51 9630
* 337 9630
+ 9642 9643
= 9644 1
+ 9628 9640
+ 9630 9643
= 9647 9634
= 9643 1
+ 8785 8782
spec 9074 8782 9075
* 375 8776
* 375 8779
+ 9652 9653
* 337 5969
* 337 8799
+ 9655 9656
= 9657 1
+ 8785 9653
+ 8806 9656
= 9660 9072
= 9656 1
* 375 8778
* 1 9663
* 337 8798
* 5 9665
= 9666 59
= 9665 1
* 375 8777
* 5 9669
* 337 8769
* 17 9671
= 9672 70
= 9671 1
* 375 234
* 127 9675
* 337 375
* 234 9677
= 9678 9314
spec 6637 234 6638
refl 9676
law 9681
subst 9679 9675 8769 9680 9682
* 8783 234
* 8804 1
* 234 5956
= 9685 9686
all 9326
spec 86 127 2201
spec 9688 375 9689
spec 9687 234 9690
* 9268 234
* 337 234
* 9693 375
= 9694 5983
spec 6637 127 6638
refl 9692
law 9697
subst 9695 9268 8783 9696 9698
= 1 9694
* 9693 1
* 337 9314
= 9701 9702
spec 6668 127 6669
spec 9703 234 9704
subst 9700 9692 9669 9705 9698
subst 9674 9692 9684 9699 9706
subst 9674 9684 9676 9691 9707
subst 9674 9676 8780 9683 9708
refl 9670
law 9710
subst 9673 9669 8780 9709 9711
* 6643 8777
spec 6648 8777 6649
* 6651 8777
* 6653 8769
* 1 8769
= 9716 9717
refl 9715
law 9719
subst 9718 6651 6643 6656 9720
= 1 9716
spec 6663 8777 6670
subst 9722 9715 9663 9723 9720
subst 9668 9715 9713 9721 9724
subst 9668 9713 9670 9714 9725
subst 9668 9670 8781 9712 9726
refl 9664
law 9728
subst 9667 9663 8781 9727 9729
* 5983 8778
* 9534 1
* 5 5956
= 9732 9733
spec 85 375 9311
spec 9734 8778 9735
* 5957 8778
* 6017 8798
* 1 8798
= 9738 9739
refl 9737
law 9741
subst 9740 5957 5983 9552 9742
= 1 9738
spec 6668 1 6669
spec 6020 8778 9745
subst 9744 9737 9653 9746 9742
subst 9662 9737 9731 9743 9747
subst 9662 9731 9664 9736 9748
subst 9662 9664 8782 9730 9749
refl 9659
law 9751
subst 9661 9653 8782 9750 9752
+ 1 9656
= 9657 9754
= 9655 1
* 375 8775
* 1 9757
* 337 5968
* 5 9759
= 9760 59
= 9759 1
* 5 9268
* 17 9693
= 9764 70
refl 9763
law 9766
subst 9765 9268 8783 9696 9767
* 6643 127
spec 6648 127 6649
* 6651 127
* 6653 234
= 9772 9306
refl 9771
law 9774
subst 9773 6651 6643 6656 9775
= 1 9772
spec 6663 127 6670
subst 9777 9771 9757 9778 9775
subst 9762 9771 9769 9776 9779
subst 9762 9769 9763 9770 9780
subst 9762 9763 8784 9768 9781
refl 9758
law 9783
subst 9761 9757 8784 9782 9784
* 5983 8775
spec 9734 8775 9735
* 5957 8775
* 6017 5968
* 1 5968
= 9789 9790
refl 9788
law 9792
subst 9791 5957 5983 9552 9793
= 1 9789
spec 6020 8775 9745
subst 9795 9788 9652 9796 9793
subst 9756 9788 9786 9794 9797
subst 9756 9786 9758 9787 9798
subst 9756 9758 8785 9785 9799
refl 9654
law 9801
subst 9755 9652 8785 9800 9802
subst 9658 9659 9650 9753 9803
* 337 8858
+ 9655 5956
= 9805 9806
* 298 8
* 298 1
+ 6664 9809
= 9808 9810
all 9811
spec 74 375 2201
spec 9812 8776 9813
spec 9807 8779 9814
subst 9649 9654 9650 9804 9815
subst 9649 9650 8786 9651 9816
refl 9646
law 9818
subst 9648 9640 8786 9817 9819
+ 1 9643
= 9644 9821
= 9642 1
* 51 8776
* 51 8779
+ 9824 9825
* 51 5969
* 51 8799
+ 9827 9828
= 9829 1
+ 8776 9825
+ 5969 9828
= 9832 8858
spec 56 8779 2201
refl 9831
law 9835
subst 9833 9825 8779 9834 9836
+ 1 9828
= 9829 9838
spec 56 8776 2201
refl 9826
law 9841
subst 9839 9824 8776 9840 9842
subst 9830 9831 9628 9837 9843
* 51 8858
+ 9827 55
= 9845 9846
spec 9432 8776 9433
spec 9847 8779 9848
subst 9823 9826 9628 9844 9849
refl 9641
law 9851
subst 9822 9639 9628 9850 9852
subst 9645 9646 9633 9820 9853
spec 8336 9628 8337
subst 9632 9641 9633 9854 9855
subst 9632 9633 8788 9638 9856
* 7797 8100
* 7867 8107
= 9859 8334
= 8107 1
* 1 5990
+ 64 9862
* 9863 127
+ 5973 6619
* 9865 234
= 9866 1
* 64 127
* 9862 127
+ 9868 9869
* 6619 234
+ 6038 9871
= 9872 1
+ 8776 9869
+ 5969 9871
= 9875 8858
= 9871 1
* 5990 127
* 1 9878
* 5992 234
* 5 9880
= 9881 59
= 9880 1
* 234 127
* 5 9884
* 17 9675
= 9886 70
spec 5984 127 5985
refl 9885
law 9889
subst 9887 9884 8777 9888 9890
spec 5995 127 6001
subst 9883 9885 8778 9891 9892
refl 9879
law 9894
subst 9882 9878 8778 9893 9895
* 6619 1
* 5 5993
= 9897 9898
spec 85 5990 9311
spec 9899 127 9900
subst 9877 9879 8779 9896 9901
refl 9874
law 9903
subst 9876 9869 8779 9902 9904
+ 1 9871
= 9872 9906
spec 9498 127 9499
refl 9870
law 9909
subst 9907 9868 8776 9908 9910
subst 9873 9874 9628 9905 9911
* 9865 1
+ 9496 9897
= 9913 9914
spec 9512 9862 9513
spec 9915 127 9916
subst 9867 9870 9628 9912 9917
= 8107 9306
= 8106 1
+ 1 9306
* 5 9921
* 17 9519
= 9923 1
* 5 9306
+ 59 9925
* 17 6643
+ 69 9927
= 9928 1
+ 64 9925
+ 5973 9927
= 9931 9530
= 9927 1
* 64 234
spec 9498 234 9499
= 5961 5983
refl 1539
law 9937
subst 9936 59 64 2512 9938
= 1 5961
spec 84 234 9545
subst 9940 1539 9925 9941 9938
subst 9933 1539 9934 9939 9942
subst 9933 9934 9862 9935 9943
refl 9930
law 9945
subst 9932 9925 9862 9944 9946
+ 1 9927
= 9928 9948
refl 9926
law 9950
subst 9949 59 64 2512 9951
subst 9929 9930 9863 9947 9952
* 112 8
+ 148 478
= 9954 9955
all 9956
spec 74 5 2201
spec 9957 1 9958
spec 72 9306 9959
subst 9924 9926 9863 9953 9960
= 8106 70
= 377 1
* 7913 1
= 9581 1
+ 55 9314
= 9584 1
+ 1 9314
= 9587 8
refl 9968
law 9970
subst 9969 9314 9306 9319 9971
+ 1 6651
= 9584 9973
spec 56 1 2201
refl 9966
law 9976
subst 9974 55 1 9975 9977
subst 9967 9968 9921 9972 9978
spec 8302 1 8303
subst 9965 9966 9921 9979 9980
= 377 64
refl 6956
law 9983
subst 9982 296 7913 7962 9984
subst 9963 9964 9921 9981 9985
refl 8099
law 9987
subst 9962 6956 9921 9986 9988
subst 9920 9922 9863 9961 9989
subst 9919 8099 9863 9990 8506
subst 9861 9864 9628 9918 9991
refl 9858
law 9993
subst 9860 8100 9628 9992 9994
* 1 8107
= 8108 9996
refl 8101
law 9998
subst 9997 376 7797 7904 9999
subst 9627 9858 9629 9995 10000
subst 9627 9629 8788 9857 10001
refl 8105
law 10003
subst 9626 8101 8788 10002 10004
subst 8113 9158 8797 9624 10005
subst 8113 8797 8792 9157 10006
subst 8793 8105 8792 10007 10004
* 5 8769
* 1 10009
+ 10010 9448
+ 9862 10011
+ 64 10012
+ 112 127
* 10013 10014
* 17 8800
* 5 10016
+ 10017 9451
+ 6619 10018
+ 5973 10019
+ 127 234
* 10020 10021
= 10022 1
+ 8765 8776
+ 10024 8827
+ 8811 5969
+ 10026 8832
= 10027 1
+ 10026 1
= 10029 8892
spec 9216 8776 9217
spec 10030 8827 10031
subst 10028 8837 8792 8890 10032
* 64 10014
* 10012 10014
+ 10034 10035
* 5973 10021
* 10019 10021
+ 10037 10038
= 10039 1
+ 10024 10035
+ 10026 10038
= 10042 10029
= 10038 1
+ 8768 8779
+ 10045 8904
+ 8813 8799
+ 10047 8909
= 10048 1
+ 10047 1
= 10050 8958
* 112 8804
* 17 10052
+ 10053 5
+ 10054 1
+ 10053 8
= 10055 10056
all 10057
spec 23 8768 2201
spec 10058 8779 10059
spec 10051 8904 10060
subst 10049 8921 8827 8956 10061
* 9862 10014
* 10011 10014
+ 10063 10064
* 6619 10021
* 10018 10021
+ 10066 10067
= 10068 1
+ 10045 10064
+ 10047 10067
= 10071 10050
= 10067 1
+ 8772 8782
+ 10074 8978
+ 8816 8803
+ 10076 8983
= 10077 1
+ 10076 1
= 10079 9026
* 234 9010
* 112 10081
* 17 10082
+ 10083 5
+ 10084 1
+ 10083 8
= 10085 10086
all 10087
spec 23 8772 2201
spec 10088 8782 10089
spec 10080 8978 10090
subst 10078 9002 8904 9024 10091
* 10010 10014
* 9448 10014
+ 10093 10094
* 10017 10021
* 9451 10021
+ 10096 10097
= 10098 1
+ 10074 10094
+ 10076 10097
= 10101 10079
= 10097 1
* 9448 127
+ 9456 10104
* 9451 234
+ 9459 10106
= 10107 1
+ 8774 10104
+ 8819 10106
= 10110 8856
= 10106 1
* 1 9769
* 6645 234
* 5 10114
= 10115 59
= 10114 1
subst 10117 9763 8784 9768 9770
refl 10113
law 10119
subst 10116 9769 8784 10118 10120
spec 9487 127 9488
subst 10112 10113 8785 10121 10122
refl 10109
law 10124
subst 10111 10104 8785 10123 10125
+ 1 10106
= 10107 10127
refl 10105
law 10129
subst 10128 9456 8774 9490 10130
subst 10108 10109 8978 10126 10131
* 9451 128
+ 9459 9485
= 10133 10134
* 112 298
* 17 10136
* 10137 8
* 10137 5
* 10137 1
+ 10139 10140
= 10138 10141
all 10142
spec 74 9448 2201
spec 10143 112 10144
spec 10135 127 10145
subst 10103 10105 8978 10132 10146
refl 10100
law 10148
subst 10102 10094 8978 10147 10149
+ 1 10097
= 10098 10151
= 10096 1
* 10010 112
* 10010 127
+ 10154 10155
* 10017 127
* 10017 234
+ 10157 10158
= 10159 1
+ 8772 10155
+ 8816 10158
= 10162 8854
= 10158 1
* 10009 127
* 1 10165
* 10016 234
* 5 10167
= 10168 59
= 10167 1
* 8769 127
* 5 10171
* 8800 234
* 17 10173
= 10174 70
= 10173 1
* 234 8783
* 375 8804
= 10178 1
* 8777 375
* 8769 1
* 234 5957
= 10181 10182
spec 9688 234 9689
spec 10183 375 10184
* 9884 375
* 9675 337
= 10187 6623
refl 10186
law 10189
subst 10188 9884 8777 9888 10190
= 1 10187
* 9675 1
* 375 9314
= 10193 10194
spec 6021 127 6022
spec 10195 375 10196
subst 10192 10186 10177 10197 10190
subst 10179 10186 10180 10191 10198
subst 10179 10180 8780 10185 10199
* 234 9268
* 375 9693
= 10202 5957
refl 10201
law 10204
subst 10203 9268 8783 9696 10205
* 8800 1
* 375 5956
= 10207 10208
spec 6021 375 6022
spec 10209 127 10210
subst 10176 10201 10177 10206 10211
subst 10176 10177 8780 10200 10212
refl 10172
law 10214
subst 10175 10171 8780 10213 10215
* 10016 1
* 17 10207
= 10217 10218
spec 5999 8769 6000
spec 10219 127 10220
subst 10170 10172 8781 10216 10221
refl 10166
law 10223
subst 10169 10165 8781 10222 10224
* 10017 1
* 5 10217
= 10226 10227
spec 85 10009 9311
spec 10228 127 10229
subst 10164 10166 8782 10225 10230
refl 10161
law 10232
subst 10163 10155 8782 10231 10233
+ 1 10158
= 10159 10235
= 10157 1
* 10009 112
* 1 10238
* 10016 127
* 5 10240
= 10241 59
= 10240 1
* 8769 112
* 5 10244
* 8800 127
* 17 10246
= 10247 70
= 10246 1
* 234 5980
* 375 9473
= 10251 5957
refl 10250
law 10253
subst 10252 5980 8163 9476 10254
spec 10209 112 10210
subst 10249 10250 9249 10255 10256
subst 10249 9249 8770 9284 10257
refl 10245
law 10259
subst 10248 10244 8770 10258 10260
spec 10219 112 10220
subst 10243 10245 8771 10261 10262
refl 10239
law 10264
subst 10242 10238 8771 10263 10265
spec 10228 112 10229
subst 10237 10239 8772 10266 10267
refl 10156
law 10269
subst 10236 10154 8772 10268 10270
subst 10160 10161 10074 10234 10271
* 10017 128
+ 10157 10226
= 10273 10274
* 112 9010
* 17 10276
* 10277 8
* 10277 5
* 10277 1
+ 10279 10280
= 10278 10281
all 10282
spec 74 10010 2201
spec 10283 112 10284
spec 10275 127 10285
subst 10153 10156 10074 10272 10286
refl 10095
law 10288
subst 10152 10093 10074 10287 10289
subst 10099 10100 10075 10150 10290
* 10018 1
+ 10226 9485
= 10292 10293
+ 10277 5
* 10295 1
+ 10280 59
= 10296 10297
all 10298
spec 80 10010 2201
spec 10299 9448 10300
spec 10294 10014 10301
subst 10073 10095 10075 10291 10302
subst 10073 10075 8904 10092 10303
refl 10070
law 10305
subst 10072 10064 8904 10304 10306
+ 1 10067
= 10068 10308
= 10066 1
* 9862 112
+ 10311 9869
* 6619 127
+ 10313 9871
= 10314 1
+ 8768 9869
+ 8813 9871
= 10317 8847
refl 10316
law 10319
subst 10318 9869 8779 9902 10320
= 10314 9906
= 10313 1
* 1 9351
* 5992 127
* 5 10325
= 10326 59
= 10325 1
subst 10328 9345 8767 9350 9352
refl 10324
law 10330
subst 10327 9351 8767 10329 10331
spec 9899 112 9900
subst 10323 10324 8768 10332 10333
refl 10312
law 10335
subst 10322 10311 8768 10334 10336
subst 10315 10316 10045 10321 10337
* 6619 128
+ 10313 9897
= 10339 10340
* 17 8227
* 10342 8
* 10342 5
* 10342 1
+ 10344 10345
= 10343 10346
all 10347
spec 74 9862 2201
spec 10348 112 10349
spec 10341 127 10350
subst 10310 10312 10045 10338 10351
refl 10065
law 10353
subst 10309 10063 10045 10352 10354
subst 10069 10070 10046 10307 10355
* 10019 1
+ 9897 10292
= 10357 10358
+ 10342 5
* 10360 1
+ 10345 59
= 10361 10362
all 10363
spec 80 9862 2201
spec 10364 10011 10365
spec 10359 10014 10366
subst 10044 10065 10046 10356 10367
subst 10044 10046 8827 10062 10368
refl 10041
law 10370
subst 10043 10035 8827 10369 10371
+ 1 10038
= 10039 10373
= 10037 1
+ 9455 9868
+ 9458 6038
= 10377 1
+ 8765 9868
+ 8811 6038
= 10380 8840
refl 10379
law 10382
subst 10381 9868 8776 9908 10383
+ 1 6038
= 10377 10385
refl 10376
law 10387
subst 10386 9455 8765 9500 10388
subst 10378 10379 10024 10384 10389
* 5973 128
+ 9458 9496
= 10391 10392
* 5975 8
* 5975 5
+ 10395 6039
= 10394 10396
all 10397
spec 74 64 2201
spec 10398 112 10399
spec 10393 127 10400
subst 10375 10376 10024 10390 10401
refl 10036
law 10403
subst 10374 10034 10024 10402 10404
subst 10040 10041 10025 10372 10405
* 10020 1
+ 9496 10357
= 10407 10408
spec 9512 10012 9513
spec 10409 10014 10410
subst 10023 10036 10025 10406 10411
subst 10023 10025 8792 10033 10412
* 10013 233
* 10020 1686
= 10415 10407
+ 1 234
= 3767 10417
spec 15 127 2201
spec 10418 112 10419
refl 10414
law 10421
subst 10416 233 10014 10420 10422
* 1 1686
= 8097 10424
= 8096 1
* 9519 9921
* 9521 9519
= 10428 1
+ 9863 10011
+ 9865 1
+ 6619 1
+ 5973 10432
= 10431 10433
+ 9508 1
+ 5975 8
= 10435 10436
all 10437
spec 23 64 2201
spec 10438 9862 10439
spec 10434 10011 10440
* 6643 9921
+ 9922 10442
* 6645 9519
+ 9923 10444
= 10445 1
+ 9863 10442
+ 9865 10444
= 10448 10431
= 10444 1
+ 9448 10010
+ 9451 1
+ 1 9451
= 10452 10453
spec 15 9448 2201
spec 10454 10010 10455
* 6643 9306
+ 9308 10457
* 6645 6643
+ 9525 10459
= 10460 1
+ 9448 10457
+ 9451 10459
= 10463 10452
= 10459 1
* 5 9717
* 5 8800
* 17 10467
= 10468 1
* 64 8769
spec 9498 8769 9499
* 59 8769
* 69 8800
* 1 8800
= 10473 10474
refl 10472
law 10476
subst 10475 59 64 2512 10477
= 1 10473
spec 84 8769 9545
subst 10479 10472 10466 10480 10477
subst 10469 10472 10470 10478 10481
subst 10469 10470 10010 10471 10482
* 375 9306
* 5 10484
* 337 6643
* 17 10486
= 10487 70
= 10486 1
* 1 9675
* 5 9677
= 10491 59
refl 10490
law 10493
subst 10492 9675 8769 9680 10494
* 5983 234
spec 9734 234 9735
* 5957 234
* 6017 375
= 10499 5983
refl 10498
law 10501
subst 10500 5957 5983 9552 10502
= 1 10499
spec 6020 234 9745
subst 10504 10498 10484 10505 10502
subst 10489 10498 10496 10503 10506
subst 10489 10496 10490 10497 10507
subst 10489 10490 9717 10495 10508
refl 10485
law 10510
subst 10488 10484 9717 10509 10511
spec 6648 9306 6649
subst 10465 10485 10466 10512 10513
subst 10465 10466 10010 10483 10514
refl 10462
law 10516
subst 10464 10457 10010 10515 10517
+ 1 10459
= 10460 10519
refl 10458
law 10521
subst 10520 9308 9448 9558 10522
subst 10461 10462 10451 10518 10523
* 6645 8
+ 9525 6646
= 10525 10526
* 10136 8
* 10136 5
* 10136 1
+ 10529 10530
= 10528 10531
all 10532
spec 74 6643 2201
spec 10533 1 10534
spec 10527 9306 10535
subst 10450 10458 10451 10524 10536
subst 10450 10451 10011 10456 10537
refl 10447
law 10539
subst 10449 10442 10011 10538 10540
+ 1 10444
= 10445 10542
refl 10443
law 10544
subst 10543 9922 9863 9961 10545
subst 10446 10447 10430 10541 10546
spec 9570 9921 9576
subst 10429 10443 10430 10547 10548
subst 10429 10430 10013 10441 10549
* 9519 6956
* 9521 377
= 10552 9568
refl 10551
law 10554
subst 10553 6956 9921 9986 10555
* 1 377
= 8096 10557
refl 6957
law 10559
subst 10558 377 9519 9605 10560
subst 10426 10551 10427 10556 10561
subst 10426 10427 10013 10550 10562
refl 6958
law 10564
subst 10425 6957 10013 10563 10565
subst 8098 10414 10015 10423 10566
subst 8098 10015 8792 10413 10567
subst 8098 8792 8105 10008 10568
subst 8098 8105 6959 8763 10569
mp 6960 8095 10570
mp 6955 2201 10571
intro 10572
gen 10573
mp 5904 5905 10574
intro 10575
dne 10576
mp 6923 2201 10577
intro 10578
gen 10579
mp 5904 5905 10580
intro 10581
dne 10582
mp 6889 2201 10583
intro 10584
gen 10585
mp 5904 5905 10586
intro 10587
dne 10588
intro 10589
intro 10590
intro 10591
gen 10592
gen 10593
gen 10594
gen 10595
gen 10596
mp 1724 6864 10597
intro 10598
mp 1211 2201 2201
intro 10600
intro 10601
mp 1213 2201 10602
intro 10603
dne 10604
spec 1106 112 2201
mp 1034 10606 2201
intro 10607
mp 1108 10605 10608
= 2518 112
= 5966 127
* 127 112
* 10612 337
= 10613 234
* 9884 298
= 10615 375
* 9675 327
= 10617 1
= 1 337
= 2658 1122
imp 10620 89
all 10621
imp 10622 89
+ 1127 327
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 10631 89
imp 1118 10632
imp 10633 89
imp 10634 89
imp 252 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
= 2820 2544
imp 10644 89
all 10645
imp 10646 89
+ 2549 253
= 17 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10655 89
imp 2541 10656
imp 10657 89
imp 10658 89
imp 252 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
= 374 2544
imp 10668 89
all 10669
imp 10670 89
+ 2549 112
= 17 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 10671 10677
imp 10678 89
imp 10679 89
imp 2541 10680
imp 10681 89
imp 10682 89
imp 252 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
= 337 1
imp 10691 10692
imp 10667 10693
= 374 2682
imp 10695 89
all 10696
imp 10697 89
+ 2687 112
= 17 10699
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 10698 10704
imp 10705 89
imp 10706 89
imp 2679 10707
imp 10708 89
imp 10709 89
imp 252 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 104
imp 2893 10719
all 10720
spec 1441 253 2201
spec 10721 375 10722
spec 10694 17 10723
mp 10643 10724 2201
mp 1147 10725 2201
refl 375
law 10727
subst 10619 375 17 10726 10728
* 9306 327
= 10730 112
= 1 375
= 2520 1159
imp 10733 89
all 10734
imp 10735 89
+ 1164 298
= 17 10737
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 10736 10742
imp 10743 89
imp 10744 89
imp 1155 10745
imp 10746 89
imp 10747 89
imp 252 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
= 374 1122
imp 10757 89
all 10758
imp 10759 89
+ 1127 112
= 17 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 10760 10766
imp 10767 89
imp 10768 89
imp 1118 10769
imp 10770 89
imp 10771 89
imp 252 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
= 375 1
imp 10780 10781
imp 10643 10782
imp 10691 104
imp 2731 10784
all 10785
spec 1441 327 2201
spec 10786 234 10787
spec 10783 5 10788
mp 10756 10789 2201
mp 1184 10790 2201
refl 234
law 10792
subst 10732 234 5 10791 10793
* 70 327
= 10795 112
= 1097 1513
imp 10797 89
all 10798
imp 10799 89
+ 1518 337
= 17 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10800 10806
imp 10807 89
imp 10808 89
imp 1510 10809
imp 10810 89
imp 10811 89
imp 252 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
= 2520 1478
imp 10821 89
all 10822
imp 10823 89
+ 1483 298
= 17 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10824 10830
imp 10831 89
imp 10832 89
imp 1475 10833
imp 10834 89
imp 10835 89
imp 252 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
= 234 1
imp 7999 10845
imp 10844 10846
= 374 1159
imp 10848 89
all 10849
imp 10850 89
+ 1164 112
= 17 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10851 10857
imp 10858 89
imp 10859 89
imp 1155 10860
imp 10861 89
imp 10862 89
imp 252 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 104
imp 1184 10872
all 10873
spec 1441 337 2201
spec 10874 127 10875
spec 10847 1 10876
mp 10820 10877 2201
imp 734 292
all 10879
all 10880
* 373 5
s 10882
= 336 10883
imp 10884 89
all 10885
imp 10886 89
* 1 10883
+ 10888 127
= 17 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10887 10894
imp 10895 89
imp 10896 89
imp 10881 10897
imp 10898 89
imp 10899 89
imp 252 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
+ 327 337
= 1109 10909
+ 1 127
+ 1 298
= 10911 10912
= 127 298
imp 10913 10914
= 10417 13
= 234 5
imp 10916 10917
all 10918
spec 46 112 2201
spec 10919 337 10920
spec 10915 327 10921
+ 253 127
= 10923 1
+ 253 298
= 1 10925
refl 10909
law 10927
subst 10926 10909 253 2201 10928
subst 10924 253 10909 10929 2201
mp 10910 10922 10930
subst 10908 112 337 10931 2201
mp 2485 10878 10932
subst 2499 127 1 10933 2501
subst 10796 1 127 10934 2201
subst 10731 5 234 10794 10935
subst 10618 17 375 10729 10936
intro 10937
mp 1186 2201 2201
intro 10939
intro 10940
mp 1188 2201 10941
intro 10942
dne 10943
mp 1186 10938 10944
intro 10945
mp 403 2201 2201
intro 10947
intro 10948
mp 1188 2201 10949
intro 10950
dne 10951
mp 403 10946 10952
intro 10953
mp 1189 2201 2201
intro 10955
intro 10956
mp 1191 2201 10957
intro 10958
dne 10959
mp 1189 10954 10960
intro 10961
mp 1184 2201 2201
intro 10963
intro 10964
mp 1191 2201 10965
intro 10966
dne 10967
mp 1184 10962 10968
intro 10969
mp 1192 2201 2201
intro 10971
intro 10972
mp 1194 2201 10973
intro 10974
dne 10975
mp 1192 10970 10976
intro 10977
mp 1147 2201 2201
intro 10979
intro 10980
mp 1194 2201 10981
intro 10982
dne 10983
mp 1147 10978 10984
intro 10985
mp 1195 2201 2201
intro 10987
intro 10988
mp 1197 2201 10989
intro 10990
dne 10991
mp 1195 10986 10992
intro 10993
mp 1110 2201 2201
intro 10995
intro 10996
mp 1197 2201 10997
intro 10998
dne 10999
mp 1110 10994 11000
intro 11001
mp 1198 11002 2201
mp 10616 2201 11003
intro 11004
gen 11005
mp 1200 2201 11006
intro 11007
dne 11008
mp 10614 2201 11009
intro 11010
gen 11011
mp 1203 2201 11012
intro 11013
dne 11014
mp 10611 2201 11015
intro 11016
gen 11017
mp 1206 2201 11018
intro 11019
dne 11020
mp 10610 2201 11021
intro 11022
gen 11023
mp 1209 10609 11024
intro 11025
dne 11026
intro 11027
intro 11028
intro 11029
intro 11030
intro 11031
gen 11032
gen 11033
gen 11034
gen 11035
gen 11036
gen 11037
gen 11038
mp 1454 10599 11039
intro 11040
= 336 6773
imp 11042 89
all 11043
imp 11044 89
+ 6778 127
= 17 11046
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 11045 11051
imp 11052 89
imp 11053 89
imp 6771 11054
imp 11055 89
imp 11056 89
imp 252 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 6798 104
imp 11065 11066
all 11067
all 11068
imp 1441 11069
all 11070
imp 1341 104
imp 1282 11072
all 11073
all 11074
ind 1441
spec 1343 5 2201
mp 1282 11077 2201
subst 5250 51 1 6759 11078
intro 11079
intro 11080
gen 11081
gen 11082
mp 11075 11076 11083
= 17 527
imp 11085 89
imp 403 11086
imp 11087 89
imp 11088 89
all 11089
= 169 299
imp 11091 89
all 11092
imp 11093 89
imp 11094 292
all 11095
all 11096
* 3760 5
s 11098
= 374 11099
imp 11100 89
all 11101
imp 11102 89
* 1 11099
+ 11104 112
= 17 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11103 11110
imp 11111 89
imp 11112 89
imp 11097 11113
imp 11114 89
imp 11115 89
imp 252 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
= 5 789
imp 11125 89
imp 2436 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11124 11131
spec 1412 17 2201
spec 11132 5 11133
mp 11065 11134 2201
= 17 789
imp 11136 89
imp 2436 11137
imp 11138 89
imp 11139 89
all 11140
= 336 11099
imp 11142 89
all 11143
imp 11144 89
+ 11104 127
= 17 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11145 11151
imp 11152 89
imp 11153 89
imp 11097 11154
imp 11155 89
imp 11156 89
imp 252 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
= 169 1043
imp 11166 89
all 11167
imp 11168 89
imp 11169 292
all 11170
all 11171
* 4144 5
s 11173
= 374 11174
imp 11175 89
all 11176
imp 11177 89
* 1 11174
+ 11179 112
= 17 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11178 11185
imp 11186 89
imp 11187 89
imp 11172 11188
imp 11189 89
imp 11190 89
imp 252 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
= 5 6956
imp 11200 89
imp 2811 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11199 11206
spec 1412 112 2201
spec 11207 5 11208
mp 11165 11209 2201
= 8115 1
mp 11136 2201 2201
intro 11212
intro 11213
mp 11138 2201 11214
intro 11215
dne 11216
subst 2491 17 789 11217 2493
= 8115 6956
imp 2811 5250
imp 326 11220
imp 2997 104
imp 1820 11222
all 11223
spec 11224 5 2201
spec 11221 1 11225
= 112 786
imp 11227 89
imp 365 11228
mp 365 2201 2201
intro 11230
intro 11231
mp 11229 2201 11232
intro 11233
dne 11234
mp 365 11226 11235
mp 2436 2201 2201
intro 11237
intro 11238
mp 11138 2201 11239
intro 11240
dne 11241
mp 2436 11236 11242
refl 786
law 11244
subst 11219 5 1 11243 11245
subst 11211 789 17 11218 11246
mp 11227 2201 2201
intro 11248
intro 11249
mp 11229 2201 11250
intro 11251
dne 11252
subst 5965 786 17 11247 11253
mp 4495 2201 11254
intro 11255
gen 11256
mp 11141 11210 11257
intro 11258
dne 11259
mp 37 2201 11260
intro 11261
gen 11262
mp 11090 11135 11263
intro 11264
dne 11265
intro 11266
intro 11267
gen 11268
gen 11269
intro 11270
gen 11271
mp 11071 11084 11272
mp 1442 11041 11273
intro 11274
imp 11090 89
= 112 789
imp 11277 89
imp 2436 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
s 8115
= 7 11284
imp 11285 89
all 11286
imp 11287 89
* 1 11284
+ 11289 5
= 112 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11288 11295
imp 11296 89
imp 11297 89
all 11298
= 234 265
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 263 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
all 11309
spec 559 5 2201
spec 11310 1 11311
spec 557 112 11312
= 127 6956
imp 11314 89
imp 2811 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
spec 11318 1 2201
= 127 245
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 243 11326
imp 11327 89
= 375 265
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 263 11333
imp 11334 89
= 375 284
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 282 11340
imp 11341 89
imp 11335 11342
imp 369 11343
all 11344
all 11345
= 169 378
imp 11347 89
all 11348
imp 11349 89
+ 383 17
= 127 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11350 11356
imp 11357 89
imp 11358 89
imp 11346 11359
imp 11360 89
imp 11361 89
imp 11328 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
spec 2434 17 2201
s 2353
= 237 11369
imp 11370 89
all 11371
imp 11372 89
* 1 11369
+ 11374 51
= 112 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11373 11380
imp 11381 89
* 276 127
s 11383
= 275 11384
imp 11385 89
all 11386
imp 11387 89
* 1 11384
+ 11389 273
= 234 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11388 11395
imp 11396 89
imp 962 11397
imp 1372 11398
all 11399
all 11400
imp 11401 11298
imp 11402 89
imp 11403 89
imp 11382 11404
imp 11405 89
spec 11365 5 2201
mp 11382 2201 2201
= 7 607
imp 11409 89
all 11410
imp 11411 89
* 1 607
+ 11413 5
= 375 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11412 11419
imp 11420 89
+ 10883 1
* 3356 234
s 11423
= 11422 11424
imp 11425 89
all 11426
imp 11427 89
* 1 11424
+ 11429 10882
= 375 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11428 11435
imp 11436 89
imp 11421 11437
imp 4290 11438
* 276 375
s 11440
= 275 11441
imp 11442 89
all 11443
imp 11444 89
* 1 11441
+ 11446 273
= 337 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 11445 11452
imp 11453 89
imp 749 11454
imp 11169 11455
all 11456
spec 11457 5 2201
spec 11439 1 11458
= 2527 338
imp 11460 89
all 11461
imp 11462 89
= 2665 5
imp 11464 89
all 11465
imp 11466 89
= 374 5
imp 11468 89
all 11469
imp 11470 89
imp 11467 11471
imp 4257 11472
imp 108 4503
imp 3590 11474
all 11475
spec 125 6 2201
spec 11476 375 11477
spec 11473 376 11478
mp 1372 11479 2201
spec 102 375 2201
mp 11463 11480 11481
mp 6768 11459 11482
mp 962 11483 2201
intro 11484
intro 11485
gen 11486
gen 11487
mp 11401 2201 11488
mp 11297 11489 2201
intro 11490
mp 11403 11408 11491
intro 11492
mp 11406 11407 11493
intro 11494
mp 11367 11368 11495
intro 11496
mp 2436 2201 11497
+ 1377 1
* 1643 17
s 11500
= 11499 11501
imp 11502 89
all 11503
imp 11504 89
* 1 11501
+ 11506 1376
= 112 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11505 11512
imp 11513 89
= 336 11501
imp 11515 89
all 11516
imp 11517 89
+ 11506 127
= 112 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
* 3760 112
s 11527
= 297 11528
imp 11529 89
all 11530
imp 11531 89
* 1 11528
+ 11533 234
= 127 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11532 11539
imp 11540 89
= 7 11528
imp 11542 89
all 11543
imp 11544 89
+ 11533 5
= 127 11546
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11545 11551
imp 11552 89
imp 11553 5965
imp 11541 11554
* 4144 127
s 11556
= 169 11557
imp 11558 89
all 11559
imp 11560 89
* 1 11557
+ 11562 17
= 234 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11561 11568
imp 11569 89
= 7 11557
imp 11571 89
all 11572
imp 11573 89
+ 11562 5
= 234 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 11574 11580
imp 11581 89
imp 11582 104
imp 11570 11583
all 11584
= 169 607
imp 11586 89
all 11587
imp 11588 89
+ 11413 17
= 375 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11589 11595
imp 11596 89
imp 11421 104
imp 11597 11598
all 11599
all 11600
= 337 685
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 683 11606
imp 11607 89
= 337 835
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 834 11613
imp 11614 89
imp 11615 104
imp 11608 11616
all 11617
all 11618
all 11619
spec 848 17 2201
spec 11620 5 11621
spec 11601 335 11622
spec 11585 112 11623
spec 11555 789 11624
mp 11526 11625 2201
= 297 296
imp 11627 89
all 11628
imp 11629 89
= 2626 376
imp 11631 89
all 11632
imp 11633 89
s 8118
= 7 11635
imp 11636 89
all 11637
imp 11638 89
* 1 11635
+ 11640 5
= 127 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11639 11646
imp 11647 89
+ 378 1
= 11649 11528
imp 11650 89
all 11651
imp 11652 89
+ 11533 377
= 127 11654
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11653 11659
imp 11660 89
imp 11648 11661
imp 11634 11662
imp 6768 11398
all 11664
spec 11665 127 2201
spec 11663 1 11666
spec 92 335 2201
mp 11630 11667 11668
mp 11297 11669 2201
mp 11514 11626 11670
mp 11277 11498 11671
intro 11672
mp 11280 11321 11673
intro 11674
mp 11320 2201 11675
intro 11676
gen 11677
mp 11299 11313 11678
intro 11679
dne 11680
intro 11681
mp 1356 2201 2201
intro 11683
intro 11684
mp 1358 2201 11685
intro 11686
dne 11687
mp 1356 11682 11688
intro 11689
mp 994 2201 2201
intro 11691
intro 11692
mp 1358 2201 11693
intro 11694
dne 11695
mp 994 11690 11696
intro 11697
mp 1359 2201 2201
intro 11699
intro 11700
mp 1361 2201 11701
intro 11702
dne 11703
mp 1359 11698 11704
intro 11705
mp 252 2201 2201
intro 11707
intro 11708
mp 1361 2201 11709
intro 11710
dne 11711
mp 252 11706 11712
intro 11713
mp 1362 11714 2201
mp 11283 2201 11715
intro 11716
gen 11717
mp 1364 2201 11718
intro 11719
dne 11720
mp 11276 2201 11721
intro 11722
gen 11723
mp 1367 2201 11724
intro 11725
dne 11726
intro 11727
gen 11728
gen 11729
mp 1413 11275 11730
intro 11731
= 5 51
= 17 51
= 336 11369
imp 11735 89
all 11736
imp 11737 89
+ 11374 127
= 112 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 11738 11744
imp 11745 89
= 7 11369
imp 11747 89
all 11748
imp 11749 89
+ 11374 5
= 112 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11750 11756
imp 11757 89
imp 11758 2497
imp 11746 11759
s 8142
= 169 11761
imp 11762 89
all 11763
imp 11764 89
* 1 11761
+ 11766 17
= 127 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11765 11772
imp 11773 89
= 7 11761
imp 11775 89
all 11776
imp 11777 89
+ 11766 5
= 127 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11778 11784
imp 11785 89
imp 11786 104
imp 11774 11787
all 11788
= 375 685
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 683 11794
imp 11795 89
= 375 835
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 834 11801
imp 11802 89
imp 11803 104
imp 11796 11804
all 11805
all 11806
all 11807
spec 848 5 2201
spec 11808 1 11809
spec 846 0 11810
spec 11789 17 11811
spec 11760 51 11812
mp 1329 11813 2201
mp 252 11814 2201
intro 11815
mp 1329 2201 2201
intro 11817
intro 11818
mp 1331 2201 11819
intro 11820
dne 11821
mp 1329 11816 11822
intro 11823
mp 443 2201 2201
intro 11825
intro 11826
mp 1331 2201 11827
intro 11828
dne 11829
mp 443 11824 11830
intro 11831
mp 1332 2201 2201
intro 11833
intro 11834
mp 1334 2201 11835
intro 11836
dne 11837
mp 1332 11832 11838
intro 11839
mp 1334 2201 11709
intro 11841
dne 11842
mp 252 11840 11843
intro 11844
mp 1335 11845 2201
mp 11734 2201 11846
intro 11847
gen 11848
mp 1337 2201 11849
intro 11850
dne 11851
mp 11733 2201 11852
intro 11853
gen 11854
mp 1340 2201 11855
intro 11856
dne 11857
intro 11858
gen 11859
mp 1344 11732 11860
intro 11861
imp 204 89
spec 780 1 2201
spec 779 5 11864
mp 11863 11865 2201
mp 186 2201 11866
intro 11867
dne 11868
intro 11869
gen 11870
gen 11871
mp 1317 11862 11872
intro 11873
imp 440 1231
= 2 17
imp 11876 89
all 11877
imp 11878 89
= 1233 234
imp 326 1291
imp 11881 89
imp 11882 89
imp 11880 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11879 11897
imp 11898 89
imp 11875 11899
imp 11900 89
* 55 51
= 11902 1
+ 0 5
= 11904 5
+ 0 17
= 11906 17
= 11902 5
= 374 0
imp 11909 89
all 11910
imp 11911 89
imp 11912 1231
= 2 112
imp 11914 89
all 11915
imp 11916 89
= 1233 375
imp 1070 1291
imp 11919 89
imp 11920 89
imp 11918 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11917 11935
imp 11936 89
imp 11913 11937
imp 11938 89
imp 11908 11939
imp 1402 11940
imp 455 11941
imp 1437 11942
imp 11907 11943
= 1233 112
= 336 0
imp 11946 89
all 11947
imp 11948 89
imp 11949 1231
= 2 127
imp 11951 89
all 11952
imp 11953 89
= 1233 337
imp 1796 1291
imp 11956 89
imp 11957 89
imp 11955 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11954 11972
imp 11973 89
imp 11950 11974
imp 11975 89
imp 1284 11976
imp 403 11977
imp 1282 11978
imp 5655 11979
imp 11945 11980
all 11981
+ 0 127
= 11983 127
= 297 0
imp 11985 89
all 11986
imp 11987 89
imp 11988 1231
= 1233 298
imp 1503 1291
imp 11991 89
imp 11992 89
imp 11990 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 2452 12007
imp 12008 89
imp 11989 12009
imp 12010 89
imp 1284 12011
imp 2436 12012
imp 1282 12013
imp 1258 12014
imp 11984 12015
all 12016
all 12017
= 2626 0
imp 12019 89
all 12020
imp 12021 89
imp 12022 1231
= 2 375
imp 12024 89
all 12025
imp 12026 89
= 1233 327
imp 2949 1291
imp 12029 89
imp 12030 89
imp 12028 12031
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
imp 12042 89
all 12043
imp 12044 89
imp 12027 12045
imp 12046 89
imp 12023 12047
imp 12048 89
imp 1284 12049
imp 403 12050
imp 1282 12051
imp 326 12052
imp 11880 12053
all 12054
all 12055
all 12056
= 1097 0
imp 12058 89
all 12059
imp 12060 89
imp 12061 1102
= 2 337
imp 12063 89
all 12064
imp 12065 89
= 1233 253
imp 1282 1190
imp 12068 89
imp 12069 89
imp 1147 12070
imp 12071 89
imp 12072 89
imp 12067 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12066 12087
imp 12088 89
imp 12062 12089
imp 12090 89
imp 1096 12091
imp 403 12092
imp 1282 12093
imp 1070 12094
imp 11918 12095
all 12096
all 12097
all 12098
all 12099
spec 5870 0 5871
spec 12100 51 12101
spec 12057 5 12102
spec 12018 1 12103
spec 11982 51 12104
spec 11944 1 12105
spec 3 5 2201
mp 11905 12106 12107
mp 987 12108 2201
mp 455 12109 2201
mp 987 12110 2201
* 238 51
= 12112 1
= 12112 52
refl 11902
law 12115
subst 12114 55 1 9975 12116
subst 12113 52 1 5887 12117
mp 11903 12111 12118
mp 11901 2201 12119
intro 12120
gen 12121
mp 1030 5583 12122
intro 12123
dne 12124
gen 12125
mp 1313 11874 12126
intro 12127
spec 181 375 2201
= 2527 5
imp 12130 89
all 12131
imp 12132 89
= 2520 5
imp 12134 89
all 12135
imp 12136 89
imp 12133 12137
imp 2524 12138
= 2658 17
imp 12140 89
all 12141
imp 12142 89
= 2658 5
imp 12144 89
all 12145
imp 12146 89
imp 108 12147
imp 12143 12148
all 12149
spec 125 376 2201
spec 12150 234 12151
spec 12139 375 12152
mp 1101 12153 2201
mp 1108 12154 10608
mp 5790 12129 12155
intro 12156
dne 12157
intro 12158
mp 1103 2201 12159
imp 2997 4611
imp 12161 89
imp 12162 89
imp 2973 12163
imp 12164 89
imp 12165 89
imp 2949 12166
imp 12167 89
imp 12168 89
imp 2925 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
spec 1208 112 2201
imp 2813 89
imp 2811 12182
imp 12183 89
imp 12184 89
imp 1538 12185
imp 12186 89
imp 12187 89
imp 2787 12188
imp 12189 89
imp 12190 89
imp 2763 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
spec 12178 17 2201
imp 2652 89
imp 2436 12201
imp 12202 89
imp 12203 89
imp 1070 12204
imp 12205 89
imp 12206 89
imp 2650 12207
imp 12208 89
imp 12209 89
imp 2625 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
spec 12197 5 2201
spec 12213 1 2201
mp 1034 2201 2201
mp 1070 2201 2201
mp 1094 2201 2201
mp 1096 10947 2201
intro 12221
mp 1617 12220 12222
intro 12223
mp 1734 12219 12224
intro 12225
mp 1737 12218 12226
intro 12227
mp 1740 12217 12228
intro 12229
mp 12215 12216 12230
intro 12231
mp 12199 12200 12232
intro 12233
mp 12180 12181 12234
intro 12235
intro 12236
mp 1211 12160 12237
intro 12238
intro 12239
intro 12240
intro 12241
intro 12242
intro 12243
gen 12244
gen 12245
gen 12246
gen 12247
gen 12248
gen 12249
gen 12250
mp 1226 12128 12251
intro 12252
imp 1368 89
all 12254
imp 12255 89
imp 1031 12256
all 12257
imp 1341 89
all 12259
imp 12260 89
ind 1031
spec 12259 51 2201
mp 455 12263 2201
intro 12264
mp 12261 12262 12265
imp 6798 89
all 12267
imp 12268 89
spec 12267 58 2201
* 296 112
s 12271
+ 12272 1
= 12273 6773
imp 12274 89
all 12275
imp 12276 89
+ 6778 12271
= 17 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12277 12283
imp 12284 89
imp 12285 89
imp 6771 12286
imp 12287 89
imp 12288 89
imp 252 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 1402 12297
spec 1027 5 2201
spec 12298 1 12299
mp 987 12300 2201
mp 1025 12270 12301
intro 12302
mp 12269 2201 12303
intro 12304
gen 12305
mp 1030 2201 12306
intro 12307
dne 12308
intro 12309
gen 12310
mp 12258 12266 12311
mp 1032 12253 12312
intro 12313
* 296 127
s 12315
+ 12316 1
= 12317 6773
imp 12318 89
all 12319
imp 12320 89
+ 6778 12315
= 17 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 12321 12327
imp 12328 89
imp 12329 89
imp 6771 12330
imp 12331 89
imp 12332 89
imp 252 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
* 376 234
s 12342
+ 12343 1
= 12344 11099
imp 12345 89
all 12346
imp 12347 89
+ 11104 12342
= 17 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 12356 89
imp 11097 12357
imp 12358 89
imp 12359 89
imp 252 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
= 7 604
imp 12369 89
all 12370
imp 12371 89
* 1 604
+ 12373 5
= 375 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
imp 12381 272
imp 11094 12382
all 12383
all 12384
imp 12385 89
imp 12356 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 749 272
imp 11169 12394
all 12395
all 12396
imp 12397 89
imp 11187 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
* 373 17
= 327 908
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 906 12412
imp 12413 89
imp 12414 272
imp 900 12415
all 12416
all 12417
imp 12418 89
imp 896 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
all 12427
all 12428
spec 931 5 2201
spec 12429 1 12430
spec 929 373 12431
spec 12406 12407 12432
* 338 375
s 12434
+ 12435 1
= 12436 11174
imp 12437 89
all 12438
imp 12439 89
+ 11179 12434
= 17 12441
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 12440 12446
imp 12447 89
imp 12448 89
imp 11172 12449
imp 12450 89
imp 12451 89
imp 252 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
* 299 337
s 12461
+ 12462 1
= 12463 4400
imp 12464 89
all 12465
imp 12466 89
+ 4405 12461
= 17 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12467 12473
imp 12474 89
imp 12475 89
imp 4398 12476
imp 12477 89
imp 12478 89
imp 252 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
= 112 245
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 243 12492
imp 12493 89
= 234 284
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 282 12499
imp 12500 89
imp 11306 12501
imp 11169 12502
all 12503
all 12504
= 112 12441
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12440 12510
imp 12511 89
imp 12512 89
imp 12505 12513
imp 12514 89
imp 12515 89
imp 12494 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
spec 12485 5 2201
spec 12519 1 2201
= 237 11761
imp 12524 89
all 12525
imp 12526 89
+ 11766 51
= 127 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12527 12533
imp 12534 89
= 456 376
imp 12536 89
all 12537
imp 12538 89
= 456 338
imp 12540 89
all 12541
imp 12542 89
* 51 127
s 12544
= 7 12545
imp 12546 89
all 12547
imp 12548 89
* 1 12545
+ 12550 5
= 234 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12549 12556
imp 12557 89
imp 12558 11758
imp 12543 12559
spec 12384 0 2201
spec 12560 51 12561
spec 460 234 2201
mp 12539 12562 12563
mp 12535 12564 2201
mp 252 2201 12565
= 5 337
imp 12567 89
* 276 234
s 12569
= 275 12570
imp 12571 89
all 12572
imp 12573 89
* 1 12570
+ 12575 273
= 375 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 12574 12581
imp 12582 89
= 4381 299
imp 12584 89
all 12585
imp 12586 89
= 3357 1043
imp 12588 89
all 12589
imp 12590 89
* 3356 375
s 12592
= 7 12593
imp 12594 89
all 12595
imp 12596 89
* 1 12593
+ 12598 5
= 337 12599
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 12597 12604
imp 12605 89
* 3356 127
s 12607
= 7 12608
imp 12609 89
all 12610
imp 12611 89
* 1 12608
+ 12613 5
= 234 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12612 12619
imp 12620 89
imp 12606 12621
imp 12591 12622
imp 915 12381
imp 4395 12624
all 12625
spec 12626 6 2201
spec 12623 58 12627
= 3357 6
imp 12629 89
all 12630
imp 12631 89
imp 11471 12632
spec 175 6 2201
spec 12633 337 12634
mp 369 12635 2201
mp 12587 12628 12636
= 374 327
imp 12638 89
all 12639
imp 12640 89
* 373 375
s 12642
= 7 12643
imp 12644 89
all 12645
imp 12646 89
* 1 12643
+ 12648 5
= 337 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 12647 12654
imp 12655 89
= 11422 12593
imp 12657 89
all 12658
imp 12659 89
+ 12598 10882
= 337 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 12660 12666
imp 12667 89
imp 12656 12668
imp 12641 12669
* 276 337
s 12671
= 275 12672
imp 12673 89
all 12674
imp 12675 89
* 1 12672
+ 12677 273
= 298 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12676 12683
imp 12684 89
imp 915 12685
imp 257 12686
all 12687
spec 12688 5 2201
spec 12670 1 12689
mp 369 12690 2201
all 12626
imp 1917 948
all 12693
all 12694
= 374 1043
imp 12696 89
all 12697
imp 12698 89
imp 842 12656
imp 12699 12700
imp 12695 12701
* 168 327
s 12703
= 7 12704
imp 12705 89
all 12706
imp 12707 89
* 1 12704
+ 12709 5
= 253 12710
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12708 12715
imp 12716 89
imp 12717 915
imp 1583 12718
all 12719
all 12720
imp 12381 915
imp 4395 12722
imp 12721 12723
all 12724
* 168 253
s 12726
= 7 12727
imp 12728 89
all 12729
imp 12730 89
* 1 12727
+ 12732 5
= 1035 12733
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12731 12738
imp 12739 89
imp 12740 947
imp 734 12741
all 12742
all 12743
imp 749 947
imp 955 12745
imp 12744 12746
all 12747
all 12748
* 168 1035
s 12750
= 7 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 5
= 1156 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
= 253 742
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 740 12769
imp 12770 89
imp 12764 12771
imp 734 12772
all 12773
all 12774
= 298 861
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 859 12780
imp 12781 89
imp 12782 12717
imp 955 12783
imp 12775 12784
all 12785
all 12786
all 12787
* 168 1156
s 12789
= 7 12790
imp 12791 89
all 12792
imp 12793 89
* 1 12790
+ 12795 5
= 1119 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 12794 12801
imp 12802 89
imp 12803 749
imp 734 12804
all 12805
all 12806
imp 962 12740
imp 955 12808
imp 12807 12809
all 12810
all 12811
all 12812
all 12813
= 1148 940
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 938 12819
imp 12820 89
imp 12821 749
imp 734 12822
all 12823
all 12824
= 1156 742
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 740 12830
imp 12831 89
imp 962 12832
imp 955 12833
imp 12825 12834
all 12835
all 12836
all 12837
all 12838
all 12839
spec 971 234 2201
spec 12840 127 12841
spec 12814 112 12842
spec 12788 17 12843
spec 12749 338 12844
spec 12725 5 12845
spec 12702 1 12846
mp 12692 12847 2201
mp 11094 12848 2201
mp 272 12849 2201
mp 12381 12691 12850
mp 12583 12637 12851
intro 12852
= 25 298
imp 12854 89
all 12855
imp 12856 89
imp 5250 89
imp 12858 11471
imp 121 12859
spec 210 5 2201
spec 12860 337 12861
= 374 6
imp 12863 89
all 12864
imp 12865 89
imp 12866 121
spec 492 5 2201
spec 12867 337 12868
mp 11094 12869 2201
mp 12857 12862 12870
mp 12568 12871 2201
mp 369 12853 12872
mp 291 2201 12873
intro 12874
* 6 17
s 12876
+ 12877 1
s 6
* 12879 127
s 12880
= 12878 12881
imp 12882 89
all 12883
imp 12884 89
* 1 12881
+ 12886 12876
= 234 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12885 12892
imp 12893 89
subst 5140 5 337 2201 5402
+ 1045 1
* 1921 127
s 12897
= 12896 12898
imp 12899 89
all 12900
imp 12901 89
* 1 12898
+ 12903 1044
= 234 12904
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 12902 12909
imp 12910 89
= 7 6962
imp 12912 89
all 12913
imp 12914 89
* 1 6962
+ 12916 5
= 127 12917
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 12915 12922
imp 12923 89
= 1097 6962
imp 12925 89
all 12926
imp 12927 89
+ 12916 337
= 127 12929
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12928 12934
imp 12935 89
= 2520 6989
imp 12937 89
all 12938
imp 12939 89
* 1 6989
+ 12941 298
= 234 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 12940 12947
imp 12948 89
= 7 6989
imp 12950 89
all 12951
imp 12952 89
+ 12941 5
= 234 12954
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 12953 12959
imp 12960 89
imp 12961 10692
imp 12949 12962
= 169 7016
imp 12964 89
all 12965
imp 12966 89
* 1 7016
+ 12968 17
= 375 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 12967 12974
imp 12975 89
= 7 7016
imp 12977 89
all 12978
imp 12979 89
+ 12968 5
= 375 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12980 12986
imp 12987 89
imp 12988 104
imp 12976 12989
all 12990
= 169 12643
imp 12992 89
all 12993
imp 12994 89
+ 12648 17
= 337 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 12995 13001
imp 13002 89
imp 12656 104
imp 13003 13004
all 13005
all 13006
= 298 685
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 683 13012
imp 13013 89
= 298 835
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 834 13019
imp 13020 89
imp 13021 104
imp 13014 13022
all 13023
all 13024
all 13025
spec 848 112 2201
spec 13026 17 13027
spec 13007 337 13028
spec 12991 375 13029
spec 12963 1 13030
* 299 234
s 13032
= 1097 13033
imp 13034 89
all 13035
imp 13036 89
* 1 13033
+ 13038 337
= 375 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13037 13044
imp 13045 89
= 2520 299
imp 13047 89
all 13048
imp 13049 89
= 2658 1043
imp 13051 89
all 13052
imp 13053 89
* 1043 375
s 13055
= 7 13056
imp 13057 89
all 13058
imp 13059 89
* 1 13056
+ 13061 5
= 337 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13060 13067
imp 13068 89
imp 13069 12961
imp 13054 13070
spec 12626 337 2201
spec 13071 375 13072
spec 92 338 2201
mp 13050 13073 13074
mp 13046 13075 2201
mp 12936 13031 13076
= 169 648
imp 13078 89
all 13079
imp 13080 89
* 1 648
+ 13082 17
= 234 13083
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 13081 13088
imp 13089 89
subst 13090 5 337 2201 2201
mp 12924 13077 13091
subst 12911 375 1 13092 2201
subst 12894 337 5 12895 13093
mp 291 2201 13094
intro 13095
mp 12568 12875 13096
intro 13097
dne 13098
intro 13099
intro 13100
gen 13101
gen 13102
mp 11097 2201 13103
mp 12356 13104 2201
intro 13105
mp 12359 12566 13106
intro 13107
mp 12362 12523 13108
intro 13109
mp 12521 12522 13110
intro 13111
intro 13112
mp 12385 2201 2201
intro 13114
intro 13115
mp 12387 2201 13116
intro 13117
dne 13118
mp 12385 13113 13119
intro 13120
mp 12356 2201 2201
intro 13122
intro 13123
mp 12387 2201 13124
intro 13125
dne 13126
mp 12356 13121 13127
intro 13128
mp 12388 13129 2201
mp 12487 2201 13130
intro 13131
gen 13132
mp 12390 2201 13133
intro 13134
dne 13135
mp 12460 2201 13136
intro 13137
gen 13138
mp 12393 12433 13139
intro 13140
dne 13141
intro 13142
mp 896 2201 2201
intro 13144
intro 13145
mp 977 2201 13146
intro 13147
dne 13148
mp 896 13143 13149
intro 13150
mp 975 2201 2201
intro 13152
intro 13153
mp 977 2201 13154
intro 13155
dne 13156
mp 975 13151 13157
intro 13158
mp 978 2201 2201
intro 13160
intro 13161
mp 980 2201 13162
intro 13163
dne 13164
mp 978 13159 13165
intro 13166
mp 980 2201 11709
intro 13168
dne 13169
mp 252 13167 13170
intro 13171
mp 981 13172 2201
mp 12368 2201 13173
intro 13174
gen 13175
mp 983 2201 13176
intro 13177
dne 13178
mp 12341 2201 13179
intro 13180
gen 13181
mp 986 2201 13182
intro 13183
dne 13184
intro 13185
gen 13186
gen 13187
mp 1028 12314 13188
intro 13189
* 373 337
s 13191
= 7 13192
imp 13193 89
all 13194
imp 13195 89
* 1 13192
+ 13197 5
= 298 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13196 13203
imp 13204 89
imp 13205 89
all 13206
imp 947 89
all 13208
imp 13209 89
= 253 265
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 263 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
all 13220
spec 559 375 2201
spec 13221 234 13222
spec 13210 5 13223
= 169 13192
imp 13225 89
all 13226
imp 13227 89
+ 13197 17
= 298 13229
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 13228 13234
imp 13235 89
* 335 298
s 13237
= 7 13238
imp 13239 89
all 13240
imp 13241 89
* 1 13238
+ 13243 5
= 327 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 13242 13249
imp 13250 89
* 335 375
s 13252
= 169 13253
imp 13254 89
all 13255
imp 13256 89
* 1 13253
+ 13258 17
= 337 13259
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 13257 13264
imp 13265 89
= 7 13253
imp 13267 89
all 13268
imp 13269 89
+ 13258 5
= 337 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13270 13276
imp 13277 89
imp 13278 104
imp 13266 13279
* 296 337
s 13281
= 169 13282
imp 13283 89
all 13284
imp 13285 89
* 1 13282
+ 13287 17
= 298 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13286 13293
imp 13294 89
= 7 13282
imp 13296 89
all 13297
imp 13298 89
+ 13287 5
= 298 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13299 13305
imp 13306 89
imp 13307 104
imp 13295 13308
all 13309
* 373 298
s 13311
= 169 13312
imp 13313 89
all 13314
imp 13315 89
* 1 13312
+ 13317 17
= 327 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13316 13323
imp 13324 89
= 7 13312
imp 13326 89
all 13327
imp 13328 89
+ 13317 5
= 327 13330
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
imp 13329 13335
imp 13336 89
imp 13337 104
imp 13325 13338
all 13339
all 13340
= 253 685
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 683 13346
imp 13347 89
= 253 835
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 834 13353
imp 13354 89
imp 13355 104
imp 13348 13356
all 13357
all 13358
all 13359
spec 848 234 2201
spec 13360 127 13361
spec 13341 17 13362
spec 13310 1 13363
spec 13280 5 13364
imp 13251 13278
imp 1577 13366
imp 900 12718
all 13368
spec 13369 17 2201
spec 13367 1 13370
mp 1911 13371 2201
mp 13205 13372 2201
mp 11421 13365 13373
mp 11597 13374 2201
subst 13251 1 5 13375 2201
mp 13236 2201 13376
intro 13377
gen 13378
mp 13207 13224 13379
intro 13380
dne 13381
intro 13382
intro 13383
intro 13384
gen 13385
gen 13386
gen 13387
gen 13388
gen 13389
gen 13390
gen 13391
mp 972 13190 13392
intro 13393
imp 587 508
imp 469 13395
all 13396
+ 234 17
+ 13398 1
= 13399 5
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 13397 13404
imp 13405 89
imp 13406 89
imp 469 13407
imp 13408 89
imp 13409 89
all 13410
+ 1771 1
= 13412 5
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 511 13417
imp 13418 89
imp 13419 89
imp 469 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
spec 521 113 2201
spec 13425 5 13426
imp 947 272
imp 1372 13428
all 13429
all 13430
imp 13431 89
imp 1425 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 915 868
imp 900 13441
all 13442
all 13443
imp 13444 89
all 13445
= 3767 5
imp 13447 89
all 13448
imp 13449 89
imp 4516 508
imp 469 13451
all 13452
= 1104 5
imp 13454 89
all 13455
imp 13456 89
imp 947 868
imp 1372 13458
all 13459
all 13460
imp 13461 89
all 13462
imp 13463 89
imp 13457 13464
imp 13453 13465
imp 469 13466
imp 12717 868
imp 734 13468
all 13469
all 13470
imp 13471 89
all 13472
imp 13473 89
imp 12133 13474
imp 511 13475
imp 469 13476
all 13477
= 1035 742
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 740 13483
imp 13484 89
imp 13485 868
imp 734 13486
all 13487
all 13488
imp 13489 89
all 13490
imp 13491 89
imp 11467 13492
imp 511 13493
imp 469 13494
all 13495
all 13496
spec 881 127 2201
spec 13497 112 13498
spec 13478 17 13499
spec 13467 1 13500
mp 469 13501 2201
mp 13397 13502 2201
= 3767 13398
imp 13504 89
all 13505
imp 13506 89
= 1104 1771
imp 13508 89
all 13509
imp 13510 89
imp 13416 13457
imp 13511 13512
= 2527 17
imp 13514 89
all 13515
imp 13516 89
imp 108 12133
imp 13517 13518
all 13519
spec 125 127 2201
spec 13520 8269 13521
spec 13513 1 13522
= 8269 8269
spec 13505 5 2201
refl 8269
law 13526
mp 13524 13525 13527
intro 13528
mp 13507 13523 13529
mp 13403 13530 2201
mp 13450 13503 13531
imp 12717 272
imp 369 13533
all 13534
all 13535
imp 13536 89
imp 5643 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
= 336 12272
imp 13546 89
all 13547
imp 13548 89
* 1 12272
+ 13550 127
= 5 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 13549 13556
imp 13557 89
= 127 12374
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 12372 13563
imp 13564 89
= 112 12374
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 12372 13570
imp 13571 89
imp 13565 13572
imp 1372 13573
all 13574
all 13575
imp 13576 89
imp 13558 13577
imp 13578 89
imp 13579 89
all 13580
imp 4516 639
imp 469 13582
all 13583
= 8 375
imp 13585 89
all 13586
imp 13587 89
imp 13588 720
imp 469 13589
all 13590
* 376 127
s 13592
= 169 13593
imp 13594 89
all 13595
imp 13596 89
* 1 13593
+ 13598 17
= 5 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13597 13604
imp 13605 89
= 234 742
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 740 13611
imp 13612 89
imp 13613 756
imp 369 13614
all 13615
all 13616
imp 13617 89
imp 13606 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 504 13623
imp 13591 13624
imp 716 13625
imp 504 591
imp 469 13627
all 13628
= 5 11590
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 11589 13634
imp 13635 89
= 375 908
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 906 13641
imp 13642 89
= 112 908
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 906 13648
imp 13649 89
imp 13643 13650
imp 734 13651
all 13652
all 13653
imp 13654 89
imp 13636 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 587 13660
imp 13629 13661
imp 583 13662
all 13663
spec 772 1 2201
spec 771 5 13665
spec 13664 112 13666
spec 13626 17 13667
mp 465 13668 2201
mp 13584 13669 2201
= 13412 17
imp 13671 89
all 13672
imp 13673 89
= 113 1771
imp 13675 89
all 13676
imp 13677 89
= 128 4681
imp 13679 89
all 13680
imp 13681 89
+ 4681 1
= 13683 5
imp 13684 89
all 13685
imp 13686 89
imp 13687 853
imp 13682 13688
= 3767 17
imp 13690 89
all 13691
imp 13692 89
imp 108 13450
imp 13693 13694
all 13695
spec 125 17 2201
spec 13696 13398 13697
spec 13689 5 13698
+ 17 234
= 13700 13398
spec 13676 234 2201
+ 1 112
= 113 13703
spec 15 17 2201
spec 13704 234 13705
mp 13701 13702 13706
intro 13707
mp 13678 13699 13708
mp 13674 13709 2201
mp 117 13670 13710
= 2626 340
imp 13712 89
all 13713
imp 13714 89
+ 345 375
= 17 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13715 13721
imp 13722 89
imp 12740 272
imp 331 13724
all 13725
all 13726
imp 13727 89
imp 13723 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
spec 13734 1 2201
imp 947 13572
imp 1372 13738
all 13739
all 13740
imp 13741 89
imp 13558 13742
imp 13743 89
spec 13540 17 2201
mp 13558 2201 2201
= 234 12649
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 12647 13751
imp 13752 89
= 127 12649
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 12647 13758
imp 13759 89
imp 13753 13760
imp 4257 13761
= 234 908
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 906 13767
imp 13768 89
imp 13643 13769
imp 331 13770
all 13771
spec 13772 5 2201
spec 13762 1 13773
mp 1372 13774 2201
* 373 327
s 13776
= 7 13777
imp 13778 89
all 13779
imp 13780 89
* 1 13777
+ 13782 5
= 253 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13781 13788
imp 13789 89
imp 13790 13753
imp 4257 13791
imp 12740 13643
imp 331 13793
all 13794
spec 13795 5 2201
spec 13792 1 13796
mp 1372 13797 2201
mp 947 13798 2201
mp 13565 13775 13799
intro 13800
intro 13801
gen 13802
gen 13803
mp 13741 13746 13804
intro 13805
mp 13744 13745 13806
intro 13807
mp 13542 13737 13808
intro 13809
intro 13810
mp 13576 2201 2201
intro 13812
intro 13813
mp 13578 2201 13814
intro 13815
dne 13816
mp 13576 13811 13817
intro 13818
intro 13746
intro 13820
mp 13578 2201 13821
intro 13822
dne 13823
mp 13558 13819 13824
intro 13825
mp 13579 13826 2201
mp 13736 2201 13827
intro 13828
gen 13829
mp 13581 13711 13830
intro 13831
dne 13832
mp 13545 2201 13833
intro 13834
gen 13835
mp 13446 13532 13836
intro 13837
dne 13838
intro 13839
mp 13403 2201 2201
intro 13841
intro 13842
mp 13405 2201 13843
intro 13844
dne 13845
mp 13403 13840 13846
intro 13847
mp 13397 2201 2201
intro 13849
intro 13850
mp 13405 2201 13851
intro 13852
dne 13853
mp 13397 13848 13854
intro 13855
mp 13406 2201 2201
intro 13857
intro 13858
mp 13408 2201 13859
intro 13860
dne 13861
mp 13406 13856 13862
intro 13863
mp 469 2201 2201
intro 13865
intro 13866
mp 13408 2201 13867
intro 13868
dne 13869
mp 469 13864 13870
intro 13871
mp 13409 13872 2201
mp 13440 2201 13873
intro 13874
gen 13875
mp 13411 13427 13876
intro 13877
dne 13878
gen 13879
gen 13880
gen 13881
gen 13882
mp 932 13394 13883
intro 13884
= 169 127
imp 13886 89
all 13887
imp 13888 89
imp 915 13572
imp 13889 13890
all 13891
all 13892
imp 13893 89
all 13894
imp 13895 89
imp 504 13896
all 13897
spec 13897 5 2201
spec 92 5 2201
mp 5592 13899 13900
intro 13901
= 169 335
imp 13903 89
all 13904
imp 13905 89
imp 13906 13890
all 13907
all 13908
imp 13909 89
all 13910
imp 13911 89
imp 646 13912
imp 13897 13913
all 13914
imp 440 869
all 13916
all 13917
imp 13918 89
all 13919
imp 13920 89
imp 11879 13921
ind 13897
= 0 265
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 263 13928
imp 13929 89
imp 12381 13930
imp 440 13931
all 13932
all 13933
spec 13919 0 2201
spec 181 5 2201
imp 97 11471
imp 11912 13937
spec 11476 0 11477
spec 13938 5 13939
mp 440 13940 2201
spec 97 5 2201
mp 11879 13941 13942
mp 5587 13936 13943
intro 13944
dne 13945
intro 13946
intro 13947
gen 13948
gen 13949
mp 13934 13935 13950
intro 13951
intro 13952
mp 13922 13923 13953
mp 504 2201 2201
= 169 296
imp 13956 89
all 13957
imp 13958 89
imp 947 756
imp 13959 13960
all 13961
all 13962
imp 13963 89
all 13964
imp 13965 89
imp 12656 89
all 13967
imp 915 89
all 13969
imp 13970 89
= 327 265
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 263 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
all 13981
spec 559 234 2201
spec 13982 127 13983
spec 13971 5 13984
imp 12717 13650
imp 991 13986
all 13987
all 13988
imp 13989 89
all 13990
imp 13991 89
* 335 234
s 13993
= 169 13994
imp 13995 89
all 13996
imp 13997 89
* 1 13994
+ 13999 17
= 5 14000
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 13998 14005
imp 14006 89
imp 13769 13650
imp 900 14008
all 14009
all 14010
imp 14011 89
imp 14007 14012
imp 14013 89
imp 14014 89
all 14015
= 59 375
imp 14017 89
all 14018
imp 14019 89
imp 4516 14020
imp 469 14021
all 14022
* 296 375
s 14024
= 169 14025
imp 14026 89
all 14027
imp 14028 89
* 1 14025
+ 14030 17
= 5 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14029 14036
imp 14037 89
= 375 940
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 938 14043
imp 14044 89
= 112 940
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 938 14050
imp 14051 89
imp 14045 14052
imp 1372 14053
all 14054
all 14055
imp 14056 89
imp 14038 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 4516 14062
imp 14023 14063
imp 2446 14064
= 456 375
imp 14066 89
all 14067
imp 14068 89
= 59 337
imp 14070 89
all 14071
imp 14072 89
imp 504 14073
imp 469 14074
all 14075
= 5 13229
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 13228 14081
imp 14082 89
= 337 12710
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 12708 14088
imp 14089 89
= 112 12710
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 12708 14095
imp 14096 89
imp 14090 14097
imp 734 14098
all 14099
all 14100
imp 14101 89
imp 14083 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 13588 14107
imp 14076 14108
imp 14069 14109
all 14110
= 298 742
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 740 14116
imp 14117 89
imp 14118 756
imp 734 14119
all 14120
all 14121
imp 14122 89
imp 730 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 504 14128
imp 723 14129
imp 716 14130
all 14131
all 14132
spec 772 5 2201
spec 14133 112 14134
spec 14111 17 14135
spec 14065 1 14136
mp 583 14137 2201
= 8 337
imp 14139 89
all 14140
imp 14141 89
imp 14142 14020
imp 469 14143
spec 14144 1 2201
mp 469 14145 2201
imp 13450 108
imp 3628 14147
spec 125 1 2201
spec 124 112 14149
spec 14148 234 14150
mp 587 14151 2201
mp 3947 14152 2201
mp 13588 14146 14153
intro 14154
intro 14155
gen 14156
mp 594 14138 14157
= 2527 127
imp 14159 89
all 14160
imp 14161 89
imp 11467 108
imp 12857 14163
spec 124 375 14149
spec 14164 112 14165
* 335 337
s 14167
= 7 14168
imp 14169 89
all 14170
imp 14171 89
* 1 14168
+ 14173 5
= 298 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 14172 14179
imp 14180 89
= 8 298
imp 14182 89
all 14183
imp 14184 89
imp 14181 14185
= 8 327
imp 14187 89
all 14188
imp 14189 89
imp 947 14190
all 14191
= 8 253
imp 14193 89
all 14194
imp 14195 89
imp 13217 14196
all 14197
all 14198
spec 777 375 2201
spec 14199 234 14200
spec 14192 17 14201
spec 14186 1 14202
mp 12656 14203 2201
mp 14142 14166 14204
mp 14162 14205 2201
mp 587 14158 14206
imp 12740 14052
imp 6768 14208
all 14209
all 14210
imp 14211 89
all 14212
imp 14213 89
spec 14212 1 2201
= 5 234
imp 14216 89
= 374 337
imp 14218 89
all 14219
imp 14220 89
= 375 13330
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 13329 14226
imp 14227 89
= 127 13330
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
imp 13329 14233
imp 14234 89
imp 14228 14235
imp 14221 14236
= 234 12710
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 12708 14242
imp 14243 89
imp 14090 14244
imp 369 14245
all 14246
spec 14247 5 2201
spec 14237 1 14248
mp 900 14249 2201
* 373 253
s 14251
= 7 14252
imp 14253 89
all 14254
imp 14255 89
* 1 14252
+ 14257 5
= 1035 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14256 14263
imp 14264 89
imp 14265 14228
imp 14221 14266
imp 12764 14090
imp 369 14268
all 14269
spec 14270 5 2201
spec 14267 1 14271
mp 900 14272 2201
mp 12717 14273 2201
mp 13769 14250 14274
intro 14275
spec 12860 234 12861
spec 12867 234 12868
mp 991 14278 2201
mp 3733 14277 14279
mp 14217 14280 2201
mp 900 14276 14281
mp 13650 2201 14282
intro 14283
* 6 298
s 14285
= 169 14286
imp 14287 89
all 14288
imp 14289 89
* 1 14286
+ 14291 17
= 127 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14290 14297
imp 14298 89
subst 5140 5 234 2201 5402
* 376 327
s 14301
= 7 14302
imp 14303 89
all 14304
imp 14305 89
* 1 14302
+ 14307 5
= 253 14308
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 14306 14313
imp 14314 89
* 338 298
s 14316
= 7 14317
imp 14318 89
all 14319
imp 14320 89
* 1 14317
+ 14322 5
= 127 14323
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 14321 14328
imp 14329 89
= 336 14302
imp 14331 89
all 14332
imp 14333 89
+ 14307 127
= 253 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14334 14340
imp 14341 89
* 338 253
s 14343
= 297 14344
imp 14345 89
all 14346
imp 14347 89
* 1 14344
+ 14349 234
= 1035 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14348 14355
imp 14356 89
= 7 14344
imp 14358 89
all 14359
imp 14360 89
+ 14349 5
= 1035 14362
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
imp 14361 14367
imp 14368 89
imp 14369 5965
imp 14357 14370
* 299 1035
s 14372
= 169 14373
imp 14374 89
all 14375
imp 14376 89
* 1 14373
+ 14378 17
= 1156 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14377 14384
imp 14385 89
= 7 14373
imp 14387 89
all 14388
imp 14389 89
+ 14378 5
= 1156 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14390 14396
imp 14397 89
imp 14398 104
imp 14386 14399
all 14400
* 373 1156
s 14402
= 169 14403
imp 14404 89
all 14405
imp 14406 89
* 1 14403
+ 14408 17
= 1119 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14407 14414
imp 14415 89
= 7 14403
imp 14417 89
all 14418
imp 14419 89
+ 14408 5
= 1119 14421
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
imp 14420 14426
imp 14427 89
imp 14428 104
imp 14416 14429
all 14430
all 14431
= 1148 685
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 683 14437
imp 14438 89
= 1148 835
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 834 14444
imp 14445 89
imp 14446 104
imp 14439 14447
all 14448
all 14449
all 14450
spec 848 327 2201
spec 14451 298 14452
spec 14432 234 14453
spec 14401 112 14454
spec 14371 1 14455
mp 14342 14456 2201
mp 14315 14457 2201
subst 14330 112 1 14458 2201
intro 14459
* 6 253
s 14461
= 169 14462
imp 14463 89
all 14464
imp 14465 89
* 1 14462
+ 14467 17
= 1035 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14466 14473
imp 14474 89
subst 10732 234 5 14300 10793
subst 14475 5 234 14476 2201
mp 14315 14460 14477
subst 14299 234 5 14300 14478
mp 13650 2201 14479
intro 14480
mp 14217 14284 14481
intro 14482
dne 14483
intro 14484
intro 14485
gen 14486
gen 14487
mp 13989 14215 14488
intro 14489
intro 14490
mp 14011 2201 2201
intro 14492
intro 14493
mp 14013 2201 14494
intro 14495
dne 14496
mp 14011 14491 14497
intro 14498
mp 14007 2201 2201
intro 14500
intro 14501
mp 14013 2201 14502
intro 14503
dne 14504
mp 14007 14499 14505
intro 14506
mp 14014 14507 2201
mp 14214 2201 14508
intro 14509
gen 14510
mp 14016 14207 14511
intro 14512
dne 14513
mp 13992 2201 14514
intro 14515
gen 14516
mp 13968 13985 14517
intro 14518
dne 14519
mp 13966 2201 14520
intro 14521
gen 14522
mp 13895 13955 14523
intro 14524
dne 14525
intro 14526
= 25 168
imp 14528 89
all 14529
imp 14530 89
imp 186 108
imp 14531 14532
spec 124 193 14149
spec 14533 17 14534
spec 102 1 2201
mp 102 14535 14536
mp 646 14537 2201
mp 504 14527 14538
intro 14539
intro 14540
gen 14541
mp 13915 13954 14542
mp 13898 13902 14543
intro 14544
intro 14545
intro 14546
gen 14547
gen 14548
gen 14549
gen 14550
mp 882 13885 14551
intro 14552
+ 693 5
= 14554 234
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 834 14559
imp 14560 89
+ 693 17
= 14562 234
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 683 14567
imp 14568 89
= 374 13994
imp 14570 89
all 14571
imp 14572 89
* 13994 1
+ 14574 112
= 14575 375
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 14573 14580
imp 14581 89
= 7 13994
imp 14583 89
all 14584
imp 14585 89
+ 14574 5
= 14587 375
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14586 14592
imp 14593 89
imp 14594 5250
imp 14582 14595
* 14025 1
+ 14597 17
= 14598 337
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14029 14603
imp 14604 89
= 7 14025
imp 14606 89
all 14607
imp 14608 89
+ 14597 5
= 14610 337
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14609 14615
imp 14616 89
imp 14617 104
imp 14605 14618
all 14619
= 805 298
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 804 14625
imp 14626 89
= 528 298
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 526 14632
imp 14633 89
imp 14634 104
imp 14627 14635
all 14636
all 14637
spec 824 127 2201
spec 14638 258 14639
spec 14620 5 14640
spec 14596 1 14641
+ 13999 5
= 375 14643
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 14586 14648
imp 14649 89
imp 14650 14594
* 736 1
+ 14652 5
= 14653 337
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 740 14658
imp 14659 89
imp 749 14660
all 14661
= 298 265
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 263 14667
imp 14668 89
= 542 298
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 263 14674
imp 14675 89
imp 14669 14676
all 14677
all 14678
spec 829 127 2201
spec 14679 112 14680
spec 14662 17 14681
spec 14651 5 14682
mp 692 14683 2201
mp 14569 14642 14684
spec 14651 1 14682
mp 842 14686 2201
mp 14561 14685 14687
intro 14688
intro 14689
gen 14690
gen 14691
gen 14692
gen 14693
gen 14694
mp 849 14553 14695
intro 14696
mp 263 2201 2201
intro 14698
intro 14699
mp 271 2201 14700
intro 14701
dne 14702
mp 263 2201 14703
mp 269 2201 2201
intro 14705
intro 14706
mp 271 2201 14707
intro 14708
dne 14709
spec 14564 1 2201
* 651 5
+ 14712 17
= 14713 1
subst 2499 127 265 2201 2501
= 14713 42
= 693 684
spec 66 259 2201
spec 14717 1 14718
refl 542
law 14720
subst 14716 541 264 14719 14721
subst 14714 265 127 14715 14722
mp 543 14711 14723
intro 14724
mp 14566 2201 14725
intro 14726
gen 14727
mp 268 14710 14728
intro 14729
dne 14730
mp 546 14704 14731
intro 14732
intro 14733
gen 14734
gen 14735
gen 14736
gen 14737
mp 830 14697 14738
intro 14739
imp 791 89
all 14741
+ 786 17
= 787 14743
= 10911 13703
imp 14745 5906
spec 10919 17 10920
spec 14746 786 14747
+ 8115 127
= 14749 1
+ 6956 112
+ 8115 112
= 14751 14752
imp 504 5250
imp 121 14754
spec 214 5 2201
spec 14755 1 14756
= 374 296
imp 14758 89
all 14759
imp 14760 89
+ 1376 112
= 14762 375
+ 6956 127
= 14764 375
imp 14765 204
imp 14763 14766
imp 4017 14767
+ 377 127
= 14769 337
+ 8508 234
= 14771 337
imp 14772 204
imp 14770 14773
imp 4154 14774
all 14775
= 2626 299
imp 14777 89
all 14778
imp 14779 89
+ 339 234
= 14781 298
+ 8352 17
= 14783 298
imp 14784 204
imp 14782 14785
imp 14780 14786
all 14787
all 14788
+ 300 112
= 14790 327
* 299 1
+ 14792 17
= 14793 327
imp 14794 204
imp 14791 14795
imp 5036 14796
all 14797
all 14798
all 14799
= 787 253
= 790 253
imp 14802 204
imp 14801 14803
imp 785 14804
all 14805
all 14806
all 14807
all 14808
spec 799 234 2201
spec 14809 127 14810
spec 14800 17 14811
spec 14789 112 14812
spec 14776 1 14813
spec 14768 5 14814
mp 14761 14815 2201
mp 791 14816 2201
mp 788 14817 2201
mp 108 14757 14818
= 14749 375
= 14751 375
imp 14821 504
imp 14820 14822
imp 4679 14823
+ 377 234
= 14825 337
+ 8508 127
= 14827 337
imp 14828 204
imp 14826 14829
imp 4809 14830
all 14831
+ 339 375
= 14833 298
imp 14834 14785
imp 4933 14835
all 14836
all 14837
spec 14800 112 14811
spec 14838 17 14839
spec 14832 5 14840
spec 14824 1 14841
mp 785 14842 2201
mp 788 14843 2201
mp 791 14844 2201
mp 204 14819 14845
subst 5140 5 1 14846 5402
subst 2245 1 5 14847 2247
refl 14743
law 14849
subst 14753 5 1 14848 14850
= 1 14762
refl 790
law 14853
subst 14852 790 234 2201 14854
subst 10781 790 14743 14851 14855
subst 14750 234 14743 14856 2201
mp 14744 14748 14857
mp 4495 2201 14858
intro 14859
gen 14860
mp 14742 2201 14861
intro 14862
dne 14863
mp 37 2201 14864
intro 14865
gen 14866
mp 808 2201 14867
intro 14868
dne 14869
intro 14870
mp 816 2201 2201
intro 14872
intro 14873
mp 818 2201 14874
intro 14875
dne 14876
mp 816 14871 14877
intro 14878
mp 526 2201 2201
intro 14880
intro 14881
mp 818 2201 14882
intro 14883
dne 14884
mp 526 14879 14885
intro 14886
mp 819 14887 2201
intro 14888
mp 809 2201 2201
intro 14890
intro 14891
mp 811 2201 14892
intro 14893
dne 14894
mp 809 14889 14895
intro 14896
mp 804 2201 2201
intro 14898
intro 14899
mp 811 2201 14900
intro 14901
dne 14902
mp 804 14897 14903
intro 14904
mp 812 14905 2201
intro 14906
intro 14907
gen 14908
gen 14909
gen 14910
gen 14911
mp 825 14740 14912
intro 14913
s 14749
+ 14915 1
= 14916 14749
imp 14917 89
all 14918
imp 14919 89
spec 181 787 2201
+ 14762 1
= 14922 14749
imp 14923 89
all 14924
imp 14925 89
= 14916 14762
imp 14927 89
all 14928
imp 14929 89
+ 8118 234
s 14931
+ 14932 1
+ 8114 127
= 14933 14934
imp 14935 89
all 14936
imp 14937 89
+ 14934 1
= 14939 5
imp 14940 89
all 14941
imp 14942 89
= 14933 5
imp 14944 89
all 14945
imp 14946 89
imp 14943 14947
imp 14938 14948
* 338 127
+ 14950 375
s 14951
+ 14952 1
= 14953 17
imp 14954 89
all 14955
imp 14956 89
= 14953 5
imp 14958 89
all 14959
imp 14960 89
imp 108 14961
imp 14957 14962
all 14963
s 787
spec 125 14965 2201
spec 14964 790 14966
spec 14949 787 14967
+ 8115 296
+ 14969 1
= 14970 14762
imp 14971 89
all 14972
imp 14973 89
= 14916 14969
imp 14975 89
all 14976
imp 14977 89
+ 8118 376
= 14933 14979
imp 14980 89
all 14981
imp 14982 89
+ 14979 1
= 14984 5
imp 14985 89
all 14986
imp 14987 89
imp 14988 14947
imp 14983 14989
+ 786 335
spec 14964 14991 14966
spec 14990 790 14992
+ 8115 335
+ 14994 1
= 14995 14969
imp 14996 89
all 14997
imp 14998 89
= 14916 14994
imp 15000 89
all 15001
imp 15002 89
+ 8118 296
= 14933 15004
imp 15005 89
all 15006
imp 15007 89
+ 15004 1
= 15009 5
imp 15010 89
all 15011
imp 15012 89
imp 15013 14947
imp 15008 15014
+ 786 373
spec 14964 15016 14966
spec 15015 14991 15017
= 14965 15016
= 14915 1
imp 15020 14947
spec 110 14965 2201
spec 15021 15016 15022
= 1 14994
addS 786 112
law 15025
refl 15016
law 15027
subst 15024 15016 14965 15026 15028
mp 15019 15023 15029
mp 15003 15018 15030
+ 8115 1
= 15032 8115
imp 15033 89
all 15034
imp 15035 89
+ 8118 1
= 15037 8118
imp 15038 89
all 15039
imp 15040 89
+ 8118 5
= 15009 15042
imp 15043 89
all 15044
imp 15045 89
imp 4511 15046
imp 15041 15047
+ 14950 1
= 15049 14950
imp 15050 89
all 15051
imp 15052 89
+ 14950 17
+ 15054 1
+ 14950 5
= 15055 15056
imp 15057 89
all 15058
imp 15059 89
imp 108 15060
imp 15053 15061
all 15062
+ 13032 1
= 15064 112
imp 15065 89
all 15066
imp 15067 89
+ 13032 17
+ 15069 1
= 15070 135
imp 15071 89
all 15072
imp 15073 89
imp 108 15074
imp 15068 15075
all 15076
all 15077
spec 144 786 2201
spec 15078 786 15079
spec 15063 373 15080
spec 15048 335 15081
spec 92 786 2201
mp 15036 15082 15083
mp 785 15084 2201
mp 14999 15031 15085
mp 14978 14993 15086
+ 1376 1
= 15088 14762
imp 15089 89
all 15090
imp 15091 89
= 14970 1376
imp 15093 89
all 15094
imp 15095 89
= 14984 8114
imp 15097 89
all 15098
imp 15099 89
+ 8114 1
= 15101 5
imp 15102 89
all 15103
imp 15104 89
imp 15105 14988
imp 15100 15106
+ 14950 338
+ 15108 1
= 15109 17
imp 15110 89
all 15111
imp 15112 89
= 15109 5
imp 15114 89
all 15115
imp 15116 89
imp 108 15117
imp 15113 15118
all 15119
spec 125 14991 2201
spec 15120 789 15121
spec 15107 790 15122
* 296 168
+ 15124 1
= 15125 1376
imp 15126 89
all 15127
imp 15128 89
= 14970 15124
imp 15130 89
all 15131
imp 15132 89
* 376 373
= 14984 15134
imp 15135 89
all 15136
imp 15137 89
+ 15134 1
= 15139 5
imp 15140 89
all 15141
imp 15142 89
imp 15143 14988
imp 15138 15144
* 335 6
spec 15120 15146 15121
spec 15145 789 15147
= 14991 15146
= 14969 1
imp 15150 14988
spec 110 14991 2201
spec 15151 15146 15152
= 1 15124
mulS 335 5
law 15155
refl 15146
law 15157
subst 15154 15146 14991 15156 15158
mp 15149 15153 15159
mp 15133 15148 15160
= 15139 377
imp 15162 89
all 15163
imp 15164 89
imp 11471 15165
imp 11634 15166
= 1097 338
imp 15168 89
all 15169
imp 15170 89
+ 6959 1
= 15172 339
imp 15173 89
all 15174
imp 15175 89
imp 108 15176
imp 15171 15177
all 15178
* 299 17
+ 15180 1
= 15181 148
imp 15182 89
all 15183
imp 15184 89
imp 108 15185
imp 4221 15186
all 15187
all 15188
spec 157 335 2201
spec 15189 335 15190
spec 15179 6 15191
spec 15167 1 15192
mp 11630 15193 11668
mp 186 15194 2201
mp 15129 15161 15195
mp 15096 15123 15196
= 790 790
spec 15090 17 2201
mp 15198 15199 14854
intro 15200
mp 15092 15197 15201
mp 14974 15087 15202
mp 14930 14968 15203
= 790 787
= 14762 1
imp 15206 14943
spec 110 790 2201
spec 15207 787 15208
= 1 14749
refl 787
law 15211
subst 15210 787 234 2201 15212
subst 15206 234 787 15213 2201
mp 15205 15209 15214
mp 14926 15204 15215
mp 14920 14921 15216
intro 15217
mp 186 15218 11866
intro 15219
dne 15220
intro 15221
intro 15222
intro 15223
gen 15224
gen 15225
gen 15226
gen 15227
gen 15228
gen 15229
mp 800 14914 15230
intro 15231
imp 2245 89
spec 210 1 2201
spec 209 5 15234
imp 512 504
spec 206 5 2201
spec 15236 1 15237
mp 200 15238 2201
mp 204 15235 15239
imp 5250 121
spec 110 5 2201
spec 15241 1 15242
subst 2245 1 5 2201 2247
mp 104 15243 15244
mp 108 2201 15245
intro 15246
mp 15233 15240 15247
intro 15248
gen 15249
gen 15250
mp 781 15232 15251
intro 15252
+ 5 264
= 15254 127
spec 3626 264 2201
* 5 651
+ 17 15257
= 15258 1
= 25 42
spec 15 5 2201
spec 15260 264 15261
subst 15259 265 127 14715 15262
mp 15255 15256 15263
intro 15264
mp 3628 2201 15265
intro 15266
gen 15267
mp 268 14710 15268
intro 15269
dne 15270
intro 15271
gen 15272
gen 15273
gen 15274
gen 15275
mp 778 15253 15276
intro 15277
* 6 234
s 15279
* 15280 1
* 13994 17
s 15282
= 15281 15283
imp 15284 89
all 15285
imp 15286 89
imp 5373 15287
all 15288
imp 15289 89
all 15290
imp 204 591
imp 469 15292
all 15293
* 6 375
s 15295
* 15296 1
* 12643 17
s 15298
= 15297 15299
imp 15300 89
all 15301
imp 15302 89
imp 646 15303
all 15304
imp 15305 89
all 15306
imp 15307 89
imp 15294 15308
imp 583 15309
spec 665 17 2201
spec 15310 5 15311
mp 716 15312 2201
mp 723 15313 2201
+ 13999 112
= 5 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 14573 15320
imp 15321 89
imp 915 13650
imp 900 15323
all 15324
all 15325
imp 15326 89
imp 15322 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
s 14712
* 650 234
+ 15334 17
* 15333 15335
+ 234 15336
= 15337 685
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 683 15342
imp 15343 89
* 14025 112
s 15345
* 14024 337
+ 15347 127
* 15346 15348
+ 337 15349
= 15350 742
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 740 15355
imp 15356 89
imp 749 15357
imp 734 15358
all 15359
all 15360
imp 15361 89
imp 15344 15362
imp 15363 89
s 541
* 258 127
+ 15366 5
* 15365 15367
+ 127 15368
spec 15330 15369 2201
= 25 650
imp 15371 89
all 15372
imp 15373 89
imp 121 12866
spec 175 5 2201
spec 15375 258 15376
= 128 650
imp 15378 89
all 15379
imp 15380 89
imp 13450 121
imp 3916 15382
= 128 17
imp 15384 89
all 15385
imp 15386 89
imp 108 853
imp 15387 15388
all 15389
spec 125 5 2201
spec 15390 112 15391
spec 15383 258 15392
mp 3595 15393 2201
+ 12544 1
= 15395 650
imp 15396 89
all 15397
imp 15398 89
= 128 12544
imp 15400 89
all 15401
imp 15402 89
* 51 234
= 3767 15404
imp 15405 89
all 15406
imp 15407 89
+ 15404 1
= 15409 5
imp 15410 89
all 15411
imp 15412 89
imp 15413 13450
imp 15408 15414
= 1104 17
imp 15416 89
all 15417
imp 15418 89
imp 108 13457
imp 15419 15420
all 15421
spec 125 112 2201
spec 15422 8142 15423
spec 15415 258 15424
= 112 8142
imp 5965 13450
spec 110 112 2201
spec 15427 8142 15428
= 1 12544
spec 56 112 2201
refl 8142
law 15432
subst 15430 8142 112 15431 15433
mp 15426 15429 15434
mp 15403 15425 15435
= 15409 786
imp 15437 89
all 15438
imp 15439 89
imp 13450 15440
imp 6818 15441
= 456 296
imp 15443 89
all 15444
imp 15445 89
+ 2353 1
= 15447 1376
imp 15448 89
all 15449
imp 15450 89
imp 108 15451
imp 15446 15452
all 15453
= 15447 148
imp 15455 89
all 15456
imp 15457 89
imp 108 15458
imp 716 15459
all 15460
all 15461
spec 157 51 2201
spec 15462 168 15463
spec 15454 112 15464
spec 15442 112 15465
mp 6814 15466 6827
spec 92 112 2201
mp 5205 15467 15468
mp 15399 15436 15469
mp 15381 15394 15470
mp 15374 15377 15471
mp 683 2201 15472
* 1 15367
+ 15474 127
* 15475 259
+ 15476 5
= 15369 15477
spec 15339 15475 2201
s 693
* 15480 15335
+ 234 15481
* 1 15335
+ 15483 234
* 15484 651
+ 15485 17
= 15482 15486
s 14574
* 13993 375
+ 15489 5
* 15488 15490
+ 375 15491
* 1 15490
+ 15493 375
* 15494 13994
+ 15495 5
= 15492 15496
all 15497
s 14597
* 14024 17
+ 15500 5
* 15499 15501
+ 17 15502
* 1 15501
+ 15504 17
* 15505 14025
+ 15506 5
= 15503 15507
all 15508
all 15509
spec 678 258 2201
spec 15510 127 15511
spec 15498 5 15512
spec 15487 1 15513
mp 15478 15479 15514
intro 15515
mp 15341 15473 15516
intro 15517
mp 15344 2201 15518
= 14652 15349
imp 15520 89
all 15521
imp 15522 89
* 13192 1
= 15524 5
imp 15525 89
all 15526
imp 15527 89
+ 298 5
= 15529 13229
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
imp 13228 15534
imp 15535 89
imp 15528 15536
imp 13236 15537
+ 15489 112
* 15283 15539
= 169 13238
imp 15541 89
all 15542
imp 15543 89
+ 13243 17
= 327 15545
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 15544 15550
imp 15551 89
* 13238 1
= 15553 5
imp 15554 89
all 15555
imp 15556 89
+ 327 5
= 15558 15545
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 15544 15563
imp 15564 89
imp 15557 15565
imp 15552 15566
all 15567
= 169 13777
imp 15569 89
all 15570
imp 15571 89
+ 13782 17
= 253 15573
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 15572 15578
imp 15579 89
* 13777 1
= 15581 5
imp 15582 89
all 15583
imp 15584 89
+ 253 5
= 15586 15573
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15572 15591
imp 15592 89
imp 15585 15593
imp 15580 15594
all 15595
all 15596
= 1035 685
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 683 15602
imp 15603 89
+ 1035 5
= 15605 685
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 683 15610
imp 15611 89
imp 697 15612
imp 15604 15613
all 15614
all 15615
all 15616
spec 711 375 2201
spec 15617 234 15618
spec 15597 5 15619
spec 15568 1 15620
spec 15538 15540 15621
mp 749 15622 2201
= 14652 15346
imp 15624 89
all 15625
imp 15626 89
* 376 337
s 15628
* 15629 127
s 15630
= 15524 15631
imp 15632 89
all 15633
imp 15634 89
* 15631 5
= 15524 15636
imp 15637 89
all 15638
imp 15639 89
imp 15635 15640
= 15553 17
imp 15642 89
all 15643
imp 15644 89
= 15553 69
imp 15646 89
all 15647
imp 15648 89
imp 15645 15649
all 15650
spec 489 15280 2201
spec 15651 15283 15652
spec 15641 15539 15653
= 7 375
imp 15655 89
all 15656
imp 15657 89
* 6 337
s 15659
* 15660 1
= 15661 15631
imp 15662 89
all 15663
imp 15664 89
imp 15658 15665
spec 15666 5 2201
mp 734 15667 2201
mp 15627 15654 15668
mp 15523 15623 15669
intro 15670
intro 15671
gen 15672
gen 15673
mp 15361 15519 15674
intro 15675
mp 15364 15370 15676
intro 15677
mp 15332 2201 15678
intro 15679
gen 15680
mp 15291 15314 15681
intro 15682
dne 15683
intro 15684
intro 15685
intro 15686
gen 15687
gen 15688
gen 15689
gen 15690
mp 773 15278 15691
intro 15692
mp 683 2201 2201
intro 15694
intro 15695
mp 691 2201 15696
intro 15697
dne 15698
mp 683 2201 15699
mp 689 2201 2201
intro 15701
intro 15702
mp 691 2201 15703
intro 15704
dne 15705
+ 375 17
= 15707 15315
imp 15708 89
all 15709
imp 15710 89
= 14574 17
imp 15712 89
all 15713
+ 14030 127
= 1467 15715
imp 15716 89
all 15717
imp 15718 89
* 8 13994
+ 15720 112
= 15707 15721
spec 15717 8 2201
* 18 14025
+ 15724 127
= 13703 15725
* 5 13994
+ 15727 112
subst 10619 375 15728 2201 10728
* 17 14025
+ 15730 127
+ 15731 1
= 15732 15725
* 14025 5
= 1 15734
refl 14574
law 15736
subst 15735 14574 17 2201 15737
subst 2491 17 14574 15738 2493
+ 15731 15734
= 15740 1
* 1 8777
+ 5990 112
+ 8778 15743
+ 5 15744
+ 9306 15745
+ 15742 15746
+ 1 15747
= 1 15725
= 15725 1
+ 8778 5990
+ 5 15751
+ 9306 15752
+ 15742 15753
+ 1 15754
+ 15755 112
+ 8798 5992
+ 17 15757
+ 6643 15758
+ 10009 15759
+ 5 15760
+ 15761 127
= 15762 1
+ 15754 112
+ 1 15764
+ 15760 127
+ 5 15766
= 15767 8
= 15766 1
+ 15753 112
+ 15742 15770
+ 15759 127
+ 10009 15772
+ 10009 1
= 15773 15774
= 15772 1
+ 15752 112
+ 9306 15777
+ 15758 127
+ 6643 15779
+ 6643 1
= 15780 15781
= 15779 1
+ 15751 112
+ 5 15784
+ 15757 127
+ 17 15786
= 15787 25
+ 15757 1
+ 5992 1
+ 8798 15790
= 15789 15791
+ 8935 5
+ 15793 1
+ 8935 8
= 15794 15795
all 15796
spec 23 8778 2201
spec 15797 5990 15798
spec 15792 112 15799
refl 15785
law 15801
subst 15788 15784 15744 15800 15802
+ 15758 1
+ 17 15789
= 15804 15805
+ 112 8
= 159 15807
all 15808
spec 23 5 2201
spec 15809 15751 15810
spec 15806 112 15811
subst 15783 15785 15745 15803 15812
refl 15778
law 15814
subst 15782 15777 15745 15813 15815
+ 15759 1
+ 6643 15804
= 15817 15818
+ 6645 5
+ 15820 1
+ 6645 8
= 15821 15822
all 15823
spec 23 9306 2201
spec 15824 15752 15825
spec 15819 112 15826
subst 15776 15778 15746 15816 15827
refl 15771
law 15829
subst 15775 15770 15746 15828 15830
+ 15760 1
+ 10009 15817
= 15832 15833
+ 10016 5
+ 15835 1
+ 10016 8
= 15836 15837
all 15838
spec 23 15742 2201
spec 15839 15753 15840
spec 15834 112 15841
subst 15769 15771 15747 15831 15842
refl 15765
law 15844
subst 15768 15764 15747 15843 15845
+ 15761 1
+ 5 15832
= 15847 15848
spec 23 1 2201
spec 22 15754 15850
spec 15849 112 15851
subst 15763 15765 15748 15846 15852
= 15725 10911
= 15724 1
+ 8777 234
+ 51 15856
* 13 15857
+ 5 17
+ 8769 375
+ 51 15860
* 15859 15861
= 15862 1
+ 15742 9306
+ 1 15864
+ 15865 15752
+ 10009 6643
+ 5 15867
+ 15868 15758
= 15869 1
+ 15864 15752
+ 1 15871
+ 15867 15758
+ 5 15873
= 15874 8
+ 15867 1
+ 10009 15781
= 15876 15877
spec 15839 9306 15840
spec 15878 15752 15879
refl 15872
law 15881
subst 15875 15871 15754 15880 15882
+ 15868 1
+ 5 15876
= 15884 15885
spec 22 15864 15850
spec 15886 15752 15887
subst 15870 15872 15755 15883 15888
* 1 15857
* 5 15857
+ 15890 15891
* 5 15861
* 17 15861
+ 15893 15894
= 15895 1
+ 15865 15891
+ 15868 15894
= 15898 15884
= 15894 1
* 5 15856
+ 5884 15901
* 17 51
* 17 15860
+ 15903 15904
= 15905 1
+ 5 15901
+ 17 15904
= 15908 25
+ 8769 1
* 17 15910
+ 8798 70
= 15911 15912
spec 9957 8777 9958
spec 15913 234 15914
refl 15907
law 15916
subst 15909 15901 15751 15915 15917
+ 1 15904
= 15905 15919
spec 53 5 2201
refl 15902
law 15922
subst 15920 5884 5 15921 15923
subst 15906 15907 15752 15918 15924
* 17 456
+ 15903 70
= 15926 15927
spec 9957 51 9958
spec 15928 15856 15929
subst 15900 15902 15752 15925 15930
refl 15897
law 15932
subst 15899 15891 15752 15931 15933
+ 1 15894
= 15895 15935
= 15893 1
* 1 15856
+ 52 15938
* 5 15860
+ 5884 15940
= 15941 1
+ 1 15938
+ 5 15940
= 15944 8
* 5 15910
+ 10009 59
= 15946 15947
spec 74 1 2201
spec 73 8777 15949
spec 15948 234 15950
refl 15943
law 15952
subst 15945 15938 15864 15951 15953
+ 1 15940
= 15941 15955
refl 15939
law 15957
subst 15956 52 1 5887 15958
subst 15942 15943 15865 15954 15959
* 5 456
+ 5884 59
= 15961 15962
spec 73 51 15949
spec 15963 15856 15964
subst 15937 15939 15865 15960 15965
refl 15892
law 15967
subst 15936 15890 15865 15966 15968
subst 15896 15897 15866 15934 15969
* 15859 1
+ 59 70
= 15971 15972
spec 80 1 2201
spec 79 5 15974
spec 15973 15857 15975
subst 15863 15892 15866 15970 15976
subst 15863 15866 15755 15889 15977
* 13 13994
* 15859 14025
= 15980 15971
= 14025 1
+ 15856 51
+ 15860 51
= 15984 1
+ 8777 7913
+ 8769 456
+ 51 15910
= 15987 15988
+ 8800 8
+ 8800 1
+ 5 15991
= 15990 15992
all 15993
spec 34 8777 2201
spec 15994 51 15995
spec 15989 234 15996
+ 8777 7942
+ 8769 7809
= 15999 15910
refl 15998
law 16001
subst 16000 7942 7913 7945 16002
+ 15860 1
+ 8769 1104
= 16004 16005
+ 8800 5
+ 16007 1
= 16008 15990
all 16009
spec 23 8777 2201
spec 16010 234 16011
spec 16006 51 16012
subst 15985 15998 15986 16003 16013
subst 15985 15986 15857 15997 16014
s 15856
= 1 15984
+ 15856 0
s 16018
+ 15860 0
s 16020
= 16021 193
add0 15856
law 16023
refl 16019
law 16025
subst 16022 16018 15856 16024 16026
addS 15856 0
law 16028
subst 15985 16019 16016 16027 16029
refl 15983
law 16031
subst 16017 15983 16016 16030 16032
= 14025 193
= 14024 1
+ 51 127
* 16036 234
* 7913 375
= 16038 1
+ 234 8777
spec 7943 8777 7944
+ 15404 8777
* 51 375
+ 16043 8769
+ 1 8769
= 16044 16045
spec 56 234 2201
refl 16042
law 16048
subst 16046 15404 234 16047 16049
= 9964 9966
spec 2376 127 2377
spec 16051 234 16052
subst 16039 16042 16040 16050 16053
subst 16039 16040 15856 16041 16054
= 14024 5983
= 296 1
+ 127 51
spec 10418 51 10419
= 1 7942
= 7942 1
s 5711
= 7949 193
add0 127
law 16064
refl 16062
law 16066
subst 16063 5711 127 16065 16067
addS 127 0
law 16069
subst 16061 16062 335 16068 16070
refl 16058
law 16072
subst 16060 16058 335 16071 16073
subst 16057 16058 16036 16059 16074
refl 13993
law 16076
subst 16056 335 16036 16075 16077
subst 16035 16037 15856 16055 16078
refl 13994
law 16080
subst 16034 13993 15856 16079 16081
subst 15982 16016 15983 16033 16082
subst 15982 15983 15857 16015 16083
refl 15979
law 16085
subst 15981 13994 15857 16084 16086
= 15724 14030
spec 15260 1 15261
refl 15720
law 16090
subst 16088 8 13 16089 16091
subst 15855 15979 15858 16087 16092
subst 15855 15858 15755 15978 16093
refl 15721
law 16095
subst 15854 15720 15755 16094 16096
subst 15750 15756 15748 15853 16097
subst 15749 15721 15748 16098 16096
+ 15745 15865
+ 5992 127
+ 8798 16101
+ 17 16102
+ 16103 15868
= 16104 1
+ 9306 15744
+ 15742 16106
+ 1 16107
+ 5 16108
+ 6643 16102
+ 10009 16110
+ 5 16111
+ 17 16112
= 16113 1
+ 5 16107
+ 1 16115
+ 17 16111
+ 5 16117
= 16118 8
= 16117 1
+ 5 16106
+ 15742 16121
+ 17 16110
+ 10009 16123
= 16124 15774
+ 17 15781
+ 6643 25
= 16126 16127
+ 5 113
= 15807 16129
all 16130
spec 34 5 2201
spec 16131 9306 16132
spec 16128 15744 16133
refl 16122
law 16135
subst 16125 16121 15746 16134 16136
+ 17 15774
+ 10009 25
= 16138 16139
spec 16131 15742 16132
spec 16140 16106 16141
subst 16120 16122 15747 16137 16142
refl 16116
law 16144
subst 16119 16115 15747 16143 16145
spec 16131 1 16132
spec 32 16107 16147
subst 16114 16116 15748 16146 16148
+ 15744 15865
+ 5 16150
+ 16102 15868
+ 17 16152
= 16153 25
= 16152 1
+ 9306 15743
+ 15742 16156
+ 1 16157
+ 8778 16158
+ 6643 16101
+ 10009 16160
+ 5 16161
+ 8798 16162
= 16163 1
+ 8778 16157
+ 1 16165
+ 8798 16161
+ 5 16167
= 16168 8
= 16167 1
+ 8778 16156
+ 15742 16171
+ 8798 16160
+ 10009 16173
= 16174 15774
+ 8798 15781
+ 8798 1
+ 6643 16177
= 16176 16178
+ 8935 1
+ 5 16180
= 15795 16181
all 16182
spec 34 8778 2201
spec 16183 9306 16184
spec 16179 15743 16185
refl 16172
law 16187
subst 16175 16171 16106 16186 16188
+ 8798 15774
+ 10009 16177
= 16190 16191
spec 16183 15742 16184
spec 16192 16156 16193
subst 16170 16172 16107 16189 16194
refl 16166
law 16196
subst 16169 16165 16107 16195 16197
+ 8798 8
+ 5 16177
= 16199 16200
spec 16183 1 16184
spec 16201 16157 16202
subst 16164 16166 16108 16198 16203
+ 15743 15865
+ 8778 16205
+ 16101 15868
+ 8798 16207
= 16208 16177
= 16207 1
+ 9306 112
+ 15742 16211
+ 1 16212
+ 5990 16213
+ 6643 127
+ 10009 16215
+ 5 16216
+ 5992 16217
= 16218 1
+ 5990 16212
+ 1 16220
+ 5992 16216
+ 5 16222
= 16223 8
= 16222 1
+ 5990 16211
+ 15742 16226
+ 5992 16215
+ 10009 16228
= 16229 15774
+ 5992 15781
+ 6643 15790
= 16231 16232
+ 8227 8
+ 5 8243
= 16234 16235
all 16236
spec 34 5990 2201
spec 16237 9306 16238
spec 16233 112 16239
refl 16227
law 16241
subst 16230 16226 16156 16240 16242
+ 5992 15774
+ 10009 15790
= 16244 16245
spec 16237 15742 16238
spec 16246 16211 16247
subst 16225 16227 16157 16243 16248
refl 16221
law 16250
subst 16224 16220 16157 16249 16251
+ 5992 8
+ 5 15790
= 16253 16254
spec 16237 1 16238
spec 16255 16212 16256
subst 16219 16221 16158 16252 16257
+ 112 15865
+ 5990 16259
+ 127 15868
+ 5992 16261
= 16262 15790
= 16261 1
+ 112 15864
+ 1 16265
+ 127 15867
+ 5 16267
= 16268 8
= 16267 1
+ 112 9306
+ 15742 16271
+ 127 6643
+ 10009 16273
= 16274 15774
= 128 10911
spec 15 112 2201
spec 16276 9306 16277
refl 16272
law 16279
subst 16275 16271 16211 16278 16280
+ 127 15774
+ 10009 128
= 16282 16283
+ 234 8
+ 5 3767
= 16285 16286
all 16287
spec 34 112 2201
spec 16288 15742 16289
spec 16284 9306 16290
subst 16270 16272 16212 16281 16291
refl 16266
law 16293
subst 16269 16265 16212 16292 16294
+ 5 128
= 8271 16296
spec 16288 1 16289
spec 16297 15864 16298
subst 16264 16266 16213 16295 16299
refl 16260
law 16301
subst 16263 16259 16213 16300 16302
+ 16101 1
+ 5992 128
= 16304 16305
+ 8227 5
+ 16307 1
= 16308 16234
all 16309
spec 23 5990 2201
spec 16310 112 16311
spec 16306 15865 16312
subst 16210 16260 16214 16303 16313
subst 16210 16214 16158 16258 16314
refl 16206
law 16316
subst 16209 16205 16158 16315 16317
+ 16102 1
+ 8798 16304
= 16319 16320
spec 15797 15743 15798
spec 16321 15865 16322
subst 16155 16206 16159 16318 16323
subst 16155 16159 16108 16204 16324
refl 16151
law 16326
subst 16154 16150 16108 16325 16327
+ 16103 1
+ 17 16319
= 16329 16330
spec 15809 15744 15810
spec 16331 15865 16332
subst 16105 16151 16109 16328 16333
subst 16105 16109 15748 16149 16334
+ 15745 14574
+ 16103 15734
= 16337 16329
= 15734 1
* 15857 1
* 15861 5
= 16341 1
* 15856 1
+ 55 16343
* 15860 5
+ 238 16345
= 16346 1
+ 1 16343
+ 5 16345
= 16349 8
= 16345 1
* 8777 1
+ 16352 9314
* 8769 5
+ 16354 6651
= 16355 1
+ 15742 9314
+ 10009 6651
= 16358 15774
refl 16357
law 16360
subst 16359 9314 9306 9319 16361
= 16355 9973
= 16354 1
* 127 9306
* 234 6643
= 16366 1
* 9355 234
* 5990 1
* 5 9314
= 16369 16370
spec 85 127 9311
spec 16371 234 16372
* 9277 234
* 6003 375
= 16375 5983
= 9314 9306
spec 66 127 2201
spec 16377 1 16378
refl 16374
law 16380
subst 16376 9277 9355 16379 16381
= 1 16375
spec 9688 1 9689
spec 9261 234 16384
subst 16383 16374 16365 16385 16381
subst 16367 16374 16368 16382 16386
subst 16367 16368 15742 16373 16387
* 127 9314
* 234 6651
= 16390 9314
refl 16389
law 16392
subst 16391 9314 9306 9319 16393
spec 10183 1 10184
subst 16364 16389 16365 16394 16395
subst 16364 16365 15742 16388 16396
refl 16353
law 16398
subst 16363 16352 15742 16397 16399
subst 16356 16357 15864 16362 16400
* 15860 1
+ 10181 5957
= 16402 16403
* 16007 1
+ 10207 59
= 16405 16406
all 16407
spec 80 8777 2201
spec 16408 234 16409
spec 16404 1 16410
subst 16351 16353 15864 16401 16411
refl 16348
law 16413
subst 16350 16343 15864 16412 16414
+ 1 16345
= 16346 16416
refl 16344
law 16418
subst 16417 55 1 9975 16419
subst 16347 16348 15865 16415 16420
* 15861 1
+ 55 16402
= 16422 16423
spec 2376 15856 2377
spec 16424 1 16425
subst 16342 16344 15865 16421 16426
= 15734 64
subst 16428 13994 15857 16084 15737
subst 16339 16340 15865 16427 16429
refl 16336
law 16431
subst 16338 14574 15865 16430 16432
+ 1 15734
= 15740 16434
= 15731 1
= 15731 10911
= 15730 1
= 15730 70
refl 15727
law 16440
subst 16439 13994 15857 16084 16441
subst 16438 15891 15752 15931 16442
refl 15728
law 16444
subst 16437 15727 15752 16443 16445
subst 16436 15777 15745 15813 16446
+ 15728 14574
refl 16448
law 16449
subst 16435 15728 15745 16447 16450
subst 15741 16336 16100 16433 16451
subst 15741 16100 15748 16335 16452
subst 15741 15748 15721 16099 16453
subst 15733 14574 17 15739 16454
subst 15726 15728 375 15729 16455
mp 15722 15723 16456
intro 16457
mp 15719 2201 16458
intro 16459
gen 16460
mp 15714 2201 16461
intro 16462
dne 16463
mp 15711 2201 16464
intro 16465
gen 16466
mp 688 15706 16467
intro 16468
dne 16469
mp 702 15700 16470
intro 16471
intro 16472
intro 16473
gen 16474
gen 16475
gen 16476
gen 16477
gen 16478
mp 712 15693 16479
intro 16480
+ 10612 17
* 883 16482
+ 112 16483
= 16484 1
* 1 5975
* 112 112
* 17 16487
* 1 16488
+ 17 5975
+ 5 16490
+ 16489 16491
+ 16486 16492
+ 8765 16493
+ 64 16494
* 5 16482
+ 16496 112
* 16497 335
+ 16498 17
= 1 16499
= 16499 1
+ 16489 16490
+ 16486 16502
+ 8765 16503
+ 64 16504
+ 16505 5
* 112 127
* 5 16507
* 127 127
* 112 16509
* 5 16510
+ 112 16507
+ 16511 16512
+ 16508 16513
+ 8811 16514
+ 5973 16515
+ 16516 17
= 16517 1
+ 16504 5
+ 64 16519
+ 16515 17
+ 5973 16521
= 16522 9530
= 16521 1
+ 16503 5
+ 8765 16525
+ 16514 17
+ 8811 16527
= 16528 8840
= 16527 1
+ 16502 5
+ 16486 16531
+ 16513 17
+ 16508 16533
+ 16508 1
= 16534 16535
= 16533 1
+ 16490 5
+ 16489 16538
+ 16512 17
+ 16511 16540
+ 16511 1
= 16541 16542
= 16540 1
+ 5 5975
+ 17 16545
+ 112 25
+ 17 113
= 16547 16548
all 16297
spec 34 17 2201
spec 16550 5 16551
spec 16549 5975 16552
+ 17 9508
+ 16507 17
+ 112 16555
= 16556 113
+ 16507 1
+ 1 16507
= 16558 16559
spec 15 5975 2201
spec 16560 5 16561
refl 16554
law 16563
subst 16557 9508 16545 16562 16564
+ 16512 1
+ 112 16558
= 16566 16567
spec 8273 5975 8274
spec 16568 5 16569
subst 16544 16554 16546 16565 16570
subst 16544 16546 16491 16553 16571
refl 16539
law 16573
subst 16543 16538 16491 16572 16574
+ 16513 1
+ 16511 16566
= 16576 16577
* 234 234
* 127 16579
* 17 16580
+ 16581 5
+ 16582 1
+ 16581 8
= 16583 16584
all 16585
spec 23 16489 2201
spec 16586 16490 16587
spec 16578 5 16588
subst 16537 16539 16492 16575 16589
refl 16532
law 16591
subst 16536 16531 16492 16590 16592
+ 16514 1
+ 16508 16576
= 16594 16595
* 17 8777
+ 16597 5
+ 16598 1
+ 16597 8
= 16599 16600
all 16601
spec 23 16486 2201
spec 16602 16502 16603
spec 16596 5 16604
subst 16530 16532 16493 16593 16605
refl 16526
law 16607
subst 16529 16525 16493 16606 16608
+ 16515 1
+ 8811 16594
= 16610 16611
spec 9216 16503 9217
spec 16612 5 16613
subst 16524 16526 16494 16609 16614
refl 16520
law 16616
subst 16523 16519 16494 16615 16617
+ 16516 1
+ 5973 16610
= 16619 16620
spec 10438 16504 10439
spec 16621 5 16622
subst 16518 16520 16495 16618 16623
= 16499 42
= 16498 1
+ 16486 17
+ 64 16627
+ 51 112
* 16628 16629
+ 16508 112
+ 5973 16631
* 16632 16036
= 16633 1
+ 64 8765
+ 16635 16503
+ 5973 8811
+ 16637 1
+ 5973 8840
= 16638 16639
spec 10438 8765 10439
spec 16640 16503 16641
* 64 16629
* 16627 16629
+ 16643 16644
* 5973 16036
* 16631 16036
+ 16646 16647
= 16648 1
+ 16635 16644
+ 16637 16647
= 16651 16638
= 16647 1
+ 16486 16489
+ 16654 16490
+ 16508 16511
+ 16656 1
+ 16508 16542
= 16657 16658
spec 16602 16489 16603
spec 16659 16490 16660
* 16486 16629
* 17 16629
+ 16662 16663
* 16508 16036
* 112 16036
+ 16665 16666
= 16667 1
+ 16654 16663
+ 16656 16666
= 16670 16657
= 16666 1
+ 15903 5975
* 112 51
+ 16674 16507
= 16675 16559
spec 53 17 2201
refl 16673
law 16678
subst 16676 15903 17 16677 16679
* 112 456
+ 16674 478
= 16681 16682
* 127 8
* 127 5
+ 16685 9277
= 16684 16686
all 16687
spec 74 17 2201
spec 16688 51 16689
spec 16683 112 16690
subst 16672 16673 16490 16680 16691
refl 16669
law 16693
subst 16671 16663 16490 16692 16694
+ 1 16666
= 16667 16696
= 16665 1
* 16486 51
* 16486 112
+ 16699 16700
* 16508 51
* 16508 127
+ 16702 16703
= 16704 1
+ 16486 16700
+ 16508 16703
= 16707 16535
= 16703 1
* 5975 112
* 1 16710
* 16507 127
* 5 16712
= 16713 59
* 16507 1
* 112 9277
= 16715 16716
* 16685 1
* 127 59
= 16718 16719
all 16720
spec 86 17 2201
spec 16721 112 16722
spec 16717 112 16723
refl 16711
law 16725
subst 16714 16710 16488 16724 16726
* 16508 1
* 5 16715
= 16728 16729
spec 85 5975 9311
spec 16730 112 16731
subst 16709 16711 16489 16727 16732
refl 16706
law 16734
subst 16708 16700 16489 16733 16735
+ 1 16703
= 16704 16737
spec 53 16486 2201
refl 16701
law 16740
subst 16738 16699 16486 16739 16741
subst 16705 16706 16654 16736 16742
* 16508 456
+ 16702 16728
= 16744 16745
* 16597 8
* 16597 5
* 16597 1
+ 16748 16749
= 16747 16750
all 16751
spec 74 16486 2201
spec 16752 51 16753
spec 16746 112 16754
subst 16698 16701 16654 16743 16755
refl 16664
law 16757
subst 16697 16662 16654 16756 16758
subst 16668 16669 16655 16695 16759
* 16631 1
+ 16728 478
= 16761 16762
* 16598 1
+ 16749 59
= 16764 16765
all 16766
spec 80 16486 2201
spec 16767 17 16768
spec 16763 16629 16769
subst 16653 16664 16655 16760 16770
subst 16653 16655 16503 16661 16771
refl 16650
law 16773
subst 16652 16644 16503 16772 16774
+ 1 16647
= 16648 16776
= 16646 1
* 64 51
+ 16779 9455
* 5973 51
+ 16781 9458
= 16782 1
+ 64 9455
+ 5973 9458
= 16785 9530
refl 16784
law 16787
subst 16786 9455 8765 9500 16788
+ 1 9458
= 16782 16790
spec 53 64 2201
refl 16780
law 16793
subst 16791 16779 64 16792 16794
subst 16783 16784 16635 16789 16795
* 5973 456
+ 16781 9496
= 16797 16798
spec 10398 51 10399
spec 16799 112 16800
subst 16778 16780 16635 16796 16801
refl 16645
law 16803
subst 16777 16643 16635 16802 16804
subst 16649 16650 16636 16775 16805
* 16632 1
+ 9496 16761
= 16807 16808
spec 9512 16627 9513
spec 16809 16629 16810
subst 16634 16645 16636 16806 16811
subst 16634 16636 16505 16642 16812
* 16628 373
* 16632 335
= 16815 16807
= 335 1
+ 112 51
spec 16276 51 16277
= 1 16058
= 16058 1
s 5630
= 16062 193
add0 112
law 16824
refl 16822
law 16826
subst 16823 5630 112 16825 16827
addS 112 0
law 16829
subst 16821 16822 373 16828 16830
refl 16818
law 16832
subst 16820 16818 373 16831 16833
subst 16817 16818 16629 16819 16834
refl 16814
law 16836
subst 16816 373 16629 16835 16837
* 1 335
= 16498 16839
= 16497 1
+ 64 16486
+ 16842 17
+ 5973 16508
+ 16844 1
+ 5973 16535
= 16845 16846
spec 10438 16486 10439
spec 16847 17 16848
= 16497 13703
= 16496 1
* 1 16545
* 5 25
+ 5973 59
= 16853 16854
spec 73 5 15949
spec 16855 5975 16856
= 16496 59
= 16482 1
= 16482 42
= 9277 9355
spec 66 112 2201
spec 16861 17 16862
refl 668
law 16864
subst 16860 572 5975 16863 16865
subst 16859 9508 16545 16562 16866
refl 671
law 16868
subst 16858 668 16545 16867 16869
subst 16851 16852 16842 16857 16870
refl 672
law 16872
subst 16850 671 16842 16871 16873
subst 16841 16843 16628 16849 16874
refl 673
law 16876
subst 16840 672 16628 16875 16877
subst 16626 16814 16630 16838 16878
subst 16626 16630 16505 16813 16879
refl 674
law 16881
subst 16625 673 16505 16880 16882
subst 16501 16506 16495 16624 16883
subst 16500 674 16495 16884 16882
+ 16489 16545
+ 16486 16886
+ 8765 16887
+ 64 16888
+ 17 16889
+ 17 16507
+ 16511 16891
+ 16508 16892
+ 8811 16893
+ 5973 16894
+ 112 16895
= 16896 1
+ 17 16888
+ 64 16898
+ 112 16894
+ 5973 16900
= 16901 9530
= 16900 1
+ 17 16887
+ 8765 16904
+ 112 16893
+ 8811 16906
= 16907 8840
= 16906 1
+ 17 16886
+ 16486 16910
+ 112 16892
+ 16508 16912
= 16913 16535
= 16912 1
+ 16489 16546
+ 112 16891
+ 16511 16917
= 16918 16542
refl 16916
law 16920
subst 16919 16546 16491 16553 16921
+ 112 16542
+ 16511 113
= 16923 16924
spec 16550 16489 16551
spec 16925 16545 16926
subst 16915 16916 16492 16922 16927
refl 16911
law 16929
subst 16914 16910 16492 16928 16930
+ 112 16535
+ 16508 113
= 16932 16933
spec 16550 16486 16551
spec 16934 16886 16935
subst 16909 16911 16493 16931 16936
refl 16905
law 16938
subst 16908 16904 16493 16937 16939
+ 112 8840
+ 8811 113
= 16941 16942
spec 16550 8765 16551
spec 16943 16887 16944
subst 16903 16905 16494 16940 16945
refl 16899
law 16947
subst 16902 16898 16494 16946 16948
+ 112 9530
+ 5973 113
= 16950 16951
spec 16550 64 16551
spec 16952 16888 16953
subst 16897 16899 16495 16949 16954
= 16484 113
= 16483 1
+ 1 6007
+ 51 16958
* 16959 16545
+ 5 8775
+ 51 16961
* 16962 16891
= 16963 1
+ 8765 16654
+ 64 16965
+ 16545 16966
+ 8811 16656
+ 5973 16968
+ 16891 16969
= 16970 1
+ 16489 5975
+ 16486 16972
+ 8765 16973
+ 64 16974
+ 5 16975
+ 16511 16507
+ 16508 16977
+ 8811 16978
+ 5973 16979
+ 17 16980
= 16981 1
+ 5 16974
+ 64 16983
+ 17 16979
+ 5973 16985
= 16986 9530
= 16985 1
+ 5 16973
+ 8765 16989
+ 17 16978
+ 8811 16991
= 16992 8840
= 16991 1
+ 5 16972
+ 16486 16995
+ 17 16977
+ 16508 16997
= 16998 16535
+ 17 16542
+ 16511 25
= 17000 17001
spec 16131 16489 16132
spec 17002 5975 17003
refl 16996
law 17005
subst 16999 16995 16886 17004 17006
+ 17 16535
+ 16508 25
= 17008 17009
spec 16131 16486 16132
spec 17010 16972 17011
subst 16994 16996 16887 17007 17012
refl 16990
law 17014
subst 16993 16989 16887 17013 17015
+ 17 8840
+ 8811 25
= 17017 17018
spec 16131 8765 16132
spec 17019 16973 17020
subst 16988 16990 16888 17016 17021
refl 16984
law 17023
subst 16987 16983 16888 17022 17024
+ 17 9530
+ 5973 25
= 17026 17027
spec 16131 64 16132
spec 17028 16974 17029
subst 16982 16984 16889 17025 17030
+ 5975 16966
+ 5 17032
+ 16507 16969
+ 17 17034
= 17035 25
= 17034 1
+ 5975 16965
+ 64 17038
+ 16507 16968
+ 5973 17040
= 17041 9530
= 17040 1
+ 5975 16654
+ 8765 17044
+ 16507 16656
+ 8811 17046
= 17047 8840
= 17046 1
+ 5975 16489
+ 16486 17050
+ 16507 16511
+ 16508 17052
= 17053 16535
spec 16560 16489 16561
refl 17051
law 17056
subst 17054 17050 16972 17055 17057
+ 16507 16535
+ 16508 16558
= 17059 17060
+ 8777 8
+ 8777 1
+ 5 17063
= 17062 17064
all 17065
spec 34 5975 2201
spec 17066 16486 17067
spec 17061 16489 17068
subst 17049 17051 16973 17058 17069
refl 17045
law 17071
subst 17048 17044 16973 17070 17072
+ 16507 8840
+ 8811 16558
= 17074 17075
spec 17066 8765 17067
spec 17076 16654 17077
subst 17043 17045 16974 17073 17078
refl 17039
law 17080
subst 17042 17038 16974 17079 17081
+ 16507 9530
+ 5973 16558
= 17083 17084
spec 17066 64 17067
spec 17085 16965 17086
subst 17037 17039 16975 17082 17087
refl 17033
law 17089
subst 17036 17032 16975 17088 17090
+ 16891 1
+ 17 16558
= 17092 17093
spec 15809 5975 15810
spec 17094 16966 17095
subst 16971 17033 16976 17091 17096
subst 16971 16976 16889 17031 17097
* 51 16545
* 16958 16545
+ 17099 17100
* 51 16891
* 16961 16891
+ 17102 17103
= 17104 1
+ 16545 17100
+ 16891 17103
= 17107 17092
= 17103 1
+ 8765 16489
+ 16842 17110
+ 8811 16511
+ 16844 17112
= 17113 1
+ 16486 17110
+ 64 17115
+ 16508 17112
+ 5973 17117
= 17118 9530
+ 16508 8840
+ 8811 16535
= 17120 17121
+ 16597 1
+ 5 17123
= 16600 17124
all 17125
spec 34 16486 2201
spec 17126 8765 17127
spec 17122 16489 17128
refl 17116
law 17130
subst 17119 17115 16965 17129 17131
spec 16847 17110 16848
subst 17114 17116 16966 17132 17133
* 6007 16545
+ 16852 17135
* 5 16891
* 8775 16891
+ 17137 17138
= 17139 1
+ 16842 17135
+ 16844 17138
= 17142 16845
= 17138 1
* 6007 5
* 6007 5975
+ 17145 17146
* 8775 17
* 8775 16507
+ 17148 17149
= 17150 1
+ 8765 17146
+ 8811 17149
= 17153 8840
= 17149 1
* 112 5975
* 1 17156
* 127 16507
* 5 17158
= 17159 59
= 17158 1
* 572 112
* 10612 127
= 17163 9355
refl 17162
law 17165
subst 17164 572 5975 16863 17166
= 1 17163
* 10612 1
* 127 478
= 17169 17170
spec 9262 17 9263
spec 17171 112 17172
subst 17168 17162 17156 17173 17166
subst 17161 17162 16710 17167 17174
subst 17161 16710 16488 16724 17175
refl 17157
law 17177
subst 17160 17156 16488 17176 17178
* 8775 1
* 5 9277
= 17180 17181
spec 85 112 9311
spec 17182 5975 17183
subst 17155 17157 16489 17179 17184
refl 17152
law 17186
subst 17154 17146 16489 17185 17187
+ 1 17149
= 17150 17189
= 17148 1
* 1 148
* 5 146
= 17193 59
spec 16861 5 16862
refl 17192
law 17196
subst 17194 148 8764 17195 17197
spec 17182 5 17183
subst 17191 17192 8765 17198 17199
refl 17147
law 17201
subst 17190 17145 8765 17200 17202
subst 17151 17152 17110 17188 17203
* 8775 25
+ 17148 17180
= 17205 17206
* 5968 8
* 5968 5
* 5968 1
+ 17209 17210
= 17208 17211
all 17212
spec 74 6007 2201
spec 17213 5 17214
spec 17207 5975 17215
subst 17144 17147 17110 17204 17216
refl 17141
law 17218
subst 17143 17135 17110 17217 17219
+ 1 17138
= 17139 17221
refl 17136
law 17223
subst 17222 16852 16842 16857 17224
subst 17140 17141 17111 17220 17225
* 16961 1
+ 59 17180
= 17227 17228
spec 79 6007 15974
spec 17229 16545 17230
subst 17109 17136 17111 17226 17231
subst 17109 17111 16966 17134 17232
refl 17106
law 17234
subst 17108 17100 16966 17233 17235
+ 1 17103
= 17104 17237
= 17102 1
* 51 5975
+ 238 17240
* 51 16507
+ 2353 17242
= 17243 1
+ 5 17240
+ 17 17242
= 17246 25
spec 56 5975 2201
refl 17245
law 17249
subst 17247 17240 5975 17248 17250
+ 1 17242
= 17243 17252
refl 17241
law 17254
subst 17253 238 5 2359 17255
subst 17244 17245 16545 17251 17256
* 51 25
+ 2353 55
= 17258 17259
spec 9432 5 9433
spec 17260 5975 17261
subst 17239 17241 16545 17257 17262
refl 17101
law 17264
subst 17238 17099 16545 17263 17265
subst 17105 17106 16967 17236 17266
* 16962 1
+ 55 17227
= 17268 17269
spec 2376 16958 2377
spec 17270 16545 17271
subst 16964 17101 16967 17267 17272
subst 16964 16967 16889 17098 17273
* 16959 668
* 16962 16482
= 17276 17268
refl 17275
law 17278
subst 17277 668 16545 16867 17279
* 1 16482
= 16483 17281
= 883 1
+ 16958 51
+ 16961 51
= 17285 1
+ 51 6007
+ 1 17287
+ 5 456
= 17289 7840
spec 34 1 2201
spec 33 51 17291
spec 17290 6007 17292
+ 6007 51
+ 1 17294
+ 8775 51
+ 5 17296
= 17297 8
+ 8775 1
+ 1 8775
= 17299 17300
spec 15 6007 2201
spec 17301 51 17302
refl 17295
law 17304
subst 17298 17294 17287 17303 17305
+ 16961 1
+ 5 17299
= 17307 17308
spec 22 6007 15850
spec 17309 51 17310
subst 17286 17295 17288 17306 17311
subst 17286 17288 16959 17293 17312
s 16958
= 1 17285
+ 16958 0
s 17316
+ 16961 0
s 17318
= 17319 193
add0 16958
law 17321
refl 17317
law 17323
subst 17320 17316 16958 17322 17324
addS 16958 0
law 17326
subst 17286 17317 17314 17325 17327
refl 17284
law 17329
subst 17315 17284 17314 17328 17330
= 883 193
= 786 1
* 16629 1
* 16036 5
= 17335 1
+ 55 478
+ 238 16685
= 17338 1
+ 1 478
+ 5 16685
= 17341 8
spec 16861 1 16862
refl 17340
law 17344
subst 17342 478 6007 17343 17345
+ 1 16685
= 17338 17347
refl 17337
law 17349
subst 17348 55 1 9975 17350
subst 17339 17340 16958 17346 17351
* 16036 1
+ 55 9277
= 17353 17354
spec 2376 112 2377
spec 17355 1 17356
subst 17336 17337 16958 17352 17357
= 786 64
refl 527
law 17360
subst 17359 373 16629 16835 17361
subst 17333 17334 16958 17358 17362
refl 667
law 17364
subst 17332 527 16958 17363 17365
subst 17283 17314 17284 17331 17366
subst 17283 17284 16959 17313 17367
refl 669
law 17369
subst 17282 667 16959 17368 17370
subst 16957 17275 16960 17280 17371
subst 16957 16960 16889 17274 17372
refl 670
law 17374
subst 16956 669 16889 17373 17375
subst 16485 16890 16495 16955 17376
subst 16485 16495 674 16885 17377
gen 17378
gen 17379
gen 17380
gen 17381
mp 679 16481 17382
intro 17383
imp 646 15287
all 17385
imp 17386 89
all 17387
imp 17388 89
imp 204 17389
all 17390
spec 17390 1 2201
spec 92 1 2201
mp 92 17392 17393
intro 17394
imp 526 15287
all 17396
imp 17397 89
all 17398
imp 17399 89
imp 602 17400
imp 17390 17401
all 17402
imp 1230 657
all 17404
imp 17405 89
all 17406
imp 17407 89
imp 97 17408
ind 17390
* 6 112
s 17411
* 17412 1
* 259 0
s 17414
= 17413 17415
imp 17416 89
all 17417
imp 17418 89
imp 1230 17419
all 17420
spec 17406 0 2201
spec 181 1 2201
imp 97 186
imp 440 17424
imp 108 11471
imp 1731 17426
all 17427
spec 125 193 2201
spec 17428 0 17429
spec 17425 1 17430
mp 1230 17431 2201
mp 97 17432 3506
mp 180 17423 17433
intro 17434
dne 17435
intro 17436
gen 17437
mp 17421 17422 17438
intro 17439
intro 17440
mp 17409 17410 17441
spec 14533 5 14534
mp 102 17443 14536
mp 602 17444 2201
mp 204 2201 17445
* 14025 17
s 17447
= 15297 17448
imp 17449 89
all 17450
imp 17451 89
imp 5416 17452
all 17453
imp 17454 89
all 17455
imp 17456 89
* 607 5
= 17458 15488
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
* 736 5
= 17465 15499
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 5373 17472
imp 5205 17473
imp 14023 17474
imp 2446 17475
imp 13588 14073
imp 469 17477
all 17478
* 902 5
s 15524
= 17480 17481
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 602 17488
imp 3628 17489
imp 17479 17490
imp 14069 17491
all 17492
= 456 337
imp 17494 89
all 17495
imp 17496 89
= 59 298
imp 17498 89
all 17499
imp 17500 89
imp 587 17501
imp 469 17502
all 17503
* 934 5
* 13312 1
s 17506
= 17505 17507
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 602 17514
imp 598 17515
imp 17504 17516
imp 17497 17517
all 17518
all 17519
spec 623 112 2201
spec 17520 17 17521
spec 17493 17 17522
spec 17476 5 17523
mp 583 17524 2201
mp 594 17525 2201
spec 92 17 2201
mp 5149 17526 17527
mp 955 17528 2201
= 7 296
imp 17530 89
all 17531
imp 17532 89
* 15629 17
s 17534
= 15661 17535
imp 17536 89
all 17537
imp 17538 89
imp 17533 17539
all 17540
imp 17541 89
all 17542
imp 17543 89
= 7 376
imp 17545 89
all 17546
imp 17547 89
* 14286 1
* 14317 17
s 17550
= 17549 17551
imp 17552 89
all 17553
imp 17554 89
imp 17548 17555
all 17556
imp 17557 89
all 17558
imp 17559 89
* 127 17535
+ 17561 17
* 15629 17562
s 17563
= 15661 17564
imp 17565 89
all 17566
imp 17567 89
imp 17533 17568
all 17569
* 17 15488
+ 17571 1
spec 17558 17572 2201
* 934 1
= 17574 5
imp 17575 89
all 17576
imp 17577 89
s 15734
* 15346 17579
* 112 17579
+ 17581 5
* 14025 17582
s 17583
= 1 17564
* 15629 1
s 17586
* 127 17587
+ 17588 1
* 15629 17589
s 17590
* 15631 17587
= 17591 17592
* 14317 1
s 17594
* 5 17595
+ 17596 1
* 14317 17597
s 17598
* 14317 5
s 17600
* 17601 17595
= 17599 17602
all 17603
spec 634 14025 2201
spec 17604 112 17605
spec 17593 5 17606
refl 17584
law 17608
subst 17585 17584 17580 17607 17609
imp 3904 89
* 15631 17535
= 15661 17612
imp 17613 89
all 17614
imp 17615 89
* 14317 234
s 17617
= 17574 17618
imp 17619 89
all 17620
imp 17621 89
* 17618 5
= 17574 17623
imp 17624 89
all 17625
imp 17626 89
imp 17622 17627
= 15581 17
imp 17629 89
all 17630
imp 17631 89
= 15581 69
imp 17633 89
all 17634
imp 17635 89
imp 17632 17636
all 17637
* 193 375
s 17639
spec 489 17640 2201
spec 17638 15346 17641
spec 17628 17579 17642
= 7 234
imp 17644 89
all 17645
imp 17646 89
= 17549 17618
imp 17648 89
all 17649
imp 17650 89
imp 15658 17651
spec 17652 1 2201
spec 209 127 15234
spec 492 1 2201
spec 491 127 17655
mp 17533 17656 2201
mp 4516 17654 17657
mp 17611 17658 2201
mp 17647 17653 17659
mp 15665 17643 17660
mp 17616 2201 17661
intro 17662
* 14317 112
s 17664
* 17618 17665
= 17549 17666
imp 17667 89
all 17668
imp 17669 89
subst 2245 1 127 2201 2247
* 376 298
s 17672
* 17673 1
= 17674 5
imp 17675 89
all 17676
imp 17677 89
* 17579 15346
= 1 17612
* 15631 1
* 1 15631
= 17681 17682
spec 66 15346 2201
spec 17683 17579 17684
refl 17580
law 17686
subst 17680 17580 17679 17685 17687
* 13282 1
= 17689 17535
imp 17690 89
all 17691
imp 17692 89
= 17674 17665
imp 17694 89
all 17695
imp 17696 89
* 17665 5
= 17674 17698
imp 17699 89
all 17700
imp 17701 89
imp 17697 17702
* 338 327
s 17704
* 17705 1
= 17706 17
imp 17707 89
all 17708
imp 17709 89
= 17706 69
imp 17711 89
all 17712
imp 17713 89
imp 17710 17714
all 17715
spec 489 13253 2201
spec 17716 17579 17717
spec 17703 15346 17718
* 13253 17
= 17720 17579
spec 17691 17 2201
mp 17721 17722 2201
intro 17723
mp 17693 17719 17724
subst 17678 17679 17580 17688 17725
subst 17670 127 1 17671 17726
mp 17616 2201 17727
intro 17728
mp 17611 17663 17729
intro 17730
dne 17731
subst 17578 17580 17584 17610 17732
intro 17733
gen 17734
mp 17570 17573 17735
intro 17736
mp 17560 2201 17737
intro 17738
gen 17739
mp 17461 2201 17740
intro 17741
dne 17742
mp 17544 2201 17743
intro 17744
gen 17745
mp 17464 17529 17746
intro 17747
dne 17748
mp 17457 2201 17749
intro 17750
gen 17751
mp 17388 17446 17752
intro 17753
dne 17754
intro 17755
intro 17756
gen 17757
mp 17403 17442 17758
mp 17391 17395 17759
intro 17760
intro 17761
gen 17762
gen 17763
mp 666 17384 17764
intro 17765
s 148
* 17 17767
+ 17768 5
* 112 17769
s 17770
= 17771 1
* 17 17
* 5 17773
* 1 17774
+ 2381 5973
+ 17775 17776
+ 51 17777
s 572
* 17779 17767
= 1 17780
= 17780 1
+ 51 5973
+ 51 2381
* 17783 17784
+ 51 5975
+ 51 8764
* 17786 17787
= 17788 1
+ 17775 5973
+ 17784 17790
* 5 16488
+ 17792 5975
+ 17787 17793
= 17794 1
+ 2381 17790
+ 51 17796
+ 8764 17793
+ 51 17798
= 17799 456
+ 17792 1
+ 8764 17801
+ 8764 1
+ 17792 17803
= 17802 17804
+ 8810 8
+ 8810 1
+ 5 17807
= 17806 17808
all 17809
spec 34 2381 2201
spec 17810 17775 17811
spec 17805 5973 17812
refl 17797
law 17814
subst 17800 17796 17777 17813 17815
+ 17787 1
+ 51 17803
= 17817 17818
spec 7842 2381 7843
spec 17819 17790 17820
subst 17795 17797 17778 17816 17821
* 51 17784
* 5973 17784
+ 17823 17824
* 51 17787
* 5975 17787
+ 17826 17827
= 17828 1
+ 17784 17824
+ 17787 17827
= 17831 17817
= 17827 1
+ 5973 17775
+ 5975 1
+ 1 5975
= 17835 17836
spec 15 5973 2201
spec 17837 17775 17838
* 5973 2381
+ 16781 17840
* 5975 51
* 5975 8764
+ 17842 17843
= 17844 1
+ 5973 17840
+ 5975 17843
= 17847 17835
= 17843 1
* 1 17773
* 5 17850
* 5 16487
* 17 17852
= 17853 1
* 64 17773
spec 9498 17773 9499
* 59 17773
* 69 16487
* 1 16487
= 17858 17859
refl 17857
law 17861
subst 17860 59 64 2512 17862
= 1 17858
spec 84 17773 9545
subst 17864 17857 17851 17865 17862
subst 17854 17857 17855 17863 17866
subst 17854 17855 17775 17856 17867
* 17 2381
* 5 17869
* 112 8764
* 17 17871
= 17872 70
= 17871 1
* 2381 17
* 8764 1
* 5 478
= 17876 17877
spec 85 17 9311
spec 17878 17 17879
* 70 17
* 148 112
= 17882 6007
spec 6030 1 6031
refl 17881
law 17885
subst 17883 70 2381 17884 17886
= 1 17882
spec 16721 1 16722
spec 5998 17 17889
subst 17888 17881 17869 17890 17886
subst 17874 17881 17875 17887 17891
subst 17874 17875 17850 17880 17892
refl 17870
law 17894
subst 17873 17869 17850 17893 17895
spec 6041 2381 6042
subst 17849 17870 17851 17896 17897
subst 17849 17851 17775 17868 17898
refl 17846
law 17900
subst 17848 17840 17775 17899 17901
+ 1 17843
= 17844 17903
spec 53 5973 2201
refl 17841
law 17906
subst 17904 16781 5973 17905 17907
subst 17845 17846 17834 17902 17908
* 5975 456
+ 17842 6039
= 17910 17911
* 16507 8
* 16507 5
+ 17914 16715
= 17913 17915
all 17916
spec 74 5973 2201
spec 17917 51 17918
spec 17912 2381 17919
subst 17833 17841 17834 17909 17920
subst 17833 17834 17790 17839 17921
refl 17830
law 17923
subst 17832 17824 17790 17922 17924
+ 1 17827
= 17828 17926
= 17826 1
* 51 51
* 51 2381
+ 17929 17930
* 51 8764
+ 17929 17932
= 17933 1
+ 51 17930
+ 51 17932
= 17936 456
spec 56 2381 2201
refl 17935
law 17939
subst 17937 17930 2381 17938 17940
+ 1 17932
= 17933 17942
spec 56 51 2201
refl 17931
law 17945
subst 17943 17929 51 17944 17946
subst 17934 17935 17784 17941 17947
* 51 456
+ 17929 55
= 17949 17950
spec 9432 51 9433
spec 17951 2381 17952
subst 17928 17931 17784 17948 17953
refl 17825
law 17955
subst 17927 17823 17784 17954 17956
subst 17829 17830 17791 17925 17957
* 17786 1
+ 55 6039
= 17959 17960
spec 2376 5973 2377
spec 17961 17784 17962
subst 17789 17825 17791 17958 17963
subst 17789 17791 17778 17822 17964
* 17783 625
* 17786 17767
= 17967 17959
= 17767 1
+ 2381 51
+ 1 8764
= 17803 17971
spec 15 2381 2201
spec 17972 51 17973
s 2381
+ 8764 51
= 1 17976
= 17976 1
+ 2381 0
s 17979
+ 8764 0
s 17981
= 17982 193
add0 2381
law 17984
refl 17980
law 17986
subst 17983 17979 2381 17985 17987
addS 2381 0
law 17989
subst 17978 17980 17975 17988 17990
refl 17970
law 17992
subst 17977 17970 17975 17991 17993
= 17767 193
refl 625
law 17996
subst 17995 70 2381 17884 17997
subst 17969 17975 17970 17994 17998
subst 17969 17970 17784 17974 17999
refl 17966
law 18001
subst 17968 625 17784 18000 18002
* 1 17767
= 17780 18004
= 17779 1
+ 5973 51
spec 17837 51 17838
s 5973
+ 5975 51
= 1 18010
= 18010 1
+ 5973 0
s 18013
+ 5975 0
s 18015
= 18016 193
add0 5973
law 18018
refl 18014
law 18020
subst 18017 18013 5973 18019 18021
addS 5973 0
law 18023
subst 18012 18014 18009 18022 18024
refl 18007
law 18026
subst 18011 18007 18009 18025 18027
= 17779 193
refl 630
law 18030
subst 18029 69 5973 6032 18031
subst 18006 18009 18007 18028 18032
subst 18006 18007 17783 18008 18033
refl 631
law 18035
subst 18005 630 17783 18034 18036
subst 17782 17966 17785 18003 18037
subst 17782 17785 17778 17965 18038
subst 17781 631 17778 18039 18036
+ 17777 51
+ 8764 5975
+ 17792 18042
+ 18043 51
= 18044 1
+ 51 17776
+ 17775 18046
+ 17792 456
+ 51 17801
= 18048 18049
* 17 16510
+ 18051 8
+ 18051 1
+ 5 18053
= 18052 18054
all 18055
spec 34 17775 2201
spec 18056 51 18057
spec 18050 17776 18058
+ 17776 51
+ 17775 18060
+ 18042 51
+ 17792 18062
= 18063 17801
= 18062 1
+ 2381 17783
+ 8764 456
= 18067 17818
spec 17810 51 17811
spec 18068 5973 18069
+ 2381 18007
+ 8764 18010
= 18072 17803
refl 18071
law 18074
subst 18073 18007 17783 18008 18075
+ 18042 1
+ 8764 17835
= 18077 18078
+ 8810 5
+ 18080 1
= 18081 17806
all 18082
spec 23 2381 2201
spec 18083 5973 18084
spec 18079 51 18085
subst 18065 18071 18066 18076 18086
subst 18065 18066 18046 18070 18087
refl 18061
law 18089
subst 18064 18060 18046 18088 18090
+ 18043 1
+ 17792 18077
= 18092 18093
+ 18051 5
+ 18095 1
= 18096 18052
all 18097
spec 23 17775 2201
spec 18098 17776 18099
spec 18094 51 18100
subst 18045 18061 18047 18091 18101
subst 18045 18047 17778 18059 18102
s 17777
= 1 18044
+ 17777 0
s 18106
+ 18043 0
s 18108
= 18109 193
add0 17777
law 18111
refl 18107
law 18113
subst 18110 18106 17777 18112 18114
addS 17777 0
law 18116
subst 18045 18107 18104 18115 18117
refl 18041
law 18119
subst 18105 18041 18104 18118 18120
= 17771 193
= 17770 1
* 1 5973
+ 18124 5
+ 1 18125
* 17 18126
* 5 5975
+ 18128 17
+ 5 18129
* 112 18130
= 18131 1
* 17 18125
+ 70 18133
* 112 18129
+ 148 18135
= 18136 1
+ 2381 18133
+ 8764 18135
= 18139 17803
= 18135 1
* 17 18124
+ 18142 69
* 112 18128
+ 18144 572
= 18145 1
+ 17775 69
+ 17792 572
= 18148 17801
refl 18147
law 18150
subst 18149 69 5973 6032 18151
+ 1 572
= 18145 18153
= 18144 1
* 17 5973
* 1 18156
* 5 17156
= 18158 59
= 17156 1
* 5973 17
spec 6041 17 6042
* 69 17
= 17162 6007
refl 18163
law 18165
subst 18164 69 5973 6032 18166
= 1 17162
* 572 1
* 112 70
= 18169 18170
spec 16721 5 16722
spec 18171 17 18172
subst 18168 18163 18156 18173 18166
subst 18160 18163 18161 18167 18174
subst 18160 18161 17774 18162 18175
refl 18157
law 18177
subst 18159 18156 17774 18176 18178
* 2381 5973
spec 17878 5973 17879
* 70 5973
* 148 5975
= 18183 16486
refl 18182
law 18185
subst 18184 70 2381 17884 18186
= 1 18183
spec 5998 5973 17889
subst 18188 18182 18142 18189 18186
subst 18155 18182 18180 18187 18190
subst 18155 18180 18157 18181 18191
subst 18155 18157 17775 18179 18192
refl 18143
law 18194
subst 18154 18142 17775 18193 18195
subst 18146 18147 17790 18152 18196
+ 18128 1
* 112 18198
+ 18144 478
= 18199 18200
spec 16688 18124 16689
spec 18201 5 18202
subst 18141 18143 17790 18197 18203
refl 18138
law 18205
subst 18140 18133 17790 18204 18206
+ 1 18135
= 18136 18208
refl 18134
law 18210
subst 18209 70 2381 17884 18211
subst 18137 18138 17796 18207 18212
spec 16688 1 16689
spec 9956 18125 18214
subst 18132 18134 17796 18213 18215
subst 18132 17796 17777 17813 18216
= 17770 478
= 17769 1
+ 18125 1
+ 18129 5
= 18221 1
+ 18124 13
+ 18128 8
+ 5 18198
= 18224 18225
* 17 16507
+ 18227 8
+ 18227 1
+ 5 18229
= 18228 18230
all 18231
spec 34 18124 2201
spec 18232 1 18233
spec 18226 5 18234
+ 18124 8
+ 18128 18
= 18237 18198
refl 18236
law 18239
subst 18238 8 13 16089 18240
+ 18129 1
+ 18128 25
= 18242 18243
+ 18227 5
+ 18245 1
= 18246 18228
all 18247
spec 23 18124 2201
spec 18248 5 18249
spec 18244 1 18250
subst 18222 18236 18223 18241 18251
subst 18222 18223 18126 18235 18252
= 17769 13
= 17768 1
* 5 17784
* 17 17787
= 18257 1
+ 5 18124
spec 15260 18124 15261
* 5 2381
+ 5884 18261
* 17 8764
+ 15903 18263
= 18264 1
+ 5 18261
+ 17 18263
= 18267 25
= 18263 1
* 64 17
spec 9498 17 9499
* 59 17
* 69 112
= 18273 6007
refl 18272
law 18275
subst 18274 59 64 2512 18276
= 1 18273
spec 84 17 9545
subst 18278 18272 18261 18279 18276
subst 18269 18272 18270 18277 18280
subst 18269 18270 18124 18271 18281
refl 18266
law 18283
subst 18268 18261 18124 18282 18284
+ 1 18263
= 18264 18286
refl 18262
law 18288
subst 18287 5884 5 15921 18289
subst 18265 18266 18259 18285 18290
spec 15928 2381 15929
subst 18258 18262 18259 18291 18292
subst 18258 18259 18125 18260 18293
= 17768 70
refl 626
law 18296
subst 18295 625 17784 18000 18297
subst 18255 18256 18125 18294 18298
refl 627
law 18300
subst 18254 626 18125 18299 18301
subst 18219 18220 18126 18253 18302
refl 628
law 18304
subst 18218 627 18126 18303 18305
subst 18123 18127 17777 18217 18306
refl 629
law 18308
subst 18122 628 17777 18307 18309
subst 17772 18104 18041 18121 18310
subst 17772 18041 17778 18103 18311
subst 17772 17778 631 18040 18312
gen 18313
gen 18314
gen 18315
mp 635 17766 18316
intro 18317
* 12643 5
* 13253 1
s 18320
= 18319 18321
imp 18322 89
all 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
= 58 234
imp 18329 89
all 18330
spec 14022 193 2201
spec 460 1 2201
mp 460 18332 18333
imp 853 186
imp 13889 18335
spec 17428 17 17429
spec 18336 112 18337
+ 193 5
= 18339 17
spec 644 5 2201
+ 6 17
= 18342 1
+ 51 13
+ 168 5
= 1 18345
= 18345 1
+ 51 17
+ 18348 5
= 18349 1
+ 51 18
= 18351 456
refl 7840
law 18353
subst 18352 8 13 16089 18354
+ 18348 1
+ 51 25
= 18356 18357
spec 7842 5 7843
spec 18358 1 18359
subst 18350 7840 18344 18355 18360
= 18345 13
= 168 1
+ 5 51
spec 15260 51 15261
+ 17 51
= 1 18366
= 18366 1
s 5620
s 5622
= 18370 193
refl 18369
law 18372
subst 18371 5620 5 5879 18373
addS 5 0
law 18375
subst 18368 18369 6 18374 18376
refl 18364
law 18378
subst 18367 18364 6 18377 18379
subst 18363 18364 2372 18365 18380
refl 7
law 18382
subst 18362 6 2372 18381 18383
subst 18347 7839 18344 18361 18384
subst 18346 7 18344 18385 18383
+ 456 5
spec 7842 1 7843
spec 7841 5 18388
= 18342 42
= 6 1
+ 1 51
spec 15 1 2201
spec 14 51 18393
= 1 18364
= 18364 1
+ 1 0
s 18397
= 18369 193
add0 1
law 18400
refl 18398
law 18402
subst 18399 18397 1 18401 18403
addS 1 0
law 18405
subst 18396 18398 193 18404 18406
refl 18392
law 18408
subst 18395 18392 193 18407 18409
subst 18391 18392 456 18394 18410
refl 18339
law 18412
subst 18390 193 456 18411 18413
subst 18343 18387 18344 18389 18414
subst 18343 18344 7 18386 18415
subst 18343 7 17 2201 18416
mp 18340 18341 18417
intro 18418
mp 646 18338 18419
mp 1770 18420 2201
mp 5373 18334 18421
* 14168 5
s 17689
= 18423 18424
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
all 18429
imp 18430 89
* 12643 1
* 12642 12642
* 12642 18433
s 18434
= 18432 18435
imp 18436 89
all 18437
= 456 12642
imp 18439 89
all 18440
imp 18441 89
spec 570 603 2201
spec 6824 234 6825
mp 6814 18444 6827
mp 14069 18445 2201
mp 18442 18443 18446
* 296 298
s 18448
* 18449 5
s 17674
= 18450 18451
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
* 335 17
* 335 14167
* 18459 18460
+ 18461 5
* 14168 18462
= 18463 18424
imp 18464 89
all 18465
imp 18466 89
* 373 12642
* 10882 18468
+ 18469 1
spec 18456 18470 2201
* 12643 18470
* 13253 18469
s 18473
= 18472 18474
spec 18465 18469 2201
= 18463 1
* 12643 18469
+ 18478 18432
* 14168 18461
+ 18480 18423
= 18481 1
+ 18478 18435
* 14167 14167
* 14167 18484
s 18485
+ 18480 18486
= 18487 1
* 735 18469
s 18489
+ 18478 18490
* 13191 18461
s 18492
+ 18480 18493
= 18494 1
+ 12643 735
* 18496 18469
s 18497
+ 14168 13191
* 18499 18461
s 18500
* 1 18461
s 18502
= 18501 18503
= 1 13282
= 13282 1
+ 373 168
* 18507 375
s 18508
+ 335 373
* 18510 337
s 18511
= 18512 1
+ 12642 735
s 18514
= 1 18499
+ 14168 1
+ 14167 1
s 18518
= 18517 18519
spec 11 12642 2201
spec 18520 735 18521
refl 18496
law 18523
subst 18516 18496 18515 18522 18524
= 18512 193
* 18510 1
+ 789 527
= 18527 18528
+ 296 5
* 18530 1
+ 6956 59
= 18531 18532
all 18533
spec 80 373 2201
spec 18534 168 18535
spec 18529 375 18536
refl 18509
law 18538
subst 18526 18508 18514 18537 18539
subst 18513 18515 18496 18525 18540
s 6623
= 13282 18542
s 1455
= 1 18510
addS 373 17
law 18546
refl 18507
law 18548
subst 18545 18507 18544 18547 18549
= 296 193
+ 335 112
= 1 18552
refl 1455
law 18554
subst 18553 1455 127 2201 18555
refl 335
law 18557
subst 18551 127 1455 18556 18558
subst 16057 18544 18507 18550 18559
refl 13253
law 18561
subst 18543 335 18507 18560 18562
subst 18506 18509 18496 18541 18563
subst 18505 13253 18496 18564 18562
refl 18498
law 18566
subst 18504 18496 13253 18565 18567
+ 18478 18489
s 18569
+ 18480 18492
s 18571
= 18572 193
= 1 18500
* 18499 1
* 14168 1
* 13191 1
+ 18576 18577
= 18575 18578
+ 18449 5
* 18580 1
* 18449 1
+ 18582 59
= 18581 18583
all 18584
spec 80 12643 2201
spec 18585 735 18586
spec 18579 18469 18587
refl 18497
law 18589
subst 18574 18497 18569 18588 18590
refl 18570
law 18592
subst 18573 18569 18497 18591 18593
addS 18478 18489
law 18595
subst 18495 18570 18498 18594 18596
subst 18495 18498 18474 18568 18597
+ 18480 193
= 18487 18599
= 1 18492
= 18492 1
* 168 10882
* 375 18468
* 18603 18604
* 337 18460
* 1 18606
= 18607 18485
* 373 18459
= 1 18609
= 18609 1
* 373 273
* 335 12407
= 18613 789
refl 18612
law 18615
subst 18614 273 375 2201 18616
+ 18128 8764
+ 5973 18618
+ 5 18619
= 1 18613
= 18613 1
+ 5 5973
* 16629 18623
* 16036 16490
= 18625 1
+ 18623 18618
+ 16490 1
+ 17 17835
= 18628 18629
spec 15809 5973 15810
spec 18630 18618 18631
* 51 18623
* 112 18623
+ 18633 18634
* 51 16490
* 127 16490
+ 18636 18637
= 18638 1
+ 18623 18634
+ 16490 18637
= 18641 18628
= 18637 1
+ 8764 18128
+ 1 8810
= 17807 18645
spec 15 8764 2201
spec 18646 18128 18647
* 112 5973
+ 148 18649
* 127 5975
+ 146 18651
= 18652 1
+ 8764 18649
+ 8810 18651
= 18655 17807
= 18651 1
* 5 572
* 17 10612
= 18659 70
refl 18658
law 18661
subst 18660 572 5975 16863 18662
* 8764 17
* 8810 1
* 17 9277
= 18665 18666
spec 5999 112 6000
spec 18667 17 18668
* 148 17
* 146 112
= 18671 6007
refl 18670
law 18673
subst 18672 148 8764 17195 18674
= 1 18671
* 146 1
* 127 70
= 18677 18678
spec 9262 5 9263
spec 18679 17 18680
subst 18676 18670 18649 18681 18674
subst 18657 18670 18664 18675 18682
subst 18657 18664 18658 18669 18683
subst 18657 18658 18128 18663 18684
refl 18654
law 18686
subst 18656 18649 18128 18685 18687
+ 1 18651
= 18652 18689
refl 18650
law 18691
subst 18690 148 8764 17195 18692
subst 18653 18654 18644 18688 18693
* 127 25
+ 146 9277
= 18695 18696
* 234 8
+ 6003 9314
= 18698 18699
all 18700
spec 74 112 2201
spec 18701 5 18702
spec 18697 5973 18703
subst 18643 18650 18644 18694 18704
subst 18643 18644 18618 18648 18705
refl 18640
law 18707
subst 18642 18634 18618 18706 18708
+ 1 18637
= 18638 18710
= 18636 1
* 51 5973
+ 238 18713
+ 2353 17240
= 18715 1
+ 5 18713
+ 17 17240
= 18718 25
spec 56 5973 2201
refl 18717
law 18721
subst 18719 18713 5973 18720 18722
+ 1 17240
= 18715 18724
refl 18714
law 18726
subst 18725 238 5 2359 18727
subst 18716 18717 18623 18723 18728
spec 17260 5973 17261
subst 18712 18714 18623 18729 18730
refl 18635
law 18732
subst 18711 18633 18623 18731 18733
subst 18639 18640 18627 18709 18734
spec 17355 18623 17356
subst 18626 18635 18627 18735 18736
subst 18626 18627 18620 18632 18737
* 16629 273
* 16036 12407
= 18740 17353
= 12407 1
* 18348 5
* 16629 17
= 18744 1
+ 238 69
+ 2353 572
= 18747 1
+ 5 69
+ 17 572
= 18750 25
refl 18749
law 18752
subst 18751 69 5973 6032 18753
= 18747 18153
refl 18746
law 18756
subst 18755 238 5 2359 18757
subst 18748 18749 18623 18754 18758
= 17334 17337
spec 2376 17 2377
spec 18760 5 18761
subst 18745 18746 18623 18759 18762
= 12407 2381
= 373 1
spec 13704 51 13705
= 1 16818
= 16818 1
= 16822 193
add0 17
law 18770
refl 18370
law 18772
subst 18769 5622 17 18771 18773
addS 17 0
law 18775
subst 18768 18370 168 18774 18776
refl 18366
law 18778
subst 18767 18366 168 18777 18779
subst 18765 18366 18348 18766 18780
refl 273
law 18782
subst 18764 168 18348 18781 18783
subst 18742 18743 18623 18763 18784
refl 18739
law 18786
subst 18741 273 18623 18785 18787
* 1 12407
= 18613 18789
subst 18790 373 16629 16835 18616
subst 18622 18739 18624 18788 18791
subst 18622 18624 18620 18738 18792
subst 18621 18612 18620 18793 18616
+ 5 8764
* 18348 18795
+ 17 8810
* 16629 18797
= 18798 1
+ 5973 18128
+ 18795 18800
+ 5975 18227
+ 18797 18802
= 18803 1
+ 8764 18800
+ 5 18805
+ 8810 18802
+ 17 18807
= 18808 25
= 18807 1
+ 5973 18644
+ 8810 18227
+ 5975 18812
= 18813 17835
refl 18811
law 18815
subst 18814 18644 18618 18648 18816
+ 8810 17835
+ 5975 17807
= 18818 18819
+ 8766 8
+ 8766 1
+ 5 18822
= 18821 18823
all 18824
spec 34 8764 2201
spec 18825 5973 18826
spec 18820 18128 18827
subst 18810 18811 18619 18817 18828
refl 18806
law 18830
subst 18809 18805 18619 18829 18831
+ 18797 1
+ 17 17807
= 18833 18834
spec 15809 8764 15810
spec 18835 18800 18836
subst 18804 18806 18620 18832 18837
* 51 18795
* 17 18795
+ 18839 18840
* 51 18797
* 112 18797
+ 18842 18843
= 18844 1
+ 18795 18840
+ 18797 18843
= 18847 18833
= 18843 1
+ 69 18263
* 112 8810
+ 572 18851
= 18852 1
+ 5973 18263
+ 5975 18851
= 18855 17835
= 18851 1
* 5973 112
spec 6041 112 6042
* 572 127
= 18860 9355
refl 18273
law 18862
subst 18861 69 5973 6032 18863
= 1 18860
spec 18171 112 18172
subst 18865 18273 18263 18866 18863
subst 18857 18273 18858 18864 18867
subst 18857 18858 18128 18859 18868
refl 18854
law 18870
subst 18856 18263 18128 18869 18871
+ 1 18851
= 18852 18873
refl 18850
law 18875
subst 18874 69 5973 6032 18876
subst 18853 18854 18800 18872 18877
* 112 25
+ 572 478
= 18879 18880
spec 16688 5 16689
spec 18881 8764 18882
subst 18849 18850 18800 18878 18883
refl 18846
law 18885
subst 18848 18840 18800 18884 18886
+ 1 18843
= 18844 18888
= 18842 1
+ 238 17932
* 51 8810
+ 2353 18892
= 18893 1
+ 5 17932
+ 17 18892
= 18896 25
spec 56 8764 2201
refl 18895
law 18899
subst 18897 17932 8764 18898 18900
+ 1 18892
= 18893 18902
refl 18891
law 18904
subst 18903 238 5 2359 18905
subst 18894 18895 18795 18901 18906
spec 17260 8764 17261
subst 18890 18891 18795 18907 18908
refl 18841
law 18910
subst 18889 18839 18795 18909 18911
subst 18845 18846 18801 18887 18912
spec 18760 18795 18761
subst 18799 18841 18801 18913 18914
subst 18799 18801 18620 18838 18915
* 18348 10882
* 16629 18459
= 18918 17334
= 18459 1
* 16629 5
* 16036 17
= 18922 1
+ 238 148
+ 2353 146
= 18925 1
+ 5 148
+ 17 146
= 18928 25
refl 18927
law 18930
subst 18929 148 8764 17195 18931
+ 1 146
= 18925 18933
refl 18924
law 18935
subst 18934 238 5 2359 18936
subst 18926 18927 18795 18932 18937
spec 17355 5 17356
subst 18923 18924 18795 18938 18939
= 18459 2381
refl 10882
law 18942
subst 18941 373 16629 16835 18943
subst 18920 18921 18795 18940 18944
refl 18917
law 18946
subst 18919 10882 18795 18945 18947
* 1 18459
= 18609 18949
refl 18603
law 18951
subst 18950 168 18348 18781 18952
subst 18611 18917 18796 18948 18953
subst 18611 18796 18620 18916 18954
subst 18611 18620 18612 18794 18955
subst 18611 18612 12642 18617 18956
subst 18610 18603 12642 18957 18952
* 14167 1
= 18959 18485
= 1 18606
= 18606 1
* 375 373
* 18963 12642
* 337 335
* 18965 14167
* 1 14167
= 18966 18967
spec 6637 373 6638
refl 18964
law 18970
subst 18968 18963 12642 18969 18971
= 1 18966
* 18965 1
* 337 789
= 18974 18975
spec 6668 373 6669
spec 18976 12642 18977
subst 18973 18964 18604 18978 18971
subst 18962 18964 18433 18972 18979
refl 18604
law 18981
subst 18961 18604 18433 18980 18982
refl 18434
law 18984
subst 18960 18433 18604 18983 18985
subst 18608 12642 18603 18958 18986
* 18459 1
* 13191 18988
* 18609 5956
= 18989 18990
* 13237 59
* 786 9809
= 18992 18993
all 18994
* 8115 59
* 1376 70
= 18996 18997
all 18998
all 18999
spec 578 168 2201
spec 19000 375 19001
spec 18995 10882 19002
spec 18991 18468 19003
subst 18602 18605 18434 18987 19004
refl 18489
law 19006
subst 18601 18489 18434 19005 19007
refl 18483
law 19009
subst 18600 18434 18489 19008 19010
subst 18488 18491 18474 18598 19011
+ 18480 1
= 18481 19013
refl 18479
law 19015
subst 19014 18432 18435 2201 19016
subst 18482 18483 18474 19012 19017
+ 18461 1
* 14168 19019
+ 18480 18576
= 19020 19021
* 18449 8
+ 18450 18582
= 19023 19024
all 19025
spec 74 12643 2201
spec 19026 18469 19027
spec 19022 1 19028
subst 18477 18479 18474 19018 19029
mp 18475 18476 19030
intro 19031
mp 18467 18471 19032
intro 19033
mp 18458 2201 19034
intro 19035
gen 19036
mp 18438 18447 19037
intro 19038
dne 19039
mp 18431 2201 19040
intro 19041
gen 19042
mp 18331 18422 19043
intro 19044
dne 19045
mp 18328 2201 19046
intro 19047
gen 19048
mp 601 2201 19049
intro 19050
dne 19051
intro 19052
intro 19053
intro 19054
intro 19055
gen 19056
gen 19057
gen 19058
gen 19059
mp 624 18318 19060
intro 19061
* 10612 69
= 19063 1
* 112 83
* 112 69
* 127 19066
= 19067 1
* 112 9497
* 146 148
= 1 19070
spec 18679 70 18680
refl 574
law 19073
subst 19071 574 19069 19072 19074
= 19067 9277
= 19066 1
* 17 148
= 1 19078
= 19078 1
= 19078 70
refl 9497
law 19082
subst 19081 70 2381 17884 19083
subst 19080 18261 18124 18282 19084
subst 19079 9497 18124 19085 19083
* 17 64
= 18649 1
* 1 69
= 18658 59
refl 19089
law 19091
subst 19090 69 5973 6032 19092
* 2381 5
spec 17878 5 17879
* 70 5
= 18670 2381
refl 19096
law 19098
subst 19097 70 2381 17884 19099
= 1 18670
spec 5998 5 17889
subst 19101 19096 19087 19102 19099
subst 19088 19096 19094 19100 19103
subst 19088 19094 19089 19095 19104
subst 19088 19089 18124 19093 19105
= 19066 478
refl 83
law 19108
subst 19107 59 64 2512 19109
subst 19077 19087 18124 19106 19110
subst 19077 18124 9497 19086 19111
refl 19065
law 19113
subst 19076 83 9497 19112 19114
subst 19068 19069 574 19075 19115
spec 17171 59 17172
subst 19064 19065 574 19116 19117
gen 19118
gen 19119
gen 19120
gen 19121
mp 579 19062 19122
intro 19123
spec 561 1 2201
mp 469 19125 2201
* 17 17773
s 19127
= 1403 19128
imp 19129 89
all 19130
imp 19131 89
s 59
* 6 19133
= 19134 565
spec 19130 19133 2201
s 64
* 193 19137
* 1 1
* 1 19139
s 19140
= 19138 19141
subst 5140 5 193 2201 5402
* 6 5
s 19144
* 12879 19145
= 19146 1
+ 19139 19140
+ 19139 19148
+ 19139 19149
+ 1 19150
+ 1 19151
+ 1 19152
+ 51 19153
+ 51 19154
* 193 193
* 193 19156
s 19157
* 6 6
* 6 19159
s 19160
= 1 19161
= 19161 1
+ 19154 51
+ 563 564
+ 563 19165
+ 563 19166
+ 5 19167
+ 5 19168
+ 5 19169
+ 51 19170
+ 19171 51
= 19172 1
+ 19153 51
+ 51 19174
+ 19170 51
+ 51 19176
= 19177 456
= 19176 1
+ 51 19152
+ 1 19180
spec 17290 19152 17292
+ 19152 51
+ 1 19183
+ 19169 51
+ 5 19185
= 19186 8
= 19185 1
+ 51 19151
+ 1 19189
spec 17290 19151 17292
+ 19151 51
+ 1 19192
+ 19168 51
+ 5 19194
= 19195 8
= 19194 1
+ 51 19150
+ 1 19198
spec 17290 19150 17292
+ 19150 51
+ 1 19201
+ 19167 51
+ 5 19203
= 19204 8
= 19203 1
+ 51 19149
+ 19139 19207
+ 563 456
+ 563 1
+ 51 19210
= 19209 19211
+ 17773 8
+ 17773 1
+ 5 19214
= 19213 19215
all 19216
spec 34 19139 2201
spec 19217 51 19218
spec 19212 19149 19219
+ 19149 51
+ 19139 19221
+ 19166 51
+ 563 19223
= 19224 19210
= 19223 1
+ 51 19148
+ 19139 19227
spec 19212 19148 19219
+ 19148 51
+ 19139 19230
+ 19165 51
+ 563 19232
= 19233 19210
= 19232 1
+ 51 19140
+ 19139 19236
spec 19212 19140 19219
+ 19140 51
+ 19139 19239
+ 564 51
+ 563 19241
= 19242 19210
+ 564 1
+ 1 564
= 19244 19245
spec 15 19140 2201
spec 19246 51 19247
refl 19240
law 19249
subst 19243 19239 19236 19248 19250
+ 19165 1
+ 563 19244
= 19252 19253
+ 17773 5
+ 19255 1
= 19256 19213
all 19257
spec 23 19139 2201
spec 19258 19140 19259
spec 19254 51 19260
subst 19235 19240 19237 19251 19261
subst 19235 19237 19227 19238 19262
refl 19231
law 19264
subst 19234 19230 19227 19263 19265
+ 19166 1
+ 563 19252
= 19267 19268
spec 19258 19148 19259
spec 19269 51 19270
subst 19226 19231 19228 19266 19271
subst 19226 19228 19207 19229 19272
refl 19222
law 19274
subst 19225 19221 19207 19273 19275
+ 19167 1
+ 563 19267
= 19277 19278
spec 19258 19149 19259
spec 19279 51 19280
subst 19206 19222 19208 19276 19281
subst 19206 19208 19198 19220 19282
refl 19202
law 19284
subst 19205 19201 19198 19283 19285
+ 19168 1
+ 5 19277
= 19287 19288
spec 22 19150 15850
spec 19289 51 19290
subst 19197 19202 19199 19286 19291
subst 19197 19199 19189 19200 19292
refl 19193
law 19294
subst 19196 19192 19189 19293 19295
+ 19169 1
+ 5 19287
= 19297 19298
spec 22 19151 15850
spec 19299 51 19300
subst 19188 19193 19190 19296 19301
subst 19188 19190 19180 19191 19302
refl 19184
law 19304
subst 19187 19183 19180 19303 19305
+ 19170 1
+ 5 19297
= 19307 19308
spec 22 19152 15850
spec 19309 51 19310
subst 19179 19184 19181 19306 19311
subst 19179 19181 19154 19182 19312
refl 19175
law 19314
subst 19178 19174 19154 19313 19315
+ 19171 1
+ 51 19307
= 19317 19318
spec 7842 19153 7843
spec 19319 51 19320
subst 19173 19175 19155 19316 19321
s 19154
= 1 19172
+ 19154 0
s 19325
+ 19171 0
s 19327
= 19328 193
add0 19154
law 19330
refl 19326
law 19332
subst 19329 19325 19154 19331 19333
addS 19154 0
law 19335
subst 19173 19326 19323 19334 19336
refl 19164
law 19338
subst 19324 19164 19323 19337 19339
= 19161 193
= 19160 1
+ 1 19139
+ 1 19343
+ 51 19344
* 456 19345
+ 5 563
+ 5 19347
+ 51 19348
* 2372 19349
= 19350 1
+ 1 19149
+ 19345 19352
+ 5 19166
+ 19349 19354
= 19355 1
+ 19344 19352
+ 51 19357
+ 19348 19354
+ 51 19359
= 19360 456
= 19359 1
+ 19343 19352
+ 1 19363
+ 19347 19354
+ 5 19365
= 19366 8
= 19365 1
+ 19139 19352
+ 1 19369
+ 563 19354
+ 5 19371
= 19372 8
+ 563 8
+ 5 19210
= 19374 19375
spec 19217 1 19218
spec 19376 19149 19377
refl 19370
law 19379
subst 19373 19369 19151 19378 19380
+ 19347 1
= 19382 19375
spec 22 19139 15850
spec 19383 19352 19384
subst 19368 19370 19152 19381 19385
refl 19364
law 19387
subst 19367 19363 19152 19386 19388
+ 19348 1
+ 5 19382
= 19390 19391
spec 22 19343 15850
spec 19392 19352 19393
subst 19362 19364 19153 19389 19394
refl 19358
law 19396
subst 19361 19357 19153 19395 19397
+ 19349 1
+ 51 19390
= 19399 19400
spec 7842 19344 7843
spec 19401 19352 19402
subst 19356 19358 19154 19398 19403
* 51 19345
* 1 19345
+ 19405 19406
* 51 19349
* 5 19349
+ 19408 19409
= 19410 1
+ 19345 19406
+ 19349 19409
= 19413 19399
= 19409 1
* 1 19344
+ 52 19416
* 5 19348
+ 5884 19418
= 19419 1
+ 1 19416
+ 5 19418
= 19422 8
= 19418 1
* 1 19343
+ 19139 19425
* 5 19347
+ 563 19427
= 19428 19210
* 5 8
+ 563 59
= 19430 19431
spec 73 1 15949
spec 19432 19139 19433
refl 19426
law 19435
subst 19429 19425 19148 19434 19436
spec 19432 19343 19433
subst 19424 19426 19149 19437 19438
refl 19421
law 19440
subst 19423 19416 19149 19439 19441
+ 1 19418
= 19419 19443
refl 19417
law 19445
subst 19444 52 1 5887 19446
subst 19420 19421 19352 19442 19447
spec 15963 19344 15964
subst 19415 19417 19352 19448 19449
refl 19412
law 19451
subst 19414 19406 19352 19450 19452
+ 1 19409
= 19410 19454
= 19408 1
* 51 19344
+ 17929 19457
* 51 19348
+ 17929 19459
= 19460 1
+ 51 19457
+ 51 19459
= 19463 456
= 19459 1
* 51 19343
+ 55 19466
* 51 19347
+ 238 19468
= 19469 1
+ 1 19466
+ 5 19468
= 19472 8
= 19468 1
* 51 19139
+ 55 19475
* 51 563
+ 238 19477
= 19478 1
+ 1 19475
+ 5 19477
= 19481 8
spec 56 19139 2201
refl 19480
law 19484
subst 19482 19475 19139 19483 19485
+ 1 19477
= 19478 19487
refl 19476
law 19489
subst 19488 55 1 9975 19490
subst 19479 19480 19343 19486 19491
spec 9432 1 9433
spec 9431 19139 19493
subst 19474 19476 19343 19492 19494
refl 19471
law 19496
subst 19473 19466 19343 19495 19497
+ 1 19468
= 19469 19499
refl 19467
law 19501
subst 19500 55 1 9975 19502
subst 19470 19471 19344 19498 19503
spec 9431 19343 19493
subst 19465 19467 19344 19504 19505
refl 19462
law 19507
subst 19464 19457 19344 19506 19508
+ 1 19459
= 19460 19510
refl 19458
law 19512
subst 19511 17929 51 17944 19513
subst 19461 19462 19345 19509 19514
spec 17951 19344 17952
subst 19456 19458 19345 19515 19516
refl 19407
law 19518
subst 19455 19405 19345 19517 19519
subst 19411 19412 19353 19453 19520
spec 2376 1 2377
spec 2375 19345 19522
subst 19351 19407 19353 19521 19523
subst 19351 19353 19154 19404 19524
* 456 19156
* 2372 19159
= 19527 2373
= 19159 1
* 456 456
* 2372 2372
= 19531 1
+ 456 19343
spec 7841 19343 18388
* 1 456
+ 17949 19535
* 51 2372
* 5 2372
+ 19537 19538
= 19539 1
+ 456 19535
+ 2372 19538
= 19542 7839
= 19538 1
+ 52 19139
+ 5884 563
+ 1 563
= 19546 19547
refl 19545
law 19549
subst 19548 52 1 5887 19550
spec 15963 1 15964
subst 19544 19545 19343 19551 19552
refl 19541
law 19554
subst 19543 19535 19343 19553 19555
+ 1 19538
= 19539 19557
= 19537 1
+ 17929 238
= 19560 1
+ 51 55
+ 51 238
= 19563 456
refl 19562
law 19565
subst 19564 55 1 9975 19566
+ 1 238
= 19560 19568
refl 17950
law 19570
subst 19569 17929 51 17944 19571
subst 19561 19562 456 19567 19572
spec 17951 1 17952
subst 19559 17950 456 19573 19574
refl 19536
law 19576
subst 19558 17949 456 19575 19577
subst 19540 19541 19533 19556 19578
spec 2375 456 19522
subst 19532 19536 19533 19579 19580
subst 19532 19533 19345 19534 19581
* 456 193
* 2372 6
= 19584 2373
refl 19583
law 19586
subst 19585 193 456 18411 19587
* 1 6
= 19159 19589
refl 19156
law 19591
subst 19590 193 456 18411 19592
subst 19529 19583 19530 19588 19593
subst 19529 19530 19345 19582 19594
refl 19526
law 19596
subst 19528 19156 19345 19595 19597
* 1 19159
= 19160 19599
refl 19157
law 19601
subst 19600 193 456 18411 19602
subst 19342 19526 19346 19598 19603
subst 19342 19346 19154 19525 19604
refl 19158
law 19606
subst 19341 19157 19154 19605 19607
subst 19163 19323 19164 19340 19608
subst 19163 19164 19155 19322 19609
subst 19162 19158 19155 19610 19607
+ 51 456
+ 51 19343
* 19612 19613
+ 51 2372
+ 51 19347
* 19615 19616
= 19617 1
+ 1 19352
+ 51 19619
+ 19613 19620
+ 5 19354
+ 51 19622
+ 19616 19623
= 19624 1
+ 19343 19620
+ 51 19626
+ 19347 19623
+ 51 19628
= 19629 456
= 19628 1
+ 19139 19620
+ 1 19632
+ 563 19623
+ 5 19634
= 19635 8
= 19634 1
+ 19139 19619
+ 51 19638
+ 563 19622
+ 51 19640
= 19641 456
= 19640 1
spec 19376 19352 19377
subst 19643 19370 19152 19381 19644
refl 19639
law 19646
subst 19642 19638 19152 19645 19647
spec 19212 19619 19219
subst 19637 19639 19180 19648 19649
refl 19633
law 19651
subst 19636 19632 19180 19650 19652
spec 19383 19620 19384
subst 19631 19633 19181 19653 19654
subst 19631 19181 19154 19182 19655
refl 19627
law 19657
subst 19630 19626 19154 19656 19658
+ 19616 1
+ 51 19382
= 19660 19661
spec 7842 19343 7843
spec 19662 19620 19663
subst 19625 19627 19155 19659 19664
* 51 19613
* 456 19613
+ 19666 19667
* 51 19616
* 2372 19616
+ 19669 19670
= 19671 1
+ 19613 19667
+ 19616 19670
= 19674 19660
= 19670 1
+ 1 19148
+ 19613 19677
+ 5 19165
+ 19616 19679
= 19680 1
+ 19343 19677
+ 51 19682
+ 19347 19679
+ 51 19684
= 19685 456
= 19684 1
+ 19139 19677
+ 1 19688
+ 563 19679
+ 5 19690
= 19691 8
spec 19376 19148 19377
refl 19689
law 19694
subst 19692 19688 19352 19693 19695
spec 19383 19677 19384
subst 19687 19689 19619 19696 19697
refl 19683
law 19699
subst 19686 19682 19619 19698 19700
spec 19662 19677 19663
subst 19681 19683 19620 19701 19702
* 1 19613
+ 19666 19704
* 5 19616
+ 19669 19706
= 19707 1
+ 19613 19704
+ 19616 19706
= 19710 19660
= 19706 1
+ 52 19425
+ 5884 19427
= 19714 1
+ 1 19425
+ 5 19427
= 19717 8
refl 19716
law 19719
subst 19718 19425 19148 19434 19720
+ 1 19427
= 19714 19722
refl 19713
law 19724
subst 19723 52 1 5887 19725
subst 19715 19716 19677 19721 19726
spec 15963 19343 15964
subst 19712 19713 19677 19727 19728
refl 19709
law 19730
subst 19711 19704 19677 19729 19731
+ 1 19706
= 19707 19733
= 19669 1
+ 17929 19466
+ 17929 19468
= 19737 1
+ 51 19466
+ 51 19468
= 19740 456
refl 19739
law 19742
subst 19741 19466 19343 19495 19743
= 19737 19499
refl 19736
law 19746
subst 19745 17929 51 17944 19747
subst 19738 19739 19613 19744 19748
spec 17951 19343 17952
subst 19735 19736 19613 19749 19750
refl 19705
law 19752
subst 19734 19666 19613 19751 19753
subst 19708 19709 19678 19732 19754
spec 2375 19613 19522
subst 19676 19705 19678 19755 19756
subst 19676 19678 19620 19703 19757
refl 19673
law 19759
subst 19675 19667 19620 19758 19760
+ 1 19670
= 19671 19762
refl 19668
law 19764
subst 19763 19666 19613 19751 19765
subst 19672 19673 19621 19761 19766
* 19615 1
+ 55 2373
= 19768 19769
spec 2376 456 2377
spec 19770 19613 19771
subst 19618 19668 19621 19767 19772
subst 19618 19621 19155 19665 19773
* 193 1
s 19775
* 19612 19776
* 19615 19145
= 19778 19768
= 19145 1
+ 19343 51
+ 19347 51
= 19782 1
+ 51 19139
+ 1 19784
spec 17290 19139 17292
+ 19139 51
+ 1 19787
+ 563 51
+ 5 19789
= 19790 8
= 19210 19547
spec 15 19139 2201
spec 19792 51 19793
refl 19788
law 19795
subst 19791 19787 19784 19794 19796
spec 19383 51 19384
subst 19783 19788 19785 19797 19798
subst 19783 19785 19613 19786 19799
s 19343
= 1 19782
+ 19343 0
s 19803
+ 19347 0
s 19805
= 19806 193
add0 19343
law 19808
refl 19804
law 19810
subst 19807 19803 19343 19809 19811
addS 19343 0
law 19813
subst 19783 19804 19801 19812 19814
refl 19781
law 19816
subst 19802 19781 19801 19815 19817
= 19145 193
= 19144 1
* 456 1
* 2372 5
= 19822 1
+ 55 19139
+ 238 563
= 19825 19547
refl 19824
law 19827
subst 19826 55 1 9975 19828
spec 2375 1 19522
subst 19823 19824 19343 19829 19830
= 19144 64
refl 19775
law 19833
subst 19832 193 456 18411 19834
subst 19820 19821 19343 19831 19835
refl 19776
law 19837
subst 19819 19775 19343 19836 19838
subst 19780 19801 19781 19818 19839
subst 19780 19781 19613 19800 19840
refl 19777
law 19842
subst 19779 19776 19613 19841 19843
* 1 19145
= 19146 19845
s 193
= 12879 1
+ 456 51
+ 2372 51
= 19850 1
+ 51 18392
+ 51 18364
= 19853 456
refl 19852
law 19855
subst 19854 18392 456 18394 19856
spec 7841 51 18388
subst 19851 19852 19612 19857 19858
s 456
= 1 19850
+ 456 0
s 19862
+ 2372 0
s 19864
= 19865 193
add0 456
law 19867
refl 19863
law 19869
subst 19866 19862 456 19868 19870
addS 456 0
law 19872
subst 19851 19863 19860 19871 19873
refl 19849
law 19875
subst 19861 19849 19860 19874 19876
= 12879 193
refl 19847
law 19879
subst 19878 193 456 18411 19880
subst 19848 19860 19849 19877 19881
subst 19848 19849 19612 19859 19882
* 19847 19776
refl 19884
law 19885
subst 19846 19847 19612 19883 19886
subst 19147 19777 19614 19844 19887
subst 19147 19614 19155 19774 19888
subst 19147 19155 19158 19611 19889
subst 19142 193 5 19143 19890
mp 19135 19136 19891
intro 19892
mp 19132 2201 19893
intro 19894
gen 19895
mp 196 19126 19896
intro 19897
dne 19898
intro 19899
gen 19900
mp 571 19124 19901
intro 19902
mp 469 2208 2201
mp 2204 19904 2248
intro 19905
mp 192 3551 19906
intro 19907
gen 19908
mp 562 19903 19909
intro 19910
imp 549 89
all 19912
= 14554 17
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 834 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
* 193 5
spec 539 19924 2201
spec 19923 17 19925
imp 842 89
all 19927
imp 19928 89
spec 19927 1 2201
imp 14561 842
* 604 1
+ 19932 5
= 19933 375
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
imp 12372 19938
imp 19939 89
imp 19940 12381
all 19941
= 542 337
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 263 19947
imp 19948 89
= 337 265
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
imp 263 19954
imp 19955 89
imp 19949 19956
all 19957
all 19958
spec 553 112 2201
spec 19959 17 19960
spec 19942 5 19961
spec 19931 1 19962
mp 549 19963 2201
mp 272 19930 19964
intro 19965
mp 19929 2201 19966
intro 19967
gen 19968
mp 19913 19926 19969
intro 19970
dne 19971
gen 19972
gen 19973
gen 19974
mp 560 19911 19975
intro 19976
mp 548 2201 14700
intro 19978
dne 19979
mp 263 2201 19980
mp 546 2201 2201
intro 19982
intro 19983
mp 548 2201 19984
intro 19985
dne 19986
spec 687 1 2201
= 1 14713
subst 19989 542 127 2201 14721
subst 10845 542 265 14722 19990
mp 266 19988 19991
intro 19992
mp 689 2201 19993
intro 19994
gen 19995
mp 545 19987 19996
intro 19997
dne 19998
mp 269 19981 19999
intro 20000
intro 20001
gen 20002
gen 20003
gen 20004
gen 20005
mp 554 19977 20006
intro 20007
= 528 168
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
imp 526 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 538 20018
all 20019
= 7 168
imp 20021 89
all 20022
imp 20023 89
+ 1403 5
= 20025 0
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 20024 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
ind 538
+ 58 0
= 20037 0
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 460 20042
imp 20043 89
spec 20033 0 2201
mp 460 2201 18333
* 193 0
+ 20047 0
= 20048 0
spec 20039 0 2201
* 6 0
+ 20051 0
= 20052 1
mul0 193
law 20054
add0 20047
law 20056
subst 20053 20047 0 20055 20057
mp 20049 20050 20058
intro 20059
mp 20041 20046 20060
intro 20061
mp 20044 20045 20062
intro 20063
mp 20035 20036 20064
+ 789 5
= 20066 373
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 5416 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
mp 532 2201 2201
intro 20077
intro 20078
mp 534 2201 20079
intro 20080
dne 20081
+ 6956 5
= 20083 335
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 17533 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
= 6 373
imp 20094 89
= 4381 335
imp 20096 89
all 20097
imp 20098 89
+ 789 168
= 20100 373
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
imp 20099 20105
imp 20106 89
spec 20091 6 2201
imp 18363 89
imp 20109 4451
imp 11471 20110
spec 210 6 2201
spec 20111 373 20112
mp 13906 20113 2201
mp 20095 20114 2201
mp 20099 2201 20115
+ 527 6
= 20117 168
spec 20102 1 2201
+ 786 168
= 20120 1
s 528
s 14743
= 20123 193
refl 20122
law 20125
subst 20124 528 17 2201 20126
addS 527 5
law 20128
subst 20121 20122 168 20127 20129
mp 20118 20119 20130
intro 20131
mp 20104 20116 20132
intro 20133
mp 20107 20108 20134
intro 20135
mp 20093 2201 20136
intro 20137
+ 789 0
= 20139 373
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
imp 6818 20144
imp 20145 89
spec 20091 0 2201
spec 460 112 2201
mp 6818 2201 20148
* 373 193
+ 20150 0
= 20151 168
spec 20141 193 2201
+ 15146 0
= 20154 1
+ 527 373
= 14991 1
+ 64 1
+ 64 168
= 20158 20159
= 1 335
= 1 168
refl 6
law 20163
subst 20162 6 373 2201 20164
refl 373
law 20166
subst 20161 373 6 20165 20167
+ 58 6
refl 20169
law 20170
subst 20160 6 373 20168 20171
subst 20157 20117 168 20130 20172
mulS 373 1
law 20174
add0 20150
law 20176
subst 20155 20150 20156 20175 20177
subst 20155 20156 168 20173 20178
mp 20152 20153 20179
intro 20180
mp 20143 20149 20181
intro 20182
mp 20146 20147 20183
intro 20184
mp 20093 2201 20185
intro 20186
mp 20095 20138 20187
intro 20188
dne 20189
mp 20093 2201 20190
intro 20191
gen 20192
mp 531 20082 20193
intro 20194
dne 20195
intro 20196
mp 534 2201 14882
intro 20198
dne 20199
mp 526 20197 20200
mp 20076 2201 20201
intro 20202
gen 20203
mp 537 2201 20204
intro 20205
dne 20206
intro 20207
gen 20208
mp 20020 20065 20209
gen 20210
mp 540 20008 20211
intro 20212
imp 4456 508
imp 469 20214
all 20215
imp 20216 512
imp 20217 89
imp 20218 89
imp 469 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 520 20224
all 20225
imp 3478 508
imp 469 20227
all 20228
imp 20229 200
imp 20230 89
imp 20231 89
imp 469 20232
imp 20233 89
imp 20234 89
all 20235
imp 20236 89
ind 520
= 59 168
imp 20239 89
all 20240
imp 20241 89
imp 3478 20242
imp 469 20243
all 20244
imp 102 89
imp 20245 20246
imp 20247 89
imp 20248 89
imp 460 20249
imp 20250 89
spec 20235 193 2201
= 456 0
imp 20253 89
all 20254
imp 20255 89
spec 181 0 2201
imp 108 469
imp 465 20258
all 20259
spec 125 51 2201
spec 20260 1 20261
spec 20259 0 20262
mp 469 20263 2201
mp 3478 20264 2201
mp 20256 20257 20265
intro 20266
dne 20267
intro 20268
intro 20269
gen 20270
mp 20245 2201 20271
mp 102 20272 14536
intro 20273
mp 20248 20046 20274
intro 20275
mp 20251 20252 20276
intro 20277
mp 20237 20238 20278
= 8 335
imp 20280 89
all 20281
imp 20282 89
imp 20283 508
imp 469 20284
all 20285
imp 853 89
imp 20286 20287
imp 20288 89
imp 20289 89
imp 469 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
* 5 168
= 456 20296
imp 20297 89
all 20298
imp 20299 89
* 17 373
= 59 20301
imp 20302 89
all 20303
imp 20304 89
imp 4456 20305
imp 469 20306
all 20307
= 113 20296
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
imp 20308 20313
imp 20314 89
imp 20315 89
imp 20300 20316
imp 20317 89
spec 20293 19589 2201
= 456 168
imp 20320 89
all 20321
imp 20322 89
spec 476 1 2201
spec 475 6 20324
mp 469 20325 2201
spec 460 5 2201
mp 20323 20326 20327
mp 20300 2201 20328
imp 20162 89
= 70 112
imp 20331 89
all 20332
imp 20333 89
= 70 148
imp 20335 89
all 20336
imp 20337 89
imp 20334 20338
spec 489 1 2201
spec 488 5 20340
spec 20339 168 20341
imp 587 639
imp 469 20343
spec 20344 1 2201
mp 469 20345 2201
spec 491 17 17655
spec 209 168 15234
mp 4456 20348 2201
mp 20330 20349 2201
mp 526 20347 20350
mp 504 20346 20351
mp 508 20342 20352
mp 20305 2201 20353
intro 20354
= 64 20296
spec 20303 5 2201
= 2381 20301
subst 2245 1 168 2201 2247
* 1 373
= 527 20360
spec 66 168 2201
spec 20361 5 20362
subst 20358 168 1 20359 20363
mp 20356 20357 20364
intro 20365
mp 20305 2201 20366
intro 20367
mp 20330 20355 20368
intro 20369
dne 20370
intro 20371
intro 20372
gen 20373
mp 20308 2201 20374
= 8 20296
imp 20376 89
all 20377
imp 20378 89
spec 13696 1 13697
spec 15389 19589 20380
mp 121 20381 2201
spec 499 1 2201
spec 498 6 20383
mp 20323 20384 20327
mp 20379 20382 20385
mp 20312 20375 20386
intro 20387
mp 20315 20329 20388
intro 20389
mp 20318 20319 20390
intro 20391
intro 20392
mp 121 2201 2201
intro 20394
intro 20395
mp 513 2201 20396
intro 20397
dne 20398
mp 121 20393 20399
intro 20400
mp 511 2201 2201
intro 20402
intro 20403
mp 513 2201 20404
intro 20405
dne 20406
mp 511 20401 20407
intro 20408
mp 514 2201 2201
intro 20410
intro 20411
mp 516 2201 20412
intro 20413
dne 20414
mp 514 20409 20415
intro 20416
mp 516 2201 13867
intro 20418
dne 20419
mp 469 20417 20420
intro 20421
mp 517 20422 2201
mp 20295 2201 20423
intro 20424
gen 20425
mp 519 2201 20426
intro 20427
dne 20428
intro 20429
gen 20430
mp 20226 20279 20431
gen 20432
mp 522 20213 20433
intro 20434
+ 15903 1
= 20436 69
imp 20437 89
all 20438
imp 20439 89
= 25 15903
imp 20441 89
all 20442
imp 20443 89
= 113 16674
imp 20445 89
all 20446
imp 20447 89
+ 16674 1
= 20449 5
imp 20450 89
all 20451
imp 20452 89
imp 20453 121
imp 20448 20454
spec 15390 5884 15391
spec 20455 59 20456
= 5 5884
spec 15241 5884 15242
= 1 15903
refl 5884
law 20461
subst 20460 5884 5 15921 20462
mp 20458 20459 20463
mp 20444 20457 20464
= 20449 148
imp 20466 89
all 20467
imp 20468 89
imp 469 20469
imp 5149 20470
= 147 16685
imp 20472 89
all 20473
imp 20474 89
imp 108 20475
imp 5205 20476
all 20477
= 3767 112
imp 20479 89
all 20480
imp 20481 89
+ 5978 1
= 20483 148
imp 20484 89
all 20485
imp 20486 89
imp 108 20487
imp 20482 20488
all 20489
all 20490
spec 157 5 2201
spec 20491 5 20492
spec 20478 51 20493
spec 20471 1 20494
mp 5592 20495 13900
mp 469 20496 2201
mp 20440 20465 20497
intro 20498
gen 20499
gen 20500
mp 500 20435 20501
intro 20502
+ 18366 1
= 20504 18364
imp 20505 89
all 20506
imp 20507 89
= 8270 18
imp 20509 89
all 20510
imp 20511 89
imp 20512 15387
all 20513
spec 166 5 2201
spec 20514 1 20515
spec 164 51 20516
= 169 18364
imp 20518 89
all 20519
imp 20520 89
= 20504 168
imp 20522 89
all 20523
imp 20524 89
+ 16818 1
= 20526 373
imp 20527 89
all 20528
imp 20529 89
= 20526 5
imp 20531 89
all 20532
imp 20533 89
imp 11471 20534
imp 20530 20535
+ 16058 1
= 20537 17
imp 20538 89
all 20539
imp 20540 89
= 20537 5
imp 20542 89
all 20543
imp 20544 89
imp 108 20545
imp 20541 20546
all 20547
spec 125 18364 2201
spec 20548 6 20549
spec 20536 18392 20550
= 18364 6
imp 18368 20534
spec 110 18364 2201
spec 20553 6 20554
subst 20162 6 2372 18381 20164
subst 18368 2372 6 20556 18365
mp 20552 20555 20557
mp 20525 20551 20558
= 7 18364
imp 20560 89
all 20561
imp 20562 89
= 374 168
imp 20564 89
all 20565
imp 20566 89
imp 186 11471
imp 20567 20568
spec 11476 193 11477
spec 20569 18392 20570
mp 173 20571 2201
= 193 18392
imp 18391 186
spec 110 193 2201
spec 20574 18392 20575
subst 18395 18392 456 18394 18409
subst 18391 456 18392 20577 18411
mp 20573 20576 20578
mp 20563 20572 20579
mp 20521 20559 20580
mp 20508 20517 20581
intro 20582
gen 20583
gen 20584
mp 493 20503 20585
intro 20586
= 9277 572
imp 20588 89
all 20589
imp 20590 89
* 112 64
= 20592 69
spec 20589 64 2201
* 127 5973
= 20595 1
* 478 5
* 16685 17
= 20598 2381
refl 20597
law 20600
subst 20599 478 17 2201 20601
= 1 20598
spec 9262 1 9263
spec 16720 5 20604
subst 20603 20597 20592 20605 20601
subst 20596 20597 69 20602 20606
mp 20593 20594 20607
intro 20608
mp 20591 2201 20609
intro 20610
gen 20611
mp 481 2201 20612
intro 20613
dne 20614
intro 20615
gen 20616
gen 20617
gen 20618
mp 490 20587 20619
intro 20620
+ 17929 1
= 20622 69
imp 20623 89
all 20624
imp 20625 89
= 456 17929
imp 20627 89
all 20628
imp 20629 89
= 20622 5
imp 20631 89
all 20632
imp 20633 89
imp 20634 469
imp 20630 20635
spec 20260 17929 20261
spec 20636 59 20637
= 51 17929
= 51 1
imp 20640 469
spec 110 51 2201
spec 20641 17929 20642
= 1 17929
refl 17929
law 20645
subst 20644 17929 51 17944 20646
mp 20639 20643 20647
mp 20630 20638 20648
= 20622 148
imp 20650 89
all 20651
imp 20652 89
imp 469 20653
imp 716 20654
= 15447 16685
imp 20656 89
all 20657
imp 20658 89
imp 108 20659
imp 583 20660
all 20661
spec 15462 5 15463
spec 20662 51 20663
spec 20655 1 20664
mp 465 20665 2201
mp 469 20666 2201
mp 20626 20649 20667
intro 20668
intro 20669
gen 20670
gen 20671
mp 477 20621 20672
intro 20673
imp 97 460
spec 175 0 2201
spec 20675 1 20676
mp 97 20677 3506
gen 20678
mp 461 20674 20679
intro 20680
= 51 245
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
imp 243 20686
imp 20687 89
= 51 265
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
imp 263 20693
imp 20694 89
= 51 284
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
imp 282 20700
imp 20701 89
imp 20695 20702
imp 440 20703
all 20704
all 20705
imp 20688 89
imp 20706 20707
imp 20708 89
imp 20709 89
imp 20688 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
spec 453 51 2201
s 17929
= 237 20717
imp 20718 89
all 20719
imp 20720 89
* 1 20717
+ 20722 51
= 51 20723
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
imp 20721 20728
imp 20729 89
* 168 51
s 20731
= 7 20732
imp 20733 89
all 20734
imp 20735 89
* 1 20732
+ 20737 5
= 51 20738
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
imp 20736 20743
imp 20744 89
* 276 51
s 20746
= 275 20747
imp 20748 89
all 20749
imp 20750 89
* 1 20747
+ 20752 273
= 51 20753
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
imp 20751 20758
imp 20759 89
imp 20745 20760
imp 440 20761
all 20762
all 20763
imp 20730 89
imp 20764 20765
imp 20766 89
imp 20767 89
imp 20730 20768
imp 20769 89
spec 20713 51 2201
+ 236 0
= 20772 20717
spec 20719 0 2201
= 20772 1
= 1 20717
= 20717 1
= 20717 193
refl 20717
law 20779
subst 20778 17929 51 17944 20780
subst 20777 236 2348 2398 20781
subst 20776 20717 2348 20782 20780
+ 2348 0
add0 2348
law 20785
= 20772 18397
refl 20772
law 20788
subst 20787 236 2348 2398 20789
subst 20775 20784 2348 20786 20790
subst 20775 2348 20717 20783 20791
mp 20773 20774 20792
intro 20793
mp 20721 2201 20794
* 0 20717
+ 20796 51
= 51 20797
spec 20725 0 2201
= 1 20797
= 20797 1
+ 0 51
spec 3 51 2201
= 20797 18392
= 20796 1
* 0 2348
spec 49 2348 2201
= 20796 48
refl 20796
law 20809
subst 20808 20717 2348 20782 20810
subst 20805 20806 0 20807 20811
refl 20797
law 20813
subst 20804 20796 0 20812 20814
subst 20801 20802 51 20803 20815
subst 20800 20797 51 20816 20814
mp 20798 20799 20817
intro 20818
mp 20727 20795 20819
intro 20820
mp 20730 2201 20821
mp 20764 2201 13950
mp 20730 20823 20821
intro 20824
mp 20767 20822 20825
intro 20826
mp 20770 20771 20827
intro 20828
mp 20715 20716 20829
intro 20830
mp 455 20681 20831
intro 20832
intro 3320
mp 232 2201 20834
spec 11476 1 11477
spec 17427 5 20836
mp 186 20837 2201
mp 204 20838 2201
mp 5587 13936 20839
intro 20840
dne 20841
intro 20842
mp 430 20835 20843
intro 20844
intro 20845
gen 20846
gen 20847
mp 436 20833 20848
intro 20849
imp 117 89
= 221 220
* 112 193
= 220 20853
imp 20854 4497
imp 1770 20855
= 20853 221
= 112 5
imp 20857 20858
imp 15387 20859
all 20860
spec 226 5 2201
spec 20861 17 20862
spec 20856 1 20863
imp 20287 587
spec 206 17 2201
spec 20865 5 20866
mp 20851 20867 2201
mp 598 20864 20868
* 112 6
= 1 20870
refl 220
law 20872
subst 20871 220 221 2201 20873
mp 20852 20869 20874
subst 5140 5 17 20875 5402
mp 37 2201 20876
intro 20877
= 20853 220
imp 20879 4495
imp 132 20880
* 127 193
= 20882 221
= 127 5
imp 20883 20884
imp 13693 20885
all 20886
spec 226 17 2201
spec 20887 5 20888
spec 20881 1 20889
mp 117 20890 2201
mp 222 20891 2201
mp 37 2201 20892
intro 20893
mp 20851 20878 20894
intro 20895
dne 20896
intro 20897
gen 20898
gen 20899
gen 20900
mp 230 20850 20901
intro 20902
= 19589 0
= 127 128
= 1 5711
refl 5630
law 20907
subst 20906 5630 112 16825 20908
subst 20905 0 1 2248 20909
subst 5965 113 17 2201 20910
intro 20911
= 20158 0
= 9530 0
imp 20914 191
spec 218 64 2201
spec 20915 1 20916
+ 5973 5
= 20918 1
= 1 20296
mulS 1 5
law 20921
refl 19589
law 20923
subst 20920 19589 20158 20922 20924
subst 20919 19589 0 2201 20925
mp 20913 20917 20926
mp 191 20912 20927
intro 20928
+ 20870 19589
+ 20870 0
= 20930 20931
+ 1 20296
= 20933 18397
= 20296 0
imp 20934 20935
+ 1 20301
= 20937 13
= 20301 5
imp 20938 20939
all 20940
spec 46 19589 2201
spec 20941 0 20942
spec 20936 20870 20943
* 127 168
+ 20945 20296
= 20946 1
* 113 6
* 8269 168
= 20949 1
* 17 6
* 112 168
= 20952 1
+ 20945 0
= 1 20954
add0 20870
law 20956
refl 20931
law 20958
subst 20955 20931 20870 20957 20959
= 1 20945
refl 20870
law 20962
subst 20961 20870 20951 2201 20963
subst 20953 20870 20931 20960 20964
* 1 168
= 20949 20966
refl 20948
law 20968
subst 20967 113 17 2201 20969
subst 20950 20951 20931 20965 20970
+ 8764 112
+ 64 20972
+ 1 20973
= 1 20949
* 13703 2372
+ 5 127
* 20977 18348
= 20978 1
+ 1 64
+ 20980 20972
+ 18623 1
+ 5 9530
= 20982 20983
spec 22 64 15850
spec 20984 20972 20985
* 1 2372
* 112 2372
+ 20987 20988
* 5 18348
* 127 18348
+ 20990 20991
= 20992 1
+ 20980 20988
+ 18623 20991
= 20995 20982
= 20991 1
+ 112 8764
spec 16276 8764 16277
+ 16674 148
* 127 51
+ 21001 146
= 21002 1
+ 112 148
+ 127 146
= 21005 128
refl 21004
law 21007
subst 21006 148 8764 17195 21008
= 21002 18933
spec 53 112 2201
refl 21000
law 21012
subst 21010 16674 112 21011 21013
subst 21003 21004 20998 21009 21014
* 127 456
+ 21001 9277
= 21016 21017
spec 18701 51 18702
spec 21018 5 21019
subst 20997 21000 20998 21015 21020
subst 20997 20998 20972 20999 21021
refl 20994
law 21023
subst 20996 20988 20972 21022 21024
+ 1 20991
= 20992 21026
= 20990 1
+ 52 64
+ 5884 5973
+ 1 5973
= 21030 21031
refl 21029
law 21033
subst 21032 52 1 5887 21034
spec 15963 5 15964
subst 21028 21029 20980 21035 21036
refl 20989
law 21038
subst 21027 20987 20980 21037 21039
subst 20993 20994 20981 21025 21040
* 20977 1
+ 59 9277
= 21042 21043
spec 79 112 15974
spec 21044 2372 21045
subst 20979 20989 20981 21041 21046
subst 20979 20981 20974 20986 21047
* 13703 6
* 20977 168
= 21050 21042
refl 21049
law 21052
subst 21051 6 2372 18381 21053
spec 16276 1 16277
subst 20967 113 13703 21055 20969
subst 20950 21049 20976 21054 21056
subst 20950 20976 20974 21048 21057
subst 20975 20948 20974 21058 20969
+ 20972 20980
+ 8810 127
+ 21061 18623
= 21062 1
+ 64 112
+ 1 21064
+ 8764 21065
+ 5973 127
+ 5 21067
+ 8810 21068
= 21069 1
+ 8764 21064
+ 1 21071
+ 8810 21067
+ 5 21073
= 21074 8
+ 8810 9530
+ 5973 17807
= 21076 21077
spec 18825 64 18826
spec 21078 112 21079
refl 21072
law 21081
subst 21075 21071 20973 21080 21082
spec 18825 1 18826
spec 17809 21064 21084
subst 21070 21072 20974 21083 21085
+ 112 20980
+ 8764 21087
+ 127 18623
+ 8810 21089
= 21090 17807
= 21089 1
+ 112 64
+ 1 21093
+ 127 5973
+ 5 21095
= 21096 8
spec 16276 64 16277
refl 21094
law 21099
subst 21097 21093 21064 21098 21100
spec 16297 64 16298
subst 21092 21094 21065 21101 21102
refl 21088
law 21104
subst 21091 21087 21065 21103 21105
+ 21061 1
+ 8810 128
= 21107 21108
+ 8766 5
+ 21110 1
= 21111 18821
all 21112
spec 23 8764 2201
spec 21113 112 21114
spec 21109 20980 21115
subst 21063 21088 21066 21106 21116
subst 21063 21066 20974 21086 21117
+ 20972 19589
+ 21061 20296
= 21120 21107
= 20296 1
= 20296 59
subst 21123 6 2372 18381 20924
subst 21122 20987 20980 21037 21124
refl 21119
law 21126
subst 21121 19589 20980 21125 21127
= 20946 20933
= 20945 1
= 20945 9277
subst 21131 6 2372 18381 20963
subst 21130 20988 20972 21022 21132
refl 20930
law 21134
subst 21129 20870 20972 21133 21135
subst 20947 21119 21060 21128 21136
subst 20947 21060 20974 21118 21137
subst 20947 20974 20948 21059 21138
subst 20947 20948 20931 20971 21139
mp 20932 20944 21140
mp 20904 20929 21141
mp 4495 2201 21142
intro 21143
gen 21144
mp 116 2201 21145
intro 21146
dne 21147
intro 21148
intro 21149
gen 21150
gen 21151
gen 21152
mp 227 20903 21153
intro 21154
+ 5 193
= 21156 0
= 193 0
imp 21157 21158
imp 217 21159
all 21160
= 18397 0
imp 21162 231
ind 217
mp 21163 21164 20834
= 9 0
nz 8
law 21167
s 18
= 21169 1
+ 17 6
= 1 21171
addS 5 1
law 21173
refl 21156
law 21175
subst 21172 21156 9 21174 21176
subst 21170 21156 0 2201 21177
mp 21166 21168 21178
intro 21179
dne 21180
intro 21181
intro 21182
gen 21183
mp 21161 21165 21184
gen 21185
mp 219 21155 21186
intro 21187
spec 12860 1 12861
mp 108 21189 2201
mp 187 21190 2201
mp 186 20837 21191
mp 204 21192 2201
mp 5587 13936 21193
intro 21194
dne 21195
intro 21196
intro 21197
gen 21198
gen 21199
mp 215 21188 21200
intro 21201
spec 1763 1 2201
= 4598 1
= 1 133
refl 135
law 21206
subst 21205 135 17 2201 21207
subst 2491 17 135 21208 2493
= 4598 128
+ 51 13703
+ 112 193
+ 127 6
= 1 21213
= 21213 1
+ 112 456
+ 127 2372
= 21217 1
+ 51 113
+ 51 8269
= 21220 456
refl 21219
law 21222
subst 21221 113 13703 21055 21223
+ 127 456
+ 51 128
= 21225 21226
spec 16288 51 16289
spec 21227 1 21228
subst 21218 21219 21211 21224 21229
= 21213 128
refl 21212
law 21232
subst 21231 193 456 18411 21233
subst 21215 21216 21211 21230 21234
subst 21214 21212 21211 21235 21233
+ 16629 1
+ 16036 5
= 21238 1
+ 16036 1
= 21240 21226
spec 7842 112 7843
spec 21241 1 21242
subst 21239 21219 21211 21224 21243
= 4598 13
refl 374
law 21246
subst 21245 373 16629 16835 21247
subst 21204 21237 21211 21244 21248
subst 21204 21211 21212 21236 21249
subst 21210 193 5 19143 21250
subst 21204 135 17 21209 21251
mp 1728 21203 21252
intro 21253
mp 1765 2201 21254
intro 21255
gen 21256
mp 196 3552 21257
intro 21258
dne 21259
mp 1731 2201 21260
intro 21261
= 112 113
= 1 5630
refl 5622
law 21265
subst 21264 5622 17 18771 21266
subst 21263 0 1 2248 21267
subst 2497 25 5 2201 21268
mp 37 2201 21269
intro 21270
dne 21271
mp 1731 2201 21272
intro 21273
mp 192 21262 21274
intro 21275
dne 21276
mp 1731 2201 21277
intro 21278
gen 21279
mp 107 2201 21280
intro 21281
dne 21282
intro 21283
intro 21284
gen 21285
gen 21286
mp 211 21202 21287
intro 21288
imp 1314 4390
all 21290
imp 206 21291
all 21292
imp 97 89
imp 21294 3478
all 21295
ind 206
mp 97 2201 3506
intro 21298
dne 21299
intro 21300
gen 21301
mp 21296 21297 21302
spec 175 1 2201
spec 174 17 21304
spec 20865 1 2201
= 336 6
imp 21307 89
all 21308
imp 21309 89
imp 853 21310
spec 175 17 2201
spec 21311 1 21312
mp 121 21313 2201
subst 4503 193 5 19143 21314
mp 1731 2201 21315
intro 21316
mp 512 21306 21317
mp 504 21305 21318
subst 20283 193 5 19143 21319
mp 3366 2201 21320
intro 21321
gen 21322
mp 196 3552 21323
intro 21324
dne 21325
mp 4390 2201 21326
intro 21327
spec 97 6 2201
subst 4456 0 1 2248 21329
mp 4390 2201 21330
intro 21331
mp 192 21328 21332
intro 21333
dne 21334
intro 21335
gen 21336
intro 21337
gen 21338
mp 21293 21303 21339
mp 207 21289 21340
intro 21341
imp 21158 89
= 6 193
imp 21344 89
all 21345
imp 21346 89
imp 21343 21347
imp 198 21348
all 21349
imp 231 89
= 0 193
imp 21352 89
all 21353
imp 21354 89
imp 21351 21355
ind 198
mp 231 2201 3320
intro 21358
dne 21359
intro 21360
mp 21356 21357 21361
= 193 193
spec 21345 1 2201
refl 193
law 21365
mp 21363 21364 21366
intro 21367
intro 21368
intro 21369
gen 21370
mp 21350 21362 21371
mp 199 21342 21372
intro 21373
spec 110 1 2201
spec 109 5 21375
subst 5140 5 1 2201 5402
mp 2245 21376 21377
mp 204 20838 21378
mp 5587 13936 21379
intro 21380
intro 21381
gen 21382
gen 21383
mp 190 21374 21384
intro 21385
nz 1
law 21387
= 21156 5620
+ 1 6
= 21390 18397
= 6 0
imp 21391 21392
+ 1 168
= 21394 13
= 168 5
imp 21395 21396
all 21397
spec 46 193 2201
spec 21398 0 21399
spec 21393 5 21400
= 21171 1
= 1 5622
refl 5620
law 21404
subst 21403 5620 5 5879 21405
subst 18347 5 5620 21406 2201
+ 17 2372
= 21408 1
+ 17 456
= 21410 18357
spec 16131 51 16132
spec 21411 1 21412
subst 21409 7840 18344 18355 21413
= 21171 25
subst 21415 193 456 18411 21176
subst 21402 17289 18344 21414 21416
subst 21402 18344 7 18386 21417
subst 21402 7 5620 21407 21418
mp 21389 21401 21419
mp 21158 21388 21420
mp 89 2201 21421
intro 21422
gen 21423
mp 179 2201 21424
intro 21425
dne 21426
intro 21427
gen 21428
mp 182 21386 21429
intro 21430
spec 20565 1 2201
+ 373 5
= 21433 193
= 1 135
refl 25
law 21436
subst 21435 25 5 2201 21437
subst 5140 5 25 21438 5402
= 21433 1
+ 51 42
s 25
s 135
= 1 21443
= 21443 1
+ 42 51
+ 5 112
+ 21447 51
= 21448 1
+ 1 18348
spec 17290 17 17292
+ 1 18366
+ 5 16818
= 21453 8
refl 21452
law 21455
subst 21454 18366 18348 18766 21456
+ 21447 1
= 21458 16129
spec 22 17 15850
spec 21459 51 21460
subst 21449 21452 21450 21457 21461
subst 21449 21450 21441 21451 21462
s 42
= 1 21448
+ 42 0
s 21466
+ 21447 0
s 21468
= 21469 193
add0 42
law 21471
refl 21467
law 21473
subst 21470 21466 42 21472 21474
addS 42 0
law 21476
subst 21449 21467 21464 21475 21477
refl 21446
law 21479
subst 21465 21446 21464 21478 21480
= 21443 193
spec 13704 1 13705
refl 21442
law 21484
subst 21482 25 42 21483 21485
subst 21445 21464 21446 21481 21486
subst 21445 21446 21441 21463 21487
subst 21444 21442 21441 21488 21485
+ 16629 5
= 21490 1
+ 51 135
= 21492 456
refl 18357
law 21494
subst 21493 25 42 21483 21495
= 21237 21219
spec 7842 17 7843
spec 21497 1 21498
subst 21491 18357 21441 21496 21499
= 21433 13
refl 169
law 21502
subst 21501 168 18348 18781 21503
subst 21440 18356 21441 21500 21504
subst 21440 21441 21442 21489 21505
subst 21434 25 5 21439 21506
mp 170 21432 21507
intro 21508
mp 20567 2201 21509
intro 21510
gen 21511
mp 107 2201 21512
intro 21513
dne 21514
intro 21515
gen 21516
gen 21517
mp 176 21431 21518
intro 21519
spec 130 1 2201
+ 113 5
= 21522 18
= 8270 113
= 8269 112
imp 21524 21525
= 13399 8
= 13398 5
imp 21527 21528
all 21529
spec 40 113 2201
spec 21530 17 21531
spec 21526 5 21532
+ 8269 17
= 21534 1
+ 1 21447
+ 133 5
= 1 21537
= 21537 1
+ 17 127
+ 21540 5
= 21541 1
+ 5 13703
spec 32 112 16147
+ 17 8269
= 21545 25
refl 16129
law 21547
subst 21546 113 13703 21055 21548
+ 21540 1
+ 17 128
= 21550 21551
spec 15809 112 15810
spec 21552 1 21553
subst 21542 16129 21543 21549 21554
subst 21542 21543 21536 21544 21555
= 21537 13
spec 16276 5 16277
refl 159
law 21559
subst 21557 135 21447 21558 21560
subst 21539 21458 21536 21556 21561
subst 21538 159 21536 21562 21560
+ 13703 5
+ 20977 17
= 21565 1
+ 1 135
+ 5 133
= 21568 8
refl 21567
law 21570
subst 21569 135 21447 21558 21571
+ 20977 1
= 21573 16296
spec 22 112 15850
spec 21574 5 21575
subst 21566 21567 21536 21572 21576
= 21534 42
refl 21522
law 21579
subst 21578 113 13703 21055 21580
subst 21535 21564 21536 21577 21581
subst 21535 21536 159 21563 21582
subst 21535 159 18 2201 21583
mp 21523 21533 21584
mp 114 21521 21585
intro 21586
mp 132 2201 21587
intro 21588
gen 21589
mp 162 2201 21590
intro 21591
dne 21592
intro 21593
gen 21594
gen 21595
gen 21596
mp 167 21520 21597
intro 21598
+ 9266 1
= 21600 146
imp 21601 89
all 21602
imp 21603 89
+ 9268 1
= 21605 9266
imp 21606 89
all 21607
imp 21608 89
+ 8764 9277
+ 9266 21610
= 21611 146
spec 21607 21610 2201
+ 8810 64
+ 9268 21614
= 21615 6007
= 1 15707
refl 698
law 21618
subst 21617 698 127 2201 21619
subst 2499 127 698 21620 2501
* 15707 5
+ 8810 21622
+ 9268 21623
* 15707 1
= 21624 21625
= 1 8269
refl 113
law 21628
subst 21627 113 17 2201 21629
subst 2491 17 113 21630 2493
= 21624 1
+ 8764 8766
+ 9306 21633
+ 64 21634
* 698 113
* 15707 8269
= 1 21637
= 21637 1
+ 5 234
* 21640 13703
+ 17 375
* 21642 20977
= 21643 1
+ 64 8764
+ 9306 8766
+ 21645 21646
+ 5973 8810
+ 6643 8783
+ 21648 21649
= 21650 1
+ 8764 21646
+ 64 21652
+ 8810 21649
+ 5973 21654
= 21655 9530
+ 8810 15781
+ 6643 17807
= 21657 21658
spec 18825 9306 18826
spec 21659 8766 21660
refl 21653
law 21662
subst 21656 21652 21634 21661 21663
+ 21648 1
= 21665 21077
spec 10438 8764 10439
spec 21666 21646 21667
subst 21651 21653 21635 21664 21668
* 5 13703
* 234 13703
+ 21670 21671
* 17 20977
* 375 20977
+ 21673 21674
= 21675 1
+ 21645 21671
+ 21648 21674
= 21678 21665
= 21674 1
+ 9314 9266
+ 6651 9268
= 21682 1
+ 9306 9266
+ 6643 9268
= 21685 15781
refl 21684
law 21687
subst 21686 9266 8766 9271 21688
+ 1 9268
= 21682 21690
refl 21681
law 21692
subst 21691 9314 9306 9319 21693
subst 21683 21684 21646 21689 21694
* 375 8
+ 6651 5957
= 21696 21697
spec 9394 1 9395
spec 21698 112 21699
subst 21680 21681 21646 21695 21700
refl 21677
law 21702
subst 21679 21671 21646 21701 21703
+ 1 21674
= 21675 21705
= 21673 1
+ 59 8764
+ 69 8810
= 21709 18645
refl 21708
law 21711
subst 21710 59 64 2512 21712
spec 72 112 9959
subst 21707 21708 21645 21713 21714
refl 21672
law 21716
subst 21706 21670 21645 21715 21717
subst 21676 21677 21647 21704 21718
* 21642 1
+ 70 5957
= 21720 21721
spec 9574 234 9575
spec 21722 13703 21723
subst 21644 21672 21647 21719 21724
subst 21644 21647 21635 21669 21725
* 21640 113
* 21642 8269
= 21728 21720
refl 21727
law 21730
subst 21729 113 13703 21055 21731
* 1 8269
= 21637 21733
spec 7943 5 7944
refl 21636
law 21736
subst 21734 698 21640 21735 21737
subst 21639 21727 21641 21732 21738
subst 21639 21641 21635 21726 21739
subst 21638 21636 21635 21740 21737
+ 9306 8764
+ 64 21742
+ 8766 21743
+ 6643 8810
+ 5973 21745
+ 8783 21746
= 21747 1
+ 8766 21742
+ 64 21749
+ 8783 21745
+ 5973 21751
= 21752 9530
= 21751 1
+ 8766 8764
+ 9306 21755
+ 8783 8810
+ 6643 21757
= 21758 15781
+ 8783 1
+ 1 8783
= 21760 21761
spec 15 8766 2201
spec 21762 8764 21763
refl 21756
law 21765
subst 21759 21755 21633 21764 21766
+ 8783 15781
+ 6643 21760
= 21768 21769
+ 8804 8
+ 8804 1
+ 5 21772
= 21771 21773
all 21774
spec 34 8766 2201
spec 21775 9306 21776
spec 21770 8764 21777
subst 21754 21756 21634 21767 21778
refl 21750
law 21780
subst 21753 21749 21634 21779 21781
+ 8783 9530
+ 5973 21760
= 21783 21784
spec 21775 64 21776
spec 21785 21742 21786
subst 21748 21750 21635 21782 21787
* 698 1
+ 8764 21789
+ 8766 21790
+ 8783 21623
= 21792 21760
= 21623 1
+ 64 9306
+ 8764 21795
+ 5973 6643
+ 8810 21797
= 21798 1
+ 8764 9306
+ 64 21800
+ 8810 6643
+ 5973 21802
= 21803 9530
spec 18646 9306 18647
refl 21801
law 21806
subst 21804 21800 21742 21805 21807
spec 21078 9306 21079
subst 21799 21801 21743 21808 21809
= 21623 17807
= 21622 1
* 21640 1
* 21642 5
= 21814 1
+ 59 9314
+ 69 6651
= 21817 1
+ 64 9314
+ 5973 6651
= 21820 9530
refl 21819
law 21822
subst 21821 9314 9306 9319 21823
= 21817 9973
refl 21816
law 21826
subst 21825 59 64 2512 21827
subst 21818 21819 21795 21824 21828
spec 21722 1 21723
subst 21815 21816 21795 21829 21830
= 21622 64
refl 21789
law 21833
subst 21832 698 21640 21735 21834
subst 21812 21813 21795 21831 21835
refl 21790
law 21837
subst 21811 21789 21795 21836 21838
subst 21794 21796 21743 21810 21839
refl 21791
law 21841
subst 21793 21790 21743 21840 21842
+ 1 21623
= 21624 21844
+ 9266 21790
refl 21846
law 21847
subst 21845 9266 8766 9271 21848
subst 21632 21791 21744 21843 21849
subst 21632 21744 21635 21788 21850
subst 21632 21635 21636 21741 21851
subst 21626 113 17 21631 21852
subst 21616 698 127 21621 21853
mp 21612 21613 21854
intro 21855
mp 21609 2201 21856
intro 21857
gen 21858
mp 116 2201 21859
intro 21860
dne 21861
mp 21604 2201 21862
intro 21863
gen 21864
mp 131 2201 21865
intro 21866
dne 21867
intro 21868
intro 21869
gen 21870
gen 21871
gen 21872
gen 21873
mp 158 21599 21874
intro 21875
+ 1033 1
= 21877 133
imp 21878 89
all 21879
imp 21880 89
+ 2624 1
= 21882 1033
imp 21883 89
all 21884
imp 21885 89
+ 1033 8
= 21887 133
spec 21884 8 2201
+ 2624 18
= 21890 13703
+ 15707 1
= 21890 21892
= 21890 1
+ 112 234
+ 5 21895
+ 1 21896
+ 698 113
+ 15707 8269
= 1 21899
= 21899 1
+ 21640 13703
+ 21642 20977
= 21903 1
+ 1 21895
+ 5 21905
spec 32 21895 16147
+ 234 13703
+ 5 21908
+ 375 20977
+ 17 21910
= 21911 25
= 21910 1
+ 1 1033
+ 5 2624
= 21915 8
spec 7943 112 7944
refl 21914
law 21918
subst 21916 1033 21895 21917 21919
+ 375 8
+ 5 1104
= 21921 21922
spec 7805 1 7806
spec 21923 112 21924
subst 21913 21914 21905 21920 21925
refl 21909
law 21927
subst 21912 21908 21905 21926 21928
+ 21642 1
+ 17 1104
= 21930 21931
spec 15809 234 15810
spec 21932 13703 21933
subst 21904 21909 21906 21929 21934
subst 21904 21906 21897 21907 21935
+ 21640 113
+ 21642 8269
= 21938 21930
refl 21937
law 21940
subst 21939 113 13703 21055 21941
+ 1 8269
= 21899 21943
refl 21898
law 21945
subst 21944 698 21640 21735 21946
subst 21901 21937 21902 21942 21947
subst 21901 21902 21897 21936 21948
subst 21900 21898 21897 21949 21946
+ 21895 13
+ 127 375
+ 21952 15859
= 21953 1
+ 1 21640
+ 112 21955
+ 5 21642
+ 127 21957
= 21958 1
+ 112 21640
+ 1 21960
+ 127 21642
+ 5 21962
= 21963 8
+ 127 25
= 21965 21551
spec 16288 5 16289
spec 21966 234 21967
refl 21961
law 21969
subst 21964 21960 21896 21968 21970
spec 16297 21640 16298
subst 21959 21961 21897 21971 21972
+ 234 13
+ 112 21974
+ 375 15859
+ 127 21976
= 21977 128
= 21976 1
+ 1 698
+ 5 15707
= 21981 8
refl 21980
law 21983
subst 21982 698 21640 21735 21984
spec 21923 5 21924
subst 21979 21980 21955 21985 21986
refl 21975
law 21988
subst 21978 21974 21955 21987 21989
+ 21952 1
+ 127 1104
= 21991 21992
+ 698 1
= 21994 16285
all 21995
spec 23 112 2201
spec 21996 234 21997
spec 21993 13 21998
subst 21954 21975 21956 21990 21999
subst 21954 21956 21897 21973 22000
+ 21895 8
+ 21952 18
= 22003 21991
refl 22002
law 22005
subst 22004 8 13 16089 22006
+ 1 18
= 21890 22008
refl 21887
law 22010
subst 22009 1033 21895 21917 22011
subst 21894 22002 21951 22007 22012
subst 21894 21951 21897 22001 22013
subst 21894 21897 21898 21950 22014
subst 21893 113 17 21631 22015
subst 21891 698 127 21621 22016
mp 21888 21889 22017
intro 22018
mp 21886 2201 22019
intro 22020
gen 22021
mp 116 2201 22022
intro 22023
dne 22024
mp 21881 2201 22025
intro 22026
gen 22027
mp 131 2201 22028
intro 22029
dne 22030
intro 22031
intro 22032
gen 22033
gen 22034
gen 22035
gen 22036
mp 145 21876 22037
intro 22038
= 8271 17
spec 20480 8 2201
+ 234 18
= 22042 1
= 22042 13
= 1 13398
subst 22045 8269 112 2201 13527
subst 3904 112 8269 22046 3906
+ 1 20977
+ 13398 5
= 1 22049
= 22049 1
+ 13700 5
= 22052 1
+ 5 10911
spec 32 127 16147
+ 17 698
= 22056 25
spec 10418 1 10419
refl 16296
law 22059
subst 22057 128 10911 22058 22060
+ 13700 1
+ 17 3767
= 22062 22063
spec 15809 127 15810
spec 22064 1 22065
subst 22053 16296 22054 22061 22066
subst 22053 22054 22048 22055 22067
= 22049 13
spec 10418 5 10419
refl 8270
law 22071
subst 22069 8269 20977 22070 22072
subst 22051 21573 22048 22068 22073
subst 22050 8270 22048 22074 22072
+ 127 13
+ 234 15859
= 22077 1
+ 5 13398
= 22079 8
refl 21943
law 22081
subst 22080 8269 20977 22070 22082
all 21923
spec 34 127 2201
spec 22084 1 22085
spec 16287 5 22086
subst 22078 21943 22048 22083 22087
= 22042 3767
refl 8271
law 22090
subst 22089 8 13 16089 22091
subst 22043 22076 22048 22088 22092
subst 22043 22048 8270 22075 22093
subst 22044 8269 112 22047 22094
subst 22043 113 17 21631 22095
mp 22040 22041 22096
intro 22097
mp 20482 2201 22098
intro 22099
gen 22100
mp 116 2201 22101
intro 22102
dne 22103
mp 15387 2201 22104
intro 22105
gen 22106
mp 116 2201 22107
intro 22108
dne 22109
intro 22110
intro 22111
gen 22112
gen 22113
gen 22114
mp 126 22039 22115
intro 22116
= 5620 1
spec 106 0 2201
= 5622 1
subst 22120 5 1 2201 5879
mp 22118 22119 22121
intro 22122
intro 22123
gen 22124
gen 22125
mp 111 22117 22126
intro 22127
= 18392 193
spec 100 51 2201
= 1 6
subst 22131 193 456 18411 21366
subst 18396 456 193 22132 18394
mp 22129 22130 22133
intro 22134
gen 22135
mp 103 22128 22136
intro 22137
spec 95 1 2201
spec 3 1 2201
mp 3 22139 22140
intro 22141
gen 22142
mp 98 22138 22143
intro 22144
= 18397 1
spec 90 0 2201
mp 22146 22147 18401
intro 22148
gen 22149
mp 93 22145 22150
intro 22151
* 69 193
* 17 221
= 22153 22154
imp 84 22155
all 22156
* 5 2508
= 404 22158
ind 84
* 5 0
* 17 0
= 22162 70
= 1 22161
mul0 1
law 22165
refl 2508
law 22167
subst 22164 2508 0 22166 22168
refl 22161
law 22170
subst 22163 0 2508 22169 22171
= 1 22162
mul0 5
law 22174
subst 22173 22161 0 22175 22171
subst 2204 22161 22158 22172 22176
mul0 59
law 22178
subst 2504 0 22158 22177 22179
mp 22159 22160 22180
* 572 6
= 22182 1
+ 82 69
* 572 5
+ 22185 572
= 22186 1
+ 83 69
+ 19066 572
= 22189 1
+ 59 5
* 17 22191
+ 69 17
* 112 22193
= 22194 478
= 1 20951
mulS 5 1
law 22197
refl 221
law 22199
subst 22196 221 22191 22198 22200
refl 22192
law 22202
subst 22195 22191 221 22201 22203
= 1 22194
+ 69 1
* 112 22206
+ 19066 478
= 22207 22208
spec 16688 59 16689
spec 22209 5 22210
subst 22205 22192 22188 22211 22203
subst 22190 22192 22154 22204 22212
= 22186 18153
refl 22184
law 22215
subst 22214 82 83 2201 22216
subst 22187 22188 22154 22213 22217
mulS 69 1
law 22219
subst 22183 22184 22154 22218 22220
intro 22221
gen 22222
mp 22157 22181 22223
gen 22224
gen 22225
mp 87 22152 22226
intro 22227
* 6890 5
= 22229 1
* 1 18
* 5 6890
= 22232 1
+ 2381 64
+ 8764 5973
= 22235 1
+ 70 64
+ 148 5973
+ 148 1
= 22238 22239
spec 66 1 2201
spec 65 5 22241
refl 22237
law 22243
subst 22240 64 59 22242 22244
= 22235 21031
spec 65 17 22241
refl 22234
law 22248
subst 22246 2381 70 22247 22249
subst 22236 22237 77 22245 22250
* 5 113
+ 8764 59
= 22252 22253
spec 73 17 15949
spec 22254 5 22255
subst 22233 22234 77 22251 22256
* 6890 1
* 1 6890
= 22258 22259
spec 66 18 2201
spec 22260 1 22261
subst 22230 22231 77 22257 22262
gen 22263
gen 22264
gen 22265
mp 81 22228 22266
intro 22267
* 17 21156
+ 69 220
= 22269 22270
imp 72 22271
all 22272
* 5 18397
+ 59 22161
= 22274 22275
ind 72
* 17 5620
= 22278 1
= 69 1
+ 59 0
+ 69 0
= 22282 22206
refl 22281
law 22284
subst 22283 0 22161 22176 22285
= 1 22282
add0 59
law 22288
subst 22287 22281 59 22289 22285
subst 22280 22281 22275 22286 22290
= 22278 70
refl 22274
law 22293
subst 22292 18397 1 18401 22294
subst 22279 59 22275 22291 22295
mp 22276 22277 22296
* 112 21171
= 22298 1
* 17 9
* 112 21169
= 22301 1
+ 68 17
* 112 18
+ 22304 112
= 22305 1
+ 71 17
+ 572 148
+ 22308 112
= 22309 1
+ 70 17
+ 69 22311
+ 148 112
+ 572 22313
+ 572 1
= 22314 22315
mulS 17 1
law 22317
subst 20871 220 22311 22318 20873
refl 22312
law 22320
subst 22316 22311 220 22319 22321
+ 22308 1
+ 572 22239
= 22323 22324
+ 10612 5
+ 22326 1
+ 10612 8
= 22327 22328
all 22329
spec 23 69 2201
spec 22330 70 22331
spec 22325 17 22332
subst 22310 22312 22270 22322 22333
= 22305 13703
refl 22303
law 22336
subst 22335 68 71 2201 22337
subst 22306 22307 22270 22334 22338
mulS 17 8
law 22340
subst 22302 22303 22270 22339 22341
= 22298 478
refl 22269
law 22344
subst 22343 21156 9 21174 22345
subst 22299 22300 22270 22342 22346
intro 22347
gen 22348
mp 22273 22297 22349
gen 22350
gen 22351
mp 75 22268 22352
intro 22353
= 221 19924
imp 65 22355
all 22356
= 2508 48
ind 65
= 22161 1
* 0 5
= 1 22361
spec 49 1 2201
refl 48
law 22364
subst 22362 48 0 22363 22365
subst 22360 0 48 22366 22166
mp 22358 22359 22367
= 20951 1
= 22193 1
+ 64 5
= 1 12876
spec 62 1 2201
spec 61 5 22373
refl 19924
law 22375
subst 22372 19924 22371 22374 22376
= 22193 42
refl 22191
law 22379
subst 22378 59 64 2201 22380
subst 22370 22371 19924 22377 22381
subst 22369 22191 19924 22382 22198
intro 22383
gen 22384
mp 22357 22368 22385
gen 22386
mp 67 22354 22387
intro 22388
* 6 193
+ 221 193
= 22390 22391
imp 61 22392
all 22393
+ 2508 0
= 20047 22395
ind 61
= 20051 1
+ 22161 0
= 1 22399
add0 2508
law 22401
refl 22395
law 22403
subst 22400 22395 2508 22402 22404
subst 2204 2508 22395 22405 22169
subst 22398 0 22395 22406 20055
mp 22396 22397 22407
* 168 6
= 22409 1
+ 273 168
= 22411 1
+ 60 6
+ 69 5
+ 22414 168
= 22415 1
+ 60 5
s 22417
+ 22414 17
s 22419
= 22420 1
+ 22191 1
s 22422
+ 22193 5
s 22424
= 22425 1
+ 22191 193
+ 22193 6
= 22428 21390
refl 22427
law 22430
subst 22429 22191 221 22201 22431
= 1 22428
addS 22191 1
law 22434
subst 22433 22427 22423 22435 22431
subst 22426 22427 22391 22432 22436
= 22420 193
+ 22414 1
+ 22206 5
= 22439 22440
+ 668 1
+ 22315 5
= 22442 22443
all 22444
spec 29 59 2201
spec 22445 1 22446
spec 22441 5 22447
refl 22418
law 22449
subst 22438 22417 22422 22448 22450
subst 22421 22423 22391 22437 22451
addS 60 5
law 22453
subst 22416 22418 22391 22452 22454
= 22411 21394
subst 22456 58 60 2201 20171
subst 22412 22413 22391 22455 22457
mulS 6 1
law 22459
subst 22410 20169 22391 22458 22460
intro 22461
gen 22462
mp 22394 22408 22463
gen 22464
mp 63 22389 22465
intro 22466
* 51 193
= 22468 193
imp 56 22469
all 22470
* 51 0
= 22472 0
ind 56
mul0 51
law 22475
mp 22473 22474 22476
* 51 6
= 22478 1
+ 55 51
+ 238 51
= 22481 1
+ 55 0
s 22483
+ 238 0
s 22485
= 22486 1
s 55
= 239 193
refl 22488
law 22490
subst 22489 55 1 2201 22491
= 22486 193
add0 55
law 22494
refl 22484
law 22496
subst 22493 22483 55 22495 22497
subst 22487 22488 193 22492 22498
addS 55 0
law 22500
subst 22482 22484 193 22499 22501
mulS 51 1
law 22503
subst 22479 22480 193 22502 22504
intro 22505
gen 22506
mp 22471 22477 22507
mp 57 22467 22508
intro 22509
= 5884 1
+ 2508 1
+ 22161 5
= 22513 1
= 22513 13
refl 22512
law 22516
subst 22515 2508 0 22166 22517
subst 22514 2 1 22140 22518
mulS 1 0
law 22520
subst 22511 22512 1 22519 22521
gen 22522
mp 54 22510 22523
intro 22524
* 0 193
= 22526 0
imp 49 22527
all 22528
* 0 0
= 22530 0
ind 49
mul0 0
law 22533
mp 22531 22532 22534
* 0 6
= 22536 1
+ 48 0
+ 22361 0
= 22539 1
add0 48
law 22541
subst 22540 48 0 2201 22542
mulS 0 1
law 22544
subst 22537 22538 0 22543 22545
intro 22546
gen 22547
mp 22529 22535 22548
mp 50 22525 22549
intro 22550
= 113 25
imp 22552 4495
= 128 8
imp 22554 20884
all 22555
spec 40 17 2201
spec 22556 5 22557
spec 22553 1 22558
= 135 1
= 21447 1
spec 14 5 18393
subst 22561 13 8 22562 2201
subst 22560 42 8 22563 21483
mp 36 22559 22564
intro 22565
gen 22566
gen 22567
gen 22568
mp 47 22551 22569
intro 22570
+ 17 193
= 22572 21156
imp 22573 37
imp 38 22574
all 22575
= 5620 18397
imp 22577 104
ind 38
subst 22120 18397 1 18401 2201
subst 5250 5620 1 22580 21406
intro 22581
mp 22578 22579 22582
= 21442 9
inj 25 8
law 22585
+ 112 6
= 22587 1
subst 22588 21156 9 21174 2201
= 1 22587
addS 17 1
law 22591
refl 22572
law 22593
subst 22590 22572 21442 22592 22594
subst 21445 22572 9 22589 22595
mp 22584 22586 22596
mp 36 2201 22597
intro 22598
intro 22599
gen 22600
mp 22576 22583 22601
gen 22602
gen 22603
mp 41 22571 22604
intro 22605
+ 112 18
= 22607 1
+ 6890 5
= 22609 1
+ 15859 1
+ 17 112
+ 22612 1
= 22613 16548
spec 15809 17 15810
spec 22614 1 22615
= 22609 13
spec 13704 5 13705
refl 19
law 22619
subst 22617 18 15859 22618 22620
subst 22610 22611 31 22616 22621
= 1 22609
+ 6890 1
= 22624 16547
spec 8273 5 8274
spec 22625 1 22626
subst 22623 19 20 22627 22620
subst 22608 19 31 22622 22628
gen 22629
gen 22630
gen 22631
mp 35 22606 22632
intro 22633
+ 17 13
+ 135 17
= 1 22636
spec 8273 1 8274
spec 15808 5 22638
refl 26
law 22640
subst 22637 26 22635 22639 22641
= 22607 113
refl 20
law 22644
subst 22643 8 13 16089 22645
subst 22608 22635 26 22642 22646
subst 22610 20 26 22647 22627
gen 22648
gen 22649
gen 22650
mp 30 22634 22651
intro 22652
+ 18 193
+ 17 21156
= 22654 22655
imp 21 22656
all 22657
+ 8 0
+ 5 18397
= 22659 22660
ind 21
+ 18 0
= 22663 1
= 18 25
= 1 5620
refl 18397
law 22667
subst 22666 18397 1 18401 22668
subst 22665 1 18397 22669 5426
add0 8
law 22671
subst 22664 8 22660 22670 22672
mp 22661 22662 22673
+ 6890 6
= 22675 1
s 19
s 22609
= 22678 1
s 20
s 22607
= 22681 1
+ 17 9
+ 112 21169
= 22684 113
refl 22683
law 22686
subst 22685 9 21156 21177 22687
= 1 22684
addS 17 8
law 22690
subst 22689 22683 22680 22691 22687
subst 22682 22683 22655 22688 22692
= 22678 193
refl 22677
law 22695
subst 22694 19 20 2201 22696
subst 22679 22680 22655 22693 22697
addS 18 1
law 22699
subst 22676 22677 22655 22698 22700
intro 22701
gen 22702
mp 22658 22674 22703
gen 22704
gen 22705
mp 24 22653 22706
intro 22707
= 21156 18339
imp 14 22709
all 22710
= 18397 2
ind 14
= 1 11904
refl 2
law 22715
subst 22714 2 1 22140 22716
subst 22118 1 2 22717 18401
mp 22712 22713 22718
s 13
= 1 18342
spec 11 1 2201
spec 10 5 22722
subst 22721 18339 22720 22723 18413
= 21169 193
refl 9
law 22726
subst 22725 8 13 2201 22727
subst 21170 22720 18339 22724 22728
subst 21402 9 18339 22729 21174
intro 22730
gen 22731
mp 22711 22719 22732
gen 22733
mp 16 22708 22734
intro 22735
+ 6 193
s 21156
= 22737 22738
imp 10 22739
all 22740
+ 193 0
= 22742 18398
ind 10
+ 6 0
= 22745 1
subst 21344 1 18397 22669 21366
add0 193
law 22748
subst 22746 193 18398 22747 22749
mp 22743 22744 22750
+ 168 6
= 22752 1
s 7
s 18345
= 22755 1
s 9
s 21169
= 22758 193
refl 22757
law 22760
subst 22759 9 21156 21177 22761
= 22755 193
refl 22754
law 22764
subst 22763 7 9 2201 22765
subst 22756 22757 22738 22762 22766
addS 6 1
law 22768
subst 22753 22754 22738 22767 22769
intro 22770
gen 22771
mp 22741 22751 22772
gen 22773
mp 12 22736 22774
intro 22775
+ 0 193
= 22777 193
imp 3 22778
all 22779
+ 0 0
= 22781 0
ind 3
mp 22782 22783 5522
+ 0 6
= 22785 1
s 2
s 11904
= 22788 193
refl 22787
law 22790
subst 22789 2 1 2201 22791
addS 0 1
law 22793
subst 22786 22787 193 22792 22794
intro 22795
gen 22796
mp 22780 22784 22797
mp 4 22776 22798"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = 0))) → False)) :=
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
