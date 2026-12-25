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
+ 1 6
= 229 26
imp 230 9
all 231
imp 232 9
imp 228 233
all 234
all 235"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
* 168 5
s 252
+ 253 1
s 168
* 255 112
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 252
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
imp 251 270
imp 236 271
all 272
all 273
imp 232 89
imp 274 275
imp 276 89
imp 277 89
imp 232 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
+ 51 1
= 287 6
imp 288 89
all 289
imp 290 89
all 291
= 287 17
imp 293 89
all 294
imp 295 89
= 287 5
imp 297 89
all 298
imp 299 89
= 287 69
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
* 112 1
= 309 17
imp 310 89
all 311
imp 312 89
= 309 69
imp 314 89
all 315
imp 316 89
imp 313 317
all 318
all 319
all 320
imp 173 108
all 322
all 323
= 25 69
imp 325 89
all 326
imp 327 89
imp 300 328
all 329
all 330
= 8 112
imp 332 89
all 333
imp 334 89
= 59 17
imp 336 89
all 337
imp 338 89
imp 335 339
imp 300 340
all 341
imp 121 89
imp 342 343
imp 344 89
imp 345 89
imp 300 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
s 112
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 238 1
+ 373 5
= 374 127
imp 375 89
all 376
imp 377 89
imp 378 89
imp 242 379
imp 380 89
imp 381 251
all 382
all 383
all 384
all 385
imp 251 89
all 387
imp 388 89
all 389
all 390
all 391
imp 300 197
all 393
* 5 5
* 5 395
s 396
= 58 397
imp 398 89
all 399
imp 400 89
imp 300 401
all 402
* 112 17
* 404 59
* 148 70
= 405 406
all 407
all 408
all 409
all 410
= 287 127
imp 412 89
all 413
imp 414 89
= 8 127
imp 416 89
all 417
imp 418 89
v n5
= 59 420
imp 421 89
all 422
imp 423 89
imp 419 424
imp 300 425
all 426
= 25 112
imp 428 89
all 429
imp 430 89
= 7 17
imp 432 89
all 433
imp 434 89
* 168 420
s 436
* 437 5
* 354 420
s 439
* 440 1
s 441
= 438 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 435 449
imp 431 450
imp 427 451
imp 415 452
all 453
all 454
all 455
all 456
s 70
* 5 458
+ 459 1
* 17 460
s 461
s 69
* 463 458
= 462 464
all 465
all 466
all 467
= 59 112
imp 469 89
all 470
imp 471 89
imp 204 472
imp 300 473
all 474
= 7 112
imp 476 89
all 477
imp 478 89
* 6 127
s 480
* 481 1
* 354 127
s 483
* 484 17
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 479 490
all 491
imp 492 89
all 493
imp 494 89
imp 475 495
imp 296 496
all 497
all 498
s 359
+ 404 5
* 500 501
+ 17 502
* 1 501
+ 504 17
* 505 354
+ 506 5
= 503 507
all 508
all 509
all 510
all 511
= 169 484
imp 513 89
all 514
imp 515 89
* 1 484
+ 517 17
= 420 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
* 484 1
= 526 5
imp 527 89
all 528
imp 529 89
+ 420 5
= 531 518
imp 532 89
all 533
imp 534 89
imp 535 89
imp 516 536
imp 537 89
imp 530 538
imp 525 539
all 540
all 541
all 542
all 543
all 544
= 287 112
imp 546 89
all 547
imp 548 89
= 59 127
imp 550 89
all 551
imp 552 89
imp 335 553
imp 300 554
all 555
= 5 518
imp 557 89
all 558
imp 559 89
imp 560 89
imp 516 561
imp 562 89
= 169 420
imp 564 89
all 565
imp 566 89
v n6
* 168 568
s 569
= 7 570
imp 571 89
all 572
imp 573 89
v n7
* 1 570
+ 576 5
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
= 112 577
imp 585 89
all 586
imp 587 89
imp 588 89
imp 574 589
imp 590 89
imp 584 591
imp 567 592
all 593
all 594
imp 595 89
imp 563 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 335 601
imp 556 602
imp 549 603
all 604
all 605
all 606
all 607
imp 251 419
all 609
all 610
all 611
all 612
imp 200 435
all 614
all 615
s 127
+ 617 1
s 420
= 618 619
imp 620 89
all 621
imp 622 89
* 617 5
+ 624 112
= 625 420
* 617 1
+ 627 17
= 628 420
imp 629 204
imp 626 630
imp 623 631
all 632
all 633
all 634
all 635
all 636
all 637
= 169 354
imp 639 89
all 640
imp 641 89
+ 359 17
= 643 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 360 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 358 655
imp 656 89
imp 657 104
imp 650 658
all 659
all 660
all 661
all 662
imp 251 381
all 664
all 665
all 666
all 667
= 7 484
imp 669 89
all 670
imp 671 89
+ 517 5
= 420 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 104
imp 525 681
all 682
all 683
all 684
all 685
all 686
= 128 5
imp 688 89
all 689
imp 690 89
* 168 127
s 692
= 7 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 5
= 112 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 584 706
imp 567 707
all 708
all 709
imp 710 89
all 711
imp 712 89
imp 691 713
imp 342 714
imp 300 715
all 716
all 717
all 718
all 719
+ 354 1
s 624
= 721 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 568
imp 736 89
all 737
imp 738 89
* 168 575
s 740
= 7 741
imp 742 89
all 743
imp 744 89
v n8
* 1 741
+ 747 5
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 755 251
imp 739 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
all 770
all 771
* 168 746
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 584
imp 567 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 420 699
imp 797 89
all 798
imp 799 89
imp 800 89
imp 697 801
imp 802 89
imp 803 584
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 739 271
all 814
all 815
imp 735 89
imp 816 817
imp 818 89
imp 819 89
imp 232 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 568
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 271
all 834
all 835
* 617 112
s 837
+ 838 1
s 617
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 232 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
= 721 219
imp 875 89
all 876
imp 877 89
+ 224 112
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 878 884
imp 885 89
imp 886 89
imp 274 887
imp 888 89
imp 889 89
imp 232 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
= 1 51
imp 898 899
all 900
= 721 842
imp 902 89
all 903
imp 904 89
+ 847 112
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 905 911
imp 912 89
imp 913 89
imp 836 914
imp 915 89
imp 916 89
imp 232 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
= 169 575
imp 926 89
all 927
imp 928 89
imp 929 271
all 930
all 931
* 619 5
s 933
= 721 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 112
= 17 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 89
imp 932 948
imp 949 89
imp 950 89
imp 232 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
* 168 1
= 5 960
imp 961 89
imp 959 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 925 967
all 968
all 969
imp 828 300
all 971
all 972
= 618 934
imp 974 89
all 975
imp 976 89
+ 939 127
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 932 986
imp 987 89
imp 988 89
imp 232 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 959 104
imp 997 998
all 999
all 1000
all 1001
s 575
+ 1003 1
= 1004 568
imp 1005 89
all 1006
imp 1007 89
= 127 0
imp 1008 1009
+ 568 1
= 1011 575
imp 1012 89
all 1013
imp 1014 89
+ 779 112
v n10
= 1016 1017
v n15
= 169 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 271
all 1024
all 1025
+ 619 1
v n13
s 1028
* 1029 5
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 420
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1026 1045
imp 1046 89
imp 1047 89
imp 232 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
v n14
= 169 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 271
all 1062
all 1063
v n12
s 1065
* 1066 5
s 1067
= 618 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 127
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
imp 1081 89
imp 1064 1082
imp 1083 89
imp 1084 89
imp 232 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
= 169 746
imp 1094 89
all 1095
imp 1096 89
imp 1097 271
all 1098
all 1099
* 829 5
s 1101
= 721 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 112
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 89
imp 1100 1116
imp 1117 89
imp 1118 89
imp 232 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
* 59 746
= 1128 17
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1132 89
imp 1093 1133
imp 1134 89
imp 1135 89
imp 1056 1136
imp 1137 89
imp 1138 89
imp 1018 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1015 1153
imp 1154 89
imp 1010 1155
imp 1156 89
+ 420 112
= 1158 568
v n11
= 169 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 271
all 1165
all 1166
s 779
* 1168 5
s 1169
= 1027 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 420
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1167 1184
imp 1185 89
imp 1186 89
imp 232 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
= 169 1017
imp 1196 89
all 1197
imp 1198 89
imp 1199 271
all 1200
all 1201
s 746
* 1203 5
s 1204
= 618 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 127
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 89
imp 1202 1219
imp 1220 89
imp 1221 89
imp 232 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
* 59 127
= 1231 17
imp 1127 1232
imp 1230 1233
imp 1195 1234
imp 1159 1235
imp 1157 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
= 721 17
imp 1245 89
all 1246
imp 1247 89
imp 1248 191
imp 1232 89
imp 1127 1250
imp 1251 89
imp 1252 89
imp 1230 1253
imp 1254 89
imp 1255 89
imp 1195 1256
imp 1257 89
imp 1258 89
imp 1159 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 431 1273
imp 1274 89
imp 1249 1275
imp 1276 89
imp 1277 300
imp 431 1278
all 1279
all 1280
all 1281
* 216 17
s 1283
+ 1284 1
= 1285 17
imp 1286 89
all 1287
imp 1288 89
imp 1289 191
= 25 1283
imp 1291 89
all 1292
imp 1293 89
* 216 420
= 1158 1295
* 216 1017
= 169 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 271
all 1302
all 1303
* 216 746
s 1305
* 1306 5
s 1307
= 1027 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 420
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 89
imp 1304 1322
imp 1323 89
imp 1324 89
imp 232 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 1256
imp 1334 89
imp 1335 89
imp 1296 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1294 1350
imp 1351 89
imp 1290 1352
imp 1353 89
* 216 112
= 113 1355
imp 1356 89
all 1357
imp 1358 89
s 1355
+ 1360 1
= 1361 112
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
+ 568 112
* 216 568
= 1367 1368
* 216 1160
= 169 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 271
all 1375
all 1376
* 216 779
s 1378
* 1379 5
s 1380
= 1027 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 420
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
imp 1394 89
imp 1377 1395
imp 1396 89
imp 1397 89
imp 232 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
= 618 1170
imp 1407 89
all 1408
imp 1409 89
+ 1175 127
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 1418 89
imp 1167 1419
imp 1420 89
imp 1421 89
imp 232 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 1253
imp 1431 89
imp 1432 89
imp 1406 1433
imp 1434 89
imp 1435 89
imp 1369 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1359 1450
imp 1451 89
imp 1366 1452
imp 1453 89
imp 1454 300
imp 1359 1455
* 216 127
= 25 1457
imp 1458 89
all 1459
imp 1460 89
s 1457
+ 1462 1
= 1463 17
imp 1464 89
all 1465
imp 1466 89
imp 1467 191
* 216 575
= 1158 1469
* 216 1065
= 169 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 271
all 1476
all 1477
s 1297
* 1479 5
s 1480
= 1027 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 420
= 17 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1494 89
imp 1478 1495
imp 1496 89
imp 1497 89
imp 232 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 1256
imp 1507 89
imp 1508 89
imp 1470 1509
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
imp 1461 1523
imp 1524 89
imp 1468 1525
imp 1526 89
imp 1527 300
imp 1461 1528
all 1529
* 216 5
hyp
spec 1281 1531 1532
spec 1530 5 1533
spec 1456 1 1534
+ 5 5
= 1536 1531
spec 1292 5 1532
= 1 1283
= 1283 1
+ 51 51
* 1541 5
* 1541 17
= 1543 1
+ 218 218
* 51 17
+ 1546 1546
= 1547 1
+ 5 218
+ 17 1546
= 1550 25
spec 56 5 1532
refl 1549
law 1553
subst 1551 218 5 1552 1554
+ 1 1546
= 1547 1556
refl 1545
law 1558
subst 1557 218 5 1552 1559
subst 1548 1549 1536 1555 1560
* 1541 1
+ 55 55
= 1562 1563
+ 51 5
* 1565 1
+ 55 59
= 1566 1567
all 1568
spec 80 51 1532
spec 1569 51 1570
spec 1564 5 1571
subst 1544 1545 1536 1561 1572
* 1 17
= 1283 1574
= 1 1541
= 1541 1
+ 51 0
s 1578
= 1579 193
add0 51
law 1581
refl 1579
law 1583
subst 1580 1578 51 1582 1584
addS 51 0
law 1586
subst 1577 1579 216 1585 1587
refl 1541
law 1589
subst 1576 1541 216 1588 1590
refl 1531
law 1592
subst 1575 216 1541 1591 1593
subst 1540 1542 1536 1573 1594
subst 1539 1531 1536 1595 1593
mp 1537 1538 1596
intro 1597
mp 1294 1535 1598
mp 1354 1599 1532
intro 1600
gen 1601
gen 1602
intro 1603
= 169 779
imp 1605 89
all 1606
imp 1607 89
imp 1608 271
all 1609
all 1610
* 1003 5
s 1612
= 721 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 112
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1611 1627
imp 1628 89
imp 1629 89
imp 232 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
spec 873 112 1532
imp 1127 89
all 1642
spec 873 17 1532
= 287 420
imp 1645 89
all 1646
imp 1647 89
= 0 127
imp 1649 89
= 2 420
imp 1651 89
all 1652
imp 1653 89
= 0 1
imp 1655 89
imp 1656 300
imp 97 1657
spec 210 0 1532
spec 1658 127 1659
spec 97 127 1532
mp 1654 1660 1661
= 17 0
= 0 17
imp 300 1656
spec 189 0 1532
spec 1665 17 1666
= 169 1065
imp 1668 89
all 1669
imp 1670 89
imp 1671 271
all 1672
all 1673
s 1017
* 1675 5
s 1676
= 721 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 112
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
imp 1674 1691
imp 1692 89
imp 1693 89
imp 232 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 300
spec 972 568 1532
spec 1703 17 1704
mp 1195 1705 1532
mp 549 1667 1706
= 1 112
refl 17
law 1709
subst 1708 17 0 1532 1710
mp 1664 1707 1711
intro 1712
= 112 1
= 82 0
= 1 420
refl 127
law 1717
subst 1716 127 0 1532 1718
* 69 0
= 1720 1
* 64 0
mul0 64
law 1723
* 1 0
= 1720 1725
= 70 1574
spec 66 5 1532
spec 1727 1 1728
* 59 0
refl 1730
law 1731
subst 1726 59 64 1729 1732
subst 1721 1722 0 1724 1733
subst 1715 0 127 1719 1734
* 69 420
= 1 1736
+ 1203 1
= 1738 575
imp 1739 89
all 1740
imp 1741 89
= 420 0
imp 1742 1743
+ 575 1
= 1745 746
imp 1746 89
all 1747
imp 1748 89
+ 1017 112
= 1750 1160
v n16
= 169 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 271
all 1757
all 1758
s 1057
* 1760 5
s 1761
= 1027 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 420
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 232 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
= 618 1031
imp 1788 89
all 1789
imp 1790 89
+ 1036 127
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1026 1800
imp 1801 89
imp 1802 89
imp 232 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
* 59 779
= 1812 17
imp 1813 89
imp 1127 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 89
imp 1787 1820
imp 1821 89
imp 1822 89
imp 1751 1823
imp 1824 89
imp 1825 89
all 1826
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
imp 1749 1837
imp 1838 89
imp 1744 1839
imp 1840 89
+ 568 127
= 1842 575
+ 829 1
= 1844 1677
imp 1845 89
all 1846
imp 1847 89
+ 1682 568
= 17 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 1856 89
imp 1674 1857
imp 1858 89
imp 1859 89
imp 232 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
* 70 420
= 1869 112
imp 1638 1870
imp 1195 1871
imp 1868 1872
imp 1843 1873
imp 1841 1874
+ 1168 1
= 1876 746
imp 1877 89
all 1878
imp 1879 89
= 568 0
imp 1880 1881
+ 746 1
= 1883 779
imp 1884 89
all 1885
imp 1886 89
+ 1160 112
= 1888 1065
v n17
= 169 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 271
all 1895
all 1896
s 1019
* 1898 5
s 1899
= 1027 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 420
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1897 1914
imp 1915 89
imp 1916 89
imp 232 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
= 618 1762
imp 1926 89
all 1927
imp 1928 89
+ 1767 127
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1937 89
imp 1759 1938
imp 1939 89
imp 1940 89
imp 232 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
* 59 1017
= 1950 17
imp 1951 89
imp 1127 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1956 89
imp 1957 89
imp 1925 1958
imp 1959 89
imp 1960 89
imp 1889 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1887 1975
imp 1976 89
imp 1882 1977
imp 1978 89
+ 575 420
= 1980 746
= 169 1028
imp 1982 89
all 1983
imp 1984 89
imp 1985 271
all 1986
all 1987
s 1160
* 1989 5
s 1990
= 1004 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 575
= 17 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 2004 89
imp 1988 2005
imp 2006 89
imp 2007 89
imp 232 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
= 618 1677
imp 2017 89
all 2018
imp 2019 89
+ 1682 127
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 2028 89
imp 1674 2029
imp 2030 89
imp 2031 89
imp 232 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
= 721 1205
imp 2041 89
all 2042
imp 2043 89
+ 1210 112
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 1202 2053
imp 2054 89
imp 2055 89
imp 232 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
* 59 568
= 2065 127
imp 2064 2066
imp 2040 2067
imp 2016 2068
imp 1981 2069
imp 1979 2070
all 2071
+ 1675 1
= 2073 779
imp 2074 89
all 2075
imp 2076 89
= 575 0
imp 2077 2078
+ 779 1
= 2080 1017
imp 2081 89
all 2082
imp 2083 89
+ 1065 112
= 2085 1028
v n18
= 169 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 271
all 2092
all 2093
s 1752
* 2095 5
s 2096
= 1027 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 420
= 17 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
imp 2110 89
imp 2094 2111
imp 2112 89
imp 2113 89
imp 232 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 618 1900
imp 2123 89
all 2124
imp 2125 89
+ 1905 127
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2134 89
imp 1897 2135
imp 2136 89
imp 2137 89
imp 232 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
* 59 1160
= 2147 17
imp 2148 89
imp 1127 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 2122 2155
imp 2156 89
imp 2157 89
imp 2086 2158
imp 2159 89
imp 2160 89
all 2161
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
imp 2084 2172
imp 2173 89
imp 2079 2174
imp 2175 89
+ 746 568
= 2177 779
= 1027 1068
imp 2179 89
all 2180
imp 2181 89
+ 1073 420
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2182 2188
imp 2189 89
imp 2190 89
imp 1064 2191
imp 2192 89
imp 2193 89
imp 232 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 618 1991
imp 2203 89
all 2204
imp 2205 89
+ 1996 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1988 2215
imp 2216 89
imp 2217 89
imp 232 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
= 721 1170
imp 2227 89
all 2228
imp 2229 89
+ 1175 112
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2238 89
imp 1167 2239
imp 2240 89
imp 2241 89
imp 232 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
* 59 575
= 2251 17
imp 2250 2252
imp 2226 2253
imp 2202 2254
imp 2178 2255
imp 2176 2256
all 2257
all 2258
+ 1989 1
= 2260 1017
imp 2261 89
all 2262
imp 2263 89
= 746 0
imp 2264 2265
+ 1017 1
= 2267 1160
imp 2268 89
all 2269
imp 2270 89
+ 1028 112
= 2272 1057
v n19
= 169 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 271
all 2279
all 2280
s 1890
* 2282 5
s 2283
= 1027 2284
imp 2285 89
all 2286
imp 2287 89
* 1 2284
+ 2289 420
= 17 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
imp 2297 89
imp 2281 2298
imp 2299 89
imp 2300 89
imp 232 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 618 2097
imp 2310 89
all 2311
imp 2312 89
+ 2102 127
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2321 89
imp 2094 2322
imp 2323 89
imp 2324 89
imp 232 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
* 59 1065
= 2334 17
imp 2335 89
imp 1127 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 89
imp 2309 2342
imp 2343 89
imp 2344 89
imp 2273 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2271 2359
imp 2360 89
imp 2266 2361
imp 2362 89
imp 1127 1129
imp 1093 2364
imp 1056 2365
imp 1018 2366
imp 2363 2367
all 2368
all 2369
all 2370
+ 1066 1
= 2372 1160
imp 2373 89
all 2374
imp 2375 89
imp 2376 1009
+ 1160 1
= 2378 1065
imp 2379 89
all 2380
imp 2381 89
+ 1057 112
= 2383 1019
v n20
= 169 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 271
all 2390
all 2391
s 2087
* 2393 5
s 2394
= 1027 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 420
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 89
imp 2392 2409
imp 2410 89
imp 2411 89
imp 232 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
= 618 2284
imp 2421 89
all 2422
imp 2423 89
+ 2289 127
= 17 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2424 2430
imp 2431 89
imp 2432 89
imp 2281 2433
imp 2434 89
imp 2435 89
imp 232 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 1133
imp 2445 89
imp 2446 89
imp 2420 2447
imp 2448 89
imp 2449 89
imp 2384 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2382 2464
imp 2465 89
imp 2377 2466
imp 2467 89
imp 1811 1233
imp 1787 2469
imp 1751 2470
imp 2468 2471
all 2472
all 2473
all 2474
all 2475
+ 1029 1
= 2477 568
imp 2478 89
all 2479
imp 2480 89
imp 2481 1009
= 1011 1028
imp 2483 89
all 2484
imp 2485 89
= 1016 1752
v n21
= 169 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 271
all 2493
all 2494
s 2274
* 2496 5
s 2497
= 1027 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 420
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
imp 2511 89
imp 2495 2512
imp 2513 89
imp 2514 89
imp 232 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 1136
imp 2524 89
imp 2525 89
imp 2487 2526
imp 2527 89
imp 2528 89
all 2529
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
imp 2486 2540
imp 2541 89
imp 2482 2542
imp 2543 89
= 1158 1065
imp 1925 1234
imp 2545 2546
imp 2544 2547
all 2548
all 2549
all 2550
all 2551
all 2552
spec 1243 568 1532
spec 2553 420 2554
spec 2476 127 2555
spec 2371 112 2556
spec 2259 17 2557
spec 2072 5 2558
spec 1875 1 2559
mp 1157 2560 1532
mp 1159 2561 1532
mp 1195 2562 1532
mp 1230 2563 1532
mp 1127 2564 1532
refl 1231
law 2566
subst 1737 1231 17 2565 2567
subst 1714 1231 0 1735 2568
mp 1663 1713 2569
intro 2570
refl 0
law 2572
subst 191 0 127 1532 2573
mp 1009 2571 2574
intro 2575
mp 1650 1662 2576
mp 1648 1532 2577
intro 2578
gen 2579
mp 1643 1644 2580
intro 2581
dne 2582
mp 415 1532 2583
intro 2584
gen 2585
mp 1640 1641 2586
intro 2587
dne 2588
mp 549 1532 2589
intro 2590
gen 2591
mp 1640 1641 2592
intro 2593
dne 2594
mp 296 1532 2595
intro 2596
gen 2597
mp 430 1532 2598
intro 2599
dne 2600
intro 2601
intro 2602
gen 2603
gen 2604
gen 2605
mp 1282 1604 2606
intro 2607
mp 1154 1532 1532
intro 2609
intro 2610
mp 1156 1532 2611
intro 2612
dne 2613
spec 1013 112 1532
mp 1159 2615 1532
intro 2616
mp 1015 2614 2617
= 1736 112
* 404 568
= 2620 127
* 127 112
* 2622 575
= 2623 420
* 420 127
* 2625 746
= 2626 568
* 568 420
* 2628 779
= 2629 1
= 1 575
= 1876 1031
imp 2632 89
all 2633
imp 2634 89
+ 1036 779
= 17 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2635 2641
imp 2642 89
imp 2643 89
imp 1026 2644
imp 2645 89
imp 2646 89
imp 232 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
= 2073 1762
imp 2656 89
all 2657
imp 2658 89
+ 1767 1017
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2659 2665
imp 2666 89
imp 2667 89
imp 1759 2668
imp 2669 89
imp 2670 89
imp 232 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
= 721 1762
imp 2680 89
all 2681
imp 2682 89
+ 1767 112
= 17 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 2691 89
imp 1759 2692
imp 2693 89
imp 2694 89
imp 232 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
= 575 1
imp 2703 2704
imp 2679 2705
= 721 1900
imp 2707 89
all 2708
imp 2709 89
+ 1905 112
= 17 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
imp 2718 89
imp 1897 2719
imp 2720 89
imp 2721 89
imp 232 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 104
imp 2146 2731
all 2732
spec 1001 1017 1532
spec 2733 568 2734
spec 2706 17 2735
mp 2655 2736 1532
mp 1056 2737 1532
refl 568
law 2739
subst 2631 568 17 2738 2740
* 1 420
* 2742 779
= 2743 112
= 1 568
= 1738 1068
imp 2746 89
all 2747
imp 2748 89
+ 1073 746
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
imp 1064 2758
imp 2759 89
imp 2760 89
imp 232 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
= 721 1031
imp 2770 89
all 2771
imp 2772 89
+ 1036 112
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2781 89
imp 1026 2782
imp 2783 89
imp 2784 89
imp 232 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
= 568 1
imp 2793 2794
imp 2655 2795
imp 2703 104
imp 1949 2797
all 2798
spec 1001 779 1532
spec 2799 420 2800
spec 2796 5 2801
mp 2769 2802 1532
mp 1093 2803 1532
refl 420
law 2805
subst 2745 420 5 2804 2806
* 70 779
= 2808 112
= 1004 1677
imp 2810 89
all 2811
imp 2812 89
+ 1682 575
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
imp 2821 89
imp 1674 2822
imp 2823 89
imp 2824 89
imp 232 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
= 1738 1991
imp 2834 89
all 2835
imp 2836 89
+ 1996 746
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 89
imp 1988 2846
imp 2847 89
imp 2848 89
imp 232 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
= 721 1991
imp 2858 89
all 2859
imp 2860 89
+ 1996 112
= 17 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
imp 2869 89
imp 1988 2870
imp 2871 89
imp 2872 89
imp 232 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
= 420 1
imp 2881 2882
imp 2857 2883
= 721 1068
imp 2885 89
all 2886
imp 2887 89
+ 1073 112
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 2896 89
imp 1064 2897
imp 2898 89
imp 2899 89
imp 232 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 104
imp 1093 2909
all 2910
spec 1001 575 1532
spec 2911 127 2912
spec 2884 1 2913
mp 2833 2914 1532
imp 567 271
all 2916
all 2917
* 354 5
s 2919
= 618 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 127
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
imp 2933 89
imp 2918 2934
imp 2935 89
imp 2936 89
imp 232 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
+ 779 575
= 1016 2946
+ 1 127
+ 1 746
= 2948 2949
= 127 746
imp 2950 2951
+ 1 420
= 2953 13
= 420 5
imp 2954 2955
all 2956
spec 46 112 1532
spec 2957 575 2958
spec 2952 779 2959
+ 1017 127
= 2961 1
+ 1017 746
= 1 2963
refl 2946
law 2965
subst 2964 2946 1017 1532 2966
subst 2962 1017 2946 2967 1532
mp 2947 2960 2968
subst 2945 112 575 2969 1532
mp 1702 2915 2970
subst 1716 127 1 2971 1718
subst 2809 1 127 2972 1532
subst 2744 5 420 2807 2973
subst 2630 17 568 2741 2974
intro 2975
mp 1129 1532 1532
intro 2977
intro 2978
mp 1131 1532 2979
intro 2980
dne 2981
mp 1129 2976 2982
intro 2983
mp 1127 1532 1532
intro 2985
intro 2986
mp 1131 1532 2987
intro 2988
dne 2989
mp 1127 2984 2990
intro 2991
mp 1132 1532 1532
intro 2993
intro 2994
mp 1134 1532 2995
intro 2996
dne 2997
mp 1132 2992 2998
intro 2999
mp 1093 1532 1532
intro 3001
intro 3002
mp 1134 1532 3003
intro 3004
dne 3005
mp 1093 3000 3006
intro 3007
mp 1135 1532 1532
intro 3009
intro 3010
mp 1137 1532 3011
intro 3012
dne 3013
mp 1135 3008 3014
intro 3015
mp 1056 1532 1532
intro 3017
intro 3018
mp 1137 1532 3019
intro 3020
dne 3021
mp 1056 3016 3022
intro 3023
mp 1138 1532 1532
intro 3025
intro 3026
mp 1140 1532 3027
intro 3028
dne 3029
mp 1138 3024 3030
intro 3031
mp 1018 1532 1532
intro 3033
intro 3034
mp 1140 1532 3035
intro 3036
dne 3037
mp 1018 3032 3038
intro 3039
mp 1141 3040 1532
mp 2627 1532 3041
intro 3042
gen 3043
mp 1143 1532 3044
intro 3045
dne 3046
mp 2624 1532 3047
intro 3048
gen 3049
mp 1146 1532 3050
intro 3051
dne 3052
mp 2621 1532 3053
intro 3054
gen 3055
mp 1149 1532 3056
intro 3057
dne 3058
mp 2619 1532 3059
intro 3060
gen 3061
mp 1152 2618 3062
intro 3063
dne 3064
intro 3065
intro 3066
intro 3067
intro 3068
intro 3069
gen 3070
gen 3071
gen 3072
gen 3073
gen 3074
gen 3075
gen 3076
mp 1244 2608 3077
intro 3078
= 169 1003
imp 3080 89
all 3081
imp 3082 89
imp 3083 271
all 3084
all 3085
s 619
* 3087 5
s 3088
= 618 3089
imp 3090 89
all 3091
imp 3092 89
* 1 3089
+ 3094 127
= 17 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3093 3100
imp 3101 89
imp 3102 89
imp 3086 3103
imp 3104 89
imp 3105 89
imp 232 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
= 721 3089
imp 3115 89
all 3116
imp 3117 89
+ 3094 112
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 3126 89
imp 3086 3127
imp 3128 89
imp 3129 89
imp 232 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 104
imp 3114 3139
all 3140
all 3141
imp 1001 3142
all 3143
= 618 219
imp 3145 89
all 3146
imp 3147 89
+ 224 127
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
imp 3156 89
imp 274 3157
imp 3158 89
imp 3159 89
imp 232 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 898 104
imp 3168 3169
all 3170
all 3171
ind 1001
= 17 1
= 1 5
spec 900 1 1532
mp 898 3176 1532
refl 1
law 3178
subst 3175 1 51 3177 3179
spec 900 5 1532
mp 3168 3181 1532
subst 3174 51 1 3180 3182
intro 3183
intro 3184
gen 3185
gen 3186
mp 3172 3173 3187
= 17 359
imp 3189 89
imp 1127 3190
imp 3191 89
imp 3192 89
all 3193
= 169 1203
imp 3195 89
all 3196
imp 3197 89
imp 3198 271
all 3199
all 3200
s 829
* 3202 5
s 3203
= 721 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 112
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
imp 3217 89
imp 3201 3218
imp 3219 89
imp 3220 89
imp 232 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
= 5 627
imp 3230 89
imp 1638 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3229 3236
spec 969 17 1532
spec 3237 5 3238
mp 3114 3239 1532
= 17 627
imp 3241 89
imp 1638 3242
imp 3243 89
imp 3244 89
all 3245
= 618 3204
imp 3247 89
all 3248
imp 3249 89
+ 3209 127
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
imp 3258 89
imp 3201 3259
imp 3260 89
imp 3261 89
imp 232 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
= 169 1168
imp 3271 89
all 3272
imp 3273 89
imp 3274 271
all 3275
all 3276
s 1003
* 3278 5
s 3279
= 721 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 112
= 17 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 89
imp 3277 3294
imp 3295 89
imp 3296 89
imp 232 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
* 619 1
= 5 3306
imp 3307 89
imp 2064 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3305 3313
spec 969 112 1532
spec 3314 5 3315
mp 3270 3316 1532
= 112 17
= 127 1
* 619 17
= 3320 1
mp 3241 1532 1532
intro 3322
intro 3323
mp 3243 1532 3324
intro 3325
dne 3326
subst 1708 17 627 3327 1710
= 3320 3306
= 618 1613
imp 3330 89
all 3331
imp 3332 89
+ 1618 127
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
imp 3341 89
imp 1611 3342
imp 3343 89
imp 3344 89
imp 232 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
= 1027 1205
imp 3354 89
all 3355
imp 3356 89
+ 1210 420
= 17 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3357 3363
imp 3364 89
imp 3365 89
imp 1202 3366
imp 3367 89
imp 3368 89
imp 232 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 2064 3174
imp 3377 3378
imp 2250 104
imp 1430 3380
all 3381
spec 3382 5 1532
spec 3379 1 3383
= 112 624
imp 3385 89
imp 3353 3386
mp 3353 1532 1532
intro 3388
intro 3389
mp 3387 1532 3390
intro 3391
dne 3392
mp 3353 3384 3393
mp 1638 1532 1532
intro 3395
intro 3396
mp 3243 1532 3397
intro 3398
dne 3399
mp 1638 3394 3400
refl 624
law 3402
subst 3329 5 1 3401 3403
subst 3321 627 17 3328 3404
mp 3385 1532 1532
intro 3406
intro 3407
mp 3387 1532 3408
intro 3409
dne 3410
subst 3319 624 17 3405 3411
mp 3318 1532 3412
intro 3413
gen 3414
mp 3246 3317 3415
intro 3416
dne 3417
mp 37 1532 3418
intro 3419
gen 3420
mp 3194 3240 3421
intro 3422
dne 3423
intro 3424
intro 3425
gen 3426
gen 3427
intro 3428
gen 3429
mp 3144 3188 3430
mp 1002 3079 3431
intro 3432
imp 925 300
all 3434
imp 972 3435
all 3436
imp 898 300
all 3438
ind 972
spec 291 0 1532
subst 300 51 1 3180 3441
intro 3442
gen 3443
mp 3439 3440 3444
= 5 359
imp 3446 89
imp 1127 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3138 3452
spec 969 5 1532
spec 3453 1 3454
mp 925 3455 1532
= 1 17
refl 5
law 3458
subst 3457 5 960 1532 3459
= 287 354
imp 3461 89
all 3462
imp 3463 89
= 287 617
imp 3465 89
all 3466
imp 3467 89
= 287 624
imp 3469 89
all 3470
imp 3471 89
imp 300 3472
imp 3468 3473
spec 307 168 1532
spec 3474 1 3475
spec 291 17 1532
mp 3464 3476 3477
imp 1127 300
spec 3479 1 1532
mp 959 3480 1532
mp 300 3478 3481
subst 300 960 5 3460 3482
intro 3483
mp 961 1532 1532
intro 3485
intro 3486
mp 963 1532 3487
intro 3488
dne 3489
mp 961 3484 3490
intro 3491
mp 959 1532 1532
intro 3493
intro 3494
mp 963 1532 3495
intro 3496
dne 3497
mp 959 3492 3498
intro 3499
mp 964 3500 1532
mp 296 1532 3501
intro 3502
gen 3503
mp 966 3456 3504
intro 3505
dne 3506
intro 3507
gen 3508
intro 3509
gen 3510
mp 3437 3445 3511
mp 973 3433 3512
intro 3513
imp 3194 89
= 112 627
imp 3516 89
imp 1638 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
s 3320
= 7 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 5
= 112 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
imp 3536 89
all 3537
= 420 244
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 242 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
all 3548
spec 391 5 1532
spec 3549 1 3550
spec 389 112 3551
= 127 3306
imp 3553 89
imp 2064 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
spec 3557 1 1532
= 127 225
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 223 3565
imp 3566 89
= 568 244
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 242 3572
imp 3573 89
= 568 263
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 261 3579
imp 3580 89
imp 3574 3581
imp 1097 3582
all 3583
all 3584
= 169 1102
imp 3586 89
all 3587
imp 3588 89
+ 1107 17
= 127 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 3585 3598
imp 3599 89
imp 3600 89
imp 3567 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
spec 1636 17 1532
s 1546
= 217 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 51
= 112 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
* 255 127
s 3622
= 254 3623
imp 3624 89
all 3625
imp 3626 89
* 1 3623
+ 3628 252
= 420 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3627 3634
imp 3635 89
imp 803 3636
imp 929 3637
all 3638
all 3639
imp 3640 3537
imp 3641 89
imp 3642 89
imp 3621 3643
imp 3644 89
spec 3604 5 1532
mp 3621 1532 1532
= 721 1203
imp 3648 89
all 3649
imp 3650 89
= 7 440
imp 3652 89
all 3653
imp 3654 89
* 1 440
+ 3656 5
= 568 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
+ 2920 1
s 354
* 3666 420
s 3667
= 3665 3668
imp 3669 89
all 3670
imp 3671 89
* 1 3668
+ 3673 2919
= 568 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3672 3679
imp 3680 89
imp 3664 3681
imp 3651 3682
* 255 568
s 3684
= 254 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 252
= 575 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 584 3698
imp 3274 3699
all 3700
spec 3701 5 1532
spec 3683 1 3702
= 1745 1003
imp 3704 89
all 3705
imp 3706 89
= 721 746
imp 3708 89
all 3709
imp 3710 89
= 1883 5
imp 3712 89
all 3713
imp 3714 89
= 721 5
imp 3716 89
all 3717
imp 3718 89
imp 3715 3719
imp 3711 3720
= 618 17
imp 3722 89
all 3723
imp 3724 89
= 618 5
imp 3726 89
all 3727
imp 3728 89
imp 108 3729
imp 3725 3730
all 3731
spec 125 6 1532
spec 3732 568 3733
spec 3721 829 3734
mp 929 3735 1532
spec 102 568 1532
mp 3707 3736 3737
mp 3083 3703 3738
mp 803 3739 1532
intro 3740
intro 3741
gen 3742
gen 3743
mp 3640 1532 3744
mp 3536 3745 1532
intro 3746
mp 3642 3647 3747
intro 3748
mp 3645 3646 3749
intro 3750
mp 3606 3607 3751
intro 3752
mp 1638 1532 3753
+ 934 1
* 3087 17
s 3756
= 3755 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 933
= 112 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
= 618 3757
imp 3771 89
all 3772
imp 3773 89
+ 3762 127
= 112 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
* 3202 112
s 3783
= 1027 3784
imp 3785 89
all 3786
imp 3787 89
* 1 3784
+ 3789 420
= 127 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3788 3795
imp 3796 89
= 7 3784
imp 3798 89
all 3799
imp 3800 89
+ 3789 5
= 127 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 3809 3319
imp 3797 3810
* 3278 127
s 3812
= 169 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 17
= 420 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
= 7 3813
imp 3827 89
all 3828
imp 3829 89
+ 3818 5
= 420 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
imp 3838 104
imp 3826 3839
all 3840
= 169 440
imp 3842 89
all 3843
imp 3844 89
+ 3656 17
= 568 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3845 3851
imp 3852 89
imp 3664 104
imp 3853 3854
all 3855
all 3856
= 575 518
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 516 3862
imp 3863 89
= 575 673
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 672 3869
imp 3870 89
imp 3871 104
imp 3864 3872
all 3873
all 3874
all 3875
spec 686 17 1532
spec 3876 5 3877
spec 3857 617 3878
spec 3841 112 3879
spec 3811 627 3880
mp 3782 3881 1532
= 1027 619
imp 3883 89
all 3884
imp 3885 89
= 1844 829
imp 3887 89
all 3888
imp 3889 89
* 829 112
s 3891
= 7 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 5
= 127 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
+ 1102 1
= 3906 3784
imp 3907 89
all 3908
imp 3909 89
+ 3789 1101
= 127 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
imp 3905 3918
imp 3890 3919
imp 3083 3637
all 3921
spec 3922 127 1532
spec 3920 1 3923
spec 92 617 1532
mp 3886 3924 3925
mp 3536 3926 1532
mp 3770 3882 3927
mp 3516 3754 3928
intro 3929
mp 3519 3560 3930
intro 3931
mp 3559 1532 3932
intro 3933
gen 3934
mp 3538 3552 3935
intro 3936
dne 3937
intro 3938
mp 913 1532 1532
intro 3940
intro 3941
mp 915 1532 3942
intro 3943
dne 3944
mp 913 3939 3945
intro 3946
mp 836 1532 1532
intro 3948
intro 3949
mp 915 1532 3950
intro 3951
dne 3952
mp 836 3947 3953
intro 3954
mp 916 1532 1532
intro 3956
intro 3957
mp 918 1532 3958
intro 3959
dne 3960
mp 916 3955 3961
intro 3962
mp 232 1532 1532
intro 3964
intro 3965
mp 918 1532 3966
intro 3967
dne 3968
mp 232 3963 3969
intro 3970
mp 919 3971 1532
mp 3522 1532 3972
intro 3973
gen 3974
mp 921 1532 3975
intro 3976
dne 3977
mp 3515 1532 3978
intro 3979
gen 3980
mp 924 1532 3981
intro 3982
dne 3983
intro 3984
gen 3985
gen 3986
mp 970 3514 3987
intro 3988
= 5 51
= 17 51
= 618 3608
imp 3992 89
all 3993
imp 3994 89
+ 3613 127
= 112 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
= 7 3608
imp 4004 89
all 4005
imp 4006 89
+ 3613 5
= 112 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4015 1714
imp 4003 4016
* 51 112
s 4018
= 169 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 17
= 127 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
= 7 4019
imp 4033 89
all 4034
imp 4035 89
+ 4024 5
= 127 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 104
imp 4032 4045
all 4046
= 568 518
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 516 4052
imp 4053 89
= 568 673
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 672 4059
imp 4060 89
imp 4061 104
imp 4054 4062
all 4063
all 4064
all 4065
spec 686 5 1532
spec 4066 1 4067
spec 684 0 4068
spec 4047 17 4069
spec 4017 51 4070
mp 886 4071 1532
mp 232 4072 1532
intro 4073
mp 886 1532 1532
intro 4075
intro 4076
mp 888 1532 4077
intro 4078
dne 4079
mp 886 4074 4080
intro 4081
mp 274 1532 1532
intro 4083
intro 4084
mp 888 1532 4085
intro 4086
dne 4087
mp 274 4082 4088
intro 4089
mp 889 1532 1532
intro 4091
intro 4092
mp 891 1532 4093
intro 4094
dne 4095
mp 889 4090 4096
intro 4097
mp 891 1532 3966
intro 4099
dne 4100
mp 232 4098 4101
intro 4102
mp 892 4103 1532
mp 3991 1532 4104
intro 4105
gen 4106
mp 894 1532 4107
intro 4108
dne 4109
mp 3990 1532 4110
intro 4111
gen 4112
mp 897 1532 4113
intro 4114
dne 4115
intro 4116
gen 4117
mp 901 3989 4118
intro 4119
imp 925 89
all 4121
imp 4122 89
imp 873 4123
all 4124
imp 898 89
all 4126
imp 4127 89
ind 873
spec 4126 51 1532
mp 286 4130 1532
intro 4131
mp 4128 4129 4132
imp 3138 89
all 4134
imp 4135 89
spec 4134 58 1532
* 619 112
s 4138
+ 4139 1
= 4140 3089
imp 4141 89
all 4142
imp 4143 89
+ 3094 4138
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 3086 4153
imp 4154 89
imp 4155 89
imp 232 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 959 4164
spec 869 5 1532
spec 4165 1 4166
mp 828 4167 1532
mp 867 4137 4168
intro 4169
mp 4136 1532 4170
intro 4171
gen 4172
mp 872 1532 4173
intro 4174
dne 4175
intro 4176
gen 4177
mp 4125 4133 4178
mp 874 4120 4179
intro 4180
* 619 127
s 4182
+ 4183 1
= 4184 3089
imp 4185 89
all 4186
imp 4187 89
+ 3094 4182
= 17 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
imp 4196 89
imp 3086 4197
imp 4198 89
imp 4199 89
imp 232 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
* 829 420
s 4209
+ 4210 1
= 4211 3204
imp 4212 89
all 4213
imp 4214 89
+ 3209 4209
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4215 4221
imp 4222 89
imp 4223 89
imp 3201 4224
imp 4225 89
imp 4226 89
imp 232 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 7 437
imp 4236 89
all 4237
imp 4238 89
* 1 437
+ 4240 5
= 568 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
imp 4248 251
imp 3198 4249
all 4250
all 4251
imp 4252 89
imp 4223 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 584 251
imp 3274 4261
all 4262
all 4263
imp 4264 89
imp 3293 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
* 354 17
= 779 748
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 745 4279
imp 4280 89
imp 4281 251
imp 739 4282
all 4283
all 4284
imp 4285 89
imp 735 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
all 4294
all 4295
spec 771 5 1532
spec 4296 1 4297
spec 769 354 4298
spec 4273 4274 4299
* 1003 568
s 4301
+ 4302 1
= 4303 3280
imp 4304 89
all 4305
imp 4306 89
+ 3285 4301
= 17 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
imp 4315 89
imp 3277 4316
imp 4317 89
imp 4318 89
imp 232 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 169 1675
imp 4328 89
all 4329
imp 4330 89
imp 4331 271
all 4332
all 4333
* 1203 575
s 4335
+ 4336 1
s 1203
* 4338 5
s 4339
= 4337 4340
imp 4341 89
all 4342
imp 4343 89
* 1 4340
+ 4345 4335
= 17 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
imp 4353 89
imp 4334 4354
imp 4355 89
imp 4356 89
imp 232 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
= 112 225
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 223 4370
imp 4371 89
= 420 263
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 261 4377
imp 4378 89
imp 3545 4379
imp 3274 4380
all 4381
all 4382
= 112 4308
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4307 4388
imp 4389 89
imp 4390 89
imp 4383 4391
imp 4392 89
imp 4393 89
imp 4372 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
spec 4363 5 1532
spec 4397 1 1532
= 217 4019
imp 4402 89
all 4403
imp 4404 89
+ 4024 51
= 127 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
= 287 829
imp 4414 89
all 4415
imp 4416 89
= 287 1003
imp 4418 89
all 4419
imp 4420 89
* 51 127
s 4422
= 7 4423
imp 4424 89
all 4425
imp 4426 89
* 1 4423
+ 4428 5
= 420 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4427 4434
imp 4435 89
imp 4436 4015
imp 4421 4437
spec 4251 0 1532
spec 4438 51 4439
spec 291 420 1532
mp 4417 4440 4441
mp 4413 4442 1532
mp 232 1532 4443
= 5 575
imp 4445 89
* 255 420
s 4447
= 254 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 252
= 568 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
+ 255 1
= 4462 1203
imp 4463 89
all 4464
imp 4465 89
+ 3666 1
= 4467 1168
imp 4468 89
all 4469
imp 4470 89
* 3666 568
s 4472
= 7 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 5
= 575 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
* 3666 127
s 4487
= 7 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 5
= 420 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4486 4501
imp 4471 4502
imp 755 4248
imp 4331 4504
all 4505
spec 4506 6 1532
spec 4503 58 4507
= 4467 6
imp 4509 89
all 4510
imp 4511 89
imp 3719 4512
spec 175 6 1532
spec 4513 575 4514
mp 1097 4515 1532
mp 4466 4508 4516
= 721 779
imp 4518 89
all 4519
imp 4520 89
* 354 568
s 4522
= 7 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 5
= 575 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
= 3665 4473
imp 4537 89
all 4538
imp 4539 89
+ 4478 2919
= 575 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4536 4548
imp 4521 4549
* 255 575
s 4551
= 254 4552
imp 4553 89
all 4554
imp 4555 89
* 1 4552
+ 4557 252
= 746 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
imp 755 4565
imp 1199 4566
all 4567
spec 4568 5 1532
spec 4550 1 4569
mp 1097 4570 1532
all 4506
= 169 1989
imp 4573 89
all 4574
imp 4575 89
imp 4576 789
all 4577
all 4578
= 721 1168
imp 4580 89
all 4581
imp 4582 89
imp 680 4536
imp 4583 4584
imp 4579 4585
= 169 1066
imp 4587 89
all 4588
imp 4589 89
* 168 779
s 4591
= 7 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 5
= 1017 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
imp 4605 755
imp 4590 4606
all 4607
all 4608
imp 4248 755
imp 4331 4610
imp 4609 4611
all 4612
* 168 1017
s 4614
= 7 4615
imp 4616 89
all 4617
imp 4618 89
* 1 4615
+ 4620 5
= 1160 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4619 4626
imp 4627 89
imp 4628 788
imp 567 4629
all 4630
all 4631
imp 584 788
imp 796 4633
imp 4632 4634
all 4635
all 4636
* 168 1160
s 4638
= 7 4639
imp 4640 89
all 4641
imp 4642 89
* 1 4639
+ 4644 5
= 1065 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4643 4650
imp 4651 89
= 1017 577
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 574 4657
imp 4658 89
imp 4652 4659
imp 567 4660
all 4661
all 4662
= 746 699
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 697 4668
imp 4669 89
imp 4670 4605
imp 796 4671
imp 4663 4672
all 4673
all 4674
all 4675
* 168 1065
s 4677
= 7 4678
imp 4679 89
all 4680
imp 4681 89
* 1 4678
+ 4683 5
= 1028 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4682 4689
imp 4690 89
imp 4691 584
imp 567 4692
all 4693
all 4694
imp 803 4628
imp 796 4696
imp 4695 4697
all 4698
all 4699
all 4700
all 4701
= 1057 781
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 778 4707
imp 4708 89
imp 4709 584
imp 567 4710
all 4711
all 4712
= 1065 577
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 574 4718
imp 4719 89
imp 803 4720
imp 796 4721
imp 4713 4722
all 4723
all 4724
all 4725
all 4726
all 4727
spec 812 420 1532
spec 4728 127 4729
spec 4702 112 4730
spec 4676 17 4731
spec 4637 1003 4732
spec 4613 5 4733
spec 4586 1 4734
mp 4572 4735 1532
mp 3198 4736 1532
mp 251 4737 1532
mp 4248 4571 4738
mp 4461 4517 4739
intro 4740
= 25 746
imp 4742 89
all 4743
imp 4744 89
imp 3174 89
imp 4746 3719
imp 121 4747
spec 210 5 1532
spec 4748 575 4749
= 721 6
imp 4751 89
all 4752
imp 4753 89
imp 4754 121
spec 323 5 1532
spec 4755 575 4756
mp 3198 4757 1532
mp 4745 4750 4758
mp 4446 4759 1532
mp 1097 4741 4760
mp 270 1532 4761
intro 4762
* 6 17
s 4764
+ 4765 1
s 6
* 4767 127
s 4768
= 4766 4769
imp 4770 89
all 4771
imp 4772 89
* 1 4769
+ 4774 4764
= 420 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4773 4780
imp 4781 89
subst 3457 5 575 1532 3459
+ 1170 1
s 1168
* 4785 127
s 4786
= 4784 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 1169
= 420 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
* 1203 112
s 4801
= 7 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 5
= 127 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
= 1004 4802
imp 4816 89
all 4817
imp 4818 89
+ 4807 575
= 127 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4819 4825
imp 4826 89
* 1168 127
s 4828
= 1738 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 746
= 420 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
= 7 4829
imp 4843 89
all 4844
imp 4845 89
+ 4834 5
= 420 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4846 4852
imp 4853 89
imp 4854 2704
imp 4842 4855
* 1675 420
s 4857
= 169 4858
imp 4859 89
all 4860
imp 4861 89
* 1 4858
+ 4863 17
= 568 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4862 4869
imp 4870 89
= 7 4858
imp 4872 89
all 4873
imp 4874 89
+ 4863 5
= 568 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4875 4881
imp 4882 89
imp 4883 104
imp 4871 4884
all 4885
= 169 4523
imp 4887 89
all 4888
imp 4889 89
+ 4528 17
= 575 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4890 4896
imp 4897 89
imp 4536 104
imp 4898 4899
all 4900
all 4901
= 746 518
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 516 4907
imp 4908 89
= 746 673
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 672 4914
imp 4915 89
imp 4916 104
imp 4909 4917
all 4918
all 4919
all 4920
spec 686 112 1532
spec 4921 17 4922
spec 4902 575 4923
spec 4886 568 4924
spec 4856 1 4925
* 1203 420
s 4927
= 1004 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 575
= 568 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
= 1738 1203
imp 4942 89
all 4943
imp 4944 89
= 1876 1168
imp 4946 89
all 4947
imp 4948 89
* 1168 568
s 4950
= 7 4951
imp 4952 89
all 4953
imp 4954 89
* 1 4951
+ 4956 5
= 575 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4955 4962
imp 4963 89
imp 4964 4854
imp 4949 4965
spec 4506 575 1532
spec 4966 568 4967
spec 92 1003 1532
mp 4945 4968 4969
mp 4941 4970 1532
mp 4827 4926 4971
= 169 481
imp 4973 89
all 4974
imp 4975 89
* 1 481
+ 4977 17
= 420 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
subst 4985 5 575 1532 1532
mp 4815 4972 4986
subst 4800 568 1 4987 1532
subst 4782 575 5 4783 4988
mp 270 1532 4989
intro 4990
mp 4446 4763 4991
intro 4992
dne 4993
intro 4994
intro 4995
gen 4996
gen 4997
mp 3201 1532 4998
mp 4223 4999 1532
intro 5000
mp 4226 4444 5001
intro 5002
mp 4229 4401 5003
intro 5004
mp 4399 4400 5005
intro 5006
intro 5007
mp 4252 1532 1532
intro 5009
intro 5010
mp 4254 1532 5011
intro 5012
dne 5013
mp 4252 5008 5014
intro 5015
mp 4223 1532 1532
intro 5017
intro 5018
mp 4254 1532 5019
intro 5020
dne 5021
mp 4223 5016 5022
intro 5023
mp 4255 5024 1532
mp 4365 1532 5025
intro 5026
gen 5027
mp 4257 1532 5028
intro 5029
dne 5030
mp 4327 1532 5031
intro 5032
gen 5033
mp 4260 4300 5034
intro 5035
dne 5036
intro 5037
mp 735 1532 1532
intro 5039
intro 5040
mp 818 1532 5041
intro 5042
dne 5043
mp 735 5038 5044
intro 5045
mp 816 1532 1532
intro 5047
intro 5048
mp 818 1532 5049
intro 5050
dne 5051
mp 816 5046 5052
intro 5053
mp 819 1532 1532
intro 5055
intro 5056
mp 821 1532 5057
intro 5058
dne 5059
mp 819 5054 5060
intro 5061
mp 821 1532 3966
intro 5063
dne 5064
mp 232 5062 5065
intro 5066
mp 822 5067 1532
mp 4235 1532 5068
intro 5069
gen 5070
mp 824 1532 5071
intro 5072
dne 5073
mp 4208 1532 5074
intro 5075
gen 5076
mp 827 1532 5077
intro 5078
dne 5079
intro 5080
gen 5081
gen 5082
mp 870 4181 5083
intro 5084
* 354 575
s 5086
= 7 5087
imp 5088 89
all 5089
imp 5090 89
* 1 5087
+ 5092 5
= 746 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5091 5098
imp 5099 89
imp 5100 89
all 5101
imp 788 89
all 5103
imp 5104 89
= 1017 244
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 242 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
all 5115
spec 391 568 1532
spec 5116 420 5117
spec 5105 5 5118
= 169 5087
imp 5120 89
all 5121
imp 5122 89
+ 5092 17
= 746 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
* 617 746
s 5132
= 7 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 5
= 779 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
* 617 568
s 5147
= 169 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 17
= 575 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
= 7 5148
imp 5162 89
all 5163
imp 5164 89
+ 5153 5
= 575 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5165 5171
imp 5172 89
imp 5173 104
imp 5161 5174
* 619 575
s 5176
= 169 5177
imp 5178 89
all 5179
imp 5180 89
* 1 5177
+ 5182 17
= 746 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5181 5188
imp 5189 89
= 7 5177
imp 5191 89
all 5192
imp 5193 89
+ 5182 5
= 746 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 5194 5200
imp 5201 89
imp 5202 104
imp 5190 5203
all 5204
* 354 746
s 5206
= 169 5207
imp 5208 89
all 5209
imp 5210 89
* 1 5207
+ 5212 17
= 779 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5211 5218
imp 5219 89
= 7 5207
imp 5221 89
all 5222
imp 5223 89
+ 5212 5
= 779 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 104
imp 5220 5233
all 5234
all 5235
= 1017 518
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 516 5241
imp 5242 89
= 1017 673
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 672 5248
imp 5249 89
imp 5250 104
imp 5243 5251
all 5252
all 5253
all 5254
spec 686 420 1532
spec 5255 127 5256
spec 5236 17 5257
spec 5205 1 5258
spec 5175 5 5259
= 721 127
imp 5261 89
all 5262
imp 5263 89
= 618 420
imp 5265 89
all 5266
imp 5267 89
imp 5146 5173
imp 5268 5269
imp 739 4606
all 5271
spec 5272 17 1532
spec 5270 1 5273
mp 5264 5274 1532
mp 5100 5275 1532
mp 3664 5260 5276
mp 3853 5277 1532
subst 5146 1 5 5278 1532
mp 5131 1532 5279
intro 5280
gen 5281
mp 5102 5119 5282
intro 5283
dne 5284
intro 5285
intro 5286
intro 5287
gen 5288
gen 5289
gen 5290
gen 5291
gen 5292
gen 5293
gen 5294
mp 813 5085 5295
intro 5296
imp 419 339
imp 300 5298
all 5299
+ 420 17
+ 5301 1
= 5302 5
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
imp 5309 89
imp 300 5310
imp 5311 89
imp 5312 89
all 5313
+ 1367 1
= 5315 5
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 342 5320
imp 5321 89
imp 5322 89
imp 300 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
spec 352 113 1532
spec 5328 5 5329
imp 788 251
imp 929 5331
all 5332
all 5333
imp 5334 89
imp 985 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 755 706
imp 739 5344
all 5345
all 5346
imp 5347 89
all 5348
+ 420 1
= 5350 5
imp 5351 89
all 5352
imp 5353 89
= 8 420
imp 5355 89
all 5356
imp 5357 89
imp 5358 339
imp 300 5359
all 5360
= 1011 5
imp 5362 89
all 5363
imp 5364 89
imp 788 706
imp 929 5366
all 5367
all 5368
imp 5369 89
all 5370
imp 5371 89
imp 5365 5372
imp 5361 5373
imp 300 5374
= 1745 5
imp 5376 89
all 5377
imp 5378 89
imp 4605 706
imp 567 5380
all 5381
all 5382
imp 5383 89
all 5384
imp 5385 89
imp 5379 5386
imp 342 5387
imp 300 5388
all 5389
= 1160 577
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 574 5395
imp 5396 89
imp 5397 706
imp 567 5398
all 5399
all 5400
imp 5401 89
all 5402
imp 5403 89
imp 3715 5404
imp 342 5405
imp 300 5406
all 5407
all 5408
spec 719 127 1532
spec 5409 112 5410
spec 5390 17 5411
spec 5375 1 5412
mp 300 5413 1532
mp 5300 5414 1532
= 5350 5301
imp 5416 89
all 5417
imp 5418 89
= 1011 1367
imp 5420 89
all 5421
imp 5422 89
imp 5319 5365
imp 5423 5424
= 1745 17
imp 5426 89
all 5427
imp 5428 89
imp 108 5379
imp 5429 5430
all 5431
+ 127 5
spec 125 127 1532
spec 5432 5433 5434
spec 5425 1 5435
= 5433 5433
spec 5417 5 1532
refl 5433
law 5439
mp 5437 5438 5440
intro 5441
mp 5419 5436 5442
mp 5306 5443 1532
mp 5354 5415 5444
= 1027 1102
imp 5446 89
all 5447
imp 5448 89
+ 1107 420
= 17 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
imp 4605 251
imp 1097 5458
all 5459
all 5460
imp 5461 89
imp 5457 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
= 618 4139
imp 5471 89
all 5472
imp 5473 89
* 1 4139
+ 5475 127
= 5 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
= 127 4241
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 4239 5488
imp 5489 89
= 112 4241
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 4239 5495
imp 5496 89
imp 5490 5497
imp 929 5498
all 5499
all 5500
imp 5501 89
imp 5483 5502
imp 5503 89
imp 5504 89
all 5505
imp 5358 472
imp 300 5507
all 5508
= 8 568
imp 5510 89
all 5511
imp 5512 89
imp 5513 553
imp 300 5514
all 5515
* 829 127
s 5517
= 169 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 17
= 5 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
= 420 577
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 574 5536
imp 5537 89
imp 5538 591
imp 1097 5539
all 5540
all 5541
imp 5542 89
imp 5531 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 335 5548
imp 5516 5549
imp 549 5550
imp 335 424
imp 300 5552
all 5553
= 5 3846
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 3845 5559
imp 5560 89
= 568 748
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 745 5566
imp 5567 89
= 112 748
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 745 5573
imp 5574 89
imp 5568 5575
imp 567 5576
all 5577
all 5578
imp 5579 89
imp 5561 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 419 5585
imp 5554 5586
imp 415 5587
all 5588
spec 607 1 1532
spec 606 5 5590
spec 5589 112 5591
spec 5551 17 5592
mp 296 5593 1532
mp 5509 5594 1532
= 5315 17
imp 5596 89
all 5597
imp 5598 89
= 113 1367
imp 5600 89
all 5601
imp 5602 89
+ 575 127
= 128 5604
imp 5605 89
all 5606
imp 5607 89
+ 5604 1
= 5609 5
imp 5610 89
all 5611
imp 5612 89
imp 5613 691
imp 5608 5614
= 5350 17
imp 5616 89
all 5617
imp 5618 89
imp 108 5354
imp 5619 5620
all 5621
spec 125 17 1532
spec 5622 5301 5623
spec 5615 5 5624
+ 17 420
= 5626 5301
spec 5601 420 1532
+ 1 112
= 113 5629
spec 15 17 1532
spec 5630 420 5631
mp 5627 5628 5632
intro 5633
mp 5603 5625 5634
mp 5599 5635 1532
mp 117 5595 5636
= 1844 1613
imp 5638 89
all 5639
imp 5640 89
+ 1618 568
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 4628 251
imp 1608 5650
all 5651
all 5652
imp 5653 89
imp 5649 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
spec 5660 1 1532
imp 788 5497
imp 929 5664
all 5665
all 5666
imp 5667 89
imp 5483 5668
imp 5669 89
spec 5465 17 1532
mp 5483 1532 1532
= 420 4529
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 4527 5677
imp 5678 89
= 127 4529
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 4527 5684
imp 5685 89
imp 5679 5686
imp 3711 5687
= 420 748
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 745 5693
imp 5694 89
imp 5568 5695
imp 1608 5696
all 5697
spec 5698 5 1532
spec 5688 1 5699
mp 929 5700 1532
* 354 779
s 5702
= 7 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 5
= 1017 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
imp 5716 5679
imp 3711 5717
imp 4628 5568
imp 1608 5719
all 5720
spec 5721 5 1532
spec 5718 1 5722
mp 929 5723 1532
mp 788 5724 1532
mp 5490 5701 5725
intro 5726
intro 5727
gen 5728
gen 5729
mp 5667 5672 5730
intro 5731
mp 5670 5671 5732
intro 5733
mp 5467 5663 5734
intro 5735
intro 5736
mp 5501 1532 1532
intro 5738
intro 5739
mp 5503 1532 5740
intro 5741
dne 5742
mp 5501 5737 5743
intro 5744
intro 5672
intro 5746
mp 5503 1532 5747
intro 5748
dne 5749
mp 5483 5745 5750
intro 5751
mp 5504 5752 1532
mp 5662 1532 5753
intro 5754
gen 5755
mp 5506 5637 5756
intro 5757
dne 5758
mp 5470 1532 5759
intro 5760
gen 5761
mp 5349 5445 5762
intro 5763
dne 5764
intro 5765
mp 5306 1532 1532
intro 5767
intro 5768
mp 5308 1532 5769
intro 5770
dne 5771
mp 5306 5766 5772
intro 5773
mp 5300 1532 1532
intro 5775
intro 5776
mp 5308 1532 5777
intro 5778
dne 5779
mp 5300 5774 5780
intro 5781
mp 5309 1532 1532
intro 5783
intro 5784
mp 5311 1532 5785
intro 5786
dne 5787
mp 5309 5782 5788
intro 5789
mp 300 1532 1532
intro 5791
intro 5792
mp 5311 1532 5793
intro 5794
dne 5795
mp 300 5790 5796
intro 5797
mp 5312 5798 1532
mp 5343 1532 5799
intro 5800
gen 5801
mp 5314 5330 5802
intro 5803
dne 5804
gen 5805
gen 5806
gen 5807
gen 5808
mp 772 5297 5809
intro 5810
= 169 127
imp 5812 89
all 5813
imp 5814 89
imp 755 5497
imp 5815 5816
all 5817
all 5818
imp 5819 89
all 5820
imp 5821 89
imp 335 5822
all 5823
= 25 17
imp 5825 89
all 5826
imp 5827 89
spec 5823 5 1532
spec 92 5 1532
mp 5828 5829 5830
intro 5831
= 169 617
imp 5833 89
all 5834
imp 5835 89
imp 5836 5816
all 5837
all 5838
imp 5839 89
all 5840
imp 5841 89
imp 479 5842
imp 5823 5843
all 5844
= 2 17
imp 5846 89
all 5847
imp 5848 89
imp 236 707
all 5850
all 5851
imp 5852 89
all 5853
imp 5854 89
imp 5849 5855
ind 5823
= 0 244
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 242 5862
imp 5863 89
imp 4248 5864
imp 236 5865
all 5866
all 5867
spec 5853 0 1532
= 169 17
imp 5870 89
all 5871
imp 5872 89
spec 181 5 1532
= 721 0
imp 5875 89
all 5876
imp 5877 89
imp 97 3719
imp 5878 5879
spec 3732 0 3733
spec 5880 5 5881
mp 236 5882 1532
spec 97 5 1532
mp 5849 5883 5884
mp 5873 5874 5885
intro 5886
dne 5887
intro 5888
intro 5889
gen 5890
gen 5891
mp 5868 5869 5892
intro 5893
intro 5894
mp 5856 5857 5895
mp 335 1532 1532
= 169 619
imp 5898 89
all 5899
imp 5900 89
imp 788 591
imp 5901 5902
all 5903
all 5904
imp 5905 89
all 5906
imp 5907 89
imp 4536 89
all 5909
imp 755 89
all 5911
imp 5912 89
= 779 244
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 242 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
all 5923
spec 391 420 1532
spec 5924 127 5925
spec 5913 5 5926
imp 4605 5575
imp 833 5928
all 5929
all 5930
imp 5931 89
all 5932
imp 5933 89
* 617 420
s 5935
= 169 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 17
= 5 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
imp 5695 5575
imp 739 5950
all 5951
all 5952
imp 5953 89
imp 5949 5954
imp 5955 89
imp 5956 89
all 5957
= 59 568
imp 5959 89
all 5960
imp 5961 89
imp 5358 5962
imp 300 5963
all 5964
* 619 568
s 5966
= 169 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 17
= 5 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
= 568 781
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 778 5985
imp 5986 89
= 112 781
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 778 5992
imp 5993 89
imp 5987 5994
imp 929 5995
all 5996
all 5997
imp 5998 89
imp 5980 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 5358 6004
imp 5965 6005
imp 1648 6006
= 287 568
imp 6008 89
all 6009
imp 6010 89
= 59 575
imp 6012 89
all 6013
imp 6014 89
imp 335 6015
imp 300 6016
all 6017
= 5 5124
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 5123 6023
imp 6024 89
= 575 4598
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 4596 6030
imp 6031 89
= 112 4598
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 4596 6037
imp 6038 89
imp 6032 6039
imp 567 6040
all 6041
all 6042
imp 6043 89
imp 6025 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 5513 6049
imp 6018 6050
imp 6011 6051
all 6052
= 746 577
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 574 6058
imp 6059 89
imp 6060 591
imp 567 6061
all 6062
all 6063
imp 6064 89
imp 563 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 335 6070
imp 556 6071
imp 549 6072
all 6073
all 6074
spec 607 5 1532
spec 6075 112 6076
spec 6053 17 6077
spec 6007 1 6078
mp 415 6079 1532
= 8 575
imp 6081 89
all 6082
imp 6083 89
imp 6084 5962
imp 300 6085
spec 6086 1 1532
mp 300 6087 1532
= 128 568
imp 6089 89
all 6090
imp 6091 89
= 25 420
imp 6093 89
all 6094
imp 6095 89
imp 5354 108
imp 6096 6097
spec 125 1 1532
spec 124 112 6099
spec 6098 420 6100
mp 419 6101 1532
mp 6092 6102 1532
mp 5513 6088 6103
intro 6104
intro 6105
gen 6106
mp 427 6080 6107
= 1745 127
imp 6109 89
all 6110
imp 6111 89
imp 3715 108
imp 4745 6113
spec 124 568 6099
spec 6114 112 6115
* 617 575
s 6117
= 7 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 5
= 746 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
= 8 746
imp 6132 89
all 6133
imp 6134 89
imp 6131 6135
= 8 779
imp 6137 89
all 6138
imp 6139 89
imp 788 6140
all 6141
= 8 1017
imp 6143 89
all 6144
imp 6145 89
imp 5112 6146
all 6147
all 6148
spec 612 568 1532
spec 6149 420 6150
spec 6142 17 6151
spec 6136 1 6152
mp 4536 6153 1532
mp 6084 6116 6154
mp 6112 6155 1532
mp 419 6108 6156
imp 4628 5994
imp 3083 6158
all 6159
all 6160
imp 6161 89
all 6162
imp 6163 89
spec 6162 1 1532
= 5 420
imp 6166 89
= 721 575
imp 6168 89
all 6169
imp 6170 89
= 568 5225
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 5224 6176
imp 6177 89
= 127 5225
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 5224 6183
imp 6184 89
imp 6178 6185
imp 6171 6186
= 420 4598
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 4596 6192
imp 6193 89
imp 6032 6194
imp 1097 6195
all 6196
spec 6197 5 1532
spec 6187 1 6198
mp 739 6199 1532
* 354 1017
s 6201
= 7 6202
imp 6203 89
all 6204
imp 6205 89
* 1 6202
+ 6207 5
= 1160 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6206 6213
imp 6214 89
imp 6215 6178
imp 6171 6216
imp 4652 6032
imp 1097 6218
all 6219
spec 6220 5 1532
spec 6217 1 6221
mp 739 6222 1532
mp 4605 6223 1532
mp 5695 6200 6224
intro 6225
= 25 568
imp 6227 89
all 6228
imp 6229 89
spec 4748 420 4749
spec 4755 420 4756
mp 833 6232 1532
mp 6230 6231 6233
mp 6167 6234 1532
mp 739 6226 6235
mp 5575 1532 6236
intro 6237
* 6 746
s 6239
= 169 6240
imp 6241 89
all 6242
imp 6243 89
* 1 6240
+ 6245 17
= 127 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6244 6251
imp 6252 89
subst 3457 5 420 1532 3459
* 829 779
s 6255
= 7 6256
imp 6257 89
all 6258
imp 6259 89
* 1 6256
+ 6261 5
= 1017 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6260 6267
imp 6268 89
* 1003 746
s 6270
= 7 6271
imp 6272 89
all 6273
imp 6274 89
* 1 6271
+ 6276 5
= 127 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6275 6282
imp 6283 89
= 618 6256
imp 6285 89
all 6286
imp 6287 89
+ 6261 127
= 1017 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
* 1003 1017
s 6297
= 1027 6298
imp 6299 89
all 6300
imp 6301 89
* 1 6298
+ 6303 420
= 1160 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6302 6309
imp 6310 89
= 7 6298
imp 6312 89
all 6313
imp 6314 89
+ 6303 5
= 1160 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6315 6321
imp 6322 89
imp 6323 3319
imp 6311 6324
* 1203 1160
s 6326
= 169 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 17
= 1065 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
= 7 6327
imp 6341 89
all 6342
imp 6343 89
+ 6332 5
= 1065 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6344 6350
imp 6351 89
imp 6352 104
imp 6340 6353
all 6354
* 354 1065
s 6356
= 169 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 17
= 1028 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
= 7 6357
imp 6371 89
all 6372
imp 6373 89
+ 6362 5
= 1028 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6374 6380
imp 6381 89
imp 6382 104
imp 6370 6383
all 6384
all 6385
= 1057 518
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 516 6391
imp 6392 89
= 1057 673
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 672 6398
imp 6399 89
imp 6400 104
imp 6393 6401
all 6402
all 6403
all 6404
spec 686 779 1532
spec 6405 746 6406
spec 6386 420 6407
spec 6355 112 6408
spec 6325 1 6409
mp 6296 6410 1532
mp 6269 6411 1532
subst 6284 112 1 6412 1532
intro 6413
* 6 1017
s 6415
= 169 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 17
= 1160 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
subst 2745 420 5 6254 2806
subst 6429 5 420 6430 1532
mp 6269 6414 6431
subst 6253 420 5 6254 6432
mp 5575 1532 6433
intro 6434
mp 6167 6238 6435
intro 6436
dne 6437
intro 6438
intro 6439
gen 6440
gen 6441
mp 5931 6165 6442
intro 6443
intro 6444
mp 5953 1532 1532
intro 6446
intro 6447
mp 5955 1532 6448
intro 6449
dne 6450
mp 5953 6445 6451
intro 6452
mp 5949 1532 1532
intro 6454
intro 6455
mp 5955 1532 6456
intro 6457
dne 6458
mp 5949 6453 6459
intro 6460
mp 5956 6461 1532
mp 6164 1532 6462
intro 6463
gen 6464
mp 5958 6157 6465
intro 6466
dne 6467
mp 5934 1532 6468
intro 6469
gen 6470
mp 5910 5927 6471
intro 6472
dne 6473
mp 5908 1532 6474
intro 6475
gen 6476
mp 5821 5897 6477
intro 6478
dne 6479
intro 6480
= 25 168
imp 6482 89
all 6483
imp 6484 89
imp 186 108
imp 6485 6486
spec 124 193 6099
spec 6487 17 6488
spec 102 1 1532
mp 102 6489 6490
mp 479 6491 1532
mp 335 6481 6492
intro 6493
intro 6494
gen 6495
mp 5845 5896 6496
mp 5824 5832 6497
intro 6498
intro 6499
intro 6500
gen 6501
gen 6502
gen 6503
gen 6504
mp 720 5811 6505
intro 6506
+ 526 5
= 6508 420
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 672 6513
imp 6514 89
+ 526 17
= 6516 420
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 516 6521
imp 6522 89
= 721 5936
imp 6524 89
all 6525
imp 6526 89
* 5936 1
+ 6528 112
= 6529 568
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6527 6534
imp 6535 89
= 7 5936
imp 6537 89
all 6538
imp 6539 89
+ 6528 5
= 6541 568
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 3174
imp 6536 6549
* 5967 1
+ 6551 17
= 6552 575
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 5971 6557
imp 6558 89
= 7 5967
imp 6560 89
all 6561
imp 6562 89
+ 6551 5
= 6564 575
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 104
imp 6559 6572
all 6573
= 643 746
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 642 6579
imp 6580 89
= 360 746
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 358 6586
imp 6587 89
imp 6588 104
imp 6581 6589
all 6590
all 6591
spec 662 127 1532
spec 6592 237 6593
spec 6574 5 6594
spec 6550 1 6595
+ 5941 5
= 568 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6540 6602
imp 6603 89
imp 6604 6548
* 570 1
+ 6606 5
= 6607 575
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 574 6612
imp 6613 89
imp 584 6614
all 6615
= 746 244
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 242 6621
imp 6622 89
= 374 746
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 242 6628
imp 6629 89
imp 6623 6630
all 6631
all 6632
spec 667 127 1532
spec 6633 112 6634
spec 6616 17 6635
spec 6605 5 6636
mp 525 6637 1532
mp 6523 6596 6638
spec 6605 1 6636
mp 680 6640 1532
mp 6515 6639 6641
intro 6642
intro 6643
gen 6644
gen 6645
gen 6646
gen 6647
gen 6648
mp 687 6507 6649
intro 6650
mp 242 1532 1532
intro 6652
intro 6653
mp 250 1532 6654
intro 6655
dne 6656
mp 242 1532 6657
mp 248 1532 1532
intro 6659
intro 6660
mp 250 1532 6661
intro 6662
dne 6663
spec 6518 1 1532
* 484 5
+ 6666 17
= 6667 1
subst 1716 127 244 1532 1718
= 6667 42
= 526 517
spec 66 238 1532
spec 6671 1 6672
refl 374
law 6674
subst 6670 373 243 6673 6675
subst 6668 244 127 6669 6676
mp 375 6665 6677
intro 6678
mp 6520 1532 6679
intro 6680
gen 6681
mp 247 6664 6682
intro 6683
dne 6684
mp 378 6658 6685
intro 6686
intro 6687
gen 6688
gen 6689
gen 6690
gen 6691
mp 668 6651 6692
intro 6693
imp 629 89
all 6695
+ 624 17
= 625 6697
= 2948 5629
= 127 112
imp 6699 6700
spec 2957 17 2958
spec 6701 624 6702
+ 3320 127
= 6704 1
+ 3306 112
+ 3320 112
= 6706 6707
imp 335 3174
imp 121 6709
spec 214 5 1532
spec 6710 1 6711
= 721 619
imp 6713 89
all 6714
imp 6715 89
= 618 829
imp 6717 89
all 6718
imp 6719 89
+ 933 112
= 6721 568
+ 3306 127
= 6723 568
imp 6724 204
imp 6722 6725
imp 6720 6726
= 1027 1003
imp 6728 89
all 6729
imp 6730 89
+ 1101 127
= 6732 575
* 829 1
+ 6734 420
= 6735 575
imp 6736 204
imp 6733 6737
imp 6731 6738
all 6739
= 1844 1203
imp 6741 89
all 6742
imp 6743 89
+ 1612 420
= 6745 746
* 1003 1
+ 6747 17
= 6748 746
imp 6749 204
imp 6746 6750
imp 6744 6751
all 6752
all 6753
= 618 1168
imp 6755 89
all 6756
imp 6757 89
+ 1204 112
= 6759 779
* 1203 1
+ 6761 17
= 6762 779
imp 6763 204
imp 6760 6764
imp 6758 6765
all 6766
all 6767
all 6768
= 625 1017
= 628 1017
imp 6771 204
imp 6770 6772
imp 623 6773
all 6774
all 6775
all 6776
all 6777
spec 637 420 1532
spec 6778 127 6779
spec 6769 17 6780
spec 6754 112 6781
spec 6740 1 6782
spec 6727 5 6783
mp 6716 6784 1532
mp 629 6785 1532
mp 626 6786 1532
mp 108 6712 6787
= 1027 829
imp 6789 89
all 6790
imp 6791 89
= 6704 568
= 6706 568
imp 6794 335
imp 6793 6795
imp 6792 6796
= 1844 1003
imp 6798 89
all 6799
imp 6800 89
+ 1101 420
= 6802 575
+ 6734 127
= 6804 575
imp 6805 204
imp 6803 6806
imp 6801 6807
all 6808
= 1004 1203
imp 6810 89
all 6811
imp 6812 89
+ 1612 568
= 6814 746
imp 6815 6750
imp 6813 6816
all 6817
all 6818
spec 6769 112 6780
spec 6819 17 6820
spec 6809 5 6821
spec 6797 1 6822
mp 623 6823 1532
mp 626 6824 1532
mp 629 6825 1532
mp 204 6788 6826
subst 3457 5 1 6827 3459
subst 3175 1 5 6828 3179
refl 6697
law 6830
subst 6708 5 1 6829 6831
= 1 6721
refl 628
law 6834
subst 6833 628 420 1532 6835
subst 2794 628 6697 6832 6836
subst 6705 420 6697 6837 1532
mp 6698 6703 6838
mp 3318 1532 6839
intro 6840
gen 6841
mp 6696 1532 6842
intro 6843
dne 6844
mp 37 1532 6845
intro 6846
gen 6847
mp 646 1532 6848
intro 6849
dne 6850
intro 6851
mp 654 1532 1532
intro 6853
intro 6854
mp 656 1532 6855
intro 6856
dne 6857
mp 654 6852 6858
intro 6859
mp 358 1532 1532
intro 6861
intro 6862
mp 656 1532 6863
intro 6864
dne 6865
mp 358 6860 6866
intro 6867
mp 657 6868 1532
intro 6869
mp 647 1532 1532
intro 6871
intro 6872
mp 649 1532 6873
intro 6874
dne 6875
mp 647 6870 6876
intro 6877
mp 642 1532 1532
intro 6879
intro 6880
mp 649 1532 6881
intro 6882
dne 6883
mp 642 6878 6884
intro 6885
mp 650 6886 1532
intro 6887
intro 6888
gen 6889
gen 6890
gen 6891
gen 6892
mp 663 6694 6893
intro 6894
s 6704
+ 6896 1
= 6897 6704
imp 6898 89
all 6899
imp 6900 89
spec 181 625 1532
+ 6721 1
= 6903 6704
imp 6904 89
all 6905
imp 6906 89
= 6897 6721
imp 6908 89
all 6909
imp 6910 89
+ 3891 420
s 6912
+ 6913 1
* 829 17
+ 6915 127
= 6914 6916
imp 6917 89
all 6918
imp 6919 89
+ 6916 1
= 6921 5
imp 6922 89
all 6923
imp 6924 89
= 6914 5
imp 6926 89
all 6927
imp 6928 89
imp 6925 6929
imp 6920 6930
* 1003 127
+ 6932 568
s 6933
+ 6934 1
= 6935 17
imp 6936 89
all 6937
imp 6938 89
= 6935 5
imp 6940 89
all 6941
imp 6942 89
imp 108 6943
imp 6939 6944
all 6945
s 625
spec 125 6947 1532
spec 6946 628 6948
spec 6931 625 6949
+ 3320 619
+ 6951 1
= 6952 6721
imp 6953 89
all 6954
imp 6955 89
= 6897 6951
imp 6957 89
all 6958
imp 6959 89
+ 3891 829
= 6914 6961
imp 6962 89
all 6963
imp 6964 89
+ 6961 1
= 6966 5
imp 6967 89
all 6968
imp 6969 89
imp 6970 6929
imp 6965 6971
+ 624 617
spec 6946 6973 6948
spec 6972 628 6974
+ 3320 617
+ 6976 1
= 6977 6951
imp 6978 89
all 6979
imp 6980 89
= 6897 6976
imp 6982 89
all 6983
imp 6984 89
+ 3891 619
= 6914 6986
imp 6987 89
all 6988
imp 6989 89
+ 6986 1
= 6991 5
imp 6992 89
all 6993
imp 6994 89
imp 6995 6929
imp 6990 6996
+ 624 354
spec 6946 6998 6948
spec 6997 6973 6999
= 6947 6998
= 6896 1
imp 7002 6929
spec 110 6947 1532
spec 7003 6998 7004
= 1 6976
addS 624 112
law 7007
refl 6998
law 7009
subst 7006 6998 6947 7008 7010
mp 7001 7005 7011
mp 6985 7000 7012
+ 3320 1
= 7014 3320
imp 7015 89
all 7016
imp 7017 89
+ 3891 1
= 7019 3891
imp 7020 89
all 7021
imp 7022 89
= 1027 5
imp 7024 89
all 7025
imp 7026 89
+ 3891 5
= 6991 7028
imp 7029 89
all 7030
imp 7031 89
imp 7027 7032
imp 7023 7033
+ 6932 1
= 7035 6932
imp 7036 89
all 7037
imp 7038 89
+ 6932 17
+ 7040 1
+ 6932 5
= 7041 7042
imp 7043 89
all 7044
imp 7045 89
imp 108 7046
imp 7039 7047
all 7048
+ 4927 1
= 7050 112
imp 7051 89
all 7052
imp 7053 89
+ 4927 17
+ 7055 1
= 7056 135
imp 7057 89
all 7058
imp 7059 89
imp 108 7060
imp 7054 7061
all 7062
all 7063
spec 144 624 1532
spec 7064 624 7065
spec 7049 354 7066
spec 7034 617 7067
spec 92 624 1532
mp 7018 7068 7069
mp 623 7070 1532
mp 6981 7013 7071
mp 6960 6975 7072
+ 933 1
= 7074 6721
imp 7075 89
all 7076
imp 7077 89
= 6952 933
imp 7079 89
all 7080
imp 7081 89
= 6966 6915
imp 7083 89
all 7084
imp 7085 89
+ 6915 1
= 7087 5
imp 7088 89
all 7089
imp 7090 89
imp 7091 6970
imp 7086 7092
+ 6932 1003
+ 7094 1
= 7095 17
imp 7096 89
all 7097
imp 7098 89
= 7095 5
imp 7100 89
all 7101
imp 7102 89
imp 108 7103
imp 7099 7104
all 7105
spec 125 6973 1532
spec 7106 627 7107
spec 7093 628 7108
* 619 168
+ 7110 1
= 7111 933
imp 7112 89
all 7113
imp 7114 89
= 6952 7110
imp 7116 89
all 7117
imp 7118 89
* 829 354
= 6966 7120
imp 7121 89
all 7122
imp 7123 89
+ 7120 1
= 7125 5
imp 7126 89
all 7127
imp 7128 89
imp 7129 6970
imp 7124 7130
* 617 6
spec 7106 7132 7107
spec 7131 627 7133
= 6973 7132
= 6951 1
imp 7136 6970
spec 110 6973 1532
spec 7137 7132 7138
= 1 7110
mulS 617 5
law 7141
refl 7132
law 7143
subst 7140 7132 6973 7142 7144
mp 7135 7139 7145
mp 7119 7134 7146
= 7125 1101
imp 7148 89
all 7149
imp 7150 89
imp 3719 7151
imp 3890 7152
= 1004 1003
imp 7154 89
all 7155
imp 7156 89
* 1003 17
+ 7158 1
= 7159 1612
imp 7160 89
all 7161
imp 7162 89
imp 108 7163
imp 7157 7164
all 7165
= 1738 112
imp 7167 89
all 7168
imp 7169 89
* 1203 17
+ 7171 1
= 7172 148
imp 7173 89
all 7174
imp 7175 89
imp 108 7176
imp 7170 7177
all 7178
all 7179
spec 157 617 1532
spec 7180 617 7181
spec 7166 6 7182
spec 7153 1 7183
mp 3886 7184 3925
mp 186 7185 1532
mp 7115 7147 7186
mp 7082 7109 7187
= 628 628
spec 7076 17 1532
mp 7189 7190 6835
intro 7191
mp 7078 7188 7192
mp 6956 7073 7193
mp 6911 6950 7194
= 628 625
= 6721 1
imp 7197 6925
spec 110 628 1532
spec 7198 625 7199
= 1 6704
refl 625
law 7202
subst 7201 625 420 1532 7203
subst 7197 420 625 7204 1532
mp 7196 7200 7205
mp 6907 7195 7206
mp 6901 6902 7207
intro 7208
imp 204 89
spec 615 1 1532
spec 614 5 7211
mp 7210 7212 1532
mp 186 7209 7213
intro 7214
dne 7215
intro 7216
intro 7217
intro 7218
gen 7219
gen 7220
gen 7221
gen 7222
gen 7223
gen 7224
mp 638 6895 7225
intro 7226
imp 3175 89
spec 210 1 1532
spec 209 5 7229
imp 343 335
spec 206 5 1532
spec 7231 1 7232
mp 200 7233 1532
mp 204 7230 7234
imp 3174 121
spec 110 5 1532
spec 7236 1 7237
subst 3175 1 5 1532 3179
mp 104 7238 7239
mp 108 1532 7240
intro 7241
mp 7228 7235 7242
intro 7243
gen 7244
gen 7245
mp 616 7227 7246
intro 7247
+ 5 243
= 7249 127
spec 6094 243 1532
* 5 484
+ 17 7252
= 7253 1
= 25 42
spec 15 5 1532
spec 7255 243 7256
subst 7254 244 127 6669 7257
mp 7250 7251 7258
intro 7259
mp 6096 1532 7260
intro 7261
gen 7262
mp 247 6664 7263
intro 7264
dne 7265
intro 7266
gen 7267
gen 7268
gen 7269
gen 7270
mp 613 7248 7271
intro 7272
= 7 127
imp 7274 89
all 7275
imp 7276 89
* 6 420
s 7278
* 7279 1
* 5936 17
s 7281
= 7280 7282
imp 7283 89
all 7284
imp 7285 89
imp 7277 7286
all 7287
imp 7288 89
all 7289
imp 204 424
imp 300 7291
all 7292
* 6 568
s 7294
* 7295 1
* 4523 17
s 7297
= 7296 7298
imp 7299 89
all 7300
imp 7301 89
imp 479 7302
all 7303
imp 7304 89
all 7305
imp 7306 89
imp 7293 7307
imp 415 7308
spec 498 17 1532
spec 7309 5 7310
mp 549 7311 1532
mp 556 7312 1532
+ 5941 112
= 5 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 6527 7319
imp 7320 89
imp 755 5575
imp 739 7322
all 7323
all 7324
imp 7325 89
imp 7321 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
s 6666
* 483 420
+ 7333 17
* 7332 7334
+ 420 7335
= 7336 518
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 516 7341
imp 7342 89
* 5967 112
s 7344
* 5966 575
+ 7346 127
* 7345 7347
+ 575 7348
= 7349 577
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 574 7354
imp 7355 89
imp 584 7356
imp 567 7357
all 7358
all 7359
imp 7360 89
imp 7343 7361
imp 7362 89
s 373
* 237 127
+ 7365 5
* 7364 7366
+ 127 7367
spec 7329 7368 1532
= 25 483
imp 7370 89
all 7371
imp 7372 89
imp 121 4754
spec 175 5 1532
spec 7374 237 7375
= 128 483
imp 7377 89
all 7378
imp 7379 89
= 25 127
imp 7381 89
all 7382
imp 7383 89
= 113 420
imp 7385 89
all 7386
imp 7387 89
imp 5354 121
imp 7388 7389
= 128 17
imp 7391 89
all 7392
imp 7393 89
imp 108 691
imp 7394 7395
all 7396
spec 125 5 1532
spec 7397 112 7398
spec 7390 237 7399
mp 7384 7400 1532
+ 4422 1
= 7402 483
imp 7403 89
all 7404
imp 7405 89
= 128 4422
imp 7407 89
all 7408
imp 7409 89
* 51 420
= 5350 7411
imp 7412 89
all 7413
imp 7414 89
+ 7411 1
= 7416 5
imp 7417 89
all 7418
imp 7419 89
imp 7420 5354
imp 7415 7421
= 1011 17
imp 7423 89
all 7424
imp 7425 89
imp 108 5365
imp 7426 7427
all 7428
spec 125 112 1532
spec 7429 4018 7430
spec 7422 237 7431
= 112 4018
imp 3319 5354
spec 110 112 1532
spec 7434 4018 7435
= 1 4422
spec 56 112 1532
refl 4018
law 7439
subst 7437 4018 112 7438 7440
mp 7433 7436 7441
mp 7410 7432 7442
= 128 127
imp 7444 89
all 7445
imp 7446 89
= 7416 624
imp 7448 89
all 7449
imp 7450 89
imp 5354 7451
imp 3468 7452
= 287 619
imp 7454 89
all 7455
imp 7456 89
+ 1546 1
= 7458 933
imp 7459 89
all 7460
imp 7461 89
imp 108 7462
imp 7457 7463
all 7464
= 7458 148
imp 7466 89
all 7467
imp 7468 89
imp 108 7469
imp 549 7470
all 7471
all 7472
spec 157 51 1532
spec 7473 168 7474
spec 7465 112 7475
spec 7453 112 7476
mp 3464 7477 3477
spec 92 112 1532
mp 7447 7478 7479
mp 7406 7443 7480
mp 7380 7401 7481
mp 7373 7376 7482
mp 516 1532 7483
* 1 7366
+ 7485 127
* 7486 238
+ 7487 5
= 7368 7488
spec 7338 7486 1532
s 526
* 7491 7334
+ 420 7492
* 1 7334
+ 7494 420
* 7495 484
+ 7496 17
= 7493 7497
s 6528
* 5935 568
+ 7500 5
* 7499 7501
+ 568 7502
* 1 7501
+ 7504 568
* 7505 5936
+ 7506 5
= 7503 7507
all 7508
s 6551
* 5966 17
+ 7511 5
* 7510 7512
+ 17 7513
* 1 7512
+ 7515 17
* 7516 5967
+ 7517 5
= 7514 7518
all 7519
all 7520
spec 511 237 1532
spec 7521 127 7522
spec 7509 5 7523
spec 7498 1 7524
mp 7489 7490 7525
intro 7526
mp 7340 7484 7527
intro 7528
mp 7343 1532 7529
= 6606 7348
imp 7531 89
all 7532
imp 7533 89
* 5087 1
= 7535 5
imp 7536 89
all 7537
imp 7538 89
+ 746 5
= 7540 5124
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 5123 7545
imp 7546 89
imp 7539 7547
imp 5131 7548
+ 7500 112
* 7282 7550
= 169 5133
imp 7552 89
all 7553
imp 7554 89
+ 5138 17
= 779 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
* 5133 1
= 7564 5
imp 7565 89
all 7566
imp 7567 89
+ 779 5
= 7569 7556
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7555 7574
imp 7575 89
imp 7568 7576
imp 7563 7577
all 7578
= 169 5703
imp 7580 89
all 7581
imp 7582 89
+ 5708 17
= 1017 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
* 5703 1
= 7592 5
imp 7593 89
all 7594
imp 7595 89
+ 1017 5
= 7597 7584
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7583 7602
imp 7603 89
imp 7596 7604
imp 7591 7605
all 7606
all 7607
= 1160 518
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 516 7613
imp 7614 89
+ 1160 5
= 7616 518
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 516 7621
imp 7622 89
imp 530 7623
imp 7615 7624
all 7625
all 7626
all 7627
spec 544 568 1532
spec 7628 420 7629
spec 7608 5 7630
spec 7579 1 7631
spec 7549 7551 7632
mp 584 7633 1532
= 6606 7345
imp 7635 89
all 7636
imp 7637 89
* 829 575
s 7639
* 7640 127
s 7641
= 7535 7642
imp 7643 89
all 7644
imp 7645 89
* 7642 5
= 7535 7647
imp 7648 89
all 7649
imp 7650 89
imp 7646 7651
= 7564 17
imp 7653 89
all 7654
imp 7655 89
= 7564 69
imp 7657 89
all 7658
imp 7659 89
imp 7656 7660
all 7661
spec 320 7279 1532
spec 7662 7282 7663
spec 7652 7550 7664
= 7 568
imp 7666 89
all 7667
imp 7668 89
* 6 575
s 7670
* 7671 1
= 7672 7642
imp 7673 89
all 7674
imp 7675 89
imp 7669 7676
spec 7677 5 1532
mp 567 7678 1532
mp 7638 7665 7679
mp 7534 7634 7680
intro 7681
intro 7682
gen 7683
gen 7684
mp 7360 7530 7685
intro 7686
mp 7363 7369 7687
intro 7688
mp 7331 1532 7689
intro 7690
gen 7691
mp 7290 7313 7692
intro 7693
dne 7694
intro 7695
intro 7696
intro 7697
gen 7698
gen 7699
gen 7700
gen 7701
mp 608 7273 7702
intro 7703
mp 516 1532 1532
intro 7705
intro 7706
mp 524 1532 7707
intro 7708
dne 7709
mp 516 1532 7710
mp 522 1532 1532
intro 7712
intro 7713
mp 524 1532 7714
intro 7715
dne 7716
+ 568 17
= 7718 7314
imp 7719 89
all 7720
imp 7721 89
= 6528 17
imp 7723 89
all 7724
+ 575 112
+ 5972 127
= 7726 7727
imp 7728 89
all 7729
imp 7730 89
* 8 5936
+ 7732 112
= 7718 7733
spec 7729 8 1532
* 18 5967
+ 7736 127
= 5629 7737
* 5 5936
+ 7739 112
subst 2631 568 7740 1532 2740
* 17 5967
+ 7742 127
+ 7743 1
= 7744 7737
* 5967 5
= 1 7746
refl 6528
law 7748
subst 7747 6528 17 1532 7749
subst 1708 17 6528 7750 1710
+ 7743 7746
= 7752 1
* 127 420
* 1 7754
* 5 7754
* 5 420
+ 7757 112
+ 7756 7758
+ 5 7759
+ 2742 7760
+ 7755 7761
+ 1 7762
= 1 7737
= 7737 1
+ 7756 7757
+ 5 7766
+ 2742 7767
+ 7755 7768
+ 1 7769
+ 7770 112
* 420 568
* 5 7772
* 5 568
* 17 7772
* 17 568
+ 7775 7776
+ 17 7777
+ 7774 7778
+ 7773 7779
+ 5 7780
+ 7781 127
= 7782 1
+ 7769 112
+ 1 7784
+ 7780 127
+ 5 7786
= 7787 8
= 7786 1
+ 7768 112
+ 7755 7790
+ 7779 127
+ 7773 7792
+ 7773 1
= 7793 7794
= 7792 1
+ 7767 112
+ 2742 7797
+ 7778 127
+ 7774 7799
+ 7774 1
= 7800 7801
= 7799 1
+ 7766 112
+ 5 7804
+ 7777 127
+ 17 7806
= 7807 25
+ 7777 1
+ 7776 1
+ 7775 7810
= 7809 7811
* 568 575
* 112 7813
+ 7814 5
+ 7815 1
+ 7814 8
= 7816 7817
all 7818
spec 23 7756 1532
spec 7819 7757 7820
spec 7812 112 7821
refl 7805
law 7823
subst 7808 7804 7759 7822 7824
+ 7778 1
+ 17 7809
= 7826 7827
+ 112 8
= 159 7829
all 7830
spec 23 5 1532
spec 7831 7766 7832
spec 7828 112 7833
subst 7803 7805 7760 7825 7834
refl 7798
law 7836
subst 7802 7797 7760 7835 7837
+ 7779 1
+ 7774 7826
= 7839 7840
* 17 575
+ 7842 5
+ 7843 1
+ 7842 8
= 7844 7845
all 7846
spec 23 2742 1532
spec 7847 7767 7848
spec 7841 112 7849
subst 7796 7798 7761 7838 7850
refl 7791
law 7852
subst 7795 7790 7761 7851 7853
+ 7780 1
+ 7773 7839
= 7855 7856
* 17 7813
+ 7858 5
+ 7859 1
+ 7858 8
= 7860 7861
all 7862
spec 23 7755 1532
spec 7863 7768 7864
spec 7857 112 7865
subst 7789 7791 7762 7854 7866
refl 7785
law 7868
subst 7788 7784 7762 7867 7869
+ 7781 1
+ 5 7855
= 7871 7872
spec 23 1 1532
spec 22 7769 7874
spec 7873 112 7875
subst 7783 7785 7763 7870 7876
= 7737 2948
= 7736 1
+ 7754 420
+ 51 7880
* 13 7881
+ 5 17
+ 7772 568
+ 51 7884
* 7883 7885
= 7886 1
+ 7755 2742
+ 1 7888
+ 7889 7767
+ 7773 7774
+ 5 7891
+ 7892 7778
= 7893 1
+ 7888 7767
+ 1 7895
+ 7891 7778
+ 5 7897
= 7898 8
+ 7891 1
+ 7773 7801
= 7900 7901
spec 7863 2742 7864
spec 7902 7767 7903
refl 7896
law 7905
subst 7899 7895 7769 7904 7906
+ 7892 1
+ 5 7900
= 7908 7909
spec 22 7888 7874
spec 7910 7767 7911
subst 7894 7896 7770 7907 7912
* 1 7881
* 5 7881
+ 7914 7915
* 5 7885
* 17 7885
+ 7917 7918
= 7919 1
+ 7889 7915
+ 7892 7918
= 7922 7908
= 7918 1
* 5 51
* 5 7880
+ 7925 7926
* 17 51
* 17 7884
+ 7928 7929
= 7930 1
+ 5 7926
+ 17 7929
= 7933 25
+ 7772 1
* 17 7935
+ 7775 70
= 7936 7937
* 112 8
+ 148 309
= 7939 7940
all 7941
spec 74 5 1532
spec 7942 7754 7943
spec 7938 420 7944
refl 7932
law 7946
subst 7934 7926 7766 7945 7947
+ 1 7929
= 7930 7949
spec 53 5 1532
refl 7927
law 7952
subst 7950 7925 5 7951 7953
subst 7931 7932 7767 7948 7954
* 17 287
+ 7928 70
= 7956 7957
spec 7942 51 7943
spec 7958 7880 7959
subst 7924 7927 7767 7955 7960
refl 7921
law 7962
subst 7923 7915 7767 7961 7963
+ 1 7918
= 7919 7965
= 7917 1
* 1 7880
+ 52 7968
* 5 7884
+ 7925 7970
= 7971 1
+ 1 7968
+ 5 7970
= 7974 8
* 5 7935
+ 7773 59
= 7976 7977
spec 74 1 1532
spec 73 7754 7979
spec 7978 420 7980
refl 7973
law 7982
subst 7975 7968 7888 7981 7983
+ 1 7970
= 7971 7985
spec 53 1 1532
refl 7969
law 7988
subst 7986 52 1 7987 7989
subst 7972 7973 7889 7984 7990
* 5 287
+ 7925 59
= 7992 7993
spec 73 51 7979
spec 7994 7880 7995
subst 7967 7969 7889 7991 7996
refl 7916
law 7998
subst 7966 7914 7889 7997 7999
subst 7920 7921 7890 7964 8000
* 7883 1
+ 59 70
= 8002 8003
spec 80 1 1532
spec 79 5 8005
spec 8004 7881 8006
subst 7887 7916 7890 8001 8007
subst 7887 7890 7770 7913 8008
* 13 5936
* 7883 5967
= 8011 8002
= 5967 1
+ 7880 51
+ 7884 51
= 8015 1
+ 51 420
+ 7754 8017
+ 7772 287
+ 51 7935
= 8019 8020
+ 7813 8
+ 7813 1
+ 5 8023
= 8022 8024
all 8025
spec 34 7754 1532
spec 8026 51 8027
spec 8021 420 8028
+ 420 51
+ 7754 8030
+ 568 51
+ 7772 8032
= 8033 7935
+ 1 568
= 1011 8035
spec 15 420 1532
spec 8036 51 8037
refl 8031
law 8039
subst 8034 8030 8017 8038 8040
+ 7884 1
+ 7772 1011
= 8042 8043
+ 7813 5
+ 8045 1
= 8046 8022
all 8047
spec 23 7754 1532
spec 8048 420 8049
spec 8044 51 8050
subst 8016 8031 8018 8041 8051
subst 8016 8018 7881 8029 8052
s 7880
= 1 8015
+ 7880 0
s 8056
+ 7884 0
s 8058
= 8059 193
add0 7880
law 8061
refl 8057
law 8063
subst 8060 8056 7880 8062 8064
addS 7880 0
law 8066
subst 8016 8057 8054 8065 8067
refl 8014
law 8069
subst 8055 8014 8054 8068 8070
= 5967 193
= 5966 1
+ 51 127
* 8074 420
* 8017 568
= 8076 1
+ 420 7754
spec 8036 7754 8037
+ 7411 7754
* 51 568
+ 8081 7772
+ 1 7772
= 8082 8083
spec 56 420 1532
refl 8080
law 8086
subst 8084 7411 420 8085 8087
* 8017 1
* 420 1
+ 55 8090
= 8089 8091
spec 1569 127 1570
spec 8092 420 8093
subst 8077 8080 8078 8088 8094
subst 8077 8078 7880 8079 8095
* 1 568
= 5966 8097
= 619 1
+ 127 51
= 5350 2953
spec 15 127 1532
spec 8101 51 8102
= 1 8030
= 8030 1
+ 127 0
s 8106
+ 420 0
s 8108
= 8109 193
add0 127
law 8111
refl 8107
law 8113
subst 8110 8106 127 8112 8114
addS 127 0
law 8116
subst 8105 8107 617 8115 8117
refl 8100
law 8119
subst 8104 8100 617 8118 8120
subst 8099 8100 8074 8103 8121
refl 5935
law 8123
subst 8098 617 8074 8122 8124
subst 8073 8075 7880 8096 8125
refl 5936
law 8127
subst 8072 5935 7880 8126 8128
subst 8013 8054 8014 8071 8129
subst 8013 8014 7881 8053 8130
refl 8010
law 8132
subst 8012 5936 7881 8131 8133
= 7736 5972
spec 7255 1 7256
refl 7732
law 8137
subst 8135 8 13 8136 8138
subst 7879 8010 7882 8134 8139
subst 7879 7882 7770 8009 8140
refl 7733
law 8142
subst 7878 7732 7770 8141 8143
subst 7765 7771 7763 7877 8144
subst 7764 7733 7763 8145 8143
+ 7760 7889
+ 7776 127
+ 7775 8148
+ 17 8149
+ 8150 7892
= 8151 1
+ 2742 7759
+ 7755 8153
+ 1 8154
+ 5 8155
+ 7774 8149
+ 7773 8157
+ 5 8158
+ 17 8159
= 8160 1
+ 5 8154
+ 1 8162
+ 17 8158
+ 5 8164
= 8165 8
= 8164 1
+ 5 8153
+ 7755 8168
+ 17 8157
+ 7773 8170
= 8171 7794
+ 17 7801
+ 7774 25
= 8173 8174
+ 5 113
= 7829 8176
all 8177
spec 34 5 1532
spec 8178 2742 8179
spec 8175 7759 8180
refl 8169
law 8182
subst 8172 8168 7761 8181 8183
+ 17 7794
+ 7773 25
= 8185 8186
spec 8178 7755 8179
spec 8187 8153 8188
subst 8167 8169 7762 8184 8189
refl 8163
law 8191
subst 8166 8162 7762 8190 8192
spec 8178 1 8179
spec 32 8154 8194
subst 8161 8163 7763 8193 8195
+ 7759 7889
+ 5 8197
+ 8149 7892
+ 17 8199
= 8200 25
= 8199 1
+ 2742 7758
+ 7755 8203
+ 1 8204
+ 7756 8205
+ 7774 8148
+ 7773 8207
+ 5 8208
+ 7775 8209
= 8210 1
+ 7756 8204
+ 1 8212
+ 7775 8208
+ 5 8214
= 8215 8
= 8214 1
+ 7756 8203
+ 7755 8218
+ 7775 8207
+ 7773 8220
= 8221 7794
+ 7775 7801
+ 7775 1
+ 7774 8224
= 8223 8225
+ 7814 1
+ 5 8227
= 7817 8228
all 8229
spec 34 7756 1532
spec 8230 2742 8231
spec 8226 7758 8232
refl 8219
law 8234
subst 8222 8218 8153 8233 8235
+ 7775 7794
+ 7773 8224
= 8237 8238
spec 8230 7755 8231
spec 8239 8203 8240
subst 8217 8219 8154 8236 8241
refl 8213
law 8243
subst 8216 8212 8154 8242 8244
+ 7775 8
+ 5 8224
= 8246 8247
spec 8230 1 8231
spec 8248 8204 8249
subst 8211 8213 8155 8245 8250
+ 7758 7889
+ 7756 8252
+ 8148 7892
+ 7775 8254
= 8255 8224
= 8254 1
+ 2742 112
+ 7755 8258
+ 1 8259
+ 7757 8260
+ 7774 127
+ 7773 8262
+ 5 8263
+ 7776 8264
= 8265 1
+ 7757 8259
+ 1 8267
+ 7776 8263
+ 5 8269
= 8270 8
= 8269 1
+ 7757 8258
+ 7755 8273
+ 7776 8262
+ 7773 8275
= 8276 7794
+ 7776 7801
+ 7774 7810
= 8278 8279
* 112 575
+ 8281 8
+ 8281 1
+ 5 8283
= 8282 8284
all 8285
spec 34 7757 1532
spec 8286 2742 8287
spec 8280 112 8288
refl 8274
law 8290
subst 8277 8273 8203 8289 8291
+ 7776 7794
+ 7773 7810
= 8293 8294
spec 8286 7755 8287
spec 8295 8258 8296
subst 8272 8274 8204 8292 8297
refl 8268
law 8299
subst 8271 8267 8204 8298 8300
+ 7776 8
+ 5 7810
= 8302 8303
spec 8286 1 8287
spec 8304 8259 8305
subst 8266 8268 8205 8301 8306
+ 112 7889
+ 7757 8308
+ 127 7892
+ 7776 8310
= 8311 7810
= 8310 1
+ 112 7888
+ 1 8314
+ 127 7891
+ 5 8316
= 8317 8
= 8316 1
+ 112 2742
+ 7755 8320
+ 127 7774
+ 7773 8322
= 8323 7794
= 128 2948
spec 15 112 1532
spec 8325 2742 8326
refl 8321
law 8328
subst 8324 8320 8258 8327 8329
+ 127 7794
+ 7773 128
= 8331 8332
+ 420 8
+ 5 5350
= 8334 8335
all 8336
spec 34 112 1532
spec 8337 7755 8338
spec 8333 2742 8339
subst 8319 8321 8259 8330 8340
refl 8315
law 8342
subst 8318 8314 8259 8341 8343
+ 127 8
+ 5 128
= 8345 8346
spec 8337 1 8338
spec 8347 7888 8348
subst 8313 8315 8260 8344 8349
refl 8309
law 8351
subst 8312 8308 8260 8350 8352
+ 8148 1
+ 7776 128
= 8354 8355
+ 8281 5
+ 8357 1
= 8358 8282
all 8359
spec 23 7757 1532
spec 8360 112 8361
spec 8356 7889 8362
subst 8257 8309 8261 8353 8363
subst 8257 8261 8205 8307 8364
refl 8253
law 8366
subst 8256 8252 8205 8365 8367
+ 8149 1
+ 7775 8354
= 8369 8370
spec 7819 7758 7820
spec 8371 7889 8372
subst 8202 8253 8206 8368 8373
subst 8202 8206 8155 8251 8374
refl 8198
law 8376
subst 8201 8197 8155 8375 8377
+ 8150 1
+ 17 8369
= 8379 8380
spec 7831 7759 7832
spec 8381 7889 8382
subst 8152 8198 8156 8378 8383
subst 8152 8156 7763 8196 8384
+ 7760 6528
+ 8150 7746
= 8387 8379
= 7746 1
* 7881 1
* 7885 5
= 8391 1
* 7880 1
+ 55 8393
* 7884 5
+ 218 8395
= 8396 1
+ 1 8393
+ 5 8395
= 8399 8
= 8395 1
* 7754 1
+ 8402 8090
* 7772 5
* 568 5
+ 8404 8405
= 8406 1
+ 7755 8090
+ 7773 8405
= 8409 7794
* 568 1
= 8411 8097
spec 66 420 1532
spec 8412 1 8413
refl 8408
law 8415
subst 8410 8090 2742 8414 8416
+ 1 8405
= 8406 8418
= 8404 1
* 127 2742
* 420 7774
= 8422 1
* 1 127
* 8424 420
* 7757 1
* 5 8090
= 8426 8427
spec 86 1 1532
spec 85 127 8429
spec 8428 420 8430
* 127 1
* 8432 420
* 420 5
* 8434 568
= 8435 8097
= 8090 2742
spec 66 127 1532
spec 8437 1 8438
refl 8433
law 8440
subst 8436 8432 8424 8439 8441
= 1 8435
* 8434 1
* 420 59
= 8444 8445
* 8405 1
* 568 59
= 8447 8448
all 8449
spec 86 127 1532
spec 8450 1 8451
spec 8446 420 8452
subst 8443 8433 8421 8453 8441
subst 8423 8433 8425 8442 8454
subst 8423 8425 7755 8431 8455
* 127 8090
* 420 8405
= 8458 8090
refl 8457
law 8460
subst 8459 8090 2742 8414 8461
* 7772 1
* 420 8411
= 8463 8464
spec 8450 420 8451
spec 8465 1 8466
subst 8420 8457 8421 8462 8467
subst 8420 8421 7755 8456 8468
refl 8403
law 8470
subst 8419 8402 7755 8469 8471
subst 8407 8408 7888 8417 8472
* 7884 1
+ 8463 8411
= 8474 8475
* 8045 1
* 7813 1
+ 8478 59
= 8477 8479
all 8480
spec 80 7754 1532
spec 8481 420 8482
spec 8476 1 8483
subst 8401 8403 7888 8473 8484
refl 8398
law 8486
subst 8400 8393 7888 8485 8487
+ 1 8395
= 8396 8489
spec 56 1 1532
refl 8394
law 8492
subst 8490 55 1 8491 8493
subst 8397 8398 7889 8488 8494
* 7885 1
+ 55 8474
= 8496 8497
spec 1569 7880 1570
spec 8498 1 8499
subst 8392 8394 7889 8495 8500
= 7746 64
subst 8502 5936 7881 8131 7749
subst 8389 8390 7889 8501 8503
refl 8386
law 8505
subst 8388 6528 7889 8504 8506
+ 1 7746
= 7752 8508
= 7743 1
= 7743 2948
= 7742 1
= 7742 70
refl 7739
law 8514
subst 8513 5936 7881 8131 8515
subst 8512 7915 7767 7961 8516
refl 7740
law 8518
subst 8511 7739 7767 8517 8519
subst 8510 7797 7760 7835 8520
+ 7740 6528
refl 8522
law 8523
subst 8509 7740 7760 8521 8524
subst 7753 8386 8147 8507 8525
subst 7753 8147 7763 8385 8526
subst 7753 7763 7733 8146 8527
subst 7745 6528 17 7751 8528
subst 7738 7740 568 7741 8529
mp 7734 7735 8530
intro 8531
mp 7731 1532 8532
intro 8533
gen 8534
mp 7725 1532 8535
intro 8536
dne 8537
mp 7722 1532 8538
intro 8539
gen 8540
mp 521 7717 8541
intro 8542
dne 8543
mp 535 7711 8544
intro 8545
intro 8546
intro 8547
gen 8548
gen 8549
gen 8550
gen 8551
gen 8552
mp 545 7704 8553
intro 8554
+ 2622 17
* 722 8556
+ 112 8557
= 8558 1
* 5 112
* 1 8560
* 17 112
* 1 8562
* 112 112
* 17 8564
* 1 8565
+ 17 8562
+ 5 8567
+ 8566 8568
+ 8563 8569
+ 8561 8570
+ 64 8571
* 5 8556
+ 8573 112
* 8574 617
+ 8575 17
= 1 8576
= 8576 1
+ 8566 8567
+ 8563 8579
+ 8561 8580
+ 64 8581
+ 8582 5
* 5 17
* 17 127
* 5 8585
* 112 127
* 5 8587
* 127 127
* 112 8589
* 5 8590
+ 112 8587
+ 8591 8592
+ 8588 8593
+ 8586 8594
+ 8584 8595
+ 8596 17
= 8597 1
+ 8581 5
+ 64 8599
+ 8595 17
+ 8584 8601
+ 8584 1
= 8602 8603
= 8601 1
+ 8580 5
+ 8561 8606
+ 8594 17
+ 8586 8608
+ 8586 1
= 8609 8610
= 8608 1
+ 8579 5
+ 8563 8613
+ 8593 17
+ 8588 8615
+ 8588 1
= 8616 8617
= 8615 1
+ 8567 5
+ 8566 8620
+ 8592 17
+ 8591 8622
+ 8591 1
= 8623 8624
= 8622 1
+ 5 8562
+ 17 8627
+ 112 25
+ 17 113
= 8629 8630
all 8347
spec 34 17 1532
spec 8632 5 8633
spec 8631 8562 8634
+ 8562 5
+ 17 8636
+ 8587 17
+ 112 8638
= 8639 113
+ 8587 1
+ 1 8587
= 8641 8642
spec 15 8562 1532
spec 8643 5 8644
refl 8637
law 8646
subst 8640 8636 8627 8645 8647
+ 8592 1
+ 112 8641
= 8649 8650
+ 5433 1
= 8652 8345
all 8653
spec 23 17 1532
spec 8654 8562 8655
spec 8651 5 8656
subst 8626 8637 8628 8648 8657
subst 8626 8628 8568 8635 8658
refl 8621
law 8660
subst 8625 8620 8568 8659 8661
+ 8593 1
+ 8591 8649
= 8663 8664
* 420 420
* 127 8666
* 17 8667
+ 8668 5
+ 8669 1
+ 8668 8
= 8670 8671
all 8672
spec 23 8566 1532
spec 8673 8567 8674
spec 8665 5 8675
subst 8619 8621 8569 8662 8676
refl 8614
law 8678
subst 8618 8613 8569 8677 8679
+ 8594 1
+ 8588 8663
= 8681 8682
* 17 7754
+ 8684 5
+ 8685 1
+ 8684 8
= 8686 8687
all 8688
spec 23 8563 1532
spec 8689 8579 8690
spec 8683 5 8691
subst 8612 8614 8570 8680 8692
refl 8607
law 8694
subst 8611 8606 8570 8693 8695
+ 8595 1
+ 8586 8681
= 8697 8698
* 112 420
* 17 8700
+ 8701 5
+ 8702 1
+ 8701 8
= 8703 8704
all 8705
spec 23 8561 1532
spec 8706 8580 8707
spec 8699 5 8708
subst 8605 8607 8571 8696 8709
refl 8600
law 8711
subst 8604 8599 8571 8710 8712
+ 8596 1
+ 8584 8697
= 8714 8715
+ 8636 1
+ 8562 8
= 8717 8718
all 8719
spec 23 64 1532
spec 8720 8581 8721
spec 8716 5 8722
subst 8598 8600 8572 8713 8723
= 8576 42
= 8575 1
+ 8563 17
+ 64 8727
+ 51 112
* 8728 8729
+ 8588 112
+ 8584 8731
* 8732 8074
= 8733 1
+ 64 8561
+ 8735 8580
+ 8584 8586
+ 8737 1
+ 8584 8610
= 8738 8739
spec 8720 8561 8721
spec 8740 8580 8741
* 64 8729
* 8727 8729
+ 8743 8744
* 8584 8074
* 8731 8074
+ 8746 8747
= 8748 1
+ 8735 8744
+ 8737 8747
= 8751 8738
= 8747 1
+ 8563 8566
+ 8754 8567
+ 8588 8591
+ 8756 1
+ 8588 8624
= 8757 8758
spec 8689 8566 8690
spec 8759 8567 8760
* 8563 8729
* 17 8729
+ 8762 8763
* 8588 8074
* 112 8074
+ 8765 8766
= 8767 1
+ 8754 8763
+ 8756 8766
= 8770 8757
= 8766 1
+ 7928 8562
* 112 51
+ 8774 8587
= 8775 8642
spec 53 17 1532
refl 8773
law 8778
subst 8776 7928 17 8777 8779
* 112 287
+ 8774 309
= 8781 8782
* 127 8
* 127 5
+ 8785 8432
= 8784 8786
all 8787
spec 74 17 1532
spec 8788 51 8789
spec 8783 112 8790
subst 8772 8773 8567 8780 8791
refl 8769
law 8793
subst 8771 8763 8567 8792 8794
+ 1 8766
= 8767 8796
= 8765 1
* 8563 51
* 8563 112
+ 8799 8800
* 8588 51
* 8588 127
+ 8802 8803
= 8804 1
+ 8563 8800
+ 8588 8803
= 8807 8617
= 8803 1
* 8562 112
* 1 8810
* 8587 127
* 5 8812
= 8813 59
* 8587 1
* 112 8432
= 8815 8816
* 8785 1
* 127 59
= 8818 8819
all 8820
spec 86 17 1532
spec 8821 112 8822
spec 8817 112 8823
refl 8811
law 8825
subst 8814 8810 8565 8824 8826
* 8588 1
* 5 8815
= 8828 8829
spec 85 8562 8429
spec 8830 112 8831
subst 8809 8811 8566 8827 8832
refl 8806
law 8834
subst 8808 8800 8566 8833 8835
+ 1 8803
= 8804 8837
spec 53 8563 1532
refl 8801
law 8840
subst 8838 8799 8563 8839 8841
subst 8805 8806 8754 8836 8842
* 8588 287
+ 8802 8828
= 8844 8845
* 8684 8
* 8684 5
* 8684 1
+ 8848 8849
= 8847 8850
all 8851
spec 74 8563 1532
spec 8852 51 8853
spec 8846 112 8854
subst 8798 8801 8754 8843 8855
refl 8764
law 8857
subst 8797 8762 8754 8856 8858
subst 8768 8769 8755 8795 8859
* 8731 1
+ 8828 309
= 8861 8862
* 8685 1
+ 8849 59
= 8864 8865
all 8866
spec 80 8563 1532
spec 8867 17 8868
spec 8863 8729 8869
subst 8753 8764 8755 8860 8870
subst 8753 8755 8580 8761 8871
refl 8750
law 8873
subst 8752 8744 8580 8872 8874
+ 1 8747
= 8748 8876
= 8746 1
* 64 51
* 64 112
+ 8879 8880
* 8584 51
* 8584 127
+ 8882 8883
= 8884 1
+ 64 8880
+ 8584 8883
= 8887 8603
* 8584 1
* 5 70
= 8889 8890
spec 85 5 8429
spec 8891 112 8892
refl 8886
law 8894
subst 8888 8880 8561 8893 8895
+ 1 8883
= 8884 8897
spec 53 64 1532
refl 8881
law 8900
subst 8898 8879 64 8899 8901
subst 8885 8886 8735 8896 8902
* 8584 287
+ 8882 8889
= 8904 8905
* 8562 8
* 8562 5
* 8562 1
+ 8908 8909
= 8907 8910
all 8911
spec 74 64 1532
spec 8912 51 8913
spec 8906 112 8914
subst 8878 8881 8735 8903 8915
refl 8745
law 8917
subst 8877 8743 8735 8916 8918
subst 8749 8750 8736 8875 8919
* 8732 1
+ 8889 8861
= 8921 8922
* 8636 1
+ 8909 59
= 8924 8925
all 8926
spec 80 64 1532
spec 8927 8727 8928
spec 8923 8729 8929
subst 8734 8745 8736 8920 8930
subst 8734 8736 8582 8742 8931
* 8728 354
* 8732 617
= 8934 8921
= 617 1
+ 112 51
spec 8325 51 8326
= 1 8100
= 8100 1
+ 112 0
s 8941
= 8107 193
add0 112
law 8944
refl 8942
law 8946
subst 8943 8941 112 8945 8947
addS 112 0
law 8949
subst 8940 8942 354 8948 8950
refl 8937
law 8952
subst 8939 8937 354 8951 8953
subst 8936 8937 8729 8938 8954
refl 8933
law 8956
subst 8935 354 8729 8955 8957
* 1 617
= 8575 8959
= 8574 1
+ 64 8563
+ 8962 17
+ 8584 8588
+ 8964 1
+ 8584 8617
= 8965 8966
spec 8720 8563 8721
spec 8967 17 8968
= 8574 5629
= 8573 1
* 1 8627
* 5 25
+ 8584 59
= 8973 8974
spec 73 5 7979
spec 8975 8562 8976
= 8573 59
= 8556 1
= 8556 42
= 8432 8424
spec 66 112 1532
spec 8981 17 8982
refl 501
law 8984
subst 8980 404 8562 8983 8985
subst 8979 8636 8627 8645 8986
refl 504
law 8988
subst 8978 501 8627 8987 8989
subst 8971 8972 8962 8977 8990
refl 505
law 8992
subst 8970 504 8962 8991 8993
subst 8961 8963 8728 8969 8994
refl 506
law 8996
subst 8960 505 8728 8995 8997
subst 8726 8933 8730 8958 8998
subst 8726 8730 8582 8932 8999
refl 507
law 9001
subst 8725 506 8582 9000 9002
subst 8578 8583 8572 8724 9003
subst 8577 507 8572 9004 9002
+ 8566 8627
+ 8563 9006
+ 8561 9007
+ 64 9008
+ 17 9009
+ 17 8587
+ 8591 9011
+ 8588 9012
+ 8586 9013
+ 8584 9014
+ 112 9015
= 9016 1
+ 17 9008
+ 64 9018
+ 112 9014
+ 8584 9020
= 9021 8603
= 9020 1
+ 17 9007
+ 8561 9024
+ 112 9013
+ 8586 9026
= 9027 8610
= 9026 1
+ 17 9006
+ 8563 9030
+ 112 9012
+ 8588 9032
= 9033 8617
= 9032 1
+ 8566 8628
+ 112 9011
+ 8591 9037
= 9038 8624
refl 9036
law 9040
subst 9039 8628 8568 8635 9041
+ 112 8624
+ 8591 113
= 9043 9044
spec 8632 8566 8633
spec 9045 8627 9046
subst 9035 9036 8569 9042 9047
refl 9031
law 9049
subst 9034 9030 8569 9048 9050
+ 112 8617
+ 8588 113
= 9052 9053
spec 8632 8563 8633
spec 9054 9006 9055
subst 9029 9031 8570 9051 9056
refl 9025
law 9058
subst 9028 9024 8570 9057 9059
+ 112 8610
+ 8586 113
= 9061 9062
spec 8632 8561 8633
spec 9063 9007 9064
subst 9023 9025 8571 9060 9065
refl 9019
law 9067
subst 9022 9018 8571 9066 9068
+ 112 8603
+ 8584 113
= 9070 9071
spec 8632 64 8633
spec 9072 9008 9073
subst 9017 9019 8572 9069 9074
= 8558 113
= 8557 1
* 1 112
+ 1 9078
+ 51 9079
* 9080 8627
* 5 127
+ 5 9082
+ 51 9083
* 9084 9011
= 9085 1
+ 8561 8754
+ 64 9087
+ 8627 9088
+ 8586 8756
+ 8584 9090
+ 9011 9091
= 9092 1
+ 8566 8562
+ 8563 9094
+ 8561 9095
+ 64 9096
+ 5 9097
+ 8591 8587
+ 8588 9099
+ 8586 9100
+ 8584 9101
+ 17 9102
= 9103 1
+ 5 9096
+ 64 9105
+ 17 9101
+ 8584 9107
= 9108 8603
= 9107 1
+ 5 9095
+ 8561 9111
+ 17 9100
+ 8586 9113
= 9114 8610
= 9113 1
+ 5 9094
+ 8563 9117
+ 17 9099
+ 8588 9119
= 9120 8617
+ 17 8624
+ 8591 25
= 9122 9123
spec 8178 8566 8179
spec 9124 8562 9125
refl 9118
law 9127
subst 9121 9117 9006 9126 9128
+ 17 8617
+ 8588 25
= 9130 9131
spec 8178 8563 8179
spec 9132 9094 9133
subst 9116 9118 9007 9129 9134
refl 9112
law 9136
subst 9115 9111 9007 9135 9137
+ 17 8610
+ 8586 25
= 9139 9140
spec 8178 8561 8179
spec 9141 9095 9142
subst 9110 9112 9008 9138 9143
refl 9106
law 9145
subst 9109 9105 9008 9144 9146
+ 17 8603
+ 8584 25
= 9148 9149
spec 8178 64 8179
spec 9150 9096 9151
subst 9104 9106 9009 9147 9152
+ 8562 9088
+ 5 9154
+ 8587 9091
+ 17 9156
= 9157 25
= 9156 1
+ 8562 9087
+ 64 9160
+ 8587 9090
+ 8584 9162
= 9163 8603
= 9162 1
+ 8562 8754
+ 8561 9166
+ 8587 8756
+ 8586 9168
= 9169 8610
= 9168 1
+ 8562 8566
+ 8563 9172
+ 8587 8591
+ 8588 9174
= 9175 8617
spec 8643 8566 8644
refl 9173
law 9178
subst 9176 9172 9094 9177 9179
+ 8587 8617
+ 8588 8641
= 9181 9182
+ 7754 8
+ 7754 1
+ 5 9185
= 9184 9186
all 9187
spec 34 8562 1532
spec 9188 8563 9189
spec 9183 8566 9190
subst 9171 9173 9095 9180 9191
refl 9167
law 9193
subst 9170 9166 9095 9192 9194
+ 8587 8610
+ 8586 8641
= 9196 9197
spec 9188 8561 9189
spec 9198 8754 9199
subst 9165 9167 9096 9195 9200
refl 9161
law 9202
subst 9164 9160 9096 9201 9203
+ 8587 8603
+ 8584 8641
= 9205 9206
spec 9188 64 9189
spec 9207 9087 9208
subst 9159 9161 9097 9204 9209
refl 9155
law 9211
subst 9158 9154 9097 9210 9212
+ 9011 1
+ 17 8641
= 9214 9215
spec 7831 8562 7832
spec 9216 9088 9217
subst 9093 9155 9098 9213 9218
subst 9093 9098 9009 9153 9219
* 51 8627
* 9079 8627
+ 9221 9222
* 51 9011
* 9083 9011
+ 9224 9225
= 9226 1
+ 8627 9222
+ 9011 9225
= 9229 9214
= 9225 1
+ 8561 8566
+ 8962 9232
+ 8586 8591
+ 8964 9234
= 9235 1
+ 8563 9232
+ 64 9237
+ 8588 9234
+ 8584 9239
= 9240 8603
+ 8588 8610
+ 8586 8617
= 9242 9243
+ 8684 1
+ 5 9245
= 8687 9246
all 9247
spec 34 8563 1532
spec 9248 8561 9249
spec 9244 8566 9250
refl 9238
law 9252
subst 9241 9237 9087 9251 9253
spec 8967 9232 8968
subst 9236 9238 9088 9254 9255
* 9078 8627
+ 8972 9257
* 5 9011
* 9082 9011
+ 9259 9260
= 9261 1
+ 8962 9257
+ 8964 9260
= 9264 8965
= 9260 1
* 9078 5
* 9078 8562
+ 9267 9268
* 9082 17
* 9082 8587
+ 9270 9271
= 9272 1
+ 8561 9268
+ 8586 9271
= 9275 8610
= 9271 1
* 112 8562
* 1 9278
* 127 8587
* 5 9280
= 9281 59
= 9280 1
* 404 112
* 2622 127
= 9285 8424
refl 9284
law 9287
subst 9286 404 8562 8983 9288
= 1 9285
* 2622 1
* 127 309
= 9291 9292
all 8446
spec 86 112 1532
spec 9294 17 9295
spec 9293 112 9296
subst 9290 9284 9278 9297 9288
subst 9283 9284 8810 9289 9298
subst 9283 8810 8565 8824 9299
refl 9279
law 9301
subst 9282 9278 8565 9300 9302
* 9082 1
* 5 8432
= 9304 9305
spec 85 112 8429
spec 9306 8562 9307
subst 9277 9279 8566 9303 9308
refl 9274
law 9310
subst 9276 9268 8566 9309 9311
+ 1 9271
= 9272 9313
= 9270 1
* 1 148
* 5 146
= 9317 59
spec 8981 5 8982
refl 9316
law 9320
subst 9318 148 8560 9319 9321
spec 9306 5 9307
subst 9315 9316 8561 9322 9323
refl 9269
law 9325
subst 9314 9267 8561 9324 9326
subst 9273 9274 9232 9312 9327
* 9082 25
+ 9270 9304
= 9329 9330
* 17 420
* 9332 8
* 9332 5
* 9332 1
+ 9334 9335
= 9333 9336
all 9337
spec 74 9078 1532
spec 9338 5 9339
spec 9331 8562 9340
subst 9266 9269 9232 9328 9341
refl 9263
law 9343
subst 9265 9257 9232 9342 9344
+ 1 9260
= 9261 9346
refl 9258
law 9348
subst 9347 8972 8962 8977 9349
subst 9262 9263 9233 9345 9350
* 9083 1
+ 59 9304
= 9352 9353
spec 79 9078 8005
spec 9354 8627 9355
subst 9231 9258 9233 9351 9356
subst 9231 9233 9088 9256 9357
refl 9228
law 9359
subst 9230 9222 9088 9358 9360
+ 1 9225
= 9226 9362
= 9224 1
* 51 8562
+ 218 9365
* 51 8587
+ 1546 9367
= 9368 1
+ 5 9365
+ 17 9367
= 9371 25
spec 56 8562 1532
refl 9370
law 9374
subst 9372 9365 8562 9373 9375
+ 1 9367
= 9368 9377
refl 9366
law 9379
subst 9378 218 5 1552 9380
subst 9369 9370 8627 9376 9381
* 51 25
+ 1546 55
= 9383 9384
* 51 8
+ 218 55
= 9386 9387
all 9388
spec 74 51 1532
spec 9389 5 9390
spec 9385 8562 9391
subst 9364 9366 8627 9382 9392
refl 9223
law 9394
subst 9363 9221 8627 9393 9395
subst 9227 9228 9089 9361 9396
* 9084 1
+ 55 9352
= 9398 9399
spec 1569 9079 1570
spec 9400 8627 9401
subst 9086 9223 9089 9397 9402
subst 9086 9089 9009 9220 9403
* 9080 501
* 9084 8556
= 9406 9398
refl 9405
law 9408
subst 9407 501 8627 8987 9409
* 1 8556
= 8557 9411
= 722 1
+ 9079 51
+ 9083 51
= 9415 1
+ 51 9078
+ 1 9417
+ 5 287
+ 51 8
= 9419 9420
spec 34 1 1532
spec 33 51 9422
spec 9421 9078 9423
+ 9078 51
+ 1 9425
+ 9082 51
+ 5 9427
= 9428 8
+ 9082 1
+ 1 9082
= 9430 9431
spec 15 9078 1532
spec 9432 51 9433
refl 9426
law 9435
subst 9429 9425 9417 9434 9436
+ 9083 1
+ 5 9430
= 9438 9439
spec 22 9078 7874
spec 9440 51 9441
subst 9416 9426 9418 9437 9442
subst 9416 9418 9080 9424 9443
s 9079
= 1 9415
+ 9079 0
s 9447
+ 9083 0
s 9449
= 9450 193
add0 9079
law 9452
refl 9448
law 9454
subst 9451 9447 9079 9453 9455
addS 9079 0
law 9457
subst 9416 9448 9445 9456 9458
refl 9414
law 9460
subst 9446 9414 9445 9459 9461
= 722 193
= 624 1
* 8729 1
* 8074 5
= 9466 1
+ 55 309
+ 218 8785
= 9469 1
+ 1 309
+ 5 8785
= 9472 8
spec 8981 1 8982
refl 9471
law 9475
subst 9473 309 9078 9474 9476
+ 1 8785
= 9469 9478
refl 9468
law 9480
subst 9479 55 1 8491 9481
subst 9470 9471 9079 9477 9482
* 8074 1
+ 55 8432
= 9484 9485
spec 1569 112 1570
spec 9486 1 9487
subst 9467 9468 9079 9483 9488
= 624 64
refl 359
law 9491
subst 9490 354 8729 8955 9492
subst 9464 9465 9079 9489 9493
refl 500
law 9495
subst 9463 359 9079 9494 9496
subst 9413 9445 9414 9462 9497
subst 9413 9414 9080 9444 9498
refl 502
law 9500
subst 9412 500 9080 9499 9501
subst 9077 9405 9081 9410 9502
subst 9077 9081 9009 9404 9503
refl 503
law 9505
subst 9076 502 9009 9504 9506
subst 8559 9010 8572 9075 9507
subst 8559 8572 507 9005 9508
gen 9509
gen 9510
gen 9511
gen 9512
mp 512 8555 9513
intro 9514
imp 479 7286
all 9516
imp 9517 89
all 9518
imp 9519 89
imp 204 9520
all 9521
spec 9521 1 1532
spec 92 1 1532
mp 92 9523 9524
intro 9525
imp 358 7286
all 9527
imp 9528 89
all 9529
imp 9530 89
imp 435 9531
imp 9521 9532
all 9533
= 7 0
imp 9535 89
all 9536
imp 9537 89
imp 9538 490
all 9539
imp 9540 89
all 9541
imp 9542 89
imp 97 9543
ind 9521
* 6 112
s 9546
* 9547 1
* 238 0
s 9549
= 9548 9550
imp 9551 89
all 9552
imp 9553 89
imp 9538 9554
all 9555
spec 9541 0 1532
spec 181 1 1532
imp 97 186
imp 236 9559
imp 108 3719
imp 1248 9561
all 9562
spec 125 193 1532
spec 9563 0 9564
spec 9560 1 9565
mp 9538 9566 1532
spec 97 1 1532
mp 97 9567 9568
mp 180 9558 9569
intro 9570
dne 9571
intro 9572
gen 9573
mp 9556 9557 9574
intro 9575
intro 9576
mp 9544 9545 9577
spec 6487 5 6488
mp 102 9579 6490
mp 435 9580 1532
mp 204 1532 9581
= 7 617
imp 9583 89
all 9584
imp 9585 89
* 5967 17
s 9587
= 7296 9588
imp 9589 89
all 9590
imp 9591 89
imp 9586 9592
all 9593
imp 9594 89
all 9595
imp 9596 89
* 440 5
= 9598 7499
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
= 113 112
imp 9605 89
all 9606
imp 9607 89
* 570 5
= 9609 7510
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 7277 9616
imp 7447 9617
imp 5965 9618
imp 1648 9619
imp 5513 6015
imp 300 9621
all 9622
* 741 5
s 7535
= 9624 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 435 9632
imp 6096 9633
imp 9623 9634
imp 6011 9635
all 9636
= 287 575
imp 9638 89
all 9639
imp 9640 89
= 59 746
imp 9642 89
all 9643
imp 9644 89
imp 419 9645
imp 300 9646
all 9647
* 774 5
* 5207 1
s 9650
= 9649 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 435 9658
imp 431 9659
imp 9648 9660
imp 9641 9661
all 9662
all 9663
spec 456 112 1532
spec 9664 17 9665
spec 9637 17 9666
spec 9620 5 9667
mp 415 9668 1532
mp 427 9669 1532
spec 92 17 1532
mp 9608 9670 9671
mp 796 9672 1532
= 7 619
imp 9674 89
all 9675
imp 9676 89
* 7640 17
s 9678
= 7672 9679
imp 9680 89
all 9681
imp 9682 89
imp 9677 9683
all 9684
imp 9685 89
all 9686
imp 9687 89
= 7 829
imp 9689 89
all 9690
imp 9691 89
* 6240 1
* 6271 17
s 9694
= 9693 9695
imp 9696 89
all 9697
imp 9698 89
imp 9692 9699
all 9700
imp 9701 89
all 9702
imp 9703 89
* 127 9679
+ 9705 17
* 7640 9706
s 9707
= 7672 9708
imp 9709 89
all 9710
imp 9711 89
imp 9677 9712
all 9713
* 17 7499
+ 9715 1
spec 9702 9716 1532
* 774 1
= 9718 5
imp 9719 89
all 9720
imp 9721 89
s 7746
* 7345 9723
* 112 9723
+ 9725 5
* 5967 9726
s 9727
= 1 9708
* 7640 1
s 9730
* 127 9731
+ 9732 1
* 7640 9733
s 9734
* 7642 9731
= 9735 9736
* 6271 1
s 9738
* 5 9739
+ 9740 1
* 6271 9741
s 9742
* 6271 5
s 9744
* 9745 9739
= 9743 9746
all 9747
spec 467 5967 1532
spec 9748 112 9749
spec 9737 5 9750
refl 9728
law 9752
subst 9729 9728 9724 9751 9753
= 1 127
imp 9755 89
* 7642 9679
= 7672 9757
imp 9758 89
all 9759
imp 9760 89
* 6271 420
s 9762
= 9718 9763
imp 9764 89
all 9765
imp 9766 89
* 9763 5
= 9718 9768
imp 9769 89
all 9770
imp 9771 89
imp 9767 9772
= 7592 17
imp 9774 89
all 9775
imp 9776 89
= 7592 69
imp 9778 89
all 9779
imp 9780 89
imp 9777 9781
all 9782
* 193 568
s 9784
spec 320 9785 1532
spec 9783 7345 9786
spec 9773 9723 9787
= 7 420
imp 9789 89
all 9790
imp 9791 89
= 9693 9763
imp 9793 89
all 9794
imp 9795 89
imp 7669 9796
spec 9797 1 1532
spec 209 127 7229
spec 323 1 1532
spec 322 127 9800
mp 9677 9801 1532
mp 5358 9799 9802
mp 9756 9803 1532
mp 9792 9798 9804
mp 7676 9788 9805
mp 9761 1532 9806
intro 9807
* 6271 112
s 9809
* 9763 9810
= 9693 9811
imp 9812 89
all 9813
imp 9814 89
subst 3175 1 127 1532 3179
* 829 746
s 9817
* 9818 1
= 9819 5
imp 9820 89
all 9821
imp 9822 89
* 9723 7345
= 1 9757
* 7642 1
* 1 7642
= 9826 9827
spec 66 7345 1532
spec 9828 9723 9829
refl 9724
law 9831
subst 9825 9724 9824 9830 9832
* 5177 1
= 9834 9679
imp 9835 89
all 9836
imp 9837 89
= 9819 9810
imp 9839 89
all 9840
imp 9841 89
* 9810 5
= 9819 9843
imp 9844 89
all 9845
imp 9846 89
imp 9842 9847
* 1003 779
s 9849
* 9850 1
= 9851 17
imp 9852 89
all 9853
imp 9854 89
= 9851 69
imp 9856 89
all 9857
imp 9858 89
imp 9855 9859
all 9860
spec 320 5148 1532
spec 9861 9723 9862
spec 9848 7345 9863
* 5148 17
= 9865 9723
spec 9836 17 1532
mp 9866 9867 1532
intro 9868
mp 9838 9864 9869
subst 9823 9824 9724 9833 9870
subst 9815 127 1 9816 9871
mp 9761 1532 9872
intro 9873
mp 9756 9808 9874
intro 9875
dne 9876
subst 9722 9724 9728 9754 9877
intro 9878
gen 9879
mp 9714 9717 9880
intro 9881
mp 9704 1532 9882
intro 9883
gen 9884
mp 9601 1532 9885
intro 9886
dne 9887
mp 9688 1532 9888
intro 9889
gen 9890
mp 9604 9673 9891
intro 9892
dne 9893
mp 9597 1532 9894
intro 9895
gen 9896
mp 9519 9582 9897
intro 9898
dne 9899
intro 9900
intro 9901
gen 9902
mp 9534 9578 9903
mp 9522 9526 9904
intro 9905
intro 9906
gen 9907
gen 9908
mp 499 9515 9909
intro 9910
s 148
* 17 9912
+ 9913 5
* 112 9914
s 9915
= 9916 1
* 17 17
* 5 9918
* 1 9919
+ 1574 8584
+ 9920 9921
+ 51 9922
s 404
* 9924 9912
= 1 9925
= 9925 1
+ 51 8584
+ 51 1574
* 9928 9929
+ 51 8562
+ 51 8560
* 9931 9932
= 9933 1
+ 9920 8584
+ 9929 9935
* 5 8565
+ 9937 8562
+ 9932 9938
= 9939 1
+ 1574 9935
+ 51 9941
+ 8560 9938
+ 51 9943
= 9944 287
+ 9937 1
+ 8560 9946
+ 8560 1
+ 9937 9948
= 9947 9949
+ 8585 8
+ 8585 1
+ 5 9952
= 9951 9953
all 9954
spec 34 1574 1532
spec 9955 9920 9956
spec 9950 8584 9957
refl 9942
law 9959
subst 9945 9941 9922 9958 9960
+ 9932 1
+ 51 9948
= 9962 9963
+ 1565 1
= 9965 9420
all 9966
spec 23 51 1532
spec 9967 1574 9968
spec 9964 9935 9969
subst 9940 9942 9923 9961 9970
* 51 9929
* 8584 9929
+ 9972 9973
* 51 9932
* 8562 9932
+ 9975 9976
= 9977 1
+ 9929 9973
+ 9932 9976
= 9980 9962
= 9976 1
+ 8584 9920
+ 8562 1
+ 1 8562
= 9984 9985
spec 15 8584 1532
spec 9986 9920 9987
* 8584 1574
+ 8882 9989
* 8562 51
* 8562 8560
+ 9991 9992
= 9993 1
+ 8584 9989
+ 8562 9992
= 9996 9984
= 9992 1
* 1 9918
* 5 9999
* 5 8564
* 17 10001
= 10002 1
* 64 9918
spec 8891 9918 8892
* 59 9918
* 69 8564
* 1 8564
= 10007 10008
refl 10006
law 10010
subst 10009 59 64 1729 10011
= 1 10007
* 148 1
* 112 59
= 10014 10015
all 10016
spec 86 5 1532
spec 10017 1 10018
spec 84 9918 10019
subst 10013 10006 10000 10020 10011
subst 10003 10006 10004 10012 10021
subst 10003 10004 9920 10005 10022
* 17 1574
* 5 10024
* 112 8560
* 17 10026
= 10027 70
= 10026 1
* 1574 17
* 8560 1
* 5 309
= 10031 10032
spec 85 17 8429
spec 10033 17 10034
* 70 17
* 148 112
= 10037 9078
= 309 9078
spec 66 17 1532
spec 10039 1 10040
refl 10036
law 10042
subst 10038 70 1574 10041 10043
= 1 10037
spec 8821 1 8822
spec 10016 17 10046
subst 10045 10036 10024 10047 10043
subst 10029 10036 10030 10044 10048
subst 10029 10030 9999 10035 10049
refl 10025
law 10051
subst 10028 10024 9999 10050 10052
* 17 309
= 8909 10054
spec 10017 17 10018
spec 10055 1574 10056
subst 9998 10025 10000 10053 10057
subst 9998 10000 9920 10023 10058
refl 9995
law 10060
subst 9997 9989 9920 10059 10061
+ 1 9992
= 9993 10063
spec 53 8584 1532
refl 9990
law 10066
subst 10064 8882 8584 10065 10067
subst 9994 9995 9983 10062 10068
* 8562 287
+ 9991 8909
= 10070 10071
* 8587 8
* 8587 5
+ 10074 8815
= 10073 10075
all 10076
spec 74 8584 1532
spec 10077 51 10078
spec 10072 1574 10079
subst 9982 9990 9983 10069 10080
subst 9982 9983 9935 9988 10081
refl 9979
law 10083
subst 9981 9973 9935 10082 10084
+ 1 9976
= 9977 10086
= 9975 1
* 51 51
* 51 1574
+ 10089 10090
* 51 8560
+ 10089 10092
= 10093 1
+ 51 10090
+ 51 10092
= 10096 287
spec 56 1574 1532
refl 10095
law 10099
subst 10097 10090 1574 10098 10100
+ 1 10092
= 10093 10102
spec 56 51 1532
refl 10091
law 10105
subst 10103 10089 51 10104 10106
subst 10094 10095 9929 10101 10107
* 51 287
+ 10089 55
= 10109 10110
spec 9389 51 9390
spec 10111 1574 10112
subst 10088 10091 9929 10108 10113
refl 9974
law 10115
subst 10087 9972 9929 10114 10116
subst 9978 9979 9936 10085 10117
* 9931 1
+ 55 8909
= 10119 10120
spec 1569 8584 1570
spec 10121 9929 10122
subst 9934 9974 9936 10118 10123
subst 9934 9936 9923 9971 10124
* 9928 458
* 9931 9912
= 10127 10119
= 9912 1
+ 1574 51
+ 1 8560
= 9948 10131
spec 15 1574 1532
spec 10132 51 10133
s 1574
+ 8560 51
= 1 10136
= 10136 1
+ 1574 0
s 10139
+ 8560 0
s 10141
= 10142 193
add0 1574
law 10144
refl 10140
law 10146
subst 10143 10139 1574 10145 10147
addS 1574 0
law 10149
subst 10138 10140 10135 10148 10150
refl 10130
law 10152
subst 10137 10130 10135 10151 10153
= 9912 193
refl 458
law 10156
subst 10155 70 1574 10041 10157
subst 10129 10135 10130 10154 10158
subst 10129 10130 9929 10134 10159
refl 10126
law 10161
subst 10128 458 9929 10160 10162
* 1 9912
= 9925 10164
= 9924 1
+ 8584 51
spec 9986 51 9987
s 8584
+ 8562 51
= 1 10170
= 10170 1
+ 8584 0
s 10173
+ 8562 0
s 10175
= 10176 193
add0 8584
law 10178
refl 10174
law 10180
subst 10177 10173 8584 10179 10181
addS 8584 0
law 10183
subst 10172 10174 10169 10182 10184
refl 10167
law 10186
subst 10171 10167 10169 10185 10187
= 9924 193
spec 10039 5 10040
refl 463
law 10191
subst 10189 69 8584 10190 10192
subst 10166 10169 10167 10188 10193
subst 10166 10167 9928 10168 10194
refl 464
law 10196
subst 10165 463 9928 10195 10197
subst 9927 10126 9930 10163 10198
subst 9927 9930 9923 10125 10199
subst 9926 464 9923 10200 10197
+ 9922 51
+ 8560 8562
+ 9937 10203
+ 10204 51
= 10205 1
+ 51 9921
+ 9920 10207
+ 9937 287
+ 51 9946
= 10209 10210
* 17 8590
+ 10212 8
+ 10212 1
+ 5 10214
= 10213 10215
all 10216
spec 34 9920 1532
spec 10217 51 10218
spec 10211 9921 10219
+ 9921 51
+ 9920 10221
+ 10203 51
+ 9937 10223
= 10224 9946
= 10223 1
+ 1574 9928
+ 8560 287
= 10228 9963
spec 9955 51 9956
spec 10229 8584 10230
+ 1574 10167
+ 8560 10170
= 10233 9948
refl 10232
law 10235
subst 10234 10167 9928 10168 10236
+ 10203 1
+ 8560 9984
= 10238 10239
+ 8585 5
+ 10241 1
= 10242 9951
all 10243
spec 23 1574 1532
spec 10244 8584 10245
spec 10240 51 10246
subst 10226 10232 10227 10237 10247
subst 10226 10227 10207 10231 10248
refl 10222
law 10250
subst 10225 10221 10207 10249 10251
+ 10204 1
+ 9937 10238
= 10253 10254
+ 10212 5
+ 10256 1
= 10257 10213
all 10258
spec 23 9920 1532
spec 10259 9921 10260
spec 10255 51 10261
subst 10206 10222 10208 10252 10262
subst 10206 10208 9923 10220 10263
s 9922
= 1 10205
+ 9922 0
s 10267
+ 10204 0
s 10269
= 10270 193
add0 9922
law 10272
refl 10268
law 10274
subst 10271 10267 9922 10273 10275
addS 9922 0
law 10277
subst 10206 10268 10265 10276 10278
refl 10202
law 10280
subst 10266 10202 10265 10279 10281
= 9916 193
= 9915 1
* 1 8584
+ 10285 5
+ 1 10286
* 17 10287
* 5 8562
+ 10289 17
+ 5 10290
* 112 10291
= 10292 1
* 17 10286
+ 70 10294
* 112 10290
+ 148 10296
= 10297 1
+ 1574 10294
+ 8560 10296
= 10300 9948
= 10296 1
* 17 10285
+ 10303 69
* 112 10289
+ 10305 404
= 10306 1
+ 9920 69
+ 9937 404
= 10309 9946
refl 10308
law 10311
subst 10310 69 8584 10190 10312
+ 1 404
= 10306 10314
= 10305 1
* 17 8584
* 1 10317
* 5 9278
= 10319 59
= 9278 1
* 8584 17
spec 10055 17 10056
* 69 17
= 9284 9078
refl 10324
law 10326
subst 10325 69 8584 10190 10327
= 1 9284
* 404 1
* 112 70
= 10330 10331
spec 8821 5 8822
spec 10332 17 10333
subst 10329 10324 10317 10334 10327
subst 10321 10324 10322 10328 10335
subst 10321 10322 9919 10323 10336
refl 10318
law 10338
subst 10320 10317 9919 10337 10339
* 1574 8584
spec 10033 8584 10034
* 70 8584
* 148 8562
= 10344 8563
refl 10343
law 10346
subst 10345 70 1574 10041 10347
= 1 10344
spec 10016 8584 10046
subst 10349 10343 10303 10350 10347
subst 10316 10343 10341 10348 10351
subst 10316 10341 10318 10342 10352
subst 10316 10318 9920 10340 10353
refl 10304
law 10355
subst 10315 10303 9920 10354 10356
subst 10307 10308 9935 10313 10357
+ 10289 1
* 112 10359
+ 10305 309
= 10360 10361
spec 8788 10285 8789
spec 10362 5 10363
subst 10302 10304 9935 10358 10364
refl 10299
law 10366
subst 10301 10294 9935 10365 10367
+ 1 10296
= 10297 10369
refl 10295
law 10371
subst 10370 70 1574 10041 10372
subst 10298 10299 9941 10368 10373
spec 8788 1 8789
spec 7941 10286 10375
subst 10293 10295 9941 10374 10376
subst 10293 9941 9922 9958 10377
= 9915 309
= 9914 1
+ 10286 1
+ 10290 5
= 10382 1
+ 10285 13
+ 10289 8
+ 5 10359
= 10385 10386
* 17 8587
+ 10388 8
+ 10388 1
+ 5 10390
= 10389 10391
all 10392
spec 34 10285 1532
spec 10393 1 10394
spec 10387 5 10395
+ 10285 8
+ 10289 18
= 10398 10359
refl 10397
law 10400
subst 10399 8 13 8136 10401
+ 10290 1
+ 10289 25
= 10403 10404
+ 10388 5
+ 10406 1
= 10407 10389
all 10408
spec 23 10285 1532
spec 10409 5 10410
spec 10405 1 10411
subst 10383 10397 10384 10402 10412
subst 10383 10384 10287 10396 10413
= 9914 13
= 9913 1
* 5 9929
* 17 9932
= 10418 1
+ 5 10285
spec 7255 10285 7256
* 5 1574
+ 7925 10422
* 17 8560
+ 7928 10424
= 10425 1
+ 5 10422
+ 17 10424
= 10428 25
= 10424 1
* 64 17
spec 8891 17 8892
* 59 17
* 69 112
= 10434 9078
refl 10433
law 10436
subst 10435 59 64 1729 10437
= 1 10434
spec 84 17 10019
subst 10439 10433 10422 10440 10437
subst 10430 10433 10431 10438 10441
subst 10430 10431 10285 10432 10442
refl 10427
law 10444
subst 10429 10422 10285 10443 10445
+ 1 10424
= 10425 10447
refl 10423
law 10449
subst 10448 7925 5 7951 10450
subst 10426 10427 10420 10446 10451
spec 7958 1574 7959
subst 10419 10423 10420 10452 10453
subst 10419 10420 10286 10421 10454
= 9913 70
refl 459
law 10457
subst 10456 458 9929 10160 10458
subst 10416 10417 10286 10455 10459
refl 460
law 10461
subst 10415 459 10286 10460 10462
subst 10380 10381 10287 10414 10463
refl 461
law 10465
subst 10379 460 10287 10464 10466
subst 10284 10288 9922 10378 10467
refl 462
law 10469
subst 10283 461 9922 10468 10470
subst 9917 10265 10202 10282 10471
subst 9917 10202 9923 10264 10472
subst 9917 9923 464 10201 10473
gen 10474
gen 10475
gen 10476
mp 468 9911 10477
intro 10478
* 4523 5
* 5148 1
s 10481
= 10480 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
= 58 420
imp 10490 89
all 10491
spec 5964 193 1532
spec 291 1 1532
mp 291 10493 10494
= 113 127
imp 10496 89
all 10497
imp 10498 89
imp 691 186
imp 5815 10500
spec 9563 17 9564
spec 10501 112 10502
+ 193 5
= 10504 17
spec 477 5 1532
+ 6 17
= 10507 1
+ 51 13
+ 168 5
= 1 10510
= 10510 1
+ 51 17
+ 10513 5
= 10514 1
+ 51 18
= 10516 287
refl 9420
law 10518
subst 10517 8 13 8136 10519
+ 10513 1
+ 51 25
= 10521 10522
spec 9967 5 9968
spec 10523 1 10524
subst 10515 9420 10509 10520 10525
= 10510 13
= 168 1
+ 5 51
spec 7255 51 7256
+ 17 51
= 1 10531
= 10531 1
+ 5 0
s 10534
+ 17 0
s 10536
= 10537 193
add0 5
law 10539
refl 10535
law 10541
subst 10538 10534 5 10540 10542
addS 5 0
law 10544
subst 10533 10535 6 10543 10545
refl 10529
law 10547
subst 10532 10529 6 10546 10548
subst 10528 10529 1565 10530 10549
refl 7
law 10551
subst 10527 6 1565 10550 10552
subst 10512 9965 10509 10526 10553
subst 10511 7 10509 10554 10552
+ 287 5
spec 9967 1 9968
spec 9966 5 10557
= 10507 42
= 6 1
+ 1 51
spec 15 1 1532
spec 14 51 10562
= 1 10529
= 10529 1
+ 1 0
s 10566
= 10535 193
add0 1
law 10569
refl 10567
law 10571
subst 10568 10566 1 10570 10572
addS 1 0
law 10574
subst 10565 10567 193 10573 10575
refl 10561
law 10577
subst 10564 10561 193 10576 10578
subst 10560 10561 287 10563 10579
refl 10504
law 10581
subst 10559 193 287 10580 10582
subst 10508 10556 10509 10558 10583
subst 10508 10509 7 10555 10584
subst 10508 7 17 1532 10585
mp 10505 10506 10586
intro 10587
mp 479 10503 10588
mp 10499 10589 1532
mp 7277 10495 10590
* 6118 5
s 9834
= 10592 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
* 4523 1
* 4522 4522
* 4522 10602
s 10603
= 10601 10604
imp 10605 89
all 10606
= 287 4522
imp 10608 89
all 10609
imp 10610 89
spec 402 436 1532
spec 3474 420 3475
mp 3464 10613 3477
mp 6011 10614 1532
mp 10611 10612 10615
* 619 746
s 10617
* 10618 5
s 9819
= 10619 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
* 617 17
* 617 6117
* 10628 10629
+ 10630 5
* 6118 10631
= 10632 10593
imp 10633 89
all 10634
imp 10635 89
* 354 4522
* 2919 10637
+ 10638 1
spec 10625 10639 1532
* 4523 10639
* 5148 10638
s 10642
= 10641 10643
spec 10634 10638 1532
= 10632 1
* 4523 10638
+ 10647 10601
* 6118 10630
+ 10649 10592
= 10650 1
+ 10647 10604
* 6117 6117
* 6117 10653
s 10654
+ 10649 10655
= 10656 1
* 569 10638
s 10658
+ 10647 10659
* 5086 10630
s 10661
+ 10649 10662
= 10663 1
+ 4523 569
* 10665 10638
s 10666
+ 6118 5086
* 10668 10630
s 10669
* 1 10630
s 10671
= 10670 10672
= 1 5177
= 5177 1
+ 354 168
* 10676 568
s 10677
+ 617 354
* 10679 575
s 10680
= 10681 1
+ 4522 569
s 10683
= 1 10668
+ 6118 1
+ 6117 1
s 10687
= 10686 10688
spec 11 4522 1532
spec 10689 569 10690
refl 10665
law 10692
subst 10685 10665 10684 10691 10693
= 10681 193
* 10679 1
+ 627 359
= 10696 10697
+ 619 5
* 10699 1
+ 3306 59
= 10700 10701
all 10702
spec 80 354 1532
spec 10703 168 10704
spec 10698 568 10705
refl 10678
law 10707
subst 10695 10677 10683 10706 10708
subst 10682 10684 10665 10694 10709
* 1 575
s 10711
= 5177 10712
+ 354 17
s 10714
= 1 10679
addS 354 17
law 10717
refl 10676
law 10719
subst 10716 10676 10715 10718 10720
= 619 193
+ 617 112
= 1 10723
refl 10714
law 10725
subst 10724 10714 127 1532 10726
refl 617
law 10728
subst 10722 127 10714 10727 10729
subst 8099 10715 10676 10721 10730
refl 5148
law 10732
subst 10713 617 10676 10731 10733
subst 10675 10678 10665 10710 10734
subst 10674 5148 10665 10735 10733
refl 10667
law 10737
subst 10673 10665 5148 10736 10738
+ 10647 10658
s 10740
+ 10649 10661
s 10742
= 10743 193
= 1 10669
* 10668 1
* 6118 1
* 5086 1
+ 10747 10748
= 10746 10749
+ 10618 5
* 10751 1
* 10618 1
+ 10753 59
= 10752 10754
all 10755
spec 80 4523 1532
spec 10756 569 10757
spec 10750 10638 10758
refl 10666
law 10760
subst 10745 10666 10740 10759 10761
refl 10741
law 10763
subst 10744 10740 10666 10762 10764
addS 10647 10658
law 10766
subst 10664 10741 10667 10765 10767
subst 10664 10667 10643 10739 10768
+ 10649 193
= 10656 10770
= 1 10661
= 10661 1
* 168 2919
* 568 10637
* 10774 10775
* 575 10629
* 1 10777
= 10778 10654
* 354 10628
= 1 10780
= 10780 1
* 354 252
* 617 4274
= 10784 627
refl 10783
law 10786
subst 10785 252 568 1532 10787
+ 10289 8560
+ 8584 10789
+ 5 10790
= 1 10784
= 10784 1
+ 5 8584
* 8729 10794
* 8074 8567
= 10796 1
+ 10794 10789
+ 8567 1
+ 17 9984
= 10799 10800
spec 7831 8584 7832
spec 10801 10789 10802
* 51 10794
* 112 10794
+ 10804 10805
* 51 8567
* 127 8567
+ 10807 10808
= 10809 1
+ 10794 10805
+ 8567 10808
= 10812 10799
= 10808 1
+ 8560 10289
+ 1 8585
= 9952 10816
spec 15 8560 1532
spec 10817 10289 10818
* 112 8584
+ 148 10820
* 127 8562
+ 146 10822
= 10823 1
+ 8560 10820
+ 8585 10822
= 10826 9952
= 10822 1
* 5 404
* 17 2622
= 10830 70
refl 10829
law 10832
subst 10831 404 8562 8983 10833
* 8560 17
* 8585 1
* 17 8432
= 10836 10837
spec 10017 112 10018
spec 10838 17 10839
* 148 17
* 146 112
= 10842 9078
refl 10841
law 10844
subst 10843 148 8560 9319 10845
= 1 10842
* 146 1
* 127 70
= 10848 10849
spec 9294 5 9295
spec 10850 17 10851
subst 10847 10841 10820 10852 10845
subst 10828 10841 10835 10846 10853
subst 10828 10835 10829 10840 10854
subst 10828 10829 10289 10834 10855
refl 10825
law 10857
subst 10827 10820 10289 10856 10858
+ 1 10822
= 10823 10860
refl 10821
law 10862
subst 10861 148 8560 9319 10863
subst 10824 10825 10815 10859 10864
* 127 25
+ 146 8432
= 10866 10867
* 420 8
+ 8434 8090
= 10869 10870
all 10871
spec 74 112 1532
spec 10872 5 10873
spec 10868 8584 10874
subst 10814 10821 10815 10865 10875
subst 10814 10815 10789 10819 10876
refl 10811
law 10878
subst 10813 10805 10789 10877 10879
+ 1 10808
= 10809 10881
= 10807 1
* 51 8584
+ 218 10884
+ 1546 9365
= 10886 1
+ 5 10884
+ 17 9365
= 10889 25
spec 56 8584 1532
refl 10888
law 10892
subst 10890 10884 8584 10891 10893
+ 1 9365
= 10886 10895
refl 10885
law 10897
subst 10896 218 5 1552 10898
subst 10887 10888 10794 10894 10899
spec 9385 8584 9391
subst 10883 10885 10794 10900 10901
refl 10806
law 10903
subst 10882 10804 10794 10902 10904
subst 10810 10811 10798 10880 10905
spec 9486 10794 9487
subst 10797 10806 10798 10906 10907
subst 10797 10798 10791 10803 10908
* 8729 252
* 8074 4274
= 10911 9484
= 4274 1
* 10513 5
* 8729 17
= 10915 1
+ 218 69
+ 1546 404
= 10918 1
+ 5 69
+ 17 404
= 10921 25
refl 10920
law 10923
subst 10922 69 8584 10190 10924
= 10918 10314
refl 10917
law 10927
subst 10926 218 5 1552 10928
subst 10919 10920 10794 10925 10929
= 9465 9468
spec 1569 17 1570
spec 10931 5 10932
subst 10916 10917 10794 10930 10933
= 4274 1574
= 354 1
spec 5630 51 5631
= 1 8937
= 8937 1
= 8942 193
add0 17
law 10941
refl 10537
law 10943
subst 10940 10536 17 10942 10944
addS 17 0
law 10946
subst 10939 10537 168 10945 10947
refl 10531
law 10949
subst 10938 10531 168 10948 10950
subst 10936 10531 10513 10937 10951
refl 252
law 10953
subst 10935 168 10513 10952 10954
subst 10913 10914 10794 10934 10955
refl 10910
law 10957
subst 10912 252 10794 10956 10958
* 1 4274
= 10784 10960
subst 10961 354 8729 8955 10787
subst 10793 10910 10795 10959 10962
subst 10793 10795 10791 10909 10963
subst 10792 10783 10791 10964 10787
+ 5 8560
* 10513 10966
+ 17 8585
* 8729 10968
= 10969 1
+ 8584 10289
+ 10966 10971
+ 8562 10388
+ 10968 10973
= 10974 1
+ 8560 10971
+ 5 10976
+ 8585 10973
+ 17 10978
= 10979 25
= 10978 1
+ 8584 10815
+ 8585 10388
+ 8562 10983
= 10984 9984
refl 10982
law 10986
subst 10985 10815 10789 10819 10987
+ 8585 9984
+ 8562 9952
= 10989 10990
+ 8700 8
+ 8700 1
+ 5 10993
= 10992 10994
all 10995
spec 34 8560 1532
spec 10996 8584 10997
spec 10991 10289 10998
subst 10981 10982 10790 10988 10999
refl 10977
law 11001
subst 10980 10976 10790 11000 11002
+ 10968 1
+ 17 9952
= 11004 11005
spec 7831 8560 7832
spec 11006 10971 11007
subst 10975 10977 10791 11003 11008
* 51 10966
* 17 10966
+ 11010 11011
* 51 10968
* 112 10968
+ 11013 11014
= 11015 1
+ 10966 11011
+ 10968 11014
= 11018 11004
= 11014 1
+ 69 10424
* 112 8585
+ 404 11022
= 11023 1
+ 8584 10424
+ 8562 11022
= 11026 9984
= 11022 1
* 8584 112
spec 10055 112 10056
* 404 127
= 11031 8424
refl 10434
law 11033
subst 11032 69 8584 10190 11034
= 1 11031
spec 10332 112 10333
subst 11036 10434 10424 11037 11034
subst 11028 10434 11029 11035 11038
subst 11028 11029 10289 11030 11039
refl 11025
law 11041
subst 11027 10424 10289 11040 11042
+ 1 11022
= 11023 11044
refl 11021
law 11046
subst 11045 69 8584 10190 11047
subst 11024 11025 10971 11043 11048
* 112 25
+ 404 309
= 11050 11051
spec 8788 5 8789
spec 11052 8560 11053
subst 11020 11021 10971 11049 11054
refl 11017
law 11056
subst 11019 11011 10971 11055 11057
+ 1 11014
= 11015 11059
= 11013 1
+ 218 10092
* 51 8585
+ 1546 11063
= 11064 1
+ 5 10092
+ 17 11063
= 11067 25
spec 56 8560 1532
refl 11066
law 11070
subst 11068 10092 8560 11069 11071
+ 1 11063
= 11064 11073
refl 11062
law 11075
subst 11074 218 5 1552 11076
subst 11065 11066 10966 11072 11077
spec 9385 8560 9391
subst 11061 11062 10966 11078 11079
refl 11012
law 11081
subst 11060 11010 10966 11080 11082
subst 11016 11017 10972 11058 11083
spec 10931 10966 10932
subst 10970 11012 10972 11084 11085
subst 10970 10972 10791 11009 11086
* 10513 2919
* 8729 10628
= 11089 9465
= 10628 1
* 8729 5
* 8074 17
= 11093 1
+ 218 148
+ 1546 146
= 11096 1
+ 5 148
+ 17 146
= 11099 25
refl 11098
law 11101
subst 11100 148 8560 9319 11102
+ 1 146
= 11096 11104
refl 11095
law 11106
subst 11105 218 5 1552 11107
subst 11097 11098 10966 11103 11108
spec 9486 5 9487
subst 11094 11095 10966 11109 11110
= 10628 1574
refl 2919
law 11113
subst 11112 354 8729 8955 11114
subst 11091 11092 10966 11111 11115
refl 11088
law 11117
subst 11090 2919 10966 11116 11118
* 1 10628
= 10780 11120
refl 10774
law 11122
subst 11121 168 10513 10952 11123
subst 10782 11088 10967 11119 11124
subst 10782 10967 10791 11087 11125
subst 10782 10791 10783 10965 11126
subst 10782 10783 4522 10788 11127
subst 10781 10774 4522 11128 11123
* 6117 1
= 11130 10654
= 1 10777
= 10777 1
* 568 354
* 11134 4522
* 575 617
* 11136 6117
* 1 6117
= 11137 11138
* 575 1
= 11140 10711
spec 66 568 1532
spec 11141 354 11142
refl 11135
law 11144
subst 11139 11134 4522 11143 11145
= 1 11137
* 11136 1
* 575 627
= 11148 11149
* 746 5
* 11151 1
* 746 59
= 11152 11153
all 11154
spec 86 568 1532
spec 11155 354 11156
spec 11150 4522 11157
subst 11147 11135 10775 11158 11145
subst 11133 11135 10602 11146 11159
refl 10775
law 11161
subst 11132 10775 10602 11160 11162
refl 10603
law 11164
subst 11131 10602 10775 11163 11165
subst 10779 4522 10774 11129 11166
* 10628 1
* 5086 11168
* 10780 11140
= 11169 11170
* 5132 59
* 746 1
* 624 11173
= 11172 11174
all 11175
* 3320 59
* 933 70
= 11177 11178
all 11179
all 11180
spec 410 168 1532
spec 11181 568 11182
spec 11176 2919 11183
spec 11171 10637 11184
subst 10773 10776 10603 11167 11185
refl 10658
law 11187
subst 10772 10658 10603 11186 11188
refl 10652
law 11190
subst 10771 10603 10658 11189 11191
subst 10657 10660 10643 10769 11192
+ 10649 1
= 10650 11194
refl 10648
law 11196
subst 11195 10601 10604 1532 11197
subst 10651 10652 10643 11193 11198
+ 10630 1
* 6118 11200
+ 10649 10747
= 11201 11202
* 10618 8
+ 10619 10753
= 11204 11205
all 11206
spec 74 4523 1532
spec 11207 10638 11208
spec 11203 1 11209
subst 10646 10648 10643 11199 11210
mp 10644 10645 11211
intro 11212
mp 10636 10640 11213
intro 11214
mp 10627 1532 11215
intro 11216
gen 11217
mp 10607 10616 11218
intro 11219
dne 11220
mp 10600 1532 11221
intro 11222
gen 11223
mp 10492 10591 11224
intro 11225
dne 11226
mp 10489 1532 11227
intro 11228
gen 11229
mp 434 1532 11230
intro 11231
dne 11232
intro 11233
intro 11234
intro 11235
intro 11236
gen 11237
gen 11238
gen 11239
gen 11240
mp 457 10479 11241
intro 11242
* 2622 69
= 11244 1
* 112 83
* 112 69
* 127 11247
= 11248 1
* 112 8890
* 146 148
= 1 11251
spec 10850 70 10851
refl 406
law 11254
subst 11252 406 11250 11253 11255
= 11248 8432
= 11247 1
* 17 148
= 1 11259
= 11259 1
= 11259 70
refl 8890
law 11263
subst 11262 70 1574 10041 11264
subst 11261 10422 10285 10443 11265
subst 11260 8890 10285 11266 11264
* 17 64
= 10820 1
* 1 69
= 10829 59
refl 11270
law 11272
subst 11271 69 8584 10190 11273
* 1574 5
spec 10033 5 10034
* 70 5
= 10841 1574
refl 11277
law 11279
subst 11278 70 1574 10041 11280
= 1 10841
spec 10016 5 10046
subst 11282 11277 11268 11283 11280
subst 11269 11277 11275 11281 11284
subst 11269 11275 11270 11276 11285
subst 11269 11270 10285 11274 11286
= 11247 309
refl 83
law 11289
subst 11288 59 64 1729 11290
subst 11258 11268 10285 11287 11291
subst 11258 10285 8890 11267 11292
refl 11246
law 11294
subst 11257 83 8890 11293 11295
subst 11249 11250 406 11256 11296
spec 9293 59 9296
subst 11245 11246 406 11297 11298
gen 11299
gen 11300
gen 11301
gen 11302
mp 411 11243 11303
intro 11304
spec 393 1 1532
mp 300 11306 1532
* 17 9918
s 11308
= 960 11309
imp 11310 89
all 11311
imp 11312 89
s 59
* 6 11314
= 11315 397
spec 11311 11314 1532
s 64
* 193 11318
* 1 1
* 1 11320
s 11321
= 11319 11322
subst 3457 5 193 1532 3459
* 6 5
s 11325
* 4767 11326
= 11327 1
+ 11320 11321
+ 11320 11329
+ 11320 11330
+ 1 11331
+ 1 11332
+ 1 11333
+ 51 11334
+ 51 11335
* 193 193
* 193 11337
s 11338
* 6 6
* 6 11340
s 11341
= 1 11342
= 11342 1
+ 11335 51
+ 395 396
+ 395 11346
+ 395 11347
+ 5 11348
+ 5 11349
+ 5 11350
+ 51 11351
+ 11352 51
= 11353 1
+ 11334 51
+ 51 11355
+ 11351 51
+ 51 11357
= 11358 287
= 11357 1
+ 51 11333
+ 1 11361
spec 9421 11333 9423
+ 11333 51
+ 1 11364
+ 11350 51
+ 5 11366
= 11367 8
= 11366 1
+ 51 11332
+ 1 11370
spec 9421 11332 9423
+ 11332 51
+ 1 11373
+ 11349 51
+ 5 11375
= 11376 8
= 11375 1
+ 51 11331
+ 1 11379
spec 9421 11331 9423
+ 11331 51
+ 1 11382
+ 11348 51
+ 5 11384
= 11385 8
= 11384 1
+ 51 11330
+ 11320 11388
+ 395 287
+ 395 1
+ 51 11391
= 11390 11392
+ 9918 8
+ 9918 1
+ 5 11395
= 11394 11396
all 11397
spec 34 11320 1532
spec 11398 51 11399
spec 11393 11330 11400
+ 11330 51
+ 11320 11402
+ 11347 51
+ 395 11404
= 11405 11391
= 11404 1
+ 51 11329
+ 11320 11408
spec 11393 11329 11400
+ 11329 51
+ 11320 11411
+ 11346 51
+ 395 11413
= 11414 11391
= 11413 1
+ 51 11321
+ 11320 11417
spec 11393 11321 11400
+ 11321 51
+ 11320 11420
+ 396 51
+ 395 11422
= 11423 11391
+ 396 1
+ 1 396
= 11425 11426
spec 15 11321 1532
spec 11427 51 11428
refl 11421
law 11430
subst 11424 11420 11417 11429 11431
+ 11346 1
+ 395 11425
= 11433 11434
+ 9918 5
+ 11436 1
= 11437 11394
all 11438
spec 23 11320 1532
spec 11439 11321 11440
spec 11435 51 11441
subst 11416 11421 11418 11432 11442
subst 11416 11418 11408 11419 11443
refl 11412
law 11445
subst 11415 11411 11408 11444 11446
+ 11347 1
+ 395 11433
= 11448 11449
spec 11439 11329 11440
spec 11450 51 11451
subst 11407 11412 11409 11447 11452
subst 11407 11409 11388 11410 11453
refl 11403
law 11455
subst 11406 11402 11388 11454 11456
+ 11348 1
+ 395 11448
= 11458 11459
spec 11439 11330 11440
spec 11460 51 11461
subst 11387 11403 11389 11457 11462
subst 11387 11389 11379 11401 11463
refl 11383
law 11465
subst 11386 11382 11379 11464 11466
+ 11349 1
+ 5 11458
= 11468 11469
spec 22 11331 7874
spec 11470 51 11471
subst 11378 11383 11380 11467 11472
subst 11378 11380 11370 11381 11473
refl 11374
law 11475
subst 11377 11373 11370 11474 11476
+ 11350 1
+ 5 11468
= 11478 11479
spec 22 11332 7874
spec 11480 51 11481
subst 11369 11374 11371 11477 11482
subst 11369 11371 11361 11372 11483
refl 11365
law 11485
subst 11368 11364 11361 11484 11486
+ 11351 1
+ 5 11478
= 11488 11489
spec 22 11333 7874
spec 11490 51 11491
subst 11360 11365 11362 11487 11492
subst 11360 11362 11335 11363 11493
refl 11356
law 11495
subst 11359 11355 11335 11494 11496
+ 11352 1
+ 51 11488
= 11498 11499
spec 9967 11334 9968
spec 11500 51 11501
subst 11354 11356 11336 11497 11502
s 11335
= 1 11353
+ 11335 0
s 11506
+ 11352 0
s 11508
= 11509 193
add0 11335
law 11511
refl 11507
law 11513
subst 11510 11506 11335 11512 11514
addS 11335 0
law 11516
subst 11354 11507 11504 11515 11517
refl 11345
law 11519
subst 11505 11345 11504 11518 11520
= 11342 193
= 11341 1
+ 1 11320
+ 1 11524
+ 51 11525
* 287 11526
+ 5 395
+ 5 11528
+ 51 11529
* 1565 11530
= 11531 1
+ 1 11330
+ 11526 11533
+ 5 11347
+ 11530 11535
= 11536 1
+ 11525 11533
+ 51 11538
+ 11529 11535
+ 51 11540
= 11541 287
= 11540 1
+ 11524 11533
+ 1 11544
+ 11528 11535
+ 5 11546
= 11547 8
= 11546 1
+ 11320 11533
+ 1 11550
+ 395 11535
+ 5 11552
= 11553 8
+ 395 8
+ 5 11391
= 11555 11556
spec 11398 1 11399
spec 11557 11330 11558
refl 11551
law 11560
subst 11554 11550 11332 11559 11561
+ 11528 1
= 11563 11556
spec 22 11320 7874
spec 11564 11533 11565
subst 11549 11551 11333 11562 11566
refl 11545
law 11568
subst 11548 11544 11333 11567 11569
+ 11529 1
+ 5 11563
= 11571 11572
spec 22 11524 7874
spec 11573 11533 11574
subst 11543 11545 11334 11570 11575
refl 11539
law 11577
subst 11542 11538 11334 11576 11578
+ 11530 1
+ 51 11571
= 11580 11581
spec 9967 11525 9968
spec 11582 11533 11583
subst 11537 11539 11335 11579 11584
* 51 11526
* 1 11526
+ 11586 11587
* 51 11530
* 5 11530
+ 11589 11590
= 11591 1
+ 11526 11587
+ 11530 11590
= 11594 11580
= 11590 1
* 1 11525
+ 52 11597
* 5 11529
+ 7925 11599
= 11600 1
+ 1 11597
+ 5 11599
= 11603 8
= 11599 1
* 1 11524
+ 11320 11606
* 5 11528
+ 395 11608
= 11609 11391
* 5 8
+ 395 59
= 11611 11612
spec 73 1 7979
spec 11613 11320 11614
refl 11607
law 11616
subst 11610 11606 11329 11615 11617
spec 11613 11524 11614
subst 11605 11607 11330 11618 11619
refl 11602
law 11621
subst 11604 11597 11330 11620 11622
+ 1 11599
= 11600 11624
refl 11598
law 11626
subst 11625 52 1 7987 11627
subst 11601 11602 11533 11623 11628
spec 7994 11525 7995
subst 11596 11598 11533 11629 11630
refl 11593
law 11632
subst 11595 11587 11533 11631 11633
+ 1 11590
= 11591 11635
= 11589 1
* 51 11525
+ 10089 11638
* 51 11529
+ 10089 11640
= 11641 1
+ 51 11638
+ 51 11640
= 11644 287
= 11640 1
* 51 11524
+ 55 11647
* 51 11528
+ 218 11649
= 11650 1
+ 1 11647
+ 5 11649
= 11653 8
= 11649 1
* 51 11320
+ 55 11656
* 51 395
+ 218 11658
= 11659 1
+ 1 11656
+ 5 11658
= 11662 8
spec 56 11320 1532
refl 11661
law 11665
subst 11663 11656 11320 11664 11666
+ 1 11658
= 11659 11668
refl 11657
law 11670
subst 11669 55 1 8491 11671
subst 11660 11661 11524 11667 11672
spec 9389 1 9390
spec 9388 11320 11674
subst 11655 11657 11524 11673 11675
refl 11652
law 11677
subst 11654 11647 11524 11676 11678
+ 1 11649
= 11650 11680
refl 11648
law 11682
subst 11681 55 1 8491 11683
subst 11651 11652 11525 11679 11684
spec 9388 11524 11674
subst 11646 11648 11525 11685 11686
refl 11643
law 11688
subst 11645 11638 11525 11687 11689
+ 1 11640
= 11641 11691
refl 11639
law 11693
subst 11692 10089 51 10104 11694
subst 11642 11643 11526 11690 11695
spec 10111 11525 10112
subst 11637 11639 11526 11696 11697
refl 11588
law 11699
subst 11636 11586 11526 11698 11700
subst 11592 11593 11534 11634 11701
spec 1569 1 1570
spec 1568 11526 11703
subst 11532 11588 11534 11702 11704
subst 11532 11534 11335 11585 11705
* 287 11337
* 1565 11340
= 11708 1566
= 11340 1
* 287 287
* 1565 1565
= 11712 1
+ 287 11524
spec 9966 11524 10557
* 1 287
+ 10109 11716
* 51 1565
* 5 1565
+ 11718 11719
= 11720 1
+ 287 11716
+ 1565 11719
= 11723 9965
= 11719 1
+ 52 11320
+ 7925 395
+ 1 395
= 11727 11728
refl 11726
law 11730
subst 11729 52 1 7987 11731
spec 7994 1 7995
subst 11725 11726 11524 11732 11733
refl 11722
law 11735
subst 11724 11716 11524 11734 11736
+ 1 11719
= 11720 11738
= 11718 1
+ 10089 218
= 11741 1
+ 51 55
+ 51 218
= 11744 287
refl 11743
law 11746
subst 11745 55 1 8491 11747
+ 1 218
= 11741 11749
refl 10110
law 11751
subst 11750 10089 51 10104 11752
subst 11742 11743 287 11748 11753
spec 10111 1 10112
subst 11740 10110 287 11754 11755
refl 11717
law 11757
subst 11739 10109 287 11756 11758
subst 11721 11722 11714 11737 11759
spec 1568 287 11703
subst 11713 11717 11714 11760 11761
subst 11713 11714 11526 11715 11762
* 287 193
* 1565 6
= 11765 1566
refl 11764
law 11767
subst 11766 193 287 10580 11768
* 1 6
= 11340 11770
refl 11337
law 11772
subst 11771 193 287 10580 11773
subst 11710 11764 11711 11769 11774
subst 11710 11711 11526 11763 11775
refl 11707
law 11777
subst 11709 11337 11526 11776 11778
* 1 11340
= 11341 11780
refl 11338
law 11782
subst 11781 193 287 10580 11783
subst 11523 11707 11527 11779 11784
subst 11523 11527 11335 11706 11785
refl 11339
law 11787
subst 11522 11338 11335 11786 11788
subst 11344 11504 11345 11521 11789
subst 11344 11345 11336 11503 11790
subst 11343 11339 11336 11791 11788
+ 51 287
+ 51 11524
* 11793 11794
+ 51 1565
+ 51 11528
* 11796 11797
= 11798 1
+ 1 11533
+ 51 11800
+ 11794 11801
+ 5 11535
+ 51 11803
+ 11797 11804
= 11805 1
+ 11524 11801
+ 51 11807
+ 11528 11804
+ 51 11809
= 11810 287
= 11809 1
+ 11320 11801
+ 1 11813
+ 395 11804
+ 5 11815
= 11816 8
= 11815 1
+ 11320 11800
+ 51 11819
+ 395 11803
+ 51 11821
= 11822 287
= 11821 1
spec 11557 11533 11558
subst 11824 11551 11333 11562 11825
refl 11820
law 11827
subst 11823 11819 11333 11826 11828
spec 11393 11800 11400
subst 11818 11820 11361 11829 11830
refl 11814
law 11832
subst 11817 11813 11361 11831 11833
spec 11564 11801 11565
subst 11812 11814 11362 11834 11835
subst 11812 11362 11335 11363 11836
refl 11808
law 11838
subst 11811 11807 11335 11837 11839
+ 11797 1
+ 51 11563
= 11841 11842
spec 9967 11524 9968
spec 11843 11801 11844
subst 11806 11808 11336 11840 11845
* 51 11794
* 287 11794
+ 11847 11848
* 51 11797
* 1565 11797
+ 11850 11851
= 11852 1
+ 11794 11848
+ 11797 11851
= 11855 11841
= 11851 1
+ 1 11329
+ 11794 11858
+ 5 11346
+ 11797 11860
= 11861 1
+ 11524 11858
+ 51 11863
+ 11528 11860
+ 51 11865
= 11866 287
= 11865 1
+ 11320 11858
+ 1 11869
+ 395 11860
+ 5 11871
= 11872 8
spec 11557 11329 11558
refl 11870
law 11875
subst 11873 11869 11533 11874 11876
spec 11564 11858 11565
subst 11868 11870 11800 11877 11878
refl 11864
law 11880
subst 11867 11863 11800 11879 11881
spec 11843 11858 11844
subst 11862 11864 11801 11882 11883
* 1 11794
+ 11847 11885
* 5 11797
+ 11850 11887
= 11888 1
+ 11794 11885
+ 11797 11887
= 11891 11841
= 11887 1
+ 52 11606
+ 7925 11608
= 11895 1
+ 1 11606
+ 5 11608
= 11898 8
refl 11897
law 11900
subst 11899 11606 11329 11615 11901
+ 1 11608
= 11895 11903
refl 11894
law 11905
subst 11904 52 1 7987 11906
subst 11896 11897 11858 11902 11907
spec 7994 11524 7995
subst 11893 11894 11858 11908 11909
refl 11890
law 11911
subst 11892 11885 11858 11910 11912
+ 1 11887
= 11888 11914
= 11850 1
+ 10089 11647
+ 10089 11649
= 11918 1
+ 51 11647
+ 51 11649
= 11921 287
refl 11920
law 11923
subst 11922 11647 11524 11676 11924
= 11918 11680
refl 11917
law 11927
subst 11926 10089 51 10104 11928
subst 11919 11920 11794 11925 11929
spec 10111 11524 10112
subst 11916 11917 11794 11930 11931
refl 11886
law 11933
subst 11915 11847 11794 11932 11934
subst 11889 11890 11859 11913 11935
spec 1568 11794 11703
subst 11857 11886 11859 11936 11937
subst 11857 11859 11801 11884 11938
refl 11854
law 11940
subst 11856 11848 11801 11939 11941
+ 1 11851
= 11852 11943
refl 11849
law 11945
subst 11944 11847 11794 11932 11946
subst 11853 11854 11802 11942 11947
* 11796 1
+ 55 1566
= 11949 11950
spec 1569 287 1570
spec 11951 11794 11952
subst 11799 11849 11802 11948 11953
subst 11799 11802 11336 11846 11954
* 193 1
s 11956
* 11793 11957
* 11796 11326
= 11959 11949
= 11326 1
+ 11524 51
+ 11528 51
= 11963 1
+ 51 11320
+ 1 11965
spec 9421 11320 9423
+ 11320 51
+ 1 11968
+ 395 51
+ 5 11970
= 11971 8
= 11391 11728
spec 15 11320 1532
spec 11973 51 11974
refl 11969
law 11976
subst 11972 11968 11965 11975 11977
spec 11564 51 11565
subst 11964 11969 11966 11978 11979
subst 11964 11966 11794 11967 11980
s 11524
= 1 11963
+ 11524 0
s 11984
+ 11528 0
s 11986
= 11987 193
add0 11524
law 11989
refl 11985
law 11991
subst 11988 11984 11524 11990 11992
addS 11524 0
law 11994
subst 11964 11985 11982 11993 11995
refl 11962
law 11997
subst 11983 11962 11982 11996 11998
= 11326 193
= 11325 1
* 287 1
* 1565 5
= 12003 1
+ 55 11320
+ 218 395
= 12006 11728
refl 12005
law 12008
subst 12007 55 1 8491 12009
spec 1568 1 11703
subst 12004 12005 11524 12010 12011
= 11325 64
refl 11956
law 12014
subst 12013 193 287 10580 12015
subst 12001 12002 11524 12012 12016
refl 11957
law 12018
subst 12000 11956 11524 12017 12019
subst 11961 11982 11962 11999 12020
subst 11961 11962 11794 11981 12021
refl 11958
law 12023
subst 11960 11957 11794 12022 12024
* 1 11326
= 11327 12026
s 193
= 4767 1
+ 287 51
+ 1565 51
= 12031 1
+ 51 10561
+ 51 10529
= 12034 287
refl 12033
law 12036
subst 12035 10561 287 10563 12037
spec 9966 51 10557
subst 12032 12033 11793 12038 12039
s 287
= 1 12031
+ 287 0
s 12043
+ 1565 0
s 12045
= 12046 193
add0 287
law 12048
refl 12044
law 12050
subst 12047 12043 287 12049 12051
addS 287 0
law 12053
subst 12032 12044 12041 12052 12054
refl 12030
law 12056
subst 12042 12030 12041 12055 12057
= 4767 193
refl 12028
law 12060
subst 12059 193 287 10580 12061
subst 12029 12041 12030 12058 12062
subst 12029 12030 11793 12040 12063
* 12028 11957
refl 12065
law 12066
subst 12027 12028 11793 12064 12067
subst 11328 11958 11795 12025 12068
subst 11328 11795 11336 11955 12069
subst 11328 11336 11339 11792 12070
subst 11323 193 5 11324 12071
mp 11316 11317 12072
intro 12073
mp 11313 1532 12074
intro 12075
gen 12076
mp 196 11307 12077
intro 12078
dne 12079
intro 12080
gen 12081
mp 403 11305 12082
intro 12083
spec 198 1 1532
spec 1665 1 1666
mp 300 12086 1532
subst 3175 1 0 1532 3179
mp 1655 12087 12088
intro 12089
mp 192 12085 12090
intro 12091
gen 12092
mp 394 12084 12093
intro 12094
imp 381 89
all 12096
= 6508 17
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 672 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
* 193 5
spec 371 12108 1532
spec 12107 17 12109
imp 680 89
all 12111
imp 12112 89
spec 12111 1 1532
imp 6515 680
* 437 1
+ 12116 5
= 12117 568
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 4239 12122
imp 12123 89
imp 12124 4248
all 12125
= 374 575
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
imp 242 12131
imp 12132 89
= 575 244
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 242 12138
imp 12139 89
imp 12133 12140
all 12141
all 12142
spec 385 112 1532
spec 12143 17 12144
spec 12126 5 12145
spec 12115 1 12146
mp 381 12147 1532
mp 251 12114 12148
intro 12149
mp 12113 1532 12150
intro 12151
gen 12152
mp 12097 12110 12153
intro 12154
dne 12155
gen 12156
gen 12157
gen 12158
mp 392 12095 12159
intro 12160
mp 380 1532 6654
intro 12162
dne 12163
mp 242 1532 12164
mp 378 1532 1532
intro 12166
intro 12167
mp 380 1532 12168
intro 12169
dne 12170
spec 520 1 1532
= 1 6667
subst 12173 374 127 1532 6675
subst 2882 374 244 6676 12174
mp 245 12172 12175
intro 12176
mp 522 1532 12177
intro 12178
gen 12179
mp 377 12171 12180
intro 12181
dne 12182
mp 248 12165 12183
intro 12184
intro 12185
gen 12186
gen 12187
gen 12188
gen 12189
mp 386 12161 12190
intro 12191
= 360 168
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 358 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 370 12202
all 12203
= 7 168
imp 12205 89
all 12206
imp 12207 89
+ 960 5
= 12209 0
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12208 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
ind 370
+ 58 0
= 12221 0
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 291 12226
imp 12227 89
spec 12217 0 1532
mp 291 1532 10494
* 193 0
+ 12231 0
= 12232 0
spec 12223 0 1532
* 6 0
+ 12235 0
= 12236 1
mul0 193
law 12238
add0 12231
law 12240
subst 12237 12231 0 12239 12241
mp 12233 12234 12242
intro 12243
mp 12225 12230 12244
intro 12245
mp 12228 12229 12246
intro 12247
mp 12219 12220 12248
+ 627 5
= 12250 354
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 9586 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
mp 364 1532 1532
intro 12261
intro 12262
mp 366 1532 12263
intro 12264
dne 12265
+ 3306 5
= 12267 617
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 9677 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
= 6 354
imp 12278 89
= 4462 617
imp 12280 89
all 12281
imp 12282 89
+ 627 168
= 12284 354
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12283 12289
imp 12290 89
spec 12275 6 1532
imp 10528 89
= 4467 5
imp 12294 89
all 12295
imp 12296 89
imp 12293 12297
imp 3719 12298
spec 210 6 1532
spec 12299 354 12300
mp 5836 12301 1532
mp 12279 12302 1532
mp 12283 1532 12303
+ 359 6
= 12305 168
spec 12286 1 1532
+ 624 168
= 12308 1
s 360
s 6697
= 12311 193
refl 12310
law 12313
subst 12312 360 17 1532 12314
addS 359 5
law 12316
subst 12309 12310 168 12315 12317
mp 12306 12307 12318
intro 12319
mp 12288 12304 12320
intro 12321
mp 12291 12292 12322
intro 12323
mp 12277 1532 12324
intro 12325
+ 627 0
= 12327 354
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 3468 12332
imp 12333 89
spec 12275 0 1532
spec 291 112 1532
mp 3468 1532 12336
* 354 193
+ 12338 0
= 12339 168
spec 12329 193 1532
+ 7132 0
= 12342 1
+ 359 354
= 6973 1
+ 64 1
+ 64 168
= 12346 12347
= 1 617
= 1 168
refl 6
law 12351
subst 12350 6 354 1532 12352
refl 354
law 12354
subst 12349 354 6 12353 12355
+ 58 6
refl 12357
law 12358
subst 12348 6 354 12356 12359
subst 12345 12305 168 12318 12360
mulS 354 1
law 12362
add0 12338
law 12364
subst 12343 12338 12344 12363 12365
subst 12343 12344 168 12361 12366
mp 12340 12341 12367
intro 12368
mp 12331 12337 12369
intro 12370
mp 12334 12335 12371
intro 12372
mp 12277 1532 12373
intro 12374
mp 12279 12326 12375
intro 12376
dne 12377
mp 12277 1532 12378
intro 12379
gen 12380
mp 363 12266 12381
intro 12382
dne 12383
intro 12384
mp 366 1532 6863
intro 12386
dne 12387
mp 358 12385 12388
mp 12260 1532 12389
intro 12390
gen 12391
mp 369 1532 12392
intro 12393
dne 12394
intro 12395
gen 12396
mp 12204 12249 12397
gen 12398
mp 372 12192 12399
intro 12400
= 8 354
imp 12402 89
all 12403
imp 12404 89
imp 12405 339
imp 300 12406
all 12407
imp 12408 343
imp 12409 89
imp 12410 89
imp 300 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 351 12416
all 12417
= 8 0
imp 12419 89
all 12420
imp 12421 89
imp 12422 339
imp 300 12423
all 12424
imp 12425 200
imp 12426 89
imp 12427 89
imp 300 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
ind 351
= 59 168
imp 12435 89
all 12436
imp 12437 89
imp 12422 12438
imp 300 12439
all 12440
imp 102 89
imp 12441 12442
imp 12443 89
imp 12444 89
imp 291 12445
imp 12446 89
spec 12431 193 1532
= 287 0
imp 12449 89
all 12450
imp 12451 89
spec 181 0 1532
imp 108 300
imp 296 12454
all 12455
spec 125 51 1532
spec 12456 1 12457
spec 12455 0 12458
mp 300 12459 1532
mp 12422 12460 1532
mp 12452 12453 12461
intro 12462
dne 12463
intro 12464
intro 12465
gen 12466
mp 12441 1532 12467
mp 102 12468 6490
intro 12469
mp 12444 12230 12470
intro 12471
mp 12447 12448 12472
intro 12473
mp 12433 12434 12474
= 8 617
imp 12476 89
all 12477
imp 12478 89
imp 12479 339
imp 300 12480
all 12481
imp 691 89
imp 12482 12483
imp 12484 89
imp 12485 89
imp 300 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
* 5 168
= 287 12492
imp 12493 89
all 12494
imp 12495 89
* 17 354
= 59 12497
imp 12498 89
all 12499
imp 12500 89
imp 12405 12501
imp 300 12502
all 12503
= 113 12492
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12504 12509
imp 12510 89
imp 12511 89
imp 12496 12512
imp 12513 89
spec 12489 11770 1532
= 287 168
imp 12516 89
all 12517
imp 12518 89
spec 307 1 1532
spec 306 6 12520
mp 300 12521 1532
spec 291 5 1532
mp 12519 12522 12523
mp 12496 1532 12524
imp 12350 89
= 70 112
imp 12527 89
all 12528
imp 12529 89
= 70 148
imp 12531 89
all 12532
imp 12533 89
imp 12530 12534
spec 320 1 1532
spec 319 5 12536
spec 12535 168 12537
imp 419 472
imp 300 12539
spec 12540 1 1532
mp 300 12541 1532
spec 322 17 9800
spec 209 168 7229
mp 12405 12544 1532
mp 12526 12545 1532
mp 358 12543 12546
mp 335 12542 12547
mp 339 12538 12548
mp 12501 1532 12549
intro 12550
= 64 12492
spec 12499 5 1532
= 1574 12497
subst 3175 1 168 1532 3179
* 1 354
= 359 12556
spec 66 168 1532
spec 12557 5 12558
subst 12554 168 1 12555 12559
mp 12552 12553 12560
intro 12561
mp 12501 1532 12562
intro 12563
mp 12526 12551 12564
intro 12565
dne 12566
intro 12567
intro 12568
gen 12569
mp 12504 1532 12570
= 8 12492
imp 12572 89
all 12573
imp 12574 89
spec 5622 1 5623
spec 7396 11770 12576
mp 121 12577 1532
spec 330 1 1532
spec 329 6 12579
mp 12519 12580 12523
mp 12575 12578 12581
mp 12508 12571 12582
intro 12583
mp 12511 12525 12584
intro 12585
mp 12514 12515 12586
intro 12587
intro 12588
mp 121 1532 1532
intro 12590
intro 12591
mp 344 1532 12592
intro 12593
dne 12594
mp 121 12589 12595
intro 12596
mp 342 1532 1532
intro 12598
intro 12599
mp 344 1532 12600
intro 12601
dne 12602
mp 342 12597 12603
intro 12604
mp 345 1532 1532
intro 12606
intro 12607
mp 347 1532 12608
intro 12609
dne 12610
mp 345 12605 12611
intro 12612
mp 347 1532 5793
intro 12614
dne 12615
mp 300 12613 12616
intro 12617
mp 348 12618 1532
mp 12491 1532 12619
intro 12620
gen 12621
mp 350 1532 12622
intro 12623
dne 12624
intro 12625
gen 12626
mp 12418 12475 12627
gen 12628
mp 353 12401 12629
intro 12630
+ 7928 1
= 12632 69
imp 12633 89
all 12634
imp 12635 89
= 25 7928
imp 12637 89
all 12638
imp 12639 89
= 113 8774
imp 12641 89
all 12642
imp 12643 89
+ 8774 1
= 12645 5
imp 12646 89
all 12647
imp 12648 89
imp 12649 121
imp 12644 12650
spec 7397 7925 7398
spec 12651 59 12652
= 5 7925
spec 7236 7925 7237
= 1 7928
refl 7925
law 12657
subst 12656 7925 5 7951 12658
mp 12654 12655 12659
mp 12640 12653 12660
= 12645 148
imp 12662 89
all 12663
imp 12664 89
imp 300 12665
imp 9608 12666
= 147 8785
imp 12668 89
all 12669
imp 12670 89
imp 108 12671
imp 7447 12672
all 12673
= 5350 112
imp 12675 89
all 12676
imp 12677 89
* 420 17
+ 12679 1
= 12680 148
imp 12681 89
all 12682
imp 12683 89
imp 108 12684
imp 12678 12685
all 12686
all 12687
spec 157 5 1532
spec 12688 5 12689
spec 12674 51 12690
spec 12667 1 12691
mp 5828 12692 5830
mp 300 12693 1532
mp 12636 12661 12694
intro 12695
gen 12696
gen 12697
mp 331 12631 12698
intro 12699
+ 10531 1
= 12701 10529
imp 12702 89
all 12703
imp 12704 89
= 8652 18
imp 12706 89
all 12707
imp 12708 89
imp 12709 7394
all 12710
spec 166 5 1532
spec 12711 1 12712
spec 164 51 12713
= 169 10529
imp 12715 89
all 12716
imp 12717 89
= 12701 168
imp 12719 89
all 12720
imp 12721 89
+ 8937 1
= 12723 354
imp 12724 89
all 12725
imp 12726 89
= 12723 5
imp 12728 89
all 12729
imp 12730 89
imp 3719 12731
imp 12727 12732
+ 8100 1
= 12734 17
imp 12735 89
all 12736
imp 12737 89
= 12734 5
imp 12739 89
all 12740
imp 12741 89
imp 108 12742
imp 12738 12743
all 12744
spec 125 10529 1532
spec 12745 6 12746
spec 12733 10561 12747
= 10529 6
imp 10533 12731
spec 110 10529 1532
spec 12750 6 12751
subst 12350 6 1565 10550 12352
subst 10533 1565 6 12753 10530
mp 12749 12752 12754
mp 12722 12748 12755
= 7 10529
imp 12757 89
all 12758
imp 12759 89
= 721 168
imp 12761 89
all 12762
imp 12763 89
imp 186 3719
imp 12764 12765
spec 3732 193 3733
spec 12766 10561 12767
mp 173 12768 1532
= 193 10561
imp 10560 186
spec 110 193 1532
spec 12771 10561 12772
subst 10564 10561 287 10563 10578
subst 10560 287 10561 12774 10580
mp 12770 12773 12775
mp 12760 12769 12776
mp 12718 12756 12777
mp 12705 12714 12778
intro 12779
gen 12780
gen 12781
mp 324 12700 12782
intro 12783
= 8432 404
imp 12785 89
all 12786
imp 12787 89
* 112 64
= 12789 69
spec 12786 64 1532
* 127 8584
= 12792 1
* 309 5
* 8785 17
= 12795 1574
refl 12794
law 12797
subst 12796 309 17 1532 12798
= 1 12795
spec 9294 1 9295
spec 8820 5 12801
subst 12800 12794 12789 12802 12798
subst 12793 12794 69 12799 12803
mp 12790 12791 12804
intro 12805
mp 12788 1532 12806
intro 12807
gen 12808
mp 312 1532 12809
intro 12810
dne 12811
intro 12812
gen 12813
gen 12814
gen 12815
mp 321 12784 12816
intro 12817
+ 10089 1
= 12819 69
imp 12820 89
all 12821
imp 12822 89
= 287 10089
imp 12824 89
all 12825
imp 12826 89
= 12819 5
imp 12828 89
all 12829
imp 12830 89
imp 12831 300
imp 12827 12832
spec 12456 10089 12457
spec 12833 59 12834
= 51 10089
= 51 1
imp 12837 300
spec 110 51 1532
spec 12838 10089 12839
= 1 10089
refl 10089
law 12842
subst 12841 10089 51 10104 12843
mp 12836 12840 12844
mp 12827 12835 12845
= 12819 148
imp 12847 89
all 12848
imp 12849 89
imp 300 12850
imp 549 12851
= 7458 8785
imp 12853 89
all 12854
imp 12855 89
imp 108 12856
imp 415 12857
all 12858
spec 7473 5 7474
spec 12859 51 12860
spec 12852 1 12861
mp 296 12862 1532
mp 300 12863 1532
mp 12823 12846 12864
intro 12865
intro 12866
gen 12867
gen 12868
mp 308 12818 12869
intro 12870
imp 97 291
spec 175 0 1532
spec 12872 1 12873
mp 97 12874 9568
gen 12875
mp 292 12871 12876
intro 12877
= 51 225
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 223 12883
imp 12884 89
= 51 244
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 242 12890
imp 12891 89
= 51 263
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 261 12897
imp 12898 89
imp 12892 12899
imp 236 12900
all 12901
all 12902
imp 12885 89
imp 12903 12904
imp 12905 89
imp 12906 89
imp 12885 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
spec 284 51 1532
s 10089
= 217 12914
imp 12915 89
all 12916
imp 12917 89
* 1 12914
+ 12919 51
= 51 12920
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 12918 12925
imp 12926 89
* 168 51
s 12928
= 7 12929
imp 12930 89
all 12931
imp 12932 89
* 1 12929
+ 12934 5
= 51 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 12933 12940
imp 12941 89
* 255 51
s 12943
= 254 12944
imp 12945 89
all 12946
imp 12947 89
* 1 12944
+ 12949 252
= 51 12950
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
imp 12948 12955
imp 12956 89
imp 12942 12957
imp 236 12958
all 12959
all 12960
imp 12927 89
imp 12961 12962
imp 12963 89
imp 12964 89
imp 12927 12965
imp 12966 89
spec 12910 51 1532
+ 216 0
= 12969 12914
spec 12916 0 1532
= 12969 1
= 1 12914
= 12914 1
= 12914 193
refl 12914
law 12976
subst 12975 10089 51 10104 12977
subst 12974 216 1541 1591 12978
subst 12973 12914 1541 12979 12977
+ 1541 0
add0 1541
law 12982
= 12969 10566
refl 12969
law 12985
subst 12984 216 1541 1591 12986
subst 12972 12981 1541 12983 12987
subst 12972 1541 12914 12980 12988
mp 12970 12971 12989
intro 12990
mp 12918 1532 12991
* 0 12914
+ 12993 51
= 51 12994
spec 12922 0 1532
= 1 12994
= 12994 1
+ 0 51
spec 3 51 1532
= 12994 10561
= 12993 1
* 0 1541
spec 49 1541 1532
= 12993 48
refl 12993
law 13006
subst 13005 12914 1541 12979 13007
subst 13002 13003 0 13004 13008
refl 12994
law 13010
subst 13001 12993 0 13009 13011
subst 12998 12999 51 13000 13012
subst 12997 12994 51 13013 13011
mp 12995 12996 13014
intro 13015
mp 12924 12992 13016
intro 13017
mp 12927 1532 13018
mp 12961 1532 5892
mp 12927 13020 13018
intro 13021
mp 12964 13019 13022
intro 13023
mp 12967 12968 13024
intro 13025
mp 12912 12913 13026
intro 13027
mp 286 12878 13028
intro 13029
spec 3732 1 3733
spec 9562 5 13031
spec 4748 1 4749
mp 108 13033 1532
mp 187 13034 1532
mp 186 13032 13035
mp 204 13036 1532
mp 5873 5874 13037
intro 13038
dne 13039
intro 13040
intro 13041
gen 13042
gen 13043
mp 215 13030 13044
intro 13045
mp 192 12085 1532
= 618 112
imp 13048 89
all 13049
imp 13050 89
spec 13049 1 1532
+ 617 5
= 13053 1
= 1 133
refl 135
law 13056
subst 13055 135 17 1532 13057
subst 1708 17 135 13058 1710
= 13053 128
+ 51 5629
+ 112 193
+ 127 6
= 1 13063
= 13063 1
+ 112 287
+ 127 1565
= 13067 1
+ 51 113
+ 51 5433
= 13070 287
spec 8325 1 8326
refl 13069
law 13073
subst 13071 113 5629 13072 13074
+ 127 287
+ 51 128
= 13076 13077
spec 8337 51 8338
spec 13078 1 13079
subst 13068 13069 13061 13075 13080
= 13063 128
refl 13062
law 13083
subst 13082 193 287 10580 13084
subst 13065 13066 13061 13081 13085
subst 13064 13062 13061 13086 13084
+ 8729 1
+ 8074 5
= 13089 1
+ 8074 1
= 13091 13077
spec 9967 112 9968
spec 13092 1 13093
subst 13090 13069 13061 13075 13094
= 13053 13
refl 721
law 13097
subst 13096 354 8729 8955 13098
subst 13054 13088 13061 13095 13099
subst 13054 13061 13062 13087 13100
subst 13060 193 5 11324 13101
subst 13054 135 17 13059 13102
mp 1245 13052 13103
intro 13104
mp 13051 1532 13105
intro 13106
gen 13107
mp 196 13047 13108
intro 13109
dne 13110
mp 1248 1532 13111
intro 13112
= 112 113
= 1 8941
refl 10536
law 13116
subst 13115 10536 17 10942 13117
subst 13114 0 1 12088 13118
subst 1714 25 5 1532 13119
mp 37 1532 13120
intro 13121
dne 13122
mp 1248 1532 13123
intro 13124
mp 192 13113 13125
intro 13126
dne 13127
mp 1248 1532 13128
intro 13129
gen 13130
mp 107 1532 13131
intro 13132
dne 13133
intro 13134
intro 13135
gen 13136
gen 13137
mp 211 13046 13138
intro 13139
imp 186 89
= 8 168
imp 13142 89
all 13143
imp 13144 89
imp 13141 13145
all 13146
imp 206 13147
all 13148
imp 97 89
imp 13150 12422
all 13151
ind 206
mp 97 1532 9568
intro 13154
dne 13155
intro 13156
gen 13157
mp 13152 13153 13158
= 25 354
imp 13160 89
all 13161
imp 13162 89
spec 175 1 1532
spec 174 17 13164
imp 12483 419
spec 13166 1 1532
= 618 6
imp 13168 89
all 13169
imp 13170 89
imp 691 13171
spec 175 17 1532
spec 13172 1 13173
mp 121 13174 1532
subst 3729 193 5 11324 13175
mp 1248 1532 13176
intro 13177
mp 343 13167 13178
mp 335 13165 13179
subst 12479 193 5 11324 13180
mp 13163 1532 13181
intro 13182
gen 13183
mp 196 13047 13184
intro 13185
dne 13186
mp 13145 1532 13187
intro 13188
spec 97 6 1532
subst 12405 0 1 12088 13190
mp 13145 1532 13191
intro 13192
mp 192 13189 13193
intro 13194
dne 13195
intro 13196
gen 13197
intro 13198
gen 13199
mp 13149 13159 13200
mp 207 13140 13201
intro 13202
= 193 0
imp 13204 89
= 6 193
imp 13206 89
all 13207
imp 13208 89
imp 13205 13209
imp 198 13210
all 13211
= 0 0
imp 13213 89
= 0 193
imp 13215 89
all 13216
imp 13217 89
imp 13214 13218
ind 198
mp 13213 1532 2573
intro 13221
dne 13222
intro 13223
mp 13219 13220 13224
= 193 193
spec 13207 1 1532
refl 193
law 13228
mp 13226 13227 13229
intro 13230
intro 13231
intro 13232
gen 13233
mp 13212 13225 13234
mp 199 13203 13235
intro 13236
mp 186 13032 1532
spec 110 1 1532
spec 109 5 13239
subst 3457 5 1 1532 3459
mp 3175 13240 13241
mp 204 13238 13242
mp 5873 5874 13243
intro 13244
intro 13245
gen 13246
gen 13247
mp 190 13237 13248
intro 13249
nz 1
law 13251
+ 5 193
= 13253 10534
+ 1 6
= 13255 10566
= 6 0
imp 13256 13257
+ 1 168
= 13259 13
= 168 5
imp 13260 13261
all 13262
spec 46 193 1532
spec 13263 0 13264
spec 13258 5 13265
+ 17 6
= 13267 1
= 1 10536
refl 10534
law 13270
subst 13269 10534 5 10540 13271
subst 10512 5 10534 13272 1532
+ 17 1565
= 13274 1
+ 17 287
= 13276 10522
spec 8178 51 8179
spec 13277 1 13278
subst 13275 9420 10509 10520 13279
= 13267 25
refl 13253
law 13282
subst 13281 193 287 10580 13283
subst 13268 9419 10509 13280 13284
subst 13268 10509 7 10555 13285
subst 13268 7 10534 13273 13286
mp 13254 13266 13287
mp 13204 13252 13288
mp 89 1532 13289
intro 13290
gen 13291
mp 179 1532 13292
intro 13293
dne 13294
intro 13295
gen 13296
mp 182 13250 13297
intro 13298
spec 12762 1 1532
+ 354 5
= 13301 193
= 1 135
refl 25
law 13304
subst 13303 25 5 1532 13305
subst 3457 5 25 13306 3459
= 13301 1
+ 51 42
s 25
s 135
= 1 13311
= 13311 1
+ 42 51
+ 5 112
+ 13315 51
= 13316 1
+ 1 10513
spec 9421 17 9423
+ 1 10531
+ 5 8937
= 13321 8
refl 13320
law 13323
subst 13322 10531 10513 10937 13324
+ 13315 1
= 13326 8176
spec 22 17 7874
spec 13327 51 13328
subst 13317 13320 13318 13325 13329
subst 13317 13318 13309 13319 13330
s 42
= 1 13316
+ 42 0
s 13334
+ 13315 0
s 13336
= 13337 193
add0 42
law 13339
refl 13335
law 13341
subst 13338 13334 42 13340 13342
addS 42 0
law 13344
subst 13317 13335 13332 13343 13345
refl 13314
law 13347
subst 13333 13314 13332 13346 13348
= 13311 193
spec 5630 1 5631
refl 13310
law 13352
subst 13350 25 42 13351 13353
subst 13313 13332 13314 13349 13354
subst 13313 13314 13309 13331 13355
subst 13312 13310 13309 13356 13353
+ 8729 5
= 13358 1
+ 51 135
= 13360 287
refl 10522
law 13362
subst 13361 25 42 13351 13363
= 13088 13069
spec 9967 17 9968
spec 13365 1 13366
subst 13359 10522 13309 13364 13367
= 13301 13
refl 169
law 13370
subst 13369 168 10513 10952 13371
subst 13308 10521 13309 13368 13372
subst 13308 13309 13310 13357 13373
subst 13302 25 5 13307 13374
mp 170 13300 13375
intro 13376
mp 12764 1532 13377
intro 13378
gen 13379
mp 107 1532 13380
intro 13381
dne 13382
intro 13383
gen 13384
gen 13385
mp 176 13299 13386
intro 13387
spec 130 1 1532
+ 113 5
= 13390 18
= 8652 113
= 5433 112
imp 13392 13393
= 5302 8
= 5301 5
imp 13395 13396
all 13397
spec 40 113 1532
spec 13398 17 13399
spec 13394 5 13400
+ 5433 17
= 13402 1
+ 1 13315
+ 133 5
= 1 13405
= 13405 1
+ 17 127
+ 13408 5
= 13409 1
+ 5 5629
spec 32 112 8194
+ 17 5433
= 13413 25
refl 8176
law 13415
subst 13414 113 5629 13072 13416
+ 13408 1
+ 17 128
= 13418 13419
spec 7831 112 7832
spec 13420 1 13421
subst 13410 8176 13411 13417 13422
subst 13410 13411 13404 13412 13423
= 13405 13
spec 8325 5 8326
refl 159
law 13427
subst 13425 135 13315 13426 13428
subst 13407 13326 13404 13424 13429
subst 13406 159 13404 13430 13428
+ 5629 5
+ 5 127
+ 13433 17
= 13434 1
+ 1 135
+ 5 133
= 13437 8
refl 13436
law 13439
subst 13438 135 13315 13426 13440
+ 13433 1
= 13442 8346
spec 22 112 7874
spec 13443 5 13444
subst 13435 13436 13404 13441 13445
= 13402 42
refl 13390
law 13448
subst 13447 113 5629 13072 13449
subst 13403 13432 13404 13446 13450
subst 13403 13404 159 13431 13451
subst 13403 159 18 1532 13452
mp 13391 13401 13453
mp 114 13389 13454
intro 13455
mp 132 1532 13456
intro 13457
gen 13458
mp 162 1532 13459
intro 13460
dne 13461
intro 13462
gen 13463
gen 13464
gen 13465
mp 167 13388 13466
intro 13467
* 420 112
+ 13469 1
= 13470 146
imp 13471 89
all 13472
imp 13473 89
* 568 127
+ 13475 1
= 13476 13469
imp 13477 89
all 13478
imp 13479 89
+ 8560 8432
+ 13469 13481
= 13482 146
spec 13478 13481 1532
+ 8585 64
+ 13475 13485
= 13486 9078
= 1 7718
refl 531
law 13489
subst 13488 531 127 1532 13490
subst 1716 127 531 13491 1718
* 7718 5
+ 8585 13493
+ 13475 13494
* 7718 1
= 13495 13496
= 1 5433
refl 113
law 13499
subst 13498 113 17 1532 13500
subst 1708 17 113 13501 1710
= 13495 1
+ 8560 8700
+ 2742 13504
+ 64 13505
* 531 113
* 7718 5433
= 1 13508
= 13508 1
+ 5 420
* 13511 5629
+ 17 568
* 13513 13433
= 13514 1
+ 64 8560
+ 2742 8700
+ 13516 13517
+ 8584 8585
* 127 568
+ 7774 13520
+ 13519 13521
= 13522 1
+ 8560 13517
+ 64 13524
+ 8585 13521
+ 8584 13526
= 13527 8603
+ 8585 7801
+ 7774 9952
= 13529 13530
spec 10996 2742 10997
spec 13531 8700 13532
refl 13525
law 13534
subst 13528 13524 13505 13533 13535
+ 13519 1
+ 8584 9952
= 13537 13538
spec 8720 8560 8721
spec 13539 13517 13540
subst 13523 13525 13506 13536 13541
* 5 5629
* 420 5629
+ 13543 13544
* 17 13433
* 568 13433
+ 13546 13547
= 13548 1
+ 13516 13544
+ 13519 13547
= 13551 13537
= 13547 1
+ 8090 13469
+ 8405 13475
= 13555 1
+ 2742 13469
+ 7774 13475
= 13558 7801
spec 8412 112 8413
refl 13557
law 13561
subst 13559 13469 8700 13560 13562
+ 1 13475
= 13555 13564
refl 13554
law 13566
subst 13565 8090 2742 8414 13567
subst 13556 13557 13517 13563 13568
* 568 8
+ 8405 8411
= 13570 13571
* 575 8
* 575 5
+ 13574 11140
= 13573 13575
all 13576
spec 74 420 1532
spec 13577 1 13578
spec 13572 112 13579
subst 13553 13554 13517 13569 13580
refl 13550
law 13582
subst 13552 13544 13517 13581 13583
+ 1 13547
= 13548 13585
= 13546 1
+ 59 8560
+ 69 8585
= 13589 10816
refl 13588
law 13591
subst 13590 59 64 1729 13592
spec 7942 1 7943
spec 72 112 13594
subst 13587 13588 13516 13593 13595
refl 13545
law 13597
subst 13586 13543 13516 13596 13598
subst 13549 13550 13518 13584 13599
* 13513 1
+ 70 8411
= 13601 13602
* 135 1
+ 309 59
= 13604 13605
all 13606
spec 80 5 1532
spec 13607 420 13608
spec 13603 5629 13609
subst 13515 13545 13518 13600 13610
subst 13515 13518 13506 13542 13611
* 13511 113
* 13513 5433
= 13614 13601
refl 13613
law 13616
subst 13615 113 5629 13072 13617
* 1 5433
= 13508 13619
spec 8036 5 8037
refl 13507
law 13622
subst 13620 531 13511 13621 13623
subst 13510 13613 13512 13618 13624
subst 13510 13512 13506 13612 13625
subst 13509 13507 13506 13626 13623
+ 2742 8560
+ 64 13628
+ 8700 13629
+ 7774 8585
+ 8584 13631
+ 13520 13632
= 13633 1
+ 8700 13628
+ 64 13635
+ 13520 13631
+ 8584 13637
= 13638 8603
= 13637 1
+ 8700 8560
+ 2742 13641
+ 13520 8585
+ 7774 13643
= 13644 7801
+ 13520 1
+ 1 13520
= 13646 13647
spec 15 8700 1532
spec 13648 8560 13649
refl 13642
law 13651
subst 13645 13641 13504 13650 13652
+ 13520 7801
+ 7774 13646
= 13654 13655
* 420 575
+ 13657 8
+ 13657 1
+ 5 13659
= 13658 13660
all 13661
spec 34 8700 1532
spec 13662 2742 13663
spec 13656 8560 13664
subst 13640 13642 13505 13653 13665
refl 13636
law 13667
subst 13639 13635 13505 13666 13668
+ 13520 8603
+ 8584 13646
= 13670 13671
spec 13662 64 13663
spec 13672 13628 13673
subst 13634 13636 13506 13669 13674
* 531 1
+ 8560 13676
+ 8700 13677
+ 13520 13494
= 13679 13646
= 13494 1
+ 64 2742
+ 8560 13682
+ 8584 7774
+ 8585 13684
= 13685 1
+ 8560 2742
+ 64 13687
+ 8585 7774
+ 8584 13689
= 13690 8603
spec 10817 2742 10818
refl 13688
law 13693
subst 13691 13687 13628 13692 13694
+ 8585 8603
= 13696 13538
spec 10996 64 10997
spec 13697 2742 13698
subst 13686 13688 13629 13695 13699
= 13494 9952
= 13493 1
* 13511 1
* 13513 5
= 13704 1
+ 59 8090
+ 69 8405
= 13707 1
+ 64 8090
+ 8584 8405
= 13710 8603
refl 13709
law 13712
subst 13711 8090 2742 8414 13713
= 13707 8418
refl 13706
law 13716
subst 13715 59 64 1729 13717
subst 13708 13709 13682 13714 13718
spec 13603 1 13609
subst 13705 13706 13682 13719 13720
= 13493 64
refl 13676
law 13723
subst 13722 531 13511 13621 13724
subst 13702 13703 13682 13721 13725
refl 13677
law 13727
subst 13701 13676 13682 13726 13728
subst 13681 13683 13629 13700 13729
refl 13678
law 13731
subst 13680 13677 13629 13730 13732
+ 1 13494
= 13495 13734
+ 13469 13677
refl 13736
law 13737
subst 13735 13469 8700 13560 13738
subst 13503 13678 13630 13733 13739
subst 13503 13630 13506 13675 13740
subst 13503 13506 13507 13627 13741
subst 13497 113 17 13502 13742
subst 13487 531 127 13492 13743
mp 13483 13484 13744
intro 13745
mp 13480 1532 13746
intro 13747
gen 13748
mp 116 1532 13749
intro 13750
dne 13751
mp 13474 1532 13752
intro 13753
gen 13754
mp 131 1532 13755
intro 13756
dne 13757
intro 13758
intro 13759
gen 13760
gen 13761
gen 13762
gen 13763
mp 158 13468 13764
intro 13765
+ 1158 1
= 13767 133
imp 13768 89
all 13769
imp 13770 89
+ 1842 1
= 13772 1158
imp 13773 89
all 13774
imp 13775 89
+ 1158 8
= 13777 133
spec 13774 8 1532
+ 1842 18
= 13780 5629
+ 7718 1
= 13780 13782
= 13780 1
+ 112 420
+ 5 13785
+ 1 13786
+ 531 113
+ 7718 5433
= 1 13789
= 13789 1
+ 13511 5629
+ 13513 13433
= 13793 1
+ 1 13785
+ 5 13795
spec 32 13785 8194
+ 420 5629
+ 5 13798
+ 568 13433
+ 17 13800
= 13801 25
= 13800 1
+ 1 1158
+ 5 1842
= 13805 8
spec 8036 112 8037
refl 13804
law 13808
subst 13806 1158 13785 13807 13809
+ 568 8
+ 5 1011
= 13811 13812
+ 575 8
+ 5 1745
= 13814 13815
all 13816
spec 34 420 1532
spec 13817 1 13818
spec 13813 112 13819
subst 13803 13804 13795 13810 13820
refl 13799
law 13822
subst 13802 13798 13795 13821 13823
+ 13513 1
+ 17 1011
= 13825 13826
spec 7831 420 7832
spec 13827 5629 13828
subst 13794 13799 13796 13824 13829
subst 13794 13796 13787 13797 13830
+ 13511 113
+ 13513 5433
= 13833 13825
refl 13832
law 13835
subst 13834 113 5629 13072 13836
+ 1 5433
= 13789 13838
refl 13788
law 13840
subst 13839 531 13511 13621 13841
subst 13791 13832 13792 13837 13842
subst 13791 13792 13787 13831 13843
subst 13790 13788 13787 13844 13841
+ 13785 13
+ 127 568
+ 13847 7883
= 13848 1
+ 1 13511
+ 112 13850
+ 5 13513
+ 127 13852
= 13853 1
+ 112 13511
+ 1 13855
+ 127 13513
+ 5 13857
= 13858 8
+ 127 25
= 13860 13419
spec 8337 5 8338
spec 13861 420 13862
refl 13856
law 13864
subst 13859 13855 13786 13863 13865
spec 8347 13511 8348
subst 13854 13856 13787 13866 13867
+ 420 13
+ 112 13869
+ 568 7883
+ 127 13871
= 13872 128
= 13871 1
+ 1 531
+ 5 7718
= 13876 8
refl 13875
law 13878
subst 13877 531 13511 13621 13879
spec 13813 5 13819
subst 13874 13875 13850 13880 13881
refl 13870
law 13883
subst 13873 13869 13850 13882 13884
+ 13847 1
+ 127 1011
= 13886 13887
+ 531 1
= 13889 8334
all 13890
spec 23 112 1532
spec 13891 420 13892
spec 13888 13 13893
subst 13849 13870 13851 13885 13894
subst 13849 13851 13787 13868 13895
+ 13785 8
+ 13847 18
= 13898 13886
refl 13897
law 13900
subst 13899 8 13 8136 13901
+ 1 18
= 13780 13903
refl 13777
law 13905
subst 13904 1158 13785 13807 13906
subst 13784 13897 13846 13902 13907
subst 13784 13846 13787 13896 13908
subst 13784 13787 13788 13845 13909
subst 13783 113 17 13502 13910
subst 13781 531 127 13492 13911
mp 13778 13779 13912
intro 13913
mp 13776 1532 13914
intro 13915
gen 13916
mp 116 1532 13917
intro 13918
dne 13919
mp 13771 1532 13920
intro 13921
gen 13922
mp 131 1532 13923
intro 13924
dne 13925
intro 13926
intro 13927
gen 13928
gen 13929
gen 13930
gen 13931
mp 145 13766 13932
intro 13933
= 8345 17
spec 12676 8 1532
+ 420 18
= 13937 1
= 13937 13
= 1 5301
subst 13940 5433 112 1532 5440
refl 112
law 13942
subst 9755 112 5433 13941 13943
+ 1 13433
+ 5301 5
= 1 13946
= 13946 1
+ 5626 5
= 13949 1
+ 5 2948
spec 32 127 8194
+ 17 531
= 13953 25
spec 8101 1 8102
refl 8346
law 13956
subst 13954 128 2948 13955 13957
+ 5626 1
+ 17 5350
= 13959 13960
spec 7831 127 7832
spec 13961 1 13962
subst 13950 8346 13951 13958 13963
subst 13950 13951 13945 13952 13964
= 13946 13
spec 8101 5 8102
refl 8652
law 13968
subst 13966 5433 13433 13967 13969
subst 13948 13442 13945 13965 13970
subst 13947 8652 13945 13971 13969
+ 127 13
+ 420 7883
= 13974 1
+ 5 5301
= 13976 8
refl 13838
law 13978
subst 13977 5433 13433 13967 13979
all 13813
spec 34 127 1532
spec 13981 1 13982
spec 8336 5 13983
subst 13975 13838 13945 13980 13984
= 13937 5350
refl 8345
law 13987
subst 13986 8 13 8136 13988
subst 13938 13973 13945 13985 13989
subst 13938 13945 8652 13972 13990
subst 13939 5433 112 13944 13991
subst 13938 113 17 13502 13992
mp 13935 13936 13993
intro 13994
mp 12678 1532 13995
intro 13996
gen 13997
mp 116 1532 13998
intro 13999
dne 14000
mp 7394 1532 14001
intro 14002
gen 14003
mp 116 1532 14004
intro 14005
dne 14006
intro 14007
intro 14008
gen 14009
gen 14010
gen 14011
mp 126 13934 14012
intro 14013
= 10534 1
spec 106 0 1532
= 10536 1
subst 14017 5 1 1532 10540
mp 14015 14016 14018
intro 14019
intro 14020
gen 14021
gen 14022
mp 111 14014 14023
intro 14024
= 10561 193
spec 100 51 1532
= 1 6
subst 14028 193 287 10580 13229
subst 10565 287 193 14029 10563
mp 14026 14027 14030
intro 14031
gen 14032
mp 103 14025 14033
intro 14034
spec 95 1 1532
spec 3 1 1532
mp 3 14036 14037
intro 14038
gen 14039
mp 98 14035 14040
intro 14041
= 10566 1
spec 90 0 1532
mp 14043 14044 10570
intro 14045
gen 14046
mp 93 14042 14047
intro 14048
* 69 193
* 5 193
* 17 14051
= 14050 14052
imp 84 14053
all 14054
* 5 1725
= 1730 14056
ind 84
* 5 0
* 17 0
= 14060 70
= 1 14059
mul0 1
law 14063
refl 1725
law 14065
subst 14062 1725 0 14064 14066
refl 14059
law 14068
subst 14061 0 1725 14067 14069
= 1 14060
mul0 5
law 14072
subst 14071 14059 0 14073 14069
subst 1655 14059 14056 14070 14074
mul0 59
law 14076
subst 1721 0 14056 14075 14077
mp 14057 14058 14078
* 404 6
= 14080 1
+ 82 69
* 404 5
+ 14083 404
= 14084 1
+ 83 69
+ 11247 404
= 14087 1
+ 59 5
* 17 14089
+ 69 17
* 112 14091
= 14092 309
* 17 6
= 1 14094
mulS 5 1
law 14096
refl 14051
law 14098
subst 14095 14051 14089 14097 14099
refl 14090
law 14101
subst 14093 14089 14051 14100 14102
= 1 14092
+ 69 1
* 112 14105
+ 11247 309
= 14106 14107
spec 8788 59 8789
spec 14108 5 14109
subst 14104 14090 14086 14110 14102
subst 14088 14090 14052 14103 14111
= 14084 10314
refl 14082
law 14114
subst 14113 82 83 1532 14115
subst 14085 14086 14052 14112 14116
mulS 69 1
law 14118
subst 14081 14082 14052 14117 14119
intro 14120
gen 14121
mp 14055 14079 14122
gen 14123
gen 14124
mp 87 14049 14125
intro 14126
+ 112 17
* 14128 5
= 14129 1
* 1 18
* 5 14128
= 14132 1
+ 1574 64
+ 8560 8584
= 14135 1
+ 70 64
+ 148 8584
+ 148 1
= 14138 14139
spec 66 1 1532
spec 65 5 14141
refl 14137
law 14143
subst 14140 64 59 14142 14144
+ 1 8584
= 14135 14146
spec 65 17 14141
refl 14134
law 14149
subst 14147 1574 70 14148 14150
subst 14136 14137 77 14145 14151
* 5 113
+ 8560 59
= 14153 14154
spec 73 17 7979
spec 14155 5 14156
subst 14133 14134 77 14152 14157
* 14128 1
* 1 14128
= 14159 14160
spec 66 18 1532
spec 14161 1 14162
subst 14130 14131 77 14158 14163
gen 14164
gen 14165
gen 14166
mp 81 14127 14167
intro 14168
* 17 13253
* 17 193
+ 69 14171
= 14170 14172
imp 72 14173
all 14174
* 5 10566
+ 59 14059
= 14176 14177
ind 72
* 17 10534
= 14180 1
= 69 1
+ 59 0
+ 69 0
= 14184 14105
refl 14183
law 14186
subst 14185 0 14059 14074 14187
= 1 14184
add0 59
law 14190
subst 14189 14183 59 14191 14187
subst 14182 14183 14177 14188 14192
= 14180 70
refl 14176
law 14195
subst 14194 10566 1 10570 14196
subst 14181 59 14177 14193 14197
mp 14178 14179 14198
* 112 13267
= 14200 1
* 17 9
s 18
* 112 14203
= 14204 1
+ 68 17
* 112 18
+ 14207 112
= 14208 1
+ 71 17
+ 404 148
+ 14211 112
= 14212 1
+ 70 17
+ 69 14214
+ 148 112
+ 404 14216
+ 404 1
= 14217 14218
* 112 6
= 1 14220
mulS 17 1
law 14222
refl 14171
law 14224
subst 14221 14171 14214 14223 14225
refl 14215
law 14227
subst 14219 14214 14171 14226 14228
+ 14211 1
+ 404 14139
= 14230 14231
+ 2622 5
+ 14233 1
+ 2622 8
= 14234 14235
all 14236
spec 23 69 1532
spec 14237 70 14238
spec 14232 17 14239
subst 14213 14215 14172 14229 14240
= 14208 5629
refl 14206
law 14243
subst 14242 68 71 1532 14244
subst 14209 14210 14172 14241 14245
mulS 17 8
law 14247
subst 14205 14206 14172 14246 14248
= 14200 309
addS 5 1
law 14251
refl 14170
law 14253
subst 14250 13253 9 14252 14254
subst 14201 14202 14172 14249 14255
intro 14256
gen 14257
mp 14175 14199 14258
gen 14259
gen 14260
mp 75 14169 14261
intro 14262
= 14051 12108
imp 65 14264
all 14265
= 1725 48
ind 65
= 14059 1
* 0 5
= 1 14270
spec 49 1 1532
refl 48
law 14273
subst 14271 48 0 14272 14274
subst 14269 0 48 14275 14064
mp 14267 14268 14276
= 14094 1
= 14091 1
+ 64 5
= 1 4764
spec 62 1 1532
spec 61 5 14282
refl 12108
law 14284
subst 14281 12108 14280 14283 14285
= 14091 42
refl 14089
law 14288
subst 14287 59 64 1532 14289
subst 14279 14280 12108 14286 14290
subst 14278 14089 12108 14291 14097
intro 14292
gen 14293
mp 14266 14277 14294
gen 14295
mp 67 14263 14296
intro 14297
* 6 193
+ 14051 193
= 14299 14300
imp 61 14301
all 14302
+ 1725 0
= 12231 14304
ind 61
= 12235 1
+ 14059 0
= 1 14308
add0 1725
law 14310
refl 14304
law 14312
subst 14309 14304 1725 14311 14313
subst 1655 1725 14304 14314 14067
subst 14307 0 14304 14315 12239
mp 14305 14306 14316
* 168 6
= 14318 1
+ 252 168
= 14320 1
+ 60 6
+ 69 5
+ 14323 168
= 14324 1
+ 60 5
s 14326
+ 14323 17
s 14328
= 14329 1
+ 14089 1
s 14331
+ 14091 5
s 14333
= 14334 1
+ 14089 193
+ 14091 6
= 14337 13255
refl 14336
law 14339
subst 14338 14089 14051 14100 14340
= 1 14337
addS 14089 1
law 14343
subst 14342 14336 14332 14344 14340
subst 14335 14336 14300 14341 14345
= 14329 193
+ 14323 1
+ 14105 5
= 14348 14349
+ 501 1
+ 14218 5
= 14351 14352
all 14353
spec 29 59 1532
spec 14354 1 14355
spec 14350 5 14356
refl 14327
law 14358
subst 14347 14326 14331 14357 14359
subst 14330 14332 14300 14346 14360
addS 60 5
law 14362
subst 14325 14327 14300 14361 14363
= 14320 13259
subst 14365 58 60 1532 12359
subst 14321 14322 14300 14364 14366
mulS 6 1
law 14368
subst 14319 12357 14300 14367 14369
intro 14370
gen 14371
mp 14303 14317 14372
gen 14373
mp 63 14298 14374
intro 14375
* 51 193
= 14377 193
imp 56 14378
all 14379
* 51 0
= 14381 0
ind 56
mul0 51
law 14384
mp 14382 14383 14385
* 51 6
= 14387 1
+ 55 51
+ 218 51
= 14390 1
+ 55 0
s 14392
+ 218 0
s 14394
= 14395 1
s 55
= 219 193
refl 14397
law 14399
subst 14398 55 1 1532 14400
= 14395 193
add0 55
law 14403
refl 14393
law 14405
subst 14402 14392 55 14404 14406
subst 14396 14397 193 14401 14407
addS 55 0
law 14409
subst 14391 14393 193 14408 14410
mulS 51 1
law 14412
subst 14388 14389 193 14411 14413
intro 14414
gen 14415
mp 14380 14386 14416
mp 57 14376 14417
intro 14418
= 7925 1
+ 1725 1
+ 14059 5
= 14422 1
= 14422 13
refl 14421
law 14425
subst 14424 1725 0 14064 14426
subst 14423 2 1 14037 14427
mulS 1 0
law 14429
subst 14420 14421 1 14428 14430
gen 14431
mp 54 14419 14432
intro 14433
* 0 193
= 14435 0
imp 49 14436
all 14437
* 0 0
= 14439 0
ind 49
mul0 0
law 14442
mp 14440 14441 14443
* 0 6
= 14445 1
+ 48 0
+ 14270 0
= 14448 1
add0 48
law 14450
subst 14449 48 0 1532 14451
mulS 0 1
law 14453
subst 14446 14447 0 14452 14454
intro 14455
gen 14456
mp 14438 14444 14457
mp 50 14434 14458
intro 14459
= 113 25
imp 14461 3318
= 128 8
= 127 5
imp 14463 14464
all 14465
spec 40 17 1532
spec 14466 5 14467
spec 14462 1 14468
= 135 1
= 13315 1
spec 14 5 10562
subst 14471 13 8 14472 1532
subst 14470 42 8 14473 13351
mp 36 14469 14474
intro 14475
gen 14476
gen 14477
gen 14478
mp 47 14460 14479
intro 14480
+ 17 193
= 14482 13253
imp 14483 37
imp 38 14484
all 14485
= 10534 10566
imp 14487 104
ind 38
subst 14017 10566 1 10570 1532
subst 3174 10534 1 14490 13272
intro 14491
mp 14488 14489 14492
= 13310 9
inj 25 8
law 14495
+ 112 6
= 14497 1
subst 14498 13253 9 14252 1532
= 1 14497
addS 17 1
law 14501
refl 14482
law 14503
subst 14500 14482 13310 14502 14504
subst 13313 14482 9 14499 14505
mp 14494 14496 14506
mp 36 1532 14507
intro 14508
intro 14509
gen 14510
mp 14486 14493 14511
gen 14512
gen 14513
mp 41 14481 14514
intro 14515
+ 112 18
= 14517 1
+ 14128 5
= 14519 1
+ 7883 1
+ 17 112
+ 14522 1
= 14523 8630
spec 7831 17 7832
spec 14524 1 14525
= 14519 13
spec 5630 5 5631
refl 19
law 14529
subst 14527 18 7883 14528 14530
subst 14520 14521 31 14526 14531
= 1 14519
+ 14128 1
= 14534 8629
spec 8654 5 8655
spec 14535 1 14536
subst 14533 19 20 14537 14530
subst 14518 19 31 14532 14538
gen 14539
gen 14540
gen 14541
mp 35 14516 14542
intro 14543
+ 17 13
+ 135 17
= 1 14546
spec 8654 1 8655
spec 7830 5 14548
refl 26
law 14550
subst 14547 26 14545 14549 14551
= 14517 113
refl 20
law 14554
subst 14553 8 13 8136 14555
subst 14518 14545 26 14552 14556
subst 14520 20 26 14557 14537
gen 14558
gen 14559
gen 14560
mp 30 14544 14561
intro 14562
+ 18 193
+ 17 13253
= 14564 14565
imp 21 14566
all 14567
+ 8 0
+ 5 10566
= 14569 14570
ind 21
+ 18 0
= 14573 1
= 18 25
= 1 10534
refl 10566
law 14577
subst 14576 10566 1 10570 14578
refl 8
law 14580
subst 14575 1 10566 14579 14581
add0 8
law 14583
subst 14574 8 14570 14582 14584
mp 14571 14572 14585
+ 14128 6
= 14587 1
s 19
s 14519
= 14590 1
s 20
s 14517
= 14593 1
+ 17 9
+ 112 14203
= 14596 113
= 1 13267
subst 14598 13253 9 14252 13283
refl 14595
law 14600
subst 14597 9 13253 14599 14601
= 1 14596
addS 17 8
law 14604
subst 14603 14595 14592 14605 14601
subst 14594 14595 14565 14602 14606
= 14590 193
refl 14589
law 14609
subst 14608 19 20 1532 14610
subst 14591 14592 14565 14607 14611
addS 18 1
law 14613
subst 14588 14589 14565 14612 14614
intro 14615
gen 14616
mp 14568 14586 14617
gen 14618
gen 14619
mp 24 14563 14620
intro 14621
= 13253 10504
imp 14 14623
all 14624
= 10566 2
ind 14
+ 0 5
= 1 14628
refl 2
law 14630
subst 14629 2 1 14037 14631
subst 14015 1 2 14632 10570
mp 14626 14627 14633
= 14203 1
s 13
= 1 10507
spec 11 1 1532
spec 10 5 14638
subst 14637 10504 14636 14639 10582
= 14203 193
refl 9
law 14642
subst 14641 8 13 1532 14643
subst 14635 14636 10504 14640 14644
subst 13268 9 10504 14645 14252
intro 14646
gen 14647
mp 14625 14634 14648
gen 14649
mp 16 14622 14650
intro 14651
+ 6 193
s 13253
= 14653 14654
imp 10 14655
all 14656
+ 193 0
= 14658 10567
ind 10
+ 6 0
= 14661 1
subst 13206 1 10566 14579 13229
add0 193
law 14664
subst 14662 193 10567 14663 14665
mp 14659 14660 14666
+ 168 6
= 14668 1
s 7
s 10510
= 14671 1
s 9
s 14203
= 14674 193
refl 14673
law 14676
subst 14675 9 13253 14599 14677
= 14671 193
refl 14670
law 14680
subst 14679 7 9 1532 14681
subst 14672 14673 14654 14678 14682
addS 6 1
law 14684
subst 14669 14670 14654 14683 14685
intro 14686
gen 14687
mp 14657 14667 14688
gen 14689
mp 12 14652 14690
intro 14691
+ 0 193
= 14693 193
imp 3 14694
all 14695
+ 0 0
= 14697 0
ind 3
add0 0
law 14700
mp 14698 14699 14701
+ 0 6
= 14703 1
s 2
s 14628
= 14706 193
refl 14705
law 14708
subst 14707 2 1 1532 14709
addS 0 1
law 14711
subst 14704 14705 193 14710 14712
intro 14713
gen 14714
mp 14696 14702 14715
mp 4 14692 14716"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))) :=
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
