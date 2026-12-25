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
* 2 0
s 3
v n0
+ 4 5
= 6 0
bot
imp 7 8
all 9
imp 10 8
= 5 0
imp 11 12
+ 0 5
= 14 3
imp 15 8
all 16
imp 17 8
v n3
+ 0 19
= 20 3
+ 2 5
v n1
* 1 23
s 24
= 22 25
imp 26 8
all 27
imp 28 8
v n2
* 5 25
+ 31 1
= 30 32
imp 33 8
all 34
imp 35 8
imp 36 8
imp 29 37
imp 38 8
s 30
+ 40 5
= 41 3
imp 42 8
all 43
imp 44 8
s 23
+ 46 5
* 40 19
s 48
= 47 49
imp 50 8
all 51
imp 52 8
v n4
* 5 49
+ 55 23
= 54 56
imp 57 8
all 58
imp 59 8
imp 60 8
imp 53 61
imp 62 8
* 40 23
s 64
+ 65 5
s 40
* 67 19
s 68
= 66 69
imp 70 8
all 71
imp 72 8
* 5 69
+ 74 64
= 54 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
imp 63 82
imp 45 83
all 84
all 85
v n5
s 87
+ 88 5
* 4 23
s 90
= 89 91
imp 92 8
all 93
imp 94 8
* 5 91
+ 96 87
= 30 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
imp 104 8
imp 86 105
imp 106 8
imp 107 8
imp 39 108
imp 109 8
imp 110 8
all 111
imp 112 8
imp 113 8
all 114
imp 115 8
= 41 0
imp 117 8
all 118
imp 119 8
imp 120 83
all 121
all 122
s 54
+ 124 5
= 125 25
imp 126 8
all 127
imp 128 8
+ 31 54
= 30 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 129 135
imp 136 8
imp 137 8
imp 123 138
imp 139 8
imp 140 8
imp 39 141
imp 142 8
imp 143 8
all 144
imp 145 8
imp 146 8
all 147
imp 148 8
v n8
= 41 150
imp 151 8
all 152
imp 153 8
imp 154 83
all 155
all 156
s 19
+ 158 5
v n6
s 160
* 161 23
s 162
= 159 163
imp 164 8
all 165
imp 166 8
* 5 163
+ 168 19
= 30 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 157 177
imp 178 8
imp 179 8
imp 39 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
all 186
imp 187 8
* 23 5
* 189 54
= 190 30
imp 191 8
imp 188 192
imp 193 8
imp 194 8
imp 149 195
imp 196 8
imp 197 8
imp 116 198
imp 199 8
imp 200 8
imp 21 201
imp 202 8
imp 203 8
all 204
imp 205 8
imp 206 8
all 207
imp 208 8
imp 209 8
all 210
imp 211 8
imp 212 8
all 213
imp 214 8
imp 18 215
imp 216 8
imp 13 217
imp 218 8
= 5 1
imp 219 220
all 221"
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
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 7 0
imp 1446 89
all 1447
imp 1448 89
= 51 0
imp 1449 1450
+ 0 112
= 1452 127
= 169 798
imp 1454 89
all 1455
imp 1456 89
imp 1457 297
all 1458
all 1459
* 1022 5
s 1461
= 1046 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 446
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 258 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 637 245
imp 1488 89
all 1489
imp 1490 89
+ 250 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 300 1500
imp 1501 89
imp 1502 89
imp 258 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
* 59 51
= 1512 17
imp 1513 89
imp 1146 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1487 1520
imp 1521 89
imp 1522 89
imp 1453 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 97 1537
imp 1538 89
imp 1451 1539
imp 1540 89
all 1541
* 242 0
s 1543
+ 1544 1
= 1545 0
imp 1546 89
all 1547
imp 1548 89
imp 1549 1450
= 2 1543
imp 1551 89
all 1552
imp 1553 89
= 1452 1543
= 169 1543
imp 1556 89
all 1557
imp 1558 89
imp 1559 297
all 1560
all 1561
* 1544 5
s 1563
= 1046 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 446
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 89
imp 1562 1578
imp 1579 89
imp 1580 89
imp 258 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 1520
imp 1590 89
imp 1591 89
imp 1555 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1554 1606
imp 1607 89
imp 1550 1608
imp 1609 89
imp 1549 191
imp 1511 1272
imp 1612 89
imp 1613 89
imp 1589 1614
imp 1615 89
imp 1616 89
imp 1555 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1554 1631
imp 1632 89
imp 1611 1633
imp 1634 89
imp 1549 1306
imp 1511 1378
imp 1637 89
imp 1638 89
imp 1589 1639
imp 1640 89
imp 1641 89
imp 1555 1642
imp 1643 89
imp 1644 89
all 1645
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
imp 1554 1656
imp 1657 89
imp 1636 1658
imp 1659 89
imp 1635 104
imp 1660 1661
all 1662
= 1545 112
imp 1664 89
all 1665
imp 1666 89
imp 1667 1306
= 113 1543
imp 1669 89
all 1670
imp 1671 89
= 1312 1543
imp 1589 1381
imp 1674 89
imp 1675 89
imp 1673 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1672 1690
imp 1691 89
imp 1668 1692
imp 1693 89
imp 1667 191
imp 1589 1406
imp 1696 89
imp 1697 89
imp 1673 1698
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
imp 1672 1712
imp 1713 89
imp 1695 1714
imp 1715 89
imp 1716 104
imp 1694 1717
all 1718
all 1719
hyp
spec 1432 1543 1721
spec 1720 0 1722
spec 1663 1 1723
spec 1662 51 1724
mp 1635 1725 1721
spec 1541 1543 1721
mp 1610 1726 1727
intro 1728
gen 1729
intro 1730
spec 892 1 1721
imp 262 1450
= 2 17
imp 1734 89
all 1735
imp 1736 89
= 1452 446
= 1046 1224
imp 1739 89
all 1740
imp 1741 89
+ 1229 446
= 17 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 1750 89
imp 1221 1751
imp 1752 89
imp 1753 89
imp 258 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 1520
imp 1763 89
imp 1764 89
imp 1738 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1737 1779
imp 1780 89
imp 1733 1781
imp 1782 89
* 55 51
= 1784 1
+ 0 5
= 1786 5
+ 0 17
= 1788 17
= 1784 5
= 740 0
imp 1791 89
all 1792
imp 1793 89
imp 1794 1450
= 2 112
imp 1796 89
all 1797
imp 1798 89
= 1452 590
imp 1214 1520
imp 1801 89
imp 1802 89
imp 1800 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1799 1817
imp 1818 89
imp 1795 1819
imp 1820 89
imp 1790 1821
imp 978 1822
imp 312 1823
imp 1016 1824
imp 1789 1825
= 1452 112
= 1046 1121
imp 1828 89
all 1829
imp 1830 89
+ 1126 446
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 1839 89
imp 1119 1840
imp 1841 89
imp 1842 89
imp 258 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
= 637 0
imp 1852 89
all 1853
imp 1854 89
imp 1855 1450
= 2 127
imp 1857 89
all 1858
imp 1859 89
= 1452 597
imp 1348 1520
imp 1862 89
imp 1863 89
imp 1861 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1860 1878
imp 1879 89
imp 1856 1880
imp 1881 89
imp 1513 1882
imp 1146 1883
imp 1511 1884
imp 1851 1885
imp 1827 1886
all 1887
+ 0 127
= 1889 127
= 740 1462
imp 1891 89
all 1892
imp 1893 89
+ 1467 112
= 17 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1894 1900
imp 1901 89
imp 1902 89
imp 1460 1903
imp 1904 89
imp 1905 89
imp 258 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
= 1046 0
imp 1915 89
all 1916
imp 1917 89
imp 1918 1450
= 2 446
imp 1920 89
all 1921
imp 1922 89
= 1452 765
= 169 1047
imp 1925 89
all 1926
imp 1927 89
imp 1928 297
all 1929
all 1930
s 1179
* 1932 5
s 1933
= 1046 1934
imp 1935 89
all 1936
imp 1937 89
* 1 1934
+ 1939 446
= 17 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
imp 1947 89
imp 1931 1948
imp 1949 89
imp 1950 89
imp 258 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 1520
imp 1960 89
imp 1961 89
imp 1924 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1923 1976
imp 1977 89
imp 1919 1978
imp 1979 89
imp 1513 1980
imp 1914 1981
imp 1511 1982
imp 1487 1983
imp 1890 1984
all 1985
all 1986
+ 848 1
= 1988 0
imp 1989 89
all 1990
imp 1991 89
imp 1992 1450
= 2 590
imp 1994 89
all 1995
imp 1996 89
= 1452 798
= 1046 1087
imp 1999 89
all 2000
imp 2001 89
+ 1092 446
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1083 2011
imp 2012 89
imp 2013 89
imp 258 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 1520
imp 2023 89
imp 2024 89
imp 1998 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 1997 2039
imp 2040 89
imp 1993 2041
imp 2042 89
imp 1513 2043
imp 1146 2044
imp 1511 2045
imp 1762 2046
imp 1738 2047
all 2048
all 2049
all 2050
= 1023 0
imp 2052 89
all 2053
imp 2054 89
imp 2055 1028
= 2 597
imp 2057 89
all 2058
imp 2059 89
= 1452 1036
imp 1511 1152
imp 2062 89
imp 2063 89
imp 1075 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2060 2081
imp 2082 89
imp 2056 2083
imp 2084 89
imp 1251 2085
imp 1146 2086
imp 1511 2087
imp 1214 2088
imp 1800 2089
all 2090
all 2091
all 2092
all 2093
= 1177 597
+ 1222 1
= 2096 590
imp 2097 89
all 2098
imp 2099 89
imp 2100 1028
= 1030 765
imp 2102 89
all 2103
imp 2104 89
= 1035 1179
v n16
= 169 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 297
all 2112
all 2113
s 1076
* 2115 5
s 2116
= 1046 2117
imp 2118 89
all 2119
imp 2120 89
* 1 2117
+ 2122 446
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2130 89
imp 2114 2131
imp 2132 89
imp 2133 89
imp 258 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 1155
imp 2143 89
imp 2144 89
imp 2106 2145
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
imp 2156 89
all 2157
imp 2158 89
imp 2105 2159
imp 2160 89
imp 2101 2161
imp 2162 89
imp 1251 2163
imp 1146 2164
imp 1249 2165
imp 1348 2166
imp 2095 2167
all 2168
all 2169
all 2170
all 2171
all 2172
spec 1444 5 1721
spec 2173 0 2174
spec 2094 51 2175
spec 2051 5 2176
spec 1987 1 2177
spec 1888 51 2178
spec 1826 1 2179
spec 3 5 1721
mp 1787 2180 2181
mp 847 2182 1721
mp 312 2183 1721
mp 847 2184 1721
* 244 51
= 2186 1
spec 53 1 1721
= 2186 52
spec 56 1 1721
refl 1784
law 2191
subst 2189 55 1 2190 2192
subst 2187 52 1 2188 2193
mp 1785 2185 2194
mp 1783 1721 2195
intro 2196
gen 2197
mp 891 1732 2198
intro 2199
dne 2200
gen 2201
mp 1542 1731 2202
intro 2203
= 1023 597
imp 2205 89
all 2206
imp 2207 89
spec 181 590 1721
= 2096 597
imp 2210 89
all 2211
imp 2212 89
+ 597 1
= 2214 5
imp 2215 89
all 2216
imp 2217 89
= 2096 5
imp 2219 89
all 2220
imp 2221 89
imp 2218 2222
imp 2213 2223
+ 1187 1
= 2225 17
imp 2226 89
all 2227
imp 2228 89
= 2225 5
imp 2230 89
all 2231
imp 2232 89
imp 108 2233
imp 2229 2234
all 2235
spec 125 848 1721
spec 2236 446 2237
spec 2224 590 2238
mp 1027 2239 1721
spec 1032 112 1721
mp 1178 2241 1721
intro 2242
mp 1034 2240 2243
mp 2208 2209 2244
intro 2245
dne 2246
intro 2247
mp 1029 1721 2248
+ 765 590
= 2250 798
= 637 1934
imp 2252 89
all 2253
imp 2254 89
+ 1939 127
= 17 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 2263 89
imp 1931 2264
imp 2265 89
imp 2266 89
imp 258 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 740 1189
imp 2276 89
all 2277
imp 2278 89
+ 1194 112
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
imp 2287 89
imp 1186 2288
imp 2289 89
imp 2290 89
imp 258 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
* 59 597
= 2300 17
imp 2301 89
imp 2299 2302
imp 2303 89
imp 2304 89
imp 2275 2305
imp 2306 89
imp 2307 89
imp 2022 2308
imp 2309 89
imp 2310 89
imp 2251 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
spec 1170 112 1721
+ 597 446
= 2324 765
= 1023 1934
imp 2326 89
all 2327
imp 2328 89
+ 1939 597
= 17 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
imp 2337 89
imp 1931 2338
imp 2339 89
imp 2340 89
imp 258 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
= 637 1323
imp 2350 89
all 2351
imp 2352 89
+ 1328 127
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
imp 2361 89
imp 1320 2362
imp 2363 89
imp 2364 89
imp 258 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
= 740 1224
imp 2374 89
all 2375
imp 2376 89
+ 1229 112
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 1221 2386
imp 2387 89
imp 2388 89
imp 258 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
* 59 590
= 2398 127
imp 2399 89
imp 2397 2400
imp 2401 89
imp 2402 89
imp 2373 2403
imp 2404 89
imp 2405 89
imp 2349 2406
imp 2407 89
imp 2408 89
imp 2325 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
spec 2320 17 1721
+ 590 127
= 2419 597
= 1988 1323
imp 2421 89
all 2422
imp 2423 89
+ 1328 590
= 17 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2424 2430
imp 2431 89
imp 2432 89
imp 1320 2433
imp 2434 89
imp 2435 89
imp 258 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
* 70 446
= 2445 112
imp 2446 89
imp 1914 2447
imp 2448 89
imp 2449 89
imp 1214 2450
imp 2451 89
imp 2452 89
imp 2444 2453
imp 2454 89
imp 2455 89
imp 2420 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
spec 2415 5 1721
spec 2459 1 1721
mp 1178 1721 1721
mp 1214 1721 1721
mp 1249 1721 1721
mp 1146 1721 1721
mp 1251 2467 1721
intro 2468
mp 1271 2466 2469
intro 2470
mp 1274 2465 2471
intro 2472
mp 1277 2464 2473
intro 2474
mp 1280 2463 2475
intro 2476
mp 2461 2462 2477
intro 2478
mp 2417 2418 2479
intro 2480
mp 2322 2323 2481
intro 2482
intro 2483
mp 1173 2249 2484
intro 2485
intro 2486
intro 2487
intro 2488
intro 2489
intro 2490
gen 2491
gen 2492
gen 2493
gen 2494
gen 2495
gen 2496
gen 2497
mp 1445 2204 2498
intro 2499
imp 1305 89
= 1046 5
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
= 8 446
imp 2507 89
all 2508
imp 2509 89
imp 2506 2510
spec 240 112 1721
spec 2511 17 2512
mp 2501 2513 1721
imp 2397 89
all 2515
spec 892 127 1721
= 112 17
= 127 112
imp 1146 89
all 2520
spec 892 17 1721
= 446 127
= 69 193
imp 2524 89
all 2525
= 59 0
imp 2527 89
spec 198 59 1721
= 0 59
= 0 1
imp 2531 89
imp 326 2532
spec 189 0 1721
spec 2533 59 2534
= 313 148
imp 2536 89
all 2537
imp 2538 89
imp 326 2539
imp 571 2540
spec 333 5 1721
spec 2541 1 2542
= 740 1323
imp 2544 89
all 2545
imp 2546 89
+ 1328 112
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
imp 2555 89
imp 1320 2556
imp 2557 89
imp 2558 89
imp 258 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 326
spec 991 590 1721
spec 2568 5 2569
mp 1372 2570 1721
mp 322 2543 2571
imp 1914 326
spec 991 112 1721
spec 2573 1 2574
mp 1146 2575 1721
mp 326 2572 2576
mp 330 2535 2577
= 1 69
refl 59
law 2580
subst 2579 59 0 1721 2581
mp 2530 2578 2582
intro 2583
mp 2528 2529 2584
= 590 446
* 590 193
* 446 193
= 2587 2588
* 597 193
= 2590 2587
= 597 590
imp 2591 2592
* 765 193
= 2594 221
= 765 5
imp 2595 2596
all 2597
spec 229 590 1721
spec 2598 446 2599
spec 2593 1 2600
* 597 1
* 590 1
= 2602 2603
* 597 430
= 2605 1
* 69 590
* 446 69
* 430 597
= 2609 1
= 127 1
* 69 446
* 430 590
= 2613 1
* 17 446
* 5 2615
* 590 430
= 1 2617
= 2617 1
* 5 17
* 446 2620
* 17 112
* 590 2622
= 2623 1
* 446 17
* 5 2625
* 590 112
* 17 2627
= 2628 70
* 1 590
= 2603 2630
spec 66 446 1721
spec 2631 17 2632
refl 2626
law 2634
subst 2629 2625 2615 2633 2635
* 5 446
* 2637 17
* 17 590
* 2639 1
* 17 2603
= 2640 2641
* 148 1
* 112 59
= 2643 2644
all 2645
spec 86 5 1721
spec 2646 446 2647
spec 2642 17 2648
* 446 5
* 2650 17
* 590 17
* 2652 112
* 1 112
= 2653 2654
spec 2631 5 2632
refl 2651
law 2657
subst 2655 2650 2637 2656 2658
= 1 2653
* 2652 1
* 590 70
= 2661 2662
* 597 5
* 2664 1
* 597 59
= 2665 2666
all 2667
spec 86 446 1721
spec 2668 5 2669
spec 2663 17 2670
subst 2660 2651 2621 2671 2658
subst 2624 2651 2638 2659 2672
subst 2624 2638 2626 2649 2673
subst 2624 2626 2616 2636 2674
= 2617 2603
= 335 2654
spec 66 17 1721
spec 2677 5 2678
refl 2608
law 2680
subst 2676 69 2620 2679 2681
subst 2619 2621 2616 2675 2682
subst 2618 2608 2616 2683 2681
* 2620 446
* 2622 1
* 17 335
= 2686 2687
spec 2646 17 2647
spec 2688 446 2689
= 2613 2630
refl 2612
law 2692
subst 2691 69 2620 2679 2693
subst 2614 2685 2616 2690 2694
subst 2614 2616 2608 2684 2695
= 1 2613
= 637 1462
imp 2698 89
all 2699
imp 2700 89
+ 1467 127
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 2709 89
imp 1460 2710
imp 2711 89
imp 2712 89
imp 258 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 1988 1934
imp 2722 89
all 2723
imp 2724 89
+ 1939 590
= 17 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 2733 89
imp 1931 2734
imp 2735 89
imp 2736 89
imp 258 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
+ 597 127
= 2746 765
= 2225 765
imp 2748 89
all 2749
imp 2750 89
= 446 0
imp 2751 2752
+ 765 1
= 2754 798
imp 2755 89
all 2756
imp 2757 89
+ 1179 112
= 2759 1084
v n17
= 169 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 297
all 2766
all 2767
s 1038
* 2769 5
s 2770
= 1046 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 446
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 89
imp 2768 2785
imp 2786 89
imp 2787 89
imp 258 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
= 637 2117
imp 2797 89
all 2798
imp 2799 89
+ 2122 127
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2800 2806
imp 2807 89
imp 2808 89
imp 2114 2809
imp 2810 89
imp 2811 89
imp 258 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
* 59 798
= 2821 17
imp 2822 89
imp 1146 2823
imp 2824 89
imp 2825 89
imp 2820 2826
imp 2827 89
imp 2828 89
imp 2796 2829
imp 2830 89
imp 2831 89
imp 2760 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2758 2846
imp 2847 89
imp 2753 2848
imp 2849 89
+ 1321 1
= 2851 798
imp 2852 89
all 2853
imp 2854 89
= 590 0
imp 2855 2856
+ 798 1
= 2858 1036
imp 2859 89
all 2860
imp 2861 89
+ 1084 112
= 2863 1047
v n18
= 169 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 297
all 2870
all 2871
s 2107
* 2873 5
s 2874
= 1046 2875
imp 2876 89
all 2877
imp 2878 89
* 1 2875
+ 2880 446
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2879 2886
imp 2887 89
imp 2888 89
imp 2872 2889
imp 2890 89
imp 2891 89
imp 258 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
= 637 2771
imp 2901 89
all 2902
imp 2903 89
+ 2776 127
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2904 2910
imp 2911 89
imp 2912 89
imp 2768 2913
imp 2914 89
imp 2915 89
imp 258 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
* 59 1036
= 2925 17
imp 2926 89
imp 1146 2927
imp 2928 89
imp 2929 89
imp 2924 2930
imp 2931 89
imp 2932 89
imp 2900 2933
imp 2934 89
imp 2935 89
imp 2864 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2862 2950
imp 2951 89
imp 2857 2952
imp 2953 89
+ 765 446
= 2955 798
= 1023 1087
imp 2957 89
all 2958
imp 2959 89
+ 1092 597
= 17 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2960 2966
imp 2967 89
imp 2968 89
imp 1083 2969
imp 2970 89
imp 2971 89
imp 258 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
* 335 590
= 2981 127
imp 2397 2982
imp 2745 2983
imp 2980 2984
imp 2956 2985
imp 2954 2986
+ 1932 1
= 2988 1036
imp 2989 89
all 2990
imp 2991 89
= 597 0
imp 2992 2993
+ 1036 1
= 2995 1179
imp 2996 89
all 2997
imp 2998 89
+ 1047 112
= 3000 1076
v n19
= 169 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 297
all 3007
all 3008
s 2761
* 3010 5
s 3011
= 1046 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 446
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
imp 3025 89
imp 3009 3026
imp 3027 89
imp 3028 89
imp 258 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
= 637 2875
imp 3038 89
all 3039
imp 3040 89
+ 2880 127
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3041 3047
imp 3048 89
imp 3049 89
imp 2872 3050
imp 3051 89
imp 3052 89
imp 258 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
* 59 1179
= 3062 17
imp 3063 89
imp 1146 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 89
imp 3037 3070
imp 3071 89
imp 3072 89
imp 3001 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 2999 3087
imp 3088 89
imp 2994 3089
imp 3090 89
+ 798 590
= 3092 1036
= 2096 1050
imp 3094 89
all 3095
imp 3096 89
+ 1055 765
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 3105 89
imp 1045 3106
imp 3107 89
imp 3108 89
imp 258 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
= 2300 446
imp 2299 3118
imp 1112 3119
imp 3117 3120
imp 3093 3121
imp 3091 3122
all 3123
+ 1085 1
= 3125 1179
imp 3126 89
all 3127
imp 3128 89
= 765 0
imp 3129 3130
+ 1179 1
= 3132 1084
imp 3133 89
all 3134
imp 3135 89
+ 1076 112
= 3137 1038
v n20
= 169 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 297
all 3144
all 3145
s 2865
* 3147 5
s 3148
= 1046 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 446
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3146 3163
imp 3164 89
imp 3165 89
imp 258 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
= 637 3012
imp 3175 89
all 3176
imp 3177 89
+ 3017 127
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 3186 89
imp 3009 3187
imp 3188 89
imp 3189 89
imp 258 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
* 59 1084
= 3199 17
imp 3200 89
imp 1146 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3206 89
imp 3174 3207
imp 3208 89
imp 3209 89
imp 3138 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3136 3224
imp 3225 89
imp 3131 3226
imp 3227 89
+ 1036 597
= 3229 1179
= 637 1050
imp 3231 89
all 3232
imp 3233 89
+ 1055 127
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 1045 3243
imp 3244 89
imp 3245 89
imp 258 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 2567 1148
imp 3254 3255
imp 2142 3256
imp 3230 3257
imp 3228 3258
all 3259
all 3260
+ 1048 1
= 3262 1084
imp 3263 89
all 3264
imp 3265 89
= 798 0
imp 3266 3267
+ 1084 1
= 3269 1047
imp 3270 89
all 3271
imp 3272 89
+ 1038 112
= 3274 2107
v n21
= 169 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 297
all 3281
all 3282
s 3002
* 3284 5
s 3285
= 1046 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 446
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
imp 3299 89
imp 3283 3300
imp 3301 89
imp 3302 89
imp 258 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
= 637 3149
imp 3312 89
all 3313
imp 3314 89
+ 3154 127
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3315 3321
imp 3322 89
imp 3323 89
imp 3146 3324
imp 3325 89
imp 3326 89
imp 258 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
* 59 1047
= 3336 17
imp 3337 89
imp 1146 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
imp 3343 89
imp 3311 3344
imp 3345 89
imp 3346 89
imp 3275 3347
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
imp 3273 3361
imp 3362 89
imp 3268 3363
imp 3364 89
imp 1146 2822
imp 2820 3366
imp 2796 3367
imp 2760 3368
imp 3365 3369
all 3370
all 3371
all 3372
+ 2115 1
= 3374 1047
imp 3375 89
all 3376
imp 3377 89
imp 3378 1028
+ 1047 1
= 3380 1076
imp 3381 89
all 3382
imp 3383 89
+ 2107 112
= 3385 2761
v n22
= 169 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 297
all 3392
all 3393
s 3139
* 3395 5
s 3396
= 1046 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 446
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
imp 3410 89
imp 3394 3411
imp 3412 89
imp 3413 89
imp 258 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
= 637 3286
imp 3423 89
all 3424
imp 3425 89
+ 3291 127
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 3434 89
imp 3283 3435
imp 3436 89
imp 3437 89
imp 258 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 1152
imp 3447 89
imp 3448 89
imp 3422 3449
imp 3450 89
imp 3451 89
imp 3386 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3384 3466
imp 3467 89
imp 3379 3468
imp 3469 89
imp 2924 1252
imp 2900 3471
imp 2864 3472
imp 3470 3473
all 3474
all 3475
all 3476
all 3477
+ 2769 1
= 3479 590
imp 3480 89
all 3481
imp 3482 89
imp 3483 1028
= 1030 1038
imp 3485 89
all 3486
imp 3487 89
= 1035 2865
v n23
= 169 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 297
all 3495
all 3496
s 3276
* 3498 5
s 3499
= 1046 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 446
= 17 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
imp 3513 89
imp 3497 3514
imp 3515 89
imp 3516 89
imp 258 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 1155
imp 3526 89
imp 3527 89
imp 3489 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3488 3542
imp 3543 89
imp 3484 3544
imp 3545 89
= 1177 1076
imp 3037 1253
imp 3547 3548
imp 3546 3549
all 3550
all 3551
all 3552
all 3553
all 3554
spec 1262 765 1721
spec 3555 597 3556
spec 3478 446 3557
spec 3373 127 3558
spec 3261 112 3559
spec 3124 17 3560
spec 2987 5 3561
mp 2850 3562 1721
mp 2747 3563 1721
mp 2745 3564 1721
mp 1348 3565 1721
mp 2721 3566 1721
subst 2697 2612 112 3567 2693
subst 2611 2612 2608 2696 3568
imp 2751 2856
imp 2820 2930
imp 3571 89
imp 3572 89
imp 2796 3573
imp 3574 89
imp 3575 89
imp 2760 3576
imp 3577 89
imp 3578 89
all 3579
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
imp 2758 3590
imp 3591 89
imp 3570 3592
imp 3593 89
imp 2855 2993
imp 2924 3067
imp 3596 89
imp 3597 89
imp 2900 3598
imp 3599 89
imp 3600 89
imp 2864 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 2862 3615
imp 3616 89
imp 3595 3617
imp 3618 89
* 335 597
= 3620 127
imp 2397 3621
imp 2745 3622
imp 2980 3623
imp 2956 3624
imp 3619 3625
imp 2992 3130
imp 3061 3204
imp 3628 89
imp 3629 89
imp 3037 3630
imp 3631 89
imp 3632 89
imp 3001 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 2999 3647
imp 3648 89
imp 3627 3649
imp 3650 89
= 1147 446
imp 2299 3652
imp 1112 3653
imp 3117 3654
imp 3093 3655
imp 3651 3656
all 3657
imp 3129 3267
imp 3198 3341
imp 3660 89
imp 3661 89
imp 3174 3662
imp 3663 89
imp 3664 89
imp 3138 3665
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
imp 3136 3679
imp 3680 89
imp 3659 3681
imp 3682 89
imp 2567 2822
imp 3254 3684
imp 2142 3685
imp 3230 3686
imp 3683 3687
all 3688
all 3689
= 1036 0
imp 3266 3691
* 59 1076
= 3693 17
imp 3694 89
imp 1146 3695
imp 3696 89
imp 3697 89
imp 3335 3698
imp 3699 89
imp 3700 89
imp 3311 3701
imp 3702 89
imp 3703 89
imp 3275 3704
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
imp 3273 3718
imp 3719 89
imp 3692 3720
imp 3721 89
imp 1146 2926
imp 2820 3723
imp 2796 3724
imp 2760 3725
imp 3722 3726
all 3727
all 3728
all 3729
spec 3478 590 3557
spec 3730 127 3731
spec 3690 112 3732
spec 3658 17 3733
spec 3626 5 3734
mp 3594 3735 1721
mp 2747 3736 1721
mp 2745 3737 1721
mp 1348 3738 1721
mp 2721 3739 1721
subst 2610 112 2608 3569 3740
* 5 2639
= 1 2609
* 2620 590
spec 2688 590 2689
* 1 597
= 2609 3746
refl 2607
law 3748
subst 3747 69 2620 2679 3749
subst 2610 3744 3742 3745 3750
subst 3743 2607 3742 3751 3749
* 590 2620
* 597 2622
= 3754 1
* 5 2652
* 597 112
* 17 3757
= 3758 70
= 2602 3746
spec 66 590 1721
spec 3760 17 3761
refl 3756
law 3763
subst 3759 2652 2639 3762 3764
* 5 590
* 3766 17
* 17 597
* 3768 1
* 17 2602
= 3769 3770
spec 2646 590 2647
spec 3771 17 3772
* 590 5
* 3774 17
* 597 17
* 3776 112
= 3777 2654
spec 3760 5 3761
refl 3775
law 3780
subst 3778 3774 3766 3779 3781
= 1 3777
* 3776 1
* 597 70
= 3784 3785
* 765 5
* 3787 1
* 765 59
= 3788 3789
all 3790
spec 86 590 1721
spec 3791 5 3792
spec 3786 17 3793
subst 3783 3775 3753 3794 3781
subst 3755 3775 3767 3782 3795
subst 3755 3767 3756 3773 3796
subst 3755 3756 3742 3765 3797
= 2605 2602
* 590 69
refl 3800
law 3801
subst 3799 69 2620 2679 3802
subst 2606 3753 3742 3798 3803
subst 2606 3742 2607 3752 3804
subst 2606 2607 2608 3741 3805
subst 2604 69 193 1721 3806
mp 2589 2601 3807
mp 2586 1721 3808
intro 3809
gen 3810
mp 2526 2585 3811
intro 3812
dne 3813
mp 2523 1721 3814
intro 3815
gen 3816
mp 2521 2522 3817
intro 3818
dne 3819
mp 2519 1721 3820
intro 3821
gen 3822
mp 2516 2517 3823
intro 3824
dne 3825
mp 2518 1721 3826
intro 3827
gen 3828
mp 2516 2517 3829
intro 3830
dne 3831
mp 37 1721 3832
intro 3833
gen 3834
mp 1310 2514 3835
intro 3836
dne 3837
mp 104 1721 3838
intro 3839
= 17 1
= 1 5
= 1046 127
imp 3843 89
all 3844
imp 3845 89
imp 3846 191
= 128 446
imp 3848 89
all 3849
imp 3850 89
+ 597 112
= 3852 765
imp 2373 1272
imp 3854 89
imp 3855 89
imp 1959 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3851 3873
imp 3874 89
imp 3847 3875
imp 3876 89
imp 3877 191
imp 3846 3878
= 1988 17
imp 3880 89
all 3881
imp 3882 89
imp 3883 191
= 25 590
imp 3885 89
all 3886
imp 3887 89
= 1177 798
imp 2022 1275
imp 3890 89
imp 3891 89
imp 3889 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3888 3906
imp 3907 89
imp 3884 3908
imp 3909 89
imp 3910 191
imp 3883 3911
all 3912
spec 1300 112 1721
spec 3913 17 3914
spec 3879 1 3915
mp 1305 3916 1721
mp 1427 3917 1721
refl 1
law 3919
subst 3842 1 0 3918 3920
spec 3879 5 3915
mp 1305 3922 1721
mp 1402 3923 1721
subst 3841 0 1 3921 3924
mp 104 1721 3925
intro 3926
mp 2501 3840 3927
intro 3928
dne 3929
intro 3930
intro 3931
gen 3932
gen 3933
gen 3934
gen 3935
mp 1433 2500 3936
intro 3937
mp 1268 1721 1721
intro 3939
intro 3940
mp 1295 1721 3941
intro 3942
dne 3943
mp 1267 3944 1721
intro 3945
intro 3946
gen 3947
gen 3948
gen 3949
mp 1301 3938 3950
intro 3951
mp 1173 1721 1721
intro 3953
intro 3954
mp 1175 1721 3955
intro 3956
dne 3957
mp 1034 3958 2243
= 2612 112
= 2613 127
* 127 112
* 3962 597
= 3963 446
* 446 127
* 3965 765
= 3966 590
* 590 446
* 3968 798
= 3969 1
= 1 597
= 2225 1050
imp 3972 89
all 3973
imp 3974 89
+ 1055 798
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 3983 89
imp 1045 3984
imp 3985 89
imp 3986 89
imp 258 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
= 2851 2117
imp 3996 89
all 3997
imp 3998 89
+ 2122 1036
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 89
imp 2114 4008
imp 4009 89
imp 4010 89
imp 258 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
= 740 2117
imp 4020 89
all 4021
imp 4022 89
+ 2122 112
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 2114 4032
imp 4033 89
imp 4034 89
imp 258 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
= 597 1
imp 4043 4044
imp 4019 4045
= 740 2771
imp 4047 89
all 4048
imp 4049 89
+ 2776 112
= 17 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4050 4056
imp 4057 89
imp 4058 89
imp 2768 4059
imp 4060 89
imp 4061 89
imp 258 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 104
imp 2924 4071
all 4072
spec 1020 1036 1721
spec 4073 590 4074
spec 4046 17 4075
mp 3995 4076 1721
mp 1075 4077 1721
refl 590
law 4079
subst 3971 590 17 4078 4080
* 1 446
* 4082 798
= 4083 112
= 1 590
= 2096 1087
imp 4086 89
all 4087
imp 4088 89
+ 1092 765
= 17 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4089 4095
imp 4096 89
imp 4097 89
imp 1083 4098
imp 4099 89
imp 4100 89
imp 258 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
= 740 1050
imp 4110 89
all 4111
imp 4112 89
+ 1055 112
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 4121 89
imp 1045 4122
imp 4123 89
imp 4124 89
imp 258 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
= 590 1
imp 4133 4134
imp 3995 4135
imp 4043 104
imp 2820 4137
all 4138
spec 1020 798 1721
spec 4139 446 4140
spec 4136 5 4141
mp 4109 4142 1721
mp 1112 4143 1721
refl 446
law 4145
subst 4085 446 5 4144 4146
* 70 798
= 4148 112
= 1 446
= 1023 1323
imp 4151 89
all 4152
imp 4153 89
+ 1328 597
= 17 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
imp 4162 89
imp 1320 4163
imp 4164 89
imp 4165 89
imp 258 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
= 2096 1934
imp 4175 89
all 4176
imp 4177 89
+ 1939 765
= 17 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4178 4184
imp 4185 89
imp 4186 89
imp 1931 4187
imp 4188 89
imp 4189 89
imp 258 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
= 740 1934
imp 4199 89
all 4200
imp 4201 89
+ 1939 112
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
imp 4210 89
imp 1931 4211
imp 4212 89
imp 4213 89
imp 258 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
= 446 1
imp 4222 4223
imp 4198 4224
= 740 1087
imp 4226 89
all 4227
imp 4228 89
+ 1092 112
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4229 4235
imp 4236 89
imp 4237 89
imp 1083 4238
imp 4239 89
imp 4240 89
imp 258 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 104
imp 1112 4250
all 4251
spec 1020 597 1721
spec 4252 127 4253
spec 4225 1 4254
mp 4174 4255 1721
imp 589 297
all 4257
all 4258
* 380 5
s 4260
= 637 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 127
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 4274 89
imp 4259 4275
imp 4276 89
imp 4277 89
imp 258 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
+ 798 597
= 1035 4287
+ 1 127
+ 1 765
= 4289 4290
= 127 765
imp 4291 4292
+ 1 446
= 4294 13
= 446 5
imp 4295 4296
all 4297
spec 46 112 1721
spec 4298 597 4299
spec 4293 798 4300
+ 1036 127
= 4302 1
+ 1036 765
= 1 4304
refl 4287
law 4306
subst 4305 4287 1036 1721 4307
subst 4303 1036 4287 4308 1721
mp 4288 4301 4309
subst 4286 112 597 4310 1721
mp 2567 4256 4311
refl 127
law 4313
subst 4150 127 1 4312 4314
subst 4149 1 127 4315 1721
subst 4084 5 446 4147 4316
subst 3970 17 590 4081 4317
intro 4318
mp 1148 1721 1721
intro 4320
intro 4321
mp 1150 1721 4322
intro 4323
dne 4324
mp 1148 4319 4325
intro 4326
intro 2467
intro 4328
mp 1150 1721 4329
intro 4330
dne 4331
mp 1146 4327 4332
intro 4333
mp 1151 1721 1721
intro 4335
intro 4336
mp 1153 1721 4337
intro 4338
dne 4339
mp 1151 4334 4340
intro 4341
mp 1112 1721 1721
intro 4343
intro 4344
mp 1153 1721 4345
intro 4346
dne 4347
mp 1112 4342 4348
intro 4349
mp 1154 1721 1721
intro 4351
intro 4352
mp 1156 1721 4353
intro 4354
dne 4355
mp 1154 4350 4356
intro 4357
mp 1075 1721 1721
intro 4359
intro 4360
mp 1156 1721 4361
intro 4362
dne 4363
mp 1075 4358 4364
intro 4365
mp 1157 1721 1721
intro 4367
intro 4368
mp 1159 1721 4369
intro 4370
dne 4371
mp 1157 4366 4372
intro 4373
mp 1037 1721 1721
intro 4375
intro 4376
mp 1159 1721 4377
intro 4378
dne 4379
mp 1037 4374 4380
intro 4381
mp 1160 4382 1721
mp 3967 1721 4383
intro 4384
gen 4385
mp 1162 1721 4386
intro 4387
dne 4388
mp 3964 1721 4389
intro 4390
gen 4391
mp 1165 1721 4392
intro 4393
dne 4394
mp 3961 1721 4395
intro 4396
gen 4397
mp 1168 1721 4398
intro 4399
dne 4400
mp 3960 1721 4401
intro 4402
gen 4403
mp 1171 3959 4404
intro 4405
dne 4406
intro 4407
intro 4408
intro 4409
intro 4410
intro 4411
gen 4412
gen 4413
gen 4414
gen 4415
gen 4416
gen 4417
gen 4418
mp 1263 3952 4419
intro 4420
= 169 1022
imp 4422 89
all 4423
imp 4424 89
imp 4425 297
all 4426
all 4427
s 638
* 4429 5
s 4430
= 637 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 127
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
imp 4444 89
imp 4428 4445
imp 4446 89
imp 4447 89
imp 258 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
= 740 4431
imp 4457 89
all 4458
imp 4459 89
+ 4436 112
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
imp 4468 89
imp 4428 4469
imp 4470 89
imp 4471 89
imp 258 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 104
imp 4456 4481
all 4482
all 4483
imp 1020 4484
all 4485
imp 917 104
imp 1511 4487
all 4488
all 4489
ind 1020
spec 919 1 1721
mp 917 4492 1721
subst 3842 1 51 4493 3920
spec 919 5 1721
mp 1511 4495 1721
subst 3841 51 1 4494 4496
intro 4497
intro 4498
gen 4499
gen 4500
mp 4490 4491 4501
= 17 385
imp 4503 89
imp 1146 4504
imp 4505 89
imp 4506 89
all 4507
= 169 1222
imp 4509 89
all 4510
imp 4511 89
imp 4512 297
all 4513
all 4514
s 848
* 4516 5
s 4517
= 740 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 112
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 4531 89
imp 4515 4532
imp 4533 89
imp 4534 89
imp 258 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
= 5 646
imp 4544 89
imp 1914 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4543 4550
spec 988 17 1721
spec 4551 5 4552
mp 4456 4553 1721
= 17 646
imp 4555 89
imp 1914 4556
imp 4557 89
imp 4558 89
all 4559
= 637 4518
imp 4561 89
all 4562
imp 4563 89
+ 4523 127
= 17 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
imp 4572 89
imp 4515 4573
imp 4574 89
imp 4575 89
imp 258 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
= 169 1187
imp 4585 89
all 4586
imp 4587 89
imp 4588 297
all 4589
all 4590
s 1022
* 4592 5
s 4593
= 740 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 112
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
imp 4607 89
imp 4591 4608
imp 4609 89
imp 4610 89
imp 258 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
* 638 1
= 5 4620
imp 4621 89
imp 2397 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4619 4627
spec 988 112 1721
spec 4628 5 4629
mp 4584 4630 1721
* 638 17
= 4632 1
= 1 112
mp 4555 1721 1721
intro 4635
intro 4636
mp 4557 1721 4637
intro 4638
dne 4639
refl 17
law 4641
subst 4634 17 646 4640 4642
= 4632 4620
imp 2397 3841
imp 1762 4645
imp 2299 104
imp 1372 4647
all 4648
spec 4649 5 1721
spec 4646 1 4650
= 112 643
imp 4652 89
imp 2721 4653
mp 2721 1721 1721
intro 4655
intro 4656
mp 4654 1721 4657
intro 4658
dne 4659
mp 2721 4651 4660
mp 1914 1721 1721
intro 4662
intro 4663
mp 4557 1721 4664
intro 4665
dne 4666
mp 1914 4661 4667
refl 643
law 4669
subst 4644 5 1 4668 4670
subst 4633 646 17 4643 4671
mp 4652 1721 1721
intro 4673
intro 4674
mp 4654 1721 4675
intro 4676
dne 4677
subst 2611 643 17 4672 4678
mp 2518 1721 4679
intro 4680
gen 4681
mp 4560 4631 4682
intro 4683
dne 4684
mp 37 1721 4685
intro 4686
gen 4687
mp 4508 4554 4688
intro 4689
dne 4690
intro 4691
intro 4692
gen 4693
gen 4694
intro 4695
gen 4696
mp 4486 4502 4697
mp 1021 4421 4698
intro 4699
imp 944 326
all 4701
imp 991 4702
all 4703
imp 917 326
all 4705
ind 991
spec 317 0 1721
subst 326 51 1 4494 4708
intro 4709
gen 4710
mp 4706 4707 4711
= 5 385
imp 4713 89
imp 1146 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4480 4719
spec 988 5 1721
spec 4720 1 4721
mp 944 4722 1721
= 1 17
refl 5
law 4725
subst 4724 5 979 1721 4726
= 313 380
imp 4728 89
all 4729
imp 4730 89
= 313 636
imp 4732 89
all 4733
imp 4734 89
= 313 643
imp 4736 89
all 4737
imp 4738 89
imp 326 4739
imp 4735 4740
spec 333 168 1721
spec 4741 1 4742
spec 317 17 1721
mp 4731 4743 4744
imp 1146 326
spec 4746 1 1721
mp 978 4747 1721
mp 326 4745 4748
subst 326 979 5 4727 4749
intro 4750
mp 980 1721 1721
intro 4752
intro 4753
mp 982 1721 4754
intro 4755
dne 4756
mp 980 4751 4757
intro 4758
mp 978 1721 1721
intro 4760
intro 4761
mp 982 1721 4762
intro 4763
dne 4764
mp 978 4759 4765
intro 4766
mp 983 4767 1721
mp 322 1721 4768
intro 4769
gen 4770
mp 985 4723 4771
intro 4772
dne 4773
intro 4774
gen 4775
intro 4776
gen 4777
mp 4704 4712 4778
mp 992 4700 4779
intro 4780
imp 4508 89
= 112 646
imp 4783 89
imp 1914 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
s 4632
= 7 4790
imp 4791 89
all 4792
imp 4793 89
* 1 4790
+ 4795 5
= 112 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4794 4801
imp 4802 89
imp 4803 89
all 4804
= 446 270
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 268 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
all 4815
spec 417 5 1721
spec 4816 1 4817
spec 415 112 4818
= 127 4620
imp 4820 89
imp 2397 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
spec 4824 1 1721
= 127 251
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 249 4832
imp 4833 89
= 590 270
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 268 4839
imp 4840 89
= 590 289
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 287 4846
imp 4847 89
imp 4841 4848
imp 1116 4849
all 4850
all 4851
= 169 1121
imp 4853 89
all 4854
imp 4855 89
+ 1126 17
= 127 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
imp 4864 89
imp 4852 4865
imp 4866 89
imp 4867 89
imp 4834 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
spec 1912 17 1721
* 51 17
s 4875
= 243 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 51
= 112 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
* 281 127
s 4890
= 280 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 278
= 446 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
imp 822 4904
imp 948 4905
all 4906
all 4907
imp 4908 4804
imp 4909 89
imp 4910 89
imp 4889 4911
imp 4912 89
spec 4871 5 1721
mp 4889 1721 1721
= 740 1222
imp 4916 89
all 4917
imp 4918 89
= 7 462
imp 4920 89
all 4921
imp 4922 89
* 1 462
+ 4924 5
= 590 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
+ 4261 1
s 380
* 4934 446
s 4935
= 4933 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 4260
= 590 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
imp 4932 4949
imp 4919 4950
* 281 590
s 4952
= 280 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 278
= 597 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
imp 606 4966
imp 4588 4967
all 4968
spec 4969 5 1721
spec 4951 1 4970
= 2214 1022
imp 4972 89
all 4973
imp 4974 89
= 740 765
imp 4976 89
all 4977
imp 4978 89
= 2754 5
imp 4980 89
all 4981
imp 4982 89
= 740 5
imp 4984 89
all 4985
imp 4986 89
imp 4983 4987
imp 4979 4988
= 637 17
imp 4990 89
all 4991
imp 4992 89
= 637 5
imp 4994 89
all 4995
imp 4996 89
imp 108 4997
imp 4993 4998
all 4999
spec 125 6 1721
spec 5000 590 5001
spec 4989 848 5002
mp 948 5003 1721
spec 102 590 1721
mp 4975 5004 5005
mp 4425 4971 5006
mp 822 5007 1721
intro 5008
intro 5009
gen 5010
gen 5011
mp 4908 1721 5012
mp 4803 5013 1721
intro 5014
mp 4910 4915 5015
intro 5016
mp 4913 4914 5017
intro 5018
mp 4873 4874 5019
intro 5020
mp 1914 1721 5021
+ 953 1
* 4429 17
s 5024
= 5023 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 952
= 112 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
= 637 5025
imp 5039 89
all 5040
imp 5041 89
+ 5030 127
= 112 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5042 5048
imp 5049 89
* 4516 112
s 5051
= 1046 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 446
= 127 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
= 7 5052
imp 5066 89
all 5067
imp 5068 89
+ 5057 5
= 127 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 2611
imp 5065 5078
* 4592 127
s 5080
= 169 5081
imp 5082 89
all 5083
imp 5084 89
* 1 5081
+ 5086 17
= 446 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5085 5092
imp 5093 89
= 7 5081
imp 5095 89
all 5096
imp 5097 89
+ 5086 5
= 446 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 104
imp 5094 5107
all 5108
= 169 462
imp 5110 89
all 5111
imp 5112 89
+ 4924 17
= 590 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 4932 104
imp 5121 5122
all 5123
all 5124
= 597 540
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 538 5130
imp 5131 89
= 597 692
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 691 5137
imp 5138 89
imp 5139 104
imp 5132 5140
all 5141
all 5142
all 5143
spec 705 17 1721
spec 5144 5 5145
spec 5125 636 5146
spec 5109 112 5147
spec 5079 646 5148
mp 5050 5149 1721
= 1046 638
imp 5151 89
all 5152
imp 5153 89
= 1988 848
imp 5155 89
all 5156
imp 5157 89
* 848 112
s 5159
= 7 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 5
= 127 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
+ 1121 1
= 5174 5052
imp 5175 89
all 5176
imp 5177 89
+ 5057 1120
= 127 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 5173 5186
imp 5158 5187
imp 4425 4905
all 5189
spec 5190 127 1721
spec 5188 1 5191
spec 92 636 1721
mp 5154 5192 5193
mp 4803 5194 1721
mp 5038 5150 5195
mp 4783 5022 5196
intro 5197
mp 4786 4827 5198
intro 5199
mp 4826 1721 5200
intro 5201
gen 5202
mp 4805 4819 5203
intro 5204
dne 5205
intro 5206
mp 932 1721 1721
intro 5208
intro 5209
mp 934 1721 5210
intro 5211
dne 5212
mp 932 5207 5213
intro 5214
mp 855 1721 1721
intro 5216
intro 5217
mp 934 1721 5218
intro 5219
dne 5220
mp 855 5215 5221
intro 5222
mp 935 1721 1721
intro 5224
intro 5225
mp 937 1721 5226
intro 5227
dne 5228
mp 935 5223 5229
intro 5230
mp 258 1721 1721
intro 5232
intro 5233
mp 937 1721 5234
intro 5235
dne 5236
mp 258 5231 5237
intro 5238
mp 938 5239 1721
mp 4789 1721 5240
intro 5241
gen 5242
mp 940 1721 5243
intro 5244
dne 5245
mp 4782 1721 5246
intro 5247
gen 5248
mp 943 1721 5249
intro 5250
dne 5251
intro 5252
gen 5253
gen 5254
mp 989 4781 5255
intro 5256
= 5 51
= 17 51
= 637 4876
imp 5260 89
all 5261
imp 5262 89
+ 4881 127
= 112 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
= 7 4876
imp 5272 89
all 5273
imp 5274 89
+ 4881 5
= 112 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5275 5281
imp 5282 89
= 112 1
imp 5283 5284
imp 5271 5285
* 51 112
s 5287
= 169 5288
imp 5289 89
all 5290
imp 5291 89
* 1 5288
+ 5293 17
= 127 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5292 5299
imp 5300 89
= 7 5288
imp 5302 89
all 5303
imp 5304 89
+ 5293 5
= 127 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 104
imp 5301 5314
all 5315
= 590 540
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 538 5321
imp 5322 89
= 590 692
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 691 5328
imp 5329 89
imp 5330 104
imp 5323 5331
all 5332
all 5333
all 5334
spec 705 5 1721
spec 5335 1 5336
spec 703 0 5337
spec 5316 17 5338
spec 5286 51 5339
mp 905 5340 1721
mp 258 5341 1721
intro 5342
mp 905 1721 1721
intro 5344
intro 5345
mp 907 1721 5346
intro 5347
dne 5348
mp 905 5343 5349
intro 5350
mp 300 1721 1721
intro 5352
intro 5353
mp 907 1721 5354
intro 5355
dne 5356
mp 300 5351 5357
intro 5358
mp 908 1721 1721
intro 5360
intro 5361
mp 910 1721 5362
intro 5363
dne 5364
mp 908 5359 5365
intro 5366
mp 910 1721 5234
intro 5368
dne 5369
mp 258 5367 5370
intro 5371
mp 911 5372 1721
mp 5259 1721 5373
intro 5374
gen 5375
mp 913 1721 5376
intro 5377
dne 5378
mp 5258 1721 5379
intro 5380
gen 5381
mp 916 1721 5382
intro 5383
dne 5384
intro 5385
gen 5386
mp 920 5257 5387
intro 5388
imp 944 89
all 5390
imp 5391 89
imp 892 5392
all 5393
imp 917 89
all 5395
imp 5396 89
ind 892
spec 5395 51 1721
mp 312 5399 1721
intro 5400
mp 5397 5398 5401
imp 4480 89
all 5403
imp 5404 89
spec 5403 58 1721
* 638 112
s 5407
+ 5408 1
= 5409 4431
imp 5410 89
all 5411
imp 5412 89
+ 4436 5407
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 4428 5422
imp 5423 89
imp 5424 89
imp 258 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 978 5433
spec 888 5 1721
spec 5434 1 5435
mp 847 5436 1721
mp 886 5406 5437
intro 5438
mp 5405 1721 5439
intro 5440
gen 5441
mp 891 1721 5442
intro 5443
dne 5444
intro 5445
gen 5446
mp 5394 5402 5447
mp 893 5389 5448
intro 5449
* 638 127
s 5451
+ 5452 1
= 5453 4431
imp 5454 89
all 5455
imp 5456 89
+ 4436 5451
= 17 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5457 5463
imp 5464 89
imp 5465 89
imp 4428 5466
imp 5467 89
imp 5468 89
imp 258 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
* 848 446
s 5478
+ 5479 1
= 5480 4518
imp 5481 89
all 5482
imp 5483 89
+ 4523 5478
= 17 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5484 5490
imp 5491 89
imp 5492 89
imp 4515 5493
imp 5494 89
imp 5495 89
imp 258 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
= 7 459
imp 5505 89
all 5506
imp 5507 89
* 1 459
+ 5509 5
= 590 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
imp 5517 277
imp 4512 5518
all 5519
all 5520
imp 5521 89
imp 5492 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 606 277
imp 4588 5530
all 5531
all 5532
imp 5533 89
imp 4607 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
* 380 17
= 798 767
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 764 5548
imp 5549 89
imp 5550 277
imp 758 5551
all 5552
all 5553
imp 5554 89
imp 754 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
all 5563
all 5564
spec 790 5 1721
spec 5565 1 5566
spec 788 380 5567
spec 5542 5543 5568
* 1022 590
s 5570
+ 5571 1
= 5572 4594
imp 5573 89
all 5574
imp 5575 89
+ 4599 5570
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 89
imp 4591 5585
imp 5586 89
imp 5587 89
imp 258 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
= 169 1321
imp 5597 89
all 5598
imp 5599 89
imp 5600 297
all 5601
all 5602
* 1222 597
s 5604
+ 5605 1
s 1222
* 5607 5
s 5608
= 5606 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 5604
= 17 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 5622 89
imp 5603 5623
imp 5624 89
imp 5625 89
imp 258 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
= 112 251
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 249 5639
imp 5640 89
= 446 289
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 287 5646
imp 5647 89
imp 4812 5648
imp 4588 5649
all 5650
all 5651
= 112 5577
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5576 5657
imp 5658 89
imp 5659 89
imp 5652 5660
imp 5661 89
imp 5662 89
imp 5641 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
spec 5632 5 1721
spec 5666 1 1721
= 243 5288
imp 5671 89
all 5672
imp 5673 89
+ 5293 51
= 127 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
= 313 848
imp 5683 89
all 5684
imp 5685 89
= 313 1022
imp 5687 89
all 5688
imp 5689 89
* 51 127
s 5691
= 7 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 5
= 446 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
imp 5705 5283
imp 5690 5706
spec 5520 0 1721
spec 5707 51 5708
spec 317 446 1721
mp 5686 5709 5710
mp 5682 5711 1721
mp 258 1721 5712
= 5 597
imp 5714 89
* 281 446
s 5716
= 280 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 278
= 590 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
+ 281 1
= 5731 1222
imp 5732 89
all 5733
imp 5734 89
+ 4934 1
= 5736 1187
imp 5737 89
all 5738
imp 5739 89
* 4934 590
s 5741
= 7 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 5
= 597 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
* 4934 127
s 5756
= 7 5757
imp 5758 89
all 5759
imp 5760 89
* 1 5757
+ 5762 5
= 446 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
imp 5755 5770
imp 5740 5771
imp 774 5517
imp 5600 5773
all 5774
spec 5775 6 1721
spec 5772 58 5776
= 5736 6
imp 5778 89
all 5779
imp 5780 89
imp 4987 5781
spec 175 6 1721
spec 5782 597 5783
mp 1116 5784 1721
mp 5735 5777 5785
= 740 798
imp 5787 89
all 5788
imp 5789 89
* 380 590
s 5791
= 7 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 5
= 597 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
= 4933 5742
imp 5806 89
all 5807
imp 5808 89
+ 5747 4260
= 597 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 5805 5817
imp 5790 5818
* 281 597
s 5820
= 280 5821
imp 5822 89
all 5823
imp 5824 89
* 1 5821
+ 5826 278
= 765 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5825 5832
imp 5833 89
imp 774 5834
imp 1218 5835
all 5836
spec 5837 5 1721
spec 5819 1 5838
mp 1116 5839 1721
all 5775
= 169 1932
imp 5842 89
all 5843
imp 5844 89
imp 5845 808
all 5846
all 5847
= 740 1187
imp 5849 89
all 5850
imp 5851 89
imp 699 5805
imp 5852 5853
imp 5848 5854
= 169 1085
imp 5856 89
all 5857
imp 5858 89
* 168 798
s 5860
= 7 5861
imp 5862 89
all 5863
imp 5864 89
* 1 5861
+ 5866 5
= 1036 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
imp 5874 774
imp 5859 5875
all 5876
all 5877
imp 5517 774
imp 5600 5879
imp 5878 5880
all 5881
* 168 1036
s 5883
= 7 5884
imp 5885 89
all 5886
imp 5887 89
* 1 5884
+ 5889 5
= 1179 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5888 5895
imp 5896 89
imp 5897 807
imp 589 5898
all 5899
all 5900
imp 606 807
imp 815 5902
imp 5901 5903
all 5904
all 5905
* 168 1179
s 5907
= 7 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 5
= 1084 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
= 1036 599
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 596 5926
imp 5927 89
imp 5921 5928
imp 589 5929
all 5930
all 5931
= 765 718
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 716 5937
imp 5938 89
imp 5939 5874
imp 815 5940
imp 5932 5941
all 5942
all 5943
all 5944
* 168 1084
s 5946
= 7 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 5
= 1047 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
imp 5960 606
imp 589 5961
all 5962
all 5963
imp 822 5897
imp 815 5965
imp 5964 5966
all 5967
all 5968
all 5969
all 5970
= 1076 800
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 797 5976
imp 5977 89
imp 5978 606
imp 589 5979
all 5980
all 5981
= 1084 599
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 596 5987
imp 5988 89
imp 822 5989
imp 815 5990
imp 5982 5991
all 5992
all 5993
all 5994
all 5995
all 5996
spec 831 446 1721
spec 5997 127 5998
spec 5971 112 5999
spec 5945 17 6000
spec 5906 1022 6001
spec 5882 5 6002
spec 5855 1 6003
mp 5841 6004 1721
mp 4512 6005 1721
mp 277 6006 1721
mp 5517 5840 6007
mp 5730 5786 6008
intro 6009
= 25 765
imp 6011 89
all 6012
imp 6013 89
imp 3841 89
imp 6015 4987
imp 121 6016
spec 210 5 1721
spec 6017 597 6018
= 740 6
imp 6020 89
all 6021
imp 6022 89
imp 6023 121
spec 349 5 1721
spec 6024 597 6025
mp 4512 6026 1721
mp 6014 6019 6027
mp 5715 6028 1721
mp 1116 6010 6029
mp 296 1721 6030
intro 6031
* 6 17
s 6033
+ 6034 1
s 6
* 6036 127
s 6037
= 6035 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 6033
= 446 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
subst 4724 5 597 1721 4726
+ 1189 1
s 1187
* 6054 127
s 6055
= 6053 6056
imp 6057 89
all 6058
imp 6059 89
* 1 6056
+ 6061 1188
= 446 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
* 1222 112
s 6070
= 7 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 5
= 127 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
= 1023 6071
imp 6085 89
all 6086
imp 6087 89
+ 6076 597
= 127 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
* 1187 127
s 6097
= 2096 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 765
= 446 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
= 7 6098
imp 6112 89
all 6113
imp 6114 89
+ 6103 5
= 446 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 4044
imp 6111 6124
* 1321 446
s 6126
= 169 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 17
= 590 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
= 7 6127
imp 6141 89
all 6142
imp 6143 89
+ 6132 5
= 590 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6144 6150
imp 6151 89
imp 6152 104
imp 6140 6153
all 6154
= 169 5792
imp 6156 89
all 6157
imp 6158 89
+ 5797 17
= 597 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6159 6165
imp 6166 89
imp 5805 104
imp 6167 6168
all 6169
all 6170
= 765 540
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 538 6176
imp 6177 89
= 765 692
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 691 6183
imp 6184 89
imp 6185 104
imp 6178 6186
all 6187
all 6188
all 6189
spec 705 112 1721
spec 6190 17 6191
spec 6171 597 6192
spec 6155 590 6193
spec 6125 1 6194
* 1222 446
s 6196
= 1023 6197
imp 6198 89
all 6199
imp 6200 89
* 1 6197
+ 6202 597
= 590 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6201 6208
imp 6209 89
= 2096 1222
imp 6211 89
all 6212
imp 6213 89
= 2225 1187
imp 6215 89
all 6216
imp 6217 89
* 1187 590
s 6219
= 7 6220
imp 6221 89
all 6222
imp 6223 89
* 1 6220
+ 6225 5
= 597 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6224 6231
imp 6232 89
imp 6233 6123
imp 6218 6234
spec 5775 597 1721
spec 6235 590 6236
spec 92 1022 1721
mp 6214 6237 6238
mp 6210 6239 1721
mp 6096 6195 6240
= 169 503
imp 6242 89
all 6243
imp 6244 89
* 1 503
+ 6246 17
= 446 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6245 6252
imp 6253 89
subst 6254 5 597 1721 1721
mp 6084 6241 6255
subst 6069 590 1 6256 1721
subst 6051 597 5 6052 6257
mp 296 1721 6258
intro 6259
mp 5715 6032 6260
intro 6261
dne 6262
intro 6263
intro 6264
gen 6265
gen 6266
mp 4515 1721 6267
mp 5492 6268 1721
intro 6269
mp 5495 5713 6270
intro 6271
mp 5498 5670 6272
intro 6273
mp 5668 5669 6274
intro 6275
intro 6276
mp 5521 1721 1721
intro 6278
intro 6279
mp 5523 1721 6280
intro 6281
dne 6282
mp 5521 6277 6283
intro 6284
mp 5492 1721 1721
intro 6286
intro 6287
mp 5523 1721 6288
intro 6289
dne 6290
mp 5492 6285 6291
intro 6292
mp 5524 6293 1721
mp 5634 1721 6294
intro 6295
gen 6296
mp 5526 1721 6297
intro 6298
dne 6299
mp 5596 1721 6300
intro 6301
gen 6302
mp 5529 5569 6303
intro 6304
dne 6305
intro 6306
mp 754 1721 1721
intro 6308
intro 6309
mp 837 1721 6310
intro 6311
dne 6312
mp 754 6307 6313
intro 6314
mp 835 1721 1721
intro 6316
intro 6317
mp 837 1721 6318
intro 6319
dne 6320
mp 835 6315 6321
intro 6322
mp 838 1721 1721
intro 6324
intro 6325
mp 840 1721 6326
intro 6327
dne 6328
mp 838 6323 6329
intro 6330
mp 840 1721 5234
intro 6332
dne 6333
mp 258 6331 6334
intro 6335
mp 841 6336 1721
mp 5504 1721 6337
intro 6338
gen 6339
mp 843 1721 6340
intro 6341
dne 6342
mp 5477 1721 6343
intro 6344
gen 6345
mp 846 1721 6346
intro 6347
dne 6348
intro 6349
gen 6350
gen 6351
mp 889 5450 6352
intro 6353
* 380 597
s 6355
= 7 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 5
= 765 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
imp 6369 89
all 6370
imp 807 89
all 6372
imp 6373 89
= 1036 270
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 268 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
all 6384
spec 417 590 1721
spec 6385 446 6386
spec 6374 5 6387
= 169 6356
imp 6389 89
all 6390
imp 6391 89
+ 6361 17
= 765 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6392 6398
imp 6399 89
* 636 765
s 6401
= 7 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 5
= 798 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
* 636 590
s 6416
= 169 6417
imp 6418 89
all 6419
imp 6420 89
* 1 6417
+ 6422 17
= 597 6423
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 6421 6428
imp 6429 89
= 7 6417
imp 6431 89
all 6432
imp 6433 89
+ 6422 5
= 597 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6434 6440
imp 6441 89
imp 6442 104
imp 6430 6443
* 638 597
s 6445
= 169 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 17
= 765 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
= 7 6446
imp 6460 89
all 6461
imp 6462 89
+ 6451 5
= 765 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
imp 6471 104
imp 6459 6472
all 6473
* 380 765
s 6475
= 169 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 17
= 798 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
= 7 6476
imp 6490 89
all 6491
imp 6492 89
+ 6481 5
= 798 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
imp 6501 104
imp 6489 6502
all 6503
all 6504
= 1036 540
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 538 6510
imp 6511 89
= 1036 692
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 691 6517
imp 6518 89
imp 6519 104
imp 6512 6520
all 6521
all 6522
all 6523
spec 705 446 1721
spec 6524 127 6525
spec 6505 17 6526
spec 6474 1 6527
spec 6444 5 6528
= 740 127
imp 6530 89
all 6531
imp 6532 89
= 637 446
imp 6534 89
all 6535
imp 6536 89
imp 6415 6442
imp 6537 6538
imp 758 5875
all 6540
spec 6541 17 1721
spec 6539 1 6542
mp 6533 6543 1721
mp 6369 6544 1721
mp 4932 6529 6545
mp 5121 6546 1721
subst 6415 1 5 6547 1721
mp 6400 1721 6548
intro 6549
gen 6550
mp 6371 6388 6551
intro 6552
dne 6553
intro 6554
intro 6555
intro 6556
gen 6557
gen 6558
gen 6559
gen 6560
gen 6561
gen 6562
gen 6563
mp 832 6354 6564
intro 6565
imp 445 365
imp 326 6567
all 6568
+ 446 17
+ 6570 1
= 6571 5
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
imp 6578 89
imp 326 6579
imp 6580 89
imp 6581 89
all 6582
+ 1312 1
= 6584 5
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 368 6589
imp 6590 89
imp 6591 89
imp 326 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
spec 378 113 1721
spec 6597 5 6598
imp 807 277
imp 948 6600
all 6601
all 6602
imp 6603 89
imp 1004 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 774 725
imp 758 6613
all 6614
all 6615
imp 6616 89
all 6617
+ 446 1
= 6619 5
imp 6620 89
all 6621
imp 6622 89
imp 2510 365
imp 326 6624
all 6625
= 1030 5
imp 6627 89
all 6628
imp 6629 89
imp 807 725
imp 948 6631
all 6632
all 6633
imp 6634 89
all 6635
imp 6636 89
imp 6630 6637
imp 6626 6638
imp 326 6639
imp 5874 725
imp 589 6641
all 6642
all 6643
imp 6644 89
all 6645
imp 6646 89
imp 2218 6647
imp 368 6648
imp 326 6649
all 6650
= 1179 599
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 596 6656
imp 6657 89
imp 6658 725
imp 589 6659
all 6660
all 6661
imp 6662 89
all 6663
imp 6664 89
imp 4983 6665
imp 368 6666
imp 326 6667
all 6668
all 6669
spec 738 127 1721
spec 6670 112 6671
spec 6651 17 6672
spec 6640 1 6673
mp 326 6674 1721
mp 6569 6675 1721
= 6619 6570
imp 6677 89
all 6678
imp 6679 89
= 1030 1312
imp 6681 89
all 6682
imp 6683 89
imp 6588 6630
imp 6684 6685
= 2214 17
imp 6687 89
all 6688
imp 6689 89
imp 108 2218
imp 6690 6691
all 6692
+ 127 5
spec 125 127 1721
spec 6693 6694 6695
spec 6686 1 6696
= 6694 6694
spec 6678 5 1721
refl 6694
law 6700
mp 6698 6699 6701
intro 6702
mp 6680 6697 6703
mp 6575 6704 1721
mp 6623 6676 6705
imp 5874 277
imp 1116 6707
all 6708
all 6709
imp 6710 89
imp 1839 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
= 637 5408
imp 6720 89
all 6721
imp 6722 89
* 1 5408
+ 6724 127
= 5 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
= 127 5510
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 5508 6737
imp 6738 89
= 112 5510
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 5508 6744
imp 6745 89
imp 6739 6746
imp 948 6747
all 6748
all 6749
imp 6750 89
imp 6732 6751
imp 6752 89
imp 6753 89
all 6754
imp 2510 494
imp 326 6756
all 6757
= 8 590
imp 6759 89
all 6760
imp 6761 89
imp 6762 575
imp 326 6763
all 6764
* 848 127
s 6766
= 169 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 17
= 5 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
= 446 599
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 596 6785
imp 6786 89
imp 6787 613
imp 1116 6788
all 6789
all 6790
imp 6791 89
imp 6780 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 361 6797
imp 6765 6798
imp 571 6799
imp 361 450
imp 326 6801
all 6802
= 5 5114
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 5113 6808
imp 6809 89
= 590 767
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 764 6815
imp 6816 89
= 112 767
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 764 6822
imp 6823 89
imp 6817 6824
imp 589 6825
all 6826
all 6827
imp 6828 89
imp 6810 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 445 6834
imp 6803 6835
imp 441 6836
all 6837
spec 629 1 1721
spec 628 5 6839
spec 6838 112 6840
spec 6800 17 6841
mp 322 6842 1721
mp 6758 6843 1721
= 6584 17
imp 6845 89
all 6846
imp 6847 89
= 113 1312
imp 6849 89
all 6850
imp 6851 89
= 128 2746
imp 6853 89
all 6854
imp 6855 89
+ 2746 1
= 6857 5
imp 6858 89
all 6859
imp 6860 89
imp 6861 710
imp 6856 6862
= 6619 17
imp 6864 89
all 6865
imp 6866 89
imp 108 6623
imp 6867 6868
all 6869
spec 125 17 1721
spec 6870 6570 6871
spec 6863 5 6872
+ 17 446
= 6874 6570
spec 6850 446 1721
+ 1 112
= 113 6877
spec 15 17 1721
spec 6878 446 6879
mp 6875 6876 6880
intro 6881
mp 6852 6873 6882
mp 6848 6883 1721
mp 117 6844 6884
= 1988 1462
imp 6886 89
all 6887
imp 6888 89
+ 1467 590
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 5897 277
imp 1457 6898
all 6899
all 6900
imp 6901 89
imp 6897 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
spec 6908 1 1721
imp 807 6746
imp 948 6912
all 6913
all 6914
imp 6915 89
imp 6732 6916
imp 6917 89
spec 6714 17 1721
mp 6732 1721 1721
= 446 5798
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 5796 6925
imp 6926 89
= 127 5798
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 5796 6932
imp 6933 89
imp 6927 6934
imp 4979 6935
= 446 767
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 764 6941
imp 6942 89
imp 6817 6943
imp 1457 6944
all 6945
spec 6946 5 1721
spec 6936 1 6947
mp 948 6948 1721
* 380 798
s 6950
= 7 6951
imp 6952 89
all 6953
imp 6954 89
* 1 6951
+ 6956 5
= 1036 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6955 6962
imp 6963 89
imp 6964 6927
imp 4979 6965
imp 5897 6817
imp 1457 6967
all 6968
spec 6969 5 1721
spec 6966 1 6970
mp 948 6971 1721
mp 807 6972 1721
mp 6739 6949 6973
intro 6974
intro 6975
gen 6976
gen 6977
mp 6915 6920 6978
intro 6979
mp 6918 6919 6980
intro 6981
mp 6716 6911 6982
intro 6983
intro 6984
mp 6750 1721 1721
intro 6986
intro 6987
mp 6752 1721 6988
intro 6989
dne 6990
mp 6750 6985 6991
intro 6992
intro 6920
intro 6994
mp 6752 1721 6995
intro 6996
dne 6997
mp 6732 6993 6998
intro 6999
mp 6753 7000 1721
mp 6910 1721 7001
intro 7002
gen 7003
mp 6755 6885 7004
intro 7005
dne 7006
mp 6719 1721 7007
intro 7008
gen 7009
mp 6618 6706 7010
intro 7011
dne 7012
intro 7013
mp 6575 1721 1721
intro 7015
intro 7016
mp 6577 1721 7017
intro 7018
dne 7019
mp 6575 7014 7020
intro 7021
mp 6569 1721 1721
intro 7023
intro 7024
mp 6577 1721 7025
intro 7026
dne 7027
mp 6569 7022 7028
intro 7029
mp 6578 1721 1721
intro 7031
intro 7032
mp 6580 1721 7033
intro 7034
dne 7035
mp 6578 7030 7036
intro 7037
mp 326 1721 1721
intro 7039
intro 7040
mp 6580 1721 7041
intro 7042
dne 7043
mp 326 7038 7044
intro 7045
mp 6581 7046 1721
mp 6612 1721 7047
intro 7048
gen 7049
mp 6583 6599 7050
intro 7051
dne 7052
gen 7053
gen 7054
gen 7055
gen 7056
mp 791 6566 7057
intro 7058
= 169 127
imp 7060 89
all 7061
imp 7062 89
imp 774 6746
imp 7063 7064
all 7065
all 7066
imp 7067 89
all 7068
imp 7069 89
imp 361 7070
all 7071
= 25 17
imp 7073 89
all 7074
imp 7075 89
spec 7071 5 1721
spec 92 5 1721
mp 7076 7077 7078
intro 7079
= 169 636
imp 7081 89
all 7082
imp 7083 89
imp 7084 7064
all 7085
all 7086
imp 7087 89
all 7088
imp 7089 89
imp 501 7090
imp 7071 7091
all 7092
imp 262 726
all 7094
all 7095
imp 7096 89
all 7097
imp 7098 89
imp 1737 7099
ind 7071
= 0 270
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 268 7106
imp 7107 89
imp 5517 7108
imp 262 7109
all 7110
all 7111
spec 7097 0 1721
= 169 17
imp 7114 89
all 7115
imp 7116 89
spec 181 5 1721
imp 97 4987
imp 1794 7119
spec 5000 0 5001
spec 7120 5 7121
mp 262 7122 1721
spec 97 5 1721
mp 1737 7123 7124
mp 7117 7118 7125
intro 7126
dne 7127
intro 7128
intro 7129
gen 7130
gen 7131
mp 7112 7113 7132
intro 7133
intro 7134
mp 7100 7101 7135
mp 361 1721 1721
= 169 638
imp 7138 89
all 7139
imp 7140 89
imp 807 613
imp 7141 7142
all 7143
all 7144
imp 7145 89
all 7146
imp 7147 89
imp 5805 89
all 7149
imp 774 89
all 7151
imp 7152 89
= 798 270
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 268 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
all 7163
spec 417 446 1721
spec 7164 127 7165
spec 7153 5 7166
imp 5874 6824
imp 852 7168
all 7169
all 7170
imp 7171 89
all 7172
imp 7173 89
* 636 446
s 7175
= 169 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 17
= 5 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
imp 6943 6824
imp 758 7190
all 7191
all 7192
imp 7193 89
imp 7189 7194
imp 7195 89
imp 7196 89
all 7197
= 313 446
imp 7199 89
all 7200
imp 7201 89
= 59 590
imp 7203 89
all 7204
imp 7205 89
imp 2510 7206
imp 326 7207
all 7208
* 638 590
s 7210
= 169 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 17
= 5 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
= 590 800
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 797 7229
imp 7230 89
= 112 800
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 797 7236
imp 7237 89
imp 7231 7238
imp 948 7239
all 7240
all 7241
imp 7242 89
imp 7224 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 2510 7248
imp 7209 7249
imp 7202 7250
= 313 590
imp 7252 89
all 7253
imp 7254 89
= 59 597
imp 7256 89
all 7257
imp 7258 89
imp 361 7259
imp 326 7260
all 7261
= 5 6393
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 6392 7267
imp 7268 89
= 597 5867
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 5865 7274
imp 7275 89
= 112 5867
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 5865 7281
imp 7282 89
imp 7276 7283
imp 589 7284
all 7285
all 7286
imp 7287 89
imp 7269 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 6762 7293
imp 7262 7294
imp 7255 7295
all 7296
= 765 599
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 596 7302
imp 7303 89
imp 7304 613
imp 589 7305
all 7306
all 7307
imp 7308 89
imp 585 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 361 7314
imp 578 7315
imp 571 7316
all 7317
all 7318
spec 629 5 1721
spec 7319 112 7320
spec 7297 17 7321
spec 7251 1 7322
mp 441 7323 1721
= 8 597
imp 7325 89
all 7326
imp 7327 89
imp 7328 7206
imp 326 7329
spec 7330 1 1721
mp 326 7331 1721
= 128 590
imp 7333 89
all 7334
imp 7335 89
= 25 446
imp 7337 89
all 7338
imp 7339 89
imp 6623 108
imp 7340 7341
spec 125 1 1721
spec 124 112 7343
spec 7342 446 7344
mp 445 7345 1721
mp 7336 7346 1721
mp 6762 7332 7347
intro 7348
intro 7349
gen 7350
mp 453 7324 7351
= 2214 127
imp 7353 89
all 7354
imp 7355 89
imp 4983 108
imp 6014 7357
spec 124 590 7343
spec 7358 112 7359
* 636 597
s 7361
= 7 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 5
= 765 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
= 8 765
imp 7376 89
all 7377
imp 7378 89
imp 7375 7379
= 8 798
imp 7381 89
all 7382
imp 7383 89
imp 807 7384
all 7385
= 8 1036
imp 7387 89
all 7388
imp 7389 89
imp 6381 7390
all 7391
all 7392
spec 634 590 1721
spec 7393 446 7394
spec 7386 17 7395
spec 7380 1 7396
mp 5805 7397 1721
mp 7328 7360 7398
mp 7356 7399 1721
mp 445 7352 7400
imp 5897 7238
imp 4425 7402
all 7403
all 7404
imp 7405 89
all 7406
imp 7407 89
spec 7406 1 1721
= 5 446
imp 7410 89
= 740 597
imp 7412 89
all 7413
imp 7414 89
= 590 6494
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 6493 7420
imp 7421 89
= 127 6494
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 6493 7427
imp 7428 89
imp 7422 7429
imp 7415 7430
= 446 5867
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 5865 7436
imp 7437 89
imp 7276 7438
imp 1116 7439
all 7440
spec 7441 5 1721
spec 7431 1 7442
mp 758 7443 1721
* 380 1036
s 7445
= 7 7446
imp 7447 89
all 7448
imp 7449 89
* 1 7446
+ 7451 5
= 1179 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7450 7457
imp 7458 89
imp 7459 7422
imp 7415 7460
imp 5921 7276
imp 1116 7462
all 7463
spec 7464 5 1721
spec 7461 1 7465
mp 758 7466 1721
mp 5874 7467 1721
mp 6943 7444 7468
intro 7469
spec 6017 446 6018
spec 6024 446 6025
mp 852 7472 1721
mp 3888 7471 7473
mp 7411 7474 1721
mp 758 7470 7475
mp 6824 1721 7476
intro 7477
* 6 765
s 7479
= 169 7480
imp 7481 89
all 7482
imp 7483 89
* 1 7480
+ 7485 17
= 127 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7484 7491
imp 7492 89
subst 4724 5 446 1721 4726
* 848 798
s 7495
= 7 7496
imp 7497 89
all 7498
imp 7499 89
* 1 7496
+ 7501 5
= 1036 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7500 7507
imp 7508 89
* 1022 765
s 7510
= 7 7511
imp 7512 89
all 7513
imp 7514 89
* 1 7511
+ 7516 5
= 127 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7515 7522
imp 7523 89
= 637 7496
imp 7525 89
all 7526
imp 7527 89
+ 7501 127
= 1036 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7528 7534
imp 7535 89
* 1022 1036
s 7537
= 1046 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 446
= 1179 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
= 7 7538
imp 7552 89
all 7553
imp 7554 89
+ 7543 5
= 1179 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
imp 7563 2611
imp 7551 7564
* 1222 1179
s 7566
= 169 7567
imp 7568 89
all 7569
imp 7570 89
* 1 7567
+ 7572 17
= 1084 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
= 7 7567
imp 7581 89
all 7582
imp 7583 89
+ 7572 5
= 1084 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7584 7590
imp 7591 89
imp 7592 104
imp 7580 7593
all 7594
* 380 1084
s 7596
= 169 7597
imp 7598 89
all 7599
imp 7600 89
* 1 7597
+ 7602 17
= 1047 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
= 7 7597
imp 7611 89
all 7612
imp 7613 89
+ 7602 5
= 1047 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7614 7620
imp 7621 89
imp 7622 104
imp 7610 7623
all 7624
all 7625
= 1076 540
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 538 7631
imp 7632 89
= 1076 692
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 691 7638
imp 7639 89
imp 7640 104
imp 7633 7641
all 7642
all 7643
all 7644
spec 705 798 1721
spec 7645 765 7646
spec 7626 446 7647
spec 7595 112 7648
spec 7565 1 7649
mp 7536 7650 1721
mp 7509 7651 1721
subst 7524 112 1 7652 1721
intro 7653
* 6 1036
s 7655
= 169 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 17
= 1179 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
subst 4085 446 5 7494 4146
subst 7669 5 446 7670 1721
mp 7509 7654 7671
subst 7493 446 5 7494 7672
mp 6824 1721 7673
intro 7674
mp 7411 7478 7675
intro 7676
dne 7677
intro 7678
intro 7679
gen 7680
gen 7681
mp 7171 7409 7682
intro 7683
intro 7684
mp 7193 1721 1721
intro 7686
intro 7687
mp 7195 1721 7688
intro 7689
dne 7690
mp 7193 7685 7691
intro 7692
mp 7189 1721 1721
intro 7694
intro 7695
mp 7195 1721 7696
intro 7697
dne 7698
mp 7189 7693 7699
intro 7700
mp 7196 7701 1721
mp 7408 1721 7702
intro 7703
gen 7704
mp 7198 7401 7705
intro 7706
dne 7707
mp 7174 1721 7708
intro 7709
gen 7710
mp 7150 7167 7711
intro 7712
dne 7713
mp 7148 1721 7714
intro 7715
gen 7716
mp 7069 7137 7717
intro 7718
dne 7719
intro 7720
= 25 168
imp 7722 89
all 7723
imp 7724 89
imp 186 108
imp 7725 7726
spec 124 193 7343
spec 7727 17 7728
spec 102 1 1721
mp 102 7729 7730
mp 501 7731 1721
mp 361 7721 7732
intro 7733
intro 7734
gen 7735
mp 7093 7136 7736
mp 7072 7080 7737
intro 7738
intro 7739
intro 7740
gen 7741
gen 7742
gen 7743
gen 7744
mp 739 7059 7745
intro 7746
+ 548 5
= 7748 446
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 691 7753
imp 7754 89
+ 548 17
= 7756 446
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 538 7761
imp 7762 89
= 740 7176
imp 7764 89
all 7765
imp 7766 89
* 7176 1
+ 7768 112
= 7769 590
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7767 7774
imp 7775 89
= 7 7176
imp 7777 89
all 7778
imp 7779 89
+ 7768 5
= 7781 590
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 3841
imp 7776 7789
* 7211 1
+ 7791 17
= 7792 597
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7215 7797
imp 7798 89
= 7 7211
imp 7800 89
all 7801
imp 7802 89
+ 7791 5
= 7804 597
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7803 7809
imp 7810 89
imp 7811 104
imp 7799 7812
all 7813
= 662 765
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 661 7819
imp 7820 89
= 386 765
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 384 7826
imp 7827 89
imp 7828 104
imp 7821 7829
all 7830
all 7831
spec 681 127 1721
spec 7832 263 7833
spec 7814 5 7834
spec 7790 1 7835
+ 7181 5
= 590 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7780 7842
imp 7843 89
imp 7844 7788
* 592 1
+ 7846 5
= 7847 597
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 596 7852
imp 7853 89
imp 606 7854
all 7855
= 765 270
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 268 7861
imp 7862 89
= 400 765
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 268 7868
imp 7869 89
imp 7863 7870
all 7871
all 7872
spec 686 127 1721
spec 7873 112 7874
spec 7856 17 7875
spec 7845 5 7876
mp 547 7877 1721
mp 7763 7836 7878
spec 7845 1 7876
mp 699 7880 1721
mp 7755 7879 7881
intro 7882
intro 7883
gen 7884
gen 7885
gen 7886
gen 7887
gen 7888
mp 706 7747 7889
intro 7890
mp 268 1721 1721
intro 7892
intro 7893
mp 276 1721 7894
intro 7895
dne 7896
mp 268 1721 7897
mp 274 1721 1721
intro 7899
intro 7900
mp 276 1721 7901
intro 7902
dne 7903
spec 7758 1 1721
* 506 5
+ 7906 17
= 7907 1
subst 4150 127 270 1721 4314
= 7907 42
= 548 539
spec 66 264 1721
spec 7911 1 7912
refl 400
law 7914
subst 7910 399 269 7913 7915
subst 7908 270 127 7909 7916
mp 401 7905 7917
intro 7918
mp 7760 1721 7919
intro 7920
gen 7921
mp 273 7904 7922
intro 7923
dne 7924
mp 404 7898 7925
intro 7926
intro 7927
gen 7928
gen 7929
gen 7930
gen 7931
mp 687 7891 7932
intro 7933
imp 648 89
all 7935
+ 643 17
= 644 7937
= 4289 6877
imp 7939 2519
spec 4298 17 4299
spec 7940 643 7941
+ 4632 127
= 7943 1
+ 4620 112
+ 4632 112
= 7945 7946
imp 361 3841
imp 121 7948
spec 214 5 1721
spec 7949 1 7950
= 740 638
imp 7952 89
all 7953
imp 7954 89
= 637 848
imp 7956 89
all 7957
imp 7958 89
+ 952 112
= 7960 590
+ 4620 127
= 7962 590
imp 7963 204
imp 7961 7964
imp 7959 7965
= 1046 1022
imp 7967 89
all 7968
imp 7969 89
+ 1120 127
= 7971 597
* 848 1
+ 7973 446
= 7974 597
imp 7975 204
imp 7972 7976
imp 7970 7977
all 7978
= 1988 1222
imp 7980 89
all 7981
imp 7982 89
+ 1461 446
= 7984 765
* 1022 1
+ 7986 17
= 7987 765
imp 7988 204
imp 7985 7989
imp 7983 7990
all 7991
all 7992
= 637 1187
imp 7994 89
all 7995
imp 7996 89
+ 1223 112
= 7998 798
* 1222 1
+ 8000 17
= 8001 798
imp 8002 204
imp 7999 8003
imp 7997 8004
all 8005
all 8006
all 8007
= 644 1036
= 647 1036
imp 8010 204
imp 8009 8011
imp 642 8012
all 8013
all 8014
all 8015
all 8016
spec 656 446 1721
spec 8017 127 8018
spec 8008 17 8019
spec 7993 112 8020
spec 7979 1 8021
spec 7966 5 8022
mp 7955 8023 1721
mp 648 8024 1721
mp 645 8025 1721
mp 108 7951 8026
= 1046 848
imp 8028 89
all 8029
imp 8030 89
= 7943 590
= 7945 590
imp 8033 361
imp 8032 8034
imp 8031 8035
= 1988 1022
imp 8037 89
all 8038
imp 8039 89
+ 1120 446
= 8041 597
+ 7973 127
= 8043 597
imp 8044 204
imp 8042 8045
imp 8040 8046
all 8047
= 1023 1222
imp 8049 89
all 8050
imp 8051 89
+ 1461 590
= 8053 765
imp 8054 7989
imp 8052 8055
all 8056
all 8057
spec 8008 112 8019
spec 8058 17 8059
spec 8048 5 8060
spec 8036 1 8061
mp 642 8062 1721
mp 645 8063 1721
mp 648 8064 1721
mp 204 8027 8065
subst 4724 5 1 8066 4726
subst 3842 1 5 8067 3920
refl 7937
law 8069
subst 7947 5 1 8068 8070
= 1 7960
refl 647
law 8073
subst 8072 647 446 1721 8074
subst 4134 647 7937 8071 8075
subst 7944 446 7937 8076 1721
mp 7938 7942 8077
mp 2518 1721 8078
intro 8079
gen 8080
mp 7936 1721 8081
intro 8082
dne 8083
mp 37 1721 8084
intro 8085
gen 8086
mp 665 1721 8087
intro 8088
dne 8089
intro 8090
mp 673 1721 1721
intro 8092
intro 8093
mp 675 1721 8094
intro 8095
dne 8096
mp 673 8091 8097
intro 8098
mp 384 1721 1721
intro 8100
intro 8101
mp 675 1721 8102
intro 8103
dne 8104
mp 384 8099 8105
intro 8106
mp 676 8107 1721
intro 8108
mp 666 1721 1721
intro 8110
intro 8111
mp 668 1721 8112
intro 8113
dne 8114
mp 666 8109 8115
intro 8116
mp 661 1721 1721
intro 8118
intro 8119
mp 668 1721 8120
intro 8121
dne 8122
mp 661 8117 8123
intro 8124
mp 669 8125 1721
intro 8126
intro 8127
gen 8128
gen 8129
gen 8130
gen 8131
mp 682 7934 8132
intro 8133
s 7943
+ 8135 1
= 8136 7943
imp 8137 89
all 8138
imp 8139 89
spec 181 644 1721
+ 7960 1
= 8142 7943
imp 8143 89
all 8144
imp 8145 89
= 8136 7960
imp 8147 89
all 8148
imp 8149 89
+ 5159 446
s 8151
+ 8152 1
* 848 17
+ 8154 127
= 8153 8155
imp 8156 89
all 8157
imp 8158 89
+ 8155 1
= 8160 5
imp 8161 89
all 8162
imp 8163 89
= 8153 5
imp 8165 89
all 8166
imp 8167 89
imp 8164 8168
imp 8159 8169
* 1022 127
+ 8171 590
s 8172
+ 8173 1
= 8174 17
imp 8175 89
all 8176
imp 8177 89
= 8174 5
imp 8179 89
all 8180
imp 8181 89
imp 108 8182
imp 8178 8183
all 8184
s 644
spec 125 8186 1721
spec 8185 647 8187
spec 8170 644 8188
+ 4632 638
+ 8190 1
= 8191 7960
imp 8192 89
all 8193
imp 8194 89
= 8136 8190
imp 8196 89
all 8197
imp 8198 89
+ 5159 848
= 8153 8200
imp 8201 89
all 8202
imp 8203 89
+ 8200 1
= 8205 5
imp 8206 89
all 8207
imp 8208 89
imp 8209 8168
imp 8204 8210
+ 643 636
spec 8185 8212 8187
spec 8211 647 8213
+ 4632 636
+ 8215 1
= 8216 8190
imp 8217 89
all 8218
imp 8219 89
= 8136 8215
imp 8221 89
all 8222
imp 8223 89
+ 5159 638
= 8153 8225
imp 8226 89
all 8227
imp 8228 89
+ 8225 1
= 8230 5
imp 8231 89
all 8232
imp 8233 89
imp 8234 8168
imp 8229 8235
+ 643 380
spec 8185 8237 8187
spec 8236 8212 8238
= 8186 8237
= 8135 1
imp 8241 8168
spec 110 8186 1721
spec 8242 8237 8243
= 1 8215
addS 643 112
law 8246
refl 8237
law 8248
subst 8245 8237 8186 8247 8249
mp 8240 8244 8250
mp 8224 8239 8251
+ 4632 1
= 8253 4632
imp 8254 89
all 8255
imp 8256 89
+ 5159 1
= 8258 5159
imp 8259 89
all 8260
imp 8261 89
+ 5159 5
= 8230 8263
imp 8264 89
all 8265
imp 8266 89
imp 2505 8267
imp 8262 8268
+ 8171 1
= 8270 8171
imp 8271 89
all 8272
imp 8273 89
+ 8171 17
+ 8275 1
+ 8171 5
= 8276 8277
imp 8278 89
all 8279
imp 8280 89
imp 108 8281
imp 8274 8282
all 8283
+ 6196 1
= 8285 112
imp 8286 89
all 8287
imp 8288 89
+ 6196 17
+ 8290 1
= 8291 135
imp 8292 89
all 8293
imp 8294 89
imp 108 8295
imp 8289 8296
all 8297
all 8298
spec 144 643 1721
spec 8299 643 8300
spec 8284 380 8301
spec 8269 636 8302
spec 92 643 1721
mp 8257 8303 8304
mp 642 8305 1721
mp 8220 8252 8306
mp 8199 8214 8307
+ 952 1
= 8309 7960
imp 8310 89
all 8311
imp 8312 89
= 8191 952
imp 8314 89
all 8315
imp 8316 89
= 8205 8154
imp 8318 89
all 8319
imp 8320 89
+ 8154 1
= 8322 5
imp 8323 89
all 8324
imp 8325 89
imp 8326 8209
imp 8321 8327
+ 8171 1022
+ 8329 1
= 8330 17
imp 8331 89
all 8332
imp 8333 89
= 8330 5
imp 8335 89
all 8336
imp 8337 89
imp 108 8338
imp 8334 8339
all 8340
spec 125 8212 1721
spec 8341 646 8342
spec 8328 647 8343
* 638 168
+ 8345 1
= 8346 952
imp 8347 89
all 8348
imp 8349 89
= 8191 8345
imp 8351 89
all 8352
imp 8353 89
* 848 380
= 8205 8355
imp 8356 89
all 8357
imp 8358 89
+ 8355 1
= 8360 5
imp 8361 89
all 8362
imp 8363 89
imp 8364 8209
imp 8359 8365
* 636 6
spec 8341 8367 8342
spec 8366 646 8368
= 8212 8367
= 8190 1
imp 8371 8209
spec 110 8212 1721
spec 8372 8367 8373
= 1 8345
mulS 636 5
law 8376
refl 8367
law 8378
subst 8375 8367 8212 8377 8379
mp 8370 8374 8380
mp 8354 8369 8381
= 8360 1120
imp 8383 89
all 8384
imp 8385 89
imp 4987 8386
imp 5158 8387
= 1023 1022
imp 8389 89
all 8390
imp 8391 89
* 1022 17
+ 8393 1
= 8394 1461
imp 8395 89
all 8396
imp 8397 89
imp 108 8398
imp 8392 8399
all 8400
= 2096 112
imp 8402 89
all 8403
imp 8404 89
* 1222 17
+ 8406 1
= 8407 148
imp 8408 89
all 8409
imp 8410 89
imp 108 8411
imp 8405 8412
all 8413
all 8414
spec 157 636 1721
spec 8415 636 8416
spec 8401 6 8417
spec 8388 1 8418
mp 5154 8419 5193
mp 186 8420 1721
mp 8350 8382 8421
mp 8317 8344 8422
= 647 647
spec 8311 17 1721
mp 8424 8425 8074
intro 8426
mp 8313 8423 8427
mp 8195 8308 8428
mp 8150 8189 8429
= 647 644
= 7960 1
imp 8432 8164
spec 110 647 1721
spec 8433 644 8434
= 1 7943
refl 644
law 8437
subst 8436 644 446 1721 8438
subst 8432 446 644 8439 1721
mp 8431 8435 8440
mp 8146 8430 8441
mp 8140 8141 8442
intro 8443
imp 204 89
spec 236 1 1721
spec 235 5 8446
mp 8445 8447 1721
mp 186 8444 8448
intro 8449
dne 8450
intro 8451
intro 8452
intro 8453
gen 8454
gen 8455
gen 8456
gen 8457
gen 8458
gen 8459
mp 657 8134 8460
intro 8461
+ 5 269
= 8463 127
spec 7338 269 1721
* 5 506
+ 17 8466
= 8467 1
= 25 42
spec 15 5 1721
spec 8469 269 8470
subst 8468 270 127 7909 8471
mp 8464 8465 8472
intro 8473
mp 7340 1721 8474
intro 8475
gen 8476
mp 273 7904 8477
intro 8478
dne 8479
intro 8480
gen 8481
gen 8482
gen 8483
gen 8484
mp 635 8462 8485
intro 8486
= 7 127
imp 8488 89
all 8489
imp 8490 89
* 6 446
s 8492
* 8493 1
* 7176 17
s 8495
= 8494 8496
imp 8497 89
all 8498
imp 8499 89
imp 8491 8500
all 8501
imp 8502 89
all 8503
imp 204 450
imp 326 8505
all 8506
* 6 590
s 8508
* 8509 1
* 5792 17
s 8511
= 8510 8512
imp 8513 89
all 8514
imp 8515 89
imp 501 8516
all 8517
imp 8518 89
all 8519
imp 8520 89
imp 8507 8521
imp 441 8522
spec 520 17 1721
spec 8523 5 8524
mp 571 8525 1721
mp 578 8526 1721
+ 7181 112
= 5 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 7767 8533
imp 8534 89
imp 774 6824
imp 758 8536
all 8537
all 8538
imp 8539 89
imp 8535 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
s 7906
* 505 446
+ 8547 17
* 8546 8548
+ 446 8549
= 8550 540
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 538 8555
imp 8556 89
* 7211 112
s 8558
* 7210 597
+ 8560 127
* 8559 8561
+ 597 8562
= 8563 599
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 596 8568
imp 8569 89
imp 606 8570
imp 589 8571
all 8572
all 8573
imp 8574 89
imp 8557 8575
imp 8576 89
s 399
* 263 127
+ 8579 5
* 8578 8580
+ 127 8581
spec 8543 8582 1721
= 25 505
imp 8584 89
all 8585
imp 8586 89
imp 121 6023
spec 175 5 1721
spec 8588 263 8589
= 128 505
imp 8591 89
all 8592
imp 8593 89
= 25 127
imp 8595 89
all 8596
imp 8597 89
= 113 446
imp 8599 89
all 8600
imp 8601 89
imp 6623 121
imp 8602 8603
= 128 17
imp 8605 89
all 8606
imp 8607 89
imp 108 710
imp 8608 8609
all 8610
spec 125 5 1721
spec 8611 112 8612
spec 8604 263 8613
mp 8598 8614 1721
+ 5691 1
= 8616 505
imp 8617 89
all 8618
imp 8619 89
= 128 5691
imp 8621 89
all 8622
imp 8623 89
* 51 446
= 6619 8625
imp 8626 89
all 8627
imp 8628 89
+ 8625 1
= 8630 5
imp 8631 89
all 8632
imp 8633 89
imp 8634 6623
imp 8629 8635
= 1030 17
imp 8637 89
all 8638
imp 8639 89
imp 108 6630
imp 8640 8641
all 8642
spec 125 112 1721
spec 8643 5287 8644
spec 8636 263 8645
= 112 5287
imp 2611 6623
spec 110 112 1721
spec 8648 5287 8649
= 1 5691
spec 56 112 1721
refl 5287
law 8653
subst 8651 5287 112 8652 8654
mp 8647 8650 8655
mp 8624 8646 8656
= 128 127
imp 8658 89
all 8659
imp 8660 89
= 8630 643
imp 8662 89
all 8663
imp 8664 89
imp 6623 8665
imp 4735 8666
= 313 638
imp 8668 89
all 8669
imp 8670 89
+ 4875 1
= 8672 952
imp 8673 89
all 8674
imp 8675 89
imp 108 8676
imp 8671 8677
all 8678
= 8672 148
imp 8680 89
all 8681
imp 8682 89
imp 108 8683
imp 571 8684
all 8685
all 8686
spec 157 51 1721
spec 8687 168 8688
spec 8679 112 8689
spec 8667 112 8690
mp 4731 8691 4744
spec 92 112 1721
mp 8661 8692 8693
mp 8620 8657 8694
mp 8594 8615 8695
mp 8587 8590 8696
mp 538 1721 8697
* 1 8580
+ 8699 127
* 8700 264
+ 8701 5
= 8582 8702
spec 8552 8700 1721
s 548
* 8705 8548
+ 446 8706
* 1 8548
+ 8708 446
* 8709 506
+ 8710 17
= 8707 8711
s 7768
* 7175 590
+ 8714 5
* 8713 8715
+ 590 8716
* 1 8715
+ 8718 590
* 8719 7176
+ 8720 5
= 8717 8721
all 8722
s 7791
* 7210 17
+ 8725 5
* 8724 8726
+ 17 8727
* 1 8726
+ 8729 17
* 8730 7211
+ 8731 5
= 8728 8732
all 8733
all 8734
spec 533 263 1721
spec 8735 127 8736
spec 8723 5 8737
spec 8712 1 8738
mp 8703 8704 8739
intro 8740
mp 8554 8698 8741
intro 8742
mp 8557 1721 8743
= 7846 8562
imp 8745 89
all 8746
imp 8747 89
* 6356 1
= 8749 5
imp 8750 89
all 8751
imp 8752 89
+ 765 5
= 8754 6393
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 6392 8759
imp 8760 89
imp 8753 8761
imp 6400 8762
+ 8714 112
* 8496 8764
= 169 6402
imp 8766 89
all 8767
imp 8768 89
+ 6407 17
= 798 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8769 8775
imp 8776 89
* 6402 1
= 8778 5
imp 8779 89
all 8780
imp 8781 89
+ 798 5
= 8783 8770
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8769 8788
imp 8789 89
imp 8782 8790
imp 8777 8791
all 8792
= 169 6951
imp 8794 89
all 8795
imp 8796 89
+ 6956 17
= 1036 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
* 6951 1
= 8806 5
imp 8807 89
all 8808
imp 8809 89
+ 1036 5
= 8811 8798
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8797 8816
imp 8817 89
imp 8810 8818
imp 8805 8819
all 8820
all 8821
= 1179 540
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 538 8827
imp 8828 89
+ 1179 5
= 8830 540
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 538 8835
imp 8836 89
imp 552 8837
imp 8829 8838
all 8839
all 8840
all 8841
spec 566 590 1721
spec 8842 446 8843
spec 8822 5 8844
spec 8793 1 8845
spec 8763 8765 8846
mp 606 8847 1721
= 7846 8559
imp 8849 89
all 8850
imp 8851 89
* 848 597
s 8853
* 8854 127
s 8855
= 8749 8856
imp 8857 89
all 8858
imp 8859 89
* 8856 5
= 8749 8861
imp 8862 89
all 8863
imp 8864 89
imp 8860 8865
= 8778 17
imp 8867 89
all 8868
imp 8869 89
= 8778 69
imp 8871 89
all 8872
imp 8873 89
imp 8870 8874
all 8875
spec 346 8493 1721
spec 8876 8496 8877
spec 8866 8764 8878
= 7 590
imp 8880 89
all 8881
imp 8882 89
* 6 597
s 8884
* 8885 1
= 8886 8856
imp 8887 89
all 8888
imp 8889 89
imp 8883 8890
spec 8891 5 1721
mp 589 8892 1721
mp 8852 8879 8893
mp 8748 8848 8894
intro 8895
intro 8896
gen 8897
gen 8898
mp 8574 8744 8899
intro 8900
mp 8577 8583 8901
intro 8902
mp 8545 1721 8903
intro 8904
gen 8905
mp 8504 8527 8906
intro 8907
dne 8908
intro 8909
intro 8910
intro 8911
gen 8912
gen 8913
gen 8914
gen 8915
mp 630 8487 8916
intro 8917
mp 538 1721 1721
intro 8919
intro 8920
mp 546 1721 8921
intro 8922
dne 8923
mp 538 1721 8924
mp 544 1721 1721
intro 8926
intro 8927
mp 546 1721 8928
intro 8929
dne 8930
+ 590 17
= 8932 8528
imp 8933 89
all 8934
imp 8935 89
= 7768 17
imp 8937 89
all 8938
+ 7216 127
= 3852 8940
imp 8941 89
all 8942
imp 8943 89
* 8 7176
+ 8945 112
= 8932 8946
spec 8942 8 1721
* 18 7211
+ 8949 127
= 6877 8950
* 5 7176
+ 8952 112
subst 3971 590 8953 1721 4080
* 17 7211
+ 8955 127
+ 8956 1
= 8957 8950
* 7211 5
= 1 8959
refl 7768
law 8961
subst 8960 7768 17 1721 8962
subst 4634 17 7768 8963 4642
+ 8956 8959
= 8965 1
* 127 446
* 1 8967
* 5 8967
+ 2637 112
+ 8969 8970
+ 5 8971
+ 4082 8972
+ 8968 8973
+ 1 8974
= 1 8950
= 8950 1
+ 8969 2637
+ 5 8978
+ 4082 8979
+ 8968 8980
+ 1 8981
+ 8982 112
* 446 590
* 5 8984
* 17 8984
+ 8986 2639
+ 17 8987
+ 3766 8988
+ 8985 8989
+ 5 8990
+ 8991 127
= 8992 1
+ 8981 112
+ 1 8994
+ 8990 127
+ 5 8996
= 8997 8
= 8996 1
+ 8980 112
+ 8968 9000
+ 8989 127
+ 8985 9002
+ 8985 1
= 9003 9004
= 9002 1
+ 8979 112
+ 4082 9007
+ 8988 127
+ 3766 9009
+ 3766 1
= 9010 9011
= 9009 1
+ 8978 112
+ 5 9014
+ 8987 127
+ 17 9016
= 9017 25
+ 8987 1
+ 2639 1
+ 8986 9020
= 9019 9021
* 590 597
* 112 9023
+ 9024 5
+ 9025 1
+ 9024 8
= 9026 9027
all 9028
spec 23 8969 1721
spec 9029 2637 9030
spec 9022 112 9031
refl 9015
law 9033
subst 9018 9014 8971 9032 9034
+ 8988 1
+ 17 9019
= 9036 9037
+ 112 8
= 159 9039
all 9040
spec 23 5 1721
spec 9041 8978 9042
spec 9038 112 9043
subst 9013 9015 8972 9035 9044
refl 9008
law 9046
subst 9012 9007 8972 9045 9047
+ 8989 1
+ 3766 9036
= 9049 9050
+ 3768 5
+ 9052 1
+ 3768 8
= 9053 9054
all 9055
spec 23 4082 1721
spec 9056 8979 9057
spec 9051 112 9058
subst 9006 9008 8973 9048 9059
refl 9001
law 9061
subst 9005 9000 8973 9060 9062
+ 8990 1
+ 8985 9049
= 9064 9065
* 17 9023
+ 9067 5
+ 9068 1
+ 9067 8
= 9069 9070
all 9071
spec 23 8968 1721
spec 9072 8980 9073
spec 9066 112 9074
subst 8999 9001 8974 9063 9075
refl 8995
law 9077
subst 8998 8994 8974 9076 9078
+ 8991 1
+ 5 9064
= 9080 9081
spec 23 1 1721
spec 22 8981 9083
spec 9082 112 9084
subst 8993 8995 8975 9079 9085
= 8950 4289
= 8949 1
+ 8967 446
+ 51 9089
* 13 9090
+ 5 17
+ 8984 590
+ 51 9093
* 9092 9094
= 9095 1
+ 8968 4082
+ 1 9097
+ 9098 8979
+ 8985 3766
+ 5 9100
+ 9101 8988
= 9102 1
+ 9097 8979
+ 1 9104
+ 9100 8988
+ 5 9106
= 9107 8
+ 9100 1
+ 8985 9011
= 9109 9110
spec 9072 4082 9073
spec 9111 8979 9112
refl 9105
law 9114
subst 9108 9104 8981 9113 9115
+ 9101 1
+ 5 9109
= 9117 9118
spec 22 9097 9083
spec 9119 8979 9120
subst 9103 9105 8982 9116 9121
* 1 9090
* 5 9090
+ 9123 9124
* 5 9094
* 17 9094
+ 9126 9127
= 9128 1
+ 9098 9124
+ 9101 9127
= 9131 9117
= 9127 1
* 5 51
* 5 9089
+ 9134 9135
* 17 51
* 17 9093
+ 9137 9138
= 9139 1
+ 5 9135
+ 17 9138
= 9142 25
+ 8984 1
* 17 9144
+ 8986 70
= 9145 9146
* 112 8
+ 148 335
= 9148 9149
all 9150
spec 74 5 1721
spec 9151 8967 9152
spec 9147 446 9153
refl 9141
law 9155
subst 9143 9135 8978 9154 9156
+ 1 9138
= 9139 9158
spec 53 5 1721
refl 9136
law 9161
subst 9159 9134 5 9160 9162
subst 9140 9141 8979 9157 9163
* 17 313
+ 9137 70
= 9165 9166
spec 9151 51 9152
spec 9167 9089 9168
subst 9133 9136 8979 9164 9169
refl 9130
law 9171
subst 9132 9124 8979 9170 9172
+ 1 9127
= 9128 9174
= 9126 1
* 1 9089
+ 52 9177
* 5 9093
+ 9134 9179
= 9180 1
+ 1 9177
+ 5 9179
= 9183 8
* 5 9144
+ 8985 59
= 9185 9186
spec 74 1 1721
spec 73 8967 9188
spec 9187 446 9189
refl 9182
law 9191
subst 9184 9177 9097 9190 9192
+ 1 9179
= 9180 9194
refl 9178
law 9196
subst 9195 52 1 2188 9197
subst 9181 9182 9098 9193 9198
* 5 313
+ 9134 59
= 9200 9201
spec 73 51 9188
spec 9202 9089 9203
subst 9176 9178 9098 9199 9204
refl 9125
law 9206
subst 9175 9123 9098 9205 9207
subst 9129 9130 9099 9173 9208
* 9092 1
+ 59 70
= 9210 9211
spec 80 1 1721
spec 79 5 9213
spec 9212 9090 9214
subst 9096 9125 9099 9209 9215
subst 9096 9099 8982 9122 9216
* 13 7176
* 9092 7211
= 9219 9210
= 7211 1
+ 9089 51
+ 9093 51
= 9223 1
+ 51 446
+ 8967 9225
+ 8984 313
+ 51 9144
= 9227 9228
+ 9023 8
+ 9023 1
+ 5 9231
= 9230 9232
all 9233
spec 34 8967 1721
spec 9234 51 9235
spec 9229 446 9236
+ 446 51
+ 8967 9238
+ 590 51
+ 8984 9240
= 9241 9144
+ 1 590
= 1030 9243
spec 15 446 1721
spec 9244 51 9245
refl 9239
law 9247
subst 9242 9238 9225 9246 9248
+ 9093 1
+ 8984 1030
= 9250 9251
+ 9023 5
+ 9253 1
= 9254 9230
all 9255
spec 23 8967 1721
spec 9256 446 9257
spec 9252 51 9258
subst 9224 9239 9226 9249 9259
subst 9224 9226 9090 9237 9260
s 9089
= 1 9223
+ 9089 0
s 9264
+ 9093 0
s 9266
= 9267 193
add0 9089
law 9269
refl 9265
law 9271
subst 9268 9264 9089 9270 9272
addS 9089 0
law 9274
subst 9224 9265 9262 9273 9275
refl 9222
law 9277
subst 9263 9222 9262 9276 9278
= 7211 193
= 7210 1
+ 51 127
* 9282 446
* 9225 590
= 9284 1
+ 446 8967
spec 9244 8967 9245
+ 8625 8967
* 51 590
+ 9289 8984
+ 1 8984
= 9290 9291
spec 56 446 1721
refl 9288
law 9294
subst 9292 8625 446 9293 9295
* 9225 1
* 446 1
+ 55 9298
= 9297 9299
+ 51 5
* 9301 1
+ 55 59
= 9302 9303
all 9304
spec 80 51 1721
spec 9305 127 9306
spec 9300 446 9307
subst 9285 9288 9286 9296 9308
subst 9285 9286 9089 9287 9309
= 7210 2630
= 638 1
+ 127 51
= 6619 4294
spec 15 127 1721
spec 9314 51 9315
= 1 9238
= 9238 1
+ 127 0
s 9319
+ 446 0
s 9321
= 9322 193
add0 127
law 9324
refl 9320
law 9326
subst 9323 9319 127 9325 9327
addS 127 0
law 9329
subst 9318 9320 636 9328 9330
refl 9313
law 9332
subst 9317 9313 636 9331 9333
subst 9312 9313 9282 9316 9334
refl 7175
law 9336
subst 9311 636 9282 9335 9337
subst 9281 9283 9089 9310 9338
refl 7176
law 9340
subst 9280 7175 9089 9339 9341
subst 9221 9262 9222 9279 9342
subst 9221 9222 9090 9261 9343
refl 9218
law 9345
subst 9220 7176 9090 9344 9346
= 8949 7216
spec 8469 1 8470
refl 8945
law 9350
subst 9348 8 13 9349 9351
subst 9088 9218 9091 9347 9352
subst 9088 9091 8982 9217 9353
refl 8946
law 9355
subst 9087 8945 8982 9354 9356
subst 8977 8983 8975 9086 9357
subst 8976 8946 8975 9358 9356
+ 8972 9098
+ 2639 127
+ 8986 9361
+ 17 9362
+ 9363 9101
= 9364 1
+ 4082 8971
+ 8968 9366
+ 1 9367
+ 5 9368
+ 3766 9362
+ 8985 9370
+ 5 9371
+ 17 9372
= 9373 1
+ 5 9367
+ 1 9375
+ 17 9371
+ 5 9377
= 9378 8
= 9377 1
+ 5 9366
+ 8968 9381
+ 17 9370
+ 8985 9383
= 9384 9004
+ 17 9011
+ 3766 25
= 9386 9387
+ 5 113
= 9039 9389
all 9390
spec 34 5 1721
spec 9391 4082 9392
spec 9388 8971 9393
refl 9382
law 9395
subst 9385 9381 8973 9394 9396
+ 17 9004
+ 8985 25
= 9398 9399
spec 9391 8968 9392
spec 9400 9366 9401
subst 9380 9382 8974 9397 9402
refl 9376
law 9404
subst 9379 9375 8974 9403 9405
spec 9391 1 9392
spec 32 9367 9407
subst 9374 9376 8975 9406 9408
+ 8971 9098
+ 5 9410
+ 9362 9101
+ 17 9412
= 9413 25
= 9412 1
+ 4082 8970
+ 8968 9416
+ 1 9417
+ 8969 9418
+ 3766 9361
+ 8985 9420
+ 5 9421
+ 8986 9422
= 9423 1
+ 8969 9417
+ 1 9425
+ 8986 9421
+ 5 9427
= 9428 8
= 9427 1
+ 8969 9416
+ 8968 9431
+ 8986 9420
+ 8985 9433
= 9434 9004
+ 8986 9011
+ 8986 1
+ 3766 9437
= 9436 9438
+ 9024 1
+ 5 9440
= 9027 9441
all 9442
spec 34 8969 1721
spec 9443 4082 9444
spec 9439 8970 9445
refl 9432
law 9447
subst 9435 9431 9366 9446 9448
+ 8986 9004
+ 8985 9437
= 9450 9451
spec 9443 8968 9444
spec 9452 9416 9453
subst 9430 9432 9367 9449 9454
refl 9426
law 9456
subst 9429 9425 9367 9455 9457
+ 8986 8
+ 5 9437
= 9459 9460
spec 9443 1 9444
spec 9461 9417 9462
subst 9424 9426 9368 9458 9463
+ 8970 9098
+ 8969 9465
+ 9361 9101
+ 8986 9467
= 9468 9437
= 9467 1
+ 4082 112
+ 8968 9471
+ 1 9472
+ 2637 9473
+ 3766 127
+ 8985 9475
+ 5 9476
+ 2639 9477
= 9478 1
+ 2637 9472
+ 1 9480
+ 2639 9476
+ 5 9482
= 9483 8
= 9482 1
+ 2637 9471
+ 8968 9486
+ 2639 9475
+ 8985 9488
= 9489 9004
+ 2639 9011
+ 3766 9020
= 9491 9492
* 112 597
+ 9494 8
+ 9494 1
+ 5 9496
= 9495 9497
all 9498
spec 34 2637 1721
spec 9499 4082 9500
spec 9493 112 9501
refl 9487
law 9503
subst 9490 9486 9416 9502 9504
+ 2639 9004
+ 8985 9020
= 9506 9507
spec 9499 8968 9500
spec 9508 9471 9509
subst 9485 9487 9417 9505 9510
refl 9481
law 9512
subst 9484 9480 9417 9511 9513
+ 2639 8
+ 5 9020
= 9515 9516
spec 9499 1 9500
spec 9517 9472 9518
subst 9479 9481 9418 9514 9519
+ 112 9098
+ 2637 9521
+ 127 9101
+ 2639 9523
= 9524 9020
= 9523 1
+ 112 9097
+ 1 9527
+ 127 9100
+ 5 9529
= 9530 8
= 9529 1
+ 112 4082
+ 8968 9533
+ 127 3766
+ 8985 9535
= 9536 9004
= 128 4289
spec 15 112 1721
spec 9538 4082 9539
refl 9534
law 9541
subst 9537 9533 9471 9540 9542
+ 127 9004
+ 8985 128
= 9544 9545
+ 446 8
+ 5 6619
= 9547 9548
all 9549
spec 34 112 1721
spec 9550 8968 9551
spec 9546 4082 9552
subst 9532 9534 9472 9543 9553
refl 9528
law 9555
subst 9531 9527 9472 9554 9556
+ 127 8
+ 5 128
= 9558 9559
spec 9550 1 9551
spec 9560 9097 9561
subst 9526 9528 9473 9557 9562
refl 9522
law 9564
subst 9525 9521 9473 9563 9565
+ 9361 1
+ 2639 128
= 9567 9568
+ 9494 5
+ 9570 1
= 9571 9495
all 9572
spec 23 2637 1721
spec 9573 112 9574
spec 9569 9098 9575
subst 9470 9522 9474 9566 9576
subst 9470 9474 9418 9520 9577
refl 9466
law 9579
subst 9469 9465 9418 9578 9580
+ 9362 1
+ 8986 9567
= 9582 9583
spec 9029 8970 9030
spec 9584 9098 9585
subst 9415 9466 9419 9581 9586
subst 9415 9419 9368 9464 9587
refl 9411
law 9589
subst 9414 9410 9368 9588 9590
+ 9363 1
+ 17 9582
= 9592 9593
spec 9041 8971 9042
spec 9594 9098 9595
subst 9365 9411 9369 9591 9596
subst 9365 9369 8975 9409 9597
+ 8972 7768
+ 9363 8959
= 9600 9592
= 8959 1
* 9090 1
* 9094 5
= 9604 1
* 9089 1
+ 55 9606
* 9093 5
+ 244 9608
= 9609 1
+ 1 9606
+ 5 9608
= 9612 8
= 9608 1
* 8967 1
+ 9615 9298
* 8984 5
+ 9617 3774
= 9618 1
+ 8968 9298
+ 8985 3774
= 9621 9004
spec 2631 1 2632
refl 9620
law 9624
subst 9622 9298 4082 9623 9625
+ 1 3774
= 9618 9627
= 9617 1
* 127 4082
* 446 3766
= 9631 1
* 1 127
* 9633 446
* 2637 1
* 5 9298
= 9635 9636
spec 86 1 1721
spec 85 127 9638
spec 9637 446 9639
* 127 1
* 9641 446
* 2650 590
= 9643 2630
= 9298 4082
spec 66 127 1721
spec 9645 1 9646
refl 9642
law 9648
subst 9644 9641 9633 9647 9649
= 1 9643
* 2650 1
* 446 59
= 9652 9653
* 3774 1
* 590 59
= 9655 9656
all 9657
spec 86 127 1721
spec 9658 1 9659
spec 9654 446 9660
subst 9651 9642 9630 9661 9649
subst 9632 9642 9634 9650 9662
subst 9632 9634 8968 9640 9663
* 127 9298
* 446 3774
= 9666 9298
refl 9665
law 9668
subst 9667 9298 4082 9623 9669
* 8984 1
* 446 2603
= 9671 9672
spec 9658 446 9659
spec 9673 1 9674
subst 9629 9665 9630 9670 9675
subst 9629 9630 8968 9664 9676
refl 9616
law 9678
subst 9628 9615 8968 9677 9679
subst 9619 9620 9097 9626 9680
* 9093 1
+ 9671 2603
= 9682 9683
* 9253 1
* 9023 1
+ 9686 59
= 9685 9687
all 9688
spec 80 8967 1721
spec 9689 446 9690
spec 9684 1 9691
subst 9614 9616 9097 9681 9692
refl 9611
law 9694
subst 9613 9606 9097 9693 9695
+ 1 9608
= 9609 9697
refl 9607
law 9699
subst 9698 55 1 2190 9700
subst 9610 9611 9098 9696 9701
* 9094 1
+ 55 9682
= 9703 9704
spec 9305 9089 9306
spec 9705 1 9706
subst 9605 9607 9098 9702 9707
= 8959 64
subst 9709 7176 9090 9344 8962
subst 9602 9603 9098 9708 9710
refl 9599
law 9712
subst 9601 7768 9098 9711 9713
+ 1 8959
= 8965 9715
= 8956 1
= 8956 4289
= 8955 1
= 8955 70
refl 8952
law 9721
subst 9720 7176 9090 9344 9722
subst 9719 9124 8979 9170 9723
refl 8953
law 9725
subst 9718 8952 8979 9724 9726
subst 9717 9007 8972 9045 9727
+ 8953 7768
refl 9729
law 9730
subst 9716 8953 8972 9728 9731
subst 8966 9599 9360 9714 9732
subst 8966 9360 8975 9598 9733
subst 8966 8975 8946 9359 9734
subst 8958 7768 17 8964 9735
subst 8951 8953 590 8954 9736
mp 8947 8948 9737
intro 9738
mp 8944 1721 9739
intro 9740
gen 9741
mp 8939 1721 9742
intro 9743
dne 9744
mp 8936 1721 9745
intro 9746
gen 9747
mp 543 8931 9748
intro 9749
dne 9750
mp 557 8925 9751
intro 9752
intro 9753
intro 9754
gen 9755
gen 9756
gen 9757
gen 9758
gen 9759
mp 567 8918 9760
intro 9761
+ 3962 17
* 741 9763
+ 112 9764
= 9765 1
* 5 112
* 1 9767
* 1 2622
* 112 112
* 17 9770
* 1 9771
+ 17 2622
+ 5 9773
+ 9772 9774
+ 9769 9775
+ 9768 9776
+ 64 9777
* 5 9763
+ 9779 112
* 9780 636
+ 9781 17
= 1 9782
= 9782 1
+ 9772 9773
+ 9769 9785
+ 9768 9786
+ 64 9787
+ 9788 5
* 17 127
* 5 9790
* 112 127
* 5 9792
* 127 127
* 112 9794
* 5 9795
+ 112 9792
+ 9796 9797
+ 9793 9798
+ 9791 9799
+ 2620 9800
+ 9801 17
= 9802 1
+ 9787 5
+ 64 9804
+ 9800 17
+ 2620 9806
+ 2620 1
= 9807 9808
= 9806 1
+ 9786 5
+ 9768 9811
+ 9799 17
+ 9791 9813
+ 9791 1
= 9814 9815
= 9813 1
+ 9785 5
+ 9769 9818
+ 9798 17
+ 9793 9820
+ 9793 1
= 9821 9822
= 9820 1
+ 9773 5
+ 9772 9825
+ 9797 17
+ 9796 9827
+ 9796 1
= 9828 9829
= 9827 1
+ 5 2622
+ 17 9832
+ 112 25
+ 17 113
= 9834 9835
all 9560
spec 34 17 1721
spec 9837 5 9838
spec 9836 2622 9839
+ 2622 5
+ 17 9841
+ 9792 17
+ 112 9843
= 9844 113
+ 9792 1
+ 1 9792
= 9846 9847
spec 15 2622 1721
spec 9848 5 9849
refl 9842
law 9851
subst 9845 9841 9832 9850 9852
+ 9797 1
+ 112 9846
= 9854 9855
+ 6694 1
= 9857 9558
all 9858
spec 23 17 1721
spec 9859 2622 9860
spec 9856 5 9861
subst 9831 9842 9833 9853 9862
subst 9831 9833 9774 9840 9863
refl 9826
law 9865
subst 9830 9825 9774 9864 9866
+ 9798 1
+ 9796 9854
= 9868 9869
* 446 446
* 127 9871
* 17 9872
+ 9873 5
+ 9874 1
+ 9873 8
= 9875 9876
all 9877
spec 23 9772 1721
spec 9878 9773 9879
spec 9870 5 9880
subst 9824 9826 9775 9867 9881
refl 9819
law 9883
subst 9823 9818 9775 9882 9884
+ 9799 1
+ 9793 9868
= 9886 9887
* 17 8967
+ 9889 5
+ 9890 1
+ 9889 8
= 9891 9892
all 9893
spec 23 9769 1721
spec 9894 9785 9895
spec 9888 5 9896
subst 9817 9819 9776 9885 9897
refl 9812
law 9899
subst 9816 9811 9776 9898 9900
+ 9800 1
+ 9791 9886
= 9902 9903
* 112 446
* 17 9905
+ 9906 5
+ 9907 1
+ 9906 8
= 9908 9909
all 9910
spec 23 9768 1721
spec 9911 9786 9912
spec 9904 5 9913
subst 9810 9812 9777 9901 9914
refl 9805
law 9916
subst 9809 9804 9777 9915 9917
+ 9801 1
+ 2620 9902
= 9919 9920
+ 9841 1
+ 2622 8
= 9922 9923
all 9924
spec 23 64 1721
spec 9925 9787 9926
spec 9921 5 9927
subst 9803 9805 9778 9918 9928
= 9782 42
= 9781 1
+ 9769 17
+ 64 9932
+ 51 112
* 9933 9934
+ 9793 112
+ 2620 9936
* 9937 9282
= 9938 1
+ 64 9768
+ 9940 9786
+ 2620 9791
+ 9942 1
+ 2620 9815
= 9943 9944
spec 9925 9768 9926
spec 9945 9786 9946
* 64 9934
* 9932 9934
+ 9948 9949
* 2620 9282
* 9936 9282
+ 9951 9952
= 9953 1
+ 9940 9949
+ 9942 9952
= 9956 9943
= 9952 1
+ 9769 9772
+ 9959 9773
+ 9793 9796
+ 9961 1
+ 9793 9829
= 9962 9963
spec 9894 9772 9895
spec 9964 9773 9965
* 9769 9934
* 17 9934
+ 9967 9968
* 9793 9282
* 112 9282
+ 9970 9971
= 9972 1
+ 9959 9968
+ 9961 9971
= 9975 9962
= 9971 1
+ 9137 2622
* 112 51
+ 9979 9792
= 9980 9847
spec 53 17 1721
refl 9978
law 9983
subst 9981 9137 17 9982 9984
* 112 313
+ 9979 335
= 9986 9987
* 127 8
* 127 5
+ 9990 9641
= 9989 9991
all 9992
spec 74 17 1721
spec 9993 51 9994
spec 9988 112 9995
subst 9977 9978 9773 9985 9996
refl 9974
law 9998
subst 9976 9968 9773 9997 9999
+ 1 9971
= 9972 10001
= 9970 1
* 9769 51
* 9769 112
+ 10004 10005
* 9793 51
* 9793 127
+ 10007 10008
= 10009 1
+ 9769 10005
+ 9793 10008
= 10012 9822
= 10008 1
* 2622 112
* 1 10015
* 9792 127
* 5 10017
= 10018 59
* 9792 1
* 112 9641
= 10020 10021
* 9990 1
* 127 59
= 10023 10024
all 10025
spec 86 17 1721
spec 10026 112 10027
spec 10022 112 10028
refl 10016
law 10030
subst 10019 10015 9771 10029 10031
* 9793 1
* 5 10020
= 10033 10034
spec 85 2622 9638
spec 10035 112 10036
subst 10014 10016 9772 10032 10037
refl 10011
law 10039
subst 10013 10005 9772 10038 10040
+ 1 10008
= 10009 10042
spec 53 9769 1721
refl 10006
law 10045
subst 10043 10004 9769 10044 10046
subst 10010 10011 9959 10041 10047
* 9793 313
+ 10007 10033
= 10049 10050
* 9889 8
* 9889 5
* 9889 1
+ 10053 10054
= 10052 10055
all 10056
spec 74 9769 1721
spec 10057 51 10058
spec 10051 112 10059
subst 10003 10006 9959 10048 10060
refl 9969
law 10062
subst 10002 9967 9959 10061 10063
subst 9973 9974 9960 10000 10064
* 9936 1
+ 10033 335
= 10066 10067
* 9890 1
+ 10054 59
= 10069 10070
all 10071
spec 80 9769 1721
spec 10072 17 10073
spec 10068 9934 10074
subst 9958 9969 9960 10065 10075
subst 9958 9960 9786 9966 10076
refl 9955
law 10078
subst 9957 9949 9786 10077 10079
+ 1 9952
= 9953 10081
= 9951 1
* 64 51
* 64 112
+ 10084 10085
* 2620 51
* 2620 127
+ 10087 10088
= 10089 1
+ 64 10085
+ 2620 10088
= 10092 9808
* 2620 1
* 5 70
= 10094 10095
spec 85 5 9638
spec 10096 112 10097
refl 10091
law 10099
subst 10093 10085 9768 10098 10100
+ 1 10088
= 10089 10102
spec 53 64 1721
refl 10086
law 10105
subst 10103 10084 64 10104 10106
subst 10090 10091 9940 10101 10107
* 2620 313
+ 10087 10094
= 10109 10110
* 2622 8
* 2622 5
+ 10113 2686
= 10112 10114
all 10115
spec 74 64 1721
spec 10116 51 10117
spec 10111 112 10118
subst 10083 10086 9940 10108 10119
refl 9950
law 10121
subst 10082 9948 9940 10120 10122
subst 9954 9955 9941 10080 10123
* 9937 1
+ 10094 10066
= 10125 10126
* 9841 1
+ 2686 59
= 10128 10129
all 10130
spec 80 64 1721
spec 10131 9932 10132
spec 10127 9934 10133
subst 9939 9950 9941 10124 10134
subst 9939 9941 9788 9947 10135
* 9933 380
* 9937 636
= 10138 10125
= 636 1
+ 112 51
spec 9538 51 9539
= 1 9313
= 9313 1
+ 112 0
s 10145
= 9320 193
add0 112
law 10148
refl 10146
law 10150
subst 10147 10145 112 10149 10151
addS 112 0
law 10153
subst 10144 10146 380 10152 10154
refl 10141
law 10156
subst 10143 10141 380 10155 10157
subst 10140 10141 9934 10142 10158
refl 10137
law 10160
subst 10139 380 9934 10159 10161
* 1 636
= 9781 10163
= 9780 1
+ 64 9769
+ 10166 17
+ 2620 9793
+ 10168 1
+ 2620 9822
= 10169 10170
spec 9925 9769 9926
spec 10171 17 10172
= 9780 6877
= 9779 1
* 1 9832
* 5 25
+ 2620 59
= 10177 10178
spec 73 5 9188
spec 10179 2622 10180
= 9779 59
= 9763 1
= 9763 42
= 9641 9633
spec 66 112 1721
spec 10185 17 10186
refl 523
law 10188
subst 10184 430 2622 10187 10189
subst 10183 9841 9832 9850 10190
refl 526
law 10192
subst 10182 523 9832 10191 10193
subst 10175 10176 10166 10181 10194
refl 527
law 10196
subst 10174 526 10166 10195 10197
subst 10165 10167 9933 10173 10198
refl 528
law 10200
subst 10164 527 9933 10199 10201
subst 9931 10137 9935 10162 10202
subst 9931 9935 9788 10136 10203
refl 529
law 10205
subst 9930 528 9788 10204 10206
subst 9784 9789 9778 9929 10207
subst 9783 529 9778 10208 10206
+ 9772 9832
+ 9769 10210
+ 9768 10211
+ 64 10212
+ 17 10213
+ 17 9792
+ 9796 10215
+ 9793 10216
+ 9791 10217
+ 2620 10218
+ 112 10219
= 10220 1
+ 17 10212
+ 64 10222
+ 112 10218
+ 2620 10224
= 10225 9808
= 10224 1
+ 17 10211
+ 9768 10228
+ 112 10217
+ 9791 10230
= 10231 9815
= 10230 1
+ 17 10210
+ 9769 10234
+ 112 10216
+ 9793 10236
= 10237 9822
= 10236 1
+ 9772 9833
+ 112 10215
+ 9796 10241
= 10242 9829
refl 10240
law 10244
subst 10243 9833 9774 9840 10245
+ 112 9829
+ 9796 113
= 10247 10248
spec 9837 9772 9838
spec 10249 9832 10250
subst 10239 10240 9775 10246 10251
refl 10235
law 10253
subst 10238 10234 9775 10252 10254
+ 112 9822
+ 9793 113
= 10256 10257
spec 9837 9769 9838
spec 10258 10210 10259
subst 10233 10235 9776 10255 10260
refl 10229
law 10262
subst 10232 10228 9776 10261 10263
+ 112 9815
+ 9791 113
= 10265 10266
spec 9837 9768 9838
spec 10267 10211 10268
subst 10227 10229 9777 10264 10269
refl 10223
law 10271
subst 10226 10222 9777 10270 10272
+ 112 9808
+ 2620 113
= 10274 10275
spec 9837 64 9838
spec 10276 10212 10277
subst 10221 10223 9778 10273 10278
= 9765 113
= 9764 1
+ 1 2654
+ 51 10282
* 10283 9832
* 5 127
+ 5 10285
+ 51 10286
* 10287 10215
= 10288 1
+ 9768 9959
+ 64 10290
+ 9832 10291
+ 9791 9961
+ 2620 10293
+ 10215 10294
= 10295 1
+ 9772 2622
+ 9769 10297
+ 9768 10298
+ 64 10299
+ 5 10300
+ 9796 9792
+ 9793 10302
+ 9791 10303
+ 2620 10304
+ 17 10305
= 10306 1
+ 5 10299
+ 64 10308
+ 17 10304
+ 2620 10310
= 10311 9808
= 10310 1
+ 5 10298
+ 9768 10314
+ 17 10303
+ 9791 10316
= 10317 9815
= 10316 1
+ 5 10297
+ 9769 10320
+ 17 10302
+ 9793 10322
= 10323 9822
+ 17 9829
+ 9796 25
= 10325 10326
spec 9391 9772 9392
spec 10327 2622 10328
refl 10321
law 10330
subst 10324 10320 10210 10329 10331
+ 17 9822
+ 9793 25
= 10333 10334
spec 9391 9769 9392
spec 10335 10297 10336
subst 10319 10321 10211 10332 10337
refl 10315
law 10339
subst 10318 10314 10211 10338 10340
+ 17 9815
+ 9791 25
= 10342 10343
spec 9391 9768 9392
spec 10344 10298 10345
subst 10313 10315 10212 10341 10346
refl 10309
law 10348
subst 10312 10308 10212 10347 10349
+ 17 9808
+ 2620 25
= 10351 10352
spec 9391 64 9392
spec 10353 10299 10354
subst 10307 10309 10213 10350 10355
+ 2622 10291
+ 5 10357
+ 9792 10294
+ 17 10359
= 10360 25
= 10359 1
+ 2622 10290
+ 64 10363
+ 9792 10293
+ 2620 10365
= 10366 9808
= 10365 1
+ 2622 9959
+ 9768 10369
+ 9792 9961
+ 9791 10371
= 10372 9815
= 10371 1
+ 2622 9772
+ 9769 10375
+ 9792 9796
+ 9793 10377
= 10378 9822
spec 9848 9772 9849
refl 10376
law 10381
subst 10379 10375 10297 10380 10382
+ 9792 9822
+ 9793 9846
= 10384 10385
+ 8967 8
+ 8967 1
+ 5 10388
= 10387 10389
all 10390
spec 34 2622 1721
spec 10391 9769 10392
spec 10386 9772 10393
subst 10374 10376 10298 10383 10394
refl 10370
law 10396
subst 10373 10369 10298 10395 10397
+ 9792 9815
+ 9791 9846
= 10399 10400
spec 10391 9768 10392
spec 10401 9959 10402
subst 10368 10370 10299 10398 10403
refl 10364
law 10405
subst 10367 10363 10299 10404 10406
+ 9792 9808
+ 2620 9846
= 10408 10409
spec 10391 64 10392
spec 10410 10290 10411
subst 10362 10364 10300 10407 10412
refl 10358
law 10414
subst 10361 10357 10300 10413 10415
+ 10215 1
+ 17 9846
= 10417 10418
spec 9041 2622 9042
spec 10419 10291 10420
subst 10296 10358 10301 10416 10421
subst 10296 10301 10213 10356 10422
* 51 9832
* 10282 9832
+ 10424 10425
* 51 10215
* 10286 10215
+ 10427 10428
= 10429 1
+ 9832 10425
+ 10215 10428
= 10432 10417
= 10428 1
+ 9768 9772
+ 10166 10435
+ 9791 9796
+ 10168 10437
= 10438 1
+ 9769 10435
+ 64 10440
+ 9793 10437
+ 2620 10442
= 10443 9808
+ 9793 9815
+ 9791 9822
= 10445 10446
+ 9889 1
+ 5 10448
= 9892 10449
all 10450
spec 34 9769 1721
spec 10451 9768 10452
spec 10447 9772 10453
refl 10441
law 10455
subst 10444 10440 10290 10454 10456
spec 10171 10435 10172
subst 10439 10441 10291 10457 10458
* 2654 9832
+ 10176 10460
* 5 10215
* 10285 10215
+ 10462 10463
= 10464 1
+ 10166 10460
+ 10168 10463
= 10467 10169
= 10463 1
* 2654 5
* 2654 2622
+ 10470 10471
* 10285 17
* 10285 9792
+ 10473 10474
= 10475 1
+ 9768 10471
+ 9791 10474
= 10478 9815
= 10474 1
* 112 2622
* 1 10481
* 127 9792
* 5 10483
= 10484 59
= 10483 1
* 430 112
* 3962 127
= 10488 9633
refl 10487
law 10490
subst 10489 430 2622 10187 10491
= 1 10488
* 3962 1
* 127 335
= 10494 10495
all 9654
spec 86 112 1721
spec 10497 17 10498
spec 10496 112 10499
subst 10493 10487 10481 10500 10491
subst 10486 10487 10015 10492 10501
subst 10486 10015 9771 10029 10502
refl 10482
law 10504
subst 10485 10481 9771 10503 10505
* 10285 1
* 5 9641
= 10507 10508
spec 85 112 9638
spec 10509 2622 10510
subst 10480 10482 9772 10506 10511
refl 10477
law 10513
subst 10479 10471 9772 10512 10514
+ 1 10474
= 10475 10516
= 10473 1
* 1 148
* 5 146
= 10520 59
spec 10185 5 10186
refl 10519
law 10523
subst 10521 148 9767 10522 10524
spec 10509 5 10510
subst 10518 10519 9768 10525 10526
refl 10472
law 10528
subst 10517 10470 9768 10527 10529
subst 10476 10477 10435 10515 10530
* 10285 25
+ 10473 10507
= 10532 10533
* 2615 8
* 2615 5
* 2615 1
+ 10536 10537
= 10535 10538
all 10539
spec 74 2654 1721
spec 10540 5 10541
spec 10534 2622 10542
subst 10469 10472 10435 10531 10543
refl 10466
law 10545
subst 10468 10460 10435 10544 10546
+ 1 10463
= 10464 10548
refl 10461
law 10550
subst 10549 10176 10166 10181 10551
subst 10465 10466 10436 10547 10552
* 10286 1
+ 59 10507
= 10554 10555
spec 79 2654 9213
spec 10556 9832 10557
subst 10434 10461 10436 10553 10558
subst 10434 10436 10291 10459 10559
refl 10431
law 10561
subst 10433 10425 10291 10560 10562
+ 1 10428
= 10429 10564
= 10427 1
* 51 2622
+ 244 10567
* 51 9792
+ 4875 10569
= 10570 1
+ 5 10567
+ 17 10569
= 10573 25
spec 56 2622 1721
refl 10572
law 10576
subst 10574 10567 2622 10575 10577
+ 1 10569
= 10570 10579
spec 56 5 1721
refl 10568
law 10582
subst 10580 244 5 10581 10583
subst 10571 10572 9832 10578 10584
* 51 25
+ 4875 55
= 10586 10587
* 51 8
+ 244 55
= 10589 10590
all 10591
spec 74 51 1721
spec 10592 5 10593
spec 10588 2622 10594
subst 10566 10568 9832 10585 10595
refl 10426
law 10597
subst 10565 10424 9832 10596 10598
subst 10430 10431 10292 10563 10599
* 10287 1
+ 55 10554
= 10601 10602
spec 9305 10282 9306
spec 10603 9832 10604
subst 10289 10426 10292 10600 10605
subst 10289 10292 10213 10423 10606
* 10283 523
* 10287 9763
= 10609 10601
refl 10608
law 10611
subst 10610 523 9832 10191 10612
* 1 9763
= 9764 10614
= 741 1
+ 10282 51
+ 10286 51
= 10618 1
+ 51 2654
+ 1 10620
+ 5 313
+ 51 8
= 10622 10623
spec 34 1 1721
spec 33 51 10625
spec 10624 2654 10626
+ 2654 51
+ 1 10628
+ 10285 51
+ 5 10630
= 10631 8
+ 10285 1
+ 1 10285
= 10633 10634
spec 15 2654 1721
spec 10635 51 10636
refl 10629
law 10638
subst 10632 10628 10620 10637 10639
+ 10286 1
+ 5 10633
= 10641 10642
spec 22 2654 9083
spec 10643 51 10644
subst 10619 10629 10621 10640 10645
subst 10619 10621 10283 10627 10646
s 10282
= 1 10618
+ 10282 0
s 10650
+ 10286 0
s 10652
= 10653 193
add0 10282
law 10655
refl 10651
law 10657
subst 10654 10650 10282 10656 10658
addS 10282 0
law 10660
subst 10619 10651 10648 10659 10661
refl 10617
law 10663
subst 10649 10617 10648 10662 10664
= 741 193
= 643 1
* 9934 1
* 9282 5
= 10669 1
+ 55 335
+ 244 9990
= 10672 1
+ 1 335
+ 5 9990
= 10675 8
spec 10185 1 10186
refl 10674
law 10678
subst 10676 335 2654 10677 10679
+ 1 9990
= 10672 10681
refl 10671
law 10683
subst 10682 55 1 2190 10684
subst 10673 10674 10282 10680 10685
* 9282 1
+ 55 9641
= 10687 10688
spec 9305 112 9306
spec 10689 1 10690
subst 10670 10671 10282 10686 10691
= 643 64
refl 385
law 10694
subst 10693 380 9934 10159 10695
subst 10667 10668 10282 10692 10696
refl 522
law 10698
subst 10666 385 10282 10697 10699
subst 10616 10648 10617 10665 10700
subst 10616 10617 10283 10647 10701
refl 524
law 10703
subst 10615 522 10283 10702 10704
subst 10281 10608 10284 10613 10705
subst 10281 10284 10213 10607 10706
refl 525
law 10708
subst 10280 524 10213 10707 10709
subst 9766 10214 9778 10279 10710
subst 9766 9778 529 10209 10711
gen 10712
gen 10713
gen 10714
gen 10715
mp 534 9762 10716
intro 10717
imp 501 8500
all 10719
imp 10720 89
all 10721
imp 10722 89
imp 204 10723
all 10724
spec 10724 1 1721
spec 92 1 1721
mp 92 10726 10727
intro 10728
imp 384 8500
all 10730
imp 10731 89
all 10732
imp 10733 89
imp 234 10734
imp 10724 10735
all 10736
imp 1449 512
all 10738
imp 10739 89
all 10740
imp 10741 89
imp 97 10742
ind 10724
* 6 112
s 10745
* 10746 1
* 264 0
s 10748
= 10747 10749
imp 10750 89
all 10751
imp 10752 89
imp 1449 10753
all 10754
spec 10740 0 1721
spec 181 1 1721
imp 97 186
imp 262 10758
imp 108 4987
imp 1267 10760
all 10761
spec 125 193 1721
spec 10762 0 10763
spec 10759 1 10764
mp 1449 10765 1721
spec 97 1 1721
mp 97 10766 10767
mp 180 10757 10768
intro 10769
dne 10770
intro 10771
gen 10772
mp 10755 10756 10773
intro 10774
intro 10775
mp 10743 10744 10776
spec 7727 5 7728
mp 102 10778 7730
mp 234 10779 1721
mp 204 1721 10780
= 7 636
imp 10782 89
all 10783
imp 10784 89
* 7211 17
s 10786
= 8510 10787
imp 10788 89
all 10789
imp 10790 89
imp 10785 10791
all 10792
imp 10793 89
all 10794
imp 10795 89
* 462 5
= 10797 8713
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
= 113 112
imp 10804 89
all 10805
imp 10806 89
* 592 5
= 10808 8724
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 8491 10815
imp 8661 10816
imp 7209 10817
imp 7202 10818
imp 6762 7259
imp 326 10820
all 10821
* 760 5
s 8749
= 10823 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 234 10831
imp 7340 10832
imp 10822 10833
imp 7255 10834
all 10835
= 313 597
imp 10837 89
all 10838
imp 10839 89
= 59 765
imp 10841 89
all 10842
imp 10843 89
imp 445 10844
imp 326 10845
all 10846
* 793 5
* 6476 1
s 10849
= 10848 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 234 10857
imp 457 10858
imp 10847 10859
imp 10840 10860
all 10861
all 10862
spec 478 112 1721
spec 10863 17 10864
spec 10836 17 10865
spec 10819 5 10866
mp 441 10867 1721
mp 453 10868 1721
spec 92 17 1721
mp 10807 10869 10870
mp 815 10871 1721
= 7 638
imp 10873 89
all 10874
imp 10875 89
* 8854 17
s 10877
= 8886 10878
imp 10879 89
all 10880
imp 10881 89
imp 10876 10882
all 10883
imp 10884 89
all 10885
imp 10886 89
= 7 848
imp 10888 89
all 10889
imp 10890 89
* 7480 1
* 7511 17
s 10893
= 10892 10894
imp 10895 89
all 10896
imp 10897 89
imp 10891 10898
all 10899
imp 10900 89
all 10901
imp 10902 89
* 127 10878
+ 10904 17
* 8854 10905
s 10906
= 8886 10907
imp 10908 89
all 10909
imp 10910 89
imp 10876 10911
all 10912
* 17 8713
+ 10914 1
spec 10901 10915 1721
* 793 1
= 10917 5
imp 10918 89
all 10919
imp 10920 89
s 8959
* 8559 10922
* 112 10922
+ 10924 5
* 7211 10925
s 10926
= 1 10907
* 8854 1
s 10929
* 127 10930
+ 10931 1
* 8854 10932
s 10933
* 8856 10930
= 10934 10935
* 7511 1
s 10937
* 5 10938
+ 10939 1
* 7511 10940
s 10941
* 7511 5
s 10943
* 10944 10938
= 10942 10945
all 10946
spec 489 7211 1721
spec 10947 112 10948
spec 10936 5 10949
refl 10927
law 10951
subst 10928 10927 10923 10950 10952
= 1 127
imp 10954 89
* 8856 10878
= 8886 10956
imp 10957 89
all 10958
imp 10959 89
* 7511 446
s 10961
= 10917 10962
imp 10963 89
all 10964
imp 10965 89
* 10962 5
= 10917 10967
imp 10968 89
all 10969
imp 10970 89
imp 10966 10971
= 8806 17
imp 10973 89
all 10974
imp 10975 89
= 8806 69
imp 10977 89
all 10978
imp 10979 89
imp 10976 10980
all 10981
* 193 590
s 10983
spec 346 10984 1721
spec 10982 8559 10985
spec 10972 10922 10986
= 7 446
imp 10988 89
all 10989
imp 10990 89
= 10892 10962
imp 10992 89
all 10993
imp 10994 89
imp 8883 10995
spec 10996 1 1721
spec 210 1 1721
spec 209 127 10998
spec 349 1 1721
spec 348 127 11000
mp 10876 11001 1721
mp 2510 10999 11002
mp 10955 11003 1721
mp 10991 10997 11004
mp 8890 10987 11005
mp 10960 1721 11006
intro 11007
* 7511 112
s 11009
* 10962 11010
= 10892 11011
imp 11012 89
all 11013
imp 11014 89
subst 3842 1 127 1721 3920
* 848 765
s 11017
* 11018 1
= 11019 5
imp 11020 89
all 11021
imp 11022 89
* 10922 8559
= 1 10956
* 8856 1
* 1 8856
= 11026 11027
spec 66 8559 1721
spec 11028 10922 11029
refl 10923
law 11031
subst 11025 10923 11024 11030 11032
* 6446 1
= 11034 10878
imp 11035 89
all 11036
imp 11037 89
= 11019 11010
imp 11039 89
all 11040
imp 11041 89
* 11010 5
= 11019 11043
imp 11044 89
all 11045
imp 11046 89
imp 11042 11047
* 1022 798
s 11049
* 11050 1
= 11051 17
imp 11052 89
all 11053
imp 11054 89
= 11051 69
imp 11056 89
all 11057
imp 11058 89
imp 11055 11059
all 11060
spec 346 6417 1721
spec 11061 10922 11062
spec 11048 8559 11063
* 6417 17
= 11065 10922
spec 11036 17 1721
mp 11066 11067 1721
intro 11068
mp 11038 11064 11069
subst 11023 11024 10923 11033 11070
subst 11015 127 1 11016 11071
mp 10960 1721 11072
intro 11073
mp 10955 11008 11074
intro 11075
dne 11076
subst 10921 10923 10927 10953 11077
intro 11078
gen 11079
mp 10913 10916 11080
intro 11081
mp 10903 1721 11082
intro 11083
gen 11084
mp 10800 1721 11085
intro 11086
dne 11087
mp 10887 1721 11088
intro 11089
gen 11090
mp 10803 10872 11091
intro 11092
dne 11093
mp 10796 1721 11094
intro 11095
gen 11096
mp 10722 10781 11097
intro 11098
dne 11099
intro 11100
intro 11101
gen 11102
mp 10737 10777 11103
mp 10725 10729 11104
intro 11105
intro 11106
gen 11107
gen 11108
mp 521 10718 11109
intro 11110
s 148
* 17 11112
+ 11113 5
* 112 11114
s 11115
= 11116 1
* 17 17
* 5 11118
* 1 11119
* 1 17
+ 11121 2620
+ 11120 11122
+ 51 11123
s 430
* 11125 11112
= 1 11126
= 11126 1
+ 51 2620
+ 51 11121
* 11129 11130
+ 51 2622
+ 51 9767
* 11132 11133
= 11134 1
+ 11120 2620
+ 11130 11136
* 5 9771
+ 11138 2622
+ 11133 11139
= 11140 1
+ 11121 11136
+ 51 11142
+ 9767 11139
+ 51 11144
= 11145 313
+ 11138 1
+ 9767 11147
+ 9767 1
+ 11138 11149
= 11148 11150
+ 9790 8
+ 9790 1
+ 5 11153
= 11152 11154
all 11155
spec 34 11121 1721
spec 11156 11120 11157
spec 11151 2620 11158
refl 11143
law 11160
subst 11146 11142 11123 11159 11161
+ 11133 1
+ 51 11149
= 11163 11164
+ 9301 1
= 11166 10623
all 11167
spec 23 51 1721
spec 11168 11121 11169
spec 11165 11136 11170
subst 11141 11143 11124 11162 11171
* 51 11130
* 2620 11130
+ 11173 11174
* 51 11133
* 2622 11133
+ 11176 11177
= 11178 1
+ 11130 11174
+ 11133 11177
= 11181 11163
= 11177 1
+ 2620 11120
+ 2622 1
+ 1 2622
= 11185 11186
spec 15 2620 1721
spec 11187 11120 11188
* 2620 11121
+ 10087 11190
* 2622 51
* 2622 9767
+ 11192 11193
= 11194 1
+ 2620 11190
+ 2622 11193
= 11197 11185
= 11193 1
* 1 11118
* 5 11200
* 5 9770
* 17 11202
= 11203 1
* 64 11118
spec 10096 11118 10097
* 59 11118
* 69 9770
* 1 9770
= 11208 11209
= 70 11121
spec 66 5 1721
spec 11211 1 11212
refl 11207
law 11214
subst 11210 59 64 11213 11215
= 1 11208
spec 2646 1 2647
spec 84 11118 11218
subst 11217 11207 11201 11219 11215
subst 11204 11207 11205 11216 11220
subst 11204 11205 11120 11206 11221
* 17 11121
* 5 11223
* 112 9767
* 17 11225
= 11226 70
= 11225 1
* 11121 17
* 9767 1
* 5 335
= 11230 11231
spec 85 17 9638
spec 11232 17 11233
* 70 17
* 148 112
= 11236 2654
spec 2677 1 2678
refl 11235
law 11239
subst 11237 70 11121 11238 11240
= 1 11236
spec 10026 1 10027
spec 2645 17 11243
subst 11242 11235 11223 11244 11240
subst 11228 11235 11229 11241 11245
subst 11228 11229 11200 11234 11246
refl 11224
law 11248
subst 11227 11223 11200 11247 11249
spec 2688 11121 2689
subst 11199 11224 11201 11250 11251
subst 11199 11201 11120 11222 11252
refl 11196
law 11254
subst 11198 11190 11120 11253 11255
+ 1 11193
= 11194 11257
spec 53 2620 1721
refl 11191
law 11260
subst 11258 10087 2620 11259 11261
subst 11195 11196 11184 11256 11262
* 2622 313
+ 11192 2686
= 11264 11265
* 9792 8
* 9792 5
+ 11268 10020
= 11267 11269
all 11270
spec 74 2620 1721
spec 11271 51 11272
spec 11266 11121 11273
subst 11183 11191 11184 11263 11274
subst 11183 11184 11136 11189 11275
refl 11180
law 11277
subst 11182 11174 11136 11276 11278
+ 1 11177
= 11178 11280
= 11176 1
* 51 51
* 51 11121
+ 11283 11284
* 51 9767
+ 11283 11286
= 11287 1
+ 51 11284
+ 51 11286
= 11290 313
spec 56 11121 1721
refl 11289
law 11293
subst 11291 11284 11121 11292 11294
+ 1 11286
= 11287 11296
spec 56 51 1721
refl 11285
law 11299
subst 11297 11283 51 11298 11300
subst 11288 11289 11130 11295 11301
* 51 313
+ 11283 55
= 11303 11304
spec 10592 51 10593
spec 11305 11121 11306
subst 11282 11285 11130 11302 11307
refl 11175
law 11309
subst 11281 11173 11130 11308 11310
subst 11179 11180 11137 11279 11311
* 11132 1
+ 55 2686
= 11313 11314
spec 9305 2620 9306
spec 11315 11130 11316
subst 11135 11175 11137 11312 11317
subst 11135 11137 11124 11172 11318
* 11129 480
* 11132 11112
= 11321 11313
= 11112 1
+ 11121 51
+ 1 9767
= 11149 11325
spec 15 11121 1721
spec 11326 51 11327
s 11121
+ 9767 51
= 1 11330
= 11330 1
+ 11121 0
s 11333
+ 9767 0
s 11335
= 11336 193
add0 11121
law 11338
refl 11334
law 11340
subst 11337 11333 11121 11339 11341
addS 11121 0
law 11343
subst 11332 11334 11329 11342 11344
refl 11324
law 11346
subst 11331 11324 11329 11345 11347
= 11112 193
refl 480
law 11350
subst 11349 70 11121 11238 11351
subst 11323 11329 11324 11348 11352
subst 11323 11324 11130 11328 11353
refl 11320
law 11355
subst 11322 480 11130 11354 11356
* 1 11112
= 11126 11358
= 11125 1
+ 2620 51
spec 11187 51 11188
s 2620
+ 2622 51
= 1 11364
= 11364 1
+ 2620 0
s 11367
+ 2622 0
s 11369
= 11370 193
add0 2620
law 11372
refl 11368
law 11374
subst 11371 11367 2620 11373 11375
addS 2620 0
law 11377
subst 11366 11368 11363 11376 11378
refl 11361
law 11380
subst 11365 11361 11363 11379 11381
= 11125 193
refl 485
law 11384
subst 11383 69 2620 2679 11385
subst 11360 11363 11361 11382 11386
subst 11360 11361 11129 11362 11387
refl 486
law 11389
subst 11359 485 11129 11388 11390
subst 11128 11320 11131 11357 11391
subst 11128 11131 11124 11319 11392
subst 11127 486 11124 11393 11390
+ 11123 51
+ 9767 2622
+ 11138 11396
+ 11397 51
= 11398 1
+ 51 11122
+ 11120 11400
+ 11138 313
+ 51 11147
= 11402 11403
* 17 9795
+ 11405 8
+ 11405 1
+ 5 11407
= 11406 11408
all 11409
spec 34 11120 1721
spec 11410 51 11411
spec 11404 11122 11412
+ 11122 51
+ 11120 11414
+ 11396 51
+ 11138 11416
= 11417 11147
= 11416 1
+ 11121 11129
+ 9767 313
= 11421 11164
spec 11156 51 11157
spec 11422 2620 11423
+ 11121 11361
+ 9767 11364
= 11426 11149
refl 11425
law 11428
subst 11427 11361 11129 11362 11429
+ 11396 1
+ 9767 11185
= 11431 11432
+ 9790 5
+ 11434 1
= 11435 11152
all 11436
spec 23 11121 1721
spec 11437 2620 11438
spec 11433 51 11439
subst 11419 11425 11420 11430 11440
subst 11419 11420 11400 11424 11441
refl 11415
law 11443
subst 11418 11414 11400 11442 11444
+ 11397 1
+ 11138 11431
= 11446 11447
+ 11405 5
+ 11449 1
= 11450 11406
all 11451
spec 23 11120 1721
spec 11452 11122 11453
spec 11448 51 11454
subst 11399 11415 11401 11445 11455
subst 11399 11401 11124 11413 11456
s 11123
= 1 11398
+ 11123 0
s 11460
+ 11397 0
s 11462
= 11463 193
add0 11123
law 11465
refl 11461
law 11467
subst 11464 11460 11123 11466 11468
addS 11123 0
law 11470
subst 11399 11461 11458 11469 11471
refl 11395
law 11473
subst 11459 11395 11458 11472 11474
= 11116 193
= 11115 1
* 1 2620
+ 11478 5
+ 1 11479
* 17 11480
* 5 2622
+ 11482 17
+ 5 11483
* 112 11484
= 11485 1
* 17 11479
+ 70 11487
* 112 11483
+ 148 11489
= 11490 1
+ 11121 11487
+ 9767 11489
= 11493 11149
= 11489 1
* 17 11478
+ 11496 69
* 112 11482
+ 11498 430
= 11499 1
+ 11120 69
+ 11138 430
= 11502 11147
refl 11501
law 11504
subst 11503 69 2620 2679 11505
+ 1 430
= 11499 11507
= 11498 1
* 17 2620
* 1 11510
* 5 10481
= 11512 59
= 10481 1
* 2620 17
spec 2688 17 2689
* 69 17
= 10487 2654
refl 11517
law 11519
subst 11518 69 2620 2679 11520
= 1 10487
* 430 1
* 112 70
= 11523 11524
spec 10026 5 10027
spec 11525 17 11526
subst 11522 11517 11510 11527 11520
subst 11514 11517 11515 11521 11528
subst 11514 11515 11119 11516 11529
refl 11511
law 11531
subst 11513 11510 11119 11530 11532
* 11121 2620
spec 11232 2620 11233
* 70 2620
* 148 2622
= 11537 9769
refl 11536
law 11539
subst 11538 70 11121 11238 11540
= 1 11537
spec 2645 2620 11243
subst 11542 11536 11496 11543 11540
subst 11509 11536 11534 11541 11544
subst 11509 11534 11511 11535 11545
subst 11509 11511 11120 11533 11546
refl 11497
law 11548
subst 11508 11496 11120 11547 11549
subst 11500 11501 11136 11506 11550
+ 11482 1
* 112 11552
+ 11498 335
= 11553 11554
spec 9993 11478 9994
spec 11555 5 11556
subst 11495 11497 11136 11551 11557
refl 11492
law 11559
subst 11494 11487 11136 11558 11560
+ 1 11489
= 11490 11562
refl 11488
law 11564
subst 11563 70 11121 11238 11565
subst 11491 11492 11142 11561 11566
spec 9993 1 9994
spec 9150 11479 11568
subst 11486 11488 11142 11567 11569
subst 11486 11142 11123 11159 11570
= 11115 335
= 11114 1
+ 11479 1
+ 11483 5
= 11575 1
+ 11478 13
+ 11482 8
+ 5 11552
= 11578 11579
* 17 9792
+ 11581 8
+ 11581 1
+ 5 11583
= 11582 11584
all 11585
spec 34 11478 1721
spec 11586 1 11587
spec 11580 5 11588
+ 11478 8
+ 11482 18
= 11591 11552
refl 11590
law 11593
subst 11592 8 13 9349 11594
+ 11483 1
+ 11482 25
= 11596 11597
+ 11581 5
+ 11599 1
= 11600 11582
all 11601
spec 23 11478 1721
spec 11602 5 11603
spec 11598 1 11604
subst 11576 11590 11577 11595 11605
subst 11576 11577 11480 11589 11606
= 11114 13
= 11113 1
* 5 11130
* 17 11133
= 11611 1
+ 5 11478
spec 8469 11478 8470
* 5 11121
+ 9134 11615
* 17 9767
+ 9137 11617
= 11618 1
+ 5 11615
+ 17 11617
= 11621 25
= 11617 1
* 64 17
spec 10096 17 10097
* 59 17
* 69 112
= 11627 2654
refl 11626
law 11629
subst 11628 59 64 11213 11630
= 1 11627
spec 84 17 11218
subst 11632 11626 11615 11633 11630
subst 11623 11626 11624 11631 11634
subst 11623 11624 11478 11625 11635
refl 11620
law 11637
subst 11622 11615 11478 11636 11638
+ 1 11617
= 11618 11640
refl 11616
law 11642
subst 11641 9134 5 9160 11643
subst 11619 11620 11613 11639 11644
spec 9167 11121 9168
subst 11612 11616 11613 11645 11646
subst 11612 11613 11479 11614 11647
= 11113 70
refl 481
law 11650
subst 11649 480 11130 11354 11651
subst 11609 11610 11479 11648 11652
refl 482
law 11654
subst 11608 481 11479 11653 11655
subst 11573 11574 11480 11607 11656
refl 483
law 11658
subst 11572 482 11480 11657 11659
subst 11477 11481 11123 11571 11660
refl 484
law 11662
subst 11476 483 11123 11661 11663
subst 11117 11458 11395 11475 11664
subst 11117 11395 11124 11457 11665
subst 11117 11124 486 11394 11666
gen 11667
gen 11668
gen 11669
mp 490 11111 11670
intro 11671
* 5792 5
* 6417 1
s 11674
= 11673 11675
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
= 58 446
imp 11683 89
all 11684
spec 7208 193 1721
spec 317 1 1721
mp 317 11686 11687
imp 710 186
imp 7063 11689
spec 10762 17 10763
spec 11690 112 11691
+ 193 5
= 11693 17
spec 499 5 1721
+ 6 17
= 11696 1
+ 51 13
+ 168 5
= 1 11699
= 11699 1
+ 51 17
+ 11702 5
= 11703 1
+ 51 18
= 11705 313
refl 10623
law 11707
subst 11706 8 13 9349 11708
+ 11702 1
+ 51 25
= 11710 11711
spec 11168 5 11169
spec 11712 1 11713
subst 11704 10623 11698 11709 11714
= 11699 13
= 168 1
+ 5 51
spec 8469 51 8470
+ 17 51
= 1 11720
= 11720 1
+ 5 0
s 11723
+ 17 0
s 11725
= 11726 193
add0 5
law 11728
refl 11724
law 11730
subst 11727 11723 5 11729 11731
addS 5 0
law 11733
subst 11722 11724 6 11732 11734
refl 11718
law 11736
subst 11721 11718 6 11735 11737
subst 11717 11718 9301 11719 11738
refl 7
law 11740
subst 11716 6 9301 11739 11741
subst 11701 11166 11698 11715 11742
subst 11700 7 11698 11743 11741
+ 313 5
spec 11168 1 11169
spec 11167 5 11746
= 11696 42
= 6 1
+ 1 51
spec 15 1 1721
spec 14 51 11751
= 1 11718
= 11718 1
+ 1 0
s 11755
= 11724 193
add0 1
law 11758
refl 11756
law 11760
subst 11757 11755 1 11759 11761
addS 1 0
law 11763
subst 11754 11756 193 11762 11764
refl 11750
law 11766
subst 11753 11750 193 11765 11767
subst 11749 11750 313 11752 11768
refl 11693
law 11770
subst 11748 193 313 11769 11771
subst 11697 11745 11698 11747 11772
subst 11697 11698 7 11744 11773
subst 11697 7 17 1721 11774
mp 11694 11695 11775
intro 11776
mp 501 11692 11777
mp 1311 11778 1721
mp 8491 11688 11779
* 7362 5
s 11034
= 11781 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
* 5792 1
* 5791 5791
* 5791 11791
s 11792
= 11790 11793
imp 11794 89
all 11795
= 313 5791
imp 11797 89
all 11798
imp 11799 89
spec 428 458 1721
spec 4741 446 4742
mp 4731 11802 4744
mp 7255 11803 1721
mp 11800 11801 11804
* 638 765
s 11806
* 11807 5
s 11019
= 11808 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
* 636 17
* 636 7361
* 11817 11818
+ 11819 5
* 7362 11820
= 11821 11782
imp 11822 89
all 11823
imp 11824 89
* 380 5791
* 4260 11826
+ 11827 1
spec 11814 11828 1721
* 5792 11828
* 6417 11827
s 11831
= 11830 11832
spec 11823 11827 1721
= 11821 1
* 5792 11827
+ 11836 11790
* 7362 11819
+ 11838 11781
= 11839 1
+ 11836 11793
* 7361 7361
* 7361 11842
s 11843
+ 11838 11844
= 11845 1
* 591 11827
s 11847
+ 11836 11848
* 6355 11819
s 11850
+ 11838 11851
= 11852 1
+ 5792 591
* 11854 11827
s 11855
+ 7362 6355
* 11857 11819
s 11858
* 1 11819
s 11860
= 11859 11861
= 1 6446
= 6446 1
+ 380 168
* 11865 590
s 11866
+ 636 380
* 11868 597
s 11869
= 11870 1
+ 5791 591
s 11872
= 1 11857
+ 7362 1
+ 7361 1
s 11876
= 11875 11877
spec 11 5791 1721
spec 11878 591 11879
refl 11854
law 11881
subst 11874 11854 11873 11880 11882
= 11870 193
* 11868 1
+ 646 385
= 11885 11886
+ 638 5
* 11888 1
+ 4620 59
= 11889 11890
all 11891
spec 80 380 1721
spec 11892 168 11893
spec 11887 590 11894
refl 11867
law 11896
subst 11884 11866 11872 11895 11897
subst 11871 11873 11854 11883 11898
s 3746
= 6446 11900
+ 380 17
s 11902
= 1 11868
addS 380 17
law 11905
refl 11865
law 11907
subst 11904 11865 11903 11906 11908
= 638 193
+ 636 112
= 1 11911
refl 11902
law 11913
subst 11912 11902 127 1721 11914
refl 636
law 11916
subst 11910 127 11902 11915 11917
subst 9312 11903 11865 11909 11918
refl 6417
law 11920
subst 11901 636 11865 11919 11921
subst 11864 11867 11854 11899 11922
subst 11863 6417 11854 11923 11921
refl 11856
law 11925
subst 11862 11854 6417 11924 11926
+ 11836 11847
s 11928
+ 11838 11850
s 11930
= 11931 193
= 1 11858
* 11857 1
* 7362 1
* 6355 1
+ 11935 11936
= 11934 11937
+ 11807 5
* 11939 1
* 11807 1
+ 11941 59
= 11940 11942
all 11943
spec 80 5792 1721
spec 11944 591 11945
spec 11938 11827 11946
refl 11855
law 11948
subst 11933 11855 11928 11947 11949
refl 11929
law 11951
subst 11932 11928 11855 11950 11952
addS 11836 11847
law 11954
subst 11853 11929 11856 11953 11955
subst 11853 11856 11832 11927 11956
+ 11838 193
= 11845 11958
= 1 11850
= 11850 1
* 168 4260
* 590 11826
* 11962 11963
* 597 11818
* 1 11965
= 11966 11843
* 380 11817
= 1 11968
= 11968 1
* 380 278
* 636 5543
= 11972 646
refl 11971
law 11974
subst 11973 278 590 1721 11975
+ 11482 9767
+ 2620 11977
+ 5 11978
= 1 11972
= 11972 1
+ 5 2620
* 9934 11982
* 9282 9773
= 11984 1
+ 11982 11977
+ 9773 1
+ 17 11185
= 11987 11988
spec 9041 2620 9042
spec 11989 11977 11990
* 51 11982
* 112 11982
+ 11992 11993
* 51 9773
* 127 9773
+ 11995 11996
= 11997 1
+ 11982 11993
+ 9773 11996
= 12000 11987
= 11996 1
+ 9767 11482
+ 1 9790
= 11153 12004
spec 15 9767 1721
spec 12005 11482 12006
* 112 2620
+ 148 12008
* 127 2622
+ 146 12010
= 12011 1
+ 9767 12008
+ 9790 12010
= 12014 11153
= 12010 1
* 5 430
* 17 3962
= 12018 70
refl 12017
law 12020
subst 12019 430 2622 10187 12021
* 9767 17
* 9790 1
* 17 9641
= 12024 12025
spec 2646 112 2647
spec 12026 17 12027
* 148 17
* 146 112
= 12030 2654
refl 12029
law 12032
subst 12031 148 9767 10522 12033
= 1 12030
* 146 1
* 127 70
= 12036 12037
spec 10497 5 10498
spec 12038 17 12039
subst 12035 12029 12008 12040 12033
subst 12016 12029 12023 12034 12041
subst 12016 12023 12017 12028 12042
subst 12016 12017 11482 12022 12043
refl 12013
law 12045
subst 12015 12008 11482 12044 12046
+ 1 12010
= 12011 12048
refl 12009
law 12050
subst 12049 148 9767 10522 12051
subst 12012 12013 12003 12047 12052
* 127 25
+ 146 9641
= 12054 12055
* 446 8
+ 2650 9298
= 12057 12058
all 12059
spec 74 112 1721
spec 12060 5 12061
spec 12056 2620 12062
subst 12002 12009 12003 12053 12063
subst 12002 12003 11977 12007 12064
refl 11999
law 12066
subst 12001 11993 11977 12065 12067
+ 1 11996
= 11997 12069
= 11995 1
* 51 2620
+ 244 12072
+ 4875 10567
= 12074 1
+ 5 12072
+ 17 10567
= 12077 25
spec 56 2620 1721
refl 12076
law 12080
subst 12078 12072 2620 12079 12081
+ 1 10567
= 12074 12083
refl 12073
law 12085
subst 12084 244 5 10581 12086
subst 12075 12076 11982 12082 12087
spec 10588 2620 10594
subst 12071 12073 11982 12088 12089
refl 11994
law 12091
subst 12070 11992 11982 12090 12092
subst 11998 11999 11986 12068 12093
spec 10689 11982 10690
subst 11985 11994 11986 12094 12095
subst 11985 11986 11979 11991 12096
* 9934 278
* 9282 5543
= 12099 10687
= 5543 1
* 11702 5
* 9934 17
= 12103 1
+ 244 69
+ 4875 430
= 12106 1
+ 5 69
+ 17 430
= 12109 25
refl 12108
law 12111
subst 12110 69 2620 2679 12112
= 12106 11507
refl 12105
law 12115
subst 12114 244 5 10581 12116
subst 12107 12108 11982 12113 12117
= 10668 10671
spec 9305 17 9306
spec 12119 5 12120
subst 12104 12105 11982 12118 12121
= 5543 11121
= 380 1
spec 6878 51 6879
= 1 10141
= 10141 1
= 10146 193
add0 17
law 12129
refl 11726
law 12131
subst 12128 11725 17 12130 12132
addS 17 0
law 12134
subst 12127 11726 168 12133 12135
refl 11720
law 12137
subst 12126 11720 168 12136 12138
subst 12124 11720 11702 12125 12139
refl 278
law 12141
subst 12123 168 11702 12140 12142
subst 12101 12102 11982 12122 12143
refl 12098
law 12145
subst 12100 278 11982 12144 12146
* 1 5543
= 11972 12148
subst 12149 380 9934 10159 11975
subst 11981 12098 11983 12147 12150
subst 11981 11983 11979 12097 12151
subst 11980 11971 11979 12152 11975
+ 5 9767
* 11702 12154
+ 17 9790
* 9934 12156
= 12157 1
+ 2620 11482
+ 12154 12159
+ 2622 11581
+ 12156 12161
= 12162 1
+ 9767 12159
+ 5 12164
+ 9790 12161
+ 17 12166
= 12167 25
= 12166 1
+ 2620 12003
+ 9790 11581
+ 2622 12171
= 12172 11185
refl 12170
law 12174
subst 12173 12003 11977 12007 12175
+ 9790 11185
+ 2622 11153
= 12177 12178
+ 9905 8
+ 9905 1
+ 5 12181
= 12180 12182
all 12183
spec 34 9767 1721
spec 12184 2620 12185
spec 12179 11482 12186
subst 12169 12170 11978 12176 12187
refl 12165
law 12189
subst 12168 12164 11978 12188 12190
+ 12156 1
+ 17 11153
= 12192 12193
spec 9041 9767 9042
spec 12194 12159 12195
subst 12163 12165 11979 12191 12196
* 51 12154
* 17 12154
+ 12198 12199
* 51 12156
* 112 12156
+ 12201 12202
= 12203 1
+ 12154 12199
+ 12156 12202
= 12206 12192
= 12202 1
+ 69 11617
* 112 9790
+ 430 12210
= 12211 1
+ 2620 11617
+ 2622 12210
= 12214 11185
= 12210 1
* 2620 112
spec 2688 112 2689
* 430 127
= 12219 9633
refl 11627
law 12221
subst 12220 69 2620 2679 12222
= 1 12219
spec 11525 112 11526
subst 12224 11627 11617 12225 12222
subst 12216 11627 12217 12223 12226
subst 12216 12217 11482 12218 12227
refl 12213
law 12229
subst 12215 11617 11482 12228 12230
+ 1 12210
= 12211 12232
refl 12209
law 12234
subst 12233 69 2620 2679 12235
subst 12212 12213 12159 12231 12236
* 112 25
+ 430 335
= 12238 12239
spec 9993 5 9994
spec 12240 9767 12241
subst 12208 12209 12159 12237 12242
refl 12205
law 12244
subst 12207 12199 12159 12243 12245
+ 1 12202
= 12203 12247
= 12201 1
+ 244 11286
* 51 9790
+ 4875 12251
= 12252 1
+ 5 11286
+ 17 12251
= 12255 25
spec 56 9767 1721
refl 12254
law 12258
subst 12256 11286 9767 12257 12259
+ 1 12251
= 12252 12261
refl 12250
law 12263
subst 12262 244 5 10581 12264
subst 12253 12254 12154 12260 12265
spec 10588 9767 10594
subst 12249 12250 12154 12266 12267
refl 12200
law 12269
subst 12248 12198 12154 12268 12270
subst 12204 12205 12160 12246 12271
spec 12119 12154 12120
subst 12158 12200 12160 12272 12273
subst 12158 12160 11979 12197 12274
* 11702 4260
* 9934 11817
= 12277 10668
= 11817 1
* 9934 5
* 9282 17
= 12281 1
+ 244 148
+ 4875 146
= 12284 1
+ 5 148
+ 17 146
= 12287 25
refl 12286
law 12289
subst 12288 148 9767 10522 12290
+ 1 146
= 12284 12292
refl 12283
law 12294
subst 12293 244 5 10581 12295
subst 12285 12286 12154 12291 12296
spec 10689 5 10690
subst 12282 12283 12154 12297 12298
= 11817 11121
refl 4260
law 12301
subst 12300 380 9934 10159 12302
subst 12279 12280 12154 12299 12303
refl 12276
law 12305
subst 12278 4260 12154 12304 12306
* 1 11817
= 11968 12308
refl 11962
law 12310
subst 12309 168 11702 12140 12311
subst 11970 12276 12155 12307 12312
subst 11970 12155 11979 12275 12313
subst 11970 11979 11971 12153 12314
subst 11970 11971 5791 11976 12315
subst 11969 11962 5791 12316 12311
* 7361 1
= 12318 11843
= 1 11965
= 11965 1
* 590 380
* 12322 5791
* 597 636
* 12324 7361
* 1 7361
= 12325 12326
spec 3760 380 3761
refl 12323
law 12329
subst 12327 12322 5791 12328 12330
= 1 12325
* 12324 1
* 597 646
= 12333 12334
spec 3791 380 3792
spec 12335 5791 12336
subst 12332 12323 11963 12337 12330
subst 12321 12323 11791 12331 12338
refl 11963
law 12340
subst 12320 11963 11791 12339 12341
refl 11792
law 12343
subst 12319 11791 11963 12342 12344
subst 11967 5791 11962 12317 12345
* 11817 1
* 6355 12347
* 11968 2602
= 12348 12349
* 6401 59
* 765 1
* 643 12352
= 12351 12353
all 12354
* 4632 59
* 952 70
= 12356 12357
all 12358
all 12359
spec 436 168 1721
spec 12360 590 12361
spec 12355 4260 12362
spec 12350 11826 12363
subst 11961 11964 11792 12346 12364
refl 11847
law 12366
subst 11960 11847 11792 12365 12367
refl 11841
law 12369
subst 11959 11792 11847 12368 12370
subst 11846 11849 11832 11957 12371
+ 11838 1
= 11839 12373
refl 11837
law 12375
subst 12374 11790 11793 1721 12376
subst 11840 11841 11832 12372 12377
+ 11819 1
* 7362 12379
+ 11838 11935
= 12380 12381
* 11807 8
+ 11808 11941
= 12383 12384
all 12385
spec 74 5792 1721
spec 12386 11827 12387
spec 12382 1 12388
subst 11835 11837 11832 12378 12389
mp 11833 11834 12390
intro 12391
mp 11825 11829 12392
intro 12393
mp 11816 1721 12394
intro 12395
gen 12396
mp 11796 11805 12397
intro 12398
dne 12399
mp 11789 1721 12400
intro 12401
gen 12402
mp 11685 11780 12403
intro 12404
dne 12405
mp 11682 1721 12406
intro 12407
gen 12408
mp 233 1721 12409
intro 12410
dne 12411
intro 12412
intro 12413
intro 12414
intro 12415
gen 12416
gen 12417
gen 12418
gen 12419
mp 479 11672 12420
intro 12421
* 3962 69
= 12423 1
* 112 83
* 112 69
* 127 12426
= 12427 1
* 112 10095
* 146 148
= 1 12430
spec 12038 70 12039
refl 432
law 12433
subst 12431 432 12429 12432 12434
= 12427 9641
= 12426 1
* 17 148
= 1 12438
= 12438 1
= 12438 70
refl 10095
law 12442
subst 12441 70 11121 11238 12443
subst 12440 11615 11478 11636 12444
subst 12439 10095 11478 12445 12443
* 17 64
= 12008 1
* 1 69
= 12017 59
refl 12449
law 12451
subst 12450 69 2620 2679 12452
* 11121 5
spec 11232 5 11233
* 70 5
= 12029 11121
refl 12456
law 12458
subst 12457 70 11121 11238 12459
= 1 12029
spec 2645 5 11243
subst 12461 12456 12447 12462 12459
subst 12448 12456 12454 12460 12463
subst 12448 12454 12449 12455 12464
subst 12448 12449 11478 12453 12465
= 12426 335
refl 83
law 12468
subst 12467 59 64 11213 12469
subst 12437 12447 11478 12466 12470
subst 12437 11478 10095 12446 12471
refl 12425
law 12473
subst 12436 83 10095 12472 12474
subst 12428 12429 432 12435 12475
spec 10496 59 10499
subst 12424 12425 432 12476 12477
gen 12478
gen 12479
gen 12480
gen 12481
mp 437 12422 12482
intro 12483
spec 419 1 1721
mp 326 12485 1721
* 17 11118
s 12487
= 979 12488
imp 12489 89
all 12490
imp 12491 89
s 59
* 6 12493
= 12494 423
spec 12490 12493 1721
s 64
* 193 12497
* 1 1
* 1 12499
s 12500
= 12498 12501
subst 4724 5 193 1721 4726
* 6 5
s 12504
* 6036 12505
= 12506 1
+ 12499 12500
+ 12499 12508
+ 12499 12509
+ 1 12510
+ 1 12511
+ 1 12512
+ 51 12513
+ 51 12514
* 193 193
* 193 12516
s 12517
* 6 6
* 6 12519
s 12520
= 1 12521
= 12521 1
+ 12514 51
+ 421 422
+ 421 12525
+ 421 12526
+ 5 12527
+ 5 12528
+ 5 12529
+ 51 12530
+ 12531 51
= 12532 1
+ 12513 51
+ 51 12534
+ 12530 51
+ 51 12536
= 12537 313
= 12536 1
+ 51 12512
+ 1 12540
spec 10624 12512 10626
+ 12512 51
+ 1 12543
+ 12529 51
+ 5 12545
= 12546 8
= 12545 1
+ 51 12511
+ 1 12549
spec 10624 12511 10626
+ 12511 51
+ 1 12552
+ 12528 51
+ 5 12554
= 12555 8
= 12554 1
+ 51 12510
+ 1 12558
spec 10624 12510 10626
+ 12510 51
+ 1 12561
+ 12527 51
+ 5 12563
= 12564 8
= 12563 1
+ 51 12509
+ 12499 12567
+ 421 313
+ 421 1
+ 51 12570
= 12569 12571
+ 11118 8
+ 11118 1
+ 5 12574
= 12573 12575
all 12576
spec 34 12499 1721
spec 12577 51 12578
spec 12572 12509 12579
+ 12509 51
+ 12499 12581
+ 12526 51
+ 421 12583
= 12584 12570
= 12583 1
+ 51 12508
+ 12499 12587
spec 12572 12508 12579
+ 12508 51
+ 12499 12590
+ 12525 51
+ 421 12592
= 12593 12570
= 12592 1
+ 51 12500
+ 12499 12596
spec 12572 12500 12579
+ 12500 51
+ 12499 12599
+ 422 51
+ 421 12601
= 12602 12570
+ 422 1
+ 1 422
= 12604 12605
spec 15 12500 1721
spec 12606 51 12607
refl 12600
law 12609
subst 12603 12599 12596 12608 12610
+ 12525 1
+ 421 12604
= 12612 12613
+ 11118 5
+ 12615 1
= 12616 12573
all 12617
spec 23 12499 1721
spec 12618 12500 12619
spec 12614 51 12620
subst 12595 12600 12597 12611 12621
subst 12595 12597 12587 12598 12622
refl 12591
law 12624
subst 12594 12590 12587 12623 12625
+ 12526 1
+ 421 12612
= 12627 12628
spec 12618 12508 12619
spec 12629 51 12630
subst 12586 12591 12588 12626 12631
subst 12586 12588 12567 12589 12632
refl 12582
law 12634
subst 12585 12581 12567 12633 12635
+ 12527 1
+ 421 12627
= 12637 12638
spec 12618 12509 12619
spec 12639 51 12640
subst 12566 12582 12568 12636 12641
subst 12566 12568 12558 12580 12642
refl 12562
law 12644
subst 12565 12561 12558 12643 12645
+ 12528 1
+ 5 12637
= 12647 12648
spec 22 12510 9083
spec 12649 51 12650
subst 12557 12562 12559 12646 12651
subst 12557 12559 12549 12560 12652
refl 12553
law 12654
subst 12556 12552 12549 12653 12655
+ 12529 1
+ 5 12647
= 12657 12658
spec 22 12511 9083
spec 12659 51 12660
subst 12548 12553 12550 12656 12661
subst 12548 12550 12540 12551 12662
refl 12544
law 12664
subst 12547 12543 12540 12663 12665
+ 12530 1
+ 5 12657
= 12667 12668
spec 22 12512 9083
spec 12669 51 12670
subst 12539 12544 12541 12666 12671
subst 12539 12541 12514 12542 12672
refl 12535
law 12674
subst 12538 12534 12514 12673 12675
+ 12531 1
+ 51 12667
= 12677 12678
spec 11168 12513 11169
spec 12679 51 12680
subst 12533 12535 12515 12676 12681
s 12514
= 1 12532
+ 12514 0
s 12685
+ 12531 0
s 12687
= 12688 193
add0 12514
law 12690
refl 12686
law 12692
subst 12689 12685 12514 12691 12693
addS 12514 0
law 12695
subst 12533 12686 12683 12694 12696
refl 12524
law 12698
subst 12684 12524 12683 12697 12699
= 12521 193
= 12520 1
+ 1 12499
+ 1 12703
+ 51 12704
* 313 12705
+ 5 421
+ 5 12707
+ 51 12708
* 9301 12709
= 12710 1
+ 1 12509
+ 12705 12712
+ 5 12526
+ 12709 12714
= 12715 1
+ 12704 12712
+ 51 12717
+ 12708 12714
+ 51 12719
= 12720 313
= 12719 1
+ 12703 12712
+ 1 12723
+ 12707 12714
+ 5 12725
= 12726 8
= 12725 1
+ 12499 12712
+ 1 12729
+ 421 12714
+ 5 12731
= 12732 8
+ 421 8
+ 5 12570
= 12734 12735
spec 12577 1 12578
spec 12736 12509 12737
refl 12730
law 12739
subst 12733 12729 12511 12738 12740
+ 12707 1
= 12742 12735
spec 22 12499 9083
spec 12743 12712 12744
subst 12728 12730 12512 12741 12745
refl 12724
law 12747
subst 12727 12723 12512 12746 12748
+ 12708 1
+ 5 12742
= 12750 12751
spec 22 12703 9083
spec 12752 12712 12753
subst 12722 12724 12513 12749 12754
refl 12718
law 12756
subst 12721 12717 12513 12755 12757
+ 12709 1
+ 51 12750
= 12759 12760
spec 11168 12704 11169
spec 12761 12712 12762
subst 12716 12718 12514 12758 12763
* 51 12705
* 1 12705
+ 12765 12766
* 51 12709
* 5 12709
+ 12768 12769
= 12770 1
+ 12705 12766
+ 12709 12769
= 12773 12759
= 12769 1
* 1 12704
+ 52 12776
* 5 12708
+ 9134 12778
= 12779 1
+ 1 12776
+ 5 12778
= 12782 8
= 12778 1
* 1 12703
+ 12499 12785
* 5 12707
+ 421 12787
= 12788 12570
* 5 8
+ 421 59
= 12790 12791
spec 73 1 9188
spec 12792 12499 12793
refl 12786
law 12795
subst 12789 12785 12508 12794 12796
spec 12792 12703 12793
subst 12784 12786 12509 12797 12798
refl 12781
law 12800
subst 12783 12776 12509 12799 12801
+ 1 12778
= 12779 12803
refl 12777
law 12805
subst 12804 52 1 2188 12806
subst 12780 12781 12712 12802 12807
spec 9202 12704 9203
subst 12775 12777 12712 12808 12809
refl 12772
law 12811
subst 12774 12766 12712 12810 12812
+ 1 12769
= 12770 12814
= 12768 1
* 51 12704
+ 11283 12817
* 51 12708
+ 11283 12819
= 12820 1
+ 51 12817
+ 51 12819
= 12823 313
= 12819 1
* 51 12703
+ 55 12826
* 51 12707
+ 244 12828
= 12829 1
+ 1 12826
+ 5 12828
= 12832 8
= 12828 1
* 51 12499
+ 55 12835
* 51 421
+ 244 12837
= 12838 1
+ 1 12835
+ 5 12837
= 12841 8
spec 56 12499 1721
refl 12840
law 12844
subst 12842 12835 12499 12843 12845
+ 1 12837
= 12838 12847
refl 12836
law 12849
subst 12848 55 1 2190 12850
subst 12839 12840 12703 12846 12851
spec 10592 1 10593
spec 10591 12499 12853
subst 12834 12836 12703 12852 12854
refl 12831
law 12856
subst 12833 12826 12703 12855 12857
+ 1 12828
= 12829 12859
refl 12827
law 12861
subst 12860 55 1 2190 12862
subst 12830 12831 12704 12858 12863
spec 10591 12703 12853
subst 12825 12827 12704 12864 12865
refl 12822
law 12867
subst 12824 12817 12704 12866 12868
+ 1 12819
= 12820 12870
refl 12818
law 12872
subst 12871 11283 51 11298 12873
subst 12821 12822 12705 12869 12874
spec 11305 12704 11306
subst 12816 12818 12705 12875 12876
refl 12767
law 12878
subst 12815 12765 12705 12877 12879
subst 12771 12772 12713 12813 12880
spec 9305 1 9306
spec 9304 12705 12882
subst 12711 12767 12713 12881 12883
subst 12711 12713 12514 12764 12884
* 313 12516
* 9301 12519
= 12887 9302
= 12519 1
* 313 313
* 9301 9301
= 12891 1
+ 313 12703
spec 11167 12703 11746
* 1 313
+ 11303 12895
* 51 9301
* 5 9301
+ 12897 12898
= 12899 1
+ 313 12895
+ 9301 12898
= 12902 11166
= 12898 1
+ 52 12499
+ 9134 421
+ 1 421
= 12906 12907
refl 12905
law 12909
subst 12908 52 1 2188 12910
spec 9202 1 9203
subst 12904 12905 12703 12911 12912
refl 12901
law 12914
subst 12903 12895 12703 12913 12915
+ 1 12898
= 12899 12917
= 12897 1
+ 11283 244
= 12920 1
+ 51 55
+ 51 244
= 12923 313
refl 12922
law 12925
subst 12924 55 1 2190 12926
+ 1 244
= 12920 12928
refl 11304
law 12930
subst 12929 11283 51 11298 12931
subst 12921 12922 313 12927 12932
spec 11305 1 11306
subst 12919 11304 313 12933 12934
refl 12896
law 12936
subst 12918 11303 313 12935 12937
subst 12900 12901 12893 12916 12938
spec 9304 313 12882
subst 12892 12896 12893 12939 12940
subst 12892 12893 12705 12894 12941
* 313 193
* 9301 6
= 12944 9302
refl 12943
law 12946
subst 12945 193 313 11769 12947
* 1 6
= 12519 12949
refl 12516
law 12951
subst 12950 193 313 11769 12952
subst 12889 12943 12890 12948 12953
subst 12889 12890 12705 12942 12954
refl 12886
law 12956
subst 12888 12516 12705 12955 12957
* 1 12519
= 12520 12959
refl 12517
law 12961
subst 12960 193 313 11769 12962
subst 12702 12886 12706 12958 12963
subst 12702 12706 12514 12885 12964
refl 12518
law 12966
subst 12701 12517 12514 12965 12967
subst 12523 12683 12524 12700 12968
subst 12523 12524 12515 12682 12969
subst 12522 12518 12515 12970 12967
+ 51 313
+ 51 12703
* 12972 12973
+ 51 9301
+ 51 12707
* 12975 12976
= 12977 1
+ 1 12712
+ 51 12979
+ 12973 12980
+ 5 12714
+ 51 12982
+ 12976 12983
= 12984 1
+ 12703 12980
+ 51 12986
+ 12707 12983
+ 51 12988
= 12989 313
= 12988 1
+ 12499 12980
+ 1 12992
+ 421 12983
+ 5 12994
= 12995 8
= 12994 1
+ 12499 12979
+ 51 12998
+ 421 12982
+ 51 13000
= 13001 313
= 13000 1
spec 12736 12712 12737
subst 13003 12730 12512 12741 13004
refl 12999
law 13006
subst 13002 12998 12512 13005 13007
spec 12572 12979 12579
subst 12997 12999 12540 13008 13009
refl 12993
law 13011
subst 12996 12992 12540 13010 13012
spec 12743 12980 12744
subst 12991 12993 12541 13013 13014
subst 12991 12541 12514 12542 13015
refl 12987
law 13017
subst 12990 12986 12514 13016 13018
+ 12976 1
+ 51 12742
= 13020 13021
spec 11168 12703 11169
spec 13022 12980 13023
subst 12985 12987 12515 13019 13024
* 51 12973
* 313 12973
+ 13026 13027
* 51 12976
* 9301 12976
+ 13029 13030
= 13031 1
+ 12973 13027
+ 12976 13030
= 13034 13020
= 13030 1
+ 1 12508
+ 12973 13037
+ 5 12525
+ 12976 13039
= 13040 1
+ 12703 13037
+ 51 13042
+ 12707 13039
+ 51 13044
= 13045 313
= 13044 1
+ 12499 13037
+ 1 13048
+ 421 13039
+ 5 13050
= 13051 8
spec 12736 12508 12737
refl 13049
law 13054
subst 13052 13048 12712 13053 13055
spec 12743 13037 12744
subst 13047 13049 12979 13056 13057
refl 13043
law 13059
subst 13046 13042 12979 13058 13060
spec 13022 13037 13023
subst 13041 13043 12980 13061 13062
* 1 12973
+ 13026 13064
* 5 12976
+ 13029 13066
= 13067 1
+ 12973 13064
+ 12976 13066
= 13070 13020
= 13066 1
+ 52 12785
+ 9134 12787
= 13074 1
+ 1 12785
+ 5 12787
= 13077 8
refl 13076
law 13079
subst 13078 12785 12508 12794 13080
+ 1 12787
= 13074 13082
refl 13073
law 13084
subst 13083 52 1 2188 13085
subst 13075 13076 13037 13081 13086
spec 9202 12703 9203
subst 13072 13073 13037 13087 13088
refl 13069
law 13090
subst 13071 13064 13037 13089 13091
+ 1 13066
= 13067 13093
= 13029 1
+ 11283 12826
+ 11283 12828
= 13097 1
+ 51 12826
+ 51 12828
= 13100 313
refl 13099
law 13102
subst 13101 12826 12703 12855 13103
= 13097 12859
refl 13096
law 13106
subst 13105 11283 51 11298 13107
subst 13098 13099 12973 13104 13108
spec 11305 12703 11306
subst 13095 13096 12973 13109 13110
refl 13065
law 13112
subst 13094 13026 12973 13111 13113
subst 13068 13069 13038 13092 13114
spec 9304 12973 12882
subst 13036 13065 13038 13115 13116
subst 13036 13038 12980 13063 13117
refl 13033
law 13119
subst 13035 13027 12980 13118 13120
+ 1 13030
= 13031 13122
refl 13028
law 13124
subst 13123 13026 12973 13111 13125
subst 13032 13033 12981 13121 13126
* 12975 1
+ 55 9302
= 13128 13129
spec 9305 313 9306
spec 13130 12973 13131
subst 12978 13028 12981 13127 13132
subst 12978 12981 12515 13025 13133
* 193 1
s 13135
* 12972 13136
* 12975 12505
= 13138 13128
= 12505 1
+ 12703 51
+ 12707 51
= 13142 1
+ 51 12499
+ 1 13144
spec 10624 12499 10626
+ 12499 51
+ 1 13147
+ 421 51
+ 5 13149
= 13150 8
= 12570 12907
spec 15 12499 1721
spec 13152 51 13153
refl 13148
law 13155
subst 13151 13147 13144 13154 13156
spec 12743 51 12744
subst 13143 13148 13145 13157 13158
subst 13143 13145 12973 13146 13159
s 12703
= 1 13142
+ 12703 0
s 13163
+ 12707 0
s 13165
= 13166 193
add0 12703
law 13168
refl 13164
law 13170
subst 13167 13163 12703 13169 13171
addS 12703 0
law 13173
subst 13143 13164 13161 13172 13174
refl 13141
law 13176
subst 13162 13141 13161 13175 13177
= 12505 193
= 12504 1
* 313 1
* 9301 5
= 13182 1
+ 55 12499
+ 244 421
= 13185 12907
refl 13184
law 13187
subst 13186 55 1 2190 13188
spec 9304 1 12882
subst 13183 13184 12703 13189 13190
= 12504 64
refl 13135
law 13193
subst 13192 193 313 11769 13194
subst 13180 13181 12703 13191 13195
refl 13136
law 13197
subst 13179 13135 12703 13196 13198
subst 13140 13161 13141 13178 13199
subst 13140 13141 12973 13160 13200
refl 13137
law 13202
subst 13139 13136 12973 13201 13203
* 1 12505
= 12506 13205
s 193
= 6036 1
+ 313 51
+ 9301 51
= 13210 1
+ 51 11750
+ 51 11718
= 13213 313
refl 13212
law 13215
subst 13214 11750 313 11752 13216
spec 11167 51 11746
subst 13211 13212 12972 13217 13218
s 313
= 1 13210
+ 313 0
s 13222
+ 9301 0
s 13224
= 13225 193
add0 313
law 13227
refl 13223
law 13229
subst 13226 13222 313 13228 13230
addS 313 0
law 13232
subst 13211 13223 13220 13231 13233
refl 13209
law 13235
subst 13221 13209 13220 13234 13236
= 6036 193
refl 13207
law 13239
subst 13238 193 313 11769 13240
subst 13208 13220 13209 13237 13241
subst 13208 13209 12972 13219 13242
* 13207 13136
refl 13244
law 13245
subst 13206 13207 12972 13243 13246
subst 12507 13137 12974 13204 13247
subst 12507 12974 12515 13134 13248
subst 12507 12515 12518 12971 13249
subst 12502 193 5 12503 13250
mp 12495 12496 13251
intro 13252
mp 12492 1721 13253
intro 13254
gen 13255
mp 196 12486 13256
intro 13257
dne 13258
intro 13259
gen 13260
mp 429 12484 13261
intro 13262
spec 198 1 1721
spec 2533 1 2534
mp 326 13265 1721
subst 3842 1 0 1721 3920
mp 2531 13266 13267
intro 13268
mp 192 13264 13269
intro 13270
gen 13271
mp 420 13263 13272
intro 13273
imp 407 89
all 13275
= 7748 17
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 691 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
* 193 5
spec 397 13287 1721
spec 13286 17 13288
imp 699 89
all 13290
imp 13291 89
spec 13290 1 1721
imp 7755 699
* 459 1
+ 13295 5
= 13296 590
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 5508 13301
imp 13302 89
imp 13303 5517
all 13304
= 400 597
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 268 13310
imp 13311 89
= 597 270
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 268 13317
imp 13318 89
imp 13312 13319
all 13320
all 13321
spec 411 112 1721
spec 13322 17 13323
spec 13305 5 13324
spec 13294 1 13325
mp 407 13326 1721
mp 277 13293 13327
intro 13328
mp 13292 1721 13329
intro 13330
gen 13331
mp 13276 13289 13332
intro 13333
dne 13334
gen 13335
gen 13336
gen 13337
mp 418 13274 13338
intro 13339
mp 406 1721 7894
intro 13341
dne 13342
mp 268 1721 13343
mp 404 1721 1721
intro 13345
intro 13346
mp 406 1721 13347
intro 13348
dne 13349
spec 542 1 1721
= 1 7907
subst 13352 400 127 1721 7915
subst 4223 400 270 7916 13353
mp 271 13351 13354
intro 13355
mp 544 1721 13356
intro 13357
gen 13358
mp 403 13350 13359
intro 13360
dne 13361
mp 274 13344 13362
intro 13363
intro 13364
gen 13365
gen 13366
gen 13367
gen 13368
mp 412 13340 13369
intro 13370
= 386 168
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 384 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 396 13381
all 13382
= 7 168
imp 13384 89
all 13385
imp 13386 89
+ 979 5
= 13388 0
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13387 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
ind 396
+ 58 0
= 13400 0
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 317 13405
imp 13406 89
spec 13396 0 1721
mp 317 1721 11687
* 193 0
+ 13410 0
= 13411 0
spec 13402 0 1721
* 6 0
+ 13414 0
= 13415 1
mul0 193
law 13417
add0 13410
law 13419
subst 13416 13410 0 13418 13420
mp 13412 13413 13421
intro 13422
mp 13404 13409 13423
intro 13424
mp 13407 13408 13425
intro 13426
mp 13398 13399 13427
+ 646 5
= 13429 380
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 10785 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
mp 390 1721 1721
intro 13440
intro 13441
mp 392 1721 13442
intro 13443
dne 13444
+ 4620 5
= 13446 636
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 10876 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
= 6 380
imp 13457 89
= 5731 636
imp 13459 89
all 13460
imp 13461 89
+ 646 168
= 13463 380
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13462 13468
imp 13469 89
spec 13454 6 1721
imp 11717 89
= 5736 5
imp 13473 89
all 13474
imp 13475 89
imp 13472 13476
imp 4987 13477
spec 210 6 1721
spec 13478 380 13479
mp 7084 13480 1721
mp 13458 13481 1721
mp 13462 1721 13482
+ 385 6
= 13484 168
spec 13465 1 1721
+ 643 168
= 13487 1
s 386
s 7937
= 13490 193
refl 13489
law 13492
subst 13491 386 17 1721 13493
addS 385 5
law 13495
subst 13488 13489 168 13494 13496
mp 13485 13486 13497
intro 13498
mp 13467 13483 13499
intro 13500
mp 13470 13471 13501
intro 13502
mp 13456 1721 13503
intro 13504
+ 646 0
= 13506 380
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 4735 13511
imp 13512 89
spec 13454 0 1721
spec 317 112 1721
mp 4735 1721 13515
* 380 193
+ 13517 0
= 13518 168
spec 13508 193 1721
+ 8367 0
= 13521 1
+ 385 380
= 8212 1
+ 64 1
+ 64 168
= 13525 13526
= 1 636
= 1 168
refl 6
law 13530
subst 13529 6 380 1721 13531
refl 380
law 13533
subst 13528 380 6 13532 13534
+ 58 6
refl 13536
law 13537
subst 13527 6 380 13535 13538
subst 13524 13484 168 13497 13539
mulS 380 1
law 13541
add0 13517
law 13543
subst 13522 13517 13523 13542 13544
subst 13522 13523 168 13540 13545
mp 13519 13520 13546
intro 13547
mp 13510 13516 13548
intro 13549
mp 13513 13514 13550
intro 13551
mp 13456 1721 13552
intro 13553
mp 13458 13505 13554
intro 13555
dne 13556
mp 13456 1721 13557
intro 13558
gen 13559
mp 389 13445 13560
intro 13561
dne 13562
intro 13563
mp 392 1721 8102
intro 13565
dne 13566
mp 384 13564 13567
mp 13439 1721 13568
intro 13569
gen 13570
mp 395 1721 13571
intro 13572
dne 13573
intro 13574
gen 13575
mp 13383 13428 13576
gen 13577
mp 398 13371 13578
intro 13579
= 8 380
imp 13581 89
all 13582
imp 13583 89
imp 13584 365
imp 326 13585
all 13586
imp 13587 369
imp 13588 89
imp 13589 89
imp 326 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 377 13595
all 13596
imp 216 89
all 13598
imp 13599 89
imp 13600 365
imp 326 13601
all 13602
imp 13603 200
imp 13604 89
imp 13605 89
imp 326 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
ind 377
= 59 168
imp 13613 89
all 13614
imp 13615 89
imp 13600 13616
imp 326 13617
all 13618
imp 102 89
imp 13619 13620
imp 13621 89
imp 13622 89
imp 317 13623
imp 13624 89
spec 13609 193 1721
= 313 0
imp 13627 89
all 13628
imp 13629 89
spec 181 0 1721
imp 108 326
imp 322 13632
all 13633
spec 125 51 1721
spec 13634 1 13635
spec 13633 0 13636
mp 326 13637 1721
mp 13600 13638 1721
mp 13630 13631 13639
intro 13640
dne 13641
intro 13642
intro 13643
gen 13644
mp 13619 1721 13645
mp 102 13646 7730
intro 13647
mp 13622 13409 13648
intro 13649
mp 13625 13626 13650
intro 13651
mp 13611 13612 13652
= 8 636
imp 13654 89
all 13655
imp 13656 89
imp 13657 365
imp 326 13658
all 13659
imp 710 89
imp 13660 13661
imp 13662 89
imp 13663 89
imp 326 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
* 5 168
= 313 13670
imp 13671 89
all 13672
imp 13673 89
* 17 380
= 59 13675
imp 13676 89
all 13677
imp 13678 89
imp 13584 13679
imp 326 13680
all 13681
= 113 13670
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13682 13687
imp 13688 89
imp 13689 89
imp 13674 13690
imp 13691 89
spec 13667 12949 1721
= 313 168
imp 13694 89
all 13695
imp 13696 89
spec 333 1 1721
spec 332 6 13698
mp 326 13699 1721
spec 317 5 1721
mp 13697 13700 13701
mp 13674 1721 13702
imp 13529 89
= 70 112
imp 13705 89
all 13706
imp 13707 89
= 70 148
imp 13709 89
all 13710
imp 13711 89
imp 13708 13712
spec 346 1 1721
spec 345 5 13714
spec 13713 168 13715
imp 445 494
imp 326 13717
spec 13718 1 1721
mp 326 13719 1721
spec 348 17 11000
spec 209 168 10998
mp 13584 13722 1721
mp 13704 13723 1721
mp 384 13721 13724
mp 361 13720 13725
mp 365 13716 13726
mp 13679 1721 13727
intro 13728
= 64 13670
spec 13677 5 1721
= 11121 13675
subst 3842 1 168 1721 3920
* 1 380
= 385 13734
spec 66 168 1721
spec 13735 5 13736
subst 13732 168 1 13733 13737
mp 13730 13731 13738
intro 13739
mp 13679 1721 13740
intro 13741
mp 13704 13729 13742
intro 13743
dne 13744
intro 13745
intro 13746
gen 13747
mp 13682 1721 13748
= 8 13670
imp 13750 89
all 13751
imp 13752 89
spec 6870 1 6871
spec 8610 12949 13754
mp 121 13755 1721
spec 356 1 1721
spec 355 6 13757
mp 13697 13758 13701
mp 13753 13756 13759
mp 13686 13749 13760
intro 13761
mp 13689 13703 13762
intro 13763
mp 13692 13693 13764
intro 13765
intro 13766
mp 121 1721 1721
intro 13768
intro 13769
mp 370 1721 13770
intro 13771
dne 13772
mp 121 13767 13773
intro 13774
mp 368 1721 1721
intro 13776
intro 13777
mp 370 1721 13778
intro 13779
dne 13780
mp 368 13775 13781
intro 13782
mp 371 1721 1721
intro 13784
intro 13785
mp 373 1721 13786
intro 13787
dne 13788
mp 371 13783 13789
intro 13790
mp 373 1721 7041
intro 13792
dne 13793
mp 326 13791 13794
intro 13795
mp 374 13796 1721
mp 13669 1721 13797
intro 13798
gen 13799
mp 376 1721 13800
intro 13801
dne 13802
intro 13803
gen 13804
mp 13597 13653 13805
gen 13806
mp 379 13580 13807
intro 13808
+ 9137 1
= 13810 69
imp 13811 89
all 13812
imp 13813 89
= 25 9137
imp 13815 89
all 13816
imp 13817 89
= 113 9979
imp 13819 89
all 13820
imp 13821 89
+ 9979 1
= 13823 5
imp 13824 89
all 13825
imp 13826 89
imp 13827 121
imp 13822 13828
spec 8611 9134 8612
spec 13829 59 13830
= 5 9134
imp 3841 121
spec 110 5 1721
spec 13833 9134 13834
= 1 9137
refl 9134
law 13837
subst 13836 9134 5 9160 13838
mp 13832 13835 13839
mp 13818 13831 13840
= 13823 148
imp 13842 89
all 13843
imp 13844 89
imp 326 13845
imp 10807 13846
= 147 9990
imp 13848 89
all 13849
imp 13850 89
imp 108 13851
imp 8661 13852
all 13853
= 6619 112
imp 13855 89
all 13856
imp 13857 89
+ 2625 1
= 13859 148
imp 13860 89
all 13861
imp 13862 89
imp 108 13863
imp 13858 13864
all 13865
all 13866
spec 157 5 1721
spec 13867 5 13868
spec 13854 51 13869
spec 13847 1 13870
mp 7076 13871 7078
mp 326 13872 1721
mp 13814 13841 13873
intro 13874
gen 13875
gen 13876
mp 357 13809 13877
intro 13878
+ 11720 1
= 13880 11718
imp 13881 89
all 13882
imp 13883 89
= 9857 18
imp 13885 89
all 13886
imp 13887 89
imp 13888 8608
all 13889
spec 166 5 1721
spec 13890 1 13891
spec 164 51 13892
= 169 11718
imp 13894 89
all 13895
imp 13896 89
= 13880 168
imp 13898 89
all 13899
imp 13900 89
+ 10141 1
= 13902 380
imp 13903 89
all 13904
imp 13905 89
= 13902 5
imp 13907 89
all 13908
imp 13909 89
imp 4987 13910
imp 13906 13911
+ 9313 1
= 13913 17
imp 13914 89
all 13915
imp 13916 89
= 13913 5
imp 13918 89
all 13919
imp 13920 89
imp 108 13921
imp 13917 13922
all 13923
spec 125 11718 1721
spec 13924 6 13925
spec 13912 11750 13926
= 11718 6
imp 11722 13910
spec 110 11718 1721
spec 13929 6 13930
subst 13529 6 9301 11739 13531
subst 11722 9301 6 13932 11719
mp 13928 13931 13933
mp 13901 13927 13934
= 7 11718
imp 13936 89
all 13937
imp 13938 89
= 740 168
imp 13940 89
all 13941
imp 13942 89
imp 186 4987
imp 13943 13944
spec 5000 193 5001
spec 13945 11750 13946
mp 173 13947 1721
= 193 11750
imp 11749 186
spec 110 193 1721
spec 13950 11750 13951
subst 11753 11750 313 11752 11767
subst 11749 313 11750 13953 11769
mp 13949 13952 13954
mp 13939 13948 13955
mp 13897 13935 13956
mp 13884 13893 13957
intro 13958
gen 13959
gen 13960
mp 350 13879 13961
intro 13962
= 9641 430
imp 13964 89
all 13965
imp 13966 89
* 112 64
= 13968 69
spec 13965 64 1721
* 127 2620
= 13971 1
* 335 5
* 9990 17
= 13974 11121
refl 13973
law 13976
subst 13975 335 17 1721 13977
= 1 13974
spec 10497 1 10498
spec 10025 5 13980
subst 13979 13973 13968 13981 13977
subst 13972 13973 69 13978 13982
mp 13969 13970 13983
intro 13984
mp 13967 1721 13985
intro 13986
gen 13987
mp 338 1721 13988
intro 13989
dne 13990
intro 13991
gen 13992
gen 13993
gen 13994
mp 347 13963 13995
intro 13996
+ 11283 1
= 13998 69
imp 13999 89
all 14000
imp 14001 89
= 313 11283
imp 14003 89
all 14004
imp 14005 89
= 13998 5
imp 14007 89
all 14008
imp 14009 89
imp 14010 326
imp 14006 14011
spec 13634 11283 13635
spec 14012 59 14013
= 51 11283
= 51 1
imp 14016 326
spec 110 51 1721
spec 14017 11283 14018
= 1 11283
refl 11283
law 14021
subst 14020 11283 51 11298 14022
mp 14015 14019 14023
mp 14006 14014 14024
= 13998 148
imp 14026 89
all 14027
imp 14028 89
imp 326 14029
imp 571 14030
= 8672 9990
imp 14032 89
all 14033
imp 14034 89
imp 108 14035
imp 441 14036
all 14037
spec 8687 5 8688
spec 14038 51 14039
spec 14031 1 14040
mp 322 14041 1721
mp 326 14042 1721
mp 14002 14025 14043
intro 14044
intro 14045
gen 14046
gen 14047
mp 334 13997 14048
intro 14049
imp 97 317
spec 175 0 1721
spec 14051 1 14052
mp 97 14053 10767
gen 14054
mp 318 14050 14055
intro 14056
= 51 251
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 249 14062
imp 14063 89
= 51 270
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 268 14069
imp 14070 89
= 51 289
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 287 14076
imp 14077 89
imp 14071 14078
imp 262 14079
all 14080
all 14081
imp 14064 89
imp 14082 14083
imp 14084 89
imp 14085 89
imp 14064 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
spec 310 51 1721
s 11283
= 243 14093
imp 14094 89
all 14095
imp 14096 89
* 1 14093
+ 14098 51
= 51 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 14097 14104
imp 14105 89
* 168 51
s 14107
= 7 14108
imp 14109 89
all 14110
imp 14111 89
* 1 14108
+ 14113 5
= 51 14114
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 14112 14119
imp 14120 89
* 281 51
s 14122
= 280 14123
imp 14124 89
all 14125
imp 14126 89
* 1 14123
+ 14128 278
= 51 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14127 14134
imp 14135 89
imp 14121 14136
imp 262 14137
all 14138
all 14139
imp 14106 89
imp 14140 14141
imp 14142 89
imp 14143 89
imp 14106 14144
imp 14145 89
spec 14089 51 1721
+ 242 0
= 14148 14093
spec 14095 0 1721
= 14148 1
+ 51 51
= 1 14093
= 14093 1
= 1 14152
= 14152 1
+ 51 0
s 14157
= 14158 193
add0 51
law 14160
refl 14158
law 14162
subst 14159 14157 51 14161 14163
addS 51 0
law 14165
subst 14156 14158 242 14164 14166
refl 14152
law 14168
subst 14155 14152 242 14167 14169
= 14093 193
refl 14093
law 14172
subst 14171 11283 51 11298 14173
subst 14154 242 14152 14170 14174
subst 14153 14093 14152 14175 14173
+ 14152 0
add0 14152
law 14178
= 14148 11755
refl 14148
law 14181
subst 14180 242 14152 14170 14182
subst 14151 14177 14152 14179 14183
subst 14151 14152 14093 14176 14184
mp 14149 14150 14185
intro 14186
mp 14097 1721 14187
* 0 14093
+ 14189 51
= 51 14190
spec 14101 0 1721
= 1 14190
= 14190 1
+ 0 51
spec 3 51 1721
= 14190 11750
= 14189 1
* 0 14152
spec 49 14152 1721
= 14189 48
refl 14189
law 14202
subst 14201 14093 14152 14175 14203
subst 14198 14199 0 14200 14204
refl 14190
law 14206
subst 14197 14189 0 14205 14207
subst 14194 14195 51 14196 14208
subst 14193 14190 51 14209 14207
mp 14191 14192 14210
intro 14211
mp 14103 14188 14212
intro 14213
mp 14106 1721 14214
mp 14140 1721 7132
mp 14106 14216 14214
intro 14217
mp 14143 14215 14218
intro 14219
mp 14146 14147 14220
intro 14221
mp 14091 14092 14222
intro 14223
mp 312 14057 14224
intro 14225
mp 186 1721 8448
intro 14227
dne 14228
intro 14229
gen 14230
gen 14231
mp 241 14226 14232
intro 14233
imp 3842 89
spec 209 5 10998
imp 369 361
spec 206 5 1721
spec 14237 1 14238
mp 200 14239 1721
mp 204 14236 14240
spec 13833 1 13834
subst 3842 1 5 1721 3920
mp 104 14242 14243
mp 108 1721 14244
intro 14245
mp 14235 14241 14246
intro 14247
gen 14248
gen 14249
mp 237 14234 14250
intro 14251
imp 117 89
= 221 220
* 112 193
= 220 14255
= 17 112
imp 14256 14257
imp 1311 14258
= 14255 221
= 112 5
imp 14260 14261
imp 8608 14262
all 14263
spec 226 5 1721
spec 14264 17 14265
spec 14259 1 14266
imp 13661 445
spec 206 17 1721
spec 14268 5 14269
mp 14253 14270 1721
mp 457 14267 14271
* 112 6
= 1 14273
refl 220
law 14275
subst 14274 220 221 1721 14276
mp 14254 14272 14277
subst 4724 5 17 14278 4726
mp 37 1721 14279
intro 14280
= 14255 220
imp 14282 2518
imp 132 14283
* 127 193
= 14285 221
= 127 5
imp 14286 14287
imp 6867 14288
all 14289
spec 226 17 1721
spec 14290 5 14291
spec 14284 1 14292
mp 117 14293 1721
mp 222 14294 1721
mp 37 1721 14295
intro 14296
mp 14253 14281 14297
intro 14298
dne 14299
intro 14300
gen 14301
gen 14302
gen 14303
mp 230 14252 14304
intro 14305
= 12949 0
= 127 128
= 1 9319
refl 10145
law 14310
subst 14309 10145 112 10149 14311
subst 14308 0 1 13267 14312
subst 2611 113 17 1721 14313
intro 14314
= 13525 0
= 9808 0
imp 14317 191
spec 218 64 1721
spec 14318 1 14319
+ 2620 5
= 14321 1
= 1 13670
mulS 1 5
law 14324
refl 12949
law 14326
subst 14323 12949 13525 14325 14327
subst 14322 12949 0 1721 14328
mp 14316 14320 14329
mp 191 14315 14330
intro 14331
+ 14273 12949
+ 14273 0
= 14333 14334
+ 1 13670
= 14336 11755
= 13670 0
imp 14337 14338
+ 1 13675
= 14340 13
= 13675 5
imp 14341 14342
all 14343
spec 46 12949 1721
spec 14344 0 14345
spec 14339 14273 14346
* 127 168
+ 14348 13670
= 14349 1
* 113 6
* 6694 168
= 14352 1
* 17 6
* 112 168
= 14355 1
+ 14348 0
= 1 14357
add0 14273
law 14359
refl 14334
law 14361
subst 14358 14334 14273 14360 14362
= 1 14348
refl 14273
law 14365
subst 14364 14273 14354 1721 14366
subst 14356 14273 14334 14363 14367
* 1 168
= 14352 14369
refl 14351
law 14371
subst 14370 113 17 1721 14372
subst 14353 14354 14334 14368 14373
+ 9767 112
+ 64 14375
+ 1 14376
= 1 14352
* 6877 9301
+ 5 127
* 14380 11702
= 14381 1
+ 1 64
+ 14383 14375
+ 11982 1
+ 5 9808
= 14385 14386
spec 22 64 9083
spec 14387 14375 14388
* 1 9301
* 112 9301
+ 14390 14391
* 5 11702
* 127 11702
+ 14393 14394
= 14395 1
+ 14383 14391
+ 11982 14394
= 14398 14385
= 14394 1
+ 112 9767
spec 9538 9767 9539
+ 9979 148
* 127 51
+ 14404 146
= 14405 1
+ 112 148
+ 127 146
= 14408 128
refl 14407
law 14410
subst 14409 148 9767 10522 14411
= 14405 12292
spec 53 112 1721
refl 14403
law 14415
subst 14413 9979 112 14414 14416
subst 14406 14407 14401 14412 14417
* 127 313
+ 14404 9641
= 14419 14420
spec 12060 51 12061
spec 14421 5 14422
subst 14400 14403 14401 14418 14423
subst 14400 14401 14375 14402 14424
refl 14397
law 14426
subst 14399 14391 14375 14425 14427
+ 1 14394
= 14395 14429
= 14393 1
+ 52 64
+ 9134 2620
+ 1 2620
= 14433 14434
refl 14432
law 14436
subst 14435 52 1 2188 14437
spec 9202 5 9203
subst 14431 14432 14383 14438 14439
refl 14392
law 14441
subst 14430 14390 14383 14440 14442
subst 14396 14397 14384 14428 14443
* 14380 1
+ 59 9641
= 14445 14446
spec 79 112 9213
spec 14447 9301 14448
subst 14382 14392 14384 14444 14449
subst 14382 14384 14377 14389 14450
* 6877 6
* 14380 168
= 14453 14445
refl 14452
law 14455
subst 14454 6 9301 11739 14456
spec 9538 1 9539
subst 14370 113 6877 14458 14372
subst 14353 14452 14379 14457 14459
subst 14353 14379 14377 14451 14460
subst 14378 14351 14377 14461 14372
+ 14375 14383
+ 9790 127
+ 14464 11982
= 14465 1
+ 64 112
+ 1 14467
+ 9767 14468
+ 2620 127
+ 5 14470
+ 9790 14471
= 14472 1
+ 9767 14467
+ 1 14474
+ 9790 14470
+ 5 14476
= 14477 8
+ 9790 9808
+ 2620 11153
= 14479 14480
spec 12184 64 12185
spec 14481 112 14482
refl 14475
law 14484
subst 14478 14474 14376 14483 14485
spec 12184 1 12185
spec 11155 14467 14487
subst 14473 14475 14377 14486 14488
+ 112 14383
+ 9767 14490
+ 127 11982
+ 9790 14492
= 14493 11153
= 14492 1
+ 112 64
+ 1 14496
+ 127 2620
+ 5 14498
= 14499 8
spec 9538 64 9539
refl 14497
law 14502
subst 14500 14496 14467 14501 14503
spec 9560 64 9561
subst 14495 14497 14468 14504 14505
refl 14491
law 14507
subst 14494 14490 14468 14506 14508
+ 14464 1
+ 9790 128
= 14510 14511
+ 9905 5
+ 14513 1
= 14514 12180
all 14515
spec 23 9767 1721
spec 14516 112 14517
spec 14512 14383 14518
subst 14466 14491 14469 14509 14519
subst 14466 14469 14377 14489 14520
+ 14375 12949
+ 14464 13670
= 14523 14510
= 13670 1
= 13670 59
subst 14526 6 9301 11739 14327
subst 14525 14390 14383 14440 14527
refl 14522
law 14529
subst 14524 12949 14383 14528 14530
= 14349 14336
= 14348 1
= 14348 9641
subst 14534 6 9301 11739 14366
subst 14533 14391 14375 14425 14535
refl 14333
law 14537
subst 14532 14273 14375 14536 14538
subst 14350 14522 14463 14531 14539
subst 14350 14463 14377 14521 14540
subst 14350 14377 14351 14462 14541
subst 14350 14351 14334 14374 14542
mp 14335 14347 14543
mp 14307 14332 14544
mp 2518 1721 14545
intro 14546
gen 14547
mp 116 1721 14548
intro 14549
dne 14550
intro 14551
intro 14552
gen 14553
gen 14554
gen 14555
mp 227 14306 14556
intro 14557
+ 5 193
= 14559 0
= 193 0
imp 14560 14561
imp 217 14562
all 14563
= 11755 0
= 0 0
imp 14565 14566
ind 217
refl 0
law 14569
intro 14570
mp 14567 14568 14571
= 9 0
nz 8
law 14574
s 18
= 14576 1
+ 17 6
= 1 14578
addS 5 1
law 14580
refl 14559
law 14582
subst 14579 14559 9 14581 14583
subst 14577 14559 0 1721 14584
mp 14573 14575 14585
intro 14586
dne 14587
intro 14588
intro 14589
gen 14590
mp 14564 14572 14591
gen 14592
mp 219 14558 14593
intro 14594
spec 5000 1 5001
spec 10761 5 14596
spec 6017 1 6018
mp 108 14598 1721
mp 187 14599 1721
mp 186 14597 14600
mp 204 14601 1721
mp 7117 7118 14602
intro 14603
dne 14604
intro 14605
intro 14606
gen 14607
gen 14608
mp 215 14595 14609
intro 14610
mp 192 13264 1721
spec 1303 1 1721
+ 636 5
= 14614 1
= 1 133
refl 135
law 14617
subst 14616 135 17 1721 14618
subst 4634 17 135 14619 4642
= 14614 128
+ 51 6877
+ 112 193
+ 127 6
= 1 14624
= 14624 1
+ 112 313
+ 127 9301
= 14628 1
+ 51 113
+ 51 6694
= 14631 313
refl 14630
law 14633
subst 14632 113 6877 14458 14634
+ 127 313
+ 51 128
= 14636 14637
spec 9550 51 9551
spec 14638 1 14639
subst 14629 14630 14622 14635 14640
= 14624 128
refl 14623
law 14643
subst 14642 193 313 11769 14644
subst 14626 14627 14622 14641 14645
subst 14625 14623 14622 14646 14644
+ 9934 1
+ 9282 5
= 14649 1
+ 9282 1
= 14651 14637
spec 11168 112 11169
spec 14652 1 14653
subst 14650 14630 14622 14635 14654
= 14614 13
refl 740
law 14657
subst 14656 380 9934 10159 14658
subst 14615 14648 14622 14655 14659
subst 14615 14622 14623 14647 14660
subst 14621 193 5 12503 14661
subst 14615 135 17 14620 14662
mp 1264 14613 14663
intro 14664
mp 1305 1721 14665
intro 14666
gen 14667
mp 196 14612 14668
intro 14669
dne 14670
mp 1267 1721 14671
intro 14672
= 112 113
= 1 10145
refl 11725
law 14676
subst 14675 11725 17 12130 14677
subst 14674 0 1 13267 14678
subst 5284 25 5 1721 14679
mp 37 1721 14680
intro 14681
dne 14682
mp 1267 1721 14683
intro 14684
mp 192 14673 14685
intro 14686
dne 14687
mp 1267 1721 14688
intro 14689
gen 14690
mp 107 1721 14691
intro 14692
dne 14693
intro 14694
intro 14695
gen 14696
gen 14697
mp 211 14611 14698
intro 14699
= 8 168
imp 14701 89
all 14702
imp 14703 89
imp 238 14704
all 14705
imp 206 14706
all 14707
imp 97 89
imp 14709 13600
all 14710
ind 206
mp 97 1721 10767
intro 14713
dne 14714
intro 14715
gen 14716
mp 14711 14712 14717
= 25 380
imp 14719 89
all 14720
imp 14721 89
spec 175 1 1721
spec 174 17 14723
spec 14268 1 1721
= 637 6
imp 14726 89
all 14727
imp 14728 89
imp 710 14729
spec 175 17 1721
spec 14730 1 14731
mp 121 14732 1721
subst 4997 193 5 12503 14733
mp 1267 1721 14734
intro 14735
mp 369 14725 14736
mp 361 14724 14737
subst 13657 193 5 12503 14738
mp 14722 1721 14739
intro 14740
gen 14741
mp 196 14612 14742
intro 14743
dne 14744
mp 14704 1721 14745
intro 14746
spec 97 6 1721
subst 13584 0 1 13267 14748
mp 14704 1721 14749
intro 14750
mp 192 14747 14751
intro 14752
dne 14753
intro 14754
gen 14755
intro 14756
gen 14757
mp 14708 14718 14758
mp 207 14700 14759
intro 14760
imp 14561 89
= 6 193
imp 14763 89
all 14764
imp 14765 89
imp 14762 14766
imp 198 14767
all 14768
imp 14566 89
= 0 193
imp 14771 89
all 14772
imp 14773 89
imp 14770 14774
ind 198
mp 14566 1721 14570
intro 14777
dne 14778
intro 14779
mp 14775 14776 14780
= 193 193
spec 14764 1 1721
refl 193
law 14784
mp 14782 14783 14785
intro 14786
intro 14787
intro 14788
gen 14789
mp 14769 14781 14790
mp 199 14761 14791
intro 14792
mp 186 14597 1721
spec 110 1 1721
spec 109 5 14795
subst 4724 5 1 1721 4726
mp 3842 14796 14797
mp 204 14794 14798
mp 7117 7118 14799
intro 14800
intro 14801
gen 14802
gen 14803
mp 190 14793 14804
intro 14805
nz 1
law 14807
= 14559 11723
+ 1 6
= 14810 11755
= 6 0
imp 14811 14812
+ 1 168
= 14814 13
= 168 5
imp 14815 14816
all 14817
spec 46 193 1721
spec 14818 0 14819
spec 14813 5 14820
= 14578 1
= 1 11725
refl 11723
law 14824
subst 14823 11723 5 11729 14825
subst 11701 5 11723 14826 1721
+ 17 9301
= 14828 1
+ 17 313
= 14830 11711
spec 9391 51 9392
spec 14831 1 14832
subst 14829 10623 11698 11709 14833
= 14578 25
subst 14835 193 313 11769 14583
subst 14822 10622 11698 14834 14836
subst 14822 11698 7 11744 14837
subst 14822 7 11723 14827 14838
mp 14809 14821 14839
mp 14561 14808 14840
mp 89 1721 14841
intro 14842
gen 14843
mp 179 1721 14844
intro 14845
dne 14846
intro 14847
gen 14848
mp 182 14806 14849
intro 14850
spec 13941 1 1721
+ 380 5
= 14853 193
= 1 135
refl 25
law 14856
subst 14855 25 5 1721 14857
subst 4724 5 25 14858 4726
= 14853 1
+ 51 42
s 25
s 135
= 1 14863
= 14863 1
+ 42 51
+ 5 112
+ 14867 51
= 14868 1
+ 1 11702
spec 10624 17 10626
+ 1 11720
+ 5 10141
= 14873 8
refl 14872
law 14875
subst 14874 11720 11702 12125 14876
+ 14867 1
= 14878 9389
spec 22 17 9083
spec 14879 51 14880
subst 14869 14872 14870 14877 14881
subst 14869 14870 14861 14871 14882
s 42
= 1 14868
+ 42 0
s 14886
+ 14867 0
s 14888
= 14889 193
add0 42
law 14891
refl 14887
law 14893
subst 14890 14886 42 14892 14894
addS 42 0
law 14896
subst 14869 14887 14884 14895 14897
refl 14866
law 14899
subst 14885 14866 14884 14898 14900
= 14863 193
spec 6878 1 6879
refl 14862
law 14904
subst 14902 25 42 14903 14905
subst 14865 14884 14866 14901 14906
subst 14865 14866 14861 14883 14907
subst 14864 14862 14861 14908 14905
+ 9934 5
= 14910 1
+ 51 135
= 14912 313
refl 11711
law 14914
subst 14913 25 42 14903 14915
= 14648 14630
spec 11168 17 11169
spec 14917 1 14918
subst 14911 11711 14861 14916 14919
= 14853 13
refl 169
law 14922
subst 14921 168 11702 12140 14923
subst 14860 11710 14861 14920 14924
subst 14860 14861 14862 14909 14925
subst 14854 25 5 14859 14926
mp 170 14852 14927
intro 14928
mp 13943 1721 14929
intro 14930
gen 14931
mp 107 1721 14932
intro 14933
dne 14934
intro 14935
gen 14936
gen 14937
mp 176 14851 14938
intro 14939
spec 130 1 1721
+ 113 5
= 14942 18
= 9857 113
= 6694 112
imp 14944 14945
= 6571 8
= 6570 5
imp 14947 14948
all 14949
spec 40 113 1721
spec 14950 17 14951
spec 14946 5 14952
+ 6694 17
= 14954 1
+ 1 14867
+ 133 5
= 1 14957
= 14957 1
+ 17 127
+ 14960 5
= 14961 1
+ 5 6877
spec 32 112 9407
+ 17 6694
= 14965 25
refl 9389
law 14967
subst 14966 113 6877 14458 14968
+ 14960 1
+ 17 128
= 14970 14971
spec 9041 112 9042
spec 14972 1 14973
subst 14962 9389 14963 14969 14974
subst 14962 14963 14956 14964 14975
= 14957 13
spec 9538 5 9539
refl 159
law 14979
subst 14977 135 14867 14978 14980
subst 14959 14878 14956 14976 14981
subst 14958 159 14956 14982 14980
+ 6877 5
+ 14380 17
= 14985 1
+ 1 135
+ 5 133
= 14988 8
refl 14987
law 14990
subst 14989 135 14867 14978 14991
+ 14380 1
= 14993 9559
spec 22 112 9083
spec 14994 5 14995
subst 14986 14987 14956 14992 14996
= 14954 42
refl 14942
law 14999
subst 14998 113 6877 14458 15000
subst 14955 14984 14956 14997 15001
subst 14955 14956 159 14983 15002
subst 14955 159 18 1721 15003
mp 14943 14953 15004
mp 114 14941 15005
intro 15006
mp 132 1721 15007
intro 15008
gen 15009
mp 162 1721 15010
intro 15011
dne 15012
intro 15013
gen 15014
gen 15015
gen 15016
mp 167 14940 15017
intro 15018
* 446 112
+ 15020 1
= 15021 146
imp 15022 89
all 15023
imp 15024 89
* 590 127
+ 15026 1
= 15027 15020
imp 15028 89
all 15029
imp 15030 89
+ 9767 9641
+ 15020 15032
= 15033 146
spec 15029 15032 1721
+ 9790 64
+ 15026 15036
= 15037 2654
= 1 8932
refl 553
law 15040
subst 15039 553 127 1721 15041
subst 4150 127 553 15042 4314
* 8932 5
+ 9790 15044
+ 15026 15045
* 8932 1
= 15046 15047
= 1 6694
refl 113
law 15050
subst 15049 113 17 1721 15051
subst 4634 17 113 15052 4642
= 15046 1
+ 9767 9905
+ 4082 15055
+ 64 15056
* 553 113
* 8932 6694
= 1 15059
= 15059 1
+ 5 446
* 15062 6877
+ 17 590
* 15064 14380
= 15065 1
+ 64 9767
+ 4082 9905
+ 15067 15068
+ 2620 9790
* 127 590
+ 3766 15071
+ 15070 15072
= 15073 1
+ 9767 15068
+ 64 15075
+ 9790 15072
+ 2620 15077
= 15078 9808
+ 9790 9011
+ 3766 11153
= 15080 15081
spec 12184 4082 12185
spec 15082 9905 15083
refl 15076
law 15085
subst 15079 15075 15056 15084 15086
+ 15070 1
= 15088 14480
spec 9925 9767 9926
spec 15089 15068 15090
subst 15074 15076 15057 15087 15091
* 5 6877
* 446 6877
+ 15093 15094
* 17 14380
* 590 14380
+ 15096 15097
= 15098 1
+ 15067 15094
+ 15070 15097
= 15101 15088
= 15097 1
+ 9298 15020
+ 3774 15026
= 15105 1
+ 4082 15020
+ 3766 15026
= 15108 9011
spec 2631 112 2632
refl 15107
law 15111
subst 15109 15020 9905 15110 15112
+ 1 15026
= 15105 15114
refl 15104
law 15116
subst 15115 9298 4082 9623 15117
subst 15106 15107 15068 15113 15118
* 590 8
+ 3774 2603
= 15120 15121
* 597 8
+ 2664 2602
= 15123 15124
all 15125
spec 74 446 1721
spec 15126 1 15127
spec 15122 112 15128
subst 15103 15104 15068 15119 15129
refl 15100
law 15131
subst 15102 15094 15068 15130 15132
+ 1 15097
= 15098 15134
= 15096 1
+ 59 9767
+ 69 9790
= 15138 12004
refl 15137
law 15140
subst 15139 59 64 11213 15141
spec 9151 1 9152
spec 72 112 15143
subst 15136 15137 15067 15142 15144
refl 15095
law 15146
subst 15135 15093 15067 15145 15147
subst 15099 15100 15069 15133 15148
* 15064 1
+ 70 2603
= 15150 15151
* 135 1
+ 335 59
= 15153 15154
all 15155
spec 80 5 1721
spec 15156 446 15157
spec 15152 6877 15158
subst 15066 15095 15069 15149 15159
subst 15066 15069 15057 15092 15160
* 15062 113
* 15064 6694
= 15163 15150
refl 15162
law 15165
subst 15164 113 6877 14458 15166
* 1 6694
= 15059 15168
spec 9244 5 9245
refl 15058
law 15171
subst 15169 553 15062 15170 15172
subst 15061 15162 15063 15167 15173
subst 15061 15063 15057 15161 15174
subst 15060 15058 15057 15175 15172
+ 4082 9767
+ 64 15177
+ 9905 15178
+ 3766 9790
+ 2620 15180
+ 15071 15181
= 15182 1
+ 9905 15177
+ 64 15184
+ 15071 15180
+ 2620 15186
= 15187 9808
= 15186 1
+ 9905 9767
+ 4082 15190
+ 15071 9790
+ 3766 15192
= 15193 9011
+ 15071 1
+ 1 15071
= 15195 15196
spec 15 9905 1721
spec 15197 9767 15198
refl 15191
law 15200
subst 15194 15190 15055 15199 15201
+ 15071 9011
+ 3766 15195
= 15203 15204
* 446 597
+ 15206 8
+ 15206 1
+ 5 15208
= 15207 15209
all 15210
spec 34 9905 1721
spec 15211 4082 15212
spec 15205 9767 15213
subst 15189 15191 15056 15202 15214
refl 15185
law 15216
subst 15188 15184 15056 15215 15217
+ 15071 9808
+ 2620 15195
= 15219 15220
spec 15211 64 15212
spec 15221 15177 15222
subst 15183 15185 15057 15218 15223
* 553 1
+ 9767 15225
+ 9905 15226
+ 15071 15045
= 15228 15195
= 15045 1
+ 64 4082
+ 9767 15231
+ 2620 3766
+ 9790 15233
= 15234 1
+ 9767 4082
+ 64 15236
+ 9790 3766
+ 2620 15238
= 15239 9808
spec 12005 4082 12006
refl 15237
law 15242
subst 15240 15236 15177 15241 15243
spec 14481 4082 14482
subst 15235 15237 15178 15244 15245
= 15045 11153
= 15044 1
* 15062 1
* 15064 5
= 15250 1
+ 59 9298
+ 69 3774
= 15253 1
+ 64 9298
+ 2620 3774
= 15256 9808
refl 15255
law 15258
subst 15257 9298 4082 9623 15259
= 15253 9627
refl 15252
law 15262
subst 15261 59 64 11213 15263
subst 15254 15255 15231 15260 15264
spec 15152 1 15158
subst 15251 15252 15231 15265 15266
= 15044 64
refl 15225
law 15269
subst 15268 553 15062 15170 15270
subst 15248 15249 15231 15267 15271
refl 15226
law 15273
subst 15247 15225 15231 15272 15274
subst 15230 15232 15178 15246 15275
refl 15227
law 15277
subst 15229 15226 15178 15276 15278
+ 1 15045
= 15046 15280
+ 15020 15226
refl 15282
law 15283
subst 15281 15020 9905 15110 15284
subst 15054 15227 15179 15279 15285
subst 15054 15179 15057 15224 15286
subst 15054 15057 15058 15176 15287
subst 15048 113 17 15053 15288
subst 15038 553 127 15043 15289
mp 15034 15035 15290
intro 15291
mp 15031 1721 15292
intro 15293
gen 15294
mp 116 1721 15295
intro 15296
dne 15297
mp 15025 1721 15298
intro 15299
gen 15300
mp 131 1721 15301
intro 15302
dne 15303
intro 15304
intro 15305
gen 15306
gen 15307
gen 15308
gen 15309
mp 158 15019 15310
intro 15311
+ 1177 1
= 15313 133
imp 15314 89
all 15315
imp 15316 89
+ 2419 1
= 15318 1177
imp 15319 89
all 15320
imp 15321 89
+ 1177 8
= 15323 133
spec 15320 8 1721
+ 2419 18
= 15326 6877
+ 8932 1
= 15326 15328
= 15326 1
+ 112 446
+ 5 15331
+ 1 15332
+ 553 113
+ 8932 6694
= 1 15335
= 15335 1
+ 15062 6877
+ 15064 14380
= 15339 1
+ 1 15331
+ 5 15341
spec 32 15331 9407
+ 446 6877
+ 5 15344
+ 590 14380
+ 17 15346
= 15347 25
= 15346 1
+ 1 1177
+ 5 2419
= 15351 8
spec 9244 112 9245
refl 15350
law 15354
subst 15352 1177 15331 15353 15355
+ 590 8
+ 5 1030
= 15357 15358
+ 597 8
+ 5 2214
= 15360 15361
all 15362
spec 34 446 1721
spec 15363 1 15364
spec 15359 112 15365
subst 15349 15350 15341 15356 15366
refl 15345
law 15368
subst 15348 15344 15341 15367 15369
+ 15064 1
+ 17 1030
= 15371 15372
spec 9041 446 9042
spec 15373 6877 15374
subst 15340 15345 15342 15370 15375
subst 15340 15342 15333 15343 15376
+ 15062 113
+ 15064 6694
= 15379 15371
refl 15378
law 15381
subst 15380 113 6877 14458 15382
+ 1 6694
= 15335 15384
refl 15334
law 15386
subst 15385 553 15062 15170 15387
subst 15337 15378 15338 15383 15388
subst 15337 15338 15333 15377 15389
subst 15336 15334 15333 15390 15387
+ 15331 13
+ 127 590
+ 15393 9092
= 15394 1
+ 1 15062
+ 112 15396
+ 5 15064
+ 127 15398
= 15399 1
+ 112 15062
+ 1 15401
+ 127 15064
+ 5 15403
= 15404 8
+ 127 25
= 15406 14971
spec 9550 5 9551
spec 15407 446 15408
refl 15402
law 15410
subst 15405 15401 15332 15409 15411
spec 9560 15062 9561
subst 15400 15402 15333 15412 15413
+ 446 13
+ 112 15415
+ 590 9092
+ 127 15417
= 15418 128
= 15417 1
+ 1 553
+ 5 8932
= 15422 8
refl 15421
law 15424
subst 15423 553 15062 15170 15425
spec 15359 5 15365
subst 15420 15421 15396 15426 15427
refl 15416
law 15429
subst 15419 15415 15396 15428 15430
+ 15393 1
+ 127 1030
= 15432 15433
+ 553 1
= 15435 9547
all 15436
spec 23 112 1721
spec 15437 446 15438
spec 15434 13 15439
subst 15395 15416 15397 15431 15440
subst 15395 15397 15333 15414 15441
+ 15331 8
+ 15393 18
= 15444 15432
refl 15443
law 15446
subst 15445 8 13 9349 15447
+ 1 18
= 15326 15449
refl 15323
law 15451
subst 15450 1177 15331 15353 15452
subst 15330 15443 15392 15448 15453
subst 15330 15392 15333 15442 15454
subst 15330 15333 15334 15391 15455
subst 15329 113 17 15053 15456
subst 15327 553 127 15043 15457
mp 15324 15325 15458
intro 15459
mp 15322 1721 15460
intro 15461
gen 15462
mp 116 1721 15463
intro 15464
dne 15465
mp 15317 1721 15466
intro 15467
gen 15468
mp 131 1721 15469
intro 15470
dne 15471
intro 15472
intro 15473
gen 15474
gen 15475
gen 15476
gen 15477
mp 145 15312 15478
intro 15479
= 9558 17
spec 13856 8 1721
+ 446 18
= 15483 1
= 15483 13
= 1 6570
subst 15486 6694 112 1721 6701
refl 112
law 15488
subst 10954 112 6694 15487 15489
+ 1 14380
+ 6570 5
= 1 15492
= 15492 1
+ 6874 5
= 15495 1
+ 5 4289
spec 32 127 9407
+ 17 553
= 15499 25
spec 9314 1 9315
refl 9559
law 15502
subst 15500 128 4289 15501 15503
+ 6874 1
+ 17 6619
= 15505 15506
spec 9041 127 9042
spec 15507 1 15508
subst 15496 9559 15497 15504 15509
subst 15496 15497 15491 15498 15510
= 15492 13
spec 9314 5 9315
refl 9857
law 15514
subst 15512 6694 14380 15513 15515
subst 15494 14993 15491 15511 15516
subst 15493 9857 15491 15517 15515
+ 127 13
+ 446 9092
= 15520 1
+ 5 6570
= 15522 8
refl 15384
law 15524
subst 15523 6694 14380 15513 15525
all 15359
spec 34 127 1721
spec 15527 1 15528
spec 9549 5 15529
subst 15521 15384 15491 15526 15530
= 15483 6619
refl 9558
law 15533
subst 15532 8 13 9349 15534
subst 15484 15519 15491 15531 15535
subst 15484 15491 9857 15518 15536
subst 15485 6694 112 15490 15537
subst 15484 113 17 15053 15538
mp 15481 15482 15539
intro 15540
mp 13858 1721 15541
intro 15542
gen 15543
mp 116 1721 15544
intro 15545
dne 15546
mp 8608 1721 15547
intro 15548
gen 15549
mp 116 1721 15550
intro 15551
dne 15552
intro 15553
intro 15554
gen 15555
gen 15556
gen 15557
mp 126 15480 15558
intro 15559
= 11723 1
spec 106 0 1721
= 11725 1
subst 15563 5 1 1721 11729
mp 15561 15562 15564
intro 15565
intro 15566
gen 15567
gen 15568
mp 111 15560 15569
intro 15570
= 11750 193
spec 100 51 1721
= 1 6
subst 15574 193 313 11769 14785
subst 11754 313 193 15575 11752
mp 15572 15573 15576
intro 15577
gen 15578
mp 103 15571 15579
intro 15580
spec 95 1 1721
spec 3 1 1721
mp 3 15582 15583
intro 15584
gen 15585
mp 98 15581 15586
intro 15587
= 11755 1
spec 90 0 1721
mp 15589 15590 11759
intro 15591
gen 15592
mp 93 15588 15593
intro 15594
* 69 193
* 17 221
= 15596 15597
imp 84 15598
all 15599
* 59 0
* 1 0
* 5 15602
= 15601 15603
ind 84
* 69 0
= 15606 1
* 5 0
* 17 0
= 15609 70
= 1 15608
mul0 1
law 15612
refl 15602
law 15614
subst 15611 15602 0 15613 15615
refl 15608
law 15617
subst 15610 0 15602 15616 15618
= 1 15609
mul0 5
law 15621
subst 15620 15608 0 15622 15618
subst 2531 15608 15603 15619 15623
mul0 59
law 15625
subst 15607 0 15603 15624 15626
mp 15604 15605 15627
* 430 6
= 15629 1
+ 82 69
* 430 5
+ 15632 430
= 15633 1
+ 83 69
+ 12426 430
= 15636 1
+ 59 5
* 17 15638
+ 69 17
* 112 15640
= 15641 335
= 1 14354
mulS 5 1
law 15644
refl 221
law 15646
subst 15643 221 15638 15645 15647
refl 15639
law 15649
subst 15642 15638 221 15648 15650
= 1 15641
+ 69 1
* 112 15653
+ 12426 335
= 15654 15655
spec 9993 59 9994
spec 15656 5 15657
subst 15652 15639 15635 15658 15650
subst 15637 15639 15597 15651 15659
= 15633 11507
refl 15631
law 15662
subst 15661 82 83 1721 15663
subst 15634 15635 15597 15660 15664
mulS 69 1
law 15666
subst 15630 15631 15597 15665 15667
intro 15668
gen 15669
mp 15600 15628 15670
gen 15671
gen 15672
mp 87 15595 15673
intro 15674
+ 112 17
* 15676 5
= 15677 1
* 1 18
* 5 15676
= 15680 1
+ 11121 64
+ 9767 2620
= 15683 1
+ 70 64
+ 148 2620
+ 148 1
= 15686 15687
spec 66 1 1721
spec 65 5 15689
refl 15685
law 15691
subst 15688 64 59 15690 15692
= 15683 14434
spec 65 17 15689
refl 15682
law 15696
subst 15694 11121 70 15695 15697
subst 15684 15685 77 15693 15698
* 5 113
+ 9767 59
= 15700 15701
spec 73 17 9188
spec 15702 5 15703
subst 15681 15682 77 15699 15704
* 15676 1
* 1 15676
= 15706 15707
spec 66 18 1721
spec 15708 1 15709
subst 15678 15679 77 15705 15710
gen 15711
gen 15712
gen 15713
mp 81 15675 15714
intro 15715
* 17 14559
+ 69 220
= 15717 15718
imp 72 15719
all 15720
* 5 11755
+ 59 15608
= 15722 15723
ind 72
* 17 11723
= 15726 1
= 69 1
+ 59 0
+ 69 0
= 15730 15653
refl 15729
law 15732
subst 15731 0 15608 15623 15733
= 1 15730
add0 59
law 15736
subst 15735 15729 59 15737 15733
subst 15728 15729 15723 15734 15738
= 15726 70
refl 15722
law 15741
subst 15740 11755 1 11759 15742
subst 15727 59 15723 15739 15743
mp 15724 15725 15744
* 112 14578
= 15746 1
* 17 9
* 112 14576
= 15749 1
+ 68 17
* 112 18
+ 15752 112
= 15753 1
+ 71 17
+ 430 148
+ 15756 112
= 15757 1
+ 70 17
+ 69 15759
+ 148 112
+ 430 15761
+ 430 1
= 15762 15763
mulS 17 1
law 15765
subst 14274 220 15759 15766 14276
refl 15760
law 15768
subst 15764 15759 220 15767 15769
+ 15756 1
+ 430 15687
= 15771 15772
+ 3962 5
+ 15774 1
+ 3962 8
= 15775 15776
all 15777
spec 23 69 1721
spec 15778 70 15779
spec 15773 17 15780
subst 15758 15760 15718 15770 15781
= 15753 6877
refl 15751
law 15784
subst 15783 68 71 1721 15785
subst 15754 15755 15718 15782 15786
mulS 17 8
law 15788
subst 15750 15751 15718 15787 15789
= 15746 335
refl 15717
law 15792
subst 15791 14559 9 14581 15793
subst 15747 15748 15718 15790 15794
intro 15795
gen 15796
mp 15721 15745 15797
gen 15798
gen 15799
mp 75 15716 15800
intro 15801
= 221 13287
imp 65 15803
all 15804
= 15602 48
ind 65
= 15608 1
* 0 5
= 1 15809
spec 49 1 1721
refl 48
law 15812
subst 15810 48 0 15811 15813
subst 15808 0 48 15814 15613
mp 15806 15807 15815
= 14354 1
= 15640 1
+ 64 5
= 1 6033
spec 62 1 1721
spec 61 5 15821
refl 13287
law 15823
subst 15820 13287 15819 15822 15824
= 15640 42
refl 15638
law 15827
subst 15826 59 64 1721 15828
subst 15818 15819 13287 15825 15829
subst 15817 15638 13287 15830 15645
intro 15831
gen 15832
mp 15805 15816 15833
gen 15834
mp 67 15802 15835
intro 15836
* 6 193
+ 221 193
= 15838 15839
imp 61 15840
all 15841
+ 15602 0
= 13410 15843
ind 61
= 13414 1
+ 15608 0
= 1 15847
add0 15602
law 15849
refl 15843
law 15851
subst 15848 15843 15602 15850 15852
subst 2531 15602 15843 15853 15616
subst 15846 0 15843 15854 13418
mp 15844 15845 15855
* 168 6
= 15857 1
+ 278 168
= 15859 1
+ 60 6
+ 69 5
+ 15862 168
= 15863 1
+ 60 5
s 15865
+ 15862 17
s 15867
= 15868 1
+ 15638 1
s 15870
+ 15640 5
s 15872
= 15873 1
+ 15638 193
+ 15640 6
= 15876 14810
refl 15875
law 15878
subst 15877 15638 221 15648 15879
= 1 15876
addS 15638 1
law 15882
subst 15881 15875 15871 15883 15879
subst 15874 15875 15839 15880 15884
= 15868 193
+ 15862 1
+ 15653 5
= 15887 15888
+ 523 1
+ 15763 5
= 15890 15891
all 15892
spec 29 59 1721
spec 15893 1 15894
spec 15889 5 15895
refl 15866
law 15897
subst 15886 15865 15870 15896 15898
subst 15869 15871 15839 15885 15899
addS 60 5
law 15901
subst 15864 15866 15839 15900 15902
= 15859 14814
subst 15904 58 60 1721 13538
subst 15860 15861 15839 15903 15905
mulS 6 1
law 15907
subst 15858 13536 15839 15906 15908
intro 15909
gen 15910
mp 15842 15856 15911
gen 15912
mp 63 15837 15913
intro 15914
* 51 193
= 15916 193
imp 56 15917
all 15918
* 51 0
= 15920 0
ind 56
mul0 51
law 15923
mp 15921 15922 15924
* 51 6
= 15926 1
+ 55 51
+ 244 51
= 15929 1
+ 55 0
s 15931
+ 244 0
s 15933
= 15934 1
s 55
= 245 193
refl 15936
law 15938
subst 15937 55 1 1721 15939
= 15934 193
add0 55
law 15942
refl 15932
law 15944
subst 15941 15931 55 15943 15945
subst 15935 15936 193 15940 15946
addS 55 0
law 15948
subst 15930 15932 193 15947 15949
mulS 51 1
law 15951
subst 15927 15928 193 15950 15952
intro 15953
gen 15954
mp 15919 15925 15955
mp 57 15915 15956
intro 15957
= 9134 1
+ 15602 1
+ 15608 5
= 15961 1
= 15961 13
refl 15960
law 15964
subst 15963 15602 0 15613 15965
subst 15962 2 1 15583 15966
mulS 1 0
law 15968
subst 15959 15960 1 15967 15969
gen 15970
mp 54 15958 15971
intro 15972
* 0 193
= 15974 0
imp 49 15975
all 15976
* 0 0
= 15978 0
ind 49
mul0 0
law 15981
mp 15979 15980 15982
* 0 6
= 15984 1
+ 48 0
+ 15809 0
= 15987 1
add0 48
law 15989
subst 15988 48 0 1721 15990
mulS 0 1
law 15992
subst 15985 15986 0 15991 15993
intro 15994
gen 15995
mp 15977 15983 15996
mp 50 15973 15997
intro 15998
= 113 25
imp 16000 2518
= 128 8
imp 16002 14287
all 16003
spec 40 17 1721
spec 16004 5 16005
spec 16001 1 16006
= 135 1
= 14867 1
spec 14 5 11751
subst 16009 13 8 16010 1721
subst 16008 42 8 16011 14903
mp 36 16007 16012
intro 16013
gen 16014
gen 16015
gen 16016
mp 47 15999 16017
intro 16018
+ 17 193
= 16020 14559
imp 16021 37
imp 38 16022
all 16023
= 11723 11755
imp 16025 104
ind 38
subst 15563 11755 1 11759 1721
subst 3841 11723 1 16028 14826
intro 16029
mp 16026 16027 16030
= 14862 9
inj 25 8
law 16033
+ 112 6
= 16035 1
subst 16036 14559 9 14581 1721
= 1 16035
addS 17 1
law 16039
refl 16020
law 16041
subst 16038 16020 14862 16040 16042
subst 14865 16020 9 16037 16043
mp 16032 16034 16044
mp 36 1721 16045
intro 16046
intro 16047
gen 16048
mp 16024 16031 16049
gen 16050
gen 16051
mp 41 16019 16052
intro 16053
+ 112 18
= 16055 1
+ 15676 5
= 16057 1
+ 9092 1
+ 17 112
+ 16060 1
= 16061 9835
spec 9041 17 9042
spec 16062 1 16063
= 16057 13
spec 6878 5 6879
refl 19
law 16067
subst 16065 18 9092 16066 16068
subst 16058 16059 31 16064 16069
= 1 16057
+ 15676 1
= 16072 9834
spec 9859 5 9860
spec 16073 1 16074
subst 16071 19 20 16075 16068
subst 16056 19 31 16070 16076
gen 16077
gen 16078
gen 16079
mp 35 16054 16080
intro 16081
+ 17 13
+ 135 17
= 1 16084
spec 9859 1 9860
spec 9040 5 16086
refl 26
law 16088
subst 16085 26 16083 16087 16089
= 16055 113
refl 20
law 16092
subst 16091 8 13 9349 16093
subst 16056 16083 26 16090 16094
subst 16058 20 26 16095 16075
gen 16096
gen 16097
gen 16098
mp 30 16082 16099
intro 16100
+ 18 193
+ 17 14559
= 16102 16103
imp 21 16104
all 16105
+ 8 0
+ 5 11755
= 16107 16108
ind 21
+ 18 0
= 16111 1
= 18 25
= 1 11723
refl 11755
law 16115
subst 16114 11755 1 11759 16116
refl 8
law 16118
subst 16113 1 11755 16117 16119
add0 8
law 16121
subst 16112 8 16108 16120 16122
mp 16109 16110 16123
+ 15676 6
= 16125 1
s 19
s 16057
= 16128 1
s 20
s 16055
= 16131 1
+ 17 9
+ 112 14576
= 16134 113
refl 16133
law 16136
subst 16135 9 14559 14584 16137
= 1 16134
addS 17 8
law 16140
subst 16139 16133 16130 16141 16137
subst 16132 16133 16103 16138 16142
= 16128 193
refl 16127
law 16145
subst 16144 19 20 1721 16146
subst 16129 16130 16103 16143 16147
addS 18 1
law 16149
subst 16126 16127 16103 16148 16150
intro 16151
gen 16152
mp 16106 16124 16153
gen 16154
gen 16155
mp 24 16101 16156
intro 16157
= 14559 11693
imp 14 16159
all 16160
= 11755 2
ind 14
= 1 1786
refl 2
law 16165
subst 16164 2 1 15583 16166
subst 15561 1 2 16167 11759
mp 16162 16163 16168
s 13
= 1 11696
spec 11 1 1721
spec 10 5 16172
subst 16171 11693 16170 16173 11771
= 14576 193
refl 9
law 16176
subst 16175 8 13 1721 16177
subst 14577 16170 11693 16174 16178
subst 14822 9 11693 16179 14581
intro 16180
gen 16181
mp 16161 16169 16182
gen 16183
mp 16 16158 16184
intro 16185
+ 6 193
s 14559
= 16187 16188
imp 10 16189
all 16190
+ 193 0
= 16192 11756
ind 10
+ 6 0
= 16195 1
subst 14763 1 11755 16117 14785
add0 193
law 16198
subst 16196 193 11756 16197 16199
mp 16193 16194 16200
+ 168 6
= 16202 1
s 7
s 11699
= 16205 1
s 9
s 14576
= 16208 193
refl 16207
law 16210
subst 16209 9 14559 14584 16211
= 16205 193
refl 16204
law 16214
subst 16213 7 9 1721 16215
subst 16206 16207 16188 16212 16216
addS 6 1
law 16218
subst 16203 16204 16188 16217 16219
intro 16220
gen 16221
mp 16191 16201 16222
gen 16223
mp 12 16186 16224
intro 16225
+ 0 193
= 16227 193
imp 3 16228
all 16229
+ 0 0
= 16231 0
ind 3
add0 0
law 16234
mp 16232 16233 16235
+ 0 6
= 16237 1
s 2
s 1786
= 16240 193
refl 16239
law 16242
subst 16241 2 1 1721 16243
addS 0 1
law 16245
subst 16238 16239 193 16244 16246
intro 16247
gen 16248
mp 16230 16236 16249
mp 4 16226 16250"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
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
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * 0)) + n1) = 0) → False)) → False) → (n0 = 0)) → ((((∀ n1 : Nat, (((0 + n1) = ((Nat.succ (Nat.succ 0)) * 0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((0 + n1) = ((Nat.succ (Nat.succ 0)) * 0)) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = ((Nat.succ (Nat.succ 0)) * 0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * 0)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = 0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) * n0) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * 0)) + n1) = 0)) → (n0 = 0)) ∧ ((∃ n1 : Nat, ((0 + n1) = ((Nat.succ (Nat.succ 0)) * 0))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((0 + n1) = ((Nat.succ (Nat.succ 0)) * 0)) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = ((Nat.succ (Nat.succ 0)) * 0))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * 0)) * n6))) + n2)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = 0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n3 * n4) * n0) = n2))))))))))) → (n0 = (Nat.succ 0)))) :=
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
