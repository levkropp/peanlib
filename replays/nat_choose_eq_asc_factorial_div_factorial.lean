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
v n5
+ 0 1
s 2
v n0
+ 3 4
= 5 1
bot
imp 6 7
all 8
imp 9 7
v n3
z
= 11 12
imp 10 13
+ 1 4
= 15 2
imp 16 7
all 17
imp 18 7
v n8
+ 20 11
v n9
+ 22 20
= 21 23
s 12
s 25
+ 26 4
v n1
* 25 28
s 29
= 27 30
imp 31 7
all 32
imp 33 7
v n2
* 4 30
+ 36 25
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
imp 34 42
imp 43 7
s 35
+ 45 4
v n14
v n13
+ 47 48
= 46 49
imp 50 7
all 51
imp 52 7
s 28
+ 54 4
* 45 11
s 56
= 55 57
imp 58 7
all 59
imp 60 7
v n4
* 4 57
+ 63 28
= 62 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 61 69
imp 70 7
* 45 28
s 72
+ 73 4
s 45
* 75 11
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 4 77
+ 82 72
= 62 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 71 90
imp 53 91
all 92
all 93
s 1
+ 95 4
v n12
v n11
+ 97 98
s 99
* 100 28
s 101
= 96 102
imp 103 7
all 104
imp 105 7
* 4 102
+ 107 1
= 35 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 94 116
imp 117 7
imp 118 7
imp 44 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
= 46 48
imp 128 7
all 129
imp 130 7
imp 131 91
all 132
all 133
s 62
+ 135 4
s 98
* 137 28
s 138
= 136 139
imp 140 7
all 141
imp 142 7
* 4 139
+ 144 62
= 35 145
imp 146 7
all 147
imp 148 7
imp 149 7
imp 143 150
imp 151 7
imp 152 7
imp 134 153
imp 154 7
imp 155 7
imp 44 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 161 7
all 162
imp 163 7
= 46 20
imp 165 7
all 166
imp 167 7
imp 168 91
all 169
all 170
s 11
+ 172 4
s 0
* 174 28
s 175
= 173 176
imp 177 7
all 178
imp 179 7
* 4 176
+ 181 11
= 35 182
imp 183 7
all 184
imp 185 7
imp 186 7
imp 180 187
imp 188 7
imp 189 7
imp 171 190
imp 191 7
imp 192 7
imp 44 193
imp 194 7
imp 195 7
all 196
imp 197 7
imp 198 7
all 199
imp 200 7
* 28 4
v n7
* 202 203
= 204 35
imp 205 7
imp 201 206
imp 207 7
imp 208 7
imp 164 209
imp 210 7
imp 211 7
imp 127 212
imp 213 7
imp 214 7
imp 24 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 223 7
all 224
imp 225 7
imp 226 7
all 227
imp 228 7
imp 19 229
imp 230 7
imp 14 231
imp 232 7
= 46 98
imp 234 7
all 235
imp 236 7
imp 237 91
all 238
all 239
s 22
* 241 28
s 242
= 136 243
imp 244 7
all 245
imp 246 7
* 4 243
+ 248 62
= 35 249
imp 250 7
all 251
imp 252 7
imp 253 7
imp 247 254
imp 255 7
imp 256 7
imp 240 257
imp 258 7
imp 259 7
imp 44 260
imp 261 7
imp 262 7
all 263
imp 264 7
imp 265 7
all 266
imp 267 7
+ 25 4
+ 22 25
+ 270 20
= 269 271
imp 272 7
all 273
imp 274 7
+ 20 25
+ 276 203
= 269 277
imp 275 278
+ 271 4
= 280 25
imp 281 7
all 282
imp 283 7
= 4 12
imp 284 285
imp 286 7
imp 279 287
imp 288 7
= 55 20
imp 290 7
all 291
imp 292 7
= 28 12
imp 293 294
+ 20 4
= 296 28
imp 297 7
all 298
imp 299 7
+ 98 11
= 301 62
= 46 22
imp 303 7
all 304
imp 305 7
imp 306 91
all 307
all 308
s 203
* 310 28
s 311
= 96 312
imp 313 7
all 314
imp 315 7
* 4 312
+ 317 1
= 35 318
imp 319 7
all 320
imp 321 7
imp 322 7
imp 316 323
imp 324 7
imp 325 7
imp 309 326
imp 327 7
imp 328 7
imp 44 329
imp 330 7
imp 331 7
all 332
imp 333 7
imp 334 7
all 335
imp 336 7
v n16
= 46 338
imp 339 7
all 340
imp 341 7
imp 342 91
all 343
all 344
s 47
* 346 28
s 347
= 136 348
imp 349 7
all 350
imp 351 7
* 4 348
+ 353 62
= 35 354
imp 355 7
all 356
imp 357 7
imp 358 7
imp 352 359
imp 360 7
imp 361 7
imp 345 362
imp 363 7
imp 364 7
imp 44 365
imp 366 7
imp 367 7
all 368
imp 369 7
imp 370 7
all 371
imp 372 7
* 202 1
= 374 35
imp 375 7
imp 201 376
imp 377 7
imp 378 7
imp 373 379
imp 380 7
imp 381 7
imp 337 382
imp 383 7
imp 384 7
imp 302 385
imp 386 7
imp 387 7
all 388
imp 389 7
imp 390 7
all 391
imp 392 7
imp 393 7
all 394
imp 395 7
imp 396 7
all 397
imp 398 7
imp 300 399
imp 400 7
imp 295 401
imp 402 7
imp 403 7
imp 289 404
imp 405 7
imp 406 7
all 407
imp 408 7
= 62 202
imp 410 7
imp 409 411
imp 412 7
imp 413 7
imp 268 414
imp 415 7
imp 416 7
all 417
imp 418 7
imp 419 7
all 420
imp 421 7
= 136 312
imp 423 7
all 424
imp 425 7
+ 317 62
= 35 427
imp 428 7
all 429
imp 430 7
imp 431 7
imp 426 432
imp 433 7
imp 434 7
imp 309 435
imp 436 7
imp 437 7
imp 44 438
imp 439 7
imp 440 7
all 441
imp 442 7
imp 443 7
all 444
imp 445 7
imp 294 285
= 269 35
imp 448 7
all 449
imp 450 7
= 55 11
imp 452 7
all 453
imp 454 7
* 35 28
+ 456 4
= 457 11
imp 458 7
imp 455 459
imp 460 7
imp 461 7
all 462
imp 463 7
imp 451 464
imp 465 7
imp 447 466
imp 467 7
= 11 4
imp 468 469
imp 446 470
imp 422 471
imp 233 472
all 473
all 474
all 475
all 476
all 477
all 478"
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
= 7 17
imp 238 89
all 239
imp 240 89
imp 200 241
all 242
all 243
s 127
+ 245 1
v n5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 245 5
+ 253 112
= 254 247
* 245 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
+ 268 1
= 269 247
imp 270 89
all 271
imp 272 89
* 127 112
+ 274 17
= 275 247
imp 276 89
imp 273 277
imp 278 89
= 7 247
imp 280 89
all 281
imp 282 89
* 127 5
+ 284 1
= 285 247
imp 286 89
imp 283 287
imp 288 89
= 112 5
= 17 1
imp 291 89
imp 290 292
imp 293 89
imp 289 294
imp 279 295
all 296
all 297
all 298
all 299
all 300
all 301
= 17 0
= 5 0
imp 303 304
= 231 112
imp 306 89
all 307
imp 308 89
= 7 127
imp 310 89
all 311
imp 312 89
* 112 17
+ 314 1
= 315 127
imp 316 89
imp 313 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 309 322
imp 323 89
imp 305 324
imp 325 89
imp 303 191
+ 148 1
= 328 127
imp 329 89
imp 313 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 309 335
imp 336 89
imp 327 337
imp 338 89
imp 339 104
imp 326 340
all 341
all 342
all 343
all 344
= 7 112
imp 346 89
all 347
imp 348 89
+ 69 1
= 350 112
imp 351 89
imp 349 352
imp 353 89
imp 354 326
all 355
all 356
all 357
all 358
= 169 268
imp 360 89
all 361
imp 362 89
* 268 1
+ 364 17
= 365 127
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 7 268
imp 373 89
all 374
imp 375 89
+ 364 5
= 377 127
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
imp 384 104
imp 372 385
all 386
all 387
all 388
all 389
* 168 112
s 391
= 7 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 5
= 127 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
* 392 1
+ 406 5
= 407 127
imp 408 89
all 409
imp 410 89
imp 411 89
imp 396 412
imp 413 89
imp 405 414
all 415
all 416
all 417
all 418
* 268 127
s 420
= 169 421
imp 422 89
all 423
imp 424 89
* 1 421
+ 426 17
= 247 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
= 7 421
imp 435 89
all 436
imp 437 89
+ 426 5
= 247 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 438 444
imp 445 89
imp 446 104
imp 434 447
all 448
all 449
all 450
all 451
all 452
s 51
+ 454 1
* 51 5
s 456
= 455 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 51
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
= 169 0
imp 471 89
all 472
imp 473 89
* 168 5
s 475
+ 476 1
s 168
* 478 112
s 479
= 477 480
imp 481 89
all 482
imp 483 89
* 1 480
+ 485 475
= 127 486
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
imp 405 493
imp 474 494
all 495
all 496
= 269 457
imp 498 89
all 499
imp 500 89
+ 462 112
= 17 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 501 507
imp 508 89
imp 509 89
imp 497 510
imp 511 89
imp 512 89
imp 470 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
= 1 51
imp 521 522
all 523
= 231 6
imp 525 89
all 526
imp 527 89
all 528
= 377 17
imp 530 89
all 531
imp 532 89
imp 533 89
imp 376 534
imp 535 89
imp 536 89
all 537
imp 538 89
all 539
all 540
imp 414 405
all 542
all 543
all 544
all 545
imp 405 89
all 547
imp 548 89
all 549
all 550
all 551
v n6
s 553
= 169 554
imp 555 89
all 556
imp 557 89
imp 558 494
all 559
all 560
s 245
* 562 5
s 563
= 269 564
imp 565 89
all 566
imp 567 89
* 1 564
+ 569 112
= 17 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
imp 577 89
imp 561 578
imp 579 89
imp 580 89
imp 470 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
v n7
= 169 590
imp 591 89
all 592
imp 593 89
imp 594 494
all 595
all 596
* 248 5
s 598
= 269 599
imp 600 89
all 601
imp 602 89
* 1 599
+ 604 112
= 17 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 603 610
imp 611 89
imp 612 89
imp 597 613
imp 614 89
imp 615 89
imp 470 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
* 168 1
= 5 625
imp 626 89
imp 624 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 589 632
all 633
all 634
= 231 17
imp 636 89
all 637
imp 638 89
= 231 69
imp 640 89
all 641
imp 642 89
imp 235 643
imp 639 644
all 645
all 646
= 169 553
imp 648 89
all 649
imp 650 89
imp 651 494
all 652
all 653
s 253
= 269 655
imp 656 89
all 657
imp 658 89
* 1 655
+ 660 112
= 17 661
imp 662 89
all 663
imp 664 89
imp 665 89
imp 659 666
imp 667 89
imp 668 89
imp 654 669
imp 670 89
imp 671 89
imp 470 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 235
all 681
all 682
= 246 599
imp 684 89
all 685
imp 686 89
+ 604 127
= 17 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 89
imp 597 696
imp 697 89
imp 698 89
imp 470 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 624 104
imp 707 708
all 709
all 710
all 711
imp 186 89
imp 713 204
all 714
all 715
imp 470 89
imp 497 717
imp 718 89
imp 719 89
imp 470 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
* 112 1
= 729 17
imp 730 89
all 731
imp 732 89
= 729 69
imp 734 89
all 735
imp 736 89
imp 733 737
all 738
all 739
all 740
imp 173 108
all 742
all 743
= 25 69
imp 745 89
all 746
imp 747 89
imp 235 748
all 749
all 750
= 8 112
imp 752 89
all 753
imp 754 89
= 59 17
imp 756 89
all 757
imp 758 89
imp 755 759
imp 235 760
all 761
imp 121 89
imp 762 763
imp 764 89
imp 765 89
imp 235 766
imp 767 89
imp 768 89
all 769
imp 770 89
all 771
all 772
* 5 5
* 5 774
s 775
= 58 776
imp 777 89
all 778
imp 779 89
imp 235 780
all 781
* 314 59
* 148 70
= 783 784
all 785
all 786
all 787
all 788
= 231 127
imp 790 89
all 791
imp 792 89
= 8 127
imp 794 89
all 795
imp 796 89
= 59 247
imp 798 89
all 799
imp 800 89
imp 797 801
imp 235 802
all 803
= 25 112
imp 805 89
all 806
imp 807 89
* 168 247
s 809
* 810 5
* 268 247
s 812
* 813 1
s 814
= 811 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 241 822
imp 808 823
imp 804 824
imp 793 825
all 826
all 827
all 828
all 829
s 70
* 5 831
+ 832 1
* 17 833
s 834
s 69
* 836 831
= 835 837
all 838
all 839
all 840
= 59 112
imp 842 89
all 843
imp 844 89
imp 204 845
imp 235 846
all 847
* 6 127
s 849
* 850 1
* 421 17
s 852
= 851 853
imp 854 89
all 855
imp 856 89
imp 349 857
all 858
imp 859 89
all 860
imp 861 89
imp 848 862
imp 639 863
all 864
all 865
s 364
+ 314 5
* 867 868
+ 17 869
* 1 868
+ 871 17
* 872 268
+ 873 5
= 870 874
all 875
all 876
all 877
all 878
* 421 1
= 880 5
imp 881 89
all 882
imp 883 89
+ 247 5
= 885 427
imp 886 89
all 887
imp 888 89
imp 889 89
imp 425 890
imp 891 89
imp 884 892
imp 434 893
all 894
all 895
all 896
all 897
all 898
= 59 127
imp 900 89
all 901
imp 902 89
imp 755 903
imp 235 904
all 905
= 5 427
imp 907 89
all 908
imp 909 89
imp 910 89
imp 425 911
imp 912 89
= 169 247
imp 914 89
all 915
imp 916 89
* 168 553
s 918
= 7 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 5
= 590 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
= 112 925
imp 933 89
all 934
imp 935 89
imp 936 89
imp 923 937
imp 938 89
imp 932 939
imp 917 940
all 941
all 942
imp 943 89
imp 913 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 755 949
imp 906 950
imp 309 951
all 952
all 953
all 954
all 955
imp 405 797
all 957
all 958
all 959
all 960
= 128 5
imp 962 89
all 963
imp 964 89
* 168 127
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 112 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 932 980
imp 917 981
all 982
all 983
imp 984 89
all 985
imp 986 89
imp 965 987
imp 762 988
imp 235 989
all 990
all 991
all 992
all 993
* 168 590
s 995
= 7 996
imp 997 89
all 998
imp 999 89
v n8
* 1 996
+ 1002 5
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1000 1008
imp 1009 89
imp 1010 405
imp 651 1011
all 1012
all 1013
imp 1014 89
imp 668 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
all 1023
all 1024
all 1025
all 1026
* 168 1001
s 1028
= 7 1029
imp 1030 89
all 1031
imp 1032 89
v n9
* 1 1029
+ 1035 5
= 1034 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1033 1041
imp 1042 89
imp 1043 932
imp 917 1044
all 1045
all 1046
= 169 112
imp 1048 89
all 1049
imp 1050 89
= 247 973
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 971 1056
imp 1057 89
imp 1058 932
imp 1051 1059
imp 1047 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
* 245 112
s 1069
+ 1070 1
= 1071 564
imp 1072 89
all 1073
imp 1074 89
+ 569 1069
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 1083 89
imp 561 1084
imp 1085 89
imp 1086 89
imp 470 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 680 1095
all 1096
all 1097
imp 680 89
all 1099
imp 1100 89
all 1101
s 590
+ 1103 1
= 1104 553
imp 1105 89
all 1106
imp 1107 89
= 127 0
imp 1108 1109
+ 553 1
= 1111 590
imp 1112 89
all 1113
imp 1114 89
+ 1034 112
v n10
= 1116 1117
v n15
= 169 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 494
all 1124
all 1125
+ 248 1
v n13
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 247
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1126 1145
imp 1146 89
imp 1147 89
imp 470 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
v n14
= 169 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 494
all 1162
all 1163
v n12
s 1165
* 1166 5
s 1167
= 246 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 127
= 17 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
imp 1181 89
imp 1164 1182
imp 1183 89
imp 1184 89
imp 470 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
= 169 1001
imp 1194 89
all 1195
imp 1196 89
imp 1197 494
all 1198
all 1199
* 554 5
s 1201
= 269 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 112
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 89
imp 1200 1216
imp 1217 89
imp 1218 89
imp 470 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
* 59 1001
= 1228 17
imp 1229 89
imp 1227 1230
imp 1231 89
imp 1232 89
imp 1193 1233
imp 1234 89
imp 1235 89
imp 1156 1236
imp 1237 89
imp 1238 89
imp 1118 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1115 1253
imp 1254 89
imp 1110 1255
imp 1256 89
+ 247 112
= 1258 553
v n11
= 169 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 494
all 1265
all 1266
s 1034
* 1268 5
s 1269
= 1127 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 247
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1267 1284
imp 1285 89
imp 1286 89
imp 470 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
= 169 1117
imp 1296 89
all 1297
imp 1298 89
imp 1299 494
all 1300
all 1301
s 1001
* 1303 5
s 1304
= 246 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 127
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1318 89
imp 1302 1319
imp 1320 89
imp 1321 89
imp 470 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 59 127
= 1331 17
imp 1227 1332
imp 1330 1333
imp 1295 1334
imp 1259 1335
imp 1257 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
= 269 17
imp 1345 89
all 1346
imp 1347 89
imp 1348 191
imp 1332 89
imp 1227 1350
imp 1351 89
imp 1352 89
imp 1330 1353
imp 1354 89
imp 1355 89
imp 1295 1356
imp 1357 89
imp 1358 89
imp 1259 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 808 1373
imp 1374 89
imp 1349 1375
imp 1376 89
imp 1377 191
imp 1348 1378
all 1379
all 1380
all 1381
= 246 112
imp 1383 89
all 1384
imp 1385 89
imp 1386 304
= 113 127
imp 1388 89
all 1389
imp 1390 89
+ 553 112
= 1392 590
= 169 1165
imp 1394 89
all 1395
imp 1396 89
imp 1397 494
all 1398
all 1399
s 1117
* 1401 5
s 1402
= 1127 1403
imp 1404 89
all 1405
imp 1406 89
* 1 1403
+ 1408 247
= 17 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1407 1414
imp 1415 89
imp 1416 89
imp 1400 1417
imp 1418 89
imp 1419 89
imp 470 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
= 246 1270
imp 1429 89
all 1430
imp 1431 89
+ 1275 127
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1267 1441
imp 1442 89
imp 1443 89
imp 470 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
* 59 247
= 1453 17
imp 1454 89
imp 1227 1455
imp 1456 89
imp 1457 89
imp 1452 1458
imp 1459 89
imp 1460 89
imp 1428 1461
imp 1462 89
imp 1463 89
imp 1393 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1391 1478
imp 1479 89
imp 1387 1480
imp 1481 89
imp 1386 191
imp 1452 1353
imp 1484 89
imp 1485 89
imp 1428 1486
imp 1487 89
imp 1488 89
imp 1393 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1391 1503
imp 1504 89
imp 1483 1505
imp 1506 89
imp 1507 104
imp 1482 1508
all 1509
all 1510
all 1511
all 1512
= 18 112
imp 1391 1514
imp 132 304
imp 1516 89
imp 1515 1517
imp 1518 89
imp 1391 805
imp 132 191
imp 1521 89
imp 1520 1522
imp 1523 89
imp 1524 104
imp 1519 1525
all 1526
all 1527
all 1528
all 1529
+ 247 127
= 231 1531
imp 1532 89
all 1533
imp 1534 89
+ 127 112
= 231 1536
imp 1535 1537
+ 1531 1
= 1539 51
imp 1540 89
all 1541
imp 1542 89
imp 1543 191
imp 1544 89
imp 1538 1545
imp 1546 89
imp 313 303
+ 590 112
= 1549 127
= 169 1034
imp 1551 89
all 1552
imp 1553 89
imp 1554 494
all 1555
all 1556
* 1103 5
s 1558
= 1127 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 247
= 17 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 89
imp 1557 1573
imp 1574 89
imp 1575 89
imp 470 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
= 246 1403
imp 1585 89
all 1586
imp 1587 89
+ 1408 127
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 1596 89
imp 1400 1597
imp 1598 89
imp 1599 89
imp 470 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
* 59 553
= 1609 17
imp 1610 89
imp 1227 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 1616 89
imp 1584 1617
imp 1618 89
imp 1619 89
imp 1550 1620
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
imp 1631 89
all 1632
imp 1633 89
imp 965 1634
imp 1635 89
imp 1548 1636
imp 1637 89
imp 1638 89
imp 1547 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1537 89
all 1645
imp 1646 89
+ 112 17
= 231 1648
imp 1647 1649
+ 1536 1
= 1651 51
imp 1652 89
all 1653
imp 1654 89
imp 1655 191
imp 1656 89
imp 1650 1657
imp 1658 89
imp 349 304
= 1392 127
imp 1584 1461
imp 1662 89
imp 1663 89
imp 1661 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 121 1678
imp 1679 89
imp 1660 1680
imp 1681 89
imp 1659 1682
imp 1644 1683
all 1684
all 1685
all 1686
all 1687
imp 313 304
imp 1608 1458
imp 1690 89
imp 1691 89
imp 1584 1692
imp 1693 89
imp 1694 89
imp 1550 1695
imp 1696 89
imp 1697 89
all 1698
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
imp 965 1709
imp 1710 89
imp 1689 1711
imp 1712 89
imp 1713 89
imp 1547 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 104
imp 1644 1720
all 1721
all 1722
all 1723
all 1724
+ 1001 590
= 231 1726
imp 1727 89
all 1728
imp 1729 89
+ 590 553
= 231 1731
imp 1730 1732
+ 1726 1
= 1734 51
imp 1735 89
all 1736
imp 1737 89
imp 1738 191
imp 1739 89
imp 1733 1740
imp 1741 89
= 7 590
imp 1743 89
all 1744
imp 1745 89
imp 1746 304
+ 590 1
= 1748 5
imp 1749 89
all 1750
imp 1751 89
+ 1117 112
= 1753 127
= 246 1131
imp 1755 89
all 1756
imp 1757 89
+ 1136 127
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1765 89
imp 1766 89
imp 1126 1767
imp 1768 89
imp 1769 89
imp 470 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 1458
imp 1779 89
imp 1780 89
imp 1584 1781
imp 1782 89
imp 1783 89
imp 1754 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1752 1798
imp 1799 89
imp 1747 1800
imp 1801 89
imp 1802 89
imp 1742 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
= 127 59
imp 1809 89
imp 1808 1810
imp 1811 89
imp 1812 89
imp 1330 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
= 246 1202
imp 1822 89
all 1823
imp 1824 89
+ 1207 127
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 1833 89
imp 1200 1834
imp 1835 89
imp 1836 89
imp 470 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
+ 553 247
= 231 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 1532
+ 1846 1
= 1852 51
imp 1853 89
all 1854
imp 1855 89
imp 1856 191
imp 1857 89
imp 1851 1858
imp 1859 89
imp 283 304
+ 247 1
= 1862 5
imp 1863 89
all 1864
imp 1865 89
+ 1001 112
= 1867 127
= 169 1128
imp 1869 89
all 1870
imp 1871 89
imp 1872 494
all 1873
all 1874
s 1260
* 1876 5
s 1877
= 246 1878
imp 1879 89
all 1880
imp 1881 89
* 1 1878
+ 1883 127
= 17 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
imp 1891 89
imp 1875 1892
imp 1893 89
imp 1894 89
imp 470 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 1458
imp 1904 89
imp 1905 89
imp 1584 1906
imp 1907 89
imp 1908 89
imp 1868 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1866 1923
imp 1924 89
imp 1861 1925
imp 1926 89
imp 1927 89
imp 1860 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
= 17 59
imp 1933 1934
imp 1845 1935
imp 1821 1936
all 1937
all 1938
all 1939
all 1940
all 1941
imp 808 201
imp 117 191
imp 1944 89
imp 1943 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
all 1950
all 1951
imp 201 1947
all 1953
all 1954
all 1955
imp 304 191
imp 354 89
all 1958
imp 1959 89
imp 639 1960
imp 1961 89
imp 1957 1962
imp 1963 89
= 112 0
imp 304 1965
* 17 127
+ 1967 1
= 1968 112
imp 1969 89
imp 349 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 639 1975
imp 1976 89
imp 1966 1977
imp 1978 89
imp 303 1109
* 112 247
+ 1981 1
= 1982 127
imp 1983 89
imp 313 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 309 1989
imp 1990 89
imp 1980 1991
imp 1992 89
= 127 1
imp 339 1994
imp 1993 1995
imp 1965 304
= 147 247
imp 1998 89
imp 283 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 793 2004
imp 2005 89
imp 1997 2006
imp 2007 89
imp 1965 191
imp 289 89
all 2010
imp 2011 89
imp 793 2012
imp 2013 89
imp 2009 2014
imp 2015 89
imp 2016 104
imp 2008 2017
all 2018
= 315 553
imp 2020 89
imp 313 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 309 2026
imp 2027 89
imp 305 2028
imp 2029 89
= 328 553
imp 2031 89
imp 313 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 309 2037
imp 2038 89
imp 327 2039
imp 2040 89
imp 2041 104
imp 2030 2042
all 2043
all 2044
hyp
spec 344 17 2046
spec 2045 5 2047
spec 2019 112 2048
spec 1996 1 2049
* 5 112
+ 2051 0
= 2052 17
imp 2053 89
imp 639 2054
imp 2055 89
imp 1972 1993
imp 332 2008
all 2058
= 350 247
imp 2060 89
imp 349 2061
imp 2062 89
imp 2063 2030
all 2064
all 2065
spec 358 17 2046
spec 2066 5 2067
spec 2059 112 2068
spec 2057 0 2069
= 246 1559
imp 2071 89
all 2072
imp 2073 89
+ 1564 127
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
imp 2082 89
imp 1557 2083
imp 2084 89
imp 2085 89
imp 470 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
= 269 1305
imp 2095 89
all 2096
imp 2097 89
+ 1310 112
= 17 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2098 2104
imp 2105 89
imp 2106 89
imp 1302 2107
imp 2108 89
imp 2109 89
imp 470 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 235
spec 682 127 2046
spec 2119 5 2120
mp 2094 2121 2046
mp 639 2046 2122
+ 1967 0
= 2124 1
= 1 112
+ 590 51
+ 2127 553
= 231 2128
imp 2129 89
all 2130
imp 2131 89
+ 553 51
+ 2133 247
= 231 2134
imp 2132 2135
+ 2128 1
= 2137 51
imp 2138 89
all 2139
imp 2140 89
imp 2141 191
imp 2142 89
imp 2136 2143
imp 2144 89
= 7 553
imp 2146 89
all 2147
imp 2148 89
imp 2149 1109
= 1111 5
imp 2151 89
all 2152
imp 2153 89
= 1116 127
imp 1584 1236
imp 2156 89
imp 2157 89
imp 2155 2158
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
imp 2154 2172
imp 2173 89
imp 2150 2174
imp 2175 89
imp 2176 89
imp 2145 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
+ 1034 51
+ 2183 1001
= 231 2184
imp 2185 89
all 2186
imp 2187 89
+ 1001 51
+ 2189 590
= 231 2190
imp 2188 2191
+ 2184 1
= 2193 51
imp 2194 89
all 2195
imp 2196 89
imp 2197 191
imp 2198 89
imp 2192 2199
imp 2200 89
= 7 1001
imp 2202 89
all 2203
imp 2204 89
imp 2205 304
+ 1001 1
= 2207 5
imp 2208 89
all 2209
imp 2210 89
+ 1260 112
= 2212 127
v n16
= 169 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 494
all 2219
all 2220
s 1157
* 2222 5
s 2223
= 246 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 127
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 89
imp 2221 2238
imp 2239 89
imp 2240 89
imp 470 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 1458
imp 2250 89
imp 2251 89
imp 1584 2252
imp 2253 89
imp 2254 89
imp 2213 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2211 2269
imp 2270 89
imp 2206 2271
imp 2272 89
imp 2273 89
imp 2201 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 1810
imp 2280 89
imp 2281 89
imp 1452 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
+ 1117 51
+ 2291 1034
= 231 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 2185
+ 2292 1
= 2298 51
imp 2299 89
all 2300
imp 2301 89
imp 2302 191
imp 2303 89
imp 2297 2304
imp 2305 89
= 7 1034
imp 2307 89
all 2308
imp 2309 89
imp 2310 304
+ 1034 1
= 2312 5
imp 2313 89
all 2314
imp 2315 89
+ 1165 112
= 2317 127
v n17
= 169 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 494
all 2324
all 2325
s 1119
* 2327 5
s 2328
= 246 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 127
= 17 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
imp 2342 89
imp 2326 2343
imp 2344 89
imp 2345 89
imp 470 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 1458
imp 2355 89
imp 2356 89
imp 1584 2357
imp 2358 89
imp 2359 89
imp 2318 2360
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
imp 2371 89
all 2372
imp 2373 89
imp 2316 2374
imp 2375 89
imp 2311 2376
imp 2377 89
imp 2378 89
imp 2306 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
= 247 59
imp 2385 89
imp 2384 2386
imp 2387 89
imp 2388 89
imp 1608 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
= 1127 1305
imp 2398 89
all 2399
imp 2400 89
+ 1310 247
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 2409 89
imp 1302 2410
imp 2411 89
imp 2412 89
imp 470 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2191 89
all 2422
imp 2423 89
imp 2424 2129
+ 2190 1
= 2426 51
imp 2427 89
all 2428
imp 2429 89
imp 2430 191
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 1803
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
= 112 70
imp 2439 2440
imp 2421 2441
imp 2397 2442
+ 1260 51
+ 2444 1117
= 231 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 2293
+ 2445 1
= 2451 51
imp 2452 89
all 2453
imp 2454 89
imp 2455 191
imp 2456 89
imp 2450 2457
imp 2458 89
= 7 1117
imp 2460 89
all 2461
imp 2462 89
imp 2463 304
+ 1117 1
= 2465 5
imp 2466 89
all 2467
imp 2468 89
+ 1128 112
= 2470 127
v n18
= 169 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 494
all 2477
all 2478
s 2214
* 2480 5
s 2481
= 246 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 127
= 17 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
imp 2495 89
imp 2479 2496
imp 2497 89
imp 2498 89
imp 470 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 1458
imp 2508 89
imp 2509 89
imp 1584 2510
imp 2511 89
imp 2512 89
imp 2471 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2469 2527
imp 2528 89
imp 2464 2529
imp 2530 89
imp 2531 89
imp 2459 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
= 553 59
imp 2538 89
imp 2537 2539
imp 2540 89
imp 2541 89
imp 1903 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2279 1809
imp 1452 2551
imp 2550 2552
all 2553
+ 1165 51
+ 2555 1260
= 231 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 2446
+ 2556 1
= 2562 51
imp 2563 89
all 2564
imp 2565 89
imp 2566 191
imp 2567 89
imp 2561 2568
imp 2569 89
= 7 1260
imp 2571 89
all 2572
imp 2573 89
imp 2574 304
+ 1260 1
= 2576 5
imp 2577 89
all 2578
imp 2579 89
+ 1157 112
= 2581 127
v n19
= 169 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 494
all 2588
all 2589
s 2319
* 2591 5
s 2592
= 246 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 127
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2606 89
imp 2590 2607
imp 2608 89
imp 2609 89
imp 470 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 1458
imp 2619 89
imp 2620 89
imp 1584 2621
imp 2622 89
imp 2623 89
imp 2582 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2580 2638
imp 2639 89
imp 2575 2640
imp 2641 89
imp 2642 89
imp 2570 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 1810
imp 2649 89
imp 2650 89
imp 1193 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2384 1934
imp 1608 2660
imp 2659 2661
all 2662
all 2663
+ 1128 51
+ 2665 590
= 231 2666
imp 2667 89
all 2668
imp 2669 89
+ 2555 553
= 231 2671
imp 2670 2672
+ 2666 1
= 2674 51
imp 2675 89
all 2676
imp 2677 89
imp 2678 191
imp 2679 89
imp 2673 2680
imp 2681 89
imp 2682 1803
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 1810
imp 2688 89
imp 2689 89
imp 1330 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
+ 2444 247
= 231 2699
imp 2700 89
all 2701
imp 2702 89
+ 2291 127
= 231 2704
imp 2703 2705
+ 2699 1
= 2707 51
imp 2708 89
all 2709
imp 2710 89
imp 2711 191
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 1928
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 1934
imp 1845 2721
imp 2698 2722
all 2723
all 2724
all 2725
+ 247 51
spec 1941 2727 2046
spec 2726 127 2728
spec 2664 17 2729
spec 2554 5 2730
spec 2443 112 2731
mp 2290 2732 2046
mp 2094 2733 2046
imp 2135 89
all 2735
imp 2736 89
+ 51 1531
+ 2727 127
= 2738 2739
imp 2737 2740
+ 2134 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
= 1531 0
imp 2746 2747
imp 2748 89
imp 2741 2749
imp 2750 89
s 1846
+ 2752 1
= 2753 247
imp 2754 89
all 2755
imp 2756 89
imp 2757 1965
= 1862 1846
imp 2759 89
all 2760
imp 2761 89
+ 1034 1001
= 1867 2763
+ 1157 1128
= 169 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 494
all 2770
all 2771
+ 1165 1260
s 2773
* 2774 5
s 2775
= 1127 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 247
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2789 89
imp 2772 2790
imp 2791 89
imp 2792 89
imp 470 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
* 59 590
= 2802 17
imp 2803 89
imp 1227 2804
imp 2805 89
imp 2806 89
imp 1903 2807
imp 2808 89
imp 2809 89
imp 2801 2810
imp 2811 89
imp 2812 89
imp 2764 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2762 2827
imp 2828 89
imp 2758 2829
imp 2830 89
imp 2831 89
imp 2751 2832
imp 2833 89
spec 2180 1531 2046
imp 2135 2145
= 8 2128
= 25 2190
imp 2838 89
all 2839
imp 2840 89
imp 2841 2837
= 2426 17
imp 2843 89
all 2844
imp 2845 89
imp 2846 191
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2837 2850
all 2851
spec 1955 2739 2046
spec 2852 51 2853
spec 2836 1531 2854
+ 51 1846
= 2856 1
+ 127 247
+ 51 2858
= 1 2134
= 2134 1
+ 51 247
+ 2862 127
+ 51 553
+ 2864 247
= 2865 1
= 2856 231
+ 1 553
= 1111 2868
spec 15 247 2046
spec 2869 127 2870
refl 2738
law 2872
subst 2867 1531 2858 2871 2873
+ 2864 1
+ 51 1111
= 2875 2876
+ 51 5
+ 2878 1
+ 51 8
= 2879 2880
all 2881
spec 23 51 2046
spec 2882 247 2883
spec 2877 127 2884
subst 2866 2738 2859 2874 2885
+ 1 247
= 2134 2887
spec 2869 51 2870
refl 2739
law 2890
subst 2888 2727 2862 2889 2891
subst 2861 2863 2859 2886 2892
subst 2860 2739 2859 2893 2891
subst 2857 2859 2739 2894 2874
mp 2740 2855 2895
mp 2751 2046 2896
mp 2831 2897 2046
intro 2898
mp 2834 2835 2899
intro 2900
mp 2182 2734 2901
refl 17
law 2903
subst 2126 17 2051 2902 2904
add0 2051
law 2906
subst 2125 2051 17 2905 2907
mp 2053 2123 2908
intro 2909
mp 2056 2070 2910
mp 1979 2050 2911
mp 1964 2912 2046
intro 2913
intro 2914
intro 2915
intro 2916
gen 2917
gen 2918
gen 2919
gen 2920
gen 2921
gen 2922
intro 2923
imp 1524 89
all 2925
= 25 247
imp 2927 89
all 2928
imp 2929 89
imp 2930 794
= 1862 17
imp 2932 89
all 2933
imp 2934 89
imp 2935 191
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
spec 1951 17 2046
spec 2942 5 2943
= 128 247
imp 2945 89
all 2946
imp 2947 89
imp 2948 1388
= 1862 127
imp 2950 89
all 2951
imp 2952 89
imp 2953 191
imp 2954 89
imp 2949 2955
imp 2956 89
= 25 18
= 13 42
= 5 17
imp 2959 2960
spec 46 1 2046
spec 45 5 2962
spec 2961 17 2963
= 135 1
= 1 1648
refl 18
law 2967
subst 2966 18 112 2046 2968
mp 1520 2046 2046
intro 2970
intro 2971
mp 1523 2046 2972
intro 2973
dne 2974
spec 1389 5 2046
mp 1514 2976 2046
intro 2977
mp 1391 2975 2978
subst 2965 112 18 2969 2979
mp 2958 2964 2980
subst 2957 1 5 2981 2046
mp 1519 2046 2982
intro 2983
gen 2984
mp 2926 2944 2985
intro 2986
dne 2987
intro 2988
gen 2989
gen 2990
gen 2991
mp 1956 2924 2992
intro 2993
imp 763 755
spec 206 5 2046
spec 2995 1 2996
mp 200 2997 2046
imp 2926 89
spec 2925 1 2046
intro 2046
mp 1943 2046 3001
mp 117 2046 2046
intro 3003
dne 3004
intro 3005
mp 1944 3002 3006
intro 3007
mp 1947 3000 3008
intro 3009
mp 2999 2046 3010
intro 3011
gen 3012
mp 203 2998 3013
intro 3014
dne 3015
mp 1950 2046 3016
intro 3017
+ 1 0
= 3019 5
imp 204 3020
= 0 0
imp 108 3022
imp 3023 89
imp 3021 3024
imp 3025 89
spec 1948 0 2046
+ 5 0
= 3028 1
spec 214 1 2046
spec 213 5 3030
mp 204 3031 2046
mp 108 3032 2046
add0 1
law 3034
subst 3029 1 5 3033 3035
intro 3036
mp 3021 2046 3037
refl 0
law 3039
intro 3040
mp 3023 3038 3041
intro 3042
mp 3026 3027 3043
intro 3044
mp 1950 2046 3045
intro 3046
mp 200 3018 3047
intro 3048
dne 3049
gen 3050
gen 3051
mp 1952 2994 3052
intro 3053
= 112 69
= 127 314
= 247 1
= 64 274
= 1 17
+ 554 1
= 3060 1305
imp 3061 89
all 3062
imp 3063 89
+ 1310 553
= 17 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3064 3070
imp 3071 89
imp 3072 89
imp 1302 3073
imp 3074 89
imp 3075 89
imp 470 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
= 269 1270
imp 3085 89
all 3086
imp 3087 89
+ 1275 112
= 17 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
imp 3096 89
imp 1267 3097
imp 3098 89
imp 3099 89
imp 470 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 291
imp 1295 3109
= 269 1403
imp 3111 89
all 3112
imp 3113 89
+ 1408 112
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 3122 89
imp 1400 3123
imp 3124 89
imp 3125 89
imp 470 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 104
imp 1608 3135
all 3136
spec 711 247 2046
spec 3137 5 3138
spec 3110 112 3139
mp 1330 3140 2046
mp 3084 3141 2046
refl 5
law 3143
subst 3059 5 112 3142 3144
* 127 1
= 3146 274
= 1 5
imp 1746 1965
imp 1778 2807
imp 3150 89
imp 3151 89
imp 1584 3152
imp 3153 89
imp 3154 89
imp 1754 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 1752 3169
imp 3170 89
imp 3149 3171
imp 3172 89
imp 3173 89
imp 1742 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 231 2763
imp 3180 89
all 3181
imp 3182 89
imp 3183 1727
+ 2763 1
= 3185 51
imp 3186 89
all 3187
imp 3188 89
imp 3189 191
imp 3190 89
imp 3184 3191
imp 3192 89
imp 2205 303
imp 2249 1614
imp 3195 89
imp 3196 89
imp 1584 3197
imp 3198 89
imp 3199 89
imp 2213 3200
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
imp 3211 89
all 3212
imp 3213 89
imp 2211 3214
imp 3215 89
imp 3194 3216
imp 3217 89
imp 3218 89
imp 3193 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3193 2274
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 104
imp 3224 3230
+ 1117 1034
= 231 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 3180
+ 3232 1
= 3238 51
imp 3239 89
all 3240
imp 3241 89
imp 3242 191
imp 3243 89
imp 3237 3244
imp 3245 89
imp 2310 303
imp 2354 1614
imp 3248 89
imp 3249 89
imp 1584 3250
imp 3251 89
imp 3252 89
imp 2318 3253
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
imp 2316 3267
imp 3268 89
imp 3247 3269
imp 3270 89
imp 3271 89
imp 3246 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3246 2379
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 104
imp 3277 3283
all 3284
+ 1260 127
= 231 3286
imp 3287 89
all 3288
imp 3289 89
= 231 1753
imp 3290 3291
+ 3286 1
= 3293 51
imp 3294 89
all 3295
imp 3296 89
imp 3297 191
imp 3298 89
imp 3292 3299
imp 3300 89
imp 3301 1639
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3301 1714
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 104
imp 3306 3312
all 3313
all 3314
spec 1724 553 2046
spec 3315 247 3316
spec 3285 1 3317
spec 3231 17 3318
mp 1808 3319 2046
mp 3179 3320 2046
refl 1
law 3322
subst 3148 1 17 3321 3323
refl 314
law 3325
subst 3147 17 1 3324 3326
subst 3058 112 5 3145 3327
subst 3057 59 314 3328 2046
intro 3329
mp 1809 2046 2046
intro 3331
intro 3332
mp 1811 2046 3333
intro 3334
dne 3335
mp 1809 3330 3336
intro 3337
mp 1808 2046 2046
intro 3339
intro 3340
mp 1811 2046 3341
intro 3342
dne 3343
mp 1808 3338 3344
intro 3345
mp 1812 2046 2046
intro 3347
intro 3348
mp 1814 2046 3349
intro 3350
dne 3351
mp 1812 3346 3352
intro 3353
mp 1330 2046 2046
intro 3355
intro 3356
mp 1814 2046 3357
intro 3358
dne 3359
mp 1330 3354 3360
intro 3361
mp 1815 3362 2046
mp 3056 2046 3363
intro 3364
gen 3365
mp 1817 2046 3366
intro 3367
dne 3368
mp 3055 2046 3369
intro 3370
gen 3371
mp 1820 2046 3372
intro 3373
dne 3374
intro 3375
intro 3376
intro 3377
gen 3378
gen 3379
gen 3380
gen 3381
gen 3382
mp 1942 3054 3383
intro 3384
imp 917 1965
= 1867 247
imp 2421 2810
imp 3388 89
imp 3389 89
imp 3387 3390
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
imp 3401 89
all 3402
imp 3403 89
imp 2935 3404
imp 3405 89
imp 3386 3406
imp 3407 89
imp 917 191
imp 1903 1353
imp 3410 89
imp 3411 89
imp 2421 3412
imp 3413 89
imp 3414 89
imp 3387 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 2935 3429
imp 3430 89
imp 3409 3431
imp 3432 89
= 112 1
imp 3433 3434
imp 3408 3435
= 269 553
imp 3437 89
all 3438
imp 3439 89
imp 3440 304
= 1111 112
imp 3442 89
all 3443
imp 3444 89
= 1116 553
imp 1193 1458
imp 3447 89
imp 3448 89
imp 1295 3449
imp 3450 89
imp 3451 89
imp 3446 3452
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
imp 3445 3466
imp 3467 89
imp 3441 3468
imp 3469 89
imp 3440 191
imp 1193 1353
imp 3472 89
imp 3473 89
imp 1295 3474
imp 3475 89
imp 3476 89
imp 3446 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3445 3491
imp 3492 89
imp 3471 3493
imp 3494 89
imp 3495 104
imp 3470 3496
all 3497
spec 1512 1 2046
spec 1511 112 3499
spec 3498 17 3500
spec 3436 5 3501
mp 1638 3502 2046
imp 283 303
imp 1903 1614
imp 3505 89
imp 3506 89
imp 1584 3507
imp 3508 89
imp 3509 89
imp 1868 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 1866 3524
imp 3525 89
imp 3504 3526
imp 3527 89
imp 3528 89
imp 1860 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 1732 89
all 3535
imp 3536 89
imp 3537 1847
+ 1731 1
= 3539 51
imp 3540 89
all 3541
imp 3542 89
imp 3543 191
imp 3544 89
imp 3538 3545
imp 3546 89
imp 2149 1965
imp 1193 2807
imp 3549 89
imp 3550 89
imp 1584 3551
imp 3552 89
imp 3553 89
imp 2155 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 2154 3568
imp 3569 89
imp 3548 3570
imp 3571 89
imp 3572 89
imp 3547 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 1860 3528
imp 3578 3579
imp 1746 303
imp 1778 1614
imp 3582 89
imp 3583 89
imp 1584 3584
imp 3585 89
imp 3586 89
imp 1754 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 1752 3601
imp 3602 89
imp 3581 3603
imp 3604 89
imp 3605 89
imp 1742 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 2149 304
imp 1584 3449
imp 3613 89
imp 3614 89
imp 2155 3615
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
imp 3626 89
all 3627
imp 3628 89
imp 2154 3629
imp 3630 89
imp 3612 3631
imp 3632 89
imp 3547 3633
imp 3611 3634
all 3635
+ 1034 127
= 231 3637
imp 3638 89
all 3639
imp 3640 89
= 231 1867
imp 3641 3642
+ 3637 1
= 3644 51
imp 3645 89
all 3646
imp 3647 89
imp 3648 191
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 1639
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3642 89
all 3658
imp 3659 89
+ 590 17
= 231 3661
imp 3660 3662
+ 1867 1
= 3664 51
imp 3665 89
all 3666
imp 3667 89
imp 3668 191
imp 3669 89
imp 3663 3670
imp 3671 89
imp 3672 1682
imp 3657 3673
all 3674
all 3675
spec 1687 127 2046
spec 3676 112 3677
spec 3636 5 3678
spec 3580 1 3679
mp 3534 3680 2046
mp 1547 3681 2046
mp 1713 3503 3682
intro 3683
mp 1638 2046 2046
intro 3685
intro 3686
mp 1640 2046 3687
intro 3688
dne 3689
mp 1638 3684 3690
intro 3691
mp 1547 2046 2046
intro 3693
intro 3694
mp 1640 2046 3695
intro 3696
dne 3697
mp 1547 3692 3698
intro 3699
mp 1641 3700 2046
mp 37 2046 3701
intro 3702
gen 3703
mp 1643 2046 3704
intro 3705
dne 3706
intro 3707
intro 3708
gen 3709
gen 3710
gen 3711
gen 3712
mp 1725 3385 3713
intro 3714
= 169 127
imp 3716 89
all 3717
imp 3718 89
imp 3719 303
= 128 17
imp 3721 89
all 3722
imp 3723 89
= 1549 247
imp 2421 1617
imp 3726 89
imp 3727 89
imp 3725 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3724 3742
imp 3743 89
imp 3720 3744
imp 3745 89
imp 283 1965
imp 1584 2810
imp 3748 89
imp 3749 89
imp 1868 3750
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
imp 1866 3764
imp 3765 89
imp 3747 3766
imp 3767 89
= 2878 1536
imp 1535 3769
imp 1543 304
imp 3771 89
imp 3770 3772
imp 3773 89
= 2878 1531
imp 1850 3775
imp 1856 304
imp 3777 89
imp 3776 3778
imp 3779 89
imp 1860 104
imp 3780 3781
= 2878 1846
imp 3537 3783
imp 3543 304
imp 3785 89
imp 3784 3786
imp 3787 89
imp 3547 104
imp 3788 3789
all 3790
= 113 1726
imp 3792 89
all 3793
imp 3794 89
= 18 1731
imp 3795 3796
= 1734 112
imp 3798 89
all 3799
imp 3800 89
imp 3801 304
imp 3802 89
imp 3797 3803
imp 3804 89
= 25 1731
imp 3795 3806
imp 3801 191
imp 3808 89
imp 3807 3809
imp 3810 89
imp 3811 104
imp 3805 3812
all 3813
all 3814
spec 1529 1536 2046
spec 3815 51 3816
spec 3791 1 3817
spec 3782 5 3818
mp 1547 3819 2046
mp 3774 3820 2046
subst 3768 1 5 3821 2046
intro 3822
mp 1638 3823 3690
intro 3824
mp 1547 3825 3698
intro 3826
mp 1641 3827 2046
mp 3746 2046 3828
intro 3829
gen 3830
mp 1643 2046 3831
intro 3832
dne 3833
intro 3834
intro 3835
gen 3836
gen 3837
gen 3838
gen 3839
mp 1688 3715 3840
intro 3841
imp 132 89
= 18 25
+ 1 112
= 3845 13
imp 3846 290
all 3847
spec 46 5 2046
spec 3848 1 3849
spec 44 17 3850
= 1648 1
= 1 135
imp 1866 89
= 8 247
imp 3855 89
all 3856
imp 3857 89
imp 3854 3858
spec 206 112 2046
spec 3859 17 3860
mp 3843 3861 2046
mp 1391 2975 3862
refl 25
law 3864
subst 3853 25 112 3863 3865
mp 1515 2046 2046
intro 3867
intro 3868
mp 1518 2046 3869
intro 3870
dne 3871
mp 1391 3872 3862
subst 3852 112 25 3866 3873
mp 3844 3851 3874
mp 104 2046 3875
intro 3876
mp 1521 2046 2046
intro 3878
intro 3879
mp 1523 2046 3880
intro 3881
dne 3882
mp 132 3883 2046
subst 3148 1 0 3884 3323
mp 1516 2046 2046
intro 3886
intro 3887
mp 1518 2046 3888
intro 3889
dne 3890
mp 132 3891 2046
subst 291 0 1 3885 3892
mp 104 2046 3893
intro 3894
mp 3843 3877 3895
intro 3896
dne 3897
intro 3898
intro 3899
gen 3900
gen 3901
gen 3902
gen 3903
mp 1530 3842 3904
intro 3905
imp 1386 89
= 1127 5
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3912 3858
spec 715 112 2046
spec 3913 17 3914
mp 3907 3915 2046
imp 2118 89
all 3917
spec 1101 127 2046
= 112 17
= 127 112
imp 1227 89
all 3922
spec 1101 17 2046
= 247 127
= 69 193
imp 3926 89
all 3927
= 59 0
imp 3929 89
spec 198 59 2046
= 0 59
= 0 1
imp 3933 89
imp 235 3934
spec 189 0 2046
spec 3935 59 3936
= 231 148
imp 3938 89
all 3939
imp 3940 89
imp 235 3941
imp 309 3942
spec 646 5 2046
spec 3943 1 3944
imp 3134 235
spec 682 553 2046
spec 3946 5 3947
mp 1452 3948 2046
mp 639 3945 3949
= 269 1559
imp 3951 89
all 3952
imp 3953 89
+ 1564 112
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3954 3960
imp 3961 89
imp 3962 89
imp 1557 3963
imp 3964 89
imp 3965 89
imp 470 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 235
spec 682 112 2046
spec 3975 1 3976
mp 1227 3977 2046
mp 235 3950 3978
mp 643 3937 3979
= 1 69
refl 59
law 3982
subst 3981 59 0 2046 3983
mp 3932 3980 3984
intro 3985
mp 3930 3931 3986
= 553 247
* 553 193
* 247 193
= 3989 3990
* 590 193
= 3992 3989
= 590 553
imp 3993 3994
* 1001 193
= 3996 221
= 1001 5
imp 3997 3998
all 3999
spec 229 553 2046
spec 4000 247 4001
spec 3995 1 4002
* 590 1
* 553 1
= 4004 4005
* 590 314
= 4007 1
* 69 553
* 247 69
* 314 590
= 4011 1
* 69 247
* 314 553
= 4014 1
* 17 247
* 5 4016
* 553 314
= 1 4018
= 4018 1
* 5 17
* 247 4021
* 17 112
* 553 4023
= 4024 1
* 247 17
* 5 4026
* 553 112
* 17 4028
= 4029 70
* 1 553
= 4005 4031
spec 66 247 2046
spec 4032 17 4033
refl 4027
law 4035
subst 4030 4026 4016 4034 4036
* 5 247
* 4038 17
* 17 553
* 4040 1
* 17 4005
= 4041 4042
* 148 1
* 112 59
= 4044 4045
all 4046
spec 86 5 2046
spec 4047 247 4048
spec 4043 17 4049
* 247 5
* 4051 17
* 553 17
* 4053 112
* 1 112
= 4054 4055
spec 4032 5 4033
refl 4052
law 4058
subst 4056 4051 4038 4057 4059
= 1 4054
* 4053 1
* 553 70
= 4062 4063
* 590 5
* 4065 1
* 590 59
= 4066 4067
all 4068
spec 86 247 2046
spec 4069 5 4070
spec 4064 17 4071
subst 4061 4052 4022 4072 4059
subst 4025 4052 4039 4060 4073
subst 4025 4039 4027 4050 4074
subst 4025 4027 4017 4037 4075
= 4018 4005
= 729 4055
spec 66 17 2046
spec 4078 5 4079
refl 4010
law 4081
subst 4077 69 4021 4080 4082
subst 4020 4022 4017 4076 4083
subst 4019 4010 4017 4084 4082
* 4021 247
* 4023 1
* 17 729
= 4087 4088
spec 4047 17 4048
spec 4089 247 4090
= 4014 4031
refl 4013
law 4093
subst 4092 69 4021 4080 4094
subst 4015 4086 4017 4091 4095
subst 4015 4017 4010 4085 4096
= 1 4014
= 3060 1878
imp 4099 89
all 4100
imp 4101 89
+ 1883 553
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 1875 4111
imp 4112 89
imp 4113 89
imp 470 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
+ 590 127
= 4123 1001
+ 1268 1
= 4125 1001
imp 4126 89
all 4127
imp 4128 89
= 247 0
imp 4129 4130
= 2207 1034
imp 4132 89
all 4133
imp 4134 89
= 2212 1165
= 1127 2329
imp 4137 89
all 4138
imp 4139 89
+ 2334 247
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4148 89
imp 2326 4149
imp 4150 89
imp 4151 89
imp 470 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
* 59 1034
= 4161 17
imp 4162 89
imp 1227 4163
imp 4164 89
imp 4165 89
imp 2249 4166
imp 4167 89
imp 4168 89
imp 4160 4169
imp 4170 89
imp 4171 89
imp 4136 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4135 4186
imp 4187 89
imp 4131 4188
imp 4189 89
+ 1401 1
= 4191 1034
imp 4192 89
all 4193
imp 4194 89
= 553 0
imp 4195 4196
= 2312 1117
imp 4198 89
all 4199
imp 4200 89
= 2317 1128
= 1127 2482
imp 4203 89
all 4204
imp 4205 89
+ 2487 247
= 17 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4206 4212
imp 4213 89
imp 4214 89
imp 2479 4215
imp 4216 89
imp 4217 89
imp 470 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
* 59 1117
= 4227 17
imp 4228 89
imp 1227 4229
imp 4230 89
imp 4231 89
imp 2354 4232
imp 4233 89
imp 4234 89
imp 4226 4235
imp 4236 89
imp 4237 89
imp 4202 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4201 4252
imp 4253 89
imp 4197 4254
imp 4255 89
+ 1001 247
= 4257 1034
= 1104 1168
imp 4259 89
all 4260
imp 4261 89
+ 1173 590
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
imp 1164 4271
imp 4272 89
imp 4273 89
imp 470 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
* 729 553
= 4283 127
imp 2118 4284
imp 4122 4285
imp 4282 4286
imp 4258 4287
imp 4256 4288
+ 1876 1
= 4290 1117
imp 4291 89
all 4292
imp 4293 89
= 590 0
imp 4294 4295
= 2465 1260
imp 4297 89
all 4298
imp 4299 89
= 2470 1157
= 1127 2593
imp 4302 89
all 4303
imp 4304 89
+ 2598 247
= 17 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4305 4311
imp 4312 89
imp 4313 89
imp 2590 4314
imp 4315 89
imp 4316 89
imp 470 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
* 59 1260
= 4326 17
imp 4327 89
imp 1227 4328
imp 4329 89
imp 4330 89
imp 2507 4331
imp 4332 89
imp 4333 89
imp 4325 4334
imp 4335 89
imp 4336 89
imp 4301 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4300 4351
imp 4352 89
imp 4296 4353
imp 4354 89
+ 1034 553
= 4356 1117
+ 1303 1
= 4358 1131
imp 4359 89
all 4360
imp 4361 89
+ 1136 1001
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4362 4368
imp 4369 89
imp 4370 89
imp 1126 4371
imp 4372 89
imp 4373 89
imp 470 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
= 2802 247
imp 3108 4383
imp 1193 4384
imp 4382 4385
imp 4357 4386
imp 4355 4387
all 4388
+ 1166 1
= 4390 1260
imp 4391 89
all 4392
imp 4393 89
= 1001 0
imp 4394 4395
= 2576 1165
imp 4397 89
all 4398
imp 4399 89
= 2581 1119
v n20
= 169 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 494
all 4407
all 4408
s 2472
* 4410 5
s 4411
= 1127 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 247
= 17 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
imp 4425 89
imp 4409 4426
imp 4427 89
imp 4428 89
imp 470 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
* 59 1165
= 4438 17
imp 4439 89
imp 1227 4440
imp 4441 89
imp 4442 89
imp 2618 4443
imp 4444 89
imp 4445 89
imp 4437 4446
imp 4447 89
imp 4448 89
imp 4401 4449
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
imp 4460 89
all 4461
imp 4462 89
imp 4400 4463
imp 4464 89
imp 4396 4465
imp 4466 89
+ 1117 590
= 4468 1260
= 1127 2224
imp 4470 89
all 4471
imp 4472 89
+ 2229 247
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 89
imp 2221 4482
imp 4483 89
imp 4484 89
imp 470 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 3134 1229
imp 1778 4494
imp 4493 4495
imp 4469 4496
imp 4467 4497
all 4498
all 4499
+ 1129 1
= 4501 1165
imp 4502 89
all 4503
imp 4504 89
= 1034 0
imp 4505 4506
+ 1165 1
= 4508 1128
imp 4509 89
all 4510
imp 4511 89
+ 1119 112
= 4513 2214
v n21
= 169 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 494
all 4520
all 4521
s 2583
* 4523 5
s 4524
= 1127 4525
imp 4526 89
all 4527
imp 4528 89
* 1 4525
+ 4530 247
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4529 4536
imp 4537 89
imp 4538 89
imp 4522 4539
imp 4540 89
imp 4541 89
imp 470 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
= 246 4412
imp 4551 89
all 4552
imp 4553 89
+ 4417 127
= 17 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4554 4560
imp 4561 89
imp 4562 89
imp 4409 4563
imp 4564 89
imp 4565 89
imp 470 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
* 59 1128
= 4575 17
imp 4576 89
imp 1227 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 89
imp 4550 4583
imp 4584 89
imp 4585 89
imp 4514 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4512 4600
imp 4601 89
imp 4507 4602
imp 4603 89
imp 1227 4162
imp 2249 4605
imp 4160 4606
imp 4136 4607
imp 4604 4608
all 4609
all 4610
all 4611
+ 2222 1
= 4613 1128
imp 4614 89
all 4615
imp 4616 89
imp 4617 1109
+ 1128 1
= 4619 1157
imp 4620 89
all 4621
imp 4622 89
+ 2214 112
= 4624 2319
v n22
= 169 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 494
all 4631
all 4632
s 4402
* 4634 5
s 4635
= 1127 4636
imp 4637 89
all 4638
imp 4639 89
* 1 4636
+ 4641 247
= 17 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4640 4647
imp 4648 89
imp 4649 89
imp 4633 4650
imp 4651 89
imp 4652 89
imp 470 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
= 246 4525
imp 4662 89
all 4663
imp 4664 89
+ 4530 127
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
imp 4673 89
imp 4522 4674
imp 4675 89
imp 4676 89
imp 470 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 1233
imp 4686 89
imp 4687 89
imp 4661 4688
imp 4689 89
imp 4690 89
imp 4625 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4623 4705
imp 4706 89
imp 4618 4707
imp 4708 89
imp 2354 1333
imp 4226 4710
imp 4202 4711
imp 4709 4712
all 4713
all 4714
all 4715
all 4716
+ 2327 1
= 4718 553
imp 4719 89
all 4720
imp 4721 89
imp 4722 1109
= 1111 1119
imp 4724 89
all 4725
imp 4726 89
= 1116 2472
v n23
= 169 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 494
all 4734
all 4735
s 4515
* 4737 5
s 4738
= 1127 4739
imp 4740 89
all 4741
imp 4742 89
* 1 4739
+ 4744 247
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4743 4750
imp 4751 89
imp 4752 89
imp 4736 4753
imp 4754 89
imp 4755 89
imp 470 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 1236
imp 4765 89
imp 4766 89
imp 4728 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4727 4781
imp 4782 89
imp 4723 4783
imp 4784 89
= 1258 1157
imp 4325 1334
imp 4786 4787
imp 4785 4788
all 4789
all 4790
all 4791
all 4792
all 4793
spec 1343 1001 2046
spec 4794 590 4795
spec 4717 247 4796
spec 4612 127 4797
spec 4500 112 4798
spec 4389 17 4799
spec 4289 5 4800
mp 4190 4801 2046
mp 4124 4802 2046
mp 4122 4803 2046
mp 1428 4804 2046
mp 2094 4805 2046
subst 4098 4013 112 4806 4094
subst 1994 4013 4010 4097 4807
imp 4129 4196
imp 2249 4232
imp 4810 89
imp 4811 89
imp 4160 4812
imp 4813 89
imp 4814 89
imp 4136 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4135 4829
imp 4830 89
imp 4809 4831
imp 4832 89
imp 4195 4295
imp 2354 4331
imp 4835 89
imp 4836 89
imp 4226 4837
imp 4838 89
imp 4839 89
imp 4202 4840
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
imp 4201 4854
imp 4855 89
imp 4834 4856
imp 4857 89
* 729 590
= 4859 127
imp 2118 4860
imp 4122 4861
imp 4282 4862
imp 4258 4863
imp 4858 4864
imp 4294 4395
imp 2507 4443
imp 4867 89
imp 4868 89
imp 4325 4869
imp 4870 89
imp 4871 89
imp 4301 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4300 4886
imp 4887 89
imp 4866 4888
imp 4889 89
= 1228 247
imp 3108 4891
imp 1193 4892
imp 4382 4893
imp 4357 4894
imp 4890 4895
all 4896
imp 4394 4506
imp 2618 4580
imp 4899 89
imp 4900 89
imp 4437 4901
imp 4902 89
imp 4903 89
imp 4401 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4400 4918
imp 4919 89
imp 4898 4920
imp 4921 89
imp 3134 4162
imp 1778 4923
imp 4493 4924
imp 4469 4925
imp 4922 4926
all 4927
all 4928
= 1117 0
imp 4505 4930
* 59 1157
= 4932 17
imp 4933 89
imp 1227 4934
imp 4935 89
imp 4936 89
imp 4574 4937
imp 4938 89
imp 4939 89
imp 4550 4940
imp 4941 89
imp 4942 89
imp 4514 4943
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
imp 4954 89
all 4955
imp 4956 89
imp 4512 4957
imp 4958 89
imp 4931 4959
imp 4960 89
imp 1227 4228
imp 2249 4962
imp 4160 4963
imp 4136 4964
imp 4961 4965
all 4966
all 4967
all 4968
spec 4717 553 4796
spec 4969 127 4970
spec 4929 112 4971
spec 4897 17 4972
spec 4865 5 4973
mp 4833 4974 2046
mp 4124 4975 2046
mp 4122 4976 2046
mp 1428 4977 2046
mp 2094 4978 2046
subst 4012 112 4010 4808 4979
* 5 4040
= 1 4011
* 4021 553
spec 4089 553 4090
* 1 590
= 4011 4985
refl 4009
law 4987
subst 4986 69 4021 4080 4988
subst 4012 4983 4981 4984 4989
subst 4982 4009 4981 4990 4988
* 553 4021
* 590 4023
= 4993 1
* 5 4053
* 590 112
* 17 4996
= 4997 70
= 4004 4985
spec 66 553 2046
spec 4999 17 5000
refl 4995
law 5002
subst 4998 4053 4040 5001 5003
* 5 553
* 5005 17
* 17 590
* 5007 1
* 17 4004
= 5008 5009
spec 4047 553 4048
spec 5010 17 5011
* 553 5
* 5013 17
* 590 17
* 5015 112
= 5016 4055
spec 4999 5 5000
refl 5014
law 5019
subst 5017 5013 5005 5018 5020
= 1 5016
* 5015 1
* 590 70
= 5023 5024
* 1001 5
* 5026 1
* 1001 59
= 5027 5028
all 5029
spec 86 553 2046
spec 5030 5 5031
spec 5025 17 5032
subst 5022 5014 4992 5033 5020
subst 4994 5014 5006 5021 5034
subst 4994 5006 4995 5012 5035
subst 4994 4995 4981 5004 5036
= 4007 4004
* 553 69
refl 5039
law 5040
subst 5038 69 4021 4080 5041
subst 4008 4992 4981 5037 5042
subst 4008 4981 4009 4991 5043
subst 4008 4009 4010 4980 5044
subst 4006 69 193 2046 5045
mp 3991 4003 5046
mp 3988 2046 5047
intro 5048
gen 5049
mp 3928 3987 5050
intro 5051
dne 5052
mp 3925 2046 5053
intro 5054
gen 5055
mp 3923 3924 5056
intro 5057
dne 5058
mp 3921 2046 5059
intro 5060
gen 5061
mp 3918 3919 5062
intro 5063
dne 5064
mp 3920 2046 5065
intro 5066
gen 5067
mp 3918 3919 5068
intro 5069
dne 5070
mp 37 2046 5071
intro 5072
gen 5073
mp 1390 3916 5074
intro 5075
dne 5076
mp 104 2046 5077
intro 5078
= 1127 127
imp 5080 89
all 5081
imp 5082 89
imp 5083 191
= 1549 1001
= 1127 1878
imp 5086 89
all 5087
imp 5088 89
+ 1883 247
= 17 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5089 5095
imp 5096 89
imp 5097 89
imp 1875 5098
imp 5099 89
imp 5100 89
imp 470 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 1608 1353
imp 5110 89
imp 5111 89
imp 5109 5112
imp 5113 89
imp 5114 89
imp 5085 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 2948 5129
imp 5130 89
imp 5084 5131
imp 5132 89
imp 5133 191
imp 5083 5134
= 3060 17
imp 5136 89
all 5137
imp 5138 89
imp 5139 191
= 25 553
imp 5141 89
all 5142
imp 5143 89
= 1258 1034
= 1127 1168
imp 5146 89
all 5147
imp 5148 89
+ 1173 247
= 17 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5149 5155
imp 5156 89
imp 5157 89
imp 1164 5158
imp 5159 89
imp 5160 89
imp 470 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 1356
imp 5170 89
imp 5171 89
imp 5145 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5144 5186
imp 5187 89
imp 5140 5188
imp 5189 89
imp 5190 191
imp 5139 5191
all 5192
spec 1381 112 2046
spec 5193 17 5194
spec 5135 1 5195
mp 1386 5196 2046
mp 1507 5197 2046
subst 3148 1 0 5198 3323
spec 5135 5 5195
mp 1386 5200 2046
mp 1482 5201 2046
subst 291 0 1 5199 5202
mp 104 2046 5203
intro 5204
mp 3907 5079 5205
intro 5206
dne 5207
intro 5208
intro 5209
gen 5210
gen 5211
gen 5212
gen 5213
mp 1513 3906 5214
intro 5215
mp 1349 2046 2046
intro 5217
intro 5218
mp 1376 2046 5219
intro 5220
dne 5221
mp 1348 5222 2046
intro 5223
intro 5224
gen 5225
gen 5226
gen 5227
mp 1382 5216 5228
intro 5229
mp 1254 2046 2046
intro 5231
intro 5232
mp 1256 2046 5233
intro 5234
dne 5235
spec 1113 112 2046
mp 1259 5237 2046
intro 5238
mp 1115 5236 5239
= 4013 112
= 4014 127
* 274 590
= 5243 247
* 247 127
* 5245 1001
= 5246 553
* 553 247
* 5248 1034
= 5249 1
= 1 590
= 4125 1131
imp 5252 89
all 5253
imp 5254 89
+ 1136 1034
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 89
imp 1126 5264
imp 5265 89
imp 5266 89
imp 470 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
= 4191 2224
imp 5276 89
all 5277
imp 5278 89
+ 2229 1117
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 2221 5288
imp 5289 89
imp 5290 89
imp 470 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
= 269 2224
imp 5300 89
all 5301
imp 5302 89
+ 2229 112
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 2221 5312
imp 5313 89
imp 5314 89
imp 470 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
= 590 1
imp 5323 5324
imp 5299 5325
= 269 2329
imp 5327 89
all 5328
imp 5329 89
+ 2334 112
= 17 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 5338 89
imp 2326 5339
imp 5340 89
imp 5341 89
imp 470 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 104
imp 2354 5351
all 5352
spec 711 1117 2046
spec 5353 553 5354
spec 5326 17 5355
mp 5275 5356 2046
mp 1156 5357 2046
refl 553
law 5359
subst 5251 553 17 5358 5360
* 1 247
* 5362 1034
= 5363 112
= 1 553
= 4358 1168
imp 5366 89
all 5367
imp 5368 89
+ 1173 1001
= 17 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 5377 89
imp 1164 5378
imp 5379 89
imp 5380 89
imp 470 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
= 269 1131
imp 5390 89
all 5391
imp 5392 89
+ 1136 112
= 17 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 89
imp 1126 5402
imp 5403 89
imp 5404 89
imp 470 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
= 553 1
imp 5413 5414
imp 5275 5415
imp 5323 104
imp 2249 5417
all 5418
spec 711 1034 2046
spec 5419 247 5420
spec 5416 5 5421
mp 5389 5422 2046
mp 1193 5423 2046
refl 247
law 5425
subst 5365 247 5 5424 5426
* 70 1034
= 5428 112
= 1 247
= 1104 1403
imp 5431 89
all 5432
imp 5433 89
+ 1408 590
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 1400 5443
imp 5444 89
imp 5445 89
imp 470 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
= 4358 1878
imp 5455 89
all 5456
imp 5457 89
+ 1883 1001
= 17 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
imp 5466 89
imp 1875 5467
imp 5468 89
imp 5469 89
imp 470 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
= 269 1878
imp 5479 89
all 5480
imp 5481 89
+ 1883 112
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 89
imp 1875 5491
imp 5492 89
imp 5493 89
imp 470 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 3057
imp 5478 5503
= 269 1168
imp 5505 89
all 5506
imp 5507 89
+ 1173 112
= 17 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5516 89
imp 1164 5517
imp 5518 89
imp 5519 89
imp 470 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 104
imp 1193 5529
all 5530
spec 711 590 2046
spec 5531 127 5532
spec 5504 1 5533
mp 5454 5534 2046
imp 917 494
all 5536
all 5537
* 268 5
s 5539
= 246 5540
imp 5541 89
all 5542
imp 5543 89
* 1 5540
+ 5545 127
= 17 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5544 5551
imp 5552 89
imp 5553 89
imp 5538 5554
imp 5555 89
imp 5556 89
imp 470 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
+ 1034 590
= 1116 5566
+ 1 127
+ 1 1001
= 5568 5569
= 127 1001
imp 5570 5571
= 2887 13
= 247 5
imp 5573 5574
all 5575
spec 46 112 2046
spec 5576 590 5577
spec 5572 1034 5578
+ 1117 127
= 5580 1
+ 1117 1001
= 1 5582
refl 5566
law 5584
subst 5583 5566 1117 2046 5585
subst 5581 1117 5566 5586 2046
mp 5567 5579 5587
subst 5565 112 590 5588 2046
mp 3134 5535 5589
refl 127
law 5591
subst 5430 127 1 5590 5592
subst 5429 1 127 5593 2046
subst 5364 5 247 5427 5594
subst 5250 17 553 5361 5595
intro 5596
mp 1229 2046 2046
intro 5598
intro 5599
mp 1231 2046 5600
intro 5601
dne 5602
mp 1229 5597 5603
intro 5604
mp 1227 2046 2046
intro 5606
intro 5607
mp 1231 2046 5608
intro 5609
dne 5610
mp 1227 5605 5611
intro 5612
mp 1232 2046 2046
intro 5614
intro 5615
mp 1234 2046 5616
intro 5617
dne 5618
mp 1232 5613 5619
intro 5620
mp 1193 2046 2046
intro 5622
intro 5623
mp 1234 2046 5624
intro 5625
dne 5626
mp 1193 5621 5627
intro 5628
mp 1235 2046 2046
intro 5630
intro 5631
mp 1237 2046 5632
intro 5633
dne 5634
mp 1235 5629 5635
intro 5636
mp 1156 2046 2046
intro 5638
intro 5639
mp 1237 2046 5640
intro 5641
dne 5642
mp 1156 5637 5643
intro 5644
mp 1238 2046 2046
intro 5646
intro 5647
mp 1240 2046 5648
intro 5649
dne 5650
mp 1238 5645 5651
intro 5652
mp 1118 2046 2046
intro 5654
intro 5655
mp 1240 2046 5656
intro 5657
dne 5658
mp 1118 5653 5659
intro 5660
mp 1241 5661 2046
mp 5247 2046 5662
intro 5663
gen 5664
mp 1243 2046 5665
intro 5666
dne 5667
mp 5244 2046 5668
intro 5669
gen 5670
mp 1246 2046 5671
intro 5672
dne 5673
mp 5242 2046 5674
intro 5675
gen 5676
mp 1249 2046 5677
intro 5678
dne 5679
mp 5241 2046 5680
intro 5681
gen 5682
mp 1252 5240 5683
intro 5684
dne 5685
intro 5686
intro 5687
intro 5688
intro 5689
intro 5690
gen 5691
gen 5692
gen 5693
gen 5694
gen 5695
gen 5696
gen 5697
mp 1344 5230 5698
intro 5699
imp 589 89
all 5701
imp 5702 89
imp 1101 5703
all 5704
imp 521 89
all 5706
imp 5707 89
ind 1101
spec 5706 51 2046
mp 728 5710 2046
intro 5711
mp 5708 5709 5712
= 169 1103
imp 5714 89
all 5715
imp 5716 89
imp 5717 494
all 5718
all 5719
s 248
* 5721 5
s 5722
= 269 5723
imp 5724 89
all 5725
imp 5726 89
* 1 5723
+ 5728 112
= 17 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5727 5734
imp 5735 89
imp 5736 89
imp 5720 5737
imp 5738 89
imp 5739 89
imp 470 5740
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
spec 5749 58 2046
* 248 112
s 5753
+ 5754 1
= 5755 5723
imp 5756 89
all 5757
imp 5758 89
+ 5728 5753
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5759 5765
imp 5766 89
imp 5767 89
imp 5720 5768
imp 5769 89
imp 5770 89
imp 470 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 624 5779
spec 1097 5 2046
spec 5780 1 5781
mp 680 5782 2046
mp 1095 5752 5783
intro 5784
mp 5751 2046 5785
intro 5786
gen 5787
mp 1100 2046 5788
intro 5789
dne 5790
intro 5791
gen 5792
mp 5705 5713 5793
mp 1102 5700 5794
intro 5795
* 248 127
s 5797
+ 5798 1
= 5799 5723
imp 5800 89
all 5801
imp 5802 89
+ 5728 5797
= 17 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5803 5809
imp 5810 89
imp 5811 89
imp 5720 5812
imp 5813 89
imp 5814 89
imp 470 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
= 169 1303
imp 5824 89
all 5825
imp 5826 89
imp 5827 494
all 5828
all 5829
* 554 247
s 5831
+ 5832 1
s 554
* 5834 5
s 5835
= 5833 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 5831
= 17 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
imp 5849 89
imp 5830 5850
imp 5851 89
imp 5852 89
imp 470 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
= 7 810
imp 5862 89
all 5863
imp 5864 89
* 1 810
+ 5866 5
= 553 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
imp 5874 405
imp 5827 5875
all 5876
all 5877
imp 5878 89
imp 5849 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
s 1103
* 5887 5
s 5888
= 269 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 112
= 17 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
= 169 1268
imp 5903 89
all 5904
imp 5905 89
imp 932 405
imp 5906 5907
all 5908
all 5909
imp 5910 89
imp 5902 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
* 268 17
= 1034 1003
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 1000 5925
imp 5926 89
imp 5927 405
imp 651 5928
all 5929
all 5930
imp 5931 89
imp 668 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
all 5940
all 5941
spec 1026 5 2046
spec 5942 1 5943
spec 1024 268 5944
spec 5919 5920 5945
imp 5906 494
all 5947
all 5948
* 1103 553
s 5950
+ 5951 1
= 5952 5889
imp 5953 89
all 5954
imp 5955 89
+ 5894 5950
= 17 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5956 5962
imp 5963 89
imp 5964 89
imp 5949 5965
imp 5966 89
imp 5967 89
imp 470 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
= 169 1401
imp 5977 89
all 5978
imp 5979 89
imp 5980 494
all 5981
all 5982
* 1303 590
s 5984
+ 5985 1
s 1303
* 5987 5
s 5988
= 5986 5989
imp 5990 89
all 5991
imp 5992 89
* 1 5989
+ 5994 5984
= 17 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5993 6000
imp 6001 89
imp 6002 89
imp 5983 6003
imp 6004 89
imp 6005 89
imp 470 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
= 112 463
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 461 6019
imp 6020 89
= 247 398
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 396 6026
imp 6027 89
= 247 486
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 484 6033
imp 6034 89
imp 6028 6035
imp 5906 6036
all 6037
all 6038
= 112 5957
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 5956 6044
imp 6045 89
imp 6046 89
imp 6039 6047
imp 6048 89
imp 6049 89
imp 6021 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
spec 6012 5 2046
spec 6053 1 2046
* 51 112
s 6058
= 455 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 51
= 127 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
= 231 554
imp 6073 89
all 6074
imp 6075 89
= 231 1103
imp 6077 89
all 6078
imp 6079 89
* 51 127
s 6081
= 7 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 5
= 247 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
* 51 17
s 6096
= 7 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 5
= 112 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
imp 6095 6110
imp 6080 6111
spec 5877 0 2046
spec 6112 51 6113
spec 528 247 2046
mp 6076 6114 6115
mp 6072 6116 2046
mp 470 2046 6117
= 5 590
imp 6119 89
* 478 247
s 6121
= 477 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 475
= 553 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
+ 478 1
= 6136 1303
imp 6137 89
all 6138
imp 6139 89
s 268
+ 6141 1
= 6142 1268
imp 6143 89
all 6144
imp 6145 89
* 6141 553
s 6147
= 7 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 5
= 590 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
* 6141 127
s 6162
= 7 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 5
= 247 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
imp 6161 6176
imp 6146 6177
imp 1010 5874
imp 5980 6179
all 6180
spec 6181 6 2046
spec 6178 58 6182
= 269 5
imp 6184 89
all 6185
imp 6186 89
= 6142 6
imp 6188 89
all 6189
imp 6190 89
imp 6187 6191
spec 175 6 2046
spec 6192 590 6193
mp 1197 6194 2046
mp 6140 6183 6195
= 269 1034
imp 6197 89
all 6198
imp 6199 89
* 268 553
s 6201
= 7 6202
imp 6203 89
all 6204
imp 6205 89
* 1 6202
+ 6207 5
= 590 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6206 6213
imp 6214 89
+ 5540 1
= 6216 6148
imp 6217 89
all 6218
imp 6219 89
+ 6153 5539
= 590 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6215 6228
imp 6200 6229
* 478 590
s 6231
= 477 6232
imp 6233 89
all 6234
imp 6235 89
* 1 6232
+ 6237 475
= 1001 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6236 6243
imp 6244 89
imp 1010 6245
imp 1299 6246
all 6247
spec 6248 5 2046
spec 6230 1 6249
mp 1197 6250 2046
all 6181
= 169 1876
imp 6253 89
all 6254
imp 6255 89
imp 6256 1044
all 6257
all 6258
= 269 1268
imp 6260 89
all 6261
imp 6262 89
imp 446 6215
imp 6263 6264
imp 6259 6265
= 169 1166
imp 6267 89
all 6268
imp 6269 89
* 168 1034
s 6271
= 7 6272
imp 6273 89
all 6274
imp 6275 89
* 1 6272
+ 6277 5
= 1117 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6276 6283
imp 6284 89
imp 6285 1010
imp 6270 6286
all 6287
all 6288
imp 5874 1010
imp 5980 6290
imp 6289 6291
all 6292
* 168 1117
s 6294
= 7 6295
imp 6296 89
all 6297
imp 6298 89
* 1 6295
+ 6300 5
= 1260 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6299 6306
imp 6307 89
imp 6308 1043
imp 917 6309
all 6310
all 6311
imp 932 1043
imp 1051 6313
imp 6312 6314
all 6315
all 6316
* 168 1260
s 6318
= 7 6319
imp 6320 89
all 6321
imp 6322 89
* 1 6319
+ 6324 5
= 1165 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
= 1117 925
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 923 6337
imp 6338 89
imp 6332 6339
imp 917 6340
all 6341
all 6342
= 1001 973
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 971 6348
imp 6349 89
imp 6350 6285
imp 1051 6351
imp 6343 6352
all 6353
all 6354
all 6355
* 168 1165
s 6357
= 7 6358
imp 6359 89
all 6360
imp 6361 89
* 1 6358
+ 6363 5
= 1128 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6362 6369
imp 6370 89
imp 6371 932
imp 917 6372
all 6373
all 6374
imp 1058 6308
imp 1051 6376
imp 6375 6377
all 6378
all 6379
all 6380
all 6381
= 1157 1036
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 1033 6387
imp 6388 89
imp 6389 932
imp 917 6390
all 6391
all 6392
= 1165 925
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 923 6398
imp 6399 89
imp 1058 6400
imp 1051 6401
imp 6393 6402
all 6403
all 6404
all 6405
all 6406
all 6407
spec 1067 247 2046
spec 6408 127 6409
spec 6382 112 6410
spec 6356 17 6411
spec 6317 1103 6412
spec 6293 5 6413
spec 6266 1 6414
mp 6252 6415 2046
mp 5827 6416 2046
mp 405 6417 2046
mp 5874 6251 6418
mp 6135 6196 6419
intro 6420
= 25 1001
imp 6422 89
all 6423
imp 6424 89
imp 292 6187
imp 121 6426
spec 210 5 2046
spec 6427 590 6428
= 269 6
imp 6430 89
all 6431
imp 6432 89
imp 6433 121
spec 743 5 2046
spec 6434 590 6435
mp 5827 6436 2046
mp 6425 6429 6437
mp 6120 6438 2046
mp 1197 6421 6439
mp 493 2046 6440
intro 6441
* 6 17
s 6443
+ 6444 1
s 6
* 6446 127
s 6447
= 6445 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 6443
= 247 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
subst 3059 5 590 2046 3144
+ 1270 1
s 1268
* 6464 127
s 6465
= 6463 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 1269
= 247 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
* 1303 112
s 6480
= 7 6481
imp 6482 89
all 6483
imp 6484 89
* 1 6481
+ 6486 5
= 127 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6485 6492
imp 6493 89
= 1104 6481
imp 6495 89
all 6496
imp 6497 89
+ 6486 590
= 127 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
* 1268 127
s 6507
= 4358 6508
imp 6509 89
all 6510
imp 6511 89
* 1 6508
+ 6513 1001
= 247 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6512 6519
imp 6520 89
= 7 6508
imp 6522 89
all 6523
imp 6524 89
+ 6513 5
= 247 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6525 6531
imp 6532 89
imp 6533 5324
imp 6521 6534
* 1401 247
s 6536
= 169 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 17
= 553 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
= 7 6537
imp 6551 89
all 6552
imp 6553 89
+ 6542 5
= 553 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 104
imp 6550 6563
all 6564
= 169 6202
imp 6566 89
all 6567
imp 6568 89
+ 6207 17
= 590 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
imp 6215 104
imp 6577 6578
all 6579
all 6580
= 1001 427
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 425 6586
imp 6587 89
= 1001 439
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 438 6593
imp 6594 89
imp 6595 104
imp 6588 6596
all 6597
all 6598
all 6599
spec 452 112 2046
spec 6600 17 6601
spec 6581 590 6602
spec 6565 553 6603
spec 6535 1 6604
* 1303 247
s 6606
= 1104 6607
imp 6608 89
all 6609
imp 6610 89
* 1 6607
+ 6612 590
= 553 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
= 4358 1303
imp 6621 89
all 6622
imp 6623 89
= 4125 1268
imp 6625 89
all 6626
imp 6627 89
* 1268 553
s 6629
= 7 6630
imp 6631 89
all 6632
imp 6633 89
* 1 6630
+ 6635 5
= 590 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6634 6641
imp 6642 89
imp 6643 6533
imp 6628 6644
spec 6181 590 2046
spec 6645 553 6646
spec 92 1103 2046
mp 6624 6647 6648
mp 6620 6649 2046
mp 6506 6605 6650
= 169 850
imp 6652 89
all 6653
imp 6654 89
* 1 850
+ 6656 17
= 247 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
subst 6664 5 590 2046 2046
mp 6494 6651 6665
subst 6479 553 1 6666 2046
subst 6461 590 5 6462 6667
mp 493 2046 6668
intro 6669
mp 6120 6442 6670
intro 6671
dne 6672
intro 6673
intro 6674
gen 6675
gen 6676
mp 5830 2046 6677
mp 5849 6678 2046
intro 6679
mp 5852 6118 6680
intro 6681
mp 5855 6057 6682
intro 6683
mp 6055 6056 6684
intro 6685
intro 6686
mp 5878 2046 2046
intro 6688
intro 6689
mp 5880 2046 6690
intro 6691
dne 6692
mp 5878 6687 6693
intro 6694
mp 5849 2046 2046
intro 6696
intro 6697
mp 5880 2046 6698
intro 6699
dne 6700
mp 5849 6695 6701
intro 6702
mp 5881 6703 2046
mp 6014 2046 6704
intro 6705
gen 6706
mp 5883 2046 6707
intro 6708
dne 6709
mp 5976 2046 6710
intro 6711
gen 6712
mp 5886 5946 6713
intro 6714
dne 6715
intro 6716
mp 668 2046 2046
intro 6718
intro 6719
mp 670 2046 6720
intro 6721
dne 6722
mp 668 6717 6723
intro 6724
mp 654 2046 2046
intro 6726
intro 6727
mp 670 2046 6728
intro 6729
dne 6730
mp 654 6725 6731
intro 6732
mp 671 2046 2046
intro 6734
intro 6735
mp 673 2046 6736
intro 6737
dne 6738
mp 671 6733 6739
intro 6740
mp 470 2046 2046
intro 6742
intro 6743
mp 673 2046 6744
intro 6745
dne 6746
mp 470 6741 6747
intro 6748
mp 674 6749 2046
mp 5861 2046 6750
intro 6751
gen 6752
mp 676 2046 6753
intro 6754
dne 6755
mp 5823 2046 6756
intro 6757
gen 6758
mp 679 2046 6759
intro 6760
dne 6761
intro 6762
gen 6763
gen 6764
mp 1098 5796 6765
intro 6766
* 268 590
s 6768
= 7 6769
imp 6770 89
all 6771
imp 6772 89
* 1 6769
+ 6774 5
= 1001 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6773 6780
imp 6781 89
imp 6782 89
all 6783
imp 1043 89
all 6785
imp 6786 89
= 1117 398
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 396 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
all 6797
spec 551 553 2046
spec 6798 247 6799
spec 6787 5 6800
= 169 6769
imp 6802 89
all 6803
imp 6804 89
+ 6774 17
= 1001 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
* 245 1001
s 6814
= 7 6815
imp 6816 89
all 6817
imp 6818 89
* 1 6815
+ 6820 5
= 1034 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6819 6826
imp 6827 89
= 169 813
imp 6829 89
all 6830
imp 6831 89
* 1 813
+ 6833 17
= 553 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
= 7 813
imp 6842 89
all 6843
imp 6844 89
+ 6833 5
= 553 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6845 6851
imp 6852 89
* 245 553
s 6854
= 169 6855
imp 6856 89
all 6857
imp 6858 89
* 1 6855
+ 6860 17
= 590 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
= 7 6855
imp 6869 89
all 6870
imp 6871 89
+ 6860 5
= 590 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6880 104
imp 6868 6881
* 248 590
s 6883
= 169 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 17
= 1001 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
= 7 6884
imp 6898 89
all 6899
imp 6900 89
+ 6889 5
= 1001 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6901 6907
imp 6908 89
imp 6909 104
imp 6897 6910
all 6911
* 268 1001
s 6913
= 169 6914
imp 6915 89
all 6916
imp 6917 89
* 1 6914
+ 6919 17
= 1034 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
= 7 6914
imp 6928 89
all 6929
imp 6930 89
+ 6919 5
= 1034 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6931 6937
imp 6938 89
imp 6939 104
imp 6927 6940
all 6941
all 6942
= 1117 427
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 425 6948
imp 6949 89
= 1117 439
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 438 6955
imp 6956 89
imp 6957 104
imp 6950 6958
all 6959
all 6960
all 6961
spec 452 247 2046
spec 6962 127 6963
spec 6943 17 6964
spec 6912 1 6965
spec 6882 5 6966
= 269 127
imp 6968 89
all 6969
imp 6970 89
= 246 247
imp 6972 89
all 6973
imp 6974 89
imp 6828 6880
imp 6975 6976
imp 651 6286
all 6978
spec 6979 17 2046
spec 6977 1 6980
mp 6971 6981 2046
mp 6782 6982 2046
mp 6853 6967 6983
mp 6841 6984 2046
subst 6828 1 5 6985 2046
mp 6813 2046 6986
intro 6987
gen 6988
mp 6784 6801 6989
intro 6990
dne 6991
intro 6992
intro 6993
intro 6994
gen 6995
gen 6996
gen 6997
gen 6998
gen 6999
gen 7000
gen 7001
mp 1068 6767 7002
intro 7003
imp 797 759
imp 235 7005
all 7006
+ 247 17
+ 7008 1
= 7009 5
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7007 7014
imp 7015 89
imp 7016 89
imp 235 7017
imp 7018 89
imp 7019 89
all 7020
+ 1392 1
= 7022 5
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 762 7027
imp 7028 89
imp 7029 89
imp 235 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
spec 772 113 2046
spec 7035 5 7036
imp 1043 405
imp 594 7038
all 7039
all 7040
imp 7041 89
imp 695 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 1010 980
imp 651 7051
all 7052
all 7053
imp 7054 89
all 7055
imp 3858 759
imp 235 7057
all 7058
imp 1043 980
imp 594 7060
all 7061
all 7062
imp 7063 89
all 7064
imp 7065 89
imp 2154 7066
imp 7059 7067
imp 235 7068
imp 6285 980
imp 917 7070
all 7071
all 7072
imp 7073 89
all 7074
imp 7075 89
imp 1752 7076
imp 762 7077
imp 235 7078
all 7079
= 1260 925
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 923 7085
imp 7086 89
imp 7087 980
imp 917 7088
all 7089
all 7090
imp 7091 89
all 7092
imp 7093 89
imp 2211 7094
imp 762 7095
imp 235 7096
all 7097
all 7098
spec 993 127 2046
spec 7099 112 7100
spec 7080 17 7101
spec 7069 1 7102
mp 235 7103 2046
mp 7007 7104 2046
= 1862 7008
imp 7106 89
all 7107
imp 7108 89
= 1111 1392
imp 7110 89
all 7111
imp 7112 89
imp 7026 2154
imp 7113 7114
= 1748 17
imp 7116 89
all 7117
imp 7118 89
imp 108 1752
imp 7119 7120
all 7121
+ 127 5
spec 125 127 2046
spec 7122 7123 7124
spec 7115 1 7125
= 7123 7123
spec 7107 5 2046
refl 7123
law 7129
mp 7127 7128 7130
intro 7131
mp 7109 7126 7132
mp 7013 7133 2046
mp 1866 7105 7134
= 1127 1202
imp 7136 89
all 7137
imp 7138 89
+ 1207 247
= 17 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7139 7145
imp 7146 89
imp 6285 405
imp 1197 7148
all 7149
all 7150
imp 7151 89
imp 7147 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
= 246 5754
imp 7161 89
all 7162
imp 7163 89
* 1 5754
+ 7165 127
= 5 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
= 127 5867
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 5865 7178
imp 7179 89
= 112 5867
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 5865 7185
imp 7186 89
imp 7180 7187
imp 594 7188
all 7189
all 7190
imp 7191 89
imp 7173 7192
imp 7193 89
imp 7194 89
all 7195
imp 3858 845
imp 235 7197
all 7198
= 8 553
imp 7200 89
all 7201
imp 7202 89
imp 7203 903
imp 235 7204
all 7205
* 554 127
s 7207
= 169 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 17
= 5 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
= 247 925
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 923 7226
imp 7227 89
imp 7228 939
imp 1197 7229
all 7230
all 7231
imp 7232 89
imp 7221 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 755 7238
imp 7206 7239
imp 309 7240
imp 755 801
imp 235 7242
all 7243
= 5 6834
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 6832 7249
imp 7250 89
= 553 1003
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 1000 7256
imp 7257 89
= 112 1003
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 1000 7263
imp 7264 89
imp 7258 7265
imp 917 7266
all 7267
all 7268
imp 7269 89
imp 7251 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 797 7275
imp 7244 7276
imp 793 7277
all 7278
spec 955 1 2046
spec 954 5 7280
spec 7279 112 7281
spec 7241 17 7282
mp 639 7283 2046
mp 7199 7284 2046
= 7022 17
imp 7286 89
all 7287
imp 7288 89
= 113 1392
imp 7290 89
all 7291
imp 7292 89
= 128 4123
imp 7294 89
all 7295
imp 7296 89
+ 4123 1
= 7298 5
imp 7299 89
all 7300
imp 7301 89
imp 7302 965
imp 7297 7303
imp 108 1866
imp 2935 7305
all 7306
spec 125 17 2046
spec 7307 7008 7308
spec 7304 5 7309
+ 17 247
= 7311 7008
spec 7291 247 2046
= 113 3845
spec 15 17 2046
spec 7314 247 7315
mp 7312 7313 7316
intro 7317
mp 7293 7310 7318
mp 7289 7319 2046
mp 117 7285 7320
= 3060 1559
imp 7322 89
all 7323
imp 7324 89
+ 1564 553
= 17 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7325 7331
imp 7332 89
imp 6308 405
imp 1554 7334
all 7335
all 7336
imp 7337 89
imp 7333 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
spec 7344 1 2046
imp 1043 7187
imp 594 7348
all 7349
all 7350
imp 7351 89
imp 7173 7352
imp 7353 89
spec 7155 17 2046
mp 7173 2046 2046
= 269 1001
imp 7357 89
all 7358
imp 7359 89
= 247 6208
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 6206 7365
imp 7366 89
= 127 6208
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 6206 7372
imp 7373 89
imp 7367 7374
imp 7360 7375
= 247 1003
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 1000 7381
imp 7382 89
imp 7258 7383
imp 1554 7384
all 7385
spec 7386 5 2046
spec 7376 1 7387
mp 594 7388 2046
* 268 1034
s 7390
= 7 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 5
= 1117 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
imp 7404 7367
imp 7360 7405
imp 6308 7258
imp 1554 7407
all 7408
spec 7409 5 2046
spec 7406 1 7410
mp 594 7411 2046
mp 1043 7412 2046
mp 7180 7389 7413
intro 7414
intro 7415
gen 7416
gen 7417
mp 7351 7356 7418
intro 7419
mp 7354 7355 7420
intro 7421
mp 7157 7347 7422
intro 7423
intro 7424
mp 7191 2046 2046
intro 7426
intro 7427
mp 7193 2046 7428
intro 7429
dne 7430
mp 7191 7425 7431
intro 7432
intro 7356
intro 7434
mp 7193 2046 7435
intro 7436
dne 7437
mp 7173 7433 7438
intro 7439
mp 7194 7440 2046
mp 7346 2046 7441
intro 7442
gen 7443
mp 7196 7321 7444
intro 7445
dne 7446
mp 7160 2046 7447
intro 7448
gen 7449
mp 7056 7135 7450
intro 7451
dne 7452
intro 7453
mp 7013 2046 2046
intro 7455
intro 7456
mp 7015 2046 7457
intro 7458
dne 7459
mp 7013 7454 7460
intro 7461
mp 7007 2046 2046
intro 7463
intro 7464
mp 7015 2046 7465
intro 7466
dne 7467
mp 7007 7462 7468
intro 7469
mp 7016 2046 2046
intro 7471
intro 7472
mp 7018 2046 7473
intro 7474
dne 7475
mp 7016 7470 7476
intro 7477
mp 235 2046 2046
intro 7479
intro 7480
mp 7018 2046 7481
intro 7482
dne 7483
mp 235 7478 7484
intro 7485
mp 7019 7486 2046
mp 7050 2046 7487
intro 7488
gen 7489
mp 7021 7037 7490
intro 7491
dne 7492
gen 7493
gen 7494
gen 7495
gen 7496
mp 1027 7004 7497
intro 7498
imp 1010 7187
imp 3719 7500
all 7501
all 7502
imp 7503 89
all 7504
imp 7505 89
imp 755 7506
all 7507
= 25 17
imp 7509 89
all 7510
imp 7511 89
spec 7507 5 2046
spec 92 5 2046
mp 7512 7513 7514
intro 7515
= 169 245
imp 7517 89
all 7518
imp 7519 89
imp 7520 7500
all 7521
all 7522
imp 7523 89
all 7524
imp 7525 89
imp 349 7526
imp 7507 7527
all 7528
= 2 17
imp 7530 89
all 7531
imp 7532 89
imp 474 981
all 7534
all 7535
imp 7536 89
all 7537
imp 7538 89
imp 7533 7539
ind 7507
= 0 398
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 396 7546
imp 7547 89
imp 5874 7548
imp 474 7549
all 7550
all 7551
spec 7537 0 2046
= 169 17
imp 7554 89
all 7555
imp 7556 89
spec 181 5 2046
= 269 0
imp 7559 89
all 7560
imp 7561 89
imp 97 6187
imp 7562 7563
= 246 17
imp 7565 89
all 7566
imp 7567 89
= 246 5
imp 7569 89
all 7570
imp 7571 89
imp 108 7572
imp 7568 7573
all 7574
spec 125 6 2046
spec 7575 0 7576
spec 7564 5 7577
mp 474 7578 2046
spec 97 5 2046
mp 7533 7579 7580
mp 7557 7558 7581
intro 7582
dne 7583
intro 7584
intro 7585
gen 7586
gen 7587
mp 7552 7553 7588
intro 7589
intro 7590
mp 7540 7541 7591
mp 755 2046 2046
= 169 248
imp 7594 89
all 7595
imp 7596 89
imp 1043 939
imp 7597 7598
all 7599
all 7600
imp 7601 89
all 7602
imp 7603 89
imp 6215 89
all 7605
imp 1010 89
all 7607
imp 7608 89
= 1034 398
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 396 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
all 7619
spec 551 247 2046
spec 7620 127 7621
spec 7609 5 7622
imp 6285 7265
imp 558 7624
all 7625
all 7626
imp 7627 89
all 7628
imp 7629 89
* 245 247
s 7631
= 169 7632
imp 7633 89
all 7634
imp 7635 89
* 1 7632
+ 7637 17
= 5 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7636 7643
imp 7644 89
imp 7383 7265
imp 651 7646
all 7647
all 7648
imp 7649 89
imp 7645 7650
imp 7651 89
imp 7652 89
all 7653
= 231 247
imp 7655 89
all 7656
imp 7657 89
= 59 553
imp 7659 89
all 7660
imp 7661 89
imp 3858 7662
imp 235 7663
all 7664
* 248 553
s 7666
= 169 7667
imp 7668 89
all 7669
imp 7670 89
* 1 7667
+ 7672 17
= 5 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7671 7678
imp 7679 89
= 553 1036
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 1033 7685
imp 7686 89
= 112 1036
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 1033 7692
imp 7693 89
imp 7687 7694
imp 594 7695
all 7696
all 7697
imp 7698 89
imp 7680 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 3858 7704
imp 7665 7705
imp 7658 7706
= 231 553
imp 7708 89
all 7709
imp 7710 89
= 59 590
imp 7712 89
all 7713
imp 7714 89
imp 755 7715
imp 235 7716
all 7717
= 5 6806
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 6805 7723
imp 7724 89
= 590 6278
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 6276 7730
imp 7731 89
= 112 6278
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 6276 7737
imp 7738 89
imp 7732 7739
imp 917 7740
all 7741
all 7742
imp 7743 89
imp 7725 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7203 7749
imp 7718 7750
imp 7711 7751
all 7752
= 1001 925
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 923 7758
imp 7759 89
imp 7760 939
imp 917 7761
all 7762
all 7763
imp 7764 89
imp 913 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 755 7770
imp 906 7771
imp 309 7772
all 7773
all 7774
spec 955 5 2046
spec 7775 112 7776
spec 7753 17 7777
spec 7707 1 7778
mp 793 7779 2046
= 8 590
imp 7781 89
all 7782
imp 7783 89
imp 7784 7662
imp 235 7785
spec 7786 1 2046
mp 235 7787 2046
= 128 553
imp 7789 89
all 7790
imp 7791 89
imp 1866 108
imp 2930 7793
spec 125 1 2046
spec 124 112 7795
spec 7794 247 7796
mp 797 7797 2046
mp 7792 7798 2046
mp 7203 7788 7799
intro 7800
intro 7801
gen 7802
mp 804 7780 7803
= 1748 127
imp 7805 89
all 7806
imp 7807 89
imp 2211 108
imp 6425 7809
spec 124 553 7795
spec 7810 112 7811
* 245 590
s 7813
= 7 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 5
= 1001 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
= 8 1001
imp 7828 89
all 7829
imp 7830 89
imp 7827 7831
= 8 1034
imp 7833 89
all 7834
imp 7835 89
imp 1043 7836
all 7837
= 8 1117
imp 7839 89
all 7840
imp 7841 89
imp 6794 7842
all 7843
all 7844
spec 960 553 2046
spec 7845 247 7846
spec 7838 17 7847
spec 7832 1 7848
mp 6215 7849 2046
mp 7784 7812 7850
mp 7808 7851 2046
mp 797 7804 7852
imp 6308 7694
imp 5717 7854
all 7855
all 7856
imp 7857 89
all 7858
imp 7859 89
spec 7858 1 2046
= 5 247
imp 7862 89
= 269 590
imp 7864 89
all 7865
imp 7866 89
= 553 6932
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 6931 7872
imp 7873 89
= 127 6932
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 6931 7879
imp 7880 89
imp 7874 7881
imp 7867 7882
= 247 6278
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 6276 7888
imp 7889 89
imp 7732 7890
imp 1197 7891
all 7892
spec 7893 5 2046
spec 7883 1 7894
mp 651 7895 2046
* 268 1117
s 7897
= 7 7898
imp 7899 89
all 7900
imp 7901 89
* 1 7898
+ 7903 5
= 1260 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7902 7909
imp 7910 89
imp 7911 7874
imp 7867 7912
imp 6332 7732
imp 1197 7914
all 7915
spec 7916 5 2046
spec 7913 1 7917
mp 651 7918 2046
mp 6285 7919 2046
mp 7383 7896 7920
intro 7921
spec 6427 247 6428
spec 6434 247 6435
mp 558 7924 2046
mp 5144 7923 7925
mp 7863 7926 2046
mp 651 7922 7927
mp 7265 2046 7928
intro 7929
* 6 1001
s 7931
= 169 7932
imp 7933 89
all 7934
imp 7935 89
* 1 7932
+ 7937 17
= 127 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7936 7943
imp 7944 89
subst 3059 5 247 2046 3144
* 554 1034
s 7947
= 7 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 5
= 1117 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
* 1103 1001
s 7962
= 7 7963
imp 7964 89
all 7965
imp 7966 89
* 1 7963
+ 7968 5
= 127 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7967 7974
imp 7975 89
= 246 7948
imp 7977 89
all 7978
imp 7979 89
+ 7953 127
= 1117 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
* 1103 1117
s 7989
= 1127 7990
imp 7991 89
all 7992
imp 7993 89
* 1 7990
+ 7995 247
= 1260 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7994 8001
imp 8002 89
= 7 7990
imp 8004 89
all 8005
imp 8006 89
+ 7995 5
= 1260 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8007 8013
imp 8014 89
imp 8015 1994
imp 8003 8016
* 1303 1260
s 8018
= 169 8019
imp 8020 89
all 8021
imp 8022 89
* 1 8019
+ 8024 17
= 1165 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8023 8030
imp 8031 89
= 7 8019
imp 8033 89
all 8034
imp 8035 89
+ 8024 5
= 1165 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8036 8042
imp 8043 89
imp 8044 104
imp 8032 8045
all 8046
* 268 1165
s 8048
= 169 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 17
= 1128 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
= 7 8049
imp 8063 89
all 8064
imp 8065 89
+ 8054 5
= 1128 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8066 8072
imp 8073 89
imp 8074 104
imp 8062 8075
all 8076
all 8077
= 1157 427
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 425 8083
imp 8084 89
= 1157 439
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 438 8090
imp 8091 89
imp 8092 104
imp 8085 8093
all 8094
all 8095
all 8096
spec 452 1034 2046
spec 8097 1001 8098
spec 8078 247 8099
spec 8047 112 8100
spec 8017 1 8101
mp 7988 8102 2046
mp 7961 8103 2046
subst 7976 112 1 8104 2046
intro 8105
* 6 1117
s 8107
= 169 8108
imp 8109 89
all 8110
imp 8111 89
* 1 8108
+ 8113 17
= 1260 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8112 8119
imp 8120 89
subst 5365 247 5 7946 5426
subst 8121 5 247 8122 2046
mp 7961 8106 8123
subst 7945 247 5 7946 8124
mp 7265 2046 8125
intro 8126
mp 7863 7930 8127
intro 8128
dne 8129
intro 8130
intro 8131
gen 8132
gen 8133
mp 7627 7861 8134
intro 8135
intro 8136
mp 7649 2046 2046
intro 8138
intro 8139
mp 7651 2046 8140
intro 8141
dne 8142
mp 7649 8137 8143
intro 8144
mp 7645 2046 2046
intro 8146
intro 8147
mp 7651 2046 8148
intro 8149
dne 8150
mp 7645 8145 8151
intro 8152
mp 7652 8153 2046
mp 7860 2046 8154
intro 8155
gen 8156
mp 7654 7853 8157
intro 8158
dne 8159
mp 7630 2046 8160
intro 8161
gen 8162
mp 7606 7623 8163
intro 8164
dne 8165
mp 7604 2046 8166
intro 8167
gen 8168
mp 7505 7593 8169
intro 8170
dne 8171
intro 8172
= 25 168
imp 8174 89
all 8175
imp 8176 89
imp 186 108
imp 8177 8178
spec 124 193 7795
spec 8179 17 8180
spec 102 1 2046
mp 102 8181 8182
mp 349 8183 2046
mp 755 8173 8184
intro 8185
intro 8186
gen 8187
mp 7529 7592 8188
mp 7508 7516 8189
intro 8190
intro 8191
intro 8192
gen 8193
gen 8194
gen 8195
gen 8196
mp 994 7499 8197
intro 8198
mp 402 2046 2046
intro 8200
intro 8201
mp 404 2046 8202
intro 8203
dne 8204
+ 5 397
= 8206 127
spec 2928 397 2046
* 5 421
+ 17 8209
= 8210 1
subst 5430 127 398 2046 5592
= 25 42
spec 15 5 2046
spec 8213 397 8214
subst 8211 398 127 8212 8215
mp 8207 8208 8216
intro 8217
mp 2930 2046 8218
intro 8219
gen 8220
mp 401 8205 8221
intro 8222
dne 8223
intro 8224
gen 8225
gen 8226
gen 8227
gen 8228
mp 961 8199 8229
intro 8230
* 6 247
s 8232
* 8233 1
* 7632 17
s 8235
= 8234 8236
imp 8237 89
all 8238
imp 8239 89
imp 313 8240
all 8241
imp 8242 89
all 8243
imp 204 801
imp 235 8245
all 8246
* 6 553
s 8248
* 8249 1
* 6202 17
s 8251
= 8250 8252
imp 8253 89
all 8254
imp 8255 89
imp 349 8256
all 8257
imp 8258 89
all 8259
imp 8260 89
imp 8247 8261
imp 793 8262
spec 865 17 2046
spec 8263 5 8264
mp 309 8265 2046
mp 906 8266 2046
= 269 7632
imp 8268 89
all 8269
imp 8270 89
+ 7637 112
= 5 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
imp 1010 7265
imp 651 8280
all 8281
all 8282
imp 8283 89
imp 8279 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
* 421 5
s 8290
* 420 247
+ 8292 17
* 8291 8293
+ 247 8294
= 8295 427
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 425 8300
imp 8301 89
* 7667 112
s 8303
* 7666 590
+ 8305 127
* 8304 8306
+ 590 8307
= 8308 925
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 923 8313
imp 8314 89
imp 932 8315
imp 917 8316
all 8317
all 8318
imp 8319 89
imp 8302 8320
imp 8321 89
s 406
* 391 127
+ 8324 5
* 8323 8325
+ 127 8326
spec 8287 8327 2046
= 25 420
imp 8329 89
all 8330
imp 8331 89
imp 121 6433
spec 175 5 2046
spec 8333 391 8334
= 128 420
imp 8336 89
all 8337
imp 8338 89
= 25 127
imp 8340 89
all 8341
imp 8342 89
= 113 247
imp 8344 89
all 8345
imp 8346 89
imp 1866 121
imp 8347 8348
imp 108 965
imp 3724 8350
all 8351
spec 125 5 2046
spec 8352 112 8353
spec 8349 391 8354
mp 8343 8355 2046
+ 6081 1
= 8357 420
imp 8358 89
all 8359
imp 8360 89
= 128 6081
imp 8362 89
all 8363
imp 8364 89
* 51 247
= 1862 8366
imp 8367 89
all 8368
imp 8369 89
+ 8366 1
= 8371 5
imp 8372 89
all 8373
imp 8374 89
imp 8375 1866
imp 8370 8376
= 1111 17
imp 8378 89
all 8379
imp 8380 89
imp 108 2154
imp 8381 8382
all 8383
spec 125 112 2046
spec 8384 6058 8385
spec 8377 391 8386
= 112 6058
imp 1994 1866
spec 110 112 2046
spec 8389 6058 8390
= 1 6081
spec 56 112 2046
refl 6058
law 8394
subst 8392 6058 112 8393 8395
mp 8388 8391 8396
mp 8365 8387 8397
= 128 127
imp 8399 89
all 8400
imp 8401 89
= 231 268
imp 8403 89
all 8404
imp 8405 89
= 231 245
imp 8407 89
all 8408
imp 8409 89
= 8371 253
imp 8411 89
all 8412
imp 8413 89
imp 1866 8414
imp 8410 8415
= 231 248
imp 8417 89
all 8418
imp 8419 89
+ 6096 1
= 8421 598
imp 8422 89
all 8423
imp 8424 89
imp 108 8425
imp 8420 8426
all 8427
= 8421 148
imp 8429 89
all 8430
imp 8431 89
imp 108 8432
imp 309 8433
all 8434
all 8435
spec 157 51 2046
spec 8436 168 8437
spec 8428 112 8438
spec 8416 112 8439
spec 528 17 2046
mp 8406 8440 8441
spec 92 112 2046
mp 8402 8442 8443
mp 8361 8398 8444
mp 8339 8356 8445
mp 8332 8335 8446
mp 425 2046 8447
* 1 8325
+ 8449 127
* 8450 392
+ 8451 5
= 8327 8452
spec 8297 8450 2046
s 880
* 8455 8293
+ 247 8456
* 1 8293
+ 8458 247
* 8459 421
+ 8460 17
= 8457 8461
* 7632 1
s 8463
* 7631 553
+ 8465 5
* 8464 8466
+ 553 8467
* 1 8466
+ 8469 553
* 8470 7632
+ 8471 5
= 8468 8472
all 8473
* 7667 1
s 8475
* 7666 17
+ 8477 5
* 8476 8478
+ 17 8479
* 1 8478
+ 8481 17
* 8482 7667
+ 8483 5
= 8480 8484
all 8485
all 8486
spec 878 391 2046
spec 8487 127 8488
spec 8474 5 8489
spec 8462 1 8490
mp 8453 8454 8491
intro 8492
mp 8299 8448 8493
intro 8494
mp 8302 2046 8495
* 919 1
= 8497 8307
imp 8498 89
all 8499
imp 8500 89
* 6769 1
= 8502 5
imp 8503 89
all 8504
imp 8505 89
+ 1001 5
= 8507 6806
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 6805 8512
imp 8513 89
imp 8506 8514
imp 6813 8515
+ 8465 112
* 8236 8517
= 169 6815
imp 8519 89
all 8520
imp 8521 89
+ 6820 17
= 1034 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8522 8528
imp 8529 89
* 6815 1
= 8531 5
imp 8532 89
all 8533
imp 8534 89
+ 1034 5
= 8536 8523
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8522 8541
imp 8542 89
imp 8535 8543
imp 8530 8544
all 8545
= 169 7391
imp 8547 89
all 8548
imp 8549 89
+ 7396 17
= 1117 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8550 8556
imp 8557 89
* 7391 1
= 8559 5
imp 8560 89
all 8561
imp 8562 89
+ 1117 5
= 8564 8551
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8550 8569
imp 8570 89
imp 8563 8571
imp 8558 8572
all 8573
all 8574
= 1260 427
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 425 8580
imp 8581 89
+ 1260 5
= 8583 427
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 425 8588
imp 8589 89
imp 884 8590
imp 8582 8591
all 8592
all 8593
all 8594
spec 898 553 2046
spec 8595 247 8596
spec 8575 5 8597
spec 8546 1 8598
spec 8516 8518 8599
mp 932 8600 2046
= 8497 8304
imp 8602 89
all 8603
imp 8604 89
* 554 590
s 8606
* 8607 127
s 8608
= 8502 8609
imp 8610 89
all 8611
imp 8612 89
* 8609 5
= 8502 8614
imp 8615 89
all 8616
imp 8617 89
imp 8613 8618
= 8531 17
imp 8620 89
all 8621
imp 8622 89
= 8531 69
imp 8624 89
all 8625
imp 8626 89
imp 8623 8627
all 8628
spec 740 8233 2046
spec 8629 8236 8630
spec 8619 8517 8631
* 6 590
s 8633
* 8634 1
= 8635 8609
imp 8636 89
all 8637
imp 8638 89
imp 2149 8639
spec 8640 5 2046
mp 917 8641 2046
mp 8605 8632 8642
mp 8501 8601 8643
intro 8644
intro 8645
gen 8646
gen 8647
mp 8319 8496 8648
intro 8649
mp 8322 8328 8650
intro 8651
mp 8289 2046 8652
intro 8653
gen 8654
mp 8244 8267 8655
intro 8656
dne 8657
intro 8658
intro 8659
intro 8660
gen 8661
gen 8662
gen 8663
gen 8664
mp 956 8231 8665
intro 8666
mp 425 2046 2046
intro 8668
intro 8669
mp 433 2046 8670
intro 8671
dne 8672
mp 425 2046 8673
mp 431 2046 2046
intro 8675
intro 8676
mp 433 2046 8677
intro 8678
dne 8679
+ 553 17
= 8681 8272
imp 8682 89
all 8683
imp 8684 89
= 8463 17
imp 8686 89
all 8687
+ 7672 127
= 1549 8689
imp 8690 89
all 8691
imp 8692 89
* 8 7632
+ 8694 112
= 8681 8695
spec 8691 8 2046
* 18 7667
+ 8698 127
= 3845 8699
* 5 7632
+ 8701 112
subst 5251 553 8702 2046 5360
* 17 7667
+ 8704 127
+ 8705 1
= 8706 8699
* 7667 5
= 1 8708
refl 8463
law 8710
subst 8709 8463 17 2046 8711
subst 2126 17 8463 8712 2904
+ 8705 8708
= 8714 1
* 127 247
* 1 8716
* 5 8716
+ 4038 112
+ 8718 8719
+ 5 8720
+ 5362 8721
+ 8717 8722
+ 1 8723
= 1 8699
= 8699 1
+ 8718 4038
+ 5 8727
+ 5362 8728
+ 8717 8729
+ 1 8730
+ 8731 112
* 247 553
* 5 8733
* 17 8733
+ 8735 4040
+ 17 8736
+ 5005 8737
+ 8734 8738
+ 5 8739
+ 8740 127
= 8741 1
+ 8730 112
+ 1 8743
+ 8739 127
+ 5 8745
= 8746 8
= 8745 1
+ 8729 112
+ 8717 8749
+ 8738 127
+ 8734 8751
+ 8734 1
= 8752 8753
= 8751 1
+ 8728 112
+ 5362 8756
+ 8737 127
+ 5005 8758
+ 5005 1
= 8759 8760
= 8758 1
+ 8727 112
+ 5 8763
+ 8736 127
+ 17 8765
= 8766 25
+ 8736 1
+ 4040 1
+ 8735 8769
= 8768 8770
* 553 590
* 112 8772
+ 8773 5
+ 8774 1
+ 8773 8
= 8775 8776
all 8777
spec 23 8718 2046
spec 8778 4038 8779
spec 8771 112 8780
refl 8764
law 8782
subst 8767 8763 8720 8781 8783
+ 8737 1
+ 17 8768
= 8785 8786
+ 112 8
= 159 8788
all 8789
spec 23 5 2046
spec 8790 8727 8791
spec 8787 112 8792
subst 8762 8764 8721 8784 8793
refl 8757
law 8795
subst 8761 8756 8721 8794 8796
+ 8738 1
+ 5005 8785
= 8798 8799
+ 5007 5
+ 8801 1
+ 5007 8
= 8802 8803
all 8804
spec 23 5362 2046
spec 8805 8728 8806
spec 8800 112 8807
subst 8755 8757 8722 8797 8808
refl 8750
law 8810
subst 8754 8749 8722 8809 8811
+ 8739 1
+ 8734 8798
= 8813 8814
* 17 8772
+ 8816 5
+ 8817 1
+ 8816 8
= 8818 8819
all 8820
spec 23 8717 2046
spec 8821 8729 8822
spec 8815 112 8823
subst 8748 8750 8723 8812 8824
refl 8744
law 8826
subst 8747 8743 8723 8825 8827
+ 8740 1
+ 5 8813
= 8829 8830
spec 23 1 2046
spec 22 8730 8832
spec 8831 112 8833
subst 8742 8744 8724 8828 8834
= 8699 5568
= 8698 1
+ 8716 247
+ 51 8838
* 13 8839
+ 5 17
+ 8733 553
+ 51 8842
* 8841 8843
= 8844 1
+ 8717 5362
+ 1 8846
+ 8847 8728
+ 8734 5005
+ 5 8849
+ 8850 8737
= 8851 1
+ 8846 8728
+ 1 8853
+ 8849 8737
+ 5 8855
= 8856 8
+ 8849 1
+ 8734 8760
= 8858 8859
spec 8821 5362 8822
spec 8860 8728 8861
refl 8854
law 8863
subst 8857 8853 8730 8862 8864
+ 8850 1
+ 5 8858
= 8866 8867
spec 22 8846 8832
spec 8868 8728 8869
subst 8852 8854 8731 8865 8870
* 1 8839
* 5 8839
+ 8872 8873
* 5 8843
* 17 8843
+ 8875 8876
= 8877 1
+ 8847 8873
+ 8850 8876
= 8880 8866
= 8876 1
* 5 51
* 5 8838
+ 8883 8884
* 17 51
* 17 8842
+ 8886 8887
= 8888 1
+ 5 8884
+ 17 8887
= 8891 25
+ 8733 1
* 17 8893
+ 8735 70
= 8894 8895
* 112 8
+ 148 729
= 8897 8898
all 8899
spec 74 5 2046
spec 8900 8716 8901
spec 8896 247 8902
refl 8890
law 8904
subst 8892 8884 8727 8903 8905
+ 1 8887
= 8888 8907
spec 53 5 2046
refl 8885
law 8910
subst 8908 8883 5 8909 8911
subst 8889 8890 8728 8906 8912
* 17 231
+ 8886 70
= 8914 8915
spec 8900 51 8901
spec 8916 8838 8917
subst 8882 8885 8728 8913 8918
refl 8879
law 8920
subst 8881 8873 8728 8919 8921
+ 1 8876
= 8877 8923
= 8875 1
* 1 8838
+ 52 8926
* 5 8842
+ 8883 8928
= 8929 1
+ 1 8926
+ 5 8928
= 8932 8
* 5 8893
+ 8734 59
= 8934 8935
spec 74 1 2046
spec 73 8716 8937
spec 8936 247 8938
refl 8931
law 8940
subst 8933 8926 8846 8939 8941
+ 1 8928
= 8929 8943
spec 53 1 2046
refl 8927
law 8946
subst 8944 52 1 8945 8947
subst 8930 8931 8847 8942 8948
* 5 231
+ 8883 59
= 8950 8951
spec 73 51 8937
spec 8952 8838 8953
subst 8925 8927 8847 8949 8954
refl 8874
law 8956
subst 8924 8872 8847 8955 8957
subst 8878 8879 8848 8922 8958
* 8841 1
+ 59 70
= 8960 8961
spec 80 1 2046
spec 79 5 8963
spec 8962 8839 8964
subst 8845 8874 8848 8959 8965
subst 8845 8848 8731 8871 8966
* 13 7632
* 8841 7667
= 8969 8960
= 7667 1
+ 8838 51
+ 8842 51
= 8973 1
+ 8716 2862
+ 8733 231
+ 51 8893
= 8976 8977
+ 8772 8
+ 8772 1
+ 5 8980
= 8979 8981
all 8982
spec 34 8716 2046
spec 8983 51 8984
spec 8978 247 8985
+ 8716 2727
+ 8733 2133
= 8988 8893
refl 8987
law 8990
subst 8989 2727 2862 2889 8991
+ 8842 1
+ 8733 1111
= 8993 8994
+ 8772 5
+ 8996 1
= 8997 8979
all 8998
spec 23 8716 2046
spec 8999 247 9000
spec 8995 51 9001
subst 8974 8987 8975 8992 9002
subst 8974 8975 8839 8986 9003
s 8838
= 1 8973
+ 8838 0
s 9007
+ 8842 0
s 9009
= 9010 193
add0 8838
law 9012
refl 9008
law 9014
subst 9011 9007 8838 9013 9015
addS 8838 0
law 9017
subst 8974 9008 9005 9016 9018
refl 8972
law 9020
subst 9006 8972 9005 9019 9021
= 7667 193
= 7666 1
+ 51 127
* 9025 247
* 2862 553
= 9027 1
+ 247 8716
spec 2869 8716 2870
+ 8366 8716
* 51 553
+ 9032 8733
+ 1 8733
= 9033 9034
spec 56 247 2046
refl 9031
law 9037
subst 9035 8366 247 9036 9038
* 2862 1
* 247 1
+ 55 9041
= 9040 9042
* 2878 1
+ 55 59
= 9044 9045
all 9046
spec 80 51 2046
spec 9047 127 9048
spec 9043 247 9049
subst 9028 9031 9029 9039 9050
subst 9028 9029 8838 9030 9051
= 7666 4031
= 248 1
+ 127 51
= 1862 2887
spec 15 127 2046
spec 9056 51 9057
= 1 2727
= 2727 1
+ 127 0
s 9061
+ 247 0
s 9063
= 9064 193
add0 127
law 9066
refl 9062
law 9068
subst 9065 9061 127 9067 9069
addS 127 0
law 9071
subst 9060 9062 245 9070 9072
refl 9055
law 9074
subst 9059 9055 245 9073 9075
subst 9054 9055 9025 9058 9076
refl 7631
law 9078
subst 9053 245 9025 9077 9079
subst 9024 9026 8838 9052 9080
refl 7632
law 9082
subst 9023 7631 8838 9081 9083
subst 8971 9005 8972 9022 9084
subst 8971 8972 8839 9004 9085
refl 8968
law 9087
subst 8970 7632 8839 9086 9088
= 8698 7672
spec 8213 1 8214
refl 8694
law 9092
subst 9090 8 13 9091 9093
subst 8837 8968 8840 9089 9094
subst 8837 8840 8731 8967 9095
refl 8695
law 9097
subst 8836 8694 8731 9096 9098
subst 8726 8732 8724 8835 9099
subst 8725 8695 8724 9100 9098
+ 8721 8847
+ 4040 127
+ 8735 9103
+ 17 9104
+ 9105 8850
= 9106 1
+ 5362 8720
+ 8717 9108
+ 1 9109
+ 5 9110
+ 5005 9104
+ 8734 9112
+ 5 9113
+ 17 9114
= 9115 1
+ 5 9109
+ 1 9117
+ 17 9113
+ 5 9119
= 9120 8
= 9119 1
+ 5 9108
+ 8717 9123
+ 17 9112
+ 8734 9125
= 9126 8753
+ 17 8760
+ 5005 25
= 9128 9129
+ 5 113
= 8788 9131
all 9132
spec 34 5 2046
spec 9133 5362 9134
spec 9130 8720 9135
refl 9124
law 9137
subst 9127 9123 8722 9136 9138
+ 17 8753
+ 8734 25
= 9140 9141
spec 9133 8717 9134
spec 9142 9108 9143
subst 9122 9124 8723 9139 9144
refl 9118
law 9146
subst 9121 9117 8723 9145 9147
spec 9133 1 9134
spec 32 9109 9149
subst 9116 9118 8724 9148 9150
+ 8720 8847
+ 5 9152
+ 9104 8850
+ 17 9154
= 9155 25
= 9154 1
+ 5362 8719
+ 8717 9158
+ 1 9159
+ 8718 9160
+ 5005 9103
+ 8734 9162
+ 5 9163
+ 8735 9164
= 9165 1
+ 8718 9159
+ 1 9167
+ 8735 9163
+ 5 9169
= 9170 8
= 9169 1
+ 8718 9158
+ 8717 9173
+ 8735 9162
+ 8734 9175
= 9176 8753
+ 8735 8760
+ 8735 1
+ 5005 9179
= 9178 9180
+ 8773 1
+ 5 9182
= 8776 9183
all 9184
spec 34 8718 2046
spec 9185 5362 9186
spec 9181 8719 9187
refl 9174
law 9189
subst 9177 9173 9108 9188 9190
+ 8735 8753
+ 8734 9179
= 9192 9193
spec 9185 8717 9186
spec 9194 9158 9195
subst 9172 9174 9109 9191 9196
refl 9168
law 9198
subst 9171 9167 9109 9197 9199
+ 8735 8
+ 5 9179
= 9201 9202
spec 9185 1 9186
spec 9203 9159 9204
subst 9166 9168 9110 9200 9205
+ 8719 8847
+ 8718 9207
+ 9103 8850
+ 8735 9209
= 9210 9179
= 9209 1
+ 5362 112
+ 8717 9213
+ 1 9214
+ 4038 9215
+ 5005 127
+ 8734 9217
+ 5 9218
+ 4040 9219
= 9220 1
+ 4038 9214
+ 1 9222
+ 4040 9218
+ 5 9224
= 9225 8
= 9224 1
+ 4038 9213
+ 8717 9228
+ 4040 9217
+ 8734 9230
= 9231 8753
+ 4040 8760
+ 5005 8769
= 9233 9234
* 112 590
+ 9236 8
+ 9236 1
+ 5 9238
= 9237 9239
all 9240
spec 34 4038 2046
spec 9241 5362 9242
spec 9235 112 9243
refl 9229
law 9245
subst 9232 9228 9158 9244 9246
+ 4040 8753
+ 8734 8769
= 9248 9249
spec 9241 8717 9242
spec 9250 9213 9251
subst 9227 9229 9159 9247 9252
refl 9223
law 9254
subst 9226 9222 9159 9253 9255
+ 4040 8
+ 5 8769
= 9257 9258
spec 9241 1 9242
spec 9259 9214 9260
subst 9221 9223 9160 9256 9261
+ 112 8847
+ 4038 9263
+ 127 8850
+ 4040 9265
= 9266 8769
= 9265 1
+ 112 8846
+ 1 9269
+ 127 8849
+ 5 9271
= 9272 8
= 9271 1
+ 112 5362
+ 8717 9275
+ 127 5005
+ 8734 9277
= 9278 8753
= 128 5568
spec 15 112 2046
spec 9280 5362 9281
refl 9276
law 9283
subst 9279 9275 9213 9282 9284
+ 127 8753
+ 8734 128
= 9286 9287
+ 247 8
+ 5 1862
= 9289 9290
all 9291
spec 34 112 2046
spec 9292 8717 9293
spec 9288 5362 9294
subst 9274 9276 9214 9285 9295
refl 9270
law 9297
subst 9273 9269 9214 9296 9298
+ 127 8
+ 5 128
= 9300 9301
spec 9292 1 9293
spec 9302 8846 9303
subst 9268 9270 9215 9299 9304
refl 9264
law 9306
subst 9267 9263 9215 9305 9307
+ 9103 1
+ 4040 128
= 9309 9310
+ 9236 5
+ 9312 1
= 9313 9237
all 9314
spec 23 4038 2046
spec 9315 112 9316
spec 9311 8847 9317
subst 9212 9264 9216 9308 9318
subst 9212 9216 9160 9262 9319
refl 9208
law 9321
subst 9211 9207 9160 9320 9322
+ 9104 1
+ 8735 9309
= 9324 9325
spec 8778 8719 8779
spec 9326 8847 9327
subst 9157 9208 9161 9323 9328
subst 9157 9161 9110 9206 9329
refl 9153
law 9331
subst 9156 9152 9110 9330 9332
+ 9105 1
+ 17 9324
= 9334 9335
spec 8790 8720 8791
spec 9336 8847 9337
subst 9107 9153 9111 9333 9338
subst 9107 9111 8724 9151 9339
+ 8721 8463
+ 9105 8708
= 9342 9334
= 8708 1
* 8839 1
* 8843 5
= 9346 1
* 8838 1
+ 55 9348
* 8842 5
+ 456 9350
= 9351 1
+ 1 9348
+ 5 9350
= 9354 8
= 9350 1
* 8716 1
+ 9357 9041
* 8733 5
+ 9359 5013
= 9360 1
+ 8717 9041
+ 8734 5013
= 9363 8753
spec 4032 1 4033
refl 9362
law 9366
subst 9364 9041 5362 9365 9367
+ 1 5013
= 9360 9369
= 9359 1
* 127 5362
* 247 5005
= 9373 1
* 1 127
* 9375 247
* 4038 1
* 5 9041
= 9377 9378
spec 86 1 2046
spec 85 127 9380
spec 9379 247 9381
* 3146 247
* 4051 553
= 9384 4031
= 9041 5362
spec 66 127 2046
spec 9386 1 9387
refl 9383
law 9389
subst 9385 3146 9375 9388 9390
= 1 9384
* 4051 1
* 247 59
= 9393 9394
* 5013 1
* 553 59
= 9396 9397
all 9398
spec 86 127 2046
spec 9399 1 9400
spec 9395 247 9401
subst 9392 9383 9372 9402 9390
subst 9374 9383 9376 9391 9403
subst 9374 9376 8717 9382 9404
* 127 9041
* 247 5013
= 9407 9041
refl 9406
law 9409
subst 9408 9041 5362 9365 9410
* 8733 1
* 247 4005
= 9412 9413
spec 9399 247 9400
spec 9414 1 9415
subst 9371 9406 9372 9411 9416
subst 9371 9372 8717 9405 9417
refl 9358
law 9419
subst 9370 9357 8717 9418 9420
subst 9361 9362 8846 9368 9421
* 8842 1
+ 9412 4005
= 9423 9424
* 8996 1
* 8772 1
+ 9427 59
= 9426 9428
all 9429
spec 80 8716 2046
spec 9430 247 9431
spec 9425 1 9432
subst 9356 9358 8846 9422 9433
refl 9353
law 9435
subst 9355 9348 8846 9434 9436
+ 1 9350
= 9351 9438
spec 56 1 2046
refl 9349
law 9441
subst 9439 55 1 9440 9442
subst 9352 9353 8847 9437 9443
* 8843 1
+ 55 9423
= 9445 9446
spec 9047 8838 9048
spec 9447 1 9448
subst 9347 9349 8847 9444 9449
= 8708 64
subst 9451 7632 8839 9086 8711
subst 9344 9345 8847 9450 9452
refl 9341
law 9454
subst 9343 8463 8847 9453 9455
+ 1 8708
= 8714 9457
= 8705 1
= 8705 5568
= 8704 1
= 8704 70
refl 8701
law 9463
subst 9462 7632 8839 9086 9464
subst 9461 8873 8728 8919 9465
refl 8702
law 9467
subst 9460 8701 8728 9466 9468
subst 9459 8756 8721 8794 9469
+ 8702 8463
refl 9471
law 9472
subst 9458 8702 8721 9470 9473
subst 8715 9341 9102 9456 9474
subst 8715 9102 8724 9340 9475
subst 8715 8724 8695 9101 9476
subst 8707 8463 17 8713 9477
subst 8700 8702 553 8703 9478
mp 8696 8697 9479
intro 9480
mp 8693 2046 9481
intro 9482
gen 9483
mp 8688 2046 9484
intro 9485
dne 9486
mp 8685 2046 9487
intro 9488
gen 9489
mp 430 8680 9490
intro 9491
dne 9492
mp 889 8674 9493
intro 9494
intro 9495
intro 9496
gen 9497
gen 9498
gen 9499
gen 9500
gen 9501
mp 899 8667 9502
intro 9503
* 655 275
+ 112 9505
= 9506 1
* 1 2051
* 1 4023
* 112 112
* 17 9510
* 1 9511
+ 17 4023
+ 5 9513
+ 9512 9514
+ 9509 9515
+ 9508 9516
+ 64 9517
* 5 275
+ 9519 112
* 9520 245
+ 9521 17
= 1 9522
= 9522 1
+ 9512 9513
+ 9509 9525
+ 9508 9526
+ 64 9527
+ 9528 5
* 5 1967
* 112 127
* 5 9531
* 127 127
* 112 9533
* 5 9534
+ 112 9531
+ 9535 9536
+ 9532 9537
+ 9530 9538
+ 4021 9539
+ 9540 17
= 9541 1
+ 9527 5
+ 64 9543
+ 9539 17
+ 4021 9545
+ 4021 1
= 9546 9547
= 9545 1
+ 9526 5
+ 9508 9550
+ 9538 17
+ 9530 9552
+ 9530 1
= 9553 9554
= 9552 1
+ 9525 5
+ 9509 9557
+ 9537 17
+ 9532 9559
+ 9532 1
= 9560 9561
= 9559 1
+ 9513 5
+ 9512 9564
+ 9536 17
+ 9535 9566
+ 9535 1
= 9567 9568
= 9566 1
+ 5 4023
+ 17 9571
+ 112 25
+ 17 113
= 9573 9574
all 9302
spec 34 17 2046
spec 9576 5 9577
spec 9575 4023 9578
+ 4023 5
+ 17 9580
+ 9531 17
+ 112 9582
= 9583 113
+ 9531 1
+ 1 9531
= 9585 9586
spec 15 4023 2046
spec 9587 5 9588
refl 9581
law 9590
subst 9584 9580 9571 9589 9591
+ 9536 1
+ 112 9585
= 9593 9594
+ 7123 1
= 9596 9300
all 9597
spec 23 17 2046
spec 9598 4023 9599
spec 9595 5 9600
subst 9570 9581 9572 9592 9601
subst 9570 9572 9514 9579 9602
refl 9565
law 9604
subst 9569 9564 9514 9603 9605
+ 9537 1
+ 9535 9593
= 9607 9608
* 247 247
* 127 9610
* 17 9611
+ 9612 5
+ 9613 1
+ 9612 8
= 9614 9615
all 9616
spec 23 9512 2046
spec 9617 9513 9618
spec 9609 5 9619
subst 9563 9565 9515 9606 9620
refl 9558
law 9622
subst 9562 9557 9515 9621 9623
+ 9538 1
+ 9532 9607
= 9625 9626
* 17 8716
+ 9628 5
+ 9629 1
+ 9628 8
= 9630 9631
all 9632
spec 23 9509 2046
spec 9633 9525 9634
spec 9627 5 9635
subst 9556 9558 9516 9624 9636
refl 9551
law 9638
subst 9555 9550 9516 9637 9639
+ 9539 1
+ 9530 9625
= 9641 9642
* 17 1981
+ 9644 5
+ 9645 1
+ 9644 8
= 9646 9647
all 9648
spec 23 9508 2046
spec 9649 9526 9650
spec 9643 5 9651
subst 9549 9551 9517 9640 9652
refl 9544
law 9654
subst 9548 9543 9517 9653 9655
+ 9540 1
+ 4021 9641
= 9657 9658
+ 9580 1
+ 4023 8
= 9660 9661
all 9662
spec 23 64 2046
spec 9663 9527 9664
spec 9659 5 9665
subst 9542 9544 9518 9656 9666
= 9522 42
= 9521 1
+ 9509 17
+ 64 9670
+ 51 112
* 9671 9672
+ 9532 112
+ 4021 9674
* 9675 9025
= 9676 1
+ 64 9508
+ 9678 9526
+ 4021 9530
+ 9680 1
+ 4021 9554
= 9681 9682
spec 9663 9508 9664
spec 9683 9526 9684
* 64 9672
* 9670 9672
+ 9686 9687
* 4021 9025
* 9674 9025
+ 9689 9690
= 9691 1
+ 9678 9687
+ 9680 9690
= 9694 9681
= 9690 1
+ 9509 9512
+ 9697 9513
+ 9532 9535
+ 9699 1
+ 9532 9568
= 9700 9701
spec 9633 9512 9634
spec 9702 9513 9703
* 9509 9672
* 17 9672
+ 9705 9706
* 9532 9025
* 112 9025
+ 9708 9709
= 9710 1
+ 9697 9706
+ 9699 9709
= 9713 9700
= 9709 1
+ 8886 4023
* 112 51
+ 9717 9531
= 9718 9586
spec 53 17 2046
refl 9716
law 9721
subst 9719 8886 17 9720 9722
* 112 231
+ 9717 729
= 9724 9725
* 127 8
+ 284 3146
= 9727 9728
all 9729
spec 74 17 2046
spec 9730 51 9731
spec 9726 112 9732
subst 9715 9716 9513 9723 9733
refl 9712
law 9735
subst 9714 9706 9513 9734 9736
+ 1 9709
= 9710 9738
= 9708 1
* 9509 51
* 9509 112
+ 9741 9742
* 9532 51
* 9532 127
+ 9744 9745
= 9746 1
+ 9509 9742
+ 9532 9745
= 9749 9561
= 9745 1
* 4023 112
* 1 9752
* 9531 127
* 5 9754
= 9755 59
* 9531 1
* 112 3146
= 9757 9758
* 284 1
* 127 59
= 9760 9761
all 9762
spec 86 17 2046
spec 9763 112 9764
spec 9759 112 9765
refl 9753
law 9767
subst 9756 9752 9511 9766 9768
* 9532 1
* 5 9757
= 9770 9771
spec 85 4023 9380
spec 9772 112 9773
subst 9751 9753 9512 9769 9774
refl 9748
law 9776
subst 9750 9742 9512 9775 9777
+ 1 9745
= 9746 9779
spec 53 9509 2046
refl 9743
law 9782
subst 9780 9741 9509 9781 9783
subst 9747 9748 9697 9778 9784
* 9532 231
+ 9744 9770
= 9786 9787
* 9628 8
* 9628 5
* 9628 1
+ 9790 9791
= 9789 9792
all 9793
spec 74 9509 2046
spec 9794 51 9795
spec 9788 112 9796
subst 9740 9743 9697 9785 9797
refl 9707
law 9799
subst 9739 9705 9697 9798 9800
subst 9711 9712 9698 9737 9801
* 9674 1
+ 9770 729
= 9803 9804
* 9629 1
+ 9791 59
= 9806 9807
all 9808
spec 80 9509 2046
spec 9809 17 9810
spec 9805 9672 9811
subst 9696 9707 9698 9802 9812
subst 9696 9698 9526 9704 9813
refl 9693
law 9815
subst 9695 9687 9526 9814 9816
+ 1 9690
= 9691 9818
= 9689 1
* 64 51
* 64 112
+ 9821 9822
* 4021 51
* 4021 127
+ 9824 9825
= 9826 1
+ 64 9822
+ 4021 9825
= 9829 9547
* 4021 1
* 5 70
= 9831 9832
spec 85 5 9380
spec 9833 112 9834
refl 9828
law 9836
subst 9830 9822 9508 9835 9837
+ 1 9825
= 9826 9839
spec 53 64 2046
refl 9823
law 9842
subst 9840 9821 64 9841 9843
subst 9827 9828 9678 9838 9844
* 4021 231
+ 9824 9831
= 9846 9847
* 4023 8
* 4023 5
+ 9850 4087
= 9849 9851
all 9852
spec 74 64 2046
spec 9853 51 9854
spec 9848 112 9855
subst 9820 9823 9678 9845 9856
refl 9688
law 9858
subst 9819 9686 9678 9857 9859
subst 9692 9693 9679 9817 9860
* 9675 1
+ 9831 9803
= 9862 9863
* 9580 1
+ 4087 59
= 9865 9866
all 9867
spec 80 64 2046
spec 9868 9670 9869
spec 9864 9672 9870
subst 9677 9688 9679 9861 9871
subst 9677 9679 9528 9685 9872
* 9671 268
* 9675 245
= 9875 9862
= 245 1
+ 112 51
spec 9280 51 9281
= 1 9055
= 9055 1
+ 112 0
s 9882
= 9062 193
add0 112
law 9885
refl 9883
law 9887
subst 9884 9882 112 9886 9888
addS 112 0
law 9890
subst 9881 9883 268 9889 9891
refl 9878
law 9893
subst 9880 9878 268 9892 9894
subst 9877 9878 9672 9879 9895
refl 9874
law 9897
subst 9876 268 9672 9896 9898
* 1 245
= 9521 9900
= 9520 1
+ 64 9509
+ 9903 17
+ 4021 9532
+ 9905 1
+ 4021 9561
= 9906 9907
spec 9663 9509 9664
spec 9908 17 9909
= 9520 3845
= 9519 1
* 1 9571
* 5 25
+ 4021 59
= 9914 9915
spec 73 5 8937
spec 9916 4023 9917
= 9519 59
= 275 1
= 275 42
= 3146 9375
spec 66 112 2046
spec 9922 17 9923
refl 868
law 9925
subst 9921 314 4023 9924 9926
subst 9920 9580 9571 9589 9927
refl 871
law 9929
subst 9919 868 9571 9928 9930
subst 9912 9913 9903 9918 9931
refl 872
law 9933
subst 9911 871 9903 9932 9934
subst 9902 9904 9671 9910 9935
refl 873
law 9937
subst 9901 872 9671 9936 9938
subst 9669 9874 9673 9899 9939
subst 9669 9673 9528 9873 9940
refl 874
law 9942
subst 9668 873 9528 9941 9943
subst 9524 9529 9518 9667 9944
subst 9523 874 9518 9945 9943
+ 9512 9571
+ 9509 9947
+ 9508 9948
+ 64 9949
+ 17 9950
+ 17 9531
+ 9535 9952
+ 9532 9953
+ 9530 9954
+ 4021 9955
+ 112 9956
= 9957 1
+ 17 9949
+ 64 9959
+ 112 9955
+ 4021 9961
= 9962 9547
= 9961 1
+ 17 9948
+ 9508 9965
+ 112 9954
+ 9530 9967
= 9968 9554
= 9967 1
+ 17 9947
+ 9509 9971
+ 112 9953
+ 9532 9973
= 9974 9561
= 9973 1
+ 9512 9572
+ 112 9952
+ 9535 9978
= 9979 9568
refl 9977
law 9981
subst 9980 9572 9514 9579 9982
+ 112 9568
+ 9535 113
= 9984 9985
spec 9576 9512 9577
spec 9986 9571 9987
subst 9976 9977 9515 9983 9988
refl 9972
law 9990
subst 9975 9971 9515 9989 9991
+ 112 9561
+ 9532 113
= 9993 9994
spec 9576 9509 9577
spec 9995 9947 9996
subst 9970 9972 9516 9992 9997
refl 9966
law 9999
subst 9969 9965 9516 9998 10000
+ 112 9554
+ 9530 113
= 10002 10003
spec 9576 9508 9577
spec 10004 9948 10005
subst 9964 9966 9517 10001 10006
refl 9960
law 10008
subst 9963 9959 9517 10007 10009
+ 112 9547
+ 4021 113
= 10011 10012
spec 9576 64 9577
spec 10013 9949 10014
subst 9958 9960 9518 10010 10015
= 9506 113
= 9505 1
+ 1 4055
+ 51 10019
* 10020 9571
* 5 127
+ 5 10022
+ 51 10023
* 10024 9952
= 10025 1
+ 9508 9697
+ 64 10027
+ 9571 10028
+ 9530 9699
+ 4021 10030
+ 9952 10031
= 10032 1
+ 9512 4023
+ 9509 10034
+ 9508 10035
+ 64 10036
+ 5 10037
+ 9535 9531
+ 9532 10039
+ 9530 10040
+ 4021 10041
+ 17 10042
= 10043 1
+ 5 10036
+ 64 10045
+ 17 10041
+ 4021 10047
= 10048 9547
= 10047 1
+ 5 10035
+ 9508 10051
+ 17 10040
+ 9530 10053
= 10054 9554
= 10053 1
+ 5 10034
+ 9509 10057
+ 17 10039
+ 9532 10059
= 10060 9561
+ 17 9568
+ 9535 25
= 10062 10063
spec 9133 9512 9134
spec 10064 4023 10065
refl 10058
law 10067
subst 10061 10057 9947 10066 10068
+ 17 9561
+ 9532 25
= 10070 10071
spec 9133 9509 9134
spec 10072 10034 10073
subst 10056 10058 9948 10069 10074
refl 10052
law 10076
subst 10055 10051 9948 10075 10077
+ 17 9554
+ 9530 25
= 10079 10080
spec 9133 9508 9134
spec 10081 10035 10082
subst 10050 10052 9949 10078 10083
refl 10046
law 10085
subst 10049 10045 9949 10084 10086
+ 17 9547
+ 4021 25
= 10088 10089
spec 9133 64 9134
spec 10090 10036 10091
subst 10044 10046 9950 10087 10092
+ 4023 10028
+ 5 10094
+ 9531 10031
+ 17 10096
= 10097 25
= 10096 1
+ 4023 10027
+ 64 10100
+ 9531 10030
+ 4021 10102
= 10103 9547
= 10102 1
+ 4023 9697
+ 9508 10106
+ 9531 9699
+ 9530 10108
= 10109 9554
= 10108 1
+ 4023 9512
+ 9509 10112
+ 9531 9535
+ 9532 10114
= 10115 9561
spec 9587 9512 9588
refl 10113
law 10118
subst 10116 10112 10034 10117 10119
+ 9531 9561
+ 9532 9585
= 10121 10122
+ 8716 8
+ 8716 1
+ 5 10125
= 10124 10126
all 10127
spec 34 4023 2046
spec 10128 9509 10129
spec 10123 9512 10130
subst 10111 10113 10035 10120 10131
refl 10107
law 10133
subst 10110 10106 10035 10132 10134
+ 9531 9554
+ 9530 9585
= 10136 10137
spec 10128 9508 10129
spec 10138 9697 10139
subst 10105 10107 10036 10135 10140
refl 10101
law 10142
subst 10104 10100 10036 10141 10143
+ 9531 9547
+ 4021 9585
= 10145 10146
spec 10128 64 10129
spec 10147 10027 10148
subst 10099 10101 10037 10144 10149
refl 10095
law 10151
subst 10098 10094 10037 10150 10152
+ 9952 1
+ 17 9585
= 10154 10155
spec 8790 4023 8791
spec 10156 10028 10157
subst 10033 10095 10038 10153 10158
subst 10033 10038 9950 10093 10159
* 51 9571
* 10019 9571
+ 10161 10162
* 51 9952
* 10023 9952
+ 10164 10165
= 10166 1
+ 9571 10162
+ 9952 10165
= 10169 10154
= 10165 1
+ 9508 9512
+ 9903 10172
+ 9530 9535
+ 9905 10174
= 10175 1
+ 9509 10172
+ 64 10177
+ 9532 10174
+ 4021 10179
= 10180 9547
+ 9532 9554
+ 9530 9561
= 10182 10183
+ 9628 1
+ 5 10185
= 9631 10186
all 10187
spec 34 9509 2046
spec 10188 9508 10189
spec 10184 9512 10190
refl 10178
law 10192
subst 10181 10177 10027 10191 10193
spec 9908 10172 9909
subst 10176 10178 10028 10194 10195
* 4055 9571
+ 9913 10197
* 5 9952
* 10022 9952
+ 10199 10200
= 10201 1
+ 9903 10197
+ 9905 10200
= 10204 9906
= 10200 1
* 4055 5
* 4055 4023
+ 10207 10208
* 10022 17
* 10022 9531
+ 10210 10211
= 10212 1
+ 9508 10208
+ 9530 10211
= 10215 9554
= 10211 1
* 112 4023
* 1 10218
* 127 9531
* 5 10220
= 10221 59
= 10220 1
* 314 112
* 274 127
= 10225 9375
refl 10224
law 10227
subst 10226 314 4023 9924 10228
= 1 10225
* 274 1
* 127 729
= 10231 10232
all 9395
spec 86 112 2046
spec 10234 17 10235
spec 10233 112 10236
subst 10230 10224 10218 10237 10228
subst 10223 10224 9752 10229 10238
subst 10223 9752 9511 9766 10239
refl 10219
law 10241
subst 10222 10218 9511 10240 10242
* 10022 1
* 5 3146
= 10244 10245
spec 85 112 9380
spec 10246 4023 10247
subst 10217 10219 9512 10243 10248
refl 10214
law 10250
subst 10216 10208 9512 10249 10251
+ 1 10211
= 10212 10253
= 10210 1
* 1 148
* 5 146
= 10257 59
spec 9922 5 9923
refl 10256
law 10260
subst 10258 148 2051 10259 10261
spec 10246 5 10247
subst 10255 10256 9508 10262 10263
refl 10209
law 10265
subst 10254 10207 9508 10264 10266
subst 10213 10214 10172 10252 10267
* 10022 25
+ 10210 10244
= 10269 10270
* 4016 8
* 4016 5
* 4016 1
+ 10273 10274
= 10272 10275
all 10276
spec 74 4055 2046
spec 10277 5 10278
spec 10271 4023 10279
subst 10206 10209 10172 10268 10280
refl 10203
law 10282
subst 10205 10197 10172 10281 10283
+ 1 10200
= 10201 10285
refl 10198
law 10287
subst 10286 9913 9903 9918 10288
subst 10202 10203 10173 10284 10289
* 10023 1
+ 59 10244
= 10291 10292
spec 79 4055 8963
spec 10293 9571 10294
subst 10171 10198 10173 10290 10295
subst 10171 10173 10028 10196 10296
refl 10168
law 10298
subst 10170 10162 10028 10297 10299
+ 1 10165
= 10166 10301
= 10164 1
* 51 4023
+ 456 10304
* 51 9531
+ 6096 10306
= 10307 1
+ 5 10304
+ 17 10306
= 10310 25
spec 56 4023 2046
refl 10309
law 10313
subst 10311 10304 4023 10312 10314
+ 1 10306
= 10307 10316
spec 56 5 2046
refl 10305
law 10319
subst 10317 456 5 10318 10320
subst 10308 10309 9571 10315 10321
* 51 25
+ 6096 55
= 10323 10324
* 51 8
+ 456 55
= 10326 10327
all 10328
spec 74 51 2046
spec 10329 5 10330
spec 10325 4023 10331
subst 10303 10305 9571 10322 10332
refl 10163
law 10334
subst 10302 10161 9571 10333 10335
subst 10167 10168 10029 10300 10336
* 10024 1
+ 55 10291
= 10338 10339
spec 9047 10019 9048
spec 10340 9571 10341
subst 10026 10163 10029 10337 10342
subst 10026 10029 9950 10160 10343
* 10020 868
* 10024 275
= 10346 10338
refl 10345
law 10348
subst 10347 868 9571 9928 10349
* 1 275
= 9505 10351
= 655 1
+ 10019 51
+ 10023 51
= 10355 1
+ 51 4055
+ 1 10357
+ 5 231
= 10359 2880
spec 34 1 2046
spec 33 51 10361
spec 10360 4055 10362
+ 4055 51
+ 1 10364
+ 10022 51
+ 5 10366
= 10367 8
+ 10022 1
+ 1 10022
= 10369 10370
spec 15 4055 2046
spec 10371 51 10372
refl 10365
law 10374
subst 10368 10364 10357 10373 10375
+ 10023 1
+ 5 10369
= 10377 10378
spec 22 4055 8832
spec 10379 51 10380
subst 10356 10365 10358 10376 10381
subst 10356 10358 10020 10363 10382
s 10019
= 1 10355
+ 10019 0
s 10386
+ 10023 0
s 10388
= 10389 193
add0 10019
law 10391
refl 10387
law 10393
subst 10390 10386 10019 10392 10394
addS 10019 0
law 10396
subst 10356 10387 10384 10395 10397
refl 10354
law 10399
subst 10385 10354 10384 10398 10400
= 655 193
= 253 1
* 9672 1
* 9025 5
= 10405 1
+ 55 729
+ 456 284
= 10408 1
+ 1 729
+ 5 284
= 10411 8
spec 9922 1 9923
refl 10410
law 10414
subst 10412 729 4055 10413 10415
+ 1 284
= 10408 10417
refl 10407
law 10419
subst 10418 55 1 9440 10420
subst 10409 10410 10019 10416 10421
* 9025 1
+ 55 3146
= 10423 10424
spec 9047 112 9048
spec 10425 1 10426
subst 10406 10407 10019 10422 10427
= 253 64
refl 364
law 10430
subst 10429 268 9672 9896 10431
subst 10403 10404 10019 10428 10432
refl 867
law 10434
subst 10402 364 10019 10433 10435
subst 10353 10384 10354 10401 10436
subst 10353 10354 10020 10383 10437
refl 869
law 10439
subst 10352 867 10020 10438 10440
subst 10018 10345 10021 10350 10441
subst 10018 10021 9950 10344 10442
refl 870
law 10444
subst 10017 869 9950 10443 10445
subst 9507 9951 9518 10016 10446
subst 9507 9518 874 9946 10447
gen 10448
gen 10449
gen 10450
gen 10451
mp 879 9504 10452
intro 10453
imp 349 8240
all 10455
imp 10456 89
all 10457
imp 10458 89
imp 204 10459
all 10460
spec 10460 1 2046
spec 92 1 2046
mp 92 10462 10463
intro 10464
imp 376 8240
all 10466
imp 10467 89
all 10468
imp 10469 89
imp 241 10470
imp 10460 10471
all 10472
= 7 0
imp 10474 89
all 10475
imp 10476 89
imp 10477 857
all 10478
imp 10479 89
all 10480
imp 10481 89
imp 97 10482
ind 10460
* 6 112
s 10485
* 10486 1
* 392 0
s 10488
= 10487 10489
imp 10490 89
all 10491
imp 10492 89
imp 10477 10493
all 10494
spec 10480 0 2046
spec 181 1 2046
imp 97 186
imp 474 10498
imp 108 6187
imp 1348 10500
all 10501
spec 125 193 2046
spec 10502 0 10503
spec 10499 1 10504
mp 10477 10505 2046
spec 97 1 2046
mp 97 10506 10507
mp 180 10497 10508
intro 10509
dne 10510
intro 10511
gen 10512
mp 10495 10496 10513
intro 10514
intro 10515
mp 10483 10484 10516
spec 8179 5 8180
mp 102 10518 8182
mp 241 10519 2046
mp 204 2046 10520
= 7 245
imp 10522 89
all 10523
imp 10524 89
* 7667 17
s 10526
= 8250 10527
imp 10528 89
all 10529
imp 10530 89
imp 10525 10531
all 10532
imp 10533 89
all 10534
imp 10535 89
* 813 5
= 10537 8464
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
= 113 112
imp 10544 89
all 10545
imp 10546 89
* 919 5
= 10548 8476
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 313 10555
imp 8402 10556
imp 7665 10557
imp 7658 10558
imp 7203 7715
imp 235 10560
all 10561
* 996 5
s 8502
= 10563 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 241 10571
imp 2930 10572
imp 10562 10573
imp 7711 10574
all 10575
= 231 590
imp 10577 89
all 10578
imp 10579 89
= 59 1001
imp 10581 89
all 10582
imp 10583 89
imp 797 10584
imp 235 10585
all 10586
* 1029 5
* 6914 1
s 10589
= 10588 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 241 10597
imp 808 10598
imp 10587 10599
imp 10580 10600
all 10601
all 10602
spec 829 112 2046
spec 10603 17 10604
spec 10576 17 10605
spec 10559 5 10606
mp 793 10607 2046
mp 804 10608 2046
spec 92 17 2046
mp 10547 10609 10610
mp 1051 10611 2046
= 7 248
imp 10613 89
all 10614
imp 10615 89
* 8607 17
s 10617
= 8635 10618
imp 10619 89
all 10620
imp 10621 89
imp 10616 10622
all 10623
imp 10624 89
all 10625
imp 10626 89
= 7 554
imp 10628 89
all 10629
imp 10630 89
* 7932 1
* 7963 17
s 10633
= 10632 10634
imp 10635 89
all 10636
imp 10637 89
imp 10631 10638
all 10639
imp 10640 89
all 10641
imp 10642 89
* 127 10618
+ 10644 17
* 8607 10645
s 10646
= 8635 10647
imp 10648 89
all 10649
imp 10650 89
imp 10616 10651
all 10652
* 17 8464
+ 10654 1
spec 10641 10655 2046
* 1029 1
= 10657 5
imp 10658 89
all 10659
imp 10660 89
s 8708
* 8304 10662
* 112 10662
+ 10664 5
* 7667 10665
s 10666
= 1 10647
* 8607 1
s 10669
* 127 10670
+ 10671 1
* 8607 10672
s 10673
* 8609 10670
= 10674 10675
* 7963 1
s 10677
* 5 10678
+ 10679 1
* 7963 10680
s 10681
* 7963 5
s 10683
* 10684 10678
= 10682 10685
all 10686
spec 840 7667 2046
spec 10687 112 10688
spec 10676 5 10689
refl 10667
law 10691
subst 10668 10667 10663 10690 10692
= 1 127
imp 10694 89
* 8609 10618
= 8635 10696
imp 10697 89
all 10698
imp 10699 89
* 7963 247
s 10701
= 10657 10702
imp 10703 89
all 10704
imp 10705 89
* 10702 5
= 10657 10707
imp 10708 89
all 10709
imp 10710 89
imp 10706 10711
= 8559 17
imp 10713 89
all 10714
imp 10715 89
= 8559 69
imp 10717 89
all 10718
imp 10719 89
imp 10716 10720
all 10721
* 193 553
s 10723
spec 740 10724 2046
spec 10722 8304 10725
spec 10712 10662 10726
= 10632 10702
imp 10728 89
all 10729
imp 10730 89
imp 2149 10731
spec 10732 1 2046
spec 210 1 2046
spec 209 127 10734
spec 743 1 2046
spec 742 127 10736
mp 10616 10737 2046
mp 3858 10735 10738
mp 10695 10739 2046
mp 283 10733 10740
mp 8639 10727 10741
mp 10700 2046 10742
intro 10743
* 7963 112
s 10745
* 10702 10746
= 10632 10747
imp 10748 89
all 10749
imp 10750 89
subst 3148 1 127 2046 3323
* 554 1001
s 10753
* 10754 1
= 10755 5
imp 10756 89
all 10757
imp 10758 89
* 10662 8304
= 1 10696
* 8609 1
* 1 8609
= 10762 10763
spec 66 8304 2046
spec 10764 10662 10765
refl 10663
law 10767
subst 10761 10663 10760 10766 10768
* 6884 1
= 10770 10618
imp 10771 89
all 10772
imp 10773 89
= 10755 10746
imp 10775 89
all 10776
imp 10777 89
* 10746 5
= 10755 10779
imp 10780 89
all 10781
imp 10782 89
imp 10778 10783
* 1103 1034
s 10785
* 10786 1
= 10787 17
imp 10788 89
all 10789
imp 10790 89
= 10787 69
imp 10792 89
all 10793
imp 10794 89
imp 10791 10795
all 10796
spec 740 6855 2046
spec 10797 10662 10798
spec 10784 8304 10799
* 6855 17
= 10801 10662
spec 10772 17 2046
mp 10802 10803 2046
intro 10804
mp 10774 10800 10805
subst 10759 10760 10663 10769 10806
subst 10751 127 1 10752 10807
mp 10700 2046 10808
intro 10809
mp 10695 10744 10810
intro 10811
dne 10812
subst 10661 10663 10667 10693 10813
intro 10814
gen 10815
mp 10653 10656 10816
intro 10817
mp 10643 2046 10818
intro 10819
gen 10820
mp 10540 2046 10821
intro 10822
dne 10823
mp 10627 2046 10824
intro 10825
gen 10826
mp 10543 10612 10827
intro 10828
dne 10829
mp 10536 2046 10830
intro 10831
gen 10832
mp 10458 10521 10833
intro 10834
dne 10835
intro 10836
intro 10837
gen 10838
mp 10473 10517 10839
mp 10461 10465 10840
intro 10841
intro 10842
gen 10843
gen 10844
mp 866 10454 10845
intro 10846
s 148
* 17 10848
+ 10849 5
* 112 10850
s 10851
= 10852 1
* 17 17
* 5 10854
* 1 10855
* 1 17
+ 10857 4021
+ 10856 10858
+ 51 10859
s 314
* 10861 10848
= 1 10862
= 10862 1
+ 51 4021
+ 51 10857
* 10865 10866
+ 51 4023
+ 51 2051
* 10868 10869
= 10870 1
+ 10856 4021
+ 10866 10872
* 5 9511
+ 10874 4023
+ 10869 10875
= 10876 1
+ 10857 10872
+ 51 10878
+ 2051 10875
+ 51 10880
= 10881 231
+ 10874 1
+ 2051 10883
+ 2051 1
+ 10874 10885
= 10884 10886
+ 1967 8
+ 5 1968
= 10888 10889
all 10890
spec 34 10857 2046
spec 10891 10856 10892
spec 10887 4021 10893
refl 10879
law 10895
subst 10882 10878 10859 10894 10896
+ 10869 1
+ 51 10885
= 10898 10899
spec 2882 10857 2883
spec 10900 10872 10901
subst 10877 10879 10860 10897 10902
* 51 10866
* 4021 10866
+ 10904 10905
* 51 10869
* 4023 10869
+ 10907 10908
= 10909 1
+ 10866 10905
+ 10869 10908
= 10912 10898
= 10908 1
+ 4021 10856
+ 4023 1
+ 1 4023
= 10916 10917
spec 15 4021 2046
spec 10918 10856 10919
* 4021 10857
+ 9824 10921
* 4023 51
* 4023 2051
+ 10923 10924
= 10925 1
+ 4021 10921
+ 4023 10924
= 10928 10916
= 10924 1
* 1 10854
* 5 10931
* 5 9510
* 17 10933
= 10934 1
* 64 10854
spec 9833 10854 9834
* 59 10854
* 69 9510
* 1 9510
= 10939 10940
= 70 10857
spec 66 5 2046
spec 10942 1 10943
refl 10938
law 10945
subst 10941 59 64 10944 10946
= 1 10939
spec 4047 1 4048
spec 84 10854 10949
subst 10948 10938 10932 10950 10946
subst 10935 10938 10936 10947 10951
subst 10935 10936 10856 10937 10952
* 17 10857
* 5 10954
* 112 2051
* 17 10956
= 10957 70
= 10956 1
* 10857 17
* 2051 1
* 5 729
= 10961 10962
spec 85 17 9380
spec 10963 17 10964
* 70 17
* 148 112
= 10967 4055
spec 4078 1 4079
refl 10966
law 10970
subst 10968 70 10857 10969 10971
= 1 10967
spec 9763 1 9764
spec 4046 17 10974
subst 10973 10966 10954 10975 10971
subst 10959 10966 10960 10972 10976
subst 10959 10960 10931 10965 10977
refl 10955
law 10979
subst 10958 10954 10931 10978 10980
spec 4089 10857 4090
subst 10930 10955 10932 10981 10982
subst 10930 10932 10856 10953 10983
refl 10927
law 10985
subst 10929 10921 10856 10984 10986
+ 1 10924
= 10925 10988
spec 53 4021 2046
refl 10922
law 10991
subst 10989 9824 4021 10990 10992
subst 10926 10927 10915 10987 10993
* 4023 231
+ 10923 4087
= 10995 10996
* 9531 8
* 9531 5
+ 10999 9757
= 10998 11000
all 11001
spec 74 4021 2046
spec 11002 51 11003
spec 10997 10857 11004
subst 10914 10922 10915 10994 11005
subst 10914 10915 10872 10920 11006
refl 10911
law 11008
subst 10913 10905 10872 11007 11009
+ 1 10908
= 10909 11011
= 10907 1
* 51 51
* 51 10857
+ 11014 11015
* 51 2051
+ 11014 11017
= 11018 1
+ 51 11015
+ 51 11017
= 11021 231
spec 56 10857 2046
refl 11020
law 11024
subst 11022 11015 10857 11023 11025
+ 1 11017
= 11018 11027
spec 56 51 2046
refl 11016
law 11030
subst 11028 11014 51 11029 11031
subst 11019 11020 10866 11026 11032
* 51 231
+ 11014 55
= 11034 11035
spec 10329 51 10330
spec 11036 10857 11037
subst 11013 11016 10866 11033 11038
refl 10906
law 11040
subst 11012 10904 10866 11039 11041
subst 10910 10911 10873 11010 11042
* 10868 1
+ 55 4087
= 11044 11045
spec 9047 4021 9048
spec 11046 10866 11047
subst 10871 10906 10873 11043 11048
subst 10871 10873 10860 10903 11049
* 10865 831
* 10868 10848
= 11052 11044
= 10848 1
+ 10857 51
+ 1 2051
= 10885 11056
spec 15 10857 2046
spec 11057 51 11058
s 10857
+ 2051 51
= 1 11061
= 11061 1
+ 10857 0
s 11064
s 2052
= 11066 193
add0 10857
law 11068
refl 11065
law 11070
subst 11067 11064 10857 11069 11071
addS 10857 0
law 11073
subst 11063 11065 11060 11072 11074
refl 11055
law 11076
subst 11062 11055 11060 11075 11077
= 10848 193
refl 831
law 11080
subst 11079 70 10857 10969 11081
subst 11054 11060 11055 11078 11082
subst 11054 11055 10866 11059 11083
refl 11051
law 11085
subst 11053 831 10866 11084 11086
* 1 10848
= 10862 11088
= 10861 1
+ 4021 51
spec 10918 51 10919
s 4021
+ 4023 51
= 1 11094
= 11094 1
+ 4021 0
s 11097
+ 4023 0
s 11099
= 11100 193
add0 4021
law 11102
refl 11098
law 11104
subst 11101 11097 4021 11103 11105
addS 4021 0
law 11107
subst 11096 11098 11093 11106 11108
refl 11091
law 11110
subst 11095 11091 11093 11109 11111
= 10861 193
refl 836
law 11114
subst 11113 69 4021 4080 11115
subst 11090 11093 11091 11112 11116
subst 11090 11091 10865 11092 11117
refl 837
law 11119
subst 11089 836 10865 11118 11120
subst 10864 11051 10867 11087 11121
subst 10864 10867 10860 11050 11122
subst 10863 837 10860 11123 11120
+ 10859 51
+ 2051 4023
+ 10874 11126
+ 11127 51
= 11128 1
+ 51 10858
+ 10856 11130
+ 10874 231
+ 51 10883
= 11132 11133
* 17 9534
+ 11135 8
+ 11135 1
+ 5 11137
= 11136 11138
all 11139
spec 34 10856 2046
spec 11140 51 11141
spec 11134 10858 11142
+ 10858 51
+ 10856 11144
+ 11126 51
+ 10874 11146
= 11147 10883
= 11146 1
+ 10857 10865
+ 2051 231
= 11151 10899
spec 10891 51 10892
spec 11152 4021 11153
+ 10857 11091
+ 2051 11094
= 11156 10885
refl 11155
law 11158
subst 11157 11091 10865 11092 11159
+ 11126 1
+ 2051 10916
= 11161 11162
+ 1967 5
+ 11164 1
= 11165 10888
all 11166
spec 23 10857 2046
spec 11167 4021 11168
spec 11163 51 11169
subst 11149 11155 11150 11160 11170
subst 11149 11150 11130 11154 11171
refl 11145
law 11173
subst 11148 11144 11130 11172 11174
+ 11127 1
+ 10874 11161
= 11176 11177
+ 11135 5
+ 11179 1
= 11180 11136
all 11181
spec 23 10856 2046
spec 11182 10858 11183
spec 11178 51 11184
subst 11129 11145 11131 11175 11185
subst 11129 11131 10860 11143 11186
s 10859
= 1 11128
+ 10859 0
s 11190
+ 11127 0
s 11192
= 11193 193
add0 10859
law 11195
refl 11191
law 11197
subst 11194 11190 10859 11196 11198
addS 10859 0
law 11200
subst 11129 11191 11188 11199 11201
refl 11125
law 11203
subst 11189 11125 11188 11202 11204
= 10852 193
= 10851 1
* 1 4021
+ 11208 5
+ 1 11209
* 17 11210
* 5 4023
+ 11212 17
+ 5 11213
* 112 11214
= 11215 1
* 17 11209
+ 70 11217
* 112 11213
+ 148 11219
= 11220 1
+ 10857 11217
+ 2051 11219
= 11223 10885
= 11219 1
* 17 11208
+ 11226 69
* 112 11212
+ 11228 314
= 11229 1
+ 10856 69
+ 10874 314
= 11232 10883
refl 11231
law 11234
subst 11233 69 4021 4080 11235
+ 1 314
= 11229 11237
= 11228 1
* 17 4021
* 1 11240
* 5 10218
= 11242 59
= 10218 1
* 4021 17
spec 4089 17 4090
* 69 17
= 10224 4055
refl 11247
law 11249
subst 11248 69 4021 4080 11250
= 1 10224
* 314 1
* 112 70
= 11253 11254
spec 9763 5 9764
spec 11255 17 11256
subst 11252 11247 11240 11257 11250
subst 11244 11247 11245 11251 11258
subst 11244 11245 10855 11246 11259
refl 11241
law 11261
subst 11243 11240 10855 11260 11262
* 10857 4021
spec 10963 4021 10964
* 70 4021
* 148 4023
= 11267 9509
refl 11266
law 11269
subst 11268 70 10857 10969 11270
= 1 11267
spec 4046 4021 10974
subst 11272 11266 11226 11273 11270
subst 11239 11266 11264 11271 11274
subst 11239 11264 11241 11265 11275
subst 11239 11241 10856 11263 11276
refl 11227
law 11278
subst 11238 11226 10856 11277 11279
subst 11230 11231 10872 11236 11280
+ 11212 1
* 112 11282
+ 11228 729
= 11283 11284
spec 9730 11208 9731
spec 11285 5 11286
subst 11225 11227 10872 11281 11287
refl 11222
law 11289
subst 11224 11217 10872 11288 11290
+ 1 11219
= 11220 11292
refl 11218
law 11294
subst 11293 70 10857 10969 11295
subst 11221 11222 10878 11291 11296
spec 9730 1 9731
spec 8899 11209 11298
subst 11216 11218 10878 11297 11299
subst 11216 10878 10859 10894 11300
= 10851 729
= 10850 1
+ 11209 1
+ 11213 5
= 11305 1
+ 11208 13
+ 11212 8
+ 5 11282
= 11308 11309
* 17 9531
+ 11311 8
+ 11311 1
+ 5 11313
= 11312 11314
all 11315
spec 34 11208 2046
spec 11316 1 11317
spec 11310 5 11318
+ 11208 8
+ 11212 18
= 11321 11282
refl 11320
law 11323
subst 11322 8 13 9091 11324
+ 11213 1
+ 11212 25
= 11326 11327
+ 11311 5
+ 11329 1
= 11330 11312
all 11331
spec 23 11208 2046
spec 11332 5 11333
spec 11328 1 11334
subst 11306 11320 11307 11325 11335
subst 11306 11307 11210 11319 11336
= 10850 13
= 10849 1
* 5 10866
* 17 10869
= 11341 1
+ 5 11208
spec 8213 11208 8214
* 5 10857
+ 8883 11345
* 17 2051
+ 8886 11347
= 11348 1
+ 5 11345
+ 17 11347
= 11351 25
= 11347 1
* 64 17
spec 9833 17 9834
* 59 17
* 69 112
= 11357 4055
refl 11356
law 11359
subst 11358 59 64 10944 11360
= 1 11357
spec 84 17 10949
subst 11362 11356 11345 11363 11360
subst 11353 11356 11354 11361 11364
subst 11353 11354 11208 11355 11365
refl 11350
law 11367
subst 11352 11345 11208 11366 11368
+ 1 11347
= 11348 11370
refl 11346
law 11372
subst 11371 8883 5 8909 11373
subst 11349 11350 11343 11369 11374
spec 8916 10857 8917
subst 11342 11346 11343 11375 11376
subst 11342 11343 11209 11344 11377
= 10849 70
refl 832
law 11380
subst 11379 831 10866 11084 11381
subst 11339 11340 11209 11378 11382
refl 833
law 11384
subst 11338 832 11209 11383 11385
subst 11303 11304 11210 11337 11386
refl 834
law 11388
subst 11302 833 11210 11387 11389
subst 11207 11211 10859 11301 11390
refl 835
law 11392
subst 11206 834 10859 11391 11393
subst 10853 11188 11125 11205 11394
subst 10853 11125 10860 11187 11395
subst 10853 10860 837 11124 11396
gen 11397
gen 11398
gen 11399
mp 841 10847 11400
intro 11401
* 6202 5
* 6855 1
s 11404
= 11403 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
= 58 247
imp 11413 89
all 11414
spec 7664 193 2046
spec 528 1 2046
mp 528 11416 11417
imp 965 186
imp 3719 11419
spec 10502 17 10503
spec 11420 112 11421
+ 193 5
= 11423 17
spec 347 5 2046
+ 6 17
= 11426 1
+ 51 13
+ 168 5
= 1 11429
= 11429 1
+ 51 17
+ 11432 5
= 11433 1
+ 51 18
= 11435 231
refl 2880
law 11437
subst 11436 8 13 9091 11438
+ 11432 1
+ 51 25
= 11440 11441
spec 2882 5 2883
spec 11442 1 11443
subst 11434 2880 11428 11439 11444
= 11429 13
= 168 1
+ 5 51
spec 8213 51 8214
+ 17 51
= 1 11450
= 11450 1
s 3028
+ 17 0
s 11454
= 11455 193
add0 5
law 11457
refl 11453
law 11459
subst 11456 3028 5 11458 11460
addS 5 0
law 11462
subst 11452 11453 6 11461 11463
refl 11448
law 11465
subst 11451 11448 6 11464 11466
subst 11447 11448 2878 11449 11467
refl 7
law 11469
subst 11446 6 2878 11468 11470
subst 11431 2879 11428 11445 11471
subst 11430 7 11428 11472 11470
+ 231 5
spec 2882 1 2883
spec 2881 5 11475
= 11426 42
= 6 1
+ 1 51
spec 15 1 2046
spec 14 51 11480
= 1 11448
= 11448 1
s 3019
= 11453 193
refl 11484
law 11486
subst 11485 3019 1 3035 11487
addS 1 0
law 11489
subst 11483 11484 193 11488 11490
refl 11479
law 11492
subst 11482 11479 193 11491 11493
subst 11478 11479 231 11481 11494
refl 11423
law 11496
subst 11477 193 231 11495 11497
subst 11427 11474 11428 11476 11498
subst 11427 11428 7 11473 11499
subst 11427 7 17 2046 11500
mp 11424 11425 11501
intro 11502
mp 349 11422 11503
mp 1391 11504 2046
mp 313 11418 11505
* 7814 5
s 10770
= 11507 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
* 6202 1
* 6201 6201
* 6201 11517
s 11518
= 11516 11519
imp 11520 89
all 11521
= 231 6201
imp 11523 89
all 11524
imp 11525 89
spec 781 809 2046
= 231 253
imp 11528 89
all 11529
imp 11530 89
imp 235 11531
imp 8410 11532
spec 646 168 2046
spec 11533 247 11534
mp 8406 11535 8441
mp 7711 11536 2046
mp 11526 11527 11537
* 248 1001
s 11539
* 11540 5
s 10755
= 11541 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
* 245 17
* 245 7813
* 11550 11551
+ 11552 5
* 7814 11553
= 11554 11508
imp 11555 89
all 11556
imp 11557 89
* 268 6201
* 5539 11559
+ 11560 1
spec 11547 11561 2046
* 6202 11561
* 6855 11560
s 11564
= 11563 11565
spec 11556 11560 2046
= 11554 1
* 6202 11560
+ 11569 11516
* 7814 11552
+ 11571 11507
= 11572 1
+ 11569 11519
* 7813 7813
* 7813 11575
s 11576
+ 11571 11577
= 11578 1
* 918 11560
s 11580
+ 11569 11581
* 6768 11552
s 11583
+ 11571 11584
= 11585 1
+ 6202 918
* 11587 11560
s 11588
+ 7814 6768
* 11590 11552
s 11591
* 1 11552
s 11593
= 11592 11594
= 1 6884
= 6884 1
+ 268 168
* 11598 553
s 11599
+ 245 268
* 11601 590
s 11602
= 11603 1
+ 6201 918
s 11605
= 1 11590
+ 7814 1
+ 7813 1
s 11609
= 11608 11610
spec 11 6201 2046
spec 11611 918 11612
refl 11587
law 11614
subst 11607 11587 11606 11613 11615
= 11603 193
* 11601 1
+ 256 364
= 11618 11619
+ 248 5
* 11621 1
* 248 1
+ 11623 59
= 11622 11624
all 11625
spec 80 268 2046
spec 11626 168 11627
spec 11620 553 11628
refl 11600
law 11630
subst 11617 11599 11605 11629 11631
subst 11604 11606 11587 11616 11632
s 4985
= 6884 11634
+ 268 17
s 11636
= 1 11601
addS 268 17
law 11639
refl 11598
law 11641
subst 11638 11598 11637 11640 11642
= 248 193
+ 245 112
= 1 11645
refl 11636
law 11647
subst 11646 11636 127 2046 11648
refl 245
law 11650
subst 11644 127 11636 11649 11651
subst 9054 11637 11598 11643 11652
refl 6855
law 11654
subst 11635 245 11598 11653 11655
subst 11597 11600 11587 11633 11656
subst 11596 6855 11587 11657 11655
refl 11589
law 11659
subst 11595 11587 6855 11658 11660
+ 11569 11580
s 11662
+ 11571 11583
s 11664
= 11665 193
= 1 11591
* 11590 1
* 7814 1
* 6768 1
+ 11669 11670
= 11668 11671
+ 11540 5
* 11673 1
* 11540 1
+ 11675 59
= 11674 11676
all 11677
spec 80 6202 2046
spec 11678 918 11679
spec 11672 11560 11680
refl 11588
law 11682
subst 11667 11588 11662 11681 11683
refl 11663
law 11685
subst 11666 11662 11588 11684 11686
addS 11569 11580
law 11688
subst 11586 11663 11589 11687 11689
subst 11586 11589 11565 11661 11690
+ 11571 193
= 11578 11692
= 1 11583
= 11583 1
* 168 5539
* 553 11559
* 11696 11697
* 590 11551
* 1 11699
= 11700 11576
* 268 11550
= 1 11702
= 11702 1
* 268 475
* 245 5920
= 11706 256
refl 11705
law 11708
subst 11707 475 553 2046 11709
+ 11212 2051
+ 4021 11711
+ 5 11712
= 1 11706
= 11706 1
+ 5 4021
* 9672 11716
* 9025 9513
= 11718 1
+ 11716 11711
+ 9513 1
+ 17 10916
= 11721 11722
spec 8790 4021 8791
spec 11723 11711 11724
* 51 11716
* 112 11716
+ 11726 11727
* 51 9513
* 127 9513
+ 11729 11730
= 11731 1
+ 11716 11727
+ 9513 11730
= 11734 11721
= 11730 1
+ 2051 11212
+ 1 1967
= 1968 11738
spec 15 2051 2046
spec 11739 11212 11740
* 112 4021
+ 148 11742
* 127 4023
+ 146 11744
= 11745 1
+ 2051 11742
+ 1967 11744
= 11748 1968
= 11744 1
* 5 314
* 17 274
= 11752 70
refl 11751
law 11754
subst 11753 314 4023 9924 11755
* 2051 17
* 1967 1
* 17 3146
= 11758 11759
spec 4047 112 4048
spec 11760 17 11761
* 148 17
* 146 112
= 11764 4055
refl 11763
law 11766
subst 11765 148 2051 10259 11767
= 1 11764
* 146 1
* 127 70
= 11770 11771
spec 10234 5 10235
spec 11772 17 11773
subst 11769 11763 11742 11774 11767
subst 11750 11763 11757 11768 11775
subst 11750 11757 11751 11762 11776
subst 11750 11751 11212 11756 11777
refl 11747
law 11779
subst 11749 11742 11212 11778 11780
+ 1 11744
= 11745 11782
refl 11743
law 11784
subst 11783 148 2051 10259 11785
subst 11746 11747 11737 11781 11786
* 127 25
+ 146 3146
= 11788 11789
* 247 8
+ 4051 9041
= 11791 11792
all 11793
spec 74 112 2046
spec 11794 5 11795
spec 11790 4021 11796
subst 11736 11743 11737 11787 11797
subst 11736 11737 11711 11741 11798
refl 11733
law 11800
subst 11735 11727 11711 11799 11801
+ 1 11730
= 11731 11803
= 11729 1
* 51 4021
+ 456 11806
+ 6096 10304
= 11808 1
+ 5 11806
+ 17 10304
= 11811 25
spec 56 4021 2046
refl 11810
law 11814
subst 11812 11806 4021 11813 11815
+ 1 10304
= 11808 11817
refl 11807
law 11819
subst 11818 456 5 10318 11820
subst 11809 11810 11716 11816 11821
spec 10325 4021 10331
subst 11805 11807 11716 11822 11823
refl 11728
law 11825
subst 11804 11726 11716 11824 11826
subst 11732 11733 11720 11802 11827
spec 10425 11716 10426
subst 11719 11728 11720 11828 11829
subst 11719 11720 11713 11725 11830
* 9672 475
* 9025 5920
= 11833 10423
= 5920 1
* 11432 5
* 9672 17
= 11837 1
+ 456 69
+ 6096 314
= 11840 1
+ 5 69
+ 17 314
= 11843 25
refl 11842
law 11845
subst 11844 69 4021 4080 11846
= 11840 11237
refl 11839
law 11849
subst 11848 456 5 10318 11850
subst 11841 11842 11716 11847 11851
= 10404 10407
spec 9047 17 9048
spec 11853 5 11854
subst 11838 11839 11716 11852 11855
= 5920 10857
= 268 1
spec 7314 51 7315
= 1 9878
= 9878 1
= 9883 193
add0 17
law 11863
refl 11455
law 11865
subst 11862 11454 17 11864 11866
addS 17 0
law 11868
subst 11861 11455 168 11867 11869
refl 11450
law 11871
subst 11860 11450 168 11870 11872
subst 11858 11450 11432 11859 11873
refl 475
law 11875
subst 11857 168 11432 11874 11876
subst 11835 11836 11716 11856 11877
refl 11832
law 11879
subst 11834 475 11716 11878 11880
* 1 5920
= 11706 11882
subst 11883 268 9672 9896 11709
subst 11715 11832 11717 11881 11884
subst 11715 11717 11713 11831 11885
subst 11714 11705 11713 11886 11709
+ 5 2051
* 11432 11888
+ 17 1967
* 9672 11890
= 11891 1
+ 4021 11212
+ 11888 11893
+ 4023 11311
+ 11890 11895
= 11896 1
+ 2051 11893
+ 5 11898
+ 1967 11895
+ 17 11900
= 11901 25
= 11900 1
+ 4021 11737
+ 1967 11311
+ 4023 11905
= 11906 10916
refl 11904
law 11908
subst 11907 11737 11711 11741 11909
+ 1967 10916
+ 4023 1968
= 11911 11912
+ 1981 8
+ 5 1982
= 11914 11915
all 11916
spec 34 2051 2046
spec 11917 4021 11918
spec 11913 11212 11919
subst 11903 11904 11712 11910 11920
refl 11899
law 11922
subst 11902 11898 11712 11921 11923
+ 11890 1
+ 17 1968
= 11925 11926
spec 8790 2051 8791
spec 11927 11893 11928
subst 11897 11899 11713 11924 11929
* 51 11888
* 17 11888
+ 11931 11932
* 51 11890
* 112 11890
+ 11934 11935
= 11936 1
+ 11888 11932
+ 11890 11935
= 11939 11925
= 11935 1
+ 69 11347
* 112 1967
+ 314 11943
= 11944 1
+ 4021 11347
+ 4023 11943
= 11947 10916
= 11943 1
* 4021 112
spec 4089 112 4090
* 314 127
= 11952 9375
refl 11357
law 11954
subst 11953 69 4021 4080 11955
= 1 11952
spec 11255 112 11256
subst 11957 11357 11347 11958 11955
subst 11949 11357 11950 11956 11959
subst 11949 11950 11212 11951 11960
refl 11946
law 11962
subst 11948 11347 11212 11961 11963
+ 1 11943
= 11944 11965
refl 11942
law 11967
subst 11966 69 4021 4080 11968
subst 11945 11946 11893 11964 11969
* 112 25
+ 314 729
= 11971 11972
spec 9730 5 9731
spec 11973 2051 11974
subst 11941 11942 11893 11970 11975
refl 11938
law 11977
subst 11940 11932 11893 11976 11978
+ 1 11935
= 11936 11980
= 11934 1
+ 456 11017
* 51 1967
+ 6096 11984
= 11985 1
+ 5 11017
+ 17 11984
= 11988 25
spec 56 2051 2046
refl 11987
law 11991
subst 11989 11017 2051 11990 11992
+ 1 11984
= 11985 11994
refl 11983
law 11996
subst 11995 456 5 10318 11997
subst 11986 11987 11888 11993 11998
spec 10325 2051 10331
subst 11982 11983 11888 11999 12000
refl 11933
law 12002
subst 11981 11931 11888 12001 12003
subst 11937 11938 11894 11979 12004
spec 11853 11888 11854
subst 11892 11933 11894 12005 12006
subst 11892 11894 11713 11930 12007
* 11432 5539
* 9672 11550
= 12010 10404
= 11550 1
* 9672 5
* 9025 17
= 12014 1
+ 456 148
+ 6096 146
= 12017 1
+ 5 148
+ 17 146
= 12020 25
refl 12019
law 12022
subst 12021 148 2051 10259 12023
+ 1 146
= 12017 12025
refl 12016
law 12027
subst 12026 456 5 10318 12028
subst 12018 12019 11888 12024 12029
spec 10425 5 10426
subst 12015 12016 11888 12030 12031
= 11550 10857
refl 5539
law 12034
subst 12033 268 9672 9896 12035
subst 12012 12013 11888 12032 12036
refl 12009
law 12038
subst 12011 5539 11888 12037 12039
* 1 11550
= 11702 12041
refl 11696
law 12043
subst 12042 168 11432 11874 12044
subst 11704 12009 11889 12040 12045
subst 11704 11889 11713 12008 12046
subst 11704 11713 11705 11887 12047
subst 11704 11705 6201 11710 12048
subst 11703 11696 6201 12049 12044
* 7813 1
= 12051 11576
= 1 11699
= 11699 1
* 553 268
* 12055 6201
* 590 245
* 12057 7813
* 1 7813
= 12058 12059
spec 4999 268 5000
refl 12056
law 12062
subst 12060 12055 6201 12061 12063
= 1 12058
* 12057 1
* 590 256
= 12066 12067
spec 5030 268 5031
spec 12068 6201 12069
subst 12065 12056 11697 12070 12063
subst 12054 12056 11517 12064 12071
refl 11697
law 12073
subst 12053 11697 11517 12072 12074
refl 11518
law 12076
subst 12052 11517 11697 12075 12077
subst 11701 6201 11696 12050 12078
* 11550 1
* 6768 12080
* 11702 4004
= 12081 12082
* 6814 59
* 1001 1
* 253 12085
= 12084 12086
all 12087
* 248 17
* 12089 59
* 598 70
= 12090 12091
all 12092
all 12093
spec 788 168 2046
spec 12094 553 12095
spec 12088 5539 12096
spec 12083 11559 12097
subst 11695 11698 11518 12079 12098
refl 11580
law 12100
subst 11694 11580 11518 12099 12101
refl 11574
law 12103
subst 11693 11518 11580 12102 12104
subst 11579 11582 11565 11691 12105
+ 11571 1
= 11572 12107
refl 11570
law 12109
subst 12108 11516 11519 2046 12110
subst 11573 11574 11565 12106 12111
+ 11552 1
* 7814 12113
+ 11571 11669
= 12114 12115
* 11540 8
+ 11541 11675
= 12117 12118
all 12119
spec 74 6202 2046
spec 12120 11560 12121
spec 12116 1 12122
subst 11568 11570 11565 12112 12123
mp 11566 11567 12124
intro 12125
mp 11558 11562 12126
intro 12127
mp 11549 2046 12128
intro 12129
gen 12130
mp 11522 11538 12131
intro 12132
dne 12133
mp 11515 2046 12134
intro 12135
gen 12136
mp 11415 11506 12137
intro 12138
dne 12139
mp 11412 2046 12140
intro 12141
gen 12142
mp 240 2046 12143
intro 12144
dne 12145
intro 12146
intro 12147
intro 12148
intro 12149
gen 12150
gen 12151
gen 12152
gen 12153
mp 830 11402 12154
intro 12155
* 274 69
= 12157 1
* 112 83
* 112 69
* 127 12160
= 12161 1
* 112 9832
* 146 148
= 1 12164
spec 11772 70 11773
refl 784
law 12167
subst 12165 784 12163 12166 12168
= 12161 3146
= 12160 1
* 17 148
= 1 12172
= 12172 1
= 12172 70
refl 9832
law 12176
subst 12175 70 10857 10969 12177
subst 12174 11345 11208 11366 12178
subst 12173 9832 11208 12179 12177
* 17 64
= 11742 1
* 1 69
= 11751 59
refl 12183
law 12185
subst 12184 69 4021 4080 12186
* 10857 5
spec 10963 5 10964
* 70 5
= 11763 10857
refl 12190
law 12192
subst 12191 70 10857 10969 12193
= 1 11763
spec 4046 5 10974
subst 12195 12190 12181 12196 12193
subst 12182 12190 12188 12194 12197
subst 12182 12188 12183 12189 12198
subst 12182 12183 11208 12187 12199
= 12160 729
refl 83
law 12202
subst 12201 59 64 10944 12203
subst 12171 12181 11208 12200 12204
subst 12171 11208 9832 12180 12205
refl 12159
law 12207
subst 12170 83 9832 12206 12208
subst 12162 12163 784 12169 12209
spec 10233 59 10236
subst 12158 12159 784 12210 12211
gen 12212
gen 12213
gen 12214
gen 12215
mp 789 12156 12216
intro 12217
spec 236 1 2046
mp 235 12219 2046
* 17 10854
s 12221
= 625 12222
imp 12223 89
all 12224
imp 12225 89
s 59
* 6 12227
= 12228 776
spec 12224 12227 2046
s 64
* 193 12231
* 1 1
* 1 12233
s 12234
= 12232 12235
subst 3059 5 193 2046 3144
* 6 5
s 12238
* 6446 12239
= 12240 1
+ 12233 12234
+ 12233 12242
+ 12233 12243
+ 1 12244
+ 1 12245
+ 1 12246
+ 51 12247
+ 51 12248
* 193 193
* 193 12250
s 12251
* 6 6
* 6 12253
s 12254
= 1 12255
= 12255 1
+ 12248 51
+ 774 775
+ 774 12259
+ 774 12260
+ 5 12261
+ 5 12262
+ 5 12263
+ 51 12264
+ 12265 51
= 12266 1
+ 12247 51
+ 51 12268
+ 12264 51
+ 51 12270
= 12271 231
= 12270 1
+ 51 12246
+ 1 12274
spec 10360 12246 10362
+ 12246 51
+ 1 12277
+ 12263 51
+ 5 12279
= 12280 8
= 12279 1
+ 51 12245
+ 1 12283
spec 10360 12245 10362
+ 12245 51
+ 1 12286
+ 12262 51
+ 5 12288
= 12289 8
= 12288 1
+ 51 12244
+ 1 12292
spec 10360 12244 10362
+ 12244 51
+ 1 12295
+ 12261 51
+ 5 12297
= 12298 8
= 12297 1
+ 51 12243
+ 12233 12301
+ 774 231
+ 774 1
+ 51 12304
= 12303 12305
+ 10854 8
+ 10854 1
+ 5 12308
= 12307 12309
all 12310
spec 34 12233 2046
spec 12311 51 12312
spec 12306 12243 12313
+ 12243 51
+ 12233 12315
+ 12260 51
+ 774 12317
= 12318 12304
= 12317 1
+ 51 12242
+ 12233 12321
spec 12306 12242 12313
+ 12242 51
+ 12233 12324
+ 12259 51
+ 774 12326
= 12327 12304
= 12326 1
+ 51 12234
+ 12233 12330
spec 12306 12234 12313
+ 12234 51
+ 12233 12333
+ 775 51
+ 774 12335
= 12336 12304
+ 775 1
+ 1 775
= 12338 12339
spec 15 12234 2046
spec 12340 51 12341
refl 12334
law 12343
subst 12337 12333 12330 12342 12344
+ 12259 1
+ 774 12338
= 12346 12347
+ 10854 5
+ 12349 1
= 12350 12307
all 12351
spec 23 12233 2046
spec 12352 12234 12353
spec 12348 51 12354
subst 12329 12334 12331 12345 12355
subst 12329 12331 12321 12332 12356
refl 12325
law 12358
subst 12328 12324 12321 12357 12359
+ 12260 1
+ 774 12346
= 12361 12362
spec 12352 12242 12353
spec 12363 51 12364
subst 12320 12325 12322 12360 12365
subst 12320 12322 12301 12323 12366
refl 12316
law 12368
subst 12319 12315 12301 12367 12369
+ 12261 1
+ 774 12361
= 12371 12372
spec 12352 12243 12353
spec 12373 51 12374
subst 12300 12316 12302 12370 12375
subst 12300 12302 12292 12314 12376
refl 12296
law 12378
subst 12299 12295 12292 12377 12379
+ 12262 1
+ 5 12371
= 12381 12382
spec 22 12244 8832
spec 12383 51 12384
subst 12291 12296 12293 12380 12385
subst 12291 12293 12283 12294 12386
refl 12287
law 12388
subst 12290 12286 12283 12387 12389
+ 12263 1
+ 5 12381
= 12391 12392
spec 22 12245 8832
spec 12393 51 12394
subst 12282 12287 12284 12390 12395
subst 12282 12284 12274 12285 12396
refl 12278
law 12398
subst 12281 12277 12274 12397 12399
+ 12264 1
+ 5 12391
= 12401 12402
spec 22 12246 8832
spec 12403 51 12404
subst 12273 12278 12275 12400 12405
subst 12273 12275 12248 12276 12406
refl 12269
law 12408
subst 12272 12268 12248 12407 12409
+ 12265 1
+ 51 12401
= 12411 12412
spec 2882 12247 2883
spec 12413 51 12414
subst 12267 12269 12249 12410 12415
s 12248
= 1 12266
+ 12248 0
s 12419
+ 12265 0
s 12421
= 12422 193
add0 12248
law 12424
refl 12420
law 12426
subst 12423 12419 12248 12425 12427
addS 12248 0
law 12429
subst 12267 12420 12417 12428 12430
refl 12258
law 12432
subst 12418 12258 12417 12431 12433
= 12255 193
= 12254 1
+ 1 12233
+ 1 12437
+ 51 12438
* 231 12439
+ 5 774
+ 5 12441
+ 51 12442
* 2878 12443
= 12444 1
+ 1 12243
+ 12439 12446
+ 5 12260
+ 12443 12448
= 12449 1
+ 12438 12446
+ 51 12451
+ 12442 12448
+ 51 12453
= 12454 231
= 12453 1
+ 12437 12446
+ 1 12457
+ 12441 12448
+ 5 12459
= 12460 8
= 12459 1
+ 12233 12446
+ 1 12463
+ 774 12448
+ 5 12465
= 12466 8
+ 774 8
+ 5 12304
= 12468 12469
spec 12311 1 12312
spec 12470 12243 12471
refl 12464
law 12473
subst 12467 12463 12245 12472 12474
+ 12441 1
= 12476 12469
spec 22 12233 8832
spec 12477 12446 12478
subst 12462 12464 12246 12475 12479
refl 12458
law 12481
subst 12461 12457 12246 12480 12482
+ 12442 1
+ 5 12476
= 12484 12485
spec 22 12437 8832
spec 12486 12446 12487
subst 12456 12458 12247 12483 12488
refl 12452
law 12490
subst 12455 12451 12247 12489 12491
+ 12443 1
+ 51 12484
= 12493 12494
spec 2882 12438 2883
spec 12495 12446 12496
subst 12450 12452 12248 12492 12497
* 51 12439
* 1 12439
+ 12499 12500
* 51 12443
* 5 12443
+ 12502 12503
= 12504 1
+ 12439 12500
+ 12443 12503
= 12507 12493
= 12503 1
* 1 12438
+ 52 12510
* 5 12442
+ 8883 12512
= 12513 1
+ 1 12510
+ 5 12512
= 12516 8
= 12512 1
* 1 12437
+ 12233 12519
* 5 12441
+ 774 12521
= 12522 12304
* 5 8
+ 774 59
= 12524 12525
spec 73 1 8937
spec 12526 12233 12527
refl 12520
law 12529
subst 12523 12519 12242 12528 12530
spec 12526 12437 12527
subst 12518 12520 12243 12531 12532
refl 12515
law 12534
subst 12517 12510 12243 12533 12535
+ 1 12512
= 12513 12537
refl 12511
law 12539
subst 12538 52 1 8945 12540
subst 12514 12515 12446 12536 12541
spec 8952 12438 8953
subst 12509 12511 12446 12542 12543
refl 12506
law 12545
subst 12508 12500 12446 12544 12546
+ 1 12503
= 12504 12548
= 12502 1
* 51 12438
+ 11014 12551
* 51 12442
+ 11014 12553
= 12554 1
+ 51 12551
+ 51 12553
= 12557 231
= 12553 1
* 51 12437
+ 55 12560
* 51 12441
+ 456 12562
= 12563 1
+ 1 12560
+ 5 12562
= 12566 8
= 12562 1
* 51 12233
+ 55 12569
* 51 774
+ 456 12571
= 12572 1
+ 1 12569
+ 5 12571
= 12575 8
spec 56 12233 2046
refl 12574
law 12578
subst 12576 12569 12233 12577 12579
+ 1 12571
= 12572 12581
refl 12570
law 12583
subst 12582 55 1 9440 12584
subst 12573 12574 12437 12580 12585
spec 10329 1 10330
spec 10328 12233 12587
subst 12568 12570 12437 12586 12588
refl 12565
law 12590
subst 12567 12560 12437 12589 12591
+ 1 12562
= 12563 12593
refl 12561
law 12595
subst 12594 55 1 9440 12596
subst 12564 12565 12438 12592 12597
spec 10328 12437 12587
subst 12559 12561 12438 12598 12599
refl 12556
law 12601
subst 12558 12551 12438 12600 12602
+ 1 12553
= 12554 12604
refl 12552
law 12606
subst 12605 11014 51 11029 12607
subst 12555 12556 12439 12603 12608
spec 11036 12438 11037
subst 12550 12552 12439 12609 12610
refl 12501
law 12612
subst 12549 12499 12439 12611 12613
subst 12505 12506 12447 12547 12614
spec 9047 1 9048
spec 9046 12439 12616
subst 12445 12501 12447 12615 12617
subst 12445 12447 12248 12498 12618
* 231 12250
* 2878 12253
= 12621 9044
= 12253 1
* 231 231
* 2878 2878
= 12625 1
+ 231 12437
spec 2881 12437 11475
* 1 231
+ 11034 12629
* 51 2878
* 5 2878
+ 12631 12632
= 12633 1
+ 231 12629
+ 2878 12632
= 12636 2879
= 12632 1
+ 52 12233
+ 8883 774
+ 1 774
= 12640 12641
refl 12639
law 12643
subst 12642 52 1 8945 12644
spec 8952 1 8953
subst 12638 12639 12437 12645 12646
refl 12635
law 12648
subst 12637 12629 12437 12647 12649
+ 1 12632
= 12633 12651
= 12631 1
+ 11014 456
= 12654 1
+ 51 55
+ 51 456
= 12657 231
refl 12656
law 12659
subst 12658 55 1 9440 12660
+ 1 456
= 12654 12662
refl 11035
law 12664
subst 12663 11014 51 11029 12665
subst 12655 12656 231 12661 12666
spec 11036 1 11037
subst 12653 11035 231 12667 12668
refl 12630
law 12670
subst 12652 11034 231 12669 12671
subst 12634 12635 12627 12650 12672
spec 9046 231 12616
subst 12626 12630 12627 12673 12674
subst 12626 12627 12439 12628 12675
* 231 193
* 2878 6
= 12678 9044
refl 12677
law 12680
subst 12679 193 231 11495 12681
* 1 6
= 12253 12683
refl 12250
law 12685
subst 12684 193 231 11495 12686
subst 12623 12677 12624 12682 12687
subst 12623 12624 12439 12676 12688
refl 12620
law 12690
subst 12622 12250 12439 12689 12691
* 1 12253
= 12254 12693
refl 12251
law 12695
subst 12694 193 231 11495 12696
subst 12436 12620 12440 12692 12697
subst 12436 12440 12248 12619 12698
refl 12252
law 12700
subst 12435 12251 12248 12699 12701
subst 12257 12417 12258 12434 12702
subst 12257 12258 12249 12416 12703
subst 12256 12252 12249 12704 12701
+ 51 231
+ 51 12437
* 12706 12707
+ 51 2878
+ 51 12441
* 12709 12710
= 12711 1
+ 1 12446
+ 51 12713
+ 12707 12714
+ 5 12448
+ 51 12716
+ 12710 12717
= 12718 1
+ 12437 12714
+ 51 12720
+ 12441 12717
+ 51 12722
= 12723 231
= 12722 1
+ 12233 12714
+ 1 12726
+ 774 12717
+ 5 12728
= 12729 8
= 12728 1
+ 12233 12713
+ 51 12732
+ 774 12716
+ 51 12734
= 12735 231
= 12734 1
spec 12470 12446 12471
subst 12737 12464 12246 12475 12738
refl 12733
law 12740
subst 12736 12732 12246 12739 12741
spec 12306 12713 12313
subst 12731 12733 12274 12742 12743
refl 12727
law 12745
subst 12730 12726 12274 12744 12746
spec 12477 12714 12478
subst 12725 12727 12275 12747 12748
subst 12725 12275 12248 12276 12749
refl 12721
law 12751
subst 12724 12720 12248 12750 12752
+ 12710 1
+ 51 12476
= 12754 12755
spec 2882 12437 2883
spec 12756 12714 12757
subst 12719 12721 12249 12753 12758
* 51 12707
* 231 12707
+ 12760 12761
* 51 12710
* 2878 12710
+ 12763 12764
= 12765 1
+ 12707 12761
+ 12710 12764
= 12768 12754
= 12764 1
+ 1 12242
+ 12707 12771
+ 5 12259
+ 12710 12773
= 12774 1
+ 12437 12771
+ 51 12776
+ 12441 12773
+ 51 12778
= 12779 231
= 12778 1
+ 12233 12771
+ 1 12782
+ 774 12773
+ 5 12784
= 12785 8
spec 12470 12242 12471
refl 12783
law 12788
subst 12786 12782 12446 12787 12789
spec 12477 12771 12478
subst 12781 12783 12713 12790 12791
refl 12777
law 12793
subst 12780 12776 12713 12792 12794
spec 12756 12771 12757
subst 12775 12777 12714 12795 12796
* 1 12707
+ 12760 12798
* 5 12710
+ 12763 12800
= 12801 1
+ 12707 12798
+ 12710 12800
= 12804 12754
= 12800 1
+ 52 12519
+ 8883 12521
= 12808 1
+ 1 12519
+ 5 12521
= 12811 8
refl 12810
law 12813
subst 12812 12519 12242 12528 12814
+ 1 12521
= 12808 12816
refl 12807
law 12818
subst 12817 52 1 8945 12819
subst 12809 12810 12771 12815 12820
spec 8952 12437 8953
subst 12806 12807 12771 12821 12822
refl 12803
law 12824
subst 12805 12798 12771 12823 12825
+ 1 12800
= 12801 12827
= 12763 1
+ 11014 12560
+ 11014 12562
= 12831 1
+ 51 12560
+ 51 12562
= 12834 231
refl 12833
law 12836
subst 12835 12560 12437 12589 12837
= 12831 12593
refl 12830
law 12840
subst 12839 11014 51 11029 12841
subst 12832 12833 12707 12838 12842
spec 11036 12437 11037
subst 12829 12830 12707 12843 12844
refl 12799
law 12846
subst 12828 12760 12707 12845 12847
subst 12802 12803 12772 12826 12848
spec 9046 12707 12616
subst 12770 12799 12772 12849 12850
subst 12770 12772 12714 12797 12851
refl 12767
law 12853
subst 12769 12761 12714 12852 12854
+ 1 12764
= 12765 12856
refl 12762
law 12858
subst 12857 12760 12707 12845 12859
subst 12766 12767 12715 12855 12860
* 12709 1
+ 55 9044
= 12862 12863
spec 9047 231 9048
spec 12864 12707 12865
subst 12712 12762 12715 12861 12866
subst 12712 12715 12249 12759 12867
* 193 1
s 12869
* 12706 12870
* 12709 12239
= 12872 12862
= 12239 1
+ 12437 51
+ 12441 51
= 12876 1
+ 51 12233
+ 1 12878
spec 10360 12233 10362
+ 12233 51
+ 1 12881
+ 774 51
+ 5 12883
= 12884 8
= 12304 12641
spec 15 12233 2046
spec 12886 51 12887
refl 12882
law 12889
subst 12885 12881 12878 12888 12890
spec 12477 51 12478
subst 12877 12882 12879 12891 12892
subst 12877 12879 12707 12880 12893
s 12437
= 1 12876
+ 12437 0
s 12897
+ 12441 0
s 12899
= 12900 193
add0 12437
law 12902
refl 12898
law 12904
subst 12901 12897 12437 12903 12905
addS 12437 0
law 12907
subst 12877 12898 12895 12906 12908
refl 12875
law 12910
subst 12896 12875 12895 12909 12911
= 12239 193
= 12238 1
* 231 1
* 2878 5
= 12916 1
+ 55 12233
+ 456 774
= 12919 12641
refl 12918
law 12921
subst 12920 55 1 9440 12922
spec 9046 1 12616
subst 12917 12918 12437 12923 12924
= 12238 64
refl 12869
law 12927
subst 12926 193 231 11495 12928
subst 12914 12915 12437 12925 12929
refl 12870
law 12931
subst 12913 12869 12437 12930 12932
subst 12874 12895 12875 12912 12933
subst 12874 12875 12707 12894 12934
refl 12871
law 12936
subst 12873 12870 12707 12935 12937
* 1 12239
= 12240 12939
s 193
= 6446 1
+ 231 51
+ 2878 51
= 12944 1
+ 51 11479
+ 51 11448
= 12947 231
refl 12946
law 12949
subst 12948 11479 231 11481 12950
spec 2881 51 11475
subst 12945 12946 12706 12951 12952
s 231
= 1 12944
+ 231 0
s 12956
+ 2878 0
s 12958
= 12959 193
add0 231
law 12961
refl 12957
law 12963
subst 12960 12956 231 12962 12964
addS 231 0
law 12966
subst 12945 12957 12954 12965 12967
refl 12943
law 12969
subst 12955 12943 12954 12968 12970
= 6446 193
refl 12941
law 12973
subst 12972 193 231 11495 12974
subst 12942 12954 12943 12971 12975
subst 12942 12943 12706 12953 12976
* 12941 12870
refl 12978
law 12979
subst 12940 12941 12706 12977 12980
subst 12241 12871 12708 12938 12981
subst 12241 12708 12249 12868 12982
subst 12241 12249 12252 12705 12983
subst 12236 193 5 12237 12984
mp 12229 12230 12985
intro 12986
mp 12226 2046 12987
intro 12988
gen 12989
mp 196 12220 12990
intro 12991
dne 12992
intro 12993
gen 12994
mp 782 12218 12995
intro 12996
= 8 268
imp 12998 89
all 12999
imp 13000 89
imp 13001 759
imp 235 13002
all 13003
imp 13004 763
imp 13005 89
imp 13006 89
imp 235 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 771 13012
all 13013
imp 216 89
all 13015
imp 13016 89
imp 13017 759
imp 235 13018
all 13019
imp 13020 200
imp 13021 89
imp 13022 89
imp 235 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
ind 771
= 59 168
imp 13030 89
all 13031
imp 13032 89
imp 13017 13033
imp 235 13034
all 13035
imp 102 89
imp 13036 13037
imp 13038 89
imp 13039 89
imp 528 13040
imp 13041 89
spec 13026 193 2046
mp 528 2046 11417
= 231 0
imp 13045 89
all 13046
imp 13047 89
spec 181 0 2046
imp 108 235
imp 639 13050
all 13051
spec 125 51 2046
spec 13052 1 13053
spec 13051 0 13054
mp 235 13055 2046
mp 13017 13056 2046
mp 13048 13049 13057
intro 13058
dne 13059
intro 13060
intro 13061
gen 13062
mp 13036 2046 13063
mp 102 13064 8182
intro 13065
mp 13039 13044 13066
intro 13067
mp 13042 13043 13068
intro 13069
mp 13028 13029 13070
= 8 245
imp 13072 89
all 13073
imp 13074 89
imp 13075 759
imp 235 13076
all 13077
imp 965 89
imp 13078 13079
imp 13080 89
imp 13081 89
imp 235 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
* 5 168
= 231 13088
imp 13089 89
all 13090
imp 13091 89
* 17 268
= 59 13093
imp 13094 89
all 13095
imp 13096 89
imp 13001 13097
imp 235 13098
all 13099
= 113 13088
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
imp 13100 13105
imp 13106 89
imp 13107 89
imp 13092 13108
imp 13109 89
spec 13085 12683 2046
= 231 168
imp 13112 89
all 13113
imp 13114 89
spec 646 1 2046
spec 645 6 13116
mp 235 13117 2046
spec 528 5 2046
mp 13115 13118 13119
mp 13092 2046 13120
= 1 168
imp 13122 89
= 70 112
imp 13124 89
all 13125
imp 13126 89
= 70 148
imp 13128 89
all 13129
imp 13130 89
imp 13127 13131
spec 740 1 2046
spec 739 5 13133
spec 13132 168 13134
imp 797 845
imp 235 13136
spec 13137 1 2046
mp 235 13138 2046
spec 742 17 10736
spec 209 168 10734
mp 13001 13141 2046
mp 13123 13142 2046
mp 376 13140 13143
mp 755 13139 13144
mp 759 13135 13145
mp 13097 2046 13146
intro 13147
= 64 13088
spec 13095 5 2046
= 10857 13093
subst 3148 1 168 2046 3323
* 1 268
= 364 13153
spec 66 168 2046
spec 13154 5 13155
subst 13151 168 1 13152 13156
mp 13149 13150 13157
intro 13158
mp 13097 2046 13159
intro 13160
mp 13123 13148 13161
intro 13162
dne 13163
intro 13164
intro 13165
gen 13166
mp 13100 2046 13167
= 8 13088
imp 13169 89
all 13170
imp 13171 89
spec 7307 1 7308
spec 8351 12683 13173
mp 121 13174 2046
spec 750 1 2046
spec 749 6 13176
mp 13115 13177 13119
mp 13172 13175 13178
mp 13104 13168 13179
intro 13180
mp 13107 13121 13181
intro 13182
mp 13110 13111 13183
intro 13184
intro 13185
mp 121 2046 2046
intro 13187
intro 13188
mp 764 2046 13189
intro 13190
dne 13191
mp 121 13186 13192
intro 13193
mp 762 2046 2046
intro 13195
intro 13196
mp 764 2046 13197
intro 13198
dne 13199
mp 762 13194 13200
intro 13201
mp 765 2046 2046
intro 13203
intro 13204
mp 767 2046 13205
intro 13206
dne 13207
mp 765 13202 13208
intro 13209
mp 767 2046 7481
intro 13211
dne 13212
mp 235 13210 13213
intro 13214
mp 768 13215 2046
mp 13087 2046 13216
intro 13217
gen 13218
mp 770 2046 13219
intro 13220
dne 13221
intro 13222
gen 13223
mp 13014 13071 13224
gen 13225
mp 773 12997 13226
intro 13227
+ 8886 1
= 13229 69
imp 13230 89
all 13231
imp 13232 89
= 25 8886
imp 13234 89
all 13235
imp 13236 89
= 113 9717
imp 13238 89
all 13239
imp 13240 89
+ 9717 1
= 13242 5
imp 13243 89
all 13244
imp 13245 89
imp 13246 121
imp 13241 13247
spec 8352 8883 8353
spec 13248 59 13249
= 5 8883
imp 291 121
spec 110 5 2046
spec 13252 8883 13253
= 1 8886
refl 8883
law 13256
subst 13255 8883 5 8909 13257
mp 13251 13254 13258
mp 13237 13250 13259
= 13242 148
imp 13261 89
all 13262
imp 13263 89
imp 235 13264
imp 10547 13265
= 147 284
imp 13267 89
all 13268
imp 13269 89
imp 108 13270
imp 8402 13271
all 13272
= 1862 112
imp 13274 89
all 13275
imp 13276 89
+ 4026 1
= 13278 148
imp 13279 89
all 13280
imp 13281 89
imp 108 13282
imp 13277 13283
all 13284
all 13285
spec 157 5 2046
spec 13286 5 13287
spec 13273 51 13288
spec 13266 1 13289
mp 7512 13290 7514
mp 235 13291 2046
mp 13233 13260 13292
intro 13293
gen 13294
gen 13295
mp 751 13228 13296
intro 13297
+ 11450 1
= 13299 11448
imp 13300 89
all 13301
imp 13302 89
= 9596 18
imp 13304 89
all 13305
imp 13306 89
imp 13307 3724
all 13308
spec 166 5 2046
spec 13309 1 13310
spec 164 51 13311
= 169 11448
imp 13313 89
all 13314
imp 13315 89
= 13299 168
imp 13317 89
all 13318
imp 13319 89
+ 9878 1
= 13321 268
imp 13322 89
all 13323
imp 13324 89
= 13321 5
imp 13326 89
all 13327
imp 13328 89
imp 6187 13329
imp 13325 13330
+ 9055 1
= 13332 17
imp 13333 89
all 13334
imp 13335 89
= 13332 5
imp 13337 89
all 13338
imp 13339 89
imp 108 13340
imp 13336 13341
all 13342
spec 125 11448 2046
spec 13343 6 13344
spec 13331 11479 13345
= 11448 6
imp 11452 13329
spec 110 11448 2046
spec 13348 6 13349
refl 6
law 13351
subst 13122 6 2878 11468 13352
subst 11452 2878 6 13353 11449
mp 13347 13350 13354
mp 13320 13346 13355
= 7 11448
imp 13357 89
all 13358
imp 13359 89
= 269 168
imp 13361 89
all 13362
imp 13363 89
imp 186 6187
imp 13364 13365
spec 7575 193 7576
spec 13366 11479 13367
mp 173 13368 2046
= 193 11479
imp 11478 186
spec 110 193 2046
spec 13371 11479 13372
subst 11482 11479 231 11481 11493
subst 11478 231 11479 13374 11495
mp 13370 13373 13375
mp 13360 13369 13376
mp 13316 13356 13377
mp 13303 13312 13378
intro 13379
gen 13380
gen 13381
mp 744 13298 13382
intro 13383
= 3146 314
imp 13385 89
all 13386
imp 13387 89
* 112 64
= 13389 69
spec 13386 64 2046
* 127 4021
= 13392 1
* 729 5
* 284 17
= 13395 10857
refl 13394
law 13397
subst 13396 729 17 2046 13398
= 1 13395
spec 10234 1 10235
spec 9762 5 13401
subst 13400 13394 13389 13402 13398
subst 13393 13394 69 13399 13403
mp 13390 13391 13404
intro 13405
mp 13388 2046 13406
intro 13407
gen 13408
mp 732 2046 13409
intro 13410
dne 13411
intro 13412
gen 13413
gen 13414
gen 13415
mp 741 13384 13416
intro 13417
= 51 463
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 461 13423
imp 13424 89
= 51 398
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 396 13430
imp 13431 89
= 51 486
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 484 13437
imp 13438 89
imp 13432 13439
imp 474 13440
all 13441
all 13442
imp 13425 89
imp 13443 13444
imp 13445 89
imp 13446 89
imp 13425 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
spec 726 51 2046
s 11014
= 455 13454
imp 13455 89
all 13456
imp 13457 89
* 1 13454
+ 13459 51
= 51 13460
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13458 13465
imp 13466 89
* 168 51
s 13468
= 7 13469
imp 13470 89
all 13471
imp 13472 89
* 1 13469
+ 13474 5
= 51 13475
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 13473 13480
imp 13481 89
* 478 51
s 13483
= 477 13484
imp 13485 89
all 13486
imp 13487 89
* 1 13484
+ 13489 475
= 51 13490
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13488 13495
imp 13496 89
imp 13482 13497
imp 474 13498
all 13499
all 13500
imp 13467 89
imp 13501 13502
imp 13503 89
imp 13504 89
imp 13467 13505
imp 13506 89
spec 13450 51 2046
+ 454 0
= 13509 13454
spec 13456 0 2046
= 13509 1
+ 51 51
= 1 13454
= 13454 1
= 1 13513
= 13513 1
+ 51 0
s 13518
= 13519 193
add0 51
law 13521
refl 13519
law 13523
subst 13520 13518 51 13522 13524
addS 51 0
law 13526
subst 13517 13519 454 13525 13527
refl 13513
law 13529
subst 13516 13513 454 13528 13530
= 13454 193
refl 13454
law 13533
subst 13532 11014 51 11029 13534
subst 13515 454 13513 13531 13535
subst 13514 13454 13513 13536 13534
+ 13513 0
add0 13513
law 13539
= 13509 3019
refl 13509
law 13542
subst 13541 454 13513 13531 13543
subst 13512 13538 13513 13540 13544
subst 13512 13513 13454 13537 13545
mp 13510 13511 13546
intro 13547
mp 13458 2046 13548
* 0 13454
+ 13550 51
= 51 13551
spec 13462 0 2046
= 1 13551
= 13551 1
+ 0 51
spec 3 51 2046
= 13551 11479
= 13550 1
* 0 13513
spec 49 13513 2046
= 13550 48
refl 13550
law 13563
subst 13562 13454 13513 13536 13564
subst 13559 13560 0 13561 13565
refl 13551
law 13567
subst 13558 13550 0 13566 13568
subst 13555 13556 51 13557 13569
subst 13554 13551 51 13570 13568
mp 13552 13553 13571
intro 13572
mp 13464 13549 13573
intro 13574
mp 13467 2046 13575
mp 13501 2046 7588
mp 13467 13577 13575
intro 13578
mp 13504 13576 13579
intro 13580
mp 13507 13508 13581
intro 13582
mp 13452 13453 13583
intro 13584
mp 728 13418 13585
intro 13586
imp 204 89
spec 243 1 2046
spec 242 5 13589
mp 13588 13590 2046
mp 186 2046 13591
intro 13592
dne 13593
intro 13594
gen 13595
gen 13596
mp 716 13587 13597
intro 13598
= 246 5723
imp 13600 89
all 13601
imp 13602 89
+ 5728 127
= 17 13604
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 13603 13609
imp 13610 89
imp 13611 89
imp 5720 13612
imp 13613 89
imp 13614 89
imp 470 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 5748 104
imp 13623 13624
all 13625
all 13626
imp 711 13627
all 13628
= 246 457
imp 13630 89
all 13631
imp 13632 89
+ 462 127
= 17 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13633 13639
imp 13640 89
imp 13641 89
imp 497 13642
imp 13643 89
imp 13644 89
imp 470 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 521 104
imp 13653 13654
all 13655
all 13656
ind 711
spec 523 1 2046
mp 521 13659 2046
subst 3148 1 51 13660 3323
spec 523 5 2046
mp 13653 13662 2046
subst 291 51 1 13661 13663
intro 13664
intro 13665
gen 13666
gen 13667
mp 13657 13658 13668
= 17 364
imp 13670 89
imp 1227 13671
imp 13672 89
imp 13673 89
all 13674
= 269 5836
imp 13676 89
all 13677
imp 13678 89
+ 5841 112
= 17 13680
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
imp 13679 13685
imp 13686 89
imp 13687 89
imp 5830 13688
imp 13689 89
imp 13690 89
imp 470 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
= 5 256
imp 13700 89
imp 3974 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 13699 13706
spec 634 17 2046
spec 13707 5 13708
mp 13623 13709 2046
= 17 256
imp 13711 89
imp 3974 13712
imp 13713 89
imp 13714 89
all 13715
= 246 5836
imp 13717 89
all 13718
imp 13719 89
+ 5841 127
= 17 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13720 13726
imp 13727 89
imp 13728 89
imp 5830 13729
imp 13730 89
imp 13731 89
imp 470 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 5902 89
imp 5949 13741
imp 13742 89
imp 13743 89
imp 470 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
= 5 11623
imp 13753 89
imp 2118 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13752 13759
spec 634 112 2046
spec 13760 5 13761
mp 13740 13762 2046
= 12089 1
mp 13711 2046 2046
intro 13765
intro 13766
mp 13713 2046 13767
intro 13768
dne 13769
subst 2126 17 256 13770 2904
= 12089 11623
imp 2118 291
imp 2421 13773
imp 3108 104
imp 1452 13775
all 13776
spec 13777 5 2046
spec 13774 1 13778
= 112 253
imp 13780 89
imp 2094 13781
mp 2094 2046 2046
intro 13783
intro 13784
mp 13782 2046 13785
intro 13786
dne 13787
mp 2094 13779 13788
mp 3974 2046 2046
intro 13790
intro 13791
mp 13713 2046 13792
intro 13793
dne 13794
mp 3974 13789 13795
refl 253
law 13797
subst 13772 5 1 13796 13798
subst 13764 256 17 13771 13799
mp 13780 2046 2046
intro 13801
intro 13802
mp 13782 2046 13803
intro 13804
dne 13805
subst 1994 253 17 13800 13806
mp 3920 2046 13807
intro 13808
gen 13809
mp 13716 13763 13810
intro 13811
dne 13812
mp 37 2046 13813
intro 13814
gen 13815
mp 13675 13710 13816
intro 13817
dne 13818
intro 13819
intro 13820
gen 13821
gen 13822
intro 13823
gen 13824
mp 13629 13669 13825
mp 712 13599 13826
intro 13827
imp 589 235
all 13829
imp 682 13830
all 13831
imp 521 235
all 13833
ind 682
spec 528 0 2046
subst 235 51 1 13661 13836
intro 13837
gen 13838
mp 13834 13835 13839
= 5 364
imp 13841 89
imp 1227 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 5748 13847
spec 634 5 2046
spec 13848 1 13849
mp 589 13850 2046
subst 3059 5 625 2046 3144
spec 11533 1 11534
mp 8406 13853 8441
imp 1227 235
spec 13855 1 2046
mp 624 13856 2046
mp 235 13854 13857
subst 235 625 5 13852 13858
intro 13859
mp 626 2046 2046
intro 13861
intro 13862
mp 628 2046 13863
intro 13864
dne 13865
mp 626 13860 13866
intro 13867
mp 624 2046 2046
intro 13869
intro 13870
mp 628 2046 13871
intro 13872
dne 13873
mp 624 13868 13874
intro 13875
mp 629 13876 2046
mp 639 2046 13877
intro 13878
gen 13879
mp 631 13851 13880
intro 13881
dne 13882
intro 13883
gen 13884
intro 13885
gen 13886
mp 13832 13840 13887
mp 683 13828 13888
intro 13889
+ 11014 1
= 13891 69
imp 13892 89
all 13893
imp 13894 89
= 231 11014
imp 13896 89
all 13897
imp 13898 89
= 13891 5
imp 13900 89
all 13901
imp 13902 89
imp 13903 235
imp 13899 13904
spec 13052 11014 13053
spec 13905 59 13906
= 51 11014
= 51 1
imp 13909 235
spec 110 51 2046
spec 13910 11014 13911
= 1 11014
refl 11014
law 13914
subst 13913 11014 51 11029 13915
mp 13908 13912 13916
mp 13899 13907 13917
= 13891 148
imp 13919 89
all 13920
imp 13921 89
imp 235 13922
imp 309 13923
= 8421 284
imp 13925 89
all 13926
imp 13927 89
imp 108 13928
imp 793 13929
all 13930
spec 8436 5 8437
spec 13931 51 13932
spec 13924 1 13933
mp 639 13934 2046
mp 235 13935 2046
mp 13895 13918 13936
intro 13937
intro 13938
gen 13939
gen 13940
mp 647 13890 13941
intro 13942
imp 13675 89
= 112 256
imp 13945 89
imp 3974 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
s 12089
= 7 13952
imp 13953 89
all 13954
imp 13955 89
* 1 13952
+ 13957 5
= 112 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13956 13963
imp 13964 89
imp 13965 89
all 13966
imp 6028 89
all 13968
imp 13969 89
all 13970
spec 551 5 2046
spec 13971 1 13972
spec 549 112 13973
= 127 11623
imp 13975 89
imp 2118 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
spec 13979 1 2046
= 127 463
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 461 13987
imp 13988 89
= 553 398
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
imp 396 13994
imp 13995 89
= 553 486
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 484 14001
imp 14002 89
imp 13996 14003
imp 1197 14004
all 14005
all 14006
= 169 1202
imp 14008 89
all 14009
imp 14010 89
+ 1207 17
= 127 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14011 14017
imp 14018 89
imp 14019 89
imp 14007 14020
imp 14021 89
imp 14022 89
imp 13989 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
spec 3972 17 2046
= 455 6097
imp 14030 89
all 14031
imp 14032 89
+ 6102 51
= 112 14034
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
imp 14033 14039
imp 14040 89
* 478 127
s 14042
= 477 14043
imp 14044 89
all 14045
imp 14046 89
* 1 14043
+ 14048 475
= 247 14049
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14047 14054
imp 14055 89
imp 1058 14056
imp 594 14057
all 14058
all 14059
imp 14060 13966
imp 14061 89
imp 14062 89
imp 14041 14063
imp 14064 89
spec 14026 5 2046
mp 14041 2046 2046
= 269 1303
imp 14068 89
all 14069
imp 14070 89
* 6141 247
s 14072
= 6216 14073
imp 14074 89
all 14075
imp 14076 89
* 1 14073
+ 14078 5539
= 553 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14077 14084
imp 14085 89
imp 6853 14086
imp 14071 14087
* 478 553
s 14089
= 477 14090
imp 14091 89
all 14092
imp 14093 89
* 1 14090
+ 14095 475
= 590 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14094 14101
imp 14102 89
imp 932 14103
imp 5906 14104
all 14105
spec 14106 5 2046
spec 14088 1 14107
= 1748 1103
imp 14109 89
all 14110
imp 14111 89
imp 2211 6187
imp 7360 14113
spec 7575 553 7576
spec 14114 554 14115
mp 594 14116 2046
spec 102 553 2046
mp 14112 14117 14118
mp 5717 14108 14119
mp 1058 14120 2046
intro 14121
intro 14122
gen 14123
gen 14124
mp 14060 2046 14125
mp 13965 14126 2046
intro 14127
mp 14062 14067 14128
intro 14129
mp 14065 14066 14130
intro 14131
mp 14028 14029 14132
intro 14133
mp 3974 2046 14134
+ 599 1
* 5721 17
s 14137
= 14136 14138
imp 14139 89
all 14140
imp 14141 89
* 1 14138
+ 14143 598
= 112 14144
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 14142 14149
imp 14150 89
= 246 14138
imp 14152 89
all 14153
imp 14154 89
+ 14143 127
= 112 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14155 14161
imp 14162 89
* 5834 112
s 14164
= 1127 14165
imp 14166 89
all 14167
imp 14168 89
* 1 14165
+ 14170 247
= 127 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14169 14176
imp 14177 89
= 7 14165
imp 14179 89
all 14180
imp 14181 89
+ 14170 5
= 127 14183
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 14182 14188
imp 14189 89
imp 14190 1994
imp 14178 14191
* 5887 127
s 14193
= 169 14194
imp 14195 89
all 14196
imp 14197 89
* 1 14194
+ 14199 17
= 247 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 14198 14205
imp 14206 89
= 7 14194
imp 14208 89
all 14209
imp 14210 89
+ 14199 5
= 247 14212
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14211 14217
imp 14218 89
imp 14219 104
imp 14207 14220
all 14221
imp 6853 104
imp 6841 14223
all 14224
all 14225
= 590 427
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 425 14231
imp 14232 89
= 590 439
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 438 14238
imp 14239 89
imp 14240 104
imp 14233 14241
all 14242
all 14243
all 14244
spec 452 17 2046
spec 14245 5 14246
spec 14226 245 14247
spec 14222 112 14248
spec 14192 256 14249
mp 14163 14250 2046
= 1127 248
imp 14252 89
all 14253
imp 14254 89
= 3060 554
imp 14256 89
all 14257
imp 14258 89
* 554 112
s 14260
= 7 14261
imp 14262 89
all 14263
imp 14264 89
* 1 14261
+ 14266 5
= 127 14267
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14265 14272
imp 14273 89
+ 1202 1
= 14275 14165
imp 14276 89
all 14277
imp 14278 89
+ 14170 1201
= 127 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14279 14285
imp 14286 89
imp 14274 14287
imp 14259 14288
imp 5717 14057
all 14290
spec 14291 127 2046
spec 14289 1 14292
spec 92 245 2046
mp 14255 14293 14294
mp 13965 14295 2046
mp 14151 14251 14296
mp 13945 14135 14297
intro 14298
mp 13948 13982 14299
intro 14300
mp 13981 2046 14301
intro 14302
gen 14303
mp 13967 13974 14304
intro 14305
dne 14306
intro 14307
mp 577 2046 2046
intro 14309
intro 14310
mp 579 2046 14311
intro 14312
dne 14313
mp 577 14308 14314
intro 14315
mp 561 2046 2046
intro 14317
intro 14318
mp 579 2046 14319
intro 14320
dne 14321
mp 561 14316 14322
intro 14323
mp 580 2046 2046
intro 14325
intro 14326
mp 582 2046 14327
intro 14328
dne 14329
mp 580 14324 14330
intro 14331
mp 582 2046 6744
intro 14333
dne 14334
mp 470 14332 14335
intro 14336
mp 583 14337 2046
mp 13951 2046 14338
intro 14339
gen 14340
mp 585 2046 14341
intro 14342
dne 14343
mp 13944 2046 14344
intro 14345
gen 14346
mp 588 2046 14347
intro 14348
dne 14349
intro 14350
gen 14351
gen 14352
mp 635 13943 14353
intro 14354
imp 414 89
all 14356
+ 880 5
= 14358 17
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 438 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
* 193 5
spec 540 14369 2046
spec 14368 17 14370
imp 446 89
all 14372
imp 14373 89
spec 14372 1 2046
= 14358 247
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 438 14380
imp 14381 89
imp 14382 446
* 810 1
+ 14384 5
= 14385 553
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 5865 14390
imp 14391 89
imp 14392 5874
all 14393
= 407 590
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 396 14399
imp 14400 89
= 590 398
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 396 14406
imp 14407 89
imp 14401 14408
all 14409
all 14410
spec 545 112 2046
spec 14411 17 14412
spec 14394 5 14413
spec 14383 1 14414
mp 414 14415 2046
mp 405 14375 14416
intro 14417
mp 14374 2046 14418
intro 14419
gen 14420
mp 14357 14371 14421
intro 14422
dne 14423
gen 14424
gen 14425
gen 14426
mp 552 14355 14427
intro 14428
mp 396 2046 2046
intro 14430
intro 14431
mp 413 2046 14432
intro 14433
dne 14434
mp 396 2046 14435
mp 411 2046 2046
intro 14437
intro 14438
mp 413 2046 14439
intro 14440
dne 14441
spec 429 1 2046
+ 8290 17
= 14444 42
= 880 426
spec 66 392 2046
spec 14446 1 14447
refl 407
law 14449
subst 14445 406 397 14448 14450
= 1 14444
subst 14452 407 127 2046 14450
subst 3057 407 398 14451 14453
mp 399 14443 14454
intro 14455
mp 431 2046 14456
intro 14457
gen 14458
mp 410 14442 14459
intro 14460
dne 14461
mp 402 14436 14462
intro 14463
intro 14464
gen 14465
gen 14466
gen 14467
gen 14468
mp 546 14429 14469
intro 14470
= 377 168
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 376 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 539 14481
all 14482
= 7 168
imp 14484 89
all 14485
imp 14486 89
+ 625 5
= 14488 0
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 14487 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
ind 539
+ 58 0
= 14500 0
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 528 14505
imp 14506 89
spec 14496 0 2046
* 193 0
+ 14509 0
= 14510 0
spec 14502 0 2046
* 6 0
+ 14513 0
= 14514 1
mul0 193
law 14516
add0 14509
law 14518
subst 14515 14509 0 14517 14519
mp 14511 14512 14520
intro 14521
mp 14504 13044 14522
intro 14523
mp 14507 14508 14524
intro 14525
mp 14498 14499 14526
+ 256 5
= 14528 268
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 10525 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
mp 533 2046 2046
intro 14539
intro 14540
mp 535 2046 14541
intro 14542
dne 14543
+ 11623 5
= 14545 245
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
imp 10616 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
= 6 268
imp 14556 89
= 6136 245
imp 14558 89
all 14559
imp 14560 89
+ 256 168
= 14562 268
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 14561 14567
imp 14568 89
spec 14553 6 2046
imp 11447 89
= 6142 5
imp 14572 89
all 14573
imp 14574 89
imp 14571 14575
imp 6187 14576
spec 210 6 2046
spec 14577 268 14578
mp 7520 14579 2046
mp 14557 14580 2046
mp 14561 2046 14581
+ 364 6
= 14583 168
spec 14564 1 2046
+ 253 168
= 14586 1
s 377
+ 253 17
s 14589
= 14590 193
refl 14588
law 14592
subst 14591 377 17 2046 14593
addS 364 5
law 14595
subst 14587 14588 168 14594 14596
mp 14584 14585 14597
intro 14598
mp 14566 14582 14599
intro 14600
mp 14569 14570 14601
intro 14602
mp 14555 2046 14603
intro 14604
+ 256 0
= 14606 268
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 8410 14611
imp 14612 89
spec 14553 0 2046
spec 528 112 2046
mp 8410 2046 14615
* 268 193
+ 14617 0
= 14618 168
spec 14608 193 2046
* 245 6
+ 14621 0
= 14622 1
+ 364 268
+ 253 245
= 14625 1
+ 64 1
+ 64 168
= 14627 14628
= 1 245
subst 13122 6 268 2046 13352
refl 268
law 14632
subst 14630 268 6 14631 14633
+ 58 6
refl 14635
law 14636
subst 14629 6 268 14634 14637
subst 14626 14583 168 14597 14638
mulS 268 1
law 14640
add0 14617
law 14642
subst 14623 14617 14624 14641 14643
subst 14623 14624 168 14639 14644
mp 14619 14620 14645
intro 14646
mp 14610 14616 14647
intro 14648
mp 14613 14614 14649
intro 14650
mp 14555 2046 14651
intro 14652
mp 14557 14605 14653
intro 14654
dne 14655
mp 14555 2046 14656
intro 14657
gen 14658
mp 532 14544 14659
intro 14660
dne 14661
intro 14662
mp 376 2046 2046
intro 14664
intro 14665
mp 535 2046 14666
intro 14667
dne 14668
mp 376 14663 14669
mp 14538 2046 14670
intro 14671
gen 14672
mp 538 2046 14673
intro 14674
dne 14675
intro 14676
gen 14677
mp 14483 14527 14678
gen 14679
mp 541 14471 14680
intro 14681
imp 97 528
spec 175 0 2046
spec 14683 1 14684
mp 97 14685 10507
gen 14686
mp 529 14682 14687
intro 14688
= 5 51
= 17 51
= 246 6097
imp 14692 89
all 14693
imp 14694 89
+ 6102 127
= 112 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14695 14701
imp 14702 89
imp 6110 3434
imp 14703 14704
= 169 6059
imp 14706 89
all 14707
imp 14708 89
+ 6064 17
= 127 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14709 14715
imp 14716 89
= 7 6059
imp 14718 89
all 14719
imp 14720 89
+ 6064 5
= 127 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14721 14727
imp 14728 89
imp 14729 104
imp 14717 14730
all 14731
= 553 427
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 425 14737
imp 14738 89
= 553 439
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 438 14744
imp 14745 89
imp 14746 104
imp 14739 14747
all 14748
all 14749
all 14750
spec 452 5 2046
spec 14751 1 14752
spec 450 0 14753
spec 14732 17 14754
spec 14705 51 14755
mp 509 14756 2046
mp 470 14757 2046
intro 14758
mp 509 2046 2046
intro 14760
intro 14761
mp 511 2046 14762
intro 14763
dne 14764
mp 509 14759 14765
intro 14766
mp 497 2046 2046
intro 14768
intro 14769
mp 511 2046 14770
intro 14771
dne 14772
mp 497 14767 14773
intro 14774
mp 512 2046 2046
intro 14776
intro 14777
mp 514 2046 14778
intro 14779
dne 14780
mp 512 14775 14781
intro 14782
mp 514 2046 6744
intro 14784
dne 14785
mp 470 14783 14786
intro 14787
mp 515 14788 2046
mp 14691 2046 14789
intro 14790
gen 14791
mp 517 2046 14792
intro 14793
dne 14794
mp 14690 2046 14795
intro 14796
gen 14797
mp 520 2046 14798
intro 14799
dne 14800
intro 14801
gen 14802
mp 524 14689 14803
intro 14804
+ 880 17
= 14806 247
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 425 14811
imp 14812 89
+ 8463 112
= 14814 553
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 8271 14819
imp 14820 89
= 7 7632
imp 14822 89
all 14823
imp 14824 89
+ 8463 5
= 14826 553
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
imp 14833 291
imp 14821 14834
+ 8475 17
= 14836 590
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 7671 14841
imp 14842 89
= 7 7667
imp 14844 89
all 14845
imp 14846 89
+ 8475 5
= 14848 590
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 14847 14853
imp 14854 89
imp 14855 104
imp 14843 14856
all 14857
= 365 1001
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
imp 363 14863
imp 14864 89
= 377 1001
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 376 14870
imp 14871 89
imp 14872 104
imp 14865 14873
all 14874
all 14875
spec 389 127 2046
spec 14876 391 14877
spec 14858 5 14878
spec 14835 1 14879
+ 7637 5
= 553 14881
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 14825 14886
imp 14887 89
imp 14888 14833
+ 8497 5
= 14890 590
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
imp 923 14895
imp 14896 89
imp 932 14897
all 14898
= 1001 398
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 396 14904
imp 14905 89
= 407 1001
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 396 14911
imp 14912 89
imp 14906 14913
all 14914
all 14915
spec 418 127 2046
spec 14916 112 14917
spec 14899 17 14918
spec 14889 5 14919
mp 434 14920 2046
mp 14813 14880 14921
spec 14889 1 14919
mp 446 14923 2046
mp 14382 14922 14924
intro 14925
intro 14926
gen 14927
gen 14928
gen 14929
gen 14930
gen 14931
mp 453 14805 14932
intro 14933
mp 404 2046 14432
intro 14935
dne 14936
mp 396 2046 14937
spec 14808 1 2046
= 14444 1
subst 14940 398 127 8212 14451
mp 408 14939 14941
intro 14942
mp 14810 2046 14943
intro 14944
gen 14945
mp 401 8205 14946
intro 14947
dne 14948
mp 411 14938 14949
intro 14950
intro 14951
gen 14952
gen 14953
gen 14954
gen 14955
mp 419 14934 14956
intro 14957
imp 258 89
all 14959
= 254 14589
= 5568 3845
imp 14962 3921
spec 5576 17 5577
spec 14963 253 14964
+ 12089 127
= 14966 1
+ 11623 112
+ 12089 112
= 14968 14969
imp 755 291
imp 121 14971
spec 214 5 2046
spec 14972 1 14973
= 269 248
imp 14975 89
all 14976
imp 14977 89
= 246 554
imp 14979 89
all 14980
imp 14981 89
+ 598 112
= 14983 553
+ 11623 127
= 14985 553
imp 14986 204
imp 14984 14987
imp 14982 14988
= 1127 1103
imp 14990 89
all 14991
imp 14992 89
+ 1201 127
= 14994 590
* 554 1
+ 14996 247
= 14997 590
imp 14998 204
imp 14995 14999
imp 14993 15000
all 15001
= 3060 1303
imp 15003 89
all 15004
imp 15005 89
+ 1558 247
= 15007 1001
* 1103 1
+ 15009 17
= 15010 1001
imp 15011 204
imp 15008 15012
imp 15006 15013
all 15014
all 15015
= 246 1268
imp 15017 89
all 15018
imp 15019 89
+ 1304 112
= 15021 1034
* 1303 1
+ 15023 17
= 15024 1034
imp 15025 204
imp 15022 15026
imp 15020 15027
all 15028
all 15029
all 15030
= 254 1117
= 257 1117
imp 15033 204
imp 15032 15034
imp 252 15035
all 15036
all 15037
all 15038
all 15039
spec 266 247 2046
spec 15040 127 15041
spec 15031 17 15042
spec 15016 112 15043
spec 15002 1 15044
spec 14989 5 15045
mp 14978 15046 2046
mp 258 15047 2046
mp 255 15048 2046
mp 108 14974 15049
= 1127 554
imp 15051 89
all 15052
imp 15053 89
= 14966 553
= 14968 553
imp 15056 755
imp 15055 15057
imp 15054 15058
= 3060 1103
imp 15060 89
all 15061
imp 15062 89
+ 1201 247
= 15064 590
+ 14996 127
= 15066 590
imp 15067 204
imp 15065 15068
imp 15063 15069
all 15070
= 1104 1303
imp 15072 89
all 15073
imp 15074 89
+ 1558 553
= 15076 1001
imp 15077 15012
imp 15075 15078
all 15079
all 15080
spec 15031 112 15042
spec 15081 17 15082
spec 15071 5 15083
spec 15059 1 15084
mp 252 15085 2046
mp 255 15086 2046
mp 258 15087 2046
mp 204 15050 15088
subst 3059 5 1 15089 3144
subst 3148 1 5 15090 3323
refl 14589
law 15092
subst 14970 5 1 15091 15093
= 1 14983
refl 257
law 15096
subst 15095 257 247 2046 15097
subst 5414 257 14589 15094 15098
subst 14967 247 14589 15099 2046
mp 14961 14965 15100
mp 3920 2046 15101
intro 15102
gen 15103
mp 14960 2046 15104
intro 15105
dne 15106
mp 37 2046 15107
intro 15108
gen 15109
mp 368 2046 15110
intro 15111
dne 15112
intro 15113
mp 381 2046 2046
intro 15115
intro 15116
mp 383 2046 15117
intro 15118
dne 15119
mp 381 15114 15120
intro 15121
mp 383 2046 14666
intro 15123
dne 15124
mp 376 15122 15125
intro 15126
mp 384 15127 2046
intro 15128
mp 369 2046 2046
intro 15130
intro 15131
mp 371 2046 15132
intro 15133
dne 15134
mp 369 15129 15135
intro 15136
mp 363 2046 2046
intro 15138
intro 15139
mp 371 2046 15140
intro 15141
dne 15142
mp 363 15137 15143
intro 15144
mp 372 15145 2046
intro 15146
intro 15147
gen 15148
gen 15149
gen 15150
gen 15151
mp 390 14958 15152
intro 15153
= 0 17
spec 3935 17 3936
imp 186 235
imp 13115 15157
spec 13052 193 13053
spec 15158 17 15159
mp 528 15160 14686
mp 349 2046 2046
intro 15162
intro 15163
mp 353 2046 15164
intro 15165
dne 15166
mp 349 15161 15167
mp 309 15156 15168
subst 2126 17 0 2046 2904
mp 15155 15169 15170
intro 15171
dne 15172
intro 15173
mp 305 2046 15174
spec 320 1 2046
mp 354 15176 2046
intro 15177
intro 15178
mp 323 15175 15179
intro 15180
intro 15181
gen 15182
gen 15183
gen 15184
gen 15185
mp 359 15154 15186
intro 15187
imp 303 89
mp 323 2046 2046
intro 15190
intro 15191
mp 325 2046 15192
intro 15193
dne 15194
imp 15155 89
= 2 112
imp 15197 89
all 15198
imp 15199 89
imp 3934 235
imp 97 15201
spec 210 0 2046
spec 15202 17 15203
spec 97 17 2046
mp 15200 15204 15205
subst 191 0 17 2046 3040
mp 303 2046 15207
intro 15208
mp 15196 15206 15209
mp 309 15195 15210
mp 2005 2046 2046
intro 15212
intro 15213
mp 2007 2046 15214
intro 15215
dne 15216
= 0 112
imp 15218 89
= 2 127
imp 15220 89
all 15221
imp 15222 89
spec 15202 112 15203
spec 97 112 2046
mp 15223 15224 15225
subst 191 0 112 2046 3040
mp 1965 2046 15227
intro 15228
mp 15219 15226 15229
mp 793 15217 15230
imp 3920 187
+ 274 5
= 15233 247
imp 15234 89
imp 917 15235
imp 15236 89
+ 5245 17
= 15238 553
imp 15239 89
imp 3440 15240
imp 15241 89
* 247 112
+ 15243 1
= 15244 553
imp 15245 89
imp 2149 15246
imp 15247 89
imp 3921 292
imp 15249 89
imp 15248 15250
imp 15242 15251
= 246 590
imp 15253 89
all 15254
imp 15255 89
+ 5248 112
= 15257 590
imp 15258 89
imp 15256 15259
imp 15260 89
+ 5013 1
= 15262 590
imp 15263 89
imp 1746 15264
imp 15265 89
imp 3434 89
imp 5574 15267
imp 15268 89
imp 15266 15269
imp 15261 15270
all 15271
* 590 553
+ 15273 17
= 15274 1001
imp 15275 89
imp 7360 15276
imp 15277 89
+ 4065 1
= 15279 1001
imp 15280 89
imp 2205 15281
imp 15282 89
= 553 5
imp 15284 292
imp 15285 89
imp 15283 15286
imp 15278 15287
all 15288
all 15289
* 1001 112
+ 15291 17
= 15292 1034
imp 15293 89
imp 6200 15294
imp 15295 89
+ 5026 1
= 15297 1034
imp 15298 89
imp 2310 15299
imp 15300 89
imp 15301 294
imp 15296 15302
all 15303
all 15304
all 15305
= 275 1117
imp 15307 89
imp 273 15308
imp 15309 89
= 285 1117
imp 15311 89
imp 283 15312
imp 15313 89
imp 15314 294
imp 15310 15315
all 15316
all 15317
all 15318
all 15319
spec 301 247 2046
spec 15320 127 15321
spec 15306 112 15322
spec 15290 5 15323
spec 15272 17 15324
spec 15252 1 15325
mp 15237 15326 2046
mp 2001 15327 2046
mp 3920 2046 2046
intro 15329
intro 15330
mp 15232 15328 15331
intro 15332
dne 15333
intro 15334
mp 1998 2046 2046
intro 15336
intro 15337
mp 2000 2046 15338
intro 15339
dne 15340
mp 1998 15335 15341
intro 15342
mp 283 2046 2046
intro 15344
intro 15345
mp 2000 2046 15346
intro 15347
dne 15348
mp 283 15343 15349
intro 15350
mp 2001 15351 2046
mp 3920 2046 15352
intro 15353
gen 15354
mp 2003 15231 15355
intro 15356
dne 15357
intro 15358
mp 316 2046 2046
intro 15360
intro 15361
mp 318 2046 15362
intro 15363
dne 15364
mp 316 15359 15365
intro 15366
mp 313 2046 2046
intro 15368
intro 15369
mp 318 2046 15370
intro 15371
dne 15372
mp 313 15367 15373
intro 15374
mp 319 15375 2046
mp 37 2046 15376
intro 15377
gen 15378
mp 321 15211 15379
intro 15380
dne 15381
mp 104 2046 15382
intro 15383
mp 327 2046 2046
intro 15385
intro 15386
mp 338 2046 15387
intro 15388
dne 15389
mp 303 15390 2046
subst 3148 1 0 15391 3323
mp 305 2046 2046
intro 15393
intro 15394
mp 325 2046 15395
intro 15396
dne 15397
mp 303 15398 2046
subst 291 0 1 15392 15399
mp 104 2046 15400
intro 15401
mp 15189 15384 15402
intro 15403
dne 15404
intro 15405
intro 15406
gen 15407
gen 15408
gen 15409
gen 15410
mp 345 15188 15411
intro 15412
= 247 193
imp 15414 89
all 15415
spec 236 127 2046
imp 7572 235
imp 8410 15418
spec 13052 168 13053
spec 15419 127 15420
spec 14683 17 14684
mp 15200 15422 15205
mp 8406 15421 15423
mp 273 2046 2046
intro 15425
intro 15426
mp 278 2046 15427
intro 15428
dne 15429
mp 273 15424 15430
mp 7658 15417 15431
= 127 17
imp 290 89
imp 15433 15434
imp 15435 89
= 246 6
imp 15437 89
all 15438
imp 15439 89
* 193 127
+ 15441 112
= 15442 553
imp 15443 89
imp 15440 15444
imp 15445 89
* 193 17
+ 15447 5
= 15448 553
imp 15449 89
imp 173 15450
imp 15451 89
imp 7203 3057
imp 2154 15453
spec 214 127 2046
spec 15454 17 15455
+ 10485 17
= 15457 590
+ 58 127
= 15459 590
imp 15460 797
imp 15458 15461
imp 13364 15462
= 246 268
imp 15464 89
all 15465
imp 15466 89
+ 475 112
= 15468 1001
+ 625 247
= 15470 1001
imp 15471 204
imp 15469 15472
imp 15467 15473
all 15474
= 1127 245
imp 15476 89
all 15477
imp 15478 89
+ 5539 127
= 15480 1034
= 365 1034
imp 15482 204
imp 15481 15483
imp 15479 15484
all 15485
all 15486
= 254 1260
= 257 1260
imp 15489 204
imp 15488 15490
imp 252 15491
all 15492
all 15493
all 15494
all 15495
spec 266 553 2046
spec 15496 1 15497
spec 15039 5 15498
spec 15487 112 15499
spec 15475 17 15500
spec 15463 127 15501
mp 173 15502 2046
mp 15449 15503 2046
mp 15443 15504 2046
mp 13277 15456 15505
= 1127 168
imp 15507 89
all 15508
imp 15509 89
+ 8232 127
= 15511 590
+ 58 17
= 15513 590
imp 15514 7203
imp 15512 15515
imp 15510 15516
= 3060 268
imp 15518 89
all 15519
imp 15520 89
+ 475 247
= 15522 1001
+ 625 112
= 15524 1001
imp 15525 204
imp 15523 15526
imp 15521 15527
all 15528
= 1104 245
imp 15530 89
all 15531
imp 15532 89
+ 5539 553
= 15534 1034
imp 15535 15483
imp 15533 15536
all 15537
all 15538
spec 15039 112 15498
spec 15539 5 15540
spec 15529 127 15541
spec 15517 17 15542
mp 15440 15543 2046
mp 15443 15544 2046
mp 15449 15545 2046
mp 8347 15506 15546
mp 15433 2046 15547
+ 15441 5
= 15442 15549
= 5568 42
imp 15551 15433
spec 5576 5 5577
spec 15552 15441 15553
= 15511 1
= 15457 15513
subst 5430 127 17 15547 5592
refl 15448
law 15558
subst 15556 17 127 15557 15559
= 1 15457
subst 15561 15448 553 2046 15559
subst 5324 15448 15549 15560 15562
subst 15555 553 15549 15563 2046
mp 15550 15554 15564
mp 290 15548 15565
intro 15566
intro 15567
mp 15449 2046 2046
intro 15569
intro 15570
mp 15451 2046 15571
intro 15572
dne 15573
mp 15449 15568 15574
intro 15575
mp 173 2046 2046
intro 15577
intro 15578
mp 15451 2046 15579
intro 15580
dne 15581
mp 173 15576 15582
intro 15583
+ 4055 17
= 15585 590
imp 15586 89
imp 6187 15587
imp 15588 89
subst 15589 247 193 2046 2046
mp 15452 15584 15590
intro 15591
mp 15443 2046 2046
intro 15593
intro 15594
mp 15445 2046 15595
intro 15596
dne 15597
mp 15443 15592 15598
intro 15599
mp 15440 2046 2046
intro 15601
intro 15602
mp 15445 2046 15603
intro 15604
dne 15605
mp 15440 15600 15606
intro 15607
+ 5362 127
= 15609 590
imp 15610 89
imp 3911 15611
imp 15612 89
subst 15613 247 193 2046 2046
mp 15446 15608 15614
mp 15436 2046 15615
intro 15616
gen 15617
mp 15416 15432 15618
intro 15619
dne 15620
intro 15621
intro 15622
gen 15623
gen 15624
gen 15625
gen 15626
gen 15627
gen 15628
mp 302 15413 15629
intro 15630
s 14966
+ 15632 1
= 15633 14966
imp 15634 89
all 15635
imp 15636 89
spec 181 254 2046
+ 14983 1
= 15639 14966
imp 15640 89
all 15641
imp 15642 89
= 15633 14983
imp 15644 89
all 15645
imp 15646 89
+ 14260 247
s 15648
+ 15649 1
* 554 17
+ 15651 127
= 15650 15652
imp 15653 89
all 15654
imp 15655 89
+ 15652 1
= 15657 5
imp 15658 89
all 15659
imp 15660 89
= 15650 5
imp 15662 89
all 15663
imp 15664 89
imp 15661 15665
imp 15656 15666
* 1103 127
+ 15668 553
s 15669
+ 15670 1
= 15671 17
imp 15672 89
all 15673
imp 15674 89
= 15671 5
imp 15676 89
all 15677
imp 15678 89
imp 108 15679
imp 15675 15680
all 15681
s 254
spec 125 15683 2046
spec 15682 257 15684
spec 15667 254 15685
+ 12089 248
+ 15687 1
= 15688 14983
imp 15689 89
all 15690
imp 15691 89
= 15633 15687
imp 15693 89
all 15694
imp 15695 89
+ 14260 554
= 15650 15697
imp 15698 89
all 15699
imp 15700 89
+ 15697 1
= 15702 5
imp 15703 89
all 15704
imp 15705 89
imp 15706 15665
imp 15701 15707
spec 15682 14625 15684
spec 15708 257 15709
+ 12089 245
+ 15711 1
= 15712 15687
imp 15713 89
all 15714
imp 15715 89
= 15633 15711
imp 15717 89
all 15718
imp 15719 89
+ 14260 248
= 15650 15721
imp 15722 89
all 15723
imp 15724 89
+ 15721 1
= 15726 5
imp 15727 89
all 15728
imp 15729 89
imp 15730 15665
imp 15725 15731
+ 253 268
spec 15682 15733 15684
spec 15732 14625 15734
= 15683 15733
= 15632 1
imp 15737 15665
spec 110 15683 2046
spec 15738 15733 15739
= 1 15711
addS 253 112
law 15742
refl 15733
law 15744
subst 15741 15733 15683 15743 15745
mp 15736 15740 15746
mp 15720 15735 15747
+ 12089 1
= 15749 12089
imp 15750 89
all 15751
imp 15752 89
+ 14260 1
= 15754 14260
imp 15755 89
all 15756
imp 15757 89
+ 14260 5
= 15726 15759
imp 15760 89
all 15761
imp 15762 89
imp 3911 15763
imp 15758 15764
+ 15668 1
= 15766 15668
imp 15767 89
all 15768
imp 15769 89
+ 15668 17
+ 15771 1
+ 15668 5
= 15772 15773
imp 15774 89
all 15775
imp 15776 89
imp 108 15777
imp 15770 15778
all 15779
+ 6606 1
= 15781 112
imp 15782 89
all 15783
imp 15784 89
+ 6606 17
+ 15786 1
= 15787 135
imp 15788 89
all 15789
imp 15790 89
imp 108 15791
imp 15785 15792
all 15793
all 15794
spec 144 253 2046
spec 15795 253 15796
spec 15780 268 15797
spec 15765 245 15798
spec 92 253 2046
mp 15753 15799 15800
mp 252 15801 2046
mp 15716 15748 15802
mp 15696 15710 15803
+ 598 1
= 15805 14983
imp 15806 89
all 15807
imp 15808 89
= 15688 598
imp 15810 89
all 15811
imp 15812 89
= 15702 15651
imp 15814 89
all 15815
imp 15816 89
+ 15651 1
= 15818 5
imp 15819 89
all 15820
imp 15821 89
imp 15822 15706
imp 15817 15823
+ 15668 1103
+ 15825 1
= 15826 17
imp 15827 89
all 15828
imp 15829 89
= 15826 5
imp 15831 89
all 15832
imp 15833 89
imp 108 15834
imp 15830 15835
all 15836
spec 125 14625 2046
spec 15837 256 15838
spec 15824 257 15839
* 248 168
+ 15841 1
= 15842 598
imp 15843 89
all 15844
imp 15845 89
= 15688 15841
imp 15847 89
all 15848
imp 15849 89
* 554 268
= 15702 15851
imp 15852 89
all 15853
imp 15854 89
+ 15851 1
= 15856 5
imp 15857 89
all 15858
imp 15859 89
imp 15860 15706
imp 15855 15861
spec 15837 14621 15838
spec 15862 256 15863
= 14625 14621
= 15687 1
imp 15866 15706
spec 110 14625 2046
spec 15867 14621 15868
= 1 15841
mulS 245 5
law 15871
refl 14621
law 15873
subst 15870 14621 14625 15872 15874
mp 15865 15869 15875
mp 15850 15864 15876
= 15856 1201
imp 15878 89
all 15879
imp 15880 89
imp 6187 15881
imp 14259 15882
= 1104 1103
imp 15884 89
all 15885
imp 15886 89
* 1103 17
+ 15888 1
= 15889 1558
imp 15890 89
all 15891
imp 15892 89
imp 108 15893
imp 15887 15894
all 15895
= 4358 112
imp 15897 89
all 15898
imp 15899 89
* 1303 17
+ 15901 1
= 15902 148
imp 15903 89
all 15904
imp 15905 89
imp 108 15906
imp 15900 15907
all 15908
all 15909
spec 157 245 2046
spec 15910 245 15911
spec 15896 6 15912
spec 15883 1 15913
mp 14255 15914 14294
mp 186 15915 2046
mp 15846 15877 15916
mp 15813 15840 15917
= 257 257
spec 15807 17 2046
mp 15919 15920 15097
intro 15921
mp 15809 15918 15922
mp 15692 15804 15923
mp 15647 15686 15924
= 257 254
= 14983 1
imp 15927 15661
spec 110 257 2046
spec 15928 254 15929
= 1 14966
refl 254
law 15932
subst 15931 254 247 2046 15933
subst 15927 247 254 15934 2046
mp 15926 15930 15935
mp 15643 15925 15936
mp 15637 15638 15937
intro 15938
mp 186 15939 13591
intro 15940
dne 15941
intro 15942
intro 15943
intro 15944
gen 15945
gen 15946
gen 15947
gen 15948
gen 15949
gen 15950
mp 267 15631 15951
intro 15952
imp 3148 89
spec 209 5 10734
mp 204 15955 2998
spec 13252 1 13253
subst 3148 1 5 2046 3323
mp 104 15957 15958
mp 108 2046 15959
intro 15960
mp 15954 15956 15961
intro 15962
gen 15963
gen 15964
mp 244 15953 15965
intro 15966
spec 198 1 2046
spec 3935 1 3936
mp 235 15969 2046
subst 3148 1 0 2046 3323
mp 3933 15970 15971
intro 15972
mp 192 15968 15973
intro 15974
gen 15975
mp 237 15967 15976
intro 15977
imp 117 89
= 221 220
* 112 193
= 220 15981
= 17 112
imp 15982 15983
imp 1391 15984
= 15981 221
imp 15986 290
imp 3724 15987
all 15988
spec 226 5 2046
spec 15989 17 15990
spec 15985 1 15991
imp 13079 797
spec 206 17 2046
spec 15993 5 15994
mp 15979 15995 2046
mp 808 15992 15996
* 112 6
= 1 15998
refl 220
law 16000
subst 15999 220 221 2046 16001
mp 15980 15997 16002
subst 3059 5 17 16003 3144
mp 37 2046 16004
intro 16005
= 15981 220
imp 16007 3920
imp 132 16008
* 127 193
= 16010 221
= 127 5
imp 16011 16012
imp 2935 16013
all 16014
spec 226 17 2046
spec 16015 5 16016
spec 16009 1 16017
mp 117 16018 2046
mp 222 16019 2046
mp 37 2046 16020
intro 16021
mp 15979 16006 16022
intro 16023
dne 16024
intro 16025
gen 16026
gen 16027
gen 16028
mp 230 15978 16029
intro 16030
= 12683 0
= 127 128
= 1 9061
refl 9882
law 16035
subst 16034 9882 112 9886 16036
subst 16033 0 1 15971 16037
subst 1994 113 17 2046 16038
intro 16039
= 14627 0
= 9547 0
imp 16042 191
spec 218 64 2046
spec 16043 1 16044
+ 4021 5
= 16046 1
= 1 13088
mulS 1 5
law 16049
refl 12683
law 16051
subst 16048 12683 14627 16050 16052
subst 16047 12683 0 2046 16053
mp 16041 16045 16054
mp 191 16040 16055
intro 16056
+ 15998 12683
+ 15998 0
= 16058 16059
+ 1 13088
= 16061 3019
= 13088 0
imp 16062 16063
+ 1 13093
= 16065 13
= 13093 5
imp 16066 16067
all 16068
spec 46 12683 2046
spec 16069 0 16070
spec 16064 15998 16071
* 127 168
+ 16073 13088
= 16074 1
* 113 6
* 7123 168
= 16077 1
* 17 6
* 112 168
= 16080 1
+ 16073 0
= 1 16082
add0 15998
law 16084
refl 16059
law 16086
subst 16083 16059 15998 16085 16087
= 1 16073
refl 15998
law 16090
subst 16089 15998 16079 2046 16091
subst 16081 15998 16059 16088 16092
* 1 168
= 16077 16094
refl 16076
law 16096
subst 16095 113 17 2046 16097
subst 16078 16079 16059 16093 16098
+ 2051 112
+ 64 16100
+ 1 16101
= 1 16077
* 3845 2878
+ 5 127
* 16105 11432
= 16106 1
+ 1 64
+ 16108 16100
+ 11716 1
+ 5 9547
= 16110 16111
spec 22 64 8832
spec 16112 16100 16113
* 1 2878
* 112 2878
+ 16115 16116
* 5 11432
* 127 11432
+ 16118 16119
= 16120 1
+ 16108 16116
+ 11716 16119
= 16123 16110
= 16119 1
+ 112 2051
spec 9280 2051 9281
+ 9717 148
* 127 51
+ 16129 146
= 16130 1
+ 112 148
+ 127 146
= 16133 128
refl 16132
law 16135
subst 16134 148 2051 10259 16136
= 16130 12025
spec 53 112 2046
refl 16128
law 16140
subst 16138 9717 112 16139 16141
subst 16131 16132 16126 16137 16142
* 127 231
+ 16129 3146
= 16144 16145
spec 11794 51 11795
spec 16146 5 16147
subst 16125 16128 16126 16143 16148
subst 16125 16126 16100 16127 16149
refl 16122
law 16151
subst 16124 16116 16100 16150 16152
+ 1 16119
= 16120 16154
= 16118 1
+ 52 64
+ 8883 4021
+ 1 4021
= 16158 16159
refl 16157
law 16161
subst 16160 52 1 8945 16162
spec 8952 5 8953
subst 16156 16157 16108 16163 16164
refl 16117
law 16166
subst 16155 16115 16108 16165 16167
subst 16121 16122 16109 16153 16168
* 16105 1
+ 59 3146
= 16170 16171
spec 79 112 8963
spec 16172 2878 16173
subst 16107 16117 16109 16169 16174
subst 16107 16109 16102 16114 16175
* 3845 6
* 16105 168
= 16178 16170
refl 16177
law 16180
subst 16179 6 2878 11468 16181
spec 9280 1 9281
subst 16095 113 3845 16183 16097
subst 16078 16177 16104 16182 16184
subst 16078 16104 16102 16176 16185
subst 16103 16076 16102 16186 16097
+ 16100 16108
+ 1967 127
+ 16189 11716
= 16190 1
+ 64 112
+ 1 16192
+ 2051 16193
+ 4021 127
+ 5 16195
+ 1967 16196
= 16197 1
+ 2051 16192
+ 1 16199
+ 1967 16195
+ 5 16201
= 16202 8
+ 1967 9547
+ 4021 1968
= 16204 16205
spec 11917 64 11918
spec 16206 112 16207
refl 16200
law 16209
subst 16203 16199 16101 16208 16210
spec 11917 1 11918
spec 10890 16192 16212
subst 16198 16200 16102 16211 16213
+ 112 16108
+ 2051 16215
+ 127 11716
+ 1967 16217
= 16218 1968
= 16217 1
+ 112 64
+ 1 16221
+ 127 4021
+ 5 16223
= 16224 8
spec 9280 64 9281
refl 16222
law 16227
subst 16225 16221 16192 16226 16228
spec 9302 64 9303
subst 16220 16222 16193 16229 16230
refl 16216
law 16232
subst 16219 16215 16193 16231 16233
+ 16189 1
+ 1967 128
= 16235 16236
+ 1981 5
+ 16238 1
= 16239 11914
all 16240
spec 23 2051 2046
spec 16241 112 16242
spec 16237 16108 16243
subst 16191 16216 16194 16234 16244
subst 16191 16194 16102 16214 16245
+ 16100 12683
+ 16189 13088
= 16248 16235
= 13088 1
= 13088 59
subst 16251 6 2878 11468 16052
subst 16250 16115 16108 16165 16252
refl 16247
law 16254
subst 16249 12683 16108 16253 16255
= 16074 16061
= 16073 1
= 16073 3146
subst 16259 6 2878 11468 16091
subst 16258 16116 16100 16150 16260
refl 16058
law 16262
subst 16257 15998 16100 16261 16263
subst 16075 16247 16188 16256 16264
subst 16075 16188 16102 16246 16265
subst 16075 16102 16076 16187 16266
subst 16075 16076 16059 16099 16267
mp 16060 16072 16268
mp 16032 16057 16269
mp 3920 2046 16270
intro 16271
gen 16272
mp 116 2046 16273
intro 16274
dne 16275
intro 16276
intro 16277
gen 16278
gen 16279
gen 16280
mp 227 16031 16281
intro 16282
+ 5 193
= 16284 0
= 193 0
imp 16285 16286
imp 217 16287
all 16288
= 3019 0
imp 16290 3022
ind 217
mp 16291 16292 3041
= 9 0
nz 8
law 16295
s 18
= 16297 1
+ 17 6
= 1 16299
addS 5 1
law 16301
refl 16284
law 16303
subst 16300 16284 9 16302 16304
subst 16298 16284 0 2046 16305
mp 16294 16296 16306
intro 16307
dne 16308
intro 16309
intro 16310
gen 16311
mp 16289 16293 16312
gen 16313
mp 219 16283 16314
intro 16315
spec 7575 1 7576
spec 10501 5 16317
spec 6427 1 6428
mp 108 16319 2046
mp 187 16320 2046
mp 186 16318 16321
mp 204 16322 2046
mp 7557 7558 16323
intro 16324
dne 16325
intro 16326
intro 16327
gen 16328
gen 16329
mp 215 16316 16330
intro 16331
mp 192 15968 2046
spec 1384 1 2046
+ 245 5
= 16335 1
= 1 133
refl 135
law 16338
subst 16337 135 17 2046 16339
subst 2126 17 135 16340 2904
= 16335 128
+ 51 3845
+ 112 193
+ 127 6
= 1 16345
= 16345 1
+ 112 231
+ 127 2878
= 16349 1
+ 51 113
+ 51 7123
= 16352 231
refl 16351
law 16354
subst 16353 113 3845 16183 16355
+ 127 231
+ 51 128
= 16357 16358
spec 9292 51 9293
spec 16359 1 16360
subst 16350 16351 16343 16356 16361
= 16345 128
refl 16344
law 16364
subst 16363 193 231 11495 16365
subst 16347 16348 16343 16362 16366
subst 16346 16344 16343 16367 16365
+ 9672 1
+ 9025 5
= 16370 1
+ 9025 1
= 16372 16358
spec 2882 112 2883
spec 16373 1 16374
subst 16371 16351 16343 16356 16375
= 16335 13
refl 269
law 16378
subst 16377 268 9672 9896 16379
subst 16336 16369 16343 16376 16380
subst 16336 16343 16344 16368 16381
subst 16342 193 5 12237 16382
subst 16336 135 17 16341 16383
mp 1345 16334 16384
intro 16385
mp 1386 2046 16386
intro 16387
gen 16388
mp 196 16333 16389
intro 16390
dne 16391
mp 1348 2046 16392
intro 16393
= 112 113
= 1 9882
refl 11454
law 16397
subst 16396 11454 17 11864 16398
subst 16395 0 1 15971 16399
subst 3434 25 5 2046 16400
mp 37 2046 16401
intro 16402
dne 16403
mp 1348 2046 16404
intro 16405
mp 192 16394 16406
intro 16407
dne 16408
mp 1348 2046 16409
intro 16410
gen 16411
mp 107 2046 16412
intro 16413
dne 16414
intro 16415
intro 16416
gen 16417
gen 16418
mp 211 16332 16419
intro 16420
= 8 168
imp 16422 89
all 16423
imp 16424 89
imp 713 16425
all 16426
imp 206 16427
all 16428
imp 97 89
imp 16430 13017
all 16431
ind 206
mp 97 2046 10507
intro 16434
dne 16435
intro 16436
gen 16437
mp 16432 16433 16438
= 25 268
imp 16440 89
all 16441
imp 16442 89
spec 175 1 2046
spec 174 17 16444
spec 15993 1 2046
imp 965 15440
spec 175 17 2046
spec 16447 1 16448
mp 121 16449 2046
subst 7572 193 5 12237 16450
mp 1348 2046 16451
intro 16452
mp 763 16446 16453
mp 755 16445 16454
subst 13075 193 5 12237 16455
mp 16443 2046 16456
intro 16457
gen 16458
mp 196 16333 16459
intro 16460
dne 16461
mp 16425 2046 16462
intro 16463
spec 97 6 2046
subst 13001 0 1 15971 16465
mp 16425 2046 16466
intro 16467
mp 192 16464 16468
intro 16469
dne 16470
intro 16471
gen 16472
intro 16473
gen 16474
mp 16429 16439 16475
mp 207 16421 16476
intro 16477
imp 16286 89
= 6 193
imp 16480 89
all 16481
imp 16482 89
imp 16479 16483
imp 198 16484
all 16485
imp 3022 89
= 0 193
imp 16488 89
all 16489
imp 16490 89
imp 16487 16491
ind 198
mp 3022 2046 3040
intro 16494
dne 16495
intro 16496
mp 16492 16493 16497
= 193 193
spec 16481 1 2046
refl 193
law 16501
mp 16499 16500 16502
intro 16503
intro 16504
intro 16505
gen 16506
mp 16486 16498 16507
mp 199 16478 16508
intro 16509
mp 186 16318 2046
spec 110 1 2046
spec 109 5 16512
subst 3059 5 1 2046 3144
mp 3148 16513 16514
mp 204 16511 16515
mp 7557 7558 16516
intro 16517
intro 16518
gen 16519
gen 16520
mp 190 16510 16521
intro 16522
nz 1
law 16524
= 16284 3028
+ 1 6
= 16527 3019
= 6 0
imp 16528 16529
+ 1 168
= 16531 13
= 168 5
imp 16532 16533
all 16534
spec 46 193 2046
spec 16535 0 16536
spec 16530 5 16537
= 16299 1
= 1 11454
refl 3028
law 16541
subst 16540 3028 5 11458 16542
subst 11431 5 3028 16543 2046
+ 17 2878
= 16545 1
+ 17 231
= 16547 11441
spec 9133 51 9134
spec 16548 1 16549
subst 16546 2880 11428 11439 16550
= 16299 25
subst 16552 193 231 11495 16304
subst 16539 10359 11428 16551 16553
subst 16539 11428 7 11473 16554
subst 16539 7 3028 16544 16555
mp 16526 16538 16556
mp 16286 16525 16557
mp 89 2046 16558
intro 16559
gen 16560
mp 179 2046 16561
intro 16562
dne 16563
intro 16564
gen 16565
mp 182 16523 16566
intro 16567
spec 13362 1 2046
+ 268 5
= 16570 193
subst 3853 25 5 2046 3865
subst 3059 5 25 16572 3144
= 16570 1
+ 51 42
s 25
s 135
= 1 16577
= 16577 1
+ 42 51
+ 5 112
+ 16581 51
= 16582 1
+ 1 11432
spec 10360 17 10362
+ 1 11450
+ 5 9878
= 16587 8
refl 16586
law 16589
subst 16588 11450 11432 11859 16590
+ 16581 1
= 16592 9131
spec 22 17 8832
spec 16593 51 16594
subst 16583 16586 16584 16591 16595
subst 16583 16584 16575 16585 16596
s 42
= 1 16582
+ 42 0
s 16600
+ 16581 0
s 16602
= 16603 193
add0 42
law 16605
refl 16601
law 16607
subst 16604 16600 42 16606 16608
addS 42 0
law 16610
subst 16583 16601 16598 16609 16611
refl 16580
law 16613
subst 16599 16580 16598 16612 16614
= 16577 193
spec 7314 1 7315
refl 16576
law 16618
subst 16616 25 42 16617 16619
subst 16579 16598 16580 16615 16620
subst 16579 16580 16575 16597 16621
subst 16578 16576 16575 16622 16619
+ 9672 5
= 16624 1
+ 51 135
= 16626 231
refl 11441
law 16628
subst 16627 25 42 16617 16629
= 16369 16351
spec 2882 17 2883
spec 16631 1 16632
subst 16625 11441 16575 16630 16633
= 16570 13
refl 169
law 16636
subst 16635 168 11432 11874 16637
subst 16574 11440 16575 16634 16638
subst 16574 16575 16576 16623 16639
subst 16571 25 5 16573 16640
mp 170 16569 16641
intro 16642
mp 13364 2046 16643
intro 16644
gen 16645
mp 107 2046 16646
intro 16647
dne 16648
intro 16649
gen 16650
gen 16651
mp 176 16568 16652
intro 16653
spec 130 1 2046
+ 113 5
= 16656 18
= 9596 113
= 7123 112
imp 16658 16659
= 7009 8
= 7008 5
imp 16661 16662
all 16663
spec 40 113 2046
spec 16664 17 16665
spec 16660 5 16666
+ 7123 17
= 16668 1
+ 1 16581
+ 133 5
= 1 16671
= 16671 1
+ 17 127
+ 16674 5
= 16675 1
+ 5 3845
spec 32 112 9149
+ 17 7123
= 16679 25
refl 9131
law 16681
subst 16680 113 3845 16183 16682
+ 16674 1
+ 17 128
= 16684 16685
spec 8790 112 8791
spec 16686 1 16687
subst 16676 9131 16677 16683 16688
subst 16676 16677 16670 16678 16689
= 16671 13
spec 9280 5 9281
refl 159
law 16693
subst 16691 135 16581 16692 16694
subst 16673 16592 16670 16690 16695
subst 16672 159 16670 16696 16694
+ 3845 5
+ 16105 17
= 16699 1
+ 1 135
+ 5 133
= 16702 8
refl 16701
law 16704
subst 16703 135 16581 16692 16705
+ 16105 1
= 16707 9301
spec 22 112 8832
spec 16708 5 16709
subst 16700 16701 16670 16706 16710
= 16668 42
refl 16656
law 16713
subst 16712 113 3845 16183 16714
subst 16669 16698 16670 16711 16715
subst 16669 16670 159 16697 16716
subst 16669 159 18 2046 16717
mp 16657 16667 16718
mp 114 16655 16719
intro 16720
mp 132 2046 16721
intro 16722
gen 16723
mp 162 2046 16724
intro 16725
dne 16726
intro 16727
gen 16728
gen 16729
gen 16730
mp 167 16654 16731
intro 16732
= 15244 146
imp 16734 89
all 16735
imp 16736 89
* 553 127
+ 16738 1
= 16739 15243
imp 16740 89
all 16741
imp 16742 89
+ 2051 3146
+ 15243 16744
= 16745 146
spec 16741 16744 2046
+ 1967 64
+ 16738 16748
= 16749 4055
= 1 8681
refl 885
law 16752
subst 16751 885 127 2046 16753
subst 5430 127 885 16754 5592
* 8681 5
+ 1967 16756
+ 16738 16757
* 8681 1
= 16758 16759
= 1 7123
refl 113
law 16762
subst 16761 113 17 2046 16763
subst 2126 17 113 16764 2904
= 16758 1
+ 2051 1981
+ 5362 16767
+ 64 16768
* 885 113
* 8681 7123
= 1 16771
= 16771 1
+ 5 247
* 16774 3845
+ 17 553
* 16776 16105
= 16777 1
+ 64 2051
+ 5362 1981
+ 16779 16780
+ 4021 1967
* 127 553
+ 5005 16783
+ 16782 16784
= 16785 1
+ 2051 16780
+ 64 16787
+ 1967 16784
+ 4021 16789
= 16790 9547
+ 1967 8760
+ 5005 1968
= 16792 16793
spec 11917 5362 11918
spec 16794 1981 16795
refl 16788
law 16797
subst 16791 16787 16768 16796 16798
+ 16782 1
= 16800 16205
spec 9663 2051 9664
spec 16801 16780 16802
subst 16786 16788 16769 16799 16803
* 5 3845
* 247 3845
+ 16805 16806
* 17 16105
* 553 16105
+ 16808 16809
= 16810 1
+ 16779 16806
+ 16782 16809
= 16813 16800
= 16809 1
+ 9041 15243
+ 5013 16738
= 16817 1
+ 5362 15243
+ 5005 16738
= 16820 8760
spec 4032 112 4033
refl 16819
law 16823
subst 16821 15243 1981 16822 16824
+ 1 16738
= 16817 16826
refl 16816
law 16828
subst 16827 9041 5362 9365 16829
subst 16818 16819 16780 16825 16830
* 553 8
+ 5013 4005
= 16832 16833
* 590 8
+ 4065 4004
= 16835 16836
all 16837
spec 74 247 2046
spec 16838 1 16839
spec 16834 112 16840
subst 16815 16816 16780 16831 16841
refl 16812
law 16843
subst 16814 16806 16780 16842 16844
+ 1 16809
= 16810 16846
= 16808 1
+ 59 2051
+ 69 1967
= 16850 11738
refl 16849
law 16852
subst 16851 59 64 10944 16853
spec 8900 1 8901
spec 72 112 16855
subst 16848 16849 16779 16854 16856
refl 16807
law 16858
subst 16847 16805 16779 16857 16859
subst 16811 16812 16781 16845 16860
* 16776 1
+ 70 4005
= 16862 16863
* 135 1
+ 729 59
= 16865 16866
all 16867
spec 80 5 2046
spec 16868 247 16869
spec 16864 3845 16870
subst 16778 16807 16781 16861 16871
subst 16778 16781 16769 16804 16872
* 16774 113
* 16776 7123
= 16875 16862
refl 16874
law 16877
subst 16876 113 3845 16183 16878
* 1 7123
= 16771 16880
spec 2869 5 2870
refl 16770
law 16883
subst 16881 885 16774 16882 16884
subst 16773 16874 16775 16879 16885
subst 16773 16775 16769 16873 16886
subst 16772 16770 16769 16887 16884
+ 5362 2051
+ 64 16889
+ 1981 16890
+ 5005 1967
+ 4021 16892
+ 16783 16893
= 16894 1
+ 1981 16889
+ 64 16896
+ 16783 16892
+ 4021 16898
= 16899 9547
= 16898 1
+ 1981 2051
+ 5362 16902
+ 16783 1967
+ 5005 16904
= 16905 8760
+ 16783 1
+ 1 16783
= 16907 16908
spec 15 1981 2046
spec 16909 2051 16910
refl 16903
law 16912
subst 16906 16902 16767 16911 16913
+ 16783 8760
+ 5005 16907
= 16915 16916
* 247 590
+ 16918 8
+ 16918 1
+ 5 16920
= 16919 16921
all 16922
spec 34 1981 2046
spec 16923 5362 16924
spec 16917 2051 16925
subst 16901 16903 16768 16914 16926
refl 16897
law 16928
subst 16900 16896 16768 16927 16929
+ 16783 9547
+ 4021 16907
= 16931 16932
spec 16923 64 16924
spec 16933 16889 16934
subst 16895 16897 16769 16930 16935
* 885 1
+ 2051 16937
+ 1981 16938
+ 16783 16757
= 16940 16907
= 16757 1
+ 64 5362
+ 2051 16943
+ 4021 5005
+ 1967 16945
= 16946 1
+ 2051 5362
+ 64 16948
+ 1967 5005
+ 4021 16950
= 16951 9547
spec 11739 5362 11740
refl 16949
law 16954
subst 16952 16948 16889 16953 16955
spec 16206 5362 16207
subst 16947 16949 16890 16956 16957
= 16757 1968
= 16756 1
* 16774 1
* 16776 5
= 16962 1
+ 59 9041
+ 69 5013
= 16965 1
+ 64 9041
+ 4021 5013
= 16968 9547
refl 16967
law 16970
subst 16969 9041 5362 9365 16971
= 16965 9369
refl 16964
law 16974
subst 16973 59 64 10944 16975
subst 16966 16967 16943 16972 16976
spec 16864 1 16870
subst 16963 16964 16943 16977 16978
= 16756 64
refl 16937
law 16981
subst 16980 885 16774 16882 16982
subst 16960 16961 16943 16979 16983
refl 16938
law 16985
subst 16959 16937 16943 16984 16986
subst 16942 16944 16890 16958 16987
refl 16939
law 16989
subst 16941 16938 16890 16988 16990
+ 1 16757
= 16758 16992
+ 15243 16938
refl 16994
law 16995
subst 16993 15243 1981 16822 16996
subst 16766 16939 16891 16991 16997
subst 16766 16891 16769 16936 16998
subst 16766 16769 16770 16888 16999
subst 16760 113 17 16765 17000
subst 16750 885 127 16755 17001
mp 16746 16747 17002
intro 17003
mp 16743 2046 17004
intro 17005
gen 17006
mp 116 2046 17007
intro 17008
dne 17009
mp 16737 2046 17010
intro 17011
gen 17012
mp 131 2046 17013
intro 17014
dne 17015
intro 17016
intro 17017
gen 17018
gen 17019
gen 17020
gen 17021
mp 158 16733 17022
intro 17023
+ 1258 1
= 17025 133
imp 17026 89
all 17027
imp 17028 89
+ 553 127
+ 17030 1
= 17031 1258
imp 17032 89
all 17033
imp 17034 89
+ 1258 8
= 17036 133
spec 17033 8 2046
+ 17030 18
= 17039 3845
+ 8681 1
= 17039 17041
= 17039 1
+ 112 247
+ 5 17044
+ 1 17045
+ 885 113
+ 8681 7123
= 1 17048
= 17048 1
+ 16774 3845
+ 16776 16105
= 17052 1
+ 1 17044
+ 5 17054
spec 32 17044 9149
+ 247 3845
+ 5 17057
+ 553 16105
+ 17 17059
= 17060 25
= 17059 1
+ 1 1258
+ 5 17030
= 17064 8
spec 2869 112 2870
refl 17063
law 17067
subst 17065 1258 17044 17066 17068
+ 553 8
+ 5 1111
= 17070 17071
+ 590 8
+ 5 1748
= 17073 17074
all 17075
spec 34 247 2046
spec 17076 1 17077
spec 17072 112 17078
subst 17062 17063 17054 17069 17079
refl 17058
law 17081
subst 17061 17057 17054 17080 17082
+ 16776 1
+ 17 1111
= 17084 17085
spec 8790 247 8791
spec 17086 3845 17087
subst 17053 17058 17055 17083 17088
subst 17053 17055 17046 17056 17089
+ 16774 113
+ 16776 7123
= 17092 17084
refl 17091
law 17094
subst 17093 113 3845 16183 17095
+ 1 7123
= 17048 17097
refl 17047
law 17099
subst 17098 885 16774 16882 17100
subst 17050 17091 17051 17096 17101
subst 17050 17051 17046 17090 17102
subst 17049 17047 17046 17103 17100
+ 17044 13
+ 127 553
+ 17106 8841
= 17107 1
+ 1 16774
+ 112 17109
+ 5 16776
+ 127 17111
= 17112 1
+ 112 16774
+ 1 17114
+ 127 16776
+ 5 17116
= 17117 8
+ 127 25
= 17119 16685
spec 9292 5 9293
spec 17120 247 17121
refl 17115
law 17123
subst 17118 17114 17045 17122 17124
spec 9302 16774 9303
subst 17113 17115 17046 17125 17126
+ 247 13
+ 112 17128
+ 553 8841
+ 127 17130
= 17131 128
= 17130 1
+ 1 885
+ 5 8681
= 17135 8
refl 17134
law 17137
subst 17136 885 16774 16882 17138
spec 17072 5 17078
subst 17133 17134 17109 17139 17140
refl 17129
law 17142
subst 17132 17128 17109 17141 17143
+ 17106 1
+ 127 1111
= 17145 17146
+ 885 1
= 17148 9289
all 17149
spec 23 112 2046
spec 17150 247 17151
spec 17147 13 17152
subst 17108 17129 17110 17144 17153
subst 17108 17110 17046 17127 17154
+ 17044 8
+ 17106 18
= 17157 17145
refl 17156
law 17159
subst 17158 8 13 9091 17160
+ 1 18
= 17039 17162
refl 17036
law 17164
subst 17163 1258 17044 17066 17165
subst 17043 17156 17105 17161 17166
subst 17043 17105 17046 17155 17167
subst 17043 17046 17047 17104 17168
subst 17042 113 17 16765 17169
subst 17040 885 127 16755 17170
mp 17037 17038 17171
intro 17172
mp 17035 2046 17173
intro 17174
gen 17175
mp 116 2046 17176
intro 17177
dne 17178
mp 17029 2046 17179
intro 17180
gen 17181
mp 131 2046 17182
intro 17183
dne 17184
intro 17185
intro 17186
gen 17187
gen 17188
gen 17189
gen 17190
mp 145 17024 17191
intro 17192
= 9300 17
spec 13275 8 2046
+ 247 18
= 17196 1
= 17196 13
= 1 7008
subst 17199 7123 112 2046 7130
refl 112
law 17201
subst 10694 112 7123 17200 17202
+ 1 16105
+ 7008 5
= 1 17205
= 17205 1
+ 7311 5
= 17208 1
+ 5 5568
spec 32 127 9149
+ 17 885
= 17212 25
spec 9056 1 9057
refl 9301
law 17215
subst 17213 128 5568 17214 17216
+ 7311 1
+ 17 1862
= 17218 17219
spec 8790 127 8791
spec 17220 1 17221
subst 17209 9301 17210 17217 17222
subst 17209 17210 17204 17211 17223
= 17205 13
spec 9056 5 9057
refl 9596
law 17227
subst 17225 7123 16105 17226 17228
subst 17207 16707 17204 17224 17229
subst 17206 9596 17204 17230 17228
+ 127 13
+ 247 8841
= 17233 1
+ 5 7008
= 17235 8
refl 17097
law 17237
subst 17236 7123 16105 17226 17238
all 17072
spec 34 127 2046
spec 17240 1 17241
spec 9291 5 17242
subst 17234 17097 17204 17239 17243
= 17196 1862
refl 9300
law 17246
subst 17245 8 13 9091 17247
subst 17197 17232 17204 17244 17248
subst 17197 17204 9596 17231 17249
subst 17198 7123 112 17203 17250
subst 17197 113 17 16765 17251
mp 17194 17195 17252
intro 17253
mp 13277 2046 17254
intro 17255
gen 17256
mp 116 2046 17257
intro 17258
dne 17259
mp 3724 2046 17260
intro 17261
gen 17262
mp 116 2046 17263
intro 17264
dne 17265
intro 17266
intro 17267
gen 17268
gen 17269
gen 17270
mp 126 17193 17271
intro 17272
spec 106 0 2046
= 11454 1
subst 17275 5 1 2046 11458
mp 3029 17274 17276
intro 17277
intro 17278
gen 17279
gen 17280
mp 111 17273 17281
intro 17282
= 11479 193
spec 100 51 2046
= 1 6
subst 17286 193 231 11495 16502
subst 11483 231 193 17287 11481
mp 17284 17285 17288
intro 17289
gen 17290
mp 103 17283 17291
intro 17292
spec 95 1 2046
spec 3 1 2046
mp 3 17294 17295
intro 17296
gen 17297
mp 98 17293 17298
intro 17299
= 3019 1
spec 90 0 2046
mp 17301 17302 3035
intro 17303
gen 17304
mp 93 17300 17305
intro 17306
* 69 193
* 17 221
= 17308 17309
imp 84 17310
all 17311
* 59 0
* 1 0
* 5 17314
= 17313 17315
ind 84
* 69 0
= 17318 1
* 5 0
* 17 0
= 17321 70
= 1 17320
mul0 1
law 17324
refl 17314
law 17326
subst 17323 17314 0 17325 17327
refl 17320
law 17329
subst 17322 0 17314 17328 17330
= 1 17321
mul0 5
law 17333
subst 17332 17320 0 17334 17330
subst 3933 17320 17315 17331 17335
mul0 59
law 17337
subst 17319 0 17315 17336 17338
mp 17316 17317 17339
* 314 6
= 17341 1
+ 82 69
* 314 5
+ 17344 314
= 17345 1
+ 83 69
+ 12160 314
= 17348 1
+ 59 5
* 17 17350
+ 69 17
* 112 17352
= 17353 729
= 1 16079
mulS 5 1
law 17356
refl 221
law 17358
subst 17355 221 17350 17357 17359
refl 17351
law 17361
subst 17354 17350 221 17360 17362
= 1 17353
* 112 350
+ 12160 729
= 17365 17366
spec 9730 59 9731
spec 17367 5 17368
subst 17364 17351 17347 17369 17362
subst 17349 17351 17309 17363 17370
= 17345 11237
refl 17343
law 17373
subst 17372 82 83 2046 17374
subst 17346 17347 17309 17371 17375
mulS 69 1
law 17377
subst 17342 17343 17309 17376 17378
intro 17379
gen 17380
mp 17312 17340 17381
gen 17382
gen 17383
mp 87 17307 17384
intro 17385
* 1648 5
= 17387 1
* 1 18
* 5 1648
= 17390 1
+ 10857 64
+ 2051 4021
= 17393 1
+ 70 64
+ 148 4021
= 17396 328
spec 66 1 2046
spec 65 5 17398
refl 17395
law 17400
subst 17397 64 59 17399 17401
= 17393 16159
spec 65 17 17398
refl 17392
law 17405
subst 17403 10857 70 17404 17406
subst 17394 17395 77 17402 17407
* 5 113
+ 2051 59
= 17409 17410
spec 73 17 8937
spec 17411 5 17412
subst 17391 17392 77 17408 17413
* 1648 1
* 1 1648
= 17415 17416
spec 66 18 2046
spec 17417 1 17418
subst 17388 17389 77 17414 17419
gen 17420
gen 17421
gen 17422
mp 81 17386 17423
intro 17424
* 17 16284
+ 69 220
= 17426 17427
imp 72 17428
all 17429
* 5 3019
+ 59 17320
= 17431 17432
ind 72
* 17 3028
= 17435 1
= 69 1
+ 59 0
+ 69 0
= 17439 350
refl 17438
law 17441
subst 17440 0 17320 17335 17442
= 1 17439
add0 59
law 17445
subst 17444 17438 59 17446 17442
subst 17437 17438 17432 17443 17447
= 17435 70
refl 17431
law 17450
subst 17449 3019 1 3035 17451
subst 17436 59 17432 17448 17452
mp 17433 17434 17453
* 112 16299
= 17455 1
* 17 9
* 112 16297
= 17458 1
+ 68 17
* 112 18
+ 17461 112
= 17462 1
+ 71 17
+ 314 148
+ 17465 112
= 17466 1
+ 70 17
+ 69 17468
+ 148 112
+ 314 17470
= 17471 315
mulS 17 1
law 17473
subst 15999 220 17468 17474 16001
refl 17469
law 17476
subst 17472 17468 220 17475 17477
+ 17465 1
+ 314 328
= 17479 17480
+ 15233 1
+ 274 8
= 17482 17483
all 17484
spec 23 69 2046
spec 17485 70 17486
spec 17481 17 17487
subst 17467 17469 17427 17478 17488
= 17462 3845
refl 17460
law 17491
subst 17490 68 71 2046 17492
subst 17463 17464 17427 17489 17493
mulS 17 8
law 17495
subst 17459 17460 17427 17494 17496
= 17455 729
refl 17426
law 17499
subst 17498 16284 9 16302 17500
subst 17456 17457 17427 17497 17501
intro 17502
gen 17503
mp 17430 17454 17504
gen 17505
gen 17506
mp 75 17425 17507
intro 17508
= 221 14369
imp 65 17510
all 17511
= 17314 48
ind 65
= 17320 1
* 0 5
= 1 17516
spec 49 1 2046
refl 48
law 17519
subst 17517 48 0 17518 17520
subst 17515 0 48 17521 17325
mp 17513 17514 17522
= 16079 1
= 17352 1
+ 64 5
= 1 6443
spec 62 1 2046
spec 61 5 17528
refl 14369
law 17530
subst 17527 14369 17526 17529 17531
= 17352 42
refl 17350
law 17534
subst 17533 59 64 2046 17535
subst 17525 17526 14369 17532 17536
subst 17524 17350 14369 17537 17357
intro 17538
gen 17539
mp 17512 17523 17540
gen 17541
mp 67 17509 17542
intro 17543
* 6 193
+ 221 193
= 17545 17546
imp 61 17547
all 17548
+ 17314 0
= 14509 17550
ind 61
= 14513 1
+ 17320 0
= 1 17554
add0 17314
law 17556
refl 17550
law 17558
subst 17555 17550 17314 17557 17559
subst 3933 17314 17550 17560 17328
subst 17553 0 17550 17561 14517
mp 17551 17552 17562
* 168 6
= 17564 1
+ 475 168
= 17566 1
+ 60 6
+ 69 5
+ 17569 168
= 17570 1
+ 60 5
s 17572
+ 17569 17
s 17574
= 17575 1
+ 17350 1
s 17577
+ 17352 5
s 17579
= 17580 1
+ 17350 193
+ 17352 6
= 17583 16527
refl 17582
law 17585
subst 17584 17350 221 17360 17586
= 1 17583
addS 17350 1
law 17589
subst 17588 17582 17578 17590 17586
subst 17581 17582 17546 17587 17591
= 17575 193
+ 17569 1
+ 350 5
= 17594 17595
+ 868 1
+ 315 5
= 17597 17598
all 17599
spec 29 59 2046
spec 17600 1 17601
spec 17596 5 17602
refl 17573
law 17604
subst 17593 17572 17577 17603 17605
subst 17576 17578 17546 17592 17606
addS 60 5
law 17608
subst 17571 17573 17546 17607 17609
= 17566 16531
subst 17611 58 60 2046 14637
subst 17567 17568 17546 17610 17612
mulS 6 1
law 17614
subst 17565 14635 17546 17613 17615
intro 17616
gen 17617
mp 17549 17563 17618
gen 17619
mp 63 17544 17620
intro 17621
* 51 193
= 17623 193
imp 56 17624
all 17625
* 51 0
= 17627 0
ind 56
mul0 51
law 17630
mp 17628 17629 17631
* 51 6
= 17633 1
+ 55 51
+ 456 51
= 17636 1
+ 55 0
s 17638
+ 456 0
s 17640
= 17641 1
s 55
= 457 193
refl 17643
law 17645
subst 17644 55 1 2046 17646
= 17641 193
add0 55
law 17649
refl 17639
law 17651
subst 17648 17638 55 17650 17652
subst 17642 17643 193 17647 17653
addS 55 0
law 17655
subst 17637 17639 193 17654 17656
mulS 51 1
law 17658
subst 17634 17635 193 17657 17659
intro 17660
gen 17661
mp 17626 17632 17662
mp 57 17622 17663
intro 17664
= 8883 1
+ 17314 1
+ 17320 5
= 17668 1
= 17668 13
refl 17667
law 17671
subst 17670 17314 0 17325 17672
subst 17669 2 1 17295 17673
mulS 1 0
law 17675
subst 17666 17667 1 17674 17676
gen 17677
mp 54 17665 17678
intro 17679
* 0 193
= 17681 0
imp 49 17682
all 17683
* 0 0
= 17685 0
ind 49
mul0 0
law 17688
mp 17686 17687 17689
* 0 6
= 17691 1
+ 48 0
+ 17516 0
= 17694 1
add0 48
law 17696
subst 17695 48 0 2046 17697
mulS 0 1
law 17699
subst 17692 17693 0 17698 17700
intro 17701
gen 17702
mp 17684 17690 17703
mp 50 17680 17704
intro 17705
= 113 25
imp 17707 3920
= 128 8
imp 17709 16012
all 17710
spec 40 17 2046
spec 17711 5 17712
spec 17708 1 17713
= 16581 1
spec 14 5 11480
subst 17715 13 8 17716 2046
subst 2965 42 8 17717 16617
mp 36 17714 17718
intro 17719
gen 17720
gen 17721
gen 17722
mp 47 17706 17723
intro 17724
+ 17 193
= 17726 16284
imp 17727 37
imp 38 17728
all 17729
= 3028 3019
imp 17731 104
ind 38
subst 17275 3019 1 3035 2046
subst 291 3028 1 17734 16543
intro 17735
mp 17732 17733 17736
= 16576 9
inj 25 8
law 17739
+ 112 6
= 17741 1
subst 17742 16284 9 16302 2046
= 1 17741
addS 17 1
law 17745
refl 17726
law 17747
subst 17744 17726 16576 17746 17748
subst 16579 17726 9 17743 17749
mp 17738 17740 17750
mp 36 2046 17751
intro 17752
intro 17753
gen 17754
mp 17730 17737 17755
gen 17756
gen 17757
mp 41 17725 17758
intro 17759
+ 112 18
= 17761 1
+ 1648 5
= 17763 1
+ 8841 1
+ 17 112
+ 17766 1
= 17767 9574
spec 8790 17 8791
spec 17768 1 17769
= 17763 13
spec 7314 5 7315
refl 19
law 17773
subst 17771 18 8841 17772 17774
subst 17764 17765 31 17770 17775
= 1 17763
+ 1648 1
= 17778 9573
spec 9598 5 9599
spec 17779 1 17780
subst 17777 19 20 17781 17774
subst 17762 19 31 17776 17782
gen 17783
gen 17784
gen 17785
mp 35 17760 17786
intro 17787
+ 17 13
+ 135 17
= 1 17790
spec 9598 1 9599
spec 8789 5 17792
refl 26
law 17794
subst 17791 26 17789 17793 17795
= 17761 113
refl 20
law 17798
subst 17797 8 13 9091 17799
subst 17762 17789 26 17796 17800
subst 17764 20 26 17801 17781
gen 17802
gen 17803
gen 17804
mp 30 17788 17805
intro 17806
+ 18 193
+ 17 16284
= 17808 17809
imp 21 17810
all 17811
+ 8 0
+ 5 3019
= 17813 17814
ind 21
+ 18 0
= 17817 1
= 1 3028
refl 3019
law 17820
subst 17819 3019 1 3035 17821
refl 8
law 17823
subst 3844 1 3019 17822 17824
add0 8
law 17826
subst 17818 8 17814 17825 17827
mp 17815 17816 17828
+ 1648 6
= 17830 1
s 19
s 17763
= 17833 1
s 20
s 17761
= 17836 1
+ 17 9
+ 112 16297
= 17839 113
refl 17838
law 17841
subst 17840 9 16284 16305 17842
= 1 17839
addS 17 8
law 17845
subst 17844 17838 17835 17846 17842
subst 17837 17838 17809 17843 17847
= 17833 193
refl 17832
law 17850
subst 17849 19 20 2046 17851
subst 17834 17835 17809 17848 17852
addS 18 1
law 17854
subst 17831 17832 17809 17853 17855
intro 17856
gen 17857
mp 17812 17829 17858
gen 17859
gen 17860
mp 24 17807 17861
intro 17862
= 16284 11423
imp 14 17864
all 17865
= 3019 2
ind 14
+ 0 5
= 1 17869
refl 2
law 17871
subst 17870 2 1 17295 17872
subst 3029 1 2 17873 3035
mp 17867 17868 17874
s 13
= 1 11426
spec 11 1 2046
spec 10 5 17878
subst 17877 11423 17876 17879 11497
= 16297 193
refl 9
law 17882
subst 17881 8 13 2046 17883
subst 16298 17876 11423 17880 17884
subst 16539 9 11423 17885 16302
intro 17886
gen 17887
mp 17866 17875 17888
gen 17889
mp 16 17863 17890
intro 17891
+ 6 193
s 16284
= 17893 17894
imp 10 17895
all 17896
+ 193 0
= 17898 11484
ind 10
+ 6 0
= 17901 1
subst 16480 1 3019 17822 16502
add0 193
law 17904
subst 17902 193 11484 17903 17905
mp 17899 17900 17906
+ 168 6
= 17908 1
s 7
s 11429
= 17911 1
s 9
s 16297
= 17914 193
refl 17913
law 17916
subst 17915 9 16284 16305 17917
= 17911 193
refl 17910
law 17920
subst 17919 7 9 2046 17921
subst 17912 17913 17894 17918 17922
addS 6 1
law 17924
subst 17909 17910 17894 17923 17925
intro 17926
gen 17927
mp 17897 17907 17928
gen 17929
mp 12 17892 17930
intro 17931
+ 0 193
= 17933 193
imp 3 17934
all 17935
+ 0 0
= 17937 0
ind 3
add0 0
law 17940
mp 17938 17939 17941
+ 0 6
= 17943 1
s 2
s 17869
= 17946 193
refl 17945
law 17948
subst 17947 2 1 2046 17949
addS 0 1
law 17951
subst 17944 17945 193 17950 17952
intro 17953
gen 17954
mp 17936 17942 17955
mp 4 17932 17956"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n9 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n3 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n3))))) → (n2 = n5))))))))))) :=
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
