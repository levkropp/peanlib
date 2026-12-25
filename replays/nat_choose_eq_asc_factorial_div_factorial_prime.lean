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
v n0
+ 1 2
v n7
v n6
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n4
+ 1 12
v n5
+ 5 14
= 13 15
imp 11 16
+ 6 2
= 18 1
imp 19 8
all 20
imp 21 8
= 12 0
imp 22 23
imp 24 8
imp 17 25
imp 26 8
s 14
+ 28 2
= 29 5
imp 30 8
all 31
imp 32 8
v n3
= 34 0
imp 33 35
+ 5 2
= 37 14
imp 38 8
all 39
imp 40 8
v n9
+ 42 34
v n8
= 43 44
s 1
+ 46 2
v n1
* 1 48
s 49
= 47 50
imp 51 8
all 52
imp 53 8
v n2
* 2 50
+ 56 1
= 55 57
imp 58 8
all 59
imp 60 8
imp 61 8
imp 54 62
imp 63 8
s 55
+ 65 2
v n13
= 66 67
imp 68 8
all 69
imp 70 8
s 48
+ 72 2
* 65 34
s 74
= 73 75
imp 76 8
all 77
imp 78 8
* 2 75
+ 80 48
= 12 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 79 86
imp 87 8
* 65 48
s 89
+ 90 2
s 65
* 92 34
s 93
= 91 94
imp 95 8
all 96
imp 97 8
* 2 94
+ 99 89
= 12 100
imp 101 8
all 102
imp 103 8
imp 104 8
imp 98 105
imp 106 8
imp 88 107
imp 71 108
all 109
all 110
v n11
s 112
* 113 48
s 114
= 29 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 14
= 55 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
imp 128 8
imp 111 129
imp 130 8
imp 131 8
imp 64 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
v n14
= 66 141
imp 142 8
all 143
imp 144 8
imp 145 108
all 146
all 147
s 12
+ 149 2
v n12
s 151
* 152 48
s 153
= 150 154
imp 155 8
all 156
imp 157 8
* 2 154
+ 159 12
= 55 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 158 165
imp 166 8
imp 167 8
imp 148 168
imp 169 8
imp 170 8
imp 64 171
imp 172 8
imp 173 8
all 174
imp 175 8
imp 176 8
all 177
imp 178 8
= 66 44
imp 180 8
all 181
imp 182 8
imp 183 108
all 184
all 185
s 34
+ 187 2
s 5
* 189 48
s 190
= 188 191
imp 192 8
all 193
imp 194 8
* 2 191
+ 196 34
= 55 197
imp 198 8
all 199
imp 200 8
imp 201 8
imp 195 202
imp 203 8
imp 204 8
imp 186 205
imp 206 8
imp 207 8
imp 64 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
* 48 2
* 217 4
= 218 55
imp 219 8
imp 216 220
imp 221 8
imp 222 8
imp 179 223
imp 224 8
imp 225 8
imp 140 226
imp 227 8
imp 228 8
imp 45 229
imp 230 8
imp 231 8
all 232
imp 233 8
imp 234 8
all 235
imp 236 8
imp 237 8
all 238
imp 239 8
imp 240 8
all 241
imp 242 8
imp 41 243
imp 244 8
imp 36 245
imp 246 8
= 66 151
imp 248 8
all 249
imp 250 8
imp 251 108
all 252
all 253
v n10
s 255
* 256 48
s 257
= 150 258
imp 259 8
all 260
imp 261 8
* 2 258
+ 263 12
= 55 264
imp 265 8
all 266
imp 267 8
imp 268 8
imp 262 269
imp 270 8
imp 271 8
imp 254 272
imp 273 8
imp 274 8
imp 64 275
imp 276 8
imp 277 8
all 278
imp 279 8
imp 280 8
all 281
imp 282 8
+ 255 42
= 3 284
imp 285 8
all 286
imp 287 8
+ 42 44
= 3 289
imp 288 290
+ 284 2
= 292 1
imp 293 8
all 294
imp 295 8
= 2 0
imp 296 297
imp 298 8
imp 291 299
imp 300 8
= 73 42
imp 302 8
all 303
imp 304 8
= 48 0
imp 305 306
+ 42 2
= 308 48
imp 309 8
all 310
imp 311 8
+ 151 34
= 313 12
= 66 42
imp 315 8
all 316
imp 317 8
imp 318 108
all 319
all 320
s 4
* 322 48
s 323
= 29 324
imp 325 8
all 326
imp 327 8
* 2 324
+ 329 14
= 55 330
imp 331 8
all 332
imp 333 8
imp 334 8
imp 328 335
imp 336 8
imp 337 8
imp 321 338
imp 339 8
imp 340 8
imp 64 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
v n17
= 66 350
imp 351 8
all 352
imp 353 8
imp 354 108
all 355
all 356
v n15
s 358
* 359 48
s 360
= 150 361
imp 362 8
all 363
imp 364 8
* 2 361
+ 366 12
= 55 367
imp 368 8
all 369
imp 370 8
imp 371 8
imp 365 372
imp 373 8
imp 374 8
imp 357 375
imp 376 8
imp 377 8
imp 64 378
imp 379 8
imp 380 8
all 381
imp 382 8
imp 383 8
all 384
imp 385 8
* 217 14
= 387 55
imp 388 8
imp 216 389
imp 390 8
imp 391 8
imp 386 392
imp 393 8
imp 394 8
imp 349 395
imp 396 8
imp 397 8
imp 314 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 8
all 407
imp 408 8
imp 409 8
all 410
imp 411 8
imp 312 412
imp 413 8
imp 307 414
imp 415 8
imp 416 8
imp 301 417
imp 418 8
imp 419 8
all 420
imp 421 8
= 12 217
imp 423 8
imp 422 424
imp 425 8
imp 426 8
imp 283 427
imp 428 8
imp 429 8
all 430
imp 431 8
imp 432 8
all 433
imp 434 8
= 66 255
imp 436 8
all 437
imp 438 8
imp 439 108
all 440
all 441
s 44
* 443 48
s 444
= 150 445
imp 446 8
all 447
imp 448 8
* 2 445
+ 450 12
= 55 451
imp 452 8
all 453
imp 454 8
imp 455 8
imp 449 456
imp 457 8
imp 458 8
imp 442 459
imp 460 8
imp 461 8
imp 64 462
imp 463 8
imp 464 8
all 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 306 297
= 3 55
imp 472 8
all 473
imp 474 8
= 73 34
imp 476 8
all 477
imp 478 8
* 55 48
+ 480 2
= 481 34
imp 482 8
imp 479 483
imp 484 8
imp 485 8
all 486
imp 487 8
imp 475 488
imp 489 8
imp 471 490
imp 491 8
= 34 2
imp 492 493
imp 470 494
imp 435 495
imp 247 496
imp 27 497
all 498
all 499
all 500
all 501
all 502
all 503
all 504"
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
imp 304 191
imp 354 89
all 1944
imp 1945 89
imp 639 1946
imp 1947 89
imp 1943 1948
imp 1949 89
= 112 0
imp 304 1951
* 17 127
+ 1953 1
= 1954 112
imp 1955 89
imp 349 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 639 1961
imp 1962 89
imp 1952 1963
imp 1964 89
imp 303 1109
* 112 247
+ 1967 1
= 1968 127
imp 1969 89
imp 313 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 309 1975
imp 1976 89
imp 1966 1977
imp 1978 89
= 127 1
imp 339 1980
imp 1979 1981
imp 1951 304
= 147 247
imp 1984 89
imp 283 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 793 1990
imp 1991 89
imp 1983 1992
imp 1993 89
imp 1951 191
imp 289 89
all 1996
imp 1997 89
imp 793 1998
imp 1999 89
imp 1995 2000
imp 2001 89
imp 2002 104
imp 1994 2003
all 2004
= 315 553
imp 2006 89
imp 313 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 309 2012
imp 2013 89
imp 305 2014
imp 2015 89
= 328 553
imp 2017 89
imp 313 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 309 2023
imp 2024 89
imp 327 2025
imp 2026 89
imp 2027 104
imp 2016 2028
all 2029
all 2030
hyp
spec 344 17 2032
spec 2031 5 2033
spec 2005 112 2034
spec 1982 1 2035
* 5 112
+ 2037 0
= 2038 17
imp 2039 89
imp 639 2040
imp 2041 89
imp 1958 1979
imp 332 1994
all 2044
= 350 247
imp 2046 89
imp 349 2047
imp 2048 89
imp 2049 2016
all 2050
all 2051
spec 358 17 2032
spec 2052 5 2053
spec 2045 112 2054
spec 2043 0 2055
= 269 1270
imp 2057 89
all 2058
imp 2059 89
+ 1275 112
= 17 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2060 2066
imp 2067 89
imp 2068 89
imp 1267 2069
imp 2070 89
imp 2071 89
imp 470 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 235
spec 682 247 2032
spec 2081 5 2082
mp 1330 2083 2032
mp 639 2032 2084
+ 1953 0
= 2086 1
= 1 112
imp 1746 1109
imp 1778 1233
imp 2090 89
imp 2091 89
imp 1584 2092
imp 2093 89
imp 2094 89
imp 1754 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 1752 2109
imp 2110 89
imp 2089 2111
imp 2112 89
imp 2113 89
imp 1742 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
+ 1117 1034
= 231 2120
imp 2121 89
all 2122
imp 2123 89
+ 1034 1001
= 231 2125
imp 2124 2126
+ 2120 1
= 2128 51
imp 2129 89
all 2130
imp 2131 89
imp 2132 191
imp 2133 89
imp 2127 2134
imp 2135 89
= 7 1034
imp 2137 89
all 2138
imp 2139 89
imp 2140 304
+ 1034 1
= 2142 5
imp 2143 89
all 2144
imp 2145 89
+ 1165 112
= 2147 127
v n17
= 169 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 494
all 2154
all 2155
s 1119
* 2157 5
s 2158
= 246 2159
imp 2160 89
all 2161
imp 2162 89
* 1 2159
+ 2164 127
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2163 2170
imp 2171 89
imp 2172 89
imp 2156 2173
imp 2174 89
imp 2175 89
imp 470 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 1458
imp 2185 89
imp 2186 89
imp 1584 2187
imp 2188 89
imp 2189 89
imp 2148 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2146 2204
imp 2205 89
imp 2141 2206
imp 2207 89
imp 2208 89
imp 2136 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 1810
imp 2215 89
imp 2216 89
imp 1608 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
+ 1260 1117
= 231 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 2121
+ 2226 1
= 2232 51
imp 2233 89
all 2234
imp 2235 89
imp 2236 191
imp 2237 89
imp 2231 2238
imp 2239 89
= 7 1117
imp 2241 89
all 2242
imp 2243 89
imp 2244 304
+ 1117 1
= 2246 5
imp 2247 89
all 2248
imp 2249 89
+ 1128 112
= 2251 127
v n18
= 169 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 494
all 2258
all 2259
v n16
s 2261
* 2262 5
s 2263
= 246 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 127
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
imp 2277 89
imp 2260 2278
imp 2279 89
imp 2280 89
imp 470 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 1458
imp 2290 89
imp 2291 89
imp 1584 2292
imp 2293 89
imp 2294 89
imp 2252 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2250 2309
imp 2310 89
imp 2245 2311
imp 2312 89
imp 2313 89
imp 2240 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
= 247 59
imp 2320 89
imp 2319 2321
imp 2322 89
imp 2323 89
imp 1903 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2126 89
all 2333
imp 2334 89
imp 2335 1727
+ 2125 1
= 2337 51
imp 2338 89
all 2339
imp 2340 89
imp 2341 191
imp 2342 89
imp 2336 2343
imp 2344 89
= 7 1001
imp 2346 89
all 2347
imp 2348 89
imp 2349 304
+ 1001 1
= 2351 5
imp 2352 89
all 2353
imp 2354 89
+ 1260 112
= 2356 127
= 169 2261
imp 2358 89
all 2359
imp 2360 89
imp 2361 494
all 2362
all 2363
s 1157
* 2365 5
s 2366
= 246 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 127
= 17 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 89
imp 2364 2381
imp 2382 89
imp 2383 89
imp 470 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 1458
imp 2393 89
imp 2394 89
imp 1584 2395
imp 2396 89
imp 2397 89
imp 2357 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2355 2412
imp 2413 89
imp 2350 2414
imp 2415 89
imp 2416 89
imp 2345 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
= 112 70
imp 2422 2423
imp 1295 2424
imp 2332 2425
+ 1165 1260
= 231 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 2227
+ 2427 1
= 2433 51
imp 2434 89
all 2435
imp 2436 89
imp 2437 191
imp 2438 89
imp 2432 2439
imp 2440 89
= 7 1260
imp 2442 89
all 2443
imp 2444 89
imp 2445 304
+ 1260 1
= 2447 5
imp 2448 89
all 2449
imp 2450 89
+ 1157 112
= 2452 127
v n19
= 169 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 494
all 2459
all 2460
s 2149
* 2462 5
s 2463
= 246 2464
imp 2465 89
all 2466
imp 2467 89
* 1 2464
+ 2469 127
= 17 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2468 2475
imp 2476 89
imp 2477 89
imp 2461 2478
imp 2479 89
imp 2480 89
imp 470 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 1458
imp 2490 89
imp 2491 89
imp 1584 2492
imp 2493 89
imp 2494 89
imp 2453 2495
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
imp 2451 2509
imp 2510 89
imp 2446 2511
imp 2512 89
imp 2513 89
imp 2441 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
= 553 59
imp 2520 89
imp 2519 2521
imp 2522 89
imp 2523 89
imp 1193 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2214 1809
imp 1608 2533
imp 2532 2534
all 2535
+ 1128 1165
= 231 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 2428
+ 2537 1
= 2543 51
imp 2544 89
all 2545
imp 2546 89
imp 2547 191
imp 2548 89
imp 2542 2549
imp 2550 89
= 7 1165
imp 2552 89
all 2553
imp 2554 89
imp 2555 304
+ 1165 1
= 2557 5
imp 2558 89
all 2559
imp 2560 89
+ 1119 112
= 2562 127
v n20
= 169 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 494
all 2569
all 2570
s 2253
* 2572 5
s 2573
= 246 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 127
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
imp 2587 89
imp 2571 2588
imp 2589 89
imp 2590 89
imp 470 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1458
imp 2600 89
imp 2601 89
imp 1584 2602
imp 2603 89
imp 2604 89
imp 2563 2605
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
imp 2561 2619
imp 2620 89
imp 2556 2621
imp 2622 89
imp 2623 89
imp 2551 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 1810
imp 2630 89
imp 2631 89
imp 1778 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2319 1934
imp 1903 2641
imp 2640 2642
all 2643
all 2644
+ 1157 590
= 231 2646
imp 2647 89
all 2648
imp 2649 89
+ 1128 553
= 231 2651
imp 2650 2652
+ 2646 1
= 2654 51
imp 2655 89
all 2656
imp 2657 89
imp 2658 191
imp 2659 89
imp 2653 2660
imp 2661 89
imp 2662 1803
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 1810
imp 2668 89
imp 2669 89
imp 1330 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
+ 1165 247
= 231 2679
imp 2680 89
all 2681
imp 2682 89
+ 1260 127
= 231 2684
imp 2683 2685
+ 2679 1
= 2687 51
imp 2688 89
all 2689
imp 2690 89
imp 2691 191
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 1928
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 1934
imp 1845 2701
imp 2678 2702
all 2703
all 2704
all 2705
spec 1941 553 2032
spec 2706 247 2707
spec 2645 17 2708
spec 2536 5 2709
spec 2426 112 2710
mp 2225 2711 2032
mp 1330 2712 2032
imp 1732 89
all 2714
imp 2715 89
+ 51 127
= 2717 1846
imp 2716 2718
+ 1731 1
= 2720 51
imp 2721 89
all 2722
imp 2723 89
imp 2724 1109
imp 2725 89
imp 2719 2726
imp 2727 89
= 1127 553
imp 2729 89
all 2730
imp 2731 89
imp 2732 1951
= 1111 247
imp 2734 89
all 2735
imp 2736 89
= 1116 1001
= 1127 1878
imp 2739 89
all 2740
imp 2741 89
+ 1883 247
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 2750 89
imp 1875 2751
imp 2752 89
imp 2753 89
imp 470 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
* 59 590
= 2763 17
imp 2764 89
imp 1227 2765
imp 2766 89
imp 2767 89
imp 1193 2768
imp 2769 89
imp 2770 89
imp 2762 2771
imp 2772 89
imp 2773 89
imp 2738 2774
imp 2775 89
imp 2776 89
all 2777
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
imp 2737 2788
imp 2789 89
imp 2733 2790
imp 2791 89
imp 2792 89
imp 2728 2793
imp 2794 89
spec 2117 127 2032
mp 2728 2032 2032
mp 2792 2797 2032
intro 2798
mp 2795 2796 2799
intro 2800
mp 2119 2713 2801
refl 17
law 2803
subst 2088 17 2037 2802 2804
add0 2037
law 2806
subst 2087 2037 17 2805 2807
mp 2039 2085 2808
intro 2809
mp 2042 2056 2810
mp 1965 2036 2811
mp 1950 2812 2032
intro 2813
intro 2814
intro 2815
intro 2816
intro 2817
gen 2818
gen 2819
gen 2820
gen 2821
gen 2822
gen 2823
gen 2824
intro 2825
= 112 69
= 127 314
= 247 1
= 64 274
= 1 17
+ 554 1
= 2832 1305
imp 2833 89
all 2834
imp 2835 89
+ 1310 553
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2836 2842
imp 2843 89
imp 2844 89
imp 1302 2845
imp 2846 89
imp 2847 89
imp 470 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2080 291
imp 1295 2857
= 269 1403
imp 2859 89
all 2860
imp 2861 89
+ 1408 112
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 1400 2871
imp 2872 89
imp 2873 89
imp 470 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 104
imp 1608 2883
all 2884
spec 711 247 2032
spec 2885 5 2886
spec 2858 112 2887
mp 1330 2888 2032
mp 2856 2889 2032
refl 5
law 2891
subst 2831 5 112 2890 2892
* 127 1
= 2894 274
= 1 5
imp 1746 1951
imp 1778 2768
imp 2898 89
imp 2899 89
imp 1584 2900
imp 2901 89
imp 2902 89
imp 1754 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 1752 2917
imp 2918 89
imp 2897 2919
imp 2920 89
imp 2921 89
imp 1742 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2349 303
imp 2392 1614
imp 2929 89
imp 2930 89
imp 1584 2931
imp 2932 89
imp 2933 89
imp 2357 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2355 2948
imp 2949 89
imp 2928 2950
imp 2951 89
imp 2952 89
imp 2345 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2422 104
imp 2958 2959
imp 2140 303
imp 2184 1614
imp 2962 89
imp 2963 89
imp 1584 2964
imp 2965 89
imp 2966 89
imp 2148 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2146 2981
imp 2982 89
imp 2961 2983
imp 2984 89
imp 2985 89
imp 2136 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2214 104
imp 2991 2992
all 2993
imp 2685 89
all 2995
imp 2996 89
= 231 1753
imp 2997 2998
+ 2684 1
= 3000 51
imp 3001 89
all 3002
imp 3003 89
imp 3004 191
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 1639
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3008 1714
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 104
imp 3013 3019
all 3020
all 3021
spec 1724 553 2032
spec 3022 247 3023
spec 2994 1 3024
spec 2960 17 3025
mp 1808 3026 2032
mp 2927 3027 2032
refl 1
law 3029
subst 2896 1 17 3028 3030
refl 314
law 3032
subst 2895 17 1 3031 3033
subst 2830 112 5 2893 3034
subst 2829 59 314 3035 2032
intro 3036
mp 1809 2032 2032
intro 3038
intro 3039
mp 1811 2032 3040
intro 3041
dne 3042
mp 1809 3037 3043
intro 3044
mp 1808 2032 2032
intro 3046
intro 3047
mp 1811 2032 3048
intro 3049
dne 3050
mp 1808 3045 3051
intro 3052
mp 1812 2032 2032
intro 3054
intro 3055
mp 1814 2032 3056
intro 3057
dne 3058
mp 1812 3053 3059
intro 3060
mp 1330 2032 2032
intro 3062
intro 3063
mp 1814 2032 3064
intro 3065
dne 3066
mp 1330 3061 3067
intro 3068
mp 1815 3069 2032
mp 2828 2032 3070
intro 3071
gen 3072
mp 1817 2032 3073
intro 3074
dne 3075
mp 2827 2032 3076
intro 3077
gen 3078
mp 1820 2032 3079
intro 3080
dne 3081
intro 3082
intro 3083
intro 3084
gen 3085
gen 3086
gen 3087
gen 3088
gen 3089
mp 1942 2826 3090
intro 3091
imp 917 1951
= 1862 17
imp 3094 89
all 3095
imp 3096 89
= 1867 247
= 1127 1305
imp 3099 89
all 3100
imp 3101 89
+ 1310 247
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 89
imp 1302 3111
imp 3112 89
imp 3113 89
imp 470 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 1903 2768
imp 3123 89
imp 3124 89
imp 3122 3125
imp 3126 89
imp 3127 89
imp 3098 3128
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
imp 3139 89
all 3140
imp 3141 89
imp 3097 3142
imp 3143 89
imp 3093 3144
imp 3145 89
imp 917 191
imp 1903 1353
imp 3148 89
imp 3149 89
imp 3122 3150
imp 3151 89
imp 3152 89
imp 3098 3153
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
imp 3097 3167
imp 3168 89
imp 3147 3169
imp 3170 89
= 112 1
imp 3171 3172
imp 3146 3173
= 269 553
imp 3175 89
all 3176
imp 3177 89
imp 3178 304
= 1111 112
imp 3180 89
all 3181
imp 3182 89
= 1116 553
imp 1193 1458
imp 3185 89
imp 3186 89
imp 1295 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3183 3204
imp 3205 89
imp 3179 3206
imp 3207 89
imp 3178 191
imp 1193 1353
imp 3210 89
imp 3211 89
imp 1295 3212
imp 3213 89
imp 3214 89
imp 3184 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3183 3229
imp 3230 89
imp 3209 3231
imp 3232 89
imp 3233 104
imp 3208 3234
all 3235
spec 1512 1 2032
spec 1511 112 3237
spec 3236 17 3238
spec 3174 5 3239
mp 1638 3240 2032
imp 283 303
imp 1903 1614
imp 3243 89
imp 3244 89
imp 1584 3245
imp 3246 89
imp 3247 89
imp 1868 3248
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
imp 1866 3262
imp 3263 89
imp 3242 3264
imp 3265 89
imp 3266 89
imp 1860 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 2716 1847
imp 2724 191
imp 3274 89
imp 3273 3275
imp 3276 89
= 7 553
imp 3278 89
all 3279
imp 3280 89
imp 3281 1951
= 1111 5
imp 3283 89
all 3284
imp 3285 89
= 1116 127
imp 1584 2771
imp 3288 89
imp 3289 89
imp 3287 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3286 3304
imp 3305 89
imp 3282 3306
imp 3307 89
imp 3308 89
imp 3277 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 1860 3266
imp 3314 3315
imp 1746 303
imp 1778 1614
imp 3318 89
imp 3319 89
imp 1584 3320
imp 3321 89
imp 3322 89
imp 1754 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 1752 3337
imp 3338 89
imp 3317 3339
imp 3340 89
imp 3341 89
imp 1742 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3281 304
imp 1584 3187
imp 3349 89
imp 3350 89
imp 3287 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3286 3365
imp 3366 89
imp 3348 3367
imp 3368 89
imp 3277 3369
imp 3347 3370
all 3371
+ 1034 127
= 231 3373
imp 3374 89
all 3375
imp 3376 89
= 231 1867
imp 3377 3378
+ 3373 1
= 3380 51
imp 3381 89
all 3382
imp 3383 89
imp 3384 191
imp 3385 89
imp 3379 3386
imp 3387 89
imp 3388 1639
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3378 89
all 3394
imp 3395 89
+ 590 17
= 231 3397
imp 3396 3398
+ 1867 1
= 3400 51
imp 3401 89
all 3402
imp 3403 89
imp 3404 191
imp 3405 89
imp 3399 3406
imp 3407 89
imp 3408 1682
imp 3393 3409
all 3410
all 3411
spec 1687 127 2032
spec 3412 112 3413
spec 3372 5 3414
spec 3316 1 3415
mp 3272 3416 2032
mp 1547 3417 2032
mp 1713 3241 3418
intro 3419
mp 1638 2032 2032
intro 3421
intro 3422
mp 1640 2032 3423
intro 3424
dne 3425
mp 1638 3420 3426
intro 3427
mp 1547 2032 2032
intro 3429
intro 3430
mp 1640 2032 3431
intro 3432
dne 3433
mp 1547 3428 3434
intro 3435
mp 1641 3436 2032
mp 37 2032 3437
intro 3438
gen 3439
mp 1643 2032 3440
intro 3441
dne 3442
intro 3443
intro 3444
gen 3445
gen 3446
gen 3447
gen 3448
mp 1725 3092 3449
intro 3450
= 169 127
imp 3452 89
all 3453
imp 3454 89
imp 3455 303
= 128 17
imp 3457 89
all 3458
imp 3459 89
= 1549 247
imp 3122 1617
imp 3462 89
imp 3463 89
imp 3461 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3460 3478
imp 3479 89
imp 3456 3480
imp 3481 89
imp 283 1951
imp 1584 3125
imp 3484 89
imp 3485 89
imp 1868 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 1866 3500
imp 3501 89
imp 3483 3502
imp 3503 89
+ 51 5
= 3505 1536
imp 1535 3506
imp 1543 304
imp 3508 89
imp 3507 3509
imp 3510 89
= 3505 1531
imp 1850 3512
imp 1856 304
imp 3514 89
imp 3513 3515
imp 3516 89
imp 1860 104
imp 3517 3518
= 3505 1846
imp 2716 3520
imp 2724 304
imp 3522 89
imp 3521 3523
imp 3524 89
imp 3277 104
imp 3525 3526
all 3527
= 113 1726
imp 3529 89
all 3530
imp 3531 89
= 18 1731
imp 3532 3533
= 1734 112
imp 3535 89
all 3536
imp 3537 89
imp 3538 304
imp 3539 89
imp 3534 3540
imp 3541 89
= 25 1731
imp 3532 3543
imp 3538 191
imp 3545 89
imp 3544 3546
imp 3547 89
imp 3548 104
imp 3542 3549
all 3550
all 3551
spec 1529 1536 2032
spec 3552 51 3553
spec 3528 1 3554
spec 3519 5 3555
mp 1547 3556 2032
mp 3511 3557 2032
subst 3504 1 5 3558 2032
intro 3559
mp 1638 3560 3426
intro 3561
mp 1547 3562 3434
intro 3563
mp 1641 3564 2032
mp 3482 2032 3565
intro 3566
gen 3567
mp 1643 2032 3568
intro 3569
dne 3570
intro 3571
intro 3572
gen 3573
gen 3574
gen 3575
gen 3576
mp 1688 3451 3577
intro 3578
imp 132 89
= 18 25
+ 1 112
= 3582 13
imp 3583 290
all 3584
spec 46 5 2032
spec 3585 1 3586
spec 44 17 3587
= 1648 1
= 1 135
mp 1520 2032 2032
intro 3591
intro 3592
mp 1523 2032 3593
intro 3594
dne 3595
imp 1866 89
= 8 247
imp 3598 89
all 3599
imp 3600 89
imp 3597 3601
spec 206 112 2032
spec 3602 17 3603
mp 3580 3604 2032
mp 1391 3596 3605
refl 25
law 3607
subst 3590 25 112 3606 3608
mp 1515 2032 2032
intro 3610
intro 3611
mp 1518 2032 3612
intro 3613
dne 3614
mp 1391 3615 3605
subst 3589 112 25 3609 3616
mp 3581 3588 3617
mp 104 2032 3618
intro 3619
mp 1521 2032 2032
intro 3621
intro 3622
mp 1523 2032 3623
intro 3624
dne 3625
mp 132 3626 2032
subst 2896 1 0 3627 3030
mp 1516 2032 2032
intro 3629
intro 3630
mp 1518 2032 3631
intro 3632
dne 3633
mp 132 3634 2032
subst 291 0 1 3628 3635
mp 104 2032 3636
intro 3637
mp 3580 3620 3638
intro 3639
dne 3640
intro 3641
intro 3642
gen 3643
gen 3644
gen 3645
gen 3646
mp 1530 3579 3647
intro 3648
imp 1386 89
= 1127 5
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3655 3601
spec 715 112 2032
spec 3656 17 3657
mp 3650 3658 2032
= 269 1305
imp 3660 89
all 3661
imp 3662 89
+ 1310 112
= 17 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
imp 3671 89
imp 1302 3672
imp 3673 89
imp 3674 89
imp 470 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
spec 1101 127 2032
= 112 17
= 127 112
imp 1227 89
all 3689
spec 1101 17 2032
= 247 127
= 69 193
imp 3693 89
all 3694
= 59 0
imp 3696 89
spec 198 59 2032
= 0 59
= 0 1
imp 3700 89
imp 235 3701
spec 189 0 2032
spec 3702 59 3703
= 231 148
imp 3705 89
all 3706
imp 3707 89
imp 235 3708
imp 309 3709
spec 646 5 2032
spec 3710 1 3711
imp 2882 235
spec 682 553 2032
spec 3713 5 3714
mp 1452 3715 2032
mp 639 3712 3716
= 269 1559
imp 3718 89
all 3719
imp 3720 89
+ 1564 112
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 3729 89
imp 1557 3730
imp 3731 89
imp 3732 89
imp 470 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 235
spec 682 112 2032
spec 3742 1 3743
mp 1227 3744 2032
mp 235 3717 3745
mp 643 3704 3746
= 1 69
refl 59
law 3749
subst 3748 59 0 2032 3750
mp 3699 3747 3751
intro 3752
mp 3697 3698 3753
= 553 247
* 553 193
* 247 193
= 3756 3757
* 590 193
= 3759 3756
= 590 553
imp 3760 3761
* 1001 193
= 3763 221
= 1001 5
imp 3764 3765
all 3766
spec 229 553 2032
spec 3767 247 3768
spec 3762 1 3769
* 590 1
* 553 1
= 3771 3772
* 590 314
= 3774 1
* 69 553
* 247 69
* 314 590
= 3778 1
* 69 247
* 314 553
= 3781 1
* 17 247
* 5 3783
* 553 314
= 1 3785
= 3785 1
* 5 17
* 247 3788
* 17 112
* 553 3790
= 3791 1
* 247 17
* 5 3793
* 553 112
* 17 3795
= 3796 70
* 1 553
= 3772 3798
spec 66 247 2032
spec 3799 17 3800
refl 3794
law 3802
subst 3797 3793 3783 3801 3803
* 5 247
* 3805 17
* 17 553
* 3807 1
* 17 3772
= 3808 3809
* 148 1
* 112 59
= 3811 3812
all 3813
spec 86 5 2032
spec 3814 247 3815
spec 3810 17 3816
* 247 5
* 3818 17
* 553 17
* 3820 112
* 1 112
= 3821 3822
spec 3799 5 3800
refl 3819
law 3825
subst 3823 3818 3805 3824 3826
= 1 3821
* 3820 1
* 553 70
= 3829 3830
* 590 5
* 3832 1
* 590 59
= 3833 3834
all 3835
spec 86 247 2032
spec 3836 5 3837
spec 3831 17 3838
subst 3828 3819 3789 3839 3826
subst 3792 3819 3806 3827 3840
subst 3792 3806 3794 3817 3841
subst 3792 3794 3784 3804 3842
= 3785 3772
= 729 3822
spec 66 17 2032
spec 3845 5 3846
refl 3777
law 3848
subst 3844 69 3788 3847 3849
subst 3787 3789 3784 3843 3850
subst 3786 3777 3784 3851 3849
* 3788 247
* 3790 1
* 17 729
= 3854 3855
spec 3814 17 3815
spec 3856 247 3857
= 3781 3798
refl 3780
law 3860
subst 3859 69 3788 3847 3861
subst 3782 3853 3784 3858 3862
subst 3782 3784 3777 3852 3863
= 1 3781
= 246 1559
imp 3866 89
all 3867
imp 3868 89
+ 1564 127
= 17 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3869 3875
imp 3876 89
imp 3877 89
imp 1557 3878
imp 3879 89
imp 3880 89
imp 470 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
= 2832 1878
imp 3890 89
all 3891
imp 3892 89
+ 1883 553
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3901 89
imp 1875 3902
imp 3903 89
imp 3904 89
imp 470 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
+ 590 127
= 3914 1001
+ 1268 1
= 3916 1001
imp 3917 89
all 3918
imp 3919 89
= 247 0
imp 3920 3921
= 2351 1034
imp 3923 89
all 3924
imp 3925 89
= 2356 1165
= 1127 2159
imp 3928 89
all 3929
imp 3930 89
+ 2164 247
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 89
imp 2156 3940
imp 3941 89
imp 3942 89
imp 470 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
* 59 1034
= 3952 17
imp 3953 89
imp 1227 3954
imp 3955 89
imp 3956 89
imp 2392 3957
imp 3958 89
imp 3959 89
imp 3951 3960
imp 3961 89
imp 3962 89
imp 3927 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3926 3977
imp 3978 89
imp 3922 3979
imp 3980 89
+ 1401 1
= 3982 1034
imp 3983 89
all 3984
imp 3985 89
= 553 0
imp 3986 3987
= 2142 1117
imp 3989 89
all 3990
imp 3991 89
= 2147 1128
= 1127 2264
imp 3994 89
all 3995
imp 3996 89
+ 2269 247
= 17 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3997 4003
imp 4004 89
imp 4005 89
imp 2260 4006
imp 4007 89
imp 4008 89
imp 470 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
* 59 1117
= 4018 17
imp 4019 89
imp 1227 4020
imp 4021 89
imp 4022 89
imp 2184 4023
imp 4024 89
imp 4025 89
imp 4017 4026
imp 4027 89
imp 4028 89
imp 3993 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 3992 4043
imp 4044 89
imp 3988 4045
imp 4046 89
+ 1001 247
= 4048 1034
= 1104 1168
imp 4050 89
all 4051
imp 4052 89
+ 1173 590
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 1164 4062
imp 4063 89
imp 4064 89
imp 470 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
* 729 553
= 4074 127
imp 3683 4075
imp 3913 4076
imp 4073 4077
imp 4049 4078
imp 4047 4079
+ 1876 1
= 4081 1117
imp 4082 89
all 4083
imp 4084 89
= 590 0
imp 4085 4086
= 2246 1260
imp 4088 89
all 4089
imp 4090 89
= 2251 1157
= 1127 2464
imp 4093 89
all 4094
imp 4095 89
+ 2469 247
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
imp 4104 89
imp 2461 4105
imp 4106 89
imp 4107 89
imp 470 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
* 59 1260
= 4117 17
imp 4118 89
imp 1227 4119
imp 4120 89
imp 4121 89
imp 2289 4122
imp 4123 89
imp 4124 89
imp 4116 4125
imp 4126 89
imp 4127 89
imp 4092 4128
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
imp 4139 89
all 4140
imp 4141 89
imp 4091 4142
imp 4143 89
imp 4087 4144
imp 4145 89
+ 1034 553
= 4147 1117
+ 1303 1
= 4149 1131
imp 4150 89
all 4151
imp 4152 89
+ 1136 1001
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 1126 4162
imp 4163 89
imp 4164 89
imp 470 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
= 2763 247
imp 2080 4174
imp 1193 4175
imp 4173 4176
imp 4148 4177
imp 4146 4178
all 4179
+ 1166 1
= 4181 1260
imp 4182 89
all 4183
imp 4184 89
= 1001 0
imp 4185 4186
= 2447 1165
imp 4188 89
all 4189
imp 4190 89
= 2452 1119
= 1127 2574
imp 4193 89
all 4194
imp 4195 89
+ 2579 247
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 2571 4205
imp 4206 89
imp 4207 89
imp 470 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
* 59 1165
= 4217 17
imp 4218 89
imp 1227 4219
imp 4220 89
imp 4221 89
imp 2489 4222
imp 4223 89
imp 4224 89
imp 4216 4225
imp 4226 89
imp 4227 89
imp 4192 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4191 4242
imp 4243 89
imp 4187 4244
imp 4245 89
+ 1117 590
= 4247 1260
= 1127 2367
imp 4249 89
all 4250
imp 4251 89
+ 2372 247
= 17 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4260 89
imp 2364 4261
imp 4262 89
imp 4263 89
imp 470 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 2882 1229
imp 1778 4273
imp 4272 4274
imp 4248 4275
imp 4246 4276
all 4277
all 4278
+ 1129 1
= 4280 1165
imp 4281 89
all 4282
imp 4283 89
= 1034 0
imp 4284 4285
= 2557 1128
imp 4287 89
all 4288
imp 4289 89
= 2562 2261
v n21
= 169 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 494
all 4297
all 4298
s 2454
* 4300 5
s 4301
= 1127 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 247
= 17 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 89
imp 4299 4316
imp 4317 89
imp 4318 89
imp 470 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
* 59 1128
= 4328 17
imp 4329 89
imp 1227 4330
imp 4331 89
imp 4332 89
imp 2599 4333
imp 4334 89
imp 4335 89
imp 4327 4336
imp 4337 89
imp 4338 89
imp 4291 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4290 4353
imp 4354 89
imp 4286 4355
imp 4356 89
imp 1227 3953
imp 2392 4358
imp 3951 4359
imp 3927 4360
imp 4357 4361
all 4362
all 4363
all 4364
+ 2365 1
= 4366 1128
imp 4367 89
all 4368
imp 4369 89
imp 4370 1109
+ 1128 1
= 4372 1157
imp 4373 89
all 4374
imp 4375 89
+ 2261 112
= 4377 2149
v n22
= 169 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 494
all 4384
all 4385
s 2564
* 4387 5
s 4388
= 1127 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 247
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4402 89
imp 4386 4403
imp 4404 89
imp 4405 89
imp 470 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
= 246 4302
imp 4415 89
all 4416
imp 4417 89
+ 4307 127
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
imp 4299 4427
imp 4428 89
imp 4429 89
imp 470 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 1233
imp 4439 89
imp 4440 89
imp 4414 4441
imp 4442 89
imp 4443 89
imp 4378 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4376 4458
imp 4459 89
imp 4371 4460
imp 4461 89
imp 2184 1333
imp 4017 4463
imp 3993 4464
imp 4462 4465
all 4466
all 4467
all 4468
all 4469
+ 2157 1
= 4471 553
imp 4472 89
all 4473
imp 4474 89
imp 4475 1109
= 1111 1119
imp 4477 89
all 4478
imp 4479 89
= 1116 2253
v n23
= 169 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 494
all 4487
all 4488
s 4292
* 4490 5
s 4491
= 1127 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 247
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 89
imp 4489 4506
imp 4507 89
imp 4508 89
imp 470 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 1236
imp 4518 89
imp 4519 89
imp 4481 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4480 4534
imp 4535 89
imp 4476 4536
imp 4537 89
= 1258 1157
imp 4116 1334
imp 4539 4540
imp 4538 4541
all 4542
all 4543
all 4544
all 4545
all 4546
spec 1343 1001 2032
spec 4547 590 4548
spec 4470 247 4549
spec 4365 127 4550
spec 4279 112 4551
spec 4180 17 4552
spec 4080 5 4553
mp 3981 4554 2032
mp 3915 4555 2032
mp 3913 4556 2032
mp 1428 4557 2032
mp 3889 4558 2032
subst 3865 3780 112 4559 3861
subst 1980 3780 3777 3864 4560
imp 3920 3987
imp 2392 4023
imp 4563 89
imp 4564 89
imp 3951 4565
imp 4566 89
imp 4567 89
imp 3927 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 3926 4582
imp 4583 89
imp 4562 4584
imp 4585 89
imp 3986 4086
imp 2184 4122
imp 4588 89
imp 4589 89
imp 4017 4590
imp 4591 89
imp 4592 89
imp 3993 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 3992 4607
imp 4608 89
imp 4587 4609
imp 4610 89
* 729 590
= 4612 127
imp 3683 4613
imp 3913 4614
imp 4073 4615
imp 4049 4616
imp 4611 4617
imp 4085 4186
imp 2289 4222
imp 4620 89
imp 4621 89
imp 4116 4622
imp 4623 89
imp 4624 89
imp 4092 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4091 4639
imp 4640 89
imp 4619 4641
imp 4642 89
= 1228 247
imp 2080 4644
imp 1193 4645
imp 4173 4646
imp 4148 4647
imp 4643 4648
all 4649
imp 4185 4285
imp 2489 4333
imp 4652 89
imp 4653 89
imp 4216 4654
imp 4655 89
imp 4656 89
imp 4192 4657
imp 4658 89
imp 4659 89
all 4660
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
imp 4191 4671
imp 4672 89
imp 4651 4673
imp 4674 89
imp 2882 3953
imp 1778 4676
imp 4272 4677
imp 4248 4678
imp 4675 4679
all 4680
all 4681
= 1117 0
imp 4284 4683
* 59 1157
= 4685 17
imp 4686 89
imp 1227 4687
imp 4688 89
imp 4689 89
imp 2599 4690
imp 4691 89
imp 4692 89
imp 4327 4693
imp 4694 89
imp 4695 89
imp 4291 4696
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
imp 4707 89
all 4708
imp 4709 89
imp 4290 4710
imp 4711 89
imp 4684 4712
imp 4713 89
imp 1227 4019
imp 2392 4715
imp 3951 4716
imp 3927 4717
imp 4714 4718
all 4719
all 4720
all 4721
spec 4470 553 4549
spec 4722 127 4723
spec 4682 112 4724
spec 4650 17 4725
spec 4618 5 4726
mp 4586 4727 2032
mp 3915 4728 2032
mp 3913 4729 2032
mp 1428 4730 2032
mp 3889 4731 2032
subst 3779 112 3777 4561 4732
* 5 3807
= 1 3778
* 3788 553
spec 3856 553 3857
* 1 590
= 3778 4738
refl 3776
law 4740
subst 4739 69 3788 3847 4741
subst 3779 4736 4734 4737 4742
subst 4735 3776 4734 4743 4741
* 553 3788
* 590 3790
= 4746 1
* 5 3820
* 590 112
* 17 4749
= 4750 70
= 3771 4738
spec 66 553 2032
spec 4752 17 4753
refl 4748
law 4755
subst 4751 3820 3807 4754 4756
* 5 553
* 4758 17
* 17 590
* 4760 1
* 17 3771
= 4761 4762
spec 3814 553 3815
spec 4763 17 4764
* 553 5
* 4766 17
* 590 17
* 4768 112
= 4769 3822
spec 4752 5 4753
refl 4767
law 4772
subst 4770 4766 4758 4771 4773
= 1 4769
* 4768 1
* 590 70
= 4776 4777
* 1001 5
* 4779 1
* 1001 59
= 4780 4781
all 4782
spec 86 553 2032
spec 4783 5 4784
spec 4778 17 4785
subst 4775 4767 4745 4786 4773
subst 4747 4767 4759 4774 4787
subst 4747 4759 4748 4765 4788
subst 4747 4748 4734 4757 4789
= 3774 3771
* 553 69
refl 4792
law 4793
subst 4791 69 3788 3847 4794
subst 3775 4745 4734 4790 4795
subst 3775 4734 3776 4744 4796
subst 3775 3776 3777 4733 4797
subst 3773 69 193 2032 4798
mp 3758 3770 4799
mp 3755 2032 4800
intro 4801
gen 4802
mp 3695 3754 4803
intro 4804
dne 4805
mp 3692 2032 4806
intro 4807
gen 4808
mp 3690 3691 4809
intro 4810
dne 4811
mp 3688 2032 4812
intro 4813
gen 4814
mp 3685 3686 4815
intro 4816
dne 4817
mp 3687 2032 4818
intro 4819
gen 4820
mp 3685 3686 4821
intro 4822
dne 4823
mp 37 2032 4824
intro 4825
gen 4826
mp 1390 3659 4827
intro 4828
dne 4829
mp 104 2032 4830
intro 4831
= 1127 127
imp 4833 89
all 4834
imp 4835 89
imp 4836 191
= 128 247
imp 4838 89
all 4839
imp 4840 89
= 1549 1001
imp 1608 1353
imp 4843 89
imp 4844 89
imp 2762 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4841 4862
imp 4863 89
imp 4837 4864
imp 4865 89
imp 4866 191
imp 4836 4867
= 2832 17
imp 4869 89
all 4870
imp 4871 89
imp 4872 191
= 25 553
imp 4874 89
all 4875
imp 4876 89
= 1258 1034
= 1127 1168
imp 4879 89
all 4880
imp 4881 89
+ 1173 247
= 17 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4890 89
imp 1164 4891
imp 4892 89
imp 4893 89
imp 470 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 1356
imp 4903 89
imp 4904 89
imp 4878 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4877 4919
imp 4920 89
imp 4873 4921
imp 4922 89
imp 4923 191
imp 4872 4924
all 4925
spec 1381 112 2032
spec 4926 17 4927
spec 4868 1 4928
mp 1386 4929 2032
mp 1507 4930 2032
subst 2896 1 0 4931 3030
spec 4868 5 4928
mp 1386 4933 2032
mp 1482 4934 2032
subst 291 0 1 4932 4935
mp 104 2032 4936
intro 4937
mp 3650 4832 4938
intro 4939
dne 4940
intro 4941
intro 4942
gen 4943
gen 4944
gen 4945
gen 4946
mp 1513 3649 4947
intro 4948
mp 1349 2032 2032
intro 4950
intro 4951
mp 1376 2032 4952
intro 4953
dne 4954
mp 1348 4955 2032
intro 4956
intro 4957
gen 4958
gen 4959
gen 4960
mp 1382 4949 4961
intro 4962
mp 1254 2032 2032
intro 4964
intro 4965
mp 1256 2032 4966
intro 4967
dne 4968
spec 1113 112 2032
mp 1259 4970 2032
intro 4971
mp 1115 4969 4972
= 3780 112
= 3781 127
* 274 590
= 4976 247
* 247 127
* 4978 1001
= 4979 553
* 553 247
* 4981 1034
= 4982 1
= 1 590
= 3916 1131
imp 4985 89
all 4986
imp 4987 89
+ 1136 1034
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
imp 4996 89
imp 1126 4997
imp 4998 89
imp 4999 89
imp 470 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 3982 2367
imp 5009 89
all 5010
imp 5011 89
+ 2372 1117
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 2364 5021
imp 5022 89
imp 5023 89
imp 470 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 269 2367
imp 5033 89
all 5034
imp 5035 89
+ 2372 112
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
imp 5044 89
imp 2364 5045
imp 5046 89
imp 5047 89
imp 470 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
= 590 1
imp 5056 5057
imp 5032 5058
= 269 2159
imp 5060 89
all 5061
imp 5062 89
+ 2164 112
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
imp 2156 5072
imp 5073 89
imp 5074 89
imp 470 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 104
imp 2184 5084
all 5085
spec 711 1117 2032
spec 5086 553 5087
spec 5059 17 5088
mp 5008 5089 2032
mp 1156 5090 2032
refl 553
law 5092
subst 4984 553 17 5091 5093
* 1 247
* 5095 1034
= 5096 112
= 1 553
= 4149 1168
imp 5099 89
all 5100
imp 5101 89
+ 1173 1001
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 1164 5111
imp 5112 89
imp 5113 89
imp 470 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
= 269 1131
imp 5123 89
all 5124
imp 5125 89
+ 1136 112
= 17 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 89
imp 1126 5135
imp 5136 89
imp 5137 89
imp 470 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
= 553 1
imp 5146 5147
imp 5008 5148
imp 5056 104
imp 2392 5150
all 5151
spec 711 1034 2032
spec 5152 247 5153
spec 5149 5 5154
mp 5122 5155 2032
mp 1193 5156 2032
refl 247
law 5158
subst 5098 247 5 5157 5159
* 70 1034
= 5161 112
= 1 247
= 1104 1403
imp 5164 89
all 5165
imp 5166 89
+ 1408 590
= 17 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5167 5173
imp 5174 89
imp 5175 89
imp 1400 5176
imp 5177 89
imp 5178 89
imp 470 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
= 4149 1878
imp 5188 89
all 5189
imp 5190 89
+ 1883 1001
= 17 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5191 5197
imp 5198 89
imp 5199 89
imp 1875 5200
imp 5201 89
imp 5202 89
imp 470 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
= 269 1878
imp 5212 89
all 5213
imp 5214 89
+ 1883 112
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 1875 5224
imp 5225 89
imp 5226 89
imp 470 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 2829
imp 5211 5236
= 269 1168
imp 5238 89
all 5239
imp 5240 89
+ 1173 112
= 17 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5249 89
imp 1164 5250
imp 5251 89
imp 5252 89
imp 470 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 104
imp 1193 5262
all 5263
spec 711 590 2032
spec 5264 127 5265
spec 5237 1 5266
mp 5187 5267 2032
imp 917 494
all 5269
all 5270
* 268 5
s 5272
= 246 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 127
= 17 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
imp 5286 89
imp 5271 5287
imp 5288 89
imp 5289 89
imp 470 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
+ 1034 590
= 1116 5299
+ 1 127
+ 1 1001
= 5301 5302
= 127 1001
imp 5303 5304
+ 1 247
= 5306 13
= 247 5
imp 5307 5308
all 5309
spec 46 112 2032
spec 5310 590 5311
spec 5305 1034 5312
+ 1117 127
= 5314 1
+ 1117 1001
= 1 5316
refl 5299
law 5318
subst 5317 5299 1117 2032 5319
subst 5315 1117 5299 5320 2032
mp 5300 5313 5321
subst 5298 112 590 5322 2032
mp 2882 5268 5323
refl 127
law 5325
subst 5163 127 1 5324 5326
subst 5162 1 127 5327 2032
subst 5097 5 247 5160 5328
subst 4983 17 553 5094 5329
intro 5330
mp 1229 2032 2032
intro 5332
intro 5333
mp 1231 2032 5334
intro 5335
dne 5336
mp 1229 5331 5337
intro 5338
mp 1227 2032 2032
intro 5340
intro 5341
mp 1231 2032 5342
intro 5343
dne 5344
mp 1227 5339 5345
intro 5346
mp 1232 2032 2032
intro 5348
intro 5349
mp 1234 2032 5350
intro 5351
dne 5352
mp 1232 5347 5353
intro 5354
mp 1193 2032 2032
intro 5356
intro 5357
mp 1234 2032 5358
intro 5359
dne 5360
mp 1193 5355 5361
intro 5362
mp 1235 2032 2032
intro 5364
intro 5365
mp 1237 2032 5366
intro 5367
dne 5368
mp 1235 5363 5369
intro 5370
mp 1156 2032 2032
intro 5372
intro 5373
mp 1237 2032 5374
intro 5375
dne 5376
mp 1156 5371 5377
intro 5378
mp 1238 2032 2032
intro 5380
intro 5381
mp 1240 2032 5382
intro 5383
dne 5384
mp 1238 5379 5385
intro 5386
mp 1118 2032 2032
intro 5388
intro 5389
mp 1240 2032 5390
intro 5391
dne 5392
mp 1118 5387 5393
intro 5394
mp 1241 5395 2032
mp 4980 2032 5396
intro 5397
gen 5398
mp 1243 2032 5399
intro 5400
dne 5401
mp 4977 2032 5402
intro 5403
gen 5404
mp 1246 2032 5405
intro 5406
dne 5407
mp 4975 2032 5408
intro 5409
gen 5410
mp 1249 2032 5411
intro 5412
dne 5413
mp 4974 2032 5414
intro 5415
gen 5416
mp 1252 4973 5417
intro 5418
dne 5419
intro 5420
intro 5421
intro 5422
intro 5423
intro 5424
gen 5425
gen 5426
gen 5427
gen 5428
gen 5429
gen 5430
gen 5431
mp 1344 4963 5432
intro 5433
imp 589 89
all 5435
imp 5436 89
imp 1101 5437
all 5438
imp 521 89
all 5440
imp 5441 89
ind 1101
spec 5440 51 2032
mp 728 5444 2032
intro 5445
mp 5442 5443 5446
= 169 1103
imp 5448 89
all 5449
imp 5450 89
imp 5451 494
all 5452
all 5453
s 248
* 5455 5
s 5456
= 269 5457
imp 5458 89
all 5459
imp 5460 89
* 1 5457
+ 5462 112
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5461 5468
imp 5469 89
imp 5470 89
imp 5454 5471
imp 5472 89
imp 5473 89
imp 470 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
spec 5483 58 2032
* 248 112
s 5487
+ 5488 1
= 5489 5457
imp 5490 89
all 5491
imp 5492 89
+ 5462 5487
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 5454 5502
imp 5503 89
imp 5504 89
imp 470 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 624 5513
spec 1097 5 2032
spec 5514 1 5515
mp 680 5516 2032
mp 1095 5486 5517
intro 5518
mp 5485 2032 5519
intro 5520
gen 5521
mp 1100 2032 5522
intro 5523
dne 5524
intro 5525
gen 5526
mp 5439 5447 5527
mp 1102 5434 5528
intro 5529
* 248 127
s 5531
+ 5532 1
= 5533 5457
imp 5534 89
all 5535
imp 5536 89
+ 5462 5531
= 17 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
imp 5545 89
imp 5454 5546
imp 5547 89
imp 5548 89
imp 470 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
= 169 1303
imp 5558 89
all 5559
imp 5560 89
imp 5561 494
all 5562
all 5563
* 554 247
s 5565
+ 5566 1
s 554
* 5568 5
s 5569
= 5567 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 5565
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
imp 5583 89
imp 5564 5584
imp 5585 89
imp 5586 89
imp 470 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
= 7 810
imp 5596 89
all 5597
imp 5598 89
* 1 810
+ 5600 5
= 553 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 405
imp 5561 5609
all 5610
all 5611
imp 5612 89
imp 5583 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
s 1103
* 5621 5
s 5622
= 269 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 112
= 17 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
= 169 1268
imp 5637 89
all 5638
imp 5639 89
imp 932 405
imp 5640 5641
all 5642
all 5643
imp 5644 89
imp 5636 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
* 268 17
= 1034 1003
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 1000 5659
imp 5660 89
imp 5661 405
imp 651 5662
all 5663
all 5664
imp 5665 89
imp 668 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
all 5674
all 5675
spec 1026 5 2032
spec 5676 1 5677
spec 1024 268 5678
spec 5653 5654 5679
imp 5640 494
all 5681
all 5682
* 1103 553
s 5684
+ 5685 1
= 5686 5623
imp 5687 89
all 5688
imp 5689 89
+ 5628 5684
= 17 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 5698 89
imp 5683 5699
imp 5700 89
imp 5701 89
imp 470 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
= 169 1401
imp 5711 89
all 5712
imp 5713 89
imp 5714 494
all 5715
all 5716
* 1303 590
s 5718
+ 5719 1
s 1303
* 5721 5
s 5722
= 5720 5723
imp 5724 89
all 5725
imp 5726 89
* 1 5723
+ 5728 5718
= 17 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5727 5734
imp 5735 89
imp 5736 89
imp 5717 5737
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
= 112 463
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 461 5753
imp 5754 89
= 247 398
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 396 5760
imp 5761 89
= 247 486
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 484 5767
imp 5768 89
imp 5762 5769
imp 5640 5770
all 5771
all 5772
= 112 5691
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5690 5778
imp 5779 89
imp 5780 89
imp 5773 5781
imp 5782 89
imp 5783 89
imp 5755 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
spec 5746 5 2032
spec 5787 1 2032
* 51 112
s 5792
= 455 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 51
= 127 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
= 231 554
imp 5807 89
all 5808
imp 5809 89
= 231 1103
imp 5811 89
all 5812
imp 5813 89
* 51 127
s 5815
= 7 5816
imp 5817 89
all 5818
imp 5819 89
* 1 5816
+ 5821 5
= 247 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5820 5827
imp 5828 89
* 51 17
s 5830
= 7 5831
imp 5832 89
all 5833
imp 5834 89
* 1 5831
+ 5836 5
= 112 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5835 5842
imp 5843 89
imp 5829 5844
imp 5814 5845
spec 5611 0 2032
spec 5846 51 5847
spec 528 247 2032
mp 5810 5848 5849
mp 5806 5850 2032
mp 470 2032 5851
= 5 590
imp 5853 89
* 478 247
s 5855
= 477 5856
imp 5857 89
all 5858
imp 5859 89
* 1 5856
+ 5861 475
= 553 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
+ 478 1
= 5870 1303
imp 5871 89
all 5872
imp 5873 89
s 268
+ 5875 1
= 5876 1268
imp 5877 89
all 5878
imp 5879 89
* 5875 553
s 5881
= 7 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 5
= 590 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
* 5875 127
s 5896
= 7 5897
imp 5898 89
all 5899
imp 5900 89
* 1 5897
+ 5902 5
= 247 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5901 5908
imp 5909 89
imp 5895 5910
imp 5880 5911
imp 1010 5608
imp 5714 5913
all 5914
spec 5915 6 2032
spec 5912 58 5916
= 269 5
imp 5918 89
all 5919
imp 5920 89
= 5876 6
imp 5922 89
all 5923
imp 5924 89
imp 5921 5925
spec 175 6 2032
spec 5926 590 5927
mp 1197 5928 2032
mp 5874 5917 5929
= 269 1034
imp 5931 89
all 5932
imp 5933 89
* 268 553
s 5935
= 7 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 5
= 590 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
+ 5273 1
= 5950 5882
imp 5951 89
all 5952
imp 5953 89
+ 5887 5272
= 590 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5949 5962
imp 5934 5963
* 478 590
s 5965
= 477 5966
imp 5967 89
all 5968
imp 5969 89
* 1 5966
+ 5971 475
= 1001 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5970 5977
imp 5978 89
imp 1010 5979
imp 1299 5980
all 5981
spec 5982 5 2032
spec 5964 1 5983
mp 1197 5984 2032
all 5915
= 169 1876
imp 5987 89
all 5988
imp 5989 89
imp 5990 1044
all 5991
all 5992
= 269 1268
imp 5994 89
all 5995
imp 5996 89
imp 446 5949
imp 5997 5998
imp 5993 5999
= 169 1166
imp 6001 89
all 6002
imp 6003 89
* 168 1034
s 6005
= 7 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 5
= 1117 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
imp 6019 1010
imp 6004 6020
all 6021
all 6022
imp 5608 1010
imp 5714 6024
imp 6023 6025
all 6026
* 168 1117
s 6028
= 7 6029
imp 6030 89
all 6031
imp 6032 89
* 1 6029
+ 6034 5
= 1260 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6033 6040
imp 6041 89
imp 6042 1043
imp 917 6043
all 6044
all 6045
imp 932 1043
imp 1051 6047
imp 6046 6048
all 6049
all 6050
* 168 1260
s 6052
= 7 6053
imp 6054 89
all 6055
imp 6056 89
* 1 6053
+ 6058 5
= 1165 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6057 6064
imp 6065 89
= 1117 925
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 923 6071
imp 6072 89
imp 6066 6073
imp 917 6074
all 6075
all 6076
= 1001 973
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 971 6082
imp 6083 89
imp 6084 6019
imp 1051 6085
imp 6077 6086
all 6087
all 6088
all 6089
* 168 1165
s 6091
= 7 6092
imp 6093 89
all 6094
imp 6095 89
* 1 6092
+ 6097 5
= 1128 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
imp 6105 932
imp 917 6106
all 6107
all 6108
imp 1058 6042
imp 1051 6110
imp 6109 6111
all 6112
all 6113
all 6114
all 6115
= 1157 1036
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 1033 6121
imp 6122 89
imp 6123 932
imp 917 6124
all 6125
all 6126
= 1165 925
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 923 6132
imp 6133 89
imp 1058 6134
imp 1051 6135
imp 6127 6136
all 6137
all 6138
all 6139
all 6140
all 6141
spec 1067 247 2032
spec 6142 127 6143
spec 6116 112 6144
spec 6090 17 6145
spec 6051 1103 6146
spec 6027 5 6147
spec 6000 1 6148
mp 5986 6149 2032
mp 5561 6150 2032
mp 405 6151 2032
mp 5608 5985 6152
mp 5869 5930 6153
intro 6154
= 25 1001
imp 6156 89
all 6157
imp 6158 89
imp 292 5921
imp 121 6160
spec 210 5 2032
spec 6161 590 6162
= 269 6
imp 6164 89
all 6165
imp 6166 89
imp 6167 121
spec 743 5 2032
spec 6168 590 6169
mp 5561 6170 2032
mp 6159 6163 6171
mp 5854 6172 2032
mp 1197 6155 6173
mp 493 2032 6174
intro 6175
* 6 17
s 6177
+ 6178 1
s 6
* 6180 127
s 6181
= 6179 6182
imp 6183 89
all 6184
imp 6185 89
* 1 6182
+ 6187 6177
= 247 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6186 6193
imp 6194 89
subst 2831 5 590 2032 2892
+ 1270 1
s 1268
* 6198 127
s 6199
= 6197 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 1269
= 247 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
* 1303 112
s 6214
= 7 6215
imp 6216 89
all 6217
imp 6218 89
* 1 6215
+ 6220 5
= 127 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6219 6226
imp 6227 89
= 1104 6215
imp 6229 89
all 6230
imp 6231 89
+ 6220 590
= 127 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6232 6238
imp 6239 89
* 1268 127
s 6241
= 4149 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 1001
= 247 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
= 7 6242
imp 6256 89
all 6257
imp 6258 89
+ 6247 5
= 247 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6259 6265
imp 6266 89
imp 6267 5057
imp 6255 6268
* 1401 247
s 6270
= 169 6271
imp 6272 89
all 6273
imp 6274 89
* 1 6271
+ 6276 17
= 553 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6275 6282
imp 6283 89
= 7 6271
imp 6285 89
all 6286
imp 6287 89
+ 6276 5
= 553 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 104
imp 6284 6297
all 6298
= 169 5936
imp 6300 89
all 6301
imp 6302 89
+ 5941 17
= 590 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6303 6309
imp 6310 89
imp 5949 104
imp 6311 6312
all 6313
all 6314
= 1001 427
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 425 6320
imp 6321 89
= 1001 439
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 438 6327
imp 6328 89
imp 6329 104
imp 6322 6330
all 6331
all 6332
all 6333
spec 452 112 2032
spec 6334 17 6335
spec 6315 590 6336
spec 6299 553 6337
spec 6269 1 6338
* 1303 247
s 6340
= 1104 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 590
= 553 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
= 4149 1303
imp 6355 89
all 6356
imp 6357 89
= 3916 1268
imp 6359 89
all 6360
imp 6361 89
* 1268 553
s 6363
= 7 6364
imp 6365 89
all 6366
imp 6367 89
* 1 6364
+ 6369 5
= 590 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6368 6375
imp 6376 89
imp 6377 6267
imp 6362 6378
spec 5915 590 2032
spec 6379 553 6380
spec 92 1103 2032
mp 6358 6381 6382
mp 6354 6383 2032
mp 6240 6339 6384
= 169 850
imp 6386 89
all 6387
imp 6388 89
* 1 850
+ 6390 17
= 247 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
subst 6398 5 590 2032 2032
mp 6228 6385 6399
subst 6213 553 1 6400 2032
subst 6195 590 5 6196 6401
mp 493 2032 6402
intro 6403
mp 5854 6176 6404
intro 6405
dne 6406
intro 6407
intro 6408
gen 6409
gen 6410
mp 5564 2032 6411
mp 5583 6412 2032
intro 6413
mp 5586 5852 6414
intro 6415
mp 5589 5791 6416
intro 6417
mp 5789 5790 6418
intro 6419
intro 6420
mp 5612 2032 2032
intro 6422
intro 6423
mp 5614 2032 6424
intro 6425
dne 6426
mp 5612 6421 6427
intro 6428
mp 5583 2032 2032
intro 6430
intro 6431
mp 5614 2032 6432
intro 6433
dne 6434
mp 5583 6429 6435
intro 6436
mp 5615 6437 2032
mp 5748 2032 6438
intro 6439
gen 6440
mp 5617 2032 6441
intro 6442
dne 6443
mp 5710 2032 6444
intro 6445
gen 6446
mp 5620 5680 6447
intro 6448
dne 6449
intro 6450
mp 668 2032 2032
intro 6452
intro 6453
mp 670 2032 6454
intro 6455
dne 6456
mp 668 6451 6457
intro 6458
mp 654 2032 2032
intro 6460
intro 6461
mp 670 2032 6462
intro 6463
dne 6464
mp 654 6459 6465
intro 6466
mp 671 2032 2032
intro 6468
intro 6469
mp 673 2032 6470
intro 6471
dne 6472
mp 671 6467 6473
intro 6474
mp 470 2032 2032
intro 6476
intro 6477
mp 673 2032 6478
intro 6479
dne 6480
mp 470 6475 6481
intro 6482
mp 674 6483 2032
mp 5595 2032 6484
intro 6485
gen 6486
mp 676 2032 6487
intro 6488
dne 6489
mp 5557 2032 6490
intro 6491
gen 6492
mp 679 2032 6493
intro 6494
dne 6495
intro 6496
gen 6497
gen 6498
mp 1098 5530 6499
intro 6500
* 268 590
s 6502
= 7 6503
imp 6504 89
all 6505
imp 6506 89
* 1 6503
+ 6508 5
= 1001 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6507 6514
imp 6515 89
imp 6516 89
all 6517
imp 1043 89
all 6519
imp 6520 89
= 1117 398
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 396 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
all 6531
spec 551 553 2032
spec 6532 247 6533
spec 6521 5 6534
= 169 6503
imp 6536 89
all 6537
imp 6538 89
+ 6508 17
= 1001 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
* 245 1001
s 6548
= 7 6549
imp 6550 89
all 6551
imp 6552 89
* 1 6549
+ 6554 5
= 1034 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
= 169 813
imp 6563 89
all 6564
imp 6565 89
* 1 813
+ 6567 17
= 553 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
= 7 813
imp 6576 89
all 6577
imp 6578 89
+ 6567 5
= 553 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
* 245 553
s 6588
= 169 6589
imp 6590 89
all 6591
imp 6592 89
* 1 6589
+ 6594 17
= 590 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6593 6600
imp 6601 89
= 7 6589
imp 6603 89
all 6604
imp 6605 89
+ 6594 5
= 590 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 6614 104
imp 6602 6615
* 248 590
s 6617
= 169 6618
imp 6619 89
all 6620
imp 6621 89
* 1 6618
+ 6623 17
= 1001 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6622 6629
imp 6630 89
= 7 6618
imp 6632 89
all 6633
imp 6634 89
+ 6623 5
= 1001 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 104
imp 6631 6644
all 6645
* 268 1001
s 6647
= 169 6648
imp 6649 89
all 6650
imp 6651 89
* 1 6648
+ 6653 17
= 1034 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6652 6659
imp 6660 89
= 7 6648
imp 6662 89
all 6663
imp 6664 89
+ 6653 5
= 1034 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
imp 6673 104
imp 6661 6674
all 6675
all 6676
= 1117 427
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 425 6682
imp 6683 89
= 1117 439
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 438 6689
imp 6690 89
imp 6691 104
imp 6684 6692
all 6693
all 6694
all 6695
spec 452 247 2032
spec 6696 127 6697
spec 6677 17 6698
spec 6646 1 6699
spec 6616 5 6700
= 269 127
imp 6702 89
all 6703
imp 6704 89
= 246 247
imp 6706 89
all 6707
imp 6708 89
imp 6562 6614
imp 6709 6710
imp 651 6020
all 6712
spec 6713 17 2032
spec 6711 1 6714
mp 6705 6715 2032
mp 6516 6716 2032
mp 6587 6701 6717
mp 6575 6718 2032
subst 6562 1 5 6719 2032
mp 6547 2032 6720
intro 6721
gen 6722
mp 6518 6535 6723
intro 6724
dne 6725
intro 6726
intro 6727
intro 6728
gen 6729
gen 6730
gen 6731
gen 6732
gen 6733
gen 6734
gen 6735
mp 1068 6501 6736
intro 6737
imp 797 759
imp 235 6739
all 6740
+ 247 17
+ 6742 1
= 6743 5
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
imp 6750 89
imp 235 6751
imp 6752 89
imp 6753 89
all 6754
+ 1392 1
= 6756 5
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 762 6761
imp 6762 89
imp 6763 89
imp 235 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
spec 772 113 2032
spec 6769 5 6770
imp 1043 405
imp 594 6772
all 6773
all 6774
imp 6775 89
imp 695 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 1010 980
imp 651 6785
all 6786
all 6787
imp 6788 89
all 6789
imp 3601 759
imp 235 6791
all 6792
imp 1043 980
imp 594 6794
all 6795
all 6796
imp 6797 89
all 6798
imp 6799 89
imp 3286 6800
imp 6793 6801
imp 235 6802
imp 6019 980
imp 917 6804
all 6805
all 6806
imp 6807 89
all 6808
imp 6809 89
imp 1752 6810
imp 762 6811
imp 235 6812
all 6813
= 1260 925
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 923 6819
imp 6820 89
imp 6821 980
imp 917 6822
all 6823
all 6824
imp 6825 89
all 6826
imp 6827 89
imp 2355 6828
imp 762 6829
imp 235 6830
all 6831
all 6832
spec 993 127 2032
spec 6833 112 6834
spec 6814 17 6835
spec 6803 1 6836
mp 235 6837 2032
mp 6741 6838 2032
= 1862 6742
imp 6840 89
all 6841
imp 6842 89
= 1111 1392
imp 6844 89
all 6845
imp 6846 89
imp 6760 3286
imp 6847 6848
= 1748 17
imp 6850 89
all 6851
imp 6852 89
imp 108 1752
imp 6853 6854
all 6855
+ 127 5
spec 125 127 2032
spec 6856 6857 6858
spec 6849 1 6859
= 6857 6857
spec 6841 5 2032
refl 6857
law 6863
mp 6861 6862 6864
intro 6865
mp 6843 6860 6866
mp 6747 6867 2032
mp 1866 6839 6868
= 1127 1202
imp 6870 89
all 6871
imp 6872 89
+ 1207 247
= 17 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6880 89
imp 6019 405
imp 1197 6882
all 6883
all 6884
imp 6885 89
imp 6881 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
= 246 5488
imp 6895 89
all 6896
imp 6897 89
* 1 5488
+ 6899 127
= 5 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
= 127 5601
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 5599 6912
imp 6913 89
= 112 5601
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 5599 6919
imp 6920 89
imp 6914 6921
imp 594 6922
all 6923
all 6924
imp 6925 89
imp 6907 6926
imp 6927 89
imp 6928 89
all 6929
imp 3601 845
imp 235 6931
all 6932
= 8 553
imp 6934 89
all 6935
imp 6936 89
imp 6937 903
imp 235 6938
all 6939
* 554 127
s 6941
= 169 6942
imp 6943 89
all 6944
imp 6945 89
* 1 6942
+ 6947 17
= 5 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6946 6953
imp 6954 89
= 247 925
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 923 6960
imp 6961 89
imp 6962 939
imp 1197 6963
all 6964
all 6965
imp 6966 89
imp 6955 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 755 6972
imp 6940 6973
imp 309 6974
imp 755 801
imp 235 6976
all 6977
= 5 6568
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6566 6983
imp 6984 89
= 553 1003
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 1000 6990
imp 6991 89
= 112 1003
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 1000 6997
imp 6998 89
imp 6992 6999
imp 917 7000
all 7001
all 7002
imp 7003 89
imp 6985 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 797 7009
imp 6978 7010
imp 793 7011
all 7012
spec 955 1 2032
spec 954 5 7014
spec 7013 112 7015
spec 6975 17 7016
mp 639 7017 2032
mp 6933 7018 2032
= 6756 17
imp 7020 89
all 7021
imp 7022 89
= 113 1392
imp 7024 89
all 7025
imp 7026 89
= 128 3914
imp 7028 89
all 7029
imp 7030 89
+ 3914 1
= 7032 5
imp 7033 89
all 7034
imp 7035 89
imp 7036 965
imp 7031 7037
imp 108 1866
imp 3097 7039
all 7040
spec 125 17 2032
spec 7041 6742 7042
spec 7038 5 7043
+ 17 247
= 7045 6742
spec 7025 247 2032
= 113 3582
spec 15 17 2032
spec 7048 247 7049
mp 7046 7047 7050
intro 7051
mp 7027 7044 7052
mp 7023 7053 2032
mp 117 7019 7054
= 2832 1559
imp 7056 89
all 7057
imp 7058 89
+ 1564 553
= 17 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7059 7065
imp 7066 89
imp 6042 405
imp 1554 7068
all 7069
all 7070
imp 7071 89
imp 7067 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
spec 7078 1 2032
imp 1043 6921
imp 594 7082
all 7083
all 7084
imp 7085 89
imp 6907 7086
imp 7087 89
spec 6889 17 2032
mp 6907 2032 2032
= 269 1001
imp 7091 89
all 7092
imp 7093 89
= 247 5942
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 5940 7099
imp 7100 89
= 127 5942
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 5940 7106
imp 7107 89
imp 7101 7108
imp 7094 7109
= 247 1003
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 1000 7115
imp 7116 89
imp 6992 7117
imp 1554 7118
all 7119
spec 7120 5 2032
spec 7110 1 7121
mp 594 7122 2032
* 268 1034
s 7124
= 7 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 5
= 1117 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
imp 7138 7101
imp 7094 7139
imp 6042 6992
imp 1554 7141
all 7142
spec 7143 5 2032
spec 7140 1 7144
mp 594 7145 2032
mp 1043 7146 2032
mp 6914 7123 7147
intro 7148
intro 7149
gen 7150
gen 7151
mp 7085 7090 7152
intro 7153
mp 7088 7089 7154
intro 7155
mp 6891 7081 7156
intro 7157
intro 7158
mp 6925 2032 2032
intro 7160
intro 7161
mp 6927 2032 7162
intro 7163
dne 7164
mp 6925 7159 7165
intro 7166
intro 7090
intro 7168
mp 6927 2032 7169
intro 7170
dne 7171
mp 6907 7167 7172
intro 7173
mp 6928 7174 2032
mp 7080 2032 7175
intro 7176
gen 7177
mp 6930 7055 7178
intro 7179
dne 7180
mp 6894 2032 7181
intro 7182
gen 7183
mp 6790 6869 7184
intro 7185
dne 7186
intro 7187
mp 6747 2032 2032
intro 7189
intro 7190
mp 6749 2032 7191
intro 7192
dne 7193
mp 6747 7188 7194
intro 7195
mp 6741 2032 2032
intro 7197
intro 7198
mp 6749 2032 7199
intro 7200
dne 7201
mp 6741 7196 7202
intro 7203
mp 6750 2032 2032
intro 7205
intro 7206
mp 6752 2032 7207
intro 7208
dne 7209
mp 6750 7204 7210
intro 7211
mp 235 2032 2032
intro 7213
intro 7214
mp 6752 2032 7215
intro 7216
dne 7217
mp 235 7212 7218
intro 7219
mp 6753 7220 2032
mp 6784 2032 7221
intro 7222
gen 7223
mp 6755 6771 7224
intro 7225
dne 7226
gen 7227
gen 7228
gen 7229
gen 7230
mp 1027 6738 7231
intro 7232
imp 1010 6921
imp 3455 7234
all 7235
all 7236
imp 7237 89
all 7238
imp 7239 89
imp 755 7240
all 7241
= 25 17
imp 7243 89
all 7244
imp 7245 89
spec 7241 5 2032
spec 92 5 2032
mp 7246 7247 7248
intro 7249
= 169 245
imp 7251 89
all 7252
imp 7253 89
imp 7254 7234
all 7255
all 7256
imp 7257 89
all 7258
imp 7259 89
imp 349 7260
imp 7241 7261
all 7262
= 2 17
imp 7264 89
all 7265
imp 7266 89
imp 474 981
all 7268
all 7269
imp 7270 89
all 7271
imp 7272 89
imp 7267 7273
ind 7241
= 0 398
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 396 7280
imp 7281 89
imp 5608 7282
imp 474 7283
all 7284
all 7285
spec 7271 0 2032
= 169 17
imp 7288 89
all 7289
imp 7290 89
spec 181 5 2032
= 269 0
imp 7293 89
all 7294
imp 7295 89
imp 97 5921
imp 7296 7297
= 246 17
imp 7299 89
all 7300
imp 7301 89
= 246 5
imp 7303 89
all 7304
imp 7305 89
imp 108 7306
imp 7302 7307
all 7308
spec 125 6 2032
spec 7309 0 7310
spec 7298 5 7311
mp 474 7312 2032
spec 97 5 2032
mp 7267 7313 7314
mp 7291 7292 7315
intro 7316
dne 7317
intro 7318
intro 7319
gen 7320
gen 7321
mp 7286 7287 7322
intro 7323
intro 7324
mp 7274 7275 7325
mp 755 2032 2032
= 169 248
imp 7328 89
all 7329
imp 7330 89
imp 1043 939
imp 7331 7332
all 7333
all 7334
imp 7335 89
all 7336
imp 7337 89
imp 5949 89
all 7339
imp 1010 89
all 7341
imp 7342 89
= 1034 398
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 396 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
all 7353
spec 551 247 2032
spec 7354 127 7355
spec 7343 5 7356
imp 6019 6999
imp 558 7358
all 7359
all 7360
imp 7361 89
all 7362
imp 7363 89
* 245 247
s 7365
= 169 7366
imp 7367 89
all 7368
imp 7369 89
* 1 7366
+ 7371 17
= 5 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7370 7377
imp 7378 89
imp 7117 6999
imp 651 7380
all 7381
all 7382
imp 7383 89
imp 7379 7384
imp 7385 89
imp 7386 89
all 7387
= 231 247
imp 7389 89
all 7390
imp 7391 89
= 59 553
imp 7393 89
all 7394
imp 7395 89
imp 3601 7396
imp 235 7397
all 7398
* 248 553
s 7400
= 169 7401
imp 7402 89
all 7403
imp 7404 89
* 1 7401
+ 7406 17
= 5 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7405 7412
imp 7413 89
= 553 1036
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 1033 7419
imp 7420 89
= 112 1036
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 1033 7426
imp 7427 89
imp 7421 7428
imp 594 7429
all 7430
all 7431
imp 7432 89
imp 7414 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 3601 7438
imp 7399 7439
imp 7392 7440
= 231 553
imp 7442 89
all 7443
imp 7444 89
= 59 590
imp 7446 89
all 7447
imp 7448 89
imp 755 7449
imp 235 7450
all 7451
= 5 6540
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 6539 7457
imp 7458 89
= 590 6012
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 6010 7464
imp 7465 89
= 112 6012
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 6010 7471
imp 7472 89
imp 7466 7473
imp 917 7474
all 7475
all 7476
imp 7477 89
imp 7459 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 6937 7483
imp 7452 7484
imp 7445 7485
all 7486
= 1001 925
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 923 7492
imp 7493 89
imp 7494 939
imp 917 7495
all 7496
all 7497
imp 7498 89
imp 913 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 755 7504
imp 906 7505
imp 309 7506
all 7507
all 7508
spec 955 5 2032
spec 7509 112 7510
spec 7487 17 7511
spec 7441 1 7512
mp 793 7513 2032
= 8 590
imp 7515 89
all 7516
imp 7517 89
imp 7518 7396
imp 235 7519
spec 7520 1 2032
mp 235 7521 2032
= 128 553
imp 7523 89
all 7524
imp 7525 89
= 25 247
imp 7527 89
all 7528
imp 7529 89
imp 1866 108
imp 7530 7531
spec 125 1 2032
spec 124 112 7533
spec 7532 247 7534
mp 797 7535 2032
mp 7526 7536 2032
mp 6937 7522 7537
intro 7538
intro 7539
gen 7540
mp 804 7514 7541
= 1748 127
imp 7543 89
all 7544
imp 7545 89
imp 2355 108
imp 6159 7547
spec 124 553 7533
spec 7548 112 7549
* 245 590
s 7551
= 7 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 5
= 1001 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
= 8 1001
imp 7566 89
all 7567
imp 7568 89
imp 7565 7569
= 8 1034
imp 7571 89
all 7572
imp 7573 89
imp 1043 7574
all 7575
= 8 1117
imp 7577 89
all 7578
imp 7579 89
imp 6528 7580
all 7581
all 7582
spec 960 553 2032
spec 7583 247 7584
spec 7576 17 7585
spec 7570 1 7586
mp 5949 7587 2032
mp 7518 7550 7588
mp 7546 7589 2032
mp 797 7542 7590
imp 6042 7428
imp 5451 7592
all 7593
all 7594
imp 7595 89
all 7596
imp 7597 89
spec 7596 1 2032
= 5 247
imp 7600 89
= 269 590
imp 7602 89
all 7603
imp 7604 89
= 553 6666
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 6665 7610
imp 7611 89
= 127 6666
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 6665 7617
imp 7618 89
imp 7612 7619
imp 7605 7620
= 247 6012
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 6010 7626
imp 7627 89
imp 7466 7628
imp 1197 7629
all 7630
spec 7631 5 2032
spec 7621 1 7632
mp 651 7633 2032
* 268 1117
s 7635
= 7 7636
imp 7637 89
all 7638
imp 7639 89
* 1 7636
+ 7641 5
= 1260 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7640 7647
imp 7648 89
imp 7649 7612
imp 7605 7650
imp 6066 7466
imp 1197 7652
all 7653
spec 7654 5 2032
spec 7651 1 7655
mp 651 7656 2032
mp 6019 7657 2032
mp 7117 7634 7658
intro 7659
spec 6161 247 6162
spec 6168 247 6169
mp 558 7662 2032
mp 4877 7661 7663
mp 7601 7664 2032
mp 651 7660 7665
mp 6999 2032 7666
intro 7667
* 6 1001
s 7669
= 169 7670
imp 7671 89
all 7672
imp 7673 89
* 1 7670
+ 7675 17
= 127 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7674 7681
imp 7682 89
subst 2831 5 247 2032 2892
* 554 1034
s 7685
= 7 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 5
= 1117 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
* 1103 1001
s 7700
= 7 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 5
= 127 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
= 246 7686
imp 7715 89
all 7716
imp 7717 89
+ 7691 127
= 1117 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
* 1103 1117
s 7727
= 1127 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 247
= 1260 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
= 7 7728
imp 7742 89
all 7743
imp 7744 89
+ 7733 5
= 1260 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7745 7751
imp 7752 89
imp 7753 1980
imp 7741 7754
* 1303 1260
s 7756
= 169 7757
imp 7758 89
all 7759
imp 7760 89
* 1 7757
+ 7762 17
= 1165 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7761 7768
imp 7769 89
= 7 7757
imp 7771 89
all 7772
imp 7773 89
+ 7762 5
= 1165 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7774 7780
imp 7781 89
imp 7782 104
imp 7770 7783
all 7784
* 268 1165
s 7786
= 169 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 17
= 1128 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
= 7 7787
imp 7801 89
all 7802
imp 7803 89
+ 7792 5
= 1128 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 104
imp 7800 7813
all 7814
all 7815
= 1157 427
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 425 7821
imp 7822 89
= 1157 439
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 438 7828
imp 7829 89
imp 7830 104
imp 7823 7831
all 7832
all 7833
all 7834
spec 452 1034 2032
spec 7835 1001 7836
spec 7816 247 7837
spec 7785 112 7838
spec 7755 1 7839
mp 7726 7840 2032
mp 7699 7841 2032
subst 7714 112 1 7842 2032
intro 7843
* 6 1117
s 7845
= 169 7846
imp 7847 89
all 7848
imp 7849 89
* 1 7846
+ 7851 17
= 1260 7852
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 7850 7857
imp 7858 89
subst 5098 247 5 7684 5159
subst 7859 5 247 7860 2032
mp 7699 7844 7861
subst 7683 247 5 7684 7862
mp 6999 2032 7863
intro 7864
mp 7601 7668 7865
intro 7866
dne 7867
intro 7868
intro 7869
gen 7870
gen 7871
mp 7361 7599 7872
intro 7873
intro 7874
mp 7383 2032 2032
intro 7876
intro 7877
mp 7385 2032 7878
intro 7879
dne 7880
mp 7383 7875 7881
intro 7882
mp 7379 2032 2032
intro 7884
intro 7885
mp 7385 2032 7886
intro 7887
dne 7888
mp 7379 7883 7889
intro 7890
mp 7386 7891 2032
mp 7598 2032 7892
intro 7893
gen 7894
mp 7388 7591 7895
intro 7896
dne 7897
mp 7364 2032 7898
intro 7899
gen 7900
mp 7340 7357 7901
intro 7902
dne 7903
mp 7338 2032 7904
intro 7905
gen 7906
mp 7239 7327 7907
intro 7908
dne 7909
intro 7910
= 25 168
imp 7912 89
all 7913
imp 7914 89
imp 186 108
imp 7915 7916
spec 124 193 7533
spec 7917 17 7918
spec 102 1 2032
mp 102 7919 7920
mp 349 7921 2032
mp 755 7911 7922
intro 7923
intro 7924
gen 7925
mp 7263 7326 7926
mp 7242 7250 7927
intro 7928
intro 7929
intro 7930
gen 7931
gen 7932
gen 7933
gen 7934
mp 994 7233 7935
intro 7936
mp 402 2032 2032
intro 7938
intro 7939
mp 404 2032 7940
intro 7941
dne 7942
+ 5 397
= 7944 127
spec 7528 397 2032
* 5 421
+ 17 7947
= 7948 1
subst 5163 127 398 2032 5326
= 25 42
spec 15 5 2032
spec 7951 397 7952
subst 7949 398 127 7950 7953
mp 7945 7946 7954
intro 7955
mp 7530 2032 7956
intro 7957
gen 7958
mp 401 7943 7959
intro 7960
dne 7961
intro 7962
gen 7963
gen 7964
gen 7965
gen 7966
mp 961 7937 7967
intro 7968
* 6 247
s 7970
* 7971 1
* 7366 17
s 7973
= 7972 7974
imp 7975 89
all 7976
imp 7977 89
imp 313 7978
all 7979
imp 7980 89
all 7981
imp 204 801
imp 235 7983
all 7984
* 6 553
s 7986
* 7987 1
* 5936 17
s 7989
= 7988 7990
imp 7991 89
all 7992
imp 7993 89
imp 349 7994
all 7995
imp 7996 89
all 7997
imp 7998 89
imp 7985 7999
imp 793 8000
spec 865 17 2032
spec 8001 5 8002
mp 309 8003 2032
mp 906 8004 2032
= 269 7366
imp 8006 89
all 8007
imp 8008 89
+ 7371 112
= 5 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8009 8015
imp 8016 89
imp 1010 6999
imp 651 8018
all 8019
all 8020
imp 8021 89
imp 8017 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
* 421 5
s 8028
* 420 247
+ 8030 17
* 8029 8031
+ 247 8032
= 8033 427
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 425 8038
imp 8039 89
* 7401 112
s 8041
* 7400 590
+ 8043 127
* 8042 8044
+ 590 8045
= 8046 925
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 923 8051
imp 8052 89
imp 932 8053
imp 917 8054
all 8055
all 8056
imp 8057 89
imp 8040 8058
imp 8059 89
s 406
* 391 127
+ 8062 5
* 8061 8063
+ 127 8064
spec 8025 8065 2032
= 25 420
imp 8067 89
all 8068
imp 8069 89
imp 121 6167
spec 175 5 2032
spec 8071 391 8072
= 128 420
imp 8074 89
all 8075
imp 8076 89
= 25 127
imp 8078 89
all 8079
imp 8080 89
= 113 247
imp 8082 89
all 8083
imp 8084 89
imp 1866 121
imp 8085 8086
imp 108 965
imp 3460 8088
all 8089
spec 125 5 2032
spec 8090 112 8091
spec 8087 391 8092
mp 8081 8093 2032
+ 5815 1
= 8095 420
imp 8096 89
all 8097
imp 8098 89
= 128 5815
imp 8100 89
all 8101
imp 8102 89
* 51 247
= 1862 8104
imp 8105 89
all 8106
imp 8107 89
+ 8104 1
= 8109 5
imp 8110 89
all 8111
imp 8112 89
imp 8113 1866
imp 8108 8114
= 1111 17
imp 8116 89
all 8117
imp 8118 89
imp 108 3286
imp 8119 8120
all 8121
spec 125 112 2032
spec 8122 5792 8123
spec 8115 391 8124
= 112 5792
imp 1980 1866
spec 110 112 2032
spec 8127 5792 8128
= 1 5815
spec 56 112 2032
refl 5792
law 8132
subst 8130 5792 112 8131 8133
mp 8126 8129 8134
mp 8103 8125 8135
= 128 127
imp 8137 89
all 8138
imp 8139 89
= 231 268
imp 8141 89
all 8142
imp 8143 89
= 231 245
imp 8145 89
all 8146
imp 8147 89
= 8109 253
imp 8149 89
all 8150
imp 8151 89
imp 1866 8152
imp 8148 8153
= 231 248
imp 8155 89
all 8156
imp 8157 89
+ 5830 1
= 8159 598
imp 8160 89
all 8161
imp 8162 89
imp 108 8163
imp 8158 8164
all 8165
= 8159 148
imp 8167 89
all 8168
imp 8169 89
imp 108 8170
imp 309 8171
all 8172
all 8173
spec 157 51 2032
spec 8174 168 8175
spec 8166 112 8176
spec 8154 112 8177
spec 528 17 2032
mp 8144 8178 8179
spec 92 112 2032
mp 8140 8180 8181
mp 8099 8136 8182
mp 8077 8094 8183
mp 8070 8073 8184
mp 425 2032 8185
* 1 8063
+ 8187 127
* 8188 392
+ 8189 5
= 8065 8190
spec 8035 8188 2032
s 880
* 8193 8031
+ 247 8194
* 1 8031
+ 8196 247
* 8197 421
+ 8198 17
= 8195 8199
* 7366 1
s 8201
* 7365 553
+ 8203 5
* 8202 8204
+ 553 8205
* 1 8204
+ 8207 553
* 8208 7366
+ 8209 5
= 8206 8210
all 8211
* 7401 1
s 8213
* 7400 17
+ 8215 5
* 8214 8216
+ 17 8217
* 1 8216
+ 8219 17
* 8220 7401
+ 8221 5
= 8218 8222
all 8223
all 8224
spec 878 391 2032
spec 8225 127 8226
spec 8212 5 8227
spec 8200 1 8228
mp 8191 8192 8229
intro 8230
mp 8037 8186 8231
intro 8232
mp 8040 2032 8233
* 919 1
= 8235 8045
imp 8236 89
all 8237
imp 8238 89
* 6503 1
= 8240 5
imp 8241 89
all 8242
imp 8243 89
+ 1001 5
= 8245 6540
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 6539 8250
imp 8251 89
imp 8244 8252
imp 6547 8253
+ 8203 112
* 7974 8255
= 169 6549
imp 8257 89
all 8258
imp 8259 89
+ 6554 17
= 1034 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8260 8266
imp 8267 89
* 6549 1
= 8269 5
imp 8270 89
all 8271
imp 8272 89
+ 1034 5
= 8274 8261
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8260 8279
imp 8280 89
imp 8273 8281
imp 8268 8282
all 8283
= 169 7125
imp 8285 89
all 8286
imp 8287 89
+ 7130 17
= 1117 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8288 8294
imp 8295 89
* 7125 1
= 8297 5
imp 8298 89
all 8299
imp 8300 89
+ 1117 5
= 8302 8289
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8288 8307
imp 8308 89
imp 8301 8309
imp 8296 8310
all 8311
all 8312
= 1260 427
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 425 8318
imp 8319 89
+ 1260 5
= 8321 427
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 425 8326
imp 8327 89
imp 884 8328
imp 8320 8329
all 8330
all 8331
all 8332
spec 898 553 2032
spec 8333 247 8334
spec 8313 5 8335
spec 8284 1 8336
spec 8254 8256 8337
mp 932 8338 2032
= 8235 8042
imp 8340 89
all 8341
imp 8342 89
* 554 590
s 8344
* 8345 127
s 8346
= 8240 8347
imp 8348 89
all 8349
imp 8350 89
* 8347 5
= 8240 8352
imp 8353 89
all 8354
imp 8355 89
imp 8351 8356
= 8269 17
imp 8358 89
all 8359
imp 8360 89
= 8269 69
imp 8362 89
all 8363
imp 8364 89
imp 8361 8365
all 8366
spec 740 7971 2032
spec 8367 7974 8368
spec 8357 8255 8369
* 6 590
s 8371
* 8372 1
= 8373 8347
imp 8374 89
all 8375
imp 8376 89
imp 3281 8377
spec 8378 5 2032
mp 917 8379 2032
mp 8343 8370 8380
mp 8239 8339 8381
intro 8382
intro 8383
gen 8384
gen 8385
mp 8057 8234 8386
intro 8387
mp 8060 8066 8388
intro 8389
mp 8027 2032 8390
intro 8391
gen 8392
mp 7982 8005 8393
intro 8394
dne 8395
intro 8396
intro 8397
intro 8398
gen 8399
gen 8400
gen 8401
gen 8402
mp 956 7969 8403
intro 8404
mp 425 2032 2032
intro 8406
intro 8407
mp 433 2032 8408
intro 8409
dne 8410
mp 425 2032 8411
mp 431 2032 2032
intro 8413
intro 8414
mp 433 2032 8415
intro 8416
dne 8417
+ 553 17
= 8419 8010
imp 8420 89
all 8421
imp 8422 89
= 8201 17
imp 8424 89
all 8425
+ 7406 127
= 1549 8427
imp 8428 89
all 8429
imp 8430 89
* 8 7366
+ 8432 112
= 8419 8433
spec 8429 8 2032
* 18 7401
+ 8436 127
= 3582 8437
* 5 7366
+ 8439 112
subst 4984 553 8440 2032 5093
* 17 7401
+ 8442 127
+ 8443 1
= 8444 8437
* 7401 5
= 1 8446
refl 8201
law 8448
subst 8447 8201 17 2032 8449
subst 2088 17 8201 8450 2804
+ 8443 8446
= 8452 1
* 127 247
* 1 8454
* 5 8454
+ 3805 112
+ 8456 8457
+ 5 8458
+ 5095 8459
+ 8455 8460
+ 1 8461
= 1 8437
= 8437 1
+ 8456 3805
+ 5 8465
+ 5095 8466
+ 8455 8467
+ 1 8468
+ 8469 112
* 247 553
* 5 8471
* 17 8471
+ 8473 3807
+ 17 8474
+ 4758 8475
+ 8472 8476
+ 5 8477
+ 8478 127
= 8479 1
+ 8468 112
+ 1 8481
+ 8477 127
+ 5 8483
= 8484 8
= 8483 1
+ 8467 112
+ 8455 8487
+ 8476 127
+ 8472 8489
+ 8472 1
= 8490 8491
= 8489 1
+ 8466 112
+ 5095 8494
+ 8475 127
+ 4758 8496
+ 4758 1
= 8497 8498
= 8496 1
+ 8465 112
+ 5 8501
+ 8474 127
+ 17 8503
= 8504 25
+ 8474 1
+ 3807 1
+ 8473 8507
= 8506 8508
* 553 590
* 112 8510
+ 8511 5
+ 8512 1
+ 8511 8
= 8513 8514
all 8515
spec 23 8456 2032
spec 8516 3805 8517
spec 8509 112 8518
refl 8502
law 8520
subst 8505 8501 8458 8519 8521
+ 8475 1
+ 17 8506
= 8523 8524
+ 112 8
= 159 8526
all 8527
spec 23 5 2032
spec 8528 8465 8529
spec 8525 112 8530
subst 8500 8502 8459 8522 8531
refl 8495
law 8533
subst 8499 8494 8459 8532 8534
+ 8476 1
+ 4758 8523
= 8536 8537
+ 4760 5
+ 8539 1
+ 4760 8
= 8540 8541
all 8542
spec 23 5095 2032
spec 8543 8466 8544
spec 8538 112 8545
subst 8493 8495 8460 8535 8546
refl 8488
law 8548
subst 8492 8487 8460 8547 8549
+ 8477 1
+ 8472 8536
= 8551 8552
* 17 8510
+ 8554 5
+ 8555 1
+ 8554 8
= 8556 8557
all 8558
spec 23 8455 2032
spec 8559 8467 8560
spec 8553 112 8561
subst 8486 8488 8461 8550 8562
refl 8482
law 8564
subst 8485 8481 8461 8563 8565
+ 8478 1
+ 5 8551
= 8567 8568
spec 23 1 2032
spec 22 8468 8570
spec 8569 112 8571
subst 8480 8482 8462 8566 8572
= 8437 5301
= 8436 1
+ 8454 247
+ 51 8576
* 13 8577
+ 5 17
+ 8471 553
+ 51 8580
* 8579 8581
= 8582 1
+ 8455 5095
+ 1 8584
+ 8585 8466
+ 8472 4758
+ 5 8587
+ 8588 8475
= 8589 1
+ 8584 8466
+ 1 8591
+ 8587 8475
+ 5 8593
= 8594 8
+ 8587 1
+ 8472 8498
= 8596 8597
spec 8559 5095 8560
spec 8598 8466 8599
refl 8592
law 8601
subst 8595 8591 8468 8600 8602
+ 8588 1
+ 5 8596
= 8604 8605
spec 22 8584 8570
spec 8606 8466 8607
subst 8590 8592 8469 8603 8608
* 1 8577
* 5 8577
+ 8610 8611
* 5 8581
* 17 8581
+ 8613 8614
= 8615 1
+ 8585 8611
+ 8588 8614
= 8618 8604
= 8614 1
* 5 51
* 5 8576
+ 8621 8622
* 17 51
* 17 8580
+ 8624 8625
= 8626 1
+ 5 8622
+ 17 8625
= 8629 25
+ 8471 1
* 17 8631
+ 8473 70
= 8632 8633
* 112 8
+ 148 729
= 8635 8636
all 8637
spec 74 5 2032
spec 8638 8454 8639
spec 8634 247 8640
refl 8628
law 8642
subst 8630 8622 8465 8641 8643
+ 1 8625
= 8626 8645
spec 53 5 2032
refl 8623
law 8648
subst 8646 8621 5 8647 8649
subst 8627 8628 8466 8644 8650
* 17 231
+ 8624 70
= 8652 8653
spec 8638 51 8639
spec 8654 8576 8655
subst 8620 8623 8466 8651 8656
refl 8617
law 8658
subst 8619 8611 8466 8657 8659
+ 1 8614
= 8615 8661
= 8613 1
* 1 8576
+ 52 8664
* 5 8580
+ 8621 8666
= 8667 1
+ 1 8664
+ 5 8666
= 8670 8
* 5 8631
+ 8472 59
= 8672 8673
spec 74 1 2032
spec 73 8454 8675
spec 8674 247 8676
refl 8669
law 8678
subst 8671 8664 8584 8677 8679
+ 1 8666
= 8667 8681
spec 53 1 2032
refl 8665
law 8684
subst 8682 52 1 8683 8685
subst 8668 8669 8585 8680 8686
* 5 231
+ 8621 59
= 8688 8689
spec 73 51 8675
spec 8690 8576 8691
subst 8663 8665 8585 8687 8692
refl 8612
law 8694
subst 8662 8610 8585 8693 8695
subst 8616 8617 8586 8660 8696
* 8579 1
+ 59 70
= 8698 8699
spec 80 1 2032
spec 79 5 8701
spec 8700 8577 8702
subst 8583 8612 8586 8697 8703
subst 8583 8586 8469 8609 8704
* 13 7366
* 8579 7401
= 8707 8698
= 7401 1
+ 8576 51
+ 8580 51
= 8711 1
+ 51 247
+ 8454 8713
+ 8471 231
+ 51 8631
= 8715 8716
+ 8510 8
+ 8510 1
+ 5 8719
= 8718 8720
all 8721
spec 34 8454 2032
spec 8722 51 8723
spec 8717 247 8724
+ 247 51
+ 8454 8726
+ 553 51
+ 8471 8728
= 8729 8631
+ 1 553
= 1111 8731
spec 15 247 2032
spec 8732 51 8733
refl 8727
law 8735
subst 8730 8726 8713 8734 8736
+ 8580 1
+ 8471 1111
= 8738 8739
+ 8510 5
+ 8741 1
= 8742 8718
all 8743
spec 23 8454 2032
spec 8744 247 8745
spec 8740 51 8746
subst 8712 8727 8714 8737 8747
subst 8712 8714 8577 8725 8748
s 8576
= 1 8711
+ 8576 0
s 8752
+ 8580 0
s 8754
= 8755 193
add0 8576
law 8757
refl 8753
law 8759
subst 8756 8752 8576 8758 8760
addS 8576 0
law 8762
subst 8712 8753 8750 8761 8763
refl 8710
law 8765
subst 8751 8710 8750 8764 8766
= 7401 193
= 7400 1
* 2717 247
* 8713 553
= 8771 1
+ 247 8454
spec 8732 8454 8733
+ 8104 8454
* 51 553
+ 8776 8471
+ 1 8471
= 8777 8778
spec 56 247 2032
refl 8775
law 8781
subst 8779 8104 247 8780 8782
* 8713 1
* 247 1
+ 55 8785
= 8784 8786
* 3505 1
+ 55 59
= 8788 8789
all 8790
spec 80 51 2032
spec 8791 127 8792
spec 8787 247 8793
subst 8772 8775 8773 8783 8794
subst 8772 8773 8576 8774 8795
= 7400 3798
= 248 1
+ 127 51
= 1862 5306
spec 15 127 2032
spec 8800 51 8801
= 1 8726
= 8726 1
+ 127 0
s 8805
+ 247 0
s 8807
= 8808 193
add0 127
law 8810
refl 8806
law 8812
subst 8809 8805 127 8811 8813
addS 127 0
law 8815
subst 8804 8806 245 8814 8816
refl 8799
law 8818
subst 8803 8799 245 8817 8819
subst 8798 8799 2717 8802 8820
refl 7365
law 8822
subst 8797 245 2717 8821 8823
subst 8769 8770 8576 8796 8824
refl 7366
law 8826
subst 8768 7365 8576 8825 8827
subst 8709 8750 8710 8767 8828
subst 8709 8710 8577 8749 8829
refl 8706
law 8831
subst 8708 7366 8577 8830 8832
= 8436 7406
spec 7951 1 7952
refl 8432
law 8836
subst 8834 8 13 8835 8837
subst 8575 8706 8578 8833 8838
subst 8575 8578 8469 8705 8839
refl 8433
law 8841
subst 8574 8432 8469 8840 8842
subst 8464 8470 8462 8573 8843
subst 8463 8433 8462 8844 8842
+ 8459 8585
+ 3807 127
+ 8473 8847
+ 17 8848
+ 8849 8588
= 8850 1
+ 5095 8458
+ 8455 8852
+ 1 8853
+ 5 8854
+ 4758 8848
+ 8472 8856
+ 5 8857
+ 17 8858
= 8859 1
+ 5 8853
+ 1 8861
+ 17 8857
+ 5 8863
= 8864 8
= 8863 1
+ 5 8852
+ 8455 8867
+ 17 8856
+ 8472 8869
= 8870 8491
+ 17 8498
+ 4758 25
= 8872 8873
+ 5 113
= 8526 8875
all 8876
spec 34 5 2032
spec 8877 5095 8878
spec 8874 8458 8879
refl 8868
law 8881
subst 8871 8867 8460 8880 8882
+ 17 8491
+ 8472 25
= 8884 8885
spec 8877 8455 8878
spec 8886 8852 8887
subst 8866 8868 8461 8883 8888
refl 8862
law 8890
subst 8865 8861 8461 8889 8891
spec 8877 1 8878
spec 32 8853 8893
subst 8860 8862 8462 8892 8894
+ 8458 8585
+ 5 8896
+ 8848 8588
+ 17 8898
= 8899 25
= 8898 1
+ 5095 8457
+ 8455 8902
+ 1 8903
+ 8456 8904
+ 4758 8847
+ 8472 8906
+ 5 8907
+ 8473 8908
= 8909 1
+ 8456 8903
+ 1 8911
+ 8473 8907
+ 5 8913
= 8914 8
= 8913 1
+ 8456 8902
+ 8455 8917
+ 8473 8906
+ 8472 8919
= 8920 8491
+ 8473 8498
+ 8473 1
+ 4758 8923
= 8922 8924
+ 8511 1
+ 5 8926
= 8514 8927
all 8928
spec 34 8456 2032
spec 8929 5095 8930
spec 8925 8457 8931
refl 8918
law 8933
subst 8921 8917 8852 8932 8934
+ 8473 8491
+ 8472 8923
= 8936 8937
spec 8929 8455 8930
spec 8938 8902 8939
subst 8916 8918 8853 8935 8940
refl 8912
law 8942
subst 8915 8911 8853 8941 8943
+ 8473 8
+ 5 8923
= 8945 8946
spec 8929 1 8930
spec 8947 8903 8948
subst 8910 8912 8854 8944 8949
+ 8457 8585
+ 8456 8951
+ 8847 8588
+ 8473 8953
= 8954 8923
= 8953 1
+ 5095 112
+ 8455 8957
+ 1 8958
+ 3805 8959
+ 4758 127
+ 8472 8961
+ 5 8962
+ 3807 8963
= 8964 1
+ 3805 8958
+ 1 8966
+ 3807 8962
+ 5 8968
= 8969 8
= 8968 1
+ 3805 8957
+ 8455 8972
+ 3807 8961
+ 8472 8974
= 8975 8491
+ 3807 8498
+ 4758 8507
= 8977 8978
* 112 590
+ 8980 8
+ 8980 1
+ 5 8982
= 8981 8983
all 8984
spec 34 3805 2032
spec 8985 5095 8986
spec 8979 112 8987
refl 8973
law 8989
subst 8976 8972 8902 8988 8990
+ 3807 8491
+ 8472 8507
= 8992 8993
spec 8985 8455 8986
spec 8994 8957 8995
subst 8971 8973 8903 8991 8996
refl 8967
law 8998
subst 8970 8966 8903 8997 8999
+ 3807 8
+ 5 8507
= 9001 9002
spec 8985 1 8986
spec 9003 8958 9004
subst 8965 8967 8904 9000 9005
+ 112 8585
+ 3805 9007
+ 127 8588
+ 3807 9009
= 9010 8507
= 9009 1
+ 112 8584
+ 1 9013
+ 127 8587
+ 5 9015
= 9016 8
= 9015 1
+ 112 5095
+ 8455 9019
+ 127 4758
+ 8472 9021
= 9022 8491
= 128 5301
spec 15 112 2032
spec 9024 5095 9025
refl 9020
law 9027
subst 9023 9019 8957 9026 9028
+ 127 8491
+ 8472 128
= 9030 9031
+ 247 8
+ 5 1862
= 9033 9034
all 9035
spec 34 112 2032
spec 9036 8455 9037
spec 9032 5095 9038
subst 9018 9020 8958 9029 9039
refl 9014
law 9041
subst 9017 9013 8958 9040 9042
+ 127 8
+ 5 128
= 9044 9045
spec 9036 1 9037
spec 9046 8584 9047
subst 9012 9014 8959 9043 9048
refl 9008
law 9050
subst 9011 9007 8959 9049 9051
+ 8847 1
+ 3807 128
= 9053 9054
+ 8980 5
+ 9056 1
= 9057 8981
all 9058
spec 23 3805 2032
spec 9059 112 9060
spec 9055 8585 9061
subst 8956 9008 8960 9052 9062
subst 8956 8960 8904 9006 9063
refl 8952
law 9065
subst 8955 8951 8904 9064 9066
+ 8848 1
+ 8473 9053
= 9068 9069
spec 8516 8457 8517
spec 9070 8585 9071
subst 8901 8952 8905 9067 9072
subst 8901 8905 8854 8950 9073
refl 8897
law 9075
subst 8900 8896 8854 9074 9076
+ 8849 1
+ 17 9068
= 9078 9079
spec 8528 8458 8529
spec 9080 8585 9081
subst 8851 8897 8855 9077 9082
subst 8851 8855 8462 8895 9083
+ 8459 8201
+ 8849 8446
= 9086 9078
= 8446 1
* 8577 1
* 8581 5
= 9090 1
* 8576 1
+ 55 9092
* 8580 5
+ 456 9094
= 9095 1
+ 1 9092
+ 5 9094
= 9098 8
= 9094 1
* 8454 1
+ 9101 8785
* 8471 5
+ 9103 4766
= 9104 1
+ 8455 8785
+ 8472 4766
= 9107 8491
spec 3799 1 3800
refl 9106
law 9110
subst 9108 8785 5095 9109 9111
+ 1 4766
= 9104 9113
= 9103 1
* 127 5095
* 247 4758
= 9117 1
* 1 127
* 9119 247
* 3805 1
* 5 8785
= 9121 9122
spec 86 1 2032
spec 85 127 9124
spec 9123 247 9125
* 2894 247
* 3818 553
= 9128 3798
= 8785 5095
spec 66 127 2032
spec 9130 1 9131
refl 9127
law 9133
subst 9129 2894 9119 9132 9134
= 1 9128
* 3818 1
* 247 59
= 9137 9138
* 4766 1
* 553 59
= 9140 9141
all 9142
spec 86 127 2032
spec 9143 1 9144
spec 9139 247 9145
subst 9136 9127 9116 9146 9134
subst 9118 9127 9120 9135 9147
subst 9118 9120 8455 9126 9148
* 127 8785
* 247 4766
= 9151 8785
refl 9150
law 9153
subst 9152 8785 5095 9109 9154
* 8471 1
* 247 3772
= 9156 9157
spec 9143 247 9144
spec 9158 1 9159
subst 9115 9150 9116 9155 9160
subst 9115 9116 8455 9149 9161
refl 9102
law 9163
subst 9114 9101 8455 9162 9164
subst 9105 9106 8584 9112 9165
* 8580 1
+ 9156 3772
= 9167 9168
* 8741 1
* 8510 1
+ 9171 59
= 9170 9172
all 9173
spec 80 8454 2032
spec 9174 247 9175
spec 9169 1 9176
subst 9100 9102 8584 9166 9177
refl 9097
law 9179
subst 9099 9092 8584 9178 9180
+ 1 9094
= 9095 9182
spec 56 1 2032
refl 9093
law 9185
subst 9183 55 1 9184 9186
subst 9096 9097 8585 9181 9187
* 8581 1
+ 55 9167
= 9189 9190
spec 8791 8576 8792
spec 9191 1 9192
subst 9091 9093 8585 9188 9193
= 8446 64
subst 9195 7366 8577 8830 8449
subst 9088 9089 8585 9194 9196
refl 9085
law 9198
subst 9087 8201 8585 9197 9199
+ 1 8446
= 8452 9201
= 8443 1
= 8443 5301
= 8442 1
= 8442 70
refl 8439
law 9207
subst 9206 7366 8577 8830 9208
subst 9205 8611 8466 8657 9209
refl 8440
law 9211
subst 9204 8439 8466 9210 9212
subst 9203 8494 8459 8532 9213
+ 8440 8201
refl 9215
law 9216
subst 9202 8440 8459 9214 9217
subst 8453 9085 8846 9200 9218
subst 8453 8846 8462 9084 9219
subst 8453 8462 8433 8845 9220
subst 8445 8201 17 8451 9221
subst 8438 8440 553 8441 9222
mp 8434 8435 9223
intro 9224
mp 8431 2032 9225
intro 9226
gen 9227
mp 8426 2032 9228
intro 9229
dne 9230
mp 8423 2032 9231
intro 9232
gen 9233
mp 430 8418 9234
intro 9235
dne 9236
mp 889 8412 9237
intro 9238
intro 9239
intro 9240
gen 9241
gen 9242
gen 9243
gen 9244
gen 9245
mp 899 8405 9246
intro 9247
* 655 275
+ 112 9249
= 9250 1
* 1 2037
* 1 3790
* 112 112
* 17 9254
* 1 9255
+ 17 3790
+ 5 9257
+ 9256 9258
+ 9253 9259
+ 9252 9260
+ 64 9261
* 5 275
+ 9263 112
* 9264 245
+ 9265 17
= 1 9266
= 9266 1
+ 9256 9257
+ 9253 9269
+ 9252 9270
+ 64 9271
+ 9272 5
* 5 1953
* 112 127
* 5 9275
* 127 127
* 112 9277
* 5 9278
+ 112 9275
+ 9279 9280
+ 9276 9281
+ 9274 9282
+ 3788 9283
+ 9284 17
= 9285 1
+ 9271 5
+ 64 9287
+ 9283 17
+ 3788 9289
+ 3788 1
= 9290 9291
= 9289 1
+ 9270 5
+ 9252 9294
+ 9282 17
+ 9274 9296
+ 9274 1
= 9297 9298
= 9296 1
+ 9269 5
+ 9253 9301
+ 9281 17
+ 9276 9303
+ 9276 1
= 9304 9305
= 9303 1
+ 9257 5
+ 9256 9308
+ 9280 17
+ 9279 9310
+ 9279 1
= 9311 9312
= 9310 1
+ 5 3790
+ 17 9315
+ 112 25
+ 17 113
= 9317 9318
all 9046
spec 34 17 2032
spec 9320 5 9321
spec 9319 3790 9322
+ 3790 5
+ 17 9324
+ 9275 17
+ 112 9326
= 9327 113
+ 9275 1
+ 1 9275
= 9329 9330
spec 15 3790 2032
spec 9331 5 9332
refl 9325
law 9334
subst 9328 9324 9315 9333 9335
+ 9280 1
+ 112 9329
= 9337 9338
+ 6857 1
= 9340 9044
all 9341
spec 23 17 2032
spec 9342 3790 9343
spec 9339 5 9344
subst 9314 9325 9316 9336 9345
subst 9314 9316 9258 9323 9346
refl 9309
law 9348
subst 9313 9308 9258 9347 9349
+ 9281 1
+ 9279 9337
= 9351 9352
* 247 247
* 127 9354
* 17 9355
+ 9356 5
+ 9357 1
+ 9356 8
= 9358 9359
all 9360
spec 23 9256 2032
spec 9361 9257 9362
spec 9353 5 9363
subst 9307 9309 9259 9350 9364
refl 9302
law 9366
subst 9306 9301 9259 9365 9367
+ 9282 1
+ 9276 9351
= 9369 9370
* 17 8454
+ 9372 5
+ 9373 1
+ 9372 8
= 9374 9375
all 9376
spec 23 9253 2032
spec 9377 9269 9378
spec 9371 5 9379
subst 9300 9302 9260 9368 9380
refl 9295
law 9382
subst 9299 9294 9260 9381 9383
+ 9283 1
+ 9274 9369
= 9385 9386
* 17 1967
+ 9388 5
+ 9389 1
+ 9388 8
= 9390 9391
all 9392
spec 23 9252 2032
spec 9393 9270 9394
spec 9387 5 9395
subst 9293 9295 9261 9384 9396
refl 9288
law 9398
subst 9292 9287 9261 9397 9399
+ 9284 1
+ 3788 9385
= 9401 9402
+ 9324 1
+ 3790 8
= 9404 9405
all 9406
spec 23 64 2032
spec 9407 9271 9408
spec 9403 5 9409
subst 9286 9288 9262 9400 9410
= 9266 42
= 9265 1
+ 9253 17
+ 64 9414
+ 51 112
* 9415 9416
+ 9276 112
+ 3788 9418
* 9419 2717
= 9420 1
+ 64 9252
+ 9422 9270
+ 3788 9274
+ 9424 1
+ 3788 9298
= 9425 9426
spec 9407 9252 9408
spec 9427 9270 9428
* 64 9416
* 9414 9416
+ 9430 9431
* 3788 2717
* 9418 2717
+ 9433 9434
= 9435 1
+ 9422 9431
+ 9424 9434
= 9438 9425
= 9434 1
+ 9253 9256
+ 9441 9257
+ 9276 9279
+ 9443 1
+ 9276 9312
= 9444 9445
spec 9377 9256 9378
spec 9446 9257 9447
* 9253 9416
* 17 9416
+ 9449 9450
* 9276 2717
* 112 2717
+ 9452 9453
= 9454 1
+ 9441 9450
+ 9443 9453
= 9457 9444
= 9453 1
+ 8624 3790
* 112 51
+ 9461 9275
= 9462 9330
spec 53 17 2032
refl 9460
law 9465
subst 9463 8624 17 9464 9466
* 112 231
+ 9461 729
= 9468 9469
* 127 8
+ 284 2894
= 9471 9472
all 9473
spec 74 17 2032
spec 9474 51 9475
spec 9470 112 9476
subst 9459 9460 9257 9467 9477
refl 9456
law 9479
subst 9458 9450 9257 9478 9480
+ 1 9453
= 9454 9482
= 9452 1
* 9253 51
* 9253 112
+ 9485 9486
* 9276 51
* 9276 127
+ 9488 9489
= 9490 1
+ 9253 9486
+ 9276 9489
= 9493 9305
= 9489 1
* 3790 112
* 1 9496
* 9275 127
* 5 9498
= 9499 59
* 9275 1
* 112 2894
= 9501 9502
* 284 1
* 127 59
= 9504 9505
all 9506
spec 86 17 2032
spec 9507 112 9508
spec 9503 112 9509
refl 9497
law 9511
subst 9500 9496 9255 9510 9512
* 9276 1
* 5 9501
= 9514 9515
spec 85 3790 9124
spec 9516 112 9517
subst 9495 9497 9256 9513 9518
refl 9492
law 9520
subst 9494 9486 9256 9519 9521
+ 1 9489
= 9490 9523
spec 53 9253 2032
refl 9487
law 9526
subst 9524 9485 9253 9525 9527
subst 9491 9492 9441 9522 9528
* 9276 231
+ 9488 9514
= 9530 9531
* 9372 8
* 9372 5
* 9372 1
+ 9534 9535
= 9533 9536
all 9537
spec 74 9253 2032
spec 9538 51 9539
spec 9532 112 9540
subst 9484 9487 9441 9529 9541
refl 9451
law 9543
subst 9483 9449 9441 9542 9544
subst 9455 9456 9442 9481 9545
* 9418 1
+ 9514 729
= 9547 9548
* 9373 1
+ 9535 59
= 9550 9551
all 9552
spec 80 9253 2032
spec 9553 17 9554
spec 9549 9416 9555
subst 9440 9451 9442 9546 9556
subst 9440 9442 9270 9448 9557
refl 9437
law 9559
subst 9439 9431 9270 9558 9560
+ 1 9434
= 9435 9562
= 9433 1
* 64 51
* 64 112
+ 9565 9566
* 3788 51
* 3788 127
+ 9568 9569
= 9570 1
+ 64 9566
+ 3788 9569
= 9573 9291
* 3788 1
* 5 70
= 9575 9576
spec 85 5 9124
spec 9577 112 9578
refl 9572
law 9580
subst 9574 9566 9252 9579 9581
+ 1 9569
= 9570 9583
spec 53 64 2032
refl 9567
law 9586
subst 9584 9565 64 9585 9587
subst 9571 9572 9422 9582 9588
* 3788 231
+ 9568 9575
= 9590 9591
* 3790 8
* 3790 5
+ 9594 3854
= 9593 9595
all 9596
spec 74 64 2032
spec 9597 51 9598
spec 9592 112 9599
subst 9564 9567 9422 9589 9600
refl 9432
law 9602
subst 9563 9430 9422 9601 9603
subst 9436 9437 9423 9561 9604
* 9419 1
+ 9575 9547
= 9606 9607
* 9324 1
+ 3854 59
= 9609 9610
all 9611
spec 80 64 2032
spec 9612 9414 9613
spec 9608 9416 9614
subst 9421 9432 9423 9605 9615
subst 9421 9423 9272 9429 9616
* 9415 268
* 9419 245
= 9619 9606
= 245 1
+ 112 51
spec 9024 51 9025
= 1 8799
= 8799 1
+ 112 0
s 9626
= 8806 193
add0 112
law 9629
refl 9627
law 9631
subst 9628 9626 112 9630 9632
addS 112 0
law 9634
subst 9625 9627 268 9633 9635
refl 9622
law 9637
subst 9624 9622 268 9636 9638
subst 9621 9622 9416 9623 9639
refl 9618
law 9641
subst 9620 268 9416 9640 9642
* 1 245
= 9265 9644
= 9264 1
+ 64 9253
+ 9647 17
+ 3788 9276
+ 9649 1
+ 3788 9305
= 9650 9651
spec 9407 9253 9408
spec 9652 17 9653
= 9264 3582
= 9263 1
* 1 9315
* 5 25
+ 3788 59
= 9658 9659
spec 73 5 8675
spec 9660 3790 9661
= 9263 59
= 275 1
= 275 42
= 2894 9119
spec 66 112 2032
spec 9666 17 9667
refl 868
law 9669
subst 9665 314 3790 9668 9670
subst 9664 9324 9315 9333 9671
refl 871
law 9673
subst 9663 868 9315 9672 9674
subst 9656 9657 9647 9662 9675
refl 872
law 9677
subst 9655 871 9647 9676 9678
subst 9646 9648 9415 9654 9679
refl 873
law 9681
subst 9645 872 9415 9680 9682
subst 9413 9618 9417 9643 9683
subst 9413 9417 9272 9617 9684
refl 874
law 9686
subst 9412 873 9272 9685 9687
subst 9268 9273 9262 9411 9688
subst 9267 874 9262 9689 9687
+ 9256 9315
+ 9253 9691
+ 9252 9692
+ 64 9693
+ 17 9694
+ 17 9275
+ 9279 9696
+ 9276 9697
+ 9274 9698
+ 3788 9699
+ 112 9700
= 9701 1
+ 17 9693
+ 64 9703
+ 112 9699
+ 3788 9705
= 9706 9291
= 9705 1
+ 17 9692
+ 9252 9709
+ 112 9698
+ 9274 9711
= 9712 9298
= 9711 1
+ 17 9691
+ 9253 9715
+ 112 9697
+ 9276 9717
= 9718 9305
= 9717 1
+ 9256 9316
+ 112 9696
+ 9279 9722
= 9723 9312
refl 9721
law 9725
subst 9724 9316 9258 9323 9726
+ 112 9312
+ 9279 113
= 9728 9729
spec 9320 9256 9321
spec 9730 9315 9731
subst 9720 9721 9259 9727 9732
refl 9716
law 9734
subst 9719 9715 9259 9733 9735
+ 112 9305
+ 9276 113
= 9737 9738
spec 9320 9253 9321
spec 9739 9691 9740
subst 9714 9716 9260 9736 9741
refl 9710
law 9743
subst 9713 9709 9260 9742 9744
+ 112 9298
+ 9274 113
= 9746 9747
spec 9320 9252 9321
spec 9748 9692 9749
subst 9708 9710 9261 9745 9750
refl 9704
law 9752
subst 9707 9703 9261 9751 9753
+ 112 9291
+ 3788 113
= 9755 9756
spec 9320 64 9321
spec 9757 9693 9758
subst 9702 9704 9262 9754 9759
= 9250 113
= 9249 1
+ 1 3822
+ 51 9763
* 9764 9315
* 5 127
+ 5 9766
+ 51 9767
* 9768 9696
= 9769 1
+ 9252 9441
+ 64 9771
+ 9315 9772
+ 9274 9443
+ 3788 9774
+ 9696 9775
= 9776 1
+ 9256 3790
+ 9253 9778
+ 9252 9779
+ 64 9780
+ 5 9781
+ 9279 9275
+ 9276 9783
+ 9274 9784
+ 3788 9785
+ 17 9786
= 9787 1
+ 5 9780
+ 64 9789
+ 17 9785
+ 3788 9791
= 9792 9291
= 9791 1
+ 5 9779
+ 9252 9795
+ 17 9784
+ 9274 9797
= 9798 9298
= 9797 1
+ 5 9778
+ 9253 9801
+ 17 9783
+ 9276 9803
= 9804 9305
+ 17 9312
+ 9279 25
= 9806 9807
spec 8877 9256 8878
spec 9808 3790 9809
refl 9802
law 9811
subst 9805 9801 9691 9810 9812
+ 17 9305
+ 9276 25
= 9814 9815
spec 8877 9253 8878
spec 9816 9778 9817
subst 9800 9802 9692 9813 9818
refl 9796
law 9820
subst 9799 9795 9692 9819 9821
+ 17 9298
+ 9274 25
= 9823 9824
spec 8877 9252 8878
spec 9825 9779 9826
subst 9794 9796 9693 9822 9827
refl 9790
law 9829
subst 9793 9789 9693 9828 9830
+ 17 9291
+ 3788 25
= 9832 9833
spec 8877 64 8878
spec 9834 9780 9835
subst 9788 9790 9694 9831 9836
+ 3790 9772
+ 5 9838
+ 9275 9775
+ 17 9840
= 9841 25
= 9840 1
+ 3790 9771
+ 64 9844
+ 9275 9774
+ 3788 9846
= 9847 9291
= 9846 1
+ 3790 9441
+ 9252 9850
+ 9275 9443
+ 9274 9852
= 9853 9298
= 9852 1
+ 3790 9256
+ 9253 9856
+ 9275 9279
+ 9276 9858
= 9859 9305
spec 9331 9256 9332
refl 9857
law 9862
subst 9860 9856 9778 9861 9863
+ 9275 9305
+ 9276 9329
= 9865 9866
+ 8454 8
+ 8454 1
+ 5 9869
= 9868 9870
all 9871
spec 34 3790 2032
spec 9872 9253 9873
spec 9867 9256 9874
subst 9855 9857 9779 9864 9875
refl 9851
law 9877
subst 9854 9850 9779 9876 9878
+ 9275 9298
+ 9274 9329
= 9880 9881
spec 9872 9252 9873
spec 9882 9441 9883
subst 9849 9851 9780 9879 9884
refl 9845
law 9886
subst 9848 9844 9780 9885 9887
+ 9275 9291
+ 3788 9329
= 9889 9890
spec 9872 64 9873
spec 9891 9771 9892
subst 9843 9845 9781 9888 9893
refl 9839
law 9895
subst 9842 9838 9781 9894 9896
+ 9696 1
+ 17 9329
= 9898 9899
spec 8528 3790 8529
spec 9900 9772 9901
subst 9777 9839 9782 9897 9902
subst 9777 9782 9694 9837 9903
* 51 9315
* 9763 9315
+ 9905 9906
* 51 9696
* 9767 9696
+ 9908 9909
= 9910 1
+ 9315 9906
+ 9696 9909
= 9913 9898
= 9909 1
+ 9252 9256
+ 9647 9916
+ 9274 9279
+ 9649 9918
= 9919 1
+ 9253 9916
+ 64 9921
+ 9276 9918
+ 3788 9923
= 9924 9291
+ 9276 9298
+ 9274 9305
= 9926 9927
+ 9372 1
+ 5 9929
= 9375 9930
all 9931
spec 34 9253 2032
spec 9932 9252 9933
spec 9928 9256 9934
refl 9922
law 9936
subst 9925 9921 9771 9935 9937
spec 9652 9916 9653
subst 9920 9922 9772 9938 9939
* 3822 9315
+ 9657 9941
* 5 9696
* 9766 9696
+ 9943 9944
= 9945 1
+ 9647 9941
+ 9649 9944
= 9948 9650
= 9944 1
* 3822 5
* 3822 3790
+ 9951 9952
* 9766 17
* 9766 9275
+ 9954 9955
= 9956 1
+ 9252 9952
+ 9274 9955
= 9959 9298
= 9955 1
* 112 3790
* 1 9962
* 127 9275
* 5 9964
= 9965 59
= 9964 1
* 314 112
* 274 127
= 9969 9119
refl 9968
law 9971
subst 9970 314 3790 9668 9972
= 1 9969
* 274 1
* 127 729
= 9975 9976
all 9139
spec 86 112 2032
spec 9978 17 9979
spec 9977 112 9980
subst 9974 9968 9962 9981 9972
subst 9967 9968 9496 9973 9982
subst 9967 9496 9255 9510 9983
refl 9963
law 9985
subst 9966 9962 9255 9984 9986
* 9766 1
* 5 2894
= 9988 9989
spec 85 112 9124
spec 9990 3790 9991
subst 9961 9963 9256 9987 9992
refl 9958
law 9994
subst 9960 9952 9256 9993 9995
+ 1 9955
= 9956 9997
= 9954 1
* 1 148
* 5 146
= 10001 59
spec 9666 5 9667
refl 10000
law 10004
subst 10002 148 2037 10003 10005
spec 9990 5 9991
subst 9999 10000 9252 10006 10007
refl 9953
law 10009
subst 9998 9951 9252 10008 10010
subst 9957 9958 9916 9996 10011
* 9766 25
+ 9954 9988
= 10013 10014
* 3783 8
* 3783 5
* 3783 1
+ 10017 10018
= 10016 10019
all 10020
spec 74 3822 2032
spec 10021 5 10022
spec 10015 3790 10023
subst 9950 9953 9916 10012 10024
refl 9947
law 10026
subst 9949 9941 9916 10025 10027
+ 1 9944
= 9945 10029
refl 9942
law 10031
subst 10030 9657 9647 9662 10032
subst 9946 9947 9917 10028 10033
* 9767 1
+ 59 9988
= 10035 10036
spec 79 3822 8701
spec 10037 9315 10038
subst 9915 9942 9917 10034 10039
subst 9915 9917 9772 9940 10040
refl 9912
law 10042
subst 9914 9906 9772 10041 10043
+ 1 9909
= 9910 10045
= 9908 1
* 51 3790
+ 456 10048
* 51 9275
+ 5830 10050
= 10051 1
+ 5 10048
+ 17 10050
= 10054 25
spec 56 3790 2032
refl 10053
law 10057
subst 10055 10048 3790 10056 10058
+ 1 10050
= 10051 10060
spec 56 5 2032
refl 10049
law 10063
subst 10061 456 5 10062 10064
subst 10052 10053 9315 10059 10065
* 51 25
+ 5830 55
= 10067 10068
* 51 8
+ 456 55
= 10070 10071
all 10072
spec 74 51 2032
spec 10073 5 10074
spec 10069 3790 10075
subst 10047 10049 9315 10066 10076
refl 9907
law 10078
subst 10046 9905 9315 10077 10079
subst 9911 9912 9773 10044 10080
* 9768 1
+ 55 10035
= 10082 10083
spec 8791 9763 8792
spec 10084 9315 10085
subst 9770 9907 9773 10081 10086
subst 9770 9773 9694 9904 10087
* 9764 868
* 9768 275
= 10090 10082
refl 10089
law 10092
subst 10091 868 9315 9672 10093
* 1 275
= 9249 10095
= 655 1
+ 9763 51
+ 9767 51
= 10099 1
+ 51 3822
+ 1 10101
+ 5 231
+ 51 8
= 10103 10104
spec 34 1 2032
spec 33 51 10106
spec 10105 3822 10107
+ 3822 51
+ 1 10109
+ 9766 51
+ 5 10111
= 10112 8
+ 9766 1
+ 1 9766
= 10114 10115
spec 15 3822 2032
spec 10116 51 10117
refl 10110
law 10119
subst 10113 10109 10101 10118 10120
+ 9767 1
+ 5 10114
= 10122 10123
spec 22 3822 8570
spec 10124 51 10125
subst 10100 10110 10102 10121 10126
subst 10100 10102 9764 10108 10127
s 9763
= 1 10099
+ 9763 0
s 10131
+ 9767 0
s 10133
= 10134 193
add0 9763
law 10136
refl 10132
law 10138
subst 10135 10131 9763 10137 10139
addS 9763 0
law 10141
subst 10100 10132 10129 10140 10142
refl 10098
law 10144
subst 10130 10098 10129 10143 10145
= 655 193
= 253 1
* 9416 1
* 2717 5
= 10150 1
+ 55 729
+ 456 284
= 10153 1
+ 1 729
+ 5 284
= 10156 8
spec 9666 1 9667
refl 10155
law 10159
subst 10157 729 3822 10158 10160
+ 1 284
= 10153 10162
refl 10152
law 10164
subst 10163 55 1 9184 10165
subst 10154 10155 9763 10161 10166
* 2717 1
+ 55 2894
= 10168 10169
spec 8791 112 8792
spec 10170 1 10171
subst 10151 10152 9763 10167 10172
= 253 64
refl 364
law 10175
subst 10174 268 9416 9640 10176
subst 10148 10149 9763 10173 10177
refl 867
law 10179
subst 10147 364 9763 10178 10180
subst 10097 10129 10098 10146 10181
subst 10097 10098 9764 10128 10182
refl 869
law 10184
subst 10096 867 9764 10183 10185
subst 9762 10089 9765 10094 10186
subst 9762 9765 9694 10088 10187
refl 870
law 10189
subst 9761 869 9694 10188 10190
subst 9251 9695 9262 9760 10191
subst 9251 9262 874 9690 10192
gen 10193
gen 10194
gen 10195
gen 10196
mp 879 9248 10197
intro 10198
imp 349 7978
all 10200
imp 10201 89
all 10202
imp 10203 89
imp 204 10204
all 10205
spec 10205 1 2032
spec 92 1 2032
mp 92 10207 10208
intro 10209
imp 376 7978
all 10211
imp 10212 89
all 10213
imp 10214 89
imp 241 10215
imp 10205 10216
all 10217
= 7 0
imp 10219 89
all 10220
imp 10221 89
imp 10222 857
all 10223
imp 10224 89
all 10225
imp 10226 89
imp 97 10227
ind 10205
* 6 112
s 10230
* 10231 1
* 392 0
s 10233
= 10232 10234
imp 10235 89
all 10236
imp 10237 89
imp 10222 10238
all 10239
spec 10225 0 2032
spec 181 1 2032
imp 97 186
imp 474 10243
imp 108 5921
imp 1348 10245
all 10246
spec 125 193 2032
spec 10247 0 10248
spec 10244 1 10249
mp 10222 10250 2032
spec 97 1 2032
mp 97 10251 10252
mp 180 10242 10253
intro 10254
dne 10255
intro 10256
gen 10257
mp 10240 10241 10258
intro 10259
intro 10260
mp 10228 10229 10261
spec 7917 5 7918
mp 102 10263 7920
mp 241 10264 2032
mp 204 2032 10265
= 7 245
imp 10267 89
all 10268
imp 10269 89
* 7401 17
s 10271
= 7988 10272
imp 10273 89
all 10274
imp 10275 89
imp 10270 10276
all 10277
imp 10278 89
all 10279
imp 10280 89
* 813 5
= 10282 8202
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
= 113 112
imp 10289 89
all 10290
imp 10291 89
* 919 5
= 10293 8214
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 313 10300
imp 8140 10301
imp 7399 10302
imp 7392 10303
imp 6937 7449
imp 235 10305
all 10306
* 996 5
s 8240
= 10308 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 241 10316
imp 7530 10317
imp 10307 10318
imp 7445 10319
all 10320
= 231 590
imp 10322 89
all 10323
imp 10324 89
= 59 1001
imp 10326 89
all 10327
imp 10328 89
imp 797 10329
imp 235 10330
all 10331
* 1029 5
* 6648 1
s 10334
= 10333 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 241 10342
imp 808 10343
imp 10332 10344
imp 10325 10345
all 10346
all 10347
spec 829 112 2032
spec 10348 17 10349
spec 10321 17 10350
spec 10304 5 10351
mp 793 10352 2032
mp 804 10353 2032
spec 92 17 2032
mp 10292 10354 10355
mp 1051 10356 2032
= 7 248
imp 10358 89
all 10359
imp 10360 89
* 8345 17
s 10362
= 8373 10363
imp 10364 89
all 10365
imp 10366 89
imp 10361 10367
all 10368
imp 10369 89
all 10370
imp 10371 89
= 7 554
imp 10373 89
all 10374
imp 10375 89
* 7670 1
* 7701 17
s 10378
= 10377 10379
imp 10380 89
all 10381
imp 10382 89
imp 10376 10383
all 10384
imp 10385 89
all 10386
imp 10387 89
* 127 10363
+ 10389 17
* 8345 10390
s 10391
= 8373 10392
imp 10393 89
all 10394
imp 10395 89
imp 10361 10396
all 10397
* 17 8202
+ 10399 1
spec 10386 10400 2032
* 1029 1
= 10402 5
imp 10403 89
all 10404
imp 10405 89
s 8446
* 8042 10407
* 112 10407
+ 10409 5
* 7401 10410
s 10411
= 1 10392
* 8345 1
s 10414
* 127 10415
+ 10416 1
* 8345 10417
s 10418
* 8347 10415
= 10419 10420
* 7701 1
s 10422
* 5 10423
+ 10424 1
* 7701 10425
s 10426
* 7701 5
s 10428
* 10429 10423
= 10427 10430
all 10431
spec 840 7401 2032
spec 10432 112 10433
spec 10421 5 10434
refl 10412
law 10436
subst 10413 10412 10408 10435 10437
= 1 127
imp 10439 89
* 8347 10363
= 8373 10441
imp 10442 89
all 10443
imp 10444 89
* 7701 247
s 10446
= 10402 10447
imp 10448 89
all 10449
imp 10450 89
* 10447 5
= 10402 10452
imp 10453 89
all 10454
imp 10455 89
imp 10451 10456
= 8297 17
imp 10458 89
all 10459
imp 10460 89
= 8297 69
imp 10462 89
all 10463
imp 10464 89
imp 10461 10465
all 10466
* 193 553
s 10468
spec 740 10469 2032
spec 10467 8042 10470
spec 10457 10407 10471
= 10377 10447
imp 10473 89
all 10474
imp 10475 89
imp 3281 10476
spec 10477 1 2032
spec 210 1 2032
spec 209 127 10479
spec 743 1 2032
spec 742 127 10481
mp 10361 10482 2032
mp 3601 10480 10483
mp 10440 10484 2032
mp 283 10478 10485
mp 8377 10472 10486
mp 10445 2032 10487
intro 10488
* 7701 112
s 10490
* 10447 10491
= 10377 10492
imp 10493 89
all 10494
imp 10495 89
subst 2896 1 127 2032 3030
* 554 1001
s 10498
* 10499 1
= 10500 5
imp 10501 89
all 10502
imp 10503 89
* 10407 8042
= 1 10441
* 8347 1
* 1 8347
= 10507 10508
spec 66 8042 2032
spec 10509 10407 10510
refl 10408
law 10512
subst 10506 10408 10505 10511 10513
* 6618 1
= 10515 10363
imp 10516 89
all 10517
imp 10518 89
= 10500 10491
imp 10520 89
all 10521
imp 10522 89
* 10491 5
= 10500 10524
imp 10525 89
all 10526
imp 10527 89
imp 10523 10528
* 1103 1034
s 10530
* 10531 1
= 10532 17
imp 10533 89
all 10534
imp 10535 89
= 10532 69
imp 10537 89
all 10538
imp 10539 89
imp 10536 10540
all 10541
spec 740 6589 2032
spec 10542 10407 10543
spec 10529 8042 10544
* 6589 17
= 10546 10407
spec 10517 17 2032
mp 10547 10548 2032
intro 10549
mp 10519 10545 10550
subst 10504 10505 10408 10514 10551
subst 10496 127 1 10497 10552
mp 10445 2032 10553
intro 10554
mp 10440 10489 10555
intro 10556
dne 10557
subst 10406 10408 10412 10438 10558
intro 10559
gen 10560
mp 10398 10401 10561
intro 10562
mp 10388 2032 10563
intro 10564
gen 10565
mp 10285 2032 10566
intro 10567
dne 10568
mp 10372 2032 10569
intro 10570
gen 10571
mp 10288 10357 10572
intro 10573
dne 10574
mp 10281 2032 10575
intro 10576
gen 10577
mp 10203 10266 10578
intro 10579
dne 10580
intro 10581
intro 10582
gen 10583
mp 10218 10262 10584
mp 10206 10210 10585
intro 10586
intro 10587
gen 10588
gen 10589
mp 866 10199 10590
intro 10591
s 148
* 17 10593
+ 10594 5
* 112 10595
s 10596
= 10597 1
* 17 17
* 5 10599
* 1 10600
* 1 17
+ 10602 3788
+ 10601 10603
+ 51 10604
s 314
* 10606 10593
= 1 10607
= 10607 1
+ 51 3788
+ 51 10602
* 10610 10611
+ 51 3790
+ 51 2037
* 10613 10614
= 10615 1
+ 10601 3788
+ 10611 10617
* 5 9255
+ 10619 3790
+ 10614 10620
= 10621 1
+ 10602 10617
+ 51 10623
+ 2037 10620
+ 51 10625
= 10626 231
+ 10619 1
+ 2037 10628
+ 2037 1
+ 10619 10630
= 10629 10631
+ 1953 8
+ 5 1954
= 10633 10634
all 10635
spec 34 10602 2032
spec 10636 10601 10637
spec 10632 3788 10638
refl 10624
law 10640
subst 10627 10623 10604 10639 10641
+ 10614 1
+ 51 10630
= 10643 10644
+ 3505 1
= 10646 10104
all 10647
spec 23 51 2032
spec 10648 10602 10649
spec 10645 10617 10650
subst 10622 10624 10605 10642 10651
* 51 10611
* 3788 10611
+ 10653 10654
* 51 10614
* 3790 10614
+ 10656 10657
= 10658 1
+ 10611 10654
+ 10614 10657
= 10661 10643
= 10657 1
+ 3788 10601
+ 3790 1
+ 1 3790
= 10665 10666
spec 15 3788 2032
spec 10667 10601 10668
* 3788 10602
+ 9568 10670
* 3790 51
* 3790 2037
+ 10672 10673
= 10674 1
+ 3788 10670
+ 3790 10673
= 10677 10665
= 10673 1
* 1 10599
* 5 10680
* 5 9254
* 17 10682
= 10683 1
* 64 10599
spec 9577 10599 9578
* 59 10599
* 69 9254
* 1 9254
= 10688 10689
= 70 10602
spec 66 5 2032
spec 10691 1 10692
refl 10687
law 10694
subst 10690 59 64 10693 10695
= 1 10688
spec 3814 1 3815
spec 84 10599 10698
subst 10697 10687 10681 10699 10695
subst 10684 10687 10685 10696 10700
subst 10684 10685 10601 10686 10701
* 17 10602
* 5 10703
* 112 2037
* 17 10705
= 10706 70
= 10705 1
* 10602 17
* 2037 1
* 5 729
= 10710 10711
spec 85 17 9124
spec 10712 17 10713
* 70 17
* 148 112
= 10716 3822
spec 3845 1 3846
refl 10715
law 10719
subst 10717 70 10602 10718 10720
= 1 10716
spec 9507 1 9508
spec 3813 17 10723
subst 10722 10715 10703 10724 10720
subst 10708 10715 10709 10721 10725
subst 10708 10709 10680 10714 10726
refl 10704
law 10728
subst 10707 10703 10680 10727 10729
spec 3856 10602 3857
subst 10679 10704 10681 10730 10731
subst 10679 10681 10601 10702 10732
refl 10676
law 10734
subst 10678 10670 10601 10733 10735
+ 1 10673
= 10674 10737
spec 53 3788 2032
refl 10671
law 10740
subst 10738 9568 3788 10739 10741
subst 10675 10676 10664 10736 10742
* 3790 231
+ 10672 3854
= 10744 10745
* 9275 8
* 9275 5
+ 10748 9501
= 10747 10749
all 10750
spec 74 3788 2032
spec 10751 51 10752
spec 10746 10602 10753
subst 10663 10671 10664 10743 10754
subst 10663 10664 10617 10669 10755
refl 10660
law 10757
subst 10662 10654 10617 10756 10758
+ 1 10657
= 10658 10760
= 10656 1
* 51 51
* 51 10602
+ 10763 10764
* 51 2037
+ 10763 10766
= 10767 1
+ 51 10764
+ 51 10766
= 10770 231
spec 56 10602 2032
refl 10769
law 10773
subst 10771 10764 10602 10772 10774
+ 1 10766
= 10767 10776
spec 56 51 2032
refl 10765
law 10779
subst 10777 10763 51 10778 10780
subst 10768 10769 10611 10775 10781
* 51 231
+ 10763 55
= 10783 10784
spec 10073 51 10074
spec 10785 10602 10786
subst 10762 10765 10611 10782 10787
refl 10655
law 10789
subst 10761 10653 10611 10788 10790
subst 10659 10660 10618 10759 10791
* 10613 1
+ 55 3854
= 10793 10794
spec 8791 3788 8792
spec 10795 10611 10796
subst 10616 10655 10618 10792 10797
subst 10616 10618 10605 10652 10798
* 10610 831
* 10613 10593
= 10801 10793
= 10593 1
+ 10602 51
+ 1 2037
= 10630 10805
spec 15 10602 2032
spec 10806 51 10807
s 10602
+ 2037 51
= 1 10810
= 10810 1
+ 10602 0
s 10813
s 2038
= 10815 193
add0 10602
law 10817
refl 10814
law 10819
subst 10816 10813 10602 10818 10820
addS 10602 0
law 10822
subst 10812 10814 10809 10821 10823
refl 10804
law 10825
subst 10811 10804 10809 10824 10826
= 10593 193
refl 831
law 10829
subst 10828 70 10602 10718 10830
subst 10803 10809 10804 10827 10831
subst 10803 10804 10611 10808 10832
refl 10800
law 10834
subst 10802 831 10611 10833 10835
* 1 10593
= 10607 10837
= 10606 1
+ 3788 51
spec 10667 51 10668
s 3788
+ 3790 51
= 1 10843
= 10843 1
+ 3788 0
s 10846
+ 3790 0
s 10848
= 10849 193
add0 3788
law 10851
refl 10847
law 10853
subst 10850 10846 3788 10852 10854
addS 3788 0
law 10856
subst 10845 10847 10842 10855 10857
refl 10840
law 10859
subst 10844 10840 10842 10858 10860
= 10606 193
refl 836
law 10863
subst 10862 69 3788 3847 10864
subst 10839 10842 10840 10861 10865
subst 10839 10840 10610 10841 10866
refl 837
law 10868
subst 10838 836 10610 10867 10869
subst 10609 10800 10612 10836 10870
subst 10609 10612 10605 10799 10871
subst 10608 837 10605 10872 10869
+ 10604 51
+ 2037 3790
+ 10619 10875
+ 10876 51
= 10877 1
+ 51 10603
+ 10601 10879
+ 10619 231
+ 51 10628
= 10881 10882
* 17 9278
+ 10884 8
+ 10884 1
+ 5 10886
= 10885 10887
all 10888
spec 34 10601 2032
spec 10889 51 10890
spec 10883 10603 10891
+ 10603 51
+ 10601 10893
+ 10875 51
+ 10619 10895
= 10896 10628
= 10895 1
+ 10602 10610
+ 2037 231
= 10900 10644
spec 10636 51 10637
spec 10901 3788 10902
+ 10602 10840
+ 2037 10843
= 10905 10630
refl 10904
law 10907
subst 10906 10840 10610 10841 10908
+ 10875 1
+ 2037 10665
= 10910 10911
+ 1953 5
+ 10913 1
= 10914 10633
all 10915
spec 23 10602 2032
spec 10916 3788 10917
spec 10912 51 10918
subst 10898 10904 10899 10909 10919
subst 10898 10899 10879 10903 10920
refl 10894
law 10922
subst 10897 10893 10879 10921 10923
+ 10876 1
+ 10619 10910
= 10925 10926
+ 10884 5
+ 10928 1
= 10929 10885
all 10930
spec 23 10601 2032
spec 10931 10603 10932
spec 10927 51 10933
subst 10878 10894 10880 10924 10934
subst 10878 10880 10605 10892 10935
s 10604
= 1 10877
+ 10604 0
s 10939
+ 10876 0
s 10941
= 10942 193
add0 10604
law 10944
refl 10940
law 10946
subst 10943 10939 10604 10945 10947
addS 10604 0
law 10949
subst 10878 10940 10937 10948 10950
refl 10874
law 10952
subst 10938 10874 10937 10951 10953
= 10597 193
= 10596 1
* 1 3788
+ 10957 5
+ 1 10958
* 17 10959
* 5 3790
+ 10961 17
+ 5 10962
* 112 10963
= 10964 1
* 17 10958
+ 70 10966
* 112 10962
+ 148 10968
= 10969 1
+ 10602 10966
+ 2037 10968
= 10972 10630
= 10968 1
* 17 10957
+ 10975 69
* 112 10961
+ 10977 314
= 10978 1
+ 10601 69
+ 10619 314
= 10981 10628
refl 10980
law 10983
subst 10982 69 3788 3847 10984
+ 1 314
= 10978 10986
= 10977 1
* 17 3788
* 1 10989
* 5 9962
= 10991 59
= 9962 1
* 3788 17
spec 3856 17 3857
* 69 17
= 9968 3822
refl 10996
law 10998
subst 10997 69 3788 3847 10999
= 1 9968
* 314 1
* 112 70
= 11002 11003
spec 9507 5 9508
spec 11004 17 11005
subst 11001 10996 10989 11006 10999
subst 10993 10996 10994 11000 11007
subst 10993 10994 10600 10995 11008
refl 10990
law 11010
subst 10992 10989 10600 11009 11011
* 10602 3788
spec 10712 3788 10713
* 70 3788
* 148 3790
= 11016 9253
refl 11015
law 11018
subst 11017 70 10602 10718 11019
= 1 11016
spec 3813 3788 10723
subst 11021 11015 10975 11022 11019
subst 10988 11015 11013 11020 11023
subst 10988 11013 10990 11014 11024
subst 10988 10990 10601 11012 11025
refl 10976
law 11027
subst 10987 10975 10601 11026 11028
subst 10979 10980 10617 10985 11029
+ 10961 1
* 112 11031
+ 10977 729
= 11032 11033
spec 9474 10957 9475
spec 11034 5 11035
subst 10974 10976 10617 11030 11036
refl 10971
law 11038
subst 10973 10966 10617 11037 11039
+ 1 10968
= 10969 11041
refl 10967
law 11043
subst 11042 70 10602 10718 11044
subst 10970 10971 10623 11040 11045
spec 9474 1 9475
spec 8637 10958 11047
subst 10965 10967 10623 11046 11048
subst 10965 10623 10604 10639 11049
= 10596 729
= 10595 1
+ 10958 1
+ 10962 5
= 11054 1
+ 10957 13
+ 10961 8
+ 5 11031
= 11057 11058
* 17 9275
+ 11060 8
+ 11060 1
+ 5 11062
= 11061 11063
all 11064
spec 34 10957 2032
spec 11065 1 11066
spec 11059 5 11067
+ 10957 8
+ 10961 18
= 11070 11031
refl 11069
law 11072
subst 11071 8 13 8835 11073
+ 10962 1
+ 10961 25
= 11075 11076
+ 11060 5
+ 11078 1
= 11079 11061
all 11080
spec 23 10957 2032
spec 11081 5 11082
spec 11077 1 11083
subst 11055 11069 11056 11074 11084
subst 11055 11056 10959 11068 11085
= 10595 13
= 10594 1
* 5 10611
* 17 10614
= 11090 1
+ 5 10957
spec 7951 10957 7952
* 5 10602
+ 8621 11094
* 17 2037
+ 8624 11096
= 11097 1
+ 5 11094
+ 17 11096
= 11100 25
= 11096 1
* 64 17
spec 9577 17 9578
* 59 17
* 69 112
= 11106 3822
refl 11105
law 11108
subst 11107 59 64 10693 11109
= 1 11106
spec 84 17 10698
subst 11111 11105 11094 11112 11109
subst 11102 11105 11103 11110 11113
subst 11102 11103 10957 11104 11114
refl 11099
law 11116
subst 11101 11094 10957 11115 11117
+ 1 11096
= 11097 11119
refl 11095
law 11121
subst 11120 8621 5 8647 11122
subst 11098 11099 11092 11118 11123
spec 8654 10602 8655
subst 11091 11095 11092 11124 11125
subst 11091 11092 10958 11093 11126
= 10594 70
refl 832
law 11129
subst 11128 831 10611 10833 11130
subst 11088 11089 10958 11127 11131
refl 833
law 11133
subst 11087 832 10958 11132 11134
subst 11052 11053 10959 11086 11135
refl 834
law 11137
subst 11051 833 10959 11136 11138
subst 10956 10960 10604 11050 11139
refl 835
law 11141
subst 10955 834 10604 11140 11142
subst 10598 10937 10874 10954 11143
subst 10598 10874 10605 10936 11144
subst 10598 10605 837 10873 11145
gen 11146
gen 11147
gen 11148
mp 841 10592 11149
intro 11150
* 5936 5
* 6589 1
s 11153
= 11152 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
= 58 247
imp 11162 89
all 11163
spec 7398 193 2032
spec 528 1 2032
mp 528 11165 11166
imp 965 186
imp 3455 11168
spec 10247 17 10248
spec 11169 112 11170
+ 193 5
= 11172 17
spec 347 5 2032
+ 6 17
= 11175 1
+ 51 13
+ 168 5
= 1 11178
= 11178 1
+ 51 17
+ 11181 5
= 11182 1
+ 51 18
= 11184 231
refl 10104
law 11186
subst 11185 8 13 8835 11187
+ 11181 1
+ 51 25
= 11189 11190
spec 10648 5 10649
spec 11191 1 11192
subst 11183 10104 11177 11188 11193
= 11178 13
= 168 1
+ 5 51
spec 7951 51 7952
+ 17 51
= 1 11199
= 11199 1
+ 5 0
s 11202
+ 17 0
s 11204
= 11205 193
add0 5
law 11207
refl 11203
law 11209
subst 11206 11202 5 11208 11210
addS 5 0
law 11212
subst 11201 11203 6 11211 11213
refl 11197
law 11215
subst 11200 11197 6 11214 11216
subst 11196 11197 3505 11198 11217
refl 7
law 11219
subst 11195 6 3505 11218 11220
subst 11180 10646 11177 11194 11221
subst 11179 7 11177 11222 11220
+ 231 5
spec 10648 1 10649
spec 10647 5 11225
= 11175 42
= 6 1
+ 1 51
spec 15 1 2032
spec 14 51 11230
= 1 11197
= 11197 1
+ 1 0
s 11234
= 11203 193
add0 1
law 11237
refl 11235
law 11239
subst 11236 11234 1 11238 11240
addS 1 0
law 11242
subst 11233 11235 193 11241 11243
refl 11229
law 11245
subst 11232 11229 193 11244 11246
subst 11228 11229 231 11231 11247
refl 11172
law 11249
subst 11227 193 231 11248 11250
subst 11176 11224 11177 11226 11251
subst 11176 11177 7 11223 11252
subst 11176 7 17 2032 11253
mp 11173 11174 11254
intro 11255
mp 349 11171 11256
mp 1391 11257 2032
mp 313 11167 11258
* 7552 5
s 10515
= 11260 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
* 5936 1
* 5935 5935
* 5935 11270
s 11271
= 11269 11272
imp 11273 89
all 11274
= 231 5935
imp 11276 89
all 11277
imp 11278 89
spec 781 809 2032
= 231 253
imp 11281 89
all 11282
imp 11283 89
imp 235 11284
imp 8148 11285
spec 646 168 2032
spec 11286 247 11287
mp 8144 11288 8179
mp 7445 11289 2032
mp 11279 11280 11290
* 248 1001
s 11292
* 11293 5
s 10500
= 11294 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
* 245 17
* 245 7551
* 11303 11304
+ 11305 5
* 7552 11306
= 11307 11261
imp 11308 89
all 11309
imp 11310 89
* 268 5935
* 5272 11312
+ 11313 1
spec 11300 11314 2032
* 5936 11314
* 6589 11313
s 11317
= 11316 11318
spec 11309 11313 2032
= 11307 1
* 5936 11313
+ 11322 11269
* 7552 11305
+ 11324 11260
= 11325 1
+ 11322 11272
* 7551 7551
* 7551 11328
s 11329
+ 11324 11330
= 11331 1
* 918 11313
s 11333
+ 11322 11334
* 6502 11305
s 11336
+ 11324 11337
= 11338 1
+ 5936 918
* 11340 11313
s 11341
+ 7552 6502
* 11343 11305
s 11344
* 1 11305
s 11346
= 11345 11347
= 1 6618
= 6618 1
+ 268 168
* 11351 553
s 11352
+ 245 268
* 11354 590
s 11355
= 11356 1
+ 5935 918
s 11358
= 1 11343
+ 7552 1
+ 7551 1
s 11362
= 11361 11363
spec 11 5935 2032
spec 11364 918 11365
refl 11340
law 11367
subst 11360 11340 11359 11366 11368
= 11356 193
* 11354 1
+ 256 364
= 11371 11372
+ 248 5
* 11374 1
* 248 1
+ 11376 59
= 11375 11377
all 11378
spec 80 268 2032
spec 11379 168 11380
spec 11373 553 11381
refl 11353
law 11383
subst 11370 11352 11358 11382 11384
subst 11357 11359 11340 11369 11385
s 4738
= 6618 11387
+ 268 17
s 11389
= 1 11354
addS 268 17
law 11392
refl 11351
law 11394
subst 11391 11351 11390 11393 11395
= 248 193
+ 245 112
= 1 11398
refl 11389
law 11400
subst 11399 11389 127 2032 11401
refl 245
law 11403
subst 11397 127 11389 11402 11404
subst 8798 11390 11351 11396 11405
refl 6589
law 11407
subst 11388 245 11351 11406 11408
subst 11350 11353 11340 11386 11409
subst 11349 6589 11340 11410 11408
refl 11342
law 11412
subst 11348 11340 6589 11411 11413
+ 11322 11333
s 11415
+ 11324 11336
s 11417
= 11418 193
= 1 11344
* 11343 1
* 7552 1
* 6502 1
+ 11422 11423
= 11421 11424
+ 11293 5
* 11426 1
* 11293 1
+ 11428 59
= 11427 11429
all 11430
spec 80 5936 2032
spec 11431 918 11432
spec 11425 11313 11433
refl 11341
law 11435
subst 11420 11341 11415 11434 11436
refl 11416
law 11438
subst 11419 11415 11341 11437 11439
addS 11322 11333
law 11441
subst 11339 11416 11342 11440 11442
subst 11339 11342 11318 11414 11443
+ 11324 193
= 11331 11445
= 1 11336
= 11336 1
* 168 5272
* 553 11312
* 11449 11450
* 590 11304
* 1 11452
= 11453 11329
* 268 11303
= 1 11455
= 11455 1
* 268 475
* 245 5654
= 11459 256
refl 11458
law 11461
subst 11460 475 553 2032 11462
+ 10961 2037
+ 3788 11464
+ 5 11465
= 1 11459
= 11459 1
+ 5 3788
* 9416 11469
* 2717 9257
= 11471 1
+ 11469 11464
+ 9257 1
+ 17 10665
= 11474 11475
spec 8528 3788 8529
spec 11476 11464 11477
* 51 11469
* 112 11469
+ 11479 11480
* 51 9257
* 127 9257
+ 11482 11483
= 11484 1
+ 11469 11480
+ 9257 11483
= 11487 11474
= 11483 1
+ 2037 10961
+ 1 1953
= 1954 11491
spec 15 2037 2032
spec 11492 10961 11493
* 112 3788
+ 148 11495
* 127 3790
+ 146 11497
= 11498 1
+ 2037 11495
+ 1953 11497
= 11501 1954
= 11497 1
* 5 314
* 17 274
= 11505 70
refl 11504
law 11507
subst 11506 314 3790 9668 11508
* 2037 17
* 1953 1
* 17 2894
= 11511 11512
spec 3814 112 3815
spec 11513 17 11514
* 148 17
* 146 112
= 11517 3822
refl 11516
law 11519
subst 11518 148 2037 10003 11520
= 1 11517
* 146 1
* 127 70
= 11523 11524
spec 9978 5 9979
spec 11525 17 11526
subst 11522 11516 11495 11527 11520
subst 11503 11516 11510 11521 11528
subst 11503 11510 11504 11515 11529
subst 11503 11504 10961 11509 11530
refl 11500
law 11532
subst 11502 11495 10961 11531 11533
+ 1 11497
= 11498 11535
refl 11496
law 11537
subst 11536 148 2037 10003 11538
subst 11499 11500 11490 11534 11539
* 127 25
+ 146 2894
= 11541 11542
* 247 8
+ 3818 8785
= 11544 11545
all 11546
spec 74 112 2032
spec 11547 5 11548
spec 11543 3788 11549
subst 11489 11496 11490 11540 11550
subst 11489 11490 11464 11494 11551
refl 11486
law 11553
subst 11488 11480 11464 11552 11554
+ 1 11483
= 11484 11556
= 11482 1
* 51 3788
+ 456 11559
+ 5830 10048
= 11561 1
+ 5 11559
+ 17 10048
= 11564 25
spec 56 3788 2032
refl 11563
law 11567
subst 11565 11559 3788 11566 11568
+ 1 10048
= 11561 11570
refl 11560
law 11572
subst 11571 456 5 10062 11573
subst 11562 11563 11469 11569 11574
spec 10069 3788 10075
subst 11558 11560 11469 11575 11576
refl 11481
law 11578
subst 11557 11479 11469 11577 11579
subst 11485 11486 11473 11555 11580
spec 10170 11469 10171
subst 11472 11481 11473 11581 11582
subst 11472 11473 11466 11478 11583
* 9416 475
* 2717 5654
= 11586 10168
= 5654 1
* 11181 5
* 9416 17
= 11590 1
+ 456 69
+ 5830 314
= 11593 1
+ 5 69
+ 17 314
= 11596 25
refl 11595
law 11598
subst 11597 69 3788 3847 11599
= 11593 10986
refl 11592
law 11602
subst 11601 456 5 10062 11603
subst 11594 11595 11469 11600 11604
= 10149 10152
spec 8791 17 8792
spec 11606 5 11607
subst 11591 11592 11469 11605 11608
= 5654 10602
= 268 1
spec 7048 51 7049
= 1 9622
= 9622 1
= 9627 193
add0 17
law 11616
refl 11205
law 11618
subst 11615 11204 17 11617 11619
addS 17 0
law 11621
subst 11614 11205 168 11620 11622
refl 11199
law 11624
subst 11613 11199 168 11623 11625
subst 11611 11199 11181 11612 11626
refl 475
law 11628
subst 11610 168 11181 11627 11629
subst 11588 11589 11469 11609 11630
refl 11585
law 11632
subst 11587 475 11469 11631 11633
* 1 5654
= 11459 11635
subst 11636 268 9416 9640 11462
subst 11468 11585 11470 11634 11637
subst 11468 11470 11466 11584 11638
subst 11467 11458 11466 11639 11462
+ 5 2037
* 11181 11641
+ 17 1953
* 9416 11643
= 11644 1
+ 3788 10961
+ 11641 11646
+ 3790 11060
+ 11643 11648
= 11649 1
+ 2037 11646
+ 5 11651
+ 1953 11648
+ 17 11653
= 11654 25
= 11653 1
+ 3788 11490
+ 1953 11060
+ 3790 11658
= 11659 10665
refl 11657
law 11661
subst 11660 11490 11464 11494 11662
+ 1953 10665
+ 3790 1954
= 11664 11665
+ 1967 8
+ 5 1968
= 11667 11668
all 11669
spec 34 2037 2032
spec 11670 3788 11671
spec 11666 10961 11672
subst 11656 11657 11465 11663 11673
refl 11652
law 11675
subst 11655 11651 11465 11674 11676
+ 11643 1
+ 17 1954
= 11678 11679
spec 8528 2037 8529
spec 11680 11646 11681
subst 11650 11652 11466 11677 11682
* 51 11641
* 17 11641
+ 11684 11685
* 51 11643
* 112 11643
+ 11687 11688
= 11689 1
+ 11641 11685
+ 11643 11688
= 11692 11678
= 11688 1
+ 69 11096
* 112 1953
+ 314 11696
= 11697 1
+ 3788 11096
+ 3790 11696
= 11700 10665
= 11696 1
* 3788 112
spec 3856 112 3857
* 314 127
= 11705 9119
refl 11106
law 11707
subst 11706 69 3788 3847 11708
= 1 11705
spec 11004 112 11005
subst 11710 11106 11096 11711 11708
subst 11702 11106 11703 11709 11712
subst 11702 11703 10961 11704 11713
refl 11699
law 11715
subst 11701 11096 10961 11714 11716
+ 1 11696
= 11697 11718
refl 11695
law 11720
subst 11719 69 3788 3847 11721
subst 11698 11699 11646 11717 11722
* 112 25
+ 314 729
= 11724 11725
spec 9474 5 9475
spec 11726 2037 11727
subst 11694 11695 11646 11723 11728
refl 11691
law 11730
subst 11693 11685 11646 11729 11731
+ 1 11688
= 11689 11733
= 11687 1
+ 456 10766
* 51 1953
+ 5830 11737
= 11738 1
+ 5 10766
+ 17 11737
= 11741 25
spec 56 2037 2032
refl 11740
law 11744
subst 11742 10766 2037 11743 11745
+ 1 11737
= 11738 11747
refl 11736
law 11749
subst 11748 456 5 10062 11750
subst 11739 11740 11641 11746 11751
spec 10069 2037 10075
subst 11735 11736 11641 11752 11753
refl 11686
law 11755
subst 11734 11684 11641 11754 11756
subst 11690 11691 11647 11732 11757
spec 11606 11641 11607
subst 11645 11686 11647 11758 11759
subst 11645 11647 11466 11683 11760
* 11181 5272
* 9416 11303
= 11763 10149
= 11303 1
* 9416 5
* 2717 17
= 11767 1
+ 456 148
+ 5830 146
= 11770 1
+ 5 148
+ 17 146
= 11773 25
refl 11772
law 11775
subst 11774 148 2037 10003 11776
+ 1 146
= 11770 11778
refl 11769
law 11780
subst 11779 456 5 10062 11781
subst 11771 11772 11641 11777 11782
spec 10170 5 10171
subst 11768 11769 11641 11783 11784
= 11303 10602
refl 5272
law 11787
subst 11786 268 9416 9640 11788
subst 11765 11766 11641 11785 11789
refl 11762
law 11791
subst 11764 5272 11641 11790 11792
* 1 11303
= 11455 11794
refl 11449
law 11796
subst 11795 168 11181 11627 11797
subst 11457 11762 11642 11793 11798
subst 11457 11642 11466 11761 11799
subst 11457 11466 11458 11640 11800
subst 11457 11458 5935 11463 11801
subst 11456 11449 5935 11802 11797
* 7551 1
= 11804 11329
= 1 11452
= 11452 1
* 553 268
* 11808 5935
* 590 245
* 11810 7551
* 1 7551
= 11811 11812
spec 4752 268 4753
refl 11809
law 11815
subst 11813 11808 5935 11814 11816
= 1 11811
* 11810 1
* 590 256
= 11819 11820
spec 4783 268 4784
spec 11821 5935 11822
subst 11818 11809 11450 11823 11816
subst 11807 11809 11270 11817 11824
refl 11450
law 11826
subst 11806 11450 11270 11825 11827
refl 11271
law 11829
subst 11805 11270 11450 11828 11830
subst 11454 5935 11449 11803 11831
* 11303 1
* 6502 11833
* 11455 3771
= 11834 11835
* 6548 59
* 1001 1
* 253 11838
= 11837 11839
all 11840
* 248 17
* 11842 59
* 598 70
= 11843 11844
all 11845
all 11846
spec 788 168 2032
spec 11847 553 11848
spec 11841 5272 11849
spec 11836 11312 11850
subst 11448 11451 11271 11832 11851
refl 11333
law 11853
subst 11447 11333 11271 11852 11854
refl 11327
law 11856
subst 11446 11271 11333 11855 11857
subst 11332 11335 11318 11444 11858
+ 11324 1
= 11325 11860
refl 11323
law 11862
subst 11861 11269 11272 2032 11863
subst 11326 11327 11318 11859 11864
+ 11305 1
* 7552 11866
+ 11324 11422
= 11867 11868
* 11293 8
+ 11294 11428
= 11870 11871
all 11872
spec 74 5936 2032
spec 11873 11313 11874
spec 11869 1 11875
subst 11321 11323 11318 11865 11876
mp 11319 11320 11877
intro 11878
mp 11311 11315 11879
intro 11880
mp 11302 2032 11881
intro 11882
gen 11883
mp 11275 11291 11884
intro 11885
dne 11886
mp 11268 2032 11887
intro 11888
gen 11889
mp 11164 11259 11890
intro 11891
dne 11892
mp 11161 2032 11893
intro 11894
gen 11895
mp 240 2032 11896
intro 11897
dne 11898
intro 11899
intro 11900
intro 11901
intro 11902
gen 11903
gen 11904
gen 11905
gen 11906
mp 830 11151 11907
intro 11908
* 274 69
= 11910 1
* 112 83
* 112 69
* 127 11913
= 11914 1
* 112 9576
* 146 148
= 1 11917
spec 11525 70 11526
refl 784
law 11920
subst 11918 784 11916 11919 11921
= 11914 2894
= 11913 1
* 17 148
= 1 11925
= 11925 1
= 11925 70
refl 9576
law 11929
subst 11928 70 10602 10718 11930
subst 11927 11094 10957 11115 11931
subst 11926 9576 10957 11932 11930
* 17 64
= 11495 1
* 1 69
= 11504 59
refl 11936
law 11938
subst 11937 69 3788 3847 11939
* 10602 5
spec 10712 5 10713
* 70 5
= 11516 10602
refl 11943
law 11945
subst 11944 70 10602 10718 11946
= 1 11516
spec 3813 5 10723
subst 11948 11943 11934 11949 11946
subst 11935 11943 11941 11947 11950
subst 11935 11941 11936 11942 11951
subst 11935 11936 10957 11940 11952
= 11913 729
refl 83
law 11955
subst 11954 59 64 10693 11956
subst 11924 11934 10957 11953 11957
subst 11924 10957 9576 11933 11958
refl 11912
law 11960
subst 11923 83 9576 11959 11961
subst 11915 11916 784 11922 11962
spec 9977 59 9980
subst 11911 11912 784 11963 11964
gen 11965
gen 11966
gen 11967
gen 11968
mp 789 11909 11969
intro 11970
spec 236 1 2032
mp 235 11972 2032
* 17 10599
s 11974
= 625 11975
imp 11976 89
all 11977
imp 11978 89
s 59
* 6 11980
= 11981 776
spec 11977 11980 2032
s 64
* 193 11984
* 1 1
* 1 11986
s 11987
= 11985 11988
subst 2831 5 193 2032 2892
* 6 5
s 11991
* 6180 11992
= 11993 1
+ 11986 11987
+ 11986 11995
+ 11986 11996
+ 1 11997
+ 1 11998
+ 1 11999
+ 51 12000
+ 51 12001
* 193 193
* 193 12003
s 12004
* 6 6
* 6 12006
s 12007
= 1 12008
= 12008 1
+ 12001 51
+ 774 775
+ 774 12012
+ 774 12013
+ 5 12014
+ 5 12015
+ 5 12016
+ 51 12017
+ 12018 51
= 12019 1
+ 12000 51
+ 51 12021
+ 12017 51
+ 51 12023
= 12024 231
= 12023 1
+ 51 11999
+ 1 12027
spec 10105 11999 10107
+ 11999 51
+ 1 12030
+ 12016 51
+ 5 12032
= 12033 8
= 12032 1
+ 51 11998
+ 1 12036
spec 10105 11998 10107
+ 11998 51
+ 1 12039
+ 12015 51
+ 5 12041
= 12042 8
= 12041 1
+ 51 11997
+ 1 12045
spec 10105 11997 10107
+ 11997 51
+ 1 12048
+ 12014 51
+ 5 12050
= 12051 8
= 12050 1
+ 51 11996
+ 11986 12054
+ 774 231
+ 774 1
+ 51 12057
= 12056 12058
+ 10599 8
+ 10599 1
+ 5 12061
= 12060 12062
all 12063
spec 34 11986 2032
spec 12064 51 12065
spec 12059 11996 12066
+ 11996 51
+ 11986 12068
+ 12013 51
+ 774 12070
= 12071 12057
= 12070 1
+ 51 11995
+ 11986 12074
spec 12059 11995 12066
+ 11995 51
+ 11986 12077
+ 12012 51
+ 774 12079
= 12080 12057
= 12079 1
+ 51 11987
+ 11986 12083
spec 12059 11987 12066
+ 11987 51
+ 11986 12086
+ 775 51
+ 774 12088
= 12089 12057
+ 775 1
+ 1 775
= 12091 12092
spec 15 11987 2032
spec 12093 51 12094
refl 12087
law 12096
subst 12090 12086 12083 12095 12097
+ 12012 1
+ 774 12091
= 12099 12100
+ 10599 5
+ 12102 1
= 12103 12060
all 12104
spec 23 11986 2032
spec 12105 11987 12106
spec 12101 51 12107
subst 12082 12087 12084 12098 12108
subst 12082 12084 12074 12085 12109
refl 12078
law 12111
subst 12081 12077 12074 12110 12112
+ 12013 1
+ 774 12099
= 12114 12115
spec 12105 11995 12106
spec 12116 51 12117
subst 12073 12078 12075 12113 12118
subst 12073 12075 12054 12076 12119
refl 12069
law 12121
subst 12072 12068 12054 12120 12122
+ 12014 1
+ 774 12114
= 12124 12125
spec 12105 11996 12106
spec 12126 51 12127
subst 12053 12069 12055 12123 12128
subst 12053 12055 12045 12067 12129
refl 12049
law 12131
subst 12052 12048 12045 12130 12132
+ 12015 1
+ 5 12124
= 12134 12135
spec 22 11997 8570
spec 12136 51 12137
subst 12044 12049 12046 12133 12138
subst 12044 12046 12036 12047 12139
refl 12040
law 12141
subst 12043 12039 12036 12140 12142
+ 12016 1
+ 5 12134
= 12144 12145
spec 22 11998 8570
spec 12146 51 12147
subst 12035 12040 12037 12143 12148
subst 12035 12037 12027 12038 12149
refl 12031
law 12151
subst 12034 12030 12027 12150 12152
+ 12017 1
+ 5 12144
= 12154 12155
spec 22 11999 8570
spec 12156 51 12157
subst 12026 12031 12028 12153 12158
subst 12026 12028 12001 12029 12159
refl 12022
law 12161
subst 12025 12021 12001 12160 12162
+ 12018 1
+ 51 12154
= 12164 12165
spec 10648 12000 10649
spec 12166 51 12167
subst 12020 12022 12002 12163 12168
s 12001
= 1 12019
+ 12001 0
s 12172
+ 12018 0
s 12174
= 12175 193
add0 12001
law 12177
refl 12173
law 12179
subst 12176 12172 12001 12178 12180
addS 12001 0
law 12182
subst 12020 12173 12170 12181 12183
refl 12011
law 12185
subst 12171 12011 12170 12184 12186
= 12008 193
= 12007 1
+ 1 11986
+ 1 12190
+ 51 12191
* 231 12192
+ 5 774
+ 5 12194
+ 51 12195
* 3505 12196
= 12197 1
+ 1 11996
+ 12192 12199
+ 5 12013
+ 12196 12201
= 12202 1
+ 12191 12199
+ 51 12204
+ 12195 12201
+ 51 12206
= 12207 231
= 12206 1
+ 12190 12199
+ 1 12210
+ 12194 12201
+ 5 12212
= 12213 8
= 12212 1
+ 11986 12199
+ 1 12216
+ 774 12201
+ 5 12218
= 12219 8
+ 774 8
+ 5 12057
= 12221 12222
spec 12064 1 12065
spec 12223 11996 12224
refl 12217
law 12226
subst 12220 12216 11998 12225 12227
+ 12194 1
= 12229 12222
spec 22 11986 8570
spec 12230 12199 12231
subst 12215 12217 11999 12228 12232
refl 12211
law 12234
subst 12214 12210 11999 12233 12235
+ 12195 1
+ 5 12229
= 12237 12238
spec 22 12190 8570
spec 12239 12199 12240
subst 12209 12211 12000 12236 12241
refl 12205
law 12243
subst 12208 12204 12000 12242 12244
+ 12196 1
+ 51 12237
= 12246 12247
spec 10648 12191 10649
spec 12248 12199 12249
subst 12203 12205 12001 12245 12250
* 51 12192
* 1 12192
+ 12252 12253
* 51 12196
* 5 12196
+ 12255 12256
= 12257 1
+ 12192 12253
+ 12196 12256
= 12260 12246
= 12256 1
* 1 12191
+ 52 12263
* 5 12195
+ 8621 12265
= 12266 1
+ 1 12263
+ 5 12265
= 12269 8
= 12265 1
* 1 12190
+ 11986 12272
* 5 12194
+ 774 12274
= 12275 12057
* 5 8
+ 774 59
= 12277 12278
spec 73 1 8675
spec 12279 11986 12280
refl 12273
law 12282
subst 12276 12272 11995 12281 12283
spec 12279 12190 12280
subst 12271 12273 11996 12284 12285
refl 12268
law 12287
subst 12270 12263 11996 12286 12288
+ 1 12265
= 12266 12290
refl 12264
law 12292
subst 12291 52 1 8683 12293
subst 12267 12268 12199 12289 12294
spec 8690 12191 8691
subst 12262 12264 12199 12295 12296
refl 12259
law 12298
subst 12261 12253 12199 12297 12299
+ 1 12256
= 12257 12301
= 12255 1
* 51 12191
+ 10763 12304
* 51 12195
+ 10763 12306
= 12307 1
+ 51 12304
+ 51 12306
= 12310 231
= 12306 1
* 51 12190
+ 55 12313
* 51 12194
+ 456 12315
= 12316 1
+ 1 12313
+ 5 12315
= 12319 8
= 12315 1
* 51 11986
+ 55 12322
* 51 774
+ 456 12324
= 12325 1
+ 1 12322
+ 5 12324
= 12328 8
spec 56 11986 2032
refl 12327
law 12331
subst 12329 12322 11986 12330 12332
+ 1 12324
= 12325 12334
refl 12323
law 12336
subst 12335 55 1 9184 12337
subst 12326 12327 12190 12333 12338
spec 10073 1 10074
spec 10072 11986 12340
subst 12321 12323 12190 12339 12341
refl 12318
law 12343
subst 12320 12313 12190 12342 12344
+ 1 12315
= 12316 12346
refl 12314
law 12348
subst 12347 55 1 9184 12349
subst 12317 12318 12191 12345 12350
spec 10072 12190 12340
subst 12312 12314 12191 12351 12352
refl 12309
law 12354
subst 12311 12304 12191 12353 12355
+ 1 12306
= 12307 12357
refl 12305
law 12359
subst 12358 10763 51 10778 12360
subst 12308 12309 12192 12356 12361
spec 10785 12191 10786
subst 12303 12305 12192 12362 12363
refl 12254
law 12365
subst 12302 12252 12192 12364 12366
subst 12258 12259 12200 12300 12367
spec 8791 1 8792
spec 8790 12192 12369
subst 12198 12254 12200 12368 12370
subst 12198 12200 12001 12251 12371
* 231 12003
* 3505 12006
= 12374 8788
= 12006 1
* 231 231
* 3505 3505
= 12378 1
+ 231 12190
spec 10647 12190 11225
* 1 231
+ 10783 12382
* 51 3505
* 5 3505
+ 12384 12385
= 12386 1
+ 231 12382
+ 3505 12385
= 12389 10646
= 12385 1
+ 52 11986
+ 8621 774
+ 1 774
= 12393 12394
refl 12392
law 12396
subst 12395 52 1 8683 12397
spec 8690 1 8691
subst 12391 12392 12190 12398 12399
refl 12388
law 12401
subst 12390 12382 12190 12400 12402
+ 1 12385
= 12386 12404
= 12384 1
+ 10763 456
= 12407 1
+ 51 55
+ 51 456
= 12410 231
refl 12409
law 12412
subst 12411 55 1 9184 12413
+ 1 456
= 12407 12415
refl 10784
law 12417
subst 12416 10763 51 10778 12418
subst 12408 12409 231 12414 12419
spec 10785 1 10786
subst 12406 10784 231 12420 12421
refl 12383
law 12423
subst 12405 10783 231 12422 12424
subst 12387 12388 12380 12403 12425
spec 8790 231 12369
subst 12379 12383 12380 12426 12427
subst 12379 12380 12192 12381 12428
* 231 193
* 3505 6
= 12431 8788
refl 12430
law 12433
subst 12432 193 231 11248 12434
* 1 6
= 12006 12436
refl 12003
law 12438
subst 12437 193 231 11248 12439
subst 12376 12430 12377 12435 12440
subst 12376 12377 12192 12429 12441
refl 12373
law 12443
subst 12375 12003 12192 12442 12444
* 1 12006
= 12007 12446
refl 12004
law 12448
subst 12447 193 231 11248 12449
subst 12189 12373 12193 12445 12450
subst 12189 12193 12001 12372 12451
refl 12005
law 12453
subst 12188 12004 12001 12452 12454
subst 12010 12170 12011 12187 12455
subst 12010 12011 12002 12169 12456
subst 12009 12005 12002 12457 12454
+ 51 231
+ 51 12190
* 12459 12460
+ 51 3505
+ 51 12194
* 12462 12463
= 12464 1
+ 1 12199
+ 51 12466
+ 12460 12467
+ 5 12201
+ 51 12469
+ 12463 12470
= 12471 1
+ 12190 12467
+ 51 12473
+ 12194 12470
+ 51 12475
= 12476 231
= 12475 1
+ 11986 12467
+ 1 12479
+ 774 12470
+ 5 12481
= 12482 8
= 12481 1
+ 11986 12466
+ 51 12485
+ 774 12469
+ 51 12487
= 12488 231
= 12487 1
spec 12223 12199 12224
subst 12490 12217 11999 12228 12491
refl 12486
law 12493
subst 12489 12485 11999 12492 12494
spec 12059 12466 12066
subst 12484 12486 12027 12495 12496
refl 12480
law 12498
subst 12483 12479 12027 12497 12499
spec 12230 12467 12231
subst 12478 12480 12028 12500 12501
subst 12478 12028 12001 12029 12502
refl 12474
law 12504
subst 12477 12473 12001 12503 12505
+ 12463 1
+ 51 12229
= 12507 12508
spec 10648 12190 10649
spec 12509 12467 12510
subst 12472 12474 12002 12506 12511
* 51 12460
* 231 12460
+ 12513 12514
* 51 12463
* 3505 12463
+ 12516 12517
= 12518 1
+ 12460 12514
+ 12463 12517
= 12521 12507
= 12517 1
+ 1 11995
+ 12460 12524
+ 5 12012
+ 12463 12526
= 12527 1
+ 12190 12524
+ 51 12529
+ 12194 12526
+ 51 12531
= 12532 231
= 12531 1
+ 11986 12524
+ 1 12535
+ 774 12526
+ 5 12537
= 12538 8
spec 12223 11995 12224
refl 12536
law 12541
subst 12539 12535 12199 12540 12542
spec 12230 12524 12231
subst 12534 12536 12466 12543 12544
refl 12530
law 12546
subst 12533 12529 12466 12545 12547
spec 12509 12524 12510
subst 12528 12530 12467 12548 12549
* 1 12460
+ 12513 12551
* 5 12463
+ 12516 12553
= 12554 1
+ 12460 12551
+ 12463 12553
= 12557 12507
= 12553 1
+ 52 12272
+ 8621 12274
= 12561 1
+ 1 12272
+ 5 12274
= 12564 8
refl 12563
law 12566
subst 12565 12272 11995 12281 12567
+ 1 12274
= 12561 12569
refl 12560
law 12571
subst 12570 52 1 8683 12572
subst 12562 12563 12524 12568 12573
spec 8690 12190 8691
subst 12559 12560 12524 12574 12575
refl 12556
law 12577
subst 12558 12551 12524 12576 12578
+ 1 12553
= 12554 12580
= 12516 1
+ 10763 12313
+ 10763 12315
= 12584 1
+ 51 12313
+ 51 12315
= 12587 231
refl 12586
law 12589
subst 12588 12313 12190 12342 12590
= 12584 12346
refl 12583
law 12593
subst 12592 10763 51 10778 12594
subst 12585 12586 12460 12591 12595
spec 10785 12190 10786
subst 12582 12583 12460 12596 12597
refl 12552
law 12599
subst 12581 12513 12460 12598 12600
subst 12555 12556 12525 12579 12601
spec 8790 12460 12369
subst 12523 12552 12525 12602 12603
subst 12523 12525 12467 12550 12604
refl 12520
law 12606
subst 12522 12514 12467 12605 12607
+ 1 12517
= 12518 12609
refl 12515
law 12611
subst 12610 12513 12460 12598 12612
subst 12519 12520 12468 12608 12613
* 12462 1
+ 55 8788
= 12615 12616
spec 8791 231 8792
spec 12617 12460 12618
subst 12465 12515 12468 12614 12619
subst 12465 12468 12002 12512 12620
* 193 1
s 12622
* 12459 12623
* 12462 11992
= 12625 12615
= 11992 1
+ 12190 51
+ 12194 51
= 12629 1
+ 51 11986
+ 1 12631
spec 10105 11986 10107
+ 11986 51
+ 1 12634
+ 774 51
+ 5 12636
= 12637 8
= 12057 12394
spec 15 11986 2032
spec 12639 51 12640
refl 12635
law 12642
subst 12638 12634 12631 12641 12643
spec 12230 51 12231
subst 12630 12635 12632 12644 12645
subst 12630 12632 12460 12633 12646
s 12190
= 1 12629
+ 12190 0
s 12650
+ 12194 0
s 12652
= 12653 193
add0 12190
law 12655
refl 12651
law 12657
subst 12654 12650 12190 12656 12658
addS 12190 0
law 12660
subst 12630 12651 12648 12659 12661
refl 12628
law 12663
subst 12649 12628 12648 12662 12664
= 11992 193
= 11991 1
* 231 1
* 3505 5
= 12669 1
+ 55 11986
+ 456 774
= 12672 12394
refl 12671
law 12674
subst 12673 55 1 9184 12675
spec 8790 1 12369
subst 12670 12671 12190 12676 12677
= 11991 64
refl 12622
law 12680
subst 12679 193 231 11248 12681
subst 12667 12668 12190 12678 12682
refl 12623
law 12684
subst 12666 12622 12190 12683 12685
subst 12627 12648 12628 12665 12686
subst 12627 12628 12460 12647 12687
refl 12624
law 12689
subst 12626 12623 12460 12688 12690
* 1 11992
= 11993 12692
s 193
= 6180 1
+ 231 51
+ 3505 51
= 12697 1
+ 51 11229
+ 51 11197
= 12700 231
refl 12699
law 12702
subst 12701 11229 231 11231 12703
spec 10647 51 11225
subst 12698 12699 12459 12704 12705
s 231
= 1 12697
+ 231 0
s 12709
+ 3505 0
s 12711
= 12712 193
add0 231
law 12714
refl 12710
law 12716
subst 12713 12709 231 12715 12717
addS 231 0
law 12719
subst 12698 12710 12707 12718 12720
refl 12696
law 12722
subst 12708 12696 12707 12721 12723
= 6180 193
refl 12694
law 12726
subst 12725 193 231 11248 12727
subst 12695 12707 12696 12724 12728
subst 12695 12696 12459 12706 12729
* 12694 12623
refl 12731
law 12732
subst 12693 12694 12459 12730 12733
subst 11994 12624 12461 12691 12734
subst 11994 12461 12002 12621 12735
subst 11994 12002 12005 12458 12736
subst 11989 193 5 11990 12737
mp 11982 11983 12738
intro 12739
mp 11979 2032 12740
intro 12741
gen 12742
mp 196 11973 12743
intro 12744
dne 12745
intro 12746
gen 12747
mp 782 11971 12748
intro 12749
= 8 268
imp 12751 89
all 12752
imp 12753 89
imp 12754 759
imp 235 12755
all 12756
imp 12757 763
imp 12758 89
imp 12759 89
imp 235 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 771 12765
all 12766
imp 216 89
all 12768
imp 12769 89
imp 12770 759
imp 235 12771
all 12772
imp 12773 200
imp 12774 89
imp 12775 89
imp 235 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
ind 771
= 59 168
imp 12783 89
all 12784
imp 12785 89
imp 12770 12786
imp 235 12787
all 12788
imp 102 89
imp 12789 12790
imp 12791 89
imp 12792 89
imp 528 12793
imp 12794 89
spec 12779 193 2032
mp 528 2032 11166
= 231 0
imp 12798 89
all 12799
imp 12800 89
spec 181 0 2032
imp 108 235
imp 639 12803
all 12804
spec 125 51 2032
spec 12805 1 12806
spec 12804 0 12807
mp 235 12808 2032
mp 12770 12809 2032
mp 12801 12802 12810
intro 12811
dne 12812
intro 12813
intro 12814
gen 12815
mp 12789 2032 12816
mp 102 12817 7920
intro 12818
mp 12792 12797 12819
intro 12820
mp 12795 12796 12821
intro 12822
mp 12781 12782 12823
= 8 245
imp 12825 89
all 12826
imp 12827 89
imp 12828 759
imp 235 12829
all 12830
imp 965 89
imp 12831 12832
imp 12833 89
imp 12834 89
imp 235 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
* 5 168
= 231 12841
imp 12842 89
all 12843
imp 12844 89
* 17 268
= 59 12846
imp 12847 89
all 12848
imp 12849 89
imp 12754 12850
imp 235 12851
all 12852
= 113 12841
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 12853 12858
imp 12859 89
imp 12860 89
imp 12845 12861
imp 12862 89
spec 12838 12436 2032
= 231 168
imp 12865 89
all 12866
imp 12867 89
spec 646 1 2032
spec 645 6 12869
mp 235 12870 2032
spec 528 5 2032
mp 12868 12871 12872
mp 12845 2032 12873
= 1 168
imp 12875 89
= 70 112
imp 12877 89
all 12878
imp 12879 89
= 70 148
imp 12881 89
all 12882
imp 12883 89
imp 12880 12884
spec 740 1 2032
spec 739 5 12886
spec 12885 168 12887
imp 797 845
imp 235 12889
spec 12890 1 2032
mp 235 12891 2032
spec 742 17 10481
spec 209 168 10479
mp 12754 12894 2032
mp 12876 12895 2032
mp 376 12893 12896
mp 755 12892 12897
mp 759 12888 12898
mp 12850 2032 12899
intro 12900
= 64 12841
spec 12848 5 2032
= 10602 12846
subst 2896 1 168 2032 3030
* 1 268
= 364 12906
spec 66 168 2032
spec 12907 5 12908
subst 12904 168 1 12905 12909
mp 12902 12903 12910
intro 12911
mp 12850 2032 12912
intro 12913
mp 12876 12901 12914
intro 12915
dne 12916
intro 12917
intro 12918
gen 12919
mp 12853 2032 12920
= 8 12841
imp 12922 89
all 12923
imp 12924 89
spec 7041 1 7042
spec 8089 12436 12926
mp 121 12927 2032
spec 750 1 2032
spec 749 6 12929
mp 12868 12930 12872
mp 12925 12928 12931
mp 12857 12921 12932
intro 12933
mp 12860 12874 12934
intro 12935
mp 12863 12864 12936
intro 12937
intro 12938
mp 121 2032 2032
intro 12940
intro 12941
mp 764 2032 12942
intro 12943
dne 12944
mp 121 12939 12945
intro 12946
mp 762 2032 2032
intro 12948
intro 12949
mp 764 2032 12950
intro 12951
dne 12952
mp 762 12947 12953
intro 12954
mp 765 2032 2032
intro 12956
intro 12957
mp 767 2032 12958
intro 12959
dne 12960
mp 765 12955 12961
intro 12962
mp 767 2032 7215
intro 12964
dne 12965
mp 235 12963 12966
intro 12967
mp 768 12968 2032
mp 12840 2032 12969
intro 12970
gen 12971
mp 770 2032 12972
intro 12973
dne 12974
intro 12975
gen 12976
mp 12767 12824 12977
gen 12978
mp 773 12750 12979
intro 12980
+ 8624 1
= 12982 69
imp 12983 89
all 12984
imp 12985 89
= 25 8624
imp 12987 89
all 12988
imp 12989 89
= 113 9461
imp 12991 89
all 12992
imp 12993 89
+ 9461 1
= 12995 5
imp 12996 89
all 12997
imp 12998 89
imp 12999 121
imp 12994 13000
spec 8090 8621 8091
spec 13001 59 13002
= 5 8621
imp 291 121
spec 110 5 2032
spec 13005 8621 13006
= 1 8624
refl 8621
law 13009
subst 13008 8621 5 8647 13010
mp 13004 13007 13011
mp 12990 13003 13012
= 12995 148
imp 13014 89
all 13015
imp 13016 89
imp 235 13017
imp 10292 13018
= 147 284
imp 13020 89
all 13021
imp 13022 89
imp 108 13023
imp 8140 13024
all 13025
= 1862 112
imp 13027 89
all 13028
imp 13029 89
+ 3793 1
= 13031 148
imp 13032 89
all 13033
imp 13034 89
imp 108 13035
imp 13030 13036
all 13037
all 13038
spec 157 5 2032
spec 13039 5 13040
spec 13026 51 13041
spec 13019 1 13042
mp 7246 13043 7248
mp 235 13044 2032
mp 12986 13013 13045
intro 13046
gen 13047
gen 13048
mp 751 12981 13049
intro 13050
+ 11199 1
= 13052 11197
imp 13053 89
all 13054
imp 13055 89
= 9340 18
imp 13057 89
all 13058
imp 13059 89
imp 13060 3460
all 13061
spec 166 5 2032
spec 13062 1 13063
spec 164 51 13064
= 169 11197
imp 13066 89
all 13067
imp 13068 89
= 13052 168
imp 13070 89
all 13071
imp 13072 89
+ 9622 1
= 13074 268
imp 13075 89
all 13076
imp 13077 89
= 13074 5
imp 13079 89
all 13080
imp 13081 89
imp 5921 13082
imp 13078 13083
+ 8799 1
= 13085 17
imp 13086 89
all 13087
imp 13088 89
= 13085 5
imp 13090 89
all 13091
imp 13092 89
imp 108 13093
imp 13089 13094
all 13095
spec 125 11197 2032
spec 13096 6 13097
spec 13084 11229 13098
= 11197 6
imp 11201 13082
spec 110 11197 2032
spec 13101 6 13102
refl 6
law 13104
subst 12875 6 3505 11218 13105
subst 11201 3505 6 13106 11198
mp 13100 13103 13107
mp 13073 13099 13108
= 7 11197
imp 13110 89
all 13111
imp 13112 89
= 269 168
imp 13114 89
all 13115
imp 13116 89
imp 186 5921
imp 13117 13118
spec 7309 193 7310
spec 13119 11229 13120
mp 173 13121 2032
= 193 11229
imp 11228 186
spec 110 193 2032
spec 13124 11229 13125
subst 11232 11229 231 11231 11246
subst 11228 231 11229 13127 11248
mp 13123 13126 13128
mp 13113 13122 13129
mp 13069 13109 13130
mp 13056 13065 13131
intro 13132
gen 13133
gen 13134
mp 744 13051 13135
intro 13136
= 2894 314
imp 13138 89
all 13139
imp 13140 89
* 112 64
= 13142 69
spec 13139 64 2032
* 127 3788
= 13145 1
* 729 5
* 284 17
= 13148 10602
refl 13147
law 13150
subst 13149 729 17 2032 13151
= 1 13148
spec 9978 1 9979
spec 9506 5 13154
subst 13153 13147 13142 13155 13151
subst 13146 13147 69 13152 13156
mp 13143 13144 13157
intro 13158
mp 13141 2032 13159
intro 13160
gen 13161
mp 732 2032 13162
intro 13163
dne 13164
intro 13165
gen 13166
gen 13167
gen 13168
mp 741 13137 13169
intro 13170
= 51 463
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 461 13176
imp 13177 89
= 51 398
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 396 13183
imp 13184 89
= 51 486
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 484 13190
imp 13191 89
imp 13185 13192
imp 474 13193
all 13194
all 13195
imp 13178 89
imp 13196 13197
imp 13198 89
imp 13199 89
imp 13178 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
spec 726 51 2032
s 10763
= 455 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 51
= 51 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
* 168 51
s 13221
= 7 13222
imp 13223 89
all 13224
imp 13225 89
* 1 13222
+ 13227 5
= 51 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13226 13233
imp 13234 89
* 478 51
s 13236
= 477 13237
imp 13238 89
all 13239
imp 13240 89
* 1 13237
+ 13242 475
= 51 13243
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 13241 13248
imp 13249 89
imp 13235 13250
imp 474 13251
all 13252
all 13253
imp 13220 89
imp 13254 13255
imp 13256 89
imp 13257 89
imp 13220 13258
imp 13259 89
spec 13203 51 2032
+ 454 0
= 13262 13207
spec 13209 0 2032
= 13262 1
+ 51 51
= 1 13207
= 13207 1
= 1 13266
= 13266 1
+ 51 0
s 13271
= 13272 193
add0 51
law 13274
refl 13272
law 13276
subst 13273 13271 51 13275 13277
addS 51 0
law 13279
subst 13270 13272 454 13278 13280
refl 13266
law 13282
subst 13269 13266 454 13281 13283
= 13207 193
refl 13207
law 13286
subst 13285 10763 51 10778 13287
subst 13268 454 13266 13284 13288
subst 13267 13207 13266 13289 13287
+ 13266 0
add0 13266
law 13292
= 13262 11234
refl 13262
law 13295
subst 13294 454 13266 13284 13296
subst 13265 13291 13266 13293 13297
subst 13265 13266 13207 13290 13298
mp 13263 13264 13299
intro 13300
mp 13211 2032 13301
* 0 13207
+ 13303 51
= 51 13304
spec 13215 0 2032
= 1 13304
= 13304 1
+ 0 51
spec 3 51 2032
= 13304 11229
= 13303 1
* 0 13266
spec 49 13266 2032
= 13303 48
refl 13303
law 13316
subst 13315 13207 13266 13289 13317
subst 13312 13313 0 13314 13318
refl 13304
law 13320
subst 13311 13303 0 13319 13321
subst 13308 13309 51 13310 13322
subst 13307 13304 51 13323 13321
mp 13305 13306 13324
intro 13325
mp 13217 13302 13326
intro 13327
mp 13220 2032 13328
mp 13254 2032 7322
mp 13220 13330 13328
intro 13331
mp 13257 13329 13332
intro 13333
mp 13260 13261 13334
intro 13335
mp 13205 13206 13336
intro 13337
mp 728 13171 13338
intro 13339
imp 204 89
spec 243 1 2032
spec 242 5 13342
mp 13341 13343 2032
mp 186 2032 13344
intro 13345
dne 13346
intro 13347
gen 13348
gen 13349
mp 716 13340 13350
intro 13351
= 246 5457
imp 13353 89
all 13354
imp 13355 89
+ 5462 127
= 17 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13356 13362
imp 13363 89
imp 13364 89
imp 5454 13365
imp 13366 89
imp 13367 89
imp 470 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 5482 104
imp 13376 13377
all 13378
all 13379
imp 711 13380
all 13381
= 246 457
imp 13383 89
all 13384
imp 13385 89
+ 462 127
= 17 13387
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 13386 13392
imp 13393 89
imp 13394 89
imp 497 13395
imp 13396 89
imp 13397 89
imp 470 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 521 104
imp 13406 13407
all 13408
all 13409
ind 711
spec 523 1 2032
mp 521 13412 2032
subst 2896 1 51 13413 3030
spec 523 5 2032
mp 13406 13415 2032
subst 291 51 1 13414 13416
intro 13417
intro 13418
gen 13419
gen 13420
mp 13410 13411 13421
= 17 364
imp 13423 89
imp 1227 13424
imp 13425 89
imp 13426 89
all 13427
= 269 5570
imp 13429 89
all 13430
imp 13431 89
+ 5575 112
= 17 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 13432 13438
imp 13439 89
imp 13440 89
imp 5564 13441
imp 13442 89
imp 13443 89
imp 470 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
= 5 256
imp 13453 89
imp 3741 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13452 13459
spec 634 17 2032
spec 13460 5 13461
mp 13376 13462 2032
= 17 256
imp 13464 89
imp 3741 13465
imp 13466 89
imp 13467 89
all 13468
= 246 5570
imp 13470 89
all 13471
imp 13472 89
+ 5575 127
= 17 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
imp 13481 89
imp 5564 13482
imp 13483 89
imp 13484 89
imp 470 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 5636 89
imp 5683 13494
imp 13495 89
imp 13496 89
imp 470 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
= 5 11376
imp 13506 89
imp 3683 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13505 13512
spec 634 112 2032
spec 13513 5 13514
mp 13493 13515 2032
= 11842 1
mp 13464 2032 2032
intro 13518
intro 13519
mp 13466 2032 13520
intro 13521
dne 13522
subst 2088 17 256 13523 2804
= 11842 11376
imp 3683 291
imp 3122 13526
imp 2080 104
imp 1452 13528
all 13529
spec 13530 5 2032
spec 13527 1 13531
= 112 253
imp 13533 89
imp 3889 13534
mp 3889 2032 2032
intro 13536
intro 13537
mp 13535 2032 13538
intro 13539
dne 13540
mp 3889 13532 13541
mp 3741 2032 2032
intro 13543
intro 13544
mp 13466 2032 13545
intro 13546
dne 13547
mp 3741 13542 13548
refl 253
law 13550
subst 13525 5 1 13549 13551
subst 13517 256 17 13524 13552
mp 13533 2032 2032
intro 13554
intro 13555
mp 13535 2032 13556
intro 13557
dne 13558
subst 1980 253 17 13553 13559
mp 3687 2032 13560
intro 13561
gen 13562
mp 13469 13516 13563
intro 13564
dne 13565
mp 37 2032 13566
intro 13567
gen 13568
mp 13428 13463 13569
intro 13570
dne 13571
intro 13572
intro 13573
gen 13574
gen 13575
intro 13576
gen 13577
mp 13382 13422 13578
mp 712 13352 13579
intro 13580
imp 589 235
all 13582
imp 682 13583
all 13584
imp 521 235
all 13586
ind 682
spec 528 0 2032
subst 235 51 1 13414 13589
intro 13590
gen 13591
mp 13587 13588 13592
= 5 364
imp 13594 89
imp 1227 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 5482 13600
spec 634 5 2032
spec 13601 1 13602
mp 589 13603 2032
subst 2831 5 625 2032 2892
spec 11286 1 11287
mp 8144 13606 8179
imp 1227 235
spec 13608 1 2032
mp 624 13609 2032
mp 235 13607 13610
subst 235 625 5 13605 13611
intro 13612
mp 626 2032 2032
intro 13614
intro 13615
mp 628 2032 13616
intro 13617
dne 13618
mp 626 13613 13619
intro 13620
mp 624 2032 2032
intro 13622
intro 13623
mp 628 2032 13624
intro 13625
dne 13626
mp 624 13621 13627
intro 13628
mp 629 13629 2032
mp 639 2032 13630
intro 13631
gen 13632
mp 631 13604 13633
intro 13634
dne 13635
intro 13636
gen 13637
intro 13638
gen 13639
mp 13585 13593 13640
mp 683 13581 13641
intro 13642
+ 10763 1
= 13644 69
imp 13645 89
all 13646
imp 13647 89
= 231 10763
imp 13649 89
all 13650
imp 13651 89
= 13644 5
imp 13653 89
all 13654
imp 13655 89
imp 13656 235
imp 13652 13657
spec 12805 10763 12806
spec 13658 59 13659
= 51 10763
= 51 1
imp 13662 235
spec 110 51 2032
spec 13663 10763 13664
= 1 10763
refl 10763
law 13667
subst 13666 10763 51 10778 13668
mp 13661 13665 13669
mp 13652 13660 13670
= 13644 148
imp 13672 89
all 13673
imp 13674 89
imp 235 13675
imp 309 13676
= 8159 284
imp 13678 89
all 13679
imp 13680 89
imp 108 13681
imp 793 13682
all 13683
spec 8174 5 8175
spec 13684 51 13685
spec 13677 1 13686
mp 639 13687 2032
mp 235 13688 2032
mp 13648 13671 13689
intro 13690
intro 13691
gen 13692
gen 13693
mp 647 13643 13694
intro 13695
imp 13428 89
= 112 256
imp 13698 89
imp 3741 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
s 11842
= 7 13705
imp 13706 89
all 13707
imp 13708 89
* 1 13705
+ 13710 5
= 112 13711
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 13709 13716
imp 13717 89
imp 13718 89
all 13719
imp 5762 89
all 13721
imp 13722 89
all 13723
spec 551 5 2032
spec 13724 1 13725
spec 549 112 13726
= 127 11376
imp 13728 89
imp 3683 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
spec 13732 1 2032
= 127 463
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 461 13740
imp 13741 89
= 553 398
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 396 13747
imp 13748 89
= 553 486
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 484 13754
imp 13755 89
imp 13749 13756
imp 1197 13757
all 13758
all 13759
= 169 1202
imp 13761 89
all 13762
imp 13763 89
+ 1207 17
= 127 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13764 13770
imp 13771 89
imp 13772 89
imp 13760 13773
imp 13774 89
imp 13775 89
imp 13742 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
spec 3739 17 2032
= 455 5831
imp 13783 89
all 13784
imp 13785 89
+ 5836 51
= 112 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13786 13792
imp 13793 89
* 478 127
s 13795
= 477 13796
imp 13797 89
all 13798
imp 13799 89
* 1 13796
+ 13801 475
= 247 13802
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 13800 13807
imp 13808 89
imp 1058 13809
imp 594 13810
all 13811
all 13812
imp 13813 13719
imp 13814 89
imp 13815 89
imp 13794 13816
imp 13817 89
spec 13779 5 2032
mp 13794 2032 2032
= 269 1303
imp 13821 89
all 13822
imp 13823 89
* 5875 247
s 13825
= 5950 13826
imp 13827 89
all 13828
imp 13829 89
* 1 13826
+ 13831 5272
= 553 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13830 13837
imp 13838 89
imp 6587 13839
imp 13824 13840
* 478 553
s 13842
= 477 13843
imp 13844 89
all 13845
imp 13846 89
* 1 13843
+ 13848 475
= 590 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 13847 13854
imp 13855 89
imp 932 13856
imp 5640 13857
all 13858
spec 13859 5 2032
spec 13841 1 13860
= 1748 1103
imp 13862 89
all 13863
imp 13864 89
imp 2355 5921
imp 7094 13866
spec 7309 553 7310
spec 13867 554 13868
mp 594 13869 2032
spec 102 553 2032
mp 13865 13870 13871
mp 5451 13861 13872
mp 1058 13873 2032
intro 13874
intro 13875
gen 13876
gen 13877
mp 13813 2032 13878
mp 13718 13879 2032
intro 13880
mp 13815 13820 13881
intro 13882
mp 13818 13819 13883
intro 13884
mp 13781 13782 13885
intro 13886
mp 3741 2032 13887
+ 599 1
* 5455 17
s 13890
= 13889 13891
imp 13892 89
all 13893
imp 13894 89
* 1 13891
+ 13896 598
= 112 13897
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 13895 13902
imp 13903 89
= 246 13891
imp 13905 89
all 13906
imp 13907 89
+ 13896 127
= 112 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13908 13914
imp 13915 89
* 5568 112
s 13917
= 1127 13918
imp 13919 89
all 13920
imp 13921 89
* 1 13918
+ 13923 247
= 127 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13922 13929
imp 13930 89
= 7 13918
imp 13932 89
all 13933
imp 13934 89
+ 13923 5
= 127 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
imp 13943 1980
imp 13931 13944
* 5621 127
s 13946
= 169 13947
imp 13948 89
all 13949
imp 13950 89
* 1 13947
+ 13952 17
= 247 13953
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 13951 13958
imp 13959 89
= 7 13947
imp 13961 89
all 13962
imp 13963 89
+ 13952 5
= 247 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13964 13970
imp 13971 89
imp 13972 104
imp 13960 13973
all 13974
imp 6587 104
imp 6575 13976
all 13977
all 13978
= 590 427
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 425 13984
imp 13985 89
= 590 439
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 438 13991
imp 13992 89
imp 13993 104
imp 13986 13994
all 13995
all 13996
all 13997
spec 452 17 2032
spec 13998 5 13999
spec 13979 245 14000
spec 13975 112 14001
spec 13945 256 14002
mp 13916 14003 2032
= 1127 248
imp 14005 89
all 14006
imp 14007 89
= 2832 554
imp 14009 89
all 14010
imp 14011 89
* 554 112
s 14013
= 7 14014
imp 14015 89
all 14016
imp 14017 89
* 1 14014
+ 14019 5
= 127 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14018 14025
imp 14026 89
+ 1202 1
= 14028 13918
imp 14029 89
all 14030
imp 14031 89
+ 13923 1201
= 127 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14032 14038
imp 14039 89
imp 14027 14040
imp 14012 14041
imp 5451 13810
all 14043
spec 14044 127 2032
spec 14042 1 14045
spec 92 245 2032
mp 14008 14046 14047
mp 13718 14048 2032
mp 13904 14004 14049
mp 13698 13888 14050
intro 14051
mp 13701 13735 14052
intro 14053
mp 13734 2032 14054
intro 14055
gen 14056
mp 13720 13727 14057
intro 14058
dne 14059
intro 14060
mp 577 2032 2032
intro 14062
intro 14063
mp 579 2032 14064
intro 14065
dne 14066
mp 577 14061 14067
intro 14068
mp 561 2032 2032
intro 14070
intro 14071
mp 579 2032 14072
intro 14073
dne 14074
mp 561 14069 14075
intro 14076
mp 580 2032 2032
intro 14078
intro 14079
mp 582 2032 14080
intro 14081
dne 14082
mp 580 14077 14083
intro 14084
mp 582 2032 6478
intro 14086
dne 14087
mp 470 14085 14088
intro 14089
mp 583 14090 2032
mp 13704 2032 14091
intro 14092
gen 14093
mp 585 2032 14094
intro 14095
dne 14096
mp 13697 2032 14097
intro 14098
gen 14099
mp 588 2032 14100
intro 14101
dne 14102
intro 14103
gen 14104
gen 14105
mp 635 13696 14106
intro 14107
imp 414 89
all 14109
+ 880 5
= 14111 17
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 438 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
* 193 5
spec 540 14122 2032
spec 14121 17 14123
imp 446 89
all 14125
imp 14126 89
spec 14125 1 2032
= 14111 247
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 438 14133
imp 14134 89
imp 14135 446
* 810 1
+ 14137 5
= 14138 553
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 5599 14143
imp 14144 89
imp 14145 5608
all 14146
= 407 590
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 396 14152
imp 14153 89
= 590 398
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 396 14159
imp 14160 89
imp 14154 14161
all 14162
all 14163
spec 545 112 2032
spec 14164 17 14165
spec 14147 5 14166
spec 14136 1 14167
mp 414 14168 2032
mp 405 14128 14169
intro 14170
mp 14127 2032 14171
intro 14172
gen 14173
mp 14110 14124 14174
intro 14175
dne 14176
gen 14177
gen 14178
gen 14179
mp 552 14108 14180
intro 14181
mp 396 2032 2032
intro 14183
intro 14184
mp 413 2032 14185
intro 14186
dne 14187
mp 396 2032 14188
mp 411 2032 2032
intro 14190
intro 14191
mp 413 2032 14192
intro 14193
dne 14194
spec 429 1 2032
+ 8028 17
= 14197 42
= 880 426
spec 66 392 2032
spec 14199 1 14200
refl 407
law 14202
subst 14198 406 397 14201 14203
= 1 14197
subst 14205 407 127 2032 14203
subst 2829 407 398 14204 14206
mp 399 14196 14207
intro 14208
mp 431 2032 14209
intro 14210
gen 14211
mp 410 14195 14212
intro 14213
dne 14214
mp 402 14189 14215
intro 14216
intro 14217
gen 14218
gen 14219
gen 14220
gen 14221
mp 546 14182 14222
intro 14223
= 377 168
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 376 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 539 14234
all 14235
= 7 168
imp 14237 89
all 14238
imp 14239 89
+ 625 5
= 14241 0
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 14240 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
ind 539
+ 58 0
= 14253 0
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 528 14258
imp 14259 89
spec 14249 0 2032
* 193 0
+ 14262 0
= 14263 0
spec 14255 0 2032
* 6 0
+ 14266 0
= 14267 1
mul0 193
law 14269
add0 14262
law 14271
subst 14268 14262 0 14270 14272
mp 14264 14265 14273
intro 14274
mp 14257 12797 14275
intro 14276
mp 14260 14261 14277
intro 14278
mp 14251 14252 14279
+ 256 5
= 14281 268
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 10270 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
mp 533 2032 2032
intro 14292
intro 14293
mp 535 2032 14294
intro 14295
dne 14296
+ 11376 5
= 14298 245
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 10361 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
= 6 268
imp 14309 89
= 5870 245
imp 14311 89
all 14312
imp 14313 89
+ 256 168
= 14315 268
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14314 14320
imp 14321 89
spec 14306 6 2032
imp 11196 89
= 5876 5
imp 14325 89
all 14326
imp 14327 89
imp 14324 14328
imp 5921 14329
spec 210 6 2032
spec 14330 268 14331
mp 7254 14332 2032
mp 14310 14333 2032
mp 14314 2032 14334
+ 364 6
= 14336 168
spec 14317 1 2032
+ 253 168
= 14339 1
s 377
+ 253 17
s 14342
= 14343 193
refl 14341
law 14345
subst 14344 377 17 2032 14346
addS 364 5
law 14348
subst 14340 14341 168 14347 14349
mp 14337 14338 14350
intro 14351
mp 14319 14335 14352
intro 14353
mp 14322 14323 14354
intro 14355
mp 14308 2032 14356
intro 14357
+ 256 0
= 14359 268
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
imp 8148 14364
imp 14365 89
spec 14306 0 2032
spec 528 112 2032
mp 8148 2032 14368
* 268 193
+ 14370 0
= 14371 168
spec 14361 193 2032
* 245 6
+ 14374 0
= 14375 1
+ 364 268
+ 253 245
= 14378 1
+ 64 1
+ 64 168
= 14380 14381
= 1 245
subst 12875 6 268 2032 13105
refl 268
law 14385
subst 14383 268 6 14384 14386
+ 58 6
refl 14388
law 14389
subst 14382 6 268 14387 14390
subst 14379 14336 168 14350 14391
mulS 268 1
law 14393
add0 14370
law 14395
subst 14376 14370 14377 14394 14396
subst 14376 14377 168 14392 14397
mp 14372 14373 14398
intro 14399
mp 14363 14369 14400
intro 14401
mp 14366 14367 14402
intro 14403
mp 14308 2032 14404
intro 14405
mp 14310 14358 14406
intro 14407
dne 14408
mp 14308 2032 14409
intro 14410
gen 14411
mp 532 14297 14412
intro 14413
dne 14414
intro 14415
mp 376 2032 2032
intro 14417
intro 14418
mp 535 2032 14419
intro 14420
dne 14421
mp 376 14416 14422
mp 14291 2032 14423
intro 14424
gen 14425
mp 538 2032 14426
intro 14427
dne 14428
intro 14429
gen 14430
mp 14236 14280 14431
gen 14432
mp 541 14224 14433
intro 14434
imp 97 528
spec 175 0 2032
spec 14436 1 14437
mp 97 14438 10252
gen 14439
mp 529 14435 14440
intro 14441
= 5 51
= 17 51
= 246 5831
imp 14445 89
all 14446
imp 14447 89
+ 5836 127
= 112 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14448 14454
imp 14455 89
imp 5844 3172
imp 14456 14457
= 169 5793
imp 14459 89
all 14460
imp 14461 89
+ 5798 17
= 127 14463
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
imp 14462 14468
imp 14469 89
= 7 5793
imp 14471 89
all 14472
imp 14473 89
+ 5798 5
= 127 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 14474 14480
imp 14481 89
imp 14482 104
imp 14470 14483
all 14484
= 553 427
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 425 14490
imp 14491 89
= 553 439
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 438 14497
imp 14498 89
imp 14499 104
imp 14492 14500
all 14501
all 14502
all 14503
spec 452 5 2032
spec 14504 1 14505
spec 450 0 14506
spec 14485 17 14507
spec 14458 51 14508
mp 509 14509 2032
mp 470 14510 2032
intro 14511
mp 509 2032 2032
intro 14513
intro 14514
mp 511 2032 14515
intro 14516
dne 14517
mp 509 14512 14518
intro 14519
mp 497 2032 2032
intro 14521
intro 14522
mp 511 2032 14523
intro 14524
dne 14525
mp 497 14520 14526
intro 14527
mp 512 2032 2032
intro 14529
intro 14530
mp 514 2032 14531
intro 14532
dne 14533
mp 512 14528 14534
intro 14535
mp 514 2032 6478
intro 14537
dne 14538
mp 470 14536 14539
intro 14540
mp 515 14541 2032
mp 14444 2032 14542
intro 14543
gen 14544
mp 517 2032 14545
intro 14546
dne 14547
mp 14443 2032 14548
intro 14549
gen 14550
mp 520 2032 14551
intro 14552
dne 14553
intro 14554
gen 14555
mp 524 14442 14556
intro 14557
+ 880 17
= 14559 247
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 425 14564
imp 14565 89
+ 8201 112
= 14567 553
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 8009 14572
imp 14573 89
= 7 7366
imp 14575 89
all 14576
imp 14577 89
+ 8201 5
= 14579 553
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14578 14584
imp 14585 89
imp 14586 291
imp 14574 14587
+ 8213 17
= 14589 590
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 7405 14594
imp 14595 89
= 7 7401
imp 14597 89
all 14598
imp 14599 89
+ 8213 5
= 14601 590
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14600 14606
imp 14607 89
imp 14608 104
imp 14596 14609
all 14610
= 365 1001
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 363 14616
imp 14617 89
= 377 1001
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 376 14623
imp 14624 89
imp 14625 104
imp 14618 14626
all 14627
all 14628
spec 389 127 2032
spec 14629 391 14630
spec 14611 5 14631
spec 14588 1 14632
+ 7371 5
= 553 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14578 14639
imp 14640 89
imp 14641 14586
+ 8235 5
= 14643 590
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 923 14648
imp 14649 89
imp 932 14650
all 14651
= 1001 398
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 396 14657
imp 14658 89
= 407 1001
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 396 14664
imp 14665 89
imp 14659 14666
all 14667
all 14668
spec 418 127 2032
spec 14669 112 14670
spec 14652 17 14671
spec 14642 5 14672
mp 434 14673 2032
mp 14566 14633 14674
spec 14642 1 14672
mp 446 14676 2032
mp 14135 14675 14677
intro 14678
intro 14679
gen 14680
gen 14681
gen 14682
gen 14683
gen 14684
mp 453 14558 14685
intro 14686
mp 404 2032 14185
intro 14688
dne 14689
mp 396 2032 14690
spec 14561 1 2032
= 14197 1
subst 14693 398 127 7950 14204
mp 408 14692 14694
intro 14695
mp 14563 2032 14696
intro 14697
gen 14698
mp 401 7943 14699
intro 14700
dne 14701
mp 411 14691 14702
intro 14703
intro 14704
gen 14705
gen 14706
gen 14707
gen 14708
mp 419 14687 14709
intro 14710
imp 258 89
all 14712
= 254 14342
= 5301 3582
imp 14715 3688
spec 5310 17 5311
spec 14716 253 14717
+ 11842 127
= 14719 1
+ 11376 112
+ 11842 112
= 14721 14722
imp 755 291
imp 121 14724
spec 214 5 2032
spec 14725 1 14726
= 269 248
imp 14728 89
all 14729
imp 14730 89
= 246 554
imp 14732 89
all 14733
imp 14734 89
+ 598 112
= 14736 553
+ 11376 127
= 14738 553
imp 14739 204
imp 14737 14740
imp 14735 14741
= 1127 1103
imp 14743 89
all 14744
imp 14745 89
+ 1201 127
= 14747 590
* 554 1
+ 14749 247
= 14750 590
imp 14751 204
imp 14748 14752
imp 14746 14753
all 14754
= 2832 1303
imp 14756 89
all 14757
imp 14758 89
+ 1558 247
= 14760 1001
* 1103 1
+ 14762 17
= 14763 1001
imp 14764 204
imp 14761 14765
imp 14759 14766
all 14767
all 14768
= 246 1268
imp 14770 89
all 14771
imp 14772 89
+ 1304 112
= 14774 1034
* 1303 1
+ 14776 17
= 14777 1034
imp 14778 204
imp 14775 14779
imp 14773 14780
all 14781
all 14782
all 14783
= 254 1117
= 257 1117
imp 14786 204
imp 14785 14787
imp 252 14788
all 14789
all 14790
all 14791
all 14792
spec 266 247 2032
spec 14793 127 14794
spec 14784 17 14795
spec 14769 112 14796
spec 14755 1 14797
spec 14742 5 14798
mp 14731 14799 2032
mp 258 14800 2032
mp 255 14801 2032
mp 108 14727 14802
= 1127 554
imp 14804 89
all 14805
imp 14806 89
= 14719 553
= 14721 553
imp 14809 755
imp 14808 14810
imp 14807 14811
= 2832 1103
imp 14813 89
all 14814
imp 14815 89
+ 1201 247
= 14817 590
+ 14749 127
= 14819 590
imp 14820 204
imp 14818 14821
imp 14816 14822
all 14823
= 1104 1303
imp 14825 89
all 14826
imp 14827 89
+ 1558 553
= 14829 1001
imp 14830 14765
imp 14828 14831
all 14832
all 14833
spec 14784 112 14795
spec 14834 17 14835
spec 14824 5 14836
spec 14812 1 14837
mp 252 14838 2032
mp 255 14839 2032
mp 258 14840 2032
mp 204 14803 14841
subst 2831 5 1 14842 2892
subst 2896 1 5 14843 3030
refl 14342
law 14845
subst 14723 5 1 14844 14846
= 1 14736
refl 257
law 14849
subst 14848 257 247 2032 14850
subst 5147 257 14342 14847 14851
subst 14720 247 14342 14852 2032
mp 14714 14718 14853
mp 3687 2032 14854
intro 14855
gen 14856
mp 14713 2032 14857
intro 14858
dne 14859
mp 37 2032 14860
intro 14861
gen 14862
mp 368 2032 14863
intro 14864
dne 14865
intro 14866
mp 381 2032 2032
intro 14868
intro 14869
mp 383 2032 14870
intro 14871
dne 14872
mp 381 14867 14873
intro 14874
mp 383 2032 14419
intro 14876
dne 14877
mp 376 14875 14878
intro 14879
mp 384 14880 2032
intro 14881
mp 369 2032 2032
intro 14883
intro 14884
mp 371 2032 14885
intro 14886
dne 14887
mp 369 14882 14888
intro 14889
mp 363 2032 2032
intro 14891
intro 14892
mp 371 2032 14893
intro 14894
dne 14895
mp 363 14890 14896
intro 14897
mp 372 14898 2032
intro 14899
intro 14900
gen 14901
gen 14902
gen 14903
gen 14904
mp 390 14711 14905
intro 14906
= 0 17
spec 3702 17 3703
imp 186 235
imp 12868 14910
spec 12805 193 12806
spec 14911 17 14912
mp 528 14913 14439
mp 349 2032 2032
intro 14915
intro 14916
mp 353 2032 14917
intro 14918
dne 14919
mp 349 14914 14920
mp 309 14909 14921
subst 2088 17 0 2032 2804
mp 14908 14922 14923
intro 14924
dne 14925
intro 14926
mp 305 2032 14927
spec 320 1 2032
mp 354 14929 2032
intro 14930
intro 14931
mp 323 14928 14932
intro 14933
intro 14934
gen 14935
gen 14936
gen 14937
gen 14938
mp 359 14907 14939
intro 14940
imp 303 89
mp 323 2032 2032
intro 14943
intro 14944
mp 325 2032 14945
intro 14946
dne 14947
imp 14908 89
= 2 112
imp 14950 89
all 14951
imp 14952 89
imp 3701 235
imp 97 14954
spec 210 0 2032
spec 14955 17 14956
spec 97 17 2032
mp 14953 14957 14958
refl 0
law 14960
subst 191 0 17 2032 14961
mp 303 2032 14962
intro 14963
mp 14949 14959 14964
mp 309 14948 14965
mp 1991 2032 2032
intro 14967
intro 14968
mp 1993 2032 14969
intro 14970
dne 14971
= 0 112
imp 14973 89
= 2 127
imp 14975 89
all 14976
imp 14977 89
spec 14955 112 14956
spec 97 112 2032
mp 14978 14979 14980
subst 191 0 112 2032 14961
mp 1951 2032 14982
intro 14983
mp 14974 14981 14984
mp 793 14972 14985
imp 3687 187
+ 274 5
= 14988 247
imp 14989 89
imp 917 14990
imp 14991 89
+ 4978 17
= 14993 553
imp 14994 89
imp 3178 14995
imp 14996 89
* 247 112
+ 14998 1
= 14999 553
imp 15000 89
imp 3281 15001
imp 15002 89
imp 3688 292
imp 15004 89
imp 15003 15005
imp 14997 15006
= 246 590
imp 15008 89
all 15009
imp 15010 89
+ 4981 112
= 15012 590
imp 15013 89
imp 15011 15014
imp 15015 89
+ 4766 1
= 15017 590
imp 15018 89
imp 1746 15019
imp 15020 89
imp 3172 89
imp 5308 15022
imp 15023 89
imp 15021 15024
imp 15016 15025
all 15026
* 590 553
+ 15028 17
= 15029 1001
imp 15030 89
imp 7094 15031
imp 15032 89
+ 3832 1
= 15034 1001
imp 15035 89
imp 2349 15036
imp 15037 89
= 553 5
imp 15039 292
imp 15040 89
imp 15038 15041
imp 15033 15042
all 15043
all 15044
* 1001 112
+ 15046 17
= 15047 1034
imp 15048 89
imp 5934 15049
imp 15050 89
+ 4779 1
= 15052 1034
imp 15053 89
imp 2140 15054
imp 15055 89
imp 15056 294
imp 15051 15057
all 15058
all 15059
all 15060
= 275 1117
imp 15062 89
imp 273 15063
imp 15064 89
= 285 1117
imp 15066 89
imp 283 15067
imp 15068 89
imp 15069 294
imp 15065 15070
all 15071
all 15072
all 15073
all 15074
spec 301 247 2032
spec 15075 127 15076
spec 15061 112 15077
spec 15045 5 15078
spec 15027 17 15079
spec 15007 1 15080
mp 14992 15081 2032
mp 1987 15082 2032
mp 3687 2032 2032
intro 15084
intro 15085
mp 14987 15083 15086
intro 15087
dne 15088
intro 15089
mp 1984 2032 2032
intro 15091
intro 15092
mp 1986 2032 15093
intro 15094
dne 15095
mp 1984 15090 15096
intro 15097
mp 283 2032 2032
intro 15099
intro 15100
mp 1986 2032 15101
intro 15102
dne 15103
mp 283 15098 15104
intro 15105
mp 1987 15106 2032
mp 3687 2032 15107
intro 15108
gen 15109
mp 1989 14986 15110
intro 15111
dne 15112
intro 15113
mp 316 2032 2032
intro 15115
intro 15116
mp 318 2032 15117
intro 15118
dne 15119
mp 316 15114 15120
intro 15121
mp 313 2032 2032
intro 15123
intro 15124
mp 318 2032 15125
intro 15126
dne 15127
mp 313 15122 15128
intro 15129
mp 319 15130 2032
mp 37 2032 15131
intro 15132
gen 15133
mp 321 14966 15134
intro 15135
dne 15136
mp 104 2032 15137
intro 15138
mp 327 2032 2032
intro 15140
intro 15141
mp 338 2032 15142
intro 15143
dne 15144
mp 303 15145 2032
subst 2896 1 0 15146 3030
mp 305 2032 2032
intro 15148
intro 15149
mp 325 2032 15150
intro 15151
dne 15152
mp 303 15153 2032
subst 291 0 1 15147 15154
mp 104 2032 15155
intro 15156
mp 14942 15139 15157
intro 15158
dne 15159
intro 15160
intro 15161
gen 15162
gen 15163
gen 15164
gen 15165
mp 345 14941 15166
intro 15167
= 247 193
imp 15169 89
all 15170
spec 236 127 2032
imp 7306 235
imp 8148 15173
spec 12805 168 12806
spec 15174 127 15175
spec 14436 17 14437
mp 14953 15177 14958
mp 8144 15176 15178
mp 273 2032 2032
intro 15180
intro 15181
mp 278 2032 15182
intro 15183
dne 15184
mp 273 15179 15185
mp 7392 15172 15186
= 127 17
imp 290 89
imp 15188 15189
imp 15190 89
= 246 6
imp 15192 89
all 15193
imp 15194 89
* 193 127
+ 15196 112
= 15197 553
imp 15198 89
imp 15195 15199
imp 15200 89
* 193 17
+ 15202 5
= 15203 553
imp 15204 89
imp 173 15205
imp 15206 89
imp 6937 2829
imp 3286 15208
spec 214 127 2032
spec 15209 17 15210
+ 10230 17
= 15212 590
+ 58 127
= 15214 590
imp 15215 797
imp 15213 15216
imp 13117 15217
= 246 268
imp 15219 89
all 15220
imp 15221 89
+ 475 112
= 15223 1001
+ 625 247
= 15225 1001
imp 15226 204
imp 15224 15227
imp 15222 15228
all 15229
= 1127 245
imp 15231 89
all 15232
imp 15233 89
+ 5272 127
= 15235 1034
= 365 1034
imp 15237 204
imp 15236 15238
imp 15234 15239
all 15240
all 15241
= 254 1260
= 257 1260
imp 15244 204
imp 15243 15245
imp 252 15246
all 15247
all 15248
all 15249
all 15250
spec 266 553 2032
spec 15251 1 15252
spec 14792 5 15253
spec 15242 112 15254
spec 15230 17 15255
spec 15218 127 15256
mp 173 15257 2032
mp 15204 15258 2032
mp 15198 15259 2032
mp 13030 15211 15260
= 1127 168
imp 15262 89
all 15263
imp 15264 89
+ 7970 127
= 15266 590
+ 58 17
= 15268 590
imp 15269 6937
imp 15267 15270
imp 15265 15271
= 2832 268
imp 15273 89
all 15274
imp 15275 89
+ 475 247
= 15277 1001
+ 625 112
= 15279 1001
imp 15280 204
imp 15278 15281
imp 15276 15282
all 15283
= 1104 245
imp 15285 89
all 15286
imp 15287 89
+ 5272 553
= 15289 1034
imp 15290 15238
imp 15288 15291
all 15292
all 15293
spec 14792 112 15253
spec 15294 5 15295
spec 15284 127 15296
spec 15272 17 15297
mp 15195 15298 2032
mp 15198 15299 2032
mp 15204 15300 2032
mp 8085 15261 15301
mp 15188 2032 15302
+ 15196 5
= 15197 15304
= 5301 42
imp 15306 15188
spec 5310 5 5311
spec 15307 15196 15308
= 15266 1
= 15212 15268
subst 5163 127 17 15302 5326
refl 15203
law 15313
subst 15311 17 127 15312 15314
= 1 15212
subst 15316 15203 553 2032 15314
subst 5057 15203 15304 15315 15317
subst 15310 553 15304 15318 2032
mp 15305 15309 15319
mp 290 15303 15320
intro 15321
intro 15322
mp 15204 2032 2032
intro 15324
intro 15325
mp 15206 2032 15326
intro 15327
dne 15328
mp 15204 15323 15329
intro 15330
mp 173 2032 2032
intro 15332
intro 15333
mp 15206 2032 15334
intro 15335
dne 15336
mp 173 15331 15337
intro 15338
+ 3822 17
= 15340 590
imp 15341 89
imp 5921 15342
imp 15343 89
subst 15344 247 193 2032 2032
mp 15207 15339 15345
intro 15346
mp 15198 2032 2032
intro 15348
intro 15349
mp 15200 2032 15350
intro 15351
dne 15352
mp 15198 15347 15353
intro 15354
mp 15195 2032 2032
intro 15356
intro 15357
mp 15200 2032 15358
intro 15359
dne 15360
mp 15195 15355 15361
intro 15362
+ 5095 127
= 15364 590
imp 15365 89
imp 3654 15366
imp 15367 89
subst 15368 247 193 2032 2032
mp 15201 15363 15369
mp 15191 2032 15370
intro 15371
gen 15372
mp 15171 15187 15373
intro 15374
dne 15375
intro 15376
intro 15377
gen 15378
gen 15379
gen 15380
gen 15381
gen 15382
gen 15383
mp 302 15168 15384
intro 15385
s 14719
+ 15387 1
= 15388 14719
imp 15389 89
all 15390
imp 15391 89
spec 181 254 2032
+ 14736 1
= 15394 14719
imp 15395 89
all 15396
imp 15397 89
= 15388 14736
imp 15399 89
all 15400
imp 15401 89
+ 14013 247
s 15403
+ 15404 1
* 554 17
+ 15406 127
= 15405 15407
imp 15408 89
all 15409
imp 15410 89
+ 15407 1
= 15412 5
imp 15413 89
all 15414
imp 15415 89
= 15405 5
imp 15417 89
all 15418
imp 15419 89
imp 15416 15420
imp 15411 15421
* 1103 127
+ 15423 553
s 15424
+ 15425 1
= 15426 17
imp 15427 89
all 15428
imp 15429 89
= 15426 5
imp 15431 89
all 15432
imp 15433 89
imp 108 15434
imp 15430 15435
all 15436
s 254
spec 125 15438 2032
spec 15437 257 15439
spec 15422 254 15440
+ 11842 248
+ 15442 1
= 15443 14736
imp 15444 89
all 15445
imp 15446 89
= 15388 15442
imp 15448 89
all 15449
imp 15450 89
+ 14013 554
= 15405 15452
imp 15453 89
all 15454
imp 15455 89
+ 15452 1
= 15457 5
imp 15458 89
all 15459
imp 15460 89
imp 15461 15420
imp 15456 15462
spec 15437 14378 15439
spec 15463 257 15464
+ 11842 245
+ 15466 1
= 15467 15442
imp 15468 89
all 15469
imp 15470 89
= 15388 15466
imp 15472 89
all 15473
imp 15474 89
+ 14013 248
= 15405 15476
imp 15477 89
all 15478
imp 15479 89
+ 15476 1
= 15481 5
imp 15482 89
all 15483
imp 15484 89
imp 15485 15420
imp 15480 15486
+ 253 268
spec 15437 15488 15439
spec 15487 14378 15489
= 15438 15488
= 15387 1
imp 15492 15420
spec 110 15438 2032
spec 15493 15488 15494
= 1 15466
addS 253 112
law 15497
refl 15488
law 15499
subst 15496 15488 15438 15498 15500
mp 15491 15495 15501
mp 15475 15490 15502
+ 11842 1
= 15504 11842
imp 15505 89
all 15506
imp 15507 89
+ 14013 1
= 15509 14013
imp 15510 89
all 15511
imp 15512 89
+ 14013 5
= 15481 15514
imp 15515 89
all 15516
imp 15517 89
imp 3654 15518
imp 15513 15519
+ 15423 1
= 15521 15423
imp 15522 89
all 15523
imp 15524 89
+ 15423 17
+ 15526 1
+ 15423 5
= 15527 15528
imp 15529 89
all 15530
imp 15531 89
imp 108 15532
imp 15525 15533
all 15534
+ 6340 1
= 15536 112
imp 15537 89
all 15538
imp 15539 89
+ 6340 17
+ 15541 1
= 15542 135
imp 15543 89
all 15544
imp 15545 89
imp 108 15546
imp 15540 15547
all 15548
all 15549
spec 144 253 2032
spec 15550 253 15551
spec 15535 268 15552
spec 15520 245 15553
spec 92 253 2032
mp 15508 15554 15555
mp 252 15556 2032
mp 15471 15503 15557
mp 15451 15465 15558
+ 598 1
= 15560 14736
imp 15561 89
all 15562
imp 15563 89
= 15443 598
imp 15565 89
all 15566
imp 15567 89
= 15457 15406
imp 15569 89
all 15570
imp 15571 89
+ 15406 1
= 15573 5
imp 15574 89
all 15575
imp 15576 89
imp 15577 15461
imp 15572 15578
+ 15423 1103
+ 15580 1
= 15581 17
imp 15582 89
all 15583
imp 15584 89
= 15581 5
imp 15586 89
all 15587
imp 15588 89
imp 108 15589
imp 15585 15590
all 15591
spec 125 14378 2032
spec 15592 256 15593
spec 15579 257 15594
* 248 168
+ 15596 1
= 15597 598
imp 15598 89
all 15599
imp 15600 89
= 15443 15596
imp 15602 89
all 15603
imp 15604 89
* 554 268
= 15457 15606
imp 15607 89
all 15608
imp 15609 89
+ 15606 1
= 15611 5
imp 15612 89
all 15613
imp 15614 89
imp 15615 15461
imp 15610 15616
spec 15592 14374 15593
spec 15617 256 15618
= 14378 14374
= 15442 1
imp 15621 15461
spec 110 14378 2032
spec 15622 14374 15623
= 1 15596
mulS 245 5
law 15626
refl 14374
law 15628
subst 15625 14374 14378 15627 15629
mp 15620 15624 15630
mp 15605 15619 15631
= 15611 1201
imp 15633 89
all 15634
imp 15635 89
imp 5921 15636
imp 14012 15637
= 1104 1103
imp 15639 89
all 15640
imp 15641 89
* 1103 17
+ 15643 1
= 15644 1558
imp 15645 89
all 15646
imp 15647 89
imp 108 15648
imp 15642 15649
all 15650
= 4149 112
imp 15652 89
all 15653
imp 15654 89
* 1303 17
+ 15656 1
= 15657 148
imp 15658 89
all 15659
imp 15660 89
imp 108 15661
imp 15655 15662
all 15663
all 15664
spec 157 245 2032
spec 15665 245 15666
spec 15651 6 15667
spec 15638 1 15668
mp 14008 15669 14047
mp 186 15670 2032
mp 15601 15632 15671
mp 15568 15595 15672
= 257 257
spec 15562 17 2032
mp 15674 15675 14850
intro 15676
mp 15564 15673 15677
mp 15447 15559 15678
mp 15402 15441 15679
= 257 254
= 14736 1
imp 15682 15416
spec 110 257 2032
spec 15683 254 15684
= 1 14719
refl 254
law 15687
subst 15686 254 247 2032 15688
subst 15682 247 254 15689 2032
mp 15681 15685 15690
mp 15398 15680 15691
mp 15392 15393 15692
intro 15693
mp 186 15694 13344
intro 15695
dne 15696
intro 15697
intro 15698
intro 15699
gen 15700
gen 15701
gen 15702
gen 15703
gen 15704
gen 15705
mp 267 15386 15706
intro 15707
imp 2896 89
spec 209 5 10479
imp 763 755
spec 206 5 2032
spec 15711 1 15712
mp 200 15713 2032
mp 204 15710 15714
spec 13005 1 13006
subst 2896 1 5 2032 3030
mp 104 15716 15717
mp 108 2032 15718
intro 15719
mp 15709 15715 15720
intro 15721
gen 15722
gen 15723
mp 244 15708 15724
intro 15725
spec 198 1 2032
spec 3702 1 3703
mp 235 15728 2032
subst 2896 1 0 2032 3030
mp 3700 15729 15730
intro 15731
mp 192 15727 15732
intro 15733
gen 15734
mp 237 15726 15735
intro 15736
imp 117 89
= 221 220
* 112 193
= 220 15740
= 17 112
imp 15741 15742
imp 1391 15743
= 15740 221
imp 15745 290
imp 3460 15746
all 15747
spec 226 5 2032
spec 15748 17 15749
spec 15744 1 15750
imp 12832 797
spec 206 17 2032
spec 15752 5 15753
mp 15738 15754 2032
mp 808 15751 15755
* 112 6
= 1 15757
refl 220
law 15759
subst 15758 220 221 2032 15760
mp 15739 15756 15761
subst 2831 5 17 15762 2892
mp 37 2032 15763
intro 15764
= 15740 220
imp 15766 3687
imp 132 15767
* 127 193
= 15769 221
= 127 5
imp 15770 15771
imp 3097 15772
all 15773
spec 226 17 2032
spec 15774 5 15775
spec 15768 1 15776
mp 117 15777 2032
mp 222 15778 2032
mp 37 2032 15779
intro 15780
mp 15738 15765 15781
intro 15782
dne 15783
intro 15784
gen 15785
gen 15786
gen 15787
mp 230 15737 15788
intro 15789
= 12436 0
= 127 128
= 1 8805
refl 9626
law 15794
subst 15793 9626 112 9630 15795
subst 15792 0 1 15730 15796
subst 1980 113 17 2032 15797
intro 15798
= 14380 0
= 9291 0
imp 15801 191
spec 218 64 2032
spec 15802 1 15803
+ 3788 5
= 15805 1
= 1 12841
mulS 1 5
law 15808
refl 12436
law 15810
subst 15807 12436 14380 15809 15811
subst 15806 12436 0 2032 15812
mp 15800 15804 15813
mp 191 15799 15814
intro 15815
+ 15757 12436
+ 15757 0
= 15817 15818
+ 1 12841
= 15820 11234
= 12841 0
imp 15821 15822
+ 1 12846
= 15824 13
= 12846 5
imp 15825 15826
all 15827
spec 46 12436 2032
spec 15828 0 15829
spec 15823 15757 15830
* 127 168
+ 15832 12841
= 15833 1
* 113 6
* 6857 168
= 15836 1
* 17 6
* 112 168
= 15839 1
+ 15832 0
= 1 15841
add0 15757
law 15843
refl 15818
law 15845
subst 15842 15818 15757 15844 15846
= 1 15832
refl 15757
law 15849
subst 15848 15757 15838 2032 15850
subst 15840 15757 15818 15847 15851
* 1 168
= 15836 15853
refl 15835
law 15855
subst 15854 113 17 2032 15856
subst 15837 15838 15818 15852 15857
+ 2037 112
+ 64 15859
+ 1 15860
= 1 15836
* 3582 3505
+ 5 127
* 15864 11181
= 15865 1
+ 1 64
+ 15867 15859
+ 11469 1
+ 5 9291
= 15869 15870
spec 22 64 8570
spec 15871 15859 15872
* 1 3505
* 112 3505
+ 15874 15875
* 5 11181
* 127 11181
+ 15877 15878
= 15879 1
+ 15867 15875
+ 11469 15878
= 15882 15869
= 15878 1
+ 112 2037
spec 9024 2037 9025
+ 9461 148
* 127 51
+ 15888 146
= 15889 1
+ 112 148
+ 127 146
= 15892 128
refl 15891
law 15894
subst 15893 148 2037 10003 15895
= 15889 11778
spec 53 112 2032
refl 15887
law 15899
subst 15897 9461 112 15898 15900
subst 15890 15891 15885 15896 15901
* 127 231
+ 15888 2894
= 15903 15904
spec 11547 51 11548
spec 15905 5 15906
subst 15884 15887 15885 15902 15907
subst 15884 15885 15859 15886 15908
refl 15881
law 15910
subst 15883 15875 15859 15909 15911
+ 1 15878
= 15879 15913
= 15877 1
+ 52 64
+ 8621 3788
+ 1 3788
= 15917 15918
refl 15916
law 15920
subst 15919 52 1 8683 15921
spec 8690 5 8691
subst 15915 15916 15867 15922 15923
refl 15876
law 15925
subst 15914 15874 15867 15924 15926
subst 15880 15881 15868 15912 15927
* 15864 1
+ 59 2894
= 15929 15930
spec 79 112 8701
spec 15931 3505 15932
subst 15866 15876 15868 15928 15933
subst 15866 15868 15861 15873 15934
* 3582 6
* 15864 168
= 15937 15929
refl 15936
law 15939
subst 15938 6 3505 11218 15940
spec 9024 1 9025
subst 15854 113 3582 15942 15856
subst 15837 15936 15863 15941 15943
subst 15837 15863 15861 15935 15944
subst 15862 15835 15861 15945 15856
+ 15859 15867
+ 1953 127
+ 15948 11469
= 15949 1
+ 64 112
+ 1 15951
+ 2037 15952
+ 3788 127
+ 5 15954
+ 1953 15955
= 15956 1
+ 2037 15951
+ 1 15958
+ 1953 15954
+ 5 15960
= 15961 8
+ 1953 9291
+ 3788 1954
= 15963 15964
spec 11670 64 11671
spec 15965 112 15966
refl 15959
law 15968
subst 15962 15958 15860 15967 15969
spec 11670 1 11671
spec 10635 15951 15971
subst 15957 15959 15861 15970 15972
+ 112 15867
+ 2037 15974
+ 127 11469
+ 1953 15976
= 15977 1954
= 15976 1
+ 112 64
+ 1 15980
+ 127 3788
+ 5 15982
= 15983 8
spec 9024 64 9025
refl 15981
law 15986
subst 15984 15980 15951 15985 15987
spec 9046 64 9047
subst 15979 15981 15952 15988 15989
refl 15975
law 15991
subst 15978 15974 15952 15990 15992
+ 15948 1
+ 1953 128
= 15994 15995
+ 1967 5
+ 15997 1
= 15998 11667
all 15999
spec 23 2037 2032
spec 16000 112 16001
spec 15996 15867 16002
subst 15950 15975 15953 15993 16003
subst 15950 15953 15861 15973 16004
+ 15859 12436
+ 15948 12841
= 16007 15994
= 12841 1
= 12841 59
subst 16010 6 3505 11218 15811
subst 16009 15874 15867 15924 16011
refl 16006
law 16013
subst 16008 12436 15867 16012 16014
= 15833 15820
= 15832 1
= 15832 2894
subst 16018 6 3505 11218 15850
subst 16017 15875 15859 15909 16019
refl 15817
law 16021
subst 16016 15757 15859 16020 16022
subst 15834 16006 15947 16015 16023
subst 15834 15947 15861 16005 16024
subst 15834 15861 15835 15946 16025
subst 15834 15835 15818 15858 16026
mp 15819 15831 16027
mp 15791 15816 16028
mp 3687 2032 16029
intro 16030
gen 16031
mp 116 2032 16032
intro 16033
dne 16034
intro 16035
intro 16036
gen 16037
gen 16038
gen 16039
mp 227 15790 16040
intro 16041
+ 5 193
= 16043 0
= 193 0
imp 16044 16045
imp 217 16046
all 16047
= 11234 0
= 0 0
imp 16049 16050
ind 217
intro 14961
mp 16051 16052 16053
= 9 0
nz 8
law 16056
s 18
= 16058 1
+ 17 6
= 1 16060
addS 5 1
law 16062
refl 16043
law 16064
subst 16061 16043 9 16063 16065
subst 16059 16043 0 2032 16066
mp 16055 16057 16067
intro 16068
dne 16069
intro 16070
intro 16071
gen 16072
mp 16048 16054 16073
gen 16074
mp 219 16042 16075
intro 16076
spec 7309 1 7310
spec 10246 5 16078
spec 6161 1 6162
mp 108 16080 2032
mp 187 16081 2032
mp 186 16079 16082
mp 204 16083 2032
mp 7291 7292 16084
intro 16085
dne 16086
intro 16087
intro 16088
gen 16089
gen 16090
mp 215 16077 16091
intro 16092
mp 192 15727 2032
spec 1384 1 2032
+ 245 5
= 16096 1
= 1 133
refl 135
law 16099
subst 16098 135 17 2032 16100
subst 2088 17 135 16101 2804
= 16096 128
+ 51 3582
+ 112 193
+ 127 6
= 1 16106
= 16106 1
+ 112 231
+ 127 3505
= 16110 1
+ 51 113
+ 51 6857
= 16113 231
refl 16112
law 16115
subst 16114 113 3582 15942 16116
+ 127 231
+ 51 128
= 16118 16119
spec 9036 51 9037
spec 16120 1 16121
subst 16111 16112 16104 16117 16122
= 16106 128
refl 16105
law 16125
subst 16124 193 231 11248 16126
subst 16108 16109 16104 16123 16127
subst 16107 16105 16104 16128 16126
+ 9416 1
+ 2717 5
= 16131 1
+ 2717 1
= 16133 16119
spec 10648 112 10649
spec 16134 1 16135
subst 16132 16112 16104 16117 16136
= 16096 13
refl 269
law 16139
subst 16138 268 9416 9640 16140
subst 16097 16130 16104 16137 16141
subst 16097 16104 16105 16129 16142
subst 16103 193 5 11990 16143
subst 16097 135 17 16102 16144
mp 1345 16095 16145
intro 16146
mp 1386 2032 16147
intro 16148
gen 16149
mp 196 16094 16150
intro 16151
dne 16152
mp 1348 2032 16153
intro 16154
= 112 113
= 1 9626
refl 11204
law 16158
subst 16157 11204 17 11617 16159
subst 16156 0 1 15730 16160
subst 3172 25 5 2032 16161
mp 37 2032 16162
intro 16163
dne 16164
mp 1348 2032 16165
intro 16166
mp 192 16155 16167
intro 16168
dne 16169
mp 1348 2032 16170
intro 16171
gen 16172
mp 107 2032 16173
intro 16174
dne 16175
intro 16176
intro 16177
gen 16178
gen 16179
mp 211 16093 16180
intro 16181
= 8 168
imp 16183 89
all 16184
imp 16185 89
imp 713 16186
all 16187
imp 206 16188
all 16189
imp 97 89
imp 16191 12770
all 16192
ind 206
mp 97 2032 10252
intro 16195
dne 16196
intro 16197
gen 16198
mp 16193 16194 16199
= 25 268
imp 16201 89
all 16202
imp 16203 89
spec 175 1 2032
spec 174 17 16205
spec 15752 1 2032
imp 965 15195
spec 175 17 2032
spec 16208 1 16209
mp 121 16210 2032
subst 7306 193 5 11990 16211
mp 1348 2032 16212
intro 16213
mp 763 16207 16214
mp 755 16206 16215
subst 12828 193 5 11990 16216
mp 16204 2032 16217
intro 16218
gen 16219
mp 196 16094 16220
intro 16221
dne 16222
mp 16186 2032 16223
intro 16224
spec 97 6 2032
subst 12754 0 1 15730 16226
mp 16186 2032 16227
intro 16228
mp 192 16225 16229
intro 16230
dne 16231
intro 16232
gen 16233
intro 16234
gen 16235
mp 16190 16200 16236
mp 207 16182 16237
intro 16238
imp 16045 89
= 6 193
imp 16241 89
all 16242
imp 16243 89
imp 16240 16244
imp 198 16245
all 16246
imp 16050 89
= 0 193
imp 16249 89
all 16250
imp 16251 89
imp 16248 16252
ind 198
mp 16050 2032 14961
intro 16255
dne 16256
intro 16257
mp 16253 16254 16258
= 193 193
spec 16242 1 2032
refl 193
law 16262
mp 16260 16261 16263
intro 16264
intro 16265
intro 16266
gen 16267
mp 16247 16259 16268
mp 199 16239 16269
intro 16270
mp 186 16079 2032
spec 110 1 2032
spec 109 5 16273
subst 2831 5 1 2032 2892
mp 2896 16274 16275
mp 204 16272 16276
mp 7291 7292 16277
intro 16278
intro 16279
gen 16280
gen 16281
mp 190 16271 16282
intro 16283
nz 1
law 16285
= 16043 11202
+ 1 6
= 16288 11234
= 6 0
imp 16289 16290
+ 1 168
= 16292 13
= 168 5
imp 16293 16294
all 16295
spec 46 193 2032
spec 16296 0 16297
spec 16291 5 16298
= 16060 1
= 1 11204
refl 11202
law 16302
subst 16301 11202 5 11208 16303
subst 11180 5 11202 16304 2032
+ 17 3505
= 16306 1
+ 17 231
= 16308 11190
spec 8877 51 8878
spec 16309 1 16310
subst 16307 10104 11177 11188 16311
= 16060 25
subst 16313 193 231 11248 16065
subst 16300 10103 11177 16312 16314
subst 16300 11177 7 11223 16315
subst 16300 7 11202 16305 16316
mp 16287 16299 16317
mp 16045 16286 16318
mp 89 2032 16319
intro 16320
gen 16321
mp 179 2032 16322
intro 16323
dne 16324
intro 16325
gen 16326
mp 182 16284 16327
intro 16328
spec 13115 1 2032
+ 268 5
= 16331 193
subst 3590 25 5 2032 3608
subst 2831 5 25 16333 2892
= 16331 1
+ 51 42
s 25
s 135
= 1 16338
= 16338 1
+ 42 51
+ 5 112
+ 16342 51
= 16343 1
+ 1 11181
spec 10105 17 10107
+ 1 11199
+ 5 9622
= 16348 8
refl 16347
law 16350
subst 16349 11199 11181 11612 16351
+ 16342 1
= 16353 8875
spec 22 17 8570
spec 16354 51 16355
subst 16344 16347 16345 16352 16356
subst 16344 16345 16336 16346 16357
s 42
= 1 16343
+ 42 0
s 16361
+ 16342 0
s 16363
= 16364 193
add0 42
law 16366
refl 16362
law 16368
subst 16365 16361 42 16367 16369
addS 42 0
law 16371
subst 16344 16362 16359 16370 16372
refl 16341
law 16374
subst 16360 16341 16359 16373 16375
= 16338 193
spec 7048 1 7049
refl 16337
law 16379
subst 16377 25 42 16378 16380
subst 16340 16359 16341 16376 16381
subst 16340 16341 16336 16358 16382
subst 16339 16337 16336 16383 16380
+ 9416 5
= 16385 1
+ 51 135
= 16387 231
refl 11190
law 16389
subst 16388 25 42 16378 16390
= 16130 16112
spec 10648 17 10649
spec 16392 1 16393
subst 16386 11190 16336 16391 16394
= 16331 13
refl 169
law 16397
subst 16396 168 11181 11627 16398
subst 16335 11189 16336 16395 16399
subst 16335 16336 16337 16384 16400
subst 16332 25 5 16334 16401
mp 170 16330 16402
intro 16403
mp 13117 2032 16404
intro 16405
gen 16406
mp 107 2032 16407
intro 16408
dne 16409
intro 16410
gen 16411
gen 16412
mp 176 16329 16413
intro 16414
spec 130 1 2032
+ 113 5
= 16417 18
= 9340 113
= 6857 112
imp 16419 16420
= 6743 8
= 6742 5
imp 16422 16423
all 16424
spec 40 113 2032
spec 16425 17 16426
spec 16421 5 16427
+ 6857 17
= 16429 1
+ 1 16342
+ 133 5
= 1 16432
= 16432 1
+ 17 127
+ 16435 5
= 16436 1
+ 5 3582
spec 32 112 8893
+ 17 6857
= 16440 25
refl 8875
law 16442
subst 16441 113 3582 15942 16443
+ 16435 1
+ 17 128
= 16445 16446
spec 8528 112 8529
spec 16447 1 16448
subst 16437 8875 16438 16444 16449
subst 16437 16438 16431 16439 16450
= 16432 13
spec 9024 5 9025
refl 159
law 16454
subst 16452 135 16342 16453 16455
subst 16434 16353 16431 16451 16456
subst 16433 159 16431 16457 16455
+ 3582 5
+ 15864 17
= 16460 1
+ 1 135
+ 5 133
= 16463 8
refl 16462
law 16465
subst 16464 135 16342 16453 16466
+ 15864 1
= 16468 9045
spec 22 112 8570
spec 16469 5 16470
subst 16461 16462 16431 16467 16471
= 16429 42
refl 16417
law 16474
subst 16473 113 3582 15942 16475
subst 16430 16459 16431 16472 16476
subst 16430 16431 159 16458 16477
subst 16430 159 18 2032 16478
mp 16418 16428 16479
mp 114 16416 16480
intro 16481
mp 132 2032 16482
intro 16483
gen 16484
mp 162 2032 16485
intro 16486
dne 16487
intro 16488
gen 16489
gen 16490
gen 16491
mp 167 16415 16492
intro 16493
= 14999 146
imp 16495 89
all 16496
imp 16497 89
* 553 127
+ 16499 1
= 16500 14998
imp 16501 89
all 16502
imp 16503 89
+ 2037 2894
+ 14998 16505
= 16506 146
spec 16502 16505 2032
+ 1953 64
+ 16499 16509
= 16510 3822
= 1 8419
refl 885
law 16513
subst 16512 885 127 2032 16514
subst 5163 127 885 16515 5326
* 8419 5
+ 1953 16517
+ 16499 16518
* 8419 1
= 16519 16520
= 1 6857
refl 113
law 16523
subst 16522 113 17 2032 16524
subst 2088 17 113 16525 2804
= 16519 1
+ 2037 1967
+ 5095 16528
+ 64 16529
* 885 113
* 8419 6857
= 1 16532
= 16532 1
+ 5 247
* 16535 3582
+ 17 553
* 16537 15864
= 16538 1
+ 64 2037
+ 5095 1967
+ 16540 16541
+ 3788 1953
* 127 553
+ 4758 16544
+ 16543 16545
= 16546 1
+ 2037 16541
+ 64 16548
+ 1953 16545
+ 3788 16550
= 16551 9291
+ 1953 8498
+ 4758 1954
= 16553 16554
spec 11670 5095 11671
spec 16555 1967 16556
refl 16549
law 16558
subst 16552 16548 16529 16557 16559
+ 16543 1
= 16561 15964
spec 9407 2037 9408
spec 16562 16541 16563
subst 16547 16549 16530 16560 16564
* 5 3582
* 247 3582
+ 16566 16567
* 17 15864
* 553 15864
+ 16569 16570
= 16571 1
+ 16540 16567
+ 16543 16570
= 16574 16561
= 16570 1
+ 8785 14998
+ 4766 16499
= 16578 1
+ 5095 14998
+ 4758 16499
= 16581 8498
spec 3799 112 3800
refl 16580
law 16584
subst 16582 14998 1967 16583 16585
+ 1 16499
= 16578 16587
refl 16577
law 16589
subst 16588 8785 5095 9109 16590
subst 16579 16580 16541 16586 16591
* 553 8
+ 4766 3772
= 16593 16594
* 590 8
+ 3832 3771
= 16596 16597
all 16598
spec 74 247 2032
spec 16599 1 16600
spec 16595 112 16601
subst 16576 16577 16541 16592 16602
refl 16573
law 16604
subst 16575 16567 16541 16603 16605
+ 1 16570
= 16571 16607
= 16569 1
+ 59 2037
+ 69 1953
= 16611 11491
refl 16610
law 16613
subst 16612 59 64 10693 16614
spec 8638 1 8639
spec 72 112 16616
subst 16609 16610 16540 16615 16617
refl 16568
law 16619
subst 16608 16566 16540 16618 16620
subst 16572 16573 16542 16606 16621
* 16537 1
+ 70 3772
= 16623 16624
* 135 1
+ 729 59
= 16626 16627
all 16628
spec 80 5 2032
spec 16629 247 16630
spec 16625 3582 16631
subst 16539 16568 16542 16622 16632
subst 16539 16542 16530 16565 16633
* 16535 113
* 16537 6857
= 16636 16623
refl 16635
law 16638
subst 16637 113 3582 15942 16639
* 1 6857
= 16532 16641
spec 8732 5 8733
refl 16531
law 16644
subst 16642 885 16535 16643 16645
subst 16534 16635 16536 16640 16646
subst 16534 16536 16530 16634 16647
subst 16533 16531 16530 16648 16645
+ 5095 2037
+ 64 16650
+ 1967 16651
+ 4758 1953
+ 3788 16653
+ 16544 16654
= 16655 1
+ 1967 16650
+ 64 16657
+ 16544 16653
+ 3788 16659
= 16660 9291
= 16659 1
+ 1967 2037
+ 5095 16663
+ 16544 1953
+ 4758 16665
= 16666 8498
+ 16544 1
+ 1 16544
= 16668 16669
spec 15 1967 2032
spec 16670 2037 16671
refl 16664
law 16673
subst 16667 16663 16528 16672 16674
+ 16544 8498
+ 4758 16668
= 16676 16677
* 247 590
+ 16679 8
+ 16679 1
+ 5 16681
= 16680 16682
all 16683
spec 34 1967 2032
spec 16684 5095 16685
spec 16678 2037 16686
subst 16662 16664 16529 16675 16687
refl 16658
law 16689
subst 16661 16657 16529 16688 16690
+ 16544 9291
+ 3788 16668
= 16692 16693
spec 16684 64 16685
spec 16694 16650 16695
subst 16656 16658 16530 16691 16696
* 885 1
+ 2037 16698
+ 1967 16699
+ 16544 16518
= 16701 16668
= 16518 1
+ 64 5095
+ 2037 16704
+ 3788 4758
+ 1953 16706
= 16707 1
+ 2037 5095
+ 64 16709
+ 1953 4758
+ 3788 16711
= 16712 9291
spec 11492 5095 11493
refl 16710
law 16715
subst 16713 16709 16650 16714 16716
spec 15965 5095 15966
subst 16708 16710 16651 16717 16718
= 16518 1954
= 16517 1
* 16535 1
* 16537 5
= 16723 1
+ 59 8785
+ 69 4766
= 16726 1
+ 64 8785
+ 3788 4766
= 16729 9291
refl 16728
law 16731
subst 16730 8785 5095 9109 16732
= 16726 9113
refl 16725
law 16735
subst 16734 59 64 10693 16736
subst 16727 16728 16704 16733 16737
spec 16625 1 16631
subst 16724 16725 16704 16738 16739
= 16517 64
refl 16698
law 16742
subst 16741 885 16535 16643 16743
subst 16721 16722 16704 16740 16744
refl 16699
law 16746
subst 16720 16698 16704 16745 16747
subst 16703 16705 16651 16719 16748
refl 16700
law 16750
subst 16702 16699 16651 16749 16751
+ 1 16518
= 16519 16753
+ 14998 16699
refl 16755
law 16756
subst 16754 14998 1967 16583 16757
subst 16527 16700 16652 16752 16758
subst 16527 16652 16530 16697 16759
subst 16527 16530 16531 16649 16760
subst 16521 113 17 16526 16761
subst 16511 885 127 16516 16762
mp 16507 16508 16763
intro 16764
mp 16504 2032 16765
intro 16766
gen 16767
mp 116 2032 16768
intro 16769
dne 16770
mp 16498 2032 16771
intro 16772
gen 16773
mp 131 2032 16774
intro 16775
dne 16776
intro 16777
intro 16778
gen 16779
gen 16780
gen 16781
gen 16782
mp 158 16494 16783
intro 16784
+ 1258 1
= 16786 133
imp 16787 89
all 16788
imp 16789 89
+ 553 127
+ 16791 1
= 16792 1258
imp 16793 89
all 16794
imp 16795 89
+ 1258 8
= 16797 133
spec 16794 8 2032
+ 16791 18
= 16800 3582
+ 8419 1
= 16800 16802
= 16800 1
+ 112 247
+ 5 16805
+ 1 16806
+ 885 113
+ 8419 6857
= 1 16809
= 16809 1
+ 16535 3582
+ 16537 15864
= 16813 1
+ 1 16805
+ 5 16815
spec 32 16805 8893
+ 247 3582
+ 5 16818
+ 553 15864
+ 17 16820
= 16821 25
= 16820 1
+ 1 1258
+ 5 16791
= 16825 8
spec 8732 112 8733
refl 16824
law 16828
subst 16826 1258 16805 16827 16829
+ 553 8
+ 5 1111
= 16831 16832
+ 590 8
+ 5 1748
= 16834 16835
all 16836
spec 34 247 2032
spec 16837 1 16838
spec 16833 112 16839
subst 16823 16824 16815 16830 16840
refl 16819
law 16842
subst 16822 16818 16815 16841 16843
+ 16537 1
+ 17 1111
= 16845 16846
spec 8528 247 8529
spec 16847 3582 16848
subst 16814 16819 16816 16844 16849
subst 16814 16816 16807 16817 16850
+ 16535 113
+ 16537 6857
= 16853 16845
refl 16852
law 16855
subst 16854 113 3582 15942 16856
+ 1 6857
= 16809 16858
refl 16808
law 16860
subst 16859 885 16535 16643 16861
subst 16811 16852 16812 16857 16862
subst 16811 16812 16807 16851 16863
subst 16810 16808 16807 16864 16861
+ 16805 13
+ 127 553
+ 16867 8579
= 16868 1
+ 1 16535
+ 112 16870
+ 5 16537
+ 127 16872
= 16873 1
+ 112 16535
+ 1 16875
+ 127 16537
+ 5 16877
= 16878 8
+ 127 25
= 16880 16446
spec 9036 5 9037
spec 16881 247 16882
refl 16876
law 16884
subst 16879 16875 16806 16883 16885
spec 9046 16535 9047
subst 16874 16876 16807 16886 16887
+ 247 13
+ 112 16889
+ 553 8579
+ 127 16891
= 16892 128
= 16891 1
+ 1 885
+ 5 8419
= 16896 8
refl 16895
law 16898
subst 16897 885 16535 16643 16899
spec 16833 5 16839
subst 16894 16895 16870 16900 16901
refl 16890
law 16903
subst 16893 16889 16870 16902 16904
+ 16867 1
+ 127 1111
= 16906 16907
+ 885 1
= 16909 9033
all 16910
spec 23 112 2032
spec 16911 247 16912
spec 16908 13 16913
subst 16869 16890 16871 16905 16914
subst 16869 16871 16807 16888 16915
+ 16805 8
+ 16867 18
= 16918 16906
refl 16917
law 16920
subst 16919 8 13 8835 16921
+ 1 18
= 16800 16923
refl 16797
law 16925
subst 16924 1258 16805 16827 16926
subst 16804 16917 16866 16922 16927
subst 16804 16866 16807 16916 16928
subst 16804 16807 16808 16865 16929
subst 16803 113 17 16526 16930
subst 16801 885 127 16516 16931
mp 16798 16799 16932
intro 16933
mp 16796 2032 16934
intro 16935
gen 16936
mp 116 2032 16937
intro 16938
dne 16939
mp 16790 2032 16940
intro 16941
gen 16942
mp 131 2032 16943
intro 16944
dne 16945
intro 16946
intro 16947
gen 16948
gen 16949
gen 16950
gen 16951
mp 145 16785 16952
intro 16953
= 9044 17
spec 13028 8 2032
+ 247 18
= 16957 1
= 16957 13
= 1 6742
subst 16960 6857 112 2032 6864
refl 112
law 16962
subst 10439 112 6857 16961 16963
+ 1 15864
+ 6742 5
= 1 16966
= 16966 1
+ 7045 5
= 16969 1
+ 5 5301
spec 32 127 8893
+ 17 885
= 16973 25
spec 8800 1 8801
refl 9045
law 16976
subst 16974 128 5301 16975 16977
+ 7045 1
+ 17 1862
= 16979 16980
spec 8528 127 8529
spec 16981 1 16982
subst 16970 9045 16971 16978 16983
subst 16970 16971 16965 16972 16984
= 16966 13
spec 8800 5 8801
refl 9340
law 16988
subst 16986 6857 15864 16987 16989
subst 16968 16468 16965 16985 16990
subst 16967 9340 16965 16991 16989
+ 127 13
+ 247 8579
= 16994 1
+ 5 6742
= 16996 8
refl 16858
law 16998
subst 16997 6857 15864 16987 16999
all 16833
spec 34 127 2032
spec 17001 1 17002
spec 9035 5 17003
subst 16995 16858 16965 17000 17004
= 16957 1862
refl 9044
law 17007
subst 17006 8 13 8835 17008
subst 16958 16993 16965 17005 17009
subst 16958 16965 9340 16992 17010
subst 16959 6857 112 16964 17011
subst 16958 113 17 16526 17012
mp 16955 16956 17013
intro 17014
mp 13030 2032 17015
intro 17016
gen 17017
mp 116 2032 17018
intro 17019
dne 17020
mp 3460 2032 17021
intro 17022
gen 17023
mp 116 2032 17024
intro 17025
dne 17026
intro 17027
intro 17028
gen 17029
gen 17030
gen 17031
mp 126 16954 17032
intro 17033
= 11202 1
spec 106 0 2032
= 11204 1
subst 17037 5 1 2032 11208
mp 17035 17036 17038
intro 17039
intro 17040
gen 17041
gen 17042
mp 111 17034 17043
intro 17044
= 11229 193
spec 100 51 2032
= 1 6
subst 17048 193 231 11248 16263
subst 11233 231 193 17049 11231
mp 17046 17047 17050
intro 17051
gen 17052
mp 103 17045 17053
intro 17054
spec 95 1 2032
spec 3 1 2032
mp 3 17056 17057
intro 17058
gen 17059
mp 98 17055 17060
intro 17061
= 11234 1
spec 90 0 2032
mp 17063 17064 11238
intro 17065
gen 17066
mp 93 17062 17067
intro 17068
* 69 193
* 17 221
= 17070 17071
imp 84 17072
all 17073
* 59 0
* 1 0
* 5 17076
= 17075 17077
ind 84
* 69 0
= 17080 1
* 5 0
* 17 0
= 17083 70
= 1 17082
mul0 1
law 17086
refl 17076
law 17088
subst 17085 17076 0 17087 17089
refl 17082
law 17091
subst 17084 0 17076 17090 17092
= 1 17083
mul0 5
law 17095
subst 17094 17082 0 17096 17092
subst 3700 17082 17077 17093 17097
mul0 59
law 17099
subst 17081 0 17077 17098 17100
mp 17078 17079 17101
* 314 6
= 17103 1
+ 82 69
* 314 5
+ 17106 314
= 17107 1
+ 83 69
+ 11913 314
= 17110 1
+ 59 5
* 17 17112
+ 69 17
* 112 17114
= 17115 729
= 1 15838
mulS 5 1
law 17118
refl 221
law 17120
subst 17117 221 17112 17119 17121
refl 17113
law 17123
subst 17116 17112 221 17122 17124
= 1 17115
* 112 350
+ 11913 729
= 17127 17128
spec 9474 59 9475
spec 17129 5 17130
subst 17126 17113 17109 17131 17124
subst 17111 17113 17071 17125 17132
= 17107 10986
refl 17105
law 17135
subst 17134 82 83 2032 17136
subst 17108 17109 17071 17133 17137
mulS 69 1
law 17139
subst 17104 17105 17071 17138 17140
intro 17141
gen 17142
mp 17074 17102 17143
gen 17144
gen 17145
mp 87 17069 17146
intro 17147
* 1648 5
= 17149 1
* 1 18
* 5 1648
= 17152 1
+ 10602 64
+ 2037 3788
= 17155 1
+ 70 64
+ 148 3788
= 17158 328
spec 66 1 2032
spec 65 5 17160
refl 17157
law 17162
subst 17159 64 59 17161 17163
= 17155 15918
spec 65 17 17160
refl 17154
law 17167
subst 17165 10602 70 17166 17168
subst 17156 17157 77 17164 17169
* 5 113
+ 2037 59
= 17171 17172
spec 73 17 8675
spec 17173 5 17174
subst 17153 17154 77 17170 17175
* 1648 1
* 1 1648
= 17177 17178
spec 66 18 2032
spec 17179 1 17180
subst 17150 17151 77 17176 17181
gen 17182
gen 17183
gen 17184
mp 81 17148 17185
intro 17186
* 17 16043
+ 69 220
= 17188 17189
imp 72 17190
all 17191
* 5 11234
+ 59 17082
= 17193 17194
ind 72
* 17 11202
= 17197 1
= 69 1
+ 59 0
+ 69 0
= 17201 350
refl 17200
law 17203
subst 17202 0 17082 17097 17204
= 1 17201
add0 59
law 17207
subst 17206 17200 59 17208 17204
subst 17199 17200 17194 17205 17209
= 17197 70
refl 17193
law 17212
subst 17211 11234 1 11238 17213
subst 17198 59 17194 17210 17214
mp 17195 17196 17215
* 112 16060
= 17217 1
* 17 9
* 112 16058
= 17220 1
+ 68 17
* 112 18
+ 17223 112
= 17224 1
+ 71 17
+ 314 148
+ 17227 112
= 17228 1
+ 70 17
+ 69 17230
+ 148 112
+ 314 17232
= 17233 315
mulS 17 1
law 17235
subst 15758 220 17230 17236 15760
refl 17231
law 17238
subst 17234 17230 220 17237 17239
+ 17227 1
+ 314 328
= 17241 17242
+ 14988 1
+ 274 8
= 17244 17245
all 17246
spec 23 69 2032
spec 17247 70 17248
spec 17243 17 17249
subst 17229 17231 17189 17240 17250
= 17224 3582
refl 17222
law 17253
subst 17252 68 71 2032 17254
subst 17225 17226 17189 17251 17255
mulS 17 8
law 17257
subst 17221 17222 17189 17256 17258
= 17217 729
refl 17188
law 17261
subst 17260 16043 9 16063 17262
subst 17218 17219 17189 17259 17263
intro 17264
gen 17265
mp 17192 17216 17266
gen 17267
gen 17268
mp 75 17187 17269
intro 17270
= 221 14122
imp 65 17272
all 17273
= 17076 48
ind 65
= 17082 1
* 0 5
= 1 17278
spec 49 1 2032
refl 48
law 17281
subst 17279 48 0 17280 17282
subst 17277 0 48 17283 17087
mp 17275 17276 17284
= 15838 1
= 17114 1
+ 64 5
= 1 6177
spec 62 1 2032
spec 61 5 17290
refl 14122
law 17292
subst 17289 14122 17288 17291 17293
= 17114 42
refl 17112
law 17296
subst 17295 59 64 2032 17297
subst 17287 17288 14122 17294 17298
subst 17286 17112 14122 17299 17119
intro 17300
gen 17301
mp 17274 17285 17302
gen 17303
mp 67 17271 17304
intro 17305
* 6 193
+ 221 193
= 17307 17308
imp 61 17309
all 17310
+ 17076 0
= 14262 17312
ind 61
= 14266 1
+ 17082 0
= 1 17316
add0 17076
law 17318
refl 17312
law 17320
subst 17317 17312 17076 17319 17321
subst 3700 17076 17312 17322 17090
subst 17315 0 17312 17323 14270
mp 17313 17314 17324
* 168 6
= 17326 1
+ 475 168
= 17328 1
+ 60 6
+ 69 5
+ 17331 168
= 17332 1
+ 60 5
s 17334
+ 17331 17
s 17336
= 17337 1
+ 17112 1
s 17339
+ 17114 5
s 17341
= 17342 1
+ 17112 193
+ 17114 6
= 17345 16288
refl 17344
law 17347
subst 17346 17112 221 17122 17348
= 1 17345
addS 17112 1
law 17351
subst 17350 17344 17340 17352 17348
subst 17343 17344 17308 17349 17353
= 17337 193
+ 17331 1
+ 350 5
= 17356 17357
+ 868 1
+ 315 5
= 17359 17360
all 17361
spec 29 59 2032
spec 17362 1 17363
spec 17358 5 17364
refl 17335
law 17366
subst 17355 17334 17339 17365 17367
subst 17338 17340 17308 17354 17368
addS 60 5
law 17370
subst 17333 17335 17308 17369 17371
= 17328 16292
subst 17373 58 60 2032 14390
subst 17329 17330 17308 17372 17374
mulS 6 1
law 17376
subst 17327 14388 17308 17375 17377
intro 17378
gen 17379
mp 17311 17325 17380
gen 17381
mp 63 17306 17382
intro 17383
* 51 193
= 17385 193
imp 56 17386
all 17387
* 51 0
= 17389 0
ind 56
mul0 51
law 17392
mp 17390 17391 17393
* 51 6
= 17395 1
+ 55 51
+ 456 51
= 17398 1
+ 55 0
s 17400
+ 456 0
s 17402
= 17403 1
s 55
= 457 193
refl 17405
law 17407
subst 17406 55 1 2032 17408
= 17403 193
add0 55
law 17411
refl 17401
law 17413
subst 17410 17400 55 17412 17414
subst 17404 17405 193 17409 17415
addS 55 0
law 17417
subst 17399 17401 193 17416 17418
mulS 51 1
law 17420
subst 17396 17397 193 17419 17421
intro 17422
gen 17423
mp 17388 17394 17424
mp 57 17384 17425
intro 17426
= 8621 1
+ 17076 1
+ 17082 5
= 17430 1
= 17430 13
refl 17429
law 17433
subst 17432 17076 0 17087 17434
subst 17431 2 1 17057 17435
mulS 1 0
law 17437
subst 17428 17429 1 17436 17438
gen 17439
mp 54 17427 17440
intro 17441
* 0 193
= 17443 0
imp 49 17444
all 17445
* 0 0
= 17447 0
ind 49
mul0 0
law 17450
mp 17448 17449 17451
* 0 6
= 17453 1
+ 48 0
+ 17278 0
= 17456 1
add0 48
law 17458
subst 17457 48 0 2032 17459
mulS 0 1
law 17461
subst 17454 17455 0 17460 17462
intro 17463
gen 17464
mp 17446 17452 17465
mp 50 17442 17466
intro 17467
= 113 25
imp 17469 3687
= 128 8
imp 17471 15771
all 17472
spec 40 17 2032
spec 17473 5 17474
spec 17470 1 17475
= 135 1
= 16342 1
spec 14 5 11230
subst 17478 13 8 17479 2032
subst 17477 42 8 17480 16378
mp 36 17476 17481
intro 17482
gen 17483
gen 17484
gen 17485
mp 47 17468 17486
intro 17487
+ 17 193
= 17489 16043
imp 17490 37
imp 38 17491
all 17492
= 11202 11234
imp 17494 104
ind 38
subst 17037 11234 1 11238 2032
subst 291 11202 1 17497 16304
intro 17498
mp 17495 17496 17499
= 16337 9
inj 25 8
law 17502
+ 112 6
= 17504 1
subst 17505 16043 9 16063 2032
= 1 17504
addS 17 1
law 17508
refl 17489
law 17510
subst 17507 17489 16337 17509 17511
subst 16340 17489 9 17506 17512
mp 17501 17503 17513
mp 36 2032 17514
intro 17515
intro 17516
gen 17517
mp 17493 17500 17518
gen 17519
gen 17520
mp 41 17488 17521
intro 17522
+ 112 18
= 17524 1
+ 1648 5
= 17526 1
+ 8579 1
+ 17 112
+ 17529 1
= 17530 9318
spec 8528 17 8529
spec 17531 1 17532
= 17526 13
spec 7048 5 7049
refl 19
law 17536
subst 17534 18 8579 17535 17537
subst 17527 17528 31 17533 17538
= 1 17526
+ 1648 1
= 17541 9317
spec 9342 5 9343
spec 17542 1 17543
subst 17540 19 20 17544 17537
subst 17525 19 31 17539 17545
gen 17546
gen 17547
gen 17548
mp 35 17523 17549
intro 17550
+ 17 13
+ 135 17
= 1 17553
spec 9342 1 9343
spec 8527 5 17555
refl 26
law 17557
subst 17554 26 17552 17556 17558
= 17524 113
refl 20
law 17561
subst 17560 8 13 8835 17562
subst 17525 17552 26 17559 17563
subst 17527 20 26 17564 17544
gen 17565
gen 17566
gen 17567
mp 30 17551 17568
intro 17569
+ 18 193
+ 17 16043
= 17571 17572
imp 21 17573
all 17574
+ 8 0
+ 5 11234
= 17576 17577
ind 21
+ 18 0
= 17580 1
= 1 11202
refl 11234
law 17583
subst 17582 11234 1 11238 17584
refl 8
law 17586
subst 3581 1 11234 17585 17587
add0 8
law 17589
subst 17581 8 17577 17588 17590
mp 17578 17579 17591
+ 1648 6
= 17593 1
s 19
s 17526
= 17596 1
s 20
s 17524
= 17599 1
+ 17 9
+ 112 16058
= 17602 113
refl 17601
law 17604
subst 17603 9 16043 16066 17605
= 1 17602
addS 17 8
law 17608
subst 17607 17601 17598 17609 17605
subst 17600 17601 17572 17606 17610
= 17596 193
refl 17595
law 17613
subst 17612 19 20 2032 17614
subst 17597 17598 17572 17611 17615
addS 18 1
law 17617
subst 17594 17595 17572 17616 17618
intro 17619
gen 17620
mp 17575 17592 17621
gen 17622
gen 17623
mp 24 17570 17624
intro 17625
= 16043 11172
imp 14 17627
all 17628
= 11234 2
ind 14
+ 0 5
= 1 17632
refl 2
law 17634
subst 17633 2 1 17057 17635
subst 17035 1 2 17636 11238
mp 17630 17631 17637
s 13
= 1 11175
spec 11 1 2032
spec 10 5 17641
subst 17640 11172 17639 17642 11250
= 16058 193
refl 9
law 17645
subst 17644 8 13 2032 17646
subst 16059 17639 11172 17643 17647
subst 16300 9 11172 17648 16063
intro 17649
gen 17650
mp 17629 17638 17651
gen 17652
mp 16 17626 17653
intro 17654
+ 6 193
s 16043
= 17656 17657
imp 10 17658
all 17659
+ 193 0
= 17661 11235
ind 10
+ 6 0
= 17664 1
subst 16241 1 11234 17585 16263
add0 193
law 17667
subst 17665 193 11235 17666 17668
mp 17662 17663 17669
+ 168 6
= 17671 1
s 7
s 11178
= 17674 1
s 9
s 16058
= 17677 193
refl 17676
law 17679
subst 17678 9 16043 16066 17680
= 17674 193
refl 17673
law 17683
subst 17682 7 9 2032 17684
subst 17675 17676 17657 17681 17685
addS 6 1
law 17687
subst 17672 17673 17657 17686 17688
intro 17689
gen 17690
mp 17660 17670 17691
gen 17692
mp 12 17655 17693
intro 17694
+ 0 193
= 17696 193
imp 3 17697
all 17698
+ 0 0
= 17700 0
ind 3
add0 0
law 17703
mp 17701 17702 17704
+ 0 6
= 17706 1
s 2
s 17632
= 17709 193
refl 17708
law 17711
subst 17710 2 1 2032 17712
addS 0 1
law 17714
subst 17707 17708 193 17713 17715
intro 17716
gen 17717
mp 17699 17705 17718
mp 4 17695 17719"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n2) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n3) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n9) = (n0 + n1))) → ((((∀ n10 : Nat, ((((n0 + n1) + n10) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = n9) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n9) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((n5 * n6) + n7) = n4) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n6))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n2) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n2 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n3) = n8))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = (n0 + n1))) → (((Nat.succ 0) + n9) = (n0 + n1))) ∧ ((∃ n10 : Nat, (((n0 + n1) + n10) = (Nat.succ 0))) → (n9 = 0))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = n1)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = n9)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = n9) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n9)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))))) ∧ (n4 = (n7 * n8)))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) ∧ (((n5 * n6) + n7) = n4))))) → (n3 = n6))))))))))))) :=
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
