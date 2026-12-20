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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
v n8
s 15
+ 16 2
v n7
= 17 18
imp 19 6
all 20
imp 21 6
v n5
= 23 0
imp 22 24
+ 18 2
= 26 15
imp 27 6
all 28
imp 29 6
v n10
v n3
+ 31 32
v n11
= 33 34
s 1
+ 36 2
* 1 10
s 38
= 37 39
imp 40 6
all 41
imp 42 6
* 2 39
+ 44 1
= 4 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 43 50
imp 51 6
s 4
+ 53 2
v n16
= 54 55
imp 56 6
all 57
imp 58 6
s 10
+ 60 2
* 53 32
s 62
= 61 63
imp 64 6
all 65
imp 66 6
v n4
* 2 63
+ 69 10
= 68 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 67 75
imp 76 6
* 53 10
s 78
+ 79 2
s 53
* 81 32
s 82
= 80 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 78
= 68 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 77 96
imp 59 97
all 98
all 99
s 23
+ 101 2
v n14
s 103
* 104 10
s 105
= 102 106
imp 107 6
all 108
imp 109 6
* 2 106
+ 111 23
= 4 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 110 117
imp 118 6
imp 119 6
imp 100 120
imp 121 6
imp 122 6
imp 52 123
imp 124 6
imp 125 6
all 126
imp 127 6
imp 128 6
all 129
imp 130 6
v n15
= 54 132
imp 133 6
all 134
imp 135 6
imp 136 97
all 137
all 138
s 68
+ 140 2
v n13
s 142
* 143 10
s 144
= 141 145
imp 146 6
all 147
imp 148 6
* 2 145
+ 150 68
= 4 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 149 156
imp 157 6
imp 158 6
imp 139 159
imp 160 6
imp 161 6
imp 52 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
all 168
imp 169 6
= 54 15
imp 171 6
all 172
imp 173 6
imp 174 97
all 175
all 176
s 32
+ 178 2
v n6
s 180
* 181 10
s 182
= 179 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 32
= 4 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
imp 196 6
imp 177 197
imp 198 6
imp 199 6
imp 52 200
imp 201 6
imp 202 6
all 203
imp 204 6
imp 205 6
all 206
imp 207 6
* 10 2
v n9
* 209 210
= 211 4
imp 212 6
imp 208 213
imp 214 6
imp 215 6
imp 170 216
imp 217 6
imp 218 6
imp 131 219
imp 220 6
imp 221 6
imp 35 222
imp 223 6
imp 224 6
all 225
imp 226 6
imp 227 6
all 228
imp 229 6
imp 230 6
all 231
imp 232 6
imp 233 6
all 234
imp 235 6
imp 30 236
imp 237 6
imp 25 238
imp 239 6
= 3 15
imp 241 6
all 242
imp 243 6
+ 1 68
= 245 18
imp 244 246
+ 15 2
= 248 1
imp 249 6
all 250
imp 251 6
= 68 0
imp 252 253
imp 254 6
imp 247 255
imp 256 6
= 3 18
imp 258 6
all 259
imp 260 6
+ 1 32
= 262 180
imp 261 263
= 26 1
imp 265 6
all 266
imp 267 6
= 32 0
imp 268 269
imp 270 6
imp 264 271
imp 272 6
= 102 68
imp 274 6
all 275
imp 276 6
= 4 0
imp 277 278
+ 68 2
= 280 23
imp 281 6
all 282
imp 283 6
+ 18 32
= 285 15
= 54 142
imp 287 6
all 288
imp 289 6
imp 290 97
all 291
all 292
s 34
* 294 10
s 295
= 102 296
imp 297 6
all 298
imp 299 6
* 2 296
+ 301 23
= 4 302
imp 303 6
all 304
imp 305 6
imp 306 6
imp 300 307
imp 308 6
imp 309 6
imp 293 310
imp 311 6
imp 312 6
imp 52 313
imp 314 6
imp 315 6
all 316
imp 317 6
imp 318 6
all 319
imp 320 6
v n12
= 54 322
imp 323 6
all 324
imp 325 6
imp 326 97
all 327
all 328
s 31
* 330 10
s 331
= 141 332
imp 333 6
all 334
imp 335 6
* 2 332
+ 337 68
= 4 338
imp 339 6
all 340
imp 341 6
imp 342 6
imp 336 343
imp 344 6
imp 345 6
imp 329 346
imp 347 6
imp 348 6
imp 52 349
imp 350 6
imp 351 6
all 352
imp 353 6
imp 354 6
all 355
imp 356 6
* 209 180
= 358 4
imp 359 6
imp 208 360
imp 361 6
imp 362 6
imp 357 363
imp 364 6
imp 365 6
imp 321 366
imp 367 6
imp 368 6
imp 286 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 284 383
imp 384 6
imp 279 385
imp 386 6
+ 1 10
= 388 18
imp 244 389
= 10 0
imp 252 391
imp 392 6
imp 390 393
imp 394 6
= 54 18
imp 396 6
all 397
imp 398 6
= 2 0
imp 399 400
= 26 4
imp 402 6
all 403
imp 404 6
= 33 23
= 54 31
imp 407 6
all 408
imp 409 6
imp 410 97
all 411
all 412
* 16 10
s 414
= 102 415
imp 416 6
all 417
imp 418 6
* 2 415
+ 420 23
= 4 421
imp 422 6
all 423
imp 424 6
imp 425 6
imp 419 426
imp 427 6
imp 428 6
imp 413 429
imp 430 6
imp 431 6
imp 52 432
imp 433 6
imp 434 6
all 435
imp 436 6
imp 437 6
all 438
imp 439 6
* 209 68
= 441 4
imp 442 6
imp 208 443
imp 444 6
imp 445 6
imp 170 446
imp 447 6
imp 448 6
imp 440 449
imp 450 6
imp 451 6
imp 406 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
all 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 463 6
all 464
imp 465 6
imp 405 466
imp 467 6
imp 401 468
imp 469 6
+ 4 2
= 23 471
imp 470 472
imp 395 473
imp 387 474
imp 273 475
imp 257 476
imp 240 477
all 478
all 479
all 480
all 481
all 482
all 483
imp 14 484
imp 9 485
all 486
all 487"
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
+ 380 17
= 1446 127
= 1046 127
imp 1448 89
all 1449
imp 1450 89
imp 1451 1306
= 128 446
imp 1453 89
all 1454
imp 1455 89
+ 597 112
= 1457 765
= 169 1047
imp 1459 89
all 1460
imp 1461 89
imp 1462 297
all 1463
all 1464
s 1179
* 1466 5
s 1467
= 1046 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 446
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
imp 1465 1482
imp 1483 89
imp 1484 89
imp 258 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
= 637 1323
imp 1494 89
all 1495
imp 1496 89
+ 1328 127
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 1505 89
imp 1320 1506
imp 1507 89
imp 1508 89
imp 258 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 1378
imp 1518 89
imp 1519 89
imp 1493 1520
imp 1521 89
imp 1522 89
imp 1458 1523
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
imp 1456 1537
imp 1538 89
imp 1452 1539
imp 1540 89
= 1046 636
imp 1542 89
all 1543
imp 1544 89
imp 1545 191
= 637 446
imp 1547 89
all 1548
imp 1549 89
+ 1022 112
= 1551 765
= 169 1085
imp 1553 89
all 1554
imp 1555 89
imp 1556 297
all 1557
all 1558
s 1321
* 1560 5
s 1561
= 637 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 127
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1559 1576
imp 1577 89
imp 1578 89
imp 258 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 1272
imp 1588 89
imp 1589 89
imp 1493 1590
imp 1591 89
imp 1592 89
imp 1552 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1550 1607
imp 1608 89
imp 1546 1609
imp 1610 89
s 638
+ 1612 1
= 1613 636
imp 1614 89
all 1615
imp 1616 89
imp 1617 216
= 1551 1222
= 169 1048
imp 1620 89
all 1621
imp 1622 89
imp 1623 297
all 1624
all 1625
s 1466
* 1627 5
s 1628
= 1046 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 446
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1642 89
imp 1626 1643
imp 1644 89
imp 1645 89
imp 258 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
+ 446 127
* 59 1655
= 1656 17
imp 1657 89
imp 1146 1658
imp 1659 89
imp 1660 89
imp 1587 1661
imp 1662 89
imp 1663 89
imp 1654 1664
imp 1665 89
imp 1666 89
imp 1619 1667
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
imp 1678 89
all 1679
imp 1680 89
imp 642 1681
imp 1682 89
imp 1618 1683
imp 1684 89
imp 1611 1685
imp 1541 1686
imp 1447 1687
all 1688
all 1689
all 1690
all 1691
all 1692
= 51 0
imp 180 1694
+ 127 112
= 1696 127
= 169 798
imp 1698 89
all 1699
imp 1700 89
imp 1701 297
all 1702
all 1703
* 1022 5
s 1705
= 1046 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 446
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 258 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 637 1706
imp 1732 89
all 1733
imp 1734 89
+ 1711 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 1743 89
imp 1704 1744
imp 1745 89
imp 1746 89
imp 258 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
* 59 51
= 1756 17
imp 1757 89
imp 1146 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
imp 1731 1764
imp 1765 89
imp 1766 89
imp 1697 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 92 1781
imp 1782 89
imp 1695 1783
imp 1784 89
all 1785
= 0 0
imp 186 1787
= 1696 446
= 1046 1224
imp 1790 89
all 1791
imp 1792 89
+ 1229 446
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 89
imp 1221 1802
imp 1803 89
imp 1804 89
imp 258 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
* 59 0
= 1814 17
imp 1815 89
imp 1146 1816
imp 1817 89
imp 1818 89
imp 1755 1819
imp 1820 89
imp 1821 89
imp 1813 1822
imp 1823 89
imp 1824 89
imp 1789 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 204 1839
imp 1840 89
imp 1788 1841
imp 1842 89
imp 186 1843
all 1844
all 1845
= 637 380
imp 1847 89
all 1848
imp 1849 89
imp 1850 191
= 740 127
imp 1852 89
all 1853
imp 1854 89
+ 848 112
= 1856 597
= 169 1466
imp 1858 89
all 1859
imp 1860 89
imp 1861 297
all 1862
all 1863
s 1187
* 1865 5
s 1866
= 637 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 127
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1864 1881
imp 1882 89
imp 1883 89
imp 258 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 1272
imp 1893 89
imp 1894 89
imp 1348 1895
imp 1896 89
imp 1897 89
imp 1857 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1855 1912
imp 1913 89
imp 1851 1914
imp 1915 89
+ 859 1
= 1917 380
imp 1918 89
all 1919
imp 1920 89
imp 1921 216
= 740 636
imp 1923 89
all 1924
imp 1925 89
= 1856 1022
= 1046 1562
imp 1928 89
all 1929
imp 1930 89
+ 1567 446
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1559 1940
imp 1941 89
imp 1942 89
imp 258 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1892 1661
imp 1952 89
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
imp 1927 1957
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
imp 1968 89
all 1969
imp 1970 89
imp 1926 1971
imp 1972 89
imp 1922 1973
imp 1974 89
imp 1916 1975
imp 1402 1976
all 1977
all 1978
all 1979
all 1980
= 17 0
imp 1617 1982
* 59 590
= 1984 17
imp 1985 89
imp 1146 1986
imp 1987 89
imp 1988 89
imp 1587 1989
imp 1990 89
imp 1991 89
imp 1654 1992
imp 1993 89
imp 1994 89
imp 1619 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 642 2009
imp 2010 89
imp 1983 2011
imp 2012 89
= 17 8
imp 1611 2014
imp 1541 2015
imp 2013 2016
all 2017
all 2018
all 2019
all 2020
all 2021
= 18 112
imp 1311 2023
imp 132 1306
imp 2025 89
imp 2024 2026
imp 2027 89
imp 1311 454
imp 132 191
imp 2030 89
imp 2029 2031
imp 2032 89
imp 2033 104
imp 2028 2034
all 2035
all 2036
all 2037
all 2038
imp 1451 1982
imp 1517 1989
imp 2041 89
imp 2042 89
imp 1493 2043
imp 2044 89
imp 2045 89
imp 1458 2046
imp 2047 89
imp 2048 89
all 2049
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
imp 1456 2060
imp 2061 89
imp 2040 2062
imp 2063 89
= 446 0
imp 1617 2065
* 59 798
= 2067 17
imp 2068 89
imp 1146 2069
imp 2070 89
imp 2071 89
imp 1587 2072
imp 2073 89
imp 2074 89
imp 1654 2075
imp 2076 89
imp 2077 89
imp 1619 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 642 2092
imp 2093 89
imp 2066 2094
imp 2095 89
s 848
+ 2097 1
= 2098 638
imp 2099 89
all 2100
imp 2101 89
= 590 0
imp 2102 2103
= 1046 848
imp 2105 89
all 2106
imp 2107 89
+ 1222 112
= 2109 1187
s 1076
= 169 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 297
all 2116
all 2117
s 1085
* 2119 5
s 2120
= 1046 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 446
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2134 89
imp 2118 2135
imp 2136 89
imp 2137 89
imp 258 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
= 637 1629
imp 2147 89
all 2148
imp 2149 89
+ 1634 127
= 17 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2150 2156
imp 2157 89
imp 2158 89
imp 1626 2159
imp 2160 89
imp 2161 89
imp 258 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
* 59 1036
= 2171 17
imp 2172 89
imp 1146 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2178 89
imp 2146 2179
imp 2180 89
imp 2181 89
imp 2110 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2108 2196
imp 2197 89
imp 2104 2198
imp 2199 89
+ 848 1
= 2201 446
imp 2202 89
all 2203
imp 2204 89
= 112 0
imp 2205 2206
+ 446 1
= 2208 590
imp 2209 89
all 2210
imp 2211 89
+ 765 112
= 2213 798
= 1046 1087
imp 2215 89
all 2216
imp 2217 89
+ 1092 446
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2226 89
imp 1083 2227
imp 2228 89
imp 2229 89
imp 258 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
= 637 1468
imp 2239 89
all 2240
imp 2241 89
+ 1473 127
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
imp 2250 89
imp 1465 2251
imp 2252 89
imp 2253 89
imp 258 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
* 59 597
= 2263 17
imp 2264 89
imp 1146 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 2270 89
imp 2238 2271
imp 2272 89
imp 2273 89
imp 2214 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2212 2288
imp 2289 89
imp 2207 2290
imp 2291 89
= 2201 638
imp 2293 89
all 2294
imp 2295 89
imp 2296 191
= 1046 590
imp 2298 89
all 2299
imp 2300 89
= 2109 798
imp 2170 1272
imp 2303 89
imp 2304 89
imp 2238 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 89
all 2311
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
imp 2301 2322
imp 2323 89
imp 2297 2324
imp 2325 89
= 590 113
imp 2326 2327
imp 2292 2328
imp 2200 2329
s 1022
+ 2331 1
= 2332 848
imp 2333 89
all 2334
imp 2335 89
= 597 0
imp 2336 2337
= 2201 1022
imp 2339 89
all 2340
imp 2341 89
+ 1187 112
= 2343 1321
s 1038
= 169 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 297
all 2350
all 2351
s 1048
* 2353 5
s 2354
= 1046 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 446
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 89
imp 2352 2369
imp 2370 89
imp 2371 89
imp 258 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
= 637 2121
imp 2381 89
all 2382
imp 2383 89
+ 2126 127
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 2118 2393
imp 2394 89
imp 2395 89
imp 258 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
* 59 1179
= 2405 17
imp 2406 89
imp 1146 2407
imp 2408 89
imp 2409 89
imp 2404 2410
imp 2411 89
imp 2412 89
imp 2380 2413
imp 2414 89
imp 2415 89
imp 2344 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2342 2430
imp 2431 89
imp 2338 2432
imp 2433 89
imp 1027 1306
imp 1112 1378
imp 2436 89
imp 2437 89
imp 1075 2438
imp 2439 89
imp 2440 89
imp 1037 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 1034 2455
imp 2456 89
imp 2435 2457
imp 2458 89
= 1023 848
imp 2460 89
all 2461
imp 2462 89
imp 2463 191
= 2201 597
imp 2465 89
all 2466
imp 2467 89
= 2343 1036
imp 2404 1272
imp 2470 89
imp 2471 89
imp 1075 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2468 2489
imp 2490 89
imp 2464 2491
imp 2492 89
= 597 8
imp 2493 2494
imp 2459 2495
imp 2434 2496
all 2497
s 1222
+ 2499 1
= 2500 1022
imp 2501 89
all 2502
imp 2503 89
imp 2504 1982
= 1023 1222
imp 2506 89
all 2507
imp 2508 89
+ 1321 112
= 2510 1466
v n16
s 2512
= 169 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 297
all 2518
all 2519
s 2111
* 2521 5
s 2522
= 1046 2523
imp 2524 89
all 2525
imp 2526 89
* 1 2523
+ 2528 446
= 17 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2527 2534
imp 2535 89
imp 2536 89
imp 2520 2537
imp 2538 89
imp 2539 89
imp 258 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
= 637 2355
imp 2549 89
all 2550
imp 2551 89
+ 2360 127
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2552 2558
imp 2559 89
imp 2560 89
imp 2352 2561
imp 2562 89
imp 2563 89
imp 258 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 1989
imp 2573 89
imp 2574 89
imp 2548 2575
imp 2576 89
imp 2577 89
imp 2511 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2509 2592
imp 2593 89
imp 2505 2594
imp 2595 89
+ 1222 1
= 2597 597
imp 2598 89
all 2599
imp 2600 89
imp 2601 1306
+ 597 1
= 2603 765
imp 2604 89
all 2605
imp 2606 89
+ 1036 112
= 2608 1179
= 169 2512
imp 2610 89
all 2611
imp 2612 89
imp 2613 297
all 2614
all 2615
* 2111 5
s 2617
= 1046 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 446
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2631 89
imp 2616 2632
imp 2633 89
imp 2634 89
imp 258 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 637 1050
imp 2644 89
all 2645
imp 2646 89
+ 1055 127
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 1045 2656
imp 2657 89
imp 2658 89
imp 258 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 1378
imp 2668 89
imp 2669 89
imp 2643 2670
imp 2671 89
imp 2672 89
imp 2609 2673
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
imp 2684 89
all 2685
imp 2686 89
imp 2607 2687
imp 2688 89
imp 2602 2689
imp 2690 89
= 2597 1022
imp 2692 89
all 2693
imp 2694 89
imp 2695 191
= 1023 765
imp 2697 89
all 2698
imp 2699 89
= 2510 1179
imp 2572 1272
imp 2702 89
imp 2703 89
imp 2643 2704
imp 2705 89
imp 2706 89
imp 2701 2707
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
imp 2718 89
all 2719
imp 2720 89
imp 2700 2721
imp 2722 89
imp 2696 2723
imp 2724 89
imp 2725 2014
imp 2691 2726
imp 2596 2727
all 2728
all 2729
+ 1865 1
= 2731 636
imp 2732 89
all 2733
imp 2734 89
imp 2735 1982
= 637 1187
imp 2737 89
all 2738
imp 2739 89
= 1551 1085
v n17
s 2742
= 169 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 297
all 2748
all 2749
s 2345
* 2751 5
s 2752
= 1046 2753
imp 2754 89
all 2755
imp 2756 89
* 1 2753
+ 2758 446
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2757 2764
imp 2765 89
imp 2766 89
imp 2750 2767
imp 2768 89
imp 2769 89
imp 258 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1992
imp 2779 89
imp 2780 89
imp 2741 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2740 2795
imp 2796 89
imp 2736 2797
imp 2798 89
+ 1187 1
= 2800 127
imp 2801 89
all 2802
imp 2803 89
imp 2804 1306
= 128 798
imp 2806 89
all 2807
imp 2808 89
= 1457 1084
= 169 2742
imp 2811 89
all 2812
imp 2813 89
imp 2814 297
all 2815
all 2816
* 2345 5
s 2818
= 1046 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 446
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 2817 2833
imp 2834 89
imp 2835 89
imp 258 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 1520
imp 2845 89
imp 2846 89
imp 2810 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2809 2861
imp 2862 89
imp 2805 2863
imp 2864 89
= 2800 636
imp 2866 89
all 2867
imp 2868 89
imp 2869 191
= 637 798
imp 2871 89
all 2872
imp 2873 89
= 1551 1084
imp 2844 1590
imp 2876 89
imp 2877 89
imp 2875 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2874 2892
imp 2893 89
imp 2870 2894
imp 2895 89
imp 2896 2014
imp 2865 2897
imp 2799 2898
all 2899
all 2900
all 2901
hyp
spec 2021 127 2903
spec 2902 112 2904
spec 2730 446 2905
spec 2498 17 2906
spec 2330 1 2907
= 2098 5
imp 2909 89
all 2910
imp 2911 89
imp 2912 2103
= 8 848
imp 2914 89
all 2915
imp 2916 89
= 1696 1187
imp 1755 2176
imp 2919 89
imp 2920 89
imp 2146 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2917 2938
imp 2939 89
imp 2913 2940
imp 2941 89
= 1 636
= 636 1
+ 51 112
= 313 597
imp 2946 89
all 2947
imp 2948 89
= 2945 590
imp 2949 2950
= 2603 51
imp 2952 89
all 2953
imp 2954 89
imp 2955 2206
imp 2956 89
imp 2951 2957
mp 2951 2903 2903
intro 2959
intro 2960
mp 2958 2903 2961
intro 2962
dne 2963
mp 2949 2964 2903
+ 112 51
+ 1 127
= 128 2967
spec 15 112 2903
spec 2968 51 2969
+ 127 51
= 1 2971
= 2971 1
+ 112 0
s 2974
+ 127 0
s 2976
= 2977 193
add0 112
law 2979
refl 2975
law 2981
subst 2978 2974 112 2980 2982
addS 112 0
law 2984
subst 2973 2975 380 2983 2985
refl 2966
law 2987
subst 2972 2966 380 2986 2988
subst 2944 2966 2945 2970 2989
subst 2944 2945 590 2965 2990
refl 380
law 2992
subst 2943 380 590 2991 2993
= 7 765
imp 2995 89
all 2996
imp 2997 89
imp 2998 2103
+ 765 1
= 3000 5
imp 3001 89
all 3002
imp 3003 89
+ 1179 112
= 3005 127
= 637 2618
imp 3007 89
all 3008
imp 3009 89
+ 2623 127
= 17 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3010 3016
imp 3017 89
imp 3018 89
imp 2616 3019
imp 3020 89
imp 3021 89
imp 258 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 2176
imp 3031 89
imp 3032 89
imp 1731 3033
imp 3034 89
imp 3035 89
imp 3006 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3004 3050
imp 3051 89
imp 2999 3052
imp 3053 89
= 1 638
= 638 1
+ 51 127
= 313 765
imp 3058 89
all 3059
imp 3060 89
= 3057 597
imp 3061 3062
= 3000 51
imp 3064 89
all 3065
imp 3066 89
imp 3067 1028
imp 3068 89
imp 3063 3069
mp 3063 2903 2903
intro 3071
intro 3072
mp 3070 2903 3073
intro 3074
dne 3075
mp 3061 3076 2903
+ 1 446
= 2208 3078
spec 15 127 2903
spec 3079 51 3080
+ 446 51
= 1 3082
= 3082 1
+ 446 0
s 3085
= 3086 193
add0 127
law 3088
refl 2977
law 3090
subst 3087 2976 127 3089 3091
addS 127 0
law 3093
subst 3084 2977 636 3092 3094
refl 2971
law 3096
subst 3083 2971 636 3095 3097
subst 3056 2971 3057 3081 3098
subst 3056 3057 597 3077 3099
refl 636
law 3101
subst 3055 636 597 3100 3102
subst 3054 597 636 3103 2903
subst 2942 590 380 2994 3104
mp 2096 2908 3105
mp 2064 3106 2903
= 7 638
imp 3108 89
all 3109
imp 3110 89
imp 3111 1306
= 1046 5
imp 3113 89
all 3114
imp 3115 89
= 2109 127
imp 2170 1378
imp 3118 89
imp 3119 89
imp 1731 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3116 3137
imp 3138 89
imp 3112 3139
imp 3140 89
imp 3070 89
+ 51 5
= 3143 597
imp 3061 3144
imp 3067 1306
imp 3146 89
imp 3145 3147
imp 3148 89
= 313 798
imp 3150 89
all 3151
imp 3152 89
+ 51 17
= 3154 765
imp 3153 3155
+ 798 1
= 3157 51
imp 3158 89
all 3159
imp 3160 89
imp 3161 1982
imp 3162 89
imp 3156 3163
imp 3164 89
imp 3153 3058
imp 3161 191
imp 3167 89
imp 3166 3168
imp 3169 89
= 17 1
imp 3170 3171
imp 3165 3172
= 313 1036
imp 3174 89
all 3175
imp 3176 89
= 3143 798
imp 3177 3178
+ 1036 1
= 3180 51
imp 3181 89
all 3182
imp 3183 89
imp 3184 1306
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3177 3150
imp 3184 191
imp 3190 89
imp 3189 3191
imp 3192 89
imp 3193 104
imp 3188 3194
all 3195
= 113 1179
imp 3197 89
all 3198
imp 3199 89
= 18 1036
imp 3200 3201
+ 1179 1
= 3203 112
imp 3204 89
all 3205
imp 3206 89
imp 3207 1306
imp 3208 89
imp 3202 3209
imp 3210 89
= 25 1036
imp 3200 3212
imp 3207 191
imp 3214 89
imp 3213 3215
imp 3216 89
imp 3217 104
imp 3211 3218
all 3219
all 3220
spec 2038 597 2903
spec 3221 51 3222
spec 3196 5 3223
spec 3173 127 3224
mp 3149 3225 2903
mp 3142 3226 2903
= 740 5
imp 3228 89
all 3229
imp 3230 89
imp 3231 1306
= 1696 590
imp 1755 1378
imp 3234 89
imp 3235 89
imp 1214 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 361 3253
imp 3254 89
imp 3232 3255
imp 3256 89
subst 3257 590 380 2994 2903
subst 3141 5 127 3227 3258
mp 1611 3107 3259
intro 3260
intro 3261
intro 3262
intro 3263
intro 3264
intro 3265
gen 3266
gen 3267
gen 3268
gen 3269
gen 3270
gen 3271
intro 3272
intro 3273
gen 3274
gen 3275
intro 3276
imp 132 89
= 18 25
+ 1 112
= 3280 13
= 112 5
imp 3281 3282
all 3283
spec 46 5 2903
spec 3284 1 3285
spec 44 17 3286
+ 112 17
= 3288 1
= 1 135
mp 2029 2903 2903
intro 3291
intro 3292
mp 2032 2903 3293
intro 3294
dne 3295
= 2208 5
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
= 8 446
imp 3302 89
all 3303
imp 3304 89
imp 3301 3305
spec 206 112 2903
spec 3306 17 3307
mp 3278 3308 2903
mp 1311 3296 3309
refl 25
law 3311
subst 3290 25 112 3310 3312
mp 2024 2903 2903
intro 3314
intro 3315
mp 2027 2903 3316
intro 3317
dne 3318
mp 1311 3319 3309
subst 3289 112 25 3313 3320
mp 3279 3287 3321
mp 104 2903 3322
intro 3323
= 1 5
mp 2030 2903 2903
intro 3326
intro 3327
mp 2032 2903 3328
intro 3329
dne 3330
mp 132 3331 2903
refl 1
law 3333
subst 3325 1 0 3332 3334
mp 2025 2903 2903
intro 3336
intro 3337
mp 2027 2903 3338
intro 3339
dne 3340
mp 132 3341 2903
subst 3171 0 1 3335 3342
mp 104 2903 3343
intro 3344
mp 3278 3324 3345
intro 3346
dne 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 2039 3277 3354
intro 3355
imp 2102 2206
imp 2170 2268
imp 3358 89
imp 3359 89
imp 2146 3360
imp 3361 89
imp 3362 89
imp 2110 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 2108 3377
imp 3378 89
imp 3357 3379
imp 3380 89
imp 2102 191
imp 2146 2305
imp 3383 89
imp 3384 89
imp 2110 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 2108 3399
imp 3400 89
imp 3382 3401
imp 3402 89
= 112 1
imp 3403 3404
imp 3381 3405
imp 2336 1306
imp 2404 1378
imp 3408 89
imp 3409 89
imp 2380 3410
imp 3411 89
imp 3412 89
imp 2344 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 2342 3427
imp 3428 89
imp 3407 3429
imp 3430 89
imp 2336 191
imp 2380 2472
imp 3433 89
imp 3434 89
imp 2344 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 2342 3449
imp 3450 89
imp 3432 3451
imp 3452 89
imp 3453 104
imp 3431 3454
all 3455
= 2500 112
imp 3457 89
all 3458
imp 3459 89
imp 3460 1306
= 113 1222
imp 3462 89
all 3463
imp 3464 89
= 1312 1466
imp 2548 1381
imp 3467 89
imp 3468 89
imp 3466 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3465 3483
imp 3484 89
imp 3461 3485
imp 3486 89
imp 3460 191
imp 2548 1406
imp 3489 89
imp 3490 89
imp 3466 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3465 3505
imp 3506 89
imp 3488 3507
imp 3508 89
imp 3509 104
imp 3487 3510
all 3511
all 3512
spec 1432 636 2903
spec 3513 380 3514
spec 3456 17 3515
spec 3406 8 3516
mp 2013 3517 2903
imp 2205 1982
imp 2262 1989
imp 3520 89
imp 3521 89
imp 2238 3522
imp 3523 89
imp 3524 89
imp 2214 3525
imp 3526 89
imp 3527 89
all 3528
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
imp 2212 3539
imp 3540 89
imp 3519 3541
imp 3542 89
= 25 0
imp 2102 3544
+ 590 127
* 59 3546
= 3547 17
imp 3548 89
imp 1146 3549
imp 3550 89
imp 3551 89
imp 2170 3552
imp 3553 89
imp 3554 89
imp 2146 3555
imp 3556 89
imp 3557 89
imp 2110 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 2108 3572
imp 3573 89
imp 3545 3574
imp 3575 89
imp 2326 3576
imp 3543 3577
imp 2336 216
imp 2404 1661
imp 3580 89
imp 3581 89
imp 2380 3582
imp 3583 89
imp 3584 89
imp 2344 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 2342 3599
imp 3600 89
imp 3579 3601
imp 3602 89
imp 2493 3603
imp 2459 3604
all 3605
= 2597 112
imp 3607 89
all 3608
imp 3609 89
imp 3610 1306
= 113 765
imp 3612 89
all 3613
imp 3614 89
= 1312 1179
imp 2643 1381
imp 3617 89
imp 3618 89
imp 3616 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3615 3633
imp 3634 89
imp 3611 3635
imp 3636 89
= 2597 380
imp 3638 89
all 3639
imp 3640 89
imp 3641 191
= 740 765
imp 3643 89
all 3644
imp 3645 89
= 1856 1179
imp 2643 1895
imp 3648 89
imp 3649 89
imp 3647 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3646 3664
imp 3665 89
imp 3642 3666
imp 3667 89
= 2500 380
imp 3669 89
all 3670
imp 3671 89
imp 3672 216
= 740 1222
imp 3674 89
all 3675
imp 3676 89
= 1856 1466
imp 2548 1954
imp 3679 89
imp 3680 89
imp 3678 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3677 3695
imp 3696 89
imp 3673 3697
imp 3698 89
imp 3668 3699
imp 3637 3700
all 3701
all 3702
spec 1980 127 2903
spec 3703 112 3704
spec 3606 5 3705
spec 3578 1 3706
mp 1541 3707 2903
mp 1611 3708 2903
mp 1685 3518 3709
intro 3710
intro 3711
intro 3712
gen 3713
gen 3714
gen 3715
gen 3716
gen 3717
mp 2022 3356 3718
intro 3719
imp 1305 89
= 112 17
imp 3722 89
= 17 112
imp 3724 89
imp 3404 89
= 637 5
imp 3727 89
all 3728
imp 3729 89
imp 3726 3730
imp 710 3731
spec 210 17 2903
spec 3732 112 3733
imp 3116 89
imp 3735 3305
spec 240 112 2903
spec 3736 17 3737
mp 3721 3738 2903
mp 1311 3734 3739
= 1 112
refl 17
law 3742
subst 3741 17 112 2903 3743
mp 3722 2903 3744
intro 3745
mp 3725 3740 3746
= 18 0
imp 1617 3748
+ 590 446
* 59 3750
= 3751 17
imp 3752 89
imp 1146 3753
imp 3754 89
imp 3755 89
imp 1587 3756
imp 3757 89
imp 3758 89
imp 1654 3759
imp 3760 89
imp 3761 89
imp 1619 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 642 3776
imp 3777 89
imp 3749 3778
imp 3779 89
imp 1545 1306
imp 1587 1378
imp 3782 89
imp 3783 89
imp 1493 3784
imp 3785 89
imp 3786 89
imp 1552 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 1550 3801
imp 3802 89
imp 3781 3803
imp 3804 89
+ 636 5
= 3806 446
= 113 0
imp 2102 3808
+ 597 127
* 59 3810
= 3811 17
imp 3812 89
imp 1146 3813
imp 3814 89
imp 3815 89
imp 2170 3816
imp 3817 89
imp 3818 89
imp 2146 3819
imp 3820 89
imp 3821 89
imp 2110 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 2108 3836
imp 3837 89
imp 3809 3838
imp 3839 89
imp 2326 3840
imp 2292 3841
imp 3807 3842
+ 638 17
= 3844 590
imp 3845 3605
all 3846
+ 848 17
= 3848 597
imp 2504 216
imp 2572 1661
imp 3851 89
imp 3852 89
imp 2548 3853
imp 3854 89
imp 3855 89
imp 2511 3856
imp 3857 89
imp 3858 89
all 3859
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
imp 2509 3870
imp 3871 89
imp 3850 3872
imp 3873 89
imp 2725 3874
imp 2691 3875
imp 3849 3876
all 3877
all 3878
= 1446 765
imp 2735 216
imp 2778 1664
imp 3882 89
imp 3883 89
imp 2741 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 2740 3898
imp 3899 89
imp 3881 3900
imp 3901 89
imp 2896 3902
imp 2865 3903
imp 3880 3904
all 3905
all 3906
all 3907
spec 1692 127 2903
spec 3908 112 3909
spec 3879 1 3910
spec 3847 17 3911
spec 3843 5 3912
mp 1852 3913 2903
mp 2064 3914 2903
mp 3805 3915 2903
mp 3780 2903 3916
intro 3917
gen 3918
mp 1854 3747 3919
intro 3920
dne 3921
mp 1975 2903 3922
intro 3923
imp 1617 191
imp 1654 1590
imp 3926 89
imp 3927 89
imp 1619 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 642 3942
imp 3943 89
imp 3925 3944
imp 3945 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 3950 89
all 3951
imp 3952 89
imp 3953 1694
= 113 112
imp 3955 89
all 3956
imp 3957 89
= 1312 590
imp 1372 1761
imp 3960 89
imp 3961 89
imp 1214 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3958 3979
imp 3980 89
imp 3954 3981
imp 3982 89
imp 3953 1306
imp 1214 1381
imp 3985 89
imp 3986 89
imp 3959 3987
imp 3988 89
imp 3989 89
all 3990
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
imp 3958 4001
imp 4002 89
imp 3984 4003
imp 4004 89
= 637 127
imp 4006 89
all 4007
imp 4008 89
imp 4009 1982
= 128 127
imp 4011 89
all 4012
imp 4013 89
= 1457 597
imp 1348 2043
imp 4016 89
imp 4017 89
imp 4015 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4014 4032
imp 4033 89
imp 4010 4034
imp 4035 89
imp 4009 191
imp 1517 1272
imp 4038 89
imp 4039 89
imp 1348 4040
imp 4041 89
imp 4042 89
imp 4015 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4014 4057
imp 4058 89
imp 4037 4059
imp 4060 89
imp 4061 3171
imp 4036 4062
= 1046 446
imp 4064 89
all 4065
imp 4066 89
imp 4067 1306
= 2208 446
imp 4069 89
all 4070
imp 4071 89
= 2213 765
imp 2262 1378
imp 4074 89
imp 4075 89
imp 1493 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4072 4093
imp 4094 89
imp 4068 4095
imp 4096 89
imp 4067 191
imp 2262 1272
imp 4099 89
imp 4100 89
imp 1493 4101
imp 4102 89
imp 4103 89
imp 4073 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4072 4118
imp 4119 89
imp 4098 4120
imp 4121 89
imp 4122 104
imp 4097 4123
all 4124
= 2201 112
imp 4126 89
all 4127
imp 4128 89
imp 4129 1306
= 113 590
imp 4131 89
all 4132
imp 4133 89
= 1312 798
imp 2238 1381
imp 4136 89
imp 4137 89
imp 4135 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4134 4152
imp 4153 89
imp 4130 4154
imp 4155 89
imp 4129 191
imp 2238 1406
imp 4158 89
imp 4159 89
imp 4135 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4134 4174
imp 4175 89
imp 4157 4176
imp 4177 89
imp 4178 104
imp 4156 4179
all 4180
all 4181
spec 1432 17 2903
spec 4182 17 4183
spec 4125 5 4184
spec 4063 51 4185
= 7 127
imp 4187 89
all 4188
imp 4189 89
imp 4190 1982
= 1457 127
imp 1731 2043
imp 4193 89
imp 4194 89
imp 4192 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 710 4209
imp 4210 89
imp 4191 4211
imp 4212 89
subst 4213 112 17 2903 2903
mp 4005 4186 4214
spec 1785 17 2903
mp 3983 4215 4216
refl 5
law 4218
subst 3949 5 51 4217 4219
= 313 51
imp 1611 191
imp 1545 4222
= 2201 17
imp 4224 89
all 4225
imp 4226 89
imp 4227 191
= 25 590
imp 4229 89
all 4230
imp 4231 89
= 1177 798
imp 2238 1275
imp 4234 89
imp 4235 89
imp 4233 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4232 4250
imp 4251 89
imp 4228 4252
imp 4253 89
imp 4254 191
imp 4227 4255
all 4256
spec 1300 112 2903
spec 4257 168 4258
spec 4223 1 4259
= 7 636
imp 4261 89
all 4262
imp 4263 89
= 1 127
refl 112
law 4266
subst 4265 112 17 2903 4267
spec 92 168 2903
subst 4264 17 112 4268 4269
mp 1850 4260 4270
mp 1916 4271 2903
subst 3325 1 0 4272 3334
add0 51
law 4274
subst 4221 0 1 4273 4275
subst 3948 51 5 4220 4276
refl 8
law 4278
subst 3947 8 51 4277 4279
imp 4264 1694
= 1551 127
imp 1587 1761
imp 4283 89
imp 4284 89
imp 1731 4285
imp 4286 89
imp 4287 89
imp 4282 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 3730 4302
imp 4303 89
imp 4281 4304
imp 4305 89
= 380 193
refl 168
law 4308
subst 4307 17 112 4268 4309
spec 1785 168 2903
subst 4306 168 380 4310 4311
subst 3946 51 8 4280 4312
mp 1975 2903 4313
intro 4314
mp 3723 3924 4315
intro 4316
dne 4317
mp 1975 2903 4318
intro 4319
= 13 0
imp 1451 191
imp 1493 4040
imp 4323 89
imp 4324 89
imp 1458 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 1456 4339
imp 4340 89
imp 4322 4341
imp 4342 89
imp 4343 191
imp 1451 4344
spec 4257 17 4258
spec 4345 5 4346
mp 1305 4347 2903
mp 1402 4348 2903
subst 3949 5 0 4349 4219
= 2 0
= 113 380
imp 4352 89
all 4353
imp 4354 89
imp 710 3116
imp 1451 4356
= 2201 5
imp 4358 89
all 4359
imp 4360 89
imp 108 4361
imp 4227 4362
all 4363
spec 125 380 2903
spec 4364 17 4365
spec 4357 168 4366
mp 1305 4367 2903
spec 102 17 2903
mp 4355 4368 4369
mp 1850 4260 4370
mp 1916 4371 2903
subst 3325 1 0 4372 3334
add0 0
law 4374
subst 4351 0 1 4373 4375
subst 4321 0 5 4350 4376
subst 3947 8 0 4377 4279
= 1613 5
imp 4379 89
all 4380
imp 4381 89
imp 4382 1787
= 8 638
imp 4384 89
all 4385
imp 4386 89
= 1696 1222
imp 1654 1822
imp 4389 89
imp 4390 89
imp 4388 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4387 4405
imp 4406 89
imp 4383 4407
imp 4408 89
imp 4382 4409
spec 1845 380 2903
spec 4410 168 4411
= 1613 6
imp 4413 89
all 4414
imp 4415 89
imp 3116 4416
spec 175 380 2903
spec 4417 17 4418
mp 1305 4419 2903
mp 1921 4412 4420
subst 3946 0 8 4378 4421
mp 1975 2903 4422
intro 4423
mp 3721 4320 4424
intro 4425
dne 4426
intro 4427
intro 4428
gen 4429
gen 4430
gen 4431
gen 4432
mp 1981 3720 4433
intro 4434
refl 0
law 4436
intro 4437
mp 1788 2903 4438
= 169 17
imp 4440 89
all 4441
imp 4442 89
spec 181 5 2903
imp 108 3231
imp 1267 4445
= 637 17
imp 4447 89
all 4448
imp 4449 89
imp 108 3730
imp 4450 4451
all 4452
spec 125 6 2903
spec 4453 1 4454
spec 4446 5 4455
mp 186 4456 2903
mp 204 4457 2903
mp 4443 4444 4458
intro 4459
dne 4460
intro 4461
mp 1840 4439 4462
intro 4463
intro 4464
gen 4465
gen 4466
mp 1846 4435 4467
intro 4468
spec 892 1 2903
imp 4443 1694
= 25 17
imp 4472 89
all 4473
imp 4474 89
= 1177 446
imp 1249 1761
imp 4477 89
imp 4478 89
imp 1813 4479
imp 4480 89
imp 4481 89
imp 4476 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4475 4496
imp 4497 89
imp 4471 4498
imp 4499 89
* 52 51
= 4501 1
+ 5 0
= 4503 5
+ 17 0
= 4505 17
= 1756 5
imp 4507 3983
imp 917 4508
imp 1016 4509
imp 1016 4510
imp 4506 4511
= 2974 112
= 1046 1121
imp 4514 89
all 4515
imp 4516 89
+ 1126 446
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 89
imp 1119 4526
imp 4527 89
imp 4528 89
imp 258 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
= 637 1121
imp 4538 89
all 4539
imp 4540 89
+ 1126 127
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 1119 4550
imp 4551 89
imp 4552 89
imp 258 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4009 1694
imp 1517 1761
imp 4563 89
imp 4564 89
imp 1348 4565
imp 4566 89
imp 4567 89
imp 4015 4568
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
imp 4014 4582
imp 4583 89
imp 4562 4584
imp 4585 89
imp 1757 4586
imp 917 4587
imp 4561 4588
imp 4537 4589
imp 4513 4590
all 4591
= 2976 127
imp 4067 1694
imp 2262 1761
imp 4595 89
imp 4596 89
imp 1493 4597
imp 4598 89
imp 4599 89
imp 4073 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4072 4614
imp 4615 89
imp 4594 4616
imp 4617 89
imp 1757 4618
imp 917 4619
imp 1755 4620
imp 1731 4621
imp 4593 4622
all 4623
all 4624
= 2201 590
imp 4626 89
all 4627
imp 4628 89
imp 4629 1694
= 1030 590
imp 4631 89
all 4632
imp 4633 89
= 1035 798
imp 1112 1761
imp 4636 89
imp 4637 89
imp 2238 4638
imp 4639 89
imp 4640 89
imp 4635 4641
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
imp 4652 89
all 4653
imp 4654 89
imp 4634 4655
imp 4656 89
imp 4630 4657
imp 4658 89
imp 1757 4659
imp 1146 4660
imp 1249 4661
imp 1813 4662
imp 4476 4663
all 4664
all 4665
all 4666
= 1023 597
imp 4668 89
all 4669
imp 4670 89
imp 4671 1028
= 2603 597
imp 4673 89
all 4674
imp 4675 89
= 2608 1036
imp 2667 1152
imp 4678 89
imp 4679 89
imp 1075 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4676 4697
imp 4698 89
imp 4672 4699
imp 4700 89
imp 1251 4701
imp 1146 4702
imp 1372 4703
imp 1214 4704
imp 3959 4705
all 4706
all 4707
all 4708
all 4709
= 1177 597
= 2597 590
imp 4712 89
all 4713
imp 4714 89
imp 4715 1028
= 1030 765
imp 4717 89
all 4718
imp 4719 89
= 1035 1179
imp 2643 1155
imp 4722 89
imp 4723 89
imp 4721 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4720 4738
imp 4739 89
imp 4716 4740
imp 4741 89
imp 1251 4742
imp 1146 4743
imp 1249 4744
imp 1348 4745
imp 4711 4746
all 4747
all 4748
all 4749
all 4750
all 4751
spec 1444 5 2903
spec 4752 5 4753
spec 4710 51 4754
spec 4667 0 4755
spec 4625 1 4756
spec 4592 1 4757
spec 4512 51 4758
add0 5
law 4760
mp 4504 4759 4761
mp 847 4762 2903
mp 847 4763 2903
mp 312 4764 2903
* 5 51
* 4766 51
= 4767 1
spec 53 1 2903
= 4767 52
refl 4501
law 4771
subst 4770 52 1 4769 4772
subst 4768 52 1 4769 4773
mp 4502 4765 4774
mp 4500 2903 4775
intro 4776
gen 4777
mp 891 4470 4778
intro 4779
dne 4780
gen 4781
mp 1786 4469 4782
intro 4783
= 740 1224
imp 4785 89
all 4786
imp 4787 89
+ 1229 112
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 4796 89
imp 1221 4797
imp 4798 89
imp 4799 89
imp 258 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
spec 892 127 2903
imp 2102 3748
imp 2170 3756
imp 4813 89
imp 4814 89
imp 2146 4815
imp 4816 89
imp 4817 89
imp 2110 4818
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
imp 4829 89
all 4830
imp 4831 89
imp 2108 4832
imp 4833 89
imp 4812 4834
imp 4835 89
= 3288 0
imp 2336 4837
+ 597 590
* 59 4839
= 4840 17
imp 4841 89
imp 1146 4842
imp 4843 89
imp 4844 89
imp 2404 4845
imp 4846 89
imp 4847 89
imp 2380 4848
imp 4849 89
imp 4850 89
imp 2344 4851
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
imp 4862 89
all 4863
imp 4864 89
imp 2342 4865
imp 4866 89
imp 4838 4867
imp 4868 89
= 1696 0
imp 2504 4870
+ 765 597
* 59 4872
= 4873 17
imp 4874 89
imp 1146 4875
imp 4876 89
imp 4877 89
imp 2572 4878
imp 4879 89
imp 4880 89
imp 2548 4881
imp 4882 89
imp 4883 89
imp 2511 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 2509 4898
imp 4899 89
imp 4871 4900
imp 4901 89
* 638 1
* 1120 4903
* 4904 1696
* 1022 17
= 4905 4906
= 169 1321
imp 4908 89
all 4909
imp 4910 89
imp 4911 297
all 4912
all 4913
* 1222 112
s 4915
+ 4916 1
* 2499 5
s 4918
= 4917 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 4915
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 89
imp 4914 4933
imp 4934 89
imp 4935 89
imp 258 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
* 1187 127
s 4945
+ 4946 1
= 4947 1867
imp 4948 89
all 4949
imp 4950 89
+ 1872 4945
= 17 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4959 89
imp 1864 4960
imp 4961 89
imp 4962 89
imp 258 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
* 1321 446
s 4972
+ 4973 1
= 4974 1562
imp 4975 89
all 4976
imp 4977 89
+ 1567 4972
= 17 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4978 4984
imp 4985 89
imp 4986 89
imp 1559 4987
imp 4988 89
imp 4989 89
imp 258 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
+ 848 638
= 4999 1022
+ 1022 848
= 5001 1222
* 1466 590
s 5003
+ 5004 1
= 5005 1629
imp 5006 89
all 5007
imp 5008 89
+ 1634 5003
= 17 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5009 5015
imp 5016 89
imp 5017 89
imp 1626 5018
imp 5019 89
imp 5020 89
imp 258 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
= 740 1867
imp 5030 89
all 5031
imp 5032 89
+ 1872 112
= 17 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5033 5039
imp 5040 89
imp 5041 89
imp 1864 5042
imp 5043 89
imp 5044 89
imp 258 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
* 4906 1
* 5054 1655
= 5055 4915
= 2731 1222
imp 5057 89
all 5058
imp 5059 89
= 1655 0
imp 5060 5061
= 2597 1187
imp 5063 89
all 5064
imp 5065 89
+ 1466 112
= 5067 1085
= 637 2523
imp 5069 89
all 5070
imp 5071 89
+ 2528 127
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
imp 5080 89
imp 2520 5081
imp 5082 89
imp 5083 89
imp 258 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
+ 798 765
* 59 5093
= 5094 17
imp 5095 89
imp 1146 5096
imp 5097 89
imp 5098 89
imp 5092 5099
imp 5100 89
imp 5101 89
imp 2778 5102
imp 5103 89
imp 5104 89
imp 5068 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5066 5119
imp 5120 89
imp 5062 5121
imp 5122 89
imp 5056 5123
imp 5053 5124
imp 4998 5125
imp 5029 5126
imp 5002 5127
+ 1222 1022
= 5129 1187
* 1085 597
s 5131
+ 5132 1
= 5133 2121
imp 5134 89
all 5135
imp 5136 89
+ 2126 5131
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5137 5143
imp 5144 89
imp 5145 89
imp 2118 5146
imp 5147 89
imp 5148 89
imp 258 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
= 740 1562
imp 5158 89
all 5159
imp 5160 89
+ 1567 112
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 89
imp 1559 5170
imp 5171 89
imp 5172 89
imp 258 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
= 3751 4945
+ 1560 1
= 5183 1187
imp 5184 89
all 5185
imp 5186 89
= 3750 0
imp 5187 5188
= 2800 1321
imp 5190 89
all 5191
imp 5192 89
+ 1085 112
= 5194 1048
v n18
s 5196
= 169 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 297
all 5202
all 5203
s 2513
* 5205 5
s 5206
= 1046 5207
imp 5208 89
all 5209
imp 5210 89
* 1 5207
+ 5212 446
= 17 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5211 5218
imp 5219 89
imp 5220 89
imp 5204 5221
imp 5222 89
imp 5223 89
imp 258 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
= 637 2753
imp 5233 89
all 5234
imp 5235 89
+ 2758 127
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 5244 89
imp 2750 5245
imp 5246 89
imp 5247 89
imp 258 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
+ 1036 798
* 59 5257
= 5258 17
imp 5259 89
imp 1146 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
imp 5265 89
imp 5232 5266
imp 5267 89
imp 5268 89
imp 5195 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5193 5283
imp 5284 89
imp 5189 5285
imp 5286 89
imp 5182 5287
imp 5181 5288
imp 2170 5289
imp 5157 5290
imp 5130 5291
all 5292
+ 1187 1222
= 5294 1321
= 740 1629
imp 5296 89
all 5297
imp 5298 89
+ 1634 112
= 17 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 89
imp 1626 5308
imp 5309 89
imp 5310 89
imp 258 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
+ 1627 1
= 5320 1321
imp 5321 89
all 5322
imp 5323 89
= 4839 0
imp 5324 5325
+ 1321 1
= 5327 1466
imp 5328 89
all 5329
imp 5330 89
+ 1048 112
= 5332 2111
v n19
s 5334
= 169 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 297
all 5340
all 5341
s 2743
* 5343 5
s 5344
= 1046 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 446
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
imp 5358 89
imp 5342 5359
imp 5360 89
imp 5361 89
imp 258 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
= 637 5207
imp 5371 89
all 5372
imp 5373 89
+ 5212 127
= 17 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5374 5380
imp 5381 89
imp 5382 89
imp 5204 5383
imp 5384 89
imp 5385 89
imp 258 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
+ 1179 1036
* 59 5395
= 5396 17
imp 5397 89
imp 1146 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 89
imp 5370 5404
imp 5405 89
imp 5406 89
imp 5333 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5331 5421
imp 5422 89
imp 5326 5423
imp 5424 89
imp 4841 5425
imp 5319 5426
imp 2404 5427
imp 2380 5428
imp 5295 5429
all 5430
all 5431
+ 2119 1
= 5433 1466
imp 5434 89
all 5435
imp 5436 89
= 4872 0
imp 5437 5438
+ 1466 1
= 5440 1085
imp 5441 89
all 5442
imp 5443 89
+ 2111 112
= 5445 2345
v n20
s 5447
= 169 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 297
all 5453
all 5454
s 5197
* 5456 5
s 5457
= 1046 5458
imp 5459 89
all 5460
imp 5461 89
* 1 5458
+ 5463 446
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5462 5469
imp 5470 89
imp 5471 89
imp 5455 5472
imp 5473 89
imp 5474 89
imp 258 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
= 637 5345
imp 5484 89
all 5485
imp 5486 89
+ 5350 127
= 17 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5487 5493
imp 5494 89
imp 5495 89
imp 5342 5496
imp 5497 89
imp 5498 89
imp 258 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
+ 1084 1179
* 59 5508
= 5509 17
imp 5510 89
imp 1146 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
imp 5516 89
imp 5483 5517
imp 5518 89
imp 5519 89
imp 5446 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5444 5534
imp 5535 89
imp 5439 5536
imp 5537 89
imp 4874 5538
imp 1146 5539
imp 2572 5540
imp 2548 5541
imp 2511 5542
all 5543
all 5544
all 5545
+ 2353 1
= 5547 1085
imp 5548 89
all 5549
imp 5550 89
imp 5551 1028
+ 1085 1
= 5553 1048
imp 5554 89
all 5555
imp 5556 89
+ 2345 112
= 5558 2513
v n21
s 5560
= 169 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 297
all 5566
all 5567
s 5335
* 5569 5
s 5570
= 1046 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 446
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
imp 5584 89
imp 5568 5585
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
= 637 5458
imp 5597 89
all 5598
imp 5599 89
+ 5463 127
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5600 5606
imp 5607 89
imp 5608 89
imp 5455 5609
imp 5610 89
imp 5611 89
imp 258 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 1152
imp 5621 89
imp 5622 89
imp 5596 5623
imp 5624 89
imp 5625 89
imp 5559 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5557 5640
imp 5641 89
imp 5552 5642
imp 5643 89
imp 1251 5644
imp 1146 5645
imp 5092 5646
imp 2778 5647
imp 5068 5648
all 5649
all 5650
all 5651
all 5652
= 1177 1048
+ 2521 1
= 5655 590
imp 5656 89
all 5657
imp 5658 89
imp 5659 1028
= 1030 2111
imp 5661 89
all 5662
imp 5663 89
= 1035 2743
v n22
s 5666
= 169 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 297
all 5672
all 5673
s 5448
* 5675 5
s 5676
= 1046 5677
imp 5678 89
all 5679
imp 5680 89
* 1 5677
+ 5682 446
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 89
imp 5674 5691
imp 5692 89
imp 5693 89
imp 258 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 1155
imp 5703 89
imp 5704 89
imp 5665 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5664 5719
imp 5720 89
imp 5660 5721
imp 5722 89
imp 1251 5723
imp 1146 5724
imp 1249 5725
imp 5232 5726
imp 5654 5727
all 5728
all 5729
all 5730
all 5731
all 5732
spec 1444 1022 2903
spec 5733 848 5734
spec 5653 1696 5735
spec 5546 638 5736
spec 5432 4906 5737
spec 5293 1120 5738
spec 5128 4903 5739
= 5001 1
+ 848 446
s 5742
+ 1022 590
s 5744
= 5745 193
refl 5743
law 5747
subst 5746 5742 597 2903 5748
+ 446 590
+ 51 5750
+ 51 5751
= 1 5745
= 5745 1
+ 5751 51
+ 590 597
+ 51 5756
+ 5757 51
= 5758 1
+ 5750 51
+ 51 5760
+ 5756 51
+ 51 5762
= 5763 313
= 5762 1
+ 51 590
+ 446 5766
+ 590 313
+ 51 1030
= 5768 5769
+ 597 8
+ 5 2603
= 5771 5772
all 5773
spec 34 446 2903
spec 5774 51 5775
spec 5770 590 5776
+ 590 51
+ 446 5778
+ 597 51
+ 590 5780
= 5781 1030
+ 1 597
= 2603 5783
spec 15 590 2903
spec 5784 51 5785
refl 5779
law 5787
subst 5782 5778 5766 5786 5788
+ 5756 1
+ 590 2603
= 5790 5791
+ 597 5
+ 5793 1
= 5794 5771
all 5795
spec 23 446 2903
spec 5796 590 5797
spec 5792 51 5798
subst 5765 5779 5767 5789 5799
subst 5765 5767 5751 5777 5800
refl 5761
law 5802
subst 5764 5760 5751 5801 5803
+ 5757 1
+ 51 5790
= 5805 5806
+ 3143 1
+ 51 8
= 5808 5809
all 5810
spec 23 51 2903
spec 5811 5750 5812
spec 5807 51 5813
subst 5759 5761 5752 5804 5814
s 5751
= 1 5758
+ 5751 0
s 5818
+ 5757 0
s 5820
= 5821 193
add0 5751
law 5823
refl 5819
law 5825
subst 5822 5818 5751 5824 5826
addS 5751 0
law 5828
subst 5759 5819 5816 5827 5829
refl 5755
law 5831
subst 5817 5755 5816 5830 5832
= 5744 1
+ 5766 446
+ 51 597
+ 5836 590
= 5837 1
+ 51 3750
+ 51 4839
= 5840 313
spec 5784 446 5785
refl 5839
law 5843
subst 5841 3750 5750 5842 5844
+ 5836 1
+ 51 2603
= 5846 5847
spec 5811 590 5812
spec 5848 446 5849
subst 5838 5839 5751 5845 5850
+ 1 590
= 5744 5852
= 1022 1
= 1 5780
= 5780 1
+ 590 0
s 5857
+ 597 0
s 5859
= 5860 193
add0 590
law 5862
refl 5858
law 5864
subst 5861 5857 590 5863 5865
addS 590 0
law 5867
subst 5856 5858 848 5866 5868
refl 5778
law 5870
subst 5855 5778 848 5869 5871
subst 5854 5778 5766 5786 5872
refl 5742
law 5874
subst 5853 848 5766 5873 5875
subst 5834 5835 5751 5851 5876
subst 5746 5742 5751 5877 5748
subst 5754 5816 5755 5833 5878
subst 5754 5755 5752 5815 5879
subst 5753 5743 5752 5880 5748
+ 51 446
+ 5766 5882
+ 5836 5766
= 5884 1
+ 590 5882
+ 51 5886
+ 597 5766
+ 51 5888
= 5889 313
= 5888 1
+ 597 313
= 5892 5847
+ 765 8
+ 5 3000
= 5894 5895
all 5896
spec 34 590 2903
spec 5897 51 5898
spec 5893 446 5899
subst 5891 5839 5751 5845 5900
refl 5887
law 5902
subst 5890 5886 5751 5901 5903
spec 5848 5882 5849
subst 5885 5887 5752 5904 5905
+ 5766 638
+ 5836 848
= 5908 5846
= 848 1
= 1030 5852
spec 15 446 2903
spec 5911 51 5912
= 1 5778
= 5778 1
= 5858 193
add0 446
law 5917
refl 3086
law 5919
subst 5916 3085 446 5918 5920
addS 446 0
law 5922
subst 5915 3086 638 5921 5923
refl 3082
law 5925
subst 5914 3082 638 5924 5926
subst 5910 3082 5882 5913 5927
refl 5907
law 5929
subst 5909 638 5882 5928 5930
+ 1 848
= 5001 5932
refl 4999
law 5934
subst 5933 848 5766 5873 5935
subst 5741 5907 5883 5931 5936
subst 5741 5883 5752 5906 5937
subst 5741 5752 5743 5881 5938
subst 5741 5743 1022 5749 5939
mp 5000 5740 5940
= 740 1468
imp 5942 89
all 5943
imp 5944 89
+ 1473 112
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5945 5951
imp 5952 89
imp 5953 89
imp 1465 5954
imp 5955 89
imp 5956 89
imp 258 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
* 1466 112
s 5966
+ 5967 1
= 5968 1629
imp 5969 89
all 5970
imp 5971 89
+ 1634 5966
= 17 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
imp 5980 89
imp 1626 5981
imp 5982 89
imp 5983 89
imp 258 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5965 5992
spec 888 597 2903
spec 5993 17 5994
mp 1348 5995 2903
mp 4998 5941 5996
= 740 1323
imp 5998 89
all 5999
imp 6000 89
+ 1328 112
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6001 6007
imp 6008 89
imp 6009 89
imp 1320 6010
imp 6011 89
imp 6012 89
imp 258 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
* 1321 112
s 6022
+ 6023 1
= 6024 1562
imp 6025 89
all 6026
imp 6027 89
+ 1567 6022
= 17 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 89
imp 1559 6037
imp 6038 89
imp 6039 89
imp 258 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6021 6048
spec 888 590 2903
spec 6049 5 6050
mp 1372 6051 2903
mp 4971 5997 6052
= 740 1189
imp 6054 89
all 6055
imp 6056 89
+ 1194 112
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6057 6063
imp 6064 89
imp 6065 89
imp 1186 6066
imp 6067 89
imp 6068 89
imp 258 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
* 1187 112
s 6078
+ 6079 1
= 6080 1867
imp 6081 89
all 6082
imp 6083 89
+ 1872 6078
= 17 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
imp 6092 89
imp 1864 6093
imp 6094 89
imp 6095 89
imp 258 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6077 6104
spec 888 446 2903
spec 6105 1 6106
mp 4808 6107 2903
mp 4944 6053 6108
* 4906 1120
* 6110 1655
= 6111 1
* 5 4903
* 6113 127
* 848 6114
* 1120 1
* 6116 112
* 638 6117
+ 6115 6118
* 17 1120
* 6120 446
* 1022 6121
* 4906 5
* 6123 127
* 848 6124
+ 6122 6125
= 6126 1
* 848 17
* 638 17
+ 6128 6129
* 1022 112
* 848 112
+ 6131 6132
* 193 112
= 6133 6134
= 1 765
= 1 5744
subst 6137 5742 597 2903 5875
refl 597
law 6139
subst 6136 597 5742 6138 6140
= 6133 1
* 17 446
* 17 590
+ 6143 6144
+ 17 6145
+ 17 6146
* 5743 17
* 5745 112
= 1 6149
= 6149 1
* 5752 17
+ 51 5757
* 6153 112
= 6154 1
* 51 17
* 5751 17
+ 6156 6157
* 51 112
* 5757 112
+ 6159 6160
= 6161 1
+ 17 6157
+ 112 6160
= 6164 113
= 6160 1
* 5750 17
+ 6156 6167
* 5756 112
+ 6159 6169
= 6170 1
+ 17 6167
+ 112 6169
= 6173 113
= 6169 1
* 446 17
* 590 17
+ 6176 6177
* 590 112
* 597 112
+ 6179 6180
= 6181 1
+ 6143 6177
* 112 590
+ 6184 6180
+ 6184 1
= 6185 6186
* 597 1
* 1 597
= 6188 6189
spec 66 590 2903
spec 6190 17 6191
refl 6183
law 6193
subst 6187 6177 6144 6192 6194
+ 1 6180
= 6181 6196
* 590 1
* 1 590
= 6198 6199
spec 66 446 2903
spec 6200 17 6201
refl 6178
law 6203
subst 6197 6176 6143 6202 6204
subst 6182 6183 6145 6195 6205
* 5756 1
+ 6198 6188
= 6207 6208
* 5793 1
+ 6188 59
= 6210 6211
all 6212
spec 80 446 2903
spec 6213 590 6214
spec 6209 17 6215
subst 6175 6178 6145 6206 6216
refl 6172
law 6218
subst 6174 6167 6145 6217 6219
+ 1 6169
= 6170 6221
spec 56 17 2903
refl 6168
law 6224
subst 6222 6156 17 6223 6225
subst 6171 6172 6146 6220 6226
* 5757 1
+ 55 6207
= 6228 6229
* 3143 1
+ 55 59
= 6231 6232
all 6233
spec 80 51 2903
spec 6234 5750 6235
spec 6230 17 6236
subst 6166 6168 6146 6227 6237
refl 6163
law 6239
subst 6165 6157 6146 6238 6240
+ 1 6160
= 6161 6242
refl 6158
law 6244
subst 6243 6156 17 6223 6245
subst 6162 6163 6147 6241 6246
* 6153 1
+ 55 6228
= 6248 6249
spec 6234 5751 6235
spec 6250 17 6251
subst 6155 6158 6147 6247 6252
* 1 112
= 6149 6254
refl 6148
law 6256
subst 6255 5743 5752 5880 6257
subst 6151 6152 6147 6253 6258
subst 6150 6148 6147 6259 6257
+ 17 6144
+ 17 6143
+ 6261 6262
* 112 597
+ 112 6264
+ 112 6184
+ 6265 6266
= 6267 1
+ 6144 6262
+ 17 6269
+ 6264 6266
+ 112 6271
= 6272 113
= 6271 1
+ 6144 6143
+ 17 6275
+ 6264 6184
+ 112 6277
= 6278 113
+ 6264 1
+ 1 6264
= 6280 6281
spec 15 6144 2903
spec 6282 6143 6283
refl 6276
law 6285
subst 6279 6275 6145 6284 6286
+ 6264 113
+ 112 6280
= 6288 6289
* 127 765
+ 6291 8
+ 6291 1
+ 5 6293
= 6292 6294
all 6295
spec 34 6144 2903
spec 6296 17 6297
spec 6290 6143 6298
subst 6274 6276 6146 6287 6299
refl 6270
law 6301
subst 6273 6269 6146 6300 6302
+ 6265 1
= 6304 6289
+ 127 5
+ 6306 1
+ 127 8
= 6307 6308
all 6309
spec 23 17 2903
spec 6310 6144 6311
spec 6305 6262 6312
subst 6268 6270 6147 6303 6313
+ 6261 6129
+ 6265 6132
= 6316 6304
= 6132 1
* 5882 17
* 5766 112
= 6320 1
+ 6156 6176
+ 6159 6179
= 6323 1
+ 17 6176
+ 112 6179
= 6326 113
refl 6325
law 6328
subst 6327 6176 6143 6202 6329
+ 1 6179
= 6323 6331
refl 6322
law 6333
subst 6332 6156 17 6223 6334
subst 6324 6325 6262 6330 6335
* 5766 1
+ 55 6198
= 6337 6338
spec 6234 446 6235
spec 6339 17 6340
subst 6321 6322 6262 6336 6341
= 6132 6254
refl 6129
law 6344
subst 6343 638 5882 5928 6345
subst 6318 6319 6262 6342 6346
refl 6315
law 6348
subst 6317 6129 6262 6347 6349
+ 1 6132
= 6133 6351
= 6131 1
* 5766 17
* 5836 112
= 6355 1
+ 6156 6177
+ 6159 6180
= 6358 1
+ 17 6177
+ 112 6180
= 6361 113
refl 6360
law 6363
subst 6362 6177 6144 6192 6364
= 6358 6196
refl 6357
law 6367
subst 6366 6156 17 6223 6368
subst 6359 6360 6261 6365 6369
* 5836 1
+ 55 6188
= 6371 6372
spec 6234 590 6235
spec 6373 17 6374
subst 6356 6357 6261 6370 6375
= 6131 6254
refl 6128
law 6378
subst 6377 848 5766 5873 6379
subst 6353 6354 6261 6376 6380
refl 6130
law 6382
subst 6352 6128 6261 6381 6383
subst 6142 6315 6263 6350 6384
subst 6142 6263 6147 6314 6385
subst 6142 6147 6148 6260 6386
subst 6135 5742 597 6141 6387
* 1022 1
+ 6389 6125
= 6390 6133
= 1 6121
+ 590 638
= 6393 597
imp 2601 1028
imp 2643 4680
imp 6396 89
imp 6397 89
imp 2609 6398
imp 6399 89
imp 6400 89
all 6401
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
imp 2607 6412
imp 6413 89
imp 6395 6414
imp 6415 89
= 2800 765
imp 6417 89
all 6418
imp 6419 89
imp 6420 2065
= 3000 798
imp 6422 89
all 6423
imp 6424 89
= 3005 1084
imp 3030 2072
imp 6427 89
imp 6428 89
imp 2844 6429
imp 6430 89
imp 6431 89
imp 6426 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6425 6446
imp 6447 89
imp 6421 6448
imp 6449 89
+ 597 848
= 6451 765
= 2201 1468
imp 6453 89
all 6454
imp 6455 89
+ 1473 590
= 17 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6456 6462
imp 6463 89
imp 6464 89
imp 1465 6465
imp 6466 89
imp 6467 89
imp 258 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
* 70 446
= 6477 112
imp 5053 6478
imp 1348 6479
imp 6476 6480
imp 6452 6481
imp 6450 6482
= 5327 798
imp 6484 89
all 6485
imp 6486 89
imp 6487 2103
= 3157 1036
imp 6489 89
all 6490
imp 6491 89
+ 1084 112
= 6493 1047
= 169 5196
imp 6495 89
all 6496
imp 6497 89
imp 6498 297
all 6499
all 6500
* 2513 5
s 6502
= 1046 6503
imp 6504 89
all 6505
imp 6506 89
* 1 6503
+ 6508 446
= 17 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6507 6514
imp 6515 89
imp 6516 89
imp 6501 6517
imp 6518 89
imp 6519 89
imp 258 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
= 637 2819
imp 6529 89
all 6530
imp 6531 89
+ 2824 127
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 2817 6541
imp 6542 89
imp 6543 89
imp 258 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 2176
imp 6553 89
imp 6554 89
imp 6528 6555
imp 6556 89
imp 6557 89
imp 6494 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6492 6572
imp 6573 89
imp 6488 6574
imp 6575 89
+ 765 1022
= 6577 798
= 1023 1087
imp 6579 89
all 6580
imp 6581 89
+ 1092 597
= 17 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6582 6588
imp 6589 89
imp 6590 89
imp 1083 6591
imp 6592 89
imp 6593 89
imp 258 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
= 1984 127
imp 5181 6603
imp 2262 6604
imp 6602 6605
imp 6578 6606
imp 6576 6607
all 6608
= 5440 1036
imp 6610 89
all 6611
imp 6612 89
imp 6613 2337
= 3180 1179
imp 6615 89
all 6616
imp 6617 89
+ 1047 112
= 6619 1076
= 169 5334
imp 6621 89
all 6622
imp 6623 89
imp 6624 297
all 6625
all 6626
* 2743 5
s 6628
= 1046 6629
imp 6630 89
all 6631
imp 6632 89
* 1 6629
+ 6634 446
= 17 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6633 6640
imp 6641 89
imp 6642 89
imp 6627 6643
imp 6644 89
imp 6645 89
imp 258 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
= 637 6503
imp 6655 89
all 6656
imp 6657 89
+ 6508 127
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 89
imp 6501 6667
imp 6668 89
imp 6669 89
imp 258 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 2410
imp 6679 89
imp 6680 89
imp 6654 6681
imp 6682 89
imp 6683 89
imp 6620 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6618 6698
imp 6699 89
imp 6614 6700
imp 6701 89
+ 798 1222
= 6703 1036
imp 5319 2264
imp 1112 6705
imp 1075 6706
imp 6704 6707
imp 6702 6708
all 6709
all 6710
= 5553 1179
imp 6712 89
all 6713
imp 6714 89
= 765 0
imp 6715 6716
= 3203 1084
imp 6718 89
all 6719
imp 6720 89
+ 1076 112
= 6722 1038
= 169 5447
imp 6724 89
all 6725
imp 6726 89
imp 6727 297
all 6728
all 6729
* 5197 5
s 6731
= 1046 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 446
= 17 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
imp 6745 89
imp 6730 6746
imp 6747 89
imp 6748 89
imp 258 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
= 637 6629
imp 6758 89
all 6759
imp 6760 89
+ 6634 127
= 17 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
imp 6769 89
imp 6627 6770
imp 6771 89
imp 6772 89
imp 258 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
* 59 1084
= 6782 17
imp 6783 89
imp 1146 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 6757 6790
imp 6791 89
imp 6792 89
imp 6723 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6721 6807
imp 6808 89
imp 6717 6809
imp 6810 89
imp 1146 1148
imp 2667 6812
imp 2643 6813
imp 2609 6814
imp 6811 6815
all 6816
all 6817
all 6818
+ 1048 1
= 6820 1084
imp 6821 89
all 6822
imp 6823 89
imp 6824 1028
+ 1084 1
= 6826 1047
imp 6827 89
all 6828
imp 6829 89
+ 1038 112
= 6831 2512
= 169 5560
imp 6833 89
all 6834
imp 6835 89
imp 6836 297
all 6837
all 6838
* 5335 5
s 6840
= 1046 6841
imp 6842 89
all 6843
imp 6844 89
* 1 6841
+ 6846 446
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6845 6852
imp 6853 89
imp 6854 89
imp 6839 6855
imp 6856 89
imp 6857 89
imp 258 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
= 637 6732
imp 6867 89
all 6868
imp 6869 89
+ 6737 127
= 17 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6870 6876
imp 6877 89
imp 6878 89
imp 6730 6879
imp 6880 89
imp 6881 89
imp 258 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 1152
imp 6891 89
imp 6892 89
imp 6866 6893
imp 6894 89
imp 6895 89
imp 6832 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6830 6910
imp 6911 89
imp 6825 6912
imp 6913 89
imp 3030 1252
imp 2844 6915
imp 6426 6916
imp 6914 6917
all 6918
all 6919
all 6920
all 6921
+ 2111 1
= 6923 590
imp 6924 89
all 6925
imp 6926 89
imp 6927 1028
= 1030 1076
imp 6929 89
all 6930
imp 6931 89
= 1035 2742
= 169 5666
imp 6934 89
all 6935
imp 6936 89
imp 6937 297
all 6938
all 6939
* 5448 5
s 6941
= 1046 6942
imp 6943 89
all 6944
imp 6945 89
* 1 6942
+ 6947 446
= 17 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6946 6953
imp 6954 89
imp 6955 89
imp 6940 6956
imp 6957 89
imp 6958 89
imp 258 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 1155
imp 6968 89
imp 6969 89
imp 6933 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6932 6984
imp 6985 89
imp 6928 6986
imp 6987 89
= 1177 1047
imp 6528 1253
imp 6989 6990
imp 6988 6991
all 6992
all 6993
all 6994
all 6995
all 6996
spec 1262 597 2903
spec 6997 590 6998
spec 6922 127 6999
spec 6819 638 7000
spec 6711 17 7001
spec 6609 5 7002
spec 6483 4903 7003
mp 6416 7004 2903
= 6451 1
subst 6137 5742 5751 5877 5875
= 6451 2603
refl 6393
law 7009
subst 7008 638 5882 5928 7010
subst 7006 5886 5751 5901 7011
subst 7006 5751 5742 7007 7012
subst 7006 5742 597 2903 7013
mp 6394 7005 7014
mp 1348 7015 2903
mp 1372 7016 2903
mp 4944 7017 6108
refl 6114
law 7019
subst 6392 6114 17 7018 7020
* 848 1
+ 6131 7022
= 7023 6133
= 1 6124
= 5742 597
imp 2695 2206
imp 2572 2268
imp 7028 89
imp 7029 89
imp 2643 7030
imp 7031 89
imp 7032 89
imp 2701 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 2700 7047
imp 7048 89
imp 7027 7049
imp 7050 89
= 2800 1222
imp 7052 89
all 7053
imp 7054 89
imp 7055 1028
= 2597 798
imp 7057 89
all 7058
imp 7059 89
= 5067 1084
imp 5092 1152
imp 7062 89
imp 7063 89
imp 2844 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7060 7081
imp 7082 89
imp 7056 7083
imp 7084 89
= 5744 765
* 5054 127
= 7087 112
imp 6077 7088
imp 4998 7089
imp 6476 7090
imp 7086 7091
imp 7085 7092
= 5327 1187
imp 7094 89
all 7095
imp 7096 89
imp 7097 2065
= 2800 1036
imp 7099 89
all 7100
imp 7101 89
= 5194 1047
imp 5256 2072
imp 7104 89
imp 7105 89
imp 6528 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7102 7123
imp 7124 89
imp 7098 7125
imp 7126 89
+ 1222 597
= 7128 798
= 1373 127
imp 6021 7130
imp 2170 7131
imp 6602 7132
imp 7129 7133
imp 7127 7134
all 7135
= 5440 1321
imp 7137 89
all 7138
imp 7139 89
imp 7140 2103
= 5327 1179
imp 7142 89
all 7143
imp 7144 89
= 5332 1076
imp 5394 2176
imp 7147 89
imp 7148 89
imp 6654 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7145 7166
imp 7167 89
imp 7141 7168
imp 7169 89
+ 1187 765
= 7171 1036
imp 5965 1985
imp 2404 7173
imp 1075 7174
imp 7172 7175
imp 7170 7176
all 7177
all 7178
= 5553 1466
imp 7180 89
all 7181
imp 7182 89
imp 7183 2337
= 5440 1084
imp 7185 89
all 7186
imp 7187 89
= 5445 1038
imp 5507 2410
imp 7190 89
imp 7191 89
imp 6757 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7188 7209
imp 7210 89
imp 7184 7211
imp 7212 89
imp 1146 2264
imp 2572 7214
imp 2643 7215
imp 2701 7216
imp 7213 7217
all 7218
all 7219
all 7220
= 6820 1085
imp 7222 89
all 7223
imp 7224 89
imp 7225 1028
= 5553 1047
imp 7227 89
all 7228
imp 7229 89
= 5558 2512
imp 6866 5623
imp 7232 89
imp 7233 89
imp 7231 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7230 7248
imp 7249 89
imp 7226 7250
imp 7251 89
imp 5092 1252
imp 2844 7253
imp 7061 7254
imp 7252 7255
all 7256
all 7257
all 7258
all 7259
spec 6997 848 6998
spec 7260 112 7261
spec 7221 446 7262
spec 7179 17 7263
spec 7136 1120 7264
spec 7093 1 7265
mp 7051 7266 2903
mp 7026 7267 2903
mp 1348 7268 2903
mp 4971 7269 6052
mp 4808 7270 2903
refl 6117
law 7272
subst 7025 6117 17 7271 7273
subst 7024 17 6117 7274 6383
subst 6391 17 6114 7021 7275
subst 6127 6130 4906 6388 7276
* 5 112
* 1 7278
* 112 446
* 5 7280
* 1 7281
* 446 590
* 112 7283
* 5 7284
* 1 7285
* 5 6184
* 1 7287
* 5 127
* 1 7289
* 127 446
* 5 7291
* 1 7292
* 127 7283
* 5 7294
* 1 7295
* 127 590
* 5 7297
* 1 7298
+ 7296 7299
+ 7293 7300
+ 7290 7301
+ 7288 7302
+ 7286 7303
+ 7282 7304
+ 7279 7305
= 1 6126
+ 7286 7288
+ 7282 7308
+ 7279 7309
+ 7302 7310
* 5 6143
* 17 7283
* 5 7313
* 590 597
* 446 7315
* 17 7316
* 5 7317
* 446 597
* 17 7319
* 5 7320
+ 7318 7321
+ 7314 7322
+ 7312 7323
* 17 127
* 5 7325
* 17 7297
* 5 7327
* 127 7315
* 17 7329
* 5 7330
* 127 597
* 17 7332
* 5 7333
+ 7331 7334
+ 7328 7335
+ 7326 7336
+ 7324 7337
= 7338 1
+ 7288 7301
+ 7286 7340
+ 7282 7341
+ 7279 7342
+ 7290 7343
+ 7334 7323
+ 7331 7345
+ 7328 7346
+ 7326 7347
+ 7312 7348
= 7349 1
+ 7290 7342
+ 7279 7351
+ 7312 7347
+ 7326 7353
+ 7326 1
= 7354 7355
= 7353 1
+ 7290 7341
+ 7282 7358
+ 7312 7346
+ 7328 7360
+ 7328 1
= 7361 7362
= 7360 1
+ 7290 7340
+ 7286 7365
+ 7312 7345
+ 7331 7367
+ 7331 1
= 7368 7369
+ 7334 1
+ 7312 7371
+ 7312 1
+ 7334 7373
= 7372 7374
* 17 6184
+ 7376 8
+ 7376 1
+ 5 7378
= 7377 7379
all 7380
spec 34 7290 2903
spec 7381 7288 7382
spec 7375 7301 7383
refl 7366
law 7385
subst 7370 7365 7303 7384 7386
+ 7312 7369
+ 7331 7373
= 7388 7389
spec 7381 7286 7382
spec 7390 7340 7391
subst 7364 7366 7304 7387 7392
refl 7359
law 7394
subst 7363 7358 7304 7393 7395
+ 7312 7362
+ 7328 7373
= 7397 7398
spec 7381 7282 7382
spec 7399 7341 7400
subst 7357 7359 7305 7396 7401
refl 7352
law 7403
subst 7356 7351 7305 7402 7404
+ 7312 7355
+ 7326 7373
= 7406 7407
spec 7381 7279 7382
spec 7408 7342 7409
subst 7350 7352 7306 7405 7410
+ 7301 7310
+ 7290 7412
+ 7323 7337
+ 7312 7414
= 7415 7373
= 7414 1
+ 7288 7300
+ 7286 7418
+ 7282 7419
+ 7279 7420
+ 7293 7421
+ 7334 7322
+ 7331 7423
+ 7328 7424
+ 7326 7425
+ 7314 7426
= 7427 1
+ 7293 7420
+ 7279 7429
+ 7314 7425
+ 7326 7431
= 7432 7355
= 7431 1
+ 7293 7419
+ 7282 7435
+ 7314 7424
+ 7328 7437
= 7438 7362
= 7437 1
+ 7293 7418
+ 7286 7441
+ 7314 7423
+ 7331 7443
= 7444 7369
+ 7314 7371
+ 7314 1
+ 7334 7447
= 7446 7448
* 112 7315
* 17 7450
+ 7451 8
+ 7451 1
+ 5 7453
= 7452 7454
all 7455
spec 34 7293 2903
spec 7456 7288 7457
spec 7449 7300 7458
refl 7442
law 7460
subst 7445 7441 7340 7459 7461
+ 7314 7369
+ 7331 7447
= 7463 7464
spec 7456 7286 7457
spec 7465 7418 7466
subst 7440 7442 7341 7462 7467
refl 7436
law 7469
subst 7439 7435 7341 7468 7470
+ 7314 7362
+ 7328 7447
= 7472 7473
spec 7456 7282 7457
spec 7474 7419 7475
subst 7434 7436 7342 7471 7476
refl 7430
law 7478
subst 7433 7429 7342 7477 7479
+ 7314 7355
+ 7326 7447
= 7481 7482
spec 7456 7279 7457
spec 7483 7420 7484
subst 7428 7430 7343 7480 7485
+ 7300 7310
+ 7293 7487
+ 7322 7337
+ 7314 7489
= 7490 7447
= 7489 1
+ 7288 7299
+ 7286 7493
+ 7282 7494
+ 7279 7495
+ 7296 7496
+ 7334 7321
+ 7331 7498
+ 7328 7499
+ 7326 7500
+ 7318 7501
= 7502 1
+ 7296 7495
+ 7279 7504
+ 7318 7500
+ 7326 7506
= 7507 7355
= 7506 1
+ 7296 7494
+ 7282 7510
+ 7318 7499
+ 7328 7512
= 7513 7362
= 7512 1
+ 7296 7493
+ 7286 7516
+ 7318 7498
+ 7331 7518
= 7519 7369
+ 7318 7371
+ 7318 1
+ 7334 7522
= 7521 7523
* 597 765
* 590 7525
* 112 7526
* 17 7527
+ 7528 8
+ 7528 1
+ 5 7530
= 7529 7531
all 7532
spec 34 7296 2903
spec 7533 7288 7534
spec 7524 7299 7535
refl 7517
law 7537
subst 7520 7516 7418 7536 7538
+ 7318 7369
+ 7331 7522
= 7540 7541
spec 7533 7286 7534
spec 7542 7493 7543
subst 7515 7517 7419 7539 7544
refl 7511
law 7546
subst 7514 7510 7419 7545 7547
+ 7318 7362
+ 7328 7522
= 7549 7550
spec 7533 7282 7534
spec 7551 7494 7552
subst 7509 7511 7420 7548 7553
refl 7505
law 7555
subst 7508 7504 7420 7554 7556
+ 7318 7355
+ 7326 7522
= 7558 7559
spec 7533 7279 7534
spec 7560 7495 7561
subst 7503 7505 7421 7557 7562
+ 7299 7310
+ 7296 7564
+ 7321 7337
+ 7318 7566
= 7567 7522
= 7566 1
+ 7299 7309
+ 7279 7570
+ 7321 7336
+ 7326 7572
= 7573 7355
= 7572 1
+ 7299 7308
+ 7282 7576
+ 7321 7335
+ 7328 7578
= 7579 7362
= 7578 1
+ 7299 7288
+ 7286 7582
+ 7321 7334
+ 7331 7584
= 7585 7369
+ 7321 1
+ 1 7321
= 7587 7588
spec 15 7299 2903
spec 7589 7288 7590
refl 7583
law 7592
subst 7586 7582 7493 7591 7593
+ 7321 7369
+ 7331 7587
= 7595 7596
* 590 765
* 112 7598
* 17 7599
+ 7600 8
+ 7600 1
+ 5 7602
= 7601 7603
all 7604
spec 34 7299 2903
spec 7605 7286 7606
spec 7597 7288 7607
subst 7581 7583 7494 7594 7608
refl 7577
law 7610
subst 7580 7576 7494 7609 7611
+ 7321 7362
+ 7328 7587
= 7613 7614
spec 7605 7282 7606
spec 7615 7308 7616
subst 7575 7577 7495 7612 7617
refl 7571
law 7619
subst 7574 7570 7495 7618 7620
+ 7321 7355
+ 7326 7587
= 7622 7623
spec 7605 7279 7606
spec 7624 7309 7625
subst 7569 7571 7496 7621 7626
refl 7565
law 7628
subst 7568 7564 7496 7627 7629
+ 7322 1
+ 7318 7587
= 7631 7632
+ 7528 5
+ 7634 1
= 7635 7529
all 7636
spec 23 7296 2903
spec 7637 7299 7638
spec 7633 7310 7639
subst 7492 7565 7497 7630 7640
subst 7492 7497 7421 7563 7641
refl 7488
law 7643
subst 7491 7487 7421 7642 7644
+ 7323 1
+ 7314 7631
= 7646 7647
+ 7451 5
+ 7649 1
= 7650 7452
all 7651
spec 23 7293 2903
spec 7652 7300 7653
spec 7648 7310 7654
subst 7417 7488 7422 7645 7655
subst 7417 7422 7343 7486 7656
refl 7413
law 7658
subst 7416 7412 7343 7657 7659
+ 7324 1
+ 7312 7646
= 7661 7662
+ 7376 5
+ 7664 1
= 7665 7377
all 7666
spec 23 7290 2903
spec 7667 7301 7668
spec 7663 7310 7669
subst 7339 7413 7344 7660 7670
subst 7339 7344 7306 7411 7671
+ 7302 6118
+ 7324 6125
= 7674 7661
= 6125 1
+ 7279 7288
* 5882 7677
+ 7326 7334
* 5766 7679
= 7680 1
+ 7282 7286
+ 7677 7682
+ 7328 7331
+ 7679 7684
= 7685 1
+ 7288 7682
+ 7279 7687
+ 7334 7684
+ 7326 7689
= 7690 7355
= 7689 1
+ 7288 7286
+ 7282 7693
+ 7334 7331
+ 7328 7695
= 7696 7362
+ 1 7334
= 7371 7698
spec 15 7288 2903
spec 7699 7286 7700
refl 7694
law 7702
subst 7697 7693 7308 7701 7703
+ 7334 7362
+ 7328 7371
= 7705 7706
* 446 765
* 112 7708
* 17 7709
+ 7710 8
+ 7710 1
+ 5 7712
= 7711 7713
all 7714
spec 34 7288 2903
spec 7715 7282 7716
spec 7707 7286 7717
subst 7692 7694 7309 7704 7718
refl 7688
law 7720
subst 7691 7687 7309 7719 7721
+ 7679 1
+ 7326 7371
= 7723 7724
* 17 7280
+ 7726 5
+ 7727 1
+ 7726 8
= 7728 7729
all 7730
spec 23 7279 2903
spec 7731 7288 7732
spec 7725 7682 7733
subst 7686 7688 7310 7722 7734
* 51 7677
* 446 7677
+ 7736 7737
* 51 7679
* 590 7679
+ 7739 7740
= 7741 1
+ 7677 7737
+ 7679 7740
= 7744 7723
= 7740 1
* 446 7279
* 446 7288
+ 7747 7748
* 590 7326
* 590 7334
+ 7750 7751
= 7752 1
+ 7282 7748
+ 7328 7751
= 7755 7362
= 7751 1
* 446 7287
* 1 7758
* 590 7333
* 5 7760
= 7761 59
= 7760 1
* 446 6184
* 5 7764
* 590 7332
* 17 7766
= 7767 70
= 7766 1
* 7280 590
* 7297 1
* 127 6198
= 7771 7772
* 446 5
* 7774 1
* 446 59
= 7775 7776
all 7777
spec 86 112 2903
spec 7778 446 7779
spec 7773 590 7780
* 446 112
* 7782 590
* 590 127
* 7784 597
= 7785 6189
spec 6200 112 6201
refl 7783
law 7788
subst 7786 7782 7280 7787 7789
= 1 7785
* 7784 1
* 127 1
* 590 7793
= 7792 7794
* 597 5
* 7796 1
* 597 59
= 7797 7798
all 7799
spec 86 446 2903
spec 7800 112 7801
spec 7795 590 7802
subst 7791 7783 7764 7803 7789
subst 7769 7783 7770 7790 7804
subst 7769 7770 7284 7781 7805
refl 7765
law 7807
subst 7768 7764 7284 7806 7808
* 5 446
* 7810 6184
* 6144 1
* 17 6198
= 7812 7813
* 148 1
* 112 59
= 7815 7816
all 7817
spec 86 5 2903
spec 7818 446 7819
spec 7814 6184 7820
* 7774 6184
* 6177 7332
* 1 7332
= 7823 7824
spec 6200 5 6201
refl 7822
law 7827
subst 7825 7774 7810 7826 7828
= 1 7823
* 6177 1
* 590 70
= 7831 7832
spec 7800 5 7801
spec 7833 6184 7834
subst 7830 7822 7758 7835 7828
subst 7763 7822 7811 7829 7836
subst 7763 7811 7765 7821 7837
subst 7763 7765 7285 7809 7838
refl 7759
law 7840
subst 7762 7758 7285 7839 7841
* 1 446
* 7843 7287
* 5 590
* 7845 1
* 5 6198
= 7846 7847
spec 86 1 2903
spec 85 446 7849
spec 7848 7287 7850
* 446 1
* 7852 7287
* 590 5
* 7854 7333
* 1 7333
= 7855 7856
spec 6200 1 6201
refl 7853
law 7859
subst 7857 7852 7843 7858 7860
= 1 7855
* 7854 1
* 590 59
= 7863 7864
spec 7800 1 7801
spec 7865 7287 7866
subst 7862 7853 7748 7867 7860
subst 7757 7853 7844 7861 7868
subst 7757 7844 7759 7851 7869
subst 7757 7759 7286 7842 7870
refl 7754
law 7872
subst 7756 7748 7286 7871 7873
+ 1 7751
= 7752 7875
= 7750 1
* 446 7278
* 1 7878
* 590 7325
* 5 7880
= 7881 59
= 7880 1
* 5 7782
* 17 7784
= 7885 70
refl 7884
law 7887
subst 7886 7782 7280 7787 7888
* 7810 112
spec 7814 112 7820
* 7774 112
* 6177 127
* 1 127
= 7893 7894
refl 7892
law 7896
subst 7895 7774 7810 7826 7897
= 1 7893
spec 7833 112 7834
subst 7899 7892 7878 7900 7897
subst 7883 7892 7890 7898 7901
subst 7883 7890 7884 7891 7902
subst 7883 7884 7281 7889 7903
refl 7879
law 7905
subst 7882 7878 7281 7904 7906
* 7843 7278
spec 7848 7278 7850
* 7852 7278
* 7854 7325
* 1 7325
= 7911 7912
refl 7910
law 7914
subst 7913 7852 7843 7858 7915
= 1 7911
spec 7865 7278 7866
subst 7917 7910 7747 7918 7915
subst 7877 7910 7908 7916 7919
subst 7877 7908 7879 7909 7920
subst 7877 7879 7282 7907 7921
refl 7749
law 7923
subst 7876 7747 7282 7922 7924
subst 7753 7754 7682 7874 7925
* 590 7355
+ 7750 6198
= 7927 7928
* 597 8
+ 7796 6188
= 7930 7931
all 7932
spec 74 446 2903
spec 7933 7279 7934
spec 7929 7288 7935
subst 7746 7749 7682 7926 7936
refl 7743
law 7938
subst 7745 7737 7682 7937 7939
+ 1 7740
= 7741 7941
= 7739 1
* 51 7279
* 51 7288
+ 7944 7945
* 51 7326
* 51 7334
+ 7947 7948
= 7949 1
+ 7279 7945
+ 7326 7948
= 7952 7355
spec 56 7288 2903
refl 7951
law 7955
subst 7953 7945 7288 7954 7956
+ 1 7948
= 7949 7958
spec 56 7279 2903
refl 7946
law 7961
subst 7959 7944 7279 7960 7962
subst 7950 7951 7677 7957 7963
* 51 7355
+ 7947 55
= 7965 7966
* 51 8
+ 244 55
= 7968 7969
all 7970
spec 74 51 2903
spec 7971 7279 7972
spec 7967 7288 7973
subst 7943 7946 7677 7964 7974
refl 7738
law 7976
subst 7942 7736 7677 7975 7977
subst 7742 7743 7683 7940 7978
spec 6339 7677 6340
subst 7681 7738 7683 7979 7980
subst 7681 7683 7310 7735 7981
* 5882 6117
* 5766 6124
= 7984 6337
= 6124 1
* 1 7845
+ 64 7987
* 7988 112
* 5 17
* 17 597
* 5 7991
+ 7990 7992
* 7993 127
= 7994 1
* 64 112
* 7987 112
+ 7996 7997
* 7990 127
* 7992 127
+ 7999 8000
= 8001 1
+ 7279 7997
+ 7326 8000
= 8004 7355
= 8000 1
* 7845 112
* 1 8007
* 7991 127
* 5 8009
= 8010 59
= 8009 1
* 5 6179
* 597 127
* 17 8014
= 8015 70
spec 6190 112 6191
refl 8013
law 8018
subst 8016 6179 6184 8017 8019
* 7991 1
* 17 6188
= 8021 8022
spec 7818 590 7819
spec 8023 112 8024
subst 8012 8013 7287 8020 8025
refl 8008
law 8027
subst 8011 8007 7287 8026 8028
* 7992 1
* 5 8021
= 8030 8031
spec 85 7845 7849
spec 8032 112 8033
subst 8006 8008 7288 8029 8034
refl 8003
law 8036
subst 8005 7997 7288 8035 8037
+ 1 8000
= 8001 8039
* 7990 1
* 5 70
= 8041 8042
spec 85 5 7849
spec 8043 112 8044
refl 7998
law 8046
subst 8040 7996 7279 8045 8047
subst 8002 8003 7677 8038 8048
* 7993 1
+ 8041 8030
= 8050 8051
* 17 112
+ 8053 5
* 8054 1
* 8053 1
+ 8056 59
= 8055 8057
all 8058
spec 80 64 2903
spec 8059 7987 8060
spec 8052 112 8061
subst 7995 7998 7677 8049 8062
= 6124 7894
= 6123 1
+ 5 7845
* 8066 1
+ 17 7991
* 8068 5
= 8069 1
+ 59 7846
* 7991 5
+ 69 8072
= 8073 1
+ 64 7846
+ 7990 8072
+ 7990 1
= 8076 8077
= 8072 1
* 5 6199
* 5 597
* 17 8081
= 8082 1
* 64 590
spec 8043 590 8044
* 69 597
= 8086 6189
* 1 17
= 70 8088
spec 66 5 2903
spec 8089 1 8090
refl 1984
law 8092
subst 8087 59 64 8091 8093
= 1 8086
spec 7818 1 7819
spec 84 590 8096
subst 8095 1984 8080 8097 8093
subst 8083 1984 8084 8094 8098
subst 8083 8084 7987 8085 8099
* 17 7796
= 8101 70
spec 6190 1 6191
refl 7847
law 8104
subst 8102 6198 6199 8103 8105
spec 8023 1 8024
subst 8079 7847 8080 8106 8107
subst 8079 8080 7987 8100 8108
refl 8075
law 8110
subst 8078 7846 7987 8109 8111
+ 1 8072
= 8073 8113
refl 8071
law 8115
subst 8114 59 64 8091 8116
subst 8074 8075 7988 8112 8117
* 8068 1
+ 70 8021
= 8119 8120
* 135 1
+ 335 59
= 8122 8123
all 8124
spec 80 5 2903
spec 8125 7845 8126
spec 8121 1 8127
subst 8070 8071 7988 8118 8128
= 6123 64
= 4906 1
* 5766 5
* 5836 17
= 8133 1
+ 244 7854
* 597 17
+ 6156 8136
= 8137 1
+ 5 7854
+ 17 8136
= 8140 25
spec 6190 5 6191
refl 8139
law 8143
subst 8141 7854 7845 8142 8144
+ 1 8136
= 8137 8146
spec 56 5 2903
refl 8135
law 8149
subst 8147 244 5 8148 8150
subst 8138 8139 8066 8145 8151
spec 6373 5 6374
subst 8134 8135 8066 8152 8153
= 4906 8088
refl 1120
law 8156
subst 8155 848 5766 5873 8157
subst 8131 8132 8066 8154 8158
refl 6116
law 8160
subst 8130 1120 8066 8159 8161
subst 8065 8067 7988 8129 8162
subst 8064 6116 7988 8163 7273
subst 7986 7989 7677 8063 8164
refl 7983
law 8166
subst 7985 6117 7677 8165 8167
* 1 6124
= 6125 8169
refl 6118
law 8171
subst 8170 638 5882 5928 8172
subst 7676 7983 7678 8168 8173
subst 7676 7678 7310 7982 8174
refl 7673
law 8176
subst 7675 6118 7310 8175 8177
+ 1 6125
= 6126 8179
= 6122 1
+ 7290 7293
* 5766 8182
+ 7312 7314
* 5836 8184
= 8185 1
+ 8182 7300
+ 8184 1
+ 7312 7447
= 8188 8189
spec 7667 7293 7668
spec 8190 7300 8191
* 51 8182
* 590 8182
+ 8193 8194
* 51 8184
* 597 8184
+ 8196 8197
= 8198 1
+ 8182 8194
+ 8184 8197
= 8201 8188
= 8197 1
+ 7299 7296
spec 7589 7296 7590
* 590 7290
* 590 7293
+ 8206 8207
* 597 7312
* 597 7314
+ 8209 8210
= 8211 1
+ 7299 8207
+ 7321 8210
= 8214 7587
= 8210 1
* 590 7292
* 1 8217
* 597 7313
* 5 8219
= 8220 59
= 8219 1
* 590 7291
* 5 8223
* 597 7283
* 17 8225
= 8226 70
= 8225 1
* 590 446
* 127 8229
* 597 590
* 446 8231
= 8232 7852
spec 6190 446 6191
refl 8230
law 8235
subst 8233 8229 7283 8234 8236
* 7297 446
* 7319 1
* 446 6188
= 8239 8240
all 7865
spec 86 127 2903
spec 8242 590 8243
spec 8241 446 8244
* 7784 446
* 597 446
* 8247 590
= 8248 6199
spec 6190 127 6191
refl 8246
law 8251
subst 8249 7784 7297 8250 8252
= 1 8248
* 8247 1
* 597 7852
= 8255 8256
* 765 5
* 8258 1
* 765 59
= 8259 8260
all 8261
spec 86 590 2903
spec 8262 127 8263
spec 8257 446 8264
subst 8254 8246 8223 8265 8252
subst 8228 8246 8238 8253 8266
subst 8228 8238 8230 8245 8267
subst 8228 8230 7294 8237 8268
refl 8224
law 8270
subst 8227 8223 7294 8269 8271
* 7845 7291
spec 8023 7291 8024
* 7854 7291
* 8136 7283
* 1 7283
= 8276 8277
refl 8275
law 8279
subst 8278 7854 7845 8142 8280
= 1 8276
* 8136 1
* 597 70
= 8283 8284
spec 8262 5 8263
spec 8285 7291 8286
subst 8282 8275 8217 8287 8280
subst 8222 8275 8273 8281 8288
subst 8222 8273 8224 8274 8289
subst 8222 8224 7295 8272 8290
refl 8218
law 8292
subst 8221 8217 7295 8291 8293
* 6199 7292
* 8081 1
* 5 6188
= 8296 8297
spec 85 590 7849
spec 8298 7292 8299
* 6198 7292
* 7796 7313
* 1 7313
= 8302 8303
refl 8301
law 8305
subst 8304 6198 6199 8103 8306
= 1 8302
spec 8262 1 8263
spec 7799 7292 8309
subst 8308 8301 8207 8310 8306
subst 8216 8301 8295 8307 8311
subst 8216 8295 8218 8300 8312
subst 8216 8218 7296 8294 8313
refl 8213
law 8315
subst 8215 8207 7296 8314 8316
+ 1 8210
= 8211 8318
= 8209 1
* 590 7289
* 1 8321
* 597 6143
* 5 8323
= 8324 59
= 8323 1
* 5 7784
* 17 8247
= 8328 70
refl 8327
law 8330
subst 8329 7784 7297 8250 8331
* 7845 127
spec 8023 127 8024
* 7854 127
* 8136 446
= 8336 7843
refl 8335
law 8338
subst 8337 7854 7845 8142 8339
= 1 8336
spec 8285 127 8286
subst 8341 8335 8321 8342 8339
subst 8326 8335 8333 8340 8343
subst 8326 8333 8327 8334 8344
subst 8326 8327 7298 8332 8345
refl 8322
law 8347
subst 8325 8321 7298 8346 8348
* 6199 7289
spec 8298 7289 8299
* 6198 7289
* 7796 6143
* 1 6143
= 8353 8354
refl 8352
law 8356
subst 8355 6198 6199 8103 8357
= 1 8353
spec 7799 7289 8309
subst 8359 8352 8206 8360 8357
subst 8320 8352 8350 8358 8361
subst 8320 8350 8322 8351 8362
subst 8320 8322 7299 8349 8363
refl 8208
law 8365
subst 8319 8206 7299 8364 8366
subst 8212 8213 8204 8317 8367
* 597 7373
+ 8209 6188
= 8369 8370
* 765 8
* 765 1
+ 8258 8373
= 8372 8374
all 8375
spec 74 590 2903
spec 8376 7290 8377
spec 8371 7293 8378
subst 8203 8208 8204 8368 8379
subst 8203 8204 7300 8205 8380
refl 8200
law 8382
subst 8202 8194 7300 8381 8383
+ 1 8197
= 8198 8385
= 8196 1
* 51 7290
* 51 7293
+ 8388 8389
* 51 7312
* 51 7314
+ 8391 8392
= 8393 1
+ 7290 8389
+ 7312 8392
= 8396 7373
spec 56 7293 2903
refl 8395
law 8399
subst 8397 8389 7293 8398 8400
+ 1 8392
= 8393 8402
spec 56 7290 2903
refl 8390
law 8405
subst 8403 8388 7290 8404 8406
subst 8394 8395 8182 8401 8407
* 51 7373
+ 8391 55
= 8409 8410
spec 7971 7290 7972
spec 8411 7293 8412
subst 8387 8390 8182 8408 8413
refl 8195
law 8415
subst 8386 8193 8182 8414 8416
subst 8199 8200 8187 8384 8417
spec 6373 8182 6374
subst 8186 8195 8187 8418 8419
subst 8186 8187 7302 8192 8420
* 5766 6114
* 5836 6121
= 8423 6371
= 6121 1
* 1 7810
+ 64 8426
* 8427 127
* 5 6144
+ 7990 8429
* 8430 446
= 8431 1
* 64 127
* 8426 127
+ 8433 8434
* 7990 446
* 8429 446
+ 8436 8437
= 8438 1
+ 7290 8434
+ 7312 8437
= 8441 7373
= 8437 1
* 7810 127
* 1 8444
* 6144 446
* 5 8446
= 8447 59
= 8446 1
* 446 127
* 5 8450
* 17 8229
= 8452 70
spec 6200 127 6201
refl 8451
law 8455
subst 8453 8450 7291 8454 8456
spec 7814 127 7820
subst 8449 8451 7292 8457 8458
refl 8445
law 8460
subst 8448 8444 7292 8459 8461
* 8429 1
* 5 7812
= 8463 8464
spec 85 7810 7849
spec 8465 127 8466
subst 8443 8445 7293 8462 8467
refl 8440
law 8469
subst 8442 8434 7293 8468 8470
+ 1 8437
= 8438 8472
spec 8043 127 8044
refl 8435
law 8475
subst 8473 8433 7290 8474 8476
subst 8439 8440 8182 8471 8477
* 8430 1
+ 8041 8463
= 8479 8480
spec 8059 8426 8060
spec 8481 127 8482
subst 8432 8435 8182 8478 8483
= 6121 7843
= 6120 1
+ 1 7843
* 5 8487
* 17 8066
= 8489 1
* 5 7843
+ 59 8491
* 17 7845
+ 69 8493
= 8494 1
+ 64 8491
+ 7990 8493
= 8497 8077
= 8493 1
* 64 446
spec 8043 446 8044
* 69 590
= 8502 6199
refl 1373
law 8504
subst 8503 59 64 8091 8505
= 1 8502
spec 84 446 8096
subst 8507 1373 8491 8508 8505
subst 8499 1373 8500 8506 8509
subst 8499 8500 8426 8501 8510
refl 8496
law 8512
subst 8498 8491 8426 8511 8513
+ 1 8493
= 8494 8515
refl 8492
law 8517
subst 8516 59 64 8091 8518
subst 8495 8496 8427 8514 8519
* 112 8
+ 148 335
= 8521 8522
all 8523
spec 74 5 2903
spec 8524 1 8525
spec 72 7843 8526
subst 8490 8492 8427 8520 8527
= 6120 70
= 1120 1
* 5882 1
= 8132 1
+ 55 7852
= 8135 1
+ 1 7852
= 8139 8
refl 8535
law 8537
subst 8536 7852 7843 7858 8538
+ 1 7854
= 8135 8540
spec 56 1 2903
refl 8533
law 8543
subst 8541 55 1 8542 8544
subst 8534 8535 8487 8539 8545
spec 6339 1 6340
subst 8532 8533 8487 8546 8547
= 1120 64
refl 4903
law 8550
subst 8549 638 5882 5928 8551
subst 8530 8531 8487 8548 8552
refl 6113
law 8554
subst 8529 4903 8487 8553 8555
subst 8486 8488 8427 8528 8556
subst 8485 6113 8427 8557 7020
subst 8425 8428 8182 8484 8558
refl 8422
law 8560
subst 8424 6114 8182 8559 8561
* 1 6121
= 6122 8563
refl 6115
law 8565
subst 8564 848 5766 5873 8566
subst 8181 8422 8183 8562 8567
subst 8181 8183 7302 8421 8568
refl 6119
law 8570
subst 8180 6115 7302 8569 8571
subst 6127 7673 7311 8178 8572
subst 6127 7311 7306 7672 8573
subst 7307 6119 7306 8574 8571
* 5 7283
* 1 8576
+ 8577 7987
+ 8426 8578
+ 64 8579
+ 112 127
* 8580 8581
* 17 7315
* 5 8583
+ 8584 7992
+ 8429 8585
+ 7990 8586
+ 127 446
* 8587 8588
= 8589 1
+ 7279 7290
+ 8591 7342
+ 7326 7312
+ 8593 7347
= 8594 1
+ 8593 1
= 8596 7407
spec 7731 7290 7732
spec 8597 7342 8598
subst 8595 7352 7306 7405 8599
* 64 8581
* 8579 8581
+ 8601 8602
* 7990 8588
* 8586 8588
+ 8604 8605
= 8606 1
+ 8591 8602
+ 8593 8605
= 8609 8596
= 8605 1
+ 7282 7293
+ 8612 7419
+ 7328 7314
+ 8614 7424
= 8615 1
+ 8614 1
= 8617 7473
* 112 7319
* 17 8619
+ 8620 5
+ 8621 1
+ 8620 8
= 8622 8623
all 8624
spec 23 7282 2903
spec 8625 7293 8626
spec 8618 7419 8627
subst 8616 7436 7342 7471 8628
* 8426 8581
* 8578 8581
+ 8630 8631
* 8429 8588
* 8585 8588
+ 8633 8634
= 8635 1
+ 8612 8631
+ 8614 8634
= 8638 8617
= 8634 1
+ 7286 7296
+ 8641 7493
+ 7331 7318
+ 8643 7498
= 8644 1
+ 8643 1
= 8646 7541
* 446 7525
* 112 8648
* 17 8649
+ 8650 5
+ 8651 1
+ 8650 8
= 8652 8653
all 8654
spec 23 7286 2903
spec 8655 7296 8656
spec 8647 7493 8657
subst 8645 7517 7419 7539 8658
* 8577 8581
* 7987 8581
+ 8660 8661
* 8584 8588
* 7992 8588
+ 8663 8664
= 8665 1
+ 8641 8661
+ 8643 8664
= 8668 8646
= 8664 1
* 7987 127
+ 7997 8671
* 7992 446
+ 8000 8673
= 8674 1
+ 7288 8671
+ 7334 8673
= 8677 7371
= 8673 1
* 1 8333
* 7991 446
* 5 8681
= 8682 59
= 8681 1
subst 8684 8327 7298 8332 8334
refl 8680
law 8686
subst 8683 8333 7298 8685 8687
spec 8032 127 8033
subst 8679 8680 7299 8688 8689
refl 8676
law 8691
subst 8678 8671 7299 8690 8692
+ 1 8673
= 8674 8694
refl 8672
law 8696
subst 8695 7997 7288 8035 8697
subst 8675 8676 7493 8693 8698
* 7992 128
+ 8000 8030
= 8700 8701
* 112 765
* 17 8703
* 8704 8
* 8704 5
* 8704 1
+ 8706 8707
= 8705 8708
all 8709
spec 74 7987 2903
spec 8710 112 8711
spec 8702 127 8712
subst 8670 8672 7493 8699 8713
refl 8667
law 8715
subst 8669 8661 7493 8714 8716
+ 1 8664
= 8665 8718
= 8663 1
* 8577 112
* 8577 127
+ 8721 8722
* 8584 127
* 8584 446
+ 8724 8725
= 8726 1
+ 7286 8722
+ 7331 8725
= 8729 7369
= 8725 1
* 8576 127
* 1 8732
* 8583 446
* 5 8734
= 8735 59
= 8734 1
* 7283 127
* 5 8738
* 7315 446
* 17 8740
= 8741 70
= 8740 1
* 446 7297
* 590 7319
= 8745 1
* 7291 590
* 7283 1
* 446 6198
= 8748 8749
spec 8242 446 8243
spec 8750 590 8751
* 8450 590
* 8229 597
= 8754 6189
refl 8753
law 8756
subst 8755 8450 7291 8454 8757
= 1 8754
* 8229 1
* 590 7852
= 8760 8761
spec 7800 127 7801
spec 8762 590 8763
subst 8759 8753 8744 8764 8757
subst 8746 8753 8747 8758 8765
subst 8746 8747 7294 8752 8766
* 446 7784
* 590 8247
= 8769 6198
refl 8768
law 8771
subst 8770 7784 7297 8250 8772
* 7315 1
* 590 6188
= 8774 8775
spec 7800 590 7801
spec 8776 127 8777
subst 8743 8768 8744 8773 8778
subst 8743 8744 7294 8767 8779
refl 8739
law 8781
subst 8742 8738 7294 8780 8782
* 8583 1
* 17 8774
= 8784 8785
spec 7818 7283 7819
spec 8786 127 8787
subst 8737 8739 7295 8783 8788
refl 8733
law 8790
subst 8736 8732 7295 8789 8791
* 8584 1
* 5 8784
= 8793 8794
spec 85 8576 7849
spec 8795 127 8796
subst 8731 8733 7296 8792 8797
refl 8728
law 8799
subst 8730 8722 7296 8798 8800
+ 1 8725
= 8726 8802
= 8724 1
* 8576 112
* 1 8805
* 8583 127
* 5 8807
= 8808 59
= 8807 1
* 7283 112
* 5 8811
* 7315 127
* 17 8813
= 8814 70
= 8813 1
* 446 6179
* 590 8014
= 8818 6198
refl 8817
law 8820
subst 8819 6179 6184 8017 8821
spec 8776 112 8777
subst 8816 8817 7764 8822 8823
subst 8816 7764 7284 7806 8824
refl 8812
law 8826
subst 8815 8811 7284 8825 8827
spec 8786 112 8787
subst 8810 8812 7285 8828 8829
refl 8806
law 8831
subst 8809 8805 7285 8830 8832
spec 8795 112 8796
subst 8804 8806 7286 8833 8834
refl 8723
law 8836
subst 8803 8721 7286 8835 8837
subst 8727 8728 8641 8801 8838
* 8584 128
+ 8724 8793
= 8840 8841
* 112 7525
* 17 8843
* 8844 8
* 8844 5
* 8844 1
+ 8846 8847
= 8845 8848
all 8849
spec 74 8577 2903
spec 8850 112 8851
spec 8842 127 8852
subst 8720 8723 8641 8839 8853
refl 8662
law 8855
subst 8719 8660 8641 8854 8856
subst 8666 8667 8642 8717 8857
* 8585 1
+ 8793 8030
= 8859 8860
+ 8844 5
* 8862 1
+ 8847 59
= 8863 8864
all 8865
spec 80 8577 2903
spec 8866 7987 8867
spec 8861 8581 8868
subst 8640 8662 8642 8858 8869
subst 8640 8642 7419 8659 8870
refl 8637
law 8872
subst 8639 8631 7419 8871 8873
+ 1 8634
= 8635 8875
= 8633 1
* 8426 112
+ 8878 8434
* 8429 127
+ 8880 8437
= 8881 1
+ 7282 8434
+ 7328 8437
= 8884 7362
refl 8883
law 8886
subst 8885 8434 7293 8468 8887
= 8881 8472
= 8880 1
* 1 7890
* 6144 127
* 5 8892
= 8893 59
= 8892 1
subst 8895 7884 7281 7889 7891
refl 8891
law 8897
subst 8894 7890 7281 8896 8898
spec 8465 112 8466
subst 8890 8891 7282 8899 8900
refl 8879
law 8902
subst 8889 8878 7282 8901 8903
subst 8882 8883 8612 8888 8904
* 8429 128
+ 8880 8463
= 8906 8907
* 17 6264
* 8909 8
* 8909 5
* 8909 1
+ 8911 8912
= 8910 8913
all 8914
spec 74 8426 2903
spec 8915 112 8916
spec 8908 127 8917
subst 8877 8879 8612 8905 8918
refl 8632
law 8920
subst 8876 8630 8612 8919 8921
subst 8636 8637 8613 8874 8922
* 8586 1
+ 8463 8859
= 8924 8925
+ 8909 5
* 8927 1
+ 8912 59
= 8928 8929
all 8930
spec 80 8426 2903
spec 8931 8578 8932
spec 8926 8581 8933
subst 8611 8632 8613 8923 8934
subst 8611 8613 7342 8629 8935
refl 8608
law 8937
subst 8610 8602 7342 8936 8938
+ 1 8605
= 8606 8940
= 8604 1
+ 7996 8433
+ 7999 8436
= 8944 1
+ 7279 8433
+ 7326 8436
= 8947 7355
refl 8946
law 8949
subst 8948 8433 7290 8474 8950
+ 1 8436
= 8944 8952
refl 8943
law 8954
subst 8953 7996 7279 8045 8955
subst 8945 8946 8591 8951 8956
* 7990 128
+ 7999 8041
= 8958 8959
* 8053 8
* 8053 5
+ 8962 8056
= 8961 8963
all 8964
spec 74 64 2903
spec 8965 112 8966
spec 8960 127 8967
subst 8942 8943 8591 8957 8968
refl 8603
law 8970
subst 8941 8601 8591 8969 8971
subst 8607 8608 8592 8939 8972
* 8587 1
+ 8041 8924
= 8974 8975
spec 8059 8579 8060
spec 8976 8581 8977
subst 8590 8603 8592 8973 8978
subst 8590 8592 7306 8600 8979
* 8580 1696
* 8587 1655
= 8982 8974
spec 3079 112 3080
refl 8981
law 8985
subst 8983 1696 8581 8984 8986
* 1 1655
= 6111 8988
= 6110 1
* 8066 8487
* 8068 8066
= 8992 1
+ 8427 8578
+ 8430 1
+ 8429 1
+ 7990 8996
= 8995 8997
+ 8054 1
+ 8053 8
= 8999 9000
all 9001
spec 23 64 2903
spec 9002 8426 9003
spec 8998 8578 9004
* 7845 8487
+ 8488 9006
* 7991 8066
+ 8489 9008
= 9009 1
+ 8427 9006
+ 8430 9008
= 9012 8995
= 9008 1
+ 7987 8577
+ 7992 1
+ 1 7992
= 9016 9017
spec 15 7987 2903
spec 9018 8577 9019
* 7845 7843
+ 7846 9021
* 7991 7845
+ 8072 9023
= 9024 1
+ 7987 9021
+ 7992 9023
= 9027 9016
= 9023 1
* 5 8277
* 5 7315
* 17 9031
= 9032 1
* 64 7283
spec 8043 7283 8044
* 59 7283
* 69 7315
* 1 7315
= 9037 9038
refl 9036
law 9040
subst 9039 59 64 8091 9041
= 1 9037
spec 84 7283 8096
subst 9043 9036 9030 9044 9041
subst 9033 9036 9034 9042 9045
subst 9033 9034 8577 9035 9046
* 590 7843
* 5 9048
* 597 7845
* 17 9050
= 9051 70
= 9050 1
* 1 8229
* 5 8231
= 9055 59
refl 9054
law 9057
subst 9056 8229 7283 8234 9058
* 6199 446
spec 8298 446 8299
* 6198 446
* 7796 590
= 9063 6199
refl 9062
law 9065
subst 9064 6198 6199 8103 9066
= 1 9063
spec 7799 446 8309
subst 9068 9062 9048 9069 9066
subst 9053 9062 9060 9067 9070
subst 9053 9060 9054 9061 9071
subst 9053 9054 8277 9059 9072
refl 9049
law 9074
subst 9052 9048 8277 9073 9075
spec 8023 7843 8024
subst 9029 9049 9030 9076 9077
subst 9029 9030 8577 9047 9078
refl 9026
law 9080
subst 9028 9021 8577 9079 9081
+ 1 9023
= 9024 9083
refl 9022
law 9085
subst 9084 7846 7987 8109 9086
subst 9025 9026 9015 9082 9087
* 7991 8
+ 8072 8021
= 9089 9090
* 8703 8
* 8703 5
* 8703 1
+ 9093 9094
= 9092 9095
all 9096
spec 74 7845 2903
spec 9097 1 9098
spec 9091 7843 9099
subst 9014 9022 9015 9088 9100
subst 9014 9015 8578 9020 9101
refl 9011
law 9103
subst 9013 9006 8578 9102 9104
+ 1 9008
= 9009 9106
refl 9007
law 9108
subst 9107 8488 8427 8528 9109
subst 9010 9011 8994 9105 9110
spec 8121 8487 8127
subst 8993 9007 8994 9111 9112
subst 8993 8994 8580 9005 9113
* 8066 4903
* 8068 1120
= 9116 8119
refl 9115
law 9118
subst 9117 4903 8487 8553 9119
* 1 1120
= 6110 9121
refl 4904
law 9123
subst 9122 1120 8066 8159 9124
subst 8990 9115 8991 9120 9125
subst 8990 8991 8580 9114 9126
refl 4905
law 9128
subst 8989 4904 8580 9127 9129
subst 6112 8981 8582 8987 9130
subst 6112 8582 7306 8980 9131
subst 6112 7306 6119 8575 9132
subst 6112 6119 4906 7277 9133
mp 4907 6109 9134
mp 4902 2903 9135
intro 9136
gen 9137
mp 4810 4811 9138
intro 9139
dne 9140
mp 4869 2903 9141
intro 9142
gen 9143
mp 4810 4811 9144
intro 9145
dne 9146
mp 4836 2903 9147
intro 9148
gen 9149
mp 4810 4811 9150
intro 9151
dne 9152
intro 9153
intro 9154
intro 9155
gen 9156
gen 9157
gen 9158
gen 9159
gen 9160
mp 1693 4784 9161
intro 9162
spec 181 590 2903
= 2603 5
imp 9165 89
all 9166
imp 9167 89
= 2597 5
imp 9169 89
all 9170
imp 9171 89
imp 9168 9172
imp 2601 9173
= 2800 17
imp 9175 89
all 9176
imp 9177 89
= 2800 5
imp 9179 89
all 9180
imp 9181 89
imp 108 9182
imp 9178 9183
all 9184
spec 125 848 2903
spec 9185 446 9186
spec 9174 590 9187
mp 1027 9188 2903
spec 1032 112 2903
mp 1178 9190 2903
intro 9191
mp 1034 9189 9192
mp 4671 9164 9193
intro 9194
dne 9195
intro 9196
mp 1029 2903 9197
+ 765 590
= 9199 798
imp 6077 2265
imp 9201 89
imp 9202 89
imp 2262 9203
imp 9204 89
imp 9205 89
imp 2238 9206
imp 9207 89
imp 9208 89
imp 9200 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
spec 1170 112 2903
+ 597 446
= 9222 765
= 1023 1468
imp 9224 89
all 9225
imp 9226 89
+ 1473 597
= 17 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9227 9233
imp 9234 89
imp 9235 89
imp 1465 9236
imp 9237 89
imp 9238 89
imp 258 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 6603 89
imp 4808 9248
imp 9249 89
imp 9250 89
imp 1517 9251
imp 9252 89
imp 9253 89
imp 9247 9254
imp 9255 89
imp 9256 89
imp 9223 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
spec 9218 17 2903
= 3546 597
= 2201 1323
imp 9268 89
all 9269
imp 9270 89
+ 1328 590
= 17 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 9279 89
imp 1320 9280
imp 9281 89
imp 9282 89
imp 258 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
= 740 1706
imp 9292 89
all 9293
imp 9294 89
+ 1711 112
= 17 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 9295 9301
imp 9302 89
imp 9303 89
imp 1704 9304
imp 9305 89
imp 9306 89
imp 258 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 6478 89
imp 9315 9316
imp 9317 89
imp 9318 89
imp 1214 9319
imp 9320 89
imp 9321 89
imp 9291 9322
imp 9323 89
imp 9324 89
imp 9267 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
spec 9263 5 2903
spec 9328 1 2903
mp 1178 2903 2903
mp 1214 2903 2903
mp 1249 2903 2903
mp 1146 2903 2903
mp 1251 9336 2903
intro 9337
mp 1271 9335 9338
intro 9339
mp 1274 9334 9340
intro 9341
mp 1277 9333 9342
intro 9343
mp 1280 9332 9344
intro 9345
mp 9330 9331 9346
intro 9347
mp 9265 9266 9348
intro 9349
mp 9220 9221 9350
intro 9351
intro 9352
mp 1173 9198 9353
intro 9354
intro 9355
intro 9356
intro 9357
intro 9358
intro 9359
gen 9360
gen 9361
gen 9362
gen 9363
gen 9364
gen 9365
gen 9366
mp 1445 9163 9367
intro 9368
= 127 112
imp 1146 89
all 9371
spec 892 17 2903
= 446 127
= 69 193
imp 9375 89
all 9376
= 59 0
imp 9378 89
spec 198 59 2903
= 0 59
= 0 1
imp 9382 89
imp 326 9383
spec 189 0 2903
spec 9384 59 9385
= 313 148
imp 9387 89
all 9388
imp 9389 89
imp 326 9390
imp 571 9391
spec 333 5 2903
spec 9392 1 9393
imp 6021 326
spec 991 590 2903
spec 9395 5 9396
mp 1372 9397 2903
mp 322 9394 9398
imp 9315 326
spec 991 112 2903
spec 9400 1 9401
mp 1146 9402 2903
mp 326 9399 9403
mp 330 9386 9404
= 1 69
refl 59
law 9407
subst 9406 59 0 2903 9408
mp 9381 9405 9409
intro 9410
mp 9379 9380 9411
= 590 446
* 590 193
* 446 193
= 9414 9415
* 597 193
= 9417 9414
= 597 590
imp 9418 9419
* 765 193
= 9421 221
= 765 5
imp 9422 9423
all 9424
spec 229 590 2903
spec 9425 446 9426
spec 9420 1 9427
= 6188 6198
* 597 430
= 9430 1
* 446 69
* 430 597
= 9433 1
= 127 1
* 69 446
* 430 590
= 9437 1
* 590 430
= 1 9439
= 9439 1
* 446 7990
* 590 8053
= 9443 1
* 5 6176
* 17 6179
= 9446 70
refl 9445
law 9448
subst 9447 6176 6143 6202 9449
* 7810 17
spec 7814 17 7820
* 7774 17
* 6177 112
= 9454 6254
refl 9453
law 9456
subst 9455 7774 7810 7826 9457
= 1 9454
spec 7833 17 7834
subst 9459 9453 9442 9460 9457
subst 9444 9453 9451 9458 9461
subst 9444 9451 9445 9452 9462
subst 9444 9445 7312 9450 9463
= 9439 6198
= 335 6254
spec 66 17 2903
spec 9466 5 9467
refl 9432
law 9469
subst 9465 69 7990 9468 9470
subst 9441 9442 7312 9464 9471
subst 9440 9432 7312 9472 9470
* 17 335
= 8056 9474
spec 7818 17 7819
spec 9475 446 9476
= 9437 6199
refl 9436
law 9479
subst 9478 69 7990 9468 9480
subst 9438 8436 7312 9477 9481
subst 9438 7312 9432 9473 9482
= 1 9437
= 3810 765
+ 765 446
= 9486 798
* 335 590
= 9488 127
imp 4808 9489
imp 6476 9490
imp 6602 9491
imp 9487 9492
imp 6576 9493
+ 798 590
= 9495 1036
= 2597 1050
imp 9497 89
all 9498
imp 9499 89
+ 1055 765
= 17 9501
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9500 9506
imp 9507 89
imp 9508 89
imp 1045 9509
imp 9510 89
imp 9511 89
imp 258 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
= 2263 446
imp 6077 9521
imp 1112 9522
imp 9520 9523
imp 9496 9524
imp 6702 9525
all 9526
+ 1036 597
= 9528 1179
imp 6021 1148
imp 2667 9530
imp 2643 9531
imp 9529 9532
imp 6811 9533
all 9534
all 9535
= 798 0
imp 6824 9537
* 59 1047
= 9539 17
imp 9540 89
imp 1146 9541
imp 9542 89
imp 9543 89
imp 6890 9544
imp 9545 89
imp 9546 89
imp 6866 9547
imp 9548 89
imp 9549 89
imp 6832 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 6830 9564
imp 9565 89
imp 9538 9566
imp 9567 89
imp 1146 2068
imp 3030 9569
imp 2844 9570
imp 6426 9571
imp 9568 9572
all 9573
all 9574
all 9575
= 6923 1047
imp 9577 89
all 9578
imp 9579 89
imp 9580 1028
+ 1047 1
= 9582 1076
imp 9583 89
all 9584
imp 9585 89
+ 2512 112
= 9587 2742
= 637 6841
imp 9589 89
all 9590
imp 9591 89
+ 6846 127
= 17 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
imp 9600 89
imp 6839 9601
imp 9602 89
imp 9603 89
imp 258 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 1152
imp 9613 89
imp 9614 89
imp 6967 9615
imp 9616 89
imp 9617 89
imp 9588 9618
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
imp 9586 9632
imp 9633 89
imp 9581 9634
imp 9635 89
imp 6552 1252
imp 6528 9637
imp 6494 9638
imp 9636 9639
all 9640
all 9641
all 9642
all 9643
+ 2345 1
= 9645 590
imp 9646 89
all 9647
imp 9648 89
imp 9649 1028
= 1030 1038
imp 9651 89
all 9652
imp 9653 89
= 1035 5196
v n23
= 169 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 297
all 9661
all 9662
* 5561 5
s 9664
= 1046 9665
imp 9666 89
all 9667
imp 9668 89
* 1 9665
+ 9670 446
= 17 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9669 9676
imp 9677 89
imp 9678 89
imp 9663 9679
imp 9680 89
imp 9681 89
imp 258 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 1155
imp 9691 89
imp 9692 89
imp 9655 9693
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
imp 9654 9707
imp 9708 89
imp 9650 9709
imp 9710 89
= 1177 1076
imp 6654 1253
imp 9712 9713
imp 9711 9714
all 9715
all 9716
all 9717
all 9718
all 9719
spec 1262 765 2903
spec 9720 597 9721
spec 9644 446 9722
spec 9576 127 9723
spec 9536 112 9724
spec 9527 17 9725
spec 9494 5 9726
mp 6450 9727 2903
mp 9485 9728 2903
mp 6476 9729 2903
mp 1348 9730 2903
mp 1755 9731 2903
subst 9484 9436 112 9732 9480
subst 9435 9436 9432 9483 9733
imp 6420 2103
imp 2844 3033
imp 9736 89
imp 9737 89
imp 6426 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 6425 9752
imp 9753 89
imp 9735 9754
imp 9755 89
imp 6487 2337
imp 6552 2410
imp 9758 89
imp 9759 89
imp 6528 9760
imp 9761 89
imp 9762 89
imp 6494 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 6492 9777
imp 9778 89
imp 9757 9779
imp 9780 89
* 335 597
= 9782 127
imp 4808 9783
imp 6476 9784
imp 6602 9785
imp 9487 9786
imp 9781 9787
imp 6613 6716
imp 6678 6787
imp 9790 89
imp 9791 89
imp 6654 9792
imp 9793 89
imp 9794 89
imp 6620 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 6618 9809
imp 9810 89
imp 9789 9811
imp 9812 89
= 1147 446
imp 6077 9814
imp 1112 9815
imp 9520 9816
imp 9496 9817
imp 9813 9818
all 9819
imp 6715 9537
imp 6781 9544
imp 9822 89
imp 9823 89
imp 6757 9824
imp 9825 89
imp 9826 89
imp 6723 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 6721 9841
imp 9842 89
imp 9821 9843
imp 9844 89
imp 6021 2068
imp 2667 9846
imp 2643 9847
imp 9529 9848
imp 9845 9849
all 9850
all 9851
= 1036 0
imp 6824 9853
* 59 1076
= 9855 17
imp 9856 89
imp 1146 9857
imp 9858 89
imp 9859 89
imp 6890 9860
imp 9861 89
imp 9862 89
imp 6866 9863
imp 9864 89
imp 9865 89
imp 6832 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 6830 9880
imp 9881 89
imp 9854 9882
imp 9883 89
imp 1146 2172
imp 3030 9885
imp 2844 9886
imp 6426 9887
imp 9884 9888
all 9889
all 9890
all 9891
spec 9644 590 9722
spec 9892 127 9893
spec 9852 112 9894
spec 9820 17 9895
spec 9788 5 9896
mp 9756 9897 2903
mp 9485 9898 2903
mp 6476 9899 2903
mp 1348 9900 2903
mp 1755 9901 2903
subst 9434 112 9432 9734 9902
= 1 9433
* 7990 590
spec 9475 590 9476
= 9433 6189
refl 8502
law 9908
subst 9907 69 7990 9468 9909
subst 9434 9905 8429 9906 9910
subst 9904 8502 8429 9911 9909
* 590 7990
* 597 8053
= 9914 1
* 5 6177
* 17 6180
= 9917 70
refl 9916
law 9919
subst 9918 6177 6144 6192 9920
* 7845 17
spec 8023 17 8024
* 7854 17
* 8136 112
= 9925 6254
refl 9924
law 9927
subst 9926 7854 7845 8142 9928
= 1 9925
spec 8285 17 8286
subst 9930 9924 9913 9931 9928
subst 9915 9924 9922 9929 9932
subst 9915 9922 9916 9923 9933
subst 9915 9916 8429 9921 9934
= 9430 6188
* 590 69
refl 9937
law 9938
subst 9936 69 7990 9468 9939
subst 9431 9913 8429 9935 9940
subst 9431 8429 8502 9912 9941
subst 9431 8502 9432 9903 9942
subst 9429 69 193 2903 9943
mp 9416 9428 9944
mp 9413 2903 9945
intro 9946
gen 9947
mp 9377 9412 9948
intro 9949
dne 9950
mp 9374 2903 9951
intro 9952
gen 9953
mp 9372 9373 9954
intro 9955
dne 9956
mp 9370 2903 9957
intro 9958
gen 9959
mp 4810 4811 9960
intro 9961
dne 9962
mp 3722 2903 9963
intro 9964
gen 9965
mp 4810 4811 9966
intro 9967
dne 9968
mp 37 2903 9969
intro 9970
gen 9971
mp 1310 3739 9972
intro 9973
dne 9974
mp 104 2903 9975
intro 9976
spec 4345 1 4346
mp 1305 9978 2903
mp 1427 9979 2903
subst 3325 1 0 9980 3334
subst 3171 0 1 9981 4349
mp 104 2903 9982
intro 9983
mp 3721 9977 9984
intro 9985
dne 9986
intro 9987
intro 9988
gen 9989
gen 9990
gen 9991
gen 9992
mp 1433 9369 9993
intro 9994
mp 1268 2903 2903
intro 9996
intro 9997
mp 1295 2903 9998
intro 9999
dne 10000
mp 1267 10001 2903
intro 10002
intro 10003
gen 10004
gen 10005
gen 10006
mp 1301 9995 10007
intro 10008
mp 1173 2903 2903
intro 10010
intro 10011
mp 1175 2903 10012
intro 10013
dne 10014
mp 1034 10015 9192
= 9436 112
= 9437 127
* 127 112
* 10019 597
= 10020 446
* 8450 765
= 10022 590
* 8229 798
= 10024 1
= 1 597
= 2800 1050
imp 10027 89
all 10028
imp 10029 89
+ 1055 798
= 17 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10030 10036
imp 10037 89
imp 10038 89
imp 1045 10039
imp 10040 89
imp 10041 89
imp 258 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
= 5327 2618
imp 10051 89
all 10052
imp 10053 89
+ 2623 1036
= 17 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10054 10060
imp 10061 89
imp 10062 89
imp 2616 10063
imp 10064 89
imp 10065 89
imp 258 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
= 740 2618
imp 10075 89
all 10076
imp 10077 89
+ 2623 112
= 17 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10078 10084
imp 10085 89
imp 10086 89
imp 2616 10087
imp 10088 89
imp 10089 89
imp 258 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
= 597 1
imp 10098 10099
imp 10074 10100
= 740 2819
imp 10102 89
all 10103
imp 10104 89
+ 2824 112
= 17 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10105 10111
imp 10112 89
imp 10113 89
imp 2817 10114
imp 10115 89
imp 10116 89
imp 258 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 104
imp 6552 10126
all 10127
spec 1020 1036 2903
spec 10128 590 10129
spec 10101 17 10130
mp 10050 10131 2903
mp 1075 10132 2903
refl 590
law 10134
subst 10026 590 17 10133 10135
* 7843 798
= 10137 112
= 1 590
= 2597 1087
imp 10140 89
all 10141
imp 10142 89
+ 1092 765
= 17 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 1083 10152
imp 10153 89
imp 10154 89
imp 258 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
= 740 1050
imp 10164 89
all 10165
imp 10166 89
+ 1055 112
= 17 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 89
imp 1045 10176
imp 10177 89
imp 10178 89
imp 258 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
= 590 1
imp 10187 10188
imp 10050 10189
imp 10098 104
imp 3030 10191
all 10192
spec 1020 798 2903
spec 10193 446 10194
spec 10190 5 10195
mp 10163 10196 2903
mp 1112 10197 2903
refl 446
law 10199
subst 10139 446 5 10198 10200
* 70 798
= 10202 112
= 1 446
= 1023 1323
imp 10205 89
all 10206
imp 10207 89
+ 1328 597
= 17 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10208 10214
imp 10215 89
imp 10216 89
imp 1320 10217
imp 10218 89
imp 10219 89
imp 258 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
= 2597 1468
imp 10229 89
all 10230
imp 10231 89
+ 1473 765
= 17 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10232 10238
imp 10239 89
imp 10240 89
imp 1465 10241
imp 10242 89
imp 10243 89
imp 258 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
= 446 1
imp 5965 10253
imp 10252 10254
= 740 1087
imp 10256 89
all 10257
imp 10258 89
+ 1092 112
= 17 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
imp 10267 89
imp 1083 10268
imp 10269 89
imp 10270 89
imp 258 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 104
imp 1112 10280
all 10281
spec 1020 597 2903
spec 10282 127 10283
spec 10255 1 10284
mp 10228 10285 2903
imp 589 297
all 10287
all 10288
* 380 5
s 10290
= 637 10291
imp 10292 89
all 10293
imp 10294 89
* 1 10291
+ 10296 127
= 17 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 10295 10302
imp 10303 89
imp 10304 89
imp 10289 10305
imp 10306 89
imp 10307 89
imp 258 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
+ 798 597
= 1035 10317
+ 1 765
= 2967 10319
= 127 765
imp 10320 10321
= 3078 13
= 446 5
imp 10323 10324
all 10325
spec 46 112 2903
spec 10326 597 10327
spec 10322 798 10328
+ 1036 127
= 10330 1
+ 1036 765
= 1 10332
refl 10317
law 10334
subst 10333 10317 1036 2903 10335
subst 10331 1036 10317 10336 2903
mp 10318 10329 10337
subst 10316 112 597 10338 2903
mp 6021 10286 10339
refl 127
law 10341
subst 10204 127 1 10340 10342
subst 10203 1 127 10343 2903
subst 10138 5 446 10201 10344
subst 10025 17 590 10136 10345
intro 10346
mp 1148 2903 2903
intro 10348
intro 10349
mp 1150 2903 10350
intro 10351
dne 10352
mp 1148 10347 10353
intro 10354
intro 9336
intro 10356
mp 1150 2903 10357
intro 10358
dne 10359
mp 1146 10355 10360
intro 10361
mp 1151 2903 2903
intro 10363
intro 10364
mp 1153 2903 10365
intro 10366
dne 10367
mp 1151 10362 10368
intro 10369
mp 1112 2903 2903
intro 10371
intro 10372
mp 1153 2903 10373
intro 10374
dne 10375
mp 1112 10370 10376
intro 10377
mp 1154 2903 2903
intro 10379
intro 10380
mp 1156 2903 10381
intro 10382
dne 10383
mp 1154 10378 10384
intro 10385
mp 1075 2903 2903
intro 10387
intro 10388
mp 1156 2903 10389
intro 10390
dne 10391
mp 1075 10386 10392
intro 10393
mp 1157 2903 2903
intro 10395
intro 10396
mp 1159 2903 10397
intro 10398
dne 10399
mp 1157 10394 10400
intro 10401
mp 1037 2903 2903
intro 10403
intro 10404
mp 1159 2903 10405
intro 10406
dne 10407
mp 1037 10402 10408
intro 10409
mp 1160 10410 2903
mp 10023 2903 10411
intro 10412
gen 10413
mp 1162 2903 10414
intro 10415
dne 10416
mp 10021 2903 10417
intro 10418
gen 10419
mp 1165 2903 10420
intro 10421
dne 10422
mp 10018 2903 10423
intro 10424
gen 10425
mp 1168 2903 10426
intro 10427
dne 10428
mp 10017 2903 10429
intro 10430
gen 10431
mp 1171 10016 10432
intro 10433
dne 10434
intro 10435
intro 10436
intro 10437
intro 10438
intro 10439
gen 10440
gen 10441
gen 10442
gen 10443
gen 10444
gen 10445
gen 10446
mp 1263 10009 10447
intro 10448
= 169 1022
imp 10450 89
all 10451
imp 10452 89
imp 10453 297
all 10454
all 10455
* 1612 5
s 10457
= 637 10458
imp 10459 89
all 10460
imp 10461 89
* 1 10458
+ 10463 127
= 17 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10462 10469
imp 10470 89
imp 10471 89
imp 10456 10472
imp 10473 89
imp 10474 89
imp 258 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
= 740 10458
imp 10484 89
all 10485
imp 10486 89
+ 10463 112
= 17 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 10487 10493
imp 10494 89
imp 10495 89
imp 10456 10496
imp 10497 89
imp 10498 89
imp 258 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 104
imp 10483 10508
all 10509
all 10510
imp 1020 10511
all 10512
= 637 245
imp 10514 89
all 10515
imp 10516 89
+ 250 127
= 17 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
imp 10517 10523
imp 10524 89
imp 10525 89
imp 300 10526
imp 10527 89
imp 10528 89
imp 258 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 917 104
imp 10537 10538
all 10539
all 10540
ind 1020
spec 919 1 2903
mp 917 10543 2903
subst 3325 1 51 10544 3334
spec 919 5 2903
mp 10537 10546 2903
subst 3171 51 1 10545 10547
intro 10548
intro 10549
gen 10550
gen 10551
mp 10541 10542 10552
= 17 385
imp 10554 89
imp 1146 10555
imp 10556 89
imp 10557 89
all 10558
= 169 1222
imp 10560 89
all 10561
imp 10562 89
imp 10563 297
all 10564
all 10565
* 2097 5
s 10567
= 740 10568
imp 10569 89
all 10570
imp 10571 89
* 1 10568
+ 10573 112
= 17 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10572 10579
imp 10580 89
imp 10581 89
imp 10566 10582
imp 10583 89
imp 10584 89
imp 258 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
= 5 646
imp 10594 89
imp 9315 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10593 10600
spec 988 17 2903
spec 10601 5 10602
mp 10483 10603 2903
= 17 646
imp 10605 89
imp 9315 10606
imp 10607 89
imp 10608 89
all 10609
= 637 10568
imp 10611 89
all 10612
imp 10613 89
+ 10573 127
= 17 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10614 10620
imp 10621 89
imp 10622 89
imp 10566 10623
imp 10624 89
imp 10625 89
imp 258 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
= 169 1187
imp 10635 89
all 10636
imp 10637 89
imp 10638 297
all 10639
all 10640
* 2331 5
s 10642
= 740 10643
imp 10644 89
all 10645
imp 10646 89
* 1 10643
+ 10648 112
= 17 10649
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 10647 10654
imp 10655 89
imp 10656 89
imp 10641 10657
imp 10658 89
imp 10659 89
imp 258 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
= 5 4903
imp 10669 89
imp 4808 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10668 10675
spec 988 112 2903
spec 10676 5 10677
mp 10634 10678 2903
= 6129 1
mp 10605 2903 2903
intro 10681
intro 10682
mp 10607 2903 10683
intro 10684
dne 10685
subst 3741 17 646 10686 3743
= 6129 4903
imp 4808 3171
imp 1813 10689
imp 6077 104
imp 1372 10691
all 10692
spec 10693 5 2903
spec 10690 1 10694
= 112 643
imp 10696 89
imp 1755 10697
mp 1755 2903 2903
intro 10699
intro 10700
mp 10698 2903 10701
intro 10702
dne 10703
mp 1755 10695 10704
mp 9315 2903 2903
intro 10706
intro 10707
mp 10607 2903 10708
intro 10709
dne 10710
mp 9315 10705 10711
refl 643
law 10713
subst 10688 5 1 10712 10714
subst 10680 646 17 10687 10715
mp 10696 2903 2903
intro 10717
intro 10718
mp 10698 2903 10719
intro 10720
dne 10721
subst 9435 643 17 10716 10722
mp 3722 2903 10723
intro 10724
gen 10725
mp 10610 10679 10726
intro 10727
dne 10728
mp 37 2903 10729
intro 10730
gen 10731
mp 10559 10604 10732
intro 10733
dne 10734
intro 10735
intro 10736
gen 10737
gen 10738
intro 10739
gen 10740
mp 10513 10553 10741
mp 1021 10449 10742
intro 10743
imp 944 326
all 10745
imp 991 10746
all 10747
imp 917 326
all 10749
ind 991
spec 317 0 2903
subst 326 51 1 10545 10752
intro 10753
gen 10754
mp 10750 10751 10755
= 5 385
imp 10757 89
imp 1146 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10507 10763
spec 988 5 2903
spec 10764 1 10765
mp 944 10766 2903
subst 3949 5 979 2903 4219
= 313 380
imp 10769 89
all 10770
imp 10771 89
= 313 636
imp 10773 89
all 10774
imp 10775 89
= 313 643
imp 10777 89
all 10778
imp 10779 89
imp 326 10780
imp 10776 10781
spec 333 168 2903
spec 10782 1 10783
spec 317 17 2903
mp 10772 10784 10785
imp 1146 326
spec 10787 1 2903
mp 978 10788 2903
mp 326 10786 10789
subst 326 979 5 10768 10790
intro 10791
mp 980 2903 2903
intro 10793
intro 10794
mp 982 2903 10795
intro 10796
dne 10797
mp 980 10792 10798
intro 10799
mp 978 2903 2903
intro 10801
intro 10802
mp 982 2903 10803
intro 10804
dne 10805
mp 978 10800 10806
intro 10807
mp 983 10808 2903
mp 322 2903 10809
intro 10810
gen 10811
mp 985 10767 10812
intro 10813
dne 10814
intro 10815
gen 10816
intro 10817
gen 10818
mp 10748 10756 10819
mp 992 10744 10820
intro 10821
imp 10559 89
= 112 646
imp 10824 89
imp 9315 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
s 6129
= 7 10831
imp 10832 89
all 10833
imp 10834 89
* 1 10831
+ 10836 5
= 112 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10835 10842
imp 10843 89
imp 10844 89
all 10845
= 446 270
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 268 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
all 10856
spec 417 5 2903
spec 10857 1 10858
spec 415 112 10859
= 127 4903
imp 10861 89
imp 4808 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
spec 10865 1 2903
= 127 251
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 249 10873
imp 10874 89
= 590 270
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 268 10880
imp 10881 89
= 590 289
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 287 10887
imp 10888 89
imp 10882 10889
imp 1116 10890
all 10891
all 10892
= 169 1121
imp 10894 89
all 10895
imp 10896 89
+ 1126 17
= 127 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10897 10903
imp 10904 89
imp 10905 89
imp 10893 10906
imp 10907 89
imp 10908 89
imp 10875 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
spec 9313 17 2903
s 6156
= 243 10916
imp 10917 89
all 10918
imp 10919 89
* 1 10916
+ 10921 51
= 112 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 10920 10927
imp 10928 89
* 281 127
s 10930
= 280 10931
imp 10932 89
all 10933
imp 10934 89
* 1 10931
+ 10936 278
= 446 10937
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10935 10942
imp 10943 89
imp 822 10944
imp 948 10945
all 10946
all 10947
imp 10948 10845
imp 10949 89
imp 10950 89
imp 10929 10951
imp 10952 89
spec 10912 5 2903
mp 10929 2903 2903
= 7 462
imp 10956 89
all 10957
imp 10958 89
* 1 462
+ 10960 5
= 590 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10959 10966
imp 10967 89
+ 10291 1
s 380
* 10970 446
s 10971
= 10969 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 10290
= 590 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
imp 10968 10985
imp 3677 10986
* 281 590
s 10988
= 280 10989
imp 10990 89
all 10991
imp 10992 89
* 1 10989
+ 10994 278
= 597 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10993 11000
imp 11001 89
imp 606 11002
imp 10638 11003
all 11004
spec 11005 5 2903
spec 10987 1 11006
= 2603 1022
imp 11008 89
all 11009
imp 11010 89
imp 3004 3231
imp 3646 11012
spec 4453 590 4454
spec 11013 848 11014
mp 948 11015 2903
spec 102 590 2903
mp 11011 11016 11017
mp 10453 11007 11018
mp 822 11019 2903
intro 11020
intro 11021
gen 11022
gen 11023
mp 10948 2903 11024
mp 10844 11025 2903
intro 11026
mp 10950 10955 11027
intro 11028
mp 10953 10954 11029
intro 11030
mp 10914 10915 11031
intro 11032
mp 9315 2903 11033
+ 953 1
* 1612 17
s 11036
= 11035 11037
imp 11038 89
all 11039
imp 11040 89
* 1 11037
+ 11042 952
= 112 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 11041 11048
imp 11049 89
= 637 11037
imp 11051 89
all 11052
imp 11053 89
+ 11042 127
= 112 11055
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 11054 11060
imp 11061 89
* 2097 112
s 11063
= 1046 11064
imp 11065 89
all 11066
imp 11067 89
* 1 11064
+ 11069 446
= 127 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11068 11075
imp 11076 89
= 7 11064
imp 11078 89
all 11079
imp 11080 89
+ 11069 5
= 127 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11081 11087
imp 11088 89
imp 11089 9435
imp 11077 11090
* 2331 127
s 11092
= 169 11093
imp 11094 89
all 11095
imp 11096 89
* 1 11093
+ 11098 17
= 446 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11097 11104
imp 11105 89
= 7 11093
imp 11107 89
all 11108
imp 11109 89
+ 11098 5
= 446 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11110 11116
imp 11117 89
imp 11118 104
imp 11106 11119
all 11120
= 169 462
imp 11122 89
all 11123
imp 11124 89
+ 10960 17
= 590 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11125 11131
imp 11132 89
imp 10968 104
imp 11133 11134
all 11135
all 11136
= 597 540
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 538 11142
imp 11143 89
= 597 692
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 691 11149
imp 11150 89
imp 11151 104
imp 11144 11152
all 11153
all 11154
all 11155
spec 705 17 2903
spec 11156 5 11157
spec 11137 636 11158
spec 11121 112 11159
spec 11091 646 11160
mp 11062 11161 2903
= 1046 638
imp 11163 89
all 11164
imp 11165 89
= 2201 848
imp 11167 89
all 11168
imp 11169 89
s 6132
= 7 11171
imp 11172 89
all 11173
imp 11174 89
* 1 11171
+ 11176 5
= 127 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11175 11182
imp 11183 89
+ 1121 1
= 11185 11064
imp 11186 89
all 11187
imp 11188 89
+ 11069 1120
= 127 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11189 11195
imp 11196 89
imp 11184 11197
imp 11170 11198
imp 10453 10945
all 11200
spec 11201 127 2903
spec 11199 1 11202
spec 92 636 2903
mp 11166 11203 11204
mp 10844 11205 2903
mp 11050 11162 11206
mp 10824 11034 11207
intro 11208
mp 10827 10868 11209
intro 11210
mp 10867 2903 11211
intro 11212
gen 11213
mp 10846 10860 11214
intro 11215
dne 11216
intro 11217
mp 932 2903 2903
intro 11219
intro 11220
mp 934 2903 11221
intro 11222
dne 11223
mp 932 11218 11224
intro 11225
mp 855 2903 2903
intro 11227
intro 11228
mp 934 2903 11229
intro 11230
dne 11231
mp 855 11226 11232
intro 11233
mp 935 2903 2903
intro 11235
intro 11236
mp 937 2903 11237
intro 11238
dne 11239
mp 935 11234 11240
intro 11241
mp 258 2903 2903
intro 11243
intro 11244
mp 937 2903 11245
intro 11246
dne 11247
mp 258 11242 11248
intro 11249
mp 938 11250 2903
mp 10830 2903 11251
intro 11252
gen 11253
mp 940 2903 11254
intro 11255
dne 11256
mp 10823 2903 11257
intro 11258
gen 11259
mp 943 2903 11260
intro 11261
dne 11262
intro 11263
gen 11264
gen 11265
mp 989 10822 11266
intro 11267
= 5 51
= 17 51
= 637 10916
imp 11271 89
all 11272
imp 11273 89
+ 10921 127
= 112 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11274 11280
imp 11281 89
= 7 10916
imp 11283 89
all 11284
imp 11285 89
+ 10921 5
= 112 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 11286 11292
imp 11293 89
imp 11294 3404
imp 11282 11295
s 6159
= 169 11297
imp 11298 89
all 11299
imp 11300 89
* 1 11297
+ 11302 17
= 127 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11301 11308
imp 11309 89
= 7 11297
imp 11311 89
all 11312
imp 11313 89
+ 11302 5
= 127 11315
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 11314 11320
imp 11321 89
imp 11322 104
imp 11310 11323
all 11324
= 590 540
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 538 11330
imp 11331 89
= 590 692
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 691 11337
imp 11338 89
imp 11339 104
imp 11332 11340
all 11341
all 11342
all 11343
spec 705 5 2903
spec 11344 1 11345
spec 703 0 11346
spec 11325 17 11347
spec 11296 51 11348
mp 905 11349 2903
mp 258 11350 2903
intro 11351
mp 905 2903 2903
intro 11353
intro 11354
mp 907 2903 11355
intro 11356
dne 11357
mp 905 11352 11358
intro 11359
mp 300 2903 2903
intro 11361
intro 11362
mp 907 2903 11363
intro 11364
dne 11365
mp 300 11360 11366
intro 11367
mp 908 2903 2903
intro 11369
intro 11370
mp 910 2903 11371
intro 11372
dne 11373
mp 908 11368 11374
intro 11375
mp 910 2903 11245
intro 11377
dne 11378
mp 258 11376 11379
intro 11380
mp 911 11381 2903
mp 11270 2903 11382
intro 11383
gen 11384
mp 913 2903 11385
intro 11386
dne 11387
mp 11269 2903 11388
intro 11389
gen 11390
mp 916 2903 11391
intro 11392
dne 11393
intro 11394
gen 11395
mp 920 11268 11396
intro 11397
imp 944 89
all 11399
imp 11400 89
imp 892 11401
all 11402
imp 917 89
all 11404
imp 11405 89
ind 892
spec 11404 51 2903
mp 312 11408 2903
intro 11409
mp 11406 11407 11410
imp 10507 89
all 11412
imp 11413 89
spec 11412 58 2903
* 638 112
s 11416
+ 11417 1
= 11418 10458
imp 11419 89
all 11420
imp 11421 89
+ 10463 11416
= 17 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11422 11428
imp 11429 89
imp 11430 89
imp 10456 11431
imp 11432 89
imp 11433 89
imp 258 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 978 11442
spec 888 5 2903
spec 11443 1 11444
mp 847 11445 2903
mp 886 11415 11446
intro 11447
mp 11414 2903 11448
intro 11449
gen 11450
mp 891 2903 11451
intro 11452
dne 11453
intro 11454
gen 11455
mp 11403 11411 11456
mp 893 11398 11457
intro 11458
* 638 127
s 11460
+ 11461 1
= 11462 10458
imp 11463 89
all 11464
imp 11465 89
+ 10463 11460
= 17 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11466 11472
imp 11473 89
imp 11474 89
imp 10456 11475
imp 11476 89
imp 11477 89
imp 258 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
* 848 446
s 11487
+ 11488 1
= 11489 10568
imp 11490 89
all 11491
imp 11492 89
+ 10573 11487
= 17 11494
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
imp 11493 11499
imp 11500 89
imp 11501 89
imp 10566 11502
imp 11503 89
imp 11504 89
imp 258 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
= 7 459
imp 11514 89
all 11515
imp 11516 89
* 1 459
+ 11518 5
= 590 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11517 11524
imp 11525 89
imp 11526 277
imp 10563 11527
all 11528
all 11529
imp 11530 89
imp 11501 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 606 277
imp 10638 11539
all 11540
all 11541
imp 11542 89
imp 10656 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
* 380 17
= 798 767
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 764 11557
imp 11558 89
imp 11559 277
imp 758 11560
all 11561
all 11562
imp 11563 89
imp 754 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
all 11572
all 11573
spec 790 5 2903
spec 11574 1 11575
spec 788 380 11576
spec 11551 11552 11577
* 1022 590
s 11579
+ 11580 1
= 11581 10643
imp 11582 89
all 11583
imp 11584 89
+ 10648 11579
= 17 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
imp 11593 89
imp 10641 11594
imp 11595 89
imp 11596 89
imp 258 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
* 1222 597
s 11606
+ 11607 1
= 11608 4919
imp 11609 89
all 11610
imp 11611 89
+ 4924 11606
= 17 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11612 11618
imp 11619 89
imp 11620 89
imp 4914 11621
imp 11622 89
imp 11623 89
imp 258 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
= 112 251
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 249 11637
imp 11638 89
= 446 289
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 287 11644
imp 11645 89
imp 10853 11646
imp 10638 11647
all 11648
all 11649
= 112 11586
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11585 11655
imp 11656 89
imp 11657 89
imp 11650 11658
imp 11659 89
imp 11660 89
imp 11639 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
spec 11630 5 2903
spec 11664 1 2903
= 243 11297
imp 11669 89
all 11670
imp 11671 89
+ 11302 51
= 127 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 11672 11678
imp 11679 89
= 313 848
imp 11681 89
all 11682
imp 11683 89
= 313 1022
imp 11685 89
all 11686
imp 11687 89
* 51 127
s 11689
= 7 11690
imp 11691 89
all 11692
imp 11693 89
* 1 11690
+ 11695 5
= 446 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11694 11701
imp 11702 89
imp 11703 11294
imp 11688 11704
spec 11529 0 2903
spec 11705 51 11706
spec 317 446 2903
mp 11684 11707 11708
mp 11680 11709 2903
mp 258 2903 11710
= 5 597
imp 11712 89
* 281 446
s 11714
= 280 11715
imp 11716 89
all 11717
imp 11718 89
* 1 11715
+ 11720 278
= 590 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11719 11726
imp 11727 89
+ 281 1
= 11729 1222
imp 11730 89
all 11731
imp 11732 89
+ 10970 1
= 11734 1187
imp 11735 89
all 11736
imp 11737 89
* 10970 590
s 11739
= 7 11740
imp 11741 89
all 11742
imp 11743 89
* 1 11740
+ 11745 5
= 597 11746
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 11744 11751
imp 11752 89
* 10970 127
s 11754
= 7 11755
imp 11756 89
all 11757
imp 11758 89
* 1 11755
+ 11760 5
= 446 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11759 11766
imp 11767 89
imp 11753 11768
imp 11738 11769
imp 774 11526
imp 4911 11771
all 11772
spec 11773 6 2903
spec 11770 58 11774
= 11734 6
imp 11776 89
all 11777
imp 11778 89
imp 3231 11779
spec 175 6 2903
spec 11780 597 11781
mp 1116 11782 2903
mp 11733 11775 11783
= 740 798
imp 11785 89
all 11786
imp 11787 89
* 380 590
s 11789
= 7 11790
imp 11791 89
all 11792
imp 11793 89
* 1 11790
+ 11795 5
= 597 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11794 11801
imp 11802 89
= 10969 11740
imp 11804 89
all 11805
imp 11806 89
+ 11745 10290
= 597 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11807 11813
imp 11814 89
imp 11803 11815
imp 11788 11816
* 281 597
s 11818
= 280 11819
imp 11820 89
all 11821
imp 11822 89
* 1 11819
+ 11824 278
= 765 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 11823 11830
imp 11831 89
imp 774 11832
imp 1218 11833
all 11834
spec 11835 5 2903
spec 11817 1 11836
mp 1116 11837 2903
all 11773
imp 1861 808
all 11840
all 11841
= 740 1187
imp 11843 89
all 11844
imp 11845 89
imp 699 11803
imp 11846 11847
imp 11842 11848
* 168 798
s 11850
= 7 11851
imp 11852 89
all 11853
imp 11854 89
* 1 11851
+ 11856 5
= 1036 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11855 11862
imp 11863 89
imp 11864 774
imp 1556 11865
all 11866
all 11867
imp 11526 774
imp 4911 11869
imp 11868 11870
all 11871
* 168 1036
s 11873
= 7 11874
imp 11875 89
all 11876
imp 11877 89
* 1 11874
+ 11879 5
= 1179 11880
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 11878 11885
imp 11886 89
imp 11887 807
imp 589 11888
all 11889
all 11890
imp 606 807
imp 815 11892
imp 11891 11893
all 11894
all 11895
* 168 1179
s 11897
= 7 11898
imp 11899 89
all 11900
imp 11901 89
* 1 11898
+ 11903 5
= 1084 11904
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11902 11909
imp 11910 89
= 1036 599
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 596 11916
imp 11917 89
imp 11911 11918
imp 589 11919
all 11920
all 11921
= 765 718
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 716 11927
imp 11928 89
imp 11929 11864
imp 815 11930
imp 11922 11931
all 11932
all 11933
all 11934
* 168 1084
s 11936
= 7 11937
imp 11938 89
all 11939
imp 11940 89
* 1 11937
+ 11942 5
= 1047 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11941 11948
imp 11949 89
imp 11950 606
imp 589 11951
all 11952
all 11953
imp 822 11887
imp 815 11955
imp 11954 11956
all 11957
all 11958
all 11959
all 11960
= 1076 800
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 797 11966
imp 11967 89
imp 11968 606
imp 589 11969
all 11970
all 11971
= 1084 599
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 596 11977
imp 11978 89
imp 822 11979
imp 815 11980
imp 11972 11981
all 11982
all 11983
all 11984
all 11985
all 11986
spec 831 446 2903
spec 11987 127 11988
spec 11961 112 11989
spec 11935 17 11990
spec 11896 1022 11991
spec 11872 5 11992
spec 11849 1 11993
mp 11839 11994 2903
mp 10563 11995 2903
mp 277 11996 2903
mp 11526 11838 11997
mp 11728 11784 11998
intro 11999
= 25 765
imp 12001 89
all 12002
imp 12003 89
imp 3171 89
imp 12005 3231
imp 121 12006
spec 210 5 2903
spec 12007 597 12008
= 740 6
imp 12010 89
all 12011
imp 12012 89
imp 12013 121
spec 349 5 2903
spec 12014 597 12015
mp 10563 12016 2903
mp 12004 12009 12017
mp 11713 12018 2903
mp 1116 12000 12019
mp 296 2903 12020
intro 12021
* 6 17
s 12023
+ 12024 1
s 6
* 12026 127
s 12027
= 12025 12028
imp 12029 89
all 12030
imp 12031 89
* 1 12028
+ 12033 12023
= 446 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 12032 12039
imp 12040 89
subst 3949 5 597 2903 4219
+ 1189 1
* 1865 127
s 12044
= 12043 12045
imp 12046 89
all 12047
imp 12048 89
* 1 12045
+ 12050 1188
= 446 12051
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
imp 12049 12056
imp 12057 89
= 7 4916
imp 12059 89
all 12060
imp 12061 89
* 1 4916
+ 12063 5
= 127 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 12062 12069
imp 12070 89
= 1023 4916
imp 12072 89
all 12073
imp 12074 89
+ 12063 597
= 127 12076
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
imp 12075 12081
imp 12082 89
= 2597 4946
imp 12084 89
all 12085
imp 12086 89
* 1 4946
+ 12088 765
= 446 12089
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
imp 12087 12094
imp 12095 89
= 7 4946
imp 12097 89
all 12098
imp 12099 89
+ 12088 5
= 446 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12100 12106
imp 12107 89
imp 12108 10099
imp 12096 12109
= 169 4973
imp 12111 89
all 12112
imp 12113 89
* 1 4973
+ 12115 17
= 590 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 12114 12121
imp 12122 89
= 7 4973
imp 12124 89
all 12125
imp 12126 89
+ 12115 5
= 590 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12127 12133
imp 12134 89
imp 12135 104
imp 12123 12136
all 12137
= 169 11790
imp 12139 89
all 12140
imp 12141 89
+ 11795 17
= 597 12143
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 12142 12148
imp 12149 89
imp 11803 104
imp 12150 12151
all 12152
all 12153
= 765 540
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 538 12159
imp 12160 89
= 765 692
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 691 12166
imp 12167 89
imp 12168 104
imp 12161 12169
all 12170
all 12171
all 12172
spec 705 112 2903
spec 12173 17 12174
spec 12154 597 12175
spec 12138 590 12176
spec 12110 1 12177
* 1222 446
s 12179
= 1023 12180
imp 12181 89
all 12182
imp 12183 89
* 1 12180
+ 12185 597
= 590 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12184 12191
imp 12192 89
= 2597 1222
imp 12194 89
all 12195
imp 12196 89
= 2800 1187
imp 12198 89
all 12199
imp 12200 89
* 1187 590
s 12202
= 7 12203
imp 12204 89
all 12205
imp 12206 89
* 1 12203
+ 12208 5
= 597 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12207 12214
imp 12215 89
imp 12216 12108
imp 12201 12217
spec 11773 597 2903
spec 12218 590 12219
spec 92 1022 2903
mp 12197 12220 12221
mp 12193 12222 2903
mp 12083 12178 12223
= 169 503
imp 12225 89
all 12226
imp 12227 89
* 1 503
+ 12229 17
= 446 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12228 12235
imp 12236 89
subst 12237 5 597 2903 2903
mp 12071 12224 12238
subst 12058 590 1 12239 2903
subst 12041 597 5 12042 12240
mp 296 2903 12241
intro 12242
mp 11713 12022 12243
intro 12244
dne 12245
intro 12246
intro 12247
gen 12248
gen 12249
mp 10566 2903 12250
mp 11501 12251 2903
intro 12252
mp 11504 11711 12253
intro 12254
mp 11507 11668 12255
intro 12256
mp 11666 11667 12257
intro 12258
intro 12259
mp 11530 2903 2903
intro 12261
intro 12262
mp 11532 2903 12263
intro 12264
dne 12265
mp 11530 12260 12266
intro 12267
mp 11501 2903 2903
intro 12269
intro 12270
mp 11532 2903 12271
intro 12272
dne 12273
mp 11501 12268 12274
intro 12275
mp 11533 12276 2903
mp 11632 2903 12277
intro 12278
gen 12279
mp 11535 2903 12280
intro 12281
dne 12282
mp 11605 2903 12283
intro 12284
gen 12285
mp 11538 11578 12286
intro 12287
dne 12288
intro 12289
mp 754 2903 2903
intro 12291
intro 12292
mp 837 2903 12293
intro 12294
dne 12295
mp 754 12290 12296
intro 12297
mp 835 2903 2903
intro 12299
intro 12300
mp 837 2903 12301
intro 12302
dne 12303
mp 835 12298 12304
intro 12305
mp 838 2903 2903
intro 12307
intro 12308
mp 840 2903 12309
intro 12310
dne 12311
mp 838 12306 12312
intro 12313
mp 840 2903 11245
intro 12315
dne 12316
mp 258 12314 12317
intro 12318
mp 841 12319 2903
mp 11513 2903 12320
intro 12321
gen 12322
mp 843 2903 12323
intro 12324
dne 12325
mp 11486 2903 12326
intro 12327
gen 12328
mp 846 2903 12329
intro 12330
dne 12331
intro 12332
gen 12333
gen 12334
mp 889 11459 12335
intro 12336
* 380 597
s 12338
= 7 12339
imp 12340 89
all 12341
imp 12342 89
* 1 12339
+ 12344 5
= 765 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 12343 12350
imp 12351 89
imp 12352 89
all 12353
imp 807 89
all 12355
imp 12356 89
= 1036 270
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 268 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
all 12367
spec 417 590 2903
spec 12368 446 12369
spec 12357 5 12370
= 169 12339
imp 12372 89
all 12373
imp 12374 89
+ 12344 17
= 765 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12375 12381
imp 12382 89
* 636 765
s 12384
= 7 12385
imp 12386 89
all 12387
imp 12388 89
* 1 12385
+ 12390 5
= 798 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12389 12396
imp 12397 89
* 636 590
s 12399
= 169 12400
imp 12401 89
all 12402
imp 12403 89
* 1 12400
+ 12405 17
= 597 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
= 7 12400
imp 12414 89
all 12415
imp 12416 89
+ 12405 5
= 597 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12417 12423
imp 12424 89
imp 12425 104
imp 12413 12426
* 638 597
s 12428
= 169 12429
imp 12430 89
all 12431
imp 12432 89
* 1 12429
+ 12434 17
= 765 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12433 12440
imp 12441 89
= 7 12429
imp 12443 89
all 12444
imp 12445 89
+ 12434 5
= 765 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 12446 12452
imp 12453 89
imp 12454 104
imp 12442 12455
all 12456
* 380 765
s 12458
= 169 12459
imp 12460 89
all 12461
imp 12462 89
* 1 12459
+ 12464 17
= 798 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12463 12470
imp 12471 89
= 7 12459
imp 12473 89
all 12474
imp 12475 89
+ 12464 5
= 798 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 104
imp 12472 12485
all 12486
all 12487
= 1036 540
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 538 12493
imp 12494 89
= 1036 692
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 691 12500
imp 12501 89
imp 12502 104
imp 12495 12503
all 12504
all 12505
all 12506
spec 705 446 2903
spec 12507 127 12508
spec 12488 17 12509
spec 12457 1 12510
spec 12427 5 12511
imp 12398 12425
imp 1550 12513
imp 758 11865
all 12515
spec 12516 17 2903
spec 12514 1 12517
mp 1855 12518 2903
mp 12352 12519 2903
mp 10968 12512 12520
mp 11133 12521 2903
subst 12398 1 5 12522 2903
mp 12383 2903 12523
intro 12524
gen 12525
mp 12354 12371 12526
intro 12527
dne 12528
intro 12529
intro 12530
intro 12531
gen 12532
gen 12533
gen 12534
gen 12535
gen 12536
gen 12537
gen 12538
mp 832 12337 12539
intro 12540
imp 445 365
imp 326 12542
all 12543
+ 446 17
+ 12545 1
= 12546 5
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12544 12551
imp 12552 89
imp 12553 89
imp 326 12554
imp 12555 89
imp 12556 89
all 12557
+ 1312 1
= 12559 5
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 368 12564
imp 12565 89
imp 12566 89
imp 326 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
spec 378 113 2903
spec 12572 5 12573
imp 807 277
imp 948 12575
all 12576
all 12577
imp 12578 89
imp 1004 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 774 725
imp 758 12588
all 12589
all 12590
imp 12591 89
all 12592
imp 3305 365
imp 326 12594
all 12595
= 1030 5
imp 12597 89
all 12598
imp 12599 89
imp 807 725
imp 948 12601
all 12602
all 12603
imp 12604 89
all 12605
imp 12606 89
imp 12600 12607
imp 12596 12608
imp 326 12609
imp 11864 725
imp 589 12611
all 12612
all 12613
imp 12614 89
all 12615
imp 12616 89
imp 9168 12617
imp 368 12618
imp 326 12619
all 12620
= 1179 599
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 596 12626
imp 12627 89
imp 12628 725
imp 589 12629
all 12630
all 12631
imp 12632 89
all 12633
imp 12634 89
imp 3004 12635
imp 368 12636
imp 326 12637
all 12638
all 12639
spec 738 127 2903
spec 12640 112 12641
spec 12621 17 12642
spec 12610 1 12643
mp 326 12644 2903
mp 12544 12645 2903
= 2208 12545
imp 12647 89
all 12648
imp 12649 89
= 1030 1312
imp 12651 89
all 12652
imp 12653 89
imp 12563 12600
imp 12654 12655
= 2603 17
imp 12657 89
all 12658
imp 12659 89
imp 108 9168
imp 12660 12661
all 12662
spec 125 127 2903
spec 12663 6306 12664
spec 12656 1 12665
= 6306 6306
spec 12648 5 2903
refl 6306
law 12669
mp 12667 12668 12670
intro 12671
mp 12650 12666 12672
mp 12550 12673 2903
mp 3300 12646 12674
imp 11864 277
imp 1116 12676
all 12677
all 12678
imp 12679 89
imp 4525 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
= 637 11417
imp 12689 89
all 12690
imp 12691 89
* 1 11417
+ 12693 127
= 5 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 12692 12699
imp 12700 89
= 127 11519
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 11517 12706
imp 12707 89
= 112 11519
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 11517 12713
imp 12714 89
imp 12708 12715
imp 948 12716
all 12717
all 12718
imp 12719 89
imp 12701 12720
imp 12721 89
imp 12722 89
all 12723
imp 3305 494
imp 326 12725
all 12726
= 8 590
imp 12728 89
all 12729
imp 12730 89
imp 12731 575
imp 326 12732
all 12733
* 848 127
s 12735
= 169 12736
imp 12737 89
all 12738
imp 12739 89
* 1 12736
+ 12741 17
= 5 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12740 12747
imp 12748 89
= 446 599
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 596 12754
imp 12755 89
imp 12756 613
imp 1116 12757
all 12758
all 12759
imp 12760 89
imp 12749 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 361 12766
imp 12734 12767
imp 571 12768
imp 361 450
imp 326 12770
all 12771
= 5 11126
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 11125 12777
imp 12778 89
= 590 767
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 764 12784
imp 12785 89
= 112 767
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 764 12791
imp 12792 89
imp 12786 12793
imp 589 12794
all 12795
all 12796
imp 12797 89
imp 12779 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 445 12803
imp 12772 12804
imp 441 12805
all 12806
spec 629 1 2903
spec 628 5 12808
spec 12807 112 12809
spec 12769 17 12810
mp 322 12811 2903
mp 12727 12812 2903
= 12559 17
imp 12814 89
all 12815
imp 12816 89
= 113 1312
imp 12818 89
all 12819
imp 12820 89
= 128 3810
imp 12822 89
all 12823
imp 12824 89
+ 3810 1
= 12826 5
imp 12827 89
all 12828
imp 12829 89
imp 12830 710
imp 12825 12831
= 2208 17
imp 12833 89
all 12834
imp 12835 89
imp 108 3300
imp 12836 12837
all 12838
spec 125 17 2903
spec 12839 12545 12840
spec 12832 5 12841
+ 17 446
= 12843 12545
spec 12819 446 2903
= 113 3280
spec 15 17 2903
spec 12846 446 12847
mp 12844 12845 12848
intro 12849
mp 12821 12842 12850
mp 12817 12851 2903
mp 117 12813 12852
= 2201 1706
imp 12854 89
all 12855
imp 12856 89
+ 1711 590
= 17 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 12857 12863
imp 12864 89
imp 11887 277
imp 1701 12866
all 12867
all 12868
imp 12869 89
imp 12865 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
spec 12876 1 2903
imp 807 12715
imp 948 12880
all 12881
all 12882
imp 12883 89
imp 12701 12884
imp 12885 89
spec 12683 17 2903
mp 12701 2903 2903
= 446 11796
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 11794 12893
imp 12894 89
= 127 11796
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 11794 12900
imp 12901 89
imp 12895 12902
imp 3646 12903
= 446 767
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 764 12909
imp 12910 89
imp 12786 12911
imp 1701 12912
all 12913
spec 12914 5 2903
spec 12904 1 12915
mp 948 12916 2903
* 380 798
s 12918
= 7 12919
imp 12920 89
all 12921
imp 12922 89
* 1 12919
+ 12924 5
= 1036 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12923 12930
imp 12931 89
imp 12932 12895
imp 3646 12933
imp 11887 12786
imp 1701 12935
all 12936
spec 12937 5 2903
spec 12934 1 12938
mp 948 12939 2903
mp 807 12940 2903
mp 12708 12917 12941
intro 12942
intro 12943
gen 12944
gen 12945
mp 12883 12888 12946
intro 12947
mp 12886 12887 12948
intro 12949
mp 12685 12879 12950
intro 12951
intro 12952
mp 12719 2903 2903
intro 12954
intro 12955
mp 12721 2903 12956
intro 12957
dne 12958
mp 12719 12953 12959
intro 12960
intro 12888
intro 12962
mp 12721 2903 12963
intro 12964
dne 12965
mp 12701 12961 12966
intro 12967
mp 12722 12968 2903
mp 12878 2903 12969
intro 12970
gen 12971
mp 12724 12853 12972
intro 12973
dne 12974
mp 12688 2903 12975
intro 12976
gen 12977
mp 12593 12675 12978
intro 12979
dne 12980
intro 12981
mp 12550 2903 2903
intro 12983
intro 12984
mp 12552 2903 12985
intro 12986
dne 12987
mp 12550 12982 12988
intro 12989
mp 12544 2903 2903
intro 12991
intro 12992
mp 12552 2903 12993
intro 12994
dne 12995
mp 12544 12990 12996
intro 12997
mp 12553 2903 2903
intro 12999
intro 13000
mp 12555 2903 13001
intro 13002
dne 13003
mp 12553 12998 13004
intro 13005
mp 326 2903 2903
intro 13007
intro 13008
mp 12555 2903 13009
intro 13010
dne 13011
mp 326 13006 13012
intro 13013
mp 12556 13014 2903
mp 12587 2903 13015
intro 13016
gen 13017
mp 12558 12574 13018
intro 13019
dne 13020
gen 13021
gen 13022
gen 13023
gen 13024
mp 791 12541 13025
intro 13026
= 169 127
imp 13028 89
all 13029
imp 13030 89
imp 774 12715
imp 13031 13032
all 13033
all 13034
imp 13035 89
all 13036
imp 13037 89
imp 361 13038
all 13039
spec 13039 5 2903
spec 92 5 2903
mp 4475 13041 13042
intro 13043
= 169 636
imp 13045 89
all 13046
imp 13047 89
imp 13048 13032
all 13049
all 13050
imp 13051 89
all 13052
imp 13053 89
imp 501 13054
imp 13039 13055
all 13056
= 2 17
imp 13058 89
all 13059
imp 13060 89
imp 262 726
all 13062
all 13063
imp 13064 89
all 13065
imp 13066 89
imp 13061 13067
ind 13039
= 0 270
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 268 13074
imp 13075 89
imp 11526 13076
imp 262 13077
all 13078
all 13079
spec 13065 0 2903
= 740 0
imp 13082 89
all 13083
imp 13084 89
imp 97 3231
imp 13085 13086
spec 4453 0 4454
spec 13087 5 13088
mp 262 13089 2903
spec 97 5 2903
mp 13061 13090 13091
mp 4443 4444 13092
intro 13093
dne 13094
intro 13095
intro 13096
gen 13097
gen 13098
mp 13080 13081 13099
intro 13100
intro 13101
mp 13068 13069 13102
mp 361 2903 2903
= 169 638
imp 13105 89
all 13106
imp 13107 89
imp 807 613
imp 13108 13109
all 13110
all 13111
imp 13112 89
all 13113
imp 13114 89
imp 11803 89
all 13116
imp 774 89
all 13118
imp 13119 89
= 798 270
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 268 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
all 13130
spec 417 446 2903
spec 13131 127 13132
spec 13120 5 13133
imp 11864 12793
imp 852 13135
all 13136
all 13137
imp 13138 89
all 13139
imp 13140 89
* 636 446
s 13142
= 169 13143
imp 13144 89
all 13145
imp 13146 89
* 1 13143
+ 13148 17
= 5 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13147 13154
imp 13155 89
imp 12911 12793
imp 758 13157
all 13158
all 13159
imp 13160 89
imp 13156 13161
imp 13162 89
imp 13163 89
all 13164
= 313 446
imp 13166 89
all 13167
imp 13168 89
= 59 590
imp 13170 89
all 13171
imp 13172 89
imp 3305 13173
imp 326 13174
all 13175
* 638 590
s 13177
= 169 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 17
= 5 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
= 590 800
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 797 13196
imp 13197 89
= 112 800
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 797 13203
imp 13204 89
imp 13198 13205
imp 948 13206
all 13207
all 13208
imp 13209 89
imp 13191 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 3305 13215
imp 13176 13216
imp 13169 13217
= 313 590
imp 13219 89
all 13220
imp 13221 89
= 59 597
imp 13223 89
all 13224
imp 13225 89
imp 361 13226
imp 326 13227
all 13228
= 5 12376
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 12375 13234
imp 13235 89
= 597 11857
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 11855 13241
imp 13242 89
= 112 11857
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 11855 13248
imp 13249 89
imp 13243 13250
imp 589 13251
all 13252
all 13253
imp 13254 89
imp 13236 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 12731 13260
imp 13229 13261
imp 13222 13262
all 13263
= 765 599
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 596 13269
imp 13270 89
imp 13271 613
imp 589 13272
all 13273
all 13274
imp 13275 89
imp 585 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 361 13281
imp 578 13282
imp 571 13283
all 13284
all 13285
spec 629 5 2903
spec 13286 112 13287
spec 13264 17 13288
spec 13218 1 13289
mp 441 13290 2903
= 8 597
imp 13292 89
all 13293
imp 13294 89
imp 13295 13173
imp 326 13296
spec 13297 1 2903
mp 326 13298 2903
= 128 590
imp 13300 89
all 13301
imp 13302 89
= 25 446
imp 13304 89
all 13305
imp 13306 89
imp 3300 108
imp 13307 13308
spec 125 1 2903
spec 124 112 13310
spec 13309 446 13311
mp 445 13312 2903
mp 13303 13313 2903
mp 12731 13299 13314
intro 13315
intro 13316
gen 13317
mp 453 13291 13318
= 2603 127
imp 13320 89
all 13321
imp 13322 89
imp 3004 108
imp 12004 13324
spec 124 590 13310
spec 13325 112 13326
* 636 597
s 13328
= 7 13329
imp 13330 89
all 13331
imp 13332 89
* 1 13329
+ 13334 5
= 765 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 13333 13340
imp 13341 89
= 8 765
imp 13343 89
all 13344
imp 13345 89
imp 13342 13346
= 8 798
imp 13348 89
all 13349
imp 13350 89
imp 807 13351
all 13352
= 8 1036
imp 13354 89
all 13355
imp 13356 89
imp 12364 13357
all 13358
all 13359
spec 634 590 2903
spec 13360 446 13361
spec 13353 17 13362
spec 13347 1 13363
mp 11803 13364 2903
mp 13295 13327 13365
mp 13323 13366 2903
mp 445 13319 13367
imp 11887 13205
imp 10453 13369
all 13370
all 13371
imp 13372 89
all 13373
imp 13374 89
spec 13373 1 2903
= 5 446
imp 13377 89
= 740 597
imp 13379 89
all 13380
imp 13381 89
= 590 12477
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 12476 13387
imp 13388 89
= 127 12477
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 12476 13394
imp 13395 89
imp 13389 13396
imp 13382 13397
= 446 11857
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 11855 13403
imp 13404 89
imp 13243 13405
imp 1116 13406
all 13407
spec 13408 5 2903
spec 13398 1 13409
mp 758 13410 2903
* 380 1036
s 13412
= 7 13413
imp 13414 89
all 13415
imp 13416 89
* 1 13413
+ 13418 5
= 1179 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13417 13424
imp 13425 89
imp 13426 13389
imp 13382 13427
imp 11911 13243
imp 1116 13429
all 13430
spec 13431 5 2903
spec 13428 1 13432
mp 758 13433 2903
mp 11864 13434 2903
mp 12911 13411 13435
intro 13436
spec 12007 446 12008
spec 12014 446 12015
mp 852 13439 2903
mp 4232 13438 13440
mp 13378 13441 2903
mp 758 13437 13442
mp 12793 2903 13443
intro 13444
* 6 765
s 13446
= 169 13447
imp 13448 89
all 13449
imp 13450 89
* 1 13447
+ 13452 17
= 127 13453
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 13451 13458
imp 13459 89
subst 3949 5 446 2903 4219
* 848 798
s 13462
= 7 13463
imp 13464 89
all 13465
imp 13466 89
* 1 13463
+ 13468 5
= 1036 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13467 13474
imp 13475 89
* 1022 765
s 13477
= 7 13478
imp 13479 89
all 13480
imp 13481 89
* 1 13478
+ 13483 5
= 127 13484
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 13482 13489
imp 13490 89
= 637 13463
imp 13492 89
all 13493
imp 13494 89
+ 13468 127
= 1036 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13495 13501
imp 13502 89
* 1022 1036
s 13504
= 1046 13505
imp 13506 89
all 13507
imp 13508 89
* 1 13505
+ 13510 446
= 1179 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 13509 13516
imp 13517 89
= 7 13505
imp 13519 89
all 13520
imp 13521 89
+ 13510 5
= 1179 13523
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 13522 13528
imp 13529 89
imp 13530 9435
imp 13518 13531
* 1222 1179
s 13533
= 169 13534
imp 13535 89
all 13536
imp 13537 89
* 1 13534
+ 13539 17
= 1084 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13538 13545
imp 13546 89
= 7 13534
imp 13548 89
all 13549
imp 13550 89
+ 13539 5
= 1084 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13551 13557
imp 13558 89
imp 13559 104
imp 13547 13560
all 13561
* 380 1084
s 13563
= 169 13564
imp 13565 89
all 13566
imp 13567 89
* 1 13564
+ 13569 17
= 1047 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13568 13575
imp 13576 89
= 7 13564
imp 13578 89
all 13579
imp 13580 89
+ 13569 5
= 1047 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13581 13587
imp 13588 89
imp 13589 104
imp 13577 13590
all 13591
all 13592
= 1076 540
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 538 13598
imp 13599 89
= 1076 692
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 691 13605
imp 13606 89
imp 13607 104
imp 13600 13608
all 13609
all 13610
all 13611
spec 705 798 2903
spec 13612 765 13613
spec 13593 446 13614
spec 13562 112 13615
spec 13532 1 13616
mp 13503 13617 2903
mp 13476 13618 2903
subst 13491 112 1 13619 2903
intro 13620
* 6 1036
s 13622
= 169 13623
imp 13624 89
all 13625
imp 13626 89
* 1 13623
+ 13628 17
= 1179 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13627 13634
imp 13635 89
subst 10139 446 5 13461 10200
subst 13636 5 446 13637 2903
mp 13476 13621 13638
subst 13460 446 5 13461 13639
mp 12793 2903 13640
intro 13641
mp 13378 13445 13642
intro 13643
dne 13644
intro 13645
intro 13646
gen 13647
gen 13648
mp 13138 13376 13649
intro 13650
intro 13651
mp 13160 2903 2903
intro 13653
intro 13654
mp 13162 2903 13655
intro 13656
dne 13657
mp 13160 13652 13658
intro 13659
mp 13156 2903 2903
intro 13661
intro 13662
mp 13162 2903 13663
intro 13664
dne 13665
mp 13156 13660 13666
intro 13667
mp 13163 13668 2903
mp 13375 2903 13669
intro 13670
gen 13671
mp 13165 13368 13672
intro 13673
dne 13674
mp 13141 2903 13675
intro 13676
gen 13677
mp 13117 13134 13678
intro 13679
dne 13680
mp 13115 2903 13681
intro 13682
gen 13683
mp 13037 13104 13684
intro 13685
dne 13686
intro 13687
= 25 168
imp 13689 89
all 13690
imp 13691 89
imp 186 108
imp 13692 13693
spec 124 193 13310
spec 13694 17 13695
spec 102 1 2903
mp 102 13696 13697
mp 501 13698 2903
mp 361 13688 13699
intro 13700
intro 13701
gen 13702
mp 13057 13103 13703
mp 13040 13044 13704
intro 13705
intro 13706
intro 13707
gen 13708
gen 13709
gen 13710
gen 13711
mp 739 13027 13712
intro 13713
+ 548 5
= 13715 446
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 691 13720
imp 13721 89
+ 548 17
= 13723 446
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 538 13728
imp 13729 89
= 740 13143
imp 13731 89
all 13732
imp 13733 89
* 13143 1
+ 13735 112
= 13736 590
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13734 13741
imp 13742 89
= 7 13143
imp 13744 89
all 13745
imp 13746 89
+ 13735 5
= 13748 590
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13747 13753
imp 13754 89
imp 13755 3171
imp 13743 13756
* 13178 1
+ 13758 17
= 13759 597
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13182 13764
imp 13765 89
= 7 13178
imp 13767 89
all 13768
imp 13769 89
+ 13758 5
= 13771 597
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13770 13776
imp 13777 89
imp 13778 104
imp 13766 13779
all 13780
= 662 765
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 661 13786
imp 13787 89
= 386 765
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 384 13793
imp 13794 89
imp 13795 104
imp 13788 13796
all 13797
all 13798
spec 681 127 2903
spec 13799 263 13800
spec 13781 5 13801
spec 13757 1 13802
+ 13148 5
= 590 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13747 13809
imp 13810 89
imp 13811 13755
* 592 1
+ 13813 5
= 13814 597
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 596 13819
imp 13820 89
imp 606 13821
all 13822
= 765 270
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 268 13828
imp 13829 89
= 400 765
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 268 13835
imp 13836 89
imp 13830 13837
all 13838
all 13839
spec 686 127 2903
spec 13840 112 13841
spec 13823 17 13842
spec 13812 5 13843
mp 547 13844 2903
mp 13730 13803 13845
spec 13812 1 13843
mp 699 13847 2903
mp 13722 13846 13848
intro 13849
intro 13850
gen 13851
gen 13852
gen 13853
gen 13854
gen 13855
mp 706 13714 13856
intro 13857
mp 268 2903 2903
intro 13859
intro 13860
mp 276 2903 13861
intro 13862
dne 13863
mp 268 2903 13864
mp 274 2903 2903
intro 13866
intro 13867
mp 276 2903 13868
intro 13869
dne 13870
spec 13725 1 2903
* 506 5
+ 13873 17
= 13874 1
subst 10204 127 270 2903 10342
= 13874 42
= 548 539
spec 66 264 2903
spec 13878 1 13879
refl 400
law 13881
subst 13877 399 269 13880 13882
subst 13875 270 127 13876 13883
mp 401 13872 13884
intro 13885
mp 13727 2903 13886
intro 13887
gen 13888
mp 273 13871 13889
intro 13890
dne 13891
mp 404 13865 13892
intro 13893
intro 13894
gen 13895
gen 13896
gen 13897
gen 13898
mp 687 13858 13899
intro 13900
imp 648 89
all 13902
+ 643 17
= 644 13904
= 2967 3280
imp 13906 9370
spec 10326 17 10327
spec 13907 643 13908
+ 6129 127
= 13910 1
+ 4903 112
+ 6129 112
= 13912 13913
imp 361 3171
imp 121 13915
spec 214 5 2903
spec 13916 1 13917
= 740 638
imp 13919 89
all 13920
imp 13921 89
= 637 848
imp 13923 89
all 13924
imp 13925 89
+ 952 112
= 13927 590
+ 4903 127
= 13929 590
imp 13930 204
imp 13928 13931
imp 13926 13932
= 1046 1022
imp 13934 89
all 13935
imp 13936 89
+ 1120 127
= 13938 597
+ 7022 446
= 13940 597
imp 13941 204
imp 13939 13942
imp 13937 13943
all 13944
= 2201 1222
imp 13946 89
all 13947
imp 13948 89
+ 1705 446
= 13950 765
+ 6389 17
= 13952 765
imp 13953 204
imp 13951 13954
imp 13949 13955
all 13956
all 13957
+ 1223 112
= 13959 798
* 1222 1
+ 13961 17
= 13962 798
imp 13963 204
imp 13960 13964
imp 2740 13965
all 13966
all 13967
all 13968
= 644 1036
= 647 1036
imp 13971 204
imp 13970 13972
imp 642 13973
all 13974
all 13975
all 13976
all 13977
spec 656 446 2903
spec 13978 127 13979
spec 13969 17 13980
spec 13958 112 13981
spec 13945 1 13982
spec 13933 5 13983
mp 13922 13984 2903
mp 648 13985 2903
mp 645 13986 2903
mp 108 13918 13987
= 13910 590
= 13912 590
imp 13990 361
imp 13989 13991
imp 2108 13992
+ 1120 446
= 13994 597
+ 7022 127
= 13996 597
imp 13997 204
imp 13995 13998
imp 2342 13999
all 14000
+ 1705 590
= 14002 765
imp 14003 13954
imp 2509 14004
all 14005
all 14006
spec 13969 112 13980
spec 14007 17 14008
spec 14001 5 14009
spec 13993 1 14010
mp 642 14011 2903
mp 645 14012 2903
mp 648 14013 2903
mp 204 13988 14014
subst 3949 5 1 14015 4219
subst 3325 1 5 14016 3334
refl 13904
law 14018
subst 13914 5 1 14017 14019
= 1 13927
refl 647
law 14022
subst 14021 647 446 2903 14023
subst 10188 647 13904 14020 14024
subst 13911 446 13904 14025 2903
mp 13905 13909 14026
mp 3722 2903 14027
intro 14028
gen 14029
mp 13903 2903 14030
intro 14031
dne 14032
mp 37 2903 14033
intro 14034
gen 14035
mp 665 2903 14036
intro 14037
dne 14038
intro 14039
mp 673 2903 2903
intro 14041
intro 14042
mp 675 2903 14043
intro 14044
dne 14045
mp 673 14040 14046
intro 14047
mp 384 2903 2903
intro 14049
intro 14050
mp 675 2903 14051
intro 14052
dne 14053
mp 384 14048 14054
intro 14055
mp 676 14056 2903
intro 14057
mp 666 2903 2903
intro 14059
intro 14060
mp 668 2903 14061
intro 14062
dne 14063
mp 666 14058 14064
intro 14065
mp 661 2903 2903
intro 14067
intro 14068
mp 668 2903 14069
intro 14070
dne 14071
mp 661 14066 14072
intro 14073
mp 669 14074 2903
intro 14075
intro 14076
gen 14077
gen 14078
gen 14079
gen 14080
mp 682 13901 14081
intro 14082
s 13910
+ 14084 1
= 14085 13910
imp 14086 89
all 14087
imp 14088 89
spec 181 644 2903
+ 13927 1
= 14091 13910
imp 14092 89
all 14093
imp 14094 89
= 14085 13927
imp 14096 89
all 14097
imp 14098 89
+ 6132 446
s 14100
+ 14101 1
+ 6128 127
= 14102 14103
imp 14104 89
all 14105
imp 14106 89
+ 14103 1
= 14108 5
imp 14109 89
all 14110
imp 14111 89
= 14102 5
imp 14113 89
all 14114
imp 14115 89
imp 14112 14116
imp 14107 14117
* 1022 127
+ 14119 590
s 14120
+ 14121 1
= 14122 17
imp 14123 89
all 14124
imp 14125 89
= 14122 5
imp 14127 89
all 14128
imp 14129 89
imp 108 14130
imp 14126 14131
all 14132
s 644
spec 125 14134 2903
spec 14133 647 14135
spec 14118 644 14136
+ 6129 638
+ 14138 1
= 14139 13927
imp 14140 89
all 14141
imp 14142 89
= 14085 14138
imp 14144 89
all 14145
imp 14146 89
+ 6132 848
= 14102 14148
imp 14149 89
all 14150
imp 14151 89
+ 14148 1
= 14153 5
imp 14154 89
all 14155
imp 14156 89
imp 14157 14116
imp 14152 14158
+ 643 636
spec 14133 14160 14135
spec 14159 647 14161
+ 6129 636
+ 14163 1
= 14164 14138
imp 14165 89
all 14166
imp 14167 89
= 14085 14163
imp 14169 89
all 14170
imp 14171 89
+ 6132 638
= 14102 14173
imp 14174 89
all 14175
imp 14176 89
+ 14173 1
= 14178 5
imp 14179 89
all 14180
imp 14181 89
imp 14182 14116
imp 14177 14183
+ 643 380
spec 14133 14185 14135
spec 14184 14160 14186
= 14134 14185
= 14084 1
imp 14189 14116
spec 110 14134 2903
spec 14190 14185 14191
= 1 14163
addS 643 112
law 14194
refl 14185
law 14196
subst 14193 14185 14134 14195 14197
mp 14188 14192 14198
mp 14172 14187 14199
+ 6129 1
= 14201 6129
imp 14202 89
all 14203
imp 14204 89
+ 6132 1
= 14206 6132
imp 14207 89
all 14208
imp 14209 89
+ 6132 5
= 14178 14211
imp 14212 89
all 14213
imp 14214 89
imp 3116 14215
imp 14210 14216
+ 14119 1
= 14218 14119
imp 14219 89
all 14220
imp 14221 89
+ 14119 17
+ 14223 1
+ 14119 5
= 14224 14225
imp 14226 89
all 14227
imp 14228 89
imp 108 14229
imp 14222 14230
all 14231
+ 12179 1
= 14233 112
imp 14234 89
all 14235
imp 14236 89
+ 12179 17
+ 14238 1
= 14239 135
imp 14240 89
all 14241
imp 14242 89
imp 108 14243
imp 14237 14244
all 14245
all 14246
spec 144 643 2903
spec 14247 643 14248
spec 14232 380 14249
spec 14217 636 14250
spec 92 643 2903
mp 14205 14251 14252
mp 642 14253 2903
mp 14168 14200 14254
mp 14147 14162 14255
+ 952 1
= 14257 13927
imp 14258 89
all 14259
imp 14260 89
= 14139 952
imp 14262 89
all 14263
imp 14264 89
= 14153 6128
imp 14266 89
all 14267
imp 14268 89
+ 6128 1
= 14270 5
imp 14271 89
all 14272
imp 14273 89
imp 14274 14157
imp 14269 14275
+ 14119 1022
+ 14277 1
= 14278 17
imp 14279 89
all 14280
imp 14281 89
= 14278 5
imp 14283 89
all 14284
imp 14285 89
imp 108 14286
imp 14282 14287
all 14288
spec 125 14160 2903
spec 14289 646 14290
spec 14276 647 14291
* 638 168
+ 14293 1
= 14294 952
imp 14295 89
all 14296
imp 14297 89
= 14139 14293
imp 14299 89
all 14300
imp 14301 89
* 848 380
= 14153 14303
imp 14304 89
all 14305
imp 14306 89
+ 14303 1
= 14308 5
imp 14309 89
all 14310
imp 14311 89
imp 14312 14157
imp 14307 14313
* 636 6
spec 14289 14315 14290
spec 14314 646 14316
= 14160 14315
= 14138 1
imp 14319 14157
spec 110 14160 2903
spec 14320 14315 14321
= 1 14293
mulS 636 5
law 14324
refl 14315
law 14326
subst 14323 14315 14160 14325 14327
mp 14318 14322 14328
mp 14302 14317 14329
= 14308 1120
imp 14331 89
all 14332
imp 14333 89
imp 3231 14334
imp 11170 14335
= 1023 1022
imp 14337 89
all 14338
imp 14339 89
+ 4906 1
= 14341 1705
imp 14342 89
all 14343
imp 14344 89
imp 108 14345
imp 14340 14346
all 14347
* 1222 17
+ 14349 1
= 14350 148
imp 14351 89
all 14352
imp 14353 89
imp 108 14354
imp 3610 14355
all 14356
all 14357
spec 157 636 2903
spec 14358 636 14359
spec 14348 6 14360
spec 14336 1 14361
mp 11166 14362 11204
mp 186 14363 2903
mp 14298 14330 14364
mp 14265 14292 14365
= 647 647
spec 14259 17 2903
mp 14367 14368 14023
intro 14369
mp 14261 14366 14370
mp 14143 14256 14371
mp 14099 14137 14372
= 647 644
= 13927 1
imp 14375 14112
spec 110 647 2903
spec 14376 644 14377
= 1 13910
refl 644
law 14380
subst 14379 644 446 2903 14381
subst 14375 446 644 14382 2903
mp 14374 14378 14383
mp 14095 14373 14384
mp 14089 14090 14385
intro 14386
imp 204 89
spec 236 1 2903
spec 235 5 14389
mp 14388 14390 2903
mp 186 14387 14391
intro 14392
dne 14393
intro 14394
intro 14395
intro 14396
gen 14397
gen 14398
gen 14399
gen 14400
gen 14401
gen 14402
mp 657 14083 14403
intro 14404
+ 5 269
= 14406 127
spec 13305 269 2903
* 5 506
+ 17 14409
= 14410 1
= 25 42
spec 15 5 2903
spec 14412 269 14413
subst 14411 270 127 13876 14414
mp 14407 14408 14415
intro 14416
mp 13307 2903 14417
intro 14418
gen 14419
mp 273 13871 14420
intro 14421
dne 14422
intro 14423
gen 14424
gen 14425
gen 14426
gen 14427
mp 635 14405 14428
intro 14429
* 6 446
s 14431
* 14432 1
* 13143 17
s 14434
= 14433 14435
imp 14436 89
all 14437
imp 14438 89
imp 4190 14439
all 14440
imp 14441 89
all 14442
imp 204 450
imp 326 14444
all 14445
* 6 590
s 14447
* 14448 1
* 11790 17
s 14450
= 14449 14451
imp 14452 89
all 14453
imp 14454 89
imp 501 14455
all 14456
imp 14457 89
all 14458
imp 14459 89
imp 14446 14460
imp 441 14461
spec 520 17 2903
spec 14462 5 14463
mp 571 14464 2903
mp 578 14465 2903
+ 13148 112
= 5 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 13734 14472
imp 14473 89
imp 774 12793
imp 758 14475
all 14476
all 14477
imp 14478 89
imp 14474 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
s 13873
* 505 446
+ 14486 17
* 14485 14487
+ 446 14488
= 14489 540
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 538 14494
imp 14495 89
* 13178 112
s 14497
* 13177 597
+ 14499 127
* 14498 14500
+ 597 14501
= 14502 599
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 596 14507
imp 14508 89
imp 606 14509
imp 589 14510
all 14511
all 14512
imp 14513 89
imp 14496 14514
imp 14515 89
s 399
* 263 127
+ 14518 5
* 14517 14519
+ 127 14520
spec 14482 14521 2903
= 25 505
imp 14523 89
all 14524
imp 14525 89
imp 121 12013
spec 175 5 2903
spec 14527 263 14528
= 128 505
imp 14530 89
all 14531
imp 14532 89
= 25 127
imp 14534 89
all 14535
imp 14536 89
= 113 446
imp 14538 89
all 14539
imp 14540 89
imp 3300 121
imp 14541 14542
= 128 17
imp 14544 89
all 14545
imp 14546 89
imp 108 710
imp 14547 14548
all 14549
spec 125 5 2903
spec 14550 112 14551
spec 14543 263 14552
mp 14537 14553 2903
+ 11689 1
= 14555 505
imp 14556 89
all 14557
imp 14558 89
= 128 11689
imp 14560 89
all 14561
imp 14562 89
* 51 446
= 2208 14564
imp 14565 89
all 14566
imp 14567 89
+ 14564 1
= 14569 5
imp 14570 89
all 14571
imp 14572 89
imp 14573 3300
imp 14568 14574
= 1030 17
imp 14576 89
all 14577
imp 14578 89
imp 108 12600
imp 14579 14580
all 14581
spec 125 112 2903
spec 14582 6159 14583
spec 14575 263 14584
= 112 6159
imp 9435 3300
spec 110 112 2903
spec 14587 6159 14588
= 1 11689
spec 56 112 2903
refl 6159
law 14592
subst 14590 6159 112 14591 14593
mp 14586 14589 14594
mp 14563 14585 14595
= 14569 643
imp 14597 89
all 14598
imp 14599 89
imp 3300 14600
imp 10776 14601
= 313 638
imp 14603 89
all 14604
imp 14605 89
+ 6156 1
= 14607 952
imp 14608 89
all 14609
imp 14610 89
imp 108 14611
imp 14606 14612
all 14613
= 14607 148
imp 14615 89
all 14616
imp 14617 89
imp 108 14618
imp 571 14619
all 14620
all 14621
spec 157 51 2903
spec 14622 168 14623
spec 14614 112 14624
spec 14602 112 14625
mp 10772 14626 10785
spec 92 112 2903
mp 4014 14627 14628
mp 14559 14596 14629
mp 14533 14554 14630
mp 14526 14529 14631
mp 538 2903 14632
* 1 14519
+ 14634 127
* 14635 264
+ 14636 5
= 14521 14637
spec 14491 14635 2903
s 548
* 14640 14487
+ 446 14641
* 1 14487
+ 14643 446
* 14644 506
+ 14645 17
= 14642 14646
s 13735
* 13142 590
+ 14649 5
* 14648 14650
+ 590 14651
* 1 14650
+ 14653 590
* 14654 13143
+ 14655 5
= 14652 14656
all 14657
s 13758
* 13177 17
+ 14660 5
* 14659 14661
+ 17 14662
* 1 14661
+ 14664 17
* 14665 13178
+ 14666 5
= 14663 14667
all 14668
all 14669
spec 533 263 2903
spec 14670 127 14671
spec 14658 5 14672
spec 14647 1 14673
mp 14638 14639 14674
intro 14675
mp 14493 14633 14676
intro 14677
mp 14496 2903 14678
= 13813 14501
imp 14680 89
all 14681
imp 14682 89
* 12339 1
= 14684 5
imp 14685 89
all 14686
imp 14687 89
+ 765 5
= 14689 12376
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 12375 14694
imp 14695 89
imp 14688 14696
imp 12383 14697
+ 14649 112
* 14435 14699
= 169 12385
imp 14701 89
all 14702
imp 14703 89
+ 12390 17
= 798 14705
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 14704 14710
imp 14711 89
* 12385 1
= 14713 5
imp 14714 89
all 14715
imp 14716 89
+ 798 5
= 14718 14705
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14704 14723
imp 14724 89
imp 14717 14725
imp 14712 14726
all 14727
= 169 12919
imp 14729 89
all 14730
imp 14731 89
+ 12924 17
= 1036 14733
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 14732 14738
imp 14739 89
* 12919 1
= 14741 5
imp 14742 89
all 14743
imp 14744 89
+ 1036 5
= 14746 14733
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14732 14751
imp 14752 89
imp 14745 14753
imp 14740 14754
all 14755
all 14756
= 1179 540
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 538 14762
imp 14763 89
+ 1179 5
= 14765 540
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 538 14770
imp 14771 89
imp 552 14772
imp 14764 14773
all 14774
all 14775
all 14776
spec 566 590 2903
spec 14777 446 14778
spec 14757 5 14779
spec 14728 1 14780
spec 14698 14700 14781
mp 606 14782 2903
= 13813 14498
imp 14784 89
all 14785
imp 14786 89
* 848 597
s 14788
* 14789 127
s 14790
= 14684 14791
imp 14792 89
all 14793
imp 14794 89
* 14791 5
= 14684 14796
imp 14797 89
all 14798
imp 14799 89
imp 14795 14800
= 14713 17
imp 14802 89
all 14803
imp 14804 89
= 14713 69
imp 14806 89
all 14807
imp 14808 89
imp 14805 14809
all 14810
spec 346 14432 2903
spec 14811 14435 14812
spec 14801 14699 14813
= 7 590
imp 14815 89
all 14816
imp 14817 89
* 6 597
s 14819
* 14820 1
= 14821 14791
imp 14822 89
all 14823
imp 14824 89
imp 14818 14825
spec 14826 5 2903
mp 589 14827 2903
mp 14787 14814 14828
mp 14683 14783 14829
intro 14830
intro 14831
gen 14832
gen 14833
mp 14513 14679 14834
intro 14835
mp 14516 14522 14836
intro 14837
mp 14484 2903 14838
intro 14839
gen 14840
mp 14443 14466 14841
intro 14842
dne 14843
intro 14844
intro 14845
intro 14846
gen 14847
gen 14848
gen 14849
gen 14850
mp 630 14430 14851
intro 14852
mp 538 2903 2903
intro 14854
intro 14855
mp 546 2903 14856
intro 14857
dne 14858
mp 538 2903 14859
mp 544 2903 2903
intro 14861
intro 14862
mp 546 2903 14863
intro 14864
dne 14865
+ 590 17
= 14867 14467
imp 14868 89
all 14869
imp 14870 89
= 13735 17
imp 14872 89
all 14873
+ 13183 127
= 1457 14875
imp 14876 89
all 14877
imp 14878 89
* 8 13143
+ 14880 112
= 14867 14881
spec 14877 8 2903
* 18 13178
+ 14884 127
= 3280 14885
* 5 13143
+ 14887 112
subst 10026 590 14888 2903 10135
* 17 13178
+ 14890 127
+ 14891 1
= 14892 14885
* 13178 5
= 1 14894
refl 13735
law 14896
subst 14895 13735 17 2903 14897
subst 3741 17 13735 14898 3743
+ 14891 14894
= 14900 1
* 1 7291
+ 7810 112
+ 7292 14903
+ 5 14904
+ 7843 14905
+ 14902 14906
+ 1 14907
= 1 14885
= 14885 1
+ 7292 7810
+ 5 14911
+ 7843 14912
+ 14902 14913
+ 1 14914
+ 14915 112
+ 7313 6144
+ 17 14917
+ 7845 14918
+ 8576 14919
+ 5 14920
+ 14921 127
= 14922 1
+ 14914 112
+ 1 14924
+ 14920 127
+ 5 14926
= 14927 8
= 14926 1
+ 14913 112
+ 14902 14930
+ 14919 127
+ 8576 14932
+ 8576 1
= 14933 14934
= 14932 1
+ 14912 112
+ 7843 14937
+ 14918 127
+ 7845 14939
+ 7845 1
= 14940 14941
= 14939 1
+ 14911 112
+ 5 14944
+ 14917 127
+ 17 14946
= 14947 25
+ 14917 1
+ 6144 1
+ 7313 14950
= 14949 14951
+ 7450 5
+ 14953 1
+ 7450 8
= 14954 14955
all 14956
spec 23 7292 2903
spec 14957 7810 14958
spec 14952 112 14959
refl 14945
law 14961
subst 14948 14944 14904 14960 14962
+ 14918 1
+ 17 14949
= 14964 14965
+ 112 8
= 159 14967
all 14968
spec 23 5 2903
spec 14969 14911 14970
spec 14966 112 14971
subst 14943 14945 14905 14963 14972
refl 14938
law 14974
subst 14942 14937 14905 14973 14975
+ 14919 1
+ 7845 14964
= 14977 14978
+ 7991 5
+ 14980 1
+ 7991 8
= 14981 14982
all 14983
spec 23 7843 2903
spec 14984 14912 14985
spec 14979 112 14986
subst 14936 14938 14906 14976 14987
refl 14931
law 14989
subst 14935 14930 14906 14988 14990
+ 14920 1
+ 8576 14977
= 14992 14993
+ 8583 5
+ 14995 1
+ 8583 8
= 14996 14997
all 14998
spec 23 14902 2903
spec 14999 14913 15000
spec 14994 112 15001
subst 14929 14931 14907 14991 15002
refl 14925
law 15004
subst 14928 14924 14907 15003 15005
+ 14921 1
+ 5 14992
= 15007 15008
spec 23 1 2903
spec 22 14914 15010
spec 15009 112 15011
subst 14923 14925 14908 15006 15012
= 14885 2967
= 14884 1
+ 7291 446
+ 51 15016
* 13 15017
+ 5 17
+ 7283 590
+ 51 15020
* 15019 15021
= 15022 1
+ 14902 7843
+ 1 15024
+ 15025 14912
+ 8576 7845
+ 5 15027
+ 15028 14918
= 15029 1
+ 15024 14912
+ 1 15031
+ 15027 14918
+ 5 15033
= 15034 8
+ 15027 1
+ 8576 14941
= 15036 15037
spec 14999 7843 15000
spec 15038 14912 15039
refl 15032
law 15041
subst 15035 15031 14914 15040 15042
+ 15028 1
+ 5 15036
= 15044 15045
spec 22 15024 15010
spec 15046 14912 15047
subst 15030 15032 14915 15043 15048
* 1 15017
* 5 15017
+ 15050 15051
* 5 15021
* 17 15021
+ 15053 15054
= 15055 1
+ 15025 15051
+ 15028 15054
= 15058 15044
= 15054 1
* 5 15016
+ 4766 15061
* 17 51
* 17 15020
+ 15063 15064
= 15065 1
+ 5 15061
+ 17 15064
= 15068 25
+ 7283 1
* 17 15070
+ 7313 70
= 15071 15072
spec 8524 7291 8525
spec 15073 446 15074
refl 15067
law 15076
subst 15069 15061 14911 15075 15077
+ 1 15064
= 15065 15079
spec 53 5 2903
refl 15062
law 15082
subst 15080 4766 5 15081 15083
subst 15066 15067 14912 15078 15084
* 17 313
+ 15063 70
= 15086 15087
spec 8524 51 8525
spec 15088 15016 15089
subst 15060 15062 14912 15085 15090
refl 15057
law 15092
subst 15059 15051 14912 15091 15093
+ 1 15054
= 15055 15095
= 15053 1
* 1 15016
+ 52 15098
* 5 15020
+ 4766 15100
= 15101 1
+ 1 15098
+ 5 15100
= 15104 8
* 5 15070
+ 8576 59
= 15106 15107
spec 74 1 2903
spec 73 7291 15109
spec 15108 446 15110
refl 15103
law 15112
subst 15105 15098 15024 15111 15113
+ 1 15100
= 15101 15115
refl 15099
law 15117
subst 15116 52 1 4769 15118
subst 15102 15103 15025 15114 15119
* 5 313
+ 4766 59
= 15121 15122
spec 73 51 15109
spec 15123 15016 15124
subst 15097 15099 15025 15120 15125
refl 15052
law 15127
subst 15096 15050 15025 15126 15128
subst 15056 15057 15026 15094 15129
* 15019 1
+ 59 70
= 15131 15132
spec 80 1 2903
spec 79 5 15134
spec 15133 15017 15135
subst 15023 15052 15026 15130 15136
subst 15023 15026 14915 15049 15137
* 13 13143
* 15019 13178
= 15140 15131
= 13178 1
+ 15016 51
+ 15020 51
= 15144 1
+ 7291 5882
+ 7283 313
+ 51 15070
= 15147 15148
+ 7315 8
+ 7315 1
+ 5 15151
= 15150 15152
all 15153
spec 34 7291 2903
spec 15154 51 15155
spec 15149 446 15156
+ 7291 3082
+ 7283 5778
= 15159 15070
refl 15158
law 15161
subst 15160 3082 5882 5913 15162
+ 15020 1
+ 7283 1030
= 15164 15165
+ 7315 5
+ 15167 1
= 15168 15150
all 15169
spec 23 7291 2903
spec 15170 446 15171
spec 15166 51 15172
subst 15145 15158 15146 15163 15173
subst 15145 15146 15017 15157 15174
s 15016
= 1 15144
+ 15016 0
s 15178
+ 15020 0
s 15180
= 15181 193
add0 15016
law 15183
refl 15179
law 15185
subst 15182 15178 15016 15184 15186
addS 15016 0
law 15188
subst 15145 15179 15176 15187 15189
refl 15143
law 15191
subst 15177 15143 15176 15190 15192
= 13178 193
= 13177 1
* 3057 446
* 5882 590
= 15197 1
+ 446 7291
spec 5911 7291 5912
+ 14564 7291
* 51 590
+ 15202 7283
+ 1 7283
= 15203 15204
spec 56 446 2903
refl 15201
law 15207
subst 15205 14564 446 15206 15208
= 8531 8533
spec 6234 127 6235
spec 15210 446 15211
subst 15198 15201 15199 15209 15212
subst 15198 15199 15016 15200 15213
= 13177 6199
refl 13142
law 15216
subst 15215 636 3057 3099 15217
subst 15195 15196 15016 15214 15218
refl 13143
law 15220
subst 15194 13142 15016 15219 15221
subst 15142 15176 15143 15193 15222
subst 15142 15143 15017 15175 15223
refl 15139
law 15225
subst 15141 13143 15017 15224 15226
= 14884 13183
spec 14412 1 14413
refl 14880
law 15230
subst 15228 8 13 15229 15231
subst 15015 15139 15018 15227 15232
subst 15015 15018 14915 15138 15233
refl 14881
law 15235
subst 15014 14880 14915 15234 15236
subst 14910 14916 14908 15013 15237
subst 14909 14881 14908 15238 15236
+ 14905 15025
+ 6144 127
+ 7313 15241
+ 17 15242
+ 15243 15028
= 15244 1
+ 7843 14904
+ 14902 15246
+ 1 15247
+ 5 15248
+ 7845 15242
+ 8576 15250
+ 5 15251
+ 17 15252
= 15253 1
+ 5 15247
+ 1 15255
+ 17 15251
+ 5 15257
= 15258 8
= 15257 1
+ 5 15246
+ 14902 15261
+ 17 15250
+ 8576 15263
= 15264 14934
+ 17 14941
+ 7845 25
= 15266 15267
+ 5 113
= 14967 15269
all 15270
spec 34 5 2903
spec 15271 7843 15272
spec 15268 14904 15273
refl 15262
law 15275
subst 15265 15261 14906 15274 15276
+ 17 14934
+ 8576 25
= 15278 15279
spec 15271 14902 15272
spec 15280 15246 15281
subst 15260 15262 14907 15277 15282
refl 15256
law 15284
subst 15259 15255 14907 15283 15285
spec 15271 1 15272
spec 32 15247 15287
subst 15254 15256 14908 15286 15288
+ 14904 15025
+ 5 15290
+ 15242 15028
+ 17 15292
= 15293 25
= 15292 1
+ 7843 14903
+ 14902 15296
+ 1 15297
+ 7292 15298
+ 7845 15241
+ 8576 15300
+ 5 15301
+ 7313 15302
= 15303 1
+ 7292 15297
+ 1 15305
+ 7313 15301
+ 5 15307
= 15308 8
= 15307 1
+ 7292 15296
+ 14902 15311
+ 7313 15300
+ 8576 15313
= 15314 14934
+ 7313 14941
+ 7313 1
+ 7845 15317
= 15316 15318
+ 7450 1
+ 5 15320
= 14955 15321
all 15322
spec 34 7292 2903
spec 15323 7843 15324
spec 15319 14903 15325
refl 15312
law 15327
subst 15315 15311 15246 15326 15328
+ 7313 14934
+ 8576 15317
= 15330 15331
spec 15323 14902 15324
spec 15332 15296 15333
subst 15310 15312 15247 15329 15334
refl 15306
law 15336
subst 15309 15305 15247 15335 15337
+ 7313 8
+ 5 15317
= 15339 15340
spec 15323 1 15324
spec 15341 15297 15342
subst 15304 15306 15248 15338 15343
+ 14903 15025
+ 7292 15345
+ 15241 15028
+ 7313 15347
= 15348 15317
= 15347 1
+ 7843 112
+ 14902 15351
+ 1 15352
+ 7810 15353
+ 7845 127
+ 8576 15355
+ 5 15356
+ 6144 15357
= 15358 1
+ 7810 15352
+ 1 15360
+ 6144 15356
+ 5 15362
= 15363 8
= 15362 1
+ 7810 15351
+ 14902 15366
+ 6144 15355
+ 8576 15368
= 15369 14934
+ 6144 14941
+ 7845 14950
= 15371 15372
+ 6264 8
+ 5 6280
= 15374 15375
all 15376
spec 34 7810 2903
spec 15377 7843 15378
spec 15373 112 15379
refl 15367
law 15381
subst 15370 15366 15296 15380 15382
+ 6144 14934
+ 8576 14950
= 15384 15385
spec 15377 14902 15378
spec 15386 15351 15387
subst 15365 15367 15297 15383 15388
refl 15361
law 15390
subst 15364 15360 15297 15389 15391
+ 6144 8
+ 5 14950
= 15393 15394
spec 15377 1 15378
spec 15395 15352 15396
subst 15359 15361 15298 15392 15397
+ 112 15025
+ 7810 15399
+ 127 15028
+ 6144 15401
= 15402 14950
= 15401 1
+ 112 15024
+ 1 15405
+ 127 15027
+ 5 15407
= 15408 8
= 15407 1
+ 112 7843
+ 14902 15411
+ 127 7845
+ 8576 15413
= 15414 14934
spec 2968 7843 2969
refl 15412
law 15417
subst 15415 15411 15351 15416 15418
+ 127 14934
+ 8576 128
= 15420 15421
+ 446 8
+ 5 2208
= 15423 15424
all 15425
spec 34 112 2903
spec 15426 14902 15427
spec 15422 7843 15428
subst 15410 15412 15352 15419 15429
refl 15406
law 15431
subst 15409 15405 15352 15430 15432
+ 5 128
= 6308 15434
spec 15426 1 15427
spec 15435 15024 15436
subst 15404 15406 15353 15433 15437
refl 15400
law 15439
subst 15403 15399 15353 15438 15440
+ 15241 1
+ 6144 128
= 15442 15443
+ 6264 5
+ 15445 1
= 15446 15374
all 15447
spec 23 7810 2903
spec 15448 112 15449
spec 15444 15025 15450
subst 15350 15400 15354 15441 15451
subst 15350 15354 15298 15398 15452
refl 15346
law 15454
subst 15349 15345 15298 15453 15455
+ 15242 1
+ 7313 15442
= 15457 15458
spec 14957 14903 14958
spec 15459 15025 15460
subst 15295 15346 15299 15456 15461
subst 15295 15299 15248 15344 15462
refl 15291
law 15464
subst 15294 15290 15248 15463 15465
+ 15243 1
+ 17 15457
= 15467 15468
spec 14969 14904 14970
spec 15469 15025 15470
subst 15245 15291 15249 15466 15471
subst 15245 15249 14908 15289 15472
+ 14905 13735
+ 15243 14894
= 15475 15467
= 14894 1
* 15017 1
* 15021 5
= 15479 1
* 15016 1
+ 55 15481
* 15020 5
+ 244 15483
= 15484 1
+ 1 15481
+ 5 15483
= 15487 8
= 15483 1
* 7291 1
+ 15490 7852
* 7283 5
+ 15492 7854
= 15493 1
+ 14902 7852
+ 8576 7854
= 15496 14934
refl 15495
law 15498
subst 15497 7852 7843 7858 15499
= 15493 8540
= 15492 1
* 127 7843
* 446 7845
= 15504 1
* 7894 446
* 7810 1
* 5 7852
= 15507 15508
spec 85 127 7849
spec 15509 446 15510
* 7793 446
* 7774 590
= 15513 6199
= 7852 7843
spec 66 127 2903
spec 15515 1 15516
refl 15512
law 15518
subst 15514 7793 7894 15517 15519
= 1 15513
spec 8242 1 8243
spec 7777 446 15522
subst 15521 15512 15503 15523 15519
subst 15505 15512 15506 15520 15524
subst 15505 15506 14902 15511 15525
* 127 7852
* 446 7854
= 15528 7852
refl 15527
law 15530
subst 15529 7852 7843 7858 15531
spec 8750 1 8751
subst 15502 15527 15503 15532 15533
subst 15502 15503 14902 15526 15534
refl 15491
law 15536
subst 15501 15490 14902 15535 15537
subst 15494 15495 15024 15500 15538
* 15020 1
+ 8748 6198
= 15540 15541
* 15167 1
+ 8774 59
= 15543 15544
all 15545
spec 80 7291 2903
spec 15546 446 15547
spec 15542 1 15548
subst 15489 15491 15024 15539 15549
refl 15486
law 15551
subst 15488 15481 15024 15550 15552
+ 1 15483
= 15484 15554
refl 15482
law 15556
subst 15555 55 1 8542 15557
subst 15485 15486 15025 15553 15558
* 15021 1
+ 55 15540
= 15560 15561
spec 6234 15016 6235
spec 15562 1 15563
subst 15480 15482 15025 15559 15564
= 14894 64
subst 15566 13143 15017 15224 14897
subst 15477 15478 15025 15565 15567
refl 15474
law 15569
subst 15476 13735 15025 15568 15570
+ 1 14894
= 14900 15572
= 14891 1
= 14891 2967
= 14890 1
= 14890 70
refl 14887
law 15578
subst 15577 13143 15017 15224 15579
subst 15576 15051 14912 15091 15580
refl 14888
law 15582
subst 15575 14887 14912 15581 15583
subst 15574 14937 14905 14973 15584
+ 14888 13735
refl 15586
law 15587
subst 15573 14888 14905 15585 15588
subst 14901 15474 15240 15571 15589
subst 14901 15240 14908 15473 15590
subst 14901 14908 14881 15239 15591
subst 14893 13735 17 14899 15592
subst 14886 14888 590 14889 15593
mp 14882 14883 15594
intro 15595
mp 14879 2903 15596
intro 15597
gen 15598
mp 14874 2903 15599
intro 15600
dne 15601
mp 14871 2903 15602
intro 15603
gen 15604
mp 543 14866 15605
intro 15606
dne 15607
mp 557 14860 15608
intro 15609
intro 15610
intro 15611
gen 15612
gen 15613
gen 15614
gen 15615
gen 15616
mp 567 14853 15617
intro 15618
+ 10019 17
* 741 15620
+ 112 15621
= 15622 1
* 1 8053
* 112 112
* 17 15625
* 1 15626
+ 17 8053
+ 5 15628
+ 15627 15629
+ 15624 15630
+ 7279 15631
+ 64 15632
* 5 15620
+ 15634 112
* 15635 636
+ 15636 17
= 1 15637
= 15637 1
+ 15627 15628
+ 15624 15640
+ 7279 15641
+ 64 15642
+ 15643 5
* 112 127
* 5 15645
* 127 127
* 112 15647
* 5 15648
+ 112 15645
+ 15649 15650
+ 15646 15651
+ 7326 15652
+ 7990 15653
+ 15654 17
= 15655 1
+ 15642 5
+ 64 15657
+ 15653 17
+ 7990 15659
= 15660 8077
= 15659 1
+ 15641 5
+ 7279 15663
+ 15652 17
+ 7326 15665
= 15666 7355
= 15665 1
+ 15640 5
+ 15624 15669
+ 15651 17
+ 15646 15671
+ 15646 1
= 15672 15673
= 15671 1
+ 15628 5
+ 15627 15676
+ 15650 17
+ 15649 15678
+ 15649 1
= 15679 15680
= 15678 1
+ 5 8053
+ 17 15683
+ 112 25
+ 17 113
= 15685 15686
all 15435
spec 34 17 2903
spec 15688 5 15689
spec 15687 8053 15690
+ 17 8054
+ 15645 17
+ 112 15693
= 15694 113
+ 15645 1
+ 1 15645
= 15696 15697
spec 15 8053 2903
spec 15698 5 15699
refl 15692
law 15701
subst 15695 8054 15683 15700 15702
+ 15650 1
+ 112 15696
= 15704 15705
spec 6310 8053 6311
spec 15706 5 15707
subst 15682 15692 15684 15703 15708
subst 15682 15684 15629 15691 15709
refl 15677
law 15711
subst 15681 15676 15629 15710 15712
+ 15651 1
+ 15649 15704
= 15714 15715
* 446 446
* 127 15717
* 17 15718
+ 15719 5
+ 15720 1
+ 15719 8
= 15721 15722
all 15723
spec 23 15627 2903
spec 15724 15628 15725
spec 15716 5 15726
subst 15675 15677 15630 15713 15727
refl 15670
law 15729
subst 15674 15669 15630 15728 15730
+ 15652 1
+ 15646 15714
= 15732 15733
* 17 7291
+ 15735 5
+ 15736 1
+ 15735 8
= 15737 15738
all 15739
spec 23 15624 2903
spec 15740 15640 15741
spec 15734 5 15742
subst 15668 15670 15631 15731 15743
refl 15664
law 15745
subst 15667 15663 15631 15744 15746
+ 15653 1
+ 7326 15732
= 15748 15749
spec 7731 15641 7732
spec 15750 5 15751
subst 15662 15664 15632 15747 15752
refl 15658
law 15754
subst 15661 15657 15632 15753 15755
+ 15654 1
+ 7990 15748
= 15757 15758
spec 9002 15642 9003
spec 15759 5 15760
subst 15656 15658 15633 15756 15761
= 15637 42
= 15636 1
+ 15624 17
+ 64 15765
* 15766 2945
+ 15646 112
+ 7990 15768
* 15769 3057
= 15770 1
+ 64 7279
+ 15772 15641
+ 7990 7326
+ 15774 1
+ 7990 7355
= 15775 15776
spec 9002 7279 9003
spec 15777 15641 15778
* 64 2945
* 15765 2945
+ 15780 15781
* 7990 3057
* 15768 3057
+ 15783 15784
= 15785 1
+ 15772 15781
+ 15774 15784
= 15788 15775
= 15784 1
+ 15624 15627
+ 15791 15628
+ 15646 15649
+ 15793 1
+ 15646 15680
= 15794 15795
spec 15740 15627 15741
spec 15796 15628 15797
* 15624 2945
* 17 2945
+ 15799 15800
* 15646 3057
* 112 3057
+ 15802 15803
= 15804 1
+ 15791 15800
+ 15793 15803
= 15807 15794
= 15803 1
+ 15063 8053
* 112 51
+ 15811 15645
= 15812 15697
spec 53 17 2903
refl 15810
law 15815
subst 15813 15063 17 15814 15816
* 112 313
+ 15811 335
= 15818 15819
* 127 8
* 127 5
+ 15822 7793
= 15821 15823
all 15824
spec 74 17 2903
spec 15825 51 15826
spec 15820 112 15827
subst 15809 15810 15628 15817 15828
refl 15806
law 15830
subst 15808 15800 15628 15829 15831
+ 1 15803
= 15804 15833
= 15802 1
* 15624 51
* 15624 112
+ 15836 15837
* 15646 51
* 15646 127
+ 15839 15840
= 15841 1
+ 15624 15837
+ 15646 15840
= 15844 15673
= 15840 1
* 8053 112
* 1 15847
* 15645 127
* 5 15849
= 15850 59
* 15645 1
* 112 7793
= 15852 15853
* 15822 1
* 127 59
= 15855 15856
all 15857
spec 86 17 2903
spec 15858 112 15859
spec 15854 112 15860
refl 15848
law 15862
subst 15851 15847 15626 15861 15863
* 15646 1
* 5 15852
= 15865 15866
spec 85 8053 7849
spec 15867 112 15868
subst 15846 15848 15627 15864 15869
refl 15843
law 15871
subst 15845 15837 15627 15870 15872
+ 1 15840
= 15841 15874
spec 53 15624 2903
refl 15838
law 15877
subst 15875 15836 15624 15876 15878
subst 15842 15843 15791 15873 15879
* 15646 313
+ 15839 15865
= 15881 15882
* 15735 8
* 15735 5
* 15735 1
+ 15885 15886
= 15884 15887
all 15888
spec 74 15624 2903
spec 15889 51 15890
spec 15883 112 15891
subst 15835 15838 15791 15880 15892
refl 15801
law 15894
subst 15834 15799 15791 15893 15895
subst 15805 15806 15792 15832 15896
* 15768 1
+ 15865 335
= 15898 15899
* 15736 1
+ 15886 59
= 15901 15902
all 15903
spec 80 15624 2903
spec 15904 17 15905
spec 15900 2945 15906
subst 15790 15801 15792 15897 15907
subst 15790 15792 15641 15798 15908
refl 15787
law 15910
subst 15789 15781 15641 15909 15911
+ 1 15784
= 15785 15913
= 15783 1
* 64 51
+ 15916 7996
* 7990 51
+ 15918 7999
= 15919 1
+ 64 7996
+ 7990 7999
= 15922 8077
refl 15921
law 15924
subst 15923 7996 7279 8045 15925
+ 1 7999
= 15919 15927
spec 53 64 2903
refl 15917
law 15930
subst 15928 15916 64 15929 15931
subst 15920 15921 15772 15926 15932
* 7990 313
+ 15918 8041
= 15934 15935
spec 8965 51 8966
spec 15936 112 15937
subst 15915 15917 15772 15933 15938
refl 15782
law 15940
subst 15914 15780 15772 15939 15941
subst 15786 15787 15773 15912 15942
* 15769 1
+ 8041 15898
= 15944 15945
spec 8059 15765 8060
spec 15946 2945 15947
subst 15771 15782 15773 15943 15948
subst 15771 15773 15643 15779 15949
* 15766 380
* 15769 636
= 15952 15944
refl 15951
law 15954
subst 15953 380 2945 2990 15955
* 1 636
= 15636 15957
= 15635 1
+ 64 15624
+ 15960 17
+ 7990 15646
+ 15962 1
+ 7990 15673
= 15963 15964
spec 9002 15624 9003
spec 15965 17 15966
= 15635 3280
= 15634 1
* 1 15683
* 5 25
+ 7990 59
= 15971 15972
spec 73 5 15109
spec 15973 8053 15974
= 15634 59
= 15620 1
= 15620 42
= 7793 7894
spec 66 112 2903
spec 15979 17 15980
refl 523
law 15982
subst 15978 430 8053 15981 15983
subst 15977 8054 15683 15700 15984
refl 526
law 15986
subst 15976 523 15683 15985 15987
subst 15969 15970 15960 15975 15988
refl 527
law 15990
subst 15968 526 15960 15989 15991
subst 15959 15961 15766 15967 15992
refl 528
law 15994
subst 15958 527 15766 15993 15995
subst 15764 15951 15767 15956 15996
subst 15764 15767 15643 15950 15997
refl 529
law 15999
subst 15763 528 15643 15998 16000
subst 15639 15644 15633 15762 16001
subst 15638 529 15633 16002 16000
+ 15627 15683
+ 15624 16004
+ 7279 16005
+ 64 16006
+ 17 16007
+ 17 15645
+ 15649 16009
+ 15646 16010
+ 7326 16011
+ 7990 16012
+ 112 16013
= 16014 1
+ 17 16006
+ 64 16016
+ 112 16012
+ 7990 16018
= 16019 8077
= 16018 1
+ 17 16005
+ 7279 16022
+ 112 16011
+ 7326 16024
= 16025 7355
= 16024 1
+ 17 16004
+ 15624 16028
+ 112 16010
+ 15646 16030
= 16031 15673
= 16030 1
+ 15627 15684
+ 112 16009
+ 15649 16035
= 16036 15680
refl 16034
law 16038
subst 16037 15684 15629 15691 16039
+ 112 15680
+ 15649 113
= 16041 16042
spec 15688 15627 15689
spec 16043 15683 16044
subst 16033 16034 15630 16040 16045
refl 16029
law 16047
subst 16032 16028 15630 16046 16048
+ 112 15673
+ 15646 113
= 16050 16051
spec 15688 15624 15689
spec 16052 16004 16053
subst 16027 16029 15631 16049 16054
refl 16023
law 16056
subst 16026 16022 15631 16055 16057
+ 112 7355
+ 7326 113
= 16059 16060
spec 15688 7279 15689
spec 16061 16005 16062
subst 16021 16023 15632 16058 16063
refl 16017
law 16065
subst 16020 16016 15632 16064 16066
+ 112 8077
+ 7990 113
= 16068 16069
spec 15688 64 15689
spec 16070 16006 16071
subst 16015 16017 15633 16067 16072
= 15622 113
= 15621 1
+ 1 6254
+ 51 16076
* 16077 15683
+ 5 7289
+ 51 16079
* 16080 16009
= 16081 1
+ 7279 15791
+ 64 16083
+ 15683 16084
+ 7326 15793
+ 7990 16086
+ 16009 16087
= 16088 1
+ 15627 8053
+ 15624 16090
+ 7279 16091
+ 64 16092
+ 5 16093
+ 15649 15645
+ 15646 16095
+ 7326 16096
+ 7990 16097
+ 17 16098
= 16099 1
+ 5 16092
+ 64 16101
+ 17 16097
+ 7990 16103
= 16104 8077
= 16103 1
+ 5 16091
+ 7279 16107
+ 17 16096
+ 7326 16109
= 16110 7355
= 16109 1
+ 5 16090
+ 15624 16113
+ 17 16095
+ 15646 16115
= 16116 15673
+ 17 15680
+ 15649 25
= 16118 16119
spec 15271 15627 15272
spec 16120 8053 16121
refl 16114
law 16123
subst 16117 16113 16004 16122 16124
+ 17 15673
+ 15646 25
= 16126 16127
spec 15271 15624 15272
spec 16128 16090 16129
subst 16112 16114 16005 16125 16130
refl 16108
law 16132
subst 16111 16107 16005 16131 16133
+ 17 7355
+ 7326 25
= 16135 16136
spec 15271 7279 15272
spec 16137 16091 16138
subst 16106 16108 16006 16134 16139
refl 16102
law 16141
subst 16105 16101 16006 16140 16142
+ 17 8077
+ 7990 25
= 16144 16145
spec 15271 64 15272
spec 16146 16092 16147
subst 16100 16102 16007 16143 16148
+ 8053 16084
+ 5 16150
+ 15645 16087
+ 17 16152
= 16153 25
= 16152 1
+ 8053 16083
+ 64 16156
+ 15645 16086
+ 7990 16158
= 16159 8077
= 16158 1
+ 8053 15791
+ 7279 16162
+ 15645 15793
+ 7326 16164
= 16165 7355
= 16164 1
+ 8053 15627
+ 15624 16168
+ 15645 15649
+ 15646 16170
= 16171 15673
spec 15698 15627 15699
refl 16169
law 16174
subst 16172 16168 16090 16173 16175
+ 15645 15673
+ 15646 15696
= 16177 16178
+ 7291 8
+ 7291 1
+ 5 16181
= 16180 16182
all 16183
spec 34 8053 2903
spec 16184 15624 16185
spec 16179 15627 16186
subst 16167 16169 16091 16176 16187
refl 16163
law 16189
subst 16166 16162 16091 16188 16190
+ 15645 7355
+ 7326 15696
= 16192 16193
spec 16184 7279 16185
spec 16194 15791 16195
subst 16161 16163 16092 16191 16196
refl 16157
law 16198
subst 16160 16156 16092 16197 16199
+ 15645 8077
+ 7990 15696
= 16201 16202
spec 16184 64 16185
spec 16203 16083 16204
subst 16155 16157 16093 16200 16205
refl 16151
law 16207
subst 16154 16150 16093 16206 16208
+ 16009 1
+ 17 15696
= 16210 16211
spec 14969 8053 14970
spec 16212 16084 16213
subst 16089 16151 16094 16209 16214
subst 16089 16094 16007 16149 16215
* 51 15683
* 16076 15683
+ 16217 16218
* 51 16009
* 16079 16009
+ 16220 16221
= 16222 1
+ 15683 16218
+ 16009 16221
= 16225 16210
= 16221 1
+ 7279 15627
+ 15960 16228
+ 7326 15649
+ 15962 16230
= 16231 1
+ 15624 16228
+ 64 16233
+ 15646 16230
+ 7990 16235
= 16236 8077
+ 15646 7355
+ 7326 15673
= 16238 16239
+ 15735 1
+ 5 16241
= 15738 16242
all 16243
spec 34 15624 2903
spec 16244 7279 16245
spec 16240 15627 16246
refl 16234
law 16248
subst 16237 16233 16083 16247 16249
spec 15965 16228 15966
subst 16232 16234 16084 16250 16251
* 6254 15683
+ 15970 16253
* 5 16009
* 7289 16009
+ 16255 16256
= 16257 1
+ 15960 16253
+ 15962 16256
= 16260 15963
= 16256 1
* 6254 5
* 6254 8053
+ 16263 16264
* 7289 17
* 7289 15645
+ 16266 16267
= 16268 1
+ 7279 16264
+ 7326 16267
= 16271 7355
= 16267 1
* 112 8053
* 1 16274
* 127 15645
* 5 16276
= 16277 59
= 16276 1
* 430 112
* 10019 127
= 16281 7894
refl 16280
law 16283
subst 16282 430 8053 15981 16284
= 1 16281
* 10019 1
* 127 335
= 16287 16288
spec 7778 17 7779
spec 16289 112 16290
subst 16286 16280 16274 16291 16284
subst 16279 16280 15847 16285 16292
subst 16279 15847 15626 15861 16293
refl 16275
law 16295
subst 16278 16274 15626 16294 16296
* 7289 1
* 5 7793
= 16298 16299
spec 85 112 7849
spec 16300 8053 16301
subst 16273 16275 15627 16297 16302
refl 16270
law 16304
subst 16272 16264 15627 16303 16305
+ 1 16267
= 16268 16307
= 16266 1
* 1 148
* 5 146
= 16311 59
spec 15979 5 15980
refl 16310
law 16314
subst 16312 148 7278 16313 16315
spec 16300 5 16301
subst 16309 16310 7279 16316 16317
refl 16265
law 16319
subst 16308 16263 7279 16318 16320
subst 16269 16270 16228 16306 16321
* 7289 25
+ 16266 16298
= 16323 16324
* 6143 8
* 6143 5
* 6143 1
+ 16327 16328
= 16326 16329
all 16330
spec 74 6254 2903
spec 16331 5 16332
spec 16325 8053 16333
subst 16262 16265 16228 16322 16334
refl 16259
law 16336
subst 16261 16253 16228 16335 16337
+ 1 16256
= 16257 16339
refl 16254
law 16341
subst 16340 15970 15960 15975 16342
subst 16258 16259 16229 16338 16343
* 16079 1
+ 59 16298
= 16345 16346
spec 79 6254 15134
spec 16347 15683 16348
subst 16227 16254 16229 16344 16349
subst 16227 16229 16084 16252 16350
refl 16224
law 16352
subst 16226 16218 16084 16351 16353
+ 1 16221
= 16222 16355
= 16220 1
* 51 8053
+ 244 16358
* 51 15645
+ 6156 16360
= 16361 1
+ 5 16358
+ 17 16360
= 16364 25
spec 56 8053 2903
refl 16363
law 16367
subst 16365 16358 8053 16366 16368
+ 1 16360
= 16361 16370
refl 16359
law 16372
subst 16371 244 5 8148 16373
subst 16362 16363 15683 16369 16374
* 51 25
+ 6156 55
= 16376 16377
spec 7971 5 7972
spec 16378 8053 16379
subst 16357 16359 15683 16375 16380
refl 16219
law 16382
subst 16356 16217 15683 16381 16383
subst 16223 16224 16085 16354 16384
* 16080 1
+ 55 16345
= 16386 16387
spec 6234 16076 6235
spec 16388 15683 16389
subst 16082 16219 16085 16385 16390
subst 16082 16085 16007 16216 16391
* 16077 523
* 16080 15620
= 16394 16386
refl 16393
law 16396
subst 16395 523 15683 15985 16397
* 1 15620
= 15621 16399
= 741 1
+ 16076 51
+ 16079 51
= 16403 1
+ 51 6254
+ 1 16405
+ 5 313
= 16407 5809
spec 34 1 2903
spec 33 51 16409
spec 16408 6254 16410
+ 6254 51
+ 1 16412
+ 7289 51
+ 5 16414
= 16415 8
+ 7289 1
+ 1 7289
= 16417 16418
spec 15 6254 2903
spec 16419 51 16420
refl 16413
law 16422
subst 16416 16412 16405 16421 16423
+ 16079 1
+ 5 16417
= 16425 16426
spec 22 6254 15010
spec 16427 51 16428
subst 16404 16413 16406 16424 16429
subst 16404 16406 16077 16411 16430
s 16076
= 1 16403
+ 16076 0
s 16434
+ 16079 0
s 16436
= 16437 193
add0 16076
law 16439
refl 16435
law 16441
subst 16438 16434 16076 16440 16442
addS 16076 0
law 16444
subst 16404 16435 16432 16443 16445
refl 16402
law 16447
subst 16433 16402 16432 16446 16448
= 741 193
= 643 1
* 2945 1
* 3057 5
= 16453 1
+ 55 335
+ 244 15822
= 16456 1
+ 1 335
+ 5 15822
= 16459 8
spec 15979 1 15980
refl 16458
law 16462
subst 16460 335 6254 16461 16463
+ 1 15822
= 16456 16465
refl 16455
law 16467
subst 16466 55 1 8542 16468
subst 16457 16458 16076 16464 16469
* 3057 1
+ 55 7793
= 16471 16472
spec 6234 112 6235
spec 16473 1 16474
subst 16454 16455 16076 16470 16475
= 643 64
refl 385
law 16478
subst 16477 380 2945 2990 16479
subst 16451 16452 16076 16476 16480
refl 522
law 16482
subst 16450 385 16076 16481 16483
subst 16401 16432 16402 16449 16484
subst 16401 16402 16077 16431 16485
refl 524
law 16487
subst 16400 522 16077 16486 16488
subst 16075 16393 16078 16398 16489
subst 16075 16078 16007 16392 16490
refl 525
law 16492
subst 16074 524 16007 16491 16493
subst 15623 16008 15633 16073 16494
subst 15623 15633 529 16003 16495
gen 16496
gen 16497
gen 16498
gen 16499
mp 534 15619 16500
intro 16501
imp 501 14439
all 16503
imp 16504 89
all 16505
imp 16506 89
imp 204 16507
all 16508
spec 16508 1 2903
spec 92 1 2903
mp 92 16510 16511
intro 16512
imp 384 14439
all 16514
imp 16515 89
all 16516
imp 16517 89
imp 234 16518
imp 16508 16519
all 16520
= 7 0
imp 16522 89
all 16523
imp 16524 89
imp 16525 512
all 16526
imp 16527 89
all 16528
imp 16529 89
imp 97 16530
ind 16508
* 6 112
s 16533
* 16534 1
* 264 0
s 16536
= 16535 16537
imp 16538 89
all 16539
imp 16540 89
imp 16525 16541
all 16542
spec 16528 0 2903
spec 181 1 2903
imp 97 186
imp 262 16546
all 4446
spec 125 193 2903
spec 16548 0 16549
spec 16547 1 16550
mp 16525 16551 2903
spec 97 1 2903
mp 97 16552 16553
mp 180 16545 16554
intro 16555
dne 16556
intro 16557
gen 16558
mp 16543 16544 16559
intro 16560
intro 16561
mp 16531 16532 16562
spec 13694 5 13695
mp 102 16564 13697
mp 234 16565 2903
mp 204 2903 16566
* 13178 17
s 16568
= 14449 16569
imp 16570 89
all 16571
imp 16572 89
imp 4264 16573
all 16574
imp 16575 89
all 16576
imp 16577 89
* 462 5
= 16579 14648
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
all 16584
* 592 5
= 16586 14659
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 4190 16593
imp 4014 16594
imp 13176 16595
imp 13169 16596
imp 12731 13226
imp 326 16598
all 16599
* 760 5
s 14684
= 16601 16602
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 234 16609
imp 13307 16610
imp 16600 16611
imp 13222 16612
all 16613
= 59 765
imp 16615 89
all 16616
imp 16617 89
imp 445 16618
imp 326 16619
all 16620
* 793 5
* 12459 1
s 16623
= 16622 16624
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 234 16631
imp 457 16632
imp 16621 16633
imp 2949 16634
all 16635
all 16636
spec 478 112 2903
spec 16637 17 16638
spec 16614 17 16639
spec 16597 5 16640
mp 441 16641 2903
mp 453 16642 2903
spec 92 17 2903
mp 3958 16643 16644
mp 815 16645 2903
* 14789 17
s 16647
= 14821 16648
imp 16649 89
all 16650
imp 16651 89
imp 3111 16652
all 16653
imp 16654 89
all 16655
imp 16656 89
= 7 848
imp 16658 89
all 16659
imp 16660 89
* 13447 1
* 13478 17
s 16663
= 16662 16664
imp 16665 89
all 16666
imp 16667 89
imp 16661 16668
all 16669
imp 16670 89
all 16671
imp 16672 89
* 127 16648
+ 16674 17
* 14789 16675
s 16676
= 14821 16677
imp 16678 89
all 16679
imp 16680 89
imp 3111 16681
all 16682
* 17 14648
+ 16684 1
spec 16671 16685 2903
* 793 1
= 16687 5
imp 16688 89
all 16689
imp 16690 89
s 14894
* 14498 16692
* 112 16692
+ 16694 5
* 13178 16695
s 16696
= 1 16677
* 14789 1
s 16699
* 127 16700
+ 16701 1
* 14789 16702
s 16703
* 14791 16700
= 16704 16705
* 13478 1
s 16707
* 5 16708
+ 16709 1
* 13478 16710
s 16711
* 13478 5
s 16713
* 16714 16708
= 16712 16715
all 16716
spec 489 13178 2903
spec 16717 112 16718
spec 16706 5 16719
refl 16697
law 16721
subst 16698 16697 16693 16720 16722
imp 4265 89
* 14791 16648
= 14821 16725
imp 16726 89
all 16727
imp 16728 89
* 13478 446
s 16730
= 16687 16731
imp 16732 89
all 16733
imp 16734 89
* 16731 5
= 16687 16736
imp 16737 89
all 16738
imp 16739 89
imp 16735 16740
= 14741 17
imp 16742 89
all 16743
imp 16744 89
= 14741 69
imp 16746 89
all 16747
imp 16748 89
imp 16745 16749
all 16750
* 193 590
s 16752
spec 346 16753 2903
spec 16751 14498 16754
spec 16741 16692 16755
= 7 446
imp 16757 89
all 16758
imp 16759 89
= 16662 16731
imp 16761 89
all 16762
imp 16763 89
imp 14818 16764
spec 16765 1 2903
spec 210 1 2903
spec 209 127 16767
spec 349 1 2903
spec 348 127 16769
mp 3111 16770 2903
mp 3305 16768 16771
mp 16724 16772 2903
mp 16760 16766 16773
mp 14825 16756 16774
mp 16729 2903 16775
intro 16776
* 13478 112
s 16778
* 16731 16779
= 16662 16780
imp 16781 89
all 16782
imp 16783 89
subst 3325 1 127 2903 3334
* 848 765
s 16786
* 16787 1
= 16788 5
imp 16789 89
all 16790
imp 16791 89
* 16692 14498
= 1 16725
* 14791 1
* 1 14791
= 16795 16796
spec 66 14498 2903
spec 16797 16692 16798
refl 16693
law 16800
subst 16794 16693 16793 16799 16801
* 12429 1
= 16803 16648
imp 16804 89
all 16805
imp 16806 89
= 16788 16779
imp 16808 89
all 16809
imp 16810 89
* 16779 5
= 16788 16812
imp 16813 89
all 16814
imp 16815 89
imp 16811 16816
* 1022 798
s 16818
* 16819 1
= 16820 17
imp 16821 89
all 16822
imp 16823 89
= 16820 69
imp 16825 89
all 16826
imp 16827 89
imp 16824 16828
all 16829
spec 346 12400 2903
spec 16830 16692 16831
spec 16817 14498 16832
* 12400 17
= 16834 16692
spec 16805 17 2903
mp 16835 16836 2903
intro 16837
mp 16807 16833 16838
subst 16792 16793 16693 16802 16839
subst 16784 127 1 16785 16840
mp 16729 2903 16841
intro 16842
mp 16724 16777 16843
intro 16844
dne 16845
subst 16691 16693 16697 16723 16846
intro 16847
gen 16848
mp 16683 16686 16849
intro 16850
mp 16673 2903 16851
intro 16852
gen 16853
mp 16582 2903 16854
intro 16855
dne 16856
mp 16657 2903 16857
intro 16858
gen 16859
mp 16585 16646 16860
intro 16861
dne 16862
mp 16578 2903 16863
intro 16864
gen 16865
mp 16506 16567 16866
intro 16867
dne 16868
intro 16869
intro 16870
gen 16871
mp 16521 16563 16872
mp 16509 16513 16873
intro 16874
intro 16875
gen 16876
gen 16877
mp 521 16502 16878
intro 16879
s 148
* 17 16881
+ 16882 5
* 112 16883
s 16884
= 16885 1
* 17 17
* 5 16887
* 1 16888
+ 8088 7990
+ 16889 16890
+ 51 16891
s 430
* 16893 16881
= 1 16894
= 16894 1
+ 51 7990
+ 51 8088
* 16897 16898
+ 51 8053
+ 51 7278
* 16900 16901
= 16902 1
+ 16889 7990
+ 16898 16904
* 5 15626
+ 16906 8053
+ 16901 16907
= 16908 1
+ 8088 16904
+ 51 16910
+ 7278 16907
+ 51 16912
= 16913 313
+ 16906 1
+ 7278 16915
+ 7278 1
+ 16906 16917
= 16916 16918
+ 7325 8
+ 7325 1
+ 5 16921
= 16920 16922
all 16923
spec 34 8088 2903
spec 16924 16889 16925
spec 16919 7990 16926
refl 16911
law 16928
subst 16914 16910 16891 16927 16929
+ 16901 1
+ 51 16917
= 16931 16932
spec 5811 8088 5812
spec 16933 16904 16934
subst 16909 16911 16892 16930 16935
* 51 16898
* 7990 16898
+ 16937 16938
* 51 16901
* 8053 16901
+ 16940 16941
= 16942 1
+ 16898 16938
+ 16901 16941
= 16945 16931
= 16941 1
+ 7990 16889
+ 8053 1
+ 1 8053
= 16949 16950
spec 15 7990 2903
spec 16951 16889 16952
* 7990 8088
+ 15918 16954
* 8053 51
* 8053 7278
+ 16956 16957
= 16958 1
+ 7990 16954
+ 8053 16957
= 16961 16949
= 16957 1
* 1 16887
* 5 16964
* 5 15625
* 17 16966
= 16967 1
* 64 16887
spec 8043 16887 8044
* 59 16887
* 69 15625
* 1 15625
= 16972 16973
refl 16971
law 16975
subst 16974 59 64 8091 16976
= 1 16972
spec 84 16887 8096
subst 16978 16971 16965 16979 16976
subst 16968 16971 16969 16977 16980
subst 16968 16969 16889 16970 16981
* 17 8088
* 5 16983
* 112 7278
* 17 16985
= 16986 70
= 16985 1
* 8088 17
* 7278 1
* 5 335
= 16990 16991
spec 85 17 7849
spec 16992 17 16993
* 70 17
* 148 112
= 16996 6254
spec 9466 1 9467
refl 16995
law 16999
subst 16997 70 8088 16998 17000
= 1 16996
spec 15858 1 15859
spec 7817 17 17003
subst 17002 16995 16983 17004 17000
subst 16988 16995 16989 17001 17005
subst 16988 16989 16964 16994 17006
refl 16984
law 17008
subst 16987 16983 16964 17007 17009
spec 9475 8088 9476
subst 16963 16984 16965 17010 17011
subst 16963 16965 16889 16982 17012
refl 16960
law 17014
subst 16962 16954 16889 17013 17015
+ 1 16957
= 16958 17017
spec 53 7990 2903
refl 16955
law 17020
subst 17018 15918 7990 17019 17021
subst 16959 16960 16948 17016 17022
* 8053 313
+ 16956 8056
= 17024 17025
* 15645 8
* 15645 5
+ 17028 15852
= 17027 17029
all 17030
spec 74 7990 2903
spec 17031 51 17032
spec 17026 8088 17033
subst 16947 16955 16948 17023 17034
subst 16947 16948 16904 16953 17035
refl 16944
law 17037
subst 16946 16938 16904 17036 17038
+ 1 16941
= 16942 17040
= 16940 1
* 51 51
* 51 8088
+ 17043 17044
* 51 7278
+ 17043 17046
= 17047 1
+ 51 17044
+ 51 17046
= 17050 313
spec 56 8088 2903
refl 17049
law 17053
subst 17051 17044 8088 17052 17054
+ 1 17046
= 17047 17056
spec 56 51 2903
refl 17045
law 17059
subst 17057 17043 51 17058 17060
subst 17048 17049 16898 17055 17061
* 51 313
+ 17043 55
= 17063 17064
spec 7971 51 7972
spec 17065 8088 17066
subst 17042 17045 16898 17062 17067
refl 16939
law 17069
subst 17041 16937 16898 17068 17070
subst 16943 16944 16905 17039 17071
* 16900 1
+ 55 8056
= 17073 17074
spec 6234 7990 6235
spec 17075 16898 17076
subst 16903 16939 16905 17072 17077
subst 16903 16905 16892 16936 17078
* 16897 480
* 16900 16881
= 17081 17073
= 16881 1
+ 8088 51
+ 1 7278
= 16917 17085
spec 15 8088 2903
spec 17086 51 17087
s 8088
+ 7278 51
= 1 17090
= 17090 1
+ 8088 0
s 17093
+ 7278 0
s 17095
= 17096 193
add0 8088
law 17098
refl 17094
law 17100
subst 17097 17093 8088 17099 17101
addS 8088 0
law 17103
subst 17092 17094 17089 17102 17104
refl 17084
law 17106
subst 17091 17084 17089 17105 17107
= 16881 193
refl 480
law 17110
subst 17109 70 8088 16998 17111
subst 17083 17089 17084 17108 17112
subst 17083 17084 16898 17088 17113
refl 17080
law 17115
subst 17082 480 16898 17114 17116
* 1 16881
= 16894 17118
= 16893 1
+ 7990 51
spec 16951 51 16952
s 7990
+ 8053 51
= 1 17124
= 17124 1
+ 7990 0
s 17127
+ 8053 0
s 17129
= 17130 193
add0 7990
law 17132
refl 17128
law 17134
subst 17131 17127 7990 17133 17135
addS 7990 0
law 17137
subst 17126 17128 17123 17136 17138
refl 17121
law 17140
subst 17125 17121 17123 17139 17141
= 16893 193
refl 485
law 17144
subst 17143 69 7990 9468 17145
subst 17120 17123 17121 17142 17146
subst 17120 17121 16897 17122 17147
refl 486
law 17149
subst 17119 485 16897 17148 17150
subst 16896 17080 16899 17117 17151
subst 16896 16899 16892 17079 17152
subst 16895 486 16892 17153 17150
+ 16891 51
+ 7278 8053
+ 16906 17156
+ 17157 51
= 17158 1
+ 51 16890
+ 16889 17160
+ 16906 313
+ 51 16915
= 17162 17163
* 17 15648
+ 17165 8
+ 17165 1
+ 5 17167
= 17166 17168
all 17169
spec 34 16889 2903
spec 17170 51 17171
spec 17164 16890 17172
+ 16890 51
+ 16889 17174
+ 17156 51
+ 16906 17176
= 17177 16915
= 17176 1
+ 8088 16897
+ 7278 313
= 17181 16932
spec 16924 51 16925
spec 17182 7990 17183
+ 8088 17121
+ 7278 17124
= 17186 16917
refl 17185
law 17188
subst 17187 17121 16897 17122 17189
+ 17156 1
+ 7278 16949
= 17191 17192
+ 7325 5
+ 17194 1
= 17195 16920
all 17196
spec 23 8088 2903
spec 17197 7990 17198
spec 17193 51 17199
subst 17179 17185 17180 17190 17200
subst 17179 17180 17160 17184 17201
refl 17175
law 17203
subst 17178 17174 17160 17202 17204
+ 17157 1
+ 16906 17191
= 17206 17207
+ 17165 5
+ 17209 1
= 17210 17166
all 17211
spec 23 16889 2903
spec 17212 16890 17213
spec 17208 51 17214
subst 17159 17175 17161 17205 17215
subst 17159 17161 16892 17173 17216
s 16891
= 1 17158
+ 16891 0
s 17220
+ 17157 0
s 17222
= 17223 193
add0 16891
law 17225
refl 17221
law 17227
subst 17224 17220 16891 17226 17228
addS 16891 0
law 17230
subst 17159 17221 17218 17229 17231
refl 17155
law 17233
subst 17219 17155 17218 17232 17234
= 16885 193
= 16884 1
* 1 7990
+ 17238 5
+ 1 17239
* 17 17240
* 5 8053
+ 17242 17
+ 5 17243
* 112 17244
= 17245 1
* 17 17239
+ 70 17247
* 112 17243
+ 148 17249
= 17250 1
+ 8088 17247
+ 7278 17249
= 17253 16917
= 17249 1
* 17 17238
+ 17256 69
* 112 17242
+ 17258 430
= 17259 1
+ 16889 69
+ 16906 430
= 17262 16915
refl 17261
law 17264
subst 17263 69 7990 9468 17265
+ 1 430
= 17259 17267
= 17258 1
* 17 7990
* 1 17270
* 5 16274
= 17272 59
= 16274 1
* 7990 17
spec 9475 17 9476
* 69 17
= 16280 6254
refl 17277
law 17279
subst 17278 69 7990 9468 17280
= 1 16280
* 430 1
* 112 70
= 17283 17284
spec 15858 5 15859
spec 17285 17 17286
subst 17282 17277 17270 17287 17280
subst 17274 17277 17275 17281 17288
subst 17274 17275 16888 17276 17289
refl 17271
law 17291
subst 17273 17270 16888 17290 17292
* 8088 7990
spec 16992 7990 16993
* 70 7990
* 148 8053
= 17297 15624
refl 17296
law 17299
subst 17298 70 8088 16998 17300
= 1 17297
spec 7817 7990 17003
subst 17302 17296 17256 17303 17300
subst 17269 17296 17294 17301 17304
subst 17269 17294 17271 17295 17305
subst 17269 17271 16889 17293 17306
refl 17257
law 17308
subst 17268 17256 16889 17307 17309
subst 17260 17261 16904 17266 17310
+ 17242 1
* 112 17312
+ 17258 335
= 17313 17314
spec 15825 17238 15826
spec 17315 5 17316
subst 17255 17257 16904 17311 17317
refl 17252
law 17319
subst 17254 17247 16904 17318 17320
+ 1 17249
= 17250 17322
refl 17248
law 17324
subst 17323 70 8088 16998 17325
subst 17251 17252 16910 17321 17326
spec 15825 1 15826
spec 8523 17239 17328
subst 17246 17248 16910 17327 17329
subst 17246 16910 16891 16927 17330
= 16884 335
= 16883 1
+ 17239 1
+ 17243 5
= 17335 1
+ 17238 13
+ 17242 8
+ 5 17312
= 17338 17339
* 17 15645
+ 17341 8
+ 17341 1
+ 5 17343
= 17342 17344
all 17345
spec 34 17238 2903
spec 17346 1 17347
spec 17340 5 17348
+ 17238 8
+ 17242 18
= 17351 17312
refl 17350
law 17353
subst 17352 8 13 15229 17354
+ 17243 1
+ 17242 25
= 17356 17357
+ 17341 5
+ 17359 1
= 17360 17342
all 17361
spec 23 17238 2903
spec 17362 5 17363
spec 17358 1 17364
subst 17336 17350 17337 17355 17365
subst 17336 17337 17240 17349 17366
= 16883 13
= 16882 1
* 5 16898
* 17 16901
= 17371 1
+ 5 17238
spec 14412 17238 14413
* 5 8088
+ 4766 17375
* 17 7278
+ 15063 17377
= 17378 1
+ 5 17375
+ 17 17377
= 17381 25
= 17377 1
* 64 17
spec 8043 17 8044
* 59 17
* 69 112
= 17387 6254
refl 17386
law 17389
subst 17388 59 64 8091 17390
= 1 17387
spec 84 17 8096
subst 17392 17386 17375 17393 17390
subst 17383 17386 17384 17391 17394
subst 17383 17384 17238 17385 17395
refl 17380
law 17397
subst 17382 17375 17238 17396 17398
+ 1 17377
= 17378 17400
refl 17376
law 17402
subst 17401 4766 5 15081 17403
subst 17379 17380 17373 17399 17404
spec 15088 8088 15089
subst 17372 17376 17373 17405 17406
subst 17372 17373 17239 17374 17407
= 16882 70
refl 481
law 17410
subst 17409 480 16898 17114 17411
subst 17369 17370 17239 17408 17412
refl 482
law 17414
subst 17368 481 17239 17413 17415
subst 17333 17334 17240 17367 17416
refl 483
law 17418
subst 17332 482 17240 17417 17419
subst 17237 17241 16891 17331 17420
refl 484
law 17422
subst 17236 483 16891 17421 17423
subst 16886 17218 17155 17235 17424
subst 16886 17155 16892 17217 17425
subst 16886 16892 486 17154 17426
gen 17427
gen 17428
gen 17429
mp 490 16880 17430
intro 17431
* 11790 5
* 12400 1
s 17434
= 17433 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
= 58 446
imp 17443 89
all 17444
spec 13175 193 2903
spec 317 1 2903
mp 317 17446 17447
imp 710 186
imp 13031 17449
spec 16548 17 16549
spec 17450 112 17451
+ 193 5
= 17453 17
spec 499 5 2903
+ 6 17
= 17456 1
+ 51 13
+ 168 5
= 1 17459
= 17459 1
+ 3154 5
= 17462 1
+ 51 18
= 17464 313
refl 5809
law 17466
subst 17465 8 13 15229 17467
+ 3154 1
+ 51 25
= 17469 17470
spec 5811 5 5812
spec 17471 1 17472
subst 17463 5809 17458 17468 17473
= 17459 13
= 168 1
+ 5 51
spec 14412 51 14413
+ 17 51
= 1 17479
= 17479 1
s 4503
s 4505
= 17483 193
refl 17482
law 17485
subst 17484 4503 5 4761 17486
addS 5 0
law 17488
subst 17481 17482 6 17487 17489
refl 17477
law 17491
subst 17480 17477 6 17490 17492
subst 17476 17477 3143 17478 17493
refl 7
law 17495
subst 17475 6 3143 17494 17496
subst 17461 5808 17458 17474 17497
subst 17460 7 17458 17498 17496
+ 313 5
spec 5811 1 5812
spec 5810 5 17501
= 17456 42
= 6 1
+ 1 51
spec 15 1 2903
spec 14 51 17506
= 1 17477
= 17477 1
+ 1 0
s 17510
= 17482 193
add0 1
law 17513
refl 17511
law 17515
subst 17512 17510 1 17514 17516
addS 1 0
law 17518
subst 17509 17511 193 17517 17519
refl 17505
law 17521
subst 17508 17505 193 17520 17522
subst 17504 17505 313 17507 17523
refl 17453
law 17525
subst 17503 193 313 17524 17526
subst 17457 17500 17458 17502 17527
subst 17457 17458 7 17499 17528
subst 17457 7 17 2903 17529
mp 17454 17455 17530
intro 17531
mp 501 17452 17532
mp 1311 17533 2903
mp 4190 17448 17534
* 13329 5
s 16803
= 17536 17537
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
* 11790 1
* 11789 11789
* 11789 17546
s 17547
= 17545 17548
imp 17549 89
all 17550
= 313 11789
imp 17552 89
all 17553
imp 17554 89
spec 428 458 2903
spec 10782 446 10783
mp 10772 17557 10785
mp 13222 17558 2903
mp 17555 17556 17559
* 638 765
s 17561
* 17562 5
s 16788
= 17563 17564
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
* 636 17
* 636 13328
* 17572 17573
+ 17574 5
* 13329 17575
= 17576 17537
imp 17577 89
all 17578
imp 17579 89
* 380 11789
* 10290 17581
+ 17582 1
spec 17569 17583 2903
* 11790 17583
* 12400 17582
s 17586
= 17585 17587
spec 17578 17582 2903
= 17576 1
* 11790 17582
+ 17591 17545
* 13329 17574
+ 17593 17536
= 17594 1
+ 17591 17548
* 13328 13328
* 13328 17597
s 17598
+ 17593 17599
= 17600 1
* 591 17582
s 17602
+ 17591 17603
* 12338 17574
s 17605
+ 17593 17606
= 17607 1
+ 11790 591
* 17609 17582
s 17610
+ 13329 12338
* 17612 17574
s 17613
* 1 17574
s 17615
= 17614 17616
= 1 12429
= 12429 1
+ 380 168
* 17620 590
s 17621
+ 636 380
* 17623 597
s 17624
= 17625 1
+ 11789 591
s 17627
= 1 17612
+ 13329 1
+ 13328 1
s 17631
= 17630 17632
spec 11 11789 2903
spec 17633 591 17634
refl 17609
law 17636
subst 17629 17609 17628 17635 17637
= 17625 193
* 17623 1
+ 646 385
= 17640 17641
+ 638 5
* 17643 1
+ 4903 59
= 17644 17645
all 17646
spec 80 380 2903
spec 17647 168 17648
spec 17642 590 17649
refl 17622
law 17651
subst 17639 17621 17627 17650 17652
subst 17626 17628 17609 17638 17653
s 6189
= 12429 17655
s 1446
= 1 17623
addS 380 17
law 17659
refl 17620
law 17661
subst 17658 17620 17657 17660 17662
= 638 193
+ 636 112
= 1 17665
refl 1446
law 17667
subst 17666 1446 127 2903 17668
subst 17664 127 1446 17669 3102
subst 3056 17657 17620 17663 17670
refl 12400
law 17672
subst 17656 636 17620 17671 17673
subst 17619 17622 17609 17654 17674
subst 17618 12400 17609 17675 17673
refl 17611
law 17677
subst 17617 17609 12400 17676 17678
+ 17591 17602
s 17680
+ 17593 17605
s 17682
= 17683 193
= 1 17613
* 17612 1
* 13329 1
* 12338 1
+ 17687 17688
= 17686 17689
+ 17562 5
* 17691 1
* 17562 1
+ 17693 59
= 17692 17694
all 17695
spec 80 11790 2903
spec 17696 591 17697
spec 17690 17582 17698
refl 17610
law 17700
subst 17685 17610 17680 17699 17701
refl 17681
law 17703
subst 17684 17680 17610 17702 17704
addS 17591 17602
law 17706
subst 17608 17681 17611 17705 17707
subst 17608 17611 17587 17679 17708
+ 17593 193
= 17600 17710
= 1 17605
= 17605 1
* 168 10290
* 590 17581
* 17714 17715
* 597 17573
* 1 17717
= 17718 17598
* 380 17572
= 1 17720
= 17720 1
* 380 278
* 636 11552
= 17724 646
refl 17723
law 17726
subst 17725 278 590 2903 17727
+ 17242 7278
+ 7990 17729
+ 5 17730
= 1 17724
= 17724 1
+ 5 7990
* 2945 17734
* 3057 15628
= 17736 1
+ 17734 17729
+ 15628 1
+ 17 16949
= 17739 17740
spec 14969 7990 14970
spec 17741 17729 17742
* 51 17734
* 112 17734
+ 17744 17745
* 51 15628
* 127 15628
+ 17747 17748
= 17749 1
+ 17734 17745
+ 15628 17748
= 17752 17739
= 17748 1
+ 7278 17242
+ 1 7325
= 16921 17756
spec 15 7278 2903
spec 17757 17242 17758
* 112 7990
+ 148 17760
* 127 8053
+ 146 17762
= 17763 1
+ 7278 17760
+ 7325 17762
= 17766 16921
= 17762 1
* 5 430
* 17 10019
= 17770 70
refl 17769
law 17772
subst 17771 430 8053 15981 17773
* 7278 17
* 7325 1
* 17 7793
= 17776 17777
spec 7818 112 7819
spec 17778 17 17779
* 148 17
* 146 112
= 17782 6254
refl 17781
law 17784
subst 17783 148 7278 16313 17785
= 1 17782
* 146 1
* 127 70
= 17788 17789
spec 7778 5 7779
spec 17790 17 17791
subst 17787 17781 17760 17792 17785
subst 17768 17781 17775 17786 17793
subst 17768 17775 17769 17780 17794
subst 17768 17769 17242 17774 17795
refl 17765
law 17797
subst 17767 17760 17242 17796 17798
+ 1 17762
= 17763 17800
refl 17761
law 17802
subst 17801 148 7278 16313 17803
subst 17764 17765 17755 17799 17804
* 127 25
+ 146 7793
= 17806 17807
* 446 8
+ 7774 7852
= 17809 17810
all 17811
spec 74 112 2903
spec 17812 5 17813
spec 17808 7990 17814
subst 17754 17761 17755 17805 17815
subst 17754 17755 17729 17759 17816
refl 17751
law 17818
subst 17753 17745 17729 17817 17819
+ 1 17748
= 17749 17821
= 17747 1
* 51 7990
+ 244 17824
+ 6156 16358
= 17826 1
+ 5 17824
+ 17 16358
= 17829 25
spec 56 7990 2903
refl 17828
law 17832
subst 17830 17824 7990 17831 17833
+ 1 16358
= 17826 17835
refl 17825
law 17837
subst 17836 244 5 8148 17838
subst 17827 17828 17734 17834 17839
spec 16378 7990 16379
subst 17823 17825 17734 17840 17841
refl 17746
law 17843
subst 17822 17744 17734 17842 17844
subst 17750 17751 17738 17820 17845
spec 16473 17734 16474
subst 17737 17746 17738 17846 17847
subst 17737 17738 17731 17743 17848
* 2945 278
* 3057 11552
= 17851 16471
= 11552 1
* 3154 5
* 2945 17
= 17855 1
+ 244 69
+ 6156 430
= 17858 1
+ 5 69
+ 17 430
= 17861 25
refl 17860
law 17863
subst 17862 69 7990 9468 17864
= 17858 17267
refl 17857
law 17867
subst 17866 244 5 8148 17868
subst 17859 17860 17734 17865 17869
= 16452 16455
spec 6234 17 6235
spec 17871 5 17872
subst 17856 17857 17734 17870 17873
= 11552 8088
= 380 1
spec 12846 51 12847
= 1 2966
= 2966 1
= 2975 193
add0 17
law 17881
refl 17483
law 17883
subst 17880 4505 17 17882 17884
addS 17 0
law 17886
subst 17879 17483 168 17885 17887
refl 17479
law 17889
subst 17878 17479 168 17888 17890
subst 17876 17479 3154 17877 17891
refl 278
law 17893
subst 17875 168 3154 17892 17894
subst 17853 17854 17734 17874 17895
refl 17850
law 17897
subst 17852 278 17734 17896 17898
* 1 11552
= 17724 17900
subst 17901 380 2945 2990 17727
subst 17733 17850 17735 17899 17902
subst 17733 17735 17731 17849 17903
subst 17732 17723 17731 17904 17727
+ 5 7278
* 3154 17906
+ 17 7325
* 2945 17908
= 17909 1
+ 7990 17242
+ 17906 17911
+ 8053 17341
+ 17908 17913
= 17914 1
+ 7278 17911
+ 5 17916
+ 7325 17913
+ 17 17918
= 17919 25
= 17918 1
+ 7990 17755
+ 7325 17341
+ 8053 17923
= 17924 16949
refl 17922
law 17926
subst 17925 17755 17729 17759 17927
+ 7325 16949
+ 8053 16921
= 17929 17930
+ 7280 8
+ 7280 1
+ 5 17933
= 17932 17934
all 17935
spec 34 7278 2903
spec 17936 7990 17937
spec 17931 17242 17938
subst 17921 17922 17730 17928 17939
refl 17917
law 17941
subst 17920 17916 17730 17940 17942
+ 17908 1
+ 17 16921
= 17944 17945
spec 14969 7278 14970
spec 17946 17911 17947
subst 17915 17917 17731 17943 17948
* 51 17906
* 17 17906
+ 17950 17951
* 51 17908
* 112 17908
+ 17953 17954
= 17955 1
+ 17906 17951
+ 17908 17954
= 17958 17944
= 17954 1
+ 69 17377
* 112 7325
+ 430 17962
= 17963 1
+ 7990 17377
+ 8053 17962
= 17966 16949
= 17962 1
* 7990 112
spec 9475 112 9476
* 430 127
= 17971 7894
refl 17387
law 17973
subst 17972 69 7990 9468 17974
= 1 17971
spec 17285 112 17286
subst 17976 17387 17377 17977 17974
subst 17968 17387 17969 17975 17978
subst 17968 17969 17242 17970 17979
refl 17965
law 17981
subst 17967 17377 17242 17980 17982
+ 1 17962
= 17963 17984
refl 17961
law 17986
subst 17985 69 7990 9468 17987
subst 17964 17965 17911 17983 17988
* 112 25
+ 430 335
= 17990 17991
spec 15825 5 15826
spec 17992 7278 17993
subst 17960 17961 17911 17989 17994
refl 17957
law 17996
subst 17959 17951 17911 17995 17997
+ 1 17954
= 17955 17999
= 17953 1
+ 244 17046
* 51 7325
+ 6156 18003
= 18004 1
+ 5 17046
+ 17 18003
= 18007 25
spec 56 7278 2903
refl 18006
law 18010
subst 18008 17046 7278 18009 18011
+ 1 18003
= 18004 18013
refl 18002
law 18015
subst 18014 244 5 8148 18016
subst 18005 18006 17906 18012 18017
spec 16378 7278 16379
subst 18001 18002 17906 18018 18019
refl 17952
law 18021
subst 18000 17950 17906 18020 18022
subst 17956 17957 17912 17998 18023
spec 17871 17906 17872
subst 17910 17952 17912 18024 18025
subst 17910 17912 17731 17949 18026
* 3154 10290
* 2945 17572
= 18029 16452
= 17572 1
* 2945 5
* 3057 17
= 18033 1
+ 244 148
+ 6156 146
= 18036 1
+ 5 148
+ 17 146
= 18039 25
refl 18038
law 18041
subst 18040 148 7278 16313 18042
+ 1 146
= 18036 18044
refl 18035
law 18046
subst 18045 244 5 8148 18047
subst 18037 18038 17906 18043 18048
spec 16473 5 16474
subst 18034 18035 17906 18049 18050
= 17572 8088
refl 10290
law 18053
subst 18052 380 2945 2990 18054
subst 18031 18032 17906 18051 18055
refl 18028
law 18057
subst 18030 10290 17906 18056 18058
* 1 17572
= 17720 18060
refl 17714
law 18062
subst 18061 168 3154 17892 18063
subst 17722 18028 17907 18059 18064
subst 17722 17907 17731 18027 18065
subst 17722 17731 17723 17905 18066
subst 17722 17723 11789 17728 18067
subst 17721 17714 11789 18068 18063
* 13328 1
= 18070 17598
= 1 17717
= 17717 1
* 590 380
* 18074 11789
* 597 636
* 18076 13328
* 1 13328
= 18077 18078
spec 6190 380 6191
refl 18075
law 18081
subst 18079 18074 11789 18080 18082
= 1 18077
* 18076 1
* 597 646
= 18085 18086
spec 8262 380 8263
spec 18087 11789 18088
subst 18084 18075 17715 18089 18082
subst 18073 18075 17546 18083 18090
refl 17715
law 18092
subst 18072 17715 17546 18091 18093
refl 17547
law 18095
subst 18071 17546 17715 18094 18096
subst 17719 11789 17714 18069 18097
* 17572 1
* 12338 18099
* 17720 6188
= 18100 18101
* 12384 59
* 643 8373
= 18103 18104
all 18105
* 6129 59
* 952 70
= 18107 18108
all 18109
all 18110
spec 436 168 2903
spec 18111 590 18112
spec 18106 10290 18113
spec 18102 17581 18114
subst 17713 17716 17547 18098 18115
refl 17602
law 18117
subst 17712 17602 17547 18116 18118
refl 17596
law 18120
subst 17711 17547 17602 18119 18121
subst 17601 17604 17587 17709 18122
+ 17593 1
= 17594 18124
refl 17592
law 18126
subst 18125 17545 17548 2903 18127
subst 17595 17596 17587 18123 18128
+ 17574 1
* 13329 18130
+ 17593 17687
= 18131 18132
* 17562 8
+ 17563 17693
= 18134 18135
all 18136
spec 74 11790 2903
spec 18137 17582 18138
spec 18133 1 18139
subst 17590 17592 17587 18129 18140
mp 17588 17589 18141
intro 18142
mp 17580 17584 18143
intro 18144
mp 17571 2903 18145
intro 18146
gen 18147
mp 17551 17560 18148
intro 18149
dne 18150
mp 17544 2903 18151
intro 18152
gen 18153
mp 17445 17535 18154
intro 18155
dne 18156
mp 17442 2903 18157
intro 18158
gen 18159
mp 233 2903 18160
intro 18161
dne 18162
intro 18163
intro 18164
intro 18165
intro 18166
gen 18167
gen 18168
gen 18169
gen 18170
mp 479 17432 18171
intro 18172
* 10019 69
= 18174 1
* 112 83
* 112 69
* 127 18177
= 18178 1
* 112 8042
* 146 148
= 1 18181
spec 17790 70 17791
refl 432
law 18184
subst 18182 432 18180 18183 18185
= 18178 7793
= 18177 1
* 17 148
= 1 18189
= 18189 1
= 18189 70
refl 8042
law 18193
subst 18192 70 8088 16998 18194
subst 18191 17375 17238 17396 18195
subst 18190 8042 17238 18196 18194
* 17 64
= 17760 1
* 1 69
= 17769 59
refl 18200
law 18202
subst 18201 69 7990 9468 18203
* 8088 5
spec 16992 5 16993
* 70 5
= 17781 8088
refl 18207
law 18209
subst 18208 70 8088 16998 18210
= 1 17781
spec 7817 5 17003
subst 18212 18207 18198 18213 18210
subst 18199 18207 18205 18211 18214
subst 18199 18205 18200 18206 18215
subst 18199 18200 17238 18204 18216
= 18177 335
refl 83
law 18219
subst 18218 59 64 8091 18220
subst 18188 18198 17238 18217 18221
subst 18188 17238 8042 18197 18222
refl 18176
law 18224
subst 18187 83 8042 18223 18225
subst 18179 18180 432 18186 18226
spec 16289 59 16290
subst 18175 18176 432 18227 18228
gen 18229
gen 18230
gen 18231
gen 18232
mp 437 18173 18233
intro 18234
spec 419 1 2903
mp 326 18236 2903
* 17 16887
s 18238
= 979 18239
imp 18240 89
all 18241
imp 18242 89
s 59
* 6 18244
= 18245 423
spec 18241 18244 2903
s 64
* 193 18248
* 1 1
* 1 18250
s 18251
= 18249 18252
subst 3949 5 193 2903 4219
* 6 5
s 18255
* 12026 18256
= 18257 1
+ 18250 18251
+ 18250 18259
+ 18250 18260
+ 1 18261
+ 1 18262
+ 1 18263
+ 51 18264
+ 51 18265
* 193 193
* 193 18267
s 18268
* 6 6
* 6 18270
s 18271
= 1 18272
= 18272 1
+ 18265 51
+ 421 422
+ 421 18276
+ 421 18277
+ 5 18278
+ 5 18279
+ 5 18280
+ 51 18281
+ 18282 51
= 18283 1
+ 18264 51
+ 51 18285
+ 18281 51
+ 51 18287
= 18288 313
= 18287 1
+ 51 18263
+ 1 18291
spec 16408 18263 16410
+ 18263 51
+ 1 18294
+ 18280 51
+ 5 18296
= 18297 8
= 18296 1
+ 51 18262
+ 1 18300
spec 16408 18262 16410
+ 18262 51
+ 1 18303
+ 18279 51
+ 5 18305
= 18306 8
= 18305 1
+ 51 18261
+ 1 18309
spec 16408 18261 16410
+ 18261 51
+ 1 18312
+ 18278 51
+ 5 18314
= 18315 8
= 18314 1
+ 51 18260
+ 18250 18318
+ 421 313
+ 421 1
+ 51 18321
= 18320 18322
+ 16887 8
+ 16887 1
+ 5 18325
= 18324 18326
all 18327
spec 34 18250 2903
spec 18328 51 18329
spec 18323 18260 18330
+ 18260 51
+ 18250 18332
+ 18277 51
+ 421 18334
= 18335 18321
= 18334 1
+ 51 18259
+ 18250 18338
spec 18323 18259 18330
+ 18259 51
+ 18250 18341
+ 18276 51
+ 421 18343
= 18344 18321
= 18343 1
+ 51 18251
+ 18250 18347
spec 18323 18251 18330
+ 18251 51
+ 18250 18350
+ 422 51
+ 421 18352
= 18353 18321
+ 422 1
+ 1 422
= 18355 18356
spec 15 18251 2903
spec 18357 51 18358
refl 18351
law 18360
subst 18354 18350 18347 18359 18361
+ 18276 1
+ 421 18355
= 18363 18364
+ 16887 5
+ 18366 1
= 18367 18324
all 18368
spec 23 18250 2903
spec 18369 18251 18370
spec 18365 51 18371
subst 18346 18351 18348 18362 18372
subst 18346 18348 18338 18349 18373
refl 18342
law 18375
subst 18345 18341 18338 18374 18376
+ 18277 1
+ 421 18363
= 18378 18379
spec 18369 18259 18370
spec 18380 51 18381
subst 18337 18342 18339 18377 18382
subst 18337 18339 18318 18340 18383
refl 18333
law 18385
subst 18336 18332 18318 18384 18386
+ 18278 1
+ 421 18378
= 18388 18389
spec 18369 18260 18370
spec 18390 51 18391
subst 18317 18333 18319 18387 18392
subst 18317 18319 18309 18331 18393
refl 18313
law 18395
subst 18316 18312 18309 18394 18396
+ 18279 1
+ 5 18388
= 18398 18399
spec 22 18261 15010
spec 18400 51 18401
subst 18308 18313 18310 18397 18402
subst 18308 18310 18300 18311 18403
refl 18304
law 18405
subst 18307 18303 18300 18404 18406
+ 18280 1
+ 5 18398
= 18408 18409
spec 22 18262 15010
spec 18410 51 18411
subst 18299 18304 18301 18407 18412
subst 18299 18301 18291 18302 18413
refl 18295
law 18415
subst 18298 18294 18291 18414 18416
+ 18281 1
+ 5 18408
= 18418 18419
spec 22 18263 15010
spec 18420 51 18421
subst 18290 18295 18292 18417 18422
subst 18290 18292 18265 18293 18423
refl 18286
law 18425
subst 18289 18285 18265 18424 18426
+ 18282 1
+ 51 18418
= 18428 18429
spec 5811 18264 5812
spec 18430 51 18431
subst 18284 18286 18266 18427 18432
s 18265
= 1 18283
+ 18265 0
s 18436
+ 18282 0
s 18438
= 18439 193
add0 18265
law 18441
refl 18437
law 18443
subst 18440 18436 18265 18442 18444
addS 18265 0
law 18446
subst 18284 18437 18434 18445 18447
refl 18275
law 18449
subst 18435 18275 18434 18448 18450
= 18272 193
= 18271 1
+ 1 18250
+ 1 18454
+ 51 18455
* 313 18456
+ 5 421
+ 5 18458
+ 51 18459
* 3143 18460
= 18461 1
+ 1 18260
+ 18456 18463
+ 5 18277
+ 18460 18465
= 18466 1
+ 18455 18463
+ 51 18468
+ 18459 18465
+ 51 18470
= 18471 313
= 18470 1
+ 18454 18463
+ 1 18474
+ 18458 18465
+ 5 18476
= 18477 8
= 18476 1
+ 18250 18463
+ 1 18480
+ 421 18465
+ 5 18482
= 18483 8
+ 421 8
+ 5 18321
= 18485 18486
spec 18328 1 18329
spec 18487 18260 18488
refl 18481
law 18490
subst 18484 18480 18262 18489 18491
+ 18458 1
= 18493 18486
spec 22 18250 15010
spec 18494 18463 18495
subst 18479 18481 18263 18492 18496
refl 18475
law 18498
subst 18478 18474 18263 18497 18499
+ 18459 1
+ 5 18493
= 18501 18502
spec 22 18454 15010
spec 18503 18463 18504
subst 18473 18475 18264 18500 18505
refl 18469
law 18507
subst 18472 18468 18264 18506 18508
+ 18460 1
+ 51 18501
= 18510 18511
spec 5811 18455 5812
spec 18512 18463 18513
subst 18467 18469 18265 18509 18514
* 51 18456
* 1 18456
+ 18516 18517
* 51 18460
* 5 18460
+ 18519 18520
= 18521 1
+ 18456 18517
+ 18460 18520
= 18524 18510
= 18520 1
* 1 18455
+ 52 18527
* 5 18459
+ 4766 18529
= 18530 1
+ 1 18527
+ 5 18529
= 18533 8
= 18529 1
* 1 18454
+ 18250 18536
* 5 18458
+ 421 18538
= 18539 18321
* 5 8
+ 421 59
= 18541 18542
spec 73 1 15109
spec 18543 18250 18544
refl 18537
law 18546
subst 18540 18536 18259 18545 18547
spec 18543 18454 18544
subst 18535 18537 18260 18548 18549
refl 18532
law 18551
subst 18534 18527 18260 18550 18552
+ 1 18529
= 18530 18554
refl 18528
law 18556
subst 18555 52 1 4769 18557
subst 18531 18532 18463 18553 18558
spec 15123 18455 15124
subst 18526 18528 18463 18559 18560
refl 18523
law 18562
subst 18525 18517 18463 18561 18563
+ 1 18520
= 18521 18565
= 18519 1
* 51 18455
+ 17043 18568
* 51 18459
+ 17043 18570
= 18571 1
+ 51 18568
+ 51 18570
= 18574 313
= 18570 1
* 51 18454
+ 55 18577
* 51 18458
+ 244 18579
= 18580 1
+ 1 18577
+ 5 18579
= 18583 8
= 18579 1
* 51 18250
+ 55 18586
* 51 421
+ 244 18588
= 18589 1
+ 1 18586
+ 5 18588
= 18592 8
spec 56 18250 2903
refl 18591
law 18595
subst 18593 18586 18250 18594 18596
+ 1 18588
= 18589 18598
refl 18587
law 18600
subst 18599 55 1 8542 18601
subst 18590 18591 18454 18597 18602
spec 7971 1 7972
spec 7970 18250 18604
subst 18585 18587 18454 18603 18605
refl 18582
law 18607
subst 18584 18577 18454 18606 18608
+ 1 18579
= 18580 18610
refl 18578
law 18612
subst 18611 55 1 8542 18613
subst 18581 18582 18455 18609 18614
spec 7970 18454 18604
subst 18576 18578 18455 18615 18616
refl 18573
law 18618
subst 18575 18568 18455 18617 18619
+ 1 18570
= 18571 18621
refl 18569
law 18623
subst 18622 17043 51 17058 18624
subst 18572 18573 18456 18620 18625
spec 17065 18455 17066
subst 18567 18569 18456 18626 18627
refl 18518
law 18629
subst 18566 18516 18456 18628 18630
subst 18522 18523 18464 18564 18631
spec 6234 1 6235
spec 6233 18456 18633
subst 18462 18518 18464 18632 18634
subst 18462 18464 18265 18515 18635
* 313 18267
* 3143 18270
= 18638 6231
= 18270 1
* 313 313
* 3143 3143
= 18642 1
+ 313 18454
spec 5810 18454 17501
* 1 313
+ 17063 18646
* 51 3143
* 5 3143
+ 18648 18649
= 18650 1
+ 313 18646
+ 3143 18649
= 18653 5808
= 18649 1
+ 52 18250
+ 4766 421
+ 1 421
= 18657 18658
refl 18656
law 18660
subst 18659 52 1 4769 18661
spec 15123 1 15124
subst 18655 18656 18454 18662 18663
refl 18652
law 18665
subst 18654 18646 18454 18664 18666
+ 1 18649
= 18650 18668
= 18648 1
+ 17043 244
= 18671 1
+ 51 55
+ 51 244
= 18674 313
refl 18673
law 18676
subst 18675 55 1 8542 18677
+ 1 244
= 18671 18679
refl 17064
law 18681
subst 18680 17043 51 17058 18682
subst 18672 18673 313 18678 18683
spec 17065 1 17066
subst 18670 17064 313 18684 18685
refl 18647
law 18687
subst 18669 17063 313 18686 18688
subst 18651 18652 18644 18667 18689
spec 6233 313 18633
subst 18643 18647 18644 18690 18691
subst 18643 18644 18456 18645 18692
* 313 193
* 3143 6
= 18695 6231
refl 18694
law 18697
subst 18696 193 313 17524 18698
* 1 6
= 18270 18700
refl 18267
law 18702
subst 18701 193 313 17524 18703
subst 18640 18694 18641 18699 18704
subst 18640 18641 18456 18693 18705
refl 18637
law 18707
subst 18639 18267 18456 18706 18708
* 1 18270
= 18271 18710
refl 18268
law 18712
subst 18711 193 313 17524 18713
subst 18453 18637 18457 18709 18714
subst 18453 18457 18265 18636 18715
refl 18269
law 18717
subst 18452 18268 18265 18716 18718
subst 18274 18434 18275 18451 18719
subst 18274 18275 18266 18433 18720
subst 18273 18269 18266 18721 18718
+ 51 313
+ 51 18454
* 18723 18724
+ 51 3143
+ 51 18458
* 18726 18727
= 18728 1
+ 1 18463
+ 51 18730
+ 18724 18731
+ 5 18465
+ 51 18733
+ 18727 18734
= 18735 1
+ 18454 18731
+ 51 18737
+ 18458 18734
+ 51 18739
= 18740 313
= 18739 1
+ 18250 18731
+ 1 18743
+ 421 18734
+ 5 18745
= 18746 8
= 18745 1
+ 18250 18730
+ 51 18749
+ 421 18733
+ 51 18751
= 18752 313
= 18751 1
spec 18487 18463 18488
subst 18754 18481 18263 18492 18755
refl 18750
law 18757
subst 18753 18749 18263 18756 18758
spec 18323 18730 18330
subst 18748 18750 18291 18759 18760
refl 18744
law 18762
subst 18747 18743 18291 18761 18763
spec 18494 18731 18495
subst 18742 18744 18292 18764 18765
subst 18742 18292 18265 18293 18766
refl 18738
law 18768
subst 18741 18737 18265 18767 18769
+ 18727 1
+ 51 18493
= 18771 18772
spec 5811 18454 5812
spec 18773 18731 18774
subst 18736 18738 18266 18770 18775
* 51 18724
* 313 18724
+ 18777 18778
* 51 18727
* 3143 18727
+ 18780 18781
= 18782 1
+ 18724 18778
+ 18727 18781
= 18785 18771
= 18781 1
+ 1 18259
+ 18724 18788
+ 5 18276
+ 18727 18790
= 18791 1
+ 18454 18788
+ 51 18793
+ 18458 18790
+ 51 18795
= 18796 313
= 18795 1
+ 18250 18788
+ 1 18799
+ 421 18790
+ 5 18801
= 18802 8
spec 18487 18259 18488
refl 18800
law 18805
subst 18803 18799 18463 18804 18806
spec 18494 18788 18495
subst 18798 18800 18730 18807 18808
refl 18794
law 18810
subst 18797 18793 18730 18809 18811
spec 18773 18788 18774
subst 18792 18794 18731 18812 18813
* 1 18724
+ 18777 18815
* 5 18727
+ 18780 18817
= 18818 1
+ 18724 18815
+ 18727 18817
= 18821 18771
= 18817 1
+ 52 18536
+ 4766 18538
= 18825 1
+ 1 18536
+ 5 18538
= 18828 8
refl 18827
law 18830
subst 18829 18536 18259 18545 18831
+ 1 18538
= 18825 18833
refl 18824
law 18835
subst 18834 52 1 4769 18836
subst 18826 18827 18788 18832 18837
spec 15123 18454 15124
subst 18823 18824 18788 18838 18839
refl 18820
law 18841
subst 18822 18815 18788 18840 18842
+ 1 18817
= 18818 18844
= 18780 1
+ 17043 18577
+ 17043 18579
= 18848 1
+ 51 18577
+ 51 18579
= 18851 313
refl 18850
law 18853
subst 18852 18577 18454 18606 18854
= 18848 18610
refl 18847
law 18857
subst 18856 17043 51 17058 18858
subst 18849 18850 18724 18855 18859
spec 17065 18454 17066
subst 18846 18847 18724 18860 18861
refl 18816
law 18863
subst 18845 18777 18724 18862 18864
subst 18819 18820 18789 18843 18865
spec 6233 18724 18633
subst 18787 18816 18789 18866 18867
subst 18787 18789 18731 18814 18868
refl 18784
law 18870
subst 18786 18778 18731 18869 18871
+ 1 18781
= 18782 18873
refl 18779
law 18875
subst 18874 18777 18724 18862 18876
subst 18783 18784 18732 18872 18877
* 18726 1
+ 55 6231
= 18879 18880
spec 6234 313 6235
spec 18881 18724 18882
subst 18729 18779 18732 18878 18883
subst 18729 18732 18266 18776 18884
* 193 1
s 18886
* 18723 18887
* 18726 18256
= 18889 18879
= 18256 1
+ 18454 51
+ 18458 51
= 18893 1
+ 51 18250
+ 1 18895
spec 16408 18250 16410
+ 18250 51
+ 1 18898
+ 421 51
+ 5 18900
= 18901 8
= 18321 18658
spec 15 18250 2903
spec 18903 51 18904
refl 18899
law 18906
subst 18902 18898 18895 18905 18907
spec 18494 51 18495
subst 18894 18899 18896 18908 18909
subst 18894 18896 18724 18897 18910
s 18454
= 1 18893
+ 18454 0
s 18914
+ 18458 0
s 18916
= 18917 193
add0 18454
law 18919
refl 18915
law 18921
subst 18918 18914 18454 18920 18922
addS 18454 0
law 18924
subst 18894 18915 18912 18923 18925
refl 18892
law 18927
subst 18913 18892 18912 18926 18928
= 18256 193
= 18255 1
* 313 1
* 3143 5
= 18933 1
+ 55 18250
+ 244 421
= 18936 18658
refl 18935
law 18938
subst 18937 55 1 8542 18939
spec 6233 1 18633
subst 18934 18935 18454 18940 18941
= 18255 64
refl 18886
law 18944
subst 18943 193 313 17524 18945
subst 18931 18932 18454 18942 18946
refl 18887
law 18948
subst 18930 18886 18454 18947 18949
subst 18891 18912 18892 18929 18950
subst 18891 18892 18724 18911 18951
refl 18888
law 18953
subst 18890 18887 18724 18952 18954
* 1 18256
= 18257 18956
s 193
= 12026 1
+ 313 51
+ 3143 51
= 18961 1
+ 51 17505
+ 51 17477
= 18964 313
refl 18963
law 18966
subst 18965 17505 313 17507 18967
spec 5810 51 17501
subst 18962 18963 18723 18968 18969
s 313
= 1 18961
+ 313 0
s 18973
+ 3143 0
s 18975
= 18976 193
add0 313
law 18978
refl 18974
law 18980
subst 18977 18973 313 18979 18981
addS 313 0
law 18983
subst 18962 18974 18971 18982 18984
refl 18960
law 18986
subst 18972 18960 18971 18985 18987
= 12026 193
refl 18958
law 18990
subst 18989 193 313 17524 18991
subst 18959 18971 18960 18988 18992
subst 18959 18960 18723 18970 18993
* 18958 18887
refl 18995
law 18996
subst 18957 18958 18723 18994 18997
subst 18258 18888 18725 18955 18998
subst 18258 18725 18266 18885 18999
subst 18258 18266 18269 18722 19000
subst 18253 193 5 18254 19001
mp 18246 18247 19002
intro 19003
mp 18243 2903 19004
intro 19005
gen 19006
mp 196 18237 19007
intro 19008
dne 19009
intro 19010
gen 19011
mp 429 18235 19012
intro 19013
spec 198 1 2903
spec 9384 1 9385
mp 326 19016 2903
subst 3325 1 0 2903 3334
mp 9382 19017 19018
intro 19019
mp 192 19015 19020
intro 19021
gen 19022
mp 420 19014 19023
intro 19024
imp 407 89
all 19026
= 13715 17
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 691 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
* 193 5
spec 397 19038 2903
spec 19037 17 19039
imp 699 89
all 19041
imp 19042 89
spec 19041 1 2903
imp 13722 699
* 459 1
+ 19046 5
= 19047 590
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
imp 11517 19052
imp 19053 89
imp 19054 11526
all 19055
= 400 597
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 268 19061
imp 19062 89
= 597 270
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
imp 268 19068
imp 19069 89
imp 19063 19070
all 19071
all 19072
spec 411 112 2903
spec 19073 17 19074
spec 19056 5 19075
spec 19045 1 19076
mp 407 19077 2903
mp 277 19044 19078
intro 19079
mp 19043 2903 19080
intro 19081
gen 19082
mp 19027 19040 19083
intro 19084
dne 19085
gen 19086
gen 19087
gen 19088
mp 418 19025 19089
intro 19090
mp 406 2903 13861
intro 19092
dne 19093
mp 268 2903 19094
mp 404 2903 2903
intro 19096
intro 19097
mp 406 2903 19098
intro 19099
dne 19100
spec 542 1 2903
= 1 13874
subst 19103 400 127 2903 13882
subst 10253 400 270 13883 19104
mp 271 19102 19105
intro 19106
mp 544 2903 19107
intro 19108
gen 19109
mp 403 19101 19110
intro 19111
dne 19112
mp 274 19095 19113
intro 19114
intro 19115
gen 19116
gen 19117
gen 19118
gen 19119
mp 412 19091 19120
intro 19121
= 386 168
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
imp 384 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 396 19132
all 19133
= 7 168
imp 19135 89
all 19136
imp 19137 89
+ 979 5
= 19139 0
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
imp 19138 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
ind 396
+ 58 0
= 19151 0
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
imp 317 19156
imp 19157 89
spec 19147 0 2903
mp 317 2903 17447
* 193 0
+ 19161 0
= 19162 0
spec 19153 0 2903
* 6 0
+ 19165 0
= 19166 1
mul0 193
law 19168
add0 19161
law 19170
subst 19167 19161 0 19169 19171
mp 19163 19164 19172
intro 19173
mp 19155 19160 19174
intro 19175
mp 19158 19159 19176
intro 19177
mp 19149 19150 19178
+ 646 5
= 19180 380
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 4264 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
mp 390 2903 2903
intro 19191
intro 19192
mp 392 2903 19193
intro 19194
dne 19195
+ 4903 5
= 19197 636
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 3111 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
= 6 380
imp 19208 89
= 11729 636
imp 19210 89
all 19211
imp 19212 89
+ 646 168
= 19214 380
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
imp 19213 19219
imp 19220 89
spec 19205 6 2903
imp 17476 89
= 11734 5
imp 19224 89
all 19225
imp 19226 89
imp 19223 19227
imp 3231 19228
spec 210 6 2903
spec 19229 380 19230
mp 13048 19231 2903
mp 19209 19232 2903
mp 19213 2903 19233
+ 385 6
= 19235 168
spec 19216 1 2903
+ 643 168
= 19238 1
s 386
s 13904
= 19241 193
refl 19240
law 19243
subst 19242 386 17 2903 19244
addS 385 5
law 19246
subst 19239 19240 168 19245 19247
mp 19236 19237 19248
intro 19249
mp 19218 19234 19250
intro 19251
mp 19221 19222 19252
intro 19253
mp 19207 2903 19254
intro 19255
+ 646 0
= 19257 380
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 10776 19262
imp 19263 89
spec 19205 0 2903
spec 317 112 2903
mp 10776 2903 19266
* 380 193
+ 19268 0
= 19269 168
spec 19259 193 2903
+ 14315 0
= 19272 1
+ 385 380
= 14160 1
+ 64 1
+ 64 168
= 19276 19277
= 1 168
refl 6
law 19280
subst 19279 6 380 2903 19281
subst 2943 380 6 19282 2993
+ 58 6
refl 19284
law 19285
subst 19278 6 380 19283 19286
subst 19275 19235 168 19248 19287
mulS 380 1
law 19289
add0 19268
law 19291
subst 19273 19268 19274 19290 19292
subst 19273 19274 168 19288 19293
mp 19270 19271 19294
intro 19295
mp 19261 19267 19296
intro 19297
mp 19264 19265 19298
intro 19299
mp 19207 2903 19300
intro 19301
mp 19209 19256 19302
intro 19303
dne 19304
mp 19207 2903 19305
intro 19306
gen 19307
mp 389 19196 19308
intro 19309
dne 19310
intro 19311
mp 392 2903 14051
intro 19313
dne 19314
mp 384 19312 19315
mp 19190 2903 19316
intro 19317
gen 19318
mp 395 2903 19319
intro 19320
dne 19321
intro 19322
gen 19323
mp 19134 19179 19324
gen 19325
mp 398 19122 19326
intro 19327
= 8 380
imp 19329 89
all 19330
imp 19331 89
imp 19332 365
imp 326 19333
all 19334
imp 19335 369
imp 19336 89
imp 19337 89
imp 326 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 377 19343
all 19344
imp 216 89
all 19346
imp 19347 89
imp 19348 365
imp 326 19349
all 19350
imp 19351 200
imp 19352 89
imp 19353 89
imp 326 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
ind 377
= 59 168
imp 19361 89
all 19362
imp 19363 89
imp 19348 19364
imp 326 19365
all 19366
imp 102 89
imp 19367 19368
imp 19369 89
imp 19370 89
imp 317 19371
imp 19372 89
spec 19357 193 2903
= 313 0
imp 19375 89
all 19376
imp 19377 89
spec 181 0 2903
imp 108 326
imp 322 19380
all 19381
spec 125 51 2903
spec 19382 1 19383
spec 19381 0 19384
mp 326 19385 2903
mp 19348 19386 2903
mp 19378 19379 19387
intro 19388
dne 19389
intro 19390
intro 19391
gen 19392
mp 19367 2903 19393
mp 102 19394 13697
intro 19395
mp 19370 19160 19396
intro 19397
mp 19373 19374 19398
intro 19399
mp 19359 19360 19400
= 8 636
imp 19402 89
all 19403
imp 19404 89
imp 19405 365
imp 326 19406
all 19407
imp 710 89
imp 19408 19409
imp 19410 89
imp 19411 89
imp 326 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
* 5 168
= 313 19418
imp 19419 89
all 19420
imp 19421 89
* 17 380
= 59 19423
imp 19424 89
all 19425
imp 19426 89
imp 19332 19427
imp 326 19428
all 19429
= 113 19418
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
imp 19430 19435
imp 19436 89
imp 19437 89
imp 19422 19438
imp 19439 89
spec 19415 18700 2903
= 313 168
imp 19442 89
all 19443
imp 19444 89
spec 333 1 2903
spec 332 6 19446
mp 326 19447 2903
spec 317 5 2903
mp 19445 19448 19449
mp 19422 2903 19450
imp 19279 89
= 70 112
imp 19453 89
all 19454
imp 19455 89
= 70 148
imp 19457 89
all 19458
imp 19459 89
imp 19456 19460
spec 346 1 2903
spec 345 5 19462
spec 19461 168 19463
imp 445 494
imp 326 19465
spec 19466 1 2903
mp 326 19467 2903
spec 348 17 16769
spec 209 168 16767
mp 19332 19470 2903
mp 19452 19471 2903
mp 384 19469 19472
mp 361 19468 19473
mp 365 19464 19474
mp 19427 2903 19475
intro 19476
= 64 19418
spec 19425 5 2903
= 8088 19423
subst 3325 1 168 2903 3334
* 1 380
= 385 19482
spec 66 168 2903
spec 19483 5 19484
subst 19480 168 1 19481 19485
mp 19478 19479 19486
intro 19487
mp 19427 2903 19488
intro 19489
mp 19452 19477 19490
intro 19491
dne 19492
intro 19493
intro 19494
gen 19495
mp 19430 2903 19496
= 8 19418
imp 19498 89
all 19499
imp 19500 89
spec 12839 1 12840
spec 14549 18700 19502
mp 121 19503 2903
spec 356 1 2903
spec 355 6 19505
mp 19445 19506 19449
mp 19501 19504 19507
mp 19434 19497 19508
intro 19509
mp 19437 19451 19510
intro 19511
mp 19440 19441 19512
intro 19513
intro 19514
mp 121 2903 2903
intro 19516
intro 19517
mp 370 2903 19518
intro 19519
dne 19520
mp 121 19515 19521
intro 19522
mp 368 2903 2903
intro 19524
intro 19525
mp 370 2903 19526
intro 19527
dne 19528
mp 368 19523 19529
intro 19530
mp 371 2903 2903
intro 19532
intro 19533
mp 373 2903 19534
intro 19535
dne 19536
mp 371 19531 19537
intro 19538
mp 373 2903 13009
intro 19540
dne 19541
mp 326 19539 19542
intro 19543
mp 374 19544 2903
mp 19417 2903 19545
intro 19546
gen 19547
mp 376 2903 19548
intro 19549
dne 19550
intro 19551
gen 19552
mp 19345 19401 19553
gen 19554
mp 379 19328 19555
intro 19556
+ 15063 1
= 19558 69
imp 19559 89
all 19560
imp 19561 89
= 25 15063
imp 19563 89
all 19564
imp 19565 89
= 113 15811
imp 19567 89
all 19568
imp 19569 89
+ 15811 1
= 19571 5
imp 19572 89
all 19573
imp 19574 89
imp 19575 121
imp 19570 19576
spec 14550 4766 14551
spec 19577 59 19578
= 5 4766
imp 3171 121
spec 110 5 2903
spec 19581 4766 19582
= 1 15063
refl 4766
law 19585
subst 19584 4766 5 15081 19586
mp 19580 19583 19587
mp 19566 19579 19588
= 19571 148
imp 19590 89
all 19591
imp 19592 89
imp 326 19593
imp 3958 19594
= 147 15822
imp 19596 89
all 19597
imp 19598 89
imp 108 19599
imp 4014 19600
all 19601
= 2208 112
imp 19603 89
all 19604
imp 19605 89
+ 6176 1
= 19607 148
imp 19608 89
all 19609
imp 19610 89
imp 108 19611
imp 19606 19612
all 19613
all 19614
spec 157 5 2903
spec 19615 5 19616
spec 19602 51 19617
spec 19595 1 19618
mp 4475 19619 13042
mp 326 19620 2903
mp 19562 19589 19621
intro 19622
gen 19623
gen 19624
mp 357 19557 19625
intro 19626
+ 17479 1
= 19628 17477
imp 19629 89
all 19630
imp 19631 89
= 6307 18
imp 19633 89
all 19634
imp 19635 89
imp 19636 14547
all 19637
spec 166 5 2903
spec 19638 1 19639
spec 164 51 19640
= 169 17477
imp 19642 89
all 19643
imp 19644 89
= 19628 168
imp 19646 89
all 19647
imp 19648 89
+ 2966 1
= 19650 380
imp 19651 89
all 19652
imp 19653 89
= 19650 5
imp 19655 89
all 19656
imp 19657 89
imp 3231 19658
imp 19654 19659
+ 2971 1
= 19661 17
imp 19662 89
all 19663
imp 19664 89
= 19661 5
imp 19666 89
all 19667
imp 19668 89
imp 108 19669
imp 19665 19670
all 19671
spec 125 17477 2903
spec 19672 6 19673
spec 19660 17505 19674
= 17477 6
imp 17481 19658
spec 110 17477 2903
spec 19677 6 19678
subst 19279 6 3143 17494 19281
subst 17481 3143 6 19680 17478
mp 19676 19679 19681
mp 19649 19675 19682
= 7 17477
imp 19684 89
all 19685
imp 19686 89
= 740 168
imp 19688 89
all 19689
imp 19690 89
imp 186 3231
imp 19691 19692
spec 4453 193 4454
spec 19693 17505 19694
mp 173 19695 2903
= 193 17505
imp 17504 186
spec 110 193 2903
spec 19698 17505 19699
subst 17508 17505 313 17507 17522
subst 17504 313 17505 19701 17524
mp 19697 19700 19702
mp 19687 19696 19703
mp 19645 19683 19704
mp 19632 19641 19705
intro 19706
gen 19707
gen 19708
mp 350 19627 19709
intro 19710
= 7793 430
imp 19712 89
all 19713
imp 19714 89
* 112 64
= 19716 69
spec 19713 64 2903
* 127 7990
= 19719 1
* 335 5
* 15822 17
= 19722 8088
refl 19721
law 19724
subst 19723 335 17 2903 19725
= 1 19722
spec 7778 1 7779
spec 15857 5 19728
subst 19727 19721 19716 19729 19725
subst 19720 19721 69 19726 19730
mp 19717 19718 19731
intro 19732
mp 19715 2903 19733
intro 19734
gen 19735
mp 338 2903 19736
intro 19737
dne 19738
intro 19739
gen 19740
gen 19741
gen 19742
mp 347 19711 19743
intro 19744
+ 17043 1
= 19746 69
imp 19747 89
all 19748
imp 19749 89
= 313 17043
imp 19751 89
all 19752
imp 19753 89
= 19746 5
imp 19755 89
all 19756
imp 19757 89
imp 19758 326
imp 19754 19759
spec 19382 17043 19383
spec 19760 59 19761
= 51 17043
= 51 1
imp 19764 326
spec 110 51 2903
spec 19765 17043 19766
= 1 17043
refl 17043
law 19769
subst 19768 17043 51 17058 19770
mp 19763 19767 19771
mp 19754 19762 19772
= 19746 148
imp 19774 89
all 19775
imp 19776 89
imp 326 19777
imp 571 19778
= 14607 15822
imp 19780 89
all 19781
imp 19782 89
imp 108 19783
imp 441 19784
all 19785
spec 14622 5 14623
spec 19786 51 19787
spec 19779 1 19788
mp 322 19789 2903
mp 326 19790 2903
mp 19750 19773 19791
intro 19792
intro 19793
gen 19794
gen 19795
mp 334 19745 19796
intro 19797
imp 97 317
spec 175 0 2903
spec 19799 1 19800
mp 97 19801 16553
gen 19802
mp 318 19798 19803
intro 19804
= 51 251
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 249 19810
imp 19811 89
= 51 270
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 268 19817
imp 19818 89
= 51 289
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 287 19824
imp 19825 89
imp 19819 19826
imp 262 19827
all 19828
all 19829
imp 19812 89
imp 19830 19831
imp 19832 89
imp 19833 89
imp 19812 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
spec 310 51 2903
s 17043
= 243 19841
imp 19842 89
all 19843
imp 19844 89
* 1 19841
+ 19846 51
= 51 19847
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 19845 19852
imp 19853 89
* 168 51
s 19855
= 7 19856
imp 19857 89
all 19858
imp 19859 89
* 1 19856
+ 19861 5
= 51 19862
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
imp 19860 19867
imp 19868 89
* 281 51
s 19870
= 280 19871
imp 19872 89
all 19873
imp 19874 89
* 1 19871
+ 19876 278
= 51 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19875 19882
imp 19883 89
imp 19869 19884
imp 262 19885
all 19886
all 19887
imp 19854 89
imp 19888 19889
imp 19890 89
imp 19891 89
imp 19854 19892
imp 19893 89
spec 19837 51 2903
+ 242 0
= 19896 19841
spec 19843 0 2903
= 19896 1
+ 51 51
= 1 19841
= 19841 1
= 1 19900
= 19900 1
+ 51 0
s 19905
= 19906 193
refl 19906
law 19908
subst 19907 19905 51 4275 19909
addS 51 0
law 19911
subst 19904 19906 242 19910 19912
refl 19900
law 19914
subst 19903 19900 242 19913 19915
= 19841 193
refl 19841
law 19918
subst 19917 17043 51 17058 19919
subst 19902 242 19900 19916 19920
subst 19901 19841 19900 19921 19919
+ 19900 0
add0 19900
law 19924
= 19896 17510
refl 19896
law 19927
subst 19926 242 19900 19916 19928
subst 19899 19923 19900 19925 19929
subst 19899 19900 19841 19922 19930
mp 19897 19898 19931
intro 19932
mp 19845 2903 19933
* 0 19841
+ 19935 51
= 51 19936
spec 19849 0 2903
= 1 19936
= 19936 1
+ 0 51
spec 3 51 2903
= 19936 17505
= 19935 1
* 0 19900
spec 49 19900 2903
= 19935 48
refl 19935
law 19948
subst 19947 19841 19900 19921 19949
subst 19944 19945 0 19946 19950
refl 19936
law 19952
subst 19943 19935 0 19951 19953
subst 19940 19941 51 19942 19954
subst 19939 19936 51 19955 19953
mp 19937 19938 19956
intro 19957
mp 19851 19934 19958
intro 19959
mp 19854 2903 19960
mp 19888 2903 13099
mp 19854 19962 19960
intro 19963
mp 19891 19961 19964
intro 19965
mp 19894 19895 19966
intro 19967
mp 19839 19840 19968
intro 19969
mp 312 19805 19970
intro 19971
mp 186 2903 14391
intro 19973
dne 19974
intro 19975
gen 19976
gen 19977
mp 241 19972 19978
intro 19979
imp 3325 89
spec 209 5 16767
imp 369 361
spec 206 5 2903
spec 19983 1 19984
mp 200 19985 2903
mp 204 19982 19986
spec 19581 1 19582
subst 3325 1 5 2903 3334
mp 104 19988 19989
mp 108 2903 19990
intro 19991
mp 19981 19987 19992
intro 19993
gen 19994
gen 19995
mp 237 19980 19996
intro 19997
imp 117 89
= 221 220
* 112 193
= 220 20001
imp 20002 3724
imp 1311 20003
= 20001 221
imp 20005 3282
imp 14547 20006
all 20007
spec 226 5 2903
spec 20008 17 20009
spec 20004 1 20010
imp 19409 445
spec 206 17 2903
spec 20012 5 20013
mp 19999 20014 2903
mp 457 20011 20015
* 112 6
= 1 20017
refl 220
law 20019
subst 20018 220 221 2903 20020
mp 20000 20016 20021
subst 3949 5 17 20022 4219
mp 37 2903 20023
intro 20024
= 20001 220
imp 20026 3722
imp 132 20027
* 127 193
= 20029 221
= 127 5
imp 20030 20031
imp 12836 20032
all 20033
spec 226 17 2903
spec 20034 5 20035
spec 20028 1 20036
mp 117 20037 2903
mp 222 20038 2903
mp 37 2903 20039
intro 20040
mp 19999 20025 20041
intro 20042
dne 20043
intro 20044
gen 20045
gen 20046
gen 20047
mp 230 19998 20048
intro 20049
= 18700 0
= 127 128
= 1 2976
refl 2974
law 20054
subst 20053 2974 112 2980 20055
subst 20052 0 1 19018 20056
subst 9435 113 17 2903 20057
intro 20058
= 19276 0
= 8077 0
imp 20061 191
spec 218 64 2903
spec 20062 1 20063
+ 7990 5
= 20065 1
= 1 19418
mulS 1 5
law 20068
refl 18700
law 20070
subst 20067 18700 19276 20069 20071
subst 20066 18700 0 2903 20072
mp 20060 20064 20073
mp 191 20059 20074
intro 20075
+ 20017 18700
+ 20017 0
= 20077 20078
+ 1 19418
= 20080 17510
= 19418 0
imp 20081 20082
+ 1 19423
= 20084 13
= 19423 5
imp 20085 20086
all 20087
spec 46 18700 2903
spec 20088 0 20089
spec 20083 20017 20090
* 127 168
+ 20092 19418
= 20093 1
* 113 6
* 6306 168
= 20096 1
* 17 6
* 112 168
= 20099 1
+ 20092 0
= 1 20101
add0 20017
law 20103
refl 20078
law 20105
subst 20102 20078 20017 20104 20106
= 1 20092
refl 20017
law 20109
subst 20108 20017 20098 2903 20110
subst 20100 20017 20078 20107 20111
* 1 168
= 20096 20113
refl 20095
law 20115
subst 20114 113 17 2903 20116
subst 20097 20098 20078 20112 20117
+ 7278 112
+ 64 20119
+ 1 20120
= 1 20096
* 3280 3143
+ 5 127
* 20124 3154
= 20125 1
+ 1 64
+ 20127 20119
+ 17734 1
+ 5 8077
= 20129 20130
spec 22 64 15010
spec 20131 20119 20132
* 1 3143
* 112 3143
+ 20134 20135
* 5 3154
* 127 3154
+ 20137 20138
= 20139 1
+ 20127 20135
+ 17734 20138
= 20142 20129
= 20138 1
+ 112 7278
spec 2968 7278 2969
+ 15811 148
* 127 51
+ 20148 146
= 20149 1
+ 112 148
+ 127 146
= 20152 128
refl 20151
law 20154
subst 20153 148 7278 16313 20155
= 20149 18044
spec 53 112 2903
refl 20147
law 20159
subst 20157 15811 112 20158 20160
subst 20150 20151 20145 20156 20161
* 127 313
+ 20148 7793
= 20163 20164
spec 17812 51 17813
spec 20165 5 20166
subst 20144 20147 20145 20162 20167
subst 20144 20145 20119 20146 20168
refl 20141
law 20170
subst 20143 20135 20119 20169 20171
+ 1 20138
= 20139 20173
= 20137 1
+ 52 64
+ 4766 7990
+ 1 7990
= 20177 20178
refl 20176
law 20180
subst 20179 52 1 4769 20181
spec 15123 5 15124
subst 20175 20176 20127 20182 20183
refl 20136
law 20185
subst 20174 20134 20127 20184 20186
subst 20140 20141 20128 20172 20187
* 20124 1
+ 59 7793
= 20189 20190
spec 79 112 15134
spec 20191 3143 20192
subst 20126 20136 20128 20188 20193
subst 20126 20128 20121 20133 20194
* 3280 6
* 20124 168
= 20197 20189
refl 20196
law 20199
subst 20198 6 3143 17494 20200
spec 2968 1 2969
subst 20114 113 3280 20202 20116
subst 20097 20196 20123 20201 20203
subst 20097 20123 20121 20195 20204
subst 20122 20095 20121 20205 20116
+ 20119 20127
+ 7325 127
+ 20208 17734
= 20209 1
+ 64 112
+ 1 20211
+ 7278 20212
+ 7990 127
+ 5 20214
+ 7325 20215
= 20216 1
+ 7278 20211
+ 1 20218
+ 7325 20214
+ 5 20220
= 20221 8
+ 7325 8077
+ 7990 16921
= 20223 20224
spec 17936 64 17937
spec 20225 112 20226
refl 20219
law 20228
subst 20222 20218 20120 20227 20229
spec 17936 1 17937
spec 16923 20211 20231
subst 20217 20219 20121 20230 20232
+ 112 20127
+ 7278 20234
+ 127 17734
+ 7325 20236
= 20237 16921
= 20236 1
+ 112 64
+ 1 20240
+ 127 7990
+ 5 20242
= 20243 8
spec 2968 64 2969
refl 20241
law 20246
subst 20244 20240 20211 20245 20247
spec 15435 64 15436
subst 20239 20241 20212 20248 20249
refl 20235
law 20251
subst 20238 20234 20212 20250 20252
+ 20208 1
+ 7325 128
= 20254 20255
+ 7280 5
+ 20257 1
= 20258 17932
all 20259
spec 23 7278 2903
spec 20260 112 20261
spec 20256 20127 20262
subst 20210 20235 20213 20253 20263
subst 20210 20213 20121 20233 20264
+ 20119 18700
+ 20208 19418
= 20267 20254
= 19418 1
= 19418 59
subst 20270 6 3143 17494 20071
subst 20269 20134 20127 20184 20271
refl 20266
law 20273
subst 20268 18700 20127 20272 20274
= 20093 20080
= 20092 1
= 20092 7793
subst 20278 6 3143 17494 20110
subst 20277 20135 20119 20169 20279
refl 20077
law 20281
subst 20276 20017 20119 20280 20282
subst 20094 20266 20207 20275 20283
subst 20094 20207 20121 20265 20284
subst 20094 20121 20095 20206 20285
subst 20094 20095 20078 20118 20286
mp 20079 20091 20287
mp 20051 20076 20288
mp 3722 2903 20289
intro 20290
gen 20291
mp 116 2903 20292
intro 20293
dne 20294
intro 20295
intro 20296
gen 20297
gen 20298
gen 20299
mp 227 20050 20300
intro 20301
+ 5 193
= 20303 0
= 193 0
imp 20304 20305
imp 217 20306
all 20307
= 17510 0
imp 20309 1787
ind 217
mp 20310 20311 4438
= 9 0
nz 8
law 20314
s 18
= 20316 1
+ 17 6
= 1 20318
addS 5 1
law 20320
refl 20303
law 20322
subst 20319 20303 9 20321 20323
subst 20317 20303 0 2903 20324
mp 20313 20315 20325
intro 20326
dne 20327
intro 20328
intro 20329
gen 20330
mp 20308 20312 20331
gen 20332
mp 219 20302 20333
intro 20334
spec 12007 1 12008
mp 108 20336 2903
mp 187 20337 2903
mp 186 4456 20338
mp 204 20339 2903
mp 4443 4444 20340
intro 20341
dne 20342
intro 20343
intro 20344
gen 20345
gen 20346
mp 215 20335 20347
intro 20348
mp 192 19015 2903
spec 1303 1 2903
= 3806 1
= 1 133
refl 135
law 20354
subst 20353 135 17 2903 20355
subst 3741 17 135 20356 3743
= 3806 128
+ 51 3280
+ 112 193
+ 127 6
= 1 20361
= 20361 1
+ 112 313
+ 127 3143
= 20365 1
+ 51 113
+ 51 6306
= 20368 313
refl 20367
law 20370
subst 20369 113 3280 20202 20371
+ 127 313
+ 51 128
= 20373 20374
spec 15426 51 15427
spec 20375 1 20376
subst 20366 20367 20359 20372 20377
= 20361 128
refl 20360
law 20380
subst 20379 193 313 17524 20381
subst 20363 20364 20359 20378 20382
subst 20362 20360 20359 20383 20381
+ 2945 1
+ 3057 5
= 20386 1
+ 3057 1
= 20388 20374
spec 5811 112 5812
spec 20389 1 20390
subst 20387 20367 20359 20372 20391
= 3806 13
refl 740
law 20394
subst 20393 380 2945 2990 20395
subst 20352 20385 20359 20392 20396
subst 20352 20359 20360 20384 20397
subst 20358 193 5 18254 20398
subst 20352 135 17 20357 20399
mp 1264 20351 20400
intro 20401
mp 1305 2903 20402
intro 20403
gen 20404
mp 196 20350 20405
intro 20406
dne 20407
mp 1267 2903 20408
intro 20409
= 112 113
= 1 2974
refl 4505
law 20413
subst 20412 4505 17 17882 20414
subst 20411 0 1 19018 20415
subst 3404 25 5 2903 20416
mp 37 2903 20417
intro 20418
dne 20419
mp 1267 2903 20420
intro 20421
mp 192 20410 20422
intro 20423
dne 20424
mp 1267 2903 20425
intro 20426
gen 20427
mp 107 2903 20428
intro 20429
dne 20430
intro 20431
intro 20432
gen 20433
gen 20434
mp 211 20349 20435
intro 20436
= 8 168
imp 20438 89
all 20439
imp 20440 89
imp 238 20441
all 20442
imp 206 20443
all 20444
imp 97 89
imp 20446 19348
all 20447
ind 206
mp 97 2903 16553
intro 20450
dne 20451
intro 20452
gen 20453
mp 20448 20449 20454
= 25 380
imp 20456 89
all 20457
imp 20458 89
spec 175 1 2903
spec 174 17 20460
spec 20012 1 2903
= 637 6
imp 20463 89
all 20464
imp 20465 89
imp 710 20466
spec 175 17 2903
spec 20467 1 20468
mp 121 20469 2903
subst 3730 193 5 18254 20470
mp 1267 2903 20471
intro 20472
mp 369 20462 20473
mp 361 20461 20474
subst 19405 193 5 18254 20475
mp 20459 2903 20476
intro 20477
gen 20478
mp 196 20350 20479
intro 20480
dne 20481
mp 20441 2903 20482
intro 20483
spec 97 6 2903
subst 19332 0 1 19018 20485
mp 20441 2903 20486
intro 20487
mp 192 20484 20488
intro 20489
dne 20490
intro 20491
gen 20492
intro 20493
gen 20494
mp 20445 20455 20495
mp 207 20437 20496
intro 20497
imp 20305 89
= 6 193
imp 20500 89
all 20501
imp 20502 89
imp 20499 20503
imp 198 20504
all 20505
imp 1787 89
= 0 193
imp 20508 89
all 20509
imp 20510 89
imp 20507 20511
ind 198
mp 1787 2903 4437
intro 20514
dne 20515
intro 20516
mp 20512 20513 20517
= 193 193
spec 20501 1 2903
refl 193
law 20521
mp 20519 20520 20522
intro 20523
intro 20524
intro 20525
gen 20526
mp 20506 20518 20527
mp 199 20498 20528
intro 20529
spec 110 1 2903
spec 109 5 20531
subst 3949 5 1 2903 4219
mp 3325 20532 20533
mp 204 4457 20534
mp 4443 4444 20535
intro 20536
intro 20537
gen 20538
gen 20539
mp 190 20530 20540
intro 20541
nz 1
law 20543
= 20303 4503
+ 1 6
= 20546 17510
= 6 0
imp 20547 20548
+ 1 168
= 20550 13
= 168 5
imp 20551 20552
all 20553
spec 46 193 2903
spec 20554 0 20555
spec 20549 5 20556
= 20318 1
= 1 4505
refl 4503
law 20560
subst 20559 4503 5 4761 20561
subst 17461 5 4503 20562 2903
+ 17 3143
= 20564 1
+ 17 313
= 20566 17470
spec 15271 51 15272
spec 20567 1 20568
subst 20565 5809 17458 17468 20569
= 20318 25
subst 20571 193 313 17524 20323
subst 20558 16407 17458 20570 20572
subst 20558 17458 7 17499 20573
subst 20558 7 4503 20563 20574
mp 20545 20557 20575
mp 20305 20544 20576
mp 89 2903 20577
intro 20578
gen 20579
mp 179 2903 20580
intro 20581
dne 20582
intro 20583
gen 20584
mp 182 20542 20585
intro 20586
spec 19689 1 2903
+ 380 5
= 20589 193
subst 3290 25 5 2903 3312
subst 3949 5 25 20591 4219
= 20589 1
+ 51 42
s 25
s 135
= 1 20596
= 20596 1
+ 42 51
+ 5 112
+ 20600 51
= 20601 1
+ 1 3154
spec 16408 17 16410
+ 1 17479
+ 5 2966
= 20606 8
refl 20605
law 20608
subst 20607 17479 3154 17877 20609
+ 20600 1
= 20611 15269
spec 22 17 15010
spec 20612 51 20613
subst 20602 20605 20603 20610 20614
subst 20602 20603 20594 20604 20615
s 42
= 1 20601
+ 42 0
s 20619
+ 20600 0
s 20621
= 20622 193
add0 42
law 20624
refl 20620
law 20626
subst 20623 20619 42 20625 20627
addS 42 0
law 20629
subst 20602 20620 20617 20628 20630
refl 20599
law 20632
subst 20618 20599 20617 20631 20633
= 20596 193
spec 12846 1 12847
refl 20595
law 20637
subst 20635 25 42 20636 20638
subst 20598 20617 20599 20634 20639
subst 20598 20599 20594 20616 20640
subst 20597 20595 20594 20641 20638
+ 2945 5
= 20643 1
+ 51 135
= 20645 313
refl 17470
law 20647
subst 20646 25 42 20636 20648
= 20385 20367
spec 5811 17 5812
spec 20650 1 20651
subst 20644 17470 20594 20649 20652
= 20589 13
refl 169
law 20655
subst 20654 168 3154 17892 20656
subst 20593 17469 20594 20653 20657
subst 20593 20594 20595 20642 20658
subst 20590 25 5 20592 20659
mp 170 20588 20660
intro 20661
mp 19691 2903 20662
intro 20663
gen 20664
mp 107 2903 20665
intro 20666
dne 20667
intro 20668
gen 20669
gen 20670
mp 176 20587 20671
intro 20672
spec 130 1 2903
+ 113 5
= 20675 18
= 6307 113
= 6306 112
imp 20677 20678
= 12546 8
= 12545 5
imp 20680 20681
all 20682
spec 40 113 2903
spec 20683 17 20684
spec 20679 5 20685
+ 6306 17
= 20687 1
+ 1 20600
+ 133 5
= 1 20690
= 20690 1
+ 17 127
+ 20693 5
= 20694 1
+ 5 3280
spec 32 112 15287
+ 17 6306
= 20698 25
refl 15269
law 20700
subst 20699 113 3280 20202 20701
+ 20693 1
+ 17 128
= 20703 20704
spec 14969 112 14970
spec 20705 1 20706
subst 20695 15269 20696 20702 20707
subst 20695 20696 20689 20697 20708
= 20690 13
spec 2968 5 2969
refl 159
law 20712
subst 20710 135 20600 20711 20713
subst 20692 20611 20689 20709 20714
subst 20691 159 20689 20715 20713
+ 3280 5
+ 20124 17
= 20718 1
+ 1 135
+ 5 133
= 20721 8
refl 20720
law 20723
subst 20722 135 20600 20711 20724
+ 20124 1
= 20726 15434
spec 22 112 15010
spec 20727 5 20728
subst 20719 20720 20689 20725 20729
= 20687 42
refl 20675
law 20732
subst 20731 113 3280 20202 20733
subst 20688 20717 20689 20730 20734
subst 20688 20689 159 20716 20735
subst 20688 159 18 2903 20736
mp 20676 20686 20737
mp 114 20674 20738
intro 20739
mp 132 2903 20740
intro 20741
gen 20742
mp 162 2903 20743
intro 20744
dne 20745
intro 20746
gen 20747
gen 20748
gen 20749
mp 167 20673 20750
intro 20751
+ 7782 1
= 20753 146
imp 20754 89
all 20755
imp 20756 89
+ 7784 1
= 20758 7782
imp 20759 89
all 20760
imp 20761 89
+ 7278 7793
+ 7782 20763
= 20764 146
spec 20760 20763 2903
+ 7325 64
+ 7784 20767
= 20768 6254
= 1 14867
refl 553
law 20771
subst 20770 553 127 2903 20772
subst 10204 127 553 20773 10342
* 14867 5
+ 7325 20775
+ 7784 20776
* 14867 1
= 20777 20778
= 1 6306
refl 113
law 20781
subst 20780 113 17 2903 20782
subst 3741 17 113 20783 3743
= 20777 1
+ 7278 7280
+ 7843 20786
+ 64 20787
* 553 113
* 14867 6306
= 1 20790
= 20790 1
+ 5 446
* 20793 3280
+ 17 590
* 20795 20124
= 20796 1
+ 64 7278
+ 7843 7280
+ 20798 20799
+ 7990 7325
+ 7845 7297
+ 20801 20802
= 20803 1
+ 7278 20799
+ 64 20805
+ 7325 20802
+ 7990 20807
= 20808 8077
+ 7325 14941
+ 7845 16921
= 20810 20811
spec 17936 7843 17937
spec 20812 7280 20813
refl 20806
law 20815
subst 20809 20805 20787 20814 20816
+ 20801 1
= 20818 20224
spec 9002 7278 9003
spec 20819 20799 20820
subst 20804 20806 20788 20817 20821
* 5 3280
* 446 3280
+ 20823 20824
* 17 20124
* 590 20124
+ 20826 20827
= 20828 1
+ 20798 20824
+ 20801 20827
= 20831 20818
= 20827 1
+ 7852 7782
+ 7854 7784
= 20835 1
+ 7843 7782
+ 7845 7784
= 20838 14941
refl 20837
law 20840
subst 20839 7782 7280 7787 20841
+ 1 7784
= 20835 20843
refl 20834
law 20845
subst 20844 7852 7843 7858 20846
subst 20836 20837 20799 20842 20847
* 590 8
+ 7854 6198
= 20849 20850
spec 7933 1 7934
spec 20851 112 20852
subst 20833 20834 20799 20848 20853
refl 20830
law 20855
subst 20832 20824 20799 20854 20856
+ 1 20827
= 20828 20858
= 20826 1
+ 59 7278
+ 69 7325
= 20862 17756
refl 20861
law 20864
subst 20863 59 64 8091 20865
spec 72 112 8526
subst 20860 20861 20798 20866 20867
refl 20825
law 20869
subst 20859 20823 20798 20868 20870
subst 20829 20830 20800 20857 20871
* 20795 1
+ 70 6198
= 20873 20874
spec 8125 446 8126
spec 20875 3280 20876
subst 20797 20825 20800 20872 20877
subst 20797 20800 20788 20822 20878
* 20793 113
* 20795 6306
= 20881 20873
refl 20880
law 20883
subst 20882 113 3280 20202 20884
* 1 6306
= 20790 20886
spec 5911 5 5912
refl 20789
law 20889
subst 20887 553 20793 20888 20890
subst 20792 20880 20794 20885 20891
subst 20792 20794 20788 20879 20892
subst 20791 20789 20788 20893 20890
+ 7843 7278
+ 64 20895
+ 7280 20896
+ 7845 7325
+ 7990 20898
+ 7297 20899
= 20900 1
+ 7280 20895
+ 64 20902
+ 7297 20898
+ 7990 20904
= 20905 8077
= 20904 1
+ 7280 7278
+ 7843 20908
+ 7297 7325
+ 7845 20910
= 20911 14941
+ 7297 1
+ 1 7297
= 20913 20914
spec 15 7280 2903
spec 20915 7278 20916
refl 20909
law 20918
subst 20912 20908 20786 20917 20919
+ 7297 14941
+ 7845 20913
= 20921 20922
+ 7319 8
+ 7319 1
+ 5 20925
= 20924 20926
all 20927
spec 34 7280 2903
spec 20928 7843 20929
spec 20923 7278 20930
subst 20907 20909 20787 20920 20931
refl 20903
law 20933
subst 20906 20902 20787 20932 20934
+ 7297 8077
+ 7990 20913
= 20936 20937
spec 20928 64 20929
spec 20938 20895 20939
subst 20901 20903 20788 20935 20940
* 553 1
+ 7278 20942
+ 7280 20943
+ 7297 20776
= 20945 20913
= 20776 1
+ 64 7843
+ 7278 20948
+ 7990 7845
+ 7325 20950
= 20951 1
+ 7278 7843
+ 64 20953
+ 7325 7845
+ 7990 20955
= 20956 8077
spec 17757 7843 17758
refl 20954
law 20959
subst 20957 20953 20895 20958 20960
spec 20225 7843 20226
subst 20952 20954 20896 20961 20962
= 20776 16921
= 20775 1
* 20793 1
* 20795 5
= 20967 1
+ 59 7852
+ 69 7854
= 20970 1
+ 64 7852
+ 7990 7854
= 20973 8077
refl 20972
law 20975
subst 20974 7852 7843 7858 20976
= 20970 8540
refl 20969
law 20979
subst 20978 59 64 8091 20980
subst 20971 20972 20948 20977 20981
spec 20875 1 20876
subst 20968 20969 20948 20982 20983
= 20775 64
refl 20942
law 20986
subst 20985 553 20793 20888 20987
subst 20965 20966 20948 20984 20988
refl 20943
law 20990
subst 20964 20942 20948 20989 20991
subst 20947 20949 20896 20963 20992
refl 20944
law 20994
subst 20946 20943 20896 20993 20995
+ 1 20776
= 20777 20997
+ 7782 20943
refl 20999
law 21000
subst 20998 7782 7280 7787 21001
subst 20785 20944 20897 20996 21002
subst 20785 20897 20788 20941 21003
subst 20785 20788 20789 20894 21004
subst 20779 113 17 20784 21005
subst 20769 553 127 20774 21006
mp 20765 20766 21007
intro 21008
mp 20762 2903 21009
intro 21010
gen 21011
mp 116 2903 21012
intro 21013
dne 21014
mp 20757 2903 21015
intro 21016
gen 21017
mp 131 2903 21018
intro 21019
dne 21020
intro 21021
intro 21022
gen 21023
gen 21024
gen 21025
gen 21026
mp 158 20752 21027
intro 21028
+ 1177 1
= 21030 133
imp 21031 89
all 21032
imp 21033 89
+ 3546 1
= 21035 1177
imp 21036 89
all 21037
imp 21038 89
+ 1177 8
= 21040 133
spec 21037 8 2903
+ 3546 18
= 21043 3280
+ 14867 1
= 21043 21045
= 21043 1
+ 112 446
+ 5 21048
+ 1 21049
+ 553 113
+ 14867 6306
= 1 21052
= 21052 1
+ 20793 3280
+ 20795 20124
= 21056 1
+ 1 21048
+ 5 21058
spec 32 21048 15287
+ 446 3280
+ 5 21061
+ 590 20124
+ 17 21063
= 21064 25
= 21063 1
+ 1 1177
+ 5 3546
= 21068 8
spec 5911 112 5912
refl 21067
law 21071
subst 21069 1177 21048 21070 21072
+ 590 8
+ 5 1030
= 21074 21075
spec 5774 1 5775
spec 21076 112 21077
subst 21066 21067 21058 21073 21078
refl 21062
law 21080
subst 21065 21061 21058 21079 21081
+ 20795 1
+ 17 1030
= 21083 21084
spec 14969 446 14970
spec 21085 3280 21086
subst 21057 21062 21059 21082 21087
subst 21057 21059 21050 21060 21088
+ 20793 113
+ 20795 6306
= 21091 21083
refl 21090
law 21093
subst 21092 113 3280 20202 21094
+ 1 6306
= 21052 21096
refl 21051
law 21098
subst 21097 553 20793 20888 21099
subst 21054 21090 21055 21095 21100
subst 21054 21055 21050 21089 21101
subst 21053 21051 21050 21102 21099
+ 21048 13
+ 127 590
+ 21105 15019
= 21106 1
+ 1 20793
+ 112 21108
+ 5 20795
+ 127 21110
= 21111 1
+ 112 20793
+ 1 21113
+ 127 20795
+ 5 21115
= 21116 8
+ 127 25
= 21118 20704
spec 15426 5 15427
spec 21119 446 21120
refl 21114
law 21122
subst 21117 21113 21049 21121 21123
spec 15435 20793 15436
subst 21112 21114 21050 21124 21125
+ 446 13
+ 112 21127
+ 590 15019
+ 127 21129
= 21130 128
= 21129 1
+ 1 553
+ 5 14867
= 21134 8
refl 21133
law 21136
subst 21135 553 20793 20888 21137
spec 21076 5 21077
subst 21132 21133 21108 21138 21139
refl 21128
law 21141
subst 21131 21127 21108 21140 21142
+ 21105 1
+ 127 1030
= 21144 21145
+ 553 1
= 21147 15423
all 21148
spec 23 112 2903
spec 21149 446 21150
spec 21146 13 21151
subst 21107 21128 21109 21143 21152
subst 21107 21109 21050 21126 21153
+ 21048 8
+ 21105 18
= 21156 21144
refl 21155
law 21158
subst 21157 8 13 15229 21159
+ 1 18
= 21043 21161
refl 21040
law 21163
subst 21162 1177 21048 21070 21164
subst 21047 21155 21104 21160 21165
subst 21047 21104 21050 21154 21166
subst 21047 21050 21051 21103 21167
subst 21046 113 17 20784 21168
subst 21044 553 127 20774 21169
mp 21041 21042 21170
intro 21171
mp 21039 2903 21172
intro 21173
gen 21174
mp 116 2903 21175
intro 21176
dne 21177
mp 21034 2903 21178
intro 21179
gen 21180
mp 131 2903 21181
intro 21182
dne 21183
intro 21184
intro 21185
gen 21186
gen 21187
gen 21188
gen 21189
mp 145 21029 21190
intro 21191
= 6308 17
spec 19604 8 2903
+ 446 18
= 21195 1
= 21195 13
= 1 12545
subst 21198 6306 112 2903 12670
subst 4265 112 6306 21199 4267
+ 1 20124
+ 12545 5
= 1 21202
= 21202 1
+ 12843 5
= 21205 1
+ 5 2967
spec 32 127 15287
+ 17 553
= 21209 25
spec 3079 1 3080
refl 15434
law 21212
subst 21210 128 2967 21211 21213
+ 12843 1
+ 17 2208
= 21215 21216
spec 14969 127 14970
spec 21217 1 21218
subst 21206 15434 21207 21214 21219
subst 21206 21207 21201 21208 21220
= 21202 13
spec 3079 5 3080
refl 6307
law 21224
subst 21222 6306 20124 21223 21225
subst 21204 20726 21201 21221 21226
subst 21203 6307 21201 21227 21225
+ 127 13
+ 446 15019
= 21230 1
+ 5 12545
= 21232 8
refl 21096
law 21234
subst 21233 6306 20124 21223 21235
all 21076
spec 34 127 2903
spec 21237 1 21238
spec 15425 5 21239
subst 21231 21096 21201 21236 21240
= 21195 2208
refl 6308
law 21243
subst 21242 8 13 15229 21244
subst 21196 21229 21201 21241 21245
subst 21196 21201 6307 21228 21246
subst 21197 6306 112 21200 21247
subst 21196 113 17 20784 21248
mp 21193 21194 21249
intro 21250
mp 19606 2903 21251
intro 21252
gen 21253
mp 116 2903 21254
intro 21255
dne 21256
mp 14547 2903 21257
intro 21258
gen 21259
mp 116 2903 21260
intro 21261
dne 21262
intro 21263
intro 21264
gen 21265
gen 21266
gen 21267
mp 126 21192 21268
intro 21269
= 4503 1
spec 106 0 2903
= 4505 1
subst 21273 5 1 2903 4761
mp 21271 21272 21274
intro 21275
intro 21276
gen 21277
gen 21278
mp 111 21270 21279
intro 21280
= 17505 193
spec 100 51 2903
= 1 6
subst 21284 193 313 17524 20522
subst 17509 313 193 21285 17507
mp 21282 21283 21286
intro 21287
gen 21288
mp 103 21281 21289
intro 21290
spec 95 1 2903
spec 3 1 2903
mp 3 21292 21293
intro 21294
gen 21295
mp 98 21291 21296
intro 21297
= 17510 1
spec 90 0 2903
mp 21299 21300 17514
intro 21301
gen 21302
mp 93 21298 21303
intro 21304
* 69 193
* 17 221
= 21306 21307
imp 84 21308
all 21309
* 1 0
* 5 21311
= 1814 21312
ind 84
* 69 0
= 21315 1
* 5 0
* 17 0
= 21318 70
= 1 21317
mul0 1
law 21321
refl 21311
law 21323
subst 21320 21311 0 21322 21324
refl 21317
law 21326
subst 21319 0 21311 21325 21327
= 1 21318
mul0 5
law 21330
subst 21329 21317 0 21331 21327
subst 9382 21317 21312 21328 21332
mul0 59
law 21334
subst 21316 0 21312 21333 21335
mp 21313 21314 21336
* 430 6
= 21338 1
+ 82 69
* 430 5
+ 21341 430
= 21342 1
+ 83 69
+ 18177 430
= 21345 1
+ 59 5
* 17 21347
+ 69 17
* 112 21349
= 21350 335
= 1 20098
mulS 5 1
law 21353
refl 221
law 21355
subst 21352 221 21347 21354 21356
refl 21348
law 21358
subst 21351 21347 221 21357 21359
= 1 21350
+ 69 1
* 112 21362
+ 18177 335
= 21363 21364
spec 15825 59 15826
spec 21365 5 21366
subst 21361 21348 21344 21367 21359
subst 21346 21348 21307 21360 21368
= 21342 17267
refl 21340
law 21371
subst 21370 82 83 2903 21372
subst 21343 21344 21307 21369 21373
mulS 69 1
law 21375
subst 21339 21340 21307 21374 21376
intro 21377
gen 21378
mp 21310 21337 21379
gen 21380
gen 21381
mp 87 21305 21382
intro 21383
* 3288 5
= 21385 1
* 1 18
* 5 3288
= 21388 1
+ 8088 64
+ 7278 7990
= 21391 1
+ 70 64
+ 148 7990
+ 148 1
= 21394 21395
spec 66 1 2903
spec 65 5 21397
refl 21393
law 21399
subst 21396 64 59 21398 21400
= 21391 20178
spec 65 17 21397
refl 21390
law 21404
subst 21402 8088 70 21403 21405
subst 21392 21393 77 21401 21406
* 5 113
+ 7278 59
= 21408 21409
spec 73 17 15109
spec 21410 5 21411
subst 21389 21390 77 21407 21412
* 3288 1
* 1 3288
= 21414 21415
spec 66 18 2903
spec 21416 1 21417
subst 21386 21387 77 21413 21418
gen 21419
gen 21420
gen 21421
mp 81 21384 21422
intro 21423
* 17 20303
+ 69 220
= 21425 21426
imp 72 21427
all 21428
* 5 17510
+ 59 21317
= 21430 21431
ind 72
* 17 4503
= 21434 1
= 69 1
+ 59 0
+ 69 0
= 21438 21362
refl 21437
law 21440
subst 21439 0 21317 21332 21441
= 1 21438
add0 59
law 21444
subst 21443 21437 59 21445 21441
subst 21436 21437 21431 21442 21446
= 21434 70
refl 21430
law 21449
subst 21448 17510 1 17514 21450
subst 21435 59 21431 21447 21451
mp 21432 21433 21452
* 112 20318
= 21454 1
* 17 9
* 112 20316
= 21457 1
+ 68 17
* 112 18
+ 21460 112
= 21461 1
+ 71 17
+ 430 148
+ 21464 112
= 21465 1
+ 70 17
+ 69 21467
+ 148 112
+ 430 21469
+ 430 1
= 21470 21471
mulS 17 1
law 21473
subst 20018 220 21467 21474 20020
refl 21468
law 21476
subst 21472 21467 220 21475 21477
+ 21464 1
+ 430 21395
= 21479 21480
+ 10019 5
+ 21482 1
+ 10019 8
= 21483 21484
all 21485
spec 23 69 2903
spec 21486 70 21487
spec 21481 17 21488
subst 21466 21468 21426 21478 21489
= 21461 3280
refl 21459
law 21492
subst 21491 68 71 2903 21493
subst 21462 21463 21426 21490 21494
mulS 17 8
law 21496
subst 21458 21459 21426 21495 21497
= 21454 335
refl 21425
law 21500
subst 21499 20303 9 20321 21501
subst 21455 21456 21426 21498 21502
intro 21503
gen 21504
mp 21429 21453 21505
gen 21506
gen 21507
mp 75 21424 21508
intro 21509
= 221 19038
imp 65 21511
all 21512
= 21311 48
ind 65
= 21317 1
* 0 5
= 1 21517
spec 49 1 2903
refl 48
law 21520
subst 21518 48 0 21519 21521
subst 21516 0 48 21522 21322
mp 21514 21515 21523
= 20098 1
= 21349 1
+ 64 5
= 1 12023
spec 62 1 2903
spec 61 5 21529
refl 19038
law 21531
subst 21528 19038 21527 21530 21532
= 21349 42
refl 21347
law 21535
subst 21534 59 64 2903 21536
subst 21526 21527 19038 21533 21537
subst 21525 21347 19038 21538 21354
intro 21539
gen 21540
mp 21513 21524 21541
gen 21542
mp 67 21510 21543
intro 21544
* 6 193
+ 221 193
= 21546 21547
imp 61 21548
all 21549
+ 21311 0
= 19161 21551
ind 61
= 19165 1
+ 21317 0
= 1 21555
add0 21311
law 21557
refl 21551
law 21559
subst 21556 21551 21311 21558 21560
subst 9382 21311 21551 21561 21325
subst 21554 0 21551 21562 19169
mp 21552 21553 21563
* 168 6
= 21565 1
+ 278 168
= 21567 1
+ 60 6
+ 69 5
+ 21570 168
= 21571 1
+ 60 5
s 21573
+ 21570 17
s 21575
= 21576 1
+ 21347 1
s 21578
+ 21349 5
s 21580
= 21581 1
+ 21347 193
+ 21349 6
= 21584 20546
refl 21583
law 21586
subst 21585 21347 221 21357 21587
= 1 21584
addS 21347 1
law 21590
subst 21589 21583 21579 21591 21587
subst 21582 21583 21547 21588 21592
= 21576 193
+ 21570 1
+ 21362 5
= 21595 21596
+ 523 1
+ 21471 5
= 21598 21599
all 21600
spec 29 59 2903
spec 21601 1 21602
spec 21597 5 21603
refl 21574
law 21605
subst 21594 21573 21578 21604 21606
subst 21577 21579 21547 21593 21607
addS 60 5
law 21609
subst 21572 21574 21547 21608 21610
= 21567 20550
subst 21612 58 60 2903 19286
subst 21568 21569 21547 21611 21613
mulS 6 1
law 21615
subst 21566 19284 21547 21614 21616
intro 21617
gen 21618
mp 21550 21564 21619
gen 21620
mp 63 21545 21621
intro 21622
* 51 193
= 21624 193
imp 56 21625
all 21626
* 51 0
= 21628 0
ind 56
mul0 51
law 21631
mp 21629 21630 21632
* 51 6
= 21634 1
+ 55 51
+ 244 51
= 21637 1
+ 55 0
s 21639
+ 244 0
s 21641
= 21642 1
s 55
= 245 193
refl 21644
law 21646
subst 21645 55 1 2903 21647
= 21642 193
add0 55
law 21650
refl 21640
law 21652
subst 21649 21639 55 21651 21653
subst 21643 21644 193 21648 21654
addS 55 0
law 21656
subst 21638 21640 193 21655 21657
mulS 51 1
law 21659
subst 21635 21636 193 21658 21660
intro 21661
gen 21662
mp 21627 21633 21663
mp 57 21623 21664
intro 21665
= 4766 1
+ 21311 1
+ 21317 5
= 21669 1
= 21669 13
refl 21668
law 21672
subst 21671 21311 0 21322 21673
subst 21670 2 1 21293 21674
mulS 1 0
law 21676
subst 21667 21668 1 21675 21677
gen 21678
mp 54 21666 21679
intro 21680
* 0 193
= 21682 0
imp 49 21683
all 21684
* 0 0
= 21686 0
ind 49
mul0 0
law 21689
mp 21687 21688 21690
* 0 6
= 21692 1
+ 48 0
+ 21517 0
= 21695 1
add0 48
law 21697
subst 21696 48 0 2903 21698
mulS 0 1
law 21700
subst 21693 21694 0 21699 21701
intro 21702
gen 21703
mp 21685 21691 21704
mp 50 21681 21705
intro 21706
= 113 25
imp 21708 3722
= 128 8
imp 21710 20031
all 21711
spec 40 17 2903
spec 21712 5 21713
spec 21709 1 21714
= 135 1
= 20600 1
spec 14 5 17506
subst 21717 13 8 21718 2903
subst 21716 42 8 21719 20636
mp 36 21715 21720
intro 21721
gen 21722
gen 21723
gen 21724
mp 47 21707 21725
intro 21726
+ 17 193
= 21728 20303
imp 21729 37
imp 38 21730
all 21731
= 4503 17510
imp 21733 104
ind 38
subst 21273 17510 1 17514 2903
subst 3171 4503 1 21736 20562
intro 21737
mp 21734 21735 21738
= 20595 9
inj 25 8
law 21741
+ 112 6
= 21743 1
subst 21744 20303 9 20321 2903
= 1 21743
addS 17 1
law 21747
refl 21728
law 21749
subst 21746 21728 20595 21748 21750
subst 20598 21728 9 21745 21751
mp 21740 21742 21752
mp 36 2903 21753
intro 21754
intro 21755
gen 21756
mp 21732 21739 21757
gen 21758
gen 21759
mp 41 21727 21760
intro 21761
+ 112 18
= 21763 1
+ 3288 5
= 21765 1
+ 15019 1
+ 17 112
+ 21768 1
= 21769 15686
spec 14969 17 14970
spec 21770 1 21771
= 21765 13
spec 12846 5 12847
refl 19
law 21775
subst 21773 18 15019 21774 21776
subst 21766 21767 31 21772 21777
= 1 21765
+ 3288 1
= 21780 15685
spec 6310 5 6311
spec 21781 1 21782
subst 21779 19 20 21783 21776
subst 21764 19 31 21778 21784
gen 21785
gen 21786
gen 21787
mp 35 21762 21788
intro 21789
+ 17 13
+ 135 17
= 1 21792
spec 6310 1 6311
spec 14968 5 21794
refl 26
law 21796
subst 21793 26 21791 21795 21797
= 21763 113
refl 20
law 21800
subst 21799 8 13 15229 21801
subst 21764 21791 26 21798 21802
subst 21766 20 26 21803 21783
gen 21804
gen 21805
gen 21806
mp 30 21790 21807
intro 21808
+ 18 193
+ 17 20303
= 21810 21811
imp 21 21812
all 21813
+ 8 0
+ 5 17510
= 21815 21816
ind 21
+ 18 0
= 21819 1
= 1 4503
refl 17510
law 21822
subst 21821 17510 1 17514 21823
subst 3279 1 17510 21824 4279
add0 8
law 21826
subst 21820 8 21816 21825 21827
mp 21817 21818 21828
+ 3288 6
= 21830 1
s 19
s 21765
= 21833 1
s 20
s 21763
= 21836 1
+ 17 9
+ 112 20316
= 21839 113
refl 21838
law 21841
subst 21840 9 20303 20324 21842
= 1 21839
addS 17 8
law 21845
subst 21844 21838 21835 21846 21842
subst 21837 21838 21811 21843 21847
= 21833 193
refl 21832
law 21850
subst 21849 19 20 2903 21851
subst 21834 21835 21811 21848 21852
addS 18 1
law 21854
subst 21831 21832 21811 21853 21855
intro 21856
gen 21857
mp 21814 21829 21858
gen 21859
gen 21860
mp 24 21809 21861
intro 21862
= 20303 17453
imp 14 21864
all 21865
= 17510 2
ind 14
+ 0 5
= 1 21869
refl 2
law 21871
subst 21870 2 1 21293 21872
subst 21271 1 2 21873 17514
mp 21867 21868 21874
s 13
= 1 17456
spec 11 1 2903
spec 10 5 21878
subst 21877 17453 21876 21879 17526
= 20316 193
refl 9
law 21882
subst 21881 8 13 2903 21883
subst 20317 21876 17453 21880 21884
subst 20558 9 17453 21885 20321
intro 21886
gen 21887
mp 21866 21875 21888
gen 21889
mp 16 21863 21890
intro 21891
+ 6 193
s 20303
= 21893 21894
imp 10 21895
all 21896
+ 193 0
= 21898 17511
ind 10
+ 6 0
= 21901 1
subst 20500 1 17510 21824 20522
add0 193
law 21904
subst 21902 193 17511 21903 21905
mp 21899 21900 21906
+ 168 6
= 21908 1
s 7
s 17459
= 21911 1
s 9
s 20316
= 21914 193
refl 21913
law 21916
subst 21915 9 20303 20324 21917
= 21911 193
refl 21910
law 21920
subst 21919 7 9 2903 21921
subst 21912 21913 21894 21918 21922
addS 6 1
law 21924
subst 21909 21910 21894 21923 21925
intro 21926
gen 21927
mp 21897 21907 21928
gen 21929
mp 12 21892 21930
intro 21931
+ 0 193
= 21933 193
imp 3 21934
all 21935
+ 0 0
= 21937 0
ind 3
mp 21938 21939 4375
+ 0 6
= 21941 1
s 2
s 21869
= 21944 193
refl 21943
law 21946
subst 21945 2 1 2903 21947
addS 0 1
law 21949
subst 21942 21943 193 21948 21950
intro 21951
gen 21952
mp 21936 21940 21953
mp 4 21932 21954"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n2) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n0) → False)) → False) → (((Nat.succ 0) + n3) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n4) → False)) → False) → (n5 = 0)) → ((((∀ n8 : Nat, (((n4 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n4 + n8) = n3) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n5) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n0) → False)) → False) → (((Nat.succ 0) + n6) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n6) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n5 + n7)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n2 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n2) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n0)) → (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n4)) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((n4 + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n4 + n8) = n3) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n5) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n0)) → (((Nat.succ 0) + n6) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0))) → ((((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n6)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n6) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → (n2 = (n5 + n7)))))))))))))))))) :=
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
