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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n8
s 9
+ 10 1
v n7
= 11 12
imp 13 5
all 14
imp 15 5
v n5
z
= 17 18
imp 16 19
+ 12 1
= 21 9
imp 22 5
all 23
imp 24 5
v n10
v n3
+ 26 27
v n11
= 28 29
s 18
s 31
+ 32 1
* 31 0
s 34
= 33 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 31
= 3 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 3
+ 49 1
v n16
= 50 51
imp 52 5
all 53
imp 54 5
s 0
+ 56 1
* 49 27
s 58
= 57 59
imp 60 5
all 61
imp 62 5
v n4
* 1 59
+ 65 0
= 64 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 63 71
imp 72 5
* 49 0
s 74
+ 75 1
s 49
* 77 27
s 78
= 76 79
imp 80 5
all 81
imp 82 5
* 1 79
+ 84 74
= 64 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 83 90
imp 91 5
imp 73 92
imp 55 93
all 94
all 95
s 17
+ 97 1
v n14
s 99
* 100 0
s 101
= 98 102
imp 103 5
all 104
imp 105 5
* 1 102
+ 107 17
= 3 108
imp 109 5
all 110
imp 111 5
imp 112 5
imp 106 113
imp 114 5
imp 115 5
imp 96 116
imp 117 5
imp 118 5
imp 48 119
imp 120 5
imp 121 5
all 122
imp 123 5
imp 124 5
all 125
imp 126 5
v n15
= 50 128
imp 129 5
all 130
imp 131 5
imp 132 93
all 133
all 134
s 64
+ 136 1
v n13
s 138
* 139 0
s 140
= 137 141
imp 142 5
all 143
imp 144 5
* 1 141
+ 146 64
= 3 147
imp 148 5
all 149
imp 150 5
imp 151 5
imp 145 152
imp 153 5
imp 154 5
imp 135 155
imp 156 5
imp 157 5
imp 48 158
imp 159 5
imp 160 5
all 161
imp 162 5
imp 163 5
all 164
imp 165 5
= 50 9
imp 167 5
all 168
imp 169 5
imp 170 93
all 171
all 172
s 27
+ 174 1
v n6
s 176
* 177 0
s 178
= 175 179
imp 180 5
all 181
imp 182 5
* 1 179
+ 184 27
= 3 185
imp 186 5
all 187
imp 188 5
imp 189 5
imp 183 190
imp 191 5
imp 192 5
imp 173 193
imp 194 5
imp 195 5
imp 48 196
imp 197 5
imp 198 5
all 199
imp 200 5
imp 201 5
all 202
imp 203 5
* 0 1
v n9
* 205 206
= 207 3
imp 208 5
imp 204 209
imp 210 5
imp 211 5
imp 166 212
imp 213 5
imp 214 5
imp 127 215
imp 216 5
imp 217 5
imp 30 218
imp 219 5
imp 220 5
all 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 226 5
all 227
imp 228 5
imp 229 5
all 230
imp 231 5
imp 25 232
imp 233 5
imp 20 234
imp 235 5
v n12
= 50 237
imp 238 5
all 239
imp 240 5
imp 241 93
all 242
all 243
s 12
+ 245 1
s 26
* 247 0
s 248
= 246 249
imp 250 5
all 251
imp 252 5
* 1 249
+ 254 12
= 3 255
imp 256 5
all 257
imp 258 5
imp 259 5
imp 253 260
imp 261 5
imp 262 5
imp 244 263
imp 264 5
imp 265 5
imp 48 266
imp 267 5
imp 268 5
all 269
imp 270 5
imp 271 5
all 272
imp 273 5
= 50 29
imp 275 5
all 276
imp 277 5
imp 278 93
all 279
all 280
+ 177 1
s 206
* 283 0
s 284
= 282 285
imp 286 5
all 287
imp 288 5
* 1 285
+ 290 176
= 3 291
imp 292 5
all 293
imp 294 5
imp 295 5
imp 289 296
imp 297 5
imp 298 5
imp 281 299
imp 300 5
imp 301 5
imp 48 302
imp 303 5
imp 304 5
all 305
imp 306 5
imp 307 5
all 308
imp 309 5
+ 176 3
= 311 12
imp 25 312
+ 9 1
= 314 12
imp 315 5
all 316
imp 317 5
= 3 18
imp 318 319
imp 320 5
imp 313 321
imp 322 5
= 50 12
imp 324 5
all 325
imp 326 5
imp 327 93
all 328
all 329
* 97 0
s 331
= 137 332
imp 333 5
all 334
imp 335 5
* 1 332
+ 337 64
= 3 338
imp 339 5
all 340
imp 341 5
imp 342 5
imp 336 343
imp 344 5
imp 345 5
imp 330 346
imp 347 5
imp 348 5
imp 48 349
imp 350 5
imp 351 5
all 352
imp 353 5
imp 354 5
all 355
imp 356 5
* 27 0
= 358 18
= 1 18
imp 359 360
+ 31 1
* 64 3
= 362 363
imp 364 5
all 365
imp 366 5
* 17 27
= 57 368
imp 369 5
all 370
imp 371 5
* 363 0
+ 373 1
= 374 17
imp 375 5
imp 372 376
imp 377 5
imp 378 5
all 379
imp 380 5
imp 367 381
imp 382 5
imp 361 383
imp 384 5
= 17 1
imp 385 386
imp 357 387
imp 323 388
imp 310 389
imp 274 390
imp 236 391
all 392
all 393
all 394
all 395
all 396
all 397
imp 8 398
all 399
all 400"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 17
+ 130 1
+ 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 17
+ 143 1
* 109 5
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 86
all 159
imp 160 86
imp 105 161
all 162
all 163
= 7 5
imp 165 86
all 166
imp 167 86
imp 168 86
all 169
= 157 5
imp 171 86
all 172
imp 173 86
imp 101 86
imp 174 175
all 176
all 177
= 1 0
imp 179 86
s 1
= 5 181
imp 182 86
all 183
imp 184 86
imp 180 185
all 186
imp 105 86
= 8 17
imp 189 86
all 190
imp 191 86
imp 188 192
all 193
all 194
imp 175 174
imp 105 196
all 197
all 198
imp 192 101
imp 105 200
all 201
all 202
+ 51 1
= 204 5
imp 205 86
all 206
imp 207 86
imp 208 185
all 209
= 7 17
imp 211 86
all 212
imp 213 86
imp 188 214
all 215
all 216
s 124
+ 218 1
v n5
s 220
= 219 221
imp 222 86
all 223
imp 224 86
* 218 5
+ 226 109
= 227 220
* 218 1
+ 229 17
= 230 220
imp 231 192
imp 228 232
imp 225 233
all 234
all 235
all 236
all 237
all 238
all 239
s 109
+ 241 1
= 242 220
imp 243 86
all 244
imp 245 86
* 124 109
+ 247 17
= 248 220
imp 249 86
imp 246 250
imp 251 86
= 7 220
imp 253 86
all 254
imp 255 86
* 124 5
+ 257 1
= 258 220
imp 259 86
imp 256 260
imp 261 86
= 109 5
= 17 1
imp 264 86
imp 263 265
imp 266 86
imp 262 267
imp 252 268
all 269
all 270
all 271
all 272
all 273
all 274
= 17 0
= 5 0
imp 276 277
= 204 109
imp 279 86
all 280
imp 281 86
= 7 124
imp 283 86
all 284
imp 285 86
* 109 17
+ 287 1
= 288 124
imp 289 86
imp 286 290
imp 291 86
imp 292 86
all 293
imp 294 86
imp 282 295
imp 296 86
imp 278 297
imp 298 86
imp 276 179
+ 145 1
= 301 124
imp 302 86
imp 286 303
imp 304 86
imp 305 86
all 306
imp 307 86
imp 282 308
imp 309 86
imp 300 310
imp 311 86
imp 312 101
imp 299 313
all 314
all 315
all 316
all 317
= 7 109
imp 319 86
all 320
imp 321 86
+ 66 1
= 323 109
imp 324 86
imp 322 325
imp 326 86
imp 327 299
all 328
all 329
all 330
all 331
= 204 247
imp 333 86
all 334
imp 335 86
* 287 5
= 337 124
= 287 0
imp 339 179
* 220 124
= 7 341
imp 342 86
all 343
imp 344 86
* 247 5
+ 346 1
= 347 220
imp 348 86
imp 345 349
imp 350 86
imp 351 86
all 352
imp 353 86
imp 336 354
imp 355 86
imp 340 356
imp 357 86
imp 358 101
imp 338 359
imp 336 360
all 361
all 362
all 363
all 364
all 365
= 204 17
imp 367 86
all 368
imp 369 86
= 204 66
imp 371 86
all 372
imp 373 86
imp 208 374
imp 370 375
all 376
all 377
= 157 241
imp 379 86
all 380
imp 381 86
* 241 1
+ 383 17
= 384 124
imp 385 86
all 386
imp 387 86
imp 388 86
imp 382 389
imp 390 86
= 7 241
imp 392 86
all 393
imp 394 86
+ 383 5
= 396 124
imp 397 86
all 398
imp 399 86
imp 400 86
imp 395 401
imp 402 86
imp 403 101
imp 391 404
all 405
all 406
all 407
all 408
* 156 109
s 410
= 7 411
imp 412 86
all 413
imp 414 86
* 1 411
+ 416 5
= 124 417
imp 418 86
all 419
imp 420 86
imp 421 86
imp 415 422
imp 423 86
* 411 1
+ 425 5
= 426 124
imp 427 86
all 428
imp 429 86
imp 430 86
imp 415 431
imp 432 86
imp 424 433
all 434
all 435
all 436
all 437
* 241 124
s 439
= 157 440
imp 441 86
all 442
imp 443 86
* 1 440
+ 445 17
= 220 446
imp 447 86
all 448
imp 449 86
imp 450 86
imp 444 451
imp 452 86
= 7 440
imp 454 86
all 455
imp 456 86
+ 445 5
= 220 458
imp 459 86
all 460
imp 461 86
imp 462 86
imp 457 463
imp 464 86
imp 465 101
imp 453 466
all 467
all 468
all 469
all 470
all 471
s 51
+ 473 1
* 51 5
s 475
= 474 476
imp 477 86
all 478
imp 479 86
* 1 476
+ 481 51
= 17 482
imp 483 86
all 484
imp 485 86
imp 486 86
imp 480 487
imp 488 86
= 157 0
imp 490 86
all 491
imp 492 86
* 156 5
s 494
+ 495 1
s 156
* 497 109
s 498
= 496 499
imp 500 86
all 501
imp 502 86
* 1 499
+ 504 494
= 124 505
imp 506 86
all 507
imp 508 86
imp 509 86
imp 503 510
imp 511 86
imp 424 512
imp 493 513
all 514
all 515
= 242 476
imp 517 86
all 518
imp 519 86
+ 481 109
= 17 521
imp 522 86
all 523
imp 524 86
imp 525 86
imp 520 526
imp 527 86
imp 528 86
imp 516 529
imp 530 86
imp 531 86
imp 489 532
imp 533 86
imp 534 86
all 535
imp 536 86
imp 537 86
all 538
imp 539 86
= 1 51
imp 540 541
all 542
= 204 6
imp 544 86
all 545
imp 546 86
all 547
= 396 17
imp 549 86
all 550
imp 551 86
imp 552 86
imp 395 553
imp 554 86
imp 555 86
all 556
imp 557 86
all 558
all 559
imp 433 424
all 561
all 562
all 563
all 564
imp 424 86
all 566
imp 567 86
all 568
all 569
all 570
v n6
s 572
= 157 573
imp 574 86
all 575
imp 576 86
imp 577 513
all 578
all 579
s 218
* 581 5
s 582
= 242 583
imp 584 86
all 585
imp 586 86
* 1 583
+ 588 109
= 17 589
imp 590 86
all 591
imp 592 86
imp 593 86
imp 587 594
imp 595 86
imp 596 86
imp 580 597
imp 598 86
imp 599 86
imp 489 600
imp 601 86
imp 602 86
all 603
imp 604 86
imp 605 86
all 606
imp 607 86
v n7
= 157 609
imp 610 86
all 611
imp 612 86
imp 613 513
all 614
all 615
* 221 5
s 617
= 242 618
imp 619 86
all 620
imp 621 86
* 1 618
+ 623 109
= 17 624
imp 625 86
all 626
imp 627 86
imp 628 86
imp 622 629
imp 630 86
imp 631 86
imp 616 632
imp 633 86
imp 634 86
imp 489 635
imp 636 86
imp 637 86
all 638
imp 639 86
imp 640 86
all 641
imp 642 86
* 156 1
= 5 644
imp 645 86
imp 643 646
imp 647 86
imp 648 86
all 649
imp 650 86
imp 608 651
all 652
all 653
= 157 572
imp 655 86
all 656
imp 657 86
imp 658 513
all 659
all 660
s 226
= 242 662
imp 663 86
all 664
imp 665 86
* 1 662
+ 667 109
= 17 668
imp 669 86
all 670
imp 671 86
imp 672 86
imp 666 673
imp 674 86
imp 675 86
imp 661 676
imp 677 86
imp 678 86
imp 489 679
imp 680 86
imp 681 86
all 682
imp 683 86
imp 684 86
all 685
imp 686 86
imp 687 208
all 688
all 689
= 219 618
imp 691 86
all 692
imp 693 86
+ 623 124
= 17 695
imp 696 86
all 697
imp 698 86
imp 699 86
imp 694 700
imp 701 86
imp 702 86
imp 616 703
imp 704 86
imp 705 86
imp 489 706
imp 707 86
imp 708 86
all 709
imp 710 86
imp 711 86
all 712
imp 713 86
imp 643 101
imp 714 715
all 716
all 717
all 718
s 609
+ 720 1
= 721 572
imp 722 86
all 723
imp 724 86
= 124 0
imp 725 726
+ 572 1
= 728 609
imp 729 86
all 730
imp 731 86
v n9
+ 733 109
v n10
= 734 735
v n15
= 157 737
imp 738 86
all 739
imp 740 86
imp 741 513
all 742
all 743
+ 221 1
v n13
s 746
* 747 5
s 748
= 745 749
imp 750 86
all 751
imp 752 86
* 1 749
+ 754 220
= 17 755
imp 756 86
all 757
imp 758 86
imp 759 86
imp 753 760
imp 761 86
imp 762 86
imp 744 763
imp 764 86
imp 765 86
imp 489 766
imp 767 86
imp 768 86
all 769
imp 770 86
imp 771 86
all 772
imp 773 86
v n14
= 157 775
imp 776 86
all 777
imp 778 86
imp 779 513
all 780
all 781
v n12
s 783
* 784 5
s 785
= 219 786
imp 787 86
all 788
imp 789 86
* 1 786
+ 791 124
= 17 792
imp 793 86
all 794
imp 795 86
imp 796 86
imp 790 797
imp 798 86
imp 799 86
imp 782 800
imp 801 86
imp 802 86
imp 489 803
imp 804 86
imp 805 86
all 806
imp 807 86
imp 808 86
all 809
imp 810 86
v n8
= 157 812
imp 813 86
all 814
imp 815 86
imp 816 513
all 817
all 818
* 573 5
s 820
= 242 821
imp 822 86
all 823
imp 824 86
* 1 821
+ 826 109
= 17 827
imp 828 86
all 829
imp 830 86
imp 831 86
imp 825 832
imp 833 86
imp 834 86
imp 819 835
imp 836 86
imp 837 86
imp 489 838
imp 839 86
imp 840 86
all 841
imp 842 86
imp 843 86
all 844
imp 845 86
* 56 812
= 847 17
imp 848 86
imp 846 849
imp 850 86
imp 851 86
imp 811 852
imp 853 86
imp 854 86
imp 774 855
imp 856 86
imp 857 86
imp 736 858
imp 859 86
imp 860 86
all 861
imp 862 86
imp 863 86
all 864
imp 865 86
imp 866 86
all 867
imp 868 86
imp 869 86
all 870
imp 871 86
imp 732 872
imp 873 86
imp 727 874
imp 875 86
+ 220 109
= 877 572
v n11
= 157 879
imp 880 86
all 881
imp 882 86
imp 883 513
all 884
all 885
s 733
* 887 5
s 888
= 745 889
imp 890 86
all 891
imp 892 86
* 1 889
+ 894 220
= 17 895
imp 896 86
all 897
imp 898 86
imp 899 86
imp 893 900
imp 901 86
imp 902 86
imp 886 903
imp 904 86
imp 905 86
imp 489 906
imp 907 86
imp 908 86
all 909
imp 910 86
imp 911 86
all 912
imp 913 86
= 157 735
imp 915 86
all 916
imp 917 86
imp 918 513
all 919
all 920
s 812
* 922 5
s 923
= 219 924
imp 925 86
all 926
imp 927 86
* 1 924
+ 929 124
= 17 930
imp 931 86
all 932
imp 933 86
imp 934 86
imp 928 935
imp 936 86
imp 937 86
imp 921 938
imp 939 86
imp 940 86
imp 489 941
imp 942 86
imp 943 86
all 944
imp 945 86
imp 946 86
all 947
imp 948 86
* 56 124
= 950 17
imp 846 951
imp 949 952
imp 914 953
imp 878 954
imp 876 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
= 145 0
imp 964 179
= 204 143
imp 966 86
all 967
imp 968 86
* 220 109
= 7 970
imp 971 86
all 972
imp 973 86
* 143 5
+ 975 1
= 976 220
imp 977 86
imp 974 978
imp 979 86
imp 980 86
all 981
imp 982 86
imp 969 983
imp 984 86
imp 965 985
imp 986 86
* 145 220
= 988 124
= 204 970
imp 990 86
all 991
imp 992 86
* 143 572
= 994 220
= 143 0
imp 996 179
* 572 124
= 7 998
imp 999 86
all 1000
imp 1001 86
* 970 5
+ 1003 1
= 1004 572
imp 1005 86
imp 1002 1006
imp 1007 86
imp 1008 86
all 1009
imp 1010 86
imp 993 1011
imp 1012 86
imp 997 1013
imp 1014 86
= 572 1
imp 1015 1016
imp 995 1017
imp 993 1018
= 204 998
imp 1020 86
all 1021
imp 1022 86
= 1003 572
= 970 0
imp 1025 179
* 609 220
= 7 1027
imp 1028 86
all 1029
imp 1030 86
* 998 5
+ 1032 1
= 1033 609
imp 1034 86
imp 1031 1035
imp 1036 86
imp 1037 86
all 1038
imp 1039 86
imp 1023 1040
imp 1041 86
imp 1026 1042
imp 1043 86
imp 1044 101
imp 1024 1045
imp 1023 1046
all 1047
* 609 109
= 204 1049
imp 1050 86
all 1051
imp 1052 86
* 572 17
* 1054 5
= 1055 609
= 1054 0
imp 1057 179
* 812 124
= 7 1059
imp 1060 86
all 1061
imp 1062 86
* 1049 5
+ 1064 1
= 1065 812
imp 1066 86
imp 1063 1067
imp 1068 86
imp 1069 86
all 1070
imp 1071 86
imp 1053 1072
imp 1073 86
imp 1058 1074
imp 1075 86
imp 1076 101
imp 1056 1077
imp 1053 1078
all 1079
all 1080
= 337 812
= 347 733
imp 1083 86
imp 345 1084
imp 1085 86
imp 1086 86
all 1087
imp 1088 86
imp 336 1089
imp 1090 86
imp 340 1091
imp 1092 86
imp 1093 101
imp 1082 1094
imp 336 1095
all 1096
all 1097
all 1098
hyp
spec 365 124 1100
spec 1099 109 1101
spec 1081 5 1102
spec 1048 220 1103
spec 1019 1 1104
= 204 124
imp 1106 86
all 1107
imp 1108 86
= 204 220
imp 1110 86
all 1111
imp 1112 86
* 220 5
= 204 1114
imp 1115 86
all 1116
imp 1117 86
imp 208 1118
imp 1113 1119
spec 377 109 1100
spec 1120 5 1121
+ 573 1
= 1123 889
imp 1124 86
all 1125
imp 1126 86
+ 894 572
= 17 1128
imp 1129 86
all 1130
imp 1131 86
imp 1132 86
imp 1127 1133
imp 1134 86
imp 1135 86
imp 886 1136
imp 1137 86
imp 1138 86
imp 489 1139
imp 1140 86
imp 1141 86
all 1142
imp 1143 86
imp 1144 86
all 1145
imp 1146 86
= 157 783
imp 1148 86
all 1149
imp 1150 86
imp 1151 513
all 1152
all 1153
s 735
* 1155 5
s 1156
= 242 1157
imp 1158 86
all 1159
imp 1160 86
* 1 1157
+ 1162 109
= 17 1163
imp 1164 86
all 1165
imp 1166 86
imp 1167 86
imp 1161 1168
imp 1169 86
imp 1170 86
imp 1154 1171
imp 1172 86
imp 1173 86
imp 489 1174
imp 1175 86
imp 1176 86
all 1177
imp 1178 86
imp 1179 86
all 1180
imp 1181 86
imp 1182 208
spec 689 572 1100
spec 1183 109 1184
mp 1147 1185 1100
mp 1109 1122 1186
imp 846 208
spec 689 17 1100
spec 1188 5 1189
mp 714 1190 1100
mp 370 1187 1191
mp 969 1105 1192
= 721 1157
imp 1194 86
all 1195
imp 1196 86
+ 1162 609
= 17 1198
imp 1199 86
all 1200
imp 1201 86
imp 1202 86
imp 1197 1203
imp 1204 86
imp 1205 86
imp 1154 1206
imp 1207 86
imp 1208 86
imp 489 1209
imp 1210 86
imp 1211 86
all 1212
imp 1213 86
imp 1214 86
all 1215
imp 1216 86
+ 572 17
= 1218 609
+ 922 1
= 1220 609
imp 1221 86
all 1222
imp 1223 86
= 220 0
imp 1224 1225
+ 609 1
= 1227 812
imp 1228 86
all 1229
imp 1230 86
+ 735 109
= 1232 879
v n16
= 157 1234
imp 1235 86
all 1236
imp 1237 86
imp 1238 513
all 1239
all 1240
s 775
* 1242 5
s 1243
= 745 1244
imp 1245 86
all 1246
imp 1247 86
* 1 1244
+ 1249 220
= 17 1250
imp 1251 86
all 1252
imp 1253 86
imp 1254 86
imp 1248 1255
imp 1256 86
imp 1257 86
imp 1241 1258
imp 1259 86
imp 1260 86
imp 489 1261
imp 1262 86
imp 1263 86
all 1264
imp 1265 86
imp 1266 86
all 1267
imp 1268 86
= 219 749
imp 1270 86
all 1271
imp 1272 86
+ 754 124
= 17 1274
imp 1275 86
all 1276
imp 1277 86
imp 1278 86
imp 1273 1279
imp 1280 86
imp 1281 86
imp 744 1282
imp 1283 86
imp 1284 86
imp 489 1285
imp 1286 86
imp 1287 86
all 1288
imp 1289 86
imp 1290 86
all 1291
imp 1292 86
* 56 733
= 1294 17
imp 1295 86
imp 846 1296
imp 1297 86
imp 1298 86
imp 1293 1299
imp 1300 86
imp 1301 86
imp 1269 1302
imp 1303 86
imp 1304 86
imp 1233 1305
imp 1306 86
imp 1307 86
all 1308
imp 1309 86
imp 1310 86
all 1311
imp 1312 86
imp 1313 86
all 1314
imp 1315 86
imp 1316 86
all 1317
imp 1318 86
imp 1231 1319
imp 1320 86
imp 1226 1321
imp 1322 86
+ 887 1
= 1324 812
imp 1325 86
all 1326
imp 1327 86
= 572 0
imp 1328 1329
+ 812 1
= 1331 733
imp 1332 86
all 1333
imp 1334 86
+ 879 109
= 1336 783
v n17
= 157 1338
imp 1339 86
all 1340
imp 1341 86
imp 1342 513
all 1343
all 1344
s 737
* 1346 5
s 1347
= 745 1348
imp 1349 86
all 1350
imp 1351 86
* 1 1348
+ 1353 220
= 17 1354
imp 1355 86
all 1356
imp 1357 86
imp 1358 86
imp 1352 1359
imp 1360 86
imp 1361 86
imp 1345 1362
imp 1363 86
imp 1364 86
imp 489 1365
imp 1366 86
imp 1367 86
all 1368
imp 1369 86
imp 1370 86
all 1371
imp 1372 86
= 219 1244
imp 1374 86
all 1375
imp 1376 86
+ 1249 124
= 17 1378
imp 1379 86
all 1380
imp 1381 86
imp 1382 86
imp 1377 1383
imp 1384 86
imp 1385 86
imp 1241 1386
imp 1387 86
imp 1388 86
imp 489 1389
imp 1390 86
imp 1391 86
all 1392
imp 1393 86
imp 1394 86
all 1395
imp 1396 86
* 56 735
= 1398 17
imp 1399 86
imp 846 1400
imp 1401 86
imp 1402 86
imp 1397 1403
imp 1404 86
imp 1405 86
imp 1373 1406
imp 1407 86
imp 1408 86
imp 1337 1409
imp 1410 86
imp 1411 86
all 1412
imp 1413 86
imp 1414 86
all 1415
imp 1416 86
imp 1417 86
all 1418
imp 1419 86
imp 1420 86
all 1421
imp 1422 86
imp 1335 1423
imp 1424 86
imp 1330 1425
imp 1426 86
+ 609 109
= 1428 812
= 157 746
imp 1430 86
all 1431
imp 1432 86
imp 1433 513
all 1434
all 1435
s 879
* 1437 5
s 1438
= 1220 1439
imp 1440 86
all 1441
imp 1442 86
* 1 1439
+ 1444 812
= 17 1445
imp 1446 86
all 1447
imp 1448 86
imp 1449 86
imp 1443 1450
imp 1451 86
imp 1452 86
imp 1436 1453
imp 1454 86
imp 1455 86
imp 489 1456
imp 1457 86
imp 1458 86
all 1459
imp 1460 86
imp 1461 86
all 1462
imp 1463 86
* 124 1
* 1465 572
= 1466 220
imp 846 1467
imp 1217 1468
imp 1464 1469
imp 1429 1470
imp 1427 1471
+ 1155 1
= 1473 733
imp 1474 86
all 1475
imp 1476 86
= 609 0
imp 1477 1478
+ 733 1
= 1480 735
imp 1481 86
all 1482
imp 1483 86
+ 783 109
= 1485 746
v n18
= 157 1487
imp 1488 86
all 1489
imp 1490 86
imp 1491 513
all 1492
all 1493
s 1234
* 1495 5
s 1496
= 745 1497
imp 1498 86
all 1499
imp 1500 86
* 1 1497
+ 1502 220
= 17 1503
imp 1504 86
all 1505
imp 1506 86
imp 1507 86
imp 1501 1508
imp 1509 86
imp 1510 86
imp 1494 1511
imp 1512 86
imp 1513 86
imp 489 1514
imp 1515 86
imp 1516 86
all 1517
imp 1518 86
imp 1519 86
all 1520
imp 1521 86
= 219 1348
imp 1523 86
all 1524
imp 1525 86
+ 1353 124
= 17 1527
imp 1528 86
all 1529
imp 1530 86
imp 1531 86
imp 1526 1532
imp 1533 86
imp 1534 86
imp 1345 1535
imp 1536 86
imp 1537 86
imp 489 1538
imp 1539 86
imp 1540 86
all 1541
imp 1542 86
imp 1543 86
all 1544
imp 1545 86
* 56 879
= 1547 17
imp 1548 86
imp 846 1549
imp 1550 86
imp 1551 86
imp 1546 1552
imp 1553 86
imp 1554 86
imp 1522 1555
imp 1556 86
imp 1557 86
imp 1486 1558
imp 1559 86
imp 1560 86
all 1561
imp 1562 86
imp 1563 86
all 1564
imp 1565 86
imp 1566 86
all 1567
imp 1568 86
imp 1569 86
all 1570
imp 1571 86
imp 1484 1572
imp 1573 86
imp 1479 1574
imp 1575 86
+ 812 124
= 1577 733
= 1324 786
imp 1579 86
all 1580
imp 1581 86
+ 791 733
= 17 1583
imp 1584 86
all 1585
imp 1586 86
imp 1587 86
imp 1582 1588
imp 1589 86
imp 1590 86
imp 782 1591
imp 1592 86
imp 1593 86
imp 489 1594
imp 1595 86
imp 1596 86
all 1597
imp 1598 86
imp 1599 86
all 1600
imp 1601 86
= 219 1439
imp 1603 86
all 1604
imp 1605 86
+ 1444 124
= 17 1607
imp 1608 86
all 1609
imp 1610 86
imp 1611 86
imp 1606 1612
imp 1613 86
imp 1614 86
imp 1436 1615
imp 1616 86
imp 1617 86
imp 489 1618
imp 1619 86
imp 1620 86
all 1621
imp 1622 86
imp 1623 86
all 1624
imp 1625 86
= 157 733
imp 1627 86
all 1628
imp 1629 86
imp 1630 513
all 1631
all 1632
* 720 5
s 1634
= 242 1635
imp 1636 86
all 1637
imp 1638 86
* 1 1635
+ 1640 109
= 17 1641
imp 1642 86
all 1643
imp 1644 86
imp 1645 86
imp 1639 1646
imp 1647 86
imp 1648 86
imp 1633 1649
imp 1650 86
imp 1651 86
imp 489 1652
imp 1653 86
imp 1654 86
all 1655
imp 1656 86
imp 1657 86
all 1658
imp 1659 86
* 56 609
= 1661 572
imp 1660 1662
imp 1626 1663
imp 1602 1664
imp 1578 1665
imp 1576 1666
all 1667
+ 1437 1
= 1669 735
imp 1670 86
all 1671
imp 1672 86
= 812 0
imp 1673 1674
+ 735 1
= 1676 879
imp 1677 86
all 1678
imp 1679 86
+ 746 109
= 1681 775
v n19
= 157 1683
imp 1684 86
all 1685
imp 1686 86
imp 1687 513
all 1688
all 1689
s 1338
* 1691 5
s 1692
= 745 1693
imp 1694 86
all 1695
imp 1696 86
* 1 1693
+ 1698 220
= 17 1699
imp 1700 86
all 1701
imp 1702 86
imp 1703 86
imp 1697 1704
imp 1705 86
imp 1706 86
imp 1690 1707
imp 1708 86
imp 1709 86
imp 489 1710
imp 1711 86
imp 1712 86
all 1713
imp 1714 86
imp 1715 86
all 1716
imp 1717 86
= 219 1497
imp 1719 86
all 1720
imp 1721 86
+ 1502 124
= 17 1723
imp 1724 86
all 1725
imp 1726 86
imp 1727 86
imp 1722 1728
imp 1729 86
imp 1730 86
imp 1494 1731
imp 1732 86
imp 1733 86
imp 489 1734
imp 1735 86
imp 1736 86
all 1737
imp 1738 86
imp 1739 86
all 1740
imp 1741 86
* 56 783
= 1743 17
imp 1744 86
imp 846 1745
imp 1746 86
imp 1747 86
imp 1742 1748
imp 1749 86
imp 1750 86
imp 1718 1751
imp 1752 86
imp 1753 86
imp 1682 1754
imp 1755 86
imp 1756 86
all 1757
imp 1758 86
imp 1759 86
all 1760
imp 1761 86
imp 1762 86
all 1763
imp 1764 86
imp 1765 86
all 1766
imp 1767 86
imp 1680 1768
imp 1769 86
imp 1675 1770
imp 1771 86
+ 733 220
= 1773 735
= 242 924
imp 1775 86
all 1776
imp 1777 86
+ 929 109
= 17 1779
imp 1780 86
all 1781
imp 1782 86
imp 1783 86
imp 1778 1784
imp 1785 86
imp 1786 86
imp 921 1787
imp 1788 86
imp 1789 86
imp 489 1790
imp 1791 86
imp 1792 86
all 1793
imp 1794 86
imp 1795 86
all 1796
imp 1797 86
imp 1798 848
imp 811 1799
imp 774 1800
imp 1774 1801
imp 1772 1802
all 1803
all 1804
+ 784 1
= 1806 879
imp 1807 86
all 1808
imp 1809 86
= 733 0
imp 1810 1811
+ 879 1
= 1813 783
imp 1814 86
all 1815
imp 1816 86
+ 775 109
= 1818 737
v n20
= 157 1820
imp 1821 86
all 1822
imp 1823 86
imp 1824 513
all 1825
all 1826
s 1487
* 1828 5
s 1829
= 745 1830
imp 1831 86
all 1832
imp 1833 86
* 1 1830
+ 1835 220
= 17 1836
imp 1837 86
all 1838
imp 1839 86
imp 1840 86
imp 1834 1841
imp 1842 86
imp 1843 86
imp 1827 1844
imp 1845 86
imp 1846 86
imp 489 1847
imp 1848 86
imp 1849 86
all 1850
imp 1851 86
imp 1852 86
all 1853
imp 1854 86
= 219 1693
imp 1856 86
all 1857
imp 1858 86
+ 1698 124
= 17 1860
imp 1861 86
all 1862
imp 1863 86
imp 1864 86
imp 1859 1865
imp 1866 86
imp 1867 86
imp 1690 1868
imp 1869 86
imp 1870 86
imp 489 1871
imp 1872 86
imp 1873 86
all 1874
imp 1875 86
imp 1876 86
all 1877
imp 1878 86
* 56 746
= 1880 17
imp 1881 86
imp 846 1882
imp 1883 86
imp 1884 86
imp 1879 1885
imp 1886 86
imp 1887 86
imp 1855 1888
imp 1889 86
imp 1890 86
imp 1819 1891
imp 1892 86
imp 1893 86
all 1894
imp 1895 86
imp 1896 86
all 1897
imp 1898 86
imp 1899 86
all 1900
imp 1901 86
imp 1902 86
all 1903
imp 1904 86
imp 1817 1905
imp 1906 86
imp 1812 1907
imp 1908 86
imp 846 1295
imp 1293 1910
imp 1269 1911
imp 1233 1912
imp 1909 1913
all 1914
all 1915
all 1916
+ 747 1
= 1918 783
imp 1919 86
all 1920
imp 1921 86
imp 1922 726
+ 783 1
= 1924 746
imp 1925 86
all 1926
imp 1927 86
+ 737 109
= 1929 1234
v n21
= 157 1931
imp 1932 86
all 1933
imp 1934 86
imp 1935 513
all 1936
all 1937
s 1683
* 1939 5
s 1940
= 745 1941
imp 1942 86
all 1943
imp 1944 86
* 1 1941
+ 1946 220
= 17 1947
imp 1948 86
all 1949
imp 1950 86
imp 1951 86
imp 1945 1952
imp 1953 86
imp 1954 86
imp 1938 1955
imp 1956 86
imp 1957 86
imp 489 1958
imp 1959 86
imp 1960 86
all 1961
imp 1962 86
imp 1963 86
all 1964
imp 1965 86
= 219 1830
imp 1967 86
all 1968
imp 1969 86
+ 1835 124
= 17 1971
imp 1972 86
all 1973
imp 1974 86
imp 1975 86
imp 1970 1976
imp 1977 86
imp 1978 86
imp 1827 1979
imp 1980 86
imp 1981 86
imp 489 1982
imp 1983 86
imp 1984 86
all 1985
imp 1986 86
imp 1987 86
all 1988
imp 1989 86
imp 1990 852
imp 1991 86
imp 1992 86
imp 1966 1993
imp 1994 86
imp 1995 86
imp 1930 1996
imp 1997 86
imp 1998 86
all 1999
imp 2000 86
imp 2001 86
all 2002
imp 2003 86
imp 2004 86
all 2005
imp 2006 86
imp 2007 86
all 2008
imp 2009 86
imp 1928 2010
imp 2011 86
imp 1923 2012
imp 2013 86
imp 1397 952
imp 1373 2015
imp 1337 2016
imp 2014 2017
all 2018
all 2019
all 2020
all 2021
+ 1242 1
= 2023 572
imp 2024 86
all 2025
imp 2026 86
imp 2027 726
= 728 775
imp 2029 86
all 2030
imp 2031 86
= 734 1338
v n22
= 157 2034
imp 2035 86
all 2036
imp 2037 86
imp 2038 513
all 2039
all 2040
s 1820
* 2042 5
s 2043
= 745 2044
imp 2045 86
all 2046
imp 2047 86
* 1 2044
+ 2049 220
= 17 2050
imp 2051 86
all 2052
imp 2053 86
imp 2054 86
imp 2048 2055
imp 2056 86
imp 2057 86
imp 2041 2058
imp 2059 86
imp 2060 86
imp 489 2061
imp 2062 86
imp 2063 86
all 2064
imp 2065 86
imp 2066 86
all 2067
imp 2068 86
imp 2069 855
imp 2070 86
imp 2071 86
imp 2033 2072
imp 2073 86
imp 2074 86
all 2075
imp 2076 86
imp 2077 86
all 2078
imp 2079 86
imp 2080 86
all 2081
imp 2082 86
imp 2083 86
all 2084
imp 2085 86
imp 2032 2086
imp 2087 86
imp 2028 2088
imp 2089 86
= 877 746
imp 1522 953
imp 2091 2092
imp 2090 2093
all 2094
all 2095
all 2096
all 2097
all 2098
spec 962 609 1100
spec 2099 572 2100
spec 2022 220 2101
spec 1917 17 2102
spec 1805 124 2103
spec 1668 109 2104
spec 1472 5 2105
mp 1323 2106 1100
imp 1231 1219
= 1331 609
imp 2109 86
all 2110
imp 2111 86
imp 2112 276
imp 2113 86
imp 2108 2114
mp 2108 1100 1100
intro 2116
intro 2117
mp 2115 1100 2118
intro 2119
dne 2120
mp 1231 2121 1100
mp 1219 2107 2122
mp 1217 2123 1100
mp 1147 2124 1100
mp 714 2125 1100
mp 989 1193 2126
mp 987 2127 1100
intro 2128
intro 2129
intro 2130
intro 2131
intro 2132
intro 2133
gen 2134
gen 2135
gen 2136
gen 2137
gen 2138
gen 2139
intro 2140
gen 2141
gen 2142
intro 2143
mp 873 1100 1100
intro 2145
intro 2146
mp 875 1100 2147
intro 2148
dne 2149
spec 730 109 1100
mp 878 2151 1100
intro 2152
mp 732 2150 2153
* 66 220
= 2155 109
* 287 572
= 2157 124
* 247 609
= 2159 220
* 341 812
= 2161 572
* 572 220
* 2163 733
= 2164 1
= 1 609
= 1324 749
imp 2167 86
all 2168
imp 2169 86
+ 754 733
= 17 2171
imp 2172 86
all 2173
imp 2174 86
imp 2175 86
imp 2170 2176
imp 2177 86
imp 2178 86
imp 744 2179
imp 2180 86
imp 2181 86
imp 489 2182
imp 2183 86
imp 2184 86
all 2185
imp 2186 86
imp 2187 86
all 2188
imp 2189 86
= 1473 1244
imp 2191 86
all 2192
imp 2193 86
+ 1249 735
= 17 2195
imp 2196 86
all 2197
imp 2198 86
imp 2199 86
imp 2194 2200
imp 2201 86
imp 2202 86
imp 1241 2203
imp 2204 86
imp 2205 86
imp 489 2206
imp 2207 86
imp 2208 86
all 2209
imp 2210 86
imp 2211 86
all 2212
imp 2213 86
= 242 1244
imp 2215 86
all 2216
imp 2217 86
+ 1249 109
= 17 2219
imp 2220 86
all 2221
imp 2222 86
imp 2223 86
imp 2218 2224
imp 2225 86
imp 2226 86
imp 1241 2227
imp 2228 86
imp 2229 86
imp 489 2230
imp 2231 86
imp 2232 86
all 2233
imp 2234 86
imp 2235 86
all 2236
imp 2237 86
= 609 1
imp 2238 2239
imp 2214 2240
= 242 1348
imp 2242 86
all 2243
imp 2244 86
+ 1353 109
= 17 2246
imp 2247 86
all 2248
imp 2249 86
imp 2250 86
imp 2245 2251
imp 2252 86
imp 2253 86
imp 1345 2254
imp 2255 86
imp 2256 86
imp 489 2257
imp 2258 86
imp 2259 86
all 2260
imp 2261 86
imp 2262 86
all 2263
imp 2264 86
imp 2265 101
imp 1546 2266
all 2267
spec 718 735 1100
spec 2268 572 2269
spec 2241 17 2270
mp 2190 2271 1100
mp 774 2272 1100
refl 572
law 2274
subst 2166 572 17 2273 2275
* 1 220
* 2277 733
= 2278 109
= 1 572
= 1220 786
imp 2281 86
all 2282
imp 2283 86
+ 791 812
= 17 2285
imp 2286 86
all 2287
imp 2288 86
imp 2289 86
imp 2284 2290
imp 2291 86
imp 2292 86
imp 782 2293
imp 2294 86
imp 2295 86
imp 489 2296
imp 2297 86
imp 2298 86
all 2299
imp 2300 86
imp 2301 86
all 2302
imp 2303 86
= 242 749
imp 2305 86
all 2306
imp 2307 86
+ 754 109
= 17 2309
imp 2310 86
all 2311
imp 2312 86
imp 2313 86
imp 2308 2314
imp 2315 86
imp 2316 86
imp 744 2317
imp 2318 86
imp 2319 86
imp 489 2320
imp 2321 86
imp 2322 86
all 2323
imp 2324 86
imp 2325 86
all 2326
imp 2327 86
imp 2328 1016
imp 2190 2329
imp 2238 101
imp 1397 2331
all 2332
spec 718 733 1100
spec 2333 220 2334
spec 2330 5 2335
mp 2304 2336 1100
mp 811 2337 1100
refl 220
law 2339
subst 2280 220 5 2338 2340
* 67 733
= 2342 109
= 1 220
= 242 1439
imp 2345 86
all 2346
imp 2347 86
+ 1444 109
= 17 2349
imp 2350 86
all 2351
imp 2352 86
imp 2353 86
imp 2348 2354
imp 2355 86
imp 2356 86
imp 1436 2357
imp 2358 86
imp 2359 86
imp 489 2360
imp 2361 86
imp 2362 86
all 2363
imp 2364 86
imp 2365 86
all 2366
imp 2367 86
= 220 1
imp 2368 2369
imp 1464 2370
= 242 786
imp 2372 86
all 2373
imp 2374 86
+ 791 109
= 17 2376
imp 2377 86
all 2378
imp 2379 86
imp 2380 86
imp 2375 2381
imp 2382 86
imp 2383 86
imp 782 2384
imp 2385 86
imp 2386 86
imp 489 2387
imp 2388 86
imp 2389 86
all 2390
imp 2391 86
imp 2392 86
all 2393
imp 2394 86
imp 2395 101
imp 811 2396
all 2397
spec 718 609 1100
spec 2398 124 2399
spec 2371 1 2400
mp 1217 2401 1100
= 157 220
imp 2403 86
all 2404
imp 2405 86
imp 2406 513
all 2407
all 2408
* 241 5
s 2410
= 219 2411
imp 2412 86
all 2413
imp 2414 86
* 1 2411
+ 2416 124
= 17 2417
imp 2418 86
all 2419
imp 2420 86
imp 2421 86
imp 2415 2422
imp 2423 86
imp 2424 86
imp 2409 2425
imp 2426 86
imp 2427 86
imp 489 2428
imp 2429 86
imp 2430 86
all 2431
imp 2432 86
imp 2433 86
all 2434
imp 2435 86
+ 733 609
= 734 2437
+ 1 124
+ 1 812
= 2439 2440
= 124 812
imp 2441 2442
+ 1 220
= 2444 13
= 220 5
imp 2445 2446
all 2447
spec 46 109 1100
spec 2448 609 2449
spec 2443 733 2450
+ 735 124
= 2452 1
+ 735 812
= 1 2454
refl 2437
law 2456
subst 2455 2437 735 1100 2457
subst 2453 735 2437 2458 1100
mp 2438 2451 2459
subst 2436 109 609 2460 1100
mp 1182 2402 2461
refl 124
law 2463
subst 2344 124 1 2462 2464
subst 2343 1 124 2465 1100
subst 2279 5 220 2341 2466
subst 2165 17 572 2276 2467
intro 2468
mp 848 1100 1100
intro 2470
intro 2471
mp 850 1100 2472
intro 2473
dne 2474
mp 848 2469 2475
intro 2476
mp 846 1100 1100
intro 2478
intro 2479
mp 850 1100 2480
intro 2481
dne 2482
mp 846 2477 2483
intro 2484
mp 851 1100 1100
intro 2486
intro 2487
mp 853 1100 2488
intro 2489
dne 2490
mp 851 2485 2491
intro 2492
mp 811 1100 1100
intro 2494
intro 2495
mp 853 1100 2496
intro 2497
dne 2498
mp 811 2493 2499
intro 2500
mp 854 1100 1100
intro 2502
intro 2503
mp 856 1100 2504
intro 2505
dne 2506
mp 854 2501 2507
intro 2508
mp 774 1100 1100
intro 2510
intro 2511
mp 856 1100 2512
intro 2513
dne 2514
mp 774 2509 2515
intro 2516
mp 857 1100 1100
intro 2518
intro 2519
mp 859 1100 2520
intro 2521
dne 2522
mp 857 2517 2523
intro 2524
mp 736 1100 1100
intro 2526
intro 2527
mp 859 1100 2528
intro 2529
dne 2530
mp 736 2525 2531
intro 2532
mp 860 2533 1100
mp 2162 1100 2534
intro 2535
gen 2536
mp 862 1100 2537
intro 2538
dne 2539
mp 2160 1100 2540
intro 2541
gen 2542
mp 865 1100 2543
intro 2544
dne 2545
mp 2158 1100 2546
intro 2547
gen 2548
mp 868 1100 2549
intro 2550
dne 2551
mp 2156 1100 2552
intro 2553
gen 2554
mp 871 2154 2555
intro 2556
dne 2557
intro 2558
intro 2559
intro 2560
intro 2561
intro 2562
gen 2563
gen 2564
gen 2565
gen 2566
gen 2567
gen 2568
gen 2569
mp 963 2144 2570
intro 2571
= 157 720
imp 2573 86
all 2574
imp 2575 86
imp 2576 513
all 2577
all 2578
s 221
* 2580 5
s 2581
= 219 2582
imp 2583 86
all 2584
imp 2585 86
* 1 2582
+ 2587 124
= 17 2588
imp 2589 86
all 2590
imp 2591 86
imp 2592 86
imp 2586 2593
imp 2594 86
imp 2595 86
imp 2579 2596
imp 2597 86
imp 2598 86
imp 489 2599
imp 2600 86
imp 2601 86
all 2602
imp 2603 86
imp 2604 86
all 2605
imp 2606 86
= 242 2582
imp 2608 86
all 2609
imp 2610 86
+ 2587 109
= 17 2612
imp 2613 86
all 2614
imp 2615 86
imp 2616 86
imp 2611 2617
imp 2618 86
imp 2619 86
imp 2579 2620
imp 2621 86
imp 2622 86
imp 489 2623
imp 2624 86
imp 2625 86
all 2626
imp 2627 86
imp 2628 86
all 2629
imp 2630 86
imp 2631 101
imp 2607 2632
all 2633
all 2634
imp 718 2635
all 2636
= 219 476
imp 2638 86
all 2639
imp 2640 86
+ 481 124
= 17 2642
imp 2643 86
all 2644
imp 2645 86
imp 2646 86
imp 2641 2647
imp 2648 86
imp 2649 86
imp 516 2650
imp 2651 86
imp 2652 86
imp 489 2653
imp 2654 86
imp 2655 86
all 2656
imp 2657 86
imp 2658 86
all 2659
imp 2660 86
imp 540 101
imp 2661 2662
all 2663
all 2664
ind 718
= 1 5
spec 542 1 1100
mp 540 2668 1100
refl 1
law 2670
subst 2667 1 51 2669 2671
spec 542 5 1100
mp 2661 2673 1100
subst 264 51 1 2672 2674
intro 2675
intro 2676
gen 2677
gen 2678
mp 2665 2666 2679
= 17 383
imp 2681 86
imp 846 2682
imp 2683 86
imp 2684 86
all 2685
= 157 922
imp 2687 86
all 2688
imp 2689 86
imp 2690 513
all 2691
all 2692
s 573
* 2694 5
s 2695
= 242 2696
imp 2697 86
all 2698
imp 2699 86
* 1 2696
+ 2701 109
= 17 2702
imp 2703 86
all 2704
imp 2705 86
imp 2706 86
imp 2700 2707
imp 2708 86
imp 2709 86
imp 2693 2710
imp 2711 86
imp 2712 86
imp 489 2713
imp 2714 86
imp 2715 86
all 2716
imp 2717 86
imp 2718 86
all 2719
imp 2720 86
= 5 229
imp 2722 86
imp 1660 2723
imp 2724 86
imp 2725 86
all 2726
imp 2727 86
imp 2721 2728
spec 653 17 1100
spec 2729 5 2730
mp 2607 2731 1100
= 17 229
imp 2733 86
imp 1660 2734
imp 2735 86
imp 2736 86
all 2737
= 219 2696
imp 2739 86
all 2740
imp 2741 86
+ 2701 124
= 17 2743
imp 2744 86
all 2745
imp 2746 86
imp 2747 86
imp 2742 2748
imp 2749 86
imp 2750 86
imp 2693 2751
imp 2752 86
imp 2753 86
imp 489 2754
imp 2755 86
imp 2756 86
all 2757
imp 2758 86
imp 2759 86
all 2760
imp 2761 86
= 157 887
imp 2763 86
all 2764
imp 2765 86
imp 2766 513
all 2767
all 2768
s 720
* 2770 5
s 2771
= 242 2772
imp 2773 86
all 2774
imp 2775 86
* 1 2772
+ 2777 109
= 17 2778
imp 2779 86
all 2780
imp 2781 86
imp 2782 86
imp 2776 2783
imp 2784 86
imp 2785 86
imp 2769 2786
imp 2787 86
imp 2788 86
imp 489 2789
imp 2790 86
imp 2791 86
all 2792
imp 2793 86
imp 2794 86
all 2795
imp 2796 86
* 221 1
= 5 2798
imp 2799 86
imp 1798 2800
imp 2801 86
imp 2802 86
all 2803
imp 2804 86
imp 2797 2805
spec 653 109 1100
spec 2806 5 2807
mp 2762 2808 1100
= 109 17
= 124 1
* 221 17
= 2812 1
= 1 109
mp 2733 1100 1100
intro 2815
intro 2816
mp 2735 1100 2817
intro 2818
dne 2819
refl 17
law 2821
subst 2814 17 229 2820 2822
= 2812 2798
= 219 1635
imp 2825 86
all 2826
imp 2827 86
+ 1640 124
= 17 2829
imp 2830 86
all 2831
imp 2832 86
imp 2833 86
imp 2828 2834
imp 2835 86
imp 2836 86
imp 1633 2837
imp 2838 86
imp 2839 86
imp 489 2840
imp 2841 86
imp 2842 86
all 2843
imp 2844 86
imp 2845 86
all 2846
imp 2847 86
= 745 924
imp 2849 86
all 2850
imp 2851 86
+ 929 220
= 17 2853
imp 2854 86
all 2855
imp 2856 86
imp 2857 86
imp 2852 2858
imp 2859 86
imp 2860 86
imp 921 2861
imp 2862 86
imp 2863 86
imp 489 2864
imp 2865 86
imp 2866 86
all 2867
imp 2868 86
imp 2869 86
all 2870
imp 2871 86
imp 1798 264
imp 2872 2873
= 219 889
imp 2875 86
all 2876
imp 2877 86
+ 894 124
= 17 2879
imp 2880 86
all 2881
imp 2882 86
imp 2883 86
imp 2878 2884
imp 2885 86
imp 2886 86
imp 886 2887
imp 2888 86
imp 2889 86
imp 489 2890
imp 2891 86
imp 2892 86
all 2893
imp 2894 86
imp 2895 86
all 2896
imp 2897 86
= 242 889
imp 2899 86
all 2900
imp 2901 86
+ 894 109
= 17 2903
imp 2904 86
all 2905
imp 2906 86
imp 2907 86
imp 2902 2908
imp 2909 86
imp 2910 86
imp 886 2911
imp 2912 86
imp 2913 86
imp 489 2914
imp 2915 86
imp 2916 86
all 2917
imp 2918 86
imp 2919 86
all 2920
imp 2921 86
imp 2922 101
imp 2898 2923
all 2924
spec 2925 5 1100
spec 2874 1 2926
= 109 226
imp 2928 86
imp 2848 2929
mp 2848 1100 1100
intro 2931
intro 2932
mp 2930 1100 2933
intro 2934
dne 2935
mp 2848 2927 2936
mp 1660 1100 1100
intro 2938
intro 2939
mp 2735 1100 2940
intro 2941
dne 2942
mp 1660 2937 2943
refl 226
law 2945
subst 2824 5 1 2944 2946
subst 2813 229 17 2823 2947
mp 2928 1100 1100
intro 2949
intro 2950
mp 2930 1100 2951
intro 2952
dne 2953
subst 2811 226 17 2948 2954
mp 2810 1100 2955
intro 2956
gen 2957
mp 2738 2809 2958
intro 2959
dne 2960
mp 37 1100 2961
intro 2962
gen 2963
mp 2686 2732 2964
intro 2965
dne 2966
intro 2967
intro 2968
gen 2969
gen 2970
intro 2971
gen 2972
mp 2637 2680 2973
mp 719 2572 2974
intro 2975
imp 608 208
all 2977
imp 689 2978
all 2979
imp 540 208
all 2981
ind 689
spec 547 0 1100
subst 208 51 1 2672 2984
intro 2985
gen 2986
mp 2982 2983 2987
= 5 383
imp 2989 86
imp 846 2990
imp 2991 86
imp 2992 86
all 2993
imp 2994 86
imp 2631 2995
spec 653 5 1100
spec 2996 1 2997
mp 608 2998 1100
= 1 17
refl 5
law 3001
subst 3000 5 644 1100 3002
= 204 241
imp 3004 86
all 3005
imp 3006 86
= 204 218
imp 3008 86
all 3009
imp 3010 86
= 204 226
imp 3012 86
all 3013
imp 3014 86
imp 208 3015
imp 3011 3016
spec 377 156 1100
spec 3017 1 3018
spec 547 17 1100
mp 3007 3019 3020
spec 1188 1 1100
mp 643 3022 1100
mp 208 3021 3023
subst 208 644 5 3003 3024
intro 3025
mp 645 1100 1100
intro 3027
intro 3028
mp 647 1100 3029
intro 3030
dne 3031
mp 645 3026 3032
intro 3033
mp 643 1100 1100
intro 3035
intro 3036
mp 647 1100 3037
intro 3038
dne 3039
mp 643 3034 3040
intro 3041
mp 648 3042 1100
mp 370 1100 3043
intro 3044
gen 3045
mp 650 2999 3046
intro 3047
dne 3048
intro 3049
gen 3050
intro 3051
gen 3052
mp 2980 2988 3053
mp 690 2976 3054
intro 3055
imp 2686 86
= 109 229
imp 3058 86
imp 1660 3059
imp 3060 86
imp 3061 86
all 3062
imp 3063 86
s 2812
= 7 3065
imp 3066 86
all 3067
imp 3068 86
* 1 3065
+ 3070 5
= 109 3071
imp 3072 86
all 3073
imp 3074 86
imp 3075 86
imp 3069 3076
imp 3077 86
imp 3078 86
all 3079
= 220 417
imp 3081 86
all 3082
imp 3083 86
imp 3084 86
imp 415 3085
imp 3086 86
imp 3087 86
all 3088
imp 3089 86
all 3090
spec 570 5 1100
spec 3091 1 3092
spec 568 109 3093
= 124 2798
imp 3095 86
imp 1798 3096
imp 3097 86
imp 3098 86
all 3099
imp 3100 86
spec 3099 1 1100
= 124 482
imp 3103 86
all 3104
imp 3105 86
imp 3106 86
imp 480 3107
imp 3108 86
= 572 417
imp 3110 86
all 3111
imp 3112 86
imp 3113 86
imp 415 3114
imp 3115 86
= 572 505
imp 3117 86
all 3118
imp 3119 86
imp 3120 86
imp 503 3121
imp 3122 86
imp 3116 3123
imp 816 3124
all 3125
all 3126
= 157 821
imp 3128 86
all 3129
imp 3130 86
+ 826 17
= 124 3132
imp 3133 86
all 3134
imp 3135 86
imp 3136 86
imp 3131 3137
imp 3138 86
imp 3139 86
imp 3127 3140
imp 3141 86
imp 3142 86
imp 3109 3143
imp 3144 86
imp 3145 86
all 3146
imp 3147 86
spec 1658 17 1100
* 51 17
s 3150
= 474 3151
imp 3152 86
all 3153
imp 3154 86
* 1 3151
+ 3156 51
= 109 3157
imp 3158 86
all 3159
imp 3160 86
imp 3161 86
imp 3155 3162
imp 3163 86
* 156 124
s 3165
= 7 3166
imp 3167 86
all 3168
imp 3169 86
* 1 3166
+ 3171 5
= 220 3172
imp 3173 86
all 3174
imp 3175 86
imp 3176 86
imp 3170 3177
imp 3178 86
* 497 124
s 3180
= 496 3181
imp 3182 86
all 3183
imp 3184 86
* 1 3181
+ 3186 494
= 220 3187
imp 3188 86
all 3189
imp 3190 86
imp 3191 86
imp 3185 3192
imp 3193 86
imp 3179 3194
imp 613 3195
all 3196
all 3197
imp 3198 3079
imp 3199 86
imp 3200 86
imp 3164 3201
imp 3202 86
spec 3146 5 1100
mp 3164 1100 1100
= 242 922
imp 3206 86
all 3207
imp 3208 86
* 241 220
s 3210
= 7 3211
imp 3212 86
all 3213
imp 3214 86
* 1 3211
+ 3216 5
= 572 3217
imp 3218 86
all 3219
imp 3220 86
imp 3221 86
imp 3215 3222
imp 3223 86
+ 2411 1
s 241
* 3226 220
s 3227
= 3225 3228
imp 3229 86
all 3230
imp 3231 86
* 1 3228
+ 3233 2410
= 572 3234
imp 3235 86
all 3236
imp 3237 86
imp 3238 86
imp 3232 3239
imp 3240 86
imp 3224 3241
imp 3209 3242
* 156 572
s 3244
= 7 3245
imp 3246 86
all 3247
imp 3248 86
* 1 3245
+ 3250 5
= 609 3251
imp 3252 86
all 3253
imp 3254 86
imp 3255 86
imp 3249 3256
imp 3257 86
* 497 572
s 3259
= 496 3260
imp 3261 86
all 3262
imp 3263 86
* 1 3260
+ 3265 494
= 609 3266
imp 3267 86
all 3268
imp 3269 86
imp 3270 86
imp 3264 3271
imp 3272 86
imp 3258 3273
imp 2766 3274
all 3275
spec 3276 5 1100
spec 3243 1 3277
= 1227 720
imp 3279 86
all 3280
imp 3281 86
= 242 812
imp 3283 86
all 3284
imp 3285 86
= 1331 5
imp 3287 86
all 3288
imp 3289 86
= 242 5
imp 3291 86
all 3292
imp 3293 86
imp 3290 3294
imp 3286 3295
= 219 17
imp 3297 86
all 3298
imp 3299 86
= 219 5
imp 3301 86
all 3302
imp 3303 86
imp 105 3304
imp 3300 3305
all 3306
spec 122 6 1100
spec 3307 572 3308
spec 3296 573 3309
mp 613 3310 1100
spec 99 572 1100
mp 3282 3311 3312
mp 2576 3278 3313
mp 3179 3314 1100
intro 3315
intro 3316
gen 3317
gen 3318
mp 3198 1100 3319
mp 3078 3320 1100
intro 3321
mp 3200 3205 3322
intro 3323
mp 3203 3204 3324
intro 3325
mp 3148 3149 3326
intro 3327
mp 1660 1100 3328
+ 618 1
* 2580 17
s 3331
= 3330 3332
imp 3333 86
all 3334
imp 3335 86
* 1 3332
+ 3337 617
= 109 3338
imp 3339 86
all 3340
imp 3341 86
imp 3342 86
imp 3336 3343
imp 3344 86
= 219 3332
imp 3346 86
all 3347
imp 3348 86
+ 3337 124
= 109 3350
imp 3351 86
all 3352
imp 3353 86
imp 3354 86
imp 3349 3355
imp 3356 86
* 2694 109
s 3358
= 745 3359
imp 3360 86
all 3361
imp 3362 86
* 1 3359
+ 3364 220
= 124 3365
imp 3366 86
all 3367
imp 3368 86
imp 3369 86
imp 3363 3370
imp 3371 86
= 7 3359
imp 3373 86
all 3374
imp 3375 86
+ 3364 5
= 124 3377
imp 3378 86
all 3379
imp 3380 86
imp 3381 86
imp 3376 3382
imp 3383 86
imp 3384 2811
imp 3372 3385
* 2770 124
s 3387
= 157 3388
imp 3389 86
all 3390
imp 3391 86
* 1 3388
+ 3393 17
= 220 3394
imp 3395 86
all 3396
imp 3397 86
imp 3398 86
imp 3392 3399
imp 3400 86
= 7 3388
imp 3402 86
all 3403
imp 3404 86
+ 3393 5
= 220 3406
imp 3407 86
all 3408
imp 3409 86
imp 3410 86
imp 3405 3411
imp 3412 86
imp 3413 101
imp 3401 3414
all 3415
= 157 3211
imp 3417 86
all 3418
imp 3419 86
+ 3216 17
= 572 3421
imp 3422 86
all 3423
imp 3424 86
imp 3425 86
imp 3420 3426
imp 3427 86
imp 3224 101
imp 3428 3429
all 3430
all 3431
= 609 446
imp 3433 86
all 3434
imp 3435 86
imp 3436 86
imp 444 3437
imp 3438 86
= 609 458
imp 3440 86
all 3441
imp 3442 86
imp 3443 86
imp 457 3444
imp 3445 86
imp 3446 101
imp 3439 3447
all 3448
all 3449
all 3450
spec 471 17 1100
spec 3451 5 3452
spec 3432 218 3453
spec 3416 109 3454
spec 3386 229 3455
mp 3357 3456 1100
= 745 221
imp 3458 86
all 3459
imp 3460 86
= 1123 573
imp 3462 86
all 3463
imp 3464 86
* 573 109
s 3466
= 7 3467
imp 3468 86
all 3469
imp 3470 86
* 1 3467
+ 3472 5
= 124 3473
imp 3474 86
all 3475
imp 3476 86
imp 3477 86
imp 3471 3478
imp 3479 86
+ 821 1
= 3481 3359
imp 3482 86
all 3483
imp 3484 86
+ 3364 820
= 124 3486
imp 3487 86
all 3488
imp 3489 86
imp 3490 86
imp 3485 3491
imp 3492 86
imp 3480 3493
imp 3465 3494
imp 2576 3195
all 3496
spec 3497 124 1100
spec 3495 1 3498
spec 89 218 1100
mp 3461 3499 3500
mp 3078 3501 1100
mp 3345 3457 3502
mp 3058 3329 3503
intro 3504
mp 3061 3102 3505
intro 3506
mp 3101 1100 3507
intro 3508
gen 3509
mp 3080 3094 3510
intro 3511
dne 3512
intro 3513
mp 596 1100 1100
intro 3515
intro 3516
mp 598 1100 3517
intro 3518
dne 3519
mp 596 3514 3520
intro 3521
mp 580 1100 1100
intro 3523
intro 3524
mp 598 1100 3525
intro 3526
dne 3527
mp 580 3522 3528
intro 3529
mp 599 1100 1100
intro 3531
intro 3532
mp 601 1100 3533
intro 3534
dne 3535
mp 599 3530 3536
intro 3537
mp 489 1100 1100
intro 3539
intro 3540
mp 601 1100 3541
intro 3542
dne 3543
mp 489 3538 3544
intro 3545
mp 602 3546 1100
mp 3064 1100 3547
intro 3548
gen 3549
mp 604 1100 3550
intro 3551
dne 3552
mp 3057 1100 3553
intro 3554
gen 3555
mp 607 1100 3556
intro 3557
dne 3558
intro 3559
gen 3560
gen 3561
mp 654 3056 3562
intro 3563
imp 433 86
all 3565
* 440 1
+ 3567 5
= 3568 17
imp 3569 86
all 3570
imp 3571 86
imp 3572 86
imp 457 3573
imp 3574 86
imp 3575 86
all 3576
imp 3577 86
* 181 5
spec 559 3579 1100
spec 3578 17 3580
imp 465 86
all 3582
imp 3583 86
spec 3582 1 1100
= 3568 220
imp 3586 86
all 3587
imp 3588 86
imp 3589 86
imp 457 3590
imp 3591 86
imp 3592 465
* 156 220
s 3594
= 7 3595
imp 3596 86
all 3597
imp 3598 86
* 3595 1
+ 3600 5
= 3601 572
imp 3602 86
all 3603
imp 3604 86
imp 3605 86
imp 3599 3606
imp 3607 86
* 1 3595
+ 3609 5
= 572 3610
imp 3611 86
all 3612
imp 3613 86
imp 3614 86
imp 3599 3615
imp 3616 86
imp 3608 3617
all 3618
= 426 609
imp 3620 86
all 3621
imp 3622 86
imp 3623 86
imp 415 3624
imp 3625 86
= 609 417
imp 3627 86
all 3628
imp 3629 86
imp 3630 86
imp 415 3631
imp 3632 86
imp 3626 3633
all 3634
all 3635
spec 564 109 1100
spec 3636 17 3637
spec 3619 5 3638
spec 3593 1 3639
mp 433 3640 1100
mp 424 3585 3641
intro 3642
mp 3584 1100 3643
intro 3644
gen 3645
mp 3566 3581 3646
intro 3647
dne 3648
gen 3649
gen 3650
gen 3651
mp 571 3564 3652
intro 3653
mp 415 1100 1100
intro 3655
intro 3656
mp 432 1100 3657
intro 3658
dne 3659
mp 415 1100 3660
mp 430 1100 1100
intro 3662
intro 3663
mp 432 1100 3664
intro 3665
dne 3666
spec 448 1 1100
* 440 5
+ 3669 17
= 3670 42
= 3567 445
spec 63 411 1100
spec 3672 1 3673
refl 426
law 3675
subst 3671 425 416 3674 3676
= 1 3670
subst 3678 426 124 1100 3676
subst 2369 426 417 3677 3679
mp 418 3668 3680
intro 3681
mp 450 1100 3682
intro 3683
gen 3684
mp 429 3667 3685
intro 3686
dne 3687
mp 421 3661 3688
intro 3689
intro 3690
gen 3691
gen 3692
gen 3693
gen 3694
mp 565 3654 3695
intro 3696
= 396 156
imp 3698 86
all 3699
imp 3700 86
imp 3701 86
imp 395 3702
imp 3703 86
imp 3704 86
all 3705
imp 3706 86
imp 558 3707
all 3708
= 7 156
imp 3710 86
all 3711
imp 3712 86
+ 644 5
= 3714 0
imp 3715 86
all 3716
imp 3717 86
imp 3718 86
imp 3713 3719
imp 3720 86
imp 3721 86
all 3722
imp 3723 86
ind 558
+ 55 0
= 3726 0
imp 3727 86
all 3728
imp 3729 86
imp 3730 86
imp 547 3731
imp 3732 86
spec 3722 0 1100
spec 547 1 1100
mp 547 1100 3735
* 181 0
+ 3737 0
= 3738 0
spec 3728 0 1100
* 6 0
+ 3741 0
= 3742 1
mul0 181
law 3744
add0 3737
law 3746
subst 3743 3737 0 3745 3747
mp 3739 3740 3748
intro 3749
mp 3730 3736 3750
intro 3751
mp 3733 3734 3752
intro 3753
mp 3724 3725 3754
= 7 218
imp 3756 86
all 3757
imp 3758 86
+ 229 5
= 3760 241
imp 3761 86
all 3762
imp 3763 86
imp 3764 86
imp 3759 3765
imp 3766 86
imp 3767 86
all 3768
imp 3769 86
mp 552 1100 1100
intro 3771
intro 3772
mp 554 1100 3773
intro 3774
dne 3775
= 7 221
imp 3777 86
all 3778
imp 3779 86
+ 2798 5
= 3781 218
imp 3782 86
all 3783
imp 3784 86
imp 3785 86
imp 3780 3786
imp 3787 86
imp 3788 86
all 3789
imp 3790 86
= 6 241
imp 3792 86
+ 497 1
= 3794 218
imp 3795 86
all 3796
imp 3797 86
+ 229 156
= 3799 241
imp 3800 86
all 3801
imp 3802 86
imp 3803 86
imp 3798 3804
imp 3805 86
spec 3789 6 1100
= 157 218
imp 3808 86
all 3809
imp 3810 86
= 156 1
imp 3812 86
+ 3226 1
= 3814 5
imp 3815 86
all 3816
imp 3817 86
imp 3813 3818
imp 3294 3819
spec 198 6 1100
spec 3820 241 3821
mp 3811 3822 1100
mp 3793 3823 1100
mp 3798 1100 3824
+ 383 6
= 3826 156
spec 3801 1 1100
+ 226 156
= 3829 1
s 396
+ 226 17
s 3832
= 3833 181
refl 3831
law 3835
subst 3834 396 17 1100 3836
addS 383 5
law 3838
subst 3830 3831 156 3837 3839
mp 3827 3828 3840
intro 3841
mp 3803 3825 3842
intro 3843
mp 3806 3807 3844
intro 3845
mp 3791 1100 3846
intro 3847
+ 229 0
= 3849 241
imp 3850 86
all 3851
imp 3852 86
imp 3853 86
imp 3011 3854
imp 3855 86
spec 3789 0 1100
spec 547 109 1100
mp 3011 1100 3858
* 241 181
+ 3860 0
= 3861 156
spec 3851 181 1100
* 218 6
+ 3864 0
= 3865 1
+ 383 241
+ 226 218
= 3868 1
+ 61 1
+ 61 156
= 3870 3871
= 1 218
= 1 156
refl 6
law 3875
subst 3874 6 241 1100 3876
refl 241
law 3878
subst 3873 241 6 3877 3879
+ 55 6
refl 3881
law 3882
subst 3872 6 241 3880 3883
subst 3869 3826 156 3840 3884
mulS 241 1
law 3886
add0 3860
law 3888
subst 3866 3860 3867 3887 3889
subst 3866 3867 156 3885 3890
mp 3862 3863 3891
intro 3892
mp 3853 3859 3893
intro 3894
mp 3856 3857 3895
intro 3896
mp 3791 1100 3897
intro 3898
mp 3793 3848 3899
intro 3900
dne 3901
mp 3791 1100 3902
intro 3903
gen 3904
mp 551 3776 3905
intro 3906
dne 3907
intro 3908
mp 395 1100 1100
intro 3910
intro 3911
mp 554 1100 3912
intro 3913
dne 3914
mp 395 3909 3915
mp 3770 1100 3916
intro 3917
gen 3918
mp 557 1100 3919
intro 3920
dne 3921
intro 3922
gen 3923
mp 3709 3755 3924
gen 3925
mp 560 3697 3926
intro 3927
imp 94 547
spec 163 0 1100
spec 3929 1 3930
spec 94 1 1100
mp 94 3931 3932
gen 3933
mp 548 3928 3934
intro 3935
= 5 51
= 17 51
= 219 3151
imp 3939 86
all 3940
imp 3941 86
+ 3156 124
= 109 3943
imp 3944 86
all 3945
imp 3946 86
imp 3947 86
imp 3942 3948
imp 3949 86
= 7 3151
imp 3951 86
all 3952
imp 3953 86
+ 3156 5
= 109 3955
imp 3956 86
all 3957
imp 3958 86
imp 3959 86
imp 3954 3960
imp 3961 86
= 109 1
imp 3962 3963
imp 3950 3964
* 51 109
s 3966
= 157 3967
imp 3968 86
all 3969
imp 3970 86
* 1 3967
+ 3972 17
= 124 3973
imp 3974 86
all 3975
imp 3976 86
imp 3977 86
imp 3971 3978
imp 3979 86
= 7 3967
imp 3981 86
all 3982
imp 3983 86
+ 3972 5
= 124 3985
imp 3986 86
all 3987
imp 3988 86
imp 3989 86
imp 3984 3990
imp 3991 86
imp 3992 101
imp 3980 3993
all 3994
= 572 446
imp 3996 86
all 3997
imp 3998 86
imp 3999 86
imp 444 4000
imp 4001 86
= 572 458
imp 4003 86
all 4004
imp 4005 86
imp 4006 86
imp 457 4007
imp 4008 86
imp 4009 101
imp 4002 4010
all 4011
all 4012
all 4013
spec 471 5 1100
spec 4014 1 4015
spec 469 0 4016
spec 3995 17 4017
spec 3965 51 4018
mp 528 4019 1100
mp 489 4020 1100
intro 4021
mp 528 1100 1100
intro 4023
intro 4024
mp 530 1100 4025
intro 4026
dne 4027
mp 528 4022 4028
intro 4029
mp 516 1100 1100
intro 4031
intro 4032
mp 530 1100 4033
intro 4034
dne 4035
mp 516 4030 4036
intro 4037
mp 531 1100 1100
intro 4039
intro 4040
mp 533 1100 4041
intro 4042
dne 4043
mp 531 4038 4044
intro 4045
mp 533 1100 3541
intro 4047
dne 4048
mp 489 4046 4049
intro 4050
mp 534 4051 1100
mp 3938 1100 4052
intro 4053
gen 4054
mp 536 1100 4055
intro 4056
dne 4057
mp 3937 1100 4058
intro 4059
gen 4060
mp 539 1100 4061
intro 4062
dne 4063
intro 4064
gen 4065
mp 543 3936 4066
intro 4067
+ 3567 17
= 4069 220
imp 4070 86
all 4071
imp 4072 86
imp 4073 86
imp 444 4074
imp 4075 86
* 218 220
s 4077
= 242 4078
imp 4079 86
all 4080
imp 4081 86
* 4078 1
+ 4083 109
= 4084 572
imp 4085 86
all 4086
imp 4087 86
imp 4088 86
imp 4082 4089
imp 4090 86
= 7 4078
imp 4092 86
all 4093
imp 4094 86
+ 4083 5
= 4096 572
imp 4097 86
all 4098
imp 4099 86
imp 4100 86
imp 4095 4101
imp 4102 86
imp 4103 264
imp 4091 4104
* 221 572
s 4106
= 157 4107
imp 4108 86
all 4109
imp 4110 86
* 4107 1
+ 4112 17
= 4113 609
imp 4114 86
all 4115
imp 4116 86
imp 4117 86
imp 4111 4118
imp 4119 86
= 7 4107
imp 4121 86
all 4122
imp 4123 86
+ 4112 5
= 4125 609
imp 4126 86
all 4127
imp 4128 86
imp 4129 86
imp 4124 4130
imp 4131 86
imp 4132 101
imp 4120 4133
all 4134
= 384 812
imp 4136 86
all 4137
imp 4138 86
imp 4139 86
imp 382 4140
imp 4141 86
= 396 812
imp 4143 86
all 4144
imp 4145 86
imp 4146 86
imp 395 4147
imp 4148 86
imp 4149 101
imp 4142 4150
all 4151
all 4152
spec 408 124 1100
spec 4153 410 4154
spec 4135 5 4155
spec 4105 1 4156
* 1 4078
+ 4158 5
= 572 4159
imp 4160 86
all 4161
imp 4162 86
imp 4163 86
imp 4095 4164
imp 4165 86
imp 4166 4103
* 3245 1
+ 4168 5
= 4169 609
imp 4170 86
all 4171
imp 4172 86
imp 4173 86
imp 3249 4174
imp 4175 86
imp 3258 4176
all 4177
= 812 417
imp 4179 86
all 4180
imp 4181 86
imp 4182 86
imp 415 4183
imp 4184 86
= 426 812
imp 4186 86
all 4187
imp 4188 86
imp 4189 86
imp 415 4190
imp 4191 86
imp 4185 4192
all 4193
all 4194
spec 437 124 1100
spec 4195 109 4196
spec 4178 17 4197
spec 4167 5 4198
mp 453 4199 1100
mp 4076 4157 4200
spec 4167 1 4198
mp 465 4202 1100
mp 3592 4201 4203
intro 4204
intro 4205
gen 4206
gen 4207
gen 4208
gen 4209
gen 4210
mp 472 4068 4211
intro 4212
mp 423 1100 3657
intro 4214
dne 4215
mp 415 1100 4216
mp 421 1100 1100
intro 4218
intro 4219
mp 423 1100 4220
intro 4221
dne 4222
spec 4071 1 1100
= 3670 1
subst 2344 124 417 1100 2464
subst 4225 417 124 4226 3677
mp 427 4224 4227
intro 4228
mp 4073 1100 4229
intro 4230
gen 4231
mp 420 4223 4232
intro 4233
dne 4234
mp 430 4217 4235
intro 4236
intro 4237
gen 4238
gen 4239
gen 4240
gen 4241
mp 438 4213 4242
intro 4243
imp 231 86
all 4245
= 227 3832
+ 1 109
= 2439 4248
= 124 109
imp 4249 4250
spec 2448 17 2449
spec 4251 226 4252
+ 2812 124
= 4254 1
+ 2798 109
+ 2812 109
= 4256 4257
= 8 109
imp 4259 86
all 4260
imp 4261 86
imp 4262 264
imp 118 4263
spec 202 5 1100
spec 4264 1 4265
= 242 221
imp 4267 86
all 4268
imp 4269 86
= 219 573
imp 4271 86
all 4272
imp 4273 86
+ 617 109
= 4275 572
+ 2798 124
= 4277 572
imp 4278 192
imp 4276 4279
imp 4274 4280
= 745 720
imp 4282 86
all 4283
imp 4284 86
+ 820 124
= 4286 609
* 573 1
+ 4288 220
= 4289 609
imp 4290 192
imp 4287 4291
imp 4285 4292
all 4293
= 1123 922
imp 4295 86
all 4296
imp 4297 86
+ 1634 220
= 4299 812
* 720 1
+ 4301 17
= 4302 812
imp 4303 192
imp 4300 4304
imp 4298 4305
all 4306
all 4307
= 219 887
imp 4309 86
all 4310
imp 4311 86
+ 923 109
= 4313 733
* 922 1
+ 4315 17
= 4316 733
imp 4317 192
imp 4314 4318
imp 4312 4319
all 4320
all 4321
all 4322
= 227 735
= 230 735
imp 4325 192
imp 4324 4326
imp 225 4327
all 4328
all 4329
all 4330
all 4331
spec 239 220 1100
spec 4332 124 4333
spec 4323 17 4334
spec 4308 109 4335
spec 4294 1 4336
spec 4281 5 4337
mp 4270 4338 1100
mp 231 4339 1100
mp 228 4340 1100
mp 105 4266 4341
= 745 573
imp 4343 86
all 4344
imp 4345 86
= 4254 572
= 4256 572
imp 4348 4262
imp 4347 4349
imp 4346 4350
= 1123 720
imp 4352 86
all 4353
imp 4354 86
+ 820 220
= 4356 609
+ 4288 124
= 4358 609
imp 4359 192
imp 4357 4360
imp 4355 4361
all 4362
= 721 922
imp 4364 86
all 4365
imp 4366 86
+ 1634 572
= 4368 812
imp 4369 4304
imp 4367 4370
all 4371
all 4372
spec 4323 109 4334
spec 4373 17 4374
spec 4363 5 4375
spec 4351 1 4376
mp 225 4377 1100
mp 228 4378 1100
mp 231 4379 1100
mp 192 4342 4380
subst 3000 5 1 4381 3002
subst 2667 1 5 4382 2671
refl 3832
law 4384
subst 4258 5 1 4383 4385
= 1 4275
refl 230
law 4388
subst 4387 230 220 1100 4389
subst 1016 230 3832 4386 4390
subst 4255 220 3832 4391 1100
mp 4247 4253 4392
mp 2810 1100 4393
intro 4394
gen 4395
mp 4246 1100 4396
intro 4397
dne 4398
mp 37 1100 4399
intro 4400
gen 4401
mp 387 1100 4402
intro 4403
dne 4404
intro 4405
mp 400 1100 1100
intro 4407
intro 4408
mp 402 1100 4409
intro 4410
dne 4411
mp 400 4406 4412
intro 4413
mp 402 1100 3912
intro 4415
dne 4416
mp 395 4414 4417
intro 4418
mp 403 4419 1100
intro 4420
mp 388 1100 1100
intro 4422
intro 4423
mp 390 1100 4424
intro 4425
dne 4426
mp 388 4421 4427
intro 4428
mp 382 1100 1100
intro 4430
intro 4431
mp 390 1100 4432
intro 4433
dne 4434
mp 382 4429 4435
intro 4436
mp 391 4437 1100
intro 4438
intro 4439
gen 4440
gen 4441
gen 4442
gen 4443
mp 409 4244 4444
intro 4445
* 51 51
+ 4447 1
= 4448 66
imp 4449 86
all 4450
imp 4451 86
= 204 4447
imp 4453 86
all 4454
imp 4455 86
= 4448 5
imp 4457 86
all 4458
imp 4459 86
imp 4460 208
imp 4456 4461
imp 105 208
imp 370 4463
all 4464
spec 122 51 1100
spec 4465 4447 4466
spec 4462 56 4467
= 51 4447
= 51 1
imp 4470 208
spec 107 51 1100
spec 4471 4447 4472
= 1 4447
spec 53 51 1100
refl 4447
law 4476
subst 4474 4447 51 4475 4477
mp 4469 4473 4478
mp 4456 4468 4479
= 4448 145
imp 4481 86
all 4482
imp 4483 86
imp 208 4484
imp 282 4485
+ 3150 1
= 4487 257
imp 4488 86
all 4489
imp 4490 86
imp 105 4491
imp 1109 4492
all 4493
= 4487 145
imp 4495 86
all 4496
imp 4497 86
imp 105 4498
imp 282 4499
all 4500
all 4501
spec 154 51 1100
spec 4502 5 4503
spec 4494 51 4504
spec 4486 1 4505
mp 370 4506 1100
mp 208 4507 1100
mp 4452 4480 4508
intro 4509
intro 4510
gen 4511
gen 4512
mp 378 4446 4513
intro 4514
imp 339 277
* 247 17
+ 4517 1
= 4518 220
imp 4519 86
imp 345 4520
imp 4521 86
imp 4522 86
all 4523
imp 4524 86
imp 336 4525
imp 4526 86
imp 4516 4527
imp 4528 86
= 247 0
imp 4530 276
= 204 341
imp 4532 86
all 4533
imp 4534 86
= 7 2163
imp 4536 86
all 4537
imp 4538 86
* 341 109
+ 4540 1
= 4541 572
imp 4542 86
imp 4539 4543
imp 4544 86
imp 4545 86
all 4546
imp 4547 86
imp 4535 4548
imp 4549 86
imp 4531 4550
imp 4551 86
imp 4530 179
* 341 5
+ 4554 1
= 4555 572
imp 4556 86
imp 4539 4557
imp 4558 86
imp 4559 86
all 4560
imp 4561 86
imp 4535 4562
imp 4563 86
imp 4553 4564
imp 4565 86
imp 4566 264
imp 4552 4567
= 341 0
imp 4569 277
= 204 2163
imp 4571 86
all 4572
imp 4573 86
* 609 572
= 7 4575
imp 4576 86
all 4577
imp 4578 86
* 2163 17
+ 4580 1
= 4581 609
imp 4582 86
imp 4579 4583
imp 4584 86
imp 4585 86
all 4586
imp 4587 86
imp 4574 4588
imp 4589 86
imp 4570 4590
imp 4591 86
imp 4569 179
* 2163 5
+ 4594 1
= 4595 609
imp 4596 86
imp 4579 4597
imp 4598 86
imp 4599 86
all 4600
imp 4601 86
imp 4574 4602
imp 4603 86
imp 4593 4604
imp 4605 86
imp 4606 101
imp 4592 4607
all 4608
= 288 812
imp 4610 86
imp 286 4611
imp 4612 86
imp 4613 86
all 4614
imp 4615 86
imp 282 4616
imp 4617 86
imp 278 4618
imp 4619 86
= 301 812
imp 4621 86
imp 286 4622
imp 4623 86
imp 4624 86
all 4625
imp 4626 86
imp 282 4627
imp 4628 86
imp 300 4629
imp 4630 86
imp 4631 101
imp 4620 4632
all 4633
all 4634
spec 317 124 1100
spec 4635 287 4636
spec 4609 5 4637
spec 4568 1 4638
+ 337 0
= 4640 124
imp 4641 86
imp 336 4642
imp 4643 86
imp 4522 4552
imp 4559 4592
all 4646
= 323 609
imp 4648 86
imp 322 4649
imp 4650 86
imp 4651 4620
all 4652
all 4653
spec 331 124 1100
spec 4654 287 4655
spec 4647 5 4656
spec 4645 0 4657
mp 336 1100 1100
+ 4517 0
= 4660 1
* 17 109
* 5 4662
= 1 4517
= 4517 1
* 4662 5
* 109 124
* 4667 17
= 4668 1
* 5 109
* 17 4670
* 17 124
* 109 4672
= 4673 1
* 5 17
* 4675 109
* 4662 1
* 109 1
* 17 4678
= 4677 4679
* 145 1
* 109 56
= 4681 4682
all 4683
spec 83 5 1100
spec 4684 17 4685
spec 4680 109 4686
* 66 109
* 287 124
* 1 124
= 4689 4690
* 1 109
= 4678 4692
spec 63 17 1100
spec 4693 5 4694
refl 4688
law 4696
subst 4691 66 4675 4695 4697
= 1 4689
* 287 1
* 109 67
= 4700 4701
* 257 1
* 124 56
= 4703 4704
all 4705
spec 83 17 1100
spec 4706 5 4707
spec 4702 109 4708
subst 4699 4688 4671 4709 4697
subst 4674 4688 4676 4698 4710
subst 4674 4676 4663 4687 4711
* 17 145
* 109 143
= 4714 4678
= 1465 4690
spec 63 109 1100
spec 4716 5 4717
refl 4713
law 4719
subst 4715 145 4670 4718 4720
* 4667 1
* 109 1465
= 4722 4723
spec 4706 109 4707
spec 4724 5 4725
subst 4669 4713 4671 4721 4726
subst 4669 4671 4663 4712 4727
* 1 17
= 4517 4729
spec 4716 17 4717
refl 337
law 4732
subst 4730 287 4662 4731 4733
subst 4665 4666 4663 4728 4734
subst 4664 337 4663 4735 4733
+ 4663 0
add0 4663
law 4738
+ 1 0
= 4660 4740
refl 4640
law 4742
subst 4741 337 4663 4735 4743
subst 4661 4737 4663 4739 4744
subst 4661 4663 337 4736 4745
subst 4661 337 124 1100 4746
mp 4641 4659 4747
intro 4748
mp 4644 4658 4749
mp 4529 4639 4750
mp 358 4751 1100
intro 4752
intro 4753
intro 4754
gen 4755
gen 4756
gen 4757
gen 4758
gen 4759
mp 366 4515 4760
intro 4761
= 0 17
= 0 1
imp 4764 86
imp 208 4765
spec 177 0 1100
spec 4766 17 4767
= 204 156
imp 4769 86
all 4770
imp 4771 86
imp 174 208
imp 4772 4773
spec 4465 181 4466
spec 4774 17 4775
mp 547 4776 3933
mp 322 1100 1100
intro 4778
intro 4779
mp 326 1100 4780
intro 4781
dne 4782
mp 322 4777 4783
mp 282 4768 4784
subst 2814 17 0 1100 2822
mp 4763 4785 4786
intro 4787
dne 4788
intro 4789
mp 278 1100 4790
spec 293 1 1100
mp 327 4792 1100
intro 4793
intro 4794
mp 296 4791 4795
intro 4796
intro 4797
gen 4798
gen 4799
gen 4800
gen 4801
mp 332 4762 4802
intro 4803
imp 276 86
mp 296 1100 1100
intro 4806
intro 4807
mp 298 1100 4808
intro 4809
dne 4810
imp 4763 86
= 2 109
imp 4813 86
all 4814
imp 4815 86
imp 4765 208
imp 94 4817
spec 198 0 1100
spec 4818 17 4819
spec 94 17 1100
mp 4816 4820 4821
refl 0
law 4823
subst 179 0 17 1100 4824
mp 276 1100 4825
intro 4826
mp 4812 4822 4827
mp 282 4811 4828
= 144 220
imp 4830 86
imp 256 4831
imp 4832 86
imp 4833 86
all 4834
= 109 0
imp 4836 277
imp 4835 86
imp 1109 4838
imp 4839 86
imp 4837 4840
mp 4839 1100 1100
intro 4842
intro 4843
mp 4841 1100 4844
intro 4845
dne 4846
= 0 109
imp 4848 86
= 2 124
imp 4850 86
all 4851
imp 4852 86
spec 4818 109 4819
spec 94 109 1100
mp 4853 4854 4855
subst 179 0 109 1100 4824
mp 4836 1100 4857
intro 4858
mp 4849 4856 4859
mp 1109 4847 4860
imp 2810 175
+ 247 5
= 4863 220
imp 4864 86
imp 2406 4865
imp 4866 86
= 242 572
imp 4868 86
all 4869
imp 4870 86
+ 341 17
= 4872 572
imp 4873 86
imp 4871 4874
imp 4875 86
= 7 572
imp 4877 86
all 4878
imp 4879 86
+ 970 1
= 4881 572
imp 4882 86
imp 4880 4883
imp 4884 86
imp 4250 265
imp 4886 86
imp 4885 4887
imp 4876 4888
= 219 609
imp 4890 86
all 4891
imp 4892 86
+ 2163 109
= 4894 609
imp 4895 86
imp 4893 4896
imp 4897 86
= 7 609
imp 4899 86
all 4900
imp 4901 86
* 572 5
+ 4903 1
= 4904 609
imp 4905 86
imp 4902 4906
imp 4907 86
imp 3963 86
imp 2446 4909
imp 4910 86
imp 4908 4911
imp 4898 4912
all 4913
+ 4575 17
= 4915 812
imp 4916 86
imp 3286 4917
imp 4918 86
= 7 812
imp 4920 86
all 4921
imp 4922 86
* 609 5
+ 4924 1
= 4925 812
imp 4926 86
imp 4923 4927
imp 4928 86
= 572 5
imp 4930 265
imp 4931 86
imp 4929 4932
imp 4919 4933
all 4934
all 4935
= 242 733
imp 4937 86
all 4938
imp 4939 86
* 812 109
+ 4941 17
= 4942 733
imp 4943 86
imp 4940 4944
imp 4945 86
= 7 733
imp 4947 86
all 4948
imp 4949 86
* 812 5
+ 4951 1
= 4952 733
imp 4953 86
imp 4950 4954
imp 4955 86
imp 4956 267
imp 4946 4957
all 4958
all 4959
all 4960
= 248 735
imp 4962 86
imp 246 4963
imp 4964 86
= 258 735
imp 4966 86
imp 256 4967
imp 4968 86
imp 4969 267
imp 4965 4970
all 4971
all 4972
all 4973
all 4974
spec 274 220 1100
spec 4975 124 4976
spec 4961 109 4977
spec 4936 5 4978
spec 4914 17 4979
spec 4889 1 4980
mp 4867 4981 1100
mp 4833 4982 1100
mp 2810 1100 1100
intro 4984
intro 4985
mp 4862 4983 4986
intro 4987
dne 4988
intro 4989
mp 4830 1100 1100
intro 4991
intro 4992
mp 4832 1100 4993
intro 4994
dne 4995
mp 4830 4990 4996
intro 4997
mp 256 1100 1100
intro 4999
intro 5000
mp 4832 1100 5001
intro 5002
dne 5003
mp 256 4998 5004
intro 5005
mp 4833 5006 1100
mp 2810 1100 5007
intro 5008
gen 5009
mp 4835 4861 5010
intro 5011
dne 5012
intro 5013
mp 289 1100 1100
intro 5015
intro 5016
mp 291 1100 5017
intro 5018
dne 5019
mp 289 5014 5020
intro 5021
mp 286 1100 1100
intro 5023
intro 5024
mp 291 1100 5025
intro 5026
dne 5027
mp 286 5022 5028
intro 5029
mp 292 5030 1100
mp 37 1100 5031
intro 5032
gen 5033
mp 294 4829 5034
intro 5035
dne 5036
mp 101 1100 5037
intro 5038
mp 300 1100 1100
intro 5040
intro 5041
mp 311 1100 5042
intro 5043
dne 5044
mp 276 5045 1100
subst 2667 1 0 5046 2671
mp 278 1100 1100
intro 5048
intro 5049
mp 298 1100 5050
intro 5051
dne 5052
mp 276 5053 1100
subst 264 0 1 5047 5054
mp 101 1100 5055
intro 5056
mp 4805 5039 5057
intro 5058
dne 5059
intro 5060
intro 5061
gen 5062
gen 5063
gen 5064
gen 5065
mp 318 4804 5066
intro 5067
= 220 181
imp 5069 86
all 5070
spec 209 124 1100
imp 3304 208
imp 3011 5073
spec 4465 156 4466
spec 5074 124 5075
spec 3929 17 3930
mp 4816 5077 4821
mp 3007 5076 5078
mp 246 1100 1100
intro 5080
intro 5081
mp 251 1100 5082
intro 5083
dne 5084
mp 246 5079 5085
mp 1113 5072 5086
= 124 17
imp 263 86
imp 5088 5089
imp 5090 86
= 219 6
imp 5092 86
all 5093
imp 5094 86
* 181 124
+ 5096 109
= 5097 572
imp 5098 86
imp 5095 5099
imp 5100 86
* 181 17
+ 5102 5
= 5103 572
imp 5104 86
imp 161 5105
imp 5106 86
= 110 220
imp 5108 86
all 5109
imp 5110 86
+ 220 1
= 5112 109
imp 5113 86
all 5114
imp 5115 86
= 728 5
imp 5117 86
all 5118
imp 5119 86
= 8 572
imp 5121 86
all 5122
imp 5123 86
imp 5124 2369
imp 5120 5125
spec 202 124 1100
spec 5126 17 5127
= 242 156
imp 5129 86
all 5130
imp 5131 86
* 6 109
+ 5133 17
= 5134 609
+ 55 124
= 5136 609
= 8 124
imp 5138 86
all 5139
imp 5140 86
imp 5137 5141
imp 5135 5142
imp 5132 5143
= 219 241
imp 5145 86
all 5146
imp 5147 86
+ 494 109
= 5149 812
+ 644 220
= 5151 812
imp 5152 192
imp 5150 5153
imp 5148 5154
all 5155
= 745 218
imp 5157 86
all 5158
imp 5159 86
+ 2410 124
= 5161 733
= 384 733
imp 5163 192
imp 5162 5164
imp 5160 5165
all 5166
all 5167
= 227 879
= 230 879
imp 5170 192
imp 5169 5171
imp 225 5172
all 5173
all 5174
all 5175
all 5176
spec 239 572 1100
spec 5177 1 5178
spec 4331 5 5179
spec 5168 109 5180
spec 5156 17 5181
spec 5144 124 5182
mp 161 5183 1100
mp 5104 5184 1100
mp 5098 5185 1100
mp 5116 5128 5186
= 745 156
imp 5188 86
all 5189
imp 5190 86
* 6 220
+ 5192 124
= 5193 609
+ 55 17
= 5195 609
imp 5196 5124
imp 5194 5197
imp 5191 5198
= 1123 241
imp 5200 86
all 5201
imp 5202 86
+ 494 220
= 5204 812
+ 644 109
= 5206 812
imp 5207 192
imp 5205 5208
imp 5203 5209
all 5210
= 721 218
imp 5212 86
all 5213
imp 5214 86
+ 2410 572
= 5216 733
imp 5217 5164
imp 5215 5218
all 5219
all 5220
spec 4331 109 5179
spec 5221 5 5222
spec 5211 124 5223
spec 5199 17 5224
mp 5095 5225 1100
mp 5098 5226 1100
mp 5104 5227 1100
mp 5111 5187 5228
mp 5088 1100 5229
+ 5096 5
= 5097 5231
= 2439 42
imp 5233 5088
spec 2448 5 2449
spec 5234 5096 5235
= 5193 1
= 5134 5195
subst 2344 124 17 5229 2464
refl 5103
law 5240
subst 5238 17 124 5239 5241
= 1 5134
subst 5243 5103 572 1100 5241
subst 2239 5103 5231 5242 5244
subst 5237 572 5231 5245 1100
mp 5232 5236 5246
mp 263 5230 5247
intro 5248
intro 5249
mp 5104 1100 1100
intro 5251
intro 5252
mp 5106 1100 5253
intro 5254
dne 5255
mp 5104 5250 5256
intro 5257
mp 161 1100 1100
intro 5259
intro 5260
mp 5106 1100 5261
intro 5262
dne 5263
mp 161 5258 5264
intro 5265
+ 4692 17
= 5267 609
imp 5268 86
imp 3294 5269
imp 5270 86
subst 5271 220 181 1100 1100
mp 5107 5266 5272
intro 5273
mp 5098 1100 1100
intro 5275
intro 5276
mp 5100 1100 5277
intro 5278
dne 5279
mp 5098 5274 5280
intro 5281
mp 5095 1100 1100
intro 5283
intro 5284
mp 5100 1100 5285
intro 5286
dne 5287
mp 5095 5282 5288
intro 5289
= 745 5
imp 5291 86
all 5292
imp 5293 86
+ 2277 124
= 5295 609
imp 5296 86
imp 5294 5297
imp 5298 86
subst 5299 220 181 1100 1100
mp 5101 5290 5300
mp 5091 1100 5301
intro 5302
gen 5303
mp 5071 5087 5304
intro 5305
dne 5306
intro 5307
intro 5308
gen 5309
gen 5310
gen 5311
gen 5312
gen 5313
gen 5314
mp 275 5068 5315
intro 5316
s 4254
+ 5318 1
= 5319 4254
imp 5320 86
all 5321
imp 5322 86
spec 169 227 1100
+ 4275 1
= 5325 4254
imp 5326 86
all 5327
imp 5328 86
= 5319 4275
imp 5330 86
all 5331
imp 5332 86
+ 3466 220
s 5334
+ 5335 1
* 573 17
+ 5337 124
= 5336 5338
imp 5339 86
all 5340
imp 5341 86
+ 5338 1
= 5343 5
imp 5344 86
all 5345
imp 5346 86
= 5336 5
imp 5348 86
all 5349
imp 5350 86
imp 5347 5351
imp 5342 5352
* 720 124
+ 5354 572
s 5355
+ 5356 1
= 5357 17
imp 5358 86
all 5359
imp 5360 86
= 5357 5
imp 5362 86
all 5363
imp 5364 86
imp 105 5365
imp 5361 5366
all 5367
s 227
spec 122 5369 1100
spec 5368 230 5370
spec 5353 227 5371
+ 2812 221
+ 5373 1
= 5374 4275
imp 5375 86
all 5376
imp 5377 86
= 5319 5373
imp 5379 86
all 5380
imp 5381 86
+ 3466 573
= 5336 5383
imp 5384 86
all 5385
imp 5386 86
+ 5383 1
= 5388 5
imp 5389 86
all 5390
imp 5391 86
imp 5392 5351
imp 5387 5393
spec 5368 3868 5370
spec 5394 230 5395
+ 2812 218
+ 5397 1
= 5398 5373
imp 5399 86
all 5400
imp 5401 86
= 5319 5397
imp 5403 86
all 5404
imp 5405 86
+ 3466 221
= 5336 5407
imp 5408 86
all 5409
imp 5410 86
+ 5407 1
= 5412 5
imp 5413 86
all 5414
imp 5415 86
imp 5416 5351
imp 5411 5417
+ 226 241
spec 5368 5419 5370
spec 5418 3868 5420
= 5369 5419
= 5318 1
imp 5423 5351
spec 107 5369 1100
spec 5424 5419 5425
= 1 5397
addS 226 109
law 5428
refl 5419
law 5430
subst 5427 5419 5369 5429 5431
mp 5422 5426 5432
mp 5406 5421 5433
+ 2812 1
= 5435 2812
imp 5436 86
all 5437
imp 5438 86
+ 3466 1
= 5440 3466
imp 5441 86
all 5442
imp 5443 86
+ 3466 5
= 5412 5445
imp 5446 86
all 5447
imp 5448 86
imp 5294 5449
imp 5444 5450
+ 5354 1
= 5452 5354
imp 5453 86
all 5454
imp 5455 86
+ 5354 17
+ 5457 1
+ 5354 5
= 5458 5459
imp 5460 86
all 5461
imp 5462 86
imp 105 5463
imp 5456 5464
all 5465
* 922 220
+ 5467 1
= 5468 109
imp 5469 86
all 5470
imp 5471 86
+ 5467 17
+ 5473 1
= 5474 132
imp 5475 86
all 5476
imp 5477 86
imp 105 5478
imp 5472 5479
all 5480
all 5481
spec 141 226 1100
spec 5482 226 5483
spec 5466 241 5484
spec 5451 218 5485
spec 89 226 1100
mp 5439 5486 5487
mp 225 5488 1100
mp 5402 5434 5489
mp 5382 5396 5490
+ 617 1
= 5492 4275
imp 5493 86
all 5494
imp 5495 86
= 5374 617
imp 5497 86
all 5498
imp 5499 86
= 5388 5337
imp 5501 86
all 5502
imp 5503 86
+ 5337 1
= 5505 5
imp 5506 86
all 5507
imp 5508 86
imp 5509 5392
imp 5504 5510
+ 5354 720
+ 5512 1
= 5513 17
imp 5514 86
all 5515
imp 5516 86
= 5513 5
imp 5518 86
all 5519
imp 5520 86
imp 105 5521
imp 5517 5522
all 5523
spec 122 3868 1100
spec 5524 229 5525
spec 5511 230 5526
* 221 156
+ 5528 1
= 5529 617
imp 5530 86
all 5531
imp 5532 86
= 5374 5528
imp 5534 86
all 5535
imp 5536 86
* 573 241
= 5388 5538
imp 5539 86
all 5540
imp 5541 86
+ 5538 1
= 5543 5
imp 5544 86
all 5545
imp 5546 86
imp 5547 5392
imp 5542 5548
spec 5524 3864 5525
spec 5549 229 5550
= 3868 3864
= 5373 1
imp 5553 5392
spec 107 3868 1100
spec 5554 3864 5555
= 1 5528
mulS 218 5
law 5558
refl 3864
law 5560
subst 5557 3864 3868 5559 5561
mp 5552 5556 5562
mp 5537 5551 5563
= 5543 820
imp 5565 86
all 5566
imp 5567 86
imp 3294 5568
imp 3465 5569
= 721 720
imp 5571 86
all 5572
imp 5573 86
* 720 17
+ 5575 1
= 5576 1634
imp 5577 86
all 5578
imp 5579 86
imp 105 5580
imp 5574 5581
all 5582
= 1220 109
imp 5584 86
all 5585
imp 5586 86
* 922 17
+ 5588 1
= 5589 145
imp 5590 86
all 5591
imp 5592 86
imp 105 5593
imp 5587 5594
all 5595
all 5596
spec 154 218 1100
spec 5597 218 5598
spec 5583 6 5599
spec 5570 1 5600
mp 3461 5601 3500
mp 174 5602 1100
mp 5533 5564 5603
mp 5500 5527 5604
= 230 230
spec 5494 17 1100
mp 5606 5607 4389
intro 5608
mp 5496 5605 5609
mp 5378 5491 5610
mp 5333 5372 5611
= 230 227
= 4275 1
imp 5614 5347
spec 107 230 1100
spec 5615 227 5616
= 1 4254
refl 227
law 5619
subst 5618 227 220 1100 5620
subst 5614 220 227 5621 1100
mp 5613 5617 5622
mp 5329 5612 5623
mp 5323 5324 5624
intro 5625
imp 192 86
spec 216 1 1100
spec 215 5 5628
mp 5627 5629 1100
mp 174 5626 5630
intro 5631
dne 5632
intro 5633
intro 5634
intro 5635
gen 5636
gen 5637
gen 5638
gen 5639
gen 5640
gen 5641
mp 240 5317 5642
intro 5643
imp 2667 86
spec 198 1 1100
spec 197 5 5646
imp 118 86
imp 5648 4262
spec 194 5 1100
spec 5649 1 5650
mp 188 5651 1100
mp 192 5647 5652
imp 264 118
spec 107 5 1100
spec 5654 1 5655
subst 2667 1 5 1100 2671
mp 101 5656 5657
mp 105 1100 5658
intro 5659
mp 5645 5653 5660
intro 5661
gen 5662
gen 5663
mp 217 5644 5664
intro 5665
spec 186 1 1100
spec 4766 1 4767
mp 208 5668 1100
subst 2667 1 0 1100 2671
mp 4764 5669 5670
intro 5671
mp 180 5667 5672
intro 5673
gen 5674
mp 210 5666 5675
intro 5676
= 157 17
imp 5678 86
all 5679
imp 5680 86
spec 169 5 1100
= 242 17
imp 5683 86
all 5684
imp 5685 86
imp 105 3294
imp 5686 5687
spec 3307 1 3308
spec 5688 5 5689
imp 265 3294
imp 118 5691
spec 198 5 1100
spec 5692 1 5693
mp 105 5694 1100
mp 175 5695 1100
mp 174 5690 5696
mp 192 5697 1100
mp 5681 5682 5698
intro 5699
dne 5700
intro 5701
intro 5702
gen 5703
gen 5704
mp 203 5677 5705
intro 5706
mp 180 5667 1100
= 219 109
imp 5709 86
all 5710
imp 5711 86
spec 5710 1 1100
+ 218 5
= 5714 1
= 1 130
refl 132
law 5717
subst 5716 132 17 1100 5718
subst 2814 17 132 5719 2822
= 5714 125
subst 3000 5 181 1100 3002
+ 51 4248
+ 109 181
+ 124 6
= 1 5725
= 5725 1
+ 109 204
+ 51 5
+ 124 5729
= 5730 1
+ 51 110
+ 124 5
+ 51 5733
= 5734 204
= 125 2439
spec 15 109 1100
spec 5736 1 5737
refl 5732
law 5739
subst 5735 110 4248 5738 5740
+ 124 204
+ 51 125
= 5742 5743
+ 220 8
+ 5 5112
= 5745 5746
all 5747
spec 34 109 1100
spec 5748 51 5749
spec 5744 1 5750
subst 5731 5732 5723 5741 5751
= 5725 125
= 6 1
+ 1 51
spec 15 1 1100
spec 14 51 5756
+ 5 51
= 1 5758
= 5758 1
s 4740
+ 5 0
s 5762
= 5763 181
add0 1
law 5765
refl 5761
law 5767
subst 5764 4740 1 5766 5768
addS 1 0
law 5770
subst 5760 5761 181 5769 5771
refl 5755
law 5773
subst 5759 5755 181 5772 5774
subst 5754 5755 204 5757 5775
refl 5724
law 5777
subst 5753 181 204 5776 5778
subst 5727 5728 5723 5752 5779
subst 5726 5724 5723 5780 5778
+ 51 109
+ 5782 1
+ 51 124
+ 5784 5
= 5785 1
+ 5784 1
= 5787 5743
+ 5729 1
+ 51 8
= 5789 5790
all 5791
spec 23 51 1100
spec 5792 109 5793
spec 5788 1 5794
subst 5786 5732 5723 5741 5795
= 5714 13
= 218 1
+ 109 51
spec 5736 51 5737
+ 124 51
= 1 5801
= 5801 1
+ 109 0
s 5804
+ 124 0
s 5806
= 5807 181
add0 109
law 5809
refl 5805
law 5811
subst 5808 5804 109 5810 5812
addS 109 0
law 5814
subst 5803 5805 241 5813 5815
refl 5799
law 5817
subst 5802 5799 241 5816 5818
subst 5798 5799 5782 5800 5819
refl 242
law 5821
subst 5797 241 5782 5820 5822
subst 5715 5783 5723 5796 5823
subst 5715 5723 5724 5781 5824
subst 5721 181 5 5722 5825
subst 5715 132 17 5720 5826
mp 5683 5713 5827
intro 5828
mp 5712 1100 5829
intro 5830
gen 5831
mp 184 5708 5832
intro 5833
dne 5834
mp 5686 1100 5835
intro 5836
= 109 110
= 1 5804
+ 17 0
add0 17
law 5841
refl 5840
law 5843
subst 5839 5840 17 5842 5844
subst 5838 0 1 5670 5845
subst 3963 25 5 1100 5846
mp 37 1100 5847
intro 5848
dne 5849
mp 5686 1100 5850
intro 5851
mp 180 5837 5852
intro 5853
dne 5854
mp 5686 1100 5855
intro 5856
gen 5857
mp 104 1100 5858
intro 5859
dne 5860
intro 5861
intro 5862
gen 5863
gen 5864
mp 199 5707 5865
intro 5866
imp 174 86
= 8 156
imp 5869 86
all 5870
imp 5871 86
imp 5868 5872
all 5873
imp 194 5874
all 5875
imp 94 86
= 8 0
imp 5878 86
all 5879
imp 5880 86
imp 5877 5881
all 5882
ind 194
mp 94 1100 3932
intro 5885
dne 5886
intro 5887
gen 5888
mp 5883 5884 5889
= 25 241
imp 5891 86
all 5892
imp 5893 86
= 8 218
imp 5895 86
all 5896
imp 5897 86
spec 163 1 1100
spec 162 17 5899
= 125 5
imp 5901 86
all 5902
imp 5903 86
imp 5904 86
imp 5905 5141
spec 5906 1 1100
imp 5904 5095
spec 163 17 1100
spec 5908 1 5909
mp 118 5910 1100
subst 3304 181 5 5722 5911
mp 5686 1100 5912
intro 5913
mp 5648 5907 5914
mp 4262 5900 5915
subst 5898 181 5 5722 5916
mp 5894 1100 5917
intro 5918
gen 5919
mp 184 5708 5920
intro 5921
dne 5922
mp 5872 1100 5923
intro 5924
= 8 241
imp 5926 86
all 5927
imp 5928 86
spec 94 6 1100
subst 5929 0 1 5670 5930
mp 5872 1100 5931
intro 5932
mp 180 5925 5933
intro 5934
dne 5935
intro 5936
gen 5937
intro 5938
gen 5939
mp 5876 5890 5940
mp 195 5867 5941
intro 5942
= 181 0
imp 5944 86
= 6 181
imp 5946 86
all 5947
imp 5948 86
imp 5945 5949
imp 186 5950
all 5951
= 0 0
imp 5953 86
= 0 181
imp 5955 86
all 5956
imp 5957 86
imp 5954 5958
ind 186
mp 5953 1100 4824
intro 5961
dne 5962
intro 5963
mp 5959 5960 5964
= 181 181
spec 5947 1 1100
refl 181
law 5968
mp 5966 5967 5969
intro 5970
intro 5971
intro 5972
gen 5973
mp 5952 5965 5974
mp 187 5943 5975
intro 5976
mp 174 5690 1100
spec 107 1 1100
spec 106 5 5979
subst 3000 5 1 1100 3002
mp 2667 5980 5981
mp 192 5978 5982
mp 5681 5682 5983
intro 5984
intro 5985
gen 5986
gen 5987
mp 178 5977 5988
intro 5989
nz 1
law 5991
+ 5 181
= 5993 5762
+ 1 6
= 5995 4740
= 6 0
imp 5996 5997
+ 1 156
= 5999 13
= 156 5
imp 6000 6001
all 6002
spec 46 181 1100
spec 6003 0 6004
spec 5998 5 6005
+ 17 6
= 6007 1
+ 156 5
= 6009 1
= 1 5840
add0 5
law 6012
refl 5762
law 6014
subst 6011 5762 5 6013 6015
subst 6010 5 5762 6016 1100
+ 51 13
= 1 6009
+ 51 17
+ 6020 5
= 6021 1
+ 51 18
= 6023 204
= 25 42
spec 15 5 1100
spec 6025 1 6026
refl 5790
law 6028
subst 6024 8 13 6027 6029
+ 6020 1
+ 51 25
= 6031 6032
spec 5792 5 5793
spec 6033 1 6034
subst 6022 5790 6018 6030 6035
= 6009 13
spec 6025 51 6026
+ 17 51
= 1 6039
= 6039 1
s 5840
= 6042 181
refl 5763
law 6044
subst 6043 5762 5 6013 6045
addS 5 0
law 6047
subst 6041 5763 6 6046 6048
refl 5758
law 6050
subst 6040 5758 6 6049 6051
subst 3812 5758 5729 6038 6052
refl 7
law 6054
subst 6037 6 5729 6053 6055
subst 6010 5789 6018 6036 6056
subst 6019 7 6018 6057 6055
+ 5 204
+ 17 5729
= 6060 1
+ 17 204
= 6062 6032
+ 109 8
+ 5 110
= 6064 6065
all 6066
spec 34 5 1100
spec 6067 51 6068
spec 6063 1 6069
subst 6061 5790 6018 6030 6070
= 6007 25
refl 5993
law 6073
subst 6072 181 204 5776 6074
subst 6008 6059 6018 6071 6075
subst 6008 6018 7 6058 6076
subst 6008 7 5762 6017 6077
mp 5994 6006 6078
mp 5944 5992 6079
mp 86 1100 6080
intro 6081
gen 6082
mp 167 1100 6083
intro 6084
dne 6085
intro 6086
gen 6087
mp 170 5990 6088
intro 6089
spec 5130 1 1100
+ 241 5
= 6092 181
= 1 132
refl 25
law 6095
subst 6094 25 5 1100 6096
subst 3000 5 25 6097 3002
= 6092 1
+ 51 42
s 25
s 132
= 1 6102
= 6102 1
+ 42 51
+ 5 109
+ 6106 51
= 6107 1
+ 1 6020
= 6059 5790
spec 34 1 1100
spec 33 51 6111
spec 6110 17 6112
+ 1 6039
+ 5 5799
= 6115 8
= 110 4248
spec 15 17 1100
spec 6117 51 6118
refl 6114
law 6120
subst 6116 6039 6020 6119 6121
+ 6106 1
= 6123 6065
spec 23 1 1100
spec 22 17 6125
spec 6124 51 6126
subst 6108 6114 6109 6122 6127
subst 6108 6109 6100 6113 6128
s 42
= 1 6107
+ 42 0
s 6132
+ 6106 0
s 6134
= 6135 181
add0 42
law 6137
refl 6133
law 6139
subst 6136 6132 42 6138 6140
addS 42 0
law 6142
subst 6108 6133 6130 6141 6143
refl 6105
law 6145
subst 6131 6105 6130 6144 6146
= 6102 181
spec 6117 1 6118
refl 6101
law 6150
subst 6148 25 42 6149 6151
subst 6104 6130 6105 6147 6152
subst 6104 6105 6100 6129 6153
subst 6103 6101 6100 6154 6151
+ 5782 5
= 6156 1
+ 51 132
= 6158 204
refl 6032
law 6160
subst 6159 25 42 6149 6161
= 5783 5732
spec 5792 17 5793
spec 6163 1 6164
subst 6157 6032 6100 6162 6165
= 6092 13
= 241 1
= 1 5799
= 5799 1
= 5805 181
refl 6042
law 6172
subst 6171 5840 17 5842 6173
addS 17 0
law 6175
subst 6170 6042 156 6174 6176
refl 6039
law 6178
subst 6169 6039 156 6177 6179
subst 6168 6039 6020 6119 6180
refl 157
law 6182
subst 6167 156 6020 6181 6183
subst 6099 6031 6100 6166 6184
subst 6099 6100 6101 6155 6185
subst 6093 25 5 6098 6186
mp 158 6091 6187
intro 6188
mp 5132 1100 6189
intro 6190
gen 6191
mp 104 1100 6192
intro 6193
dne 6194
intro 6195
gen 6196
gen 6197
mp 164 6090 6198
intro 6199
= 4881 143
imp 6201 86
all 6202
imp 6203 86
+ 998 1
= 6205 970
imp 6206 86
all 6207
imp 6208 86
+ 4670 1465
+ 970 6210
= 6211 143
spec 6207 6210 1100
+ 4672 61
+ 998 6214
= 6215 4692
+ 220 5
= 1 1218
refl 6217
law 6219
subst 6218 6217 124 1100 6220
subst 2344 124 6217 6221 2464
* 1218 5
+ 4672 6223
+ 998 6224
* 1218 1
= 6225 6226
= 1 5733
refl 110
law 6229
subst 6228 110 17 1100 6230
subst 2814 17 110 6231 2822
= 6225 1
* 109 220
+ 4670 6234
+ 2277 6235
+ 61 6236
* 6217 110
* 1218 5733
= 1 6239
= 6239 1
+ 5 220
* 6242 4248
+ 17 572
+ 5 124
* 6244 6245
= 6246 1
+ 61 4670
+ 2277 6234
+ 6248 6249
+ 4675 4672
* 5 572
* 124 572
+ 6252 6253
+ 6251 6254
= 6255 1
+ 4670 6249
+ 61 6257
+ 4672 6254
+ 4675 6259
+ 4675 1
= 6260 6261
+ 6252 1
+ 4672 6263
+ 4672 1
+ 6252 6265
= 6264 6266
+ 6234 8
+ 6234 1
+ 5 6269
= 6268 6270
all 6271
spec 34 4670 1100
spec 6272 2277 6273
spec 6267 6234 6274
refl 6258
law 6276
subst 6262 6257 6236 6275 6277
+ 6251 1
+ 4675 6265
= 6279 6280
+ 4662 5
+ 6282 1
+ 4662 8
= 6283 6284
all 6285
spec 23 61 1100
spec 6286 4670 6287
spec 6281 6249 6288
subst 6256 6258 6237 6278 6289
* 5 4248
* 220 4248
+ 6291 6292
* 17 6245
* 572 6245
+ 6294 6295
= 6296 1
+ 6248 6292
+ 6251 6295
= 6299 6279
= 6295 1
* 220 1
+ 6302 970
+ 4903 998
= 6304 1
+ 2277 970
+ 6252 998
= 6307 6263
* 572 1
* 1 572
= 6309 6310
spec 63 220 1100
spec 6311 109 6312
refl 6306
law 6314
subst 6308 970 6234 6313 6315
+ 1 998
= 6304 6317
spec 6311 1 6312
refl 6303
law 6320
subst 6318 6302 2277 6319 6321
subst 6305 6306 6249 6316 6322
* 572 8
+ 4903 6309
= 6324 6325
* 609 8
* 609 1
+ 4924 6328
= 6327 6329
all 6330
spec 71 220 1100
spec 6331 1 6332
spec 6326 109 6333
subst 6301 6303 6249 6323 6334
refl 6298
law 6336
subst 6300 6292 6249 6335 6337
+ 1 6295
= 6296 6339
= 6294 1
+ 56 4670
+ 66 4672
+ 1 4672
= 6343 6344
= 67 4729
spec 63 5 1100
spec 6346 1 6347
refl 6342
law 6349
subst 6345 56 61 6348 6350
* 109 8
+ 145 4678
= 6352 6353
all 6354
spec 71 5 1100
spec 6355 1 6356
spec 69 109 6357
subst 6341 6342 6248 6351 6358
refl 6293
law 6360
subst 6340 6291 6248 6359 6361
subst 6297 6298 6250 6338 6362
* 6244 1
+ 67 6309
= 6364 6365
* 132 1
+ 4678 56
= 6367 6368
all 6369
spec 77 5 1100
spec 6370 220 6371
spec 6366 4248 6372
subst 6247 6293 6250 6363 6373
subst 6247 6250 6237 6290 6374
* 6242 110
* 6244 5733
= 6377 6364
refl 6376
law 6379
subst 6378 110 4248 5738 6380
* 1 5733
= 6239 6382
+ 1 572
= 728 6384
spec 15 220 1100
spec 6385 5 6386
refl 6238
law 6388
subst 6383 6217 6242 6387 6389
subst 6241 6376 6243 6381 6390
subst 6241 6243 6237 6375 6391
subst 6240 6238 6237 6392 6389
+ 2277 4670
+ 61 6394
+ 6234 6395
+ 6252 4672
+ 4675 6397
+ 6253 6398
= 6399 1
+ 6234 6394
+ 61 6401
+ 6253 6397
+ 4675 6403
= 6404 6261
= 6403 1
+ 6234 4670
+ 2277 6407
+ 6253 4672
+ 6252 6409
= 6410 6263
+ 6253 1
+ 1 6253
= 6412 6413
spec 15 6234 1100
spec 6414 4670 6415
refl 6408
law 6417
subst 6411 6407 6235 6416 6418
+ 6253 6263
+ 6252 6412
= 6420 6421
* 220 609
+ 6423 8
+ 6423 1
+ 5 6425
= 6424 6426
all 6427
spec 34 6234 1100
spec 6428 2277 6429
spec 6422 4670 6430
subst 6406 6408 6236 6419 6431
refl 6402
law 6433
subst 6405 6401 6236 6432 6434
+ 6253 6261
+ 4675 6412
= 6436 6437
spec 6428 61 6429
spec 6438 6394 6439
subst 6400 6402 6237 6435 6440
* 6217 1
+ 4670 6442
+ 6234 6443
+ 6253 6224
= 6445 6412
= 6224 1
+ 61 2277
+ 4670 6448
+ 4675 6252
+ 4672 6450
= 6451 1
+ 4670 2277
+ 61 6453
+ 4672 6252
+ 4675 6455
= 6456 6261
= 6265 6344
spec 15 4670 1100
spec 6458 2277 6459
refl 6454
law 6461
subst 6457 6453 6394 6460 6462
+ 4672 6261
= 6464 6280
spec 6272 61 6273
spec 6465 2277 6466
subst 6452 6454 6395 6463 6467
= 6224 6265
= 6223 1
* 6242 1
* 6244 5
= 6472 1
+ 56 6302
+ 66 4903
= 6475 1
+ 61 6302
+ 4675 4903
= 6478 6261
refl 6477
law 6480
subst 6479 6302 2277 6319 6481
+ 1 4903
= 6475 6483
refl 6474
law 6485
subst 6484 56 61 6348 6486
subst 6476 6477 6448 6482 6487
spec 6366 1 6372
subst 6473 6474 6448 6488 6489
= 6223 61
refl 6442
law 6492
subst 6491 6217 6242 6387 6493
subst 6470 6471 6448 6490 6494
refl 6443
law 6496
subst 6469 6442 6448 6495 6497
subst 6447 6449 6395 6468 6498
refl 6444
law 6500
subst 6446 6443 6395 6499 6501
+ 1 6224
= 6225 6503
+ 970 6443
refl 6505
law 6506
subst 6504 970 6234 6313 6507
subst 6233 6444 6396 6502 6508
subst 6233 6396 6237 6441 6509
subst 6233 6237 6238 6393 6510
subst 6227 110 17 6232 6511
subst 6216 6217 124 6222 6512
mp 6212 6213 6513
intro 6514
mp 6209 1100 6515
intro 6516
gen 6517
mp 113 1100 6518
intro 6519
dne 6520
mp 6204 1100 6521
intro 6522
gen 6523
mp 128 1100 6524
intro 6525
dne 6526
intro 6527
intro 6528
gen 6529
gen 6530
gen 6531
gen 6532
mp 155 6200 6533
intro 6534
+ 877 1
= 6536 130
imp 6537 86
all 6538
imp 6539 86
+ 572 124
+ 6541 1
= 6542 877
imp 6543 86
all 6544
imp 6545 86
+ 877 8
= 6547 130
spec 6544 8 1100
+ 6541 18
= 6550 4248
+ 1218 1
= 6550 6552
= 6550 1
+ 109 220
+ 5 6555
+ 1 6556
+ 6217 110
+ 1218 5733
= 1 6559
= 6559 1
+ 6242 4248
+ 6244 6245
= 6563 1
+ 1 6555
+ 5 6565
spec 6067 1 6068
spec 32 6555 6567
+ 220 4248
+ 5 6569
+ 572 6245
+ 17 6571
= 6572 25
= 6571 1
+ 1 877
+ 5 6541
= 6576 8
spec 6385 109 6386
refl 6575
law 6579
subst 6577 877 6555 6578 6580
+ 572 8
+ 5 728
= 6582 6583
+ 609 8
+ 5 1227
= 6585 6586
all 6587
spec 34 220 1100
spec 6588 1 6589
spec 6584 109 6590
subst 6574 6575 6565 6581 6591
refl 6570
law 6593
subst 6573 6569 6565 6592 6594
+ 6244 1
+ 17 728
= 6596 6597
+ 132 1
= 6599 6064
all 6600
spec 23 5 1100
spec 6601 220 6602
spec 6598 4248 6603
subst 6564 6570 6566 6595 6604
subst 6564 6566 6557 6568 6605
+ 6242 110
+ 6244 5733
= 6608 6596
refl 6607
law 6610
subst 6609 110 4248 5738 6611
+ 1 5733
= 6559 6613
refl 6558
law 6615
subst 6614 6217 6242 6387 6616
subst 6561 6607 6562 6612 6617
subst 6561 6562 6557 6606 6618
subst 6560 6558 6557 6619 6616
+ 6555 13
+ 124 572
+ 5 17
+ 6622 6623
= 6624 1
+ 1 6242
+ 109 6626
+ 5 6244
+ 124 6628
= 6629 1
+ 109 6242
+ 1 6631
+ 124 6244
+ 5 6633
= 6634 8
+ 124 25
+ 17 125
= 6636 6637
spec 5748 5 5749
spec 6638 220 6639
refl 6632
law 6641
subst 6635 6631 6556 6640 6642
+ 124 8
+ 5 125
= 6644 6645
spec 5748 1 5749
spec 6646 6242 6647
subst 6630 6632 6557 6643 6648
+ 220 13
+ 109 6650
+ 572 6623
+ 124 6652
= 6653 125
= 6652 1
+ 1 6217
+ 5 1218
= 6657 8
refl 6656
law 6659
subst 6658 6217 6242 6387 6660
spec 6584 5 6590
subst 6655 6656 6626 6661 6662
refl 6651
law 6664
subst 6654 6650 6626 6663 6665
+ 6622 1
+ 124 728
= 6667 6668
+ 6217 1
= 6670 5745
all 6671
spec 23 109 1100
spec 6672 220 6673
spec 6669 13 6674
subst 6625 6651 6627 6666 6675
subst 6625 6627 6557 6649 6676
+ 6555 8
+ 6622 18
= 6679 6667
refl 6678
law 6681
subst 6680 8 13 6027 6682
+ 1 18
= 6550 6684
refl 6547
law 6686
subst 6685 877 6555 6578 6687
subst 6554 6678 6621 6683 6688
subst 6554 6621 6557 6677 6689
subst 6554 6557 6558 6620 6690
subst 6553 110 17 6232 6691
subst 6551 6217 124 6222 6692
mp 6548 6549 6693
intro 6694
mp 6546 1100 6695
intro 6696
gen 6697
mp 113 1100 6698
intro 6699
dne 6700
mp 6540 1100 6701
intro 6702
gen 6703
mp 128 1100 6704
intro 6705
dne 6706
intro 6707
intro 6708
gen 6709
gen 6710
gen 6711
gen 6712
mp 142 6535 6713
intro 6714
= 125 17
imp 6716 86
all 6717
imp 6718 86
= 6644 17
spec 5114 8 1100
+ 220 18
= 6722 1
= 6722 13
= 1 124
+ 220 17
= 1 6726
refl 5733
law 6728
subst 6727 5733 109 1100 6729
refl 109
law 6731
subst 6725 109 5733 6730 6732
+ 1 6245
+ 5733 1
+ 6726 5
= 1 6736
= 6736 1
+ 6245 1
+ 17 220
+ 6740 5
= 6741 1
+ 5 2439
spec 32 124 6567
+ 17 6217
= 6745 25
= 5112 2444
spec 15 124 1100
spec 6747 1 6748
refl 6645
law 6750
subst 6746 125 2439 6749 6751
+ 6740 1
+ 17 5112
= 6753 6754
spec 6601 124 6602
spec 6755 1 6756
subst 6742 6645 6743 6752 6757
subst 6742 6743 6734 6744 6758
= 6736 13
spec 6747 5 6748
refl 6735
law 6762
subst 6760 5733 6245 6761 6763
subst 6738 6739 6734 6759 6764
subst 6737 6735 6734 6765 6763
+ 124 13
+ 220 6623
= 6768 1
+ 5 6726
= 6770 8
refl 6613
law 6772
subst 6771 5733 6245 6761 6773
all 6584
spec 34 124 1100
spec 6775 1 6776
spec 5747 5 6777
subst 6769 6613 6734 6774 6778
= 6722 5112
refl 6644
law 6781
subst 6780 8 13 6027 6782
subst 6723 6767 6734 6779 6783
subst 6723 6734 6735 6766 6784
subst 6724 5733 109 6733 6785
subst 6723 110 17 6232 6786
mp 6720 6721 6787
intro 6788
mp 5116 1100 6789
intro 6790
gen 6791
mp 113 1100 6792
intro 6793
dne 6794
mp 6719 1100 6795
intro 6796
gen 6797
mp 113 1100 6798
intro 6799
dne 6800
intro 6801
intro 6802
gen 6803
gen 6804
gen 6805
mp 123 6715 6806
intro 6807
= 5762 1
spec 103 0 1100
= 5840 1
subst 6811 5 1 1100 6013
mp 6809 6810 6812
intro 6813
intro 6814
gen 6815
gen 6816
mp 108 6808 6817
intro 6818
= 5755 181
spec 97 51 1100
= 1 6
subst 6822 181 204 5776 5969
subst 5760 204 181 6823 5757
mp 6820 6821 6824
intro 6825
gen 6826
mp 100 6819 6827
intro 6828
spec 92 1 1100
spec 3 1 1100
mp 3 6830 6831
intro 6832
gen 6833
mp 95 6829 6834
intro 6835
= 4740 1
spec 87 0 1100
mp 6837 6838 5766
intro 6839
gen 6840
mp 90 6836 6841
intro 6842
* 66 181
* 5 181
* 17 6845
= 6844 6846
imp 81 6847
all 6848
* 56 0
* 1 0
* 5 6851
= 6850 6852
ind 81
* 66 0
= 6855 1
* 5 0
* 17 0
= 6858 67
= 1 6857
mul0 1
law 6861
refl 6851
law 6863
subst 6860 6851 0 6862 6864
refl 6857
law 6866
subst 6859 0 6851 6865 6867
= 1 6858
mul0 5
law 6870
subst 6869 6857 0 6871 6867
subst 4764 6857 6852 6868 6872
mul0 56
law 6874
subst 6856 0 6852 6873 6875
mp 6853 6854 6876
* 287 6
= 6878 1
+ 79 66
+ 337 287
= 6881 1
+ 80 66
* 109 66
+ 6884 287
= 6885 1
+ 56 5
* 17 6887
+ 66 17
* 109 6889
= 6890 4678
* 17 6
= 1 6892
mulS 5 1
law 6894
refl 6845
law 6896
subst 6893 6845 6887 6895 6897
refl 6888
law 6899
subst 6891 6887 6845 6898 6900
= 1 6890
* 109 323
+ 6884 4678
= 6903 6904
* 124 8
+ 257 1465
= 6906 6907
all 6908
spec 71 17 1100
spec 6909 56 6910
spec 6905 5 6911
subst 6902 6888 6883 6912 6900
subst 6886 6888 6846 6901 6913
+ 1 287
= 6881 6915
refl 6880
law 6917
subst 6916 79 80 1100 6918
subst 6882 6883 6846 6914 6919
mulS 66 1
law 6921
subst 6879 6880 6846 6920 6922
intro 6923
gen 6924
mp 6849 6877 6925
gen 6926
gen 6927
mp 84 6843 6928
intro 6929
+ 109 17
* 6931 5
= 6932 1
* 1 18
* 5 6931
= 6935 1
+ 4729 61
+ 4670 4675
= 6938 1
+ 67 61
+ 145 4675
= 6941 301
spec 63 1 1100
spec 62 5 6943
refl 6940
law 6945
subst 6942 61 56 6944 6946
+ 1 4675
= 6938 6948
spec 62 17 6943
refl 6937
law 6951
subst 6949 4729 67 6950 6952
subst 6939 6940 74 6947 6953
* 5 110
+ 4670 56
= 6955 6956
spec 71 1 1100
spec 70 17 6958
spec 6957 5 6959
subst 6936 6937 74 6954 6960
* 6931 1
* 1 6931
= 6962 6963
spec 63 18 1100
spec 6964 1 6965
subst 6933 6934 74 6961 6966
gen 6967
gen 6968
gen 6969
mp 78 6930 6970
intro 6971
* 17 5993
* 17 181
+ 66 6974
= 6973 6975
imp 69 6976
all 6977
* 5 4740
+ 56 6857
= 6979 6980
ind 69
* 17 5762
= 6983 1
= 66 1
+ 56 0
+ 66 0
= 6987 323
refl 6986
law 6989
subst 6988 0 6857 6872 6990
= 1 6987
add0 56
law 6993
subst 6992 6986 56 6994 6990
subst 6985 6986 6980 6991 6995
= 6983 67
refl 6979
law 6998
subst 6997 4740 1 5766 6999
subst 6984 56 6980 6996 7000
mp 6981 6982 7001
* 109 6007
= 7003 1
* 17 9
s 18
* 109 7006
= 7007 1
+ 65 17
* 109 18
+ 7010 109
= 7011 1
+ 68 17
+ 287 145
+ 7014 109
= 7015 1
+ 67 17
+ 66 7017
+ 145 109
+ 287 7019
= 7020 288
* 109 6
= 1 7022
mulS 17 1
law 7024
refl 6974
law 7026
subst 7023 6974 7017 7025 7027
refl 7018
law 7029
subst 7021 7017 6974 7028 7030
+ 7014 1
+ 287 301
= 7032 7033
+ 4863 1
+ 247 8
= 7035 7036
all 7037
spec 23 66 1100
spec 7038 67 7039
spec 7034 17 7040
subst 7016 7018 6975 7031 7041
= 7011 4248
refl 7009
law 7044
subst 7043 65 68 1100 7045
subst 7012 7013 6975 7042 7046
mulS 17 8
law 7048
subst 7008 7009 6975 7047 7049
= 7003 4678
addS 5 1
law 7052
refl 6973
law 7054
subst 7051 5993 9 7053 7055
subst 7004 7005 6975 7050 7056
intro 7057
gen 7058
mp 6978 7002 7059
gen 7060
gen 7061
mp 72 6972 7062
intro 7063
= 6845 3579
imp 62 7065
all 7066
= 6851 48
ind 62
= 6857 1
* 0 5
= 1 7071
spec 49 1 1100
refl 48
law 7074
subst 7072 48 0 7073 7075
subst 7070 0 48 7076 6862
mp 7068 7069 7077
= 6892 1
= 6889 1
+ 61 5
* 6 17
= 1 7082
spec 59 1 1100
spec 58 5 7084
refl 3579
law 7086
subst 7083 3579 7081 7085 7087
= 6889 42
refl 6887
law 7090
subst 7089 56 61 1100 7091
subst 7080 7081 3579 7088 7092
subst 7079 6887 3579 7093 6895
intro 7094
gen 7095
mp 7067 7078 7096
gen 7097
mp 64 7064 7098
intro 7099
* 6 181
+ 6845 181
= 7101 7102
imp 58 7103
all 7104
+ 6851 0
= 3737 7106
ind 58
= 3741 1
+ 6857 0
= 1 7110
add0 6851
law 7112
refl 7106
law 7114
subst 7111 7106 6851 7113 7115
subst 4764 6851 7106 7116 6865
subst 7109 0 7106 7117 3745
mp 7107 7108 7118
* 156 6
= 7120 1
+ 494 156
= 7122 1
+ 57 6
+ 66 5
+ 7125 156
= 7126 1
+ 57 5
s 7128
+ 7125 17
s 7130
= 7131 1
+ 6887 1
s 7133
+ 6889 5
s 7135
= 7136 1
+ 6887 181
+ 6889 6
= 7139 5995
refl 7138
law 7141
subst 7140 6887 6845 6898 7142
= 1 7139
addS 6887 1
law 7145
subst 7144 7138 7134 7146 7142
subst 7137 7138 7102 7143 7147
= 7131 181
+ 7125 1
+ 323 5
= 7150 7151
+ 287 5
+ 7153 1
+ 288 5
= 7154 7155
all 7156
spec 29 56 1100
spec 7157 1 7158
spec 7152 5 7159
refl 7129
law 7161
subst 7149 7128 7133 7160 7162
subst 7132 7134 7102 7148 7163
addS 57 5
law 7165
subst 7127 7129 7102 7164 7166
= 7122 5999
subst 7168 55 57 1100 3883
subst 7123 7124 7102 7167 7169
mulS 6 1
law 7171
subst 7121 3881 7102 7170 7172
intro 7173
gen 7174
mp 7105 7119 7175
gen 7176
mp 60 7100 7177
intro 7178
* 51 181
= 7180 181
imp 53 7181
all 7182
* 51 0
= 7184 0
ind 53
mul0 51
law 7187
mp 7185 7186 7188
* 51 6
= 7190 1
+ 52 51
+ 475 51
= 7193 1
+ 52 0
s 7195
+ 475 0
s 7197
= 7198 1
s 52
= 476 181
refl 7200
law 7202
subst 7201 52 1 1100 7203
= 7198 181
add0 52
law 7206
refl 7196
law 7208
subst 7205 7195 52 7207 7209
subst 7199 7200 181 7204 7210
addS 52 0
law 7212
subst 7194 7196 181 7211 7213
mulS 51 1
law 7215
subst 7191 7192 181 7214 7216
intro 7217
gen 7218
mp 7183 7189 7219
mp 54 7179 7220
intro 7221
* 0 181
= 7223 0
imp 49 7224
all 7225
* 0 0
= 7227 0
ind 49
mul0 0
law 7230
mp 7228 7229 7231
* 0 6
= 7233 1
+ 48 0
+ 7071 0
= 7236 1
add0 48
law 7238
subst 7237 48 0 1100 7239
mulS 0 1
law 7241
subst 7234 7235 0 7240 7242
intro 7243
gen 7244
mp 7226 7232 7245
mp 50 7222 7246
intro 7247
= 110 25
imp 7249 2810
= 125 8
= 124 5
imp 7251 7252
all 7253
spec 40 17 1100
spec 7254 5 7255
spec 7250 1 7256
= 132 1
= 6106 1
spec 14 5 5756
subst 7259 13 8 7260 1100
subst 7258 42 8 7261 6149
mp 36 7257 7262
intro 7263
gen 7264
gen 7265
gen 7266
mp 47 7248 7267
intro 7268
+ 17 181
= 7270 5993
imp 7271 37
imp 38 7272
all 7273
= 5762 4740
imp 7275 101
ind 38
subst 6811 4740 1 5766 1100
subst 264 5762 1 7278 6016
intro 7279
mp 7276 7277 7280
= 6101 9
inj 25 8
law 7283
+ 109 6
= 7285 1
subst 7286 5993 9 7053 1100
= 1 7285
addS 17 1
law 7289
refl 7270
law 7291
subst 7288 7270 6101 7290 7292
subst 6104 7270 9 7287 7293
mp 7282 7284 7294
mp 36 1100 7295
intro 7296
intro 7297
gen 7298
mp 7274 7281 7299
gen 7300
gen 7301
mp 41 7269 7302
intro 7303
+ 109 18
= 7305 1
+ 6931 5
= 7307 1
+ 6623 1
+ 17 109
+ 7310 1
+ 17 110
= 7311 7312
spec 6601 17 6602
spec 7313 1 7314
= 7307 13
spec 6117 5 6118
refl 19
law 7318
subst 7316 18 6623 7317 7319
subst 7308 7309 31 7315 7320
= 1 7307
+ 6931 1
+ 109 25
= 7323 7324
= 6735 6644
all 7326
spec 23 17 1100
spec 7327 5 7328
spec 7325 1 7329
subst 7322 19 20 7330 7319
subst 7306 19 31 7321 7331
gen 7332
gen 7333
gen 7334
mp 35 7304 7335
intro 7336
+ 17 13
+ 132 17
= 1 7339
spec 7327 1 7328
spec 6600 5 7341
refl 26
law 7343
subst 7340 26 7338 7342 7344
= 7305 110
refl 20
law 7347
subst 7346 8 13 6027 7348
subst 7306 7338 26 7345 7349
subst 7308 20 26 7350 7330
gen 7351
gen 7352
gen 7353
mp 30 7337 7354
intro 7355
+ 18 181
+ 17 5993
= 7357 7358
imp 21 7359
all 7360
+ 8 0
+ 5 4740
= 7362 7363
ind 21
+ 18 0
= 7366 1
= 18 25
= 1 5762
refl 4740
law 7370
subst 7369 4740 1 5766 7371
refl 8
law 7373
subst 7368 1 4740 7372 7374
add0 8
law 7376
subst 7367 8 7363 7375 7377
mp 7364 7365 7378
+ 6931 6
= 7380 1
s 19
s 7307
= 7383 1
s 20
s 7305
= 7386 1
+ 17 9
+ 109 7006
= 7389 110
= 1 6007
subst 7391 5993 9 7053 6074
refl 7388
law 7393
subst 7390 9 5993 7392 7394
= 1 7389
addS 17 8
law 7397
subst 7396 7388 7385 7398 7394
subst 7387 7388 7358 7395 7399
= 7383 181
refl 7382
law 7402
subst 7401 19 20 1100 7403
subst 7384 7385 7358 7400 7404
addS 18 1
law 7406
subst 7381 7382 7358 7405 7407
intro 7408
gen 7409
mp 7361 7379 7410
gen 7411
gen 7412
mp 24 7356 7413
intro 7414
+ 181 5
= 5993 7416
imp 14 7417
all 7418
= 4740 2
ind 14
+ 0 5
= 1 7422
refl 2
law 7424
subst 7423 2 1 6831 7425
subst 6809 1 2 7426 5766
mp 7420 7421 7427
= 7006 1
s 13
+ 6 17
= 1 7431
spec 11 1 1100
spec 10 5 7433
refl 7416
law 7435
subst 7432 7416 7430 7434 7436
= 7006 181
refl 9
law 7439
subst 7438 8 13 1100 7440
subst 7429 7430 7416 7437 7441
subst 6008 9 7416 7442 7053
intro 7443
gen 7444
mp 7419 7428 7445
gen 7446
mp 16 7415 7447
intro 7448
+ 6 181
s 5993
= 7450 7451
imp 10 7452
all 7453
+ 181 0
= 7455 5761
ind 10
+ 6 0
= 7458 1
subst 5946 1 4740 7372 5969
add0 181
law 7461
subst 7459 181 5761 7460 7462
mp 7456 7457 7463
+ 156 6
= 7465 1
s 7
s 6009
= 7468 1
s 9
s 7006
= 7471 181
refl 7470
law 7473
subst 7472 9 5993 7392 7474
= 7468 181
refl 7467
law 7477
subst 7476 7 9 1100 7478
subst 7469 7470 7451 7475 7479
addS 6 1
law 7481
subst 7466 7467 7451 7480 7482
intro 7483
gen 7484
mp 7454 7464 7485
gen 7486
mp 12 7449 7487
intro 7488
+ 0 181
= 7490 181
imp 3 7491
all 7492
+ 0 0
= 7494 0
ind 3
add0 0
law 7497
mp 7495 7496 7498
+ 0 6
= 7500 1
s 2
s 7422
= 7503 181
refl 7502
law 7505
subst 7504 2 1 1100 7506
addS 0 1
law 7508
subst 7501 7502 181 7507 7509
intro 7510
gen 7511
mp 7493 7499 7512
mp 4 7489 7513"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n2) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((n1 + n5) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n4 * n6) = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n4 * n6)) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (n4 * n6)) → False)) → False) → (((((n4 * n6) * n7) + n8) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n2 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n2) = n9))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)))))))) → ((((∃ n8 : Nat, ((n1 + n8) = n0)) → ((n1 + n5) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = n1)) → (n5 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)))))))) → (((((n4 * n6) = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n4 * n6))) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (n4 * n6))) ∧ ((((n4 * n6) * n7) + n8) = n3))))) → (n2 = n7)))))))))))))))) :=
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
