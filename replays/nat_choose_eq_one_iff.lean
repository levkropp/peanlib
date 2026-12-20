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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n5
+ 18 0
v n6
= 19 20
s 10
s 22
+ 23 2
v n1
* 22 25
s 26
= 24 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 22
= 4 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
s 4
+ 41 2
v n11
= 42 43
imp 44 6
all 45
imp 46 6
s 25
+ 48 2
* 41 0
s 50
= 49 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 25
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 41 25
s 66
+ 67 2
s 41
* 69 0
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 47 85
all 86
all 87
s 18
+ 89 2
v n9
s 91
* 92 25
s 93
= 90 94
imp 95 6
all 96
imp 97 6
* 2 94
+ 99 18
= 4 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 107 6
imp 88 108
imp 109 6
imp 110 6
imp 40 111
imp 112 6
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
v n10
= 42 120
imp 121 6
all 122
imp 123 6
imp 124 85
all 125
all 126
s 56
+ 128 2
v n8
s 130
* 131 25
s 132
= 129 133
imp 134 6
all 135
imp 136 6
* 2 133
+ 138 56
= 4 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 137 144
imp 145 6
imp 146 6
imp 127 147
imp 148 6
imp 149 6
imp 40 150
imp 151 6
imp 152 6
all 153
imp 154 6
imp 155 6
all 156
imp 157 6
= 42 130
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 20
* 166 25
s 167
= 3 168
imp 169 6
all 170
imp 171 6
* 2 168
+ 173 0
= 4 174
imp 175 6
all 176
imp 177 6
imp 178 6
imp 172 179
imp 180 6
imp 181 6
imp 165 182
imp 183 6
imp 184 6
imp 40 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 6
all 191
imp 192 6
* 25 2
* 194 56
= 195 4
imp 196 6
imp 193 197
imp 198 6
imp 199 6
imp 158 200
imp 201 6
imp 202 6
imp 119 203
imp 204 6
imp 205 6
imp 21 206
imp 207 6
imp 208 6
all 209
imp 210 6
imp 211 6
all 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 17 220
imp 221 6
imp 12 222
imp 223 6
= 2 22
imp 224 225
all 226
imp 11 6
= 25 2
imp 228 229
imp 227 230
imp 230 227
imp 232 6
imp 231 233
imp 234 6
all 235
all 236"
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
= 0 0
imp 186 242
+ 127 112
v n5
= 244 245
s 51
+ 247 1
* 51 5
s 249
= 248 250
imp 251 89
all 252
imp 253 89
* 1 250
+ 255 51
= 17 256
imp 257 89
all 258
imp 259 89
imp 260 89
imp 254 261
imp 262 89
v n10
= 169 264
imp 265 89
all 266
imp 267 89
* 168 112
s 269
= 7 270
imp 271 89
all 272
imp 273 89
* 1 270
+ 275 5
= 127 276
imp 277 89
all 278
imp 279 89
imp 280 89
imp 274 281
imp 282 89
* 168 5
s 284
+ 285 1
s 168
* 287 112
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 284
= 127 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 283 302
imp 268 303
all 304
all 305
s 245
+ 307 1
v n8
s 309
* 310 5
s 311
= 308 312
imp 313 89
all 314
imp 315 89
* 1 312
+ 317 245
= 17 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 316 323
imp 324 89
imp 325 89
imp 306 326
imp 327 89
imp 328 89
imp 263 329
imp 330 89
imp 331 89
all 332
imp 333 89
imp 334 89
all 335
imp 336 89
v n9
= 169 338
imp 339 89
all 340
imp 341 89
imp 342 303
all 343
all 344
s 127
+ 346 1
v n7
s 348
* 349 5
s 350
= 347 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 127
= 17 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
imp 364 89
imp 345 365
imp 366 89
imp 367 89
imp 263 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 373 89
all 374
imp 375 89
= 169 309
imp 377 89
all 378
imp 379 89
imp 380 303
all 381
all 382
s 112
+ 384 1
v n6
s 386
* 387 5
s 388
= 385 389
imp 390 89
all 391
imp 392 89
* 1 389
+ 394 112
= 17 395
imp 396 89
all 397
imp 398 89
imp 399 89
imp 393 400
imp 401 89
imp 402 89
imp 383 403
imp 404 89
imp 405 89
imp 263 406
imp 407 89
imp 408 89
all 409
imp 410 89
imp 411 89
all 412
imp 413 89
* 59 0
= 415 17
imp 416 89
imp 414 417
imp 418 89
imp 419 89
imp 376 420
imp 421 89
imp 422 89
imp 337 423
imp 424 89
imp 425 89
imp 246 426
imp 427 89
imp 428 89
all 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 204 440
imp 441 89
imp 243 442
imp 443 89
imp 186 444
all 445
all 446
= 169 0
imp 448 89
all 449
imp 450 89
imp 451 303
all 452
all 453
imp 263 89
imp 454 455
imp 456 89
imp 457 89
imp 263 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
+ 51 1
= 467 6
imp 468 89
all 469
imp 470 89
all 471
= 467 17
imp 473 89
all 474
imp 475 89
= 467 5
imp 477 89
all 478
imp 479 89
= 467 69
imp 481 89
all 482
imp 483 89
imp 480 484
imp 476 485
all 486
all 487
* 112 1
= 489 17
imp 490 89
all 491
imp 492 89
= 489 69
imp 494 89
all 495
imp 496 89
imp 493 497
all 498
all 499
all 500
imp 173 108
all 502
all 503
= 25 69
imp 505 89
all 506
imp 507 89
imp 480 508
all 509
all 510
= 8 112
imp 512 89
all 513
imp 514 89
= 59 17
imp 516 89
all 517
imp 518 89
imp 515 519
imp 480 520
all 521
imp 121 89
imp 522 523
imp 524 89
imp 525 89
imp 480 526
imp 527 89
imp 528 89
all 529
imp 530 89
all 531
all 532
= 7 384
imp 534 89
all 535
imp 536 89
* 384 1
+ 538 5
= 539 17
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
all 547
imp 548 89
all 549
all 550
* 270 1
+ 552 5
= 553 127
imp 554 89
all 555
imp 556 89
imp 557 89
imp 274 558
imp 559 89
imp 560 283
all 561
all 562
all 563
all 564
imp 283 89
all 566
imp 567 89
all 568
all 569
all 570
imp 480 197
all 572
* 5 5
* 5 574
s 575
= 58 576
imp 577 89
all 578
imp 579 89
imp 480 580
all 581
* 112 17
* 583 59
* 148 70
= 584 585
all 586
all 587
all 588
all 589
= 467 127
imp 591 89
all 592
imp 593 89
= 8 127
imp 595 89
all 596
imp 597 89
= 59 245
imp 599 89
all 600
imp 601 89
imp 598 602
imp 480 603
all 604
= 25 112
imp 606 89
all 607
imp 608 89
* 168 245
s 610
* 611 5
* 384 245
s 613
* 614 1
s 615
= 612 616
imp 617 89
all 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 234 623
imp 609 624
imp 605 625
imp 594 626
all 627
all 628
all 629
all 630
s 70
* 5 632
+ 633 1
* 17 634
s 635
s 69
* 637 632
= 636 638
all 639
all 640
all 641
= 59 112
imp 643 89
all 644
imp 645 89
imp 204 646
imp 480 647
all 648
= 7 112
imp 650 89
all 651
imp 652 89
* 6 127
s 654
* 655 1
* 384 127
s 657
* 658 17
s 659
= 656 660
imp 661 89
all 662
imp 663 89
imp 653 664
all 665
imp 666 89
all 667
imp 668 89
imp 649 669
imp 476 670
all 671
all 672
s 538
+ 583 5
* 674 675
+ 17 676
* 1 675
+ 678 17
* 679 384
+ 680 5
= 677 681
all 682
all 683
all 684
all 685
= 169 658
imp 687 89
all 688
imp 689 89
* 1 658
+ 691 17
= 245 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
* 658 1
= 700 5
imp 701 89
all 702
imp 703 89
+ 245 5
= 705 692
imp 706 89
all 707
imp 708 89
imp 709 89
imp 690 710
imp 711 89
imp 704 712
imp 699 713
all 714
all 715
all 716
all 717
all 718
= 467 112
imp 720 89
all 721
imp 722 89
= 59 127
imp 724 89
all 725
imp 726 89
imp 515 727
imp 480 728
all 729
= 5 692
imp 731 89
all 732
imp 733 89
imp 734 89
imp 690 735
imp 736 89
= 169 245
imp 738 89
all 739
imp 740 89
* 168 386
s 742
= 7 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 5
= 348 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 112 749
imp 757 89
all 758
imp 759 89
imp 760 89
imp 747 761
imp 762 89
imp 756 763
imp 741 764
all 765
all 766
imp 767 89
imp 737 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 515 773
imp 730 774
imp 723 775
all 776
all 777
all 778
all 779
imp 283 598
all 781
all 782
all 783
all 784
= 347 307
imp 786 89
all 787
imp 788 89
* 346 5
+ 790 112
= 791 245
* 346 1
+ 793 17
= 794 245
imp 795 204
imp 792 796
imp 789 797
all 798
all 799
all 800
all 801
all 802
all 803
= 169 384
imp 805 89
all 806
imp 807 89
+ 538 17
= 809 127
imp 810 89
all 811
imp 812 89
imp 813 89
imp 808 814
imp 815 89
= 539 127
imp 817 89
all 818
imp 819 89
imp 820 89
imp 537 821
imp 822 89
imp 823 104
imp 816 824
all 825
all 826
all 827
all 828
imp 283 560
all 830
all 831
all 832
all 833
= 7 658
imp 835 89
all 836
imp 837 89
+ 691 5
= 245 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 838 844
imp 845 89
imp 846 104
imp 699 847
all 848
all 849
all 850
all 851
all 852
= 128 5
imp 854 89
all 855
imp 856 89
* 168 127
s 858
= 7 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 5
= 112 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 756 872
imp 741 873
all 874
all 875
imp 876 89
all 877
imp 878 89
imp 857 879
imp 522 880
imp 480 881
all 882
all 883
all 884
all 885
s 790
= 385 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 112
= 17 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
= 169 386
imp 901 89
all 902
imp 903 89
* 168 348
s 905
= 7 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 5
= 309 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 283
imp 904 920
all 921
all 922
imp 923 89
imp 900 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
all 932
all 933
all 934
all 935
* 168 309
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 338 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 756
imp 741 952
all 953
all 954
= 169 112
imp 956 89
all 957
imp 958 89
= 245 865
imp 960 89
all 961
imp 962 89
imp 963 89
imp 863 964
imp 965 89
imp 966 756
imp 959 967
imp 955 968
all 969
all 970
all 971
all 972
all 973
all 974
all 975
imp 904 303
all 977
all 978
imp 900 89
imp 979 980
imp 981 89
imp 982 89
imp 263 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
= 169 387
imp 992 89
all 993
imp 994 89
imp 995 303
all 996
all 997
* 346 112
s 999
+ 1000 1
s 346
* 1002 5
s 1003
= 1001 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 999
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 998 1018
imp 1019 89
imp 1020 89
imp 263 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 991 1029
all 1030
all 1031
imp 991 89
all 1033
imp 1034 89
all 1035
+ 245 112
= 1037 386
v n11
= 169 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 303
all 1044
all 1045
s 338
* 1047 5
s 1048
= 308 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 245
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 1062 89
imp 1046 1063
imp 1064 89
imp 1065 89
imp 263 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
= 347 312
imp 1075 89
all 1076
imp 1077 89
+ 317 127
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 1086 89
imp 306 1087
imp 1088 89
imp 1089 89
imp 263 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
* 59 127
= 1099 17
+ 349 1
= 1101 386
imp 1102 89
all 1103
imp 1104 89
= 127 0
imp 1105 1106
+ 386 1
= 1108 348
imp 1109 89
all 1110
imp 1111 89
+ 338 112
= 1113 264
v n15
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 303
all 1120
all 1121
v n13
s 1123
* 1124 5
s 1125
= 308 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 245
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1139 89
imp 1122 1140
imp 1141 89
imp 1142 89
imp 263 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
v n14
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 303
all 1157
all 1158
v n12
s 1160
* 1161 5
s 1162
= 347 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 127
= 17 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
imp 1176 89
imp 1159 1177
imp 1178 89
imp 1179 89
imp 263 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
* 59 309
= 1189 17
imp 1190 89
imp 414 1191
imp 1192 89
imp 1193 89
imp 1188 1194
imp 1195 89
imp 1196 89
imp 1151 1197
imp 1198 89
imp 1199 89
imp 1114 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1112 1214
imp 1215 89
imp 1107 1216
imp 1217 89
imp 1100 1218
imp 414 1219
imp 1098 1220
imp 1074 1221
imp 1038 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
= 7 0
imp 1231 89
all 1232
imp 1233 89
= 51 0
imp 1234 1235
+ 0 112
= 1237 127
= 308 351
imp 1239 89
all 1240
imp 1241 89
+ 356 245
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 1250 89
imp 345 1251
imp 1252 89
imp 1253 89
imp 263 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
= 347 250
imp 1263 89
all 1264
imp 1265 89
+ 255 127
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 1274 89
imp 454 1275
imp 1276 89
imp 1277 89
imp 263 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
* 59 51
= 1287 17
imp 1288 89
imp 414 1289
imp 1290 89
imp 1291 89
imp 1286 1292
imp 1293 89
imp 1294 89
imp 1262 1295
imp 1296 89
imp 1297 89
imp 1238 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 97 1312
imp 1313 89
imp 1236 1314
imp 1315 89
all 1316
= 385 250
imp 1318 89
all 1319
imp 1320 89
+ 255 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 454 1330
imp 1331 89
imp 1332 89
imp 263 1333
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
= 385 1004
imp 1345 89
all 1346
imp 1347 89
+ 1009 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 998 1357
imp 1358 89
imp 1359 89
imp 263 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 348
imp 1369 89
all 1370
imp 1371 89
imp 1372 303
all 1373
all 1374
* 307 5
s 1376
= 385 1377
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
imp 263 1394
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
= 347 1377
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
imp 263 1429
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
imp 414 1100
imp 1098 1443
imp 1074 1444
imp 1038 1445
imp 1218 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 384 17
= 1455 127
= 308 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 245
imp 1463 89
all 1464
imp 1465 89
+ 348 112
= 1467 309
= 169 1123
imp 1469 89
all 1470
imp 1471 89
imp 1472 303
all 1473
all 1474
s 1039
* 1476 5
s 1477
= 308 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 245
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
imp 263 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1160
imp 1504 89
all 1505
imp 1506 89
imp 1507 303
all 1508
all 1509
s 264
* 1511 5
s 1512
= 347 1513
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
imp 263 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 245
= 1539 17
imp 1540 89
imp 414 1541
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
= 308 346
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 347 245
imp 1574 89
all 1575
imp 1576 89
+ 349 112
= 1578 309
= 169 1161
imp 1580 89
all 1581
imp 1582 89
imp 1583 303
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 347 1589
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
imp 263 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1100 89
imp 414 1615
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
s 307
+ 1643 1
= 1644 346
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 310
= 169 1124
imp 1651 89
all 1652
imp 1653 89
imp 1654 303
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 308 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 245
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
imp 263 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 245 127
* 59 1686
= 1687 17
imp 1688 89
imp 414 1689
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
imp 789 1712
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
imp 991 480
all 1725
all 1726
= 385 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1098 1618
imp 1733 89
imp 1734 89
imp 1074 1735
imp 1736 89
imp 1737 89
imp 1038 1738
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
imp 609 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 347 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 386 112
= 1771 348
= 308 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 245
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
imp 263 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 347 1049
imp 1797 89
all 1798
imp 1799 89
+ 1054 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1046 1809
imp 1810 89
imp 1811 89
imp 263 1812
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
imp 180 1235
= 244 127
imp 376 1292
imp 1878 89
imp 1879 89
imp 1262 1880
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
= 347 384
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 385 127
imp 1908 89
all 1909
imp 1910 89
+ 387 112
= 1912 348
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 303
all 1918
all 1919
s 1047
* 1921 5
s 1922
= 347 1923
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
imp 263 1940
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
+ 1002 1
= 1973 384
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 385 346
imp 1979 89
all 1980
imp 1981 89
= 1912 349
= 308 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 245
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
imp 263 1999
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
imp 1756 480
imp 609 2043
all 2044
all 2045
all 2046
s 133
+ 2048 1
= 2049 135
imp 2050 89
all 2051
imp 2052 89
imp 108 2053
imp 1765 2054
all 2055
all 2056
all 2057
all 2058
= 17 0
imp 1648 2060
* 59 386
= 2062 17
imp 2063 89
imp 414 2064
imp 2065 89
imp 2066 89
imp 1614 2067
imp 2068 89
imp 2069 89
imp 1685 2070
imp 2071 89
imp 2072 89
imp 1650 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 789 2087
imp 2088 89
imp 2061 2089
imp 2090 89
= 17 8
imp 1642 2092
imp 1568 2093
imp 2091 2094
all 2095
all 2096
all 2097
all 2098
all 2099
= 113 346
imp 2101 89
all 2102
imp 2103 89
= 1973 112
imp 2105 89
all 2106
imp 2107 89
imp 2108 191
= 1771 349
imp 2007 1848
imp 2111 89
imp 2112 89
imp 2110 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2104 2127
imp 2128 89
imp 2109 2129
imp 2130 89
imp 2131 186
imp 1844 2132
imp 2104 2133
imp 723 2134
all 2135
all 2136
all 2137
all 2138
= 248 5
imp 2140 89
all 2141
imp 2142 89
imp 1756 2143
imp 959 2144
imp 476 2145
all 2146
all 2147
all 2148
imp 192 104
imp 1756 1342
all 2151
imp 2150 2152
imp 2152 2150
hyp
= 17 1
imp 515 2156
imp 121 2157
spec 214 5 2155
spec 2158 1 2159
imp 234 89
spec 240 1 2155
spec 239 5 2162
= 347 17
imp 2164 89
all 2165
imp 2166 89
imp 2167 191
= 25 127
imp 2169 89
all 2170
imp 2171 89
= 1037 348
imp 1796 1735
imp 2174 89
imp 2175 89
imp 2173 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2172 2190
imp 2191 89
imp 2168 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
spec 2041 5 2155
spec 2197 1 2198
= 51 1
imp 2200 89
imp 2143 2201
spec 189 51 2155
spec 2202 1 2203
imp 1869 2143
imp 1911 2205
imp 723 2206
= 308 17
imp 2208 89
all 2209
imp 2210 89
imp 2211 191
= 25 245
imp 2213 89
all 2214
imp 2215 89
= 1037 309
imp 1503 1735
imp 2218 89
imp 2219 89
imp 2217 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2216 2234
imp 2235 89
imp 2212 2236
imp 2237 89
imp 2238 2143
imp 741 2239
imp 476 2240
all 2241
spec 2148 17 2155
spec 2242 5 2243
spec 2207 1 2244
= 0 5
imp 2246 89
= 2 17
imp 2248 89
all 2249
imp 2250 89
= 0 1
imp 2252 89
imp 2253 480
imp 97 2254
spec 210 0 2155
spec 2255 5 2256
spec 97 5 2155
mp 2251 2257 2258
refl 0
law 2260
subst 191 0 5 2155 2261
mp 1461 2155 2262
intro 2263
mp 2247 2259 2264
mp 476 2245 2265
mp 959 2266 2155
mp 1756 2267 2155
mp 2143 2204 2268
= 1 5
imp 1869 1342
spec 2271 1 2155
mp 1756 2272 2155
refl 1
law 2274
subst 2270 1 51 2273 2275
mp 2200 2269 2276
mp 89 2155 2277
intro 2278
gen 2279
mp 2039 2199 2280
intro 2281
dne 2282
intro 2283
mp 2161 2163 2284
mp 108 2160 2285
= 385 5
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2291 515
spec 240 5 2155
spec 2292 1 2293
nz 0
law 2295
imp 1869 191
imp 1765 2297
imp 2238 191
imp 2211 2299
all 2300
spec 1760 17 2155
spec 2301 5 2302
spec 2298 1 2303
mp 1731 2304 2155
mp 1756 2305 2155
subst 2200 1 0 2306 2276
mp 1235 2296 2307
mp 89 2155 2308
intro 2309
gen 2310
mp 2039 2199 2311
intro 2312
dne 2313
intro 2314
mp 238 2294 2315
mp 204 2286 2316
intro 2317
intro 2318
mp 2154 2155 2319
imp 1461 89
= 385 112
imp 2322 89
all 2323
imp 2324 89
imp 2325 1235
= 113 112
imp 2327 89
all 2328
imp 2329 89
= 1771 386
imp 1820 1292
imp 2332 89
imp 2333 89
imp 1074 2334
imp 2335 89
imp 2336 89
imp 2331 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2330 2351
imp 2352 89
imp 2326 2353
imp 2354 89
imp 2325 191
imp 1074 1848
imp 2357 89
imp 2358 89
imp 2331 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2330 2373
imp 2374 89
imp 2356 2375
imp 2376 89
= 347 127
imp 2378 89
all 2379
imp 2380 89
imp 2381 1461
= 128 127
imp 2383 89
all 2384
imp 2385 89
= 1467 348
imp 1796 1547
imp 2388 89
imp 2389 89
imp 2387 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2386 2404
imp 2405 89
imp 2382 2406
imp 2407 89
imp 2381 191
imp 1538 1618
imp 2410 89
imp 2411 89
imp 1796 2412
imp 2413 89
imp 2414 89
imp 2387 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2386 2429
imp 2430 89
imp 2409 2431
imp 2432 89
imp 2433 104
imp 2408 2434
= 308 245
imp 2436 89
all 2437
imp 2438 89
imp 2439 1461
+ 245 1
= 2441 245
imp 2442 89
all 2443
imp 2444 89
+ 309 112
= 2446 309
= 347 1478
imp 2448 89
all 2449
imp 2450 89
+ 1483 127
= 17 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2451 2457
imp 2458 89
imp 2459 89
imp 1475 2460
imp 2461 89
imp 2462 89
imp 263 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 1544
imp 2472 89
imp 2473 89
imp 1503 2474
imp 2475 89
imp 2476 89
imp 2447 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2445 2491
imp 2492 89
imp 2440 2493
imp 2494 89
imp 2439 191
imp 2471 1618
imp 2497 89
imp 2498 89
imp 1503 2499
imp 2500 89
imp 2501 89
imp 2447 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2445 2516
imp 2517 89
imp 2496 2518
imp 2519 89
imp 2520 104
imp 2495 2521
all 2522
+ 387 1
= 2524 112
imp 2525 89
all 2526
imp 2527 89
imp 2528 1461
= 113 386
imp 2530 89
all 2531
imp 2532 89
= 1771 338
= 308 1163
imp 2535 89
all 2536
imp 2537 89
+ 1168 245
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
imp 2546 89
imp 1159 2547
imp 2548 89
imp 2549 89
imp 263 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 1823
imp 2559 89
imp 2560 89
imp 2534 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2533 2575
imp 2576 89
imp 2529 2577
imp 2578 89
imp 2528 191
imp 2558 1848
imp 2581 89
imp 2582 89
imp 2534 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2533 2597
imp 2598 89
imp 2580 2599
imp 2600 89
imp 2601 104
imp 2579 2602
all 2603
all 2604
spec 1874 17 2155
spec 2605 17 2606
spec 2523 1 2607
spec 2435 51 2608
= 347 5
imp 2610 89
all 2611
imp 2612 89
imp 2613 1461
= 244 348
imp 376 1544
imp 2616 89
imp 2617 89
imp 1796 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
all 2624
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
imp 598 2635
imp 2636 89
imp 2614 2637
imp 2638 89
= 1 112
mp 2321 2155 2155
refl 17
law 2642
subst 2640 17 5 2641 2643
subst 2639 5 17 2644 2155
mp 2377 2609 2645
spec 1901 17 2155
mp 2355 2646 2647
mp 1342 2155 2648
intro 2649
= 385 0
imp 2651 89
all 2652
imp 2653 89
imp 2654 1235
= 2 112
imp 2656 89
all 2657
imp 2658 89
= 1237 386
imp 1074 1295
imp 2661 89
imp 2662 89
imp 2660 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2659 2677
imp 2678 89
imp 2655 2679
imp 2680 89
imp 2654 191
imp 1286 1618
imp 2683 89
imp 2684 89
imp 1074 2685
imp 2686 89
imp 2687 89
imp 2660 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2659 2702
imp 2703 89
imp 2682 2704
imp 2705 89
= 347 0
imp 2707 89
all 2708
imp 2709 89
imp 2710 1461
= 2 127
imp 2712 89
all 2713
imp 2714 89
= 1237 348
imp 1286 1544
imp 2717 89
imp 2718 89
imp 1796 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2715 2736
imp 2737 89
imp 2711 2738
imp 2739 89
imp 2710 191
imp 1796 2685
imp 2742 89
imp 2743 89
imp 2716 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2715 2758
imp 2759 89
imp 2741 2760
imp 2761 89
imp 2762 104
imp 2740 2763
= 308 0
imp 2765 89
all 2766
imp 2767 89
imp 2768 1461
= 2 245
imp 2770 89
all 2771
imp 2772 89
= 1237 309
imp 1503 2719
imp 2775 89
imp 2776 89
imp 2774 2777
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
imp 2773 2791
imp 2792 89
imp 2769 2793
imp 2794 89
imp 2768 191
imp 1503 2685
imp 2797 89
imp 2798 89
imp 2774 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2773 2813
imp 2814 89
imp 2796 2815
imp 2816 89
imp 2817 104
imp 2795 2818
all 2819
spec 2605 0 2606
spec 2820 1 2821
spec 2764 51 2822
subst 2639 5 0 2155 2155
mp 2706 2823 2824
spec 1316 17 2155
mp 2681 2825 2826
mp 1342 2155 2827
intro 2828
mp 2321 2650 2829
intro 2830
dne 2831
intro 2832
gen 2833
intro 2834
mp 2153 2320 2835
intro 2836
gen 2837
gen 2838
intro 2839
= 112 193
imp 2841 89
all 2842
spec 572 17 2155
imp 121 480
imp 723 2845
imp 108 480
imp 476 2847
all 2848
spec 125 51 2155
spec 2849 5 2850
spec 2846 17 2851
mp 476 2852 2155
= 25 168
imp 2854 89
all 2855
imp 2856 89
= 113 384
imp 2858 89
all 2859
imp 2860 89
imp 2290 121
imp 2861 2862
= 128 17
imp 2864 89
all 2865
imp 2866 89
imp 108 857
imp 2867 2868
all 2869
spec 125 5 2155
spec 2870 6 2871
spec 2863 17 2872
spec 102 5 2155
mp 2857 2873 2874
mp 959 2875 2155
mp 609 2853 2876
mp 723 2844 2877
= 248 17
imp 2879 89
all 2880
imp 2881 89
= 169 127
imp 2883 89
all 2884
imp 2885 89
imp 2886 191
= 1467 245
imp 337 2412
imp 2889 89
imp 2890 89
imp 2888 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2867 2905
imp 2906 89
imp 2887 2907
imp 2908 89
imp 2909 89
all 2910
spec 2041 1 2155
spec 2040 17 2912
= 248 112
imp 2914 89
all 2915
imp 2916 89
= 248 6
imp 2918 89
all 2919
imp 2920 89
= 248 168
imp 2922 89
all 2923
imp 2924 89
imp 186 2143
imp 2925 2926
imp 108 2143
imp 2882 2928
all 2929
spec 125 247 2155
spec 2930 193 2931
spec 2927 17 2932
imp 480 2921
spec 175 51 2155
spec 2934 1 2935
= 2441 112
imp 2937 89
all 2938
imp 2939 89
= 385 245
imp 2941 89
all 2942
imp 2943 89
imp 2944 191
= 2446 386
imp 1074 2499
imp 2947 89
imp 2948 89
imp 2946 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2940 2963
imp 2964 89
imp 2945 2965
imp 2966 89
imp 2967 480
imp 2940 2968
imp 2194 480
imp 2172 2970
all 2971
spec 2046 5 2155
spec 2972 112 2973
spec 2969 1 2974
= 347 168
imp 2976 89
all 2977
imp 2978 89
= 308 6
imp 2980 89
all 2981
imp 2982 89
= 2441 5
imp 2984 89
all 2985
imp 2986 89
imp 2983 2987
spec 503 112 2155
spec 2988 5 2989
= 308 5
imp 2991 89
all 2992
imp 2993 89
subst 2994 127 6 2155 2155
mp 2979 2990 2995
mp 2867 2975 2996
mp 2909 2997 2155
mp 480 2936 2998
mp 2921 2933 2999
+ 287 1
= 3001 127
imp 3002 89
all 3003
imp 3004 89
imp 3005 2060
= 128 168
imp 3007 89
all 3008
imp 3009 89
= 1467 307
= 169 1511
imp 3012 89
all 3013
imp 3014 89
imp 3015 303
all 3016
all 3017
s 310
* 3019 5
s 3020
= 308 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 245
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3018 3035
imp 3036 89
imp 3037 89
imp 263 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 1538 2067
imp 3047 89
imp 3048 89
imp 3046 3049
imp 3050 89
imp 3051 89
imp 3011 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3010 3066
imp 3067 89
imp 3006 3068
imp 3069 89
= 467 245
imp 3071 89
all 3072
imp 3073 89
= 2441 384
imp 3075 89
all 3076
imp 3077 89
imp 2944 1461
imp 1074 2474
imp 3080 89
imp 3081 89
imp 2946 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 2940 3096
imp 3097 89
imp 3079 3098
imp 3099 89
s 384
+ 3101 1
= 3102 245
imp 3103 89
all 3104
imp 3105 89
imp 3106 191
= 2446 387
= 308 1923
imp 3109 89
all 3110
imp 3111 89
+ 1928 245
= 17 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3112 3118
imp 3119 89
imp 3120 89
imp 1920 3121
imp 3122 89
imp 3123 89
imp 263 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 2499
imp 3133 89
imp 3134 89
imp 3108 3135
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
imp 3146 89
all 3147
imp 3148 89
imp 3078 3149
imp 3150 89
imp 3107 3151
imp 3152 89
imp 3153 186
imp 3100 3154
imp 3078 3155
imp 3074 3156
= 467 386
imp 3158 89
all 3159
imp 3160 89
= 1108 346
imp 3162 89
all 3163
imp 3164 89
= 347 386
imp 3166 89
all 3167
imp 3168 89
imp 3169 1461
= 1108 127
imp 3171 89
all 3172
imp 3173 89
= 1113 348
imp 1188 1544
imp 3176 89
imp 3177 89
imp 1796 3178
imp 3179 89
imp 3180 89
imp 3175 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3174 3195
imp 3196 89
imp 3170 3197
imp 3198 89
= 1973 386
imp 3200 89
all 3201
imp 3202 89
imp 3203 191
= 1113 349
imp 1188 1618
imp 3206 89
imp 3207 89
imp 2007 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 89
all 3214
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
imp 3165 3225
imp 3226 89
imp 3204 3227
imp 3228 89
imp 3229 186
imp 3199 3230
imp 3165 3231
imp 3161 3232
all 3233
= 113 307
imp 3235 89
all 3236
imp 3237 89
= 308 112
imp 3239 89
all 3240
imp 3241 89
imp 3242 1461
= 113 245
imp 3244 89
all 3245
imp 3246 89
= 1771 309
imp 1503 1823
imp 3249 89
imp 3250 89
imp 3248 3251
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
imp 3262 89
all 3263
imp 3264 89
imp 3247 3265
imp 3266 89
imp 3243 3267
imp 3268 89
= 1644 112
imp 3270 89
all 3271
imp 3272 89
imp 3273 191
= 1771 310
imp 1685 1848
imp 3276 89
imp 3277 89
imp 3275 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3238 3292
imp 3293 89
imp 3274 3294
imp 3295 89
imp 3296 186
imp 3269 3297
imp 3238 3298
imp 723 3299
all 3300
all 3301
spec 2138 5 2155
spec 3302 112 3303
spec 3234 1 3304
spec 3157 17 3305
mp 594 3306 2155
= 128 346
imp 3308 89
all 3309
imp 3310 89
= 2441 307
imp 3312 89
all 3313
imp 3314 89
imp 2994 2987
imp 3315 3316
= 1108 17
imp 3318 89
all 3319
imp 3320 89
= 1108 5
imp 3322 89
all 3323
imp 3324 89
imp 108 3325
imp 3321 3326
all 3327
spec 125 112 2155
spec 3328 384 3329
spec 3317 6 3330
spec 102 112 2155
mp 3311 3331 3332
mp 2979 3333 2995
mp 3010 3307 3334
mp 2909 3335 2155
= 7 245
imp 3337 89
all 3338
imp 3339 89
= 112 0
imp 3340 3341
= 2446 127
* 59 348
= 3344 17
imp 3345 89
imp 414 3346
imp 3347 89
imp 3348 89
imp 2471 3349
imp 3350 89
imp 3351 89
imp 1262 3352
imp 3353 89
imp 3354 89
imp 3343 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 2987 3369
imp 3370 89
imp 3342 3371
imp 3372 89
subst 3373 127 6 2155 2155
mp 3070 3336 3374
mp 653 3000 3375
mp 2917 2155 3376
intro 3377
gen 3378
mp 2911 2913 3379
intro 3380
dne 3381
mp 2882 2155 3382
intro 3383
gen 3384
mp 2843 2878 3385
intro 3386
dne 3387
intro 3388
intro 3389
intro 3390
gen 3391
gen 3392
gen 3393
mp 2149 2840 3394
intro 3395
mp 723 2844 2155
= 2524 17
imp 3398 89
all 3399
imp 3400 89
imp 3401 191
= 25 386
imp 3403 89
all 3404
imp 3405 89
= 1037 338
imp 2558 1735
imp 3408 89
imp 3409 89
imp 3407 3410
imp 3411 89
imp 3412 89
all 3413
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
imp 3406 3424
imp 3425 89
imp 3402 3426
imp 3427 89
imp 3428 89
all 3429
= 1101 17
imp 3431 89
all 3432
imp 3433 89
imp 3434 191
= 25 348
imp 3436 89
all 3437
imp 3438 89
= 1037 264
imp 1151 1735
imp 3441 89
imp 3442 89
imp 3440 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3439 3457
imp 3458 89
imp 3435 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
spec 2041 127 2155
spec 3464 1 3465
+ 0 127
s 3467
+ 3468 1
= 3469 112
imp 3470 89
all 3471
imp 3472 89
= 347 3468
imp 3474 89
all 3475
imp 3476 89
+ 0 245
s 3478
= 308 3479
imp 3480 89
all 3481
imp 3482 89
+ 3479 1
= 3484 5
imp 3485 89
all 3486
imp 3487 89
imp 3488 2994
imp 3483 3489
= 2524 5
imp 3491 89
all 3492
imp 3493 89
imp 108 3494
imp 3401 3495
all 3496
s 1237
spec 125 384 2155
spec 3497 3498 3499
spec 3490 17 3500
= 384 3498
= 346 1
imp 3503 2994
spec 110 384 2155
spec 3504 3498 3505
+ 51 112
= 1 3468
= 3468 1
+ 112 51
+ 1 127
= 128 3511
spec 15 112 2155
spec 3512 51 3513
+ 127 51
= 1 3515
= 3515 1
+ 112 0
s 3518
+ 127 0
s 3520
= 3521 193
add0 112
law 3523
refl 3519
law 3525
subst 3522 3518 112 3524 3526
addS 112 0
law 3528
subst 3517 3519 384 3527 3529
refl 3510
law 3531
subst 3516 3510 384 3530 3532
= 3468 193
spec 3 112 2155
refl 3498
law 3536
subst 3534 1237 112 3535 3537
subst 3509 384 3510 3533 3538
subst 3509 3510 3507 3514 3539
subst 3508 3498 3507 3540 3537
subst 3503 3510 3507 3514 3533
subst 3503 3507 3498 3541 3542
mp 3502 3506 3543
mp 3477 3501 3544
+ 5 127
+ 3546 1
= 3547 112
imp 3548 89
all 3549
imp 3550 89
= 3469 3546
imp 3552 89
all 3553
imp 3554 89
+ 17 245
= 3484 3556
imp 3557 89
all 3558
imp 3559 89
+ 3556 1
= 3561 5
imp 3562 89
all 3563
imp 3564 89
imp 3565 3488
imp 3560 3566
+ 0 386
s 3568
+ 3569 1
= 3570 17
imp 3571 89
all 3572
imp 3573 89
= 3570 5
imp 3575 89
all 3576
imp 3577 89
imp 108 3578
imp 3574 3579
all 3580
+ 1 112
spec 125 3498 2155
spec 3581 3582 3583
spec 3567 17 3584
= 3484 18
imp 3586 89
all 3587
imp 3588 89
imp 2987 3589
imp 476 3590
+ 0 17
s 3592
+ 3593 1
= 3594 135
imp 3595 89
all 3596
imp 3597 89
imp 108 3598
imp 723 3599
all 3600
all 3601
spec 2058 0 2155
spec 3602 1 3603
spec 3601 112 3604
spec 3591 112 3605
= 113 348
imp 3607 89
all 3608
imp 3609 89
= 1101 112
imp 3611 89
all 3612
imp 3613 89
imp 3614 191
= 1771 264
imp 1151 1848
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
imp 3610 3633
imp 3634 89
imp 3615 3635
imp 3636 89
imp 3637 480
imp 3610 3638
= 25 309
imp 3640 89
all 3641
imp 3642 89
+ 310 1
= 3644 17
imp 3645 89
all 3646
imp 3647 89
imp 3648 191
= 1037 1039
v n16
= 169 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 303
all 3656
all 3657
s 1152
* 3659 5
s 3660
= 308 3661
imp 3662 89
all 3663
imp 3664 89
* 1 3661
+ 3666 245
= 17 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3665 3672
imp 3673 89
imp 3674 89
imp 3658 3675
imp 3676 89
imp 3677 89
imp 263 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 1735
imp 3687 89
imp 3688 89
imp 3650 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3643 3703
imp 3704 89
imp 3649 3705
imp 3706 89
imp 3707 480
imp 3643 3708
all 3709
spec 2046 245 2155
spec 3710 5 3711
spec 3639 1 3712
= 385 6
imp 3714 89
all 3715
imp 3716 89
imp 3717 121
spec 503 5 2155
spec 3718 245 3719
= 8 349
imp 3721 89
all 3722
imp 3723 89
subst 3724 127 6 2155 2155
mp 995 3720 3725
mp 3406 3713 3726
mp 3428 3727 2155
mp 480 3606 3728
spec 92 112 2155
mp 2386 3729 3730
mp 3555 3585 3731
= 3582 17
= 3546 1
imp 3734 3565
spec 110 3582 2155
spec 3735 17 3736
= 2524 168
imp 3738 89
all 3739
imp 3740 89
imp 3741 3341
+ 307 112
= 3743 338
= 347 3021
imp 3745 89
all 3746
imp 3747 89
+ 3026 127
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
imp 3756 89
imp 3018 3757
imp 3758 89
imp 3759 89
imp 263 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 3349
imp 3769 89
imp 3770 89
imp 2558 3771
imp 3772 89
imp 3773 89
imp 3744 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 904 3788
imp 3789 89
imp 3742 3790
imp 3791 89
s 387
+ 3793 1
= 3794 168
imp 3795 89
all 3796
imp 3797 89
imp 3798 2060
= 3743 1047
= 169 3659
imp 3801 89
all 3802
imp 3803 89
imp 3804 303
all 3805
all 3806
s 1161
* 3808 5
s 3809
= 308 3810
imp 3811 89
all 3812
imp 3813 89
* 1 3810
+ 3815 245
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3814 3821
imp 3822 89
imp 3823 89
imp 3807 3824
imp 3825 89
imp 3826 89
imp 263 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3768 2067
imp 3836 89
imp 3837 89
imp 3835 3838
imp 3839 89
imp 3840 89
imp 3800 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 995 3855
imp 3856 89
imp 3799 3857
imp 3858 89
s 349
+ 3860 1
= 3861 384
imp 3862 89
all 3863
imp 3864 89
imp 3865 3341
= 385 349
imp 3867 89
all 3868
imp 3869 89
= 1912 1511
s 1115
= 169 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 303
all 3877
all 3878
s 1124
* 3880 5
s 3881
= 308 3882
imp 3883 89
all 3884
imp 3885 89
* 1 3882
+ 3887 245
= 17 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3886 3893
imp 3894 89
imp 3895 89
imp 3879 3896
imp 3897 89
imp 3898 89
imp 263 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 1948 3349
imp 3908 89
imp 3909 89
imp 3907 3910
imp 3911 89
imp 3912 89
imp 3871 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3870 3927
imp 3928 89
imp 3866 3929
imp 3930 89
imp 3614 1461
imp 1151 1823
imp 3933 89
imp 3934 89
imp 3616 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3610 3949
imp 3950 89
imp 3932 3951
imp 3952 89
= 1101 384
imp 3954 89
all 3955
imp 3956 89
imp 3957 191
= 385 348
imp 3959 89
all 3960
imp 3961 89
= 1912 264
imp 1151 1951
imp 3964 89
imp 3965 89
imp 3963 3966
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
imp 3977 89
all 3978
imp 3979 89
imp 3962 3980
imp 3981 89
imp 3958 3982
imp 3983 89
= 112 8
imp 3984 3985
imp 3953 3986
imp 3931 3987
+ 3019 1
= 3989 346
imp 3990 89
all 3991
imp 3992 89
imp 3993 1106
= 347 310
imp 3995 89
all 3996
imp 3997 89
= 1578 1476
s 3651
= 169 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 303
all 4005
all 4006
s 3659
* 4008 5
s 4009
= 308 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 245
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
imp 4023 89
imp 4007 4024
imp 4025 89
imp 4026 89
imp 263 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 1614 1194
imp 4036 89
imp 4037 89
imp 4035 4038
imp 4039 89
imp 4040 89
imp 3999 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 3998 4055
imp 4056 89
imp 3994 4057
imp 4058 89
= 3644 127
imp 4060 89
all 4061
imp 4062 89
imp 4063 1461
= 128 309
imp 4065 89
all 4066
imp 4067 89
= 1467 1039
imp 3686 1547
imp 4070 89
imp 4071 89
imp 4069 4072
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
imp 4083 89
all 4084
imp 4085 89
imp 4068 4086
imp 4087 89
imp 4064 4088
imp 4089 89
= 3644 346
imp 4091 89
all 4092
imp 4093 89
imp 4094 191
= 347 309
imp 4096 89
all 4097
imp 4098 89
= 1578 1039
imp 3686 1621
imp 4101 89
imp 4102 89
imp 4100 4103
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
imp 4114 89
all 4115
imp 4116 89
imp 4099 4117
imp 4118 89
imp 4095 4119
imp 4120 89
= 127 8
imp 4121 4122
imp 4090 4123
imp 4059 4124
all 4125
+ 1921 1
= 4127 307
imp 4128 89
all 4129
imp 4130 89
imp 4131 2060
= 308 1047
imp 4133 89
all 4134
imp 4135 89
+ 310 112
= 4137 1161
v n17
s 4139
= 169 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 303
all 4145
all 4146
s 3872
* 4148 5
s 4149
= 308 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 245
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
imp 4163 89
imp 4147 4164
imp 4165 89
imp 4166 89
imp 263 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
= 347 1660
imp 4176 89
all 4177
imp 4178 89
+ 1665 127
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 89
imp 1657 4188
imp 4189 89
imp 4190 89
imp 263 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 2067
imp 4200 89
imp 4201 89
imp 4175 4202
imp 4203 89
imp 4204 89
imp 4138 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4136 4219
imp 4220 89
imp 4132 4221
imp 4222 89
+ 1047 1
= 4224 245
imp 4225 89
all 4226
imp 4227 89
imp 4228 1461
= 2441 338
imp 4230 89
all 4231
imp 4232 89
= 2446 1160
= 169 4139
imp 4235 89
all 4236
imp 4237 89
imp 4238 303
all 4239
all 4240
* 3872 5
s 4242
= 308 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 245
= 17 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
imp 4256 89
imp 4241 4257
imp 4258 89
imp 4259 89
imp 263 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 2474
imp 4269 89
imp 4270 89
imp 4234 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4233 4285
imp 4286 89
imp 4229 4287
imp 4288 89
= 4224 307
imp 4290 89
all 4291
imp 4292 89
imp 4293 191
= 308 338
imp 4295 89
all 4296
imp 4297 89
= 4137 1160
imp 4199 1618
imp 4300 89
imp 4301 89
imp 4268 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4298 4319
imp 4320 89
imp 4294 4321
imp 4322 89
imp 4323 2092
imp 4289 4324
imp 4223 4325
all 4326
all 4327
+ 1587 1
= 4329 346
imp 4330 89
all 4331
imp 4332 89
imp 4333 2060
= 347 1511
imp 4335 89
all 4336
imp 4337 89
= 1578 1124
v n18
s 4340
= 169 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 303
all 4346
all 4347
s 4000
* 4349 5
s 4350
= 308 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 245
= 17 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
imp 4364 89
imp 4348 4365
imp 4366 89
imp 4367 89
imp 263 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 2070
imp 4377 89
imp 4378 89
imp 4339 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4338 4393
imp 4394 89
imp 4334 4395
imp 4396 89
+ 1511 1
= 4398 127
imp 4399 89
all 4400
imp 4401 89
imp 4402 1461
= 128 264
imp 4404 89
all 4405
imp 4406 89
= 1467 1123
= 169 4340
imp 4409 89
all 4410
imp 4411 89
imp 4412 303
all 4413
all 4414
* 4000 5
s 4416
= 308 4417
imp 4418 89
all 4419
imp 4420 89
* 1 4417
+ 4422 245
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
imp 4430 89
imp 4415 4431
imp 4432 89
imp 4433 89
imp 263 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 1547
imp 4443 89
imp 4444 89
imp 4408 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4407 4459
imp 4460 89
imp 4403 4461
imp 4462 89
= 4398 346
imp 4464 89
all 4465
imp 4466 89
imp 4467 191
= 347 264
imp 4469 89
all 4470
imp 4471 89
= 1578 1123
imp 4442 1621
imp 4474 89
imp 4475 89
imp 4473 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4472 4490
imp 4491 89
imp 4468 4492
imp 4493 89
imp 4494 2092
imp 4463 4495
imp 4397 4496
all 4497
all 4498
all 4499
spec 2099 245 2155
spec 4500 5 4501
spec 4328 17 4502
spec 4126 1 4503
spec 3988 112 4504
= 3861 5
imp 4506 89
all 4507
imp 4508 89
imp 4509 3341
= 244 1511
imp 376 3349
imp 4512 89
imp 4513 89
imp 3907 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 89
all 4520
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
imp 3724 4531
imp 4532 89
imp 4510 4533
imp 4534 89
subst 4535 127 6 2155 2155
mp 3859 4505 4536
mp 3428 4537 2155
= 1101 5
imp 4539 89
all 4540
imp 4541 89
imp 4542 1106
= 8 348
imp 4544 89
all 4545
imp 4546 89
= 244 264
imp 376 1194
imp 4549 89
imp 4550 89
imp 1151 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
all 4557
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
imp 4547 4568
imp 4569 89
imp 4543 4570
imp 4571 89
subst 4572 127 6 2155 2155
mp 3792 4538 4573
subst 2640 17 3582 4574 2643
mp 3733 3737 4575
mp 3551 3732 4576
mp 3473 3545 4577
mp 1765 2155 4578
intro 4579
gen 4580
mp 3430 3466 4581
intro 4582
dne 4583
mp 1731 2155 4584
intro 4585
gen 4586
mp 2843 3397 4587
intro 4588
dne 4589
intro 4590
intro 4591
intro 4592
intro 4593
gen 4594
gen 4595
gen 4596
gen 4597
mp 2139 3396 4598
intro 4599
= 3794 307
imp 4601 89
all 4602
imp 4603 89
imp 4604 3341
= 308 387
imp 4606 89
all 4607
imp 4608 89
= 4137 1047
imp 4199 3349
imp 4611 89
imp 4612 89
imp 3835 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4609 4630
imp 4631 89
imp 4605 4632
imp 4633 89
imp 4604 191
imp 3835 4302
imp 4636 89
imp 4637 89
imp 4610 4638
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
imp 4649 89
all 4650
imp 4651 89
imp 4609 4652
imp 4653 89
imp 4635 4654
imp 4655 89
= 112 1
imp 4656 4657
imp 4634 4658
= 3861 387
imp 4660 89
all 4661
imp 4662 89
imp 4663 1461
= 2524 349
imp 4665 89
all 4666
imp 4667 89
+ 1047 112
= 4669 1511
= 347 3810
imp 4671 89
all 4672
imp 4673 89
+ 3815 127
= 17 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 4682 89
imp 3807 4683
imp 4684 89
imp 4685 89
imp 263 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 1544
imp 4695 89
imp 4696 89
imp 3907 4697
imp 4698 89
imp 4699 89
imp 4670 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4668 4714
imp 4715 89
imp 4664 4716
imp 4717 89
imp 4663 191
imp 4694 1618
imp 4720 89
imp 4721 89
imp 3907 4722
imp 4723 89
imp 4724 89
imp 4670 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4668 4739
imp 4740 89
imp 4719 4741
imp 4742 89
imp 4743 104
imp 4718 4744
all 4745
= 3989 112
imp 4747 89
all 4748
imp 4749 89
imp 4750 1461
= 113 310
imp 4752 89
all 4753
imp 4754 89
= 1771 1476
imp 4035 1823
imp 4757 89
imp 4758 89
imp 4756 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4755 4773
imp 4774 89
imp 4751 4775
imp 4776 89
imp 4750 191
imp 4035 1848
imp 4779 89
imp 4780 89
imp 4756 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4755 4795
imp 4796 89
imp 4778 4797
imp 4798 89
imp 4799 104
imp 4777 4800
all 4801
all 4802
spec 1874 346 2155
spec 4803 384 4804
spec 4746 17 4805
spec 4659 8 4806
mp 2091 4807 2155
= 2524 245
imp 4809 89
all 4810
imp 4811 89
imp 4812 2060
= 2441 386
imp 4814 89
all 4815
imp 4816 89
= 2446 338
imp 2471 2067
imp 4819 89
imp 4820 89
imp 2558 4821
imp 4822 89
imp 4823 89
imp 4818 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4817 4838
imp 4839 89
imp 4813 4840
imp 4841 89
= 2524 307
imp 4843 89
all 4844
imp 4845 89
imp 4846 191
= 308 386
imp 4848 89
all 4849
imp 4850 89
= 4137 338
imp 2558 4302
imp 4853 89
imp 4854 89
imp 4852 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4851 4869
imp 4870 89
imp 4847 4871
imp 4872 89
= 25 0
imp 4604 4874
+ 386 127
* 59 4876
= 4877 17
imp 4878 89
imp 414 4879
imp 4880 89
imp 4881 89
imp 4199 4882
imp 4883 89
imp 4884 89
imp 3835 4885
imp 4886 89
imp 4887 89
imp 4610 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4609 4902
imp 4903 89
imp 4875 4904
imp 4905 89
imp 4873 4906
imp 4842 4907
imp 1105 1461
imp 1151 3178
imp 4910 89
imp 4911 89
imp 1114 4912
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
imp 1112 4926
imp 4927 89
imp 4909 4928
imp 4929 89
= 1101 387
imp 4931 89
all 4932
imp 4933 89
imp 4934 191
= 2524 348
imp 4936 89
all 4937
imp 4938 89
= 4669 264
imp 1151 4722
imp 4941 89
imp 4942 89
imp 4940 4943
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
imp 4939 4957
imp 4958 89
imp 4935 4959
imp 4960 89
imp 4663 216
imp 4694 1692
imp 4963 89
imp 4964 89
imp 3907 4965
imp 4966 89
imp 4967 89
imp 4670 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4668 4982
imp 4983 89
imp 4962 4984
imp 4985 89
imp 4961 4986
imp 4930 4987
all 4988
= 3644 112
imp 4990 89
all 4991
imp 4992 89
imp 4993 1461
= 113 309
imp 4995 89
all 4996
imp 4997 89
= 1771 1039
imp 3686 1823
imp 5000 89
imp 5001 89
imp 4999 5002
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
imp 5013 89
all 5014
imp 5015 89
imp 4998 5016
imp 5017 89
imp 4994 5018
imp 5019 89
= 3644 384
imp 5021 89
all 5022
imp 5023 89
imp 5024 191
= 385 309
imp 5026 89
all 5027
imp 5028 89
= 1912 1039
imp 3686 1951
imp 5031 89
imp 5032 89
imp 5030 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5029 5047
imp 5048 89
imp 5025 5049
imp 5050 89
= 3989 384
imp 5052 89
all 5053
imp 5054 89
imp 5055 216
= 385 310
imp 5057 89
all 5058
imp 5059 89
= 1912 1476
imp 4035 2010
imp 5062 89
imp 5063 89
imp 5061 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5060 5078
imp 5079 89
imp 5056 5080
imp 5081 89
imp 5051 5082
imp 5020 5083
all 5084
all 5085
spec 2036 127 2155
spec 5086 112 5087
spec 4989 5 5088
spec 4908 1 5089
mp 1568 5090 2155
mp 1642 5091 2155
mp 1716 4808 5092
intro 5093
intro 5094
intro 5095
gen 5096
gen 5097
gen 5098
gen 5099
gen 5100
mp 2100 4600 5101
intro 5102
+ 346 17
+ 5104 1
= 5105 135
imp 5106 89
all 5107
imp 5108 89
= 2049 5104
imp 5110 89
all 5111
imp 5112 89
s 1037
+ 5114 1
= 5115 3743
imp 5116 89
all 5117
imp 5118 89
+ 3743 1
= 5120 5
imp 5121 89
all 5122
imp 5123 89
= 5115 5
imp 5125 89
all 5126
imp 5127 89
imp 5124 5128
imp 5119 5129
s 4876
+ 5131 1
= 5132 17
imp 5133 89
all 5134
imp 5135 89
= 5132 5
imp 5137 89
all 5138
imp 5139 89
imp 108 5140
imp 5136 5141
all 5142
+ 384 5
s 135
spec 125 5145 2155
spec 5143 5144 5146
spec 5130 25 5147
= 5145 5144
= 2048 1
imp 5150 5128
spec 110 5145 2155
spec 5151 5144 5152
= 1 5104
s 128
= 347 5155
spec 11 112 2155
spec 5156 5 5157
refl 5144
law 5159
subst 5154 5144 5145 5158 5160
mp 5149 5153 5161
mp 5113 5148 5162
+ 127 5
= 5120 5164
imp 5165 89
all 5166
imp 5167 89
imp 121 5168
imp 1460 5169
+ 387 17
+ 5171 1
= 5172 705
imp 5173 89
all 5174
imp 5175 89
imp 108 5176
imp 4812 5177
all 5178
+ 349 17
+ 5180 1
= 5181 135
imp 5182 89
all 5183
imp 5184 89
imp 108 5185
imp 3614 5186
all 5187
all 5188
spec 144 384 2155
spec 5189 17 5190
spec 5179 5 5191
spec 5170 1 5192
mp 1765 5193 2155
mp 108 5194 2155
mp 5109 5163 5195
intro 5196
intro 5197
gen 5198
gen 5199
gen 5200
gen 5201
mp 2059 5103 5202
intro 5203
= 385 351
imp 5205 89
all 5206
imp 5207 89
+ 356 112
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5208 5214
imp 5215 89
imp 5216 89
imp 345 5217
imp 5218 89
imp 5219 89
imp 263 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
spec 1035 112 2155
imp 414 89
all 5232
spec 1035 17 2155
= 0 127
imp 5235 89
spec 2255 127 2256
spec 97 127 2155
mp 2773 5237 5238
= 0 17
imp 480 2253
spec 189 0 2155
spec 5241 17 5242
= 385 1513
imp 5244 89
all 5245
imp 5246 89
+ 1518 112
= 17 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 5247 5253
imp 5254 89
imp 5255 89
imp 1510 5256
imp 5257 89
imp 5258 89
imp 263 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 480
spec 1726 386 2155
spec 5268 17 5269
mp 1074 5270 2155
mp 723 5243 5271
subst 2640 17 0 2155 2643
mp 5240 5272 5273
intro 5274
= 82 0
= 1 245
refl 127
law 5278
subst 5277 127 0 2155 5279
* 69 0
= 5281 1
* 64 0
mul0 64
law 5284
* 1 0
= 5281 5286
* 1 17
= 70 5288
spec 66 5 2155
spec 5289 1 5290
refl 415
law 5292
subst 5287 59 64 5291 5293
subst 5282 5283 0 5285 5294
subst 5276 0 127 5280 5295
* 69 245
= 1 5297
= 3644 348
imp 5299 89
all 5300
imp 5301 89
= 245 0
imp 5302 5303
+ 348 1
= 5305 309
imp 5306 89
all 5307
imp 5308 89
+ 264 112
= 5310 1039
= 347 1126
imp 5312 89
all 5313
imp 5314 89
+ 1131 127
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
imp 5323 89
imp 1122 5324
imp 5325 89
imp 5326 89
imp 263 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
* 59 338
= 5336 17
imp 5337 89
imp 414 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
imp 5343 89
imp 3686 5344
imp 5345 89
imp 5346 89
imp 5311 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5309 5361
imp 5362 89
imp 5304 5363
imp 5364 89
= 4876 348
= 2524 1513
imp 5367 89
all 5368
imp 5369 89
+ 1518 386
= 17 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 5378 89
imp 1510 5379
imp 5380 89
imp 5381 89
imp 263 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
* 70 245
= 5391 112
imp 5228 5392
imp 1074 5393
imp 5390 5394
imp 5366 5395
imp 5365 5396
= 4224 309
imp 5398 89
all 5399
imp 5400 89
= 386 0
imp 5401 5402
+ 309 1
= 5404 338
imp 5405 89
all 5406
imp 5407 89
+ 1039 112
= 5409 1160
= 347 3661
imp 5411 89
all 5412
imp 5413 89
+ 3666 127
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5422 89
imp 3658 5423
imp 5424 89
imp 5425 89
imp 263 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
* 59 264
= 5435 17
imp 5436 89
imp 414 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 4268 5443
imp 5444 89
imp 5445 89
imp 5410 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5408 5460
imp 5461 89
imp 5403 5462
imp 5463 89
+ 348 245
= 5465 309
= 1101 1478
imp 5467 89
all 5468
imp 5469 89
+ 1483 348
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 1475 5479
imp 5480 89
imp 5481 89
imp 263 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
= 385 312
imp 5491 89
all 5492
imp 5493 89
+ 317 112
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 5502 89
imp 306 5503
imp 5504 89
imp 5505 89
imp 263 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
= 2062 127
imp 5514 5515
imp 1538 5516
imp 5490 5517
imp 5466 5518
imp 5464 5519
all 5520
= 4398 338
imp 5522 89
all 5523
imp 5524 89
= 348 0
imp 5525 5526
+ 338 1
= 5528 264
imp 5529 89
all 5530
imp 5531 89
+ 1160 112
= 5533 1123
= 347 4243
imp 5535 89
all 5536
imp 5537 89
+ 4248 127
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 5546 89
imp 4241 5547
imp 5548 89
imp 5549 89
imp 263 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
* 59 1039
= 5559 17
imp 5560 89
imp 414 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 5566 89
imp 4442 5567
imp 5568 89
imp 5569 89
imp 5534 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5532 5584
imp 5585 89
imp 5527 5586
imp 5587 89
+ 309 386
= 5589 338
= 385 1049
imp 5591 89
all 5592
imp 5593 89
+ 1054 112
= 17 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
imp 5602 89
imp 1046 5603
imp 5604 89
imp 5605 89
imp 263 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 3345
imp 2471 5615
imp 2558 5616
imp 5590 5617
imp 5588 5618
all 5619
all 5620
+ 1476 1
= 5622 264
imp 5623 89
all 5624
imp 5625 89
= 309 0
imp 5626 5627
+ 264 1
= 5629 1039
imp 5630 89
all 5631
imp 5632 89
+ 1123 112
= 5634 1152
v n19
= 169 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 303
all 5641
all 5642
* 4140 5
s 5644
= 308 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 245
= 17 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
imp 5658 89
imp 5643 5659
imp 5660 89
imp 5661 89
imp 263 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
= 347 4417
imp 5671 89
all 5672
imp 5673 89
+ 4422 127
= 17 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5682 89
imp 4415 5683
imp 5684 89
imp 5685 89
imp 263 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
* 59 1160
= 5695 17
imp 5696 89
imp 414 5697
imp 5698 89
imp 5699 89
imp 5694 5700
imp 5701 89
imp 5702 89
imp 5670 5703
imp 5704 89
imp 5705 89
imp 5635 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5633 5720
imp 5721 89
imp 5628 5722
imp 5723 89
imp 414 1190
imp 1188 5725
imp 1151 5726
imp 1114 5727
imp 5724 5728
all 5729
all 5730
all 5731
+ 1161 1
= 5733 1039
imp 5734 89
all 5735
imp 5736 89
imp 5737 1106
+ 1039 1
= 5739 1160
imp 5740 89
all 5741
imp 5742 89
+ 1152 112
= 5744 1115
v n20
= 169 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 303
all 5751
all 5752
* 4341 5
s 5754
= 308 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 245
= 17 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 5768 89
imp 5753 5769
imp 5770 89
imp 5771 89
imp 263 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
= 347 5645
imp 5781 89
all 5782
imp 5783 89
+ 5650 127
= 17 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5784 5790
imp 5791 89
imp 5792 89
imp 5643 5793
imp 5794 89
imp 5795 89
imp 263 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 1194
imp 5805 89
imp 5806 89
imp 5780 5807
imp 5808 89
imp 5809 89
imp 5745 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5743 5824
imp 5825 89
imp 5738 5826
imp 5827 89
imp 5335 1443
imp 3686 5829
imp 5311 5830
imp 5828 5831
all 5832
all 5833
all 5834
all 5835
+ 1124 1
= 5837 386
imp 5838 89
all 5839
imp 5840 89
imp 5841 1106
= 1108 1123
imp 5843 89
all 5844
imp 5845 89
= 1113 3651
v n21
= 169 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 303
all 5853
all 5854
s 5636
* 5856 5
s 5857
= 308 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 245
= 17 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 89
imp 5855 5872
imp 5873 89
imp 5874 89
imp 263 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 1197
imp 5884 89
imp 5885 89
imp 5847 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5846 5900
imp 5901 89
imp 5842 5902
imp 5903 89
= 1037 1160
imp 4268 1444
imp 5905 5906
imp 5904 5907
all 5908
all 5909
all 5910
all 5911
all 5912
spec 1453 386 2155
spec 5913 245 5914
spec 5836 127 5915
spec 5732 112 5916
spec 5621 17 5917
spec 5521 5 5918
spec 5397 1 5919
mp 1218 5920 2155
mp 1038 5921 2155
mp 1074 5922 2155
mp 1098 5923 2155
mp 414 5924 2155
refl 1099
law 5926
subst 5298 1099 17 5925 5927
subst 4657 1099 0 5296 5928
mp 2060 5275 5929
intro 5930
subst 191 0 127 2155 2261
mp 1106 5931 5932
intro 5933
mp 5236 5239 5934
mp 3074 2155 5935
intro 5936
gen 5937
mp 5233 5234 5938
intro 5939
dne 5940
mp 594 2155 5941
intro 5942
gen 5943
mp 5230 5231 5944
intro 5945
dne 5946
mp 723 2155 5947
intro 5948
gen 5949
mp 5230 5231 5950
intro 5951
dne 5952
mp 476 2155 5953
intro 5954
gen 5955
mp 608 2155 5956
intro 5957
dne 5958
intro 5959
intro 5960
gen 5961
gen 5962
gen 5963
mp 2047 5204 5964
intro 5965
= 3102 17
imp 5967 89
all 5968
imp 5969 89
imp 5970 191
= 25 384
imp 5972 89
all 5973
imp 5974 89
= 1037 387
imp 3132 1735
imp 5977 89
imp 5978 89
imp 5976 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5975 5993
imp 5994 89
imp 5971 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
all 6000
imp 2041 6001
all 6002
imp 476 191
imp 4874 89
all 6005
imp 6006 89
= 1037 0
= 308 250
imp 6009 89
all 6010
imp 6011 89
+ 255 245
= 17 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6012 6018
imp 6019 89
imp 6020 89
imp 454 6021
imp 6022 89
imp 6023 89
imp 263 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 1735
imp 6033 89
imp 6034 89
imp 6008 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6007 6049
imp 6050 89
imp 6004 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
all 6056
ind 2041
imp 480 242
imp 216 89
all 6060
imp 6061 89
= 244 0
imp 6032 423
imp 6064 89
imp 6065 89
imp 6063 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6062 6080
imp 6081 89
imp 6059 6082
imp 6083 89
spec 6054 0 2155
imp 480 6084
spec 446 0 2155
spec 6086 1 6087
spec 2255 1 2256
spec 97 1 2155
mp 97 6089 6090
subst 191 0 1 2155 2261
mp 191 2155 6092
intro 6093
mp 2253 6091 6094
mp 480 6088 6095
mp 6084 6085 6096
intro 6097
mp 6056 2155 6098
intro 6099
imp 480 1235
imp 6032 1880
imp 6102 89
imp 6103 89
imp 6063 6104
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
imp 6062 6118
imp 6119 89
imp 6101 6120
imp 6121 89
spec 6054 51 2155
subst 2270 1 0 2155 2275
spec 1316 0 2155
subst 6122 0 1 6124 6125
mp 6122 6123 6126
intro 6127
mp 6056 2155 6128
intro 6129
mp 192 6100 6130
intro 6131
dne 6132
gen 6133
mp 6057 6058 6134
spec 198 1 2155
mp 192 6136 2155
imp 2131 89
all 6138
imp 6139 89
imp 2238 89
all 6141
imp 6142 89
spec 6143 1 2155
= 1644 127
imp 6145 89
all 6146
imp 6147 89
imp 6148 191
= 128 307
imp 6150 89
all 6151
imp 6152 89
= 1467 310
imp 1685 2412
imp 6155 89
imp 6156 89
imp 6154 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6153 6171
imp 6172 89
imp 6149 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
= 308 384
imp 6179 89
all 6180
imp 6181 89
imp 6182 191
= 1912 309
imp 1503 1951
imp 6185 89
imp 6186 89
imp 6184 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 2944 6201
imp 6202 89
imp 6183 6203
imp 6204 89
imp 6205 89
all 6206
imp 3430 89
spec 6208 6 2155
= 3794 245
imp 6210 89
all 6211
imp 6212 89
imp 6213 191
= 2441 387
imp 6215 89
all 6216
imp 6217 89
= 2446 1047
imp 3835 2499
imp 6220 89
imp 6221 89
imp 6219 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6218 6236
imp 6237 89
imp 6214 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6148 216
imp 1538 1692
imp 6245 89
imp 6246 89
imp 1685 6247
imp 6248 89
imp 6249 89
imp 6154 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6153 6264
imp 6265 89
imp 6244 6266
imp 6267 89
spec 6241 8 2155
= 3794 5
imp 6270 89
all 6271
imp 6272 89
= 18 0
imp 6273 6274
= 8 387
imp 6276 89
all 6277
imp 6278 89
= 244 1047
+ 386 245
* 59 6281
= 6282 17
imp 6283 89
imp 414 6284
imp 6285 89
imp 6286 89
imp 376 6287
imp 6288 89
imp 6289 89
imp 3835 6290
imp 6291 89
imp 6292 89
imp 6280 6293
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
imp 6304 89
all 6305
imp 6306 89
imp 6279 6307
imp 6308 89
imp 6275 6309
imp 6310 89
= 1 127
refl 112
law 6313
subst 6312 112 168 2155 6314
= 2524 127
imp 6316 89
all 6317
imp 6318 89
imp 6319 2060
= 128 386
imp 6321 89
all 6322
imp 6323 89
= 1467 338
imp 2558 3049
imp 6326 89
imp 6327 89
imp 6325 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6324 6342
imp 6343 89
imp 6320 6344
imp 6345 89
= 2524 346
imp 6347 89
all 6348
imp 6349 89
imp 6350 191
= 1578 338
imp 2558 1621
imp 6353 89
imp 6354 89
imp 6352 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 3169 6369
imp 6370 89
imp 6351 6371
imp 6372 89
= 3794 346
imp 6374 89
all 6375
imp 6376 89
imp 6377 4874
= 347 387
imp 6379 89
all 6380
imp 6381 89
= 1578 1047
imp 1614 4882
imp 6384 89
imp 6385 89
imp 3835 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6382 6403
imp 6404 89
imp 6378 6405
imp 6406 89
imp 6373 6407
imp 6346 6408
= 1101 245
imp 6410 89
all 6411
imp 6412 89
imp 6413 1461
= 2441 348
imp 6415 89
all 6416
imp 6417 89
= 2446 264
imp 1151 2474
imp 6420 89
imp 6421 89
imp 6419 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6418 6436
imp 6437 89
imp 6414 6438
imp 6439 89
= 1101 307
imp 6441 89
all 6442
imp 6443 89
imp 6444 191
= 308 348
imp 6446 89
all 6447
imp 6448 89
= 4137 264
imp 1151 4302
imp 6451 89
imp 6452 89
imp 6450 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6449 6467
imp 6468 89
imp 6445 6469
imp 6470 89
= 3861 307
imp 6472 89
all 6473
imp 6474 89
imp 6475 216
= 308 349
imp 6477 89
all 6478
imp 6479 89
= 4137 1511
imp 4199 1692
imp 6482 89
imp 6483 89
imp 3907 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
imp 6489 89
all 6490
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
imp 6480 6501
imp 6502 89
imp 6476 6503
imp 6504 89
imp 6471 6505
imp 6440 6506
all 6507
spec 5086 17 5087
spec 6508 5 6509
spec 6409 1 6510
mp 3269 6511 2155
mp 6205 6512 2155
subst 6311 168 112 6315 6513
mp 6268 6269 6514
intro 6515
mp 6243 2155 6516
intro 6517
gen 6518
mp 6207 6209 6519
intro 6520
dne 6521
mp 6178 2155 6522
intro 6523
gen 6524
mp 2196 6144 6525
intro 6526
dne 6527
mp 6140 2155 6528
intro 6529
gen 6530
mp 196 6137 6531
intro 6532
dne 6533
mp 6000 2155 6534
intro 6535
= 3001 5
imp 6537 89
all 6538
imp 6539 89
imp 6540 1235
= 8 168
imp 6542 89
all 6543
imp 6544 89
= 244 307
imp 3046 1880
imp 6547 89
imp 6548 89
imp 6546 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6545 6563
imp 6564 89
imp 6541 6565
imp 6566 89
spec 5998 51 2155
= 3102 5
imp 6569 89
all 6570
imp 6571 89
imp 6572 1235
= 8 384
imp 6574 89
all 6575
imp 6576 89
= 244 387
imp 3132 1880
imp 6579 89
imp 6580 89
imp 6578 6581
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
imp 6577 6595
imp 6596 89
imp 6573 6597
imp 6598 89
spec 1316 6 2155
subst 6599 0 1 6124 6600
mp 6567 6568 6601
intro 6602
mp 6000 2155 6603
intro 6604
mp 192 6536 6605
intro 6606
dne 6607
gen 6608
intro 6609
gen 6610
mp 6003 6135 6611
mp 2042 5966 6612
intro 6613
imp 1765 89
= 112 17
imp 6616 89
= 17 112
imp 6618 89
imp 4657 89
imp 6620 2613
imp 857 6621
spec 210 17 2155
spec 6622 112 6623
imp 2994 89
= 8 245
imp 6626 89
all 6627
imp 6628 89
imp 6625 6629
spec 240 112 2155
spec 6630 17 6631
mp 6615 6632 2155
mp 1770 6624 6633
subst 2640 17 112 2155 2643
mp 6616 2155 6635
intro 6636
mp 6619 6634 6637
imp 1648 6274
imp 1614 6287
imp 6640 89
imp 6641 89
imp 1685 6642
imp 6643 89
imp 6644 89
imp 1650 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 789 6659
imp 6660 89
imp 6639 6661
imp 6662 89
imp 1572 1461
imp 1614 1544
imp 6665 89
imp 6666 89
imp 1503 6667
imp 6668 89
imp 6669 89
imp 1579 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 1577 6684
imp 6685 89
imp 6664 6686
imp 6687 89
imp 1460 2060
imp 1503 3049
imp 6690 89
imp 6691 89
imp 1468 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 1466 6706
imp 6707 89
imp 6689 6708
imp 6709 89
+ 346 5
= 6711 245
imp 4812 3341
imp 2558 3352
imp 6714 89
imp 6715 89
imp 4818 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 4817 6730
imp 6731 89
imp 6713 6732
imp 6733 89
= 113 0
imp 4604 6735
+ 348 127
* 59 6737
= 6738 17
imp 6739 89
imp 414 6740
imp 6741 89
imp 6742 89
imp 4199 6743
imp 6744 89
imp 6745 89
imp 3835 6746
imp 6747 89
imp 6748 89
imp 4610 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 4609 6763
imp 6764 89
imp 6736 6765
imp 6766 89
imp 4873 6767
imp 6734 6768
imp 6712 6769
+ 307 17
= 6771 386
imp 6772 4988
all 6773
= 5171 348
imp 5302 1461
imp 5335 1544
imp 6777 89
imp 6778 89
imp 3686 6779
imp 6780 89
imp 6781 89
imp 5311 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 5309 6796
imp 6797 89
imp 6776 6798
imp 6799 89
= 3644 349
imp 6801 89
all 6802
imp 6803 89
imp 6804 191
= 1101 309
imp 6806 89
all 6807
imp 6808 89
+ 1511 112
= 6810 1039
= 347 3882
imp 6812 89
all 6813
imp 6814 89
+ 3887 127
= 17 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6815 6821
imp 6822 89
imp 6823 89
imp 3879 6824
imp 6825 89
imp 6826 89
imp 263 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 1618
imp 6836 89
imp 6837 89
imp 3686 6838
imp 6839 89
imp 6840 89
imp 6811 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6809 6855
imp 6856 89
imp 6805 6857
imp 6858 89
= 3989 349
imp 6860 89
all 6861
imp 6862 89
imp 6863 216
= 1101 310
imp 6865 89
all 6866
imp 6867 89
= 6810 1476
imp 6835 1692
imp 6870 89
imp 6871 89
imp 4035 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6868 6889
imp 6890 89
imp 6864 6891
imp 6892 89
imp 6859 6893
imp 6800 6894
imp 6775 6895
all 6896
all 6897
= 1455 309
= 4224 127
imp 6900 89
all 6901
imp 6902 89
imp 6903 1461
= 128 338
imp 6905 89
all 6906
imp 6907 89
= 1467 1160
imp 4268 1547
imp 6910 89
imp 6911 89
imp 6909 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6908 6926
imp 6927 89
imp 6904 6928
imp 6929 89
= 4224 346
imp 6931 89
all 6932
imp 6933 89
imp 6934 191
= 347 338
imp 6936 89
all 6937
imp 6938 89
= 1578 1160
imp 4268 1621
imp 6941 89
imp 6942 89
imp 6940 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6939 6957
imp 6958 89
imp 6935 6959
imp 6960 89
= 4127 346
imp 6962 89
all 6963
imp 6964 89
imp 6965 216
= 347 1047
imp 6967 89
all 6968
imp 6969 89
= 1578 1161
imp 4175 1695
imp 6972 89
imp 6973 89
imp 6971 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6970 6988
imp 6989 89
imp 6966 6990
imp 6991 89
imp 6961 6992
imp 6930 6993
imp 6899 6994
all 6995
all 6996
all 6997
spec 1723 127 2155
spec 6998 112 6999
spec 6898 1 7000
spec 6774 17 7001
spec 6770 5 7002
mp 1908 7003 2155
mp 6710 7004 2155
mp 6688 7005 2155
mp 6663 2155 7006
intro 7007
gen 7008
mp 1910 6638 7009
intro 7010
dne 7011
mp 2031 2155 7012
intro 7013
imp 1648 191
imp 1685 1621
imp 7016 89
imp 7017 89
imp 1650 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 789 7032
imp 7033 89
imp 7015 7034
imp 7035 89
= 1 18
= 13 51
= 1 17
imp 2325 1461
imp 1074 1823
imp 7041 89
imp 7042 89
imp 2331 7043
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
imp 7054 89
all 7055
imp 7056 89
imp 2330 7057
imp 7058 89
imp 7040 7059
imp 7060 89
imp 2381 2060
imp 1796 3049
imp 7063 89
imp 7064 89
imp 2387 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 2386 7079
imp 7080 89
imp 7062 7081
imp 7082 89
imp 2433 2156
imp 7083 7084
spec 2523 5 2607
spec 7085 51 7086
= 7 127
imp 7088 89
all 7089
imp 7090 89
imp 7091 2060
= 1467 127
imp 1262 3049
imp 7094 89
imp 7095 89
imp 7093 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 857 7110
imp 7111 89
imp 7092 7112
imp 7113 89
subst 7114 112 17 2155 2155
mp 7061 7087 7115
mp 2355 7116 2647
refl 5
law 7118
subst 7039 5 51 7117 7119
= 467 51
imp 1642 191
imp 1572 7122
imp 3428 191
imp 3401 7124
all 7125
spec 1760 112 2155
spec 7126 168 7127
spec 7123 1 7128
= 7 346
imp 7130 89
all 7131
imp 7132 89
subst 6312 112 17 2155 6314
spec 92 168 2155
subst 7133 17 112 7134 7135
mp 1906 7129 7136
mp 1972 7137 2155
subst 2270 1 0 7138 2275
add0 51
law 7140
subst 7121 0 1 7139 7141
subst 7038 51 5 7120 7142
refl 8
law 7144
subst 7037 8 51 7143 7145
imp 7133 1235
= 1578 127
imp 1614 1292
imp 7149 89
imp 7150 89
imp 1262 7151
imp 7152 89
imp 7153 89
imp 7148 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 2613 7168
imp 7169 89
imp 7147 7170
imp 7171 89
= 384 193
refl 168
law 7174
subst 7173 17 112 7134 7175
spec 1901 168 2155
subst 7172 168 384 7176 7177
subst 7036 51 8 7146 7178
mp 2031 2155 7179
intro 7180
mp 6617 7014 7181
intro 7182
dne 7183
mp 2031 2155 7184
intro 7185
= 13 0
imp 1460 191
imp 1503 2412
imp 7189 89
imp 7190 89
imp 1468 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 1466 7205
imp 7206 89
imp 7188 7207
imp 7208 89
imp 7209 191
imp 1460 7210
spec 7126 17 7127
spec 7211 5 7212
mp 1765 7213 2155
mp 1844 7214 2155
subst 7039 5 0 7215 7119
= 2 0
imp 857 2994
imp 1460 7218
spec 3497 17 3499
spec 7219 168 7220
mp 1765 7221 2155
spec 102 17 2155
mp 2861 7222 7223
mp 1906 7129 7224
mp 1972 7225 2155
subst 2270 1 0 7226 2275
add0 0
law 7228
subst 7217 0 1 7227 7229
subst 7187 0 5 7216 7230
subst 7037 8 0 7231 7145
= 1644 5
imp 7233 89
all 7234
imp 7235 89
imp 7236 242
= 8 307
imp 7238 89
all 7239
imp 7240 89
= 244 310
imp 1685 423
imp 7243 89
imp 7244 89
imp 7242 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7241 7259
imp 7260 89
imp 7237 7261
imp 7262 89
imp 7236 7263
spec 446 384 2155
spec 7264 168 7265
= 1644 6
imp 7267 89
all 7268
imp 7269 89
imp 2994 7270
spec 175 384 2155
spec 7271 17 7272
mp 1765 7273 2155
mp 1977 7266 7274
subst 7036 0 8 7232 7275
mp 2031 2155 7276
intro 7277
mp 6615 7186 7278
intro 7279
dne 7280
intro 7281
intro 7282
gen 7283
gen 7284
gen 7285
gen 7286
mp 2037 6614 7287
intro 7288
spec 1035 1 2155
= 169 17
imp 7291 89
all 7292
imp 7293 89
imp 7294 1235
= 25 17
imp 7296 89
all 7297
imp 7298 89
= 1037 245
imp 1098 1292
imp 7301 89
imp 7302 89
imp 337 7303
imp 7304 89
imp 7305 89
imp 7300 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7299 7320
imp 7321 89
imp 7295 7322
imp 7323 89
* 52 51
= 7325 1
+ 5 0
= 7327 5
+ 17 0
= 7329 17
= 1287 5
imp 7331 2355
imp 1341 7332
imp 1437 7333
imp 1437 7334
imp 7330 7335
= 3518 112
= 308 389
imp 7338 89
all 7339
imp 7340 89
+ 394 245
= 17 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
imp 7349 89
imp 383 7350
imp 7351 89
imp 7352 89
imp 263 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
= 347 389
imp 7362 89
all 7363
imp 7364 89
+ 394 127
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
imp 7373 89
imp 383 7374
imp 7375 89
imp 7376 89
imp 263 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 2381 1235
imp 1538 1292
imp 7387 89
imp 7388 89
imp 1796 7389
imp 7390 89
imp 7391 89
imp 2387 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 2386 7406
imp 7407 89
imp 7386 7408
imp 7409 89
imp 1288 7410
imp 1341 7411
imp 7385 7412
imp 7361 7413
imp 7337 7414
all 7415
= 3520 127
imp 2439 1235
imp 2471 1292
imp 7419 89
imp 7420 89
imp 1503 7421
imp 7422 89
imp 7423 89
imp 2447 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 2445 7438
imp 7439 89
imp 7418 7440
imp 7441 89
imp 1288 7442
imp 1341 7443
imp 376 7444
imp 1262 7445
imp 7417 7446
all 7447
all 7448
= 2524 386
imp 7450 89
all 7451
imp 7452 89
imp 7453 1235
= 1108 386
imp 7455 89
all 7456
imp 7457 89
= 1113 338
imp 1188 1292
imp 7460 89
imp 7461 89
imp 2558 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7458 7479
imp 7480 89
imp 7454 7481
imp 7482 89
imp 1288 7483
imp 414 7484
imp 1098 7485
imp 337 7486
imp 7300 7487
all 7488
all 7489
all 7490
= 1101 348
imp 7492 89
all 7493
imp 7494 89
imp 7495 1106
= 5305 348
imp 7497 89
all 7498
imp 7499 89
= 5310 264
imp 5335 1194
imp 7502 89
imp 7503 89
imp 1151 7504
imp 7505 89
imp 7506 89
imp 7501 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7500 7521
imp 7522 89
imp 7496 7523
imp 7524 89
imp 1100 7525
imp 414 7526
imp 1820 7527
imp 1074 7528
imp 2331 7529
all 7530
all 7531
all 7532
all 7533
= 3644 386
imp 7535 89
all 7536
imp 7537 89
imp 7538 1106
= 1108 309
imp 7540 89
all 7541
imp 7542 89
= 1113 1039
imp 3686 1197
imp 7545 89
imp 7546 89
imp 7544 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7543 7561
imp 7562 89
imp 7539 7563
imp 7564 89
imp 1100 7565
imp 414 7566
imp 1098 7567
imp 1796 7568
imp 2173 7569
all 7570
all 7571
all 7572
all 7573
all 7574
spec 1229 5 2155
spec 7575 5 7576
spec 7534 51 7577
spec 7491 0 7578
spec 7449 1 7579
spec 7416 1 7580
spec 7336 51 7581
add0 5
law 7583
mp 7328 7582 7584
mp 991 7585 2155
mp 991 7586 2155
mp 466 7587 2155
* 5 51
* 7589 51
= 7590 1
spec 53 1 2155
= 7590 52
refl 7325
law 7594
subst 7593 52 1 7592 7595
subst 7591 52 1 7592 7596
mp 7326 7588 7597
mp 7324 2155 7598
intro 7599
gen 7600
mp 1034 7290 7601
intro 7602
dne 7603
gen 7604
mp 1902 7289 7605
intro 7606
imp 5514 89
all 7608
spec 1035 127 2155
= 127 112
= 245 127
= 69 193
imp 7613 89
all 7614
= 59 0
imp 7616 89
spec 198 59 2155
= 0 59
spec 5241 59 5242
= 467 148
imp 7621 89
all 7622
imp 7623 89
imp 480 7624
imp 723 7625
spec 487 5 2155
spec 7626 1 7627
spec 5268 5 5269
mp 1820 7629 2155
mp 476 7628 7630
imp 5228 480
spec 1726 112 2155
spec 7632 1 7633
mp 414 7634 2155
mp 480 7631 7635
mp 484 7620 7636
= 1 69
refl 59
law 7639
subst 7638 59 0 2155 7640
mp 7619 7637 7641
intro 7642
mp 7617 7618 7643
= 386 245
* 386 193
* 245 193
= 7646 7647
* 348 193
= 7649 7646
= 348 386
imp 7650 7651
* 309 193
= 7653 221
= 309 5
imp 7654 7655
all 7656
spec 229 386 2155
spec 7657 245 7658
spec 7652 1 7659
* 348 1
* 386 1
= 7661 7662
* 348 583
= 7664 1
* 69 386
* 245 69
* 583 348
= 7668 1
= 127 1
* 583 386
= 7671 1
* 17 245
* 5 7673
* 386 583
= 1 7675
= 7675 1
* 5 17
* 245 7678
* 17 112
* 386 7680
= 7681 1
* 245 17
* 5 7683
* 386 112
* 17 7685
= 7686 70
* 1 386
= 7662 7688
spec 66 245 2155
spec 7689 17 7690
refl 7684
law 7692
subst 7687 7683 7673 7691 7693
* 5 245
* 7695 17
* 17 386
* 7697 1
* 17 7662
= 7698 7699
* 148 1
* 112 59
= 7701 7702
all 7703
spec 86 5 2155
spec 7704 245 7705
spec 7700 17 7706
* 245 5
* 7708 17
* 386 17
* 7710 112
* 1 112
= 7711 7712
spec 7689 5 7690
refl 7709
law 7715
subst 7713 7708 7695 7714 7716
= 1 7711
* 7710 1
* 386 70
= 7719 7720
* 348 5
* 7722 1
* 348 59
= 7723 7724
all 7725
spec 86 245 2155
spec 7726 5 7727
spec 7721 17 7728
subst 7718 7709 7679 7729 7716
subst 7682 7709 7696 7717 7730
subst 7682 7696 7684 7707 7731
subst 7682 7684 7674 7694 7732
= 7675 7662
= 489 7712
spec 66 17 2155
spec 7735 5 7736
refl 7667
law 7738
subst 7734 69 7678 7737 7739
subst 7677 7679 7674 7733 7740
subst 7676 7667 7674 7741 7739
* 7678 245
* 7680 1
* 17 489
= 7744 7745
spec 7704 17 7705
spec 7746 245 7747
= 7671 7688
refl 5297
law 7750
subst 7749 69 7678 7737 7751
subst 7672 7743 7674 7748 7752
subst 7672 7674 7667 7742 7753
= 1 7671
= 2524 1478
imp 7756 89
all 7757
imp 7758 89
+ 1483 386
= 17 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7759 7765
imp 7766 89
imp 7767 89
imp 1475 7768
imp 7769 89
imp 7770 89
imp 263 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
= 6737 309
imp 5401 5303
imp 5434 5341
imp 7782 89
imp 7783 89
imp 4268 7784
imp 7785 89
imp 7786 89
imp 5410 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 5408 7801
imp 7802 89
imp 7781 7803
imp 7804 89
imp 5525 5402
imp 5558 5440
imp 7807 89
imp 7808 89
imp 4442 7809
imp 7810 89
imp 7811 89
imp 5534 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 5532 7826
imp 7827 89
imp 7806 7828
imp 7829 89
+ 309 245
= 7831 338
= 1101 1163
imp 7833 89
all 7834
imp 7835 89
+ 1168 348
= 17 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7836 7842
imp 7843 89
imp 7844 89
imp 1159 7845
imp 7846 89
imp 7847 89
imp 263 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
* 489 386
= 7857 127
imp 5514 7858
imp 7779 7859
imp 7856 7860
imp 7832 7861
imp 7830 7862
imp 5626 5526
imp 5694 5564
imp 7865 89
imp 7866 89
imp 5670 7867
imp 7868 89
imp 7869 89
imp 5635 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 5633 7884
imp 7885 89
imp 7864 7886
imp 7887 89
+ 338 386
= 7889 264
= 3644 1126
imp 7891 89
all 7892
imp 7893 89
+ 1131 309
= 17 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
imp 7902 89
imp 1122 7903
imp 7904 89
imp 7905 89
imp 263 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
= 3344 245
imp 5614 7915
imp 1188 7916
imp 7914 7917
imp 7890 7918
imp 7888 7919
all 7920
imp 5737 5627
imp 5804 5700
imp 7923 89
imp 7924 89
imp 5780 7925
imp 7926 89
imp 7927 89
imp 5745 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 5743 7942
imp 7943 89
imp 7922 7944
imp 7945 89
+ 264 348
= 7947 1039
imp 5267 1190
imp 5335 7949
imp 3686 7950
imp 7948 7951
imp 7946 7952
all 7953
all 7954
= 5837 1160
imp 7956 89
all 7957
imp 7958 89
= 338 0
imp 7959 7960
+ 1160 1
= 7962 1123
imp 7963 89
all 7964
imp 7965 89
+ 1115 112
= 7967 3651
= 347 5755
imp 7969 89
all 7970
imp 7971 89
+ 5760 127
= 17 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7972 7978
imp 7979 89
imp 7980 89
imp 5753 7981
imp 7982 89
imp 7983 89
imp 263 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
* 59 1123
= 7993 17
imp 7994 89
imp 414 7995
imp 7996 89
imp 7997 89
imp 7992 7998
imp 7999 89
imp 8000 89
imp 5883 8001
imp 8002 89
imp 8003 89
imp 7968 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 7966 8018
imp 8019 89
imp 7961 8020
imp 8021 89
imp 414 5337
imp 5434 8023
imp 4268 8024
imp 5410 8025
imp 8022 8026
all 8027
all 8028
all 8029
+ 3659 1
= 8031 1123
imp 8032 89
all 8033
imp 8034 89
imp 8035 1106
+ 1123 1
= 8037 1152
imp 8038 89
all 8039
imp 8040 89
+ 3651 112
= 8042 4139
v n22
= 169 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 303
all 8049
all 8050
s 5746
* 8052 5
s 8053
= 308 8054
imp 8055 89
all 8056
imp 8057 89
* 1 8054
+ 8059 245
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8058 8065
imp 8066 89
imp 8067 89
imp 8051 8068
imp 8069 89
imp 8070 89
imp 263 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
= 347 5858
imp 8080 89
all 8081
imp 8082 89
+ 5863 127
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
imp 5855 8092
imp 8093 89
imp 8094 89
imp 263 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 1194
imp 8104 89
imp 8105 89
imp 8079 8106
imp 8107 89
imp 8108 89
imp 8043 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8041 8123
imp 8124 89
imp 8036 8125
imp 8126 89
imp 5558 1443
imp 4442 8128
imp 5534 8129
imp 8127 8130
all 8131
all 8132
all 8133
all 8134
+ 3872 1
= 8136 386
imp 8137 89
all 8138
imp 8139 89
imp 8140 1106
= 1108 1115
imp 8142 89
all 8143
imp 8144 89
= 1113 4340
v n23
= 169 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 303
all 8152
all 8153
s 5848
* 8155 5
s 8156
= 308 8157
imp 8158 89
all 8159
imp 8160 89
* 1 8157
+ 8162 245
= 17 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8161 8168
imp 8169 89
imp 8170 89
imp 8154 8171
imp 8172 89
imp 8173 89
imp 263 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 1197
imp 8183 89
imp 8184 89
imp 8146 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8145 8199
imp 8200 89
imp 8141 8201
imp 8202 89
= 1037 1152
imp 5670 1444
imp 8204 8205
imp 8203 8206
all 8207
all 8208
all 8209
all 8210
all 8211
spec 1453 309 2155
spec 8212 348 8213
spec 8135 245 8214
spec 8030 127 8215
spec 7955 112 8216
spec 7921 17 8217
spec 7863 5 8218
mp 7805 8219 2155
mp 7780 8220 2155
mp 7779 8221 2155
mp 1796 8222 2155
mp 376 8223 2155
subst 7755 5297 112 8224 7751
subst 7670 5297 7667 7754 8225
* 489 348
= 8227 127
imp 5514 8228
imp 7779 8229
imp 7856 8230
imp 7832 8231
imp 5588 8232
= 1189 245
imp 5614 8234
imp 1188 8235
imp 7914 8236
imp 7890 8237
imp 5724 8238
all 8239
imp 5737 7960
imp 5804 7998
imp 8242 89
imp 8243 89
imp 5780 8244
imp 8245 89
imp 8246 89
imp 5745 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 5743 8261
imp 8262 89
imp 8241 8263
imp 8264 89
imp 5267 5337
imp 5335 8266
imp 3686 8267
imp 7948 8268
imp 8265 8269
all 8270
all 8271
= 264 0
imp 7959 8273
* 59 1152
= 8275 17
imp 8276 89
imp 414 8277
imp 8278 89
imp 8279 89
imp 7992 8280
imp 8281 89
imp 8282 89
imp 5883 8283
imp 8284 89
imp 8285 89
imp 7968 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 7966 8300
imp 8301 89
imp 8274 8302
imp 8303 89
imp 414 5436
imp 5434 8305
imp 4268 8306
imp 5410 8307
imp 8304 8308
all 8309
all 8310
all 8311
spec 8135 386 8214
spec 8312 127 8313
spec 8272 112 8314
spec 8240 17 8315
spec 8233 5 8316
mp 5464 8317 2155
mp 7780 8318 2155
mp 7779 8319 2155
mp 1796 8320 2155
mp 376 8321 2155
subst 7669 112 7667 8226 8322
* 5 7697
= 1 7668
* 7678 386
spec 7746 386 7747
* 1 348
= 7668 8328
refl 7666
law 8330
subst 8329 69 7678 7737 8331
subst 7669 8326 8324 8327 8332
subst 8325 7666 8324 8333 8331
* 386 7678
* 348 7680
= 8336 1
* 5 7710
* 348 112
* 17 8339
= 8340 70
= 7661 8328
spec 66 386 2155
spec 8342 17 8343
refl 8338
law 8345
subst 8341 7710 7697 8344 8346
* 5 386
* 8348 17
* 17 348
* 8350 1
* 17 7661
= 8351 8352
spec 7704 386 7705
spec 8353 17 8354
* 386 5
* 8356 17
* 348 17
* 8358 112
= 8359 7712
spec 8342 5 8343
refl 8357
law 8362
subst 8360 8356 8348 8361 8363
= 1 8359
* 8358 1
* 348 70
= 8366 8367
* 309 5
* 8369 1
* 309 59
= 8370 8371
all 8372
spec 86 386 2155
spec 8373 5 8374
spec 8368 17 8375
subst 8365 8357 8335 8376 8363
subst 8337 8357 8349 8364 8377
subst 8337 8349 8338 8355 8378
subst 8337 8338 8324 8347 8379
= 7664 7661
* 386 69
refl 8382
law 8383
subst 8381 69 7678 7737 8384
subst 7665 8335 8324 8380 8385
subst 7665 8324 7666 8334 8386
subst 7665 7666 7667 8323 8387
subst 7663 69 193 2155 8388
mp 7648 7660 8389
mp 7645 2155 8390
intro 8391
gen 8392
mp 7615 7644 8393
intro 8394
dne 8395
mp 7612 2155 8396
intro 8397
gen 8398
mp 5233 5234 8399
intro 8400
dne 8401
mp 7611 2155 8402
intro 8403
gen 8404
mp 7609 7610 8405
intro 8406
dne 8407
mp 6616 2155 8408
intro 8409
gen 8410
mp 7609 7610 8411
intro 8412
dne 8413
mp 37 2155 8414
intro 8415
gen 8416
mp 1769 6633 8417
intro 8418
dne 8419
mp 104 2155 8420
intro 8421
spec 7211 1 7212
mp 1765 8423 2155
mp 1869 8424 2155
subst 2270 1 0 8425 2275
subst 2156 0 1 8426 7215
mp 104 2155 8427
intro 8428
mp 6615 8422 8429
intro 8430
dne 8431
intro 8432
intro 8433
gen 8434
gen 8435
gen 8436
gen 8437
mp 1875 7607 8438
intro 8439
mp 1732 2155 2155
intro 8441
intro 8442
mp 1755 2155 8443
intro 8444
dne 8445
mp 1731 8446 2155
intro 8447
intro 8448
gen 8449
gen 8450
gen 8451
mp 1761 8440 8452
intro 8453
imp 1368 480
all 8455
imp 1726 8456
all 8457
imp 1341 480
all 8459
ind 1726
spec 1343 1 2155
mp 1341 8462 2155
subst 2270 1 51 8463 2275
spec 471 0 2155
subst 480 51 1 8464 8465
intro 8466
gen 8467
mp 8460 8461 8468
= 169 349
imp 8470 89
all 8471
imp 8472 89
imp 8473 303
all 8474
all 8475
* 1643 5
s 8477
= 385 8478
imp 8479 89
all 8480
imp 8481 89
* 1 8478
+ 8483 112
= 17 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8482 8489
imp 8490 89
imp 8491 89
imp 8476 8492
imp 8493 89
imp 8494 89
imp 263 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
= 5 538
imp 8504 89
imp 414 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8503 8510
spec 1412 5 2155
spec 8511 1 8512
mp 1368 8513 2155
subst 7039 5 1403 2155 7119
= 467 384
imp 8516 89
all 8517
imp 8518 89
= 467 346
imp 8520 89
all 8521
imp 8522 89
= 467 790
imp 8524 89
all 8525
imp 8526 89
imp 480 8527
imp 8523 8528
spec 487 168 2155
spec 8529 1 8530
spec 471 17 2155
mp 8519 8531 8532
imp 414 480
spec 8534 1 2155
mp 1402 8535 2155
mp 480 8533 8536
subst 480 1403 5 8515 8537
intro 8538
mp 1404 2155 2155
intro 8540
intro 8541
mp 1406 2155 8542
intro 8543
dne 8544
mp 1404 8539 8545
intro 8546
mp 1402 2155 2155
intro 8548
intro 8549
mp 1406 2155 8550
intro 8551
dne 8552
mp 1402 8547 8553
intro 8554
mp 1407 8555 2155
mp 476 2155 8556
intro 8557
gen 8558
mp 1409 8514 8559
intro 8560
dne 8561
intro 8562
gen 8563
intro 8564
gen 8565
mp 8458 8469 8566
mp 1727 8454 8567
intro 8568
imp 4604 6274
imp 4199 6287
imp 8571 89
imp 8572 89
imp 3835 8573
imp 8574 89
imp 8575 89
imp 4610 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 4609 8590
imp 8591 89
imp 8570 8592
imp 8593 89
+ 112 17
= 8595 0
imp 4663 8596
+ 348 386
* 59 8598
= 8599 17
imp 8600 89
imp 414 8601
imp 8602 89
imp 8603 89
imp 4694 8604
imp 8605 89
imp 8606 89
imp 3907 8607
imp 8608 89
imp 8609 89
imp 4670 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 4668 8624
imp 8625 89
imp 8597 8626
imp 8627 89
imp 6863 6063
+ 309 348
* 59 8630
= 8631 17
imp 8632 89
imp 414 8633
imp 8634 89
imp 8635 89
imp 6835 8636
imp 8637 89
imp 8638 89
imp 4035 8639
imp 8640 89
imp 8641 89
imp 6869 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 6868 8656
imp 8657 89
imp 8629 8658
imp 8659 89
* 307 1
* 388 8661
* 8662 244
* 349 17
= 8663 8664
* 310 112
s 8666
+ 8667 1
= 8668 3021
imp 8669 89
all 8670
imp 8671 89
+ 3026 8666
= 17 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8672 8678
imp 8679 89
imp 8680 89
imp 3018 8681
imp 8682 89
imp 8683 89
imp 263 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
* 1047 127
s 8693
+ 8694 1
= 8695 1923
imp 8696 89
all 8697
imp 8698 89
+ 1928 8693
= 17 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
imp 8707 89
imp 1920 8708
imp 8709 89
imp 8710 89
imp 263 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
* 1511 245
s 8720
+ 8721 1
= 8722 1589
imp 8723 89
all 8724
imp 8725 89
+ 1594 8720
= 17 8727
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 8726 8732
imp 8733 89
imp 8734 89
imp 1586 8735
imp 8736 89
imp 8737 89
imp 263 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
+ 387 307
= 8747 349
+ 349 387
= 8749 310
* 1476 386
s 8751
+ 8752 1
= 8753 1660
imp 8754 89
all 8755
imp 8756 89
+ 1665 8751
= 17 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8757 8763
imp 8764 89
imp 8765 89
imp 1657 8766
imp 8767 89
imp 8768 89
imp 263 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
= 385 1923
imp 8778 89
all 8779
imp 8780 89
+ 1928 112
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
imp 8789 89
imp 1920 8790
imp 8791 89
imp 8792 89
imp 263 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
* 8664 1
* 8802 1686
= 8803 8666
= 4127 310
imp 8805 89
all 8806
imp 8807 89
= 1686 0
imp 8808 8809
= 3644 1047
imp 8811 89
all 8812
imp 8813 89
+ 1476 112
= 8815 1161
= 347 4010
imp 8817 89
all 8818
imp 8819 89
+ 4015 127
= 17 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8820 8826
imp 8827 89
imp 8828 89
imp 4007 8829
imp 8830 89
imp 8831 89
imp 263 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
+ 338 309
* 59 8841
= 8842 17
imp 8843 89
imp 414 8844
imp 8845 89
imp 8846 89
imp 8840 8847
imp 8848 89
imp 8849 89
imp 4175 8850
imp 8851 89
imp 8852 89
imp 8816 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8814 8867
imp 8868 89
imp 8810 8869
imp 8870 89
imp 8804 8871
imp 8801 8872
imp 8746 8873
imp 8777 8874
imp 8750 8875
+ 310 349
= 8877 1047
* 1161 348
s 8879
+ 8880 1
= 8881 3810
imp 8882 89
all 8883
imp 8884 89
+ 3815 8879
= 17 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 8885 8891
imp 8892 89
imp 8893 89
imp 3807 8894
imp 8895 89
imp 8896 89
imp 263 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
= 385 1589
imp 8906 89
all 8907
imp 8908 89
+ 1594 112
= 17 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8909 8915
imp 8916 89
imp 8917 89
imp 1586 8918
imp 8919 89
imp 8920 89
imp 263 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
= 6282 8693
= 4329 1047
imp 8931 89
all 8932
imp 8933 89
= 6281 0
imp 8934 8935
= 4224 1511
imp 8937 89
all 8938
imp 8939 89
+ 1161 112
= 8941 1124
= 347 4150
imp 8943 89
all 8944
imp 8945 89
+ 4155 127
= 17 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8946 8952
imp 8953 89
imp 8954 89
imp 4147 8955
imp 8956 89
imp 8957 89
imp 263 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
+ 264 338
* 59 8967
= 8968 17
imp 8969 89
imp 414 8970
imp 8971 89
imp 8972 89
imp 8966 8973
imp 8974 89
imp 8975 89
imp 4376 8976
imp 8977 89
imp 8978 89
imp 8942 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8940 8993
imp 8994 89
imp 8936 8995
imp 8996 89
imp 8930 8997
imp 8929 8998
imp 4199 8999
imp 8905 9000
imp 8878 9001
all 9002
+ 1047 310
= 9004 1511
= 385 1660
imp 9006 89
all 9007
imp 9008 89
+ 1665 112
= 17 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
imp 9017 89
imp 1657 9018
imp 9019 89
imp 9020 89
imp 263 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
+ 1658 1
= 9030 1511
imp 9031 89
all 9032
imp 9033 89
= 8598 0
imp 9034 9035
= 4398 1476
imp 9037 89
all 9038
imp 9039 89
+ 1124 112
= 9041 3659
= 169 5856
imp 9043 89
all 9044
imp 9045 89
imp 9046 303
all 9047
all 9048
s 4140
* 9050 5
s 9051
= 308 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 245
= 17 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
imp 9065 89
imp 9049 9066
imp 9067 89
imp 9068 89
imp 263 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
= 347 4351
imp 9078 89
all 9079
imp 9080 89
+ 4356 127
= 17 9082
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9081 9087
imp 9088 89
imp 9089 89
imp 4348 9090
imp 9091 89
imp 9092 89
imp 263 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
+ 1039 264
* 59 9102
= 9103 17
imp 9104 89
imp 414 9105
imp 9106 89
imp 9107 89
imp 9101 9108
imp 9109 89
imp 9110 89
imp 9077 9111
imp 9112 89
imp 9113 89
imp 9042 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9040 9128
imp 9129 89
imp 9036 9130
imp 9131 89
imp 8600 9132
imp 9029 9133
imp 4694 9134
imp 3907 9135
imp 9005 9136
all 9137
all 9138
+ 3808 1
= 9140 1476
imp 9141 89
all 9142
imp 9143 89
= 8630 0
imp 9144 9145
= 5622 1161
imp 9147 89
all 9148
imp 9149 89
+ 3659 112
= 9151 3872
= 169 8052
imp 9153 89
all 9154
imp 9155 89
imp 9156 303
all 9157
all 9158
s 4341
* 9160 5
s 9161
= 308 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 245
= 17 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
imp 9175 89
imp 9159 9176
imp 9177 89
imp 9178 89
imp 263 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
= 347 9052
imp 9188 89
all 9189
imp 9190 89
+ 9057 127
= 17 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9191 9197
imp 9198 89
imp 9199 89
imp 9049 9200
imp 9201 89
imp 9202 89
imp 263 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
+ 1160 1039
* 59 9212
= 9213 17
imp 9214 89
imp 414 9215
imp 9216 89
imp 9217 89
imp 9211 9218
imp 9219 89
imp 9220 89
imp 9187 9221
imp 9222 89
imp 9223 89
imp 9152 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9150 9238
imp 9239 89
imp 9146 9240
imp 9241 89
imp 8632 9242
imp 414 9243
imp 6835 9244
imp 4035 9245
imp 6869 9246
all 9247
all 9248
all 9249
+ 3880 1
= 9251 1161
imp 9252 89
all 9253
imp 9254 89
imp 9255 1106
= 5733 1124
imp 9257 89
all 9258
imp 9259 89
+ 3872 112
= 9261 4000
= 169 8155
imp 9263 89
all 9264
imp 9265 89
imp 9266 303
all 9267
all 9268
s 5856
* 9270 5
s 9271
= 308 9272
imp 9273 89
all 9274
imp 9275 89
* 1 9272
+ 9277 245
= 17 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9276 9283
imp 9284 89
imp 9285 89
imp 9269 9286
imp 9287 89
imp 9288 89
imp 263 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
= 347 9162
imp 9298 89
all 9299
imp 9300 89
+ 9167 127
= 17 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9301 9307
imp 9308 89
imp 9309 89
imp 9159 9310
imp 9311 89
imp 9312 89
imp 263 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 1194
imp 9322 89
imp 9323 89
imp 9297 9324
imp 9325 89
imp 9326 89
imp 9262 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9260 9341
imp 9342 89
imp 9256 9343
imp 9344 89
imp 1100 9345
imp 414 9346
imp 8840 9347
imp 4175 9348
imp 8816 9349
all 9350
all 9351
all 9352
all 9353
= 1037 1124
+ 4008 1
= 9356 386
imp 9357 89
all 9358
imp 9359 89
imp 9360 1106
= 1108 3659
imp 9362 89
all 9363
imp 9364 89
= 1113 4140
s 8044
= 169 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 303
all 9372
all 9373
s 8052
* 9375 5
s 9376
= 308 9377
imp 9378 89
all 9379
imp 9380 89
* 1 9377
+ 9382 245
= 17 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9381 9388
imp 9389 89
imp 9390 89
imp 9374 9391
imp 9392 89
imp 9393 89
imp 263 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 1197
imp 9403 89
imp 9404 89
imp 9366 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9365 9419
imp 9420 89
imp 9361 9421
imp 9422 89
imp 1100 9423
imp 414 9424
imp 1098 9425
imp 4376 9426
imp 9355 9427
all 9428
all 9429
all 9430
all 9431
all 9432
spec 1229 349 2155
spec 9433 387 9434
spec 9354 244 9435
spec 9250 307 9436
spec 9139 8664 9437
spec 9003 388 9438
spec 8876 8661 9439
= 8749 1
+ 387 245
s 9442
+ 349 386
s 9444
= 9445 193
refl 9443
law 9447
subst 9446 9442 348 2155 9448
+ 245 386
+ 51 9450
+ 51 9451
= 1 9445
= 9445 1
+ 9451 51
+ 386 348
+ 51 9456
+ 9457 51
= 9458 1
+ 9450 51
+ 51 9460
+ 9456 51
+ 51 9462
= 9463 467
= 9462 1
+ 51 386
+ 245 9466
+ 386 467
+ 51 1108
= 9468 9469
+ 348 8
+ 5 5305
= 9471 9472
all 9473
spec 34 245 2155
spec 9474 51 9475
spec 9470 386 9476
+ 386 51
+ 245 9478
+ 348 51
+ 386 9480
= 9481 1108
+ 1 348
= 5305 9483
spec 15 386 2155
spec 9484 51 9485
refl 9479
law 9487
subst 9482 9478 9466 9486 9488
+ 9456 1
+ 386 5305
= 9490 9491
+ 348 5
+ 9493 1
= 9494 9471
all 9495
spec 23 245 2155
spec 9496 386 9497
spec 9492 51 9498
subst 9465 9479 9467 9489 9499
subst 9465 9467 9451 9477 9500
refl 9461
law 9502
subst 9464 9460 9451 9501 9503
+ 9457 1
+ 51 9490
= 9505 9506
+ 51 5
+ 9508 1
+ 51 8
= 9509 9510
all 9511
spec 23 51 2155
spec 9512 9450 9513
spec 9507 51 9514
subst 9459 9461 9452 9504 9515
s 9451
= 1 9458
+ 9451 0
s 9519
+ 9457 0
s 9521
= 9522 193
add0 9451
law 9524
refl 9520
law 9526
subst 9523 9519 9451 9525 9527
addS 9451 0
law 9529
subst 9459 9520 9517 9528 9530
refl 9455
law 9532
subst 9518 9455 9517 9531 9533
= 9444 1
+ 9466 245
+ 51 348
+ 9537 386
= 9538 1
+ 51 6281
+ 51 8598
= 9541 467
spec 9484 245 9485
refl 9540
law 9544
subst 9542 6281 9450 9543 9545
+ 9537 1
+ 51 5305
= 9547 9548
spec 9512 386 9513
spec 9549 245 9550
subst 9539 9540 9451 9546 9551
+ 1 386
= 9444 9553
= 349 1
= 1 9480
= 9480 1
+ 386 0
s 9558
+ 348 0
s 9560
= 9561 193
add0 386
law 9563
refl 9559
law 9565
subst 9562 9558 386 9564 9566
addS 386 0
law 9568
subst 9557 9559 387 9567 9569
refl 9478
law 9571
subst 9556 9478 387 9570 9572
subst 9555 9478 9466 9486 9573
refl 9442
law 9575
subst 9554 387 9466 9574 9576
subst 9535 9536 9451 9552 9577
subst 9446 9442 9451 9578 9448
subst 9454 9517 9455 9534 9579
subst 9454 9455 9452 9516 9580
subst 9453 9443 9452 9581 9448
+ 51 245
+ 9466 9583
+ 9537 9466
= 9585 1
+ 386 9583
+ 51 9587
+ 348 9466
+ 51 9589
= 9590 467
= 9589 1
+ 348 467
= 9593 9548
+ 309 8
+ 5 5404
= 9595 9596
all 9597
spec 34 386 2155
spec 9598 51 9599
spec 9594 245 9600
subst 9592 9540 9451 9546 9601
refl 9588
law 9603
subst 9591 9587 9451 9602 9604
spec 9549 9583 9550
subst 9586 9588 9452 9605 9606
+ 9466 307
+ 9537 387
= 9609 9547
= 387 1
+ 245 51
= 1108 9553
spec 15 245 2155
spec 9613 51 9614
= 1 9478
= 9478 1
+ 245 0
s 9618
= 9559 193
add0 245
law 9621
refl 9619
law 9623
subst 9620 9618 245 9622 9624
addS 245 0
law 9626
subst 9617 9619 307 9625 9627
refl 9612
law 9629
subst 9616 9612 307 9628 9630
subst 9611 9612 9583 9615 9631
refl 9608
law 9633
subst 9610 307 9583 9632 9634
+ 1 387
= 8749 9636
refl 8747
law 9638
subst 9637 387 9466 9574 9639
subst 9441 9608 9584 9635 9640
subst 9441 9584 9452 9607 9641
subst 9441 9452 9443 9582 9642
subst 9441 9443 349 9449 9643
mp 8748 9440 9644
= 385 1478
imp 9646 89
all 9647
imp 9648 89
+ 1483 112
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 89
imp 1475 9658
imp 9659 89
imp 9660 89
imp 263 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
* 1476 112
s 9670
+ 9671 1
= 9672 1660
imp 9673 89
all 9674
imp 9675 89
+ 1665 9670
= 17 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9676 9682
imp 9683 89
imp 9684 89
imp 1657 9685
imp 9686 89
imp 9687 89
imp 263 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9669 9696
spec 1031 348 2155
spec 9697 17 9698
mp 1796 9699 2155
mp 8746 9645 9700
* 1511 112
s 9702
+ 9703 1
= 9704 1589
imp 9705 89
all 9706
imp 9707 89
+ 1594 9702
= 17 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
imp 9716 89
imp 1586 9717
imp 9718 89
imp 9719 89
imp 263 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 5267 9728
spec 1031 386 2155
spec 9729 5 9730
mp 1820 9731 2155
mp 8719 9701 9732
* 1047 112
s 9734
+ 9735 1
= 9736 1923
imp 9737 89
all 9738
imp 9739 89
+ 1928 9734
= 17 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 9740 9746
imp 9747 89
imp 9748 89
imp 1920 9749
imp 9750 89
imp 9751 89
imp 263 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 5614 9760
spec 1031 245 2155
spec 9761 1 9762
mp 5514 9763 2155
mp 8692 9733 9764
* 8664 388
* 9766 1686
= 9767 1
* 5 8661
* 9769 127
* 387 9770
* 388 1
* 9772 112
* 307 9773
+ 9771 9774
* 17 388
* 9776 245
* 349 9777
* 8664 5
* 9779 127
* 387 9780
+ 9778 9781
= 9782 1
* 387 17
* 307 17
+ 9784 9785
* 349 112
* 387 112
+ 9787 9788
* 193 112
= 9789 9790
= 1 309
= 1 9444
subst 9793 9442 348 2155 9576
refl 348
law 9795
subst 9792 348 9442 9794 9796
= 9789 1
+ 7673 7697
+ 17 9799
+ 17 9800
* 9443 17
* 9445 112
= 1 9803
= 9803 1
* 9452 17
+ 51 9457
* 9807 112
= 9808 1
* 51 17
* 9451 17
+ 9810 9811
* 51 112
* 9457 112
+ 9813 9814
= 9815 1
+ 17 9811
+ 112 9814
= 9818 113
= 9814 1
* 9450 17
+ 9810 9821
* 9456 112
+ 9813 9823
= 9824 1
+ 17 9821
+ 112 9823
= 9827 113
= 9823 1
+ 7683 7710
+ 7685 8339
= 9831 1
+ 7673 7710
* 112 386
+ 9834 8339
+ 9834 1
= 9835 9836
refl 9833
law 9838
subst 9837 7710 7697 8344 9839
+ 1 8339
= 9831 9841
refl 9830
law 9843
subst 9842 7683 7673 7691 9844
subst 9832 9833 9799 9840 9845
* 9456 1
+ 7662 7661
= 9847 9848
* 9493 1
+ 7661 59
= 9850 9851
all 9852
spec 80 245 2155
spec 9853 386 9854
spec 9849 17 9855
subst 9829 9830 9799 9846 9856
refl 9826
law 9858
subst 9828 9821 9799 9857 9859
+ 1 9823
= 9824 9861
spec 56 17 2155
refl 9822
law 9864
subst 9862 9810 17 9863 9865
subst 9825 9826 9800 9860 9866
* 9457 1
+ 55 9847
= 9868 9869
* 9508 1
+ 55 59
= 9871 9872
all 9873
spec 80 51 2155
spec 9874 9450 9875
spec 9870 17 9876
subst 9820 9822 9800 9867 9877
refl 9817
law 9879
subst 9819 9811 9800 9878 9880
+ 1 9814
= 9815 9882
refl 9812
law 9884
subst 9883 9810 17 9863 9885
subst 9816 9817 9801 9881 9886
* 9807 1
+ 55 9868
= 9888 9889
spec 9874 9451 9875
spec 9890 17 9891
subst 9809 9812 9801 9887 9892
= 9803 7712
refl 9802
law 9895
subst 9894 9443 9452 9581 9896
subst 9805 9806 9801 9893 9897
subst 9804 9802 9801 9898 9896
+ 17 7697
+ 17 7673
+ 9900 9901
* 112 348
+ 112 9903
+ 112 9834
+ 9904 9905
= 9906 1
+ 7697 9901
+ 17 9908
+ 9903 9905
+ 112 9910
= 9911 113
= 9910 1
+ 7697 7673
+ 17 9914
+ 9903 9834
+ 112 9916
= 9917 113
+ 9903 1
+ 1 9903
= 9919 9920
spec 15 7697 2155
spec 9921 7673 9922
refl 9915
law 9924
subst 9918 9914 9799 9923 9925
+ 9903 113
+ 112 9919
= 9927 9928
* 127 309
+ 9930 8
+ 9930 1
+ 5 9932
= 9931 9933
all 9934
spec 34 7697 2155
spec 9935 17 9936
spec 9929 7673 9937
subst 9913 9915 9800 9926 9938
refl 9909
law 9940
subst 9912 9908 9800 9939 9941
+ 9904 1
= 9943 9928
+ 5164 1
+ 127 8
= 9945 9946
all 9947
spec 23 17 2155
spec 9948 7697 9949
spec 9944 9901 9950
subst 9907 9909 9801 9942 9951
+ 9900 9785
+ 9904 9788
= 9954 9943
= 9788 1
* 9583 17
* 9466 112
= 9958 1
+ 9810 7683
+ 9813 7685
= 9961 1
+ 17 7683
+ 112 7685
= 9964 113
refl 9963
law 9966
subst 9965 7683 7673 7691 9967
+ 1 7685
= 9961 9969
refl 9960
law 9971
subst 9970 9810 17 9863 9972
subst 9962 9963 9901 9968 9973
* 9466 1
+ 55 7662
= 9975 9976
spec 9874 245 9875
spec 9977 17 9978
subst 9959 9960 9901 9974 9979
= 9788 7712
refl 9785
law 9982
subst 9981 307 9583 9632 9983
subst 9956 9957 9901 9980 9984
refl 9953
law 9986
subst 9955 9785 9901 9985 9987
+ 1 9788
= 9789 9989
= 9787 1
* 9466 17
* 9537 112
= 9993 1
+ 9810 7710
+ 9813 8339
= 9996 1
+ 17 7710
+ 112 8339
= 9999 113
refl 9998
law 10001
subst 10000 7710 7697 8344 10002
= 9996 9841
refl 9995
law 10005
subst 10004 9810 17 9863 10006
subst 9997 9998 9900 10003 10007
* 9537 1
+ 55 7661
= 10009 10010
spec 9874 386 9875
spec 10011 17 10012
subst 9994 9995 9900 10008 10013
= 9787 7712
refl 9784
law 10016
subst 10015 387 9466 9574 10017
subst 9991 9992 9900 10014 10018
refl 9786
law 10020
subst 9990 9784 9900 10019 10021
subst 9798 9953 9902 9988 10022
subst 9798 9902 9801 9952 10023
subst 9798 9801 9802 9899 10024
subst 9791 9442 348 9797 10025
* 349 1
+ 10027 9781
= 10028 9789
= 1 9777
+ 386 307
= 10031 348
imp 5302 1106
imp 3686 7504
imp 10034 89
imp 10035 89
imp 5311 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 5309 10050
imp 10051 89
imp 10033 10052
imp 10053 89
+ 348 387
= 10055 309
imp 8801 5392
imp 1796 10057
imp 7779 10058
imp 10056 10059
imp 7805 10060
+ 309 349
= 10062 338
imp 8929 5515
imp 2471 10064
imp 7856 10065
imp 10063 10066
imp 7830 10067
all 10068
+ 338 310
= 10070 264
imp 9029 3345
imp 1188 10072
imp 1151 10073
imp 10071 10074
imp 7888 10075
all 10076
all 10077
imp 5335 5725
imp 3686 10079
imp 5311 10080
imp 7946 10081
all 10082
all 10083
all 10084
imp 7959 1106
imp 7992 1194
imp 10087 89
imp 10088 89
imp 5883 10089
imp 10090 89
imp 10091 89
imp 7968 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 7966 10106
imp 10107 89
imp 10086 10108
imp 10109 89
imp 5434 1443
imp 4268 10111
imp 5410 10112
imp 10110 10113
all 10114
all 10115
all 10116
all 10117
= 8031 386
imp 10119 89
all 10120
imp 10121 89
imp 10122 1106
= 1108 1152
imp 10124 89
all 10125
imp 10126 89
= 1113 4139
imp 8079 1197
imp 10129 89
imp 10130 89
imp 10128 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10127 10145
imp 10146 89
imp 10123 10147
imp 10148 89
= 1037 1123
imp 4442 1444
imp 10150 10151
imp 10149 10152
all 10153
all 10154
all 10155
all 10156
all 10157
spec 1453 348 2155
spec 10158 386 10159
spec 10118 127 10160
spec 10085 307 10161
spec 10078 17 10162
spec 10069 5 10163
spec 10061 8661 10164
mp 10054 10165 2155
= 10055 1
subst 9793 9442 9451 9578 9576
= 10055 5305
refl 10031
law 10170
subst 10169 307 9583 9632 10171
subst 10167 9587 9451 9602 10172
subst 10167 9451 9442 10168 10173
subst 10167 9442 348 2155 10174
mp 10032 10166 10175
mp 1796 10176 2155
mp 1820 10177 2155
mp 8692 10178 9764
refl 9770
law 10180
subst 10030 9770 17 10179 10181
* 387 1
+ 9787 10183
= 10184 9789
= 1 9780
= 9442 348
imp 6804 3341
imp 6835 3349
imp 10189 89
imp 10190 89
imp 3686 10191
imp 10192 89
imp 10193 89
imp 6811 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 6809 10208
imp 10209 89
imp 10188 10210
imp 10211 89
= 4224 310
imp 10213 89
all 10214
imp 10215 89
imp 10216 1106
= 3644 338
imp 10218 89
all 10219
imp 10220 89
= 8815 1160
imp 8840 1194
imp 10223 89
imp 10224 89
imp 4268 10225
imp 10226 89
imp 10227 89
imp 10222 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10221 10242
imp 10243 89
imp 10217 10244
imp 10245 89
= 9444 309
* 8802 127
= 10248 112
imp 5614 10249
imp 8746 10250
imp 7779 10251
imp 10247 10252
imp 10246 10253
= 4398 1047
imp 10255 89
all 10256
imp 10257 89
imp 10258 5303
= 4224 264
imp 10260 89
all 10261
imp 10262 89
= 8941 1123
imp 8966 5341
imp 10265 89
imp 10266 89
imp 4442 10267
imp 10268 89
imp 10269 89
imp 10264 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10263 10284
imp 10285 89
imp 10259 10286
imp 10287 89
+ 310 348
= 10289 338
= 1539 127
imp 5267 10291
imp 4199 10292
imp 7856 10293
imp 10290 10294
imp 10288 10295
all 10296
= 5622 1511
imp 10298 89
all 10299
imp 10300 89
imp 10301 5402
= 4398 1039
imp 10303 89
all 10304
imp 10305 89
= 9041 1152
imp 9101 5440
imp 10308 89
imp 10309 89
imp 5670 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10306 10327
imp 10328 89
imp 10302 10329
imp 10330 89
+ 1047 309
= 10332 264
imp 9669 2063
imp 4694 10334
imp 1151 10335
imp 10333 10336
imp 10331 10337
all 10338
all 10339
= 5733 1476
imp 10341 89
all 10342
imp 10343 89
imp 10344 5526
= 5622 1160
imp 10346 89
all 10347
imp 10348 89
= 9151 1115
imp 9211 5564
imp 10351 89
imp 10352 89
imp 5780 10353
imp 10354 89
imp 10355 89
imp 10350 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10349 10370
imp 10371 89
imp 10345 10372
imp 10373 89
imp 414 3345
imp 6835 10375
imp 3686 10376
imp 6811 10377
imp 10374 10378
all 10379
all 10380
all 10381
= 5837 1161
imp 10383 89
all 10384
imp 10385 89
imp 10386 1106
= 5733 1123
imp 10388 89
all 10389
imp 10390 89
= 9261 3651
imp 5883 9324
imp 10393 89
imp 10394 89
imp 10392 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10391 10409
imp 10410 89
imp 10387 10411
imp 10412 89
imp 8840 1443
imp 4268 10414
imp 10222 10415
imp 10413 10416
all 10417
all 10418
all 10419
all 10420
spec 10158 387 10159
spec 10421 112 10422
spec 10382 245 10423
spec 10340 17 10424
spec 10297 388 10425
spec 10254 1 10426
mp 10212 10427 2155
mp 10187 10428 2155
mp 1796 10429 2155
mp 8719 10430 9732
mp 5514 10431 2155
refl 9773
law 10433
subst 10186 9773 17 10432 10434
subst 10185 17 9773 10435 10021
subst 10029 17 9770 10182 10436
subst 9783 9786 8664 10026 10437
* 5 112
* 1 10439
* 112 245
* 5 10441
* 1 10442
* 245 386
* 112 10444
* 5 10445
* 1 10446
* 5 9834
* 1 10448
* 5 127
* 1 10450
* 127 245
* 5 10452
* 1 10453
* 127 10444
* 5 10455
* 1 10456
* 127 386
* 5 10458
* 1 10459
+ 10457 10460
+ 10454 10461
+ 10451 10462
+ 10449 10463
+ 10447 10464
+ 10443 10465
+ 10440 10466
= 1 9782
+ 10447 10449
+ 10443 10469
+ 10440 10470
+ 10463 10471
* 17 10444
* 5 10473
* 386 348
* 245 10475
* 17 10476
* 5 10477
* 245 348
* 17 10479
* 5 10480
+ 10478 10481
+ 10474 10482
+ 7674 10483
* 17 127
* 5 10485
* 17 10458
* 5 10487
* 127 10475
* 17 10489
* 5 10490
* 127 348
* 17 10492
* 5 10493
+ 10491 10494
+ 10488 10495
+ 10486 10496
+ 10484 10497
= 10498 1
+ 10449 10462
+ 10447 10500
+ 10443 10501
+ 10440 10502
+ 10451 10503
+ 10494 10483
+ 10491 10505
+ 10488 10506
+ 10486 10507
+ 7674 10508
= 10509 1
+ 10451 10502
+ 10440 10511
+ 7674 10507
+ 10486 10513
+ 10486 1
= 10514 10515
= 10513 1
+ 10451 10501
+ 10443 10518
+ 7674 10506
+ 10488 10520
+ 10488 1
= 10521 10522
= 10520 1
+ 10451 10500
+ 10447 10525
+ 7674 10505
+ 10491 10527
+ 10491 1
= 10528 10529
+ 10494 1
+ 7674 10531
+ 7674 1
+ 10494 10533
= 10532 10534
* 17 9834
+ 10536 8
+ 10536 1
+ 5 10538
= 10537 10539
all 10540
spec 34 10451 2155
spec 10541 10449 10542
spec 10535 10462 10543
refl 10526
law 10545
subst 10530 10525 10464 10544 10546
+ 7674 10529
+ 10491 10533
= 10548 10549
spec 10541 10447 10542
spec 10550 10500 10551
subst 10524 10526 10465 10547 10552
refl 10519
law 10554
subst 10523 10518 10465 10553 10555
+ 7674 10522
+ 10488 10533
= 10557 10558
spec 10541 10443 10542
spec 10559 10501 10560
subst 10517 10519 10466 10556 10561
refl 10512
law 10563
subst 10516 10511 10466 10562 10564
+ 7674 10515
+ 10486 10533
= 10566 10567
spec 10541 10440 10542
spec 10568 10502 10569
subst 10510 10512 10467 10565 10570
+ 10462 10471
+ 10451 10572
+ 10483 10497
+ 7674 10574
= 10575 10533
= 10574 1
+ 10449 10461
+ 10447 10578
+ 10443 10579
+ 10440 10580
+ 10454 10581
+ 10494 10482
+ 10491 10583
+ 10488 10584
+ 10486 10585
+ 10474 10586
= 10587 1
+ 10454 10580
+ 10440 10589
+ 10474 10585
+ 10486 10591
= 10592 10515
= 10591 1
+ 10454 10579
+ 10443 10595
+ 10474 10584
+ 10488 10597
= 10598 10522
= 10597 1
+ 10454 10578
+ 10447 10601
+ 10474 10583
+ 10491 10603
= 10604 10529
+ 10474 10531
+ 10474 1
+ 10494 10607
= 10606 10608
* 112 10475
* 17 10610
+ 10611 8
+ 10611 1
+ 5 10613
= 10612 10614
all 10615
spec 34 10454 2155
spec 10616 10449 10617
spec 10609 10461 10618
refl 10602
law 10620
subst 10605 10601 10500 10619 10621
+ 10474 10529
+ 10491 10607
= 10623 10624
spec 10616 10447 10617
spec 10625 10578 10626
subst 10600 10602 10501 10622 10627
refl 10596
law 10629
subst 10599 10595 10501 10628 10630
+ 10474 10522
+ 10488 10607
= 10632 10633
spec 10616 10443 10617
spec 10634 10579 10635
subst 10594 10596 10502 10631 10636
refl 10590
law 10638
subst 10593 10589 10502 10637 10639
+ 10474 10515
+ 10486 10607
= 10641 10642
spec 10616 10440 10617
spec 10643 10580 10644
subst 10588 10590 10503 10640 10645
+ 10461 10471
+ 10454 10647
+ 10482 10497
+ 10474 10649
= 10650 10607
= 10649 1
+ 10449 10460
+ 10447 10653
+ 10443 10654
+ 10440 10655
+ 10457 10656
+ 10494 10481
+ 10491 10658
+ 10488 10659
+ 10486 10660
+ 10478 10661
= 10662 1
+ 10457 10655
+ 10440 10664
+ 10478 10660
+ 10486 10666
= 10667 10515
= 10666 1
+ 10457 10654
+ 10443 10670
+ 10478 10659
+ 10488 10672
= 10673 10522
= 10672 1
+ 10457 10653
+ 10447 10676
+ 10478 10658
+ 10491 10678
= 10679 10529
+ 10478 10531
+ 10478 1
+ 10494 10682
= 10681 10683
* 348 309
* 386 10685
* 112 10686
* 17 10687
+ 10688 8
+ 10688 1
+ 5 10690
= 10689 10691
all 10692
spec 34 10457 2155
spec 10693 10449 10694
spec 10684 10460 10695
refl 10677
law 10697
subst 10680 10676 10578 10696 10698
+ 10478 10529
+ 10491 10682
= 10700 10701
spec 10693 10447 10694
spec 10702 10653 10703
subst 10675 10677 10579 10699 10704
refl 10671
law 10706
subst 10674 10670 10579 10705 10707
+ 10478 10522
+ 10488 10682
= 10709 10710
spec 10693 10443 10694
spec 10711 10654 10712
subst 10669 10671 10580 10708 10713
refl 10665
law 10715
subst 10668 10664 10580 10714 10716
+ 10478 10515
+ 10486 10682
= 10718 10719
spec 10693 10440 10694
spec 10720 10655 10721
subst 10663 10665 10581 10717 10722
+ 10460 10471
+ 10457 10724
+ 10481 10497
+ 10478 10726
= 10727 10682
= 10726 1
+ 10460 10470
+ 10440 10730
+ 10481 10496
+ 10486 10732
= 10733 10515
= 10732 1
+ 10460 10469
+ 10443 10736
+ 10481 10495
+ 10488 10738
= 10739 10522
= 10738 1
+ 10460 10449
+ 10447 10742
+ 10481 10494
+ 10491 10744
= 10745 10529
+ 10481 1
+ 1 10481
= 10747 10748
spec 15 10460 2155
spec 10749 10449 10750
refl 10743
law 10752
subst 10746 10742 10653 10751 10753
+ 10481 10529
+ 10491 10747
= 10755 10756
* 386 309
* 112 10758
* 17 10759
+ 10760 8
+ 10760 1
+ 5 10762
= 10761 10763
all 10764
spec 34 10460 2155
spec 10765 10447 10766
spec 10757 10449 10767
subst 10741 10743 10654 10754 10768
refl 10737
law 10770
subst 10740 10736 10654 10769 10771
+ 10481 10522
+ 10488 10747
= 10773 10774
spec 10765 10443 10766
spec 10775 10469 10776
subst 10735 10737 10655 10772 10777
refl 10731
law 10779
subst 10734 10730 10655 10778 10780
+ 10481 10515
+ 10486 10747
= 10782 10783
spec 10765 10440 10766
spec 10784 10470 10785
subst 10729 10731 10656 10781 10786
refl 10725
law 10788
subst 10728 10724 10656 10787 10789
+ 10482 1
+ 10478 10747
= 10791 10792
+ 10688 5
+ 10794 1
= 10795 10689
all 10796
spec 23 10457 2155
spec 10797 10460 10798
spec 10793 10471 10799
subst 10652 10725 10657 10790 10800
subst 10652 10657 10581 10723 10801
refl 10648
law 10803
subst 10651 10647 10581 10802 10804
+ 10483 1
+ 10474 10791
= 10806 10807
+ 10611 5
+ 10809 1
= 10810 10612
all 10811
spec 23 10454 2155
spec 10812 10461 10813
spec 10808 10471 10814
subst 10577 10648 10582 10805 10815
subst 10577 10582 10503 10646 10816
refl 10573
law 10818
subst 10576 10572 10503 10817 10819
+ 10484 1
+ 7674 10806
= 10821 10822
+ 10536 5
+ 10824 1
= 10825 10537
all 10826
spec 23 10451 2155
spec 10827 10462 10828
spec 10823 10471 10829
subst 10499 10573 10504 10820 10830
subst 10499 10504 10467 10571 10831
+ 10463 9774
+ 10484 9781
= 10834 10821
= 9781 1
+ 10440 10449
* 9583 10837
+ 10486 10494
* 9466 10839
= 10840 1
+ 10443 10447
+ 10837 10842
+ 10488 10491
+ 10839 10844
= 10845 1
+ 10449 10842
+ 10440 10847
+ 10494 10844
+ 10486 10849
= 10850 10515
= 10849 1
+ 10449 10447
+ 10443 10853
+ 10494 10491
+ 10488 10855
= 10856 10522
+ 1 10494
= 10531 10858
spec 15 10449 2155
spec 10859 10447 10860
refl 10854
law 10862
subst 10857 10853 10469 10861 10863
+ 10494 10522
+ 10488 10531
= 10865 10866
* 245 309
* 112 10868
* 17 10869
+ 10870 8
+ 10870 1
+ 5 10872
= 10871 10873
all 10874
spec 34 10449 2155
spec 10875 10443 10876
spec 10867 10447 10877
subst 10852 10854 10470 10864 10878
refl 10848
law 10880
subst 10851 10847 10470 10879 10881
+ 10839 1
+ 10486 10531
= 10883 10884
* 17 10441
+ 10886 5
+ 10887 1
+ 10886 8
= 10888 10889
all 10890
spec 23 10440 2155
spec 10891 10449 10892
spec 10885 10842 10893
subst 10846 10848 10471 10882 10894
* 51 10837
* 245 10837
+ 10896 10897
* 51 10839
* 386 10839
+ 10899 10900
= 10901 1
+ 10837 10897
+ 10839 10900
= 10904 10883
= 10900 1
* 245 10440
* 245 10449
+ 10907 10908
* 386 10486
* 386 10494
+ 10910 10911
= 10912 1
+ 10443 10908
+ 10488 10911
= 10915 10522
= 10911 1
* 245 10448
* 1 10918
* 386 10493
* 5 10920
= 10921 59
= 10920 1
* 245 9834
* 5 10924
* 386 10492
* 17 10926
= 10927 70
= 10926 1
* 10441 386
* 10458 1
* 127 7662
= 10931 10932
* 7708 1
* 245 59
= 10934 10935
all 10936
spec 86 112 2155
spec 10937 245 10938
spec 10933 386 10939
* 245 112
* 10941 386
* 386 127
* 10943 348
= 10944 8328
spec 7689 112 7690
refl 10942
law 10947
subst 10945 10941 10441 10946 10948
= 1 10944
* 10943 1
* 127 1
* 386 10952
= 10951 10953
spec 7726 112 7727
spec 10954 386 10955
subst 10950 10942 10924 10956 10948
subst 10929 10942 10930 10949 10957
subst 10929 10930 10445 10940 10958
refl 10925
law 10960
subst 10928 10924 10445 10959 10961
* 7695 9834
spec 7700 9834 7706
* 7708 9834
* 7710 10492
* 1 10492
= 10966 10967
refl 10965
law 10969
subst 10968 7708 7695 7714 10970
= 1 10966
spec 7721 9834 7728
subst 10972 10965 10918 10973 10970
subst 10923 10965 10963 10971 10974
subst 10923 10963 10925 10964 10975
subst 10923 10925 10446 10962 10976
refl 10919
law 10978
subst 10922 10918 10446 10977 10979
* 1 245
* 10981 10448
* 8348 1
* 5 7662
= 10983 10984
spec 86 1 2155
spec 85 245 10986
spec 10985 10448 10987
* 245 1
* 10989 10448
* 8356 10493
* 1 10493
= 10991 10992
spec 7689 1 7690
refl 10990
law 10995
subst 10993 10989 10981 10994 10996
= 1 10991
* 8356 1
* 386 59
= 10999 11000
spec 7726 1 7727
spec 11001 10448 11002
subst 10998 10990 10908 11003 10996
subst 10917 10990 10982 10997 11004
subst 10917 10982 10919 10988 11005
subst 10917 10919 10447 10980 11006
refl 10914
law 11008
subst 10916 10908 10447 11007 11009
+ 1 10911
= 10912 11011
= 10910 1
* 245 10439
* 1 11014
* 386 10485
* 5 11016
= 11017 59
= 11016 1
* 5 10941
* 17 10943
= 11021 70
refl 11020
law 11023
subst 11022 10941 10441 10946 11024
* 7695 112
spec 7700 112 7706
* 7708 112
* 7710 127
* 1 127
= 11029 11030
refl 11028
law 11032
subst 11031 7708 7695 7714 11033
= 1 11029
spec 7721 112 7728
subst 11035 11028 11014 11036 11033
subst 11019 11028 11026 11034 11037
subst 11019 11026 11020 11027 11038
subst 11019 11020 10442 11025 11039
refl 11015
law 11041
subst 11018 11014 10442 11040 11042
* 10981 10439
spec 10985 10439 10987
* 10989 10439
* 8356 10485
* 1 10485
= 11047 11048
refl 11046
law 11050
subst 11049 10989 10981 10994 11051
= 1 11047
spec 11001 10439 11002
subst 11053 11046 10907 11054 11051
subst 11013 11046 11044 11052 11055
subst 11013 11044 11015 11045 11056
subst 11013 11015 10443 11043 11057
refl 10909
law 11059
subst 11012 10907 10443 11058 11060
subst 10913 10914 10842 11010 11061
* 386 10515
+ 10910 7662
= 11063 11064
* 348 8
+ 7722 7661
= 11066 11067
all 11068
spec 74 245 2155
spec 11069 10440 11070
spec 11065 10449 11071
subst 10906 10909 10842 11062 11072
refl 10903
law 11074
subst 10905 10897 10842 11073 11075
+ 1 10900
= 10901 11077
= 10899 1
* 51 10440
* 51 10449
+ 11080 11081
* 51 10486
* 51 10494
+ 11083 11084
= 11085 1
+ 10440 11081
+ 10486 11084
= 11088 10515
spec 56 10449 2155
refl 11087
law 11091
subst 11089 11081 10449 11090 11092
+ 1 11084
= 11085 11094
spec 56 10440 2155
refl 11082
law 11097
subst 11095 11080 10440 11096 11098
subst 11086 11087 10837 11093 11099
* 51 10515
+ 11083 55
= 11101 11102
* 51 8
+ 249 55
= 11104 11105
all 11106
spec 74 51 2155
spec 11107 10440 11108
spec 11103 10449 11109
subst 11079 11082 10837 11100 11110
refl 10898
law 11112
subst 11078 10896 10837 11111 11113
subst 10902 10903 10843 11076 11114
spec 9977 10837 9978
subst 10841 10898 10843 11115 11116
subst 10841 10843 10471 10895 11117
* 9583 9773
* 9466 9780
= 11120 9975
= 9780 1
* 1 8348
+ 64 11123
* 11124 112
* 5 8350
+ 7678 11126
* 11127 127
= 11128 1
* 64 112
* 11123 112
+ 11130 11131
* 7678 127
* 11126 127
+ 11133 11134
= 11135 1
+ 10440 11131
+ 10486 11134
= 11138 10515
= 11134 1
* 8348 112
* 1 11141
* 8350 127
* 5 11143
= 11144 59
= 11143 1
* 5 7685
* 348 127
* 17 11148
= 11149 70
spec 8342 112 8343
refl 11147
law 11152
subst 11150 7685 9834 11151 11153
spec 8353 112 8354
subst 11146 11147 10448 11154 11155
refl 11142
law 11157
subst 11145 11141 10448 11156 11158
* 11126 1
* 5 8351
= 11160 11161
spec 85 8348 10986
spec 11162 112 11163
subst 11140 11142 10449 11159 11164
refl 11137
law 11166
subst 11139 11131 10449 11165 11167
+ 1 11134
= 11135 11169
* 7678 1
* 5 70
= 11171 11172
spec 85 5 10986
spec 11173 112 11174
refl 11132
law 11176
subst 11170 11130 10440 11175 11177
subst 11136 11137 10837 11168 11178
* 11127 1
+ 11171 11160
= 11180 11181
+ 7680 5
* 11183 1
+ 7744 59
= 11184 11185
all 11186
spec 80 64 2155
spec 11187 11123 11188
spec 11182 112 11189
subst 11129 11132 10837 11179 11190
= 9780 11030
= 9779 1
+ 5 8348
* 11194 1
+ 17 8350
* 11196 5
= 11197 1
+ 59 10983
* 8350 5
+ 69 11200
= 11201 1
+ 64 10983
+ 7678 11200
+ 7678 1
= 11204 11205
= 11200 1
* 5 7688
* 5 348
* 17 11209
= 11210 1
* 64 386
spec 11173 386 11174
* 69 348
= 11214 8328
refl 2062
law 11216
subst 11215 59 64 5291 11217
= 1 11214
spec 7704 1 7705
spec 84 386 11220
subst 11219 2062 11208 11221 11217
subst 11211 2062 11212 11218 11222
subst 11211 11212 11123 11213 11223
* 17 7722
= 11225 70
spec 8342 1 8343
refl 10984
law 11228
subst 11226 7662 7688 11227 11229
spec 8353 1 8354
subst 11207 10984 11208 11230 11231
subst 11207 11208 11123 11224 11232
refl 11203
law 11234
subst 11206 10983 11123 11233 11235
+ 1 11200
= 11201 11237
refl 11199
law 11239
subst 11238 59 64 5291 11240
subst 11202 11203 11124 11236 11241
* 11196 1
+ 70 8351
= 11243 11244
* 135 1
+ 489 59
= 11246 11247
all 11248
spec 80 5 2155
spec 11249 8348 11250
spec 11245 1 11251
subst 11198 11199 11124 11242 11252
= 9779 64
= 8664 1
* 9466 5
* 9537 17
= 11257 1
+ 249 8356
+ 9810 8358
= 11260 1
+ 5 8356
+ 17 8358
= 11263 25
refl 11262
law 11265
subst 11264 8356 8348 8361 11266
+ 1 8358
= 11260 11268
spec 56 5 2155
refl 11259
law 11271
subst 11269 249 5 11270 11272
subst 11261 11262 11194 11267 11273
spec 10011 5 10012
subst 11258 11259 11194 11274 11275
= 8664 5288
refl 388
law 11278
subst 11277 387 9466 9574 11279
subst 11255 11256 11194 11276 11280
refl 9772
law 11282
subst 11254 388 11194 11281 11283
subst 11193 11195 11124 11253 11284
subst 11192 9772 11124 11285 10434
subst 11122 11125 10837 11191 11286
refl 11119
law 11288
subst 11121 9773 10837 11287 11289
* 1 9780
= 9781 11291
refl 9774
law 11293
subst 11292 307 9583 9632 11294
subst 10836 11119 10838 11290 11295
subst 10836 10838 10471 11118 11296
refl 10833
law 11298
subst 10835 9774 10471 11297 11299
+ 1 9781
= 9782 11301
= 9778 1
+ 10451 10454
* 9466 11304
+ 7674 10474
* 9537 11306
= 11307 1
+ 11304 10461
+ 11306 1
+ 7674 10607
= 11310 11311
spec 10827 10454 10828
spec 11312 10461 11313
* 51 11304
* 386 11304
+ 11315 11316
* 51 11306
* 348 11306
+ 11318 11319
= 11320 1
+ 11304 11316
+ 11306 11319
= 11323 11310
= 11319 1
+ 10460 10457
spec 10749 10457 10750
* 386 10451
* 386 10454
+ 11328 11329
* 348 7674
* 348 10474
+ 11331 11332
= 11333 1
+ 10460 11329
+ 10481 11332
= 11336 10747
= 11332 1
* 386 10453
* 1 11339
* 348 10473
* 5 11341
= 11342 59
= 11341 1
* 386 10452
* 5 11345
* 348 10444
* 17 11347
= 11348 70
= 11347 1
* 386 245
* 127 11351
* 348 386
* 245 11353
= 11354 10989
spec 8342 245 8343
refl 11352
law 11357
subst 11355 11351 10444 11356 11358
* 10458 245
* 10479 1
* 245 7661
= 11361 11362
all 11001
spec 86 127 2155
spec 11364 386 11365
spec 11363 245 11366
* 10943 245
* 348 245
* 11369 386
= 11370 7688
spec 8342 127 8343
refl 11368
law 11373
subst 11371 10943 10458 11372 11374
= 1 11370
* 11369 1
* 348 10989
= 11377 11378
spec 8373 127 8374
spec 11379 245 11380
subst 11376 11368 11345 11381 11374
subst 11350 11368 11360 11375 11382
subst 11350 11360 11352 11367 11383
subst 11350 11352 10455 11359 11384
refl 11346
law 11386
subst 11349 11345 10455 11385 11387
* 8348 10452
spec 8353 10452 8354
* 8356 10452
* 8358 10444
* 1 10444
= 11392 11393
refl 11391
law 11395
subst 11394 8356 8348 8361 11396
= 1 11392
spec 8368 10452 8375
subst 11398 11391 11339 11399 11396
subst 11344 11391 11389 11397 11400
subst 11344 11389 11346 11390 11401
subst 11344 11346 10456 11388 11402
refl 11340
law 11404
subst 11343 11339 10456 11403 11405
* 7688 10453
* 11209 1
* 5 7661
= 11408 11409
spec 85 386 10986
spec 11410 10453 11411
* 7662 10453
* 7722 10473
* 1 10473
= 11414 11415
refl 11413
law 11417
subst 11416 7662 7688 11227 11418
= 1 11414
spec 8373 1 8374
spec 7725 10453 11421
subst 11420 11413 11329 11422 11418
subst 11338 11413 11407 11419 11423
subst 11338 11407 11340 11412 11424
subst 11338 11340 10457 11406 11425
refl 11335
law 11427
subst 11337 11329 10457 11426 11428
+ 1 11332
= 11333 11430
= 11331 1
* 386 10450
* 1 11433
* 348 7673
* 5 11435
= 11436 59
= 11435 1
* 5 10943
* 17 11369
= 11440 70
refl 11439
law 11442
subst 11441 10943 10458 11372 11443
* 8348 127
spec 8353 127 8354
* 8356 127
* 8358 245
= 11448 10981
refl 11447
law 11450
subst 11449 8356 8348 8361 11451
= 1 11448
spec 8368 127 8375
subst 11453 11447 11433 11454 11451
subst 11438 11447 11445 11452 11455
subst 11438 11445 11439 11446 11456
subst 11438 11439 10459 11444 11457
refl 11434
law 11459
subst 11437 11433 10459 11458 11460
* 7688 10450
spec 11410 10450 11411
* 7662 10450
* 7722 7673
* 1 7673
= 11465 11466
refl 11464
law 11468
subst 11467 7662 7688 11227 11469
= 1 11465
spec 7725 10450 11421
subst 11471 11464 11328 11472 11469
subst 11432 11464 11462 11470 11473
subst 11432 11462 11434 11463 11474
subst 11432 11434 10460 11461 11475
refl 11330
law 11477
subst 11431 11328 10460 11476 11478
subst 11334 11335 11326 11429 11479
* 348 10533
+ 11331 7661
= 11481 11482
* 309 8
* 309 1
+ 8369 11485
= 11484 11486
all 11487
spec 74 386 2155
spec 11488 10451 11489
spec 11483 10454 11490
subst 11325 11330 11326 11480 11491
subst 11325 11326 10461 11327 11492
refl 11322
law 11494
subst 11324 11316 10461 11493 11495
+ 1 11319
= 11320 11497
= 11318 1
* 51 10451
* 51 10454
+ 11500 11501
* 51 7674
* 51 10474
+ 11503 11504
= 11505 1
+ 10451 11501
+ 7674 11504
= 11508 10533
spec 56 10454 2155
refl 11507
law 11511
subst 11509 11501 10454 11510 11512
+ 1 11504
= 11505 11514
spec 56 10451 2155
refl 11502
law 11517
subst 11515 11500 10451 11516 11518
subst 11506 11507 11304 11513 11519
* 51 10533
+ 11503 55
= 11521 11522
spec 11107 10451 11108
spec 11523 10454 11524
subst 11499 11502 11304 11520 11525
refl 11317
law 11527
subst 11498 11315 11304 11526 11528
subst 11321 11322 11309 11496 11529
spec 10011 11304 10012
subst 11308 11317 11309 11530 11531
subst 11308 11309 10463 11314 11532
* 9466 9770
* 9537 9777
= 11535 10009
= 9777 1
* 1 7695
+ 64 11538
* 11539 127
+ 7678 8324
* 11541 245
= 11542 1
* 64 127
* 11538 127
+ 11544 11545
* 8324 245
+ 7743 11547
= 11548 1
+ 10451 11545
+ 7674 11547
= 11551 10533
= 11547 1
* 7695 127
* 1 11554
* 7697 245
* 5 11556
= 11557 59
= 11556 1
* 245 127
* 5 11560
* 17 11351
= 11562 70
spec 7689 127 7690
refl 11561
law 11565
subst 11563 11560 10452 11564 11566
spec 7700 127 7706
subst 11559 11561 10453 11567 11568
refl 11555
law 11570
subst 11558 11554 10453 11569 11571
* 8324 1
* 5 7698
= 11573 11574
spec 85 7695 10986
spec 11575 127 11576
subst 11553 11555 10454 11572 11577
refl 11550
law 11579
subst 11552 11545 10454 11578 11580
+ 1 11547
= 11548 11582
spec 11173 127 11174
refl 11546
law 11585
subst 11583 11544 10451 11584 11586
subst 11549 11550 11304 11581 11587
* 11541 1
+ 11171 11573
= 11589 11590
spec 11187 11538 11188
spec 11591 127 11592
subst 11543 11546 11304 11588 11593
= 9777 10981
= 9776 1
+ 1 10981
* 5 11597
* 17 11194
= 11599 1
* 5 10981
+ 59 11601
* 17 8348
+ 69 11603
= 11604 1
+ 64 11601
+ 7678 11603
= 11607 11205
= 11603 1
* 64 245
spec 11173 245 11174
= 7666 7688
refl 1539
law 11613
subst 11612 59 64 5291 11614
= 1 7666
spec 84 245 11220
subst 11616 1539 11601 11617 11614
subst 11609 1539 11610 11615 11618
subst 11609 11610 11538 11611 11619
refl 11606
law 11621
subst 11608 11601 11538 11620 11622
+ 1 11603
= 11604 11624
refl 11602
law 11626
subst 11625 59 64 5291 11627
subst 11605 11606 11539 11623 11628
* 112 8
+ 148 489
= 11630 11631
all 11632
spec 74 5 2155
spec 11633 1 11634
spec 72 10981 11635
subst 11600 11602 11539 11629 11636
= 9776 70
= 388 1
* 9583 1
= 11256 1
+ 55 10989
= 11259 1
+ 1 10989
= 11262 8
refl 11644
law 11646
subst 11645 10989 10981 10994 11647
+ 1 8356
= 11259 11649
spec 56 1 2155
refl 11642
law 11652
subst 11650 55 1 11651 11653
subst 11643 11644 11597 11648 11654
spec 9977 1 9978
subst 11641 11642 11597 11655 11656
= 388 64
refl 8661
law 11659
subst 11658 307 9583 9632 11660
subst 11639 11640 11597 11657 11661
refl 9769
law 11663
subst 11638 8661 11597 11662 11664
subst 11596 11598 11539 11637 11665
subst 11595 9769 11539 11666 10181
subst 11537 11540 11304 11594 11667
refl 11534
law 11669
subst 11536 9770 11304 11668 11670
* 1 9777
= 9778 11672
refl 9771
law 11674
subst 11673 387 9466 9574 11675
subst 11303 11534 11305 11671 11676
subst 11303 11305 10463 11533 11677
refl 9775
law 11679
subst 11302 9771 10463 11678 11680
subst 9783 10833 10472 11300 11681
subst 9783 10472 10467 10832 11682
subst 10468 9775 10467 11683 11680
* 5 10444
* 1 11685
+ 11686 11123
+ 11538 11687
+ 64 11688
+ 112 127
* 11689 11690
* 17 10475
* 5 11692
+ 11693 11126
+ 8324 11694
+ 7678 11695
+ 127 245
* 11696 11697
= 11698 1
+ 10440 10451
+ 11700 10502
+ 10486 7674
+ 11702 10507
= 11703 1
+ 11702 1
= 11705 10567
spec 10891 10451 10892
spec 11706 10502 11707
subst 11704 10512 10467 10565 11708
* 64 11690
* 11688 11690
+ 11710 11711
* 7678 11697
* 11695 11697
+ 11713 11714
= 11715 1
+ 11700 11711
+ 11702 11714
= 11718 11705
= 11714 1
+ 10443 10454
+ 11721 10579
+ 10488 10474
+ 11723 10584
= 11724 1
+ 11723 1
= 11726 10633
* 112 10479
* 17 11728
+ 11729 5
+ 11730 1
+ 11729 8
= 11731 11732
all 11733
spec 23 10443 2155
spec 11734 10454 11735
spec 11727 10579 11736
subst 11725 10596 10502 10631 11737
* 11538 11690
* 11687 11690
+ 11739 11740
* 8324 11697
* 11694 11697
+ 11742 11743
= 11744 1
+ 11721 11740
+ 11723 11743
= 11747 11726
= 11743 1
+ 10447 10457
+ 11750 10653
+ 10491 10478
+ 11752 10658
= 11753 1
+ 11752 1
= 11755 10701
* 245 10685
* 112 11757
* 17 11758
+ 11759 5
+ 11760 1
+ 11759 8
= 11761 11762
all 11763
spec 23 10447 2155
spec 11764 10457 11765
spec 11756 10653 11766
subst 11754 10677 10579 10699 11767
* 11686 11690
* 11123 11690
+ 11769 11770
* 11693 11697
* 11126 11697
+ 11772 11773
= 11774 1
+ 11750 11770
+ 11752 11773
= 11777 11755
= 11773 1
* 11123 127
+ 11131 11780
* 11126 245
+ 11134 11782
= 11783 1
+ 10449 11780
+ 10494 11782
= 11786 10531
= 11782 1
* 1 11445
* 8350 245
* 5 11790
= 11791 59
= 11790 1
subst 11793 11439 10459 11444 11446
refl 11789
law 11795
subst 11792 11445 10459 11794 11796
spec 11162 127 11163
subst 11788 11789 10460 11797 11798
refl 11785
law 11800
subst 11787 11780 10460 11799 11801
+ 1 11782
= 11783 11803
refl 11781
law 11805
subst 11804 11131 10449 11165 11806
subst 11784 11785 10653 11802 11807
* 11126 128
+ 11134 11160
= 11809 11810
* 112 309
* 17 11812
* 11813 8
* 11813 5
* 11813 1
+ 11815 11816
= 11814 11817
all 11818
spec 74 11123 2155
spec 11819 112 11820
spec 11811 127 11821
subst 11779 11781 10653 11808 11822
refl 11776
law 11824
subst 11778 11770 10653 11823 11825
+ 1 11773
= 11774 11827
= 11772 1
* 11686 112
* 11686 127
+ 11830 11831
* 11693 127
* 11693 245
+ 11833 11834
= 11835 1
+ 10447 11831
+ 10491 11834
= 11838 10529
= 11834 1
* 11685 127
* 1 11841
* 11692 245
* 5 11843
= 11844 59
= 11843 1
* 10444 127
* 5 11847
* 10475 245
* 17 11849
= 11850 70
= 11849 1
* 245 10458
* 386 10479
= 11854 1
* 10452 386
* 10444 1
* 245 7662
= 11857 11858
spec 11364 245 11365
spec 11859 386 11860
* 11560 386
* 11351 348
= 11863 8328
refl 11862
law 11865
subst 11864 11560 10452 11564 11866
= 1 11863
* 11351 1
* 386 10989
= 11869 11870
spec 7726 127 7727
spec 11871 386 11872
subst 11868 11862 11853 11873 11866
subst 11855 11862 11856 11867 11874
subst 11855 11856 10455 11861 11875
* 245 10943
* 386 11369
= 11878 7662
refl 11877
law 11880
subst 11879 10943 10458 11372 11881
* 10475 1
* 386 7661
= 11883 11884
spec 7726 386 7727
spec 11885 127 11886
subst 11852 11877 11853 11882 11887
subst 11852 11853 10455 11876 11888
refl 11848
law 11890
subst 11851 11847 10455 11889 11891
* 11692 1
* 17 11883
= 11893 11894
spec 7704 10444 7705
spec 11895 127 11896
subst 11846 11848 10456 11892 11897
refl 11842
law 11899
subst 11845 11841 10456 11898 11900
* 11693 1
* 5 11893
= 11902 11903
spec 85 11685 10986
spec 11904 127 11905
subst 11840 11842 10457 11901 11906
refl 11837
law 11908
subst 11839 11831 10457 11907 11909
+ 1 11834
= 11835 11911
= 11833 1
* 11685 112
* 1 11914
* 11692 127
* 5 11916
= 11917 59
= 11916 1
* 10444 112
* 5 11920
* 10475 127
* 17 11922
= 11923 70
= 11922 1
* 245 7685
* 386 11148
= 11927 7662
refl 11926
law 11929
subst 11928 7685 9834 11151 11930
spec 11885 112 11886
subst 11925 11926 10924 11931 11932
subst 11925 10924 10445 10959 11933
refl 11921
law 11935
subst 11924 11920 10445 11934 11936
spec 11895 112 11896
subst 11919 11921 10446 11937 11938
refl 11915
law 11940
subst 11918 11914 10446 11939 11941
spec 11904 112 11905
subst 11913 11915 10447 11942 11943
refl 11832
law 11945
subst 11912 11830 10447 11944 11946
subst 11836 11837 11750 11910 11947
* 11693 128
+ 11833 11902
= 11949 11950
* 112 10685
* 17 11952
* 11953 8
* 11953 5
* 11953 1
+ 11955 11956
= 11954 11957
all 11958
spec 74 11686 2155
spec 11959 112 11960
spec 11951 127 11961
subst 11829 11832 11750 11948 11962
refl 11771
law 11964
subst 11828 11769 11750 11963 11965
subst 11775 11776 11751 11826 11966
* 11694 1
+ 11902 11160
= 11968 11969
+ 11953 5
* 11971 1
+ 11956 59
= 11972 11973
all 11974
spec 80 11686 2155
spec 11975 11123 11976
spec 11970 11690 11977
subst 11749 11771 11751 11967 11978
subst 11749 11751 10579 11768 11979
refl 11746
law 11981
subst 11748 11740 10579 11980 11982
+ 1 11743
= 11744 11984
= 11742 1
* 11538 112
+ 11987 11545
* 8324 127
+ 11989 11547
= 11990 1
+ 10443 11545
+ 10488 11547
= 11993 10522
refl 11992
law 11995
subst 11994 11545 10454 11578 11996
= 11990 11582
= 11989 1
* 1 11026
* 7697 127
* 5 12001
= 12002 59
= 12001 1
subst 12004 11020 10442 11025 11027
refl 12000
law 12006
subst 12003 11026 10442 12005 12007
spec 11575 112 11576
subst 11999 12000 10443 12008 12009
refl 11988
law 12011
subst 11998 11987 10443 12010 12012
subst 11991 11992 11721 11997 12013
* 8324 128
+ 11989 11573
= 12015 12016
* 17 9903
* 12018 8
* 12018 5
* 12018 1
+ 12020 12021
= 12019 12022
all 12023
spec 74 11538 2155
spec 12024 112 12025
spec 12017 127 12026
subst 11986 11988 11721 12014 12027
refl 11741
law 12029
subst 11985 11739 11721 12028 12030
subst 11745 11746 11722 11983 12031
* 11695 1
+ 11573 11968
= 12033 12034
+ 12018 5
* 12036 1
+ 12021 59
= 12037 12038
all 12039
spec 80 11538 2155
spec 12040 11687 12041
spec 12035 11690 12042
subst 11720 11741 11722 12032 12043
subst 11720 11722 10502 11738 12044
refl 11717
law 12046
subst 11719 11711 10502 12045 12047
+ 1 11714
= 11715 12049
= 11713 1
+ 11130 11544
+ 11133 7743
= 12053 1
+ 10440 11544
+ 10486 7743
= 12056 10515
refl 12055
law 12058
subst 12057 11544 10451 11584 12059
+ 1 7743
= 12053 12061
refl 12052
law 12063
subst 12062 11130 10440 11175 12064
subst 12054 12055 11700 12060 12065
* 7678 128
+ 11133 11171
= 12067 12068
* 7680 8
* 7680 5
+ 12071 7744
= 12070 12072
all 12073
spec 74 64 2155
spec 12074 112 12075
spec 12069 127 12076
subst 12051 12052 11700 12066 12077
refl 11712
law 12079
subst 12050 11710 11700 12078 12080
subst 11716 11717 11701 12048 12081
* 11696 1
+ 11171 12033
= 12083 12084
spec 11187 11688 11188
spec 12085 11690 12086
subst 11699 11712 11701 12082 12087
subst 11699 11701 10467 11709 12088
* 11689 244
* 11696 1686
= 12091 12083
+ 1 245
= 2441 12093
spec 15 127 2155
spec 12094 112 12095
refl 12090
law 12097
subst 12092 244 11690 12096 12098
* 1 1686
= 9767 12100
= 9766 1
* 11194 11597
* 11196 11194
= 12104 1
+ 11539 11687
+ 11541 1
+ 8324 1
+ 7678 12108
= 12107 12109
+ 11183 1
+ 7680 8
= 12111 12112
all 12113
spec 23 64 2155
spec 12114 11538 12115
spec 12110 11687 12116
* 8348 11597
+ 11598 12118
* 8350 11194
+ 11599 12120
= 12121 1
+ 11539 12118
+ 11541 12120
= 12124 12107
= 12120 1
+ 11123 11686
+ 11126 1
+ 1 11126
= 12128 12129
spec 15 11123 2155
spec 12130 11686 12131
* 8348 10981
+ 10983 12133
* 8350 8348
+ 11200 12135
= 12136 1
+ 11123 12133
+ 11126 12135
= 12139 12128
= 12135 1
* 5 11393
* 5 10475
* 17 12143
= 12144 1
* 64 10444
spec 11173 10444 11174
* 59 10444
* 69 10475
* 1 10475
= 12149 12150
refl 12148
law 12152
subst 12151 59 64 5291 12153
= 1 12149
spec 84 10444 11220
subst 12155 12148 12142 12156 12153
subst 12145 12148 12146 12154 12157
subst 12145 12146 11686 12147 12158
* 386 10981
* 5 12160
* 348 8348
* 17 12162
= 12163 70
= 12162 1
* 1 11351
* 5 11353
= 12167 59
refl 12166
law 12169
subst 12168 11351 10444 11356 12170
* 7688 245
spec 11410 245 11411
* 7662 245
* 7722 386
= 12175 7688
refl 12174
law 12177
subst 12176 7662 7688 11227 12178
= 1 12175
spec 7725 245 11421
subst 12180 12174 12160 12181 12178
subst 12165 12174 12172 12179 12182
subst 12165 12172 12166 12173 12183
subst 12165 12166 11393 12171 12184
refl 12161
law 12186
subst 12164 12160 11393 12185 12187
spec 8353 10981 8354
subst 12141 12161 12142 12188 12189
subst 12141 12142 11686 12159 12190
refl 12138
law 12192
subst 12140 12133 11686 12191 12193
+ 1 12135
= 12136 12195
refl 12134
law 12197
subst 12196 10983 11123 11233 12198
subst 12137 12138 12127 12194 12199
* 8350 8
+ 11200 8351
= 12201 12202
* 11812 8
* 11812 5
* 11812 1
+ 12205 12206
= 12204 12207
all 12208
spec 74 8348 2155
spec 12209 1 12210
spec 12203 10981 12211
subst 12126 12134 12127 12200 12212
subst 12126 12127 11687 12132 12213
refl 12123
law 12215
subst 12125 12118 11687 12214 12216
+ 1 12120
= 12121 12218
refl 12119
law 12220
subst 12219 11598 11539 11637 12221
subst 12122 12123 12106 12217 12222
spec 11245 11597 11251
subst 12105 12119 12106 12223 12224
subst 12105 12106 11689 12117 12225
* 11194 8661
* 11196 388
= 12228 11243
refl 12227
law 12230
subst 12229 8661 11597 11662 12231
* 1 388
= 9766 12233
refl 8662
law 12235
subst 12234 388 11194 11281 12236
subst 12102 12227 12103 12232 12237
subst 12102 12103 11689 12226 12238
refl 8663
law 12240
subst 12101 8662 11689 12239 12241
subst 9768 12090 11691 12099 12242
subst 9768 11691 10467 12089 12243
subst 9768 10467 9775 11684 12244
subst 9768 9775 8664 10438 12245
mp 8665 9765 12246
mp 8660 2155 12247
intro 12248
gen 12249
mp 7609 7610 12250
intro 12251
dne 12252
mp 8628 2155 12253
intro 12254
gen 12255
mp 7609 7610 12256
intro 12257
dne 12258
mp 8594 2155 12259
intro 12260
gen 12261
mp 7609 7610 12262
intro 12263
dne 12264
intro 12265
intro 12266
intro 12267
gen 12268
gen 12269
gen 12270
gen 12271
gen 12272
mp 1724 8569 12273
intro 12274
mp 1215 2155 2155
intro 12276
intro 12277
mp 1217 2155 12278
intro 12279
dne 12280
spec 1110 112 2155
mp 1038 12282 2155
intro 12283
mp 1112 12281 12284
= 5297 112
= 7671 127
* 127 112
* 12288 348
= 12289 245
* 11560 309
= 12291 386
* 11351 338
= 12293 1
= 1 348
= 4224 1126
imp 12296 89
all 12297
imp 12298 89
+ 1131 338
= 17 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12299 12305
imp 12306 89
imp 12307 89
imp 1122 12308
imp 12309 89
imp 12310 89
imp 263 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
= 4398 3661
imp 12320 89
all 12321
imp 12322 89
+ 3666 264
= 17 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12323 12329
imp 12330 89
imp 12331 89
imp 3658 12332
imp 12333 89
imp 12334 89
imp 263 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
= 385 3661
imp 12344 89
all 12345
imp 12346 89
+ 3666 112
= 17 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 12347 12353
imp 12354 89
imp 12355 89
imp 3658 12356
imp 12357 89
imp 12358 89
imp 263 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
= 348 1
imp 12367 12368
imp 12343 12369
= 385 4243
imp 12371 89
all 12372
imp 12373 89
+ 4248 112
= 17 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
imp 12382 89
imp 4241 12383
imp 12384 89
imp 12385 89
imp 263 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 104
imp 5558 12395
all 12396
spec 1441 264 2155
spec 12397 386 12398
spec 12370 17 12399
mp 12319 12400 2155
mp 1151 12401 2155
refl 386
law 12403
subst 12295 386 17 12402 12404
* 10981 338
= 12406 112
= 1 386
= 3644 1163
imp 12409 89
all 12410
imp 12411 89
+ 1168 309
= 17 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12412 12418
imp 12419 89
imp 12420 89
imp 1159 12421
imp 12422 89
imp 12423 89
imp 263 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
= 385 1126
imp 12433 89
all 12434
imp 12435 89
+ 1131 112
= 17 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12436 12442
imp 12443 89
imp 12444 89
imp 1122 12445
imp 12446 89
imp 12447 89
imp 263 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
= 386 1
imp 12456 12457
imp 12319 12458
imp 12367 104
imp 5434 12460
all 12461
spec 1441 338 2155
spec 12462 245 12463
spec 12459 5 12464
mp 12432 12465 2155
mp 1188 12466 2155
refl 245
law 12468
subst 12408 245 5 12467 12469
* 70 338
= 12471 112
= 1101 1513
imp 12473 89
all 12474
imp 12475 89
+ 1518 348
= 17 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 89
imp 1510 12485
imp 12486 89
imp 12487 89
imp 263 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
= 3644 1478
imp 12497 89
all 12498
imp 12499 89
+ 1483 309
= 17 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 12508 89
imp 1475 12509
imp 12510 89
imp 12511 89
imp 263 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
= 245 1
imp 9669 12521
imp 12520 12522
= 385 1163
imp 12524 89
all 12525
imp 12526 89
+ 1168 112
= 17 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12527 12533
imp 12534 89
imp 12535 89
imp 1159 12536
imp 12537 89
imp 12538 89
imp 263 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 104
imp 1188 12548
all 12549
spec 1441 348 2155
spec 12550 127 12551
spec 12523 1 12552
mp 12496 12553 2155
imp 741 303
all 12555
all 12556
* 384 5
s 12558
= 347 12559
imp 12560 89
all 12561
imp 12562 89
* 1 12559
+ 12564 127
= 17 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 12563 12570
imp 12571 89
imp 12572 89
imp 12557 12573
imp 12574 89
imp 12575 89
imp 263 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
+ 338 348
= 1113 12585
+ 1 309
= 3511 12587
= 127 309
imp 12588 12589
= 12093 13
= 245 5
imp 12591 12592
all 12593
spec 46 112 2155
spec 12594 348 12595
spec 12590 338 12596
+ 264 127
= 12598 1
+ 264 309
= 1 12600
refl 12585
law 12602
subst 12601 12585 264 2155 12603
subst 12599 264 12585 12604 2155
mp 12586 12597 12605
subst 12584 112 348 12606 2155
mp 5267 12554 12607
subst 5277 127 1 12608 5279
subst 12472 1 127 12609 2155
subst 12407 5 245 12470 12610
subst 12294 17 386 12405 12611
intro 12612
mp 1190 2155 2155
intro 12614
intro 12615
mp 1192 2155 12616
intro 12617
dne 12618
mp 1190 12613 12619
intro 12620
mp 414 2155 2155
intro 12622
intro 12623
mp 1192 2155 12624
intro 12625
dne 12626
mp 414 12621 12627
intro 12628
mp 1193 2155 2155
intro 12630
intro 12631
mp 1195 2155 12632
intro 12633
dne 12634
mp 1193 12629 12635
intro 12636
mp 1188 2155 2155
intro 12638
intro 12639
mp 1195 2155 12640
intro 12641
dne 12642
mp 1188 12637 12643
intro 12644
mp 1196 2155 2155
intro 12646
intro 12647
mp 1198 2155 12648
intro 12649
dne 12650
mp 1196 12645 12651
intro 12652
mp 1151 2155 2155
intro 12654
intro 12655
mp 1198 2155 12656
intro 12657
dne 12658
mp 1151 12653 12659
intro 12660
mp 1199 2155 2155
intro 12662
intro 12663
mp 1201 2155 12664
intro 12665
dne 12666
mp 1199 12661 12667
intro 12668
mp 1114 2155 2155
intro 12670
intro 12671
mp 1201 2155 12672
intro 12673
dne 12674
mp 1114 12669 12675
intro 12676
mp 1202 12677 2155
mp 12292 2155 12678
intro 12679
gen 12680
mp 1204 2155 12681
intro 12682
dne 12683
mp 12290 2155 12684
intro 12685
gen 12686
mp 1207 2155 12687
intro 12688
dne 12689
mp 12287 2155 12690
intro 12691
gen 12692
mp 1210 2155 12693
intro 12694
dne 12695
mp 12286 2155 12696
intro 12697
gen 12698
mp 1213 12285 12699
intro 12700
dne 12701
intro 12702
intro 12703
intro 12704
intro 12705
intro 12706
gen 12707
gen 12708
gen 12709
gen 12710
gen 12711
gen 12712
gen 12713
mp 1454 12275 12714
intro 12715
= 347 8478
imp 12717 89
all 12718
imp 12719 89
+ 8483 127
= 17 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12720 12726
imp 12727 89
imp 12728 89
imp 8476 12729
imp 12730 89
imp 12731 89
imp 263 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 8503 104
imp 12740 12741
all 12742
all 12743
imp 1441 12744
all 12745
imp 1341 104
imp 1286 12747
all 12748
all 12749
ind 1441
spec 1343 5 2155
mp 1286 12752 2155
subst 2156 51 1 8464 12753
intro 12754
intro 12755
gen 12756
gen 12757
mp 12750 12751 12758
= 17 538
imp 12760 89
imp 414 12761
imp 12762 89
imp 12763 89
all 12764
= 169 310
imp 12766 89
all 12767
imp 12768 89
imp 12769 303
all 12770
all 12771
* 3793 5
s 12773
= 385 12774
imp 12775 89
all 12776
imp 12777 89
* 1 12774
+ 12779 112
= 17 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12778 12785
imp 12786 89
imp 12787 89
imp 12772 12788
imp 12789 89
imp 12790 89
imp 263 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
= 5 793
imp 12800 89
imp 5228 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 12799 12806
spec 1412 17 2155
spec 12807 5 12808
mp 12740 12809 2155
= 17 793
imp 12811 89
imp 5228 12812
imp 12813 89
imp 12814 89
all 12815
= 347 12774
imp 12817 89
all 12818
imp 12819 89
+ 12779 127
= 17 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12820 12826
imp 12827 89
imp 12828 89
imp 12772 12829
imp 12830 89
imp 12831 89
imp 263 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
= 169 1047
imp 12841 89
all 12842
imp 12843 89
imp 12844 303
all 12845
all 12846
* 3860 5
s 12848
= 385 12849
imp 12850 89
all 12851
imp 12852 89
* 1 12849
+ 12854 112
= 17 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12853 12860
imp 12861 89
imp 12862 89
imp 12847 12863
imp 12864 89
imp 12865 89
imp 263 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
= 5 8661
imp 12875 89
imp 5514 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12874 12881
spec 1412 112 2155
spec 12882 5 12883
mp 12840 12884 2155
= 9785 1
mp 12811 2155 2155
intro 12887
intro 12888
mp 12813 2155 12889
intro 12890
dne 12891
subst 2640 17 793 12892 2643
= 9785 8661
imp 5514 2156
imp 337 12895
imp 5614 104
imp 1820 12897
all 12898
spec 12899 5 2155
spec 12896 1 12900
= 112 790
imp 12902 89
imp 376 12903
mp 376 2155 2155
intro 12905
intro 12906
mp 12904 2155 12907
intro 12908
dne 12909
mp 376 12901 12910
mp 5228 2155 2155
intro 12912
intro 12913
mp 12813 2155 12914
intro 12915
dne 12916
mp 5228 12911 12917
refl 790
law 12919
subst 12894 5 1 12918 12920
subst 12886 793 17 12893 12921
mp 12902 2155 2155
intro 12923
intro 12924
mp 12904 2155 12925
intro 12926
dne 12927
subst 7670 790 17 12922 12928
mp 6616 2155 12929
intro 12930
gen 12931
mp 12816 12885 12932
intro 12933
dne 12934
mp 37 2155 12935
intro 12936
gen 12937
mp 12765 12810 12938
intro 12939
dne 12940
intro 12941
intro 12942
gen 12943
gen 12944
intro 12945
gen 12946
mp 12746 12759 12947
mp 1442 12716 12948
intro 12949
imp 12765 89
= 112 793
imp 12952 89
imp 5228 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
s 9785
= 7 12959
imp 12960 89
all 12961
imp 12962 89
* 1 12959
+ 12964 5
= 112 12965
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 12963 12970
imp 12971 89
imp 12972 89
all 12973
= 245 276
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 274 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
all 12984
spec 570 5 2155
spec 12985 1 12986
spec 568 112 12987
= 127 8661
imp 12989 89
imp 5514 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
spec 12993 1 2155
= 127 256
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 254 13001
imp 13002 89
= 386 276
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 274 13008
imp 13009 89
= 386 295
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 293 13015
imp 13016 89
imp 13010 13017
imp 380 13018
all 13019
all 13020
= 169 389
imp 13022 89
all 13023
imp 13024 89
+ 394 17
= 127 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13025 13031
imp 13032 89
imp 13033 89
imp 13021 13034
imp 13035 89
imp 13036 89
imp 13003 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
spec 5226 17 2155
s 9810
= 248 13044
imp 13045 89
all 13046
imp 13047 89
* 1 13044
+ 13049 51
= 112 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13048 13055
imp 13056 89
* 287 127
s 13058
= 286 13059
imp 13060 89
all 13061
imp 13062 89
* 1 13059
+ 13064 284
= 245 13065
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 13063 13070
imp 13071 89
imp 966 13072
imp 1372 13073
all 13074
all 13075
imp 13076 12973
imp 13077 89
imp 13078 89
imp 13057 13079
imp 13080 89
spec 13040 5 2155
mp 13057 2155 2155
= 7 614
imp 13084 89
all 13085
imp 13086 89
* 1 614
+ 13088 5
= 386 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13087 13094
imp 13095 89
+ 12559 1
* 3101 245
s 13098
= 13097 13099
imp 13100 89
all 13101
imp 13102 89
* 1 13099
+ 13104 12558
= 386 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 13103 13110
imp 13111 89
imp 13096 13112
imp 5060 13113
* 287 386
s 13115
= 286 13116
imp 13117 89
all 13118
imp 13119 89
* 1 13116
+ 13121 284
= 348 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13120 13127
imp 13128 89
imp 756 13129
imp 12844 13130
all 13131
spec 13132 5 2155
spec 13114 1 13133
= 5305 349
imp 13135 89
all 13136
imp 13137 89
= 5404 5
imp 13139 89
all 13140
imp 13141 89
imp 13142 2290
imp 5029 13143
imp 108 2613
imp 2167 13145
all 13146
spec 125 6 2155
spec 13147 386 13148
spec 13144 387 13149
mp 1372 13150 2155
spec 102 386 2155
mp 13138 13151 13152
mp 8473 13134 13153
mp 966 13154 2155
intro 13155
intro 13156
gen 13157
gen 13158
mp 13076 2155 13159
mp 12972 13160 2155
intro 13161
mp 13078 13083 13162
intro 13163
mp 13081 13082 13164
intro 13165
mp 13042 13043 13166
intro 13167
mp 5228 2155 13168
+ 1377 1
* 1643 17
s 13171
= 13170 13172
imp 13173 89
all 13174
imp 13175 89
* 1 13172
+ 13177 1376
= 112 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
= 347 13172
imp 13186 89
all 13187
imp 13188 89
+ 13177 127
= 112 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
* 3793 112
s 13198
= 308 13199
imp 13200 89
all 13201
imp 13202 89
* 1 13199
+ 13204 245
= 127 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 13203 13210
imp 13211 89
= 7 13199
imp 13213 89
all 13214
imp 13215 89
+ 13204 5
= 127 13217
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13216 13222
imp 13223 89
imp 13224 7670
imp 13212 13225
* 3860 127
s 13227
= 169 13228
imp 13229 89
all 13230
imp 13231 89
* 1 13228
+ 13233 17
= 245 13234
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 13232 13239
imp 13240 89
= 7 13228
imp 13242 89
all 13243
imp 13244 89
+ 13233 5
= 245 13246
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13245 13251
imp 13252 89
imp 13253 104
imp 13241 13254
all 13255
= 169 614
imp 13257 89
all 13258
imp 13259 89
+ 13088 17
= 386 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13260 13266
imp 13267 89
imp 13096 104
imp 13268 13269
all 13270
all 13271
= 348 692
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 690 13277
imp 13278 89
= 348 839
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 838 13284
imp 13285 89
imp 13286 104
imp 13279 13287
all 13288
all 13289
all 13290
spec 852 17 2155
spec 13291 5 13292
spec 13272 346 13293
spec 13256 112 13294
spec 13226 793 13295
mp 13197 13296 2155
= 308 307
imp 13298 89
all 13299
imp 13300 89
= 2524 387
imp 13302 89
all 13303
imp 13304 89
s 9788
= 7 13306
imp 13307 89
all 13308
imp 13309 89
* 1 13306
+ 13311 5
= 127 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13310 13317
imp 13318 89
+ 389 1
= 13320 13199
imp 13321 89
all 13322
imp 13323 89
+ 13204 388
= 127 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13324 13330
imp 13331 89
imp 13319 13332
imp 13305 13333
imp 8473 13073
all 13335
spec 13336 127 2155
spec 13334 1 13337
spec 92 346 2155
mp 13301 13338 13339
mp 12972 13340 2155
mp 13185 13297 13341
mp 12952 13169 13342
intro 13343
mp 12955 12996 13344
intro 13345
mp 12995 2155 13346
intro 13347
gen 13348
mp 12974 12988 13349
intro 13350
dne 13351
intro 13352
mp 1356 2155 2155
intro 13354
intro 13355
mp 1358 2155 13356
intro 13357
dne 13358
mp 1356 13353 13359
intro 13360
mp 998 2155 2155
intro 13362
intro 13363
mp 1358 2155 13364
intro 13365
dne 13366
mp 998 13361 13367
intro 13368
mp 1359 2155 2155
intro 13370
intro 13371
mp 1361 2155 13372
intro 13373
dne 13374
mp 1359 13369 13375
intro 13376
mp 263 2155 2155
intro 13378
intro 13379
mp 1361 2155 13380
intro 13381
dne 13382
mp 263 13377 13383
intro 13384
mp 1362 13385 2155
mp 12958 2155 13386
intro 13387
gen 13388
mp 1364 2155 13389
intro 13390
dne 13391
mp 12951 2155 13392
intro 13393
gen 13394
mp 1367 2155 13395
intro 13396
dne 13397
intro 13398
gen 13399
gen 13400
mp 1413 12950 13401
intro 13402
= 5 51
= 17 51
= 347 13044
imp 13406 89
all 13407
imp 13408 89
+ 13049 127
= 112 13410
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 13409 13415
imp 13416 89
= 7 13044
imp 13418 89
all 13419
imp 13420 89
+ 13049 5
= 112 13422
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 13421 13427
imp 13428 89
imp 13429 4657
imp 13417 13430
s 9813
= 169 13432
imp 13433 89
all 13434
imp 13435 89
* 1 13432
+ 13437 17
= 127 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13436 13443
imp 13444 89
= 7 13432
imp 13446 89
all 13447
imp 13448 89
+ 13437 5
= 127 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13449 13455
imp 13456 89
imp 13457 104
imp 13445 13458
all 13459
= 386 692
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 690 13465
imp 13466 89
= 386 839
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 838 13472
imp 13473 89
imp 13474 104
imp 13467 13475
all 13476
all 13477
all 13478
spec 852 5 2155
spec 13479 1 13480
spec 850 0 13481
spec 13460 17 13482
spec 13431 51 13483
mp 1329 13484 2155
mp 263 13485 2155
intro 13486
mp 1329 2155 2155
intro 13488
intro 13489
mp 1331 2155 13490
intro 13491
dne 13492
mp 1329 13487 13493
intro 13494
mp 454 2155 2155
intro 13496
intro 13497
mp 1331 2155 13498
intro 13499
dne 13500
mp 454 13495 13501
intro 13502
mp 1332 2155 2155
intro 13504
intro 13505
mp 1334 2155 13506
intro 13507
dne 13508
mp 1332 13503 13509
intro 13510
mp 1334 2155 13380
intro 13512
dne 13513
mp 263 13511 13514
intro 13515
mp 1335 13516 2155
mp 13405 2155 13517
intro 13518
gen 13519
mp 1337 2155 13520
intro 13521
dne 13522
mp 13404 2155 13523
intro 13524
gen 13525
mp 1340 2155 13526
intro 13527
dne 13528
intro 13529
gen 13530
mp 1344 13403 13531
intro 13532
imp 451 1235
= 1237 245
imp 337 1295
imp 13536 89
imp 13537 89
imp 13535 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 2251 13552
imp 13553 89
imp 13534 13554
imp 13555 89
* 55 51
= 13557 1
+ 0 5
= 13559 5
= 3592 17
= 13557 5
imp 13562 2681
imp 1402 13563
imp 466 13564
imp 1437 13565
imp 13561 13566
= 1237 112
imp 2710 1235
imp 1796 1295
imp 13570 89
imp 13571 89
imp 2716 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 2715 13586
imp 13587 89
imp 13569 13588
imp 13589 89
imp 1288 13590
imp 414 13591
imp 1286 13592
imp 7361 13593
imp 13568 13594
all 13595
= 3467 127
imp 2768 1235
imp 1503 1295
imp 13599 89
imp 13600 89
imp 2774 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 2773 13615
imp 13616 89
imp 13598 13617
imp 13618 89
imp 1288 13619
imp 5228 13620
imp 1286 13621
imp 1262 13622
imp 13597 13623
all 13624
all 13625
= 2524 0
imp 13627 89
all 13628
imp 13629 89
imp 13630 1235
= 2 386
imp 13632 89
all 13633
imp 13634 89
= 1237 338
imp 2558 1295
imp 13637 89
imp 13638 89
imp 13636 13639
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
imp 13635 13653
imp 13654 89
imp 13631 13655
imp 13656 89
imp 1288 13657
imp 414 13658
imp 1286 13659
imp 337 13660
imp 13535 13661
all 13662
all 13663
all 13664
= 1101 0
imp 13666 89
all 13667
imp 13668 89
imp 13669 1106
= 2 348
imp 13671 89
all 13672
imp 13673 89
= 1237 264
imp 1286 1194
imp 13676 89
imp 13677 89
imp 1151 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13674 13695
imp 13696 89
imp 13670 13697
imp 13698 89
imp 1100 13699
imp 414 13700
imp 1286 13701
imp 1074 13702
imp 2660 13703
all 13704
all 13705
all 13706
all 13707
spec 7575 0 7576
spec 13708 51 13709
spec 13665 5 13710
spec 13626 1 13711
spec 13596 51 13712
spec 13567 1 13713
spec 3 5 2155
mp 13560 13714 13715
mp 991 13716 2155
mp 466 13717 2155
mp 991 13718 2155
* 249 51
= 13720 1
= 13720 52
refl 13557
law 13723
subst 13722 55 1 11651 13724
subst 13721 52 1 7592 13725
mp 13558 13719 13726
mp 13556 2155 13727
intro 13728
gen 13729
mp 1034 7290 13730
intro 13731
dne 13732
gen 13733
mp 1317 13533 13734
intro 13735
spec 181 386 2155
= 5305 5
imp 13738 89
all 13739
imp 13740 89
= 3644 5
imp 13742 89
all 13743
imp 13744 89
imp 13741 13745
imp 5302 13746
= 4224 17
imp 13748 89
all 13749
imp 13750 89
= 4224 5
imp 13752 89
all 13753
imp 13754 89
imp 108 13755
imp 13751 13756
all 13757
spec 125 387 2155
spec 13758 245 13759
spec 13747 386 13760
mp 1105 13761 2155
mp 1112 13762 12284
mp 7495 13737 13763
intro 13764
dne 13765
intro 13766
mp 1107 2155 13767
imp 5614 3346
imp 13769 89
imp 13770 89
imp 2471 13771
imp 13772 89
imp 13773 89
imp 2558 13774
imp 13775 89
imp 13776 89
imp 5590 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
spec 1212 112 2155
imp 5515 89
imp 5514 13790
imp 13791 89
imp 13792 89
imp 1538 13793
imp 13794 89
imp 13795 89
imp 5490 13796
imp 13797 89
imp 13798 89
imp 5466 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
spec 13786 17 2155
imp 5392 89
imp 5228 13809
imp 13810 89
imp 13811 89
imp 1074 13812
imp 13813 89
imp 13814 89
imp 5390 13815
imp 13816 89
imp 13817 89
imp 5366 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
spec 13805 5 2155
spec 13821 1 2155
mp 1038 2155 2155
mp 1074 2155 2155
mp 1098 2155 2155
mp 1100 12622 2155
intro 13829
mp 1617 13828 13830
intro 13831
mp 1734 13827 13832
intro 13833
mp 1737 13826 13834
intro 13835
mp 1740 13825 13836
intro 13837
mp 13823 13824 13838
intro 13839
mp 13807 13808 13840
intro 13841
mp 13788 13789 13842
intro 13843
intro 13844
mp 1215 13768 13845
intro 13846
intro 13847
intro 13848
intro 13849
intro 13850
intro 13851
gen 13852
gen 13853
gen 13854
gen 13855
gen 13856
gen 13857
gen 13858
mp 1230 13736 13859
intro 13860
imp 1368 89
all 13862
imp 13863 89
imp 1035 13864
all 13865
imp 1341 89
all 13867
imp 13868 89
ind 1035
spec 13867 51 2155
mp 466 13871 2155
intro 13872
mp 13869 13870 13873
imp 8503 89
all 13875
imp 13876 89
spec 13875 58 2155
* 307 112
s 13879
+ 13880 1
= 13881 8478
imp 13882 89
all 13883
imp 13884 89
+ 8483 13879
= 17 13886
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 13885 13891
imp 13892 89
imp 13893 89
imp 8476 13894
imp 13895 89
imp 13896 89
imp 263 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 1402 13905
spec 1031 5 2155
spec 13906 1 13907
mp 991 13908 2155
mp 1029 13878 13909
intro 13910
mp 13877 2155 13911
intro 13912
gen 13913
mp 1034 2155 13914
intro 13915
dne 13916
intro 13917
gen 13918
mp 13866 13874 13919
mp 1036 13861 13920
intro 13921
* 307 127
s 13923
+ 13924 1
= 13925 8478
imp 13926 89
all 13927
imp 13928 89
+ 8483 13923
= 17 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13929 13935
imp 13936 89
imp 13937 89
imp 8476 13938
imp 13939 89
imp 13940 89
imp 263 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
* 387 245
s 13950
+ 13951 1
= 13952 12774
imp 13953 89
all 13954
imp 13955 89
+ 12779 13950
= 17 13957
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
imp 13956 13962
imp 13963 89
imp 13964 89
imp 12772 13965
imp 13966 89
imp 13967 89
imp 263 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
= 7 611
imp 13977 89
all 13978
imp 13979 89
* 1 611
+ 13981 5
= 386 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13980 13987
imp 13988 89
imp 13989 283
imp 12769 13990
all 13991
all 13992
imp 13993 89
imp 13964 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 756 283
imp 12844 14002
all 14003
all 14004
imp 14005 89
imp 12862 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
* 384 17
= 338 912
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 910 14020
imp 14021 89
imp 14022 283
imp 904 14023
all 14024
all 14025
imp 14026 89
imp 900 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
all 14035
all 14036
spec 935 5 2155
spec 14037 1 14038
spec 933 384 14039
spec 14014 14015 14040
* 349 386
s 14042
+ 14043 1
= 14044 12849
imp 14045 89
all 14046
imp 14047 89
+ 12854 14042
= 17 14049
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14048 14054
imp 14055 89
imp 14056 89
imp 12847 14057
imp 14058 89
imp 14059 89
imp 263 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
* 310 348
s 14069
+ 14070 1
= 14071 3021
imp 14072 89
all 14073
imp 14074 89
+ 3026 14069
= 17 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
imp 14083 89
imp 3018 14084
imp 14085 89
imp 14086 89
imp 263 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
= 112 256
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 254 14100
imp 14101 89
= 245 295
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
imp 293 14107
imp 14108 89
imp 12981 14109
imp 12844 14110
all 14111
all 14112
= 112 14049
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 14048 14118
imp 14119 89
imp 14120 89
imp 14113 14121
imp 14122 89
imp 14123 89
imp 14102 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
spec 14093 5 2155
spec 14127 1 2155
= 248 13432
imp 14132 89
all 14133
imp 14134 89
+ 13437 51
= 127 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
= 467 387
imp 14144 89
all 14145
imp 14146 89
= 467 349
imp 14148 89
all 14149
imp 14150 89
* 51 127
s 14152
= 7 14153
imp 14154 89
all 14155
imp 14156 89
* 1 14153
+ 14158 5
= 245 14159
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 14157 14164
imp 14165 89
imp 14166 13429
imp 14151 14167
spec 13992 0 2155
spec 14168 51 14169
spec 471 245 2155
mp 14147 14170 14171
mp 14143 14172 2155
mp 263 2155 14173
= 5 348
imp 14175 89
* 287 245
s 14177
= 286 14178
imp 14179 89
all 14180
imp 14181 89
* 1 14178
+ 14183 284
= 386 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14182 14189
imp 14190 89
= 3001 310
imp 14192 89
all 14193
imp 14194 89
= 3102 1047
imp 14196 89
all 14197
imp 14198 89
* 3101 386
s 14200
= 7 14201
imp 14202 89
all 14203
imp 14204 89
* 1 14201
+ 14206 5
= 348 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14205 14212
imp 14213 89
* 3101 127
s 14215
= 7 14216
imp 14217 89
all 14218
imp 14219 89
* 1 14216
+ 14221 5
= 245 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14220 14227
imp 14228 89
imp 14214 14229
imp 14199 14230
imp 919 13989
imp 3015 14232
all 14233
spec 14234 6 2155
spec 14231 58 14235
= 3102 6
imp 14237 89
all 14238
imp 14239 89
imp 2290 14240
spec 175 6 2155
spec 14241 348 14242
mp 380 14243 2155
mp 14195 14236 14244
= 385 338
imp 14246 89
all 14247
imp 14248 89
* 384 386
s 14250
= 7 14251
imp 14252 89
all 14253
imp 14254 89
* 1 14251
+ 14256 5
= 348 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14255 14262
imp 14263 89
= 13097 14201
imp 14265 89
all 14266
imp 14267 89
+ 14206 12558
= 348 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 14268 14274
imp 14275 89
imp 14264 14276
imp 14249 14277
* 287 348
s 14279
= 286 14280
imp 14281 89
all 14282
imp 14283 89
* 1 14280
+ 14285 284
= 309 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14284 14291
imp 14292 89
imp 919 14293
imp 268 14294
all 14295
spec 14296 5 2155
spec 14278 1 14297
mp 380 14298 2155
all 14234
imp 1917 952
all 14301
all 14302
= 385 1047
imp 14304 89
all 14305
imp 14306 89
imp 846 14264
imp 14307 14308
imp 14303 14309
* 168 338
s 14311
= 7 14312
imp 14313 89
all 14314
imp 14315 89
* 1 14312
+ 14317 5
= 264 14318
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 14316 14323
imp 14324 89
imp 14325 919
imp 1583 14326
all 14327
all 14328
imp 13989 919
imp 3015 14330
imp 14329 14331
all 14332
* 168 264
s 14334
= 7 14335
imp 14336 89
all 14337
imp 14338 89
* 1 14335
+ 14340 5
= 1039 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14339 14346
imp 14347 89
imp 14348 951
imp 741 14349
all 14350
all 14351
imp 756 951
imp 959 14353
imp 14352 14354
all 14355
all 14356
* 168 1039
s 14358
= 7 14359
imp 14360 89
all 14361
imp 14362 89
* 1 14359
+ 14364 5
= 1160 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14363 14370
imp 14371 89
= 264 749
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 747 14377
imp 14378 89
imp 14372 14379
imp 741 14380
all 14381
all 14382
= 309 865
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 863 14388
imp 14389 89
imp 14390 14325
imp 959 14391
imp 14383 14392
all 14393
all 14394
all 14395
* 168 1160
s 14397
= 7 14398
imp 14399 89
all 14400
imp 14401 89
* 1 14398
+ 14403 5
= 1123 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14402 14409
imp 14410 89
imp 14411 756
imp 741 14412
all 14413
all 14414
imp 966 14348
imp 959 14416
imp 14415 14417
all 14418
all 14419
all 14420
all 14421
= 1152 944
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 942 14427
imp 14428 89
imp 14429 756
imp 741 14430
all 14431
all 14432
= 1160 749
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 747 14438
imp 14439 89
imp 966 14440
imp 959 14441
imp 14433 14442
all 14443
all 14444
all 14445
all 14446
all 14447
spec 975 245 2155
spec 14448 127 14449
spec 14422 112 14450
spec 14396 17 14451
spec 14357 349 14452
spec 14333 5 14453
spec 14310 1 14454
mp 14300 14455 2155
mp 12769 14456 2155
mp 283 14457 2155
mp 13989 14299 14458
mp 14191 14245 14459
intro 14460
imp 2156 89
imp 14462 2290
imp 121 14463
spec 210 5 2155
spec 14464 348 14465
spec 3718 348 3719
mp 12769 14467 2155
mp 3643 14466 14468
mp 14176 14469 2155
mp 380 14461 14470
mp 302 2155 14471
intro 14472
* 6 17
s 14474
+ 14475 1
s 6
* 14477 127
s 14478
= 14476 14479
imp 14480 89
all 14481
imp 14482 89
* 1 14479
+ 14484 14474
= 245 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14483 14490
imp 14491 89
subst 7039 5 348 2155 7119
+ 1049 1
* 1921 127
s 14495
= 14494 14496
imp 14497 89
all 14498
imp 14499 89
* 1 14496
+ 14501 1048
= 245 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14500 14507
imp 14508 89
= 7 8667
imp 14510 89
all 14511
imp 14512 89
* 1 8667
+ 14514 5
= 127 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14513 14520
imp 14521 89
= 1101 8667
imp 14523 89
all 14524
imp 14525 89
+ 14514 348
= 127 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14526 14532
imp 14533 89
= 3644 8694
imp 14535 89
all 14536
imp 14537 89
* 1 8694
+ 14539 309
= 245 14540
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 14538 14545
imp 14546 89
= 7 8694
imp 14548 89
all 14549
imp 14550 89
+ 14539 5
= 245 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14551 14557
imp 14558 89
imp 14559 12368
imp 14547 14560
= 169 8721
imp 14562 89
all 14563
imp 14564 89
* 1 8721
+ 14566 17
= 386 14567
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14565 14572
imp 14573 89
= 7 8721
imp 14575 89
all 14576
imp 14577 89
+ 14566 5
= 386 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14578 14584
imp 14585 89
imp 14586 104
imp 14574 14587
all 14588
= 169 14251
imp 14590 89
all 14591
imp 14592 89
+ 14256 17
= 348 14594
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
imp 14593 14599
imp 14600 89
imp 14264 104
imp 14601 14602
all 14603
all 14604
= 309 692
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 690 14610
imp 14611 89
= 309 839
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 838 14617
imp 14618 89
imp 14619 104
imp 14612 14620
all 14621
all 14622
all 14623
spec 852 112 2155
spec 14624 17 14625
spec 14605 348 14626
spec 14589 386 14627
spec 14561 1 14628
* 310 245
s 14630
= 1101 14631
imp 14632 89
all 14633
imp 14634 89
* 1 14631
+ 14636 348
= 386 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14635 14642
imp 14643 89
= 3644 310
imp 14645 89
all 14646
imp 14647 89
= 4224 1047
imp 14649 89
all 14650
imp 14651 89
* 1047 386
s 14653
= 7 14654
imp 14655 89
all 14656
imp 14657 89
* 1 14654
+ 14659 5
= 348 14660
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 14658 14665
imp 14666 89
imp 14667 14559
imp 14652 14668
spec 14234 348 2155
spec 14669 386 14670
spec 92 349 2155
mp 14648 14671 14672
mp 14644 14673 2155
mp 14534 14629 14674
= 169 655
imp 14676 89
all 14677
imp 14678 89
* 1 655
+ 14680 17
= 245 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14679 14686
imp 14687 89
subst 14688 5 348 2155 2155
mp 14522 14675 14689
subst 14509 386 1 14690 2155
subst 14492 348 5 14493 14691
mp 302 2155 14692
intro 14693
mp 14176 14473 14694
intro 14695
dne 14696
intro 14697
intro 14698
gen 14699
gen 14700
mp 12772 2155 14701
mp 13964 14702 2155
intro 14703
mp 13967 14174 14704
intro 14705
mp 13970 14131 14706
intro 14707
mp 14129 14130 14708
intro 14709
intro 14710
mp 13993 2155 2155
intro 14712
intro 14713
mp 13995 2155 14714
intro 14715
dne 14716
mp 13993 14711 14717
intro 14718
mp 13964 2155 2155
intro 14720
intro 14721
mp 13995 2155 14722
intro 14723
dne 14724
mp 13964 14719 14725
intro 14726
mp 13996 14727 2155
mp 14095 2155 14728
intro 14729
gen 14730
mp 13998 2155 14731
intro 14732
dne 14733
mp 14068 2155 14734
intro 14735
gen 14736
mp 14001 14041 14737
intro 14738
dne 14739
intro 14740
mp 900 2155 2155
intro 14742
intro 14743
mp 981 2155 14744
intro 14745
dne 14746
mp 900 14741 14747
intro 14748
mp 979 2155 2155
intro 14750
intro 14751
mp 981 2155 14752
intro 14753
dne 14754
mp 979 14749 14755
intro 14756
mp 982 2155 2155
intro 14758
intro 14759
mp 984 2155 14760
intro 14761
dne 14762
mp 982 14757 14763
intro 14764
mp 984 2155 13380
intro 14766
dne 14767
mp 263 14765 14768
intro 14769
mp 985 14770 2155
mp 13976 2155 14771
intro 14772
gen 14773
mp 987 2155 14774
intro 14775
dne 14776
mp 13949 2155 14777
intro 14778
gen 14779
mp 990 2155 14780
intro 14781
dne 14782
intro 14783
gen 14784
gen 14785
mp 1032 13922 14786
intro 14787
* 384 348
s 14789
= 7 14790
imp 14791 89
all 14792
imp 14793 89
* 1 14790
+ 14795 5
= 309 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14794 14801
imp 14802 89
imp 14803 89
all 14804
imp 951 89
all 14806
imp 14807 89
= 264 276
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 274 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
all 14818
spec 570 386 2155
spec 14819 245 14820
spec 14808 5 14821
= 169 14790
imp 14823 89
all 14824
imp 14825 89
+ 14795 17
= 309 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14826 14832
imp 14833 89
* 346 309
s 14835
= 7 14836
imp 14837 89
all 14838
imp 14839 89
* 1 14836
+ 14841 5
= 338 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 14840 14847
imp 14848 89
* 346 386
s 14850
= 169 14851
imp 14852 89
all 14853
imp 14854 89
* 1 14851
+ 14856 17
= 348 14857
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14855 14862
imp 14863 89
= 7 14851
imp 14865 89
all 14866
imp 14867 89
+ 14856 5
= 348 14869
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
imp 14868 14874
imp 14875 89
imp 14876 104
imp 14864 14877
* 307 348
s 14879
= 169 14880
imp 14881 89
all 14882
imp 14883 89
* 1 14880
+ 14885 17
= 309 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 14884 14891
imp 14892 89
= 7 14880
imp 14894 89
all 14895
imp 14896 89
+ 14885 5
= 309 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14897 14903
imp 14904 89
imp 14905 104
imp 14893 14906
all 14907
* 384 309
s 14909
= 169 14910
imp 14911 89
all 14912
imp 14913 89
* 1 14910
+ 14915 17
= 338 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14914 14921
imp 14922 89
= 7 14910
imp 14924 89
all 14925
imp 14926 89
+ 14915 5
= 338 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14927 14933
imp 14934 89
imp 14935 104
imp 14923 14936
all 14937
all 14938
= 264 692
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 690 14944
imp 14945 89
= 264 839
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 838 14951
imp 14952 89
imp 14953 104
imp 14946 14954
all 14955
all 14956
all 14957
spec 852 245 2155
spec 14958 127 14959
spec 14939 17 14960
spec 14908 1 14961
spec 14878 5 14962
imp 14849 14876
imp 1577 14964
imp 904 14326
all 14966
spec 14967 17 2155
spec 14965 1 14968
mp 1911 14969 2155
mp 14803 14970 2155
mp 13096 14963 14971
mp 13268 14972 2155
subst 14849 1 5 14973 2155
mp 14834 2155 14974
intro 14975
gen 14976
mp 14805 14822 14977
intro 14978
dne 14979
intro 14980
intro 14981
intro 14982
gen 14983
gen 14984
gen 14985
gen 14986
gen 14987
gen 14988
gen 14989
mp 976 14788 14990
intro 14991
imp 598 519
imp 480 14993
all 14994
+ 245 17
+ 14996 1
= 14997 5
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14995 15002
imp 15003 89
imp 15004 89
imp 480 15005
imp 15006 89
imp 15007 89
all 15008
+ 1771 1
= 15010 5
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 522 15015
imp 15016 89
imp 15017 89
imp 480 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
spec 532 113 2155
spec 15023 5 15024
imp 951 283
imp 1372 15026
all 15027
all 15028
imp 15029 89
imp 1425 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 919 872
imp 904 15039
all 15040
all 15041
imp 15042 89
all 15043
imp 6629 519
imp 480 15045
all 15046
imp 951 872
imp 1372 15048
all 15049
all 15050
imp 15051 89
all 15052
imp 15053 89
imp 3325 15054
imp 15047 15055
imp 480 15056
imp 14325 872
imp 741 15058
all 15059
all 15060
imp 15061 89
all 15062
imp 15063 89
imp 13741 15064
imp 522 15065
imp 480 15066
all 15067
= 1039 749
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 747 15073
imp 15074 89
imp 15075 872
imp 741 15076
all 15077
all 15078
imp 15079 89
all 15080
imp 15081 89
imp 13142 15082
imp 522 15083
imp 480 15084
all 15085
all 15086
spec 885 127 2155
spec 15087 112 15088
spec 15068 17 15089
spec 15057 1 15090
mp 480 15091 2155
mp 14995 15092 2155
= 2441 14996
imp 15094 89
all 15095
imp 15096 89
= 1108 1771
imp 15098 89
all 15099
imp 15100 89
imp 15014 3325
imp 15101 15102
= 5305 17
imp 15104 89
all 15105
imp 15106 89
imp 108 13741
imp 15107 15108
all 15109
spec 125 127 2155
spec 15110 5164 15111
spec 15103 1 15112
= 5164 5164
spec 15095 5 2155
refl 5164
law 15116
mp 15114 15115 15117
intro 15118
mp 15097 15113 15119
mp 15001 15120 2155
mp 2987 15093 15121
imp 14325 283
imp 380 15123
all 15124
all 15125
imp 15126 89
imp 7349 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
= 347 13880
imp 15136 89
all 15137
imp 15138 89
* 1 13880
+ 15140 127
= 5 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15139 15146
imp 15147 89
= 127 13982
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 13980 15153
imp 15154 89
= 112 13982
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
imp 13980 15160
imp 15161 89
imp 15155 15162
imp 1372 15163
all 15164
all 15165
imp 15166 89
imp 15148 15167
imp 15168 89
imp 15169 89
all 15170
imp 6629 646
imp 480 15172
all 15173
= 8 386
imp 15175 89
all 15176
imp 15177 89
imp 15178 727
imp 480 15179
all 15180
* 387 127
s 15182
= 169 15183
imp 15184 89
all 15185
imp 15186 89
* 1 15183
+ 15188 17
= 5 15189
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 15187 15194
imp 15195 89
= 245 749
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 747 15201
imp 15202 89
imp 15203 763
imp 380 15204
all 15205
all 15206
imp 15207 89
imp 15196 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 515 15213
imp 15181 15214
imp 723 15215
imp 515 602
imp 480 15217
all 15218
= 5 13261
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 13260 15224
imp 15225 89
= 386 912
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 910 15231
imp 15232 89
= 112 912
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 910 15238
imp 15239 89
imp 15233 15240
imp 741 15241
all 15242
all 15243
imp 15244 89
imp 15226 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 598 15250
imp 15219 15251
imp 594 15252
all 15253
spec 779 1 2155
spec 778 5 15255
spec 15254 112 15256
spec 15216 17 15257
mp 476 15258 2155
mp 15174 15259 2155
= 15010 17
imp 15261 89
all 15262
imp 15263 89
= 113 1771
imp 15265 89
all 15266
imp 15267 89
= 128 6737
imp 15269 89
all 15270
imp 15271 89
+ 6737 1
= 15273 5
imp 15274 89
all 15275
imp 15276 89
imp 15277 857
imp 15272 15278
= 2441 17
imp 15280 89
all 15281
imp 15282 89
imp 108 2987
imp 15283 15284
all 15285
spec 125 17 2155
spec 15286 14996 15287
spec 15279 5 15288
= 3556 14996
spec 15266 245 2155
= 113 3582
spec 15 17 2155
spec 15292 245 15293
mp 15290 15291 15294
intro 15295
mp 15268 15289 15296
mp 15264 15297 2155
mp 117 15260 15298
= 2524 351
imp 15300 89
all 15301
imp 15302 89
+ 356 386
= 17 15304
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 15303 15309
imp 15310 89
imp 14348 283
imp 342 15312
all 15313
all 15314
imp 15315 89
imp 15311 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
spec 15322 1 2155
imp 951 15162
imp 1372 15326
all 15327
all 15328
imp 15329 89
imp 15148 15330
imp 15331 89
spec 15130 17 2155
mp 15148 2155 2155
= 245 14257
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 14255 15339
imp 15340 89
= 127 14257
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 14255 15346
imp 15347 89
imp 15341 15348
imp 5029 15349
= 245 912
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 910 15355
imp 15356 89
imp 15233 15357
imp 342 15358
all 15359
spec 15360 5 2155
spec 15350 1 15361
mp 1372 15362 2155
* 384 338
s 15364
= 7 15365
imp 15366 89
all 15367
imp 15368 89
* 1 15365
+ 15370 5
= 264 15371
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 15369 15376
imp 15377 89
imp 15378 15341
imp 5029 15379
imp 14348 15233
imp 342 15381
all 15382
spec 15383 5 2155
spec 15380 1 15384
mp 1372 15385 2155
mp 951 15386 2155
mp 15155 15363 15387
intro 15388
intro 15389
gen 15390
gen 15391
mp 15329 15334 15392
intro 15393
mp 15332 15333 15394
intro 15395
mp 15132 15325 15396
intro 15397
intro 15398
mp 15166 2155 2155
intro 15400
intro 15401
mp 15168 2155 15402
intro 15403
dne 15404
mp 15166 15399 15405
intro 15406
intro 15334
intro 15408
mp 15168 2155 15409
intro 15410
dne 15411
mp 15148 15407 15412
intro 15413
mp 15169 15414 2155
mp 15324 2155 15415
intro 15416
gen 15417
mp 15171 15299 15418
intro 15419
dne 15420
mp 15135 2155 15421
intro 15422
gen 15423
mp 15044 15122 15424
intro 15425
dne 15426
intro 15427
mp 15001 2155 2155
intro 15429
intro 15430
mp 15003 2155 15431
intro 15432
dne 15433
mp 15001 15428 15434
intro 15435
mp 14995 2155 2155
intro 15437
intro 15438
mp 15003 2155 15439
intro 15440
dne 15441
mp 14995 15436 15442
intro 15443
mp 15004 2155 2155
intro 15445
intro 15446
mp 15006 2155 15447
intro 15448
dne 15449
mp 15004 15444 15450
intro 15451
mp 480 2155 2155
intro 15453
intro 15454
mp 15006 2155 15455
intro 15456
dne 15457
mp 480 15452 15458
intro 15459
mp 15007 15460 2155
mp 15038 2155 15461
intro 15462
gen 15463
mp 15009 15025 15464
intro 15465
dne 15466
gen 15467
gen 15468
gen 15469
gen 15470
mp 936 14992 15471
intro 15472
imp 919 15162
imp 2886 15474
all 15475
all 15476
imp 15477 89
all 15478
imp 15479 89
imp 515 15480
all 15481
spec 15481 5 2155
spec 92 5 2155
mp 7299 15483 15484
intro 15485
= 169 346
imp 15487 89
all 15488
imp 15489 89
imp 15490 15474
all 15491
all 15492
imp 15493 89
all 15494
imp 15495 89
imp 653 15496
imp 15481 15497
all 15498
imp 451 873
all 15500
all 15501
imp 15502 89
all 15503
imp 15504 89
imp 2251 15505
ind 15481
= 0 276
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 274 15512
imp 15513 89
imp 13989 15514
imp 451 15515
all 15516
all 15517
spec 15503 0 2155
spec 181 5 2155
imp 97 2290
imp 2654 15521
spec 13147 0 13148
spec 15522 5 15523
mp 451 15524 2155
mp 2251 15525 2258
mp 7294 15520 15526
intro 15527
dne 15528
intro 15529
intro 15530
gen 15531
gen 15532
mp 15518 15519 15533
intro 15534
intro 15535
mp 15506 15507 15536
mp 515 2155 2155
= 169 307
imp 15539 89
all 15540
imp 15541 89
imp 951 763
imp 15542 15543
all 15544
all 15545
imp 15546 89
all 15547
imp 15548 89
imp 14264 89
all 15550
imp 919 89
all 15552
imp 15553 89
= 338 276
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 274 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
all 15564
spec 570 245 2155
spec 15565 127 15566
spec 15554 5 15567
imp 14325 15240
imp 995 15569
all 15570
all 15571
imp 15572 89
all 15573
imp 15574 89
* 346 245
s 15576
= 169 15577
imp 15578 89
all 15579
imp 15580 89
* 1 15577
+ 15582 17
= 5 15583
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
imp 15581 15588
imp 15589 89
imp 15357 15240
imp 904 15591
all 15592
all 15593
imp 15594 89
imp 15590 15595
imp 15596 89
imp 15597 89
all 15598
= 59 386
imp 15600 89
all 15601
imp 15602 89
imp 6629 15603
imp 480 15604
all 15605
* 307 386
s 15607
= 169 15608
imp 15609 89
all 15610
imp 15611 89
* 1 15608
+ 15613 17
= 5 15614
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 15612 15619
imp 15620 89
= 386 944
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 942 15626
imp 15627 89
= 112 944
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 942 15633
imp 15634 89
imp 15628 15635
imp 1372 15636
all 15637
all 15638
imp 15639 89
imp 15621 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 6629 15645
imp 15606 15646
imp 3074 15647
= 59 348
imp 15649 89
all 15650
imp 15651 89
imp 515 15652
imp 480 15653
all 15654
= 5 14827
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 14826 15660
imp 15661 89
= 348 14318
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 14316 15667
imp 15668 89
= 112 14318
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 14316 15674
imp 15675 89
imp 15669 15676
imp 741 15677
all 15678
all 15679
imp 15680 89
imp 15662 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15178 15686
imp 15655 15687
imp 3161 15688
all 15689
= 309 749
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 747 15695
imp 15696 89
imp 15697 763
imp 741 15698
all 15699
all 15700
imp 15701 89
imp 737 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 515 15707
imp 730 15708
imp 723 15709
all 15710
all 15711
spec 779 5 2155
spec 15712 112 15713
spec 15690 17 15714
spec 15648 1 15715
mp 594 15716 2155
imp 4547 15603
imp 480 15718
spec 15719 1 2155
mp 480 15720 2155
imp 2987 108
imp 2216 15722
spec 125 1 2155
spec 124 112 15724
spec 15723 245 15725
mp 598 15726 2155
mp 6324 15727 2155
mp 15178 15721 15728
intro 15729
intro 15730
gen 15731
mp 605 15717 15732
= 5305 127
imp 15734 89
all 15735
imp 15736 89
imp 13142 108
imp 3643 15738
spec 124 386 15724
spec 15739 112 15740
* 346 348
s 15742
= 7 15743
imp 15744 89
all 15745
imp 15746 89
* 1 15743
+ 15748 5
= 309 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15747 15754
imp 15755 89
= 8 309
imp 15757 89
all 15758
imp 15759 89
imp 15756 15760
= 8 338
imp 15762 89
all 15763
imp 15764 89
imp 951 15765
all 15766
= 8 264
imp 15768 89
all 15769
imp 15770 89
imp 14815 15771
all 15772
all 15773
spec 784 386 2155
spec 15774 245 15775
spec 15767 17 15776
spec 15761 1 15777
mp 14264 15778 2155
mp 4547 15741 15779
mp 15737 15780 2155
mp 598 15733 15781
imp 14348 15635
imp 8473 15783
all 15784
all 15785
imp 15786 89
all 15787
imp 15788 89
spec 15787 1 2155
= 5 245
imp 15791 89
= 386 14928
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 14927 15797
imp 15798 89
= 127 14928
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 14927 15804
imp 15805 89
imp 15799 15806
imp 3962 15807
= 245 14318
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 14316 15813
imp 15814 89
imp 15669 15815
imp 380 15816
all 15817
spec 15818 5 2155
spec 15808 1 15819
mp 904 15820 2155
* 384 264
s 15822
= 7 15823
imp 15824 89
all 15825
imp 15826 89
* 1 15823
+ 15828 5
= 1039 15829
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
imp 15827 15834
imp 15835 89
imp 15836 15799
imp 3962 15837
imp 14372 15669
imp 380 15839
all 15840
spec 15841 5 2155
spec 15838 1 15842
mp 904 15843 2155
mp 14325 15844 2155
mp 15357 15821 15845
intro 15846
spec 14464 245 14465
mp 995 3720 2155
mp 3406 15848 15849
mp 15792 15850 2155
mp 904 15847 15851
mp 15240 2155 15852
intro 15853
* 6 309
s 15855
= 169 15856
imp 15857 89
all 15858
imp 15859 89
* 1 15856
+ 15861 17
= 127 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15860 15867
imp 15868 89
subst 7039 5 245 2155 7119
* 387 338
s 15871
= 7 15872
imp 15873 89
all 15874
imp 15875 89
* 1 15872
+ 15877 5
= 264 15878
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15876 15883
imp 15884 89
* 349 309
s 15886
= 7 15887
imp 15888 89
all 15889
imp 15890 89
* 1 15887
+ 15892 5
= 127 15893
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
imp 15891 15898
imp 15899 89
= 347 15872
imp 15901 89
all 15902
imp 15903 89
+ 15877 127
= 264 15905
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15904 15910
imp 15911 89
* 349 264
s 15913
= 308 15914
imp 15915 89
all 15916
imp 15917 89
* 1 15914
+ 15919 245
= 1039 15920
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
imp 15918 15925
imp 15926 89
= 7 15914
imp 15928 89
all 15929
imp 15930 89
+ 15919 5
= 1039 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15931 15937
imp 15938 89
imp 15939 7670
imp 15927 15940
* 310 1039
s 15942
= 169 15943
imp 15944 89
all 15945
imp 15946 89
* 1 15943
+ 15948 17
= 1160 15949
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
imp 15947 15954
imp 15955 89
= 7 15943
imp 15957 89
all 15958
imp 15959 89
+ 15948 5
= 1160 15961
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 15960 15966
imp 15967 89
imp 15968 104
imp 15956 15969
all 15970
* 384 1160
s 15972
= 169 15973
imp 15974 89
all 15975
imp 15976 89
* 1 15973
+ 15978 17
= 1123 15979
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 15977 15984
imp 15985 89
= 7 15973
imp 15987 89
all 15988
imp 15989 89
+ 15978 5
= 1123 15991
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 15990 15996
imp 15997 89
imp 15998 104
imp 15986 15999
all 16000
all 16001
= 1152 692
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 690 16007
imp 16008 89
= 1152 839
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 838 16014
imp 16015 89
imp 16016 104
imp 16009 16017
all 16018
all 16019
all 16020
spec 852 338 2155
spec 16021 309 16022
spec 16002 245 16023
spec 15971 112 16024
spec 15941 1 16025
mp 15912 16026 2155
mp 15885 16027 2155
subst 15900 112 1 16028 2155
intro 16029
* 6 264
s 16031
= 169 16032
imp 16033 89
all 16034
imp 16035 89
* 1 16032
+ 16037 17
= 1039 16038
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 16036 16043
imp 16044 89
subst 12408 245 5 15870 12469
subst 16045 5 245 16046 2155
mp 15885 16030 16047
subst 15869 245 5 15870 16048
mp 15240 2155 16049
intro 16050
mp 15792 15854 16051
intro 16052
dne 16053
intro 16054
intro 16055
gen 16056
gen 16057
mp 15572 15790 16058
intro 16059
intro 16060
mp 15594 2155 2155
intro 16062
intro 16063
mp 15596 2155 16064
intro 16065
dne 16066
mp 15594 16061 16067
intro 16068
mp 15590 2155 2155
intro 16070
intro 16071
mp 15596 2155 16072
intro 16073
dne 16074
mp 15590 16069 16075
intro 16076
mp 15597 16077 2155
mp 15789 2155 16078
intro 16079
gen 16080
mp 15599 15782 16081
intro 16082
dne 16083
mp 15575 2155 16084
intro 16085
gen 16086
mp 15551 15568 16087
intro 16088
dne 16089
mp 15549 2155 16090
intro 16091
gen 16092
mp 15479 15538 16093
intro 16094
dne 16095
intro 16096
imp 186 108
imp 2857 16098
spec 124 193 15724
spec 16099 17 16100
spec 102 1 2155
mp 102 16101 16102
mp 653 16103 2155
mp 515 16097 16104
intro 16105
intro 16106
gen 16107
mp 15499 15537 16108
mp 15482 15486 16109
intro 16110
intro 16111
intro 16112
gen 16113
gen 16114
gen 16115
gen 16116
mp 886 15473 16117
intro 16118
+ 700 5
= 16120 245
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 838 16125
imp 16126 89
+ 700 17
= 16128 245
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 690 16133
imp 16134 89
= 385 15577
imp 16136 89
all 16137
imp 16138 89
* 15577 1
+ 16140 112
= 16141 386
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16139 16146
imp 16147 89
= 7 15577
imp 16149 89
all 16150
imp 16151 89
+ 16140 5
= 16153 386
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 16152 16158
imp 16159 89
imp 16160 2156
imp 16148 16161
* 15608 1
+ 16163 17
= 16164 348
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 15612 16169
imp 16170 89
= 7 15608
imp 16172 89
all 16173
imp 16174 89
+ 16163 5
= 16176 348
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 16175 16181
imp 16182 89
imp 16183 104
imp 16171 16184
all 16185
= 809 309
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
imp 808 16191
imp 16192 89
= 539 309
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 537 16198
imp 16199 89
imp 16200 104
imp 16193 16201
all 16202
all 16203
spec 828 127 2155
spec 16204 269 16205
spec 16186 5 16206
spec 16162 1 16207
+ 15582 5
= 386 16209
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 16152 16214
imp 16215 89
imp 16216 16160
* 743 1
+ 16218 5
= 16219 348
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 747 16224
imp 16225 89
imp 756 16226
all 16227
= 309 276
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
imp 274 16233
imp 16234 89
= 553 309
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 274 16240
imp 16241 89
imp 16235 16242
all 16243
all 16244
spec 833 127 2155
spec 16245 112 16246
spec 16228 17 16247
spec 16217 5 16248
mp 699 16249 2155
mp 16135 16208 16250
spec 16217 1 16248
mp 846 16252 2155
mp 16127 16251 16253
intro 16254
intro 16255
gen 16256
gen 16257
gen 16258
gen 16259
gen 16260
mp 853 16119 16261
intro 16262
mp 274 2155 2155
intro 16264
intro 16265
mp 282 2155 16266
intro 16267
dne 16268
mp 274 2155 16269
mp 280 2155 2155
intro 16271
intro 16272
mp 282 2155 16273
intro 16274
dne 16275
spec 16130 1 2155
* 658 5
+ 16278 17
= 16279 1
subst 5277 127 276 2155 5279
= 16279 42
= 700 691
spec 66 270 2155
spec 16283 1 16284
refl 553
law 16286
subst 16282 552 275 16285 16287
subst 16280 276 127 16281 16288
mp 554 16277 16289
intro 16290
mp 16132 2155 16291
intro 16292
gen 16293
mp 279 16276 16294
intro 16295
dne 16296
mp 557 16270 16297
intro 16298
intro 16299
gen 16300
gen 16301
gen 16302
gen 16303
mp 834 16263 16304
intro 16305
imp 795 89
all 16307
+ 790 17
= 791 16309
= 3511 3582
imp 16311 7611
spec 12594 17 12595
spec 16312 790 16313
+ 9785 127
= 16315 1
+ 8661 112
+ 9785 112
= 16317 16318
= 385 307
imp 16320 89
all 16321
imp 16322 89
+ 1376 112
= 16324 386
+ 8661 127
= 16326 386
imp 16327 204
imp 16325 16328
imp 6382 16329
+ 388 127
= 16331 348
+ 10183 245
= 16333 348
imp 16334 204
imp 16332 16335
imp 6480 16336
all 16337
= 2524 310
imp 16339 89
all 16340
imp 16341 89
+ 350 245
= 16343 309
+ 10027 17
= 16345 309
imp 16346 204
imp 16344 16347
imp 16342 16348
all 16349
all 16350
+ 311 112
= 16352 338
* 310 1
+ 16354 17
= 16355 338
imp 16356 204
imp 16353 16357
imp 6970 16358
all 16359
all 16360
all 16361
= 791 264
= 794 264
imp 16364 204
imp 16363 16365
imp 789 16366
all 16367
all 16368
all 16369
all 16370
spec 803 245 2155
spec 16371 127 16372
spec 16362 17 16373
spec 16351 112 16374
spec 16338 1 16375
spec 16330 5 16376
mp 16323 16377 2155
mp 795 16378 2155
mp 792 16379 2155
mp 108 2160 16380
= 16315 386
= 16317 386
imp 16383 515
imp 16382 16384
imp 4609 16385
+ 388 245
= 16387 348
+ 10183 127
= 16389 348
imp 16390 204
imp 16388 16391
imp 4668 16392
all 16393
+ 350 386
= 16395 309
imp 16396 16347
imp 6868 16397
all 16398
all 16399
spec 16362 112 16373
spec 16400 17 16401
spec 16394 5 16402
spec 16386 1 16403
mp 789 16404 2155
mp 792 16405 2155
mp 795 16406 2155
mp 204 16381 16407
subst 7039 5 1 16408 7119
subst 2270 1 5 16409 2275
refl 16309
law 16411
subst 16319 5 1 16410 16412
= 1 16324
refl 794
law 16415
subst 16414 794 245 2155 16416
subst 12457 794 16309 16413 16417
subst 16316 245 16309 16418 2155
mp 16310 16314 16419
mp 6616 2155 16420
intro 16421
gen 16422
mp 16308 2155 16423
intro 16424
dne 16425
mp 37 2155 16426
intro 16427
gen 16428
mp 812 2155 16429
intro 16430
dne 16431
intro 16432
mp 820 2155 2155
intro 16434
intro 16435
mp 822 2155 16436
intro 16437
dne 16438
mp 820 16433 16439
intro 16440
mp 537 2155 2155
intro 16442
intro 16443
mp 822 2155 16444
intro 16445
dne 16446
mp 537 16441 16447
intro 16448
mp 823 16449 2155
intro 16450
mp 813 2155 2155
intro 16452
intro 16453
mp 815 2155 16454
intro 16455
dne 16456
mp 813 16451 16457
intro 16458
mp 808 2155 2155
intro 16460
intro 16461
mp 815 2155 16462
intro 16463
dne 16464
mp 808 16459 16465
intro 16466
mp 816 16467 2155
intro 16468
intro 16469
gen 16470
gen 16471
gen 16472
gen 16473
mp 829 16306 16474
intro 16475
s 16315
+ 16477 1
= 16478 16315
imp 16479 89
all 16480
imp 16481 89
spec 181 791 2155
+ 16324 1
= 16484 16315
imp 16485 89
all 16486
imp 16487 89
= 16478 16324
imp 16489 89
all 16490
imp 16491 89
+ 9788 245
s 16493
+ 16494 1
+ 9784 127
= 16495 16496
imp 16497 89
all 16498
imp 16499 89
+ 16496 1
= 16501 5
imp 16502 89
all 16503
imp 16504 89
= 16495 5
imp 16506 89
all 16507
imp 16508 89
imp 16505 16509
imp 16500 16510
* 349 127
+ 16512 386
s 16513
+ 16514 1
= 16515 17
imp 16516 89
all 16517
imp 16518 89
= 16515 5
imp 16520 89
all 16521
imp 16522 89
imp 108 16523
imp 16519 16524
all 16525
s 791
spec 125 16527 2155
spec 16526 794 16528
spec 16511 791 16529
+ 9785 307
+ 16531 1
= 16532 16324
imp 16533 89
all 16534
imp 16535 89
= 16478 16531
imp 16537 89
all 16538
imp 16539 89
+ 9788 387
= 16495 16541
imp 16542 89
all 16543
imp 16544 89
+ 16541 1
= 16546 5
imp 16547 89
all 16548
imp 16549 89
imp 16550 16509
imp 16545 16551
+ 790 346
spec 16526 16553 16528
spec 16552 794 16554
+ 9785 346
+ 16556 1
= 16557 16531
imp 16558 89
all 16559
imp 16560 89
= 16478 16556
imp 16562 89
all 16563
imp 16564 89
+ 9788 307
= 16495 16566
imp 16567 89
all 16568
imp 16569 89
+ 16566 1
= 16571 5
imp 16572 89
all 16573
imp 16574 89
imp 16575 16509
imp 16570 16576
+ 790 384
spec 16526 16578 16528
spec 16577 16553 16579
= 16527 16578
= 16477 1
imp 16582 16509
spec 110 16527 2155
spec 16583 16578 16584
= 1 16556
addS 790 112
law 16587
refl 16578
law 16589
subst 16586 16578 16527 16588 16590
mp 16581 16585 16591
mp 16565 16580 16592
+ 9785 1
= 16594 9785
imp 16595 89
all 16596
imp 16597 89
+ 9788 1
= 16599 9788
imp 16600 89
all 16601
imp 16602 89
+ 9788 5
= 16571 16604
imp 16605 89
all 16606
imp 16607 89
imp 2994 16608
imp 16603 16609
+ 16512 1
= 16611 16512
imp 16612 89
all 16613
imp 16614 89
+ 16512 17
+ 16616 1
+ 16512 5
= 16617 16618
imp 16619 89
all 16620
imp 16621 89
imp 108 16622
imp 16615 16623
all 16624
+ 14630 1
= 16626 112
imp 16627 89
all 16628
imp 16629 89
+ 14630 17
+ 16631 1
= 16632 135
imp 16633 89
all 16634
imp 16635 89
imp 108 16636
imp 16630 16637
all 16638
all 16639
spec 144 790 2155
spec 16640 790 16641
spec 16625 384 16642
spec 16610 346 16643
spec 92 790 2155
mp 16598 16644 16645
mp 789 16646 2155
mp 16561 16593 16647
mp 16540 16555 16648
+ 1376 1
= 16650 16324
imp 16651 89
all 16652
imp 16653 89
= 16532 1376
imp 16655 89
all 16656
imp 16657 89
= 16546 9784
imp 16659 89
all 16660
imp 16661 89
+ 9784 1
= 16663 5
imp 16664 89
all 16665
imp 16666 89
imp 16667 16550
imp 16662 16668
+ 16512 349
+ 16670 1
= 16671 17
imp 16672 89
all 16673
imp 16674 89
= 16671 5
imp 16676 89
all 16677
imp 16678 89
imp 108 16679
imp 16675 16680
all 16681
spec 125 16553 2155
spec 16682 793 16683
spec 16669 794 16684
* 307 168
+ 16686 1
= 16687 1376
imp 16688 89
all 16689
imp 16690 89
= 16532 16686
imp 16692 89
all 16693
imp 16694 89
* 387 384
= 16546 16696
imp 16697 89
all 16698
imp 16699 89
+ 16696 1
= 16701 5
imp 16702 89
all 16703
imp 16704 89
imp 16705 16550
imp 16700 16706
* 346 6
spec 16682 16708 16683
spec 16707 793 16709
= 16553 16708
= 16531 1
imp 16712 16550
spec 110 16553 2155
spec 16713 16708 16714
= 1 16686
mulS 346 5
law 16717
refl 16708
law 16719
subst 16716 16708 16553 16718 16720
mp 16711 16715 16721
mp 16695 16710 16722
= 16701 388
imp 16724 89
all 16725
imp 16726 89
imp 2290 16727
imp 13305 16728
= 1101 349
imp 16730 89
all 16731
imp 16732 89
+ 8664 1
= 16734 350
imp 16735 89
all 16736
imp 16737 89
imp 108 16738
imp 16733 16739
all 16740
* 310 17
+ 16742 1
= 16743 148
imp 16744 89
all 16745
imp 16746 89
imp 108 16747
imp 4993 16748
all 16749
all 16750
spec 157 346 2155
spec 16751 346 16752
spec 16741 6 16753
spec 16729 1 16754
mp 13301 16755 13339
mp 186 16756 2155
mp 16691 16723 16757
mp 16658 16685 16758
= 794 794
spec 16652 17 2155
mp 16760 16761 16416
intro 16762
mp 16654 16759 16763
mp 16536 16649 16764
mp 16492 16530 16765
= 794 791
= 16324 1
imp 16768 16505
spec 110 794 2155
spec 16769 791 16770
= 1 16315
refl 791
law 16773
subst 16772 791 245 2155 16774
subst 16768 245 791 16775 2155
mp 16767 16771 16776
mp 16488 16766 16777
mp 16482 16483 16778
intro 16779
imp 204 89
spec 236 1 2155
spec 235 5 16782
mp 16781 16783 2155
mp 186 16780 16784
intro 16785
dne 16786
intro 16787
intro 16788
intro 16789
gen 16790
gen 16791
gen 16792
gen 16793
gen 16794
gen 16795
mp 804 16476 16796
intro 16797
+ 5 275
= 16799 127
spec 2214 275 2155
* 5 658
+ 17 16802
= 16803 1
= 25 42
spec 15 5 2155
spec 16805 275 16806
subst 16804 276 127 16281 16807
mp 16800 16801 16808
intro 16809
mp 2216 2155 16810
intro 16811
gen 16812
mp 279 16276 16813
intro 16814
dne 16815
intro 16816
gen 16817
gen 16818
gen 16819
gen 16820
mp 785 16798 16821
intro 16822
* 6 245
s 16824
* 16825 1
* 15577 17
s 16827
= 16826 16828
imp 16829 89
all 16830
imp 16831 89
imp 7091 16832
all 16833
imp 16834 89
all 16835
imp 204 602
imp 480 16837
all 16838
* 6 386
s 16840
* 16841 1
* 14251 17
s 16843
= 16842 16844
imp 16845 89
all 16846
imp 16847 89
imp 653 16848
all 16849
imp 16850 89
all 16851
imp 16852 89
imp 16839 16853
imp 594 16854
spec 672 17 2155
spec 16855 5 16856
mp 723 16857 2155
mp 730 16858 2155
+ 15582 112
= 5 16860
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
imp 16139 16865
imp 16866 89
imp 919 15240
imp 904 16868
all 16869
all 16870
imp 16871 89
imp 16867 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
s 16278
* 657 245
+ 16879 17
* 16878 16880
+ 245 16881
= 16882 692
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 690 16887
imp 16888 89
* 15608 112
s 16890
* 15607 348
+ 16892 127
* 16891 16893
+ 348 16894
= 16895 749
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 747 16900
imp 16901 89
imp 756 16902
imp 741 16903
all 16904
all 16905
imp 16906 89
imp 16889 16907
imp 16908 89
s 552
* 269 127
+ 16911 5
* 16910 16912
+ 127 16913
spec 16875 16914 2155
= 25 657
imp 16916 89
all 16917
imp 16918 89
imp 121 3717
spec 175 5 2155
spec 16920 269 16921
= 128 657
imp 16923 89
all 16924
imp 16925 89
imp 2987 121
imp 3247 16927
spec 2870 112 2871
spec 16928 269 16929
mp 2172 16930 2155
+ 14152 1
= 16932 657
imp 16933 89
all 16934
imp 16935 89
= 128 14152
imp 16937 89
all 16938
imp 16939 89
* 51 245
= 2441 16941
imp 16942 89
all 16943
imp 16944 89
+ 16941 1
= 16946 5
imp 16947 89
all 16948
imp 16949 89
imp 16950 2987
imp 16945 16951
spec 3328 9813 3329
spec 16952 269 16953
= 112 9813
imp 7670 2987
spec 110 112 2155
spec 16956 9813 16957
= 1 14152
spec 56 112 2155
refl 9813
law 16961
subst 16959 9813 112 16960 16962
mp 16955 16958 16963
mp 16940 16954 16964
= 16946 790
imp 16966 89
all 16967
imp 16968 89
imp 2987 16969
imp 8523 16970
= 467 307
imp 16972 89
all 16973
imp 16974 89
+ 9810 1
= 16976 1376
imp 16977 89
all 16978
imp 16979 89
imp 108 16980
imp 16975 16981
all 16982
= 16976 148
imp 16984 89
all 16985
imp 16986 89
imp 108 16987
imp 723 16988
all 16989
all 16990
spec 157 51 2155
spec 16991 168 16992
spec 16983 112 16993
spec 16971 112 16994
mp 8519 16995 8532
mp 2386 16996 3730
mp 16936 16965 16997
mp 16926 16931 16998
mp 16919 16922 16999
mp 690 2155 17000
* 1 16912
+ 17002 127
* 17003 270
+ 17004 5
= 16914 17005
spec 16884 17003 2155
s 700
* 17008 16880
+ 245 17009
* 1 16880
+ 17011 245
* 17012 658
+ 17013 17
= 17010 17014
s 16140
* 15576 386
+ 17017 5
* 17016 17018
+ 386 17019
* 1 17018
+ 17021 386
* 17022 15577
+ 17023 5
= 17020 17024
all 17025
s 16163
* 15607 17
+ 17028 5
* 17027 17029
+ 17 17030
* 1 17029
+ 17032 17
* 17033 15608
+ 17034 5
= 17031 17035
all 17036
all 17037
spec 685 269 2155
spec 17038 127 17039
spec 17026 5 17040
spec 17015 1 17041
mp 17006 17007 17042
intro 17043
mp 16886 17001 17044
intro 17045
mp 16889 2155 17046
= 16218 16894
imp 17048 89
all 17049
imp 17050 89
* 14790 1
= 17052 5
imp 17053 89
all 17054
imp 17055 89
+ 309 5
= 17057 14827
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 14826 17062
imp 17063 89
imp 17056 17064
imp 14834 17065
+ 17017 112
* 16828 17067
= 169 14836
imp 17069 89
all 17070
imp 17071 89
+ 14841 17
= 338 17073
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
imp 17072 17078
imp 17079 89
* 14836 1
= 17081 5
imp 17082 89
all 17083
imp 17084 89
+ 338 5
= 17086 17073
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17072 17091
imp 17092 89
imp 17085 17093
imp 17080 17094
all 17095
= 169 15365
imp 17097 89
all 17098
imp 17099 89
+ 15370 17
= 264 17101
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 17100 17106
imp 17107 89
* 15365 1
= 17109 5
imp 17110 89
all 17111
imp 17112 89
+ 264 5
= 17114 17101
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
imp 17100 17119
imp 17120 89
imp 17113 17121
imp 17108 17122
all 17123
all 17124
= 1039 692
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
imp 690 17130
imp 17131 89
+ 1039 5
= 17133 692
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
imp 690 17138
imp 17139 89
imp 704 17140
imp 17132 17141
all 17142
all 17143
all 17144
spec 718 386 2155
spec 17145 245 17146
spec 17125 5 17147
spec 17096 1 17148
spec 17066 17068 17149
mp 756 17150 2155
= 16218 16891
imp 17152 89
all 17153
imp 17154 89
* 387 348
s 17156
* 17157 127
s 17158
= 17052 17159
imp 17160 89
all 17161
imp 17162 89
* 17159 5
= 17052 17164
imp 17165 89
all 17166
imp 17167 89
imp 17163 17168
= 17081 17
imp 17170 89
all 17171
imp 17172 89
= 17081 69
imp 17174 89
all 17175
imp 17176 89
imp 17173 17177
all 17178
spec 500 16825 2155
spec 17179 16828 17180
spec 17169 17067 17181
= 7 386
imp 17183 89
all 17184
imp 17185 89
* 6 348
s 17187
* 17188 1
= 17189 17159
imp 17190 89
all 17191
imp 17192 89
imp 17186 17193
spec 17194 5 2155
mp 741 17195 2155
mp 17155 17182 17196
mp 17051 17151 17197
intro 17198
intro 17199
gen 17200
gen 17201
mp 16906 17047 17202
intro 17203
mp 16909 16915 17204
intro 17205
mp 16877 2155 17206
intro 17207
gen 17208
mp 16836 16859 17209
intro 17210
dne 17211
intro 17212
intro 17213
intro 17214
gen 17215
gen 17216
gen 17217
gen 17218
mp 780 16823 17219
intro 17220
mp 690 2155 2155
intro 17222
intro 17223
mp 698 2155 17224
intro 17225
dne 17226
mp 690 2155 17227
mp 696 2155 2155
intro 17229
intro 17230
mp 698 2155 17231
intro 17232
dne 17233
+ 386 17
= 17235 16860
imp 17236 89
all 17237
imp 17238 89
= 16140 17
imp 17240 89
all 17241
+ 15613 127
= 1467 17243
imp 17244 89
all 17245
imp 17246 89
* 8 15577
+ 17248 112
= 17235 17249
spec 17245 8 2155
* 18 15608
+ 17252 127
= 3582 17253
* 5 15577
+ 17255 112
subst 12295 386 17256 2155 12404
* 17 15608
+ 17258 127
+ 17259 1
= 17260 17253
* 15608 5
= 1 17262
refl 16140
law 17264
subst 17263 16140 17 2155 17265
subst 2640 17 16140 17266 2643
+ 17259 17262
= 17268 1
* 1 10452
+ 7695 112
+ 10453 17271
+ 5 17272
+ 10981 17273
+ 17270 17274
+ 1 17275
= 1 17253
= 17253 1
+ 10453 7695
+ 5 17279
+ 10981 17280
+ 17270 17281
+ 1 17282
+ 17283 112
+ 10473 7697
+ 17 17285
+ 8348 17286
+ 11685 17287
+ 5 17288
+ 17289 127
= 17290 1
+ 17282 112
+ 1 17292
+ 17288 127
+ 5 17294
= 17295 8
= 17294 1
+ 17281 112
+ 17270 17298
+ 17287 127
+ 11685 17300
+ 11685 1
= 17301 17302
= 17300 1
+ 17280 112
+ 10981 17305
+ 17286 127
+ 8348 17307
+ 8348 1
= 17308 17309
= 17307 1
+ 17279 112
+ 5 17312
+ 17285 127
+ 17 17314
= 17315 25
+ 17285 1
+ 7697 1
+ 10473 17318
= 17317 17319
+ 10610 5
+ 17321 1
+ 10610 8
= 17322 17323
all 17324
spec 23 10453 2155
spec 17325 7695 17326
spec 17320 112 17327
refl 17313
law 17329
subst 17316 17312 17272 17328 17330
+ 17286 1
+ 17 17317
= 17332 17333
+ 112 8
= 159 17335
all 17336
spec 23 5 2155
spec 17337 17279 17338
spec 17334 112 17339
subst 17311 17313 17273 17331 17340
refl 17306
law 17342
subst 17310 17305 17273 17341 17343
+ 17287 1
+ 8348 17332
= 17345 17346
+ 8350 5
+ 17348 1
+ 8350 8
= 17349 17350
all 17351
spec 23 10981 2155
spec 17352 17280 17353
spec 17347 112 17354
subst 17304 17306 17274 17344 17355
refl 17299
law 17357
subst 17303 17298 17274 17356 17358
+ 17288 1
+ 11685 17345
= 17360 17361
+ 11692 5
+ 17363 1
+ 11692 8
= 17364 17365
all 17366
spec 23 17270 2155
spec 17367 17281 17368
spec 17362 112 17369
subst 17297 17299 17275 17359 17370
refl 17293
law 17372
subst 17296 17292 17275 17371 17373
+ 17289 1
+ 5 17360
= 17375 17376
spec 23 1 2155
spec 22 17282 17378
spec 17377 112 17379
subst 17291 17293 17276 17374 17380
= 17253 3511
= 17252 1
+ 10452 245
+ 51 17384
* 13 17385
+ 5 17
+ 10444 386
+ 51 17388
* 17387 17389
= 17390 1
+ 17270 10981
+ 1 17392
+ 17393 17280
+ 11685 8348
+ 5 17395
+ 17396 17286
= 17397 1
+ 17392 17280
+ 1 17399
+ 17395 17286
+ 5 17401
= 17402 8
+ 17395 1
+ 11685 17309
= 17404 17405
spec 17367 10981 17368
spec 17406 17280 17407
refl 17400
law 17409
subst 17403 17399 17282 17408 17410
+ 17396 1
+ 5 17404
= 17412 17413
spec 22 17392 17378
spec 17414 17280 17415
subst 17398 17400 17283 17411 17416
* 1 17385
* 5 17385
+ 17418 17419
* 5 17389
* 17 17389
+ 17421 17422
= 17423 1
+ 17393 17419
+ 17396 17422
= 17426 17412
= 17422 1
* 5 17384
+ 7589 17429
* 17 51
* 17 17388
+ 17431 17432
= 17433 1
+ 5 17429
+ 17 17432
= 17436 25
+ 10444 1
* 17 17438
+ 10473 70
= 17439 17440
spec 11633 10452 11634
spec 17441 245 17442
refl 17435
law 17444
subst 17437 17429 17279 17443 17445
+ 1 17432
= 17433 17447
spec 53 5 2155
refl 17430
law 17450
subst 17448 7589 5 17449 17451
subst 17434 17435 17280 17446 17452
* 17 467
+ 17431 70
= 17454 17455
spec 11633 51 11634
spec 17456 17384 17457
subst 17428 17430 17280 17453 17458
refl 17425
law 17460
subst 17427 17419 17280 17459 17461
+ 1 17422
= 17423 17463
= 17421 1
* 1 17384
+ 52 17466
* 5 17388
+ 7589 17468
= 17469 1
+ 1 17466
+ 5 17468
= 17472 8
* 5 17438
+ 11685 59
= 17474 17475
spec 74 1 2155
spec 73 10452 17477
spec 17476 245 17478
refl 17471
law 17480
subst 17473 17466 17392 17479 17481
+ 1 17468
= 17469 17483
refl 17467
law 17485
subst 17484 52 1 7592 17486
subst 17470 17471 17393 17482 17487
* 5 467
+ 7589 59
= 17489 17490
spec 73 51 17477
spec 17491 17384 17492
subst 17465 17467 17393 17488 17493
refl 17420
law 17495
subst 17464 17418 17393 17494 17496
subst 17424 17425 17394 17462 17497
* 17387 1
+ 59 70
= 17499 17500
spec 80 1 2155
spec 79 5 17502
spec 17501 17385 17503
subst 17391 17420 17394 17498 17504
subst 17391 17394 17283 17417 17505
* 13 15577
* 17387 15608
= 17508 17499
= 15608 1
+ 17384 51
+ 17388 51
= 17512 1
+ 10452 9583
+ 10444 467
+ 51 17438
= 17515 17516
+ 10475 8
+ 10475 1
+ 5 17519
= 17518 17520
all 17521
spec 34 10452 2155
spec 17522 51 17523
spec 17517 245 17524
+ 10452 9612
+ 10444 9478
= 17527 17438
refl 17526
law 17529
subst 17528 9612 9583 9615 17530
+ 17388 1
+ 10444 1108
= 17532 17533
+ 10475 5
+ 17535 1
= 17536 17518
all 17537
spec 23 10452 2155
spec 17538 245 17539
spec 17534 51 17540
subst 17513 17526 17514 17531 17541
subst 17513 17514 17385 17525 17542
s 17384
= 1 17512
+ 17384 0
s 17546
+ 17388 0
s 17548
= 17549 193
add0 17384
law 17551
refl 17547
law 17553
subst 17550 17546 17384 17552 17554
addS 17384 0
law 17556
subst 17513 17547 17544 17555 17557
refl 17511
law 17559
subst 17545 17511 17544 17558 17560
= 15608 193
= 15607 1
+ 51 127
* 17564 245
* 9583 386
= 17566 1
+ 245 10452
spec 9613 10452 9614
+ 16941 10452
* 51 386
+ 17571 10444
+ 1 10444
= 17572 17573
spec 56 245 2155
refl 17570
law 17576
subst 17574 16941 245 17575 17577
= 11640 11642
spec 9874 127 9875
spec 17579 245 17580
subst 17567 17570 17568 17578 17581
subst 17567 17568 17384 17569 17582
= 15607 7688
= 307 1
spec 12094 51 12095
= 1 9612
= 9612 1
= 9619 193
add0 127
law 17590
refl 3521
law 17592
subst 17589 3520 127 17591 17593
addS 127 0
law 17595
subst 17588 3521 346 17594 17596
refl 3515
law 17598
subst 17587 3515 346 17597 17599
subst 17585 3515 17564 17586 17600
refl 15576
law 17602
subst 17584 346 17564 17601 17603
subst 17563 17565 17384 17583 17604
refl 15577
law 17606
subst 17562 15576 17384 17605 17607
subst 17510 17544 17511 17561 17608
subst 17510 17511 17385 17543 17609
refl 17507
law 17611
subst 17509 15577 17385 17610 17612
= 17252 15613
spec 16805 1 16806
refl 17248
law 17616
subst 17614 8 13 17615 17617
subst 17383 17507 17386 17613 17618
subst 17383 17386 17283 17506 17619
refl 17249
law 17621
subst 17382 17248 17283 17620 17622
subst 17278 17284 17276 17381 17623
subst 17277 17249 17276 17624 17622
+ 17273 17393
+ 7697 127
+ 10473 17627
+ 17 17628
+ 17629 17396
= 17630 1
+ 10981 17272
+ 17270 17632
+ 1 17633
+ 5 17634
+ 8348 17628
+ 11685 17636
+ 5 17637
+ 17 17638
= 17639 1
+ 5 17633
+ 1 17641
+ 17 17637
+ 5 17643
= 17644 8
= 17643 1
+ 5 17632
+ 17270 17647
+ 17 17636
+ 11685 17649
= 17650 17302
+ 17 17309
+ 8348 25
= 17652 17653
+ 5 113
= 17335 17655
all 17656
spec 34 5 2155
spec 17657 10981 17658
spec 17654 17272 17659
refl 17648
law 17661
subst 17651 17647 17274 17660 17662
+ 17 17302
+ 11685 25
= 17664 17665
spec 17657 17270 17658
spec 17666 17632 17667
subst 17646 17648 17275 17663 17668
refl 17642
law 17670
subst 17645 17641 17275 17669 17671
spec 17657 1 17658
spec 32 17633 17673
subst 17640 17642 17276 17672 17674
+ 17272 17393
+ 5 17676
+ 17628 17396
+ 17 17678
= 17679 25
= 17678 1
+ 10981 17271
+ 17270 17682
+ 1 17683
+ 10453 17684
+ 8348 17627
+ 11685 17686
+ 5 17687
+ 10473 17688
= 17689 1
+ 10453 17683
+ 1 17691
+ 10473 17687
+ 5 17693
= 17694 8
= 17693 1
+ 10453 17682
+ 17270 17697
+ 10473 17686
+ 11685 17699
= 17700 17302
+ 10473 17309
+ 10473 1
+ 8348 17703
= 17702 17704
+ 10610 1
+ 5 17706
= 17323 17707
all 17708
spec 34 10453 2155
spec 17709 10981 17710
spec 17705 17271 17711
refl 17698
law 17713
subst 17701 17697 17632 17712 17714
+ 10473 17302
+ 11685 17703
= 17716 17717
spec 17709 17270 17710
spec 17718 17682 17719
subst 17696 17698 17633 17715 17720
refl 17692
law 17722
subst 17695 17691 17633 17721 17723
+ 10473 8
+ 5 17703
= 17725 17726
spec 17709 1 17710
spec 17727 17683 17728
subst 17690 17692 17634 17724 17729
+ 17271 17393
+ 10453 17731
+ 17627 17396
+ 10473 17733
= 17734 17703
= 17733 1
+ 10981 112
+ 17270 17737
+ 1 17738
+ 7695 17739
+ 8348 127
+ 11685 17741
+ 5 17742
+ 7697 17743
= 17744 1
+ 7695 17738
+ 1 17746
+ 7697 17742
+ 5 17748
= 17749 8
= 17748 1
+ 7695 17737
+ 17270 17752
+ 7697 17741
+ 11685 17754
= 17755 17302
+ 7697 17309
+ 8348 17318
= 17757 17758
+ 9903 8
+ 5 9919
= 17760 17761
all 17762
spec 34 7695 2155
spec 17763 10981 17764
spec 17759 112 17765
refl 17753
law 17767
subst 17756 17752 17682 17766 17768
+ 7697 17302
+ 11685 17318
= 17770 17771
spec 17763 17270 17764
spec 17772 17737 17773
subst 17751 17753 17683 17769 17774
refl 17747
law 17776
subst 17750 17746 17683 17775 17777
+ 7697 8
+ 5 17318
= 17779 17780
spec 17763 1 17764
spec 17781 17738 17782
subst 17745 17747 17684 17778 17783
+ 112 17393
+ 7695 17785
+ 127 17396
+ 7697 17787
= 17788 17318
= 17787 1
+ 112 17392
+ 1 17791
+ 127 17395
+ 5 17793
= 17794 8
= 17793 1
+ 112 10981
+ 17270 17797
+ 127 8348
+ 11685 17799
= 17800 17302
spec 3512 10981 3513
refl 17798
law 17803
subst 17801 17797 17737 17802 17804
+ 127 17302
+ 11685 128
= 17806 17807
+ 245 8
+ 5 2441
= 17809 17810
all 17811
spec 34 112 2155
spec 17812 17270 17813
spec 17808 10981 17814
subst 17796 17798 17738 17805 17815
refl 17792
law 17817
subst 17795 17791 17738 17816 17818
+ 5 128
= 9946 17820
spec 17812 1 17813
spec 17821 17392 17822
subst 17790 17792 17739 17819 17823
refl 17786
law 17825
subst 17789 17785 17739 17824 17826
+ 17627 1
+ 7697 128
= 17828 17829
+ 9903 5
+ 17831 1
= 17832 17760
all 17833
spec 23 7695 2155
spec 17834 112 17835
spec 17830 17393 17836
subst 17736 17786 17740 17827 17837
subst 17736 17740 17684 17784 17838
refl 17732
law 17840
subst 17735 17731 17684 17839 17841
+ 17628 1
+ 10473 17828
= 17843 17844
spec 17325 17271 17326
spec 17845 17393 17846
subst 17681 17732 17685 17842 17847
subst 17681 17685 17634 17730 17848
refl 17677
law 17850
subst 17680 17676 17634 17849 17851
+ 17629 1
+ 17 17843
= 17853 17854
spec 17337 17272 17338
spec 17855 17393 17856
subst 17631 17677 17635 17852 17857
subst 17631 17635 17276 17675 17858
+ 17273 16140
+ 17629 17262
= 17861 17853
= 17262 1
* 17385 1
* 17389 5
= 17865 1
* 17384 1
+ 55 17867
* 17388 5
+ 249 17869
= 17870 1
+ 1 17867
+ 5 17869
= 17873 8
= 17869 1
* 10452 1
+ 17876 10989
* 10444 5
+ 17878 8356
= 17879 1
+ 17270 10989
+ 11685 8356
= 17882 17302
refl 17881
law 17884
subst 17883 10989 10981 10994 17885
= 17879 11649
= 17878 1
* 127 10981
* 245 8348
= 17890 1
* 11030 245
* 7695 1
* 5 10989
= 17893 17894
spec 85 127 10986
spec 17895 245 17896
* 10952 245
* 7708 386
= 17899 7688
= 10989 10981
spec 66 127 2155
spec 17901 1 17902
refl 17898
law 17904
subst 17900 10952 11030 17903 17905
= 1 17899
spec 11364 1 11365
spec 10936 245 17908
subst 17907 17898 17889 17909 17905
subst 17891 17898 17892 17906 17910
subst 17891 17892 17270 17897 17911
* 127 10989
* 245 8356
= 17914 10989
refl 17913
law 17916
subst 17915 10989 10981 10994 17917
spec 11859 1 11860
subst 17888 17913 17889 17918 17919
subst 17888 17889 17270 17912 17920
refl 17877
law 17922
subst 17887 17876 17270 17921 17923
subst 17880 17881 17392 17886 17924
* 17388 1
+ 11857 7662
= 17926 17927
* 17535 1
+ 11883 59
= 17929 17930
all 17931
spec 80 10452 2155
spec 17932 245 17933
spec 17928 1 17934
subst 17875 17877 17392 17925 17935
refl 17872
law 17937
subst 17874 17867 17392 17936 17938
+ 1 17869
= 17870 17940
refl 17868
law 17942
subst 17941 55 1 11651 17943
subst 17871 17872 17393 17939 17944
* 17389 1
+ 55 17926
= 17946 17947
spec 9874 17384 9875
spec 17948 1 17949
subst 17866 17868 17393 17945 17950
= 17262 64
subst 17952 15577 17385 17610 17265
subst 17863 17864 17393 17951 17953
refl 17860
law 17955
subst 17862 16140 17393 17954 17956
+ 1 17262
= 17268 17958
= 17259 1
= 17259 3511
= 17258 1
= 17258 70
refl 17255
law 17964
subst 17963 15577 17385 17610 17965
subst 17962 17419 17280 17459 17966
refl 17256
law 17968
subst 17961 17255 17280 17967 17969
subst 17960 17305 17273 17341 17970
+ 17256 16140
refl 17972
law 17973
subst 17959 17256 17273 17971 17974
subst 17269 17860 17626 17957 17975
subst 17269 17626 17276 17859 17976
subst 17269 17276 17249 17625 17977
subst 17261 16140 17 17267 17978
subst 17254 17256 386 17257 17979
mp 17250 17251 17980
intro 17981
mp 17247 2155 17982
intro 17983
gen 17984
mp 17242 2155 17985
intro 17986
dne 17987
mp 17239 2155 17988
intro 17989
gen 17990
mp 695 17234 17991
intro 17992
dne 17993
mp 709 17228 17994
intro 17995
intro 17996
intro 17997
gen 17998
gen 17999
gen 18000
gen 18001
gen 18002
mp 719 17221 18003
intro 18004
+ 12288 17
* 887 18006
+ 112 18007
= 18008 1
* 1 7680
* 112 112
* 17 18011
* 1 18012
+ 17 7680
+ 5 18014
+ 18013 18015
+ 18010 18016
+ 10440 18017
+ 64 18018
* 5 18006
+ 18020 112
* 18021 346
+ 18022 17
= 1 18023
= 18023 1
+ 18013 18014
+ 18010 18026
+ 10440 18027
+ 64 18028
+ 18029 5
* 112 127
* 5 18031
* 127 127
* 112 18033
* 5 18034
+ 112 18031
+ 18035 18036
+ 18032 18037
+ 10486 18038
+ 7678 18039
+ 18040 17
= 18041 1
+ 18028 5
+ 64 18043
+ 18039 17
+ 7678 18045
= 18046 11205
= 18045 1
+ 18027 5
+ 10440 18049
+ 18038 17
+ 10486 18051
= 18052 10515
= 18051 1
+ 18026 5
+ 18010 18055
+ 18037 17
+ 18032 18057
+ 18032 1
= 18058 18059
= 18057 1
+ 18014 5
+ 18013 18062
+ 18036 17
+ 18035 18064
+ 18035 1
= 18065 18066
= 18064 1
+ 5 7680
+ 17 18069
+ 112 25
+ 17 113
= 18071 18072
all 17821
spec 34 17 2155
spec 18074 5 18075
spec 18073 7680 18076
+ 17 11183
+ 18031 17
+ 112 18079
= 18080 113
+ 18031 1
+ 1 18031
= 18082 18083
spec 15 7680 2155
spec 18084 5 18085
refl 18078
law 18087
subst 18081 11183 18069 18086 18088
+ 18036 1
+ 112 18082
= 18090 18091
spec 9948 7680 9949
spec 18092 5 18093
subst 18068 18078 18070 18089 18094
subst 18068 18070 18015 18077 18095
refl 18063
law 18097
subst 18067 18062 18015 18096 18098
+ 18037 1
+ 18035 18090
= 18100 18101
* 245 245
* 127 18103
* 17 18104
+ 18105 5
+ 18106 1
+ 18105 8
= 18107 18108
all 18109
spec 23 18013 2155
spec 18110 18014 18111
spec 18102 5 18112
subst 18061 18063 18016 18099 18113
refl 18056
law 18115
subst 18060 18055 18016 18114 18116
+ 18038 1
+ 18032 18100
= 18118 18119
* 17 10452
+ 18121 5
+ 18122 1
+ 18121 8
= 18123 18124
all 18125
spec 23 18010 2155
spec 18126 18026 18127
spec 18120 5 18128
subst 18054 18056 18017 18117 18129
refl 18050
law 18131
subst 18053 18049 18017 18130 18132
+ 18039 1
+ 10486 18118
= 18134 18135
spec 10891 18027 10892
spec 18136 5 18137
subst 18048 18050 18018 18133 18138
refl 18044
law 18140
subst 18047 18043 18018 18139 18141
+ 18040 1
+ 7678 18134
= 18143 18144
spec 12114 18028 12115
spec 18145 5 18146
subst 18042 18044 18019 18142 18147
= 18023 42
= 18022 1
+ 18010 17
+ 64 18151
* 18152 3507
+ 18032 112
+ 7678 18154
* 18155 17564
= 18156 1
+ 64 10440
+ 18158 18027
+ 7678 10486
+ 18160 1
+ 7678 10515
= 18161 18162
spec 12114 10440 12115
spec 18163 18027 18164
* 64 3507
* 18151 3507
+ 18166 18167
* 7678 17564
* 18154 17564
+ 18169 18170
= 18171 1
+ 18158 18167
+ 18160 18170
= 18174 18161
= 18170 1
+ 18010 18013
+ 18177 18014
+ 18032 18035
+ 18179 1
+ 18032 18066
= 18180 18181
spec 18126 18013 18127
spec 18182 18014 18183
* 18010 3507
* 17 3507
+ 18185 18186
* 18032 17564
* 112 17564
+ 18188 18189
= 18190 1
+ 18177 18186
+ 18179 18189
= 18193 18180
= 18189 1
+ 17431 7680
* 112 51
+ 18197 18031
= 18198 18083
spec 53 17 2155
refl 18196
law 18201
subst 18199 17431 17 18200 18202
* 112 467
+ 18197 489
= 18204 18205
* 127 8
* 127 5
+ 18208 10952
= 18207 18209
all 18210
spec 74 17 2155
spec 18211 51 18212
spec 18206 112 18213
subst 18195 18196 18014 18203 18214
refl 18192
law 18216
subst 18194 18186 18014 18215 18217
+ 1 18189
= 18190 18219
= 18188 1
* 18010 51
* 18010 112
+ 18222 18223
* 18032 51
* 18032 127
+ 18225 18226
= 18227 1
+ 18010 18223
+ 18032 18226
= 18230 18059
= 18226 1
* 7680 112
* 1 18233
* 18031 127
* 5 18235
= 18236 59
* 18031 1
* 112 10952
= 18238 18239
* 18208 1
* 127 59
= 18241 18242
all 18243
spec 86 17 2155
spec 18244 112 18245
spec 18240 112 18246
refl 18234
law 18248
subst 18237 18233 18012 18247 18249
* 18032 1
* 5 18238
= 18251 18252
spec 85 7680 10986
spec 18253 112 18254
subst 18232 18234 18013 18250 18255
refl 18229
law 18257
subst 18231 18223 18013 18256 18258
+ 1 18226
= 18227 18260
spec 53 18010 2155
refl 18224
law 18263
subst 18261 18222 18010 18262 18264
subst 18228 18229 18177 18259 18265
* 18032 467
+ 18225 18251
= 18267 18268
* 18121 8
* 18121 5
* 18121 1
+ 18271 18272
= 18270 18273
all 18274
spec 74 18010 2155
spec 18275 51 18276
spec 18269 112 18277
subst 18221 18224 18177 18266 18278
refl 18187
law 18280
subst 18220 18185 18177 18279 18281
subst 18191 18192 18178 18218 18282
* 18154 1
+ 18251 489
= 18284 18285
* 18122 1
+ 18272 59
= 18287 18288
all 18289
spec 80 18010 2155
spec 18290 17 18291
spec 18286 3507 18292
subst 18176 18187 18178 18283 18293
subst 18176 18178 18027 18184 18294
refl 18173
law 18296
subst 18175 18167 18027 18295 18297
+ 1 18170
= 18171 18299
= 18169 1
* 64 51
+ 18302 11130
* 7678 51
+ 18304 11133
= 18305 1
+ 64 11130
+ 7678 11133
= 18308 11205
refl 18307
law 18310
subst 18309 11130 10440 11175 18311
+ 1 11133
= 18305 18313
spec 53 64 2155
refl 18303
law 18316
subst 18314 18302 64 18315 18317
subst 18306 18307 18158 18312 18318
* 7678 467
+ 18304 11171
= 18320 18321
spec 12074 51 12075
spec 18322 112 18323
subst 18301 18303 18158 18319 18324
refl 18168
law 18326
subst 18300 18166 18158 18325 18327
subst 18172 18173 18159 18298 18328
* 18155 1
+ 11171 18284
= 18330 18331
spec 11187 18151 11188
spec 18332 3507 18333
subst 18157 18168 18159 18329 18334
subst 18157 18159 18029 18165 18335
* 18152 384
* 18155 346
= 18338 18330
refl 18337
law 18340
subst 18339 384 3507 3542 18341
* 1 346
= 18022 18343
= 18021 1
+ 64 18010
+ 18346 17
+ 7678 18032
+ 18348 1
+ 7678 18059
= 18349 18350
spec 12114 18010 12115
spec 18351 17 18352
= 18021 3582
= 18020 1
* 1 18069
* 5 25
+ 7678 59
= 18357 18358
spec 73 5 17477
spec 18359 7680 18360
= 18020 59
= 18006 1
= 18006 42
= 10952 11030
spec 66 112 2155
spec 18365 17 18366
refl 675
law 18368
subst 18364 583 7680 18367 18369
subst 18363 11183 18069 18086 18370
refl 678
law 18372
subst 18362 675 18069 18371 18373
subst 18355 18356 18346 18361 18374
refl 679
law 18376
subst 18354 678 18346 18375 18377
subst 18345 18347 18152 18353 18378
refl 680
law 18380
subst 18344 679 18152 18379 18381
subst 18150 18337 18153 18342 18382
subst 18150 18153 18029 18336 18383
refl 681
law 18385
subst 18149 680 18029 18384 18386
subst 18025 18030 18019 18148 18387
subst 18024 681 18019 18388 18386
+ 18013 18069
+ 18010 18390
+ 10440 18391
+ 64 18392
+ 17 18393
+ 17 18031
+ 18035 18395
+ 18032 18396
+ 10486 18397
+ 7678 18398
+ 112 18399
= 18400 1
+ 17 18392
+ 64 18402
+ 112 18398
+ 7678 18404
= 18405 11205
= 18404 1
+ 17 18391
+ 10440 18408
+ 112 18397
+ 10486 18410
= 18411 10515
= 18410 1
+ 17 18390
+ 18010 18414
+ 112 18396
+ 18032 18416
= 18417 18059
= 18416 1
+ 18013 18070
+ 112 18395
+ 18035 18421
= 18422 18066
refl 18420
law 18424
subst 18423 18070 18015 18077 18425
+ 112 18066
+ 18035 113
= 18427 18428
spec 18074 18013 18075
spec 18429 18069 18430
subst 18419 18420 18016 18426 18431
refl 18415
law 18433
subst 18418 18414 18016 18432 18434
+ 112 18059
+ 18032 113
= 18436 18437
spec 18074 18010 18075
spec 18438 18390 18439
subst 18413 18415 18017 18435 18440
refl 18409
law 18442
subst 18412 18408 18017 18441 18443
+ 112 10515
+ 10486 113
= 18445 18446
spec 18074 10440 18075
spec 18447 18391 18448
subst 18407 18409 18018 18444 18449
refl 18403
law 18451
subst 18406 18402 18018 18450 18452
+ 112 11205
+ 7678 113
= 18454 18455
spec 18074 64 18075
spec 18456 18392 18457
subst 18401 18403 18019 18453 18458
= 18008 113
= 18007 1
+ 1 7712
+ 51 18462
* 18463 18069
+ 5 10450
+ 51 18465
* 18466 18395
= 18467 1
+ 10440 18177
+ 64 18469
+ 18069 18470
+ 10486 18179
+ 7678 18472
+ 18395 18473
= 18474 1
+ 18013 7680
+ 18010 18476
+ 10440 18477
+ 64 18478
+ 5 18479
+ 18035 18031
+ 18032 18481
+ 10486 18482
+ 7678 18483
+ 17 18484
= 18485 1
+ 5 18478
+ 64 18487
+ 17 18483
+ 7678 18489
= 18490 11205
= 18489 1
+ 5 18477
+ 10440 18493
+ 17 18482
+ 10486 18495
= 18496 10515
= 18495 1
+ 5 18476
+ 18010 18499
+ 17 18481
+ 18032 18501
= 18502 18059
+ 17 18066
+ 18035 25
= 18504 18505
spec 17657 18013 17658
spec 18506 7680 18507
refl 18500
law 18509
subst 18503 18499 18390 18508 18510
+ 17 18059
+ 18032 25
= 18512 18513
spec 17657 18010 17658
spec 18514 18476 18515
subst 18498 18500 18391 18511 18516
refl 18494
law 18518
subst 18497 18493 18391 18517 18519
+ 17 10515
+ 10486 25
= 18521 18522
spec 17657 10440 17658
spec 18523 18477 18524
subst 18492 18494 18392 18520 18525
refl 18488
law 18527
subst 18491 18487 18392 18526 18528
+ 17 11205
+ 7678 25
= 18530 18531
spec 17657 64 17658
spec 18532 18478 18533
subst 18486 18488 18393 18529 18534
+ 7680 18470
+ 5 18536
+ 18031 18473
+ 17 18538
= 18539 25
= 18538 1
+ 7680 18469
+ 64 18542
+ 18031 18472
+ 7678 18544
= 18545 11205
= 18544 1
+ 7680 18177
+ 10440 18548
+ 18031 18179
+ 10486 18550
= 18551 10515
= 18550 1
+ 7680 18013
+ 18010 18554
+ 18031 18035
+ 18032 18556
= 18557 18059
spec 18084 18013 18085
refl 18555
law 18560
subst 18558 18554 18476 18559 18561
+ 18031 18059
+ 18032 18082
= 18563 18564
+ 10452 8
+ 10452 1
+ 5 18567
= 18566 18568
all 18569
spec 34 7680 2155
spec 18570 18010 18571
spec 18565 18013 18572
subst 18553 18555 18477 18562 18573
refl 18549
law 18575
subst 18552 18548 18477 18574 18576
+ 18031 10515
+ 10486 18082
= 18578 18579
spec 18570 10440 18571
spec 18580 18177 18581
subst 18547 18549 18478 18577 18582
refl 18543
law 18584
subst 18546 18542 18478 18583 18585
+ 18031 11205
+ 7678 18082
= 18587 18588
spec 18570 64 18571
spec 18589 18469 18590
subst 18541 18543 18479 18586 18591
refl 18537
law 18593
subst 18540 18536 18479 18592 18594
+ 18395 1
+ 17 18082
= 18596 18597
spec 17337 7680 17338
spec 18598 18470 18599
subst 18475 18537 18480 18595 18600
subst 18475 18480 18393 18535 18601
* 51 18069
* 18462 18069
+ 18603 18604
* 51 18395
* 18465 18395
+ 18606 18607
= 18608 1
+ 18069 18604
+ 18395 18607
= 18611 18596
= 18607 1
+ 10440 18013
+ 18346 18614
+ 10486 18035
+ 18348 18616
= 18617 1
+ 18010 18614
+ 64 18619
+ 18032 18616
+ 7678 18621
= 18622 11205
+ 18032 10515
+ 10486 18059
= 18624 18625
+ 18121 1
+ 5 18627
= 18124 18628
all 18629
spec 34 18010 2155
spec 18630 10440 18631
spec 18626 18013 18632
refl 18620
law 18634
subst 18623 18619 18469 18633 18635
spec 18351 18614 18352
subst 18618 18620 18470 18636 18637
* 7712 18069
+ 18356 18639
* 5 18395
* 10450 18395
+ 18641 18642
= 18643 1
+ 18346 18639
+ 18348 18642
= 18646 18349
= 18642 1
* 7712 5
* 7712 7680
+ 18649 18650
* 10450 17
* 10450 18031
+ 18652 18653
= 18654 1
+ 10440 18650
+ 10486 18653
= 18657 10515
= 18653 1
* 112 7680
* 1 18660
* 127 18031
* 5 18662
= 18663 59
= 18662 1
* 583 112
* 12288 127
= 18667 11030
refl 18666
law 18669
subst 18668 583 7680 18367 18670
= 1 18667
* 12288 1
* 127 489
= 18673 18674
spec 10937 17 10938
spec 18675 112 18676
subst 18672 18666 18660 18677 18670
subst 18665 18666 18233 18671 18678
subst 18665 18233 18012 18247 18679
refl 18661
law 18681
subst 18664 18660 18012 18680 18682
* 10450 1
* 5 10952
= 18684 18685
spec 85 112 10986
spec 18686 7680 18687
subst 18659 18661 18013 18683 18688
refl 18656
law 18690
subst 18658 18650 18013 18689 18691
+ 1 18653
= 18654 18693
= 18652 1
* 1 148
* 5 146
= 18697 59
spec 18365 5 18366
refl 18696
law 18700
subst 18698 148 10439 18699 18701
spec 18686 5 18687
subst 18695 18696 10440 18702 18703
refl 18651
law 18705
subst 18694 18649 10440 18704 18706
subst 18655 18656 18614 18692 18707
* 10450 25
+ 18652 18684
= 18709 18710
* 7673 8
* 7673 5
* 7673 1
+ 18713 18714
= 18712 18715
all 18716
spec 74 7712 2155
spec 18717 5 18718
spec 18711 7680 18719
subst 18648 18651 18614 18708 18720
refl 18645
law 18722
subst 18647 18639 18614 18721 18723
+ 1 18642
= 18643 18725
refl 18640
law 18727
subst 18726 18356 18346 18361 18728
subst 18644 18645 18615 18724 18729
* 18465 1
+ 59 18684
= 18731 18732
spec 79 7712 17502
spec 18733 18069 18734
subst 18613 18640 18615 18730 18735
subst 18613 18615 18470 18638 18736
refl 18610
law 18738
subst 18612 18604 18470 18737 18739
+ 1 18607
= 18608 18741
= 18606 1
* 51 7680
+ 249 18744
* 51 18031
+ 9810 18746
= 18747 1
+ 5 18744
+ 17 18746
= 18750 25
spec 56 7680 2155
refl 18749
law 18753
subst 18751 18744 7680 18752 18754
+ 1 18746
= 18747 18756
refl 18745
law 18758
subst 18757 249 5 11270 18759
subst 18748 18749 18069 18755 18760
* 51 25
+ 9810 55
= 18762 18763
spec 11107 5 11108
spec 18764 7680 18765
subst 18743 18745 18069 18761 18766
refl 18605
law 18768
subst 18742 18603 18069 18767 18769
subst 18609 18610 18471 18740 18770
* 18466 1
+ 55 18731
= 18772 18773
spec 9874 18462 9875
spec 18774 18069 18775
subst 18468 18605 18471 18771 18776
subst 18468 18471 18393 18602 18777
* 18463 675
* 18466 18006
= 18780 18772
refl 18779
law 18782
subst 18781 675 18069 18371 18783
* 1 18006
= 18007 18785
= 887 1
+ 18462 51
+ 18465 51
= 18789 1
+ 51 7712
+ 1 18791
+ 5 467
= 18793 9510
spec 34 1 2155
spec 33 51 18795
spec 18794 7712 18796
+ 7712 51
+ 1 18798
+ 10450 51
+ 5 18800
= 18801 8
+ 10450 1
+ 1 10450
= 18803 18804
spec 15 7712 2155
spec 18805 51 18806
refl 18799
law 18808
subst 18802 18798 18791 18807 18809
+ 18465 1
+ 5 18803
= 18811 18812
spec 22 7712 17378
spec 18813 51 18814
subst 18790 18799 18792 18810 18815
subst 18790 18792 18463 18797 18816
s 18462
= 1 18789
+ 18462 0
s 18820
+ 18465 0
s 18822
= 18823 193
add0 18462
law 18825
refl 18821
law 18827
subst 18824 18820 18462 18826 18828
addS 18462 0
law 18830
subst 18790 18821 18818 18829 18831
refl 18788
law 18833
subst 18819 18788 18818 18832 18834
= 887 193
= 790 1
* 3507 1
* 17564 5
= 18839 1
+ 55 489
+ 249 18208
= 18842 1
+ 1 489
+ 5 18208
= 18845 8
spec 18365 1 18366
refl 18844
law 18848
subst 18846 489 7712 18847 18849
+ 1 18208
= 18842 18851
refl 18841
law 18853
subst 18852 55 1 11651 18854
subst 18843 18844 18462 18850 18855
* 17564 1
+ 55 10952
= 18857 18858
spec 9874 112 9875
spec 18859 1 18860
subst 18840 18841 18462 18856 18861
= 790 64
refl 538
law 18864
subst 18863 384 3507 3542 18865
subst 18837 18838 18462 18862 18866
refl 674
law 18868
subst 18836 538 18462 18867 18869
subst 18787 18818 18788 18835 18870
subst 18787 18788 18463 18817 18871
refl 676
law 18873
subst 18786 674 18463 18872 18874
subst 18461 18779 18464 18784 18875
subst 18461 18464 18393 18778 18876
refl 677
law 18878
subst 18460 676 18393 18877 18879
subst 18009 18394 18019 18459 18880
subst 18009 18019 681 18389 18881
gen 18882
gen 18883
gen 18884
gen 18885
mp 686 18005 18886
intro 18887
imp 653 16832
all 18889
imp 18890 89
all 18891
imp 18892 89
imp 204 18893
all 18894
spec 18894 1 2155
spec 92 1 2155
mp 92 18896 18897
intro 18898
imp 537 16832
all 18900
imp 18901 89
all 18902
imp 18903 89
imp 234 18904
imp 18894 18905
all 18906
imp 1234 664
all 18908
imp 18909 89
all 18910
imp 18911 89
imp 97 18912
ind 18894
* 6 112
s 18915
* 18916 1
* 270 0
s 18918
= 18917 18919
imp 18920 89
all 18921
imp 18922 89
imp 1234 18923
all 18924
spec 18910 0 2155
spec 181 1 2155
imp 97 186
imp 451 18928
imp 108 2290
imp 1731 18930
all 18931
spec 125 193 2155
spec 18932 0 18933
spec 18929 1 18934
mp 1234 18935 2155
mp 97 18936 6090
mp 180 18927 18937
intro 18938
dne 18939
intro 18940
gen 18941
mp 18925 18926 18942
intro 18943
intro 18944
mp 18913 18914 18945
spec 16099 5 16100
mp 102 18947 16102
mp 234 18948 2155
mp 204 2155 18949
* 15608 17
s 18951
= 16842 18952
imp 18953 89
all 18954
imp 18955 89
imp 7133 18956
all 18957
imp 18958 89
all 18959
imp 18960 89
* 614 5
= 18962 17016
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
all 18967
* 743 5
= 18969 17027
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 7091 18976
imp 2386 18977
imp 15606 18978
imp 3074 18979
imp 15178 15652
imp 480 18981
all 18982
* 906 5
s 17052
= 18984 18985
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 234 18992
imp 2216 18993
imp 18983 18994
imp 3161 18995
all 18996
= 467 348
imp 18998 89
all 18999
imp 19000 89
= 59 309
imp 19002 89
all 19003
imp 19004 89
imp 598 19005
imp 480 19006
all 19007
* 938 5
* 14910 1
s 19010
= 19009 19011
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 234 19018
imp 609 19019
imp 19008 19020
imp 19001 19021
all 19022
all 19023
spec 630 112 2155
spec 19024 17 19025
spec 18997 17 19026
spec 18980 5 19027
mp 594 19028 2155
mp 605 19029 2155
spec 92 17 2155
mp 2330 19030 19031
mp 959 19032 2155
= 7 307
imp 19034 89
all 19035
imp 19036 89
* 17157 17
s 19038
= 17189 19039
imp 19040 89
all 19041
imp 19042 89
imp 19037 19043
all 19044
imp 19045 89
all 19046
imp 19047 89
= 7 387
imp 19049 89
all 19050
imp 19051 89
* 15856 1
* 15887 17
s 19054
= 19053 19055
imp 19056 89
all 19057
imp 19058 89
imp 19052 19059
all 19060
imp 19061 89
all 19062
imp 19063 89
* 127 19039
+ 19065 17
* 17157 19066
s 19067
= 17189 19068
imp 19069 89
all 19070
imp 19071 89
imp 19037 19072
all 19073
* 17 17016
+ 19075 1
spec 19062 19076 2155
* 938 1
= 19078 5
imp 19079 89
all 19080
imp 19081 89
s 17262
* 16891 19083
* 112 19083
+ 19085 5
* 15608 19086
s 19087
= 1 19068
* 17157 1
s 19090
* 127 19091
+ 19092 1
* 17157 19093
s 19094
* 17159 19091
= 19095 19096
* 15887 1
s 19098
* 5 19099
+ 19100 1
* 15887 19101
s 19102
* 15887 5
s 19104
* 19105 19099
= 19103 19106
all 19107
spec 641 15608 2155
spec 19108 112 19109
spec 19097 5 19110
refl 19088
law 19112
subst 19089 19088 19084 19111 19113
imp 6312 89
* 17159 19039
= 17189 19116
imp 19117 89
all 19118
imp 19119 89
* 15887 245
s 19121
= 19078 19122
imp 19123 89
all 19124
imp 19125 89
* 19122 5
= 19078 19127
imp 19128 89
all 19129
imp 19130 89
imp 19126 19131
= 17109 17
imp 19133 89
all 19134
imp 19135 89
= 17109 69
imp 19137 89
all 19138
imp 19139 89
imp 19136 19140
all 19141
* 193 386
s 19143
spec 500 19144 2155
spec 19142 16891 19145
spec 19132 19083 19146
= 19053 19122
imp 19148 89
all 19149
imp 19150 89
imp 17186 19151
spec 19152 1 2155
spec 210 1 2155
spec 209 127 19154
spec 503 1 2155
spec 502 127 19156
mp 19037 19157 2155
mp 6629 19155 19158
mp 19115 19159 2155
mp 3340 19153 19160
mp 17193 19147 19161
mp 19120 2155 19162
intro 19163
* 15887 112
s 19165
* 19122 19166
= 19053 19167
imp 19168 89
all 19169
imp 19170 89
subst 2270 1 127 2155 2275
* 387 309
s 19173
* 19174 1
= 19175 5
imp 19176 89
all 19177
imp 19178 89
* 19083 16891
= 1 19116
* 17159 1
* 1 17159
= 19182 19183
spec 66 16891 2155
spec 19184 19083 19185
refl 19084
law 19187
subst 19181 19084 19180 19186 19188
* 14880 1
= 19190 19039
imp 19191 89
all 19192
imp 19193 89
= 19175 19166
imp 19195 89
all 19196
imp 19197 89
* 19166 5
= 19175 19199
imp 19200 89
all 19201
imp 19202 89
imp 19198 19203
* 349 338
s 19205
* 19206 1
= 19207 17
imp 19208 89
all 19209
imp 19210 89
= 19207 69
imp 19212 89
all 19213
imp 19214 89
imp 19211 19215
all 19216
spec 500 14851 2155
spec 19217 19083 19218
spec 19204 16891 19219
* 14851 17
= 19221 19083
spec 19192 17 2155
mp 19222 19223 2155
intro 19224
mp 19194 19220 19225
subst 19179 19180 19084 19189 19226
subst 19171 127 1 19172 19227
mp 19120 2155 19228
intro 19229
mp 19115 19164 19230
intro 19231
dne 19232
subst 19082 19084 19088 19114 19233
intro 19234
gen 19235
mp 19074 19077 19236
intro 19237
mp 19064 2155 19238
intro 19239
gen 19240
mp 18965 2155 19241
intro 19242
dne 19243
mp 19048 2155 19244
intro 19245
gen 19246
mp 18968 19033 19247
intro 19248
dne 19249
mp 18961 2155 19250
intro 19251
gen 19252
mp 18892 18950 19253
intro 19254
dne 19255
intro 19256
intro 19257
gen 19258
mp 18907 18946 19259
mp 18895 18899 19260
intro 19261
intro 19262
gen 19263
gen 19264
mp 673 18888 19265
intro 19266
s 148
* 17 19268
+ 19269 5
* 112 19270
s 19271
= 19272 1
* 17 17
* 5 19274
* 1 19275
+ 5288 7678
+ 19276 19277
+ 51 19278
s 583
* 19280 19268
= 1 19281
= 19281 1
+ 51 7678
+ 51 5288
* 19284 19285
+ 51 7680
+ 51 10439
* 19287 19288
= 19289 1
+ 19276 7678
+ 19285 19291
* 5 18012
+ 19293 7680
+ 19288 19294
= 19295 1
+ 5288 19291
+ 51 19297
+ 10439 19294
+ 51 19299
= 19300 467
+ 19293 1
+ 10439 19302
+ 10439 1
+ 19293 19304
= 19303 19305
+ 10485 8
+ 10485 1
+ 5 19308
= 19307 19309
all 19310
spec 34 5288 2155
spec 19311 19276 19312
spec 19306 7678 19313
refl 19298
law 19315
subst 19301 19297 19278 19314 19316
+ 19288 1
+ 51 19304
= 19318 19319
spec 9512 5288 9513
spec 19320 19291 19321
subst 19296 19298 19279 19317 19322
* 51 19285
* 7678 19285
+ 19324 19325
* 51 19288
* 7680 19288
+ 19327 19328
= 19329 1
+ 19285 19325
+ 19288 19328
= 19332 19318
= 19328 1
+ 7678 19276
+ 7680 1
+ 1 7680
= 19336 19337
spec 15 7678 2155
spec 19338 19276 19339
* 7678 5288
+ 18304 19341
* 7680 51
* 7680 10439
+ 19343 19344
= 19345 1
+ 7678 19341
+ 7680 19344
= 19348 19336
= 19344 1
* 1 19274
* 5 19351
* 5 18011
* 17 19353
= 19354 1
* 64 19274
spec 11173 19274 11174
* 59 19274
* 69 18011
* 1 18011
= 19359 19360
refl 19358
law 19362
subst 19361 59 64 5291 19363
= 1 19359
spec 84 19274 11220
subst 19365 19358 19352 19366 19363
subst 19355 19358 19356 19364 19367
subst 19355 19356 19276 19357 19368
* 17 5288
* 5 19370
* 112 10439
* 17 19372
= 19373 70
= 19372 1
* 5288 17
* 10439 1
* 5 489
= 19377 19378
spec 85 17 10986
spec 19379 17 19380
* 70 17
* 148 112
= 19383 7712
spec 7735 1 7736
refl 19382
law 19386
subst 19384 70 5288 19385 19387
= 1 19383
spec 18244 1 18245
spec 7703 17 19390
subst 19389 19382 19370 19391 19387
subst 19375 19382 19376 19388 19392
subst 19375 19376 19351 19381 19393
refl 19371
law 19395
subst 19374 19370 19351 19394 19396
spec 7746 5288 7747
subst 19350 19371 19352 19397 19398
subst 19350 19352 19276 19369 19399
refl 19347
law 19401
subst 19349 19341 19276 19400 19402
+ 1 19344
= 19345 19404
spec 53 7678 2155
refl 19342
law 19407
subst 19405 18304 7678 19406 19408
subst 19346 19347 19335 19403 19409
* 7680 467
+ 19343 7744
= 19411 19412
* 18031 8
* 18031 5
+ 19415 18238
= 19414 19416
all 19417
spec 74 7678 2155
spec 19418 51 19419
spec 19413 5288 19420
subst 19334 19342 19335 19410 19421
subst 19334 19335 19291 19340 19422
refl 19331
law 19424
subst 19333 19325 19291 19423 19425
+ 1 19328
= 19329 19427
= 19327 1
* 51 51
* 51 5288
+ 19430 19431
* 51 10439
+ 19430 19433
= 19434 1
+ 51 19431
+ 51 19433
= 19437 467
spec 56 5288 2155
refl 19436
law 19440
subst 19438 19431 5288 19439 19441
+ 1 19433
= 19434 19443
spec 56 51 2155
refl 19432
law 19446
subst 19444 19430 51 19445 19447
subst 19435 19436 19285 19442 19448
* 51 467
+ 19430 55
= 19450 19451
spec 11107 51 11108
spec 19452 5288 19453
subst 19429 19432 19285 19449 19454
refl 19326
law 19456
subst 19428 19324 19285 19455 19457
subst 19330 19331 19292 19426 19458
* 19287 1
+ 55 7744
= 19460 19461
spec 9874 7678 9875
spec 19462 19285 19463
subst 19290 19326 19292 19459 19464
subst 19290 19292 19279 19323 19465
* 19284 632
* 19287 19268
= 19468 19460
= 19268 1
+ 5288 51
+ 1 10439
= 19304 19472
spec 15 5288 2155
spec 19473 51 19474
s 5288
+ 10439 51
= 1 19477
= 19477 1
+ 5288 0
s 19480
+ 10439 0
s 19482
= 19483 193
add0 5288
law 19485
refl 19481
law 19487
subst 19484 19480 5288 19486 19488
addS 5288 0
law 19490
subst 19479 19481 19476 19489 19491
refl 19471
law 19493
subst 19478 19471 19476 19492 19494
= 19268 193
refl 632
law 19497
subst 19496 70 5288 19385 19498
subst 19470 19476 19471 19495 19499
subst 19470 19471 19285 19475 19500
refl 19467
law 19502
subst 19469 632 19285 19501 19503
* 1 19268
= 19281 19505
= 19280 1
+ 7678 51
spec 19338 51 19339
s 7678
+ 7680 51
= 1 19511
= 19511 1
+ 7678 0
s 19514
+ 7680 0
s 19516
= 19517 193
add0 7678
law 19519
refl 19515
law 19521
subst 19518 19514 7678 19520 19522
addS 7678 0
law 19524
subst 19513 19515 19510 19523 19525
refl 19508
law 19527
subst 19512 19508 19510 19526 19528
= 19280 193
refl 637
law 19531
subst 19530 69 7678 7737 19532
subst 19507 19510 19508 19529 19533
subst 19507 19508 19284 19509 19534
refl 638
law 19536
subst 19506 637 19284 19535 19537
subst 19283 19467 19286 19504 19538
subst 19283 19286 19279 19466 19539
subst 19282 638 19279 19540 19537
+ 19278 51
+ 10439 7680
+ 19293 19543
+ 19544 51
= 19545 1
+ 51 19277
+ 19276 19547
+ 19293 467
+ 51 19302
= 19549 19550
* 17 18034
+ 19552 8
+ 19552 1
+ 5 19554
= 19553 19555
all 19556
spec 34 19276 2155
spec 19557 51 19558
spec 19551 19277 19559
+ 19277 51
+ 19276 19561
+ 19543 51
+ 19293 19563
= 19564 19302
= 19563 1
+ 5288 19284
+ 10439 467
= 19568 19319
spec 19311 51 19312
spec 19569 7678 19570
+ 5288 19508
+ 10439 19511
= 19573 19304
refl 19572
law 19575
subst 19574 19508 19284 19509 19576
+ 19543 1
+ 10439 19336
= 19578 19579
+ 10485 5
+ 19581 1
= 19582 19307
all 19583
spec 23 5288 2155
spec 19584 7678 19585
spec 19580 51 19586
subst 19566 19572 19567 19577 19587
subst 19566 19567 19547 19571 19588
refl 19562
law 19590
subst 19565 19561 19547 19589 19591
+ 19544 1
+ 19293 19578
= 19593 19594
+ 19552 5
+ 19596 1
= 19597 19553
all 19598
spec 23 19276 2155
spec 19599 19277 19600
spec 19595 51 19601
subst 19546 19562 19548 19592 19602
subst 19546 19548 19279 19560 19603
s 19278
= 1 19545
+ 19278 0
s 19607
+ 19544 0
s 19609
= 19610 193
add0 19278
law 19612
refl 19608
law 19614
subst 19611 19607 19278 19613 19615
addS 19278 0
law 19617
subst 19546 19608 19605 19616 19618
refl 19542
law 19620
subst 19606 19542 19605 19619 19621
= 19272 193
= 19271 1
* 1 7678
+ 19625 5
+ 1 19626
* 17 19627
* 5 7680
+ 19629 17
+ 5 19630
* 112 19631
= 19632 1
* 17 19626
+ 70 19634
* 112 19630
+ 148 19636
= 19637 1
+ 5288 19634
+ 10439 19636
= 19640 19304
= 19636 1
* 17 19625
+ 19643 69
* 112 19629
+ 19645 583
= 19646 1
+ 19276 69
+ 19293 583
= 19649 19302
refl 19648
law 19651
subst 19650 69 7678 7737 19652
+ 1 583
= 19646 19654
= 19645 1
* 17 7678
* 1 19657
* 5 18660
= 19659 59
= 18660 1
* 7678 17
spec 7746 17 7747
* 69 17
= 18666 7712
refl 19664
law 19666
subst 19665 69 7678 7737 19667
= 1 18666
* 583 1
* 112 70
= 19670 19671
spec 18244 5 18245
spec 19672 17 19673
subst 19669 19664 19657 19674 19667
subst 19661 19664 19662 19668 19675
subst 19661 19662 19275 19663 19676
refl 19658
law 19678
subst 19660 19657 19275 19677 19679
* 5288 7678
spec 19379 7678 19380
* 70 7678
* 148 7680
= 19684 18010
refl 19683
law 19686
subst 19685 70 5288 19385 19687
= 1 19684
spec 7703 7678 19390
subst 19689 19683 19643 19690 19687
subst 19656 19683 19681 19688 19691
subst 19656 19681 19658 19682 19692
subst 19656 19658 19276 19680 19693
refl 19644
law 19695
subst 19655 19643 19276 19694 19696
subst 19647 19648 19291 19653 19697
+ 19629 1
* 112 19699
+ 19645 489
= 19700 19701
spec 18211 19625 18212
spec 19702 5 19703
subst 19642 19644 19291 19698 19704
refl 19639
law 19706
subst 19641 19634 19291 19705 19707
+ 1 19636
= 19637 19709
refl 19635
law 19711
subst 19710 70 5288 19385 19712
subst 19638 19639 19297 19708 19713
spec 18211 1 18212
spec 11632 19626 19715
subst 19633 19635 19297 19714 19716
subst 19633 19297 19278 19314 19717
= 19271 489
= 19270 1
+ 19626 1
+ 19630 5
= 19722 1
+ 19625 13
+ 19629 8
+ 5 19699
= 19725 19726
* 17 18031
+ 19728 8
+ 19728 1
+ 5 19730
= 19729 19731
all 19732
spec 34 19625 2155
spec 19733 1 19734
spec 19727 5 19735
+ 19625 8
+ 19629 18
= 19738 19699
refl 19737
law 19740
subst 19739 8 13 17615 19741
+ 19630 1
+ 19629 25
= 19743 19744
+ 19728 5
+ 19746 1
= 19747 19729
all 19748
spec 23 19625 2155
spec 19749 5 19750
spec 19745 1 19751
subst 19723 19737 19724 19742 19752
subst 19723 19724 19627 19736 19753
= 19270 13
= 19269 1
* 5 19285
* 17 19288
= 19758 1
+ 5 19625
spec 16805 19625 16806
* 5 5288
+ 7589 19762
* 17 10439
+ 17431 19764
= 19765 1
+ 5 19762
+ 17 19764
= 19768 25
= 19764 1
* 64 17
spec 11173 17 11174
* 59 17
* 69 112
= 19774 7712
refl 19773
law 19776
subst 19775 59 64 5291 19777
= 1 19774
spec 84 17 11220
subst 19779 19773 19762 19780 19777
subst 19770 19773 19771 19778 19781
subst 19770 19771 19625 19772 19782
refl 19767
law 19784
subst 19769 19762 19625 19783 19785
+ 1 19764
= 19765 19787
refl 19763
law 19789
subst 19788 7589 5 17449 19790
subst 19766 19767 19760 19786 19791
spec 17456 5288 17457
subst 19759 19763 19760 19792 19793
subst 19759 19760 19626 19761 19794
= 19269 70
refl 633
law 19797
subst 19796 632 19285 19501 19798
subst 19756 19757 19626 19795 19799
refl 634
law 19801
subst 19755 633 19626 19800 19802
subst 19720 19721 19627 19754 19803
refl 635
law 19805
subst 19719 634 19627 19804 19806
subst 19624 19628 19278 19718 19807
refl 636
law 19809
subst 19623 635 19278 19808 19810
subst 19273 19605 19542 19622 19811
subst 19273 19542 19279 19604 19812
subst 19273 19279 638 19541 19813
gen 19814
gen 19815
gen 19816
mp 642 19267 19817
intro 19818
* 14251 5
* 14851 1
s 19821
= 19820 19822
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
= 58 245
imp 19830 89
all 19831
spec 15605 193 2155
spec 471 1 2155
mp 471 19833 19834
imp 857 186
imp 2886 19836
spec 18932 17 18933
spec 19837 112 19838
+ 193 5
= 19840 17
spec 651 5 2155
+ 6 17
= 19843 1
+ 51 13
+ 168 5
= 1 19846
= 19846 1
+ 51 17
+ 19849 5
= 19850 1
+ 51 18
= 19852 467
refl 9510
law 19854
subst 19853 8 13 17615 19855
+ 19849 1
+ 51 25
= 19857 19858
spec 9512 5 9513
spec 19859 1 19860
subst 19851 9510 19845 19856 19861
= 19846 13
= 168 1
+ 5 51
spec 16805 51 16806
+ 17 51
= 1 19867
= 19867 1
s 7327
s 7329
= 19871 193
refl 19870
law 19873
subst 19872 7327 5 7584 19874
addS 5 0
law 19876
subst 19869 19870 6 19875 19877
refl 19865
law 19879
subst 19868 19865 6 19878 19880
subst 19864 19865 9508 19866 19881
refl 7
law 19883
subst 19863 6 9508 19882 19884
subst 19848 9509 19845 19862 19885
subst 19847 7 19845 19886 19884
+ 467 5
spec 9512 1 9513
spec 9511 5 19889
= 19843 42
= 6 1
+ 1 51
spec 15 1 2155
spec 14 51 19894
= 1 19865
= 19865 1
+ 1 0
s 19898
= 19870 193
add0 1
law 19901
refl 19899
law 19903
subst 19900 19898 1 19902 19904
addS 1 0
law 19906
subst 19897 19899 193 19905 19907
refl 19893
law 19909
subst 19896 19893 193 19908 19910
subst 19892 19893 467 19895 19911
refl 19840
law 19913
subst 19891 193 467 19912 19914
subst 19844 19888 19845 19890 19915
subst 19844 19845 7 19887 19916
subst 19844 7 17 2155 19917
mp 19841 19842 19918
intro 19919
mp 653 19839 19920
mp 1770 19921 2155
mp 7091 19835 19922
* 15743 5
s 19190
= 19924 19925
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
* 14251 1
* 14250 14250
* 14250 19934
s 19935
= 19933 19936
imp 19937 89
all 19938
= 467 14250
imp 19940 89
all 19941
imp 19942 89
spec 581 610 2155
spec 8529 245 8530
mp 8519 19945 8532
mp 3161 19946 2155
mp 19943 19944 19947
* 307 309
s 19949
* 19950 5
s 19175
= 19951 19952
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
* 346 17
* 346 15742
* 19960 19961
+ 19962 5
* 15743 19963
= 19964 19925
imp 19965 89
all 19966
imp 19967 89
* 384 14250
* 12558 19969
+ 19970 1
spec 19957 19971 2155
* 14251 19971
* 14851 19970
s 19974
= 19973 19975
spec 19966 19970 2155
= 19964 1
* 14251 19970
+ 19979 19933
* 15743 19962
+ 19981 19924
= 19982 1
+ 19979 19936
* 15742 15742
* 15742 19985
s 19986
+ 19981 19987
= 19988 1
* 742 19970
s 19990
+ 19979 19991
* 14789 19962
s 19993
+ 19981 19994
= 19995 1
+ 14251 742
* 19997 19970
s 19998
+ 15743 14789
* 20000 19962
s 20001
* 1 19962
s 20003
= 20002 20004
= 1 14880
= 14880 1
+ 384 168
* 20008 386
s 20009
+ 346 384
* 20011 348
s 20012
= 20013 1
+ 14250 742
s 20015
= 1 20000
+ 15743 1
+ 15742 1
s 20019
= 20018 20020
spec 11 14250 2155
spec 20021 742 20022
refl 19997
law 20024
subst 20017 19997 20016 20023 20025
= 20013 193
* 20011 1
+ 793 538
= 20028 20029
+ 307 5
* 20031 1
+ 8661 59
= 20032 20033
all 20034
spec 80 384 2155
spec 20035 168 20036
spec 20030 386 20037
refl 20010
law 20039
subst 20027 20009 20015 20038 20040
subst 20014 20016 19997 20026 20041
s 8328
= 14880 20043
s 1455
= 1 20011
addS 384 17
law 20047
refl 20008
law 20049
subst 20046 20008 20045 20048 20050
= 307 193
+ 346 112
= 1 20053
refl 1455
law 20055
subst 20054 1455 127 2155 20056
refl 346
law 20058
subst 20052 127 1455 20057 20059
subst 17585 20045 20008 20051 20060
refl 14851
law 20062
subst 20044 346 20008 20061 20063
subst 20007 20010 19997 20042 20064
subst 20006 14851 19997 20065 20063
refl 19999
law 20067
subst 20005 19997 14851 20066 20068
+ 19979 19990
s 20070
+ 19981 19993
s 20072
= 20073 193
= 1 20001
* 20000 1
* 15743 1
* 14789 1
+ 20077 20078
= 20076 20079
+ 19950 5
* 20081 1
* 19950 1
+ 20083 59
= 20082 20084
all 20085
spec 80 14251 2155
spec 20086 742 20087
spec 20080 19970 20088
refl 19998
law 20090
subst 20075 19998 20070 20089 20091
refl 20071
law 20093
subst 20074 20070 19998 20092 20094
addS 19979 19990
law 20096
subst 19996 20071 19999 20095 20097
subst 19996 19999 19975 20069 20098
+ 19981 193
= 19988 20100
= 1 19993
= 19993 1
* 168 12558
* 386 19969
* 20104 20105
* 348 19961
* 1 20107
= 20108 19986
* 384 19960
= 1 20110
= 20110 1
* 384 284
* 346 14015
= 20114 793
refl 20113
law 20116
subst 20115 284 386 2155 20117
+ 19629 10439
+ 7678 20119
+ 5 20120
= 1 20114
= 20114 1
+ 5 7678
* 3507 20124
* 17564 18014
= 20126 1
+ 20124 20119
+ 18014 1
+ 17 19336
= 20129 20130
spec 17337 7678 17338
spec 20131 20119 20132
* 51 20124
* 112 20124
+ 20134 20135
* 51 18014
* 127 18014
+ 20137 20138
= 20139 1
+ 20124 20135
+ 18014 20138
= 20142 20129
= 20138 1
+ 10439 19629
+ 1 10485
= 19308 20146
spec 15 10439 2155
spec 20147 19629 20148
* 112 7678
+ 148 20150
* 127 7680
+ 146 20152
= 20153 1
+ 10439 20150
+ 10485 20152
= 20156 19308
= 20152 1
* 5 583
* 17 12288
= 20160 70
refl 20159
law 20162
subst 20161 583 7680 18367 20163
* 10439 17
* 10485 1
* 17 10952
= 20166 20167
spec 7704 112 7705
spec 20168 17 20169
* 148 17
* 146 112
= 20172 7712
refl 20171
law 20174
subst 20173 148 10439 18699 20175
= 1 20172
* 146 1
* 127 70
= 20178 20179
spec 10937 5 10938
spec 20180 17 20181
subst 20177 20171 20150 20182 20175
subst 20158 20171 20165 20176 20183
subst 20158 20165 20159 20170 20184
subst 20158 20159 19629 20164 20185
refl 20155
law 20187
subst 20157 20150 19629 20186 20188
+ 1 20152
= 20153 20190
refl 20151
law 20192
subst 20191 148 10439 18699 20193
subst 20154 20155 20145 20189 20194
* 127 25
+ 146 10952
= 20196 20197
* 245 8
+ 7708 10989
= 20199 20200
all 20201
spec 74 112 2155
spec 20202 5 20203
spec 20198 7678 20204
subst 20144 20151 20145 20195 20205
subst 20144 20145 20119 20149 20206
refl 20141
law 20208
subst 20143 20135 20119 20207 20209
+ 1 20138
= 20139 20211
= 20137 1
* 51 7678
+ 249 20214
+ 9810 18744
= 20216 1
+ 5 20214
+ 17 18744
= 20219 25
spec 56 7678 2155
refl 20218
law 20222
subst 20220 20214 7678 20221 20223
+ 1 18744
= 20216 20225
refl 20215
law 20227
subst 20226 249 5 11270 20228
subst 20217 20218 20124 20224 20229
spec 18764 7678 18765
subst 20213 20215 20124 20230 20231
refl 20136
law 20233
subst 20212 20134 20124 20232 20234
subst 20140 20141 20128 20210 20235
spec 18859 20124 18860
subst 20127 20136 20128 20236 20237
subst 20127 20128 20121 20133 20238
* 3507 284
* 17564 14015
= 20241 18857
= 14015 1
* 19849 5
* 3507 17
= 20245 1
+ 249 69
+ 9810 583
= 20248 1
+ 5 69
+ 17 583
= 20251 25
refl 20250
law 20253
subst 20252 69 7678 7737 20254
= 20248 19654
refl 20247
law 20257
subst 20256 249 5 11270 20258
subst 20249 20250 20124 20255 20259
= 18838 18841
spec 9874 17 9875
spec 20261 5 20262
subst 20246 20247 20124 20260 20263
= 14015 5288
= 384 1
spec 15292 51 15293
= 1 3510
= 3510 1
= 3519 193
add0 17
law 20271
refl 19871
law 20273
subst 20270 7329 17 20272 20274
addS 17 0
law 20276
subst 20269 19871 168 20275 20277
refl 19867
law 20279
subst 20268 19867 168 20278 20280
subst 20266 19867 19849 20267 20281
refl 284
law 20283
subst 20265 168 19849 20282 20284
subst 20243 20244 20124 20264 20285
refl 20240
law 20287
subst 20242 284 20124 20286 20288
* 1 14015
= 20114 20290
subst 20291 384 3507 3542 20117
subst 20123 20240 20125 20289 20292
subst 20123 20125 20121 20239 20293
subst 20122 20113 20121 20294 20117
+ 5 10439
* 19849 20296
+ 17 10485
* 3507 20298
= 20299 1
+ 7678 19629
+ 20296 20301
+ 7680 19728
+ 20298 20303
= 20304 1
+ 10439 20301
+ 5 20306
+ 10485 20303
+ 17 20308
= 20309 25
= 20308 1
+ 7678 20145
+ 10485 19728
+ 7680 20313
= 20314 19336
refl 20312
law 20316
subst 20315 20145 20119 20149 20317
+ 10485 19336
+ 7680 19308
= 20319 20320
+ 10441 8
+ 10441 1
+ 5 20323
= 20322 20324
all 20325
spec 34 10439 2155
spec 20326 7678 20327
spec 20321 19629 20328
subst 20311 20312 20120 20318 20329
refl 20307
law 20331
subst 20310 20306 20120 20330 20332
+ 20298 1
+ 17 19308
= 20334 20335
spec 17337 10439 17338
spec 20336 20301 20337
subst 20305 20307 20121 20333 20338
* 51 20296
* 17 20296
+ 20340 20341
* 51 20298
* 112 20298
+ 20343 20344
= 20345 1
+ 20296 20341
+ 20298 20344
= 20348 20334
= 20344 1
+ 69 19764
* 112 10485
+ 583 20352
= 20353 1
+ 7678 19764
+ 7680 20352
= 20356 19336
= 20352 1
* 7678 112
spec 7746 112 7747
* 583 127
= 20361 11030
refl 19774
law 20363
subst 20362 69 7678 7737 20364
= 1 20361
spec 19672 112 19673
subst 20366 19774 19764 20367 20364
subst 20358 19774 20359 20365 20368
subst 20358 20359 19629 20360 20369
refl 20355
law 20371
subst 20357 19764 19629 20370 20372
+ 1 20352
= 20353 20374
refl 20351
law 20376
subst 20375 69 7678 7737 20377
subst 20354 20355 20301 20373 20378
* 112 25
+ 583 489
= 20380 20381
spec 18211 5 18212
spec 20382 10439 20383
subst 20350 20351 20301 20379 20384
refl 20347
law 20386
subst 20349 20341 20301 20385 20387
+ 1 20344
= 20345 20389
= 20343 1
+ 249 19433
* 51 10485
+ 9810 20393
= 20394 1
+ 5 19433
+ 17 20393
= 20397 25
spec 56 10439 2155
refl 20396
law 20400
subst 20398 19433 10439 20399 20401
+ 1 20393
= 20394 20403
refl 20392
law 20405
subst 20404 249 5 11270 20406
subst 20395 20396 20296 20402 20407
spec 18764 10439 18765
subst 20391 20392 20296 20408 20409
refl 20342
law 20411
subst 20390 20340 20296 20410 20412
subst 20346 20347 20302 20388 20413
spec 20261 20296 20262
subst 20300 20342 20302 20414 20415
subst 20300 20302 20121 20339 20416
* 19849 12558
* 3507 19960
= 20419 18838
= 19960 1
* 3507 5
* 17564 17
= 20423 1
+ 249 148
+ 9810 146
= 20426 1
+ 5 148
+ 17 146
= 20429 25
refl 20428
law 20431
subst 20430 148 10439 18699 20432
+ 1 146
= 20426 20434
refl 20425
law 20436
subst 20435 249 5 11270 20437
subst 20427 20428 20296 20433 20438
spec 18859 5 18860
subst 20424 20425 20296 20439 20440
= 19960 5288
refl 12558
law 20443
subst 20442 384 3507 3542 20444
subst 20421 20422 20296 20441 20445
refl 20418
law 20447
subst 20420 12558 20296 20446 20448
* 1 19960
= 20110 20450
refl 20104
law 20452
subst 20451 168 19849 20282 20453
subst 20112 20418 20297 20449 20454
subst 20112 20297 20121 20417 20455
subst 20112 20121 20113 20295 20456
subst 20112 20113 14250 20118 20457
subst 20111 20104 14250 20458 20453
* 15742 1
= 20460 19986
= 1 20107
= 20107 1
* 386 384
* 20464 14250
* 348 346
* 20466 15742
* 1 15742
= 20467 20468
spec 8342 384 8343
refl 20465
law 20471
subst 20469 20464 14250 20470 20472
= 1 20467
* 20466 1
* 348 793
= 20475 20476
spec 8373 384 8374
spec 20477 14250 20478
subst 20474 20465 20105 20479 20472
subst 20463 20465 19934 20473 20480
refl 20105
law 20482
subst 20462 20105 19934 20481 20483
refl 19935
law 20485
subst 20461 19934 20105 20484 20486
subst 20109 14250 20104 20459 20487
* 19960 1
* 14789 20489
* 20110 7661
= 20490 20491
* 14835 59
* 790 11485
= 20493 20494
all 20495
* 9785 59
* 1376 70
= 20497 20498
all 20499
all 20500
spec 589 168 2155
spec 20501 386 20502
spec 20496 12558 20503
spec 20492 19969 20504
subst 20103 20106 19935 20488 20505
refl 19990
law 20507
subst 20102 19990 19935 20506 20508
refl 19984
law 20510
subst 20101 19935 19990 20509 20511
subst 19989 19992 19975 20099 20512
+ 19981 1
= 19982 20514
refl 19980
law 20516
subst 20515 19933 19936 2155 20517
subst 19983 19984 19975 20513 20518
+ 19962 1
* 15743 20520
+ 19981 20077
= 20521 20522
* 19950 8
+ 19951 20083
= 20524 20525
all 20526
spec 74 14251 2155
spec 20527 19970 20528
spec 20523 1 20529
subst 19978 19980 19975 20519 20530
mp 19976 19977 20531
intro 20532
mp 19968 19972 20533
intro 20534
mp 19959 2155 20535
intro 20536
gen 20537
mp 19939 19948 20538
intro 20539
dne 20540
mp 19932 2155 20541
intro 20542
gen 20543
mp 19832 19923 20544
intro 20545
dne 20546
mp 19829 2155 20547
intro 20548
gen 20549
mp 233 2155 20550
intro 20551
dne 20552
intro 20553
intro 20554
intro 20555
intro 20556
gen 20557
gen 20558
gen 20559
gen 20560
mp 631 19819 20561
intro 20562
* 12288 69
= 20564 1
* 112 83
* 112 69
* 127 20567
= 20568 1
* 112 11172
* 146 148
= 1 20571
spec 20180 70 20181
refl 585
law 20574
subst 20572 585 20570 20573 20575
= 20568 10952
= 20567 1
* 17 148
= 1 20579
= 20579 1
= 20579 70
refl 11172
law 20583
subst 20582 70 5288 19385 20584
subst 20581 19762 19625 19783 20585
subst 20580 11172 19625 20586 20584
* 17 64
= 20150 1
* 1 69
= 20159 59
refl 20590
law 20592
subst 20591 69 7678 7737 20593
* 5288 5
spec 19379 5 19380
* 70 5
= 20171 5288
refl 20597
law 20599
subst 20598 70 5288 19385 20600
= 1 20171
spec 7703 5 19390
subst 20602 20597 20588 20603 20600
subst 20589 20597 20595 20601 20604
subst 20589 20595 20590 20596 20605
subst 20589 20590 19625 20594 20606
= 20567 489
refl 83
law 20609
subst 20608 59 64 5291 20610
subst 20578 20588 19625 20607 20611
subst 20578 19625 11172 20587 20612
refl 20566
law 20614
subst 20577 83 11172 20613 20615
subst 20569 20570 585 20576 20616
spec 18675 59 18676
subst 20565 20566 585 20617 20618
gen 20619
gen 20620
gen 20621
gen 20622
mp 590 20563 20623
intro 20624
spec 572 1 2155
mp 480 20626 2155
* 17 19274
s 20628
= 1403 20629
imp 20630 89
all 20631
imp 20632 89
s 59
* 6 20634
= 20635 576
spec 20631 20634 2155
s 64
* 193 20638
* 1 1
* 1 20640
s 20641
= 20639 20642
subst 7039 5 193 2155 7119
* 6 5
s 20645
* 14477 20646
= 20647 1
+ 20640 20641
+ 20640 20649
+ 20640 20650
+ 1 20651
+ 1 20652
+ 1 20653
+ 51 20654
+ 51 20655
* 193 193
* 193 20657
s 20658
* 6 6
* 6 20660
s 20661
= 1 20662
= 20662 1
+ 20655 51
+ 574 575
+ 574 20666
+ 574 20667
+ 5 20668
+ 5 20669
+ 5 20670
+ 51 20671
+ 20672 51
= 20673 1
+ 20654 51
+ 51 20675
+ 20671 51
+ 51 20677
= 20678 467
= 20677 1
+ 51 20653
+ 1 20681
spec 18794 20653 18796
+ 20653 51
+ 1 20684
+ 20670 51
+ 5 20686
= 20687 8
= 20686 1
+ 51 20652
+ 1 20690
spec 18794 20652 18796
+ 20652 51
+ 1 20693
+ 20669 51
+ 5 20695
= 20696 8
= 20695 1
+ 51 20651
+ 1 20699
spec 18794 20651 18796
+ 20651 51
+ 1 20702
+ 20668 51
+ 5 20704
= 20705 8
= 20704 1
+ 51 20650
+ 20640 20708
+ 574 467
+ 574 1
+ 51 20711
= 20710 20712
+ 19274 8
+ 19274 1
+ 5 20715
= 20714 20716
all 20717
spec 34 20640 2155
spec 20718 51 20719
spec 20713 20650 20720
+ 20650 51
+ 20640 20722
+ 20667 51
+ 574 20724
= 20725 20711
= 20724 1
+ 51 20649
+ 20640 20728
spec 20713 20649 20720
+ 20649 51
+ 20640 20731
+ 20666 51
+ 574 20733
= 20734 20711
= 20733 1
+ 51 20641
+ 20640 20737
spec 20713 20641 20720
+ 20641 51
+ 20640 20740
+ 575 51
+ 574 20742
= 20743 20711
+ 575 1
+ 1 575
= 20745 20746
spec 15 20641 2155
spec 20747 51 20748
refl 20741
law 20750
subst 20744 20740 20737 20749 20751
+ 20666 1
+ 574 20745
= 20753 20754
+ 19274 5
+ 20756 1
= 20757 20714
all 20758
spec 23 20640 2155
spec 20759 20641 20760
spec 20755 51 20761
subst 20736 20741 20738 20752 20762
subst 20736 20738 20728 20739 20763
refl 20732
law 20765
subst 20735 20731 20728 20764 20766
+ 20667 1
+ 574 20753
= 20768 20769
spec 20759 20649 20760
spec 20770 51 20771
subst 20727 20732 20729 20767 20772
subst 20727 20729 20708 20730 20773
refl 20723
law 20775
subst 20726 20722 20708 20774 20776
+ 20668 1
+ 574 20768
= 20778 20779
spec 20759 20650 20760
spec 20780 51 20781
subst 20707 20723 20709 20777 20782
subst 20707 20709 20699 20721 20783
refl 20703
law 20785
subst 20706 20702 20699 20784 20786
+ 20669 1
+ 5 20778
= 20788 20789
spec 22 20651 17378
spec 20790 51 20791
subst 20698 20703 20700 20787 20792
subst 20698 20700 20690 20701 20793
refl 20694
law 20795
subst 20697 20693 20690 20794 20796
+ 20670 1
+ 5 20788
= 20798 20799
spec 22 20652 17378
spec 20800 51 20801
subst 20689 20694 20691 20797 20802
subst 20689 20691 20681 20692 20803
refl 20685
law 20805
subst 20688 20684 20681 20804 20806
+ 20671 1
+ 5 20798
= 20808 20809
spec 22 20653 17378
spec 20810 51 20811
subst 20680 20685 20682 20807 20812
subst 20680 20682 20655 20683 20813
refl 20676
law 20815
subst 20679 20675 20655 20814 20816
+ 20672 1
+ 51 20808
= 20818 20819
spec 9512 20654 9513
spec 20820 51 20821
subst 20674 20676 20656 20817 20822
s 20655
= 1 20673
+ 20655 0
s 20826
+ 20672 0
s 20828
= 20829 193
add0 20655
law 20831
refl 20827
law 20833
subst 20830 20826 20655 20832 20834
addS 20655 0
law 20836
subst 20674 20827 20824 20835 20837
refl 20665
law 20839
subst 20825 20665 20824 20838 20840
= 20662 193
= 20661 1
+ 1 20640
+ 1 20844
+ 51 20845
* 467 20846
+ 5 574
+ 5 20848
+ 51 20849
* 9508 20850
= 20851 1
+ 1 20650
+ 20846 20853
+ 5 20667
+ 20850 20855
= 20856 1
+ 20845 20853
+ 51 20858
+ 20849 20855
+ 51 20860
= 20861 467
= 20860 1
+ 20844 20853
+ 1 20864
+ 20848 20855
+ 5 20866
= 20867 8
= 20866 1
+ 20640 20853
+ 1 20870
+ 574 20855
+ 5 20872
= 20873 8
+ 574 8
+ 5 20711
= 20875 20876
spec 20718 1 20719
spec 20877 20650 20878
refl 20871
law 20880
subst 20874 20870 20652 20879 20881
+ 20848 1
= 20883 20876
spec 22 20640 17378
spec 20884 20853 20885
subst 20869 20871 20653 20882 20886
refl 20865
law 20888
subst 20868 20864 20653 20887 20889
+ 20849 1
+ 5 20883
= 20891 20892
spec 22 20844 17378
spec 20893 20853 20894
subst 20863 20865 20654 20890 20895
refl 20859
law 20897
subst 20862 20858 20654 20896 20898
+ 20850 1
+ 51 20891
= 20900 20901
spec 9512 20845 9513
spec 20902 20853 20903
subst 20857 20859 20655 20899 20904
* 51 20846
* 1 20846
+ 20906 20907
* 51 20850
* 5 20850
+ 20909 20910
= 20911 1
+ 20846 20907
+ 20850 20910
= 20914 20900
= 20910 1
* 1 20845
+ 52 20917
* 5 20849
+ 7589 20919
= 20920 1
+ 1 20917
+ 5 20919
= 20923 8
= 20919 1
* 1 20844
+ 20640 20926
* 5 20848
+ 574 20928
= 20929 20711
* 5 8
+ 574 59
= 20931 20932
spec 73 1 17477
spec 20933 20640 20934
refl 20927
law 20936
subst 20930 20926 20649 20935 20937
spec 20933 20844 20934
subst 20925 20927 20650 20938 20939
refl 20922
law 20941
subst 20924 20917 20650 20940 20942
+ 1 20919
= 20920 20944
refl 20918
law 20946
subst 20945 52 1 7592 20947
subst 20921 20922 20853 20943 20948
spec 17491 20845 17492
subst 20916 20918 20853 20949 20950
refl 20913
law 20952
subst 20915 20907 20853 20951 20953
+ 1 20910
= 20911 20955
= 20909 1
* 51 20845
+ 19430 20958
* 51 20849
+ 19430 20960
= 20961 1
+ 51 20958
+ 51 20960
= 20964 467
= 20960 1
* 51 20844
+ 55 20967
* 51 20848
+ 249 20969
= 20970 1
+ 1 20967
+ 5 20969
= 20973 8
= 20969 1
* 51 20640
+ 55 20976
* 51 574
+ 249 20978
= 20979 1
+ 1 20976
+ 5 20978
= 20982 8
spec 56 20640 2155
refl 20981
law 20985
subst 20983 20976 20640 20984 20986
+ 1 20978
= 20979 20988
refl 20977
law 20990
subst 20989 55 1 11651 20991
subst 20980 20981 20844 20987 20992
spec 11107 1 11108
spec 11106 20640 20994
subst 20975 20977 20844 20993 20995
refl 20972
law 20997
subst 20974 20967 20844 20996 20998
+ 1 20969
= 20970 21000
refl 20968
law 21002
subst 21001 55 1 11651 21003
subst 20971 20972 20845 20999 21004
spec 11106 20844 20994
subst 20966 20968 20845 21005 21006
refl 20963
law 21008
subst 20965 20958 20845 21007 21009
+ 1 20960
= 20961 21011
refl 20959
law 21013
subst 21012 19430 51 19445 21014
subst 20962 20963 20846 21010 21015
spec 19452 20845 19453
subst 20957 20959 20846 21016 21017
refl 20908
law 21019
subst 20956 20906 20846 21018 21020
subst 20912 20913 20854 20954 21021
spec 9874 1 9875
spec 9873 20846 21023
subst 20852 20908 20854 21022 21024
subst 20852 20854 20655 20905 21025
* 467 20657
* 9508 20660
= 21028 9871
= 20660 1
* 467 467
* 9508 9508
= 21032 1
+ 467 20844
spec 9511 20844 19889
* 1 467
+ 19450 21036
* 51 9508
* 5 9508
+ 21038 21039
= 21040 1
+ 467 21036
+ 9508 21039
= 21043 9509
= 21039 1
+ 52 20640
+ 7589 574
+ 1 574
= 21047 21048
refl 21046
law 21050
subst 21049 52 1 7592 21051
spec 17491 1 17492
subst 21045 21046 20844 21052 21053
refl 21042
law 21055
subst 21044 21036 20844 21054 21056
+ 1 21039
= 21040 21058
= 21038 1
+ 19430 249
= 21061 1
+ 51 55
+ 51 249
= 21064 467
refl 21063
law 21066
subst 21065 55 1 11651 21067
+ 1 249
= 21061 21069
refl 19451
law 21071
subst 21070 19430 51 19445 21072
subst 21062 21063 467 21068 21073
spec 19452 1 19453
subst 21060 19451 467 21074 21075
refl 21037
law 21077
subst 21059 19450 467 21076 21078
subst 21041 21042 21034 21057 21079
spec 9873 467 21023
subst 21033 21037 21034 21080 21081
subst 21033 21034 20846 21035 21082
* 467 193
* 9508 6
= 21085 9871
refl 21084
law 21087
subst 21086 193 467 19912 21088
* 1 6
= 20660 21090
refl 20657
law 21092
subst 21091 193 467 19912 21093
subst 21030 21084 21031 21089 21094
subst 21030 21031 20846 21083 21095
refl 21027
law 21097
subst 21029 20657 20846 21096 21098
* 1 20660
= 20661 21100
refl 20658
law 21102
subst 21101 193 467 19912 21103
subst 20843 21027 20847 21099 21104
subst 20843 20847 20655 21026 21105
refl 20659
law 21107
subst 20842 20658 20655 21106 21108
subst 20664 20824 20665 20841 21109
subst 20664 20665 20656 20823 21110
subst 20663 20659 20656 21111 21108
+ 51 467
+ 51 20844
* 21113 21114
+ 51 9508
+ 51 20848
* 21116 21117
= 21118 1
+ 1 20853
+ 51 21120
+ 21114 21121
+ 5 20855
+ 51 21123
+ 21117 21124
= 21125 1
+ 20844 21121
+ 51 21127
+ 20848 21124
+ 51 21129
= 21130 467
= 21129 1
+ 20640 21121
+ 1 21133
+ 574 21124
+ 5 21135
= 21136 8
= 21135 1
+ 20640 21120
+ 51 21139
+ 574 21123
+ 51 21141
= 21142 467
= 21141 1
spec 20877 20853 20878
subst 21144 20871 20653 20882 21145
refl 21140
law 21147
subst 21143 21139 20653 21146 21148
spec 20713 21120 20720
subst 21138 21140 20681 21149 21150
refl 21134
law 21152
subst 21137 21133 20681 21151 21153
spec 20884 21121 20885
subst 21132 21134 20682 21154 21155
subst 21132 20682 20655 20683 21156
refl 21128
law 21158
subst 21131 21127 20655 21157 21159
+ 21117 1
+ 51 20883
= 21161 21162
spec 9512 20844 9513
spec 21163 21121 21164
subst 21126 21128 20656 21160 21165
* 51 21114
* 467 21114
+ 21167 21168
* 51 21117
* 9508 21117
+ 21170 21171
= 21172 1
+ 21114 21168
+ 21117 21171
= 21175 21161
= 21171 1
+ 1 20649
+ 21114 21178
+ 5 20666
+ 21117 21180
= 21181 1
+ 20844 21178
+ 51 21183
+ 20848 21180
+ 51 21185
= 21186 467
= 21185 1
+ 20640 21178
+ 1 21189
+ 574 21180
+ 5 21191
= 21192 8
spec 20877 20649 20878
refl 21190
law 21195
subst 21193 21189 20853 21194 21196
spec 20884 21178 20885
subst 21188 21190 21120 21197 21198
refl 21184
law 21200
subst 21187 21183 21120 21199 21201
spec 21163 21178 21164
subst 21182 21184 21121 21202 21203
* 1 21114
+ 21167 21205
* 5 21117
+ 21170 21207
= 21208 1
+ 21114 21205
+ 21117 21207
= 21211 21161
= 21207 1
+ 52 20926
+ 7589 20928
= 21215 1
+ 1 20926
+ 5 20928
= 21218 8
refl 21217
law 21220
subst 21219 20926 20649 20935 21221
+ 1 20928
= 21215 21223
refl 21214
law 21225
subst 21224 52 1 7592 21226
subst 21216 21217 21178 21222 21227
spec 17491 20844 17492
subst 21213 21214 21178 21228 21229
refl 21210
law 21231
subst 21212 21205 21178 21230 21232
+ 1 21207
= 21208 21234
= 21170 1
+ 19430 20967
+ 19430 20969
= 21238 1
+ 51 20967
+ 51 20969
= 21241 467
refl 21240
law 21243
subst 21242 20967 20844 20996 21244
= 21238 21000
refl 21237
law 21247
subst 21246 19430 51 19445 21248
subst 21239 21240 21114 21245 21249
spec 19452 20844 19453
subst 21236 21237 21114 21250 21251
refl 21206
law 21253
subst 21235 21167 21114 21252 21254
subst 21209 21210 21179 21233 21255
spec 9873 21114 21023
subst 21177 21206 21179 21256 21257
subst 21177 21179 21121 21204 21258
refl 21174
law 21260
subst 21176 21168 21121 21259 21261
+ 1 21171
= 21172 21263
refl 21169
law 21265
subst 21264 21167 21114 21252 21266
subst 21173 21174 21122 21262 21267
* 21116 1
+ 55 9871
= 21269 21270
spec 9874 467 9875
spec 21271 21114 21272
subst 21119 21169 21122 21268 21273
subst 21119 21122 20656 21166 21274
* 193 1
s 21276
* 21113 21277
* 21116 20646
= 21279 21269
= 20646 1
+ 20844 51
+ 20848 51
= 21283 1
+ 51 20640
+ 1 21285
spec 18794 20640 18796
+ 20640 51
+ 1 21288
+ 574 51
+ 5 21290
= 21291 8
= 20711 21048
spec 15 20640 2155
spec 21293 51 21294
refl 21289
law 21296
subst 21292 21288 21285 21295 21297
spec 20884 51 20885
subst 21284 21289 21286 21298 21299
subst 21284 21286 21114 21287 21300
s 20844
= 1 21283
+ 20844 0
s 21304
+ 20848 0
s 21306
= 21307 193
add0 20844
law 21309
refl 21305
law 21311
subst 21308 21304 20844 21310 21312
addS 20844 0
law 21314
subst 21284 21305 21302 21313 21315
refl 21282
law 21317
subst 21303 21282 21302 21316 21318
= 20646 193
= 20645 1
* 467 1
* 9508 5
= 21323 1
+ 55 20640
+ 249 574
= 21326 21048
refl 21325
law 21328
subst 21327 55 1 11651 21329
spec 9873 1 21023
subst 21324 21325 20844 21330 21331
= 20645 64
refl 21276
law 21334
subst 21333 193 467 19912 21335
subst 21321 21322 20844 21332 21336
refl 21277
law 21338
subst 21320 21276 20844 21337 21339
subst 21281 21302 21282 21319 21340
subst 21281 21282 21114 21301 21341
refl 21278
law 21343
subst 21280 21277 21114 21342 21344
* 1 20646
= 20647 21346
s 193
= 14477 1
+ 467 51
+ 9508 51
= 21351 1
+ 51 19893
+ 51 19865
= 21354 467
refl 21353
law 21356
subst 21355 19893 467 19895 21357
spec 9511 51 19889
subst 21352 21353 21113 21358 21359
s 467
= 1 21351
+ 467 0
s 21363
+ 9508 0
s 21365
= 21366 193
add0 467
law 21368
refl 21364
law 21370
subst 21367 21363 467 21369 21371
addS 467 0
law 21373
subst 21352 21364 21361 21372 21374
refl 21350
law 21376
subst 21362 21350 21361 21375 21377
= 14477 193
refl 21348
law 21380
subst 21379 193 467 19912 21381
subst 21349 21361 21350 21378 21382
subst 21349 21350 21113 21360 21383
* 21348 21277
refl 21385
law 21386
subst 21347 21348 21113 21384 21387
subst 20648 21278 21115 21345 21388
subst 20648 21115 20656 21275 21389
subst 20648 20656 20659 21112 21390
subst 20643 193 5 20644 21391
mp 20636 20637 21392
intro 21393
mp 20633 2155 21394
intro 21395
gen 21396
mp 196 20627 21397
intro 21398
dne 21399
intro 21400
gen 21401
mp 582 20625 21402
intro 21403
spec 5241 1 5242
mp 480 21405 2155
mp 2252 21406 6124
intro 21407
mp 192 6136 21408
intro 21409
gen 21410
mp 573 21404 21411
intro 21412
imp 560 89
all 21414
= 16120 17
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
imp 838 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
* 193 5
spec 550 21426 2155
spec 21425 17 21427
imp 846 89
all 21429
imp 21430 89
spec 21429 1 2155
imp 16127 846
* 611 1
+ 21434 5
= 21435 386
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
imp 13980 21440
imp 21441 89
imp 21442 13989
all 21443
= 553 348
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
imp 274 21449
imp 21450 89
= 348 276
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 274 21456
imp 21457 89
imp 21451 21458
all 21459
all 21460
spec 564 112 2155
spec 21461 17 21462
spec 21444 5 21463
spec 21433 1 21464
mp 560 21465 2155
mp 283 21432 21466
intro 21467
mp 21431 2155 21468
intro 21469
gen 21470
mp 21415 21428 21471
intro 21472
dne 21473
gen 21474
gen 21475
gen 21476
mp 571 21413 21477
intro 21478
mp 559 2155 16266
intro 21480
dne 21481
mp 274 2155 21482
mp 557 2155 2155
intro 21484
intro 21485
mp 559 2155 21486
intro 21487
dne 21488
spec 694 1 2155
= 1 16279
subst 21491 553 127 2155 16287
subst 12521 553 276 16288 21492
mp 277 21490 21493
intro 21494
mp 696 2155 21495
intro 21496
gen 21497
mp 556 21489 21498
intro 21499
dne 21500
mp 280 21483 21501
intro 21502
intro 21503
gen 21504
gen 21505
gen 21506
gen 21507
mp 565 21479 21508
intro 21509
= 539 168
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
imp 537 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
imp 549 21520
all 21521
= 7 168
imp 21523 89
all 21524
imp 21525 89
+ 1403 5
= 21527 0
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
imp 21526 21532
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
ind 549
+ 58 0
= 21539 0
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
imp 471 21544
imp 21545 89
spec 21535 0 2155
mp 471 2155 19834
* 193 0
+ 21549 0
= 21550 0
spec 21541 0 2155
* 6 0
+ 21553 0
= 21554 1
mul0 193
law 21556
add0 21549
law 21558
subst 21555 21549 0 21557 21559
mp 21551 21552 21560
intro 21561
mp 21543 21548 21562
intro 21563
mp 21546 21547 21564
intro 21565
mp 21537 21538 21566
+ 793 5
= 21568 384
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
imp 7133 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
mp 543 2155 2155
intro 21579
intro 21580
mp 545 2155 21581
intro 21582
dne 21583
+ 8661 5
= 21585 346
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
imp 19037 21590
imp 21591 89
imp 21592 89
all 21593
imp 21594 89
= 6 384
imp 21596 89
= 3001 346
imp 21598 89
all 21599
imp 21600 89
+ 793 168
= 21602 384
imp 21603 89
all 21604
imp 21605 89
imp 21606 89
imp 21601 21607
imp 21608 89
spec 21593 6 2155
imp 19864 89
imp 21611 6572
imp 2290 21612
spec 210 6 2155
spec 21613 384 21614
mp 15490 21615 2155
mp 21597 21616 2155
mp 21601 2155 21617
+ 538 6
= 21619 168
spec 21604 1 2155
+ 790 168
= 21622 1
s 539
s 16309
= 21625 193
refl 21624
law 21627
subst 21626 539 17 2155 21628
addS 538 5
law 21630
subst 21623 21624 168 21629 21631
mp 21620 21621 21632
intro 21633
mp 21606 21618 21634
intro 21635
mp 21609 21610 21636
intro 21637
mp 21595 2155 21638
intro 21639
+ 793 0
= 21641 384
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
imp 8523 21646
imp 21647 89
spec 21593 0 2155
spec 471 112 2155
mp 8523 2155 21650
* 384 193
+ 21652 0
= 21653 168
spec 21643 193 2155
+ 16708 0
= 21656 1
+ 538 384
= 16553 1
+ 64 1
+ 64 168
= 21660 21661
= 1 346
= 1 168
refl 6
law 21665
subst 21664 6 384 2155 21666
refl 384
law 21668
subst 21663 384 6 21667 21669
+ 58 6
refl 21671
law 21672
subst 21662 6 384 21670 21673
subst 21659 21619 168 21632 21674
mulS 384 1
law 21676
add0 21652
law 21678
subst 21657 21652 21658 21677 21679
subst 21657 21658 168 21675 21680
mp 21654 21655 21681
intro 21682
mp 21645 21651 21683
intro 21684
mp 21648 21649 21685
intro 21686
mp 21595 2155 21687
intro 21688
mp 21597 21640 21689
intro 21690
dne 21691
mp 21595 2155 21692
intro 21693
gen 21694
mp 542 21584 21695
intro 21696
dne 21697
intro 21698
mp 545 2155 16444
intro 21700
dne 21701
mp 537 21699 21702
mp 21578 2155 21703
intro 21704
gen 21705
mp 548 2155 21706
intro 21707
dne 21708
intro 21709
gen 21710
mp 21522 21567 21711
gen 21712
mp 551 21510 21713
intro 21714
imp 6577 519
imp 480 21716
all 21717
imp 21718 523
imp 21719 89
imp 21720 89
imp 480 21721
imp 21722 89
imp 21723 89
all 21724
imp 21725 89
imp 531 21726
all 21727
imp 6062 519
imp 480 21729
all 21730
imp 21731 200
imp 21732 89
imp 21733 89
imp 480 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
ind 531
= 59 168
imp 21741 89
all 21742
imp 21743 89
imp 6062 21744
imp 480 21745
all 21746
imp 102 89
imp 21747 21748
imp 21749 89
imp 21750 89
imp 471 21751
imp 21752 89
spec 21737 193 2155
= 467 0
imp 21755 89
all 21756
imp 21757 89
spec 181 0 2155
spec 2849 1 2850
spec 2848 0 21760
mp 480 21761 2155
mp 6062 21762 2155
mp 21758 21759 21763
intro 21764
dne 21765
intro 21766
intro 21767
gen 21768
mp 21747 2155 21769
mp 102 21770 16102
intro 21771
mp 21750 21548 21772
intro 21773
mp 21753 21754 21774
intro 21775
mp 21739 21740 21776
= 8 346
imp 21778 89
all 21779
imp 21780 89
imp 21781 519
imp 480 21782
all 21783
imp 857 89
imp 21784 21785
imp 21786 89
imp 21787 89
imp 480 21788
imp 21789 89
imp 21790 89
all 21791
imp 21792 89
* 5 168
= 467 21794
imp 21795 89
all 21796
imp 21797 89
* 17 384
= 59 21799
imp 21800 89
all 21801
imp 21802 89
imp 6577 21803
imp 480 21804
all 21805
= 113 21794
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 21806 21811
imp 21812 89
imp 21813 89
imp 21798 21814
imp 21815 89
spec 21791 21090 2155
= 467 168
imp 21818 89
all 21819
imp 21820 89
spec 487 1 2155
spec 486 6 21822
mp 480 21823 2155
spec 471 5 2155
mp 21821 21824 21825
mp 21798 2155 21826
imp 21664 89
= 70 112
imp 21829 89
all 21830
imp 21831 89
= 70 148
imp 21833 89
all 21834
imp 21835 89
imp 21832 21836
spec 500 1 2155
spec 499 5 21838
spec 21837 168 21839
imp 598 646
imp 480 21841
spec 21842 1 2155
mp 480 21843 2155
spec 502 17 19156
spec 209 168 19154
mp 6577 21846 2155
mp 21828 21847 2155
mp 537 21845 21848
mp 515 21844 21849
mp 519 21840 21850
mp 21803 2155 21851
intro 21852
= 64 21794
spec 21801 5 2155
= 5288 21799
subst 2270 1 168 2155 2275
* 1 384
= 538 21858
spec 66 168 2155
spec 21859 5 21860
subst 21856 168 1 21857 21861
mp 21854 21855 21862
intro 21863
mp 21803 2155 21864
intro 21865
mp 21828 21853 21866
intro 21867
dne 21868
intro 21869
intro 21870
gen 21871
mp 21806 2155 21872
= 8 21794
imp 21874 89
all 21875
imp 21876 89
spec 15286 1 15287
spec 2869 21090 21878
mp 121 21879 2155
spec 510 1 2155
spec 509 6 21881
mp 21821 21882 21825
mp 21877 21880 21883
mp 21810 21873 21884
intro 21885
mp 21813 21827 21886
intro 21887
mp 21816 21817 21888
intro 21889
intro 21890
mp 121 2155 2155
intro 21892
intro 21893
mp 524 2155 21894
intro 21895
dne 21896
mp 121 21891 21897
intro 21898
mp 522 2155 2155
intro 21900
intro 21901
mp 524 2155 21902
intro 21903
dne 21904
mp 522 21899 21905
intro 21906
mp 525 2155 2155
intro 21908
intro 21909
mp 527 2155 21910
intro 21911
dne 21912
mp 525 21907 21913
intro 21914
mp 527 2155 15455
intro 21916
dne 21917
mp 480 21915 21918
intro 21919
mp 528 21920 2155
mp 21793 2155 21921
intro 21922
gen 21923
mp 530 2155 21924
intro 21925
dne 21926
intro 21927
gen 21928
mp 21728 21777 21929
gen 21930
mp 533 21715 21931
intro 21932
+ 17431 1
= 21934 69
imp 21935 89
all 21936
imp 21937 89
= 25 17431
imp 21939 89
all 21940
imp 21941 89
= 113 18197
imp 21943 89
all 21944
imp 21945 89
+ 18197 1
= 21947 5
imp 21948 89
all 21949
imp 21950 89
imp 21951 121
imp 21946 21952
spec 2870 7589 2871
spec 21953 59 21954
= 5 7589
imp 2156 121
spec 110 5 2155
spec 21957 7589 21958
= 1 17431
refl 7589
law 21961
subst 21960 7589 5 17449 21962
mp 21956 21959 21963
mp 21942 21955 21964
= 21947 148
imp 21966 89
all 21967
imp 21968 89
imp 480 21969
imp 2330 21970
= 147 18208
imp 21972 89
all 21973
imp 21974 89
imp 108 21975
imp 2386 21976
all 21977
+ 7683 1
= 21979 148
imp 21980 89
all 21981
imp 21982 89
imp 108 21983
imp 2940 21984
all 21985
all 21986
spec 157 5 2155
spec 21987 5 21988
spec 21978 51 21989
spec 21971 1 21990
mp 7299 21991 15484
mp 480 21992 2155
mp 21938 21965 21993
intro 21994
gen 21995
gen 21996
mp 511 21933 21997
intro 21998
+ 19867 1
= 22000 19865
imp 22001 89
all 22002
imp 22003 89
= 9945 18
imp 22005 89
all 22006
imp 22007 89
imp 22008 2867
all 22009
spec 166 5 2155
spec 22010 1 22011
spec 164 51 22012
= 169 19865
imp 22014 89
all 22015
imp 22016 89
= 22000 168
imp 22018 89
all 22019
imp 22020 89
+ 3510 1
= 22022 384
imp 22023 89
all 22024
imp 22025 89
= 22022 5
imp 22027 89
all 22028
imp 22029 89
imp 2290 22030
imp 22026 22031
+ 3515 1
= 22033 17
imp 22034 89
all 22035
imp 22036 89
= 22033 5
imp 22038 89
all 22039
imp 22040 89
imp 108 22041
imp 22037 22042
all 22043
spec 125 19865 2155
spec 22044 6 22045
spec 22032 19893 22046
= 19865 6
imp 19869 22030
spec 110 19865 2155
spec 22049 6 22050
subst 21664 6 9508 19882 21666
subst 19869 9508 6 22052 19866
mp 22048 22051 22053
mp 22021 22047 22054
= 7 19865
imp 22056 89
all 22057
imp 22058 89
= 385 168
imp 22060 89
all 22061
imp 22062 89
imp 186 2290
imp 22063 22064
spec 13147 193 13148
spec 22065 19893 22066
mp 173 22067 2155
= 193 19893
imp 19892 186
spec 110 193 2155
spec 22070 19893 22071
subst 19896 19893 467 19895 19910
subst 19892 467 19893 22073 19912
mp 22069 22072 22074
mp 22059 22068 22075
mp 22017 22055 22076
mp 22004 22013 22077
intro 22078
gen 22079
gen 22080
mp 504 21999 22081
intro 22082
= 10952 583
imp 22084 89
all 22085
imp 22086 89
* 112 64
= 22088 69
spec 22085 64 2155
* 127 7678
= 22091 1
* 489 5
* 18208 17
= 22094 5288
refl 22093
law 22096
subst 22095 489 17 2155 22097
= 1 22094
spec 10937 1 10938
spec 18243 5 22100
subst 22099 22093 22088 22101 22097
subst 22092 22093 69 22098 22102
mp 22089 22090 22103
intro 22104
mp 22087 2155 22105
intro 22106
gen 22107
mp 492 2155 22108
intro 22109
dne 22110
intro 22111
gen 22112
gen 22113
gen 22114
mp 501 22083 22115
intro 22116
+ 19430 1
= 22118 69
imp 22119 89
all 22120
imp 22121 89
= 467 19430
imp 22123 89
all 22124
imp 22125 89
= 22118 5
imp 22127 89
all 22128
imp 22129 89
imp 22130 480
imp 22126 22131
spec 2849 19430 2850
spec 22132 59 22133
= 51 19430
imp 2200 480
spec 110 51 2155
spec 22136 19430 22137
= 1 19430
refl 19430
law 22140
subst 22139 19430 51 19445 22141
mp 22135 22138 22142
mp 22126 22134 22143
= 22118 148
imp 22145 89
all 22146
imp 22147 89
imp 480 22148
imp 723 22149
= 16976 18208
imp 22151 89
all 22152
imp 22153 89
imp 108 22154
imp 594 22155
all 22156
spec 16991 5 16992
spec 22157 51 22158
spec 22150 1 22159
mp 476 22160 2155
mp 480 22161 2155
mp 22122 22144 22162
intro 22163
intro 22164
gen 22165
gen 22166
mp 488 22117 22167
intro 22168
imp 97 471
spec 175 0 2155
spec 22170 1 22171
mp 97 22172 6090
gen 22173
mp 472 22169 22174
intro 22175
= 51 256
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
imp 254 22181
imp 22182 89
= 51 276
imp 22184 89
all 22185
imp 22186 89
imp 22187 89
imp 274 22188
imp 22189 89
= 51 295
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
imp 293 22195
imp 22196 89
imp 22190 22197
imp 451 22198
all 22199
all 22200
imp 22183 89
imp 22201 22202
imp 22203 89
imp 22204 89
imp 22183 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
spec 464 51 2155
s 19430
= 248 22212
imp 22213 89
all 22214
imp 22215 89
* 1 22212
+ 22217 51
= 51 22218
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
imp 22216 22223
imp 22224 89
* 168 51
s 22226
= 7 22227
imp 22228 89
all 22229
imp 22230 89
* 1 22227
+ 22232 5
= 51 22233
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 22231 22238
imp 22239 89
* 287 51
s 22241
= 286 22242
imp 22243 89
all 22244
imp 22245 89
* 1 22242
+ 22247 284
= 51 22248
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
imp 22246 22253
imp 22254 89
imp 22240 22255
imp 451 22256
all 22257
all 22258
imp 22225 89
imp 22259 22260
imp 22261 89
imp 22262 89
imp 22225 22263
imp 22264 89
spec 22208 51 2155
+ 247 0
= 22267 22212
spec 22214 0 2155
= 22267 1
+ 51 51
= 1 22212
= 22212 1
= 1 22271
= 22271 1
+ 51 0
s 22276
= 22277 193
refl 22277
law 22279
subst 22278 22276 51 7141 22280
addS 51 0
law 22282
subst 22275 22277 247 22281 22283
refl 22271
law 22285
subst 22274 22271 247 22284 22286
= 22212 193
refl 22212
law 22289
subst 22288 19430 51 19445 22290
subst 22273 247 22271 22287 22291
subst 22272 22212 22271 22292 22290
+ 22271 0
add0 22271
law 22295
= 22267 19898
refl 22267
law 22298
subst 22297 247 22271 22287 22299
subst 22270 22294 22271 22296 22300
subst 22270 22271 22212 22293 22301
mp 22268 22269 22302
intro 22303
mp 22216 2155 22304
* 0 22212
+ 22306 51
= 51 22307
spec 22220 0 2155
= 1 22307
= 22307 1
+ 0 51
spec 3 51 2155
= 22307 19893
= 22306 1
* 0 22271
spec 49 22271 2155
= 22306 48
refl 22306
law 22319
subst 22318 22212 22271 22292 22320
subst 22315 22316 0 22317 22321
refl 22307
law 22323
subst 22314 22306 0 22322 22324
subst 22311 22312 51 22313 22325
subst 22310 22307 51 22326 22324
mp 22308 22309 22327
intro 22328
mp 22222 22305 22329
intro 22330
mp 22225 2155 22331
mp 22259 2155 15533
mp 22225 22333 22331
intro 22334
mp 22262 22332 22335
intro 22336
mp 22265 22266 22337
intro 22338
mp 22210 22211 22339
intro 22340
mp 466 22176 22341
intro 22342
intro 2261
mp 243 2155 22344
spec 13147 1 13148
spec 18931 5 22346
mp 186 22347 2155
mp 204 22348 2155
mp 7294 15520 22349
intro 22350
dne 22351
intro 22352
mp 441 22345 22353
intro 22354
intro 22355
gen 22356
gen 22357
mp 447 22343 22358
intro 22359
mp 186 2155 16784
intro 22361
dne 22362
intro 22363
gen 22364
gen 22365
mp 241 22360 22366
intro 22367
imp 2270 89
spec 209 5 19154
imp 523 515
spec 206 5 2155
spec 22371 1 22372
mp 200 22373 2155
mp 204 22370 22374
spec 21957 1 21958
subst 2270 1 5 2155 2275
mp 104 22376 22377
mp 108 2155 22378
intro 22379
mp 22369 22375 22380
intro 22381
gen 22382
gen 22383
mp 237 22368 22384
intro 22385
imp 117 89
= 221 220
* 112 193
= 220 22389
imp 22390 6618
imp 1770 22391
= 22389 221
= 112 5
imp 22393 22394
imp 2867 22395
all 22396
spec 226 5 2155
spec 22397 17 22398
spec 22392 1 22399
imp 21785 598
spec 206 17 2155
spec 22401 5 22402
mp 22387 22403 2155
mp 609 22400 22404
* 112 6
= 1 22406
refl 220
law 22408
subst 22407 220 221 2155 22409
mp 22388 22405 22410
subst 7039 5 17 22411 7119
mp 37 2155 22412
intro 22413
= 22389 220
imp 22415 6616
imp 132 22416
* 127 193
= 22418 221
= 127 5
imp 22419 22420
imp 15283 22421
all 22422
spec 226 17 2155
spec 22423 5 22424
spec 22417 1 22425
mp 117 22426 2155
mp 222 22427 2155
mp 37 2155 22428
intro 22429
mp 22387 22414 22430
intro 22431
dne 22432
intro 22433
gen 22434
gen 22435
gen 22436
mp 230 22386 22437
intro 22438
= 21090 0
= 127 128
= 1 3520
refl 3518
law 22443
subst 22442 3518 112 3524 22444
subst 22441 0 1 6124 22445
subst 7670 113 17 2155 22446
intro 22447
= 21660 0
= 11205 0
imp 22450 191
spec 218 64 2155
spec 22451 1 22452
+ 7678 5
= 22454 1
= 1 21794
mulS 1 5
law 22457
refl 21090
law 22459
subst 22456 21090 21660 22458 22460
subst 22455 21090 0 2155 22461
mp 22449 22453 22462
mp 191 22448 22463
intro 22464
+ 22406 21090
+ 22406 0
= 22466 22467
+ 1 21794
= 22469 19898
= 21794 0
imp 22470 22471
+ 1 21799
= 22473 13
= 21799 5
imp 22474 22475
all 22476
spec 46 21090 2155
spec 22477 0 22478
spec 22472 22406 22479
* 127 168
+ 22481 21794
= 22482 1
* 113 6
* 5164 168
= 22485 1
* 17 6
* 112 168
= 22488 1
+ 22481 0
= 1 22490
add0 22406
law 22492
refl 22467
law 22494
subst 22491 22467 22406 22493 22495
= 1 22481
refl 22406
law 22498
subst 22497 22406 22487 2155 22499
subst 22489 22406 22467 22496 22500
* 1 168
= 22485 22502
refl 22484
law 22504
subst 22503 113 17 2155 22505
subst 22486 22487 22467 22501 22506
+ 10439 112
+ 64 22508
+ 1 22509
= 1 22485
* 3582 9508
* 3546 19849
= 22513 1
+ 1 64
+ 22515 22508
+ 20124 1
+ 5 11205
= 22517 22518
spec 22 64 17378
spec 22519 22508 22520
* 1 9508
* 112 9508
+ 22522 22523
* 5 19849
* 127 19849
+ 22525 22526
= 22527 1
+ 22515 22523
+ 20124 22526
= 22530 22517
= 22526 1
+ 112 10439
spec 3512 10439 3513
+ 18197 148
* 127 51
+ 22536 146
= 22537 1
+ 112 148
+ 127 146
= 22540 128
refl 22539
law 22542
subst 22541 148 10439 18699 22543
= 22537 20434
spec 53 112 2155
refl 22535
law 22547
subst 22545 18197 112 22546 22548
subst 22538 22539 22533 22544 22549
* 127 467
+ 22536 10952
= 22551 22552
spec 20202 51 20203
spec 22553 5 22554
subst 22532 22535 22533 22550 22555
subst 22532 22533 22508 22534 22556
refl 22529
law 22558
subst 22531 22523 22508 22557 22559
+ 1 22526
= 22527 22561
= 22525 1
+ 52 64
+ 7589 7678
+ 1 7678
= 22565 22566
refl 22564
law 22568
subst 22567 52 1 7592 22569
spec 17491 5 17492
subst 22563 22564 22515 22570 22571
refl 22524
law 22573
subst 22562 22522 22515 22572 22574
subst 22528 22529 22516 22560 22575
* 3546 1
+ 59 10952
= 22577 22578
spec 79 112 17502
spec 22579 9508 22580
subst 22514 22524 22516 22576 22581
subst 22514 22516 22510 22521 22582
* 3582 6
* 3546 168
= 22585 22577
refl 22584
law 22587
subst 22586 6 9508 19882 22588
spec 3512 1 3513
subst 22503 113 3582 22590 22505
subst 22486 22584 22512 22589 22591
subst 22486 22512 22510 22583 22592
subst 22511 22484 22510 22593 22505
+ 22508 22515
+ 10485 127
+ 22596 20124
= 22597 1
+ 64 112
+ 1 22599
+ 10439 22600
+ 7678 127
+ 5 22602
+ 10485 22603
= 22604 1
+ 10439 22599
+ 1 22606
+ 10485 22602
+ 5 22608
= 22609 8
+ 10485 11205
+ 7678 19308
= 22611 22612
spec 20326 64 20327
spec 22613 112 22614
refl 22607
law 22616
subst 22610 22606 22509 22615 22617
spec 20326 1 20327
spec 19310 22599 22619
subst 22605 22607 22510 22618 22620
+ 112 22515
+ 10439 22622
+ 127 20124
+ 10485 22624
= 22625 19308
= 22624 1
+ 112 64
+ 1 22628
+ 127 7678
+ 5 22630
= 22631 8
spec 3512 64 3513
refl 22629
law 22634
subst 22632 22628 22599 22633 22635
spec 17821 64 17822
subst 22627 22629 22600 22636 22637
refl 22623
law 22639
subst 22626 22622 22600 22638 22640
+ 22596 1
+ 10485 128
= 22642 22643
+ 10441 5
+ 22645 1
= 22646 20322
all 22647
spec 23 10439 2155
spec 22648 112 22649
spec 22644 22515 22650
subst 22598 22623 22601 22641 22651
subst 22598 22601 22510 22621 22652
+ 22508 21090
+ 22596 21794
= 22655 22642
= 21794 1
= 21794 59
subst 22658 6 9508 19882 22460
subst 22657 22522 22515 22572 22659
refl 22654
law 22661
subst 22656 21090 22515 22660 22662
= 22482 22469
= 22481 1
= 22481 10952
subst 22666 6 9508 19882 22499
subst 22665 22523 22508 22557 22667
refl 22466
law 22669
subst 22664 22406 22508 22668 22670
subst 22483 22654 22595 22663 22671
subst 22483 22595 22510 22653 22672
subst 22483 22510 22484 22594 22673
subst 22483 22484 22467 22507 22674
mp 22468 22480 22675
mp 22440 22465 22676
mp 6616 2155 22677
intro 22678
gen 22679
mp 116 2155 22680
intro 22681
dne 22682
intro 22683
intro 22684
gen 22685
gen 22686
gen 22687
mp 227 22439 22688
intro 22689
+ 5 193
= 22691 0
= 193 0
imp 22692 22693
imp 217 22694
all 22695
= 19898 0
imp 22697 242
ind 217
mp 22698 22699 22344
= 9 0
nz 8
law 22702
s 18
= 22704 1
+ 17 6
= 1 22706
addS 5 1
law 22708
refl 22691
law 22710
subst 22707 22691 9 22709 22711
subst 22705 22691 0 2155 22712
mp 22701 22703 22713
intro 22714
dne 22715
intro 22716
intro 22717
gen 22718
mp 22696 22700 22719
gen 22720
mp 219 22690 22721
intro 22722
spec 14464 1 14465
mp 108 22724 2155
mp 187 22725 2155
mp 186 22347 22726
mp 204 22727 2155
mp 7294 15520 22728
intro 22729
dne 22730
intro 22731
intro 22732
gen 22733
gen 22734
mp 215 22723 22735
intro 22736
spec 1763 1 2155
= 6711 1
= 1 133
refl 135
law 22741
subst 22740 135 17 2155 22742
subst 2640 17 135 22743 2643
= 6711 128
+ 51 3582
+ 112 193
+ 127 6
= 1 22748
= 22748 1
+ 112 467
+ 127 9508
= 22752 1
+ 51 113
+ 51 5164
= 22755 467
refl 22754
law 22757
subst 22756 113 3582 22590 22758
+ 127 467
+ 51 128
= 22760 22761
spec 17812 51 17813
spec 22762 1 22763
subst 22753 22754 22746 22759 22764
= 22748 128
refl 22747
law 22767
subst 22766 193 467 19912 22768
subst 22750 22751 22746 22765 22769
subst 22749 22747 22746 22770 22768
+ 3507 1
+ 17564 5
= 22773 1
+ 17564 1
= 22775 22761
spec 9512 112 9513
spec 22776 1 22777
subst 22774 22754 22746 22759 22778
= 6711 13
refl 385
law 22781
subst 22780 384 3507 3542 22782
subst 22739 22772 22746 22779 22783
subst 22739 22746 22747 22771 22784
subst 22745 193 5 20644 22785
subst 22739 135 17 22744 22786
mp 1728 22738 22787
intro 22788
mp 1765 2155 22789
intro 22790
gen 22791
mp 196 6137 22792
intro 22793
dne 22794
mp 1731 2155 22795
intro 22796
= 112 113
= 1 3518
refl 7329
law 22800
subst 22799 7329 17 20272 22801
subst 22798 0 1 6124 22802
subst 4657 25 5 2155 22803
mp 37 2155 22804
intro 22805
dne 22806
mp 1731 2155 22807
intro 22808
mp 192 22797 22809
intro 22810
dne 22811
mp 1731 2155 22812
intro 22813
gen 22814
mp 107 2155 22815
intro 22816
dne 22817
intro 22818
intro 22819
gen 22820
gen 22821
mp 211 22737 22822
intro 22823
imp 238 6545
all 22825
imp 206 22826
all 22827
imp 97 89
imp 22829 6062
all 22830
ind 206
mp 97 2155 6090
intro 22833
dne 22834
intro 22835
gen 22836
mp 22831 22832 22837
spec 175 1 2155
spec 174 17 22839
spec 22401 1 2155
= 347 6
imp 22842 89
all 22843
imp 22844 89
imp 857 22845
spec 175 17 2155
spec 22846 1 22847
mp 121 22848 2155
subst 2613 193 5 20644 22849
mp 1731 2155 22850
intro 22851
mp 523 22841 22852
mp 515 22840 22853
subst 21781 193 5 20644 22854
mp 5975 2155 22855
intro 22856
gen 22857
mp 196 6137 22858
intro 22859
dne 22860
mp 6545 2155 22861
intro 22862
spec 97 6 2155
subst 6577 0 1 6124 22864
mp 6545 2155 22865
intro 22866
mp 192 22863 22867
intro 22868
dne 22869
intro 22870
gen 22871
intro 22872
gen 22873
mp 22828 22838 22874
mp 207 22824 22875
intro 22876
imp 22693 89
= 6 193
imp 22879 89
all 22880
imp 22881 89
imp 22878 22882
imp 198 22883
all 22884
imp 242 89
= 0 193
imp 22887 89
all 22888
imp 22889 89
imp 22886 22890
ind 198
mp 242 2155 2261
intro 22893
dne 22894
intro 22895
mp 22891 22892 22896
= 193 193
spec 22880 1 2155
refl 193
law 22900
mp 22898 22899 22901
intro 22902
intro 22903
intro 22904
gen 22905
mp 22885 22897 22906
mp 199 22877 22907
intro 22908
spec 110 1 2155
spec 109 5 22910
subst 7039 5 1 2155 7119
mp 2270 22911 22912
mp 204 22348 22913
mp 7294 15520 22914
intro 22915
intro 22916
gen 22917
gen 22918
mp 190 22909 22919
intro 22920
nz 1
law 22922
= 22691 7327
+ 1 6
= 22925 19898
= 6 0
imp 22926 22927
+ 1 168
= 22929 13
= 168 5
imp 22930 22931
all 22932
spec 46 193 2155
spec 22933 0 22934
spec 22928 5 22935
= 22706 1
= 1 7329
refl 7327
law 22939
subst 22938 7327 5 7584 22940
subst 19848 5 7327 22941 2155
+ 17 9508
= 22943 1
+ 17 467
= 22945 19858
spec 17657 51 17658
spec 22946 1 22947
subst 22944 9510 19845 19856 22948
= 22706 25
subst 22950 193 467 19912 22711
subst 22937 18793 19845 22949 22951
subst 22937 19845 7 19887 22952
subst 22937 7 7327 22942 22953
mp 22924 22936 22954
mp 22693 22923 22955
mp 89 2155 22956
intro 22957
gen 22958
mp 179 2155 22959
intro 22960
dne 22961
intro 22962
gen 22963
mp 182 22921 22964
intro 22965
spec 22061 1 2155
= 5144 193
= 1 135
refl 25
law 22970
subst 22969 25 5 2155 22971
subst 7039 5 25 22972 7119
= 5144 1
+ 51 42
s 25
= 1 5145
= 5145 1
+ 42 51
+ 5 112
+ 22980 51
= 22981 1
+ 1 19849
spec 18794 17 18796
+ 1 19867
+ 5 3510
= 22986 8
refl 22985
law 22988
subst 22987 19867 19849 20267 22989
+ 22980 1
= 22991 17655
spec 22 17 17378
spec 22992 51 22993
subst 22982 22985 22983 22990 22994
subst 22982 22983 22975 22984 22995
s 42
= 1 22981
+ 42 0
s 22999
+ 22980 0
s 23001
= 23002 193
add0 42
law 23004
refl 23000
law 23006
subst 23003 22999 42 23005 23007
addS 42 0
law 23009
subst 22982 23000 22997 23008 23010
refl 22979
law 23012
subst 22998 22979 22997 23011 23013
= 5145 193
spec 15292 1 15293
refl 22976
law 23017
subst 23015 25 42 23016 23018
subst 22978 22997 22979 23014 23019
subst 22978 22979 22975 22996 23020
subst 22977 22976 22975 23021 23018
+ 3507 5
= 23023 1
+ 51 135
= 23025 467
refl 19858
law 23027
subst 23026 25 42 23016 23028
= 22772 22754
spec 9512 17 9513
spec 23030 1 23031
subst 23024 19858 22975 23029 23032
= 5144 13
refl 169
law 23035
subst 23034 168 19849 20282 23036
subst 22974 19857 22975 23033 23037
subst 22974 22975 22976 23022 23038
subst 22968 25 5 22973 23039
mp 170 22967 23040
intro 23041
mp 22063 2155 23042
intro 23043
gen 23044
mp 107 2155 23045
intro 23046
dne 23047
intro 23048
gen 23049
gen 23050
mp 176 22966 23051
intro 23052
spec 130 1 2155
+ 113 5
= 23055 18
= 9945 113
= 5164 112
imp 23057 23058
= 14997 8
= 14996 5
imp 23060 23061
all 23062
spec 40 113 2155
spec 23063 17 23064
spec 23059 5 23065
+ 5164 17
= 23067 1
+ 1 22980
+ 133 5
= 1 23070
= 23070 1
+ 17 127
+ 23073 5
= 23074 1
+ 5 3582
spec 32 112 17673
+ 17 5164
= 23078 25
refl 17655
law 23080
subst 23079 113 3582 22590 23081
+ 23073 1
+ 17 128
= 23083 23084
spec 17337 112 17338
spec 23085 1 23086
subst 23075 17655 23076 23082 23087
subst 23075 23076 23069 23077 23088
= 23070 13
spec 3512 5 3513
refl 159
law 23092
subst 23090 135 22980 23091 23093
subst 23072 22991 23069 23089 23094
subst 23071 159 23069 23095 23093
+ 3582 5
+ 3546 17
= 23098 1
+ 1 135
+ 5 133
= 23101 8
refl 23100
law 23103
subst 23102 135 22980 23091 23104
= 3547 17820
spec 22 112 17378
spec 23106 5 23107
subst 23099 23100 23069 23105 23108
= 23067 42
refl 23055
law 23111
subst 23110 113 3582 22590 23112
subst 23068 23097 23069 23109 23113
subst 23068 23069 159 23096 23114
subst 23068 159 18 2155 23115
mp 23056 23066 23116
mp 114 23054 23117
intro 23118
mp 132 2155 23119
intro 23120
gen 23121
mp 162 2155 23122
intro 23123
dne 23124
intro 23125
gen 23126
gen 23127
gen 23128
mp 167 23053 23129
intro 23130
+ 10941 1
= 23132 146
imp 23133 89
all 23134
imp 23135 89
+ 10943 1
= 23137 10941
imp 23138 89
all 23139
imp 23140 89
+ 10439 10952
+ 10941 23142
= 23143 146
spec 23139 23142 2155
+ 10485 64
+ 10943 23146
= 23147 7712
= 1 17235
refl 705
law 23150
subst 23149 705 127 2155 23151
subst 5277 127 705 23152 5279
* 17235 5
+ 10485 23154
+ 10943 23155
* 17235 1
= 23156 23157
= 1 5164
refl 113
law 23160
subst 23159 113 17 2155 23161
subst 2640 17 113 23162 2643
= 23156 1
+ 10439 10441
+ 10981 23165
+ 64 23166
* 705 113
* 17235 5164
= 1 23169
= 23169 1
+ 5 245
* 23172 3582
+ 17 386
* 23174 3546
= 23175 1
+ 64 10439
+ 10981 10441
+ 23177 23178
+ 7678 10485
+ 8348 10458
+ 23180 23181
= 23182 1
+ 10439 23178
+ 64 23184
+ 10485 23181
+ 7678 23186
= 23187 11205
+ 10485 17309
+ 8348 19308
= 23189 23190
spec 20326 10981 20327
spec 23191 10441 23192
refl 23185
law 23194
subst 23188 23184 23166 23193 23195
+ 23180 1
= 23197 22612
spec 12114 10439 12115
spec 23198 23178 23199
subst 23183 23185 23167 23196 23200
* 5 3582
* 245 3582
+ 23202 23203
* 17 3546
* 386 3546
+ 23205 23206
= 23207 1
+ 23177 23203
+ 23180 23206
= 23210 23197
= 23206 1
+ 10989 10941
+ 8356 10943
= 23214 1
+ 10981 10941
+ 8348 10943
= 23217 17309
refl 23216
law 23219
subst 23218 10941 10441 10946 23220
+ 1 10943
= 23214 23222
refl 23213
law 23224
subst 23223 10989 10981 10994 23225
subst 23215 23216 23178 23221 23226
* 386 8
+ 8356 7662
= 23228 23229
spec 11069 1 11070
spec 23230 112 23231
subst 23212 23213 23178 23227 23232
refl 23209
law 23234
subst 23211 23203 23178 23233 23235
+ 1 23206
= 23207 23237
= 23205 1
+ 59 10439
+ 69 10485
= 23241 20146
refl 23240
law 23243
subst 23242 59 64 5291 23244
spec 72 112 11635
subst 23239 23240 23177 23245 23246
refl 23204
law 23248
subst 23238 23202 23177 23247 23249
subst 23208 23209 23179 23236 23250
* 23174 1
+ 70 7662
= 23252 23253
spec 11249 245 11250
spec 23254 3582 23255
subst 23176 23204 23179 23251 23256
subst 23176 23179 23167 23201 23257
* 23172 113
* 23174 5164
= 23260 23252
refl 23259
law 23262
subst 23261 113 3582 22590 23263
* 1 5164
= 23169 23265
spec 9613 5 9614
refl 23168
law 23268
subst 23266 705 23172 23267 23269
subst 23171 23259 23173 23264 23270
subst 23171 23173 23167 23258 23271
subst 23170 23168 23167 23272 23269
+ 10981 10439
+ 64 23274
+ 10441 23275
+ 8348 10485
+ 7678 23277
+ 10458 23278
= 23279 1
+ 10441 23274
+ 64 23281
+ 10458 23277
+ 7678 23283
= 23284 11205
= 23283 1
+ 10441 10439
+ 10981 23287
+ 10458 10485
+ 8348 23289
= 23290 17309
+ 10458 1
+ 1 10458
= 23292 23293
spec 15 10441 2155
spec 23294 10439 23295
refl 23288
law 23297
subst 23291 23287 23165 23296 23298
+ 10458 17309
+ 8348 23292
= 23300 23301
+ 10479 8
+ 10479 1
+ 5 23304
= 23303 23305
all 23306
spec 34 10441 2155
spec 23307 10981 23308
spec 23302 10439 23309
subst 23286 23288 23166 23299 23310
refl 23282
law 23312
subst 23285 23281 23166 23311 23313
+ 10458 11205
+ 7678 23292
= 23315 23316
spec 23307 64 23308
spec 23317 23274 23318
subst 23280 23282 23167 23314 23319
* 705 1
+ 10439 23321
+ 10441 23322
+ 10458 23155
= 23324 23292
= 23155 1
+ 64 10981
+ 10439 23327
+ 7678 8348
+ 10485 23329
= 23330 1
+ 10439 10981
+ 64 23332
+ 10485 8348
+ 7678 23334
= 23335 11205
spec 20147 10981 20148
refl 23333
law 23338
subst 23336 23332 23274 23337 23339
spec 22613 10981 22614
subst 23331 23333 23275 23340 23341
= 23155 19308
= 23154 1
* 23172 1
* 23174 5
= 23346 1
+ 59 10989
+ 69 8356
= 23349 1
+ 64 10989
+ 7678 8356
= 23352 11205
refl 23351
law 23354
subst 23353 10989 10981 10994 23355
= 23349 11649
refl 23348
law 23358
subst 23357 59 64 5291 23359
subst 23350 23351 23327 23356 23360
spec 23254 1 23255
subst 23347 23348 23327 23361 23362
= 23154 64
refl 23321
law 23365
subst 23364 705 23172 23267 23366
subst 23344 23345 23327 23363 23367
refl 23322
law 23369
subst 23343 23321 23327 23368 23370
subst 23326 23328 23275 23342 23371
refl 23323
law 23373
subst 23325 23322 23275 23372 23374
+ 1 23155
= 23156 23376
+ 10941 23322
refl 23378
law 23379
subst 23377 10941 10441 10946 23380
subst 23164 23323 23276 23375 23381
subst 23164 23276 23167 23320 23382
subst 23164 23167 23168 23273 23383
subst 23158 113 17 23163 23384
subst 23148 705 127 23153 23385
mp 23144 23145 23386
intro 23387
mp 23141 2155 23388
intro 23389
gen 23390
mp 116 2155 23391
intro 23392
dne 23393
mp 23136 2155 23394
intro 23395
gen 23396
mp 131 2155 23397
intro 23398
dne 23399
intro 23400
intro 23401
gen 23402
gen 23403
gen 23404
gen 23405
mp 158 23131 23406
intro 23407
+ 1037 1
= 23409 133
imp 23410 89
all 23411
imp 23412 89
+ 4876 1
= 23414 1037
imp 23415 89
all 23416
imp 23417 89
+ 1037 8
= 23419 133
spec 23416 8 2155
+ 4876 18
= 23422 3582
+ 17235 1
= 23422 23424
= 23422 1
+ 112 245
+ 5 23427
+ 1 23428
+ 705 113
+ 17235 5164
= 1 23431
= 23431 1
+ 23172 3582
+ 23174 3546
= 23435 1
+ 1 23427
+ 5 23437
spec 32 23427 17673
+ 245 3582
+ 5 23440
+ 386 3546
+ 17 23442
= 23443 25
= 23442 1
+ 1 1037
+ 5 4876
= 23447 8
spec 9613 112 9614
refl 23446
law 23450
subst 23448 1037 23427 23449 23451
+ 386 8
+ 5 1108
= 23453 23454
spec 9474 1 9475
spec 23455 112 23456
subst 23445 23446 23437 23452 23457
refl 23441
law 23459
subst 23444 23440 23437 23458 23460
+ 23174 1
+ 17 1108
= 23462 23463
spec 17337 245 17338
spec 23464 3582 23465
subst 23436 23441 23438 23461 23466
subst 23436 23438 23429 23439 23467
+ 23172 113
+ 23174 5164
= 23470 23462
refl 23469
law 23472
subst 23471 113 3582 22590 23473
+ 1 5164
= 23431 23475
refl 23430
law 23477
subst 23476 705 23172 23267 23478
subst 23433 23469 23434 23474 23479
subst 23433 23434 23429 23468 23480
subst 23432 23430 23429 23481 23478
+ 23427 13
+ 127 386
+ 23484 17387
= 23485 1
+ 1 23172
+ 112 23487
+ 5 23174
+ 127 23489
= 23490 1
+ 112 23172
+ 1 23492
+ 127 23174
+ 5 23494
= 23495 8
+ 127 25
= 23497 23084
spec 17812 5 17813
spec 23498 245 23499
refl 23493
law 23501
subst 23496 23492 23428 23500 23502
spec 17821 23172 17822
subst 23491 23493 23429 23503 23504
+ 245 13
+ 112 23506
+ 386 17387
+ 127 23508
= 23509 128
= 23508 1
+ 1 705
+ 5 17235
= 23513 8
refl 23512
law 23515
subst 23514 705 23172 23267 23516
spec 23455 5 23456
subst 23511 23512 23487 23517 23518
refl 23507
law 23520
subst 23510 23506 23487 23519 23521
+ 23484 1
+ 127 1108
= 23523 23524
+ 705 1
= 23526 17809
all 23527
spec 23 112 2155
spec 23528 245 23529
spec 23525 13 23530
subst 23486 23507 23488 23522 23531
subst 23486 23488 23429 23505 23532
+ 23427 8
+ 23484 18
= 23535 23523
refl 23534
law 23537
subst 23536 8 13 17615 23538
+ 1 18
= 23422 23540
refl 23419
law 23542
subst 23541 1037 23427 23449 23543
subst 23426 23534 23483 23539 23544
subst 23426 23483 23429 23533 23545
subst 23426 23429 23430 23482 23546
subst 23425 113 17 23163 23547
subst 23423 705 127 23153 23548
mp 23420 23421 23549
intro 23550
mp 23418 2155 23551
intro 23552
gen 23553
mp 116 2155 23554
intro 23555
dne 23556
mp 23413 2155 23557
intro 23558
gen 23559
mp 131 2155 23560
intro 23561
dne 23562
intro 23563
intro 23564
gen 23565
gen 23566
gen 23567
gen 23568
mp 145 23408 23569
intro 23570
= 9946 17
spec 2938 8 2155
+ 245 18
= 23574 1
= 23574 13
= 1 14996
subst 23577 5164 112 2155 15117
subst 6312 112 5164 23578 6314
+ 1 3546
+ 14996 5
= 1 23581
= 23581 1
+ 3556 5
= 23584 1
+ 5 3511
spec 32 127 17673
+ 17 705
= 23588 25
spec 12094 1 12095
refl 17820
law 23591
subst 23589 128 3511 23590 23592
+ 17 2441
= 3561 23594
spec 17337 127 17338
spec 23595 1 23596
subst 23585 17820 23586 23593 23597
subst 23585 23586 23580 23587 23598
= 23581 13
spec 12094 5 12095
refl 9945
law 23602
subst 23600 5164 3546 23601 23603
subst 23583 3547 23580 23599 23604
subst 23582 9945 23580 23605 23603
+ 127 13
+ 245 17387
= 23608 1
+ 5 14996
= 23610 8
refl 23475
law 23612
subst 23611 5164 3546 23601 23613
all 23455
spec 34 127 2155
spec 23615 1 23616
spec 17811 5 23617
subst 23609 23475 23580 23614 23618
= 23574 2441
refl 9946
law 23621
subst 23620 8 13 17615 23622
subst 23575 23607 23580 23619 23623
subst 23575 23580 9945 23606 23624
subst 23576 5164 112 23579 23625
subst 23575 113 17 23163 23626
mp 23572 23573 23627
intro 23628
mp 2940 2155 23629
intro 23630
gen 23631
mp 116 2155 23632
intro 23633
dne 23634
mp 2867 2155 23635
intro 23636
gen 23637
mp 116 2155 23638
intro 23639
dne 23640
intro 23641
intro 23642
gen 23643
gen 23644
gen 23645
mp 126 23571 23646
intro 23647
= 7327 1
spec 106 0 2155
= 7329 1
subst 23651 5 1 2155 7584
mp 23649 23650 23652
intro 23653
intro 23654
gen 23655
gen 23656
mp 111 23648 23657
intro 23658
= 19893 193
spec 100 51 2155
= 1 6
subst 23662 193 467 19912 22901
subst 19897 467 193 23663 19895
mp 23660 23661 23664
intro 23665
gen 23666
mp 103 23659 23667
intro 23668
spec 95 1 2155
spec 3 1 2155
mp 3 23670 23671
intro 23672
gen 23673
mp 98 23669 23674
intro 23675
= 19898 1
spec 90 0 2155
mp 23677 23678 19902
intro 23679
gen 23680
mp 93 23676 23681
intro 23682
* 69 193
* 17 221
= 23684 23685
imp 84 23686
all 23687
* 5 5286
= 415 23689
ind 84
* 5 0
* 17 0
= 23693 70
= 1 23692
mul0 1
law 23696
refl 5286
law 23698
subst 23695 5286 0 23697 23699
refl 23692
law 23701
subst 23694 0 5286 23700 23702
= 1 23693
mul0 5
law 23705
subst 23704 23692 0 23706 23702
subst 2252 23692 23689 23703 23707
mul0 59
law 23709
subst 5282 0 23689 23708 23710
mp 23690 23691 23711
* 583 6
= 23713 1
+ 82 69
* 583 5
+ 23716 583
= 23717 1
+ 83 69
+ 20567 583
= 23720 1
+ 59 5
* 17 23722
+ 69 17
* 112 23724
= 23725 489
= 1 22487
mulS 5 1
law 23728
refl 221
law 23730
subst 23727 221 23722 23729 23731
refl 23723
law 23733
subst 23726 23722 221 23732 23734
= 1 23725
+ 69 1
* 112 23737
+ 20567 489
= 23738 23739
spec 18211 59 18212
spec 23740 5 23741
subst 23736 23723 23719 23742 23734
subst 23721 23723 23685 23735 23743
= 23717 19654
refl 23715
law 23746
subst 23745 82 83 2155 23747
subst 23718 23719 23685 23744 23748
mulS 69 1
law 23750
subst 23714 23715 23685 23749 23751
intro 23752
gen 23753
mp 23688 23712 23754
gen 23755
gen 23756
mp 87 23683 23757
intro 23758
* 8595 5
= 23760 1
* 1 18
* 5 8595
= 23763 1
+ 5288 64
+ 10439 7678
= 23766 1
+ 70 64
+ 148 7678
+ 148 1
= 23769 23770
spec 66 1 2155
spec 65 5 23772
refl 23768
law 23774
subst 23771 64 59 23773 23775
= 23766 22566
spec 65 17 23772
refl 23765
law 23779
subst 23777 5288 70 23778 23780
subst 23767 23768 77 23776 23781
* 5 113
+ 10439 59
= 23783 23784
spec 73 17 17477
spec 23785 5 23786
subst 23764 23765 77 23782 23787
* 8595 1
* 1 8595
= 23789 23790
spec 66 18 2155
spec 23791 1 23792
subst 23761 23762 77 23788 23793
gen 23794
gen 23795
gen 23796
mp 81 23759 23797
intro 23798
* 17 22691
+ 69 220
= 23800 23801
imp 72 23802
all 23803
* 5 19898
+ 59 23692
= 23805 23806
ind 72
* 17 7327
= 23809 1
= 69 1
+ 59 0
+ 69 0
= 23813 23737
refl 23812
law 23815
subst 23814 0 23692 23707 23816
= 1 23813
add0 59
law 23819
subst 23818 23812 59 23820 23816
subst 23811 23812 23806 23817 23821
= 23809 70
refl 23805
law 23824
subst 23823 19898 1 19902 23825
subst 23810 59 23806 23822 23826
mp 23807 23808 23827
* 112 22706
= 23829 1
* 17 9
* 112 22704
= 23832 1
+ 68 17
* 112 18
+ 23835 112
= 23836 1
+ 71 17
+ 583 148
+ 23839 112
= 23840 1
+ 70 17
+ 69 23842
+ 148 112
+ 583 23844
+ 583 1
= 23845 23846
mulS 17 1
law 23848
subst 22407 220 23842 23849 22409
refl 23843
law 23851
subst 23847 23842 220 23850 23852
+ 23839 1
+ 583 23770
= 23854 23855
+ 12288 5
+ 23857 1
+ 12288 8
= 23858 23859
all 23860
spec 23 69 2155
spec 23861 70 23862
spec 23856 17 23863
subst 23841 23843 23801 23853 23864
= 23836 3582
refl 23834
law 23867
subst 23866 68 71 2155 23868
subst 23837 23838 23801 23865 23869
mulS 17 8
law 23871
subst 23833 23834 23801 23870 23872
= 23829 489
refl 23800
law 23875
subst 23874 22691 9 22709 23876
subst 23830 23831 23801 23873 23877
intro 23878
gen 23879
mp 23804 23828 23880
gen 23881
gen 23882
mp 75 23799 23883
intro 23884
= 221 21426
imp 65 23886
all 23887
= 5286 48
ind 65
= 23692 1
* 0 5
= 1 23892
spec 49 1 2155
refl 48
law 23895
subst 23893 48 0 23894 23896
subst 23891 0 48 23897 23697
mp 23889 23890 23898
= 22487 1
= 23724 1
+ 64 5
= 1 14474
spec 62 1 2155
spec 61 5 23904
refl 21426
law 23906
subst 23903 21426 23902 23905 23907
= 23724 42
refl 23722
law 23910
subst 23909 59 64 2155 23911
subst 23901 23902 21426 23908 23912
subst 23900 23722 21426 23913 23729
intro 23914
gen 23915
mp 23888 23899 23916
gen 23917
mp 67 23885 23918
intro 23919
* 6 193
+ 221 193
= 23921 23922
imp 61 23923
all 23924
+ 5286 0
= 21549 23926
ind 61
= 21553 1
+ 23692 0
= 1 23930
add0 5286
law 23932
refl 23926
law 23934
subst 23931 23926 5286 23933 23935
subst 2252 5286 23926 23936 23700
subst 23929 0 23926 23937 21557
mp 23927 23928 23938
* 168 6
= 23940 1
+ 284 168
= 23942 1
+ 60 6
+ 69 5
+ 23945 168
= 23946 1
+ 60 5
s 23948
+ 23945 17
s 23950
= 23951 1
+ 23722 1
s 23953
+ 23724 5
s 23955
= 23956 1
+ 23722 193
+ 23724 6
= 23959 22925
refl 23958
law 23961
subst 23960 23722 221 23732 23962
= 1 23959
addS 23722 1
law 23965
subst 23964 23958 23954 23966 23962
subst 23957 23958 23922 23963 23967
= 23951 193
+ 23945 1
+ 23737 5
= 23970 23971
+ 675 1
+ 23846 5
= 23973 23974
all 23975
spec 29 59 2155
spec 23976 1 23977
spec 23972 5 23978
refl 23949
law 23980
subst 23969 23948 23953 23979 23981
subst 23952 23954 23922 23968 23982
addS 60 5
law 23984
subst 23947 23949 23922 23983 23985
= 23942 22929
subst 23987 58 60 2155 21673
subst 23943 23944 23922 23986 23988
mulS 6 1
law 23990
subst 23941 21671 23922 23989 23991
intro 23992
gen 23993
mp 23925 23939 23994
gen 23995
mp 63 23920 23996
intro 23997
* 51 193
= 23999 193
imp 56 24000
all 24001
* 51 0
= 24003 0
ind 56
mul0 51
law 24006
mp 24004 24005 24007
* 51 6
= 24009 1
+ 55 51
+ 249 51
= 24012 1
+ 55 0
s 24014
+ 249 0
s 24016
= 24017 1
s 55
= 250 193
refl 24019
law 24021
subst 24020 55 1 2155 24022
= 24017 193
add0 55
law 24025
refl 24015
law 24027
subst 24024 24014 55 24026 24028
subst 24018 24019 193 24023 24029
addS 55 0
law 24031
subst 24013 24015 193 24030 24032
mulS 51 1
law 24034
subst 24010 24011 193 24033 24035
intro 24036
gen 24037
mp 24002 24008 24038
mp 57 23998 24039
intro 24040
= 7589 1
+ 5286 1
+ 23692 5
= 24044 1
= 24044 13
refl 24043
law 24047
subst 24046 5286 0 23697 24048
subst 24045 2 1 23671 24049
mulS 1 0
law 24051
subst 24042 24043 1 24050 24052
gen 24053
mp 54 24041 24054
intro 24055
* 0 193
= 24057 0
imp 49 24058
all 24059
* 0 0
= 24061 0
ind 49
mul0 0
law 24064
mp 24062 24063 24065
* 0 6
= 24067 1
+ 48 0
+ 23892 0
= 24070 1
add0 48
law 24072
subst 24071 48 0 2155 24073
mulS 0 1
law 24075
subst 24068 24069 0 24074 24076
intro 24077
gen 24078
mp 24060 24066 24079
mp 50 24056 24080
intro 24081
= 113 25
imp 24083 6616
= 128 8
imp 24085 22420
all 24086
spec 40 17 2155
spec 24087 5 24088
spec 24084 1 24089
= 135 1
= 22980 1
spec 14 5 19894
subst 24092 13 8 24093 2155
subst 24091 42 8 24094 23016
mp 36 24090 24095
intro 24096
gen 24097
gen 24098
gen 24099
mp 47 24082 24100
intro 24101
+ 17 193
= 24103 22691
imp 24104 37
imp 38 24105
all 24106
= 7327 19898
imp 24108 104
ind 38
subst 23651 19898 1 19902 2155
subst 2156 7327 1 24111 22941
intro 24112
mp 24109 24110 24113
= 22976 9
inj 25 8
law 24116
+ 112 6
= 24118 1
subst 24119 22691 9 22709 2155
= 1 24118
addS 17 1
law 24122
refl 24103
law 24124
subst 24121 24103 22976 24123 24125
subst 22978 24103 9 24120 24126
mp 24115 24117 24127
mp 36 2155 24128
intro 24129
intro 24130
gen 24131
mp 24107 24114 24132
gen 24133
gen 24134
mp 41 24102 24135
intro 24136
+ 112 18
= 24138 1
+ 8595 5
= 24140 1
+ 17387 1
+ 17 112
+ 24143 1
= 24144 18072
spec 17337 17 17338
spec 24145 1 24146
= 24140 13
spec 15292 5 15293
refl 19
law 24150
subst 24148 18 17387 24149 24151
subst 24141 24142 31 24147 24152
= 1 24140
+ 8595 1
= 24155 18071
spec 9948 5 9949
spec 24156 1 24157
subst 24154 19 20 24158 24151
subst 24139 19 31 24153 24159
gen 24160
gen 24161
gen 24162
mp 35 24137 24163
intro 24164
+ 17 13
+ 135 17
= 1 24167
spec 9948 1 9949
spec 17336 5 24169
refl 26
law 24171
subst 24168 26 24166 24170 24172
= 24138 113
refl 20
law 24175
subst 24174 8 13 17615 24176
subst 24139 24166 26 24173 24177
subst 24141 20 26 24178 24158
gen 24179
gen 24180
gen 24181
mp 30 24165 24182
intro 24183
+ 18 193
+ 17 22691
= 24185 24186
imp 21 24187
all 24188
+ 8 0
+ 5 19898
= 24190 24191
ind 21
+ 18 0
= 24194 1
= 18 25
= 1 7327
refl 19898
law 24198
subst 24197 19898 1 19902 24199
subst 24196 1 19898 24200 7145
add0 8
law 24202
subst 24195 8 24191 24201 24203
mp 24192 24193 24204
+ 8595 6
= 24206 1
s 19
s 24140
= 24209 1
s 20
s 24138
= 24212 1
+ 17 9
+ 112 22704
= 24215 113
refl 24214
law 24217
subst 24216 9 22691 22712 24218
= 1 24215
addS 17 8
law 24221
subst 24220 24214 24211 24222 24218
subst 24213 24214 24186 24219 24223
= 24209 193
refl 24208
law 24226
subst 24225 19 20 2155 24227
subst 24210 24211 24186 24224 24228
addS 18 1
law 24230
subst 24207 24208 24186 24229 24231
intro 24232
gen 24233
mp 24189 24205 24234
gen 24235
gen 24236
mp 24 24184 24237
intro 24238
= 22691 19840
imp 14 24240
all 24241
= 19898 2
ind 14
= 1 13559
refl 2
law 24246
subst 24245 2 1 23671 24247
subst 23649 1 2 24248 19902
mp 24243 24244 24249
s 13
= 1 19843
spec 11 1 2155
spec 10 5 24253
subst 24252 19840 24251 24254 19914
= 22704 193
refl 9
law 24257
subst 24256 8 13 2155 24258
subst 22705 24251 19840 24255 24259
subst 22937 9 19840 24260 22709
intro 24261
gen 24262
mp 24242 24250 24263
gen 24264
mp 16 24239 24265
intro 24266
+ 6 193
s 22691
= 24268 24269
imp 10 24270
all 24271
+ 193 0
= 24273 19899
ind 10
+ 6 0
= 24276 1
subst 22879 1 19898 24200 22901
add0 193
law 24279
subst 24277 193 19899 24278 24280
mp 24274 24275 24281
+ 168 6
= 24283 1
s 7
s 19846
= 24286 1
s 9
s 22704
= 24289 193
refl 24288
law 24291
subst 24290 9 22691 22712 24292
= 24286 193
refl 24285
law 24295
subst 24294 7 9 2155 24296
subst 24287 24288 24269 24293 24297
addS 6 1
law 24299
subst 24284 24285 24269 24298 24300
intro 24301
gen 24302
mp 24272 24282 24303
gen 24304
mp 12 24267 24305
intro 24306
+ 0 193
= 24308 193
imp 3 24309
all 24310
+ 0 0
= 24312 0
ind 3
mp 24313 24314 7229
+ 0 6
= 24316 1
s 2
s 13559
= 24319 193
refl 24318
law 24321
subst 24320 2 1 2155 24322
addS 0 1
law 24324
subst 24317 24318 193 24323 24325
intro 24326
gen 24327
mp 24311 24315 24328
mp 4 24307 24329"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0)))) → (((n1 = 0) → False) → (n0 = n1))) → (((((n1 = 0) → False) → (n0 = n1)) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = (Nat.succ 0)))) → (((n1 = 0) → False) → (n0 = n1))) ∧ ((((n1 = 0) → False) → (n0 = n1)) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = (Nat.succ 0)))))))) :=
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
