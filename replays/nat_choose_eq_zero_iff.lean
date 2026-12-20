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
imp 224 11
all 225
= 42 25
imp 227 6
all 228
imp 229 6
imp 226 230
imp 230 226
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
= 0 0
imp 186 238
+ 127 112
v n5
= 240 241
s 51
+ 243 1
* 51 5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n10
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
* 168 5
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 279 298
imp 264 299
all 300
all 301
s 241
+ 303 1
v n8
s 305
* 306 5
s 307
= 304 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 241
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 302 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
v n9
= 169 334
imp 335 89
all 336
imp 337 89
imp 338 299
all 339
all 340
s 127
+ 342 1
v n7
s 344
* 345 5
s 346
= 343 347
imp 348 89
all 349
imp 350 89
* 1 347
+ 352 127
= 17 353
imp 354 89
all 355
imp 356 89
imp 357 89
imp 351 358
imp 359 89
imp 360 89
imp 341 361
imp 362 89
imp 363 89
imp 259 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 369 89
all 370
imp 371 89
= 169 305
imp 373 89
all 374
imp 375 89
imp 376 299
all 377
all 378
s 112
+ 380 1
v n6
s 382
* 383 5
s 384
= 381 385
imp 386 89
all 387
imp 388 89
* 1 385
+ 390 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
imp 398 89
imp 379 399
imp 400 89
imp 401 89
imp 259 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
* 59 0
= 411 17
imp 412 89
imp 410 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
imp 333 419
imp 420 89
imp 421 89
imp 242 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 204 436
imp 437 89
imp 239 438
imp 439 89
imp 186 440
all 441
all 442
= 169 0
imp 444 89
all 445
imp 446 89
imp 447 299
all 448
all 449
imp 259 89
imp 450 451
imp 452 89
imp 453 89
imp 259 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
+ 51 1
= 463 6
imp 464 89
all 465
imp 466 89
all 467
= 463 17
imp 469 89
all 470
imp 471 89
= 463 5
imp 473 89
all 474
imp 475 89
= 463 69
imp 477 89
all 478
imp 479 89
imp 476 480
imp 472 481
all 482
all 483
* 112 1
= 485 17
imp 486 89
all 487
imp 488 89
= 485 69
imp 490 89
all 491
imp 492 89
imp 489 493
all 494
all 495
all 496
imp 173 108
all 498
all 499
= 25 69
imp 501 89
all 502
imp 503 89
imp 476 504
all 505
all 506
= 8 112
imp 508 89
all 509
imp 510 89
= 59 17
imp 512 89
all 513
imp 514 89
imp 511 515
imp 476 516
all 517
imp 121 89
imp 518 519
imp 520 89
imp 521 89
imp 476 522
imp 523 89
imp 524 89
all 525
imp 526 89
all 527
all 528
= 7 380
imp 530 89
all 531
imp 532 89
* 380 1
+ 534 5
= 535 17
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
all 543
imp 544 89
all 545
all 546
* 266 1
+ 548 5
= 549 127
imp 550 89
all 551
imp 552 89
imp 553 89
imp 270 554
imp 555 89
imp 556 279
all 557
all 558
all 559
all 560
imp 279 89
all 562
imp 563 89
all 564
all 565
all 566
imp 476 197
all 568
* 5 5
* 5 570
s 571
= 58 572
imp 573 89
all 574
imp 575 89
imp 476 576
all 577
* 112 17
* 579 59
* 148 70
= 580 581
all 582
all 583
all 584
all 585
= 463 127
imp 587 89
all 588
imp 589 89
= 8 127
imp 591 89
all 592
imp 593 89
= 59 241
imp 595 89
all 596
imp 597 89
imp 594 598
imp 476 599
all 600
= 25 112
imp 602 89
all 603
imp 604 89
* 168 241
s 606
* 607 5
* 380 241
s 609
* 610 1
s 611
= 608 612
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 234 619
imp 605 620
imp 601 621
imp 590 622
all 623
all 624
all 625
all 626
s 70
* 5 628
+ 629 1
* 17 630
s 631
s 69
* 633 628
= 632 634
all 635
all 636
all 637
= 59 112
imp 639 89
all 640
imp 641 89
imp 204 642
imp 476 643
all 644
= 7 112
imp 646 89
all 647
imp 648 89
* 6 127
s 650
* 651 1
* 380 127
s 653
* 654 17
s 655
= 652 656
imp 657 89
all 658
imp 659 89
imp 649 660
all 661
imp 662 89
all 663
imp 664 89
imp 645 665
imp 472 666
all 667
all 668
s 534
+ 579 5
* 670 671
+ 17 672
* 1 671
+ 674 17
* 675 380
+ 676 5
= 673 677
all 678
all 679
all 680
all 681
= 169 654
imp 683 89
all 684
imp 685 89
* 1 654
+ 687 17
= 241 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 686 693
imp 694 89
* 654 1
= 696 5
imp 697 89
all 698
imp 699 89
+ 241 5
= 701 688
imp 702 89
all 703
imp 704 89
imp 705 89
imp 686 706
imp 707 89
imp 700 708
imp 695 709
all 710
all 711
all 712
all 713
all 714
= 463 112
imp 716 89
all 717
imp 718 89
= 59 127
imp 720 89
all 721
imp 722 89
imp 511 723
imp 476 724
all 725
= 5 688
imp 727 89
all 728
imp 729 89
imp 730 89
imp 686 731
imp 732 89
= 169 241
imp 734 89
all 735
imp 736 89
* 168 382
s 738
= 7 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 5
= 344 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
= 112 745
imp 753 89
all 754
imp 755 89
imp 756 89
imp 743 757
imp 758 89
imp 752 759
imp 737 760
all 761
all 762
imp 763 89
imp 733 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 511 769
imp 726 770
imp 719 771
all 772
all 773
all 774
all 775
imp 279 594
all 777
all 778
all 779
all 780
= 343 303
imp 782 89
all 783
imp 784 89
* 342 5
+ 786 112
= 787 241
* 342 1
+ 789 17
= 790 241
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 380
imp 801 89
all 802
imp 803 89
+ 534 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 535 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 533 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 279 556
all 826
all 827
all 828
all 829
= 7 654
imp 831 89
all 832
imp 833 89
+ 687 5
= 241 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 695 843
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
imp 752 868
imp 737 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 518 876
imp 476 877
all 878
all 879
all 880
all 881
s 786
= 381 883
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
= 169 382
imp 897 89
all 898
imp 899 89
* 168 344
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 305 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 279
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
* 168 305
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 334 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 752
imp 737 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 241 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 752
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 299
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 259 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 383
imp 988 89
all 989
imp 990 89
imp 991 299
all 992
all 993
* 342 112
s 995
+ 996 1
s 342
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
imp 259 1017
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
+ 241 112
= 1033 382
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 299
all 1040
all 1041
s 334
* 1043 5
s 1044
= 304 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 241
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
imp 259 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 343 308
imp 1071 89
all 1072
imp 1073 89
+ 313 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 302 1083
imp 1084 89
imp 1085 89
imp 259 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 345 1
= 1097 382
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 382 1
= 1104 344
imp 1105 89
all 1106
imp 1107 89
+ 334 112
= 1109 260
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 299
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 304 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 241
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
imp 259 1139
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
imp 1152 299
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 343 1159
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
imp 259 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 305
= 1185 17
imp 1186 89
imp 410 1187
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
imp 410 1215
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
= 304 347
imp 1235 89
all 1236
imp 1237 89
+ 352 241
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 341 1247
imp 1248 89
imp 1249 89
imp 259 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 343 246
imp 1259 89
all 1260
imp 1261 89
+ 251 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 450 1271
imp 1272 89
imp 1273 89
imp 259 1274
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
imp 410 1285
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
= 381 246
imp 1318 89
all 1319
imp 1320 89
+ 251 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 450 1330
imp 1331 89
imp 1332 89
imp 259 1333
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
= 381 1000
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
imp 259 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 344
imp 1369 89
all 1370
imp 1371 89
imp 1372 299
all 1373
all 1374
* 303 5
s 1376
= 381 1377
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
imp 259 1394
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
= 343 1377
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
imp 259 1429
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
imp 410 1096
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
+ 380 17
= 1455 127
= 304 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 241
imp 1463 89
all 1464
imp 1465 89
+ 344 112
= 1467 305
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 299
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 304 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 241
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
imp 259 1495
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
imp 1507 299
all 1508
all 1509
s 260
* 1511 5
s 1512
= 343 1513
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
imp 259 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 241
= 1539 17
imp 1540 89
imp 410 1541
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
= 304 342
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 343 241
imp 1574 89
all 1575
imp 1576 89
+ 345 112
= 1578 305
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 299
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 343 1589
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
imp 259 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 410 1615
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
s 303
+ 1643 1
= 1644 342
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 306
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 299
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 304 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 241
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
imp 259 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 241 127
* 59 1686
= 1687 17
imp 1688 89
imp 410 1689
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
imp 987 476
all 1725
all 1726
= 381 17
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
imp 605 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 343 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 382 112
= 1771 344
= 304 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 241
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
imp 259 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 343 1045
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
imp 259 1812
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
= 240 127
imp 372 1288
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
= 343 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 381 127
imp 1908 89
all 1909
imp 1910 89
+ 383 112
= 1912 344
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 299
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 343 1923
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
imp 259 1940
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
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 381 342
imp 1979 89
all 1980
imp 1981 89
= 1912 345
= 304 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 241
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
imp 259 1999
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
imp 1756 476
imp 605 2043
all 2044
all 2045
all 2046
all 1757
imp 186 2048
all 2049
all 2050
imp 2048 186
hyp
imp 204 89
spec 236 1 2053
spec 235 5 2055
= 343 17
imp 2057 89
all 2058
imp 2059 89
imp 2060 191
= 25 127
imp 2062 89
all 2063
imp 2064 89
= 1033 344
imp 1796 1735
imp 2067 89
imp 2068 89
imp 2066 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2065 2083
imp 2084 89
imp 2061 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
spec 2041 5 2053
spec 2090 1 2091
= 0 1
imp 2093 89
imp 476 2094
spec 189 0 2053
spec 2095 1 2096
imp 1869 476
imp 1770 2098
= 25 241
imp 2100 89
all 2101
imp 2102 89
= 304 17
imp 2104 89
all 2105
imp 2106 89
imp 2107 191
= 1033 305
imp 1503 1735
imp 2110 89
imp 2111 89
imp 2109 2112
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
imp 2123 89
all 2124
imp 2125 89
imp 2103 2126
imp 2127 89
imp 2108 2128
imp 2129 89
imp 2130 476
imp 2103 2131
all 2132
spec 2046 17 2053
spec 2133 5 2134
spec 2099 1 2135
mp 605 2136 2053
mp 1756 2137 2053
mp 476 2097 2138
= 1 5
imp 1869 191
spec 2141 1 2053
mp 1756 2142 2053
refl 1
law 2144
subst 2140 1 0 2143 2145
mp 2093 2139 2146
mp 89 2053 2147
intro 2148
gen 2149
mp 2039 2092 2150
intro 2151
dne 2152
intro 2153
mp 2054 2056 2154
intro 2155
mp 2052 2053 2156
= 381 5
imp 2158 89
all 2159
imp 2160 89
imp 2087 191
all 2162
imp 2161 2163
spec 2050 5 2053
spec 2164 1 2165
mp 186 2166 2053
intro 2167
mp 2049 2157 2168
intro 2169
gen 2170
gen 2171
intro 2172
imp 1765 2141
imp 2130 191
imp 2107 2175
all 2176
spec 1760 17 2053
spec 2177 5 2178
spec 2174 1 2179
mp 1731 2180 2053
mp 1756 2181 2053
intro 2182
gen 2183
intro 2184
gen 2185
gen 2186
mp 2051 2173 2187
intro 2188
= 381 347
imp 2190 89
all 2191
imp 2192 89
+ 352 112
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
imp 2201 89
imp 341 2202
imp 2203 89
imp 2204 89
imp 259 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
spec 1031 112 2053
imp 410 89
all 2217
spec 1031 17 2053
= 463 241
imp 2220 89
all 2221
imp 2222 89
= 0 127
imp 2224 89
= 2 241
imp 2226 89
all 2227
imp 2228 89
imp 2094 476
imp 97 2230
spec 210 0 2053
spec 2231 127 2232
spec 97 127 2053
mp 2229 2233 2234
= 17 0
= 0 17
spec 2095 17 2096
= 381 1513
imp 2239 89
all 2240
imp 2241 89
+ 1518 112
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
imp 2250 89
imp 1510 2251
imp 2252 89
imp 2253 89
imp 259 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 476
spec 1726 382 2053
spec 2263 17 2264
mp 1070 2265 2053
mp 719 2238 2266
= 1 112
refl 17
law 2269
subst 2268 17 0 2053 2270
mp 2237 2267 2271
intro 2272
= 112 1
= 82 0
= 1 241
refl 127
law 2277
subst 2276 127 0 2053 2278
* 69 0
= 2280 1
* 64 0
mul0 64
law 2283
* 1 0
= 2280 2285
* 1 17
= 70 2287
spec 66 5 2053
spec 2288 1 2289
refl 411
law 2291
subst 2286 59 64 2290 2292
subst 2281 2282 0 2284 2293
subst 2275 0 127 2279 2294
* 69 241
= 1 2296
+ 306 1
= 2298 344
imp 2299 89
all 2300
imp 2301 89
= 241 0
imp 2302 2303
+ 344 1
= 2305 305
imp 2306 89
all 2307
imp 2308 89
+ 260 112
= 2310 1035
v n16
= 169 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 299
all 2317
all 2318
s 1148
* 2320 5
s 2321
= 304 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 241
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2335 89
imp 2319 2336
imp 2337 89
imp 2338 89
imp 259 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
= 343 1122
imp 2348 89
all 2349
imp 2350 89
+ 1127 127
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 89
imp 1118 2360
imp 2361 89
imp 2362 89
imp 259 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
* 59 334
= 2372 17
imp 2373 89
imp 410 2374
imp 2375 89
imp 2376 89
imp 2371 2377
imp 2378 89
imp 2379 89
imp 2347 2380
imp 2381 89
imp 2382 89
imp 2311 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2309 2397
imp 2398 89
imp 2304 2399
imp 2400 89
+ 382 127
= 2402 344
+ 383 1
= 2404 1513
imp 2405 89
all 2406
imp 2407 89
+ 1518 382
= 17 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2408 2414
imp 2415 89
imp 2416 89
imp 1510 2417
imp 2418 89
imp 2419 89
imp 259 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
* 70 241
= 2429 112
imp 2213 2430
imp 1070 2431
imp 2428 2432
imp 2403 2433
imp 2401 2434
+ 1043 1
= 2436 305
imp 2437 89
all 2438
imp 2439 89
= 382 0
imp 2440 2441
+ 305 1
= 2443 334
imp 2444 89
all 2445
imp 2446 89
+ 1035 112
= 2448 1156
v n17
= 169 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 299
all 2455
all 2456
s 1111
* 2458 5
s 2459
= 304 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 241
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2457 2474
imp 2475 89
imp 2476 89
imp 259 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
= 343 2322
imp 2486 89
all 2487
imp 2488 89
+ 2327 127
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2489 2495
imp 2496 89
imp 2497 89
imp 2319 2498
imp 2499 89
imp 2500 89
imp 259 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
* 59 260
= 2510 17
imp 2511 89
imp 410 2512
imp 2513 89
imp 2514 89
imp 2509 2515
imp 2516 89
imp 2517 89
imp 2485 2518
imp 2519 89
imp 2520 89
imp 2449 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2447 2535
imp 2536 89
imp 2442 2537
imp 2538 89
+ 344 241
= 2540 305
= 1097 1478
imp 2542 89
all 2543
imp 2544 89
+ 1483 344
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 1475 2554
imp 2555 89
imp 2556 89
imp 259 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
= 381 308
imp 2566 89
all 2567
imp 2568 89
+ 313 112
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 302 2578
imp 2579 89
imp 2580 89
imp 259 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
* 59 382
= 2590 127
imp 2589 2591
imp 1538 2592
imp 2565 2593
imp 2541 2594
imp 2539 2595
all 2596
+ 1511 1
= 2598 334
imp 2599 89
all 2600
imp 2601 89
= 344 0
imp 2602 2603
+ 334 1
= 2605 260
imp 2606 89
all 2607
imp 2608 89
+ 1156 112
= 2610 1119
v n18
= 169 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 299
all 2617
all 2618
s 2312
* 2620 5
s 2621
= 304 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 241
= 17 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
imp 2619 2636
imp 2637 89
imp 2638 89
imp 259 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
= 343 2460
imp 2648 89
all 2649
imp 2650 89
+ 2465 127
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 2659 89
imp 2457 2660
imp 2661 89
imp 2662 89
imp 259 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
* 59 1035
= 2672 17
imp 2673 89
imp 410 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 2647 2680
imp 2681 89
imp 2682 89
imp 2611 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2609 2697
imp 2698 89
imp 2604 2699
imp 2700 89
+ 305 382
= 2702 334
= 304 1159
imp 2704 89
all 2705
imp 2706 89
+ 1164 241
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2707 2713
imp 2714 89
imp 2715 89
imp 1155 2716
imp 2717 89
imp 2718 89
imp 259 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
= 343 1478
imp 2728 89
all 2729
imp 2730 89
+ 1483 127
= 17 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
imp 1475 2740
imp 2741 89
imp 2742 89
imp 259 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 381 1045
imp 2752 89
all 2753
imp 2754 89
+ 1050 112
= 17 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2755 2761
imp 2762 89
imp 2763 89
imp 1042 2764
imp 2765 89
imp 2766 89
imp 259 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
* 59 344
= 2776 17
imp 2775 2777
imp 2751 2778
imp 2727 2779
imp 2703 2780
imp 2701 2781
all 2782
all 2783
+ 1476 1
= 2785 260
imp 2786 89
all 2787
imp 2788 89
= 305 0
imp 2789 2790
+ 260 1
= 2792 1035
imp 2793 89
all 2794
imp 2795 89
+ 1119 112
= 2797 1148
v n19
= 169 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 299
all 2804
all 2805
s 2450
* 2807 5
s 2808
= 304 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 241
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2806 2823
imp 2824 89
imp 2825 89
imp 259 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
= 343 2622
imp 2835 89
all 2836
imp 2837 89
+ 2627 127
= 17 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2838 2844
imp 2845 89
imp 2846 89
imp 2619 2847
imp 2848 89
imp 2849 89
imp 259 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
* 59 1156
= 2859 17
imp 2860 89
imp 410 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
imp 2834 2867
imp 2868 89
imp 2869 89
imp 2798 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2796 2884
imp 2885 89
imp 2791 2886
imp 2887 89
imp 410 1186
imp 1184 2889
imp 1147 2890
imp 1110 2891
imp 2888 2892
all 2893
all 2894
all 2895
+ 1157 1
= 2897 1035
imp 2898 89
all 2899
imp 2900 89
imp 2901 1102
+ 1035 1
= 2903 1156
imp 2904 89
all 2905
imp 2906 89
+ 1148 112
= 2908 1111
v n20
= 169 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 299
all 2915
all 2916
s 2612
* 2918 5
s 2919
= 304 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 241
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
imp 2933 89
imp 2917 2934
imp 2935 89
imp 2936 89
imp 259 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
= 343 2809
imp 2946 89
all 2947
imp 2948 89
+ 2814 127
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 2806 2958
imp 2959 89
imp 2960 89
imp 259 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 1190
imp 2970 89
imp 2971 89
imp 2945 2972
imp 2973 89
imp 2974 89
imp 2909 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2907 2989
imp 2990 89
imp 2902 2991
imp 2992 89
imp 2371 1443
imp 2347 2994
imp 2311 2995
imp 2993 2996
all 2997
all 2998
all 2999
all 3000
+ 1120 1
= 3002 382
imp 3003 89
all 3004
imp 3005 89
imp 3006 1102
= 1104 1119
imp 3008 89
all 3009
imp 3010 89
= 1109 2312
v n21
= 169 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 299
all 3018
all 3019
s 2799
* 3021 5
s 3022
= 304 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 241
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 3036 89
imp 3020 3037
imp 3038 89
imp 3039 89
imp 259 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 1193
imp 3049 89
imp 3050 89
imp 3012 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3011 3065
imp 3066 89
imp 3007 3067
imp 3068 89
= 1033 1156
imp 2485 1444
imp 3070 3071
imp 3069 3072
all 3073
all 3074
all 3075
all 3076
all 3077
spec 1453 382 2053
spec 3078 241 3079
spec 3001 127 3080
spec 2896 112 3081
spec 2784 17 3082
spec 2597 5 3083
spec 2435 1 3084
mp 1214 3085 2053
mp 1034 3086 2053
mp 1070 3087 2053
mp 1094 3088 2053
mp 410 3089 2053
refl 1095
law 3091
subst 2297 1095 17 3090 3092
subst 2274 1095 0 2295 3093
mp 2236 2273 3094
intro 3095
refl 0
law 3097
subst 191 0 127 2053 3098
mp 1102 3096 3099
intro 3100
mp 2225 2235 3101
mp 2223 2053 3102
intro 3103
gen 3104
mp 2218 2219 3105
intro 3106
dne 3107
mp 590 2053 3108
intro 3109
gen 3110
mp 2215 2216 3111
intro 3112
dne 3113
mp 719 2053 3114
intro 3115
gen 3116
mp 2215 2216 3117
intro 3118
dne 3119
mp 472 2053 3120
intro 3121
gen 3122
mp 604 2053 3123
intro 3124
dne 3125
intro 3126
intro 3127
gen 3128
gen 3129
gen 3130
mp 2047 2189 3131
intro 3132
s 380
+ 3134 1
= 3135 17
imp 3136 89
all 3137
imp 3138 89
imp 3139 191
= 25 380
imp 3141 89
all 3142
imp 3143 89
= 1033 383
= 304 1923
imp 3146 89
all 3147
imp 3148 89
+ 1928 241
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 3157 89
imp 1920 3158
imp 3159 89
imp 3160 89
imp 259 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 1735
imp 3170 89
imp 3171 89
imp 3145 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3144 3186
imp 3187 89
imp 3140 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
all 3193
imp 2041 3194
all 3195
imp 472 191
= 25 0
imp 3198 89
all 3199
imp 3200 89
= 1033 0
= 304 246
imp 3203 89
all 3204
imp 3205 89
+ 251 241
= 17 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 3214 89
imp 450 3215
imp 3216 89
imp 3217 89
imp 259 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 1735
imp 3227 89
imp 3228 89
imp 3202 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3201 3243
imp 3244 89
imp 3197 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
all 3250
ind 2041
imp 476 238
imp 216 89
all 3254
imp 3255 89
= 240 0
imp 3226 419
imp 3258 89
imp 3259 89
imp 3257 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3256 3274
imp 3275 89
imp 3253 3276
imp 3277 89
spec 3248 0 2053
imp 476 3278
spec 442 0 2053
spec 3280 1 3281
spec 2231 1 2232
spec 97 1 2053
mp 97 3283 3284
subst 191 0 1 2053 3098
mp 191 2053 3286
intro 3287
mp 2094 3285 3288
mp 476 3282 3289
mp 3278 3279 3290
intro 3291
mp 3250 2053 3292
intro 3293
imp 476 1231
imp 3226 1880
imp 3296 89
imp 3297 89
imp 3257 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3256 3312
imp 3313 89
imp 3295 3314
imp 3315 89
spec 3248 51 2053
subst 2140 1 0 2053 2145
spec 1312 0 2053
subst 3316 0 1 3318 3319
mp 3316 3317 3320
intro 3321
mp 3250 2053 3322
intro 3323
mp 192 3294 3324
intro 3325
dne 3326
gen 3327
mp 3251 3252 3328
spec 198 1 2053
mp 192 3330 2053
= 1973 112
imp 3332 89
all 3333
imp 3334 89
imp 3335 191
= 113 342
imp 3337 89
all 3338
imp 3339 89
= 1771 345
imp 2007 1848
imp 3342 89
imp 3343 89
imp 3341 3344
imp 3345 89
imp 3346 89
all 3347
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
imp 3340 3358
imp 3359 89
imp 3336 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 2130 89
all 3366
imp 3367 89
spec 3368 1 2053
= 1644 127
imp 3370 89
all 3371
imp 3372 89
imp 3373 191
= 128 303
imp 3375 89
all 3376
imp 3377 89
= 1467 306
imp 1538 1618
imp 3380 89
imp 3381 89
imp 1685 3382
imp 3383 89
imp 3384 89
imp 3379 3385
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
imp 3378 3399
imp 3400 89
imp 3374 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
= 304 380
imp 3407 89
all 3408
imp 3409 89
imp 3410 191
= 381 241
imp 3412 89
all 3413
imp 3414 89
= 1912 305
imp 1503 1951
imp 3417 89
imp 3418 89
imp 3416 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3415 3433
imp 3434 89
imp 3411 3435
imp 3436 89
imp 3437 89
all 3438
= 2404 17
imp 3440 89
all 3441
imp 3442 89
imp 3443 191
= 25 382
imp 3445 89
all 3446
imp 3447 89
= 1033 334
imp 2727 1735
imp 3450 89
imp 3451 89
imp 3449 3452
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
imp 3448 3466
imp 3467 89
imp 3444 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
spec 3473 6 2053
s 383
+ 3475 1
= 3476 241
imp 3477 89
all 3478
imp 3479 89
imp 3480 191
+ 241 1
= 3482 383
imp 3483 89
all 3484
imp 3485 89
+ 305 112
= 3487 1043
= 169 2320
imp 3489 89
all 3490
imp 3491 89
imp 3492 299
all 3493
all 3494
s 1157
* 3496 5
s 3497
= 304 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 241
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 259 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 2751 1618
imp 3524 89
imp 3525 89
imp 3523 3526
imp 3527 89
imp 3528 89
imp 3488 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3486 3543
imp 3544 89
imp 3481 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3373 216
imp 1538 1692
imp 3552 89
imp 3553 89
imp 1685 3554
imp 3555 89
imp 3556 89
imp 3379 3557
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
imp 3568 89
all 3569
imp 3570 89
imp 3378 3571
imp 3572 89
imp 3551 3573
imp 3574 89
spec 3548 8 2053
= 3476 5
imp 3577 89
all 3578
imp 3579 89
= 18 0
imp 3580 3581
= 8 383
imp 3583 89
all 3584
imp 3585 89
= 240 1043
+ 382 241
* 59 3588
= 3589 17
imp 3590 89
imp 410 3591
imp 3592 89
imp 3593 89
imp 372 3594
imp 3595 89
imp 3596 89
imp 3523 3597
imp 3598 89
imp 3599 89
imp 3587 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3586 3614
imp 3615 89
imp 3582 3616
imp 3617 89
= 1 127
refl 112
law 3620
subst 3619 112 168 2053 3621
= 304 112
imp 3623 89
all 3624
imp 3625 89
imp 3626 1461
= 113 241
imp 3628 89
all 3629
imp 3630 89
= 1771 305
imp 1503 1823
imp 3633 89
imp 3634 89
imp 3632 3635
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
imp 3646 89
all 3647
imp 3648 89
imp 3631 3649
imp 3650 89
imp 3627 3651
imp 3652 89
= 2404 127
imp 3654 89
all 3655
imp 3656 89
imp 3657 2236
= 128 382
imp 3659 89
all 3660
imp 3661 89
= 1467 334
= 2590 17
imp 3664 89
imp 410 3665
imp 3666 89
imp 3667 89
imp 1538 3668
imp 3669 89
imp 3670 89
imp 2727 3671
imp 3672 89
imp 3673 89
imp 3663 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3662 3688
imp 3689 89
imp 3658 3690
imp 3691 89
= 2404 342
imp 3693 89
all 3694
imp 3695 89
imp 3696 191
= 343 382
imp 3698 89
all 3699
imp 3700 89
= 1578 334
imp 2727 1621
imp 3703 89
imp 3704 89
imp 3702 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3701 3719
imp 3720 89
imp 3697 3721
imp 3722 89
= 3476 342
imp 3724 89
all 3725
imp 3726 89
imp 3727 3198
= 343 383
imp 3729 89
all 3730
imp 3731 89
= 1578 1043
* 59 2402
= 3734 17
imp 3735 89
imp 410 3736
imp 3737 89
imp 3738 89
imp 1614 3739
imp 3740 89
imp 3741 89
imp 3523 3742
imp 3743 89
imp 3744 89
imp 3733 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3732 3759
imp 3760 89
imp 3728 3761
imp 3762 89
imp 3723 3763
imp 3692 3764
= 1097 241
imp 3766 89
all 3767
imp 3768 89
imp 3769 1461
= 3482 344
imp 3771 89
all 3772
imp 3773 89
= 3487 260
imp 2751 1544
imp 3776 89
imp 3777 89
imp 1147 3778
imp 3779 89
imp 3780 89
imp 3775 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3774 3795
imp 3796 89
imp 3770 3797
imp 3798 89
= 1097 303
imp 3800 89
all 3801
imp 3802 89
imp 3803 191
= 304 344
imp 3805 89
all 3806
imp 3807 89
+ 306 112
= 3809 260
= 343 1660
imp 3811 89
all 3812
imp 3813 89
+ 1665 127
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 89
imp 1657 3823
imp 3824 89
imp 3825 89
imp 259 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 1618
imp 3835 89
imp 3836 89
imp 1147 3837
imp 3838 89
imp 3839 89
imp 3810 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3808 3854
imp 3855 89
imp 3804 3856
imp 3857 89
s 345
+ 3859 1
= 3860 303
imp 3861 89
all 3862
imp 3863 89
imp 3864 216
= 304 345
imp 3866 89
all 3867
imp 3868 89
= 3809 1511
= 169 2458
imp 3871 89
all 3872
imp 3873 89
imp 3874 299
all 3875
all 3876
s 1120
* 3878 5
s 3879
= 304 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 241
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3893 89
imp 3877 3894
imp 3895 89
imp 3896 89
imp 259 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3834 1692
imp 3906 89
imp 3907 89
imp 3905 3908
imp 3909 89
imp 3910 89
imp 3870 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3869 3925
imp 3926 89
imp 3865 3927
imp 3928 89
imp 3858 3929
imp 3799 3930
all 3931
= 2298 112
imp 3933 89
all 3934
imp 3935 89
imp 3936 1461
= 113 305
imp 3938 89
all 3939
imp 3940 89
= 1771 1035
imp 2347 1823
imp 3943 89
imp 3944 89
imp 3942 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3941 3959
imp 3960 89
imp 3937 3961
imp 3962 89
= 2298 380
imp 3964 89
all 3965
imp 3966 89
imp 3967 191
= 381 305
imp 3969 89
all 3970
imp 3971 89
= 1912 1035
imp 2347 1951
imp 3974 89
imp 3975 89
imp 3973 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3972 3990
imp 3991 89
imp 3968 3992
imp 3993 89
s 306
+ 3995 1
= 3996 380
imp 3997 89
all 3998
imp 3999 89
imp 4000 216
= 381 306
imp 4002 89
all 4003
imp 4004 89
= 1912 1476
= 169 2620
imp 4007 89
all 4008
imp 4009 89
imp 4010 299
all 4011
all 4012
s 2320
* 4014 5
s 4015
= 304 4016
imp 4017 89
all 4018
imp 4019 89
* 1 4016
+ 4021 241
= 17 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
imp 4029 89
imp 4013 4030
imp 4031 89
imp 4032 89
imp 259 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 2010
imp 4042 89
imp 4043 89
imp 4006 4044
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
imp 4055 89
all 4056
imp 4057 89
imp 4005 4058
imp 4059 89
imp 4001 4060
imp 4061 89
imp 3994 4062
imp 3963 4063
all 4064
all 4065
spec 2036 127 2053
spec 4066 17 4067
spec 3932 5 4068
spec 3765 1 4069
mp 3653 4070 2053
mp 3437 4071 2053
subst 3618 168 112 3622 4072
mp 3575 3576 4073
intro 4074
mp 3550 2053 4075
intro 4076
gen 4077
mp 3439 3474 4078
intro 4079
dne 4080
mp 3406 2053 4081
intro 4082
gen 4083
mp 2089 3369 4084
intro 4085
dne 4086
mp 3365 2053 4087
intro 4088
gen 4089
mp 196 3331 4090
intro 4091
dne 4092
mp 3193 2053 4093
intro 4094
+ 283 1
= 4096 5
imp 4097 89
all 4098
imp 4099 89
imp 4100 1231
= 8 168
imp 4102 89
all 4103
imp 4104 89
= 240 303
= 169 1511
imp 4107 89
all 4108
imp 4109 89
imp 4110 299
all 4111
all 4112
* 3995 5
s 4114
= 304 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 241
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
imp 4128 89
imp 4113 4129
imp 4130 89
imp 4131 89
imp 259 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 1880
imp 4141 89
imp 4142 89
imp 4106 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4105 4157
imp 4158 89
imp 4101 4159
imp 4160 89
spec 3191 51 2053
= 3135 5
imp 4163 89
all 4164
imp 4165 89
imp 4166 1231
= 8 380
imp 4168 89
all 4169
imp 4170 89
= 240 383
imp 3169 1880
imp 4173 89
imp 4174 89
imp 4172 4175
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
imp 4186 89
all 4187
imp 4188 89
imp 4171 4189
imp 4190 89
imp 4167 4191
imp 4192 89
spec 1312 6 2053
subst 4193 0 1 3318 4194
mp 4161 4162 4195
intro 4196
mp 3193 2053 4197
intro 4198
mp 192 4095 4199
intro 4200
dne 4201
gen 4202
intro 4203
gen 4204
mp 3196 3329 4205
mp 2042 3133 4206
intro 4207
imp 1765 89
= 112 17
imp 4210 89
= 17 112
imp 4212 89
imp 2274 89
= 343 5
imp 4215 89
all 4216
imp 4217 89
imp 4214 4218
imp 853 4219
spec 210 17 2053
spec 4220 112 4221
= 304 5
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
= 8 241
imp 4228 89
all 4229
imp 4230 89
imp 4227 4231
spec 1316 112 2053
spec 4232 17 4233
mp 4209 4234 2053
mp 1770 4222 4235
subst 2268 17 112 2053 2270
mp 4210 2053 4237
intro 4238
mp 4213 4236 4239
imp 1648 3581
imp 1614 3594
imp 4242 89
imp 4243 89
imp 1685 4244
imp 4245 89
imp 4246 89
imp 1650 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 785 4261
imp 4262 89
imp 4241 4263
imp 4264 89
imp 1572 1461
imp 1614 1544
imp 4267 89
imp 4268 89
imp 1503 4269
imp 4270 89
imp 4271 89
imp 1579 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 1577 4286
imp 4287 89
imp 4266 4288
imp 4289 89
imp 1460 2236
imp 1503 3671
imp 4292 89
imp 4293 89
imp 1468 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 1466 4308
imp 4309 89
imp 4291 4310
imp 4311 89
+ 342 5
= 4313 241
= 2404 241
imp 4315 89
all 4316
imp 4317 89
= 112 0
imp 4318 4319
= 3482 382
imp 4321 89
all 4322
imp 4323 89
= 3487 334
imp 2777 89
imp 410 4326
imp 4327 89
imp 4328 89
imp 2751 4329
imp 4330 89
imp 4331 89
imp 2727 4332
imp 4333 89
imp 4334 89
imp 4325 4335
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
imp 4346 89
all 4347
imp 4348 89
imp 4324 4349
imp 4350 89
imp 4320 4351
imp 4352 89
= 2404 303
imp 4354 89
all 4355
imp 4356 89
imp 4357 191
= 304 382
imp 4359 89
all 4360
imp 4361 89
= 3809 334
imp 2727 3837
imp 4364 89
imp 4365 89
imp 4363 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4362 4380
imp 4381 89
imp 4358 4382
imp 4383 89
= 3476 303
imp 4385 89
all 4386
imp 4387 89
= 113 0
imp 4388 4389
= 304 383
imp 4391 89
all 4392
imp 4393 89
= 3809 1043
+ 344 127
* 59 4396
= 4397 17
imp 4398 89
imp 410 4399
imp 4400 89
imp 4401 89
imp 3834 4402
imp 4403 89
imp 4404 89
imp 3523 4405
imp 4406 89
imp 4407 89
imp 4395 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4394 4422
imp 4423 89
imp 4390 4424
imp 4425 89
imp 4384 4426
imp 4353 4427
imp 4314 4428
+ 303 17
= 4430 382
imp 1101 1461
imp 1184 1544
imp 4433 89
imp 4434 89
imp 1147 4435
imp 4436 89
imp 4437 89
imp 1110 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 1108 4452
imp 4453 89
imp 4432 4454
imp 4455 89
= 1097 383
imp 4457 89
all 4458
imp 4459 89
imp 4460 191
= 2404 344
imp 4462 89
all 4463
imp 4464 89
+ 1043 112
= 4466 260
= 343 3498
imp 4468 89
all 4469
imp 4470 89
+ 3503 127
= 17 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4471 4477
imp 4478 89
imp 4479 89
imp 3495 4480
imp 4481 89
imp 4482 89
imp 259 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 1618
imp 4492 89
imp 4493 89
imp 1147 4494
imp 4495 89
imp 4496 89
imp 4467 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4465 4511
imp 4512 89
imp 4461 4513
imp 4514 89
= 3860 383
imp 4516 89
all 4517
imp 4518 89
imp 4519 216
= 2404 345
imp 4521 89
all 4522
imp 4523 89
= 4466 1511
imp 4491 1692
imp 4526 89
imp 4527 89
imp 3905 4528
imp 4529 89
imp 4530 89
imp 4525 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4524 4545
imp 4546 89
imp 4520 4547
imp 4548 89
imp 4515 4549
imp 4456 4550
imp 4431 4551
all 4552
+ 383 17
= 4554 344
imp 2302 1461
imp 2371 1544
imp 4557 89
imp 4558 89
imp 2347 4559
imp 4560 89
imp 4561 89
imp 2311 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 2309 4576
imp 4577 89
imp 4556 4578
imp 4579 89
= 2298 345
imp 4581 89
all 4582
imp 4583 89
imp 4584 191
= 1097 305
imp 4586 89
all 4587
imp 4588 89
+ 1511 112
= 4590 1035
= 343 3880
imp 4592 89
all 4593
imp 4594 89
+ 3885 127
= 17 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4595 4601
imp 4602 89
imp 4603 89
imp 3877 4604
imp 4605 89
imp 4606 89
imp 259 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 1618
imp 4616 89
imp 4617 89
imp 2347 4618
imp 4619 89
imp 4620 89
imp 4591 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4589 4635
imp 4636 89
imp 4585 4637
imp 4638 89
= 3996 345
imp 4640 89
all 4641
imp 4642 89
imp 4643 216
= 1097 306
imp 4645 89
all 4646
imp 4647 89
= 4590 1476
imp 4615 1692
imp 4650 89
imp 4651 89
imp 4041 4652
imp 4653 89
imp 4654 89
imp 4649 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4648 4669
imp 4670 89
imp 4644 4671
imp 4672 89
imp 4639 4673
imp 4580 4674
imp 4555 4675
all 4676
all 4677
= 1455 305
= 2436 127
imp 4680 89
all 4681
imp 4682 89
imp 4683 1461
= 128 334
imp 4685 89
all 4686
imp 4687 89
= 1467 1156
imp 2485 1547
imp 4690 89
imp 4691 89
imp 4689 4692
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
imp 4688 4706
imp 4707 89
imp 4684 4708
imp 4709 89
= 2436 342
imp 4711 89
all 4712
imp 4713 89
imp 4714 191
= 343 334
imp 4716 89
all 4717
imp 4718 89
= 1578 1156
imp 2485 1621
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
imp 4715 4739
imp 4740 89
+ 1921 1
= 4742 342
imp 4743 89
all 4744
imp 4745 89
imp 4746 216
= 343 1043
imp 4748 89
all 4749
imp 4750 89
= 1578 1157
= 169 2807
imp 4753 89
all 4754
imp 4755 89
imp 4756 299
all 4757
all 4758
s 2458
* 4760 5
s 4761
= 304 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 241
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4759 4776
imp 4777 89
imp 4778 89
imp 259 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 1695
imp 4788 89
imp 4789 89
imp 4752 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4751 4804
imp 4805 89
imp 4747 4806
imp 4807 89
imp 4741 4808
imp 4710 4809
imp 4679 4810
all 4811
all 4812
all 4813
spec 1723 127 2053
spec 4814 112 4815
spec 4678 1 4816
spec 4553 17 4817
spec 4429 5 4818
mp 1908 4819 2053
mp 4312 4820 2053
mp 4290 4821 2053
mp 4265 2053 4822
intro 4823
gen 4824
mp 1910 4240 4825
intro 4826
dne 4827
mp 2031 2053 4828
intro 4829
imp 1648 191
imp 1685 1621
imp 4832 89
imp 4833 89
imp 1650 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 785 4848
imp 4849 89
imp 4831 4850
imp 4851 89
= 1 18
= 13 51
= 1 17
= 381 112
imp 4856 89
all 4857
imp 4858 89
imp 4859 1231
= 113 112
imp 4861 89
all 4862
imp 4863 89
= 1771 382
imp 1820 1288
imp 4866 89
imp 4867 89
imp 1070 4868
imp 4869 89
imp 4870 89
imp 4865 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4864 4885
imp 4886 89
imp 4860 4887
imp 4888 89
imp 4859 1461
imp 1070 1823
imp 4891 89
imp 4892 89
imp 4865 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4864 4907
imp 4908 89
imp 4890 4909
imp 4910 89
= 343 127
imp 4912 89
all 4913
imp 4914 89
imp 4915 2236
= 128 127
imp 4917 89
all 4918
imp 4919 89
= 1467 344
imp 1796 3671
imp 4922 89
imp 4923 89
imp 4921 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4920 4938
imp 4939 89
imp 4916 4940
imp 4941 89
imp 4915 191
imp 1796 3382
imp 4944 89
imp 4945 89
imp 4921 4946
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
imp 4957 89
all 4958
imp 4959 89
imp 4920 4960
imp 4961 89
imp 4943 4962
imp 4963 89
= 17 1
imp 4964 4965
imp 4942 4966
= 304 241
imp 4968 89
all 4969
imp 4970 89
imp 4971 1461
= 3482 241
imp 4973 89
all 4974
imp 4975 89
= 3487 305
imp 1503 3778
imp 4978 89
imp 4979 89
imp 4977 4980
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
imp 4991 89
all 4992
imp 4993 89
imp 4976 4994
imp 4995 89
imp 4972 4996
imp 4997 89
imp 4971 191
imp 1503 3526
imp 5000 89
imp 5001 89
imp 4977 5002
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
imp 4976 5016
imp 5017 89
imp 4999 5018
imp 5019 89
imp 5020 104
imp 4998 5021
all 5022
= 2404 112
imp 5024 89
all 5025
imp 5026 89
imp 5027 1461
= 113 382
imp 5029 89
all 5030
imp 5031 89
= 1771 334
imp 2727 1823
imp 5034 89
imp 5035 89
imp 5033 5036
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
imp 5047 89
all 5048
imp 5049 89
imp 5032 5050
imp 5051 89
imp 5028 5052
imp 5053 89
imp 5027 191
imp 2727 1848
imp 5056 89
imp 5057 89
imp 5033 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5032 5072
imp 5073 89
imp 5055 5074
imp 5075 89
imp 5076 104
imp 5054 5077
all 5078
all 5079
spec 1874 17 2053
spec 5080 17 5081
spec 5023 5 5082
spec 4967 51 5083
= 7 127
imp 5085 89
all 5086
imp 5087 89
imp 5088 2236
= 1467 127
imp 1258 3671
imp 5091 89
imp 5092 89
imp 5090 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 853 5107
imp 5108 89
imp 5089 5109
imp 5110 89
subst 5111 112 17 2053 2053
mp 4911 5084 5112
spec 1901 17 2053
mp 4889 5113 5114
refl 5
law 5116
subst 4855 5 51 5115 5117
= 463 51
imp 1642 191
imp 1572 5120
imp 3470 191
imp 3443 5122
all 5123
spec 1760 112 2053
spec 5124 168 5125
spec 5121 1 5126
= 7 342
imp 5128 89
all 5129
imp 5130 89
subst 3619 112 17 2053 3621
spec 92 168 2053
subst 5131 17 112 5132 5133
mp 1906 5127 5134
mp 1972 5135 2053
subst 2140 1 0 5136 2145
add0 51
law 5138
subst 5119 0 1 5137 5139
subst 4854 51 5 5118 5140
refl 8
law 5142
subst 4853 8 51 5141 5143
imp 5131 1231
= 1578 127
imp 1614 1288
imp 5147 89
imp 5148 89
imp 1258 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 4218 5166
imp 5167 89
imp 5145 5168
imp 5169 89
= 380 193
refl 168
law 5172
subst 5171 17 112 5132 5173
spec 1901 168 2053
subst 5170 168 380 5174 5175
subst 4852 51 8 5144 5176
mp 2031 2053 5177
intro 5178
mp 4211 4830 5179
intro 5180
dne 5181
mp 2031 2053 5182
intro 5183
= 13 0
imp 1460 191
imp 1503 3382
imp 5187 89
imp 5188 89
imp 1468 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 1466 5203
imp 5204 89
imp 5186 5205
imp 5206 89
imp 5207 191
imp 1460 5208
spec 5124 17 5125
spec 5209 5 5210
mp 1765 5211 2053
mp 1844 5212 2053
subst 4855 5 0 5213 5117
= 2 0
= 113 380
imp 5216 89
all 5217
imp 5218 89
imp 853 4226
imp 1460 5220
= 2404 5
imp 5222 89
all 5223
imp 5224 89
imp 108 5225
imp 3443 5226
all 5227
spec 125 380 2053
spec 5228 17 5229
spec 5221 168 5230
mp 1765 5231 2053
spec 102 17 2053
mp 5219 5232 5233
mp 1906 5127 5234
mp 1972 5235 2053
subst 2140 1 0 5236 2145
add0 0
law 5238
subst 5215 0 1 5237 5239
subst 5185 0 5 5214 5240
subst 4853 8 0 5241 5143
= 1644 5
imp 5243 89
all 5244
imp 5245 89
imp 5246 238
= 8 303
imp 5248 89
all 5249
imp 5250 89
= 240 306
imp 1685 419
imp 5253 89
imp 5254 89
imp 5252 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5251 5269
imp 5270 89
imp 5247 5271
imp 5272 89
imp 5246 5273
spec 442 380 2053
spec 5274 168 5275
= 1644 6
imp 5277 89
all 5278
imp 5279 89
imp 4226 5280
spec 175 380 2053
spec 5281 17 5282
mp 1765 5283 2053
mp 1977 5276 5284
subst 4852 0 8 5242 5285
mp 2031 2053 5286
intro 5287
mp 4209 5184 5288
intro 5289
dne 5290
intro 5291
intro 5292
gen 5293
gen 5294
gen 5295
gen 5296
mp 2037 4208 5297
intro 5298
spec 1031 1 2053
= 169 17
imp 5301 89
all 5302
imp 5303 89
imp 5304 1231
= 25 17
imp 5306 89
all 5307
imp 5308 89
= 1033 241
imp 1094 1288
imp 5311 89
imp 5312 89
imp 333 5313
imp 5314 89
imp 5315 89
imp 5310 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5309 5330
imp 5331 89
imp 5305 5332
imp 5333 89
* 52 51
= 5335 1
+ 5 0
= 5337 5
+ 17 0
= 5339 17
= 1283 5
imp 5341 4889
imp 1341 5342
imp 1437 5343
imp 1437 5344
imp 5340 5345
+ 112 0
= 5347 112
= 304 385
imp 5349 89
all 5350
imp 5351 89
+ 390 241
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 89
imp 379 5361
imp 5362 89
imp 5363 89
imp 259 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
= 343 385
imp 5373 89
all 5374
imp 5375 89
+ 390 127
= 17 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5376 5382
imp 5383 89
imp 5384 89
imp 379 5385
imp 5386 89
imp 5387 89
imp 259 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 4915 1231
imp 1538 1288
imp 5398 89
imp 5399 89
imp 1796 5400
imp 5401 89
imp 5402 89
imp 4921 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 4920 5417
imp 5418 89
imp 5397 5419
imp 5420 89
imp 1284 5421
imp 1341 5422
imp 5396 5423
imp 5372 5424
imp 5348 5425
all 5426
+ 127 0
= 5428 127
imp 4971 1231
imp 2751 1288
imp 5431 89
imp 5432 89
imp 1503 5433
imp 5434 89
imp 5435 89
imp 4977 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 4976 5450
imp 5451 89
imp 5430 5452
imp 5453 89
imp 1284 5454
imp 1341 5455
imp 372 5456
imp 1258 5457
imp 5429 5458
all 5459
all 5460
= 2404 382
imp 5462 89
all 5463
imp 5464 89
imp 5465 1231
= 1104 382
imp 5467 89
all 5468
imp 5469 89
= 1109 334
imp 1184 1288
imp 5472 89
imp 5473 89
imp 2727 5474
imp 5475 89
imp 5476 89
imp 5471 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5470 5491
imp 5492 89
imp 5466 5493
imp 5494 89
imp 1284 5495
imp 410 5496
imp 1094 5497
imp 333 5498
imp 5310 5499
all 5500
all 5501
all 5502
= 1097 344
imp 5504 89
all 5505
imp 5506 89
imp 5507 1102
= 2305 344
imp 5509 89
all 5510
imp 5511 89
= 2310 260
imp 2371 1190
imp 5514 89
imp 5515 89
imp 1147 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5512 5533
imp 5534 89
imp 5508 5535
imp 5536 89
imp 1096 5537
imp 410 5538
imp 1820 5539
imp 1070 5540
imp 4865 5541
all 5542
all 5543
all 5544
all 5545
= 2298 382
imp 5547 89
all 5548
imp 5549 89
imp 5550 1102
= 1104 305
imp 5552 89
all 5553
imp 5554 89
= 1109 1035
imp 2347 1193
imp 5557 89
imp 5558 89
imp 5556 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5555 5573
imp 5574 89
imp 5551 5575
imp 5576 89
imp 1096 5577
imp 410 5578
imp 1094 5579
imp 1796 5580
imp 2066 5581
all 5582
all 5583
all 5584
all 5585
all 5586
spec 1225 5 2053
spec 5587 5 5588
spec 5546 51 5589
spec 5503 0 5590
spec 5461 1 5591
spec 5427 1 5592
spec 5346 51 5593
add0 5
law 5595
mp 5338 5594 5596
mp 987 5597 2053
mp 987 5598 2053
mp 462 5599 2053
* 5 51
* 5601 51
= 5602 1
spec 53 1 2053
= 5602 52
refl 5335
law 5606
subst 5605 52 1 5604 5607
subst 5603 52 1 5604 5608
mp 5336 5600 5609
mp 5334 2053 5610
intro 5611
gen 5612
mp 1030 5300 5613
intro 5614
dne 5615
gen 5616
mp 1902 5299 5617
intro 5618
imp 2589 89
all 5620
spec 1031 127 2053
= 127 112
= 241 127
= 69 193
imp 5625 89
all 5626
= 59 0
imp 5628 89
spec 198 59 2053
= 0 59
spec 2095 59 2096
= 463 148
imp 5633 89
all 5634
imp 5635 89
imp 476 5636
imp 719 5637
spec 483 5 2053
spec 5638 1 5639
spec 2263 5 2264
mp 1820 5641 2053
mp 472 5640 5642
imp 2213 476
spec 1726 112 2053
spec 5644 1 5645
mp 410 5646 2053
mp 476 5643 5647
mp 480 5632 5648
= 1 69
refl 59
law 5651
subst 5650 59 0 2053 5652
mp 5631 5649 5653
intro 5654
mp 5629 5630 5655
= 382 241
* 382 193
* 241 193
= 5658 5659
* 344 193
= 5661 5658
= 344 382
imp 5662 5663
* 305 193
= 5665 221
= 305 5
imp 5666 5667
all 5668
spec 229 382 2053
spec 5669 241 5670
spec 5664 1 5671
* 344 1
* 382 1
= 5673 5674
* 344 579
= 5676 1
* 69 382
* 241 69
* 579 344
= 5680 1
= 127 1
* 579 382
= 5683 1
* 17 241
* 5 5685
* 382 579
= 1 5687
= 5687 1
* 5 17
* 241 5690
* 17 112
* 382 5692
= 5693 1
* 241 17
* 5 5695
* 382 112
* 17 5697
= 5698 70
* 1 382
= 5674 5700
spec 66 241 2053
spec 5701 17 5702
refl 5696
law 5704
subst 5699 5695 5685 5703 5705
* 5 241
* 5707 17
* 17 382
* 5709 1
* 17 5674
= 5710 5711
* 148 1
* 112 59
= 5713 5714
all 5715
spec 86 5 2053
spec 5716 241 5717
spec 5712 17 5718
* 241 5
* 5720 17
* 382 17
* 5722 112
* 1 112
= 5723 5724
spec 5701 5 5702
refl 5721
law 5727
subst 5725 5720 5707 5726 5728
= 1 5723
* 5722 1
* 382 70
= 5731 5732
* 344 5
* 5734 1
* 344 59
= 5735 5736
all 5737
spec 86 241 2053
spec 5738 5 5739
spec 5733 17 5740
subst 5730 5721 5691 5741 5728
subst 5694 5721 5708 5729 5742
subst 5694 5708 5696 5719 5743
subst 5694 5696 5686 5706 5744
= 5687 5674
= 485 5724
spec 66 17 2053
spec 5747 5 5748
refl 5679
law 5750
subst 5746 69 5690 5749 5751
subst 5689 5691 5686 5745 5752
subst 5688 5679 5686 5753 5751
* 5690 241
* 5692 1
* 17 485
= 5756 5757
spec 5716 17 5717
spec 5758 241 5759
= 5683 5700
refl 2296
law 5762
subst 5761 69 5690 5749 5763
subst 5684 5755 5686 5760 5764
subst 5684 5686 5679 5754 5765
= 1 5683
= 2404 1478
imp 5768 89
all 5769
imp 5770 89
+ 1483 382
= 17 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5771 5777
imp 5778 89
imp 5779 89
imp 1475 5780
imp 5781 89
imp 5782 89
imp 259 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
= 4396 305
imp 2440 2303
imp 2509 2377
imp 5794 89
imp 5795 89
imp 2485 5796
imp 5797 89
imp 5798 89
imp 2449 5799
imp 5800 89
imp 5801 89
all 5802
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
imp 2447 5813
imp 5814 89
imp 5793 5815
imp 5816 89
imp 2602 2441
imp 2671 2515
imp 5819 89
imp 5820 89
imp 2647 5821
imp 5822 89
imp 5823 89
imp 2611 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 2609 5838
imp 5839 89
imp 5818 5840
imp 5841 89
+ 305 241
= 5843 334
= 1097 1159
imp 5845 89
all 5846
imp 5847 89
+ 1164 344
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 1155 5857
imp 5858 89
imp 5859 89
imp 259 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
* 485 382
= 5869 127
imp 2589 5870
imp 5791 5871
imp 5868 5872
imp 5844 5873
imp 5842 5874
imp 2789 2603
imp 2858 2677
imp 5877 89
imp 5878 89
imp 2834 5879
imp 5880 89
imp 5881 89
imp 2798 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 2796 5896
imp 5897 89
imp 5876 5898
imp 5899 89
+ 334 382
= 5901 260
= 2298 1122
imp 5903 89
all 5904
imp 5905 89
+ 1127 305
= 17 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5906 5912
imp 5913 89
imp 5914 89
imp 1118 5915
imp 5916 89
imp 5917 89
imp 259 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
= 2776 241
imp 2775 5927
imp 1184 5928
imp 5926 5929
imp 5902 5930
imp 5900 5931
all 5932
imp 2901 2790
imp 2969 2864
imp 5935 89
imp 5936 89
imp 2945 5937
imp 5938 89
imp 5939 89
imp 2909 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 2907 5954
imp 5955 89
imp 5934 5956
imp 5957 89
+ 260 344
= 5959 1035
imp 2262 1186
imp 2371 5961
imp 2347 5962
imp 5960 5963
imp 5958 5964
all 5965
all 5966
= 3002 1156
imp 5968 89
all 5969
imp 5970 89
= 334 0
imp 5971 5972
+ 1156 1
= 5974 1119
imp 5975 89
all 5976
imp 5977 89
+ 1111 112
= 5979 2312
= 343 2920
imp 5981 89
all 5982
imp 5983 89
+ 2925 127
= 17 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 89
imp 2917 5993
imp 5994 89
imp 5995 89
imp 259 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
* 59 1119
= 6005 17
imp 6006 89
imp 410 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
imp 6012 89
imp 3048 6013
imp 6014 89
imp 6015 89
imp 5980 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 5978 6030
imp 6031 89
imp 5973 6032
imp 6033 89
imp 410 2373
imp 2509 6035
imp 2485 6036
imp 2449 6037
imp 6034 6038
all 6039
all 6040
all 6041
+ 2320 1
= 6043 1119
imp 6044 89
all 6045
imp 6046 89
imp 6047 1102
+ 1119 1
= 6049 1148
imp 6050 89
all 6051
imp 6052 89
+ 2312 112
= 6054 2450
v n22
= 169 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 299
all 6061
all 6062
s 2910
* 6064 5
s 6065
= 304 6066
imp 6067 89
all 6068
imp 6069 89
* 1 6066
+ 6071 241
= 17 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6070 6077
imp 6078 89
imp 6079 89
imp 6063 6080
imp 6081 89
imp 6082 89
imp 259 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
= 343 3023
imp 6092 89
all 6093
imp 6094 89
+ 3028 127
= 17 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 6103 89
imp 3020 6104
imp 6105 89
imp 6106 89
imp 259 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 1190
imp 6116 89
imp 6117 89
imp 6091 6118
imp 6119 89
imp 6120 89
imp 6055 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6053 6135
imp 6136 89
imp 6048 6137
imp 6138 89
imp 2671 1443
imp 2647 6140
imp 2611 6141
imp 6139 6142
all 6143
all 6144
all 6145
all 6146
+ 2458 1
= 6148 382
imp 6149 89
all 6150
imp 6151 89
imp 6152 1102
= 1104 1111
imp 6154 89
all 6155
imp 6156 89
= 1109 2612
v n23
= 169 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 299
all 6164
all 6165
s 3013
* 6167 5
s 6168
= 304 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 241
= 17 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
imp 6182 89
imp 6166 6183
imp 6184 89
imp 6185 89
imp 259 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 1193
imp 6195 89
imp 6196 89
imp 6158 6197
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
imp 6157 6211
imp 6212 89
imp 6153 6213
imp 6214 89
= 1033 1148
imp 2834 1444
imp 6216 6217
imp 6215 6218
all 6219
all 6220
all 6221
all 6222
all 6223
spec 1453 305 2053
spec 6224 344 6225
spec 6147 241 6226
spec 6042 127 6227
spec 5967 112 6228
spec 5933 17 6229
spec 5875 5 6230
mp 5817 6231 2053
mp 5792 6232 2053
mp 5791 6233 2053
mp 1796 6234 2053
mp 372 6235 2053
subst 5767 2296 112 6236 5763
subst 5682 2296 5679 5766 6237
* 485 344
= 6239 127
imp 2589 6240
imp 5791 6241
imp 5868 6242
imp 5844 6243
imp 2701 6244
= 1185 241
imp 2775 6246
imp 1184 6247
imp 5926 6248
imp 5902 6249
imp 2888 6250
all 6251
imp 2901 5972
imp 2969 6010
imp 6254 89
imp 6255 89
imp 2945 6256
imp 6257 89
imp 6258 89
imp 2909 6259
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
imp 2907 6273
imp 6274 89
imp 6253 6275
imp 6276 89
imp 2262 2373
imp 2371 6278
imp 2347 6279
imp 5960 6280
imp 6277 6281
all 6282
all 6283
= 260 0
imp 5971 6285
* 59 1148
= 6287 17
imp 6288 89
imp 410 6289
imp 6290 89
imp 6291 89
imp 6004 6292
imp 6293 89
imp 6294 89
imp 3048 6295
imp 6296 89
imp 6297 89
imp 5980 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 5978 6312
imp 6313 89
imp 6286 6314
imp 6315 89
imp 410 2511
imp 2509 6317
imp 2485 6318
imp 2449 6319
imp 6316 6320
all 6321
all 6322
all 6323
spec 6147 382 6226
spec 6324 127 6325
spec 6284 112 6326
spec 6252 17 6327
spec 6245 5 6328
mp 2539 6329 2053
mp 5792 6330 2053
mp 5791 6331 2053
mp 1796 6332 2053
mp 372 6333 2053
subst 5681 112 5679 6238 6334
* 5 5709
= 1 5680
* 5690 382
spec 5758 382 5759
* 1 344
= 5680 6340
refl 5678
law 6342
subst 6341 69 5690 5749 6343
subst 5681 6338 6336 6339 6344
subst 6337 5678 6336 6345 6343
* 382 5690
* 344 5692
= 6348 1
* 5 5722
* 344 112
* 17 6351
= 6352 70
= 5673 6340
spec 66 382 2053
spec 6354 17 6355
refl 6350
law 6357
subst 6353 5722 5709 6356 6358
* 5 382
* 6360 17
* 17 344
* 6362 1
* 17 5673
= 6363 6364
spec 5716 382 5717
spec 6365 17 6366
* 382 5
* 6368 17
* 344 17
* 6370 112
= 6371 5724
spec 6354 5 6355
refl 6369
law 6374
subst 6372 6368 6360 6373 6375
= 1 6371
* 6370 1
* 344 70
= 6378 6379
* 305 5
* 6381 1
* 305 59
= 6382 6383
all 6384
spec 86 382 2053
spec 6385 5 6386
spec 6380 17 6387
subst 6377 6369 6347 6388 6375
subst 6349 6369 6361 6376 6389
subst 6349 6361 6350 6367 6390
subst 6349 6350 6336 6359 6391
= 5676 5673
* 382 69
refl 6394
law 6395
subst 6393 69 5690 5749 6396
subst 5677 6347 6336 6392 6397
subst 5677 6336 5678 6346 6398
subst 5677 5678 5679 6335 6399
subst 5675 69 193 2053 6400
mp 5660 5672 6401
mp 5657 2053 6402
intro 6403
gen 6404
mp 5627 5656 6405
intro 6406
dne 6407
mp 5624 2053 6408
intro 6409
gen 6410
mp 2218 2219 6411
intro 6412
dne 6413
mp 5623 2053 6414
intro 6415
gen 6416
mp 5621 5622 6417
intro 6418
dne 6419
mp 4210 2053 6420
intro 6421
gen 6422
mp 5621 5622 6423
intro 6424
dne 6425
mp 37 2053 6426
intro 6427
gen 6428
mp 1769 4235 6429
intro 6430
dne 6431
mp 104 2053 6432
intro 6433
spec 5209 1 5210
mp 1765 6435 2053
mp 1869 6436 2053
subst 2140 1 0 6437 2145
subst 4965 0 1 6438 5213
mp 104 2053 6439
intro 6440
mp 4209 6434 6441
intro 6442
dne 6443
intro 6444
intro 6445
gen 6446
gen 6447
gen 6448
gen 6449
mp 1875 5619 6450
intro 6451
mp 1732 2053 2053
intro 6453
intro 6454
mp 1755 2053 6455
intro 6456
dne 6457
mp 1731 6458 2053
intro 6459
intro 6460
gen 6461
gen 6462
gen 6463
mp 1761 6452 6464
intro 6465
imp 1368 476
all 6467
imp 1726 6468
all 6469
imp 1341 476
all 6471
ind 1726
spec 1343 1 2053
mp 1341 6474 2053
subst 2140 1 51 6475 2145
spec 467 0 2053
subst 476 51 1 6476 6477
intro 6478
gen 6479
mp 6472 6473 6480
= 169 345
imp 6482 89
all 6483
imp 6484 89
imp 6485 299
all 6486
all 6487
* 1643 5
s 6489
= 381 6490
imp 6491 89
all 6492
imp 6493 89
* 1 6490
+ 6495 112
= 17 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6494 6501
imp 6502 89
imp 6503 89
imp 6488 6504
imp 6505 89
imp 6506 89
imp 259 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
= 5 534
imp 6516 89
imp 410 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6515 6522
spec 1412 5 2053
spec 6523 1 6524
mp 1368 6525 2053
subst 4855 5 1403 2053 5117
= 463 380
imp 6528 89
all 6529
imp 6530 89
= 463 342
imp 6532 89
all 6533
imp 6534 89
= 463 786
imp 6536 89
all 6537
imp 6538 89
imp 476 6539
imp 6535 6540
spec 483 168 2053
spec 6541 1 6542
spec 467 17 2053
mp 6531 6543 6544
imp 410 476
spec 6546 1 2053
mp 1402 6547 2053
mp 476 6545 6548
subst 476 1403 5 6527 6549
intro 6550
mp 1404 2053 2053
intro 6552
intro 6553
mp 1406 2053 6554
intro 6555
dne 6556
mp 1404 6551 6557
intro 6558
mp 1402 2053 2053
intro 6560
intro 6561
mp 1406 2053 6562
intro 6563
dne 6564
mp 1402 6559 6565
intro 6566
mp 1407 6567 2053
mp 472 2053 6568
intro 6569
gen 6570
mp 1409 6526 6571
intro 6572
dne 6573
intro 6574
gen 6575
intro 6576
gen 6577
mp 6470 6481 6578
mp 1727 6466 6579
intro 6580
imp 4388 3581
imp 3834 3594
imp 6583 89
imp 6584 89
imp 3523 6585
imp 6586 89
imp 6587 89
imp 4395 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 4394 6602
imp 6603 89
imp 6582 6604
imp 6605 89
+ 112 17
= 6607 0
imp 4519 6608
+ 344 382
* 59 6610
= 6611 17
imp 6612 89
imp 410 6613
imp 6614 89
imp 6615 89
imp 4491 6616
imp 6617 89
imp 6618 89
imp 3905 6619
imp 6620 89
imp 6621 89
imp 4525 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 4524 6636
imp 6637 89
imp 6609 6638
imp 6639 89
imp 4643 3257
+ 305 344
* 59 6642
= 6643 17
imp 6644 89
imp 410 6645
imp 6646 89
imp 6647 89
imp 4615 6648
imp 6649 89
imp 6650 89
imp 4041 6651
imp 6652 89
imp 6653 89
imp 4649 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 4648 6668
imp 6669 89
imp 6641 6670
imp 6671 89
* 303 1
* 384 6673
* 6674 240
* 345 17
= 6675 6676
* 306 112
s 6678
+ 6679 1
= 6680 4115
imp 6681 89
all 6682
imp 6683 89
+ 4120 6678
= 17 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
imp 6692 89
imp 4113 6693
imp 6694 89
imp 6695 89
imp 259 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
* 1043 127
s 6705
+ 6706 1
= 6707 1923
imp 6708 89
all 6709
imp 6710 89
+ 1928 6705
= 17 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6711 6717
imp 6718 89
imp 6719 89
imp 1920 6720
imp 6721 89
imp 6722 89
imp 259 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
* 1511 241
s 6732
+ 6733 1
= 6734 1589
imp 6735 89
all 6736
imp 6737 89
+ 1594 6732
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 89
imp 1586 6747
imp 6748 89
imp 6749 89
imp 259 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
+ 383 303
= 6759 345
+ 345 383
= 6761 306
* 1476 382
s 6763
+ 6764 1
= 6765 1660
imp 6766 89
all 6767
imp 6768 89
+ 1665 6763
= 17 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6769 6775
imp 6776 89
imp 6777 89
imp 1657 6778
imp 6779 89
imp 6780 89
imp 259 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
= 381 1923
imp 6790 89
all 6791
imp 6792 89
+ 1928 112
= 17 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 89
imp 1920 6802
imp 6803 89
imp 6804 89
imp 259 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
* 6676 1
* 6814 1686
= 6815 6678
= 4742 306
imp 6817 89
all 6818
imp 6819 89
= 1686 0
imp 6820 6821
= 2298 1043
imp 6823 89
all 6824
imp 6825 89
+ 1476 112
= 6827 1157
= 343 4016
imp 6829 89
all 6830
imp 6831 89
+ 4021 127
= 17 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6832 6838
imp 6839 89
imp 6840 89
imp 4013 6841
imp 6842 89
imp 6843 89
imp 259 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
+ 334 305
* 59 6853
= 6854 17
imp 6855 89
imp 410 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
imp 6861 89
imp 4787 6862
imp 6863 89
imp 6864 89
imp 6828 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6826 6879
imp 6880 89
imp 6822 6881
imp 6882 89
imp 6816 6883
imp 6813 6884
imp 6758 6885
imp 6789 6886
imp 6762 6887
+ 306 345
= 6889 1043
* 1157 344
s 6891
+ 6892 1
= 6893 3498
imp 6894 89
all 6895
imp 6896 89
+ 3503 6891
= 17 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6897 6903
imp 6904 89
imp 6905 89
imp 3495 6906
imp 6907 89
imp 6908 89
imp 259 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
= 381 1589
imp 6918 89
all 6919
imp 6920 89
+ 1594 112
= 17 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6921 6927
imp 6928 89
imp 6929 89
imp 1586 6930
imp 6931 89
imp 6932 89
imp 259 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
= 3589 6705
+ 1587 1
= 6943 1043
imp 6944 89
all 6945
imp 6946 89
= 3588 0
imp 6947 6948
= 2436 1511
imp 6950 89
all 6951
imp 6952 89
+ 1157 112
= 6954 1120
= 169 2918
imp 6956 89
all 6957
imp 6958 89
imp 6959 299
all 6960
all 6961
s 2620
* 6963 5
s 6964
= 304 6965
imp 6966 89
all 6967
imp 6968 89
* 1 6965
+ 6970 241
= 17 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6969 6976
imp 6977 89
imp 6978 89
imp 6962 6979
imp 6980 89
imp 6981 89
imp 259 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
= 343 4762
imp 6991 89
all 6992
imp 6993 89
+ 4767 127
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 89
imp 4759 7003
imp 7004 89
imp 7005 89
imp 259 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
+ 260 334
* 59 7015
= 7016 17
imp 7017 89
imp 410 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
imp 7023 89
imp 6990 7024
imp 7025 89
imp 7026 89
imp 6955 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 6953 7041
imp 7042 89
imp 6949 7043
imp 7044 89
imp 6942 7045
imp 6941 7046
imp 3834 7047
imp 6917 7048
imp 6890 7049
all 7050
+ 1043 306
= 7052 1511
= 381 1660
imp 7054 89
all 7055
imp 7056 89
+ 1665 112
= 17 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7057 7063
imp 7064 89
imp 7065 89
imp 1657 7066
imp 7067 89
imp 7068 89
imp 259 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
+ 1658 1
= 7078 1511
imp 7079 89
all 7080
imp 7081 89
= 6610 0
imp 7082 7083
= 2598 1476
imp 7085 89
all 7086
imp 7087 89
+ 1120 112
= 7089 2320
= 169 3021
imp 7091 89
all 7092
imp 7093 89
imp 7094 299
all 7095
all 7096
s 2807
* 7098 5
s 7099
= 304 7100
imp 7101 89
all 7102
imp 7103 89
* 1 7100
+ 7105 241
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7104 7111
imp 7112 89
imp 7113 89
imp 7097 7114
imp 7115 89
imp 7116 89
imp 259 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
= 343 6965
imp 7126 89
all 7127
imp 7128 89
+ 6970 127
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 7137 89
imp 6962 7138
imp 7139 89
imp 7140 89
imp 259 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
+ 1035 260
* 59 7150
= 7151 17
imp 7152 89
imp 410 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
imp 7158 89
imp 7125 7159
imp 7160 89
imp 7161 89
imp 7090 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7088 7176
imp 7177 89
imp 7084 7178
imp 7179 89
imp 6612 7180
imp 7077 7181
imp 4491 7182
imp 3905 7183
imp 7053 7184
all 7185
all 7186
+ 3496 1
= 7188 1476
imp 7189 89
all 7190
imp 7191 89
= 6642 0
imp 7192 7193
= 2785 1157
imp 7195 89
all 7196
imp 7197 89
+ 2320 112
= 7199 2458
= 169 6064
imp 7201 89
all 7202
imp 7203 89
imp 7204 299
all 7205
all 7206
s 2918
* 7208 5
s 7209
= 304 7210
imp 7211 89
all 7212
imp 7213 89
* 1 7210
+ 7215 241
= 17 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
imp 7223 89
imp 7207 7224
imp 7225 89
imp 7226 89
imp 259 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
= 343 7100
imp 7236 89
all 7237
imp 7238 89
+ 7105 127
= 17 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
imp 7247 89
imp 7097 7248
imp 7249 89
imp 7250 89
imp 259 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
+ 1156 1035
* 59 7260
= 7261 17
imp 7262 89
imp 410 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
imp 7268 89
imp 7235 7269
imp 7270 89
imp 7271 89
imp 7200 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7198 7286
imp 7287 89
imp 7194 7288
imp 7289 89
imp 6644 7290
imp 410 7291
imp 4615 7292
imp 4041 7293
imp 4649 7294
all 7295
all 7296
all 7297
+ 3878 1
= 7299 1157
imp 7300 89
all 7301
imp 7302 89
imp 7303 1102
= 2897 1120
imp 7305 89
all 7306
imp 7307 89
+ 2458 112
= 7309 2620
= 169 6167
imp 7311 89
all 7312
imp 7313 89
imp 7314 299
all 7315
all 7316
s 3021
* 7318 5
s 7319
= 304 7320
imp 7321 89
all 7322
imp 7323 89
* 1 7320
+ 7325 241
= 17 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
imp 7333 89
imp 7317 7334
imp 7335 89
imp 7336 89
imp 259 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
= 343 7210
imp 7346 89
all 7347
imp 7348 89
+ 7215 127
= 17 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7349 7355
imp 7356 89
imp 7357 89
imp 7207 7358
imp 7359 89
imp 7360 89
imp 259 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 1190
imp 7370 89
imp 7371 89
imp 7345 7372
imp 7373 89
imp 7374 89
imp 7310 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7308 7389
imp 7390 89
imp 7304 7391
imp 7392 89
imp 1096 7393
imp 410 7394
imp 6852 7395
imp 4787 7396
imp 6828 7397
all 7398
all 7399
all 7400
all 7401
= 1033 1120
+ 4014 1
= 7404 382
imp 7405 89
all 7406
imp 7407 89
imp 7408 1102
= 1104 2320
imp 7410 89
all 7411
imp 7412 89
= 1109 2807
s 6056
= 169 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 299
all 7420
all 7421
s 6064
* 7423 5
s 7424
= 304 7425
imp 7426 89
all 7427
imp 7428 89
* 1 7425
+ 7430 241
= 17 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7429 7436
imp 7437 89
imp 7438 89
imp 7422 7439
imp 7440 89
imp 7441 89
imp 259 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 1193
imp 7451 89
imp 7452 89
imp 7414 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7413 7467
imp 7468 89
imp 7409 7469
imp 7470 89
imp 1096 7471
imp 410 7472
imp 1094 7473
imp 6990 7474
imp 7403 7475
all 7476
all 7477
all 7478
all 7479
all 7480
spec 1225 345 2053
spec 7481 383 7482
spec 7402 240 7483
spec 7298 303 7484
spec 7187 6676 7485
spec 7051 384 7486
spec 6888 6673 7487
= 6761 1
+ 383 241
s 7490
+ 345 382
s 7492
= 7493 193
refl 7491
law 7495
subst 7494 7490 344 2053 7496
+ 241 382
+ 51 7498
+ 51 7499
= 1 7493
= 7493 1
+ 7499 51
+ 382 344
+ 51 7504
+ 7505 51
= 7506 1
+ 7498 51
+ 51 7508
+ 7504 51
+ 51 7510
= 7511 463
= 7510 1
+ 51 382
+ 241 7514
+ 382 463
+ 51 1104
= 7516 7517
+ 344 8
+ 5 2305
= 7519 7520
all 7521
spec 34 241 2053
spec 7522 51 7523
spec 7518 382 7524
+ 382 51
+ 241 7526
+ 344 51
+ 382 7528
= 7529 1104
+ 1 344
= 2305 7531
spec 15 382 2053
spec 7532 51 7533
refl 7527
law 7535
subst 7530 7526 7514 7534 7536
+ 7504 1
+ 382 2305
= 7538 7539
+ 344 5
+ 7541 1
= 7542 7519
all 7543
spec 23 241 2053
spec 7544 382 7545
spec 7540 51 7546
subst 7513 7527 7515 7537 7547
subst 7513 7515 7499 7525 7548
refl 7509
law 7550
subst 7512 7508 7499 7549 7551
+ 7505 1
+ 51 7538
= 7553 7554
+ 51 5
+ 7556 1
+ 51 8
= 7557 7558
all 7559
spec 23 51 2053
spec 7560 7498 7561
spec 7555 51 7562
subst 7507 7509 7500 7552 7563
s 7499
= 1 7506
+ 7499 0
s 7567
+ 7505 0
s 7569
= 7570 193
add0 7499
law 7572
refl 7568
law 7574
subst 7571 7567 7499 7573 7575
addS 7499 0
law 7577
subst 7507 7568 7565 7576 7578
refl 7503
law 7580
subst 7566 7503 7565 7579 7581
= 7492 1
+ 7514 241
+ 51 344
+ 7585 382
= 7586 1
+ 51 3588
+ 51 6610
= 7589 463
spec 7532 241 7533
refl 7588
law 7592
subst 7590 3588 7498 7591 7593
+ 7585 1
+ 51 2305
= 7595 7596
spec 7560 382 7561
spec 7597 241 7598
subst 7587 7588 7499 7594 7599
+ 1 382
= 7492 7601
= 345 1
= 1 7528
= 7528 1
+ 382 0
s 7606
+ 344 0
s 7608
= 7609 193
add0 382
law 7611
refl 7607
law 7613
subst 7610 7606 382 7612 7614
addS 382 0
law 7616
subst 7605 7607 383 7615 7617
refl 7526
law 7619
subst 7604 7526 383 7618 7620
subst 7603 7526 7514 7534 7621
refl 7490
law 7623
subst 7602 383 7514 7622 7624
subst 7583 7584 7499 7600 7625
subst 7494 7490 7499 7626 7496
subst 7502 7565 7503 7582 7627
subst 7502 7503 7500 7564 7628
subst 7501 7491 7500 7629 7496
+ 51 241
+ 7514 7631
+ 7585 7514
= 7633 1
+ 382 7631
+ 51 7635
+ 344 7514
+ 51 7637
= 7638 463
= 7637 1
+ 344 463
= 7641 7596
+ 305 8
+ 5 2443
= 7643 7644
all 7645
spec 34 382 2053
spec 7646 51 7647
spec 7642 241 7648
subst 7640 7588 7499 7594 7649
refl 7636
law 7651
subst 7639 7635 7499 7650 7652
spec 7597 7631 7598
subst 7634 7636 7500 7653 7654
+ 7514 303
+ 7585 383
= 7657 7595
= 383 1
+ 241 51
= 1104 7601
spec 15 241 2053
spec 7661 51 7662
= 1 7526
= 7526 1
+ 241 0
s 7666
= 7607 193
add0 241
law 7669
refl 7667
law 7671
subst 7668 7666 241 7670 7672
addS 241 0
law 7674
subst 7665 7667 303 7673 7675
refl 7660
law 7677
subst 7664 7660 303 7676 7678
subst 7659 7660 7631 7663 7679
refl 7656
law 7681
subst 7658 303 7631 7680 7682
+ 1 383
= 6761 7684
refl 6759
law 7686
subst 7685 383 7514 7622 7687
subst 7489 7656 7632 7683 7688
subst 7489 7632 7500 7655 7689
subst 7489 7500 7491 7630 7690
subst 7489 7491 345 7497 7691
mp 6760 7488 7692
= 381 1478
imp 7694 89
all 7695
imp 7696 89
+ 1483 112
= 17 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7697 7703
imp 7704 89
imp 7705 89
imp 1475 7706
imp 7707 89
imp 7708 89
imp 259 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
* 1476 112
s 7718
+ 7719 1
= 7720 1660
imp 7721 89
all 7722
imp 7723 89
+ 1665 7718
= 17 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7724 7730
imp 7731 89
imp 7732 89
imp 1657 7733
imp 7734 89
imp 7735 89
imp 259 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7717 7744
spec 1027 344 2053
spec 7745 17 7746
mp 1796 7747 2053
mp 6758 7693 7748
* 1511 112
s 7750
+ 7751 1
= 7752 1589
imp 7753 89
all 7754
imp 7755 89
+ 1594 7750
= 17 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
imp 7764 89
imp 1586 7765
imp 7766 89
imp 7767 89
imp 259 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 2262 7776
spec 1027 382 2053
spec 7777 5 7778
mp 1820 7779 2053
mp 6731 7749 7780
* 1043 112
s 7782
+ 7783 1
= 7784 1923
imp 7785 89
all 7786
imp 7787 89
+ 1928 7782
= 17 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7788 7794
imp 7795 89
imp 7796 89
imp 1920 7797
imp 7798 89
imp 7799 89
imp 259 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 2775 7808
spec 1027 241 2053
spec 7809 1 7810
mp 2589 7811 2053
mp 6704 7781 7812
* 6676 384
* 7814 1686
= 7815 1
* 5 6673
* 7817 127
* 383 7818
* 384 1
* 7820 112
* 303 7821
+ 7819 7822
* 17 384
* 7824 241
* 345 7825
* 6676 5
* 7827 127
* 383 7828
+ 7826 7829
= 7830 1
* 383 17
* 303 17
+ 7832 7833
* 345 112
* 383 112
+ 7835 7836
* 193 112
= 7837 7838
= 1 305
= 1 7492
subst 7841 7490 344 2053 7624
refl 344
law 7843
subst 7840 344 7490 7842 7844
= 7837 1
+ 5685 5709
+ 17 7847
+ 17 7848
* 7491 17
* 7493 112
= 1 7851
= 7851 1
* 7500 17
+ 51 7505
* 7855 112
= 7856 1
* 51 17
* 7499 17
+ 7858 7859
* 51 112
* 7505 112
+ 7861 7862
= 7863 1
+ 17 7859
+ 112 7862
= 7866 113
= 7862 1
* 7498 17
+ 7858 7869
* 7504 112
+ 7861 7871
= 7872 1
+ 17 7869
+ 112 7871
= 7875 113
= 7871 1
+ 5695 5722
+ 5697 6351
= 7879 1
+ 5685 5722
* 112 382
+ 7882 6351
+ 7882 1
= 7883 7884
refl 7881
law 7886
subst 7885 5722 5709 6356 7887
+ 1 6351
= 7879 7889
refl 7878
law 7891
subst 7890 5695 5685 5703 7892
subst 7880 7881 7847 7888 7893
* 7504 1
+ 5674 5673
= 7895 7896
* 7541 1
+ 5673 59
= 7898 7899
all 7900
spec 80 241 2053
spec 7901 382 7902
spec 7897 17 7903
subst 7877 7878 7847 7894 7904
refl 7874
law 7906
subst 7876 7869 7847 7905 7907
+ 1 7871
= 7872 7909
spec 56 17 2053
refl 7870
law 7912
subst 7910 7858 17 7911 7913
subst 7873 7874 7848 7908 7914
* 7505 1
+ 55 7895
= 7916 7917
* 7556 1
+ 55 59
= 7919 7920
all 7921
spec 80 51 2053
spec 7922 7498 7923
spec 7918 17 7924
subst 7868 7870 7848 7915 7925
refl 7865
law 7927
subst 7867 7859 7848 7926 7928
+ 1 7862
= 7863 7930
refl 7860
law 7932
subst 7931 7858 17 7911 7933
subst 7864 7865 7849 7929 7934
* 7855 1
+ 55 7916
= 7936 7937
spec 7922 7499 7923
spec 7938 17 7939
subst 7857 7860 7849 7935 7940
= 7851 5724
refl 7850
law 7943
subst 7942 7491 7500 7629 7944
subst 7853 7854 7849 7941 7945
subst 7852 7850 7849 7946 7944
+ 17 5709
+ 17 5685
+ 7948 7949
* 112 344
+ 112 7951
+ 112 7882
+ 7952 7953
= 7954 1
+ 5709 7949
+ 17 7956
+ 7951 7953
+ 112 7958
= 7959 113
= 7958 1
+ 5709 5685
+ 17 7962
+ 7951 7882
+ 112 7964
= 7965 113
+ 7951 1
+ 1 7951
= 7967 7968
spec 15 5709 2053
spec 7969 5685 7970
refl 7963
law 7972
subst 7966 7962 7847 7971 7973
+ 7951 113
+ 112 7967
= 7975 7976
* 127 305
+ 7978 8
+ 7978 1
+ 5 7980
= 7979 7981
all 7982
spec 34 5709 2053
spec 7983 17 7984
spec 7977 5685 7985
subst 7961 7963 7848 7974 7986
refl 7957
law 7988
subst 7960 7956 7848 7987 7989
+ 7952 1
= 7991 7976
+ 127 5
+ 7993 1
+ 127 8
= 7994 7995
all 7996
spec 23 17 2053
spec 7997 5709 7998
spec 7992 7949 7999
subst 7955 7957 7849 7990 8000
+ 7948 7833
+ 7952 7836
= 8003 7991
= 7836 1
* 7631 17
* 7514 112
= 8007 1
+ 7858 5695
+ 7861 5697
= 8010 1
+ 17 5695
+ 112 5697
= 8013 113
refl 8012
law 8015
subst 8014 5695 5685 5703 8016
+ 1 5697
= 8010 8018
refl 8009
law 8020
subst 8019 7858 17 7911 8021
subst 8011 8012 7949 8017 8022
* 7514 1
+ 55 5674
= 8024 8025
spec 7922 241 7923
spec 8026 17 8027
subst 8008 8009 7949 8023 8028
= 7836 5724
refl 7833
law 8031
subst 8030 303 7631 7680 8032
subst 8005 8006 7949 8029 8033
refl 8002
law 8035
subst 8004 7833 7949 8034 8036
+ 1 7836
= 7837 8038
= 7835 1
* 7514 17
* 7585 112
= 8042 1
+ 7858 5722
+ 7861 6351
= 8045 1
+ 17 5722
+ 112 6351
= 8048 113
refl 8047
law 8050
subst 8049 5722 5709 6356 8051
= 8045 7889
refl 8044
law 8054
subst 8053 7858 17 7911 8055
subst 8046 8047 7948 8052 8056
* 7585 1
+ 55 5673
= 8058 8059
spec 7922 382 7923
spec 8060 17 8061
subst 8043 8044 7948 8057 8062
= 7835 5724
refl 7832
law 8065
subst 8064 383 7514 7622 8066
subst 8040 8041 7948 8063 8067
refl 7834
law 8069
subst 8039 7832 7948 8068 8070
subst 7846 8002 7950 8037 8071
subst 7846 7950 7849 8001 8072
subst 7846 7849 7850 7947 8073
subst 7839 7490 344 7845 8074
* 345 1
+ 8076 7829
= 8077 7837
= 1 7825
+ 382 303
= 8080 344
imp 2302 1102
imp 2347 5516
imp 8083 89
imp 8084 89
imp 2311 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 2309 8099
imp 8100 89
imp 8082 8101
imp 8102 89
+ 344 383
= 8104 305
imp 6813 2430
imp 1796 8106
imp 5791 8107
imp 8105 8108
imp 5817 8109
+ 305 345
= 8111 334
imp 6941 2591
imp 2751 8113
imp 5868 8114
imp 8112 8115
imp 5842 8116
all 8117
+ 334 306
= 8119 260
imp 7077 2777
imp 1184 8121
imp 1147 8122
imp 8120 8123
imp 5900 8124
all 8125
all 8126
imp 2371 2889
imp 2347 8128
imp 2311 8129
imp 5958 8130
all 8131
all 8132
all 8133
imp 5971 1102
imp 6004 1190
imp 8136 89
imp 8137 89
imp 3048 8138
imp 8139 89
imp 8140 89
imp 5980 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 5978 8155
imp 8156 89
imp 8135 8157
imp 8158 89
imp 2509 1443
imp 2485 8160
imp 2449 8161
imp 8159 8162
all 8163
all 8164
all 8165
all 8166
= 6043 382
imp 8168 89
all 8169
imp 8170 89
imp 8171 1102
= 1104 1148
imp 8173 89
all 8174
imp 8175 89
= 1109 2450
imp 6091 1193
imp 8178 89
imp 8179 89
imp 8177 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8176 8194
imp 8195 89
imp 8172 8196
imp 8197 89
= 1033 1119
imp 2647 1444
imp 8199 8200
imp 8198 8201
all 8202
all 8203
all 8204
all 8205
all 8206
spec 1453 344 2053
spec 8207 382 8208
spec 8167 127 8209
spec 8134 303 8210
spec 8127 17 8211
spec 8118 5 8212
spec 8110 6673 8213
mp 8103 8214 2053
= 8104 1
subst 7841 7490 7499 7626 7624
= 8104 2305
refl 8080
law 8219
subst 8218 303 7631 7680 8220
subst 8216 7635 7499 7650 8221
subst 8216 7499 7490 8217 8222
subst 8216 7490 344 2053 8223
mp 8081 8215 8224
mp 1796 8225 2053
mp 1820 8226 2053
mp 6704 8227 7812
refl 7818
law 8229
subst 8079 7818 17 8228 8230
* 383 1
+ 7835 8232
= 8233 7837
= 1 7828
= 7490 344
imp 4584 4319
imp 4615 4329
imp 8238 89
imp 8239 89
imp 2347 8240
imp 8241 89
imp 8242 89
imp 4591 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 4589 8257
imp 8258 89
imp 8237 8259
imp 8260 89
= 2436 306
imp 8262 89
all 8263
imp 8264 89
imp 8265 1102
= 2298 334
imp 8267 89
all 8268
imp 8269 89
= 6827 1156
imp 6852 1190
imp 8272 89
imp 8273 89
imp 2485 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8270 8291
imp 8292 89
imp 8266 8293
imp 8294 89
= 7492 305
* 6814 127
= 8297 112
imp 2775 8298
imp 6758 8299
imp 5791 8300
imp 8296 8301
imp 8295 8302
= 2598 1043
imp 8304 89
all 8305
imp 8306 89
imp 8307 2303
= 2436 260
imp 8309 89
all 8310
imp 8311 89
= 6954 1119
imp 7014 2377
imp 8314 89
imp 8315 89
imp 2647 8316
imp 8317 89
imp 8318 89
imp 8313 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8312 8333
imp 8334 89
imp 8308 8335
imp 8336 89
+ 306 344
= 8338 334
= 1539 127
imp 2262 8340
imp 3834 8341
imp 5868 8342
imp 8339 8343
imp 8337 8344
all 8345
= 2785 1511
imp 8347 89
all 8348
imp 8349 89
imp 8350 2441
= 2598 1035
imp 8352 89
all 8353
imp 8354 89
= 7089 1148
imp 7149 2515
imp 8357 89
imp 8358 89
imp 2834 8359
imp 8360 89
imp 8361 89
imp 8356 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8355 8376
imp 8377 89
imp 8351 8378
imp 8379 89
+ 1043 305
= 8381 260
imp 7717 3664
imp 4491 8383
imp 1147 8384
imp 8382 8385
imp 8380 8386
all 8387
all 8388
= 2897 1476
imp 8390 89
all 8391
imp 8392 89
imp 8393 2603
= 2785 1156
imp 8395 89
all 8396
imp 8397 89
= 7199 1111
imp 7259 2677
imp 8400 89
imp 8401 89
imp 2945 8402
imp 8403 89
imp 8404 89
imp 8399 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8398 8419
imp 8420 89
imp 8394 8421
imp 8422 89
imp 410 2777
imp 4615 8424
imp 2347 8425
imp 4591 8426
imp 8423 8427
all 8428
all 8429
all 8430
= 3002 1157
imp 8432 89
all 8433
imp 8434 89
imp 8435 1102
= 2897 1119
imp 8437 89
all 8438
imp 8439 89
= 7309 2312
imp 3048 7372
imp 8442 89
imp 8443 89
imp 8441 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8440 8458
imp 8459 89
imp 8436 8460
imp 8461 89
imp 6852 1443
imp 2485 8463
imp 8271 8464
imp 8462 8465
all 8466
all 8467
all 8468
all 8469
spec 8207 383 8208
spec 8470 112 8471
spec 8431 241 8472
spec 8389 17 8473
spec 8346 384 8474
spec 8303 1 8475
mp 8261 8476 2053
mp 8236 8477 2053
mp 1796 8478 2053
mp 6731 8479 7780
mp 2589 8480 2053
refl 7821
law 8482
subst 8235 7821 17 8481 8483
subst 8234 17 7821 8484 8070
subst 8078 17 7818 8231 8485
subst 7831 7834 6676 8075 8486
* 5 112
* 1 8488
* 112 241
* 5 8490
* 1 8491
* 241 382
* 112 8493
* 5 8494
* 1 8495
* 5 7882
* 1 8497
* 5 127
* 1 8499
* 127 241
* 5 8501
* 1 8502
* 127 8493
* 5 8504
* 1 8505
* 127 382
* 5 8507
* 1 8508
+ 8506 8509
+ 8503 8510
+ 8500 8511
+ 8498 8512
+ 8496 8513
+ 8492 8514
+ 8489 8515
= 1 7830
+ 8496 8498
+ 8492 8518
+ 8489 8519
+ 8512 8520
* 17 8493
* 5 8522
* 382 344
* 241 8524
* 17 8525
* 5 8526
* 241 344
* 17 8528
* 5 8529
+ 8527 8530
+ 8523 8531
+ 5686 8532
* 17 127
* 5 8534
* 17 8507
* 5 8536
* 127 8524
* 17 8538
* 5 8539
* 127 344
* 17 8541
* 5 8542
+ 8540 8543
+ 8537 8544
+ 8535 8545
+ 8533 8546
= 8547 1
+ 8498 8511
+ 8496 8549
+ 8492 8550
+ 8489 8551
+ 8500 8552
+ 8543 8532
+ 8540 8554
+ 8537 8555
+ 8535 8556
+ 5686 8557
= 8558 1
+ 8500 8551
+ 8489 8560
+ 5686 8556
+ 8535 8562
+ 8535 1
= 8563 8564
= 8562 1
+ 8500 8550
+ 8492 8567
+ 5686 8555
+ 8537 8569
+ 8537 1
= 8570 8571
= 8569 1
+ 8500 8549
+ 8496 8574
+ 5686 8554
+ 8540 8576
+ 8540 1
= 8577 8578
+ 8543 1
+ 5686 8580
+ 5686 1
+ 8543 8582
= 8581 8583
* 17 7882
+ 8585 8
+ 8585 1
+ 5 8587
= 8586 8588
all 8589
spec 34 8500 2053
spec 8590 8498 8591
spec 8584 8511 8592
refl 8575
law 8594
subst 8579 8574 8513 8593 8595
+ 5686 8578
+ 8540 8582
= 8597 8598
spec 8590 8496 8591
spec 8599 8549 8600
subst 8573 8575 8514 8596 8601
refl 8568
law 8603
subst 8572 8567 8514 8602 8604
+ 5686 8571
+ 8537 8582
= 8606 8607
spec 8590 8492 8591
spec 8608 8550 8609
subst 8566 8568 8515 8605 8610
refl 8561
law 8612
subst 8565 8560 8515 8611 8613
+ 5686 8564
+ 8535 8582
= 8615 8616
spec 8590 8489 8591
spec 8617 8551 8618
subst 8559 8561 8516 8614 8619
+ 8511 8520
+ 8500 8621
+ 8532 8546
+ 5686 8623
= 8624 8582
= 8623 1
+ 8498 8510
+ 8496 8627
+ 8492 8628
+ 8489 8629
+ 8503 8630
+ 8543 8531
+ 8540 8632
+ 8537 8633
+ 8535 8634
+ 8523 8635
= 8636 1
+ 8503 8629
+ 8489 8638
+ 8523 8634
+ 8535 8640
= 8641 8564
= 8640 1
+ 8503 8628
+ 8492 8644
+ 8523 8633
+ 8537 8646
= 8647 8571
= 8646 1
+ 8503 8627
+ 8496 8650
+ 8523 8632
+ 8540 8652
= 8653 8578
+ 8523 8580
+ 8523 1
+ 8543 8656
= 8655 8657
* 112 8524
* 17 8659
+ 8660 8
+ 8660 1
+ 5 8662
= 8661 8663
all 8664
spec 34 8503 2053
spec 8665 8498 8666
spec 8658 8510 8667
refl 8651
law 8669
subst 8654 8650 8549 8668 8670
+ 8523 8578
+ 8540 8656
= 8672 8673
spec 8665 8496 8666
spec 8674 8627 8675
subst 8649 8651 8550 8671 8676
refl 8645
law 8678
subst 8648 8644 8550 8677 8679
+ 8523 8571
+ 8537 8656
= 8681 8682
spec 8665 8492 8666
spec 8683 8628 8684
subst 8643 8645 8551 8680 8685
refl 8639
law 8687
subst 8642 8638 8551 8686 8688
+ 8523 8564
+ 8535 8656
= 8690 8691
spec 8665 8489 8666
spec 8692 8629 8693
subst 8637 8639 8552 8689 8694
+ 8510 8520
+ 8503 8696
+ 8531 8546
+ 8523 8698
= 8699 8656
= 8698 1
+ 8498 8509
+ 8496 8702
+ 8492 8703
+ 8489 8704
+ 8506 8705
+ 8543 8530
+ 8540 8707
+ 8537 8708
+ 8535 8709
+ 8527 8710
= 8711 1
+ 8506 8704
+ 8489 8713
+ 8527 8709
+ 8535 8715
= 8716 8564
= 8715 1
+ 8506 8703
+ 8492 8719
+ 8527 8708
+ 8537 8721
= 8722 8571
= 8721 1
+ 8506 8702
+ 8496 8725
+ 8527 8707
+ 8540 8727
= 8728 8578
+ 8527 8580
+ 8527 1
+ 8543 8731
= 8730 8732
* 344 305
* 382 8734
* 112 8735
* 17 8736
+ 8737 8
+ 8737 1
+ 5 8739
= 8738 8740
all 8741
spec 34 8506 2053
spec 8742 8498 8743
spec 8733 8509 8744
refl 8726
law 8746
subst 8729 8725 8627 8745 8747
+ 8527 8578
+ 8540 8731
= 8749 8750
spec 8742 8496 8743
spec 8751 8702 8752
subst 8724 8726 8628 8748 8753
refl 8720
law 8755
subst 8723 8719 8628 8754 8756
+ 8527 8571
+ 8537 8731
= 8758 8759
spec 8742 8492 8743
spec 8760 8703 8761
subst 8718 8720 8629 8757 8762
refl 8714
law 8764
subst 8717 8713 8629 8763 8765
+ 8527 8564
+ 8535 8731
= 8767 8768
spec 8742 8489 8743
spec 8769 8704 8770
subst 8712 8714 8630 8766 8771
+ 8509 8520
+ 8506 8773
+ 8530 8546
+ 8527 8775
= 8776 8731
= 8775 1
+ 8509 8519
+ 8489 8779
+ 8530 8545
+ 8535 8781
= 8782 8564
= 8781 1
+ 8509 8518
+ 8492 8785
+ 8530 8544
+ 8537 8787
= 8788 8571
= 8787 1
+ 8509 8498
+ 8496 8791
+ 8530 8543
+ 8540 8793
= 8794 8578
+ 8530 1
+ 1 8530
= 8796 8797
spec 15 8509 2053
spec 8798 8498 8799
refl 8792
law 8801
subst 8795 8791 8702 8800 8802
+ 8530 8578
+ 8540 8796
= 8804 8805
* 382 305
* 112 8807
* 17 8808
+ 8809 8
+ 8809 1
+ 5 8811
= 8810 8812
all 8813
spec 34 8509 2053
spec 8814 8496 8815
spec 8806 8498 8816
subst 8790 8792 8703 8803 8817
refl 8786
law 8819
subst 8789 8785 8703 8818 8820
+ 8530 8571
+ 8537 8796
= 8822 8823
spec 8814 8492 8815
spec 8824 8518 8825
subst 8784 8786 8704 8821 8826
refl 8780
law 8828
subst 8783 8779 8704 8827 8829
+ 8530 8564
+ 8535 8796
= 8831 8832
spec 8814 8489 8815
spec 8833 8519 8834
subst 8778 8780 8705 8830 8835
refl 8774
law 8837
subst 8777 8773 8705 8836 8838
+ 8531 1
+ 8527 8796
= 8840 8841
+ 8737 5
+ 8843 1
= 8844 8738
all 8845
spec 23 8506 2053
spec 8846 8509 8847
spec 8842 8520 8848
subst 8701 8774 8706 8839 8849
subst 8701 8706 8630 8772 8850
refl 8697
law 8852
subst 8700 8696 8630 8851 8853
+ 8532 1
+ 8523 8840
= 8855 8856
+ 8660 5
+ 8858 1
= 8859 8661
all 8860
spec 23 8503 2053
spec 8861 8510 8862
spec 8857 8520 8863
subst 8626 8697 8631 8854 8864
subst 8626 8631 8552 8695 8865
refl 8622
law 8867
subst 8625 8621 8552 8866 8868
+ 8533 1
+ 5686 8855
= 8870 8871
+ 8585 5
+ 8873 1
= 8874 8586
all 8875
spec 23 8500 2053
spec 8876 8511 8877
spec 8872 8520 8878
subst 8548 8622 8553 8869 8879
subst 8548 8553 8516 8620 8880
+ 8512 7822
+ 8533 7829
= 8883 8870
= 7829 1
+ 8489 8498
* 7631 8886
+ 8535 8543
* 7514 8888
= 8889 1
+ 8492 8496
+ 8886 8891
+ 8537 8540
+ 8888 8893
= 8894 1
+ 8498 8891
+ 8489 8896
+ 8543 8893
+ 8535 8898
= 8899 8564
= 8898 1
+ 8498 8496
+ 8492 8902
+ 8543 8540
+ 8537 8904
= 8905 8571
+ 1 8543
= 8580 8907
spec 15 8498 2053
spec 8908 8496 8909
refl 8903
law 8911
subst 8906 8902 8518 8910 8912
+ 8543 8571
+ 8537 8580
= 8914 8915
* 241 305
* 112 8917
* 17 8918
+ 8919 8
+ 8919 1
+ 5 8921
= 8920 8922
all 8923
spec 34 8498 2053
spec 8924 8492 8925
spec 8916 8496 8926
subst 8901 8903 8519 8913 8927
refl 8897
law 8929
subst 8900 8896 8519 8928 8930
+ 8888 1
+ 8535 8580
= 8932 8933
* 17 8490
+ 8935 5
+ 8936 1
+ 8935 8
= 8937 8938
all 8939
spec 23 8489 2053
spec 8940 8498 8941
spec 8934 8891 8942
subst 8895 8897 8520 8931 8943
* 51 8886
* 241 8886
+ 8945 8946
* 51 8888
* 382 8888
+ 8948 8949
= 8950 1
+ 8886 8946
+ 8888 8949
= 8953 8932
= 8949 1
* 241 8489
* 241 8498
+ 8956 8957
* 382 8535
* 382 8543
+ 8959 8960
= 8961 1
+ 8492 8957
+ 8537 8960
= 8964 8571
= 8960 1
* 241 8497
* 1 8967
* 382 8542
* 5 8969
= 8970 59
= 8969 1
* 241 7882
* 5 8973
* 382 8541
* 17 8975
= 8976 70
= 8975 1
* 8490 382
* 8507 1
* 127 5674
= 8980 8981
* 5720 1
* 241 59
= 8983 8984
all 8985
spec 86 112 2053
spec 8986 241 8987
spec 8982 382 8988
* 241 112
* 8990 382
* 382 127
* 8992 344
= 8993 6340
spec 5701 112 5702
refl 8991
law 8996
subst 8994 8990 8490 8995 8997
= 1 8993
* 8992 1
* 127 1
* 382 9001
= 9000 9002
spec 5738 112 5739
spec 9003 382 9004
subst 8999 8991 8973 9005 8997
subst 8978 8991 8979 8998 9006
subst 8978 8979 8494 8989 9007
refl 8974
law 9009
subst 8977 8973 8494 9008 9010
* 5707 7882
spec 5712 7882 5718
* 5720 7882
* 5722 8541
* 1 8541
= 9015 9016
refl 9014
law 9018
subst 9017 5720 5707 5726 9019
= 1 9015
spec 5733 7882 5740
subst 9021 9014 8967 9022 9019
subst 8972 9014 9012 9020 9023
subst 8972 9012 8974 9013 9024
subst 8972 8974 8495 9011 9025
refl 8968
law 9027
subst 8971 8967 8495 9026 9028
* 1 241
* 9030 8497
* 6360 1
* 5 5674
= 9032 9033
spec 86 1 2053
spec 85 241 9035
spec 9034 8497 9036
* 241 1
* 9038 8497
* 6368 8542
* 1 8542
= 9040 9041
spec 5701 1 5702
refl 9039
law 9044
subst 9042 9038 9030 9043 9045
= 1 9040
* 6368 1
* 382 59
= 9048 9049
spec 5738 1 5739
spec 9050 8497 9051
subst 9047 9039 8957 9052 9045
subst 8966 9039 9031 9046 9053
subst 8966 9031 8968 9037 9054
subst 8966 8968 8496 9029 9055
refl 8963
law 9057
subst 8965 8957 8496 9056 9058
+ 1 8960
= 8961 9060
= 8959 1
* 241 8488
* 1 9063
* 382 8534
* 5 9065
= 9066 59
= 9065 1
* 5 8990
* 17 8992
= 9070 70
refl 9069
law 9072
subst 9071 8990 8490 8995 9073
* 5707 112
spec 5712 112 5718
* 5720 112
* 5722 127
* 1 127
= 9078 9079
refl 9077
law 9081
subst 9080 5720 5707 5726 9082
= 1 9078
spec 5733 112 5740
subst 9084 9077 9063 9085 9082
subst 9068 9077 9075 9083 9086
subst 9068 9075 9069 9076 9087
subst 9068 9069 8491 9074 9088
refl 9064
law 9090
subst 9067 9063 8491 9089 9091
* 9030 8488
spec 9034 8488 9036
* 9038 8488
* 6368 8534
* 1 8534
= 9096 9097
refl 9095
law 9099
subst 9098 9038 9030 9043 9100
= 1 9096
spec 9050 8488 9051
subst 9102 9095 8956 9103 9100
subst 9062 9095 9093 9101 9104
subst 9062 9093 9064 9094 9105
subst 9062 9064 8492 9092 9106
refl 8958
law 9108
subst 9061 8956 8492 9107 9109
subst 8962 8963 8891 9059 9110
* 382 8564
+ 8959 5674
= 9112 9113
* 344 8
+ 5734 5673
= 9115 9116
all 9117
spec 74 241 2053
spec 9118 8489 9119
spec 9114 8498 9120
subst 8955 8958 8891 9111 9121
refl 8952
law 9123
subst 8954 8946 8891 9122 9124
+ 1 8949
= 8950 9126
= 8948 1
* 51 8489
* 51 8498
+ 9129 9130
* 51 8535
* 51 8543
+ 9132 9133
= 9134 1
+ 8489 9130
+ 8535 9133
= 9137 8564
spec 56 8498 2053
refl 9136
law 9140
subst 9138 9130 8498 9139 9141
+ 1 9133
= 9134 9143
spec 56 8489 2053
refl 9131
law 9146
subst 9144 9129 8489 9145 9147
subst 9135 9136 8886 9142 9148
* 51 8564
+ 9132 55
= 9150 9151
* 51 8
+ 245 55
= 9153 9154
all 9155
spec 74 51 2053
spec 9156 8489 9157
spec 9152 8498 9158
subst 9128 9131 8886 9149 9159
refl 8947
law 9161
subst 9127 8945 8886 9160 9162
subst 8951 8952 8892 9125 9163
spec 8026 8886 8027
subst 8890 8947 8892 9164 9165
subst 8890 8892 8520 8944 9166
* 7631 7821
* 7514 7828
= 9169 8024
= 7828 1
* 1 6360
+ 64 9172
* 9173 112
* 5 6362
+ 5690 9175
* 9176 127
= 9177 1
* 64 112
* 9172 112
+ 9179 9180
* 5690 127
* 9175 127
+ 9182 9183
= 9184 1
+ 8489 9180
+ 8535 9183
= 9187 8564
= 9183 1
* 6360 112
* 1 9190
* 6362 127
* 5 9192
= 9193 59
= 9192 1
* 5 5697
* 344 127
* 17 9197
= 9198 70
spec 6354 112 6355
refl 9196
law 9201
subst 9199 5697 7882 9200 9202
spec 6365 112 6366
subst 9195 9196 8497 9203 9204
refl 9191
law 9206
subst 9194 9190 8497 9205 9207
* 9175 1
* 5 6363
= 9209 9210
spec 85 6360 9035
spec 9211 112 9212
subst 9189 9191 8498 9208 9213
refl 9186
law 9215
subst 9188 9180 8498 9214 9216
+ 1 9183
= 9184 9218
* 5690 1
* 5 70
= 9220 9221
spec 85 5 9035
spec 9222 112 9223
refl 9181
law 9225
subst 9219 9179 8489 9224 9226
subst 9185 9186 8886 9217 9227
* 9176 1
+ 9220 9209
= 9229 9230
+ 5692 5
* 9232 1
+ 5756 59
= 9233 9234
all 9235
spec 80 64 2053
spec 9236 9172 9237
spec 9231 112 9238
subst 9178 9181 8886 9228 9239
= 7828 9079
= 7827 1
+ 5 6360
* 9243 1
+ 17 6362
* 9245 5
= 9246 1
+ 59 9032
* 6362 5
+ 69 9249
= 9250 1
+ 64 9032
+ 5690 9249
+ 5690 1
= 9253 9254
= 9249 1
* 5 5700
* 5 344
* 17 9258
= 9259 1
* 64 382
spec 9222 382 9223
* 69 344
= 9263 6340
refl 2590
law 9265
subst 9264 59 64 2290 9266
= 1 9263
spec 5716 1 5717
spec 84 382 9269
subst 9268 2590 9257 9270 9266
subst 9260 2590 9261 9267 9271
subst 9260 9261 9172 9262 9272
* 17 5734
= 9274 70
spec 6354 1 6355
refl 9033
law 9277
subst 9275 5674 5700 9276 9278
spec 6365 1 6366
subst 9256 9033 9257 9279 9280
subst 9256 9257 9172 9273 9281
refl 9252
law 9283
subst 9255 9032 9172 9282 9284
+ 1 9249
= 9250 9286
refl 9248
law 9288
subst 9287 59 64 2290 9289
subst 9251 9252 9173 9285 9290
* 9245 1
+ 70 6363
= 9292 9293
* 135 1
+ 485 59
= 9295 9296
all 9297
spec 80 5 2053
spec 9298 6360 9299
spec 9294 1 9300
subst 9247 9248 9173 9291 9301
= 7827 64
= 6676 1
* 7514 5
* 7585 17
= 9306 1
+ 245 6368
+ 7858 6370
= 9309 1
+ 5 6368
+ 17 6370
= 9312 25
refl 9311
law 9314
subst 9313 6368 6360 6373 9315
+ 1 6370
= 9309 9317
spec 56 5 2053
refl 9308
law 9320
subst 9318 245 5 9319 9321
subst 9310 9311 9243 9316 9322
spec 8060 5 8061
subst 9307 9308 9243 9323 9324
= 6676 2287
refl 384
law 9327
subst 9326 383 7514 7622 9328
subst 9304 9305 9243 9325 9329
refl 7820
law 9331
subst 9303 384 9243 9330 9332
subst 9242 9244 9173 9302 9333
subst 9241 7820 9173 9334 8483
subst 9171 9174 8886 9240 9335
refl 9168
law 9337
subst 9170 7821 8886 9336 9338
* 1 7828
= 7829 9340
refl 7822
law 9342
subst 9341 303 7631 7680 9343
subst 8885 9168 8887 9339 9344
subst 8885 8887 8520 9167 9345
refl 8882
law 9347
subst 8884 7822 8520 9346 9348
+ 1 7829
= 7830 9350
= 7826 1
+ 8500 8503
* 7514 9353
+ 5686 8523
* 7585 9355
= 9356 1
+ 9353 8510
+ 9355 1
+ 5686 8656
= 9359 9360
spec 8876 8503 8877
spec 9361 8510 9362
* 51 9353
* 382 9353
+ 9364 9365
* 51 9355
* 344 9355
+ 9367 9368
= 9369 1
+ 9353 9365
+ 9355 9368
= 9372 9359
= 9368 1
+ 8509 8506
spec 8798 8506 8799
* 382 8500
* 382 8503
+ 9377 9378
* 344 5686
* 344 8523
+ 9380 9381
= 9382 1
+ 8509 9378
+ 8530 9381
= 9385 8796
= 9381 1
* 382 8502
* 1 9388
* 344 8522
* 5 9390
= 9391 59
= 9390 1
* 382 8501
* 5 9394
* 344 8493
* 17 9396
= 9397 70
= 9396 1
* 382 241
* 127 9400
* 344 382
* 241 9402
= 9403 9038
spec 6354 241 6355
refl 9401
law 9406
subst 9404 9400 8493 9405 9407
* 8507 241
* 8528 1
* 241 5673
= 9410 9411
all 9050
spec 86 127 2053
spec 9413 382 9414
spec 9412 241 9415
* 8992 241
* 344 241
* 9418 382
= 9419 5700
spec 6354 127 6355
refl 9417
law 9422
subst 9420 8992 8507 9421 9423
= 1 9419
* 9418 1
* 344 9038
= 9426 9427
spec 6385 127 6386
spec 9428 241 9429
subst 9425 9417 9394 9430 9423
subst 9399 9417 9409 9424 9431
subst 9399 9409 9401 9416 9432
subst 9399 9401 8504 9408 9433
refl 9395
law 9435
subst 9398 9394 8504 9434 9436
* 6360 8501
spec 6365 8501 6366
* 6368 8501
* 6370 8493
* 1 8493
= 9441 9442
refl 9440
law 9444
subst 9443 6368 6360 6373 9445
= 1 9441
spec 6380 8501 6387
subst 9447 9440 9388 9448 9445
subst 9393 9440 9438 9446 9449
subst 9393 9438 9395 9439 9450
subst 9393 9395 8505 9437 9451
refl 9389
law 9453
subst 9392 9388 8505 9452 9454
* 5700 8502
* 9258 1
* 5 5673
= 9457 9458
spec 85 382 9035
spec 9459 8502 9460
* 5674 8502
* 5734 8522
* 1 8522
= 9463 9464
refl 9462
law 9466
subst 9465 5674 5700 9276 9467
= 1 9463
spec 6385 1 6386
spec 5737 8502 9470
subst 9469 9462 9378 9471 9467
subst 9387 9462 9456 9468 9472
subst 9387 9456 9389 9461 9473
subst 9387 9389 8506 9455 9474
refl 9384
law 9476
subst 9386 9378 8506 9475 9477
+ 1 9381
= 9382 9479
= 9380 1
* 382 8499
* 1 9482
* 344 5685
* 5 9484
= 9485 59
= 9484 1
* 5 8992
* 17 9418
= 9489 70
refl 9488
law 9491
subst 9490 8992 8507 9421 9492
* 6360 127
spec 6365 127 6366
* 6368 127
* 6370 241
= 9497 9030
refl 9496
law 9499
subst 9498 6368 6360 6373 9500
= 1 9497
spec 6380 127 6387
subst 9502 9496 9482 9503 9500
subst 9487 9496 9494 9501 9504
subst 9487 9494 9488 9495 9505
subst 9487 9488 8508 9493 9506
refl 9483
law 9508
subst 9486 9482 8508 9507 9509
* 5700 8499
spec 9459 8499 9460
* 5674 8499
* 5734 5685
* 1 5685
= 9514 9515
refl 9513
law 9517
subst 9516 5674 5700 9276 9518
= 1 9514
spec 5737 8499 9470
subst 9520 9513 9377 9521 9518
subst 9481 9513 9511 9519 9522
subst 9481 9511 9483 9512 9523
subst 9481 9483 8509 9510 9524
refl 9379
law 9526
subst 9480 9377 8509 9525 9527
subst 9383 9384 9375 9478 9528
* 344 8582
+ 9380 5673
= 9530 9531
* 305 8
* 305 1
+ 6381 9534
= 9533 9535
all 9536
spec 74 382 2053
spec 9537 8500 9538
spec 9532 8503 9539
subst 9374 9379 9375 9529 9540
subst 9374 9375 8510 9376 9541
refl 9371
law 9543
subst 9373 9365 8510 9542 9544
+ 1 9368
= 9369 9546
= 9367 1
* 51 8500
* 51 8503
+ 9549 9550
* 51 5686
* 51 8523
+ 9552 9553
= 9554 1
+ 8500 9550
+ 5686 9553
= 9557 8582
spec 56 8503 2053
refl 9556
law 9560
subst 9558 9550 8503 9559 9561
+ 1 9553
= 9554 9563
spec 56 8500 2053
refl 9551
law 9566
subst 9564 9549 8500 9565 9567
subst 9555 9556 9353 9562 9568
* 51 8582
+ 9552 55
= 9570 9571
spec 9156 8500 9157
spec 9572 8503 9573
subst 9548 9551 9353 9569 9574
refl 9366
law 9576
subst 9547 9364 9353 9575 9577
subst 9370 9371 9358 9545 9578
spec 8060 9353 8061
subst 9357 9366 9358 9579 9580
subst 9357 9358 8512 9363 9581
* 7514 7818
* 7585 7825
= 9584 8058
= 7825 1
* 1 5707
+ 64 9587
* 9588 127
+ 5690 6336
* 9590 241
= 9591 1
* 64 127
* 9587 127
+ 9593 9594
* 6336 241
+ 5755 9596
= 9597 1
+ 8500 9594
+ 5686 9596
= 9600 8582
= 9596 1
* 5707 127
* 1 9603
* 5709 241
* 5 9605
= 9606 59
= 9605 1
* 241 127
* 5 9609
* 17 9400
= 9611 70
spec 5701 127 5702
refl 9610
law 9614
subst 9612 9609 8501 9613 9615
spec 5712 127 5718
subst 9608 9610 8502 9616 9617
refl 9604
law 9619
subst 9607 9603 8502 9618 9620
* 6336 1
* 5 5710
= 9622 9623
spec 85 5707 9035
spec 9624 127 9625
subst 9602 9604 8503 9621 9626
refl 9599
law 9628
subst 9601 9594 8503 9627 9629
+ 1 9596
= 9597 9631
spec 9222 127 9223
refl 9595
law 9634
subst 9632 9593 8500 9633 9635
subst 9598 9599 9353 9630 9636
* 9590 1
+ 9220 9622
= 9638 9639
spec 9236 9587 9237
spec 9640 127 9641
subst 9592 9595 9353 9637 9642
= 7825 9030
= 7824 1
+ 1 9030
* 5 9646
* 17 9243
= 9648 1
* 5 9030
+ 59 9650
* 17 6360
+ 69 9652
= 9653 1
+ 64 9650
+ 5690 9652
= 9656 9254
= 9652 1
* 64 241
spec 9222 241 9223
= 5678 5700
refl 1539
law 9662
subst 9661 59 64 2290 9663
= 1 5678
spec 84 241 9269
subst 9665 1539 9650 9666 9663
subst 9658 1539 9659 9664 9667
subst 9658 9659 9587 9660 9668
refl 9655
law 9670
subst 9657 9650 9587 9669 9671
+ 1 9652
= 9653 9673
refl 9651
law 9675
subst 9674 59 64 2290 9676
subst 9654 9655 9588 9672 9677
* 112 8
+ 148 485
= 9679 9680
all 9681
spec 74 5 2053
spec 9682 1 9683
spec 72 9030 9684
subst 9649 9651 9588 9678 9685
= 7824 70
= 384 1
* 7631 1
= 9305 1
+ 55 9038
= 9308 1
+ 1 9038
= 9311 8
refl 9693
law 9695
subst 9694 9038 9030 9043 9696
+ 1 6368
= 9308 9698
spec 56 1 2053
refl 9691
law 9701
subst 9699 55 1 9700 9702
subst 9692 9693 9646 9697 9703
spec 8026 1 8027
subst 9690 9691 9646 9704 9705
= 384 64
refl 6673
law 9708
subst 9707 303 7631 7680 9709
subst 9688 9689 9646 9706 9710
refl 7817
law 9712
subst 9687 6673 9646 9711 9713
subst 9645 9647 9588 9686 9714
subst 9644 7817 9588 9715 8230
subst 9586 9589 9353 9643 9716
refl 9583
law 9718
subst 9585 7818 9353 9717 9719
* 1 7825
= 7826 9721
refl 7819
law 9723
subst 9722 383 7514 7622 9724
subst 9352 9583 9354 9720 9725
subst 9352 9354 8512 9582 9726
refl 7823
law 9728
subst 9351 7819 8512 9727 9729
subst 7831 8882 8521 9349 9730
subst 7831 8521 8516 8881 9731
subst 8517 7823 8516 9732 9729
* 5 8493
* 1 9734
+ 9735 9172
+ 9587 9736
+ 64 9737
+ 112 127
* 9738 9739
* 17 8524
* 5 9741
+ 9742 9175
+ 6336 9743
+ 5690 9744
+ 127 241
* 9745 9746
= 9747 1
+ 8489 8500
+ 9749 8551
+ 8535 5686
+ 9751 8556
= 9752 1
+ 9751 1
= 9754 8616
spec 8940 8500 8941
spec 9755 8551 9756
subst 9753 8561 8516 8614 9757
* 64 9739
* 9737 9739
+ 9759 9760
* 5690 9746
* 9744 9746
+ 9762 9763
= 9764 1
+ 9749 9760
+ 9751 9763
= 9767 9754
= 9763 1
+ 8492 8503
+ 9770 8628
+ 8537 8523
+ 9772 8633
= 9773 1
+ 9772 1
= 9775 8682
* 112 8528
* 17 9777
+ 9778 5
+ 9779 1
+ 9778 8
= 9780 9781
all 9782
spec 23 8492 2053
spec 9783 8503 9784
spec 9776 8628 9785
subst 9774 8645 8551 8680 9786
* 9587 9739
* 9736 9739
+ 9788 9789
* 6336 9746
* 9743 9746
+ 9791 9792
= 9793 1
+ 9770 9789
+ 9772 9792
= 9796 9775
= 9792 1
+ 8496 8506
+ 9799 8702
+ 8540 8527
+ 9801 8707
= 9802 1
+ 9801 1
= 9804 8750
* 241 8734
* 112 9806
* 17 9807
+ 9808 5
+ 9809 1
+ 9808 8
= 9810 9811
all 9812
spec 23 8496 2053
spec 9813 8506 9814
spec 9805 8702 9815
subst 9803 8726 8628 8748 9816
* 9735 9739
* 9172 9739
+ 9818 9819
* 9742 9746
* 9175 9746
+ 9821 9822
= 9823 1
+ 9799 9819
+ 9801 9822
= 9826 9804
= 9822 1
* 9172 127
+ 9180 9829
* 9175 241
+ 9183 9831
= 9832 1
+ 8498 9829
+ 8543 9831
= 9835 8580
= 9831 1
* 1 9494
* 6362 241
* 5 9839
= 9840 59
= 9839 1
subst 9842 9488 8508 9493 9495
refl 9838
law 9844
subst 9841 9494 8508 9843 9845
spec 9211 127 9212
subst 9837 9838 8509 9846 9847
refl 9834
law 9849
subst 9836 9829 8509 9848 9850
+ 1 9831
= 9832 9852
refl 9830
law 9854
subst 9853 9180 8498 9214 9855
subst 9833 9834 8702 9851 9856
* 9175 128
+ 9183 9209
= 9858 9859
* 112 305
* 17 9861
* 9862 8
* 9862 5
* 9862 1
+ 9864 9865
= 9863 9866
all 9867
spec 74 9172 2053
spec 9868 112 9869
spec 9860 127 9870
subst 9828 9830 8702 9857 9871
refl 9825
law 9873
subst 9827 9819 8702 9872 9874
+ 1 9822
= 9823 9876
= 9821 1
* 9735 112
* 9735 127
+ 9879 9880
* 9742 127
* 9742 241
+ 9882 9883
= 9884 1
+ 8496 9880
+ 8540 9883
= 9887 8578
= 9883 1
* 9734 127
* 1 9890
* 9741 241
* 5 9892
= 9893 59
= 9892 1
* 8493 127
* 5 9896
* 8524 241
* 17 9898
= 9899 70
= 9898 1
* 241 8507
* 382 8528
= 9903 1
* 8501 382
* 8493 1
* 241 5674
= 9906 9907
spec 9413 241 9414
spec 9908 382 9909
* 9609 382
* 9400 344
= 9912 6340
refl 9911
law 9914
subst 9913 9609 8501 9613 9915
= 1 9912
* 9400 1
* 382 9038
= 9918 9919
spec 5738 127 5739
spec 9920 382 9921
subst 9917 9911 9902 9922 9915
subst 9904 9911 9905 9916 9923
subst 9904 9905 8504 9910 9924
* 241 8992
* 382 9418
= 9927 5674
refl 9926
law 9929
subst 9928 8992 8507 9421 9930
* 8524 1
* 382 5673
= 9932 9933
spec 5738 382 5739
spec 9934 127 9935
subst 9901 9926 9902 9931 9936
subst 9901 9902 8504 9925 9937
refl 9897
law 9939
subst 9900 9896 8504 9938 9940
* 9741 1
* 17 9932
= 9942 9943
spec 5716 8493 5717
spec 9944 127 9945
subst 9895 9897 8505 9941 9946
refl 9891
law 9948
subst 9894 9890 8505 9947 9949
* 9742 1
* 5 9942
= 9951 9952
spec 85 9734 9035
spec 9953 127 9954
subst 9889 9891 8506 9950 9955
refl 9886
law 9957
subst 9888 9880 8506 9956 9958
+ 1 9883
= 9884 9960
= 9882 1
* 9734 112
* 1 9963
* 9741 127
* 5 9965
= 9966 59
= 9965 1
* 8493 112
* 5 9969
* 8524 127
* 17 9971
= 9972 70
= 9971 1
* 241 5697
* 382 9197
= 9976 5674
refl 9975
law 9978
subst 9977 5697 7882 9200 9979
spec 9934 112 9935
subst 9974 9975 8973 9980 9981
subst 9974 8973 8494 9008 9982
refl 9970
law 9984
subst 9973 9969 8494 9983 9985
spec 9944 112 9945
subst 9968 9970 8495 9986 9987
refl 9964
law 9989
subst 9967 9963 8495 9988 9990
spec 9953 112 9954
subst 9962 9964 8496 9991 9992
refl 9881
law 9994
subst 9961 9879 8496 9993 9995
subst 9885 9886 9799 9959 9996
* 9742 128
+ 9882 9951
= 9998 9999
* 112 8734
* 17 10001
* 10002 8
* 10002 5
* 10002 1
+ 10004 10005
= 10003 10006
all 10007
spec 74 9735 2053
spec 10008 112 10009
spec 10000 127 10010
subst 9878 9881 9799 9997 10011
refl 9820
law 10013
subst 9877 9818 9799 10012 10014
subst 9824 9825 9800 9875 10015
* 9743 1
+ 9951 9209
= 10017 10018
+ 10002 5
* 10020 1
+ 10005 59
= 10021 10022
all 10023
spec 80 9735 2053
spec 10024 9172 10025
spec 10019 9739 10026
subst 9798 9820 9800 10016 10027
subst 9798 9800 8628 9817 10028
refl 9795
law 10030
subst 9797 9789 8628 10029 10031
+ 1 9792
= 9793 10033
= 9791 1
* 9587 112
+ 10036 9594
* 6336 127
+ 10038 9596
= 10039 1
+ 8492 9594
+ 8537 9596
= 10042 8571
refl 10041
law 10044
subst 10043 9594 8503 9627 10045
= 10039 9631
= 10038 1
* 1 9075
* 5709 127
* 5 10050
= 10051 59
= 10050 1
subst 10053 9069 8491 9074 9076
refl 10049
law 10055
subst 10052 9075 8491 10054 10056
spec 9624 112 9625
subst 10048 10049 8492 10057 10058
refl 10037
law 10060
subst 10047 10036 8492 10059 10061
subst 10040 10041 9770 10046 10062
* 6336 128
+ 10038 9622
= 10064 10065
* 17 7951
* 10067 8
* 10067 5
* 10067 1
+ 10069 10070
= 10068 10071
all 10072
spec 74 9587 2053
spec 10073 112 10074
spec 10066 127 10075
subst 10035 10037 9770 10063 10076
refl 9790
law 10078
subst 10034 9788 9770 10077 10079
subst 9794 9795 9771 10032 10080
* 9744 1
+ 9622 10017
= 10082 10083
+ 10067 5
* 10085 1
+ 10070 59
= 10086 10087
all 10088
spec 80 9587 2053
spec 10089 9736 10090
spec 10084 9739 10091
subst 9769 9790 9771 10081 10092
subst 9769 9771 8551 9787 10093
refl 9766
law 10095
subst 9768 9760 8551 10094 10096
+ 1 9763
= 9764 10098
= 9762 1
+ 9179 9593
+ 9182 5755
= 10102 1
+ 8489 9593
+ 8535 5755
= 10105 8564
refl 10104
law 10107
subst 10106 9593 8500 9633 10108
+ 1 5755
= 10102 10110
refl 10101
law 10112
subst 10111 9179 8489 9224 10113
subst 10103 10104 9749 10109 10114
* 5690 128
+ 9182 9220
= 10116 10117
* 5692 8
* 5692 5
+ 10120 5756
= 10119 10121
all 10122
spec 74 64 2053
spec 10123 112 10124
spec 10118 127 10125
subst 10100 10101 9749 10115 10126
refl 9761
law 10128
subst 10099 9759 9749 10127 10129
subst 9765 9766 9750 10097 10130
* 9745 1
+ 9220 10082
= 10132 10133
spec 9236 9737 9237
spec 10134 9739 10135
subst 9748 9761 9750 10131 10136
subst 9748 9750 8516 9758 10137
* 9738 240
* 9745 1686
= 10140 10132
+ 1 241
= 3482 10142
spec 15 127 2053
spec 10143 112 10144
refl 10139
law 10146
subst 10141 240 9739 10145 10147
* 1 1686
= 7815 10149
= 7814 1
* 9243 9646
* 9245 9243
= 10153 1
+ 9588 9736
+ 9590 1
+ 6336 1
+ 5690 10157
= 10156 10158
+ 9232 1
+ 5692 8
= 10160 10161
all 10162
spec 23 64 2053
spec 10163 9587 10164
spec 10159 9736 10165
* 6360 9646
+ 9647 10167
* 6362 9243
+ 9648 10169
= 10170 1
+ 9588 10167
+ 9590 10169
= 10173 10156
= 10169 1
+ 9172 9735
+ 9175 1
+ 1 9175
= 10177 10178
spec 15 9172 2053
spec 10179 9735 10180
* 6360 9030
+ 9032 10182
* 6362 6360
+ 9249 10184
= 10185 1
+ 9172 10182
+ 9175 10184
= 10188 10177
= 10184 1
* 5 9442
* 5 8524
* 17 10192
= 10193 1
* 64 8493
spec 9222 8493 9223
* 59 8493
* 69 8524
* 1 8524
= 10198 10199
refl 10197
law 10201
subst 10200 59 64 2290 10202
= 1 10198
spec 84 8493 9269
subst 10204 10197 10191 10205 10202
subst 10194 10197 10195 10203 10206
subst 10194 10195 9735 10196 10207
* 382 9030
* 5 10209
* 344 6360
* 17 10211
= 10212 70
= 10211 1
* 1 9400
* 5 9402
= 10216 59
refl 10215
law 10218
subst 10217 9400 8493 9405 10219
* 5700 241
spec 9459 241 9460
* 5674 241
* 5734 382
= 10224 5700
refl 10223
law 10226
subst 10225 5674 5700 9276 10227
= 1 10224
spec 5737 241 9470
subst 10229 10223 10209 10230 10227
subst 10214 10223 10221 10228 10231
subst 10214 10221 10215 10222 10232
subst 10214 10215 9442 10220 10233
refl 10210
law 10235
subst 10213 10209 9442 10234 10236
spec 6365 9030 6366
subst 10190 10210 10191 10237 10238
subst 10190 10191 9735 10208 10239
refl 10187
law 10241
subst 10189 10182 9735 10240 10242
+ 1 10184
= 10185 10244
refl 10183
law 10246
subst 10245 9032 9172 9282 10247
subst 10186 10187 10176 10243 10248
* 6362 8
+ 9249 6363
= 10250 10251
* 9861 8
* 9861 5
* 9861 1
+ 10254 10255
= 10253 10256
all 10257
spec 74 6360 2053
spec 10258 1 10259
spec 10252 9030 10260
subst 10175 10183 10176 10249 10261
subst 10175 10176 9736 10181 10262
refl 10172
law 10264
subst 10174 10167 9736 10263 10265
+ 1 10169
= 10170 10267
refl 10168
law 10269
subst 10268 9647 9588 9686 10270
subst 10171 10172 10155 10266 10271
spec 9294 9646 9300
subst 10154 10168 10155 10272 10273
subst 10154 10155 9738 10166 10274
* 9243 6673
* 9245 384
= 10277 9292
refl 10276
law 10279
subst 10278 6673 9646 9711 10280
* 1 384
= 7814 10282
refl 6674
law 10284
subst 10283 384 9243 9330 10285
subst 10151 10276 10152 10281 10286
subst 10151 10152 9738 10275 10287
refl 6675
law 10289
subst 10150 6674 9738 10288 10290
subst 7816 10139 9740 10148 10291
subst 7816 9740 8516 10138 10292
subst 7816 8516 7823 9733 10293
subst 7816 7823 6676 8487 10294
mp 6677 7813 10295
mp 6672 2053 10296
intro 10297
gen 10298
mp 5621 5622 10299
intro 10300
dne 10301
mp 6640 2053 10302
intro 10303
gen 10304
mp 5621 5622 10305
intro 10306
dne 10307
mp 6606 2053 10308
intro 10309
gen 10310
mp 5621 5622 10311
intro 10312
dne 10313
intro 10314
intro 10315
intro 10316
gen 10317
gen 10318
gen 10319
gen 10320
gen 10321
mp 1724 6581 10322
intro 10323
mp 1211 2053 2053
intro 10325
intro 10326
mp 1213 2053 10327
intro 10328
dne 10329
spec 1106 112 2053
mp 1034 10331 2053
intro 10332
mp 1108 10330 10333
= 2296 112
= 5683 127
* 127 112
* 10337 344
= 10338 241
* 9609 305
= 10340 382
* 9400 334
= 10342 1
= 1 344
= 2436 1122
imp 10345 89
all 10346
imp 10347 89
+ 1127 334
= 17 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10348 10354
imp 10355 89
imp 10356 89
imp 1118 10357
imp 10358 89
imp 10359 89
imp 259 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
= 2598 2322
imp 10369 89
all 10370
imp 10371 89
+ 2327 260
= 17 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 10380 89
imp 2319 10381
imp 10382 89
imp 10383 89
imp 259 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
= 381 2322
imp 10393 89
all 10394
imp 10395 89
+ 2327 112
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 10404 89
imp 2319 10405
imp 10406 89
imp 10407 89
imp 259 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
= 344 1
imp 10416 10417
imp 10392 10418
= 381 2460
imp 10420 89
all 10421
imp 10422 89
+ 2465 112
= 17 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10423 10429
imp 10430 89
imp 10431 89
imp 2457 10432
imp 10433 89
imp 10434 89
imp 259 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 104
imp 2671 10444
all 10445
spec 1441 260 2053
spec 10446 382 10447
spec 10419 17 10448
mp 10368 10449 2053
mp 1147 10450 2053
refl 382
law 10452
subst 10344 382 17 10451 10453
* 9030 334
= 10455 112
= 1 382
= 2298 1159
imp 10458 89
all 10459
imp 10460 89
+ 1164 305
= 17 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10461 10467
imp 10468 89
imp 10469 89
imp 1155 10470
imp 10471 89
imp 10472 89
imp 259 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
= 381 1122
imp 10482 89
all 10483
imp 10484 89
+ 1127 112
= 17 10486
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10485 10491
imp 10492 89
imp 10493 89
imp 1118 10494
imp 10495 89
imp 10496 89
imp 259 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
= 382 1
imp 10505 10506
imp 10368 10507
imp 10416 104
imp 2509 10509
all 10510
spec 1441 334 2053
spec 10511 241 10512
spec 10508 5 10513
mp 10481 10514 2053
mp 1184 10515 2053
refl 241
law 10517
subst 10457 241 5 10516 10518
* 70 334
= 10520 112
= 1097 1513
imp 10522 89
all 10523
imp 10524 89
+ 1518 344
= 17 10526
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 10525 10531
imp 10532 89
imp 10533 89
imp 1510 10534
imp 10535 89
imp 10536 89
imp 259 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
= 2298 1478
imp 10546 89
all 10547
imp 10548 89
+ 1483 305
= 17 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
imp 10557 89
imp 1475 10558
imp 10559 89
imp 10560 89
imp 259 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
= 241 1
imp 7717 10570
imp 10569 10571
= 381 1159
imp 10573 89
all 10574
imp 10575 89
+ 1164 112
= 17 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10576 10582
imp 10583 89
imp 10584 89
imp 1155 10585
imp 10586 89
imp 10587 89
imp 259 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 104
imp 1184 10597
all 10598
spec 1441 344 2053
spec 10599 127 10600
spec 10572 1 10601
mp 10545 10602 2053
imp 737 299
all 10604
all 10605
* 380 5
s 10607
= 343 10608
imp 10609 89
all 10610
imp 10611 89
* 1 10608
+ 10613 127
= 17 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10612 10619
imp 10620 89
imp 10621 89
imp 10606 10622
imp 10623 89
imp 10624 89
imp 259 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
+ 334 344
= 1109 10634
+ 1 127
+ 1 305
= 10636 10637
= 127 305
imp 10638 10639
= 10142 13
= 241 5
imp 10641 10642
all 10643
spec 46 112 2053
spec 10644 344 10645
spec 10640 334 10646
+ 260 127
= 10648 1
+ 260 305
= 1 10650
refl 10634
law 10652
subst 10651 10634 260 2053 10653
subst 10649 260 10634 10654 2053
mp 10635 10647 10655
subst 10633 112 344 10656 2053
mp 2262 10603 10657
subst 2276 127 1 10658 2278
subst 10521 1 127 10659 2053
subst 10456 5 241 10519 10660
subst 10343 17 382 10454 10661
intro 10662
mp 1186 2053 2053
intro 10664
intro 10665
mp 1188 2053 10666
intro 10667
dne 10668
mp 1186 10663 10669
intro 10670
mp 410 2053 2053
intro 10672
intro 10673
mp 1188 2053 10674
intro 10675
dne 10676
mp 410 10671 10677
intro 10678
mp 1189 2053 2053
intro 10680
intro 10681
mp 1191 2053 10682
intro 10683
dne 10684
mp 1189 10679 10685
intro 10686
mp 1184 2053 2053
intro 10688
intro 10689
mp 1191 2053 10690
intro 10691
dne 10692
mp 1184 10687 10693
intro 10694
mp 1192 2053 2053
intro 10696
intro 10697
mp 1194 2053 10698
intro 10699
dne 10700
mp 1192 10695 10701
intro 10702
mp 1147 2053 2053
intro 10704
intro 10705
mp 1194 2053 10706
intro 10707
dne 10708
mp 1147 10703 10709
intro 10710
mp 1195 2053 2053
intro 10712
intro 10713
mp 1197 2053 10714
intro 10715
dne 10716
mp 1195 10711 10717
intro 10718
mp 1110 2053 2053
intro 10720
intro 10721
mp 1197 2053 10722
intro 10723
dne 10724
mp 1110 10719 10725
intro 10726
mp 1198 10727 2053
mp 10341 2053 10728
intro 10729
gen 10730
mp 1200 2053 10731
intro 10732
dne 10733
mp 10339 2053 10734
intro 10735
gen 10736
mp 1203 2053 10737
intro 10738
dne 10739
mp 10336 2053 10740
intro 10741
gen 10742
mp 1206 2053 10743
intro 10744
dne 10745
mp 10335 2053 10746
intro 10747
gen 10748
mp 1209 10334 10749
intro 10750
dne 10751
intro 10752
intro 10753
intro 10754
intro 10755
intro 10756
gen 10757
gen 10758
gen 10759
gen 10760
gen 10761
gen 10762
gen 10763
mp 1454 10324 10764
intro 10765
= 343 6490
imp 10767 89
all 10768
imp 10769 89
+ 6495 127
= 17 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
imp 10778 89
imp 6488 10779
imp 10780 89
imp 10781 89
imp 259 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 6515 104
imp 10790 10791
all 10792
all 10793
imp 1441 10794
all 10795
imp 1341 104
imp 1282 10797
all 10798
all 10799
ind 1441
spec 1343 5 2053
mp 1282 10802 2053
subst 4965 51 1 6476 10803
intro 10804
intro 10805
gen 10806
gen 10807
mp 10800 10801 10808
= 17 534
imp 10810 89
imp 410 10811
imp 10812 89
imp 10813 89
all 10814
= 169 306
imp 10816 89
all 10817
imp 10818 89
imp 10819 299
all 10820
all 10821
* 3475 5
s 10823
= 381 10824
imp 10825 89
all 10826
imp 10827 89
* 1 10824
+ 10829 112
= 17 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10828 10835
imp 10836 89
imp 10837 89
imp 10822 10838
imp 10839 89
imp 10840 89
imp 259 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
= 5 789
imp 10850 89
imp 2213 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10849 10856
spec 1412 17 2053
spec 10857 5 10858
mp 10790 10859 2053
= 17 789
imp 10861 89
imp 2213 10862
imp 10863 89
imp 10864 89
all 10865
= 343 10824
imp 10867 89
all 10868
imp 10869 89
+ 10829 127
= 17 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 10870 10876
imp 10877 89
imp 10878 89
imp 10822 10879
imp 10880 89
imp 10881 89
imp 259 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
= 169 1043
imp 10891 89
all 10892
imp 10893 89
imp 10894 299
all 10895
all 10896
* 3859 5
s 10898
= 381 10899
imp 10900 89
all 10901
imp 10902 89
* 1 10899
+ 10904 112
= 17 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10903 10910
imp 10911 89
imp 10912 89
imp 10897 10913
imp 10914 89
imp 10915 89
imp 259 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
= 5 6673
imp 10925 89
imp 2589 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10924 10931
spec 1412 112 2053
spec 10932 5 10933
mp 10890 10934 2053
= 7833 1
mp 10861 2053 2053
intro 10937
intro 10938
mp 10863 2053 10939
intro 10940
dne 10941
subst 2268 17 789 10942 2270
= 7833 6673
imp 2589 4965
imp 333 10945
imp 2775 104
imp 1820 10947
all 10948
spec 10949 5 2053
spec 10946 1 10950
= 112 786
imp 10952 89
imp 372 10953
mp 372 2053 2053
intro 10955
intro 10956
mp 10954 2053 10957
intro 10958
dne 10959
mp 372 10951 10960
mp 2213 2053 2053
intro 10962
intro 10963
mp 10863 2053 10964
intro 10965
dne 10966
mp 2213 10961 10967
refl 786
law 10969
subst 10944 5 1 10968 10970
subst 10936 789 17 10943 10971
mp 10952 2053 2053
intro 10973
intro 10974
mp 10954 2053 10975
intro 10976
dne 10977
subst 5682 786 17 10972 10978
mp 4210 2053 10979
intro 10980
gen 10981
mp 10866 10935 10982
intro 10983
dne 10984
mp 37 2053 10985
intro 10986
gen 10987
mp 10815 10860 10988
intro 10989
dne 10990
intro 10991
intro 10992
gen 10993
gen 10994
intro 10995
gen 10996
mp 10796 10809 10997
mp 1442 10766 10998
intro 10999
imp 10815 89
= 112 789
imp 11002 89
imp 2213 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
s 7833
= 7 11009
imp 11010 89
all 11011
imp 11012 89
* 1 11009
+ 11014 5
= 112 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11013 11020
imp 11021 89
imp 11022 89
all 11023
= 241 272
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 270 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
all 11034
spec 566 5 2053
spec 11035 1 11036
spec 564 112 11037
= 127 6673
imp 11039 89
imp 2589 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
spec 11043 1 2053
= 127 252
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 250 11051
imp 11052 89
= 382 272
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 270 11058
imp 11059 89
= 382 291
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 289 11065
imp 11066 89
imp 11060 11067
imp 376 11068
all 11069
all 11070
= 169 385
imp 11072 89
all 11073
imp 11074 89
+ 390 17
= 127 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 11075 11081
imp 11082 89
imp 11083 89
imp 11071 11084
imp 11085 89
imp 11086 89
imp 11053 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
spec 2211 17 2053
s 7858
= 244 11094
imp 11095 89
all 11096
imp 11097 89
* 1 11094
+ 11099 51
= 112 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11098 11105
imp 11106 89
* 283 127
s 11108
= 282 11109
imp 11110 89
all 11111
imp 11112 89
* 1 11109
+ 11114 280
= 241 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
imp 962 11122
imp 1372 11123
all 11124
all 11125
imp 11126 11023
imp 11127 89
imp 11128 89
imp 11107 11129
imp 11130 89
spec 11090 5 2053
mp 11107 2053 2053
= 7 610
imp 11134 89
all 11135
imp 11136 89
* 1 610
+ 11138 5
= 382 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
+ 10608 1
* 3134 241
s 11148
= 11147 11149
imp 11150 89
all 11151
imp 11152 89
* 1 11149
+ 11154 10607
= 382 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11153 11160
imp 11161 89
imp 11146 11162
imp 4005 11163
* 283 382
s 11165
= 282 11166
imp 11167 89
all 11168
imp 11169 89
* 1 11166
+ 11171 280
= 344 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11170 11177
imp 11178 89
imp 752 11179
imp 10894 11180
all 11181
spec 11182 5 2053
spec 11164 1 11183
= 2305 345
imp 11185 89
all 11186
imp 11187 89
= 2443 5
imp 11189 89
all 11190
imp 11191 89
imp 11192 2161
imp 3972 11193
imp 108 4218
imp 2060 11195
all 11196
spec 125 6 2053
spec 11197 382 11198
spec 11194 383 11199
mp 1372 11200 2053
spec 102 382 2053
mp 11188 11201 11202
mp 6485 11184 11203
mp 962 11204 2053
intro 11205
intro 11206
gen 11207
gen 11208
mp 11126 2053 11209
mp 11022 11210 2053
intro 11211
mp 11128 11133 11212
intro 11213
mp 11131 11132 11214
intro 11215
mp 11092 11093 11216
intro 11217
mp 2213 2053 11218
+ 1377 1
* 1643 17
s 11221
= 11220 11222
imp 11223 89
all 11224
imp 11225 89
* 1 11222
+ 11227 1376
= 112 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11226 11233
imp 11234 89
= 343 11222
imp 11236 89
all 11237
imp 11238 89
+ 11227 127
= 112 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 11239 11245
imp 11246 89
* 3475 112
s 11248
= 304 11249
imp 11250 89
all 11251
imp 11252 89
* 1 11249
+ 11254 241
= 127 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11253 11260
imp 11261 89
= 7 11249
imp 11263 89
all 11264
imp 11265 89
+ 11254 5
= 127 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11266 11272
imp 11273 89
imp 11274 5682
imp 11262 11275
* 3859 127
s 11277
= 169 11278
imp 11279 89
all 11280
imp 11281 89
* 1 11278
+ 11283 17
= 241 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 11282 11289
imp 11290 89
= 7 11278
imp 11292 89
all 11293
imp 11294 89
+ 11283 5
= 241 11296
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 11295 11301
imp 11302 89
imp 11303 104
imp 11291 11304
all 11305
= 169 610
imp 11307 89
all 11308
imp 11309 89
+ 11138 17
= 382 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11310 11316
imp 11317 89
imp 11146 104
imp 11318 11319
all 11320
all 11321
= 344 688
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 686 11327
imp 11328 89
= 344 835
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 834 11334
imp 11335 89
imp 11336 104
imp 11329 11337
all 11338
all 11339
all 11340
spec 848 17 2053
spec 11341 5 11342
spec 11322 342 11343
spec 11306 112 11344
spec 11276 789 11345
mp 11247 11346 2053
= 304 303
imp 11348 89
all 11349
imp 11350 89
= 2404 383
imp 11352 89
all 11353
imp 11354 89
s 7836
= 7 11356
imp 11357 89
all 11358
imp 11359 89
* 1 11356
+ 11361 5
= 127 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11360 11367
imp 11368 89
+ 385 1
= 11370 11249
imp 11371 89
all 11372
imp 11373 89
+ 11254 384
= 127 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11374 11380
imp 11381 89
imp 11369 11382
imp 11355 11383
imp 6485 11123
all 11385
spec 11386 127 2053
spec 11384 1 11387
spec 92 342 2053
mp 11351 11388 11389
mp 11022 11390 2053
mp 11235 11347 11391
mp 11002 11219 11392
intro 11393
mp 11005 11046 11394
intro 11395
mp 11045 2053 11396
intro 11397
gen 11398
mp 11024 11038 11399
intro 11400
dne 11401
intro 11402
mp 1356 2053 2053
intro 11404
intro 11405
mp 1358 2053 11406
intro 11407
dne 11408
mp 1356 11403 11409
intro 11410
mp 994 2053 2053
intro 11412
intro 11413
mp 1358 2053 11414
intro 11415
dne 11416
mp 994 11411 11417
intro 11418
mp 1359 2053 2053
intro 11420
intro 11421
mp 1361 2053 11422
intro 11423
dne 11424
mp 1359 11419 11425
intro 11426
mp 259 2053 2053
intro 11428
intro 11429
mp 1361 2053 11430
intro 11431
dne 11432
mp 259 11427 11433
intro 11434
mp 1362 11435 2053
mp 11008 2053 11436
intro 11437
gen 11438
mp 1364 2053 11439
intro 11440
dne 11441
mp 11001 2053 11442
intro 11443
gen 11444
mp 1367 2053 11445
intro 11446
dne 11447
intro 11448
gen 11449
gen 11450
mp 1413 11000 11451
intro 11452
= 5 51
= 17 51
= 343 11094
imp 11456 89
all 11457
imp 11458 89
+ 11099 127
= 112 11460
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11459 11465
imp 11466 89
= 7 11094
imp 11468 89
all 11469
imp 11470 89
+ 11099 5
= 112 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11471 11477
imp 11478 89
imp 11479 2274
imp 11467 11480
s 7861
= 169 11482
imp 11483 89
all 11484
imp 11485 89
* 1 11482
+ 11487 17
= 127 11488
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 11486 11493
imp 11494 89
= 7 11482
imp 11496 89
all 11497
imp 11498 89
+ 11487 5
= 127 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 11499 11505
imp 11506 89
imp 11507 104
imp 11495 11508
all 11509
= 382 688
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 686 11515
imp 11516 89
= 382 835
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 834 11522
imp 11523 89
imp 11524 104
imp 11517 11525
all 11526
all 11527
all 11528
spec 848 5 2053
spec 11529 1 11530
spec 846 0 11531
spec 11510 17 11532
spec 11481 51 11533
mp 1329 11534 2053
mp 259 11535 2053
intro 11536
mp 1329 2053 2053
intro 11538
intro 11539
mp 1331 2053 11540
intro 11541
dne 11542
mp 1329 11537 11543
intro 11544
mp 450 2053 2053
intro 11546
intro 11547
mp 1331 2053 11548
intro 11549
dne 11550
mp 450 11545 11551
intro 11552
mp 1332 2053 2053
intro 11554
intro 11555
mp 1334 2053 11556
intro 11557
dne 11558
mp 1332 11553 11559
intro 11560
mp 1334 2053 11430
intro 11562
dne 11563
mp 259 11561 11564
intro 11565
mp 1335 11566 2053
mp 11455 2053 11567
intro 11568
gen 11569
mp 1337 2053 11570
intro 11571
dne 11572
mp 11454 2053 11573
intro 11574
gen 11575
mp 1340 2053 11576
intro 11577
dne 11578
intro 11579
gen 11580
mp 1344 11453 11581
intro 11582
mp 2054 2056 2053
mp 186 2053 11584
intro 11585
dne 11586
intro 11587
gen 11588
gen 11589
mp 1317 11583 11590
intro 11591
imp 447 1231
= 2 17
imp 11594 89
all 11595
imp 11596 89
= 1233 241
imp 333 1291
imp 11599 89
imp 11600 89
imp 11598 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11597 11615
imp 11616 89
imp 11593 11617
imp 11618 89
* 55 51
= 11620 1
+ 0 5
= 11622 5
+ 0 17
= 11624 17
= 11620 5
= 381 0
imp 11627 89
all 11628
imp 11629 89
imp 11630 1231
= 2 112
imp 11632 89
all 11633
imp 11634 89
= 1233 382
imp 1070 1291
imp 11637 89
imp 11638 89
imp 11636 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11635 11653
imp 11654 89
imp 11631 11655
imp 11656 89
imp 11626 11657
imp 1402 11658
imp 462 11659
imp 1437 11660
imp 11625 11661
= 1233 112
= 343 0
imp 11664 89
all 11665
imp 11666 89
imp 11667 1231
= 2 127
imp 11669 89
all 11670
imp 11671 89
= 1233 344
imp 1796 1291
imp 11674 89
imp 11675 89
imp 11673 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11672 11690
imp 11691 89
imp 11668 11692
imp 11693 89
imp 1284 11694
imp 410 11695
imp 1282 11696
imp 5372 11697
imp 11663 11698
all 11699
+ 0 127
= 11701 127
= 304 0
imp 11703 89
all 11704
imp 11705 89
imp 11706 1231
= 1233 305
imp 1503 1291
imp 11709 89
imp 11710 89
imp 11708 11711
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
imp 2229 11725
imp 11726 89
imp 11707 11727
imp 11728 89
imp 1284 11729
imp 2213 11730
imp 1282 11731
imp 1258 11732
imp 11702 11733
all 11734
all 11735
= 2404 0
imp 11737 89
all 11738
imp 11739 89
imp 11740 1231
= 2 382
imp 11742 89
all 11743
imp 11744 89
= 1233 334
imp 2727 1291
imp 11747 89
imp 11748 89
imp 11746 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11745 11763
imp 11764 89
imp 11741 11765
imp 11766 89
imp 1284 11767
imp 410 11768
imp 1282 11769
imp 333 11770
imp 11598 11771
all 11772
all 11773
all 11774
= 1097 0
imp 11776 89
all 11777
imp 11778 89
imp 11779 1102
= 2 344
imp 11781 89
all 11782
imp 11783 89
= 1233 260
imp 1282 1190
imp 11786 89
imp 11787 89
imp 1147 11788
imp 11789 89
imp 11790 89
imp 11785 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11784 11805
imp 11806 89
imp 11780 11807
imp 11808 89
imp 1096 11809
imp 410 11810
imp 1282 11811
imp 1070 11812
imp 11636 11813
all 11814
all 11815
all 11816
all 11817
spec 5587 0 5588
spec 11818 51 11819
spec 11775 5 11820
spec 11736 1 11821
spec 11700 51 11822
spec 11662 1 11823
spec 3 5 2053
mp 11623 11824 11825
mp 987 11826 2053
mp 462 11827 2053
mp 987 11828 2053
* 245 51
= 11830 1
= 11830 52
refl 11620
law 11833
subst 11832 55 1 9700 11834
subst 11831 52 1 5604 11835
mp 11621 11829 11836
mp 11619 2053 11837
intro 11838
gen 11839
mp 1030 5300 11840
intro 11841
dne 11842
gen 11843
mp 1313 11592 11844
intro 11845
spec 181 382 2053
= 2305 5
imp 11848 89
all 11849
imp 11850 89
= 2298 5
imp 11852 89
all 11853
imp 11854 89
imp 11851 11855
imp 2302 11856
= 2436 17
imp 11858 89
all 11859
imp 11860 89
= 2436 5
imp 11862 89
all 11863
imp 11864 89
imp 108 11865
imp 11861 11866
all 11867
spec 125 383 2053
spec 11868 241 11869
spec 11857 382 11870
mp 1101 11871 2053
mp 1108 11872 10333
mp 5507 11847 11873
intro 11874
dne 11875
intro 11876
mp 1103 2053 11877
imp 2775 4326
imp 11879 89
imp 11880 89
imp 2751 11881
imp 11882 89
imp 11883 89
imp 2727 11884
imp 11885 89
imp 11886 89
imp 2703 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
spec 1208 112 2053
imp 2591 89
imp 2589 11900
imp 11901 89
imp 11902 89
imp 1538 11903
imp 11904 89
imp 11905 89
imp 2565 11906
imp 11907 89
imp 11908 89
imp 2541 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
spec 11896 17 2053
imp 2430 89
imp 2213 11919
imp 11920 89
imp 11921 89
imp 1070 11922
imp 11923 89
imp 11924 89
imp 2428 11925
imp 11926 89
imp 11927 89
imp 2403 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
spec 11915 5 2053
spec 11931 1 2053
mp 1034 2053 2053
mp 1070 2053 2053
mp 1094 2053 2053
mp 1096 10672 2053
intro 11939
mp 1617 11938 11940
intro 11941
mp 1734 11937 11942
intro 11943
mp 1737 11936 11944
intro 11945
mp 1740 11935 11946
intro 11947
mp 11933 11934 11948
intro 11949
mp 11917 11918 11950
intro 11951
mp 11898 11899 11952
intro 11953
intro 11954
mp 1211 11878 11955
intro 11956
intro 11957
intro 11958
intro 11959
intro 11960
intro 11961
gen 11962
gen 11963
gen 11964
gen 11965
gen 11966
gen 11967
gen 11968
mp 1226 11846 11969
intro 11970
imp 1368 89
all 11972
imp 11973 89
imp 1031 11974
all 11975
imp 1341 89
all 11977
imp 11978 89
ind 1031
spec 11977 51 2053
mp 462 11981 2053
intro 11982
mp 11979 11980 11983
imp 6515 89
all 11985
imp 11986 89
spec 11985 58 2053
* 303 112
s 11989
+ 11990 1
= 11991 6490
imp 11992 89
all 11993
imp 11994 89
+ 6495 11989
= 17 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11995 12001
imp 12002 89
imp 12003 89
imp 6488 12004
imp 12005 89
imp 12006 89
imp 259 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 1402 12015
spec 1027 5 2053
spec 12016 1 12017
mp 987 12018 2053
mp 1025 11988 12019
intro 12020
mp 11987 2053 12021
intro 12022
gen 12023
mp 1030 2053 12024
intro 12025
dne 12026
intro 12027
gen 12028
mp 11976 11984 12029
mp 1032 11971 12030
intro 12031
* 303 127
s 12033
+ 12034 1
= 12035 6490
imp 12036 89
all 12037
imp 12038 89
+ 6495 12033
= 17 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12039 12045
imp 12046 89
imp 12047 89
imp 6488 12048
imp 12049 89
imp 12050 89
imp 259 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
* 383 241
s 12060
+ 12061 1
= 12062 10824
imp 12063 89
all 12064
imp 12065 89
+ 10829 12060
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12066 12072
imp 12073 89
imp 12074 89
imp 10822 12075
imp 12076 89
imp 12077 89
imp 259 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
= 7 607
imp 12087 89
all 12088
imp 12089 89
* 1 607
+ 12091 5
= 382 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 12090 12097
imp 12098 89
imp 12099 279
imp 10819 12100
all 12101
all 12102
imp 12103 89
imp 12074 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 752 279
imp 10894 12112
all 12113
all 12114
imp 12115 89
imp 10912 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
* 380 17
= 334 908
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 906 12130
imp 12131 89
imp 12132 279
imp 900 12133
all 12134
all 12135
imp 12136 89
imp 896 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
all 12145
all 12146
spec 931 5 2053
spec 12147 1 12148
spec 929 380 12149
spec 12124 12125 12150
* 345 382
s 12152
+ 12153 1
= 12154 10899
imp 12155 89
all 12156
imp 12157 89
+ 10904 12152
= 17 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12158 12164
imp 12165 89
imp 12166 89
imp 10897 12167
imp 12168 89
imp 12169 89
imp 259 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
* 306 344
s 12179
+ 12180 1
= 12181 4115
imp 12182 89
all 12183
imp 12184 89
+ 4120 12179
= 17 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12185 12191
imp 12192 89
imp 12193 89
imp 4113 12194
imp 12195 89
imp 12196 89
imp 259 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
= 112 252
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 250 12210
imp 12211 89
= 241 291
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 289 12217
imp 12218 89
imp 11031 12219
imp 10894 12220
all 12221
all 12222
= 112 12159
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 12158 12228
imp 12229 89
imp 12230 89
imp 12223 12231
imp 12232 89
imp 12233 89
imp 12212 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
spec 12203 5 2053
spec 12237 1 2053
= 244 11482
imp 12242 89
all 12243
imp 12244 89
+ 11487 51
= 127 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12245 12251
imp 12252 89
= 463 383
imp 12254 89
all 12255
imp 12256 89
= 463 345
imp 12258 89
all 12259
imp 12260 89
* 51 127
s 12262
= 7 12263
imp 12264 89
all 12265
imp 12266 89
* 1 12263
+ 12268 5
= 241 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12267 12274
imp 12275 89
imp 12276 11479
imp 12261 12277
spec 12102 0 2053
spec 12278 51 12279
spec 467 241 2053
mp 12257 12280 12281
mp 12253 12282 2053
mp 259 2053 12283
= 5 344
imp 12285 89
* 283 241
s 12287
= 282 12288
imp 12289 89
all 12290
imp 12291 89
* 1 12288
+ 12293 280
= 382 12294
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 12292 12299
imp 12300 89
= 4096 306
imp 12302 89
all 12303
imp 12304 89
= 3135 1043
imp 12306 89
all 12307
imp 12308 89
* 3134 382
s 12310
= 7 12311
imp 12312 89
all 12313
imp 12314 89
* 1 12311
+ 12316 5
= 344 12317
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 12315 12322
imp 12323 89
* 3134 127
s 12325
= 7 12326
imp 12327 89
all 12328
imp 12329 89
* 1 12326
+ 12331 5
= 241 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12330 12337
imp 12338 89
imp 12324 12339
imp 12309 12340
imp 915 12099
imp 4110 12342
all 12343
spec 12344 6 2053
spec 12341 58 12345
= 3135 6
imp 12347 89
all 12348
imp 12349 89
imp 2161 12350
spec 175 6 2053
spec 12351 344 12352
mp 376 12353 2053
mp 12305 12346 12354
= 381 334
imp 12356 89
all 12357
imp 12358 89
* 380 382
s 12360
= 7 12361
imp 12362 89
all 12363
imp 12364 89
* 1 12361
+ 12366 5
= 344 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12365 12372
imp 12373 89
= 11147 12311
imp 12375 89
all 12376
imp 12377 89
+ 12316 10607
= 344 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 12378 12384
imp 12385 89
imp 12374 12386
imp 12359 12387
* 283 344
s 12389
= 282 12390
imp 12391 89
all 12392
imp 12393 89
* 1 12390
+ 12395 280
= 305 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12394 12401
imp 12402 89
imp 915 12403
imp 264 12404
all 12405
spec 12406 5 2053
spec 12388 1 12407
mp 376 12408 2053
all 12344
imp 1917 948
all 12411
all 12412
= 381 1043
imp 12414 89
all 12415
imp 12416 89
imp 842 12374
imp 12417 12418
imp 12413 12419
* 168 334
s 12421
= 7 12422
imp 12423 89
all 12424
imp 12425 89
* 1 12422
+ 12427 5
= 260 12428
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 12426 12433
imp 12434 89
imp 12435 915
imp 1583 12436
all 12437
all 12438
imp 12099 915
imp 4110 12440
imp 12439 12441
all 12442
* 168 260
s 12444
= 7 12445
imp 12446 89
all 12447
imp 12448 89
* 1 12445
+ 12450 5
= 1035 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12449 12456
imp 12457 89
imp 12458 947
imp 737 12459
all 12460
all 12461
imp 752 947
imp 955 12463
imp 12462 12464
all 12465
all 12466
* 168 1035
s 12468
= 7 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 5
= 1156 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
= 260 745
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 743 12487
imp 12488 89
imp 12482 12489
imp 737 12490
all 12491
all 12492
= 305 861
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 859 12498
imp 12499 89
imp 12500 12435
imp 955 12501
imp 12493 12502
all 12503
all 12504
all 12505
* 168 1156
s 12507
= 7 12508
imp 12509 89
all 12510
imp 12511 89
* 1 12508
+ 12513 5
= 1119 12514
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 12512 12519
imp 12520 89
imp 12521 752
imp 737 12522
all 12523
all 12524
imp 962 12458
imp 955 12526
imp 12525 12527
all 12528
all 12529
all 12530
all 12531
= 1148 940
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 938 12537
imp 12538 89
imp 12539 752
imp 737 12540
all 12541
all 12542
= 1156 745
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 743 12548
imp 12549 89
imp 962 12550
imp 955 12551
imp 12543 12552
all 12553
all 12554
all 12555
all 12556
all 12557
spec 971 241 2053
spec 12558 127 12559
spec 12532 112 12560
spec 12506 17 12561
spec 12467 345 12562
spec 12443 5 12563
spec 12420 1 12564
mp 12410 12565 2053
mp 10819 12566 2053
mp 279 12567 2053
mp 12099 12409 12568
mp 12301 12355 12569
intro 12570
= 25 305
imp 12572 89
all 12573
imp 12574 89
imp 4965 89
imp 12576 2161
imp 121 12577
spec 210 5 2053
spec 12578 344 12579
= 381 6
imp 12581 89
all 12582
imp 12583 89
imp 12584 121
spec 499 5 2053
spec 12585 344 12586
mp 10819 12587 2053
mp 12575 12580 12588
mp 12286 12589 2053
mp 376 12571 12590
mp 298 2053 12591
intro 12592
* 6 17
s 12594
+ 12595 1
s 6
* 12597 127
s 12598
= 12596 12599
imp 12600 89
all 12601
imp 12602 89
* 1 12599
+ 12604 12594
= 241 12605
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 12603 12610
imp 12611 89
subst 4855 5 344 2053 5117
+ 1045 1
* 1921 127
s 12615
= 12614 12616
imp 12617 89
all 12618
imp 12619 89
* 1 12616
+ 12621 1044
= 241 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12620 12627
imp 12628 89
= 7 6679
imp 12630 89
all 12631
imp 12632 89
* 1 6679
+ 12634 5
= 127 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
= 1097 6679
imp 12643 89
all 12644
imp 12645 89
+ 12634 344
= 127 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12646 12652
imp 12653 89
= 2298 6706
imp 12655 89
all 12656
imp 12657 89
* 1 6706
+ 12659 305
= 241 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12658 12665
imp 12666 89
= 7 6706
imp 12668 89
all 12669
imp 12670 89
+ 12659 5
= 241 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12671 12677
imp 12678 89
imp 12679 10417
imp 12667 12680
= 169 6733
imp 12682 89
all 12683
imp 12684 89
* 1 6733
+ 12686 17
= 382 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12685 12692
imp 12693 89
= 7 6733
imp 12695 89
all 12696
imp 12697 89
+ 12686 5
= 382 12699
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12698 12704
imp 12705 89
imp 12706 104
imp 12694 12707
all 12708
= 169 12361
imp 12710 89
all 12711
imp 12712 89
+ 12366 17
= 344 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12713 12719
imp 12720 89
imp 12374 104
imp 12721 12722
all 12723
all 12724
= 305 688
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 686 12730
imp 12731 89
= 305 835
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 834 12737
imp 12738 89
imp 12739 104
imp 12732 12740
all 12741
all 12742
all 12743
spec 848 112 2053
spec 12744 17 12745
spec 12725 344 12746
spec 12709 382 12747
spec 12681 1 12748
* 306 241
s 12750
= 1097 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 344
= 382 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
= 2298 306
imp 12765 89
all 12766
imp 12767 89
= 2436 1043
imp 12769 89
all 12770
imp 12771 89
* 1043 382
s 12773
= 7 12774
imp 12775 89
all 12776
imp 12777 89
* 1 12774
+ 12779 5
= 344 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12778 12785
imp 12786 89
imp 12787 12679
imp 12772 12788
spec 12344 344 2053
spec 12789 382 12790
spec 92 345 2053
mp 12768 12791 12792
mp 12764 12793 2053
mp 12654 12749 12794
= 169 651
imp 12796 89
all 12797
imp 12798 89
* 1 651
+ 12800 17
= 241 12801
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 12799 12806
imp 12807 89
subst 12808 5 344 2053 2053
mp 12642 12795 12809
subst 12629 382 1 12810 2053
subst 12612 344 5 12613 12811
mp 298 2053 12812
intro 12813
mp 12286 12593 12814
intro 12815
dne 12816
intro 12817
intro 12818
gen 12819
gen 12820
mp 10822 2053 12821
mp 12074 12822 2053
intro 12823
mp 12077 12284 12824
intro 12825
mp 12080 12241 12826
intro 12827
mp 12239 12240 12828
intro 12829
intro 12830
mp 12103 2053 2053
intro 12832
intro 12833
mp 12105 2053 12834
intro 12835
dne 12836
mp 12103 12831 12837
intro 12838
mp 12074 2053 2053
intro 12840
intro 12841
mp 12105 2053 12842
intro 12843
dne 12844
mp 12074 12839 12845
intro 12846
mp 12106 12847 2053
mp 12205 2053 12848
intro 12849
gen 12850
mp 12108 2053 12851
intro 12852
dne 12853
mp 12178 2053 12854
intro 12855
gen 12856
mp 12111 12151 12857
intro 12858
dne 12859
intro 12860
mp 896 2053 2053
intro 12862
intro 12863
mp 977 2053 12864
intro 12865
dne 12866
mp 896 12861 12867
intro 12868
mp 975 2053 2053
intro 12870
intro 12871
mp 977 2053 12872
intro 12873
dne 12874
mp 975 12869 12875
intro 12876
mp 978 2053 2053
intro 12878
intro 12879
mp 980 2053 12880
intro 12881
dne 12882
mp 978 12877 12883
intro 12884
mp 980 2053 11430
intro 12886
dne 12887
mp 259 12885 12888
intro 12889
mp 981 12890 2053
mp 12086 2053 12891
intro 12892
gen 12893
mp 983 2053 12894
intro 12895
dne 12896
mp 12059 2053 12897
intro 12898
gen 12899
mp 986 2053 12900
intro 12901
dne 12902
intro 12903
gen 12904
gen 12905
mp 1028 12032 12906
intro 12907
* 380 344
s 12909
= 7 12910
imp 12911 89
all 12912
imp 12913 89
* 1 12910
+ 12915 5
= 305 12916
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12914 12921
imp 12922 89
imp 12923 89
all 12924
imp 947 89
all 12926
imp 12927 89
= 260 272
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 270 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
all 12938
spec 566 382 2053
spec 12939 241 12940
spec 12928 5 12941
= 169 12910
imp 12943 89
all 12944
imp 12945 89
+ 12915 17
= 305 12947
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 12946 12952
imp 12953 89
* 342 305
s 12955
= 7 12956
imp 12957 89
all 12958
imp 12959 89
* 1 12956
+ 12961 5
= 334 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 12960 12967
imp 12968 89
* 342 382
s 12970
= 169 12971
imp 12972 89
all 12973
imp 12974 89
* 1 12971
+ 12976 17
= 344 12977
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 12975 12982
imp 12983 89
= 7 12971
imp 12985 89
all 12986
imp 12987 89
+ 12976 5
= 344 12989
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 12988 12994
imp 12995 89
imp 12996 104
imp 12984 12997
* 303 344
s 12999
= 169 13000
imp 13001 89
all 13002
imp 13003 89
* 1 13000
+ 13005 17
= 305 13006
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
imp 13004 13011
imp 13012 89
= 7 13000
imp 13014 89
all 13015
imp 13016 89
+ 13005 5
= 305 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 13017 13023
imp 13024 89
imp 13025 104
imp 13013 13026
all 13027
* 380 305
s 13029
= 169 13030
imp 13031 89
all 13032
imp 13033 89
* 1 13030
+ 13035 17
= 334 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 13034 13041
imp 13042 89
= 7 13030
imp 13044 89
all 13045
imp 13046 89
+ 13035 5
= 334 13048
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 13047 13053
imp 13054 89
imp 13055 104
imp 13043 13056
all 13057
all 13058
= 260 688
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
imp 686 13064
imp 13065 89
= 260 835
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 834 13071
imp 13072 89
imp 13073 104
imp 13066 13074
all 13075
all 13076
all 13077
spec 848 241 2053
spec 13078 127 13079
spec 13059 17 13080
spec 13028 1 13081
spec 12998 5 13082
imp 12969 12996
imp 1577 13084
imp 900 12436
all 13086
spec 13087 17 2053
spec 13085 1 13088
mp 1911 13089 2053
mp 12923 13090 2053
mp 11146 13083 13091
mp 11318 13092 2053
subst 12969 1 5 13093 2053
mp 12954 2053 13094
intro 13095
gen 13096
mp 12925 12942 13097
intro 13098
dne 13099
intro 13100
intro 13101
intro 13102
gen 13103
gen 13104
gen 13105
gen 13106
gen 13107
gen 13108
gen 13109
mp 972 12908 13110
intro 13111
imp 594 515
imp 476 13113
all 13114
+ 241 17
+ 13116 1
= 13117 5
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 13115 13122
imp 13123 89
imp 13124 89
imp 476 13125
imp 13126 89
imp 13127 89
all 13128
+ 1771 1
= 13130 5
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 518 13135
imp 13136 89
imp 13137 89
imp 476 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
spec 528 113 2053
spec 13143 5 13144
imp 947 279
imp 1372 13146
all 13147
all 13148
imp 13149 89
imp 1425 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 915 868
imp 900 13159
all 13160
all 13161
imp 13162 89
all 13163
= 3482 5
imp 13165 89
all 13166
imp 13167 89
imp 4231 515
imp 476 13169
all 13170
= 1104 5
imp 13172 89
all 13173
imp 13174 89
imp 947 868
imp 1372 13176
all 13177
all 13178
imp 13179 89
all 13180
imp 13181 89
imp 13175 13182
imp 13171 13183
imp 476 13184
imp 12435 868
imp 737 13186
all 13187
all 13188
imp 13189 89
all 13190
imp 13191 89
imp 11851 13192
imp 518 13193
imp 476 13194
all 13195
= 1035 745
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 743 13201
imp 13202 89
imp 13203 868
imp 737 13204
all 13205
all 13206
imp 13207 89
all 13208
imp 13209 89
imp 11192 13210
imp 518 13211
imp 476 13212
all 13213
all 13214
spec 881 127 2053
spec 13215 112 13216
spec 13196 17 13217
spec 13185 1 13218
mp 476 13219 2053
mp 13115 13220 2053
= 3482 13116
imp 13222 89
all 13223
imp 13224 89
= 1104 1771
imp 13226 89
all 13227
imp 13228 89
imp 13134 13175
imp 13229 13230
= 2305 17
imp 13232 89
all 13233
imp 13234 89
imp 108 11851
imp 13235 13236
all 13237
spec 125 127 2053
spec 13238 7993 13239
spec 13231 1 13240
= 7993 7993
spec 13223 5 2053
refl 7993
law 13244
mp 13242 13243 13245
intro 13246
mp 13225 13241 13247
mp 13121 13248 2053
mp 13168 13221 13249
imp 12435 279
imp 376 13251
all 13252
all 13253
imp 13254 89
imp 5360 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
= 343 11990
imp 13264 89
all 13265
imp 13266 89
* 1 11990
+ 13268 127
= 5 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13267 13274
imp 13275 89
= 127 12092
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 12090 13281
imp 13282 89
= 112 12092
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
imp 12090 13288
imp 13289 89
imp 13283 13290
imp 1372 13291
all 13292
all 13293
imp 13294 89
imp 13276 13295
imp 13296 89
imp 13297 89
all 13298
imp 4231 642
imp 476 13300
all 13301
= 8 382
imp 13303 89
all 13304
imp 13305 89
imp 13306 723
imp 476 13307
all 13308
* 383 127
s 13310
= 169 13311
imp 13312 89
all 13313
imp 13314 89
* 1 13311
+ 13316 17
= 5 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13315 13322
imp 13323 89
= 241 745
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 743 13329
imp 13330 89
imp 13331 759
imp 376 13332
all 13333
all 13334
imp 13335 89
imp 13324 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 511 13341
imp 13309 13342
imp 719 13343
imp 511 598
imp 476 13345
all 13346
= 5 11311
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 11310 13352
imp 13353 89
= 382 908
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 906 13359
imp 13360 89
= 112 908
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 906 13366
imp 13367 89
imp 13361 13368
imp 737 13369
all 13370
all 13371
imp 13372 89
imp 13354 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 594 13378
imp 13347 13379
imp 590 13380
all 13381
spec 775 1 2053
spec 774 5 13383
spec 13382 112 13384
spec 13344 17 13385
mp 472 13386 2053
mp 13302 13387 2053
= 13130 17
imp 13389 89
all 13390
imp 13391 89
= 113 1771
imp 13393 89
all 13394
imp 13395 89
= 128 4396
imp 13397 89
all 13398
imp 13399 89
+ 4396 1
= 13401 5
imp 13402 89
all 13403
imp 13404 89
imp 13405 853
imp 13400 13406
= 3482 17
imp 13408 89
all 13409
imp 13410 89
imp 108 13168
imp 13411 13412
all 13413
spec 125 17 2053
spec 13414 13116 13415
spec 13407 5 13416
+ 17 241
= 13418 13116
spec 13394 241 2053
+ 1 112
= 113 13421
spec 15 17 2053
spec 13422 241 13423
mp 13419 13420 13424
intro 13425
mp 13396 13417 13426
mp 13392 13427 2053
mp 117 13388 13428
= 2404 347
imp 13430 89
all 13431
imp 13432 89
+ 352 382
= 17 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 13433 13439
imp 13440 89
imp 12458 279
imp 338 13442
all 13443
all 13444
imp 13445 89
imp 13441 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
spec 13452 1 2053
imp 947 13290
imp 1372 13456
all 13457
all 13458
imp 13459 89
imp 13276 13460
imp 13461 89
spec 13258 17 2053
mp 13276 2053 2053
= 241 12367
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 12365 13469
imp 13470 89
= 127 12367
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 12365 13476
imp 13477 89
imp 13471 13478
imp 3972 13479
= 241 908
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 906 13485
imp 13486 89
imp 13361 13487
imp 338 13488
all 13489
spec 13490 5 2053
spec 13480 1 13491
mp 1372 13492 2053
* 380 334
s 13494
= 7 13495
imp 13496 89
all 13497
imp 13498 89
* 1 13495
+ 13500 5
= 260 13501
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 13499 13506
imp 13507 89
imp 13508 13471
imp 3972 13509
imp 12458 13361
imp 338 13511
all 13512
spec 13513 5 2053
spec 13510 1 13514
mp 1372 13515 2053
mp 947 13516 2053
mp 13283 13493 13517
intro 13518
intro 13519
gen 13520
gen 13521
mp 13459 13464 13522
intro 13523
mp 13462 13463 13524
intro 13525
mp 13260 13455 13526
intro 13527
intro 13528
mp 13294 2053 2053
intro 13530
intro 13531
mp 13296 2053 13532
intro 13533
dne 13534
mp 13294 13529 13535
intro 13536
intro 13464
intro 13538
mp 13296 2053 13539
intro 13540
dne 13541
mp 13276 13537 13542
intro 13543
mp 13297 13544 2053
mp 13454 2053 13545
intro 13546
gen 13547
mp 13299 13429 13548
intro 13549
dne 13550
mp 13263 2053 13551
intro 13552
gen 13553
mp 13164 13250 13554
intro 13555
dne 13556
intro 13557
mp 13121 2053 2053
intro 13559
intro 13560
mp 13123 2053 13561
intro 13562
dne 13563
mp 13121 13558 13564
intro 13565
mp 13115 2053 2053
intro 13567
intro 13568
mp 13123 2053 13569
intro 13570
dne 13571
mp 13115 13566 13572
intro 13573
mp 13124 2053 2053
intro 13575
intro 13576
mp 13126 2053 13577
intro 13578
dne 13579
mp 13124 13574 13580
intro 13581
mp 476 2053 2053
intro 13583
intro 13584
mp 13126 2053 13585
intro 13586
dne 13587
mp 476 13582 13588
intro 13589
mp 13127 13590 2053
mp 13158 2053 13591
intro 13592
gen 13593
mp 13129 13145 13594
intro 13595
dne 13596
gen 13597
gen 13598
gen 13599
gen 13600
mp 932 13112 13601
intro 13602
= 169 127
imp 13604 89
all 13605
imp 13606 89
imp 915 13290
imp 13607 13608
all 13609
all 13610
imp 13611 89
all 13612
imp 13613 89
imp 511 13614
all 13615
spec 13615 5 2053
spec 92 5 2053
mp 5309 13617 13618
intro 13619
= 169 342
imp 13621 89
all 13622
imp 13623 89
imp 13624 13608
all 13625
all 13626
imp 13627 89
all 13628
imp 13629 89
imp 649 13630
imp 13615 13631
all 13632
imp 447 869
all 13634
all 13635
imp 13636 89
all 13637
imp 13638 89
imp 11597 13639
ind 13615
= 0 272
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 270 13646
imp 13647 89
imp 12099 13648
imp 447 13649
all 13650
all 13651
spec 13637 0 2053
spec 181 5 2053
imp 97 2161
imp 11630 13655
spec 11197 0 11198
spec 13656 5 13657
mp 447 13658 2053
spec 97 5 2053
mp 11597 13659 13660
mp 5304 13654 13661
intro 13662
dne 13663
intro 13664
intro 13665
gen 13666
gen 13667
mp 13652 13653 13668
intro 13669
intro 13670
mp 13640 13641 13671
mp 511 2053 2053
= 169 303
imp 13674 89
all 13675
imp 13676 89
imp 947 759
imp 13677 13678
all 13679
all 13680
imp 13681 89
all 13682
imp 13683 89
imp 12374 89
all 13685
imp 915 89
all 13687
imp 13688 89
= 334 272
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 270 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
all 13699
spec 566 241 2053
spec 13700 127 13701
spec 13689 5 13702
imp 12435 13368
imp 991 13704
all 13705
all 13706
imp 13707 89
all 13708
imp 13709 89
* 342 241
s 13711
= 169 13712
imp 13713 89
all 13714
imp 13715 89
* 1 13712
+ 13717 17
= 5 13718
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
imp 13716 13723
imp 13724 89
imp 13487 13368
imp 900 13726
all 13727
all 13728
imp 13729 89
imp 13725 13730
imp 13731 89
imp 13732 89
all 13733
= 59 382
imp 13735 89
all 13736
imp 13737 89
imp 4231 13738
imp 476 13739
all 13740
* 303 382
s 13742
= 169 13743
imp 13744 89
all 13745
imp 13746 89
* 1 13743
+ 13748 17
= 5 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13747 13754
imp 13755 89
= 382 940
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 938 13761
imp 13762 89
= 112 940
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 938 13768
imp 13769 89
imp 13763 13770
imp 1372 13771
all 13772
all 13773
imp 13774 89
imp 13756 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 4231 13780
imp 13741 13781
imp 2223 13782
= 463 382
imp 13784 89
all 13785
imp 13786 89
= 59 344
imp 13788 89
all 13789
imp 13790 89
imp 511 13791
imp 476 13792
all 13793
= 5 12947
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 12946 13799
imp 13800 89
= 344 12428
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 12426 13806
imp 13807 89
= 112 12428
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 12426 13813
imp 13814 89
imp 13808 13815
imp 737 13816
all 13817
all 13818
imp 13819 89
imp 13801 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13306 13825
imp 13794 13826
imp 13787 13827
all 13828
= 305 745
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 743 13834
imp 13835 89
imp 13836 759
imp 737 13837
all 13838
all 13839
imp 13840 89
imp 733 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 511 13846
imp 726 13847
imp 719 13848
all 13849
all 13850
spec 775 5 2053
spec 13851 112 13852
spec 13829 17 13853
spec 13783 1 13854
mp 590 13855 2053
= 8 344
imp 13857 89
all 13858
imp 13859 89
imp 13860 13738
imp 476 13861
spec 13862 1 2053
mp 476 13863 2053
imp 13168 108
imp 2103 13865
spec 125 1 2053
spec 124 112 13867
spec 13866 241 13868
mp 594 13869 2053
mp 3662 13870 2053
mp 13306 13864 13871
intro 13872
intro 13873
gen 13874
mp 601 13856 13875
= 2305 127
imp 13877 89
all 13878
imp 13879 89
imp 11192 108
imp 12575 13881
spec 124 382 13867
spec 13882 112 13883
* 342 344
s 13885
= 7 13886
imp 13887 89
all 13888
imp 13889 89
* 1 13886
+ 13891 5
= 305 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13890 13897
imp 13898 89
= 8 305
imp 13900 89
all 13901
imp 13902 89
imp 13899 13903
= 8 334
imp 13905 89
all 13906
imp 13907 89
imp 947 13908
all 13909
= 8 260
imp 13911 89
all 13912
imp 13913 89
imp 12935 13914
all 13915
all 13916
spec 780 382 2053
spec 13917 241 13918
spec 13910 17 13919
spec 13904 1 13920
mp 12374 13921 2053
mp 13860 13884 13922
mp 13880 13923 2053
mp 594 13876 13924
imp 12458 13770
imp 6485 13926
all 13927
all 13928
imp 13929 89
all 13930
imp 13931 89
spec 13930 1 2053
= 5 241
imp 13934 89
= 381 344
imp 13936 89
all 13937
imp 13938 89
= 382 13048
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 13047 13944
imp 13945 89
= 127 13048
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13047 13951
imp 13952 89
imp 13946 13953
imp 13939 13954
= 241 12428
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 12426 13960
imp 13961 89
imp 13808 13962
imp 376 13963
all 13964
spec 13965 5 2053
spec 13955 1 13966
mp 900 13967 2053
* 380 260
s 13969
= 7 13970
imp 13971 89
all 13972
imp 13973 89
* 1 13970
+ 13975 5
= 1035 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13974 13981
imp 13982 89
imp 13983 13946
imp 13939 13984
imp 12482 13808
imp 376 13986
all 13987
spec 13988 5 2053
spec 13985 1 13989
mp 900 13990 2053
mp 12435 13991 2053
mp 13487 13968 13992
intro 13993
spec 12578 241 12579
spec 12585 241 12586
mp 991 13996 2053
mp 3448 13995 13997
mp 13935 13998 2053
mp 900 13994 13999
mp 13368 2053 14000
intro 14001
* 6 305
s 14003
= 169 14004
imp 14005 89
all 14006
imp 14007 89
* 1 14004
+ 14009 17
= 127 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 14008 14015
imp 14016 89
subst 4855 5 241 2053 5117
* 383 334
s 14019
= 7 14020
imp 14021 89
all 14022
imp 14023 89
* 1 14020
+ 14025 5
= 260 14026
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 14024 14031
imp 14032 89
* 345 305
s 14034
= 7 14035
imp 14036 89
all 14037
imp 14038 89
* 1 14035
+ 14040 5
= 127 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14039 14046
imp 14047 89
= 343 14020
imp 14049 89
all 14050
imp 14051 89
+ 14025 127
= 260 14053
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 14052 14058
imp 14059 89
* 345 260
s 14061
= 304 14062
imp 14063 89
all 14064
imp 14065 89
* 1 14062
+ 14067 241
= 1035 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14066 14073
imp 14074 89
= 7 14062
imp 14076 89
all 14077
imp 14078 89
+ 14067 5
= 1035 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 14087 5682
imp 14075 14088
* 306 1035
s 14090
= 169 14091
imp 14092 89
all 14093
imp 14094 89
* 1 14091
+ 14096 17
= 1156 14097
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14095 14102
imp 14103 89
= 7 14091
imp 14105 89
all 14106
imp 14107 89
+ 14096 5
= 1156 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14108 14114
imp 14115 89
imp 14116 104
imp 14104 14117
all 14118
* 380 1156
s 14120
= 169 14121
imp 14122 89
all 14123
imp 14124 89
* 1 14121
+ 14126 17
= 1119 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14125 14132
imp 14133 89
= 7 14121
imp 14135 89
all 14136
imp 14137 89
+ 14126 5
= 1119 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14138 14144
imp 14145 89
imp 14146 104
imp 14134 14147
all 14148
all 14149
= 1148 688
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 686 14155
imp 14156 89
= 1148 835
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 834 14162
imp 14163 89
imp 14164 104
imp 14157 14165
all 14166
all 14167
all 14168
spec 848 334 2053
spec 14169 305 14170
spec 14150 241 14171
spec 14119 112 14172
spec 14089 1 14173
mp 14060 14174 2053
mp 14033 14175 2053
subst 14048 112 1 14176 2053
intro 14177
* 6 260
s 14179
= 169 14180
imp 14181 89
all 14182
imp 14183 89
* 1 14180
+ 14185 17
= 1035 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14184 14191
imp 14192 89
subst 10457 241 5 14018 10518
subst 14193 5 241 14194 2053
mp 14033 14178 14195
subst 14017 241 5 14018 14196
mp 13368 2053 14197
intro 14198
mp 13935 14002 14199
intro 14200
dne 14201
intro 14202
intro 14203
gen 14204
gen 14205
mp 13707 13933 14206
intro 14207
intro 14208
mp 13729 2053 2053
intro 14210
intro 14211
mp 13731 2053 14212
intro 14213
dne 14214
mp 13729 14209 14215
intro 14216
mp 13725 2053 2053
intro 14218
intro 14219
mp 13731 2053 14220
intro 14221
dne 14222
mp 13725 14217 14223
intro 14224
mp 13732 14225 2053
mp 13932 2053 14226
intro 14227
gen 14228
mp 13734 13925 14229
intro 14230
dne 14231
mp 13710 2053 14232
intro 14233
gen 14234
mp 13686 13703 14235
intro 14236
dne 14237
mp 13684 2053 14238
intro 14239
gen 14240
mp 13613 13673 14241
intro 14242
dne 14243
intro 14244
= 25 168
imp 14246 89
all 14247
imp 14248 89
imp 186 108
imp 14249 14250
spec 124 193 13867
spec 14251 17 14252
spec 102 1 2053
mp 102 14253 14254
mp 649 14255 2053
mp 511 14245 14256
intro 14257
intro 14258
gen 14259
mp 13633 13672 14260
mp 13616 13620 14261
intro 14262
intro 14263
intro 14264
gen 14265
gen 14266
gen 14267
gen 14268
mp 882 13603 14269
intro 14270
+ 696 5
= 14272 241
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 834 14277
imp 14278 89
+ 696 17
= 14280 241
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 686 14285
imp 14286 89
= 381 13712
imp 14288 89
all 14289
imp 14290 89
* 13712 1
+ 14292 112
= 14293 382
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14291 14298
imp 14299 89
= 7 13712
imp 14301 89
all 14302
imp 14303 89
+ 14292 5
= 14305 382
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 14304 14310
imp 14311 89
imp 14312 4965
imp 14300 14313
* 13743 1
+ 14315 17
= 14316 344
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 13747 14321
imp 14322 89
= 7 13743
imp 14324 89
all 14325
imp 14326 89
+ 14315 5
= 14328 344
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14327 14333
imp 14334 89
imp 14335 104
imp 14323 14336
all 14337
= 805 305
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 804 14343
imp 14344 89
= 535 305
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
imp 533 14350
imp 14351 89
imp 14352 104
imp 14345 14353
all 14354
all 14355
spec 824 127 2053
spec 14356 265 14357
spec 14338 5 14358
spec 14314 1 14359
+ 13717 5
= 382 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 14304 14366
imp 14367 89
imp 14368 14312
* 739 1
+ 14370 5
= 14371 344
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 743 14376
imp 14377 89
imp 752 14378
all 14379
= 305 272
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 270 14385
imp 14386 89
= 549 305
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 270 14392
imp 14393 89
imp 14387 14394
all 14395
all 14396
spec 829 127 2053
spec 14397 112 14398
spec 14380 17 14399
spec 14369 5 14400
mp 695 14401 2053
mp 14287 14360 14402
spec 14369 1 14400
mp 842 14404 2053
mp 14279 14403 14405
intro 14406
intro 14407
gen 14408
gen 14409
gen 14410
gen 14411
gen 14412
mp 849 14271 14413
intro 14414
mp 270 2053 2053
intro 14416
intro 14417
mp 278 2053 14418
intro 14419
dne 14420
mp 270 2053 14421
mp 276 2053 2053
intro 14423
intro 14424
mp 278 2053 14425
intro 14426
dne 14427
spec 14282 1 2053
* 654 5
+ 14430 17
= 14431 1
subst 2276 127 272 2053 2278
= 14431 42
= 696 687
spec 66 266 2053
spec 14435 1 14436
refl 549
law 14438
subst 14434 548 271 14437 14439
subst 14432 272 127 14433 14440
mp 550 14429 14441
intro 14442
mp 14284 2053 14443
intro 14444
gen 14445
mp 275 14428 14446
intro 14447
dne 14448
mp 553 14422 14449
intro 14450
intro 14451
gen 14452
gen 14453
gen 14454
gen 14455
mp 830 14415 14456
intro 14457
imp 791 89
all 14459
+ 786 17
= 787 14461
= 10636 13421
imp 14463 5623
spec 10644 17 10645
spec 14464 786 14465
+ 7833 127
= 14467 1
+ 6673 112
+ 7833 112
= 14469 14470
imp 511 4965
imp 121 14472
spec 214 5 2053
spec 14473 1 14474
= 381 303
imp 14476 89
all 14477
imp 14478 89
+ 1376 112
= 14480 382
+ 6673 127
= 14482 382
imp 14483 204
imp 14481 14484
imp 3732 14485
+ 384 127
= 14487 344
+ 8232 241
= 14489 344
imp 14490 204
imp 14488 14491
imp 3869 14492
all 14493
= 2404 306
imp 14495 89
all 14496
imp 14497 89
+ 346 241
= 14499 305
+ 8076 17
= 14501 305
imp 14502 204
imp 14500 14503
imp 14498 14504
all 14505
all 14506
+ 307 112
= 14508 334
* 306 1
+ 14510 17
= 14511 334
imp 14512 204
imp 14509 14513
imp 4751 14514
all 14515
all 14516
all 14517
= 787 260
= 790 260
imp 14520 204
imp 14519 14521
imp 785 14522
all 14523
all 14524
all 14525
all 14526
spec 799 241 2053
spec 14527 127 14528
spec 14518 17 14529
spec 14507 112 14530
spec 14494 1 14531
spec 14486 5 14532
mp 14479 14533 2053
mp 791 14534 2053
mp 788 14535 2053
mp 108 14475 14536
= 14467 382
= 14469 382
imp 14539 511
imp 14538 14540
imp 4394 14541
+ 384 241
= 14543 344
+ 8232 127
= 14545 344
imp 14546 204
imp 14544 14547
imp 4524 14548
all 14549
+ 346 382
= 14551 305
imp 14552 14503
imp 4648 14553
all 14554
all 14555
spec 14518 112 14529
spec 14556 17 14557
spec 14550 5 14558
spec 14542 1 14559
mp 785 14560 2053
mp 788 14561 2053
mp 791 14562 2053
mp 204 14537 14563
subst 4855 5 1 14564 5117
subst 2140 1 5 14565 2145
refl 14461
law 14567
subst 14471 5 1 14566 14568
= 1 14480
refl 790
law 14571
subst 14570 790 241 2053 14572
subst 10506 790 14461 14569 14573
subst 14468 241 14461 14574 2053
mp 14462 14466 14575
mp 4210 2053 14576
intro 14577
gen 14578
mp 14460 2053 14579
intro 14580
dne 14581
mp 37 2053 14582
intro 14583
gen 14584
mp 808 2053 14585
intro 14586
dne 14587
intro 14588
mp 816 2053 2053
intro 14590
intro 14591
mp 818 2053 14592
intro 14593
dne 14594
mp 816 14589 14595
intro 14596
mp 533 2053 2053
intro 14598
intro 14599
mp 818 2053 14600
intro 14601
dne 14602
mp 533 14597 14603
intro 14604
mp 819 14605 2053
intro 14606
mp 809 2053 2053
intro 14608
intro 14609
mp 811 2053 14610
intro 14611
dne 14612
mp 809 14607 14613
intro 14614
mp 804 2053 2053
intro 14616
intro 14617
mp 811 2053 14618
intro 14619
dne 14620
mp 804 14615 14621
intro 14622
mp 812 14623 2053
intro 14624
intro 14625
gen 14626
gen 14627
gen 14628
gen 14629
mp 825 14458 14630
intro 14631
s 14467
+ 14633 1
= 14634 14467
imp 14635 89
all 14636
imp 14637 89
spec 181 787 2053
+ 14480 1
= 14640 14467
imp 14641 89
all 14642
imp 14643 89
= 14634 14480
imp 14645 89
all 14646
imp 14647 89
+ 7836 241
s 14649
+ 14650 1
+ 7832 127
= 14651 14652
imp 14653 89
all 14654
imp 14655 89
+ 14652 1
= 14657 5
imp 14658 89
all 14659
imp 14660 89
= 14651 5
imp 14662 89
all 14663
imp 14664 89
imp 14661 14665
imp 14656 14666
* 345 127
+ 14668 382
s 14669
+ 14670 1
= 14671 17
imp 14672 89
all 14673
imp 14674 89
= 14671 5
imp 14676 89
all 14677
imp 14678 89
imp 108 14679
imp 14675 14680
all 14681
s 787
spec 125 14683 2053
spec 14682 790 14684
spec 14667 787 14685
+ 7833 303
+ 14687 1
= 14688 14480
imp 14689 89
all 14690
imp 14691 89
= 14634 14687
imp 14693 89
all 14694
imp 14695 89
+ 7836 383
= 14651 14697
imp 14698 89
all 14699
imp 14700 89
+ 14697 1
= 14702 5
imp 14703 89
all 14704
imp 14705 89
imp 14706 14665
imp 14701 14707
+ 786 342
spec 14682 14709 14684
spec 14708 790 14710
+ 7833 342
+ 14712 1
= 14713 14687
imp 14714 89
all 14715
imp 14716 89
= 14634 14712
imp 14718 89
all 14719
imp 14720 89
+ 7836 303
= 14651 14722
imp 14723 89
all 14724
imp 14725 89
+ 14722 1
= 14727 5
imp 14728 89
all 14729
imp 14730 89
imp 14731 14665
imp 14726 14732
+ 786 380
spec 14682 14734 14684
spec 14733 14709 14735
= 14683 14734
= 14633 1
imp 14738 14665
spec 110 14683 2053
spec 14739 14734 14740
= 1 14712
addS 786 112
law 14743
refl 14734
law 14745
subst 14742 14734 14683 14744 14746
mp 14737 14741 14747
mp 14721 14736 14748
+ 7833 1
= 14750 7833
imp 14751 89
all 14752
imp 14753 89
+ 7836 1
= 14755 7836
imp 14756 89
all 14757
imp 14758 89
+ 7836 5
= 14727 14760
imp 14761 89
all 14762
imp 14763 89
imp 4226 14764
imp 14759 14765
+ 14668 1
= 14767 14668
imp 14768 89
all 14769
imp 14770 89
+ 14668 17
+ 14772 1
+ 14668 5
= 14773 14774
imp 14775 89
all 14776
imp 14777 89
imp 108 14778
imp 14771 14779
all 14780
+ 12750 1
= 14782 112
imp 14783 89
all 14784
imp 14785 89
+ 12750 17
+ 14787 1
= 14788 135
imp 14789 89
all 14790
imp 14791 89
imp 108 14792
imp 14786 14793
all 14794
all 14795
spec 144 786 2053
spec 14796 786 14797
spec 14781 380 14798
spec 14766 342 14799
spec 92 786 2053
mp 14754 14800 14801
mp 785 14802 2053
mp 14717 14749 14803
mp 14696 14711 14804
+ 1376 1
= 14806 14480
imp 14807 89
all 14808
imp 14809 89
= 14688 1376
imp 14811 89
all 14812
imp 14813 89
= 14702 7832
imp 14815 89
all 14816
imp 14817 89
+ 7832 1
= 14819 5
imp 14820 89
all 14821
imp 14822 89
imp 14823 14706
imp 14818 14824
+ 14668 345
+ 14826 1
= 14827 17
imp 14828 89
all 14829
imp 14830 89
= 14827 5
imp 14832 89
all 14833
imp 14834 89
imp 108 14835
imp 14831 14836
all 14837
spec 125 14709 2053
spec 14838 789 14839
spec 14825 790 14840
* 303 168
+ 14842 1
= 14843 1376
imp 14844 89
all 14845
imp 14846 89
= 14688 14842
imp 14848 89
all 14849
imp 14850 89
* 383 380
= 14702 14852
imp 14853 89
all 14854
imp 14855 89
+ 14852 1
= 14857 5
imp 14858 89
all 14859
imp 14860 89
imp 14861 14706
imp 14856 14862
* 342 6
spec 14838 14864 14839
spec 14863 789 14865
= 14709 14864
= 14687 1
imp 14868 14706
spec 110 14709 2053
spec 14869 14864 14870
= 1 14842
mulS 342 5
law 14873
refl 14864
law 14875
subst 14872 14864 14709 14874 14876
mp 14867 14871 14877
mp 14851 14866 14878
= 14857 384
imp 14880 89
all 14881
imp 14882 89
imp 2161 14883
imp 11355 14884
= 1097 345
imp 14886 89
all 14887
imp 14888 89
+ 6676 1
= 14890 346
imp 14891 89
all 14892
imp 14893 89
imp 108 14894
imp 14889 14895
all 14896
* 306 17
+ 14898 1
= 14899 148
imp 14900 89
all 14901
imp 14902 89
imp 108 14903
imp 3936 14904
all 14905
all 14906
spec 157 342 2053
spec 14907 342 14908
spec 14897 6 14909
spec 14885 1 14910
mp 11351 14911 11389
mp 186 14912 2053
mp 14847 14879 14913
mp 14814 14841 14914
= 790 790
spec 14808 17 2053
mp 14916 14917 14572
intro 14918
mp 14810 14915 14919
mp 14692 14805 14920
mp 14648 14686 14921
= 790 787
= 14480 1
imp 14924 14661
spec 110 790 2053
spec 14925 787 14926
= 1 14467
refl 787
law 14929
subst 14928 787 241 2053 14930
subst 14924 241 787 14931 2053
mp 14923 14927 14932
mp 14644 14922 14933
mp 14638 14639 14934
intro 14935
mp 186 14936 11584
intro 14937
dne 14938
intro 14939
intro 14940
intro 14941
gen 14942
gen 14943
gen 14944
gen 14945
gen 14946
gen 14947
mp 800 14632 14948
intro 14949
+ 5 271
= 14951 127
spec 2101 271 2053
* 5 654
+ 17 14954
= 14955 1
= 25 42
spec 15 5 2053
spec 14957 271 14958
subst 14956 272 127 14433 14959
mp 14952 14953 14960
intro 14961
mp 2103 2053 14962
intro 14963
gen 14964
mp 275 14428 14965
intro 14966
dne 14967
intro 14968
gen 14969
gen 14970
gen 14971
gen 14972
mp 781 14950 14973
intro 14974
* 6 241
s 14976
* 14977 1
* 13712 17
s 14979
= 14978 14980
imp 14981 89
all 14982
imp 14983 89
imp 5088 14984
all 14985
imp 14986 89
all 14987
imp 204 598
imp 476 14989
all 14990
* 6 382
s 14992
* 14993 1
* 12361 17
s 14995
= 14994 14996
imp 14997 89
all 14998
imp 14999 89
imp 649 15000
all 15001
imp 15002 89
all 15003
imp 15004 89
imp 14991 15005
imp 590 15006
spec 668 17 2053
spec 15007 5 15008
mp 719 15009 2053
mp 726 15010 2053
+ 13717 112
= 5 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 14291 15017
imp 15018 89
imp 915 13368
imp 900 15020
all 15021
all 15022
imp 15023 89
imp 15019 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
s 14430
* 653 241
+ 15031 17
* 15030 15032
+ 241 15033
= 15034 688
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 686 15039
imp 15040 89
* 13743 112
s 15042
* 13742 344
+ 15044 127
* 15043 15045
+ 344 15046
= 15047 745
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 743 15052
imp 15053 89
imp 752 15054
imp 737 15055
all 15056
all 15057
imp 15058 89
imp 15041 15059
imp 15060 89
s 548
* 265 127
+ 15063 5
* 15062 15064
+ 127 15065
spec 15027 15066 2053
= 25 653
imp 15068 89
all 15069
imp 15070 89
imp 121 12584
spec 175 5 2053
spec 15072 265 15073
= 128 653
imp 15075 89
all 15076
imp 15077 89
imp 13168 121
imp 3631 15079
= 128 17
imp 15081 89
all 15082
imp 15083 89
imp 108 853
imp 15084 15085
all 15086
spec 125 5 2053
spec 15087 112 15088
spec 15080 265 15089
mp 2065 15090 2053
+ 12262 1
= 15092 653
imp 15093 89
all 15094
imp 15095 89
= 128 12262
imp 15097 89
all 15098
imp 15099 89
* 51 241
= 3482 15101
imp 15102 89
all 15103
imp 15104 89
+ 15101 1
= 15106 5
imp 15107 89
all 15108
imp 15109 89
imp 15110 13168
imp 15105 15111
= 1104 17
imp 15113 89
all 15114
imp 15115 89
imp 108 13175
imp 15116 15117
all 15118
spec 125 112 2053
spec 15119 7861 15120
spec 15112 265 15121
= 112 7861
imp 5682 13168
spec 110 112 2053
spec 15124 7861 15125
= 1 12262
spec 56 112 2053
refl 7861
law 15129
subst 15127 7861 112 15128 15130
mp 15123 15126 15131
mp 15100 15122 15132
= 15106 786
imp 15134 89
all 15135
imp 15136 89
imp 13168 15137
imp 6535 15138
= 463 303
imp 15140 89
all 15141
imp 15142 89
+ 7858 1
= 15144 1376
imp 15145 89
all 15146
imp 15147 89
imp 108 15148
imp 15143 15149
all 15150
= 15144 148
imp 15152 89
all 15153
imp 15154 89
imp 108 15155
imp 719 15156
all 15157
all 15158
spec 157 51 2053
spec 15159 168 15160
spec 15151 112 15161
spec 15139 112 15162
mp 6531 15163 6544
spec 92 112 2053
mp 4920 15164 15165
mp 15096 15133 15166
mp 15078 15091 15167
mp 15071 15074 15168
mp 686 2053 15169
* 1 15064
+ 15171 127
* 15172 266
+ 15173 5
= 15066 15174
spec 15036 15172 2053
s 696
* 15177 15032
+ 241 15178
* 1 15032
+ 15180 241
* 15181 654
+ 15182 17
= 15179 15183
s 14292
* 13711 382
+ 15186 5
* 15185 15187
+ 382 15188
* 1 15187
+ 15190 382
* 15191 13712
+ 15192 5
= 15189 15193
all 15194
s 14315
* 13742 17
+ 15197 5
* 15196 15198
+ 17 15199
* 1 15198
+ 15201 17
* 15202 13743
+ 15203 5
= 15200 15204
all 15205
all 15206
spec 681 265 2053
spec 15207 127 15208
spec 15195 5 15209
spec 15184 1 15210
mp 15175 15176 15211
intro 15212
mp 15038 15170 15213
intro 15214
mp 15041 2053 15215
= 14370 15046
imp 15217 89
all 15218
imp 15219 89
* 12910 1
= 15221 5
imp 15222 89
all 15223
imp 15224 89
+ 305 5
= 15226 12947
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 12946 15231
imp 15232 89
imp 15225 15233
imp 12954 15234
+ 15186 112
* 14980 15236
= 169 12956
imp 15238 89
all 15239
imp 15240 89
+ 12961 17
= 334 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 15241 15247
imp 15248 89
* 12956 1
= 15250 5
imp 15251 89
all 15252
imp 15253 89
+ 334 5
= 15255 15242
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 15241 15260
imp 15261 89
imp 15254 15262
imp 15249 15263
all 15264
= 169 13495
imp 15266 89
all 15267
imp 15268 89
+ 13500 17
= 260 15270
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 15269 15275
imp 15276 89
* 13495 1
= 15278 5
imp 15279 89
all 15280
imp 15281 89
+ 260 5
= 15283 15270
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 15269 15288
imp 15289 89
imp 15282 15290
imp 15277 15291
all 15292
all 15293
= 1035 688
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 686 15299
imp 15300 89
+ 1035 5
= 15302 688
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 686 15307
imp 15308 89
imp 700 15309
imp 15301 15310
all 15311
all 15312
all 15313
spec 714 382 2053
spec 15314 241 15315
spec 15294 5 15316
spec 15265 1 15317
spec 15235 15237 15318
mp 752 15319 2053
= 14370 15043
imp 15321 89
all 15322
imp 15323 89
* 383 344
s 15325
* 15326 127
s 15327
= 15221 15328
imp 15329 89
all 15330
imp 15331 89
* 15328 5
= 15221 15333
imp 15334 89
all 15335
imp 15336 89
imp 15332 15337
= 15250 17
imp 15339 89
all 15340
imp 15341 89
= 15250 69
imp 15343 89
all 15344
imp 15345 89
imp 15342 15346
all 15347
spec 496 14977 2053
spec 15348 14980 15349
spec 15338 15236 15350
= 7 382
imp 15352 89
all 15353
imp 15354 89
* 6 344
s 15356
* 15357 1
= 15358 15328
imp 15359 89
all 15360
imp 15361 89
imp 15355 15362
spec 15363 5 2053
mp 737 15364 2053
mp 15324 15351 15365
mp 15220 15320 15366
intro 15367
intro 15368
gen 15369
gen 15370
mp 15058 15216 15371
intro 15372
mp 15061 15067 15373
intro 15374
mp 15029 2053 15375
intro 15376
gen 15377
mp 14988 15011 15378
intro 15379
dne 15380
intro 15381
intro 15382
intro 15383
gen 15384
gen 15385
gen 15386
gen 15387
mp 776 14975 15388
intro 15389
mp 686 2053 2053
intro 15391
intro 15392
mp 694 2053 15393
intro 15394
dne 15395
mp 686 2053 15396
mp 692 2053 2053
intro 15398
intro 15399
mp 694 2053 15400
intro 15401
dne 15402
+ 382 17
= 15404 15012
imp 15405 89
all 15406
imp 15407 89
= 14292 17
imp 15409 89
all 15410
+ 13748 127
= 1467 15412
imp 15413 89
all 15414
imp 15415 89
* 8 13712
+ 15417 112
= 15404 15418
spec 15414 8 2053
* 18 13743
+ 15421 127
= 13421 15422
* 5 13712
+ 15424 112
subst 10344 382 15425 2053 10453
* 17 13743
+ 15427 127
+ 15428 1
= 15429 15422
* 13743 5
= 1 15431
refl 14292
law 15433
subst 15432 14292 17 2053 15434
subst 2268 17 14292 15435 2270
+ 15428 15431
= 15437 1
* 1 8501
+ 5707 112
+ 8502 15440
+ 5 15441
+ 9030 15442
+ 15439 15443
+ 1 15444
= 1 15422
= 15422 1
+ 8502 5707
+ 5 15448
+ 9030 15449
+ 15439 15450
+ 1 15451
+ 15452 112
+ 8522 5709
+ 17 15454
+ 6360 15455
+ 9734 15456
+ 5 15457
+ 15458 127
= 15459 1
+ 15451 112
+ 1 15461
+ 15457 127
+ 5 15463
= 15464 8
= 15463 1
+ 15450 112
+ 15439 15467
+ 15456 127
+ 9734 15469
+ 9734 1
= 15470 15471
= 15469 1
+ 15449 112
+ 9030 15474
+ 15455 127
+ 6360 15476
+ 6360 1
= 15477 15478
= 15476 1
+ 15448 112
+ 5 15481
+ 15454 127
+ 17 15483
= 15484 25
+ 15454 1
+ 5709 1
+ 8522 15487
= 15486 15488
+ 8659 5
+ 15490 1
+ 8659 8
= 15491 15492
all 15493
spec 23 8502 2053
spec 15494 5707 15495
spec 15489 112 15496
refl 15482
law 15498
subst 15485 15481 15441 15497 15499
+ 15455 1
+ 17 15486
= 15501 15502
+ 112 8
= 159 15504
all 15505
spec 23 5 2053
spec 15506 15448 15507
spec 15503 112 15508
subst 15480 15482 15442 15500 15509
refl 15475
law 15511
subst 15479 15474 15442 15510 15512
+ 15456 1
+ 6360 15501
= 15514 15515
+ 6362 5
+ 15517 1
+ 6362 8
= 15518 15519
all 15520
spec 23 9030 2053
spec 15521 15449 15522
spec 15516 112 15523
subst 15473 15475 15443 15513 15524
refl 15468
law 15526
subst 15472 15467 15443 15525 15527
+ 15457 1
+ 9734 15514
= 15529 15530
+ 9741 5
+ 15532 1
+ 9741 8
= 15533 15534
all 15535
spec 23 15439 2053
spec 15536 15450 15537
spec 15531 112 15538
subst 15466 15468 15444 15528 15539
refl 15462
law 15541
subst 15465 15461 15444 15540 15542
+ 15458 1
+ 5 15529
= 15544 15545
spec 23 1 2053
spec 22 15451 15547
spec 15546 112 15548
subst 15460 15462 15445 15543 15549
= 15422 10636
= 15421 1
+ 8501 241
+ 51 15553
* 13 15554
+ 5 17
+ 8493 382
+ 51 15557
* 15556 15558
= 15559 1
+ 15439 9030
+ 1 15561
+ 15562 15449
+ 9734 6360
+ 5 15564
+ 15565 15455
= 15566 1
+ 15561 15449
+ 1 15568
+ 15564 15455
+ 5 15570
= 15571 8
+ 15564 1
+ 9734 15478
= 15573 15574
spec 15536 9030 15537
spec 15575 15449 15576
refl 15569
law 15578
subst 15572 15568 15451 15577 15579
+ 15565 1
+ 5 15573
= 15581 15582
spec 22 15561 15547
spec 15583 15449 15584
subst 15567 15569 15452 15580 15585
* 1 15554
* 5 15554
+ 15587 15588
* 5 15558
* 17 15558
+ 15590 15591
= 15592 1
+ 15562 15588
+ 15565 15591
= 15595 15581
= 15591 1
* 5 15553
+ 5601 15598
* 17 51
* 17 15557
+ 15600 15601
= 15602 1
+ 5 15598
+ 17 15601
= 15605 25
+ 8493 1
* 17 15607
+ 8522 70
= 15608 15609
spec 9682 8501 9683
spec 15610 241 15611
refl 15604
law 15613
subst 15606 15598 15448 15612 15614
+ 1 15601
= 15602 15616
spec 53 5 2053
refl 15599
law 15619
subst 15617 5601 5 15618 15620
subst 15603 15604 15449 15615 15621
* 17 463
+ 15600 70
= 15623 15624
spec 9682 51 9683
spec 15625 15553 15626
subst 15597 15599 15449 15622 15627
refl 15594
law 15629
subst 15596 15588 15449 15628 15630
+ 1 15591
= 15592 15632
= 15590 1
* 1 15553
+ 52 15635
* 5 15557
+ 5601 15637
= 15638 1
+ 1 15635
+ 5 15637
= 15641 8
* 5 15607
+ 9734 59
= 15643 15644
spec 74 1 2053
spec 73 8501 15646
spec 15645 241 15647
refl 15640
law 15649
subst 15642 15635 15561 15648 15650
+ 1 15637
= 15638 15652
refl 15636
law 15654
subst 15653 52 1 5604 15655
subst 15639 15640 15562 15651 15656
* 5 463
+ 5601 59
= 15658 15659
spec 73 51 15646
spec 15660 15553 15661
subst 15634 15636 15562 15657 15662
refl 15589
law 15664
subst 15633 15587 15562 15663 15665
subst 15593 15594 15563 15631 15666
* 15556 1
+ 59 70
= 15668 15669
spec 80 1 2053
spec 79 5 15671
spec 15670 15554 15672
subst 15560 15589 15563 15667 15673
subst 15560 15563 15452 15586 15674
* 13 13712
* 15556 13743
= 15677 15668
= 13743 1
+ 15553 51
+ 15557 51
= 15681 1
+ 8501 7631
+ 8493 463
+ 51 15607
= 15684 15685
+ 8524 8
+ 8524 1
+ 5 15688
= 15687 15689
all 15690
spec 34 8501 2053
spec 15691 51 15692
spec 15686 241 15693
+ 8501 7660
+ 8493 7526
= 15696 15607
refl 15695
law 15698
subst 15697 7660 7631 7663 15699
+ 15557 1
+ 8493 1104
= 15701 15702
+ 8524 5
+ 15704 1
= 15705 15687
all 15706
spec 23 8501 2053
spec 15707 241 15708
spec 15703 51 15709
subst 15682 15695 15683 15700 15710
subst 15682 15683 15554 15694 15711
s 15553
= 1 15681
+ 15553 0
s 15715
+ 15557 0
s 15717
= 15718 193
add0 15553
law 15720
refl 15716
law 15722
subst 15719 15715 15553 15721 15723
addS 15553 0
law 15725
subst 15682 15716 15713 15724 15726
refl 15680
law 15728
subst 15714 15680 15713 15727 15729
= 13743 193
= 13742 1
+ 51 127
* 15733 241
* 7631 382
= 15735 1
+ 241 8501
spec 7661 8501 7662
+ 15101 8501
* 51 382
+ 15740 8493
+ 1 8493
= 15741 15742
spec 56 241 2053
refl 15739
law 15745
subst 15743 15101 241 15744 15746
= 9689 9691
spec 7922 127 7923
spec 15748 241 15749
subst 15736 15739 15737 15747 15750
subst 15736 15737 15553 15738 15751
= 13742 5700
= 303 1
+ 127 51
spec 10143 51 10144
= 1 7660
= 7660 1
s 5428
= 7667 193
add0 127
law 15761
refl 15759
law 15763
subst 15760 5428 127 15762 15764
addS 127 0
law 15766
subst 15758 15759 342 15765 15767
refl 15755
law 15769
subst 15757 15755 342 15768 15770
subst 15754 15755 15733 15756 15771
refl 13711
law 15773
subst 15753 342 15733 15772 15774
subst 15732 15734 15553 15752 15775
refl 13712
law 15777
subst 15731 13711 15553 15776 15778
subst 15679 15713 15680 15730 15779
subst 15679 15680 15554 15712 15780
refl 15676
law 15782
subst 15678 13712 15554 15781 15783
= 15421 13748
spec 14957 1 14958
refl 15417
law 15787
subst 15785 8 13 15786 15788
subst 15552 15676 15555 15784 15789
subst 15552 15555 15452 15675 15790
refl 15418
law 15792
subst 15551 15417 15452 15791 15793
subst 15447 15453 15445 15550 15794
subst 15446 15418 15445 15795 15793
+ 15442 15562
+ 5709 127
+ 8522 15798
+ 17 15799
+ 15800 15565
= 15801 1
+ 9030 15441
+ 15439 15803
+ 1 15804
+ 5 15805
+ 6360 15799
+ 9734 15807
+ 5 15808
+ 17 15809
= 15810 1
+ 5 15804
+ 1 15812
+ 17 15808
+ 5 15814
= 15815 8
= 15814 1
+ 5 15803
+ 15439 15818
+ 17 15807
+ 9734 15820
= 15821 15471
+ 17 15478
+ 6360 25
= 15823 15824
+ 5 113
= 15504 15826
all 15827
spec 34 5 2053
spec 15828 9030 15829
spec 15825 15441 15830
refl 15819
law 15832
subst 15822 15818 15443 15831 15833
+ 17 15471
+ 9734 25
= 15835 15836
spec 15828 15439 15829
spec 15837 15803 15838
subst 15817 15819 15444 15834 15839
refl 15813
law 15841
subst 15816 15812 15444 15840 15842
spec 15828 1 15829
spec 32 15804 15844
subst 15811 15813 15445 15843 15845
+ 15441 15562
+ 5 15847
+ 15799 15565
+ 17 15849
= 15850 25
= 15849 1
+ 9030 15440
+ 15439 15853
+ 1 15854
+ 8502 15855
+ 6360 15798
+ 9734 15857
+ 5 15858
+ 8522 15859
= 15860 1
+ 8502 15854
+ 1 15862
+ 8522 15858
+ 5 15864
= 15865 8
= 15864 1
+ 8502 15853
+ 15439 15868
+ 8522 15857
+ 9734 15870
= 15871 15471
+ 8522 15478
+ 8522 1
+ 6360 15874
= 15873 15875
+ 8659 1
+ 5 15877
= 15492 15878
all 15879
spec 34 8502 2053
spec 15880 9030 15881
spec 15876 15440 15882
refl 15869
law 15884
subst 15872 15868 15803 15883 15885
+ 8522 15471
+ 9734 15874
= 15887 15888
spec 15880 15439 15881
spec 15889 15853 15890
subst 15867 15869 15804 15886 15891
refl 15863
law 15893
subst 15866 15862 15804 15892 15894
+ 8522 8
+ 5 15874
= 15896 15897
spec 15880 1 15881
spec 15898 15854 15899
subst 15861 15863 15805 15895 15900
+ 15440 15562
+ 8502 15902
+ 15798 15565
+ 8522 15904
= 15905 15874
= 15904 1
+ 9030 112
+ 15439 15908
+ 1 15909
+ 5707 15910
+ 6360 127
+ 9734 15912
+ 5 15913
+ 5709 15914
= 15915 1
+ 5707 15909
+ 1 15917
+ 5709 15913
+ 5 15919
= 15920 8
= 15919 1
+ 5707 15908
+ 15439 15923
+ 5709 15912
+ 9734 15925
= 15926 15471
+ 5709 15478
+ 6360 15487
= 15928 15929
+ 7951 8
+ 5 7967
= 15931 15932
all 15933
spec 34 5707 2053
spec 15934 9030 15935
spec 15930 112 15936
refl 15924
law 15938
subst 15927 15923 15853 15937 15939
+ 5709 15471
+ 9734 15487
= 15941 15942
spec 15934 15439 15935
spec 15943 15908 15944
subst 15922 15924 15854 15940 15945
refl 15918
law 15947
subst 15921 15917 15854 15946 15948
+ 5709 8
+ 5 15487
= 15950 15951
spec 15934 1 15935
spec 15952 15909 15953
subst 15916 15918 15855 15949 15954
+ 112 15562
+ 5707 15956
+ 127 15565
+ 5709 15958
= 15959 15487
= 15958 1
+ 112 15561
+ 1 15962
+ 127 15564
+ 5 15964
= 15965 8
= 15964 1
+ 112 9030
+ 15439 15968
+ 127 6360
+ 9734 15970
= 15971 15471
= 128 10636
spec 15 112 2053
spec 15973 9030 15974
refl 15969
law 15976
subst 15972 15968 15908 15975 15977
+ 127 15471
+ 9734 128
= 15979 15980
+ 241 8
+ 5 3482
= 15982 15983
all 15984
spec 34 112 2053
spec 15985 15439 15986
spec 15981 9030 15987
subst 15967 15969 15909 15978 15988
refl 15963
law 15990
subst 15966 15962 15909 15989 15991
+ 5 128
= 7995 15993
spec 15985 1 15986
spec 15994 15561 15995
subst 15961 15963 15910 15992 15996
refl 15957
law 15998
subst 15960 15956 15910 15997 15999
+ 15798 1
+ 5709 128
= 16001 16002
+ 7951 5
+ 16004 1
= 16005 15931
all 16006
spec 23 5707 2053
spec 16007 112 16008
spec 16003 15562 16009
subst 15907 15957 15911 16000 16010
subst 15907 15911 15855 15955 16011
refl 15903
law 16013
subst 15906 15902 15855 16012 16014
+ 15799 1
+ 8522 16001
= 16016 16017
spec 15494 15440 15495
spec 16018 15562 16019
subst 15852 15903 15856 16015 16020
subst 15852 15856 15805 15901 16021
refl 15848
law 16023
subst 15851 15847 15805 16022 16024
+ 15800 1
+ 17 16016
= 16026 16027
spec 15506 15441 15507
spec 16028 15562 16029
subst 15802 15848 15806 16025 16030
subst 15802 15806 15445 15846 16031
+ 15442 14292
+ 15800 15431
= 16034 16026
= 15431 1
* 15554 1
* 15558 5
= 16038 1
* 15553 1
+ 55 16040
* 15557 5
+ 245 16042
= 16043 1
+ 1 16040
+ 5 16042
= 16046 8
= 16042 1
* 8501 1
+ 16049 9038
* 8493 5
+ 16051 6368
= 16052 1
+ 15439 9038
+ 9734 6368
= 16055 15471
refl 16054
law 16057
subst 16056 9038 9030 9043 16058
= 16052 9698
= 16051 1
* 127 9030
* 241 6360
= 16063 1
* 9079 241
* 5707 1
* 5 9038
= 16066 16067
spec 85 127 9035
spec 16068 241 16069
* 9001 241
* 5720 382
= 16072 5700
= 9038 9030
spec 66 127 2053
spec 16074 1 16075
refl 16071
law 16077
subst 16073 9001 9079 16076 16078
= 1 16072
spec 9413 1 9414
spec 8985 241 16081
subst 16080 16071 16062 16082 16078
subst 16064 16071 16065 16079 16083
subst 16064 16065 15439 16070 16084
* 127 9038
* 241 6368
= 16087 9038
refl 16086
law 16089
subst 16088 9038 9030 9043 16090
spec 9908 1 9909
subst 16061 16086 16062 16091 16092
subst 16061 16062 15439 16085 16093
refl 16050
law 16095
subst 16060 16049 15439 16094 16096
subst 16053 16054 15561 16059 16097
* 15557 1
+ 9906 5674
= 16099 16100
* 15704 1
+ 9932 59
= 16102 16103
all 16104
spec 80 8501 2053
spec 16105 241 16106
spec 16101 1 16107
subst 16048 16050 15561 16098 16108
refl 16045
law 16110
subst 16047 16040 15561 16109 16111
+ 1 16042
= 16043 16113
refl 16041
law 16115
subst 16114 55 1 9700 16116
subst 16044 16045 15562 16112 16117
* 15558 1
+ 55 16099
= 16119 16120
spec 7922 15553 7923
spec 16121 1 16122
subst 16039 16041 15562 16118 16123
= 15431 64
subst 16125 13712 15554 15781 15434
subst 16036 16037 15562 16124 16126
refl 16033
law 16128
subst 16035 14292 15562 16127 16129
+ 1 15431
= 15437 16131
= 15428 1
= 15428 10636
= 15427 1
= 15427 70
refl 15424
law 16137
subst 16136 13712 15554 15781 16138
subst 16135 15588 15449 15628 16139
refl 15425
law 16141
subst 16134 15424 15449 16140 16142
subst 16133 15474 15442 15510 16143
+ 15425 14292
refl 16145
law 16146
subst 16132 15425 15442 16144 16147
subst 15438 16033 15797 16130 16148
subst 15438 15797 15445 16032 16149
subst 15438 15445 15418 15796 16150
subst 15430 14292 17 15436 16151
subst 15423 15425 382 15426 16152
mp 15419 15420 16153
intro 16154
mp 15416 2053 16155
intro 16156
gen 16157
mp 15411 2053 16158
intro 16159
dne 16160
mp 15408 2053 16161
intro 16162
gen 16163
mp 691 15403 16164
intro 16165
dne 16166
mp 705 15397 16167
intro 16168
intro 16169
intro 16170
gen 16171
gen 16172
gen 16173
gen 16174
gen 16175
mp 715 15390 16176
intro 16177
+ 10337 17
* 883 16179
+ 112 16180
= 16181 1
* 1 5692
* 112 112
* 17 16184
* 1 16185
+ 17 5692
+ 5 16187
+ 16186 16188
+ 16183 16189
+ 8489 16190
+ 64 16191
* 5 16179
+ 16193 112
* 16194 342
+ 16195 17
= 1 16196
= 16196 1
+ 16186 16187
+ 16183 16199
+ 8489 16200
+ 64 16201
+ 16202 5
* 112 127
* 5 16204
* 127 127
* 112 16206
* 5 16207
+ 112 16204
+ 16208 16209
+ 16205 16210
+ 8535 16211
+ 5690 16212
+ 16213 17
= 16214 1
+ 16201 5
+ 64 16216
+ 16212 17
+ 5690 16218
= 16219 9254
= 16218 1
+ 16200 5
+ 8489 16222
+ 16211 17
+ 8535 16224
= 16225 8564
= 16224 1
+ 16199 5
+ 16183 16228
+ 16210 17
+ 16205 16230
+ 16205 1
= 16231 16232
= 16230 1
+ 16187 5
+ 16186 16235
+ 16209 17
+ 16208 16237
+ 16208 1
= 16238 16239
= 16237 1
+ 5 5692
+ 17 16242
+ 112 25
+ 17 113
= 16244 16245
all 15994
spec 34 17 2053
spec 16247 5 16248
spec 16246 5692 16249
+ 17 9232
+ 16204 17
+ 112 16252
= 16253 113
+ 16204 1
+ 1 16204
= 16255 16256
spec 15 5692 2053
spec 16257 5 16258
refl 16251
law 16260
subst 16254 9232 16242 16259 16261
+ 16209 1
+ 112 16255
= 16263 16264
spec 7997 5692 7998
spec 16265 5 16266
subst 16241 16251 16243 16262 16267
subst 16241 16243 16188 16250 16268
refl 16236
law 16270
subst 16240 16235 16188 16269 16271
+ 16210 1
+ 16208 16263
= 16273 16274
* 241 241
* 127 16276
* 17 16277
+ 16278 5
+ 16279 1
+ 16278 8
= 16280 16281
all 16282
spec 23 16186 2053
spec 16283 16187 16284
spec 16275 5 16285
subst 16234 16236 16189 16272 16286
refl 16229
law 16288
subst 16233 16228 16189 16287 16289
+ 16211 1
+ 16205 16273
= 16291 16292
* 17 8501
+ 16294 5
+ 16295 1
+ 16294 8
= 16296 16297
all 16298
spec 23 16183 2053
spec 16299 16199 16300
spec 16293 5 16301
subst 16227 16229 16190 16290 16302
refl 16223
law 16304
subst 16226 16222 16190 16303 16305
+ 16212 1
+ 8535 16291
= 16307 16308
spec 8940 16200 8941
spec 16309 5 16310
subst 16221 16223 16191 16306 16311
refl 16217
law 16313
subst 16220 16216 16191 16312 16314
+ 16213 1
+ 5690 16307
= 16316 16317
spec 10163 16201 10164
spec 16318 5 16319
subst 16215 16217 16192 16315 16320
= 16196 42
= 16195 1
+ 16183 17
+ 64 16324
+ 51 112
* 16325 16326
+ 16205 112
+ 5690 16328
* 16329 15733
= 16330 1
+ 64 8489
+ 16332 16200
+ 5690 8535
+ 16334 1
+ 5690 8564
= 16335 16336
spec 10163 8489 10164
spec 16337 16200 16338
* 64 16326
* 16324 16326
+ 16340 16341
* 5690 15733
* 16328 15733
+ 16343 16344
= 16345 1
+ 16332 16341
+ 16334 16344
= 16348 16335
= 16344 1
+ 16183 16186
+ 16351 16187
+ 16205 16208
+ 16353 1
+ 16205 16239
= 16354 16355
spec 16299 16186 16300
spec 16356 16187 16357
* 16183 16326
* 17 16326
+ 16359 16360
* 16205 15733
* 112 15733
+ 16362 16363
= 16364 1
+ 16351 16360
+ 16353 16363
= 16367 16354
= 16363 1
+ 15600 5692
* 112 51
+ 16371 16204
= 16372 16256
spec 53 17 2053
refl 16370
law 16375
subst 16373 15600 17 16374 16376
* 112 463
+ 16371 485
= 16378 16379
* 127 8
* 127 5
+ 16382 9001
= 16381 16383
all 16384
spec 74 17 2053
spec 16385 51 16386
spec 16380 112 16387
subst 16369 16370 16187 16377 16388
refl 16366
law 16390
subst 16368 16360 16187 16389 16391
+ 1 16363
= 16364 16393
= 16362 1
* 16183 51
* 16183 112
+ 16396 16397
* 16205 51
* 16205 127
+ 16399 16400
= 16401 1
+ 16183 16397
+ 16205 16400
= 16404 16232
= 16400 1
* 5692 112
* 1 16407
* 16204 127
* 5 16409
= 16410 59
* 16204 1
* 112 9001
= 16412 16413
* 16382 1
* 127 59
= 16415 16416
all 16417
spec 86 17 2053
spec 16418 112 16419
spec 16414 112 16420
refl 16408
law 16422
subst 16411 16407 16185 16421 16423
* 16205 1
* 5 16412
= 16425 16426
spec 85 5692 9035
spec 16427 112 16428
subst 16406 16408 16186 16424 16429
refl 16403
law 16431
subst 16405 16397 16186 16430 16432
+ 1 16400
= 16401 16434
spec 53 16183 2053
refl 16398
law 16437
subst 16435 16396 16183 16436 16438
subst 16402 16403 16351 16433 16439
* 16205 463
+ 16399 16425
= 16441 16442
* 16294 8
* 16294 5
* 16294 1
+ 16445 16446
= 16444 16447
all 16448
spec 74 16183 2053
spec 16449 51 16450
spec 16443 112 16451
subst 16395 16398 16351 16440 16452
refl 16361
law 16454
subst 16394 16359 16351 16453 16455
subst 16365 16366 16352 16392 16456
* 16328 1
+ 16425 485
= 16458 16459
* 16295 1
+ 16446 59
= 16461 16462
all 16463
spec 80 16183 2053
spec 16464 17 16465
spec 16460 16326 16466
subst 16350 16361 16352 16457 16467
subst 16350 16352 16200 16358 16468
refl 16347
law 16470
subst 16349 16341 16200 16469 16471
+ 1 16344
= 16345 16473
= 16343 1
* 64 51
+ 16476 9179
* 5690 51
+ 16478 9182
= 16479 1
+ 64 9179
+ 5690 9182
= 16482 9254
refl 16481
law 16484
subst 16483 9179 8489 9224 16485
+ 1 9182
= 16479 16487
spec 53 64 2053
refl 16477
law 16490
subst 16488 16476 64 16489 16491
subst 16480 16481 16332 16486 16492
* 5690 463
+ 16478 9220
= 16494 16495
spec 10123 51 10124
spec 16496 112 16497
subst 16475 16477 16332 16493 16498
refl 16342
law 16500
subst 16474 16340 16332 16499 16501
subst 16346 16347 16333 16472 16502
* 16329 1
+ 9220 16458
= 16504 16505
spec 9236 16324 9237
spec 16506 16326 16507
subst 16331 16342 16333 16503 16508
subst 16331 16333 16202 16339 16509
* 16325 380
* 16329 342
= 16512 16504
= 342 1
+ 112 51
spec 15973 51 15974
= 1 15755
= 15755 1
s 5347
= 15759 193
add0 112
law 16521
refl 16519
law 16523
subst 16520 5347 112 16522 16524
addS 112 0
law 16526
subst 16518 16519 380 16525 16527
refl 16515
law 16529
subst 16517 16515 380 16528 16530
subst 16514 16515 16326 16516 16531
refl 16511
law 16533
subst 16513 380 16326 16532 16534
* 1 342
= 16195 16536
= 16194 1
+ 64 16183
+ 16539 17
+ 5690 16205
+ 16541 1
+ 5690 16232
= 16542 16543
spec 10163 16183 10164
spec 16544 17 16545
= 16194 13421
= 16193 1
* 1 16242
* 5 25
+ 5690 59
= 16550 16551
spec 73 5 15646
spec 16552 5692 16553
= 16193 59
= 16179 1
= 16179 42
= 9001 9079
spec 66 112 2053
spec 16558 17 16559
refl 671
law 16561
subst 16557 579 5692 16560 16562
subst 16556 9232 16242 16259 16563
refl 674
law 16565
subst 16555 671 16242 16564 16566
subst 16548 16549 16539 16554 16567
refl 675
law 16569
subst 16547 674 16539 16568 16570
subst 16538 16540 16325 16546 16571
refl 676
law 16573
subst 16537 675 16325 16572 16574
subst 16323 16511 16327 16535 16575
subst 16323 16327 16202 16510 16576
refl 677
law 16578
subst 16322 676 16202 16577 16579
subst 16198 16203 16192 16321 16580
subst 16197 677 16192 16581 16579
+ 16186 16242
+ 16183 16583
+ 8489 16584
+ 64 16585
+ 17 16586
+ 17 16204
+ 16208 16588
+ 16205 16589
+ 8535 16590
+ 5690 16591
+ 112 16592
= 16593 1
+ 17 16585
+ 64 16595
+ 112 16591
+ 5690 16597
= 16598 9254
= 16597 1
+ 17 16584
+ 8489 16601
+ 112 16590
+ 8535 16603
= 16604 8564
= 16603 1
+ 17 16583
+ 16183 16607
+ 112 16589
+ 16205 16609
= 16610 16232
= 16609 1
+ 16186 16243
+ 112 16588
+ 16208 16614
= 16615 16239
refl 16613
law 16617
subst 16616 16243 16188 16250 16618
+ 112 16239
+ 16208 113
= 16620 16621
spec 16247 16186 16248
spec 16622 16242 16623
subst 16612 16613 16189 16619 16624
refl 16608
law 16626
subst 16611 16607 16189 16625 16627
+ 112 16232
+ 16205 113
= 16629 16630
spec 16247 16183 16248
spec 16631 16583 16632
subst 16606 16608 16190 16628 16633
refl 16602
law 16635
subst 16605 16601 16190 16634 16636
+ 112 8564
+ 8535 113
= 16638 16639
spec 16247 8489 16248
spec 16640 16584 16641
subst 16600 16602 16191 16637 16642
refl 16596
law 16644
subst 16599 16595 16191 16643 16645
+ 112 9254
+ 5690 113
= 16647 16648
spec 16247 64 16248
spec 16649 16585 16650
subst 16594 16596 16192 16646 16651
= 16181 113
= 16180 1
+ 1 5724
+ 51 16655
* 16656 16242
+ 5 8499
+ 51 16658
* 16659 16588
= 16660 1
+ 8489 16351
+ 64 16662
+ 16242 16663
+ 8535 16353
+ 5690 16665
+ 16588 16666
= 16667 1
+ 16186 5692
+ 16183 16669
+ 8489 16670
+ 64 16671
+ 5 16672
+ 16208 16204
+ 16205 16674
+ 8535 16675
+ 5690 16676
+ 17 16677
= 16678 1
+ 5 16671
+ 64 16680
+ 17 16676
+ 5690 16682
= 16683 9254
= 16682 1
+ 5 16670
+ 8489 16686
+ 17 16675
+ 8535 16688
= 16689 8564
= 16688 1
+ 5 16669
+ 16183 16692
+ 17 16674
+ 16205 16694
= 16695 16232
+ 17 16239
+ 16208 25
= 16697 16698
spec 15828 16186 15829
spec 16699 5692 16700
refl 16693
law 16702
subst 16696 16692 16583 16701 16703
+ 17 16232
+ 16205 25
= 16705 16706
spec 15828 16183 15829
spec 16707 16669 16708
subst 16691 16693 16584 16704 16709
refl 16687
law 16711
subst 16690 16686 16584 16710 16712
+ 17 8564
+ 8535 25
= 16714 16715
spec 15828 8489 15829
spec 16716 16670 16717
subst 16685 16687 16585 16713 16718
refl 16681
law 16720
subst 16684 16680 16585 16719 16721
+ 17 9254
+ 5690 25
= 16723 16724
spec 15828 64 15829
spec 16725 16671 16726
subst 16679 16681 16586 16722 16727
+ 5692 16663
+ 5 16729
+ 16204 16666
+ 17 16731
= 16732 25
= 16731 1
+ 5692 16662
+ 64 16735
+ 16204 16665
+ 5690 16737
= 16738 9254
= 16737 1
+ 5692 16351
+ 8489 16741
+ 16204 16353
+ 8535 16743
= 16744 8564
= 16743 1
+ 5692 16186
+ 16183 16747
+ 16204 16208
+ 16205 16749
= 16750 16232
spec 16257 16186 16258
refl 16748
law 16753
subst 16751 16747 16669 16752 16754
+ 16204 16232
+ 16205 16255
= 16756 16757
+ 8501 8
+ 8501 1
+ 5 16760
= 16759 16761
all 16762
spec 34 5692 2053
spec 16763 16183 16764
spec 16758 16186 16765
subst 16746 16748 16670 16755 16766
refl 16742
law 16768
subst 16745 16741 16670 16767 16769
+ 16204 8564
+ 8535 16255
= 16771 16772
spec 16763 8489 16764
spec 16773 16351 16774
subst 16740 16742 16671 16770 16775
refl 16736
law 16777
subst 16739 16735 16671 16776 16778
+ 16204 9254
+ 5690 16255
= 16780 16781
spec 16763 64 16764
spec 16782 16662 16783
subst 16734 16736 16672 16779 16784
refl 16730
law 16786
subst 16733 16729 16672 16785 16787
+ 16588 1
+ 17 16255
= 16789 16790
spec 15506 5692 15507
spec 16791 16663 16792
subst 16668 16730 16673 16788 16793
subst 16668 16673 16586 16728 16794
* 51 16242
* 16655 16242
+ 16796 16797
* 51 16588
* 16658 16588
+ 16799 16800
= 16801 1
+ 16242 16797
+ 16588 16800
= 16804 16789
= 16800 1
+ 8489 16186
+ 16539 16807
+ 8535 16208
+ 16541 16809
= 16810 1
+ 16183 16807
+ 64 16812
+ 16205 16809
+ 5690 16814
= 16815 9254
+ 16205 8564
+ 8535 16232
= 16817 16818
+ 16294 1
+ 5 16820
= 16297 16821
all 16822
spec 34 16183 2053
spec 16823 8489 16824
spec 16819 16186 16825
refl 16813
law 16827
subst 16816 16812 16662 16826 16828
spec 16544 16807 16545
subst 16811 16813 16663 16829 16830
* 5724 16242
+ 16549 16832
* 5 16588
* 8499 16588
+ 16834 16835
= 16836 1
+ 16539 16832
+ 16541 16835
= 16839 16542
= 16835 1
* 5724 5
* 5724 5692
+ 16842 16843
* 8499 17
* 8499 16204
+ 16845 16846
= 16847 1
+ 8489 16843
+ 8535 16846
= 16850 8564
= 16846 1
* 112 5692
* 1 16853
* 127 16204
* 5 16855
= 16856 59
= 16855 1
* 579 112
* 10337 127
= 16860 9079
refl 16859
law 16862
subst 16861 579 5692 16560 16863
= 1 16860
* 10337 1
* 127 485
= 16866 16867
spec 8986 17 8987
spec 16868 112 16869
subst 16865 16859 16853 16870 16863
subst 16858 16859 16407 16864 16871
subst 16858 16407 16185 16421 16872
refl 16854
law 16874
subst 16857 16853 16185 16873 16875
* 8499 1
* 5 9001
= 16877 16878
spec 85 112 9035
spec 16879 5692 16880
subst 16852 16854 16186 16876 16881
refl 16849
law 16883
subst 16851 16843 16186 16882 16884
+ 1 16846
= 16847 16886
= 16845 1
* 1 148
* 5 146
= 16890 59
spec 16558 5 16559
refl 16889
law 16893
subst 16891 148 8488 16892 16894
spec 16879 5 16880
subst 16888 16889 8489 16895 16896
refl 16844
law 16898
subst 16887 16842 8489 16897 16899
subst 16848 16849 16807 16885 16900
* 8499 25
+ 16845 16877
= 16902 16903
* 5685 8
* 5685 5
* 5685 1
+ 16906 16907
= 16905 16908
all 16909
spec 74 5724 2053
spec 16910 5 16911
spec 16904 5692 16912
subst 16841 16844 16807 16901 16913
refl 16838
law 16915
subst 16840 16832 16807 16914 16916
+ 1 16835
= 16836 16918
refl 16833
law 16920
subst 16919 16549 16539 16554 16921
subst 16837 16838 16808 16917 16922
* 16658 1
+ 59 16877
= 16924 16925
spec 79 5724 15671
spec 16926 16242 16927
subst 16806 16833 16808 16923 16928
subst 16806 16808 16663 16831 16929
refl 16803
law 16931
subst 16805 16797 16663 16930 16932
+ 1 16800
= 16801 16934
= 16799 1
* 51 5692
+ 245 16937
* 51 16204
+ 7858 16939
= 16940 1
+ 5 16937
+ 17 16939
= 16943 25
spec 56 5692 2053
refl 16942
law 16946
subst 16944 16937 5692 16945 16947
+ 1 16939
= 16940 16949
refl 16938
law 16951
subst 16950 245 5 9319 16952
subst 16941 16942 16242 16948 16953
* 51 25
+ 7858 55
= 16955 16956
spec 9156 5 9157
spec 16957 5692 16958
subst 16936 16938 16242 16954 16959
refl 16798
law 16961
subst 16935 16796 16242 16960 16962
subst 16802 16803 16664 16933 16963
* 16659 1
+ 55 16924
= 16965 16966
spec 7922 16655 7923
spec 16967 16242 16968
subst 16661 16798 16664 16964 16969
subst 16661 16664 16586 16795 16970
* 16656 671
* 16659 16179
= 16973 16965
refl 16972
law 16975
subst 16974 671 16242 16564 16976
* 1 16179
= 16180 16978
= 883 1
+ 16655 51
+ 16658 51
= 16982 1
+ 51 5724
+ 1 16984
+ 5 463
= 16986 7558
spec 34 1 2053
spec 33 51 16988
spec 16987 5724 16989
+ 5724 51
+ 1 16991
+ 8499 51
+ 5 16993
= 16994 8
+ 8499 1
+ 1 8499
= 16996 16997
spec 15 5724 2053
spec 16998 51 16999
refl 16992
law 17001
subst 16995 16991 16984 17000 17002
+ 16658 1
+ 5 16996
= 17004 17005
spec 22 5724 15547
spec 17006 51 17007
subst 16983 16992 16985 17003 17008
subst 16983 16985 16656 16990 17009
s 16655
= 1 16982
+ 16655 0
s 17013
+ 16658 0
s 17015
= 17016 193
add0 16655
law 17018
refl 17014
law 17020
subst 17017 17013 16655 17019 17021
addS 16655 0
law 17023
subst 16983 17014 17011 17022 17024
refl 16981
law 17026
subst 17012 16981 17011 17025 17027
= 883 193
= 786 1
* 16326 1
* 15733 5
= 17032 1
+ 55 485
+ 245 16382
= 17035 1
+ 1 485
+ 5 16382
= 17038 8
spec 16558 1 16559
refl 17037
law 17041
subst 17039 485 5724 17040 17042
+ 1 16382
= 17035 17044
refl 17034
law 17046
subst 17045 55 1 9700 17047
subst 17036 17037 16655 17043 17048
* 15733 1
+ 55 9001
= 17050 17051
spec 7922 112 7923
spec 17052 1 17053
subst 17033 17034 16655 17049 17054
= 786 64
refl 534
law 17057
subst 17056 380 16326 16532 17058
subst 17030 17031 16655 17055 17059
refl 670
law 17061
subst 17029 534 16655 17060 17062
subst 16980 17011 16981 17028 17063
subst 16980 16981 16656 17010 17064
refl 672
law 17066
subst 16979 670 16656 17065 17067
subst 16654 16972 16657 16977 17068
subst 16654 16657 16586 16971 17069
refl 673
law 17071
subst 16653 672 16586 17070 17072
subst 16182 16587 16192 16652 17073
subst 16182 16192 677 16582 17074
gen 17075
gen 17076
gen 17077
gen 17078
mp 682 16178 17079
intro 17080
imp 649 14984
all 17082
imp 17083 89
all 17084
imp 17085 89
imp 204 17086
all 17087
spec 17087 1 2053
spec 92 1 2053
mp 92 17089 17090
intro 17091
imp 533 14984
all 17093
imp 17094 89
all 17095
imp 17096 89
imp 234 17097
imp 17087 17098
all 17099
imp 1230 660
all 17101
imp 17102 89
all 17103
imp 17104 89
imp 97 17105
ind 17087
* 6 112
s 17108
* 17109 1
* 266 0
s 17111
= 17110 17112
imp 17113 89
all 17114
imp 17115 89
imp 1230 17116
all 17117
spec 17103 0 2053
spec 181 1 2053
imp 97 186
imp 447 17121
imp 108 2161
imp 1731 17123
all 17124
spec 125 193 2053
spec 17125 0 17126
spec 17122 1 17127
mp 1230 17128 2053
mp 97 17129 3284
mp 180 17120 17130
intro 17131
dne 17132
intro 17133
gen 17134
mp 17118 17119 17135
intro 17136
intro 17137
mp 17106 17107 17138
spec 14251 5 14252
mp 102 17140 14254
mp 234 17141 2053
mp 204 2053 17142
* 13743 17
s 17144
= 14994 17145
imp 17146 89
all 17147
imp 17148 89
imp 5131 17149
all 17150
imp 17151 89
all 17152
imp 17153 89
* 610 5
= 17155 15185
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
* 739 5
= 17162 15196
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 5088 17169
imp 4920 17170
imp 13741 17171
imp 2223 17172
imp 13306 13791
imp 476 17174
all 17175
* 902 5
s 15221
= 17177 17178
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 234 17185
imp 2103 17186
imp 17176 17187
imp 13787 17188
all 17189
= 463 344
imp 17191 89
all 17192
imp 17193 89
= 59 305
imp 17195 89
all 17196
imp 17197 89
imp 594 17198
imp 476 17199
all 17200
* 934 5
* 13030 1
s 17203
= 17202 17204
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 234 17211
imp 605 17212
imp 17201 17213
imp 17194 17214
all 17215
all 17216
spec 626 112 2053
spec 17217 17 17218
spec 17190 17 17219
spec 17173 5 17220
mp 590 17221 2053
mp 601 17222 2053
spec 92 17 2053
mp 4864 17223 17224
mp 955 17225 2053
= 7 303
imp 17227 89
all 17228
imp 17229 89
* 15326 17
s 17231
= 15358 17232
imp 17233 89
all 17234
imp 17235 89
imp 17230 17236
all 17237
imp 17238 89
all 17239
imp 17240 89
= 7 383
imp 17242 89
all 17243
imp 17244 89
* 14004 1
* 14035 17
s 17247
= 17246 17248
imp 17249 89
all 17250
imp 17251 89
imp 17245 17252
all 17253
imp 17254 89
all 17255
imp 17256 89
* 127 17232
+ 17258 17
* 15326 17259
s 17260
= 15358 17261
imp 17262 89
all 17263
imp 17264 89
imp 17230 17265
all 17266
* 17 15185
+ 17268 1
spec 17255 17269 2053
* 934 1
= 17271 5
imp 17272 89
all 17273
imp 17274 89
s 15431
* 15043 17276
* 112 17276
+ 17278 5
* 13743 17279
s 17280
= 1 17261
* 15326 1
s 17283
* 127 17284
+ 17285 1
* 15326 17286
s 17287
* 15328 17284
= 17288 17289
* 14035 1
s 17291
* 5 17292
+ 17293 1
* 14035 17294
s 17295
* 14035 5
s 17297
* 17298 17292
= 17296 17299
all 17300
spec 637 13743 2053
spec 17301 112 17302
spec 17290 5 17303
refl 17281
law 17305
subst 17282 17281 17277 17304 17306
imp 3619 89
* 15328 17232
= 15358 17309
imp 17310 89
all 17311
imp 17312 89
* 14035 241
s 17314
= 17271 17315
imp 17316 89
all 17317
imp 17318 89
* 17315 5
= 17271 17320
imp 17321 89
all 17322
imp 17323 89
imp 17319 17324
= 15278 17
imp 17326 89
all 17327
imp 17328 89
= 15278 69
imp 17330 89
all 17331
imp 17332 89
imp 17329 17333
all 17334
* 193 382
s 17336
spec 496 17337 2053
spec 17335 15043 17338
spec 17325 17276 17339
= 7 241
imp 17341 89
all 17342
imp 17343 89
= 17246 17315
imp 17345 89
all 17346
imp 17347 89
imp 15355 17348
spec 17349 1 2053
spec 210 1 2053
spec 209 127 17351
spec 499 1 2053
spec 498 127 17353
mp 17230 17354 2053
mp 4231 17352 17355
mp 17308 17356 2053
mp 17344 17350 17357
mp 15362 17340 17358
mp 17313 2053 17359
intro 17360
* 14035 112
s 17362
* 17315 17363
= 17246 17364
imp 17365 89
all 17366
imp 17367 89
subst 2140 1 127 2053 2145
* 383 305
s 17370
* 17371 1
= 17372 5
imp 17373 89
all 17374
imp 17375 89
* 17276 15043
= 1 17309
* 15328 1
* 1 15328
= 17379 17380
spec 66 15043 2053
spec 17381 17276 17382
refl 17277
law 17384
subst 17378 17277 17377 17383 17385
* 13000 1
= 17387 17232
imp 17388 89
all 17389
imp 17390 89
= 17372 17363
imp 17392 89
all 17393
imp 17394 89
* 17363 5
= 17372 17396
imp 17397 89
all 17398
imp 17399 89
imp 17395 17400
* 345 334
s 17402
* 17403 1
= 17404 17
imp 17405 89
all 17406
imp 17407 89
= 17404 69
imp 17409 89
all 17410
imp 17411 89
imp 17408 17412
all 17413
spec 496 12971 2053
spec 17414 17276 17415
spec 17401 15043 17416
* 12971 17
= 17418 17276
spec 17389 17 2053
mp 17419 17420 2053
intro 17421
mp 17391 17417 17422
subst 17376 17377 17277 17386 17423
subst 17368 127 1 17369 17424
mp 17313 2053 17425
intro 17426
mp 17308 17361 17427
intro 17428
dne 17429
subst 17275 17277 17281 17307 17430
intro 17431
gen 17432
mp 17267 17270 17433
intro 17434
mp 17257 2053 17435
intro 17436
gen 17437
mp 17158 2053 17438
intro 17439
dne 17440
mp 17241 2053 17441
intro 17442
gen 17443
mp 17161 17226 17444
intro 17445
dne 17446
mp 17154 2053 17447
intro 17448
gen 17449
mp 17085 17143 17450
intro 17451
dne 17452
intro 17453
intro 17454
gen 17455
mp 17100 17139 17456
mp 17088 17092 17457
intro 17458
intro 17459
gen 17460
gen 17461
mp 669 17081 17462
intro 17463
s 148
* 17 17465
+ 17466 5
* 112 17467
s 17468
= 17469 1
* 17 17
* 5 17471
* 1 17472
+ 2287 5690
+ 17473 17474
+ 51 17475
s 579
* 17477 17465
= 1 17478
= 17478 1
+ 51 5690
+ 51 2287
* 17481 17482
+ 51 5692
+ 51 8488
* 17484 17485
= 17486 1
+ 17473 5690
+ 17482 17488
* 5 16185
+ 17490 5692
+ 17485 17491
= 17492 1
+ 2287 17488
+ 51 17494
+ 8488 17491
+ 51 17496
= 17497 463
+ 17490 1
+ 8488 17499
+ 8488 1
+ 17490 17501
= 17500 17502
+ 8534 8
+ 8534 1
+ 5 17505
= 17504 17506
all 17507
spec 34 2287 2053
spec 17508 17473 17509
spec 17503 5690 17510
refl 17495
law 17512
subst 17498 17494 17475 17511 17513
+ 17485 1
+ 51 17501
= 17515 17516
spec 7560 2287 7561
spec 17517 17488 17518
subst 17493 17495 17476 17514 17519
* 51 17482
* 5690 17482
+ 17521 17522
* 51 17485
* 5692 17485
+ 17524 17525
= 17526 1
+ 17482 17522
+ 17485 17525
= 17529 17515
= 17525 1
+ 5690 17473
+ 5692 1
+ 1 5692
= 17533 17534
spec 15 5690 2053
spec 17535 17473 17536
* 5690 2287
+ 16478 17538
* 5692 51
* 5692 8488
+ 17540 17541
= 17542 1
+ 5690 17538
+ 5692 17541
= 17545 17533
= 17541 1
* 1 17471
* 5 17548
* 5 16184
* 17 17550
= 17551 1
* 64 17471
spec 9222 17471 9223
* 59 17471
* 69 16184
* 1 16184
= 17556 17557
refl 17555
law 17559
subst 17558 59 64 2290 17560
= 1 17556
spec 84 17471 9269
subst 17562 17555 17549 17563 17560
subst 17552 17555 17553 17561 17564
subst 17552 17553 17473 17554 17565
* 17 2287
* 5 17567
* 112 8488
* 17 17569
= 17570 70
= 17569 1
* 2287 17
* 8488 1
* 5 485
= 17574 17575
spec 85 17 9035
spec 17576 17 17577
* 70 17
* 148 112
= 17580 5724
spec 5747 1 5748
refl 17579
law 17583
subst 17581 70 2287 17582 17584
= 1 17580
spec 16418 1 16419
spec 5715 17 17587
subst 17586 17579 17567 17588 17584
subst 17572 17579 17573 17585 17589
subst 17572 17573 17548 17578 17590
refl 17568
law 17592
subst 17571 17567 17548 17591 17593
spec 5758 2287 5759
subst 17547 17568 17549 17594 17595
subst 17547 17549 17473 17566 17596
refl 17544
law 17598
subst 17546 17538 17473 17597 17599
+ 1 17541
= 17542 17601
spec 53 5690 2053
refl 17539
law 17604
subst 17602 16478 5690 17603 17605
subst 17543 17544 17532 17600 17606
* 5692 463
+ 17540 5756
= 17608 17609
* 16204 8
* 16204 5
+ 17612 16412
= 17611 17613
all 17614
spec 74 5690 2053
spec 17615 51 17616
spec 17610 2287 17617
subst 17531 17539 17532 17607 17618
subst 17531 17532 17488 17537 17619
refl 17528
law 17621
subst 17530 17522 17488 17620 17622
+ 1 17525
= 17526 17624
= 17524 1
* 51 51
* 51 2287
+ 17627 17628
* 51 8488
+ 17627 17630
= 17631 1
+ 51 17628
+ 51 17630
= 17634 463
spec 56 2287 2053
refl 17633
law 17637
subst 17635 17628 2287 17636 17638
+ 1 17630
= 17631 17640
spec 56 51 2053
refl 17629
law 17643
subst 17641 17627 51 17642 17644
subst 17632 17633 17482 17639 17645
* 51 463
+ 17627 55
= 17647 17648
spec 9156 51 9157
spec 17649 2287 17650
subst 17626 17629 17482 17646 17651
refl 17523
law 17653
subst 17625 17521 17482 17652 17654
subst 17527 17528 17489 17623 17655
* 17484 1
+ 55 5756
= 17657 17658
spec 7922 5690 7923
spec 17659 17482 17660
subst 17487 17523 17489 17656 17661
subst 17487 17489 17476 17520 17662
* 17481 628
* 17484 17465
= 17665 17657
= 17465 1
+ 2287 51
+ 1 8488
= 17501 17669
spec 15 2287 2053
spec 17670 51 17671
s 2287
+ 8488 51
= 1 17674
= 17674 1
+ 2287 0
s 17677
+ 8488 0
s 17679
= 17680 193
add0 2287
law 17682
refl 17678
law 17684
subst 17681 17677 2287 17683 17685
addS 2287 0
law 17687
subst 17676 17678 17673 17686 17688
refl 17668
law 17690
subst 17675 17668 17673 17689 17691
= 17465 193
refl 628
law 17694
subst 17693 70 2287 17582 17695
subst 17667 17673 17668 17692 17696
subst 17667 17668 17482 17672 17697
refl 17664
law 17699
subst 17666 628 17482 17698 17700
* 1 17465
= 17478 17702
= 17477 1
+ 5690 51
spec 17535 51 17536
s 5690
+ 5692 51
= 1 17708
= 17708 1
+ 5690 0
s 17711
+ 5692 0
s 17713
= 17714 193
add0 5690
law 17716
refl 17712
law 17718
subst 17715 17711 5690 17717 17719
addS 5690 0
law 17721
subst 17710 17712 17707 17720 17722
refl 17705
law 17724
subst 17709 17705 17707 17723 17725
= 17477 193
refl 633
law 17728
subst 17727 69 5690 5749 17729
subst 17704 17707 17705 17726 17730
subst 17704 17705 17481 17706 17731
refl 634
law 17733
subst 17703 633 17481 17732 17734
subst 17480 17664 17483 17701 17735
subst 17480 17483 17476 17663 17736
subst 17479 634 17476 17737 17734
+ 17475 51
+ 8488 5692
+ 17490 17740
+ 17741 51
= 17742 1
+ 51 17474
+ 17473 17744
+ 17490 463
+ 51 17499
= 17746 17747
* 17 16207
+ 17749 8
+ 17749 1
+ 5 17751
= 17750 17752
all 17753
spec 34 17473 2053
spec 17754 51 17755
spec 17748 17474 17756
+ 17474 51
+ 17473 17758
+ 17740 51
+ 17490 17760
= 17761 17499
= 17760 1
+ 2287 17481
+ 8488 463
= 17765 17516
spec 17508 51 17509
spec 17766 5690 17767
+ 2287 17705
+ 8488 17708
= 17770 17501
refl 17769
law 17772
subst 17771 17705 17481 17706 17773
+ 17740 1
+ 8488 17533
= 17775 17776
+ 8534 5
+ 17778 1
= 17779 17504
all 17780
spec 23 2287 2053
spec 17781 5690 17782
spec 17777 51 17783
subst 17763 17769 17764 17774 17784
subst 17763 17764 17744 17768 17785
refl 17759
law 17787
subst 17762 17758 17744 17786 17788
+ 17741 1
+ 17490 17775
= 17790 17791
+ 17749 5
+ 17793 1
= 17794 17750
all 17795
spec 23 17473 2053
spec 17796 17474 17797
spec 17792 51 17798
subst 17743 17759 17745 17789 17799
subst 17743 17745 17476 17757 17800
s 17475
= 1 17742
+ 17475 0
s 17804
+ 17741 0
s 17806
= 17807 193
add0 17475
law 17809
refl 17805
law 17811
subst 17808 17804 17475 17810 17812
addS 17475 0
law 17814
subst 17743 17805 17802 17813 17815
refl 17739
law 17817
subst 17803 17739 17802 17816 17818
= 17469 193
= 17468 1
* 1 5690
+ 17822 5
+ 1 17823
* 17 17824
* 5 5692
+ 17826 17
+ 5 17827
* 112 17828
= 17829 1
* 17 17823
+ 70 17831
* 112 17827
+ 148 17833
= 17834 1
+ 2287 17831
+ 8488 17833
= 17837 17501
= 17833 1
* 17 17822
+ 17840 69
* 112 17826
+ 17842 579
= 17843 1
+ 17473 69
+ 17490 579
= 17846 17499
refl 17845
law 17848
subst 17847 69 5690 5749 17849
+ 1 579
= 17843 17851
= 17842 1
* 17 5690
* 1 17854
* 5 16853
= 17856 59
= 16853 1
* 5690 17
spec 5758 17 5759
* 69 17
= 16859 5724
refl 17861
law 17863
subst 17862 69 5690 5749 17864
= 1 16859
* 579 1
* 112 70
= 17867 17868
spec 16418 5 16419
spec 17869 17 17870
subst 17866 17861 17854 17871 17864
subst 17858 17861 17859 17865 17872
subst 17858 17859 17472 17860 17873
refl 17855
law 17875
subst 17857 17854 17472 17874 17876
* 2287 5690
spec 17576 5690 17577
* 70 5690
* 148 5692
= 17881 16183
refl 17880
law 17883
subst 17882 70 2287 17582 17884
= 1 17881
spec 5715 5690 17587
subst 17886 17880 17840 17887 17884
subst 17853 17880 17878 17885 17888
subst 17853 17878 17855 17879 17889
subst 17853 17855 17473 17877 17890
refl 17841
law 17892
subst 17852 17840 17473 17891 17893
subst 17844 17845 17488 17850 17894
+ 17826 1
* 112 17896
+ 17842 485
= 17897 17898
spec 16385 17822 16386
spec 17899 5 17900
subst 17839 17841 17488 17895 17901
refl 17836
law 17903
subst 17838 17831 17488 17902 17904
+ 1 17833
= 17834 17906
refl 17832
law 17908
subst 17907 70 2287 17582 17909
subst 17835 17836 17494 17905 17910
spec 16385 1 16386
spec 9681 17823 17912
subst 17830 17832 17494 17911 17913
subst 17830 17494 17475 17511 17914
= 17468 485
= 17467 1
+ 17823 1
+ 17827 5
= 17919 1
+ 17822 13
+ 17826 8
+ 5 17896
= 17922 17923
* 17 16204
+ 17925 8
+ 17925 1
+ 5 17927
= 17926 17928
all 17929
spec 34 17822 2053
spec 17930 1 17931
spec 17924 5 17932
+ 17822 8
+ 17826 18
= 17935 17896
refl 17934
law 17937
subst 17936 8 13 15786 17938
+ 17827 1
+ 17826 25
= 17940 17941
+ 17925 5
+ 17943 1
= 17944 17926
all 17945
spec 23 17822 2053
spec 17946 5 17947
spec 17942 1 17948
subst 17920 17934 17921 17939 17949
subst 17920 17921 17824 17933 17950
= 17467 13
= 17466 1
* 5 17482
* 17 17485
= 17955 1
+ 5 17822
spec 14957 17822 14958
* 5 2287
+ 5601 17959
* 17 8488
+ 15600 17961
= 17962 1
+ 5 17959
+ 17 17961
= 17965 25
= 17961 1
* 64 17
spec 9222 17 9223
* 59 17
* 69 112
= 17971 5724
refl 17970
law 17973
subst 17972 59 64 2290 17974
= 1 17971
spec 84 17 9269
subst 17976 17970 17959 17977 17974
subst 17967 17970 17968 17975 17978
subst 17967 17968 17822 17969 17979
refl 17964
law 17981
subst 17966 17959 17822 17980 17982
+ 1 17961
= 17962 17984
refl 17960
law 17986
subst 17985 5601 5 15618 17987
subst 17963 17964 17957 17983 17988
spec 15625 2287 15626
subst 17956 17960 17957 17989 17990
subst 17956 17957 17823 17958 17991
= 17466 70
refl 629
law 17994
subst 17993 628 17482 17698 17995
subst 17953 17954 17823 17992 17996
refl 630
law 17998
subst 17952 629 17823 17997 17999
subst 17917 17918 17824 17951 18000
refl 631
law 18002
subst 17916 630 17824 18001 18003
subst 17821 17825 17475 17915 18004
refl 632
law 18006
subst 17820 631 17475 18005 18007
subst 17470 17802 17739 17819 18008
subst 17470 17739 17476 17801 18009
subst 17470 17476 634 17738 18010
gen 18011
gen 18012
gen 18013
mp 638 17464 18014
intro 18015
* 12361 5
* 12971 1
s 18018
= 18017 18019
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
= 58 241
imp 18027 89
all 18028
spec 13740 193 2053
spec 467 1 2053
mp 467 18030 18031
imp 853 186
imp 13607 18033
spec 17125 17 17126
spec 18034 112 18035
+ 193 5
= 18037 17
spec 647 5 2053
+ 6 17
= 18040 1
+ 51 13
+ 168 5
= 1 18043
= 18043 1
+ 51 17
+ 18046 5
= 18047 1
+ 51 18
= 18049 463
refl 7558
law 18051
subst 18050 8 13 15786 18052
+ 18046 1
+ 51 25
= 18054 18055
spec 7560 5 7561
spec 18056 1 18057
subst 18048 7558 18042 18053 18058
= 18043 13
= 168 1
+ 5 51
spec 14957 51 14958
+ 17 51
= 1 18064
= 18064 1
s 5337
s 5339
= 18068 193
refl 18067
law 18070
subst 18069 5337 5 5596 18071
addS 5 0
law 18073
subst 18066 18067 6 18072 18074
refl 18062
law 18076
subst 18065 18062 6 18075 18077
subst 18061 18062 7556 18063 18078
refl 7
law 18080
subst 18060 6 7556 18079 18081
subst 18045 7557 18042 18059 18082
subst 18044 7 18042 18083 18081
+ 463 5
spec 7560 1 7561
spec 7559 5 18086
= 18040 42
= 6 1
+ 1 51
spec 15 1 2053
spec 14 51 18091
= 1 18062
= 18062 1
+ 1 0
s 18095
= 18067 193
add0 1
law 18098
refl 18096
law 18100
subst 18097 18095 1 18099 18101
addS 1 0
law 18103
subst 18094 18096 193 18102 18104
refl 18090
law 18106
subst 18093 18090 193 18105 18107
subst 18089 18090 463 18092 18108
refl 18037
law 18110
subst 18088 193 463 18109 18111
subst 18041 18085 18042 18087 18112
subst 18041 18042 7 18084 18113
subst 18041 7 17 2053 18114
mp 18038 18039 18115
intro 18116
mp 649 18036 18117
mp 1770 18118 2053
mp 5088 18032 18119
* 13886 5
s 17387
= 18121 18122
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
* 12361 1
* 12360 12360
* 12360 18131
s 18132
= 18130 18133
imp 18134 89
all 18135
= 463 12360
imp 18137 89
all 18138
imp 18139 89
spec 577 606 2053
spec 6541 241 6542
mp 6531 18142 6544
mp 13787 18143 2053
mp 18140 18141 18144
* 303 305
s 18146
* 18147 5
s 17372
= 18148 18149
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
* 342 17
* 342 13885
* 18157 18158
+ 18159 5
* 13886 18160
= 18161 18122
imp 18162 89
all 18163
imp 18164 89
* 380 12360
* 10607 18166
+ 18167 1
spec 18154 18168 2053
* 12361 18168
* 12971 18167
s 18171
= 18170 18172
spec 18163 18167 2053
= 18161 1
* 12361 18167
+ 18176 18130
* 13886 18159
+ 18178 18121
= 18179 1
+ 18176 18133
* 13885 13885
* 13885 18182
s 18183
+ 18178 18184
= 18185 1
* 738 18167
s 18187
+ 18176 18188
* 12909 18159
s 18190
+ 18178 18191
= 18192 1
+ 12361 738
* 18194 18167
s 18195
+ 13886 12909
* 18197 18159
s 18198
* 1 18159
s 18200
= 18199 18201
= 1 13000
= 13000 1
+ 380 168
* 18205 382
s 18206
+ 342 380
* 18208 344
s 18209
= 18210 1
+ 12360 738
s 18212
= 1 18197
+ 13886 1
+ 13885 1
s 18216
= 18215 18217
spec 11 12360 2053
spec 18218 738 18219
refl 18194
law 18221
subst 18214 18194 18213 18220 18222
= 18210 193
* 18208 1
+ 789 534
= 18225 18226
+ 303 5
* 18228 1
+ 6673 59
= 18229 18230
all 18231
spec 80 380 2053
spec 18232 168 18233
spec 18227 382 18234
refl 18207
law 18236
subst 18224 18206 18212 18235 18237
subst 18211 18213 18194 18223 18238
s 6340
= 13000 18240
s 1455
= 1 18208
addS 380 17
law 18244
refl 18205
law 18246
subst 18243 18205 18242 18245 18247
= 303 193
+ 342 112
= 1 18250
refl 1455
law 18252
subst 18251 1455 127 2053 18253
refl 342
law 18255
subst 18249 127 1455 18254 18256
subst 15754 18242 18205 18248 18257
refl 12971
law 18259
subst 18241 342 18205 18258 18260
subst 18204 18207 18194 18239 18261
subst 18203 12971 18194 18262 18260
refl 18196
law 18264
subst 18202 18194 12971 18263 18265
+ 18176 18187
s 18267
+ 18178 18190
s 18269
= 18270 193
= 1 18198
* 18197 1
* 13886 1
* 12909 1
+ 18274 18275
= 18273 18276
+ 18147 5
* 18278 1
* 18147 1
+ 18280 59
= 18279 18281
all 18282
spec 80 12361 2053
spec 18283 738 18284
spec 18277 18167 18285
refl 18195
law 18287
subst 18272 18195 18267 18286 18288
refl 18268
law 18290
subst 18271 18267 18195 18289 18291
addS 18176 18187
law 18293
subst 18193 18268 18196 18292 18294
subst 18193 18196 18172 18266 18295
+ 18178 193
= 18185 18297
= 1 18190
= 18190 1
* 168 10607
* 382 18166
* 18301 18302
* 344 18158
* 1 18304
= 18305 18183
* 380 18157
= 1 18307
= 18307 1
* 380 280
* 342 12125
= 18311 789
refl 18310
law 18313
subst 18312 280 382 2053 18314
+ 17826 8488
+ 5690 18316
+ 5 18317
= 1 18311
= 18311 1
+ 5 5690
* 16326 18321
* 15733 16187
= 18323 1
+ 18321 18316
+ 16187 1
+ 17 17533
= 18326 18327
spec 15506 5690 15507
spec 18328 18316 18329
* 51 18321
* 112 18321
+ 18331 18332
* 51 16187
* 127 16187
+ 18334 18335
= 18336 1
+ 18321 18332
+ 16187 18335
= 18339 18326
= 18335 1
+ 8488 17826
+ 1 8534
= 17505 18343
spec 15 8488 2053
spec 18344 17826 18345
* 112 5690
+ 148 18347
* 127 5692
+ 146 18349
= 18350 1
+ 8488 18347
+ 8534 18349
= 18353 17505
= 18349 1
* 5 579
* 17 10337
= 18357 70
refl 18356
law 18359
subst 18358 579 5692 16560 18360
* 8488 17
* 8534 1
* 17 9001
= 18363 18364
spec 5716 112 5717
spec 18365 17 18366
* 148 17
* 146 112
= 18369 5724
refl 18368
law 18371
subst 18370 148 8488 16892 18372
= 1 18369
* 146 1
* 127 70
= 18375 18376
spec 8986 5 8987
spec 18377 17 18378
subst 18374 18368 18347 18379 18372
subst 18355 18368 18362 18373 18380
subst 18355 18362 18356 18367 18381
subst 18355 18356 17826 18361 18382
refl 18352
law 18384
subst 18354 18347 17826 18383 18385
+ 1 18349
= 18350 18387
refl 18348
law 18389
subst 18388 148 8488 16892 18390
subst 18351 18352 18342 18386 18391
* 127 25
+ 146 9001
= 18393 18394
* 241 8
+ 5720 9038
= 18396 18397
all 18398
spec 74 112 2053
spec 18399 5 18400
spec 18395 5690 18401
subst 18341 18348 18342 18392 18402
subst 18341 18342 18316 18346 18403
refl 18338
law 18405
subst 18340 18332 18316 18404 18406
+ 1 18335
= 18336 18408
= 18334 1
* 51 5690
+ 245 18411
+ 7858 16937
= 18413 1
+ 5 18411
+ 17 16937
= 18416 25
spec 56 5690 2053
refl 18415
law 18419
subst 18417 18411 5690 18418 18420
+ 1 16937
= 18413 18422
refl 18412
law 18424
subst 18423 245 5 9319 18425
subst 18414 18415 18321 18421 18426
spec 16957 5690 16958
subst 18410 18412 18321 18427 18428
refl 18333
law 18430
subst 18409 18331 18321 18429 18431
subst 18337 18338 18325 18407 18432
spec 17052 18321 17053
subst 18324 18333 18325 18433 18434
subst 18324 18325 18318 18330 18435
* 16326 280
* 15733 12125
= 18438 17050
= 12125 1
* 18046 5
* 16326 17
= 18442 1
+ 245 69
+ 7858 579
= 18445 1
+ 5 69
+ 17 579
= 18448 25
refl 18447
law 18450
subst 18449 69 5690 5749 18451
= 18445 17851
refl 18444
law 18454
subst 18453 245 5 9319 18455
subst 18446 18447 18321 18452 18456
= 17031 17034
spec 7922 17 7923
spec 18458 5 18459
subst 18443 18444 18321 18457 18460
= 12125 2287
= 380 1
spec 13422 51 13423
= 1 16515
= 16515 1
= 16519 193
add0 17
law 18468
refl 18068
law 18470
subst 18467 5339 17 18469 18471
addS 17 0
law 18473
subst 18466 18068 168 18472 18474
refl 18064
law 18476
subst 18465 18064 168 18475 18477
subst 18463 18064 18046 18464 18478
refl 280
law 18480
subst 18462 168 18046 18479 18481
subst 18440 18441 18321 18461 18482
refl 18437
law 18484
subst 18439 280 18321 18483 18485
* 1 12125
= 18311 18487
subst 18488 380 16326 16532 18314
subst 18320 18437 18322 18486 18489
subst 18320 18322 18318 18436 18490
subst 18319 18310 18318 18491 18314
+ 5 8488
* 18046 18493
+ 17 8534
* 16326 18495
= 18496 1
+ 5690 17826
+ 18493 18498
+ 5692 17925
+ 18495 18500
= 18501 1
+ 8488 18498
+ 5 18503
+ 8534 18500
+ 17 18505
= 18506 25
= 18505 1
+ 5690 18342
+ 8534 17925
+ 5692 18510
= 18511 17533
refl 18509
law 18513
subst 18512 18342 18316 18346 18514
+ 8534 17533
+ 5692 17505
= 18516 18517
+ 8490 8
+ 8490 1
+ 5 18520
= 18519 18521
all 18522
spec 34 8488 2053
spec 18523 5690 18524
spec 18518 17826 18525
subst 18508 18509 18317 18515 18526
refl 18504
law 18528
subst 18507 18503 18317 18527 18529
+ 18495 1
+ 17 17505
= 18531 18532
spec 15506 8488 15507
spec 18533 18498 18534
subst 18502 18504 18318 18530 18535
* 51 18493
* 17 18493
+ 18537 18538
* 51 18495
* 112 18495
+ 18540 18541
= 18542 1
+ 18493 18538
+ 18495 18541
= 18545 18531
= 18541 1
+ 69 17961
* 112 8534
+ 579 18549
= 18550 1
+ 5690 17961
+ 5692 18549
= 18553 17533
= 18549 1
* 5690 112
spec 5758 112 5759
* 579 127
= 18558 9079
refl 17971
law 18560
subst 18559 69 5690 5749 18561
= 1 18558
spec 17869 112 17870
subst 18563 17971 17961 18564 18561
subst 18555 17971 18556 18562 18565
subst 18555 18556 17826 18557 18566
refl 18552
law 18568
subst 18554 17961 17826 18567 18569
+ 1 18549
= 18550 18571
refl 18548
law 18573
subst 18572 69 5690 5749 18574
subst 18551 18552 18498 18570 18575
* 112 25
+ 579 485
= 18577 18578
spec 16385 5 16386
spec 18579 8488 18580
subst 18547 18548 18498 18576 18581
refl 18544
law 18583
subst 18546 18538 18498 18582 18584
+ 1 18541
= 18542 18586
= 18540 1
+ 245 17630
* 51 8534
+ 7858 18590
= 18591 1
+ 5 17630
+ 17 18590
= 18594 25
spec 56 8488 2053
refl 18593
law 18597
subst 18595 17630 8488 18596 18598
+ 1 18590
= 18591 18600
refl 18589
law 18602
subst 18601 245 5 9319 18603
subst 18592 18593 18493 18599 18604
spec 16957 8488 16958
subst 18588 18589 18493 18605 18606
refl 18539
law 18608
subst 18587 18537 18493 18607 18609
subst 18543 18544 18499 18585 18610
spec 18458 18493 18459
subst 18497 18539 18499 18611 18612
subst 18497 18499 18318 18536 18613
* 18046 10607
* 16326 18157
= 18616 17031
= 18157 1
* 16326 5
* 15733 17
= 18620 1
+ 245 148
+ 7858 146
= 18623 1
+ 5 148
+ 17 146
= 18626 25
refl 18625
law 18628
subst 18627 148 8488 16892 18629
+ 1 146
= 18623 18631
refl 18622
law 18633
subst 18632 245 5 9319 18634
subst 18624 18625 18493 18630 18635
spec 17052 5 17053
subst 18621 18622 18493 18636 18637
= 18157 2287
refl 10607
law 18640
subst 18639 380 16326 16532 18641
subst 18618 18619 18493 18638 18642
refl 18615
law 18644
subst 18617 10607 18493 18643 18645
* 1 18157
= 18307 18647
refl 18301
law 18649
subst 18648 168 18046 18479 18650
subst 18309 18615 18494 18646 18651
subst 18309 18494 18318 18614 18652
subst 18309 18318 18310 18492 18653
subst 18309 18310 12360 18315 18654
subst 18308 18301 12360 18655 18650
* 13885 1
= 18657 18183
= 1 18304
= 18304 1
* 382 380
* 18661 12360
* 344 342
* 18663 13885
* 1 13885
= 18664 18665
spec 6354 380 6355
refl 18662
law 18668
subst 18666 18661 12360 18667 18669
= 1 18664
* 18663 1
* 344 789
= 18672 18673
spec 6385 380 6386
spec 18674 12360 18675
subst 18671 18662 18302 18676 18669
subst 18660 18662 18131 18670 18677
refl 18302
law 18679
subst 18659 18302 18131 18678 18680
refl 18132
law 18682
subst 18658 18131 18302 18681 18683
subst 18306 12360 18301 18656 18684
* 18157 1
* 12909 18686
* 18307 5673
= 18687 18688
* 12955 59
* 786 9534
= 18690 18691
all 18692
* 7833 59
* 1376 70
= 18694 18695
all 18696
all 18697
spec 585 168 2053
spec 18698 382 18699
spec 18693 10607 18700
spec 18689 18166 18701
subst 18300 18303 18132 18685 18702
refl 18187
law 18704
subst 18299 18187 18132 18703 18705
refl 18181
law 18707
subst 18298 18132 18187 18706 18708
subst 18186 18189 18172 18296 18709
+ 18178 1
= 18179 18711
refl 18177
law 18713
subst 18712 18130 18133 2053 18714
subst 18180 18181 18172 18710 18715
+ 18159 1
* 13886 18717
+ 18178 18274
= 18718 18719
* 18147 8
+ 18148 18280
= 18721 18722
all 18723
spec 74 12361 2053
spec 18724 18167 18725
spec 18720 1 18726
subst 18175 18177 18172 18716 18727
mp 18173 18174 18728
intro 18729
mp 18165 18169 18730
intro 18731
mp 18156 2053 18732
intro 18733
gen 18734
mp 18136 18145 18735
intro 18736
dne 18737
mp 18129 2053 18738
intro 18739
gen 18740
mp 18029 18120 18741
intro 18742
dne 18743
mp 18026 2053 18744
intro 18745
gen 18746
mp 233 2053 18747
intro 18748
dne 18749
intro 18750
intro 18751
intro 18752
intro 18753
gen 18754
gen 18755
gen 18756
gen 18757
mp 627 18016 18758
intro 18759
* 10337 69
= 18761 1
* 112 83
* 112 69
* 127 18764
= 18765 1
* 112 9221
* 146 148
= 1 18768
spec 18377 70 18378
refl 581
law 18771
subst 18769 581 18767 18770 18772
= 18765 9001
= 18764 1
* 17 148
= 1 18776
= 18776 1
= 18776 70
refl 9221
law 18780
subst 18779 70 2287 17582 18781
subst 18778 17959 17822 17980 18782
subst 18777 9221 17822 18783 18781
* 17 64
= 18347 1
* 1 69
= 18356 59
refl 18787
law 18789
subst 18788 69 5690 5749 18790
* 2287 5
spec 17576 5 17577
* 70 5
= 18368 2287
refl 18794
law 18796
subst 18795 70 2287 17582 18797
= 1 18368
spec 5715 5 17587
subst 18799 18794 18785 18800 18797
subst 18786 18794 18792 18798 18801
subst 18786 18792 18787 18793 18802
subst 18786 18787 17822 18791 18803
= 18764 485
refl 83
law 18806
subst 18805 59 64 2290 18807
subst 18775 18785 17822 18804 18808
subst 18775 17822 9221 18784 18809
refl 18763
law 18811
subst 18774 83 9221 18810 18812
subst 18766 18767 581 18773 18813
spec 16868 59 16869
subst 18762 18763 581 18814 18815
gen 18816
gen 18817
gen 18818
gen 18819
mp 586 18760 18820
intro 18821
spec 568 1 2053
mp 476 18823 2053
* 17 17471
s 18825
= 1403 18826
imp 18827 89
all 18828
imp 18829 89
s 59
* 6 18831
= 18832 572
spec 18828 18831 2053
s 64
* 193 18835
* 1 1
* 1 18837
s 18838
= 18836 18839
subst 4855 5 193 2053 5117
* 6 5
s 18842
* 12597 18843
= 18844 1
+ 18837 18838
+ 18837 18846
+ 18837 18847
+ 1 18848
+ 1 18849
+ 1 18850
+ 51 18851
+ 51 18852
* 193 193
* 193 18854
s 18855
* 6 6
* 6 18857
s 18858
= 1 18859
= 18859 1
+ 18852 51
+ 570 571
+ 570 18863
+ 570 18864
+ 5 18865
+ 5 18866
+ 5 18867
+ 51 18868
+ 18869 51
= 18870 1
+ 18851 51
+ 51 18872
+ 18868 51
+ 51 18874
= 18875 463
= 18874 1
+ 51 18850
+ 1 18878
spec 16987 18850 16989
+ 18850 51
+ 1 18881
+ 18867 51
+ 5 18883
= 18884 8
= 18883 1
+ 51 18849
+ 1 18887
spec 16987 18849 16989
+ 18849 51
+ 1 18890
+ 18866 51
+ 5 18892
= 18893 8
= 18892 1
+ 51 18848
+ 1 18896
spec 16987 18848 16989
+ 18848 51
+ 1 18899
+ 18865 51
+ 5 18901
= 18902 8
= 18901 1
+ 51 18847
+ 18837 18905
+ 570 463
+ 570 1
+ 51 18908
= 18907 18909
+ 17471 8
+ 17471 1
+ 5 18912
= 18911 18913
all 18914
spec 34 18837 2053
spec 18915 51 18916
spec 18910 18847 18917
+ 18847 51
+ 18837 18919
+ 18864 51
+ 570 18921
= 18922 18908
= 18921 1
+ 51 18846
+ 18837 18925
spec 18910 18846 18917
+ 18846 51
+ 18837 18928
+ 18863 51
+ 570 18930
= 18931 18908
= 18930 1
+ 51 18838
+ 18837 18934
spec 18910 18838 18917
+ 18838 51
+ 18837 18937
+ 571 51
+ 570 18939
= 18940 18908
+ 571 1
+ 1 571
= 18942 18943
spec 15 18838 2053
spec 18944 51 18945
refl 18938
law 18947
subst 18941 18937 18934 18946 18948
+ 18863 1
+ 570 18942
= 18950 18951
+ 17471 5
+ 18953 1
= 18954 18911
all 18955
spec 23 18837 2053
spec 18956 18838 18957
spec 18952 51 18958
subst 18933 18938 18935 18949 18959
subst 18933 18935 18925 18936 18960
refl 18929
law 18962
subst 18932 18928 18925 18961 18963
+ 18864 1
+ 570 18950
= 18965 18966
spec 18956 18846 18957
spec 18967 51 18968
subst 18924 18929 18926 18964 18969
subst 18924 18926 18905 18927 18970
refl 18920
law 18972
subst 18923 18919 18905 18971 18973
+ 18865 1
+ 570 18965
= 18975 18976
spec 18956 18847 18957
spec 18977 51 18978
subst 18904 18920 18906 18974 18979
subst 18904 18906 18896 18918 18980
refl 18900
law 18982
subst 18903 18899 18896 18981 18983
+ 18866 1
+ 5 18975
= 18985 18986
spec 22 18848 15547
spec 18987 51 18988
subst 18895 18900 18897 18984 18989
subst 18895 18897 18887 18898 18990
refl 18891
law 18992
subst 18894 18890 18887 18991 18993
+ 18867 1
+ 5 18985
= 18995 18996
spec 22 18849 15547
spec 18997 51 18998
subst 18886 18891 18888 18994 18999
subst 18886 18888 18878 18889 19000
refl 18882
law 19002
subst 18885 18881 18878 19001 19003
+ 18868 1
+ 5 18995
= 19005 19006
spec 22 18850 15547
spec 19007 51 19008
subst 18877 18882 18879 19004 19009
subst 18877 18879 18852 18880 19010
refl 18873
law 19012
subst 18876 18872 18852 19011 19013
+ 18869 1
+ 51 19005
= 19015 19016
spec 7560 18851 7561
spec 19017 51 19018
subst 18871 18873 18853 19014 19019
s 18852
= 1 18870
+ 18852 0
s 19023
+ 18869 0
s 19025
= 19026 193
add0 18852
law 19028
refl 19024
law 19030
subst 19027 19023 18852 19029 19031
addS 18852 0
law 19033
subst 18871 19024 19021 19032 19034
refl 18862
law 19036
subst 19022 18862 19021 19035 19037
= 18859 193
= 18858 1
+ 1 18837
+ 1 19041
+ 51 19042
* 463 19043
+ 5 570
+ 5 19045
+ 51 19046
* 7556 19047
= 19048 1
+ 1 18847
+ 19043 19050
+ 5 18864
+ 19047 19052
= 19053 1
+ 19042 19050
+ 51 19055
+ 19046 19052
+ 51 19057
= 19058 463
= 19057 1
+ 19041 19050
+ 1 19061
+ 19045 19052
+ 5 19063
= 19064 8
= 19063 1
+ 18837 19050
+ 1 19067
+ 570 19052
+ 5 19069
= 19070 8
+ 570 8
+ 5 18908
= 19072 19073
spec 18915 1 18916
spec 19074 18847 19075
refl 19068
law 19077
subst 19071 19067 18849 19076 19078
+ 19045 1
= 19080 19073
spec 22 18837 15547
spec 19081 19050 19082
subst 19066 19068 18850 19079 19083
refl 19062
law 19085
subst 19065 19061 18850 19084 19086
+ 19046 1
+ 5 19080
= 19088 19089
spec 22 19041 15547
spec 19090 19050 19091
subst 19060 19062 18851 19087 19092
refl 19056
law 19094
subst 19059 19055 18851 19093 19095
+ 19047 1
+ 51 19088
= 19097 19098
spec 7560 19042 7561
spec 19099 19050 19100
subst 19054 19056 18852 19096 19101
* 51 19043
* 1 19043
+ 19103 19104
* 51 19047
* 5 19047
+ 19106 19107
= 19108 1
+ 19043 19104
+ 19047 19107
= 19111 19097
= 19107 1
* 1 19042
+ 52 19114
* 5 19046
+ 5601 19116
= 19117 1
+ 1 19114
+ 5 19116
= 19120 8
= 19116 1
* 1 19041
+ 18837 19123
* 5 19045
+ 570 19125
= 19126 18908
* 5 8
+ 570 59
= 19128 19129
spec 73 1 15646
spec 19130 18837 19131
refl 19124
law 19133
subst 19127 19123 18846 19132 19134
spec 19130 19041 19131
subst 19122 19124 18847 19135 19136
refl 19119
law 19138
subst 19121 19114 18847 19137 19139
+ 1 19116
= 19117 19141
refl 19115
law 19143
subst 19142 52 1 5604 19144
subst 19118 19119 19050 19140 19145
spec 15660 19042 15661
subst 19113 19115 19050 19146 19147
refl 19110
law 19149
subst 19112 19104 19050 19148 19150
+ 1 19107
= 19108 19152
= 19106 1
* 51 19042
+ 17627 19155
* 51 19046
+ 17627 19157
= 19158 1
+ 51 19155
+ 51 19157
= 19161 463
= 19157 1
* 51 19041
+ 55 19164
* 51 19045
+ 245 19166
= 19167 1
+ 1 19164
+ 5 19166
= 19170 8
= 19166 1
* 51 18837
+ 55 19173
* 51 570
+ 245 19175
= 19176 1
+ 1 19173
+ 5 19175
= 19179 8
spec 56 18837 2053
refl 19178
law 19182
subst 19180 19173 18837 19181 19183
+ 1 19175
= 19176 19185
refl 19174
law 19187
subst 19186 55 1 9700 19188
subst 19177 19178 19041 19184 19189
spec 9156 1 9157
spec 9155 18837 19191
subst 19172 19174 19041 19190 19192
refl 19169
law 19194
subst 19171 19164 19041 19193 19195
+ 1 19166
= 19167 19197
refl 19165
law 19199
subst 19198 55 1 9700 19200
subst 19168 19169 19042 19196 19201
spec 9155 19041 19191
subst 19163 19165 19042 19202 19203
refl 19160
law 19205
subst 19162 19155 19042 19204 19206
+ 1 19157
= 19158 19208
refl 19156
law 19210
subst 19209 17627 51 17642 19211
subst 19159 19160 19043 19207 19212
spec 17649 19042 17650
subst 19154 19156 19043 19213 19214
refl 19105
law 19216
subst 19153 19103 19043 19215 19217
subst 19109 19110 19051 19151 19218
spec 7922 1 7923
spec 7921 19043 19220
subst 19049 19105 19051 19219 19221
subst 19049 19051 18852 19102 19222
* 463 18854
* 7556 18857
= 19225 7919
= 18857 1
* 463 463
* 7556 7556
= 19229 1
+ 463 19041
spec 7559 19041 18086
* 1 463
+ 17647 19233
* 51 7556
* 5 7556
+ 19235 19236
= 19237 1
+ 463 19233
+ 7556 19236
= 19240 7557
= 19236 1
+ 52 18837
+ 5601 570
+ 1 570
= 19244 19245
refl 19243
law 19247
subst 19246 52 1 5604 19248
spec 15660 1 15661
subst 19242 19243 19041 19249 19250
refl 19239
law 19252
subst 19241 19233 19041 19251 19253
+ 1 19236
= 19237 19255
= 19235 1
+ 17627 245
= 19258 1
+ 51 55
+ 51 245
= 19261 463
refl 19260
law 19263
subst 19262 55 1 9700 19264
+ 1 245
= 19258 19266
refl 17648
law 19268
subst 19267 17627 51 17642 19269
subst 19259 19260 463 19265 19270
spec 17649 1 17650
subst 19257 17648 463 19271 19272
refl 19234
law 19274
subst 19256 17647 463 19273 19275
subst 19238 19239 19231 19254 19276
spec 7921 463 19220
subst 19230 19234 19231 19277 19278
subst 19230 19231 19043 19232 19279
* 463 193
* 7556 6
= 19282 7919
refl 19281
law 19284
subst 19283 193 463 18109 19285
* 1 6
= 18857 19287
refl 18854
law 19289
subst 19288 193 463 18109 19290
subst 19227 19281 19228 19286 19291
subst 19227 19228 19043 19280 19292
refl 19224
law 19294
subst 19226 18854 19043 19293 19295
* 1 18857
= 18858 19297
refl 18855
law 19299
subst 19298 193 463 18109 19300
subst 19040 19224 19044 19296 19301
subst 19040 19044 18852 19223 19302
refl 18856
law 19304
subst 19039 18855 18852 19303 19305
subst 18861 19021 18862 19038 19306
subst 18861 18862 18853 19020 19307
subst 18860 18856 18853 19308 19305
+ 51 463
+ 51 19041
* 19310 19311
+ 51 7556
+ 51 19045
* 19313 19314
= 19315 1
+ 1 19050
+ 51 19317
+ 19311 19318
+ 5 19052
+ 51 19320
+ 19314 19321
= 19322 1
+ 19041 19318
+ 51 19324
+ 19045 19321
+ 51 19326
= 19327 463
= 19326 1
+ 18837 19318
+ 1 19330
+ 570 19321
+ 5 19332
= 19333 8
= 19332 1
+ 18837 19317
+ 51 19336
+ 570 19320
+ 51 19338
= 19339 463
= 19338 1
spec 19074 19050 19075
subst 19341 19068 18850 19079 19342
refl 19337
law 19344
subst 19340 19336 18850 19343 19345
spec 18910 19317 18917
subst 19335 19337 18878 19346 19347
refl 19331
law 19349
subst 19334 19330 18878 19348 19350
spec 19081 19318 19082
subst 19329 19331 18879 19351 19352
subst 19329 18879 18852 18880 19353
refl 19325
law 19355
subst 19328 19324 18852 19354 19356
+ 19314 1
+ 51 19080
= 19358 19359
spec 7560 19041 7561
spec 19360 19318 19361
subst 19323 19325 18853 19357 19362
* 51 19311
* 463 19311
+ 19364 19365
* 51 19314
* 7556 19314
+ 19367 19368
= 19369 1
+ 19311 19365
+ 19314 19368
= 19372 19358
= 19368 1
+ 1 18846
+ 19311 19375
+ 5 18863
+ 19314 19377
= 19378 1
+ 19041 19375
+ 51 19380
+ 19045 19377
+ 51 19382
= 19383 463
= 19382 1
+ 18837 19375
+ 1 19386
+ 570 19377
+ 5 19388
= 19389 8
spec 19074 18846 19075
refl 19387
law 19392
subst 19390 19386 19050 19391 19393
spec 19081 19375 19082
subst 19385 19387 19317 19394 19395
refl 19381
law 19397
subst 19384 19380 19317 19396 19398
spec 19360 19375 19361
subst 19379 19381 19318 19399 19400
* 1 19311
+ 19364 19402
* 5 19314
+ 19367 19404
= 19405 1
+ 19311 19402
+ 19314 19404
= 19408 19358
= 19404 1
+ 52 19123
+ 5601 19125
= 19412 1
+ 1 19123
+ 5 19125
= 19415 8
refl 19414
law 19417
subst 19416 19123 18846 19132 19418
+ 1 19125
= 19412 19420
refl 19411
law 19422
subst 19421 52 1 5604 19423
subst 19413 19414 19375 19419 19424
spec 15660 19041 15661
subst 19410 19411 19375 19425 19426
refl 19407
law 19428
subst 19409 19402 19375 19427 19429
+ 1 19404
= 19405 19431
= 19367 1
+ 17627 19164
+ 17627 19166
= 19435 1
+ 51 19164
+ 51 19166
= 19438 463
refl 19437
law 19440
subst 19439 19164 19041 19193 19441
= 19435 19197
refl 19434
law 19444
subst 19443 17627 51 17642 19445
subst 19436 19437 19311 19442 19446
spec 17649 19041 17650
subst 19433 19434 19311 19447 19448
refl 19403
law 19450
subst 19432 19364 19311 19449 19451
subst 19406 19407 19376 19430 19452
spec 7921 19311 19220
subst 19374 19403 19376 19453 19454
subst 19374 19376 19318 19401 19455
refl 19371
law 19457
subst 19373 19365 19318 19456 19458
+ 1 19368
= 19369 19460
refl 19366
law 19462
subst 19461 19364 19311 19449 19463
subst 19370 19371 19319 19459 19464
* 19313 1
+ 55 7919
= 19466 19467
spec 7922 463 7923
spec 19468 19311 19469
subst 19316 19366 19319 19465 19470
subst 19316 19319 18853 19363 19471
* 193 1
s 19473
* 19310 19474
* 19313 18843
= 19476 19466
= 18843 1
+ 19041 51
+ 19045 51
= 19480 1
+ 51 18837
+ 1 19482
spec 16987 18837 16989
+ 18837 51
+ 1 19485
+ 570 51
+ 5 19487
= 19488 8
= 18908 19245
spec 15 18837 2053
spec 19490 51 19491
refl 19486
law 19493
subst 19489 19485 19482 19492 19494
spec 19081 51 19082
subst 19481 19486 19483 19495 19496
subst 19481 19483 19311 19484 19497
s 19041
= 1 19480
+ 19041 0
s 19501
+ 19045 0
s 19503
= 19504 193
add0 19041
law 19506
refl 19502
law 19508
subst 19505 19501 19041 19507 19509
addS 19041 0
law 19511
subst 19481 19502 19499 19510 19512
refl 19479
law 19514
subst 19500 19479 19499 19513 19515
= 18843 193
= 18842 1
* 463 1
* 7556 5
= 19520 1
+ 55 18837
+ 245 570
= 19523 19245
refl 19522
law 19525
subst 19524 55 1 9700 19526
spec 7921 1 19220
subst 19521 19522 19041 19527 19528
= 18842 64
refl 19473
law 19531
subst 19530 193 463 18109 19532
subst 19518 19519 19041 19529 19533
refl 19474
law 19535
subst 19517 19473 19041 19534 19536
subst 19478 19499 19479 19516 19537
subst 19478 19479 19311 19498 19538
refl 19475
law 19540
subst 19477 19474 19311 19539 19541
* 1 18843
= 18844 19543
s 193
= 12597 1
+ 463 51
+ 7556 51
= 19548 1
+ 51 18090
+ 51 18062
= 19551 463
refl 19550
law 19553
subst 19552 18090 463 18092 19554
spec 7559 51 18086
subst 19549 19550 19310 19555 19556
s 463
= 1 19548
+ 463 0
s 19560
+ 7556 0
s 19562
= 19563 193
add0 463
law 19565
refl 19561
law 19567
subst 19564 19560 463 19566 19568
addS 463 0
law 19570
subst 19549 19561 19558 19569 19571
refl 19547
law 19573
subst 19559 19547 19558 19572 19574
= 12597 193
refl 19545
law 19577
subst 19576 193 463 18109 19578
subst 19546 19558 19547 19575 19579
subst 19546 19547 19310 19557 19580
* 19545 19474
refl 19582
law 19583
subst 19544 19545 19310 19581 19584
subst 18845 19475 19312 19542 19585
subst 18845 19312 18853 19472 19586
subst 18845 18853 18856 19309 19587
subst 18840 193 5 18841 19588
mp 18833 18834 19589
intro 19590
mp 18830 2053 19591
intro 19592
gen 19593
mp 196 18824 19594
intro 19595
dne 19596
intro 19597
gen 19598
mp 578 18822 19599
intro 19600
mp 476 2097 2053
mp 2093 19602 3318
intro 19603
mp 192 3330 19604
intro 19605
gen 19606
mp 569 19601 19607
intro 19608
imp 556 89
all 19610
= 14272 17
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
imp 834 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
* 193 5
spec 546 19622 2053
spec 19621 17 19623
imp 842 89
all 19625
imp 19626 89
spec 19625 1 2053
imp 14279 842
* 607 1
+ 19630 5
= 19631 382
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
imp 12090 19636
imp 19637 89
imp 19638 12099
all 19639
= 549 344
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
imp 270 19645
imp 19646 89
= 344 272
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 270 19652
imp 19653 89
imp 19647 19654
all 19655
all 19656
spec 560 112 2053
spec 19657 17 19658
spec 19640 5 19659
spec 19629 1 19660
mp 556 19661 2053
mp 279 19628 19662
intro 19663
mp 19627 2053 19664
intro 19665
gen 19666
mp 19611 19624 19667
intro 19668
dne 19669
gen 19670
gen 19671
gen 19672
mp 567 19609 19673
intro 19674
mp 555 2053 14418
intro 19676
dne 19677
mp 270 2053 19678
mp 553 2053 2053
intro 19680
intro 19681
mp 555 2053 19682
intro 19683
dne 19684
spec 690 1 2053
= 1 14431
subst 19687 549 127 2053 14439
subst 10570 549 272 14440 19688
mp 273 19686 19689
intro 19690
mp 692 2053 19691
intro 19692
gen 19693
mp 552 19685 19694
intro 19695
dne 19696
mp 276 19679 19697
intro 19698
intro 19699
gen 19700
gen 19701
gen 19702
gen 19703
mp 561 19675 19704
intro 19705
= 535 168
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 533 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 545 19716
all 19717
= 7 168
imp 19719 89
all 19720
imp 19721 89
+ 1403 5
= 19723 0
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 19722 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
ind 545
+ 58 0
= 19735 0
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 467 19740
imp 19741 89
spec 19731 0 2053
mp 467 2053 18031
* 193 0
+ 19745 0
= 19746 0
spec 19737 0 2053
* 6 0
+ 19749 0
= 19750 1
mul0 193
law 19752
add0 19745
law 19754
subst 19751 19745 0 19753 19755
mp 19747 19748 19756
intro 19757
mp 19739 19744 19758
intro 19759
mp 19742 19743 19760
intro 19761
mp 19733 19734 19762
+ 789 5
= 19764 380
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 5131 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
mp 539 2053 2053
intro 19775
intro 19776
mp 541 2053 19777
intro 19778
dne 19779
+ 6673 5
= 19781 342
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
imp 17230 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
= 6 380
imp 19792 89
= 4096 342
imp 19794 89
all 19795
imp 19796 89
+ 789 168
= 19798 380
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 19797 19803
imp 19804 89
spec 19789 6 2053
imp 18061 89
imp 19807 4166
imp 2161 19808
spec 210 6 2053
spec 19809 380 19810
mp 13624 19811 2053
mp 19793 19812 2053
mp 19797 2053 19813
+ 534 6
= 19815 168
spec 19800 1 2053
+ 786 168
= 19818 1
s 535
s 14461
= 19821 193
refl 19820
law 19823
subst 19822 535 17 2053 19824
addS 534 5
law 19826
subst 19819 19820 168 19825 19827
mp 19816 19817 19828
intro 19829
mp 19802 19814 19830
intro 19831
mp 19805 19806 19832
intro 19833
mp 19791 2053 19834
intro 19835
+ 789 0
= 19837 380
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
imp 6535 19842
imp 19843 89
spec 19789 0 2053
spec 467 112 2053
mp 6535 2053 19846
* 380 193
+ 19848 0
= 19849 168
spec 19839 193 2053
+ 14864 0
= 19852 1
+ 534 380
= 14709 1
+ 64 1
+ 64 168
= 19856 19857
= 1 342
= 1 168
refl 6
law 19861
subst 19860 6 380 2053 19862
refl 380
law 19864
subst 19859 380 6 19863 19865
+ 58 6
refl 19867
law 19868
subst 19858 6 380 19866 19869
subst 19855 19815 168 19828 19870
mulS 380 1
law 19872
add0 19848
law 19874
subst 19853 19848 19854 19873 19875
subst 19853 19854 168 19871 19876
mp 19850 19851 19877
intro 19878
mp 19841 19847 19879
intro 19880
mp 19844 19845 19881
intro 19882
mp 19791 2053 19883
intro 19884
mp 19793 19836 19885
intro 19886
dne 19887
mp 19791 2053 19888
intro 19889
gen 19890
mp 538 19780 19891
intro 19892
dne 19893
intro 19894
mp 541 2053 14600
intro 19896
dne 19897
mp 533 19895 19898
mp 19774 2053 19899
intro 19900
gen 19901
mp 544 2053 19902
intro 19903
dne 19904
intro 19905
gen 19906
mp 19718 19763 19907
gen 19908
mp 547 19706 19909
intro 19910
imp 4171 515
imp 476 19912
all 19913
imp 19914 519
imp 19915 89
imp 19916 89
imp 476 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 527 19922
all 19923
imp 3256 515
imp 476 19925
all 19926
imp 19927 200
imp 19928 89
imp 19929 89
imp 476 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
ind 527
= 59 168
imp 19937 89
all 19938
imp 19939 89
imp 3256 19940
imp 476 19941
all 19942
imp 102 89
imp 19943 19944
imp 19945 89
imp 19946 89
imp 467 19947
imp 19948 89
spec 19933 193 2053
= 463 0
imp 19951 89
all 19952
imp 19953 89
spec 181 0 2053
imp 108 476
imp 472 19956
all 19957
spec 125 51 2053
spec 19958 1 19959
spec 19957 0 19960
mp 476 19961 2053
mp 3256 19962 2053
mp 19954 19955 19963
intro 19964
dne 19965
intro 19966
intro 19967
gen 19968
mp 19943 2053 19969
mp 102 19970 14254
intro 19971
mp 19946 19744 19972
intro 19973
mp 19949 19950 19974
intro 19975
mp 19935 19936 19976
= 8 342
imp 19978 89
all 19979
imp 19980 89
imp 19981 515
imp 476 19982
all 19983
imp 853 89
imp 19984 19985
imp 19986 89
imp 19987 89
imp 476 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
* 5 168
= 463 19994
imp 19995 89
all 19996
imp 19997 89
* 17 380
= 59 19999
imp 20000 89
all 20001
imp 20002 89
imp 4171 20003
imp 476 20004
all 20005
= 113 19994
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
imp 20006 20011
imp 20012 89
imp 20013 89
imp 19998 20014
imp 20015 89
spec 19991 19287 2053
= 463 168
imp 20018 89
all 20019
imp 20020 89
spec 483 1 2053
spec 482 6 20022
mp 476 20023 2053
spec 467 5 2053
mp 20021 20024 20025
mp 19998 2053 20026
imp 19860 89
= 70 112
imp 20029 89
all 20030
imp 20031 89
= 70 148
imp 20033 89
all 20034
imp 20035 89
imp 20032 20036
spec 496 1 2053
spec 495 5 20038
spec 20037 168 20039
imp 594 642
imp 476 20041
spec 20042 1 2053
mp 476 20043 2053
spec 498 17 17353
spec 209 168 17351
mp 4171 20046 2053
mp 20028 20047 2053
mp 533 20045 20048
mp 511 20044 20049
mp 515 20040 20050
mp 20003 2053 20051
intro 20052
= 64 19994
spec 20001 5 2053
= 2287 19999
subst 2140 1 168 2053 2145
* 1 380
= 534 20058
spec 66 168 2053
spec 20059 5 20060
subst 20056 168 1 20057 20061
mp 20054 20055 20062
intro 20063
mp 20003 2053 20064
intro 20065
mp 20028 20053 20066
intro 20067
dne 20068
intro 20069
intro 20070
gen 20071
mp 20006 2053 20072
= 8 19994
imp 20074 89
all 20075
imp 20076 89
spec 13414 1 13415
spec 15086 19287 20078
mp 121 20079 2053
spec 506 1 2053
spec 505 6 20081
mp 20021 20082 20025
mp 20077 20080 20083
mp 20010 20073 20084
intro 20085
mp 20013 20027 20086
intro 20087
mp 20016 20017 20088
intro 20089
intro 20090
mp 121 2053 2053
intro 20092
intro 20093
mp 520 2053 20094
intro 20095
dne 20096
mp 121 20091 20097
intro 20098
mp 518 2053 2053
intro 20100
intro 20101
mp 520 2053 20102
intro 20103
dne 20104
mp 518 20099 20105
intro 20106
mp 521 2053 2053
intro 20108
intro 20109
mp 523 2053 20110
intro 20111
dne 20112
mp 521 20107 20113
intro 20114
mp 523 2053 13585
intro 20116
dne 20117
mp 476 20115 20118
intro 20119
mp 524 20120 2053
mp 19993 2053 20121
intro 20122
gen 20123
mp 526 2053 20124
intro 20125
dne 20126
intro 20127
gen 20128
mp 19924 19977 20129
gen 20130
mp 529 19911 20131
intro 20132
+ 15600 1
= 20134 69
imp 20135 89
all 20136
imp 20137 89
= 25 15600
imp 20139 89
all 20140
imp 20141 89
= 113 16371
imp 20143 89
all 20144
imp 20145 89
+ 16371 1
= 20147 5
imp 20148 89
all 20149
imp 20150 89
imp 20151 121
imp 20146 20152
spec 15087 5601 15088
spec 20153 59 20154
= 5 5601
imp 4965 121
spec 110 5 2053
spec 20157 5601 20158
= 1 15600
refl 5601
law 20161
subst 20160 5601 5 15618 20162
mp 20156 20159 20163
mp 20142 20155 20164
= 20147 148
imp 20166 89
all 20167
imp 20168 89
imp 476 20169
imp 4864 20170
= 147 16382
imp 20172 89
all 20173
imp 20174 89
imp 108 20175
imp 4920 20176
all 20177
= 3482 112
imp 20179 89
all 20180
imp 20181 89
+ 5695 1
= 20183 148
imp 20184 89
all 20185
imp 20186 89
imp 108 20187
imp 20182 20188
all 20189
all 20190
spec 157 5 2053
spec 20191 5 20192
spec 20178 51 20193
spec 20171 1 20194
mp 5309 20195 13618
mp 476 20196 2053
mp 20138 20165 20197
intro 20198
gen 20199
gen 20200
mp 507 20133 20201
intro 20202
+ 18064 1
= 20204 18062
imp 20205 89
all 20206
imp 20207 89
= 7994 18
imp 20209 89
all 20210
imp 20211 89
imp 20212 15084
all 20213
spec 166 5 2053
spec 20214 1 20215
spec 164 51 20216
= 169 18062
imp 20218 89
all 20219
imp 20220 89
= 20204 168
imp 20222 89
all 20223
imp 20224 89
+ 16515 1
= 20226 380
imp 20227 89
all 20228
imp 20229 89
= 20226 5
imp 20231 89
all 20232
imp 20233 89
imp 2161 20234
imp 20230 20235
+ 15755 1
= 20237 17
imp 20238 89
all 20239
imp 20240 89
= 20237 5
imp 20242 89
all 20243
imp 20244 89
imp 108 20245
imp 20241 20246
all 20247
spec 125 18062 2053
spec 20248 6 20249
spec 20236 18090 20250
= 18062 6
imp 18066 20234
spec 110 18062 2053
spec 20253 6 20254
subst 19860 6 7556 18079 19862
subst 18066 7556 6 20256 18063
mp 20252 20255 20257
mp 20225 20251 20258
= 7 18062
imp 20260 89
all 20261
imp 20262 89
= 381 168
imp 20264 89
all 20265
imp 20266 89
imp 186 2161
imp 20267 20268
spec 11197 193 11198
spec 20269 18090 20270
mp 173 20271 2053
= 193 18090
imp 18089 186
spec 110 193 2053
spec 20274 18090 20275
subst 18093 18090 463 18092 18107
subst 18089 463 18090 20277 18109
mp 20273 20276 20278
mp 20263 20272 20279
mp 20221 20259 20280
mp 20208 20217 20281
intro 20282
gen 20283
gen 20284
mp 500 20203 20285
intro 20286
= 9001 579
imp 20288 89
all 20289
imp 20290 89
* 112 64
= 20292 69
spec 20289 64 2053
* 127 5690
= 20295 1
* 485 5
* 16382 17
= 20298 2287
refl 20297
law 20300
subst 20299 485 17 2053 20301
= 1 20298
spec 8986 1 8987
spec 16417 5 20304
subst 20303 20297 20292 20305 20301
subst 20296 20297 69 20302 20306
mp 20293 20294 20307
intro 20308
mp 20291 2053 20309
intro 20310
gen 20311
mp 488 2053 20312
intro 20313
dne 20314
intro 20315
gen 20316
gen 20317
gen 20318
mp 497 20287 20319
intro 20320
+ 17627 1
= 20322 69
imp 20323 89
all 20324
imp 20325 89
= 463 17627
imp 20327 89
all 20328
imp 20329 89
= 20322 5
imp 20331 89
all 20332
imp 20333 89
imp 20334 476
imp 20330 20335
spec 19958 17627 19959
spec 20336 59 20337
= 51 17627
= 51 1
imp 20340 476
spec 110 51 2053
spec 20341 17627 20342
= 1 17627
refl 17627
law 20345
subst 20344 17627 51 17642 20346
mp 20339 20343 20347
mp 20330 20338 20348
= 20322 148
imp 20350 89
all 20351
imp 20352 89
imp 476 20353
imp 719 20354
= 15144 16382
imp 20356 89
all 20357
imp 20358 89
imp 108 20359
imp 590 20360
all 20361
spec 15159 5 15160
spec 20362 51 20363
spec 20355 1 20364
mp 472 20365 2053
mp 476 20366 2053
mp 20326 20349 20367
intro 20368
intro 20369
gen 20370
gen 20371
mp 484 20321 20372
intro 20373
imp 97 467
spec 175 0 2053
spec 20375 1 20376
mp 97 20377 3284
gen 20378
mp 468 20374 20379
intro 20380
= 51 252
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
imp 250 20386
imp 20387 89
= 51 272
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 270 20393
imp 20394 89
= 51 291
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 289 20400
imp 20401 89
imp 20395 20402
imp 447 20403
all 20404
all 20405
imp 20388 89
imp 20406 20407
imp 20408 89
imp 20409 89
imp 20388 20410
imp 20411 89
imp 20412 89
all 20413
imp 20414 89
spec 460 51 2053
s 17627
= 244 20417
imp 20418 89
all 20419
imp 20420 89
* 1 20417
+ 20422 51
= 51 20423
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
imp 20421 20428
imp 20429 89
* 168 51
s 20431
= 7 20432
imp 20433 89
all 20434
imp 20435 89
* 1 20432
+ 20437 5
= 51 20438
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
imp 20436 20443
imp 20444 89
* 283 51
s 20446
= 282 20447
imp 20448 89
all 20449
imp 20450 89
* 1 20447
+ 20452 280
= 51 20453
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
imp 20451 20458
imp 20459 89
imp 20445 20460
imp 447 20461
all 20462
all 20463
imp 20430 89
imp 20464 20465
imp 20466 89
imp 20467 89
imp 20430 20468
imp 20469 89
spec 20413 51 2053
+ 243 0
= 20472 20417
spec 20419 0 2053
= 20472 1
+ 51 51
= 1 20417
= 20417 1
= 1 20476
= 20476 1
+ 51 0
s 20481
= 20482 193
refl 20482
law 20484
subst 20483 20481 51 5139 20485
addS 51 0
law 20487
subst 20480 20482 243 20486 20488
refl 20476
law 20490
subst 20479 20476 243 20489 20491
= 20417 193
refl 20417
law 20494
subst 20493 17627 51 17642 20495
subst 20478 243 20476 20492 20496
subst 20477 20417 20476 20497 20495
+ 20476 0
add0 20476
law 20500
= 20472 18095
refl 20472
law 20503
subst 20502 243 20476 20492 20504
subst 20475 20499 20476 20501 20505
subst 20475 20476 20417 20498 20506
mp 20473 20474 20507
intro 20508
mp 20421 2053 20509
* 0 20417
+ 20511 51
= 51 20512
spec 20425 0 2053
= 1 20512
= 20512 1
+ 0 51
spec 3 51 2053
= 20512 18090
= 20511 1
* 0 20476
spec 49 20476 2053
= 20511 48
refl 20511
law 20524
subst 20523 20417 20476 20497 20525
subst 20520 20521 0 20522 20526
refl 20512
law 20528
subst 20519 20511 0 20527 20529
subst 20516 20517 51 20518 20530
subst 20515 20512 51 20531 20529
mp 20513 20514 20532
intro 20533
mp 20427 20510 20534
intro 20535
mp 20430 2053 20536
mp 20464 2053 13668
mp 20430 20538 20536
intro 20539
mp 20467 20537 20540
intro 20541
mp 20470 20471 20542
intro 20543
mp 20415 20416 20544
intro 20545
mp 462 20381 20546
intro 20547
intro 3098
mp 239 2053 20549
spec 11197 1 11198
spec 17124 5 20551
mp 186 20552 2053
mp 204 20553 2053
mp 5304 13654 20554
intro 20555
dne 20556
intro 20557
mp 437 20550 20558
intro 20559
intro 20560
gen 20561
gen 20562
mp 443 20548 20563
intro 20564
imp 2140 89
spec 209 5 17351
imp 519 511
spec 206 5 2053
spec 20568 1 20569
mp 200 20570 2053
mp 204 20567 20571
spec 20157 1 20158
subst 2140 1 5 2053 2145
mp 104 20573 20574
mp 108 2053 20575
intro 20576
mp 20566 20572 20577
intro 20578
gen 20579
gen 20580
mp 237 20565 20581
intro 20582
imp 117 89
= 221 220
* 112 193
= 220 20586
imp 20587 4212
imp 1770 20588
= 20586 221
= 112 5
imp 20590 20591
imp 15084 20592
all 20593
spec 226 5 2053
spec 20594 17 20595
spec 20589 1 20596
imp 19985 594
spec 206 17 2053
spec 20598 5 20599
mp 20584 20600 2053
mp 605 20597 20601
* 112 6
= 1 20603
refl 220
law 20605
subst 20604 220 221 2053 20606
mp 20585 20602 20607
subst 4855 5 17 20608 5117
mp 37 2053 20609
intro 20610
= 20586 220
imp 20612 4210
imp 132 20613
* 127 193
= 20615 221
= 127 5
imp 20616 20617
imp 13411 20618
all 20619
spec 226 17 2053
spec 20620 5 20621
spec 20614 1 20622
mp 117 20623 2053
mp 222 20624 2053
mp 37 2053 20625
intro 20626
mp 20584 20611 20627
intro 20628
dne 20629
intro 20630
gen 20631
gen 20632
gen 20633
mp 230 20583 20634
intro 20635
= 19287 0
= 127 128
= 1 5428
refl 5347
law 20640
subst 20639 5347 112 16522 20641
subst 20638 0 1 3318 20642
subst 5682 113 17 2053 20643
intro 20644
= 19856 0
= 9254 0
imp 20647 191
spec 218 64 2053
spec 20648 1 20649
+ 5690 5
= 20651 1
= 1 19994
mulS 1 5
law 20654
refl 19287
law 20656
subst 20653 19287 19856 20655 20657
subst 20652 19287 0 2053 20658
mp 20646 20650 20659
mp 191 20645 20660
intro 20661
+ 20603 19287
+ 20603 0
= 20663 20664
+ 1 19994
= 20666 18095
= 19994 0
imp 20667 20668
+ 1 19999
= 20670 13
= 19999 5
imp 20671 20672
all 20673
spec 46 19287 2053
spec 20674 0 20675
spec 20669 20603 20676
* 127 168
+ 20678 19994
= 20679 1
* 113 6
* 7993 168
= 20682 1
* 17 6
* 112 168
= 20685 1
+ 20678 0
= 1 20687
add0 20603
law 20689
refl 20664
law 20691
subst 20688 20664 20603 20690 20692
= 1 20678
refl 20603
law 20695
subst 20694 20603 20684 2053 20696
subst 20686 20603 20664 20693 20697
* 1 168
= 20682 20699
refl 20681
law 20701
subst 20700 113 17 2053 20702
subst 20683 20684 20664 20698 20703
+ 8488 112
+ 64 20705
+ 1 20706
= 1 20682
* 13421 7556
+ 5 127
* 20710 18046
= 20711 1
+ 1 64
+ 20713 20705
+ 18321 1
+ 5 9254
= 20715 20716
spec 22 64 15547
spec 20717 20705 20718
* 1 7556
* 112 7556
+ 20720 20721
* 5 18046
* 127 18046
+ 20723 20724
= 20725 1
+ 20713 20721
+ 18321 20724
= 20728 20715
= 20724 1
+ 112 8488
spec 15973 8488 15974
+ 16371 148
* 127 51
+ 20734 146
= 20735 1
+ 112 148
+ 127 146
= 20738 128
refl 20737
law 20740
subst 20739 148 8488 16892 20741
= 20735 18631
spec 53 112 2053
refl 20733
law 20745
subst 20743 16371 112 20744 20746
subst 20736 20737 20731 20742 20747
* 127 463
+ 20734 9001
= 20749 20750
spec 18399 51 18400
spec 20751 5 20752
subst 20730 20733 20731 20748 20753
subst 20730 20731 20705 20732 20754
refl 20727
law 20756
subst 20729 20721 20705 20755 20757
+ 1 20724
= 20725 20759
= 20723 1
+ 52 64
+ 5601 5690
+ 1 5690
= 20763 20764
refl 20762
law 20766
subst 20765 52 1 5604 20767
spec 15660 5 15661
subst 20761 20762 20713 20768 20769
refl 20722
law 20771
subst 20760 20720 20713 20770 20772
subst 20726 20727 20714 20758 20773
* 20710 1
+ 59 9001
= 20775 20776
spec 79 112 15671
spec 20777 7556 20778
subst 20712 20722 20714 20774 20779
subst 20712 20714 20707 20719 20780
* 13421 6
* 20710 168
= 20783 20775
refl 20782
law 20785
subst 20784 6 7556 18079 20786
spec 15973 1 15974
subst 20700 113 13421 20788 20702
subst 20683 20782 20709 20787 20789
subst 20683 20709 20707 20781 20790
subst 20708 20681 20707 20791 20702
+ 20705 20713
+ 8534 127
+ 20794 18321
= 20795 1
+ 64 112
+ 1 20797
+ 8488 20798
+ 5690 127
+ 5 20800
+ 8534 20801
= 20802 1
+ 8488 20797
+ 1 20804
+ 8534 20800
+ 5 20806
= 20807 8
+ 8534 9254
+ 5690 17505
= 20809 20810
spec 18523 64 18524
spec 20811 112 20812
refl 20805
law 20814
subst 20808 20804 20706 20813 20815
spec 18523 1 18524
spec 17507 20797 20817
subst 20803 20805 20707 20816 20818
+ 112 20713
+ 8488 20820
+ 127 18321
+ 8534 20822
= 20823 17505
= 20822 1
+ 112 64
+ 1 20826
+ 127 5690
+ 5 20828
= 20829 8
spec 15973 64 15974
refl 20827
law 20832
subst 20830 20826 20797 20831 20833
spec 15994 64 15995
subst 20825 20827 20798 20834 20835
refl 20821
law 20837
subst 20824 20820 20798 20836 20838
+ 20794 1
+ 8534 128
= 20840 20841
+ 8490 5
+ 20843 1
= 20844 18519
all 20845
spec 23 8488 2053
spec 20846 112 20847
spec 20842 20713 20848
subst 20796 20821 20799 20839 20849
subst 20796 20799 20707 20819 20850
+ 20705 19287
+ 20794 19994
= 20853 20840
= 19994 1
= 19994 59
subst 20856 6 7556 18079 20657
subst 20855 20720 20713 20770 20857
refl 20852
law 20859
subst 20854 19287 20713 20858 20860
= 20679 20666
= 20678 1
= 20678 9001
subst 20864 6 7556 18079 20696
subst 20863 20721 20705 20755 20865
refl 20663
law 20867
subst 20862 20603 20705 20866 20868
subst 20680 20852 20793 20861 20869
subst 20680 20793 20707 20851 20870
subst 20680 20707 20681 20792 20871
subst 20680 20681 20664 20704 20872
mp 20665 20677 20873
mp 20637 20662 20874
mp 4210 2053 20875
intro 20876
gen 20877
mp 116 2053 20878
intro 20879
dne 20880
intro 20881
intro 20882
gen 20883
gen 20884
gen 20885
mp 227 20636 20886
intro 20887
+ 5 193
= 20889 0
= 193 0
imp 20890 20891
imp 217 20892
all 20893
= 18095 0
imp 20895 238
ind 217
mp 20896 20897 20549
= 9 0
nz 8
law 20900
s 18
= 20902 1
+ 17 6
= 1 20904
addS 5 1
law 20906
refl 20889
law 20908
subst 20905 20889 9 20907 20909
subst 20903 20889 0 2053 20910
mp 20899 20901 20911
intro 20912
dne 20913
intro 20914
intro 20915
gen 20916
mp 20894 20898 20917
gen 20918
mp 219 20888 20919
intro 20920
spec 12578 1 12579
mp 108 20922 2053
mp 187 20923 2053
mp 186 20552 20924
mp 204 20925 2053
mp 5304 13654 20926
intro 20927
dne 20928
intro 20929
intro 20930
gen 20931
gen 20932
mp 215 20921 20933
intro 20934
spec 1763 1 2053
= 4313 1
= 1 133
refl 135
law 20939
subst 20938 135 17 2053 20940
subst 2268 17 135 20941 2270
= 4313 128
+ 51 13421
+ 112 193
+ 127 6
= 1 20946
= 20946 1
+ 112 463
+ 127 7556
= 20950 1
+ 51 113
+ 51 7993
= 20953 463
refl 20952
law 20955
subst 20954 113 13421 20788 20956
+ 127 463
+ 51 128
= 20958 20959
spec 15985 51 15986
spec 20960 1 20961
subst 20951 20952 20944 20957 20962
= 20946 128
refl 20945
law 20965
subst 20964 193 463 18109 20966
subst 20948 20949 20944 20963 20967
subst 20947 20945 20944 20968 20966
+ 16326 1
+ 15733 5
= 20971 1
+ 15733 1
= 20973 20959
spec 7560 112 7561
spec 20974 1 20975
subst 20972 20952 20944 20957 20976
= 4313 13
refl 381
law 20979
subst 20978 380 16326 16532 20980
subst 20937 20970 20944 20977 20981
subst 20937 20944 20945 20969 20982
subst 20943 193 5 18841 20983
subst 20937 135 17 20942 20984
mp 1728 20936 20985
intro 20986
mp 1765 2053 20987
intro 20988
gen 20989
mp 196 3331 20990
intro 20991
dne 20992
mp 1731 2053 20993
intro 20994
= 112 113
= 1 5347
refl 5339
law 20998
subst 20997 5339 17 18469 20999
subst 20996 0 1 3318 21000
subst 2274 25 5 2053 21001
mp 37 2053 21002
intro 21003
dne 21004
mp 1731 2053 21005
intro 21006
mp 192 20995 21007
intro 21008
dne 21009
mp 1731 2053 21010
intro 21011
gen 21012
mp 107 2053 21013
intro 21014
dne 21015
intro 21016
intro 21017
gen 21018
gen 21019
mp 211 20935 21020
intro 21021
imp 1314 4105
all 21023
imp 206 21024
all 21025
imp 97 89
imp 21027 3256
all 21028
ind 206
mp 97 2053 3284
intro 21031
dne 21032
intro 21033
gen 21034
mp 21029 21030 21035
spec 175 1 2053
spec 174 17 21037
spec 20598 1 2053
= 343 6
imp 21040 89
all 21041
imp 21042 89
imp 853 21043
spec 175 17 2053
spec 21044 1 21045
mp 121 21046 2053
subst 4218 193 5 18841 21047
mp 1731 2053 21048
intro 21049
mp 519 21039 21050
mp 511 21038 21051
subst 19981 193 5 18841 21052
mp 3144 2053 21053
intro 21054
gen 21055
mp 196 3331 21056
intro 21057
dne 21058
mp 4105 2053 21059
intro 21060
spec 97 6 2053
subst 4171 0 1 3318 21062
mp 4105 2053 21063
intro 21064
mp 192 21061 21065
intro 21066
dne 21067
intro 21068
gen 21069
intro 21070
gen 21071
mp 21026 21036 21072
mp 207 21022 21073
intro 21074
imp 20891 89
= 6 193
imp 21077 89
all 21078
imp 21079 89
imp 21076 21080
imp 198 21081
all 21082
imp 238 89
= 0 193
imp 21085 89
all 21086
imp 21087 89
imp 21084 21088
ind 198
mp 238 2053 3098
intro 21091
dne 21092
intro 21093
mp 21089 21090 21094
= 193 193
spec 21078 1 2053
refl 193
law 21098
mp 21096 21097 21099
intro 21100
intro 21101
intro 21102
gen 21103
mp 21083 21095 21104
mp 199 21075 21105
intro 21106
spec 110 1 2053
spec 109 5 21108
subst 4855 5 1 2053 5117
mp 2140 21109 21110
mp 204 20553 21111
mp 5304 13654 21112
intro 21113
intro 21114
gen 21115
gen 21116
mp 190 21107 21117
intro 21118
nz 1
law 21120
= 20889 5337
+ 1 6
= 21123 18095
= 6 0
imp 21124 21125
+ 1 168
= 21127 13
= 168 5
imp 21128 21129
all 21130
spec 46 193 2053
spec 21131 0 21132
spec 21126 5 21133
= 20904 1
= 1 5339
refl 5337
law 21137
subst 21136 5337 5 5596 21138
subst 18045 5 5337 21139 2053
+ 17 7556
= 21141 1
+ 17 463
= 21143 18055
spec 15828 51 15829
spec 21144 1 21145
subst 21142 7558 18042 18053 21146
= 20904 25
subst 21148 193 463 18109 20909
subst 21135 16986 18042 21147 21149
subst 21135 18042 7 18084 21150
subst 21135 7 5337 21140 21151
mp 21122 21134 21152
mp 20891 21121 21153
mp 89 2053 21154
intro 21155
gen 21156
mp 179 2053 21157
intro 21158
dne 21159
intro 21160
gen 21161
mp 182 21119 21162
intro 21163
spec 20265 1 2053
+ 380 5
= 21166 193
= 1 135
refl 25
law 21169
subst 21168 25 5 2053 21170
subst 4855 5 25 21171 5117
= 21166 1
+ 51 42
s 25
s 135
= 1 21176
= 21176 1
+ 42 51
+ 5 112
+ 21180 51
= 21181 1
+ 1 18046
spec 16987 17 16989
+ 1 18064
+ 5 16515
= 21186 8
refl 21185
law 21188
subst 21187 18064 18046 18464 21189
+ 21180 1
= 21191 15826
spec 22 17 15547
spec 21192 51 21193
subst 21182 21185 21183 21190 21194
subst 21182 21183 21174 21184 21195
s 42
= 1 21181
+ 42 0
s 21199
+ 21180 0
s 21201
= 21202 193
add0 42
law 21204
refl 21200
law 21206
subst 21203 21199 42 21205 21207
addS 42 0
law 21209
subst 21182 21200 21197 21208 21210
refl 21179
law 21212
subst 21198 21179 21197 21211 21213
= 21176 193
spec 13422 1 13423
refl 21175
law 21217
subst 21215 25 42 21216 21218
subst 21178 21197 21179 21214 21219
subst 21178 21179 21174 21196 21220
subst 21177 21175 21174 21221 21218
+ 16326 5
= 21223 1
+ 51 135
= 21225 463
refl 18055
law 21227
subst 21226 25 42 21216 21228
= 20970 20952
spec 7560 17 7561
spec 21230 1 21231
subst 21224 18055 21174 21229 21232
= 21166 13
refl 169
law 21235
subst 21234 168 18046 18479 21236
subst 21173 18054 21174 21233 21237
subst 21173 21174 21175 21222 21238
subst 21167 25 5 21172 21239
mp 170 21165 21240
intro 21241
mp 20267 2053 21242
intro 21243
gen 21244
mp 107 2053 21245
intro 21246
dne 21247
intro 21248
gen 21249
gen 21250
mp 176 21164 21251
intro 21252
spec 130 1 2053
+ 113 5
= 21255 18
= 7994 113
= 7993 112
imp 21257 21258
= 13117 8
= 13116 5
imp 21260 21261
all 21262
spec 40 113 2053
spec 21263 17 21264
spec 21259 5 21265
+ 7993 17
= 21267 1
+ 1 21180
+ 133 5
= 1 21270
= 21270 1
+ 17 127
+ 21273 5
= 21274 1
+ 5 13421
spec 32 112 15844
+ 17 7993
= 21278 25
refl 15826
law 21280
subst 21279 113 13421 20788 21281
+ 21273 1
+ 17 128
= 21283 21284
spec 15506 112 15507
spec 21285 1 21286
subst 21275 15826 21276 21282 21287
subst 21275 21276 21269 21277 21288
= 21270 13
spec 15973 5 15974
refl 159
law 21292
subst 21290 135 21180 21291 21293
subst 21272 21191 21269 21289 21294
subst 21271 159 21269 21295 21293
+ 13421 5
+ 20710 17
= 21298 1
+ 1 135
+ 5 133
= 21301 8
refl 21300
law 21303
subst 21302 135 21180 21291 21304
+ 20710 1
= 21306 15993
spec 22 112 15547
spec 21307 5 21308
subst 21299 21300 21269 21305 21309
= 21267 42
refl 21255
law 21312
subst 21311 113 13421 20788 21313
subst 21268 21297 21269 21310 21314
subst 21268 21269 159 21296 21315
subst 21268 159 18 2053 21316
mp 21256 21266 21317
mp 114 21254 21318
intro 21319
mp 132 2053 21320
intro 21321
gen 21322
mp 162 2053 21323
intro 21324
dne 21325
intro 21326
gen 21327
gen 21328
gen 21329
mp 167 21253 21330
intro 21331
+ 8990 1
= 21333 146
imp 21334 89
all 21335
imp 21336 89
+ 8992 1
= 21338 8990
imp 21339 89
all 21340
imp 21341 89
+ 8488 9001
+ 8990 21343
= 21344 146
spec 21340 21343 2053
+ 8534 64
+ 8992 21347
= 21348 5724
= 1 15404
refl 701
law 21351
subst 21350 701 127 2053 21352
subst 2276 127 701 21353 2278
* 15404 5
+ 8534 21355
+ 8992 21356
* 15404 1
= 21357 21358
= 1 7993
refl 113
law 21361
subst 21360 113 17 2053 21362
subst 2268 17 113 21363 2270
= 21357 1
+ 8488 8490
+ 9030 21366
+ 64 21367
* 701 113
* 15404 7993
= 1 21370
= 21370 1
+ 5 241
* 21373 13421
+ 17 382
* 21375 20710
= 21376 1
+ 64 8488
+ 9030 8490
+ 21378 21379
+ 5690 8534
+ 6360 8507
+ 21381 21382
= 21383 1
+ 8488 21379
+ 64 21385
+ 8534 21382
+ 5690 21387
= 21388 9254
+ 8534 15478
+ 6360 17505
= 21390 21391
spec 18523 9030 18524
spec 21392 8490 21393
refl 21386
law 21395
subst 21389 21385 21367 21394 21396
+ 21381 1
= 21398 20810
spec 10163 8488 10164
spec 21399 21379 21400
subst 21384 21386 21368 21397 21401
* 5 13421
* 241 13421
+ 21403 21404
* 17 20710
* 382 20710
+ 21406 21407
= 21408 1
+ 21378 21404
+ 21381 21407
= 21411 21398
= 21407 1
+ 9038 8990
+ 6368 8992
= 21415 1
+ 9030 8990
+ 6360 8992
= 21418 15478
refl 21417
law 21420
subst 21419 8990 8490 8995 21421
+ 1 8992
= 21415 21423
refl 21414
law 21425
subst 21424 9038 9030 9043 21426
subst 21416 21417 21379 21422 21427
* 382 8
+ 6368 5674
= 21429 21430
spec 9118 1 9119
spec 21431 112 21432
subst 21413 21414 21379 21428 21433
refl 21410
law 21435
subst 21412 21404 21379 21434 21436
+ 1 21407
= 21408 21438
= 21406 1
+ 59 8488
+ 69 8534
= 21442 18343
refl 21441
law 21444
subst 21443 59 64 2290 21445
spec 72 112 9684
subst 21440 21441 21378 21446 21447
refl 21405
law 21449
subst 21439 21403 21378 21448 21450
subst 21409 21410 21380 21437 21451
* 21375 1
+ 70 5674
= 21453 21454
spec 9298 241 9299
spec 21455 13421 21456
subst 21377 21405 21380 21452 21457
subst 21377 21380 21368 21402 21458
* 21373 113
* 21375 7993
= 21461 21453
refl 21460
law 21463
subst 21462 113 13421 20788 21464
* 1 7993
= 21370 21466
spec 7661 5 7662
refl 21369
law 21469
subst 21467 701 21373 21468 21470
subst 21372 21460 21374 21465 21471
subst 21372 21374 21368 21459 21472
subst 21371 21369 21368 21473 21470
+ 9030 8488
+ 64 21475
+ 8490 21476
+ 6360 8534
+ 5690 21478
+ 8507 21479
= 21480 1
+ 8490 21475
+ 64 21482
+ 8507 21478
+ 5690 21484
= 21485 9254
= 21484 1
+ 8490 8488
+ 9030 21488
+ 8507 8534
+ 6360 21490
= 21491 15478
+ 8507 1
+ 1 8507
= 21493 21494
spec 15 8490 2053
spec 21495 8488 21496
refl 21489
law 21498
subst 21492 21488 21366 21497 21499
+ 8507 15478
+ 6360 21493
= 21501 21502
+ 8528 8
+ 8528 1
+ 5 21505
= 21504 21506
all 21507
spec 34 8490 2053
spec 21508 9030 21509
spec 21503 8488 21510
subst 21487 21489 21367 21500 21511
refl 21483
law 21513
subst 21486 21482 21367 21512 21514
+ 8507 9254
+ 5690 21493
= 21516 21517
spec 21508 64 21509
spec 21518 21475 21519
subst 21481 21483 21368 21515 21520
* 701 1
+ 8488 21522
+ 8490 21523
+ 8507 21356
= 21525 21493
= 21356 1
+ 64 9030
+ 8488 21528
+ 5690 6360
+ 8534 21530
= 21531 1
+ 8488 9030
+ 64 21533
+ 8534 6360
+ 5690 21535
= 21536 9254
spec 18344 9030 18345
refl 21534
law 21539
subst 21537 21533 21475 21538 21540
spec 20811 9030 20812
subst 21532 21534 21476 21541 21542
= 21356 17505
= 21355 1
* 21373 1
* 21375 5
= 21547 1
+ 59 9038
+ 69 6368
= 21550 1
+ 64 9038
+ 5690 6368
= 21553 9254
refl 21552
law 21555
subst 21554 9038 9030 9043 21556
= 21550 9698
refl 21549
law 21559
subst 21558 59 64 2290 21560
subst 21551 21552 21528 21557 21561
spec 21455 1 21456
subst 21548 21549 21528 21562 21563
= 21355 64
refl 21522
law 21566
subst 21565 701 21373 21468 21567
subst 21545 21546 21528 21564 21568
refl 21523
law 21570
subst 21544 21522 21528 21569 21571
subst 21527 21529 21476 21543 21572
refl 21524
law 21574
subst 21526 21523 21476 21573 21575
+ 1 21356
= 21357 21577
+ 8990 21523
refl 21579
law 21580
subst 21578 8990 8490 8995 21581
subst 21365 21524 21477 21576 21582
subst 21365 21477 21368 21521 21583
subst 21365 21368 21369 21474 21584
subst 21359 113 17 21364 21585
subst 21349 701 127 21354 21586
mp 21345 21346 21587
intro 21588
mp 21342 2053 21589
intro 21590
gen 21591
mp 116 2053 21592
intro 21593
dne 21594
mp 21337 2053 21595
intro 21596
gen 21597
mp 131 2053 21598
intro 21599
dne 21600
intro 21601
intro 21602
gen 21603
gen 21604
gen 21605
gen 21606
mp 158 21332 21607
intro 21608
+ 1033 1
= 21610 133
imp 21611 89
all 21612
imp 21613 89
+ 2402 1
= 21615 1033
imp 21616 89
all 21617
imp 21618 89
+ 1033 8
= 21620 133
spec 21617 8 2053
+ 2402 18
= 21623 13421
+ 15404 1
= 21623 21625
= 21623 1
+ 112 241
+ 5 21628
+ 1 21629
+ 701 113
+ 15404 7993
= 1 21632
= 21632 1
+ 21373 13421
+ 21375 20710
= 21636 1
+ 1 21628
+ 5 21638
spec 32 21628 15844
+ 241 13421
+ 5 21641
+ 382 20710
+ 17 21643
= 21644 25
= 21643 1
+ 1 1033
+ 5 2402
= 21648 8
spec 7661 112 7662
refl 21647
law 21651
subst 21649 1033 21628 21650 21652
+ 382 8
+ 5 1104
= 21654 21655
spec 7522 1 7523
spec 21656 112 21657
subst 21646 21647 21638 21653 21658
refl 21642
law 21660
subst 21645 21641 21638 21659 21661
+ 21375 1
+ 17 1104
= 21663 21664
spec 15506 241 15507
spec 21665 13421 21666
subst 21637 21642 21639 21662 21667
subst 21637 21639 21630 21640 21668
+ 21373 113
+ 21375 7993
= 21671 21663
refl 21670
law 21673
subst 21672 113 13421 20788 21674
+ 1 7993
= 21632 21676
refl 21631
law 21678
subst 21677 701 21373 21468 21679
subst 21634 21670 21635 21675 21680
subst 21634 21635 21630 21669 21681
subst 21633 21631 21630 21682 21679
+ 21628 13
+ 127 382
+ 21685 15556
= 21686 1
+ 1 21373
+ 112 21688
+ 5 21375
+ 127 21690
= 21691 1
+ 112 21373
+ 1 21693
+ 127 21375
+ 5 21695
= 21696 8
+ 127 25
= 21698 21284
spec 15985 5 15986
spec 21699 241 21700
refl 21694
law 21702
subst 21697 21693 21629 21701 21703
spec 15994 21373 15995
subst 21692 21694 21630 21704 21705
+ 241 13
+ 112 21707
+ 382 15556
+ 127 21709
= 21710 128
= 21709 1
+ 1 701
+ 5 15404
= 21714 8
refl 21713
law 21716
subst 21715 701 21373 21468 21717
spec 21656 5 21657
subst 21712 21713 21688 21718 21719
refl 21708
law 21721
subst 21711 21707 21688 21720 21722
+ 21685 1
+ 127 1104
= 21724 21725
+ 701 1
= 21727 15982
all 21728
spec 23 112 2053
spec 21729 241 21730
spec 21726 13 21731
subst 21687 21708 21689 21723 21732
subst 21687 21689 21630 21706 21733
+ 21628 8
+ 21685 18
= 21736 21724
refl 21735
law 21738
subst 21737 8 13 15786 21739
+ 1 18
= 21623 21741
refl 21620
law 21743
subst 21742 1033 21628 21650 21744
subst 21627 21735 21684 21740 21745
subst 21627 21684 21630 21734 21746
subst 21627 21630 21631 21683 21747
subst 21626 113 17 21364 21748
subst 21624 701 127 21354 21749
mp 21621 21622 21750
intro 21751
mp 21619 2053 21752
intro 21753
gen 21754
mp 116 2053 21755
intro 21756
dne 21757
mp 21614 2053 21758
intro 21759
gen 21760
mp 131 2053 21761
intro 21762
dne 21763
intro 21764
intro 21765
gen 21766
gen 21767
gen 21768
gen 21769
mp 145 21609 21770
intro 21771
= 7995 17
spec 20180 8 2053
+ 241 18
= 21775 1
= 21775 13
= 1 13116
subst 21778 7993 112 2053 13245
subst 3619 112 7993 21779 3621
+ 1 20710
+ 13116 5
= 1 21782
= 21782 1
+ 13418 5
= 21785 1
+ 5 10636
spec 32 127 15844
+ 17 701
= 21789 25
spec 10143 1 10144
refl 15993
law 21792
subst 21790 128 10636 21791 21793
+ 13418 1
+ 17 3482
= 21795 21796
spec 15506 127 15507
spec 21797 1 21798
subst 21786 15993 21787 21794 21799
subst 21786 21787 21781 21788 21800
= 21782 13
spec 10143 5 10144
refl 7994
law 21804
subst 21802 7993 20710 21803 21805
subst 21784 21306 21781 21801 21806
subst 21783 7994 21781 21807 21805
+ 127 13
+ 241 15556
= 21810 1
+ 5 13116
= 21812 8
refl 21676
law 21814
subst 21813 7993 20710 21803 21815
all 21656
spec 34 127 2053
spec 21817 1 21818
spec 15984 5 21819
subst 21811 21676 21781 21816 21820
= 21775 3482
refl 7995
law 21823
subst 21822 8 13 15786 21824
subst 21776 21809 21781 21821 21825
subst 21776 21781 7994 21808 21826
subst 21777 7993 112 21780 21827
subst 21776 113 17 21364 21828
mp 21773 21774 21829
intro 21830
mp 20182 2053 21831
intro 21832
gen 21833
mp 116 2053 21834
intro 21835
dne 21836
mp 15084 2053 21837
intro 21838
gen 21839
mp 116 2053 21840
intro 21841
dne 21842
intro 21843
intro 21844
gen 21845
gen 21846
gen 21847
mp 126 21772 21848
intro 21849
= 5337 1
spec 106 0 2053
= 5339 1
subst 21853 5 1 2053 5596
mp 21851 21852 21854
intro 21855
intro 21856
gen 21857
gen 21858
mp 111 21850 21859
intro 21860
= 18090 193
spec 100 51 2053
= 1 6
subst 21864 193 463 18109 21099
subst 18094 463 193 21865 18092
mp 21862 21863 21866
intro 21867
gen 21868
mp 103 21861 21869
intro 21870
spec 95 1 2053
spec 3 1 2053
mp 3 21872 21873
intro 21874
gen 21875
mp 98 21871 21876
intro 21877
= 18095 1
spec 90 0 2053
mp 21879 21880 18099
intro 21881
gen 21882
mp 93 21878 21883
intro 21884
* 69 193
* 17 221
= 21886 21887
imp 84 21888
all 21889
* 5 2285
= 411 21891
ind 84
* 5 0
* 17 0
= 21895 70
= 1 21894
mul0 1
law 21898
refl 2285
law 21900
subst 21897 2285 0 21899 21901
refl 21894
law 21903
subst 21896 0 2285 21902 21904
= 1 21895
mul0 5
law 21907
subst 21906 21894 0 21908 21904
subst 2093 21894 21891 21905 21909
mul0 59
law 21911
subst 2281 0 21891 21910 21912
mp 21892 21893 21913
* 579 6
= 21915 1
+ 82 69
* 579 5
+ 21918 579
= 21919 1
+ 83 69
+ 18764 579
= 21922 1
+ 59 5
* 17 21924
+ 69 17
* 112 21926
= 21927 485
= 1 20684
mulS 5 1
law 21930
refl 221
law 21932
subst 21929 221 21924 21931 21933
refl 21925
law 21935
subst 21928 21924 221 21934 21936
= 1 21927
+ 69 1
* 112 21939
+ 18764 485
= 21940 21941
spec 16385 59 16386
spec 21942 5 21943
subst 21938 21925 21921 21944 21936
subst 21923 21925 21887 21937 21945
= 21919 17851
refl 21917
law 21948
subst 21947 82 83 2053 21949
subst 21920 21921 21887 21946 21950
mulS 69 1
law 21952
subst 21916 21917 21887 21951 21953
intro 21954
gen 21955
mp 21890 21914 21956
gen 21957
gen 21958
mp 87 21885 21959
intro 21960
* 6607 5
= 21962 1
* 1 18
* 5 6607
= 21965 1
+ 2287 64
+ 8488 5690
= 21968 1
+ 70 64
+ 148 5690
+ 148 1
= 21971 21972
spec 66 1 2053
spec 65 5 21974
refl 21970
law 21976
subst 21973 64 59 21975 21977
= 21968 20764
spec 65 17 21974
refl 21967
law 21981
subst 21979 2287 70 21980 21982
subst 21969 21970 77 21978 21983
* 5 113
+ 8488 59
= 21985 21986
spec 73 17 15646
spec 21987 5 21988
subst 21966 21967 77 21984 21989
* 6607 1
* 1 6607
= 21991 21992
spec 66 18 2053
spec 21993 1 21994
subst 21963 21964 77 21990 21995
gen 21996
gen 21997
gen 21998
mp 81 21961 21999
intro 22000
* 17 20889
+ 69 220
= 22002 22003
imp 72 22004
all 22005
* 5 18095
+ 59 21894
= 22007 22008
ind 72
* 17 5337
= 22011 1
= 69 1
+ 59 0
+ 69 0
= 22015 21939
refl 22014
law 22017
subst 22016 0 21894 21909 22018
= 1 22015
add0 59
law 22021
subst 22020 22014 59 22022 22018
subst 22013 22014 22008 22019 22023
= 22011 70
refl 22007
law 22026
subst 22025 18095 1 18099 22027
subst 22012 59 22008 22024 22028
mp 22009 22010 22029
* 112 20904
= 22031 1
* 17 9
* 112 20902
= 22034 1
+ 68 17
* 112 18
+ 22037 112
= 22038 1
+ 71 17
+ 579 148
+ 22041 112
= 22042 1
+ 70 17
+ 69 22044
+ 148 112
+ 579 22046
+ 579 1
= 22047 22048
mulS 17 1
law 22050
subst 20604 220 22044 22051 20606
refl 22045
law 22053
subst 22049 22044 220 22052 22054
+ 22041 1
+ 579 21972
= 22056 22057
+ 10337 5
+ 22059 1
+ 10337 8
= 22060 22061
all 22062
spec 23 69 2053
spec 22063 70 22064
spec 22058 17 22065
subst 22043 22045 22003 22055 22066
= 22038 13421
refl 22036
law 22069
subst 22068 68 71 2053 22070
subst 22039 22040 22003 22067 22071
mulS 17 8
law 22073
subst 22035 22036 22003 22072 22074
= 22031 485
refl 22002
law 22077
subst 22076 20889 9 20907 22078
subst 22032 22033 22003 22075 22079
intro 22080
gen 22081
mp 22006 22030 22082
gen 22083
gen 22084
mp 75 22001 22085
intro 22086
= 221 19622
imp 65 22088
all 22089
= 2285 48
ind 65
= 21894 1
* 0 5
= 1 22094
spec 49 1 2053
refl 48
law 22097
subst 22095 48 0 22096 22098
subst 22093 0 48 22099 21899
mp 22091 22092 22100
= 20684 1
= 21926 1
+ 64 5
= 1 12594
spec 62 1 2053
spec 61 5 22106
refl 19622
law 22108
subst 22105 19622 22104 22107 22109
= 21926 42
refl 21924
law 22112
subst 22111 59 64 2053 22113
subst 22103 22104 19622 22110 22114
subst 22102 21924 19622 22115 21931
intro 22116
gen 22117
mp 22090 22101 22118
gen 22119
mp 67 22087 22120
intro 22121
* 6 193
+ 221 193
= 22123 22124
imp 61 22125
all 22126
+ 2285 0
= 19745 22128
ind 61
= 19749 1
+ 21894 0
= 1 22132
add0 2285
law 22134
refl 22128
law 22136
subst 22133 22128 2285 22135 22137
subst 2093 2285 22128 22138 21902
subst 22131 0 22128 22139 19753
mp 22129 22130 22140
* 168 6
= 22142 1
+ 280 168
= 22144 1
+ 60 6
+ 69 5
+ 22147 168
= 22148 1
+ 60 5
s 22150
+ 22147 17
s 22152
= 22153 1
+ 21924 1
s 22155
+ 21926 5
s 22157
= 22158 1
+ 21924 193
+ 21926 6
= 22161 21123
refl 22160
law 22163
subst 22162 21924 221 21934 22164
= 1 22161
addS 21924 1
law 22167
subst 22166 22160 22156 22168 22164
subst 22159 22160 22124 22165 22169
= 22153 193
+ 22147 1
+ 21939 5
= 22172 22173
+ 671 1
+ 22048 5
= 22175 22176
all 22177
spec 29 59 2053
spec 22178 1 22179
spec 22174 5 22180
refl 22151
law 22182
subst 22171 22150 22155 22181 22183
subst 22154 22156 22124 22170 22184
addS 60 5
law 22186
subst 22149 22151 22124 22185 22187
= 22144 21127
subst 22189 58 60 2053 19869
subst 22145 22146 22124 22188 22190
mulS 6 1
law 22192
subst 22143 19867 22124 22191 22193
intro 22194
gen 22195
mp 22127 22141 22196
gen 22197
mp 63 22122 22198
intro 22199
* 51 193
= 22201 193
imp 56 22202
all 22203
* 51 0
= 22205 0
ind 56
mul0 51
law 22208
mp 22206 22207 22209
* 51 6
= 22211 1
+ 55 51
+ 245 51
= 22214 1
+ 55 0
s 22216
+ 245 0
s 22218
= 22219 1
s 55
= 246 193
refl 22221
law 22223
subst 22222 55 1 2053 22224
= 22219 193
add0 55
law 22227
refl 22217
law 22229
subst 22226 22216 55 22228 22230
subst 22220 22221 193 22225 22231
addS 55 0
law 22233
subst 22215 22217 193 22232 22234
mulS 51 1
law 22236
subst 22212 22213 193 22235 22237
intro 22238
gen 22239
mp 22204 22210 22240
mp 57 22200 22241
intro 22242
= 5601 1
+ 2285 1
+ 21894 5
= 22246 1
= 22246 13
refl 22245
law 22249
subst 22248 2285 0 21899 22250
subst 22247 2 1 21873 22251
mulS 1 0
law 22253
subst 22244 22245 1 22252 22254
gen 22255
mp 54 22243 22256
intro 22257
* 0 193
= 22259 0
imp 49 22260
all 22261
* 0 0
= 22263 0
ind 49
mul0 0
law 22266
mp 22264 22265 22267
* 0 6
= 22269 1
+ 48 0
+ 22094 0
= 22272 1
add0 48
law 22274
subst 22273 48 0 2053 22275
mulS 0 1
law 22277
subst 22270 22271 0 22276 22278
intro 22279
gen 22280
mp 22262 22268 22281
mp 50 22258 22282
intro 22283
= 113 25
imp 22285 4210
= 128 8
imp 22287 20617
all 22288
spec 40 17 2053
spec 22289 5 22290
spec 22286 1 22291
= 135 1
= 21180 1
spec 14 5 18091
subst 22294 13 8 22295 2053
subst 22293 42 8 22296 21216
mp 36 22292 22297
intro 22298
gen 22299
gen 22300
gen 22301
mp 47 22284 22302
intro 22303
+ 17 193
= 22305 20889
imp 22306 37
imp 38 22307
all 22308
= 5337 18095
imp 22310 104
ind 38
subst 21853 18095 1 18099 2053
subst 4965 5337 1 22313 21139
intro 22314
mp 22311 22312 22315
= 21175 9
inj 25 8
law 22318
+ 112 6
= 22320 1
subst 22321 20889 9 20907 2053
= 1 22320
addS 17 1
law 22324
refl 22305
law 22326
subst 22323 22305 21175 22325 22327
subst 21178 22305 9 22322 22328
mp 22317 22319 22329
mp 36 2053 22330
intro 22331
intro 22332
gen 22333
mp 22309 22316 22334
gen 22335
gen 22336
mp 41 22304 22337
intro 22338
+ 112 18
= 22340 1
+ 6607 5
= 22342 1
+ 15556 1
+ 17 112
+ 22345 1
= 22346 16245
spec 15506 17 15507
spec 22347 1 22348
= 22342 13
spec 13422 5 13423
refl 19
law 22352
subst 22350 18 15556 22351 22353
subst 22343 22344 31 22349 22354
= 1 22342
+ 6607 1
= 22357 16244
spec 7997 5 7998
spec 22358 1 22359
subst 22356 19 20 22360 22353
subst 22341 19 31 22355 22361
gen 22362
gen 22363
gen 22364
mp 35 22339 22365
intro 22366
+ 17 13
+ 135 17
= 1 22369
spec 7997 1 7998
spec 15505 5 22371
refl 26
law 22373
subst 22370 26 22368 22372 22374
= 22340 113
refl 20
law 22377
subst 22376 8 13 15786 22378
subst 22341 22368 26 22375 22379
subst 22343 20 26 22380 22360
gen 22381
gen 22382
gen 22383
mp 30 22367 22384
intro 22385
+ 18 193
+ 17 20889
= 22387 22388
imp 21 22389
all 22390
+ 8 0
+ 5 18095
= 22392 22393
ind 21
+ 18 0
= 22396 1
= 18 25
= 1 5337
refl 18095
law 22400
subst 22399 18095 1 18099 22401
subst 22398 1 18095 22402 5143
add0 8
law 22404
subst 22397 8 22393 22403 22405
mp 22394 22395 22406
+ 6607 6
= 22408 1
s 19
s 22342
= 22411 1
s 20
s 22340
= 22414 1
+ 17 9
+ 112 20902
= 22417 113
refl 22416
law 22419
subst 22418 9 20889 20910 22420
= 1 22417
addS 17 8
law 22423
subst 22422 22416 22413 22424 22420
subst 22415 22416 22388 22421 22425
= 22411 193
refl 22410
law 22428
subst 22427 19 20 2053 22429
subst 22412 22413 22388 22426 22430
addS 18 1
law 22432
subst 22409 22410 22388 22431 22433
intro 22434
gen 22435
mp 22391 22407 22436
gen 22437
gen 22438
mp 24 22386 22439
intro 22440
= 20889 18037
imp 14 22442
all 22443
= 18095 2
ind 14
= 1 11622
refl 2
law 22448
subst 22447 2 1 21873 22449
subst 21851 1 2 22450 18099
mp 22445 22446 22451
s 13
= 1 18040
spec 11 1 2053
spec 10 5 22455
subst 22454 18037 22453 22456 18111
= 20902 193
refl 9
law 22459
subst 22458 8 13 2053 22460
subst 20903 22453 18037 22457 22461
subst 21135 9 18037 22462 20907
intro 22463
gen 22464
mp 22444 22452 22465
gen 22466
mp 16 22441 22467
intro 22468
+ 6 193
s 20889
= 22470 22471
imp 10 22472
all 22473
+ 193 0
= 22475 18096
ind 10
+ 6 0
= 22478 1
subst 21077 1 18095 22402 21099
add0 193
law 22481
subst 22479 193 18096 22480 22482
mp 22476 22477 22483
+ 168 6
= 22485 1
s 7
s 18043
= 22488 1
s 9
s 20902
= 22491 193
refl 22490
law 22493
subst 22492 9 20889 20910 22494
= 22488 193
refl 22487
law 22497
subst 22496 7 9 2053 22498
subst 22489 22490 22471 22495 22499
addS 6 1
law 22501
subst 22486 22487 22471 22500 22502
intro 22503
gen 22504
mp 22474 22484 22505
gen 22506
mp 12 22469 22507
intro 22508
+ 0 193
= 22510 193
imp 3 22511
all 22512
+ 0 0
= 22514 0
ind 3
mp 22515 22516 5239
+ 0 6
= 22518 1
s 2
s 11622
= 22521 193
refl 22520
law 22523
subst 22522 2 1 2053 22524
addS 0 1
law 22526
subst 22519 22520 193 22525 22527
intro 22528
gen 22529
mp 22513 22517 22530
mp 4 22509 22531"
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
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = 0))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = 0))))))) :=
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
