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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n8
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n13
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
v n4
* 2 52
+ 58 10
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
* 42 10
s 67
+ 68 2
s 42
* 70 4
s 71
= 69 72
imp 73 6
all 74
imp 75 6
* 2 72
+ 77 67
= 57 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
imp 66 85
imp 48 86
all 87
all 88
v n11
s 90
* 91 10
s 92
= 3 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 0
= 32 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 89 107
imp 108 6
imp 109 6
imp 41 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
= 43 90
imp 119 6
all 120
imp 121 6
imp 122 86
all 123
all 124
s 57
+ 126 2
v n9
s 128
* 129 10
s 130
= 127 131
imp 132 6
all 133
imp 134 6
* 2 131
+ 136 57
= 32 137
imp 138 6
all 139
imp 140 6
imp 141 6
imp 135 142
imp 143 6
imp 144 6
imp 125 145
imp 146 6
imp 147 6
imp 41 148
imp 149 6
imp 150 6
all 151
imp 152 6
imp 153 6
all 154
imp 155 6
= 43 21
imp 157 6
all 158
imp 159 6
imp 160 86
all 161
all 162
s 4
+ 164 2
s 19
* 166 10
s 167
= 165 168
imp 169 6
all 170
imp 171 6
* 2 168
+ 173 4
= 32 174
imp 175 6
all 176
imp 177 6
imp 178 6
imp 172 179
imp 180 6
imp 181 6
imp 163 182
imp 183 6
imp 184 6
imp 41 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 6
all 191
imp 192 6
* 10 2
* 194 0
= 195 32
imp 196 6
imp 193 197
imp 198 6
imp 199 6
imp 156 200
imp 201 6
imp 202 6
imp 118 203
imp 204 6
imp 205 6
imp 22 206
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
imp 18 220
imp 221 6
imp 13 222
imp 223 6
+ 0 57
s 225
+ 226 2
= 227 4
imp 228 6
all 229
imp 230 6
= 2 11
imp 231 232
= 14 225
imp 234 6
all 235
imp 236 6
v n7
+ 21 238
= 20 239
v n12
+ 44 241
= 43 242
imp 243 6
all 244
imp 245 6
imp 246 86
all 247
all 248
v n10
+ 90 250
s 251
* 252 10
s 253
= 3 254
imp 255 6
all 256
imp 257 6
* 2 254
+ 259 0
= 32 260
imp 261 6
all 262
imp 263 6
imp 264 6
imp 258 265
imp 266 6
imp 267 6
imp 249 268
imp 269 6
imp 270 6
imp 41 271
imp 272 6
imp 273 6
all 274
imp 275 6
imp 276 6
all 277
imp 278 6
* 194 57
= 280 32
imp 281 6
imp 193 282
imp 283 6
imp 284 6
imp 156 285
imp 286 6
imp 287 6
imp 279 288
imp 289 6
imp 290 6
imp 240 291
imp 292 6
imp 293 6
all 294
imp 295 6
imp 296 6
all 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 302 6
all 303
imp 304 6
imp 237 305
imp 306 6
imp 233 307
imp 308 6
+ 32 2
= 310 10
imp 311 6
all 312
imp 313 6
imp 309 314
imp 224 315
all 316
all 317
all 318
all 319
all 320"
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
= 0 0
imp 186 1434
+ 127 112
= 1436 446
= 1046 1224
imp 1438 89
all 1439
imp 1440 89
+ 1229 446
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 89
imp 1221 1450
imp 1451 89
imp 1452 89
imp 258 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 169 798
imp 1462 89
all 1463
imp 1464 89
imp 1465 297
all 1466
all 1467
* 1022 5
s 1469
= 637 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1468 1484
imp 1485 89
imp 1486 89
imp 258 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
* 59 0
= 1496 17
imp 1497 89
imp 1146 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1461 1504
imp 1505 89
imp 1506 89
imp 1437 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 204 1521
imp 1522 89
imp 1435 1523
imp 1524 89
imp 186 1525
all 1526
all 1527
imp 1251 1176
imp 1146 1529
imp 1249 1530
imp 1214 1531
imp 1178 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
= 7 0
imp 1541 89
all 1542
imp 1543 89
= 51 0
imp 1544 1545
+ 0 112
= 1547 127
= 1046 1470
imp 1549 89
all 1550
imp 1551 89
+ 1475 446
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1468 1561
imp 1562 89
imp 1563 89
imp 258 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
= 637 245
imp 1573 89
all 1574
imp 1575 89
+ 250 127
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 300 1585
imp 1586 89
imp 1587 89
imp 258 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
* 59 51
= 1597 17
imp 1598 89
imp 1146 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
imp 1572 1605
imp 1606 89
imp 1607 89
imp 1548 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 97 1622
imp 1623 89
imp 1546 1624
imp 1625 89
all 1626
+ 380 17
= 1628 127
= 1046 127
imp 1630 89
all 1631
imp 1632 89
imp 1633 1306
= 128 446
imp 1635 89
all 1636
imp 1637 89
+ 597 112
= 1639 765
= 169 1047
imp 1641 89
all 1642
imp 1643 89
imp 1644 297
all 1645
all 1646
s 1179
* 1648 5
s 1649
= 1046 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 446
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1647 1664
imp 1665 89
imp 1666 89
imp 258 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 637 1323
imp 1676 89
all 1677
imp 1678 89
+ 1328 127
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1687 89
imp 1320 1688
imp 1689 89
imp 1690 89
imp 258 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 1378
imp 1700 89
imp 1701 89
imp 1675 1702
imp 1703 89
imp 1704 89
imp 1640 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1638 1719
imp 1720 89
imp 1634 1721
imp 1722 89
= 1046 636
imp 1724 89
all 1725
imp 1726 89
imp 1727 191
= 637 446
imp 1729 89
all 1730
imp 1731 89
+ 1022 112
= 1733 765
= 169 1085
imp 1735 89
all 1736
imp 1737 89
imp 1738 297
all 1739
all 1740
s 1321
* 1742 5
s 1743
= 637 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 127
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1741 1758
imp 1759 89
imp 1760 89
imp 258 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 1272
imp 1770 89
imp 1771 89
imp 1675 1772
imp 1773 89
imp 1774 89
imp 1734 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1732 1789
imp 1790 89
imp 1728 1791
imp 1792 89
s 638
+ 1794 1
= 1795 636
imp 1796 89
all 1797
imp 1798 89
imp 1799 216
= 1733 1222
= 169 1048
imp 1802 89
all 1803
imp 1804 89
imp 1805 297
all 1806
all 1807
s 1648
* 1809 5
s 1810
= 1046 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 446
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 89
imp 1808 1825
imp 1826 89
imp 1827 89
imp 258 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
+ 446 127
* 59 1837
= 1838 17
imp 1839 89
imp 1146 1840
imp 1841 89
imp 1842 89
imp 1769 1843
imp 1844 89
imp 1845 89
imp 1836 1846
imp 1847 89
imp 1848 89
imp 1801 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 642 1863
imp 1864 89
imp 1800 1865
imp 1866 89
imp 1793 1867
imp 1723 1868
imp 1629 1869
all 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1545
= 1436 127
imp 1495 1602
imp 1878 89
imp 1879 89
imp 1572 1880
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
= 637 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 740 127
imp 1908 89
all 1909
imp 1910 89
+ 848 112
= 1912 597
= 169 1648
imp 1914 89
all 1915
imp 1916 89
imp 1917 297
all 1918
all 1919
s 1187
* 1921 5
s 1922
= 637 1923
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
imp 258 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1272
imp 1949 89
imp 1950 89
imp 1348 1951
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
+ 859 1
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 740 636
imp 1979 89
all 1980
imp 1981 89
= 1912 1022
= 1046 1744
imp 1984 89
all 1985
imp 1986 89
+ 1749 446
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1741 1996
imp 1997 89
imp 1998 89
imp 258 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1843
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
imp 1402 2032
all 2033
all 2034
all 2035
all 2036
imp 1296 89
all 2038
imp 2039 89
all 2040
all 2041
= 17 0
imp 1799 2043
* 59 590
= 2045 17
imp 2046 89
imp 1146 2047
imp 2048 89
imp 2049 89
imp 1769 2050
imp 2051 89
imp 2052 89
imp 1836 2053
imp 2054 89
imp 2055 89
imp 1801 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 642 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1793 2075
imp 1723 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 1973 112
imp 2084 89
all 2085
imp 2086 89
imp 2087 191
= 113 636
imp 2089 89
all 2090
imp 2091 89
= 1312 1022
imp 2007 1406
imp 2094 89
imp 2095 89
imp 2093 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2092 2110
imp 2111 89
imp 2088 2112
imp 2113 89
imp 2114 108
imp 1402 2115
all 2116
all 2117
all 2118
all 2119
+ 446 17
s 2121
+ 2122 1
= 2123 127
imp 2124 89
all 2125
imp 2126 89
imp 2127 191
= 128 2121
imp 2129 89
all 2130
imp 2131 89
+ 765 446
= 1639 2133
+ 1047 1036
= 169 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 297
all 2140
all 2141
+ 1179 765
s 2143
* 2144 5
s 2145
= 1046 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 446
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2142 2160
imp 2161 89
imp 2162 89
imp 258 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 1699 1272
imp 2172 89
imp 2173 89
imp 2171 2174
imp 2175 89
imp 2176 89
imp 2134 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2132 2191
imp 2192 89
imp 2128 2193
imp 2194 89
imp 2195 121
all 2196
all 2197
imp 1296 2198
all 2199
all 2200
all 2201
s 1837
+ 2203 1
= 2204 112
imp 2205 89
all 2206
imp 2207 89
imp 2208 191
= 113 1837
imp 2210 89
all 2211
imp 2212 89
+ 765 597
= 1312 2214
+ 1047 1084
= 169 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 297
all 2221
all 2222
+ 1179 1036
s 2224
* 2225 5
s 2226
= 1046 2227
imp 2228 89
all 2229
imp 2230 89
* 1 2227
+ 2232 446
= 17 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2231 2238
imp 2239 89
imp 2240 89
imp 2223 2241
imp 2242 89
imp 2243 89
imp 258 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 1406
imp 2253 89
imp 2254 89
imp 2215 2255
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
imp 2213 2269
imp 2270 89
imp 2209 2271
imp 2272 89
+ 590 446
s 2274
+ 2275 1
= 2276 127
imp 2277 89
all 2278
imp 2279 89
imp 2280 191
= 128 2274
imp 2282 89
all 2283
imp 2284 89
+ 798 765
= 1639 2286
+ 1076 1047
= 169 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 297
all 2293
all 2294
+ 1084 1179
s 2296
* 2297 5
s 2298
= 1046 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 446
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 2295 2313
imp 2314 89
imp 2315 89
imp 258 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 2174
imp 2325 89
imp 2326 89
imp 2287 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2285 2341
imp 2342 89
imp 2281 2343
imp 2344 89
imp 2345 121
+ 597 17
s 2347
+ 2348 1
= 2349 446
imp 2350 89
all 2351
imp 2352 89
imp 2353 191
+ 446 1
= 2355 2347
imp 2356 89
all 2357
imp 2358 89
+ 765 112
+ 1036 446
= 2360 2361
+ 1038 1036
= 169 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 297
all 2368
all 2369
+ 1047 765
s 2371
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
imp 2370 2388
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
= 637 1650
imp 2400 89
all 2401
imp 2402 89
+ 1655 127
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2411 89
imp 1647 2412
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
imp 2423 1272
imp 2424 89
imp 2425 89
imp 2399 2426
imp 2427 89
imp 2428 89
imp 2362 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2359 2443
imp 2444 89
imp 2354 2445
imp 2446 89
imp 2447 710
all 2448
= 1046 112
imp 2450 89
all 2451
imp 2452 89
imp 2453 1306
= 113 446
imp 2455 89
all 2456
imp 2457 89
= 1312 765
imp 1675 1381
imp 2460 89
imp 2461 89
imp 2459 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2458 2476
imp 2477 89
imp 2454 2478
imp 2479 89
+ 848 1
= 2481 127
imp 2482 89
all 2483
imp 2484 89
imp 2485 191
= 128 590
imp 2487 89
all 2488
imp 2489 89
= 1639 798
= 1046 1087
imp 2492 89
all 2493
imp 2494 89
+ 1092 446
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 1083 2504
imp 2505 89
imp 2506 89
imp 258 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 2174
imp 2516 89
imp 2517 89
imp 2491 2518
imp 2519 89
imp 2520 89
all 2521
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
imp 2490 2532
imp 2533 89
imp 2486 2534
imp 2535 89
+ 765 17
s 2537
+ 2538 1
= 2539 590
imp 2540 89
all 2541
imp 2542 89
imp 2543 191
= 1030 2537
imp 2545 89
all 2546
imp 2547 89
+ 1179 446
= 1035 2549
v n16
+ 2551 1036
= 169 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 297
all 2557
all 2558
+ 1076 765
s 2560
* 2561 5
s 2562
= 1046 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 446
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 89
imp 2559 2577
imp 2578 89
imp 2579 89
imp 258 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 1112 1272
imp 2589 89
imp 2590 89
imp 2588 2591
imp 2592 89
imp 2593 89
imp 2550 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2548 2608
imp 2609 89
imp 2544 2610
imp 2611 89
imp 2612 121
all 2613
all 2614
imp 2536 2615
= 1023 17
imp 2617 89
all 2618
imp 2619 89
imp 2620 191
= 25 597
imp 2622 89
all 2623
imp 2624 89
= 1177 1036
imp 1075 1275
imp 2627 89
imp 2628 89
imp 2626 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2625 2643
imp 2644 89
imp 2621 2645
imp 2646 89
+ 798 17
s 2648
+ 2649 1
= 2650 127
imp 2651 89
all 2652
imp 2653 89
imp 2654 191
= 128 2648
imp 2656 89
all 2657
imp 2658 89
+ 1084 446
= 1639 2660
v n17
+ 2662 1036
= 169 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 297
all 2668
all 2669
+ 1038 765
s 2671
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
imp 2670 2688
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
imp 2699 2174
imp 2700 89
imp 2701 89
imp 2661 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2659 2716
imp 2717 89
imp 2655 2718
imp 2719 89
imp 2720 121
all 2721
all 2722
imp 2647 2723
all 2724
hyp
spec 2201 127 2726
spec 2725 17 2727
spec 2616 5 2728
mp 2480 2729 2726
spec 2449 112 2730
spec 2346 1 2731
mp 2273 2732 2726
intro 2733
intro 2734
gen 2735
gen 2736
gen 2737
gen 2738
gen 2739
intro 2740
+ 446 168
s 2742
+ 2743 1
= 2744 127
imp 2745 89
all 2746
imp 2747 89
imp 2748 191
= 128 2742
imp 2750 89
all 2751
imp 2752 89
+ 765 638
= 1639 2754
+ 1047 1321
= 169 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 297
all 2761
all 2762
+ 1179 1222
s 2764
* 2765 5
s 2766
= 1046 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 446
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
imp 2780 89
imp 2763 2781
imp 2782 89
imp 2783 89
imp 258 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 2174
imp 2793 89
imp 2794 89
imp 2755 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2753 2809
imp 2810 89
imp 2749 2811
imp 2812 89
imp 2813 121
all 2814
imp 2197 2815
all 2816
+ 127 0
s 2818
+ 2819 1
= 2820 112
imp 2821 89
all 2822
imp 2823 89
imp 2824 191
= 113 2818
imp 2826 89
all 2827
imp 2828 89
+ 597 0
= 1312 2830
+ 1084 0
= 169 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 297
all 2837
all 2838
+ 1036 0
s 2840
* 2841 5
s 2842
= 1046 2843
imp 2844 89
all 2845
imp 2846 89
* 1 2843
+ 2848 446
= 17 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2847 2854
imp 2855 89
imp 2856 89
imp 2839 2857
imp 2858 89
imp 2859 89
imp 258 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 1406
imp 2869 89
imp 2870 89
imp 2831 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2829 2885
imp 2886 89
imp 2825 2887
imp 2888 89
imp 2889 108
all 2890
ind 2197
= 17 1
imp 2893 121
spec 110 5 2726
spec 2894 1 2895
imp 1633 2043
imp 1699 2050
imp 2898 89
imp 2899 89
imp 1675 2900
imp 2901 89
imp 2902 89
imp 1640 2903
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
imp 1638 2917
imp 2918 89
imp 2897 2919
imp 2920 89
imp 1633 191
imp 1675 2174
imp 2923 89
imp 2924 89
imp 1640 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 1638 2939
imp 2940 89
imp 2922 2941
imp 2942 89
imp 2943 2893
imp 2921 2944
= 2481 446
imp 2946 89
all 2947
imp 2948 89
imp 2949 1306
= 2355 590
imp 2951 89
all 2952
imp 2953 89
= 2360 798
imp 2423 1378
imp 2956 89
imp 2957 89
imp 2515 2958
imp 2959 89
imp 2960 89
imp 2955 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2954 2975
imp 2976 89
imp 2950 2977
imp 2978 89
imp 2949 191
imp 2515 2426
imp 2981 89
imp 2982 89
imp 2955 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2954 2997
imp 2998 89
imp 2980 2999
imp 3000 89
imp 3001 104
imp 2979 3002
all 3003
= 1023 112
imp 3005 89
all 3006
imp 3007 89
imp 3008 1306
= 113 597
imp 3010 89
all 3011
imp 3012 89
= 1312 1036
imp 1075 1381
imp 3015 89
imp 3016 89
imp 3014 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3013 3031
imp 3032 89
imp 3009 3033
imp 3034 89
imp 3008 191
imp 1075 1406
imp 3037 89
imp 3038 89
imp 3014 3039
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
imp 3050 89
all 3051
imp 3052 89
imp 3013 3053
imp 3054 89
imp 3036 3055
imp 3056 89
imp 3057 104
imp 3035 3058
all 3059
all 3060
spec 1432 112 2726
spec 3061 17 3062
spec 3004 5 3063
spec 2945 1 3064
mp 1402 3065 2726
= 7 127
imp 3067 89
all 3068
imp 3069 89
imp 3070 1306
= 1639 127
imp 1572 1702
imp 3073 89
imp 3074 89
imp 3072 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 710 3089
imp 3090 89
imp 3071 3091
imp 3092 89
+ 112 0
add0 112
law 3095
subst 3093 3094 112 3096 2726
mp 1427 3066 3097
mp 104 2896 3098
intro 3099
gen 3100
mp 2891 2892 3101
s 1312
+ 3103 1
= 3104 446
imp 3105 89
all 3106
imp 3107 89
imp 3108 191
= 2355 1312
imp 3110 89
all 3111
imp 3112 89
+ 798 590
= 2360 3114
+ 1076 1179
= 169 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 297
all 3121
all 3122
+ 1084 798
s 3124
* 3125 5
s 3126
= 1046 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 446
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3123 3141
imp 3142 89
imp 3143 89
imp 258 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 2426
imp 3153 89
imp 3154 89
imp 3115 3155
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
imp 3113 3169
imp 3170 89
imp 3109 3171
imp 3172 89
imp 3173 89
all 3174
+ 597 127
s 3176
+ 3177 1
= 3178 17
imp 3179 89
all 3180
imp 3181 89
imp 3182 191
= 25 3176
imp 3184 89
all 3185
imp 3186 89
+ 1036 597
= 1177 3188
+ 1038 1084
= 169 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 297
all 3195
all 3196
s 2135
* 3198 5
s 3199
= 1046 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 446
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 89
imp 3197 3214
imp 3215 89
imp 3216 89
imp 258 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 1275
imp 3226 89
imp 3227 89
imp 3189 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3187 3242
imp 3243 89
imp 3183 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
+ 127 5
spec 2041 3250 2726
spec 3249 112 3251
= 128 17
imp 3253 89
all 3254
imp 3255 89
= 2355 17
imp 3257 89
all 3258
imp 3259 89
= 2355 5
imp 3261 89
all 3262
imp 3263 89
imp 108 3264
imp 3260 3265
= 1030 17
imp 3267 89
all 3268
imp 3269 89
= 1030 5
imp 3271 89
all 3272
imp 3273 89
imp 108 3274
imp 3270 3275
all 3276
spec 125 112 2726
spec 3277 1 3278
spec 3266 5 3279
= 3178 590
imp 3281 89
all 3282
imp 3283 89
imp 3284 191
= 1030 3176
imp 3286 89
all 3287
imp 3288 89
= 1035 3188
imp 3225 2591
imp 3291 89
imp 3292 89
imp 3290 3293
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
imp 3304 89
all 3305
imp 3306 89
imp 3289 3307
imp 3308 89
imp 3285 3309
imp 3310 89
imp 3311 3264
spec 3312 1 2726
mp 3173 3313 2726
mp 710 3280 3314
s 3103
+ 3316 1
= 3317 446
imp 3318 89
all 3319
imp 3320 89
imp 3321 1306
= 2355 3103
imp 3323 89
all 3324
imp 3325 89
s 3114
= 2360 3327
s 3116
= 169 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 297
all 3334
all 3335
s 3125
* 3337 5
s 3338
= 1046 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 446
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
imp 3352 89
imp 3336 3353
imp 3354 89
imp 3355 89
imp 258 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 2958
imp 3365 89
imp 3366 89
imp 3328 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3326 3381
imp 3382 89
imp 3322 3383
imp 3384 89
imp 3284 1306
imp 1112 1378
imp 3387 89
imp 3388 89
imp 3225 3389
imp 3390 89
imp 3391 89
imp 3290 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3289 3406
imp 3407 89
imp 3386 3408
imp 3409 89
s 3177
+ 3411 1
= 3412 590
imp 3413 89
all 3414
imp 3415 89
imp 3416 191
= 1030 3177
imp 3418 89
all 3419
imp 3420 89
s 3188
= 1035 3422
s 3190
= 169 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 297
all 3429
all 3430
s 3198
* 3432 5
s 3433
= 1046 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 446
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 89
imp 3431 3448
imp 3449 89
imp 3450 89
imp 258 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 2591
imp 3460 89
imp 3461 89
imp 3423 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3421 3476
imp 3477 89
imp 3417 3478
imp 3479 89
imp 3480 108
imp 3410 3481
s 2133
+ 3483 1
= 3484 597
imp 3485 89
all 3486
imp 3487 89
imp 3488 1306
+ 597 1
= 3490 2133
imp 3491 89
all 3492
imp 3493 89
+ 1036 112
= 3495 2143
+ 2551 1047
= 169 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 297
all 3502
all 3503
* 3329 5
s 3505
= 1046 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 446
= 17 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
imp 3519 89
imp 3504 3520
imp 3521 89
imp 3522 89
imp 258 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
= 637 1050
imp 3532 89
all 3533
imp 3534 89
+ 1055 127
= 17 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
imp 3543 89
imp 1045 3544
imp 3545 89
imp 3546 89
imp 258 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 1378
imp 3556 89
imp 3557 89
imp 3531 3558
imp 3559 89
imp 3560 89
imp 3496 3561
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
imp 3572 89
all 3573
imp 3574 89
imp 3494 3575
imp 3576 89
imp 3489 3577
imp 3578 89
s 3483
+ 3580 1
= 3581 597
imp 3582 89
all 3583
imp 3584 89
imp 3585 191
= 3490 3483
imp 3587 89
all 3588
imp 3589 89
= 3495 2144
s 3497
= 169 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 297
all 3597
all 3598
s 3329
* 3600 5
s 3601
= 1046 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 446
= 17 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
imp 3615 89
imp 3599 3616
imp 3617 89
imp 3618 89
imp 258 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3555 1272
imp 3628 89
imp 3629 89
imp 3627 3630
imp 3631 89
imp 3632 89
imp 3591 3633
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
imp 3590 3647
imp 3648 89
imp 3586 3649
imp 3650 89
imp 3651 108
imp 3579 3652
all 3653
+ 3327 1
= 3655 112
imp 3656 89
all 3657
imp 3658 89
imp 3659 1306
= 113 3114
imp 3661 89
all 3662
imp 3663 89
= 1312 3124
+ 2662 1076
= 169 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 297
all 3671
all 3672
* 3424 5
s 3674
= 1046 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 446
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
imp 3688 89
imp 3673 3689
imp 3690 89
imp 3691 89
imp 258 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 1381
imp 3701 89
imp 3702 89
imp 3665 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3664 3717
imp 3718 89
imp 3660 3719
imp 3720 89
s 3327
+ 3722 1
= 3723 112
imp 3724 89
all 3725
imp 3726 89
imp 3727 191
= 113 3327
imp 3729 89
all 3730
imp 3731 89
= 1312 3125
s 3666
= 169 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 297
all 3739
all 3740
s 3424
* 3742 5
s 3743
= 1046 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 446
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3741 3758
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
imp 3769 1406
imp 3770 89
imp 3771 89
imp 3733 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3732 3786
imp 3787 89
imp 3728 3788
imp 3789 89
imp 3790 108
imp 3721 3791
all 3792
all 3793
spec 2119 2121 2726
spec 3794 127 3795
spec 3654 1 3796
spec 3482 5 3797
mp 3173 3798 2726
= 7 590
imp 3800 89
all 3801
imp 3802 89
imp 3803 2043
= 1035 127
imp 1112 2050
imp 3806 89
imp 3807 89
imp 1572 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
imp 3813 89
all 3814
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
imp 3274 3825
imp 3826 89
imp 3804 3827
imp 3828 89
+ 590 380
= 3830 1
+ 17 446
+ 51 3832
= 1 3103
= 3103 1
+ 3832 51
+ 112 590
+ 3837 51
= 3838 1
+ 51 446
+ 17 3840
+ 112 313
+ 51 113
= 3842 3843
+ 127 8
+ 5 128
= 3845 3846
all 3847
spec 34 17 2726
spec 3848 51 3849
spec 3844 446 3850
+ 446 51
+ 17 3852
+ 590 51
+ 112 3854
= 3855 113
+ 1 590
= 1030 3857
spec 15 446 2726
spec 3858 51 3859
refl 3853
law 3861
subst 3856 3852 3840 3860 3862
+ 3837 1
+ 112 1030
= 3864 3865
+ 3250 1
= 3867 3845
all 3868
spec 23 17 2726
spec 3869 446 3870
spec 3866 51 3871
subst 3839 3853 3841 3863 3872
subst 3839 3841 3833 3851 3873
s 3832
= 1 3838
+ 3832 0
s 3877
+ 3837 0
s 3879
= 3880 193
add0 3832
law 3882
refl 3878
law 3884
subst 3881 3877 3832 3883 3885
addS 3832 0
law 3887
subst 3839 3878 3875 3886 3888
refl 3836
law 3890
subst 3876 3836 3875 3889 3891
= 3103 193
spec 3858 17 3859
refl 2122
law 3895
subst 3893 2121 3832 3894 3896
subst 3835 3875 3836 3892 3897
subst 3835 3836 3833 3874 3898
subst 3834 2122 3833 3899 3896
+ 51 17
+ 446 3901
+ 51 112
+ 590 3903
= 3904 1
+ 51 2121
+ 51 1312
= 3907 313
refl 3906
law 3909
subst 3908 2121 3832 3894 3910
+ 590 313
+ 51 1030
= 3912 3913
+ 597 8
+ 5 3490
= 3915 3916
all 3917
spec 34 446 2726
spec 3918 51 3919
spec 3914 17 3920
subst 3905 3906 3833 3911 3921
= 3830 1030
= 380 1
+ 17 51
+ 1 112
= 113 3926
spec 15 17 2726
spec 3927 51 3928
+ 112 51
= 1 3930
= 3930 1
+ 17 0
s 3933
s 3094
= 3935 193
add0 17
law 3937
refl 3934
law 3939
subst 3936 3933 17 3938 3940
addS 17 0
law 3942
subst 3932 3934 168 3941 3943
refl 3925
law 3945
subst 3931 3925 168 3944 3946
subst 3924 3925 3901 3929 3947
refl 2742
law 3949
subst 3923 168 3901 3948 3950
subst 3831 3902 3833 3922 3951
subst 3831 3833 2122 3900 3952
subst 3829 2742 2122 3953 2726
mp 3385 3799 3954
mp 204 3315 3955
mp 3256 2726 3956
intro 3957
gen 3958
mp 3175 3252 3959
intro 3960
dne 3961
intro 3962
gen 3963
intro 3964
gen 3965
mp 2817 3102 3966
intro 3967
gen 3968
gen 3969
gen 3970
mp 2202 2741 3971
intro 3972
imp 2043 89
= 112 193
imp 3975 89
all 3976
spec 198 17 2726
mp 3974 3978 2726
= 2481 17
imp 3980 89
all 3981
imp 3982 89
imp 3983 191
= 25 590
imp 3985 89
all 3986
imp 3987 89
= 1177 798
imp 2515 1275
imp 3990 89
imp 3991 89
imp 3989 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 3988 4006
imp 4007 89
imp 3984 4008
imp 4009 89
imp 4010 89
all 4011
imp 2647 89
all 4013
imp 4014 89
spec 2041 127 2726
spec 4015 1 4016
spec 130 1 2726
= 3250 1
= 1 112
= 2481 168
imp 4021 89
all 4022
imp 4023 89
= 112 0
imp 4024 4025
+ 638 112
= 4027 798
= 169 1321
imp 4029 89
all 4030
imp 4031 89
imp 4032 297
all 4033
all 4034
s 1222
* 4036 5
s 4037
= 637 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 127
= 17 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
imp 4051 89
imp 4035 4052
imp 4053 89
imp 4054 89
imp 258 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
* 59 597
= 4064 17
imp 4065 89
imp 1146 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 4071 89
imp 2515 4072
imp 4073 89
imp 4074 89
imp 4028 4075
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
imp 4086 89
all 4087
imp 4088 89
imp 758 4089
imp 4090 89
imp 4026 4091
imp 4092 89
s 848
+ 4094 1
= 4095 168
imp 4096 89
all 4097
imp 4098 89
imp 4099 2043
= 4027 1187
s 1076
= 169 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 297
all 4107
all 4108
s 1085
* 4110 5
s 4111
= 1046 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 446
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 89
imp 4109 4126
imp 4127 89
imp 4128 89
imp 258 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4063 2050
imp 4138 89
imp 4139 89
imp 4137 4140
imp 4141 89
imp 4142 89
imp 4101 4143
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
imp 852 4157
imp 4158 89
imp 4100 4159
imp 4160 89
s 1022
+ 4162 1
= 4163 380
imp 4164 89
all 4165
imp 4166 89
imp 4167 4025
= 740 1022
imp 4169 89
all 4170
imp 4171 89
= 1912 1321
s 1038
= 169 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 297
all 4179
all 4180
s 1048
* 4182 5
s 4183
= 1046 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 446
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4197 89
imp 4181 4198
imp 4199 89
imp 4200 89
imp 258 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 1948 4069
imp 4210 89
imp 4211 89
imp 4209 4212
imp 4213 89
imp 4214 89
imp 4173 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4172 4229
imp 4230 89
imp 4168 4231
imp 4232 89
= 1023 380
imp 4234 89
all 4235
imp 4236 89
imp 4237 191
= 740 597
imp 4239 89
all 4240
imp 4241 89
= 1912 1036
imp 1075 1951
imp 4244 89
imp 4245 89
imp 4243 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4242 4260
imp 4261 89
imp 4238 4262
imp 4263 89
= 112 8
imp 4264 4265
imp 3035 4266
imp 4233 4267
+ 4036 1
= 4269 636
imp 4270 89
all 4271
imp 4272 89
imp 4273 1028
= 637 1222
imp 4275 89
all 4276
imp 4277 89
= 1733 1648
s 2551
= 169 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 297
all 4285
all 4286
s 4102
* 4288 5
s 4289
= 1046 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 446
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4303 89
imp 4287 4304
imp 4305 89
imp 4306 89
imp 258 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 1769 1152
imp 4316 89
imp 4317 89
imp 4315 4318
imp 4319 89
imp 4320 89
imp 4279 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4278 4335
imp 4336 89
imp 4274 4337
imp 4338 89
+ 1222 1
= 4340 127
imp 4341 89
all 4342
imp 4343 89
imp 4344 1306
= 128 765
imp 4346 89
all 4347
imp 4348 89
= 1639 1179
= 169 2551
imp 4351 89
all 4352
imp 4353 89
imp 4354 297
all 4355
all 4356
* 4102 5
s 4358
= 1046 4359
imp 4360 89
all 4361
imp 4362 89
* 1 4359
+ 4364 446
= 17 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4363 4370
imp 4371 89
imp 4372 89
imp 4357 4373
imp 4374 89
imp 4375 89
imp 258 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 1702
imp 4385 89
imp 4386 89
imp 4350 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4349 4401
imp 4402 89
imp 4345 4403
imp 4404 89
= 4340 636
imp 4406 89
all 4407
imp 4408 89
imp 4409 191
= 637 765
imp 4411 89
all 4412
imp 4413 89
= 1733 1179
imp 4384 1772
imp 4416 89
imp 4417 89
imp 4415 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4414 4432
imp 4433 89
imp 4410 4434
imp 4435 89
= 127 8
imp 4436 4437
imp 4405 4438
imp 4339 4439
all 4440
+ 1921 1
= 4442 638
imp 4443 89
all 4444
imp 4445 89
imp 4446 2043
= 1046 1187
imp 4448 89
all 4449
imp 4450 89
+ 1222 112
= 4452 1085
s 2662
= 169 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 297
all 4459
all 4460
s 4174
* 4462 5
s 4463
= 1046 4464
imp 4465 89
all 4466
imp 4467 89
* 1 4464
+ 4469 446
= 17 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4468 4475
imp 4476 89
imp 4477 89
imp 4461 4478
imp 4479 89
imp 4480 89
imp 258 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
= 637 1811
imp 4490 89
all 4491
imp 4492 89
+ 1816 127
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4501 89
imp 1808 4502
imp 4503 89
imp 4504 89
imp 258 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 2050
imp 4514 89
imp 4515 89
imp 4489 4516
imp 4517 89
imp 4518 89
imp 4453 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4451 4533
imp 4534 89
imp 4447 4535
imp 4536 89
+ 1187 1
= 4538 446
imp 4539 89
all 4540
imp 4541 89
imp 4542 1306
= 2355 798
imp 4544 89
all 4545
imp 4546 89
= 2360 1084
= 169 2662
imp 4549 89
all 4550
imp 4551 89
imp 4552 297
all 4553
all 4554
* 4174 5
s 4556
= 1046 4557
imp 4558 89
all 4559
imp 4560 89
* 1 4557
+ 4562 446
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4561 4568
imp 4569 89
imp 4570 89
imp 4555 4571
imp 4572 89
imp 4573 89
imp 258 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 2958
imp 4583 89
imp 4584 89
imp 4548 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4547 4599
imp 4600 89
imp 4543 4601
imp 4602 89
= 4538 638
imp 4604 89
all 4605
imp 4606 89
imp 4607 191
= 1046 798
imp 4609 89
all 4610
imp 4611 89
= 4452 1084
imp 4513 1272
imp 4614 89
imp 4615 89
imp 4582 4616
imp 4617 89
imp 4618 89
imp 4613 4619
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
imp 4630 89
all 4631
imp 4632 89
imp 4612 4633
imp 4634 89
imp 4608 4635
imp 4636 89
imp 4637 2075
imp 4603 4638
imp 4537 4639
all 4640
all 4641
+ 1742 1
= 4643 636
imp 4644 89
all 4645
imp 4646 89
imp 4647 2043
= 637 1321
imp 4649 89
all 4650
imp 4651 89
= 1733 1048
v n18
s 4654
= 169 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 297
all 4660
all 4661
s 4280
* 4663 5
s 4664
= 1046 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 446
= 17 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
imp 4678 89
imp 4662 4679
imp 4680 89
imp 4681 89
imp 258 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 2053
imp 4691 89
imp 4692 89
imp 4653 4693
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
imp 4652 4707
imp 4708 89
imp 4648 4709
imp 4710 89
+ 1321 1
= 4712 127
imp 4713 89
all 4714
imp 4715 89
imp 4716 1306
= 128 1036
imp 4718 89
all 4719
imp 4720 89
= 1639 1047
= 169 4654
imp 4723 89
all 4724
imp 4725 89
imp 4726 297
all 4727
all 4728
* 4280 5
s 4730
= 1046 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 446
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
imp 4744 89
imp 4729 4745
imp 4746 89
imp 4747 89
imp 258 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 1702
imp 4757 89
imp 4758 89
imp 4722 4759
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
imp 4721 4773
imp 4774 89
imp 4717 4775
imp 4776 89
= 4712 636
imp 4778 89
all 4779
imp 4780 89
imp 4781 191
= 637 1036
imp 4783 89
all 4784
imp 4785 89
= 1733 1047
imp 4756 1772
imp 4788 89
imp 4789 89
imp 4787 4790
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
imp 4786 4804
imp 4805 89
imp 4782 4806
imp 4807 89
imp 4808 2075
imp 4777 4809
imp 4711 4810
all 4811
all 4812
all 4813
spec 2082 446 2726
spec 4814 5 4815
spec 4642 17 4816
spec 4441 1 4817
spec 4268 112 4818
= 4163 5
imp 4820 89
all 4821
imp 4822 89
imp 4823 4025
= 8 1022
imp 4825 89
all 4826
imp 4827 89
= 1436 1321
imp 1495 4069
imp 4830 89
imp 4831 89
imp 4209 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4828 4849
imp 4850 89
imp 4824 4851
imp 4852 89
subst 4853 127 6 2726 2726
mp 4161 4819 4854
mp 4010 4855 2726
= 1023 5
imp 4857 89
all 4858
imp 4859 89
imp 4860 1028
= 8 597
imp 4862 89
all 4863
imp 4864 89
= 1436 1036
imp 1495 1152
imp 4867 89
imp 4868 89
imp 1075 4869
imp 4870 89
imp 4871 89
imp 4866 4872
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
imp 4865 4886
imp 4887 89
imp 4861 4888
imp 4889 89
subst 4890 127 6 2726 2726
mp 4093 4856 4891
refl 17
law 4893
subst 4020 17 3926 4892 4894
+ 1 127
= 128 4896
spec 15 112 2726
spec 4897 1 4898
subst 4019 3926 17 4895 4899
mp 114 4018 4900
intro 4901
mp 132 2726 4902
intro 4903
gen 4904
mp 4012 4017 4905
intro 4906
dne 4907
mp 117 2726 4908
intro 4909
gen 4910
mp 3977 3979 4911
intro 4912
dne 4913
mp 108 2726 4914
intro 4915
= 1 5
= 1973 0
imp 4918 89
all 4919
imp 4920 89
imp 4921 1545
= 2 636
imp 4923 89
all 4924
imp 4925 89
= 1547 1022
imp 2007 1605
imp 4928 89
imp 4929 89
imp 4927 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4926 4944
imp 4945 89
imp 4922 4946
imp 4947 89
imp 4921 191
imp 1596 1272
imp 4950 89
imp 4951 89
imp 2007 4952
imp 4953 89
imp 4954 89
imp 4927 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4926 4969
imp 4970 89
imp 4949 4971
imp 4972 89
= 1795 0
imp 4974 89
all 4975
imp 4976 89
imp 4977 1306
= 2 638
imp 4979 89
all 4980
imp 4981 89
= 1547 1222
imp 1596 1378
imp 4984 89
imp 4985 89
imp 1836 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 4982 5003
imp 5004 89
imp 4978 5005
imp 5006 89
imp 4977 191
imp 1836 4952
imp 5009 89
imp 5010 89
imp 4983 5011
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
imp 5022 89
all 5023
imp 5024 89
imp 4982 5025
imp 5026 89
imp 5008 5027
imp 5028 89
imp 5029 104
imp 5007 5030
= 4095 0
imp 5032 89
all 5033
imp 5034 89
imp 5035 1306
= 2 848
imp 5037 89
all 5038
imp 5039 89
= 1547 1187
imp 4137 4986
imp 5042 89
imp 5043 89
imp 5041 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5040 5058
imp 5059 89
imp 5036 5060
imp 5061 89
imp 5035 191
imp 4137 4952
imp 5064 89
imp 5065 89
imp 5041 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5040 5080
imp 5081 89
imp 5063 5082
imp 5083 89
imp 5084 104
imp 5062 5085
all 5086
= 4163 112
imp 5088 89
all 5089
imp 5090 89
imp 5091 1306
= 113 1022
imp 5093 89
all 5094
imp 5095 89
= 1312 1321
imp 4209 1381
imp 5098 89
imp 5099 89
imp 5097 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5096 5114
imp 5115 89
imp 5092 5116
imp 5117 89
imp 5091 191
imp 4209 1406
imp 5120 89
imp 5121 89
imp 5097 5122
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
imp 5133 89
all 5134
imp 5135 89
imp 5096 5136
imp 5137 89
imp 5119 5138
imp 5139 89
imp 5140 104
imp 5118 5141
all 5142
all 5143
spec 1432 380 2726
spec 5144 0 5145
spec 5087 1 5146
spec 5031 51 5147
= 1795 5
imp 5149 89
all 5150
imp 5151 89
imp 5152 1306
= 8 638
imp 5154 89
all 5155
imp 5156 89
= 1436 1222
imp 1495 1378
imp 5159 89
imp 5160 89
imp 1836 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5157 5178
imp 5179 89
imp 5153 5180
imp 5181 89
subst 5182 17 0 2726 2726
mp 4973 5148 5183
spec 1626 380 2726
mp 4948 5184 5185
refl 1
law 5187
subst 4917 1 51 5186 5188
= 637 0
imp 5190 89
all 5191
imp 5192 89
imp 5193 1545
= 2 127
imp 5195 89
all 5196
imp 5197 89
= 1547 597
imp 1348 1605
imp 5200 89
imp 5201 89
imp 5199 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5198 5216
imp 5217 89
imp 5194 5218
imp 5219 89
imp 5193 1306
imp 1348 4986
imp 5222 89
imp 5223 89
imp 5199 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5198 5238
imp 5239 89
imp 5221 5240
imp 5241 89
= 1046 0
imp 5243 89
all 5244
imp 5245 89
imp 5246 2043
= 2 446
imp 5248 89
all 5249
imp 5250 89
= 1547 765
imp 1596 2050
imp 5253 89
imp 5254 89
imp 1675 5255
imp 5256 89
imp 5257 89
imp 5252 5258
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
imp 5269 89
all 5270
imp 5271 89
imp 5251 5272
imp 5273 89
imp 5247 5274
imp 5275 89
imp 5246 191
imp 1675 4952
imp 5278 89
imp 5279 89
imp 5252 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5251 5294
imp 5295 89
imp 5277 5296
imp 5297 89
imp 5298 2893
imp 5276 5299
= 2481 0
imp 5301 89
all 5302
imp 5303 89
imp 5304 1306
= 2 590
imp 5306 89
all 5307
imp 5308 89
= 1547 798
imp 2515 4986
imp 5311 89
imp 5312 89
imp 5310 5313
imp 5314 89
imp 5315 89
all 5316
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
imp 5309 5327
imp 5328 89
imp 5305 5329
imp 5330 89
imp 5304 191
imp 2515 4952
imp 5333 89
imp 5334 89
imp 5310 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5309 5349
imp 5350 89
imp 5332 5351
imp 5352 89
imp 5353 104
imp 5331 5354
all 5355
spec 3061 0 3062
spec 5356 5 5357
spec 5300 51 5358
= 1046 5
imp 5360 89
all 5361
imp 5362 89
imp 5363 2043
= 8 446
imp 5365 89
all 5366
imp 5367 89
= 1436 765
imp 1495 2050
imp 5370 89
imp 5371 89
imp 1675 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 5377 89
all 5378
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
imp 5368 5389
imp 5390 89
imp 5364 5391
imp 5392 89
subst 5393 17 0 2726 2726
mp 5242 5359 5394
spec 1626 112 2726
mp 5220 5395 5396
subst 2893 51 1 5189 5397
mp 104 2896 5398
mp 108 2726 5399
intro 5400
mp 3974 4916 5401
intro 5402
dne 5403
intro 5404
intro 5405
gen 5406
gen 5407
gen 5408
gen 5409
mp 2120 3973 5410
intro 5411
= 4095 638
imp 5413 89
all 5414
imp 5415 89
imp 5416 4025
= 1046 848
imp 5418 89
all 5419
imp 5420 89
= 4452 1187
imp 4513 4069
imp 5423 89
imp 5424 89
imp 4137 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5421 5442
imp 5443 89
imp 5417 5444
imp 5445 89
imp 5416 191
imp 4137 4616
imp 5448 89
imp 5449 89
imp 5422 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5421 5464
imp 5465 89
imp 5447 5466
imp 5467 89
= 112 1
imp 5468 5469
imp 5446 5470
= 4163 848
imp 5472 89
all 5473
imp 5474 89
imp 5475 1306
= 2481 1022
imp 5477 89
all 5478
imp 5479 89
+ 1187 112
= 5481 1321
= 637 4112
imp 5483 89
all 5484
imp 5485 89
+ 4117 127
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 4109 5495
imp 5496 89
imp 5497 89
imp 258 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 1378
imp 5507 89
imp 5508 89
imp 4209 5509
imp 5510 89
imp 5511 89
imp 5482 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5480 5526
imp 5527 89
imp 5476 5528
imp 5529 89
imp 5475 191
imp 5506 1272
imp 5532 89
imp 5533 89
imp 4209 5534
imp 5535 89
imp 5536 89
imp 5482 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5480 5551
imp 5552 89
imp 5531 5553
imp 5554 89
imp 5555 104
imp 5530 5556
all 5557
= 4269 112
imp 5559 89
all 5560
imp 5561 89
imp 5562 1306
= 113 1222
imp 5564 89
all 5565
imp 5566 89
= 1312 1648
imp 4315 1381
imp 5569 89
imp 5570 89
imp 5568 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5567 5585
imp 5586 89
imp 5563 5587
imp 5588 89
imp 5562 191
imp 4315 1406
imp 5591 89
imp 5592 89
imp 5568 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5567 5607
imp 5608 89
imp 5590 5609
imp 5610 89
imp 5611 104
imp 5589 5612
all 5613
all 5614
spec 1432 636 2726
spec 5615 380 5616
spec 5558 17 5617
spec 5471 8 5618
mp 2074 5619 2726
imp 2949 2043
imp 2423 2050
imp 5622 89
imp 5623 89
imp 2515 5624
imp 5625 89
imp 5626 89
imp 2955 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 2954 5641
imp 5642 89
imp 5621 5643
imp 5644 89
= 2481 638
imp 5646 89
all 5647
imp 5648 89
imp 5649 191
= 1046 590
imp 5651 89
all 5652
imp 5653 89
= 4452 798
imp 2515 4616
imp 5656 89
imp 5657 89
imp 5655 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5654 5672
imp 5673 89
imp 5650 5674
imp 5675 89
= 25 0
imp 5416 5677
+ 590 127
* 59 5679
= 5680 17
imp 5681 89
imp 1146 5682
imp 5683 89
imp 5684 89
imp 4513 5685
imp 5686 89
imp 5687 89
imp 4137 5688
imp 5689 89
imp 5690 89
imp 5422 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5421 5705
imp 5706 89
imp 5678 5707
imp 5708 89
imp 5676 5709
imp 5645 5710
imp 1027 1306
imp 1075 3389
imp 5713 89
imp 5714 89
imp 1037 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 1034 5729
imp 5730 89
imp 5712 5731
imp 5732 89
= 1023 848
imp 5734 89
all 5735
imp 5736 89
imp 5737 191
= 2481 597
imp 5739 89
all 5740
imp 5741 89
= 5481 1036
imp 1075 5534
imp 5744 89
imp 5745 89
imp 5743 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5742 5760
imp 5761 89
imp 5738 5762
imp 5763 89
imp 5475 216
imp 5506 1843
imp 5766 89
imp 5767 89
imp 4209 5768
imp 5769 89
imp 5770 89
imp 5482 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5480 5785
imp 5786 89
imp 5765 5787
imp 5788 89
imp 5764 5789
imp 5733 5790
all 5791
= 4340 112
imp 5793 89
all 5794
imp 5795 89
imp 5796 1306
= 113 765
imp 5798 89
all 5799
imp 5800 89
= 1312 1179
imp 4384 1381
imp 5803 89
imp 5804 89
imp 5802 5805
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
imp 5816 89
all 5817
imp 5818 89
imp 5801 5819
imp 5820 89
imp 5797 5821
imp 5822 89
= 4340 380
imp 5824 89
all 5825
imp 5826 89
imp 5827 191
= 740 765
imp 5829 89
all 5830
imp 5831 89
= 1912 1179
imp 4384 1951
imp 5834 89
imp 5835 89
imp 5833 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5832 5850
imp 5851 89
imp 5828 5852
imp 5853 89
= 4269 380
imp 5855 89
all 5856
imp 5857 89
imp 5858 216
= 740 1222
imp 5860 89
all 5861
imp 5862 89
= 1912 1648
imp 4315 2010
imp 5865 89
imp 5866 89
imp 5864 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5863 5881
imp 5882 89
imp 5859 5883
imp 5884 89
imp 5854 5885
imp 5823 5886
all 5887
all 5888
spec 2036 127 2726
spec 5889 112 5890
spec 5792 5 5891
spec 5711 1 5892
mp 1723 5893 2726
mp 1793 5894 2726
mp 1867 5620 5895
intro 5896
intro 5897
intro 5898
gen 5899
gen 5900
gen 5901
gen 5902
gen 5903
mp 2083 5412 5904
intro 5905
s 380
+ 5907 1
= 5908 17
imp 5909 89
all 5910
imp 5911 89
imp 5912 191
= 25 380
imp 5914 89
all 5915
imp 5916 89
= 1177 848
= 1046 1923
imp 5919 89
all 5920
imp 5921 89
+ 1928 446
= 17 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5922 5928
imp 5929 89
imp 5930 89
imp 1920 5931
imp 5932 89
imp 5933 89
imp 258 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 1275
imp 5943 89
imp 5944 89
imp 5918 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5917 5959
imp 5960 89
imp 5913 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
all 5966
imp 2041 5967
all 5968
imp 322 191
imp 5677 89
all 5971
imp 5972 89
= 1177 0
= 1046 245
imp 5975 89
all 5976
imp 5977 89
+ 250 446
= 17 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
imp 5986 89
imp 300 5987
imp 5988 89
imp 5989 89
imp 258 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 1275
imp 5999 89
imp 6000 89
imp 5974 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 5973 6015
imp 6016 89
imp 5970 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
all 6022
ind 2041
imp 326 1434
imp 216 89
all 6026
imp 6027 89
= 1436 0
imp 5998 1504
imp 6030 89
imp 6031 89
imp 6029 6032
imp 6033 89
imp 6034 89
all 6035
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
imp 6028 6046
imp 6047 89
imp 6025 6048
imp 6049 89
spec 6020 0 2726
imp 326 6050
spec 1527 0 2726
spec 6052 1 6053
= 0 1
imp 6055 89
imp 6056 326
imp 97 6057
spec 210 0 2726
spec 6058 1 6059
spec 97 1 2726
mp 97 6060 6061
refl 0
law 6063
subst 191 0 1 2726 6064
mp 191 2726 6065
intro 6066
mp 6056 6062 6067
mp 326 6054 6068
mp 6050 6051 6069
intro 6070
mp 6022 2726 6071
intro 6072
imp 326 1545
imp 5998 1880
imp 6075 89
imp 6076 89
imp 6029 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6028 6091
imp 6092 89
imp 6074 6093
imp 6094 89
spec 6020 51 2726
subst 4917 1 0 2726 5188
spec 1626 0 2726
subst 6095 0 1 6097 6098
mp 6095 6096 6099
intro 6100
mp 6022 2726 6101
intro 6102
mp 192 6073 6103
intro 6104
dne 6105
gen 6106
mp 6023 6024 6107
spec 198 1 2726
mp 192 6109 2726
imp 2114 89
all 6111
imp 6112 89
= 637 17
imp 6114 89
all 6115
imp 6116 89
imp 6117 191
= 25 127
imp 6119 89
all 6120
imp 6121 89
= 1177 597
imp 1348 1275
imp 6124 89
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6122 6140
imp 6141 89
imp 6118 6142
imp 6143 89
imp 6144 89
all 6145
= 1046 17
imp 6147 89
all 6148
imp 6149 89
imp 6150 191
= 25 446
imp 6152 89
all 6153
imp 6154 89
= 1177 765
imp 1675 1275
imp 6157 89
imp 6158 89
imp 6156 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6155 6173
imp 6174 89
imp 6151 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
spec 6180 1 2726
= 1795 127
imp 6182 89
all 6183
imp 6184 89
imp 6185 191
= 128 638
imp 6187 89
all 6188
imp 6189 89
= 1639 1222
imp 1836 2174
imp 6192 89
imp 6193 89
imp 6191 6194
imp 6195 89
imp 6196 89
all 6197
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
imp 6190 6208
imp 6209 89
imp 6186 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
= 1046 380
imp 6216 89
all 6217
imp 6218 89
imp 6219 191
= 740 446
imp 6221 89
all 6222
imp 6223 89
= 1912 765
imp 1675 1951
imp 6226 89
imp 6227 89
imp 6225 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6224 6242
imp 6243 89
imp 6220 6244
imp 6245 89
imp 6246 89
all 6247
imp 4012 89
spec 6249 6 2726
= 4095 446
imp 6251 89
all 6252
imp 6253 89
imp 6254 191
= 2355 848
imp 6256 89
all 6257
imp 6258 89
= 2360 1187
imp 4137 2426
imp 6261 89
imp 6262 89
imp 6260 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6259 6277
imp 6278 89
imp 6255 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6185 216
imp 1699 1843
imp 6286 89
imp 6287 89
imp 1836 6288
imp 6289 89
imp 6290 89
imp 6191 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6190 6305
imp 6306 89
imp 6285 6307
imp 6308 89
spec 6282 8 2726
= 4095 5
imp 6311 89
all 6312
imp 6313 89
= 18 0
imp 6314 6315
= 8 848
imp 6317 89
all 6318
imp 6319 89
= 1436 1187
* 59 2274
= 6322 17
imp 6323 89
imp 1146 6324
imp 6325 89
imp 6326 89
imp 1495 6327
imp 6328 89
imp 6329 89
imp 4137 6330
imp 6331 89
imp 6332 89
imp 6321 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6320 6347
imp 6348 89
imp 6316 6349
imp 6350 89
= 1 127
refl 112
law 6353
subst 6352 112 168 2726 6354
imp 2485 2043
imp 2515 2900
imp 6357 89
imp 6358 89
imp 2491 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 2490 6373
imp 6374 89
imp 6356 6375
imp 6376 89
= 2481 636
imp 6378 89
all 6379
imp 6380 89
imp 6381 191
= 637 590
imp 6383 89
all 6384
imp 6385 89
= 1733 798
imp 2515 1772
imp 6388 89
imp 6389 89
imp 6387 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6386 6404
imp 6405 89
imp 6382 6406
imp 6407 89
= 4095 636
imp 6409 89
all 6410
imp 6411 89
imp 6412 5677
= 637 848
imp 6414 89
all 6415
imp 6416 89
= 1733 1187
imp 1769 5685
imp 6419 89
imp 6420 89
imp 4137 6421
imp 6422 89
imp 6423 89
imp 6418 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6417 6438
imp 6439 89
imp 6413 6440
imp 6441 89
imp 6408 6442
imp 6377 6443
= 1023 446
imp 6445 89
all 6446
imp 6447 89
imp 6448 1306
= 2355 597
imp 6450 89
all 6451
imp 6452 89
= 2360 1036
imp 1075 2958
imp 6455 89
imp 6456 89
imp 6454 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6453 6471
imp 6472 89
imp 6449 6473
imp 6474 89
= 1023 638
imp 6476 89
all 6477
imp 6478 89
imp 6479 191
= 1046 597
imp 6481 89
all 6482
imp 6483 89
= 4452 1036
imp 1075 4616
imp 6486 89
imp 6487 89
imp 6485 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6484 6502
imp 6503 89
imp 6480 6504
imp 6505 89
= 4163 638
imp 6507 89
all 6508
imp 6509 89
imp 6510 216
= 1046 1022
imp 6512 89
all 6513
imp 6514 89
= 4452 1321
imp 4513 1843
imp 6517 89
imp 6518 89
imp 4209 6519
imp 6520 89
imp 6521 89
imp 6516 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6515 6536
imp 6537 89
imp 6511 6538
imp 6539 89
imp 6506 6540
imp 6475 6541
all 6542
spec 5889 17 5890
spec 6543 5 6544
spec 6444 1 6545
mp 2480 6546 2726
mp 6246 6547 2726
subst 6351 168 112 6355 6548
mp 6309 6310 6549
intro 6550
mp 6284 2726 6551
intro 6552
gen 6553
mp 6248 6250 6554
intro 6555
dne 6556
mp 6215 2726 6557
intro 6558
gen 6559
mp 6146 6181 6560
intro 6561
dne 6562
mp 6113 2726 6563
intro 6564
gen 6565
mp 196 6110 6566
intro 6567
dne 6568
mp 5966 2726 6569
intro 6570
+ 281 1
= 6572 5
imp 6573 89
all 6574
imp 6575 89
imp 6576 1545
= 8 168
imp 6578 89
all 6579
imp 6580 89
= 1436 638
= 1046 4038
imp 6583 89
all 6584
imp 6585 89
+ 4043 446
= 17 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
imp 6594 89
imp 4035 6595
imp 6596 89
imp 6597 89
imp 258 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 1880
imp 6607 89
imp 6608 89
imp 6582 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6581 6623
imp 6624 89
imp 6577 6625
imp 6626 89
spec 5964 51 2726
= 5908 5
imp 6629 89
all 6630
imp 6631 89
imp 6632 1545
= 8 380
imp 6634 89
all 6635
imp 6636 89
= 1436 848
imp 5942 1880
imp 6639 89
imp 6640 89
imp 6638 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6637 6655
imp 6656 89
imp 6633 6657
imp 6658 89
spec 1626 6 2726
subst 6659 0 1 6097 6660
mp 6627 6628 6661
intro 6662
mp 5966 2726 6663
intro 6664
mp 192 6571 6665
intro 6666
dne 6667
gen 6668
intro 6669
gen 6670
mp 5969 6108 6671
mp 2042 5906 6672
intro 6673
imp 1305 89
= 112 17
imp 6676 89
= 17 112
imp 6678 89
imp 5469 89
= 637 5
imp 6681 89
all 6682
imp 6683 89
imp 6680 6684
imp 710 6685
spec 210 17 2726
spec 6686 112 6687
imp 5363 89
imp 6689 5368
spec 240 112 2726
spec 6690 17 6691
mp 6675 6692 2726
mp 1311 6688 6693
subst 4020 17 112 2726 4894
mp 6676 2726 6695
intro 6696
mp 6679 6694 6697
imp 1799 6315
imp 1769 6327
imp 6700 89
imp 6701 89
imp 1836 6702
imp 6703 89
imp 6704 89
imp 1801 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 642 6719
imp 6720 89
imp 6699 6721
imp 6722 89
imp 1727 1306
imp 1769 1378
imp 6725 89
imp 6726 89
imp 1675 6727
imp 6728 89
imp 6729 89
imp 1734 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 1732 6744
imp 6745 89
imp 6724 6746
imp 6747 89
+ 636 5
= 6749 446
imp 2949 4025
imp 2423 4069
imp 6752 89
imp 6753 89
imp 2515 6754
imp 6755 89
imp 6756 89
imp 2955 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 2954 6771
imp 6772 89
imp 6751 6773
imp 6774 89
= 113 0
imp 5416 6776
* 59 3176
= 6778 17
imp 6779 89
imp 1146 6780
imp 6781 89
imp 6782 89
imp 4513 6783
imp 6784 89
imp 6785 89
imp 4137 6786
imp 6787 89
imp 6788 89
imp 5422 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 5421 6803
imp 6804 89
imp 6777 6805
imp 6806 89
imp 5676 6807
imp 6775 6808
imp 6750 6809
+ 638 17
= 6811 590
imp 6812 5791
all 6813
+ 848 17
= 6815 597
= 4340 597
imp 6817 89
all 6818
imp 6819 89
imp 6820 1306
= 3490 765
imp 6822 89
all 6823
imp 6824 89
= 3495 1179
imp 4384 3558
imp 6827 89
imp 6828 89
imp 6826 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6825 6843
imp 6844 89
imp 6821 6845
imp 6846 89
= 4340 1022
imp 6848 89
all 6849
imp 6850 89
imp 6851 191
= 1023 765
imp 6853 89
all 6854
imp 6855 89
+ 1321 112
= 6857 1179
= 637 4184
imp 6859 89
all 6860
imp 6861 89
+ 4189 127
= 17 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
imp 6870 89
imp 4181 6871
imp 6872 89
imp 6873 89
imp 258 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 1272
imp 6883 89
imp 6884 89
imp 4384 6885
imp 6886 89
imp 6887 89
imp 6858 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6856 6902
imp 6903 89
imp 6852 6904
imp 6905 89
= 4269 1022
imp 6907 89
all 6908
imp 6909 89
imp 6910 216
= 1023 1222
imp 6912 89
all 6913
imp 6914 89
= 6857 1648
imp 6882 1843
imp 6917 89
imp 6918 89
imp 4315 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6915 6936
imp 6937 89
imp 6911 6938
imp 6939 89
imp 6906 6940
imp 6847 6941
imp 6816 6942
all 6943
all 6944
= 1628 765
= 4538 127
imp 6947 89
all 6948
imp 6949 89
imp 6950 1306
= 128 798
imp 6952 89
all 6953
imp 6954 89
= 1639 1084
imp 4582 1702
imp 6957 89
imp 6958 89
imp 6956 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6955 6973
imp 6974 89
imp 6951 6975
imp 6976 89
= 4538 636
imp 6978 89
all 6979
imp 6980 89
imp 6981 191
= 637 798
imp 6983 89
all 6984
imp 6985 89
= 1733 1084
imp 4582 1772
imp 6988 89
imp 6989 89
imp 6987 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 6986 7004
imp 7005 89
imp 6982 7006
imp 7007 89
= 4442 636
imp 7009 89
all 7010
imp 7011 89
imp 7012 216
= 637 1187
imp 7014 89
all 7015
imp 7016 89
= 1733 1085
imp 4489 1846
imp 7019 89
imp 7020 89
imp 7018 7021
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
imp 7032 89
all 7033
imp 7034 89
imp 7017 7035
imp 7036 89
imp 7013 7037
imp 7038 89
imp 7008 7039
imp 6977 7040
imp 6946 7041
all 7042
all 7043
all 7044
spec 1874 127 2726
spec 7045 112 7046
spec 6945 1 7047
spec 6814 17 7048
spec 6810 5 7049
mp 1908 7050 2726
mp 2921 7051 2726
mp 6748 7052 2726
mp 6723 2726 7053
intro 7054
gen 7055
mp 1910 6698 7056
intro 7057
dne 7058
mp 2031 2726 7059
intro 7060
imp 1799 191
imp 1836 1772
imp 7063 89
imp 7064 89
imp 1801 7065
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
imp 642 7079
imp 7080 89
imp 7062 7081
imp 7082 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 7087 89
all 7088
imp 7089 89
imp 7090 1545
= 113 112
imp 7092 89
all 7093
imp 7094 89
= 1312 590
imp 1372 1602
imp 7097 89
imp 7098 89
imp 1214 7099
imp 7100 89
imp 7101 89
imp 7096 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7095 7116
imp 7117 89
imp 7091 7118
imp 7119 89
imp 7090 1306
imp 1214 1381
imp 7122 89
imp 7123 89
imp 7096 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7095 7138
imp 7139 89
imp 7121 7140
imp 7141 89
= 637 127
imp 7143 89
all 7144
imp 7145 89
imp 7146 2043
= 128 127
imp 7148 89
all 7149
imp 7150 89
= 1639 597
imp 1348 2900
imp 7153 89
imp 7154 89
imp 7152 7155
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
imp 7166 89
all 7167
imp 7168 89
imp 7151 7169
imp 7170 89
imp 7147 7171
imp 7172 89
imp 7146 191
imp 1348 2174
imp 7175 89
imp 7176 89
imp 7152 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7151 7191
imp 7192 89
imp 7174 7193
imp 7194 89
imp 7195 2893
imp 7173 7196
= 1046 446
imp 7198 89
all 7199
imp 7200 89
imp 7201 1306
= 2355 446
imp 7203 89
all 7204
imp 7205 89
= 2360 765
imp 1675 2958
imp 7208 89
imp 7209 89
imp 7207 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7206 7224
imp 7225 89
imp 7202 7226
imp 7227 89
imp 7201 191
imp 1675 2426
imp 7230 89
imp 7231 89
imp 7207 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7206 7246
imp 7247 89
imp 7229 7248
imp 7249 89
imp 7250 104
imp 7228 7251
all 7252
= 2481 112
imp 7254 89
all 7255
imp 7256 89
imp 7257 1306
= 113 590
imp 7259 89
all 7260
imp 7261 89
= 1312 798
imp 2515 1381
imp 7264 89
imp 7265 89
imp 7263 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7262 7280
imp 7281 89
imp 7258 7282
imp 7283 89
imp 7257 191
imp 2515 1406
imp 7286 89
imp 7287 89
imp 7263 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7262 7302
imp 7303 89
imp 7285 7304
imp 7305 89
imp 7306 104
imp 7284 7307
all 7308
all 7309
spec 1432 17 2726
spec 7310 17 7311
spec 7253 5 7312
spec 7197 51 7313
imp 3070 2043
imp 1572 2900
imp 7316 89
imp 7317 89
imp 3072 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 710 7332
imp 7333 89
imp 7315 7334
imp 7335 89
subst 7336 112 17 2726 2726
mp 7142 7314 7337
spec 1901 17 2726
mp 7120 7338 7339
refl 5
law 7341
subst 7086 5 51 7340 7342
= 313 51
imp 1793 191
imp 1727 7345
imp 4010 191
imp 3983 7347
all 7348
spec 1300 112 2726
spec 7349 168 7350
spec 7346 1 7351
= 7 636
imp 7353 89
all 7354
imp 7355 89
subst 6352 112 17 2726 6354
spec 92 168 2726
subst 7356 17 112 7357 7358
mp 1906 7352 7359
mp 1972 7360 2726
subst 4917 1 0 7361 5188
add0 51
law 7363
subst 7344 0 1 7362 7364
subst 7085 51 5 7343 7365
refl 8
law 7367
subst 7084 8 51 7366 7368
imp 7356 1545
= 1733 127
imp 1769 1602
imp 7372 89
imp 7373 89
imp 1572 7374
imp 7375 89
imp 7376 89
imp 7371 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 6684 7391
imp 7392 89
imp 7370 7393
imp 7394 89
= 380 193
refl 168
law 7397
subst 7396 17 112 7357 7398
spec 1901 168 2726
subst 7395 168 380 7399 7400
subst 7083 51 8 7369 7401
mp 2031 2726 7402
intro 7403
mp 6677 7061 7404
intro 7405
dne 7406
mp 2031 2726 7407
intro 7408
= 13 0
imp 2943 191
imp 1633 7411
spec 7349 17 7350
spec 7412 5 7413
mp 1305 7414 2726
mp 1402 7415 2726
subst 7086 5 0 7416 7342
= 2 0
= 113 380
imp 7419 89
all 7420
imp 7421 89
imp 710 5363
imp 1633 7423
= 2481 5
imp 7425 89
all 7426
imp 7427 89
imp 108 7428
imp 3983 7429
all 7430
spec 125 380 2726
spec 7431 17 7432
spec 7424 168 7433
mp 1305 7434 2726
spec 102 17 2726
mp 7422 7435 7436
mp 1906 7352 7437
mp 1972 7438 2726
subst 4917 1 0 7439 5188
add0 0
law 7441
subst 7418 0 1 7440 7442
subst 7410 0 5 7417 7443
subst 7084 8 0 7444 7368
imp 5152 1434
imp 1836 1504
imp 7447 89
imp 7448 89
imp 5158 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 5157 7463
imp 7464 89
imp 7446 7465
imp 7466 89
imp 5152 7467
spec 1527 380 2726
spec 7468 168 7469
= 1795 6
imp 7471 89
all 7472
imp 7473 89
imp 5363 7474
spec 175 380 2726
spec 7475 17 7476
mp 1305 7477 2726
mp 1977 7470 7478
subst 7083 0 8 7445 7479
mp 2031 2726 7480
intro 7481
mp 6675 7409 7482
intro 7483
dne 7484
intro 7485
intro 7486
gen 7487
gen 7488
gen 7489
gen 7490
mp 2037 6674 7491
intro 7492
spec 892 1 2726
= 169 17
imp 7495 89
all 7496
imp 7497 89
imp 7498 1545
= 25 17
imp 7500 89
all 7501
imp 7502 89
= 1177 446
imp 1249 1602
imp 7505 89
imp 7506 89
imp 1461 7507
imp 7508 89
imp 7509 89
imp 7504 7510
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
imp 7521 89
all 7522
imp 7523 89
imp 7503 7524
imp 7525 89
imp 7499 7526
imp 7527 89
* 52 51
= 7529 1
+ 5 0
= 7531 5
= 3933 17
= 1597 5
imp 7534 7120
imp 917 7535
imp 1016 7536
imp 1016 7537
imp 7533 7538
= 3094 112
= 1046 1121
imp 7541 89
all 7542
imp 7543 89
+ 1126 446
= 17 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7544 7550
imp 7551 89
imp 7552 89
imp 1119 7553
imp 7554 89
imp 7555 89
imp 258 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
= 637 1121
imp 7565 89
all 7566
imp 7567 89
+ 1126 127
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7568 7574
imp 7575 89
imp 7576 89
imp 1119 7577
imp 7578 89
imp 7579 89
imp 258 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7146 1545
imp 1699 1602
imp 7590 89
imp 7591 89
imp 1348 7592
imp 7593 89
imp 7594 89
imp 7152 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7151 7609
imp 7610 89
imp 7589 7611
imp 7612 89
imp 1598 7613
imp 917 7614
imp 7588 7615
imp 7564 7616
imp 7540 7617
all 7618
= 2818 127
imp 7201 1545
imp 2423 1602
imp 7622 89
imp 7623 89
imp 1675 7624
imp 7625 89
imp 7626 89
imp 7207 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7206 7641
imp 7642 89
imp 7621 7643
imp 7644 89
imp 1598 7645
imp 917 7646
imp 1495 7647
imp 1572 7648
imp 7620 7649
all 7650
all 7651
= 2481 590
imp 7653 89
all 7654
imp 7655 89
imp 7656 1545
= 1030 590
imp 7658 89
all 7659
imp 7660 89
= 1035 798
imp 1112 1602
imp 7663 89
imp 7664 89
imp 2515 7665
imp 7666 89
imp 7667 89
imp 7662 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7661 7682
imp 7683 89
imp 7657 7684
imp 7685 89
imp 1598 7686
imp 1146 7687
imp 1249 7688
imp 1461 7689
imp 7504 7690
all 7691
all 7692
all 7693
= 1023 597
imp 7695 89
all 7696
imp 7697 89
imp 7698 1028
= 3490 597
imp 7700 89
all 7701
imp 7702 89
= 3495 1036
imp 3555 1152
imp 7705 89
imp 7706 89
imp 1075 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7703 7724
imp 7725 89
imp 7699 7726
imp 7727 89
imp 1251 7728
imp 1146 7729
imp 1372 7730
imp 1214 7731
imp 7096 7732
all 7733
all 7734
all 7735
all 7736
= 4340 590
imp 7738 89
all 7739
imp 7740 89
imp 7741 1028
= 1030 765
imp 7743 89
all 7744
imp 7745 89
= 1035 1179
imp 4384 1155
imp 7748 89
imp 7749 89
imp 7747 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7746 7764
imp 7765 89
imp 7742 7766
imp 7767 89
imp 1251 7768
imp 1146 7769
imp 1249 7770
imp 1348 7771
imp 6123 7772
all 7773
all 7774
all 7775
all 7776
all 7777
spec 1539 5 2726
spec 7778 5 7779
spec 7737 51 7780
spec 7694 0 7781
spec 7652 1 7782
spec 7619 1 7783
spec 7539 51 7784
add0 5
law 7786
mp 7532 7785 7787
mp 847 7788 2726
mp 847 7789 2726
mp 312 7790 2726
* 5 51
* 7792 51
= 7793 1
spec 53 1 2726
= 7793 52
refl 7529
law 7797
subst 7796 52 1 7795 7798
subst 7794 52 1 7795 7799
mp 7530 7791 7800
mp 7528 2726 7801
intro 7802
gen 7803
mp 891 7494 7804
intro 7805
dne 7806
gen 7807
mp 1902 7493 7808
intro 7809
= 740 1224
imp 7811 89
all 7812
imp 7813 89
+ 1229 112
= 17 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7814 7820
imp 7821 89
imp 7822 89
imp 1221 7823
imp 7824 89
imp 7825 89
imp 258 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
spec 892 127 2726
imp 5416 6315
imp 4513 6327
imp 7839 89
imp 7840 89
imp 4137 7841
imp 7842 89
imp 7843 89
imp 5422 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 5421 7858
imp 7859 89
imp 7838 7860
imp 7861 89
+ 112 17
= 7863 0
imp 5475 7864
+ 597 590
* 59 7866
= 7867 17
imp 7868 89
imp 1146 7869
imp 7870 89
imp 7871 89
imp 5506 7872
imp 7873 89
imp 7874 89
imp 4209 7875
imp 7876 89
imp 7877 89
imp 5482 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 5480 7892
imp 7893 89
imp 7865 7894
imp 7895 89
imp 6910 6029
* 59 2214
= 7898 17
imp 7899 89
imp 1146 7900
imp 7901 89
imp 7902 89
imp 6882 7903
imp 7904 89
imp 7905 89
imp 4315 7906
imp 7907 89
imp 7908 89
imp 6916 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 6915 7923
imp 7924 89
imp 7897 7925
imp 7926 89
* 638 1
* 1120 7928
* 7929 1436
* 1022 17
= 7930 7931
* 1222 112
s 7933
+ 7934 1
= 7935 4038
imp 7936 89
all 7937
imp 7938 89
+ 4043 7933
= 17 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7939 7945
imp 7946 89
imp 7947 89
imp 4035 7948
imp 7949 89
imp 7950 89
imp 258 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
* 1187 127
s 7960
+ 7961 1
= 7962 1923
imp 7963 89
all 7964
imp 7965 89
+ 1928 7960
= 17 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
imp 7974 89
imp 1920 7975
imp 7976 89
imp 7977 89
imp 258 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
* 1321 446
s 7987
+ 7988 1
= 7989 1744
imp 7990 89
all 7991
imp 7992 89
+ 1749 7987
= 17 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
imp 8001 89
imp 1741 8002
imp 8003 89
imp 8004 89
imp 258 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
+ 848 638
= 8014 1022
+ 1022 848
= 8016 1222
* 1648 590
s 8018
+ 8019 1
= 8020 1811
imp 8021 89
all 8022
imp 8023 89
+ 1816 8018
= 17 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8024 8030
imp 8031 89
imp 8032 89
imp 1808 8033
imp 8034 89
imp 8035 89
imp 258 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
= 740 1923
imp 8045 89
all 8046
imp 8047 89
+ 1928 112
= 17 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8048 8054
imp 8055 89
imp 8056 89
imp 1920 8057
imp 8058 89
imp 8059 89
imp 258 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
* 7931 1
* 8069 1837
= 8070 7933
= 4442 1222
imp 8072 89
all 8073
imp 8074 89
= 1837 0
imp 8075 8076
= 4340 1187
imp 8078 89
all 8079
imp 8080 89
+ 1648 112
= 8082 1085
= 637 4290
imp 8084 89
all 8085
imp 8086 89
+ 4295 127
= 17 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8087 8093
imp 8094 89
imp 8095 89
imp 4287 8096
imp 8097 89
imp 8098 89
imp 258 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
* 59 2286
= 8108 17
imp 8109 89
imp 1146 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
imp 8115 89
imp 4489 8116
imp 8117 89
imp 8118 89
imp 8083 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8081 8133
imp 8134 89
imp 8077 8135
imp 8136 89
imp 8071 8137
imp 8068 8138
imp 8013 8139
imp 8044 8140
imp 8017 8141
+ 1222 1022
= 8143 1187
* 1085 597
s 8145
+ 8146 1
= 8147 4112
imp 8148 89
all 8149
imp 8150 89
+ 4117 8145
= 17 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
imp 8159 89
imp 4109 8160
imp 8161 89
imp 8162 89
imp 258 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
= 740 1744
imp 8172 89
all 8173
imp 8174 89
+ 1749 112
= 17 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8175 8181
imp 8182 89
imp 8183 89
imp 1741 8184
imp 8185 89
imp 8186 89
imp 258 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
= 6322 7960
= 4643 1187
imp 8197 89
all 8198
imp 8199 89
= 2274 0
imp 8200 8201
= 4538 1321
imp 8203 89
all 8204
imp 8205 89
+ 1085 112
= 8207 1048
= 637 4464
imp 8209 89
all 8210
imp 8211 89
+ 4469 127
= 17 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8212 8218
imp 8219 89
imp 8220 89
imp 4461 8221
imp 8222 89
imp 8223 89
imp 258 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
+ 1036 798
* 59 8233
= 8234 17
imp 8235 89
imp 1146 8236
imp 8237 89
imp 8238 89
imp 8232 8239
imp 8240 89
imp 8241 89
imp 4690 8242
imp 8243 89
imp 8244 89
imp 8208 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8206 8259
imp 8260 89
imp 8202 8261
imp 8262 89
imp 8196 8263
imp 8195 8264
imp 4513 8265
imp 8171 8266
imp 8144 8267
all 8268
+ 1187 1222
= 8270 1321
= 740 1811
imp 8272 89
all 8273
imp 8274 89
+ 1816 112
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
imp 1808 8284
imp 8285 89
imp 8286 89
imp 258 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
+ 1809 1
= 8296 1321
imp 8297 89
all 8298
imp 8299 89
= 7866 0
imp 8300 8301
= 4712 1648
imp 8303 89
all 8304
imp 8305 89
+ 1048 112
= 8307 4102
v n19
s 8309
= 169 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 297
all 8315
all 8316
s 4454
* 8318 5
s 8319
= 1046 8320
imp 8321 89
all 8322
imp 8323 89
* 1 8320
+ 8325 446
= 17 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 8324 8331
imp 8332 89
imp 8333 89
imp 8317 8334
imp 8335 89
imp 8336 89
imp 258 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
= 637 4665
imp 8346 89
all 8347
imp 8348 89
+ 4670 127
= 17 8350
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
imp 8349 8355
imp 8356 89
imp 8357 89
imp 4662 8358
imp 8359 89
imp 8360 89
imp 258 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
* 59 2224
= 8370 17
imp 8371 89
imp 1146 8372
imp 8373 89
imp 8374 89
imp 8369 8375
imp 8376 89
imp 8377 89
imp 8345 8378
imp 8379 89
imp 8380 89
imp 8308 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8306 8395
imp 8396 89
imp 8302 8397
imp 8398 89
imp 7868 8399
imp 8295 8400
imp 5506 8401
imp 4209 8402
imp 8271 8403
all 8404
all 8405
+ 4110 1
= 8407 1648
imp 8408 89
all 8409
imp 8410 89
= 2214 0
imp 8411 8412
+ 1648 1
= 8414 1085
imp 8415 89
all 8416
imp 8417 89
+ 4102 112
= 8419 4174
v n20
s 8421
= 169 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 297
all 8427
all 8428
s 4655
* 8430 5
s 8431
= 1046 8432
imp 8433 89
all 8434
imp 8435 89
* 1 8432
+ 8437 446
= 17 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
imp 8445 89
imp 8429 8446
imp 8447 89
imp 8448 89
imp 258 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
= 637 8320
imp 8458 89
all 8459
imp 8460 89
+ 8325 127
= 17 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8461 8467
imp 8468 89
imp 8469 89
imp 8317 8470
imp 8471 89
imp 8472 89
imp 258 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
* 59 2296
= 8482 17
imp 8483 89
imp 1146 8484
imp 8485 89
imp 8486 89
imp 8481 8487
imp 8488 89
imp 8489 89
imp 8457 8490
imp 8491 89
imp 8492 89
imp 8420 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8418 8507
imp 8508 89
imp 8413 8509
imp 8510 89
imp 7899 8511
imp 1146 8512
imp 6882 8513
imp 4315 8514
imp 6916 8515
all 8516
all 8517
all 8518
+ 4182 1
= 8520 1085
imp 8521 89
all 8522
imp 8523 89
imp 8524 1028
+ 1085 1
= 8526 1048
imp 8527 89
all 8528
imp 8529 89
+ 4174 112
= 8531 4280
v n21
s 8533
= 169 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 297
all 8539
all 8540
s 8310
* 8542 5
s 8543
= 1046 8544
imp 8545 89
all 8546
imp 8547 89
* 1 8544
+ 8549 446
= 17 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8548 8555
imp 8556 89
imp 8557 89
imp 8541 8558
imp 8559 89
imp 8560 89
imp 258 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
= 637 8432
imp 8570 89
all 8571
imp 8572 89
+ 8437 127
= 17 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8573 8579
imp 8580 89
imp 8581 89
imp 8429 8582
imp 8583 89
imp 8584 89
imp 258 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 1152
imp 8594 89
imp 8595 89
imp 8569 8596
imp 8597 89
imp 8598 89
imp 8532 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8530 8613
imp 8614 89
imp 8525 8615
imp 8616 89
imp 1251 8617
imp 1146 8618
imp 8107 8619
imp 4489 8620
imp 8083 8621
all 8622
all 8623
all 8624
all 8625
= 1177 1048
+ 4288 1
= 8628 590
imp 8629 89
all 8630
imp 8631 89
imp 8632 1028
= 1030 4102
imp 8634 89
all 8635
imp 8636 89
= 1035 4454
v n22
s 8639
= 169 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 297
all 8645
all 8646
s 8422
* 8648 5
s 8649
= 1046 8650
imp 8651 89
all 8652
imp 8653 89
* 1 8650
+ 8655 446
= 17 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8654 8661
imp 8662 89
imp 8663 89
imp 8647 8664
imp 8665 89
imp 8666 89
imp 258 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 1155
imp 8676 89
imp 8677 89
imp 8638 8678
imp 8679 89
imp 8680 89
all 8681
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
imp 8637 8692
imp 8693 89
imp 8633 8694
imp 8695 89
imp 1251 8696
imp 1146 8697
imp 1249 8698
imp 4690 8699
imp 8627 8700
all 8701
all 8702
all 8703
all 8704
all 8705
spec 1539 1022 2726
spec 8706 848 8707
spec 8626 1436 8708
spec 8519 638 8709
spec 8406 7931 8710
spec 8269 1120 8711
spec 8142 7928 8712
= 8016 1
+ 848 446
s 8715
+ 1022 590
s 8717
= 8718 193
refl 8716
law 8720
subst 8719 8715 597 2726 8721
+ 446 590
+ 51 8723
+ 51 8724
= 1 8718
= 8718 1
+ 8724 51
+ 590 597
+ 51 8729
+ 8730 51
= 8731 1
+ 8723 51
+ 51 8733
+ 8729 51
+ 51 8735
= 8736 313
= 8735 1
+ 51 590
+ 446 8739
spec 3914 590 3920
+ 446 3854
+ 597 51
+ 590 8743
= 8744 1030
+ 1 597
= 3490 8746
spec 15 590 2726
spec 8747 51 8748
refl 8742
law 8750
subst 8745 3854 8739 8749 8751
+ 8729 1
+ 590 3490
= 8753 8754
+ 597 5
+ 8756 1
= 8757 3915
all 8758
spec 23 446 2726
spec 8759 590 8760
spec 8755 51 8761
subst 8738 8742 8740 8752 8762
subst 8738 8740 8724 8741 8763
refl 8734
law 8765
subst 8737 8733 8724 8764 8766
+ 8730 1
+ 51 8753
= 8768 8769
+ 51 5
+ 8771 1
+ 51 8
= 8772 8773
all 8774
spec 23 51 2726
spec 8775 8723 8776
spec 8770 51 8777
subst 8732 8734 8725 8767 8778
s 8724
= 1 8731
+ 8724 0
s 8782
+ 8730 0
s 8784
= 8785 193
add0 8724
law 8787
refl 8783
law 8789
subst 8786 8782 8724 8788 8790
addS 8724 0
law 8792
subst 8732 8783 8780 8791 8793
refl 8728
law 8795
subst 8781 8728 8780 8794 8796
= 8717 1
+ 8739 446
+ 51 597
+ 8800 590
= 8801 1
+ 51 2274
+ 51 7866
= 8804 313
spec 8747 446 8748
refl 8803
law 8807
subst 8805 2274 8723 8806 8808
+ 8800 1
+ 51 3490
= 8810 8811
spec 8775 590 8776
spec 8812 446 8813
subst 8802 8803 8724 8809 8814
= 8717 3857
= 1022 1
= 1 8743
= 8743 1
+ 590 0
s 8820
s 2830
= 8822 193
add0 590
law 8824
refl 8821
law 8826
subst 8823 8820 590 8825 8827
addS 590 0
law 8829
subst 8819 8821 848 8828 8830
refl 3854
law 8832
subst 8818 3854 848 8831 8833
subst 8817 3854 8739 8749 8834
refl 8715
law 8836
subst 8816 848 8739 8835 8837
subst 8798 8799 8724 8815 8838
subst 8719 8715 8724 8839 8721
subst 8727 8780 8728 8797 8840
subst 8727 8728 8725 8779 8841
subst 8726 8716 8725 8842 8721
+ 8739 3840
+ 8800 8739
= 8845 1
+ 590 3840
+ 51 8847
+ 597 8739
+ 51 8849
= 8850 313
= 8849 1
+ 597 313
= 8853 8811
+ 765 8
+ 765 1
+ 5 8856
= 8855 8857
all 8858
spec 34 590 2726
spec 8859 51 8860
spec 8854 446 8861
subst 8852 8803 8724 8809 8862
refl 8848
law 8864
subst 8851 8847 8724 8863 8865
spec 8812 3840 8813
subst 8846 8848 8725 8866 8867
+ 8739 638
+ 8800 848
= 8870 8810
= 848 1
= 1 3854
= 3854 1
+ 446 0
s 8875
= 8821 193
add0 446
law 8878
refl 8876
law 8880
subst 8877 8875 446 8879 8881
addS 446 0
law 8883
subst 8874 8876 638 8882 8884
refl 3852
law 8886
subst 8873 3852 638 8885 8887
subst 8872 3852 3840 3860 8888
refl 8869
law 8890
subst 8871 638 3840 8889 8891
+ 1 848
= 8016 8893
refl 8014
law 8895
subst 8894 848 8739 8835 8896
subst 8714 8869 8844 8892 8897
subst 8714 8844 8725 8868 8898
subst 8714 8725 8716 8843 8899
subst 8714 8716 1022 8722 8900
mp 8015 8713 8901
= 740 1650
imp 8903 89
all 8904
imp 8905 89
+ 1655 112
= 17 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 89
imp 1647 8915
imp 8916 89
imp 8917 89
imp 258 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
* 1648 112
s 8927
+ 8928 1
= 8929 1811
imp 8930 89
all 8931
imp 8932 89
+ 1816 8927
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8941 89
imp 1808 8942
imp 8943 89
imp 8944 89
imp 258 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8926 8953
spec 888 597 2726
spec 8954 17 8955
mp 1348 8956 2726
mp 8013 8902 8957
= 740 1323
imp 8959 89
all 8960
imp 8961 89
+ 1328 112
= 17 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8962 8968
imp 8969 89
imp 8970 89
imp 1320 8971
imp 8972 89
imp 8973 89
imp 258 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
* 1321 112
s 8983
+ 8984 1
= 8985 1744
imp 8986 89
all 8987
imp 8988 89
+ 1749 8983
= 17 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8989 8995
imp 8996 89
imp 8997 89
imp 1741 8998
imp 8999 89
imp 9000 89
imp 258 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 8982 9009
spec 888 590 2726
spec 9010 5 9011
mp 1372 9012 2726
mp 7986 8958 9013
= 740 1189
imp 9015 89
all 9016
imp 9017 89
+ 1194 112
= 17 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9018 9024
imp 9025 89
imp 9026 89
imp 1186 9027
imp 9028 89
imp 9029 89
imp 258 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
* 1187 112
s 9039
+ 9040 1
= 9041 1923
imp 9042 89
all 9043
imp 9044 89
+ 1928 9039
= 17 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9045 9051
imp 9052 89
imp 9053 89
imp 1920 9054
imp 9055 89
imp 9056 89
imp 258 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9038 9065
spec 888 446 2726
spec 9066 1 9067
mp 7834 9068 2726
mp 7959 9014 9069
* 7931 1120
* 9071 1837
= 9072 1
* 5 7928
* 9074 127
* 848 9075
* 1120 1
* 9077 112
* 638 9078
+ 9076 9079
* 17 1120
* 9081 446
* 1022 9082
* 7931 5
* 9084 127
* 848 9085
+ 9083 9086
= 9087 1
* 848 17
* 638 17
+ 9089 9090
* 1022 112
* 848 112
+ 9092 9093
* 193 112
= 9094 9095
= 1 765
= 1 8717
subst 9098 8715 597 2726 8837
refl 597
law 9100
subst 9097 597 8715 9099 9101
= 9094 1
* 17 446
* 17 590
+ 9104 9105
+ 17 9106
+ 17 9107
* 8716 17
* 8718 112
= 1 9110
= 9110 1
* 8725 17
+ 51 8730
* 9114 112
= 9115 1
* 51 17
* 8724 17
+ 9117 9118
* 51 112
* 8730 112
+ 9120 9121
= 9122 1
+ 17 9118
+ 112 9121
= 9125 113
= 9121 1
* 8723 17
+ 9117 9128
* 8729 112
+ 9120 9130
= 9131 1
+ 17 9128
+ 112 9130
= 9134 113
= 9130 1
* 446 17
* 590 17
+ 9137 9138
* 590 112
* 597 112
+ 9140 9141
= 9142 1
+ 9104 9138
* 112 590
+ 9145 9141
+ 9145 1
= 9146 9147
* 597 1
* 1 597
= 9149 9150
spec 66 590 2726
spec 9151 17 9152
refl 9144
law 9154
subst 9148 9138 9105 9153 9155
+ 1 9141
= 9142 9157
* 590 1
* 1 590
= 9159 9160
spec 66 446 2726
spec 9161 17 9162
refl 9139
law 9164
subst 9158 9137 9104 9163 9165
subst 9143 9144 9106 9156 9166
* 8729 1
+ 9159 9149
= 9168 9169
* 8756 1
+ 9149 59
= 9171 9172
all 9173
spec 80 446 2726
spec 9174 590 9175
spec 9170 17 9176
subst 9136 9139 9106 9167 9177
refl 9133
law 9179
subst 9135 9128 9106 9178 9180
+ 1 9130
= 9131 9182
spec 56 17 2726
refl 9129
law 9185
subst 9183 9117 17 9184 9186
subst 9132 9133 9107 9181 9187
* 8730 1
+ 55 9168
= 9189 9190
* 8771 1
+ 55 59
= 9192 9193
all 9194
spec 80 51 2726
spec 9195 8723 9196
spec 9191 17 9197
subst 9127 9129 9107 9188 9198
refl 9124
law 9200
subst 9126 9118 9107 9199 9201
+ 1 9121
= 9122 9203
refl 9119
law 9205
subst 9204 9117 17 9184 9206
subst 9123 9124 9108 9202 9207
* 9114 1
+ 55 9189
= 9209 9210
spec 9195 8724 9196
spec 9211 17 9212
subst 9116 9119 9108 9208 9213
* 1 112
= 9110 9215
refl 9109
law 9217
subst 9216 8716 8725 8842 9218
subst 9112 9113 9108 9214 9219
subst 9111 9109 9108 9220 9218
+ 17 9105
+ 17 9104
+ 9222 9223
* 112 597
+ 112 9225
+ 112 9145
+ 9226 9227
= 9228 1
+ 9105 9223
+ 17 9230
+ 9225 9227
+ 112 9232
= 9233 113
= 9232 1
+ 9105 9104
+ 17 9236
+ 9225 9145
+ 112 9238
= 9239 113
+ 9225 1
+ 1 9225
= 9241 9242
spec 15 9105 2726
spec 9243 9104 9244
refl 9237
law 9246
subst 9240 9236 9106 9245 9247
+ 9225 113
+ 112 9241
= 9249 9250
* 127 765
+ 9252 8
+ 9252 1
+ 5 9254
= 9253 9255
all 9256
spec 34 9105 2726
spec 9257 17 9258
spec 9251 9104 9259
subst 9235 9237 9107 9248 9260
refl 9231
law 9262
subst 9234 9230 9107 9261 9263
+ 9226 1
= 9265 9250
spec 3869 9105 3870
spec 9266 9223 9267
subst 9229 9231 9108 9264 9268
+ 9222 9090
+ 9226 9093
= 9271 9265
= 9093 1
* 3840 17
* 8739 112
= 9275 1
+ 9117 9137
+ 9120 9140
= 9278 1
+ 17 9137
+ 112 9140
= 9281 113
refl 9280
law 9283
subst 9282 9137 9104 9163 9284
+ 1 9140
= 9278 9286
refl 9277
law 9288
subst 9287 9117 17 9184 9289
subst 9279 9280 9223 9285 9290
* 8739 1
+ 55 9159
= 9292 9293
spec 9195 446 9196
spec 9294 17 9295
subst 9276 9277 9223 9291 9296
= 9093 9215
refl 9090
law 9299
subst 9298 638 3840 8889 9300
subst 9273 9274 9223 9297 9301
refl 9270
law 9303
subst 9272 9090 9223 9302 9304
+ 1 9093
= 9094 9306
= 9092 1
* 8739 17
* 8800 112
= 9310 1
+ 9117 9138
+ 9120 9141
= 9313 1
+ 17 9138
+ 112 9141
= 9316 113
refl 9315
law 9318
subst 9317 9138 9105 9153 9319
= 9313 9157
refl 9312
law 9322
subst 9321 9117 17 9184 9323
subst 9314 9315 9222 9320 9324
* 8800 1
+ 55 9149
= 9326 9327
spec 9195 590 9196
spec 9328 17 9329
subst 9311 9312 9222 9325 9330
= 9092 9215
refl 9089
law 9333
subst 9332 848 8739 8835 9334
subst 9308 9309 9222 9331 9335
refl 9091
law 9337
subst 9307 9089 9222 9336 9338
subst 9103 9270 9224 9305 9339
subst 9103 9224 9108 9269 9340
subst 9103 9108 9109 9221 9341
subst 9096 8715 597 9102 9342
* 1022 1
+ 9344 9086
= 9345 9094
= 1 9082
+ 590 638
= 9348 597
imp 6820 1028
imp 4384 7707
imp 9351 89
imp 9352 89
imp 6826 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 6825 9367
imp 9368 89
imp 9350 9369
imp 9370 89
= 4538 765
imp 9372 89
all 9373
imp 9374 89
= 446 0
imp 9375 9376
= 8856 798
imp 9378 89
all 9379
imp 9380 89
+ 1179 112
= 9382 1084
= 637 4359
imp 9384 89
all 9385
imp 9386 89
+ 4364 127
= 17 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9387 9393
imp 9394 89
imp 9395 89
imp 4357 9396
imp 9397 89
imp 9398 89
imp 258 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
* 59 798
= 9408 17
imp 9409 89
imp 1146 9410
imp 9411 89
imp 9412 89
imp 9407 9413
imp 9414 89
imp 9415 89
imp 4582 9416
imp 9417 89
imp 9418 89
imp 9383 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9381 9433
imp 9434 89
imp 9377 9435
imp 9436 89
+ 597 848
= 9438 765
= 2481 1650
imp 9440 89
all 9441
imp 9442 89
+ 1655 590
= 17 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 89
imp 1647 9452
imp 9453 89
imp 9454 89
imp 258 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
* 70 446
= 9464 112
imp 8068 9465
imp 1348 9466
imp 9463 9467
imp 9439 9468
imp 9437 9469
= 4712 798
imp 9471 89
all 9472
imp 9473 89
= 590 0
imp 9474 9475
+ 798 1
= 9477 1036
imp 9478 89
all 9479
imp 9480 89
+ 1084 112
= 9482 1047
= 637 4557
imp 9484 89
all 9485
imp 9486 89
+ 4562 127
= 17 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9487 9493
imp 9494 89
imp 9495 89
imp 4555 9496
imp 9497 89
imp 9498 89
imp 258 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
* 59 1036
= 9508 17
imp 9509 89
imp 1146 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
imp 9515 89
imp 4756 9516
imp 9517 89
imp 9518 89
imp 9483 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9481 9533
imp 9534 89
imp 9476 9535
imp 9536 89
+ 765 1022
= 9538 798
= 1023 1087
imp 9540 89
all 9541
imp 9542 89
+ 1092 597
= 17 9544
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 9543 9549
imp 9550 89
imp 9551 89
imp 1083 9552
imp 9553 89
imp 9554 89
imp 258 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
= 2045 127
imp 8195 9564
imp 2423 9565
imp 9563 9566
imp 9539 9567
imp 9537 9568
all 9569
= 8414 1036
imp 9571 89
all 9572
imp 9573 89
= 597 0
imp 9574 9575
+ 1036 1
= 9577 1179
imp 9578 89
all 9579
imp 9580 89
+ 1047 112
= 9582 1076
= 169 8309
imp 9584 89
all 9585
imp 9586 89
imp 9587 297
all 9588
all 9589
* 4454 5
s 9591
= 1046 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 446
= 17 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
imp 9605 89
imp 9590 9606
imp 9607 89
imp 9608 89
imp 258 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
= 637 4731
imp 9618 89
all 9619
imp 9620 89
+ 4736 127
= 17 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
imp 9629 89
imp 4729 9630
imp 9631 89
imp 9632 89
imp 258 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
* 59 1179
= 9642 17
imp 9643 89
imp 1146 9644
imp 9645 89
imp 9646 89
imp 9641 9647
imp 9648 89
imp 9649 89
imp 9617 9650
imp 9651 89
imp 9652 89
imp 9583 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9581 9667
imp 9668 89
imp 9576 9669
imp 9670 89
+ 798 1222
= 9672 1036
imp 8295 4065
imp 1112 9674
imp 1075 9675
imp 9673 9676
imp 9671 9677
all 9678
all 9679
= 8526 1179
imp 9681 89
all 9682
imp 9683 89
= 765 0
imp 9684 9685
+ 1179 1
= 9687 1084
imp 9688 89
all 9689
imp 9690 89
+ 1076 112
= 9692 1038
= 169 8421
imp 9694 89
all 9695
imp 9696 89
imp 9697 297
all 9698
all 9699
* 4655 5
s 9701
= 1046 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 446
= 17 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
imp 9715 89
imp 9700 9716
imp 9717 89
imp 9718 89
imp 258 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
= 637 9592
imp 9728 89
all 9729
imp 9730 89
+ 9597 127
= 17 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9731 9737
imp 9738 89
imp 9739 89
imp 9590 9740
imp 9741 89
imp 9742 89
imp 258 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
* 59 1084
= 9752 17
imp 9753 89
imp 1146 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
imp 9759 89
imp 9727 9760
imp 9761 89
imp 9762 89
imp 9693 9763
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
imp 9691 9777
imp 9778 89
imp 9686 9779
imp 9780 89
imp 1146 1148
imp 3555 9782
imp 4384 9783
imp 6826 9784
imp 9781 9785
all 9786
all 9787
all 9788
+ 1048 1
= 9790 1084
imp 9791 89
all 9792
imp 9793 89
imp 9794 1028
+ 1084 1
= 9796 1047
imp 9797 89
all 9798
imp 9799 89
+ 1038 112
= 9801 2551
= 169 8533
imp 9803 89
all 9804
imp 9805 89
imp 9806 297
all 9807
all 9808
* 8310 5
s 9810
= 1046 9811
imp 9812 89
all 9813
imp 9814 89
* 1 9811
+ 9816 446
= 17 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9815 9822
imp 9823 89
imp 9824 89
imp 9809 9825
imp 9826 89
imp 9827 89
imp 258 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
= 637 9702
imp 9837 89
all 9838
imp 9839 89
+ 9707 127
= 17 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9840 9846
imp 9847 89
imp 9848 89
imp 9700 9849
imp 9850 89
imp 9851 89
imp 258 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 1152
imp 9861 89
imp 9862 89
imp 9836 9863
imp 9864 89
imp 9865 89
imp 9802 9866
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
imp 9800 9880
imp 9881 89
imp 9795 9882
imp 9883 89
imp 9407 1252
imp 4582 9885
imp 9383 9886
imp 9884 9887
all 9888
all 9889
all 9890
all 9891
+ 4102 1
= 9893 590
imp 9894 89
all 9895
imp 9896 89
imp 9897 1028
= 1030 1076
imp 9899 89
all 9900
imp 9901 89
= 1035 2662
= 169 8639
imp 9904 89
all 9905
imp 9906 89
imp 9907 297
all 9908
all 9909
* 8422 5
s 9911
= 1046 9912
imp 9913 89
all 9914
imp 9915 89
* 1 9912
+ 9917 446
= 17 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9916 9923
imp 9924 89
imp 9925 89
imp 9910 9926
imp 9927 89
imp 9928 89
imp 258 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 1155
imp 9938 89
imp 9939 89
imp 9903 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9902 9954
imp 9955 89
imp 9898 9956
imp 9957 89
= 1177 1047
imp 4756 1253
imp 9959 9960
imp 9958 9961
all 9962
all 9963
all 9964
all 9965
all 9966
spec 1262 597 2726
spec 9967 590 9968
spec 9892 127 9969
spec 9789 638 9970
spec 9680 17 9971
spec 9570 5 9972
spec 9470 7928 9973
mp 9371 9974 2726
= 9438 1
subst 9098 8715 8724 8839 8837
= 9438 3490
refl 9348
law 9979
subst 9978 638 3840 8889 9980
subst 9976 8847 8724 8863 9981
subst 9976 8724 8715 9977 9982
subst 9976 8715 597 2726 9983
mp 9349 9975 9984
mp 1348 9985 2726
mp 1372 9986 2726
mp 7959 9987 9069
refl 9075
law 9989
subst 9347 9075 17 9988 9990
* 848 1
+ 9092 9992
= 9993 9094
= 1 9085
= 8715 597
imp 6851 4025
imp 6882 4069
imp 9998 89
imp 9999 89
imp 4384 10000
imp 10001 89
imp 10002 89
imp 6858 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 6856 10017
imp 10018 89
imp 9997 10019
imp 10020 89
= 4538 1222
imp 10022 89
all 10023
imp 10024 89
imp 10025 1028
= 4340 798
imp 10027 89
all 10028
imp 10029 89
= 8082 1084
imp 8107 1152
imp 10032 89
imp 10033 89
imp 4582 10034
imp 10035 89
imp 10036 89
imp 10031 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10030 10051
imp 10052 89
imp 10026 10053
imp 10054 89
= 8717 765
* 8069 127
= 10057 112
imp 9038 10058
imp 8013 10059
imp 9463 10060
imp 10056 10061
imp 10055 10062
= 4712 1187
imp 10064 89
all 10065
imp 10066 89
imp 10067 9376
= 4538 1036
imp 10069 89
all 10070
imp 10071 89
= 8207 1047
imp 8232 9413
imp 10074 89
imp 10075 89
imp 4756 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10072 10093
imp 10094 89
imp 10068 10095
imp 10096 89
+ 1222 597
= 10098 798
= 1373 127
imp 8982 10100
imp 4513 10101
imp 9563 10102
imp 10099 10103
imp 10097 10104
all 10105
= 8414 1321
imp 10107 89
all 10108
imp 10109 89
imp 10110 9475
= 4712 1179
imp 10112 89
all 10113
imp 10114 89
= 8307 1076
imp 8369 9513
imp 10117 89
imp 10118 89
imp 9617 10119
imp 10120 89
imp 10121 89
imp 10116 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10115 10136
imp 10137 89
imp 10111 10138
imp 10139 89
+ 1187 765
= 10141 1036
imp 8926 2046
imp 5506 10143
imp 1075 10144
imp 10142 10145
imp 10140 10146
all 10147
all 10148
= 8526 1648
imp 10150 89
all 10151
imp 10152 89
imp 10153 9575
= 8414 1084
imp 10155 89
all 10156
imp 10157 89
= 8419 1038
imp 8481 9647
imp 10160 89
imp 10161 89
imp 9727 10162
imp 10163 89
imp 10164 89
imp 10159 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10158 10179
imp 10180 89
imp 10154 10181
imp 10182 89
imp 1146 4065
imp 6882 10184
imp 4384 10185
imp 6858 10186
imp 10183 10187
all 10188
all 10189
all 10190
= 9790 1085
imp 10192 89
all 10193
imp 10194 89
imp 10195 1028
= 8526 1047
imp 10197 89
all 10198
imp 10199 89
= 8531 2551
imp 9836 8596
imp 10202 89
imp 10203 89
imp 10201 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10200 10218
imp 10219 89
imp 10196 10220
imp 10221 89
imp 8107 1252
imp 4582 10223
imp 10031 10224
imp 10222 10225
all 10226
all 10227
all 10228
all 10229
spec 9967 848 9968
spec 10230 112 10231
spec 10191 446 10232
spec 10149 17 10233
spec 10106 1120 10234
spec 10063 1 10235
mp 10021 10236 2726
mp 9996 10237 2726
mp 1348 10238 2726
mp 7986 10239 9013
mp 7834 10240 2726
refl 9078
law 10242
subst 9995 9078 17 10241 10243
subst 9994 17 9078 10244 9338
subst 9346 17 9075 9991 10245
subst 9088 9091 7931 9343 10246
* 5 112
* 1 10248
* 112 446
* 5 10250
* 1 10251
* 446 590
* 112 10253
* 5 10254
* 1 10255
* 5 9145
* 1 10257
* 5 127
* 1 10259
* 127 446
* 5 10261
* 1 10262
* 127 10253
* 5 10264
* 1 10265
* 127 590
* 5 10267
* 1 10268
+ 10266 10269
+ 10263 10270
+ 10260 10271
+ 10258 10272
+ 10256 10273
+ 10252 10274
+ 10249 10275
= 1 9087
+ 10256 10258
+ 10252 10278
+ 10249 10279
+ 10272 10280
* 5 9104
* 17 10253
* 5 10283
* 590 597
* 446 10285
* 17 10286
* 5 10287
* 446 597
* 17 10289
* 5 10290
+ 10288 10291
+ 10284 10292
+ 10282 10293
* 17 127
* 5 10295
* 17 10267
* 5 10297
* 127 10285
* 17 10299
* 5 10300
* 127 597
* 17 10302
* 5 10303
+ 10301 10304
+ 10298 10305
+ 10296 10306
+ 10294 10307
= 10308 1
+ 10258 10271
+ 10256 10310
+ 10252 10311
+ 10249 10312
+ 10260 10313
+ 10304 10293
+ 10301 10315
+ 10298 10316
+ 10296 10317
+ 10282 10318
= 10319 1
+ 10260 10312
+ 10249 10321
+ 10282 10317
+ 10296 10323
+ 10296 1
= 10324 10325
= 10323 1
+ 10260 10311
+ 10252 10328
+ 10282 10316
+ 10298 10330
+ 10298 1
= 10331 10332
= 10330 1
+ 10260 10310
+ 10256 10335
+ 10282 10315
+ 10301 10337
+ 10301 1
= 10338 10339
+ 10304 1
+ 10282 10341
+ 10282 1
+ 10304 10343
= 10342 10344
* 17 9145
+ 10346 8
+ 10346 1
+ 5 10348
= 10347 10349
all 10350
spec 34 10260 2726
spec 10351 10258 10352
spec 10345 10271 10353
refl 10336
law 10355
subst 10340 10335 10273 10354 10356
+ 10282 10339
+ 10301 10343
= 10358 10359
spec 10351 10256 10352
spec 10360 10310 10361
subst 10334 10336 10274 10357 10362
refl 10329
law 10364
subst 10333 10328 10274 10363 10365
+ 10282 10332
+ 10298 10343
= 10367 10368
spec 10351 10252 10352
spec 10369 10311 10370
subst 10327 10329 10275 10366 10371
refl 10322
law 10373
subst 10326 10321 10275 10372 10374
+ 10282 10325
+ 10296 10343
= 10376 10377
spec 10351 10249 10352
spec 10378 10312 10379
subst 10320 10322 10276 10375 10380
+ 10271 10280
+ 10260 10382
+ 10293 10307
+ 10282 10384
= 10385 10343
= 10384 1
+ 10258 10270
+ 10256 10388
+ 10252 10389
+ 10249 10390
+ 10263 10391
+ 10304 10292
+ 10301 10393
+ 10298 10394
+ 10296 10395
+ 10284 10396
= 10397 1
+ 10263 10390
+ 10249 10399
+ 10284 10395
+ 10296 10401
= 10402 10325
= 10401 1
+ 10263 10389
+ 10252 10405
+ 10284 10394
+ 10298 10407
= 10408 10332
= 10407 1
+ 10263 10388
+ 10256 10411
+ 10284 10393
+ 10301 10413
= 10414 10339
+ 10284 10341
+ 10284 1
+ 10304 10417
= 10416 10418
* 112 10285
* 17 10420
+ 10421 8
+ 10421 1
+ 5 10423
= 10422 10424
all 10425
spec 34 10263 2726
spec 10426 10258 10427
spec 10419 10270 10428
refl 10412
law 10430
subst 10415 10411 10310 10429 10431
+ 10284 10339
+ 10301 10417
= 10433 10434
spec 10426 10256 10427
spec 10435 10388 10436
subst 10410 10412 10311 10432 10437
refl 10406
law 10439
subst 10409 10405 10311 10438 10440
+ 10284 10332
+ 10298 10417
= 10442 10443
spec 10426 10252 10427
spec 10444 10389 10445
subst 10404 10406 10312 10441 10446
refl 10400
law 10448
subst 10403 10399 10312 10447 10449
+ 10284 10325
+ 10296 10417
= 10451 10452
spec 10426 10249 10427
spec 10453 10390 10454
subst 10398 10400 10313 10450 10455
+ 10270 10280
+ 10263 10457
+ 10292 10307
+ 10284 10459
= 10460 10417
= 10459 1
+ 10258 10269
+ 10256 10463
+ 10252 10464
+ 10249 10465
+ 10266 10466
+ 10304 10291
+ 10301 10468
+ 10298 10469
+ 10296 10470
+ 10288 10471
= 10472 1
+ 10266 10465
+ 10249 10474
+ 10288 10470
+ 10296 10476
= 10477 10325
= 10476 1
+ 10266 10464
+ 10252 10480
+ 10288 10469
+ 10298 10482
= 10483 10332
= 10482 1
+ 10266 10463
+ 10256 10486
+ 10288 10468
+ 10301 10488
= 10489 10339
+ 10288 10341
+ 10288 1
+ 10304 10492
= 10491 10493
* 597 765
* 590 10495
* 112 10496
* 17 10497
+ 10498 8
+ 10498 1
+ 5 10500
= 10499 10501
all 10502
spec 34 10266 2726
spec 10503 10258 10504
spec 10494 10269 10505
refl 10487
law 10507
subst 10490 10486 10388 10506 10508
+ 10288 10339
+ 10301 10492
= 10510 10511
spec 10503 10256 10504
spec 10512 10463 10513
subst 10485 10487 10389 10509 10514
refl 10481
law 10516
subst 10484 10480 10389 10515 10517
+ 10288 10332
+ 10298 10492
= 10519 10520
spec 10503 10252 10504
spec 10521 10464 10522
subst 10479 10481 10390 10518 10523
refl 10475
law 10525
subst 10478 10474 10390 10524 10526
+ 10288 10325
+ 10296 10492
= 10528 10529
spec 10503 10249 10504
spec 10530 10465 10531
subst 10473 10475 10391 10527 10532
+ 10269 10280
+ 10266 10534
+ 10291 10307
+ 10288 10536
= 10537 10492
= 10536 1
+ 10269 10279
+ 10249 10540
+ 10291 10306
+ 10296 10542
= 10543 10325
= 10542 1
+ 10269 10278
+ 10252 10546
+ 10291 10305
+ 10298 10548
= 10549 10332
= 10548 1
+ 10269 10258
+ 10256 10552
+ 10291 10304
+ 10301 10554
= 10555 10339
+ 10291 1
+ 1 10291
= 10557 10558
spec 15 10269 2726
spec 10559 10258 10560
refl 10553
law 10562
subst 10556 10552 10463 10561 10563
+ 10291 10339
+ 10301 10557
= 10565 10566
* 590 765
* 112 10568
* 17 10569
+ 10570 8
+ 10570 1
+ 5 10572
= 10571 10573
all 10574
spec 34 10269 2726
spec 10575 10256 10576
spec 10567 10258 10577
subst 10551 10553 10464 10564 10578
refl 10547
law 10580
subst 10550 10546 10464 10579 10581
+ 10291 10332
+ 10298 10557
= 10583 10584
spec 10575 10252 10576
spec 10585 10278 10586
subst 10545 10547 10465 10582 10587
refl 10541
law 10589
subst 10544 10540 10465 10588 10590
+ 10291 10325
+ 10296 10557
= 10592 10593
spec 10575 10249 10576
spec 10594 10279 10595
subst 10539 10541 10466 10591 10596
refl 10535
law 10598
subst 10538 10534 10466 10597 10599
+ 10292 1
+ 10288 10557
= 10601 10602
+ 10498 5
+ 10604 1
= 10605 10499
all 10606
spec 23 10266 2726
spec 10607 10269 10608
spec 10603 10280 10609
subst 10462 10535 10467 10600 10610
subst 10462 10467 10391 10533 10611
refl 10458
law 10613
subst 10461 10457 10391 10612 10614
+ 10293 1
+ 10284 10601
= 10616 10617
+ 10421 5
+ 10619 1
= 10620 10422
all 10621
spec 23 10263 2726
spec 10622 10270 10623
spec 10618 10280 10624
subst 10387 10458 10392 10615 10625
subst 10387 10392 10313 10456 10626
refl 10383
law 10628
subst 10386 10382 10313 10627 10629
+ 10294 1
+ 10282 10616
= 10631 10632
+ 10346 5
+ 10634 1
= 10635 10347
all 10636
spec 23 10260 2726
spec 10637 10271 10638
spec 10633 10280 10639
subst 10309 10383 10314 10630 10640
subst 10309 10314 10276 10381 10641
+ 10272 9079
+ 10294 9086
= 10644 10631
= 9086 1
+ 10249 10258
* 3840 10647
+ 10296 10304
* 8739 10649
= 10650 1
+ 10252 10256
+ 10647 10652
+ 10298 10301
+ 10649 10654
= 10655 1
+ 10258 10652
+ 10249 10657
+ 10304 10654
+ 10296 10659
= 10660 10325
= 10659 1
+ 10258 10256
+ 10252 10663
+ 10304 10301
+ 10298 10665
= 10666 10332
+ 1 10304
= 10341 10668
spec 15 10258 2726
spec 10669 10256 10670
refl 10664
law 10672
subst 10667 10663 10278 10671 10673
+ 10304 10332
+ 10298 10341
= 10675 10676
* 446 765
* 112 10678
* 17 10679
+ 10680 8
+ 10680 1
+ 5 10682
= 10681 10683
all 10684
spec 34 10258 2726
spec 10685 10252 10686
spec 10677 10256 10687
subst 10662 10664 10279 10674 10688
refl 10658
law 10690
subst 10661 10657 10279 10689 10691
+ 10649 1
+ 10296 10341
= 10693 10694
* 17 10250
+ 10696 5
+ 10697 1
+ 10696 8
= 10698 10699
all 10700
spec 23 10249 2726
spec 10701 10258 10702
spec 10695 10652 10703
subst 10656 10658 10280 10692 10704
* 51 10647
* 446 10647
+ 10706 10707
* 51 10649
* 590 10649
+ 10709 10710
= 10711 1
+ 10647 10707
+ 10649 10710
= 10714 10693
= 10710 1
* 446 10249
* 446 10258
+ 10717 10718
* 590 10296
* 590 10304
+ 10720 10721
= 10722 1
+ 10252 10718
+ 10298 10721
= 10725 10332
= 10721 1
* 446 10257
* 1 10728
* 590 10303
* 5 10730
= 10731 59
= 10730 1
* 446 9145
* 5 10734
* 590 10302
* 17 10736
= 10737 70
= 10736 1
* 10250 590
* 10267 1
* 127 9159
= 10741 10742
* 446 5
* 10744 1
* 446 59
= 10745 10746
all 10747
spec 86 112 2726
spec 10748 446 10749
spec 10743 590 10750
* 446 112
* 10752 590
* 590 127
* 10754 597
= 10755 9150
spec 9161 112 9162
refl 10753
law 10758
subst 10756 10752 10250 10757 10759
= 1 10755
* 10754 1
* 127 1
* 590 10763
= 10762 10764
* 597 5
* 10766 1
* 597 59
= 10767 10768
all 10769
spec 86 446 2726
spec 10770 112 10771
spec 10765 590 10772
subst 10761 10753 10734 10773 10759
subst 10739 10753 10740 10760 10774
subst 10739 10740 10254 10751 10775
refl 10735
law 10777
subst 10738 10734 10254 10776 10778
* 5 446
* 10780 9145
* 9105 1
* 17 9159
= 10782 10783
* 148 1
* 112 59
= 10785 10786
all 10787
spec 86 5 2726
spec 10788 446 10789
spec 10784 9145 10790
* 10744 9145
* 9138 10302
* 1 10302
= 10793 10794
spec 9161 5 9162
refl 10792
law 10797
subst 10795 10744 10780 10796 10798
= 1 10793
* 9138 1
* 590 70
= 10801 10802
spec 10770 5 10771
spec 10803 9145 10804
subst 10800 10792 10728 10805 10798
subst 10733 10792 10781 10799 10806
subst 10733 10781 10735 10791 10807
subst 10733 10735 10255 10779 10808
refl 10729
law 10810
subst 10732 10728 10255 10809 10811
* 1 446
* 10813 10257
* 5 590
* 10815 1
* 5 9159
= 10816 10817
spec 86 1 2726
spec 85 446 10819
spec 10818 10257 10820
* 446 1
* 10822 10257
* 590 5
* 10824 10303
* 1 10303
= 10825 10826
spec 9161 1 9162
refl 10823
law 10829
subst 10827 10822 10813 10828 10830
= 1 10825
* 10824 1
* 590 59
= 10833 10834
spec 10770 1 10771
spec 10835 10257 10836
subst 10832 10823 10718 10837 10830
subst 10727 10823 10814 10831 10838
subst 10727 10814 10729 10821 10839
subst 10727 10729 10256 10812 10840
refl 10724
law 10842
subst 10726 10718 10256 10841 10843
+ 1 10721
= 10722 10845
= 10720 1
* 446 10248
* 1 10848
* 590 10295
* 5 10850
= 10851 59
= 10850 1
* 5 10752
* 17 10754
= 10855 70
refl 10854
law 10857
subst 10856 10752 10250 10757 10858
* 10780 112
spec 10784 112 10790
* 10744 112
* 9138 127
* 1 127
= 10863 10864
refl 10862
law 10866
subst 10865 10744 10780 10796 10867
= 1 10863
spec 10803 112 10804
subst 10869 10862 10848 10870 10867
subst 10853 10862 10860 10868 10871
subst 10853 10860 10854 10861 10872
subst 10853 10854 10251 10859 10873
refl 10849
law 10875
subst 10852 10848 10251 10874 10876
* 10813 10248
spec 10818 10248 10820
* 10822 10248
* 10824 10295
* 1 10295
= 10881 10882
refl 10880
law 10884
subst 10883 10822 10813 10828 10885
= 1 10881
spec 10835 10248 10836
subst 10887 10880 10717 10888 10885
subst 10847 10880 10878 10886 10889
subst 10847 10878 10849 10879 10890
subst 10847 10849 10252 10877 10891
refl 10719
law 10893
subst 10846 10717 10252 10892 10894
subst 10723 10724 10652 10844 10895
* 590 10325
+ 10720 9159
= 10897 10898
* 597 8
+ 10766 9149
= 10900 10901
all 10902
spec 74 446 2726
spec 10903 10249 10904
spec 10899 10258 10905
subst 10716 10719 10652 10896 10906
refl 10713
law 10908
subst 10715 10707 10652 10907 10909
+ 1 10710
= 10711 10911
= 10709 1
* 51 10249
* 51 10258
+ 10914 10915
* 51 10296
* 51 10304
+ 10917 10918
= 10919 1
+ 10249 10915
+ 10296 10918
= 10922 10325
spec 56 10258 2726
refl 10921
law 10925
subst 10923 10915 10258 10924 10926
+ 1 10918
= 10919 10928
spec 56 10249 2726
refl 10916
law 10931
subst 10929 10914 10249 10930 10932
subst 10920 10921 10647 10927 10933
* 51 10325
+ 10917 55
= 10935 10936
* 51 8
+ 244 55
= 10938 10939
all 10940
spec 74 51 2726
spec 10941 10249 10942
spec 10937 10258 10943
subst 10913 10916 10647 10934 10944
refl 10708
law 10946
subst 10912 10706 10647 10945 10947
subst 10712 10713 10653 10910 10948
spec 9294 10647 9295
subst 10651 10708 10653 10949 10950
subst 10651 10653 10280 10705 10951
* 3840 9078
* 8739 9085
= 10954 9292
= 9085 1
* 1 10815
+ 64 10957
* 10958 112
* 5 17
* 17 597
* 5 10961
+ 10960 10962
* 10963 127
= 10964 1
* 64 112
* 10957 112
+ 10966 10967
* 10960 127
* 10962 127
+ 10969 10970
= 10971 1
+ 10249 10967
+ 10296 10970
= 10974 10325
= 10970 1
* 10815 112
* 1 10977
* 10961 127
* 5 10979
= 10980 59
= 10979 1
* 5 9140
* 597 127
* 17 10984
= 10985 70
spec 9151 112 9152
refl 10983
law 10988
subst 10986 9140 9145 10987 10989
* 10961 1
* 17 9149
= 10991 10992
spec 10788 590 10789
spec 10993 112 10994
subst 10982 10983 10257 10990 10995
refl 10978
law 10997
subst 10981 10977 10257 10996 10998
* 10962 1
* 5 10991
= 11000 11001
spec 85 10815 10819
spec 11002 112 11003
subst 10976 10978 10258 10999 11004
refl 10973
law 11006
subst 10975 10967 10258 11005 11007
+ 1 10970
= 10971 11009
* 10960 1
* 5 70
= 11011 11012
spec 85 5 10819
spec 11013 112 11014
refl 10968
law 11016
subst 11010 10966 10249 11015 11017
subst 10972 10973 10647 11008 11018
* 10963 1
+ 11011 11000
= 11020 11021
* 17 112
+ 11023 5
* 11024 1
* 11023 1
+ 11026 59
= 11025 11027
all 11028
spec 80 64 2726
spec 11029 10957 11030
spec 11022 112 11031
subst 10965 10968 10647 11019 11032
= 9085 10864
= 9084 1
+ 5 10815
* 11036 1
+ 17 10961
* 11038 5
= 11039 1
+ 59 10816
* 10961 5
+ 69 11042
= 11043 1
+ 64 10816
+ 10960 11042
+ 10960 1
= 11046 11047
= 11042 1
* 5 9160
* 5 597
* 17 11051
= 11052 1
* 64 590
spec 11013 590 11014
* 69 597
= 11056 9150
* 1 17
= 70 11058
spec 66 5 2726
spec 11059 1 11060
refl 2045
law 11062
subst 11057 59 64 11061 11063
= 1 11056
spec 10788 1 10789
spec 84 590 11066
subst 11065 2045 11050 11067 11063
subst 11053 2045 11054 11064 11068
subst 11053 11054 10957 11055 11069
* 17 10766
= 11071 70
spec 9151 1 9152
refl 10817
law 11074
subst 11072 9159 9160 11073 11075
spec 10993 1 10994
subst 11049 10817 11050 11076 11077
subst 11049 11050 10957 11070 11078
refl 11045
law 11080
subst 11048 10816 10957 11079 11081
+ 1 11042
= 11043 11083
refl 11041
law 11085
subst 11084 59 64 11061 11086
subst 11044 11045 10958 11082 11087
* 11038 1
+ 70 10991
= 11089 11090
* 135 1
+ 335 59
= 11092 11093
all 11094
spec 80 5 2726
spec 11095 10815 11096
spec 11091 1 11097
subst 11040 11041 10958 11088 11098
= 9084 64
= 7931 1
* 8739 5
* 8800 17
= 11103 1
+ 244 10824
* 597 17
+ 9117 11106
= 11107 1
+ 5 10824
+ 17 11106
= 11110 25
spec 9151 5 9152
refl 11109
law 11113
subst 11111 10824 10815 11112 11114
+ 1 11106
= 11107 11116
spec 56 5 2726
refl 11105
law 11119
subst 11117 244 5 11118 11120
subst 11108 11109 11036 11115 11121
spec 9328 5 9329
subst 11104 11105 11036 11122 11123
= 7931 11058
refl 1120
law 11126
subst 11125 848 8739 8835 11127
subst 11101 11102 11036 11124 11128
refl 9077
law 11130
subst 11100 1120 11036 11129 11131
subst 11035 11037 10958 11099 11132
subst 11034 9077 10958 11133 10243
subst 10956 10959 10647 11033 11134
refl 10953
law 11136
subst 10955 9078 10647 11135 11137
* 1 9085
= 9086 11139
refl 9079
law 11141
subst 11140 638 3840 8889 11142
subst 10646 10953 10648 11138 11143
subst 10646 10648 10280 10952 11144
refl 10643
law 11146
subst 10645 9079 10280 11145 11147
+ 1 9086
= 9087 11149
= 9083 1
+ 10260 10263
* 8739 11152
+ 10282 10284
* 8800 11154
= 11155 1
+ 11152 10270
+ 11154 1
+ 10282 10417
= 11158 11159
spec 10637 10263 10638
spec 11160 10270 11161
* 51 11152
* 590 11152
+ 11163 11164
* 51 11154
* 597 11154
+ 11166 11167
= 11168 1
+ 11152 11164
+ 11154 11167
= 11171 11158
= 11167 1
+ 10269 10266
spec 10559 10266 10560
* 590 10260
* 590 10263
+ 11176 11177
* 597 10282
* 597 10284
+ 11179 11180
= 11181 1
+ 10269 11177
+ 10291 11180
= 11184 10557
= 11180 1
* 590 10262
* 1 11187
* 597 10283
* 5 11189
= 11190 59
= 11189 1
* 590 10261
* 5 11193
* 597 10253
* 17 11195
= 11196 70
= 11195 1
* 590 446
* 127 11199
* 597 590
* 446 11201
= 11202 10822
spec 9151 446 9152
refl 11200
law 11205
subst 11203 11199 10253 11204 11206
* 10267 446
* 10289 1
* 446 9149
= 11209 11210
all 10835
spec 86 127 2726
spec 11212 590 11213
spec 11211 446 11214
* 10754 446
* 597 446
* 11217 590
= 11218 9160
spec 9151 127 9152
refl 11216
law 11221
subst 11219 10754 10267 11220 11222
= 1 11218
* 11217 1
* 597 10822
= 11225 11226
* 765 5
* 11228 1
* 765 59
= 11229 11230
all 11231
spec 86 590 2726
spec 11232 127 11233
spec 11227 446 11234
subst 11224 11216 11193 11235 11222
subst 11198 11216 11208 11223 11236
subst 11198 11208 11200 11215 11237
subst 11198 11200 10264 11207 11238
refl 11194
law 11240
subst 11197 11193 10264 11239 11241
* 10815 10261
spec 10993 10261 10994
* 10824 10261
* 11106 10253
* 1 10253
= 11246 11247
refl 11245
law 11249
subst 11248 10824 10815 11112 11250
= 1 11246
* 11106 1
* 597 70
= 11253 11254
spec 11232 5 11233
spec 11255 10261 11256
subst 11252 11245 11187 11257 11250
subst 11192 11245 11243 11251 11258
subst 11192 11243 11194 11244 11259
subst 11192 11194 10265 11242 11260
refl 11188
law 11262
subst 11191 11187 10265 11261 11263
* 9160 10262
* 11051 1
* 5 9149
= 11266 11267
spec 85 590 10819
spec 11268 10262 11269
* 9159 10262
* 10766 10283
* 1 10283
= 11272 11273
refl 11271
law 11275
subst 11274 9159 9160 11073 11276
= 1 11272
spec 11232 1 11233
spec 10769 10262 11279
subst 11278 11271 11177 11280 11276
subst 11186 11271 11265 11277 11281
subst 11186 11265 11188 11270 11282
subst 11186 11188 10266 11264 11283
refl 11183
law 11285
subst 11185 11177 10266 11284 11286
+ 1 11180
= 11181 11288
= 11179 1
* 590 10259
* 1 11291
* 597 9104
* 5 11293
= 11294 59
= 11293 1
* 5 10754
* 17 11217
= 11298 70
refl 11297
law 11300
subst 11299 10754 10267 11220 11301
* 10815 127
spec 10993 127 10994
* 10824 127
* 11106 446
= 11306 10813
refl 11305
law 11308
subst 11307 10824 10815 11112 11309
= 1 11306
spec 11255 127 11256
subst 11311 11305 11291 11312 11309
subst 11296 11305 11303 11310 11313
subst 11296 11303 11297 11304 11314
subst 11296 11297 10268 11302 11315
refl 11292
law 11317
subst 11295 11291 10268 11316 11318
* 9160 10259
spec 11268 10259 11269
* 9159 10259
* 10766 9104
* 1 9104
= 11323 11324
refl 11322
law 11326
subst 11325 9159 9160 11073 11327
= 1 11323
spec 10769 10259 11279
subst 11329 11322 11176 11330 11327
subst 11290 11322 11320 11328 11331
subst 11290 11320 11292 11321 11332
subst 11290 11292 10269 11319 11333
refl 11178
law 11335
subst 11289 11176 10269 11334 11336
subst 11182 11183 11174 11287 11337
* 597 10343
+ 11179 9149
= 11339 11340
* 765 8
* 765 1
+ 11228 11343
= 11342 11344
all 11345
spec 74 590 2726
spec 11346 10260 11347
spec 11341 10263 11348
subst 11173 11178 11174 11338 11349
subst 11173 11174 10270 11175 11350
refl 11170
law 11352
subst 11172 11164 10270 11351 11353
+ 1 11167
= 11168 11355
= 11166 1
* 51 10260
* 51 10263
+ 11358 11359
* 51 10282
* 51 10284
+ 11361 11362
= 11363 1
+ 10260 11359
+ 10282 11362
= 11366 10343
spec 56 10263 2726
refl 11365
law 11369
subst 11367 11359 10263 11368 11370
+ 1 11362
= 11363 11372
spec 56 10260 2726
refl 11360
law 11375
subst 11373 11358 10260 11374 11376
subst 11364 11365 11152 11371 11377
* 51 10343
+ 11361 55
= 11379 11380
spec 10941 10260 10942
spec 11381 10263 11382
subst 11357 11360 11152 11378 11383
refl 11165
law 11385
subst 11356 11163 11152 11384 11386
subst 11169 11170 11157 11354 11387
spec 9328 11152 9329
subst 11156 11165 11157 11388 11389
subst 11156 11157 10272 11162 11390
* 8739 9075
* 8800 9082
= 11393 9326
= 9082 1
* 1 10780
+ 64 11396
* 11397 127
* 5 9105
+ 10960 11399
* 11400 446
= 11401 1
* 64 127
* 11396 127
+ 11403 11404
* 10960 446
* 11399 446
+ 11406 11407
= 11408 1
+ 10260 11404
+ 10282 11407
= 11411 10343
= 11407 1
* 10780 127
* 1 11414
* 9105 446
* 5 11416
= 11417 59
= 11416 1
* 446 127
* 5 11420
* 17 11199
= 11422 70
spec 9161 127 9162
refl 11421
law 11425
subst 11423 11420 10261 11424 11426
spec 10784 127 10790
subst 11419 11421 10262 11427 11428
refl 11415
law 11430
subst 11418 11414 10262 11429 11431
* 11399 1
* 5 10782
= 11433 11434
spec 85 10780 10819
spec 11435 127 11436
subst 11413 11415 10263 11432 11437
refl 11410
law 11439
subst 11412 11404 10263 11438 11440
+ 1 11407
= 11408 11442
spec 11013 127 11014
refl 11405
law 11445
subst 11443 11403 10260 11444 11446
subst 11409 11410 11152 11441 11447
* 11400 1
+ 11011 11433
= 11449 11450
spec 11029 11396 11030
spec 11451 127 11452
subst 11402 11405 11152 11448 11453
= 9082 10813
= 9081 1
+ 1 10813
* 5 11457
* 17 11036
= 11459 1
* 5 10813
+ 59 11461
* 17 10815
+ 69 11463
= 11464 1
+ 64 11461
+ 10960 11463
= 11467 11047
= 11463 1
* 64 446
spec 11013 446 11014
* 69 590
= 11472 9160
refl 1373
law 11474
subst 11473 59 64 11061 11475
= 1 11472
spec 84 446 11066
subst 11477 1373 11461 11478 11475
subst 11469 1373 11470 11476 11479
subst 11469 11470 11396 11471 11480
refl 11466
law 11482
subst 11468 11461 11396 11481 11483
+ 1 11463
= 11464 11485
refl 11462
law 11487
subst 11486 59 64 11061 11488
subst 11465 11466 11397 11484 11489
* 112 8
+ 148 335
= 11491 11492
all 11493
spec 74 5 2726
spec 11494 1 11495
spec 72 10813 11496
subst 11460 11462 11397 11490 11497
= 9081 70
= 1120 1
* 3840 1
= 11102 1
+ 55 10822
= 11105 1
+ 1 10822
= 11109 8
refl 11505
law 11507
subst 11506 10822 10813 10828 11508
+ 1 10824
= 11105 11510
spec 56 1 2726
refl 11503
law 11513
subst 11511 55 1 11512 11514
subst 11504 11505 11457 11509 11515
spec 9294 1 9295
subst 11502 11503 11457 11516 11517
= 1120 64
refl 7928
law 11520
subst 11519 638 3840 8889 11521
subst 11500 11501 11457 11518 11522
refl 9074
law 11524
subst 11499 7928 11457 11523 11525
subst 11456 11458 11397 11498 11526
subst 11455 9074 11397 11527 9990
subst 11395 11398 11152 11454 11528
refl 11392
law 11530
subst 11394 9075 11152 11529 11531
* 1 9082
= 9083 11533
refl 9076
law 11535
subst 11534 848 8739 8835 11536
subst 11151 11392 11153 11532 11537
subst 11151 11153 10272 11391 11538
refl 9080
law 11540
subst 11150 9076 10272 11539 11541
subst 9088 10643 10281 11148 11542
subst 9088 10281 10276 10642 11543
subst 10277 9080 10276 11544 11541
* 5 10253
* 1 11546
+ 11547 10957
+ 11396 11548
+ 64 11549
+ 112 127
* 11550 11551
* 17 10285
* 5 11553
+ 11554 10962
+ 11399 11555
+ 10960 11556
+ 127 446
* 11557 11558
= 11559 1
+ 10249 10260
+ 11561 10312
+ 10296 10282
+ 11563 10317
= 11564 1
+ 11563 1
= 11566 10377
spec 10701 10260 10702
spec 11567 10312 11568
subst 11565 10322 10276 10375 11569
* 64 11551
* 11549 11551
+ 11571 11572
* 10960 11558
* 11556 11558
+ 11574 11575
= 11576 1
+ 11561 11572
+ 11563 11575
= 11579 11566
= 11575 1
+ 10252 10263
+ 11582 10389
+ 10298 10284
+ 11584 10394
= 11585 1
+ 11584 1
= 11587 10443
* 112 10289
* 17 11589
+ 11590 5
+ 11591 1
+ 11590 8
= 11592 11593
all 11594
spec 23 10252 2726
spec 11595 10263 11596
spec 11588 10389 11597
subst 11586 10406 10312 10441 11598
* 11396 11551
* 11548 11551
+ 11600 11601
* 11399 11558
* 11555 11558
+ 11603 11604
= 11605 1
+ 11582 11601
+ 11584 11604
= 11608 11587
= 11604 1
+ 10256 10266
+ 11611 10463
+ 10301 10288
+ 11613 10468
= 11614 1
+ 11613 1
= 11616 10511
* 446 10495
* 112 11618
* 17 11619
+ 11620 5
+ 11621 1
+ 11620 8
= 11622 11623
all 11624
spec 23 10256 2726
spec 11625 10266 11626
spec 11617 10463 11627
subst 11615 10487 10389 10509 11628
* 11547 11551
* 10957 11551
+ 11630 11631
* 11554 11558
* 10962 11558
+ 11633 11634
= 11635 1
+ 11611 11631
+ 11613 11634
= 11638 11616
= 11634 1
* 10957 127
+ 10967 11641
* 10962 446
+ 10970 11643
= 11644 1
+ 10258 11641
+ 10304 11643
= 11647 10341
= 11643 1
* 1 11303
* 10961 446
* 5 11651
= 11652 59
= 11651 1
subst 11654 11297 10268 11302 11304
refl 11650
law 11656
subst 11653 11303 10268 11655 11657
spec 11002 127 11003
subst 11649 11650 10269 11658 11659
refl 11646
law 11661
subst 11648 11641 10269 11660 11662
+ 1 11643
= 11644 11664
refl 11642
law 11666
subst 11665 10967 10258 11005 11667
subst 11645 11646 10463 11663 11668
* 10962 128
+ 10970 11000
= 11670 11671
* 112 765
* 17 11673
* 11674 8
* 11674 5
* 11674 1
+ 11676 11677
= 11675 11678
all 11679
spec 74 10957 2726
spec 11680 112 11681
spec 11672 127 11682
subst 11640 11642 10463 11669 11683
refl 11637
law 11685
subst 11639 11631 10463 11684 11686
+ 1 11634
= 11635 11688
= 11633 1
* 11547 112
* 11547 127
+ 11691 11692
* 11554 127
* 11554 446
+ 11694 11695
= 11696 1
+ 10256 11692
+ 10301 11695
= 11699 10339
= 11695 1
* 11546 127
* 1 11702
* 11553 446
* 5 11704
= 11705 59
= 11704 1
* 10253 127
* 5 11708
* 10285 446
* 17 11710
= 11711 70
= 11710 1
* 446 10267
* 590 10289
= 11715 1
* 10261 590
* 10253 1
* 446 9159
= 11718 11719
spec 11212 446 11213
spec 11720 590 11721
* 11420 590
* 11199 597
= 11724 9150
refl 11723
law 11726
subst 11725 11420 10261 11424 11727
= 1 11724
* 11199 1
* 590 10822
= 11730 11731
spec 10770 127 10771
spec 11732 590 11733
subst 11729 11723 11714 11734 11727
subst 11716 11723 11717 11728 11735
subst 11716 11717 10264 11722 11736
* 446 10754
* 590 11217
= 11739 9159
refl 11738
law 11741
subst 11740 10754 10267 11220 11742
* 10285 1
* 590 9149
= 11744 11745
spec 10770 590 10771
spec 11746 127 11747
subst 11713 11738 11714 11743 11748
subst 11713 11714 10264 11737 11749
refl 11709
law 11751
subst 11712 11708 10264 11750 11752
* 11553 1
* 17 11744
= 11754 11755
spec 10788 10253 10789
spec 11756 127 11757
subst 11707 11709 10265 11753 11758
refl 11703
law 11760
subst 11706 11702 10265 11759 11761
* 11554 1
* 5 11754
= 11763 11764
spec 85 11546 10819
spec 11765 127 11766
subst 11701 11703 10266 11762 11767
refl 11698
law 11769
subst 11700 11692 10266 11768 11770
+ 1 11695
= 11696 11772
= 11694 1
* 11546 112
* 1 11775
* 11553 127
* 5 11777
= 11778 59
= 11777 1
* 10253 112
* 5 11781
* 10285 127
* 17 11783
= 11784 70
= 11783 1
* 446 9140
* 590 10984
= 11788 9159
refl 11787
law 11790
subst 11789 9140 9145 10987 11791
spec 11746 112 11747
subst 11786 11787 10734 11792 11793
subst 11786 10734 10254 10776 11794
refl 11782
law 11796
subst 11785 11781 10254 11795 11797
spec 11756 112 11757
subst 11780 11782 10255 11798 11799
refl 11776
law 11801
subst 11779 11775 10255 11800 11802
spec 11765 112 11766
subst 11774 11776 10256 11803 11804
refl 11693
law 11806
subst 11773 11691 10256 11805 11807
subst 11697 11698 11611 11771 11808
* 11554 128
+ 11694 11763
= 11810 11811
* 112 10495
* 17 11813
* 11814 8
* 11814 5
* 11814 1
+ 11816 11817
= 11815 11818
all 11819
spec 74 11547 2726
spec 11820 112 11821
spec 11812 127 11822
subst 11690 11693 11611 11809 11823
refl 11632
law 11825
subst 11689 11630 11611 11824 11826
subst 11636 11637 11612 11687 11827
* 11555 1
+ 11763 11000
= 11829 11830
+ 11814 5
* 11832 1
+ 11817 59
= 11833 11834
all 11835
spec 80 11547 2726
spec 11836 10957 11837
spec 11831 11551 11838
subst 11610 11632 11612 11828 11839
subst 11610 11612 10389 11629 11840
refl 11607
law 11842
subst 11609 11601 10389 11841 11843
+ 1 11604
= 11605 11845
= 11603 1
* 11396 112
+ 11848 11404
* 11399 127
+ 11850 11407
= 11851 1
+ 10252 11404
+ 10298 11407
= 11854 10332
refl 11853
law 11856
subst 11855 11404 10263 11438 11857
= 11851 11442
= 11850 1
* 1 10860
* 9105 127
* 5 11862
= 11863 59
= 11862 1
subst 11865 10854 10251 10859 10861
refl 11861
law 11867
subst 11864 10860 10251 11866 11868
spec 11435 112 11436
subst 11860 11861 10252 11869 11870
refl 11849
law 11872
subst 11859 11848 10252 11871 11873
subst 11852 11853 11582 11858 11874
* 11399 128
+ 11850 11433
= 11876 11877
* 17 9225
* 11879 8
* 11879 5
* 11879 1
+ 11881 11882
= 11880 11883
all 11884
spec 74 11396 2726
spec 11885 112 11886
spec 11878 127 11887
subst 11847 11849 11582 11875 11888
refl 11602
law 11890
subst 11846 11600 11582 11889 11891
subst 11606 11607 11583 11844 11892
* 11556 1
+ 11433 11829
= 11894 11895
+ 11879 5
* 11897 1
+ 11882 59
= 11898 11899
all 11900
spec 80 11396 2726
spec 11901 11548 11902
spec 11896 11551 11903
subst 11581 11602 11583 11893 11904
subst 11581 11583 10312 11599 11905
refl 11578
law 11907
subst 11580 11572 10312 11906 11908
+ 1 11575
= 11576 11910
= 11574 1
+ 10966 11403
+ 10969 11406
= 11914 1
+ 10249 11403
+ 10296 11406
= 11917 10325
refl 11916
law 11919
subst 11918 11403 10260 11444 11920
+ 1 11406
= 11914 11922
refl 11913
law 11924
subst 11923 10966 10249 11015 11925
subst 11915 11916 11561 11921 11926
* 10960 128
+ 10969 11011
= 11928 11929
* 11023 8
* 11023 5
+ 11932 11026
= 11931 11933
all 11934
spec 74 64 2726
spec 11935 112 11936
spec 11930 127 11937
subst 11912 11913 11561 11927 11938
refl 11573
law 11940
subst 11911 11571 11561 11939 11941
subst 11577 11578 11562 11909 11942
* 11557 1
+ 11011 11894
= 11944 11945
spec 11029 11549 11030
spec 11946 11551 11947
subst 11560 11573 11562 11943 11948
subst 11560 11562 10276 11570 11949
* 11550 1436
* 11557 1837
= 11952 11944
+ 1 446
= 2355 11954
spec 15 127 2726
spec 11955 112 11956
refl 11951
law 11958
subst 11953 1436 11551 11957 11959
* 1 1837
= 9072 11961
= 9071 1
* 11036 11457
* 11038 11036
= 11965 1
+ 11397 11548
+ 11400 1
+ 11399 1
+ 10960 11969
= 11968 11970
+ 11024 1
+ 11023 8
= 11972 11973
all 11974
spec 23 64 2726
spec 11975 11396 11976
spec 11971 11548 11977
* 10815 11457
+ 11458 11979
* 10961 11036
+ 11459 11981
= 11982 1
+ 11397 11979
+ 11400 11981
= 11985 11968
= 11981 1
+ 10957 11547
+ 10962 1
+ 1 10962
= 11989 11990
spec 15 10957 2726
spec 11991 11547 11992
* 10815 10813
+ 10816 11994
* 10961 10815
+ 11042 11996
= 11997 1
+ 10957 11994
+ 10962 11996
= 12000 11989
= 11996 1
* 5 11247
* 5 10285
* 17 12004
= 12005 1
* 64 10253
spec 11013 10253 11014
* 59 10253
* 69 10285
* 1 10285
= 12010 12011
refl 12009
law 12013
subst 12012 59 64 11061 12014
= 1 12010
spec 84 10253 11066
subst 12016 12009 12003 12017 12014
subst 12006 12009 12007 12015 12018
subst 12006 12007 11547 12008 12019
* 590 10813
* 5 12021
* 597 10815
* 17 12023
= 12024 70
= 12023 1
* 1 11199
* 5 11201
= 12028 59
refl 12027
law 12030
subst 12029 11199 10253 11204 12031
* 9160 446
spec 11268 446 11269
* 9159 446
* 10766 590
= 12036 9160
refl 12035
law 12038
subst 12037 9159 9160 11073 12039
= 1 12036
spec 10769 446 11279
subst 12041 12035 12021 12042 12039
subst 12026 12035 12033 12040 12043
subst 12026 12033 12027 12034 12044
subst 12026 12027 11247 12032 12045
refl 12022
law 12047
subst 12025 12021 11247 12046 12048
spec 10993 10813 10994
subst 12002 12022 12003 12049 12050
subst 12002 12003 11547 12020 12051
refl 11999
law 12053
subst 12001 11994 11547 12052 12054
+ 1 11996
= 11997 12056
refl 11995
law 12058
subst 12057 10816 10957 11079 12059
subst 11998 11999 11988 12055 12060
* 10961 8
+ 11042 10991
= 12062 12063
* 11673 8
* 11673 5
* 11673 1
+ 12066 12067
= 12065 12068
all 12069
spec 74 10815 2726
spec 12070 1 12071
spec 12064 10813 12072
subst 11987 11995 11988 12061 12073
subst 11987 11988 11548 11993 12074
refl 11984
law 12076
subst 11986 11979 11548 12075 12077
+ 1 11981
= 11982 12079
refl 11980
law 12081
subst 12080 11458 11397 11498 12082
subst 11983 11984 11967 12078 12083
spec 11091 11457 11097
subst 11966 11980 11967 12084 12085
subst 11966 11967 11550 11978 12086
* 11036 7928
* 11038 1120
= 12089 11089
refl 12088
law 12091
subst 12090 7928 11457 11523 12092
* 1 1120
= 9071 12094
refl 7929
law 12096
subst 12095 1120 11036 11129 12097
subst 11963 12088 11964 12093 12098
subst 11963 11964 11550 12087 12099
refl 7930
law 12101
subst 11962 7929 11550 12100 12102
subst 9073 11951 11552 11960 12103
subst 9073 11552 10276 11950 12104
subst 9073 10276 9080 11545 12105
subst 9073 9080 7931 10247 12106
mp 7932 9070 12107
mp 7927 2726 12108
intro 12109
gen 12110
mp 7836 7837 12111
intro 12112
dne 12113
mp 7896 2726 12114
intro 12115
gen 12116
mp 7836 7837 12117
intro 12118
dne 12119
mp 7862 2726 12120
intro 12121
gen 12122
mp 7836 7837 12123
intro 12124
dne 12125
intro 12126
intro 12127
intro 12128
gen 12129
gen 12130
gen 12131
gen 12132
gen 12133
mp 1875 7810 12134
intro 12135
imp 262 1545
= 2 17
imp 12138 89
all 12139
imp 12140 89
= 1547 446
imp 1461 1605
imp 12143 89
imp 12144 89
imp 12142 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12141 12159
imp 12160 89
imp 12137 12161
imp 12162 89
* 55 51
= 12164 1
+ 0 5
= 12166 5
+ 0 17
= 12168 17
= 12164 5
= 740 0
imp 12171 89
all 12172
imp 12173 89
imp 12174 1545
= 2 112
imp 12176 89
all 12177
imp 12178 89
= 1547 590
imp 1214 1605
imp 12181 89
imp 12182 89
imp 12180 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12179 12197
imp 12198 89
imp 12175 12199
imp 12200 89
imp 12170 12201
imp 978 12202
imp 312 12203
imp 1016 12204
imp 12169 12205
= 1547 112
imp 1598 5220
imp 1146 12208
imp 1596 12209
imp 7564 12210
imp 12207 12211
all 12212
+ 0 127
= 12214 127
= 740 1470
imp 12216 89
all 12217
imp 12218 89
+ 1475 112
= 17 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12219 12225
imp 12226 89
imp 12227 89
imp 1468 12228
imp 12229 89
imp 12230 89
imp 258 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 5246 1545
imp 1675 1605
imp 12241 89
imp 12242 89
imp 5252 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 5251 12257
imp 12258 89
imp 12240 12259
imp 12260 89
imp 1598 12261
imp 12239 12262
imp 1596 12263
imp 1572 12264
imp 12215 12265
all 12266
all 12267
imp 5304 1545
imp 2515 1605
imp 12270 89
imp 12271 89
imp 5310 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 5309 12286
imp 12287 89
imp 12269 12288
imp 12289 89
imp 1598 12290
imp 1146 12291
imp 1596 12292
imp 1461 12293
imp 12142 12294
all 12295
all 12296
all 12297
= 1023 0
imp 12299 89
all 12300
imp 12301 89
imp 12302 1028
= 2 597
imp 12304 89
all 12305
imp 12306 89
= 1547 1036
imp 1596 1152
imp 12309 89
imp 12310 89
imp 1075 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12307 12328
imp 12329 89
imp 12303 12330
imp 12331 89
imp 1251 12332
imp 1146 12333
imp 1596 12334
imp 1214 12335
imp 12180 12336
all 12337
all 12338
all 12339
all 12340
spec 7778 0 7779
spec 12341 51 12342
spec 12298 5 12343
spec 12268 1 12344
spec 12213 51 12345
spec 12206 1 12346
spec 3 5 2726
mp 12167 12347 12348
mp 847 12349 2726
mp 312 12350 2726
mp 847 12351 2726
* 244 51
= 12353 1
= 12353 52
refl 12164
law 12356
subst 12355 55 1 11512 12357
subst 12354 52 1 7795 12358
mp 12165 12352 12359
mp 12163 2726 12360
intro 12361
gen 12362
mp 891 7494 12363
intro 12364
dne 12365
gen 12366
mp 1627 12136 12367
intro 12368
spec 181 590 2726
= 3490 5
imp 12371 89
all 12372
imp 12373 89
= 4340 5
imp 12375 89
all 12376
imp 12377 89
imp 12374 12378
imp 6820 12379
= 4538 17
imp 12381 89
all 12382
imp 12383 89
= 4538 5
imp 12385 89
all 12386
imp 12387 89
imp 108 12388
imp 12384 12389
all 12390
spec 125 848 2726
spec 12391 446 12392
spec 12380 590 12393
mp 1027 12394 2726
spec 1032 112 2726
mp 1178 12396 2726
intro 12397
mp 1034 12395 12398
mp 7698 12370 12399
intro 12400
dne 12401
intro 12402
mp 1029 2726 12403
+ 765 590
= 12405 798
imp 9038 4066
imp 12407 89
imp 12408 89
imp 2423 12409
imp 12410 89
imp 12411 89
imp 2515 12412
imp 12413 89
imp 12414 89
imp 12406 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
spec 1170 112 2726
+ 597 446
= 12428 765
= 1023 1650
imp 12430 89
all 12431
imp 12432 89
+ 1655 597
= 17 12434
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 12433 12439
imp 12440 89
imp 12441 89
imp 1647 12442
imp 12443 89
imp 12444 89
imp 258 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 9564 89
imp 7834 12454
imp 12455 89
imp 12456 89
imp 1699 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
imp 12462 89
imp 12429 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
spec 12424 17 2726
= 5679 597
= 2481 1323
imp 12474 89
all 12475
imp 12476 89
+ 1328 590
= 17 12478
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
imp 12477 12483
imp 12484 89
imp 12485 89
imp 1320 12486
imp 12487 89
imp 12488 89
imp 258 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 9465 89
imp 12239 12498
imp 12499 89
imp 12500 89
imp 1214 12501
imp 12502 89
imp 12503 89
imp 12497 12504
imp 12505 89
imp 12506 89
imp 12473 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
spec 12469 5 2726
spec 12510 1 2726
mp 1178 2726 2726
mp 1214 2726 2726
mp 1249 2726 2726
mp 1146 2726 2726
mp 1251 12518 2726
intro 12519
mp 1271 12517 12520
intro 12521
mp 1274 12516 12522
intro 12523
mp 1277 12515 12524
intro 12525
mp 1280 12514 12526
intro 12527
mp 12512 12513 12528
intro 12529
mp 12471 12472 12530
intro 12531
mp 12426 12427 12532
intro 12533
intro 12534
mp 1173 12404 12535
intro 12536
intro 12537
intro 12538
intro 12539
intro 12540
intro 12541
gen 12542
gen 12543
gen 12544
gen 12545
gen 12546
gen 12547
gen 12548
mp 1540 12369 12549
intro 12550
intro 6064
mp 1435 2726 12552
spec 181 5 2726
= 740 5
imp 12555 89
all 12556
imp 12557 89
imp 108 12558
imp 1267 12559
imp 108 6684
imp 6117 12561
all 12562
spec 125 6 2726
spec 12563 1 12564
spec 12560 5 12565
mp 186 12566 2726
mp 204 12567 2726
mp 7498 12554 12568
intro 12569
dne 12570
intro 12571
mp 1522 12553 12572
intro 12573
intro 12574
gen 12575
gen 12576
mp 1528 12551 12577
intro 12578
= 127 112
imp 1146 89
all 12581
spec 892 17 2726
= 446 127
= 69 193
imp 12585 89
all 12586
= 59 0
imp 12588 89
spec 198 59 2726
= 0 59
imp 326 6056
spec 189 0 2726
spec 12592 59 12593
= 313 148
imp 12595 89
all 12596
imp 12597 89
imp 326 12598
imp 571 12599
spec 333 5 2726
spec 12600 1 12601
imp 8982 326
spec 991 590 2726
spec 12603 5 12604
mp 1372 12605 2726
mp 322 12602 12606
imp 12239 326
spec 991 112 2726
spec 12608 1 12609
mp 1146 12610 2726
mp 326 12607 12611
mp 330 12594 12612
= 1 69
refl 59
law 12615
subst 12614 59 0 2726 12616
mp 12591 12613 12617
intro 12618
mp 12589 12590 12619
= 590 446
* 590 193
* 446 193
= 12622 12623
* 597 193
= 12625 12622
= 597 590
imp 12626 12627
* 765 193
= 12629 221
= 765 5
imp 12630 12631
all 12632
spec 229 590 2726
spec 12633 446 12634
spec 12628 1 12635
= 9149 9159
* 597 430
= 12638 1
* 446 69
* 430 597
= 12641 1
= 127 1
* 69 446
* 430 590
= 12645 1
* 590 430
= 1 12647
= 12647 1
* 446 10960
* 590 11023
= 12651 1
* 5 9137
* 17 9140
= 12654 70
refl 12653
law 12656
subst 12655 9137 9104 9163 12657
* 10780 17
spec 10784 17 10790
* 10744 17
* 9138 112
= 12662 9215
refl 12661
law 12664
subst 12663 10744 10780 10796 12665
= 1 12662
spec 10803 17 10804
subst 12667 12661 12650 12668 12665
subst 12652 12661 12659 12666 12669
subst 12652 12659 12653 12660 12670
subst 12652 12653 10282 12658 12671
= 12647 9159
= 335 9215
spec 66 17 2726
spec 12674 5 12675
refl 12640
law 12677
subst 12673 69 10960 12676 12678
subst 12649 12650 10282 12672 12679
subst 12648 12640 10282 12680 12678
* 17 335
= 11026 12682
spec 10788 17 10789
spec 12683 446 12684
= 12645 9160
refl 12644
law 12687
subst 12686 69 10960 12676 12688
subst 12646 11406 10282 12685 12689
subst 12646 10282 12640 12681 12690
= 1 12645
= 3176 765
= 2133 798
* 335 590
= 12695 127
imp 7834 12696
imp 9463 12697
imp 9563 12698
imp 12694 12699
imp 9537 12700
= 3114 1036
= 4340 1050
imp 12703 89
all 12704
imp 12705 89
+ 1055 765
= 17 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12706 12712
imp 12713 89
imp 12714 89
imp 1045 12715
imp 12716 89
imp 12717 89
imp 258 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
= 4064 446
imp 9038 12727
imp 1112 12728
imp 12726 12729
imp 12702 12730
imp 9671 12731
all 12732
= 3188 1179
imp 8982 1148
imp 3555 12735
imp 4384 12736
imp 12734 12737
imp 9781 12738
all 12739
all 12740
= 798 0
imp 9794 12742
* 59 1047
= 12744 17
imp 12745 89
imp 1146 12746
imp 12747 89
imp 12748 89
imp 9860 12749
imp 12750 89
imp 12751 89
imp 9836 12752
imp 12753 89
imp 12754 89
imp 9802 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 9800 12769
imp 12770 89
imp 12743 12771
imp 12772 89
imp 1146 9409
imp 9407 12774
imp 4582 12775
imp 9383 12776
imp 12773 12777
all 12778
all 12779
all 12780
= 9893 1047
imp 12782 89
all 12783
imp 12784 89
imp 12785 1028
+ 1047 1
= 12787 1076
imp 12788 89
all 12789
imp 12790 89
+ 2551 112
= 12792 2662
= 637 9811
imp 12794 89
all 12795
imp 12796 89
+ 9816 127
= 17 12798
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 12797 12803
imp 12804 89
imp 12805 89
imp 9809 12806
imp 12807 89
imp 12808 89
imp 258 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 1152
imp 12818 89
imp 12819 89
imp 9937 12820
imp 12821 89
imp 12822 89
imp 12793 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12791 12837
imp 12838 89
imp 12786 12839
imp 12840 89
imp 9507 1252
imp 4756 12842
imp 9483 12843
imp 12841 12844
all 12845
all 12846
all 12847
all 12848
+ 4174 1
= 12850 590
imp 12851 89
all 12852
imp 12853 89
imp 12854 1028
= 1030 1038
imp 12856 89
all 12857
imp 12858 89
= 1035 4654
v n23
= 169 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 297
all 12866
all 12867
* 8534 5
s 12869
= 1046 12870
imp 12871 89
all 12872
imp 12873 89
* 1 12870
+ 12875 446
= 17 12876
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12874 12881
imp 12882 89
imp 12883 89
imp 12868 12884
imp 12885 89
imp 12886 89
imp 258 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 1155
imp 12896 89
imp 12897 89
imp 12860 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12859 12912
imp 12913 89
imp 12855 12914
imp 12915 89
= 1177 1076
imp 9617 1253
imp 12917 12918
imp 12916 12919
all 12920
all 12921
all 12922
all 12923
all 12924
spec 1262 765 2726
spec 12925 597 12926
spec 12849 446 12927
spec 12781 127 12928
spec 12741 112 12929
spec 12733 17 12930
spec 12701 5 12931
mp 9437 12932 2726
mp 12693 12933 2726
mp 9463 12934 2726
mp 1348 12935 2726
mp 1495 12936 2726
subst 12692 12644 112 12937 12688
subst 12643 12644 12640 12691 12938
imp 9375 9475
imp 9407 9513
imp 12941 89
imp 12942 89
imp 4582 12943
imp 12944 89
imp 12945 89
imp 9383 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 9381 12960
imp 12961 89
imp 12940 12962
imp 12963 89
imp 9474 9575
imp 9507 9647
imp 12966 89
imp 12967 89
imp 4756 12968
imp 12969 89
imp 12970 89
imp 9483 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 9481 12985
imp 12986 89
imp 12965 12987
imp 12988 89
* 335 597
= 12990 127
imp 7834 12991
imp 9463 12992
imp 9563 12993
imp 12694 12994
imp 12989 12995
imp 9574 9685
imp 9641 9757
imp 12998 89
imp 12999 89
imp 9617 13000
imp 13001 89
imp 13002 89
imp 9583 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 9581 13017
imp 13018 89
imp 12997 13019
imp 13020 89
= 1147 446
imp 9038 13022
imp 1112 13023
imp 12726 13024
imp 12702 13025
imp 13021 13026
all 13027
imp 9684 12742
imp 9751 12749
imp 13030 89
imp 13031 89
imp 9727 13032
imp 13033 89
imp 13034 89
imp 9693 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 9691 13049
imp 13050 89
imp 13029 13051
imp 13052 89
imp 8982 9409
imp 3555 13054
imp 4384 13055
imp 12734 13056
imp 13053 13057
all 13058
all 13059
= 1036 0
imp 9794 13061
* 59 1076
= 13063 17
imp 13064 89
imp 1146 13065
imp 13066 89
imp 13067 89
imp 9860 13068
imp 13069 89
imp 13070 89
imp 9836 13071
imp 13072 89
imp 13073 89
imp 9802 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 9800 13088
imp 13089 89
imp 13062 13090
imp 13091 89
imp 1146 9509
imp 9407 13093
imp 4582 13094
imp 9383 13095
imp 13092 13096
all 13097
all 13098
all 13099
spec 12849 590 12927
spec 13100 127 13101
spec 13060 112 13102
spec 13028 17 13103
spec 12996 5 13104
mp 12964 13105 2726
mp 12693 13106 2726
mp 9463 13107 2726
mp 1348 13108 2726
mp 1495 13109 2726
subst 12642 112 12640 12939 13110
= 1 12641
* 10960 590
spec 12683 590 12684
= 12641 9150
refl 11472
law 13116
subst 13115 69 10960 12676 13117
subst 12642 13113 11399 13114 13118
subst 13112 11472 11399 13119 13117
* 590 10960
* 597 11023
= 13122 1
* 5 9138
* 17 9141
= 13125 70
refl 13124
law 13127
subst 13126 9138 9105 9153 13128
* 10815 17
spec 10993 17 10994
* 10824 17
* 11106 112
= 13133 9215
refl 13132
law 13135
subst 13134 10824 10815 11112 13136
= 1 13133
spec 11255 17 11256
subst 13138 13132 13121 13139 13136
subst 13123 13132 13130 13137 13140
subst 13123 13130 13124 13131 13141
subst 13123 13124 11399 13129 13142
= 12638 9149
* 590 69
refl 13145
law 13146
subst 13144 69 10960 12676 13147
subst 12639 13121 11399 13143 13148
subst 12639 11399 11472 13120 13149
subst 12639 11472 12640 13111 13150
subst 12637 69 193 2726 13151
mp 12624 12636 13152
mp 12621 2726 13153
intro 13154
gen 13155
mp 12587 12620 13156
intro 13157
dne 13158
mp 12584 2726 13159
intro 13160
gen 13161
mp 12582 12583 13162
intro 13163
dne 13164
mp 12580 2726 13165
intro 13166
gen 13167
mp 7836 7837 13168
intro 13169
dne 13170
mp 6676 2726 13171
intro 13172
gen 13173
mp 7836 7837 13174
intro 13175
dne 13176
mp 37 2726 13177
intro 13178
gen 13179
mp 1310 6693 13180
intro 13181
dne 13182
mp 104 2726 13183
intro 13184
spec 7412 1 7413
mp 1305 13186 2726
mp 1427 13187 2726
subst 4917 1 0 13188 5188
subst 2893 0 1 13189 7416
mp 104 2726 13190
intro 13191
mp 6675 13185 13192
intro 13193
dne 13194
intro 13195
intro 13196
gen 13197
gen 13198
gen 13199
gen 13200
mp 1433 12579 13201
intro 13202
mp 1268 2726 2726
intro 13204
intro 13205
mp 1295 2726 13206
intro 13207
dne 13208
mp 1267 13209 2726
intro 13210
intro 13211
gen 13212
gen 13213
gen 13214
mp 1301 13203 13215
intro 13216
mp 1173 2726 2726
intro 13218
intro 13219
mp 1175 2726 13220
intro 13221
dne 13222
mp 1034 13223 12398
= 12644 112
= 12645 127
* 127 112
* 13227 597
= 13228 446
* 11420 765
= 13230 590
* 11199 798
= 13232 1
= 1 597
= 4538 1050
imp 13235 89
all 13236
imp 13237 89
+ 1055 798
= 17 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13238 13244
imp 13245 89
imp 13246 89
imp 1045 13247
imp 13248 89
imp 13249 89
imp 258 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
= 4712 4359
imp 13259 89
all 13260
imp 13261 89
+ 4364 1036
= 17 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13262 13268
imp 13269 89
imp 13270 89
imp 4357 13271
imp 13272 89
imp 13273 89
imp 258 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
= 740 4359
imp 13283 89
all 13284
imp 13285 89
+ 4364 112
= 17 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
imp 13294 89
imp 4357 13295
imp 13296 89
imp 13297 89
imp 258 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
= 597 1
imp 13306 13307
imp 13282 13308
= 740 4557
imp 13310 89
all 13311
imp 13312 89
+ 4562 112
= 17 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13313 13319
imp 13320 89
imp 13321 89
imp 4555 13322
imp 13323 89
imp 13324 89
imp 258 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 104
imp 9507 13334
all 13335
spec 1020 1036 2726
spec 13336 590 13337
spec 13309 17 13338
mp 13258 13339 2726
mp 1075 13340 2726
refl 590
law 13342
subst 13234 590 17 13341 13343
* 10813 798
= 13345 112
= 1 590
= 4340 1087
imp 13348 89
all 13349
imp 13350 89
+ 1092 765
= 17 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13351 13357
imp 13358 89
imp 13359 89
imp 1083 13360
imp 13361 89
imp 13362 89
imp 258 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
= 740 1050
imp 13372 89
all 13373
imp 13374 89
+ 1055 112
= 17 13376
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 13375 13381
imp 13382 89
imp 13383 89
imp 1045 13384
imp 13385 89
imp 13386 89
imp 258 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
= 590 1
imp 13395 13396
imp 13258 13397
imp 13306 104
imp 9407 13399
all 13400
spec 1020 798 2726
spec 13401 446 13402
spec 13398 5 13403
mp 13371 13404 2726
mp 1112 13405 2726
refl 446
law 13407
subst 13347 446 5 13406 13408
* 70 798
= 13410 112
= 1 446
= 1023 1323
imp 13413 89
all 13414
imp 13415 89
+ 1328 597
= 17 13417
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 13416 13422
imp 13423 89
imp 13424 89
imp 1320 13425
imp 13426 89
imp 13427 89
imp 258 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
= 4340 1650
imp 13437 89
all 13438
imp 13439 89
+ 1655 765
= 17 13441
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13440 13446
imp 13447 89
imp 13448 89
imp 1647 13449
imp 13450 89
imp 13451 89
imp 258 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
= 446 1
imp 8926 13461
imp 13460 13462
= 740 1087
imp 13464 89
all 13465
imp 13466 89
+ 1092 112
= 17 13468
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 13467 13473
imp 13474 89
imp 13475 89
imp 1083 13476
imp 13477 89
imp 13478 89
imp 258 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 104
imp 1112 13488
all 13489
spec 1020 597 2726
spec 13490 127 13491
spec 13463 1 13492
mp 13436 13493 2726
imp 589 297
all 13495
all 13496
* 380 5
s 13498
= 637 13499
imp 13500 89
all 13501
imp 13502 89
* 1 13499
+ 13504 127
= 17 13505
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 13503 13510
imp 13511 89
imp 13512 89
imp 13497 13513
imp 13514 89
imp 13515 89
imp 258 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
+ 798 597
= 1035 13525
+ 1 765
= 4896 13527
= 127 765
imp 13528 13529
= 11954 13
= 446 5
imp 13531 13532
all 13533
spec 46 112 2726
spec 13534 597 13535
spec 13530 798 13536
+ 1036 127
= 13538 1
+ 1036 765
= 1 13540
refl 13525
law 13542
subst 13541 13525 1036 2726 13543
subst 13539 1036 13525 13544 2726
mp 13526 13537 13545
subst 13524 112 597 13546 2726
mp 8982 13494 13547
refl 127
law 13549
subst 13412 127 1 13548 13550
subst 13411 1 127 13551 2726
subst 13346 5 446 13409 13552
subst 13233 17 590 13344 13553
intro 13554
mp 1148 2726 2726
intro 13556
intro 13557
mp 1150 2726 13558
intro 13559
dne 13560
mp 1148 13555 13561
intro 13562
intro 12518
intro 13564
mp 1150 2726 13565
intro 13566
dne 13567
mp 1146 13563 13568
intro 13569
mp 1151 2726 2726
intro 13571
intro 13572
mp 1153 2726 13573
intro 13574
dne 13575
mp 1151 13570 13576
intro 13577
mp 1112 2726 2726
intro 13579
intro 13580
mp 1153 2726 13581
intro 13582
dne 13583
mp 1112 13578 13584
intro 13585
mp 1154 2726 2726
intro 13587
intro 13588
mp 1156 2726 13589
intro 13590
dne 13591
mp 1154 13586 13592
intro 13593
mp 1075 2726 2726
intro 13595
intro 13596
mp 1156 2726 13597
intro 13598
dne 13599
mp 1075 13594 13600
intro 13601
mp 1157 2726 2726
intro 13603
intro 13604
mp 1159 2726 13605
intro 13606
dne 13607
mp 1157 13602 13608
intro 13609
mp 1037 2726 2726
intro 13611
intro 13612
mp 1159 2726 13613
intro 13614
dne 13615
mp 1037 13610 13616
intro 13617
mp 1160 13618 2726
mp 13231 2726 13619
intro 13620
gen 13621
mp 1162 2726 13622
intro 13623
dne 13624
mp 13229 2726 13625
intro 13626
gen 13627
mp 1165 2726 13628
intro 13629
dne 13630
mp 13226 2726 13631
intro 13632
gen 13633
mp 1168 2726 13634
intro 13635
dne 13636
mp 13225 2726 13637
intro 13638
gen 13639
mp 1171 13224 13640
intro 13641
dne 13642
intro 13643
intro 13644
intro 13645
intro 13646
intro 13647
gen 13648
gen 13649
gen 13650
gen 13651
gen 13652
gen 13653
gen 13654
mp 1263 13217 13655
intro 13656
= 169 1022
imp 13658 89
all 13659
imp 13660 89
imp 13661 297
all 13662
all 13663
* 1794 5
s 13665
= 637 13666
imp 13667 89
all 13668
imp 13669 89
* 1 13666
+ 13671 127
= 17 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13670 13677
imp 13678 89
imp 13679 89
imp 13664 13680
imp 13681 89
imp 13682 89
imp 258 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
= 740 13666
imp 13692 89
all 13693
imp 13694 89
+ 13671 112
= 17 13696
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 13695 13701
imp 13702 89
imp 13703 89
imp 13664 13704
imp 13705 89
imp 13706 89
imp 258 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 104
imp 13691 13716
all 13717
all 13718
imp 1020 13719
all 13720
imp 917 104
imp 1596 13722
all 13723
all 13724
ind 1020
spec 919 1 2726
mp 917 13727 2726
subst 4917 1 51 13728 5188
spec 919 5 2726
mp 1596 13730 2726
subst 2893 51 1 13729 13731
intro 13732
intro 13733
gen 13734
gen 13735
mp 13725 13726 13736
= 17 385
imp 13738 89
imp 1146 13739
imp 13740 89
imp 13741 89
all 13742
= 169 1222
imp 13744 89
all 13745
imp 13746 89
imp 13747 297
all 13748
all 13749
* 4094 5
s 13751
= 740 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 112
= 17 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
imp 13765 89
imp 13750 13766
imp 13767 89
imp 13768 89
imp 258 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
= 5 646
imp 13778 89
imp 12239 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13777 13784
spec 988 17 2726
spec 13785 5 13786
mp 13691 13787 2726
= 17 646
imp 13789 89
imp 12239 13790
imp 13791 89
imp 13792 89
all 13793
= 637 13752
imp 13795 89
all 13796
imp 13797 89
+ 13757 127
= 17 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 13798 13804
imp 13805 89
imp 13806 89
imp 13750 13807
imp 13808 89
imp 13809 89
imp 258 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
= 169 1187
imp 13819 89
all 13820
imp 13821 89
imp 13822 297
all 13823
all 13824
* 4162 5
s 13826
= 740 13827
imp 13828 89
all 13829
imp 13830 89
* 1 13827
+ 13832 112
= 17 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13831 13838
imp 13839 89
imp 13840 89
imp 13825 13841
imp 13842 89
imp 13843 89
imp 258 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
= 5 7928
imp 13853 89
imp 7834 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13852 13859
spec 988 112 2726
spec 13860 5 13861
mp 13818 13862 2726
= 9090 1
mp 13789 2726 2726
intro 13865
intro 13866
mp 13791 2726 13867
intro 13868
dne 13869
subst 4020 17 646 13870 4894
= 9090 7928
imp 7834 2893
imp 1461 13873
imp 9038 104
imp 1372 13875
all 13876
spec 13877 5 2726
spec 13874 1 13878
= 112 643
imp 13880 89
imp 1495 13881
mp 1495 2726 2726
intro 13883
intro 13884
mp 13882 2726 13885
intro 13886
dne 13887
mp 1495 13879 13888
mp 12239 2726 2726
intro 13890
intro 13891
mp 13791 2726 13892
intro 13893
dne 13894
mp 12239 13889 13895
refl 643
law 13897
subst 13872 5 1 13896 13898
subst 13864 646 17 13871 13899
mp 13880 2726 2726
intro 13901
intro 13902
mp 13882 2726 13903
intro 13904
dne 13905
subst 12643 643 17 13900 13906
mp 6676 2726 13907
intro 13908
gen 13909
mp 13794 13863 13910
intro 13911
dne 13912
mp 37 2726 13913
intro 13914
gen 13915
mp 13743 13788 13916
intro 13917
dne 13918
intro 13919
intro 13920
gen 13921
gen 13922
intro 13923
gen 13924
mp 13721 13737 13925
mp 1021 13657 13926
intro 13927
imp 944 326
all 13929
imp 991 13930
all 13931
imp 917 326
all 13933
ind 991
spec 317 0 2726
subst 326 51 1 13729 13936
intro 13937
gen 13938
mp 13934 13935 13939
= 5 385
imp 13941 89
imp 1146 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13715 13947
spec 988 5 2726
spec 13948 1 13949
mp 944 13950 2726
subst 7086 5 979 2726 7342
= 313 380
imp 13953 89
all 13954
imp 13955 89
= 313 636
imp 13957 89
all 13958
imp 13959 89
= 313 643
imp 13961 89
all 13962
imp 13963 89
imp 326 13964
imp 13960 13965
spec 333 168 2726
spec 13966 1 13967
spec 317 17 2726
mp 13956 13968 13969
imp 1146 326
spec 13971 1 2726
mp 978 13972 2726
mp 326 13970 13973
subst 326 979 5 13952 13974
intro 13975
mp 980 2726 2726
intro 13977
intro 13978
mp 982 2726 13979
intro 13980
dne 13981
mp 980 13976 13982
intro 13983
mp 978 2726 2726
intro 13985
intro 13986
mp 982 2726 13987
intro 13988
dne 13989
mp 978 13984 13990
intro 13991
mp 983 13992 2726
mp 322 2726 13993
intro 13994
gen 13995
mp 985 13951 13996
intro 13997
dne 13998
intro 13999
gen 14000
intro 14001
gen 14002
mp 13932 13940 14003
mp 992 13928 14004
intro 14005
imp 13743 89
= 112 646
imp 14008 89
imp 12239 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
s 9090
= 7 14015
imp 14016 89
all 14017
imp 14018 89
* 1 14015
+ 14020 5
= 112 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14019 14026
imp 14027 89
imp 14028 89
all 14029
= 446 270
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 268 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
all 14040
spec 417 5 2726
spec 14041 1 14042
spec 415 112 14043
= 127 7928
imp 14045 89
imp 7834 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
spec 14049 1 2726
= 127 251
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
imp 249 14057
imp 14058 89
= 590 270
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 268 14064
imp 14065 89
= 590 289
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 287 14071
imp 14072 89
imp 14066 14073
imp 1116 14074
all 14075
all 14076
= 169 1121
imp 14078 89
all 14079
imp 14080 89
+ 1126 17
= 127 14082
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 14081 14087
imp 14088 89
imp 14089 89
imp 14077 14090
imp 14091 89
imp 14092 89
imp 14059 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
spec 12237 17 2726
s 9117
= 243 14100
imp 14101 89
all 14102
imp 14103 89
* 1 14100
+ 14105 51
= 112 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
* 281 127
s 14114
= 280 14115
imp 14116 89
all 14117
imp 14118 89
* 1 14115
+ 14120 278
= 446 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 14119 14126
imp 14127 89
imp 822 14128
imp 948 14129
all 14130
all 14131
imp 14132 14029
imp 14133 89
imp 14134 89
imp 14113 14135
imp 14136 89
spec 14096 5 2726
mp 14113 2726 2726
= 7 462
imp 14140 89
all 14141
imp 14142 89
* 1 462
+ 14144 5
= 590 14145
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 14143 14150
imp 14151 89
+ 13499 1
* 5907 446
s 14154
= 14153 14155
imp 14156 89
all 14157
imp 14158 89
* 1 14155
+ 14160 13498
= 590 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14159 14166
imp 14167 89
imp 14152 14168
imp 5863 14169
* 281 590
s 14171
= 280 14172
imp 14173 89
all 14174
imp 14175 89
* 1 14172
+ 14177 278
= 597 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14176 14183
imp 14184 89
imp 606 14185
imp 13822 14186
all 14187
spec 14188 5 2726
spec 14170 1 14189
= 3490 1022
imp 14191 89
all 14192
imp 14193 89
= 8856 5
imp 14195 89
all 14196
imp 14197 89
imp 14198 12558
imp 5832 14199
spec 12563 590 12564
spec 14200 848 14201
mp 948 14202 2726
spec 102 590 2726
mp 14194 14203 14204
mp 13661 14190 14205
mp 822 14206 2726
intro 14207
intro 14208
gen 14209
gen 14210
mp 14132 2726 14211
mp 14028 14212 2726
intro 14213
mp 14134 14139 14214
intro 14215
mp 14137 14138 14216
intro 14217
mp 14098 14099 14218
intro 14219
mp 12239 2726 14220
+ 953 1
* 1794 17
s 14223
= 14222 14224
imp 14225 89
all 14226
imp 14227 89
* 1 14224
+ 14229 952
= 112 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14228 14235
imp 14236 89
= 637 14224
imp 14238 89
all 14239
imp 14240 89
+ 14229 127
= 112 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
* 4094 112
s 14250
= 1046 14251
imp 14252 89
all 14253
imp 14254 89
* 1 14251
+ 14256 446
= 127 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14255 14262
imp 14263 89
= 7 14251
imp 14265 89
all 14266
imp 14267 89
+ 14256 5
= 127 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 14268 14274
imp 14275 89
imp 14276 12643
imp 14264 14277
* 4162 127
s 14279
= 169 14280
imp 14281 89
all 14282
imp 14283 89
* 1 14280
+ 14285 17
= 446 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14284 14291
imp 14292 89
= 7 14280
imp 14294 89
all 14295
imp 14296 89
+ 14285 5
= 446 14298
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 14297 14303
imp 14304 89
imp 14305 104
imp 14293 14306
all 14307
= 169 462
imp 14309 89
all 14310
imp 14311 89
+ 14144 17
= 590 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 14312 14318
imp 14319 89
imp 14152 104
imp 14320 14321
all 14322
all 14323
= 597 540
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
imp 538 14329
imp 14330 89
= 597 692
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 691 14336
imp 14337 89
imp 14338 104
imp 14331 14339
all 14340
all 14341
all 14342
spec 705 17 2726
spec 14343 5 14344
spec 14324 636 14345
spec 14308 112 14346
spec 14278 646 14347
mp 14249 14348 2726
= 1046 638
imp 14350 89
all 14351
imp 14352 89
= 2481 848
imp 14354 89
all 14355
imp 14356 89
s 9093
= 7 14358
imp 14359 89
all 14360
imp 14361 89
* 1 14358
+ 14363 5
= 127 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14362 14369
imp 14370 89
+ 1121 1
= 14372 14251
imp 14373 89
all 14374
imp 14375 89
+ 14256 1120
= 127 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14376 14382
imp 14383 89
imp 14371 14384
imp 14357 14385
imp 13661 14129
all 14387
spec 14388 127 2726
spec 14386 1 14389
spec 92 636 2726
mp 14353 14390 14391
mp 14028 14392 2726
mp 14237 14349 14393
mp 14008 14221 14394
intro 14395
mp 14011 14052 14396
intro 14397
mp 14051 2726 14398
intro 14399
gen 14400
mp 14030 14044 14401
intro 14402
dne 14403
intro 14404
mp 932 2726 2726
intro 14406
intro 14407
mp 934 2726 14408
intro 14409
dne 14410
mp 932 14405 14411
intro 14412
mp 855 2726 2726
intro 14414
intro 14415
mp 934 2726 14416
intro 14417
dne 14418
mp 855 14413 14419
intro 14420
mp 935 2726 2726
intro 14422
intro 14423
mp 937 2726 14424
intro 14425
dne 14426
mp 935 14421 14427
intro 14428
mp 258 2726 2726
intro 14430
intro 14431
mp 937 2726 14432
intro 14433
dne 14434
mp 258 14429 14435
intro 14436
mp 938 14437 2726
mp 14014 2726 14438
intro 14439
gen 14440
mp 940 2726 14441
intro 14442
dne 14443
mp 14007 2726 14444
intro 14445
gen 14446
mp 943 2726 14447
intro 14448
dne 14449
intro 14450
gen 14451
gen 14452
mp 989 14006 14453
intro 14454
= 5 51
= 17 51
= 637 14100
imp 14458 89
all 14459
imp 14460 89
+ 14105 127
= 112 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14461 14467
imp 14468 89
= 7 14100
imp 14470 89
all 14471
imp 14472 89
+ 14105 5
= 112 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14473 14479
imp 14480 89
imp 14481 5469
imp 14469 14482
s 9120
= 169 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 17
= 127 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
= 7 14484
imp 14498 89
all 14499
imp 14500 89
+ 14489 5
= 127 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14501 14507
imp 14508 89
imp 14509 104
imp 14497 14510
all 14511
= 590 540
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 538 14517
imp 14518 89
= 590 692
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 691 14524
imp 14525 89
imp 14526 104
imp 14519 14527
all 14528
all 14529
all 14530
spec 705 5 2726
spec 14531 1 14532
spec 703 0 14533
spec 14512 17 14534
spec 14483 51 14535
mp 905 14536 2726
mp 258 14537 2726
intro 14538
mp 905 2726 2726
intro 14540
intro 14541
mp 907 2726 14542
intro 14543
dne 14544
mp 905 14539 14545
intro 14546
mp 300 2726 2726
intro 14548
intro 14549
mp 907 2726 14550
intro 14551
dne 14552
mp 300 14547 14553
intro 14554
mp 908 2726 2726
intro 14556
intro 14557
mp 910 2726 14558
intro 14559
dne 14560
mp 908 14555 14561
intro 14562
mp 910 2726 14432
intro 14564
dne 14565
mp 258 14563 14566
intro 14567
mp 911 14568 2726
mp 14457 2726 14569
intro 14570
gen 14571
mp 913 2726 14572
intro 14573
dne 14574
mp 14456 2726 14575
intro 14576
gen 14577
mp 916 2726 14578
intro 14579
dne 14580
intro 14581
gen 14582
mp 920 14455 14583
intro 14584
imp 944 89
all 14586
imp 14587 89
imp 892 14588
all 14589
imp 917 89
all 14591
imp 14592 89
ind 892
spec 14591 51 2726
mp 312 14595 2726
intro 14596
mp 14593 14594 14597
imp 13715 89
all 14599
imp 14600 89
spec 14599 58 2726
* 638 112
s 14603
+ 14604 1
= 14605 13666
imp 14606 89
all 14607
imp 14608 89
+ 13671 14603
= 17 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14609 14615
imp 14616 89
imp 14617 89
imp 13664 14618
imp 14619 89
imp 14620 89
imp 258 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 978 14629
spec 888 5 2726
spec 14630 1 14631
mp 847 14632 2726
mp 886 14602 14633
intro 14634
mp 14601 2726 14635
intro 14636
gen 14637
mp 891 2726 14638
intro 14639
dne 14640
intro 14641
gen 14642
mp 14590 14598 14643
mp 893 14585 14644
intro 14645
* 638 127
s 14647
+ 14648 1
= 14649 13666
imp 14650 89
all 14651
imp 14652 89
+ 13671 14647
= 17 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14653 14659
imp 14660 89
imp 14661 89
imp 13664 14662
imp 14663 89
imp 14664 89
imp 258 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
* 848 446
s 14674
+ 14675 1
= 14676 13752
imp 14677 89
all 14678
imp 14679 89
+ 13757 14674
= 17 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14680 14686
imp 14687 89
imp 14688 89
imp 13750 14689
imp 14690 89
imp 14691 89
imp 258 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
= 7 459
imp 14701 89
all 14702
imp 14703 89
* 1 459
+ 14705 5
= 590 14706
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 14704 14711
imp 14712 89
imp 14713 277
imp 13747 14714
all 14715
all 14716
imp 14717 89
imp 14688 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 606 277
imp 13822 14726
all 14727
all 14728
imp 14729 89
imp 13840 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
* 380 17
= 798 767
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 764 14744
imp 14745 89
imp 14746 277
imp 758 14747
all 14748
all 14749
imp 14750 89
imp 754 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
all 14759
all 14760
spec 790 5 2726
spec 14761 1 14762
spec 788 380 14763
spec 14738 14739 14764
* 1022 590
s 14766
+ 14767 1
= 14768 13827
imp 14769 89
all 14770
imp 14771 89
+ 13832 14766
= 17 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 14772 14778
imp 14779 89
imp 14780 89
imp 13825 14781
imp 14782 89
imp 14783 89
imp 258 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
* 1222 597
s 14793
+ 14794 1
= 14795 4038
imp 14796 89
all 14797
imp 14798 89
+ 4043 14793
= 17 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14799 14805
imp 14806 89
imp 14807 89
imp 4035 14808
imp 14809 89
imp 14810 89
imp 258 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
= 112 251
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
imp 249 14824
imp 14825 89
= 446 289
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 287 14831
imp 14832 89
imp 14037 14833
imp 13822 14834
all 14835
all 14836
= 112 14773
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14772 14842
imp 14843 89
imp 14844 89
imp 14837 14845
imp 14846 89
imp 14847 89
imp 14826 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
spec 14817 5 2726
spec 14851 1 2726
= 243 14484
imp 14856 89
all 14857
imp 14858 89
+ 14489 51
= 127 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14859 14865
imp 14866 89
= 313 848
imp 14868 89
all 14869
imp 14870 89
= 313 1022
imp 14872 89
all 14873
imp 14874 89
* 51 127
s 14876
= 7 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 5
= 446 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
imp 14890 14481
imp 14875 14891
spec 14716 0 2726
spec 14892 51 14893
spec 317 446 2726
mp 14871 14894 14895
mp 14867 14896 2726
mp 258 2726 14897
= 5 597
imp 14899 89
* 281 446
s 14901
= 280 14902
imp 14903 89
all 14904
imp 14905 89
* 1 14902
+ 14907 278
= 590 14908
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
imp 14906 14913
imp 14914 89
= 6572 1222
imp 14916 89
all 14917
imp 14918 89
= 5908 1187
imp 14920 89
all 14921
imp 14922 89
* 5907 590
s 14924
= 7 14925
imp 14926 89
all 14927
imp 14928 89
* 1 14925
+ 14930 5
= 597 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14929 14936
imp 14937 89
* 5907 127
s 14939
= 7 14940
imp 14941 89
all 14942
imp 14943 89
* 1 14940
+ 14945 5
= 446 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14944 14951
imp 14952 89
imp 14938 14953
imp 14923 14954
imp 774 14713
imp 4032 14956
all 14957
spec 14958 6 2726
spec 14955 58 14959
= 5908 6
imp 14961 89
all 14962
imp 14963 89
imp 12558 14964
spec 175 6 2726
spec 14965 597 14966
mp 1116 14967 2726
mp 14919 14960 14968
= 740 798
imp 14970 89
all 14971
imp 14972 89
* 380 590
s 14974
= 7 14975
imp 14976 89
all 14977
imp 14978 89
* 1 14975
+ 14980 5
= 597 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 14979 14986
imp 14987 89
= 14153 14925
imp 14989 89
all 14990
imp 14991 89
+ 14930 13498
= 597 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14992 14998
imp 14999 89
imp 14988 15000
imp 14973 15001
* 281 597
s 15003
= 280 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 278
= 765 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
imp 774 15017
imp 1218 15018
all 15019
spec 15020 5 2726
spec 15002 1 15021
mp 1116 15022 2726
all 14958
imp 1917 808
all 15025
all 15026
= 740 1187
imp 15028 89
all 15029
imp 15030 89
imp 699 14988
imp 15031 15032
imp 15027 15033
* 168 798
s 15035
= 7 15036
imp 15037 89
all 15038
imp 15039 89
* 1 15036
+ 15041 5
= 1036 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15040 15047
imp 15048 89
imp 15049 774
imp 1738 15050
all 15051
all 15052
imp 14713 774
imp 4032 15054
imp 15053 15055
all 15056
* 168 1036
s 15058
= 7 15059
imp 15060 89
all 15061
imp 15062 89
* 1 15059
+ 15064 5
= 1179 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15063 15070
imp 15071 89
imp 15072 807
imp 589 15073
all 15074
all 15075
imp 606 807
imp 815 15077
imp 15076 15078
all 15079
all 15080
* 168 1179
s 15082
= 7 15083
imp 15084 89
all 15085
imp 15086 89
* 1 15083
+ 15088 5
= 1084 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15087 15094
imp 15095 89
= 1036 599
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 596 15101
imp 15102 89
imp 15096 15103
imp 589 15104
all 15105
all 15106
= 765 718
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 716 15112
imp 15113 89
imp 15114 15049
imp 815 15115
imp 15107 15116
all 15117
all 15118
all 15119
* 168 1084
s 15121
= 7 15122
imp 15123 89
all 15124
imp 15125 89
* 1 15122
+ 15127 5
= 1047 15128
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
imp 15126 15133
imp 15134 89
imp 15135 606
imp 589 15136
all 15137
all 15138
imp 822 15072
imp 815 15140
imp 15139 15141
all 15142
all 15143
all 15144
all 15145
= 1076 800
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 797 15151
imp 15152 89
imp 15153 606
imp 589 15154
all 15155
all 15156
= 1084 599
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 596 15162
imp 15163 89
imp 822 15164
imp 815 15165
imp 15157 15166
all 15167
all 15168
all 15169
all 15170
all 15171
spec 831 446 2726
spec 15172 127 15173
spec 15146 112 15174
spec 15120 17 15175
spec 15081 1022 15176
spec 15057 5 15177
spec 15034 1 15178
mp 15024 15179 2726
mp 13747 15180 2726
mp 277 15181 2726
mp 14713 15023 15182
mp 14915 14969 15183
intro 15184
= 25 765
imp 15186 89
all 15187
imp 15188 89
imp 2893 89
imp 15190 12558
imp 121 15191
spec 210 5 2726
spec 15192 597 15193
= 740 6
imp 15195 89
all 15196
imp 15197 89
imp 15198 121
spec 349 5 2726
spec 15199 597 15200
mp 13747 15201 2726
mp 15189 15194 15202
mp 14900 15203 2726
mp 1116 15185 15204
mp 296 2726 15205
intro 15206
* 6 17
s 15208
+ 15209 1
s 6
* 15211 127
s 15212
= 15210 15213
imp 15214 89
all 15215
imp 15216 89
* 1 15213
+ 15218 15208
= 446 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15217 15224
imp 15225 89
subst 7086 5 597 2726 7342
+ 1189 1
* 1921 127
s 15229
= 15228 15230
imp 15231 89
all 15232
imp 15233 89
* 1 15230
+ 15235 1188
= 446 15236
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 15234 15241
imp 15242 89
= 7 7934
imp 15244 89
all 15245
imp 15246 89
* 1 7934
+ 15248 5
= 127 15249
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 15247 15254
imp 15255 89
= 1023 7934
imp 15257 89
all 15258
imp 15259 89
+ 15248 597
= 127 15261
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 15260 15266
imp 15267 89
= 4340 7961
imp 15269 89
all 15270
imp 15271 89
* 1 7961
+ 15273 765
= 446 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 15272 15279
imp 15280 89
= 7 7961
imp 15282 89
all 15283
imp 15284 89
+ 15273 5
= 446 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15285 15291
imp 15292 89
imp 15293 13307
imp 15281 15294
= 169 7988
imp 15296 89
all 15297
imp 15298 89
* 1 7988
+ 15300 17
= 590 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 15299 15306
imp 15307 89
= 7 7988
imp 15309 89
all 15310
imp 15311 89
+ 15300 5
= 590 15313
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 15312 15318
imp 15319 89
imp 15320 104
imp 15308 15321
all 15322
= 169 14975
imp 15324 89
all 15325
imp 15326 89
+ 14980 17
= 597 15328
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 15327 15333
imp 15334 89
imp 14988 104
imp 15335 15336
all 15337
all 15338
= 765 540
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 538 15344
imp 15345 89
= 765 692
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 691 15351
imp 15352 89
imp 15353 104
imp 15346 15354
all 15355
all 15356
all 15357
spec 705 112 2726
spec 15358 17 15359
spec 15339 597 15360
spec 15323 590 15361
spec 15295 1 15362
* 1222 446
s 15364
= 1023 15365
imp 15366 89
all 15367
imp 15368 89
* 1 15365
+ 15370 597
= 590 15371
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 15369 15376
imp 15377 89
= 4340 1222
imp 15379 89
all 15380
imp 15381 89
= 4538 1187
imp 15383 89
all 15384
imp 15385 89
* 1187 590
s 15387
= 7 15388
imp 15389 89
all 15390
imp 15391 89
* 1 15388
+ 15393 5
= 597 15394
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 15392 15399
imp 15400 89
imp 15401 15293
imp 15386 15402
spec 14958 597 2726
spec 15403 590 15404
spec 92 1022 2726
mp 15382 15405 15406
mp 15378 15407 2726
mp 15268 15363 15408
= 169 503
imp 15410 89
all 15411
imp 15412 89
* 1 503
+ 15414 17
= 446 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15413 15420
imp 15421 89
subst 15422 5 597 2726 2726
mp 15256 15409 15423
subst 15243 590 1 15424 2726
subst 15226 597 5 15227 15425
mp 296 2726 15426
intro 15427
mp 14900 15207 15428
intro 15429
dne 15430
intro 15431
intro 15432
gen 15433
gen 15434
mp 13750 2726 15435
mp 14688 15436 2726
intro 15437
mp 14691 14898 15438
intro 15439
mp 14694 14855 15440
intro 15441
mp 14853 14854 15442
intro 15443
intro 15444
mp 14717 2726 2726
intro 15446
intro 15447
mp 14719 2726 15448
intro 15449
dne 15450
mp 14717 15445 15451
intro 15452
mp 14688 2726 2726
intro 15454
intro 15455
mp 14719 2726 15456
intro 15457
dne 15458
mp 14688 15453 15459
intro 15460
mp 14720 15461 2726
mp 14819 2726 15462
intro 15463
gen 15464
mp 14722 2726 15465
intro 15466
dne 15467
mp 14792 2726 15468
intro 15469
gen 15470
mp 14725 14765 15471
intro 15472
dne 15473
intro 15474
mp 754 2726 2726
intro 15476
intro 15477
mp 837 2726 15478
intro 15479
dne 15480
mp 754 15475 15481
intro 15482
mp 835 2726 2726
intro 15484
intro 15485
mp 837 2726 15486
intro 15487
dne 15488
mp 835 15483 15489
intro 15490
mp 838 2726 2726
intro 15492
intro 15493
mp 840 2726 15494
intro 15495
dne 15496
mp 838 15491 15497
intro 15498
mp 840 2726 14432
intro 15500
dne 15501
mp 258 15499 15502
intro 15503
mp 841 15504 2726
mp 14700 2726 15505
intro 15506
gen 15507
mp 843 2726 15508
intro 15509
dne 15510
mp 14673 2726 15511
intro 15512
gen 15513
mp 846 2726 15514
intro 15515
dne 15516
intro 15517
gen 15518
gen 15519
mp 889 14646 15520
intro 15521
* 380 597
s 15523
= 7 15524
imp 15525 89
all 15526
imp 15527 89
* 1 15524
+ 15529 5
= 765 15530
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
imp 15528 15535
imp 15536 89
imp 15537 89
all 15538
imp 807 89
all 15540
imp 15541 89
= 1036 270
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 268 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
all 15552
spec 417 590 2726
spec 15553 446 15554
spec 15542 5 15555
= 169 15524
imp 15557 89
all 15558
imp 15559 89
+ 15529 17
= 765 15561
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
imp 15560 15566
imp 15567 89
* 636 765
s 15569
= 7 15570
imp 15571 89
all 15572
imp 15573 89
* 1 15570
+ 15575 5
= 798 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15574 15581
imp 15582 89
* 636 590
s 15584
= 169 15585
imp 15586 89
all 15587
imp 15588 89
* 1 15585
+ 15590 17
= 597 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15589 15596
imp 15597 89
= 7 15585
imp 15599 89
all 15600
imp 15601 89
+ 15590 5
= 597 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15602 15608
imp 15609 89
imp 15610 104
imp 15598 15611
* 638 597
s 15613
= 169 15614
imp 15615 89
all 15616
imp 15617 89
* 1 15614
+ 15619 17
= 765 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15618 15625
imp 15626 89
= 7 15614
imp 15628 89
all 15629
imp 15630 89
+ 15619 5
= 765 15632
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15631 15637
imp 15638 89
imp 15639 104
imp 15627 15640
all 15641
* 380 765
s 15643
= 169 15644
imp 15645 89
all 15646
imp 15647 89
* 1 15644
+ 15649 17
= 798 15650
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 15648 15655
imp 15656 89
= 7 15644
imp 15658 89
all 15659
imp 15660 89
+ 15649 5
= 798 15662
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 15661 15667
imp 15668 89
imp 15669 104
imp 15657 15670
all 15671
all 15672
= 1036 540
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 538 15678
imp 15679 89
= 1036 692
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 691 15685
imp 15686 89
imp 15687 104
imp 15680 15688
all 15689
all 15690
all 15691
spec 705 446 2726
spec 15692 127 15693
spec 15673 17 15694
spec 15642 1 15695
spec 15612 5 15696
imp 15583 15610
imp 1732 15698
imp 758 15050
all 15700
spec 15701 17 2726
spec 15699 1 15702
mp 1911 15703 2726
mp 15537 15704 2726
mp 14152 15697 15705
mp 14320 15706 2726
subst 15583 1 5 15707 2726
mp 15568 2726 15708
intro 15709
gen 15710
mp 15539 15556 15711
intro 15712
dne 15713
intro 15714
intro 15715
intro 15716
gen 15717
gen 15718
gen 15719
gen 15720
gen 15721
gen 15722
gen 15723
mp 832 15522 15724
intro 15725
imp 445 365
imp 326 15727
all 15728
+ 2121 1
= 15730 5
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15729 15735
imp 15736 89
imp 15737 89
imp 326 15738
imp 15739 89
imp 15740 89
all 15741
+ 1312 1
= 15743 5
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 368 15748
imp 15749 89
imp 15750 89
imp 326 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
spec 378 113 2726
spec 15756 5 15757
imp 807 277
imp 948 15759
all 15760
all 15761
imp 15762 89
imp 1004 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 774 725
imp 758 15772
all 15773
all 15774
imp 15775 89
all 15776
imp 5368 365
imp 326 15778
all 15779
imp 807 725
imp 948 15781
all 15782
all 15783
imp 15784 89
all 15785
imp 15786 89
imp 3274 15787
imp 15780 15788
imp 326 15789
imp 15049 725
imp 589 15791
all 15792
all 15793
imp 15794 89
all 15795
imp 15796 89
imp 12374 15797
imp 368 15798
imp 326 15799
all 15800
= 1179 599
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 596 15806
imp 15807 89
imp 15808 725
imp 589 15809
all 15810
all 15811
imp 15812 89
all 15813
imp 15814 89
imp 14198 15815
imp 368 15816
imp 326 15817
all 15818
all 15819
spec 738 127 2726
spec 15820 112 15821
spec 15801 17 15822
spec 15790 1 15823
mp 326 15824 2726
mp 15729 15825 2726
= 2355 2121
imp 15827 89
all 15828
imp 15829 89
= 1030 1312
imp 15831 89
all 15832
imp 15833 89
imp 15747 3274
imp 15834 15835
= 3490 17
imp 15837 89
all 15838
imp 15839 89
imp 108 12374
imp 15840 15841
all 15842
spec 125 127 2726
spec 15843 3250 15844
spec 15836 1 15845
= 3250 3250
spec 15828 5 2726
refl 3250
law 15849
mp 15847 15848 15850
intro 15851
mp 15830 15846 15852
mp 15734 15853 2726
mp 3264 15826 15854
imp 15049 277
imp 1116 15856
all 15857
all 15858
imp 15859 89
imp 7552 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
= 637 14604
imp 15869 89
all 15870
imp 15871 89
* 1 14604
+ 15873 127
= 5 15874
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 15872 15879
imp 15880 89
= 127 14706
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 14704 15886
imp 15887 89
= 112 14706
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 14704 15893
imp 15894 89
imp 15888 15895
imp 948 15896
all 15897
all 15898
imp 15899 89
imp 15881 15900
imp 15901 89
imp 15902 89
all 15903
imp 5368 494
imp 326 15905
all 15906
= 8 590
imp 15908 89
all 15909
imp 15910 89
imp 15911 575
imp 326 15912
all 15913
* 848 127
s 15915
= 169 15916
imp 15917 89
all 15918
imp 15919 89
* 1 15916
+ 15921 17
= 5 15922
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 15920 15927
imp 15928 89
= 446 599
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 596 15934
imp 15935 89
imp 15936 613
imp 1116 15937
all 15938
all 15939
imp 15940 89
imp 15929 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 361 15946
imp 15914 15947
imp 571 15948
imp 361 450
imp 326 15950
all 15951
= 5 14313
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 14312 15957
imp 15958 89
= 590 767
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
imp 764 15964
imp 15965 89
= 112 767
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
imp 764 15971
imp 15972 89
imp 15966 15973
imp 589 15974
all 15975
all 15976
imp 15977 89
imp 15959 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 445 15983
imp 15952 15984
imp 441 15985
all 15986
spec 629 1 2726
spec 628 5 15988
spec 15987 112 15989
spec 15949 17 15990
mp 322 15991 2726
mp 15907 15992 2726
= 15743 17
imp 15994 89
all 15995
imp 15996 89
= 113 1312
imp 15998 89
all 15999
imp 16000 89
= 128 3176
imp 16002 89
all 16003
imp 16004 89
+ 3176 1
= 16006 5
imp 16007 89
all 16008
imp 16009 89
imp 16010 710
imp 16005 16011
all 3266
spec 125 17 2726
spec 16013 2121 16014
spec 16012 5 16015
= 3832 2121
spec 15999 446 2726
spec 3927 446 3928
mp 16017 16018 16019
intro 16020
mp 16001 16016 16021
mp 15997 16022 2726
mp 117 15993 16023
= 2481 1470
imp 16025 89
all 16026
imp 16027 89
+ 1475 590
= 17 16029
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 16028 16034
imp 16035 89
imp 15072 277
imp 1465 16037
all 16038
all 16039
imp 16040 89
imp 16036 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
spec 16047 1 2726
imp 807 15895
imp 948 16051
all 16052
all 16053
imp 16054 89
imp 15881 16055
imp 16056 89
spec 15863 17 2726
mp 15881 2726 2726
= 446 14981
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 14979 16064
imp 16065 89
= 127 14981
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 14979 16071
imp 16072 89
imp 16066 16073
imp 5832 16074
= 446 767
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
imp 764 16080
imp 16081 89
imp 15966 16082
imp 1465 16083
all 16084
spec 16085 5 2726
spec 16075 1 16086
mp 948 16087 2726
* 380 798
s 16089
= 7 16090
imp 16091 89
all 16092
imp 16093 89
* 1 16090
+ 16095 5
= 1036 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16094 16101
imp 16102 89
imp 16103 16066
imp 5832 16104
imp 15072 15966
imp 1465 16106
all 16107
spec 16108 5 2726
spec 16105 1 16109
mp 948 16110 2726
mp 807 16111 2726
mp 15888 16088 16112
intro 16113
intro 16114
gen 16115
gen 16116
mp 16054 16059 16117
intro 16118
mp 16057 16058 16119
intro 16120
mp 15865 16050 16121
intro 16122
intro 16123
mp 15899 2726 2726
intro 16125
intro 16126
mp 15901 2726 16127
intro 16128
dne 16129
mp 15899 16124 16130
intro 16131
intro 16059
intro 16133
mp 15901 2726 16134
intro 16135
dne 16136
mp 15881 16132 16137
intro 16138
mp 15902 16139 2726
mp 16049 2726 16140
intro 16141
gen 16142
mp 15904 16024 16143
intro 16144
dne 16145
mp 15868 2726 16146
intro 16147
gen 16148
mp 15777 15855 16149
intro 16150
dne 16151
intro 16152
mp 15734 2726 2726
intro 16154
intro 16155
mp 15736 2726 16156
intro 16157
dne 16158
mp 15734 16153 16159
intro 16160
mp 15729 2726 2726
intro 16162
intro 16163
mp 15736 2726 16164
intro 16165
dne 16166
mp 15729 16161 16167
intro 16168
mp 15737 2726 2726
intro 16170
intro 16171
mp 15739 2726 16172
intro 16173
dne 16174
mp 15737 16169 16175
intro 16176
mp 326 2726 2726
intro 16178
intro 16179
mp 15739 2726 16180
intro 16181
dne 16182
mp 326 16177 16183
intro 16184
mp 15740 16185 2726
mp 15771 2726 16186
intro 16187
gen 16188
mp 15742 15758 16189
intro 16190
dne 16191
gen 16192
gen 16193
gen 16194
gen 16195
mp 791 15726 16196
intro 16197
= 169 127
imp 16199 89
all 16200
imp 16201 89
imp 774 15895
imp 16202 16203
all 16204
all 16205
imp 16206 89
all 16207
imp 16208 89
imp 361 16209
all 16210
spec 16210 5 2726
spec 92 5 2726
mp 7503 16212 16213
intro 16214
= 169 636
imp 16216 89
all 16217
imp 16218 89
imp 16219 16203
all 16220
all 16221
imp 16222 89
all 16223
imp 16224 89
imp 501 16225
imp 16210 16226
all 16227
imp 262 726
all 16229
all 16230
imp 16231 89
all 16232
imp 16233 89
imp 12141 16234
ind 16210
= 0 270
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 268 16241
imp 16242 89
imp 14713 16243
imp 262 16244
all 16245
all 16246
spec 16232 0 2726
imp 97 12558
imp 12174 16249
spec 12563 0 12564
spec 16250 5 16251
mp 262 16252 2726
spec 97 5 2726
mp 12141 16253 16254
mp 7498 12554 16255
intro 16256
dne 16257
intro 16258
intro 16259
gen 16260
gen 16261
mp 16247 16248 16262
intro 16263
intro 16264
mp 16235 16236 16265
mp 361 2726 2726
= 169 638
imp 16268 89
all 16269
imp 16270 89
imp 807 613
imp 16271 16272
all 16273
all 16274
imp 16275 89
all 16276
imp 16277 89
imp 14988 89
all 16279
imp 774 89
all 16281
imp 16282 89
= 798 270
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 268 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
all 16293
spec 417 446 2726
spec 16294 127 16295
spec 16283 5 16296
imp 15049 15973
imp 852 16298
all 16299
all 16300
imp 16301 89
all 16302
imp 16303 89
* 636 446
s 16305
= 169 16306
imp 16307 89
all 16308
imp 16309 89
* 1 16306
+ 16311 17
= 5 16312
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 16310 16317
imp 16318 89
imp 16082 15973
imp 758 16320
all 16321
all 16322
imp 16323 89
imp 16319 16324
imp 16325 89
imp 16326 89
all 16327
= 313 446
imp 16329 89
all 16330
imp 16331 89
= 59 590
imp 16333 89
all 16334
imp 16335 89
imp 5368 16336
imp 326 16337
all 16338
* 638 590
s 16340
= 169 16341
imp 16342 89
all 16343
imp 16344 89
* 1 16341
+ 16346 17
= 5 16347
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 16345 16352
imp 16353 89
= 590 800
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 797 16359
imp 16360 89
= 112 800
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
imp 797 16366
imp 16367 89
imp 16361 16368
imp 948 16369
all 16370
all 16371
imp 16372 89
imp 16354 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 5368 16378
imp 16339 16379
imp 16332 16380
= 313 590
imp 16382 89
all 16383
imp 16384 89
= 59 597
imp 16386 89
all 16387
imp 16388 89
imp 361 16389
imp 326 16390
all 16391
= 5 15561
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 15560 16397
imp 16398 89
= 597 15042
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 15040 16404
imp 16405 89
= 112 15042
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
imp 15040 16411
imp 16412 89
imp 16406 16413
imp 589 16414
all 16415
all 16416
imp 16417 89
imp 16399 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 15911 16423
imp 16392 16424
imp 16385 16425
all 16426
= 765 599
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
imp 596 16432
imp 16433 89
imp 16434 613
imp 589 16435
all 16436
all 16437
imp 16438 89
imp 585 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 361 16444
imp 578 16445
imp 571 16446
all 16447
all 16448
spec 629 5 2726
spec 16449 112 16450
spec 16427 17 16451
spec 16381 1 16452
mp 441 16453 2726
imp 4865 16336
imp 326 16455
spec 16456 1 2726
mp 326 16457 2726
imp 3264 108
imp 6155 16459
spec 125 1 2726
spec 124 112 16461
spec 16460 446 16462
mp 445 16463 2726
mp 2490 16464 2726
mp 15911 16458 16465
intro 16466
intro 16467
gen 16468
mp 453 16454 16469
= 3490 127
imp 16471 89
all 16472
imp 16473 89
imp 14198 108
imp 15189 16475
spec 124 590 16461
spec 16476 112 16477
* 636 597
s 16479
= 7 16480
imp 16481 89
all 16482
imp 16483 89
* 1 16480
+ 16485 5
= 765 16486
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
imp 16484 16491
imp 16492 89
= 8 765
imp 16494 89
all 16495
imp 16496 89
imp 16493 16497
= 8 798
imp 16499 89
all 16500
imp 16501 89
imp 807 16502
all 16503
= 8 1036
imp 16505 89
all 16506
imp 16507 89
imp 15549 16508
all 16509
all 16510
spec 634 590 2726
spec 16511 446 16512
spec 16504 17 16513
spec 16498 1 16514
mp 14988 16515 2726
mp 4865 16478 16516
mp 16474 16517 2726
mp 445 16470 16518
imp 15072 16368
imp 13661 16520
all 16521
all 16522
imp 16523 89
all 16524
imp 16525 89
spec 16524 1 2726
= 5 446
imp 16528 89
= 590 15662
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 15661 16534
imp 16535 89
= 127 15662
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 15661 16541
imp 16542 89
imp 16536 16543
imp 4242 16544
= 446 15042
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 15040 16550
imp 16551 89
imp 16406 16552
imp 1116 16553
all 16554
spec 16555 5 2726
spec 16545 1 16556
mp 758 16557 2726
* 380 1036
s 16559
= 7 16560
imp 16561 89
all 16562
imp 16563 89
* 1 16560
+ 16565 5
= 1179 16566
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 16564 16571
imp 16572 89
imp 16573 16536
imp 4242 16574
imp 15096 16406
imp 1116 16576
all 16577
spec 16578 5 2726
spec 16575 1 16579
mp 758 16580 2726
mp 15049 16581 2726
mp 16082 16558 16582
intro 16583
spec 15192 446 15193
spec 15199 446 15200
mp 852 16586 2726
mp 3988 16585 16587
mp 16529 16588 2726
mp 758 16584 16589
mp 15973 2726 16590
intro 16591
* 6 765
s 16593
= 169 16594
imp 16595 89
all 16596
imp 16597 89
* 1 16594
+ 16599 17
= 127 16600
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 16598 16605
imp 16606 89
subst 7086 5 446 2726 7342
* 848 798
s 16609
= 7 16610
imp 16611 89
all 16612
imp 16613 89
* 1 16610
+ 16615 5
= 1036 16616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16614 16621
imp 16622 89
* 1022 765
s 16624
= 7 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 5
= 127 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
= 637 16610
imp 16639 89
all 16640
imp 16641 89
+ 16615 127
= 1036 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16642 16648
imp 16649 89
* 1022 1036
s 16651
= 1046 16652
imp 16653 89
all 16654
imp 16655 89
* 1 16652
+ 16657 446
= 1179 16658
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
imp 16656 16663
imp 16664 89
= 7 16652
imp 16666 89
all 16667
imp 16668 89
+ 16657 5
= 1179 16670
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 16669 16675
imp 16676 89
imp 16677 12643
imp 16665 16678
* 1222 1179
s 16680
= 169 16681
imp 16682 89
all 16683
imp 16684 89
* 1 16681
+ 16686 17
= 1084 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16685 16692
imp 16693 89
= 7 16681
imp 16695 89
all 16696
imp 16697 89
+ 16686 5
= 1084 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16698 16704
imp 16705 89
imp 16706 104
imp 16694 16707
all 16708
* 380 1084
s 16710
= 169 16711
imp 16712 89
all 16713
imp 16714 89
* 1 16711
+ 16716 17
= 1047 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16715 16722
imp 16723 89
= 7 16711
imp 16725 89
all 16726
imp 16727 89
+ 16716 5
= 1047 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16728 16734
imp 16735 89
imp 16736 104
imp 16724 16737
all 16738
all 16739
= 1076 540
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 538 16745
imp 16746 89
= 1076 692
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
imp 691 16752
imp 16753 89
imp 16754 104
imp 16747 16755
all 16756
all 16757
all 16758
spec 705 798 2726
spec 16759 765 16760
spec 16740 446 16761
spec 16709 112 16762
spec 16679 1 16763
mp 16650 16764 2726
mp 16623 16765 2726
subst 16638 112 1 16766 2726
intro 16767
* 6 1036
s 16769
= 169 16770
imp 16771 89
all 16772
imp 16773 89
* 1 16770
+ 16775 17
= 1179 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16774 16781
imp 16782 89
subst 13347 446 5 16608 13408
subst 16783 5 446 16784 2726
mp 16623 16768 16785
subst 16607 446 5 16608 16786
mp 15973 2726 16787
intro 16788
mp 16529 16592 16789
intro 16790
dne 16791
intro 16792
intro 16793
gen 16794
gen 16795
mp 16301 16527 16796
intro 16797
intro 16798
mp 16323 2726 2726
intro 16800
intro 16801
mp 16325 2726 16802
intro 16803
dne 16804
mp 16323 16799 16805
intro 16806
mp 16319 2726 2726
intro 16808
intro 16809
mp 16325 2726 16810
intro 16811
dne 16812
mp 16319 16807 16813
intro 16814
mp 16326 16815 2726
mp 16526 2726 16816
intro 16817
gen 16818
mp 16328 16519 16819
intro 16820
dne 16821
mp 16304 2726 16822
intro 16823
gen 16824
mp 16280 16297 16825
intro 16826
dne 16827
mp 16278 2726 16828
intro 16829
gen 16830
mp 16208 16267 16831
intro 16832
dne 16833
intro 16834
= 25 168
imp 16836 89
all 16837
imp 16838 89
imp 186 108
imp 16839 16840
spec 124 193 16461
spec 16841 17 16842
spec 102 1 2726
mp 102 16843 16844
mp 501 16845 2726
mp 361 16835 16846
intro 16847
intro 16848
gen 16849
mp 16228 16266 16850
mp 16211 16215 16851
intro 16852
intro 16853
intro 16854
gen 16855
gen 16856
gen 16857
gen 16858
mp 739 16198 16859
intro 16860
+ 548 5
= 16862 446
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 691 16867
imp 16868 89
+ 548 17
= 16870 446
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
imp 538 16875
imp 16876 89
= 740 16306
imp 16878 89
all 16879
imp 16880 89
* 16306 1
+ 16882 112
= 16883 590
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16881 16888
imp 16889 89
= 7 16306
imp 16891 89
all 16892
imp 16893 89
+ 16882 5
= 16895 590
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16894 16900
imp 16901 89
imp 16902 2893
imp 16890 16903
* 16341 1
+ 16905 17
= 16906 597
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 16345 16911
imp 16912 89
= 7 16341
imp 16914 89
all 16915
imp 16916 89
+ 16905 5
= 16918 597
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
imp 16917 16923
imp 16924 89
imp 16925 104
imp 16913 16926
all 16927
= 662 765
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 661 16933
imp 16934 89
= 386 765
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 384 16940
imp 16941 89
imp 16942 104
imp 16935 16943
all 16944
all 16945
spec 681 127 2726
spec 16946 263 16947
spec 16928 5 16948
spec 16904 1 16949
+ 16311 5
= 590 16951
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
imp 16894 16956
imp 16957 89
imp 16958 16902
* 592 1
+ 16960 5
= 16961 597
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
imp 596 16966
imp 16967 89
imp 606 16968
all 16969
= 765 270
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 268 16975
imp 16976 89
= 400 765
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
imp 268 16982
imp 16983 89
imp 16977 16984
all 16985
all 16986
spec 686 127 2726
spec 16987 112 16988
spec 16970 17 16989
spec 16959 5 16990
mp 547 16991 2726
mp 16877 16950 16992
spec 16959 1 16990
mp 699 16994 2726
mp 16869 16993 16995
intro 16996
intro 16997
gen 16998
gen 16999
gen 17000
gen 17001
gen 17002
mp 706 16861 17003
intro 17004
mp 268 2726 2726
intro 17006
intro 17007
mp 276 2726 17008
intro 17009
dne 17010
mp 268 2726 17011
mp 274 2726 2726
intro 17013
intro 17014
mp 276 2726 17015
intro 17016
dne 17017
spec 16872 1 2726
* 506 5
+ 17020 17
= 17021 1
subst 13412 127 270 2726 13550
= 17021 42
= 548 539
spec 66 264 2726
spec 17025 1 17026
refl 400
law 17028
subst 17024 399 269 17027 17029
subst 17022 270 127 17023 17030
mp 401 17019 17031
intro 17032
mp 16874 2726 17033
intro 17034
gen 17035
mp 273 17018 17036
intro 17037
dne 17038
mp 404 17012 17039
intro 17040
intro 17041
gen 17042
gen 17043
gen 17044
gen 17045
mp 687 17005 17046
intro 17047
imp 648 89
all 17049
+ 643 17
= 644 17051
= 4896 3926
imp 17053 12580
spec 13534 17 13535
spec 17054 643 17055
+ 9090 127
= 17057 1
+ 7928 112
+ 9090 112
= 17059 17060
imp 361 2893
imp 121 17062
spec 214 5 2726
spec 17063 1 17064
= 740 638
imp 17066 89
all 17067
imp 17068 89
+ 952 112
= 17070 590
+ 7928 127
= 17072 590
imp 17073 204
imp 17071 17074
imp 6417 17075
+ 1120 127
= 17077 597
+ 9992 446
= 17079 597
imp 17080 204
imp 17078 17081
imp 6515 17082
all 17083
= 2481 1222
imp 17085 89
all 17086
imp 17087 89
+ 1469 446
= 17089 765
+ 9344 17
= 17091 765
imp 17092 204
imp 17090 17093
imp 17088 17094
all 17095
all 17096
+ 1223 112
= 17098 798
* 1222 1
+ 17100 17
= 17101 798
imp 17102 204
imp 17099 17103
imp 7017 17104
all 17105
all 17106
all 17107
= 644 1036
= 647 1036
imp 17110 204
imp 17109 17111
imp 642 17112
all 17113
all 17114
all 17115
all 17116
spec 656 446 2726
spec 17117 127 17118
spec 17108 17 17119
spec 17097 112 17120
spec 17084 1 17121
spec 17076 5 17122
mp 17069 17123 2726
mp 648 17124 2726
mp 645 17125 2726
mp 108 17065 17126
= 17057 590
= 17059 590
imp 17129 361
imp 17128 17130
imp 5421 17131
+ 1120 446
= 17133 597
+ 9992 127
= 17135 597
imp 17136 204
imp 17134 17137
imp 5480 17138
all 17139
+ 1469 590
= 17141 765
imp 17142 17093
imp 6915 17143
all 17144
all 17145
spec 17108 112 17119
spec 17146 17 17147
spec 17140 5 17148
spec 17132 1 17149
mp 642 17150 2726
mp 645 17151 2726
mp 648 17152 2726
mp 204 17127 17153
subst 7086 5 1 17154 7342
subst 4917 1 5 17155 5188
refl 17051
law 17157
subst 17061 5 1 17156 17158
= 1 17070
refl 647
law 17161
subst 17160 647 446 2726 17162
subst 13396 647 17051 17159 17163
subst 17058 446 17051 17164 2726
mp 17052 17056 17165
mp 6676 2726 17166
intro 17167
gen 17168
mp 17050 2726 17169
intro 17170
dne 17171
mp 37 2726 17172
intro 17173
gen 17174
mp 665 2726 17175
intro 17176
dne 17177
intro 17178
mp 673 2726 2726
intro 17180
intro 17181
mp 675 2726 17182
intro 17183
dne 17184
mp 673 17179 17185
intro 17186
mp 384 2726 2726
intro 17188
intro 17189
mp 675 2726 17190
intro 17191
dne 17192
mp 384 17187 17193
intro 17194
mp 676 17195 2726
intro 17196
mp 666 2726 2726
intro 17198
intro 17199
mp 668 2726 17200
intro 17201
dne 17202
mp 666 17197 17203
intro 17204
mp 661 2726 2726
intro 17206
intro 17207
mp 668 2726 17208
intro 17209
dne 17210
mp 661 17205 17211
intro 17212
mp 669 17213 2726
intro 17214
intro 17215
gen 17216
gen 17217
gen 17218
gen 17219
mp 682 17048 17220
intro 17221
s 17057
+ 17223 1
= 17224 17057
imp 17225 89
all 17226
imp 17227 89
spec 181 644 2726
+ 17070 1
= 17230 17057
imp 17231 89
all 17232
imp 17233 89
= 17224 17070
imp 17235 89
all 17236
imp 17237 89
+ 9093 446
s 17239
+ 17240 1
+ 9089 127
= 17241 17242
imp 17243 89
all 17244
imp 17245 89
+ 17242 1
= 17247 5
imp 17248 89
all 17249
imp 17250 89
= 17241 5
imp 17252 89
all 17253
imp 17254 89
imp 17251 17255
imp 17246 17256
* 1022 127
+ 17258 590
s 17259
+ 17260 1
= 17261 17
imp 17262 89
all 17263
imp 17264 89
= 17261 5
imp 17266 89
all 17267
imp 17268 89
imp 108 17269
imp 17265 17270
all 17271
s 644
spec 125 17273 2726
spec 17272 647 17274
spec 17257 644 17275
+ 9090 638
+ 17277 1
= 17278 17070
imp 17279 89
all 17280
imp 17281 89
= 17224 17277
imp 17283 89
all 17284
imp 17285 89
+ 9093 848
= 17241 17287
imp 17288 89
all 17289
imp 17290 89
+ 17287 1
= 17292 5
imp 17293 89
all 17294
imp 17295 89
imp 17296 17255
imp 17291 17297
+ 643 636
spec 17272 17299 17274
spec 17298 647 17300
+ 9090 636
+ 17302 1
= 17303 17277
imp 17304 89
all 17305
imp 17306 89
= 17224 17302
imp 17308 89
all 17309
imp 17310 89
+ 9093 638
= 17241 17312
imp 17313 89
all 17314
imp 17315 89
+ 17312 1
= 17317 5
imp 17318 89
all 17319
imp 17320 89
imp 17321 17255
imp 17316 17322
+ 643 380
spec 17272 17324 17274
spec 17323 17299 17325
= 17273 17324
= 17223 1
imp 17328 17255
spec 110 17273 2726
spec 17329 17324 17330
= 1 17302
addS 643 112
law 17333
refl 17324
law 17335
subst 17332 17324 17273 17334 17336
mp 17327 17331 17337
mp 17311 17326 17338
+ 9090 1
= 17340 9090
imp 17341 89
all 17342
imp 17343 89
+ 9093 1
= 17345 9093
imp 17346 89
all 17347
imp 17348 89
+ 9093 5
= 17317 17350
imp 17351 89
all 17352
imp 17353 89
imp 5363 17354
imp 17349 17355
+ 17258 1
= 17357 17258
imp 17358 89
all 17359
imp 17360 89
+ 17258 17
+ 17362 1
+ 17258 5
= 17363 17364
imp 17365 89
all 17366
imp 17367 89
imp 108 17368
imp 17361 17369
all 17370
+ 15364 1
= 17372 112
imp 17373 89
all 17374
imp 17375 89
+ 15364 17
+ 17377 1
= 17378 135
imp 17379 89
all 17380
imp 17381 89
imp 108 17382
imp 17376 17383
all 17384
all 17385
spec 144 643 2726
spec 17386 643 17387
spec 17371 380 17388
spec 17356 636 17389
spec 92 643 2726
mp 17344 17390 17391
mp 642 17392 2726
mp 17307 17339 17393
mp 17286 17301 17394
+ 952 1
= 17396 17070
imp 17397 89
all 17398
imp 17399 89
= 17278 952
imp 17401 89
all 17402
imp 17403 89
= 17292 9089
imp 17405 89
all 17406
imp 17407 89
+ 9089 1
= 17409 5
imp 17410 89
all 17411
imp 17412 89
imp 17413 17296
imp 17408 17414
+ 17258 1022
+ 17416 1
= 17417 17
imp 17418 89
all 17419
imp 17420 89
= 17417 5
imp 17422 89
all 17423
imp 17424 89
imp 108 17425
imp 17421 17426
all 17427
spec 125 17299 2726
spec 17428 646 17429
spec 17415 647 17430
* 638 168
+ 17432 1
= 17433 952
imp 17434 89
all 17435
imp 17436 89
= 17278 17432
imp 17438 89
all 17439
imp 17440 89
* 848 380
= 17292 17442
imp 17443 89
all 17444
imp 17445 89
+ 17442 1
= 17447 5
imp 17448 89
all 17449
imp 17450 89
imp 17451 17296
imp 17446 17452
* 636 6
spec 17428 17454 17429
spec 17453 646 17455
= 17299 17454
= 17277 1
imp 17458 17296
spec 110 17299 2726
spec 17459 17454 17460
= 1 17432
mulS 636 5
law 17463
refl 17454
law 17465
subst 17462 17454 17299 17464 17466
mp 17457 17461 17467
mp 17441 17456 17468
= 17447 1120
imp 17470 89
all 17471
imp 17472 89
imp 12558 17473
imp 14357 17474
= 1023 1022
imp 17476 89
all 17477
imp 17478 89
+ 7931 1
= 17480 1469
imp 17481 89
all 17482
imp 17483 89
imp 108 17484
imp 17479 17485
all 17486
* 1222 17
+ 17488 1
= 17489 148
imp 17490 89
all 17491
imp 17492 89
imp 108 17493
imp 5796 17494
all 17495
all 17496
spec 157 636 2726
spec 17497 636 17498
spec 17487 6 17499
spec 17475 1 17500
mp 14353 17501 14391
mp 186 17502 2726
mp 17437 17469 17503
mp 17404 17431 17504
= 647 647
spec 17398 17 2726
mp 17506 17507 17162
intro 17508
mp 17400 17505 17509
mp 17282 17395 17510
mp 17238 17276 17511
= 647 644
= 17070 1
imp 17514 17251
spec 110 647 2726
spec 17515 644 17516
= 1 17057
refl 644
law 17519
subst 17518 644 446 2726 17520
subst 17514 446 644 17521 2726
mp 17513 17517 17522
mp 17234 17512 17523
mp 17228 17229 17524
intro 17525
imp 204 89
spec 236 1 2726
spec 235 5 17528
mp 17527 17529 2726
mp 186 17526 17530
intro 17531
dne 17532
intro 17533
intro 17534
intro 17535
gen 17536
gen 17537
gen 17538
gen 17539
gen 17540
gen 17541
mp 657 17222 17542
intro 17543
+ 5 269
= 17545 127
spec 6153 269 2726
* 5 506
+ 17 17548
= 17549 1
= 25 42
spec 15 5 2726
spec 17551 269 17552
subst 17550 270 127 17023 17553
mp 17546 17547 17554
intro 17555
mp 6155 2726 17556
intro 17557
gen 17558
mp 273 17018 17559
intro 17560
dne 17561
intro 17562
gen 17563
gen 17564
gen 17565
gen 17566
mp 635 17544 17567
intro 17568
* 6 446
s 17570
* 17571 1
* 16306 17
s 17573
= 17572 17574
imp 17575 89
all 17576
imp 17577 89
imp 3070 17578
all 17579
imp 17580 89
all 17581
imp 204 450
imp 326 17583
all 17584
* 6 590
s 17586
* 17587 1
* 14975 17
s 17589
= 17588 17590
imp 17591 89
all 17592
imp 17593 89
imp 501 17594
all 17595
imp 17596 89
all 17597
imp 17598 89
imp 17585 17599
imp 441 17600
spec 520 17 2726
spec 17601 5 17602
mp 571 17603 2726
mp 578 17604 2726
+ 16311 112
= 5 17606
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 16881 17611
imp 17612 89
imp 774 15973
imp 758 17614
all 17615
all 17616
imp 17617 89
imp 17613 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
s 17020
* 505 446
+ 17625 17
* 17624 17626
+ 446 17627
= 17628 540
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
imp 538 17633
imp 17634 89
* 16341 112
s 17636
* 16340 597
+ 17638 127
* 17637 17639
+ 597 17640
= 17641 599
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
imp 596 17646
imp 17647 89
imp 606 17648
imp 589 17649
all 17650
all 17651
imp 17652 89
imp 17635 17653
imp 17654 89
s 399
* 263 127
+ 17657 5
* 17656 17658
+ 127 17659
spec 17621 17660 2726
= 25 505
imp 17662 89
all 17663
imp 17664 89
imp 121 15198
spec 175 5 2726
spec 17666 263 17667
= 128 505
imp 17669 89
all 17670
imp 17671 89
imp 3264 121
imp 2458 17673
imp 108 710
imp 3256 17675
all 17676
spec 125 5 2726
spec 17677 112 17678
spec 17674 263 17679
mp 6122 17680 2726
+ 14876 1
= 17682 505
imp 17683 89
all 17684
imp 17685 89
= 128 14876
imp 17687 89
all 17688
imp 17689 89
* 51 446
= 2355 17691
imp 17692 89
all 17693
imp 17694 89
+ 17691 1
= 17696 5
imp 17697 89
all 17698
imp 17699 89
imp 17700 3264
imp 17695 17701
spec 3277 9120 3278
spec 17702 263 17703
= 112 9120
imp 12643 3264
spec 110 112 2726
spec 17706 9120 17707
= 1 14876
spec 56 112 2726
refl 9120
law 17711
subst 17709 9120 112 17710 17712
mp 17705 17708 17713
mp 17690 17704 17714
= 17696 643
imp 17716 89
all 17717
imp 17718 89
imp 3264 17719
imp 13960 17720
= 313 638
imp 17722 89
all 17723
imp 17724 89
+ 9117 1
= 17726 952
imp 17727 89
all 17728
imp 17729 89
imp 108 17730
imp 17725 17731
all 17732
= 17726 148
imp 17734 89
all 17735
imp 17736 89
imp 108 17737
imp 571 17738
all 17739
all 17740
spec 157 51 2726
spec 17741 168 17742
spec 17733 112 17743
spec 17721 112 17744
mp 13956 17745 13969
spec 92 112 2726
mp 7151 17746 17747
mp 17686 17715 17748
mp 17672 17681 17749
mp 17665 17668 17750
mp 538 2726 17751
* 1 17658
+ 17753 127
* 17754 264
+ 17755 5
= 17660 17756
spec 17630 17754 2726
s 548
* 17759 17626
+ 446 17760
* 1 17626
+ 17762 446
* 17763 506
+ 17764 17
= 17761 17765
s 16882
* 16305 590
+ 17768 5
* 17767 17769
+ 590 17770
* 1 17769
+ 17772 590
* 17773 16306
+ 17774 5
= 17771 17775
all 17776
s 16905
* 16340 17
+ 17779 5
* 17778 17780
+ 17 17781
* 1 17780
+ 17783 17
* 17784 16341
+ 17785 5
= 17782 17786
all 17787
all 17788
spec 533 263 2726
spec 17789 127 17790
spec 17777 5 17791
spec 17766 1 17792
mp 17757 17758 17793
intro 17794
mp 17632 17752 17795
intro 17796
mp 17635 2726 17797
= 16960 17640
imp 17799 89
all 17800
imp 17801 89
* 15524 1
= 17803 5
imp 17804 89
all 17805
imp 17806 89
+ 765 5
= 17808 15561
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 15560 17813
imp 17814 89
imp 17807 17815
imp 15568 17816
+ 17768 112
* 17574 17818
= 169 15570
imp 17820 89
all 17821
imp 17822 89
+ 15575 17
= 798 17824
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 17823 17829
imp 17830 89
* 15570 1
= 17832 5
imp 17833 89
all 17834
imp 17835 89
+ 798 5
= 17837 17824
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
imp 17823 17842
imp 17843 89
imp 17836 17844
imp 17831 17845
all 17846
= 169 16090
imp 17848 89
all 17849
imp 17850 89
+ 16095 17
= 1036 17852
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 17851 17857
imp 17858 89
* 16090 1
= 17860 5
imp 17861 89
all 17862
imp 17863 89
+ 1036 5
= 17865 17852
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17851 17870
imp 17871 89
imp 17864 17872
imp 17859 17873
all 17874
all 17875
= 1179 540
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 538 17881
imp 17882 89
+ 1179 5
= 17884 540
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
imp 538 17889
imp 17890 89
imp 552 17891
imp 17883 17892
all 17893
all 17894
all 17895
spec 566 590 2726
spec 17896 446 17897
spec 17876 5 17898
spec 17847 1 17899
spec 17817 17819 17900
mp 606 17901 2726
= 16960 17637
imp 17903 89
all 17904
imp 17905 89
* 848 597
s 17907
* 17908 127
s 17909
= 17803 17910
imp 17911 89
all 17912
imp 17913 89
* 17910 5
= 17803 17915
imp 17916 89
all 17917
imp 17918 89
imp 17914 17919
= 17832 17
imp 17921 89
all 17922
imp 17923 89
= 17832 69
imp 17925 89
all 17926
imp 17927 89
imp 17924 17928
all 17929
spec 346 17571 2726
spec 17930 17574 17931
spec 17920 17818 17932
* 6 597
s 17934
* 17935 1
= 17936 17910
imp 17937 89
all 17938
imp 17939 89
imp 3803 17940
spec 17941 5 2726
mp 589 17942 2726
mp 17906 17933 17943
mp 17802 17902 17944
intro 17945
intro 17946
gen 17947
gen 17948
mp 17652 17798 17949
intro 17950
mp 17655 17661 17951
intro 17952
mp 17623 2726 17953
intro 17954
gen 17955
mp 17582 17605 17956
intro 17957
dne 17958
intro 17959
intro 17960
intro 17961
gen 17962
gen 17963
gen 17964
gen 17965
mp 630 17569 17966
intro 17967
mp 538 2726 2726
intro 17969
intro 17970
mp 546 2726 17971
intro 17972
dne 17973
mp 538 2726 17974
mp 544 2726 2726
intro 17976
intro 17977
mp 546 2726 17978
intro 17979
dne 17980
+ 590 17
= 17982 17606
imp 17983 89
all 17984
imp 17985 89
= 16882 17
imp 17987 89
all 17988
+ 16346 127
= 1639 17990
imp 17991 89
all 17992
imp 17993 89
* 8 16306
+ 17995 112
= 17982 17996
spec 17992 8 2726
* 18 16341
+ 17999 127
= 3926 18000
* 5 16306
+ 18002 112
subst 13234 590 18003 2726 13343
* 17 16341
+ 18005 127
+ 18006 1
= 18007 18000
* 16341 5
= 1 18009
refl 16882
law 18011
subst 18010 16882 17 2726 18012
subst 4020 17 16882 18013 4894
+ 18006 18009
= 18015 1
* 1 10261
+ 10780 112
+ 10262 18018
+ 5 18019
+ 10813 18020
+ 18017 18021
+ 1 18022
= 1 18000
= 18000 1
+ 10262 10780
+ 5 18026
+ 10813 18027
+ 18017 18028
+ 1 18029
+ 18030 112
+ 10283 9105
+ 17 18032
+ 10815 18033
+ 11546 18034
+ 5 18035
+ 18036 127
= 18037 1
+ 18029 112
+ 1 18039
+ 18035 127
+ 5 18041
= 18042 8
= 18041 1
+ 18028 112
+ 18017 18045
+ 18034 127
+ 11546 18047
+ 11546 1
= 18048 18049
= 18047 1
+ 18027 112
+ 10813 18052
+ 18033 127
+ 10815 18054
+ 10815 1
= 18055 18056
= 18054 1
+ 18026 112
+ 5 18059
+ 18032 127
+ 17 18061
= 18062 25
+ 18032 1
+ 9105 1
+ 10283 18065
= 18064 18066
+ 10420 5
+ 18068 1
+ 10420 8
= 18069 18070
all 18071
spec 23 10262 2726
spec 18072 10780 18073
spec 18067 112 18074
refl 18060
law 18076
subst 18063 18059 18019 18075 18077
+ 18033 1
+ 17 18064
= 18079 18080
+ 112 8
= 159 18082
all 18083
spec 23 5 2726
spec 18084 18026 18085
spec 18081 112 18086
subst 18058 18060 18020 18078 18087
refl 18053
law 18089
subst 18057 18052 18020 18088 18090
+ 18034 1
+ 10815 18079
= 18092 18093
+ 10961 5
+ 18095 1
+ 10961 8
= 18096 18097
all 18098
spec 23 10813 2726
spec 18099 18027 18100
spec 18094 112 18101
subst 18051 18053 18021 18091 18102
refl 18046
law 18104
subst 18050 18045 18021 18103 18105
+ 18035 1
+ 11546 18092
= 18107 18108
+ 11553 5
+ 18110 1
+ 11553 8
= 18111 18112
all 18113
spec 23 18017 2726
spec 18114 18028 18115
spec 18109 112 18116
subst 18044 18046 18022 18106 18117
refl 18040
law 18119
subst 18043 18039 18022 18118 18120
+ 18036 1
+ 5 18107
= 18122 18123
spec 23 1 2726
spec 22 18029 18125
spec 18124 112 18126
subst 18038 18040 18023 18121 18127
= 18000 4896
= 17999 1
+ 10261 446
+ 51 18131
* 13 18132
+ 5 17
+ 10253 590
+ 51 18135
* 18134 18136
= 18137 1
+ 18017 10813
+ 1 18139
+ 18140 18027
+ 11546 10815
+ 5 18142
+ 18143 18033
= 18144 1
+ 18139 18027
+ 1 18146
+ 18142 18033
+ 5 18148
= 18149 8
+ 18142 1
+ 11546 18056
= 18151 18152
spec 18114 10813 18115
spec 18153 18027 18154
refl 18147
law 18156
subst 18150 18146 18029 18155 18157
+ 18143 1
+ 5 18151
= 18159 18160
spec 22 18139 18125
spec 18161 18027 18162
subst 18145 18147 18030 18158 18163
* 1 18132
* 5 18132
+ 18165 18166
* 5 18136
* 17 18136
+ 18168 18169
= 18170 1
+ 18140 18166
+ 18143 18169
= 18173 18159
= 18169 1
* 5 18131
+ 7792 18176
* 17 51
* 17 18135
+ 18178 18179
= 18180 1
+ 5 18176
+ 17 18179
= 18183 25
+ 10253 1
* 17 18185
+ 10283 70
= 18186 18187
spec 11494 10261 11495
spec 18188 446 18189
refl 18182
law 18191
subst 18184 18176 18026 18190 18192
+ 1 18179
= 18180 18194
spec 53 5 2726
refl 18177
law 18197
subst 18195 7792 5 18196 18198
subst 18181 18182 18027 18193 18199
* 17 313
+ 18178 70
= 18201 18202
spec 11494 51 11495
spec 18203 18131 18204
subst 18175 18177 18027 18200 18205
refl 18172
law 18207
subst 18174 18166 18027 18206 18208
+ 1 18169
= 18170 18210
= 18168 1
* 1 18131
+ 52 18213
* 5 18135
+ 7792 18215
= 18216 1
+ 1 18213
+ 5 18215
= 18219 8
* 5 18185
+ 11546 59
= 18221 18222
spec 74 1 2726
spec 73 10261 18224
spec 18223 446 18225
refl 18218
law 18227
subst 18220 18213 18139 18226 18228
+ 1 18215
= 18216 18230
refl 18214
law 18232
subst 18231 52 1 7795 18233
subst 18217 18218 18140 18229 18234
* 5 313
+ 7792 59
= 18236 18237
spec 73 51 18224
spec 18238 18131 18239
subst 18212 18214 18140 18235 18240
refl 18167
law 18242
subst 18211 18165 18140 18241 18243
subst 18171 18172 18141 18209 18244
* 18134 1
+ 59 70
= 18246 18247
spec 80 1 2726
spec 79 5 18249
spec 18248 18132 18250
subst 18138 18167 18141 18245 18251
subst 18138 18141 18030 18164 18252
* 13 16306
* 18134 16341
= 18255 18246
= 16341 1
+ 18131 51
+ 18135 51
= 18259 1
+ 10261 3840
+ 10253 313
+ 51 18185
= 18262 18263
+ 10285 8
+ 10285 1
+ 5 18266
= 18265 18267
all 18268
spec 34 10261 2726
spec 18269 51 18270
spec 18264 446 18271
+ 10261 3852
+ 10253 3854
= 18274 18185
refl 18273
law 18276
subst 18275 3852 3840 3860 18277
+ 18135 1
+ 10253 1030
= 18279 18280
+ 10285 5
+ 18282 1
= 18283 18265
all 18284
spec 23 10261 2726
spec 18285 446 18286
spec 18281 51 18287
subst 18260 18273 18261 18278 18288
subst 18260 18261 18132 18272 18289
s 18131
= 1 18259
+ 18131 0
s 18293
+ 18135 0
s 18295
= 18296 193
add0 18131
law 18298
refl 18294
law 18300
subst 18297 18293 18131 18299 18301
addS 18131 0
law 18303
subst 18260 18294 18291 18302 18304
refl 18258
law 18306
subst 18292 18258 18291 18305 18307
= 16341 193
= 16340 1
+ 51 127
* 18311 446
* 3840 590
= 18313 1
+ 446 10261
spec 3858 10261 3859
+ 17691 10261
* 51 590
+ 18318 10253
+ 1 10253
= 18319 18320
spec 56 446 2726
refl 18317
law 18323
subst 18321 17691 446 18322 18324
= 11501 11503
spec 9195 127 9196
spec 18326 446 18327
subst 18314 18317 18315 18325 18328
subst 18314 18315 18131 18316 18329
= 16340 9160
= 638 1
+ 127 51
spec 11955 51 11956
= 1 3852
= 3852 1
= 8876 193
add0 127
law 18338
refl 2819
law 18340
subst 18337 2818 127 18339 18341
addS 127 0
law 18343
subst 18336 2819 636 18342 18344
refl 18333
law 18346
subst 18335 18333 636 18345 18347
subst 18332 18333 18311 18334 18348
refl 16305
law 18350
subst 18331 636 18311 18349 18351
subst 18310 18312 18131 18330 18352
refl 16306
law 18354
subst 18309 16305 18131 18353 18355
subst 18257 18291 18258 18308 18356
subst 18257 18258 18132 18290 18357
refl 18254
law 18359
subst 18256 16306 18132 18358 18360
= 17999 16346
spec 17551 1 17552
refl 17995
law 18364
subst 18362 8 13 18363 18365
subst 18130 18254 18133 18361 18366
subst 18130 18133 18030 18253 18367
refl 17996
law 18369
subst 18129 17995 18030 18368 18370
subst 18025 18031 18023 18128 18371
subst 18024 17996 18023 18372 18370
+ 18020 18140
+ 9105 127
+ 10283 18375
+ 17 18376
+ 18377 18143
= 18378 1
+ 10813 18019
+ 18017 18380
+ 1 18381
+ 5 18382
+ 10815 18376
+ 11546 18384
+ 5 18385
+ 17 18386
= 18387 1
+ 5 18381
+ 1 18389
+ 17 18385
+ 5 18391
= 18392 8
= 18391 1
+ 5 18380
+ 18017 18395
+ 17 18384
+ 11546 18397
= 18398 18049
+ 17 18056
+ 10815 25
= 18400 18401
+ 5 113
= 18082 18403
all 18404
spec 34 5 2726
spec 18405 10813 18406
spec 18402 18019 18407
refl 18396
law 18409
subst 18399 18395 18021 18408 18410
+ 17 18049
+ 11546 25
= 18412 18413
spec 18405 18017 18406
spec 18414 18380 18415
subst 18394 18396 18022 18411 18416
refl 18390
law 18418
subst 18393 18389 18022 18417 18419
spec 18405 1 18406
spec 32 18381 18421
subst 18388 18390 18023 18420 18422
+ 18019 18140
+ 5 18424
+ 18376 18143
+ 17 18426
= 18427 25
= 18426 1
+ 10813 18018
+ 18017 18430
+ 1 18431
+ 10262 18432
+ 10815 18375
+ 11546 18434
+ 5 18435
+ 10283 18436
= 18437 1
+ 10262 18431
+ 1 18439
+ 10283 18435
+ 5 18441
= 18442 8
= 18441 1
+ 10262 18430
+ 18017 18445
+ 10283 18434
+ 11546 18447
= 18448 18049
+ 10283 18056
+ 10283 1
+ 10815 18451
= 18450 18452
+ 10420 1
+ 5 18454
= 18070 18455
all 18456
spec 34 10262 2726
spec 18457 10813 18458
spec 18453 18018 18459
refl 18446
law 18461
subst 18449 18445 18380 18460 18462
+ 10283 18049
+ 11546 18451
= 18464 18465
spec 18457 18017 18458
spec 18466 18430 18467
subst 18444 18446 18381 18463 18468
refl 18440
law 18470
subst 18443 18439 18381 18469 18471
+ 10283 8
+ 5 18451
= 18473 18474
spec 18457 1 18458
spec 18475 18431 18476
subst 18438 18440 18382 18472 18477
+ 18018 18140
+ 10262 18479
+ 18375 18143
+ 10283 18481
= 18482 18451
= 18481 1
+ 10813 112
+ 18017 18485
+ 1 18486
+ 10780 18487
+ 10815 127
+ 11546 18489
+ 5 18490
+ 9105 18491
= 18492 1
+ 10780 18486
+ 1 18494
+ 9105 18490
+ 5 18496
= 18497 8
= 18496 1
+ 10780 18485
+ 18017 18500
+ 9105 18489
+ 11546 18502
= 18503 18049
+ 9105 18056
+ 10815 18065
= 18505 18506
+ 9225 8
+ 5 9241
= 18508 18509
all 18510
spec 34 10780 2726
spec 18511 10813 18512
spec 18507 112 18513
refl 18501
law 18515
subst 18504 18500 18430 18514 18516
+ 9105 18049
+ 11546 18065
= 18518 18519
spec 18511 18017 18512
spec 18520 18485 18521
subst 18499 18501 18431 18517 18522
refl 18495
law 18524
subst 18498 18494 18431 18523 18525
+ 9105 8
+ 5 18065
= 18527 18528
spec 18511 1 18512
spec 18529 18486 18530
subst 18493 18495 18432 18526 18531
+ 112 18140
+ 10780 18533
+ 127 18143
+ 9105 18535
= 18536 18065
= 18535 1
+ 112 18139
+ 1 18539
+ 127 18142
+ 5 18541
= 18542 8
= 18541 1
+ 112 10813
+ 18017 18545
+ 127 10815
+ 11546 18547
= 18548 18049
spec 4897 10813 4898
refl 18546
law 18551
subst 18549 18545 18485 18550 18552
+ 127 18049
+ 11546 128
= 18554 18555
+ 446 8
+ 5 2355
= 18557 18558
all 18559
spec 34 112 2726
spec 18560 18017 18561
spec 18556 10813 18562
subst 18544 18546 18486 18553 18563
refl 18540
law 18565
subst 18543 18539 18486 18564 18566
spec 18560 1 18561
spec 3847 18139 18568
subst 18538 18540 18487 18567 18569
refl 18534
law 18571
subst 18537 18533 18487 18570 18572
+ 18375 1
+ 9105 128
= 18574 18575
+ 9225 5
+ 18577 1
= 18578 18508
all 18579
spec 23 10780 2726
spec 18580 112 18581
spec 18576 18140 18582
subst 18484 18534 18488 18573 18583
subst 18484 18488 18432 18532 18584
refl 18480
law 18586
subst 18483 18479 18432 18585 18587
+ 18376 1
+ 10283 18574
= 18589 18590
spec 18072 18018 18073
spec 18591 18140 18592
subst 18429 18480 18433 18588 18593
subst 18429 18433 18382 18478 18594
refl 18425
law 18596
subst 18428 18424 18382 18595 18597
+ 18377 1
+ 17 18589
= 18599 18600
spec 18084 18019 18085
spec 18601 18140 18602
subst 18379 18425 18383 18598 18603
subst 18379 18383 18023 18423 18604
+ 18020 16882
+ 18377 18009
= 18607 18599
= 18009 1
* 18132 1
* 18136 5
= 18611 1
* 18131 1
+ 55 18613
* 18135 5
+ 244 18615
= 18616 1
+ 1 18613
+ 5 18615
= 18619 8
= 18615 1
* 10261 1
+ 18622 10822
* 10253 5
+ 18624 10824
= 18625 1
+ 18017 10822
+ 11546 10824
= 18628 18049
refl 18627
law 18630
subst 18629 10822 10813 10828 18631
= 18625 11510
= 18624 1
* 127 10813
* 446 10815
= 18636 1
* 10864 446
* 10780 1
* 5 10822
= 18639 18640
spec 85 127 10819
spec 18641 446 18642
* 10763 446
* 10744 590
= 18645 9160
= 10822 10813
spec 66 127 2726
spec 18647 1 18648
refl 18644
law 18650
subst 18646 10763 10864 18649 18651
= 1 18645
spec 11212 1 11213
spec 10747 446 18654
subst 18653 18644 18635 18655 18651
subst 18637 18644 18638 18652 18656
subst 18637 18638 18017 18643 18657
* 127 10822
* 446 10824
= 18660 10822
refl 18659
law 18662
subst 18661 10822 10813 10828 18663
spec 11720 1 11721
subst 18634 18659 18635 18664 18665
subst 18634 18635 18017 18658 18666
refl 18623
law 18668
subst 18633 18622 18017 18667 18669
subst 18626 18627 18139 18632 18670
* 18135 1
+ 11718 9159
= 18672 18673
* 18282 1
+ 11744 59
= 18675 18676
all 18677
spec 80 10261 2726
spec 18678 446 18679
spec 18674 1 18680
subst 18621 18623 18139 18671 18681
refl 18618
law 18683
subst 18620 18613 18139 18682 18684
+ 1 18615
= 18616 18686
refl 18614
law 18688
subst 18687 55 1 11512 18689
subst 18617 18618 18140 18685 18690
* 18136 1
+ 55 18672
= 18692 18693
spec 9195 18131 9196
spec 18694 1 18695
subst 18612 18614 18140 18691 18696
= 18009 64
subst 18698 16306 18132 18358 18012
subst 18609 18610 18140 18697 18699
refl 18606
law 18701
subst 18608 16882 18140 18700 18702
+ 1 18009
= 18015 18704
= 18006 1
= 18006 4896
= 18005 1
= 18005 70
refl 18002
law 18710
subst 18709 16306 18132 18358 18711
subst 18708 18166 18027 18206 18712
refl 18003
law 18714
subst 18707 18002 18027 18713 18715
subst 18706 18052 18020 18088 18716
+ 18003 16882
refl 18718
law 18719
subst 18705 18003 18020 18717 18720
subst 18016 18606 18374 18703 18721
subst 18016 18374 18023 18605 18722
subst 18016 18023 17996 18373 18723
subst 18008 16882 17 18014 18724
subst 18001 18003 590 18004 18725
mp 17997 17998 18726
intro 18727
mp 17994 2726 18728
intro 18729
gen 18730
mp 17989 2726 18731
intro 18732
dne 18733
mp 17986 2726 18734
intro 18735
gen 18736
mp 543 17981 18737
intro 18738
dne 18739
mp 557 17975 18740
intro 18741
intro 18742
intro 18743
gen 18744
gen 18745
gen 18746
gen 18747
gen 18748
mp 567 17968 18749
intro 18750
+ 13227 17
* 741 18752
+ 112 18753
= 18754 1
* 1 11023
* 112 112
* 17 18757
* 1 18758
+ 17 11023
+ 5 18760
+ 18759 18761
+ 18756 18762
+ 10249 18763
+ 64 18764
* 5 18752
+ 18766 112
* 18767 636
+ 18768 17
= 1 18769
= 18769 1
+ 18759 18760
+ 18756 18772
+ 10249 18773
+ 64 18774
+ 18775 5
* 112 127
* 5 18777
* 127 127
* 112 18779
* 5 18780
+ 112 18777
+ 18781 18782
+ 18778 18783
+ 10296 18784
+ 10960 18785
+ 18786 17
= 18787 1
+ 18774 5
+ 64 18789
+ 18785 17
+ 10960 18791
= 18792 11047
= 18791 1
+ 18773 5
+ 10249 18795
+ 18784 17
+ 10296 18797
= 18798 10325
= 18797 1
+ 18772 5
+ 18756 18801
+ 18783 17
+ 18778 18803
+ 18778 1
= 18804 18805
= 18803 1
+ 18760 5
+ 18759 18808
+ 18782 17
+ 18781 18810
+ 18781 1
= 18811 18812
= 18810 1
+ 5 11023
+ 17 18815
+ 112 25
+ 17 113
= 18817 18818
spec 3848 5 3849
spec 18819 11023 18820
+ 17 11024
+ 18777 17
+ 112 18823
= 18824 113
+ 18777 1
+ 1 18777
= 18826 18827
spec 15 11023 2726
spec 18828 5 18829
refl 18822
law 18831
subst 18825 11024 18815 18830 18832
+ 18782 1
+ 112 18826
= 18834 18835
spec 3869 11023 3870
spec 18836 5 18837
subst 18814 18822 18816 18833 18838
subst 18814 18816 18761 18821 18839
refl 18809
law 18841
subst 18813 18808 18761 18840 18842
+ 18783 1
+ 18781 18834
= 18844 18845
* 446 446
* 127 18847
* 17 18848
+ 18849 5
+ 18850 1
+ 18849 8
= 18851 18852
all 18853
spec 23 18759 2726
spec 18854 18760 18855
spec 18846 5 18856
subst 18807 18809 18762 18843 18857
refl 18802
law 18859
subst 18806 18801 18762 18858 18860
+ 18784 1
+ 18778 18844
= 18862 18863
* 17 10261
+ 18865 5
+ 18866 1
+ 18865 8
= 18867 18868
all 18869
spec 23 18756 2726
spec 18870 18772 18871
spec 18864 5 18872
subst 18800 18802 18763 18861 18873
refl 18796
law 18875
subst 18799 18795 18763 18874 18876
+ 18785 1
+ 10296 18862
= 18878 18879
spec 10701 18773 10702
spec 18880 5 18881
subst 18794 18796 18764 18877 18882
refl 18790
law 18884
subst 18793 18789 18764 18883 18885
+ 18786 1
+ 10960 18878
= 18887 18888
spec 11975 18774 11976
spec 18889 5 18890
subst 18788 18790 18765 18886 18891
= 18769 42
= 18768 1
+ 18756 17
+ 64 18895
* 18896 3903
+ 18778 112
+ 10960 18898
* 18899 18311
= 18900 1
+ 64 10249
+ 18902 18773
+ 10960 10296
+ 18904 1
+ 10960 10325
= 18905 18906
spec 11975 10249 11976
spec 18907 18773 18908
* 64 3903
* 18895 3903
+ 18910 18911
* 10960 18311
* 18898 18311
+ 18913 18914
= 18915 1
+ 18902 18911
+ 18904 18914
= 18918 18905
= 18914 1
+ 18756 18759
+ 18921 18760
+ 18778 18781
+ 18923 1
+ 18778 18812
= 18924 18925
spec 18870 18759 18871
spec 18926 18760 18927
* 18756 3903
* 17 3903
+ 18929 18930
* 18778 18311
* 112 18311
+ 18932 18933
= 18934 1
+ 18921 18930
+ 18923 18933
= 18937 18924
= 18933 1
+ 18178 11023
* 112 51
+ 18941 18777
= 18942 18827
spec 53 17 2726
refl 18940
law 18945
subst 18943 18178 17 18944 18946
* 112 313
+ 18941 335
= 18948 18949
* 127 8
* 127 5
+ 18952 10763
= 18951 18953
all 18954
spec 74 17 2726
spec 18955 51 18956
spec 18950 112 18957
subst 18939 18940 18760 18947 18958
refl 18936
law 18960
subst 18938 18930 18760 18959 18961
+ 1 18933
= 18934 18963
= 18932 1
* 18756 51
* 18756 112
+ 18966 18967
* 18778 51
* 18778 127
+ 18969 18970
= 18971 1
+ 18756 18967
+ 18778 18970
= 18974 18805
= 18970 1
* 11023 112
* 1 18977
* 18777 127
* 5 18979
= 18980 59
* 18777 1
* 112 10763
= 18982 18983
* 18952 1
* 127 59
= 18985 18986
all 18987
spec 86 17 2726
spec 18988 112 18989
spec 18984 112 18990
refl 18978
law 18992
subst 18981 18977 18758 18991 18993
* 18778 1
* 5 18982
= 18995 18996
spec 85 11023 10819
spec 18997 112 18998
subst 18976 18978 18759 18994 18999
refl 18973
law 19001
subst 18975 18967 18759 19000 19002
+ 1 18970
= 18971 19004
spec 53 18756 2726
refl 18968
law 19007
subst 19005 18966 18756 19006 19008
subst 18972 18973 18921 19003 19009
* 18778 313
+ 18969 18995
= 19011 19012
* 18865 8
* 18865 5
* 18865 1
+ 19015 19016
= 19014 19017
all 19018
spec 74 18756 2726
spec 19019 51 19020
spec 19013 112 19021
subst 18965 18968 18921 19010 19022
refl 18931
law 19024
subst 18964 18929 18921 19023 19025
subst 18935 18936 18922 18962 19026
* 18898 1
+ 18995 335
= 19028 19029
* 18866 1
+ 19016 59
= 19031 19032
all 19033
spec 80 18756 2726
spec 19034 17 19035
spec 19030 3903 19036
subst 18920 18931 18922 19027 19037
subst 18920 18922 18773 18928 19038
refl 18917
law 19040
subst 18919 18911 18773 19039 19041
+ 1 18914
= 18915 19043
= 18913 1
* 64 51
+ 19046 10966
* 10960 51
+ 19048 10969
= 19049 1
+ 64 10966
+ 10960 10969
= 19052 11047
refl 19051
law 19054
subst 19053 10966 10249 11015 19055
+ 1 10969
= 19049 19057
spec 53 64 2726
refl 19047
law 19060
subst 19058 19046 64 19059 19061
subst 19050 19051 18902 19056 19062
* 10960 313
+ 19048 11011
= 19064 19065
spec 11935 51 11936
spec 19066 112 19067
subst 19045 19047 18902 19063 19068
refl 18912
law 19070
subst 19044 18910 18902 19069 19071
subst 18916 18917 18903 19042 19072
* 18899 1
+ 11011 19028
= 19074 19075
spec 11029 18895 11030
spec 19076 3903 19077
subst 18901 18912 18903 19073 19078
subst 18901 18903 18775 18909 19079
* 18896 380
* 18899 636
= 19082 19074
= 636 1
spec 4897 51 4898
= 1 18333
= 18333 1
= 2819 193
refl 3935
law 19089
subst 19088 3094 112 3096 19090
addS 112 0
law 19092
subst 19087 3935 380 19091 19093
refl 3930
law 19095
subst 19086 3930 380 19094 19096
subst 19084 3930 3903 19085 19097
refl 19081
law 19099
subst 19083 380 3903 19098 19100
* 1 636
= 18768 19102
= 18767 1
+ 64 18756
+ 19105 17
+ 10960 18778
+ 19107 1
+ 10960 18805
= 19108 19109
spec 11975 18756 11976
spec 19110 17 19111
= 18767 3926
= 18766 1
* 1 18815
* 5 25
+ 10960 59
= 19116 19117
spec 73 5 18224
spec 19118 11023 19119
= 18766 59
= 18752 1
= 18752 42
= 10763 10864
spec 66 112 2726
spec 19124 17 19125
refl 523
law 19127
subst 19123 430 11023 19126 19128
subst 19122 11024 18815 18830 19129
refl 526
law 19131
subst 19121 523 18815 19130 19132
subst 19114 19115 19105 19120 19133
refl 527
law 19135
subst 19113 526 19105 19134 19136
subst 19104 19106 18896 19112 19137
refl 528
law 19139
subst 19103 527 18896 19138 19140
subst 18894 19081 18897 19101 19141
subst 18894 18897 18775 19080 19142
refl 529
law 19144
subst 18893 528 18775 19143 19145
subst 18771 18776 18765 18892 19146
subst 18770 529 18765 19147 19145
+ 18759 18815
+ 18756 19149
+ 10249 19150
+ 64 19151
+ 17 19152
+ 17 18777
+ 18781 19154
+ 18778 19155
+ 10296 19156
+ 10960 19157
+ 112 19158
= 19159 1
+ 17 19151
+ 64 19161
+ 112 19157
+ 10960 19163
= 19164 11047
= 19163 1
+ 17 19150
+ 10249 19167
+ 112 19156
+ 10296 19169
= 19170 10325
= 19169 1
+ 17 19149
+ 18756 19173
+ 112 19155
+ 18778 19175
= 19176 18805
= 19175 1
+ 18759 18816
+ 112 19154
+ 18781 19180
= 19181 18812
refl 19179
law 19183
subst 19182 18816 18761 18821 19184
+ 112 18812
+ 18781 113
= 19186 19187
spec 3848 18759 3849
spec 19188 18815 19189
subst 19178 19179 18762 19185 19190
refl 19174
law 19192
subst 19177 19173 18762 19191 19193
+ 112 18805
+ 18778 113
= 19195 19196
spec 3848 18756 3849
spec 19197 19149 19198
subst 19172 19174 18763 19194 19199
refl 19168
law 19201
subst 19171 19167 18763 19200 19202
+ 112 10325
+ 10296 113
= 19204 19205
spec 3848 10249 3849
spec 19206 19150 19207
subst 19166 19168 18764 19203 19208
refl 19162
law 19210
subst 19165 19161 18764 19209 19211
+ 112 11047
+ 10960 113
= 19213 19214
spec 3848 64 3849
spec 19215 19151 19216
subst 19160 19162 18765 19212 19217
= 18754 113
= 18753 1
+ 1 9215
+ 51 19221
* 19222 18815
+ 5 10259
+ 51 19224
* 19225 19154
= 19226 1
+ 10249 18921
+ 64 19228
+ 18815 19229
+ 10296 18923
+ 10960 19231
+ 19154 19232
= 19233 1
+ 18759 11023
+ 18756 19235
+ 10249 19236
+ 64 19237
+ 5 19238
+ 18781 18777
+ 18778 19240
+ 10296 19241
+ 10960 19242
+ 17 19243
= 19244 1
+ 5 19237
+ 64 19246
+ 17 19242
+ 10960 19248
= 19249 11047
= 19248 1
+ 5 19236
+ 10249 19252
+ 17 19241
+ 10296 19254
= 19255 10325
= 19254 1
+ 5 19235
+ 18756 19258
+ 17 19240
+ 18778 19260
= 19261 18805
+ 17 18812
+ 18781 25
= 19263 19264
spec 18405 18759 18406
spec 19265 11023 19266
refl 19259
law 19268
subst 19262 19258 19149 19267 19269
+ 17 18805
+ 18778 25
= 19271 19272
spec 18405 18756 18406
spec 19273 19235 19274
subst 19257 19259 19150 19270 19275
refl 19253
law 19277
subst 19256 19252 19150 19276 19278
+ 17 10325
+ 10296 25
= 19280 19281
spec 18405 10249 18406
spec 19282 19236 19283
subst 19251 19253 19151 19279 19284
refl 19247
law 19286
subst 19250 19246 19151 19285 19287
+ 17 11047
+ 10960 25
= 19289 19290
spec 18405 64 18406
spec 19291 19237 19292
subst 19245 19247 19152 19288 19293
+ 11023 19229
+ 5 19295
+ 18777 19232
+ 17 19297
= 19298 25
= 19297 1
+ 11023 19228
+ 64 19301
+ 18777 19231
+ 10960 19303
= 19304 11047
= 19303 1
+ 11023 18921
+ 10249 19307
+ 18777 18923
+ 10296 19309
= 19310 10325
= 19309 1
+ 11023 18759
+ 18756 19313
+ 18777 18781
+ 18778 19315
= 19316 18805
spec 18828 18759 18829
refl 19314
law 19319
subst 19317 19313 19235 19318 19320
+ 18777 18805
+ 18778 18826
= 19322 19323
+ 10261 8
+ 10261 1
+ 5 19326
= 19325 19327
all 19328
spec 34 11023 2726
spec 19329 18756 19330
spec 19324 18759 19331
subst 19312 19314 19236 19321 19332
refl 19308
law 19334
subst 19311 19307 19236 19333 19335
+ 18777 10325
+ 10296 18826
= 19337 19338
spec 19329 10249 19330
spec 19339 18921 19340
subst 19306 19308 19237 19336 19341
refl 19302
law 19343
subst 19305 19301 19237 19342 19344
+ 18777 11047
+ 10960 18826
= 19346 19347
spec 19329 64 19330
spec 19348 19228 19349
subst 19300 19302 19238 19345 19350
refl 19296
law 19352
subst 19299 19295 19238 19351 19353
+ 19154 1
+ 17 18826
= 19355 19356
spec 18084 11023 18085
spec 19357 19229 19358
subst 19234 19296 19239 19354 19359
subst 19234 19239 19152 19294 19360
* 51 18815
* 19221 18815
+ 19362 19363
* 51 19154
* 19224 19154
+ 19365 19366
= 19367 1
+ 18815 19363
+ 19154 19366
= 19370 19355
= 19366 1
+ 10249 18759
+ 19105 19373
+ 10296 18781
+ 19107 19375
= 19376 1
+ 18756 19373
+ 64 19378
+ 18778 19375
+ 10960 19380
= 19381 11047
+ 18778 10325
+ 10296 18805
= 19383 19384
+ 18865 1
+ 5 19386
= 18868 19387
all 19388
spec 34 18756 2726
spec 19389 10249 19390
spec 19385 18759 19391
refl 19379
law 19393
subst 19382 19378 19228 19392 19394
spec 19110 19373 19111
subst 19377 19379 19229 19395 19396
* 9215 18815
+ 19115 19398
* 5 19154
* 10259 19154
+ 19400 19401
= 19402 1
+ 19105 19398
+ 19107 19401
= 19405 19108
= 19401 1
* 9215 5
* 9215 11023
+ 19408 19409
* 10259 17
* 10259 18777
+ 19411 19412
= 19413 1
+ 10249 19409
+ 10296 19412
= 19416 10325
= 19412 1
* 112 11023
* 1 19419
* 127 18777
* 5 19421
= 19422 59
= 19421 1
* 430 112
* 13227 127
= 19426 10864
refl 19425
law 19428
subst 19427 430 11023 19126 19429
= 1 19426
* 13227 1
* 127 335
= 19432 19433
spec 10748 17 10749
spec 19434 112 19435
subst 19431 19425 19419 19436 19429
subst 19424 19425 18977 19430 19437
subst 19424 18977 18758 18991 19438
refl 19420
law 19440
subst 19423 19419 18758 19439 19441
* 10259 1
* 5 10763
= 19443 19444
spec 85 112 10819
spec 19445 11023 19446
subst 19418 19420 18759 19442 19447
refl 19415
law 19449
subst 19417 19409 18759 19448 19450
+ 1 19412
= 19413 19452
= 19411 1
* 1 148
* 5 146
= 19456 59
spec 19124 5 19125
refl 19455
law 19459
subst 19457 148 10248 19458 19460
spec 19445 5 19446
subst 19454 19455 10249 19461 19462
refl 19410
law 19464
subst 19453 19408 10249 19463 19465
subst 19414 19415 19373 19451 19466
* 10259 25
+ 19411 19443
= 19468 19469
* 9104 8
* 9104 5
* 9104 1
+ 19472 19473
= 19471 19474
all 19475
spec 74 9215 2726
spec 19476 5 19477
spec 19470 11023 19478
subst 19407 19410 19373 19467 19479
refl 19404
law 19481
subst 19406 19398 19373 19480 19482
+ 1 19401
= 19402 19484
refl 19399
law 19486
subst 19485 19115 19105 19120 19487
subst 19403 19404 19374 19483 19488
* 19224 1
+ 59 19443
= 19490 19491
spec 79 9215 18249
spec 19492 18815 19493
subst 19372 19399 19374 19489 19494
subst 19372 19374 19229 19397 19495
refl 19369
law 19497
subst 19371 19363 19229 19496 19498
+ 1 19366
= 19367 19500
= 19365 1
* 51 11023
+ 244 19503
* 51 18777
+ 9117 19505
= 19506 1
+ 5 19503
+ 17 19505
= 19509 25
spec 56 11023 2726
refl 19508
law 19512
subst 19510 19503 11023 19511 19513
+ 1 19505
= 19506 19515
refl 19504
law 19517
subst 19516 244 5 11118 19518
subst 19507 19508 18815 19514 19519
* 51 25
+ 9117 55
= 19521 19522
spec 10941 5 10942
spec 19523 11023 19524
subst 19502 19504 18815 19520 19525
refl 19364
law 19527
subst 19501 19362 18815 19526 19528
subst 19368 19369 19230 19499 19529
* 19225 1
+ 55 19490
= 19531 19532
spec 9195 19221 9196
spec 19533 18815 19534
subst 19227 19364 19230 19530 19535
subst 19227 19230 19152 19361 19536
* 19222 523
* 19225 18752
= 19539 19531
refl 19538
law 19541
subst 19540 523 18815 19130 19542
* 1 18752
= 18753 19544
= 741 1
+ 19221 51
+ 19224 51
= 19548 1
+ 51 9215
+ 1 19550
+ 5 313
= 19552 8773
spec 34 1 2726
spec 33 51 19554
spec 19553 9215 19555
+ 9215 51
+ 1 19557
+ 10259 51
+ 5 19559
= 19560 8
+ 10259 1
+ 1 10259
= 19562 19563
spec 15 9215 2726
spec 19564 51 19565
refl 19558
law 19567
subst 19561 19557 19550 19566 19568
+ 19224 1
+ 5 19562
= 19570 19571
spec 22 9215 18125
spec 19572 51 19573
subst 19549 19558 19551 19569 19574
subst 19549 19551 19222 19556 19575
s 19221
= 1 19548
+ 19221 0
s 19579
+ 19224 0
s 19581
= 19582 193
add0 19221
law 19584
refl 19580
law 19586
subst 19583 19579 19221 19585 19587
addS 19221 0
law 19589
subst 19549 19580 19577 19588 19590
refl 19547
law 19592
subst 19578 19547 19577 19591 19593
= 741 193
= 643 1
* 3903 1
* 18311 5
= 19598 1
+ 55 335
+ 244 18952
= 19601 1
+ 1 335
+ 5 18952
= 19604 8
spec 19124 1 19125
refl 19603
law 19607
subst 19605 335 9215 19606 19608
+ 1 18952
= 19601 19610
refl 19600
law 19612
subst 19611 55 1 11512 19613
subst 19602 19603 19221 19609 19614
* 18311 1
+ 55 10763
= 19616 19617
spec 9195 112 9196
spec 19618 1 19619
subst 19599 19600 19221 19615 19620
= 643 64
refl 385
law 19623
subst 19622 380 3903 19098 19624
subst 19596 19597 19221 19621 19625
refl 522
law 19627
subst 19595 385 19221 19626 19628
subst 19546 19577 19547 19594 19629
subst 19546 19547 19222 19576 19630
refl 524
law 19632
subst 19545 522 19222 19631 19633
subst 19220 19538 19223 19543 19634
subst 19220 19223 19152 19537 19635
refl 525
law 19637
subst 19219 524 19152 19636 19638
subst 18755 19153 18765 19218 19639
subst 18755 18765 529 19148 19640
gen 19641
gen 19642
gen 19643
gen 19644
mp 534 18751 19645
intro 19646
imp 501 17578
all 19648
imp 19649 89
all 19650
imp 19651 89
imp 204 19652
all 19653
spec 19653 1 2726
spec 92 1 2726
mp 92 19655 19656
intro 19657
imp 384 17578
all 19659
imp 19660 89
all 19661
imp 19662 89
imp 234 19663
imp 19653 19664
all 19665
imp 1544 512
all 19667
imp 19668 89
all 19669
imp 19670 89
imp 97 19671
ind 19653
* 6 112
s 19674
* 19675 1
* 264 0
s 19677
= 19676 19678
imp 19679 89
all 19680
imp 19681 89
imp 1544 19682
all 19683
spec 19669 0 2726
spec 181 1 2726
imp 97 186
imp 262 19687
all 12560
spec 125 193 2726
spec 19689 0 19690
spec 19688 1 19691
mp 1544 19692 2726
mp 97 19693 6061
mp 180 19686 19694
intro 19695
dne 19696
intro 19697
gen 19698
mp 19684 19685 19699
intro 19700
intro 19701
mp 19672 19673 19702
spec 16841 5 16842
mp 102 19704 16844
mp 234 19705 2726
mp 204 2726 19706
* 16341 17
s 19708
= 17588 19709
imp 19710 89
all 19711
imp 19712 89
imp 7356 19713
all 19714
imp 19715 89
all 19716
imp 19717 89
* 462 5
= 19719 17767
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
* 592 5
= 19726 17778
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 3070 19733
imp 7151 19734
imp 16339 19735
imp 16332 19736
imp 15911 16389
imp 326 19738
all 19739
* 760 5
s 17803
= 19741 19742
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 234 19749
imp 6155 19750
imp 19740 19751
imp 16385 19752
all 19753
= 313 597
imp 19755 89
all 19756
imp 19757 89
= 59 765
imp 19759 89
all 19760
imp 19761 89
imp 445 19762
imp 326 19763
all 19764
* 793 5
* 15644 1
s 19767
= 19766 19768
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 234 19775
imp 457 19776
imp 19765 19777
imp 19758 19778
all 19779
all 19780
spec 478 112 2726
spec 19781 17 19782
spec 19754 17 19783
spec 19737 5 19784
mp 441 19785 2726
mp 453 19786 2726
spec 92 17 2726
mp 7095 19787 19788
mp 815 19789 2726
= 7 638
imp 19791 89
all 19792
imp 19793 89
* 17908 17
s 19795
= 17936 19796
imp 19797 89
all 19798
imp 19799 89
imp 19794 19800
all 19801
imp 19802 89
all 19803
imp 19804 89
= 7 848
imp 19806 89
all 19807
imp 19808 89
* 16594 1
* 16625 17
s 19811
= 19810 19812
imp 19813 89
all 19814
imp 19815 89
imp 19809 19816
all 19817
imp 19818 89
all 19819
imp 19820 89
* 127 19796
+ 19822 17
* 17908 19823
s 19824
= 17936 19825
imp 19826 89
all 19827
imp 19828 89
imp 19794 19829
all 19830
* 17 17767
+ 19832 1
spec 19819 19833 2726
* 793 1
= 19835 5
imp 19836 89
all 19837
imp 19838 89
s 18009
* 17637 19840
* 112 19840
+ 19842 5
* 16341 19843
s 19844
= 1 19825
* 17908 1
s 19847
* 127 19848
+ 19849 1
* 17908 19850
s 19851
* 17910 19848
= 19852 19853
* 16625 1
s 19855
* 5 19856
+ 19857 1
* 16625 19858
s 19859
* 16625 5
s 19861
* 19862 19856
= 19860 19863
all 19864
spec 489 16341 2726
spec 19865 112 19866
spec 19854 5 19867
refl 19845
law 19869
subst 19846 19845 19841 19868 19870
imp 6352 89
* 17910 19796
= 17936 19873
imp 19874 89
all 19875
imp 19876 89
* 16625 446
s 19878
= 19835 19879
imp 19880 89
all 19881
imp 19882 89
* 19879 5
= 19835 19884
imp 19885 89
all 19886
imp 19887 89
imp 19883 19888
= 17860 17
imp 19890 89
all 19891
imp 19892 89
= 17860 69
imp 19894 89
all 19895
imp 19896 89
imp 19893 19897
all 19898
* 193 590
s 19900
spec 346 19901 2726
spec 19899 17637 19902
spec 19889 19840 19903
= 7 446
imp 19905 89
all 19906
imp 19907 89
= 19810 19879
imp 19909 89
all 19910
imp 19911 89
imp 3803 19912
spec 19913 1 2726
spec 210 1 2726
spec 209 127 19915
spec 349 1 2726
spec 348 127 19917
mp 19794 19918 2726
mp 5368 19916 19919
mp 19872 19920 2726
mp 19908 19914 19921
mp 17940 19904 19922
mp 19877 2726 19923
intro 19924
* 16625 112
s 19926
* 19879 19927
= 19810 19928
imp 19929 89
all 19930
imp 19931 89
subst 4917 1 127 2726 5188
* 848 765
s 19934
* 19935 1
= 19936 5
imp 19937 89
all 19938
imp 19939 89
* 19840 17637
= 1 19873
* 17910 1
* 1 17910
= 19943 19944
spec 66 17637 2726
spec 19945 19840 19946
refl 19841
law 19948
subst 19942 19841 19941 19947 19949
* 15614 1
= 19951 19796
imp 19952 89
all 19953
imp 19954 89
= 19936 19927
imp 19956 89
all 19957
imp 19958 89
* 19927 5
= 19936 19960
imp 19961 89
all 19962
imp 19963 89
imp 19959 19964
* 1022 798
s 19966
* 19967 1
= 19968 17
imp 19969 89
all 19970
imp 19971 89
= 19968 69
imp 19973 89
all 19974
imp 19975 89
imp 19972 19976
all 19977
spec 346 15585 2726
spec 19978 19840 19979
spec 19965 17637 19980
* 15585 17
= 19982 19840
spec 19953 17 2726
mp 19983 19984 2726
intro 19985
mp 19955 19981 19986
subst 19940 19941 19841 19950 19987
subst 19932 127 1 19933 19988
mp 19877 2726 19989
intro 19990
mp 19872 19925 19991
intro 19992
dne 19993
subst 19839 19841 19845 19871 19994
intro 19995
gen 19996
mp 19831 19834 19997
intro 19998
mp 19821 2726 19999
intro 20000
gen 20001
mp 19722 2726 20002
intro 20003
dne 20004
mp 19805 2726 20005
intro 20006
gen 20007
mp 19725 19790 20008
intro 20009
dne 20010
mp 19718 2726 20011
intro 20012
gen 20013
mp 19651 19707 20014
intro 20015
dne 20016
intro 20017
intro 20018
gen 20019
mp 19666 19703 20020
mp 19654 19658 20021
intro 20022
intro 20023
gen 20024
gen 20025
mp 521 19647 20026
intro 20027
s 148
* 17 20029
+ 20030 5
* 112 20031
s 20032
= 20033 1
* 17 17
* 5 20035
* 1 20036
+ 11058 10960
+ 20037 20038
+ 51 20039
s 430
* 20041 20029
= 1 20042
= 20042 1
+ 51 10960
+ 51 11058
* 20045 20046
+ 51 11023
+ 51 10248
* 20048 20049
= 20050 1
+ 20037 10960
+ 20046 20052
* 5 18758
+ 20054 11023
+ 20049 20055
= 20056 1
+ 11058 20052
+ 51 20058
+ 10248 20055
+ 51 20060
= 20061 313
+ 20054 1
+ 10248 20063
+ 10248 1
+ 20054 20065
= 20064 20066
+ 10295 8
+ 10295 1
+ 5 20069
= 20068 20070
all 20071
spec 34 11058 2726
spec 20072 20037 20073
spec 20067 10960 20074
refl 20059
law 20076
subst 20062 20058 20039 20075 20077
+ 20049 1
+ 51 20065
= 20079 20080
spec 8775 11058 8776
spec 20081 20052 20082
subst 20057 20059 20040 20078 20083
* 51 20046
* 10960 20046
+ 20085 20086
* 51 20049
* 11023 20049
+ 20088 20089
= 20090 1
+ 20046 20086
+ 20049 20089
= 20093 20079
= 20089 1
+ 10960 20037
+ 11023 1
+ 1 11023
= 20097 20098
spec 15 10960 2726
spec 20099 20037 20100
* 10960 11058
+ 19048 20102
* 11023 51
* 11023 10248
+ 20104 20105
= 20106 1
+ 10960 20102
+ 11023 20105
= 20109 20097
= 20105 1
* 1 20035
* 5 20112
* 5 18757
* 17 20114
= 20115 1
* 64 20035
spec 11013 20035 11014
* 59 20035
* 69 18757
* 1 18757
= 20120 20121
refl 20119
law 20123
subst 20122 59 64 11061 20124
= 1 20120
spec 84 20035 11066
subst 20126 20119 20113 20127 20124
subst 20116 20119 20117 20125 20128
subst 20116 20117 20037 20118 20129
* 17 11058
* 5 20131
* 112 10248
* 17 20133
= 20134 70
= 20133 1
* 11058 17
* 10248 1
* 5 335
= 20138 20139
spec 85 17 10819
spec 20140 17 20141
* 70 17
* 148 112
= 20144 9215
spec 12674 1 12675
refl 20143
law 20147
subst 20145 70 11058 20146 20148
= 1 20144
spec 18988 1 18989
spec 10787 17 20151
subst 20150 20143 20131 20152 20148
subst 20136 20143 20137 20149 20153
subst 20136 20137 20112 20142 20154
refl 20132
law 20156
subst 20135 20131 20112 20155 20157
spec 12683 11058 12684
subst 20111 20132 20113 20158 20159
subst 20111 20113 20037 20130 20160
refl 20108
law 20162
subst 20110 20102 20037 20161 20163
+ 1 20105
= 20106 20165
spec 53 10960 2726
refl 20103
law 20168
subst 20166 19048 10960 20167 20169
subst 20107 20108 20096 20164 20170
* 11023 313
+ 20104 11026
= 20172 20173
* 18777 8
* 18777 5
+ 20176 18982
= 20175 20177
all 20178
spec 74 10960 2726
spec 20179 51 20180
spec 20174 11058 20181
subst 20095 20103 20096 20171 20182
subst 20095 20096 20052 20101 20183
refl 20092
law 20185
subst 20094 20086 20052 20184 20186
+ 1 20089
= 20090 20188
= 20088 1
* 51 51
* 51 11058
+ 20191 20192
* 51 10248
+ 20191 20194
= 20195 1
+ 51 20192
+ 51 20194
= 20198 313
spec 56 11058 2726
refl 20197
law 20201
subst 20199 20192 11058 20200 20202
+ 1 20194
= 20195 20204
spec 56 51 2726
refl 20193
law 20207
subst 20205 20191 51 20206 20208
subst 20196 20197 20046 20203 20209
* 51 313
+ 20191 55
= 20211 20212
spec 10941 51 10942
spec 20213 11058 20214
subst 20190 20193 20046 20210 20215
refl 20087
law 20217
subst 20189 20085 20046 20216 20218
subst 20091 20092 20053 20187 20219
* 20048 1
+ 55 11026
= 20221 20222
spec 9195 10960 9196
spec 20223 20046 20224
subst 20051 20087 20053 20220 20225
subst 20051 20053 20040 20084 20226
* 20045 480
* 20048 20029
= 20229 20221
= 20029 1
+ 11058 51
+ 1 10248
= 20065 20233
spec 15 11058 2726
spec 20234 51 20235
s 11058
+ 10248 51
= 1 20238
= 20238 1
+ 11058 0
s 20241
+ 10248 0
s 20243
= 20244 193
add0 11058
law 20246
refl 20242
law 20248
subst 20245 20241 11058 20247 20249
addS 11058 0
law 20251
subst 20240 20242 20237 20250 20252
refl 20232
law 20254
subst 20239 20232 20237 20253 20255
= 20029 193
refl 480
law 20258
subst 20257 70 11058 20146 20259
subst 20231 20237 20232 20256 20260
subst 20231 20232 20046 20236 20261
refl 20228
law 20263
subst 20230 480 20046 20262 20264
* 1 20029
= 20042 20266
= 20041 1
+ 10960 51
spec 20099 51 20100
s 10960
+ 11023 51
= 1 20272
= 20272 1
+ 10960 0
s 20275
+ 11023 0
s 20277
= 20278 193
add0 10960
law 20280
refl 20276
law 20282
subst 20279 20275 10960 20281 20283
addS 10960 0
law 20285
subst 20274 20276 20271 20284 20286
refl 20269
law 20288
subst 20273 20269 20271 20287 20289
= 20041 193
refl 485
law 20292
subst 20291 69 10960 12676 20293
subst 20268 20271 20269 20290 20294
subst 20268 20269 20045 20270 20295
refl 486
law 20297
subst 20267 485 20045 20296 20298
subst 20044 20228 20047 20265 20299
subst 20044 20047 20040 20227 20300
subst 20043 486 20040 20301 20298
+ 20039 51
+ 10248 11023
+ 20054 20304
+ 20305 51
= 20306 1
+ 51 20038
+ 20037 20308
+ 20054 313
+ 51 20063
= 20310 20311
* 17 18780
+ 20313 8
+ 20313 1
+ 5 20315
= 20314 20316
all 20317
spec 34 20037 2726
spec 20318 51 20319
spec 20312 20038 20320
+ 20038 51
+ 20037 20322
+ 20304 51
+ 20054 20324
= 20325 20063
= 20324 1
+ 11058 20045
+ 10248 313
= 20329 20080
spec 20072 51 20073
spec 20330 10960 20331
+ 11058 20269
+ 10248 20272
= 20334 20065
refl 20333
law 20336
subst 20335 20269 20045 20270 20337
+ 20304 1
+ 10248 20097
= 20339 20340
+ 10295 5
+ 20342 1
= 20343 20068
all 20344
spec 23 11058 2726
spec 20345 10960 20346
spec 20341 51 20347
subst 20327 20333 20328 20338 20348
subst 20327 20328 20308 20332 20349
refl 20323
law 20351
subst 20326 20322 20308 20350 20352
+ 20305 1
+ 20054 20339
= 20354 20355
+ 20313 5
+ 20357 1
= 20358 20314
all 20359
spec 23 20037 2726
spec 20360 20038 20361
spec 20356 51 20362
subst 20307 20323 20309 20353 20363
subst 20307 20309 20040 20321 20364
s 20039
= 1 20306
+ 20039 0
s 20368
+ 20305 0
s 20370
= 20371 193
add0 20039
law 20373
refl 20369
law 20375
subst 20372 20368 20039 20374 20376
addS 20039 0
law 20378
subst 20307 20369 20366 20377 20379
refl 20303
law 20381
subst 20367 20303 20366 20380 20382
= 20033 193
= 20032 1
* 1 10960
+ 20386 5
+ 1 20387
* 17 20388
* 5 11023
+ 20390 17
+ 5 20391
* 112 20392
= 20393 1
* 17 20387
+ 70 20395
* 112 20391
+ 148 20397
= 20398 1
+ 11058 20395
+ 10248 20397
= 20401 20065
= 20397 1
* 17 20386
+ 20404 69
* 112 20390
+ 20406 430
= 20407 1
+ 20037 69
+ 20054 430
= 20410 20063
refl 20409
law 20412
subst 20411 69 10960 12676 20413
+ 1 430
= 20407 20415
= 20406 1
* 17 10960
* 1 20418
* 5 19419
= 20420 59
= 19419 1
* 10960 17
spec 12683 17 12684
* 69 17
= 19425 9215
refl 20425
law 20427
subst 20426 69 10960 12676 20428
= 1 19425
* 430 1
* 112 70
= 20431 20432
spec 18988 5 18989
spec 20433 17 20434
subst 20430 20425 20418 20435 20428
subst 20422 20425 20423 20429 20436
subst 20422 20423 20036 20424 20437
refl 20419
law 20439
subst 20421 20418 20036 20438 20440
* 11058 10960
spec 20140 10960 20141
* 70 10960
* 148 11023
= 20445 18756
refl 20444
law 20447
subst 20446 70 11058 20146 20448
= 1 20445
spec 10787 10960 20151
subst 20450 20444 20404 20451 20448
subst 20417 20444 20442 20449 20452
subst 20417 20442 20419 20443 20453
subst 20417 20419 20037 20441 20454
refl 20405
law 20456
subst 20416 20404 20037 20455 20457
subst 20408 20409 20052 20414 20458
+ 20390 1
* 112 20460
+ 20406 335
= 20461 20462
spec 18955 20386 18956
spec 20463 5 20464
subst 20403 20405 20052 20459 20465
refl 20400
law 20467
subst 20402 20395 20052 20466 20468
+ 1 20397
= 20398 20470
refl 20396
law 20472
subst 20471 70 11058 20146 20473
subst 20399 20400 20058 20469 20474
spec 18955 1 18956
spec 11493 20387 20476
subst 20394 20396 20058 20475 20477
subst 20394 20058 20039 20075 20478
= 20032 335
= 20031 1
+ 20387 1
+ 20391 5
= 20483 1
+ 20386 13
+ 20390 8
+ 5 20460
= 20486 20487
* 17 18777
+ 20489 8
+ 20489 1
+ 5 20491
= 20490 20492
all 20493
spec 34 20386 2726
spec 20494 1 20495
spec 20488 5 20496
+ 20386 8
+ 20390 18
= 20499 20460
refl 20498
law 20501
subst 20500 8 13 18363 20502
+ 20391 1
+ 20390 25
= 20504 20505
+ 20489 5
+ 20507 1
= 20508 20490
all 20509
spec 23 20386 2726
spec 20510 5 20511
spec 20506 1 20512
subst 20484 20498 20485 20503 20513
subst 20484 20485 20388 20497 20514
= 20031 13
= 20030 1
* 5 20046
* 17 20049
= 20519 1
+ 5 20386
spec 17551 20386 17552
* 5 11058
+ 7792 20523
* 17 10248
+ 18178 20525
= 20526 1
+ 5 20523
+ 17 20525
= 20529 25
= 20525 1
* 64 17
spec 11013 17 11014
* 59 17
* 69 112
= 20535 9215
refl 20534
law 20537
subst 20536 59 64 11061 20538
= 1 20535
spec 84 17 11066
subst 20540 20534 20523 20541 20538
subst 20531 20534 20532 20539 20542
subst 20531 20532 20386 20533 20543
refl 20528
law 20545
subst 20530 20523 20386 20544 20546
+ 1 20525
= 20526 20548
refl 20524
law 20550
subst 20549 7792 5 18196 20551
subst 20527 20528 20521 20547 20552
spec 18203 11058 18204
subst 20520 20524 20521 20553 20554
subst 20520 20521 20387 20522 20555
= 20030 70
refl 481
law 20558
subst 20557 480 20046 20262 20559
subst 20517 20518 20387 20556 20560
refl 482
law 20562
subst 20516 481 20387 20561 20563
subst 20481 20482 20388 20515 20564
refl 483
law 20566
subst 20480 482 20388 20565 20567
subst 20385 20389 20039 20479 20568
refl 484
law 20570
subst 20384 483 20039 20569 20571
subst 20034 20366 20303 20383 20572
subst 20034 20303 20040 20365 20573
subst 20034 20040 486 20302 20574
gen 20575
gen 20576
gen 20577
mp 490 20028 20578
intro 20579
* 14975 5
* 15585 1
s 20582
= 20581 20583
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
= 58 446
imp 20591 89
all 20592
spec 16338 193 2726
spec 317 1 2726
mp 317 20594 20595
imp 710 186
imp 16202 20597
spec 19689 17 19690
spec 20598 112 20599
+ 193 5
= 20601 17
spec 499 5 2726
+ 6 17
= 20604 1
+ 51 13
+ 168 5
= 1 20607
= 20607 1
+ 3901 5
= 20610 1
+ 51 18
= 20612 313
refl 8773
law 20614
subst 20613 8 13 18363 20615
+ 3901 1
+ 51 25
= 20617 20618
spec 8775 5 8776
spec 20619 1 20620
subst 20611 8773 20606 20616 20621
= 20607 13
= 168 1
+ 5 51
spec 17551 51 17552
= 1 3925
= 3925 1
s 7531
= 3934 193
refl 20629
law 20631
subst 20630 7531 5 7787 20632
addS 5 0
law 20634
subst 20628 20629 6 20633 20635
refl 20625
law 20637
subst 20627 20625 6 20636 20638
subst 20624 20625 8771 20626 20639
refl 7
law 20641
subst 20623 6 8771 20640 20642
subst 20609 8772 20606 20622 20643
subst 20608 7 20606 20644 20642
+ 313 5
spec 8775 1 8776
spec 8774 5 20647
= 20604 42
= 6 1
+ 1 51
spec 15 1 2726
spec 14 51 20652
= 1 20625
= 20625 1
+ 1 0
s 20656
= 20629 193
add0 1
law 20659
refl 20657
law 20661
subst 20658 20656 1 20660 20662
addS 1 0
law 20664
subst 20655 20657 193 20663 20665
refl 20651
law 20667
subst 20654 20651 193 20666 20668
subst 20650 20651 313 20653 20669
refl 20601
law 20671
subst 20649 193 313 20670 20672
subst 20605 20646 20606 20648 20673
subst 20605 20606 7 20645 20674
subst 20605 7 17 2726 20675
mp 20602 20603 20676
intro 20677
mp 501 20600 20678
mp 1311 20679 2726
mp 3070 20596 20680
* 16480 5
s 19951
= 20682 20683
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
* 14975 1
* 14974 14974
* 14974 20692
s 20693
= 20691 20694
imp 20695 89
all 20696
= 313 14974
imp 20698 89
all 20699
imp 20700 89
spec 428 458 2726
spec 13966 446 13967
mp 13956 20703 13969
mp 16385 20704 2726
mp 20701 20702 20705
* 638 765
s 20707
* 20708 5
s 19936
= 20709 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
all 20715
imp 20716 89
* 636 17
* 636 16479
* 20718 20719
+ 20720 5
* 16480 20721
= 20722 20683
imp 20723 89
all 20724
imp 20725 89
* 380 14974
* 13498 20727
+ 20728 1
spec 20715 20729 2726
* 14975 20729
* 15585 20728
s 20732
= 20731 20733
spec 20724 20728 2726
= 20722 1
* 14975 20728
+ 20737 20691
* 16480 20720
+ 20739 20682
= 20740 1
+ 20737 20694
* 16479 16479
* 16479 20743
s 20744
+ 20739 20745
= 20746 1
* 591 20728
s 20748
+ 20737 20749
* 15523 20720
s 20751
+ 20739 20752
= 20753 1
+ 14975 591
* 20755 20728
s 20756
+ 16480 15523
* 20758 20720
s 20759
* 1 20720
s 20761
= 20760 20762
= 1 15614
= 15614 1
+ 380 168
* 20766 590
s 20767
+ 636 380
* 20769 597
s 20770
= 20771 1
+ 14974 591
s 20773
= 1 20758
+ 16480 1
+ 16479 1
s 20777
= 20776 20778
spec 11 14974 2726
spec 20779 591 20780
refl 20755
law 20782
subst 20775 20755 20774 20781 20783
= 20771 193
* 20769 1
+ 646 385
= 20786 20787
+ 638 5
* 20789 1
+ 7928 59
= 20790 20791
all 20792
spec 80 380 2726
spec 20793 168 20794
spec 20788 590 20795
refl 20768
law 20797
subst 20785 20767 20773 20796 20798
subst 20772 20774 20755 20784 20799
s 9150
= 15614 20801
s 1628
= 1 20769
addS 380 17
law 20805
refl 20766
law 20807
subst 20804 20766 20803 20806 20808
= 638 193
+ 636 112
= 1 20811
refl 1628
law 20813
subst 20812 1628 127 2726 20814
refl 636
law 20816
subst 20810 127 1628 20815 20817
subst 18332 20803 20766 20809 20818
refl 15585
law 20820
subst 20802 636 20766 20819 20821
subst 20765 20768 20755 20800 20822
subst 20764 15585 20755 20823 20821
refl 20757
law 20825
subst 20763 20755 15585 20824 20826
+ 20737 20748
s 20828
+ 20739 20751
s 20830
= 20831 193
= 1 20759
* 20758 1
* 16480 1
* 15523 1
+ 20835 20836
= 20834 20837
+ 20708 5
* 20839 1
* 20708 1
+ 20841 59
= 20840 20842
all 20843
spec 80 14975 2726
spec 20844 591 20845
spec 20838 20728 20846
refl 20756
law 20848
subst 20833 20756 20828 20847 20849
refl 20829
law 20851
subst 20832 20828 20756 20850 20852
addS 20737 20748
law 20854
subst 20754 20829 20757 20853 20855
subst 20754 20757 20733 20827 20856
+ 20739 193
= 20746 20858
= 1 20751
= 20751 1
* 168 13498
* 590 20727
* 20862 20863
* 597 20719
* 1 20865
= 20866 20744
* 380 20718
= 1 20868
= 20868 1
* 380 278
* 636 14739
= 20872 646
refl 20871
law 20874
subst 20873 278 590 2726 20875
+ 20390 10248
+ 10960 20877
+ 5 20878
= 1 20872
= 20872 1
+ 5 10960
* 3903 20882
* 18311 18760
= 20884 1
+ 20882 20877
+ 18760 1
+ 17 20097
= 20887 20888
spec 18084 10960 18085
spec 20889 20877 20890
* 51 20882
* 112 20882
+ 20892 20893
* 51 18760
* 127 18760
+ 20895 20896
= 20897 1
+ 20882 20893
+ 18760 20896
= 20900 20887
= 20896 1
+ 10248 20390
+ 1 10295
= 20069 20904
spec 15 10248 2726
spec 20905 20390 20906
* 112 10960
+ 148 20908
* 127 11023
+ 146 20910
= 20911 1
+ 10248 20908
+ 10295 20910
= 20914 20069
= 20910 1
* 5 430
* 17 13227
= 20918 70
refl 20917
law 20920
subst 20919 430 11023 19126 20921
* 10248 17
* 10295 1
* 17 10763
= 20924 20925
spec 10788 112 10789
spec 20926 17 20927
* 148 17
* 146 112
= 20930 9215
refl 20929
law 20932
subst 20931 148 10248 19458 20933
= 1 20930
* 146 1
* 127 70
= 20936 20937
spec 10748 5 10749
spec 20938 17 20939
subst 20935 20929 20908 20940 20933
subst 20916 20929 20923 20934 20941
subst 20916 20923 20917 20928 20942
subst 20916 20917 20390 20922 20943
refl 20913
law 20945
subst 20915 20908 20390 20944 20946
+ 1 20910
= 20911 20948
refl 20909
law 20950
subst 20949 148 10248 19458 20951
subst 20912 20913 20903 20947 20952
* 127 25
+ 146 10763
= 20954 20955
* 446 8
+ 10744 10822
= 20957 20958
all 20959
spec 74 112 2726
spec 20960 5 20961
spec 20956 10960 20962
subst 20902 20909 20903 20953 20963
subst 20902 20903 20877 20907 20964
refl 20899
law 20966
subst 20901 20893 20877 20965 20967
+ 1 20896
= 20897 20969
= 20895 1
* 51 10960
+ 244 20972
+ 9117 19503
= 20974 1
+ 5 20972
+ 17 19503
= 20977 25
spec 56 10960 2726
refl 20976
law 20980
subst 20978 20972 10960 20979 20981
+ 1 19503
= 20974 20983
refl 20973
law 20985
subst 20984 244 5 11118 20986
subst 20975 20976 20882 20982 20987
spec 19523 10960 19524
subst 20971 20973 20882 20988 20989
refl 20894
law 20991
subst 20970 20892 20882 20990 20992
subst 20898 20899 20886 20968 20993
spec 19618 20882 19619
subst 20885 20894 20886 20994 20995
subst 20885 20886 20879 20891 20996
* 3903 278
* 18311 14739
= 20999 19616
= 14739 1
* 3901 5
* 3903 17
= 21003 1
+ 244 69
+ 9117 430
= 21006 1
+ 5 69
+ 17 430
= 21009 25
refl 21008
law 21011
subst 21010 69 10960 12676 21012
= 21006 20415
refl 21005
law 21015
subst 21014 244 5 11118 21016
subst 21007 21008 20882 21013 21017
= 19597 19600
spec 9195 17 9196
spec 21019 5 21020
subst 21004 21005 20882 21018 21021
= 14739 11058
refl 278
law 21024
subst 21023 168 3901 3948 21025
subst 21001 21002 20882 21022 21026
refl 20998
law 21028
subst 21000 278 20882 21027 21029
* 1 14739
= 20872 21031
subst 21032 380 3903 19098 20875
subst 20881 20998 20883 21030 21033
subst 20881 20883 20879 20997 21034
subst 20880 20871 20879 21035 20875
+ 5 10248
* 3901 21037
+ 17 10295
* 3903 21039
= 21040 1
+ 10960 20390
+ 21037 21042
+ 11023 20489
+ 21039 21044
= 21045 1
+ 10248 21042
+ 5 21047
+ 10295 21044
+ 17 21049
= 21050 25
= 21049 1
+ 10960 20903
+ 10295 20489
+ 11023 21054
= 21055 20097
refl 21053
law 21057
subst 21056 20903 20877 20907 21058
+ 10295 20097
+ 11023 20069
= 21060 21061
+ 10250 8
+ 10250 1
+ 5 21064
= 21063 21065
all 21066
spec 34 10248 2726
spec 21067 10960 21068
spec 21062 20390 21069
subst 21052 21053 20878 21059 21070
refl 21048
law 21072
subst 21051 21047 20878 21071 21073
+ 21039 1
+ 17 20069
= 21075 21076
spec 18084 10248 18085
spec 21077 21042 21078
subst 21046 21048 20879 21074 21079
* 51 21037
* 17 21037
+ 21081 21082
* 51 21039
* 112 21039
+ 21084 21085
= 21086 1
+ 21037 21082
+ 21039 21085
= 21089 21075
= 21085 1
+ 69 20525
* 112 10295
+ 430 21093
= 21094 1
+ 10960 20525
+ 11023 21093
= 21097 20097
= 21093 1
* 10960 112
spec 12683 112 12684
* 430 127
= 21102 10864
refl 20535
law 21104
subst 21103 69 10960 12676 21105
= 1 21102
spec 20433 112 20434
subst 21107 20535 20525 21108 21105
subst 21099 20535 21100 21106 21109
subst 21099 21100 20390 21101 21110
refl 21096
law 21112
subst 21098 20525 20390 21111 21113
+ 1 21093
= 21094 21115
refl 21092
law 21117
subst 21116 69 10960 12676 21118
subst 21095 21096 21042 21114 21119
* 112 25
+ 430 335
= 21121 21122
spec 18955 5 18956
spec 21123 10248 21124
subst 21091 21092 21042 21120 21125
refl 21088
law 21127
subst 21090 21082 21042 21126 21128
+ 1 21085
= 21086 21130
= 21084 1
+ 244 20194
* 51 10295
+ 9117 21134
= 21135 1
+ 5 20194
+ 17 21134
= 21138 25
spec 56 10248 2726
refl 21137
law 21141
subst 21139 20194 10248 21140 21142
+ 1 21134
= 21135 21144
refl 21133
law 21146
subst 21145 244 5 11118 21147
subst 21136 21137 21037 21143 21148
spec 19523 10248 19524
subst 21132 21133 21037 21149 21150
refl 21083
law 21152
subst 21131 21081 21037 21151 21153
subst 21087 21088 21043 21129 21154
spec 21019 21037 21020
subst 21041 21083 21043 21155 21156
subst 21041 21043 20879 21080 21157
* 3901 13498
* 3903 20718
= 21160 19597
= 20718 1
* 3903 5
* 18311 17
= 21164 1
+ 244 148
+ 9117 146
= 21167 1
+ 5 148
+ 17 146
= 21170 25
refl 21169
law 21172
subst 21171 148 10248 19458 21173
+ 1 146
= 21167 21175
refl 21166
law 21177
subst 21176 244 5 11118 21178
subst 21168 21169 21037 21174 21179
spec 19618 5 19619
subst 21165 21166 21037 21180 21181
= 20718 11058
refl 13498
law 21184
subst 21183 380 3903 19098 21185
subst 21162 21163 21037 21182 21186
refl 21159
law 21188
subst 21161 13498 21037 21187 21189
* 1 20718
= 20868 21191
refl 20862
law 21193
subst 21192 168 3901 3948 21194
subst 20870 21159 21038 21190 21195
subst 20870 21038 20879 21158 21196
subst 20870 20879 20871 21036 21197
subst 20870 20871 14974 20876 21198
subst 20869 20862 14974 21199 21194
* 16479 1
= 21201 20744
= 1 20865
= 20865 1
* 590 380
* 21205 14974
* 597 636
* 21207 16479
* 1 16479
= 21208 21209
spec 9151 380 9152
refl 21206
law 21212
subst 21210 21205 14974 21211 21213
= 1 21208
* 21207 1
* 597 646
= 21216 21217
spec 11232 380 11233
spec 21218 14974 21219
subst 21215 21206 20863 21220 21213
subst 21204 21206 20692 21214 21221
refl 20863
law 21223
subst 21203 20863 20692 21222 21224
refl 20693
law 21226
subst 21202 20692 20863 21225 21227
subst 20867 14974 20862 21200 21228
* 20718 1
* 15523 21230
* 20868 9149
= 21231 21232
* 15569 59
* 643 11343
= 21234 21235
all 21236
* 9090 59
* 952 70
= 21238 21239
all 21240
all 21241
spec 436 168 2726
spec 21242 590 21243
spec 21237 13498 21244
spec 21233 20727 21245
subst 20861 20864 20693 21229 21246
refl 20748
law 21248
subst 20860 20748 20693 21247 21249
refl 20742
law 21251
subst 20859 20693 20748 21250 21252
subst 20747 20750 20733 20857 21253
+ 20739 1
= 20740 21255
refl 20738
law 21257
subst 21256 20691 20694 2726 21258
subst 20741 20742 20733 21254 21259
+ 20720 1
* 16480 21261
+ 20739 20835
= 21262 21263
* 20708 8
+ 20709 20841
= 21265 21266
all 21267
spec 74 14975 2726
spec 21268 20728 21269
spec 21264 1 21270
subst 20736 20738 20733 21260 21271
mp 20734 20735 21272
intro 21273
mp 20726 20730 21274
intro 21275
mp 20717 2726 21276
intro 21277
gen 21278
mp 20697 20706 21279
intro 21280
dne 21281
mp 20690 2726 21282
intro 21283
gen 21284
mp 20593 20681 21285
intro 21286
dne 21287
mp 20590 2726 21288
intro 21289
gen 21290
mp 233 2726 21291
intro 21292
dne 21293
intro 21294
intro 21295
intro 21296
intro 21297
gen 21298
gen 21299
gen 21300
gen 21301
mp 479 20580 21302
intro 21303
* 13227 69
= 21305 1
* 112 83
* 112 69
* 127 21308
= 21309 1
* 112 11012
* 146 148
= 1 21312
spec 20938 70 20939
refl 432
law 21315
subst 21313 432 21311 21314 21316
= 21309 10763
= 21308 1
* 17 148
= 1 21320
= 21320 1
= 21320 70
refl 11012
law 21324
subst 21323 70 11058 20146 21325
subst 21322 20523 20386 20544 21326
subst 21321 11012 20386 21327 21325
* 17 64
= 20908 1
* 1 69
= 20917 59
refl 21331
law 21333
subst 21332 69 10960 12676 21334
* 11058 5
spec 20140 5 20141
* 70 5
= 20929 11058
refl 21338
law 21340
subst 21339 70 11058 20146 21341
= 1 20929
spec 10787 5 20151
subst 21343 21338 21329 21344 21341
subst 21330 21338 21336 21342 21345
subst 21330 21336 21331 21337 21346
subst 21330 21331 20386 21335 21347
= 21308 335
refl 83
law 21350
subst 21349 59 64 11061 21351
subst 21319 21329 20386 21348 21352
subst 21319 20386 11012 21328 21353
refl 21307
law 21355
subst 21318 83 11012 21354 21356
subst 21310 21311 432 21317 21357
spec 19434 59 19435
subst 21306 21307 432 21358 21359
gen 21360
gen 21361
gen 21362
gen 21363
mp 437 21304 21364
intro 21365
spec 419 1 2726
mp 326 21367 2726
* 17 20035
s 21369
= 979 21370
imp 21371 89
all 21372
imp 21373 89
s 59
* 6 21375
= 21376 423
spec 21372 21375 2726
s 64
* 193 21379
* 1 1
* 1 21381
s 21382
= 21380 21383
subst 7086 5 193 2726 7342
* 6 5
s 21386
* 15211 21387
= 21388 1
+ 21381 21382
+ 21381 21390
+ 21381 21391
+ 1 21392
+ 1 21393
+ 1 21394
+ 51 21395
+ 51 21396
* 193 193
* 193 21398
s 21399
* 6 6
* 6 21401
s 21402
= 1 21403
= 21403 1
+ 21396 51
+ 421 422
+ 421 21407
+ 421 21408
+ 5 21409
+ 5 21410
+ 5 21411
+ 51 21412
+ 21413 51
= 21414 1
+ 21395 51
+ 51 21416
+ 21412 51
+ 51 21418
= 21419 313
= 21418 1
+ 51 21394
+ 1 21422
spec 19553 21394 19555
+ 21394 51
+ 1 21425
+ 21411 51
+ 5 21427
= 21428 8
= 21427 1
+ 51 21393
+ 1 21431
spec 19553 21393 19555
+ 21393 51
+ 1 21434
+ 21410 51
+ 5 21436
= 21437 8
= 21436 1
+ 51 21392
+ 1 21440
spec 19553 21392 19555
+ 21392 51
+ 1 21443
+ 21409 51
+ 5 21445
= 21446 8
= 21445 1
+ 51 21391
+ 21381 21449
+ 421 313
+ 421 1
+ 51 21452
= 21451 21453
+ 20035 8
+ 20035 1
+ 5 21456
= 21455 21457
all 21458
spec 34 21381 2726
spec 21459 51 21460
spec 21454 21391 21461
+ 21391 51
+ 21381 21463
+ 21408 51
+ 421 21465
= 21466 21452
= 21465 1
+ 51 21390
+ 21381 21469
spec 21454 21390 21461
+ 21390 51
+ 21381 21472
+ 21407 51
+ 421 21474
= 21475 21452
= 21474 1
+ 51 21382
+ 21381 21478
spec 21454 21382 21461
+ 21382 51
+ 21381 21481
+ 422 51
+ 421 21483
= 21484 21452
+ 422 1
+ 1 422
= 21486 21487
spec 15 21382 2726
spec 21488 51 21489
refl 21482
law 21491
subst 21485 21481 21478 21490 21492
+ 21407 1
+ 421 21486
= 21494 21495
+ 20035 5
+ 21497 1
= 21498 21455
all 21499
spec 23 21381 2726
spec 21500 21382 21501
spec 21496 51 21502
subst 21477 21482 21479 21493 21503
subst 21477 21479 21469 21480 21504
refl 21473
law 21506
subst 21476 21472 21469 21505 21507
+ 21408 1
+ 421 21494
= 21509 21510
spec 21500 21390 21501
spec 21511 51 21512
subst 21468 21473 21470 21508 21513
subst 21468 21470 21449 21471 21514
refl 21464
law 21516
subst 21467 21463 21449 21515 21517
+ 21409 1
+ 421 21509
= 21519 21520
spec 21500 21391 21501
spec 21521 51 21522
subst 21448 21464 21450 21518 21523
subst 21448 21450 21440 21462 21524
refl 21444
law 21526
subst 21447 21443 21440 21525 21527
+ 21410 1
+ 5 21519
= 21529 21530
spec 22 21392 18125
spec 21531 51 21532
subst 21439 21444 21441 21528 21533
subst 21439 21441 21431 21442 21534
refl 21435
law 21536
subst 21438 21434 21431 21535 21537
+ 21411 1
+ 5 21529
= 21539 21540
spec 22 21393 18125
spec 21541 51 21542
subst 21430 21435 21432 21538 21543
subst 21430 21432 21422 21433 21544
refl 21426
law 21546
subst 21429 21425 21422 21545 21547
+ 21412 1
+ 5 21539
= 21549 21550
spec 22 21394 18125
spec 21551 51 21552
subst 21421 21426 21423 21548 21553
subst 21421 21423 21396 21424 21554
refl 21417
law 21556
subst 21420 21416 21396 21555 21557
+ 21413 1
+ 51 21549
= 21559 21560
spec 8775 21395 8776
spec 21561 51 21562
subst 21415 21417 21397 21558 21563
s 21396
= 1 21414
+ 21396 0
s 21567
+ 21413 0
s 21569
= 21570 193
add0 21396
law 21572
refl 21568
law 21574
subst 21571 21567 21396 21573 21575
addS 21396 0
law 21577
subst 21415 21568 21565 21576 21578
refl 21406
law 21580
subst 21566 21406 21565 21579 21581
= 21403 193
= 21402 1
+ 1 21381
+ 1 21585
+ 51 21586
* 313 21587
+ 5 421
+ 5 21589
+ 51 21590
* 8771 21591
= 21592 1
+ 1 21391
+ 21587 21594
+ 5 21408
+ 21591 21596
= 21597 1
+ 21586 21594
+ 51 21599
+ 21590 21596
+ 51 21601
= 21602 313
= 21601 1
+ 21585 21594
+ 1 21605
+ 21589 21596
+ 5 21607
= 21608 8
= 21607 1
+ 21381 21594
+ 1 21611
+ 421 21596
+ 5 21613
= 21614 8
+ 421 8
+ 5 21452
= 21616 21617
spec 21459 1 21460
spec 21618 21391 21619
refl 21612
law 21621
subst 21615 21611 21393 21620 21622
+ 21589 1
= 21624 21617
spec 22 21381 18125
spec 21625 21594 21626
subst 21610 21612 21394 21623 21627
refl 21606
law 21629
subst 21609 21605 21394 21628 21630
+ 21590 1
+ 5 21624
= 21632 21633
spec 22 21585 18125
spec 21634 21594 21635
subst 21604 21606 21395 21631 21636
refl 21600
law 21638
subst 21603 21599 21395 21637 21639
+ 21591 1
+ 51 21632
= 21641 21642
spec 8775 21586 8776
spec 21643 21594 21644
subst 21598 21600 21396 21640 21645
* 51 21587
* 1 21587
+ 21647 21648
* 51 21591
* 5 21591
+ 21650 21651
= 21652 1
+ 21587 21648
+ 21591 21651
= 21655 21641
= 21651 1
* 1 21586
+ 52 21658
* 5 21590
+ 7792 21660
= 21661 1
+ 1 21658
+ 5 21660
= 21664 8
= 21660 1
* 1 21585
+ 21381 21667
* 5 21589
+ 421 21669
= 21670 21452
* 5 8
+ 421 59
= 21672 21673
spec 73 1 18224
spec 21674 21381 21675
refl 21668
law 21677
subst 21671 21667 21390 21676 21678
spec 21674 21585 21675
subst 21666 21668 21391 21679 21680
refl 21663
law 21682
subst 21665 21658 21391 21681 21683
+ 1 21660
= 21661 21685
refl 21659
law 21687
subst 21686 52 1 7795 21688
subst 21662 21663 21594 21684 21689
spec 18238 21586 18239
subst 21657 21659 21594 21690 21691
refl 21654
law 21693
subst 21656 21648 21594 21692 21694
+ 1 21651
= 21652 21696
= 21650 1
* 51 21586
+ 20191 21699
* 51 21590
+ 20191 21701
= 21702 1
+ 51 21699
+ 51 21701
= 21705 313
= 21701 1
* 51 21585
+ 55 21708
* 51 21589
+ 244 21710
= 21711 1
+ 1 21708
+ 5 21710
= 21714 8
= 21710 1
* 51 21381
+ 55 21717
* 51 421
+ 244 21719
= 21720 1
+ 1 21717
+ 5 21719
= 21723 8
spec 56 21381 2726
refl 21722
law 21726
subst 21724 21717 21381 21725 21727
+ 1 21719
= 21720 21729
refl 21718
law 21731
subst 21730 55 1 11512 21732
subst 21721 21722 21585 21728 21733
spec 10941 1 10942
spec 10940 21381 21735
subst 21716 21718 21585 21734 21736
refl 21713
law 21738
subst 21715 21708 21585 21737 21739
+ 1 21710
= 21711 21741
refl 21709
law 21743
subst 21742 55 1 11512 21744
subst 21712 21713 21586 21740 21745
spec 10940 21585 21735
subst 21707 21709 21586 21746 21747
refl 21704
law 21749
subst 21706 21699 21586 21748 21750
+ 1 21701
= 21702 21752
refl 21700
law 21754
subst 21753 20191 51 20206 21755
subst 21703 21704 21587 21751 21756
spec 20213 21586 20214
subst 21698 21700 21587 21757 21758
refl 21649
law 21760
subst 21697 21647 21587 21759 21761
subst 21653 21654 21595 21695 21762
spec 9195 1 9196
spec 9194 21587 21764
subst 21593 21649 21595 21763 21765
subst 21593 21595 21396 21646 21766
* 313 21398
* 8771 21401
= 21769 9192
= 21401 1
* 313 313
* 8771 8771
= 21773 1
+ 313 21585
spec 8774 21585 20647
* 1 313
+ 20211 21777
* 51 8771
* 5 8771
+ 21779 21780
= 21781 1
+ 313 21777
+ 8771 21780
= 21784 8772
= 21780 1
+ 52 21381
+ 7792 421
+ 1 421
= 21788 21789
refl 21787
law 21791
subst 21790 52 1 7795 21792
spec 18238 1 18239
subst 21786 21787 21585 21793 21794
refl 21783
law 21796
subst 21785 21777 21585 21795 21797
+ 1 21780
= 21781 21799
= 21779 1
+ 20191 244
= 21802 1
+ 51 55
+ 51 244
= 21805 313
refl 21804
law 21807
subst 21806 55 1 11512 21808
+ 1 244
= 21802 21810
refl 20212
law 21812
subst 21811 20191 51 20206 21813
subst 21803 21804 313 21809 21814
spec 20213 1 20214
subst 21801 20212 313 21815 21816
refl 21778
law 21818
subst 21800 20211 313 21817 21819
subst 21782 21783 21775 21798 21820
spec 9194 313 21764
subst 21774 21778 21775 21821 21822
subst 21774 21775 21587 21776 21823
* 313 193
* 8771 6
= 21826 9192
refl 21825
law 21828
subst 21827 193 313 20670 21829
* 1 6
= 21401 21831
refl 21398
law 21833
subst 21832 193 313 20670 21834
subst 21771 21825 21772 21830 21835
subst 21771 21772 21587 21824 21836
refl 21768
law 21838
subst 21770 21398 21587 21837 21839
* 1 21401
= 21402 21841
refl 21399
law 21843
subst 21842 193 313 20670 21844
subst 21584 21768 21588 21840 21845
subst 21584 21588 21396 21767 21846
refl 21400
law 21848
subst 21583 21399 21396 21847 21849
subst 21405 21565 21406 21582 21850
subst 21405 21406 21397 21564 21851
subst 21404 21400 21397 21852 21849
+ 51 313
+ 51 21585
* 21854 21855
+ 51 8771
+ 51 21589
* 21857 21858
= 21859 1
+ 1 21594
+ 51 21861
+ 21855 21862
+ 5 21596
+ 51 21864
+ 21858 21865
= 21866 1
+ 21585 21862
+ 51 21868
+ 21589 21865
+ 51 21870
= 21871 313
= 21870 1
+ 21381 21862
+ 1 21874
+ 421 21865
+ 5 21876
= 21877 8
= 21876 1
+ 21381 21861
+ 51 21880
+ 421 21864
+ 51 21882
= 21883 313
= 21882 1
spec 21618 21594 21619
subst 21885 21612 21394 21623 21886
refl 21881
law 21888
subst 21884 21880 21394 21887 21889
spec 21454 21861 21461
subst 21879 21881 21422 21890 21891
refl 21875
law 21893
subst 21878 21874 21422 21892 21894
spec 21625 21862 21626
subst 21873 21875 21423 21895 21896
subst 21873 21423 21396 21424 21897
refl 21869
law 21899
subst 21872 21868 21396 21898 21900
+ 21858 1
+ 51 21624
= 21902 21903
spec 8775 21585 8776
spec 21904 21862 21905
subst 21867 21869 21397 21901 21906
* 51 21855
* 313 21855
+ 21908 21909
* 51 21858
* 8771 21858
+ 21911 21912
= 21913 1
+ 21855 21909
+ 21858 21912
= 21916 21902
= 21912 1
+ 1 21390
+ 21855 21919
+ 5 21407
+ 21858 21921
= 21922 1
+ 21585 21919
+ 51 21924
+ 21589 21921
+ 51 21926
= 21927 313
= 21926 1
+ 21381 21919
+ 1 21930
+ 421 21921
+ 5 21932
= 21933 8
spec 21618 21390 21619
refl 21931
law 21936
subst 21934 21930 21594 21935 21937
spec 21625 21919 21626
subst 21929 21931 21861 21938 21939
refl 21925
law 21941
subst 21928 21924 21861 21940 21942
spec 21904 21919 21905
subst 21923 21925 21862 21943 21944
* 1 21855
+ 21908 21946
* 5 21858
+ 21911 21948
= 21949 1
+ 21855 21946
+ 21858 21948
= 21952 21902
= 21948 1
+ 52 21667
+ 7792 21669
= 21956 1
+ 1 21667
+ 5 21669
= 21959 8
refl 21958
law 21961
subst 21960 21667 21390 21676 21962
+ 1 21669
= 21956 21964
refl 21955
law 21966
subst 21965 52 1 7795 21967
subst 21957 21958 21919 21963 21968
spec 18238 21585 18239
subst 21954 21955 21919 21969 21970
refl 21951
law 21972
subst 21953 21946 21919 21971 21973
+ 1 21948
= 21949 21975
= 21911 1
+ 20191 21708
+ 20191 21710
= 21979 1
+ 51 21708
+ 51 21710
= 21982 313
refl 21981
law 21984
subst 21983 21708 21585 21737 21985
= 21979 21741
refl 21978
law 21988
subst 21987 20191 51 20206 21989
subst 21980 21981 21855 21986 21990
spec 20213 21585 20214
subst 21977 21978 21855 21991 21992
refl 21947
law 21994
subst 21976 21908 21855 21993 21995
subst 21950 21951 21920 21974 21996
spec 9194 21855 21764
subst 21918 21947 21920 21997 21998
subst 21918 21920 21862 21945 21999
refl 21915
law 22001
subst 21917 21909 21862 22000 22002
+ 1 21912
= 21913 22004
refl 21910
law 22006
subst 22005 21908 21855 21993 22007
subst 21914 21915 21863 22003 22008
* 21857 1
+ 55 9192
= 22010 22011
spec 9195 313 9196
spec 22012 21855 22013
subst 21860 21910 21863 22009 22014
subst 21860 21863 21397 21907 22015
* 193 1
s 22017
* 21854 22018
* 21857 21387
= 22020 22010
= 21387 1
+ 21585 51
+ 21589 51
= 22024 1
+ 51 21381
+ 1 22026
spec 19553 21381 19555
+ 21381 51
+ 1 22029
+ 421 51
+ 5 22031
= 22032 8
= 21452 21789
spec 15 21381 2726
spec 22034 51 22035
refl 22030
law 22037
subst 22033 22029 22026 22036 22038
spec 21625 51 21626
subst 22025 22030 22027 22039 22040
subst 22025 22027 21855 22028 22041
s 21585
= 1 22024
+ 21585 0
s 22045
+ 21589 0
s 22047
= 22048 193
add0 21585
law 22050
refl 22046
law 22052
subst 22049 22045 21585 22051 22053
addS 21585 0
law 22055
subst 22025 22046 22043 22054 22056
refl 22023
law 22058
subst 22044 22023 22043 22057 22059
= 21387 193
= 21386 1
* 313 1
* 8771 5
= 22064 1
+ 55 21381
+ 244 421
= 22067 21789
refl 22066
law 22069
subst 22068 55 1 11512 22070
spec 9194 1 21764
subst 22065 22066 21585 22071 22072
= 21386 64
refl 22017
law 22075
subst 22074 193 313 20670 22076
subst 22062 22063 21585 22073 22077
refl 22018
law 22079
subst 22061 22017 21585 22078 22080
subst 22022 22043 22023 22060 22081
subst 22022 22023 21855 22042 22082
refl 22019
law 22084
subst 22021 22018 21855 22083 22085
* 1 21387
= 21388 22087
s 193
= 15211 1
+ 313 51
+ 8771 51
= 22092 1
+ 51 20651
+ 51 20625
= 22095 313
refl 22094
law 22097
subst 22096 20651 313 20653 22098
spec 8774 51 20647
subst 22093 22094 21854 22099 22100
s 313
= 1 22092
+ 313 0
s 22104
+ 8771 0
s 22106
= 22107 193
add0 313
law 22109
refl 22105
law 22111
subst 22108 22104 313 22110 22112
addS 313 0
law 22114
subst 22093 22105 22102 22113 22115
refl 22091
law 22117
subst 22103 22091 22102 22116 22118
= 15211 193
refl 22089
law 22121
subst 22120 193 313 20670 22122
subst 22090 22102 22091 22119 22123
subst 22090 22091 21854 22101 22124
* 22089 22018
refl 22126
law 22127
subst 22088 22089 21854 22125 22128
subst 21389 22019 21856 22086 22129
subst 21389 21856 21397 22016 22130
subst 21389 21397 21400 21853 22131
subst 21384 193 5 21385 22132
mp 21377 21378 22133
intro 22134
mp 21374 2726 22135
intro 22136
gen 22137
mp 196 21368 22138
intro 22139
dne 22140
intro 22141
gen 22142
mp 429 21366 22143
intro 22144
spec 12592 1 12593
mp 326 22146 2726
mp 6055 22147 6097
intro 22148
mp 192 6109 22149
intro 22150
gen 22151
mp 420 22145 22152
intro 22153
imp 407 89
all 22155
= 16862 17
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
imp 691 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
* 193 5
spec 397 22167 2726
spec 22166 17 22168
imp 699 89
all 22170
imp 22171 89
spec 22170 1 2726
imp 16869 699
* 459 1
+ 22175 5
= 22176 590
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
imp 14704 22181
imp 22182 89
imp 22183 14713
all 22184
= 400 597
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
imp 268 22190
imp 22191 89
= 597 270
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
imp 268 22197
imp 22198 89
imp 22192 22199
all 22200
all 22201
spec 411 112 2726
spec 22202 17 22203
spec 22185 5 22204
spec 22174 1 22205
mp 407 22206 2726
mp 277 22173 22207
intro 22208
mp 22172 2726 22209
intro 22210
gen 22211
mp 22156 22169 22212
intro 22213
dne 22214
gen 22215
gen 22216
gen 22217
mp 418 22154 22218
intro 22219
mp 406 2726 17008
intro 22221
dne 22222
mp 268 2726 22223
mp 404 2726 2726
intro 22225
intro 22226
mp 406 2726 22227
intro 22228
dne 22229
spec 542 1 2726
= 1 17021
subst 22232 400 127 2726 17029
subst 13461 400 270 17030 22233
mp 271 22231 22234
intro 22235
mp 544 2726 22236
intro 22237
gen 22238
mp 403 22230 22239
intro 22240
dne 22241
mp 274 22224 22242
intro 22243
intro 22244
gen 22245
gen 22246
gen 22247
gen 22248
mp 412 22220 22249
intro 22250
= 386 168
imp 22252 89
all 22253
imp 22254 89
imp 22255 89
imp 384 22256
imp 22257 89
imp 22258 89
all 22259
imp 22260 89
imp 396 22261
all 22262
= 7 168
imp 22264 89
all 22265
imp 22266 89
+ 979 5
= 22268 0
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
imp 22267 22273
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
ind 396
+ 58 0
= 22280 0
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
imp 317 22285
imp 22286 89
spec 22276 0 2726
mp 317 2726 20595
* 193 0
+ 22290 0
= 22291 0
spec 22282 0 2726
* 6 0
+ 22294 0
= 22295 1
mul0 193
law 22297
add0 22290
law 22299
subst 22296 22290 0 22298 22300
mp 22292 22293 22301
intro 22302
mp 22284 22289 22303
intro 22304
mp 22287 22288 22305
intro 22306
mp 22278 22279 22307
+ 646 5
= 22309 380
imp 22310 89
all 22311
imp 22312 89
imp 22313 89
imp 7356 22314
imp 22315 89
imp 22316 89
all 22317
imp 22318 89
mp 390 2726 2726
intro 22320
intro 22321
mp 392 2726 22322
intro 22323
dne 22324
+ 7928 5
= 22326 636
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 19794 22331
imp 22332 89
imp 22333 89
all 22334
imp 22335 89
= 6 380
imp 22337 89
= 6572 636
imp 22339 89
all 22340
imp 22341 89
+ 646 168
= 22343 380
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
imp 22342 22348
imp 22349 89
spec 22334 6 2726
imp 20624 89
imp 22352 6632
imp 12558 22353
spec 210 6 2726
spec 22354 380 22355
mp 16219 22356 2726
mp 22338 22357 2726
mp 22342 2726 22358
+ 385 6
= 22360 168
spec 22345 1 2726
+ 643 168
= 22363 1
s 386
s 17051
= 22366 193
refl 22365
law 22368
subst 22367 386 17 2726 22369
addS 385 5
law 22371
subst 22364 22365 168 22370 22372
mp 22361 22362 22373
intro 22374
mp 22347 22359 22375
intro 22376
mp 22350 22351 22377
intro 22378
mp 22336 2726 22379
intro 22380
+ 646 0
= 22382 380
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
imp 13960 22387
imp 22388 89
spec 22334 0 2726
spec 317 112 2726
mp 13960 2726 22391
* 380 193
+ 22393 0
= 22394 168
spec 22384 193 2726
+ 17454 0
= 22397 1
+ 385 380
= 17299 1
+ 64 1
+ 64 168
= 22401 22402
= 1 636
= 1 168
refl 6
law 22406
subst 22405 6 380 2726 22407
refl 380
law 22409
subst 22404 380 6 22408 22410
+ 58 6
refl 22412
law 22413
subst 22403 6 380 22411 22414
subst 22400 22360 168 22373 22415
mulS 380 1
law 22417
add0 22393
law 22419
subst 22398 22393 22399 22418 22420
subst 22398 22399 168 22416 22421
mp 22395 22396 22422
intro 22423
mp 22386 22392 22424
intro 22425
mp 22389 22390 22426
intro 22427
mp 22336 2726 22428
intro 22429
mp 22338 22381 22430
intro 22431
dne 22432
mp 22336 2726 22433
intro 22434
gen 22435
mp 389 22325 22436
intro 22437
dne 22438
intro 22439
mp 392 2726 17190
intro 22441
dne 22442
mp 384 22440 22443
mp 22319 2726 22444
intro 22445
gen 22446
mp 395 2726 22447
intro 22448
dne 22449
intro 22450
gen 22451
mp 22263 22308 22452
gen 22453
mp 398 22251 22454
intro 22455
imp 6637 365
imp 326 22457
all 22458
imp 22459 369
imp 22460 89
imp 22461 89
imp 326 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 377 22467
all 22468
imp 6028 365
imp 326 22470
all 22471
imp 22472 200
imp 22473 89
imp 22474 89
imp 326 22475
imp 22476 89
imp 22477 89
all 22478
imp 22479 89
ind 377
= 59 168
imp 22482 89
all 22483
imp 22484 89
imp 6028 22485
imp 326 22486
all 22487
imp 102 89
imp 22488 22489
imp 22490 89
imp 22491 89
imp 317 22492
imp 22493 89
spec 22478 193 2726
= 313 0
imp 22496 89
all 22497
imp 22498 89
spec 181 0 2726
imp 108 326
imp 322 22501
all 22502
spec 125 51 2726
spec 22503 1 22504
spec 22502 0 22505
mp 326 22506 2726
mp 6028 22507 2726
mp 22499 22500 22508
intro 22509
dne 22510
intro 22511
intro 22512
gen 22513
mp 22488 2726 22514
mp 102 22515 16844
intro 22516
mp 22491 22289 22517
intro 22518
mp 22494 22495 22519
intro 22520
mp 22480 22481 22521
= 8 636
imp 22523 89
all 22524
imp 22525 89
imp 22526 365
imp 326 22527
all 22528
imp 710 89
imp 22529 22530
imp 22531 89
imp 22532 89
imp 326 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
* 5 168
= 313 22539
imp 22540 89
all 22541
imp 22542 89
* 17 380
= 59 22544
imp 22545 89
all 22546
imp 22547 89
imp 6637 22548
imp 326 22549
all 22550
= 113 22539
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 22551 22556
imp 22557 89
imp 22558 89
imp 22543 22559
imp 22560 89
spec 22536 21831 2726
= 313 168
imp 22563 89
all 22564
imp 22565 89
spec 333 1 2726
spec 332 6 22567
mp 326 22568 2726
spec 317 5 2726
mp 22566 22569 22570
mp 22543 2726 22571
imp 22405 89
= 70 112
imp 22574 89
all 22575
imp 22576 89
= 70 148
imp 22578 89
all 22579
imp 22580 89
imp 22577 22581
spec 346 1 2726
spec 345 5 22583
spec 22582 168 22584
imp 445 494
imp 326 22586
spec 22587 1 2726
mp 326 22588 2726
spec 348 17 19917
spec 209 168 19915
mp 6637 22591 2726
mp 22573 22592 2726
mp 384 22590 22593
mp 361 22589 22594
mp 365 22585 22595
mp 22548 2726 22596
intro 22597
= 64 22539
spec 22546 5 2726
= 11058 22544
subst 4917 1 168 2726 5188
* 1 380
= 385 22603
spec 66 168 2726
spec 22604 5 22605
subst 22601 168 1 22602 22606
mp 22599 22600 22607
intro 22608
mp 22548 2726 22609
intro 22610
mp 22573 22598 22611
intro 22612
dne 22613
intro 22614
intro 22615
gen 22616
mp 22551 2726 22617
= 8 22539
imp 22619 89
all 22620
imp 22621 89
spec 16013 1 16014
spec 17676 21831 22623
mp 121 22624 2726
spec 356 1 2726
spec 355 6 22626
mp 22566 22627 22570
mp 22622 22625 22628
mp 22555 22618 22629
intro 22630
mp 22558 22572 22631
intro 22632
mp 22561 22562 22633
intro 22634
intro 22635
mp 121 2726 2726
intro 22637
intro 22638
mp 370 2726 22639
intro 22640
dne 22641
mp 121 22636 22642
intro 22643
mp 368 2726 2726
intro 22645
intro 22646
mp 370 2726 22647
intro 22648
dne 22649
mp 368 22644 22650
intro 22651
mp 371 2726 2726
intro 22653
intro 22654
mp 373 2726 22655
intro 22656
dne 22657
mp 371 22652 22658
intro 22659
mp 373 2726 16180
intro 22661
dne 22662
mp 326 22660 22663
intro 22664
mp 374 22665 2726
mp 22538 2726 22666
intro 22667
gen 22668
mp 376 2726 22669
intro 22670
dne 22671
intro 22672
gen 22673
mp 22469 22522 22674
gen 22675
mp 379 22456 22676
intro 22677
+ 18178 1
= 22679 69
imp 22680 89
all 22681
imp 22682 89
= 25 18178
imp 22684 89
all 22685
imp 22686 89
= 113 18941
imp 22688 89
all 22689
imp 22690 89
+ 18941 1
= 22692 5
imp 22693 89
all 22694
imp 22695 89
imp 22696 121
imp 22691 22697
spec 17677 7792 17678
spec 22698 59 22699
= 5 7792
spec 2894 7792 2895
= 1 18178
refl 7792
law 22704
subst 22703 7792 5 18196 22705
mp 22701 22702 22706
mp 22687 22700 22707
= 22692 148
imp 22709 89
all 22710
imp 22711 89
imp 326 22712
imp 7095 22713
= 147 18952
imp 22715 89
all 22716
imp 22717 89
imp 108 22718
imp 7151 22719
all 22720
= 2355 112
imp 22722 89
all 22723
imp 22724 89
+ 9137 1
= 22726 148
imp 22727 89
all 22728
imp 22729 89
imp 108 22730
imp 22725 22731
all 22732
all 22733
spec 157 5 2726
spec 22734 5 22735
spec 22721 51 22736
spec 22714 1 22737
mp 7503 22738 16213
mp 326 22739 2726
mp 22683 22708 22740
intro 22741
gen 22742
gen 22743
mp 357 22678 22744
intro 22745
+ 3925 1
= 22747 20625
imp 22748 89
all 22749
imp 22750 89
= 3867 18
imp 22752 89
all 22753
imp 22754 89
imp 22755 3256
all 22756
spec 166 5 2726
spec 22757 1 22758
spec 164 51 22759
= 169 20625
imp 22761 89
all 22762
imp 22763 89
= 22747 168
imp 22765 89
all 22766
imp 22767 89
+ 3930 1
= 22769 380
imp 22770 89
all 22771
imp 22772 89
= 22769 5
imp 22774 89
all 22775
imp 22776 89
imp 12558 22777
imp 22773 22778
+ 18333 1
= 22780 17
imp 22781 89
all 22782
imp 22783 89
= 22780 5
imp 22785 89
all 22786
imp 22787 89
imp 108 22788
imp 22784 22789
all 22790
spec 125 20625 2726
spec 22791 6 22792
spec 22779 20651 22793
= 20625 6
imp 20628 22777
spec 110 20625 2726
spec 22796 6 22797
subst 22405 6 8771 20640 22407
subst 20628 8771 6 22799 20626
mp 22795 22798 22800
mp 22768 22794 22801
= 7 20625
imp 22803 89
all 22804
imp 22805 89
= 740 168
imp 22807 89
all 22808
imp 22809 89
imp 186 12558
imp 22810 22811
spec 12563 193 12564
spec 22812 20651 22813
mp 173 22814 2726
= 193 20651
imp 20650 186
spec 110 193 2726
spec 22817 20651 22818
subst 20654 20651 313 20653 20668
subst 20650 313 20651 22820 20670
mp 22816 22819 22821
mp 22806 22815 22822
mp 22764 22802 22823
mp 22751 22760 22824
intro 22825
gen 22826
gen 22827
mp 350 22746 22828
intro 22829
= 10763 430
imp 22831 89
all 22832
imp 22833 89
* 112 64
= 22835 69
spec 22832 64 2726
* 127 10960
= 22838 1
* 335 5
* 18952 17
= 22841 11058
refl 22840
law 22843
subst 22842 335 17 2726 22844
= 1 22841
spec 10748 1 10749
spec 18987 5 22847
subst 22846 22840 22835 22848 22844
subst 22839 22840 69 22845 22849
mp 22836 22837 22850
intro 22851
mp 22834 2726 22852
intro 22853
gen 22854
mp 338 2726 22855
intro 22856
dne 22857
intro 22858
gen 22859
gen 22860
gen 22861
mp 347 22830 22862
intro 22863
+ 20191 1
= 22865 69
imp 22866 89
all 22867
imp 22868 89
= 313 20191
imp 22870 89
all 22871
imp 22872 89
= 22865 5
imp 22874 89
all 22875
imp 22876 89
imp 22877 326
imp 22873 22878
spec 22503 20191 22504
spec 22879 59 22880
= 51 20191
= 51 1
imp 22883 326
spec 110 51 2726
spec 22884 20191 22885
= 1 20191
refl 20191
law 22888
subst 22887 20191 51 20206 22889
mp 22882 22886 22890
mp 22873 22881 22891
= 22865 148
imp 22893 89
all 22894
imp 22895 89
imp 326 22896
imp 571 22897
= 17726 18952
imp 22899 89
all 22900
imp 22901 89
imp 108 22902
imp 441 22903
all 22904
spec 17741 5 17742
spec 22905 51 22906
spec 22898 1 22907
mp 322 22908 2726
mp 326 22909 2726
mp 22869 22892 22910
intro 22911
intro 22912
gen 22913
gen 22914
mp 334 22864 22915
intro 22916
imp 97 317
spec 175 0 2726
spec 22918 1 22919
mp 97 22920 6061
gen 22921
mp 318 22917 22922
intro 22923
= 51 251
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 249 22929
imp 22930 89
= 51 270
imp 22932 89
all 22933
imp 22934 89
imp 22935 89
imp 268 22936
imp 22937 89
= 51 289
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
imp 287 22943
imp 22944 89
imp 22938 22945
imp 262 22946
all 22947
all 22948
imp 22931 89
imp 22949 22950
imp 22951 89
imp 22952 89
imp 22931 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
spec 310 51 2726
s 20191
= 243 22960
imp 22961 89
all 22962
imp 22963 89
* 1 22960
+ 22965 51
= 51 22966
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
imp 22964 22971
imp 22972 89
* 168 51
s 22974
= 7 22975
imp 22976 89
all 22977
imp 22978 89
* 1 22975
+ 22980 5
= 51 22981
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 22979 22986
imp 22987 89
* 281 51
s 22989
= 280 22990
imp 22991 89
all 22992
imp 22993 89
* 1 22990
+ 22995 278
= 51 22996
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
imp 22994 23001
imp 23002 89
imp 22988 23003
imp 262 23004
all 23005
all 23006
imp 22973 89
imp 23007 23008
imp 23009 89
imp 23010 89
imp 22973 23011
imp 23012 89
spec 22956 51 2726
+ 242 0
= 23015 22960
spec 22962 0 2726
= 23015 1
+ 51 51
= 1 22960
= 22960 1
= 1 23019
= 23019 1
+ 51 0
s 23024
= 23025 193
refl 23025
law 23027
subst 23026 23024 51 7364 23028
addS 51 0
law 23030
subst 23023 23025 242 23029 23031
refl 23019
law 23033
subst 23022 23019 242 23032 23034
= 22960 193
refl 22960
law 23037
subst 23036 20191 51 20206 23038
subst 23021 242 23019 23035 23039
subst 23020 22960 23019 23040 23038
+ 23019 0
add0 23019
law 23043
= 23015 20656
refl 23015
law 23046
subst 23045 242 23019 23035 23047
subst 23018 23042 23019 23044 23048
subst 23018 23019 22960 23041 23049
mp 23016 23017 23050
intro 23051
mp 22964 2726 23052
* 0 22960
+ 23054 51
= 51 23055
spec 22968 0 2726
= 1 23055
= 23055 1
+ 0 51
spec 3 51 2726
= 23055 20651
= 23054 1
* 0 23019
spec 49 23019 2726
= 23054 48
refl 23054
law 23067
subst 23066 22960 23019 23040 23068
subst 23063 23064 0 23065 23069
refl 23055
law 23071
subst 23062 23054 0 23070 23072
subst 23059 23060 51 23061 23073
subst 23058 23055 51 23074 23072
mp 23056 23057 23075
intro 23076
mp 22970 23053 23077
intro 23078
mp 22973 2726 23079
mp 23007 2726 16262
mp 22973 23081 23079
intro 23082
mp 23010 23080 23083
intro 23084
mp 23013 23014 23085
intro 23086
mp 22958 22959 23087
intro 23088
mp 312 22924 23089
intro 23090
mp 186 2726 17530
intro 23092
dne 23093
intro 23094
gen 23095
gen 23096
mp 241 23091 23097
intro 23098
imp 4917 89
spec 209 5 19915
imp 369 361
spec 206 5 2726
spec 23102 1 23103
mp 200 23104 2726
mp 204 23101 23105
subst 4917 1 5 2726 5188
mp 104 2896 23107
mp 108 2726 23108
intro 23109
mp 23100 23106 23110
intro 23111
gen 23112
gen 23113
mp 237 23099 23114
intro 23115
imp 117 89
= 221 220
* 112 193
= 220 23119
imp 23120 6678
imp 1311 23121
= 23119 221
= 112 5
imp 23123 23124
imp 3256 23125
all 23126
spec 226 5 2726
spec 23127 17 23128
spec 23122 1 23129
imp 22530 445
spec 206 17 2726
spec 23131 5 23132
mp 23117 23133 2726
mp 457 23130 23134
* 112 6
= 1 23136
refl 220
law 23138
subst 23137 220 221 2726 23139
mp 23118 23135 23140
subst 7086 5 17 23141 7342
mp 37 2726 23142
intro 23143
= 23119 220
imp 23145 6676
imp 132 23146
* 127 193
= 23148 221
= 127 5
imp 23149 23150
imp 3260 23151
all 23152
spec 226 17 2726
spec 23153 5 23154
spec 23147 1 23155
mp 117 23156 2726
mp 222 23157 2726
mp 37 2726 23158
intro 23159
mp 23117 23144 23160
intro 23161
dne 23162
intro 23163
gen 23164
gen 23165
gen 23166
mp 230 23116 23167
intro 23168
= 21831 0
= 127 128
= 1 2818
refl 3094
law 23173
subst 23172 3094 112 3096 23174
subst 23171 0 1 6097 23175
subst 12643 113 17 2726 23176
intro 23177
= 22401 0
= 11047 0
imp 23180 191
spec 218 64 2726
spec 23181 1 23182
+ 10960 5
= 23184 1
= 1 22539
mulS 1 5
law 23187
refl 21831
law 23189
subst 23186 21831 22401 23188 23190
subst 23185 21831 0 2726 23191
mp 23179 23183 23192
mp 191 23178 23193
intro 23194
+ 23136 21831
+ 23136 0
= 23196 23197
+ 1 22539
= 23199 20656
= 22539 0
imp 23200 23201
+ 1 22544
= 23203 13
= 22544 5
imp 23204 23205
all 23206
spec 46 21831 2726
spec 23207 0 23208
spec 23202 23136 23209
* 127 168
+ 23211 22539
= 23212 1
* 113 6
* 3250 168
= 23215 1
* 17 6
* 112 168
= 23218 1
+ 23211 0
= 1 23220
add0 23136
law 23222
refl 23197
law 23224
subst 23221 23197 23136 23223 23225
= 1 23211
refl 23136
law 23228
subst 23227 23136 23217 2726 23229
subst 23219 23136 23197 23226 23230
* 1 168
= 23215 23232
refl 23214
law 23234
subst 23233 113 17 2726 23235
subst 23216 23217 23197 23231 23236
+ 10248 112
+ 64 23238
+ 1 23239
= 1 23215
* 3926 8771
+ 5 127
* 23243 3901
= 23244 1
+ 1 64
+ 23246 23238
+ 20882 1
+ 5 11047
= 23248 23249
spec 22 64 18125
spec 23250 23238 23251
* 1 8771
* 112 8771
+ 23253 23254
* 5 3901
* 127 3901
+ 23256 23257
= 23258 1
+ 23246 23254
+ 20882 23257
= 23261 23248
= 23257 1
+ 112 10248
spec 4897 10248 4898
+ 18941 148
* 127 51
+ 23267 146
= 23268 1
+ 112 148
+ 127 146
= 23271 128
refl 23270
law 23273
subst 23272 148 10248 19458 23274
= 23268 21175
spec 53 112 2726
refl 23266
law 23278
subst 23276 18941 112 23277 23279
subst 23269 23270 23264 23275 23280
* 127 313
+ 23267 10763
= 23282 23283
spec 20960 51 20961
spec 23284 5 23285
subst 23263 23266 23264 23281 23286
subst 23263 23264 23238 23265 23287
refl 23260
law 23289
subst 23262 23254 23238 23288 23290
+ 1 23257
= 23258 23292
= 23256 1
+ 52 64
+ 7792 10960
+ 1 10960
= 23296 23297
refl 23295
law 23299
subst 23298 52 1 7795 23300
spec 18238 5 18239
subst 23294 23295 23246 23301 23302
refl 23255
law 23304
subst 23293 23253 23246 23303 23305
subst 23259 23260 23247 23291 23306
* 23243 1
+ 59 10763
= 23308 23309
spec 79 112 18249
spec 23310 8771 23311
subst 23245 23255 23247 23307 23312
subst 23245 23247 23240 23252 23313
* 3926 6
* 23243 168
= 23316 23308
refl 23315
law 23318
subst 23317 6 8771 20640 23319
subst 23233 113 3926 4899 23235
subst 23216 23315 23242 23320 23321
subst 23216 23242 23240 23314 23322
subst 23241 23214 23240 23323 23235
+ 23238 23246
+ 10295 127
+ 23326 20882
= 23327 1
+ 64 112
+ 1 23329
+ 10248 23330
+ 10960 127
+ 5 23332
+ 10295 23333
= 23334 1
+ 10248 23329
+ 1 23336
+ 10295 23332
+ 5 23338
= 23339 8
+ 10295 11047
+ 10960 20069
= 23341 23342
spec 21067 64 21068
spec 23343 112 23344
refl 23337
law 23346
subst 23340 23336 23239 23345 23347
spec 21067 1 21068
spec 20071 23329 23349
subst 23335 23337 23240 23348 23350
+ 112 23246
+ 10248 23352
+ 127 20882
+ 10295 23354
= 23355 20069
= 23354 1
+ 112 64
+ 1 23358
+ 127 10960
+ 5 23360
= 23361 8
spec 4897 64 4898
refl 23359
law 23364
subst 23362 23358 23329 23363 23365
spec 3847 64 18568
subst 23357 23359 23330 23366 23367
refl 23353
law 23369
subst 23356 23352 23330 23368 23370
+ 23326 1
+ 10295 128
= 23372 23373
+ 10250 5
+ 23375 1
= 23376 21063
all 23377
spec 23 10248 2726
spec 23378 112 23379
spec 23374 23246 23380
subst 23328 23353 23331 23371 23381
subst 23328 23331 23240 23351 23382
+ 23238 21831
+ 23326 22539
= 23385 23372
= 22539 1
= 22539 59
subst 23388 6 8771 20640 23190
subst 23387 23253 23246 23303 23389
refl 23384
law 23391
subst 23386 21831 23246 23390 23392
= 23212 23199
= 23211 1
= 23211 10763
subst 23396 6 8771 20640 23229
subst 23395 23254 23238 23288 23397
refl 23196
law 23399
subst 23394 23136 23238 23398 23400
subst 23213 23384 23325 23393 23401
subst 23213 23325 23240 23383 23402
subst 23213 23240 23214 23324 23403
subst 23213 23214 23197 23237 23404
mp 23198 23210 23405
mp 23170 23195 23406
mp 6676 2726 23407
intro 23408
gen 23409
mp 116 2726 23410
intro 23411
dne 23412
intro 23413
intro 23414
gen 23415
gen 23416
gen 23417
mp 227 23169 23418
intro 23419
+ 5 193
= 23421 0
= 193 0
imp 23422 23423
imp 217 23424
all 23425
= 20656 0
imp 23427 1434
ind 217
mp 23428 23429 12552
= 9 0
nz 8
law 23432
s 18
= 23434 1
+ 17 6
= 1 23436
addS 5 1
law 23438
refl 23421
law 23440
subst 23437 23421 9 23439 23441
subst 23435 23421 0 2726 23442
mp 23431 23433 23443
intro 23444
dne 23445
intro 23446
intro 23447
gen 23448
mp 23426 23430 23449
gen 23450
mp 219 23420 23451
intro 23452
spec 15192 1 15193
mp 108 23454 2726
mp 187 23455 2726
mp 186 12566 23456
mp 204 23457 2726
mp 7498 12554 23458
intro 23459
dne 23460
intro 23461
intro 23462
gen 23463
gen 23464
mp 215 23453 23465
intro 23466
spec 1303 1 2726
= 6749 1
= 1 133
refl 135
law 23471
subst 23470 135 17 2726 23472
subst 4020 17 135 23473 4894
= 6749 128
+ 51 3926
+ 112 193
+ 127 6
= 1 23478
= 23478 1
+ 127 8771
= 23481 1
+ 51 3250
= 23483 313
refl 3843
law 23485
subst 23484 113 3926 4899 23486
+ 127 313
+ 51 128
= 23488 23489
spec 18560 51 18561
spec 23490 1 23491
subst 23482 3843 23476 23487 23492
= 23478 128
refl 23477
law 23495
subst 23494 193 313 20670 23496
subst 23480 3842 23476 23493 23497
subst 23479 23477 23476 23498 23496
+ 3903 1
+ 18311 5
= 23501 1
+ 18311 1
= 23503 23489
spec 8775 112 8776
spec 23504 1 23505
subst 23502 3843 23476 23487 23506
= 6749 13
refl 740
law 23509
subst 23508 380 3903 19098 23510
subst 23469 23500 23476 23507 23511
subst 23469 23476 23477 23499 23512
subst 23475 193 5 21385 23513
subst 23469 135 17 23474 23514
mp 1264 23468 23515
intro 23516
mp 1305 2726 23517
intro 23518
gen 23519
mp 196 6110 23520
intro 23521
dne 23522
mp 1267 2726 23523
intro 23524
= 112 113
= 1 3094
refl 3933
law 23528
subst 23527 3933 17 3938 23529
subst 23526 0 1 6097 23530
subst 5469 25 5 2726 23531
mp 37 2726 23532
intro 23533
dne 23534
mp 1267 2726 23535
intro 23536
mp 192 23525 23537
intro 23538
dne 23539
mp 1267 2726 23540
intro 23541
gen 23542
mp 107 2726 23543
intro 23544
dne 23545
intro 23546
intro 23547
gen 23548
gen 23549
mp 211 23467 23550
intro 23551
imp 238 6581
all 23553
imp 206 23554
all 23555
imp 97 89
imp 23557 6028
all 23558
ind 206
mp 97 2726 6061
intro 23561
dne 23562
intro 23563
gen 23564
mp 23559 23560 23565
spec 175 1 2726
spec 174 17 23567
spec 23131 1 2726
= 637 6
imp 23570 89
all 23571
imp 23572 89
imp 710 23573
spec 175 17 2726
spec 23574 1 23575
mp 121 23576 2726
subst 6684 193 5 21385 23577
mp 1267 2726 23578
intro 23579
mp 369 23569 23580
mp 361 23568 23581
subst 22526 193 5 21385 23582
mp 5917 2726 23583
intro 23584
gen 23585
mp 196 6110 23586
intro 23587
dne 23588
mp 6581 2726 23589
intro 23590
spec 97 6 2726
subst 6637 0 1 6097 23592
mp 6581 2726 23593
intro 23594
mp 192 23591 23595
intro 23596
dne 23597
intro 23598
gen 23599
intro 23600
gen 23601
mp 23556 23566 23602
mp 207 23552 23603
intro 23604
imp 23423 89
= 6 193
imp 23607 89
all 23608
imp 23609 89
imp 23606 23610
imp 198 23611
all 23612
imp 1434 89
= 0 193
imp 23615 89
all 23616
imp 23617 89
imp 23614 23618
ind 198
mp 1434 2726 6064
intro 23621
dne 23622
intro 23623
mp 23619 23620 23624
= 193 193
spec 23608 1 2726
refl 193
law 23628
mp 23626 23627 23629
intro 23630
intro 23631
intro 23632
gen 23633
mp 23613 23625 23634
mp 199 23605 23635
intro 23636
spec 110 1 2726
spec 109 5 23638
subst 7086 5 1 2726 7342
mp 4917 23639 23640
mp 204 12567 23641
mp 7498 12554 23642
intro 23643
intro 23644
gen 23645
gen 23646
mp 190 23637 23647
intro 23648
nz 1
law 23650
= 23421 7531
+ 1 6
= 23653 20656
= 6 0
imp 23654 23655
+ 1 168
= 23657 13
= 168 5
imp 23658 23659
all 23660
spec 46 193 2726
spec 23661 0 23662
spec 23656 5 23663
= 23436 1
= 1 3933
refl 7531
law 23667
subst 23666 7531 5 7787 23668
subst 20609 5 7531 23669 2726
+ 17 8771
= 23671 1
+ 17 313
= 23673 20618
spec 18405 51 18406
spec 23674 1 23675
subst 23672 8773 20606 20616 23676
= 23436 25
subst 23678 193 313 20670 23441
subst 23665 19552 20606 23677 23679
subst 23665 20606 7 20645 23680
subst 23665 7 7531 23670 23681
mp 23652 23664 23682
mp 23423 23651 23683
mp 89 2726 23684
intro 23685
gen 23686
mp 179 2726 23687
intro 23688
dne 23689
intro 23690
gen 23691
mp 182 23649 23692
intro 23693
spec 22808 1 2726
+ 380 5
= 23696 193
= 1 135
refl 25
law 23699
subst 23698 25 5 2726 23700
subst 7086 5 25 23701 7342
= 23696 1
+ 51 42
s 25
s 135
= 1 23706
= 23706 1
+ 42 51
+ 5 112
+ 23710 51
= 23711 1
+ 1 3901
spec 19553 17 19555
+ 1 3925
+ 5 3930
= 23716 8
refl 23715
law 23718
subst 23717 3925 3901 3929 23719
+ 23710 1
= 23721 18403
spec 22 17 18125
spec 23722 51 23723
subst 23712 23715 23713 23720 23724
subst 23712 23713 23704 23714 23725
s 42
= 1 23711
+ 42 0
s 23729
+ 23710 0
s 23731
= 23732 193
add0 42
law 23734
refl 23730
law 23736
subst 23733 23729 42 23735 23737
addS 42 0
law 23739
subst 23712 23730 23727 23738 23740
refl 23709
law 23742
subst 23728 23709 23727 23741 23743
= 23706 193
spec 3927 1 3928
refl 23705
law 23747
subst 23745 25 42 23746 23748
subst 23708 23727 23709 23744 23749
subst 23708 23709 23704 23726 23750
subst 23707 23705 23704 23751 23748
+ 3903 5
= 23753 1
+ 51 135
= 23755 313
refl 20618
law 23757
subst 23756 25 42 23746 23758
= 23500 3843
spec 8775 17 8776
spec 23760 1 23761
subst 23754 20618 23704 23759 23762
= 23696 13
refl 169
law 23765
subst 23764 168 3901 3948 23766
subst 23703 20617 23704 23763 23767
subst 23703 23704 23705 23752 23768
subst 23697 25 5 23702 23769
mp 170 23695 23770
intro 23771
mp 22810 2726 23772
intro 23773
gen 23774
mp 107 2726 23775
intro 23776
dne 23777
intro 23778
gen 23779
gen 23780
mp 176 23694 23781
intro 23782
+ 113 5
= 23784 18
= 3867 113
= 3250 112
imp 23786 23787
= 15730 8
= 2121 5
imp 23789 23790
all 23791
spec 40 113 2726
spec 23792 17 23793
spec 23788 5 23794
+ 3250 17
= 23796 1
+ 1 23710
+ 133 5
= 1 23799
= 23799 1
+ 17 127
+ 23802 5
= 23803 1
+ 5 3926
spec 32 112 18421
+ 17 3250
= 23807 25
refl 18403
law 23809
subst 23808 113 3926 4899 23810
+ 23802 1
+ 17 128
= 23812 23813
spec 18084 112 18085
spec 23814 1 23815
subst 23804 18403 23805 23811 23816
subst 23804 23805 23798 23806 23817
= 23799 13
spec 4897 5 4898
refl 159
law 23821
subst 23819 135 23710 23820 23822
subst 23801 23721 23798 23818 23823
subst 23800 159 23798 23824 23822
+ 3926 5
+ 23243 17
= 23827 1
+ 1 135
+ 5 133
= 23830 8
refl 23829
law 23832
subst 23831 135 23710 23820 23833
+ 23243 1
= 23835 3846
spec 22 112 18125
spec 23836 5 23837
subst 23828 23829 23798 23834 23838
= 23796 42
refl 23784
law 23841
subst 23840 113 3926 4899 23842
subst 23797 23826 23798 23839 23843
subst 23797 23798 159 23825 23844
subst 23797 159 18 2726 23845
mp 23785 23795 23846
mp 114 4018 23847
intro 23848
mp 132 2726 23849
intro 23850
gen 23851
mp 162 2726 23852
intro 23853
dne 23854
intro 23855
gen 23856
gen 23857
gen 23858
mp 167 23783 23859
intro 23860
+ 10752 1
= 23862 146
imp 23863 89
all 23864
imp 23865 89
+ 10754 1
= 23867 10752
imp 23868 89
all 23869
imp 23870 89
+ 10248 10763
+ 10752 23872
= 23873 146
spec 23869 23872 2726
+ 10295 64
+ 10754 23876
= 23877 9215
= 1 17982
refl 553
law 23880
subst 23879 553 127 2726 23881
subst 13412 127 553 23882 13550
* 17982 5
+ 10295 23884
+ 10754 23885
* 17982 1
= 23886 23887
= 1 3250
refl 113
law 23890
subst 23889 113 17 2726 23891
subst 4020 17 113 23892 4894
= 23886 1
+ 10248 10250
+ 10813 23895
+ 64 23896
* 553 113
* 17982 3250
= 1 23899
= 23899 1
+ 5 446
* 23902 3926
+ 17 590
* 23904 23243
= 23905 1
+ 64 10248
+ 10813 10250
+ 23907 23908
+ 10960 10295
+ 10815 10267
+ 23910 23911
= 23912 1
+ 10248 23908
+ 64 23914
+ 10295 23911
+ 10960 23916
= 23917 11047
+ 10295 18056
+ 10815 20069
= 23919 23920
spec 21067 10813 21068
spec 23921 10250 23922
refl 23915
law 23924
subst 23918 23914 23896 23923 23925
+ 23910 1
= 23927 23342
spec 11975 10248 11976
spec 23928 23908 23929
subst 23913 23915 23897 23926 23930
* 5 3926
* 446 3926
+ 23932 23933
* 17 23243
* 590 23243
+ 23935 23936
= 23937 1
+ 23907 23933
+ 23910 23936
= 23940 23927
= 23936 1
+ 10822 10752
+ 10824 10754
= 23944 1
+ 10813 10752
+ 10815 10754
= 23947 18056
refl 23946
law 23949
subst 23948 10752 10250 10757 23950
+ 1 10754
= 23944 23952
refl 23943
law 23954
subst 23953 10822 10813 10828 23955
subst 23945 23946 23908 23951 23956
* 590 8
+ 10824 9159
= 23958 23959
spec 10903 1 10904
spec 23960 112 23961
subst 23942 23943 23908 23957 23962
refl 23939
law 23964
subst 23941 23933 23908 23963 23965
+ 1 23936
= 23937 23967
= 23935 1
+ 59 10248
+ 69 10295
= 23971 20904
refl 23970
law 23973
subst 23972 59 64 11061 23974
spec 72 112 11496
subst 23969 23970 23907 23975 23976
refl 23934
law 23978
subst 23968 23932 23907 23977 23979
subst 23938 23939 23909 23966 23980
* 23904 1
+ 70 9159
= 23982 23983
spec 11095 446 11096
spec 23984 3926 23985
subst 23906 23934 23909 23981 23986
subst 23906 23909 23897 23931 23987
* 23902 113
* 23904 3250
= 23990 23982
refl 23989
law 23992
subst 23991 113 3926 4899 23993
* 1 3250
= 23899 23995
spec 3858 5 3859
refl 23898
law 23998
subst 23996 553 23902 23997 23999
subst 23901 23989 23903 23994 24000
subst 23901 23903 23897 23988 24001
subst 23900 23898 23897 24002 23999
+ 10813 10248
+ 64 24004
+ 10250 24005
+ 10815 10295
+ 10960 24007
+ 10267 24008
= 24009 1
+ 10250 24004
+ 64 24011
+ 10267 24007
+ 10960 24013
= 24014 11047
= 24013 1
+ 10250 10248
+ 10813 24017
+ 10267 10295
+ 10815 24019
= 24020 18056
+ 10267 1
+ 1 10267
= 24022 24023
spec 15 10250 2726
spec 24024 10248 24025
refl 24018
law 24027
subst 24021 24017 23895 24026 24028
+ 10267 18056
+ 10815 24022
= 24030 24031
+ 10289 8
+ 10289 1
+ 5 24034
= 24033 24035
all 24036
spec 34 10250 2726
spec 24037 10813 24038
spec 24032 10248 24039
subst 24016 24018 23896 24029 24040
refl 24012
law 24042
subst 24015 24011 23896 24041 24043
+ 10267 11047
+ 10960 24022
= 24045 24046
spec 24037 64 24038
spec 24047 24004 24048
subst 24010 24012 23897 24044 24049
* 553 1
+ 10248 24051
+ 10250 24052
+ 10267 23885
= 24054 24022
= 23885 1
+ 64 10813
+ 10248 24057
+ 10960 10815
+ 10295 24059
= 24060 1
+ 10248 10813
+ 64 24062
+ 10295 10815
+ 10960 24064
= 24065 11047
spec 20905 10813 20906
refl 24063
law 24068
subst 24066 24062 24004 24067 24069
spec 23343 10813 23344
subst 24061 24063 24005 24070 24071
= 23885 20069
= 23884 1
* 23902 1
* 23904 5
= 24076 1
+ 59 10822
+ 69 10824
= 24079 1
+ 64 10822
+ 10960 10824
= 24082 11047
refl 24081
law 24084
subst 24083 10822 10813 10828 24085
= 24079 11510
refl 24078
law 24088
subst 24087 59 64 11061 24089
subst 24080 24081 24057 24086 24090
spec 23984 1 23985
subst 24077 24078 24057 24091 24092
= 23884 64
refl 24051
law 24095
subst 24094 553 23902 23997 24096
subst 24074 24075 24057 24093 24097
refl 24052
law 24099
subst 24073 24051 24057 24098 24100
subst 24056 24058 24005 24072 24101
refl 24053
law 24103
subst 24055 24052 24005 24102 24104
+ 1 23885
= 23886 24106
+ 10752 24052
refl 24108
law 24109
subst 24107 10752 10250 10757 24110
subst 23894 24053 24006 24105 24111
subst 23894 24006 23897 24050 24112
subst 23894 23897 23898 24003 24113
subst 23888 113 17 23893 24114
subst 23878 553 127 23883 24115
mp 23874 23875 24116
intro 24117
mp 23871 2726 24118
intro 24119
gen 24120
mp 116 2726 24121
intro 24122
dne 24123
mp 23866 2726 24124
intro 24125
gen 24126
mp 131 2726 24127
intro 24128
dne 24129
intro 24130
intro 24131
gen 24132
gen 24133
gen 24134
gen 24135
mp 158 23861 24136
intro 24137
+ 1177 1
= 24139 133
imp 24140 89
all 24141
imp 24142 89
+ 5679 1
= 24144 1177
imp 24145 89
all 24146
imp 24147 89
+ 1177 8
= 24149 133
spec 24146 8 2726
+ 5679 18
= 24152 3926
+ 17982 1
= 24152 24154
= 24152 1
+ 112 446
+ 5 24157
+ 1 24158
+ 553 113
+ 17982 3250
= 1 24161
= 24161 1
+ 23902 3926
+ 23904 23243
= 24165 1
+ 1 24157
+ 5 24167
spec 32 24157 18421
+ 446 3926
+ 5 24170
+ 590 23243
+ 17 24172
= 24173 25
= 24172 1
+ 1 1177
+ 5 5679
= 24177 8
spec 3858 112 3859
refl 24176
law 24180
subst 24178 1177 24157 24179 24181
+ 590 8
+ 5 1030
= 24183 24184
spec 3918 1 3919
spec 24185 112 24186
subst 24175 24176 24167 24182 24187
refl 24171
law 24189
subst 24174 24170 24167 24188 24190
+ 23904 1
+ 17 1030
= 24192 24193
spec 18084 446 18085
spec 24194 3926 24195
subst 24166 24171 24168 24191 24196
subst 24166 24168 24159 24169 24197
+ 23902 113
+ 23904 3250
= 24200 24192
refl 24199
law 24202
subst 24201 113 3926 4899 24203
+ 1 3250
= 24161 24205
refl 24160
law 24207
subst 24206 553 23902 23997 24208
subst 24163 24199 24164 24204 24209
subst 24163 24164 24159 24198 24210
subst 24162 24160 24159 24211 24208
+ 24157 13
+ 127 590
+ 24214 18134
= 24215 1
+ 1 23902
+ 112 24217
+ 5 23904
+ 127 24219
= 24220 1
+ 112 23902
+ 1 24222
+ 127 23904
+ 5 24224
= 24225 8
+ 127 25
= 24227 23813
spec 18560 5 18561
spec 24228 446 24229
refl 24223
law 24231
subst 24226 24222 24158 24230 24232
spec 3847 23902 18568
subst 24221 24223 24159 24233 24234
+ 446 13
+ 112 24236
+ 590 18134
+ 127 24238
= 24239 128
= 24238 1
+ 1 553
+ 5 17982
= 24243 8
refl 24242
law 24245
subst 24244 553 23902 23997 24246
spec 24185 5 24186
subst 24241 24242 24217 24247 24248
refl 24237
law 24250
subst 24240 24236 24217 24249 24251
+ 24214 1
+ 127 1030
= 24253 24254
+ 553 1
= 24256 18557
all 24257
spec 23 112 2726
spec 24258 446 24259
spec 24255 13 24260
subst 24216 24237 24218 24252 24261
subst 24216 24218 24159 24235 24262
+ 24157 8
+ 24214 18
= 24265 24253
refl 24264
law 24267
subst 24266 8 13 18363 24268
+ 1 18
= 24152 24270
refl 24149
law 24272
subst 24271 1177 24157 24179 24273
subst 24156 24264 24213 24269 24274
subst 24156 24213 24159 24263 24275
subst 24156 24159 24160 24212 24276
subst 24155 113 17 23893 24277
subst 24153 553 127 23883 24278
mp 24150 24151 24279
intro 24280
mp 24148 2726 24281
intro 24282
gen 24283
mp 116 2726 24284
intro 24285
dne 24286
mp 24143 2726 24287
intro 24288
gen 24289
mp 131 2726 24290
intro 24291
dne 24292
intro 24293
intro 24294
gen 24295
gen 24296
gen 24297
gen 24298
mp 145 24138 24299
intro 24300
= 3845 17
spec 22723 8 2726
+ 446 18
= 24304 1
= 24304 13
= 1 2121
subst 24307 3250 112 2726 15850
subst 6352 112 3250 24308 6354
+ 1 23243
+ 2121 5
= 1 24311
= 24311 1
+ 3832 5
= 24314 1
+ 5 4896
spec 32 127 18421
+ 17 553
= 24318 25
spec 11955 1 11956
refl 3846
law 24321
subst 24319 128 4896 24320 24322
+ 3832 1
+ 17 2355
= 24324 24325
spec 18084 127 18085
spec 24326 1 24327
subst 24315 3846 24316 24323 24328
subst 24315 24316 24310 24317 24329
= 24311 13
spec 11955 5 11956
refl 3867
law 24333
subst 24331 3250 23243 24332 24334
subst 24313 23835 24310 24330 24335
subst 24312 3867 24310 24336 24334
+ 127 13
+ 446 18134
= 24339 1
+ 5 2121
= 24341 8
refl 24205
law 24343
subst 24342 3250 23243 24332 24344
all 24185
spec 34 127 2726
spec 24346 1 24347
spec 18559 5 24348
subst 24340 24205 24310 24345 24349
= 24304 2355
refl 3845
law 24352
subst 24351 8 13 18363 24353
subst 24305 24338 24310 24350 24354
subst 24305 24310 3867 24337 24355
subst 24306 3250 112 24309 24356
subst 24305 113 17 23893 24357
mp 24302 24303 24358
intro 24359
mp 22725 2726 24360
intro 24361
gen 24362
mp 116 2726 24363
intro 24364
dne 24365
mp 3256 2726 24366
intro 24367
gen 24368
mp 116 2726 24369
intro 24370
dne 24371
intro 24372
intro 24373
gen 24374
gen 24375
gen 24376
mp 126 24301 24377
intro 24378
= 7531 1
spec 106 0 2726
= 3933 1
subst 24382 5 1 2726 7787
mp 24380 24381 24383
intro 24384
intro 24385
gen 24386
gen 24387
mp 111 24379 24388
intro 24389
= 20651 193
spec 100 51 2726
= 1 6
subst 24393 193 313 20670 23629
subst 20655 313 193 24394 20653
mp 24391 24392 24395
intro 24396
gen 24397
mp 103 24390 24398
intro 24399
spec 95 1 2726
spec 3 1 2726
mp 3 24401 24402
intro 24403
gen 24404
mp 98 24400 24405
intro 24406
= 20656 1
spec 90 0 2726
mp 24408 24409 20660
intro 24410
gen 24411
mp 93 24407 24412
intro 24413
* 69 193
* 17 221
= 24415 24416
imp 84 24417
all 24418
* 1 0
* 5 24420
= 1496 24421
ind 84
* 69 0
= 24424 1
* 5 0
* 17 0
= 24427 70
= 1 24426
mul0 1
law 24430
refl 24420
law 24432
subst 24429 24420 0 24431 24433
refl 24426
law 24435
subst 24428 0 24420 24434 24436
= 1 24427
mul0 5
law 24439
subst 24438 24426 0 24440 24436
subst 6055 24426 24421 24437 24441
mul0 59
law 24443
subst 24425 0 24421 24442 24444
mp 24422 24423 24445
* 430 6
= 24447 1
+ 82 69
* 430 5
+ 24450 430
= 24451 1
+ 83 69
+ 21308 430
= 24454 1
+ 59 5
* 17 24456
+ 69 17
* 112 24458
= 24459 335
= 1 23217
mulS 5 1
law 24462
refl 221
law 24464
subst 24461 221 24456 24463 24465
refl 24457
law 24467
subst 24460 24456 221 24466 24468
= 1 24459
+ 69 1
* 112 24471
+ 21308 335
= 24472 24473
spec 18955 59 18956
spec 24474 5 24475
subst 24470 24457 24453 24476 24468
subst 24455 24457 24416 24469 24477
= 24451 20415
refl 24449
law 24480
subst 24479 82 83 2726 24481
subst 24452 24453 24416 24478 24482
mulS 69 1
law 24484
subst 24448 24449 24416 24483 24485
intro 24486
gen 24487
mp 24419 24446 24488
gen 24489
gen 24490
mp 87 24414 24491
intro 24492
* 7863 5
= 24494 1
* 1 18
* 5 7863
= 24497 1
+ 11058 64
+ 10248 10960
= 24500 1
+ 70 64
+ 148 10960
+ 148 1
= 24503 24504
spec 66 1 2726
spec 65 5 24506
refl 24502
law 24508
subst 24505 64 59 24507 24509
= 24500 23297
spec 65 17 24506
refl 24499
law 24513
subst 24511 11058 70 24512 24514
subst 24501 24502 77 24510 24515
* 5 113
+ 10248 59
= 24517 24518
spec 73 17 18224
spec 24519 5 24520
subst 24498 24499 77 24516 24521
* 7863 1
* 1 7863
= 24523 24524
spec 66 18 2726
spec 24525 1 24526
subst 24495 24496 77 24522 24527
gen 24528
gen 24529
gen 24530
mp 81 24493 24531
intro 24532
* 17 23421
+ 69 220
= 24534 24535
imp 72 24536
all 24537
* 5 20656
+ 59 24426
= 24539 24540
ind 72
* 17 7531
= 24543 1
= 69 1
+ 59 0
+ 69 0
= 24547 24471
refl 24546
law 24549
subst 24548 0 24426 24441 24550
= 1 24547
add0 59
law 24553
subst 24552 24546 59 24554 24550
subst 24545 24546 24540 24551 24555
= 24543 70
refl 24539
law 24558
subst 24557 20656 1 20660 24559
subst 24544 59 24540 24556 24560
mp 24541 24542 24561
* 112 23436
= 24563 1
* 17 9
* 112 23434
= 24566 1
+ 68 17
* 112 18
+ 24569 112
= 24570 1
+ 71 17
+ 430 148
+ 24573 112
= 24574 1
+ 70 17
+ 69 24576
+ 148 112
+ 430 24578
+ 430 1
= 24579 24580
mulS 17 1
law 24582
subst 23137 220 24576 24583 23139
refl 24577
law 24585
subst 24581 24576 220 24584 24586
+ 24573 1
+ 430 24504
= 24588 24589
+ 13227 5
+ 24591 1
+ 13227 8
= 24592 24593
all 24594
spec 23 69 2726
spec 24595 70 24596
spec 24590 17 24597
subst 24575 24577 24535 24587 24598
= 24570 3926
refl 24568
law 24601
subst 24600 68 71 2726 24602
subst 24571 24572 24535 24599 24603
mulS 17 8
law 24605
subst 24567 24568 24535 24604 24606
= 24563 335
refl 24534
law 24609
subst 24608 23421 9 23439 24610
subst 24564 24565 24535 24607 24611
intro 24612
gen 24613
mp 24538 24562 24614
gen 24615
gen 24616
mp 75 24533 24617
intro 24618
= 221 22167
imp 65 24620
all 24621
= 24420 48
ind 65
= 24426 1
* 0 5
= 1 24626
spec 49 1 2726
refl 48
law 24629
subst 24627 48 0 24628 24630
subst 24625 0 48 24631 24431
mp 24623 24624 24632
= 23217 1
= 24458 1
+ 64 5
= 1 15208
spec 62 1 2726
spec 61 5 24638
refl 22167
law 24640
subst 24637 22167 24636 24639 24641
= 24458 42
refl 24456
law 24644
subst 24643 59 64 2726 24645
subst 24635 24636 22167 24642 24646
subst 24634 24456 22167 24647 24463
intro 24648
gen 24649
mp 24622 24633 24650
gen 24651
mp 67 24619 24652
intro 24653
* 6 193
+ 221 193
= 24655 24656
imp 61 24657
all 24658
+ 24420 0
= 22290 24660
ind 61
= 22294 1
+ 24426 0
= 1 24664
add0 24420
law 24666
refl 24660
law 24668
subst 24665 24660 24420 24667 24669
subst 6055 24420 24660 24670 24434
subst 24663 0 24660 24671 22298
mp 24661 24662 24672
* 168 6
= 24674 1
+ 278 168
= 24676 1
+ 60 6
+ 69 5
+ 24679 168
= 24680 1
+ 60 5
s 24682
+ 24679 17
s 24684
= 24685 1
+ 24456 1
s 24687
+ 24458 5
s 24689
= 24690 1
+ 24456 193
+ 24458 6
= 24693 23653
refl 24692
law 24695
subst 24694 24456 221 24466 24696
= 1 24693
addS 24456 1
law 24699
subst 24698 24692 24688 24700 24696
subst 24691 24692 24656 24697 24701
= 24685 193
+ 24679 1
+ 24471 5
= 24704 24705
+ 523 1
+ 24580 5
= 24707 24708
all 24709
spec 29 59 2726
spec 24710 1 24711
spec 24706 5 24712
refl 24683
law 24714
subst 24703 24682 24687 24713 24715
subst 24686 24688 24656 24702 24716
addS 60 5
law 24718
subst 24681 24683 24656 24717 24719
= 24676 23657
subst 24721 58 60 2726 22414
subst 24677 24678 24656 24720 24722
mulS 6 1
law 24724
subst 24675 22412 24656 24723 24725
intro 24726
gen 24727
mp 24659 24673 24728
gen 24729
mp 63 24654 24730
intro 24731
* 51 193
= 24733 193
imp 56 24734
all 24735
* 51 0
= 24737 0
ind 56
mul0 51
law 24740
mp 24738 24739 24741
* 51 6
= 24743 1
+ 55 51
+ 244 51
= 24746 1
+ 55 0
s 24748
+ 244 0
s 24750
= 24751 1
s 55
= 245 193
refl 24753
law 24755
subst 24754 55 1 2726 24756
= 24751 193
add0 55
law 24759
refl 24749
law 24761
subst 24758 24748 55 24760 24762
subst 24752 24753 193 24757 24763
addS 55 0
law 24765
subst 24747 24749 193 24764 24766
mulS 51 1
law 24768
subst 24744 24745 193 24767 24769
intro 24770
gen 24771
mp 24736 24742 24772
mp 57 24732 24773
intro 24774
= 7792 1
+ 24420 1
+ 24426 5
= 24778 1
= 24778 13
refl 24777
law 24781
subst 24780 24420 0 24431 24782
subst 24779 2 1 24402 24783
mulS 1 0
law 24785
subst 24776 24777 1 24784 24786
gen 24787
mp 54 24775 24788
intro 24789
* 0 193
= 24791 0
imp 49 24792
all 24793
* 0 0
= 24795 0
ind 49
mul0 0
law 24798
mp 24796 24797 24799
* 0 6
= 24801 1
+ 48 0
+ 24626 0
= 24804 1
add0 48
law 24806
subst 24805 48 0 2726 24807
mulS 0 1
law 24809
subst 24802 24803 0 24808 24810
intro 24811
gen 24812
mp 24794 24800 24813
mp 50 24790 24814
intro 24815
= 113 25
imp 24817 6676
= 128 8
imp 24819 23150
all 24820
spec 40 17 2726
spec 24821 5 24822
spec 24818 1 24823
= 135 1
= 23710 1
spec 14 5 20652
subst 24826 13 8 24827 2726
subst 24825 42 8 24828 23746
mp 36 24824 24829
intro 24830
gen 24831
gen 24832
gen 24833
mp 47 24816 24834
intro 24835
+ 17 193
= 24837 23421
imp 24838 37
imp 38 24839
all 24840
= 7531 20656
imp 24842 104
ind 38
subst 24382 20656 1 20660 2726
subst 2893 7531 1 24845 23669
intro 24846
mp 24843 24844 24847
= 23705 9
inj 25 8
law 24850
+ 112 6
= 24852 1
subst 24853 23421 9 23439 2726
= 1 24852
addS 17 1
law 24856
refl 24837
law 24858
subst 24855 24837 23705 24857 24859
subst 23708 24837 9 24854 24860
mp 24849 24851 24861
mp 36 2726 24862
intro 24863
intro 24864
gen 24865
mp 24841 24848 24866
gen 24867
gen 24868
mp 41 24836 24869
intro 24870
+ 112 18
= 24872 1
+ 7863 5
= 24874 1
+ 18134 1
+ 17 112
+ 24877 1
= 24878 18818
spec 18084 17 18085
spec 24879 1 24880
= 24874 13
spec 3927 5 3928
refl 19
law 24884
subst 24882 18 18134 24883 24885
subst 24875 24876 31 24881 24886
= 1 24874
+ 7863 1
= 24889 18817
spec 3869 5 3870
spec 24890 1 24891
subst 24888 19 20 24892 24885
subst 24873 19 31 24887 24893
gen 24894
gen 24895
gen 24896
mp 35 24871 24897
intro 24898
+ 17 13
+ 135 17
= 1 24901
spec 3869 1 3870
spec 18083 5 24903
refl 26
law 24905
subst 24902 26 24900 24904 24906
= 24872 113
refl 20
law 24909
subst 24908 8 13 18363 24910
subst 24873 24900 26 24907 24911
subst 24875 20 26 24912 24892
gen 24913
gen 24914
gen 24915
mp 30 24899 24916
intro 24917
+ 18 193
+ 17 23421
= 24919 24920
imp 21 24921
all 24922
+ 8 0
+ 5 20656
= 24924 24925
ind 21
+ 18 0
= 24928 1
= 18 25
= 1 7531
refl 20656
law 24932
subst 24931 20656 1 20660 24933
subst 24930 1 20656 24934 7368
add0 8
law 24936
subst 24929 8 24925 24935 24937
mp 24926 24927 24938
+ 7863 6
= 24940 1
s 19
s 24874
= 24943 1
s 20
s 24872
= 24946 1
+ 17 9
+ 112 23434
= 24949 113
refl 24948
law 24951
subst 24950 9 23421 23442 24952
= 1 24949
addS 17 8
law 24955
subst 24954 24948 24945 24956 24952
subst 24947 24948 24920 24953 24957
= 24943 193
refl 24942
law 24960
subst 24959 19 20 2726 24961
subst 24944 24945 24920 24958 24962
addS 18 1
law 24964
subst 24941 24942 24920 24963 24965
intro 24966
gen 24967
mp 24923 24939 24968
gen 24969
gen 24970
mp 24 24918 24971
intro 24972
= 23421 20601
imp 14 24974
all 24975
= 20656 2
ind 14
= 1 12166
refl 2
law 24980
subst 24979 2 1 24402 24981
subst 24380 1 2 24982 20660
mp 24977 24978 24983
s 13
= 1 20604
spec 11 1 2726
spec 10 5 24987
subst 24986 20601 24985 24988 20672
= 23434 193
refl 9
law 24991
subst 24990 8 13 2726 24992
subst 23435 24985 20601 24989 24993
subst 23665 9 20601 24994 23439
intro 24995
gen 24996
mp 24976 24984 24997
gen 24998
mp 16 24973 24999
intro 25000
+ 6 193
s 23421
= 25002 25003
imp 10 25004
all 25005
+ 193 0
= 25007 20657
ind 10
+ 6 0
= 25010 1
subst 23607 1 20656 24934 23629
add0 193
law 25013
subst 25011 193 20657 25012 25014
mp 25008 25009 25015
+ 168 6
= 25017 1
s 7
s 20607
= 25020 1
s 9
s 23434
= 25023 193
refl 25022
law 25025
subst 25024 9 23421 23442 25026
= 25020 193
refl 25019
law 25029
subst 25028 7 9 2726 25030
subst 25021 25022 25003 25027 25031
addS 6 1
law 25033
subst 25018 25019 25003 25032 25034
intro 25035
gen 25036
mp 25006 25016 25037
gen 25038
mp 12 25001 25039
intro 25040
+ 0 193
= 25042 193
imp 3 25043
all 25044
+ 0 0
= 25046 0
ind 3
mp 25047 25048 7442
+ 0 6
= 25050 1
s 2
s 12166
= 25053 193
refl 25052
law 25055
subst 25054 2 1 2726 25056
addS 0 1
law 25058
subst 25051 25052 193 25057 25059
intro 25060
gen 25061
mp 25045 25049 25062
mp 4 25041 25063"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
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
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (n0 + n1)) + n5) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = (n0 + n1)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = (n0 + n1)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n0 + n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + n1)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ (n0 + n1)) + n5) = n2)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = (n0 + n1))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = (n0 + n1)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n0 + n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + n1)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))) :=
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
