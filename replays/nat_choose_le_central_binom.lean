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
v n3
* 2 3
s 4
v n0
+ 5 6
v n4
= 7 8
bot
imp 9 10
all 11
imp 12 10
v n1
= 14 0
imp 13 15
+ 8 6
= 17 4
imp 18 10
all 19
imp 20 10
v n7
+ 22 3
v n6
* 2 24
= 23 25
+ 2 6
* 1 14
s 28
= 27 29
imp 30 10
all 31
imp 32 10
v n2
* 6 29
+ 35 1
= 34 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 33 41
imp 42 10
s 34
+ 44 6
v n11
* 2 46
= 45 47
imp 48 10
all 49
imp 50 10
s 14
+ 52 6
* 44 3
s 54
= 53 55
imp 56 10
all 57
imp 58 10
* 6 55
+ 60 14
= 8 61
imp 62 10
all 63
imp 64 10
imp 65 10
imp 59 66
imp 67 10
* 44 14
s 69
+ 70 6
s 44
* 72 3
s 73
= 71 74
imp 75 10
all 76
imp 77 10
* 6 74
+ 79 69
= 8 80
imp 81 10
all 82
imp 83 10
imp 84 10
imp 78 85
imp 86 10
imp 68 87
imp 51 88
all 89
all 90
v n5
s 92
+ 93 6
v n9
* 2 95
s 96
* 97 14
s 98
= 94 99
imp 100 10
all 101
imp 102 10
* 6 99
+ 104 92
= 34 105
imp 106 10
all 107
imp 108 10
imp 109 10
imp 103 110
imp 111 10
imp 112 10
imp 91 113
imp 114 10
imp 115 10
imp 43 116
imp 117 10
imp 118 10
all 119
imp 120 10
imp 121 10
all 122
imp 123 10
v n12
= 45 125
imp 126 10
all 127
imp 128 10
imp 129 88
all 130
all 131
s 8
+ 133 6
v n10
s 135
* 136 14
s 137
= 134 138
imp 139 10
all 140
imp 141 10
* 6 138
+ 143 8
= 34 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 142 149
imp 150 10
imp 151 10
imp 132 152
imp 153 10
imp 154 10
imp 43 155
imp 156 10
imp 157 10
all 158
imp 159 10
imp 160 10
all 161
imp 162 10
v n8
= 45 164
imp 165 10
all 166
imp 167 10
imp 168 88
all 169
all 170
s 3
+ 172 6
s 24
* 174 14
s 175
= 173 176
imp 177 10
all 178
imp 179 10
* 6 176
+ 181 3
= 34 182
imp 183 10
all 184
imp 185 10
imp 186 10
imp 180 187
imp 188 10
imp 189 10
imp 171 190
imp 191 10
imp 192 10
imp 43 193
imp 194 10
imp 195 10
all 196
imp 197 10
imp 198 10
all 199
imp 200 10
* 14 6
* 202 92
= 203 34
imp 204 10
imp 201 205
imp 206 10
imp 207 10
imp 163 208
imp 209 10
imp 210 10
imp 124 211
imp 212 10
imp 213 10
imp 26 214
imp 215 10
imp 216 10
all 217
imp 218 10
imp 219 10
all 220
imp 221 10
imp 222 10
all 223
imp 224 10
imp 225 10
all 226
imp 227 10
imp 21 228
imp 229 10
imp 16 230
imp 231 10
= 7 3
imp 233 10
all 234
imp 235 10
= 6 0
imp 236 237
+ 3 6
= 239 4
imp 240 10
all 241
imp 242 10
+ 24 3
= 244 25
= 45 46
imp 246 10
all 247
imp 248 10
imp 249 88
all 250
all 251
s 95
* 253 14
s 254
= 134 255
imp 256 10
all 257
imp 258 10
* 6 255
+ 260 8
= 34 261
imp 262 10
all 263
imp 264 10
imp 265 10
imp 259 266
imp 267 10
imp 268 10
imp 252 269
imp 270 10
imp 271 10
imp 43 272
imp 273 10
imp 274 10
all 275
imp 276 10
imp 277 10
all 278
imp 279 10
* 202 8
= 281 34
imp 282 10
imp 201 283
imp 284 10
imp 285 10
imp 280 286
imp 287 10
imp 288 10
imp 124 289
imp 290 10
imp 291 10
imp 245 292
imp 293 10
imp 294 10
all 295
imp 296 10
imp 297 10
all 298
imp 299 10
imp 300 10
all 301
imp 302 10
imp 303 10
all 304
imp 305 10
imp 243 306
imp 307 10
imp 238 308
imp 309 10
+ 34 6
= 311 14
imp 312 10
all 313
imp 314 10
imp 310 315
imp 232 316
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
imp 457 201
imp 117 191
imp 2044 89
imp 2043 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
all 2050
all 2051
s 146
+ 2053 1
= 2054 148
imp 2055 89
all 2056
imp 2057 89
imp 108 2058
imp 322 2059
imp 1305 2060
all 2061
all 2062
all 2063
all 2064
imp 1977 191
imp 2007 1951
imp 2067 89
imp 2068 89
imp 1983 2069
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
imp 1982 2083
imp 2084 89
imp 2066 2085
imp 2086 89
* 380 5
* 1 168
= 2088 2089
imp 2087 2090
imp 1402 2091
all 2092
all 2093
all 2094
all 2095
= 17 0
imp 1633 2097
* 59 590
= 2099 17
imp 2100 89
imp 1146 2101
imp 2102 89
imp 2103 89
imp 1699 2104
imp 2105 89
imp 2106 89
imp 1675 2107
imp 2108 89
imp 2109 89
imp 1640 2110
imp 2111 89
imp 2112 89
all 2113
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
imp 1638 2124
imp 2125 89
imp 2098 2126
imp 2127 89
imp 1727 1306
imp 1769 1378
imp 2130 89
imp 2131 89
imp 1675 2132
imp 2133 89
imp 2134 89
imp 1734 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 1732 2149
imp 2150 89
imp 2129 2151
imp 2152 89
imp 1638 1308
+ 446 1
= 2155 127
imp 2156 89
all 2157
imp 2158 89
imp 2159 191
imp 2160 89
imp 2154 2161
imp 2162 89
* 5 380
= 2164 70
imp 2163 2165
imp 2153 2166
imp 2128 2167
all 2168
all 2169
all 2170
all 2171
all 2172
+ 69 1
= 2174 112
imp 2175 89
imp 501 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 326 2184
all 2185
all 2186
= 1 112
imp 2097 2188
+ 335 5
= 2190 127
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 501 2195
imp 2196 89
imp 571 2197
imp 2198 89
imp 2189 2199
imp 2200 89
imp 2178 2201
all 2202
all 2203
all 2204
all 2205
= 1 17
imp 1306 2207
+ 70 5
= 2209 112
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 234 2214
imp 2215 89
imp 322 2216
imp 2217 89
imp 2208 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
all 2223
all 2224
= 740 446
imp 2226 89
all 2227
imp 2228 89
* 127 112
+ 2230 17
= 2231 446
imp 2232 89
imp 2229 2233
imp 2234 89
= 7 446
imp 2236 89
all 2237
imp 2238 89
* 127 5
+ 2240 1
= 2241 446
imp 2242 89
imp 2239 2243
imp 2244 89
= 112 5
= 17 1
imp 2247 89
imp 2246 2248
imp 2249 89
imp 2245 2250
imp 2235 2251
all 2252
all 2253
all 2254
all 2255
all 2256
all 2257
imp 2097 1306
= 7 127
imp 2260 89
all 2261
imp 2262 89
+ 430 1
= 2264 127
imp 2265 89
imp 2263 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 571 2271
imp 2272 89
imp 2259 2273
imp 2274 89
imp 2201 2178
imp 2275 2276
imp 571 2277
all 2278
all 2279
all 2280
all 2281
imp 2201 2175
imp 2275 2283
all 2284
all 2285
all 2286
all 2287
imp 1306 191
imp 322 2181
imp 2290 89
imp 2289 2291
imp 2292 89
all 2176
imp 2294 89
imp 2293 2295
all 2296
all 2297
all 2298
= 242 0
imp 2300 2097
= 313 242
imp 2302 89
all 2303
imp 2304 89
= 7 242
imp 2306 89
all 2307
imp 2308 89
* 242 112
+ 2310 1
= 2311 446
imp 2312 89
imp 2309 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2305 2318
imp 2319 89
imp 2301 2320
imp 2321 89
imp 1793 108
imp 1723 2323
imp 1305 2324
imp 2322 2325
all 2326
all 2327
all 2328
all 2329
all 2330
imp 2300 1306
* 242 17
+ 2333 1
= 2334 127
imp 2335 89
imp 2309 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2305 2341
imp 2342 89
imp 2332 2343
imp 2344 89
+ 446 17
+ 2346 1
= 2347 127
imp 2348 89
all 2349
imp 2350 89
+ 848 1
= 2352 2346
imp 2353 89
all 2354
imp 2355 89
imp 2356 191
= 2347 590
imp 2358 89
all 2359
imp 2360 89
+ 765 446
+ 2362 112
= 2363 798
= 1046 1087
imp 2365 89
all 2366
imp 2367 89
+ 1092 446
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 89
imp 1083 2377
imp 2378 89
imp 2379 89
imp 258 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
+ 1047 1036
= 169 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 297
all 2394
all 2395
+ 1179 765
s 2397
* 2398 5
s 2399
= 637 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 127
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
imp 2413 89
imp 2396 2414
imp 2415 89
imp 2416 89
imp 258 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 1272
imp 2426 89
imp 2427 89
imp 2388 2428
imp 2429 89
imp 2430 89
imp 2364 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2361 2445
imp 2446 89
imp 2357 2447
imp 2448 89
imp 2449 121
imp 2351 2450
all 2451
all 2452
imp 1427 2453
imp 2345 2454
all 2455
all 2456
all 2457
all 2458
= 1046 112
imp 2460 89
all 2461
imp 2462 89
imp 2463 191
= 113 446
imp 2465 89
all 2466
imp 2467 89
= 1312 765
imp 1675 1406
imp 2470 89
imp 2471 89
imp 2469 2472
imp 2473 89
imp 2474 89
all 2475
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
imp 2468 2486
imp 2487 89
imp 2464 2488
imp 2489 89
imp 2490 108
imp 1723 2491
imp 132 2492
imp 2322 2493
all 2494
all 2495
all 2496
all 2497
all 2498
s 133
+ 2500 1
= 2501 135
imp 2502 89
all 2503
imp 2504 89
imp 108 2505
imp 1305 2506
all 2507
all 2508
all 2509
all 2510
* 17 6
= 740 2512
imp 2513 89
all 2514
imp 2515 89
imp 2293 2516
imp 322 2517
all 2518
all 2519
all 2520
= 18 112
= 637 17
imp 2523 89
all 2524
imp 2525 89
imp 2526 191
= 25 127
imp 2528 89
all 2529
imp 2530 89
= 1177 597
imp 1348 1275
imp 2533 89
imp 2534 89
imp 2532 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2531 2549
imp 2550 89
imp 2527 2551
imp 2552 89
imp 1427 2553
imp 2522 2554
all 2555
all 2556
all 2557
all 2558
imp 1732 2097
+ 765 112
= 2561 597
= 637 1650
imp 2563 89
all 2564
imp 2565 89
+ 1655 127
= 17 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
imp 2574 89
imp 1647 2575
imp 2576 89
imp 2577 89
imp 258 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 2104
imp 2587 89
imp 2588 89
imp 1348 2589
imp 2590 89
imp 2591 89
imp 2562 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2159 2606
imp 2607 89
imp 2560 2608
imp 2609 89
imp 2553 121
imp 2345 2611
imp 2610 2612
all 2613
all 2614
all 2615
all 2616
all 2617
s 2310
+ 2619 1
= 2620 112
imp 2621 89
all 2622
imp 2623 89
imp 2624 191
= 113 2310
imp 2626 89
all 2627
imp 2628 89
* 242 590
= 1312 2630
* 242 1179
= 169 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 297
all 2637
all 2638
* 242 798
s 2640
* 2641 5
s 2642
= 1046 2643
imp 2644 89
all 2645
imp 2646 89
* 1 2643
+ 2648 446
= 17 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2647 2654
imp 2655 89
imp 2656 89
imp 2639 2657
imp 2658 89
imp 2659 89
imp 258 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 1406
imp 2669 89
imp 2670 89
imp 2631 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2629 2685
imp 2686 89
imp 2625 2687
imp 2688 89
= 2311 2310
imp 2690 89
imp 2309 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2305 2696
imp 2697 89
imp 2301 2698
imp 2699 89
= 2620 127
imp 2701 89
all 2702
imp 2703 89
imp 2704 1306
= 128 2310
imp 2706 89
all 2707
imp 2708 89
= 1639 2630
imp 2668 1702
imp 2711 89
imp 2712 89
imp 2710 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2709 2727
imp 2728 89
imp 2705 2729
imp 2730 89
* 242 127
s 2732
+ 2733 1
= 2734 446
imp 2735 89
all 2736
imp 2737 89
imp 2738 2097
= 2155 2732
imp 2740 89
all 2741
imp 2742 89
* 242 597
= 2561 2744
* 242 1084
= 169 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 297
all 2751
all 2752
* 242 1036
s 2754
* 2755 5
s 2756
= 1046 2757
imp 2758 89
all 2759
imp 2760 89
* 1 2757
+ 2762 446
= 17 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2761 2768
imp 2769 89
imp 2770 89
imp 2753 2771
imp 2772 89
imp 2773 89
imp 258 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 2589
imp 2783 89
imp 2784 89
imp 2745 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2743 2799
imp 2800 89
imp 2739 2801
imp 2802 89
= 112 0
imp 2300 2804
+ 2732 1
= 2806 2732
imp 2807 89
imp 2309 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2305 2813
imp 2814 89
imp 2805 2815
imp 2816 89
= 2734 127
imp 2818 89
all 2819
imp 2820 89
imp 2821 191
= 128 2732
imp 2823 89
all 2824
imp 2825 89
= 1639 2744
imp 1699 1272
imp 2828 89
imp 2829 89
imp 2782 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2826 2847
imp 2848 89
imp 2822 2849
imp 2850 89
imp 2851 121
imp 2817 2852
imp 2803 2853
* 242 446
s 2855
+ 2856 1
= 2857 590
imp 2858 89
all 2859
imp 2860 89
imp 2861 2804
= 1030 2855
imp 2863 89
all 2864
imp 2865 89
* 242 765
= 1035 2867
* 242 1047
= 169 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 297
all 2874
all 2875
s 2632
* 2877 5
s 2878
= 1046 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 446
= 17 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
imp 2892 89
imp 2876 2893
imp 2894 89
imp 2895 89
imp 258 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
* 59 597
= 2905 17
imp 2906 89
imp 1146 2907
imp 2908 89
imp 2909 89
imp 1112 2910
imp 2911 89
imp 2912 89
imp 2904 2913
imp 2914 89
imp 2915 89
imp 2868 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2866 2930
imp 2931 89
imp 2862 2932
imp 2933 89
= 2334 2855
imp 2935 89
imp 2309 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2305 2941
imp 2942 89
imp 2332 2943
imp 2944 89
= 2857 17
imp 2946 89
all 2947
imp 2948 89
imp 2949 191
= 25 2855
imp 2951 89
all 2952
imp 2953 89
= 1177 2867
imp 2904 1275
imp 2956 89
imp 2957 89
imp 2955 2958
imp 2959 89
imp 2960 89
all 2961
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
imp 2954 2972
imp 2973 89
imp 2950 2974
imp 2975 89
imp 2976 710
imp 2945 2977
imp 2934 2978
all 2979
s 2630
+ 2981 1
= 2982 597
imp 2983 89
all 2984
imp 2985 89
imp 2986 2097
+ 597 1
= 2988 2630
imp 2989 89
all 2990
imp 2991 89
+ 1036 112
= 2993 2640
* 242 1076
= 169 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 297
all 3000
all 3001
s 2746
* 3003 5
s 3004
= 1046 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 446
= 17 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
imp 3018 89
imp 3002 3019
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
= 637 1050
imp 3031 89
all 3032
imp 3033 89
+ 1055 127
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 1045 3043
imp 3044 89
imp 3045 89
imp 258 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 2104
imp 3055 89
imp 3056 89
imp 3030 3057
imp 3058 89
imp 3059 89
imp 2994 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 2992 3074
imp 3075 89
imp 2987 3076
imp 3077 89
= 2334 2630
imp 3079 89
imp 2309 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 2305 3085
imp 3086 89
imp 2332 3087
imp 3088 89
= 2982 17
imp 3090 89
all 3091
imp 3092 89
imp 3093 191
= 25 2630
imp 3095 89
all 3096
imp 3097 89
= 1177 2640
imp 3030 1275
imp 3100 89
imp 3101 89
imp 3099 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3098 3116
imp 3117 89
imp 3094 3118
imp 3119 89
imp 3120 121
imp 3089 3121
imp 3078 3122
all 3123
all 3124
= 637 765
imp 3126 89
all 3127
imp 3128 89
imp 3129 2097
+ 765 1
= 3131 127
imp 3132 89
all 3133
imp 3134 89
+ 1179 112
= 3136 597
v n16
= 169 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 297
all 3143
all 3144
s 1076
* 3146 5
s 3147
= 637 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 127
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
imp 3161 89
imp 3145 3162
imp 3163 89
imp 3164 89
imp 258 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 2104
imp 3174 89
imp 3175 89
imp 1348 3176
imp 3177 89
imp 3178 89
imp 3137 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3135 3193
imp 3194 89
imp 3130 3195
imp 3196 89
imp 3197 2612
all 3198
all 3199
all 3200
hyp
spec 2617 112 3202
spec 3201 2333 3203
spec 3125 5 3204
spec 2980 17 3205
spec 2854 1 3206
mp 2731 3207 3202
nz 51
law 3209
mp 2300 3210 3202
intro 3211
dne 3212
intro 3213
mp 2301 3202 3214
+ 2333 0
= 3216 2333
imp 3217 89
imp 2305 3218
imp 3219 89
spec 2694 0 3202
spec 317 51 3202
mp 2305 3202 3222
+ 2310 0
= 3224 1
+ 17 17
= 1 2310
= 2310 1
+ 51 51
* 3229 17
* 3229 112
= 3231 1
* 51 17
+ 3233 3233
* 51 112
+ 3235 3235
= 3236 1
+ 17 3233
+ 112 3235
= 3239 113
spec 56 17 3202
refl 3238
law 3242
subst 3240 3233 17 3241 3243
+ 1 3235
= 3236 3245
refl 3234
law 3247
subst 3246 3233 17 3241 3248
subst 3237 3238 3226 3244 3249
* 3229 1
+ 55 55
= 3251 3252
+ 51 5
* 3254 1
+ 55 59
= 3255 3256
all 3257
spec 80 51 3202
spec 3258 51 3259
spec 3253 17 3260
subst 3232 3234 3226 3250 3261
* 1 112
= 2310 3263
= 1 3229
= 3229 1
+ 51 0
s 3267
= 3268 193
add0 51
law 3270
refl 3268
law 3272
subst 3269 3267 51 3271 3273
addS 51 0
law 3275
subst 3266 3268 242 3274 3276
refl 3229
law 3278
subst 3265 3229 242 3277 3279
refl 2333
law 3281
subst 3264 242 3229 3280 3282
subst 3228 3230 3226 3262 3283
subst 3227 2333 3226 3284 3282
+ 3226 0
add0 3226
law 3287
+ 1 0
= 3224 3289
refl 3216
law 3291
subst 3290 2333 3226 3284 3292
subst 3225 3286 3226 3288 3293
subst 3225 3226 2333 3285 3294
mp 3217 3223 3295
intro 3296
mp 3220 3221 3297
intro 3298
intro 3299
mp 2697 3215 3300
intro 3301
mp 2700 3208 3302
mp 2689 3303 3202
intro 3304
intro 3305
gen 3306
gen 3307
gen 3308
gen 3309
intro 3310
= 2155 17
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 1732 89
= 1046 5
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
= 8 446
imp 3323 89
all 3324
imp 3325 89
imp 3322 3326
spec 240 112 3202
spec 3327 127 3328
mp 3317 3329 3202
= 128 17
imp 3331 89
all 3332
imp 3333 89
imp 2463 1306
imp 1675 1381
imp 3336 89
imp 3337 89
imp 2469 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 2468 3352
imp 3353 89
imp 3335 3354
imp 3355 89
imp 3321 2804
= 1436 765
imp 1495 2910
imp 3359 89
imp 3360 89
imp 1675 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 3366 89
all 3367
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
imp 3326 3378
imp 3379 89
imp 3357 3380
imp 3381 89
= 2806 590
imp 3383 89
imp 2309 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 2305 3389
imp 3390 89
imp 2805 3391
imp 3392 89
= 2352 17
imp 3394 89
all 3395
imp 3396 89
imp 3397 1028
= 25 590
imp 3399 89
all 3400
imp 3401 89
= 1177 798
imp 1249 1152
imp 3404 89
imp 3405 89
imp 2388 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3402 3423
imp 3424 89
imp 3398 3425
imp 3426 89
= 2352 127
imp 3428 89
all 3429
imp 3430 89
imp 3431 191
= 128 590
imp 3433 89
all 3434
imp 3435 89
= 1639 798
imp 2388 2830
imp 3438 89
imp 3439 89
imp 3437 3440
imp 3441 89
imp 3442 89
all 3443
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
imp 3436 3454
imp 3455 89
imp 3432 3456
imp 3457 89
= 2155 5
imp 3459 89
all 3460
imp 3461 89
imp 3458 3462
imp 3427 3463
imp 2531 3464
imp 3393 3465
imp 2300 1028
+ 2855 1
= 3468 597
imp 3469 89
imp 2309 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 2305 3475
imp 3476 89
imp 3467 3477
imp 3478 89
= 1023 112
imp 3480 89
all 3481
imp 3482 89
imp 3483 1306
= 113 597
imp 3485 89
all 3486
imp 3487 89
= 1312 1036
imp 1075 1381
imp 3490 89
imp 3491 89
imp 3489 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3488 3506
imp 3507 89
imp 3484 3508
imp 3509 89
= 1023 446
imp 3511 89
all 3512
imp 3513 89
imp 3514 191
= 2155 597
imp 3516 89
all 3517
imp 3518 89
= 2561 1036
imp 2586 1272
imp 3521 89
imp 3522 89
imp 1075 3523
imp 3524 89
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3528 89
all 3529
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
imp 3519 3540
imp 3541 89
imp 3515 3542
imp 3543 89
imp 3544 108
imp 3510 3545
imp 2468 3546
imp 3479 3547
all 3548
= 2311 765
imp 3550 89
imp 2309 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 2305 3556
imp 3557 89
imp 2301 3558
imp 3559 89
+ 1222 1
= 3561 127
imp 3562 89
all 3563
imp 3564 89
imp 3565 1306
= 128 765
imp 3567 89
all 3568
imp 3569 89
= 1639 1179
= 1046 3148
imp 3572 89
all 3573
imp 3574 89
+ 3153 446
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3575 3581
imp 3582 89
imp 3583 89
imp 3145 3584
imp 3585 89
imp 3586 89
imp 258 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 1702
imp 3596 89
imp 3597 89
imp 3571 3598
imp 3599 89
imp 3600 89
all 3601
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
imp 3570 3612
imp 3613 89
imp 3566 3614
imp 3615 89
= 3561 112
imp 3617 89
all 3618
imp 3619 89
imp 3620 191
= 113 765
imp 3622 89
all 3623
imp 3624 89
= 1312 1179
imp 3595 1406
imp 3627 89
imp 3628 89
imp 3626 3629
imp 3630 89
imp 3631 89
all 3632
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
imp 3625 3643
imp 3644 89
imp 3621 3645
imp 3646 89
imp 3647 108
imp 3616 3648
imp 132 3649
imp 3560 3650
all 3651
all 3652
= 2311 798
imp 3654 89
imp 2309 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 2305 3660
imp 3661 89
imp 2301 3662
imp 3663 89
+ 1187 1
= 3665 127
imp 3666 89
all 3667
imp 3668 89
imp 3669 1306
= 128 798
imp 3671 89
all 3672
imp 3673 89
= 1639 1084
v n17
= 169 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 297
all 3681
all 3682
s 1038
* 3684 5
s 3685
= 1046 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 446
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 89
imp 3683 3700
imp 3701 89
imp 3702 89
imp 258 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 1702
imp 3712 89
imp 3713 89
imp 3675 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3674 3728
imp 3729 89
imp 3670 3730
imp 3731 89
= 3665 112
imp 3733 89
all 3734
imp 3735 89
imp 3736 191
= 113 798
imp 3738 89
all 3739
imp 3740 89
= 1312 1084
imp 3711 1406
imp 3743 89
imp 3744 89
imp 3742 3745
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
imp 3741 3759
imp 3760 89
imp 3737 3761
imp 3762 89
imp 3763 108
imp 3732 3764
imp 132 3765
imp 3664 3766
all 3767
all 3768
all 3769
spec 2498 127 3202
spec 3770 1 3771
spec 3653 17 3772
spec 3549 112 3773
spec 3466 5 3774
mp 2322 3775 3202
= 740 5
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
= 637 5
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3786 445
spec 240 17 3202
spec 3787 1 3788
= 1046 446
imp 3790 89
all 3791
imp 3792 89
spec 181 127 3202
* 242 380
+ 3795 1
= 3796 446
imp 3797 89
all 3798
imp 3799 89
= 1046 3795
imp 3801 89
all 3802
imp 3803 89
* 242 636
= 2352 3805
imp 3806 89
all 3807
imp 3808 89
+ 3805 1
= 3810 5
imp 3811 89
all 3812
imp 3813 89
= 2352 5
imp 3815 89
all 3816
imp 3817 89
imp 3814 3818
imp 3809 3819
= 1023 17
imp 3821 89
all 3822
imp 3823 89
= 1023 5
imp 3825 89
all 3826
imp 3827 89
imp 108 3828
imp 3824 3829
all 3830
* 242 168
spec 125 636 3202
spec 3831 3832 3833
spec 3820 127 3834
imp 2300 191
* 242 5
+ 3837 1
= 3838 590
imp 3839 89
imp 2309 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 2305 3845
imp 3846 89
imp 3836 3847
imp 3848 89
* 242 6
= 2352 3850
imp 3851 89
all 3852
imp 3853 89
imp 3849 3854
imp 2305 3855
= 2174 597
imp 3857 89
imp 501 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 322 3863
imp 3864 89
imp 2289 3865
imp 3866 89
= 1023 2512
imp 3868 89
all 3869
imp 3870 89
imp 3867 3871
imp 322 3872
all 3873
spec 2520 127 3202
spec 3874 242 3875
spec 3856 17 3876
mp 2305 3877 3222
mp 2322 3878 3202
mp 3804 3835 3879
+ 380 380
+ 3881 1
= 3882 446
imp 3883 89
all 3884
imp 3885 89
= 3796 3881
imp 3887 89
all 3888
imp 3889 89
+ 636 636
= 3810 3891
imp 3892 89
all 3893
imp 3894 89
+ 3891 1
= 3896 5
imp 3897 89
all 3898
imp 3899 89
imp 3900 3814
imp 3895 3901
* 242 638
+ 3903 1
= 3904 17
imp 3905 89
all 3906
imp 3907 89
= 3904 5
imp 3909 89
all 3910
imp 3911 89
imp 108 3912
imp 3908 3913
all 3914
+ 168 168
spec 125 3832 3202
spec 3915 3916 3917
spec 3902 127 3918
= 3832 3916
= 3795 1
imp 3921 3814
spec 110 3832 3202
spec 3922 3916 3923
+ 51 3226
+ 51 3925
= 1 3881
= 3881 1
+ 51 17
+ 3929 3929
+ 51 112
+ 3931 3931
= 3932 1
+ 17 3929
+ 51 3934
+ 112 3931
+ 51 3936
= 3937 313
+ 112 313
+ 51 113
= 3939 3940
+ 127 8
+ 5 128
= 3942 3943
all 3944
spec 34 17 3202
spec 3945 51 3946
spec 3941 17 3947
refl 3935
law 3949
subst 3938 3934 3925 3948 3950
+ 3931 1
= 3952 3940
+ 3254 1
+ 51 8
= 3954 3955
all 3956
spec 23 51 3202
spec 3957 17 3958
spec 3953 3929 3959
subst 3933 3935 3926 3951 3960
+ 3929 168
+ 3931 380
= 3963 3952
= 380 1
+ 17 51
+ 1 112
= 113 3967
spec 15 17 3202
spec 3968 51 3969
+ 112 51
= 1 3971
= 3971 1
+ 17 0
s 3974
+ 112 0
s 3976
= 3977 193
add0 17
law 3979
refl 3975
law 3981
subst 3978 3974 17 3980 3982
addS 17 0
law 3984
subst 3973 3975 168 3983 3985
refl 3966
law 3987
subst 3972 3966 168 3986 3988
subst 3965 3966 3929 3970 3989
refl 3962
law 3991
subst 3964 168 3929 3990 3992
+ 1 380
= 3881 3994
refl 3916
law 3996
subst 3995 168 3929 3990 3997
subst 3928 3962 3930 3993 3998
subst 3928 3930 3926 3961 3999
subst 3927 3916 3926 4000 3997
* 3229 3929
* 3229 3931
= 4003 1
* 51 3929
+ 4005 4005
* 51 3931
+ 4007 4007
= 4008 1
+ 3929 4005
+ 3931 4007
= 4011 3952
= 4007 1
* 51 51
+ 4014 3233
+ 4014 3235
= 4016 1
+ 51 3233
+ 51 3235
= 4019 313
refl 4018
law 4021
subst 4020 3233 17 3241 4022
= 4016 3245
spec 56 51 3202
refl 4015
law 4026
subst 4024 4014 51 4025 4027
subst 4017 4018 3929 4023 4028
* 51 313
+ 4014 55
= 4030 4031
* 51 8
+ 244 55
= 4033 4034
all 4035
spec 74 51 3202
spec 4036 51 4037
spec 4032 17 4038
subst 4013 4015 3929 4029 4039
refl 4010
law 4041
subst 4012 4005 3929 4040 4042
+ 1 4007
= 4008 4044
refl 4006
law 4046
subst 4045 4005 3929 4040 4047
subst 4009 4010 3930 4043 4048
spec 3253 3929 3260
subst 4004 4006 3930 4049 4050
subst 4004 3930 3926 3961 4051
* 3229 168
* 3229 380
= 4054 3251
refl 4053
law 4056
subst 4055 168 3929 3990 4057
* 1 380
= 3795 4059
refl 3832
law 4061
subst 4060 242 3229 3280 4062
subst 3921 4053 4002 4058 4063
subst 3921 4002 3926 4052 4064
subst 3921 3926 3916 4001 4065
mp 3920 3924 4066
mp 3890 3919 4067
+ 590 5
+ 4069 1
= 4070 446
imp 4071 89
all 4072
imp 4073 89
= 3882 4069
imp 4075 89
all 4076
imp 4077 89
+ 597 17
= 3896 4079
imp 4080 89
all 4081
imp 4082 89
+ 4079 1
= 4084 5
imp 4085 89
all 4086
imp 4087 89
imp 4088 3900
imp 4083 4089
+ 638 638
+ 4091 1
= 4092 17
imp 4093 89
all 4094
imp 4095 89
= 4092 5
imp 4097 89
all 4098
imp 4099 89
imp 108 4100
imp 4096 4101
all 4102
spec 125 3916 3202
spec 4103 2155 4104
spec 4090 127 4105
= 740 590
imp 4107 89
all 4108
imp 4109 89
= 637 597
imp 4111 89
all 4112
imp 4113 89
+ 597 5
= 3896 4115
imp 4116 89
all 4117
imp 4118 89
imp 3785 4119
imp 4114 4120
= 1046 765
imp 4122 89
all 4123
imp 4124 89
+ 638 17
+ 4126 1
+ 765 5
= 4127 4128
imp 4129 89
all 4130
imp 4131 89
imp 108 4132
imp 4125 4133
all 4134
= 2352 112
imp 4136 89
all 4137
imp 4138 89
+ 848 17
+ 4140 1
= 4141 135
imp 4142 89
all 4143
imp 4144 89
imp 108 4145
imp 4139 4146
all 4147
all 4148
spec 144 168 3202
spec 4149 446 4150
spec 4135 168 4151
spec 4121 1 4152
= 1030 112
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
= 2988 5
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
= 7 597
imp 4164 89
all 4165
imp 4166 89
imp 4163 4167
spec 236 446 3202
spec 4168 17 4169
mp 4158 4170 3202
mp 4110 4153 4171
mp 3780 4172 3202
mp 4078 4106 4173
= 4069 1
imp 4175 4088
spec 110 2155 3202
spec 4176 127 4177
mp 2156 4178 3202
mp 4074 4174 4179
mp 3886 4068 4180
mp 3800 3880 4181
mp 3793 3794 4182
intro 4183
mp 3781 3789 4184
mp 361 3776 4185
= 1046 590
imp 4187 89
all 4188
imp 4189 89
imp 4190 2804
= 1030 446
imp 4192 89
all 4193
imp 4194 89
= 1035 765
imp 1675 2913
imp 4197 89
imp 4198 89
imp 4196 4199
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
imp 4210 89
all 4211
imp 4212 89
imp 4195 4213
imp 4214 89
imp 4191 4215
imp 4216 89
= 4069 446
= 2352 597
imp 4219 89
all 4220
imp 4221 89
imp 4222 191
= 2988 590
imp 4224 89
all 4225
imp 4226 89
= 2993 798
imp 3054 1272
imp 4229 89
imp 4230 89
imp 2388 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4227 4248
imp 4249 89
imp 4223 4250
imp 4251 89
imp 3397 191
imp 2388 1275
imp 4254 89
imp 4255 89
imp 3403 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 3402 4270
imp 4271 89
imp 4253 4272
imp 4273 89
imp 4252 4274
imp 4218 4275
= 4115 590
= 1023 765
imp 4278 89
all 4279
imp 4280 89
imp 4281 191
= 3131 597
imp 4283 89
all 4284
imp 4285 89
= 3136 1036
imp 3173 1272
imp 4288 89
imp 4289 89
imp 1075 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4286 4307
imp 4308 89
imp 4282 4309
imp 4310 89
imp 3824 191
= 25 597
imp 4313 89
all 4314
imp 4315 89
= 1177 1036
imp 1075 1275
imp 4318 89
imp 4319 89
imp 4317 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4316 4334
imp 4335 89
imp 4312 4336
imp 4337 89
imp 4311 4338
imp 4277 4339
all 4340
= 18 597
= 3561 17
imp 4343 89
all 4344
imp 4345 89
imp 4346 191
= 25 765
imp 4348 89
all 4349
imp 4350 89
= 1177 1179
imp 3595 1275
imp 4353 89
imp 4354 89
imp 4352 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4351 4369
imp 4370 89
imp 4347 4371
imp 4372 89
imp 3647 4373
imp 4342 4374
all 4375
all 4376
spec 2558 127 3202
spec 4377 446 4378
spec 4341 1 4379
spec 4276 112 4380
mp 2156 4381 3202
mp 4217 4382 3202
mp 3382 4186 4383
mp 3356 4384 3202
mp 3334 3202 4385
intro 4386
gen 4387
mp 2158 3330 4388
intro 4389
dne 4390
mp 121 3202 4391
intro 4392
imp 4190 191
imp 1112 1272
imp 4395 89
imp 4396 89
imp 1675 4397
imp 4398 89
imp 4399 89
imp 4196 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4195 4414
imp 4415 89
imp 4394 4416
imp 4417 89
imp 4418 191
imp 4190 4419
imp 4274 191
imp 3397 4421
all 4422
spec 1300 112 3202
spec 4423 127 4424
spec 4420 17 4425
mp 1732 4426 3202
mp 2610 4427 3202
refl 17
law 4429
subst 2188 17 0 4428 4430
spec 97 1 3202
subst 204 0 17 4431 4432
mp 121 3202 4433
intro 4434
mp 3317 4393 4435
intro 4436
dne 4437
mp 121 3202 4438
intro 4439
imp 2490 710
imp 4217 4441
imp 4157 4442
imp 2322 4443
= 2988 127
imp 4445 89
all 4446
imp 4447 89
imp 4222 1306
imp 3054 1378
imp 4450 89
imp 4451 89
imp 2388 4452
imp 4453 89
imp 4454 89
imp 4228 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4227 4469
imp 4470 89
imp 4449 4471
imp 4472 89
imp 3458 108
imp 4473 4474
imp 4448 4475
imp 3393 4476
all 4477
= 2311 597
imp 4479 89
imp 2309 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 2305 4485
imp 4486 89
imp 2301 4487
imp 4488 89
= 3131 112
imp 4490 89
all 4491
imp 4492 89
imp 4281 1306
imp 3173 1378
imp 4495 89
imp 4496 89
imp 1075 4497
imp 4498 89
imp 4499 89
imp 4287 4500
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
imp 4511 89
all 4512
imp 4513 89
imp 4286 4514
imp 4515 89
imp 4494 4516
imp 4517 89
imp 3483 191
imp 1075 1406
imp 4520 89
imp 4521 89
imp 3489 4522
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
imp 4533 89
all 4534
imp 4535 89
imp 3488 4536
imp 4537 89
imp 4519 4538
imp 4539 89
imp 4540 108
imp 4518 4541
imp 4493 4542
imp 4489 4543
all 4544
all 4545
all 3653
spec 2498 112 3202
spec 4547 127 4548
spec 4546 5 4549
spec 4478 17 4550
spec 4444 1 4551
mp 2345 4552 3202
mp 3315 4553 3202
mp 2610 4554 3202
mp 2553 4555 3202
mp 121 3202 4556
intro 4557
mp 3316 4440 4558
intro 4559
dne 4560
intro 4561
intro 4562
intro 4563
gen 4564
gen 4565
gen 4566
gen 4567
gen 4568
mp 2618 3311 4569
intro 4570
= 740 1470
imp 4572 89
all 4573
imp 4574 89
+ 1475 112
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 1468 4584
imp 4585 89
imp 4586 89
imp 258 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
spec 892 112 3202
imp 3431 2097
imp 2388 2107
imp 4600 89
imp 4601 89
imp 3437 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 3436 4616
imp 4617 89
imp 4599 4618
imp 4619 89
imp 3514 2804
imp 2586 2910
imp 4622 89
imp 4623 89
imp 1075 4624
imp 4625 89
imp 4626 89
imp 3520 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 3519 4641
imp 4642 89
imp 4621 4643
imp 4644 89
* 64 112
= 4646 17
+ 127 446
= 4648 590
+ 446 590
= 4650 597
= 2352 1323
imp 4652 89
all 4653
imp 4654 89
+ 1328 590
= 17 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4655 4661
imp 4662 89
imp 4663 89
imp 1320 4664
imp 4665 89
imp 4666 89
imp 258 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
= 740 1189
imp 4676 89
all 4677
imp 4678 89
+ 1194 112
= 17 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4679 4685
imp 4686 89
imp 4687 89
imp 1186 4688
imp 4689 89
imp 4690 89
imp 258 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
= 1250 112
= 3561 590
imp 4701 89
all 4702
imp 4703 89
imp 4704 1028
= 1030 765
imp 4706 89
all 4707
imp 4708 89
= 1035 1179
imp 3595 1155
imp 4711 89
imp 4712 89
imp 4710 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4709 4727
imp 4728 89
imp 4705 4729
imp 4730 89
imp 4700 4731
imp 4699 4732
imp 1249 4733
imp 4675 4734
imp 4651 4735
+ 590 597
= 4737 765
= 1023 1650
imp 4739 89
all 4740
imp 4741 89
+ 1655 597
= 17 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 89
imp 1647 4751
imp 4752 89
imp 4753 89
imp 258 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
= 740 1323
imp 4763 89
all 4764
imp 4765 89
+ 1328 112
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 1320 4775
imp 4776 89
imp 4777 89
imp 258 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
= 1373 127
= 3665 597
imp 4788 89
all 4789
imp 4790 89
= 446 0
imp 4791 4792
= 2988 798
imp 4794 89
all 4795
imp 4796 89
= 2993 1084
* 59 798
= 4799 17
imp 4800 89
imp 1146 4801
imp 4802 89
imp 4803 89
imp 3054 4804
imp 4805 89
imp 4806 89
imp 3711 4807
imp 4808 89
imp 4809 89
imp 4798 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4797 4824
imp 4825 89
imp 4793 4826
imp 4827 89
imp 4787 4828
imp 4786 4829
imp 1372 4830
imp 4762 4831
imp 4738 4832
all 4833
+ 597 765
= 4835 798
= 740 1650
imp 4837 89
all 4838
imp 4839 89
+ 1655 112
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
imp 4848 89
imp 1647 4849
imp 4850 89
imp 4851 89
imp 258 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
+ 1321 1
= 4861 765
imp 4862 89
all 4863
imp 4864 89
= 590 0
imp 4865 4866
= 3131 1036
imp 4868 89
all 4869
imp 4870 89
= 3136 1047
v n18
= 169 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 297
all 4878
all 4879
s 3138
* 4881 5
s 4882
= 1046 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 446
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 4896 89
imp 4880 4897
imp 4898 89
imp 4899 89
imp 258 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
* 59 1036
= 4909 17
imp 4910 89
imp 1146 4911
imp 4912 89
imp 4913 89
imp 3173 4914
imp 4915 89
imp 4916 89
imp 4908 4917
imp 4918 89
imp 4919 89
imp 4872 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4871 4934
imp 4935 89
imp 4867 4936
imp 4937 89
imp 2100 4938
imp 4860 4939
imp 1699 4940
imp 2388 4941
imp 4836 4942
all 4943
all 4944
+ 1648 1
= 4946 798
imp 4947 89
all 4948
imp 4949 89
= 597 0
imp 4950 4951
+ 798 1
= 4953 1179
imp 4954 89
all 4955
imp 4956 89
+ 1084 112
= 4958 1076
v n19
= 169 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 297
all 4965
all 4966
s 3676
* 4968 5
s 4969
= 1046 4970
imp 4971 89
all 4972
imp 4973 89
* 1 4970
+ 4975 446
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
imp 4983 89
imp 4967 4984
imp 4985 89
imp 4986 89
imp 258 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
= 637 3686
imp 4996 89
all 4997
imp 4998 89
+ 3691 127
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4999 5005
imp 5006 89
imp 5007 89
imp 3683 5008
imp 5009 89
imp 5010 89
imp 258 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
* 59 1179
= 5020 17
imp 5021 89
imp 1146 5022
imp 5023 89
imp 5024 89
imp 5019 5025
imp 5026 89
imp 5027 89
imp 4995 5028
imp 5029 89
imp 5030 89
imp 4959 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 4957 5045
imp 5046 89
imp 4952 5047
imp 5048 89
imp 2906 5049
imp 1146 5050
imp 2586 5051
imp 1075 5052
imp 3520 5053
all 5054
all 5055
all 5056
+ 1085 1
= 5058 1036
imp 5059 89
all 5060
imp 5061 89
imp 5062 1028
+ 1036 1
= 5064 1084
imp 5065 89
all 5066
imp 5067 89
+ 1047 112
= 5069 1038
v n20
= 169 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 297
all 5076
all 5077
s 4873
* 5079 5
s 5080
= 1046 5081
imp 5082 89
all 5083
imp 5084 89
* 1 5081
+ 5086 446
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5085 5092
imp 5093 89
imp 5094 89
imp 5078 5095
imp 5096 89
imp 5097 89
imp 258 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
= 637 4883
imp 5107 89
all 5108
imp 5109 89
+ 4888 127
= 17 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 89
imp 4880 5119
imp 5120 89
imp 5121 89
imp 258 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 1152
imp 5131 89
imp 5132 89
imp 5106 5133
imp 5134 89
imp 5135 89
imp 5070 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5068 5150
imp 5151 89
imp 5063 5152
imp 5153 89
imp 1251 5154
imp 1146 5155
imp 1112 5156
imp 3595 5157
imp 4710 5158
all 5159
all 5160
all 5161
all 5162
= 1177 1084
+ 1048 1
= 5165 590
imp 5166 89
all 5167
imp 5168 89
imp 5169 1028
= 1030 1047
imp 5171 89
all 5172
imp 5173 89
= 1035 3138
v n21
= 169 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 297
all 5181
all 5182
s 4960
* 5184 5
s 5185
= 1046 5186
imp 5187 89
all 5188
imp 5189 89
* 1 5186
+ 5191 446
= 17 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5190 5197
imp 5198 89
imp 5199 89
imp 5183 5200
imp 5201 89
imp 5202 89
imp 258 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 1155
imp 5212 89
imp 5213 89
imp 5175 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5174 5228
imp 5229 89
imp 5170 5230
imp 5231 89
imp 1251 5232
imp 1146 5233
imp 1249 5234
imp 3711 5235
imp 5164 5236
all 5237
all 5238
all 5239
all 5240
all 5241
spec 1539 590 3202
spec 5242 127 5243
spec 5163 112 5244
spec 5057 446 5245
spec 4945 17 5246
spec 4834 1 5247
spec 4736 5 5248
= 4650 1
+ 590 446
= 1 5251
+ 1 590
= 1030 5253
spec 15 446 3202
spec 5254 127 5255
refl 1837
law 5257
subst 5252 1837 4648 5256 5258
subst 5250 1837 590 3202 5259
mp 4649 5249 5260
mp 1214 5261 3202
mp 4595 5262 3202
mp 1249 5263 3202
* 5 17
* 5265 127
= 5266 1
* 59 112
= 1837 590
imp 1027 2804
imp 1075 2913
imp 5271 89
imp 5272 89
imp 1037 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 1034 5287
imp 5288 89
imp 5270 5289
imp 5290 89
= 3561 597
imp 5292 89
all 5293
imp 5294 89
imp 5295 1028
= 2988 765
imp 5297 89
all 5298
imp 5299 89
= 2993 1179
imp 3054 1152
imp 5302 89
imp 5303 89
imp 3595 5304
imp 5305 89
imp 5306 89
imp 5301 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5300 5321
imp 5322 89
imp 5296 5323
imp 5324 89
= 5251 597
= 740 1224
imp 5327 89
all 5328
imp 5329 89
+ 1229 112
= 17 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 5338 89
imp 1221 5339
imp 5340 89
imp 5341 89
imp 258 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
* 70 127
= 5351 112
imp 5350 5352
imp 1214 5353
imp 4675 5354
imp 5326 5355
imp 5325 5356
= 3665 765
imp 5358 89
all 5359
imp 5360 89
imp 5361 4792
= 3131 798
imp 5363 89
all 5364
imp 5365 89
= 3136 1084
imp 3173 4804
imp 5368 89
imp 5369 89
imp 3711 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5366 5387
imp 5388 89
imp 5362 5389
imp 5390 89
+ 597 590
= 5392 765
imp 4699 4787
imp 1699 5394
imp 4762 5395
imp 5393 5396
imp 5391 5397
all 5398
= 4861 798
imp 5400 89
all 5401
imp 5402 89
imp 5403 4866
= 4953 1036
imp 5405 89
all 5406
imp 5407 89
= 4958 1047
imp 5019 4914
imp 5410 89
imp 5411 89
imp 4908 5412
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5408 5429
imp 5430 89
imp 5404 5431
imp 5432 89
+ 765 597
= 5434 798
imp 4786 2100
imp 2586 5436
imp 2388 5437
imp 5435 5438
imp 5433 5439
all 5440
all 5441
= 4946 1036
imp 5443 89
all 5444
imp 5445 89
imp 5446 4951
= 5064 1179
imp 5448 89
all 5449
imp 5450 89
= 5069 1076
imp 5130 5025
imp 5453 89
imp 5454 89
imp 4995 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5451 5472
imp 5473 89
imp 5447 5474
imp 5475 89
imp 1146 2906
imp 1112 5477
imp 1075 5478
imp 1037 5479
imp 5476 5480
all 5481
all 5482
all 5483
= 5058 1179
imp 5485 89
all 5486
imp 5487 89
imp 5488 1028
+ 1179 1
= 5490 1084
imp 5491 89
all 5492
imp 5493 89
+ 1076 112
= 5495 1038
= 637 4970
imp 5497 89
all 5498
imp 5499 89
+ 4975 127
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5500 5506
imp 5507 89
imp 5508 89
imp 4967 5509
imp 5510 89
imp 5511 89
imp 258 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 1152
imp 5521 89
imp 5522 89
imp 5106 5523
imp 5524 89
imp 5525 89
imp 5496 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5494 5540
imp 5541 89
imp 5489 5542
imp 5543 89
imp 3054 1252
imp 3595 5545
imp 5301 5546
imp 5544 5547
all 5548
all 5549
all 5550
all 5551
imp 3711 1253
imp 5164 5553
imp 5232 5554
all 5555
all 5556
all 5557
all 5558
all 5559
spec 1262 590 3202
spec 5560 446 5561
spec 5552 112 5562
spec 5484 127 5563
spec 5442 17 5564
spec 5399 5 5565
spec 5357 1 5566
mp 5291 5567 3202
mp 5269 5568 3202
mp 1214 5569 3202
mp 1249 5570 3202
mp 4595 5571 3202
* 5 112
* 1 5573
* 69 127
= 1 5575
= 5575 1
* 5265 1
* 5 70
= 5578 5579
spec 86 1 3202
spec 85 5 5581
spec 5580 112 5582
* 1 127
= 5575 5584
* 1 17
= 70 5586
spec 66 5 3202
spec 5587 1 5588
refl 5268
law 5590
subst 5585 59 64 5589 5591
subst 5577 4646 5574 5583 5592
subst 5576 5268 5574 5593 5591
subst 5267 5574 5268 5594 5583
subst 5267 5268 17 5572 5595
mp 4647 5264 5596
mp 4645 3202 5597
intro 5598
gen 5599
mp 4597 4598 5600
intro 5601
dne 5602
mp 4620 3202 5603
intro 5604
gen 5605
mp 4597 4598 5606
intro 5607
dne 5608
mp 3356 3202 5609
intro 5610
gen 5611
mp 4597 4598 5612
intro 5613
dne 5614
intro 5615
intro 5616
gen 5617
gen 5618
gen 5619
gen 5620
mp 2559 4571 5621
intro 5622
mp 2290 3202 3202
intro 5624
intro 5625
mp 2292 3202 5626
intro 5627
dne 5628
mp 322 5629 3202
* 112 168
= 637 5631
imp 5632 89
all 5633
imp 5634 89
+ 5 430
s 5636
+ 5637 1
= 5638 5631
imp 5639 89
all 5640
imp 5641 89
= 637 5637
imp 5643 89
all 5644
imp 5645 89
+ 17 2230
s 5647
= 1046 5648
imp 5649 89
all 5650
imp 5651 89
+ 5648 1
= 5653 5
imp 5654 89
all 5655
imp 5656 89
imp 5657 3321
imp 5652 5658
imp 108 3818
imp 3397 5660
all 5661
+ 1 69
s 5663
spec 125 380 3202
spec 5662 5664 5665
spec 5659 2512 5666
= 380 5664
= 636 1
imp 5669 3321
spec 110 380 3202
spec 5670 5664 5671
= 636 193
= 127 1
= 523 1
+ 1 5265
= 1 5636
= 5636 8
= 335 3263
spec 66 17 3202
spec 5679 5 5680
refl 5663
law 5682
subst 5678 69 5265 5681 5683
subst 5677 5663 5676 5684 5683
+ 5265 1
* 17 112
+ 5687 1
+ 1 5687
= 5688 5689
spec 15 5265 3202
spec 5690 1 5691
= 523 13
refl 2174
law 5694
subst 5693 69 5265 5681 5695
subst 5675 5686 5676 5692 5696
subst 5675 5676 5663 5685 5697
= 1 523
subst 5699 2174 112 3202 5695
subst 5674 2174 5663 5698 5700
refl 380
law 5702
subst 5673 112 5663 5701 5703
mp 5668 5672 5704
mp 5646 5667 5705
+ 112 430
+ 5707 1
= 5708 5631
imp 5709 89
all 5710
imp 5711 89
= 5638 5707
imp 5713 89
all 5714
imp 5715 89
+ 127 2230
= 5653 5717
imp 5718 89
all 5719
imp 5720 89
+ 5717 1
= 5722 5
imp 5723 89
all 5724
imp 5725 89
imp 5726 5657
imp 5721 5727
* 446 127
+ 112 5729
s 5730
+ 5731 1
= 5732 17
imp 5733 89
all 5734
imp 5735 89
= 5732 5
imp 5737 89
all 5738
imp 5739 89
imp 108 5740
imp 5736 5741
all 5742
+ 17 69
spec 125 5664 3202
spec 5743 5744 5745
spec 5728 2512 5746
= 2264 430
imp 5748 89
all 5749
imp 5750 89
= 169 127
imp 5752 89
all 5753
imp 5754 89
+ 2230 1
= 5756 5
imp 5757 89
all 5758
imp 5759 89
+ 127 5
= 5653 5761
imp 5762 89
all 5763
imp 5764 89
imp 5760 5765
imp 5755 5766
+ 112 17
s 5768
+ 5769 1
= 5770 553
imp 5771 89
all 5772
imp 5773 89
imp 108 5774
imp 2229 5775
all 5776
spec 2510 1 3202
spec 2509 17 5778
spec 5777 69 5779
spec 5767 69 5780
mp 501 5781 3202
spec 92 69 3202
mp 5751 5782 5783
mp 5716 5747 5784
= 5744 2512
= 5707 1
imp 5787 5726
spec 110 5744 3202
spec 5788 2512 5789
+ 5265 17
= 1 5631
= 5631 1
* 17 3254
* 112 3929
= 5795 1
+ 17 5265
spec 3968 5265 3969
* 17 51
+ 5799 69
* 112 51
+ 5801 430
= 5802 1
= 5707 113
refl 5744
law 5805
subst 5804 69 5265 5681 5806
+ 1 430
= 5802 5808
spec 53 17 3202
refl 5800
law 5811
subst 5809 5799 17 5810 5812
subst 5803 5744 5797 5807 5813
* 112 313
+ 5801 335
= 5815 5816
* 127 8
* 127 1
+ 2240 5819
= 5818 5820
all 5821
spec 74 17 3202
spec 5822 51 5823
spec 5817 5 5824
subst 5796 5800 5797 5814 5825
subst 5796 5797 5791 5798 5826
= 5631 335
= 168 1
+ 5 51
= 25 42
spec 15 5 3202
spec 5831 51 5832
= 1 3966
= 3966 1
+ 5 0
s 5836
= 3975 193
add0 5
law 5839
refl 5837
law 5841
subst 5838 5836 5 5840 5842
addS 5 0
law 5844
subst 5835 5837 6 5843 5845
refl 5830
law 5847
subst 5834 5830 6 5846 5848
subst 5829 5830 3254 5833 5849
refl 2512
law 5851
subst 5828 6 3254 5850 5852
subst 5793 5794 5791 5827 5853
subst 5792 2512 5791 5854 5852
subst 5787 5797 5791 5798 5807
subst 5787 5791 2512 5855 5856
mp 5786 5790 5857
mp 5712 5785 5858
mp 5642 5706 5859
intro 5860
mp 2175 3202 3202
intro 5862
intro 5863
mp 2177 3202 5864
intro 5865
dne 5866
mp 2175 5861 5867
intro 5868
mp 501 3202 3202
intro 5870
intro 5871
mp 2177 3202 5872
intro 5873
dne 5874
mp 501 5869 5875
intro 5876
mp 2178 5877 3202
mp 5635 3202 5878
intro 5879
gen 5880
mp 2180 5630 5881
intro 5882
dne 5883
intro 5884
intro 5885
gen 5886
gen 5887
gen 5888
mp 2521 5623 5889
intro 5890
+ 636 17
+ 5892 1
= 5893 135
imp 5894 89
all 5895
imp 5896 89
= 2501 5892
imp 5898 89
all 5899
imp 5900 89
s 1177
+ 5902 1
+ 638 112
= 5903 5904
imp 5905 89
all 5906
imp 5907 89
+ 5904 1
= 5909 5
imp 5910 89
all 5911
imp 5912 89
= 5903 5
imp 5914 89
all 5915
imp 5916 89
imp 5913 5917
imp 5908 5918
+ 590 127
s 5920
+ 5921 1
= 5922 17
imp 5923 89
all 5924
imp 5925 89
= 5922 5
imp 5927 89
all 5928
imp 5929 89
imp 108 5930
imp 5926 5931
all 5932
+ 380 5
s 135
spec 125 5935 3202
spec 5933 5934 5936
spec 5919 25 5937
= 5935 5934
= 2500 1
imp 5940 5917
spec 110 5935 3202
spec 5941 5934 5942
= 1 5892
s 128
= 637 5945
spec 11 112 3202
spec 5946 5 5947
refl 5934
law 5949
subst 5944 5934 5935 5948 5950
mp 5939 5943 5951
mp 5901 5938 5952
= 5909 5761
imp 5954 89
all 5955
imp 5956 89
imp 121 5957
imp 1633 5958
= 2352 446
imp 5960 89
all 5961
imp 5962 89
= 4141 553
imp 5964 89
all 5965
imp 5966 89
imp 108 5967
imp 5963 5968
all 5969
+ 1022 17
+ 5971 1
= 5972 135
imp 5973 89
all 5974
imp 5975 89
imp 108 5976
imp 3483 5977
all 5978
all 5979
spec 144 380 3202
spec 5980 17 5981
spec 5970 5 5982
spec 5959 1 5983
mp 1305 5984 3202
mp 108 5985 3202
mp 5897 5953 5986
intro 5987
intro 5988
gen 5989
gen 5990
gen 5991
gen 5992
mp 2511 5891 5993
intro 5994
= 2352 553
imp 5996 89
all 5997
imp 5998 89
imp 5999 1306
+ 553 1
= 6001 590
imp 6002 89
all 6003
imp 6004 89
+ 765 127
+ 6006 112
= 6007 798
+ 1047 798
= 169 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 297
all 6014
all 6015
+ 1179 597
s 6017
* 6018 5
s 6019
= 637 6020
imp 6021 89
all 6022
imp 6023 89
* 1 6020
+ 6025 127
= 17 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
imp 6033 89
imp 6016 6034
imp 6035 89
imp 6036 89
imp 258 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 1378
imp 6046 89
imp 6047 89
imp 2388 6048
imp 6049 89
imp 6050 89
imp 6008 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6005 6065
imp 6066 89
imp 6000 6067
imp 6068 89
= 6001 127
imp 6070 89
all 6071
imp 6072 89
+ 590 17
+ 6074 1
= 6075 446
imp 6076 89
all 6077
imp 6078 89
= 1023 6074
imp 6080 89
all 6081
imp 6082 89
imp 6083 191
= 6075 597
imp 6085 89
all 6086
imp 6087 89
+ 798 446
+ 6089 112
= 6090 1036
+ 1076 1036
= 169 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 297
all 6097
all 6098
+ 1084 765
s 6100
* 6101 5
s 6102
= 637 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 127
= 17 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
imp 6116 89
imp 6099 6117
imp 6118 89
imp 6119 89
imp 258 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 1272
imp 6129 89
imp 6130 89
imp 1075 6131
imp 6132 89
imp 6133 89
imp 6091 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6088 6148
imp 6149 89
imp 6084 6150
imp 6151 89
imp 6152 710
imp 6079 6153
= 4084 590
imp 6155 89
all 6156
imp 6157 89
= 3561 4079
imp 6159 89
all 6160
imp 6161 89
imp 6162 191
= 4084 765
imp 6164 89
all 6165
imp 6166 89
+ 1036 446
+ 6168 112
= 6169 1179
+ 1038 1036
= 169 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 297
all 6176
all 6177
+ 1047 765
s 6179
* 6180 5
s 6181
= 637 6182
imp 6183 89
all 6184
imp 6185 89
* 1 6182
+ 6187 127
= 17 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6186 6193
imp 6194 89
imp 6195 89
imp 6178 6196
imp 6197 89
imp 6198 89
imp 258 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 1272
imp 6208 89
imp 6209 89
imp 3595 6210
imp 6211 89
imp 6212 89
imp 6170 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6167 6227
imp 6228 89
imp 6163 6229
imp 6230 89
imp 6231 3462
imp 6158 6232
all 6233
imp 5963 2097
= 2155 590
imp 6236 89
all 6237
imp 6238 89
= 2561 798
imp 2388 2589
imp 6241 89
imp 6242 89
imp 6240 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6239 6257
imp 6258 89
imp 6235 6259
imp 6260 89
imp 1027 191
imp 1075 4397
imp 6263 89
imp 6264 89
imp 1037 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 1034 6279
imp 6280 89
imp 6262 6281
imp 6282 89
+ 765 17
+ 6284 1
= 6285 597
imp 6286 89
all 6287
imp 6288 89
= 3665 6284
imp 6290 89
all 6291
imp 6292 89
imp 6293 191
= 6285 798
imp 6295 89
all 6296
imp 6297 89
+ 1179 446
+ 6299 112
= 6300 1084
+ 3138 1036
= 169 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 297
all 6307
all 6308
+ 1076 765
s 6310
* 6311 5
s 6312
= 637 6313
imp 6314 89
all 6315
imp 6316 89
* 1 6313
+ 6318 127
= 17 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6317 6324
imp 6325 89
imp 6326 89
imp 6309 6327
imp 6328 89
imp 6329 89
imp 258 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 1272
imp 6339 89
imp 6340 89
imp 3711 6341
imp 6342 89
imp 6343 89
imp 6301 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6298 6358
imp 6359 89
imp 6294 6360
imp 6361 89
imp 6362 121
imp 6289 6363
all 6364
all 6365
imp 6283 6366
imp 3479 6367
= 2334 765
imp 6369 89
imp 2309 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 2305 6375
imp 6376 89
imp 2332 6377
imp 6378 89
imp 5295 191
imp 3595 4231
imp 6381 89
imp 6382 89
imp 5301 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 5300 6397
imp 6398 89
imp 6380 6399
imp 6400 89
+ 798 17
+ 6402 1
= 6403 127
imp 6404 89
all 6405
imp 6406 89
= 4861 6402
imp 6408 89
all 6409
imp 6410 89
imp 6411 191
= 6403 1036
imp 6413 89
all 6414
imp 6415 89
+ 1084 446
+ 6417 112
= 6418 1047
+ 3676 1036
= 169 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 297
all 6425
all 6426
+ 1038 765
s 6428
* 6429 5
s 6430
= 637 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 127
= 17 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 6444 89
imp 6427 6445
imp 6446 89
imp 6447 89
imp 258 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 1272
imp 6457 89
imp 6458 89
imp 4908 6459
imp 6460 89
imp 6461 89
imp 6419 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6416 6476
imp 6477 89
imp 6412 6478
imp 6479 89
imp 6480 121
imp 6407 6481
all 6482
all 6483
imp 6401 6484
imp 6379 6485
all 6486
= 2334 798
imp 6488 89
imp 2309 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 2305 6494
imp 6495 89
imp 2332 6496
imp 6497 89
= 4946 2346
imp 6499 89
all 6500
imp 6501 89
imp 6502 191
= 2347 1179
imp 6504 89
all 6505
imp 6506 89
= 2363 1076
imp 4995 2428
imp 6509 89
imp 6510 89
imp 6508 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6507 6525
imp 6526 89
imp 6503 6527
imp 6528 89
imp 6529 121
imp 2351 6530
all 6531
all 6532
imp 3763 6533
imp 6498 6534
all 6535
all 6536
spec 2458 446 3202
spec 6537 127 6538
spec 6487 112 6539
spec 6368 17 6540
mp 3393 6541 3202
mp 6261 6542 3202
spec 6234 1 6543
spec 6154 5 6544
= 553 1
= 6075 5
imp 6547 89
all 6548
imp 6549 89
imp 6546 6550
spec 110 128 3202
spec 6551 112 6552
mp 129 6553 3202
mp 6073 6545 6554
imp 3828 2097
= 8 597
imp 6557 89
all 6558
imp 6559 89
= 1436 1036
imp 1495 2104
imp 6562 89
imp 6563 89
imp 1075 6564
imp 6565 89
imp 6566 89
imp 6561 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6560 6581
imp 6582 89
imp 6556 6583
imp 6584 89
= 1 553
refl 128
law 6587
subst 6586 128 112 3202 6588
subst 6585 112 128 6589 3202
mp 6069 6555 6590
mp 117 3202 6591
intro 6592
gen 6593
mp 131 3202 6594
intro 6595
dne 6596
intro 6597
intro 6598
intro 6599
intro 6600
gen 6601
gen 6602
gen 6603
gen 6604
gen 6605
mp 2499 5995 6606
intro 6607
+ 446 168
+ 6609 1
= 6610 127
imp 6611 89
all 6612
imp 6613 89
= 2352 6609
imp 6615 89
all 6616
imp 6617 89
imp 6618 191
= 6610 590
imp 6620 89
all 6621
imp 6622 89
+ 765 638
+ 6624 112
= 6625 798
+ 1047 1321
= 169 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 297
all 6632
all 6633
+ 1179 1222
s 6635
* 6636 5
s 6637
= 637 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 127
= 17 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
imp 6651 89
imp 6634 6652
imp 6653 89
imp 6654 89
imp 258 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 1272
imp 6664 89
imp 6665 89
imp 2388 6666
imp 6667 89
imp 6668 89
imp 6626 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6623 6683
imp 6684 89
imp 6619 6685
imp 6686 89
imp 6687 121
imp 6614 6688
all 6689
imp 2452 6690
all 6691
+ 127 0
+ 6693 1
= 6694 112
imp 6695 89
all 6696
imp 6697 89
= 1046 6693
imp 6699 89
all 6700
imp 6701 89
imp 6702 191
= 6694 446
imp 6704 89
all 6705
imp 6706 89
+ 597 0
+ 6708 112
= 6709 765
+ 1084 0
= 169 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 297
all 6716
all 6717
+ 1036 0
s 6719
* 6720 5
s 6721
= 637 6722
imp 6723 89
all 6724
imp 6725 89
* 1 6722
+ 6727 127
= 17 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6726 6733
imp 6734 89
imp 6735 89
imp 6718 6736
imp 6737 89
imp 6738 89
imp 258 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 1272
imp 6748 89
imp 6749 89
imp 1675 6750
imp 6751 89
imp 6752 89
imp 6710 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6707 6767
imp 6768 89
imp 6703 6769
imp 6770 89
imp 6771 108
imp 6698 6772
all 6773
ind 2452
imp 2247 121
spec 110 5 3202
spec 6776 1 6777
imp 1633 191
imp 1675 2830
imp 6780 89
imp 6781 89
imp 1640 6782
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
imp 1638 6796
imp 6797 89
imp 6779 6798
imp 6799 89
imp 5963 191
imp 2388 3523
imp 6802 89
imp 6803 89
imp 6240 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6239 6818
imp 6819 89
imp 6801 6820
imp 6821 89
imp 6822 2247
imp 6261 6823
imp 1027 1306
imp 1112 1378
imp 6826 89
imp 6827 89
imp 1075 6828
imp 6829 89
imp 6830 89
imp 1037 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 1034 6845
imp 6846 89
imp 6825 6847
imp 6848 89
imp 6283 104
imp 6849 6850
all 6851
imp 3620 1306
imp 3595 1381
imp 6854 89
imp 6855 89
imp 3626 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 3625 6870
imp 6871 89
imp 6853 6872
imp 6873 89
imp 3647 104
imp 6874 6875
all 6876
all 6877
spec 1432 127 3202
spec 6878 112 6879
spec 6852 5 6880
spec 6824 1 6881
mp 1723 6882 3202
imp 3818 1306
= 8 590
imp 6885 89
all 6886
imp 6887 89
= 1436 798
imp 1495 1378
imp 6890 89
imp 6891 89
imp 2388 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6888 6909
imp 6910 89
imp 6884 6911
imp 6912 89
add0 112
law 6914
subst 6913 3976 112 6915 3202
mp 6800 6883 6916
mp 104 6778 6917
intro 6918
intro 6919
gen 6920
mp 6774 6775 6921
= 1023 1312
imp 6923 89
all 6924
imp 6925 89
imp 6926 191
+ 1312 1
= 6928 597
imp 6929 89
all 6930
imp 6931 89
+ 798 590
+ 6933 112
= 6934 1036
+ 1076 1179
= 169 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 297
all 6941
all 6942
+ 1084 798
s 6944
* 6945 5
s 6946
= 637 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 127
= 17 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
imp 6960 89
imp 6943 6961
imp 6962 89
imp 6963 89
imp 258 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 1272
imp 6973 89
imp 6974 89
imp 1075 6975
imp 6976 89
imp 6977 89
imp 6935 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6932 6992
imp 6993 89
imp 6927 6994
imp 6995 89
imp 6996 89
all 6997
imp 4373 89
all 6999
imp 7000 89
spec 2041 446 3202
spec 7001 5761 7002
imp 108 3462
imp 3315 7004
= 1030 17
imp 7006 89
all 7007
imp 7008 89
= 1030 5
imp 7010 89
all 7011
imp 7012 89
imp 108 7013
imp 7009 7014
all 7015
spec 125 112 3202
spec 7016 1 7017
spec 7005 5 7018
= 6928 446
imp 7020 89
all 7021
imp 7022 89
+ 597 127
+ 7024 1
= 7025 590
imp 7026 89
all 7027
imp 7028 89
= 3561 7024
imp 7030 89
all 7031
imp 7032 89
imp 7033 191
= 7025 765
imp 7035 89
all 7036
imp 7037 89
+ 1036 597
+ 7039 112
= 7040 1179
+ 1038 1084
= 169 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 297
all 7047
all 7048
s 2389
* 7050 5
s 7051
= 637 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 127
= 17 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
imp 7065 89
imp 7049 7066
imp 7067 89
imp 7068 89
imp 258 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 1272
imp 7078 89
imp 7079 89
imp 3595 7080
imp 7081 89
imp 7082 89
imp 7041 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7038 7097
imp 7098 89
imp 7034 7099
imp 7100 89
imp 7101 3462
imp 7029 7102
spec 7103 1 3202
s 1312
+ 7105 1
= 7106 446
imp 7107 89
all 7108
imp 7109 89
= 6928 7105
imp 7111 89
all 7112
imp 7113 89
s 7024
= 7025 7115
imp 7116 89
all 7117
imp 7118 89
+ 7115 1
= 7120 5
imp 7121 89
all 7122
imp 7123 89
= 7025 5
imp 7125 89
all 7126
imp 7127 89
imp 7124 7128
imp 7119 7129
+ 2362 1
= 7131 17
imp 7132 89
all 7133
imp 7134 89
= 7131 5
imp 7136 89
all 7137
imp 7138 89
imp 108 7139
imp 7135 7140
all 7141
s 2346
spec 125 2346 3202
spec 7142 7143 7144
spec 7130 127 7145
spec 102 2346 3202
mp 7114 7146 7147
+ 590 380
= 7149 1
+ 17 446
+ 51 7151
= 1 7105
= 7105 1
+ 7151 51
+ 112 590
+ 7156 51
= 7157 1
+ 51 446
+ 17 7159
spec 3941 446 3947
+ 446 51
+ 17 7162
+ 590 51
+ 112 7164
= 7165 113
spec 5254 51 5255
refl 7163
law 7168
subst 7166 7162 7159 7167 7169
+ 7156 1
+ 112 1030
= 7171 7172
+ 5761 1
= 7174 3942
all 7175
spec 23 17 3202
spec 7176 446 7177
spec 7173 51 7178
subst 7158 7163 7160 7170 7179
subst 7158 7160 7152 7161 7180
s 7151
= 1 7157
+ 7151 0
s 7184
+ 7156 0
s 7186
= 7187 193
add0 7151
law 7189
refl 7185
law 7191
subst 7188 7184 7151 7190 7192
addS 7151 0
law 7194
subst 7158 7185 7182 7193 7195
refl 7155
law 7197
subst 7183 7155 7182 7196 7198
= 7105 193
spec 5254 17 5255
refl 7143
law 7202
subst 7200 2346 7151 7201 7203
subst 7154 7182 7155 7199 7204
subst 7154 7155 7152 7181 7205
subst 7153 7143 7152 7206 7203
+ 446 3929
+ 590 3931
= 7209 1
+ 51 2346
+ 51 1312
= 7212 313
refl 7211
law 7214
subst 7213 2346 7151 7201 7215
+ 590 313
+ 51 1030
= 7217 7218
+ 597 8
+ 5 2988
= 7220 7221
all 7222
spec 34 446 3202
spec 7223 51 7224
spec 7219 17 7225
subst 7210 7211 7152 7216 7226
= 7149 1030
refl 6609
law 7229
subst 7228 168 3929 3990 7230
subst 7150 7208 7152 7227 7231
subst 7150 7152 7143 7207 7232
subst 6888 6609 7143 7233 3202
mp 7110 7148 7234
mp 7023 7104 7235
mp 6996 7236 3202
mp 710 7019 7237
= 1023 7105
imp 7239 89
all 7240
imp 7241 89
imp 7242 1306
= 7106 597
imp 7244 89
all 7245
imp 7246 89
s 6933
+ 7248 112
= 7249 1036
s 6936
= 169 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 297
all 7256
all 7257
s 6945
* 7259 5
s 7260
= 637 7261
imp 7262 89
all 7263
imp 7264 89
* 1 7261
+ 7266 127
= 17 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7265 7272
imp 7273 89
imp 7274 89
imp 7258 7275
imp 7276 89
imp 7277 89
imp 258 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 1378
imp 7287 89
imp 7288 89
imp 1075 7289
imp 7290 89
imp 7291 89
imp 7250 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7247 7306
imp 7307 89
imp 7243 7308
imp 7309 89
imp 2300 4792
+ 2630 1
= 7312 765
imp 7313 89
imp 2309 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 2305 7319
imp 7320 89
imp 7311 7321
imp 7322 89
= 7120 590
imp 7324 89
all 7325
imp 7326 89
imp 7033 1306
imp 7077 1378
imp 7329 89
imp 7330 89
imp 3595 7331
imp 7332 89
imp 7333 89
imp 7041 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7038 7348
imp 7349 89
imp 7328 7350
imp 7351 89
= 3561 7115
imp 7353 89
all 7354
imp 7355 89
imp 7356 191
= 7120 765
imp 7358 89
all 7359
imp 7360 89
s 7039
+ 7362 112
= 7363 1179
s 7042
= 169 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 297
all 7370
all 7371
s 7050
* 7373 5
s 7374
= 637 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 127
= 17 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
imp 7388 89
imp 7372 7389
imp 7390 89
imp 7391 89
imp 258 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 1272
imp 7401 89
imp 7402 89
imp 3595 7403
imp 7404 89
imp 7405 89
imp 7364 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7361 7420
imp 7421 89
imp 7357 7422
imp 7423 89
imp 7424 108
imp 7352 7425
imp 7327 7426
imp 7323 7427
imp 2300 4866
+ 2744 1
= 7430 798
imp 7431 89
imp 2309 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 2305 7437
imp 7438 89
imp 7429 7439
imp 7440 89
s 2362
+ 7442 1
= 7443 597
imp 7444 89
all 7445
imp 7446 89
= 3665 2362
imp 7448 89
all 7449
imp 7450 89
imp 7451 1306
= 7131 798
imp 7453 89
all 7454
imp 7455 89
+ 2397 112
= 7457 1084
+ 3138 1047
= 169 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 297
all 7464
all 7465
* 7251 5
s 7467
= 637 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 127
= 17 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
imp 7481 89
imp 7466 7482
imp 7483 89
imp 7484 89
imp 258 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 1378
imp 7494 89
imp 7495 89
imp 3711 7496
imp 7497 89
imp 7498 89
imp 7458 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7456 7513
imp 7514 89
imp 7452 7515
imp 7516 89
= 3665 7442
imp 7518 89
all 7519
imp 7520 89
imp 7521 191
= 7443 798
imp 7523 89
all 7524
imp 7525 89
+ 2398 112
= 7527 1084
s 7459
= 169 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 297
all 7534
all 7535
s 7251
* 7537 5
s 7538
= 637 7539
imp 7540 89
all 7541
imp 7542 89
* 1 7539
+ 7544 127
= 17 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7543 7550
imp 7551 89
imp 7552 89
imp 7536 7553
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
imp 7564 1272
imp 7565 89
imp 7566 89
imp 3711 7567
imp 7568 89
imp 7569 89
imp 7528 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7526 7584
imp 7585 89
imp 7522 7586
imp 7587 89
imp 7588 108
imp 7517 7589
imp 7447 7590
imp 7441 7591
all 7592
= 2311 1036
imp 7594 89
imp 2309 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 2305 7600
imp 7601 89
imp 2301 7602
imp 7603 89
+ 7248 1
= 7605 112
imp 7606 89
all 7607
imp 7608 89
= 4861 6933
imp 7610 89
all 7611
imp 7612 89
imp 7613 1306
+ 6933 1
= 7615 1036
imp 7616 89
all 7617
imp 7618 89
+ 6944 112
= 7620 1047
+ 3676 1076
= 169 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 297
all 7627
all 7628
* 7365 5
s 7630
= 637 7631
imp 7632 89
all 7633
imp 7634 89
* 1 7631
+ 7636 127
= 17 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7635 7642
imp 7643 89
imp 7644 89
imp 7629 7645
imp 7646 89
imp 7647 89
imp 258 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 1378
imp 7657 89
imp 7658 89
imp 4908 7659
imp 7660 89
imp 7661 89
imp 7621 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7619 7676
imp 7677 89
imp 7614 7678
imp 7679 89
= 4861 7248
imp 7681 89
all 7682
imp 7683 89
imp 7684 191
= 7605 1036
imp 7686 89
all 7687
imp 7688 89
+ 6945 112
= 7690 1047
s 7622
= 169 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 297
all 7697
all 7698
s 7365
* 7700 5
s 7701
= 637 7702
imp 7703 89
all 7704
imp 7705 89
* 1 7702
+ 7707 127
= 17 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7706 7713
imp 7714 89
imp 7715 89
imp 7699 7716
imp 7717 89
imp 7718 89
imp 258 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 1272
imp 7728 89
imp 7729 89
imp 4908 7730
imp 7731 89
imp 7732 89
imp 7691 7733
imp 7734 89
imp 7735 89
all 7736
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
imp 7689 7747
imp 7748 89
imp 7685 7749
imp 7750 89
imp 7751 108
imp 7680 7752
imp 7609 7753
imp 7604 7754
all 7755
all 7756
= 2311 1179
imp 7758 89
imp 2309 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 2305 7764
imp 7765 89
imp 2301 7766
imp 7767 89
= 4946 127
imp 7769 89
all 7770
imp 7771 89
imp 7772 1306
= 128 1179
imp 7774 89
all 7775
imp 7776 89
= 1639 1076
imp 4995 1702
imp 7779 89
imp 7780 89
imp 7778 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7777 7795
imp 7796 89
imp 7773 7797
imp 7798 89
= 4946 636
imp 7800 89
all 7801
imp 7802 89
imp 7803 191
= 637 1179
imp 7805 89
all 7806
imp 7807 89
= 1733 1076
imp 4995 1772
imp 7810 89
imp 7811 89
imp 7809 7812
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
imp 7808 7826
imp 7827 89
imp 7804 7828
imp 7829 89
imp 7830 108
imp 7799 7831
imp 1305 7832
imp 7768 7833
all 7834
all 7835
all 7836
spec 2330 590 3202
spec 7837 2346 7838
spec 7757 127 7839
spec 7593 1 7840
spec 7428 5 7841
mp 3479 7842 3202
mp 7110 7843 7234
mp 6996 7844 3202
= 3561 5
imp 7846 89
all 7847
imp 7848 89
imp 7849 2097
= 8 765
imp 7851 89
all 7852
imp 7853 89
= 1436 1179
imp 3595 6564
imp 7856 89
imp 7857 89
imp 7855 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7854 7872
imp 7873 89
imp 7850 7874
imp 7875 89
subst 7876 6609 7143 7233 3202
mp 7310 7845 7877
mp 204 7238 7878
mp 3334 3202 7879
intro 7880
gen 7881
mp 6998 7003 7882
intro 7883
dne 7884
intro 7885
intro 7886
gen 7887
intro 7888
gen 7889
mp 6692 6922 7890
intro 7891
intro 7892
gen 7893
gen 7894
gen 7895
gen 7896
mp 2459 6608 7897
intro 7898
imp 6239 1635
imp 4195 191
imp 7901 89
imp 7900 7902
imp 7903 89
imp 7904 89
all 7905
imp 4316 6885
= 2988 17
imp 7908 89
all 7909
imp 7910 89
imp 7911 191
imp 7912 89
imp 7907 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
spec 2051 127 3202
spec 7918 112 7919
imp 815 89
imp 3781 361
spec 240 5 3202
spec 7922 17 7923
* 17 638
s 7925
+ 7926 1
= 7927 7925
imp 7928 89
all 7929
imp 7930 89
* 5 636
spec 181 7932 3202
* 112 638
+ 7934 1
= 7935 7925
imp 7936 89
all 7937
imp 7938 89
= 7927 7934
imp 7940 89
all 7941
imp 7942 89
* 112 848
s 7944
+ 7945 1
* 127 848
= 7946 7947
imp 7948 89
all 7949
imp 7950 89
+ 7947 1
= 7952 5
imp 7953 89
all 7954
imp 7955 89
= 7946 5
imp 7957 89
all 7958
imp 7959 89
imp 7956 7960
imp 7951 7961
* 127 1022
s 7963
+ 7964 1
= 7965 17
imp 7966 89
all 7967
imp 7968 89
= 7965 5
imp 7970 89
all 7971
imp 7972 89
imp 108 7973
imp 7969 7974
all 7975
* 17 636
s 7932
spec 125 7978 3202
spec 7976 7977 7979
spec 7962 7932 7980
= 1046 638
imp 7982 89
all 7983
imp 7984 89
= 313 638
imp 7986 89
all 7987
imp 7988 89
= 313 848
imp 7990 89
all 7991
imp 7992 89
= 7946 2240
imp 7994 89
all 7995
imp 7996 89
imp 3818 7997
imp 7993 7998
imp 1911 7999
* 446 5
= 2054 8001
imp 8002 89
all 8003
imp 8004 89
imp 108 8005
imp 322 8006
imp 1732 8007
all 8008
* 446 17
s 8010
+ 8011 1
= 8012 148
imp 8013 89
all 8014
imp 8015 89
imp 108 8016
imp 322 8017
imp 2463 8018
all 8019
all 8020
spec 2064 5 3202
spec 8021 17 8022
spec 8009 636 8023
spec 8000 636 8024
mp 815 8025 3202
spec 317 127 3202
mp 7989 8026 8027
spec 92 636 3202
mp 7985 8028 8029
mp 7943 7981 8030
= 1 7925
= 2352 638
imp 8033 89
all 8034
imp 8035 89
imp 8036 1306
+ 1222 112
= 8038 798
= 637 1811
imp 8040 89
all 8041
imp 8042 89
+ 1816 127
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8043 8049
imp 8050 89
imp 8051 89
imp 1808 8052
imp 8053 89
imp 8054 89
imp 258 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 1378
imp 8064 89
imp 8065 89
imp 2388 8066
imp 8067 89
imp 8068 89
imp 8039 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 4190 8083
imp 8084 89
imp 8037 8085
imp 8086 89
= 1023 848
imp 8088 89
all 8089
imp 8090 89
imp 8091 2097
+ 1187 112
= 8093 1036
= 169 3146
imp 8095 89
all 8096
imp 8097 89
imp 8098 297
all 8099
all 8100
s 1085
* 8102 5
s 8103
= 637 8104
imp 8105 89
all 8106
imp 8107 89
* 1 8104
+ 8109 127
= 17 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8108 8115
imp 8116 89
imp 8117 89
imp 8101 8118
imp 8119 89
imp 8120 89
imp 258 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 2104
imp 8130 89
imp 8131 89
imp 1075 8132
imp 8133 89
imp 8134 89
imp 8094 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 4222 8149
imp 8150 89
imp 8092 8151
imp 8152 89
imp 1034 6236
imp 4227 191
imp 8155 89
imp 8154 8156
imp 8157 89
= 7925 335
imp 8158 8159
imp 8153 8160
imp 5291 8161
= 3561 1022
imp 8163 89
all 8164
imp 8165 89
imp 8166 1306
+ 1321 112
= 8168 1179
= 169 3684
imp 8170 89
all 8171
imp 8172 89
imp 8173 297
all 8174
all 8175
s 1048
* 8177 5
s 8178
= 637 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 127
= 17 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
imp 8192 89
imp 8176 8193
imp 8194 89
imp 8195 89
imp 258 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 1378
imp 8205 89
imp 8206 89
imp 3595 8207
imp 8208 89
imp 8209 89
imp 8169 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 4281 8224
imp 8225 89
imp 8167 8226
imp 8227 89
imp 5300 1031
imp 4286 191
imp 8230 89
imp 8229 8231
imp 8232 89
* 5 848
= 8234 5819
imp 8233 8235
imp 8228 8236
imp 5325 8237
all 8238
imp 5361 2097
imp 3711 3176
imp 8241 89
imp 8242 89
imp 5367 8243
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
imp 5366 8257
imp 8258 89
imp 8240 8259
imp 8260 89
= 3665 1222
imp 8262 89
all 8263
imp 8264 89
imp 8265 1306
= 3561 798
imp 8267 89
all 8268
imp 8269 89
+ 1648 112
= 8271 1084
= 169 4881
imp 8273 89
all 8274
imp 8275 89
imp 8276 297
all 8277
all 8278
s 3146
* 8280 5
s 8281
= 637 8282
imp 8283 89
all 8284
imp 8285 89
* 1 8282
+ 8287 127
= 17 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8286 8293
imp 8294 89
imp 8295 89
imp 8279 8296
imp 8297 89
imp 8298 89
imp 258 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 1378
imp 8308 89
imp 8309 89
imp 3711 8310
imp 8311 89
imp 8312 89
imp 8272 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8270 8327
imp 8328 89
imp 8266 8329
imp 8330 89
imp 5366 5297
= 4953 765
imp 8333 89
all 8334
imp 8335 89
imp 8336 191
imp 8337 89
imp 8332 8338
imp 8339 89
* 5 1022
= 8341 70
imp 8340 8342
imp 8331 8343
imp 8261 8344
all 8345
all 8346
= 4861 127
imp 8348 89
all 8349
imp 8350 89
imp 8351 2097
= 128 1036
imp 8353 89
all 8354
imp 8355 89
= 1639 1047
imp 4908 2107
imp 8358 89
imp 8359 89
imp 8357 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8356 8374
imp 8375 89
imp 8352 8376
imp 8377 89
= 4861 636
imp 8379 89
all 8380
imp 8381 89
imp 8382 1306
= 637 1036
imp 8384 89
all 8385
imp 8386 89
= 1733 1047
imp 4908 2132
imp 8389 89
imp 8390 89
imp 8388 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8387 8405
imp 8406 89
imp 8383 8407
imp 8408 89
imp 8356 3738
= 5064 127
imp 8411 89
all 8412
imp 8413 89
imp 8414 191
imp 8415 89
imp 8410 8416
imp 8417 89
imp 8418 2165
imp 8409 8419
imp 8378 8420
all 8421
all 8422
all 8423
spec 2172 446 3202
spec 8424 127 8425
spec 8347 17 8426
spec 8239 5 8427
spec 8162 1 8428
mp 6261 8429 3202
mp 8087 8430 3202
mp 7904 8431 3202
refl 7932
law 8433
subst 8032 7932 70 8432 8434
= 113 112
imp 8436 89
all 8437
imp 8438 89
= 128 127
imp 8440 89
all 8441
imp 8442 89
= 7952 2240
imp 8444 89
all 8445
imp 8446 89
imp 3818 8447
imp 8443 8448
= 2155 446
imp 8450 89
all 8451
imp 8452 89
+ 8010 1
= 8454 8001
imp 8455 89
all 8456
imp 8457 89
imp 108 8458
imp 8453 8459
all 8460
* 590 17
+ 8462 1
= 8463 148
imp 8464 89
all 8465
imp 8466 89
imp 108 8467
imp 4157 8468
all 8469
all 8470
spec 157 17 3202
spec 8471 17 8472
spec 8461 636 8473
spec 8449 1 8474
spec 92 17 3202
mp 8439 8475 8476
+ 638 446
+ 8478 1
+ 5 446
= 8479 8480
imp 8481 89
all 8482
imp 8483 89
+ 848 5
+ 8485 1
= 8486 18
imp 8487 89
all 8488
imp 8489 89
imp 8490 3397
+ 1022 5
+ 8492 1
= 8493 18
imp 8494 89
all 8495
imp 8496 89
imp 8497 3824
all 8498
spec 166 636 3202
spec 8499 1 8500
spec 8491 127 8501
+ 848 590
+ 8503 1
= 8504 5
imp 8505 89
all 8506
imp 8507 89
+ 1 127
= 590 1
+ 1 446
= 2155 8511
spec 15 127 3202
spec 8512 1 8513
mp 7900 3202 3202
intro 8515
intro 8516
mp 7903 3202 8517
intro 8518
dne 8519
= 8479 590
imp 8521 89
all 8522
imp 8523 89
= 2155 8478
imp 8525 89
all 8526
imp 8527 89
= 1030 8503
imp 8529 89
all 8530
imp 8531 89
imp 8508 7013
imp 8532 8533
imp 108 4162
imp 7911 8535
all 8536
+ 636 127
spec 125 127 3202
spec 8537 8538 8539
spec 8534 446 8540
+ 127 636
= 8542 8538
spec 8526 636 3202
+ 446 638
= 8545 1
+ 127 127
+ 51 8547
= 1 8478
= 8478 1
+ 51 127
+ 8551 127
+ 7159 1
+ 51 2155
= 8553 8554
spec 3957 127 3958
spec 8555 127 8556
= 8478 8511
= 638 1
+ 127 51
spec 8512 51 8513
= 1 7162
= 7162 1
s 6693
+ 446 0
s 8565
= 8566 193
add0 127
law 8568
refl 8564
law 8570
subst 8567 6693 127 8569 8571
addS 127 0
law 8573
subst 8563 8564 636 8572 8574
refl 8560
law 8576
subst 8562 8560 636 8575 8577
subst 8559 8560 8551 8561 8578
refl 8538
law 8580
subst 8558 636 8551 8579 8581
subst 8550 8552 8548 8557 8582
subst 8549 8538 8548 8583 8581
+ 127 8551
+ 446 313
= 8586 8554
+ 590 8
+ 5 1030
= 8588 8589
all 8590
spec 34 127 3202
spec 8591 51 8592
spec 8587 127 8593
= 8545 2155
refl 8542
law 8596
subst 8595 636 8551 8579 8597
subst 8546 8585 8548 8594 8598
subst 8546 8548 8538 8584 8599
mp 8543 8544 8600
intro 8601
mp 8528 8541 8602
all 3384
imp 8604 89
= 8479 2732
imp 8606 89
all 8607
imp 8608 89
= 8504 2855
imp 8610 89
all 8611
imp 8612 89
= 3468 5
imp 8614 89
all 8615
imp 8616 89
imp 8617 8508
imp 8613 8618
+ 1022 597
+ 8620 1
= 8621 17
imp 8622 89
all 8623
imp 8624 89
= 8621 5
imp 8626 89
all 8627
imp 8628 89
imp 108 8629
imp 8625 8630
all 8631
spec 125 8538 3202
spec 8632 2310 8633
spec 8619 446 8634
= 8479 8478
imp 8636 89
all 8637
imp 8638 89
= 8504 8503
imp 8640 89
all 8641
imp 8642 89
imp 8508 8508
imp 8643 8644
spec 8632 8538 8633
spec 8645 2310 8646
= 8538 8538
imp 8550 8508
spec 110 8538 3202
spec 8649 8538 8650
mp 8648 8651 8581
mp 8639 8647 8652
+ 8547 1
= 8654 2732
imp 8655 89
all 8656
imp 8657 89
= 8479 8547
imp 8659 89
all 8660
imp 8661 89
+ 446 446
= 8504 8663
imp 8664 89
all 8665
imp 8666 89
+ 8663 1
= 8668 5
imp 8669 89
all 8670
imp 8671 89
imp 8672 8508
imp 8667 8673
+ 112 112
spec 8632 8675 8633
spec 8674 2310 8676
= 8504 553
imp 8678 89
all 8679
imp 8680 89
imp 7013 8681
imp 5963 8682
= 5972 4069
imp 8684 89
all 8685
imp 8686 89
imp 108 8687
imp 1027 8688
all 8689
+ 1222 17
+ 8691 1
= 8692 135
imp 8693 89
all 8694
imp 8695 89
imp 108 8696
imp 3620 8697
all 8698
all 8699
spec 144 636 3202
spec 8700 112 8701
spec 8690 127 8702
spec 8683 112 8703
mp 1633 8704 3202
= 2155 638
imp 8706 89
all 8707
imp 8708 89
= 1030 848
imp 8710 89
all 8711
imp 8712 89
imp 3818 7013
imp 8713 8714
spec 8537 636 8539
spec 8715 112 8716
spec 102 127 3202
mp 8709 8717 8718
mp 1633 8719 3202
mp 2159 8705 8720
mp 8662 8677 8721
= 8675 2310
= 8547 1
imp 8724 8672
spec 110 8675 3202
spec 8725 2310 8726
= 1 2732
= 2732 1
* 3229 127
= 8730 1
* 51 127
+ 8732 8732
= 8733 1
+ 127 8732
= 8735 128
spec 56 112 3202
refl 3239
law 8738
subst 8736 3235 112 8737 8739
+ 1 8732
= 8733 8741
refl 3236
law 8743
subst 8742 3235 112 8737 8744
subst 8734 3239 8675 8740 8745
spec 3253 112 3260
subst 8731 3236 8675 8746 8747
= 2732 5584
refl 2310
law 8750
subst 8749 242 3229 3280 8751
subst 8729 3231 8675 8748 8752
subst 8728 2310 8675 8753 8751
mp 8723 8727 8754
mp 8658 8722 8755
mp 8609 8653 8756
mp 8609 8635 8757
= 3838 597
imp 8759 89
imp 2309 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 2305 8765
imp 8766 89
imp 3836 8767
imp 8768 89
all 8760
imp 8770 89
imp 8769 8771
= 2174 765
imp 8773 89
imp 501 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 322 8779
imp 8780 89
imp 2289 8781
imp 8782 89
all 8774
imp 8784 89
imp 8783 8785
all 8786
spec 2298 446 3202
spec 8787 242 8788
spec 8772 112 8789
mp 3393 8790 3202
mp 8605 8758 8791
mp 8524 8603 8792
mp 6239 8520 8793
subst 6586 128 446 8794 6588
subst 8510 128 8509 8514 8795
subst 8508 446 8509 8796 8792
mp 8484 8502 8797
mp 3321 8477 8798
subst 7956 70 7932 8435 8799
mp 7939 8031 8800
mp 7931 7933 8801
intro 8802
mp 7921 7924 8803
mp 117 3202 8804
intro 8805
gen 8806
mp 7906 7920 8807
intro 8808
dne 8809
intro 8810
intro 8811
intro 8812
intro 8813
gen 8814
gen 8815
gen 8816
gen 8817
gen 8818
mp 2331 7899 8819
intro 8820
imp 2201 89
all 8822
= 1 127
imp 1306 8824
= 2209 446
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 234 8830
imp 8831 89
imp 322 8832
imp 8833 89
imp 8825 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
spec 2224 17 3202
spec 8839 5 8840
all 2266
imp 8842 89
spec 2266 1 3202
imp 2804 2097
= 5756 446
imp 8846 89
imp 2239 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 441 8852
imp 8853 89
imp 8845 8854
imp 8855 89
imp 2804 8824
+ 5819 5
= 8858 446
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 2263 8863
imp 8864 89
imp 441 8865
imp 8866 89
imp 8857 8867
imp 8868 89
imp 8869 2265
imp 8856 8870
imp 1028 1306
= 313 446
imp 8873 89
all 8874
imp 8875 89
= 7 590
imp 8877 89
all 8878
imp 8879 89
= 8454 590
imp 8881 89
imp 8880 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8876 8887
imp 8888 89
imp 8872 8889
imp 8890 89
= 1 446
imp 1028 8892
* 446 1
+ 8894 5
= 8895 590
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 2239 8900
imp 8901 89
imp 8876 8902
imp 8903 89
imp 8893 8904
imp 8905 89
imp 8906 2242
imp 8891 8907
all 8908
= 2264 597
imp 8910 89
imp 2263 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 571 8916
imp 8917 89
imp 2259 8918
imp 8919 89
= 1 590
imp 2097 8921
= 2190 597
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 501 8927
imp 8928 89
imp 571 8929
imp 8930 89
imp 8922 8931
imp 8932 89
= 2174 590
imp 8933 8934
imp 8920 8935
all 8936
all 8937
spec 2287 112 3202
spec 8938 17 8939
spec 8909 5 8940
spec 8871 1 8941
mp 2275 8942 3202
mp 2201 8943 3202
mp 2175 8844 8944
intro 8945
mp 8843 3202 8946
intro 8947
gen 8948
mp 8823 8841 8949
intro 8950
dne 8951
intro 8952
gen 8953
gen 8954
gen 8955
mp 2299 8821 8956
intro 8957
imp 2097 89
imp 8869 2268
imp 8856 8960
imp 441 8961
imp 8906 2245
imp 8891 8963
imp 8876 8964
all 8965
imp 8934 89
imp 501 8967
imp 8968 89
imp 8933 8969
imp 8920 8970
imp 571 8971
all 8972
all 8973
spec 2281 112 3202
spec 8974 17 8975
spec 8966 5 8976
spec 8962 1 8977
= 0 17
imp 8979 89
= 2 112
imp 8981 89
all 8982
imp 8983 89
= 0 1
imp 8985 89
imp 8986 326
imp 97 8987
spec 210 0 3202
spec 8988 17 8989
spec 97 17 3202
mp 8984 8990 8991
refl 0
law 8993
subst 191 0 17 3202 8994
mp 2097 3202 8995
intro 8996
mp 8980 8992 8997
mp 571 8978 8998
mp 2275 8999 3202
mp 2201 9000 3202
mp 2177 9001 5864
intro 9002
dne 9003
mp 2175 3202 9004
intro 9005
mp 2189 3202 3202
intro 9007
intro 9008
mp 2200 3202 9009
intro 9010
dne 9011
mp 2097 9012 3202
spec 3 1 3202
= 430 1
* 0 5
spec 49 5 3202
= 430 5586
refl 69
law 9019
subst 9018 17 0 3202 9020
subst 9015 9016 0 9017 9021
subst 5693 69 0 9022 5695
subst 5675 2 1 9014 9023
subst 5675 1 112 9013 9024
mp 2175 3202 9025
intro 9026
mp 8959 9006 9027
intro 9028
dne 9029
intro 9030
intro 9031
gen 9032
gen 9033
gen 9034
gen 9035
mp 2288 8958 9036
intro 9037
mp 2272 3202 3202
intro 9039
intro 9040
mp 2274 3202 9041
intro 9042
dne 9043
mp 571 9044 3202
= 523 127
imp 9046 89
imp 5755 9047
imp 9048 89
+ 5819 17
= 9050 446
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 5755 9055
imp 9056 89
imp 2229 9052
imp 9058 89
+ 5729 1
= 9060 590
imp 9061 89
imp 8880 9062
imp 9063 89
= 112 1
= 5 17
imp 9066 89
imp 9065 9067
+ 2230 5
= 9069 446
imp 9070 89
imp 589 9071
imp 9072 89
+ 5729 17
= 9074 590
imp 9075 89
imp 4110 9076
imp 9077 89
+ 8001 1
= 9079 590
imp 9080 89
imp 8880 9081
imp 9082 89
= 127 5
imp 9084 2248
imp 9085 89
imp 9083 9086
imp 9078 9087
* 590 446
+ 9089 112
= 9090 597
imp 9091 89
imp 4114 9092
imp 9093 89
* 590 5
+ 9095 1
= 9096 597
imp 9097 89
imp 4167 9098
imp 9099 89
= 446 5
imp 9065 89
imp 9101 9102
imp 9103 89
imp 9100 9104
imp 9094 9105
all 9106
= 740 765
imp 9108 89
all 9109
imp 9110 89
* 597 590
+ 9112 17
= 9113 765
imp 9114 89
imp 9111 9115
imp 9116 89
= 7 765
imp 9118 89
all 9119
imp 9120 89
* 597 5
+ 9122 1
= 9123 765
imp 9124 89
imp 9121 9125
imp 9126 89
= 590 5
imp 9128 2248
imp 9129 89
imp 9127 9130
imp 9117 9131
all 9132
all 9133
= 740 798
imp 9135 89
all 9136
imp 9137 89
* 765 112
+ 9139 17
= 9140 798
imp 9141 89
imp 9138 9142
imp 9143 89
= 7 798
imp 9145 89
all 9146
imp 9147 89
* 765 5
+ 9149 1
= 9150 798
imp 9151 89
imp 9148 9152
imp 9153 89
imp 9154 2250
imp 9144 9155
all 9156
all 9157
all 9158
= 2231 1036
imp 9160 89
imp 2229 9161
imp 9162 89
= 2241 1036
imp 9164 89
imp 2239 9165
imp 9166 89
imp 9167 2250
imp 9163 9168
all 9169
all 9170
all 9171
all 9172
spec 2257 446 3202
spec 9173 127 9174
spec 9159 112 9175
spec 9134 5 9176
spec 9107 1 9177
spec 9088 17 9178
mp 9073 9179 3202
mp 9059 9180 3202
mp 9066 3202 3202
intro 9182
intro 9183
mp 9068 9181 9184
intro 9185
dne 9186
subst 9064 5 17 9187 3202
intro 9188
mp 2229 3202 3202
mp 9051 9190 3202
intro 9191
mp 9059 9189 9192
mp 2235 3202 9193
intro 9194
gen 9195
mp 9053 3202 9196
intro 9197
dne 9198
intro 9199
mp 9054 3202 3202
intro 9201
intro 9202
mp 9056 3202 9203
intro 9204
dne 9205
mp 9054 9200 9206
intro 9207
mp 5755 3202 3202
intro 9209
intro 9210
mp 9056 3202 9211
intro 9212
dne 9213
mp 5755 9208 9214
intro 9215
= 5 127
imp 2804 9217
imp 441 9057
imp 9219 89
imp 9218 9220
mp 9219 3202 3202
intro 9222
intro 9223
mp 9221 3202 9224
intro 9225
dne 9226
mp 441 9227 3202
mp 9057 9216 9228
intro 9229
mp 2265 3202 3202
intro 9231
intro 9232
mp 2267 3202 9233
intro 9234
dne 9235
mp 2265 9230 9236
intro 9237
mp 2263 3202 3202
intro 9239
intro 9240
mp 2267 3202 9241
intro 9242
dne 9243
mp 2263 9238 9244
intro 9245
mp 2268 9246 3202
mp 9049 3202 9247
intro 9248
gen 9249
mp 2270 9045 9250
intro 9251
dne 9252
intro 9253
intro 9254
intro 9255
gen 9256
gen 9257
gen 9258
gen 9259
mp 2282 9038 9260
intro 9261
= 446 193
imp 9263 89
all 9264
spec 419 127 3202
= 313 380
imp 9267 89
all 9268
imp 9269 89
= 313 636
imp 9271 89
all 9272
imp 9273 89
imp 3785 326
imp 9274 9275
imp 108 326
imp 322 9277
all 9278
spec 125 51 3202
spec 9279 168 9280
spec 9276 127 9281
imp 97 317
spec 175 0 3202
spec 9283 17 9284
mp 8984 9285 8991
mp 9270 9282 9286
intro 9190
intro 9288
mp 2234 3202 9289
intro 9290
dne 9291
mp 2229 9287 9292
mp 8876 9266 9293
= 127 17
imp 2246 89
imp 9295 9296
imp 9297 89
= 637 6
imp 9299 89
all 9300
imp 9301 89
* 193 127
+ 9303 112
= 9304 590
imp 9305 89
imp 9302 9306
imp 9307 89
* 193 17
+ 9309 5
= 9310 590
imp 9311 89
imp 173 9312
imp 9313 89
= 2155 112
imp 9315 89
all 9316
imp 9317 89
= 446 1
imp 6888 9319
imp 7013 9320
spec 214 127 3202
spec 9321 17 9322
= 740 168
imp 9324 89
all 9325
imp 9326 89
* 6 112
+ 9328 17
= 9329 597
+ 58 127
= 9331 597
imp 9332 445
imp 9330 9333
imp 9327 9334
+ 278 112
= 9336 765
+ 979 446
= 9338 765
imp 9339 204
imp 9337 9340
imp 1906 9341
all 9342
+ 2088 127
= 9344 798
= 662 798
imp 9346 204
imp 9345 9347
imp 1727 9348
all 9349
all 9350
= 644 1036
= 647 1036
imp 9353 204
imp 9352 9354
imp 642 9355
all 9356
all 9357
all 9358
= 644 1179
= 647 1179
imp 9361 204
imp 9360 9362
imp 642 9363
all 9364
all 9365
all 9366
all 9367
spec 656 590 3202
spec 9368 1 9369
spec 9359 5 9370
spec 9351 112 9371
spec 9343 17 9372
spec 9335 127 9373
mp 173 9374 3202
mp 9311 9375 3202
mp 9305 9376 3202
mp 9318 9323 9377
= 1046 168
imp 9379 89
all 9380
imp 9381 89
* 6 446
+ 9383 127
= 9384 597
+ 58 17
= 9386 597
imp 9387 6888
imp 9385 9388
imp 9382 9389
= 2352 380
imp 9391 89
all 9392
imp 9393 89
+ 278 446
= 9395 765
+ 979 112
= 9397 765
imp 9398 204
imp 9396 9399
imp 9394 9400
all 9401
= 1023 636
imp 9403 89
all 9404
imp 9405 89
+ 2088 590
= 9407 798
imp 9408 9347
imp 9406 9409
all 9410
all 9411
spec 9359 112 9370
spec 9412 5 9413
spec 9402 127 9414
spec 9390 17 9415
mp 9302 9416 3202
mp 9305 9417 3202
mp 9311 9418 3202
mp 2468 9378 9419
mp 9295 3202 9420
+ 9303 5
= 9304 9422
= 8509 42
imp 9424 9295
= 8511 13
imp 9426 9101
all 9427
spec 46 112 3202
spec 9428 5 9429
spec 9425 9303 9430
= 9384 1
= 597 1
= 9329 9386
refl 127
law 9435
subst 8892 127 17 9420 9436
refl 9310
law 9438
subst 9434 17 127 9437 9439
= 1 9329
subst 9441 9310 590 3202 9439
subst 9433 9310 9422 9440 9442
subst 9432 590 9422 9443 3202
mp 9423 9431 9444
mp 2246 9421 9445
intro 9446
intro 9447
mp 9311 3202 3202
intro 9449
intro 9450
mp 9313 3202 9451
intro 9452
dne 9453
mp 9311 9448 9454
intro 9455
mp 173 3202 3202
intro 9457
intro 9458
mp 9313 3202 9459
intro 9460
dne 9461
mp 173 9456 9462
intro 9463
+ 3263 17
= 9465 597
imp 9466 89
imp 3780 9467
imp 9468 89
subst 9469 446 193 3202 3202
mp 9314 9464 9470
intro 9471
mp 9305 3202 3202
intro 9473
intro 9474
mp 9307 3202 9475
intro 9476
dne 9477
mp 9305 9472 9478
intro 9479
mp 9302 3202 3202
intro 9481
intro 9482
mp 9307 3202 9483
intro 9484
dne 9485
mp 9302 9480 9486
intro 9487
* 1 446
+ 9489 127
= 9490 597
imp 9491 89
imp 3321 9492
imp 9493 89
subst 9494 446 193 3202 3202
mp 9308 9488 9495
mp 9298 3202 9496
intro 9497
gen 9498
mp 9265 9294 9499
intro 9500
dne 9501
intro 9502
intro 9503
gen 9504
gen 9505
gen 9506
gen 9507
gen 9508
gen 9509
mp 2258 9262 9510
intro 9511
= 2174 127
imp 9513 89
imp 501 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 326 9522
spec 2186 5 3202
spec 9523 1 9524
spec 8988 1 8989
mp 97 9526 4432
subst 191 0 1 3202 8994
mp 191 3202 9528
intro 9529
mp 8986 9527 9530
mp 326 9525 9531
imp 8823 89
imp 8869 89
all 9534
imp 9535 89
spec 9534 1 3202
imp 2268 8869
imp 2245 8906
all 9539
imp 8969 8933
all 9541
all 9542
spec 2205 112 3202
spec 9543 17 9544
spec 9540 5 9545
spec 9538 1 9546
mp 2178 9547 3202
mp 2201 9537 9548
intro 9549
mp 9536 3202 9550
intro 9551
gen 9552
mp 2180 3202 9553
intro 9554
dne 9555
mp 9533 3202 9556
intro 9557
gen 9558
mp 2183 9532 9559
intro 9560
dne 9561
mp 2223 3202 9562
intro 9563
= 5 5
imp 191 9565
+ 59 17
= 9567 17
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 186 9572
imp 9573 89
imp 326 9574
imp 9575 89
imp 9566 9576
imp 9577 89
spec 2221 5 3202
refl 5
law 9580
intro 9581
mp 9566 3202 9582
imp 326 8986
spec 189 0 3202
spec 9584 1 9585
mp 326 9586 3202
= 1 5
refl 1
law 9589
subst 9588 1 0 3202 9590
mp 8985 9587 9591
intro 9592
dne 9593
intro 9594
mp 9575 9583 9595
intro 9596
mp 9578 9579 9597
intro 9598
mp 2223 3202 9599
intro 9600
mp 192 9564 9601
intro 9602
dne 9603
gen 9604
gen 9605
mp 2225 9512 9606
intro 9607
spec 9584 17 9585
= 313 168
imp 9610 89
all 9611
imp 9612 89
imp 186 326
imp 9613 9614
spec 9279 193 9280
spec 9615 17 9616
spec 9283 1 9284
mp 97 9618 4432
mp 317 9617 9619
mp 501 9620 5875
mp 571 9609 9621
subst 2188 17 0 3202 4430
mp 8979 9622 9623
intro 9624
dne 9625
intro 9626
mp 2189 3202 9627
mp 501 3202 5875
spec 2192 5 3202
mp 2175 9630 5867
intro 9631
mp 2194 9629 9632
intro 9633
intro 9634
mp 2198 9628 9635
intro 9636
intro 9637
gen 9638
gen 9639
gen 9640
gen 9641
mp 2206 9608 9642
intro 9643
spec 419 1 3202
mp 326 9645 3202
+ 148 1
= 9647 127
imp 9648 89
imp 2263 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
= 2174 446
imp 9658 89
imp 501 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
subst 2207 5 193 3202 9581
= 7 168
imp 9669 89
all 9670
imp 9671 89
+ 979 5
= 9673 127
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
imp 9680 89
all 9681
spec 397 1 3202
spec 396 17 9683
= 7 636
imp 9685 89
all 9686
imp 9687 89
+ 2088 1
= 9689 446
imp 9690 89
imp 9688 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
= 7 638
imp 9700 89
all 9701
imp 9702 89
+ 643 1
= 9704 590
imp 9705 89
imp 9703 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
spec 9712 1 3202
imp 661 9675
imp 9716 89
spec 9694 5 3202
mp 661 3202 3202
mp 9674 9719 3202
intro 9720
mp 9717 9718 9721
intro 9722
mp 9696 9715 9723
intro 9724
mp 9714 3202 9725
intro 9726
gen 9727
mp 9676 3202 9728
intro 9729
dne 9730
intro 9731
mp 9677 3202 3202
intro 9733
intro 9734
mp 9679 3202 9735
intro 9736
dne 9737
mp 9677 9732 9738
intro 9739
mp 9672 3202 3202
intro 9741
intro 9742
mp 9679 3202 9743
intro 9744
dne 9745
mp 9672 9740 9746
intro 9747
mp 9680 9748 3202
mp 9699 3202 9749
intro 9750
gen 9751
mp 9682 9684 9752
intro 9753
dne 9754
subst 9667 193 5 9668 9755
mp 9657 3202 9756
intro 9757
gen 9758
mp 196 9646 9759
intro 9760
dne 9761
intro 9762
gen 9763
gen 9764
mp 2187 9644 9765
intro 9766
imp 1633 89
* 17 380
+ 2164 9769
+ 70 9769
= 9770 9771
+ 7977 1
= 9773 9647
= 7977 148
imp 9774 9775
= 7935 8
= 7934 5
imp 9777 9778
all 9779
spec 40 2164 3202
spec 9780 70 9781
spec 9776 9769 9782
* 112 636
+ 7977 9784
= 9785 1
* 18 380
* 5768 636
= 9788 1
* 636 17
* 193 112
+ 148 9784
= 9791 9792
= 1 5761
mp 2154 3202 3202
intro 9795
intro 9796
mp 2162 3202 9797
intro 9798
dne 9799
imp 3818 89
imp 9801 6888
spec 240 127 3202
spec 9802 112 9803
mp 9768 9804 3202
mp 1638 9800 9805
refl 113
law 9807
subst 9794 113 127 9806 9808
subst 8892 127 113 9809 9436
s 5761
* 9811 112
= 9812 1
+ 17 5687
+ 5586 9814
= 1 9792
= 9792 1
+ 5586 9769
+ 5573 9784
+ 5573 1
= 9819 9820
= 9784 1
* 17 3931
* 112 8551
= 9824 1
+ 5799 5687
* 112 127
+ 5801 9827
+ 1 9827
= 9828 9829
refl 9826
law 9831
subst 9830 5799 17 5810 9832
spec 5817 112 5824
subst 9825 9826 9814 9833 9834
= 9784 335
= 128 8509
spec 15 112 3202
spec 9837 51 9838
= 1 8560
= 8560 1
= 8564 193
refl 3977
law 9843
subst 9842 3976 112 6915 9844
addS 112 0
law 9846
subst 9841 3977 380 9845 9847
refl 3971
law 9849
subst 9840 3971 380 9848 9850
subst 5669 3971 3931 9839 9851
refl 9769
law 9853
subst 9836 380 3931 9852 9854
subst 9822 9823 9814 9835 9855
refl 9818
law 9857
subst 9821 9769 9814 9856 9858
+ 1 9784
= 9792 9860
spec 5679 1 5680
refl 9771
law 9863
subst 9861 70 5586 9862 9864
subst 9817 9818 9815 9859 9865
subst 9816 9771 9815 9866 9864
+ 51 3967
* 9868 17
+ 5 127
+ 51 9870
* 9871 112
= 9872 1
+ 5586 5687
+ 17 9874
+ 112 9820
+ 5573 113
= 9876 9877
spec 3945 5586 3946
spec 9878 5687 9879
* 3967 17
+ 3233 9881
* 9870 112
+ 3235 9883
= 9884 1
+ 17 9881
+ 112 9883
= 9887 113
= 9883 1
+ 5586 430
+ 5573 2230
= 9891 9820
= 5819 5584
spec 66 112 3202
spec 9893 17 9894
refl 9890
law 9896
subst 9892 430 5687 9895 9897
* 9870 1
+ 59 5819
= 9899 9900
spec 80 1 3202
spec 79 112 9902
spec 9901 17 9903
subst 9889 9890 9874 9898 9904
refl 9886
law 9906
subst 9888 9881 9874 9905 9907
+ 1 9883
= 9884 9909
refl 9882
law 9911
subst 9910 3233 17 3241 9912
subst 9885 9886 9875 9908 9913
* 9871 1
+ 55 9899
= 9915 9916
spec 3258 3967 3259
spec 9917 17 9918
subst 9873 9882 9875 9914 9919
subst 9873 9875 9815 9880 9920
= 9812 3263
s 113
= 9811 1
+ 3967 51
+ 9870 51
= 9926 1
+ 1 3931
+ 5 313
= 9929 3955
spec 34 1 3202
spec 33 51 9931
spec 9930 112 9932
+ 1 3971
+ 5 8560
= 9935 8
refl 9934
law 9937
subst 9936 3971 3931 9839 9938
+ 9870 1
= 9940 3943
spec 23 1 3202
spec 22 112 9942
spec 9941 51 9943
subst 9927 9934 9928 9939 9944
subst 9927 9928 9868 9933 9945
s 3967
= 1 9926
+ 3967 0
s 9949
+ 9870 0
s 9951
= 9952 193
add0 3967
law 9954
refl 9950
law 9956
subst 9953 9949 3967 9955 9957
addS 3967 0
law 9959
subst 9927 9950 9947 9958 9960
refl 9925
law 9962
subst 9948 9925 9947 9961 9963
= 9811 193
spec 9837 1 9838
refl 9923
law 9967
subst 9965 113 3967 9966 9968
subst 9924 9947 9925 9964 9969
subst 9924 9925 9868 9946 9970
* 9923 17
refl 9972
law 9973
subst 9922 9923 9868 9971 9974
subst 9813 9869 9815 9921 9975
subst 9813 9815 9771 9867 9976
subst 9793 113 127 9810 9977
* 638 112
= 1 9979
= 18 0
imp 1799 9981
* 59 5251
= 9983 17
imp 9984 89
imp 1146 9985
imp 9986 89
imp 9987 89
imp 1769 9988
imp 9989 89
imp 9990 89
imp 1836 9991
imp 9992 89
imp 9993 89
imp 1801 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 642 10008
imp 10009 89
imp 9982 10010
imp 10011 89
imp 5963 2804
imp 2388 4624
imp 10014 89
imp 10015 89
imp 6240 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 6239 10030
imp 10031 89
imp 10013 10032
imp 10033 89
s 848
+ 10035 1
= 10036 638
imp 10037 89
all 10038
imp 10039 89
imp 10040 191
= 1046 848
imp 10042 89
all 10043
imp 10044 89
= 8038 1187
= 1046 8104
imp 10047 89
all 10048
imp 10049 89
+ 8109 446
= 17 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10050 10056
imp 10057 89
imp 10058 89
imp 8101 10059
imp 10060 89
imp 10061 89
imp 258 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 8063 1272
imp 10071 89
imp 10072 89
imp 10070 10073
imp 10074 89
imp 10075 89
imp 10046 10076
imp 10077 89
imp 10078 89
all 10079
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
imp 10045 10090
imp 10091 89
imp 10041 10092
imp 10093 89
* 1 636
= 9979 10095
imp 10094 10096
imp 10034 10097
s 1022
+ 10099 1
= 10100 848
imp 10101 89
all 10102
imp 10103 89
imp 10104 191
= 2352 1022
imp 10106 89
all 10107
imp 10108 89
= 8093 1321
= 1046 8179
imp 10111 89
all 10112
imp 10113 89
+ 8184 446
= 17 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10114 10120
imp 10121 89
imp 10122 89
imp 8176 10123
imp 10124 89
imp 10125 89
imp 258 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 8129 1272
imp 10135 89
imp 10136 89
imp 10134 10137
imp 10138 89
imp 10139 89
imp 10110 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10109 10154
imp 10155 89
imp 10105 10156
imp 10157 89
* 1 638
= 1120 10159
imp 10158 10160
imp 6849 10161
all 10162
s 1222
+ 10164 1
= 10165 380
imp 10166 89
all 10167
imp 10168 89
imp 10169 191
= 740 1222
imp 10171 89
all 10172
imp 10173 89
= 1912 1648
= 1046 8282
imp 10176 89
all 10177
imp 10178 89
+ 8287 446
= 17 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10179 10185
imp 10186 89
imp 10187 89
imp 8279 10188
imp 10189 89
imp 10190 89
imp 258 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 1951
imp 10200 89
imp 10201 89
imp 10175 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10174 10216
imp 10217 89
imp 10170 10218
imp 10219 89
= 1469 2089
imp 10220 10221
imp 6874 10222
all 10223
all 10224
spec 2095 127 3202
spec 10225 112 10226
spec 10163 17 10227
spec 10098 18 10228
mp 2128 10229 3202
imp 8036 191
imp 2388 10073
imp 10232 89
imp 10233 89
imp 8039 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 4190 10248
imp 10249 89
imp 10231 10250
imp 10251 89
= 113 0
imp 10040 10253
* 59 7024
= 10255 17
imp 10256 89
imp 1146 10257
imp 10258 89
imp 10259 89
imp 8063 10260
imp 10261 89
imp 10262 89
imp 10070 10263
imp 10264 89
imp 10265 89
imp 10046 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10045 10280
imp 10281 89
imp 10254 10282
imp 10283 89
imp 10252 10284
imp 10034 10285
imp 8091 191
imp 1075 10137
imp 10288 89
imp 10289 89
imp 8094 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 4222 10304
imp 10305 89
imp 10287 10306
imp 10307 89
imp 10104 216
imp 8129 1843
imp 10310 89
imp 10311 89
imp 10134 10312
imp 10313 89
imp 10314 89
imp 10110 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10109 10329
imp 10330 89
imp 10309 10331
imp 10332 89
imp 10308 10333
imp 6849 10334
all 10335
= 3561 380
imp 10337 89
all 10338
imp 10339 89
imp 10340 191
= 1912 1179
imp 3595 1951
imp 10343 89
imp 10344 89
imp 10342 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 9111 10359
imp 10360 89
imp 10341 10361
imp 10362 89
imp 10169 216
imp 10199 2010
imp 10365 89
imp 10366 89
imp 10175 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10174 10381
imp 10382 89
imp 10364 10383
imp 10384 89
imp 10363 10385
imp 6874 10386
all 10387
all 10388
spec 2036 127 3202
spec 10389 112 10390
spec 10336 17 10391
spec 10286 5 10392
mp 2128 10393 3202
mp 2153 10394 3202
mp 10012 10230 10395
refl 9790
law 10397
subst 9980 9790 9787 10396 10398
subst 9789 9790 9771 9978 10399
+ 5573 9814
+ 5 10401
= 1 9788
+ 5 17
* 10404 3931
+ 17 112
* 10406 8551
= 10407 1
+ 5 5573
+ 10409 9814
* 17 127
+ 17 10411
+ 10412 1
+ 10411 1
+ 17 10414
= 10413 10415
+ 112 8
= 159 10417
all 10418
spec 23 5 3202
spec 10419 5573 10420
spec 10416 9814 10421
* 5 3931
+ 10423 9823
* 17 8551
+ 10425 9824
= 10426 1
+ 10409 9823
+ 10412 9824
= 10429 10413
refl 10428
law 10431
subst 10430 9823 9814 9835 10432
+ 1 9824
= 10426 10434
= 10425 1
* 5 51
+ 10437 5573
+ 5799 10411
+ 1 10411
= 10439 10440
spec 53 5 3202
refl 10438
law 10443
subst 10441 10437 5 10442 10444
* 17 313
+ 5799 70
= 10446 10447
* 112 8
+ 148 335
= 10449 10450
all 10451
spec 74 5 3202
spec 10452 51 10453
spec 10448 112 10454
subst 10436 10438 10409 10445 10455
refl 10424
law 10457
subst 10435 10423 10409 10456 10458
subst 10427 10428 10410 10433 10459
* 10406 1
+ 70 335
= 10461 10462
* 135 1
+ 335 59
= 10464 10465
all 10466
spec 80 5 3202
spec 10467 17 10468
spec 10463 3931 10469
subst 10408 10424 10410 10460 10470
subst 10408 10410 10402 10422 10471
* 10404 380
* 10406 636
= 10474 10461
refl 10473
law 10476
subst 10475 380 3931 9852 10477
= 9788 10095
spec 3968 5 3969
refl 9787
law 10481
subst 10479 18 10404 10480 10482
subst 9789 10473 10405 10478 10483
subst 9789 10405 10402 10472 10484
subst 10403 9787 10402 10485 10482
+ 10409 9769
+ 10412 9784
= 10488 10413
refl 10487
law 10490
subst 10489 9769 9814 9856 10491
= 9785 9860
= 7977 1
= 7977 70
refl 2164
law 10496
subst 10495 380 3931 9852 10497
subst 10494 10423 10409 10456 10498
refl 9770
law 10500
subst 10493 2164 10409 10499 10501
subst 9786 10487 10410 10492 10502
subst 9786 10410 10402 10422 10503
subst 9786 10402 9787 10486 10504
subst 9786 9787 9771 10400 10505
mp 9772 9783 10506
mp 2165 3202 10507
intro 10508
= 7977 64
imp 6822 191
imp 5963 10511
imp 4338 191
imp 3824 10513
all 10514
spec 1300 127 3202
spec 10515 112 10516
spec 10512 17 10517
mp 1633 10518 3202
mp 2128 10519 3202
subst 2188 17 0 10520 4430
= 10095 9016
imp 10252 191
imp 8036 10523
spec 10515 380 10516
spec 10524 5 10525
= 128 636
imp 10527 89
all 10528
imp 10529 89
imp 3462 3818
imp 5963 10531
spec 3831 112 3833
spec 10532 380 10533
mp 1633 10534 3202
spec 102 112 3202
mp 10530 10535 10536
mp 1727 10526 10537
mp 2153 10538 3202
subst 2207 5 0 10539 9581
* 0 636
= 10541 1
= 1 9016
spec 49 1 3202
refl 48
law 10545
subst 10543 48 0 10544 10546
* 0 3931
spec 49 3931 3202
= 10541 48
* 0 380
refl 10551
law 10552
subst 10550 380 3931 9852 10553
subst 10542 10548 0 10549 10554
subst 10542 0 48 10547 10555
subst 10522 0 5 10540 10556
subst 10510 0 17 10521 10557
mp 2165 3202 10558
intro 10559
mp 9768 10509 10560
intro 10561
dne 10562
intro 10563
intro 10564
intro 10565
gen 10566
gen 10567
gen 10568
gen 10569
gen 10570
mp 2173 9767 10571
intro 10572
imp 1305 89
spec 3327 17 3328
mp 10574 10575 3202
= 9790 2164
imp 5350 89
all 10578
spec 892 127 3202
= 9979 7977
* 848 127
= 10582 7934
imp 1146 89
all 10584
spec 892 17 3202
* 1022 446
= 10587 7947
= 69 193
imp 10589 89
all 10590
= 59 0
imp 10592 89
spec 198 59 3202
= 0 59
spec 9584 59 9585
= 313 148
imp 10597 89
all 10598
imp 10599 89
imp 326 10600
imp 571 10601
spec 333 5 3202
spec 10602 1 10603
imp 4786 326
spec 991 590 3202
spec 10605 5 10606
mp 1372 10607 3202
mp 322 10604 10608
imp 4595 326
spec 991 112 3202
spec 10610 1 10611
mp 1146 10612 3202
mp 326 10609 10613
mp 330 10596 10614
= 1 69
refl 59
law 10617
subst 10616 59 0 3202 10618
mp 10595 10615 10619
intro 10620
mp 10593 10594 10621
* 1222 590
* 446 1022
= 10623 10624
* 10623 193
* 10624 193
= 10626 10627
* 1187 597
* 10629 193
* 590 1222
* 10631 193
= 10630 10632
= 10629 10631
imp 10633 10634
* 1321 765
* 10636 193
= 10637 221
= 10636 5
imp 10638 10639
all 10640
spec 229 10623 3202
spec 10641 10624 10642
spec 10635 1 10643
* 10629 1
* 10631 1
= 10645 10646
* 10629 430
= 10648 1
* 69 590
* 1222 10650
* 10624 69
* 430 597
* 1187 10653
= 10654 1
* 1222 112
* 1187 127
= 10657 1
* 1022 17
* 10659 5
* 10660 446
* 10656 17
* 10662 590
= 10663 1
* 17 446
* 5 10665
* 446 597
* 17 10667
* 5 10668
+ 10666 10669
* 10631 430
= 1 10671
= 10671 1
+ 446 10667
* 10674 5265
* 590 765
+ 590 10676
* 10677 5687
= 10678 1
* 446 5265
* 10667 5265
+ 10680 10681
* 590 5687
* 10676 5687
+ 10683 10684
= 10685 1
+ 10666 10681
* 112 590
* 17 10688
+ 10689 10684
+ 10689 1
= 10690 10691
= 10684 1
* 17 597
* 5 10694
* 446 10695
* 112 765
* 17 10697
* 590 10698
= 10699 1
* 446 10694
* 5 10701
* 590 10697
* 17 10703
= 10704 70
= 10703 1
* 10665 597
* 10688 1
* 590 1
* 112 10709
= 10708 10710
* 2240 1
* 127 59
= 10712 10713
all 10714
spec 86 17 3202
spec 10715 446 10716
spec 10711 597 10717
* 8010 597
* 590 112
* 10720 765
* 1 765
= 10721 10722
* 1 590
= 10709 10724
spec 66 446 3202
spec 10725 17 10726
refl 10719
law 10728
subst 10723 8010 10665 10727 10729
= 1 10721
* 10720 1
* 590 335
= 10732 10733
* 9122 1
* 597 59
= 10735 10736
all 10737
spec 86 446 3202
spec 10738 17 10739
spec 10734 597 10740
subst 10731 10719 10701 10741 10729
subst 10706 10719 10707 10730 10742
subst 10706 10707 10668 10718 10743
refl 10702
law 10745
subst 10705 10701 10668 10744 10746
* 5 446
* 10748 10694
* 17 590
* 10750 1
* 17 10709
= 10751 10752
* 148 1
* 112 59
= 10754 10755
all 10756
spec 86 5 3202
spec 10757 446 10758
spec 10753 10694 10759
* 8001 10694
* 8462 10697
* 1 10697
= 10762 10763
spec 10725 5 10726
refl 10761
law 10766
subst 10764 8001 10748 10765 10767
= 1 10762
* 8462 1
* 590 70
= 10770 10771
spec 10738 5 10739
spec 10772 10694 10773
subst 10769 10761 10696 10774 10767
subst 10700 10761 10749 10768 10775
subst 10700 10749 10702 10760 10776
subst 10700 10702 10669 10747 10777
* 597 5265
* 446 10779
* 765 5687
* 590 10781
= 10782 10709
= 10781 1
* 597 17
* 5 10785
* 17 9139
= 10787 70
* 765 1
= 10789 10722
spec 66 597 3202
spec 10790 17 10791
refl 10786
law 10793
subst 10788 10785 10694 10792 10794
* 5 597
* 10796 17
* 17 765
* 10798 1
* 17 10789
= 10799 10800
spec 10757 597 10758
spec 10801 17 10802
* 9122 17
* 765 17
* 10805 112
= 10806 3263
spec 10790 5 10791
refl 10804
law 10809
subst 10807 9122 10796 10808 10810
= 1 10806
* 10805 1
* 765 70
= 10813 10814
* 798 5
* 10816 1
* 798 59
= 10817 10818
all 10819
spec 86 597 3202
spec 10820 5 10821
spec 10815 17 10822
subst 10812 10804 10779 10823 10810
subst 10784 10804 10797 10811 10824
subst 10784 10797 10786 10803 10825
subst 10784 10786 10695 10795 10826
refl 10780
law 10828
subst 10783 10779 10695 10827 10829
* 10676 1
* 590 10789
= 10831 10832
spec 10738 597 10739
spec 10833 5265 10834
subst 10693 10780 10696 10830 10835
subst 10693 10696 10669 10778 10836
refl 10687
law 10838
subst 10692 10681 10669 10837 10839
+ 1 10684
= 10685 10841
= 10683 1
* 5 8010
* 17 10720
= 10845 70
refl 10844
law 10847
subst 10846 8010 10665 10727 10848
* 10748 17
spec 10753 17 10759
* 8001 17
* 8462 112
= 10853 3263
refl 10852
law 10855
subst 10854 8001 10748 10765 10856
= 1 10853
spec 10772 17 10773
subst 10858 10852 10680 10859 10856
subst 10843 10852 10850 10857 10860
subst 10843 10850 10844 10851 10861
subst 10843 10844 10666 10849 10862
refl 10682
law 10864
subst 10842 10680 10666 10863 10865
subst 10686 10687 10670 10840 10866
* 10677 1
+ 10709 10831
= 10868 10869
* 4115 1
* 597 1
+ 10872 59
= 10871 10873
all 10874
spec 80 446 3202
spec 10875 10667 10876
spec 10870 5265 10877
subst 10679 10682 10670 10867 10878
* 10674 69
* 10677 430
= 10881 10868
refl 10880
law 10883
subst 10882 69 5265 5681 10884
* 1 430
= 10671 10886
= 10631 1
+ 51 597
* 446 10889
+ 51 765
* 590 10891
= 10892 1
* 446 51
+ 10894 10667
* 590 51
+ 10896 10676
+ 1 10676
= 10897 10898
spec 53 446 3202
refl 10895
law 10901
subst 10899 10894 446 10900 10902
* 590 313
+ 10896 10709
= 10904 10905
* 597 8
+ 9122 10872
= 10907 10908
all 10909
spec 74 446 3202
spec 10910 51 10911
spec 10906 597 10912
subst 10893 10895 10674 10903 10913
= 10631 10709
= 1222 1
+ 597 51
+ 1 765
= 3131 10918
spec 15 597 3202
spec 10919 51 10920
+ 765 51
= 1 10922
= 10922 1
s 6708
+ 765 0
s 10926
= 10927 193
add0 597
law 10929
refl 10925
law 10931
subst 10928 6708 597 10930 10932
addS 597 0
law 10934
subst 10924 10925 1022 10933 10935
refl 10917
law 10937
subst 10923 10917 1022 10936 10938
subst 10916 10917 10889 10921 10939
refl 10624
law 10941
subst 10915 1022 10889 10940 10942
subst 10888 10890 10674 10914 10943
refl 10652
law 10945
subst 10887 10624 10674 10944 10946
subst 10673 10880 10675 10885 10947
subst 10673 10675 10670 10879 10948
subst 10672 10652 10670 10949 10946
+ 5265 10695
* 10951 446
+ 5687 10698
* 10953 590
= 10954 1
* 5265 446
* 10695 446
+ 10956 10957
* 5687 590
* 10698 590
+ 10959 10960
= 10961 1
+ 10666 10957
+ 10689 10960
= 10964 10691
= 10960 1
* 10694 446
* 5 10967
* 10697 590
* 17 10969
= 10970 70
= 10969 1
* 597 446
* 17 10973
* 765 590
* 112 10975
= 10976 335
spec 10790 446 10791
refl 10974
law 10979
subst 10977 10973 10667 10978 10980
* 10697 1
* 112 10789
= 10982 10983
spec 10715 597 10716
spec 10984 446 10985
subst 10972 10974 10668 10981 10986
refl 10968
law 10988
subst 10971 10967 10668 10987 10989
* 10698 1
* 17 10982
= 10991 10992
spec 10757 10694 10758
spec 10993 446 10994
subst 10966 10968 10669 10990 10995
refl 10963
law 10997
subst 10965 10957 10669 10996 10998
+ 1 10960
= 10961 11000
* 5687 1
* 17 335
= 11002 11003
spec 10757 17 10758
spec 11004 446 11005
refl 10958
law 11007
subst 11001 10956 10666 11006 11008
subst 10962 10963 10670 10999 11009
* 10953 1
+ 11002 10991
= 11011 11012
+ 9827 5
* 11014 1
* 9827 1
+ 11016 59
= 11015 11017
all 11018
spec 80 5265 3202
spec 11019 10695 11020
spec 11013 446 11021
subst 10955 10958 10670 11010 11022
= 10663 10724
= 10662 1
+ 17 10694
* 11026 5
+ 112 10697
* 11028 17
= 11029 1
* 10694 5
+ 69 11031
* 10697 17
+ 430 11033
= 11034 1
+ 5265 11031
+ 5687 11033
= 11037 5688
= 11033 1
* 17 10796
* 112 10798
= 11041 1
* 5265 597
spec 11004 597 11005
* 69 597
* 430 765
= 11046 10722
refl 11045
law 11048
subst 11047 69 5265 5681 11049
= 1 11046
* 430 1
* 112 70
= 11052 11053
spec 10715 5 10716
spec 11054 597 11055
subst 11051 11045 11040 11056 11049
subst 11042 11045 11043 11050 11057
subst 11042 11043 10695 11044 11058
* 17 9122
* 112 10805
= 11061 335
refl 11060
law 11063
subst 11062 9122 10796 10808 11064
spec 10984 5 10985
subst 11039 11060 11040 11065 11066
subst 11039 11040 10695 11059 11067
refl 11036
law 11069
subst 11038 11031 10695 11068 11070
+ 1 11033
= 11034 11072
refl 11032
law 11074
subst 11073 69 5265 5681 11075
subst 11035 11036 10951 11071 11076
* 11028 1
+ 335 10982
= 11078 11079
* 5761 1
+ 5819 59
= 11081 11082
all 11083
spec 80 17 3202
spec 11084 10694 11085
spec 11080 5 11086
subst 11030 11032 10951 11077 11087
= 10662 5586
= 10656 1
* 10889 17
* 10891 112
= 11092 1
+ 3233 10785
+ 3235 9139
= 11095 1
+ 17 10785
+ 112 9139
= 11098 113
refl 11097
law 11100
subst 11099 10785 10694 10792 11101
+ 1 9139
= 11095 11103
refl 11094
law 11105
subst 11104 3233 17 3241 11106
subst 11096 11097 11026 11102 11107
* 10891 1
+ 55 10789
= 11109 11110
spec 3258 597 3259
spec 11111 17 11112
subst 11093 11094 11026 11108 11113
= 10656 3263
refl 10659
law 11116
subst 11115 1022 10889 10940 11117
subst 11090 11091 11026 11114 11118
refl 10660
law 11120
subst 11089 10659 11026 11119 11121
subst 11025 11027 10951 11088 11122
refl 10661
law 11124
subst 11024 10660 10951 11123 11125
subst 10664 10952 10670 11023 11126
subst 10664 10670 10652 10950 11127
= 1 10663
* 1321 446
s 11130
+ 11131 1
= 11132 1744
imp 11133 89
all 11134
imp 11135 89
+ 1749 11130
= 17 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11136 11142
imp 11143 89
imp 11144 89
imp 1741 11145
imp 11146 89
imp 11147 89
imp 258 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
* 1648 590
s 11157
+ 11158 1
= 11159 1811
imp 11160 89
all 11161
imp 11162 89
+ 1816 11157
= 17 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 11171 89
imp 1808 11172
imp 11173 89
imp 11174 89
imp 258 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
+ 1022 127
= 11184 1222
+ 1921 1
= 11186 1222
imp 11187 89
all 11188
imp 11189 89
imp 11190 4792
= 3561 1187
imp 11192 89
all 11193
imp 11194 89
= 8271 1085
= 169 4968
imp 11197 89
all 11198
imp 11199 89
imp 11200 297
all 11201
all 11202
s 3684
* 11204 5
s 11205
= 1046 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 446
= 17 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
imp 11219 89
imp 11203 11220
imp 11221 89
imp 11222 89
imp 258 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 8307 4804
imp 11232 89
imp 11233 89
imp 11231 11234
imp 11235 89
imp 11236 89
imp 11196 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11195 11251
imp 11252 89
imp 11191 11253
imp 11254 89
+ 1742 1
= 11256 1187
imp 11257 89
all 11258
imp 11259 89
imp 11260 4866
= 3665 1321
imp 11262 89
all 11263
imp 11264 89
+ 1085 112
= 11266 1048
= 169 5079
imp 11268 89
all 11269
imp 11270 89
imp 11271 297
all 11272
all 11273
s 4881
* 11275 5
s 11276
= 1046 11277
imp 11278 89
all 11279
imp 11280 89
* 1 11277
+ 11282 446
= 17 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11281 11288
imp 11289 89
imp 11290 89
imp 11274 11291
imp 11292 89
imp 11293 89
imp 258 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
= 637 11206
imp 11303 89
all 11304
imp 11305 89
+ 11211 127
= 17 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11306 11312
imp 11313 89
imp 11314 89
imp 11203 11315
imp 11316 89
imp 11317 89
imp 258 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 4914
imp 11327 89
imp 11328 89
imp 11302 11329
imp 11330 89
imp 11331 89
imp 11267 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11265 11346
imp 11347 89
imp 11261 11348
imp 11349 89
+ 1222 446
= 11351 1187
* 1085 597
s 11353
+ 11354 1
= 11355 8104
imp 11356 89
all 11357
imp 11358 89
+ 8109 11353
= 17 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11359 11365
imp 11366 89
imp 11367 89
imp 8101 11368
imp 11369 89
imp 11370 89
imp 258 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
* 10656 1
* 11380 590
= 11381 10657
imp 5350 11382
imp 11183 11383
imp 11379 11384
imp 11352 11385
imp 11350 11386
+ 1809 1
= 11388 1321
imp 11389 89
all 11390
imp 11391 89
imp 11392 4951
= 4861 1648
imp 11394 89
all 11395
imp 11396 89
+ 1048 112
= 11398 3146
= 169 5184
imp 11400 89
all 11401
imp 11402 89
imp 11403 297
all 11404
all 11405
s 4968
* 11407 5
s 11408
= 1046 11409
imp 11410 89
all 11411
imp 11412 89
* 1 11409
+ 11414 446
= 17 11415
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 11413 11420
imp 11421 89
imp 11422 89
imp 11406 11423
imp 11424 89
imp 11425 89
imp 258 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
= 637 11277
imp 11435 89
all 11436
imp 11437 89
+ 11282 127
= 17 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11438 11444
imp 11445 89
imp 11446 89
imp 11274 11447
imp 11448 89
imp 11449 89
imp 258 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 5025
imp 11459 89
imp 11460 89
imp 11434 11461
imp 11462 89
imp 11463 89
imp 11399 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11397 11478
imp 11479 89
imp 11393 11480
imp 11481 89
+ 1187 590
= 11483 1321
* 1048 765
s 11485
+ 11486 1
= 11487 8179
imp 11488 89
all 11489
imp 11490 89
+ 8184 11485
= 17 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11491 11497
imp 11498 89
imp 11499 89
imp 8176 11500
imp 11501 89
imp 11502 89
imp 258 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
= 2905 11130
imp 4699 11512
imp 8129 11513
imp 11511 11514
imp 11484 11515
imp 11482 11516
all 11517
+ 8102 1
= 11519 1648
imp 11520 89
all 11521
imp 11522 89
= 765 0
imp 11523 11524
= 4946 1085
imp 11526 89
all 11527
imp 11528 89
+ 3146 112
= 11530 3684
s 5071
= 169 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 297
all 11537
all 11538
s 5079
* 11540 5
s 11541
= 1046 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 446
= 17 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
imp 11555 89
imp 11539 11556
imp 11557 89
imp 11558 89
imp 258 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
= 637 11409
imp 11568 89
all 11569
imp 11570 89
+ 11414 127
= 17 11572
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 11571 11577
imp 11578 89
imp 11579 89
imp 11406 11580
imp 11581 89
imp 11582 89
imp 258 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
* 59 1084
= 11592 17
imp 11593 89
imp 1146 11594
imp 11595 89
imp 11596 89
imp 11591 11597
imp 11598 89
imp 11599 89
imp 11567 11600
imp 11601 89
imp 11602 89
imp 11531 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11529 11617
imp 11618 89
imp 11525 11619
imp 11620 89
+ 1321 597
= 11622 1648
imp 4786 1148
imp 8204 11624
imp 10199 11625
imp 11623 11626
imp 11621 11627
all 11628
all 11629
+ 8177 1
= 11631 1085
imp 11632 89
all 11633
imp 11634 89
= 798 0
imp 11635 11636
= 5058 1048
imp 11638 89
all 11639
imp 11640 89
+ 3684 112
= 11642 4881
s 5176
= 169 11644
imp 11645 89
all 11646
imp 11647 89
imp 11648 297
all 11649
all 11650
s 5184
* 11652 5
s 11653
= 1046 11654
imp 11655 89
all 11656
imp 11657 89
* 1 11654
+ 11659 446
= 17 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11658 11665
imp 11666 89
imp 11667 89
imp 11651 11668
imp 11669 89
imp 11670 89
imp 258 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
= 637 11542
imp 11680 89
all 11681
imp 11682 89
+ 11547 127
= 17 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 11683 11689
imp 11690 89
imp 11691 89
imp 11539 11692
imp 11693 89
imp 11694 89
imp 258 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
* 59 1047
= 11704 17
imp 11705 89
imp 1146 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
imp 11711 89
imp 11679 11712
imp 11713 89
imp 11714 89
imp 11643 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11641 11729
imp 11730 89
imp 11637 11731
imp 11732 89
imp 1146 4800
imp 8307 11734
imp 11231 11735
imp 11196 11736
imp 11733 11737
all 11738
all 11739
all 11740
+ 8280 1
= 11742 1048
imp 11743 89
all 11744
imp 11745 89
imp 11746 1028
= 5165 3146
imp 11748 89
all 11749
imp 11750 89
+ 4881 112
= 11752 4968
v n22
s 11754
= 169 11755
imp 11756 89
all 11757
imp 11758 89
imp 11759 297
all 11760
all 11761
s 11532
* 11763 5
s 11764
= 1046 11765
imp 11766 89
all 11767
imp 11768 89
* 1 11765
+ 11770 446
= 17 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11769 11776
imp 11777 89
imp 11778 89
imp 11762 11779
imp 11780 89
imp 11781 89
imp 258 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
= 637 11654
imp 11791 89
all 11792
imp 11793 89
+ 11659 127
= 17 11795
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 11794 11800
imp 11801 89
imp 11802 89
imp 11651 11803
imp 11804 89
imp 11805 89
imp 258 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 1152
imp 11815 89
imp 11816 89
imp 11790 11817
imp 11818 89
imp 11819 89
imp 11753 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11751 11834
imp 11835 89
imp 11747 11836
imp 11837 89
imp 11326 1252
imp 11302 11839
imp 11267 11840
imp 11838 11841
all 11842
all 11843
all 11844
all 11845
+ 11204 1
= 11847 590
imp 11848 89
all 11849
imp 11850 89
imp 11851 1028
= 1030 3684
imp 11853 89
all 11854
imp 11855 89
= 1035 5079
v n23
s 11858
= 169 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 297
all 11864
all 11865
s 11644
* 11867 5
s 11868
= 1046 11869
imp 11870 89
all 11871
imp 11872 89
* 1 11869
+ 11874 446
= 17 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 11873 11880
imp 11881 89
imp 11882 89
imp 11866 11883
imp 11884 89
imp 11885 89
imp 258 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 1155
imp 11895 89
imp 11896 89
imp 11857 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11856 11911
imp 11912 89
imp 11852 11913
imp 11914 89
= 1177 3146
imp 11434 1253
imp 11916 11917
imp 11915 11918
all 11919
all 11920
all 11921
all 11922
all 11923
spec 1262 1222 3202
spec 11924 1022 11925
spec 11846 446 11926
spec 11741 127 11927
spec 11630 10656 11928
spec 11518 10659 11929
spec 11387 5 11930
mp 11255 11931 3202
= 11351 1
= 7442 193
refl 7115
law 11935
subst 11934 7024 765 3202 11936
+ 127 597
+ 51 11938
= 1 7442
= 7442 1
+ 11938 51
+ 446 765
+ 11943 51
= 11944 1
+ 127 10889
spec 8587 597 8593
+ 127 10917
+ 446 10922
= 11949 2155
refl 11948
law 11951
subst 11950 10917 10889 10921 11952
+ 11943 1
+ 446 3131
= 11954 11955
= 4070 8588
all 11957
spec 23 127 3202
spec 11958 597 11959
spec 11956 51 11960
subst 11945 11948 11946 11953 11961
subst 11945 11946 11939 11947 11962
s 11938
= 1 11944
+ 11938 0
s 11966
+ 11943 0
s 11968
= 11969 193
add0 11938
law 11971
refl 11967
law 11973
subst 11970 11966 11938 11972 11974
addS 11938 0
law 11976
subst 11945 11967 11964 11975 11977
refl 11942
law 11979
subst 11965 11942 11964 11978 11980
spec 10919 127 10920
subst 11934 7024 11938 11982 11936
subst 11941 11964 11942 11981 11983
subst 11941 11942 11939 11963 11984
subst 11940 7115 11939 11985 11936
+ 10889 127
+ 10891 446
= 11988 1
+ 51 7024
+ 51 2362
= 11991 313
refl 11990
law 11993
subst 11992 7024 11938 11982 11994
+ 10891 1
+ 51 3131
= 11996 11997
spec 3957 597 3958
spec 11998 127 11999
subst 11989 11990 11939 11995 12000
= 11351 8511
refl 11184
law 12003
subst 12002 1022 10889 10940 12004
subst 11933 11987 11939 12001 12005
subst 11933 11939 7115 11986 12006
subst 11933 7115 1222 11937 12007
mp 11185 11932 12008
= 2352 1650
imp 12010 89
all 12011
imp 12012 89
+ 1655 590
= 17 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12013 12019
imp 12020 89
imp 12021 89
imp 1647 12022
imp 12023 89
imp 12024 89
imp 258 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
= 740 1087
imp 12034 89
all 12035
imp 12036 89
+ 1092 112
= 17 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12037 12043
imp 12044 89
imp 12045 89
imp 1083 12046
imp 12047 89
imp 12048 89
imp 258 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
* 1085 112
s 12058
+ 12059 1
= 12060 8104
imp 12061 89
all 12062
imp 12063 89
+ 8109 12058
= 17 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 12064 12070
imp 12071 89
imp 12072 89
imp 8101 12073
imp 12074 89
imp 12075 89
imp 258 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12057 12084
spec 888 765 3202
spec 12085 112 12086
mp 12033 12087 3202
mp 11183 12009 12088
* 1648 112
s 12090
+ 12091 1
= 12092 1811
imp 12093 89
all 12094
imp 12095 89
+ 1816 12090
= 17 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12096 12102
imp 12103 89
imp 12104 89
imp 1808 12105
imp 12106 89
imp 12107 89
imp 258 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 4860 12116
spec 888 597 3202
spec 12117 17 12118
mp 1348 12119 3202
mp 11156 12089 12120
mp 1495 12121 3202
subst 11129 10661 10656 12122 11125
subst 10658 10661 10652 11128 12123
* 1187 1
= 10654 12125
= 7024 765
imp 5361 4866
imp 3711 4917
imp 12129 89
imp 12130 89
imp 5367 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 5366 12145
imp 12146 89
imp 12128 12147
imp 12148 89
imp 5403 4951
imp 4908 5028
imp 12151 89
imp 12152 89
imp 5409 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 5408 12167
imp 12168 89
imp 12150 12169
imp 12170 89
= 2362 798
= 1023 1087
imp 12173 89
all 12174
imp 12175 89
+ 1092 597
= 17 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 12176 12182
imp 12183 89
imp 12184 89
imp 1083 12185
imp 12186 89
imp 12187 89
imp 258 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
* 335 597
= 12197 127
imp 5350 12198
imp 12033 12199
imp 12196 12200
imp 12172 12201
imp 12171 12202
imp 5446 11524
imp 5130 11597
imp 12205 89
imp 12206 89
imp 4995 12207
imp 12208 89
imp 12209 89
imp 5452 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 5451 12224
imp 12225 89
imp 12204 12226
imp 12227 89
= 6933 1036
= 3561 1050
imp 12230 89
all 12231
imp 12232 89
+ 1055 765
= 17 12234
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 12233 12239
imp 12240 89
imp 12241 89
imp 1045 12242
imp 12243 89
imp 12244 89
imp 258 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
= 1147 446
imp 4699 12254
imp 1112 12255
imp 12253 12256
imp 12229 12257
imp 12228 12258
all 12259
imp 5488 11636
imp 5520 11709
imp 12262 89
imp 12263 89
imp 5106 12264
imp 12265 89
imp 12266 89
imp 5496 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 5494 12281
imp 12282 89
imp 12261 12283
imp 12284 89
= 7039 1179
imp 4786 4800
imp 3054 12287
imp 3595 12288
imp 12286 12289
imp 12285 12290
all 12291
all 12292
= 5165 1084
imp 12294 89
all 12295
imp 12296 89
= 1036 0
imp 12297 12298
+ 1084 1
= 12300 1047
imp 12301 89
all 12302
imp 12303 89
+ 1038 112
= 12305 3138
= 637 5081
imp 12307 89
all 12308
imp 12309 89
+ 5086 127
= 17 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 12310 12316
imp 12317 89
imp 12318 89
imp 5078 12319
imp 12320 89
imp 12321 89
imp 258 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
* 59 1076
= 12331 17
imp 12332 89
imp 1146 12333
imp 12334 89
imp 12335 89
imp 12330 12336
imp 12337 89
imp 12338 89
imp 5211 12339
imp 12340 89
imp 12341 89
imp 12306 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12304 12356
imp 12357 89
imp 12299 12358
imp 12359 89
imp 1146 4910
imp 3173 12361
imp 3711 12362
imp 5367 12363
imp 12360 12364
all 12365
all 12366
all 12367
+ 3146 1
= 12369 1047
imp 12370 89
all 12371
imp 12372 89
imp 12373 1028
+ 1047 1
= 12375 1076
imp 12376 89
all 12377
imp 12378 89
+ 3138 112
= 12380 3676
= 169 11754
imp 12382 89
all 12383
imp 12384 89
imp 12385 297
all 12386
all 12387
* 11532 5
s 12389
= 1046 12390
imp 12391 89
all 12392
imp 12393 89
* 1 12390
+ 12395 446
= 17 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12394 12401
imp 12402 89
imp 12403 89
imp 12388 12404
imp 12405 89
imp 12406 89
imp 258 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
= 637 5186
imp 12416 89
all 12417
imp 12418 89
+ 5191 127
= 17 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12419 12425
imp 12426 89
imp 12427 89
imp 5183 12428
imp 12429 89
imp 12430 89
imp 258 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 1152
imp 12440 89
imp 12441 89
imp 12415 12442
imp 12443 89
imp 12444 89
imp 12381 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12379 12459
imp 12460 89
imp 12374 12461
imp 12462 89
imp 5019 1252
imp 4908 12464
imp 5409 12465
imp 12463 12466
all 12467
all 12468
all 12469
all 12470
+ 3684 1
= 12472 590
imp 12473 89
all 12474
imp 12475 89
imp 12476 1028
= 1030 1038
imp 12478 89
all 12479
imp 12480 89
= 1035 4873
= 169 11858
imp 12483 89
all 12484
imp 12485 89
imp 12486 297
all 12487
all 12488
* 11644 5
s 12490
= 1046 12491
imp 12492 89
all 12493
imp 12494 89
* 1 12491
+ 12496 446
= 17 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12495 12502
imp 12503 89
imp 12504 89
imp 12489 12505
imp 12506 89
imp 12507 89
imp 258 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 1155
imp 12517 89
imp 12518 89
imp 12482 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12481 12533
imp 12534 89
imp 12477 12535
imp 12536 89
= 1177 1076
imp 4995 1253
imp 12538 12539
imp 12537 12540
all 12541
all 12542
all 12543
all 12544
all 12545
spec 1262 765 3202
spec 12546 597 12547
spec 12471 590 12548
spec 12368 127 12549
spec 12293 112 12550
spec 12260 17 12551
spec 12203 5 12552
mp 12149 12553 3202
mp 12127 12554 3202
mp 12033 12555 3202
mp 1348 12556 3202
mp 1495 12557 3202
refl 10651
law 12559
subst 12126 10650 112 12558 12560
subst 10655 10656 10652 12124 12561
* 5 10750
* 17 10676
* 5 12564
+ 12563 12565
= 1 10654
* 10891 12563
+ 51 798
* 112 597
* 17 12570
* 12569 12571
= 12572 1
* 51 12563
* 765 12563
+ 12574 12575
* 51 12571
* 798 12571
+ 12577 12578
= 12579 1
+ 12563 12575
+ 12571 12578
+ 12571 1
= 12582 12583
= 12578 1
* 765 10750
* 5 12586
* 798 12570
* 17 12588
= 12589 70
= 12588 1
* 17 10975
* 798 597
* 112 12593
= 12594 335
* 798 1
* 1 798
= 12596 12597
spec 66 765 3202
spec 12598 590 12599
refl 12592
law 12601
subst 12595 10975 10676 12600 12602
* 10798 590
* 112 798
* 12605 1
* 112 12596
= 12606 12607
spec 10715 765 10716
spec 12608 590 12609
* 10805 590
* 798 112
* 12612 597
* 1 597
= 12613 12614
spec 12598 17 12599
refl 12611
law 12617
subst 12615 10805 10798 12616 12618
= 1 12613
* 12612 1
* 798 335
= 12621 12622
* 1036 5
* 12624 1
* 1036 59
= 12625 12626
all 12627
spec 86 765 3202
spec 12628 17 12629
spec 12623 590 12630
subst 12620 12611 12586 12631 12618
subst 12591 12611 12604 12619 12632
subst 12591 12604 12592 12610 12633
subst 12591 12592 12564 12603 12634
refl 12587
law 12636
subst 12590 12586 12564 12635 12637
* 5 765
* 12639 10750
* 17 798
* 12641 1
* 17 12596
= 12642 12643
spec 10757 765 10758
spec 12644 10750 12645
* 9149 10750
* 798 17
* 12648 12570
* 1 12570
= 12649 12650
spec 12598 5 12599
refl 12647
law 12653
subst 12651 9149 12639 12652 12654
= 1 12649
* 12648 1
* 798 70
= 12657 12658
spec 12628 5 12629
spec 12659 10750 12660
subst 12656 12647 12575 12661 12654
subst 12585 12647 12640 12655 12662
subst 12585 12640 12587 12646 12663
subst 12585 12587 12565 12638 12664
refl 12581
law 12666
subst 12584 12575 12565 12665 12667
+ 1 12578
= 12579 12669
spec 56 12563 3202
refl 12576
law 12672
subst 12670 12574 12563 12671 12673
subst 12580 12581 12566 12668 12674
* 12569 1
+ 55 12596
= 12676 12677
spec 3258 765 3259
spec 12678 12563 12679
subst 12573 12576 12566 12675 12680
* 10891 10650
* 12569 10653
= 12683 12676
= 10653 1
* 5265 590
spec 11004 590 11005
= 10653 12614
refl 10650
law 12689
subst 12688 69 5265 5681 12690
subst 12685 12686 12563 12687 12691
refl 12682
law 12693
subst 12684 10650 12563 12692 12694
* 1 10653
= 10654 12696
= 1187 1
+ 1 798
= 4953 12699
spec 15 765 3202
spec 12700 51 12701
+ 798 51
= 1 12703
= 12703 1
+ 798 0
s 12706
= 12707 193
add0 765
law 12709
refl 10927
law 12711
subst 12708 10926 765 12710 12712
addS 765 0
law 12714
subst 12705 10927 1222 12713 12715
refl 10922
law 12717
subst 12704 10922 1222 12716 12718
subst 12698 10922 10891 12702 12719
subst 12697 1222 10891 12720 12560
subst 10655 12682 12568 12695 12721
subst 10655 12568 12566 12681 12722
subst 12567 10651 12566 12723 12560
* 10677 5265
* 597 798
+ 597 12726
* 12727 5687
= 12728 1
* 590 5265
* 10676 5265
+ 12730 12731
* 597 5687
* 12726 5687
+ 12733 12734
= 12735 1
+ 12563 12731
+ 12571 12734
= 12738 12583
= 12734 1
* 5 10798
* 590 12741
* 17 12605
* 597 12743
= 12744 1
* 590 10798
* 5 12746
* 597 12605
* 17 12748
= 12749 70
= 12748 1
* 10750 765
* 12570 1
* 112 10872
= 12753 12754
spec 10715 590 10716
spec 12755 765 12756
* 8462 765
* 597 112
* 12759 798
= 12760 12597
= 10872 12614
spec 66 590 3202
spec 12762 17 12763
refl 12758
law 12765
subst 12761 8462 10750 12764 12766
= 1 12760
* 12759 1
* 597 335
= 12769 12770
* 9149 1
* 765 59
= 12772 12773
all 12774
spec 86 590 3202
spec 12775 17 12776
spec 12771 765 12777
subst 12768 12758 12746 12778 12766
subst 12751 12758 12752 12767 12779
subst 12751 12752 12564 12757 12780
refl 12747
law 12782
subst 12750 12746 12564 12781 12783
* 5 590
* 12785 10798
* 10694 1
* 17 10872
= 12787 12788
spec 10757 590 10758
spec 12789 10798 12790
* 9095 10798
* 10785 12605
* 1 12605
= 12793 12794
spec 12762 5 12763
refl 12792
law 12797
subst 12795 9095 12785 12796 12798
= 1 12793
* 10785 1
* 597 70
= 12801 12802
spec 12775 5 12776
spec 12803 10798 12804
subst 12800 12792 12742 12805 12798
subst 12745 12792 12786 12799 12806
subst 12745 12786 12747 12791 12807
subst 12745 12747 12565 12784 12808
* 765 5265
* 590 12810
* 798 5687
* 597 12812
= 12813 10872
= 12812 1
* 5 10805
* 17 12612
= 12817 70
refl 12816
law 12819
subst 12818 10805 10798 12616 12820
* 12639 17
spec 12644 17 12645
* 9149 17
* 12648 112
= 12825 3263
refl 12824
law 12827
subst 12826 9149 12639 12652 12828
= 1 12825
spec 12659 17 12660
subst 12830 12824 12810 12831 12828
subst 12815 12824 12822 12829 12832
subst 12815 12822 12816 12823 12833
subst 12815 12816 12741 12821 12834
refl 12811
law 12836
subst 12814 12810 12741 12835 12837
* 12726 1
* 597 12596
= 12839 12840
spec 12775 765 12776
spec 12841 5265 12842
subst 12740 12811 12742 12838 12843
subst 12740 12742 12565 12809 12844
refl 12737
law 12846
subst 12739 12731 12565 12845 12847
+ 1 12734
= 12735 12849
= 12733 1
* 5 8462
* 17 12759
= 12853 70
refl 12852
law 12855
subst 12854 8462 10750 12764 12856
* 12785 17
spec 12789 17 12790
* 9095 17
* 10785 112
= 12861 3263
refl 12860
law 12863
subst 12862 9095 12785 12796 12864
= 1 12861
spec 12803 17 12804
subst 12866 12860 12730 12867 12864
subst 12851 12860 12858 12865 12868
subst 12851 12858 12852 12859 12869
subst 12851 12852 12563 12857 12870
refl 12732
law 12872
subst 12850 12730 12563 12871 12873
subst 12736 12737 12566 12848 12874
* 12727 1
+ 10872 12839
= 12876 12877
* 4128 1
+ 10789 59
= 12879 12880
all 12881
spec 80 590 3202
spec 12882 10676 12883
spec 12878 5265 12884
subst 12729 12732 12566 12875 12885
* 10677 69
* 12727 430
= 12888 12876
refl 12887
law 12890
subst 12889 69 5265 5681 12891
= 10648 10886
= 10629 1
* 10891 590
* 12569 597
= 12896 1
* 51 590
+ 12898 10975
* 51 597
+ 12900 12593
= 12901 1
+ 590 10975
+ 597 12593
= 12904 2988
refl 12903
law 12906
subst 12905 10975 10676 12600 12907
+ 1 12593
= 12901 12909
spec 56 590 3202
refl 12899
law 12912
subst 12910 12898 590 12911 12913
subst 12902 12903 10677 12908 12914
spec 12678 590 12679
subst 12897 12899 10677 12915 12916
= 10629 12614
refl 10623
law 12919
subst 12918 1222 10891 12720 12920
subst 12894 12895 10677 12917 12921
* 10623 69
refl 12923
law 12924
subst 12893 10623 10677 12922 12925
subst 10649 12887 12725 12892 12926
subst 10649 12725 12566 12886 12927
subst 10649 12566 10651 12724 12928
subst 10649 10651 10652 12562 12929
subst 10647 69 193 3202 12930
mp 10628 10644 12931
mp 10625 3202 12932
intro 12933
gen 12934
mp 10591 10622 12935
intro 12936
dne 12937
mp 10588 3202 12938
intro 12939
gen 12940
mp 10585 10586 12941
intro 12942
dne 12943
mp 10583 3202 12944
intro 12945
gen 12946
mp 10579 10580 12947
intro 12948
dne 12949
mp 10581 3202 12950
intro 12951
gen 12952
mp 10579 10580 12953
intro 12954
dne 12955
mp 10577 3202 12956
intro 12957
gen 12958
mp 1310 10576 12959
intro 12960
dne 12961
mp 2090 3202 12962
intro 12963
= 646 2164
imp 6800 191
imp 1633 12966
spec 4423 17 4424
spec 12967 5 12968
mp 1305 12969 3202
mp 1402 12970 3202
subst 2207 5 0 12971 9581
* 636 0
= 12973 4059
imp 1799 191
imp 1836 1772
imp 12976 89
imp 12977 89
imp 1801 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 642 12992
imp 12993 89
imp 12975 12994
imp 12995 89
imp 12996 191
imp 1799 12997
= 10036 17
imp 12999 89
all 13000
imp 13001 89
imp 13002 191
= 25 848
imp 13004 89
all 13005
imp 13006 89
= 1177 1187
imp 10070 1275
imp 13009 89
imp 13010 89
imp 13008 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13007 13025
imp 13026 89
imp 13003 13027
imp 13028 89
imp 13029 191
imp 13002 13030
all 13031
spec 1300 380 3202
spec 13032 168 13033
spec 12998 1 13034
= 1795 6
imp 13036 89
all 13037
imp 13038 89
imp 3321 13039
spec 175 380 3202
spec 13040 17 13041
mp 1305 13042 3202
mp 1977 13035 13043
mp 2087 13044 3202
subst 9588 1 0 13045 9590
= 12973 1
* 0 168
= 1 10551
= 10551 1
* 0 3929
spec 49 3929 3202
= 10551 48
refl 13048
law 13054
subst 13053 168 3929 3990 13055
subst 13050 13051 0 13052 13056
subst 13049 13048 0 13057 13055
* 3931 0
mul0 3931
law 13060
* 1 0
= 12973 13062
* 380 0
refl 13064
law 13065
subst 13063 380 3931 9852 13066
subst 13047 13059 0 13061 13067
subst 13047 0 13048 13058 13068
subst 12974 0 1 13046 13069
subst 12965 0 5 12972 13070
mp 2090 3202 13071
intro 13072
mp 10574 12964 13073
intro 13074
dne 13075
intro 13076
intro 13077
gen 13078
gen 13079
gen 13080
gen 13081
mp 2096 10573 13082
intro 13083
+ 9790 1
= 13085 148
imp 13086 89
all 13087
imp 13088 89
= 2054 9790
imp 13090 89
all 13091
imp 13092 89
* 446 112
s 13094
+ 13095 1
= 13096 9979
imp 13097 89
all 13098
imp 13099 89
+ 9979 1
= 13101 5
imp 13102 89
all 13103
imp 13104 89
= 13096 5
imp 13106 89
all 13107
imp 13108 89
imp 13105 13109
imp 13100 13110
* 590 127
s 13112
+ 13113 1
= 13114 17
imp 13115 89
all 13116
imp 13117 89
= 13114 5
imp 13119 89
all 13120
imp 13121 89
imp 108 13122
imp 13118 13123
all 13124
s 148
spec 125 13126 3202
spec 13125 2088 13127
spec 13111 70 13128
+ 146 51
+ 13130 1
= 13131 9790
imp 13132 89
all 13133
imp 13134 89
= 2054 13130
imp 13136 89
all 13137
imp 13138 89
+ 13094 51
= 13096 13140
imp 13141 89
all 13142
imp 13143 89
+ 13140 1
= 13145 5
imp 13146 89
all 13147
imp 13148 89
imp 13149 13109
imp 13144 13150
+ 148 51
spec 13125 13152 13127
spec 13151 2088 13153
= 13126 13152
= 2053 1
imp 13156 13109
spec 110 13126 3202
spec 13157 13152 13158
+ 51 5573
= 1 13130
= 13130 1
+ 5573 51
= 10414 10440
spec 15 5573 3202
spec 13164 51 13165
+ 1 51
= 13130 13167
spec 9893 5 9894
refl 13152
law 13170
subst 13168 148 5573 13169 13171
subst 13162 13163 13160 13166 13172
subst 13161 13152 13160 13173 13171
s 5573
+ 10411 51
= 1 13176
= 13176 1
+ 5573 0
s 13179
+ 10411 0
s 13181
= 13182 193
add0 5573
law 13184
refl 13180
law 13186
subst 13183 13179 5573 13185 13187
addS 5573 0
law 13189
subst 13178 13180 13175 13188 13190
refl 13163
law 13192
subst 13177 13163 13175 13191 13193
= 2053 193
refl 13126
law 13196
subst 13195 148 5573 13169 13197
subst 13156 13175 13163 13194 13198
subst 13156 13163 13160 13166 13199
subst 13156 13160 13152 13174 13200
mp 13155 13159 13201
mp 13139 13154 13202
+ 146 17
+ 13204 1
= 13205 9790
imp 13206 89
all 13207
imp 13208 89
= 13131 13204
imp 13210 89
all 13211
imp 13212 89
+ 13094 112
= 13145 13214
imp 13215 89
all 13216
imp 13217 89
+ 13214 1
= 13219 5
imp 13220 89
all 13221
imp 13222 89
imp 13223 13149
imp 13218 13224
+ 13112 51
+ 13226 1
= 13227 17
imp 13228 89
all 13229
imp 13230 89
= 13227 5
imp 13232 89
all 13233
imp 13234 89
imp 108 13235
imp 13231 13236
all 13237
+ 148 5
spec 125 13152 3202
spec 13238 13239 13240
spec 13225 2088 13241
= 147 146
imp 13243 89
all 13244
imp 13245 89
+ 13094 1
= 13247 13094
imp 13248 89
all 13249
imp 13250 89
+ 13094 5
= 13145 13252
imp 13253 89
all 13254
imp 13255 89
imp 326 13256
imp 13251 13257
+ 13112 1
= 13259 13112
imp 13260 89
all 13261
imp 13262 89
+ 13112 17
+ 13264 1
+ 13112 5
= 13265 13266
imp 13267 89
all 13268
imp 13269 89
imp 108 13270
imp 13263 13271
all 13272
+ 10973 1
= 13274 112
imp 13275 89
all 13276
imp 13277 89
+ 10973 17
+ 13279 1
= 13280 135
imp 13281 89
all 13282
imp 13283 89
imp 108 13284
imp 13278 13285
all 13286
all 13287
spec 144 148 3202
spec 13288 148 13289
spec 13273 51 13290
spec 13258 5 13291
spec 92 148 3202
mp 13246 13292 13293
mp 322 13294 3202
mp 13213 13242 13295
= 13239 2088
= 13204 1
imp 13298 13223
spec 110 13239 3202
spec 13299 2088 13300
= 1 9790
= 9790 1
* 3931 5
* 8551 17
= 13305 1
+ 244 148
+ 3233 146
= 13308 1
+ 5 148
+ 17 146
= 13311 25
refl 13310
law 13313
subst 13312 148 5573 13169 13314
+ 1 146
= 13308 13316
spec 56 5 3202
refl 13307
law 13319
subst 13317 244 5 13318 13320
subst 13309 13310 10409 13315 13321
* 8551 1
+ 55 5819
= 13323 13324
spec 3258 112 3259
spec 13325 5 13326
subst 13306 13307 10409 13322 13327
= 9790 5586
refl 2088
law 13330
subst 13329 380 3931 9852 13331
subst 13303 13304 10409 13328 13332
subst 13302 2088 10409 13333 13331
+ 5573 5
spec 13164 5 13165
= 13204 42
refl 13239
law 13338
subst 13337 148 5573 13169 13339
subst 13298 13335 10409 13336 13340
subst 13298 10409 2088 13334 13341
mp 13297 13301 13342
mp 13209 13296 13343
mp 13135 13203 13344
mp 13093 13129 13345
= 13101 2240
imp 13347 89
all 13348
imp 13349 89
imp 121 13350
imp 1633 13351
* 848 17
+ 13353 1
= 13354 8001
imp 13355 89
all 13356
imp 13357 89
imp 108 13358
imp 5963 13359
all 13360
+ 10659 1
= 13362 148
imp 13363 89
all 13364
imp 13365 89
imp 108 13366
imp 3483 13367
all 13368
all 13369
spec 157 380 3202
spec 13370 17 13371
spec 13361 5 13372
spec 13352 1 13373
mp 1305 13374 3202
mp 108 13375 3202
mp 13089 13346 13376
intro 13377
intro 13378
intro 13379
gen 13380
gen 13381
gen 13382
gen 13383
mp 2065 13084 13384
intro 13385
imp 369 361
spec 206 5 3202
spec 13387 1 13388
mp 200 13389 3202
imp 1311 454
imp 132 191
imp 13392 89
imp 13391 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
spec 13396 1 3202
intro 3202
mp 2043 3202 13400
mp 117 3202 3202
intro 13402
dne 13403
intro 13404
mp 2044 13401 13405
intro 13406
mp 2047 13399 13407
intro 13408
mp 13398 3202 13409
intro 13410
gen 13411
mp 203 13390 13412
intro 13413
dne 13414
mp 2050 3202 13415
intro 13416
= 3289 5
imp 204 13418
imp 108 1434
imp 13420 89
imp 13419 13421
imp 13422 89
spec 2048 0 3202
= 5836 1
spec 214 1 3202
spec 213 5 13426
mp 204 13427 3202
mp 108 13428 3202
add0 1
law 13430
subst 13425 1 5 13429 13431
intro 13432
mp 13419 3202 13433
intro 8994
mp 13420 13434 13435
intro 13436
mp 13423 13424 13437
intro 13438
mp 2050 3202 13439
intro 13440
mp 200 13417 13441
intro 13442
dne 13443
gen 13444
gen 13445
mp 2052 13386 13446
intro 13447
s 380
+ 13449 1
= 13450 17
imp 13451 89
all 13452
imp 13453 89
imp 13454 191
= 25 380
imp 13456 89
all 13457
imp 13458 89
= 1177 848
= 1046 1923
imp 13461 89
all 13462
imp 13463 89
+ 1928 446
= 17 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13464 13470
imp 13471 89
imp 13472 89
imp 1920 13473
imp 13474 89
imp 13475 89
imp 258 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13484 1275
imp 13485 89
imp 13486 89
imp 13460 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13459 13501
imp 13502 89
imp 13455 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
all 13508
imp 2041 13509
all 13510
imp 322 191
= 25 0
imp 13513 89
all 13514
imp 13515 89
= 1177 0
= 1046 245
imp 13518 89
all 13519
imp 13520 89
+ 250 446
= 17 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13521 13527
imp 13528 89
imp 13529 89
imp 300 13530
imp 13531 89
imp 13532 89
imp 258 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 1275
imp 13542 89
imp 13543 89
imp 13517 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13516 13558
imp 13559 89
imp 13512 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
all 13565
ind 2041
imp 326 1434
imp 216 89
all 13569
imp 13570 89
= 1436 0
imp 13541 1504
imp 13573 89
imp 13574 89
imp 13572 13575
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
imp 13586 89
all 13587
imp 13588 89
imp 13571 13589
imp 13590 89
imp 13568 13591
imp 13592 89
spec 13563 0 3202
imp 326 13593
spec 1527 0 3202
spec 13595 1 13596
mp 326 13597 9531
mp 13593 13594 13598
intro 13599
mp 13565 3202 13600
intro 13601
imp 326 1545
imp 13541 1880
imp 13604 89
imp 13605 89
imp 13572 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13571 13620
imp 13621 89
imp 13603 13622
imp 13623 89
spec 13563 51 3202
spec 1626 0 3202
subst 13624 0 1 9591 13626
mp 13624 13625 13627
intro 13628
mp 13565 3202 13629
intro 13630
mp 192 13602 13631
intro 13632
dne 13633
gen 13634
mp 13566 13567 13635
spec 198 1 3202
mp 192 13637 3202
= 1973 112
imp 13639 89
all 13640
imp 13641 89
imp 13642 191
= 113 636
imp 13644 89
all 13645
imp 13646 89
= 1312 1022
imp 2007 1406
imp 13649 89
imp 13650 89
imp 13648 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13647 13665
imp 13666 89
imp 13643 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 2553 89
all 13673
= 1046 17
imp 13675 89
all 13676
imp 13677 89
imp 13678 191
= 25 446
imp 13680 89
all 13681
imp 13682 89
= 1177 765
imp 1675 1275
imp 13685 89
imp 13686 89
imp 13684 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13683 13701
imp 13702 89
imp 13679 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
spec 13708 1 3202
= 1795 127
imp 13710 89
all 13711
imp 13712 89
imp 13713 191
= 128 638
imp 13715 89
all 13716
imp 13717 89
= 1639 1222
imp 1836 2830
imp 13720 89
imp 13721 89
imp 13719 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13718 13736
imp 13737 89
imp 13714 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
= 1046 380
imp 13744 89
all 13745
imp 13746 89
imp 13747 191
= 1912 765
imp 1675 1951
imp 13750 89
imp 13751 89
imp 13749 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 2229 13766
imp 13767 89
imp 13748 13768
imp 13769 89
imp 13770 89
all 13771
imp 4274 89
all 13773
imp 13774 89
spec 13775 6 3202
= 10036 446
imp 13777 89
all 13778
imp 13779 89
imp 13780 191
= 2155 848
imp 13782 89
all 13783
imp 13784 89
= 2561 1187
imp 10070 3523
imp 13787 89
imp 13788 89
imp 13786 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13785 13803
imp 13804 89
imp 13781 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13713 216
imp 1699 1843
imp 13812 89
imp 13813 89
imp 1836 13814
imp 13815 89
imp 13816 89
imp 13719 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13718 13831
imp 13832 89
imp 13811 13833
imp 13834 89
spec 13808 8 3202
= 10036 5
imp 13837 89
all 13838
imp 13839 89
imp 13840 9981
= 8 848
imp 13842 89
all 13843
imp 13844 89
= 1436 1187
imp 1495 9988
imp 13847 89
imp 13848 89
imp 10070 13849
imp 13850 89
imp 13851 89
imp 13846 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 13845 13866
imp 13867 89
imp 13841 13868
imp 13869 89
refl 112
law 13871
subst 8824 112 168 3202 13872
= 2352 636
imp 13874 89
all 13875
imp 13876 89
imp 13877 191
= 637 590
imp 13879 89
all 13880
imp 13881 89
= 1733 798
imp 2388 1772
imp 13884 89
imp 13885 89
imp 13883 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 13882 13900
imp 13901 89
imp 13878 13902
imp 13903 89
= 10036 636
imp 13905 89
all 13906
imp 13907 89
imp 13908 13513
= 637 848
imp 13910 89
all 13911
imp 13912 89
= 1733 1187
* 59 5920
= 13915 17
imp 13916 89
imp 1146 13917
imp 13918 89
imp 13919 89
imp 1769 13920
imp 13921 89
imp 13922 89
imp 10070 13923
imp 13924 89
imp 13925 89
imp 13914 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13913 13940
imp 13941 89
imp 13909 13942
imp 13943 89
imp 13904 13944
imp 4620 13945
imp 3514 1306
imp 2586 1378
imp 13948 89
imp 13949 89
imp 1075 13950
imp 13951 89
imp 13952 89
imp 3520 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 3519 13967
imp 13968 89
imp 13947 13969
imp 13970 89
= 1023 638
imp 13972 89
all 13973
imp 13974 89
imp 13975 191
= 1046 597
imp 13977 89
all 13978
imp 13979 89
= 8038 1036
imp 1075 10073
imp 13982 89
imp 13983 89
imp 13981 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13980 13998
imp 13999 89
imp 13976 14000
imp 14001 89
= 10100 638
imp 14003 89
all 14004
imp 14005 89
imp 14006 216
= 1046 1022
imp 14008 89
all 14009
imp 14010 89
= 8038 1321
imp 8063 1843
imp 14013 89
imp 14014 89
imp 10134 14015
imp 14016 89
imp 14017 89
imp 14012 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14011 14032
imp 14033 89
imp 14007 14034
imp 14035 89
imp 14002 14036
imp 13971 14037
all 14038
spec 10389 17 10390
spec 14039 5 14040
spec 13946 1 14041
mp 3356 14042 3202
mp 13770 14043 3202
subst 13870 168 112 13873 14044
mp 13835 13836 14045
intro 14046
mp 13810 3202 14047
intro 14048
gen 14049
mp 13772 13776 14050
intro 14051
dne 14052
mp 13743 3202 14053
intro 14054
gen 14055
mp 13674 13709 14056
intro 14057
dne 14058
mp 13672 3202 14059
intro 14060
gen 14061
mp 196 13638 14062
intro 14063
dne 14064
mp 13508 3202 14065
intro 14066
+ 281 1
= 14068 5
imp 14069 89
all 14070
imp 14071 89
imp 14072 1545
= 8 168
imp 14074 89
all 14075
imp 14076 89
= 1436 638
= 169 1321
imp 14079 89
all 14080
imp 14081 89
imp 14082 297
all 14083
all 14084
* 10164 5
s 14086
= 1046 14087
imp 14088 89
all 14089
imp 14090 89
* 1 14087
+ 14092 446
= 17 14093
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 14091 14098
imp 14099 89
imp 14100 89
imp 14085 14101
imp 14102 89
imp 14103 89
imp 258 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 1880
imp 14113 89
imp 14114 89
imp 14078 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14077 14129
imp 14130 89
imp 14073 14131
imp 14132 89
spec 13506 51 3202
= 13450 5
imp 14135 89
all 14136
imp 14137 89
imp 14138 1545
= 8 380
imp 14140 89
all 14141
imp 14142 89
= 1436 848
imp 13484 1880
imp 14145 89
imp 14146 89
imp 14144 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 14143 14161
imp 14162 89
imp 14139 14163
imp 14164 89
spec 1626 6 3202
subst 14165 0 1 9591 14166
mp 14133 14134 14167
intro 14168
mp 13508 3202 14169
intro 14170
mp 192 14067 14171
intro 14172
dne 14173
gen 14174
intro 14175
gen 14176
mp 13511 13636 14177
mp 2042 13448 14178
intro 14179
= 112 17
imp 14181 89
= 17 112
imp 14183 89
imp 9102 3785
imp 710 14185
spec 210 17 3202
spec 14186 112 14187
mp 1311 14188 10576
subst 2188 17 112 3202 4430
mp 14181 3202 14190
intro 14191
mp 14184 14189 14192
+ 636 5
= 14194 446
imp 14195 10286
= 4126 590
imp 14197 10335
all 14198
= 4140 597
imp 5295 1306
imp 3595 4452
imp 14202 89
imp 14203 89
imp 5301 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 5300 14218
imp 14219 89
imp 14201 14220
imp 14221 89
imp 8166 191
imp 8204 1272
imp 14224 89
imp 14225 89
imp 3595 14226
imp 14227 89
imp 14228 89
imp 8169 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 4281 14243
imp 14244 89
imp 14223 14245
imp 14246 89
= 10165 1022
imp 14248 89
all 14249
imp 14250 89
imp 14251 216
= 1023 1222
imp 14253 89
all 14254
imp 14255 89
= 8168 1648
imp 8204 1843
imp 14258 89
imp 14259 89
imp 10199 14260
imp 14261 89
imp 14262 89
imp 14257 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14256 14277
imp 14278 89
imp 14252 14279
imp 14280 89
imp 14247 14281
imp 14222 14282
imp 14200 14283
all 14284
all 14285
= 1628 765
= 3665 636
imp 14288 89
all 14289
imp 14290 89
imp 14291 191
= 637 798
imp 14293 89
all 14294
imp 14295 89
= 1733 1084
imp 3711 1772
imp 14298 89
imp 14299 89
imp 14297 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14296 14314
imp 14315 89
imp 14292 14316
imp 14317 89
= 11186 636
imp 14319 89
all 14320
imp 14321 89
imp 14322 216
= 637 1187
imp 14324 89
all 14325
imp 14326 89
= 1733 1085
imp 11231 1846
imp 14329 89
imp 14330 89
imp 14328 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14327 14345
imp 14346 89
imp 14323 14347
imp 14348 89
imp 14318 14349
imp 3732 14350
imp 14287 14351
all 14352
all 14353
all 14354
spec 1874 127 3202
spec 14355 112 14356
spec 14286 1 14357
spec 14199 17 14358
spec 14196 5 14359
mp 1908 14360 3202
mp 2128 14361 3202
mp 2153 14362 3202
mp 10012 3202 14363
intro 14364
gen 14365
mp 1910 14193 14366
intro 14367
dne 14368
mp 2031 3202 14369
intro 14370
= 1 18
= 13 51
= 740 112
imp 14374 89
all 14375
imp 14376 89
imp 14377 1545
= 1312 590
imp 1372 1602
imp 14380 89
imp 14381 89
imp 1214 14382
imp 14383 89
imp 14384 89
imp 14379 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 8439 14399
imp 14400 89
imp 14378 14401
imp 14402 89
imp 14377 1306
imp 1214 1381
imp 14405 89
imp 14406 89
imp 14379 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 8439 14421
imp 14422 89
imp 14404 14423
imp 14424 89
= 637 127
imp 14426 89
all 14427
imp 14428 89
imp 14429 2097
= 1639 597
imp 1348 2107
imp 14432 89
imp 14433 89
imp 14431 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 8443 14448
imp 14449 89
imp 14430 14450
imp 14451 89
imp 14429 191
imp 1348 2830
imp 14454 89
imp 14455 89
imp 14431 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 8443 14470
imp 14471 89
imp 14453 14472
imp 14473 89
imp 14474 2247
imp 14452 14475
imp 3793 1306
= 2561 765
imp 1675 13950
imp 14479 89
imp 14480 89
imp 14478 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 8453 14495
imp 14496 89
imp 14477 14497
imp 14498 89
imp 3793 191
imp 1675 3523
imp 14501 89
imp 14502 89
imp 14478 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 8453 14517
imp 14518 89
imp 14500 14519
imp 14520 89
imp 14521 104
imp 14499 14522
all 14523
imp 4139 1306
= 113 590
imp 14526 89
all 14527
imp 14528 89
= 1312 798
imp 2388 1381
imp 14531 89
imp 14532 89
imp 14530 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14529 14547
imp 14548 89
imp 14525 14549
imp 14550 89
imp 4139 191
imp 2388 1406
imp 14553 89
imp 14554 89
imp 14530 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14529 14569
imp 14570 89
imp 14552 14571
imp 14572 89
imp 14573 104
imp 14551 14574
all 14575
all 14576
spec 1432 17 3202
spec 14577 17 14578
spec 14524 5 14579
spec 14476 51 14580
imp 2263 2097
= 1639 127
imp 1572 2107
imp 14584 89
imp 14585 89
imp 14583 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 710 14600
imp 14601 89
imp 14582 14602
imp 14603 89
subst 14604 112 17 3202 3202
mp 14425 14581 14605
spec 1901 17 3202
mp 14403 14606 14607
subst 2207 5 51 14608 9581
= 313 51
imp 1793 191
imp 1727 14611
spec 4423 168 4424
spec 14612 1 14613
subst 8824 112 17 3202 13872
spec 92 168 3202
subst 9688 17 112 14615 14616
mp 1906 14614 14617
mp 1972 14618 3202
subst 9588 1 0 14619 9590
subst 14610 0 1 14620 3271
subst 14373 51 5 14609 14621
refl 8
law 14623
subst 14372 8 51 14622 14624
imp 9688 1545
= 1733 127
imp 1769 1602
imp 14628 89
imp 14629 89
imp 1572 14630
imp 14631 89
imp 14632 89
imp 14627 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 3785 14647
imp 14648 89
imp 14626 14649
imp 14650 89
= 380 193
refl 168
law 14653
subst 14652 17 112 14615 14654
spec 1901 168 3202
subst 14651 168 380 14655 14656
subst 12996 51 8 14625 14657
mp 2031 3202 14658
intro 14659
mp 14182 14371 14660
intro 14661
dne 14662
mp 2031 3202 14663
intro 14664
= 13 0
= 2 0
= 113 380
imp 14668 89
all 14669
imp 14670 89
imp 710 3321
imp 1633 14672
spec 5662 17 5665
spec 14673 168 14674
mp 1305 14675 3202
spec 102 17 3202
mp 14671 14676 14677
mp 1906 14614 14678
mp 1972 14679 3202
subst 9588 1 0 14680 9590
add0 0
law 14682
subst 14667 0 1 14681 14683
subst 14666 0 5 12972 14684
subst 14372 8 0 14685 14624
= 1795 5
imp 14687 89
all 14688
imp 14689 89
imp 14690 1434
= 8 638
imp 14692 89
all 14693
imp 14694 89
= 1436 1222
imp 1836 1504
imp 14697 89
imp 14698 89
imp 14696 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14695 14713
imp 14714 89
imp 14691 14715
imp 14716 89
imp 14690 14717
spec 1527 380 3202
spec 14718 168 14719
mp 1977 14720 13043
subst 12996 0 8 14686 14721
mp 2031 3202 14722
intro 14723
mp 10574 14665 14724
intro 14725
dne 14726
intro 14727
intro 14728
gen 14729
gen 14730
gen 14731
gen 14732
mp 2037 14180 14733
intro 14734
spec 892 1 3202
= 169 17
imp 14737 89
all 14738
imp 14739 89
imp 14740 1545
= 25 17
imp 14742 89
all 14743
imp 14744 89
= 1177 446
imp 1249 1602
imp 14747 89
imp 14748 89
imp 1461 14749
imp 14750 89
imp 14751 89
imp 14746 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 14745 14766
imp 14767 89
imp 14741 14768
imp 14769 89
* 52 51
= 14771 1
= 5836 5
= 3974 17
= 1597 5
imp 14775 14403
imp 917 14776
imp 1016 14777
imp 1016 14778
imp 14774 14779
= 3976 112
= 1046 1121
imp 14782 89
all 14783
imp 14784 89
+ 1126 446
= 17 14786
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 14785 14791
imp 14792 89
imp 14793 89
imp 1119 14794
imp 14795 89
imp 14796 89
imp 258 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
= 637 1121
imp 14806 89
all 14807
imp 14808 89
+ 1126 127
= 17 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14809 14815
imp 14816 89
imp 14817 89
imp 1119 14818
imp 14819 89
imp 14820 89
imp 258 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14429 1545
imp 1699 1602
imp 14831 89
imp 14832 89
imp 1348 14833
imp 14834 89
imp 14835 89
imp 14431 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
imp 8443 14850
imp 14851 89
imp 14830 14852
imp 14853 89
imp 1598 14854
imp 917 14855
imp 14829 14856
imp 14805 14857
imp 14781 14858
all 14859
= 6693 127
imp 3793 1545
imp 2586 1602
imp 14863 89
imp 14864 89
imp 1675 14865
imp 14866 89
imp 14867 89
imp 14478 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 8453 14882
imp 14883 89
imp 14862 14884
imp 14885 89
imp 1598 14886
imp 917 14887
imp 1495 14888
imp 1572 14889
imp 14861 14890
all 14891
all 14892
= 2352 590
imp 14894 89
all 14895
imp 14896 89
imp 14897 1545
= 1030 590
imp 14899 89
all 14900
imp 14901 89
= 1035 798
imp 1112 1602
imp 14904 89
imp 14905 89
imp 2388 14906
imp 14907 89
imp 14908 89
imp 14903 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14902 14923
imp 14924 89
imp 14898 14925
imp 14926 89
imp 1598 14927
imp 1146 14928
imp 1249 14929
imp 1461 14930
imp 14746 14931
all 14932
all 14933
all 14934
= 1023 597
imp 14936 89
all 14937
imp 14938 89
imp 14939 1028
= 2988 597
imp 14941 89
all 14942
imp 14943 89
= 2993 1036
imp 1075 5304
imp 14946 89
imp 14947 89
imp 14945 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14944 14962
imp 14963 89
imp 14940 14964
imp 14965 89
imp 1251 14966
imp 1146 14967
imp 1372 14968
imp 1214 14969
imp 14379 14970
all 14971
all 14972
all 14973
all 14974
imp 1251 4731
imp 1146 14976
imp 1249 14977
imp 1348 14978
imp 2532 14979
all 14980
all 14981
all 14982
all 14983
all 14984
spec 1539 5 3202
spec 14985 5 14986
spec 14975 51 14987
spec 14935 0 14988
spec 14893 1 14989
spec 14860 1 14990
spec 14780 51 14991
mp 14773 14992 5840
mp 847 14993 3202
mp 847 14994 3202
mp 312 14995 3202
* 10437 51
= 14997 1
spec 53 1 3202
= 14997 52
refl 14771
law 15001
subst 15000 52 1 14999 15002
subst 14998 52 1 14999 15003
mp 14772 14996 15004
mp 14770 3202 15005
intro 15006
gen 15007
mp 891 14736 15008
intro 15009
dne 15010
gen 15011
mp 1902 14735 15012
intro 15013
imp 10040 9981
imp 8063 9988
imp 15016 89
imp 15017 89
imp 10070 15018
imp 15019 89
imp 15020 89
imp 10046 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 10045 15035
imp 15036 89
imp 15015 15037
imp 15038 89
= 5768 0
imp 10104 15040
* 59 5392
= 15042 17
imp 15043 89
imp 1146 15044
imp 15045 89
imp 15046 89
imp 8129 15047
imp 15048 89
imp 15049 89
imp 10134 15050
imp 15051 89
imp 15052 89
imp 10110 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 10109 15067
imp 15068 89
imp 15041 15069
imp 15070 89
imp 14251 13572
* 59 5434
= 15073 17
imp 15074 89
imp 1146 15075
imp 15076 89
imp 15077 89
imp 8204 15078
imp 15079 89
imp 15080 89
imp 10199 15081
imp 15082 89
imp 15083 89
imp 14257 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 14256 15098
imp 15099 89
imp 15072 15100
imp 15101 89
* 638 1
* 1120 15103
* 15104 1436
= 15105 10659
s 10656
+ 15107 1
= 15108 14087
imp 15109 89
all 15110
imp 15111 89
+ 14092 10656
= 17 15113
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
imp 15112 15118
imp 15119 89
imp 15120 89
imp 14085 15121
imp 15122 89
imp 15123 89
imp 258 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
s 10657
+ 15133 1
= 15134 1923
imp 15135 89
all 15136
imp 15137 89
+ 1928 10657
= 17 15139
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 15138 15144
imp 15145 89
imp 15146 89
imp 1920 15147
imp 15148 89
imp 15149 89
imp 258 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
+ 848 638
= 15159 1022
+ 1022 848
= 15161 1222
= 740 1923
imp 15163 89
all 15164
imp 15165 89
+ 1928 112
= 17 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15166 15172
imp 15173 89
imp 15174 89
imp 1920 15175
imp 15176 89
imp 15177 89
imp 258 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
* 10659 1
* 15187 1837
= 15188 10656
= 1837 0
imp 11190 15190
+ 798 765
* 59 15192
= 15193 17
imp 15194 89
imp 1146 15195
imp 15196 89
imp 15197 89
imp 8307 15198
imp 15199 89
imp 15200 89
imp 11231 15201
imp 15202 89
imp 15203 89
imp 11196 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 11195 15218
imp 15219 89
imp 15191 15220
imp 15221 89
imp 15189 15222
imp 15186 15223
imp 11156 15224
imp 11183 15225
imp 15162 15226
+ 1222 1022
= 15228 1187
= 740 1744
imp 15230 89
all 15231
imp 15232 89
+ 1749 112
= 17 15234
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 15233 15239
imp 15240 89
imp 15241 89
imp 1741 15242
imp 15243 89
imp 15244 89
imp 258 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
= 9983 10657
= 5251 0
imp 11260 15255
+ 1036 798
* 59 15257
= 15258 17
imp 15259 89
imp 1146 15260
imp 15261 89
imp 15262 89
imp 11326 15263
imp 15264 89
imp 15265 89
imp 11302 15266
imp 15267 89
imp 15268 89
imp 11267 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 11265 15283
imp 15284 89
imp 15256 15285
imp 15286 89
imp 15254 15287
imp 15253 15288
imp 8063 15289
imp 11379 15290
imp 15229 15291
all 15292
+ 1187 1222
= 15294 1321
= 740 1811
imp 15296 89
all 15297
imp 15298 89
+ 1816 112
= 17 15300
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15299 15305
imp 15306 89
imp 15307 89
imp 1808 15308
imp 15309 89
imp 15310 89
imp 258 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
= 5392 0
imp 11392 15320
+ 1179 1036
* 59 15322
= 15323 17
imp 15324 89
imp 1146 15325
imp 15326 89
imp 15327 89
imp 11458 15328
imp 15329 89
imp 15330 89
imp 11434 15331
imp 15332 89
imp 15333 89
imp 11399 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 11397 15348
imp 15349 89
imp 15321 15350
imp 15351 89
imp 15043 15352
imp 15319 15353
imp 8129 15354
imp 10134 15355
imp 15295 15356
all 15357
all 15358
= 5434 0
imp 11523 15360
+ 1084 1179
* 59 15362
= 15363 17
imp 15364 89
imp 1146 15365
imp 15366 89
imp 15367 89
imp 11591 15368
imp 15369 89
imp 15370 89
imp 11567 15371
imp 15372 89
imp 15373 89
imp 11531 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 11529 15388
imp 15389 89
imp 15361 15390
imp 15391 89
imp 15074 15392
imp 1146 15393
imp 8204 15394
imp 10199 15395
imp 14257 15396
all 15397
all 15398
all 15399
imp 11635 1028
imp 11703 1152
imp 15402 89
imp 15403 89
imp 11679 15404
imp 15405 89
imp 15406 89
imp 11643 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 11641 15421
imp 15422 89
imp 15401 15423
imp 15424 89
imp 1251 15425
imp 1146 15426
imp 8307 15427
imp 11231 15428
imp 11196 15429
all 15430
all 15431
all 15432
all 15433
= 1177 1048
= 11742 590
imp 15436 89
all 15437
imp 15438 89
imp 15439 1028
= 1030 3146
imp 15441 89
all 15442
imp 15443 89
= 1035 4968
imp 11790 1155
imp 15446 89
imp 15447 89
imp 15445 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15444 15462
imp 15463 89
imp 15440 15464
imp 15465 89
imp 1251 15466
imp 1146 15467
imp 1249 15468
imp 11302 15469
imp 15435 15470
all 15471
all 15472
all 15473
all 15474
all 15475
spec 1539 1022 3202
spec 15476 848 15477
spec 15434 1436 15478
spec 15400 638 15479
spec 15359 10659 15480
spec 15293 1120 15481
spec 15227 15103 15482
= 15161 1
+ 848 446
s 15485
+ 1022 590
s 15487
= 15488 193
refl 15486
law 15490
subst 15489 15485 597 3202 15491
+ 51 4650
+ 51 15493
= 1 15488
= 15488 1
+ 15493 51
+ 51 4737
+ 15498 51
= 15499 1
+ 4650 51
+ 51 15501
+ 4737 51
+ 51 15503
= 15504 313
= 15503 1
+ 51 590
+ 446 15507
spec 7219 590 7225
+ 446 7164
+ 590 10917
= 15511 1030
+ 1 597
= 2988 15513
spec 15 590 3202
spec 15514 51 15515
refl 15510
law 15517
subst 15512 7164 15507 15516 15518
+ 4737 1
+ 590 2988
= 15520 15521
+ 4115 1
= 15523 7220
all 15524
spec 23 446 3202
spec 15525 590 15526
spec 15522 51 15527
subst 15506 15510 15508 15519 15528
subst 15506 15508 15493 15509 15529
refl 15502
law 15531
subst 15505 15501 15493 15530 15532
+ 15498 1
+ 51 15520
= 15534 15535
spec 3957 4650 3958
spec 15536 51 15537
subst 15500 15502 15494 15533 15538
s 15493
= 1 15499
+ 15493 0
s 15542
+ 15498 0
s 15544
= 15545 193
add0 15493
law 15547
refl 15543
law 15549
subst 15546 15542 15493 15548 15550
addS 15493 0
law 15552
subst 15500 15543 15540 15551 15553
refl 15497
law 15555
subst 15541 15497 15540 15554 15556
= 15487 1
+ 15507 446
+ 10889 590
= 15560 1
+ 51 5251
+ 51 5392
= 15563 313
spec 15514 446 15515
refl 15562
law 15566
subst 15564 5251 4650 15565 15567
+ 10889 1
+ 51 2988
= 15569 15570
spec 3957 590 3958
spec 15571 446 15572
subst 15561 15562 15493 15568 15573
= 15487 5253
= 1022 1
= 1 10917
= 10917 1
+ 590 0
s 15579
= 10925 193
add0 590
law 15582
refl 15580
law 15584
subst 15581 15579 590 15583 15585
addS 590 0
law 15587
subst 15578 15580 848 15586 15588
refl 7164
law 15590
subst 15577 7164 848 15589 15591
subst 15576 7164 15507 15516 15592
refl 15485
law 15594
subst 15575 848 15507 15593 15595
subst 15558 15559 15493 15574 15596
subst 15489 15485 15493 15597 15491
subst 15496 15540 15497 15557 15598
subst 15496 15497 15494 15539 15599
subst 15495 15486 15494 15600 15491
+ 15507 7159
+ 10889 15507
= 15603 1
+ 590 7159
+ 51 15605
+ 597 15507
+ 51 15607
= 15608 313
= 15607 1
+ 597 313
= 15611 15570
+ 765 8
+ 5 3131
= 15613 15614
all 15615
spec 34 590 3202
spec 15616 51 15617
spec 15612 446 15618
subst 15610 15562 15493 15568 15619
refl 15606
law 15621
subst 15609 15605 15493 15620 15622
spec 15571 7159 15572
subst 15604 15606 15494 15623 15624
+ 15507 638
+ 10889 848
= 15627 15569
= 848 1
= 1 7164
= 7164 1
= 15580 193
add0 446
law 15633
refl 8566
law 15635
subst 15632 8565 446 15634 15636
addS 446 0
law 15638
subst 15631 8566 638 15637 15639
refl 7162
law 15641
subst 15630 7162 638 15640 15642
subst 15629 7162 7159 7167 15643
refl 15626
law 15645
subst 15628 638 7159 15644 15646
+ 1 848
= 15161 15648
refl 15159
law 15650
subst 15649 848 15507 15593 15651
subst 15484 15626 15602 15647 15652
subst 15484 15602 15494 15625 15653
subst 15484 15494 15486 15601 15654
subst 15484 15486 1022 15492 15655
mp 15160 15483 15656
mp 11156 15657 12120
* 1321 112
s 15659
+ 15660 1
= 15661 1744
imp 15662 89
all 15663
imp 15664 89
+ 1749 15659
= 17 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15665 15671
imp 15672 89
imp 15673 89
imp 1741 15674
imp 15675 89
imp 15676 89
imp 258 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 4786 15685
spec 888 590 3202
spec 15686 5 15687
mp 1372 15688 3202
mp 15158 15658 15689
* 1187 112
s 15691
+ 15692 1
= 15693 1923
imp 15694 89
all 15695
imp 15696 89
+ 1928 15691
= 17 15698
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 15697 15703
imp 15704 89
imp 15705 89
imp 1920 15706
imp 15707 89
imp 15708 89
imp 258 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 4699 15717
spec 888 446 3202
spec 15718 1 15719
mp 5350 15720 3202
mp 15132 15690 15721
* 10659 1120
* 15723 1837
= 15724 1
* 5 15103
* 15726 127
* 848 15727
* 1120 1
* 15729 112
* 638 15730
+ 15728 15731
* 17 1120
* 15733 446
* 1022 15734
* 10660 127
* 848 15736
+ 15735 15737
= 15738 1
* 638 17
+ 13353 15740
* 1022 112
* 848 112
+ 15742 15743
= 15744 9791
= 1 765
= 1 15487
subst 15747 15485 597 3202 15595
refl 597
law 15749
subst 15746 597 15485 15748 15750
= 15744 1
+ 10665 10750
+ 17 15753
+ 17 15754
* 15486 17
* 15488 112
= 1 15757
= 15757 1
* 15494 17
+ 51 15498
* 15761 112
= 15762 1
* 15493 17
+ 3233 15764
* 15498 112
+ 3235 15766
= 15767 1
+ 17 15764
+ 112 15766
= 15770 113
= 15766 1
* 4650 17
+ 3233 15773
* 4737 112
+ 3235 15775
= 15776 1
+ 17 15773
+ 112 15775
= 15779 113
= 15775 1
+ 8010 8462
+ 10720 12759
= 15783 1
+ 10665 8462
+ 10688 12759
+ 10688 1
= 15786 15787
refl 15785
law 15789
subst 15788 8462 10750 12764 15790
+ 1 12759
= 15783 15792
refl 15782
law 15794
subst 15793 8010 10665 10727 15795
subst 15784 15785 15753 15791 15796
* 4737 1
+ 10709 10872
= 15798 15799
spec 10875 590 10876
spec 15800 17 15801
subst 15781 15782 15753 15797 15802
refl 15778
law 15804
subst 15780 15773 15753 15803 15805
+ 1 15775
= 15776 15807
refl 15774
law 15809
subst 15808 3233 17 3241 15810
subst 15777 15778 15754 15806 15811
* 15498 1
+ 55 15798
= 15813 15814
spec 3258 4650 3259
spec 15815 17 15816
subst 15772 15774 15754 15812 15817
refl 15769
law 15819
subst 15771 15764 15754 15818 15820
+ 1 15766
= 15767 15822
refl 15765
law 15824
subst 15823 3233 17 3241 15825
subst 15768 15769 15755 15821 15826
* 15761 1
+ 55 15813
= 15828 15829
spec 3258 15493 3259
spec 15830 17 15831
subst 15763 15765 15755 15827 15832
= 15757 3263
refl 15756
law 15835
subst 15834 15486 15494 15600 15836
subst 15759 15760 15755 15833 15837
subst 15758 15756 15755 15838 15836
+ 17 10750
+ 17 10665
+ 15840 15841
+ 112 12570
+ 112 10688
+ 15843 15844
= 15845 1
+ 10750 15841
+ 17 15847
+ 12570 15844
+ 112 15849
= 15850 113
= 15849 1
+ 10750 10665
+ 17 15853
+ 12570 10688
+ 112 15855
= 15856 113
+ 12570 1
+ 1 12570
= 15858 15859
spec 15 10750 3202
spec 15860 10665 15861
refl 15854
law 15863
subst 15857 15853 15753 15862 15864
+ 12570 113
+ 112 15858
= 15866 15867
* 127 765
+ 15869 8
+ 15869 1
+ 5 15871
= 15870 15872
all 15873
spec 34 10750 3202
spec 15874 17 15875
spec 15868 10665 15876
subst 15852 15854 15754 15865 15877
refl 15848
law 15879
subst 15851 15847 15754 15878 15880
+ 15843 1
= 15882 15867
spec 7176 10750 7177
spec 15883 15841 15884
subst 15846 15848 15755 15881 15885
+ 15840 15740
+ 15843 15743
= 15888 15882
= 15743 1
* 7159 17
* 15507 112
= 15892 1
+ 3233 8010
+ 3235 10720
= 15895 1
+ 17 8010
+ 112 10720
= 15898 113
refl 15897
law 15900
subst 15899 8010 10665 10727 15901
+ 1 10720
= 15895 15903
refl 15894
law 15905
subst 15904 3233 17 3241 15906
subst 15896 15897 15841 15902 15907
* 15507 1
+ 55 10709
= 15909 15910
spec 3258 446 3259
spec 15911 17 15912
subst 15893 15894 15841 15908 15913
= 15743 3263
refl 15740
law 15916
subst 15915 638 7159 15644 15917
subst 15890 15891 15841 15914 15918
refl 15887
law 15920
subst 15889 15740 15841 15919 15921
+ 1 15743
= 15744 15923
= 15742 1
* 15507 17
* 10889 112
= 15927 1
+ 3233 8462
+ 3235 12759
= 15930 1
+ 17 8462
+ 112 12759
= 15933 113
refl 15932
law 15935
subst 15934 8462 10750 12764 15936
= 15930 15792
refl 15929
law 15939
subst 15938 3233 17 3241 15940
subst 15931 15932 15840 15937 15941
* 10889 1
+ 55 10872
= 15943 15944
spec 3258 590 3259
spec 15945 17 15946
subst 15928 15929 15840 15942 15947
= 15742 3263
refl 13353
law 15950
subst 15949 848 15507 15593 15951
subst 15925 15926 15840 15948 15952
refl 15741
law 15954
subst 15924 13353 15840 15953 15955
subst 15752 15887 15842 15922 15956
subst 15752 15842 15755 15886 15957
subst 15752 15755 15756 15839 15958
subst 15745 15485 597 15751 15959
* 1022 1
+ 15961 15737
= 15962 15744
= 1 15734
+ 590 638
= 15965 597
+ 597 848
= 15967 765
* 70 446
= 15969 112
imp 15186 15970
imp 1348 15971
imp 12033 15972
imp 15968 15973
imp 5391 15974
+ 765 1022
= 15976 798
= 2099 127
imp 15253 15978
imp 2586 15979
imp 12196 15980
imp 15977 15981
imp 5433 15982
all 15983
+ 798 1222
= 15985 1036
imp 15319 2906
imp 1112 15987
imp 1075 15988
imp 15986 15989
imp 5476 15990
all 15991
all 15992
imp 5488 11524
imp 5520 11597
imp 15995 89
imp 15996 89
imp 5106 15997
imp 15998 89
imp 15999 89
imp 5496 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 5494 16014
imp 16015 89
imp 15994 16016
imp 16017 89
imp 1146 1148
imp 3054 16019
imp 3595 16020
imp 5301 16021
imp 16018 16022
all 16023
all 16024
all 16025
imp 12297 1028
imp 12330 1152
imp 16028 89
imp 16029 89
imp 5211 16030
imp 16031 89
imp 16032 89
imp 12306 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 12304 16047
imp 16048 89
imp 16027 16049
imp 16050 89
imp 3173 1252
imp 3711 16052
imp 5367 16053
imp 16051 16054
all 16055
all 16056
all 16057
all 16058
= 12369 590
imp 16060 89
all 16061
imp 16062 89
imp 16063 1028
= 1030 1076
imp 16065 89
all 16066
imp 16067 89
= 1035 3676
imp 12415 1155
imp 16070 89
imp 16071 89
imp 16069 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 16068 16086
imp 16087 89
imp 16064 16088
imp 16089 89
= 1177 1047
imp 4908 1253
imp 16091 16092
imp 16090 16093
all 16094
all 16095
all 16096
all 16097
all 16098
spec 1262 597 3202
spec 16099 590 16100
spec 16059 127 16101
spec 16026 638 16102
spec 15993 17 16103
spec 15984 5 16104
spec 15975 15103 16105
mp 5325 16106 3202
= 15967 1
subst 15747 15485 15493 15597 15595
= 15967 2988
refl 15965
law 16111
subst 16110 638 7159 15644 16112
subst 16108 15605 15493 15620 16113
subst 16108 15493 15485 16109 16114
subst 16108 15485 597 3202 16115
mp 15966 16107 16116
mp 1348 16117 3202
mp 1372 16118 3202
mp 15132 16119 15721
refl 15727
law 16121
subst 15964 15727 17 16120 16122
* 848 1
+ 15742 16124
= 16125 15744
= 1 15736
= 15485 597
imp 8166 2804
imp 8204 2910
imp 16130 89
imp 16131 89
imp 3595 16132
imp 16133 89
imp 16134 89
imp 8169 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 4281 16149
imp 16150 89
imp 16129 16151
imp 16152 89
imp 8265 1028
imp 8307 1152
imp 16155 89
imp 16156 89
imp 3711 16157
imp 16158 89
imp 16159 89
imp 8272 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 8270 16174
imp 16175 89
imp 16154 16176
imp 16177 89
= 15487 765
* 15187 127
= 16180 112
imp 4699 16181
imp 11156 16182
imp 12033 16183
imp 16179 16184
imp 16178 16185
= 4861 1187
imp 16187 89
all 16188
imp 16189 89
imp 16190 4792
= 3665 1036
imp 16192 89
all 16193
imp 16194 89
= 11266 1047
imp 11326 4804
imp 16197 89
imp 16198 89
imp 4908 16199
imp 16200 89
imp 16201 89
imp 16196 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 16195 16216
imp 16217 89
imp 16191 16218
imp 16219 89
+ 1222 597
= 16221 798
imp 4786 4787
imp 8063 16223
imp 12196 16224
imp 16222 16225
imp 16220 16226
all 16227
= 4946 1321
imp 16229 89
all 16230
imp 16231 89
imp 16232 4866
= 4861 1179
imp 16234 89
all 16235
imp 16236 89
= 11398 1076
imp 11458 4914
imp 16239 89
imp 16240 89
imp 4995 16241
imp 16242 89
imp 16243 89
imp 16238 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16237 16258
imp 16259 89
imp 16233 16260
imp 16261 89
+ 1187 765
= 16263 1036
imp 4860 2100
imp 8129 16265
imp 1075 16266
imp 16264 16267
imp 16262 16268
all 16269
all 16270
= 5058 1648
imp 16272 89
all 16273
imp 16274 89
imp 16275 4951
= 4946 1084
imp 16277 89
all 16278
imp 16279 89
= 11530 1038
imp 11591 5025
imp 16282 89
imp 16283 89
imp 5106 16284
imp 16285 89
imp 16286 89
imp 16281 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 16280 16301
imp 16302 89
imp 16276 16303
imp 16304 89
imp 8204 5477
imp 3595 16306
imp 8169 16307
imp 16305 16308
all 16309
all 16310
all 16311
= 5165 1085
imp 16313 89
all 16314
imp 16315 89
imp 16316 1028
= 5058 1047
imp 16318 89
all 16319
imp 16320 89
= 11642 3138
imp 5211 15404
imp 16323 89
imp 16324 89
imp 16322 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16321 16339
imp 16340 89
imp 16317 16341
imp 16342 89
imp 8307 1252
imp 3711 16344
imp 8272 16345
imp 16343 16346
all 16347
all 16348
all 16349
all 16350
spec 16099 848 16100
spec 16351 112 16352
spec 16312 446 16353
spec 16271 17 16354
spec 16228 1120 16355
spec 16186 1 16356
mp 16153 16357 3202
mp 16128 16358 3202
mp 1348 16359 3202
mp 15158 16360 15689
mp 5350 16361 3202
refl 15730
law 16363
subst 16127 15730 17 16362 16364
subst 16126 17 15730 16365 15955
subst 15963 17 15727 16123 16366
subst 15739 15741 10659 15960 16367
* 112 446
* 5 16369
* 1 16370
* 446 590
* 112 16372
* 5 16373
* 1 16374
* 5 10688
* 1 16376
* 5 127
* 1 16378
* 127 446
* 5 16380
* 1 16381
* 127 16372
* 5 16383
* 1 16384
* 127 590
* 5 16386
* 1 16387
+ 16385 16388
+ 16382 16389
+ 16379 16390
+ 16377 16391
+ 16375 16392
+ 16371 16393
+ 5574 16394
= 1 15738
+ 16375 16377
+ 16371 16397
+ 5574 16398
+ 16391 16399
* 17 16372
* 5 16401
* 590 597
* 446 16403
* 17 16404
* 5 16405
+ 16406 10669
+ 16402 16407
+ 10666 16408
* 5 10411
* 17 16386
* 5 16411
* 127 16403
* 17 16413
* 5 16414
* 127 597
* 17 16416
* 5 16417
+ 16415 16418
+ 16412 16419
+ 16410 16420
+ 16409 16421
= 16422 1
+ 16377 16390
+ 16375 16424
+ 16371 16425
+ 5574 16426
+ 16379 16427
+ 16418 16408
+ 16415 16429
+ 16412 16430
+ 16410 16431
+ 10666 16432
= 16433 1
+ 16379 16426
+ 5574 16435
+ 10666 16431
+ 16410 16437
+ 16410 1
= 16438 16439
= 16437 1
+ 16379 16425
+ 16371 16442
+ 10666 16430
+ 16412 16444
+ 16412 1
= 16445 16446
= 16444 1
+ 16379 16424
+ 16375 16449
+ 10666 16429
+ 16415 16451
+ 16415 1
= 16452 16453
+ 16418 1
+ 10666 16455
+ 10666 1
+ 16418 16457
= 16456 16458
+ 10689 8
+ 5 10691
= 16460 16461
all 16462
spec 34 16379 3202
spec 16463 16377 16464
spec 16459 16390 16465
refl 16450
law 16467
subst 16454 16449 16392 16466 16468
+ 10666 16453
+ 16415 16457
= 16470 16471
spec 16463 16375 16464
spec 16472 16424 16473
subst 16448 16450 16393 16469 16474
refl 16443
law 16476
subst 16447 16442 16393 16475 16477
+ 10666 16446
+ 16412 16457
= 16479 16480
spec 16463 16371 16464
spec 16481 16425 16482
subst 16441 16443 16394 16478 16483
refl 16436
law 16485
subst 16440 16435 16394 16484 16486
+ 10666 16439
+ 16410 16457
= 16488 16489
spec 16463 5574 16464
spec 16490 16426 16491
subst 16434 16436 16395 16487 16492
+ 16390 16399
+ 16379 16494
+ 16408 16421
+ 10666 16496
= 16497 16457
= 16496 1
+ 16377 16389
+ 16375 16500
+ 16371 16501
+ 5574 16502
+ 16382 16503
+ 16418 16407
+ 16415 16505
+ 16412 16506
+ 16410 16507
+ 16402 16508
= 16509 1
+ 16382 16502
+ 5574 16511
+ 16402 16507
+ 16410 16513
= 16514 16439
= 16513 1
+ 16382 16501
+ 16371 16517
+ 16402 16506
+ 16412 16519
= 16520 16446
= 16519 1
+ 16382 16500
+ 16375 16523
+ 16402 16505
+ 16415 16525
= 16526 16453
+ 16402 16455
+ 16402 1
+ 16418 16529
= 16528 16530
* 112 16403
* 17 16532
+ 16533 8
+ 16533 1
+ 5 16535
= 16534 16536
all 16537
spec 34 16382 3202
spec 16538 16377 16539
spec 16531 16389 16540
refl 16524
law 16542
subst 16527 16523 16424 16541 16543
+ 16402 16453
+ 16415 16529
= 16545 16546
spec 16538 16375 16539
spec 16547 16500 16548
subst 16522 16524 16425 16544 16549
refl 16518
law 16551
subst 16521 16517 16425 16550 16552
+ 16402 16446
+ 16412 16529
= 16554 16555
spec 16538 16371 16539
spec 16556 16501 16557
subst 16516 16518 16426 16553 16558
refl 16512
law 16560
subst 16515 16511 16426 16559 16561
+ 16402 16439
+ 16410 16529
= 16563 16564
spec 16538 5574 16539
spec 16565 16502 16566
subst 16510 16512 16427 16562 16567
+ 16389 16399
+ 16382 16569
+ 16407 16421
+ 16402 16571
= 16572 16529
= 16571 1
+ 16377 16388
+ 16375 16575
+ 16371 16576
+ 5574 16577
+ 16385 16578
+ 16418 10669
+ 16415 16580
+ 16412 16581
+ 16410 16582
+ 16406 16583
= 16584 1
+ 16385 16577
+ 5574 16586
+ 16406 16582
+ 16410 16588
= 16589 16439
= 16588 1
+ 16385 16576
+ 16371 16592
+ 16406 16581
+ 16412 16594
= 16595 16446
= 16594 1
+ 16385 16575
+ 16375 16598
+ 16406 16580
+ 16415 16600
= 16601 16453
+ 16406 16455
+ 16406 1
+ 16418 16604
= 16603 16605
* 597 765
* 590 16607
* 112 16608
* 17 16609
+ 16610 8
+ 16610 1
+ 5 16612
= 16611 16613
all 16614
spec 34 16385 3202
spec 16615 16377 16616
spec 16606 16388 16617
refl 16599
law 16619
subst 16602 16598 16500 16618 16620
+ 16406 16453
+ 16415 16604
= 16622 16623
spec 16615 16375 16616
spec 16624 16575 16625
subst 16597 16599 16501 16621 16626
refl 16593
law 16628
subst 16596 16592 16501 16627 16629
+ 16406 16446
+ 16412 16604
= 16631 16632
spec 16615 16371 16616
spec 16633 16576 16634
subst 16591 16593 16502 16630 16635
refl 16587
law 16637
subst 16590 16586 16502 16636 16638
+ 16406 16439
+ 16410 16604
= 16640 16641
spec 16615 5574 16616
spec 16642 16577 16643
subst 16585 16587 16503 16639 16644
+ 16388 16399
+ 16385 16646
+ 10669 16421
+ 16406 16648
= 16649 16604
= 16648 1
+ 16388 16398
+ 5574 16652
+ 10669 16420
+ 16410 16654
= 16655 16439
= 16654 1
+ 16388 16397
+ 16371 16658
+ 10669 16419
+ 16412 16660
= 16661 16446
= 16660 1
+ 16388 16377
+ 16375 16664
+ 10669 16418
+ 16415 16666
= 16667 16453
+ 10669 1
+ 1 10669
= 16669 16670
spec 15 16388 3202
spec 16671 16377 16672
refl 16665
law 16674
subst 16668 16664 16575 16673 16675
+ 10669 16453
+ 16415 16669
= 16677 16678
* 112 10676
* 17 16680
+ 16681 8
+ 16681 1
+ 5 16683
= 16682 16684
all 16685
spec 34 16388 3202
spec 16686 16375 16687
spec 16679 16377 16688
subst 16663 16665 16576 16676 16689
refl 16659
law 16691
subst 16662 16658 16576 16690 16692
+ 10669 16446
+ 16412 16669
= 16694 16695
spec 16686 16371 16687
spec 16696 16397 16697
subst 16657 16659 16577 16693 16698
refl 16653
law 16700
subst 16656 16652 16577 16699 16701
+ 10669 16439
+ 16410 16669
= 16703 16704
spec 16686 5574 16687
spec 16705 16398 16706
subst 16651 16653 16578 16702 16707
refl 16647
law 16709
subst 16650 16646 16578 16708 16710
+ 16407 1
+ 16406 16669
= 16712 16713
+ 16610 5
+ 16715 1
= 16716 16611
all 16717
spec 23 16385 3202
spec 16718 16388 16719
spec 16714 16399 16720
subst 16574 16647 16579 16711 16721
subst 16574 16579 16503 16645 16722
refl 16570
law 16724
subst 16573 16569 16503 16723 16725
+ 16408 1
+ 16402 16712
= 16727 16728
+ 16533 5
+ 16730 1
= 16731 16534
all 16732
spec 23 16382 3202
spec 16733 16389 16734
spec 16729 16399 16735
subst 16499 16570 16504 16726 16736
subst 16499 16504 16427 16568 16737
refl 16495
law 16739
subst 16498 16494 16427 16738 16740
+ 16409 1
+ 10666 16727
= 16742 16743
+ 10689 5
+ 16745 1
= 16746 16460
all 16747
spec 23 16379 3202
spec 16748 16390 16749
spec 16744 16399 16750
subst 16423 16495 16428 16741 16751
subst 16423 16428 16395 16493 16752
+ 16391 15731
+ 16409 15737
= 16755 16742
= 15737 1
+ 5574 16377
* 7159 16758
+ 16410 16418
* 15507 16760
= 16761 1
+ 16371 16375
+ 16758 16763
+ 16412 16415
+ 16760 16765
= 16766 1
+ 16377 16763
+ 5574 16768
+ 16418 16765
+ 16410 16770
= 16771 16439
= 16770 1
+ 16377 16375
+ 16371 16774
+ 16418 16415
+ 16412 16776
= 16777 16446
+ 1 16418
= 16455 16779
spec 15 16377 3202
spec 16780 16375 16781
refl 16775
law 16783
subst 16778 16774 16397 16782 16784
+ 16418 16446
+ 16412 16455
= 16786 16787
* 446 765
* 112 16789
* 17 16790
+ 16791 8
+ 16791 1
+ 5 16793
= 16792 16794
all 16795
spec 34 16377 3202
spec 16796 16371 16797
spec 16788 16375 16798
subst 16773 16775 16398 16785 16799
refl 16769
law 16801
subst 16772 16768 16398 16800 16802
+ 16760 1
+ 16410 16455
= 16804 16805
* 17 16369
+ 16807 5
+ 16808 1
+ 16807 8
= 16809 16810
all 16811
spec 23 5574 3202
spec 16812 16377 16813
spec 16806 16763 16814
subst 16767 16769 16399 16803 16815
* 51 16758
* 446 16758
+ 16817 16818
* 51 16760
* 590 16760
+ 16820 16821
= 16822 1
+ 16758 16818
+ 16760 16821
= 16825 16804
= 16821 1
* 446 5574
* 446 16377
+ 16828 16829
* 590 16410
* 590 16418
+ 16831 16832
= 16833 1
+ 16371 16829
+ 16412 16832
= 16836 16446
= 16832 1
* 446 16376
* 1 16839
* 590 16417
* 5 16841
= 16842 59
= 16841 1
* 446 10688
* 5 16845
* 590 16416
* 17 16847
= 16848 70
= 16847 1
* 16369 590
* 16386 1
* 127 10709
= 16852 16853
* 8001 1
* 446 59
= 16855 16856
all 16857
spec 86 112 3202
spec 16858 446 16859
spec 16854 590 16860
* 13094 590
* 13112 597
= 16863 12614
spec 10725 112 10726
refl 16862
law 16866
subst 16864 13094 16369 16865 16867
= 1 16863
* 13112 1
* 590 5819
= 16870 16871
spec 10738 112 10739
spec 16872 590 16873
subst 16869 16862 16845 16874 16867
subst 16850 16862 16851 16868 16875
subst 16850 16851 16373 16861 16876
refl 16846
law 16878
subst 16849 16845 16373 16877 16879
* 10748 10688
spec 10753 10688 10759
* 8001 10688
* 8462 16416
* 1 16416
= 16884 16885
refl 16883
law 16887
subst 16886 8001 10748 10765 16888
= 1 16884
spec 10772 10688 10773
subst 16890 16883 16839 16891 16888
subst 16844 16883 16881 16889 16892
subst 16844 16881 16846 16882 16893
subst 16844 16846 16374 16880 16894
refl 16840
law 16896
subst 16843 16839 16374 16895 16897
* 9489 16376
* 12785 1
* 5 10709
= 16900 16901
spec 85 446 5581
spec 16902 16376 16903
* 8894 16376
* 9095 16417
* 1 16417
= 16906 16907
spec 10725 1 10726
refl 16905
law 16910
subst 16908 8894 9489 16909 16911
= 1 16906
* 9095 1
* 590 59
= 16914 16915
spec 10738 1 10739
spec 16916 16376 16917
subst 16913 16905 16829 16918 16911
subst 16838 16905 16899 16912 16919
subst 16838 16899 16840 16904 16920
subst 16838 16840 16375 16898 16921
refl 16835
law 16923
subst 16837 16829 16375 16922 16924
+ 1 16832
= 16833 16926
= 16831 1
* 446 5573
* 1 16929
* 590 10411
* 5 16931
= 16932 59
= 16931 1
* 5 13094
* 17 13112
= 16936 70
refl 16935
law 16938
subst 16937 13094 16369 16865 16939
* 10748 112
spec 10753 112 10759
* 8001 112
* 8462 127
= 16944 5584
refl 16943
law 16946
subst 16945 8001 10748 10765 16947
= 1 16944
spec 10772 112 10773
subst 16949 16943 16929 16950 16947
subst 16934 16943 16941 16948 16951
subst 16934 16941 16935 16942 16952
subst 16934 16935 16370 16940 16953
refl 16930
law 16955
subst 16933 16929 16370 16954 16956
* 9489 5573
spec 16902 5573 16903
* 8894 5573
* 9095 10411
* 1 10411
= 16961 16962
refl 16960
law 16964
subst 16963 8894 9489 16909 16965
= 1 16961
spec 16916 5573 16917
subst 16967 16960 16828 16968 16965
subst 16928 16960 16958 16966 16969
subst 16928 16958 16930 16959 16970
subst 16928 16930 16371 16957 16971
refl 16830
law 16973
subst 16927 16828 16371 16972 16974
subst 16834 16835 16763 16925 16975
* 590 16439
+ 16831 10709
= 16977 16978
spec 10910 5574 10911
spec 16979 16377 16980
subst 16827 16830 16763 16976 16981
refl 16824
law 16983
subst 16826 16818 16763 16982 16984
+ 1 16821
= 16822 16986
= 16820 1
* 51 5574
* 51 16377
+ 16989 16990
* 51 16410
* 51 16418
+ 16992 16993
= 16994 1
+ 5574 16990
+ 16410 16993
= 16997 16439
spec 56 16377 3202
refl 16996
law 17000
subst 16998 16990 16377 16999 17001
+ 1 16993
= 16994 17003
spec 56 5574 3202
refl 16991
law 17006
subst 17004 16989 5574 17005 17007
subst 16995 16996 16758 17002 17008
* 51 16439
+ 16992 55
= 17010 17011
spec 4036 5574 4037
spec 17012 16377 17013
subst 16988 16991 16758 17009 17014
refl 16819
law 17016
subst 16987 16817 16758 17015 17017
subst 16823 16824 16764 16985 17018
spec 15911 16758 15912
subst 16762 16819 16764 17019 17020
subst 16762 16764 16399 16816 17021
* 7159 15730
* 15507 15736
= 17024 15909
= 15736 1
* 1 12785
+ 64 17027
* 17028 112
* 10951 127
= 17030 1
* 17027 112
+ 4646 17032
* 10695 127
+ 5266 17034
= 17035 1
+ 5574 17032
+ 16410 17034
= 17038 16439
= 17034 1
* 12785 112
* 1 17041
* 10694 127
* 5 17043
= 17044 59
= 17043 1
* 5 10720
* 597 127
* 17 17048
= 17049 70
spec 12762 112 12763
refl 17047
law 17052
subst 17050 10720 10688 17051 17053
spec 12789 112 12790
subst 17046 17047 16376 17054 17055
refl 17042
law 17057
subst 17045 17041 16376 17056 17058
* 10695 1
* 5 12787
= 17060 17061
spec 85 12785 5581
spec 17062 112 17063
subst 17040 17042 16377 17059 17064
refl 17037
law 17066
subst 17039 17032 16377 17065 17067
+ 1 17034
= 17035 17069
refl 17033
law 17071
subst 17070 4646 5574 5583 17072
subst 17036 17037 16758 17068 17073
* 10951 1
+ 5578 17060
= 17075 17076
+ 5687 5
* 17078 1
+ 11002 59
= 17079 17080
all 17081
spec 80 64 3202
spec 17082 17027 17083
spec 17077 112 17084
subst 17031 17033 16758 17074 17085
= 15736 5584
= 10660 1
+ 5 12785
* 17089 1
= 11027 1
+ 59 16900
= 11032 1
+ 64 16900
= 11036 5686
= 11031 1
* 5 10724
= 11040 1
* 64 590
spec 5580 590 5582
= 11045 12614
refl 2099
law 17102
subst 17101 59 64 5589 17103
= 1 11045
spec 10757 1 10758
spec 84 590 17106
subst 17105 2099 17097 17107 17103
subst 17098 2099 17099 17104 17108
subst 17098 17099 17027 17100 17109
= 11060 70
spec 12762 1 12763
refl 16901
law 17113
subst 17111 10709 10724 17112 17114
spec 12789 1 12790
subst 17096 16901 17097 17115 17116
subst 17096 17097 17027 17110 17117
refl 17094
law 17119
subst 17095 16900 17027 17118 17120
+ 1 11031
= 11032 17122
refl 17092
law 17124
subst 17123 59 64 5589 17125
subst 17093 17094 17028 17121 17126
* 11026 1
+ 70 12787
= 17128 17129
spec 10467 12785 10468
spec 17130 1 17131
subst 17091 17092 17028 17127 17132
= 10660 64
= 10659 1
* 15507 5
= 11091 1
+ 244 9095
= 11094 1
+ 5 9095
= 11097 25
refl 17140
law 17142
subst 17141 9095 12785 12796 17143
+ 1 10785
= 11094 17145
refl 17138
law 17147
subst 17146 244 5 13318 17148
subst 17139 17140 17089 17144 17149
spec 15945 5 15946
subst 17137 17138 17089 17150 17151
= 10659 5586
refl 1120
law 17154
subst 17153 848 15507 15593 17155
subst 17135 17136 17089 17152 17156
refl 15729
law 17158
subst 17134 1120 17089 17157 17159
subst 17088 17090 17028 17133 17160
subst 17087 15729 17028 17161 16364
subst 17026 17029 16758 17086 17162
refl 17023
law 17164
subst 17025 15730 16758 17163 17165
* 1 15736
= 15737 17167
refl 15731
law 17169
subst 17168 638 7159 15644 17170
subst 16757 17023 16759 17166 17171
subst 16757 16759 16399 17022 17172
refl 16754
law 17174
subst 16756 15731 16399 17173 17175
+ 1 15737
= 15738 17177
= 15735 1
+ 16379 16382
* 15507 17180
+ 10666 16402
* 10889 17182
= 17183 1
+ 17180 16389
+ 17182 1
+ 10666 16529
= 17186 17187
spec 16748 16382 16749
spec 17188 16389 17189
* 51 17180
* 590 17180
+ 17191 17192
* 51 17182
* 597 17182
+ 17194 17195
= 17196 1
+ 17180 17192
+ 17182 17195
= 17199 17186
= 17195 1
+ 16388 16385
spec 16671 16385 16672
* 590 16379
* 590 16382
+ 17204 17205
* 597 10666
* 597 16402
+ 17207 17208
= 17209 1
+ 16388 17205
+ 10669 17208
= 17212 16669
= 17208 1
* 590 16381
* 1 17215
* 597 16401
* 5 17217
= 17218 59
= 17217 1
* 590 16380
* 5 17221
* 597 16372
* 17 17223
= 17224 70
= 17223 1
* 127 9089
* 446 9112
= 17228 8894
spec 12762 446 12763
refl 17227
law 17231
subst 17229 9089 16372 17230 17232
* 16386 446
* 10667 1
* 446 10872
= 17235 17236
all 16916
spec 86 127 3202
spec 17238 590 17239
spec 17237 446 17240
* 13112 446
* 10973 590
= 17243 10724
spec 12762 127 12763
refl 17242
law 17246
subst 17244 13112 16386 17245 17247
= 1 17243
* 10973 1
* 597 8894
= 17250 17251
spec 12775 127 12776
spec 17252 446 17253
subst 17249 17242 17221 17254 17247
subst 17226 17242 17234 17248 17255
subst 17226 17234 17227 17241 17256
subst 17226 17227 16383 17233 17257
refl 17222
law 17259
subst 17225 17221 16383 17258 17260
* 12785 16380
spec 12789 16380 12790
* 9095 16380
* 10785 16372
* 1 16372
= 17265 17266
refl 17264
law 17268
subst 17267 9095 12785 12796 17269
= 1 17265
spec 12803 16380 12804
subst 17271 17264 17215 17272 17269
subst 17220 17264 17262 17270 17273
subst 17220 17262 17222 17263 17274
subst 17220 17222 16384 17261 17275
refl 17216
law 17277
subst 17219 17215 16384 17276 17278
* 10724 16381
* 10796 1
* 5 10872
= 17281 17282
spec 85 590 5581
spec 17283 16381 17284
* 10709 16381
* 9122 16401
* 1 16401
= 17287 17288
refl 17286
law 17290
subst 17289 10709 10724 17112 17291
= 1 17287
spec 12775 1 12776
spec 10737 16381 17294
subst 17293 17286 17205 17295 17291
subst 17214 17286 17280 17292 17296
subst 17214 17280 17216 17285 17297
subst 17214 17216 16385 17279 17298
refl 17211
law 17300
subst 17213 17205 16385 17299 17301
+ 1 17208
= 17209 17303
= 17207 1
* 590 16378
* 1 17306
* 597 10665
* 5 17308
= 17309 59
= 17308 1
* 5 13112
= 10974 70
refl 17312
law 17314
subst 17313 13112 16386 17245 17315
* 12785 127
spec 12789 127 12790
* 9095 127
* 10785 446
= 17320 9489
refl 17319
law 17322
subst 17321 9095 12785 12796 17323
= 1 17320
spec 12803 127 12804
subst 17325 17319 17306 17326 17323
subst 17311 17319 17317 17324 17327
subst 17311 17317 17312 17318 17328
subst 17311 17312 16387 17316 17329
refl 17307
law 17331
subst 17310 17306 16387 17330 17332
* 10724 16378
spec 17283 16378 17284
* 10709 16378
* 9122 10665
* 1 10665
= 17337 17338
refl 17336
law 17340
subst 17339 10709 10724 17112 17341
= 1 17337
spec 10737 16378 17294
subst 17343 17336 17204 17344 17341
subst 17305 17336 17334 17342 17345
subst 17305 17334 17307 17335 17346
subst 17305 17307 16388 17333 17347
refl 17206
law 17349
subst 17304 17204 16388 17348 17350
subst 17210 17211 17202 17302 17351
* 597 16457
+ 17207 10872
= 17353 17354
* 765 8
+ 9149 10789
= 17356 17357
all 17358
spec 74 590 3202
spec 17359 16379 17360
spec 17355 16382 17361
subst 17201 17206 17202 17352 17362
subst 17201 17202 16389 17203 17363
refl 17198
law 17365
subst 17200 17192 16389 17364 17366
+ 1 17195
= 17196 17368
= 17194 1
* 51 16379
* 51 16382
+ 17371 17372
* 51 10666
* 51 16402
+ 17374 17375
= 17376 1
+ 16379 17372
+ 10666 17375
= 17379 16457
spec 56 16382 3202
refl 17378
law 17382
subst 17380 17372 16382 17381 17383
+ 1 17375
= 17376 17385
spec 56 16379 3202
refl 17373
law 17388
subst 17386 17371 16379 17387 17389
subst 17377 17378 17180 17384 17390
* 51 16457
+ 17374 55
= 17392 17393
spec 4036 16379 4037
spec 17394 16382 17395
subst 17370 17373 17180 17391 17396
refl 17193
law 17398
subst 17369 17191 17180 17397 17399
subst 17197 17198 17185 17367 17400
spec 15945 17180 15946
subst 17184 17193 17185 17401 17402
subst 17184 17185 16391 17190 17403
* 15507 15727
* 10889 15734
= 17406 15943
= 15734 1
* 1 10748
+ 64 17409
* 17410 127
+ 5265 12563
* 17412 446
= 17413 1
* 64 127
* 17409 127
+ 17415 17416
* 12563 446
+ 10956 17418
= 17419 1
+ 16379 17416
+ 10666 17418
= 17422 16457
= 17418 1
* 10748 127
* 1 17425
* 10750 446
* 5 17427
= 17428 59
= 17427 1
* 5 5729
* 17 9089
= 17432 70
spec 10725 127 10726
refl 17431
law 17435
subst 17433 5729 16380 17434 17436
spec 10753 127 10759
subst 17430 17431 16381 17437 17438
refl 17426
law 17440
subst 17429 17425 16381 17439 17441
* 12563 1
* 5 10751
= 17443 17444
spec 85 10748 5581
spec 17445 127 17446
subst 17424 17426 16382 17442 17447
refl 17421
law 17449
subst 17423 17416 16382 17448 17450
+ 1 17418
= 17419 17452
spec 5580 127 5582
refl 17417
law 17455
subst 17453 17415 16379 17454 17456
subst 17420 17421 17180 17451 17457
* 17412 1
+ 5578 17443
= 17459 17460
spec 17082 17409 17083
spec 17461 127 17462
subst 17414 17417 17180 17458 17463
= 15734 9489
= 15733 1
+ 1 9489
* 5 17467
* 17 17089
= 17469 1
* 5 9489
+ 59 17471
* 17 12785
+ 69 17473
= 17474 1
+ 64 17471
+ 5265 17473
= 17477 5686
= 17473 1
* 64 446
spec 5580 446 5582
= 10650 10724
refl 1373
law 17483
subst 17482 59 64 5589 17484
= 1 10650
spec 84 446 17106
subst 17486 1373 17471 17487 17484
subst 17479 1373 17480 17485 17488
subst 17479 17480 17409 17481 17489
refl 17476
law 17491
subst 17478 17471 17409 17490 17492
+ 1 17473
= 17474 17494
refl 17472
law 17496
subst 17495 59 64 5589 17497
subst 17475 17476 17410 17493 17498
spec 10452 1 10453
spec 72 9489 17500
subst 17470 17472 17410 17499 17501
= 15733 70
= 1120 1
* 7159 1
= 17136 1
+ 55 8894
= 17138 1
+ 1 8894
= 17140 8
refl 17509
law 17511
subst 17510 8894 9489 16909 17512
+ 1 9095
= 17138 17514
spec 56 1 3202
refl 17507
law 17517
subst 17515 55 1 17516 17518
subst 17508 17509 17467 17513 17519
spec 15911 1 15912
subst 17506 17507 17467 17520 17521
= 1120 64
refl 15103
law 17524
subst 17523 638 7159 15644 17525
subst 17504 17505 17467 17522 17526
refl 15726
law 17528
subst 17503 15103 17467 17527 17529
subst 17466 17468 17410 17502 17530
subst 17465 15726 17410 17531 16122
subst 17408 17411 17180 17464 17532
refl 17405
law 17534
subst 17407 15727 17180 17533 17535
* 1 15734
= 15735 17537
refl 15728
law 17539
subst 17538 848 15507 15593 17540
subst 17179 17405 17181 17536 17541
subst 17179 17181 16391 17404 17542
refl 15732
law 17544
subst 17178 15728 16391 17543 17545
subst 15739 16754 16400 17176 17546
subst 15739 16400 16395 16753 17547
subst 16396 15732 16395 17548 17545
* 5 16372
* 1 17550
+ 17551 17027
+ 17409 17552
+ 64 17553
+ 112 127
* 17554 17555
* 17 16403
* 5 17557
+ 17558 10695
+ 12563 17559
+ 5265 17560
* 17561 4648
= 17562 1
+ 5574 16379
+ 17564 16426
+ 16410 10666
+ 17566 16431
= 17567 1
+ 17566 1
= 17569 16489
spec 16812 16379 16813
spec 17570 16426 17571
subst 17568 16436 16395 16487 17572
* 64 17555
* 17553 17555
+ 17574 17575
* 5265 4648
* 17560 4648
+ 17577 17578
= 17579 1
+ 17564 17575
+ 17566 17578
= 17582 17569
= 17578 1
+ 16371 16382
+ 17585 16501
+ 16412 16402
+ 17587 16506
= 17588 1
+ 17587 1
= 17590 16555
* 112 10667
* 17 17592
+ 17593 5
+ 17594 1
+ 17593 8
= 17595 17596
all 17597
spec 23 16371 3202
spec 17598 16382 17599
spec 17591 16501 17600
subst 17589 16518 16426 16553 17601
* 17409 17555
* 17552 17555
+ 17603 17604
* 12563 4648
* 17559 4648
+ 17606 17607
= 17608 1
+ 17585 17604
+ 17587 17607
= 17611 17590
= 17607 1
+ 16375 16385
+ 17614 16575
+ 16415 16406
+ 17616 16580
= 17617 1
+ 17616 1
= 17619 16623
* 446 16607
* 112 17621
* 17 17622
+ 17623 5
+ 17624 1
+ 17623 8
= 17625 17626
all 17627
spec 23 16375 3202
spec 17628 16385 17629
spec 17620 16575 17630
subst 17618 16599 16501 16621 17631
* 17551 17555
* 17027 17555
+ 17633 17634
* 17558 4648
* 10695 4648
+ 17636 17637
= 17638 1
+ 17614 17634
+ 17616 17637
= 17641 17619
= 17637 1
* 17027 127
+ 17032 17644
+ 17034 10957
= 17646 1
+ 16377 17644
+ 16418 10957
= 17649 16455
= 10957 1
* 1 17317
= 10968 59
= 10967 1
subst 17654 17312 16387 17316 17318
refl 17652
law 17656
subst 17653 17317 16387 17655 17657
spec 17062 127 17063
subst 17651 17652 16388 17658 17659
refl 17648
law 17661
subst 17650 17644 16388 17660 17662
+ 1 10957
= 17646 17664
refl 17645
law 17666
subst 17665 17032 16377 17065 17667
subst 17647 17648 16575 17663 17668
* 10695 128
+ 17034 17060
= 17670 17671
* 10698 8
* 10698 5
+ 17674 10991
= 17673 17675
all 17676
spec 74 17027 3202
spec 17677 112 17678
spec 17672 127 17679
subst 17643 17645 16575 17669 17680
refl 17640
law 17682
subst 17642 17634 16575 17681 17683
+ 1 17637
= 17638 17685
= 17636 1
* 17551 112
* 17551 127
+ 17688 17689
* 17558 127
* 17558 446
+ 17691 17692
= 17693 1
+ 16375 17689
+ 16415 17692
= 17696 16453
= 17692 1
* 17550 127
* 1 17699
* 17557 446
* 5 17701
= 17702 59
= 17701 1
* 16372 127
* 5 17705
* 16403 446
* 17 17707
= 17708 70
= 17707 1
* 446 16386
* 590 10667
= 17712 1
* 16380 590
* 16372 1
* 446 10709
= 17715 17716
spec 17238 446 17239
spec 17717 590 17718
* 5729 590
* 9089 597
= 17721 12614
refl 17720
law 17723
subst 17722 5729 16380 17434 17724
= 1 17721
* 9089 1
* 590 8894
= 17727 17728
spec 10738 127 10739
spec 17729 590 17730
subst 17726 17720 17711 17731 17724
subst 17713 17720 17714 17725 17732
subst 17713 17714 16383 17719 17733
* 446 13112
* 590 10973
= 17736 10709
refl 17735
law 17738
subst 17737 13112 16386 17245 17739
* 16403 1
* 590 10872
= 17741 17742
spec 10738 590 10739
spec 17743 127 17744
subst 17710 17735 17711 17740 17745
subst 17710 17711 16383 17734 17746
refl 17706
law 17748
subst 17709 17705 16383 17747 17749
* 17557 1
* 17 17741
= 17751 17752
spec 10757 16372 10758
spec 17753 127 17754
subst 17704 17706 16384 17750 17755
refl 17700
law 17757
subst 17703 17699 16384 17756 17758
* 17558 1
* 5 17751
= 17760 17761
spec 85 17550 5581
spec 17762 127 17763
subst 17698 17700 16385 17759 17764
refl 17695
law 17766
subst 17697 17689 16385 17765 17767
+ 1 17692
= 17693 17769
= 17691 1
* 17550 112
* 1 17772
* 17557 127
* 5 17774
= 17775 59
= 17774 1
* 16372 112
* 5 17778
* 16403 127
* 17 17780
= 17781 70
= 17780 1
* 446 10720
* 590 17048
= 17785 10709
refl 17784
law 17787
subst 17786 10720 10688 17051 17788
spec 17743 112 17744
subst 17783 17784 16845 17789 17790
subst 17783 16845 16373 16877 17791
refl 17779
law 17793
subst 17782 17778 16373 17792 17794
spec 17753 112 17754
subst 17777 17779 16374 17795 17796
refl 17773
law 17798
subst 17776 17772 16374 17797 17799
spec 17762 112 17763
subst 17771 17773 16375 17800 17801
refl 17690
law 17803
subst 17770 17688 16375 17802 17804
subst 17694 17695 17614 17768 17805
* 17558 128
+ 17691 17760
= 17807 17808
* 112 16607
* 17 17810
* 17811 8
* 17811 5
* 17811 1
+ 17813 17814
= 17812 17815
all 17816
spec 74 17551 3202
spec 17817 112 17818
spec 17809 127 17819
subst 17687 17690 17614 17806 17820
refl 17635
law 17822
subst 17686 17633 17614 17821 17823
subst 17639 17640 17615 17684 17824
* 17559 1
+ 17760 17060
= 17826 17827
+ 17811 5
* 17829 1
+ 17814 59
= 17830 17831
all 17832
spec 80 17551 3202
spec 17833 17027 17834
spec 17828 17555 17835
subst 17613 17635 17615 17825 17836
subst 17613 17615 16501 17632 17837
refl 17610
law 17839
subst 17612 17604 16501 17838 17840
+ 1 17607
= 17608 17842
= 17606 1
* 17409 112
+ 17845 17416
* 12563 127
+ 17847 17418
= 17848 1
+ 16371 17416
+ 16412 17418
= 17851 16446
refl 17850
law 17853
subst 17852 17416 16382 17448 17854
= 17848 17452
= 17847 1
* 1 16941
* 10750 127
* 5 17859
= 17860 59
= 17859 1
subst 17862 16935 16370 16940 16942
refl 17858
law 17864
subst 17861 16941 16370 17863 17865
spec 17445 112 17446
subst 17857 17858 16371 17866 17867
refl 17846
law 17869
subst 17856 17845 16371 17868 17870
subst 17849 17850 17585 17855 17871
* 12563 128
+ 17847 17443
= 17873 17874
* 12571 8
* 12571 5
* 12571 1
+ 17877 17878
= 17876 17879
all 17880
spec 74 17409 3202
spec 17881 112 17882
spec 17875 127 17883
subst 17844 17846 17585 17872 17884
refl 17605
law 17886
subst 17843 17603 17585 17885 17887
subst 17609 17610 17586 17841 17888
* 17560 1
+ 17443 17826
= 17890 17891
+ 12571 5
* 17893 1
+ 17878 59
= 17894 17895
all 17896
spec 80 17409 3202
spec 17897 17552 17898
spec 17892 17555 17899
subst 17584 17605 17586 17889 17900
subst 17584 17586 16426 17602 17901
refl 17581
law 17903
subst 17583 17575 16426 17902 17904
+ 1 17578
= 17579 17906
= 17577 1
+ 4646 17415
+ 5266 10956
= 17910 1
+ 5574 17415
+ 16410 10956
= 17913 16439
refl 17912
law 17915
subst 17914 17415 16379 17454 17916
+ 1 10956
= 17910 17918
refl 17909
law 17920
subst 17919 4646 5574 5583 17921
subst 17911 17912 17564 17917 17922
* 5265 128
+ 5266 5578
= 17924 17925
* 5687 8
* 5687 5
+ 17928 11002
= 17927 17929
all 17930
spec 74 64 3202
spec 17931 112 17932
spec 17926 127 17933
subst 17908 17909 17564 17923 17934
refl 17576
law 17936
subst 17907 17574 17564 17935 17937
subst 17580 17581 17565 17905 17938
* 17561 1
+ 5578 17890
= 17940 17941
spec 17082 17553 17083
spec 17942 17555 17943
subst 17563 17576 17565 17939 17944
subst 17563 17565 16395 17573 17945
* 17554 1436
* 17561 1837
= 17948 17940
spec 8512 112 8513
refl 17947
law 17951
subst 17949 1436 17555 17950 17952
* 1 1837
= 15724 17954
= 15723 1
* 17089 17467
* 11026 17089
= 17958 1
+ 17410 17552
+ 17412 1
+ 12563 1
+ 5265 17962
= 17961 17963
+ 17078 1
+ 5687 8
= 17965 17966
all 17967
spec 23 64 3202
spec 17968 17409 17969
spec 17964 17552 17970
* 12785 17467
+ 17468 17972
* 10694 17089
+ 17469 17974
= 17975 1
+ 17410 17972
+ 17412 17974
= 17978 17961
= 17974 1
+ 17027 17551
+ 10695 1
+ 1 10695
= 17982 17983
spec 15 17027 3202
spec 17984 17551 17985
* 12785 9489
+ 16900 17987
* 10694 12785
+ 11031 17989
= 17990 1
+ 17027 17987
+ 10695 17989
= 17993 17982
= 17989 1
* 5 17266
* 5 16403
* 17 17997
= 17998 1
* 64 16372
spec 5580 16372 5582
* 59 16372
* 69 16403
* 1 16403
= 18003 18004
refl 18002
law 18006
subst 18005 59 64 5589 18007
= 1 18003
spec 84 16372 17106
subst 18009 18002 17996 18010 18007
subst 17999 18002 18000 18008 18011
subst 17999 18000 17551 18001 18012
* 590 9489
* 5 18014
* 597 12785
* 17 18016
= 18017 70
= 18016 1
* 1 9089
* 5 9112
= 18021 59
refl 18020
law 18023
subst 18022 9089 16372 17230 18024
* 10724 446
spec 17283 446 17284
* 10709 446
* 9122 590
= 18029 10724
refl 18028
law 18031
subst 18030 10709 10724 17112 18032
= 1 18029
spec 10737 446 17294
subst 18034 18028 18014 18035 18032
subst 18019 18028 18026 18033 18036
subst 18019 18026 18020 18027 18037
subst 18019 18020 17266 18025 18038
refl 18015
law 18040
subst 18018 18014 17266 18039 18041
spec 12789 9489 12790
subst 17995 18015 17996 18042 18043
subst 17995 17996 17551 18013 18044
refl 17992
law 18046
subst 17994 17987 17551 18045 18047
+ 1 17989
= 17990 18049
refl 17988
law 18051
subst 18050 16900 17027 17118 18052
subst 17991 17992 17981 18048 18053
* 10694 8
+ 11031 12787
= 18055 18056
* 10697 8
* 10697 5
+ 18059 10982
= 18058 18060
all 18061
spec 74 12785 3202
spec 18062 1 18063
spec 18057 9489 18064
subst 17980 17988 17981 18054 18065
subst 17980 17981 17552 17986 18066
refl 17977
law 18068
subst 17979 17972 17552 18067 18069
+ 1 17974
= 17975 18071
refl 17973
law 18073
subst 18072 17468 17410 17502 18074
subst 17976 17977 17960 18070 18075
spec 17130 17467 17131
subst 17959 17973 17960 18076 18077
subst 17959 17960 17554 17971 18078
* 17089 15103
* 11026 1120
= 18081 17128
refl 18080
law 18083
subst 18082 15103 17467 17527 18084
* 1 1120
= 15723 18086
refl 15104
law 18088
subst 18087 1120 17089 17157 18089
subst 17956 18080 17957 18085 18090
subst 17956 17957 17554 18079 18091
refl 15105
law 18093
subst 17955 15104 17554 18092 18094
subst 15725 17947 17556 17953 18095
subst 15725 17556 16395 17946 18096
subst 15725 16395 15732 17549 18097
subst 15725 15732 10659 16368 18098
mp 15106 15722 18099
mp 15102 3202 18100
intro 18101
gen 18102
mp 10579 10580 18103
intro 18104
dne 18105
mp 15071 3202 18106
intro 18107
gen 18108
mp 10579 10580 18109
intro 18110
dne 18111
mp 15039 3202 18112
intro 18113
gen 18114
mp 10579 10580 18115
intro 18116
dne 18117
intro 18118
intro 18119
intro 18120
gen 18121
gen 18122
gen 18123
gen 18124
gen 18125
mp 1875 15014 18126
intro 18127
imp 262 1545
= 2 17
imp 18130 89
all 18131
imp 18132 89
= 1547 446
imp 1461 1605
imp 18135 89
imp 18136 89
imp 18134 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18133 18151
imp 18152 89
imp 18129 18153
imp 18154 89
* 55 51
= 18156 1
+ 0 5
= 18158 5
+ 0 17
= 18160 17
= 18156 5
= 740 0
imp 18163 89
all 18164
imp 18165 89
imp 18166 1545
= 1547 590
imp 1214 1605
imp 18169 89
imp 18170 89
imp 18168 18171
imp 18172 89
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 8984 18185
imp 18186 89
imp 18167 18187
imp 18188 89
imp 18162 18189
imp 978 18190
imp 312 18191
imp 1016 18192
imp 18161 18193
= 1547 112
= 637 0
imp 18196 89
all 18197
imp 18198 89
imp 18199 1545
= 2 127
imp 18201 89
all 18202
imp 18203 89
= 1547 597
imp 1348 1605
imp 18206 89
imp 18207 89
imp 18205 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18204 18222
imp 18223 89
imp 18200 18224
imp 18225 89
imp 1598 18226
imp 1146 18227
imp 1596 18228
imp 14805 18229
imp 18195 18230
all 18231
+ 0 127
= 18233 127
= 1046 0
imp 18235 89
all 18236
imp 18237 89
imp 18238 1545
= 2 446
imp 18240 89
all 18241
imp 18242 89
= 1547 765
imp 1675 1605
imp 18245 89
imp 18246 89
imp 18244 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18243 18261
imp 18262 89
imp 18239 18263
imp 18264 89
imp 1598 18265
imp 4595 18266
imp 1596 18267
imp 1572 18268
imp 18234 18269
all 18270
all 18271
= 2352 0
imp 18273 89
all 18274
imp 18275 89
imp 18276 1545
= 2 590
imp 18278 89
all 18279
imp 18280 89
= 1547 798
imp 2388 1605
imp 18283 89
imp 18284 89
imp 18282 18285
imp 18286 89
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18281 18299
imp 18300 89
imp 18277 18301
imp 18302 89
imp 1598 18303
imp 1146 18304
imp 1596 18305
imp 1461 18306
imp 18134 18307
all 18308
all 18309
all 18310
= 1023 0
imp 18312 89
all 18313
imp 18314 89
imp 18315 1028
= 2 597
imp 18317 89
all 18318
imp 18319 89
= 1547 1036
imp 1596 1152
imp 18322 89
imp 18323 89
imp 1075 18324
imp 18325 89
imp 18326 89
imp 18321 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18320 18341
imp 18342 89
imp 18316 18343
imp 18344 89
imp 1251 18345
imp 1146 18346
imp 1596 18347
imp 1214 18348
imp 18168 18349
all 18350
all 18351
all 18352
all 18353
spec 14985 0 14986
spec 18354 51 18355
spec 18311 5 18356
spec 18272 1 18357
spec 18232 51 18358
spec 18194 1 18359
spec 3 5 3202
mp 18159 18360 18361
mp 847 18362 3202
mp 312 18363 3202
mp 847 18364 3202
* 244 51
= 18366 1
= 18366 52
refl 18156
law 18369
subst 18368 55 1 17516 18370
subst 18367 52 1 14999 18371
mp 18157 18365 18372
mp 18155 3202 18373
intro 18374
gen 18375
mp 891 14736 18376
intro 18377
dne 18378
gen 18379
mp 1627 18128 18380
intro 18381
spec 181 590 3202
imp 4162 7849
imp 5295 18384
= 3665 17
imp 18386 89
all 18387
imp 18388 89
= 3665 5
imp 18390 89
all 18391
imp 18392 89
imp 108 18393
imp 18389 18394
all 18395
spec 125 848 3202
spec 18396 446 18397
spec 18385 590 18398
mp 1027 18399 3202
spec 1032 112 3202
mp 1178 18401 3202
intro 18402
mp 1034 18400 18403
mp 14939 18383 18404
intro 18405
dne 18406
intro 18407
mp 1029 3202 18408
+ 765 590
= 18410 798
imp 4699 2907
imp 18412 89
imp 18413 89
imp 2586 18414
imp 18415 89
imp 18416 89
imp 2388 18417
imp 18418 89
imp 18419 89
imp 18411 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
all 18429
imp 18430 89
spec 1170 112 3202
+ 597 446
= 18433 765
imp 15978 89
imp 5350 18435
imp 18436 89
imp 18437 89
imp 1699 18438
imp 18439 89
imp 18440 89
imp 4762 18441
imp 18442 89
imp 18443 89
imp 18434 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
spec 18429 17 3202
= 5920 597
imp 15970 89
imp 4595 18455
imp 18456 89
imp 18457 89
imp 1214 18458
imp 18459 89
imp 18460 89
imp 4675 18461
imp 18462 89
imp 18463 89
imp 18454 18464
imp 18465 89
imp 18466 89
all 18467
imp 18468 89
spec 18450 5 3202
spec 18467 1 3202
mp 1178 3202 3202
mp 1214 3202 3202
mp 1249 3202 3202
mp 1146 3202 3202
mp 1251 18475 3202
intro 18476
mp 1271 18474 18477
intro 18478
mp 1274 18473 18479
intro 18480
mp 1277 18472 18481
intro 18482
mp 1280 18471 18483
intro 18484
mp 18469 18470 18485
intro 18486
mp 18452 18453 18487
intro 18488
mp 18431 18432 18489
intro 18490
intro 18491
mp 1173 18409 18492
intro 18493
intro 18494
intro 18495
intro 18496
intro 18497
intro 18498
gen 18499
gen 18500
gen 18501
gen 18502
gen 18503
gen 18504
gen 18505
mp 1540 18382 18506
intro 18507
mp 1435 3202 13435
spec 181 5 3202
imp 108 3780
imp 1267 18511
imp 108 3785
imp 2526 18513
all 18514
spec 125 6 3202
spec 18515 1 18516
spec 18512 5 18517
mp 186 18518 3202
mp 204 18519 3202
mp 14740 18510 18520
intro 18521
dne 18522
intro 18523
mp 1522 18509 18524
intro 18525
intro 18526
gen 18527
gen 18528
mp 1528 18508 18529
intro 18530
= 127 112
= 446 127
= 590 446
* 590 193
* 446 193
= 18535 18536
* 597 193
= 18538 18535
= 597 590
imp 18539 18540
* 765 193
= 18542 221
= 765 5
imp 18543 18544
all 18545
spec 229 590 3202
spec 18546 446 18547
spec 18541 1 18548
= 10872 10709
* 597 430
= 18551 1
* 446 69
* 69 446
* 430 590
= 18555 1
* 590 430
= 1 18557
= 18557 1
= 18557 10709
refl 18553
law 18561
subst 18560 69 5265 5681 18562
subst 18559 10680 10666 10863 18563
subst 18558 18553 10666 18564 18562
= 18555 10724
refl 18554
law 18567
subst 18566 69 5265 5681 18568
subst 18556 10956 10666 11006 18569
subst 18556 10666 18553 18565 18570
= 1 18555
* 335 590
= 18573 127
imp 5350 18574
imp 12033 18575
imp 12196 18576
imp 12172 18577
imp 5433 18578
= 2905 446
imp 4699 18580
imp 1112 18581
imp 12253 18582
imp 12229 18583
imp 5476 18584
all 18585
imp 3054 11624
imp 3595 18587
imp 12286 18588
imp 16018 18589
all 18590
all 18591
imp 12297 11636
imp 12330 11709
imp 18594 89
imp 18595 89
imp 5211 18596
imp 18597 89
imp 18598 89
imp 12306 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 12304 18613
imp 18614 89
imp 18593 18615
imp 18616 89
imp 3173 11734
imp 3711 18618
imp 5367 18619
imp 18617 18620
all 18621
all 18622
all 18623
spec 12471 446 12548
spec 18624 127 18625
spec 18592 112 18626
spec 18586 17 18627
spec 18579 5 18628
mp 5391 18629 3202
mp 12127 18630 3202
mp 12033 18631 3202
mp 1348 18632 3202
mp 1495 18633 3202
subst 18572 18554 112 18634 18568
subst 5674 18554 18553 18571 18635
subst 12685 112 18553 18636 12558
= 1 10653
subst 18638 10650 12563 12692 12690
= 18551 10872
* 590 69
refl 18641
law 18642
subst 18640 69 5265 5681 18643
subst 18552 12730 12563 12871 18644
subst 18552 12563 10650 18639 18645
subst 18552 10650 18553 18637 18646
subst 18550 69 193 3202 18647
mp 18537 18549 18648
mp 18534 3202 18649
intro 18650
gen 18651
mp 10591 10622 18652
intro 18653
dne 18654
mp 18533 3202 18655
intro 18656
gen 18657
mp 10585 10586 18658
intro 18659
dne 18660
mp 18532 3202 18661
intro 18662
gen 18663
mp 10579 10580 18664
intro 18665
dne 18666
mp 14181 3202 18667
intro 18668
gen 18669
mp 10579 10580 18670
intro 18671
dne 18672
mp 37 3202 18673
intro 18674
gen 18675
mp 1310 10576 18676
intro 18677
dne 18678
mp 104 3202 18679
intro 18680
spec 12967 1 12968
mp 1305 18682 3202
mp 1427 18683 3202
subst 9588 1 0 18684 9590
subst 2247 0 1 18685 12971
mp 104 3202 18686
intro 18687
mp 10574 18681 18688
intro 18689
dne 18690
intro 18691
intro 18692
gen 18693
gen 18694
gen 18695
gen 18696
mp 1433 18531 18697
intro 18698
mp 1268 3202 3202
intro 18700
intro 18701
mp 1295 3202 18702
intro 18703
dne 18704
mp 1267 18705 3202
intro 18706
intro 18707
gen 18708
gen 18709
gen 18710
mp 1301 18699 18711
intro 18712
mp 1173 3202 3202
intro 18714
intro 18715
mp 1175 3202 18716
intro 18717
dne 18718
mp 1034 18719 18403
= 18554 112
= 18555 127
* 2230 597
= 18723 446
* 5729 765
= 18725 590
* 9089 798
= 18727 1
= 1 597
= 3665 1050
imp 18730 89
all 18731
imp 18732 89
+ 1055 798
= 17 18734
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 18733 18739
imp 18740 89
imp 18741 89
imp 1045 18742
imp 18743 89
imp 18744 89
imp 258 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
= 4861 3148
imp 18754 89
all 18755
imp 18756 89
+ 3153 1036
= 17 18758
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 18757 18763
imp 18764 89
imp 18765 89
imp 3145 18766
imp 18767 89
imp 18768 89
imp 258 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
= 740 3148
imp 18778 89
all 18779
imp 18780 89
+ 3153 112
= 17 18782
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
imp 18781 18787
imp 18788 89
imp 18789 89
imp 3145 18790
imp 18791 89
imp 18792 89
imp 258 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 9433
imp 18777 18802
= 740 3686
imp 18804 89
all 18805
imp 18806 89
+ 3691 112
= 17 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 18807 18813
imp 18814 89
imp 18815 89
imp 3683 18816
imp 18817 89
imp 18818 89
imp 258 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 18827 104
imp 5019 18828
all 18829
spec 1020 1036 3202
spec 18830 590 18831
spec 18803 17 18832
mp 18753 18833 3202
mp 1075 18834 3202
refl 590
law 18836
subst 18729 590 17 18835 18837
* 9489 798
= 18839 112
= 3561 1087
imp 18841 89
all 18842
imp 18843 89
+ 1092 765
= 17 18845
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 18844 18850
imp 18851 89
imp 18852 89
imp 1083 18853
imp 18854 89
imp 18855 89
imp 258 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
= 740 1050
imp 18865 89
all 18866
imp 18867 89
+ 1055 112
= 17 18869
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
imp 18868 18874
imp 18875 89
imp 18876 89
imp 1045 18877
imp 18878 89
imp 18879 89
imp 258 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
imp 18888 8510
imp 18753 18889
imp 18801 104
imp 3173 18891
all 18892
spec 1020 798 3202
spec 18893 446 18894
spec 18890 5 18895
mp 18864 18896 3202
mp 1112 18897 3202
refl 446
law 18899
subst 8921 446 5 18898 18900
* 70 798
= 18902 112
= 1023 1323
imp 18904 89
all 18905
imp 18906 89
+ 1328 597
= 17 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 18907 18913
imp 18914 89
imp 18915 89
imp 1320 18916
imp 18917 89
imp 18918 89
imp 258 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
= 3561 1650
imp 18928 89
all 18929
imp 18930 89
+ 1655 765
= 17 18932
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
imp 18931 18937
imp 18938 89
imp 18939 89
imp 1647 18940
imp 18941 89
imp 18942 89
imp 258 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
imp 4860 9319
imp 18951 18952
imp 12057 104
imp 1112 18954
all 18955
spec 1020 597 3202
spec 18956 127 18957
spec 18953 1 18958
mp 18927 18959 3202
imp 589 297
all 18961
all 18962
s 2088
= 637 18964
imp 18965 89
all 18966
imp 18967 89
* 1 18964
+ 18969 127
= 17 18970
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
imp 18968 18975
imp 18976 89
imp 18977 89
imp 18963 18978
imp 18979 89
imp 18980 89
imp 258 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
+ 798 597
= 1035 18990
= 8509 10918
= 127 765
imp 18992 18993
spec 9428 597 9429
spec 18994 798 18995
+ 1036 127
= 18997 1
+ 1036 765
= 1 18999
refl 18990
law 19001
subst 19000 18990 1036 3202 19002
subst 18998 1036 18990 19003 3202
mp 18991 18996 19004
subst 18989 112 597 19005 3202
mp 4786 18960 19006
subst 8892 127 1 19007 9436
subst 18903 1 127 19008 3202
subst 18840 5 446 18901 19009
subst 18728 17 590 18838 19010
intro 19011
mp 1148 3202 3202
intro 19013
intro 19014
mp 1150 3202 19015
intro 19016
dne 19017
mp 1148 19012 19018
intro 19019
intro 18475
intro 19021
mp 1150 3202 19022
intro 19023
dne 19024
mp 1146 19020 19025
intro 19026
mp 1151 3202 3202
intro 19028
intro 19029
mp 1153 3202 19030
intro 19031
dne 19032
mp 1151 19027 19033
intro 19034
mp 1112 3202 3202
intro 19036
intro 19037
mp 1153 3202 19038
intro 19039
dne 19040
mp 1112 19035 19041
intro 19042
mp 1154 3202 3202
intro 19044
intro 19045
mp 1156 3202 19046
intro 19047
dne 19048
mp 1154 19043 19049
intro 19050
mp 1075 3202 3202
intro 19052
intro 19053
mp 1156 3202 19054
intro 19055
dne 19056
mp 1075 19051 19057
intro 19058
mp 1157 3202 3202
intro 19060
intro 19061
mp 1159 3202 19062
intro 19063
dne 19064
mp 1157 19059 19065
intro 19066
mp 1037 3202 3202
intro 19068
intro 19069
mp 1159 3202 19070
intro 19071
dne 19072
mp 1037 19067 19073
intro 19074
mp 1160 19075 3202
mp 18726 3202 19076
intro 19077
gen 19078
mp 1162 3202 19079
intro 19080
dne 19081
mp 18724 3202 19082
intro 19083
gen 19084
mp 1165 3202 19085
intro 19086
dne 19087
mp 18722 3202 19088
intro 19089
gen 19090
mp 1168 3202 19091
intro 19092
dne 19093
mp 18721 3202 19094
intro 19095
gen 19096
mp 1171 18720 19097
intro 19098
dne 19099
intro 19100
intro 19101
intro 19102
intro 19103
intro 19104
gen 19105
gen 19106
gen 19107
gen 19108
gen 19109
gen 19110
gen 19111
mp 1263 18713 19112
intro 19113
= 169 1022
imp 19115 89
all 19116
imp 19117 89
imp 19118 297
all 19119
all 19120
* 1794 5
s 19122
= 637 19123
imp 19124 89
all 19125
imp 19126 89
* 1 19123
+ 19128 127
= 17 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19127 19134
imp 19135 89
imp 19136 89
imp 19121 19137
imp 19138 89
imp 19139 89
imp 258 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
= 740 19123
imp 19149 89
all 19150
imp 19151 89
+ 19128 112
= 17 19153
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
imp 19152 19158
imp 19159 89
imp 19160 89
imp 19121 19161
imp 19162 89
imp 19163 89
imp 258 19164
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 104
imp 19148 19173
all 19174
all 19175
imp 1020 19176
all 19177
imp 917 104
imp 1596 19179
all 19180
all 19181
ind 1020
spec 919 1 3202
mp 917 19184 3202
subst 9588 1 51 19185 9590
spec 919 5 3202
mp 1596 19187 3202
subst 2247 51 1 19186 19188
intro 19189
intro 19190
gen 19191
gen 19192
mp 19182 19183 19193
= 17 385
imp 19195 89
imp 1146 19196
imp 19197 89
imp 19198 89
all 19199
= 169 1222
imp 19201 89
all 19202
imp 19203 89
imp 19204 297
all 19205
all 19206
* 10035 5
s 19208
= 740 19209
imp 19210 89
all 19211
imp 19212 89
* 1 19209
+ 19214 112
= 17 19215
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
imp 19213 19220
imp 19221 89
imp 19222 89
imp 19207 19223
imp 19224 89
imp 19225 89
imp 258 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
all 19232
imp 19233 89
= 5 646
imp 19235 89
imp 4595 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
imp 19234 19241
spec 988 17 3202
spec 19242 5 19243
mp 19148 19244 3202
= 17 646
imp 19246 89
imp 4595 19247
imp 19248 89
imp 19249 89
all 19250
= 637 19209
imp 19252 89
all 19253
imp 19254 89
+ 19214 127
= 17 19256
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 19255 19261
imp 19262 89
imp 19263 89
imp 19207 19264
imp 19265 89
imp 19266 89
imp 258 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
= 169 1187
imp 19276 89
all 19277
imp 19278 89
imp 19279 297
all 19280
all 19281
* 10099 5
s 19283
= 740 19284
imp 19285 89
all 19286
imp 19287 89
* 1 19284
+ 19289 112
= 17 19290
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
imp 19288 19295
imp 19296 89
imp 19297 89
imp 19282 19298
imp 19299 89
imp 19300 89
imp 258 19301
imp 19302 89
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
= 5 15103
imp 19310 89
imp 5350 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19309 19316
spec 988 112 3202
spec 19317 5 19318
mp 19275 19319 3202
= 15740 1
mp 19246 3202 3202
intro 19322
intro 19323
mp 19248 3202 19324
intro 19325
dne 19326
subst 2188 17 646 19327 4430
= 15740 15103
imp 5350 2247
imp 1461 19330
imp 4699 104
imp 1372 19332
all 19333
spec 19334 5 3202
spec 19331 1 19335
= 112 643
imp 19337 89
imp 1495 19338
mp 1495 3202 3202
intro 19340
intro 19341
mp 19339 3202 19342
intro 19343
dne 19344
mp 1495 19336 19345
mp 4595 3202 3202
intro 19347
intro 19348
mp 19248 3202 19349
intro 19350
dne 19351
mp 4595 19346 19352
refl 643
law 19354
subst 19329 5 1 19353 19355
subst 19321 646 17 19328 19356
mp 19337 3202 3202
intro 19358
intro 19359
mp 19339 3202 19360
intro 19361
dne 19362
subst 5674 643 17 19357 19363
mp 14181 3202 19364
intro 19365
gen 19366
mp 19251 19320 19367
intro 19368
dne 19369
mp 37 3202 19370
intro 19371
gen 19372
mp 19200 19245 19373
intro 19374
dne 19375
intro 19376
intro 19377
gen 19378
gen 19379
intro 19380
gen 19381
mp 19178 19194 19382
mp 1021 19114 19383
intro 19384
imp 944 326
all 19386
imp 991 19387
all 19388
imp 917 326
all 19390
ind 991
spec 317 0 3202
subst 326 51 1 19186 19393
intro 19394
gen 19395
mp 19391 19392 19396
= 5 385
imp 19398 89
imp 1146 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 19172 19404
spec 988 5 3202
spec 19405 1 19406
mp 944 19407 3202
subst 2207 5 979 3202 9581
= 313 643
imp 19410 89
all 19411
imp 19412 89
imp 326 19413
imp 9274 19414
spec 333 168 3202
spec 19415 1 19416
spec 317 17 3202
mp 9270 19417 19418
imp 1146 326
spec 19420 1 3202
mp 978 19421 3202
mp 326 19419 19422
subst 326 979 5 19409 19423
intro 19424
mp 980 3202 3202
intro 19426
intro 19427
mp 982 3202 19428
intro 19429
dne 19430
mp 980 19425 19431
intro 19432
mp 978 3202 3202
intro 19434
intro 19435
mp 982 3202 19436
intro 19437
dne 19438
mp 978 19433 19439
intro 19440
mp 983 19441 3202
mp 322 3202 19442
intro 19443
gen 19444
mp 985 19408 19445
intro 19446
dne 19447
intro 19448
gen 19449
intro 19450
gen 19451
mp 19389 19397 19452
mp 992 19385 19453
intro 19454
imp 19200 89
= 112 646
imp 19457 89
imp 4595 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
s 15740
= 7 19464
imp 19465 89
all 19466
imp 19467 89
* 1 19464
+ 19469 5
= 112 19470
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19468 19475
imp 19476 89
imp 19477 89
all 19478
= 446 270
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
imp 268 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
all 19489
spec 417 5 3202
spec 19490 1 19491
spec 415 112 19492
= 127 15103
imp 19494 89
imp 5350 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
spec 19498 1 3202
= 127 251
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
imp 249 19506
imp 19507 89
= 590 270
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 268 19513
imp 19514 89
= 590 289
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 287 19520
imp 19521 89
imp 19515 19522
imp 1116 19523
all 19524
all 19525
= 169 1121
imp 19527 89
all 19528
imp 19529 89
+ 1126 17
= 127 19531
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 19530 19536
imp 19537 89
imp 19538 89
imp 19526 19539
imp 19540 89
imp 19541 89
imp 19508 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
spec 4593 17 3202
s 3233
= 243 19549
imp 19550 89
all 19551
imp 19552 89
* 1 19549
+ 19554 51
= 112 19555
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
imp 19553 19560
imp 19561 89
* 281 127
s 19563
= 280 19564
imp 19565 89
all 19566
imp 19567 89
* 1 19564
+ 19569 278
= 446 19570
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 19568 19575
imp 19576 89
imp 822 19577
imp 948 19578
all 19579
all 19580
imp 19581 19478
imp 19582 89
imp 19583 89
imp 19562 19584
imp 19585 89
spec 19545 5 3202
mp 19562 3202 3202
= 7 462
imp 19589 89
all 19590
imp 19591 89
* 1 462
+ 19593 5
= 590 19594
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 19592 19599
imp 19600 89
+ 18964 1
* 13449 446
s 19603
= 19602 19604
imp 19605 89
all 19606
imp 19607 89
* 1 19604
+ 19609 2088
= 590 19610
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
imp 19608 19615
imp 19616 89
imp 19601 19617
imp 10174 19618
* 281 590
s 19620
= 280 19621
imp 19622 89
all 19623
imp 19624 89
* 1 19621
+ 19626 278
= 597 19627
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 19625 19632
imp 19633 89
imp 606 19634
imp 19279 19635
all 19636
spec 19637 5 3202
spec 19619 1 19638
= 2988 1022
imp 19640 89
all 19641
imp 19642 89
= 3131 5
imp 19644 89
all 19645
imp 19646 89
imp 19647 3780
imp 9111 19648
spec 18515 590 18516
spec 19649 848 19650
mp 948 19651 3202
spec 102 590 3202
mp 19643 19652 19653
mp 19118 19639 19654
mp 822 19655 3202
intro 19656
intro 19657
gen 19658
gen 19659
mp 19581 3202 19660
mp 19477 19661 3202
intro 19662
mp 19583 19588 19663
intro 19664
mp 19586 19587 19665
intro 19666
mp 19547 19548 19667
intro 19668
mp 4595 3202 19669
+ 953 1
* 1794 17
s 19672
= 19671 19673
imp 19674 89
all 19675
imp 19676 89
* 1 19673
+ 19678 952
= 112 19679
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
imp 19677 19684
imp 19685 89
= 637 19673
imp 19687 89
all 19688
imp 19689 89
+ 19678 127
= 112 19691
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19690 19696
imp 19697 89
* 10035 112
s 19699
= 1046 19700
imp 19701 89
all 19702
imp 19703 89
* 1 19700
+ 19705 446
= 127 19706
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 19704 19711
imp 19712 89
= 7 19700
imp 19714 89
all 19715
imp 19716 89
+ 19705 5
= 127 19718
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
imp 19717 19723
imp 19724 89
imp 19725 5674
imp 19713 19726
* 10099 127
s 19728
= 169 19729
imp 19730 89
all 19731
imp 19732 89
* 1 19729
+ 19734 17
= 446 19735
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 19733 19740
imp 19741 89
= 7 19729
imp 19743 89
all 19744
imp 19745 89
+ 19734 5
= 446 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19746 19752
imp 19753 89
imp 19754 104
imp 19742 19755
all 19756
= 169 462
imp 19758 89
all 19759
imp 19760 89
+ 19593 17
= 590 19762
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
imp 19761 19767
imp 19768 89
imp 19601 104
imp 19769 19770
all 19771
all 19772
= 597 540
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 538 19778
imp 19779 89
= 597 692
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 691 19785
imp 19786 89
imp 19787 104
imp 19780 19788
all 19789
all 19790
all 19791
spec 705 17 3202
spec 19792 5 19793
spec 19773 636 19794
spec 19757 112 19795
spec 19727 646 19796
mp 19698 19797 3202
= 2352 848
imp 19799 89
all 19800
imp 19801 89
s 15743
= 7 19803
imp 19804 89
all 19805
imp 19806 89
* 1 19803
+ 19808 5
= 127 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 19807 19814
imp 19815 89
+ 1121 1
= 19817 19700
imp 19818 89
all 19819
imp 19820 89
+ 19705 1120
= 127 19822
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 19821 19827
imp 19828 89
imp 19816 19829
imp 19802 19830
imp 19118 19578
all 19832
spec 19833 127 3202
spec 19831 1 19834
mp 7985 19835 8029
mp 19477 19836 3202
mp 19686 19798 19837
mp 19457 19670 19838
intro 19839
mp 19460 19501 19840
intro 19841
mp 19500 3202 19842
intro 19843
gen 19844
mp 19479 19493 19845
intro 19846
dne 19847
intro 19848
mp 932 3202 3202
intro 19850
intro 19851
mp 934 3202 19852
intro 19853
dne 19854
mp 932 19849 19855
intro 19856
mp 855 3202 3202
intro 19858
intro 19859
mp 934 3202 19860
intro 19861
dne 19862
mp 855 19857 19863
intro 19864
mp 935 3202 3202
intro 19866
intro 19867
mp 937 3202 19868
intro 19869
dne 19870
mp 935 19865 19871
intro 19872
mp 258 3202 3202
intro 19874
intro 19875
mp 937 3202 19876
intro 19877
dne 19878
mp 258 19873 19879
intro 19880
mp 938 19881 3202
mp 19463 3202 19882
intro 19883
gen 19884
mp 940 3202 19885
intro 19886
dne 19887
mp 19456 3202 19888
intro 19889
gen 19890
mp 943 3202 19891
intro 19892
dne 19893
intro 19894
gen 19895
gen 19896
mp 989 19455 19897
intro 19898
= 5 51
= 17 51
= 637 19549
imp 19902 89
all 19903
imp 19904 89
+ 19554 127
= 112 19906
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
imp 19905 19911
imp 19912 89
= 7 19549
imp 19914 89
all 19915
imp 19916 89
+ 19554 5
= 112 19918
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
imp 19917 19923
imp 19924 89
imp 19925 9065
imp 19913 19926
s 3235
= 169 19928
imp 19929 89
all 19930
imp 19931 89
* 1 19928
+ 19933 17
= 127 19934
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
imp 19932 19939
imp 19940 89
= 7 19928
imp 19942 89
all 19943
imp 19944 89
+ 19933 5
= 127 19946
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
imp 19945 19951
imp 19952 89
imp 19953 104
imp 19941 19954
all 19955
= 590 540
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
imp 538 19961
imp 19962 89
= 590 692
imp 19964 89
all 19965
imp 19966 89
imp 19967 89
imp 691 19968
imp 19969 89
imp 19970 104
imp 19963 19971
all 19972
all 19973
all 19974
spec 705 5 3202
spec 19975 1 19976
spec 703 0 19977
spec 19956 17 19978
spec 19927 51 19979
mp 905 19980 3202
mp 258 19981 3202
intro 19982
mp 905 3202 3202
intro 19984
intro 19985
mp 907 3202 19986
intro 19987
dne 19988
mp 905 19983 19989
intro 19990
mp 300 3202 3202
intro 19992
intro 19993
mp 907 3202 19994
intro 19995
dne 19996
mp 300 19991 19997
intro 19998
mp 908 3202 3202
intro 20000
intro 20001
mp 910 3202 20002
intro 20003
dne 20004
mp 908 19999 20005
intro 20006
mp 910 3202 19876
intro 20008
dne 20009
mp 258 20007 20010
intro 20011
mp 911 20012 3202
mp 19901 3202 20013
intro 20014
gen 20015
mp 913 3202 20016
intro 20017
dne 20018
mp 19900 3202 20019
intro 20020
gen 20021
mp 916 3202 20022
intro 20023
dne 20024
intro 20025
gen 20026
mp 920 19899 20027
intro 20028
imp 944 89
all 20030
imp 20031 89
imp 892 20032
all 20033
imp 917 89
all 20035
imp 20036 89
ind 892
spec 20035 51 3202
mp 312 20039 3202
intro 20040
mp 20037 20038 20041
imp 19172 89
all 20043
imp 20044 89
spec 20043 58 3202
s 9979
+ 20047 1
= 20048 19123
imp 20049 89
all 20050
imp 20051 89
+ 19128 9979
= 17 20053
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 20052 20058
imp 20059 89
imp 20060 89
imp 19121 20061
imp 20062 89
imp 20063 89
imp 258 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 978 20072
spec 888 5 3202
spec 20073 1 20074
mp 847 20075 3202
mp 886 20046 20076
intro 20077
mp 20045 3202 20078
intro 20079
gen 20080
mp 891 3202 20081
intro 20082
dne 20083
intro 20084
gen 20085
mp 20034 20042 20086
mp 893 20029 20087
intro 20088
* 638 127
s 20090
+ 20091 1
= 20092 19123
imp 20093 89
all 20094
imp 20095 89
+ 19128 20090
= 17 20097
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 20096 20102
imp 20103 89
imp 20104 89
imp 19121 20105
imp 20106 89
imp 20107 89
imp 258 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
* 848 446
s 20117
+ 20118 1
= 20119 19209
imp 20120 89
all 20121
imp 20122 89
+ 19214 20117
= 17 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 20123 20129
imp 20130 89
imp 20131 89
imp 19207 20132
imp 20133 89
imp 20134 89
imp 258 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
= 7 459
imp 20144 89
all 20145
imp 20146 89
* 1 459
+ 20148 5
= 590 20149
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
imp 20147 20154
imp 20155 89
imp 20156 277
imp 19204 20157
all 20158
all 20159
imp 20160 89
imp 20131 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 606 277
imp 19279 20169
all 20170
all 20171
imp 20172 89
imp 19297 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
* 380 17
= 798 767
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 764 20187
imp 20188 89
imp 20189 277
imp 758 20190
all 20191
all 20192
imp 20193 89
imp 754 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
all 20202
all 20203
spec 790 5 3202
spec 20204 1 20205
spec 788 380 20206
spec 20181 20182 20207
* 1022 590
s 20209
+ 20210 1
= 20211 19284
imp 20212 89
all 20213
imp 20214 89
+ 19289 20209
= 17 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20215 20221
imp 20222 89
imp 20223 89
imp 19282 20224
imp 20225 89
imp 20226 89
imp 258 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
* 1222 597
s 20236
+ 20237 1
= 20238 14087
imp 20239 89
all 20240
imp 20241 89
+ 14092 20236
= 17 20243
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 20242 20248
imp 20249 89
imp 20250 89
imp 14085 20251
imp 20252 89
imp 20253 89
imp 258 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
= 112 251
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 249 20267
imp 20268 89
= 446 289
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 287 20274
imp 20275 89
imp 19486 20276
imp 19279 20277
all 20278
all 20279
= 112 20216
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 20215 20285
imp 20286 89
imp 20287 89
imp 20280 20288
imp 20289 89
imp 20290 89
imp 20269 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
spec 20260 5 3202
spec 20294 1 3202
= 243 19928
imp 20299 89
all 20300
imp 20301 89
+ 19933 51
= 127 20303
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 20302 20308
imp 20309 89
= 313 1022
imp 20311 89
all 20312
imp 20313 89
s 8732
= 7 20315
imp 20316 89
all 20317
imp 20318 89
* 1 20315
+ 20320 5
= 446 20321
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 20319 20326
imp 20327 89
imp 20328 19925
imp 20314 20329
spec 20159 0 3202
spec 20330 51 20331
spec 317 446 3202
mp 7993 20332 20333
mp 20310 20334 3202
mp 258 3202 20335
= 5 597
imp 20337 89
* 281 446
s 20339
= 280 20340
imp 20341 89
all 20342
imp 20343 89
* 1 20340
+ 20345 278
= 590 20346
imp 20347 89
all 20348
imp 20349 89
imp 20350 89
imp 20344 20351
imp 20352 89
= 14068 1222
imp 20354 89
all 20355
imp 20356 89
= 13450 1187
imp 20358 89
all 20359
imp 20360 89
* 13449 590
s 20362
= 7 20363
imp 20364 89
all 20365
imp 20366 89
* 1 20363
+ 20368 5
= 597 20369
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 20367 20374
imp 20375 89
* 13449 127
s 20377
= 7 20378
imp 20379 89
all 20380
imp 20381 89
* 1 20378
+ 20383 5
= 446 20384
imp 20385 89
all 20386
imp 20387 89
imp 20388 89
imp 20382 20389
imp 20390 89
imp 20376 20391
imp 20361 20392
imp 774 20156
imp 14082 20394
all 20395
spec 20396 6 3202
spec 20393 58 20397
= 13450 6
imp 20399 89
all 20400
imp 20401 89
imp 3780 20402
spec 175 6 3202
spec 20403 597 20404
mp 1116 20405 3202
mp 20357 20398 20406
* 380 590
s 20408
= 7 20409
imp 20410 89
all 20411
imp 20412 89
* 1 20409
+ 20414 5
= 597 20415
imp 20416 89
all 20417
imp 20418 89
imp 20419 89
imp 20413 20420
imp 20421 89
= 19602 20363
imp 20423 89
all 20424
imp 20425 89
+ 20368 2088
= 597 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20426 20432
imp 20433 89
imp 20422 20434
imp 9138 20435
* 281 597
s 20437
= 280 20438
imp 20439 89
all 20440
imp 20441 89
* 1 20438
+ 20443 278
= 765 20444
imp 20445 89
all 20446
imp 20447 89
imp 20448 89
imp 20442 20449
imp 20450 89
imp 774 20451
imp 1218 20452
all 20453
spec 20454 5 3202
spec 20436 1 20455
mp 1116 20456 3202
all 20396
imp 1917 808
all 20459
all 20460
= 740 1187
imp 20462 89
all 20463
imp 20464 89
imp 699 20422
imp 20465 20466
imp 20461 20467
* 168 798
s 20469
= 7 20470
imp 20471 89
all 20472
imp 20473 89
* 1 20470
+ 20475 5
= 1036 20476
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 20474 20481
imp 20482 89
imp 20483 774
imp 1738 20484
all 20485
all 20486
imp 20156 774
imp 14082 20488
imp 20487 20489
all 20490
* 168 1036
s 20492
= 7 20493
imp 20494 89
all 20495
imp 20496 89
* 1 20493
+ 20498 5
= 1179 20499
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
imp 20497 20504
imp 20505 89
imp 20506 807
imp 589 20507
all 20508
all 20509
imp 606 807
imp 815 20511
imp 20510 20512
all 20513
all 20514
* 168 1179
s 20516
= 7 20517
imp 20518 89
all 20519
imp 20520 89
* 1 20517
+ 20522 5
= 1084 20523
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
imp 20521 20528
imp 20529 89
= 1036 599
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
imp 596 20535
imp 20536 89
imp 20530 20537
imp 589 20538
all 20539
all 20540
= 765 718
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
imp 716 20546
imp 20547 89
imp 20548 20483
imp 815 20549
imp 20541 20550
all 20551
all 20552
all 20553
* 168 1084
s 20555
= 7 20556
imp 20557 89
all 20558
imp 20559 89
* 1 20556
+ 20561 5
= 1047 20562
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
imp 20560 20567
imp 20568 89
imp 20569 606
imp 589 20570
all 20571
all 20572
imp 822 20506
imp 815 20574
imp 20573 20575
all 20576
all 20577
all 20578
all 20579
= 1076 800
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
imp 797 20585
imp 20586 89
imp 20587 606
imp 589 20588
all 20589
all 20590
= 1084 599
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
imp 596 20596
imp 20597 89
imp 822 20598
imp 815 20599
imp 20591 20600
all 20601
all 20602
all 20603
all 20604
all 20605
spec 831 446 3202
spec 20606 127 20607
spec 20580 112 20608
spec 20554 17 20609
spec 20515 1022 20610
spec 20491 5 20611
spec 20468 1 20612
mp 20458 20613 3202
mp 19204 20614 3202
mp 277 20615 3202
mp 20156 20457 20616
mp 20353 20407 20617
intro 20618
imp 2248 3780
imp 121 20620
spec 210 5 3202
spec 20621 597 20622
= 740 6
imp 20624 89
all 20625
imp 20626 89
imp 20627 121
spec 349 5 3202
spec 20628 597 20629
mp 19204 20630 3202
mp 4351 20623 20631
mp 20338 20632 3202
mp 1116 20619 20633
mp 296 3202 20634
intro 20635
* 6 17
s 20637
+ 20638 1
s 6
* 20640 127
s 20641
= 20639 20642
imp 20643 89
all 20644
imp 20645 89
* 1 20642
+ 20647 20637
= 446 20648
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
imp 20646 20653
imp 20654 89
subst 2207 5 597 3202 9581
+ 1189 1
* 1921 127
s 20658
= 20657 20659
imp 20660 89
all 20661
imp 20662 89
* 1 20659
+ 20664 1188
= 446 20665
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
imp 20663 20670
imp 20671 89
= 7 15107
imp 20673 89
all 20674
imp 20675 89
* 1 15107
+ 20677 5
= 127 20678
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
imp 20676 20683
imp 20684 89
= 1023 15107
imp 20686 89
all 20687
imp 20688 89
+ 20677 597
= 127 20690
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
imp 20689 20695
imp 20696 89
= 3561 15133
imp 20698 89
all 20699
imp 20700 89
* 1 15133
+ 20702 765
= 446 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20701 20708
imp 20709 89
= 7 15133
imp 20711 89
all 20712
imp 20713 89
+ 20702 5
= 446 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
imp 20722 9433
imp 20710 20723
= 169 11131
imp 20725 89
all 20726
imp 20727 89
* 1 11131
+ 20729 17
= 590 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20728 20735
imp 20736 89
= 7 11131
imp 20738 89
all 20739
imp 20740 89
+ 20729 5
= 590 20742
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
imp 20741 20747
imp 20748 89
imp 20749 104
imp 20737 20750
all 20751
= 169 20409
imp 20753 89
all 20754
imp 20755 89
+ 20414 17
= 597 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20756 20762
imp 20763 89
imp 20422 104
imp 20764 20765
all 20766
all 20767
= 765 540
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
imp 538 20773
imp 20774 89
= 765 692
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
imp 691 20780
imp 20781 89
imp 20782 104
imp 20775 20783
all 20784
all 20785
all 20786
spec 705 112 3202
spec 20787 17 20788
spec 20768 597 20789
spec 20752 590 20790
spec 20724 1 20791
* 1222 446
s 20793
= 1023 20794
imp 20795 89
all 20796
imp 20797 89
* 1 20794
+ 20799 597
= 590 20800
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 20798 20805
imp 20806 89
= 3561 1222
imp 20808 89
all 20809
imp 20810 89
= 3665 1187
imp 20812 89
all 20813
imp 20814 89
* 1187 590
s 20816
= 7 20817
imp 20818 89
all 20819
imp 20820 89
* 1 20817
+ 20822 5
= 597 20823
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
imp 20821 20828
imp 20829 89
imp 20830 20722
imp 20815 20831
spec 20396 597 3202
spec 20832 590 20833
spec 92 1022 3202
mp 20811 20834 20835
mp 20807 20836 3202
mp 20697 20792 20837
= 169 503
imp 20839 89
all 20840
imp 20841 89
* 1 503
+ 20843 17
= 446 20844
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20842 20849
imp 20850 89
subst 20851 5 597 3202 3202
mp 20685 20838 20852
subst 20672 590 1 20853 3202
subst 20655 597 5 20656 20854
mp 296 3202 20855
intro 20856
mp 20338 20636 20857
intro 20858
dne 20859
intro 20860
intro 20861
gen 20862
gen 20863
mp 19207 3202 20864
mp 20131 20865 3202
intro 20866
mp 20134 20336 20867
intro 20868
mp 20137 20298 20869
intro 20870
mp 20296 20297 20871
intro 20872
intro 20873
mp 20160 3202 3202
intro 20875
intro 20876
mp 20162 3202 20877
intro 20878
dne 20879
mp 20160 20874 20880
intro 20881
mp 20131 3202 3202
intro 20883
intro 20884
mp 20162 3202 20885
intro 20886
dne 20887
mp 20131 20882 20888
intro 20889
mp 20163 20890 3202
mp 20262 3202 20891
intro 20892
gen 20893
mp 20165 3202 20894
intro 20895
dne 20896
mp 20235 3202 20897
intro 20898
gen 20899
mp 20168 20208 20900
intro 20901
dne 20902
intro 20903
mp 754 3202 3202
intro 20905
intro 20906
mp 837 3202 20907
intro 20908
dne 20909
mp 754 20904 20910
intro 20911
mp 835 3202 3202
intro 20913
intro 20914
mp 837 3202 20915
intro 20916
dne 20917
mp 835 20912 20918
intro 20919
mp 838 3202 3202
intro 20921
intro 20922
mp 840 3202 20923
intro 20924
dne 20925
mp 838 20920 20926
intro 20927
mp 840 3202 19876
intro 20929
dne 20930
mp 258 20928 20931
intro 20932
mp 841 20933 3202
mp 20143 3202 20934
intro 20935
gen 20936
mp 843 3202 20937
intro 20938
dne 20939
mp 20116 3202 20940
intro 20941
gen 20942
mp 846 3202 20943
intro 20944
dne 20945
intro 20946
gen 20947
gen 20948
mp 889 20089 20949
intro 20950
* 380 597
s 20952
= 7 20953
imp 20954 89
all 20955
imp 20956 89
* 1 20953
+ 20958 5
= 765 20959
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
imp 20957 20964
imp 20965 89
imp 20966 89
all 20967
imp 807 89
all 20969
imp 20970 89
= 1036 270
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
imp 268 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
all 20981
spec 417 590 3202
spec 20982 446 20983
spec 20971 5 20984
= 169 20953
imp 20986 89
all 20987
imp 20988 89
+ 20958 17
= 765 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20989 20995
imp 20996 89
* 636 765
s 20998
= 7 20999
imp 21000 89
all 21001
imp 21002 89
* 1 20999
+ 21004 5
= 798 21005
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
imp 21003 21010
imp 21011 89
* 636 590
s 21013
= 169 21014
imp 21015 89
all 21016
imp 21017 89
* 1 21014
+ 21019 17
= 597 21020
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
imp 21018 21025
imp 21026 89
= 7 21014
imp 21028 89
all 21029
imp 21030 89
+ 21019 5
= 597 21032
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
imp 21031 21037
imp 21038 89
imp 21039 104
imp 21027 21040
* 638 597
s 21042
= 169 21043
imp 21044 89
all 21045
imp 21046 89
* 1 21043
+ 21048 17
= 765 21049
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 21047 21054
imp 21055 89
= 7 21043
imp 21057 89
all 21058
imp 21059 89
+ 21048 5
= 765 21061
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
imp 21060 21066
imp 21067 89
imp 21068 104
imp 21056 21069
all 21070
* 380 765
s 21072
= 169 21073
imp 21074 89
all 21075
imp 21076 89
* 1 21073
+ 21078 17
= 798 21079
imp 21080 89
all 21081
imp 21082 89
imp 21083 89
imp 21077 21084
imp 21085 89
= 7 21073
imp 21087 89
all 21088
imp 21089 89
+ 21078 5
= 798 21091
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 21090 21096
imp 21097 89
imp 21098 104
imp 21086 21099
all 21100
all 21101
= 1036 540
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
imp 538 21107
imp 21108 89
= 1036 692
imp 21110 89
all 21111
imp 21112 89
imp 21113 89
imp 691 21114
imp 21115 89
imp 21116 104
imp 21109 21117
all 21118
all 21119
all 21120
spec 705 446 3202
spec 21121 127 21122
spec 21102 17 21123
spec 21071 1 21124
spec 21041 5 21125
imp 21012 21039
imp 1732 21127
imp 758 20484
all 21129
spec 21130 17 3202
spec 21128 1 21131
mp 1911 21132 3202
mp 20966 21133 3202
mp 19601 21126 21134
mp 19769 21135 3202
subst 21012 1 5 21136 3202
mp 20997 3202 21137
intro 21138
gen 21139
mp 20968 20985 21140
intro 21141
dne 21142
intro 21143
intro 21144
intro 21145
gen 21146
gen 21147
gen 21148
gen 21149
gen 21150
gen 21151
gen 21152
mp 832 20951 21153
intro 21154
imp 445 365
imp 326 21156
all 21157
= 2347 5
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
imp 21158 21163
imp 21164 89
imp 21165 89
imp 326 21166
imp 21167 89
imp 21168 89
all 21169
= 6928 5
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
imp 368 21175
imp 21176 89
imp 21177 89
imp 326 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
spec 378 113 3202
spec 21183 5 21184
imp 807 277
imp 948 21186
all 21187
all 21188
imp 21189 89
imp 1004 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 774 725
imp 758 21199
all 21200
all 21201
imp 21202 89
all 21203
imp 3326 365
imp 326 21205
all 21206
imp 807 725
imp 948 21208
all 21209
all 21210
imp 21211 89
all 21212
imp 21213 89
imp 7013 21214
imp 21207 21215
imp 326 21216
imp 20483 725
imp 589 21218
all 21219
all 21220
imp 21221 89
all 21222
imp 21223 89
imp 4162 21224
imp 368 21225
imp 326 21226
all 21227
= 1179 599
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
imp 596 21233
imp 21234 89
imp 21235 725
imp 589 21236
all 21237
all 21238
imp 21239 89
all 21240
imp 21241 89
imp 19647 21242
imp 368 21243
imp 326 21244
all 21245
all 21246
spec 738 127 3202
spec 21247 112 21248
spec 21228 17 21249
spec 21217 1 21250
mp 326 21251 3202
mp 21158 21252 3202
= 2155 2346
imp 21254 89
all 21255
imp 21256 89
= 1030 1312
imp 21258 89
all 21259
imp 21260 89
imp 21174 7013
imp 21261 21262
spec 8537 5761 8539
spec 21263 1 21264
= 5761 5761
spec 21255 5 3202
refl 5761
law 21268
mp 21266 21267 21269
intro 21270
mp 21257 21265 21271
mp 21162 21272 3202
mp 3462 21253 21273
imp 20483 277
imp 1116 21275
all 21276
all 21277
imp 21278 89
imp 14793 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
= 637 20047
imp 21288 89
all 21289
imp 21290 89
* 1 20047
+ 21292 127
= 5 21293
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 21291 21298
imp 21299 89
= 127 20149
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 20147 21305
imp 21306 89
= 112 20149
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
imp 20147 21312
imp 21313 89
imp 21307 21314
imp 948 21315
all 21316
all 21317
imp 21318 89
imp 21300 21319
imp 21320 89
imp 21321 89
all 21322
imp 3326 494
imp 326 21324
all 21325
imp 6888 575
imp 326 21327
all 21328
s 10582
= 169 21330
imp 21331 89
all 21332
imp 21333 89
* 1 21330
+ 21335 17
= 5 21336
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
imp 21334 21341
imp 21342 89
= 446 599
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 596 21348
imp 21349 89
imp 21350 613
imp 1116 21351
all 21352
all 21353
imp 21354 89
imp 21343 21355
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
imp 361 21360
imp 21329 21361
imp 571 21362
imp 361 450
imp 326 21364
all 21365
= 5 19762
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 19761 21371
imp 21372 89
= 590 767
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 764 21378
imp 21379 89
= 112 767
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 764 21385
imp 21386 89
imp 21380 21387
imp 589 21388
all 21389
all 21390
imp 21391 89
imp 21373 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 445 21397
imp 21366 21398
imp 441 21399
all 21400
spec 629 1 3202
spec 628 5 21402
spec 21401 112 21403
spec 21363 17 21404
mp 322 21405 3202
mp 21326 21406 3202
= 6928 17
imp 21408 89
all 21409
imp 21410 89
= 113 1312
imp 21412 89
all 21413
imp 21414 89
= 128 7024
imp 21416 89
all 21417
imp 21418 89
imp 7128 710
imp 21419 21420
all 7005
spec 125 17 3202
spec 21422 2346 21423
spec 21421 5 21424
= 7151 2346
spec 21413 446 3202
spec 3968 446 3969
mp 21426 21427 21428
intro 21429
mp 21415 21425 21430
mp 21411 21431 3202
mp 117 21407 21432
= 2352 1470
imp 21434 89
all 21435
imp 21436 89
+ 1475 590
= 17 21438
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
imp 21437 21443
imp 21444 89
imp 20506 277
imp 1465 21446
all 21447
all 21448
imp 21449 89
imp 21445 21450
imp 21451 89
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
spec 21456 1 3202
imp 807 21314
imp 948 21460
all 21461
all 21462
imp 21463 89
imp 21300 21464
imp 21465 89
spec 21282 17 3202
mp 21300 3202 3202
= 446 20415
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
imp 20413 21473
imp 21474 89
= 127 20415
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
imp 20413 21480
imp 21481 89
imp 21475 21482
imp 9111 21483
= 446 767
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
imp 764 21489
imp 21490 89
imp 21380 21491
imp 1465 21492
all 21493
spec 21494 5 3202
spec 21484 1 21495
mp 948 21496 3202
* 380 798
s 21498
= 7 21499
imp 21500 89
all 21501
imp 21502 89
* 1 21499
+ 21504 5
= 1036 21505
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
imp 21503 21510
imp 21511 89
imp 21512 21475
imp 9111 21513
imp 20506 21380
imp 1465 21515
all 21516
spec 21517 5 3202
spec 21514 1 21518
mp 948 21519 3202
mp 807 21520 3202
mp 21307 21497 21521
intro 21522
intro 21523
gen 21524
gen 21525
mp 21463 21468 21526
intro 21527
mp 21466 21467 21528
intro 21529
mp 21284 21459 21530
intro 21531
intro 21532
mp 21318 3202 3202
intro 21534
intro 21535
mp 21320 3202 21536
intro 21537
dne 21538
mp 21318 21533 21539
intro 21540
intro 21468
intro 21542
mp 21320 3202 21543
intro 21544
dne 21545
mp 21300 21541 21546
intro 21547
mp 21321 21548 3202
mp 21458 3202 21549
intro 21550
gen 21551
mp 21323 21433 21552
intro 21553
dne 21554
mp 21287 3202 21555
intro 21556
gen 21557
mp 21204 21274 21558
intro 21559
dne 21560
intro 21561
mp 21162 3202 3202
intro 21563
intro 21564
mp 21164 3202 21565
intro 21566
dne 21567
mp 21162 21562 21568
intro 21569
mp 21158 3202 3202
intro 21571
intro 21572
mp 21164 3202 21573
intro 21574
dne 21575
mp 21158 21570 21576
intro 21577
mp 21165 3202 3202
intro 21579
intro 21580
mp 21167 3202 21581
intro 21582
dne 21583
mp 21165 21578 21584
intro 21585
mp 326 3202 3202
intro 21587
intro 21588
mp 21167 3202 21589
intro 21590
dne 21591
mp 326 21586 21592
intro 21593
mp 21168 21594 3202
mp 21198 3202 21595
intro 21596
gen 21597
mp 21170 21185 21598
intro 21599
dne 21600
gen 21601
gen 21602
gen 21603
gen 21604
mp 791 21155 21605
intro 21606
imp 774 21314
imp 5755 21608
all 21609
all 21610
imp 21611 89
all 21612
imp 21613 89
imp 361 21614
all 21615
spec 21615 5 3202
spec 92 5 3202
mp 14745 21617 21618
intro 21619
= 169 636
imp 21621 89
all 21622
imp 21623 89
imp 21624 21608
all 21625
all 21626
imp 21627 89
all 21628
imp 21629 89
imp 501 21630
imp 21615 21631
all 21632
imp 262 726
all 21634
all 21635
imp 21636 89
all 21637
imp 21638 89
imp 18133 21639
ind 21615
= 0 270
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
imp 268 21646
imp 21647 89
imp 20156 21648
imp 262 21649
all 21650
all 21651
spec 21637 0 3202
imp 97 3780
imp 18166 21654
spec 18515 0 18516
spec 21655 5 21656
mp 262 21657 3202
spec 97 5 3202
mp 18133 21658 21659
mp 14740 18510 21660
intro 21661
dne 21662
intro 21663
intro 21664
gen 21665
gen 21666
mp 21652 21653 21667
intro 21668
intro 21669
mp 21640 21641 21670
mp 361 3202 3202
= 169 638
imp 21673 89
all 21674
imp 21675 89
imp 807 613
imp 21676 21677
all 21678
all 21679
imp 21680 89
all 21681
imp 21682 89
imp 20422 89
all 21684
imp 774 89
all 21686
imp 21687 89
= 798 270
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
imp 268 21693
imp 21694 89
imp 21695 89
all 21696
imp 21697 89
all 21698
spec 417 446 3202
spec 21699 127 21700
spec 21688 5 21701
imp 20483 21387
imp 852 21703
all 21704
all 21705
imp 21706 89
all 21707
imp 21708 89
* 636 446
s 21710
= 169 21711
imp 21712 89
all 21713
imp 21714 89
* 1 21711
+ 21716 17
= 5 21717
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
imp 21715 21722
imp 21723 89
imp 21491 21387
imp 758 21725
all 21726
all 21727
imp 21728 89
imp 21724 21729
imp 21730 89
imp 21731 89
all 21732
= 59 590
imp 21734 89
all 21735
imp 21736 89
imp 3326 21737
imp 326 21738
all 21739
* 638 590
s 21741
= 169 21742
imp 21743 89
all 21744
imp 21745 89
* 1 21742
+ 21747 17
= 5 21748
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
imp 21746 21753
imp 21754 89
= 590 800
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
imp 797 21760
imp 21761 89
= 112 800
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
imp 797 21767
imp 21768 89
imp 21762 21769
imp 948 21770
all 21771
all 21772
imp 21773 89
imp 21755 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 3326 21779
imp 21740 21780
imp 8876 21781
= 313 590
imp 21783 89
all 21784
imp 21785 89
= 59 597
imp 21787 89
all 21788
imp 21789 89
imp 361 21790
imp 326 21791
all 21792
= 5 20990
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
imp 20989 21798
imp 21799 89
= 597 20476
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
imp 20474 21805
imp 21806 89
= 112 20476
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
imp 20474 21812
imp 21813 89
imp 21807 21814
imp 589 21815
all 21816
all 21817
imp 21818 89
imp 21800 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
imp 6888 21824
imp 21793 21825
imp 21786 21826
all 21827
= 765 599
imp 21829 89
all 21830
imp 21831 89
imp 21832 89
imp 596 21833
imp 21834 89
imp 21835 613
imp 589 21836
all 21837
all 21838
imp 21839 89
imp 585 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 361 21845
imp 578 21846
imp 571 21847
all 21848
all 21849
spec 629 5 3202
spec 21850 112 21851
spec 21828 17 21852
spec 21782 1 21853
mp 441 21854 3202
imp 6560 21737
imp 326 21856
spec 21857 1 3202
mp 326 21858 3202
imp 3462 108
imp 13683 21860
spec 125 1 3202
spec 124 112 21862
spec 21861 446 21863
mp 445 21864 3202
mp 3436 21865 3202
mp 6888 21859 21866
intro 21867
intro 21868
gen 21869
mp 453 21855 21870
imp 19647 108
imp 4351 21872
spec 124 590 21862
spec 21873 112 21874
* 636 597
s 21876
= 7 21877
imp 21878 89
all 21879
imp 21880 89
* 1 21877
+ 21882 5
= 765 21883
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
imp 21881 21888
imp 21889 89
imp 21890 7854
= 8 798
imp 21892 89
all 21893
imp 21894 89
imp 807 21895
all 21896
= 8 1036
imp 21898 89
all 21899
imp 21900 89
imp 20978 21901
all 21902
all 21903
spec 634 590 3202
spec 21904 446 21905
spec 21897 17 21906
spec 21891 1 21907
mp 20422 21908 3202
mp 6560 21875 21909
mp 4448 21910 3202
mp 445 21871 21911
imp 20506 21769
imp 19118 21913
all 21914
all 21915
imp 21916 89
all 21917
imp 21918 89
spec 21917 1 3202
= 5 446
imp 21921 89
= 740 597
imp 21923 89
all 21924
imp 21925 89
= 590 21091
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
imp 21090 21931
imp 21932 89
= 127 21091
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
imp 21090 21938
imp 21939 89
imp 21933 21940
imp 21926 21941
= 446 20476
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
imp 20474 21947
imp 21948 89
imp 21807 21949
imp 1116 21950
all 21951
spec 21952 5 3202
spec 21942 1 21953
mp 758 21954 3202
* 380 1036
s 21956
= 7 21957
imp 21958 89
all 21959
imp 21960 89
* 1 21957
+ 21962 5
= 1179 21963
imp 21964 89
all 21965
imp 21966 89
imp 21967 89
imp 21961 21968
imp 21969 89
imp 21970 21933
imp 21926 21971
imp 20530 21807
imp 1116 21973
all 21974
spec 21975 5 3202
spec 21972 1 21976
mp 758 21977 3202
mp 20483 21978 3202
mp 21491 21955 21979
intro 21980
spec 20621 446 20622
spec 20628 446 20629
mp 852 21983 3202
mp 3402 21982 21984
mp 21922 21985 3202
mp 758 21981 21986
mp 21387 3202 21987
intro 21988
* 6 765
s 21990
= 169 21991
imp 21992 89
all 21993
imp 21994 89
* 1 21991
+ 21996 17
= 127 21997
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
imp 21995 22002
imp 22003 89
subst 2207 5 446 3202 9581
* 848 798
s 22006
= 7 22007
imp 22008 89
all 22009
imp 22010 89
* 1 22007
+ 22012 5
= 1036 22013
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
imp 22011 22018
imp 22019 89
* 1022 765
s 22021
= 7 22022
imp 22023 89
all 22024
imp 22025 89
* 1 22022
+ 22027 5
= 127 22028
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
imp 22026 22033
imp 22034 89
= 637 22007
imp 22036 89
all 22037
imp 22038 89
+ 22012 127
= 1036 22040
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
imp 22039 22045
imp 22046 89
* 1022 1036
s 22048
= 1046 22049
imp 22050 89
all 22051
imp 22052 89
* 1 22049
+ 22054 446
= 1179 22055
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
imp 22053 22060
imp 22061 89
= 7 22049
imp 22063 89
all 22064
imp 22065 89
+ 22054 5
= 1179 22067
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
imp 22066 22072
imp 22073 89
imp 22074 5674
imp 22062 22075
* 1222 1179
s 22077
= 169 22078
imp 22079 89
all 22080
imp 22081 89
* 1 22078
+ 22083 17
= 1084 22084
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 22082 22089
imp 22090 89
= 7 22078
imp 22092 89
all 22093
imp 22094 89
+ 22083 5
= 1084 22096
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 22095 22101
imp 22102 89
imp 22103 104
imp 22091 22104
all 22105
* 380 1084
s 22107
= 169 22108
imp 22109 89
all 22110
imp 22111 89
* 1 22108
+ 22113 17
= 1047 22114
imp 22115 89
all 22116
imp 22117 89
imp 22118 89
imp 22112 22119
imp 22120 89
= 7 22108
imp 22122 89
all 22123
imp 22124 89
+ 22113 5
= 1047 22126
imp 22127 89
all 22128
imp 22129 89
imp 22130 89
imp 22125 22131
imp 22132 89
imp 22133 104
imp 22121 22134
all 22135
all 22136
= 1076 540
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
imp 538 22142
imp 22143 89
= 1076 692
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
imp 691 22149
imp 22150 89
imp 22151 104
imp 22144 22152
all 22153
all 22154
all 22155
spec 705 798 3202
spec 22156 765 22157
spec 22137 446 22158
spec 22106 112 22159
spec 22076 1 22160
mp 22047 22161 3202
mp 22020 22162 3202
subst 22035 112 1 22163 3202
intro 22164
* 6 1036
s 22166
= 169 22167
imp 22168 89
all 22169
imp 22170 89
* 1 22167
+ 22172 17
= 1179 22173
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
imp 22171 22178
imp 22179 89
subst 8921 446 5 22005 18900
subst 22180 5 446 22181 3202
mp 22020 22165 22182
subst 22004 446 5 22005 22183
mp 21387 3202 22184
intro 22185
mp 21922 21989 22186
intro 22187
dne 22188
intro 22189
intro 22190
gen 22191
gen 22192
mp 21706 21920 22193
intro 22194
intro 22195
mp 21728 3202 3202
intro 22197
intro 22198
mp 21730 3202 22199
intro 22200
dne 22201
mp 21728 22196 22202
intro 22203
mp 21724 3202 3202
intro 22205
intro 22206
mp 21730 3202 22207
intro 22208
dne 22209
mp 21724 22204 22210
intro 22211
mp 21731 22212 3202
mp 21919 3202 22213
intro 22214
gen 22215
mp 21733 21912 22216
intro 22217
dne 22218
mp 21709 3202 22219
intro 22220
gen 22221
mp 21685 21702 22222
intro 22223
dne 22224
mp 21683 3202 22225
intro 22226
gen 22227
mp 21613 21672 22228
intro 22229
dne 22230
intro 22231
= 25 168
imp 22233 89
all 22234
imp 22235 89
imp 186 108
imp 22236 22237
spec 124 193 21862
spec 22238 17 22239
spec 102 1 3202
mp 102 22240 22241
mp 501 22242 3202
mp 361 22232 22243
intro 22244
intro 22245
gen 22246
mp 21633 21671 22247
mp 21616 21620 22248
intro 22249
intro 22250
intro 22251
gen 22252
gen 22253
gen 22254
gen 22255
mp 739 21607 22256
intro 22257
+ 548 5
= 22259 446
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
imp 691 22264
imp 22265 89
+ 548 17
= 22267 446
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
imp 538 22272
imp 22273 89
= 740 21711
imp 22275 89
all 22276
imp 22277 89
* 21711 1
+ 22279 112
= 22280 590
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
imp 22278 22285
imp 22286 89
= 7 21711
imp 22288 89
all 22289
imp 22290 89
+ 22279 5
= 22292 590
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
imp 22291 22297
imp 22298 89
imp 22299 2247
imp 22287 22300
* 21742 1
+ 22302 17
= 22303 597
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 21746 22308
imp 22309 89
= 7 21742
imp 22311 89
all 22312
imp 22313 89
+ 22302 5
= 22315 597
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 22314 22320
imp 22321 89
imp 22322 104
imp 22310 22323
all 22324
= 662 765
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
imp 661 22330
imp 22331 89
= 386 765
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
imp 384 22337
imp 22338 89
imp 22339 104
imp 22332 22340
all 22341
all 22342
spec 681 127 3202
spec 22343 263 22344
spec 22325 5 22345
spec 22301 1 22346
+ 21716 5
= 590 22348
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 22291 22353
imp 22354 89
imp 22355 22299
* 592 1
+ 22357 5
= 22358 597
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
imp 596 22363
imp 22364 89
imp 606 22365
all 22366
= 765 270
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 268 22372
imp 22373 89
= 400 765
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
imp 268 22379
imp 22380 89
imp 22374 22381
all 22382
all 22383
spec 686 127 3202
spec 22384 112 22385
spec 22367 17 22386
spec 22356 5 22387
mp 547 22388 3202
mp 22274 22347 22389
spec 22356 1 22387
mp 699 22391 3202
mp 22266 22390 22392
intro 22393
intro 22394
gen 22395
gen 22396
gen 22397
gen 22398
gen 22399
mp 706 22258 22400
intro 22401
mp 268 3202 3202
intro 22403
intro 22404
mp 276 3202 22405
intro 22406
dne 22407
mp 268 3202 22408
mp 274 3202 3202
intro 22410
intro 22411
mp 276 3202 22412
intro 22413
dne 22414
spec 22269 1 3202
* 506 5
+ 22417 17
= 22418 1
subst 8892 127 270 3202 9436
= 22418 42
= 548 539
spec 66 264 3202
spec 22422 1 22423
refl 400
law 22425
subst 22421 399 269 22424 22426
subst 22419 270 127 22420 22427
mp 401 22416 22428
intro 22429
mp 22271 3202 22430
intro 22431
gen 22432
mp 273 22415 22433
intro 22434
dne 22435
mp 404 22409 22436
intro 22437
intro 22438
gen 22439
gen 22440
gen 22441
gen 22442
mp 687 22402 22443
intro 22444
imp 648 89
all 22446
+ 643 17
= 644 22448
= 8509 3967
imp 22450 18532
spec 9428 17 9429
spec 22451 643 22452
+ 15740 127
= 22454 1
+ 15103 112
+ 15740 112
= 22456 22457
imp 361 2247
imp 121 22459
spec 214 5 3202
spec 22460 1 22461
= 740 638
imp 22463 89
all 22464
imp 22465 89
+ 952 112
= 22467 590
+ 15103 127
= 22469 590
imp 22470 204
imp 22468 22471
imp 13913 22472
+ 1120 127
= 22474 597
+ 16124 446
= 22476 597
imp 22477 204
imp 22475 22478
imp 14011 22479
all 22480
= 2352 1222
imp 22482 89
all 22483
imp 22484 89
+ 1469 446
= 22486 765
+ 15961 17
= 22488 765
imp 22489 204
imp 22487 22490
imp 22485 22491
all 22492
all 22493
+ 1223 112
= 22495 798
* 1222 1
+ 22497 17
= 22498 798
imp 22499 204
imp 22496 22500
imp 14327 22501
all 22502
all 22503
all 22504
all 9359
spec 656 446 3202
spec 22506 127 22507
spec 22505 17 22508
spec 22494 112 22509
spec 22481 1 22510
spec 22473 5 22511
mp 22466 22512 3202
mp 648 22513 3202
mp 645 22514 3202
mp 108 22462 22515
= 22454 590
= 22456 590
imp 22518 361
imp 22517 22519
imp 10045 22520
+ 1120 446
= 22522 597
+ 16124 127
= 22524 597
imp 22525 204
imp 22523 22526
imp 10109 22527
all 22528
+ 1469 590
= 22530 765
imp 22531 22490
imp 14256 22532
all 22533
all 22534
spec 22505 112 22508
spec 22535 17 22536
spec 22529 5 22537
spec 22521 1 22538
mp 642 22539 3202
mp 645 22540 3202
mp 648 22541 3202
mp 204 22516 22542
subst 2207 5 1 22543 9581
subst 9588 1 5 22544 9590
refl 22448
law 22546
subst 22458 5 1 22545 22547
= 1 22467
refl 647
law 22550
subst 22549 647 446 3202 22551
subst 8510 647 22448 22548 22552
subst 22455 446 22448 22553 3202
mp 22449 22453 22554
mp 14181 3202 22555
intro 22556
gen 22557
mp 22447 3202 22558
intro 22559
dne 22560
mp 37 3202 22561
intro 22562
gen 22563
mp 665 3202 22564
intro 22565
dne 22566
intro 22567
mp 673 3202 3202
intro 22569
intro 22570
mp 675 3202 22571
intro 22572
dne 22573
mp 673 22568 22574
intro 22575
mp 384 3202 3202
intro 22577
intro 22578
mp 675 3202 22579
intro 22580
dne 22581
mp 384 22576 22582
intro 22583
mp 676 22584 3202
intro 22585
mp 666 3202 3202
intro 22587
intro 22588
mp 668 3202 22589
intro 22590
dne 22591
mp 666 22586 22592
intro 22593
intro 9719
intro 22595
mp 668 3202 22596
intro 22597
dne 22598
mp 661 22594 22599
intro 22600
mp 669 22601 3202
intro 22602
intro 22603
gen 22604
gen 22605
gen 22606
gen 22607
mp 682 22445 22608
intro 22609
s 22454
+ 22611 1
= 22612 22454
imp 22613 89
all 22614
imp 22615 89
spec 181 644 3202
+ 22467 1
= 22618 22454
imp 22619 89
all 22620
imp 22621 89
= 22612 22467
imp 22623 89
all 22624
imp 22625 89
+ 15743 446
s 22627
+ 22628 1
+ 13353 127
= 22629 22630
imp 22631 89
all 22632
imp 22633 89
+ 22630 1
= 22635 5
imp 22636 89
all 22637
imp 22638 89
= 22629 5
imp 22640 89
all 22641
imp 22642 89
imp 22639 22643
imp 22634 22644
* 1022 127
+ 22646 590
s 22647
+ 22648 1
= 22649 17
imp 22650 89
all 22651
imp 22652 89
= 22649 5
imp 22654 89
all 22655
imp 22656 89
imp 108 22657
imp 22653 22658
all 22659
s 644
spec 125 22661 3202
spec 22660 647 22662
spec 22645 644 22663
+ 15740 638
+ 22665 1
= 22666 22467
imp 22667 89
all 22668
imp 22669 89
= 22612 22665
imp 22671 89
all 22672
imp 22673 89
+ 15743 848
= 22629 22675
imp 22676 89
all 22677
imp 22678 89
+ 22675 1
= 22680 5
imp 22681 89
all 22682
imp 22683 89
imp 22684 22643
imp 22679 22685
+ 643 636
spec 22660 22687 22662
spec 22686 647 22688
+ 15740 636
+ 22690 1
= 22691 22665
imp 22692 89
all 22693
imp 22694 89
= 22612 22690
imp 22696 89
all 22697
imp 22698 89
+ 15743 638
= 22629 22700
imp 22701 89
all 22702
imp 22703 89
+ 22700 1
= 22705 5
imp 22706 89
all 22707
imp 22708 89
imp 22709 22643
imp 22704 22710
+ 643 380
spec 22660 22712 22662
spec 22711 22687 22713
= 22661 22712
= 22611 1
imp 22716 22643
spec 110 22661 3202
spec 22717 22712 22718
= 1 22690
addS 643 112
law 22721
refl 22712
law 22723
subst 22720 22712 22661 22722 22724
mp 22715 22719 22725
mp 22699 22714 22726
+ 15740 1
= 22728 15740
imp 22729 89
all 22730
imp 22731 89
+ 15743 1
= 22733 15743
imp 22734 89
all 22735
imp 22736 89
+ 15743 5
= 22705 22738
imp 22739 89
all 22740
imp 22741 89
imp 3321 22742
imp 22737 22743
+ 22646 1
= 22745 22646
imp 22746 89
all 22747
imp 22748 89
+ 22646 17
+ 22750 1
+ 22646 5
= 22751 22752
imp 22753 89
all 22754
imp 22755 89
imp 108 22756
imp 22749 22757
all 22758
+ 20793 1
= 22760 112
imp 22761 89
all 22762
imp 22763 89
+ 20793 17
+ 22765 1
= 22766 135
imp 22767 89
all 22768
imp 22769 89
imp 108 22770
imp 22764 22771
all 22772
all 22773
spec 144 643 3202
spec 22774 643 22775
spec 22759 380 22776
spec 22744 636 22777
spec 92 643 3202
mp 22732 22778 22779
mp 642 22780 3202
mp 22695 22727 22781
mp 22674 22689 22782
+ 952 1
= 22784 22467
imp 22785 89
all 22786
imp 22787 89
= 22666 952
imp 22789 89
all 22790
imp 22791 89
= 22680 13353
imp 22793 89
all 22794
imp 22795 89
= 13354 5
imp 22797 89
all 22798
imp 22799 89
imp 22800 22684
imp 22796 22801
+ 22646 1022
+ 22803 1
= 22804 17
imp 22805 89
all 22806
imp 22807 89
= 22804 5
imp 22809 89
all 22810
imp 22811 89
imp 108 22812
imp 22808 22813
all 22814
spec 125 22687 3202
spec 22815 646 22816
spec 22802 647 22817
* 638 168
+ 22819 1
= 22820 952
imp 22821 89
all 22822
imp 22823 89
= 22666 22819
imp 22825 89
all 22826
imp 22827 89
* 848 380
= 22680 22829
imp 22830 89
all 22831
imp 22832 89
+ 22829 1
= 22834 5
imp 22835 89
all 22836
imp 22837 89
imp 22838 22684
imp 22833 22839
* 636 6
spec 22815 22841 22816
spec 22840 646 22842
= 22687 22841
= 22665 1
imp 22845 22684
spec 110 22687 3202
spec 22846 22841 22847
= 1 22819
mulS 636 5
law 22850
refl 22841
law 22852
subst 22849 22841 22687 22851 22853
mp 22844 22848 22854
mp 22828 22843 22855
= 22834 1120
imp 22857 89
all 22858
imp 22859 89
imp 3780 22860
imp 19802 22861
= 1023 1022
imp 22863 89
all 22864
imp 22865 89
= 13362 1469
imp 22867 89
all 22868
imp 22869 89
imp 108 22870
imp 22866 22871
all 22872
* 1222 17
+ 22874 1
= 22875 148
imp 22876 89
all 22877
imp 22878 89
imp 108 22879
imp 3620 22880
all 22881
all 22882
spec 157 636 3202
spec 22883 636 22884
spec 22873 6 22885
spec 22862 1 22886
mp 7985 22887 8029
mp 186 22888 3202
mp 22824 22856 22889
mp 22792 22818 22890
= 647 647
spec 22786 17 3202
mp 22892 22893 22551
intro 22894
mp 22788 22891 22895
mp 22670 22783 22896
mp 22626 22664 22897
= 647 644
= 22467 1
imp 22900 22639
spec 110 647 3202
spec 22901 644 22902
= 1 22454
refl 644
law 22905
subst 22904 644 446 3202 22906
subst 22900 446 644 22907 3202
mp 22899 22903 22908
mp 22622 22898 22909
mp 22616 22617 22910
intro 22911
imp 204 89
spec 236 1 3202
spec 235 5 22914
mp 22913 22915 3202
mp 186 22912 22916
intro 22917
dne 22918
intro 22919
intro 22920
intro 22921
gen 22922
gen 22923
gen 22924
gen 22925
gen 22926
gen 22927
mp 657 22610 22928
intro 22929
+ 5 269
= 22931 127
spec 13681 269 3202
* 5 506
+ 17 22934
= 22935 1
spec 5831 269 5832
subst 22936 270 127 22420 22937
mp 22932 22933 22938
intro 22939
mp 13683 3202 22940
intro 22941
gen 22942
mp 273 22415 22943
intro 22944
dne 22945
intro 22946
gen 22947
gen 22948
gen 22949
gen 22950
mp 635 22930 22951
intro 22952
s 9383
* 22954 1
* 21711 17
s 22956
= 22955 22957
imp 22958 89
all 22959
imp 22960 89
imp 2263 22961
all 22962
imp 22963 89
all 22964
imp 204 450
imp 326 22966
all 22967
* 6 590
s 22969
* 22970 1
* 20409 17
s 22972
= 22971 22973
imp 22974 89
all 22975
imp 22976 89
imp 501 22977
all 22978
imp 22979 89
all 22980
imp 22981 89
imp 22968 22982
imp 441 22983
spec 520 17 3202
spec 22984 5 22985
mp 571 22986 3202
mp 578 22987 3202
+ 21716 112
= 5 22989
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
imp 22278 22994
imp 22995 89
imp 774 21387
imp 758 22997
all 22998
all 22999
imp 23000 89
imp 22996 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
s 22417
* 505 446
+ 23008 17
* 23007 23009
+ 446 23010
= 23011 540
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
imp 538 23016
imp 23017 89
* 21742 112
s 23019
* 21741 597
+ 23021 127
* 23020 23022
+ 597 23023
= 23024 599
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
imp 596 23029
imp 23030 89
imp 606 23031
imp 589 23032
all 23033
all 23034
imp 23035 89
imp 23018 23036
imp 23037 89
s 399
* 263 127
+ 23040 5
* 23039 23041
+ 127 23042
spec 23004 23043 3202
= 25 505
imp 23045 89
all 23046
imp 23047 89
imp 121 20627
spec 175 5 3202
spec 23049 263 23050
= 128 505
imp 23052 89
all 23053
imp 23054 89
imp 3462 121
imp 2468 23056
imp 108 710
imp 3334 23058
all 23059
spec 125 5 3202
spec 23060 112 23061
spec 23057 263 23062
mp 2531 23063 3202
+ 8732 1
= 23065 505
imp 23066 89
all 23067
imp 23068 89
= 128 8732
imp 23070 89
all 23071
imp 23072 89
* 51 446
= 2155 23074
imp 23075 89
all 23076
imp 23077 89
+ 23074 1
= 23079 5
imp 23080 89
all 23081
imp 23082 89
imp 23083 3462
imp 23078 23084
spec 7016 3235 7017
spec 23085 263 23086
= 112 3235
imp 5674 3462
spec 110 112 3202
spec 23089 3235 23090
= 1 8732
refl 3235
law 23093
subst 23092 3235 112 8737 23094
mp 23088 23091 23095
mp 23073 23087 23096
= 23079 643
imp 23098 89
all 23099
imp 23100 89
imp 3462 23101
imp 9274 23102
+ 3233 1
= 23104 952
imp 23105 89
all 23106
imp 23107 89
imp 108 23108
imp 7989 23109
all 23110
= 23104 148
imp 23112 89
all 23113
imp 23114 89
imp 108 23115
imp 571 23116
all 23117
all 23118
spec 157 51 3202
spec 23119 168 23120
spec 23111 112 23121
spec 23103 112 23122
mp 9270 23123 19418
spec 92 112 3202
mp 8443 23124 23125
mp 23069 23097 23126
mp 23055 23064 23127
mp 23048 23051 23128
mp 538 3202 23129
* 1 23041
+ 23131 127
* 23132 264
+ 23133 5
= 23043 23134
spec 23013 23132 3202
s 548
* 23137 23009
+ 446 23138
* 1 23009
+ 23140 446
* 23141 506
+ 23142 17
= 23139 23143
s 22279
* 21710 590
+ 23146 5
* 23145 23147
+ 590 23148
* 1 23147
+ 23150 590
* 23151 21711
+ 23152 5
= 23149 23153
all 23154
s 22302
* 21741 17
+ 23157 5
* 23156 23158
+ 17 23159
* 1 23158
+ 23161 17
* 23162 21742
+ 23163 5
= 23160 23164
all 23165
all 23166
spec 533 263 3202
spec 23167 127 23168
spec 23155 5 23169
spec 23144 1 23170
mp 23135 23136 23171
intro 23172
mp 23015 23130 23173
intro 23174
mp 23018 3202 23175
= 22357 23023
imp 23177 89
all 23178
imp 23179 89
* 20953 1
= 23181 5
imp 23182 89
all 23183
imp 23184 89
= 4128 20990
imp 23186 89
all 23187
imp 23188 89
imp 23189 89
imp 20989 23190
imp 23191 89
imp 23185 23192
imp 20997 23193
+ 23146 112
* 22957 23195
= 169 20999
imp 23197 89
all 23198
imp 23199 89
+ 21004 17
= 798 23201
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
imp 23200 23206
imp 23207 89
* 20999 1
= 23209 5
imp 23210 89
all 23211
imp 23212 89
+ 798 5
= 23214 23201
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
imp 23200 23219
imp 23220 89
imp 23213 23221
imp 23208 23222
all 23223
= 169 21499
imp 23225 89
all 23226
imp 23227 89
+ 21504 17
= 1036 23229
imp 23230 89
all 23231
imp 23232 89
imp 23233 89
imp 23228 23234
imp 23235 89
* 21499 1
= 23237 5
imp 23238 89
all 23239
imp 23240 89
+ 1036 5
= 23242 23229
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
imp 23228 23247
imp 23248 89
imp 23241 23249
imp 23236 23250
all 23251
all 23252
= 1179 540
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
imp 538 23258
imp 23259 89
+ 1179 5
= 23261 540
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
imp 538 23266
imp 23267 89
imp 552 23268
imp 23260 23269
all 23270
all 23271
all 23272
spec 566 590 3202
spec 23273 446 23274
spec 23253 5 23275
spec 23224 1 23276
spec 23194 23196 23277
mp 606 23278 3202
= 22357 23020
imp 23280 89
all 23281
imp 23282 89
* 848 597
s 23284
* 23285 127
s 23286
= 23181 23287
imp 23288 89
all 23289
imp 23290 89
* 23287 5
= 23181 23292
imp 23293 89
all 23294
imp 23295 89
imp 23291 23296
= 23209 17
imp 23298 89
all 23299
imp 23300 89
= 23209 69
imp 23302 89
all 23303
imp 23304 89
imp 23301 23305
all 23306
spec 346 22954 3202
spec 23307 22957 23308
spec 23297 23195 23309
* 6 597
s 23311
* 23312 1
= 23313 23287
imp 23314 89
all 23315
imp 23316 89
imp 8880 23317
spec 23318 5 3202
mp 589 23319 3202
mp 23283 23310 23320
mp 23180 23279 23321
intro 23322
intro 23323
gen 23324
gen 23325
mp 23035 23176 23326
intro 23327
mp 23038 23044 23328
intro 23329
mp 23006 3202 23330
intro 23331
gen 23332
mp 22965 22988 23333
intro 23334
dne 23335
intro 23336
intro 23337
intro 23338
gen 23339
gen 23340
gen 23341
gen 23342
mp 630 22953 23343
intro 23344
mp 538 3202 3202
intro 23346
intro 23347
mp 546 3202 23348
intro 23349
dne 23350
mp 538 3202 23351
mp 544 3202 3202
intro 23353
intro 23354
mp 546 3202 23355
intro 23356
dne 23357
= 6074 22989
imp 23359 89
all 23360
imp 23361 89
= 22279 17
imp 23363 89
all 23364
+ 21747 127
= 1639 23366
imp 23367 89
all 23368
imp 23369 89
* 8 21711
+ 23371 112
= 6074 23372
spec 23368 8 3202
* 18 21742
+ 23375 127
= 3967 23376
* 5 21711
+ 23378 112
subst 18729 590 23379 3202 18837
* 17 21742
+ 23381 127
+ 23382 1
= 23383 23376
* 21742 5
= 1 23385
refl 22279
law 23387
subst 23386 22279 17 3202 23388
subst 2188 17 22279 23389 4430
+ 23382 23385
= 23391 1
* 1 16380
+ 10748 112
+ 16381 23394
+ 5 23395
+ 9489 23396
+ 23393 23397
+ 1 23398
= 1 23376
= 23376 1
+ 16381 10748
+ 5 23402
+ 9489 23403
+ 23393 23404
+ 1 23405
+ 23406 112
+ 16401 10750
+ 17 23408
+ 12785 23409
+ 17550 23410
+ 5 23411
+ 23412 127
= 23413 1
+ 23405 112
+ 1 23415
+ 23411 127
+ 5 23417
= 23418 8
= 23417 1
+ 23404 112
+ 23393 23421
+ 23410 127
+ 17550 23423
+ 17550 1
= 23424 23425
= 23423 1
+ 23403 112
+ 9489 23428
+ 23409 127
+ 12785 23430
+ 12785 1
= 23431 23432
= 23430 1
+ 23402 112
+ 5 23435
+ 23408 127
+ 17 23437
= 23438 25
+ 23408 1
+ 10750 1
+ 16401 23441
= 23440 23442
+ 16532 5
+ 23444 1
+ 16532 8
= 23445 23446
all 23447
spec 23 16381 3202
spec 23448 10748 23449
spec 23443 112 23450
refl 23436
law 23452
subst 23439 23435 23395 23451 23453
+ 23409 1
+ 17 23440
= 23455 23456
spec 10419 23402 10420
spec 23457 112 23458
subst 23434 23436 23396 23454 23459
refl 23429
law 23461
subst 23433 23428 23396 23460 23462
+ 23410 1
+ 12785 23455
= 23464 23465
+ 10694 5
+ 23467 1
+ 10694 8
= 23468 23469
all 23470
spec 23 9489 3202
spec 23471 23403 23472
spec 23466 112 23473
subst 23427 23429 23397 23463 23474
refl 23422
law 23476
subst 23426 23421 23397 23475 23477
+ 23411 1
+ 17550 23464
= 23479 23480
+ 17557 5
+ 23482 1
+ 17557 8
= 23483 23484
all 23485
spec 23 23393 3202
spec 23486 23404 23487
spec 23481 112 23488
subst 23420 23422 23398 23478 23489
refl 23416
law 23491
subst 23419 23415 23398 23490 23492
+ 23412 1
+ 5 23479
= 23494 23495
spec 22 23405 9942
spec 23496 112 23497
subst 23414 23416 23399 23493 23498
= 23376 8509
= 23375 1
+ 16380 446
+ 51 23502
* 13 23503
+ 16372 590
+ 51 23505
* 10404 23506
= 23507 1
+ 23393 9489
+ 1 23509
+ 23510 23403
+ 17550 12785
+ 5 23512
+ 23513 23409
= 23514 1
+ 23509 23403
+ 1 23516
+ 23512 23409
+ 5 23518
= 23519 8
+ 23512 1
+ 17550 23432
= 23521 23522
spec 23486 9489 23487
spec 23523 23403 23524
refl 23517
law 23526
subst 23520 23516 23405 23525 23527
+ 23513 1
+ 5 23521
= 23529 23530
spec 22 23509 9942
spec 23531 23403 23532
subst 23515 23517 23406 23528 23533
* 1 23503
* 5 23503
+ 23535 23536
* 5 23506
* 17 23506
+ 23538 23539
= 23540 1
+ 23510 23536
+ 23513 23539
= 23543 23529
= 23539 1
* 5 23502
+ 10437 23546
* 17 23505
+ 5799 23548
= 23549 1
+ 5 23546
+ 17 23548
= 23552 25
+ 16372 1
* 17 23554
+ 16401 70
= 23555 23556
spec 10452 16380 10453
spec 23557 446 23558
refl 23551
law 23560
subst 23553 23546 23402 23559 23561
+ 1 23548
= 23549 23563
refl 23547
law 23565
subst 23564 10437 5 10442 23566
subst 23550 23551 23403 23562 23567
spec 10448 23502 10454
subst 23545 23547 23403 23568 23569
refl 23542
law 23571
subst 23544 23536 23403 23570 23572
+ 1 23539
= 23540 23574
= 23538 1
* 1 23502
+ 52 23577
* 5 23505
+ 10437 23579
= 23580 1
+ 1 23577
+ 5 23579
= 23583 8
* 5 23554
+ 17550 59
= 23585 23586
spec 74 1 3202
spec 73 16380 23588
spec 23587 446 23589
refl 23582
law 23591
subst 23584 23577 23509 23590 23592
+ 1 23579
= 23580 23594
refl 23578
law 23596
subst 23595 52 1 14999 23597
subst 23581 23582 23510 23593 23598
* 5 313
+ 10437 59
= 23600 23601
spec 73 51 23588
spec 23602 23502 23603
subst 23576 23578 23510 23599 23604
refl 23537
law 23606
subst 23575 23535 23510 23605 23607
subst 23541 23542 23511 23573 23608
* 10404 1
+ 59 70
= 23610 23611
spec 79 5 9902
spec 23612 23503 23613
subst 23508 23537 23511 23609 23614
subst 23508 23511 23406 23534 23615
* 13 21711
* 10404 21742
= 23618 23610
= 21742 1
+ 23502 51
+ 23505 51
= 23622 1
+ 16380 7159
+ 16372 313
+ 51 23554
= 23625 23626
+ 16403 8
+ 16403 1
+ 5 23629
= 23628 23630
all 23631
spec 34 16380 3202
spec 23632 51 23633
spec 23627 446 23634
+ 16380 7162
+ 16372 7164
= 23637 23554
refl 23636
law 23639
subst 23638 7162 7159 7167 23640
+ 23505 1
+ 16372 1030
= 23642 23643
+ 16403 5
+ 23645 1
= 23646 23628
all 23647
spec 23 16380 3202
spec 23648 446 23649
spec 23644 51 23650
subst 23623 23636 23624 23641 23651
subst 23623 23624 23503 23635 23652
s 23502
= 1 23622
+ 23502 0
s 23656
+ 23505 0
s 23658
= 23659 193
add0 23502
law 23661
refl 23657
law 23663
subst 23660 23656 23502 23662 23664
addS 23502 0
law 23666
subst 23623 23657 23654 23665 23667
refl 23621
law 23669
subst 23655 23621 23654 23668 23670
= 21742 193
= 21741 1
* 8551 446
* 7159 590
= 23675 1
+ 446 16380
spec 5254 16380 5255
+ 23074 16380
+ 12898 16372
+ 1 16372
= 23680 23681
spec 56 446 3202
refl 23679
law 23684
subst 23682 23074 446 23683 23685
= 17505 17507
spec 3258 127 3259
spec 23687 446 23688
subst 23676 23679 23677 23686 23689
subst 23676 23677 23502 23678 23690
= 21741 10724
refl 21710
law 23693
subst 23692 636 8551 8579 23694
subst 23673 23674 23502 23691 23695
refl 21711
law 23697
subst 23672 21710 23502 23696 23698
subst 23620 23654 23621 23671 23699
subst 23620 23621 23503 23653 23700
refl 23617
law 23702
subst 23619 21711 23503 23701 23703
= 23375 21747
spec 5831 1 5832
refl 23371
law 23707
subst 23705 8 13 23706 23708
subst 23501 23617 23504 23704 23709
subst 23501 23504 23406 23616 23710
refl 23372
law 23712
subst 23500 23371 23406 23711 23713
subst 23401 23407 23399 23499 23714
subst 23400 23372 23399 23715 23713
+ 23396 23510
+ 10750 127
+ 16401 23718
+ 17 23719
+ 23720 23513
= 23721 1
+ 9489 23395
+ 23393 23723
+ 1 23724
+ 5 23725
+ 12785 23719
+ 17550 23727
+ 5 23728
+ 17 23729
= 23730 1
+ 5 23724
+ 1 23732
+ 17 23728
+ 5 23734
= 23735 8
= 23734 1
+ 5 23723
+ 23393 23738
+ 17 23727
+ 17550 23740
= 23741 23425
+ 17 23432
+ 12785 25
= 23743 23744
+ 5 113
= 10417 23746
all 23747
spec 34 5 3202
spec 23748 9489 23749
spec 23745 23395 23750
refl 23739
law 23752
subst 23742 23738 23397 23751 23753
+ 17 23425
+ 17550 25
= 23755 23756
spec 23748 23393 23749
spec 23757 23723 23758
subst 23737 23739 23398 23754 23759
refl 23733
law 23761
subst 23736 23732 23398 23760 23762
spec 23748 1 23749
spec 32 23724 23764
subst 23731 23733 23399 23763 23765
+ 23395 23510
+ 5 23767
+ 23719 23513
+ 17 23769
= 23770 25
= 23769 1
+ 9489 23394
+ 23393 23773
+ 1 23774
+ 16381 23775
+ 12785 23718
+ 17550 23777
+ 5 23778
+ 16401 23779
= 23780 1
+ 16381 23774
+ 1 23782
+ 16401 23778
+ 5 23784
= 23785 8
= 23784 1
+ 16381 23773
+ 23393 23788
+ 16401 23777
+ 17550 23790
= 23791 23425
+ 16401 23432
+ 16401 1
+ 12785 23794
= 23793 23795
+ 16532 1
+ 5 23797
= 23446 23798
all 23799
spec 34 16381 3202
spec 23800 9489 23801
spec 23796 23394 23802
refl 23789
law 23804
subst 23792 23788 23723 23803 23805
+ 16401 23425
+ 17550 23794
= 23807 23808
spec 23800 23393 23801
spec 23809 23773 23810
subst 23787 23789 23724 23806 23811
refl 23783
law 23813
subst 23786 23782 23724 23812 23814
+ 16401 8
+ 5 23794
= 23816 23817
spec 23800 1 23801
spec 23818 23774 23819
subst 23781 23783 23725 23815 23820
+ 23394 23510
+ 16381 23822
+ 23718 23513
+ 16401 23824
= 23825 23794
= 23824 1
+ 9489 112
+ 23393 23828
+ 1 23829
+ 10748 23830
+ 12785 127
+ 17550 23832
+ 5 23833
+ 10750 23834
= 23835 1
+ 10748 23829
+ 1 23837
+ 10750 23833
+ 5 23839
= 23840 8
= 23839 1
+ 10748 23828
+ 23393 23843
+ 10750 23832
+ 17550 23845
= 23846 23425
+ 10750 23432
+ 12785 23441
= 23848 23849
+ 12570 8
+ 5 15858
= 23851 23852
all 23853
spec 34 10748 3202
spec 23854 9489 23855
spec 23850 112 23856
refl 23844
law 23858
subst 23847 23843 23773 23857 23859
+ 10750 23425
+ 17550 23441
= 23861 23862
spec 23854 23393 23855
spec 23863 23828 23864
subst 23842 23844 23774 23860 23865
refl 23838
law 23867
subst 23841 23837 23774 23866 23868
+ 10750 8
+ 5 23441
= 23870 23871
spec 23854 1 23855
spec 23872 23829 23873
subst 23836 23838 23775 23869 23874
+ 112 23510
+ 10748 23876
+ 127 23513
+ 10750 23878
= 23879 23441
= 23878 1
+ 112 23509
+ 1 23882
+ 127 23512
+ 5 23884
= 23885 8
= 23884 1
+ 112 9489
+ 23393 23888
+ 127 12785
+ 17550 23890
= 23891 23425
spec 9837 9489 9838
refl 23889
law 23894
subst 23892 23888 23828 23893 23895
+ 127 23425
+ 17550 128
= 23897 23898
+ 446 8
+ 5 2155
= 23900 23901
all 23902
spec 34 112 3202
spec 23903 23393 23904
spec 23899 9489 23905
subst 23887 23889 23829 23896 23906
refl 23883
law 23908
subst 23886 23882 23829 23907 23909
spec 23903 1 23904
spec 3944 23509 23911
subst 23881 23883 23830 23910 23912
refl 23877
law 23914
subst 23880 23876 23830 23913 23915
+ 23718 1
+ 10750 128
= 23917 23918
+ 12570 5
+ 23920 1
= 23921 23851
all 23922
spec 23 10748 3202
spec 23923 112 23924
spec 23919 23510 23925
subst 23827 23877 23831 23916 23926
subst 23827 23831 23775 23875 23927
refl 23823
law 23929
subst 23826 23822 23775 23928 23930
+ 23719 1
+ 16401 23917
= 23932 23933
spec 23448 23394 23449
spec 23934 23510 23935
subst 23772 23823 23776 23931 23936
subst 23772 23776 23725 23821 23937
refl 23768
law 23939
subst 23771 23767 23725 23938 23940
+ 23720 1
+ 17 23932
= 23942 23943
spec 10419 23395 10420
spec 23944 23510 23945
subst 23722 23768 23726 23941 23946
subst 23722 23726 23399 23766 23947
+ 23396 22279
+ 23720 23385
= 23950 23942
= 23385 1
* 23503 1
* 23506 5
= 23954 1
* 23502 1
+ 55 23956
* 23505 5
+ 244 23958
= 23959 1
+ 1 23956
+ 5 23958
= 23962 8
= 23958 1
* 16380 1
+ 23965 8894
* 16372 5
+ 23967 9095
= 23968 1
+ 23393 8894
+ 17550 9095
= 23971 23425
refl 23970
law 23973
subst 23972 8894 9489 16909 23974
= 23968 17514
= 23967 1
* 127 9489
* 446 12785
= 23979 1
* 5584 446
* 10748 1
* 5 8894
= 23982 23983
spec 85 127 5581
spec 23984 446 23985
* 5819 446
* 8001 590
= 23988 10724
= 8894 9489
spec 66 127 3202
spec 23990 1 23991
refl 23987
law 23993
subst 23989 5819 5584 23992 23994
= 1 23988
spec 17238 1 17239
spec 16857 446 23997
subst 23996 23987 23978 23998 23994
subst 23980 23987 23981 23995 23999
subst 23980 23981 23393 23986 24000
* 127 8894
* 446 9095
= 24003 8894
refl 24002
law 24005
subst 24004 8894 9489 16909 24006
spec 17717 1 17718
subst 23977 24002 23978 24007 24008
subst 23977 23978 23393 24001 24009
refl 23966
law 24011
subst 23976 23965 23393 24010 24012
subst 23969 23970 23509 23975 24013
* 23505 1
+ 17715 10709
= 24015 24016
* 23645 1
+ 17741 59
= 24018 24019
all 24020
spec 80 16380 3202
spec 24021 446 24022
spec 24017 1 24023
subst 23964 23966 23509 24014 24024
refl 23961
law 24026
subst 23963 23956 23509 24025 24027
+ 1 23958
= 23959 24029
refl 23957
law 24031
subst 24030 55 1 17516 24032
subst 23960 23961 23510 24028 24033
* 23506 1
+ 55 24015
= 24035 24036
spec 3258 23502 3259
spec 24037 1 24038
subst 23955 23957 23510 24034 24039
= 23385 64
subst 24041 21711 23503 23701 23388
subst 23952 23953 23510 24040 24042
refl 23949
law 24044
subst 23951 22279 23510 24043 24045
+ 1 23385
= 23391 24047
= 23382 1
= 23382 8509
= 23381 1
= 23381 70
refl 23378
law 24053
subst 24052 21711 23503 23701 24054
subst 24051 23536 23403 23570 24055
refl 23379
law 24057
subst 24050 23378 23403 24056 24058
subst 24049 23428 23396 23460 24059
+ 23379 22279
refl 24061
law 24062
subst 24048 23379 23396 24060 24063
subst 23392 23949 23717 24046 24064
subst 23392 23717 23399 23948 24065
subst 23392 23399 23372 23716 24066
subst 23384 22279 17 23390 24067
subst 23377 23379 590 23380 24068
mp 23373 23374 24069
intro 24070
mp 23370 3202 24071
intro 24072
gen 24073
mp 23365 3202 24074
intro 24075
dne 24076
mp 23362 3202 24077
intro 24078
gen 24079
mp 543 23358 24080
intro 24081
dne 24082
mp 557 23352 24083
intro 24084
intro 24085
intro 24086
gen 24087
gen 24088
gen 24089
gen 24090
gen 24091
mp 567 23345 24092
intro 24093
* 741 2231
+ 112 24095
= 24096 1
* 1 5687
* 112 112
* 17 24099
* 1 24100
+ 5 9814
+ 24101 24102
+ 24098 24103
+ 5574 24104
+ 64 24105
* 5 2231
+ 24107 112
* 24108 636
+ 24109 17
= 1 24110
= 24110 1
+ 24101 9814
+ 24098 24113
+ 5574 24114
+ 64 24115
+ 24116 5
* 5 9827
* 127 127
* 112 24119
* 5 24120
+ 112 9827
+ 24121 24122
+ 24118 24123
+ 16410 24124
+ 5265 24125
+ 24126 17
= 24127 1
+ 24115 5
+ 64 24129
+ 24125 17
+ 5265 24131
= 24132 5686
= 24131 1
+ 24114 5
+ 5574 24135
+ 24124 17
+ 16410 24137
= 24138 16439
= 24137 1
+ 24113 5
+ 24098 24141
+ 24123 17
+ 24118 24143
+ 24118 1
= 24144 24145
= 24143 1
+ 9814 5
+ 24101 24148
+ 24122 17
+ 24121 24150
+ 24121 1
= 24151 24152
= 24150 1
+ 5 5687
+ 17 24155
+ 112 25
+ 17 113
= 24157 24158
spec 3945 5 3946
spec 24159 5687 24160
+ 17 17078
+ 9827 17
+ 112 24163
= 24164 113
+ 9827 1
= 24166 9829
spec 15 5687 3202
spec 24167 5 24168
refl 24162
law 24170
subst 24165 17078 24155 24169 24171
+ 24122 1
+ 112 24166
= 24173 24174
spec 7176 5687 7177
spec 24175 5 24176
subst 24154 24162 24156 24172 24177
subst 24154 24156 24102 24161 24178
refl 24149
law 24180
subst 24153 24148 24102 24179 24181
+ 24123 1
+ 24121 24173
= 24183 24184
* 446 446
* 127 24186
* 17 24187
+ 24188 5
+ 24189 1
+ 24188 8
= 24190 24191
all 24192
spec 23 24101 3202
spec 24193 9814 24194
spec 24185 5 24195
subst 24147 24149 24103 24182 24196
refl 24142
law 24198
subst 24146 24141 24103 24197 24199
+ 24124 1
+ 24118 24183
= 24201 24202
* 17 16380
+ 24204 5
+ 24205 1
+ 24204 8
= 24206 24207
all 24208
spec 23 24098 3202
spec 24209 24113 24210
spec 24203 5 24211
subst 24140 24142 24104 24200 24212
refl 24136
law 24214
subst 24139 24135 24104 24213 24215
+ 24125 1
+ 16410 24201
= 24217 24218
spec 16812 24114 16813
spec 24219 5 24220
subst 24134 24136 24105 24216 24221
refl 24130
law 24223
subst 24133 24129 24105 24222 24224
+ 24126 1
+ 5265 24217
= 24226 24227
spec 17968 24115 17969
spec 24228 5 24229
subst 24128 24130 24106 24225 24230
= 24110 42
= 24109 1
+ 24098 17
+ 64 24234
* 24235 3931
+ 24118 112
+ 5265 24237
* 24238 8551
= 24239 1
+ 64 5574
+ 24241 24114
+ 5265 16410
+ 24243 1
+ 5265 16439
= 24244 24245
spec 17968 5574 17969
spec 24246 24114 24247
* 64 3931
* 24234 3931
+ 24249 24250
* 5265 8551
* 24237 8551
+ 24252 24253
= 24254 1
+ 24241 24250
+ 24243 24253
= 24257 24244
= 24253 1
+ 24098 24101
+ 24260 9814
+ 24118 24121
+ 24262 1
+ 24118 24152
= 24263 24264
spec 24209 24101 24210
spec 24265 9814 24266
* 24098 3931
+ 24268 9823
* 24118 8551
+ 24270 9824
= 24271 1
+ 24260 9823
+ 24262 9824
= 24274 24263
refl 24273
law 24276
subst 24275 9823 9814 9835 24277
= 24271 10434
= 24270 1
* 24098 51
* 24098 112
+ 24281 24282
* 24118 51
* 24118 127
+ 24284 24285
= 24286 1
+ 24098 24282
+ 24118 24285
= 24289 24145
= 24285 1
* 5687 112
* 1 24292
* 9827 127
* 5 24294
= 24295 59
* 112 5819
= 11016 24297
spec 10715 112 10716
spec 24298 112 24299
refl 24293
law 24301
subst 24296 24292 24100 24300 24302
* 24118 1
* 5 11016
= 24304 24305
spec 85 5687 5581
spec 24306 112 24307
subst 24291 24293 24101 24303 24308
refl 24288
law 24310
subst 24290 24282 24101 24309 24311
+ 1 24285
= 24286 24313
spec 53 24098 3202
refl 24283
law 24316
subst 24314 24281 24098 24315 24317
subst 24287 24288 24260 24312 24318
* 24118 313
+ 24284 24304
= 24320 24321
* 24204 8
* 24204 5
* 24204 1
+ 24324 24325
= 24323 24326
all 24327
spec 74 24098 3202
spec 24328 51 24329
spec 24322 112 24330
subst 24280 24283 24260 24319 24331
refl 24269
law 24333
subst 24279 24268 24260 24332 24334
subst 24272 24273 24261 24278 24335
* 24237 1
+ 24304 335
= 24337 24338
* 24205 1
+ 24325 59
= 24340 24341
all 24342
spec 80 24098 3202
spec 24343 17 24344
spec 24339 3931 24345
subst 24259 24269 24261 24336 24346
subst 24259 24261 24114 24267 24347
refl 24256
law 24349
subst 24258 24250 24114 24348 24350
+ 1 24253
= 24254 24352
= 24252 1
* 64 51
+ 24355 4646
* 5265 51
+ 24357 5266
= 24358 1
+ 64 4646
+ 5265 5266
= 24361 5686
refl 24360
law 24363
subst 24362 4646 5574 5583 24364
+ 1 5266
= 24358 24366
spec 53 64 3202
refl 24356
law 24369
subst 24367 24355 64 24368 24370
subst 24359 24360 24241 24365 24371
* 5265 313
+ 24357 5578
= 24373 24374
spec 17931 51 17932
spec 24375 112 24376
subst 24354 24356 24241 24372 24377
refl 24251
law 24379
subst 24353 24249 24241 24378 24380
subst 24255 24256 24242 24351 24381
* 24238 1
+ 5578 24337
= 24383 24384
spec 17082 24234 17083
spec 24385 3931 24386
subst 24240 24251 24242 24382 24387
subst 24240 24242 24116 24248 24388
* 24235 380
* 24238 636
= 24391 24383
refl 24390
law 24393
subst 24392 380 3931 9852 24394
= 24109 10095
= 24108 1
+ 64 24098
+ 24398 17
+ 5265 24118
+ 24400 1
+ 5265 24145
= 24401 24402
spec 17968 24098 17969
spec 24403 17 24404
= 24108 3967
= 24107 1
* 1 24155
* 5 25
+ 5265 59
= 24409 24410
spec 73 5 23588
spec 24411 5687 24412
= 24107 59
= 2231 1
= 2231 42
refl 523
law 24417
subst 24416 430 5687 9895 24418
subst 24415 17078 24155 24169 24419
refl 526
law 24421
subst 24414 523 24155 24420 24422
subst 24407 24408 24398 24413 24423
refl 527
law 24425
subst 24406 526 24398 24424 24426
subst 24397 24399 24235 24405 24427
refl 528
law 24429
subst 24396 527 24235 24428 24430
subst 24233 24390 24236 24395 24431
subst 24233 24236 24116 24389 24432
refl 529
law 24434
subst 24232 528 24116 24433 24435
subst 24112 24117 24106 24231 24436
subst 24111 529 24106 24437 24435
+ 24101 24155
+ 24098 24439
+ 5574 24440
+ 64 24441
+ 17 24442
+ 17 9827
+ 24121 24444
+ 24118 24445
+ 16410 24446
+ 5265 24447
+ 112 24448
= 24449 1
+ 17 24441
+ 64 24451
+ 112 24447
+ 5265 24453
= 24454 5686
= 24453 1
+ 17 24440
+ 5574 24457
+ 112 24446
+ 16410 24459
= 24460 16439
= 24459 1
+ 17 24439
+ 24098 24463
+ 112 24445
+ 24118 24465
= 24466 24145
= 24465 1
+ 24101 24156
+ 112 24444
+ 24121 24470
= 24471 24152
refl 24469
law 24473
subst 24472 24156 24102 24161 24474
+ 112 24152
+ 24121 113
= 24476 24477
spec 3945 24101 3946
spec 24478 24155 24479
subst 24468 24469 24103 24475 24480
refl 24464
law 24482
subst 24467 24463 24103 24481 24483
+ 112 24145
+ 24118 113
= 24485 24486
spec 3945 24098 3946
spec 24487 24439 24488
subst 24462 24464 24104 24484 24489
refl 24458
law 24491
subst 24461 24457 24104 24490 24492
+ 112 16439
+ 16410 113
= 24494 24495
spec 3945 5574 3946
spec 24496 24440 24497
subst 24456 24458 24105 24493 24498
refl 24452
law 24500
subst 24455 24451 24105 24499 24501
+ 112 5686
+ 5265 113
= 24503 24504
spec 3945 64 3946
spec 24505 24441 24506
subst 24450 24452 24106 24502 24507
= 24096 113
= 24095 1
+ 1 3263
+ 51 24511
* 24512 24155
+ 5 16378
+ 51 24514
* 24515 24444
= 24516 1
+ 5574 24260
+ 64 24518
+ 24155 24519
+ 16410 24262
+ 5265 24521
+ 24444 24522
= 24523 1
+ 24101 5687
+ 24098 24525
+ 5574 24526
+ 64 24527
+ 5 24528
+ 24121 9827
+ 24118 24530
+ 16410 24531
+ 5265 24532
+ 17 24533
= 24534 1
+ 5 24527
+ 64 24536
+ 17 24532
+ 5265 24538
= 24539 5686
= 24538 1
+ 5 24526
+ 5574 24542
+ 17 24531
+ 16410 24544
= 24545 16439
= 24544 1
+ 5 24525
+ 24098 24548
+ 17 24530
+ 24118 24550
= 24551 24145
+ 17 24152
+ 24121 25
= 24553 24554
spec 23748 24101 23749
spec 24555 5687 24556
refl 24549
law 24558
subst 24552 24548 24439 24557 24559
+ 17 24145
+ 24118 25
= 24561 24562
spec 23748 24098 23749
spec 24563 24525 24564
subst 24547 24549 24440 24560 24565
refl 24543
law 24567
subst 24546 24542 24440 24566 24568
+ 17 16439
+ 16410 25
= 24570 24571
spec 23748 5574 23749
spec 24572 24526 24573
subst 24541 24543 24441 24569 24574
refl 24537
law 24576
subst 24540 24536 24441 24575 24577
+ 17 5686
+ 5265 25
= 24579 24580
spec 23748 64 23749
spec 24581 24527 24582
subst 24535 24537 24442 24578 24583
+ 5687 24519
+ 5 24585
+ 9827 24522
+ 17 24587
= 24588 25
= 24587 1
+ 5687 24518
+ 64 24591
+ 9827 24521
+ 5265 24593
= 24594 5686
= 24593 1
+ 5687 24260
+ 5574 24597
+ 9827 24262
+ 16410 24599
= 24600 16439
= 24599 1
+ 5687 24101
+ 24098 24603
+ 9827 24121
+ 24118 24605
= 24606 24145
spec 24167 24101 24168
refl 24604
law 24609
subst 24607 24603 24525 24608 24610
+ 9827 24145
+ 24118 24166
= 24612 24613
+ 16380 8
+ 16380 1
+ 5 24616
= 24615 24617
all 24618
spec 34 5687 3202
spec 24619 24098 24620
spec 24614 24101 24621
subst 24602 24604 24526 24611 24622
refl 24598
law 24624
subst 24601 24597 24526 24623 24625
+ 9827 16439
+ 16410 24166
= 24627 24628
spec 24619 5574 24620
spec 24629 24260 24630
subst 24596 24598 24527 24626 24631
refl 24592
law 24633
subst 24595 24591 24527 24632 24634
+ 9827 5686
+ 5265 24166
= 24636 24637
spec 24619 64 24620
spec 24638 24518 24639
subst 24590 24592 24528 24635 24640
refl 24586
law 24642
subst 24589 24585 24528 24641 24643
+ 24444 1
+ 17 24166
= 24645 24646
spec 10419 5687 10420
spec 24647 24519 24648
subst 24524 24586 24529 24644 24649
subst 24524 24529 24442 24584 24650
* 51 24155
* 24511 24155
+ 24652 24653
* 51 24444
* 24514 24444
+ 24655 24656
= 24657 1
+ 24155 24653
+ 24444 24656
= 24660 24645
= 24656 1
+ 5574 24101
+ 24398 24663
+ 16410 24121
+ 24400 24665
= 24666 1
+ 24098 24663
+ 64 24668
+ 24118 24665
+ 5265 24670
= 24671 5686
+ 24118 16439
+ 16410 24145
= 24673 24674
+ 24204 1
+ 5 24676
= 24207 24677
all 24678
spec 34 24098 3202
spec 24679 5574 24680
spec 24675 24101 24681
refl 24669
law 24683
subst 24672 24668 24518 24682 24684
spec 24403 24663 24404
subst 24667 24669 24519 24685 24686
* 3263 24155
+ 24408 24688
* 5 24444
* 16378 24444
+ 24690 24691
= 24692 1
+ 24398 24688
+ 24400 24691
= 24695 24401
= 24691 1
* 3263 5
* 3263 5687
+ 24698 24699
* 16378 17
* 16378 9827
+ 24701 24702
= 24703 1
+ 5574 24699
+ 16410 24702
= 24706 16439
= 24702 1
* 112 5687
* 1 24709
* 127 9827
* 5 24711
= 24712 59
= 24711 1
* 430 112
* 2230 127
= 24716 5584
refl 24715
law 24718
subst 24717 430 5687 9895 24719
= 1 24716
* 2230 1
* 127 335
= 24722 24723
spec 16858 17 16859
spec 24724 112 24725
subst 24721 24715 24709 24726 24719
subst 24714 24715 24292 24720 24727
subst 24714 24292 24100 24300 24728
refl 24710
law 24730
subst 24713 24709 24100 24729 24731
* 16378 1
* 5 5819
= 24733 24734
spec 85 112 5581
spec 24735 5687 24736
subst 24708 24710 24101 24732 24737
refl 24705
law 24739
subst 24707 24699 24101 24738 24740
+ 1 24702
= 24703 24742
= 24701 1
* 1 148
* 5 146
= 24746 59
refl 24745
law 24748
subst 24747 148 5573 13169 24749
spec 24735 5 24736
subst 24744 24745 5574 24750 24751
refl 24700
law 24753
subst 24743 24698 5574 24752 24754
subst 24704 24705 24663 24741 24755
* 16378 25
+ 24701 24733
= 24757 24758
* 10665 8
* 10665 5
* 10665 1
+ 24761 24762
= 24760 24763
all 24764
spec 74 3263 3202
spec 24765 5 24766
spec 24759 5687 24767
subst 24697 24700 24663 24756 24768
refl 24694
law 24770
subst 24696 24688 24663 24769 24771
+ 1 24691
= 24692 24773
refl 24689
law 24775
subst 24774 24408 24398 24413 24776
subst 24693 24694 24664 24772 24777
* 24514 1
+ 59 24733
= 24779 24780
spec 79 3263 9902
spec 24781 24155 24782
subst 24662 24689 24664 24778 24783
subst 24662 24664 24519 24687 24784
refl 24659
law 24786
subst 24661 24653 24519 24785 24787
+ 1 24656
= 24657 24789
= 24655 1
* 51 5687
+ 244 24792
* 51 9827
+ 3233 24794
= 24795 1
+ 5 24792
+ 17 24794
= 24798 25
spec 56 5687 3202
refl 24797
law 24801
subst 24799 24792 5687 24800 24802
+ 1 24794
= 24795 24804
refl 24793
law 24806
subst 24805 244 5 13318 24807
subst 24796 24797 24155 24803 24808
* 51 25
+ 3233 55
= 24810 24811
spec 4036 5 4037
spec 24812 5687 24813
subst 24791 24793 24155 24809 24814
refl 24654
law 24816
subst 24790 24652 24155 24815 24817
subst 24658 24659 24520 24788 24818
* 24515 1
+ 55 24779
= 24820 24821
spec 3258 24511 3259
spec 24822 24155 24823
subst 24517 24654 24520 24819 24824
subst 24517 24520 24442 24651 24825
* 24512 523
* 24515 2231
= 24828 24820
refl 24827
law 24830
subst 24829 523 24155 24420 24831
* 1 2231
= 24095 24833
= 741 1
+ 24511 51
+ 24514 51
= 24837 1
+ 51 3263
+ 1 24839
spec 9930 3263 9932
+ 3263 51
+ 1 24842
+ 16378 51
+ 5 24844
= 24845 8
+ 16378 1
+ 1 16378
= 24847 24848
spec 15 3263 3202
spec 24849 51 24850
refl 24843
law 24852
subst 24846 24842 24839 24851 24853
+ 24514 1
+ 5 24847
= 24855 24856
spec 22 3263 9942
spec 24857 51 24858
subst 24838 24843 24840 24854 24859
subst 24838 24840 24512 24841 24860
s 24511
= 1 24837
+ 24511 0
s 24864
+ 24514 0
s 24866
= 24867 193
add0 24511
law 24869
refl 24865
law 24871
subst 24868 24864 24511 24870 24872
addS 24511 0
law 24874
subst 24838 24865 24862 24873 24875
refl 24836
law 24877
subst 24863 24836 24862 24876 24878
= 741 193
= 643 1
* 3931 1
* 8551 5
= 24883 1
+ 55 335
+ 244 2240
= 24886 1
+ 1 335
+ 5 2240
= 24889 8
spec 9893 1 9894
refl 24888
law 24892
subst 24890 335 3263 24891 24893
+ 1 2240
= 24886 24895
refl 24885
law 24897
subst 24896 55 1 17516 24898
subst 24887 24888 24511 24894 24899
spec 13325 1 13326
subst 24884 24885 24511 24900 24901
= 643 64
refl 385
law 24904
subst 24903 380 3931 9852 24905
subst 24881 24882 24511 24902 24906
refl 522
law 24908
subst 24880 385 24511 24907 24909
subst 24835 24862 24836 24879 24910
subst 24835 24836 24512 24861 24911
refl 524
law 24913
subst 24834 522 24512 24912 24914
subst 24510 24827 24513 24832 24915
subst 24510 24513 24442 24826 24916
refl 525
law 24918
subst 24509 524 24442 24917 24919
subst 24097 24443 24106 24508 24920
subst 24097 24106 529 24438 24921
gen 24922
gen 24923
gen 24924
gen 24925
mp 534 24094 24926
intro 24927
imp 501 22961
all 24929
imp 24930 89
all 24931
imp 24932 89
imp 204 24933
all 24934
spec 24934 1 3202
spec 92 1 3202
mp 92 24936 24937
intro 24938
imp 384 22961
all 24940
imp 24941 89
all 24942
imp 24943 89
imp 234 24944
imp 24934 24945
all 24946
imp 1544 512
all 24948
imp 24949 89
all 24950
imp 24951 89
imp 97 24952
ind 24934
s 9328
* 24955 1
* 264 0
s 24957
= 24956 24958
imp 24959 89
all 24960
imp 24961 89
imp 1544 24962
all 24963
spec 24950 0 3202
spec 181 1 3202
imp 97 186
imp 262 24967
all 18512
spec 125 193 3202
spec 24969 0 24970
spec 24968 1 24971
mp 1544 24972 3202
mp 97 24973 4432
mp 180 24966 24974
intro 24975
dne 24976
intro 24977
gen 24978
mp 24964 24965 24979
intro 24980
intro 24981
mp 24953 24954 24982
spec 22238 5 22239
mp 102 24984 22241
mp 234 24985 3202
mp 204 3202 24986
* 21742 17
s 24988
= 22971 24989
imp 24990 89
all 24991
imp 24992 89
imp 9688 24993
all 24994
imp 24995 89
all 24996
imp 24997 89
* 462 5
= 24999 23145
imp 25000 89
all 25001
imp 25002 89
imp 25003 89
all 25004
* 592 5
= 25006 23156
imp 25007 89
all 25008
imp 25009 89
imp 25010 89
all 25011
imp 25012 89
imp 2263 25013
imp 8443 25014
imp 21740 25015
imp 8876 25016
imp 6888 21790
imp 326 25018
all 25019
* 760 5
s 23181
= 25021 25022
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 234 25029
imp 13683 25030
imp 25020 25031
imp 21786 25032
all 25033
= 313 597
imp 25035 89
all 25036
imp 25037 89
= 59 765
imp 25039 89
all 25040
imp 25041 89
imp 445 25042
imp 326 25043
all 25044
* 793 5
* 21073 1
s 25047
= 25046 25048
imp 25049 89
all 25050
imp 25051 89
imp 25052 89
all 25053
imp 25054 89
imp 234 25055
imp 457 25056
imp 25045 25057
imp 25038 25058
all 25059
all 25060
spec 478 112 3202
spec 25061 17 25062
spec 25034 17 25063
spec 25017 5 25064
mp 441 25065 3202
mp 453 25066 3202
mp 8439 25067 8476
mp 815 25068 3202
* 23285 17
s 25070
= 23313 25071
imp 25072 89
all 25073
imp 25074 89
imp 9703 25075
all 25076
imp 25077 89
all 25078
imp 25079 89
= 7 848
imp 25081 89
all 25082
imp 25083 89
* 21991 1
* 22022 17
s 25086
= 25085 25087
imp 25088 89
all 25089
imp 25090 89
imp 25084 25091
all 25092
imp 25093 89
all 25094
imp 25095 89
* 127 25071
+ 25097 17
* 23285 25098
s 25099
= 23313 25100
imp 25101 89
all 25102
imp 25103 89
imp 9703 25104
all 25105
* 17 23145
+ 25107 1
spec 25094 25108 3202
* 793 1
= 25110 5
imp 25111 89
all 25112
imp 25113 89
s 23385
* 23020 25115
* 112 25115
+ 25117 5
* 21742 25118
s 25119
= 1 25100
* 23285 1
s 25122
* 127 25123
+ 25124 1
* 23285 25125
s 25126
* 23287 25123
= 25127 25128
* 22022 1
s 25130
* 5 25131
+ 25132 1
* 22022 25133
s 25134
* 22022 5
s 25136
* 25137 25131
= 25135 25138
all 25139
spec 489 21742 3202
spec 25140 112 25141
spec 25129 5 25142
refl 25120
law 25144
subst 25121 25120 25116 25143 25145
imp 8824 89
* 23287 25071
= 23313 25148
imp 25149 89
all 25150
imp 25151 89
* 22022 446
s 25153
= 25110 25154
imp 25155 89
all 25156
imp 25157 89
* 25154 5
= 25110 25159
imp 25160 89
all 25161
imp 25162 89
imp 25158 25163
= 23237 17
imp 25165 89
all 25166
imp 25167 89
= 23237 69
imp 25169 89
all 25170
imp 25171 89
imp 25168 25172
all 25173
* 193 590
s 25175
spec 346 25176 3202
spec 25174 23020 25177
spec 25164 25115 25178
= 25085 25154
imp 25180 89
all 25181
imp 25182 89
imp 8880 25183
spec 25184 1 3202
spec 210 1 3202
spec 209 127 25186
spec 349 1 3202
spec 348 127 25188
mp 9703 25189 3202
mp 3326 25187 25190
mp 25147 25191 3202
mp 2239 25185 25192
mp 23317 25179 25193
mp 25152 3202 25194
intro 25195
* 22022 112
s 25197
* 25154 25198
= 25085 25199
imp 25200 89
all 25201
imp 25202 89
subst 9588 1 127 3202 9590
* 848 765
s 25205
* 25206 1
= 25207 5
imp 25208 89
all 25209
imp 25210 89
* 25115 23020
= 1 25148
* 23287 1
* 1 23287
= 25214 25215
spec 66 23020 3202
spec 25216 25115 25217
refl 25116
law 25219
subst 25213 25116 25212 25218 25220
* 21043 1
= 25222 25071
imp 25223 89
all 25224
imp 25225 89
= 25207 25198
imp 25227 89
all 25228
imp 25229 89
* 25198 5
= 25207 25231
imp 25232 89
all 25233
imp 25234 89
imp 25230 25235
* 1022 798
s 25237
* 25238 1
= 25239 17
imp 25240 89
all 25241
imp 25242 89
= 25239 69
imp 25244 89
all 25245
imp 25246 89
imp 25243 25247
all 25248
spec 346 21014 3202
spec 25249 25115 25250
spec 25236 23020 25251
* 21014 17
= 25253 25115
spec 25224 17 3202
mp 25254 25255 3202
intro 25256
mp 25226 25252 25257
subst 25211 25212 25116 25221 25258
subst 25203 127 1 25204 25259
mp 25152 3202 25260
intro 25261
mp 25147 25196 25262
intro 25263
dne 25264
subst 25114 25116 25120 25146 25265
intro 25266
gen 25267
mp 25106 25109 25268
intro 25269
mp 25096 3202 25270
intro 25271
gen 25272
mp 25002 3202 25273
intro 25274
dne 25275
mp 25080 3202 25276
intro 25277
gen 25278
mp 25005 25069 25279
intro 25280
dne 25281
mp 24998 3202 25282
intro 25283
gen 25284
mp 24932 24987 25285
intro 25286
dne 25287
intro 25288
intro 25289
gen 25290
mp 24947 24983 25291
mp 24935 24939 25292
intro 25293
intro 25294
gen 25295
gen 25296
mp 521 24928 25297
intro 25298
* 17 13126
+ 25300 5
* 112 25301
s 25302
= 25303 1
* 17 17
* 5 25305
* 1 25306
+ 5586 5265
+ 25307 25308
+ 51 25309
s 430
* 25311 13126
= 1 25312
= 25312 1
+ 51 5265
+ 51 5586
* 25315 25316
+ 51 5687
* 25318 13160
= 25319 1
+ 25307 5265
+ 25316 25321
* 5 24100
+ 25323 5687
+ 13160 25324
= 25325 1
+ 5586 25321
+ 51 25327
+ 5573 25324
+ 51 25329
= 25330 313
+ 25323 1
+ 5573 25332
+ 25323 9820
= 25333 25334
+ 10411 8
+ 5 10414
= 25336 25337
all 25338
spec 34 5586 3202
spec 25339 25307 25340
spec 25335 5265 25341
refl 25328
law 25343
subst 25331 25327 25309 25342 25344
+ 13160 1
+ 51 9820
= 25346 25347
spec 3957 5586 3958
spec 25348 25321 25349
subst 25326 25328 25310 25345 25350
* 51 25316
* 5265 25316
+ 25352 25353
* 51 13160
* 5687 13160
+ 25355 25356
= 25357 1
+ 25316 25353
+ 13160 25356
= 25360 25346
= 25356 1
+ 5265 25307
spec 5690 25307 5691
* 5265 5586
+ 24357 25365
* 5687 51
* 5687 5573
+ 25367 25368
= 25369 1
+ 5265 25365
+ 5687 25368
= 25372 5688
= 25368 1
* 1 25305
* 5 25375
* 5 24099
* 17 25377
= 25378 1
* 64 25305
spec 5580 25305 5582
* 59 25305
* 69 24099
* 1 24099
= 25383 25384
refl 25382
law 25386
subst 25385 59 64 5589 25387
= 1 25383
spec 84 25305 17106
subst 25389 25382 25376 25390 25387
subst 25379 25382 25380 25388 25391
subst 25379 25380 25307 25381 25392
* 17 5586
* 5 25394
* 112 5573
* 17 25396
= 25397 70
= 25396 1
* 5586 17
* 5573 1
* 5 335
= 25401 25402
spec 85 17 5581
spec 25403 17 25404
* 70 17
* 148 112
= 25407 3263
refl 25406
law 25409
subst 25408 70 5586 9862 25410
= 1 25407
spec 10715 1 10716
spec 10756 17 25413
subst 25412 25406 25394 25414 25410
subst 25399 25406 25400 25411 25415
subst 25399 25400 25375 25405 25416
refl 25395
law 25418
subst 25398 25394 25375 25417 25419
spec 11004 5586 11005
subst 25374 25395 25376 25420 25421
subst 25374 25376 25307 25393 25422
refl 25371
law 25424
subst 25373 25365 25307 25423 25425
+ 1 25368
= 25369 25427
spec 53 5265 3202
refl 25366
law 25430
subst 25428 24357 5265 25429 25431
subst 25370 25371 25363 25426 25432
* 5687 313
+ 25367 11002
= 25434 25435
* 9827 8
* 9827 5
+ 25438 11016
= 25437 25439
all 25440
spec 74 5265 3202
spec 25441 51 25442
spec 25436 5586 25443
subst 25362 25366 25363 25433 25444
subst 25362 25363 25321 25364 25445
refl 25359
law 25447
subst 25361 25353 25321 25446 25448
+ 1 25356
= 25357 25450
= 25355 1
* 51 5586
+ 4014 25453
* 51 5573
+ 4014 25455
= 25456 1
+ 51 25453
+ 51 25455
= 25459 313
spec 56 5586 3202
refl 25458
law 25462
subst 25460 25453 5586 25461 25463
+ 1 25455
= 25456 25465
refl 25454
law 25467
subst 25466 4014 51 4025 25468
subst 25457 25458 25316 25464 25469
spec 4032 5586 4038
subst 25452 25454 25316 25470 25471
refl 25354
law 25473
subst 25451 25352 25316 25472 25474
subst 25358 25359 25322 25449 25475
* 25318 1
+ 55 11002
= 25477 25478
spec 3258 5265 3259
spec 25479 25316 25480
subst 25320 25354 25322 25476 25481
subst 25320 25322 25310 25351 25482
* 25315 480
* 25318 13126
= 25485 25477
= 13126 1
+ 5586 51
+ 1 5573
= 9820 25489
spec 15 5586 3202
spec 25490 51 25491
s 5586
= 1 13163
= 13163 1
+ 5586 0
s 25496
= 13180 193
add0 5586
law 25499
refl 25497
law 25501
subst 25498 25496 5586 25500 25502
addS 5586 0
law 25504
subst 25495 25497 25493 25503 25505
refl 25488
law 25507
subst 25494 25488 25493 25506 25508
= 13126 193
refl 480
law 25511
subst 25510 70 5586 9862 25512
subst 25487 25493 25488 25509 25513
subst 25487 25488 25316 25492 25514
refl 25484
law 25516
subst 25486 480 25316 25515 25517
* 1 13126
= 25312 25519
= 25311 1
+ 5265 51
spec 5690 51 5691
s 5265
+ 5687 51
= 1 25525
= 25525 1
+ 5265 0
s 25528
+ 5687 0
s 25530
= 25531 193
add0 5265
law 25533
refl 25529
law 25535
subst 25532 25528 5265 25534 25536
addS 5265 0
law 25538
subst 25527 25529 25524 25537 25539
refl 25522
law 25541
subst 25526 25522 25524 25540 25542
= 25311 193
refl 485
law 25545
subst 25544 69 5265 5681 25546
subst 25521 25524 25522 25543 25547
subst 25521 25522 25315 25523 25548
refl 486
law 25550
subst 25520 485 25315 25549 25551
subst 25314 25484 25317 25518 25552
subst 25314 25317 25310 25483 25553
subst 25313 486 25310 25554 25551
+ 25309 51
+ 5573 5687
+ 25323 25557
+ 25558 51
= 25559 1
+ 51 25308
+ 25307 25561
+ 25323 313
+ 51 25332
= 25563 25564
* 17 24120
+ 25566 8
+ 25566 1
+ 5 25568
= 25567 25569
all 25570
spec 34 25307 3202
spec 25571 51 25572
spec 25565 25308 25573
+ 25308 51
+ 25307 25575
+ 25557 51
+ 25323 25577
= 25578 25332
= 25577 1
+ 5586 25315
+ 5573 313
= 25582 25347
spec 25339 51 25340
spec 25583 5265 25584
+ 5586 25522
+ 5573 25525
= 25587 9820
refl 25586
law 25589
subst 25588 25522 25315 25523 25590
+ 25557 1
+ 5573 5688
= 25592 25593
+ 10411 5
+ 25595 1
= 25596 25336
all 25597
spec 23 5586 3202
spec 25598 5265 25599
spec 25594 51 25600
subst 25580 25586 25581 25591 25601
subst 25580 25581 25561 25585 25602
refl 25576
law 25604
subst 25579 25575 25561 25603 25605
+ 25558 1
+ 25323 25592
= 25607 25608
+ 25566 5
+ 25610 1
= 25611 25567
all 25612
spec 23 25307 3202
spec 25613 25308 25614
spec 25609 51 25615
subst 25560 25576 25562 25606 25616
subst 25560 25562 25310 25574 25617
s 25309
= 1 25559
+ 25309 0
s 25621
+ 25558 0
s 25623
= 25624 193
add0 25309
law 25626
refl 25622
law 25628
subst 25625 25621 25309 25627 25629
addS 25309 0
law 25631
subst 25560 25622 25619 25630 25632
refl 25556
law 25634
subst 25620 25556 25619 25633 25635
= 25303 193
= 25302 1
* 1 5265
+ 25639 5
+ 1 25640
* 17 25641
* 5 5687
+ 25643 17
+ 5 25644
* 112 25645
= 25646 1
* 17 25640
+ 70 25648
* 112 25644
+ 148 25650
= 25651 1
+ 5586 25648
+ 5573 25650
= 25654 9820
= 25650 1
* 17 25639
+ 25657 69
* 112 25643
+ 25659 430
= 25660 1
+ 25307 69
+ 25323 430
= 25663 25332
refl 25662
law 25665
subst 25664 69 5265 5681 25666
= 25660 5808
= 25659 1
* 17 5265
* 1 25670
* 5 24709
= 25672 59
= 24709 1
* 5265 17
spec 11004 17 11005
* 69 17
= 24715 3263
refl 25677
law 25679
subst 25678 69 5265 5681 25680
= 1 24715
spec 11054 17 11055
subst 25682 25677 25670 25683 25680
subst 25674 25677 25675 25681 25684
subst 25674 25675 25306 25676 25685
refl 25671
law 25687
subst 25673 25670 25306 25686 25688
* 5586 5265
spec 25403 5265 25404
* 70 5265
* 148 5687
= 25693 24098
refl 25692
law 25695
subst 25694 70 5586 9862 25696
= 1 25693
spec 10756 5265 25413
subst 25698 25692 25657 25699 25696
subst 25669 25692 25690 25697 25700
subst 25669 25690 25671 25691 25701
subst 25669 25671 25307 25689 25702
refl 25658
law 25704
subst 25668 25657 25307 25703 25705
subst 25661 25662 25321 25667 25706
+ 25643 1
* 112 25708
+ 25659 335
= 25709 25710
spec 5822 25639 5823
spec 25711 5 25712
subst 25656 25658 25321 25707 25713
refl 25653
law 25715
subst 25655 25648 25321 25714 25716
+ 1 25650
= 25651 25718
refl 25649
law 25720
subst 25719 70 5586 9862 25721
subst 25652 25653 25327 25717 25722
spec 5822 1 5823
spec 10451 25640 25724
subst 25647 25649 25327 25723 25725
subst 25647 25327 25309 25342 25726
= 25302 335
= 25301 1
+ 25640 1
+ 25644 5
= 25731 1
+ 25639 13
+ 25643 8
+ 5 25708
= 25734 25735
* 17 9827
+ 25737 8
+ 25737 1
+ 5 25739
= 25738 25740
all 25741
spec 34 25639 3202
spec 25742 1 25743
spec 25736 5 25744
+ 25639 8
+ 25643 18
= 25747 25708
refl 25746
law 25749
subst 25748 8 13 23706 25750
+ 25644 1
+ 25643 25
= 25752 25753
+ 25737 5
+ 25755 1
= 25756 25738
all 25757
spec 23 25639 3202
spec 25758 5 25759
spec 25754 1 25760
subst 25732 25746 25733 25751 25761
subst 25732 25733 25641 25745 25762
= 25301 13
= 25300 1
* 5 25316
* 17 13160
= 25767 1
+ 5 25639
spec 5831 25639 5832
* 5 5586
+ 10437 25771
* 17 5573
+ 5799 25773
= 25774 1
+ 5 25771
+ 17 25773
= 25777 25
= 25773 1
* 64 17
spec 5580 17 5582
* 59 17
* 69 112
= 25783 3263
refl 25782
law 25785
subst 25784 59 64 5589 25786
= 1 25783
spec 84 17 17106
subst 25788 25782 25771 25789 25786
subst 25779 25782 25780 25787 25790
subst 25779 25780 25639 25781 25791
refl 25776
law 25793
subst 25778 25771 25639 25792 25794
+ 1 25773
= 25774 25796
refl 25772
law 25798
subst 25797 10437 5 10442 25799
subst 25775 25776 25769 25795 25800
spec 10448 5586 10454
subst 25768 25772 25769 25801 25802
subst 25768 25769 25640 25770 25803
= 25300 70
refl 481
law 25806
subst 25805 480 25316 25515 25807
subst 25765 25766 25640 25804 25808
refl 482
law 25810
subst 25764 481 25640 25809 25811
subst 25729 25730 25641 25763 25812
refl 483
law 25814
subst 25728 482 25641 25813 25815
subst 25638 25642 25309 25727 25816
refl 484
law 25818
subst 25637 483 25309 25817 25819
subst 25304 25619 25556 25636 25820
subst 25304 25556 25310 25618 25821
subst 25304 25310 486 25555 25822
gen 25823
gen 25824
gen 25825
mp 490 25299 25826
intro 25827
* 20409 5
* 21014 1
s 25830
= 25829 25831
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
all 25836
imp 25837 89
= 58 446
imp 25839 89
all 25840
spec 21739 193 3202
spec 317 1 3202
mp 317 25842 25843
imp 710 186
imp 5755 25845
spec 24969 17 24970
spec 25846 112 25847
+ 193 5
= 25849 17
spec 499 5 3202
+ 6 17
= 25852 1
+ 51 13
+ 168 5
= 1 25855
= 25855 1
+ 3929 5
= 25858 1
+ 51 18
= 25860 313
refl 3955
law 25862
subst 25861 8 13 23706 25863
+ 3929 1
+ 51 25
= 25865 25866
spec 3957 5 3958
spec 25867 1 25868
subst 25859 3955 25854 25864 25869
= 25855 13
refl 7
law 25872
subst 25871 6 3254 5850 25873
subst 25857 3954 25854 25870 25874
subst 25856 7 25854 25875 25873
+ 313 5
spec 3957 1 3958
spec 3956 5 25878
= 25852 42
= 6 1
spec 15 1 3202
spec 14 51 25882
= 1 5830
= 5830 1
s 3289
= 5837 193
refl 25886
law 25888
subst 25887 3289 1 13431 25889
addS 1 0
law 25891
subst 25885 25886 193 25890 25892
refl 13167
law 25894
subst 25884 13167 193 25893 25895
subst 25881 13167 313 25883 25896
refl 25849
law 25898
subst 25880 193 313 25897 25899
subst 25853 25877 25854 25879 25900
subst 25853 25854 7 25876 25901
subst 25853 7 17 3202 25902
mp 25850 25851 25903
intro 25904
mp 501 25848 25905
mp 1311 25906 3202
mp 2263 25844 25907
* 21877 5
s 25222
= 25909 25910
imp 25911 89
all 25912
imp 25913 89
imp 25914 89
all 25915
imp 25916 89
* 20409 1
* 20408 20408
* 20408 25919
s 25920
= 25918 25921
imp 25922 89
all 25923
= 313 20408
imp 25925 89
all 25926
imp 25927 89
spec 428 458 3202
spec 19415 446 19416
mp 9270 25930 19418
mp 21786 25931 3202
mp 25928 25929 25932
* 638 765
s 25934
* 25935 5
s 25207
= 25936 25937
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
all 25942
imp 25943 89
* 636 21876
* 9790 25945
+ 25946 5
* 21877 25947
= 25948 25910
imp 25949 89
all 25950
imp 25951 89
* 380 20408
* 2088 25953
+ 25954 1
spec 25942 25955 3202
* 20409 25955
* 21014 25954
s 25958
= 25957 25959
spec 25950 25954 3202
= 25948 1
* 20409 25954
+ 25963 25918
* 21877 25946
+ 25965 25909
= 25966 1
+ 25963 25921
* 21876 21876
* 21876 25969
s 25970
+ 25965 25971
= 25972 1
* 591 25954
s 25974
+ 25963 25975
* 20952 25946
s 25977
+ 25965 25978
= 25979 1
+ 20409 591
* 25981 25954
s 25982
+ 21877 20952
* 25984 25946
s 25985
* 1 25946
s 25987
= 25986 25988
= 1 21043
= 21043 1
+ 380 168
* 25992 590
s 25993
+ 636 380
* 25995 597
s 25996
= 25997 1
+ 20408 591
s 25999
= 1 25984
+ 21877 1
+ 21876 1
s 26003
= 26002 26004
spec 11 20408 3202
spec 26005 591 26006
refl 25981
law 26008
subst 26001 25981 26000 26007 26009
= 25997 193
* 25995 1
+ 646 385
= 26012 26013
+ 638 5
* 26015 1
+ 15103 59
= 26016 26017
all 26018
spec 80 380 3202
spec 26019 168 26020
spec 26014 590 26021
refl 25994
law 26023
subst 26011 25993 25999 26022 26024
subst 25998 26000 25981 26010 26025
s 12614
= 21043 26027
s 1628
= 1 25995
addS 380 17
law 26031
refl 25992
law 26033
subst 26030 25992 26029 26032 26034
= 638 193
+ 636 112
= 1 26037
refl 1628
law 26039
subst 26038 1628 127 3202 26040
refl 636
law 26042
subst 26036 127 1628 26041 26043
subst 8559 26029 25992 26035 26044
refl 21014
law 26046
subst 26028 636 25992 26045 26047
subst 25991 25994 25981 26026 26048
subst 25990 21014 25981 26049 26047
refl 25983
law 26051
subst 25989 25981 21014 26050 26052
+ 25963 25974
s 26054
+ 25965 25977
s 26056
= 26057 193
= 1 25985
* 25984 1
* 21877 1
* 20952 1
+ 26061 26062
= 26060 26063
+ 25935 5
* 26065 1
* 25935 1
+ 26067 59
= 26066 26068
all 26069
spec 80 20409 3202
spec 26070 591 26071
spec 26064 25954 26072
refl 25982
law 26074
subst 26059 25982 26054 26073 26075
refl 26055
law 26077
subst 26058 26054 25982 26076 26078
addS 25963 25974
law 26080
subst 25980 26055 25983 26079 26081
subst 25980 25983 25959 26053 26082
+ 25965 193
= 25972 26084
= 1 25977
= 25977 1
* 168 2088
* 590 25953
* 26088 26089
* 597 25945
* 1 26091
= 26092 25970
* 380 9790
= 1 26094
= 26094 1
* 380 278
* 636 20182
= 26098 646
refl 26097
law 26100
subst 26099 278 590 3202 26101
+ 25643 5573
+ 5265 26103
+ 5 26104
= 1 26098
= 26098 1
+ 5 5265
* 3931 26108
* 8551 9814
= 26110 1
+ 26108 26103
+ 9814 1
+ 17 5688
= 26113 26114
spec 10419 5265 10420
spec 26115 26103 26116
* 51 26108
* 112 26108
+ 26118 26119
* 51 9814
* 127 9814
+ 26121 26122
= 26123 1
+ 26108 26119
+ 9814 26122
= 26126 26113
= 26122 1
+ 5573 25643
spec 13164 25643 13165
* 112 5265
+ 148 26131
* 127 5687
+ 146 26133
= 26134 1
+ 5573 26131
+ 10411 26133
= 26137 10414
= 26133 1
* 5 430
* 17 2230
= 26141 70
refl 26140
law 26143
subst 26142 430 5687 9895 26144
* 5573 17
* 10411 1
* 17 5819
= 26147 26148
spec 10757 112 10758
spec 26149 17 26150
* 148 17
* 146 112
= 26153 3263
refl 26152
law 26155
subst 26154 148 5573 13169 26156
= 1 26153
* 146 1
* 127 70
= 26159 26160
spec 16858 5 16859
spec 26161 17 26162
subst 26158 26152 26131 26163 26156
subst 26139 26152 26146 26157 26164
subst 26139 26146 26140 26151 26165
subst 26139 26140 25643 26145 26166
refl 26136
law 26168
subst 26138 26131 25643 26167 26169
+ 1 26133
= 26134 26171
refl 26132
law 26173
subst 26172 148 5573 13169 26174
subst 26135 26136 26129 26170 26175
* 127 25
+ 146 5819
= 26177 26178
* 446 8
+ 8001 8894
= 26180 26181
all 26182
spec 74 112 3202
spec 26183 5 26184
spec 26179 5265 26185
subst 26128 26132 26129 26176 26186
subst 26128 26129 26103 26130 26187
refl 26125
law 26189
subst 26127 26119 26103 26188 26190
+ 1 26122
= 26123 26192
= 26121 1
* 51 5265
+ 244 26195
+ 3233 24792
= 26197 1
+ 5 26195
+ 17 24792
= 26200 25
spec 56 5265 3202
refl 26199
law 26203
subst 26201 26195 5265 26202 26204
+ 1 24792
= 26197 26206
refl 26196
law 26208
subst 26207 244 5 13318 26209
subst 26198 26199 26108 26205 26210
spec 24812 5265 24813
subst 26194 26196 26108 26211 26212
refl 26120
law 26214
subst 26193 26118 26108 26213 26215
subst 26124 26125 26112 26191 26216
spec 13325 26108 13326
subst 26111 26120 26112 26217 26218
subst 26111 26112 26105 26117 26219
* 3931 278
* 8551 20182
= 26222 13323
= 20182 1
* 3929 5
* 3931 17
= 26226 1
+ 244 69
+ 3233 430
= 26229 1
+ 5 69
+ 17 430
= 26232 25
refl 26231
law 26234
subst 26233 69 5265 5681 26235
= 26229 5808
refl 26228
law 26238
subst 26237 244 5 13318 26239
subst 26230 26231 26108 26236 26240
= 24882 24885
spec 3258 17 3259
spec 26242 5 26243
subst 26227 26228 26108 26241 26244
= 20182 5586
refl 278
law 26247
subst 26246 168 3929 3990 26248
subst 26224 26225 26108 26245 26249
refl 26221
law 26251
subst 26223 278 26108 26250 26252
* 1 20182
= 26098 26254
subst 26255 380 3931 9852 26101
subst 26107 26221 26109 26253 26256
subst 26107 26109 26105 26220 26257
subst 26106 26097 26105 26258 26101
* 3929 10409
* 3931 10412
= 26261 1
+ 5265 25643
+ 10409 26263
+ 5687 25737
+ 10412 26265
= 26266 1
+ 5573 26263
+ 5 26268
+ 10411 26265
+ 17 26270
= 26271 25
= 26270 1
+ 5265 26129
+ 10411 25737
+ 5687 26275
= 26276 5688
refl 26274
law 26278
subst 26277 26129 26103 26130 26279
+ 10411 5688
+ 5687 10414
= 26281 26282
+ 16369 8
+ 16369 1
+ 5 26285
= 26284 26286
all 26287
spec 34 5573 3202
spec 26288 5265 26289
spec 26283 25643 26290
subst 26273 26274 26104 26280 26291
refl 26269
law 26293
subst 26272 26268 26104 26292 26294
spec 10416 26263 10421
subst 26267 26269 26105 26295 26296
* 51 10409
* 17 10409
+ 26298 26299
* 51 10412
* 112 10412
+ 26301 26302
= 26303 1
+ 10409 26299
+ 10412 26302
= 26306 10413
= 26302 1
+ 69 25773
* 112 10411
+ 430 26310
= 26311 1
+ 5265 25773
+ 5687 26310
= 26314 5688
= 26310 1
* 5265 112
spec 11004 112 11005
* 430 127
= 26319 5584
refl 25783
law 26321
subst 26320 69 5265 5681 26322
= 1 26319
spec 11054 112 11055
subst 26324 25783 25773 26325 26322
subst 26316 25783 26317 26323 26326
subst 26316 26317 25643 26318 26327
refl 26313
law 26329
subst 26315 25773 25643 26328 26330
+ 1 26310
= 26311 26332
refl 26309
law 26334
subst 26333 69 5265 5681 26335
subst 26312 26313 26263 26331 26336
* 112 25
+ 430 335
= 26338 26339
spec 5822 5 5823
spec 26340 5573 26341
subst 26308 26309 26263 26337 26342
refl 26305
law 26344
subst 26307 26299 26263 26343 26345
+ 1 26302
= 26303 26347
= 26301 1
+ 244 25455
* 51 10411
+ 3233 26351
= 26352 1
+ 5 25455
+ 17 26351
= 26355 25
spec 56 5573 3202
refl 26354
law 26358
subst 26356 25455 5573 26357 26359
+ 1 26351
= 26352 26361
refl 26350
law 26363
subst 26362 244 5 13318 26364
subst 26353 26354 10409 26360 26365
spec 24812 5573 24813
subst 26349 26350 10409 26366 26367
refl 26300
law 26369
subst 26348 26298 10409 26368 26370
subst 26304 26305 26264 26346 26371
spec 26242 10409 26243
subst 26262 26300 26264 26372 26373
subst 26262 26264 26105 26297 26374
* 3929 2088
* 3931 9790
= 26377 24882
refl 26376
law 26379
subst 26378 2088 10409 13333 26380
* 1 9790
= 26094 26382
refl 26088
law 26384
subst 26383 168 3929 3990 26385
subst 26096 26376 26260 26381 26386
subst 26096 26260 26105 26375 26387
subst 26096 26105 26097 26259 26388
subst 26096 26097 20408 26102 26389
subst 26095 26088 20408 26390 26385
* 21876 1
= 26392 25970
= 1 26091
= 26091 1
* 590 380
* 26396 20408
* 597 636
* 26398 21876
* 1 21876
= 26399 26400
spec 12762 380 12763
refl 26397
law 26403
subst 26401 26396 20408 26402 26404
= 1 26399
* 26398 1
* 597 646
= 26407 26408
spec 12775 380 12776
spec 26409 20408 26410
subst 26406 26397 26089 26411 26404
subst 26395 26397 25919 26405 26412
refl 26089
law 26414
subst 26394 26089 25919 26413 26415
refl 25920
law 26417
subst 26393 25919 26089 26416 26418
subst 26093 20408 26088 26391 26419
* 9790 1
* 20952 26421
* 26094 10872
= 26422 26423
* 20998 59
* 643 10789
= 26425 26426
all 26427
* 15740 59
* 952 70
= 26429 26430
all 26431
all 26432
spec 436 168 3202
spec 26433 590 26434
spec 26428 2088 26435
spec 26424 25953 26436
subst 26087 26090 25920 26420 26437
refl 25974
law 26439
subst 26086 25974 25920 26438 26440
refl 25968
law 26442
subst 26085 25920 25974 26441 26443
subst 25973 25976 25959 26083 26444
+ 25965 1
= 25966 26446
refl 25964
law 26448
subst 26447 25918 25921 3202 26449
subst 25967 25968 25959 26445 26450
+ 25946 1
* 21877 26452
+ 25965 26061
= 26453 26454
* 25935 8
+ 25936 26067
= 26456 26457
all 26458
spec 74 20409 3202
spec 26459 25954 26460
spec 26455 1 26461
subst 25962 25964 25959 26451 26462
mp 25960 25961 26463
intro 26464
mp 25952 25956 26465
intro 26466
mp 25944 3202 26467
intro 26468
gen 26469
mp 25924 25933 26470
intro 26471
dne 26472
mp 25917 3202 26473
intro 26474
gen 26475
mp 25841 25908 26476
intro 26477
dne 26478
mp 25838 3202 26479
intro 26480
gen 26481
mp 233 3202 26482
intro 26483
dne 26484
intro 26485
intro 26486
intro 26487
intro 26488
gen 26489
gen 26490
gen 26491
gen 26492
mp 479 25828 26493
intro 26494
* 2230 69
= 26496 1
* 112 83
* 112 69
* 127 26499
= 26500 1
* 112 5579
* 146 148
= 1 26503
spec 26161 70 26162
refl 432
law 26506
subst 26504 432 26502 26505 26507
= 26500 5819
= 26499 1
* 17 148
= 1 26511
= 26511 1
= 26511 70
refl 5579
law 26515
subst 26514 70 5586 9862 26516
subst 26513 25771 25639 25792 26517
subst 26512 5579 25639 26518 26516
* 17 64
= 26131 1
* 1 69
= 26140 59
refl 26522
law 26524
subst 26523 69 5265 5681 26525
* 5586 5
spec 25403 5 25404
* 70 5
= 26152 5586
refl 26529
law 26531
subst 26530 70 5586 9862 26532
= 1 26152
spec 10756 5 25413
subst 26534 26529 26520 26535 26532
subst 26521 26529 26527 26533 26536
subst 26521 26527 26522 26528 26537
subst 26521 26522 25639 26526 26538
= 26499 335
refl 83
law 26541
subst 26540 59 64 5589 26542
subst 26510 26520 25639 26539 26543
subst 26510 25639 5579 26519 26544
refl 26498
law 26546
subst 26509 83 5579 26545 26547
subst 26501 26502 432 26508 26548
spec 24724 59 24725
subst 26497 26498 432 26549 26550
gen 26551
gen 26552
gen 26553
gen 26554
mp 437 26495 26555
intro 26556
* 17 25305
s 26558
= 979 26559
imp 26560 89
all 26561
imp 26562 89
s 59
* 6 26564
= 26565 423
spec 26561 26564 3202
s 64
* 193 26568
* 1 1
* 1 26570
s 26571
= 26569 26572
* 6 5
s 26574
* 20640 26575
= 26576 1
+ 26570 26571
+ 26570 26578
+ 26570 26579
+ 1 26580
+ 1 26581
+ 1 26582
+ 51 26583
+ 51 26584
* 193 193
* 193 26586
s 26587
* 6 6
* 6 26589
s 26590
= 1 26591
= 26591 1
+ 26584 51
+ 421 422
+ 421 26595
+ 421 26596
+ 5 26597
+ 5 26598
+ 5 26599
+ 51 26600
+ 26601 51
= 26602 1
+ 26583 51
+ 51 26604
+ 26600 51
+ 51 26606
= 26607 313
= 26606 1
+ 51 26582
+ 1 26610
spec 9930 26582 9932
+ 26582 51
+ 1 26613
+ 26599 51
+ 5 26615
= 26616 8
= 26615 1
+ 51 26581
+ 1 26619
spec 9930 26581 9932
+ 26581 51
+ 1 26622
+ 26598 51
+ 5 26624
= 26625 8
= 26624 1
+ 51 26580
+ 1 26628
spec 9930 26580 9932
+ 26580 51
+ 1 26631
+ 26597 51
+ 5 26633
= 26634 8
= 26633 1
+ 51 26579
+ 26570 26637
+ 421 313
+ 421 1
+ 51 26640
= 26639 26641
+ 25305 8
+ 25305 1
+ 5 26644
= 26643 26645
all 26646
spec 34 26570 3202
spec 26647 51 26648
spec 26642 26579 26649
+ 26579 51
+ 26570 26651
+ 26596 51
+ 421 26653
= 26654 26640
= 26653 1
+ 51 26578
+ 26570 26657
spec 26642 26578 26649
+ 26578 51
+ 26570 26660
+ 26595 51
+ 421 26662
= 26663 26640
= 26662 1
+ 51 26571
+ 26570 26666
spec 26642 26571 26649
+ 26571 51
+ 26570 26669
+ 422 51
+ 421 26671
= 26672 26640
+ 422 1
+ 1 422
= 26674 26675
spec 15 26571 3202
spec 26676 51 26677
refl 26670
law 26679
subst 26673 26669 26666 26678 26680
+ 26595 1
+ 421 26674
= 26682 26683
+ 25305 5
+ 26685 1
= 26686 26643
all 26687
spec 23 26570 3202
spec 26688 26571 26689
spec 26684 51 26690
subst 26665 26670 26667 26681 26691
subst 26665 26667 26657 26668 26692
refl 26661
law 26694
subst 26664 26660 26657 26693 26695
+ 26596 1
+ 421 26682
= 26697 26698
spec 26688 26578 26689
spec 26699 51 26700
subst 26656 26661 26658 26696 26701
subst 26656 26658 26637 26659 26702
refl 26652
law 26704
subst 26655 26651 26637 26703 26705
+ 26597 1
+ 421 26697
= 26707 26708
spec 26688 26579 26689
spec 26709 51 26710
subst 26636 26652 26638 26706 26711
subst 26636 26638 26628 26650 26712
refl 26632
law 26714
subst 26635 26631 26628 26713 26715
+ 26598 1
+ 5 26707
= 26717 26718
spec 22 26580 9942
spec 26719 51 26720
subst 26627 26632 26629 26716 26721
subst 26627 26629 26619 26630 26722
refl 26623
law 26724
subst 26626 26622 26619 26723 26725
+ 26599 1
+ 5 26717
= 26727 26728
spec 22 26581 9942
spec 26729 51 26730
subst 26618 26623 26620 26726 26731
subst 26618 26620 26610 26621 26732
refl 26614
law 26734
subst 26617 26613 26610 26733 26735
+ 26600 1
+ 5 26727
= 26737 26738
spec 22 26582 9942
spec 26739 51 26740
subst 26609 26614 26611 26736 26741
subst 26609 26611 26584 26612 26742
refl 26605
law 26744
subst 26608 26604 26584 26743 26745
+ 26601 1
+ 51 26737
= 26747 26748
spec 3957 26583 3958
spec 26749 51 26750
subst 26603 26605 26585 26746 26751
s 26584
= 1 26602
+ 26584 0
s 26755
+ 26601 0
s 26757
= 26758 193
add0 26584
law 26760
refl 26756
law 26762
subst 26759 26755 26584 26761 26763
addS 26584 0
law 26765
subst 26603 26756 26753 26764 26766
refl 26594
law 26768
subst 26754 26594 26753 26767 26769
= 26591 193
= 26590 1
+ 1 26570
+ 1 26773
+ 51 26774
* 313 26775
+ 5 421
+ 5 26777
+ 51 26778
* 3254 26779
= 26780 1
+ 1 26579
+ 26775 26782
+ 5 26596
+ 26779 26784
= 26785 1
+ 26774 26782
+ 51 26787
+ 26778 26784
+ 51 26789
= 26790 313
= 26789 1
+ 26773 26782
+ 1 26793
+ 26777 26784
+ 5 26795
= 26796 8
= 26795 1
+ 26570 26782
+ 1 26799
+ 421 26784
+ 5 26801
= 26802 8
+ 421 8
+ 5 26640
= 26804 26805
spec 26647 1 26648
spec 26806 26579 26807
refl 26800
law 26809
subst 26803 26799 26581 26808 26810
+ 26777 1
= 26812 26805
spec 22 26570 9942
spec 26813 26782 26814
subst 26798 26800 26582 26811 26815
refl 26794
law 26817
subst 26797 26793 26582 26816 26818
+ 26778 1
+ 5 26812
= 26820 26821
spec 22 26773 9942
spec 26822 26782 26823
subst 26792 26794 26583 26819 26824
refl 26788
law 26826
subst 26791 26787 26583 26825 26827
+ 26779 1
+ 51 26820
= 26829 26830
spec 3957 26774 3958
spec 26831 26782 26832
subst 26786 26788 26584 26828 26833
* 51 26775
* 1 26775
+ 26835 26836
* 51 26779
* 5 26779
+ 26838 26839
= 26840 1
+ 26775 26836
+ 26779 26839
= 26843 26829
= 26839 1
* 1 26774
+ 52 26846
* 5 26778
+ 10437 26848
= 26849 1
+ 1 26846
+ 5 26848
= 26852 8
= 26848 1
* 1 26773
+ 26570 26855
* 5 26777
+ 421 26857
= 26858 26640
* 5 8
+ 421 59
= 26860 26861
spec 73 1 23588
spec 26862 26570 26863
refl 26856
law 26865
subst 26859 26855 26578 26864 26866
spec 26862 26773 26863
subst 26854 26856 26579 26867 26868
refl 26851
law 26870
subst 26853 26846 26579 26869 26871
+ 1 26848
= 26849 26873
refl 26847
law 26875
subst 26874 52 1 14999 26876
subst 26850 26851 26782 26872 26877
spec 23602 26774 23603
subst 26845 26847 26782 26878 26879
refl 26842
law 26881
subst 26844 26836 26782 26880 26882
+ 1 26839
= 26840 26884
= 26838 1
* 51 26774
+ 4014 26887
* 51 26778
+ 4014 26889
= 26890 1
+ 51 26887
+ 51 26889
= 26893 313
= 26889 1
* 51 26773
+ 55 26896
* 51 26777
+ 244 26898
= 26899 1
+ 1 26896
+ 5 26898
= 26902 8
= 26898 1
* 51 26570
+ 55 26905
* 51 421
+ 244 26907
= 26908 1
+ 1 26905
+ 5 26907
= 26911 8
spec 56 26570 3202
refl 26910
law 26914
subst 26912 26905 26570 26913 26915
+ 1 26907
= 26908 26917
refl 26906
law 26919
subst 26918 55 1 17516 26920
subst 26909 26910 26773 26916 26921
spec 4036 1 4037
spec 4035 26570 26923
subst 26904 26906 26773 26922 26924
refl 26901
law 26926
subst 26903 26896 26773 26925 26927
+ 1 26898
= 26899 26929
refl 26897
law 26931
subst 26930 55 1 17516 26932
subst 26900 26901 26774 26928 26933
spec 4035 26773 26923
subst 26895 26897 26774 26934 26935
refl 26892
law 26937
subst 26894 26887 26774 26936 26938
+ 1 26889
= 26890 26940
refl 26888
law 26942
subst 26941 4014 51 4025 26943
subst 26891 26892 26775 26939 26944
spec 4032 26774 4038
subst 26886 26888 26775 26945 26946
refl 26837
law 26948
subst 26885 26835 26775 26947 26949
subst 26841 26842 26783 26883 26950
spec 3258 1 3259
spec 3257 26775 26952
subst 26781 26837 26783 26951 26953
subst 26781 26783 26584 26834 26954
* 313 26586
* 3254 26589
= 26957 3255
= 26589 1
* 313 313
* 3254 3254
= 26961 1
+ 313 26773
spec 3956 26773 25878
* 1 313
+ 4030 26965
* 51 3254
* 5 3254
+ 26967 26968
= 26969 1
+ 313 26965
+ 3254 26968
= 26972 3954
= 26968 1
+ 52 26570
+ 10437 421
+ 1 421
= 26976 26977
refl 26975
law 26979
subst 26978 52 1 14999 26980
spec 23602 1 23603
subst 26974 26975 26773 26981 26982
refl 26971
law 26984
subst 26973 26965 26773 26983 26985
+ 1 26968
= 26969 26987
= 26967 1
+ 4014 244
= 26990 1
+ 51 55
+ 51 244
= 26993 313
refl 26992
law 26995
subst 26994 55 1 17516 26996
+ 1 244
= 26990 26998
refl 4031
law 27000
subst 26999 4014 51 4025 27001
subst 26991 26992 313 26997 27002
spec 4032 1 4038
subst 26989 4031 313 27003 27004
refl 26966
law 27006
subst 26988 4030 313 27005 27007
subst 26970 26971 26963 26986 27008
spec 3257 313 26952
subst 26962 26966 26963 27009 27010
subst 26962 26963 26775 26964 27011
* 313 193
* 3254 6
= 27014 3255
refl 27013
law 27016
subst 27015 193 313 25897 27017
* 1 6
= 26589 27019
refl 26586
law 27021
subst 27020 193 313 25897 27022
subst 26959 27013 26960 27018 27023
subst 26959 26960 26775 27012 27024
refl 26956
law 27026
subst 26958 26586 26775 27025 27027
* 1 26589
= 26590 27029
refl 26587
law 27031
subst 27030 193 313 25897 27032
subst 26772 26956 26776 27028 27033
subst 26772 26776 26584 26955 27034
refl 26588
law 27036
subst 26771 26587 26584 27035 27037
subst 26593 26753 26594 26770 27038
subst 26593 26594 26585 26752 27039
subst 26592 26588 26585 27040 27037
+ 51 313
+ 51 26773
* 27042 27043
+ 51 3254
+ 51 26777
* 27045 27046
= 27047 1
+ 1 26782
+ 51 27049
+ 27043 27050
+ 5 26784
+ 51 27052
+ 27046 27053
= 27054 1
+ 26773 27050
+ 51 27056
+ 26777 27053
+ 51 27058
= 27059 313
= 27058 1
+ 26570 27050
+ 1 27062
+ 421 27053
+ 5 27064
= 27065 8
= 27064 1
+ 26570 27049
+ 51 27068
+ 421 27052
+ 51 27070
= 27071 313
= 27070 1
spec 26806 26782 26807
subst 27073 26800 26582 26811 27074
refl 27069
law 27076
subst 27072 27068 26582 27075 27077
spec 26642 27049 26649
subst 27067 27069 26610 27078 27079
refl 27063
law 27081
subst 27066 27062 26610 27080 27082
spec 26813 27050 26814
subst 27061 27063 26611 27083 27084
subst 27061 26611 26584 26612 27085
refl 27057
law 27087
subst 27060 27056 26584 27086 27088
+ 27046 1
+ 51 26812
= 27090 27091
spec 3957 26773 3958
spec 27092 27050 27093
subst 27055 27057 26585 27089 27094
* 51 27043
* 313 27043
+ 27096 27097
* 51 27046
* 3254 27046
+ 27099 27100
= 27101 1
+ 27043 27097
+ 27046 27100
= 27104 27090
= 27100 1
+ 1 26578
+ 27043 27107
+ 5 26595
+ 27046 27109
= 27110 1
+ 26773 27107
+ 51 27112
+ 26777 27109
+ 51 27114
= 27115 313
= 27114 1
+ 26570 27107
+ 1 27118
+ 421 27109
+ 5 27120
= 27121 8
spec 26806 26578 26807
refl 27119
law 27124
subst 27122 27118 26782 27123 27125
spec 26813 27107 26814
subst 27117 27119 27049 27126 27127
refl 27113
law 27129
subst 27116 27112 27049 27128 27130
spec 27092 27107 27093
subst 27111 27113 27050 27131 27132
* 1 27043
+ 27096 27134
* 5 27046
+ 27099 27136
= 27137 1
+ 27043 27134
+ 27046 27136
= 27140 27090
= 27136 1
+ 52 26855
+ 10437 26857
= 27144 1
+ 1 26855
+ 5 26857
= 27147 8
refl 27146
law 27149
subst 27148 26855 26578 26864 27150
+ 1 26857
= 27144 27152
refl 27143
law 27154
subst 27153 52 1 14999 27155
subst 27145 27146 27107 27151 27156
spec 23602 26773 23603
subst 27142 27143 27107 27157 27158
refl 27139
law 27160
subst 27141 27134 27107 27159 27161
+ 1 27136
= 27137 27163
= 27099 1
+ 4014 26896
+ 4014 26898
= 27167 1
+ 51 26896
+ 51 26898
= 27170 313
refl 27169
law 27172
subst 27171 26896 26773 26925 27173
= 27167 26929
refl 27166
law 27176
subst 27175 4014 51 4025 27177
subst 27168 27169 27043 27174 27178
spec 4032 26773 4038
subst 27165 27166 27043 27179 27180
refl 27135
law 27182
subst 27164 27096 27043 27181 27183
subst 27138 27139 27108 27162 27184
spec 3257 27043 26952
subst 27106 27135 27108 27185 27186
subst 27106 27108 27050 27133 27187
refl 27103
law 27189
subst 27105 27097 27050 27188 27190
+ 1 27100
= 27101 27192
refl 27098
law 27194
subst 27193 27096 27043 27181 27195
subst 27102 27103 27051 27191 27196
* 27045 1
+ 55 3255
= 27198 27199
spec 3258 313 3259
spec 27200 27043 27201
subst 27048 27098 27051 27197 27202
subst 27048 27051 26585 27095 27203
* 193 1
s 27205
* 27042 27206
* 27045 26575
= 27208 27198
= 26575 1
+ 26773 51
+ 26777 51
= 27212 1
+ 51 26570
+ 1 27214
spec 9930 26570 9932
+ 26570 51
+ 1 27217
+ 421 51
+ 5 27219
= 27220 8
= 26640 26977
spec 15 26570 3202
spec 27222 51 27223
refl 27218
law 27225
subst 27221 27217 27214 27224 27226
spec 26813 51 26814
subst 27213 27218 27215 27227 27228
subst 27213 27215 27043 27216 27229
s 26773
= 1 27212
+ 26773 0
s 27233
+ 26777 0
s 27235
= 27236 193
add0 26773
law 27238
refl 27234
law 27240
subst 27237 27233 26773 27239 27241
addS 26773 0
law 27243
subst 27213 27234 27231 27242 27244
refl 27211
law 27246
subst 27232 27211 27231 27245 27247
= 26575 193
= 26574 1
* 313 1
* 3254 5
= 27252 1
+ 55 26570
+ 244 421
= 27255 26977
refl 27254
law 27257
subst 27256 55 1 17516 27258
spec 3257 1 26952
subst 27253 27254 26773 27259 27260
= 26574 64
refl 27205
law 27263
subst 27262 193 313 25897 27264
subst 27250 27251 26773 27261 27265
refl 27206
law 27267
subst 27249 27205 26773 27266 27268
subst 27210 27231 27211 27248 27269
subst 27210 27211 27043 27230 27270
refl 27207
law 27272
subst 27209 27206 27043 27271 27273
* 1 26575
= 26576 27275
s 193
= 20640 1
+ 313 51
+ 3254 51
= 27280 1
+ 51 13167
+ 51 5830
= 27283 313
refl 27282
law 27285
subst 27284 13167 313 25883 27286
spec 3956 51 25878
subst 27281 27282 27042 27287 27288
s 313
= 1 27280
+ 313 0
s 27292
+ 3254 0
s 27294
= 27295 193
add0 313
law 27297
refl 27293
law 27299
subst 27296 27292 313 27298 27300
addS 313 0
law 27302
subst 27281 27293 27290 27301 27303
refl 27279
law 27305
subst 27291 27279 27290 27304 27306
= 20640 193
refl 27277
law 27309
subst 27308 193 313 25897 27310
subst 27278 27290 27279 27307 27311
subst 27278 27279 27042 27289 27312
* 27277 27206
refl 27314
law 27315
subst 27276 27277 27042 27313 27316
subst 26577 27207 27044 27274 27317
subst 26577 27044 26585 27204 27318
subst 26577 26585 26588 27041 27319
subst 26573 193 5 9668 27320
mp 26566 26567 27321
intro 27322
mp 26563 3202 27323
intro 27324
gen 27325
mp 196 9646 27326
intro 27327
dne 27328
intro 27329
gen 27330
mp 429 26557 27331
intro 27332
mp 192 13637 9593
intro 27334
gen 27335
mp 420 27333 27336
intro 27337
imp 407 89
all 27339
= 22259 17
imp 27341 89
all 27342
imp 27343 89
imp 27344 89
imp 691 27345
imp 27346 89
imp 27347 89
all 27348
imp 27349 89
* 193 5
spec 397 27351 3202
spec 27350 17 27352
imp 699 89
all 27354
imp 27355 89
spec 27354 1 3202
imp 22266 699
* 459 1
+ 27359 5
= 27360 590
imp 27361 89
all 27362
imp 27363 89
imp 27364 89
imp 20147 27365
imp 27366 89
imp 27367 20156
all 27368
= 400 597
imp 27370 89
all 27371
imp 27372 89
imp 27373 89
imp 268 27374
imp 27375 89
= 597 270
imp 27377 89
all 27378
imp 27379 89
imp 27380 89
imp 268 27381
imp 27382 89
imp 27376 27383
all 27384
all 27385
spec 411 112 3202
spec 27386 17 27387
spec 27369 5 27388
spec 27358 1 27389
mp 407 27390 3202
mp 277 27357 27391
intro 27392
mp 27356 3202 27393
intro 27394
gen 27395
mp 27340 27353 27396
intro 27397
dne 27398
gen 27399
gen 27400
gen 27401
mp 418 27338 27402
intro 27403
mp 406 3202 22405
intro 27405
dne 27406
mp 268 3202 27407
mp 404 3202 3202
intro 27409
intro 27410
mp 406 3202 27411
intro 27412
dne 27413
spec 542 1 3202
= 1 22418
subst 27416 400 127 3202 22426
subst 9319 400 270 22427 27417
mp 271 27415 27418
intro 27419
mp 544 3202 27420
intro 27421
gen 27422
mp 403 27414 27423
intro 27424
dne 27425
mp 274 27408 27426
intro 27427
intro 27428
gen 27429
gen 27430
gen 27431
gen 27432
mp 412 27404 27433
intro 27434
= 386 168
imp 27436 89
all 27437
imp 27438 89
imp 27439 89
imp 384 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
imp 396 27445
all 27446
= 9673 0
imp 27448 89
all 27449
imp 27450 89
imp 27451 89
imp 9672 27452
imp 27453 89
imp 27454 89
all 27455
imp 27456 89
ind 396
+ 58 0
= 27459 0
imp 27460 89
all 27461
imp 27462 89
imp 27463 89
imp 317 27464
imp 27465 89
spec 27455 0 3202
mp 317 3202 25843
* 193 0
+ 27469 0
= 27470 0
spec 27461 0 3202
* 6 0
+ 27473 0
= 27474 1
mul0 193
law 27476
add0 27469
law 27478
subst 27475 27469 0 27477 27479
mp 27471 27472 27480
intro 27481
mp 27463 27468 27482
intro 27483
mp 27466 27467 27484
intro 27485
mp 27457 27458 27486
+ 646 5
= 27488 380
imp 27489 89
all 27490
imp 27491 89
imp 27492 89
imp 9688 27493
imp 27494 89
imp 27495 89
all 27496
imp 27497 89
mp 390 3202 3202
intro 27499
intro 27500
mp 392 3202 27501
intro 27502
dne 27503
+ 15103 5
= 27505 636
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
imp 9703 27510
imp 27511 89
imp 27512 89
all 27513
imp 27514 89
= 6 380
imp 27516 89
= 14068 636
imp 27518 89
all 27519
imp 27520 89
+ 646 168
= 27522 380
imp 27523 89
all 27524
imp 27525 89
imp 27526 89
imp 27521 27527
imp 27528 89
spec 27513 6 3202
imp 5829 89
imp 27531 14138
imp 3780 27532
spec 210 6 3202
spec 27533 380 27534
mp 21624 27535 3202
mp 27517 27536 3202
mp 27521 3202 27537
+ 385 6
= 27539 168
spec 27524 1 3202
+ 643 168
= 27542 1
s 386
s 22448
= 27545 193
refl 27544
law 27547
subst 27546 386 17 3202 27548
addS 385 5
law 27550
subst 27543 27544 168 27549 27551
mp 27540 27541 27552
intro 27553
mp 27526 27538 27554
intro 27555
mp 27529 27530 27556
intro 27557
mp 27515 3202 27558
intro 27559
+ 646 0
= 27561 380
imp 27562 89
all 27563
imp 27564 89
imp 27565 89
imp 9274 27566
imp 27567 89
spec 27513 0 3202
spec 317 112 3202
mp 9274 3202 27570
* 380 193
+ 27572 0
= 27573 168
spec 27563 193 3202
+ 22841 0
= 27576 1
+ 385 380
= 22687 1
+ 64 1
+ 64 168
= 27580 27581
= 1 636
= 1 168
refl 6
law 27585
subst 27584 6 380 3202 27586
subst 27583 380 6 27587 5703
+ 58 6
refl 27589
law 27590
subst 27582 6 380 27588 27591
subst 27579 27539 168 27552 27592
mulS 380 1
law 27594
add0 27572
law 27596
subst 27577 27572 27578 27595 27597
subst 27577 27578 168 27593 27598
mp 27574 27575 27599
intro 27600
mp 27565 27571 27601
intro 27602
mp 27568 27569 27603
intro 27604
mp 27515 3202 27605
intro 27606
mp 27517 27560 27607
intro 27608
dne 27609
mp 27515 3202 27610
intro 27611
gen 27612
mp 389 27504 27613
intro 27614
dne 27615
intro 27616
mp 392 3202 22579
intro 27618
dne 27619
mp 384 27617 27620
mp 27498 3202 27621
intro 27622
gen 27623
mp 395 3202 27624
intro 27625
dne 27626
intro 27627
gen 27628
mp 27447 27487 27629
gen 27630
mp 398 27435 27631
intro 27632
imp 14143 365
imp 326 27634
all 27635
imp 27636 369
imp 27637 89
imp 27638 89
imp 326 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
imp 377 27644
all 27645
imp 13571 365
imp 326 27647
all 27648
imp 27649 200
imp 27650 89
imp 27651 89
imp 326 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
ind 377
= 59 168
imp 27659 89
all 27660
imp 27661 89
imp 13571 27662
imp 326 27663
all 27664
imp 102 89
imp 27665 27666
imp 27667 89
imp 27668 89
imp 317 27669
imp 27670 89
spec 27655 193 3202
= 313 0
imp 27673 89
all 27674
imp 27675 89
spec 181 0 3202
spec 9279 1 9280
spec 9278 0 27678
mp 326 27679 3202
mp 13571 27680 3202
mp 27676 27677 27681
intro 27682
dne 27683
intro 27684
intro 27685
gen 27686
mp 27665 3202 27687
mp 102 27688 22241
intro 27689
mp 27668 27468 27690
intro 27691
mp 27671 27672 27692
intro 27693
mp 27657 27658 27694
= 8 636
imp 27696 89
all 27697
imp 27698 89
imp 27699 365
imp 326 27700
all 27701
imp 710 89
imp 27702 27703
imp 27704 89
imp 27705 89
imp 326 27706
imp 27707 89
imp 27708 89
all 27709
imp 27710 89
* 5 168
= 313 27712
imp 27713 89
all 27714
imp 27715 89
= 59 9769
imp 27717 89
all 27718
imp 27719 89
imp 14143 27720
imp 326 27721
all 27722
= 113 27712
imp 27724 89
all 27725
imp 27726 89
imp 27727 89
imp 27723 27728
imp 27729 89
imp 27730 89
imp 27716 27731
imp 27732 89
spec 27709 27019 3202
spec 333 1 3202
spec 332 6 27735
mp 326 27736 3202
spec 317 5 3202
mp 9613 27737 27738
mp 27716 3202 27739
imp 27584 89
= 70 112
imp 27742 89
all 27743
imp 27744 89
= 70 148
imp 27746 89
all 27747
imp 27748 89
imp 27745 27749
spec 346 1 3202
spec 345 5 27751
spec 27750 168 27752
imp 445 494
imp 326 27754
spec 27755 1 3202
mp 326 27756 3202
spec 348 17 25188
spec 209 168 25186
mp 14143 27759 3202
mp 27741 27760 3202
mp 384 27758 27761
mp 361 27757 27762
mp 365 27753 27763
mp 27720 3202 27764
intro 27765
= 64 27712
spec 27718 5 3202
= 5586 9769
subst 9588 1 168 3202 9590
= 385 4059
spec 66 168 3202
spec 27771 5 27772
subst 27769 168 1 27770 27773
mp 27767 27768 27774
intro 27775
mp 27720 3202 27776
intro 27777
mp 27741 27766 27778
intro 27779
dne 27780
intro 27781
intro 27782
gen 27783
mp 27723 3202 27784
= 8 27712
imp 27786 89
all 27787
imp 27788 89
spec 21422 1 21423
spec 23059 27019 27790
mp 121 27791 3202
spec 356 1 3202
spec 355 6 27793
mp 9613 27794 27738
mp 27789 27792 27795
mp 27727 27785 27796
intro 27797
mp 27730 27740 27798
intro 27799
mp 27733 27734 27800
intro 27801
intro 27802
mp 121 3202 3202
intro 27804
intro 27805
mp 370 3202 27806
intro 27807
dne 27808
mp 121 27803 27809
intro 27810
mp 368 3202 3202
intro 27812
intro 27813
mp 370 3202 27814
intro 27815
dne 27816
mp 368 27811 27817
intro 27818
mp 371 3202 3202
intro 27820
intro 27821
mp 373 3202 27822
intro 27823
dne 27824
mp 371 27819 27825
intro 27826
mp 373 3202 21589
intro 27828
dne 27829
mp 326 27827 27830
intro 27831
mp 374 27832 3202
mp 27711 3202 27833
intro 27834
gen 27835
mp 376 3202 27836
intro 27837
dne 27838
intro 27839
gen 27840
mp 27646 27695 27841
gen 27842
mp 379 27633 27843
intro 27844
+ 5799 1
= 27846 69
imp 27847 89
all 27848
imp 27849 89
= 25 5799
imp 27851 89
all 27852
imp 27853 89
= 113 5801
imp 27855 89
all 27856
imp 27857 89
+ 5801 1
= 27859 5
imp 27860 89
all 27861
imp 27862 89
imp 27863 121
imp 27858 27864
spec 23060 10437 23061
spec 27865 59 27866
= 5 10437
spec 6776 10437 6777
= 1 5799
refl 10437
law 27871
subst 27870 10437 5 10442 27872
mp 27868 27869 27873
mp 27854 27867 27874
= 27859 148
imp 27876 89
all 27877
imp 27878 89
imp 326 27879
imp 8439 27880
= 147 2240
imp 27882 89
all 27883
imp 27884 89
imp 108 27885
imp 8443 27886
all 27887
= 8454 148
imp 27889 89
all 27890
imp 27891 89
imp 108 27892
imp 9318 27893
all 27894
all 27895
spec 157 5 3202
spec 27896 5 27897
spec 27888 51 27898
spec 27881 1 27899
mp 14745 27900 21618
mp 326 27901 3202
mp 27850 27875 27902
intro 27903
gen 27904
gen 27905
mp 357 27845 27906
intro 27907
+ 3966 1
= 27909 5830
imp 27910 89
all 27911
imp 27912 89
= 7174 18
imp 27914 89
all 27915
imp 27916 89
imp 27917 3334
all 27918
spec 166 5 3202
spec 27919 1 27920
spec 164 51 27921
= 169 5830
imp 27923 89
all 27924
imp 27925 89
= 27909 168
imp 27927 89
all 27928
imp 27929 89
+ 3971 1
= 27931 380
imp 27932 89
all 27933
imp 27934 89
= 27931 5
imp 27936 89
all 27937
imp 27938 89
imp 3780 27939
imp 27935 27940
+ 8560 1
= 27942 17
imp 27943 89
all 27944
imp 27945 89
= 27942 5
imp 27947 89
all 27948
imp 27949 89
imp 108 27950
imp 27946 27951
all 27952
spec 125 5830 3202
spec 27953 6 27954
spec 27941 13167 27955
= 5830 6
imp 5835 27939
spec 110 5830 3202
spec 27958 6 27959
subst 27584 6 3254 5850 27586
subst 5835 3254 6 27961 5833
mp 27957 27960 27962
mp 27930 27956 27963
= 7 5830
imp 27965 89
all 27966
imp 27967 89
imp 186 3780
imp 9327 27969
spec 18515 193 18516
spec 27970 13167 27971
mp 173 27972 3202
= 193 13167
imp 25881 186
spec 110 193 3202
spec 27975 13167 27976
subst 25884 13167 313 25883 25895
subst 25881 313 13167 27978 25897
mp 27974 27977 27979
mp 27968 27973 27980
mp 27926 27964 27981
mp 27913 27922 27982
intro 27983
gen 27984
gen 27985
mp 350 27908 27986
intro 27987
= 5819 430
imp 27989 89
all 27990
imp 27991 89
* 112 64
= 27993 69
spec 27990 64 3202
* 127 5265
= 27996 1
* 335 5
* 2240 17
= 27999 5586
refl 27998
law 28001
subst 28000 335 17 3202 28002
= 1 27999
spec 16858 1 16859
spec 10714 5 28005
subst 28004 27998 27993 28006 28002
subst 27997 27998 69 28003 28007
mp 27994 27995 28008
intro 28009
mp 27992 3202 28010
intro 28011
gen 28012
mp 338 3202 28013
intro 28014
dne 28015
intro 28016
gen 28017
gen 28018
gen 28019
mp 347 27988 28020
intro 28021
+ 4014 1
= 28023 69
imp 28024 89
all 28025
imp 28026 89
= 313 4014
imp 28028 89
all 28029
imp 28030 89
= 28023 5
imp 28032 89
all 28033
imp 28034 89
imp 28035 326
imp 28031 28036
spec 9279 4014 9280
spec 28037 59 28038
= 51 4014
= 51 1
imp 28041 326
spec 110 51 3202
spec 28042 4014 28043
= 1 4014
refl 4014
law 28046
subst 28045 4014 51 4025 28047
mp 28040 28044 28048
mp 28031 28039 28049
= 28023 148
imp 28051 89
all 28052
imp 28053 89
imp 326 28054
imp 571 28055
= 23104 2240
imp 28057 89
all 28058
imp 28059 89
imp 108 28060
imp 441 28061
all 28062
spec 23119 5 23120
spec 28063 51 28064
spec 28056 1 28065
mp 322 28066 3202
mp 326 28067 3202
mp 28027 28050 28068
intro 28069
intro 28070
gen 28071
gen 28072
mp 334 28022 28073
intro 28074
gen 9619
mp 318 28075 28076
intro 28077
= 51 251
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
imp 249 28083
imp 28084 89
= 51 270
imp 28086 89
all 28087
imp 28088 89
imp 28089 89
imp 268 28090
imp 28091 89
= 51 289
imp 28093 89
all 28094
imp 28095 89
imp 28096 89
imp 287 28097
imp 28098 89
imp 28092 28099
imp 262 28100
all 28101
all 28102
imp 28085 89
imp 28103 28104
imp 28105 89
imp 28106 89
imp 28085 28107
imp 28108 89
imp 28109 89
all 28110
imp 28111 89
spec 310 51 3202
s 4014
= 243 28114
imp 28115 89
all 28116
imp 28117 89
* 1 28114
+ 28119 51
= 51 28120
imp 28121 89
all 28122
imp 28123 89
imp 28124 89
imp 28118 28125
imp 28126 89
* 168 51
s 28128
= 7 28129
imp 28130 89
all 28131
imp 28132 89
* 1 28129
+ 28134 5
= 51 28135
imp 28136 89
all 28137
imp 28138 89
imp 28139 89
imp 28133 28140
imp 28141 89
* 281 51
s 28143
= 280 28144
imp 28145 89
all 28146
imp 28147 89
* 1 28144
+ 28149 278
= 51 28150
imp 28151 89
all 28152
imp 28153 89
imp 28154 89
imp 28148 28155
imp 28156 89
imp 28142 28157
imp 262 28158
all 28159
all 28160
imp 28127 89
imp 28161 28162
imp 28163 89
imp 28164 89
imp 28127 28165
imp 28166 89
spec 28110 51 3202
+ 242 0
= 28169 28114
spec 28116 0 3202
= 28169 1
= 1 28114
= 28114 1
= 28114 193
refl 28114
law 28176
subst 28175 4014 51 4025 28177
subst 28174 242 3229 3280 28178
subst 28173 28114 3229 28179 28177
+ 3229 0
add0 3229
law 28182
= 28169 3289
refl 28169
law 28185
subst 28184 242 3229 3280 28186
subst 28172 28181 3229 28183 28187
subst 28172 3229 28114 28180 28188
mp 28170 28171 28189
intro 28190
mp 28118 3202 28191
* 0 28114
+ 28193 51
= 51 28194
spec 28122 0 3202
= 1 28194
= 28194 1
+ 0 51
spec 3 51 3202
= 28194 13167
= 28193 1
* 0 3229
spec 49 3229 3202
= 28193 48
refl 28193
law 28206
subst 28205 28114 3229 28179 28207
subst 28202 28203 0 28204 28208
refl 28194
law 28210
subst 28201 28193 0 28209 28211
subst 28198 28199 51 28200 28212
subst 28197 28194 51 28213 28211
mp 28195 28196 28214
intro 28215
mp 28124 28192 28216
intro 28217
mp 28127 3202 28218
mp 28161 3202 21667
mp 28127 28220 28218
intro 28221
mp 28164 28219 28222
intro 28223
mp 28167 28168 28224
intro 28225
mp 28112 28113 28226
intro 28227
mp 312 28078 28228
intro 28229
mp 186 3202 22916
intro 28231
dne 28232
intro 28233
gen 28234
gen 28235
mp 241 28230 28236
intro 28237
imp 9588 89
spec 209 5 25186
mp 204 28240 13390
subst 9588 1 5 3202 9590
mp 104 6778 28242
mp 108 3202 28243
intro 28244
mp 28239 28241 28245
intro 28246
gen 28247
gen 28248
mp 237 28238 28249
intro 28250
imp 117 89
= 221 220
* 112 193
= 220 28254
imp 28255 14183
imp 1311 28256
= 28254 221
imp 28258 2246
imp 3334 28259
all 28260
spec 226 5 3202
spec 28261 17 28262
spec 28257 1 28263
imp 27703 445
spec 206 17 3202
spec 28265 5 28266
mp 28252 28267 3202
mp 457 28264 28268
* 112 6
= 1 28270
refl 220
law 28272
subst 28271 220 221 3202 28273
mp 28253 28269 28274
subst 2207 5 17 28275 9581
mp 37 3202 28276
intro 28277
= 28254 220
imp 28279 14181
imp 132 28280
* 127 193
= 28282 221
imp 28283 9084
imp 3315 28284
all 28285
spec 226 17 3202
spec 28286 5 28287
spec 28281 1 28288
mp 117 28289 3202
mp 222 28290 3202
mp 37 3202 28291
intro 28292
mp 28252 28278 28293
intro 28294
dne 28295
intro 28296
gen 28297
gen 28298
gen 28299
mp 230 28251 28300
intro 28301
= 27019 0
= 127 128
= 1 6693
refl 3976
law 28306
subst 28305 3976 112 6915 28307
subst 28304 0 1 9591 28308
subst 5674 113 17 3202 28309
intro 28310
= 27580 0
= 5686 0
imp 28313 191
spec 218 64 3202
spec 28314 1 28315
+ 5265 5
= 28317 1
= 1 27712
mulS 1 5
law 28320
refl 27019
law 28322
subst 28319 27019 27580 28321 28323
subst 28318 27019 0 3202 28324
mp 28312 28316 28325
mp 191 28311 28326
intro 28327
+ 28270 27019
+ 28270 0
= 28329 28330
+ 1 27712
= 28332 3289
= 27712 0
imp 28333 28334
+ 1 9769
= 28336 13
= 9769 5
imp 28337 28338
all 28339
spec 46 27019 3202
spec 28340 0 28341
spec 28335 28270 28342
* 127 168
+ 28344 27712
= 28345 1
* 113 6
* 5761 168
= 28348 1
+ 28344 0
= 1 28350
add0 28270
law 28352
refl 28330
law 28354
subst 28351 28330 28270 28353 28355
= 1 28344
refl 28270
law 28358
subst 28357 28270 2512 3202 28359
subst 5793 28270 28330 28356 28360
= 28348 2089
refl 28347
law 28363
subst 28362 113 17 3202 28364
subst 28349 2512 28330 28361 28365
+ 5573 112
+ 64 28367
+ 1 28368
= 1 28348
* 3967 3254
* 9870 3929
= 28372 1
+ 1 64
+ 28374 28367
+ 26108 1
+ 5 5686
= 28376 28377
spec 22 64 9942
spec 28378 28367 28379
* 1 3254
* 112 3254
+ 28381 28382
* 5 3929
* 127 3929
+ 28384 28385
= 28386 1
+ 28374 28382
+ 26108 28385
= 28389 28376
= 28385 1
+ 112 5573
spec 9837 5573 9838
+ 5801 148
* 127 51
+ 28395 146
= 28396 1
+ 112 148
+ 127 146
= 28399 128
refl 28398
law 28401
subst 28400 148 5573 13169 28402
= 28396 13316
spec 53 112 3202
refl 28394
law 28406
subst 28404 5801 112 28405 28407
subst 28397 28398 28392 28403 28408
* 127 313
+ 28395 5819
= 28410 28411
spec 26183 51 26184
spec 28412 5 28413
subst 28391 28394 28392 28409 28414
subst 28391 28392 28367 28393 28415
refl 28388
law 28417
subst 28390 28382 28367 28416 28418
+ 1 28385
= 28386 28420
= 28384 1
+ 52 64
+ 10437 5265
= 28424 5676
refl 28423
law 28426
subst 28425 52 1 14999 28427
spec 23602 5 23603
subst 28422 28423 28374 28428 28429
refl 28383
law 28431
subst 28421 28381 28374 28430 28432
subst 28387 28388 28375 28419 28433
spec 9901 3254 9903
subst 28373 28383 28375 28434 28435
subst 28373 28375 28369 28380 28436
* 3967 6
* 9870 168
= 28439 9899
refl 28438
law 28441
subst 28440 6 3254 5850 28442
subst 28362 113 3967 9966 28364
subst 28349 28438 28371 28443 28444
subst 28349 28371 28369 28437 28445
subst 28370 28347 28369 28446 28364
+ 28367 28374
+ 10411 127
+ 28449 26108
= 28450 1
+ 64 112
+ 1 28452
+ 5573 28453
+ 5265 127
+ 5 28455
+ 10411 28456
= 28457 1
+ 5573 28452
+ 1 28459
+ 10411 28455
+ 5 28461
= 28462 8
+ 10411 5686
+ 5265 10414
= 28464 28465
spec 26288 64 26289
spec 28466 112 28467
refl 28460
law 28469
subst 28463 28459 28368 28468 28470
spec 26288 1 26289
spec 25338 28452 28472
subst 28458 28460 28369 28471 28473
+ 112 28374
+ 5573 28475
+ 127 26108
+ 10411 28477
= 28478 10414
= 28477 1
+ 112 64
+ 1 28481
+ 127 5265
+ 5 28483
= 28484 8
spec 9837 64 9838
refl 28482
law 28487
subst 28485 28481 28452 28486 28488
spec 3944 64 23911
subst 28480 28482 28453 28489 28490
refl 28476
law 28492
subst 28479 28475 28453 28491 28493
+ 28449 1
+ 10411 128
= 28495 28496
+ 16369 5
+ 28498 1
= 28499 26284
all 28500
spec 23 5573 3202
spec 28501 112 28502
spec 28497 28374 28503
subst 28451 28476 28454 28494 28504
subst 28451 28454 28369 28474 28505
+ 28367 27019
+ 28449 27712
= 28508 28495
= 27712 1
= 27712 59
subst 28511 6 3254 5850 28323
subst 28510 28381 28374 28430 28512
refl 28507
law 28514
subst 28509 27019 28374 28513 28515
= 28345 28332
= 28344 1
= 28344 5819
subst 28519 6 3254 5850 28359
subst 28518 28382 28367 28416 28520
refl 28329
law 28522
subst 28517 28270 28367 28521 28523
subst 28346 28507 28448 28516 28524
subst 28346 28448 28369 28506 28525
subst 28346 28369 28347 28447 28526
subst 28346 28347 28330 28366 28527
mp 28331 28343 28528
mp 28303 28328 28529
mp 14181 3202 28530
intro 28531
gen 28532
mp 116 3202 28533
intro 28534
dne 28535
intro 28536
intro 28537
gen 28538
gen 28539
gen 28540
mp 227 28302 28541
intro 28542
+ 5 193
= 28544 0
= 193 0
imp 28545 28546
imp 217 28547
all 28548
= 3289 0
imp 28550 1434
ind 217
mp 28551 28552 13435
= 9 0
nz 8
law 28555
s 18
= 28557 1
+ 17 6
= 1 28559
addS 5 1
law 28561
refl 28544
law 28563
subst 28560 28544 9 28562 28564
subst 28558 28544 0 3202 28565
mp 28554 28556 28566
intro 28567
dne 28568
intro 28569
intro 28570
gen 28571
mp 28549 28553 28572
gen 28573
mp 219 28543 28574
intro 28575
spec 20621 1 20622
mp 108 28577 3202
mp 187 28578 3202
mp 186 18518 28579
mp 204 28580 3202
mp 14740 18510 28581
intro 28582
dne 28583
intro 28584
intro 28585
gen 28586
gen 28587
mp 215 28576 28588
intro 28589
spec 1303 1 3202
= 14194 1
= 1 133
refl 135
law 28594
subst 28593 135 17 3202 28595
subst 2188 17 135 28596 4430
= 14194 128
+ 112 193
+ 127 6
= 1 28600
= 28600 1
+ 127 3254
= 28603 1
+ 51 5761
= 28605 313
refl 3940
law 28607
subst 28606 113 3967 9966 28608
+ 127 313
+ 51 128
= 28610 28611
spec 23903 51 23904
spec 28612 1 28613
subst 28604 3940 9868 28609 28614
= 28600 128
refl 28599
law 28617
subst 28616 193 313 25897 28618
subst 28602 3939 9868 28615 28619
subst 28601 28599 9868 28620 28618
+ 8551 5
= 28622 1
+ 8551 1
= 28624 28611
spec 3957 112 3958
spec 28625 1 28626
subst 28623 3940 9868 28609 28627
= 14194 13
refl 740
law 28630
subst 28629 380 3931 9852 28631
subst 28592 3952 9868 28628 28632
subst 28592 9868 28599 28621 28633
subst 28598 193 5 9668 28634
subst 28592 135 17 28597 28635
mp 1264 28591 28636
intro 28637
mp 1305 3202 28638
intro 28639
gen 28640
mp 196 13638 28641
intro 28642
dne 28643
mp 1267 3202 28644
intro 28645
= 112 113
= 1 3976
refl 3974
law 28649
subst 28648 3974 17 3980 28650
subst 28647 0 1 9591 28651
subst 9065 25 5 3202 28652
mp 37 3202 28653
intro 28654
dne 28655
mp 1267 3202 28656
intro 28657
mp 192 28646 28658
intro 28659
dne 28660
mp 1267 3202 28661
intro 28662
gen 28663
mp 107 3202 28664
intro 28665
dne 28666
intro 28667
intro 28668
gen 28669
gen 28670
mp 211 28590 28671
intro 28672
imp 238 14077
all 28674
imp 206 28675
all 28676
imp 97 89
imp 28678 13571
all 28679
ind 206
mp 97 3202 4432
intro 28682
dne 28683
intro 28684
gen 28685
mp 28680 28681 28686
spec 175 1 3202
spec 174 17 28688
spec 28265 1 3202
imp 710 9302
spec 175 17 3202
spec 28691 1 28692
mp 121 28693 3202
subst 3785 193 5 9668 28694
mp 1267 3202 28695
intro 28696
mp 369 28690 28697
mp 361 28689 28698
subst 27699 193 5 9668 28699
mp 13459 3202 28700
intro 28701
gen 28702
mp 196 13638 28703
intro 28704
dne 28705
mp 14077 3202 28706
intro 28707
spec 97 6 3202
subst 14143 0 1 9591 28709
mp 14077 3202 28710
intro 28711
mp 192 28708 28712
intro 28713
dne 28714
intro 28715
gen 28716
intro 28717
gen 28718
mp 28677 28687 28719
mp 207 28673 28720
intro 28721
imp 28546 89
= 6 193
imp 28724 89
all 28725
imp 28726 89
imp 28723 28727
imp 198 28728
all 28729
imp 1434 89
= 0 193
imp 28732 89
all 28733
imp 28734 89
imp 28731 28735
ind 198
mp 1434 3202 8994
intro 28738
dne 28739
intro 28740
mp 28736 28737 28741
= 193 193
spec 28725 1 3202
refl 193
law 28745
mp 28743 28744 28746
intro 28747
intro 28748
intro 28749
gen 28750
mp 28730 28742 28751
mp 199 28722 28752
intro 28753
spec 110 1 3202
spec 109 5 28755
subst 2207 5 1 3202 9581
mp 9588 28756 28757
mp 204 18519 28758
mp 14740 18510 28759
intro 28760
intro 28761
gen 28762
gen 28763
mp 190 28754 28764
intro 28765
nz 1
law 28767
= 28544 5836
+ 1 6
= 28770 3289
= 6 0
imp 28771 28772
+ 1 168
= 28774 13
= 168 5
imp 28775 28776
all 28777
spec 46 193 3202
spec 28778 0 28779
spec 28773 5 28780
= 28559 1
= 1 3974
refl 5836
law 28784
subst 28783 5836 5 5840 28785
subst 25857 5 5836 28786 3202
+ 17 3254
= 28788 1
+ 17 313
= 28790 25866
spec 23748 51 23749
spec 28791 1 28792
subst 28789 3955 25854 25864 28793
= 28559 25
subst 28795 193 313 25897 28564
subst 28782 9929 25854 28794 28796
subst 28782 25854 7 25876 28797
subst 28782 7 5836 28787 28798
mp 28769 28781 28799
mp 28546 28768 28800
mp 89 3202 28801
intro 28802
gen 28803
mp 179 3202 28804
intro 28805
dne 28806
intro 28807
gen 28808
mp 182 28766 28809
intro 28810
spec 9325 1 3202
= 5934 193
= 1 135
refl 25
law 28815
subst 28814 25 5 3202 28816
subst 2207 5 25 28817 9581
= 5934 1
+ 51 42
s 25
= 1 5935
= 5935 1
+ 42 51
+ 5 112
+ 28825 51
= 28826 1
+ 1 3929
spec 9930 17 9932
+ 1 3966
+ 5 3971
= 28831 8
refl 28830
law 28833
subst 28832 3966 3929 3970 28834
+ 28825 1
= 28836 23746
spec 22 17 9942
spec 28837 51 28838
subst 28827 28830 28828 28835 28839
subst 28827 28828 28820 28829 28840
s 42
= 1 28826
+ 42 0
s 28844
+ 28825 0
s 28846
= 28847 193
add0 42
law 28849
refl 28845
law 28851
subst 28848 28844 42 28850 28852
addS 42 0
law 28854
subst 28827 28845 28842 28853 28855
refl 28824
law 28857
subst 28843 28824 28842 28856 28858
= 5935 193
spec 3968 1 3969
refl 28821
law 28862
subst 28860 25 42 28861 28863
subst 28823 28842 28824 28859 28864
subst 28823 28824 28820 28841 28865
subst 28822 28821 28820 28866 28863
+ 3931 5
= 28868 1
+ 51 135
= 28870 313
refl 25866
law 28872
subst 28871 25 42 28861 28873
spec 3953 1 3959
subst 28869 25866 28820 28874 28875
= 5934 13
refl 169
law 28878
subst 28877 168 3929 3990 28879
subst 28819 25865 28820 28876 28880
subst 28819 28820 28821 28867 28881
subst 28813 25 5 28818 28882
mp 170 28812 28883
intro 28884
mp 9327 3202 28885
intro 28886
gen 28887
mp 107 3202 28888
intro 28889
dne 28890
intro 28891
gen 28892
gen 28893
mp 176 28811 28894
intro 28895
spec 130 1 3202
+ 113 5
= 28898 18
= 7174 113
= 5761 112
imp 28900 28901
= 2347 8
= 2346 5
imp 28903 28904
all 28905
spec 40 113 3202
spec 28906 17 28907
spec 28902 5 28908
+ 5761 17
= 28910 1
+ 1 28825
+ 133 5
= 1 28913
= 28913 1
+ 17 127
+ 28916 5
= 28917 1
+ 5 3967
spec 32 112 23764
+ 17 5761
= 28921 25
refl 23746
law 28923
subst 28922 113 3967 9966 28924
+ 28916 1
+ 17 128
= 28926 28927
spec 10419 112 10420
spec 28928 1 28929
subst 28918 23746 28919 28925 28930
subst 28918 28919 28912 28920 28931
= 28913 13
spec 9837 5 9838
refl 159
law 28935
subst 28933 135 28825 28934 28936
subst 28915 28836 28912 28932 28937
subst 28914 159 28912 28938 28936
+ 3967 5
+ 9870 17
= 28941 1
+ 1 135
+ 5 133
= 28944 8
refl 28943
law 28946
subst 28945 135 28825 28934 28947
spec 9941 5 9943
subst 28942 28943 28912 28948 28949
= 28910 42
refl 28898
law 28952
subst 28951 113 3967 9966 28953
subst 28911 28940 28912 28950 28954
subst 28911 28912 159 28939 28955
subst 28911 159 18 3202 28956
mp 28899 28909 28957
mp 114 28897 28958
intro 28959
mp 132 3202 28960
intro 28961
gen 28962
mp 162 3202 28963
intro 28964
dne 28965
intro 28966
gen 28967
gen 28968
gen 28969
mp 167 28896 28970
intro 28971
= 13247 146
imp 28973 89
all 28974
imp 28975 89
= 13259 13094
imp 28977 89
all 28978
imp 28979 89
+ 5573 5819
+ 13094 28981
= 28982 146
spec 28978 28981 3202
+ 10411 64
+ 13112 28985
= 28986 3263
= 1 6074
refl 553
law 28989
subst 28988 553 127 3202 28990
subst 8892 127 553 28991 9436
* 6074 5
+ 10411 28993
+ 13112 28994
* 6074 1
= 28995 28996
subst 9794 113 17 3202 9808
subst 2188 17 113 28998 4430
= 28995 1
+ 5573 16369
+ 9489 29001
+ 64 29002
* 553 113
* 6074 5761
= 1 29005
= 29005 1
* 8480 3967
+ 17 590
* 29009 9870
= 29010 1
+ 64 5573
+ 9489 16369
+ 29012 29013
+ 5265 10411
+ 12785 16386
+ 29015 29016
= 29017 1
+ 5573 29013
+ 64 29019
+ 10411 29016
+ 5265 29021
= 29022 5686
+ 10411 23432
+ 12785 10414
= 29024 29025
spec 26288 9489 26289
spec 29026 16369 29027
refl 29020
law 29029
subst 29023 29019 29002 29028 29030
+ 29015 1
= 29032 28465
spec 17968 5573 17969
spec 29033 29013 29034
subst 29018 29020 29003 29031 29035
* 5 3967
* 446 3967
+ 29037 29038
* 17 9870
* 590 9870
+ 29040 29041
= 29042 1
+ 29012 29038
+ 29015 29041
= 29045 29032
= 29041 1
+ 8894 13094
+ 9095 13112
= 29049 1
+ 9489 13094
+ 12785 13112
= 29052 23432
refl 29051
law 29054
subst 29053 13094 16369 16865 29055
+ 1 13112
= 29049 29057
refl 29048
law 29059
subst 29058 8894 9489 16909 29060
subst 29050 29051 29013 29056 29061
* 590 8
+ 9095 10709
= 29063 29064
spec 10910 1 10911
spec 29065 112 29066
subst 29047 29048 29013 29062 29067
refl 29044
law 29069
subst 29046 29038 29013 29068 29070
+ 1 29041
= 29042 29072
= 29040 1
+ 59 5573
+ 69 10411
= 29076 10440
refl 29075
law 29078
subst 29077 59 64 5589 29079
spec 72 112 17500
subst 29074 29075 29012 29080 29081
refl 29039
law 29083
subst 29073 29037 29012 29082 29084
subst 29043 29044 29014 29071 29085
* 29009 1
+ 70 10709
= 29087 29088
spec 10467 446 10468
spec 29089 3967 29090
subst 29011 29039 29014 29086 29091
subst 29011 29014 29003 29036 29092
* 8480 113
* 29009 5761
= 29095 29087
refl 29094
law 29097
subst 29096 113 3967 9966 29098
* 1 5761
= 29005 29100
spec 5254 5 5255
refl 29004
law 29103
subst 29101 553 8480 29102 29104
subst 29007 29094 29008 29099 29105
subst 29007 29008 29003 29093 29106
subst 29006 29004 29003 29107 29104
+ 9489 5573
+ 64 29109
+ 16369 29110
+ 12785 10411
+ 5265 29112
+ 16386 29113
= 29114 1
+ 16369 29109
+ 64 29116
+ 16386 29112
+ 5265 29118
= 29119 5686
= 29118 1
+ 16369 5573
+ 9489 29122
+ 16386 10411
+ 12785 29124
= 29125 23432
+ 16386 1
+ 1 16386
= 29127 29128
spec 15 16369 3202
spec 29129 5573 29130
refl 29123
law 29132
subst 29126 29122 29001 29131 29133
+ 16386 23432
+ 12785 29127
= 29135 29136
+ 10667 8
+ 10667 1
+ 5 29139
= 29138 29140
all 29141
spec 34 16369 3202
spec 29142 9489 29143
spec 29137 5573 29144
subst 29121 29123 29002 29134 29145
refl 29117
law 29147
subst 29120 29116 29002 29146 29148
+ 16386 5686
+ 5265 29127
= 29150 29151
spec 29142 64 29143
spec 29152 29109 29153
subst 29115 29117 29003 29149 29154
* 553 1
+ 5573 29156
+ 16369 29157
+ 16386 28994
= 29159 29127
= 28994 1
+ 64 9489
+ 5573 29162
+ 5265 12785
+ 10411 29164
= 29165 1
+ 5573 9489
+ 64 29167
+ 10411 12785
+ 5265 29169
= 29170 5686
spec 13164 9489 13165
refl 29168
law 29173
subst 29171 29167 29109 29172 29174
spec 28466 9489 28467
subst 29166 29168 29110 29175 29176
= 28994 10414
= 28993 1
* 8480 1
* 29009 5
= 29181 1
+ 59 8894
+ 69 9095
= 29184 1
+ 64 8894
+ 5265 9095
= 29187 5686
refl 29186
law 29189
subst 29188 8894 9489 16909 29190
= 29184 17514
refl 29183
law 29193
subst 29192 59 64 5589 29194
subst 29185 29186 29162 29191 29195
spec 29089 1 29090
subst 29182 29183 29162 29196 29197
= 28993 64
refl 29156
law 29200
subst 29199 553 8480 29102 29201
subst 29179 29180 29162 29198 29202
refl 29157
law 29204
subst 29178 29156 29162 29203 29205
subst 29161 29163 29110 29177 29206
refl 29158
law 29208
subst 29160 29157 29110 29207 29209
+ 1 28994
= 28995 29211
+ 13094 29157
refl 29213
law 29214
subst 29212 13094 16369 16865 29215
subst 29000 29158 29111 29210 29216
subst 29000 29111 29003 29155 29217
subst 29000 29003 29004 29108 29218
subst 28997 113 17 28999 29219
subst 28987 553 127 28992 29220
mp 28983 28984 29221
intro 29222
mp 28980 3202 29223
intro 29224
gen 29225
mp 116 3202 29226
intro 29227
dne 29228
mp 28976 3202 29229
intro 29230
gen 29231
mp 131 3202 29232
intro 29233
dne 29234
intro 29235
intro 29236
gen 29237
gen 29238
gen 29239
gen 29240
mp 158 28972 29241
intro 29242
+ 1177 1
= 29244 133
imp 29245 89
all 29246
imp 29247 89
+ 5920 1
= 29249 1177
imp 29250 89
all 29251
imp 29252 89
+ 1177 8
= 29254 133
spec 29251 8 3202
+ 5920 18
= 29257 3967
= 29257 6075
= 29257 1
+ 112 446
+ 5 29261
+ 1 29262
+ 553 113
+ 6074 5761
= 1 29265
= 29265 1
+ 8480 3967
+ 29009 9870
= 29269 1
+ 1 29261
+ 5 29271
spec 32 29261 23764
+ 446 3967
+ 5 29274
+ 590 9870
+ 17 29276
= 29277 25
= 29276 1
+ 1 1177
+ 5 5920
= 29281 8
spec 5254 112 5255
refl 29280
law 29284
subst 29282 1177 29261 29283 29285
spec 7223 1 7224
spec 8590 112 29287
subst 29279 29280 29271 29286 29288
refl 29275
law 29290
subst 29278 29274 29271 29289 29291
+ 29009 1
+ 17 1030
= 29293 29294
spec 10419 446 10420
spec 29295 3967 29296
subst 29270 29275 29272 29292 29297
subst 29270 29272 29263 29273 29298
+ 8480 113
+ 29009 5761
= 29301 29293
refl 29300
law 29303
subst 29302 113 3967 9966 29304
+ 1 5761
= 29265 29306
refl 29264
law 29308
subst 29307 553 8480 29102 29309
subst 29267 29300 29268 29305 29310
subst 29267 29268 29263 29299 29311
subst 29266 29264 29263 29312 29309
+ 29261 13
+ 127 590
+ 29315 10404
= 29316 1
+ 1 8480
+ 112 29318
+ 5 29009
+ 127 29320
= 29321 1
+ 112 8480
+ 1 29323
+ 127 29009
+ 5 29325
= 29326 8
+ 127 25
= 29328 28927
spec 23903 5 23904
spec 29329 446 29330
refl 29324
law 29332
subst 29327 29323 29262 29331 29333
spec 3944 8480 23911
subst 29322 29324 29263 29334 29335
+ 446 13
+ 112 29337
+ 590 10404
+ 127 29339
= 29340 128
= 29339 1
+ 1 553
+ 5 6074
= 29344 8
refl 29343
law 29346
subst 29345 553 8480 29102 29347
spec 8590 5 29287
subst 29342 29343 29318 29348 29349
refl 29338
law 29351
subst 29341 29337 29318 29350 29352
+ 29315 1
+ 127 1030
= 29354 29355
= 6001 23900
all 29357
spec 23 112 3202
spec 29358 446 29359
spec 29356 13 29360
subst 29317 29338 29319 29353 29361
subst 29317 29319 29263 29336 29362
+ 29261 8
+ 29315 18
= 29365 29354
refl 29364
law 29367
subst 29366 8 13 23706 29368
+ 1 18
= 29257 29370
refl 29254
law 29372
subst 29371 1177 29261 29283 29373
subst 29260 29364 29314 29369 29374
subst 29260 29314 29263 29363 29375
subst 29260 29263 29264 29313 29376
subst 29259 113 17 28999 29377
subst 29258 553 127 28992 29378
mp 29255 29256 29379
intro 29380
mp 29253 3202 29381
intro 29382
gen 29383
mp 116 3202 29384
intro 29385
dne 29386
mp 29248 3202 29387
intro 29388
gen 29389
mp 131 3202 29390
intro 29391
dne 29392
intro 29393
intro 29394
gen 29395
gen 29396
gen 29397
gen 29398
mp 145 29243 29399
intro 29400
= 3942 17
spec 9316 8 3202
+ 446 18
= 29404 1
= 29404 13
= 1 2346
subst 29407 5761 112 3202 21269
subst 8824 112 5761 29408 13872
+ 1 9870
+ 2346 5
= 1 29411
= 29411 1
+ 7151 5
= 29414 1
+ 5 8509
spec 32 127 23764
+ 17 553
= 29418 25
refl 3943
law 29420
subst 29419 128 8509 8514 29421
+ 7151 1
+ 17 2155
= 29423 29424
spec 10419 127 10420
spec 29425 1 29426
subst 29415 3943 29416 29422 29427
subst 29415 29416 29410 29417 29428
= 29411 13
spec 8512 5 8513
refl 7174
law 29432
subst 29430 5761 9870 29431 29433
subst 29413 9940 29410 29429 29434
subst 29412 7174 29410 29435 29433
+ 127 13
+ 446 10404
= 29438 1
+ 5 2346
= 29440 8
refl 29306
law 29442
subst 29441 5761 9870 29431 29443
spec 8591 1 8592
spec 23902 5 29445
subst 29439 29306 29410 29444 29446
= 29404 2155
refl 3942
law 29449
subst 29448 8 13 23706 29450
subst 29405 29437 29410 29447 29451
subst 29405 29410 7174 29436 29452
subst 29406 5761 112 29409 29453
subst 29405 113 17 28999 29454
mp 29402 29403 29455
intro 29456
mp 9318 3202 29457
intro 29458
gen 29459
mp 116 3202 29460
intro 29461
dne 29462
mp 3334 3202 29463
intro 29464
gen 29465
mp 116 3202 29466
intro 29467
dne 29468
intro 29469
intro 29470
gen 29471
gen 29472
gen 29473
mp 126 29401 29474
intro 29475
spec 106 0 3202
= 3974 1
subst 29478 5 1 3202 5840
mp 13425 29477 29479
intro 29480
intro 29481
gen 29482
gen 29483
mp 111 29476 29484
intro 29485
= 13167 193
spec 100 51 3202
= 1 6
subst 29489 193 313 25897 28746
subst 25885 313 193 29490 25883
mp 29487 29488 29491
intro 29492
gen 29493
mp 103 29486 29494
intro 29495
spec 95 1 3202
mp 3 29497 9014
intro 29498
gen 29499
mp 98 29496 29500
intro 29501
= 3289 1
spec 90 0 3202
mp 29503 29504 13431
intro 29505
gen 29506
mp 93 29502 29507
intro 29508
* 69 193
* 17 221
= 29510 29511
imp 84 29512
all 29513
* 5 13062
= 1496 29515
ind 84
* 69 0
= 29518 1
* 5 0
* 17 0
= 29521 70
= 1 29520
mul0 1
law 29524
refl 13062
law 29526
subst 29523 13062 0 29525 29527
refl 29520
law 29529
subst 29522 0 13062 29528 29530
= 1 29521
mul0 5
law 29533
subst 29532 29520 0 29534 29530
subst 8985 29520 29515 29531 29535
mul0 59
law 29537
subst 29519 0 29515 29536 29538
mp 29516 29517 29539
* 430 6
= 29541 1
+ 82 69
* 430 5
+ 29544 430
= 29545 1
+ 83 69
+ 26499 430
= 29548 1
+ 59 5
* 17 29550
+ 69 17
* 112 29552
= 29553 335
= 1 2512
mulS 5 1
law 29556
refl 221
law 29558
subst 29555 221 29550 29557 29559
refl 29551
law 29561
subst 29554 29550 221 29560 29562
= 1 29553
* 112 2174
+ 26499 335
= 29565 29566
spec 5822 59 5823
spec 29567 5 29568
subst 29564 29551 29547 29569 29562
subst 29549 29551 29511 29563 29570
= 29545 5808
refl 29543
law 29573
subst 29572 82 83 3202 29574
subst 29546 29547 29511 29571 29575
mulS 69 1
law 29577
subst 29542 29543 29511 29576 29578
intro 29579
gen 29580
mp 29514 29540 29581
gen 29582
gen 29583
mp 87 29509 29584
intro 29585
* 5768 5
= 29587 1
* 1 18
* 5 5768
= 29590 1
+ 5586 64
+ 5573 5265
= 29593 1
+ 70 64
+ 148 5265
= 29596 9647
spec 66 1 3202
spec 65 5 29598
refl 29595
law 29600
subst 29597 64 59 29599 29601
= 29593 5676
spec 65 17 29598
refl 29592
law 29605
subst 29603 5586 70 29604 29606
subst 29594 29595 77 29602 29607
* 5 113
+ 5573 59
= 29609 29610
spec 73 17 23588
spec 29611 5 29612
subst 29591 29592 77 29608 29613
* 5768 1
* 1 5768
= 29615 29616
spec 66 18 3202
spec 29617 1 29618
subst 29588 29589 77 29614 29619
gen 29620
gen 29621
gen 29622
mp 81 29586 29623
intro 29624
* 17 28544
+ 69 220
= 29626 29627
imp 72 29628
all 29629
* 5 3289
+ 59 29520
= 29631 29632
ind 72
* 17 5836
= 29635 1
= 69 1
+ 59 0
+ 69 0
= 29639 2174
refl 29638
law 29641
subst 29640 0 29520 29535 29642
= 1 29639
add0 59
law 29645
subst 29644 29638 59 29646 29642
subst 29637 29638 29632 29643 29647
= 29635 70
refl 29631
law 29650
subst 29649 3289 1 13431 29651
subst 29636 59 29632 29648 29652
mp 29633 29634 29653
* 112 28559
= 29655 1
* 17 9
* 112 28557
= 29658 1
+ 68 17
* 112 18
+ 29661 112
= 29662 1
+ 71 17
+ 430 148
+ 29665 112
= 29666 1
+ 70 17
+ 69 29668
+ 148 112
+ 430 29670
= 29671 2264
mulS 17 1
law 29673
subst 28271 220 29668 29674 28273
refl 29669
law 29676
subst 29672 29668 220 29675 29677
+ 29665 1
+ 430 9647
= 29679 29680
+ 9069 1
+ 2230 8
= 29682 29683
all 29684
spec 23 69 3202
spec 29685 70 29686
spec 29681 17 29687
subst 29667 29669 29627 29678 29688
= 29662 3967
refl 29660
law 29691
subst 29690 68 71 3202 29692
subst 29663 29664 29627 29689 29693
mulS 17 8
law 29695
subst 29659 29660 29627 29694 29696
= 29655 335
refl 29626
law 29699
subst 29698 28544 9 28562 29700
subst 29656 29657 29627 29697 29701
intro 29702
gen 29703
mp 29630 29654 29704
gen 29705
gen 29706
mp 75 29625 29707
intro 29708
= 221 27351
imp 65 29710
all 29711
= 13062 48
ind 65
= 29520 1
subst 29715 0 48 10547 29525
mp 29713 29714 29716
= 2512 1
= 29552 1
+ 64 5
= 1 20637
spec 62 1 3202
spec 61 5 29722
refl 27351
law 29724
subst 29721 27351 29720 29723 29725
= 29552 42
refl 29550
law 29728
subst 29727 59 64 3202 29729
subst 29719 29720 27351 29726 29730
subst 29718 29550 27351 29731 29557
intro 29732
gen 29733
mp 29712 29717 29734
gen 29735
mp 67 29709 29736
intro 29737
* 6 193
+ 221 193
= 29739 29740
imp 61 29741
all 29742
+ 13062 0
= 27469 29744
ind 61
= 27473 1
+ 29520 0
= 1 29748
add0 13062
law 29750
refl 29744
law 29752
subst 29749 29744 13062 29751 29753
subst 8985 13062 29744 29754 29528
subst 29747 0 29744 29755 27477
mp 29745 29746 29756
* 168 6
= 29758 1
+ 278 168
= 29760 1
+ 60 6
+ 69 5
+ 29763 168
= 29764 1
+ 60 5
s 29766
+ 29763 17
s 29768
= 29769 1
+ 29550 1
s 29771
+ 29552 5
s 29773
= 29774 1
+ 29550 193
+ 29552 6
= 29777 28770
refl 29776
law 29779
subst 29778 29550 221 29560 29780
= 1 29777
addS 29550 1
law 29783
subst 29782 29776 29772 29784 29780
subst 29775 29776 29740 29781 29785
= 29769 193
+ 29763 1
+ 2174 5
= 29788 29789
+ 523 1
+ 2264 5
= 29791 29792
all 29793
spec 29 59 3202
spec 29794 1 29795
spec 29790 5 29796
refl 29767
law 29798
subst 29787 29766 29771 29797 29799
subst 29770 29772 29740 29786 29800
addS 60 5
law 29802
subst 29765 29767 29740 29801 29803
= 29760 28774
subst 29805 58 60 3202 27591
subst 29761 29762 29740 29804 29806
mulS 6 1
law 29808
subst 29759 27589 29740 29807 29809
intro 29810
gen 29811
mp 29743 29757 29812
gen 29813
mp 63 29738 29814
intro 29815
* 51 193
= 29817 193
imp 56 29818
all 29819
* 51 0
= 29821 0
ind 56
mul0 51
law 29824
mp 29822 29823 29825
* 51 6
= 29827 1
+ 55 51
+ 244 51
= 29830 1
+ 55 0
s 29832
+ 244 0
s 29834
= 29835 1
s 55
= 245 193
refl 29837
law 29839
subst 29838 55 1 3202 29840
= 29835 193
add0 55
law 29843
refl 29833
law 29845
subst 29842 29832 55 29844 29846
subst 29836 29837 193 29841 29847
addS 55 0
law 29849
subst 29831 29833 193 29848 29850
mulS 51 1
law 29852
subst 29828 29829 193 29851 29853
intro 29854
gen 29855
mp 29820 29826 29856
mp 57 29816 29857
intro 29858
= 10437 1
+ 13062 1
+ 29520 5
= 29862 1
= 29862 13
refl 29861
law 29865
subst 29864 13062 0 29525 29866
subst 29863 2 1 9014 29867
mulS 1 0
law 29869
subst 29860 29861 1 29868 29870
gen 29871
mp 54 29859 29872
intro 29873
* 0 193
= 29875 0
imp 49 29876
all 29877
* 0 0
= 29879 0
ind 49
mul0 0
law 29882
mp 29880 29881 29883
* 0 6
= 29885 1
+ 48 0
+ 9016 0
= 29888 1
add0 48
law 29890
subst 29889 48 0 3202 29891
mulS 0 1
law 29893
subst 29886 29887 0 29892 29894
intro 29895
gen 29896
mp 29878 29884 29897
mp 50 29874 29898
intro 29899
= 113 25
imp 29901 14181
= 128 8
imp 29903 9084
all 29904
spec 40 17 3202
spec 29905 5 29906
spec 29902 1 29907
= 135 1
= 28825 1
spec 14 5 25882
subst 29910 13 8 29911 3202
subst 29909 42 8 29912 28861
mp 36 29908 29913
intro 29914
gen 29915
gen 29916
gen 29917
mp 47 29900 29918
intro 29919
+ 17 193
= 29921 28544
imp 29922 37
imp 38 29923
all 29924
= 5836 3289
imp 29926 104
ind 38
subst 29478 3289 1 13431 3202
subst 2247 5836 1 29929 28786
intro 29930
mp 29927 29928 29931
= 28821 9
inj 25 8
law 29934
+ 112 6
= 29936 1
subst 29937 28544 9 28562 3202
= 1 29936
addS 17 1
law 29940
refl 29921
law 29942
subst 29939 29921 28821 29941 29943
subst 28823 29921 9 29938 29944
mp 29933 29935 29945
mp 36 3202 29946
intro 29947
intro 29948
gen 29949
mp 29925 29932 29950
gen 29951
gen 29952
mp 41 29920 29953
intro 29954
+ 112 18
= 29956 1
+ 5768 5
= 29958 1
+ 10404 1
+ 10406 1
= 29961 24158
spec 10419 17 10420
spec 29962 1 29963
= 29958 13
refl 19
law 29966
subst 29965 18 10404 10480 29967
subst 29959 29960 31 29964 29968
= 1 29958
+ 5768 1
= 29971 24157
spec 7176 5 7177
spec 29972 1 29973
subst 29970 19 20 29974 29967
subst 29957 19 31 29969 29975
gen 29976
gen 29977
gen 29978
mp 35 29955 29979
intro 29980
+ 17 13
+ 135 17
= 1 29983
spec 7176 1 7177
spec 10418 5 29985
refl 26
law 29987
subst 29984 26 29982 29986 29988
= 29956 113
refl 20
law 29991
subst 29990 8 13 23706 29992
subst 29957 29982 26 29989 29993
subst 29959 20 26 29994 29974
gen 29995
gen 29996
gen 29997
mp 30 29981 29998
intro 29999
+ 18 193
+ 17 28544
= 30001 30002
imp 21 30003
all 30004
+ 8 0
+ 5 3289
= 30006 30007
ind 21
+ 18 0
= 30010 1
= 18 25
= 1 5836
refl 3289
law 30014
subst 30013 3289 1 13431 30015
subst 30012 1 3289 30016 14624
add0 8
law 30018
subst 30011 8 30007 30017 30019
mp 30008 30009 30020
+ 5768 6
= 30022 1
s 19
s 29958
= 30025 1
s 20
s 29956
= 30028 1
+ 17 9
+ 112 28557
= 30031 113
refl 30030
law 30033
subst 30032 9 28544 28565 30034
= 1 30031
addS 17 8
law 30037
subst 30036 30030 30027 30038 30034
subst 30029 30030 30002 30035 30039
= 30025 193
refl 30024
law 30042
subst 30041 19 20 3202 30043
subst 30026 30027 30002 30040 30044
addS 18 1
law 30046
subst 30023 30024 30002 30045 30047
intro 30048
gen 30049
mp 30005 30021 30050
gen 30051
gen 30052
mp 24 30000 30053
intro 30054
= 28544 25849
imp 14 30056
all 30057
= 3289 2
ind 14
= 1 18158
refl 2
law 30062
subst 30061 2 1 9014 30063
subst 13425 1 2 30064 13431
mp 30059 30060 30065
s 13
= 1 25852
spec 11 1 3202
spec 10 5 30069
subst 30068 25849 30067 30070 25899
= 28557 193
refl 9
law 30073
subst 30072 8 13 3202 30074
subst 28558 30067 25849 30071 30075
subst 28782 9 25849 30076 28562
intro 30077
gen 30078
mp 30058 30066 30079
gen 30080
mp 16 30055 30081
intro 30082
+ 6 193
s 28544
= 30084 30085
imp 10 30086
all 30087
+ 193 0
= 30089 25886
ind 10
+ 6 0
= 30092 1
subst 28724 1 3289 30016 28746
add0 193
law 30095
subst 30093 193 25886 30094 30096
mp 30090 30091 30097
+ 168 6
= 30099 1
s 7
s 25855
= 30102 1
s 9
s 28557
= 30105 193
refl 30104
law 30107
subst 30106 9 28544 28565 30108
= 30102 193
refl 30101
law 30111
subst 30110 7 9 3202 30112
subst 30103 30104 30085 30109 30113
addS 6 1
law 30115
subst 30100 30101 30085 30114 30116
intro 30117
gen 30118
mp 30088 30098 30119
gen 30120
mp 12 30083 30121
intro 30122
+ 0 193
= 30124 193
imp 3 30125
all 30126
+ 0 0
= 30128 0
ind 3
mp 30129 30130 14683
+ 0 6
= 30132 1
s 2
s 18158
= 30135 193
refl 30134
law 30137
subst 30136 2 1 3202 30138
addS 0 1
law 30140
subst 30133 30134 193 30139 30141
intro 30142
gen 30143
mp 30127 30131 30144
mp 4 30123 30145"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 4 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
