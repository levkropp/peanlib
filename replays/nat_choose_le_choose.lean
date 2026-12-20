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
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
s 9
+ 10 1
= 11 0
imp 12 5
all 13
imp 14 5
v n1
z
= 16 17
imp 15 18
= 2 9
imp 20 5
all 21
imp 22 5
v n6
+ 24 0
v n8
= 25 26
s 17
s 28
+ 29 1
* 28 16
s 31
= 30 32
imp 33 5
all 34
imp 35 5
* 1 32
+ 37 28
= 3 38
imp 39 5
all 40
imp 41 5
imp 42 5
imp 36 43
imp 44 5
s 3
+ 46 1
v n13
= 47 48
imp 49 5
all 50
imp 51 5
s 16
+ 53 1
* 46 0
s 55
= 54 56
imp 57 5
all 58
imp 59 5
v n4
* 1 56
+ 62 16
= 61 63
imp 64 5
all 65
imp 66 5
imp 67 5
imp 60 68
imp 69 5
* 46 16
s 71
+ 72 1
s 46
* 74 0
s 75
= 73 76
imp 77 5
all 78
imp 79 5
* 1 76
+ 81 71
= 61 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 80 87
imp 88 5
imp 70 89
imp 52 90
all 91
all 92
v n11
s 94
* 95 16
s 96
= 11 97
imp 98 5
all 99
imp 100 5
* 1 97
+ 102 9
= 3 103
imp 104 5
all 105
imp 106 5
imp 107 5
imp 101 108
imp 109 5
imp 110 5
imp 93 111
imp 112 5
imp 113 5
imp 45 114
imp 115 5
imp 116 5
all 117
imp 118 5
imp 119 5
all 120
imp 121 5
= 47 94
imp 123 5
all 124
imp 125 5
imp 126 90
all 127
all 128
s 61
+ 130 1
v n9
s 132
* 133 16
s 134
= 131 135
imp 136 5
all 137
imp 138 5
* 1 135
+ 140 61
= 3 141
imp 142 5
all 143
imp 144 5
imp 145 5
imp 139 146
imp 147 5
imp 148 5
imp 129 149
imp 150 5
imp 151 5
imp 45 152
imp 153 5
imp 154 5
all 155
imp 156 5
imp 157 5
all 158
imp 159 5
= 47 26
imp 161 5
all 162
imp 163 5
imp 164 90
all 165
all 166
s 0
+ 168 1
s 24
* 170 16
s 171
= 169 172
imp 173 5
all 174
imp 175 5
* 1 172
+ 177 0
= 3 178
imp 179 5
all 180
imp 181 5
imp 182 5
imp 176 183
imp 184 5
imp 185 5
imp 167 186
imp 187 5
imp 188 5
imp 45 189
imp 190 5
imp 191 5
all 192
imp 193 5
imp 194 5
all 195
imp 196 5
* 16 1
* 198 9
= 199 3
imp 200 5
imp 197 201
imp 202 5
imp 203 5
imp 160 204
imp 205 5
imp 206 5
imp 122 207
imp 208 5
imp 209 5
imp 27 210
imp 211 5
imp 212 5
all 213
imp 214 5
imp 215 5
all 216
imp 217 5
imp 218 5
all 219
imp 220 5
imp 221 5
all 222
imp 223 5
imp 23 224
imp 225 5
imp 19 226
imp 227 5
= 131 0
imp 229 5
all 230
imp 231 5
= 1 17
imp 232 233
= 2 61
imp 235 5
all 236
imp 237 5
v n7
= 25 239
v n12
= 47 241
imp 242 5
all 243
imp 244 5
imp 245 90
all 246
all 247
v n10
s 249
* 250 16
s 251
= 11 252
imp 253 5
all 254
imp 255 5
* 1 252
+ 257 9
= 3 258
imp 259 5
all 260
imp 261 5
imp 262 5
imp 256 263
imp 264 5
imp 265 5
imp 248 266
imp 267 5
imp 268 5
imp 45 269
imp 270 5
imp 271 5
all 272
imp 273 5
imp 274 5
all 275
imp 276 5
* 198 61
= 278 3
imp 279 5
imp 197 280
imp 281 5
imp 282 5
imp 160 283
imp 284 5
imp 285 5
imp 277 286
imp 287 5
imp 288 5
imp 240 289
imp 290 5
imp 291 5
all 292
imp 293 5
imp 294 5
all 295
imp 296 5
imp 297 5
all 298
imp 299 5
imp 300 5
all 301
imp 302 5
imp 238 303
imp 304 5
imp 234 305
imp 306 5
+ 3 1
= 308 16
imp 309 5
all 310
imp 311 5
imp 307 312
imp 228 313
all 314
all 315
imp 8 316
all 317
all 318
all 319"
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
+ 446 1
= 2203 127
imp 2204 89
all 2205
hyp
+ 590 5
s 2208
+ 2209 1
= 2210 127
imp 2211 89
all 2212
imp 2213 89
imp 2214 1306
= 128 2208
imp 2216 89
all 2217
imp 2218 89
+ 798 127
= 1639 2220
+ 1076 798
= 169 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 297
all 2227
all 2228
+ 1084 597
s 2230
* 2231 5
s 2232
= 1046 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 446
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
imp 2246 89
imp 2229 2247
imp 2248 89
imp 2249 89
imp 258 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 1702
imp 2259 89
imp 2260 89
imp 2221 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2219 2275
imp 2276 89
imp 2215 2277
imp 2278 89
+ 597 17
s 2280
+ 2281 1
= 2282 446
imp 2283 89
all 2284
imp 2285 89
imp 2286 191
= 2203 2280
imp 2288 89
all 2289
imp 2290 89
+ 765 112
+ 1036 446
= 2292 2293
+ 1038 1036
= 169 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 297
all 2300
all 2301
+ 1047 765
s 2303
* 2304 5
s 2305
= 1046 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 446
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 89
imp 2302 2320
imp 2321 89
imp 2322 89
imp 258 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
= 637 1650
imp 2332 89
all 2333
imp 2334 89
+ 1655 127
= 17 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
imp 2343 89
imp 1647 2344
imp 2345 89
imp 2346 89
imp 258 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 1272
imp 2356 89
imp 2357 89
imp 2331 2358
imp 2359 89
imp 2360 89
imp 2294 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2291 2375
imp 2376 89
imp 2287 2377
imp 2378 89
imp 2379 710
+ 765 17
s 2381
+ 2382 1
= 2383 590
imp 2384 89
all 2385
imp 2386 89
imp 2387 191
= 1030 2381
imp 2389 89
all 2390
imp 2391 89
+ 1179 446
= 1035 2393
v n16
+ 2395 1036
= 169 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 297
all 2401
all 2402
+ 1076 765
s 2404
* 2405 5
s 2406
= 1046 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 446
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
imp 2403 2421
imp 2422 89
imp 2423 89
imp 258 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 1112 1272
imp 2433 89
imp 2434 89
imp 2432 2435
imp 2436 89
imp 2437 89
imp 2394 2438
imp 2439 89
imp 2440 89
all 2441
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
imp 2392 2452
imp 2453 89
imp 2388 2454
imp 2455 89
= 2203 5
imp 2457 89
all 2458
imp 2459 89
imp 2456 2460
all 2461
+ 848 1
= 2463 127
imp 2464 89
all 2465
imp 2466 89
imp 2467 2043
= 128 590
imp 2469 89
all 2470
imp 2471 89
= 1639 798
= 1046 1087
imp 2474 89
all 2475
imp 2476 89
+ 1092 446
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 89
imp 1083 2486
imp 2487 89
imp 2488 89
imp 258 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 1699 2050
imp 2498 89
imp 2499 89
imp 2497 2500
imp 2501 89
imp 2502 89
imp 2473 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2472 2517
imp 2518 89
imp 2468 2519
imp 2520 89
= 1023 446
imp 2522 89
all 2523
imp 2524 89
imp 2525 191
= 2203 597
imp 2527 89
all 2528
imp 2529 89
= 2292 1036
imp 1075 2358
imp 2532 89
imp 2533 89
imp 2531 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2530 2548
imp 2549 89
imp 2526 2550
imp 2551 89
+ 798 17
s 2553
+ 2554 1
= 2555 597
imp 2556 89
all 2557
imp 2558 89
imp 2559 191
+ 597 1
= 2561 2553
imp 2562 89
all 2563
imp 2564 89
+ 1036 112
+ 1084 446
= 2566 2567
v n17
+ 2569 1036
= 169 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 297
all 2575
all 2576
+ 1038 765
s 2578
* 2579 5
s 2580
= 1046 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 446
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
imp 2594 89
imp 2577 2595
imp 2596 89
imp 2597 89
imp 258 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
= 637 1050
imp 2607 89
all 2608
imp 2609 89
+ 1055 127
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 2618 89
imp 1045 2619
imp 2620 89
imp 2621 89
imp 258 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 1272
imp 2631 89
imp 2632 89
imp 2606 2633
imp 2634 89
imp 2635 89
imp 2568 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2565 2650
imp 2651 89
imp 2560 2652
imp 2653 89
imp 2654 121
all 2655
all 2656
imp 2552 2657
+ 1222 1
= 2659 17
imp 2660 89
all 2661
imp 2662 89
imp 2663 191
= 25 765
imp 2665 89
all 2666
imp 2667 89
= 1177 1179
= 169 2395
imp 2670 89
all 2671
imp 2672 89
imp 2673 297
all 2674
all 2675
s 1076
* 2677 5
s 2678
= 1046 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 446
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 89
imp 2676 2693
imp 2694 89
imp 2695 89
imp 258 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 1275
imp 2705 89
imp 2706 89
imp 2669 2707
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
imp 2668 2721
imp 2722 89
imp 2664 2723
imp 2724 89
+ 1036 17
s 2726
+ 2727 1
= 2728 127
imp 2729 89
all 2730
imp 2731 89
imp 2732 191
= 128 2726
imp 2734 89
all 2735
imp 2736 89
+ 1047 446
= 1639 2738
v n18
+ 2740 1036
= 169 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 297
all 2746
all 2747
+ 2395 765
s 2749
* 2750 5
s 2751
= 1046 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 446
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2748 2766
imp 2767 89
imp 2768 89
imp 258 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 2174
imp 2778 89
imp 2779 89
imp 2739 2780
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
imp 2791 89
all 2792
imp 2793 89
imp 2737 2794
imp 2795 89
imp 2733 2796
imp 2797 89
imp 2798 121
all 2799
all 2800
imp 2725 2801
all 2802
spec 2201 446 2207
spec 2803 112 2804
spec 2658 17 2805
mp 2521 2806 2207
spec 2462 1 2807
spec 2380 5 2808
= 7 446
imp 2810 89
all 2811
imp 2812 89
imp 2813 2043
= 2292 127
imp 2355 2050
imp 2816 89
imp 2817 89
imp 1572 2818
imp 2819 89
imp 2820 89
imp 2815 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2460 2835
imp 2836 89
imp 2814 2837
imp 2838 89
= 1 2208
refl 2203
law 2841
subst 2840 2203 127 2207 2842
subst 2839 127 2203 2843 2207
mp 2279 2809 2844
mp 117 2207 2845
intro 2846
gen 2847
mp 2206 2207 2848
intro 2849
dne 2850
intro 2851
intro 2852
gen 2853
gen 2854
intro 2855
gen 2856
gen 2857
gen 2858
intro 2859
+ 446 168
s 2861
+ 2862 1
= 2863 127
imp 2864 89
all 2865
imp 2866 89
imp 2867 191
= 128 2861
imp 2869 89
all 2870
imp 2871 89
+ 765 638
= 1639 2873
+ 1047 1321
= 169 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 297
all 2880
all 2881
+ 1179 1222
s 2883
* 2884 5
s 2885
= 1046 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 446
= 17 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
imp 2899 89
imp 2882 2900
imp 2901 89
imp 2902 89
imp 258 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 2174
imp 2912 89
imp 2913 89
imp 2874 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2872 2928
imp 2929 89
imp 2868 2930
imp 2931 89
imp 2932 121
all 2933
imp 2197 2934
all 2935
+ 127 0
s 2937
+ 2938 1
= 2939 112
imp 2940 89
all 2941
imp 2942 89
imp 2943 191
= 113 2937
imp 2945 89
all 2946
imp 2947 89
+ 597 0
= 1312 2949
+ 1084 0
= 169 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 297
all 2956
all 2957
+ 1036 0
s 2959
* 2960 5
s 2961
= 1046 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 446
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 89
imp 2958 2976
imp 2977 89
imp 2978 89
imp 258 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 1406
imp 2988 89
imp 2989 89
imp 2950 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2948 3004
imp 3005 89
imp 2944 3006
imp 3007 89
imp 3008 108
all 3009
ind 2197
= 17 1
imp 3012 121
spec 110 5 2207
spec 3013 1 3014
imp 1633 2043
imp 1675 2500
imp 3017 89
imp 3018 89
imp 1640 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 1638 3033
imp 3034 89
imp 3016 3035
imp 3036 89
imp 1633 191
imp 1675 2174
imp 3039 89
imp 3040 89
imp 1640 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 1638 3055
imp 3056 89
imp 3038 3057
imp 3058 89
imp 3059 3012
imp 3037 3060
= 2463 446
imp 3062 89
all 3063
imp 3064 89
imp 3065 1306
= 2203 590
imp 3067 89
all 3068
imp 3069 89
= 2292 798
imp 2355 1378
imp 3072 89
imp 3073 89
imp 2497 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3070 3091
imp 3092 89
imp 3066 3093
imp 3094 89
imp 3065 191
imp 2497 2358
imp 3097 89
imp 3098 89
imp 3071 3099
imp 3100 89
imp 3101 89
all 3102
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
imp 3070 3113
imp 3114 89
imp 3096 3115
imp 3116 89
imp 3117 104
imp 3095 3118
all 3119
= 1023 112
imp 3121 89
all 3122
imp 3123 89
imp 3124 1306
= 113 597
imp 3126 89
all 3127
imp 3128 89
= 1312 1036
imp 1075 1381
imp 3131 89
imp 3132 89
imp 3130 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3129 3147
imp 3148 89
imp 3125 3149
imp 3150 89
imp 3124 191
imp 1075 1406
imp 3153 89
imp 3154 89
imp 3130 3155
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
imp 3129 3169
imp 3170 89
imp 3152 3171
imp 3172 89
imp 3173 104
imp 3151 3174
all 3175
all 3176
spec 1432 112 2207
spec 3177 17 3178
spec 3120 5 3179
spec 3061 1 3180
mp 1402 3181 2207
= 7 127
imp 3183 89
all 3184
imp 3185 89
imp 3186 1306
= 1639 127
imp 1572 1702
imp 3189 89
imp 3190 89
imp 3188 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 710 3205
imp 3206 89
imp 3187 3207
imp 3208 89
+ 112 0
add0 112
law 3211
subst 3209 3210 112 3212 2207
mp 1427 3182 3213
mp 104 3015 3214
intro 3215
gen 3216
mp 3010 3011 3217
s 1312
+ 3219 1
= 3220 446
imp 3221 89
all 3222
imp 3223 89
imp 3224 191
= 2203 1312
imp 3226 89
all 3227
imp 3228 89
+ 798 590
= 2292 3230
+ 1076 1179
= 169 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 297
all 3237
all 3238
+ 1084 798
s 3240
* 3241 5
s 3242
= 1046 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 446
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
imp 3256 89
imp 3239 3257
imp 3258 89
imp 3259 89
imp 258 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 2358
imp 3269 89
imp 3270 89
imp 3231 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3229 3285
imp 3286 89
imp 3225 3287
imp 3288 89
imp 3289 89
all 3290
+ 597 127
s 3292
+ 3293 1
= 3294 17
imp 3295 89
all 3296
imp 3297 89
imp 3298 191
= 25 3292
imp 3300 89
all 3301
imp 3302 89
+ 1036 597
= 1177 3304
+ 1038 1084
= 169 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 297
all 3311
all 3312
s 2135
* 3314 5
s 3315
= 1046 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 446
= 17 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
imp 3329 89
imp 3313 3330
imp 3331 89
imp 3332 89
imp 258 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 1275
imp 3342 89
imp 3343 89
imp 3305 3344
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
imp 3303 3358
imp 3359 89
imp 3299 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
+ 127 5
spec 2041 3366 2207
spec 3365 112 3367
= 128 17
imp 3369 89
all 3370
imp 3371 89
= 2203 17
imp 3373 89
all 3374
imp 3375 89
imp 108 2460
imp 3376 3377
= 1030 17
imp 3379 89
all 3380
imp 3381 89
= 1030 5
imp 3383 89
all 3384
imp 3385 89
imp 108 3386
imp 3382 3387
all 3388
spec 125 112 2207
spec 3389 1 3390
spec 3378 5 3391
= 3294 590
imp 3393 89
all 3394
imp 3395 89
imp 3396 191
= 1030 3292
imp 3398 89
all 3399
imp 3400 89
= 1035 3304
imp 3341 2435
imp 3403 89
imp 3404 89
imp 3402 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3401 3419
imp 3420 89
imp 3397 3421
imp 3422 89
imp 3423 2460
spec 3424 1 2207
mp 3289 3425 2207
mp 710 3392 3426
s 3219
+ 3428 1
= 3429 446
imp 3430 89
all 3431
imp 3432 89
imp 3433 1306
= 2203 3219
imp 3435 89
all 3436
imp 3437 89
s 3230
= 2292 3439
s 3232
= 169 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 297
all 3446
all 3447
s 3241
* 3449 5
s 3450
= 1046 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 446
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
imp 3464 89
imp 3448 3465
imp 3466 89
imp 3467 89
imp 258 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 3074
imp 3477 89
imp 3478 89
imp 3440 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3438 3493
imp 3494 89
imp 3434 3495
imp 3496 89
imp 3396 1306
imp 1112 1378
imp 3499 89
imp 3500 89
imp 3341 3501
imp 3502 89
imp 3503 89
imp 3402 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3401 3518
imp 3519 89
imp 3498 3520
imp 3521 89
s 3293
+ 3523 1
= 3524 590
imp 3525 89
all 3526
imp 3527 89
imp 3528 191
= 1030 3293
imp 3530 89
all 3531
imp 3532 89
s 3304
= 1035 3534
s 3306
= 169 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 297
all 3541
all 3542
s 3314
* 3544 5
s 3545
= 1046 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 446
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 89
imp 3543 3560
imp 3561 89
imp 3562 89
imp 258 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 2435
imp 3572 89
imp 3573 89
imp 3535 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3533 3588
imp 3589 89
imp 3529 3590
imp 3591 89
imp 3592 108
imp 3522 3593
s 2133
+ 3595 1
= 3596 597
imp 3597 89
all 3598
imp 3599 89
imp 3600 1306
= 2561 2133
imp 3602 89
all 3603
imp 3604 89
= 2566 2143
+ 2395 1047
= 169 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 297
all 3612
all 3613
* 3441 5
s 3615
= 1046 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 446
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 89
imp 3614 3630
imp 3631 89
imp 3632 89
imp 258 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 2630 1378
imp 3642 89
imp 3643 89
imp 3641 3644
imp 3645 89
imp 3646 89
imp 3606 3647
imp 3648 89
imp 3649 89
all 3650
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
imp 3605 3661
imp 3662 89
imp 3601 3663
imp 3664 89
s 3595
+ 3666 1
= 3667 597
imp 3668 89
all 3669
imp 3670 89
imp 3671 191
= 2561 3595
imp 3673 89
all 3674
imp 3675 89
= 2566 2144
s 3607
= 169 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 297
all 3683
all 3684
s 3441
* 3686 5
s 3687
= 1046 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 446
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
imp 3701 89
imp 3685 3702
imp 3703 89
imp 3704 89
imp 258 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 2633
imp 3714 89
imp 3715 89
imp 3677 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3676 3730
imp 3731 89
imp 3672 3732
imp 3733 89
imp 3734 108
imp 3665 3735
all 3736
+ 3439 1
= 3738 112
imp 3739 89
all 3740
imp 3741 89
imp 3742 1306
= 113 3230
imp 3744 89
all 3745
imp 3746 89
= 1312 3240
+ 2569 1076
= 169 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 297
all 3754
all 3755
* 3536 5
s 3757
= 1046 3758
imp 3759 89
all 3760
imp 3761 89
* 1 3758
+ 3763 446
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3762 3769
imp 3770 89
imp 3771 89
imp 3756 3772
imp 3773 89
imp 3774 89
imp 258 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 1381
imp 3784 89
imp 3785 89
imp 3748 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3747 3800
imp 3801 89
imp 3743 3802
imp 3803 89
s 3439
+ 3805 1
= 3806 112
imp 3807 89
all 3808
imp 3809 89
imp 3810 191
= 113 3439
imp 3812 89
all 3813
imp 3814 89
= 1312 3241
s 3749
= 169 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 297
all 3822
all 3823
s 3536
* 3825 5
s 3826
= 1046 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 446
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
imp 3840 89
imp 3824 3841
imp 3842 89
imp 3843 89
imp 258 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 1406
imp 3853 89
imp 3854 89
imp 3816 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3815 3869
imp 3870 89
imp 3811 3871
imp 3872 89
imp 3873 108
imp 3804 3874
all 3875
all 3876
spec 2119 2121 2207
spec 3877 127 3878
spec 3737 1 3879
spec 3594 5 3880
mp 3289 3881 2207
= 7 590
imp 3883 89
all 3884
imp 3885 89
imp 3886 2043
= 1035 127
imp 1112 2050
imp 3889 89
imp 3890 89
imp 1572 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3386 3908
imp 3909 89
imp 3887 3910
imp 3911 89
+ 590 380
= 3913 1
+ 17 446
+ 51 3915
= 1 3219
= 3219 1
+ 3915 51
+ 112 590
+ 3920 51
= 3921 1
+ 51 446
+ 17 3923
+ 112 313
+ 51 113
= 3925 3926
+ 127 8
+ 5 128
= 3928 3929
all 3930
spec 34 17 2207
spec 3931 51 3932
spec 3927 446 3933
+ 446 51
+ 17 3935
+ 590 51
+ 112 3937
= 3938 113
+ 1 590
= 1030 3940
spec 15 446 2207
spec 3941 51 3942
refl 3936
law 3944
subst 3939 3935 3923 3943 3945
+ 3920 1
+ 112 1030
= 3947 3948
+ 3366 1
= 3950 3928
all 3951
spec 23 17 2207
spec 3952 446 3953
spec 3949 51 3954
subst 3922 3936 3924 3946 3955
subst 3922 3924 3916 3934 3956
s 3915
= 1 3921
+ 3915 0
s 3960
+ 3920 0
s 3962
= 3963 193
add0 3915
law 3965
refl 3961
law 3967
subst 3964 3960 3915 3966 3968
addS 3915 0
law 3970
subst 3922 3961 3958 3969 3971
refl 3919
law 3973
subst 3959 3919 3958 3972 3974
= 3219 193
spec 3941 17 3942
refl 2122
law 3978
subst 3976 2121 3915 3977 3979
subst 3918 3958 3919 3975 3980
subst 3918 3919 3916 3957 3981
subst 3917 2122 3916 3982 3979
+ 51 17
+ 446 3984
+ 51 112
+ 590 3986
= 3987 1
+ 51 2121
+ 51 1312
= 3990 313
refl 3989
law 3992
subst 3991 2121 3915 3977 3993
+ 590 313
+ 51 1030
= 3995 3996
+ 597 8
+ 5 2561
= 3998 3999
all 4000
spec 34 446 2207
spec 4001 51 4002
spec 3997 17 4003
subst 3988 3989 3916 3994 4004
= 3913 1030
= 380 1
+ 17 51
+ 1 112
= 113 4009
spec 15 17 2207
spec 4010 51 4011
+ 112 51
= 1 4013
= 4013 1
+ 17 0
s 4016
s 3210
= 4018 193
add0 17
law 4020
refl 4017
law 4022
subst 4019 4016 17 4021 4023
addS 17 0
law 4025
subst 4015 4017 168 4024 4026
refl 4008
law 4028
subst 4014 4008 168 4027 4029
subst 4007 4008 3984 4012 4030
refl 2861
law 4032
subst 4006 168 3984 4031 4033
subst 3914 3985 3916 4005 4034
subst 3914 3916 2122 3983 4035
subst 3912 2861 2122 4036 2207
mp 3497 3882 4037
mp 204 3427 4038
mp 3372 2207 4039
intro 4040
gen 4041
mp 3291 3368 4042
intro 4043
dne 4044
intro 4045
gen 4046
intro 4047
gen 4048
mp 2936 3218 4049
intro 4050
gen 4051
gen 4052
gen 4053
mp 2202 2860 4054
intro 4055
imp 2043 89
= 112 193
imp 4058 89
all 4059
spec 198 17 2207
mp 4057 4061 2207
= 2463 17
imp 4063 89
all 4064
imp 4065 89
imp 4066 191
= 25 590
imp 4068 89
all 4069
imp 4070 89
= 1177 798
imp 2497 1275
imp 4073 89
imp 4074 89
imp 4072 4075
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
imp 4071 4089
imp 4090 89
imp 4067 4091
imp 4092 89
imp 4093 89
all 4094
= 1023 17
imp 4096 89
all 4097
imp 4098 89
imp 4099 191
= 25 597
imp 4101 89
all 4102
imp 4103 89
= 1177 1036
imp 1075 1275
imp 4106 89
imp 4107 89
imp 4105 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4104 4122
imp 4123 89
imp 4100 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
spec 2041 127 2207
spec 4129 1 4130
spec 130 1 2207
= 3366 1
= 1 112
= 2463 168
imp 4135 89
all 4136
imp 4137 89
= 112 0
imp 4138 4139
+ 638 112
= 4141 798
= 169 1321
imp 4143 89
all 4144
imp 4145 89
imp 4146 297
all 4147
all 4148
s 1222
* 4150 5
s 4151
= 637 4152
imp 4153 89
all 4154
imp 4155 89
* 1 4152
+ 4157 127
= 17 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4156 4163
imp 4164 89
imp 4165 89
imp 4149 4166
imp 4167 89
imp 4168 89
imp 258 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
* 59 597
= 4178 17
imp 4179 89
imp 1146 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 4185 89
imp 2497 4186
imp 4187 89
imp 4188 89
imp 4142 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 758 4203
imp 4204 89
imp 4140 4205
imp 4206 89
s 848
+ 4208 1
= 4209 168
imp 4210 89
all 4211
imp 4212 89
imp 4213 2043
= 4141 1187
= 169 2677
imp 4216 89
all 4217
imp 4218 89
imp 4219 297
all 4220
all 4221
s 1085
* 4223 5
s 4224
= 1046 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 446
= 17 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
imp 4238 89
imp 4222 4239
imp 4240 89
imp 4241 89
imp 258 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4177 2050
imp 4251 89
imp 4252 89
imp 4250 4253
imp 4254 89
imp 4255 89
imp 4215 4256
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
imp 852 4270
imp 4271 89
imp 4214 4272
imp 4273 89
s 1022
+ 4275 1
= 4276 380
imp 4277 89
all 4278
imp 4279 89
imp 4280 4139
= 740 1022
imp 4282 89
all 4283
imp 4284 89
= 1912 1321
s 1038
= 169 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 297
all 4292
all 4293
s 1048
* 4295 5
s 4296
= 1046 4297
imp 4298 89
all 4299
imp 4300 89
* 1 4297
+ 4302 446
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4301 4308
imp 4309 89
imp 4310 89
imp 4294 4311
imp 4312 89
imp 4313 89
imp 258 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 1948 4183
imp 4323 89
imp 4324 89
imp 4322 4325
imp 4326 89
imp 4327 89
imp 4286 4328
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
imp 4339 89
all 4340
imp 4341 89
imp 4285 4342
imp 4343 89
imp 4281 4344
imp 4345 89
= 1023 380
imp 4347 89
all 4348
imp 4349 89
imp 4350 191
= 740 597
imp 4352 89
all 4353
imp 4354 89
= 1912 1036
imp 1075 1951
imp 4357 89
imp 4358 89
imp 4356 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4355 4373
imp 4374 89
imp 4351 4375
imp 4376 89
= 112 8
imp 4377 4378
imp 3151 4379
imp 4346 4380
+ 4150 1
= 4382 636
imp 4383 89
all 4384
imp 4385 89
imp 4386 1028
= 637 1222
imp 4388 89
all 4389
imp 4390 89
= 1733 1648
s 2395
= 169 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 297
all 4398
all 4399
s 2677
* 4401 5
s 4402
= 1046 4403
imp 4404 89
all 4405
imp 4406 89
* 1 4403
+ 4408 446
= 17 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4407 4414
imp 4415 89
imp 4416 89
imp 4400 4417
imp 4418 89
imp 4419 89
imp 258 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 1769 1152
imp 4429 89
imp 4430 89
imp 4428 4431
imp 4432 89
imp 4433 89
imp 4392 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4391 4448
imp 4449 89
imp 4387 4450
imp 4451 89
= 2659 127
imp 4453 89
all 4454
imp 4455 89
imp 4456 1306
= 128 765
imp 4458 89
all 4459
imp 4460 89
= 1639 1179
imp 2704 1702
imp 4463 89
imp 4464 89
imp 4462 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4461 4479
imp 4480 89
imp 4457 4481
imp 4482 89
= 2659 636
imp 4484 89
all 4485
imp 4486 89
imp 4487 191
= 637 765
imp 4489 89
all 4490
imp 4491 89
= 1733 1179
imp 2704 1772
imp 4494 89
imp 4495 89
imp 4493 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4492 4510
imp 4511 89
imp 4488 4512
imp 4513 89
= 127 8
imp 4514 4515
imp 4483 4516
imp 4452 4517
all 4518
+ 1921 1
= 4520 638
imp 4521 89
all 4522
imp 4523 89
imp 4524 2043
= 1046 1187
imp 4526 89
all 4527
imp 4528 89
+ 1222 112
= 4530 1085
s 2569
= 169 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 297
all 4537
all 4538
s 4287
* 4540 5
s 4541
= 1046 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 446
= 17 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 4555 89
imp 4539 4556
imp 4557 89
imp 4558 89
imp 258 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
= 637 1811
imp 4568 89
all 4569
imp 4570 89
+ 1816 127
= 17 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 4579 89
imp 1808 4580
imp 4581 89
imp 4582 89
imp 258 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 2050
imp 4592 89
imp 4593 89
imp 4567 4594
imp 4595 89
imp 4596 89
imp 4531 4597
imp 4598 89
imp 4599 89
all 4600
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
imp 4529 4611
imp 4612 89
imp 4525 4613
imp 4614 89
+ 1187 1
= 4616 446
imp 4617 89
all 4618
imp 4619 89
imp 4620 1306
= 2203 798
imp 4622 89
all 4623
imp 4624 89
= 2292 1084
= 169 2569
imp 4627 89
all 4628
imp 4629 89
imp 4630 297
all 4631
all 4632
* 4287 5
s 4634
= 1046 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 446
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4633 4649
imp 4650 89
imp 4651 89
imp 258 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 3074
imp 4661 89
imp 4662 89
imp 4626 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4625 4677
imp 4678 89
imp 4621 4679
imp 4680 89
= 4616 638
imp 4682 89
all 4683
imp 4684 89
imp 4685 191
= 1046 798
imp 4687 89
all 4688
imp 4689 89
= 4530 1084
imp 4591 1272
imp 4692 89
imp 4693 89
imp 4660 4694
imp 4695 89
imp 4696 89
imp 4691 4697
imp 4698 89
imp 4699 89
all 4700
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
imp 4690 4711
imp 4712 89
imp 4686 4713
imp 4714 89
imp 4715 2075
imp 4681 4716
imp 4615 4717
all 4718
all 4719
+ 1742 1
= 4721 636
imp 4722 89
all 4723
imp 4724 89
imp 4725 2043
= 637 1321
imp 4727 89
all 4728
imp 4729 89
= 1733 1048
s 2740
= 169 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 297
all 4737
all 4738
s 4393
* 4740 5
s 4741
= 1046 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 446
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
imp 4755 89
imp 4739 4756
imp 4757 89
imp 4758 89
imp 258 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 2053
imp 4768 89
imp 4769 89
imp 4731 4770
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
imp 4781 89
all 4782
imp 4783 89
imp 4730 4784
imp 4785 89
imp 4726 4786
imp 4787 89
+ 1321 1
= 4789 127
imp 4790 89
all 4791
imp 4792 89
imp 4793 1306
= 128 1036
imp 4795 89
all 4796
imp 4797 89
= 1639 1047
= 169 2740
imp 4800 89
all 4801
imp 4802 89
imp 4803 297
all 4804
all 4805
* 4393 5
s 4807
= 1046 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 446
= 17 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
imp 4821 89
imp 4806 4822
imp 4823 89
imp 4824 89
imp 258 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 1702
imp 4834 89
imp 4835 89
imp 4799 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4798 4850
imp 4851 89
imp 4794 4852
imp 4853 89
= 4789 636
imp 4855 89
all 4856
imp 4857 89
imp 4858 191
= 637 1036
imp 4860 89
all 4861
imp 4862 89
= 1733 1047
imp 4833 1772
imp 4865 89
imp 4866 89
imp 4864 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4863 4881
imp 4882 89
imp 4859 4883
imp 4884 89
imp 4885 2075
imp 4854 4886
imp 4788 4887
all 4888
all 4889
all 4890
spec 2082 446 2207
spec 4891 5 4892
spec 4720 17 4893
spec 4519 1 4894
spec 4381 112 4895
= 4276 5
imp 4897 89
all 4898
imp 4899 89
imp 4900 4139
= 8 1022
imp 4902 89
all 4903
imp 4904 89
= 1436 1321
imp 1495 4183
imp 4907 89
imp 4908 89
imp 4322 4909
imp 4910 89
imp 4911 89
imp 4906 4912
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
imp 4905 4926
imp 4927 89
imp 4901 4928
imp 4929 89
subst 4930 127 6 2207 2207
mp 4274 4896 4931
mp 4093 4932 2207
= 1023 5
imp 4934 89
all 4935
imp 4936 89
imp 4937 1028
= 8 597
imp 4939 89
all 4940
imp 4941 89
= 1436 1036
imp 1495 1152
imp 4944 89
imp 4945 89
imp 1075 4946
imp 4947 89
imp 4948 89
imp 4943 4949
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
imp 4960 89
all 4961
imp 4962 89
imp 4942 4963
imp 4964 89
imp 4938 4965
imp 4966 89
subst 4967 127 6 2207 2207
mp 4207 4933 4968
refl 17
law 4970
subst 4134 17 4009 4969 4971
+ 1 127
= 128 4973
spec 15 112 2207
spec 4974 1 4975
subst 4133 4009 17 4972 4976
mp 114 4132 4977
intro 4978
mp 132 2207 4979
intro 4980
gen 4981
mp 4095 4131 4982
intro 4983
dne 4984
mp 117 2207 4985
intro 4986
gen 4987
mp 4060 4062 4988
intro 4989
dne 4990
mp 108 2207 4991
intro 4992
= 1 5
= 1973 0
imp 4995 89
all 4996
imp 4997 89
imp 4998 1545
= 2 636
imp 5000 89
all 5001
imp 5002 89
= 1547 1022
imp 2007 1605
imp 5005 89
imp 5006 89
imp 5004 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5003 5021
imp 5022 89
imp 4999 5023
imp 5024 89
imp 4998 191
imp 1596 1272
imp 5027 89
imp 5028 89
imp 2007 5029
imp 5030 89
imp 5031 89
imp 5004 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5003 5046
imp 5047 89
imp 5026 5048
imp 5049 89
= 1795 0
imp 5051 89
all 5052
imp 5053 89
imp 5054 1306
= 2 638
imp 5056 89
all 5057
imp 5058 89
= 1547 1222
imp 1596 1378
imp 5061 89
imp 5062 89
imp 1836 5063
imp 5064 89
imp 5065 89
imp 5060 5066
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
imp 5059 5080
imp 5081 89
imp 5055 5082
imp 5083 89
imp 5054 191
imp 1836 5029
imp 5086 89
imp 5087 89
imp 5060 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5059 5102
imp 5103 89
imp 5085 5104
imp 5105 89
imp 5106 104
imp 5084 5107
= 4209 0
imp 5109 89
all 5110
imp 5111 89
imp 5112 1306
= 2 848
imp 5114 89
all 5115
imp 5116 89
= 1547 1187
imp 4250 5063
imp 5119 89
imp 5120 89
imp 5118 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5117 5135
imp 5136 89
imp 5113 5137
imp 5138 89
imp 5112 191
imp 4250 5029
imp 5141 89
imp 5142 89
imp 5118 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5117 5157
imp 5158 89
imp 5140 5159
imp 5160 89
imp 5161 104
imp 5139 5162
all 5163
= 4276 112
imp 5165 89
all 5166
imp 5167 89
imp 5168 1306
= 113 1022
imp 5170 89
all 5171
imp 5172 89
= 1312 1321
imp 4322 1381
imp 5175 89
imp 5176 89
imp 5174 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5173 5191
imp 5192 89
imp 5169 5193
imp 5194 89
imp 5168 191
imp 4322 1406
imp 5197 89
imp 5198 89
imp 5174 5199
imp 5200 89
imp 5201 89
all 5202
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
imp 5173 5213
imp 5214 89
imp 5196 5215
imp 5216 89
imp 5217 104
imp 5195 5218
all 5219
all 5220
spec 1432 380 2207
spec 5221 0 5222
spec 5164 1 5223
spec 5108 51 5224
= 1795 5
imp 5226 89
all 5227
imp 5228 89
imp 5229 1306
= 8 638
imp 5231 89
all 5232
imp 5233 89
= 1436 1222
imp 1495 1378
imp 5236 89
imp 5237 89
imp 1836 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5234 5255
imp 5256 89
imp 5230 5257
imp 5258 89
subst 5259 17 0 2207 2207
mp 5050 5225 5260
spec 1626 380 2207
mp 5025 5261 5262
refl 1
law 5264
subst 4994 1 51 5263 5265
= 637 0
imp 5267 89
all 5268
imp 5269 89
imp 5270 1545
= 2 127
imp 5272 89
all 5273
imp 5274 89
= 1547 597
imp 1348 1605
imp 5277 89
imp 5278 89
imp 5276 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5275 5293
imp 5294 89
imp 5271 5295
imp 5296 89
imp 5270 1306
imp 1348 5063
imp 5299 89
imp 5300 89
imp 5276 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5275 5315
imp 5316 89
imp 5298 5317
imp 5318 89
= 1046 0
imp 5320 89
all 5321
imp 5322 89
imp 5323 2043
= 2 446
imp 5325 89
all 5326
imp 5327 89
= 1547 765
imp 1596 2050
imp 5330 89
imp 5331 89
imp 1675 5332
imp 5333 89
imp 5334 89
imp 5329 5335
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
imp 5328 5349
imp 5350 89
imp 5324 5351
imp 5352 89
imp 5323 191
imp 1675 5029
imp 5355 89
imp 5356 89
imp 5329 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5328 5371
imp 5372 89
imp 5354 5373
imp 5374 89
imp 5375 3012
imp 5353 5376
= 2463 0
imp 5378 89
all 5379
imp 5380 89
imp 5381 1306
= 2 590
imp 5383 89
all 5384
imp 5385 89
= 1547 798
imp 2497 5063
imp 5388 89
imp 5389 89
imp 5387 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5386 5404
imp 5405 89
imp 5382 5406
imp 5407 89
imp 5381 191
imp 2497 5029
imp 5410 89
imp 5411 89
imp 5387 5412
imp 5413 89
imp 5414 89
all 5415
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
imp 5386 5426
imp 5427 89
imp 5409 5428
imp 5429 89
imp 5430 104
imp 5408 5431
all 5432
spec 3177 0 3178
spec 5433 5 5434
spec 5377 51 5435
= 1046 5
imp 5437 89
all 5438
imp 5439 89
imp 5440 2043
= 8 446
imp 5442 89
all 5443
imp 5444 89
= 1436 765
imp 1495 2050
imp 5447 89
imp 5448 89
imp 1675 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5445 5466
imp 5467 89
imp 5441 5468
imp 5469 89
subst 5470 17 0 2207 2207
mp 5319 5436 5471
spec 1626 112 2207
mp 5297 5472 5473
subst 3012 51 1 5266 5474
mp 104 3015 5475
mp 108 2207 5476
intro 5477
mp 4057 4993 5478
intro 5479
dne 5480
intro 5481
intro 5482
gen 5483
gen 5484
gen 5485
gen 5486
mp 2120 4056 5487
intro 5488
= 4209 638
imp 5490 89
all 5491
imp 5492 89
imp 5493 4139
= 1046 848
imp 5495 89
all 5496
imp 5497 89
= 4530 1187
imp 4591 4183
imp 5500 89
imp 5501 89
imp 4250 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5498 5519
imp 5520 89
imp 5494 5521
imp 5522 89
imp 5493 191
imp 4250 4694
imp 5525 89
imp 5526 89
imp 5499 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5498 5541
imp 5542 89
imp 5524 5543
imp 5544 89
= 112 1
imp 5545 5546
imp 5523 5547
= 4276 848
imp 5549 89
all 5550
imp 5551 89
imp 5552 1306
= 2463 1022
imp 5554 89
all 5555
imp 5556 89
+ 1187 112
= 5558 1321
= 637 4225
imp 5560 89
all 5561
imp 5562 89
+ 4230 127
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 89
imp 4222 5572
imp 5573 89
imp 5574 89
imp 258 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 1378
imp 5584 89
imp 5585 89
imp 4322 5586
imp 5587 89
imp 5588 89
imp 5559 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5557 5603
imp 5604 89
imp 5553 5605
imp 5606 89
imp 5552 191
imp 5583 1272
imp 5609 89
imp 5610 89
imp 4322 5611
imp 5612 89
imp 5613 89
imp 5559 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5557 5628
imp 5629 89
imp 5608 5630
imp 5631 89
imp 5632 104
imp 5607 5633
all 5634
= 4382 112
imp 5636 89
all 5637
imp 5638 89
imp 5639 1306
= 113 1222
imp 5641 89
all 5642
imp 5643 89
= 1312 1648
imp 4428 1381
imp 5646 89
imp 5647 89
imp 5645 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5644 5662
imp 5663 89
imp 5640 5664
imp 5665 89
imp 5639 191
imp 4428 1406
imp 5668 89
imp 5669 89
imp 5645 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5644 5684
imp 5685 89
imp 5667 5686
imp 5687 89
imp 5688 104
imp 5666 5689
all 5690
all 5691
spec 1432 636 2207
spec 5692 380 5693
spec 5635 17 5694
spec 5548 8 5695
mp 2074 5696 2207
imp 3065 2043
imp 2497 2818
imp 5699 89
imp 5700 89
imp 3071 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 3070 5715
imp 5716 89
imp 5698 5717
imp 5718 89
= 2463 638
imp 5720 89
all 5721
imp 5722 89
imp 5723 191
= 1046 590
imp 5725 89
all 5726
imp 5727 89
= 4530 798
imp 2497 4694
imp 5730 89
imp 5731 89
imp 5729 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5728 5746
imp 5747 89
imp 5724 5748
imp 5749 89
= 25 0
imp 5493 5751
+ 590 127
* 59 5753
= 5754 17
imp 5755 89
imp 1146 5756
imp 5757 89
imp 5758 89
imp 4591 5759
imp 5760 89
imp 5761 89
imp 4250 5762
imp 5763 89
imp 5764 89
imp 5499 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5498 5779
imp 5780 89
imp 5752 5781
imp 5782 89
imp 5750 5783
imp 5719 5784
imp 1027 1306
imp 1075 3501
imp 5787 89
imp 5788 89
imp 1037 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 1034 5803
imp 5804 89
imp 5786 5805
imp 5806 89
= 1023 848
imp 5808 89
all 5809
imp 5810 89
imp 5811 191
= 2463 597
imp 5813 89
all 5814
imp 5815 89
= 5558 1036
imp 1075 5611
imp 5818 89
imp 5819 89
imp 5817 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5816 5834
imp 5835 89
imp 5812 5836
imp 5837 89
imp 5552 216
imp 5583 1843
imp 5840 89
imp 5841 89
imp 4322 5842
imp 5843 89
imp 5844 89
imp 5559 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5557 5859
imp 5860 89
imp 5839 5861
imp 5862 89
imp 5838 5863
imp 5807 5864
all 5865
= 2659 112
imp 5867 89
all 5868
imp 5869 89
imp 5870 1306
= 113 765
imp 5872 89
all 5873
imp 5874 89
= 1312 1179
imp 2704 1381
imp 5877 89
imp 5878 89
imp 5876 5879
imp 5880 89
imp 5881 89
all 5882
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
imp 5875 5893
imp 5894 89
imp 5871 5895
imp 5896 89
= 2659 380
imp 5898 89
all 5899
imp 5900 89
imp 5901 191
= 740 765
imp 5903 89
all 5904
imp 5905 89
= 1912 1179
imp 2704 1951
imp 5908 89
imp 5909 89
imp 5907 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5906 5924
imp 5925 89
imp 5902 5926
imp 5927 89
= 4382 380
imp 5929 89
all 5930
imp 5931 89
imp 5932 216
= 740 1222
imp 5934 89
all 5935
imp 5936 89
= 1912 1648
imp 4428 2010
imp 5939 89
imp 5940 89
imp 5938 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5937 5955
imp 5956 89
imp 5933 5957
imp 5958 89
imp 5928 5959
imp 5897 5960
all 5961
all 5962
spec 2036 127 2207
spec 5963 112 5964
spec 5866 5 5965
spec 5785 1 5966
mp 1723 5967 2207
mp 1793 5968 2207
mp 1867 5697 5969
intro 5970
intro 5971
intro 5972
gen 5973
gen 5974
gen 5975
gen 5976
gen 5977
mp 2083 5489 5978
intro 5979
s 380
+ 5981 1
= 5982 17
imp 5983 89
all 5984
imp 5985 89
imp 5986 191
= 25 380
imp 5988 89
all 5989
imp 5990 89
= 1177 848
= 1046 1923
imp 5993 89
all 5994
imp 5995 89
+ 1928 446
= 17 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5996 6002
imp 6003 89
imp 6004 89
imp 1920 6005
imp 6006 89
imp 6007 89
imp 258 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 1275
imp 6017 89
imp 6018 89
imp 5992 6019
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
imp 6030 89
all 6031
imp 6032 89
imp 5991 6033
imp 6034 89
imp 5987 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
all 6040
imp 2041 6041
all 6042
imp 322 191
imp 5751 89
all 6045
imp 6046 89
= 1177 0
= 1046 245
imp 6049 89
all 6050
imp 6051 89
+ 250 446
= 17 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
imp 6060 89
imp 300 6061
imp 6062 89
imp 6063 89
imp 258 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 1275
imp 6073 89
imp 6074 89
imp 6048 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6047 6089
imp 6090 89
imp 6044 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
all 6096
ind 2041
imp 326 1434
imp 216 89
all 6100
imp 6101 89
= 1436 0
imp 6072 1504
imp 6104 89
imp 6105 89
imp 6103 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6102 6120
imp 6121 89
imp 6099 6122
imp 6123 89
spec 6094 0 2207
imp 326 6124
spec 1527 0 2207
spec 6126 1 6127
= 0 1
imp 6129 89
imp 6130 326
imp 97 6131
spec 210 0 2207
spec 6132 1 6133
spec 97 1 2207
mp 97 6134 6135
refl 0
law 6137
subst 191 0 1 2207 6138
mp 191 2207 6139
intro 6140
mp 6130 6136 6141
mp 326 6128 6142
mp 6124 6125 6143
intro 6144
mp 6096 2207 6145
intro 6146
imp 326 1545
imp 6072 1880
imp 6149 89
imp 6150 89
imp 6103 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6102 6165
imp 6166 89
imp 6148 6167
imp 6168 89
spec 6094 51 2207
subst 4994 1 0 2207 5265
spec 1626 0 2207
subst 6169 0 1 6171 6172
mp 6169 6170 6173
intro 6174
mp 6096 2207 6175
intro 6176
mp 192 6147 6177
intro 6178
dne 6179
gen 6180
mp 6097 6098 6181
spec 198 1 2207
mp 192 6183 2207
imp 2114 89
all 6185
imp 6186 89
= 637 17
imp 6188 89
all 6189
imp 6190 89
imp 6191 191
= 25 127
imp 6193 89
all 6194
imp 6195 89
= 1177 597
imp 1348 1275
imp 6198 89
imp 6199 89
imp 6197 6200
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
imp 6211 89
all 6212
imp 6213 89
imp 6196 6214
imp 6215 89
imp 6192 6216
imp 6217 89
imp 6218 89
all 6219
= 1046 17
imp 6221 89
all 6222
imp 6223 89
imp 6224 191
= 25 446
imp 6226 89
all 6227
imp 6228 89
= 1177 765
imp 1675 1275
imp 6231 89
imp 6232 89
imp 6230 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6229 6247
imp 6248 89
imp 6225 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
spec 6254 1 2207
= 1795 127
imp 6256 89
all 6257
imp 6258 89
imp 6259 191
= 128 638
imp 6261 89
all 6262
imp 6263 89
= 1639 1222
imp 1836 2174
imp 6266 89
imp 6267 89
imp 6265 6268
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
imp 6279 89
all 6280
imp 6281 89
imp 6264 6282
imp 6283 89
imp 6260 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
= 1046 380
imp 6290 89
all 6291
imp 6292 89
imp 6293 191
= 740 446
imp 6295 89
all 6296
imp 6297 89
= 1912 765
imp 1675 1951
imp 6300 89
imp 6301 89
imp 6299 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6298 6316
imp 6317 89
imp 6294 6318
imp 6319 89
imp 6320 89
all 6321
imp 4095 89
spec 6323 6 2207
= 4209 446
imp 6325 89
all 6326
imp 6327 89
imp 6328 191
= 2203 848
imp 6330 89
all 6331
imp 6332 89
= 2292 1187
imp 4250 2358
imp 6335 89
imp 6336 89
imp 6334 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6333 6351
imp 6352 89
imp 6329 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6259 216
imp 1699 1843
imp 6360 89
imp 6361 89
imp 1836 6362
imp 6363 89
imp 6364 89
imp 6265 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6264 6379
imp 6380 89
imp 6359 6381
imp 6382 89
spec 6356 8 2207
= 4209 5
imp 6385 89
all 6386
imp 6387 89
= 18 0
imp 6388 6389
= 8 848
imp 6391 89
all 6392
imp 6393 89
= 1436 1187
+ 590 446
* 59 6396
= 6397 17
imp 6398 89
imp 1146 6399
imp 6400 89
imp 6401 89
imp 1495 6402
imp 6403 89
imp 6404 89
imp 4250 6405
imp 6406 89
imp 6407 89
imp 6395 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6394 6422
imp 6423 89
imp 6390 6424
imp 6425 89
= 1 127
refl 112
law 6428
subst 6427 112 168 2207 6429
= 1046 112
imp 6431 89
all 6432
imp 6433 89
imp 6434 1306
= 113 446
imp 6436 89
all 6437
imp 6438 89
= 1312 765
imp 1675 1381
imp 6441 89
imp 6442 89
imp 6440 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6439 6457
imp 6458 89
imp 6435 6459
imp 6460 89
= 2463 636
imp 6462 89
all 6463
imp 6464 89
imp 6465 191
= 637 590
imp 6467 89
all 6468
imp 6469 89
= 1733 798
imp 2497 1772
imp 6472 89
imp 6473 89
imp 6471 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6470 6488
imp 6489 89
imp 6466 6490
imp 6491 89
= 4209 636
imp 6493 89
all 6494
imp 6495 89
imp 6496 5751
= 637 848
imp 6498 89
all 6499
imp 6500 89
= 1733 1187
imp 1769 5759
imp 6503 89
imp 6504 89
imp 4250 6505
imp 6506 89
imp 6507 89
imp 6502 6508
imp 6509 89
imp 6510 89
all 6511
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
imp 6501 6522
imp 6523 89
imp 6497 6524
imp 6525 89
imp 6492 6526
imp 2521 6527
imp 2525 1306
imp 1075 3074
imp 6530 89
imp 6531 89
imp 2531 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 2530 6546
imp 6547 89
imp 6529 6548
imp 6549 89
= 1023 638
imp 6551 89
all 6552
imp 6553 89
imp 6554 191
= 1046 597
imp 6556 89
all 6557
imp 6558 89
= 4530 1036
imp 1075 4694
imp 6561 89
imp 6562 89
imp 6560 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6559 6577
imp 6578 89
imp 6555 6579
imp 6580 89
= 4276 638
imp 6582 89
all 6583
imp 6584 89
imp 6585 216
= 1046 1022
imp 6587 89
all 6588
imp 6589 89
= 4530 1321
imp 4591 1843
imp 6592 89
imp 6593 89
imp 4322 6594
imp 6595 89
imp 6596 89
imp 6591 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6590 6611
imp 6612 89
imp 6586 6613
imp 6614 89
imp 6581 6615
imp 6550 6616
all 6617
spec 5963 17 5964
spec 6618 5 6619
spec 6528 1 6620
mp 6461 6621 2207
mp 6320 6622 2207
subst 6426 168 112 6430 6623
mp 6383 6384 6624
intro 6625
mp 6358 2207 6626
intro 6627
gen 6628
mp 6322 6324 6629
intro 6630
dne 6631
mp 6289 2207 6632
intro 6633
gen 6634
mp 6220 6255 6635
intro 6636
dne 6637
mp 6187 2207 6638
intro 6639
gen 6640
mp 196 6184 6641
intro 6642
dne 6643
mp 6040 2207 6644
intro 6645
+ 281 1
= 6647 5
imp 6648 89
all 6649
imp 6650 89
imp 6651 1545
= 8 168
imp 6653 89
all 6654
imp 6655 89
= 1436 638
= 1046 4152
imp 6658 89
all 6659
imp 6660 89
+ 4157 446
= 17 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6661 6667
imp 6668 89
imp 6669 89
imp 4149 6670
imp 6671 89
imp 6672 89
imp 258 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 1880
imp 6682 89
imp 6683 89
imp 6657 6684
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
imp 6656 6698
imp 6699 89
imp 6652 6700
imp 6701 89
spec 6038 51 2207
= 5982 5
imp 6704 89
all 6705
imp 6706 89
imp 6707 1545
= 8 380
imp 6709 89
all 6710
imp 6711 89
= 1436 848
imp 6016 1880
imp 6714 89
imp 6715 89
imp 6713 6716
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
imp 6712 6730
imp 6731 89
imp 6708 6732
imp 6733 89
spec 1626 6 2207
subst 6734 0 1 6171 6735
mp 6702 6703 6736
intro 6737
mp 6040 2207 6738
intro 6739
mp 192 6646 6740
intro 6741
dne 6742
gen 6743
intro 6744
gen 6745
mp 6043 6182 6746
mp 2042 5980 6747
intro 6748
imp 1305 89
= 112 17
imp 6751 89
= 17 112
imp 6753 89
imp 5546 89
= 637 5
imp 6756 89
all 6757
imp 6758 89
imp 6755 6759
imp 710 6760
spec 210 17 2207
spec 6761 112 6762
imp 5440 89
imp 6764 5445
spec 240 112 2207
spec 6765 17 6766
mp 6750 6767 2207
mp 1311 6763 6768
subst 4134 17 112 2207 4971
mp 6751 2207 6770
intro 6771
mp 6754 6769 6772
imp 1799 6389
imp 1769 6402
imp 6775 89
imp 6776 89
imp 1836 6777
imp 6778 89
imp 6779 89
imp 1801 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 642 6794
imp 6795 89
imp 6774 6796
imp 6797 89
imp 1727 1306
imp 1769 1378
imp 6800 89
imp 6801 89
imp 1675 6802
imp 6803 89
imp 6804 89
imp 1734 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 1732 6819
imp 6820 89
imp 6799 6821
imp 6822 89
+ 636 5
= 6824 446
imp 3065 4139
imp 2355 4183
imp 6827 89
imp 6828 89
imp 2497 6829
imp 6830 89
imp 6831 89
imp 3071 6832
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
imp 6843 89
all 6844
imp 6845 89
imp 3070 6846
imp 6847 89
imp 6826 6848
imp 6849 89
= 113 0
imp 5493 6851
* 59 3292
= 6853 17
imp 6854 89
imp 1146 6855
imp 6856 89
imp 6857 89
imp 4591 6858
imp 6859 89
imp 6860 89
imp 4250 6861
imp 6862 89
imp 6863 89
imp 5499 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 5498 6878
imp 6879 89
imp 6852 6880
imp 6881 89
imp 5750 6882
imp 6850 6883
imp 6825 6884
+ 638 17
= 6886 590
imp 6887 5865
all 6888
+ 848 17
= 6890 597
= 2659 597
imp 6892 89
all 6893
imp 6894 89
imp 6895 1306
= 2561 765
imp 6897 89
all 6898
imp 6899 89
= 2566 1179
imp 2704 3644
imp 6902 89
imp 6903 89
imp 6901 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6900 6918
imp 6919 89
imp 6896 6920
imp 6921 89
= 2659 1022
imp 6923 89
all 6924
imp 6925 89
imp 6926 191
= 1023 765
imp 6928 89
all 6929
imp 6930 89
+ 1321 112
= 6932 1179
= 637 4297
imp 6934 89
all 6935
imp 6936 89
+ 4302 127
= 17 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6937 6943
imp 6944 89
imp 6945 89
imp 4294 6946
imp 6947 89
imp 6948 89
imp 258 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 1272
imp 6958 89
imp 6959 89
imp 2704 6960
imp 6961 89
imp 6962 89
imp 6933 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6931 6977
imp 6978 89
imp 6927 6979
imp 6980 89
= 4382 1022
imp 6982 89
all 6983
imp 6984 89
imp 6985 216
= 1023 1222
imp 6987 89
all 6988
imp 6989 89
= 6932 1648
imp 6957 1843
imp 6992 89
imp 6993 89
imp 4428 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 6990 7011
imp 7012 89
imp 6986 7013
imp 7014 89
imp 6981 7015
imp 6922 7016
imp 6891 7017
all 7018
all 7019
= 1628 765
= 4616 127
imp 7022 89
all 7023
imp 7024 89
imp 7025 1306
= 128 798
imp 7027 89
all 7028
imp 7029 89
= 1639 1084
imp 4660 1702
imp 7032 89
imp 7033 89
imp 7031 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7030 7048
imp 7049 89
imp 7026 7050
imp 7051 89
= 4616 636
imp 7053 89
all 7054
imp 7055 89
imp 7056 191
= 637 798
imp 7058 89
all 7059
imp 7060 89
= 1733 1084
imp 4660 1772
imp 7063 89
imp 7064 89
imp 7062 7065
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
imp 7061 7079
imp 7080 89
imp 7057 7081
imp 7082 89
= 4520 636
imp 7084 89
all 7085
imp 7086 89
imp 7087 216
= 637 1187
imp 7089 89
all 7090
imp 7091 89
= 1733 1085
imp 4567 1846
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
imp 7092 7110
imp 7111 89
imp 7088 7112
imp 7113 89
imp 7083 7114
imp 7052 7115
imp 7021 7116
all 7117
all 7118
all 7119
spec 1874 127 2207
spec 7120 112 7121
spec 7020 1 7122
spec 6889 17 7123
spec 6885 5 7124
mp 1908 7125 2207
mp 3037 7126 2207
mp 6823 7127 2207
mp 6798 2207 7128
intro 7129
gen 7130
mp 1910 6773 7131
intro 7132
dne 7133
mp 2031 2207 7134
intro 7135
imp 1799 191
imp 1836 1772
imp 7138 89
imp 7139 89
imp 1801 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 642 7154
imp 7155 89
imp 7137 7156
imp 7157 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 7162 89
all 7163
imp 7164 89
imp 7165 1545
= 113 112
imp 7167 89
all 7168
imp 7169 89
= 1312 590
imp 1372 1602
imp 7172 89
imp 7173 89
imp 1214 7174
imp 7175 89
imp 7176 89
imp 7171 7177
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
imp 7170 7191
imp 7192 89
imp 7166 7193
imp 7194 89
imp 7165 1306
imp 1214 1381
imp 7197 89
imp 7198 89
imp 7171 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7170 7213
imp 7214 89
imp 7196 7215
imp 7216 89
= 637 127
imp 7218 89
all 7219
imp 7220 89
imp 7221 2043
= 128 127
imp 7223 89
all 7224
imp 7225 89
= 1639 597
imp 1348 2500
imp 7228 89
imp 7229 89
imp 7227 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7226 7244
imp 7245 89
imp 7222 7246
imp 7247 89
imp 7221 191
imp 1348 2174
imp 7250 89
imp 7251 89
imp 7227 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7226 7266
imp 7267 89
imp 7249 7268
imp 7269 89
imp 7270 3012
imp 7248 7271
= 1046 446
imp 7273 89
all 7274
imp 7275 89
imp 7276 1306
= 2203 446
imp 7278 89
all 7279
imp 7280 89
= 2292 765
imp 1675 3074
imp 7283 89
imp 7284 89
imp 7282 7285
imp 7286 89
imp 7287 89
all 7288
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
imp 7281 7299
imp 7300 89
imp 7277 7301
imp 7302 89
imp 7276 191
imp 1675 2358
imp 7305 89
imp 7306 89
imp 7282 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7281 7321
imp 7322 89
imp 7304 7323
imp 7324 89
imp 7325 104
imp 7303 7326
all 7327
= 2463 112
imp 7329 89
all 7330
imp 7331 89
imp 7332 1306
= 113 590
imp 7334 89
all 7335
imp 7336 89
= 1312 798
imp 2497 1381
imp 7339 89
imp 7340 89
imp 7338 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7337 7355
imp 7356 89
imp 7333 7357
imp 7358 89
imp 7332 191
imp 2497 1406
imp 7361 89
imp 7362 89
imp 7338 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7337 7377
imp 7378 89
imp 7360 7379
imp 7380 89
imp 7381 104
imp 7359 7382
all 7383
all 7384
spec 1432 17 2207
spec 7385 17 7386
spec 7328 5 7387
spec 7272 51 7388
imp 3186 2043
imp 1572 2500
imp 7391 89
imp 7392 89
imp 3188 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 710 7407
imp 7408 89
imp 7390 7409
imp 7410 89
subst 7411 112 17 2207 2207
mp 7217 7389 7412
spec 1901 17 2207
mp 7195 7413 7414
refl 5
law 7416
subst 7161 5 51 7415 7417
= 313 51
imp 1793 191
imp 1727 7420
imp 4093 191
imp 4066 7422
all 7423
spec 1300 112 2207
spec 7424 168 7425
spec 7421 1 7426
= 7 636
imp 7428 89
all 7429
imp 7430 89
subst 6427 112 17 2207 6429
spec 92 168 2207
subst 7431 17 112 7432 7433
mp 1906 7427 7434
mp 1972 7435 2207
subst 4994 1 0 7436 5265
add0 51
law 7438
subst 7419 0 1 7437 7439
subst 7160 51 5 7418 7440
refl 8
law 7442
subst 7159 8 51 7441 7443
imp 7431 1545
= 1733 127
imp 1769 1602
imp 7447 89
imp 7448 89
imp 1572 7449
imp 7450 89
imp 7451 89
imp 7446 7452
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
imp 7463 89
all 7464
imp 7465 89
imp 6759 7466
imp 7467 89
imp 7445 7468
imp 7469 89
= 380 193
refl 168
law 7472
subst 7471 17 112 7432 7473
spec 1901 168 2207
subst 7470 168 380 7474 7475
subst 7158 51 8 7444 7476
mp 2031 2207 7477
intro 7478
mp 6752 7136 7479
intro 7480
dne 7481
mp 2031 2207 7482
intro 7483
= 13 0
imp 3059 191
imp 1633 7486
spec 7424 17 7425
spec 7487 5 7488
mp 1305 7489 2207
mp 1402 7490 2207
subst 7161 5 0 7491 7417
= 2 0
= 113 380
imp 7494 89
all 7495
imp 7496 89
imp 710 5440
imp 1633 7498
= 2463 5
imp 7500 89
all 7501
imp 7502 89
imp 108 7503
imp 4066 7504
all 7505
spec 125 380 2207
spec 7506 17 7507
spec 7499 168 7508
mp 1305 7509 2207
spec 102 17 2207
mp 7497 7510 7511
mp 1906 7427 7512
mp 1972 7513 2207
subst 4994 1 0 7514 5265
add0 0
law 7516
subst 7493 0 1 7515 7517
subst 7485 0 5 7492 7518
subst 7159 8 0 7519 7443
imp 5229 1434
imp 1836 1504
imp 7522 89
imp 7523 89
imp 5235 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 5234 7538
imp 7539 89
imp 7521 7540
imp 7541 89
imp 5229 7542
spec 1527 380 2207
spec 7543 168 7544
= 1795 6
imp 7546 89
all 7547
imp 7548 89
imp 5440 7549
spec 175 380 2207
spec 7550 17 7551
mp 1305 7552 2207
mp 1977 7545 7553
subst 7158 0 8 7520 7554
mp 2031 2207 7555
intro 7556
mp 6750 7484 7557
intro 7558
dne 7559
intro 7560
intro 7561
gen 7562
gen 7563
gen 7564
gen 7565
mp 2037 6749 7566
intro 7567
spec 892 1 2207
= 169 17
imp 7570 89
all 7571
imp 7572 89
imp 7573 1545
= 25 17
imp 7575 89
all 7576
imp 7577 89
= 1177 446
imp 1249 1602
imp 7580 89
imp 7581 89
imp 1461 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7578 7599
imp 7600 89
imp 7574 7601
imp 7602 89
* 52 51
= 7604 1
+ 5 0
= 7606 5
= 4016 17
= 1597 5
imp 7609 7195
imp 917 7610
imp 1016 7611
imp 1016 7612
imp 7608 7613
= 3210 112
= 1046 1121
imp 7616 89
all 7617
imp 7618 89
+ 1126 446
= 17 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7619 7625
imp 7626 89
imp 7627 89
imp 1119 7628
imp 7629 89
imp 7630 89
imp 258 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
= 637 1121
imp 7640 89
all 7641
imp 7642 89
+ 1126 127
= 17 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7643 7649
imp 7650 89
imp 7651 89
imp 1119 7652
imp 7653 89
imp 7654 89
imp 258 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7221 1545
imp 1699 1602
imp 7665 89
imp 7666 89
imp 1348 7667
imp 7668 89
imp 7669 89
imp 7227 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7226 7684
imp 7685 89
imp 7664 7686
imp 7687 89
imp 1598 7688
imp 917 7689
imp 7663 7690
imp 7639 7691
imp 7615 7692
all 7693
= 2937 127
imp 7276 1545
imp 2355 1602
imp 7697 89
imp 7698 89
imp 1675 7699
imp 7700 89
imp 7701 89
imp 7282 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7281 7716
imp 7717 89
imp 7696 7718
imp 7719 89
imp 1598 7720
imp 917 7721
imp 1495 7722
imp 1572 7723
imp 7695 7724
all 7725
all 7726
= 2463 590
imp 7728 89
all 7729
imp 7730 89
imp 7731 1545
= 1030 590
imp 7733 89
all 7734
imp 7735 89
= 1035 798
imp 1112 1602
imp 7738 89
imp 7739 89
imp 2497 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7736 7757
imp 7758 89
imp 7732 7759
imp 7760 89
imp 1598 7761
imp 1146 7762
imp 1249 7763
imp 1461 7764
imp 7579 7765
all 7766
all 7767
all 7768
= 1023 597
imp 7770 89
all 7771
imp 7772 89
imp 7773 1028
= 2561 597
imp 7775 89
all 7776
imp 7777 89
= 2566 1036
imp 2630 1152
imp 7780 89
imp 7781 89
imp 1075 7782
imp 7783 89
imp 7784 89
imp 7779 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7778 7799
imp 7800 89
imp 7774 7801
imp 7802 89
imp 1251 7803
imp 1146 7804
imp 1372 7805
imp 1214 7806
imp 7171 7807
all 7808
all 7809
all 7810
all 7811
= 2659 590
imp 7813 89
all 7814
imp 7815 89
imp 7816 1028
= 1030 765
imp 7818 89
all 7819
imp 7820 89
= 1035 1179
imp 2704 1155
imp 7823 89
imp 7824 89
imp 7822 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7821 7839
imp 7840 89
imp 7817 7841
imp 7842 89
imp 1251 7843
imp 1146 7844
imp 1249 7845
imp 1348 7846
imp 6197 7847
all 7848
all 7849
all 7850
all 7851
all 7852
spec 1539 5 2207
spec 7853 5 7854
spec 7812 51 7855
spec 7769 0 7856
spec 7727 1 7857
spec 7694 1 7858
spec 7614 51 7859
add0 5
law 7861
mp 7607 7860 7862
mp 847 7863 2207
mp 847 7864 2207
mp 312 7865 2207
* 5 51
* 7867 51
= 7868 1
spec 53 1 2207
= 7868 52
refl 7604
law 7872
subst 7871 52 1 7870 7873
subst 7869 52 1 7870 7874
mp 7605 7866 7875
mp 7603 2207 7876
intro 7877
gen 7878
mp 891 7569 7879
intro 7880
dne 7881
gen 7882
mp 1902 7568 7883
intro 7884
= 740 1224
imp 7886 89
all 7887
imp 7888 89
+ 1229 112
= 17 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7889 7895
imp 7896 89
imp 7897 89
imp 1221 7898
imp 7899 89
imp 7900 89
imp 258 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
spec 892 127 2207
imp 5493 6389
imp 4591 6402
imp 7914 89
imp 7915 89
imp 4250 7916
imp 7917 89
imp 7918 89
imp 5499 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 5498 7933
imp 7934 89
imp 7913 7935
imp 7936 89
+ 112 17
= 7938 0
imp 5552 7939
+ 597 590
* 59 7941
= 7942 17
imp 7943 89
imp 1146 7944
imp 7945 89
imp 7946 89
imp 5583 7947
imp 7948 89
imp 7949 89
imp 4322 7950
imp 7951 89
imp 7952 89
imp 5559 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 5557 7967
imp 7968 89
imp 7940 7969
imp 7970 89
imp 6985 6103
+ 765 597
* 59 7973
= 7974 17
imp 7975 89
imp 1146 7976
imp 7977 89
imp 7978 89
imp 6957 7979
imp 7980 89
imp 7981 89
imp 4428 7982
imp 7983 89
imp 7984 89
imp 6991 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 6990 7999
imp 8000 89
imp 7972 8001
imp 8002 89
* 638 1
* 1120 8004
* 8005 1436
* 1022 17
= 8006 8007
* 1222 112
s 8009
+ 8010 1
= 8011 4152
imp 8012 89
all 8013
imp 8014 89
+ 4157 8009
= 17 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8015 8021
imp 8022 89
imp 8023 89
imp 4149 8024
imp 8025 89
imp 8026 89
imp 258 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
* 1187 127
s 8036
+ 8037 1
= 8038 1923
imp 8039 89
all 8040
imp 8041 89
+ 1928 8036
= 17 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8042 8048
imp 8049 89
imp 8050 89
imp 1920 8051
imp 8052 89
imp 8053 89
imp 258 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
* 1321 446
s 8063
+ 8064 1
= 8065 1744
imp 8066 89
all 8067
imp 8068 89
+ 1749 8063
= 17 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
imp 8077 89
imp 1741 8078
imp 8079 89
imp 8080 89
imp 258 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
+ 848 638
= 8090 1022
+ 1022 848
= 8092 1222
* 1648 590
s 8094
+ 8095 1
= 8096 1811
imp 8097 89
all 8098
imp 8099 89
+ 1816 8094
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 89
imp 1808 8109
imp 8110 89
imp 8111 89
imp 258 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
= 740 1923
imp 8121 89
all 8122
imp 8123 89
+ 1928 112
= 17 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
imp 8132 89
imp 1920 8133
imp 8134 89
imp 8135 89
imp 258 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
* 8007 1
* 8145 1837
= 8146 8009
= 4520 1222
imp 8148 89
all 8149
imp 8150 89
= 1837 0
imp 8151 8152
= 2659 1187
imp 8154 89
all 8155
imp 8156 89
+ 1648 112
= 8158 1085
= 637 4403
imp 8160 89
all 8161
imp 8162 89
+ 4408 127
= 17 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
imp 8171 89
imp 4400 8172
imp 8173 89
imp 8174 89
imp 258 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
+ 798 765
* 59 8184
= 8185 17
imp 8186 89
imp 1146 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
imp 8192 89
imp 4567 8193
imp 8194 89
imp 8195 89
imp 8159 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8157 8210
imp 8211 89
imp 8153 8212
imp 8213 89
imp 8147 8214
imp 8144 8215
imp 8089 8216
imp 8120 8217
imp 8093 8218
+ 1222 1022
= 8220 1187
* 1085 597
s 8222
+ 8223 1
= 8224 4225
imp 8225 89
all 8226
imp 8227 89
+ 4230 8222
= 17 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8228 8234
imp 8235 89
imp 8236 89
imp 4222 8237
imp 8238 89
imp 8239 89
imp 258 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
= 740 1744
imp 8249 89
all 8250
imp 8251 89
+ 1749 112
= 17 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8252 8258
imp 8259 89
imp 8260 89
imp 1741 8261
imp 8262 89
imp 8263 89
imp 258 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
= 6397 8036
= 4721 1187
imp 8274 89
all 8275
imp 8276 89
= 6396 0
imp 8277 8278
= 4616 1321
imp 8280 89
all 8281
imp 8282 89
+ 1085 112
= 8284 1048
= 637 4542
imp 8286 89
all 8287
imp 8288 89
+ 4547 127
= 17 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 8297 89
imp 4539 8298
imp 8299 89
imp 8300 89
imp 258 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
+ 1036 798
* 59 8310
= 8311 17
imp 8312 89
imp 1146 8313
imp 8314 89
imp 8315 89
imp 8309 8316
imp 8317 89
imp 8318 89
imp 4767 8319
imp 8320 89
imp 8321 89
imp 8285 8322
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
imp 8333 89
all 8334
imp 8335 89
imp 8283 8336
imp 8337 89
imp 8279 8338
imp 8339 89
imp 8273 8340
imp 8272 8341
imp 4591 8342
imp 8248 8343
imp 8221 8344
all 8345
+ 1187 1222
= 8347 1321
= 740 1811
imp 8349 89
all 8350
imp 8351 89
+ 1816 112
= 17 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8352 8358
imp 8359 89
imp 8360 89
imp 1808 8361
imp 8362 89
imp 8363 89
imp 258 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
+ 1809 1
= 8373 1321
imp 8374 89
all 8375
imp 8376 89
= 7941 0
imp 8377 8378
= 4789 1648
imp 8380 89
all 8381
imp 8382 89
+ 1048 112
= 8384 2677
v n19
s 8386
= 169 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 297
all 8392
all 8393
s 4532
* 8395 5
s 8396
= 1046 8397
imp 8398 89
all 8399
imp 8400 89
* 1 8397
+ 8402 446
= 17 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8401 8408
imp 8409 89
imp 8410 89
imp 8394 8411
imp 8412 89
imp 8413 89
imp 258 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
= 637 4742
imp 8423 89
all 8424
imp 8425 89
+ 4747 127
= 17 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 89
imp 4739 8435
imp 8436 89
imp 8437 89
imp 258 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
+ 1179 1036
* 59 8447
= 8448 17
imp 8449 89
imp 1146 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
imp 8455 89
imp 8422 8456
imp 8457 89
imp 8458 89
imp 8385 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8383 8473
imp 8474 89
imp 8379 8475
imp 8476 89
imp 7943 8477
imp 8372 8478
imp 5583 8479
imp 4322 8480
imp 8348 8481
all 8482
all 8483
+ 4223 1
= 8485 1648
imp 8486 89
all 8487
imp 8488 89
= 7973 0
imp 8489 8490
+ 1648 1
= 8492 1085
imp 8493 89
all 8494
imp 8495 89
+ 2677 112
= 8497 4287
v n20
s 8499
= 169 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 297
all 8505
all 8506
s 4732
* 8508 5
s 8509
= 1046 8510
imp 8511 89
all 8512
imp 8513 89
* 1 8510
+ 8515 446
= 17 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8514 8521
imp 8522 89
imp 8523 89
imp 8507 8524
imp 8525 89
imp 8526 89
imp 258 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
= 637 8397
imp 8536 89
all 8537
imp 8538 89
+ 8402 127
= 17 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8539 8545
imp 8546 89
imp 8547 89
imp 8394 8548
imp 8549 89
imp 8550 89
imp 258 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
+ 1084 1179
* 59 8560
= 8561 17
imp 8562 89
imp 1146 8563
imp 8564 89
imp 8565 89
imp 8559 8566
imp 8567 89
imp 8568 89
imp 8535 8569
imp 8570 89
imp 8571 89
imp 8498 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8496 8586
imp 8587 89
imp 8491 8588
imp 8589 89
imp 7975 8590
imp 1146 8591
imp 6957 8592
imp 4428 8593
imp 6991 8594
all 8595
all 8596
all 8597
+ 4295 1
= 8599 1085
imp 8600 89
all 8601
imp 8602 89
imp 8603 1028
+ 1085 1
= 8605 1048
imp 8606 89
all 8607
imp 8608 89
+ 4287 112
= 8610 4393
v n21
s 8612
= 169 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 297
all 8618
all 8619
s 8387
* 8621 5
s 8622
= 1046 8623
imp 8624 89
all 8625
imp 8626 89
* 1 8623
+ 8628 446
= 17 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 8627 8634
imp 8635 89
imp 8636 89
imp 8620 8637
imp 8638 89
imp 8639 89
imp 258 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
= 637 8510
imp 8649 89
all 8650
imp 8651 89
+ 8515 127
= 17 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8652 8658
imp 8659 89
imp 8660 89
imp 8507 8661
imp 8662 89
imp 8663 89
imp 258 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 1152
imp 8673 89
imp 8674 89
imp 8648 8675
imp 8676 89
imp 8677 89
imp 8611 8678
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
imp 8609 8692
imp 8693 89
imp 8604 8694
imp 8695 89
imp 1251 8696
imp 1146 8697
imp 8183 8698
imp 4567 8699
imp 8159 8700
all 8701
all 8702
all 8703
all 8704
= 1177 1048
+ 4401 1
= 8707 590
imp 8708 89
all 8709
imp 8710 89
imp 8711 1028
= 1030 2677
imp 8713 89
all 8714
imp 8715 89
= 1035 4532
v n22
s 8718
= 169 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 297
all 8724
all 8725
s 8500
* 8727 5
s 8728
= 1046 8729
imp 8730 89
all 8731
imp 8732 89
* 1 8729
+ 8734 446
= 17 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8733 8740
imp 8741 89
imp 8742 89
imp 8726 8743
imp 8744 89
imp 8745 89
imp 258 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 1155
imp 8755 89
imp 8756 89
imp 8717 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8716 8771
imp 8772 89
imp 8712 8773
imp 8774 89
imp 1251 8775
imp 1146 8776
imp 1249 8777
imp 4767 8778
imp 8706 8779
all 8780
all 8781
all 8782
all 8783
all 8784
spec 1539 1022 2207
spec 8785 848 8786
spec 8705 1436 8787
spec 8598 638 8788
spec 8484 8007 8789
spec 8346 1120 8790
spec 8219 8004 8791
= 8092 1
+ 848 446
s 8794
+ 1022 590
s 8796
= 8797 193
refl 8795
law 8799
subst 8798 8794 597 2207 8800
+ 446 590
+ 51 8802
+ 51 8803
= 1 8797
= 8797 1
+ 8803 51
+ 590 597
+ 51 8808
+ 8809 51
= 8810 1
+ 8802 51
+ 51 8812
+ 8808 51
+ 51 8814
= 8815 313
= 8814 1
+ 51 590
+ 446 8818
spec 3997 590 4003
+ 446 3937
+ 597 51
+ 590 8822
= 8823 1030
+ 1 597
= 2561 8825
spec 15 590 2207
spec 8826 51 8827
refl 8821
law 8829
subst 8824 3937 8818 8828 8830
+ 8808 1
+ 590 2561
= 8832 8833
+ 597 5
+ 8835 1
= 8836 3998
all 8837
spec 23 446 2207
spec 8838 590 8839
spec 8834 51 8840
subst 8817 8821 8819 8831 8841
subst 8817 8819 8803 8820 8842
refl 8813
law 8844
subst 8816 8812 8803 8843 8845
+ 8809 1
+ 51 8832
= 8847 8848
+ 51 5
+ 8850 1
+ 51 8
= 8851 8852
all 8853
spec 23 51 2207
spec 8854 8802 8855
spec 8849 51 8856
subst 8811 8813 8804 8846 8857
s 8803
= 1 8810
+ 8803 0
s 8861
+ 8809 0
s 8863
= 8864 193
add0 8803
law 8866
refl 8862
law 8868
subst 8865 8861 8803 8867 8869
addS 8803 0
law 8871
subst 8811 8862 8859 8870 8872
refl 8807
law 8874
subst 8860 8807 8859 8873 8875
= 8796 1
+ 8818 446
+ 51 597
+ 8879 590
= 8880 1
+ 51 6396
+ 51 7941
= 8883 313
spec 8826 446 8827
refl 8882
law 8886
subst 8884 6396 8802 8885 8887
+ 8879 1
+ 51 2561
= 8889 8890
spec 8854 590 8855
spec 8891 446 8892
subst 8881 8882 8803 8888 8893
= 8796 3940
= 1022 1
= 1 8822
= 8822 1
+ 590 0
s 8899
s 2949
= 8901 193
add0 590
law 8903
refl 8900
law 8905
subst 8902 8899 590 8904 8906
addS 590 0
law 8908
subst 8898 8900 848 8907 8909
refl 3937
law 8911
subst 8897 3937 848 8910 8912
subst 8896 3937 8818 8828 8913
refl 8794
law 8915
subst 8895 848 8818 8914 8916
subst 8877 8878 8803 8894 8917
subst 8798 8794 8803 8918 8800
subst 8806 8859 8807 8876 8919
subst 8806 8807 8804 8858 8920
subst 8805 8795 8804 8921 8800
+ 8818 3923
+ 8879 8818
= 8924 1
+ 590 3923
+ 51 8926
+ 597 8818
+ 51 8928
= 8929 313
= 8928 1
+ 597 313
= 8932 8890
+ 765 8
+ 765 1
+ 5 8935
= 8934 8936
all 8937
spec 34 590 2207
spec 8938 51 8939
spec 8933 446 8940
subst 8931 8882 8803 8888 8941
refl 8927
law 8943
subst 8930 8926 8803 8942 8944
spec 8891 3923 8892
subst 8925 8927 8804 8945 8946
+ 8818 638
+ 8879 848
= 8949 8889
= 848 1
= 1 3937
= 3937 1
+ 446 0
s 8954
= 8900 193
add0 446
law 8957
refl 8955
law 8959
subst 8956 8954 446 8958 8960
addS 446 0
law 8962
subst 8953 8955 638 8961 8963
refl 3935
law 8965
subst 8952 3935 638 8964 8966
subst 8951 3935 3923 3943 8967
refl 8948
law 8969
subst 8950 638 3923 8968 8970
+ 1 848
= 8092 8972
refl 8090
law 8974
subst 8973 848 8818 8914 8975
subst 8793 8948 8923 8971 8976
subst 8793 8923 8804 8947 8977
subst 8793 8804 8795 8922 8978
subst 8793 8795 1022 8801 8979
mp 8091 8792 8980
= 740 1650
imp 8982 89
all 8983
imp 8984 89
+ 1655 112
= 17 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
imp 8993 89
imp 1647 8994
imp 8995 89
imp 8996 89
imp 258 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
* 1648 112
s 9006
+ 9007 1
= 9008 1811
imp 9009 89
all 9010
imp 9011 89
+ 1816 9006
= 17 9013
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 9012 9018
imp 9019 89
imp 9020 89
imp 1808 9021
imp 9022 89
imp 9023 89
imp 258 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9005 9032
spec 888 597 2207
spec 9033 17 9034
mp 1348 9035 2207
mp 8089 8981 9036
= 740 1323
imp 9038 89
all 9039
imp 9040 89
+ 1328 112
= 17 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9041 9047
imp 9048 89
imp 9049 89
imp 1320 9050
imp 9051 89
imp 9052 89
imp 258 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
* 1321 112
s 9062
+ 9063 1
= 9064 1744
imp 9065 89
all 9066
imp 9067 89
+ 1749 9062
= 17 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
imp 9076 89
imp 1741 9077
imp 9078 89
imp 9079 89
imp 258 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9061 9088
spec 888 590 2207
spec 9089 5 9090
mp 1372 9091 2207
mp 8062 9037 9092
= 740 1189
imp 9094 89
all 9095
imp 9096 89
+ 1194 112
= 17 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 9097 9103
imp 9104 89
imp 9105 89
imp 1186 9106
imp 9107 89
imp 9108 89
imp 258 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
* 1187 112
s 9118
+ 9119 1
= 9120 1923
imp 9121 89
all 9122
imp 9123 89
+ 1928 9118
= 17 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 9124 9130
imp 9131 89
imp 9132 89
imp 1920 9133
imp 9134 89
imp 9135 89
imp 258 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9117 9144
spec 888 446 2207
spec 9145 1 9146
mp 7909 9147 2207
mp 8035 9093 9148
* 8007 1120
* 9150 1837
= 9151 1
* 5 8004
* 9153 127
* 848 9154
* 1120 1
* 9156 112
* 638 9157
+ 9155 9158
* 17 1120
* 9160 446
* 1022 9161
* 8007 5
* 9163 127
* 848 9164
+ 9162 9165
= 9166 1
* 848 17
* 638 17
+ 9168 9169
* 1022 112
* 848 112
+ 9171 9172
* 193 112
= 9173 9174
= 1 765
= 1 8796
subst 9177 8794 597 2207 8916
refl 597
law 9179
subst 9176 597 8794 9178 9180
= 9173 1
* 17 446
* 17 590
+ 9183 9184
+ 17 9185
+ 17 9186
* 8795 17
* 8797 112
= 1 9189
= 9189 1
* 8804 17
+ 51 8809
* 9193 112
= 9194 1
* 51 17
* 8803 17
+ 9196 9197
* 51 112
* 8809 112
+ 9199 9200
= 9201 1
+ 17 9197
+ 112 9200
= 9204 113
= 9200 1
* 8802 17
+ 9196 9207
* 8808 112
+ 9199 9209
= 9210 1
+ 17 9207
+ 112 9209
= 9213 113
= 9209 1
* 446 17
* 590 17
+ 9216 9217
* 590 112
* 597 112
+ 9219 9220
= 9221 1
+ 9183 9217
* 112 590
+ 9224 9220
+ 9224 1
= 9225 9226
* 597 1
* 1 597
= 9228 9229
spec 66 590 2207
spec 9230 17 9231
refl 9223
law 9233
subst 9227 9217 9184 9232 9234
+ 1 9220
= 9221 9236
* 590 1
* 1 590
= 9238 9239
spec 66 446 2207
spec 9240 17 9241
refl 9218
law 9243
subst 9237 9216 9183 9242 9244
subst 9222 9223 9185 9235 9245
* 8808 1
+ 9238 9228
= 9247 9248
* 8835 1
+ 9228 59
= 9250 9251
all 9252
spec 80 446 2207
spec 9253 590 9254
spec 9249 17 9255
subst 9215 9218 9185 9246 9256
refl 9212
law 9258
subst 9214 9207 9185 9257 9259
+ 1 9209
= 9210 9261
spec 56 17 2207
refl 9208
law 9264
subst 9262 9196 17 9263 9265
subst 9211 9212 9186 9260 9266
* 8809 1
+ 55 9247
= 9268 9269
* 8850 1
+ 55 59
= 9271 9272
all 9273
spec 80 51 2207
spec 9274 8802 9275
spec 9270 17 9276
subst 9206 9208 9186 9267 9277
refl 9203
law 9279
subst 9205 9197 9186 9278 9280
+ 1 9200
= 9201 9282
refl 9198
law 9284
subst 9283 9196 17 9263 9285
subst 9202 9203 9187 9281 9286
* 9193 1
+ 55 9268
= 9288 9289
spec 9274 8803 9275
spec 9290 17 9291
subst 9195 9198 9187 9287 9292
* 1 112
= 9189 9294
refl 9188
law 9296
subst 9295 8795 8804 8921 9297
subst 9191 9192 9187 9293 9298
subst 9190 9188 9187 9299 9297
+ 17 9184
+ 17 9183
+ 9301 9302
* 112 597
+ 112 9304
+ 112 9224
+ 9305 9306
= 9307 1
+ 9184 9302
+ 17 9309
+ 9304 9306
+ 112 9311
= 9312 113
= 9311 1
+ 9184 9183
+ 17 9315
+ 9304 9224
+ 112 9317
= 9318 113
+ 9304 1
+ 1 9304
= 9320 9321
spec 15 9184 2207
spec 9322 9183 9323
refl 9316
law 9325
subst 9319 9315 9185 9324 9326
+ 9304 113
+ 112 9320
= 9328 9329
* 127 765
+ 9331 8
+ 9331 1
+ 5 9333
= 9332 9334
all 9335
spec 34 9184 2207
spec 9336 17 9337
spec 9330 9183 9338
subst 9314 9316 9186 9327 9339
refl 9310
law 9341
subst 9313 9309 9186 9340 9342
+ 9305 1
= 9344 9329
spec 3952 9184 3953
spec 9345 9302 9346
subst 9308 9310 9187 9343 9347
+ 9301 9169
+ 9305 9172
= 9350 9344
= 9172 1
* 3923 17
* 8818 112
= 9354 1
+ 9196 9216
+ 9199 9219
= 9357 1
+ 17 9216
+ 112 9219
= 9360 113
refl 9359
law 9362
subst 9361 9216 9183 9242 9363
+ 1 9219
= 9357 9365
refl 9356
law 9367
subst 9366 9196 17 9263 9368
subst 9358 9359 9302 9364 9369
* 8818 1
+ 55 9238
= 9371 9372
spec 9274 446 9275
spec 9373 17 9374
subst 9355 9356 9302 9370 9375
= 9172 9294
refl 9169
law 9378
subst 9377 638 3923 8968 9379
subst 9352 9353 9302 9376 9380
refl 9349
law 9382
subst 9351 9169 9302 9381 9383
+ 1 9172
= 9173 9385
= 9171 1
* 8818 17
* 8879 112
= 9389 1
+ 9196 9217
+ 9199 9220
= 9392 1
+ 17 9217
+ 112 9220
= 9395 113
refl 9394
law 9397
subst 9396 9217 9184 9232 9398
= 9392 9236
refl 9391
law 9401
subst 9400 9196 17 9263 9402
subst 9393 9394 9301 9399 9403
* 8879 1
+ 55 9228
= 9405 9406
spec 9274 590 9275
spec 9407 17 9408
subst 9390 9391 9301 9404 9409
= 9171 9294
refl 9168
law 9412
subst 9411 848 8818 8914 9413
subst 9387 9388 9301 9410 9414
refl 9170
law 9416
subst 9386 9168 9301 9415 9417
subst 9182 9349 9303 9384 9418
subst 9182 9303 9187 9348 9419
subst 9182 9187 9188 9300 9420
subst 9175 8794 597 9181 9421
* 1022 1
+ 9423 9165
= 9424 9173
= 1 9161
+ 590 638
= 9427 597
imp 6895 1028
imp 2704 7782
imp 9430 89
imp 9431 89
imp 6901 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 6900 9446
imp 9447 89
imp 9429 9448
imp 9449 89
= 4616 765
imp 9451 89
all 9452
imp 9453 89
= 446 0
imp 9454 9455
= 8935 798
imp 9457 89
all 9458
imp 9459 89
+ 1179 112
= 9461 1084
= 637 2679
imp 9463 89
all 9464
imp 9465 89
+ 2684 127
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
imp 9474 89
imp 2676 9475
imp 9476 89
imp 9477 89
imp 258 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
* 59 798
= 9487 17
imp 9488 89
imp 1146 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 9494 89
imp 4660 9495
imp 9496 89
imp 9497 89
imp 9462 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9460 9512
imp 9513 89
imp 9456 9514
imp 9515 89
+ 597 848
= 9517 765
= 2463 1650
imp 9519 89
all 9520
imp 9521 89
+ 1655 590
= 17 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9522 9528
imp 9529 89
imp 9530 89
imp 1647 9531
imp 9532 89
imp 9533 89
imp 258 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
* 70 446
= 9543 112
imp 8144 9544
imp 1348 9545
imp 9542 9546
imp 9518 9547
imp 9516 9548
= 4789 798
imp 9550 89
all 9551
imp 9552 89
= 590 0
imp 9553 9554
+ 798 1
= 9556 1036
imp 9557 89
all 9558
imp 9559 89
+ 1084 112
= 9561 1047
= 637 4635
imp 9563 89
all 9564
imp 9565 89
+ 4640 127
= 17 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9566 9572
imp 9573 89
imp 9574 89
imp 4633 9575
imp 9576 89
imp 9577 89
imp 258 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
* 59 1036
= 9587 17
imp 9588 89
imp 1146 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9594 89
imp 4833 9595
imp 9596 89
imp 9597 89
imp 9562 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9560 9612
imp 9613 89
imp 9555 9614
imp 9615 89
+ 765 1022
= 9617 798
= 1023 1087
imp 9619 89
all 9620
imp 9621 89
+ 1092 597
= 17 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9622 9628
imp 9629 89
imp 9630 89
imp 1083 9631
imp 9632 89
imp 9633 89
imp 258 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
= 2045 127
imp 8272 9643
imp 2355 9644
imp 9642 9645
imp 9618 9646
imp 9616 9647
all 9648
= 8492 1036
imp 9650 89
all 9651
imp 9652 89
= 597 0
imp 9653 9654
+ 1036 1
= 9656 1179
imp 9657 89
all 9658
imp 9659 89
+ 1047 112
= 9661 1076
= 169 8386
imp 9663 89
all 9664
imp 9665 89
imp 9666 297
all 9667
all 9668
* 4532 5
s 9670
= 1046 9671
imp 9672 89
all 9673
imp 9674 89
* 1 9671
+ 9676 446
= 17 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9675 9682
imp 9683 89
imp 9684 89
imp 9669 9685
imp 9686 89
imp 9687 89
imp 258 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
= 637 4808
imp 9697 89
all 9698
imp 9699 89
+ 4813 127
= 17 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 9700 9706
imp 9707 89
imp 9708 89
imp 4806 9709
imp 9710 89
imp 9711 89
imp 258 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
* 59 1179
= 9721 17
imp 9722 89
imp 1146 9723
imp 9724 89
imp 9725 89
imp 9720 9726
imp 9727 89
imp 9728 89
imp 9696 9729
imp 9730 89
imp 9731 89
imp 9662 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9660 9746
imp 9747 89
imp 9655 9748
imp 9749 89
+ 798 1222
= 9751 1036
imp 8372 4179
imp 1112 9753
imp 1075 9754
imp 9752 9755
imp 9750 9756
all 9757
all 9758
= 8605 1179
imp 9760 89
all 9761
imp 9762 89
= 765 0
imp 9763 9764
+ 1179 1
= 9766 1084
imp 9767 89
all 9768
imp 9769 89
+ 1076 112
= 9771 1038
= 169 8499
imp 9773 89
all 9774
imp 9775 89
imp 9776 297
all 9777
all 9778
* 4732 5
s 9780
= 1046 9781
imp 9782 89
all 9783
imp 9784 89
* 1 9781
+ 9786 446
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9785 9792
imp 9793 89
imp 9794 89
imp 9779 9795
imp 9796 89
imp 9797 89
imp 258 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
= 637 9671
imp 9807 89
all 9808
imp 9809 89
+ 9676 127
= 17 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9810 9816
imp 9817 89
imp 9818 89
imp 9669 9819
imp 9820 89
imp 9821 89
imp 258 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
* 59 1084
= 9831 17
imp 9832 89
imp 1146 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
imp 9838 89
imp 9806 9839
imp 9840 89
imp 9841 89
imp 9772 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9770 9856
imp 9857 89
imp 9765 9858
imp 9859 89
imp 1146 1148
imp 2630 9861
imp 2704 9862
imp 6901 9863
imp 9860 9864
all 9865
all 9866
all 9867
+ 1048 1
= 9869 1084
imp 9870 89
all 9871
imp 9872 89
imp 9873 1028
+ 1084 1
= 9875 1047
imp 9876 89
all 9877
imp 9878 89
+ 1038 112
= 9880 2395
= 169 8612
imp 9882 89
all 9883
imp 9884 89
imp 9885 297
all 9886
all 9887
* 8387 5
s 9889
= 1046 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 446
= 17 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
imp 9903 89
imp 9888 9904
imp 9905 89
imp 9906 89
imp 258 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
= 637 9781
imp 9916 89
all 9917
imp 9918 89
+ 9786 127
= 17 9920
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 9919 9925
imp 9926 89
imp 9927 89
imp 9779 9928
imp 9929 89
imp 9930 89
imp 258 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 1152
imp 9940 89
imp 9941 89
imp 9915 9942
imp 9943 89
imp 9944 89
imp 9881 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9879 9959
imp 9960 89
imp 9874 9961
imp 9962 89
imp 9486 1252
imp 4660 9964
imp 9462 9965
imp 9963 9966
all 9967
all 9968
all 9969
all 9970
+ 2677 1
= 9972 590
imp 9973 89
all 9974
imp 9975 89
imp 9976 1028
= 1030 1076
imp 9978 89
all 9979
imp 9980 89
= 1035 2569
= 169 8718
imp 9983 89
all 9984
imp 9985 89
imp 9986 297
all 9987
all 9988
* 8500 5
s 9990
= 1046 9991
imp 9992 89
all 9993
imp 9994 89
* 1 9991
+ 9996 446
= 17 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9995 10002
imp 10003 89
imp 10004 89
imp 9989 10005
imp 10006 89
imp 10007 89
imp 258 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 1155
imp 10017 89
imp 10018 89
imp 9982 10019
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
imp 10030 89
all 10031
imp 10032 89
imp 9981 10033
imp 10034 89
imp 9977 10035
imp 10036 89
= 1177 1047
imp 4833 1253
imp 10038 10039
imp 10037 10040
all 10041
all 10042
all 10043
all 10044
all 10045
spec 1262 597 2207
spec 10046 590 10047
spec 9971 127 10048
spec 9868 638 10049
spec 9759 17 10050
spec 9649 5 10051
spec 9549 8004 10052
mp 9450 10053 2207
= 9517 1
subst 9177 8794 8803 8918 8916
= 9517 2561
refl 9427
law 10058
subst 10057 638 3923 8968 10059
subst 10055 8926 8803 8942 10060
subst 10055 8803 8794 10056 10061
subst 10055 8794 597 2207 10062
mp 9428 10054 10063
mp 1348 10064 2207
mp 1372 10065 2207
mp 8035 10066 9148
refl 9154
law 10068
subst 9426 9154 17 10067 10069
* 848 1
+ 9171 10071
= 10072 9173
= 1 9164
= 8794 597
imp 6926 4139
imp 6957 4183
imp 10077 89
imp 10078 89
imp 2704 10079
imp 10080 89
imp 10081 89
imp 6933 10082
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
imp 10093 89
all 10094
imp 10095 89
imp 6931 10096
imp 10097 89
imp 10076 10098
imp 10099 89
= 4616 1222
imp 10101 89
all 10102
imp 10103 89
imp 10104 1028
= 2659 798
imp 10106 89
all 10107
imp 10108 89
= 8158 1084
imp 8183 1152
imp 10111 89
imp 10112 89
imp 4660 10113
imp 10114 89
imp 10115 89
imp 10110 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10109 10130
imp 10131 89
imp 10105 10132
imp 10133 89
= 8796 765
* 8145 127
= 10136 112
imp 9117 10137
imp 8089 10138
imp 9542 10139
imp 10135 10140
imp 10134 10141
= 4789 1187
imp 10143 89
all 10144
imp 10145 89
imp 10146 9455
= 4616 1036
imp 10148 89
all 10149
imp 10150 89
= 8284 1047
imp 8309 9492
imp 10153 89
imp 10154 89
imp 4833 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10151 10172
imp 10173 89
imp 10147 10174
imp 10175 89
+ 1222 597
= 10177 798
= 1373 127
imp 9061 10179
imp 4591 10180
imp 9642 10181
imp 10178 10182
imp 10176 10183
all 10184
= 8492 1321
imp 10186 89
all 10187
imp 10188 89
imp 10189 9554
= 4789 1179
imp 10191 89
all 10192
imp 10193 89
= 8384 1076
imp 8446 9592
imp 10196 89
imp 10197 89
imp 9696 10198
imp 10199 89
imp 10200 89
imp 10195 10201
imp 10202 89
imp 10203 89
all 10204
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
imp 10194 10215
imp 10216 89
imp 10190 10217
imp 10218 89
+ 1187 765
= 10220 1036
imp 9005 2046
imp 5583 10222
imp 1075 10223
imp 10221 10224
imp 10219 10225
all 10226
all 10227
= 8605 1648
imp 10229 89
all 10230
imp 10231 89
imp 10232 9654
= 8492 1084
imp 10234 89
all 10235
imp 10236 89
= 8497 1038
imp 8559 9726
imp 10239 89
imp 10240 89
imp 9806 10241
imp 10242 89
imp 10243 89
imp 10238 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10237 10258
imp 10259 89
imp 10233 10260
imp 10261 89
imp 1146 4179
imp 6957 10263
imp 2704 10264
imp 6933 10265
imp 10262 10266
all 10267
all 10268
all 10269
= 9869 1085
imp 10271 89
all 10272
imp 10273 89
imp 10274 1028
= 8605 1047
imp 10276 89
all 10277
imp 10278 89
= 8610 2395
imp 9915 8675
imp 10281 89
imp 10282 89
imp 10280 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10279 10297
imp 10298 89
imp 10275 10299
imp 10300 89
imp 8183 1252
imp 4660 10302
imp 10110 10303
imp 10301 10304
all 10305
all 10306
all 10307
all 10308
spec 10046 848 10047
spec 10309 112 10310
spec 10270 446 10311
spec 10228 17 10312
spec 10185 1120 10313
spec 10142 1 10314
mp 10100 10315 2207
mp 10075 10316 2207
mp 1348 10317 2207
mp 8062 10318 9092
mp 7909 10319 2207
refl 9157
law 10321
subst 10074 9157 17 10320 10322
subst 10073 17 9157 10323 9417
subst 9425 17 9154 10070 10324
subst 9167 9170 8007 9422 10325
* 5 112
* 1 10327
* 112 446
* 5 10329
* 1 10330
* 446 590
* 112 10332
* 5 10333
* 1 10334
* 5 9224
* 1 10336
* 5 127
* 1 10338
* 127 446
* 5 10340
* 1 10341
* 127 10332
* 5 10343
* 1 10344
* 127 590
* 5 10346
* 1 10347
+ 10345 10348
+ 10342 10349
+ 10339 10350
+ 10337 10351
+ 10335 10352
+ 10331 10353
+ 10328 10354
= 1 9166
+ 10335 10337
+ 10331 10357
+ 10328 10358
+ 10351 10359
* 5 9183
* 17 10332
* 5 10362
* 590 597
* 446 10364
* 17 10365
* 5 10366
* 446 597
* 17 10368
* 5 10369
+ 10367 10370
+ 10363 10371
+ 10361 10372
* 17 127
* 5 10374
* 17 10346
* 5 10376
* 127 10364
* 17 10378
* 5 10379
* 127 597
* 17 10381
* 5 10382
+ 10380 10383
+ 10377 10384
+ 10375 10385
+ 10373 10386
= 10387 1
+ 10337 10350
+ 10335 10389
+ 10331 10390
+ 10328 10391
+ 10339 10392
+ 10383 10372
+ 10380 10394
+ 10377 10395
+ 10375 10396
+ 10361 10397
= 10398 1
+ 10339 10391
+ 10328 10400
+ 10361 10396
+ 10375 10402
+ 10375 1
= 10403 10404
= 10402 1
+ 10339 10390
+ 10331 10407
+ 10361 10395
+ 10377 10409
+ 10377 1
= 10410 10411
= 10409 1
+ 10339 10389
+ 10335 10414
+ 10361 10394
+ 10380 10416
+ 10380 1
= 10417 10418
+ 10383 1
+ 10361 10420
+ 10361 1
+ 10383 10422
= 10421 10423
* 17 9224
+ 10425 8
+ 10425 1
+ 5 10427
= 10426 10428
all 10429
spec 34 10339 2207
spec 10430 10337 10431
spec 10424 10350 10432
refl 10415
law 10434
subst 10419 10414 10352 10433 10435
+ 10361 10418
+ 10380 10422
= 10437 10438
spec 10430 10335 10431
spec 10439 10389 10440
subst 10413 10415 10353 10436 10441
refl 10408
law 10443
subst 10412 10407 10353 10442 10444
+ 10361 10411
+ 10377 10422
= 10446 10447
spec 10430 10331 10431
spec 10448 10390 10449
subst 10406 10408 10354 10445 10450
refl 10401
law 10452
subst 10405 10400 10354 10451 10453
+ 10361 10404
+ 10375 10422
= 10455 10456
spec 10430 10328 10431
spec 10457 10391 10458
subst 10399 10401 10355 10454 10459
+ 10350 10359
+ 10339 10461
+ 10372 10386
+ 10361 10463
= 10464 10422
= 10463 1
+ 10337 10349
+ 10335 10467
+ 10331 10468
+ 10328 10469
+ 10342 10470
+ 10383 10371
+ 10380 10472
+ 10377 10473
+ 10375 10474
+ 10363 10475
= 10476 1
+ 10342 10469
+ 10328 10478
+ 10363 10474
+ 10375 10480
= 10481 10404
= 10480 1
+ 10342 10468
+ 10331 10484
+ 10363 10473
+ 10377 10486
= 10487 10411
= 10486 1
+ 10342 10467
+ 10335 10490
+ 10363 10472
+ 10380 10492
= 10493 10418
+ 10363 10420
+ 10363 1
+ 10383 10496
= 10495 10497
* 112 10364
* 17 10499
+ 10500 8
+ 10500 1
+ 5 10502
= 10501 10503
all 10504
spec 34 10342 2207
spec 10505 10337 10506
spec 10498 10349 10507
refl 10491
law 10509
subst 10494 10490 10389 10508 10510
+ 10363 10418
+ 10380 10496
= 10512 10513
spec 10505 10335 10506
spec 10514 10467 10515
subst 10489 10491 10390 10511 10516
refl 10485
law 10518
subst 10488 10484 10390 10517 10519
+ 10363 10411
+ 10377 10496
= 10521 10522
spec 10505 10331 10506
spec 10523 10468 10524
subst 10483 10485 10391 10520 10525
refl 10479
law 10527
subst 10482 10478 10391 10526 10528
+ 10363 10404
+ 10375 10496
= 10530 10531
spec 10505 10328 10506
spec 10532 10469 10533
subst 10477 10479 10392 10529 10534
+ 10349 10359
+ 10342 10536
+ 10371 10386
+ 10363 10538
= 10539 10496
= 10538 1
+ 10337 10348
+ 10335 10542
+ 10331 10543
+ 10328 10544
+ 10345 10545
+ 10383 10370
+ 10380 10547
+ 10377 10548
+ 10375 10549
+ 10367 10550
= 10551 1
+ 10345 10544
+ 10328 10553
+ 10367 10549
+ 10375 10555
= 10556 10404
= 10555 1
+ 10345 10543
+ 10331 10559
+ 10367 10548
+ 10377 10561
= 10562 10411
= 10561 1
+ 10345 10542
+ 10335 10565
+ 10367 10547
+ 10380 10567
= 10568 10418
+ 10367 10420
+ 10367 1
+ 10383 10571
= 10570 10572
* 597 765
* 590 10574
* 112 10575
* 17 10576
+ 10577 8
+ 10577 1
+ 5 10579
= 10578 10580
all 10581
spec 34 10345 2207
spec 10582 10337 10583
spec 10573 10348 10584
refl 10566
law 10586
subst 10569 10565 10467 10585 10587
+ 10367 10418
+ 10380 10571
= 10589 10590
spec 10582 10335 10583
spec 10591 10542 10592
subst 10564 10566 10468 10588 10593
refl 10560
law 10595
subst 10563 10559 10468 10594 10596
+ 10367 10411
+ 10377 10571
= 10598 10599
spec 10582 10331 10583
spec 10600 10543 10601
subst 10558 10560 10469 10597 10602
refl 10554
law 10604
subst 10557 10553 10469 10603 10605
+ 10367 10404
+ 10375 10571
= 10607 10608
spec 10582 10328 10583
spec 10609 10544 10610
subst 10552 10554 10470 10606 10611
+ 10348 10359
+ 10345 10613
+ 10370 10386
+ 10367 10615
= 10616 10571
= 10615 1
+ 10348 10358
+ 10328 10619
+ 10370 10385
+ 10375 10621
= 10622 10404
= 10621 1
+ 10348 10357
+ 10331 10625
+ 10370 10384
+ 10377 10627
= 10628 10411
= 10627 1
+ 10348 10337
+ 10335 10631
+ 10370 10383
+ 10380 10633
= 10634 10418
+ 10370 1
+ 1 10370
= 10636 10637
spec 15 10348 2207
spec 10638 10337 10639
refl 10632
law 10641
subst 10635 10631 10542 10640 10642
+ 10370 10418
+ 10380 10636
= 10644 10645
* 590 765
* 112 10647
* 17 10648
+ 10649 8
+ 10649 1
+ 5 10651
= 10650 10652
all 10653
spec 34 10348 2207
spec 10654 10335 10655
spec 10646 10337 10656
subst 10630 10632 10543 10643 10657
refl 10626
law 10659
subst 10629 10625 10543 10658 10660
+ 10370 10411
+ 10377 10636
= 10662 10663
spec 10654 10331 10655
spec 10664 10357 10665
subst 10624 10626 10544 10661 10666
refl 10620
law 10668
subst 10623 10619 10544 10667 10669
+ 10370 10404
+ 10375 10636
= 10671 10672
spec 10654 10328 10655
spec 10673 10358 10674
subst 10618 10620 10545 10670 10675
refl 10614
law 10677
subst 10617 10613 10545 10676 10678
+ 10371 1
+ 10367 10636
= 10680 10681
+ 10577 5
+ 10683 1
= 10684 10578
all 10685
spec 23 10345 2207
spec 10686 10348 10687
spec 10682 10359 10688
subst 10541 10614 10546 10679 10689
subst 10541 10546 10470 10612 10690
refl 10537
law 10692
subst 10540 10536 10470 10691 10693
+ 10372 1
+ 10363 10680
= 10695 10696
+ 10500 5
+ 10698 1
= 10699 10501
all 10700
spec 23 10342 2207
spec 10701 10349 10702
spec 10697 10359 10703
subst 10466 10537 10471 10694 10704
subst 10466 10471 10392 10535 10705
refl 10462
law 10707
subst 10465 10461 10392 10706 10708
+ 10373 1
+ 10361 10695
= 10710 10711
+ 10425 5
+ 10713 1
= 10714 10426
all 10715
spec 23 10339 2207
spec 10716 10350 10717
spec 10712 10359 10718
subst 10388 10462 10393 10709 10719
subst 10388 10393 10355 10460 10720
+ 10351 9158
+ 10373 9165
= 10723 10710
= 9165 1
+ 10328 10337
* 3923 10726
+ 10375 10383
* 8818 10728
= 10729 1
+ 10331 10335
+ 10726 10731
+ 10377 10380
+ 10728 10733
= 10734 1
+ 10337 10731
+ 10328 10736
+ 10383 10733
+ 10375 10738
= 10739 10404
= 10738 1
+ 10337 10335
+ 10331 10742
+ 10383 10380
+ 10377 10744
= 10745 10411
+ 1 10383
= 10420 10747
spec 15 10337 2207
spec 10748 10335 10749
refl 10743
law 10751
subst 10746 10742 10357 10750 10752
+ 10383 10411
+ 10377 10420
= 10754 10755
* 446 765
* 112 10757
* 17 10758
+ 10759 8
+ 10759 1
+ 5 10761
= 10760 10762
all 10763
spec 34 10337 2207
spec 10764 10331 10765
spec 10756 10335 10766
subst 10741 10743 10358 10753 10767
refl 10737
law 10769
subst 10740 10736 10358 10768 10770
+ 10728 1
+ 10375 10420
= 10772 10773
* 17 10329
+ 10775 5
+ 10776 1
+ 10775 8
= 10777 10778
all 10779
spec 23 10328 2207
spec 10780 10337 10781
spec 10774 10731 10782
subst 10735 10737 10359 10771 10783
* 51 10726
* 446 10726
+ 10785 10786
* 51 10728
* 590 10728
+ 10788 10789
= 10790 1
+ 10726 10786
+ 10728 10789
= 10793 10772
= 10789 1
* 446 10328
* 446 10337
+ 10796 10797
* 590 10375
* 590 10383
+ 10799 10800
= 10801 1
+ 10331 10797
+ 10377 10800
= 10804 10411
= 10800 1
* 446 10336
* 1 10807
* 590 10382
* 5 10809
= 10810 59
= 10809 1
* 446 9224
* 5 10813
* 590 10381
* 17 10815
= 10816 70
= 10815 1
* 10329 590
* 10346 1
* 127 9238
= 10820 10821
* 446 5
* 10823 1
* 446 59
= 10824 10825
all 10826
spec 86 112 2207
spec 10827 446 10828
spec 10822 590 10829
* 446 112
* 10831 590
* 590 127
* 10833 597
= 10834 9229
spec 9240 112 9241
refl 10832
law 10837
subst 10835 10831 10329 10836 10838
= 1 10834
* 10833 1
* 127 1
* 590 10842
= 10841 10843
* 597 5
* 10845 1
* 597 59
= 10846 10847
all 10848
spec 86 446 2207
spec 10849 112 10850
spec 10844 590 10851
subst 10840 10832 10813 10852 10838
subst 10818 10832 10819 10839 10853
subst 10818 10819 10333 10830 10854
refl 10814
law 10856
subst 10817 10813 10333 10855 10857
* 5 446
* 10859 9224
* 9184 1
* 17 9238
= 10861 10862
* 148 1
* 112 59
= 10864 10865
all 10866
spec 86 5 2207
spec 10867 446 10868
spec 10863 9224 10869
* 10823 9224
* 9217 10381
* 1 10381
= 10872 10873
spec 9240 5 9241
refl 10871
law 10876
subst 10874 10823 10859 10875 10877
= 1 10872
* 9217 1
* 590 70
= 10880 10881
spec 10849 5 10850
spec 10882 9224 10883
subst 10879 10871 10807 10884 10877
subst 10812 10871 10860 10878 10885
subst 10812 10860 10814 10870 10886
subst 10812 10814 10334 10858 10887
refl 10808
law 10889
subst 10811 10807 10334 10888 10890
* 1 446
* 10892 10336
* 5 590
* 10894 1
* 5 9238
= 10895 10896
spec 86 1 2207
spec 85 446 10898
spec 10897 10336 10899
* 446 1
* 10901 10336
* 590 5
* 10903 10382
* 1 10382
= 10904 10905
spec 9240 1 9241
refl 10902
law 10908
subst 10906 10901 10892 10907 10909
= 1 10904
* 10903 1
* 590 59
= 10912 10913
spec 10849 1 10850
spec 10914 10336 10915
subst 10911 10902 10797 10916 10909
subst 10806 10902 10893 10910 10917
subst 10806 10893 10808 10900 10918
subst 10806 10808 10335 10891 10919
refl 10803
law 10921
subst 10805 10797 10335 10920 10922
+ 1 10800
= 10801 10924
= 10799 1
* 446 10327
* 1 10927
* 590 10374
* 5 10929
= 10930 59
= 10929 1
* 5 10831
* 17 10833
= 10934 70
refl 10933
law 10936
subst 10935 10831 10329 10836 10937
* 10859 112
spec 10863 112 10869
* 10823 112
* 9217 127
* 1 127
= 10942 10943
refl 10941
law 10945
subst 10944 10823 10859 10875 10946
= 1 10942
spec 10882 112 10883
subst 10948 10941 10927 10949 10946
subst 10932 10941 10939 10947 10950
subst 10932 10939 10933 10940 10951
subst 10932 10933 10330 10938 10952
refl 10928
law 10954
subst 10931 10927 10330 10953 10955
* 10892 10327
spec 10897 10327 10899
* 10901 10327
* 10903 10374
* 1 10374
= 10960 10961
refl 10959
law 10963
subst 10962 10901 10892 10907 10964
= 1 10960
spec 10914 10327 10915
subst 10966 10959 10796 10967 10964
subst 10926 10959 10957 10965 10968
subst 10926 10957 10928 10958 10969
subst 10926 10928 10331 10956 10970
refl 10798
law 10972
subst 10925 10796 10331 10971 10973
subst 10802 10803 10731 10923 10974
* 590 10404
+ 10799 9238
= 10976 10977
* 597 8
+ 10845 9228
= 10979 10980
all 10981
spec 74 446 2207
spec 10982 10328 10983
spec 10978 10337 10984
subst 10795 10798 10731 10975 10985
refl 10792
law 10987
subst 10794 10786 10731 10986 10988
+ 1 10789
= 10790 10990
= 10788 1
* 51 10328
* 51 10337
+ 10993 10994
* 51 10375
* 51 10383
+ 10996 10997
= 10998 1
+ 10328 10994
+ 10375 10997
= 11001 10404
spec 56 10337 2207
refl 11000
law 11004
subst 11002 10994 10337 11003 11005
+ 1 10997
= 10998 11007
spec 56 10328 2207
refl 10995
law 11010
subst 11008 10993 10328 11009 11011
subst 10999 11000 10726 11006 11012
* 51 10404
+ 10996 55
= 11014 11015
* 51 8
+ 244 55
= 11017 11018
all 11019
spec 74 51 2207
spec 11020 10328 11021
spec 11016 10337 11022
subst 10992 10995 10726 11013 11023
refl 10787
law 11025
subst 10991 10785 10726 11024 11026
subst 10791 10792 10732 10989 11027
spec 9373 10726 9374
subst 10730 10787 10732 11028 11029
subst 10730 10732 10359 10784 11030
* 3923 9157
* 8818 9164
= 11033 9371
= 9164 1
* 1 10894
+ 64 11036
* 11037 112
* 5 17
* 17 597
* 5 11040
+ 11039 11041
* 11042 127
= 11043 1
* 64 112
* 11036 112
+ 11045 11046
* 11039 127
* 11041 127
+ 11048 11049
= 11050 1
+ 10328 11046
+ 10375 11049
= 11053 10404
= 11049 1
* 10894 112
* 1 11056
* 11040 127
* 5 11058
= 11059 59
= 11058 1
* 5 9219
* 597 127
* 17 11063
= 11064 70
spec 9230 112 9231
refl 11062
law 11067
subst 11065 9219 9224 11066 11068
* 11040 1
* 17 9228
= 11070 11071
spec 10867 590 10868
spec 11072 112 11073
subst 11061 11062 10336 11069 11074
refl 11057
law 11076
subst 11060 11056 10336 11075 11077
* 11041 1
* 5 11070
= 11079 11080
spec 85 10894 10898
spec 11081 112 11082
subst 11055 11057 10337 11078 11083
refl 11052
law 11085
subst 11054 11046 10337 11084 11086
+ 1 11049
= 11050 11088
* 11039 1
* 5 70
= 11090 11091
spec 85 5 10898
spec 11092 112 11093
refl 11047
law 11095
subst 11089 11045 10328 11094 11096
subst 11051 11052 10726 11087 11097
* 11042 1
+ 11090 11079
= 11099 11100
* 17 112
+ 11102 5
* 11103 1
* 11102 1
+ 11105 59
= 11104 11106
all 11107
spec 80 64 2207
spec 11108 11036 11109
spec 11101 112 11110
subst 11044 11047 10726 11098 11111
= 9164 10943
= 9163 1
+ 5 10894
* 11115 1
+ 17 11040
* 11117 5
= 11118 1
+ 59 10895
* 11040 5
+ 69 11121
= 11122 1
+ 64 10895
+ 11039 11121
+ 11039 1
= 11125 11126
= 11121 1
* 5 9239
* 5 597
* 17 11130
= 11131 1
* 64 590
spec 11092 590 11093
* 69 597
= 11135 9229
* 1 17
= 70 11137
spec 66 5 2207
spec 11138 1 11139
refl 2045
law 11141
subst 11136 59 64 11140 11142
= 1 11135
spec 10867 1 10868
spec 84 590 11145
subst 11144 2045 11129 11146 11142
subst 11132 2045 11133 11143 11147
subst 11132 11133 11036 11134 11148
* 17 10845
= 11150 70
spec 9230 1 9231
refl 10896
law 11153
subst 11151 9238 9239 11152 11154
spec 11072 1 11073
subst 11128 10896 11129 11155 11156
subst 11128 11129 11036 11149 11157
refl 11124
law 11159
subst 11127 10895 11036 11158 11160
+ 1 11121
= 11122 11162
refl 11120
law 11164
subst 11163 59 64 11140 11165
subst 11123 11124 11037 11161 11166
* 11117 1
+ 70 11070
= 11168 11169
* 135 1
+ 335 59
= 11171 11172
all 11173
spec 80 5 2207
spec 11174 10894 11175
spec 11170 1 11176
subst 11119 11120 11037 11167 11177
= 9163 64
= 8007 1
* 8818 5
* 8879 17
= 11182 1
+ 244 10903
* 597 17
+ 9196 11185
= 11186 1
+ 5 10903
+ 17 11185
= 11189 25
spec 9230 5 9231
refl 11188
law 11192
subst 11190 10903 10894 11191 11193
+ 1 11185
= 11186 11195
spec 56 5 2207
refl 11184
law 11198
subst 11196 244 5 11197 11199
subst 11187 11188 11115 11194 11200
spec 9407 5 9408
subst 11183 11184 11115 11201 11202
= 8007 11137
refl 1120
law 11205
subst 11204 848 8818 8914 11206
subst 11180 11181 11115 11203 11207
refl 9156
law 11209
subst 11179 1120 11115 11208 11210
subst 11114 11116 11037 11178 11211
subst 11113 9156 11037 11212 10322
subst 11035 11038 10726 11112 11213
refl 11032
law 11215
subst 11034 9157 10726 11214 11216
* 1 9164
= 9165 11218
refl 9158
law 11220
subst 11219 638 3923 8968 11221
subst 10725 11032 10727 11217 11222
subst 10725 10727 10359 11031 11223
refl 10722
law 11225
subst 10724 9158 10359 11224 11226
+ 1 9165
= 9166 11228
= 9162 1
+ 10339 10342
* 8818 11231
+ 10361 10363
* 8879 11233
= 11234 1
+ 11231 10349
+ 11233 1
+ 10361 10496
= 11237 11238
spec 10716 10342 10717
spec 11239 10349 11240
* 51 11231
* 590 11231
+ 11242 11243
* 51 11233
* 597 11233
+ 11245 11246
= 11247 1
+ 11231 11243
+ 11233 11246
= 11250 11237
= 11246 1
+ 10348 10345
spec 10638 10345 10639
* 590 10339
* 590 10342
+ 11255 11256
* 597 10361
* 597 10363
+ 11258 11259
= 11260 1
+ 10348 11256
+ 10370 11259
= 11263 10636
= 11259 1
* 590 10341
* 1 11266
* 597 10362
* 5 11268
= 11269 59
= 11268 1
* 590 10340
* 5 11272
* 597 10332
* 17 11274
= 11275 70
= 11274 1
* 590 446
* 127 11278
* 597 590
* 446 11280
= 11281 10901
spec 9230 446 9231
refl 11279
law 11284
subst 11282 11278 10332 11283 11285
* 10346 446
* 10368 1
* 446 9228
= 11288 11289
all 10914
spec 86 127 2207
spec 11291 590 11292
spec 11290 446 11293
* 10833 446
* 597 446
* 11296 590
= 11297 9239
spec 9230 127 9231
refl 11295
law 11300
subst 11298 10833 10346 11299 11301
= 1 11297
* 11296 1
* 597 10901
= 11304 11305
* 765 5
* 11307 1
* 765 59
= 11308 11309
all 11310
spec 86 590 2207
spec 11311 127 11312
spec 11306 446 11313
subst 11303 11295 11272 11314 11301
subst 11277 11295 11287 11302 11315
subst 11277 11287 11279 11294 11316
subst 11277 11279 10343 11286 11317
refl 11273
law 11319
subst 11276 11272 10343 11318 11320
* 10894 10340
spec 11072 10340 11073
* 10903 10340
* 11185 10332
* 1 10332
= 11325 11326
refl 11324
law 11328
subst 11327 10903 10894 11191 11329
= 1 11325
* 11185 1
* 597 70
= 11332 11333
spec 11311 5 11312
spec 11334 10340 11335
subst 11331 11324 11266 11336 11329
subst 11271 11324 11322 11330 11337
subst 11271 11322 11273 11323 11338
subst 11271 11273 10344 11321 11339
refl 11267
law 11341
subst 11270 11266 10344 11340 11342
* 9239 10341
* 11130 1
* 5 9228
= 11345 11346
spec 85 590 10898
spec 11347 10341 11348
* 9238 10341
* 10845 10362
* 1 10362
= 11351 11352
refl 11350
law 11354
subst 11353 9238 9239 11152 11355
= 1 11351
spec 11311 1 11312
spec 10848 10341 11358
subst 11357 11350 11256 11359 11355
subst 11265 11350 11344 11356 11360
subst 11265 11344 11267 11349 11361
subst 11265 11267 10345 11343 11362
refl 11262
law 11364
subst 11264 11256 10345 11363 11365
+ 1 11259
= 11260 11367
= 11258 1
* 590 10338
* 1 11370
* 597 9183
* 5 11372
= 11373 59
= 11372 1
* 5 10833
* 17 11296
= 11377 70
refl 11376
law 11379
subst 11378 10833 10346 11299 11380
* 10894 127
spec 11072 127 11073
* 10903 127
* 11185 446
= 11385 10892
refl 11384
law 11387
subst 11386 10903 10894 11191 11388
= 1 11385
spec 11334 127 11335
subst 11390 11384 11370 11391 11388
subst 11375 11384 11382 11389 11392
subst 11375 11382 11376 11383 11393
subst 11375 11376 10347 11381 11394
refl 11371
law 11396
subst 11374 11370 10347 11395 11397
* 9239 10338
spec 11347 10338 11348
* 9238 10338
* 10845 9183
* 1 9183
= 11402 11403
refl 11401
law 11405
subst 11404 9238 9239 11152 11406
= 1 11402
spec 10848 10338 11358
subst 11408 11401 11255 11409 11406
subst 11369 11401 11399 11407 11410
subst 11369 11399 11371 11400 11411
subst 11369 11371 10348 11398 11412
refl 11257
law 11414
subst 11368 11255 10348 11413 11415
subst 11261 11262 11253 11366 11416
* 597 10422
+ 11258 9228
= 11418 11419
* 765 8
* 765 1
+ 11307 11422
= 11421 11423
all 11424
spec 74 590 2207
spec 11425 10339 11426
spec 11420 10342 11427
subst 11252 11257 11253 11417 11428
subst 11252 11253 10349 11254 11429
refl 11249
law 11431
subst 11251 11243 10349 11430 11432
+ 1 11246
= 11247 11434
= 11245 1
* 51 10339
* 51 10342
+ 11437 11438
* 51 10361
* 51 10363
+ 11440 11441
= 11442 1
+ 10339 11438
+ 10361 11441
= 11445 10422
spec 56 10342 2207
refl 11444
law 11448
subst 11446 11438 10342 11447 11449
+ 1 11441
= 11442 11451
spec 56 10339 2207
refl 11439
law 11454
subst 11452 11437 10339 11453 11455
subst 11443 11444 11231 11450 11456
* 51 10422
+ 11440 55
= 11458 11459
spec 11020 10339 11021
spec 11460 10342 11461
subst 11436 11439 11231 11457 11462
refl 11244
law 11464
subst 11435 11242 11231 11463 11465
subst 11248 11249 11236 11433 11466
spec 9407 11231 9408
subst 11235 11244 11236 11467 11468
subst 11235 11236 10351 11241 11469
* 8818 9154
* 8879 9161
= 11472 9405
= 9161 1
* 1 10859
+ 64 11475
* 11476 127
* 5 9184
+ 11039 11478
* 11479 446
= 11480 1
* 64 127
* 11475 127
+ 11482 11483
* 11039 446
* 11478 446
+ 11485 11486
= 11487 1
+ 10339 11483
+ 10361 11486
= 11490 10422
= 11486 1
* 10859 127
* 1 11493
* 9184 446
* 5 11495
= 11496 59
= 11495 1
* 446 127
* 5 11499
* 17 11278
= 11501 70
spec 9240 127 9241
refl 11500
law 11504
subst 11502 11499 10340 11503 11505
spec 10863 127 10869
subst 11498 11500 10341 11506 11507
refl 11494
law 11509
subst 11497 11493 10341 11508 11510
* 11478 1
* 5 10861
= 11512 11513
spec 85 10859 10898
spec 11514 127 11515
subst 11492 11494 10342 11511 11516
refl 11489
law 11518
subst 11491 11483 10342 11517 11519
+ 1 11486
= 11487 11521
spec 11092 127 11093
refl 11484
law 11524
subst 11522 11482 10339 11523 11525
subst 11488 11489 11231 11520 11526
* 11479 1
+ 11090 11512
= 11528 11529
spec 11108 11475 11109
spec 11530 127 11531
subst 11481 11484 11231 11527 11532
= 9161 10892
= 9160 1
+ 1 10892
* 5 11536
* 17 11115
= 11538 1
* 5 10892
+ 59 11540
* 17 10894
+ 69 11542
= 11543 1
+ 64 11540
+ 11039 11542
= 11546 11126
= 11542 1
* 64 446
spec 11092 446 11093
* 69 590
= 11551 9239
refl 1373
law 11553
subst 11552 59 64 11140 11554
= 1 11551
spec 84 446 11145
subst 11556 1373 11540 11557 11554
subst 11548 1373 11549 11555 11558
subst 11548 11549 11475 11550 11559
refl 11545
law 11561
subst 11547 11540 11475 11560 11562
+ 1 11542
= 11543 11564
refl 11541
law 11566
subst 11565 59 64 11140 11567
subst 11544 11545 11476 11563 11568
* 112 8
+ 148 335
= 11570 11571
all 11572
spec 74 5 2207
spec 11573 1 11574
spec 72 10892 11575
subst 11539 11541 11476 11569 11576
= 9160 70
= 1120 1
* 3923 1
= 11181 1
+ 55 10901
= 11184 1
+ 1 10901
= 11188 8
refl 11584
law 11586
subst 11585 10901 10892 10907 11587
+ 1 10903
= 11184 11589
spec 56 1 2207
refl 11582
law 11592
subst 11590 55 1 11591 11593
subst 11583 11584 11536 11588 11594
spec 9373 1 9374
subst 11581 11582 11536 11595 11596
= 1120 64
refl 8004
law 11599
subst 11598 638 3923 8968 11600
subst 11579 11580 11536 11597 11601
refl 9153
law 11603
subst 11578 8004 11536 11602 11604
subst 11535 11537 11476 11577 11605
subst 11534 9153 11476 11606 10069
subst 11474 11477 11231 11533 11607
refl 11471
law 11609
subst 11473 9154 11231 11608 11610
* 1 9161
= 9162 11612
refl 9155
law 11614
subst 11613 848 8818 8914 11615
subst 11230 11471 11232 11611 11616
subst 11230 11232 10351 11470 11617
refl 9159
law 11619
subst 11229 9155 10351 11618 11620
subst 9167 10722 10360 11227 11621
subst 9167 10360 10355 10721 11622
subst 10356 9159 10355 11623 11620
* 5 10332
* 1 11625
+ 11626 11036
+ 11475 11627
+ 64 11628
+ 112 127
* 11629 11630
* 17 10364
* 5 11632
+ 11633 11041
+ 11478 11634
+ 11039 11635
+ 127 446
* 11636 11637
= 11638 1
+ 10328 10339
+ 11640 10391
+ 10375 10361
+ 11642 10396
= 11643 1
+ 11642 1
= 11645 10456
spec 10780 10339 10781
spec 11646 10391 11647
subst 11644 10401 10355 10454 11648
* 64 11630
* 11628 11630
+ 11650 11651
* 11039 11637
* 11635 11637
+ 11653 11654
= 11655 1
+ 11640 11651
+ 11642 11654
= 11658 11645
= 11654 1
+ 10331 10342
+ 11661 10468
+ 10377 10363
+ 11663 10473
= 11664 1
+ 11663 1
= 11666 10522
* 112 10368
* 17 11668
+ 11669 5
+ 11670 1
+ 11669 8
= 11671 11672
all 11673
spec 23 10331 2207
spec 11674 10342 11675
spec 11667 10468 11676
subst 11665 10485 10391 10520 11677
* 11475 11630
* 11627 11630
+ 11679 11680
* 11478 11637
* 11634 11637
+ 11682 11683
= 11684 1
+ 11661 11680
+ 11663 11683
= 11687 11666
= 11683 1
+ 10335 10345
+ 11690 10542
+ 10380 10367
+ 11692 10547
= 11693 1
+ 11692 1
= 11695 10590
* 446 10574
* 112 11697
* 17 11698
+ 11699 5
+ 11700 1
+ 11699 8
= 11701 11702
all 11703
spec 23 10335 2207
spec 11704 10345 11705
spec 11696 10542 11706
subst 11694 10566 10468 10588 11707
* 11626 11630
* 11036 11630
+ 11709 11710
* 11633 11637
* 11041 11637
+ 11712 11713
= 11714 1
+ 11690 11710
+ 11692 11713
= 11717 11695
= 11713 1
* 11036 127
+ 11046 11720
* 11041 446
+ 11049 11722
= 11723 1
+ 10337 11720
+ 10383 11722
= 11726 10420
= 11722 1
* 1 11382
* 11040 446
* 5 11730
= 11731 59
= 11730 1
subst 11733 11376 10347 11381 11383
refl 11729
law 11735
subst 11732 11382 10347 11734 11736
spec 11081 127 11082
subst 11728 11729 10348 11737 11738
refl 11725
law 11740
subst 11727 11720 10348 11739 11741
+ 1 11722
= 11723 11743
refl 11721
law 11745
subst 11744 11046 10337 11084 11746
subst 11724 11725 10542 11742 11747
* 11041 128
+ 11049 11079
= 11749 11750
* 112 765
* 17 11752
* 11753 8
* 11753 5
* 11753 1
+ 11755 11756
= 11754 11757
all 11758
spec 74 11036 2207
spec 11759 112 11760
spec 11751 127 11761
subst 11719 11721 10542 11748 11762
refl 11716
law 11764
subst 11718 11710 10542 11763 11765
+ 1 11713
= 11714 11767
= 11712 1
* 11626 112
* 11626 127
+ 11770 11771
* 11633 127
* 11633 446
+ 11773 11774
= 11775 1
+ 10335 11771
+ 10380 11774
= 11778 10418
= 11774 1
* 11625 127
* 1 11781
* 11632 446
* 5 11783
= 11784 59
= 11783 1
* 10332 127
* 5 11787
* 10364 446
* 17 11789
= 11790 70
= 11789 1
* 446 10346
* 590 10368
= 11794 1
* 10340 590
* 10332 1
* 446 9238
= 11797 11798
spec 11291 446 11292
spec 11799 590 11800
* 11499 590
* 11278 597
= 11803 9229
refl 11802
law 11805
subst 11804 11499 10340 11503 11806
= 1 11803
* 11278 1
* 590 10901
= 11809 11810
spec 10849 127 10850
spec 11811 590 11812
subst 11808 11802 11793 11813 11806
subst 11795 11802 11796 11807 11814
subst 11795 11796 10343 11801 11815
* 446 10833
* 590 11296
= 11818 9238
refl 11817
law 11820
subst 11819 10833 10346 11299 11821
* 10364 1
* 590 9228
= 11823 11824
spec 10849 590 10850
spec 11825 127 11826
subst 11792 11817 11793 11822 11827
subst 11792 11793 10343 11816 11828
refl 11788
law 11830
subst 11791 11787 10343 11829 11831
* 11632 1
* 17 11823
= 11833 11834
spec 10867 10332 10868
spec 11835 127 11836
subst 11786 11788 10344 11832 11837
refl 11782
law 11839
subst 11785 11781 10344 11838 11840
* 11633 1
* 5 11833
= 11842 11843
spec 85 11625 10898
spec 11844 127 11845
subst 11780 11782 10345 11841 11846
refl 11777
law 11848
subst 11779 11771 10345 11847 11849
+ 1 11774
= 11775 11851
= 11773 1
* 11625 112
* 1 11854
* 11632 127
* 5 11856
= 11857 59
= 11856 1
* 10332 112
* 5 11860
* 10364 127
* 17 11862
= 11863 70
= 11862 1
* 446 9219
* 590 11063
= 11867 9238
refl 11866
law 11869
subst 11868 9219 9224 11066 11870
spec 11825 112 11826
subst 11865 11866 10813 11871 11872
subst 11865 10813 10333 10855 11873
refl 11861
law 11875
subst 11864 11860 10333 11874 11876
spec 11835 112 11836
subst 11859 11861 10334 11877 11878
refl 11855
law 11880
subst 11858 11854 10334 11879 11881
spec 11844 112 11845
subst 11853 11855 10335 11882 11883
refl 11772
law 11885
subst 11852 11770 10335 11884 11886
subst 11776 11777 11690 11850 11887
* 11633 128
+ 11773 11842
= 11889 11890
* 112 10574
* 17 11892
* 11893 8
* 11893 5
* 11893 1
+ 11895 11896
= 11894 11897
all 11898
spec 74 11626 2207
spec 11899 112 11900
spec 11891 127 11901
subst 11769 11772 11690 11888 11902
refl 11711
law 11904
subst 11768 11709 11690 11903 11905
subst 11715 11716 11691 11766 11906
* 11634 1
+ 11842 11079
= 11908 11909
+ 11893 5
* 11911 1
+ 11896 59
= 11912 11913
all 11914
spec 80 11626 2207
spec 11915 11036 11916
spec 11910 11630 11917
subst 11689 11711 11691 11907 11918
subst 11689 11691 10468 11708 11919
refl 11686
law 11921
subst 11688 11680 10468 11920 11922
+ 1 11683
= 11684 11924
= 11682 1
* 11475 112
+ 11927 11483
* 11478 127
+ 11929 11486
= 11930 1
+ 10331 11483
+ 10377 11486
= 11933 10411
refl 11932
law 11935
subst 11934 11483 10342 11517 11936
= 11930 11521
= 11929 1
* 1 10939
* 9184 127
* 5 11941
= 11942 59
= 11941 1
subst 11944 10933 10330 10938 10940
refl 11940
law 11946
subst 11943 10939 10330 11945 11947
spec 11514 112 11515
subst 11939 11940 10331 11948 11949
refl 11928
law 11951
subst 11938 11927 10331 11950 11952
subst 11931 11932 11661 11937 11953
* 11478 128
+ 11929 11512
= 11955 11956
* 17 9304
* 11958 8
* 11958 5
* 11958 1
+ 11960 11961
= 11959 11962
all 11963
spec 74 11475 2207
spec 11964 112 11965
spec 11957 127 11966
subst 11926 11928 11661 11954 11967
refl 11681
law 11969
subst 11925 11679 11661 11968 11970
subst 11685 11686 11662 11923 11971
* 11635 1
+ 11512 11908
= 11973 11974
+ 11958 5
* 11976 1
+ 11961 59
= 11977 11978
all 11979
spec 80 11475 2207
spec 11980 11627 11981
spec 11975 11630 11982
subst 11660 11681 11662 11972 11983
subst 11660 11662 10391 11678 11984
refl 11657
law 11986
subst 11659 11651 10391 11985 11987
+ 1 11654
= 11655 11989
= 11653 1
+ 11045 11482
+ 11048 11485
= 11993 1
+ 10328 11482
+ 10375 11485
= 11996 10404
refl 11995
law 11998
subst 11997 11482 10339 11523 11999
+ 1 11485
= 11993 12001
refl 11992
law 12003
subst 12002 11045 10328 11094 12004
subst 11994 11995 11640 12000 12005
* 11039 128
+ 11048 11090
= 12007 12008
* 11102 8
* 11102 5
+ 12011 11105
= 12010 12012
all 12013
spec 74 64 2207
spec 12014 112 12015
spec 12009 127 12016
subst 11991 11992 11640 12006 12017
refl 11652
law 12019
subst 11990 11650 11640 12018 12020
subst 11656 11657 11641 11988 12021
* 11636 1
+ 11090 11973
= 12023 12024
spec 11108 11628 11109
spec 12025 11630 12026
subst 11639 11652 11641 12022 12027
subst 11639 11641 10355 11649 12028
* 11629 1436
* 11636 1837
= 12031 12023
+ 1 446
= 2203 12033
spec 15 127 2207
spec 12034 112 12035
refl 12030
law 12037
subst 12032 1436 11630 12036 12038
* 1 1837
= 9151 12040
= 9150 1
* 11115 11536
* 11117 11115
= 12044 1
+ 11476 11627
+ 11479 1
+ 11478 1
+ 11039 12048
= 12047 12049
+ 11103 1
+ 11102 8
= 12051 12052
all 12053
spec 23 64 2207
spec 12054 11475 12055
spec 12050 11627 12056
* 10894 11536
+ 11537 12058
* 11040 11115
+ 11538 12060
= 12061 1
+ 11476 12058
+ 11479 12060
= 12064 12047
= 12060 1
+ 11036 11626
+ 11041 1
+ 1 11041
= 12068 12069
spec 15 11036 2207
spec 12070 11626 12071
* 10894 10892
+ 10895 12073
* 11040 10894
+ 11121 12075
= 12076 1
+ 11036 12073
+ 11041 12075
= 12079 12068
= 12075 1
* 5 11326
* 5 10364
* 17 12083
= 12084 1
* 64 10332
spec 11092 10332 11093
* 59 10332
* 69 10364
* 1 10364
= 12089 12090
refl 12088
law 12092
subst 12091 59 64 11140 12093
= 1 12089
spec 84 10332 11145
subst 12095 12088 12082 12096 12093
subst 12085 12088 12086 12094 12097
subst 12085 12086 11626 12087 12098
* 590 10892
* 5 12100
* 597 10894
* 17 12102
= 12103 70
= 12102 1
* 1 11278
* 5 11280
= 12107 59
refl 12106
law 12109
subst 12108 11278 10332 11283 12110
* 9239 446
spec 11347 446 11348
* 9238 446
* 10845 590
= 12115 9239
refl 12114
law 12117
subst 12116 9238 9239 11152 12118
= 1 12115
spec 10848 446 11358
subst 12120 12114 12100 12121 12118
subst 12105 12114 12112 12119 12122
subst 12105 12112 12106 12113 12123
subst 12105 12106 11326 12111 12124
refl 12101
law 12126
subst 12104 12100 11326 12125 12127
spec 11072 10892 11073
subst 12081 12101 12082 12128 12129
subst 12081 12082 11626 12099 12130
refl 12078
law 12132
subst 12080 12073 11626 12131 12133
+ 1 12075
= 12076 12135
refl 12074
law 12137
subst 12136 10895 11036 11158 12138
subst 12077 12078 12067 12134 12139
* 11040 8
+ 11121 11070
= 12141 12142
* 11752 8
* 11752 5
* 11752 1
+ 12145 12146
= 12144 12147
all 12148
spec 74 10894 2207
spec 12149 1 12150
spec 12143 10892 12151
subst 12066 12074 12067 12140 12152
subst 12066 12067 11627 12072 12153
refl 12063
law 12155
subst 12065 12058 11627 12154 12156
+ 1 12060
= 12061 12158
refl 12059
law 12160
subst 12159 11537 11476 11577 12161
subst 12062 12063 12046 12157 12162
spec 11170 11536 11176
subst 12045 12059 12046 12163 12164
subst 12045 12046 11629 12057 12165
* 11115 8004
* 11117 1120
= 12168 11168
refl 12167
law 12170
subst 12169 8004 11536 11602 12171
* 1 1120
= 9150 12173
refl 8005
law 12175
subst 12174 1120 11115 11208 12176
subst 12042 12167 12043 12172 12177
subst 12042 12043 11629 12166 12178
refl 8006
law 12180
subst 12041 8005 11629 12179 12181
subst 9152 12030 11631 12039 12182
subst 9152 11631 10355 12029 12183
subst 9152 10355 9159 11624 12184
subst 9152 9159 8007 10326 12185
mp 8008 9149 12186
mp 8003 2207 12187
intro 12188
gen 12189
mp 7911 7912 12190
intro 12191
dne 12192
mp 7971 2207 12193
intro 12194
gen 12195
mp 7911 7912 12196
intro 12197
dne 12198
mp 7937 2207 12199
intro 12200
gen 12201
mp 7911 7912 12202
intro 12203
dne 12204
intro 12205
intro 12206
intro 12207
gen 12208
gen 12209
gen 12210
gen 12211
gen 12212
mp 1875 7885 12213
intro 12214
imp 262 1545
= 2 17
imp 12217 89
all 12218
imp 12219 89
= 1547 446
imp 1461 1605
imp 12222 89
imp 12223 89
imp 12221 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12220 12238
imp 12239 89
imp 12216 12240
imp 12241 89
* 55 51
= 12243 1
+ 0 5
= 12245 5
+ 0 17
= 12247 17
= 12243 5
= 740 0
imp 12250 89
all 12251
imp 12252 89
imp 12253 1545
= 2 112
imp 12255 89
all 12256
imp 12257 89
= 1547 590
imp 1214 1605
imp 12260 89
imp 12261 89
imp 12259 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12258 12276
imp 12277 89
imp 12254 12278
imp 12279 89
imp 12249 12280
imp 978 12281
imp 312 12282
imp 1016 12283
imp 12248 12284
= 1547 112
imp 1598 5297
imp 1146 12287
imp 1596 12288
imp 7639 12289
imp 12286 12290
all 12291
+ 0 127
= 12293 127
= 740 1470
imp 12295 89
all 12296
imp 12297 89
+ 1475 112
= 17 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12298 12304
imp 12305 89
imp 12306 89
imp 1468 12307
imp 12308 89
imp 12309 89
imp 258 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 5323 1545
imp 1675 1605
imp 12320 89
imp 12321 89
imp 5329 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 5328 12336
imp 12337 89
imp 12319 12338
imp 12339 89
imp 1598 12340
imp 12318 12341
imp 1596 12342
imp 1572 12343
imp 12294 12344
all 12345
all 12346
imp 5381 1545
imp 2497 1605
imp 12349 89
imp 12350 89
imp 5387 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 5386 12365
imp 12366 89
imp 12348 12367
imp 12368 89
imp 1598 12369
imp 1146 12370
imp 1596 12371
imp 1461 12372
imp 12221 12373
all 12374
all 12375
all 12376
= 1023 0
imp 12378 89
all 12379
imp 12380 89
imp 12381 1028
= 2 597
imp 12383 89
all 12384
imp 12385 89
= 1547 1036
imp 1596 1152
imp 12388 89
imp 12389 89
imp 1075 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12386 12407
imp 12408 89
imp 12382 12409
imp 12410 89
imp 1251 12411
imp 1146 12412
imp 1596 12413
imp 1214 12414
imp 12259 12415
all 12416
all 12417
all 12418
all 12419
spec 7853 0 7854
spec 12420 51 12421
spec 12377 5 12422
spec 12347 1 12423
spec 12292 51 12424
spec 12285 1 12425
spec 3 5 2207
mp 12246 12426 12427
mp 847 12428 2207
mp 312 12429 2207
mp 847 12430 2207
* 244 51
= 12432 1
= 12432 52
refl 12243
law 12435
subst 12434 55 1 11591 12436
subst 12433 52 1 7870 12437
mp 12244 12431 12438
mp 12242 2207 12439
intro 12440
gen 12441
mp 891 7569 12442
intro 12443
dne 12444
gen 12445
mp 1627 12215 12446
intro 12447
spec 181 590 2207
= 2561 5
imp 12450 89
all 12451
imp 12452 89
= 2659 5
imp 12454 89
all 12455
imp 12456 89
imp 12453 12457
imp 6895 12458
= 4616 17
imp 12460 89
all 12461
imp 12462 89
= 4616 5
imp 12464 89
all 12465
imp 12466 89
imp 108 12467
imp 12463 12468
all 12469
spec 125 848 2207
spec 12470 446 12471
spec 12459 590 12472
mp 1027 12473 2207
spec 1032 112 2207
mp 1178 12475 2207
intro 12476
mp 1034 12474 12477
mp 7773 12449 12478
intro 12479
dne 12480
intro 12481
mp 1029 2207 12482
+ 765 590
= 12484 798
imp 9117 4180
imp 12486 89
imp 12487 89
imp 2355 12488
imp 12489 89
imp 12490 89
imp 2497 12491
imp 12492 89
imp 12493 89
imp 12485 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
spec 1170 112 2207
+ 597 446
= 12507 765
= 1023 1650
imp 12509 89
all 12510
imp 12511 89
+ 1655 597
= 17 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12512 12518
imp 12519 89
imp 12520 89
imp 1647 12521
imp 12522 89
imp 12523 89
imp 258 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 9643 89
imp 7909 12533
imp 12534 89
imp 12535 89
imp 1699 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
imp 12541 89
imp 12508 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
spec 12503 17 2207
= 5753 597
= 2463 1323
imp 12553 89
all 12554
imp 12555 89
+ 1328 590
= 17 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12556 12562
imp 12563 89
imp 12564 89
imp 1320 12565
imp 12566 89
imp 12567 89
imp 258 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 9544 89
imp 12318 12577
imp 12578 89
imp 12579 89
imp 1214 12580
imp 12581 89
imp 12582 89
imp 12576 12583
imp 12584 89
imp 12585 89
imp 12552 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
spec 12548 5 2207
spec 12589 1 2207
mp 1178 2207 2207
mp 1214 2207 2207
mp 1249 2207 2207
mp 1146 2207 2207
mp 1251 12597 2207
intro 12598
mp 1271 12596 12599
intro 12600
mp 1274 12595 12601
intro 12602
mp 1277 12594 12603
intro 12604
mp 1280 12593 12605
intro 12606
mp 12591 12592 12607
intro 12608
mp 12550 12551 12609
intro 12610
mp 12505 12506 12611
intro 12612
intro 12613
mp 1173 12483 12614
intro 12615
intro 12616
intro 12617
intro 12618
intro 12619
intro 12620
gen 12621
gen 12622
gen 12623
gen 12624
gen 12625
gen 12626
gen 12627
mp 1540 12448 12628
intro 12629
intro 6138
mp 1435 2207 12631
spec 181 5 2207
= 740 5
imp 12634 89
all 12635
imp 12636 89
imp 108 12637
imp 1267 12638
imp 108 6759
imp 6191 12640
all 12641
spec 125 6 2207
spec 12642 1 12643
spec 12639 5 12644
mp 186 12645 2207
mp 204 12646 2207
mp 7573 12633 12647
intro 12648
dne 12649
intro 12650
mp 1522 12632 12651
intro 12652
intro 12653
gen 12654
gen 12655
mp 1528 12630 12656
intro 12657
= 127 112
imp 1146 89
all 12660
spec 892 17 2207
= 446 127
= 69 193
imp 12664 89
all 12665
= 59 0
imp 12667 89
spec 198 59 2207
= 0 59
imp 326 6130
spec 189 0 2207
spec 12671 59 12672
= 313 148
imp 12674 89
all 12675
imp 12676 89
imp 326 12677
imp 571 12678
spec 333 5 2207
spec 12679 1 12680
imp 9061 326
spec 991 590 2207
spec 12682 5 12683
mp 1372 12684 2207
mp 322 12681 12685
imp 12318 326
spec 991 112 2207
spec 12687 1 12688
mp 1146 12689 2207
mp 326 12686 12690
mp 330 12673 12691
= 1 69
refl 59
law 12694
subst 12693 59 0 2207 12695
mp 12670 12692 12696
intro 12697
mp 12668 12669 12698
= 590 446
* 590 193
* 446 193
= 12701 12702
* 597 193
= 12704 12701
= 597 590
imp 12705 12706
* 765 193
= 12708 221
= 765 5
imp 12709 12710
all 12711
spec 229 590 2207
spec 12712 446 12713
spec 12707 1 12714
= 9228 9238
* 597 430
= 12717 1
* 446 69
* 430 597
= 12720 1
= 127 1
* 69 446
* 430 590
= 12724 1
* 590 430
= 1 12726
= 12726 1
* 446 11039
* 590 11102
= 12730 1
* 5 9216
* 17 9219
= 12733 70
refl 12732
law 12735
subst 12734 9216 9183 9242 12736
* 10859 17
spec 10863 17 10869
* 10823 17
* 9217 112
= 12741 9294
refl 12740
law 12743
subst 12742 10823 10859 10875 12744
= 1 12741
spec 10882 17 10883
subst 12746 12740 12729 12747 12744
subst 12731 12740 12738 12745 12748
subst 12731 12738 12732 12739 12749
subst 12731 12732 10361 12737 12750
= 12726 9238
= 335 9294
spec 66 17 2207
spec 12753 5 12754
refl 12719
law 12756
subst 12752 69 11039 12755 12757
subst 12728 12729 10361 12751 12758
subst 12727 12719 10361 12759 12757
* 17 335
= 11105 12761
spec 10867 17 10868
spec 12762 446 12763
= 12724 9239
refl 12723
law 12766
subst 12765 69 11039 12755 12767
subst 12725 11485 10361 12764 12768
subst 12725 10361 12719 12760 12769
= 1 12724
= 3292 765
= 2133 798
* 335 590
= 12774 127
imp 7909 12775
imp 9542 12776
imp 9642 12777
imp 12773 12778
imp 9616 12779
= 3230 1036
= 2659 1050
imp 12782 89
all 12783
imp 12784 89
+ 1055 765
= 17 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 12785 12791
imp 12792 89
imp 12793 89
imp 1045 12794
imp 12795 89
imp 12796 89
imp 258 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
= 4178 446
imp 9117 12806
imp 1112 12807
imp 12805 12808
imp 12781 12809
imp 9750 12810
all 12811
= 3304 1179
imp 9061 1148
imp 2630 12814
imp 2704 12815
imp 12813 12816
imp 9860 12817
all 12818
all 12819
= 798 0
imp 9873 12821
* 59 1047
= 12823 17
imp 12824 89
imp 1146 12825
imp 12826 89
imp 12827 89
imp 9939 12828
imp 12829 89
imp 12830 89
imp 9915 12831
imp 12832 89
imp 12833 89
imp 9881 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 9879 12848
imp 12849 89
imp 12822 12850
imp 12851 89
imp 1146 9488
imp 9486 12853
imp 4660 12854
imp 9462 12855
imp 12852 12856
all 12857
all 12858
all 12859
= 9972 1047
imp 12861 89
all 12862
imp 12863 89
imp 12864 1028
+ 1047 1
= 12866 1076
imp 12867 89
all 12868
imp 12869 89
+ 2395 112
= 12871 2569
= 637 9890
imp 12873 89
all 12874
imp 12875 89
+ 9895 127
= 17 12877
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 12876 12882
imp 12883 89
imp 12884 89
imp 9888 12885
imp 12886 89
imp 12887 89
imp 258 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12896 1152
imp 12897 89
imp 12898 89
imp 10016 12899
imp 12900 89
imp 12901 89
imp 12872 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12870 12916
imp 12917 89
imp 12865 12918
imp 12919 89
imp 9586 1252
imp 4833 12921
imp 9562 12922
imp 12920 12923
all 12924
all 12925
all 12926
all 12927
+ 4287 1
= 12929 590
imp 12930 89
all 12931
imp 12932 89
imp 12933 1028
= 1030 1038
imp 12935 89
all 12936
imp 12937 89
= 1035 2740
v n23
= 169 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 297
all 12945
all 12946
* 8613 5
s 12948
= 1046 12949
imp 12950 89
all 12951
imp 12952 89
* 1 12949
+ 12954 446
= 17 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 12953 12960
imp 12961 89
imp 12962 89
imp 12947 12963
imp 12964 89
imp 12965 89
imp 258 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 1155
imp 12975 89
imp 12976 89
imp 12939 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12938 12991
imp 12992 89
imp 12934 12993
imp 12994 89
= 1177 1076
imp 9696 1253
imp 12996 12997
imp 12995 12998
all 12999
all 13000
all 13001
all 13002
all 13003
spec 1262 765 2207
spec 13004 597 13005
spec 12928 446 13006
spec 12860 127 13007
spec 12820 112 13008
spec 12812 17 13009
spec 12780 5 13010
mp 9516 13011 2207
mp 12772 13012 2207
mp 9542 13013 2207
mp 1348 13014 2207
mp 1495 13015 2207
subst 12771 12723 112 13016 12767
subst 12722 12723 12719 12770 13017
imp 9454 9554
imp 9486 9592
imp 13020 89
imp 13021 89
imp 4660 13022
imp 13023 89
imp 13024 89
imp 9462 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 9460 13039
imp 13040 89
imp 13019 13041
imp 13042 89
imp 9553 9654
imp 9586 9726
imp 13045 89
imp 13046 89
imp 4833 13047
imp 13048 89
imp 13049 89
imp 9562 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 9560 13064
imp 13065 89
imp 13044 13066
imp 13067 89
* 335 597
= 13069 127
imp 7909 13070
imp 9542 13071
imp 9642 13072
imp 12773 13073
imp 13068 13074
imp 9653 9764
imp 9720 9836
imp 13077 89
imp 13078 89
imp 9696 13079
imp 13080 89
imp 13081 89
imp 9662 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 9660 13096
imp 13097 89
imp 13076 13098
imp 13099 89
= 1147 446
imp 9117 13101
imp 1112 13102
imp 12805 13103
imp 12781 13104
imp 13100 13105
all 13106
imp 9763 12821
imp 9830 12828
imp 13109 89
imp 13110 89
imp 9806 13111
imp 13112 89
imp 13113 89
imp 9772 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 9770 13128
imp 13129 89
imp 13108 13130
imp 13131 89
imp 9061 9488
imp 2630 13133
imp 2704 13134
imp 12813 13135
imp 13132 13136
all 13137
all 13138
= 1036 0
imp 9873 13140
* 59 1076
= 13142 17
imp 13143 89
imp 1146 13144
imp 13145 89
imp 13146 89
imp 9939 13147
imp 13148 89
imp 13149 89
imp 9915 13150
imp 13151 89
imp 13152 89
imp 9881 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 9879 13167
imp 13168 89
imp 13141 13169
imp 13170 89
imp 1146 9588
imp 9486 13172
imp 4660 13173
imp 9462 13174
imp 13171 13175
all 13176
all 13177
all 13178
spec 12928 590 13006
spec 13179 127 13180
spec 13139 112 13181
spec 13107 17 13182
spec 13075 5 13183
mp 13043 13184 2207
mp 12772 13185 2207
mp 9542 13186 2207
mp 1348 13187 2207
mp 1495 13188 2207
subst 12721 112 12719 13018 13189
= 1 12720
* 11039 590
spec 12762 590 12763
= 12720 9229
refl 11551
law 13195
subst 13194 69 11039 12755 13196
subst 12721 13192 11478 13193 13197
subst 13191 11551 11478 13198 13196
* 590 11039
* 597 11102
= 13201 1
* 5 9217
* 17 9220
= 13204 70
refl 13203
law 13206
subst 13205 9217 9184 9232 13207
* 10894 17
spec 11072 17 11073
* 10903 17
* 11185 112
= 13212 9294
refl 13211
law 13214
subst 13213 10903 10894 11191 13215
= 1 13212
spec 11334 17 11335
subst 13217 13211 13200 13218 13215
subst 13202 13211 13209 13216 13219
subst 13202 13209 13203 13210 13220
subst 13202 13203 11478 13208 13221
= 12717 9228
* 590 69
refl 13224
law 13225
subst 13223 69 11039 12755 13226
subst 12718 13200 11478 13222 13227
subst 12718 11478 11551 13199 13228
subst 12718 11551 12719 13190 13229
subst 12716 69 193 2207 13230
mp 12703 12715 13231
mp 12700 2207 13232
intro 13233
gen 13234
mp 12666 12699 13235
intro 13236
dne 13237
mp 12663 2207 13238
intro 13239
gen 13240
mp 12661 12662 13241
intro 13242
dne 13243
mp 12659 2207 13244
intro 13245
gen 13246
mp 7911 7912 13247
intro 13248
dne 13249
mp 6751 2207 13250
intro 13251
gen 13252
mp 7911 7912 13253
intro 13254
dne 13255
mp 37 2207 13256
intro 13257
gen 13258
mp 1310 6768 13259
intro 13260
dne 13261
mp 104 2207 13262
intro 13263
spec 7487 1 7488
mp 1305 13265 2207
mp 1427 13266 2207
subst 4994 1 0 13267 5265
subst 3012 0 1 13268 7491
mp 104 2207 13269
intro 13270
mp 6750 13264 13271
intro 13272
dne 13273
intro 13274
intro 13275
gen 13276
gen 13277
gen 13278
gen 13279
mp 1433 12658 13280
intro 13281
mp 1268 2207 2207
intro 13283
intro 13284
mp 1295 2207 13285
intro 13286
dne 13287
mp 1267 13288 2207
intro 13289
intro 13290
gen 13291
gen 13292
gen 13293
mp 1301 13282 13294
intro 13295
mp 1173 2207 2207
intro 13297
intro 13298
mp 1175 2207 13299
intro 13300
dne 13301
mp 1034 13302 12477
= 12723 112
= 12724 127
* 127 112
* 13306 597
= 13307 446
* 11499 765
= 13309 590
* 11278 798
= 13311 1
= 1 597
= 4616 1050
imp 13314 89
all 13315
imp 13316 89
+ 1055 798
= 17 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 13325 89
imp 1045 13326
imp 13327 89
imp 13328 89
imp 258 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
= 4789 2679
imp 13338 89
all 13339
imp 13340 89
+ 2684 1036
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13341 13347
imp 13348 89
imp 13349 89
imp 2676 13350
imp 13351 89
imp 13352 89
imp 258 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
= 740 2679
imp 13362 89
all 13363
imp 13364 89
+ 2684 112
= 17 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
imp 13373 89
imp 2676 13374
imp 13375 89
imp 13376 89
imp 258 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
= 597 1
imp 13385 13386
imp 13361 13387
= 740 4635
imp 13389 89
all 13390
imp 13391 89
+ 4640 112
= 17 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 13392 13398
imp 13399 89
imp 13400 89
imp 4633 13401
imp 13402 89
imp 13403 89
imp 258 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 104
imp 9586 13413
all 13414
spec 1020 1036 2207
spec 13415 590 13416
spec 13388 17 13417
mp 13337 13418 2207
mp 1075 13419 2207
refl 590
law 13421
subst 13313 590 17 13420 13422
* 10892 798
= 13424 112
= 1 590
= 2659 1087
imp 13427 89
all 13428
imp 13429 89
+ 1092 765
= 17 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13430 13436
imp 13437 89
imp 13438 89
imp 1083 13439
imp 13440 89
imp 13441 89
imp 258 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
= 740 1050
imp 13451 89
all 13452
imp 13453 89
+ 1055 112
= 17 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13454 13460
imp 13461 89
imp 13462 89
imp 1045 13463
imp 13464 89
imp 13465 89
imp 258 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
= 590 1
imp 13474 13475
imp 13337 13476
imp 13385 104
imp 9486 13478
all 13479
spec 1020 798 2207
spec 13480 446 13481
spec 13477 5 13482
mp 13450 13483 2207
mp 1112 13484 2207
refl 446
law 13486
subst 13426 446 5 13485 13487
* 70 798
= 13489 112
= 1 446
= 1023 1323
imp 13492 89
all 13493
imp 13494 89
+ 1328 597
= 17 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13495 13501
imp 13502 89
imp 13503 89
imp 1320 13504
imp 13505 89
imp 13506 89
imp 258 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
= 2659 1650
imp 13516 89
all 13517
imp 13518 89
+ 1655 765
= 17 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 13519 13525
imp 13526 89
imp 13527 89
imp 1647 13528
imp 13529 89
imp 13530 89
imp 258 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
= 446 1
imp 9005 13540
imp 13539 13541
= 740 1087
imp 13543 89
all 13544
imp 13545 89
+ 1092 112
= 17 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13546 13552
imp 13553 89
imp 13554 89
imp 1083 13555
imp 13556 89
imp 13557 89
imp 258 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 104
imp 1112 13567
all 13568
spec 1020 597 2207
spec 13569 127 13570
spec 13542 1 13571
mp 13515 13572 2207
imp 589 297
all 13574
all 13575
* 380 5
s 13577
= 637 13578
imp 13579 89
all 13580
imp 13581 89
* 1 13578
+ 13583 127
= 17 13584
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 13582 13589
imp 13590 89
imp 13591 89
imp 13576 13592
imp 13593 89
imp 13594 89
imp 258 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
+ 798 597
= 1035 13604
+ 1 765
= 4973 13606
= 127 765
imp 13607 13608
= 12033 13
= 446 5
imp 13610 13611
all 13612
spec 46 112 2207
spec 13613 597 13614
spec 13609 798 13615
+ 1036 127
= 13617 1
+ 1036 765
= 1 13619
refl 13604
law 13621
subst 13620 13604 1036 2207 13622
subst 13618 1036 13604 13623 2207
mp 13605 13616 13624
subst 13603 112 597 13625 2207
mp 9061 13573 13626
refl 127
law 13628
subst 13491 127 1 13627 13629
subst 13490 1 127 13630 2207
subst 13425 5 446 13488 13631
subst 13312 17 590 13423 13632
intro 13633
mp 1148 2207 2207
intro 13635
intro 13636
mp 1150 2207 13637
intro 13638
dne 13639
mp 1148 13634 13640
intro 13641
intro 12597
intro 13643
mp 1150 2207 13644
intro 13645
dne 13646
mp 1146 13642 13647
intro 13648
mp 1151 2207 2207
intro 13650
intro 13651
mp 1153 2207 13652
intro 13653
dne 13654
mp 1151 13649 13655
intro 13656
mp 1112 2207 2207
intro 13658
intro 13659
mp 1153 2207 13660
intro 13661
dne 13662
mp 1112 13657 13663
intro 13664
mp 1154 2207 2207
intro 13666
intro 13667
mp 1156 2207 13668
intro 13669
dne 13670
mp 1154 13665 13671
intro 13672
mp 1075 2207 2207
intro 13674
intro 13675
mp 1156 2207 13676
intro 13677
dne 13678
mp 1075 13673 13679
intro 13680
mp 1157 2207 2207
intro 13682
intro 13683
mp 1159 2207 13684
intro 13685
dne 13686
mp 1157 13681 13687
intro 13688
mp 1037 2207 2207
intro 13690
intro 13691
mp 1159 2207 13692
intro 13693
dne 13694
mp 1037 13689 13695
intro 13696
mp 1160 13697 2207
mp 13310 2207 13698
intro 13699
gen 13700
mp 1162 2207 13701
intro 13702
dne 13703
mp 13308 2207 13704
intro 13705
gen 13706
mp 1165 2207 13707
intro 13708
dne 13709
mp 13305 2207 13710
intro 13711
gen 13712
mp 1168 2207 13713
intro 13714
dne 13715
mp 13304 2207 13716
intro 13717
gen 13718
mp 1171 13303 13719
intro 13720
dne 13721
intro 13722
intro 13723
intro 13724
intro 13725
intro 13726
gen 13727
gen 13728
gen 13729
gen 13730
gen 13731
gen 13732
gen 13733
mp 1263 13296 13734
intro 13735
= 169 1022
imp 13737 89
all 13738
imp 13739 89
imp 13740 297
all 13741
all 13742
* 1794 5
s 13744
= 637 13745
imp 13746 89
all 13747
imp 13748 89
* 1 13745
+ 13750 127
= 17 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 13749 13756
imp 13757 89
imp 13758 89
imp 13743 13759
imp 13760 89
imp 13761 89
imp 258 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
= 740 13745
imp 13771 89
all 13772
imp 13773 89
+ 13750 112
= 17 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 13774 13780
imp 13781 89
imp 13782 89
imp 13743 13783
imp 13784 89
imp 13785 89
imp 258 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 104
imp 13770 13795
all 13796
all 13797
imp 1020 13798
all 13799
imp 917 104
imp 1596 13801
all 13802
all 13803
ind 1020
spec 919 1 2207
mp 917 13806 2207
subst 4994 1 51 13807 5265
spec 919 5 2207
mp 1596 13809 2207
subst 3012 51 1 13808 13810
intro 13811
intro 13812
gen 13813
gen 13814
mp 13804 13805 13815
= 17 385
imp 13817 89
imp 1146 13818
imp 13819 89
imp 13820 89
all 13821
= 169 1222
imp 13823 89
all 13824
imp 13825 89
imp 13826 297
all 13827
all 13828
* 4208 5
s 13830
= 740 13831
imp 13832 89
all 13833
imp 13834 89
* 1 13831
+ 13836 112
= 17 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13835 13842
imp 13843 89
imp 13844 89
imp 13829 13845
imp 13846 89
imp 13847 89
imp 258 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
= 5 646
imp 13857 89
imp 12318 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13856 13863
spec 988 17 2207
spec 13864 5 13865
mp 13770 13866 2207
= 17 646
imp 13868 89
imp 12318 13869
imp 13870 89
imp 13871 89
all 13872
= 637 13831
imp 13874 89
all 13875
imp 13876 89
+ 13836 127
= 17 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13877 13883
imp 13884 89
imp 13885 89
imp 13829 13886
imp 13887 89
imp 13888 89
imp 258 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
= 169 1187
imp 13898 89
all 13899
imp 13900 89
imp 13901 297
all 13902
all 13903
* 4275 5
s 13905
= 740 13906
imp 13907 89
all 13908
imp 13909 89
* 1 13906
+ 13911 112
= 17 13912
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 13910 13917
imp 13918 89
imp 13919 89
imp 13904 13920
imp 13921 89
imp 13922 89
imp 258 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
= 5 8004
imp 13932 89
imp 7909 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13931 13938
spec 988 112 2207
spec 13939 5 13940
mp 13897 13941 2207
= 9169 1
mp 13868 2207 2207
intro 13944
intro 13945
mp 13870 2207 13946
intro 13947
dne 13948
subst 4134 17 646 13949 4971
= 9169 8004
imp 7909 3012
imp 1461 13952
imp 9117 104
imp 1372 13954
all 13955
spec 13956 5 2207
spec 13953 1 13957
= 112 643
imp 13959 89
imp 1495 13960
mp 1495 2207 2207
intro 13962
intro 13963
mp 13961 2207 13964
intro 13965
dne 13966
mp 1495 13958 13967
mp 12318 2207 2207
intro 13969
intro 13970
mp 13870 2207 13971
intro 13972
dne 13973
mp 12318 13968 13974
refl 643
law 13976
subst 13951 5 1 13975 13977
subst 13943 646 17 13950 13978
mp 13959 2207 2207
intro 13980
intro 13981
mp 13961 2207 13982
intro 13983
dne 13984
subst 12722 643 17 13979 13985
mp 6751 2207 13986
intro 13987
gen 13988
mp 13873 13942 13989
intro 13990
dne 13991
mp 37 2207 13992
intro 13993
gen 13994
mp 13822 13867 13995
intro 13996
dne 13997
intro 13998
intro 13999
gen 14000
gen 14001
intro 14002
gen 14003
mp 13800 13816 14004
mp 1021 13736 14005
intro 14006
imp 944 326
all 14008
imp 991 14009
all 14010
imp 917 326
all 14012
ind 991
spec 317 0 2207
subst 326 51 1 13808 14015
intro 14016
gen 14017
mp 14013 14014 14018
= 5 385
imp 14020 89
imp 1146 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 13794 14026
spec 988 5 2207
spec 14027 1 14028
mp 944 14029 2207
subst 7161 5 979 2207 7417
= 313 380
imp 14032 89
all 14033
imp 14034 89
= 313 636
imp 14036 89
all 14037
imp 14038 89
= 313 643
imp 14040 89
all 14041
imp 14042 89
imp 326 14043
imp 14039 14044
spec 333 168 2207
spec 14045 1 14046
spec 317 17 2207
mp 14035 14047 14048
imp 1146 326
spec 14050 1 2207
mp 978 14051 2207
mp 326 14049 14052
subst 326 979 5 14031 14053
intro 14054
mp 980 2207 2207
intro 14056
intro 14057
mp 982 2207 14058
intro 14059
dne 14060
mp 980 14055 14061
intro 14062
mp 978 2207 2207
intro 14064
intro 14065
mp 982 2207 14066
intro 14067
dne 14068
mp 978 14063 14069
intro 14070
mp 983 14071 2207
mp 322 2207 14072
intro 14073
gen 14074
mp 985 14030 14075
intro 14076
dne 14077
intro 14078
gen 14079
intro 14080
gen 14081
mp 14011 14019 14082
mp 992 14007 14083
intro 14084
imp 13822 89
= 112 646
imp 14087 89
imp 12318 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
s 9169
= 7 14094
imp 14095 89
all 14096
imp 14097 89
* 1 14094
+ 14099 5
= 112 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14098 14105
imp 14106 89
imp 14107 89
all 14108
= 446 270
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 268 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
all 14119
spec 417 5 2207
spec 14120 1 14121
spec 415 112 14122
= 127 8004
imp 14124 89
imp 7909 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
spec 14128 1 2207
= 127 251
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 249 14136
imp 14137 89
= 590 270
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 268 14143
imp 14144 89
= 590 289
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 287 14150
imp 14151 89
imp 14145 14152
imp 1116 14153
all 14154
all 14155
= 169 1121
imp 14157 89
all 14158
imp 14159 89
+ 1126 17
= 127 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14160 14166
imp 14167 89
imp 14168 89
imp 14156 14169
imp 14170 89
imp 14171 89
imp 14138 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
spec 12316 17 2207
s 9196
= 243 14179
imp 14180 89
all 14181
imp 14182 89
* 1 14179
+ 14184 51
= 112 14185
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 14183 14190
imp 14191 89
* 281 127
s 14193
= 280 14194
imp 14195 89
all 14196
imp 14197 89
* 1 14194
+ 14199 278
= 446 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 14198 14205
imp 14206 89
imp 822 14207
imp 948 14208
all 14209
all 14210
imp 14211 14108
imp 14212 89
imp 14213 89
imp 14192 14214
imp 14215 89
spec 14175 5 2207
mp 14192 2207 2207
= 7 462
imp 14219 89
all 14220
imp 14221 89
* 1 462
+ 14223 5
= 590 14224
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14222 14229
imp 14230 89
+ 13578 1
* 5981 446
s 14233
= 14232 14234
imp 14235 89
all 14236
imp 14237 89
* 1 14234
+ 14239 13577
= 590 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14238 14245
imp 14246 89
imp 14231 14247
imp 5937 14248
* 281 590
s 14250
= 280 14251
imp 14252 89
all 14253
imp 14254 89
* 1 14251
+ 14256 278
= 597 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14255 14262
imp 14263 89
imp 606 14264
imp 13901 14265
all 14266
spec 14267 5 2207
spec 14249 1 14268
= 2561 1022
imp 14270 89
all 14271
imp 14272 89
= 8935 5
imp 14274 89
all 14275
imp 14276 89
imp 14277 12637
imp 5906 14278
spec 12642 590 12643
spec 14279 848 14280
mp 948 14281 2207
spec 102 590 2207
mp 14273 14282 14283
mp 13740 14269 14284
mp 822 14285 2207
intro 14286
intro 14287
gen 14288
gen 14289
mp 14211 2207 14290
mp 14107 14291 2207
intro 14292
mp 14213 14218 14293
intro 14294
mp 14216 14217 14295
intro 14296
mp 14177 14178 14297
intro 14298
mp 12318 2207 14299
+ 953 1
* 1794 17
s 14302
= 14301 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 952
= 112 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
= 637 14303
imp 14317 89
all 14318
imp 14319 89
+ 14308 127
= 112 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
* 4208 112
s 14329
= 1046 14330
imp 14331 89
all 14332
imp 14333 89
* 1 14330
+ 14335 446
= 127 14336
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 14334 14341
imp 14342 89
= 7 14330
imp 14344 89
all 14345
imp 14346 89
+ 14335 5
= 127 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
imp 14355 12722
imp 14343 14356
* 4275 127
s 14358
= 169 14359
imp 14360 89
all 14361
imp 14362 89
* 1 14359
+ 14364 17
= 446 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14363 14370
imp 14371 89
= 7 14359
imp 14373 89
all 14374
imp 14375 89
+ 14364 5
= 446 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14376 14382
imp 14383 89
imp 14384 104
imp 14372 14385
all 14386
= 169 462
imp 14388 89
all 14389
imp 14390 89
+ 14223 17
= 590 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14391 14397
imp 14398 89
imp 14231 104
imp 14399 14400
all 14401
all 14402
= 597 540
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 538 14408
imp 14409 89
= 597 692
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 691 14415
imp 14416 89
imp 14417 104
imp 14410 14418
all 14419
all 14420
all 14421
spec 705 17 2207
spec 14422 5 14423
spec 14403 636 14424
spec 14387 112 14425
spec 14357 646 14426
mp 14328 14427 2207
= 1046 638
imp 14429 89
all 14430
imp 14431 89
= 2463 848
imp 14433 89
all 14434
imp 14435 89
s 9172
= 7 14437
imp 14438 89
all 14439
imp 14440 89
* 1 14437
+ 14442 5
= 127 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 14441 14448
imp 14449 89
+ 1121 1
= 14451 14330
imp 14452 89
all 14453
imp 14454 89
+ 14335 1120
= 127 14456
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 14455 14461
imp 14462 89
imp 14450 14463
imp 14436 14464
imp 13740 14208
all 14466
spec 14467 127 2207
spec 14465 1 14468
spec 92 636 2207
mp 14432 14469 14470
mp 14107 14471 2207
mp 14316 14428 14472
mp 14087 14300 14473
intro 14474
mp 14090 14131 14475
intro 14476
mp 14130 2207 14477
intro 14478
gen 14479
mp 14109 14123 14480
intro 14481
dne 14482
intro 14483
mp 932 2207 2207
intro 14485
intro 14486
mp 934 2207 14487
intro 14488
dne 14489
mp 932 14484 14490
intro 14491
mp 855 2207 2207
intro 14493
intro 14494
mp 934 2207 14495
intro 14496
dne 14497
mp 855 14492 14498
intro 14499
mp 935 2207 2207
intro 14501
intro 14502
mp 937 2207 14503
intro 14504
dne 14505
mp 935 14500 14506
intro 14507
mp 258 2207 2207
intro 14509
intro 14510
mp 937 2207 14511
intro 14512
dne 14513
mp 258 14508 14514
intro 14515
mp 938 14516 2207
mp 14093 2207 14517
intro 14518
gen 14519
mp 940 2207 14520
intro 14521
dne 14522
mp 14086 2207 14523
intro 14524
gen 14525
mp 943 2207 14526
intro 14527
dne 14528
intro 14529
gen 14530
gen 14531
mp 989 14085 14532
intro 14533
= 5 51
= 17 51
= 637 14179
imp 14537 89
all 14538
imp 14539 89
+ 14184 127
= 112 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14540 14546
imp 14547 89
= 7 14179
imp 14549 89
all 14550
imp 14551 89
+ 14184 5
= 112 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14552 14558
imp 14559 89
imp 14560 5546
imp 14548 14561
s 9199
= 169 14563
imp 14564 89
all 14565
imp 14566 89
* 1 14563
+ 14568 17
= 127 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 14567 14574
imp 14575 89
= 7 14563
imp 14577 89
all 14578
imp 14579 89
+ 14568 5
= 127 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14580 14586
imp 14587 89
imp 14588 104
imp 14576 14589
all 14590
= 590 540
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 538 14596
imp 14597 89
= 590 692
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 691 14603
imp 14604 89
imp 14605 104
imp 14598 14606
all 14607
all 14608
all 14609
spec 705 5 2207
spec 14610 1 14611
spec 703 0 14612
spec 14591 17 14613
spec 14562 51 14614
mp 905 14615 2207
mp 258 14616 2207
intro 14617
mp 905 2207 2207
intro 14619
intro 14620
mp 907 2207 14621
intro 14622
dne 14623
mp 905 14618 14624
intro 14625
mp 300 2207 2207
intro 14627
intro 14628
mp 907 2207 14629
intro 14630
dne 14631
mp 300 14626 14632
intro 14633
mp 908 2207 2207
intro 14635
intro 14636
mp 910 2207 14637
intro 14638
dne 14639
mp 908 14634 14640
intro 14641
mp 910 2207 14511
intro 14643
dne 14644
mp 258 14642 14645
intro 14646
mp 911 14647 2207
mp 14536 2207 14648
intro 14649
gen 14650
mp 913 2207 14651
intro 14652
dne 14653
mp 14535 2207 14654
intro 14655
gen 14656
mp 916 2207 14657
intro 14658
dne 14659
intro 14660
gen 14661
mp 920 14534 14662
intro 14663
imp 944 89
all 14665
imp 14666 89
imp 892 14667
all 14668
imp 917 89
all 14670
imp 14671 89
ind 892
spec 14670 51 2207
mp 312 14674 2207
intro 14675
mp 14672 14673 14676
imp 13794 89
all 14678
imp 14679 89
spec 14678 58 2207
* 638 112
s 14682
+ 14683 1
= 14684 13745
imp 14685 89
all 14686
imp 14687 89
+ 13750 14682
= 17 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14688 14694
imp 14695 89
imp 14696 89
imp 13743 14697
imp 14698 89
imp 14699 89
imp 258 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 978 14708
spec 888 5 2207
spec 14709 1 14710
mp 847 14711 2207
mp 886 14681 14712
intro 14713
mp 14680 2207 14714
intro 14715
gen 14716
mp 891 2207 14717
intro 14718
dne 14719
intro 14720
gen 14721
mp 14669 14677 14722
mp 893 14664 14723
intro 14724
* 638 127
s 14726
+ 14727 1
= 14728 13745
imp 14729 89
all 14730
imp 14731 89
+ 13750 14726
= 17 14733
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 14732 14738
imp 14739 89
imp 14740 89
imp 13743 14741
imp 14742 89
imp 14743 89
imp 258 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
* 848 446
s 14753
+ 14754 1
= 14755 13831
imp 14756 89
all 14757
imp 14758 89
+ 13836 14753
= 17 14760
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14759 14765
imp 14766 89
imp 14767 89
imp 13829 14768
imp 14769 89
imp 14770 89
imp 258 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
= 7 459
imp 14780 89
all 14781
imp 14782 89
* 1 459
+ 14784 5
= 590 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14783 14790
imp 14791 89
imp 14792 277
imp 13826 14793
all 14794
all 14795
imp 14796 89
imp 14767 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 606 277
imp 13901 14805
all 14806
all 14807
imp 14808 89
imp 13919 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
* 380 17
= 798 767
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 764 14823
imp 14824 89
imp 14825 277
imp 758 14826
all 14827
all 14828
imp 14829 89
imp 754 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
all 14838
all 14839
spec 790 5 2207
spec 14840 1 14841
spec 788 380 14842
spec 14817 14818 14843
* 1022 590
s 14845
+ 14846 1
= 14847 13906
imp 14848 89
all 14849
imp 14850 89
+ 13911 14845
= 17 14852
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 14851 14857
imp 14858 89
imp 14859 89
imp 13904 14860
imp 14861 89
imp 14862 89
imp 258 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
* 1222 597
s 14872
+ 14873 1
= 14874 4152
imp 14875 89
all 14876
imp 14877 89
+ 4157 14872
= 17 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
imp 14886 89
imp 4149 14887
imp 14888 89
imp 14889 89
imp 258 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
= 112 251
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 249 14903
imp 14904 89
= 446 289
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
imp 287 14910
imp 14911 89
imp 14116 14912
imp 13901 14913
all 14914
all 14915
= 112 14852
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14851 14921
imp 14922 89
imp 14923 89
imp 14916 14924
imp 14925 89
imp 14926 89
imp 14905 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
spec 14896 5 2207
spec 14930 1 2207
= 243 14563
imp 14935 89
all 14936
imp 14937 89
+ 14568 51
= 127 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14938 14944
imp 14945 89
= 313 848
imp 14947 89
all 14948
imp 14949 89
= 313 1022
imp 14951 89
all 14952
imp 14953 89
* 51 127
s 14955
= 7 14956
imp 14957 89
all 14958
imp 14959 89
* 1 14956
+ 14961 5
= 446 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14960 14967
imp 14968 89
imp 14969 14560
imp 14954 14970
spec 14795 0 2207
spec 14971 51 14972
spec 317 446 2207
mp 14950 14973 14974
mp 14946 14975 2207
mp 258 2207 14976
= 5 597
imp 14978 89
* 281 446
s 14980
= 280 14981
imp 14982 89
all 14983
imp 14984 89
* 1 14981
+ 14986 278
= 590 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 14985 14992
imp 14993 89
= 6647 1222
imp 14995 89
all 14996
imp 14997 89
= 5982 1187
imp 14999 89
all 15000
imp 15001 89
* 5981 590
s 15003
= 7 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 5
= 597 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
* 5981 127
s 15018
= 7 15019
imp 15020 89
all 15021
imp 15022 89
* 1 15019
+ 15024 5
= 446 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15023 15030
imp 15031 89
imp 15017 15032
imp 15002 15033
imp 774 14792
imp 4146 15035
all 15036
spec 15037 6 2207
spec 15034 58 15038
= 5982 6
imp 15040 89
all 15041
imp 15042 89
imp 12637 15043
spec 175 6 2207
spec 15044 597 15045
mp 1116 15046 2207
mp 14998 15039 15047
= 740 798
imp 15049 89
all 15050
imp 15051 89
* 380 590
s 15053
= 7 15054
imp 15055 89
all 15056
imp 15057 89
* 1 15054
+ 15059 5
= 597 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15058 15065
imp 15066 89
= 14232 15004
imp 15068 89
all 15069
imp 15070 89
+ 15009 13577
= 597 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 15071 15077
imp 15078 89
imp 15067 15079
imp 15052 15080
* 281 597
s 15082
= 280 15083
imp 15084 89
all 15085
imp 15086 89
* 1 15083
+ 15088 278
= 765 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15087 15094
imp 15095 89
imp 774 15096
imp 1218 15097
all 15098
spec 15099 5 2207
spec 15081 1 15100
mp 1116 15101 2207
all 15037
imp 1917 808
all 15104
all 15105
= 740 1187
imp 15107 89
all 15108
imp 15109 89
imp 699 15067
imp 15110 15111
imp 15106 15112
* 168 798
s 15114
= 7 15115
imp 15116 89
all 15117
imp 15118 89
* 1 15115
+ 15120 5
= 1036 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15119 15126
imp 15127 89
imp 15128 774
imp 1738 15129
all 15130
all 15131
imp 14792 774
imp 4146 15133
imp 15132 15134
all 15135
* 168 1036
s 15137
= 7 15138
imp 15139 89
all 15140
imp 15141 89
* 1 15138
+ 15143 5
= 1179 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15142 15149
imp 15150 89
imp 15151 807
imp 589 15152
all 15153
all 15154
imp 606 807
imp 815 15156
imp 15155 15157
all 15158
all 15159
* 168 1179
s 15161
= 7 15162
imp 15163 89
all 15164
imp 15165 89
* 1 15162
+ 15167 5
= 1084 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15166 15173
imp 15174 89
= 1036 599
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 596 15180
imp 15181 89
imp 15175 15182
imp 589 15183
all 15184
all 15185
= 765 718
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 716 15191
imp 15192 89
imp 15193 15128
imp 815 15194
imp 15186 15195
all 15196
all 15197
all 15198
* 168 1084
s 15200
= 7 15201
imp 15202 89
all 15203
imp 15204 89
* 1 15201
+ 15206 5
= 1047 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 15205 15212
imp 15213 89
imp 15214 606
imp 589 15215
all 15216
all 15217
imp 822 15151
imp 815 15219
imp 15218 15220
all 15221
all 15222
all 15223
all 15224
= 1076 800
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 797 15230
imp 15231 89
imp 15232 606
imp 589 15233
all 15234
all 15235
= 1084 599
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 596 15241
imp 15242 89
imp 822 15243
imp 815 15244
imp 15236 15245
all 15246
all 15247
all 15248
all 15249
all 15250
spec 831 446 2207
spec 15251 127 15252
spec 15225 112 15253
spec 15199 17 15254
spec 15160 1022 15255
spec 15136 5 15256
spec 15113 1 15257
mp 15103 15258 2207
mp 13826 15259 2207
mp 277 15260 2207
mp 14792 15102 15261
mp 14994 15048 15262
intro 15263
imp 3012 89
imp 15265 12637
imp 121 15266
spec 210 5 2207
spec 15267 597 15268
= 740 6
imp 15270 89
all 15271
imp 15272 89
imp 15273 121
spec 349 5 2207
spec 15274 597 15275
mp 13826 15276 2207
mp 2668 15269 15277
mp 14979 15278 2207
mp 1116 15264 15279
mp 296 2207 15280
intro 15281
* 6 17
s 15283
+ 15284 1
s 6
* 15286 127
s 15287
= 15285 15288
imp 15289 89
all 15290
imp 15291 89
* 1 15288
+ 15293 15283
= 446 15294
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 15292 15299
imp 15300 89
subst 7161 5 597 2207 7417
+ 1189 1
* 1921 127
s 15304
= 15303 15305
imp 15306 89
all 15307
imp 15308 89
* 1 15305
+ 15310 1188
= 446 15311
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 15309 15316
imp 15317 89
= 7 8010
imp 15319 89
all 15320
imp 15321 89
* 1 8010
+ 15323 5
= 127 15324
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 15322 15329
imp 15330 89
= 1023 8010
imp 15332 89
all 15333
imp 15334 89
+ 15323 597
= 127 15336
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 15335 15341
imp 15342 89
= 2659 8037
imp 15344 89
all 15345
imp 15346 89
* 1 8037
+ 15348 765
= 446 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 15347 15354
imp 15355 89
= 7 8037
imp 15357 89
all 15358
imp 15359 89
+ 15348 5
= 446 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 15360 15366
imp 15367 89
imp 15368 13386
imp 15356 15369
= 169 8064
imp 15371 89
all 15372
imp 15373 89
* 1 8064
+ 15375 17
= 590 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15374 15381
imp 15382 89
= 7 8064
imp 15384 89
all 15385
imp 15386 89
+ 15375 5
= 590 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15387 15393
imp 15394 89
imp 15395 104
imp 15383 15396
all 15397
= 169 15054
imp 15399 89
all 15400
imp 15401 89
+ 15059 17
= 597 15403
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 15402 15408
imp 15409 89
imp 15067 104
imp 15410 15411
all 15412
all 15413
= 765 540
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 538 15419
imp 15420 89
= 765 692
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 691 15426
imp 15427 89
imp 15428 104
imp 15421 15429
all 15430
all 15431
all 15432
spec 705 112 2207
spec 15433 17 15434
spec 15414 597 15435
spec 15398 590 15436
spec 15370 1 15437
* 1222 446
s 15439
= 1023 15440
imp 15441 89
all 15442
imp 15443 89
* 1 15440
+ 15445 597
= 590 15446
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 15444 15451
imp 15452 89
= 2659 1222
imp 15454 89
all 15455
imp 15456 89
= 4616 1187
imp 15458 89
all 15459
imp 15460 89
* 1187 590
s 15462
= 7 15463
imp 15464 89
all 15465
imp 15466 89
* 1 15463
+ 15468 5
= 597 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 15467 15474
imp 15475 89
imp 15476 15368
imp 15461 15477
spec 15037 597 2207
spec 15478 590 15479
spec 92 1022 2207
mp 15457 15480 15481
mp 15453 15482 2207
mp 15343 15438 15483
= 169 503
imp 15485 89
all 15486
imp 15487 89
* 1 503
+ 15489 17
= 446 15490
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 15488 15495
imp 15496 89
subst 15497 5 597 2207 2207
mp 15331 15484 15498
subst 15318 590 1 15499 2207
subst 15301 597 5 15302 15500
mp 296 2207 15501
intro 15502
mp 14979 15282 15503
intro 15504
dne 15505
intro 15506
intro 15507
gen 15508
gen 15509
mp 13829 2207 15510
mp 14767 15511 2207
intro 15512
mp 14770 14977 15513
intro 15514
mp 14773 14934 15515
intro 15516
mp 14932 14933 15517
intro 15518
intro 15519
mp 14796 2207 2207
intro 15521
intro 15522
mp 14798 2207 15523
intro 15524
dne 15525
mp 14796 15520 15526
intro 15527
mp 14767 2207 2207
intro 15529
intro 15530
mp 14798 2207 15531
intro 15532
dne 15533
mp 14767 15528 15534
intro 15535
mp 14799 15536 2207
mp 14898 2207 15537
intro 15538
gen 15539
mp 14801 2207 15540
intro 15541
dne 15542
mp 14871 2207 15543
intro 15544
gen 15545
mp 14804 14844 15546
intro 15547
dne 15548
intro 15549
mp 754 2207 2207
intro 15551
intro 15552
mp 837 2207 15553
intro 15554
dne 15555
mp 754 15550 15556
intro 15557
mp 835 2207 2207
intro 15559
intro 15560
mp 837 2207 15561
intro 15562
dne 15563
mp 835 15558 15564
intro 15565
mp 838 2207 2207
intro 15567
intro 15568
mp 840 2207 15569
intro 15570
dne 15571
mp 838 15566 15572
intro 15573
mp 840 2207 14511
intro 15575
dne 15576
mp 258 15574 15577
intro 15578
mp 841 15579 2207
mp 14779 2207 15580
intro 15581
gen 15582
mp 843 2207 15583
intro 15584
dne 15585
mp 14752 2207 15586
intro 15587
gen 15588
mp 846 2207 15589
intro 15590
dne 15591
intro 15592
gen 15593
gen 15594
mp 889 14725 15595
intro 15596
* 380 597
s 15598
= 7 15599
imp 15600 89
all 15601
imp 15602 89
* 1 15599
+ 15604 5
= 765 15605
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15603 15610
imp 15611 89
imp 15612 89
all 15613
imp 807 89
all 15615
imp 15616 89
= 1036 270
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 268 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
all 15627
spec 417 590 2207
spec 15628 446 15629
spec 15617 5 15630
= 169 15599
imp 15632 89
all 15633
imp 15634 89
+ 15604 17
= 765 15636
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15635 15641
imp 15642 89
* 636 765
s 15644
= 7 15645
imp 15646 89
all 15647
imp 15648 89
* 1 15645
+ 15650 5
= 798 15651
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
imp 15649 15656
imp 15657 89
* 636 590
s 15659
= 169 15660
imp 15661 89
all 15662
imp 15663 89
* 1 15660
+ 15665 17
= 597 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15664 15671
imp 15672 89
= 7 15660
imp 15674 89
all 15675
imp 15676 89
+ 15665 5
= 597 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15677 15683
imp 15684 89
imp 15685 104
imp 15673 15686
* 638 597
s 15688
= 169 15689
imp 15690 89
all 15691
imp 15692 89
* 1 15689
+ 15694 17
= 765 15695
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
imp 15693 15700
imp 15701 89
= 7 15689
imp 15703 89
all 15704
imp 15705 89
+ 15694 5
= 765 15707
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
imp 15706 15712
imp 15713 89
imp 15714 104
imp 15702 15715
all 15716
* 380 765
s 15718
= 169 15719
imp 15720 89
all 15721
imp 15722 89
* 1 15719
+ 15724 17
= 798 15725
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15723 15730
imp 15731 89
= 7 15719
imp 15733 89
all 15734
imp 15735 89
+ 15724 5
= 798 15737
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 15736 15742
imp 15743 89
imp 15744 104
imp 15732 15745
all 15746
all 15747
= 1036 540
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 538 15753
imp 15754 89
= 1036 692
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 691 15760
imp 15761 89
imp 15762 104
imp 15755 15763
all 15764
all 15765
all 15766
spec 705 446 2207
spec 15767 127 15768
spec 15748 17 15769
spec 15717 1 15770
spec 15687 5 15771
imp 15658 15685
imp 1732 15773
imp 758 15129
all 15775
spec 15776 17 2207
spec 15774 1 15777
mp 1911 15778 2207
mp 15612 15779 2207
mp 14231 15772 15780
mp 14399 15781 2207
subst 15658 1 5 15782 2207
mp 15643 2207 15783
intro 15784
gen 15785
mp 15614 15631 15786
intro 15787
dne 15788
intro 15789
intro 15790
intro 15791
gen 15792
gen 15793
gen 15794
gen 15795
gen 15796
gen 15797
gen 15798
mp 832 15597 15799
intro 15800
imp 445 365
imp 326 15802
all 15803
+ 2121 1
= 15805 5
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 15804 15810
imp 15811 89
imp 15812 89
imp 326 15813
imp 15814 89
imp 15815 89
all 15816
+ 1312 1
= 15818 5
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 368 15823
imp 15824 89
imp 15825 89
imp 326 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
spec 378 113 2207
spec 15831 5 15832
imp 807 277
imp 948 15834
all 15835
all 15836
imp 15837 89
imp 1004 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 774 725
imp 758 15847
all 15848
all 15849
imp 15850 89
all 15851
imp 5445 365
imp 326 15853
all 15854
imp 807 725
imp 948 15856
all 15857
all 15858
imp 15859 89
all 15860
imp 15861 89
imp 3386 15862
imp 15855 15863
imp 326 15864
imp 15128 725
imp 589 15866
all 15867
all 15868
imp 15869 89
all 15870
imp 15871 89
imp 12453 15872
imp 368 15873
imp 326 15874
all 15875
= 1179 599
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 596 15881
imp 15882 89
imp 15883 725
imp 589 15884
all 15885
all 15886
imp 15887 89
all 15888
imp 15889 89
imp 14277 15890
imp 368 15891
imp 326 15892
all 15893
all 15894
spec 738 127 2207
spec 15895 112 15896
spec 15876 17 15897
spec 15865 1 15898
mp 326 15899 2207
mp 15804 15900 2207
= 2203 2121
imp 15902 89
all 15903
imp 15904 89
= 1030 1312
imp 15906 89
all 15907
imp 15908 89
imp 15822 3386
imp 15909 15910
= 2561 17
imp 15912 89
all 15913
imp 15914 89
imp 108 12453
imp 15915 15916
all 15917
spec 125 127 2207
spec 15918 3366 15919
spec 15911 1 15920
= 3366 3366
spec 15903 5 2207
refl 3366
law 15924
mp 15922 15923 15925
intro 15926
mp 15905 15921 15927
mp 15809 15928 2207
mp 2460 15901 15929
imp 15128 277
imp 1116 15931
all 15932
all 15933
imp 15934 89
imp 7627 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
= 637 14683
imp 15944 89
all 15945
imp 15946 89
* 1 14683
+ 15948 127
= 5 15949
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
imp 15947 15954
imp 15955 89
= 127 14785
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 14783 15961
imp 15962 89
= 112 14785
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 14783 15968
imp 15969 89
imp 15963 15970
imp 948 15971
all 15972
all 15973
imp 15974 89
imp 15956 15975
imp 15976 89
imp 15977 89
all 15978
imp 5445 494
imp 326 15980
all 15981
= 8 590
imp 15983 89
all 15984
imp 15985 89
imp 15986 575
imp 326 15987
all 15988
* 848 127
s 15990
= 169 15991
imp 15992 89
all 15993
imp 15994 89
* 1 15991
+ 15996 17
= 5 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15995 16002
imp 16003 89
= 446 599
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 596 16009
imp 16010 89
imp 16011 613
imp 1116 16012
all 16013
all 16014
imp 16015 89
imp 16004 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 361 16021
imp 15989 16022
imp 571 16023
imp 361 450
imp 326 16025
all 16026
= 5 14392
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 14391 16032
imp 16033 89
= 590 767
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 764 16039
imp 16040 89
= 112 767
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 764 16046
imp 16047 89
imp 16041 16048
imp 589 16049
all 16050
all 16051
imp 16052 89
imp 16034 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 445 16058
imp 16027 16059
imp 441 16060
all 16061
spec 629 1 2207
spec 628 5 16063
spec 16062 112 16064
spec 16024 17 16065
mp 322 16066 2207
mp 15982 16067 2207
= 15818 17
imp 16069 89
all 16070
imp 16071 89
= 113 1312
imp 16073 89
all 16074
imp 16075 89
= 128 3292
imp 16077 89
all 16078
imp 16079 89
+ 3292 1
= 16081 5
imp 16082 89
all 16083
imp 16084 89
imp 16085 710
imp 16080 16086
all 3378
spec 125 17 2207
spec 16088 2121 16089
spec 16087 5 16090
= 3915 2121
spec 16074 446 2207
spec 4010 446 4011
mp 16092 16093 16094
intro 16095
mp 16076 16091 16096
mp 16072 16097 2207
mp 117 16068 16098
= 2463 1470
imp 16100 89
all 16101
imp 16102 89
+ 1475 590
= 17 16104
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 16103 16109
imp 16110 89
imp 15151 277
imp 1465 16112
all 16113
all 16114
imp 16115 89
imp 16111 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
spec 16122 1 2207
imp 807 15970
imp 948 16126
all 16127
all 16128
imp 16129 89
imp 15956 16130
imp 16131 89
spec 15938 17 2207
mp 15956 2207 2207
= 446 15060
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 15058 16139
imp 16140 89
= 127 15060
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 15058 16146
imp 16147 89
imp 16141 16148
imp 5906 16149
= 446 767
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 764 16155
imp 16156 89
imp 16041 16157
imp 1465 16158
all 16159
spec 16160 5 2207
spec 16150 1 16161
mp 948 16162 2207
* 380 798
s 16164
= 7 16165
imp 16166 89
all 16167
imp 16168 89
* 1 16165
+ 16170 5
= 1036 16171
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 16169 16176
imp 16177 89
imp 16178 16141
imp 5906 16179
imp 15151 16041
imp 1465 16181
all 16182
spec 16183 5 2207
spec 16180 1 16184
mp 948 16185 2207
mp 807 16186 2207
mp 15963 16163 16187
intro 16188
intro 16189
gen 16190
gen 16191
mp 16129 16134 16192
intro 16193
mp 16132 16133 16194
intro 16195
mp 15940 16125 16196
intro 16197
intro 16198
mp 15974 2207 2207
intro 16200
intro 16201
mp 15976 2207 16202
intro 16203
dne 16204
mp 15974 16199 16205
intro 16206
intro 16134
intro 16208
mp 15976 2207 16209
intro 16210
dne 16211
mp 15956 16207 16212
intro 16213
mp 15977 16214 2207
mp 16124 2207 16215
intro 16216
gen 16217
mp 15979 16099 16218
intro 16219
dne 16220
mp 15943 2207 16221
intro 16222
gen 16223
mp 15852 15930 16224
intro 16225
dne 16226
intro 16227
mp 15809 2207 2207
intro 16229
intro 16230
mp 15811 2207 16231
intro 16232
dne 16233
mp 15809 16228 16234
intro 16235
mp 15804 2207 2207
intro 16237
intro 16238
mp 15811 2207 16239
intro 16240
dne 16241
mp 15804 16236 16242
intro 16243
mp 15812 2207 2207
intro 16245
intro 16246
mp 15814 2207 16247
intro 16248
dne 16249
mp 15812 16244 16250
intro 16251
mp 326 2207 2207
intro 16253
intro 16254
mp 15814 2207 16255
intro 16256
dne 16257
mp 326 16252 16258
intro 16259
mp 15815 16260 2207
mp 15846 2207 16261
intro 16262
gen 16263
mp 15817 15833 16264
intro 16265
dne 16266
gen 16267
gen 16268
gen 16269
gen 16270
mp 791 15801 16271
intro 16272
= 169 127
imp 16274 89
all 16275
imp 16276 89
imp 774 15970
imp 16277 16278
all 16279
all 16280
imp 16281 89
all 16282
imp 16283 89
imp 361 16284
all 16285
spec 16285 5 2207
spec 92 5 2207
mp 7578 16287 16288
intro 16289
= 169 636
imp 16291 89
all 16292
imp 16293 89
imp 16294 16278
all 16295
all 16296
imp 16297 89
all 16298
imp 16299 89
imp 501 16300
imp 16285 16301
all 16302
imp 262 726
all 16304
all 16305
imp 16306 89
all 16307
imp 16308 89
imp 12220 16309
ind 16285
= 0 270
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 268 16316
imp 16317 89
imp 14792 16318
imp 262 16319
all 16320
all 16321
spec 16307 0 2207
imp 97 12637
imp 12253 16324
spec 12642 0 12643
spec 16325 5 16326
mp 262 16327 2207
spec 97 5 2207
mp 12220 16328 16329
mp 7573 12633 16330
intro 16331
dne 16332
intro 16333
intro 16334
gen 16335
gen 16336
mp 16322 16323 16337
intro 16338
intro 16339
mp 16310 16311 16340
mp 361 2207 2207
= 169 638
imp 16343 89
all 16344
imp 16345 89
imp 807 613
imp 16346 16347
all 16348
all 16349
imp 16350 89
all 16351
imp 16352 89
imp 15067 89
all 16354
imp 774 89
all 16356
imp 16357 89
= 798 270
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 268 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
all 16368
spec 417 446 2207
spec 16369 127 16370
spec 16358 5 16371
imp 15128 16048
imp 852 16373
all 16374
all 16375
imp 16376 89
all 16377
imp 16378 89
* 636 446
s 16380
= 169 16381
imp 16382 89
all 16383
imp 16384 89
* 1 16381
+ 16386 17
= 5 16387
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
imp 16385 16392
imp 16393 89
imp 16157 16048
imp 758 16395
all 16396
all 16397
imp 16398 89
imp 16394 16399
imp 16400 89
imp 16401 89
all 16402
= 313 446
imp 16404 89
all 16405
imp 16406 89
= 59 590
imp 16408 89
all 16409
imp 16410 89
imp 5445 16411
imp 326 16412
all 16413
* 638 590
s 16415
= 169 16416
imp 16417 89
all 16418
imp 16419 89
* 1 16416
+ 16421 17
= 5 16422
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
imp 16420 16427
imp 16428 89
= 590 800
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 797 16434
imp 16435 89
= 112 800
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 797 16441
imp 16442 89
imp 16436 16443
imp 948 16444
all 16445
all 16446
imp 16447 89
imp 16429 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 5445 16453
imp 16414 16454
imp 16407 16455
= 313 590
imp 16457 89
all 16458
imp 16459 89
= 59 597
imp 16461 89
all 16462
imp 16463 89
imp 361 16464
imp 326 16465
all 16466
= 5 15636
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 15635 16472
imp 16473 89
= 597 15121
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 15119 16479
imp 16480 89
= 112 15121
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 15119 16486
imp 16487 89
imp 16481 16488
imp 589 16489
all 16490
all 16491
imp 16492 89
imp 16474 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 15986 16498
imp 16467 16499
imp 16460 16500
all 16501
= 765 599
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 596 16507
imp 16508 89
imp 16509 613
imp 589 16510
all 16511
all 16512
imp 16513 89
imp 585 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 361 16519
imp 578 16520
imp 571 16521
all 16522
all 16523
spec 629 5 2207
spec 16524 112 16525
spec 16502 17 16526
spec 16456 1 16527
mp 441 16528 2207
imp 4942 16411
imp 326 16530
spec 16531 1 2207
mp 326 16532 2207
imp 2460 108
imp 6229 16534
spec 125 1 2207
spec 124 112 16536
spec 16535 446 16537
mp 445 16538 2207
mp 2472 16539 2207
mp 15986 16533 16540
intro 16541
intro 16542
gen 16543
mp 453 16529 16544
= 2561 127
imp 16546 89
all 16547
imp 16548 89
imp 14277 108
imp 2668 16550
spec 124 590 16536
spec 16551 112 16552
* 636 597
s 16554
= 7 16555
imp 16556 89
all 16557
imp 16558 89
* 1 16555
+ 16560 5
= 765 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 16559 16566
imp 16567 89
= 8 765
imp 16569 89
all 16570
imp 16571 89
imp 16568 16572
= 8 798
imp 16574 89
all 16575
imp 16576 89
imp 807 16577
all 16578
= 8 1036
imp 16580 89
all 16581
imp 16582 89
imp 15624 16583
all 16584
all 16585
spec 634 590 2207
spec 16586 446 16587
spec 16579 17 16588
spec 16573 1 16589
mp 15067 16590 2207
mp 4942 16553 16591
mp 16549 16592 2207
mp 445 16545 16593
imp 15151 16443
imp 13740 16595
all 16596
all 16597
imp 16598 89
all 16599
imp 16600 89
spec 16599 1 2207
= 5 446
imp 16603 89
= 590 15737
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
imp 15736 16609
imp 16610 89
= 127 15737
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 15736 16616
imp 16617 89
imp 16611 16618
imp 4355 16619
= 446 15121
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 15119 16625
imp 16626 89
imp 16481 16627
imp 1116 16628
all 16629
spec 16630 5 2207
spec 16620 1 16631
mp 758 16632 2207
* 380 1036
s 16634
= 7 16635
imp 16636 89
all 16637
imp 16638 89
* 1 16635
+ 16640 5
= 1179 16641
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
imp 16639 16646
imp 16647 89
imp 16648 16611
imp 4355 16649
imp 15175 16481
imp 1116 16651
all 16652
spec 16653 5 2207
spec 16650 1 16654
mp 758 16655 2207
mp 15128 16656 2207
mp 16157 16633 16657
intro 16658
spec 15267 446 15268
spec 15274 446 15275
mp 852 16661 2207
mp 4071 16660 16662
mp 16604 16663 2207
mp 758 16659 16664
mp 16048 2207 16665
intro 16666
* 6 765
s 16668
= 169 16669
imp 16670 89
all 16671
imp 16672 89
* 1 16669
+ 16674 17
= 127 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16673 16680
imp 16681 89
subst 7161 5 446 2207 7417
* 848 798
s 16684
= 7 16685
imp 16686 89
all 16687
imp 16688 89
* 1 16685
+ 16690 5
= 1036 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
imp 16689 16696
imp 16697 89
* 1022 765
s 16699
= 7 16700
imp 16701 89
all 16702
imp 16703 89
* 1 16700
+ 16705 5
= 127 16706
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
imp 16704 16711
imp 16712 89
= 637 16685
imp 16714 89
all 16715
imp 16716 89
+ 16690 127
= 1036 16718
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
imp 16717 16723
imp 16724 89
* 1022 1036
s 16726
= 1046 16727
imp 16728 89
all 16729
imp 16730 89
* 1 16727
+ 16732 446
= 1179 16733
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 16731 16738
imp 16739 89
= 7 16727
imp 16741 89
all 16742
imp 16743 89
+ 16732 5
= 1179 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
imp 16744 16750
imp 16751 89
imp 16752 12722
imp 16740 16753
* 1222 1179
s 16755
= 169 16756
imp 16757 89
all 16758
imp 16759 89
* 1 16756
+ 16761 17
= 1084 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 16760 16767
imp 16768 89
= 7 16756
imp 16770 89
all 16771
imp 16772 89
+ 16761 5
= 1084 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16773 16779
imp 16780 89
imp 16781 104
imp 16769 16782
all 16783
* 380 1084
s 16785
= 169 16786
imp 16787 89
all 16788
imp 16789 89
* 1 16786
+ 16791 17
= 1047 16792
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 16790 16797
imp 16798 89
= 7 16786
imp 16800 89
all 16801
imp 16802 89
+ 16791 5
= 1047 16804
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
imp 16803 16809
imp 16810 89
imp 16811 104
imp 16799 16812
all 16813
all 16814
= 1076 540
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 538 16820
imp 16821 89
= 1076 692
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
imp 691 16827
imp 16828 89
imp 16829 104
imp 16822 16830
all 16831
all 16832
all 16833
spec 705 798 2207
spec 16834 765 16835
spec 16815 446 16836
spec 16784 112 16837
spec 16754 1 16838
mp 16725 16839 2207
mp 16698 16840 2207
subst 16713 112 1 16841 2207
intro 16842
* 6 1036
s 16844
= 169 16845
imp 16846 89
all 16847
imp 16848 89
* 1 16845
+ 16850 17
= 1179 16851
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 16849 16856
imp 16857 89
subst 13426 446 5 16683 13487
subst 16858 5 446 16859 2207
mp 16698 16843 16860
subst 16682 446 5 16683 16861
mp 16048 2207 16862
intro 16863
mp 16604 16667 16864
intro 16865
dne 16866
intro 16867
intro 16868
gen 16869
gen 16870
mp 16376 16602 16871
intro 16872
intro 16873
mp 16398 2207 2207
intro 16875
intro 16876
mp 16400 2207 16877
intro 16878
dne 16879
mp 16398 16874 16880
intro 16881
mp 16394 2207 2207
intro 16883
intro 16884
mp 16400 2207 16885
intro 16886
dne 16887
mp 16394 16882 16888
intro 16889
mp 16401 16890 2207
mp 16601 2207 16891
intro 16892
gen 16893
mp 16403 16594 16894
intro 16895
dne 16896
mp 16379 2207 16897
intro 16898
gen 16899
mp 16355 16372 16900
intro 16901
dne 16902
mp 16353 2207 16903
intro 16904
gen 16905
mp 16283 16342 16906
intro 16907
dne 16908
intro 16909
= 25 168
imp 16911 89
all 16912
imp 16913 89
imp 186 108
imp 16914 16915
spec 124 193 16536
spec 16916 17 16917
spec 102 1 2207
mp 102 16918 16919
mp 501 16920 2207
mp 361 16910 16921
intro 16922
intro 16923
gen 16924
mp 16303 16341 16925
mp 16286 16290 16926
intro 16927
intro 16928
intro 16929
gen 16930
gen 16931
gen 16932
gen 16933
mp 739 16273 16934
intro 16935
+ 548 5
= 16937 446
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
imp 691 16942
imp 16943 89
+ 548 17
= 16945 446
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 538 16950
imp 16951 89
= 740 16381
imp 16953 89
all 16954
imp 16955 89
* 16381 1
+ 16957 112
= 16958 590
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 16956 16963
imp 16964 89
= 7 16381
imp 16966 89
all 16967
imp 16968 89
+ 16957 5
= 16970 590
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16969 16975
imp 16976 89
imp 16977 3012
imp 16965 16978
* 16416 1
+ 16980 17
= 16981 597
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16420 16986
imp 16987 89
= 7 16416
imp 16989 89
all 16990
imp 16991 89
+ 16980 5
= 16993 597
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
imp 17000 104
imp 16988 17001
all 17002
= 662 765
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 661 17008
imp 17009 89
= 386 765
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 384 17015
imp 17016 89
imp 17017 104
imp 17010 17018
all 17019
all 17020
spec 681 127 2207
spec 17021 263 17022
spec 17003 5 17023
spec 16979 1 17024
+ 16386 5
= 590 17026
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 16969 17031
imp 17032 89
imp 17033 16977
* 592 1
+ 17035 5
= 17036 597
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 596 17041
imp 17042 89
imp 606 17043
all 17044
= 765 270
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 268 17050
imp 17051 89
= 400 765
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 268 17057
imp 17058 89
imp 17052 17059
all 17060
all 17061
spec 686 127 2207
spec 17062 112 17063
spec 17045 17 17064
spec 17034 5 17065
mp 547 17066 2207
mp 16952 17025 17067
spec 17034 1 17065
mp 699 17069 2207
mp 16944 17068 17070
intro 17071
intro 17072
gen 17073
gen 17074
gen 17075
gen 17076
gen 17077
mp 706 16936 17078
intro 17079
mp 268 2207 2207
intro 17081
intro 17082
mp 276 2207 17083
intro 17084
dne 17085
mp 268 2207 17086
mp 274 2207 2207
intro 17088
intro 17089
mp 276 2207 17090
intro 17091
dne 17092
spec 16947 1 2207
* 506 5
+ 17095 17
= 17096 1
subst 13491 127 270 2207 13629
= 17096 42
= 548 539
spec 66 264 2207
spec 17100 1 17101
refl 400
law 17103
subst 17099 399 269 17102 17104
subst 17097 270 127 17098 17105
mp 401 17094 17106
intro 17107
mp 16949 2207 17108
intro 17109
gen 17110
mp 273 17093 17111
intro 17112
dne 17113
mp 404 17087 17114
intro 17115
intro 17116
gen 17117
gen 17118
gen 17119
gen 17120
mp 687 17080 17121
intro 17122
imp 648 89
all 17124
+ 643 17
= 644 17126
= 4973 4009
imp 17128 12659
spec 13613 17 13614
spec 17129 643 17130
+ 9169 127
= 17132 1
+ 8004 112
+ 9169 112
= 17134 17135
imp 361 3012
imp 121 17137
spec 214 5 2207
spec 17138 1 17139
= 740 638
imp 17141 89
all 17142
imp 17143 89
+ 952 112
= 17145 590
+ 8004 127
= 17147 590
imp 17148 204
imp 17146 17149
imp 6501 17150
+ 1120 127
= 17152 597
+ 10071 446
= 17154 597
imp 17155 204
imp 17153 17156
imp 6590 17157
all 17158
= 2463 1222
imp 17160 89
all 17161
imp 17162 89
+ 1469 446
= 17164 765
+ 9423 17
= 17166 765
imp 17167 204
imp 17165 17168
imp 17163 17169
all 17170
all 17171
+ 1223 112
= 17173 798
* 1222 1
+ 17175 17
= 17176 798
imp 17177 204
imp 17174 17178
imp 7092 17179
all 17180
all 17181
all 17182
= 644 1036
= 647 1036
imp 17185 204
imp 17184 17186
imp 642 17187
all 17188
all 17189
all 17190
all 17191
spec 656 446 2207
spec 17192 127 17193
spec 17183 17 17194
spec 17172 112 17195
spec 17159 1 17196
spec 17151 5 17197
mp 17144 17198 2207
mp 648 17199 2207
mp 645 17200 2207
mp 108 17140 17201
= 17132 590
= 17134 590
imp 17204 361
imp 17203 17205
imp 5498 17206
+ 1120 446
= 17208 597
+ 10071 127
= 17210 597
imp 17211 204
imp 17209 17212
imp 5557 17213
all 17214
+ 1469 590
= 17216 765
imp 17217 17168
imp 6990 17218
all 17219
all 17220
spec 17183 112 17194
spec 17221 17 17222
spec 17215 5 17223
spec 17207 1 17224
mp 642 17225 2207
mp 645 17226 2207
mp 648 17227 2207
mp 204 17202 17228
subst 7161 5 1 17229 7417
subst 4994 1 5 17230 5265
refl 17126
law 17232
subst 17136 5 1 17231 17233
= 1 17145
refl 647
law 17236
subst 17235 647 446 2207 17237
subst 13475 647 17126 17234 17238
subst 17133 446 17126 17239 2207
mp 17127 17131 17240
mp 6751 2207 17241
intro 17242
gen 17243
mp 17125 2207 17244
intro 17245
dne 17246
mp 37 2207 17247
intro 17248
gen 17249
mp 665 2207 17250
intro 17251
dne 17252
intro 17253
mp 673 2207 2207
intro 17255
intro 17256
mp 675 2207 17257
intro 17258
dne 17259
mp 673 17254 17260
intro 17261
mp 384 2207 2207
intro 17263
intro 17264
mp 675 2207 17265
intro 17266
dne 17267
mp 384 17262 17268
intro 17269
mp 676 17270 2207
intro 17271
mp 666 2207 2207
intro 17273
intro 17274
mp 668 2207 17275
intro 17276
dne 17277
mp 666 17272 17278
intro 17279
mp 661 2207 2207
intro 17281
intro 17282
mp 668 2207 17283
intro 17284
dne 17285
mp 661 17280 17286
intro 17287
mp 669 17288 2207
intro 17289
intro 17290
gen 17291
gen 17292
gen 17293
gen 17294
mp 682 17123 17295
intro 17296
s 17132
+ 17298 1
= 17299 17132
imp 17300 89
all 17301
imp 17302 89
spec 181 644 2207
+ 17145 1
= 17305 17132
imp 17306 89
all 17307
imp 17308 89
= 17299 17145
imp 17310 89
all 17311
imp 17312 89
+ 9172 446
s 17314
+ 17315 1
+ 9168 127
= 17316 17317
imp 17318 89
all 17319
imp 17320 89
+ 17317 1
= 17322 5
imp 17323 89
all 17324
imp 17325 89
= 17316 5
imp 17327 89
all 17328
imp 17329 89
imp 17326 17330
imp 17321 17331
* 1022 127
+ 17333 590
s 17334
+ 17335 1
= 17336 17
imp 17337 89
all 17338
imp 17339 89
= 17336 5
imp 17341 89
all 17342
imp 17343 89
imp 108 17344
imp 17340 17345
all 17346
s 644
spec 125 17348 2207
spec 17347 647 17349
spec 17332 644 17350
+ 9169 638
+ 17352 1
= 17353 17145
imp 17354 89
all 17355
imp 17356 89
= 17299 17352
imp 17358 89
all 17359
imp 17360 89
+ 9172 848
= 17316 17362
imp 17363 89
all 17364
imp 17365 89
+ 17362 1
= 17367 5
imp 17368 89
all 17369
imp 17370 89
imp 17371 17330
imp 17366 17372
+ 643 636
spec 17347 17374 17349
spec 17373 647 17375
+ 9169 636
+ 17377 1
= 17378 17352
imp 17379 89
all 17380
imp 17381 89
= 17299 17377
imp 17383 89
all 17384
imp 17385 89
+ 9172 638
= 17316 17387
imp 17388 89
all 17389
imp 17390 89
+ 17387 1
= 17392 5
imp 17393 89
all 17394
imp 17395 89
imp 17396 17330
imp 17391 17397
+ 643 380
spec 17347 17399 17349
spec 17398 17374 17400
= 17348 17399
= 17298 1
imp 17403 17330
spec 110 17348 2207
spec 17404 17399 17405
= 1 17377
addS 643 112
law 17408
refl 17399
law 17410
subst 17407 17399 17348 17409 17411
mp 17402 17406 17412
mp 17386 17401 17413
+ 9169 1
= 17415 9169
imp 17416 89
all 17417
imp 17418 89
+ 9172 1
= 17420 9172
imp 17421 89
all 17422
imp 17423 89
+ 9172 5
= 17392 17425
imp 17426 89
all 17427
imp 17428 89
imp 5440 17429
imp 17424 17430
+ 17333 1
= 17432 17333
imp 17433 89
all 17434
imp 17435 89
+ 17333 17
+ 17437 1
+ 17333 5
= 17438 17439
imp 17440 89
all 17441
imp 17442 89
imp 108 17443
imp 17436 17444
all 17445
+ 15439 1
= 17447 112
imp 17448 89
all 17449
imp 17450 89
+ 15439 17
+ 17452 1
= 17453 135
imp 17454 89
all 17455
imp 17456 89
imp 108 17457
imp 17451 17458
all 17459
all 17460
spec 144 643 2207
spec 17461 643 17462
spec 17446 380 17463
spec 17431 636 17464
spec 92 643 2207
mp 17419 17465 17466
mp 642 17467 2207
mp 17382 17414 17468
mp 17361 17376 17469
+ 952 1
= 17471 17145
imp 17472 89
all 17473
imp 17474 89
= 17353 952
imp 17476 89
all 17477
imp 17478 89
= 17367 9168
imp 17480 89
all 17481
imp 17482 89
+ 9168 1
= 17484 5
imp 17485 89
all 17486
imp 17487 89
imp 17488 17371
imp 17483 17489
+ 17333 1022
+ 17491 1
= 17492 17
imp 17493 89
all 17494
imp 17495 89
= 17492 5
imp 17497 89
all 17498
imp 17499 89
imp 108 17500
imp 17496 17501
all 17502
spec 125 17374 2207
spec 17503 646 17504
spec 17490 647 17505
* 638 168
+ 17507 1
= 17508 952
imp 17509 89
all 17510
imp 17511 89
= 17353 17507
imp 17513 89
all 17514
imp 17515 89
* 848 380
= 17367 17517
imp 17518 89
all 17519
imp 17520 89
+ 17517 1
= 17522 5
imp 17523 89
all 17524
imp 17525 89
imp 17526 17371
imp 17521 17527
* 636 6
spec 17503 17529 17504
spec 17528 646 17530
= 17374 17529
= 17352 1
imp 17533 17371
spec 110 17374 2207
spec 17534 17529 17535
= 1 17507
mulS 636 5
law 17538
refl 17529
law 17540
subst 17537 17529 17374 17539 17541
mp 17532 17536 17542
mp 17516 17531 17543
= 17522 1120
imp 17545 89
all 17546
imp 17547 89
imp 12637 17548
imp 14436 17549
= 1023 1022
imp 17551 89
all 17552
imp 17553 89
+ 8007 1
= 17555 1469
imp 17556 89
all 17557
imp 17558 89
imp 108 17559
imp 17554 17560
all 17561
* 1222 17
+ 17563 1
= 17564 148
imp 17565 89
all 17566
imp 17567 89
imp 108 17568
imp 5870 17569
all 17570
all 17571
spec 157 636 2207
spec 17572 636 17573
spec 17562 6 17574
spec 17550 1 17575
mp 14432 17576 14470
mp 186 17577 2207
mp 17512 17544 17578
mp 17479 17506 17579
= 647 647
spec 17473 17 2207
mp 17581 17582 17237
intro 17583
mp 17475 17580 17584
mp 17357 17470 17585
mp 17313 17351 17586
= 647 644
= 17145 1
imp 17589 17326
spec 110 647 2207
spec 17590 644 17591
= 1 17132
refl 644
law 17594
subst 17593 644 446 2207 17595
subst 17589 446 644 17596 2207
mp 17588 17592 17597
mp 17309 17587 17598
mp 17303 17304 17599
intro 17600
imp 204 89
spec 236 1 2207
spec 235 5 17603
mp 17602 17604 2207
mp 186 17601 17605
intro 17606
dne 17607
intro 17608
intro 17609
intro 17610
gen 17611
gen 17612
gen 17613
gen 17614
gen 17615
gen 17616
mp 657 17297 17617
intro 17618
+ 5 269
= 17620 127
spec 6227 269 2207
* 5 506
+ 17 17623
= 17624 1
= 25 42
spec 15 5 2207
spec 17626 269 17627
subst 17625 270 127 17098 17628
mp 17621 17622 17629
intro 17630
mp 6229 2207 17631
intro 17632
gen 17633
mp 273 17093 17634
intro 17635
dne 17636
intro 17637
gen 17638
gen 17639
gen 17640
gen 17641
mp 635 17619 17642
intro 17643
* 6 446
s 17645
* 17646 1
* 16381 17
s 17648
= 17647 17649
imp 17650 89
all 17651
imp 17652 89
imp 3186 17653
all 17654
imp 17655 89
all 17656
imp 204 450
imp 326 17658
all 17659
* 6 590
s 17661
* 17662 1
* 15054 17
s 17664
= 17663 17665
imp 17666 89
all 17667
imp 17668 89
imp 501 17669
all 17670
imp 17671 89
all 17672
imp 17673 89
imp 17660 17674
imp 441 17675
spec 520 17 2207
spec 17676 5 17677
mp 571 17678 2207
mp 578 17679 2207
+ 16386 112
= 5 17681
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 16956 17686
imp 17687 89
imp 774 16048
imp 758 17689
all 17690
all 17691
imp 17692 89
imp 17688 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
s 17095
* 505 446
+ 17700 17
* 17699 17701
+ 446 17702
= 17703 540
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 538 17708
imp 17709 89
* 16416 112
s 17711
* 16415 597
+ 17713 127
* 17712 17714
+ 597 17715
= 17716 599
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
imp 596 17721
imp 17722 89
imp 606 17723
imp 589 17724
all 17725
all 17726
imp 17727 89
imp 17710 17728
imp 17729 89
s 399
* 263 127
+ 17732 5
* 17731 17733
+ 127 17734
spec 17696 17735 2207
= 25 505
imp 17737 89
all 17738
imp 17739 89
imp 121 15273
spec 175 5 2207
spec 17741 263 17742
= 128 505
imp 17744 89
all 17745
imp 17746 89
imp 2460 121
imp 6439 17748
imp 108 710
imp 3372 17750
all 17751
spec 125 5 2207
spec 17752 112 17753
spec 17749 263 17754
mp 6196 17755 2207
+ 14955 1
= 17757 505
imp 17758 89
all 17759
imp 17760 89
= 128 14955
imp 17762 89
all 17763
imp 17764 89
* 51 446
= 2203 17766
imp 17767 89
all 17768
imp 17769 89
+ 17766 1
= 17771 5
imp 17772 89
all 17773
imp 17774 89
imp 17775 2460
imp 17770 17776
spec 3389 9199 3390
spec 17777 263 17778
= 112 9199
imp 12722 2460
spec 110 112 2207
spec 17781 9199 17782
= 1 14955
spec 56 112 2207
refl 9199
law 17786
subst 17784 9199 112 17785 17787
mp 17780 17783 17788
mp 17765 17779 17789
= 17771 643
imp 17791 89
all 17792
imp 17793 89
imp 2460 17794
imp 14039 17795
= 313 638
imp 17797 89
all 17798
imp 17799 89
+ 9196 1
= 17801 952
imp 17802 89
all 17803
imp 17804 89
imp 108 17805
imp 17800 17806
all 17807
= 17801 148
imp 17809 89
all 17810
imp 17811 89
imp 108 17812
imp 571 17813
all 17814
all 17815
spec 157 51 2207
spec 17816 168 17817
spec 17808 112 17818
spec 17796 112 17819
mp 14035 17820 14048
spec 92 112 2207
mp 7226 17821 17822
mp 17761 17790 17823
mp 17747 17756 17824
mp 17740 17743 17825
mp 538 2207 17826
* 1 17733
+ 17828 127
* 17829 264
+ 17830 5
= 17735 17831
spec 17705 17829 2207
s 548
* 17834 17701
+ 446 17835
* 1 17701
+ 17837 446
* 17838 506
+ 17839 17
= 17836 17840
s 16957
* 16380 590
+ 17843 5
* 17842 17844
+ 590 17845
* 1 17844
+ 17847 590
* 17848 16381
+ 17849 5
= 17846 17850
all 17851
s 16980
* 16415 17
+ 17854 5
* 17853 17855
+ 17 17856
* 1 17855
+ 17858 17
* 17859 16416
+ 17860 5
= 17857 17861
all 17862
all 17863
spec 533 263 2207
spec 17864 127 17865
spec 17852 5 17866
spec 17841 1 17867
mp 17832 17833 17868
intro 17869
mp 17707 17827 17870
intro 17871
mp 17710 2207 17872
= 17035 17715
imp 17874 89
all 17875
imp 17876 89
* 15599 1
= 17878 5
imp 17879 89
all 17880
imp 17881 89
+ 765 5
= 17883 15636
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
imp 15635 17888
imp 17889 89
imp 17882 17890
imp 15643 17891
+ 17843 112
* 17649 17893
= 169 15645
imp 17895 89
all 17896
imp 17897 89
+ 15650 17
= 798 17899
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 17898 17904
imp 17905 89
* 15645 1
= 17907 5
imp 17908 89
all 17909
imp 17910 89
+ 798 5
= 17912 17899
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 17898 17917
imp 17918 89
imp 17911 17919
imp 17906 17920
all 17921
= 169 16165
imp 17923 89
all 17924
imp 17925 89
+ 16170 17
= 1036 17927
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 17926 17932
imp 17933 89
* 16165 1
= 17935 5
imp 17936 89
all 17937
imp 17938 89
+ 1036 5
= 17940 17927
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
imp 17926 17945
imp 17946 89
imp 17939 17947
imp 17934 17948
all 17949
all 17950
= 1179 540
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
imp 538 17956
imp 17957 89
+ 1179 5
= 17959 540
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 538 17964
imp 17965 89
imp 552 17966
imp 17958 17967
all 17968
all 17969
all 17970
spec 566 590 2207
spec 17971 446 17972
spec 17951 5 17973
spec 17922 1 17974
spec 17892 17894 17975
mp 606 17976 2207
= 17035 17712
imp 17978 89
all 17979
imp 17980 89
* 848 597
s 17982
* 17983 127
s 17984
= 17878 17985
imp 17986 89
all 17987
imp 17988 89
* 17985 5
= 17878 17990
imp 17991 89
all 17992
imp 17993 89
imp 17989 17994
= 17907 17
imp 17996 89
all 17997
imp 17998 89
= 17907 69
imp 18000 89
all 18001
imp 18002 89
imp 17999 18003
all 18004
spec 346 17646 2207
spec 18005 17649 18006
spec 17995 17893 18007
* 6 597
s 18009
* 18010 1
= 18011 17985
imp 18012 89
all 18013
imp 18014 89
imp 3886 18015
spec 18016 5 2207
mp 589 18017 2207
mp 17981 18008 18018
mp 17877 17977 18019
intro 18020
intro 18021
gen 18022
gen 18023
mp 17727 17873 18024
intro 18025
mp 17730 17736 18026
intro 18027
mp 17698 2207 18028
intro 18029
gen 18030
mp 17657 17680 18031
intro 18032
dne 18033
intro 18034
intro 18035
intro 18036
gen 18037
gen 18038
gen 18039
gen 18040
mp 630 17644 18041
intro 18042
mp 538 2207 2207
intro 18044
intro 18045
mp 546 2207 18046
intro 18047
dne 18048
mp 538 2207 18049
mp 544 2207 2207
intro 18051
intro 18052
mp 546 2207 18053
intro 18054
dne 18055
+ 590 17
= 18057 17681
imp 18058 89
all 18059
imp 18060 89
= 16957 17
imp 18062 89
all 18063
+ 16421 127
= 1639 18065
imp 18066 89
all 18067
imp 18068 89
* 8 16381
+ 18070 112
= 18057 18071
spec 18067 8 2207
* 18 16416
+ 18074 127
= 4009 18075
* 5 16381
+ 18077 112
subst 13313 590 18078 2207 13422
* 17 16416
+ 18080 127
+ 18081 1
= 18082 18075
* 16416 5
= 1 18084
refl 16957
law 18086
subst 18085 16957 17 2207 18087
subst 4134 17 16957 18088 4971
+ 18081 18084
= 18090 1
* 1 10340
+ 10859 112
+ 10341 18093
+ 5 18094
+ 10892 18095
+ 18092 18096
+ 1 18097
= 1 18075
= 18075 1
+ 10341 10859
+ 5 18101
+ 10892 18102
+ 18092 18103
+ 1 18104
+ 18105 112
+ 10362 9184
+ 17 18107
+ 10894 18108
+ 11625 18109
+ 5 18110
+ 18111 127
= 18112 1
+ 18104 112
+ 1 18114
+ 18110 127
+ 5 18116
= 18117 8
= 18116 1
+ 18103 112
+ 18092 18120
+ 18109 127
+ 11625 18122
+ 11625 1
= 18123 18124
= 18122 1
+ 18102 112
+ 10892 18127
+ 18108 127
+ 10894 18129
+ 10894 1
= 18130 18131
= 18129 1
+ 18101 112
+ 5 18134
+ 18107 127
+ 17 18136
= 18137 25
+ 18107 1
+ 9184 1
+ 10362 18140
= 18139 18141
+ 10499 5
+ 18143 1
+ 10499 8
= 18144 18145
all 18146
spec 23 10341 2207
spec 18147 10859 18148
spec 18142 112 18149
refl 18135
law 18151
subst 18138 18134 18094 18150 18152
+ 18108 1
+ 17 18139
= 18154 18155
+ 112 8
= 159 18157
all 18158
spec 23 5 2207
spec 18159 18101 18160
spec 18156 112 18161
subst 18133 18135 18095 18153 18162
refl 18128
law 18164
subst 18132 18127 18095 18163 18165
+ 18109 1
+ 10894 18154
= 18167 18168
+ 11040 5
+ 18170 1
+ 11040 8
= 18171 18172
all 18173
spec 23 10892 2207
spec 18174 18102 18175
spec 18169 112 18176
subst 18126 18128 18096 18166 18177
refl 18121
law 18179
subst 18125 18120 18096 18178 18180
+ 18110 1
+ 11625 18167
= 18182 18183
+ 11632 5
+ 18185 1
+ 11632 8
= 18186 18187
all 18188
spec 23 18092 2207
spec 18189 18103 18190
spec 18184 112 18191
subst 18119 18121 18097 18181 18192
refl 18115
law 18194
subst 18118 18114 18097 18193 18195
+ 18111 1
+ 5 18182
= 18197 18198
spec 23 1 2207
spec 22 18104 18200
spec 18199 112 18201
subst 18113 18115 18098 18196 18202
= 18075 4973
= 18074 1
+ 10340 446
+ 51 18206
* 13 18207
+ 5 17
+ 10332 590
+ 51 18210
* 18209 18211
= 18212 1
+ 18092 10892
+ 1 18214
+ 18215 18102
+ 11625 10894
+ 5 18217
+ 18218 18108
= 18219 1
+ 18214 18102
+ 1 18221
+ 18217 18108
+ 5 18223
= 18224 8
+ 18217 1
+ 11625 18131
= 18226 18227
spec 18189 10892 18190
spec 18228 18102 18229
refl 18222
law 18231
subst 18225 18221 18104 18230 18232
+ 18218 1
+ 5 18226
= 18234 18235
spec 22 18214 18200
spec 18236 18102 18237
subst 18220 18222 18105 18233 18238
* 1 18207
* 5 18207
+ 18240 18241
* 5 18211
* 17 18211
+ 18243 18244
= 18245 1
+ 18215 18241
+ 18218 18244
= 18248 18234
= 18244 1
* 5 18206
+ 7867 18251
* 17 51
* 17 18210
+ 18253 18254
= 18255 1
+ 5 18251
+ 17 18254
= 18258 25
+ 10332 1
* 17 18260
+ 10362 70
= 18261 18262
spec 11573 10340 11574
spec 18263 446 18264
refl 18257
law 18266
subst 18259 18251 18101 18265 18267
+ 1 18254
= 18255 18269
spec 53 5 2207
refl 18252
law 18272
subst 18270 7867 5 18271 18273
subst 18256 18257 18102 18268 18274
* 17 313
+ 18253 70
= 18276 18277
spec 11573 51 11574
spec 18278 18206 18279
subst 18250 18252 18102 18275 18280
refl 18247
law 18282
subst 18249 18241 18102 18281 18283
+ 1 18244
= 18245 18285
= 18243 1
* 1 18206
+ 52 18288
* 5 18210
+ 7867 18290
= 18291 1
+ 1 18288
+ 5 18290
= 18294 8
* 5 18260
+ 11625 59
= 18296 18297
spec 74 1 2207
spec 73 10340 18299
spec 18298 446 18300
refl 18293
law 18302
subst 18295 18288 18214 18301 18303
+ 1 18290
= 18291 18305
refl 18289
law 18307
subst 18306 52 1 7870 18308
subst 18292 18293 18215 18304 18309
* 5 313
+ 7867 59
= 18311 18312
spec 73 51 18299
spec 18313 18206 18314
subst 18287 18289 18215 18310 18315
refl 18242
law 18317
subst 18286 18240 18215 18316 18318
subst 18246 18247 18216 18284 18319
* 18209 1
+ 59 70
= 18321 18322
spec 80 1 2207
spec 79 5 18324
spec 18323 18207 18325
subst 18213 18242 18216 18320 18326
subst 18213 18216 18105 18239 18327
* 13 16381
* 18209 16416
= 18330 18321
= 16416 1
+ 18206 51
+ 18210 51
= 18334 1
+ 10340 3923
+ 10332 313
+ 51 18260
= 18337 18338
+ 10364 8
+ 10364 1
+ 5 18341
= 18340 18342
all 18343
spec 34 10340 2207
spec 18344 51 18345
spec 18339 446 18346
+ 10340 3935
+ 10332 3937
= 18349 18260
refl 18348
law 18351
subst 18350 3935 3923 3943 18352
+ 18210 1
+ 10332 1030
= 18354 18355
+ 10364 5
+ 18357 1
= 18358 18340
all 18359
spec 23 10340 2207
spec 18360 446 18361
spec 18356 51 18362
subst 18335 18348 18336 18353 18363
subst 18335 18336 18207 18347 18364
s 18206
= 1 18334
+ 18206 0
s 18368
+ 18210 0
s 18370
= 18371 193
add0 18206
law 18373
refl 18369
law 18375
subst 18372 18368 18206 18374 18376
addS 18206 0
law 18378
subst 18335 18369 18366 18377 18379
refl 18333
law 18381
subst 18367 18333 18366 18380 18382
= 16416 193
= 16415 1
+ 51 127
* 18386 446
* 3923 590
= 18388 1
+ 446 10340
spec 3941 10340 3942
+ 17766 10340
* 51 590
+ 18393 10332
+ 1 10332
= 18394 18395
spec 56 446 2207
refl 18392
law 18398
subst 18396 17766 446 18397 18399
= 11580 11582
spec 9274 127 9275
spec 18401 446 18402
subst 18389 18392 18390 18400 18403
subst 18389 18390 18206 18391 18404
= 16415 9239
= 638 1
+ 127 51
spec 12034 51 12035
= 1 3935
= 3935 1
= 8955 193
add0 127
law 18413
refl 2938
law 18415
subst 18412 2937 127 18414 18416
addS 127 0
law 18418
subst 18411 2938 636 18417 18419
refl 18408
law 18421
subst 18410 18408 636 18420 18422
subst 18407 18408 18386 18409 18423
refl 16380
law 18425
subst 18406 636 18386 18424 18426
subst 18385 18387 18206 18405 18427
refl 16381
law 18429
subst 18384 16380 18206 18428 18430
subst 18332 18366 18333 18383 18431
subst 18332 18333 18207 18365 18432
refl 18329
law 18434
subst 18331 16381 18207 18433 18435
= 18074 16421
spec 17626 1 17627
refl 18070
law 18439
subst 18437 8 13 18438 18440
subst 18205 18329 18208 18436 18441
subst 18205 18208 18105 18328 18442
refl 18071
law 18444
subst 18204 18070 18105 18443 18445
subst 18100 18106 18098 18203 18446
subst 18099 18071 18098 18447 18445
+ 18095 18215
+ 9184 127
+ 10362 18450
+ 17 18451
+ 18452 18218
= 18453 1
+ 10892 18094
+ 18092 18455
+ 1 18456
+ 5 18457
+ 10894 18451
+ 11625 18459
+ 5 18460
+ 17 18461
= 18462 1
+ 5 18456
+ 1 18464
+ 17 18460
+ 5 18466
= 18467 8
= 18466 1
+ 5 18455
+ 18092 18470
+ 17 18459
+ 11625 18472
= 18473 18124
+ 17 18131
+ 10894 25
= 18475 18476
+ 5 113
= 18157 18478
all 18479
spec 34 5 2207
spec 18480 10892 18481
spec 18477 18094 18482
refl 18471
law 18484
subst 18474 18470 18096 18483 18485
+ 17 18124
+ 11625 25
= 18487 18488
spec 18480 18092 18481
spec 18489 18455 18490
subst 18469 18471 18097 18486 18491
refl 18465
law 18493
subst 18468 18464 18097 18492 18494
spec 18480 1 18481
spec 32 18456 18496
subst 18463 18465 18098 18495 18497
+ 18094 18215
+ 5 18499
+ 18451 18218
+ 17 18501
= 18502 25
= 18501 1
+ 10892 18093
+ 18092 18505
+ 1 18506
+ 10341 18507
+ 10894 18450
+ 11625 18509
+ 5 18510
+ 10362 18511
= 18512 1
+ 10341 18506
+ 1 18514
+ 10362 18510
+ 5 18516
= 18517 8
= 18516 1
+ 10341 18505
+ 18092 18520
+ 10362 18509
+ 11625 18522
= 18523 18124
+ 10362 18131
+ 10362 1
+ 10894 18526
= 18525 18527
+ 10499 1
+ 5 18529
= 18145 18530
all 18531
spec 34 10341 2207
spec 18532 10892 18533
spec 18528 18093 18534
refl 18521
law 18536
subst 18524 18520 18455 18535 18537
+ 10362 18124
+ 11625 18526
= 18539 18540
spec 18532 18092 18533
spec 18541 18505 18542
subst 18519 18521 18456 18538 18543
refl 18515
law 18545
subst 18518 18514 18456 18544 18546
+ 10362 8
+ 5 18526
= 18548 18549
spec 18532 1 18533
spec 18550 18506 18551
subst 18513 18515 18457 18547 18552
+ 18093 18215
+ 10341 18554
+ 18450 18218
+ 10362 18556
= 18557 18526
= 18556 1
+ 10892 112
+ 18092 18560
+ 1 18561
+ 10859 18562
+ 10894 127
+ 11625 18564
+ 5 18565
+ 9184 18566
= 18567 1
+ 10859 18561
+ 1 18569
+ 9184 18565
+ 5 18571
= 18572 8
= 18571 1
+ 10859 18560
+ 18092 18575
+ 9184 18564
+ 11625 18577
= 18578 18124
+ 9184 18131
+ 10894 18140
= 18580 18581
+ 9304 8
+ 5 9320
= 18583 18584
all 18585
spec 34 10859 2207
spec 18586 10892 18587
spec 18582 112 18588
refl 18576
law 18590
subst 18579 18575 18505 18589 18591
+ 9184 18124
+ 11625 18140
= 18593 18594
spec 18586 18092 18587
spec 18595 18560 18596
subst 18574 18576 18506 18592 18597
refl 18570
law 18599
subst 18573 18569 18506 18598 18600
+ 9184 8
+ 5 18140
= 18602 18603
spec 18586 1 18587
spec 18604 18561 18605
subst 18568 18570 18507 18601 18606
+ 112 18215
+ 10859 18608
+ 127 18218
+ 9184 18610
= 18611 18140
= 18610 1
+ 112 18214
+ 1 18614
+ 127 18217
+ 5 18616
= 18617 8
= 18616 1
+ 112 10892
+ 18092 18620
+ 127 10894
+ 11625 18622
= 18623 18124
spec 4974 10892 4975
refl 18621
law 18626
subst 18624 18620 18560 18625 18627
+ 127 18124
+ 11625 128
= 18629 18630
+ 446 8
+ 5 2203
= 18632 18633
all 18634
spec 34 112 2207
spec 18635 18092 18636
spec 18631 10892 18637
subst 18619 18621 18561 18628 18638
refl 18615
law 18640
subst 18618 18614 18561 18639 18641
spec 18635 1 18636
spec 3930 18214 18643
subst 18613 18615 18562 18642 18644
refl 18609
law 18646
subst 18612 18608 18562 18645 18647
+ 18450 1
+ 9184 128
= 18649 18650
+ 9304 5
+ 18652 1
= 18653 18583
all 18654
spec 23 10859 2207
spec 18655 112 18656
spec 18651 18215 18657
subst 18559 18609 18563 18648 18658
subst 18559 18563 18507 18607 18659
refl 18555
law 18661
subst 18558 18554 18507 18660 18662
+ 18451 1
+ 10362 18649
= 18664 18665
spec 18147 18093 18148
spec 18666 18215 18667
subst 18504 18555 18508 18663 18668
subst 18504 18508 18457 18553 18669
refl 18500
law 18671
subst 18503 18499 18457 18670 18672
+ 18452 1
+ 17 18664
= 18674 18675
spec 18159 18094 18160
spec 18676 18215 18677
subst 18454 18500 18458 18673 18678
subst 18454 18458 18098 18498 18679
+ 18095 16957
+ 18452 18084
= 18682 18674
= 18084 1
* 18207 1
* 18211 5
= 18686 1
* 18206 1
+ 55 18688
* 18210 5
+ 244 18690
= 18691 1
+ 1 18688
+ 5 18690
= 18694 8
= 18690 1
* 10340 1
+ 18697 10901
* 10332 5
+ 18699 10903
= 18700 1
+ 18092 10901
+ 11625 10903
= 18703 18124
refl 18702
law 18705
subst 18704 10901 10892 10907 18706
= 18700 11589
= 18699 1
* 127 10892
* 446 10894
= 18711 1
* 10943 446
* 10859 1
* 5 10901
= 18714 18715
spec 85 127 10898
spec 18716 446 18717
* 10842 446
* 10823 590
= 18720 9239
= 10901 10892
spec 66 127 2207
spec 18722 1 18723
refl 18719
law 18725
subst 18721 10842 10943 18724 18726
= 1 18720
spec 11291 1 11292
spec 10826 446 18729
subst 18728 18719 18710 18730 18726
subst 18712 18719 18713 18727 18731
subst 18712 18713 18092 18718 18732
* 127 10901
* 446 10903
= 18735 10901
refl 18734
law 18737
subst 18736 10901 10892 10907 18738
spec 11799 1 11800
subst 18709 18734 18710 18739 18740
subst 18709 18710 18092 18733 18741
refl 18698
law 18743
subst 18708 18697 18092 18742 18744
subst 18701 18702 18214 18707 18745
* 18210 1
+ 11797 9238
= 18747 18748
* 18357 1
+ 11823 59
= 18750 18751
all 18752
spec 80 10340 2207
spec 18753 446 18754
spec 18749 1 18755
subst 18696 18698 18214 18746 18756
refl 18693
law 18758
subst 18695 18688 18214 18757 18759
+ 1 18690
= 18691 18761
refl 18689
law 18763
subst 18762 55 1 11591 18764
subst 18692 18693 18215 18760 18765
* 18211 1
+ 55 18747
= 18767 18768
spec 9274 18206 9275
spec 18769 1 18770
subst 18687 18689 18215 18766 18771
= 18084 64
subst 18773 16381 18207 18433 18087
subst 18684 18685 18215 18772 18774
refl 18681
law 18776
subst 18683 16957 18215 18775 18777
+ 1 18084
= 18090 18779
= 18081 1
= 18081 4973
= 18080 1
= 18080 70
refl 18077
law 18785
subst 18784 16381 18207 18433 18786
subst 18783 18241 18102 18281 18787
refl 18078
law 18789
subst 18782 18077 18102 18788 18790
subst 18781 18127 18095 18163 18791
+ 18078 16957
refl 18793
law 18794
subst 18780 18078 18095 18792 18795
subst 18091 18681 18449 18778 18796
subst 18091 18449 18098 18680 18797
subst 18091 18098 18071 18448 18798
subst 18083 16957 17 18089 18799
subst 18076 18078 590 18079 18800
mp 18072 18073 18801
intro 18802
mp 18069 2207 18803
intro 18804
gen 18805
mp 18064 2207 18806
intro 18807
dne 18808
mp 18061 2207 18809
intro 18810
gen 18811
mp 543 18056 18812
intro 18813
dne 18814
mp 557 18050 18815
intro 18816
intro 18817
intro 18818
gen 18819
gen 18820
gen 18821
gen 18822
gen 18823
mp 567 18043 18824
intro 18825
+ 13306 17
* 741 18827
+ 112 18828
= 18829 1
* 1 11102
* 112 112
* 17 18832
* 1 18833
+ 17 11102
+ 5 18835
+ 18834 18836
+ 18831 18837
+ 10328 18838
+ 64 18839
* 5 18827
+ 18841 112
* 18842 636
+ 18843 17
= 1 18844
= 18844 1
+ 18834 18835
+ 18831 18847
+ 10328 18848
+ 64 18849
+ 18850 5
* 112 127
* 5 18852
* 127 127
* 112 18854
* 5 18855
+ 112 18852
+ 18856 18857
+ 18853 18858
+ 10375 18859
+ 11039 18860
+ 18861 17
= 18862 1
+ 18849 5
+ 64 18864
+ 18860 17
+ 11039 18866
= 18867 11126
= 18866 1
+ 18848 5
+ 10328 18870
+ 18859 17
+ 10375 18872
= 18873 10404
= 18872 1
+ 18847 5
+ 18831 18876
+ 18858 17
+ 18853 18878
+ 18853 1
= 18879 18880
= 18878 1
+ 18835 5
+ 18834 18883
+ 18857 17
+ 18856 18885
+ 18856 1
= 18886 18887
= 18885 1
+ 5 11102
+ 17 18890
+ 112 25
+ 17 113
= 18892 18893
spec 3931 5 3932
spec 18894 11102 18895
+ 17 11103
+ 18852 17
+ 112 18898
= 18899 113
+ 18852 1
+ 1 18852
= 18901 18902
spec 15 11102 2207
spec 18903 5 18904
refl 18897
law 18906
subst 18900 11103 18890 18905 18907
+ 18857 1
+ 112 18901
= 18909 18910
spec 3952 11102 3953
spec 18911 5 18912
subst 18889 18897 18891 18908 18913
subst 18889 18891 18836 18896 18914
refl 18884
law 18916
subst 18888 18883 18836 18915 18917
+ 18858 1
+ 18856 18909
= 18919 18920
* 446 446
* 127 18922
* 17 18923
+ 18924 5
+ 18925 1
+ 18924 8
= 18926 18927
all 18928
spec 23 18834 2207
spec 18929 18835 18930
spec 18921 5 18931
subst 18882 18884 18837 18918 18932
refl 18877
law 18934
subst 18881 18876 18837 18933 18935
+ 18859 1
+ 18853 18919
= 18937 18938
* 17 10340
+ 18940 5
+ 18941 1
+ 18940 8
= 18942 18943
all 18944
spec 23 18831 2207
spec 18945 18847 18946
spec 18939 5 18947
subst 18875 18877 18838 18936 18948
refl 18871
law 18950
subst 18874 18870 18838 18949 18951
+ 18860 1
+ 10375 18937
= 18953 18954
spec 10780 18848 10781
spec 18955 5 18956
subst 18869 18871 18839 18952 18957
refl 18865
law 18959
subst 18868 18864 18839 18958 18960
+ 18861 1
+ 11039 18953
= 18962 18963
spec 12054 18849 12055
spec 18964 5 18965
subst 18863 18865 18840 18961 18966
= 18844 42
= 18843 1
+ 18831 17
+ 64 18970
* 18971 3986
+ 18853 112
+ 11039 18973
* 18974 18386
= 18975 1
+ 64 10328
+ 18977 18848
+ 11039 10375
+ 18979 1
+ 11039 10404
= 18980 18981
spec 12054 10328 12055
spec 18982 18848 18983
* 64 3986
* 18970 3986
+ 18985 18986
* 11039 18386
* 18973 18386
+ 18988 18989
= 18990 1
+ 18977 18986
+ 18979 18989
= 18993 18980
= 18989 1
+ 18831 18834
+ 18996 18835
+ 18853 18856
+ 18998 1
+ 18853 18887
= 18999 19000
spec 18945 18834 18946
spec 19001 18835 19002
* 18831 3986
* 17 3986
+ 19004 19005
* 18853 18386
* 112 18386
+ 19007 19008
= 19009 1
+ 18996 19005
+ 18998 19008
= 19012 18999
= 19008 1
+ 18253 11102
* 112 51
+ 19016 18852
= 19017 18902
spec 53 17 2207
refl 19015
law 19020
subst 19018 18253 17 19019 19021
* 112 313
+ 19016 335
= 19023 19024
* 127 8
* 127 5
+ 19027 10842
= 19026 19028
all 19029
spec 74 17 2207
spec 19030 51 19031
spec 19025 112 19032
subst 19014 19015 18835 19022 19033
refl 19011
law 19035
subst 19013 19005 18835 19034 19036
+ 1 19008
= 19009 19038
= 19007 1
* 18831 51
* 18831 112
+ 19041 19042
* 18853 51
* 18853 127
+ 19044 19045
= 19046 1
+ 18831 19042
+ 18853 19045
= 19049 18880
= 19045 1
* 11102 112
* 1 19052
* 18852 127
* 5 19054
= 19055 59
* 18852 1
* 112 10842
= 19057 19058
* 19027 1
* 127 59
= 19060 19061
all 19062
spec 86 17 2207
spec 19063 112 19064
spec 19059 112 19065
refl 19053
law 19067
subst 19056 19052 18833 19066 19068
* 18853 1
* 5 19057
= 19070 19071
spec 85 11102 10898
spec 19072 112 19073
subst 19051 19053 18834 19069 19074
refl 19048
law 19076
subst 19050 19042 18834 19075 19077
+ 1 19045
= 19046 19079
spec 53 18831 2207
refl 19043
law 19082
subst 19080 19041 18831 19081 19083
subst 19047 19048 18996 19078 19084
* 18853 313
+ 19044 19070
= 19086 19087
* 18940 8
* 18940 5
* 18940 1
+ 19090 19091
= 19089 19092
all 19093
spec 74 18831 2207
spec 19094 51 19095
spec 19088 112 19096
subst 19040 19043 18996 19085 19097
refl 19006
law 19099
subst 19039 19004 18996 19098 19100
subst 19010 19011 18997 19037 19101
* 18973 1
+ 19070 335
= 19103 19104
* 18941 1
+ 19091 59
= 19106 19107
all 19108
spec 80 18831 2207
spec 19109 17 19110
spec 19105 3986 19111
subst 18995 19006 18997 19102 19112
subst 18995 18997 18848 19003 19113
refl 18992
law 19115
subst 18994 18986 18848 19114 19116
+ 1 18989
= 18990 19118
= 18988 1
* 64 51
+ 19121 11045
* 11039 51
+ 19123 11048
= 19124 1
+ 64 11045
+ 11039 11048
= 19127 11126
refl 19126
law 19129
subst 19128 11045 10328 11094 19130
+ 1 11048
= 19124 19132
spec 53 64 2207
refl 19122
law 19135
subst 19133 19121 64 19134 19136
subst 19125 19126 18977 19131 19137
* 11039 313
+ 19123 11090
= 19139 19140
spec 12014 51 12015
spec 19141 112 19142
subst 19120 19122 18977 19138 19143
refl 18987
law 19145
subst 19119 18985 18977 19144 19146
subst 18991 18992 18978 19117 19147
* 18974 1
+ 11090 19103
= 19149 19150
spec 11108 18970 11109
spec 19151 3986 19152
subst 18976 18987 18978 19148 19153
subst 18976 18978 18850 18984 19154
* 18971 380
* 18974 636
= 19157 19149
= 636 1
spec 4974 51 4975
= 1 18408
= 18408 1
= 2938 193
refl 4018
law 19164
subst 19163 3210 112 3212 19165
addS 112 0
law 19167
subst 19162 4018 380 19166 19168
refl 4013
law 19170
subst 19161 4013 380 19169 19171
subst 19159 4013 3986 19160 19172
refl 19156
law 19174
subst 19158 380 3986 19173 19175
* 1 636
= 18843 19177
= 18842 1
+ 64 18831
+ 19180 17
+ 11039 18853
+ 19182 1
+ 11039 18880
= 19183 19184
spec 12054 18831 12055
spec 19185 17 19186
= 18842 4009
= 18841 1
* 1 18890
* 5 25
+ 11039 59
= 19191 19192
spec 73 5 18299
spec 19193 11102 19194
= 18841 59
= 18827 1
= 18827 42
= 10842 10943
spec 66 112 2207
spec 19199 17 19200
refl 523
law 19202
subst 19198 430 11102 19201 19203
subst 19197 11103 18890 18905 19204
refl 526
law 19206
subst 19196 523 18890 19205 19207
subst 19189 19190 19180 19195 19208
refl 527
law 19210
subst 19188 526 19180 19209 19211
subst 19179 19181 18971 19187 19212
refl 528
law 19214
subst 19178 527 18971 19213 19215
subst 18969 19156 18972 19176 19216
subst 18969 18972 18850 19155 19217
refl 529
law 19219
subst 18968 528 18850 19218 19220
subst 18846 18851 18840 18967 19221
subst 18845 529 18840 19222 19220
+ 18834 18890
+ 18831 19224
+ 10328 19225
+ 64 19226
+ 17 19227
+ 17 18852
+ 18856 19229
+ 18853 19230
+ 10375 19231
+ 11039 19232
+ 112 19233
= 19234 1
+ 17 19226
+ 64 19236
+ 112 19232
+ 11039 19238
= 19239 11126
= 19238 1
+ 17 19225
+ 10328 19242
+ 112 19231
+ 10375 19244
= 19245 10404
= 19244 1
+ 17 19224
+ 18831 19248
+ 112 19230
+ 18853 19250
= 19251 18880
= 19250 1
+ 18834 18891
+ 112 19229
+ 18856 19255
= 19256 18887
refl 19254
law 19258
subst 19257 18891 18836 18896 19259
+ 112 18887
+ 18856 113
= 19261 19262
spec 3931 18834 3932
spec 19263 18890 19264
subst 19253 19254 18837 19260 19265
refl 19249
law 19267
subst 19252 19248 18837 19266 19268
+ 112 18880
+ 18853 113
= 19270 19271
spec 3931 18831 3932
spec 19272 19224 19273
subst 19247 19249 18838 19269 19274
refl 19243
law 19276
subst 19246 19242 18838 19275 19277
+ 112 10404
+ 10375 113
= 19279 19280
spec 3931 10328 3932
spec 19281 19225 19282
subst 19241 19243 18839 19278 19283
refl 19237
law 19285
subst 19240 19236 18839 19284 19286
+ 112 11126
+ 11039 113
= 19288 19289
spec 3931 64 3932
spec 19290 19226 19291
subst 19235 19237 18840 19287 19292
= 18829 113
= 18828 1
+ 1 9294
+ 51 19296
* 19297 18890
+ 5 10338
+ 51 19299
* 19300 19229
= 19301 1
+ 10328 18996
+ 64 19303
+ 18890 19304
+ 10375 18998
+ 11039 19306
+ 19229 19307
= 19308 1
+ 18834 11102
+ 18831 19310
+ 10328 19311
+ 64 19312
+ 5 19313
+ 18856 18852
+ 18853 19315
+ 10375 19316
+ 11039 19317
+ 17 19318
= 19319 1
+ 5 19312
+ 64 19321
+ 17 19317
+ 11039 19323
= 19324 11126
= 19323 1
+ 5 19311
+ 10328 19327
+ 17 19316
+ 10375 19329
= 19330 10404
= 19329 1
+ 5 19310
+ 18831 19333
+ 17 19315
+ 18853 19335
= 19336 18880
+ 17 18887
+ 18856 25
= 19338 19339
spec 18480 18834 18481
spec 19340 11102 19341
refl 19334
law 19343
subst 19337 19333 19224 19342 19344
+ 17 18880
+ 18853 25
= 19346 19347
spec 18480 18831 18481
spec 19348 19310 19349
subst 19332 19334 19225 19345 19350
refl 19328
law 19352
subst 19331 19327 19225 19351 19353
+ 17 10404
+ 10375 25
= 19355 19356
spec 18480 10328 18481
spec 19357 19311 19358
subst 19326 19328 19226 19354 19359
refl 19322
law 19361
subst 19325 19321 19226 19360 19362
+ 17 11126
+ 11039 25
= 19364 19365
spec 18480 64 18481
spec 19366 19312 19367
subst 19320 19322 19227 19363 19368
+ 11102 19304
+ 5 19370
+ 18852 19307
+ 17 19372
= 19373 25
= 19372 1
+ 11102 19303
+ 64 19376
+ 18852 19306
+ 11039 19378
= 19379 11126
= 19378 1
+ 11102 18996
+ 10328 19382
+ 18852 18998
+ 10375 19384
= 19385 10404
= 19384 1
+ 11102 18834
+ 18831 19388
+ 18852 18856
+ 18853 19390
= 19391 18880
spec 18903 18834 18904
refl 19389
law 19394
subst 19392 19388 19310 19393 19395
+ 18852 18880
+ 18853 18901
= 19397 19398
+ 10340 8
+ 10340 1
+ 5 19401
= 19400 19402
all 19403
spec 34 11102 2207
spec 19404 18831 19405
spec 19399 18834 19406
subst 19387 19389 19311 19396 19407
refl 19383
law 19409
subst 19386 19382 19311 19408 19410
+ 18852 10404
+ 10375 18901
= 19412 19413
spec 19404 10328 19405
spec 19414 18996 19415
subst 19381 19383 19312 19411 19416
refl 19377
law 19418
subst 19380 19376 19312 19417 19419
+ 18852 11126
+ 11039 18901
= 19421 19422
spec 19404 64 19405
spec 19423 19303 19424
subst 19375 19377 19313 19420 19425
refl 19371
law 19427
subst 19374 19370 19313 19426 19428
+ 19229 1
+ 17 18901
= 19430 19431
spec 18159 11102 18160
spec 19432 19304 19433
subst 19309 19371 19314 19429 19434
subst 19309 19314 19227 19369 19435
* 51 18890
* 19296 18890
+ 19437 19438
* 51 19229
* 19299 19229
+ 19440 19441
= 19442 1
+ 18890 19438
+ 19229 19441
= 19445 19430
= 19441 1
+ 10328 18834
+ 19180 19448
+ 10375 18856
+ 19182 19450
= 19451 1
+ 18831 19448
+ 64 19453
+ 18853 19450
+ 11039 19455
= 19456 11126
+ 18853 10404
+ 10375 18880
= 19458 19459
+ 18940 1
+ 5 19461
= 18943 19462
all 19463
spec 34 18831 2207
spec 19464 10328 19465
spec 19460 18834 19466
refl 19454
law 19468
subst 19457 19453 19303 19467 19469
spec 19185 19448 19186
subst 19452 19454 19304 19470 19471
* 9294 18890
+ 19190 19473
* 5 19229
* 10338 19229
+ 19475 19476
= 19477 1
+ 19180 19473
+ 19182 19476
= 19480 19183
= 19476 1
* 9294 5
* 9294 11102
+ 19483 19484
* 10338 17
* 10338 18852
+ 19486 19487
= 19488 1
+ 10328 19484
+ 10375 19487
= 19491 10404
= 19487 1
* 112 11102
* 1 19494
* 127 18852
* 5 19496
= 19497 59
= 19496 1
* 430 112
* 13306 127
= 19501 10943
refl 19500
law 19503
subst 19502 430 11102 19201 19504
= 1 19501
* 13306 1
* 127 335
= 19507 19508
spec 10827 17 10828
spec 19509 112 19510
subst 19506 19500 19494 19511 19504
subst 19499 19500 19052 19505 19512
subst 19499 19052 18833 19066 19513
refl 19495
law 19515
subst 19498 19494 18833 19514 19516
* 10338 1
* 5 10842
= 19518 19519
spec 85 112 10898
spec 19520 11102 19521
subst 19493 19495 18834 19517 19522
refl 19490
law 19524
subst 19492 19484 18834 19523 19525
+ 1 19487
= 19488 19527
= 19486 1
* 1 148
* 5 146
= 19531 59
spec 19199 5 19200
refl 19530
law 19534
subst 19532 148 10327 19533 19535
spec 19520 5 19521
subst 19529 19530 10328 19536 19537
refl 19485
law 19539
subst 19528 19483 10328 19538 19540
subst 19489 19490 19448 19526 19541
* 10338 25
+ 19486 19518
= 19543 19544
* 9183 8
* 9183 5
* 9183 1
+ 19547 19548
= 19546 19549
all 19550
spec 74 9294 2207
spec 19551 5 19552
spec 19545 11102 19553
subst 19482 19485 19448 19542 19554
refl 19479
law 19556
subst 19481 19473 19448 19555 19557
+ 1 19476
= 19477 19559
refl 19474
law 19561
subst 19560 19190 19180 19195 19562
subst 19478 19479 19449 19558 19563
* 19299 1
+ 59 19518
= 19565 19566
spec 79 9294 18324
spec 19567 18890 19568
subst 19447 19474 19449 19564 19569
subst 19447 19449 19304 19472 19570
refl 19444
law 19572
subst 19446 19438 19304 19571 19573
+ 1 19441
= 19442 19575
= 19440 1
* 51 11102
+ 244 19578
* 51 18852
+ 9196 19580
= 19581 1
+ 5 19578
+ 17 19580
= 19584 25
spec 56 11102 2207
refl 19583
law 19587
subst 19585 19578 11102 19586 19588
+ 1 19580
= 19581 19590
refl 19579
law 19592
subst 19591 244 5 11197 19593
subst 19582 19583 18890 19589 19594
* 51 25
+ 9196 55
= 19596 19597
spec 11020 5 11021
spec 19598 11102 19599
subst 19577 19579 18890 19595 19600
refl 19439
law 19602
subst 19576 19437 18890 19601 19603
subst 19443 19444 19305 19574 19604
* 19300 1
+ 55 19565
= 19606 19607
spec 9274 19296 9275
spec 19608 18890 19609
subst 19302 19439 19305 19605 19610
subst 19302 19305 19227 19436 19611
* 19297 523
* 19300 18827
= 19614 19606
refl 19613
law 19616
subst 19615 523 18890 19205 19617
* 1 18827
= 18828 19619
= 741 1
+ 19296 51
+ 19299 51
= 19623 1
+ 51 9294
+ 1 19625
+ 5 313
= 19627 8852
spec 34 1 2207
spec 33 51 19629
spec 19628 9294 19630
+ 9294 51
+ 1 19632
+ 10338 51
+ 5 19634
= 19635 8
+ 10338 1
+ 1 10338
= 19637 19638
spec 15 9294 2207
spec 19639 51 19640
refl 19633
law 19642
subst 19636 19632 19625 19641 19643
+ 19299 1
+ 5 19637
= 19645 19646
spec 22 9294 18200
spec 19647 51 19648
subst 19624 19633 19626 19644 19649
subst 19624 19626 19297 19631 19650
s 19296
= 1 19623
+ 19296 0
s 19654
+ 19299 0
s 19656
= 19657 193
add0 19296
law 19659
refl 19655
law 19661
subst 19658 19654 19296 19660 19662
addS 19296 0
law 19664
subst 19624 19655 19652 19663 19665
refl 19622
law 19667
subst 19653 19622 19652 19666 19668
= 741 193
= 643 1
* 3986 1
* 18386 5
= 19673 1
+ 55 335
+ 244 19027
= 19676 1
+ 1 335
+ 5 19027
= 19679 8
spec 19199 1 19200
refl 19678
law 19682
subst 19680 335 9294 19681 19683
+ 1 19027
= 19676 19685
refl 19675
law 19687
subst 19686 55 1 11591 19688
subst 19677 19678 19296 19684 19689
* 18386 1
+ 55 10842
= 19691 19692
spec 9274 112 9275
spec 19693 1 19694
subst 19674 19675 19296 19690 19695
= 643 64
refl 385
law 19698
subst 19697 380 3986 19173 19699
subst 19671 19672 19296 19696 19700
refl 522
law 19702
subst 19670 385 19296 19701 19703
subst 19621 19652 19622 19669 19704
subst 19621 19622 19297 19651 19705
refl 524
law 19707
subst 19620 522 19297 19706 19708
subst 19295 19613 19298 19618 19709
subst 19295 19298 19227 19612 19710
refl 525
law 19712
subst 19294 524 19227 19711 19713
subst 18830 19228 18840 19293 19714
subst 18830 18840 529 19223 19715
gen 19716
gen 19717
gen 19718
gen 19719
mp 534 18826 19720
intro 19721
imp 501 17653
all 19723
imp 19724 89
all 19725
imp 19726 89
imp 204 19727
all 19728
spec 19728 1 2207
spec 92 1 2207
mp 92 19730 19731
intro 19732
imp 384 17653
all 19734
imp 19735 89
all 19736
imp 19737 89
imp 234 19738
imp 19728 19739
all 19740
imp 1544 512
all 19742
imp 19743 89
all 19744
imp 19745 89
imp 97 19746
ind 19728
* 6 112
s 19749
* 19750 1
* 264 0
s 19752
= 19751 19753
imp 19754 89
all 19755
imp 19756 89
imp 1544 19757
all 19758
spec 19744 0 2207
spec 181 1 2207
imp 97 186
imp 262 19762
all 12639
spec 125 193 2207
spec 19764 0 19765
spec 19763 1 19766
mp 1544 19767 2207
mp 97 19768 6135
mp 180 19761 19769
intro 19770
dne 19771
intro 19772
gen 19773
mp 19759 19760 19774
intro 19775
intro 19776
mp 19747 19748 19777
spec 16916 5 16917
mp 102 19779 16919
mp 234 19780 2207
mp 204 2207 19781
* 16416 17
s 19783
= 17663 19784
imp 19785 89
all 19786
imp 19787 89
imp 7431 19788
all 19789
imp 19790 89
all 19791
imp 19792 89
* 462 5
= 19794 17842
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
* 592 5
= 19801 17853
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
all 19806
imp 19807 89
imp 3186 19808
imp 7226 19809
imp 16414 19810
imp 16407 19811
imp 15986 16464
imp 326 19813
all 19814
* 760 5
s 17878
= 19816 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
imp 234 19824
imp 6229 19825
imp 19815 19826
imp 16460 19827
all 19828
= 313 597
imp 19830 89
all 19831
imp 19832 89
= 59 765
imp 19834 89
all 19835
imp 19836 89
imp 445 19837
imp 326 19838
all 19839
* 793 5
* 15719 1
s 19842
= 19841 19843
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 234 19850
imp 457 19851
imp 19840 19852
imp 19833 19853
all 19854
all 19855
spec 478 112 2207
spec 19856 17 19857
spec 19829 17 19858
spec 19812 5 19859
mp 441 19860 2207
mp 453 19861 2207
spec 92 17 2207
mp 7170 19862 19863
mp 815 19864 2207
= 7 638
imp 19866 89
all 19867
imp 19868 89
* 17983 17
s 19870
= 18011 19871
imp 19872 89
all 19873
imp 19874 89
imp 19869 19875
all 19876
imp 19877 89
all 19878
imp 19879 89
= 7 848
imp 19881 89
all 19882
imp 19883 89
* 16669 1
* 16700 17
s 19886
= 19885 19887
imp 19888 89
all 19889
imp 19890 89
imp 19884 19891
all 19892
imp 19893 89
all 19894
imp 19895 89
* 127 19871
+ 19897 17
* 17983 19898
s 19899
= 18011 19900
imp 19901 89
all 19902
imp 19903 89
imp 19869 19904
all 19905
* 17 17842
+ 19907 1
spec 19894 19908 2207
* 793 1
= 19910 5
imp 19911 89
all 19912
imp 19913 89
s 18084
* 17712 19915
* 112 19915
+ 19917 5
* 16416 19918
s 19919
= 1 19900
* 17983 1
s 19922
* 127 19923
+ 19924 1
* 17983 19925
s 19926
* 17985 19923
= 19927 19928
* 16700 1
s 19930
* 5 19931
+ 19932 1
* 16700 19933
s 19934
* 16700 5
s 19936
* 19937 19931
= 19935 19938
all 19939
spec 489 16416 2207
spec 19940 112 19941
spec 19929 5 19942
refl 19920
law 19944
subst 19921 19920 19916 19943 19945
imp 6427 89
* 17985 19871
= 18011 19948
imp 19949 89
all 19950
imp 19951 89
* 16700 446
s 19953
= 19910 19954
imp 19955 89
all 19956
imp 19957 89
* 19954 5
= 19910 19959
imp 19960 89
all 19961
imp 19962 89
imp 19958 19963
= 17935 17
imp 19965 89
all 19966
imp 19967 89
= 17935 69
imp 19969 89
all 19970
imp 19971 89
imp 19968 19972
all 19973
* 193 590
s 19975
spec 346 19976 2207
spec 19974 17712 19977
spec 19964 19915 19978
= 19885 19954
imp 19980 89
all 19981
imp 19982 89
imp 3886 19983
spec 19984 1 2207
spec 210 1 2207
spec 209 127 19986
spec 349 1 2207
spec 348 127 19988
mp 19869 19989 2207
mp 5445 19987 19990
mp 19947 19991 2207
mp 2813 19985 19992
mp 18015 19979 19993
mp 19952 2207 19994
intro 19995
* 16700 112
s 19997
* 19954 19998
= 19885 19999
imp 20000 89
all 20001
imp 20002 89
subst 4994 1 127 2207 5265
* 848 765
s 20005
* 20006 1
= 20007 5
imp 20008 89
all 20009
imp 20010 89
* 19915 17712
= 1 19948
* 17985 1
* 1 17985
= 20014 20015
spec 66 17712 2207
spec 20016 19915 20017
refl 19916
law 20019
subst 20013 19916 20012 20018 20020
* 15689 1
= 20022 19871
imp 20023 89
all 20024
imp 20025 89
= 20007 19998
imp 20027 89
all 20028
imp 20029 89
* 19998 5
= 20007 20031
imp 20032 89
all 20033
imp 20034 89
imp 20030 20035
* 1022 798
s 20037
* 20038 1
= 20039 17
imp 20040 89
all 20041
imp 20042 89
= 20039 69
imp 20044 89
all 20045
imp 20046 89
imp 20043 20047
all 20048
spec 346 15660 2207
spec 20049 19915 20050
spec 20036 17712 20051
* 15660 17
= 20053 19915
spec 20024 17 2207
mp 20054 20055 2207
intro 20056
mp 20026 20052 20057
subst 20011 20012 19916 20021 20058
subst 20003 127 1 20004 20059
mp 19952 2207 20060
intro 20061
mp 19947 19996 20062
intro 20063
dne 20064
subst 19914 19916 19920 19946 20065
intro 20066
gen 20067
mp 19906 19909 20068
intro 20069
mp 19896 2207 20070
intro 20071
gen 20072
mp 19797 2207 20073
intro 20074
dne 20075
mp 19880 2207 20076
intro 20077
gen 20078
mp 19800 19865 20079
intro 20080
dne 20081
mp 19793 2207 20082
intro 20083
gen 20084
mp 19726 19782 20085
intro 20086
dne 20087
intro 20088
intro 20089
gen 20090
mp 19741 19778 20091
mp 19729 19733 20092
intro 20093
intro 20094
gen 20095
gen 20096
mp 521 19722 20097
intro 20098
s 148
* 17 20100
+ 20101 5
* 112 20102
s 20103
= 20104 1
* 17 17
* 5 20106
* 1 20107
+ 11137 11039
+ 20108 20109
+ 51 20110
s 430
* 20112 20100
= 1 20113
= 20113 1
+ 51 11039
+ 51 11137
* 20116 20117
+ 51 11102
+ 51 10327
* 20119 20120
= 20121 1
+ 20108 11039
+ 20117 20123
* 5 18833
+ 20125 11102
+ 20120 20126
= 20127 1
+ 11137 20123
+ 51 20129
+ 10327 20126
+ 51 20131
= 20132 313
+ 20125 1
+ 10327 20134
+ 10327 1
+ 20125 20136
= 20135 20137
+ 10374 8
+ 10374 1
+ 5 20140
= 20139 20141
all 20142
spec 34 11137 2207
spec 20143 20108 20144
spec 20138 11039 20145
refl 20130
law 20147
subst 20133 20129 20110 20146 20148
+ 20120 1
+ 51 20136
= 20150 20151
spec 8854 11137 8855
spec 20152 20123 20153
subst 20128 20130 20111 20149 20154
* 51 20117
* 11039 20117
+ 20156 20157
* 51 20120
* 11102 20120
+ 20159 20160
= 20161 1
+ 20117 20157
+ 20120 20160
= 20164 20150
= 20160 1
+ 11039 20108
+ 11102 1
+ 1 11102
= 20168 20169
spec 15 11039 2207
spec 20170 20108 20171
* 11039 11137
+ 19123 20173
* 11102 51
* 11102 10327
+ 20175 20176
= 20177 1
+ 11039 20173
+ 11102 20176
= 20180 20168
= 20176 1
* 1 20106
* 5 20183
* 5 18832
* 17 20185
= 20186 1
* 64 20106
spec 11092 20106 11093
* 59 20106
* 69 18832
* 1 18832
= 20191 20192
refl 20190
law 20194
subst 20193 59 64 11140 20195
= 1 20191
spec 84 20106 11145
subst 20197 20190 20184 20198 20195
subst 20187 20190 20188 20196 20199
subst 20187 20188 20108 20189 20200
* 17 11137
* 5 20202
* 112 10327
* 17 20204
= 20205 70
= 20204 1
* 11137 17
* 10327 1
* 5 335
= 20209 20210
spec 85 17 10898
spec 20211 17 20212
* 70 17
* 148 112
= 20215 9294
spec 12753 1 12754
refl 20214
law 20218
subst 20216 70 11137 20217 20219
= 1 20215
spec 19063 1 19064
spec 10866 17 20222
subst 20221 20214 20202 20223 20219
subst 20207 20214 20208 20220 20224
subst 20207 20208 20183 20213 20225
refl 20203
law 20227
subst 20206 20202 20183 20226 20228
spec 12762 11137 12763
subst 20182 20203 20184 20229 20230
subst 20182 20184 20108 20201 20231
refl 20179
law 20233
subst 20181 20173 20108 20232 20234
+ 1 20176
= 20177 20236
spec 53 11039 2207
refl 20174
law 20239
subst 20237 19123 11039 20238 20240
subst 20178 20179 20167 20235 20241
* 11102 313
+ 20175 11105
= 20243 20244
* 18852 8
* 18852 5
+ 20247 19057
= 20246 20248
all 20249
spec 74 11039 2207
spec 20250 51 20251
spec 20245 11137 20252
subst 20166 20174 20167 20242 20253
subst 20166 20167 20123 20172 20254
refl 20163
law 20256
subst 20165 20157 20123 20255 20257
+ 1 20160
= 20161 20259
= 20159 1
* 51 51
* 51 11137
+ 20262 20263
* 51 10327
+ 20262 20265
= 20266 1
+ 51 20263
+ 51 20265
= 20269 313
spec 56 11137 2207
refl 20268
law 20272
subst 20270 20263 11137 20271 20273
+ 1 20265
= 20266 20275
spec 56 51 2207
refl 20264
law 20278
subst 20276 20262 51 20277 20279
subst 20267 20268 20117 20274 20280
* 51 313
+ 20262 55
= 20282 20283
spec 11020 51 11021
spec 20284 11137 20285
subst 20261 20264 20117 20281 20286
refl 20158
law 20288
subst 20260 20156 20117 20287 20289
subst 20162 20163 20124 20258 20290
* 20119 1
+ 55 11105
= 20292 20293
spec 9274 11039 9275
spec 20294 20117 20295
subst 20122 20158 20124 20291 20296
subst 20122 20124 20111 20155 20297
* 20116 480
* 20119 20100
= 20300 20292
= 20100 1
+ 11137 51
+ 1 10327
= 20136 20304
spec 15 11137 2207
spec 20305 51 20306
s 11137
+ 10327 51
= 1 20309
= 20309 1
+ 11137 0
s 20312
+ 10327 0
s 20314
= 20315 193
add0 11137
law 20317
refl 20313
law 20319
subst 20316 20312 11137 20318 20320
addS 11137 0
law 20322
subst 20311 20313 20308 20321 20323
refl 20303
law 20325
subst 20310 20303 20308 20324 20326
= 20100 193
refl 480
law 20329
subst 20328 70 11137 20217 20330
subst 20302 20308 20303 20327 20331
subst 20302 20303 20117 20307 20332
refl 20299
law 20334
subst 20301 480 20117 20333 20335
* 1 20100
= 20113 20337
= 20112 1
+ 11039 51
spec 20170 51 20171
s 11039
+ 11102 51
= 1 20343
= 20343 1
+ 11039 0
s 20346
+ 11102 0
s 20348
= 20349 193
add0 11039
law 20351
refl 20347
law 20353
subst 20350 20346 11039 20352 20354
addS 11039 0
law 20356
subst 20345 20347 20342 20355 20357
refl 20340
law 20359
subst 20344 20340 20342 20358 20360
= 20112 193
refl 485
law 20363
subst 20362 69 11039 12755 20364
subst 20339 20342 20340 20361 20365
subst 20339 20340 20116 20341 20366
refl 486
law 20368
subst 20338 485 20116 20367 20369
subst 20115 20299 20118 20336 20370
subst 20115 20118 20111 20298 20371
subst 20114 486 20111 20372 20369
+ 20110 51
+ 10327 11102
+ 20125 20375
+ 20376 51
= 20377 1
+ 51 20109
+ 20108 20379
+ 20125 313
+ 51 20134
= 20381 20382
* 17 18855
+ 20384 8
+ 20384 1
+ 5 20386
= 20385 20387
all 20388
spec 34 20108 2207
spec 20389 51 20390
spec 20383 20109 20391
+ 20109 51
+ 20108 20393
+ 20375 51
+ 20125 20395
= 20396 20134
= 20395 1
+ 11137 20116
+ 10327 313
= 20400 20151
spec 20143 51 20144
spec 20401 11039 20402
+ 11137 20340
+ 10327 20343
= 20405 20136
refl 20404
law 20407
subst 20406 20340 20116 20341 20408
+ 20375 1
+ 10327 20168
= 20410 20411
+ 10374 5
+ 20413 1
= 20414 20139
all 20415
spec 23 11137 2207
spec 20416 11039 20417
spec 20412 51 20418
subst 20398 20404 20399 20409 20419
subst 20398 20399 20379 20403 20420
refl 20394
law 20422
subst 20397 20393 20379 20421 20423
+ 20376 1
+ 20125 20410
= 20425 20426
+ 20384 5
+ 20428 1
= 20429 20385
all 20430
spec 23 20108 2207
spec 20431 20109 20432
spec 20427 51 20433
subst 20378 20394 20380 20424 20434
subst 20378 20380 20111 20392 20435
s 20110
= 1 20377
+ 20110 0
s 20439
+ 20376 0
s 20441
= 20442 193
add0 20110
law 20444
refl 20440
law 20446
subst 20443 20439 20110 20445 20447
addS 20110 0
law 20449
subst 20378 20440 20437 20448 20450
refl 20374
law 20452
subst 20438 20374 20437 20451 20453
= 20104 193
= 20103 1
* 1 11039
+ 20457 5
+ 1 20458
* 17 20459
* 5 11102
+ 20461 17
+ 5 20462
* 112 20463
= 20464 1
* 17 20458
+ 70 20466
* 112 20462
+ 148 20468
= 20469 1
+ 11137 20466
+ 10327 20468
= 20472 20136
= 20468 1
* 17 20457
+ 20475 69
* 112 20461
+ 20477 430
= 20478 1
+ 20108 69
+ 20125 430
= 20481 20134
refl 20480
law 20483
subst 20482 69 11039 12755 20484
+ 1 430
= 20478 20486
= 20477 1
* 17 11039
* 1 20489
* 5 19494
= 20491 59
= 19494 1
* 11039 17
spec 12762 17 12763
* 69 17
= 19500 9294
refl 20496
law 20498
subst 20497 69 11039 12755 20499
= 1 19500
* 430 1
* 112 70
= 20502 20503
spec 19063 5 19064
spec 20504 17 20505
subst 20501 20496 20489 20506 20499
subst 20493 20496 20494 20500 20507
subst 20493 20494 20107 20495 20508
refl 20490
law 20510
subst 20492 20489 20107 20509 20511
* 11137 11039
spec 20211 11039 20212
* 70 11039
* 148 11102
= 20516 18831
refl 20515
law 20518
subst 20517 70 11137 20217 20519
= 1 20516
spec 10866 11039 20222
subst 20521 20515 20475 20522 20519
subst 20488 20515 20513 20520 20523
subst 20488 20513 20490 20514 20524
subst 20488 20490 20108 20512 20525
refl 20476
law 20527
subst 20487 20475 20108 20526 20528
subst 20479 20480 20123 20485 20529
+ 20461 1
* 112 20531
+ 20477 335
= 20532 20533
spec 19030 20457 19031
spec 20534 5 20535
subst 20474 20476 20123 20530 20536
refl 20471
law 20538
subst 20473 20466 20123 20537 20539
+ 1 20468
= 20469 20541
refl 20467
law 20543
subst 20542 70 11137 20217 20544
subst 20470 20471 20129 20540 20545
spec 19030 1 19031
spec 11572 20458 20547
subst 20465 20467 20129 20546 20548
subst 20465 20129 20110 20146 20549
= 20103 335
= 20102 1
+ 20458 1
+ 20462 5
= 20554 1
+ 20457 13
+ 20461 8
+ 5 20531
= 20557 20558
* 17 18852
+ 20560 8
+ 20560 1
+ 5 20562
= 20561 20563
all 20564
spec 34 20457 2207
spec 20565 1 20566
spec 20559 5 20567
+ 20457 8
+ 20461 18
= 20570 20531
refl 20569
law 20572
subst 20571 8 13 18438 20573
+ 20462 1
+ 20461 25
= 20575 20576
+ 20560 5
+ 20578 1
= 20579 20561
all 20580
spec 23 20457 2207
spec 20581 5 20582
spec 20577 1 20583
subst 20555 20569 20556 20574 20584
subst 20555 20556 20459 20568 20585
= 20102 13
= 20101 1
* 5 20117
* 17 20120
= 20590 1
+ 5 20457
spec 17626 20457 17627
* 5 11137
+ 7867 20594
* 17 10327
+ 18253 20596
= 20597 1
+ 5 20594
+ 17 20596
= 20600 25
= 20596 1
* 64 17
spec 11092 17 11093
* 59 17
* 69 112
= 20606 9294
refl 20605
law 20608
subst 20607 59 64 11140 20609
= 1 20606
spec 84 17 11145
subst 20611 20605 20594 20612 20609
subst 20602 20605 20603 20610 20613
subst 20602 20603 20457 20604 20614
refl 20599
law 20616
subst 20601 20594 20457 20615 20617
+ 1 20596
= 20597 20619
refl 20595
law 20621
subst 20620 7867 5 18271 20622
subst 20598 20599 20592 20618 20623
spec 18278 11137 18279
subst 20591 20595 20592 20624 20625
subst 20591 20592 20458 20593 20626
= 20101 70
refl 481
law 20629
subst 20628 480 20117 20333 20630
subst 20588 20589 20458 20627 20631
refl 482
law 20633
subst 20587 481 20458 20632 20634
subst 20552 20553 20459 20586 20635
refl 483
law 20637
subst 20551 482 20459 20636 20638
subst 20456 20460 20110 20550 20639
refl 484
law 20641
subst 20455 483 20110 20640 20642
subst 20105 20437 20374 20454 20643
subst 20105 20374 20111 20436 20644
subst 20105 20111 486 20373 20645
gen 20646
gen 20647
gen 20648
mp 490 20099 20649
intro 20650
* 15054 5
* 15660 1
s 20653
= 20652 20654
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
= 58 446
imp 20662 89
all 20663
spec 16413 193 2207
spec 317 1 2207
mp 317 20665 20666
imp 710 186
imp 16277 20668
spec 19764 17 19765
spec 20669 112 20670
+ 193 5
= 20672 17
spec 499 5 2207
+ 6 17
= 20675 1
+ 51 13
+ 168 5
= 1 20678
= 20678 1
+ 3984 5
= 20681 1
+ 51 18
= 20683 313
refl 8852
law 20685
subst 20684 8 13 18438 20686
+ 3984 1
+ 51 25
= 20688 20689
spec 8854 5 8855
spec 20690 1 20691
subst 20682 8852 20677 20687 20692
= 20678 13
= 168 1
+ 5 51
spec 17626 51 17627
= 1 4008
= 4008 1
s 7606
= 4017 193
refl 20700
law 20702
subst 20701 7606 5 7862 20703
addS 5 0
law 20705
subst 20699 20700 6 20704 20706
refl 20696
law 20708
subst 20698 20696 6 20707 20709
subst 20695 20696 8850 20697 20710
refl 7
law 20712
subst 20694 6 8850 20711 20713
subst 20680 8851 20677 20693 20714
subst 20679 7 20677 20715 20713
+ 313 5
spec 8854 1 8855
spec 8853 5 20718
= 20675 42
= 6 1
+ 1 51
spec 15 1 2207
spec 14 51 20723
= 1 20696
= 20696 1
+ 1 0
s 20727
= 20700 193
add0 1
law 20730
refl 20728
law 20732
subst 20729 20727 1 20731 20733
addS 1 0
law 20735
subst 20726 20728 193 20734 20736
refl 20722
law 20738
subst 20725 20722 193 20737 20739
subst 20721 20722 313 20724 20740
refl 20672
law 20742
subst 20720 193 313 20741 20743
subst 20676 20717 20677 20719 20744
subst 20676 20677 7 20716 20745
subst 20676 7 17 2207 20746
mp 20673 20674 20747
intro 20748
mp 501 20671 20749
mp 1311 20750 2207
mp 3186 20667 20751
* 16555 5
s 20022
= 20753 20754
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
* 15054 1
* 15053 15053
* 15053 20763
s 20764
= 20762 20765
imp 20766 89
all 20767
= 313 15053
imp 20769 89
all 20770
imp 20771 89
spec 428 458 2207
spec 14045 446 14046
mp 14035 20774 14048
mp 16460 20775 2207
mp 20772 20773 20776
* 638 765
s 20778
* 20779 5
s 20007
= 20780 20781
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
* 636 17
* 636 16554
* 20789 20790
+ 20791 5
* 16555 20792
= 20793 20754
imp 20794 89
all 20795
imp 20796 89
* 380 15053
* 13577 20798
+ 20799 1
spec 20786 20800 2207
* 15054 20800
* 15660 20799
s 20803
= 20802 20804
spec 20795 20799 2207
= 20793 1
* 15054 20799
+ 20808 20762
* 16555 20791
+ 20810 20753
= 20811 1
+ 20808 20765
* 16554 16554
* 16554 20814
s 20815
+ 20810 20816
= 20817 1
* 591 20799
s 20819
+ 20808 20820
* 15598 20791
s 20822
+ 20810 20823
= 20824 1
+ 15054 591
* 20826 20799
s 20827
+ 16555 15598
* 20829 20791
s 20830
* 1 20791
s 20832
= 20831 20833
= 1 15689
= 15689 1
+ 380 168
* 20837 590
s 20838
+ 636 380
* 20840 597
s 20841
= 20842 1
+ 15053 591
s 20844
= 1 20829
+ 16555 1
+ 16554 1
s 20848
= 20847 20849
spec 11 15053 2207
spec 20850 591 20851
refl 20826
law 20853
subst 20846 20826 20845 20852 20854
= 20842 193
* 20840 1
+ 646 385
= 20857 20858
+ 638 5
* 20860 1
+ 8004 59
= 20861 20862
all 20863
spec 80 380 2207
spec 20864 168 20865
spec 20859 590 20866
refl 20839
law 20868
subst 20856 20838 20844 20867 20869
subst 20843 20845 20826 20855 20870
s 9229
= 15689 20872
s 1628
= 1 20840
addS 380 17
law 20876
refl 20837
law 20878
subst 20875 20837 20874 20877 20879
= 638 193
+ 636 112
= 1 20882
refl 1628
law 20884
subst 20883 1628 127 2207 20885
refl 636
law 20887
subst 20881 127 1628 20886 20888
subst 18407 20874 20837 20880 20889
refl 15660
law 20891
subst 20873 636 20837 20890 20892
subst 20836 20839 20826 20871 20893
subst 20835 15660 20826 20894 20892
refl 20828
law 20896
subst 20834 20826 15660 20895 20897
+ 20808 20819
s 20899
+ 20810 20822
s 20901
= 20902 193
= 1 20830
* 20829 1
* 16555 1
* 15598 1
+ 20906 20907
= 20905 20908
+ 20779 5
* 20910 1
* 20779 1
+ 20912 59
= 20911 20913
all 20914
spec 80 15054 2207
spec 20915 591 20916
spec 20909 20799 20917
refl 20827
law 20919
subst 20904 20827 20899 20918 20920
refl 20900
law 20922
subst 20903 20899 20827 20921 20923
addS 20808 20819
law 20925
subst 20825 20900 20828 20924 20926
subst 20825 20828 20804 20898 20927
+ 20810 193
= 20817 20929
= 1 20822
= 20822 1
* 168 13577
* 590 20798
* 20933 20934
* 597 20790
* 1 20936
= 20937 20815
* 380 20789
= 1 20939
= 20939 1
* 380 278
* 636 14818
= 20943 646
refl 20942
law 20945
subst 20944 278 590 2207 20946
+ 20461 10327
+ 11039 20948
+ 5 20949
= 1 20943
= 20943 1
+ 5 11039
* 3986 20953
* 18386 18835
= 20955 1
+ 20953 20948
+ 18835 1
+ 17 20168
= 20958 20959
spec 18159 11039 18160
spec 20960 20948 20961
* 51 20953
* 112 20953
+ 20963 20964
* 51 18835
* 127 18835
+ 20966 20967
= 20968 1
+ 20953 20964
+ 18835 20967
= 20971 20958
= 20967 1
+ 10327 20461
+ 1 10374
= 20140 20975
spec 15 10327 2207
spec 20976 20461 20977
* 112 11039
+ 148 20979
* 127 11102
+ 146 20981
= 20982 1
+ 10327 20979
+ 10374 20981
= 20985 20140
= 20981 1
* 5 430
* 17 13306
= 20989 70
refl 20988
law 20991
subst 20990 430 11102 19201 20992
* 10327 17
* 10374 1
* 17 10842
= 20995 20996
spec 10867 112 10868
spec 20997 17 20998
* 148 17
* 146 112
= 21001 9294
refl 21000
law 21003
subst 21002 148 10327 19533 21004
= 1 21001
* 146 1
* 127 70
= 21007 21008
spec 10827 5 10828
spec 21009 17 21010
subst 21006 21000 20979 21011 21004
subst 20987 21000 20994 21005 21012
subst 20987 20994 20988 20999 21013
subst 20987 20988 20461 20993 21014
refl 20984
law 21016
subst 20986 20979 20461 21015 21017
+ 1 20981
= 20982 21019
refl 20980
law 21021
subst 21020 148 10327 19533 21022
subst 20983 20984 20974 21018 21023
* 127 25
+ 146 10842
= 21025 21026
* 446 8
+ 10823 10901
= 21028 21029
all 21030
spec 74 112 2207
spec 21031 5 21032
spec 21027 11039 21033
subst 20973 20980 20974 21024 21034
subst 20973 20974 20948 20978 21035
refl 20970
law 21037
subst 20972 20964 20948 21036 21038
+ 1 20967
= 20968 21040
= 20966 1
* 51 11039
+ 244 21043
+ 9196 19578
= 21045 1
+ 5 21043
+ 17 19578
= 21048 25
spec 56 11039 2207
refl 21047
law 21051
subst 21049 21043 11039 21050 21052
+ 1 19578
= 21045 21054
refl 21044
law 21056
subst 21055 244 5 11197 21057
subst 21046 21047 20953 21053 21058
spec 19598 11039 19599
subst 21042 21044 20953 21059 21060
refl 20965
law 21062
subst 21041 20963 20953 21061 21063
subst 20969 20970 20957 21039 21064
spec 19693 20953 19694
subst 20956 20965 20957 21065 21066
subst 20956 20957 20950 20962 21067
* 3986 278
* 18386 14818
= 21070 19691
= 14818 1
* 3984 5
* 3986 17
= 21074 1
+ 244 69
+ 9196 430
= 21077 1
+ 5 69
+ 17 430
= 21080 25
refl 21079
law 21082
subst 21081 69 11039 12755 21083
= 21077 20486
refl 21076
law 21086
subst 21085 244 5 11197 21087
subst 21078 21079 20953 21084 21088
= 19672 19675
spec 9274 17 9275
spec 21090 5 21091
subst 21075 21076 20953 21089 21092
= 14818 11137
refl 278
law 21095
subst 21094 168 3984 4031 21096
subst 21072 21073 20953 21093 21097
refl 21069
law 21099
subst 21071 278 20953 21098 21100
* 1 14818
= 20943 21102
subst 21103 380 3986 19173 20946
subst 20952 21069 20954 21101 21104
subst 20952 20954 20950 21068 21105
subst 20951 20942 20950 21106 20946
+ 5 10327
* 3984 21108
+ 17 10374
* 3986 21110
= 21111 1
+ 11039 20461
+ 21108 21113
+ 11102 20560
+ 21110 21115
= 21116 1
+ 10327 21113
+ 5 21118
+ 10374 21115
+ 17 21120
= 21121 25
= 21120 1
+ 11039 20974
+ 10374 20560
+ 11102 21125
= 21126 20168
refl 21124
law 21128
subst 21127 20974 20948 20978 21129
+ 10374 20168
+ 11102 20140
= 21131 21132
+ 10329 8
+ 10329 1
+ 5 21135
= 21134 21136
all 21137
spec 34 10327 2207
spec 21138 11039 21139
spec 21133 20461 21140
subst 21123 21124 20949 21130 21141
refl 21119
law 21143
subst 21122 21118 20949 21142 21144
+ 21110 1
+ 17 20140
= 21146 21147
spec 18159 10327 18160
spec 21148 21113 21149
subst 21117 21119 20950 21145 21150
* 51 21108
* 17 21108
+ 21152 21153
* 51 21110
* 112 21110
+ 21155 21156
= 21157 1
+ 21108 21153
+ 21110 21156
= 21160 21146
= 21156 1
+ 69 20596
* 112 10374
+ 430 21164
= 21165 1
+ 11039 20596
+ 11102 21164
= 21168 20168
= 21164 1
* 11039 112
spec 12762 112 12763
* 430 127
= 21173 10943
refl 20606
law 21175
subst 21174 69 11039 12755 21176
= 1 21173
spec 20504 112 20505
subst 21178 20606 20596 21179 21176
subst 21170 20606 21171 21177 21180
subst 21170 21171 20461 21172 21181
refl 21167
law 21183
subst 21169 20596 20461 21182 21184
+ 1 21164
= 21165 21186
refl 21163
law 21188
subst 21187 69 11039 12755 21189
subst 21166 21167 21113 21185 21190
* 112 25
+ 430 335
= 21192 21193
spec 19030 5 19031
spec 21194 10327 21195
subst 21162 21163 21113 21191 21196
refl 21159
law 21198
subst 21161 21153 21113 21197 21199
+ 1 21156
= 21157 21201
= 21155 1
+ 244 20265
* 51 10374
+ 9196 21205
= 21206 1
+ 5 20265
+ 17 21205
= 21209 25
spec 56 10327 2207
refl 21208
law 21212
subst 21210 20265 10327 21211 21213
+ 1 21205
= 21206 21215
refl 21204
law 21217
subst 21216 244 5 11197 21218
subst 21207 21208 21108 21214 21219
spec 19598 10327 19599
subst 21203 21204 21108 21220 21221
refl 21154
law 21223
subst 21202 21152 21108 21222 21224
subst 21158 21159 21114 21200 21225
spec 21090 21108 21091
subst 21112 21154 21114 21226 21227
subst 21112 21114 20950 21151 21228
* 3984 13577
* 3986 20789
= 21231 19672
= 20789 1
* 3986 5
* 18386 17
= 21235 1
+ 244 148
+ 9196 146
= 21238 1
+ 5 148
+ 17 146
= 21241 25
refl 21240
law 21243
subst 21242 148 10327 19533 21244
+ 1 146
= 21238 21246
refl 21237
law 21248
subst 21247 244 5 11197 21249
subst 21239 21240 21108 21245 21250
spec 19693 5 19694
subst 21236 21237 21108 21251 21252
= 20789 11137
refl 13577
law 21255
subst 21254 380 3986 19173 21256
subst 21233 21234 21108 21253 21257
refl 21230
law 21259
subst 21232 13577 21108 21258 21260
* 1 20789
= 20939 21262
refl 20933
law 21264
subst 21263 168 3984 4031 21265
subst 20941 21230 21109 21261 21266
subst 20941 21109 20950 21229 21267
subst 20941 20950 20942 21107 21268
subst 20941 20942 15053 20947 21269
subst 20940 20933 15053 21270 21265
* 16554 1
= 21272 20815
= 1 20936
= 20936 1
* 590 380
* 21276 15053
* 597 636
* 21278 16554
* 1 16554
= 21279 21280
spec 9230 380 9231
refl 21277
law 21283
subst 21281 21276 15053 21282 21284
= 1 21279
* 21278 1
* 597 646
= 21287 21288
spec 11311 380 11312
spec 21289 15053 21290
subst 21286 21277 20934 21291 21284
subst 21275 21277 20763 21285 21292
refl 20934
law 21294
subst 21274 20934 20763 21293 21295
refl 20764
law 21297
subst 21273 20763 20934 21296 21298
subst 20938 15053 20933 21271 21299
* 20789 1
* 15598 21301
* 20939 9228
= 21302 21303
* 15644 59
* 643 11422
= 21305 21306
all 21307
* 9169 59
* 952 70
= 21309 21310
all 21311
all 21312
spec 436 168 2207
spec 21313 590 21314
spec 21308 13577 21315
spec 21304 20798 21316
subst 20932 20935 20764 21300 21317
refl 20819
law 21319
subst 20931 20819 20764 21318 21320
refl 20813
law 21322
subst 20930 20764 20819 21321 21323
subst 20818 20821 20804 20928 21324
+ 20810 1
= 20811 21326
refl 20809
law 21328
subst 21327 20762 20765 2207 21329
subst 20812 20813 20804 21325 21330
+ 20791 1
* 16555 21332
+ 20810 20906
= 21333 21334
* 20779 8
+ 20780 20912
= 21336 21337
all 21338
spec 74 15054 2207
spec 21339 20799 21340
spec 21335 1 21341
subst 20807 20809 20804 21331 21342
mp 20805 20806 21343
intro 21344
mp 20797 20801 21345
intro 21346
mp 20788 2207 21347
intro 21348
gen 21349
mp 20768 20777 21350
intro 21351
dne 21352
mp 20761 2207 21353
intro 21354
gen 21355
mp 20664 20752 21356
intro 21357
dne 21358
mp 20661 2207 21359
intro 21360
gen 21361
mp 233 2207 21362
intro 21363
dne 21364
intro 21365
intro 21366
intro 21367
intro 21368
gen 21369
gen 21370
gen 21371
gen 21372
mp 479 20651 21373
intro 21374
* 13306 69
= 21376 1
* 112 83
* 112 69
* 127 21379
= 21380 1
* 112 11091
* 146 148
= 1 21383
spec 21009 70 21010
refl 432
law 21386
subst 21384 432 21382 21385 21387
= 21380 10842
= 21379 1
* 17 148
= 1 21391
= 21391 1
= 21391 70
refl 11091
law 21395
subst 21394 70 11137 20217 21396
subst 21393 20594 20457 20615 21397
subst 21392 11091 20457 21398 21396
* 17 64
= 20979 1
* 1 69
= 20988 59
refl 21402
law 21404
subst 21403 69 11039 12755 21405
* 11137 5
spec 20211 5 20212
* 70 5
= 21000 11137
refl 21409
law 21411
subst 21410 70 11137 20217 21412
= 1 21000
spec 10866 5 20222
subst 21414 21409 21400 21415 21412
subst 21401 21409 21407 21413 21416
subst 21401 21407 21402 21408 21417
subst 21401 21402 20457 21406 21418
= 21379 335
refl 83
law 21421
subst 21420 59 64 11140 21422
subst 21390 21400 20457 21419 21423
subst 21390 20457 11091 21399 21424
refl 21378
law 21426
subst 21389 83 11091 21425 21427
subst 21381 21382 432 21388 21428
spec 19509 59 19510
subst 21377 21378 432 21429 21430
gen 21431
gen 21432
gen 21433
gen 21434
mp 437 21375 21435
intro 21436
spec 419 1 2207
mp 326 21438 2207
* 17 20106
s 21440
= 979 21441
imp 21442 89
all 21443
imp 21444 89
s 59
* 6 21446
= 21447 423
spec 21443 21446 2207
s 64
* 193 21450
* 1 1
* 1 21452
s 21453
= 21451 21454
subst 7161 5 193 2207 7417
* 6 5
s 21457
* 15286 21458
= 21459 1
+ 21452 21453
+ 21452 21461
+ 21452 21462
+ 1 21463
+ 1 21464
+ 1 21465
+ 51 21466
+ 51 21467
* 193 193
* 193 21469
s 21470
* 6 6
* 6 21472
s 21473
= 1 21474
= 21474 1
+ 21467 51
+ 421 422
+ 421 21478
+ 421 21479
+ 5 21480
+ 5 21481
+ 5 21482
+ 51 21483
+ 21484 51
= 21485 1
+ 21466 51
+ 51 21487
+ 21483 51
+ 51 21489
= 21490 313
= 21489 1
+ 51 21465
+ 1 21493
spec 19628 21465 19630
+ 21465 51
+ 1 21496
+ 21482 51
+ 5 21498
= 21499 8
= 21498 1
+ 51 21464
+ 1 21502
spec 19628 21464 19630
+ 21464 51
+ 1 21505
+ 21481 51
+ 5 21507
= 21508 8
= 21507 1
+ 51 21463
+ 1 21511
spec 19628 21463 19630
+ 21463 51
+ 1 21514
+ 21480 51
+ 5 21516
= 21517 8
= 21516 1
+ 51 21462
+ 21452 21520
+ 421 313
+ 421 1
+ 51 21523
= 21522 21524
+ 20106 8
+ 20106 1
+ 5 21527
= 21526 21528
all 21529
spec 34 21452 2207
spec 21530 51 21531
spec 21525 21462 21532
+ 21462 51
+ 21452 21534
+ 21479 51
+ 421 21536
= 21537 21523
= 21536 1
+ 51 21461
+ 21452 21540
spec 21525 21461 21532
+ 21461 51
+ 21452 21543
+ 21478 51
+ 421 21545
= 21546 21523
= 21545 1
+ 51 21453
+ 21452 21549
spec 21525 21453 21532
+ 21453 51
+ 21452 21552
+ 422 51
+ 421 21554
= 21555 21523
+ 422 1
+ 1 422
= 21557 21558
spec 15 21453 2207
spec 21559 51 21560
refl 21553
law 21562
subst 21556 21552 21549 21561 21563
+ 21478 1
+ 421 21557
= 21565 21566
+ 20106 5
+ 21568 1
= 21569 21526
all 21570
spec 23 21452 2207
spec 21571 21453 21572
spec 21567 51 21573
subst 21548 21553 21550 21564 21574
subst 21548 21550 21540 21551 21575
refl 21544
law 21577
subst 21547 21543 21540 21576 21578
+ 21479 1
+ 421 21565
= 21580 21581
spec 21571 21461 21572
spec 21582 51 21583
subst 21539 21544 21541 21579 21584
subst 21539 21541 21520 21542 21585
refl 21535
law 21587
subst 21538 21534 21520 21586 21588
+ 21480 1
+ 421 21580
= 21590 21591
spec 21571 21462 21572
spec 21592 51 21593
subst 21519 21535 21521 21589 21594
subst 21519 21521 21511 21533 21595
refl 21515
law 21597
subst 21518 21514 21511 21596 21598
+ 21481 1
+ 5 21590
= 21600 21601
spec 22 21463 18200
spec 21602 51 21603
subst 21510 21515 21512 21599 21604
subst 21510 21512 21502 21513 21605
refl 21506
law 21607
subst 21509 21505 21502 21606 21608
+ 21482 1
+ 5 21600
= 21610 21611
spec 22 21464 18200
spec 21612 51 21613
subst 21501 21506 21503 21609 21614
subst 21501 21503 21493 21504 21615
refl 21497
law 21617
subst 21500 21496 21493 21616 21618
+ 21483 1
+ 5 21610
= 21620 21621
spec 22 21465 18200
spec 21622 51 21623
subst 21492 21497 21494 21619 21624
subst 21492 21494 21467 21495 21625
refl 21488
law 21627
subst 21491 21487 21467 21626 21628
+ 21484 1
+ 51 21620
= 21630 21631
spec 8854 21466 8855
spec 21632 51 21633
subst 21486 21488 21468 21629 21634
s 21467
= 1 21485
+ 21467 0
s 21638
+ 21484 0
s 21640
= 21641 193
add0 21467
law 21643
refl 21639
law 21645
subst 21642 21638 21467 21644 21646
addS 21467 0
law 21648
subst 21486 21639 21636 21647 21649
refl 21477
law 21651
subst 21637 21477 21636 21650 21652
= 21474 193
= 21473 1
+ 1 21452
+ 1 21656
+ 51 21657
* 313 21658
+ 5 421
+ 5 21660
+ 51 21661
* 8850 21662
= 21663 1
+ 1 21462
+ 21658 21665
+ 5 21479
+ 21662 21667
= 21668 1
+ 21657 21665
+ 51 21670
+ 21661 21667
+ 51 21672
= 21673 313
= 21672 1
+ 21656 21665
+ 1 21676
+ 21660 21667
+ 5 21678
= 21679 8
= 21678 1
+ 21452 21665
+ 1 21682
+ 421 21667
+ 5 21684
= 21685 8
+ 421 8
+ 5 21523
= 21687 21688
spec 21530 1 21531
spec 21689 21462 21690
refl 21683
law 21692
subst 21686 21682 21464 21691 21693
+ 21660 1
= 21695 21688
spec 22 21452 18200
spec 21696 21665 21697
subst 21681 21683 21465 21694 21698
refl 21677
law 21700
subst 21680 21676 21465 21699 21701
+ 21661 1
+ 5 21695
= 21703 21704
spec 22 21656 18200
spec 21705 21665 21706
subst 21675 21677 21466 21702 21707
refl 21671
law 21709
subst 21674 21670 21466 21708 21710
+ 21662 1
+ 51 21703
= 21712 21713
spec 8854 21657 8855
spec 21714 21665 21715
subst 21669 21671 21467 21711 21716
* 51 21658
* 1 21658
+ 21718 21719
* 51 21662
* 5 21662
+ 21721 21722
= 21723 1
+ 21658 21719
+ 21662 21722
= 21726 21712
= 21722 1
* 1 21657
+ 52 21729
* 5 21661
+ 7867 21731
= 21732 1
+ 1 21729
+ 5 21731
= 21735 8
= 21731 1
* 1 21656
+ 21452 21738
* 5 21660
+ 421 21740
= 21741 21523
* 5 8
+ 421 59
= 21743 21744
spec 73 1 18299
spec 21745 21452 21746
refl 21739
law 21748
subst 21742 21738 21461 21747 21749
spec 21745 21656 21746
subst 21737 21739 21462 21750 21751
refl 21734
law 21753
subst 21736 21729 21462 21752 21754
+ 1 21731
= 21732 21756
refl 21730
law 21758
subst 21757 52 1 7870 21759
subst 21733 21734 21665 21755 21760
spec 18313 21657 18314
subst 21728 21730 21665 21761 21762
refl 21725
law 21764
subst 21727 21719 21665 21763 21765
+ 1 21722
= 21723 21767
= 21721 1
* 51 21657
+ 20262 21770
* 51 21661
+ 20262 21772
= 21773 1
+ 51 21770
+ 51 21772
= 21776 313
= 21772 1
* 51 21656
+ 55 21779
* 51 21660
+ 244 21781
= 21782 1
+ 1 21779
+ 5 21781
= 21785 8
= 21781 1
* 51 21452
+ 55 21788
* 51 421
+ 244 21790
= 21791 1
+ 1 21788
+ 5 21790
= 21794 8
spec 56 21452 2207
refl 21793
law 21797
subst 21795 21788 21452 21796 21798
+ 1 21790
= 21791 21800
refl 21789
law 21802
subst 21801 55 1 11591 21803
subst 21792 21793 21656 21799 21804
spec 11020 1 11021
spec 11019 21452 21806
subst 21787 21789 21656 21805 21807
refl 21784
law 21809
subst 21786 21779 21656 21808 21810
+ 1 21781
= 21782 21812
refl 21780
law 21814
subst 21813 55 1 11591 21815
subst 21783 21784 21657 21811 21816
spec 11019 21656 21806
subst 21778 21780 21657 21817 21818
refl 21775
law 21820
subst 21777 21770 21657 21819 21821
+ 1 21772
= 21773 21823
refl 21771
law 21825
subst 21824 20262 51 20277 21826
subst 21774 21775 21658 21822 21827
spec 20284 21657 20285
subst 21769 21771 21658 21828 21829
refl 21720
law 21831
subst 21768 21718 21658 21830 21832
subst 21724 21725 21666 21766 21833
spec 9274 1 9275
spec 9273 21658 21835
subst 21664 21720 21666 21834 21836
subst 21664 21666 21467 21717 21837
* 313 21469
* 8850 21472
= 21840 9271
= 21472 1
* 313 313
* 8850 8850
= 21844 1
+ 313 21656
spec 8853 21656 20718
* 1 313
+ 20282 21848
* 51 8850
* 5 8850
+ 21850 21851
= 21852 1
+ 313 21848
+ 8850 21851
= 21855 8851
= 21851 1
+ 52 21452
+ 7867 421
+ 1 421
= 21859 21860
refl 21858
law 21862
subst 21861 52 1 7870 21863
spec 18313 1 18314
subst 21857 21858 21656 21864 21865
refl 21854
law 21867
subst 21856 21848 21656 21866 21868
+ 1 21851
= 21852 21870
= 21850 1
+ 20262 244
= 21873 1
+ 51 55
+ 51 244
= 21876 313
refl 21875
law 21878
subst 21877 55 1 11591 21879
+ 1 244
= 21873 21881
refl 20283
law 21883
subst 21882 20262 51 20277 21884
subst 21874 21875 313 21880 21885
spec 20284 1 20285
subst 21872 20283 313 21886 21887
refl 21849
law 21889
subst 21871 20282 313 21888 21890
subst 21853 21854 21846 21869 21891
spec 9273 313 21835
subst 21845 21849 21846 21892 21893
subst 21845 21846 21658 21847 21894
* 313 193
* 8850 6
= 21897 9271
refl 21896
law 21899
subst 21898 193 313 20741 21900
* 1 6
= 21472 21902
refl 21469
law 21904
subst 21903 193 313 20741 21905
subst 21842 21896 21843 21901 21906
subst 21842 21843 21658 21895 21907
refl 21839
law 21909
subst 21841 21469 21658 21908 21910
* 1 21472
= 21473 21912
refl 21470
law 21914
subst 21913 193 313 20741 21915
subst 21655 21839 21659 21911 21916
subst 21655 21659 21467 21838 21917
refl 21471
law 21919
subst 21654 21470 21467 21918 21920
subst 21476 21636 21477 21653 21921
subst 21476 21477 21468 21635 21922
subst 21475 21471 21468 21923 21920
+ 51 313
+ 51 21656
* 21925 21926
+ 51 8850
+ 51 21660
* 21928 21929
= 21930 1
+ 1 21665
+ 51 21932
+ 21926 21933
+ 5 21667
+ 51 21935
+ 21929 21936
= 21937 1
+ 21656 21933
+ 51 21939
+ 21660 21936
+ 51 21941
= 21942 313
= 21941 1
+ 21452 21933
+ 1 21945
+ 421 21936
+ 5 21947
= 21948 8
= 21947 1
+ 21452 21932
+ 51 21951
+ 421 21935
+ 51 21953
= 21954 313
= 21953 1
spec 21689 21665 21690
subst 21956 21683 21465 21694 21957
refl 21952
law 21959
subst 21955 21951 21465 21958 21960
spec 21525 21932 21532
subst 21950 21952 21493 21961 21962
refl 21946
law 21964
subst 21949 21945 21493 21963 21965
spec 21696 21933 21697
subst 21944 21946 21494 21966 21967
subst 21944 21494 21467 21495 21968
refl 21940
law 21970
subst 21943 21939 21467 21969 21971
+ 21929 1
+ 51 21695
= 21973 21974
spec 8854 21656 8855
spec 21975 21933 21976
subst 21938 21940 21468 21972 21977
* 51 21926
* 313 21926
+ 21979 21980
* 51 21929
* 8850 21929
+ 21982 21983
= 21984 1
+ 21926 21980
+ 21929 21983
= 21987 21973
= 21983 1
+ 1 21461
+ 21926 21990
+ 5 21478
+ 21929 21992
= 21993 1
+ 21656 21990
+ 51 21995
+ 21660 21992
+ 51 21997
= 21998 313
= 21997 1
+ 21452 21990
+ 1 22001
+ 421 21992
+ 5 22003
= 22004 8
spec 21689 21461 21690
refl 22002
law 22007
subst 22005 22001 21665 22006 22008
spec 21696 21990 21697
subst 22000 22002 21932 22009 22010
refl 21996
law 22012
subst 21999 21995 21932 22011 22013
spec 21975 21990 21976
subst 21994 21996 21933 22014 22015
* 1 21926
+ 21979 22017
* 5 21929
+ 21982 22019
= 22020 1
+ 21926 22017
+ 21929 22019
= 22023 21973
= 22019 1
+ 52 21738
+ 7867 21740
= 22027 1
+ 1 21738
+ 5 21740
= 22030 8
refl 22029
law 22032
subst 22031 21738 21461 21747 22033
+ 1 21740
= 22027 22035
refl 22026
law 22037
subst 22036 52 1 7870 22038
subst 22028 22029 21990 22034 22039
spec 18313 21656 18314
subst 22025 22026 21990 22040 22041
refl 22022
law 22043
subst 22024 22017 21990 22042 22044
+ 1 22019
= 22020 22046
= 21982 1
+ 20262 21779
+ 20262 21781
= 22050 1
+ 51 21779
+ 51 21781
= 22053 313
refl 22052
law 22055
subst 22054 21779 21656 21808 22056
= 22050 21812
refl 22049
law 22059
subst 22058 20262 51 20277 22060
subst 22051 22052 21926 22057 22061
spec 20284 21656 20285
subst 22048 22049 21926 22062 22063
refl 22018
law 22065
subst 22047 21979 21926 22064 22066
subst 22021 22022 21991 22045 22067
spec 9273 21926 21835
subst 21989 22018 21991 22068 22069
subst 21989 21991 21933 22016 22070
refl 21986
law 22072
subst 21988 21980 21933 22071 22073
+ 1 21983
= 21984 22075
refl 21981
law 22077
subst 22076 21979 21926 22064 22078
subst 21985 21986 21934 22074 22079
* 21928 1
+ 55 9271
= 22081 22082
spec 9274 313 9275
spec 22083 21926 22084
subst 21931 21981 21934 22080 22085
subst 21931 21934 21468 21978 22086
* 193 1
s 22088
* 21925 22089
* 21928 21458
= 22091 22081
= 21458 1
+ 21656 51
+ 21660 51
= 22095 1
+ 51 21452
+ 1 22097
spec 19628 21452 19630
+ 21452 51
+ 1 22100
+ 421 51
+ 5 22102
= 22103 8
= 21523 21860
spec 15 21452 2207
spec 22105 51 22106
refl 22101
law 22108
subst 22104 22100 22097 22107 22109
spec 21696 51 21697
subst 22096 22101 22098 22110 22111
subst 22096 22098 21926 22099 22112
s 21656
= 1 22095
+ 21656 0
s 22116
+ 21660 0
s 22118
= 22119 193
add0 21656
law 22121
refl 22117
law 22123
subst 22120 22116 21656 22122 22124
addS 21656 0
law 22126
subst 22096 22117 22114 22125 22127
refl 22094
law 22129
subst 22115 22094 22114 22128 22130
= 21458 193
= 21457 1
* 313 1
* 8850 5
= 22135 1
+ 55 21452
+ 244 421
= 22138 21860
refl 22137
law 22140
subst 22139 55 1 11591 22141
spec 9273 1 21835
subst 22136 22137 21656 22142 22143
= 21457 64
refl 22088
law 22146
subst 22145 193 313 20741 22147
subst 22133 22134 21656 22144 22148
refl 22089
law 22150
subst 22132 22088 21656 22149 22151
subst 22093 22114 22094 22131 22152
subst 22093 22094 21926 22113 22153
refl 22090
law 22155
subst 22092 22089 21926 22154 22156
* 1 21458
= 21459 22158
s 193
= 15286 1
+ 313 51
+ 8850 51
= 22163 1
+ 51 20722
+ 51 20696
= 22166 313
refl 22165
law 22168
subst 22167 20722 313 20724 22169
spec 8853 51 20718
subst 22164 22165 21925 22170 22171
s 313
= 1 22163
+ 313 0
s 22175
+ 8850 0
s 22177
= 22178 193
add0 313
law 22180
refl 22176
law 22182
subst 22179 22175 313 22181 22183
addS 313 0
law 22185
subst 22164 22176 22173 22184 22186
refl 22162
law 22188
subst 22174 22162 22173 22187 22189
= 15286 193
refl 22160
law 22192
subst 22191 193 313 20741 22193
subst 22161 22173 22162 22190 22194
subst 22161 22162 21925 22172 22195
* 22160 22089
refl 22197
law 22198
subst 22159 22160 21925 22196 22199
subst 21460 22090 21927 22157 22200
subst 21460 21927 21468 22087 22201
subst 21460 21468 21471 21924 22202
subst 21455 193 5 21456 22203
mp 21448 21449 22204
intro 22205
mp 21445 2207 22206
intro 22207
gen 22208
mp 196 21439 22209
intro 22210
dne 22211
intro 22212
gen 22213
mp 429 21437 22214
intro 22215
spec 12671 1 12672
mp 326 22217 2207
mp 6129 22218 6171
intro 22219
mp 192 6183 22220
intro 22221
gen 22222
mp 420 22216 22223
intro 22224
imp 407 89
all 22226
= 16937 17
imp 22228 89
all 22229
imp 22230 89
imp 22231 89
imp 691 22232
imp 22233 89
imp 22234 89
all 22235
imp 22236 89
* 193 5
spec 397 22238 2207
spec 22237 17 22239
imp 699 89
all 22241
imp 22242 89
spec 22241 1 2207
imp 16944 699
* 459 1
+ 22246 5
= 22247 590
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
imp 14783 22252
imp 22253 89
imp 22254 14792
all 22255
= 400 597
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
imp 268 22261
imp 22262 89
= 597 270
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
imp 268 22268
imp 22269 89
imp 22263 22270
all 22271
all 22272
spec 411 112 2207
spec 22273 17 22274
spec 22256 5 22275
spec 22245 1 22276
mp 407 22277 2207
mp 277 22244 22278
intro 22279
mp 22243 2207 22280
intro 22281
gen 22282
mp 22227 22240 22283
intro 22284
dne 22285
gen 22286
gen 22287
gen 22288
mp 418 22225 22289
intro 22290
mp 406 2207 17083
intro 22292
dne 22293
mp 268 2207 22294
mp 404 2207 2207
intro 22296
intro 22297
mp 406 2207 22298
intro 22299
dne 22300
spec 542 1 2207
= 1 17096
subst 22303 400 127 2207 17104
subst 13540 400 270 17105 22304
mp 271 22302 22305
intro 22306
mp 544 2207 22307
intro 22308
gen 22309
mp 403 22301 22310
intro 22311
dne 22312
mp 274 22295 22313
intro 22314
intro 22315
gen 22316
gen 22317
gen 22318
gen 22319
mp 412 22291 22320
intro 22321
= 386 168
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
imp 384 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 396 22332
all 22333
= 7 168
imp 22335 89
all 22336
imp 22337 89
+ 979 5
= 22339 0
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
imp 22338 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
ind 396
+ 58 0
= 22351 0
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
imp 317 22356
imp 22357 89
spec 22347 0 2207
mp 317 2207 20666
* 193 0
+ 22361 0
= 22362 0
spec 22353 0 2207
* 6 0
+ 22365 0
= 22366 1
mul0 193
law 22368
add0 22361
law 22370
subst 22367 22361 0 22369 22371
mp 22363 22364 22372
intro 22373
mp 22355 22360 22374
intro 22375
mp 22358 22359 22376
intro 22377
mp 22349 22350 22378
+ 646 5
= 22380 380
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
imp 7431 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
mp 390 2207 2207
intro 22391
intro 22392
mp 392 2207 22393
intro 22394
dne 22395
+ 8004 5
= 22397 636
imp 22398 89
all 22399
imp 22400 89
imp 22401 89
imp 19869 22402
imp 22403 89
imp 22404 89
all 22405
imp 22406 89
= 6 380
imp 22408 89
= 6647 636
imp 22410 89
all 22411
imp 22412 89
+ 646 168
= 22414 380
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
imp 22413 22419
imp 22420 89
spec 22405 6 2207
imp 20695 89
imp 22423 6707
imp 12637 22424
spec 210 6 2207
spec 22425 380 22426
mp 16294 22427 2207
mp 22409 22428 2207
mp 22413 2207 22429
+ 385 6
= 22431 168
spec 22416 1 2207
+ 643 168
= 22434 1
s 386
s 17126
= 22437 193
refl 22436
law 22439
subst 22438 386 17 2207 22440
addS 385 5
law 22442
subst 22435 22436 168 22441 22443
mp 22432 22433 22444
intro 22445
mp 22418 22430 22446
intro 22447
mp 22421 22422 22448
intro 22449
mp 22407 2207 22450
intro 22451
+ 646 0
= 22453 380
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 14039 22458
imp 22459 89
spec 22405 0 2207
spec 317 112 2207
mp 14039 2207 22462
* 380 193
+ 22464 0
= 22465 168
spec 22455 193 2207
+ 17529 0
= 22468 1
+ 385 380
= 17374 1
+ 64 1
+ 64 168
= 22472 22473
= 1 636
= 1 168
refl 6
law 22477
subst 22476 6 380 2207 22478
refl 380
law 22480
subst 22475 380 6 22479 22481
+ 58 6
refl 22483
law 22484
subst 22474 6 380 22482 22485
subst 22471 22431 168 22444 22486
mulS 380 1
law 22488
add0 22464
law 22490
subst 22469 22464 22470 22489 22491
subst 22469 22470 168 22487 22492
mp 22466 22467 22493
intro 22494
mp 22457 22463 22495
intro 22496
mp 22460 22461 22497
intro 22498
mp 22407 2207 22499
intro 22500
mp 22409 22452 22501
intro 22502
dne 22503
mp 22407 2207 22504
intro 22505
gen 22506
mp 389 22396 22507
intro 22508
dne 22509
intro 22510
mp 392 2207 17265
intro 22512
dne 22513
mp 384 22511 22514
mp 22390 2207 22515
intro 22516
gen 22517
mp 395 2207 22518
intro 22519
dne 22520
intro 22521
gen 22522
mp 22334 22379 22523
gen 22524
mp 398 22322 22525
intro 22526
imp 6712 365
imp 326 22528
all 22529
imp 22530 369
imp 22531 89
imp 22532 89
imp 326 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
imp 377 22538
all 22539
imp 6102 365
imp 326 22541
all 22542
imp 22543 200
imp 22544 89
imp 22545 89
imp 326 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
ind 377
= 59 168
imp 22553 89
all 22554
imp 22555 89
imp 6102 22556
imp 326 22557
all 22558
imp 102 89
imp 22559 22560
imp 22561 89
imp 22562 89
imp 317 22563
imp 22564 89
spec 22549 193 2207
= 313 0
imp 22567 89
all 22568
imp 22569 89
spec 181 0 2207
imp 108 326
imp 322 22572
all 22573
spec 125 51 2207
spec 22574 1 22575
spec 22573 0 22576
mp 326 22577 2207
mp 6102 22578 2207
mp 22570 22571 22579
intro 22580
dne 22581
intro 22582
intro 22583
gen 22584
mp 22559 2207 22585
mp 102 22586 16919
intro 22587
mp 22562 22360 22588
intro 22589
mp 22565 22566 22590
intro 22591
mp 22551 22552 22592
= 8 636
imp 22594 89
all 22595
imp 22596 89
imp 22597 365
imp 326 22598
all 22599
imp 710 89
imp 22600 22601
imp 22602 89
imp 22603 89
imp 326 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
* 5 168
= 313 22610
imp 22611 89
all 22612
imp 22613 89
* 17 380
= 59 22615
imp 22616 89
all 22617
imp 22618 89
imp 6712 22619
imp 326 22620
all 22621
= 113 22610
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
imp 22622 22627
imp 22628 89
imp 22629 89
imp 22614 22630
imp 22631 89
spec 22607 21902 2207
= 313 168
imp 22634 89
all 22635
imp 22636 89
spec 333 1 2207
spec 332 6 22638
mp 326 22639 2207
spec 317 5 2207
mp 22637 22640 22641
mp 22614 2207 22642
imp 22476 89
= 70 112
imp 22645 89
all 22646
imp 22647 89
= 70 148
imp 22649 89
all 22650
imp 22651 89
imp 22648 22652
spec 346 1 2207
spec 345 5 22654
spec 22653 168 22655
imp 445 494
imp 326 22657
spec 22658 1 2207
mp 326 22659 2207
spec 348 17 19988
spec 209 168 19986
mp 6712 22662 2207
mp 22644 22663 2207
mp 384 22661 22664
mp 361 22660 22665
mp 365 22656 22666
mp 22619 2207 22667
intro 22668
= 64 22610
spec 22617 5 2207
= 11137 22615
subst 4994 1 168 2207 5265
* 1 380
= 385 22674
spec 66 168 2207
spec 22675 5 22676
subst 22672 168 1 22673 22677
mp 22670 22671 22678
intro 22679
mp 22619 2207 22680
intro 22681
mp 22644 22669 22682
intro 22683
dne 22684
intro 22685
intro 22686
gen 22687
mp 22622 2207 22688
= 8 22610
imp 22690 89
all 22691
imp 22692 89
spec 16088 1 16089
spec 17751 21902 22694
mp 121 22695 2207
spec 356 1 2207
spec 355 6 22697
mp 22637 22698 22641
mp 22693 22696 22699
mp 22626 22689 22700
intro 22701
mp 22629 22643 22702
intro 22703
mp 22632 22633 22704
intro 22705
intro 22706
mp 121 2207 2207
intro 22708
intro 22709
mp 370 2207 22710
intro 22711
dne 22712
mp 121 22707 22713
intro 22714
mp 368 2207 2207
intro 22716
intro 22717
mp 370 2207 22718
intro 22719
dne 22720
mp 368 22715 22721
intro 22722
mp 371 2207 2207
intro 22724
intro 22725
mp 373 2207 22726
intro 22727
dne 22728
mp 371 22723 22729
intro 22730
mp 373 2207 16255
intro 22732
dne 22733
mp 326 22731 22734
intro 22735
mp 374 22736 2207
mp 22609 2207 22737
intro 22738
gen 22739
mp 376 2207 22740
intro 22741
dne 22742
intro 22743
gen 22744
mp 22540 22593 22745
gen 22746
mp 379 22527 22747
intro 22748
+ 18253 1
= 22750 69
imp 22751 89
all 22752
imp 22753 89
= 25 18253
imp 22755 89
all 22756
imp 22757 89
= 113 19016
imp 22759 89
all 22760
imp 22761 89
+ 19016 1
= 22763 5
imp 22764 89
all 22765
imp 22766 89
imp 22767 121
imp 22762 22768
spec 17752 7867 17753
spec 22769 59 22770
= 5 7867
spec 3013 7867 3014
= 1 18253
refl 7867
law 22775
subst 22774 7867 5 18271 22776
mp 22772 22773 22777
mp 22758 22771 22778
= 22763 148
imp 22780 89
all 22781
imp 22782 89
imp 326 22783
imp 7170 22784
= 147 19027
imp 22786 89
all 22787
imp 22788 89
imp 108 22789
imp 7226 22790
all 22791
= 2203 112
imp 22793 89
all 22794
imp 22795 89
+ 9216 1
= 22797 148
imp 22798 89
all 22799
imp 22800 89
imp 108 22801
imp 22796 22802
all 22803
all 22804
spec 157 5 2207
spec 22805 5 22806
spec 22792 51 22807
spec 22785 1 22808
mp 7578 22809 16288
mp 326 22810 2207
mp 22754 22779 22811
intro 22812
gen 22813
gen 22814
mp 357 22749 22815
intro 22816
+ 4008 1
= 22818 20696
imp 22819 89
all 22820
imp 22821 89
= 3950 18
imp 22823 89
all 22824
imp 22825 89
imp 22826 3372
all 22827
spec 166 5 2207
spec 22828 1 22829
spec 164 51 22830
= 169 20696
imp 22832 89
all 22833
imp 22834 89
= 22818 168
imp 22836 89
all 22837
imp 22838 89
+ 4013 1
= 22840 380
imp 22841 89
all 22842
imp 22843 89
= 22840 5
imp 22845 89
all 22846
imp 22847 89
imp 12637 22848
imp 22844 22849
+ 18408 1
= 22851 17
imp 22852 89
all 22853
imp 22854 89
= 22851 5
imp 22856 89
all 22857
imp 22858 89
imp 108 22859
imp 22855 22860
all 22861
spec 125 20696 2207
spec 22862 6 22863
spec 22850 20722 22864
= 20696 6
imp 20699 22848
spec 110 20696 2207
spec 22867 6 22868
subst 22476 6 8850 20711 22478
subst 20699 8850 6 22870 20697
mp 22866 22869 22871
mp 22839 22865 22872
= 7 20696
imp 22874 89
all 22875
imp 22876 89
= 740 168
imp 22878 89
all 22879
imp 22880 89
imp 186 12637
imp 22881 22882
spec 12642 193 12643
spec 22883 20722 22884
mp 173 22885 2207
= 193 20722
imp 20721 186
spec 110 193 2207
spec 22888 20722 22889
subst 20725 20722 313 20724 20739
subst 20721 313 20722 22891 20741
mp 22887 22890 22892
mp 22877 22886 22893
mp 22835 22873 22894
mp 22822 22831 22895
intro 22896
gen 22897
gen 22898
mp 350 22817 22899
intro 22900
= 10842 430
imp 22902 89
all 22903
imp 22904 89
* 112 64
= 22906 69
spec 22903 64 2207
* 127 11039
= 22909 1
* 335 5
* 19027 17
= 22912 11137
refl 22911
law 22914
subst 22913 335 17 2207 22915
= 1 22912
spec 10827 1 10828
spec 19062 5 22918
subst 22917 22911 22906 22919 22915
subst 22910 22911 69 22916 22920
mp 22907 22908 22921
intro 22922
mp 22905 2207 22923
intro 22924
gen 22925
mp 338 2207 22926
intro 22927
dne 22928
intro 22929
gen 22930
gen 22931
gen 22932
mp 347 22901 22933
intro 22934
+ 20262 1
= 22936 69
imp 22937 89
all 22938
imp 22939 89
= 313 20262
imp 22941 89
all 22942
imp 22943 89
= 22936 5
imp 22945 89
all 22946
imp 22947 89
imp 22948 326
imp 22944 22949
spec 22574 20262 22575
spec 22950 59 22951
= 51 20262
= 51 1
imp 22954 326
spec 110 51 2207
spec 22955 20262 22956
= 1 20262
refl 20262
law 22959
subst 22958 20262 51 20277 22960
mp 22953 22957 22961
mp 22944 22952 22962
= 22936 148
imp 22964 89
all 22965
imp 22966 89
imp 326 22967
imp 571 22968
= 17801 19027
imp 22970 89
all 22971
imp 22972 89
imp 108 22973
imp 441 22974
all 22975
spec 17816 5 17817
spec 22976 51 22977
spec 22969 1 22978
mp 322 22979 2207
mp 326 22980 2207
mp 22940 22963 22981
intro 22982
intro 22983
gen 22984
gen 22985
mp 334 22935 22986
intro 22987
imp 97 317
spec 175 0 2207
spec 22989 1 22990
mp 97 22991 6135
gen 22992
mp 318 22988 22993
intro 22994
= 51 251
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 249 23000
imp 23001 89
= 51 270
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
imp 268 23007
imp 23008 89
= 51 289
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
imp 287 23014
imp 23015 89
imp 23009 23016
imp 262 23017
all 23018
all 23019
imp 23002 89
imp 23020 23021
imp 23022 89
imp 23023 89
imp 23002 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
spec 310 51 2207
s 20262
= 243 23031
imp 23032 89
all 23033
imp 23034 89
* 1 23031
+ 23036 51
= 51 23037
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
imp 23035 23042
imp 23043 89
* 168 51
s 23045
= 7 23046
imp 23047 89
all 23048
imp 23049 89
* 1 23046
+ 23051 5
= 51 23052
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
imp 23050 23057
imp 23058 89
* 281 51
s 23060
= 280 23061
imp 23062 89
all 23063
imp 23064 89
* 1 23061
+ 23066 278
= 51 23067
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 23065 23072
imp 23073 89
imp 23059 23074
imp 262 23075
all 23076
all 23077
imp 23044 89
imp 23078 23079
imp 23080 89
imp 23081 89
imp 23044 23082
imp 23083 89
spec 23027 51 2207
+ 242 0
= 23086 23031
spec 23033 0 2207
= 23086 1
+ 51 51
= 1 23031
= 23031 1
= 1 23090
= 23090 1
+ 51 0
s 23095
= 23096 193
refl 23096
law 23098
subst 23097 23095 51 7439 23099
addS 51 0
law 23101
subst 23094 23096 242 23100 23102
refl 23090
law 23104
subst 23093 23090 242 23103 23105
= 23031 193
refl 23031
law 23108
subst 23107 20262 51 20277 23109
subst 23092 242 23090 23106 23110
subst 23091 23031 23090 23111 23109
+ 23090 0
add0 23090
law 23114
= 23086 20727
refl 23086
law 23117
subst 23116 242 23090 23106 23118
subst 23089 23113 23090 23115 23119
subst 23089 23090 23031 23112 23120
mp 23087 23088 23121
intro 23122
mp 23035 2207 23123
* 0 23031
+ 23125 51
= 51 23126
spec 23039 0 2207
= 1 23126
= 23126 1
+ 0 51
spec 3 51 2207
= 23126 20722
= 23125 1
* 0 23090
spec 49 23090 2207
= 23125 48
refl 23125
law 23138
subst 23137 23031 23090 23111 23139
subst 23134 23135 0 23136 23140
refl 23126
law 23142
subst 23133 23125 0 23141 23143
subst 23130 23131 51 23132 23144
subst 23129 23126 51 23145 23143
mp 23127 23128 23146
intro 23147
mp 23041 23124 23148
intro 23149
mp 23044 2207 23150
mp 23078 2207 16337
mp 23044 23152 23150
intro 23153
mp 23081 23151 23154
intro 23155
mp 23084 23085 23156
intro 23157
mp 23029 23030 23158
intro 23159
mp 312 22995 23160
intro 23161
mp 186 2207 17605
intro 23163
dne 23164
intro 23165
gen 23166
gen 23167
mp 241 23162 23168
intro 23169
imp 4994 89
spec 209 5 19986
imp 369 361
spec 206 5 2207
spec 23173 1 23174
mp 200 23175 2207
mp 204 23172 23176
subst 4994 1 5 2207 5265
mp 104 3015 23178
mp 108 2207 23179
intro 23180
mp 23171 23177 23181
intro 23182
gen 23183
gen 23184
mp 237 23170 23185
intro 23186
imp 117 89
= 221 220
* 112 193
= 220 23190
imp 23191 6753
imp 1311 23192
= 23190 221
= 112 5
imp 23194 23195
imp 3372 23196
all 23197
spec 226 5 2207
spec 23198 17 23199
spec 23193 1 23200
imp 22601 445
spec 206 17 2207
spec 23202 5 23203
mp 23188 23204 2207
mp 457 23201 23205
* 112 6
= 1 23207
refl 220
law 23209
subst 23208 220 221 2207 23210
mp 23189 23206 23211
subst 7161 5 17 23212 7417
mp 37 2207 23213
intro 23214
= 23190 220
imp 23216 6751
imp 132 23217
* 127 193
= 23219 221
= 127 5
imp 23220 23221
imp 3376 23222
all 23223
spec 226 17 2207
spec 23224 5 23225
spec 23218 1 23226
mp 117 23227 2207
mp 222 23228 2207
mp 37 2207 23229
intro 23230
mp 23188 23215 23231
intro 23232
dne 23233
intro 23234
gen 23235
gen 23236
gen 23237
mp 230 23187 23238
intro 23239
= 21902 0
= 127 128
= 1 2937
refl 3210
law 23244
subst 23243 3210 112 3212 23245
subst 23242 0 1 6171 23246
subst 12722 113 17 2207 23247
intro 23248
= 22472 0
= 11126 0
imp 23251 191
spec 218 64 2207
spec 23252 1 23253
+ 11039 5
= 23255 1
= 1 22610
mulS 1 5
law 23258
refl 21902
law 23260
subst 23257 21902 22472 23259 23261
subst 23256 21902 0 2207 23262
mp 23250 23254 23263
mp 191 23249 23264
intro 23265
+ 23207 21902
+ 23207 0
= 23267 23268
+ 1 22610
= 23270 20727
= 22610 0
imp 23271 23272
+ 1 22615
= 23274 13
= 22615 5
imp 23275 23276
all 23277
spec 46 21902 2207
spec 23278 0 23279
spec 23273 23207 23280
* 127 168
+ 23282 22610
= 23283 1
* 113 6
* 3366 168
= 23286 1
* 17 6
* 112 168
= 23289 1
+ 23282 0
= 1 23291
add0 23207
law 23293
refl 23268
law 23295
subst 23292 23268 23207 23294 23296
= 1 23282
refl 23207
law 23299
subst 23298 23207 23288 2207 23300
subst 23290 23207 23268 23297 23301
* 1 168
= 23286 23303
refl 23285
law 23305
subst 23304 113 17 2207 23306
subst 23287 23288 23268 23302 23307
+ 10327 112
+ 64 23309
+ 1 23310
= 1 23286
* 4009 8850
+ 5 127
* 23314 3984
= 23315 1
+ 1 64
+ 23317 23309
+ 20953 1
+ 5 11126
= 23319 23320
spec 22 64 18200
spec 23321 23309 23322
* 1 8850
* 112 8850
+ 23324 23325
* 5 3984
* 127 3984
+ 23327 23328
= 23329 1
+ 23317 23325
+ 20953 23328
= 23332 23319
= 23328 1
+ 112 10327
spec 4974 10327 4975
+ 19016 148
* 127 51
+ 23338 146
= 23339 1
+ 112 148
+ 127 146
= 23342 128
refl 23341
law 23344
subst 23343 148 10327 19533 23345
= 23339 21246
spec 53 112 2207
refl 23337
law 23349
subst 23347 19016 112 23348 23350
subst 23340 23341 23335 23346 23351
* 127 313
+ 23338 10842
= 23353 23354
spec 21031 51 21032
spec 23355 5 23356
subst 23334 23337 23335 23352 23357
subst 23334 23335 23309 23336 23358
refl 23331
law 23360
subst 23333 23325 23309 23359 23361
+ 1 23328
= 23329 23363
= 23327 1
+ 52 64
+ 7867 11039
+ 1 11039
= 23367 23368
refl 23366
law 23370
subst 23369 52 1 7870 23371
spec 18313 5 18314
subst 23365 23366 23317 23372 23373
refl 23326
law 23375
subst 23364 23324 23317 23374 23376
subst 23330 23331 23318 23362 23377
* 23314 1
+ 59 10842
= 23379 23380
spec 79 112 18324
spec 23381 8850 23382
subst 23316 23326 23318 23378 23383
subst 23316 23318 23311 23323 23384
* 4009 6
* 23314 168
= 23387 23379
refl 23386
law 23389
subst 23388 6 8850 20711 23390
subst 23304 113 4009 4976 23306
subst 23287 23386 23313 23391 23392
subst 23287 23313 23311 23385 23393
subst 23312 23285 23311 23394 23306
+ 23309 23317
+ 10374 127
+ 23397 20953
= 23398 1
+ 64 112
+ 1 23400
+ 10327 23401
+ 11039 127
+ 5 23403
+ 10374 23404
= 23405 1
+ 10327 23400
+ 1 23407
+ 10374 23403
+ 5 23409
= 23410 8
+ 10374 11126
+ 11039 20140
= 23412 23413
spec 21138 64 21139
spec 23414 112 23415
refl 23408
law 23417
subst 23411 23407 23310 23416 23418
spec 21138 1 21139
spec 20142 23400 23420
subst 23406 23408 23311 23419 23421
+ 112 23317
+ 10327 23423
+ 127 20953
+ 10374 23425
= 23426 20140
= 23425 1
+ 112 64
+ 1 23429
+ 127 11039
+ 5 23431
= 23432 8
spec 4974 64 4975
refl 23430
law 23435
subst 23433 23429 23400 23434 23436
spec 3930 64 18643
subst 23428 23430 23401 23437 23438
refl 23424
law 23440
subst 23427 23423 23401 23439 23441
+ 23397 1
+ 10374 128
= 23443 23444
+ 10329 5
+ 23446 1
= 23447 21134
all 23448
spec 23 10327 2207
spec 23449 112 23450
spec 23445 23317 23451
subst 23399 23424 23402 23442 23452
subst 23399 23402 23311 23422 23453
+ 23309 21902
+ 23397 22610
= 23456 23443
= 22610 1
= 22610 59
subst 23459 6 8850 20711 23261
subst 23458 23324 23317 23374 23460
refl 23455
law 23462
subst 23457 21902 23317 23461 23463
= 23283 23270
= 23282 1
= 23282 10842
subst 23467 6 8850 20711 23300
subst 23466 23325 23309 23359 23468
refl 23267
law 23470
subst 23465 23207 23309 23469 23471
subst 23284 23455 23396 23464 23472
subst 23284 23396 23311 23454 23473
subst 23284 23311 23285 23395 23474
subst 23284 23285 23268 23308 23475
mp 23269 23281 23476
mp 23241 23266 23477
mp 6751 2207 23478
intro 23479
gen 23480
mp 116 2207 23481
intro 23482
dne 23483
intro 23484
intro 23485
gen 23486
gen 23487
gen 23488
mp 227 23240 23489
intro 23490
+ 5 193
= 23492 0
= 193 0
imp 23493 23494
imp 217 23495
all 23496
= 20727 0
imp 23498 1434
ind 217
mp 23499 23500 12631
= 9 0
nz 8
law 23503
s 18
= 23505 1
+ 17 6
= 1 23507
addS 5 1
law 23509
refl 23492
law 23511
subst 23508 23492 9 23510 23512
subst 23506 23492 0 2207 23513
mp 23502 23504 23514
intro 23515
dne 23516
intro 23517
intro 23518
gen 23519
mp 23497 23501 23520
gen 23521
mp 219 23491 23522
intro 23523
spec 15267 1 15268
mp 108 23525 2207
mp 187 23526 2207
mp 186 12645 23527
mp 204 23528 2207
mp 7573 12633 23529
intro 23530
dne 23531
intro 23532
intro 23533
gen 23534
gen 23535
mp 215 23524 23536
intro 23537
spec 1303 1 2207
= 6824 1
= 1 133
refl 135
law 23542
subst 23541 135 17 2207 23543
subst 4134 17 135 23544 4971
= 6824 128
+ 51 4009
+ 112 193
+ 127 6
= 1 23549
= 23549 1
+ 127 8850
= 23552 1
+ 51 3366
= 23554 313
refl 3926
law 23556
subst 23555 113 4009 4976 23557
+ 127 313
+ 51 128
= 23559 23560
spec 18635 51 18636
spec 23561 1 23562
subst 23553 3926 23547 23558 23563
= 23549 128
refl 23548
law 23566
subst 23565 193 313 20741 23567
subst 23551 3925 23547 23564 23568
subst 23550 23548 23547 23569 23567
+ 3986 1
+ 18386 5
= 23572 1
+ 18386 1
= 23574 23560
spec 8854 112 8855
spec 23575 1 23576
subst 23573 3926 23547 23558 23577
= 6824 13
refl 740
law 23580
subst 23579 380 3986 19173 23581
subst 23540 23571 23547 23578 23582
subst 23540 23547 23548 23570 23583
subst 23546 193 5 21456 23584
subst 23540 135 17 23545 23585
mp 1264 23539 23586
intro 23587
mp 1305 2207 23588
intro 23589
gen 23590
mp 196 6184 23591
intro 23592
dne 23593
mp 1267 2207 23594
intro 23595
= 112 113
= 1 3210
refl 4016
law 23599
subst 23598 4016 17 4021 23600
subst 23597 0 1 6171 23601
subst 5546 25 5 2207 23602
mp 37 2207 23603
intro 23604
dne 23605
mp 1267 2207 23606
intro 23607
mp 192 23596 23608
intro 23609
dne 23610
mp 1267 2207 23611
intro 23612
gen 23613
mp 107 2207 23614
intro 23615
dne 23616
intro 23617
intro 23618
gen 23619
gen 23620
mp 211 23538 23621
intro 23622
imp 238 6656
all 23624
imp 206 23625
all 23626
imp 97 89
imp 23628 6102
all 23629
ind 206
mp 97 2207 6135
intro 23632
dne 23633
intro 23634
gen 23635
mp 23630 23631 23636
spec 175 1 2207
spec 174 17 23638
spec 23202 1 2207
= 637 6
imp 23641 89
all 23642
imp 23643 89
imp 710 23644
spec 175 17 2207
spec 23645 1 23646
mp 121 23647 2207
subst 6759 193 5 21456 23648
mp 1267 2207 23649
intro 23650
mp 369 23640 23651
mp 361 23639 23652
subst 22597 193 5 21456 23653
mp 5991 2207 23654
intro 23655
gen 23656
mp 196 6184 23657
intro 23658
dne 23659
mp 6656 2207 23660
intro 23661
spec 97 6 2207
subst 6712 0 1 6171 23663
mp 6656 2207 23664
intro 23665
mp 192 23662 23666
intro 23667
dne 23668
intro 23669
gen 23670
intro 23671
gen 23672
mp 23627 23637 23673
mp 207 23623 23674
intro 23675
imp 23494 89
= 6 193
imp 23678 89
all 23679
imp 23680 89
imp 23677 23681
imp 198 23682
all 23683
imp 1434 89
= 0 193
imp 23686 89
all 23687
imp 23688 89
imp 23685 23689
ind 198
mp 1434 2207 6138
intro 23692
dne 23693
intro 23694
mp 23690 23691 23695
= 193 193
spec 23679 1 2207
refl 193
law 23699
mp 23697 23698 23700
intro 23701
intro 23702
intro 23703
gen 23704
mp 23684 23696 23705
mp 199 23676 23706
intro 23707
spec 110 1 2207
spec 109 5 23709
subst 7161 5 1 2207 7417
mp 4994 23710 23711
mp 204 12646 23712
mp 7573 12633 23713
intro 23714
intro 23715
gen 23716
gen 23717
mp 190 23708 23718
intro 23719
nz 1
law 23721
= 23492 7606
+ 1 6
= 23724 20727
= 6 0
imp 23725 23726
+ 1 168
= 23728 13
= 168 5
imp 23729 23730
all 23731
spec 46 193 2207
spec 23732 0 23733
spec 23727 5 23734
= 23507 1
= 1 4016
refl 7606
law 23738
subst 23737 7606 5 7862 23739
subst 20680 5 7606 23740 2207
+ 17 8850
= 23742 1
+ 17 313
= 23744 20689
spec 18480 51 18481
spec 23745 1 23746
subst 23743 8852 20677 20687 23747
= 23507 25
subst 23749 193 313 20741 23512
subst 23736 19627 20677 23748 23750
subst 23736 20677 7 20716 23751
subst 23736 7 7606 23741 23752
mp 23723 23735 23753
mp 23494 23722 23754
mp 89 2207 23755
intro 23756
gen 23757
mp 179 2207 23758
intro 23759
dne 23760
intro 23761
gen 23762
mp 182 23720 23763
intro 23764
spec 22879 1 2207
+ 380 5
= 23767 193
= 1 135
refl 25
law 23770
subst 23769 25 5 2207 23771
subst 7161 5 25 23772 7417
= 23767 1
+ 51 42
s 25
s 135
= 1 23777
= 23777 1
+ 42 51
+ 5 112
+ 23781 51
= 23782 1
+ 1 3984
spec 19628 17 19630
+ 1 4008
+ 5 4013
= 23787 8
refl 23786
law 23789
subst 23788 4008 3984 4012 23790
+ 23781 1
= 23792 18478
spec 22 17 18200
spec 23793 51 23794
subst 23783 23786 23784 23791 23795
subst 23783 23784 23775 23785 23796
s 42
= 1 23782
+ 42 0
s 23800
+ 23781 0
s 23802
= 23803 193
add0 42
law 23805
refl 23801
law 23807
subst 23804 23800 42 23806 23808
addS 42 0
law 23810
subst 23783 23801 23798 23809 23811
refl 23780
law 23813
subst 23799 23780 23798 23812 23814
= 23777 193
spec 4010 1 4011
refl 23776
law 23818
subst 23816 25 42 23817 23819
subst 23779 23798 23780 23815 23820
subst 23779 23780 23775 23797 23821
subst 23778 23776 23775 23822 23819
+ 3986 5
= 23824 1
+ 51 135
= 23826 313
refl 20689
law 23828
subst 23827 25 42 23817 23829
= 23571 3926
spec 8854 17 8855
spec 23831 1 23832
subst 23825 20689 23775 23830 23833
= 23767 13
refl 169
law 23836
subst 23835 168 3984 4031 23837
subst 23774 20688 23775 23834 23838
subst 23774 23775 23776 23823 23839
subst 23768 25 5 23773 23840
mp 170 23766 23841
intro 23842
mp 22881 2207 23843
intro 23844
gen 23845
mp 107 2207 23846
intro 23847
dne 23848
intro 23849
gen 23850
gen 23851
mp 176 23765 23852
intro 23853
+ 113 5
= 23855 18
= 3950 113
= 3366 112
imp 23857 23858
= 15805 8
= 2121 5
imp 23860 23861
all 23862
spec 40 113 2207
spec 23863 17 23864
spec 23859 5 23865
+ 3366 17
= 23867 1
+ 1 23781
+ 133 5
= 1 23870
= 23870 1
+ 17 127
+ 23873 5
= 23874 1
+ 5 4009
spec 32 112 18496
+ 17 3366
= 23878 25
refl 18478
law 23880
subst 23879 113 4009 4976 23881
+ 23873 1
+ 17 128
= 23883 23884
spec 18159 112 18160
spec 23885 1 23886
subst 23875 18478 23876 23882 23887
subst 23875 23876 23869 23877 23888
= 23870 13
spec 4974 5 4975
refl 159
law 23892
subst 23890 135 23781 23891 23893
subst 23872 23792 23869 23889 23894
subst 23871 159 23869 23895 23893
+ 4009 5
+ 23314 17
= 23898 1
+ 1 135
+ 5 133
= 23901 8
refl 23900
law 23903
subst 23902 135 23781 23891 23904
+ 23314 1
= 23906 3929
spec 22 112 18200
spec 23907 5 23908
subst 23899 23900 23869 23905 23909
= 23867 42
refl 23855
law 23912
subst 23911 113 4009 4976 23913
subst 23868 23897 23869 23910 23914
subst 23868 23869 159 23896 23915
subst 23868 159 18 2207 23916
mp 23856 23866 23917
mp 114 4132 23918
intro 23919
mp 132 2207 23920
intro 23921
gen 23922
mp 162 2207 23923
intro 23924
dne 23925
intro 23926
gen 23927
gen 23928
gen 23929
mp 167 23854 23930
intro 23931
+ 10831 1
= 23933 146
imp 23934 89
all 23935
imp 23936 89
+ 10833 1
= 23938 10831
imp 23939 89
all 23940
imp 23941 89
+ 10327 10842
+ 10831 23943
= 23944 146
spec 23940 23943 2207
+ 10374 64
+ 10833 23947
= 23948 9294
= 1 18057
refl 553
law 23951
subst 23950 553 127 2207 23952
subst 13491 127 553 23953 13629
* 18057 5
+ 10374 23955
+ 10833 23956
* 18057 1
= 23957 23958
= 1 3366
refl 113
law 23961
subst 23960 113 17 2207 23962
subst 4134 17 113 23963 4971
= 23957 1
+ 10327 10329
+ 10892 23966
+ 64 23967
* 553 113
* 18057 3366
= 1 23970
= 23970 1
+ 5 446
* 23973 4009
+ 17 590
* 23975 23314
= 23976 1
+ 64 10327
+ 10892 10329
+ 23978 23979
+ 11039 10374
+ 10894 10346
+ 23981 23982
= 23983 1
+ 10327 23979
+ 64 23985
+ 10374 23982
+ 11039 23987
= 23988 11126
+ 10374 18131
+ 10894 20140
= 23990 23991
spec 21138 10892 21139
spec 23992 10329 23993
refl 23986
law 23995
subst 23989 23985 23967 23994 23996
+ 23981 1
= 23998 23413
spec 12054 10327 12055
spec 23999 23979 24000
subst 23984 23986 23968 23997 24001
* 5 4009
* 446 4009
+ 24003 24004
* 17 23314
* 590 23314
+ 24006 24007
= 24008 1
+ 23978 24004
+ 23981 24007
= 24011 23998
= 24007 1
+ 10901 10831
+ 10903 10833
= 24015 1
+ 10892 10831
+ 10894 10833
= 24018 18131
refl 24017
law 24020
subst 24019 10831 10329 10836 24021
+ 1 10833
= 24015 24023
refl 24014
law 24025
subst 24024 10901 10892 10907 24026
subst 24016 24017 23979 24022 24027
* 590 8
+ 10903 9238
= 24029 24030
spec 10982 1 10983
spec 24031 112 24032
subst 24013 24014 23979 24028 24033
refl 24010
law 24035
subst 24012 24004 23979 24034 24036
+ 1 24007
= 24008 24038
= 24006 1
+ 59 10327
+ 69 10374
= 24042 20975
refl 24041
law 24044
subst 24043 59 64 11140 24045
spec 72 112 11575
subst 24040 24041 23978 24046 24047
refl 24005
law 24049
subst 24039 24003 23978 24048 24050
subst 24009 24010 23980 24037 24051
* 23975 1
+ 70 9238
= 24053 24054
spec 11174 446 11175
spec 24055 4009 24056
subst 23977 24005 23980 24052 24057
subst 23977 23980 23968 24002 24058
* 23973 113
* 23975 3366
= 24061 24053
refl 24060
law 24063
subst 24062 113 4009 4976 24064
* 1 3366
= 23970 24066
spec 3941 5 3942
refl 23969
law 24069
subst 24067 553 23973 24068 24070
subst 23972 24060 23974 24065 24071
subst 23972 23974 23968 24059 24072
subst 23971 23969 23968 24073 24070
+ 10892 10327
+ 64 24075
+ 10329 24076
+ 10894 10374
+ 11039 24078
+ 10346 24079
= 24080 1
+ 10329 24075
+ 64 24082
+ 10346 24078
+ 11039 24084
= 24085 11126
= 24084 1
+ 10329 10327
+ 10892 24088
+ 10346 10374
+ 10894 24090
= 24091 18131
+ 10346 1
+ 1 10346
= 24093 24094
spec 15 10329 2207
spec 24095 10327 24096
refl 24089
law 24098
subst 24092 24088 23966 24097 24099
+ 10346 18131
+ 10894 24093
= 24101 24102
+ 10368 8
+ 10368 1
+ 5 24105
= 24104 24106
all 24107
spec 34 10329 2207
spec 24108 10892 24109
spec 24103 10327 24110
subst 24087 24089 23967 24100 24111
refl 24083
law 24113
subst 24086 24082 23967 24112 24114
+ 10346 11126
+ 11039 24093
= 24116 24117
spec 24108 64 24109
spec 24118 24075 24119
subst 24081 24083 23968 24115 24120
* 553 1
+ 10327 24122
+ 10329 24123
+ 10346 23956
= 24125 24093
= 23956 1
+ 64 10892
+ 10327 24128
+ 11039 10894
+ 10374 24130
= 24131 1
+ 10327 10892
+ 64 24133
+ 10374 10894
+ 11039 24135
= 24136 11126
spec 20976 10892 20977
refl 24134
law 24139
subst 24137 24133 24075 24138 24140
spec 23414 10892 23415
subst 24132 24134 24076 24141 24142
= 23956 20140
= 23955 1
* 23973 1
* 23975 5
= 24147 1
+ 59 10901
+ 69 10903
= 24150 1
+ 64 10901
+ 11039 10903
= 24153 11126
refl 24152
law 24155
subst 24154 10901 10892 10907 24156
= 24150 11589
refl 24149
law 24159
subst 24158 59 64 11140 24160
subst 24151 24152 24128 24157 24161
spec 24055 1 24056
subst 24148 24149 24128 24162 24163
= 23955 64
refl 24122
law 24166
subst 24165 553 23973 24068 24167
subst 24145 24146 24128 24164 24168
refl 24123
law 24170
subst 24144 24122 24128 24169 24171
subst 24127 24129 24076 24143 24172
refl 24124
law 24174
subst 24126 24123 24076 24173 24175
+ 1 23956
= 23957 24177
+ 10831 24123
refl 24179
law 24180
subst 24178 10831 10329 10836 24181
subst 23965 24124 24077 24176 24182
subst 23965 24077 23968 24121 24183
subst 23965 23968 23969 24074 24184
subst 23959 113 17 23964 24185
subst 23949 553 127 23954 24186
mp 23945 23946 24187
intro 24188
mp 23942 2207 24189
intro 24190
gen 24191
mp 116 2207 24192
intro 24193
dne 24194
mp 23937 2207 24195
intro 24196
gen 24197
mp 131 2207 24198
intro 24199
dne 24200
intro 24201
intro 24202
gen 24203
gen 24204
gen 24205
gen 24206
mp 158 23932 24207
intro 24208
+ 1177 1
= 24210 133
imp 24211 89
all 24212
imp 24213 89
+ 5753 1
= 24215 1177
imp 24216 89
all 24217
imp 24218 89
+ 1177 8
= 24220 133
spec 24217 8 2207
+ 5753 18
= 24223 4009
+ 18057 1
= 24223 24225
= 24223 1
+ 112 446
+ 5 24228
+ 1 24229
+ 553 113
+ 18057 3366
= 1 24232
= 24232 1
+ 23973 4009
+ 23975 23314
= 24236 1
+ 1 24228
+ 5 24238
spec 32 24228 18496
+ 446 4009
+ 5 24241
+ 590 23314
+ 17 24243
= 24244 25
= 24243 1
+ 1 1177
+ 5 5753
= 24248 8
spec 3941 112 3942
refl 24247
law 24251
subst 24249 1177 24228 24250 24252
+ 590 8
+ 5 1030
= 24254 24255
spec 4001 1 4002
spec 24256 112 24257
subst 24246 24247 24238 24253 24258
refl 24242
law 24260
subst 24245 24241 24238 24259 24261
+ 23975 1
+ 17 1030
= 24263 24264
spec 18159 446 18160
spec 24265 4009 24266
subst 24237 24242 24239 24262 24267
subst 24237 24239 24230 24240 24268
+ 23973 113
+ 23975 3366
= 24271 24263
refl 24270
law 24273
subst 24272 113 4009 4976 24274
+ 1 3366
= 24232 24276
refl 24231
law 24278
subst 24277 553 23973 24068 24279
subst 24234 24270 24235 24275 24280
subst 24234 24235 24230 24269 24281
subst 24233 24231 24230 24282 24279
+ 24228 13
+ 127 590
+ 24285 18209
= 24286 1
+ 1 23973
+ 112 24288
+ 5 23975
+ 127 24290
= 24291 1
+ 112 23973
+ 1 24293
+ 127 23975
+ 5 24295
= 24296 8
+ 127 25
= 24298 23884
spec 18635 5 18636
spec 24299 446 24300
refl 24294
law 24302
subst 24297 24293 24229 24301 24303
spec 3930 23973 18643
subst 24292 24294 24230 24304 24305
+ 446 13
+ 112 24307
+ 590 18209
+ 127 24309
= 24310 128
= 24309 1
+ 1 553
+ 5 18057
= 24314 8
refl 24313
law 24316
subst 24315 553 23973 24068 24317
spec 24256 5 24257
subst 24312 24313 24288 24318 24319
refl 24308
law 24321
subst 24311 24307 24288 24320 24322
+ 24285 1
+ 127 1030
= 24324 24325
+ 553 1
= 24327 18632
all 24328
spec 23 112 2207
spec 24329 446 24330
spec 24326 13 24331
subst 24287 24308 24289 24323 24332
subst 24287 24289 24230 24306 24333
+ 24228 8
+ 24285 18
= 24336 24324
refl 24335
law 24338
subst 24337 8 13 18438 24339
+ 1 18
= 24223 24341
refl 24220
law 24343
subst 24342 1177 24228 24250 24344
subst 24227 24335 24284 24340 24345
subst 24227 24284 24230 24334 24346
subst 24227 24230 24231 24283 24347
subst 24226 113 17 23964 24348
subst 24224 553 127 23954 24349
mp 24221 24222 24350
intro 24351
mp 24219 2207 24352
intro 24353
gen 24354
mp 116 2207 24355
intro 24356
dne 24357
mp 24214 2207 24358
intro 24359
gen 24360
mp 131 2207 24361
intro 24362
dne 24363
intro 24364
intro 24365
gen 24366
gen 24367
gen 24368
gen 24369
mp 145 24209 24370
intro 24371
= 3928 17
spec 22794 8 2207
+ 446 18
= 24375 1
= 24375 13
= 1 2121
subst 24378 3366 112 2207 15925
subst 6427 112 3366 24379 6429
+ 1 23314
+ 2121 5
= 1 24382
= 24382 1
+ 3915 5
= 24385 1
+ 5 4973
spec 32 127 18496
+ 17 553
= 24389 25
spec 12034 1 12035
refl 3929
law 24392
subst 24390 128 4973 24391 24393
+ 3915 1
+ 17 2203
= 24395 24396
spec 18159 127 18160
spec 24397 1 24398
subst 24386 3929 24387 24394 24399
subst 24386 24387 24381 24388 24400
= 24382 13
spec 12034 5 12035
refl 3950
law 24404
subst 24402 3366 23314 24403 24405
subst 24384 23906 24381 24401 24406
subst 24383 3950 24381 24407 24405
+ 127 13
+ 446 18209
= 24410 1
+ 5 2121
= 24412 8
refl 24276
law 24414
subst 24413 3366 23314 24403 24415
all 24256
spec 34 127 2207
spec 24417 1 24418
spec 18634 5 24419
subst 24411 24276 24381 24416 24420
= 24375 2203
refl 3928
law 24423
subst 24422 8 13 18438 24424
subst 24376 24409 24381 24421 24425
subst 24376 24381 3950 24408 24426
subst 24377 3366 112 24380 24427
subst 24376 113 17 23964 24428
mp 24373 24374 24429
intro 24430
mp 22796 2207 24431
intro 24432
gen 24433
mp 116 2207 24434
intro 24435
dne 24436
mp 3372 2207 24437
intro 24438
gen 24439
mp 116 2207 24440
intro 24441
dne 24442
intro 24443
intro 24444
gen 24445
gen 24446
gen 24447
mp 126 24372 24448
intro 24449
= 7606 1
spec 106 0 2207
= 4016 1
subst 24453 5 1 2207 7862
mp 24451 24452 24454
intro 24455
intro 24456
gen 24457
gen 24458
mp 111 24450 24459
intro 24460
= 20722 193
spec 100 51 2207
= 1 6
subst 24464 193 313 20741 23700
subst 20726 313 193 24465 20724
mp 24462 24463 24466
intro 24467
gen 24468
mp 103 24461 24469
intro 24470
spec 95 1 2207
spec 3 1 2207
mp 3 24472 24473
intro 24474
gen 24475
mp 98 24471 24476
intro 24477
= 20727 1
spec 90 0 2207
mp 24479 24480 20731
intro 24481
gen 24482
mp 93 24478 24483
intro 24484
* 69 193
* 17 221
= 24486 24487
imp 84 24488
all 24489
* 1 0
* 5 24491
= 1496 24492
ind 84
* 69 0
= 24495 1
* 5 0
* 17 0
= 24498 70
= 1 24497
mul0 1
law 24501
refl 24491
law 24503
subst 24500 24491 0 24502 24504
refl 24497
law 24506
subst 24499 0 24491 24505 24507
= 1 24498
mul0 5
law 24510
subst 24509 24497 0 24511 24507
subst 6129 24497 24492 24508 24512
mul0 59
law 24514
subst 24496 0 24492 24513 24515
mp 24493 24494 24516
* 430 6
= 24518 1
+ 82 69
* 430 5
+ 24521 430
= 24522 1
+ 83 69
+ 21379 430
= 24525 1
+ 59 5
* 17 24527
+ 69 17
* 112 24529
= 24530 335
= 1 23288
mulS 5 1
law 24533
refl 221
law 24535
subst 24532 221 24527 24534 24536
refl 24528
law 24538
subst 24531 24527 221 24537 24539
= 1 24530
+ 69 1
* 112 24542
+ 21379 335
= 24543 24544
spec 19030 59 19031
spec 24545 5 24546
subst 24541 24528 24524 24547 24539
subst 24526 24528 24487 24540 24548
= 24522 20486
refl 24520
law 24551
subst 24550 82 83 2207 24552
subst 24523 24524 24487 24549 24553
mulS 69 1
law 24555
subst 24519 24520 24487 24554 24556
intro 24557
gen 24558
mp 24490 24517 24559
gen 24560
gen 24561
mp 87 24485 24562
intro 24563
* 7938 5
= 24565 1
* 1 18
* 5 7938
= 24568 1
+ 11137 64
+ 10327 11039
= 24571 1
+ 70 64
+ 148 11039
+ 148 1
= 24574 24575
spec 66 1 2207
spec 65 5 24577
refl 24573
law 24579
subst 24576 64 59 24578 24580
= 24571 23368
spec 65 17 24577
refl 24570
law 24584
subst 24582 11137 70 24583 24585
subst 24572 24573 77 24581 24586
* 5 113
+ 10327 59
= 24588 24589
spec 73 17 18299
spec 24590 5 24591
subst 24569 24570 77 24587 24592
* 7938 1
* 1 7938
= 24594 24595
spec 66 18 2207
spec 24596 1 24597
subst 24566 24567 77 24593 24598
gen 24599
gen 24600
gen 24601
mp 81 24564 24602
intro 24603
* 17 23492
+ 69 220
= 24605 24606
imp 72 24607
all 24608
* 5 20727
+ 59 24497
= 24610 24611
ind 72
* 17 7606
= 24614 1
= 69 1
+ 59 0
+ 69 0
= 24618 24542
refl 24617
law 24620
subst 24619 0 24497 24512 24621
= 1 24618
add0 59
law 24624
subst 24623 24617 59 24625 24621
subst 24616 24617 24611 24622 24626
= 24614 70
refl 24610
law 24629
subst 24628 20727 1 20731 24630
subst 24615 59 24611 24627 24631
mp 24612 24613 24632
* 112 23507
= 24634 1
* 17 9
* 112 23505
= 24637 1
+ 68 17
* 112 18
+ 24640 112
= 24641 1
+ 71 17
+ 430 148
+ 24644 112
= 24645 1
+ 70 17
+ 69 24647
+ 148 112
+ 430 24649
+ 430 1
= 24650 24651
mulS 17 1
law 24653
subst 23208 220 24647 24654 23210
refl 24648
law 24656
subst 24652 24647 220 24655 24657
+ 24644 1
+ 430 24575
= 24659 24660
+ 13306 5
+ 24662 1
+ 13306 8
= 24663 24664
all 24665
spec 23 69 2207
spec 24666 70 24667
spec 24661 17 24668
subst 24646 24648 24606 24658 24669
= 24641 4009
refl 24639
law 24672
subst 24671 68 71 2207 24673
subst 24642 24643 24606 24670 24674
mulS 17 8
law 24676
subst 24638 24639 24606 24675 24677
= 24634 335
refl 24605
law 24680
subst 24679 23492 9 23510 24681
subst 24635 24636 24606 24678 24682
intro 24683
gen 24684
mp 24609 24633 24685
gen 24686
gen 24687
mp 75 24604 24688
intro 24689
= 221 22238
imp 65 24691
all 24692
= 24491 48
ind 65
= 24497 1
* 0 5
= 1 24697
spec 49 1 2207
refl 48
law 24700
subst 24698 48 0 24699 24701
subst 24696 0 48 24702 24502
mp 24694 24695 24703
= 23288 1
= 24529 1
+ 64 5
= 1 15283
spec 62 1 2207
spec 61 5 24709
refl 22238
law 24711
subst 24708 22238 24707 24710 24712
= 24529 42
refl 24527
law 24715
subst 24714 59 64 2207 24716
subst 24706 24707 22238 24713 24717
subst 24705 24527 22238 24718 24534
intro 24719
gen 24720
mp 24693 24704 24721
gen 24722
mp 67 24690 24723
intro 24724
* 6 193
+ 221 193
= 24726 24727
imp 61 24728
all 24729
+ 24491 0
= 22361 24731
ind 61
= 22365 1
+ 24497 0
= 1 24735
add0 24491
law 24737
refl 24731
law 24739
subst 24736 24731 24491 24738 24740
subst 6129 24491 24731 24741 24505
subst 24734 0 24731 24742 22369
mp 24732 24733 24743
* 168 6
= 24745 1
+ 278 168
= 24747 1
+ 60 6
+ 69 5
+ 24750 168
= 24751 1
+ 60 5
s 24753
+ 24750 17
s 24755
= 24756 1
+ 24527 1
s 24758
+ 24529 5
s 24760
= 24761 1
+ 24527 193
+ 24529 6
= 24764 23724
refl 24763
law 24766
subst 24765 24527 221 24537 24767
= 1 24764
addS 24527 1
law 24770
subst 24769 24763 24759 24771 24767
subst 24762 24763 24727 24768 24772
= 24756 193
+ 24750 1
+ 24542 5
= 24775 24776
+ 523 1
+ 24651 5
= 24778 24779
all 24780
spec 29 59 2207
spec 24781 1 24782
spec 24777 5 24783
refl 24754
law 24785
subst 24774 24753 24758 24784 24786
subst 24757 24759 24727 24773 24787
addS 60 5
law 24789
subst 24752 24754 24727 24788 24790
= 24747 23728
subst 24792 58 60 2207 22485
subst 24748 24749 24727 24791 24793
mulS 6 1
law 24795
subst 24746 22483 24727 24794 24796
intro 24797
gen 24798
mp 24730 24744 24799
gen 24800
mp 63 24725 24801
intro 24802
* 51 193
= 24804 193
imp 56 24805
all 24806
* 51 0
= 24808 0
ind 56
mul0 51
law 24811
mp 24809 24810 24812
* 51 6
= 24814 1
+ 55 51
+ 244 51
= 24817 1
+ 55 0
s 24819
+ 244 0
s 24821
= 24822 1
s 55
= 245 193
refl 24824
law 24826
subst 24825 55 1 2207 24827
= 24822 193
add0 55
law 24830
refl 24820
law 24832
subst 24829 24819 55 24831 24833
subst 24823 24824 193 24828 24834
addS 55 0
law 24836
subst 24818 24820 193 24835 24837
mulS 51 1
law 24839
subst 24815 24816 193 24838 24840
intro 24841
gen 24842
mp 24807 24813 24843
mp 57 24803 24844
intro 24845
= 7867 1
+ 24491 1
+ 24497 5
= 24849 1
= 24849 13
refl 24848
law 24852
subst 24851 24491 0 24502 24853
subst 24850 2 1 24473 24854
mulS 1 0
law 24856
subst 24847 24848 1 24855 24857
gen 24858
mp 54 24846 24859
intro 24860
* 0 193
= 24862 0
imp 49 24863
all 24864
* 0 0
= 24866 0
ind 49
mul0 0
law 24869
mp 24867 24868 24870
* 0 6
= 24872 1
+ 48 0
+ 24697 0
= 24875 1
add0 48
law 24877
subst 24876 48 0 2207 24878
mulS 0 1
law 24880
subst 24873 24874 0 24879 24881
intro 24882
gen 24883
mp 24865 24871 24884
mp 50 24861 24885
intro 24886
= 113 25
imp 24888 6751
= 128 8
imp 24890 23221
all 24891
spec 40 17 2207
spec 24892 5 24893
spec 24889 1 24894
= 135 1
= 23781 1
spec 14 5 20723
subst 24897 13 8 24898 2207
subst 24896 42 8 24899 23817
mp 36 24895 24900
intro 24901
gen 24902
gen 24903
gen 24904
mp 47 24887 24905
intro 24906
+ 17 193
= 24908 23492
imp 24909 37
imp 38 24910
all 24911
= 7606 20727
imp 24913 104
ind 38
subst 24453 20727 1 20731 2207
subst 3012 7606 1 24916 23740
intro 24917
mp 24914 24915 24918
= 23776 9
inj 25 8
law 24921
+ 112 6
= 24923 1
subst 24924 23492 9 23510 2207
= 1 24923
addS 17 1
law 24927
refl 24908
law 24929
subst 24926 24908 23776 24928 24930
subst 23779 24908 9 24925 24931
mp 24920 24922 24932
mp 36 2207 24933
intro 24934
intro 24935
gen 24936
mp 24912 24919 24937
gen 24938
gen 24939
mp 41 24907 24940
intro 24941
+ 112 18
= 24943 1
+ 7938 5
= 24945 1
+ 18209 1
+ 17 112
+ 24948 1
= 24949 18893
spec 18159 17 18160
spec 24950 1 24951
= 24945 13
spec 4010 5 4011
refl 19
law 24955
subst 24953 18 18209 24954 24956
subst 24946 24947 31 24952 24957
= 1 24945
+ 7938 1
= 24960 18892
spec 3952 5 3953
spec 24961 1 24962
subst 24959 19 20 24963 24956
subst 24944 19 31 24958 24964
gen 24965
gen 24966
gen 24967
mp 35 24942 24968
intro 24969
+ 17 13
+ 135 17
= 1 24972
spec 3952 1 3953
spec 18158 5 24974
refl 26
law 24976
subst 24973 26 24971 24975 24977
= 24943 113
refl 20
law 24980
subst 24979 8 13 18438 24981
subst 24944 24971 26 24978 24982
subst 24946 20 26 24983 24963
gen 24984
gen 24985
gen 24986
mp 30 24970 24987
intro 24988
+ 18 193
+ 17 23492
= 24990 24991
imp 21 24992
all 24993
+ 8 0
+ 5 20727
= 24995 24996
ind 21
+ 18 0
= 24999 1
= 18 25
= 1 7606
refl 20727
law 25003
subst 25002 20727 1 20731 25004
subst 25001 1 20727 25005 7443
add0 8
law 25007
subst 25000 8 24996 25006 25008
mp 24997 24998 25009
+ 7938 6
= 25011 1
s 19
s 24945
= 25014 1
s 20
s 24943
= 25017 1
+ 17 9
+ 112 23505
= 25020 113
refl 25019
law 25022
subst 25021 9 23492 23513 25023
= 1 25020
addS 17 8
law 25026
subst 25025 25019 25016 25027 25023
subst 25018 25019 24991 25024 25028
= 25014 193
refl 25013
law 25031
subst 25030 19 20 2207 25032
subst 25015 25016 24991 25029 25033
addS 18 1
law 25035
subst 25012 25013 24991 25034 25036
intro 25037
gen 25038
mp 24994 25010 25039
gen 25040
gen 25041
mp 24 24989 25042
intro 25043
= 23492 20672
imp 14 25045
all 25046
= 20727 2
ind 14
= 1 12245
refl 2
law 25051
subst 25050 2 1 24473 25052
subst 24451 1 2 25053 20731
mp 25048 25049 25054
s 13
= 1 20675
spec 11 1 2207
spec 10 5 25058
subst 25057 20672 25056 25059 20743
= 23505 193
refl 9
law 25062
subst 25061 8 13 2207 25063
subst 23506 25056 20672 25060 25064
subst 23736 9 20672 25065 23510
intro 25066
gen 25067
mp 25047 25055 25068
gen 25069
mp 16 25044 25070
intro 25071
+ 6 193
s 23492
= 25073 25074
imp 10 25075
all 25076
+ 193 0
= 25078 20728
ind 10
+ 6 0
= 25081 1
subst 23678 1 20727 25005 23700
add0 193
law 25084
subst 25082 193 20728 25083 25085
mp 25079 25080 25086
+ 168 6
= 25088 1
s 7
s 20678
= 25091 1
s 9
s 23505
= 25094 193
refl 25093
law 25096
subst 25095 9 23492 23513 25097
= 25091 193
refl 25090
law 25100
subst 25099 7 9 2207 25101
subst 25092 25093 25074 25098 25102
addS 6 1
law 25104
subst 25089 25090 25074 25103 25105
intro 25106
gen 25107
mp 25077 25087 25108
gen 25109
mp 12 25072 25110
intro 25111
+ 0 193
= 25113 193
imp 3 25114
all 25115
+ 0 0
= 25117 0
ind 3
mp 25118 25119 7517
+ 0 6
= 25121 1
s 2
s 12245
= 25124 193
refl 25123
law 25126
subst 25125 2 1 2207 25127
addS 0 1
law 25129
subst 25122 25123 193 25128 25130
intro 25131
gen 25132
mp 25116 25120 25133
mp 4 25112 25134"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
