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
  peanis_table% "v n4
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
v n7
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
v n12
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
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 43 129
imp 227 6
all 228
imp 229 6
imp 230 85
all 231
all 232
s 21
* 234 10
s 235
= 3 236
imp 237 6
all 238
imp 239 6
* 2 236
+ 241 0
= 32 242
imp 243 6
all 244
imp 245 6
imp 246 6
imp 240 247
imp 248 6
imp 249 6
imp 233 250
imp 251 6
imp 252 6
imp 41 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 258 6
all 259
imp 260 6
+ 168 2
= 262 89
imp 263 6
all 264
imp 265 6
= 2 11
imp 266 267
+ 89 2
= 269 19
imp 270 6
all 271
imp 272 6
+ 158 4
= 274 129
v n14
= 43 276
imp 277 6
all 278
imp 279 6
imp 280 85
all 281
all 282
s 44
* 284 10
s 285
= 91 286
imp 287 6
all 288
imp 289 6
* 2 286
+ 291 89
= 32 292
imp 293 6
all 294
imp 295 6
imp 296 6
imp 290 297
imp 298 6
imp 299 6
imp 283 300
imp 301 6
imp 302 6
imp 41 303
imp 304 6
imp 305 6
all 306
imp 307 6
imp 308 6
all 309
imp 310 6
v n13
= 43 312
imp 313 6
all 314
imp 315 6
imp 316 85
all 317
all 318
s 121
* 320 10
s 321
= 3 322
imp 323 6
all 324
imp 325 6
* 2 322
+ 327 0
= 32 328
imp 329 6
all 330
imp 331 6
imp 332 6
imp 326 333
imp 334 6
imp 335 6
imp 319 336
imp 337 6
imp 338 6
imp 41 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 6
all 345
imp 346 6
* 196 0
= 348 32
imp 349 6
imp 195 350
imp 351 6
imp 352 6
imp 347 353
imp 354 6
imp 355 6
imp 311 356
imp 357 6
imp 358 6
imp 275 359
imp 360 6
imp 361 6
all 362
imp 363 6
imp 364 6
all 365
imp 366 6
imp 367 6
all 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 273 373
imp 374 6
imp 268 375
imp 376 6
= 32 196
imp 378 6
imp 377 379
imp 380 6
imp 381 6
imp 261 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
+ 32 2
= 391 10
imp 392 6
all 393
imp 394 6
imp 390 395
imp 226 396
all 397
all 398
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 736 234
imp 890 89
all 891
imp 892 89
+ 239 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 289 902
imp 903 89
imp 904 89
imp 247 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 736 857
imp 917 89
all 918
imp 919 89
+ 862 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 851 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 590
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
* 634 5
s 948
= 736 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 112
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 89
imp 947 963
imp 964 89
imp 965 89
imp 247 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
* 168 1
= 5 975
imp 976 89
imp 974 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 940 982
all 983
all 984
imp 843 315
all 986
all 987
= 633 949
imp 989 89
all 990
imp 991 89
+ 954 127
= 17 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 1000 89
imp 947 1001
imp 1002 89
imp 1003 89
imp 247 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 974 104
imp 1012 1013
all 1014
all 1015
all 1016
imp 186 89
imp 1018 204
all 1019
all 1020
s 590
+ 1022 1
= 1023 583
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 583 1
= 1030 590
imp 1031 89
all 1032
imp 1033 89
+ 794 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 286
all 1043
all 1044
+ 634 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 435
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
imp 247 1067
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
imp 1080 286
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 633 1087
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
imp 247 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 761
imp 1113 89
all 1114
imp 1115 89
imp 1116 286
all 1117
all 1118
* 844 5
s 1120
= 736 1121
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
imp 247 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 761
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
+ 435 112
= 1177 583
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 286
all 1184
all 1185
s 794
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 435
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
imp 247 1206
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
imp 1218 286
all 1219
all 1220
s 761
* 1222 5
s 1223
= 633 1224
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
imp 247 1241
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
= 736 17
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
imp 446 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 633 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 583 112
= 1312 590
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 286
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
+ 1328 435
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
imp 247 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 633 1189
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
imp 247 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 435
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
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 633 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 247 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 435
imp 1501 89
all 1502
imp 1503 89
+ 590 112
= 1505 761
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 286
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 435
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 247 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 633 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 247 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
imp 1146 89
all 1599
hyp
spec 888 17 1601
* 51 112
+ 1603 1
= 1604 17
imp 1605 89
all 1606
imp 1607 89
= 113 1603
imp 1609 89
all 1610
imp 1611 89
* 51 127
= 128 1613
imp 1614 89
all 1615
imp 1616 89
+ 1613 1
= 1618 5
imp 1619 89
all 1620
imp 1621 89
imp 1622 706
imp 1617 1623
+ 435 1
= 1625 17
imp 1626 89
all 1627
imp 1628 89
= 1625 5
imp 1630 89
all 1631
imp 1632 89
imp 108 1633
imp 1629 1634
all 1635
* 51 17
spec 125 17 1601
spec 1636 1637 1638
spec 1624 5 1639
= 17 1637
= 112 1
imp 1642 706
spec 110 17 1601
spec 1643 1637 1644
= 1 1603
spec 56 17 1601
refl 1637
law 1648
subst 1646 1637 17 1647 1649
mp 1641 1645 1650
mp 1612 1640 1651
* 5 112
+ 1653 1
= 1654 17
imp 1655 89
all 1656
imp 1657 89
= 1604 1653
imp 1659 89
all 1660
imp 1661 89
* 17 127
= 1618 1663
imp 1664 89
all 1665
imp 1666 89
+ 1663 1
= 1668 5
imp 1669 89
all 1670
imp 1671 89
imp 1672 1622
imp 1667 1673
* 51 435
+ 1675 1
= 1676 17
imp 1677 89
all 1678
imp 1679 89
= 1676 5
imp 1681 89
all 1682
imp 1683 89
imp 108 1684
imp 1680 1685
all 1686
* 1 17
spec 125 1637 1601
spec 1687 1688 1689
spec 1674 5 1690
= 113 112
imp 1692 89
all 1693
imp 1694 89
= 1618 69
imp 1696 89
all 1697
imp 1698 89
imp 706 1699
imp 311 1700
+ 1637 1
= 1702 148
imp 1703 89
all 1704
imp 1705 89
imp 108 1706
imp 564 1707
all 1708
all 1709
spec 157 51 1601
spec 1710 1 1711
spec 1709 17 1712
spec 1701 17 1713
= 169 794
imp 1715 89
all 1716
imp 1717 89
imp 1718 286
all 1719
all 1720
* 1022 5
s 1722
= 736 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 112
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1721 1737
imp 1738 89
imp 1739 89
imp 247 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 315
spec 987 112 1601
spec 1749 1 1750
mp 1146 1751 1601
mp 315 1714 1752
spec 92 17 1601
mp 1695 1753 1754
mp 1662 1691 1755
= 1688 5
= 1653 1
imp 1758 1672
spec 110 1688 1601
spec 1759 5 1760
= 1 17
= 17 0
imp 1499 1763
* 59 583
= 1765 17
imp 1766 89
imp 1146 1767
imp 1768 89
imp 1769 89
imp 1565 1770
imp 1771 89
imp 1772 89
imp 1541 1773
imp 1774 89
imp 1775 89
imp 1506 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1504 1790
imp 1791 89
imp 1764 1792
imp 1793 89
= 112 59
imp 1795 89
imp 1458 1796
imp 1797 89
imp 1798 89
imp 1249 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
+ 1222 1
= 1808 590
imp 1809 89
all 1810
imp 1811 89
imp 1812 191
+ 590 1
= 1814 761
imp 1815 89
all 1816
imp 1817 89
+ 1036 112
= 1819 1179
v n16
= 169 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 286
all 1826
all 1827
s 1076
* 1829 5
s 1830
= 1046 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 435
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 89
imp 1828 1845
imp 1846 89
imp 1847 89
imp 247 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
= 633 1050
imp 1857 89
all 1858
imp 1859 89
+ 1055 127
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 1868 89
imp 1045 1869
imp 1870 89
imp 1871 89
imp 247 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 1272
imp 1881 89
imp 1882 89
imp 1856 1883
imp 1884 89
imp 1885 89
imp 1820 1886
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
imp 1897 89
all 1898
imp 1899 89
imp 1818 1900
imp 1901 89
imp 1813 1902
imp 1903 89
imp 1904 1460
imp 1905 89
imp 1906 89
imp 1372 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 633 1723
imp 1916 89
all 1917
imp 1918 89
+ 1728 127
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1721 1928
imp 1929 89
imp 1930 89
imp 247 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
+ 844 1
= 1940 435
imp 1941 89
all 1942
imp 1943 89
imp 1944 191
= 1625 583
imp 1946 89
all 1947
imp 1948 89
+ 761 112
= 1950 794
= 1046 1087
imp 1952 89
all 1953
imp 1954 89
+ 1092 435
= 17 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1955 1961
imp 1962 89
imp 1963 89
imp 1083 1964
imp 1965 89
imp 1966 89
imp 247 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
= 633 1516
imp 1976 89
all 1977
imp 1978 89
+ 1521 127
= 17 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
imp 1987 89
imp 1513 1988
imp 1989 89
imp 1990 89
imp 247 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 1272
imp 2000 89
imp 2001 89
imp 1975 2002
imp 2003 89
imp 2004 89
imp 1951 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 1949 2019
imp 2020 89
imp 1945 2021
imp 2022 89
imp 2023 1590
imp 1939 2024
imp 1915 2025
+ 1187 1
= 2027 761
imp 2028 89
all 2029
imp 2030 89
imp 2031 191
+ 761 1
= 2033 794
imp 2034 89
all 2035
imp 2036 89
+ 1179 112
= 2038 1084
v n17
= 169 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 286
all 2045
all 2046
s 1038
* 2048 5
s 2049
= 1046 2050
imp 2051 89
all 2052
imp 2053 89
* 1 2050
+ 2055 435
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2054 2061
imp 2062 89
imp 2063 89
imp 2047 2064
imp 2065 89
imp 2066 89
imp 247 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 633 1831
imp 2076 89
all 2077
imp 2078 89
+ 1836 127
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2087 89
imp 1828 2088
imp 2089 89
imp 2090 89
imp 247 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 1272
imp 2100 89
imp 2101 89
imp 2075 2102
imp 2103 89
imp 2104 89
imp 2039 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2037 2119
imp 2120 89
imp 2032 2121
imp 2122 89
= 435 59
imp 2124 89
imp 2123 2125
imp 2126 89
imp 2127 89
imp 1565 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 1458 1795
imp 1249 2137
imp 2136 2138
all 2139
+ 1321 1
= 2141 794
imp 2142 89
all 2143
imp 2144 89
imp 2145 191
+ 794 1
= 2147 1036
imp 2148 89
all 2149
imp 2150 89
+ 1084 112
= 2152 1047
v n18
= 169 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 286
all 2159
all 2160
s 1821
* 2162 5
s 2163
= 1046 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 435
= 17 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
imp 2177 89
imp 2161 2178
imp 2179 89
imp 2180 89
imp 247 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
= 633 2050
imp 2190 89
all 2191
imp 2192 89
+ 2055 127
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
imp 2201 89
imp 2047 2202
imp 2203 89
imp 2204 89
imp 247 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 1272
imp 2214 89
imp 2215 89
imp 2189 2216
imp 2217 89
imp 2218 89
imp 2153 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2151 2233
imp 2234 89
imp 2146 2235
imp 2236 89
imp 2237 1460
imp 2238 89
imp 2239 89
imp 1999 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 1904 1590
imp 1372 2249
imp 2248 2250
all 2251
all 2252
+ 1514 1
= 2254 583
imp 2255 89
all 2256
imp 2257 89
imp 2258 191
= 1030 1179
imp 2260 89
all 2261
imp 2262 89
= 1035 1076
v n19
= 169 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 286
all 2270
all 2271
s 2040
* 2273 5
s 2274
= 1046 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 435
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
imp 2288 89
imp 2272 2289
imp 2290 89
imp 2291 89
imp 247 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 1437
imp 2301 89
imp 2302 89
imp 2264 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2263 2317
imp 2318 89
imp 2259 2319
imp 2320 89
imp 2321 1460
imp 2322 89
imp 2323 89
imp 1249 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
= 2027 127
imp 2333 89
all 2334
imp 2335 89
imp 2336 191
= 128 794
imp 2338 89
all 2339
imp 2340 89
= 1505 1084
imp 2075 1568
imp 2343 89
imp 2344 89
imp 2342 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2341 2359
imp 2360 89
imp 2337 2361
imp 2362 89
imp 2363 1590
imp 1495 2364
imp 2332 2365
all 2366
all 2367
all 2368
spec 1597 127 1601
spec 2369 112 2370
spec 2253 5 2371
spec 2140 1 2372
spec 2026 17 2373
mp 1807 2374 1601
mp 1146 2375 1601
mp 1794 2376 1601
refl 5
law 2378
subst 1762 5 1688 2377 2379
mp 1757 1761 2380
mp 1658 1756 2381
mp 1608 1652 2382
mp 117 1601 2383
intro 2384
gen 2385
mp 1600 1602 2386
intro 2387
dne 2388
intro 2389
intro 2390
gen 2391
gen 2392
gen 2393
gen 2394
intro 2395
= 112 69
= 127 419
= 435 1
* 127 112
= 64 2400
= 1940 1224
imp 2402 89
all 2403
imp 2404 89
+ 1229 583
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
imp 2413 89
imp 1221 2414
imp 2415 89
imp 2416 89
imp 247 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
= 736 1189
imp 2426 89
all 2427
imp 2428 89
+ 1194 112
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 1186 2438
imp 2439 89
imp 2440 89
imp 247 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
= 17 1
imp 2449 2450
imp 1214 2451
= 736 1323
imp 2453 89
all 2454
imp 2455 89
+ 1328 112
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 2464 89
imp 1320 2465
imp 2466 89
imp 2467 89
imp 247 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 104
imp 1565 2477
all 2478
spec 1016 435 1601
spec 2479 5 2480
spec 2452 112 2481
mp 1249 2482 1601
mp 2425 2483 1601
subst 1762 5 112 2484 2379
* 127 1
= 2486 2400
= 1 5
imp 1027 1763
imp 1112 1770
imp 2490 89
imp 2491 89
imp 1075 2492
imp 2493 89
imp 2494 89
imp 1037 2495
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
imp 1034 2509
imp 2510 89
imp 2489 2511
imp 2512 89
imp 1812 1306
imp 1880 1378
imp 2515 89
imp 2516 89
imp 1856 2517
imp 2518 89
imp 2519 89
imp 1820 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 1818 2534
imp 2535 89
imp 2514 2536
imp 2537 89
imp 1904 104
imp 2538 2539
imp 2031 1306
imp 2099 1378
imp 2542 89
imp 2543 89
imp 2075 2544
imp 2545 89
imp 2546 89
imp 2039 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2037 2561
imp 2562 89
imp 2541 2563
imp 2564 89
imp 2123 104
imp 2565 2566
all 2567
= 2141 112
imp 2569 89
all 2570
imp 2571 89
imp 2572 1306
= 113 1036
imp 2574 89
all 2575
imp 2576 89
= 1312 1047
imp 2189 1381
imp 2579 89
imp 2580 89
imp 2578 2581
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
imp 2592 89
all 2593
imp 2594 89
imp 2577 2595
imp 2596 89
imp 2573 2597
imp 2598 89
imp 2572 191
imp 2189 1406
imp 2601 89
imp 2602 89
imp 2578 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2577 2617
imp 2618 89
imp 2600 2619
imp 2620 89
imp 2621 104
imp 2599 2622
all 2623
all 2624
spec 1432 583 1601
spec 2625 435 2626
spec 2568 1 2627
spec 2540 17 2628
mp 1458 2629 1601
mp 2513 2630 1601
refl 1
law 2632
subst 2488 1 17 2631 2633
refl 419
law 2635
subst 2487 17 1 2634 2636
subst 2401 112 5 2485 2637
subst 2399 59 419 2638 1601
intro 2639
mp 1459 1601 1601
intro 2641
intro 2642
mp 1461 1601 2643
intro 2644
dne 2645
mp 1459 2640 2646
intro 2647
mp 1458 1601 1601
intro 2649
intro 2650
mp 1461 1601 2651
intro 2652
dne 2653
mp 1458 2648 2654
intro 2655
mp 1462 1601 1601
intro 2657
intro 2658
mp 1464 1601 2659
intro 2660
dne 2661
mp 1462 2656 2662
intro 2663
mp 1249 1601 1601
intro 2665
intro 2666
mp 1464 1601 2667
intro 2668
dne 2669
mp 1249 2664 2670
intro 2671
mp 1465 2672 1601
mp 2398 1601 2673
intro 2674
gen 2675
mp 1467 1601 2676
intro 2677
dne 2678
mp 2397 1601 2679
intro 2680
gen 2681
mp 1470 1601 2682
intro 2683
dne 2684
intro 2685
intro 2686
intro 2687
gen 2688
gen 2689
gen 2690
gen 2691
gen 2692
mp 1598 2396 2693
intro 2694
imp 1305 89
= 1046 5
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
= 8 435
imp 2702 89
all 2703
imp 2704 89
imp 2701 2705
spec 1020 112 1601
spec 2706 17 2707
mp 2696 2708 1601
= 736 1224
imp 2710 89
all 2711
imp 2712 89
+ 1229 112
= 17 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2713 2719
imp 2720 89
imp 2721 89
imp 1221 2722
imp 2723 89
imp 2724 89
imp 247 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
spec 888 127 1601
= 112 17
= 127 112
= 435 127
= 69 193
imp 2740 89
all 2741
= 59 0
imp 2743 89
spec 198 59 1601
= 0 59
= 0 1
imp 2747 89
imp 315 2748
spec 189 0 1601
spec 2749 59 2750
= 302 148
imp 2752 89
all 2753
imp 2754 89
imp 315 2755
imp 564 2756
spec 322 5 1601
spec 2757 1 2758
imp 2476 315
spec 987 583 1601
spec 2760 5 2761
mp 1372 2762 1601
mp 311 2759 2763
mp 315 2764 1752
mp 319 2751 2765
= 1 69
refl 59
law 2768
subst 2767 59 0 1601 2769
mp 2746 2766 2770
intro 2771
mp 2744 2745 2772
= 583 435
* 583 193
* 435 193
= 2775 2776
* 590 193
= 2778 2775
= 590 583
imp 2779 2780
* 761 193
= 2782 221
= 761 5
imp 2783 2784
all 2785
spec 229 583 1601
spec 2786 435 2787
spec 2781 1 2788
* 590 1
* 583 1
= 2790 2791
* 590 419
= 2793 1
* 69 583
* 435 69
* 419 590
= 2797 1
= 127 1
* 69 435
* 419 583
= 2801 1
* 17 435
* 5 2803
* 583 419
= 1 2805
= 2805 1
* 5 17
* 435 2808
* 17 112
* 583 2810
= 2811 1
* 435 17
* 5 2813
* 583 112
* 17 2815
= 2816 70
* 1 583
= 2791 2818
spec 66 435 1601
spec 2819 17 2820
refl 2814
law 2822
subst 2817 2813 2803 2821 2823
* 5 435
* 2825 17
* 17 583
* 2827 1
* 17 2791
= 2828 2829
* 148 1
* 112 59
= 2831 2832
all 2833
spec 86 5 1601
spec 2834 435 2835
spec 2830 17 2836
* 435 5
* 2838 17
* 583 17
* 2840 112
* 1 112
= 2841 2842
spec 2819 5 2820
refl 2839
law 2845
subst 2843 2838 2825 2844 2846
= 1 2841
* 2840 1
* 583 70
= 2849 2850
* 590 5
* 2852 1
* 590 59
= 2853 2854
all 2855
spec 86 435 1601
spec 2856 5 2857
spec 2851 17 2858
subst 2848 2839 2809 2859 2846
subst 2812 2839 2826 2847 2860
subst 2812 2826 2814 2837 2861
subst 2812 2814 2804 2824 2862
= 2805 2791
= 324 2842
spec 66 17 1601
spec 2865 5 2866
refl 2796
law 2868
subst 2864 69 2808 2867 2869
subst 2807 2809 2804 2863 2870
subst 2806 2796 2804 2871 2869
* 2808 435
* 2810 1
* 17 324
= 2874 2875
spec 2834 17 2835
spec 2876 435 2877
= 2801 2818
refl 2800
law 2880
subst 2879 69 2808 2867 2881
subst 2802 2873 2804 2878 2882
subst 2802 2804 2796 2872 2883
= 1 2801
= 1940 1516
imp 2886 89
all 2887
imp 2888 89
+ 1521 583
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2897 89
imp 1513 2898
imp 2899 89
imp 2900 89
imp 247 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
+ 590 127
= 2910 761
= 435 0
imp 2031 2912
* 59 794
= 2914 17
imp 2915 89
imp 1146 2916
imp 2917 89
imp 2918 89
imp 2099 2919
imp 2920 89
imp 2921 89
imp 2075 2922
imp 2923 89
imp 2924 89
imp 2039 2925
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
imp 2037 2939
imp 2940 89
imp 2913 2941
imp 2942 89
= 583 0
imp 2145 2944
* 59 1036
= 2946 17
imp 2947 89
imp 1146 2948
imp 2949 89
imp 2950 89
imp 2213 2951
imp 2952 89
imp 2953 89
imp 2189 2954
imp 2955 89
imp 2956 89
imp 2153 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2151 2971
imp 2972 89
imp 2945 2973
imp 2974 89
+ 761 435
= 2976 794
= 1023 1087
imp 2978 89
all 2979
imp 2980 89
+ 1092 590
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2981 2987
imp 2988 89
imp 2989 89
imp 1083 2990
imp 2991 89
imp 2992 89
imp 247 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
* 324 583
= 3002 127
imp 2733 3003
imp 2909 3004
imp 3001 3005
imp 2977 3006
imp 2975 3007
= 2254 1036
imp 3009 89
all 3010
imp 3011 89
= 590 0
imp 3012 3013
+ 1036 1
= 3015 1179
imp 3016 89
all 3017
imp 3018 89
+ 1047 112
= 3020 1076
= 633 2164
imp 3022 89
all 3023
imp 3024 89
+ 2169 127
= 17 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3025 3031
imp 3032 89
imp 3033 89
imp 2161 3034
imp 3035 89
imp 3036 89
imp 247 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
* 59 1179
= 3046 17
imp 3047 89
imp 1146 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 2300 3054
imp 3055 89
imp 3056 89
imp 3021 3057
imp 3058 89
imp 3059 89
all 3060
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
imp 3019 3071
imp 3072 89
imp 3014 3073
imp 3074 89
+ 794 583
= 3076 1036
= 1808 1050
imp 3078 89
all 3079
imp 3080 89
+ 1055 761
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 3089 89
imp 1045 3090
imp 3091 89
imp 3092 89
imp 247 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
* 59 590
= 3102 435
imp 2449 3103
imp 1112 3104
imp 3101 3105
imp 3077 3106
imp 3075 3107
all 3108
+ 1085 1
= 3110 1179
imp 3111 89
all 3112
imp 3113 89
= 761 0
imp 3114 3115
+ 1179 1
= 3117 1084
imp 3118 89
all 3119
imp 3120 89
+ 1076 112
= 3122 1038
v n20
= 169 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 286
all 3129
all 3130
s 2154
* 3132 5
s 3133
= 1046 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 435
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
imp 3147 89
imp 3131 3148
imp 3149 89
imp 3150 89
imp 247 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
= 633 2275
imp 3160 89
all 3161
imp 3162 89
+ 2280 127
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 89
imp 2272 3172
imp 3173 89
imp 3174 89
imp 247 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
* 59 1084
= 3184 17
imp 3185 89
imp 1146 3186
imp 3187 89
imp 3188 89
imp 3183 3189
imp 3190 89
imp 3191 89
imp 3159 3192
imp 3193 89
imp 3194 89
imp 3123 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3121 3209
imp 3210 89
imp 3116 3211
imp 3212 89
+ 1036 590
= 3214 1179
imp 2476 1148
imp 1880 3216
imp 1856 3217
imp 3215 3218
imp 3213 3219
all 3220
all 3221
+ 1048 1
= 3223 1084
imp 3224 89
all 3225
imp 3226 89
= 794 0
imp 3227 3228
+ 1084 1
= 3230 1047
imp 3231 89
all 3232
imp 3233 89
+ 1038 112
= 3235 1821
v n21
= 169 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 286
all 3242
all 3243
s 2265
* 3245 5
s 3246
= 1046 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 435
= 17 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3260 89
imp 3244 3261
imp 3262 89
imp 3263 89
imp 247 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
= 633 3134
imp 3273 89
all 3274
imp 3275 89
+ 3139 127
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3131 3285
imp 3286 89
imp 3287 89
imp 247 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
* 59 1047
= 3297 17
imp 3298 89
imp 1146 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3304 89
imp 3272 3305
imp 3306 89
imp 3307 89
imp 3236 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3234 3322
imp 3323 89
imp 3229 3324
imp 3325 89
imp 1146 2915
imp 2099 3327
imp 2075 3328
imp 2039 3329
imp 3326 3330
all 3331
all 3332
all 3333
+ 1829 1
= 3335 1047
imp 3336 89
all 3337
imp 3338 89
imp 3339 1028
+ 1047 1
= 3341 1076
imp 3342 89
all 3343
imp 3344 89
+ 1821 112
= 3346 2040
v n22
= 169 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 286
all 3353
all 3354
s 3124
* 3356 5
s 3357
= 1046 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 435
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 89
imp 3355 3372
imp 3373 89
imp 3374 89
imp 247 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
= 633 3247
imp 3384 89
all 3385
imp 3386 89
+ 3252 127
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 3244 3396
imp 3397 89
imp 3398 89
imp 247 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 1152
imp 3408 89
imp 3409 89
imp 3383 3410
imp 3411 89
imp 3412 89
imp 3347 3413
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
imp 3345 3427
imp 3428 89
imp 3340 3429
imp 3430 89
imp 2213 1252
imp 2189 3432
imp 2153 3433
imp 3431 3434
all 3435
all 3436
all 3437
all 3438
+ 2048 1
= 3440 583
imp 3441 89
all 3442
imp 3443 89
imp 3444 1028
= 1030 1038
imp 3446 89
all 3447
imp 3448 89
= 1035 2154
v n23
= 169 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 286
all 3456
all 3457
s 3237
* 3459 5
s 3460
= 1046 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 435
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
imp 3458 3475
imp 3476 89
imp 3477 89
imp 247 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 1155
imp 3487 89
imp 3488 89
imp 3450 3489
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
imp 3500 89
all 3501
imp 3502 89
imp 3449 3503
imp 3504 89
imp 3445 3505
imp 3506 89
= 1177 1076
imp 2300 1253
imp 3508 3509
imp 3507 3510
all 3511
all 3512
all 3513
all 3514
all 3515
spec 1262 761 1601
spec 3516 590 3517
spec 3439 435 3518
spec 3334 127 3519
spec 3222 112 3520
spec 3109 17 3521
spec 3008 5 3522
mp 2943 3523 1601
mp 2911 3524 1601
mp 2909 3525 1601
mp 1348 3526 1601
mp 1939 3527 1601
subst 2885 2800 112 3528 2881
subst 2799 2800 2796 2884 3529
imp 2031 2944
imp 2099 2951
imp 3532 89
imp 3533 89
imp 2075 3534
imp 3535 89
imp 3536 89
imp 2039 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 2037 3551
imp 3552 89
imp 3531 3553
imp 3554 89
imp 2145 3013
imp 2213 3051
imp 3557 89
imp 3558 89
imp 2189 3559
imp 3560 89
imp 3561 89
imp 2153 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 2151 3576
imp 3577 89
imp 3556 3578
imp 3579 89
* 324 590
= 3581 127
imp 2733 3582
imp 2909 3583
imp 3001 3584
imp 2977 3585
imp 3580 3586
imp 3012 3115
imp 3045 3189
imp 3589 89
imp 3590 89
imp 2300 3591
imp 3592 89
imp 3593 89
imp 3021 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3019 3608
imp 3609 89
imp 3588 3610
imp 3611 89
= 1147 435
imp 2449 3613
imp 1112 3614
imp 3101 3615
imp 3077 3616
imp 3612 3617
all 3618
imp 3114 3228
imp 3183 3302
imp 3621 89
imp 3622 89
imp 3159 3623
imp 3624 89
imp 3625 89
imp 3123 3626
imp 3627 89
imp 3628 89
all 3629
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
imp 3121 3640
imp 3641 89
imp 3620 3642
imp 3643 89
imp 2476 2915
imp 1880 3645
imp 1856 3646
imp 3215 3647
imp 3644 3648
all 3649
all 3650
= 1036 0
imp 3227 3652
* 59 1076
= 3654 17
imp 3655 89
imp 1146 3656
imp 3657 89
imp 3658 89
imp 3296 3659
imp 3660 89
imp 3661 89
imp 3272 3662
imp 3663 89
imp 3664 89
imp 3236 3665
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
imp 3234 3679
imp 3680 89
imp 3653 3681
imp 3682 89
imp 1146 2947
imp 2099 3684
imp 2075 3685
imp 2039 3686
imp 3683 3687
all 3688
all 3689
all 3690
spec 3439 583 3518
spec 3691 127 3692
spec 3651 112 3693
spec 3619 17 3694
spec 3587 5 3695
mp 3555 3696 1601
mp 2911 3697 1601
mp 2909 3698 1601
mp 1348 3699 1601
mp 1939 3700 1601
subst 2798 112 2796 3530 3701
* 5 2827
= 1 2797
* 2808 583
spec 2876 583 2877
* 1 590
= 2797 3707
refl 2795
law 3709
subst 3708 69 2808 2867 3710
subst 2798 3705 3703 3706 3711
subst 3704 2795 3703 3712 3710
* 583 2808
* 590 2810
= 3715 1
* 5 2840
* 590 112
* 17 3718
= 3719 70
= 2790 3707
spec 66 583 1601
spec 3721 17 3722
refl 3717
law 3724
subst 3720 2840 2827 3723 3725
* 5 583
* 3727 17
* 17 590
* 3729 1
* 17 2790
= 3730 3731
spec 2834 583 2835
spec 3732 17 3733
* 583 5
* 3735 17
* 590 17
* 3737 112
= 3738 2842
spec 3721 5 3722
refl 3736
law 3741
subst 3739 3735 3727 3740 3742
= 1 3738
* 3737 1
* 590 70
= 3745 3746
* 761 5
* 3748 1
* 761 59
= 3749 3750
all 3751
spec 86 583 1601
spec 3752 5 3753
spec 3747 17 3754
subst 3744 3736 3714 3755 3742
subst 3716 3736 3728 3743 3756
subst 3716 3728 3717 3734 3757
subst 3716 3717 3703 3726 3758
= 2793 2790
* 583 69
refl 3761
law 3762
subst 3760 69 2808 2867 3763
subst 2794 3714 3703 3759 3764
subst 2794 3703 2795 3713 3765
subst 2794 2795 2796 3702 3766
subst 2792 69 193 1601 3767
mp 2777 2789 3768
mp 2774 1601 3769
intro 3770
gen 3771
mp 2742 2773 3772
intro 3773
dne 3774
mp 2739 1601 3775
intro 3776
gen 3777
mp 1600 1602 3778
intro 3779
dne 3780
mp 2738 1601 3781
intro 3782
gen 3783
mp 2735 2736 3784
intro 3785
dne 3786
mp 2737 1601 3787
intro 3788
gen 3789
mp 2735 2736 3790
intro 3791
dne 3792
mp 37 1601 3793
intro 3794
gen 3795
mp 1310 2709 3796
intro 3797
dne 3798
mp 104 1601 3799
intro 3800
imp 1589 191
imp 1499 3802
= 1940 17
imp 3804 89
all 3805
imp 3806 89
imp 3807 191
= 25 583
imp 3809 89
all 3810
imp 3811 89
= 1177 794
imp 1975 1275
imp 3814 89
imp 3815 89
imp 3813 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3812 3830
imp 3831 89
imp 3808 3832
imp 3833 89
imp 3834 191
imp 3807 3835
all 3836
spec 1300 112 1601
spec 3837 17 3838
spec 3803 1 3839
mp 1305 3840 1601
mp 1427 3841 1601
subst 2488 1 0 3842 2633
spec 3803 5 3839
mp 1305 3844 1601
mp 1402 3845 1601
subst 2450 0 1 3843 3846
mp 104 1601 3847
intro 3848
mp 2696 3801 3849
intro 3850
dne 3851
intro 3852
intro 3853
gen 3854
gen 3855
gen 3856
gen 3857
mp 1433 2695 3858
intro 3859
mp 1268 1601 1601
intro 3861
intro 3862
mp 1295 1601 3863
intro 3864
dne 3865
mp 1267 3866 1601
intro 3867
intro 3868
gen 3869
gen 3870
gen 3871
mp 1301 3860 3872
intro 3873
mp 1173 1601 1601
intro 3875
intro 3876
mp 1175 1601 3877
intro 3878
dne 3879
spec 1032 112 1601
mp 1178 3881 1601
intro 3882
mp 1034 3880 3883
= 2800 112
= 2801 127
* 2400 590
= 3887 435
* 435 127
* 3889 761
= 3890 583
* 583 435
* 3892 794
= 3893 1
= 1 590
= 2027 1050
imp 3896 89
all 3897
imp 3898 89
+ 1055 794
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3907 89
imp 1045 3908
imp 3909 89
imp 3910 89
imp 247 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
= 2141 1831
imp 3920 89
all 3921
imp 3922 89
+ 1836 1036
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 3931 89
imp 1828 3932
imp 3933 89
imp 3934 89
imp 247 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
= 736 1831
imp 3944 89
all 3945
imp 3946 89
+ 1836 112
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3955 89
imp 1828 3956
imp 3957 89
imp 3958 89
imp 247 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
= 590 1
imp 3967 3968
imp 3943 3969
= 736 2050
imp 3971 89
all 3972
imp 3973 89
+ 2055 112
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 3982 89
imp 2047 3983
imp 3984 89
imp 3985 89
imp 247 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 104
imp 2213 3995
all 3996
spec 1016 1036 1601
spec 3997 583 3998
spec 3970 17 3999
mp 3919 4000 1601
mp 1075 4001 1601
refl 583
law 4003
subst 3895 583 17 4002 4004
* 1 435
* 4006 794
= 4007 112
= 1 583
= 1808 1087
imp 4010 89
all 4011
imp 4012 89
+ 1092 761
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 89
imp 1083 4022
imp 4023 89
imp 4024 89
imp 247 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
= 736 1050
imp 4034 89
all 4035
imp 4036 89
+ 1055 112
= 17 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4037 4043
imp 4044 89
imp 4045 89
imp 1045 4046
imp 4047 89
imp 4048 89
imp 247 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
= 583 1
imp 4057 4058
imp 3919 4059
imp 3967 104
imp 2099 4061
all 4062
spec 1016 794 1601
spec 4063 435 4064
spec 4060 5 4065
mp 4033 4066 1601
mp 1112 4067 1601
refl 435
law 4069
subst 4009 435 5 4068 4070
* 70 794
= 4072 112
= 1 435
= 1023 1323
imp 4075 89
all 4076
imp 4077 89
+ 1328 590
= 17 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
imp 4086 89
imp 1320 4087
imp 4088 89
imp 4089 89
imp 247 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
= 1808 1516
imp 4099 89
all 4100
imp 4101 89
+ 1521 761
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 1513 4111
imp 4112 89
imp 4113 89
imp 247 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 736 1516
imp 4123 89
all 4124
imp 4125 89
+ 1521 112
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 89
imp 1513 4135
imp 4136 89
imp 4137 89
imp 247 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 2399
imp 4122 4147
= 736 1087
imp 4149 89
all 4150
imp 4151 89
+ 1092 112
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 4160 89
imp 1083 4161
imp 4162 89
imp 4163 89
imp 247 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 104
imp 1112 4173
all 4174
spec 1016 590 1601
spec 4175 127 4176
spec 4148 1 4177
mp 4098 4178 1601
imp 582 286
all 4180
all 4181
* 369 5
s 4183
= 633 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 127
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4197 89
imp 4182 4198
imp 4199 89
imp 4200 89
imp 247 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
+ 794 590
= 1035 4210
+ 1 127
+ 1 761
= 4212 4213
= 127 761
imp 4214 4215
+ 1 435
= 4217 13
= 435 5
imp 4218 4219
all 4220
spec 46 112 1601
spec 4221 590 4222
spec 4216 794 4223
+ 1036 127
= 4225 1
+ 1036 761
= 1 4227
refl 4210
law 4229
subst 4228 4210 1036 1601 4230
subst 4226 1036 4210 4231 1601
mp 4211 4224 4232
subst 4209 112 590 4233 1601
mp 2476 4179 4234
refl 127
law 4236
subst 4074 127 1 4235 4237
subst 4073 1 127 4238 1601
subst 4008 5 435 4071 4239
subst 3894 17 583 4005 4240
intro 4241
mp 1148 1601 1601
intro 4243
intro 4244
mp 1150 1601 4245
intro 4246
dne 4247
mp 1148 4242 4248
intro 4249
mp 1146 1601 1601
intro 4251
intro 4252
mp 1150 1601 4253
intro 4254
dne 4255
mp 1146 4250 4256
intro 4257
mp 1151 1601 1601
intro 4259
intro 4260
mp 1153 1601 4261
intro 4262
dne 4263
mp 1151 4258 4264
intro 4265
mp 1112 1601 1601
intro 4267
intro 4268
mp 1153 1601 4269
intro 4270
dne 4271
mp 1112 4266 4272
intro 4273
mp 1154 1601 1601
intro 4275
intro 4276
mp 1156 1601 4277
intro 4278
dne 4279
mp 1154 4274 4280
intro 4281
mp 1075 1601 1601
intro 4283
intro 4284
mp 1156 1601 4285
intro 4286
dne 4287
mp 1075 4282 4288
intro 4289
mp 1157 1601 1601
intro 4291
intro 4292
mp 1159 1601 4293
intro 4294
dne 4295
mp 1157 4290 4296
intro 4297
mp 1037 1601 1601
intro 4299
intro 4300
mp 1159 1601 4301
intro 4302
dne 4303
mp 1037 4298 4304
intro 4305
mp 1160 4306 1601
mp 3891 1601 4307
intro 4308
gen 4309
mp 1162 1601 4310
intro 4311
dne 4312
mp 3888 1601 4313
intro 4314
gen 4315
mp 1165 1601 4316
intro 4317
dne 4318
mp 3886 1601 4319
intro 4320
gen 4321
mp 1168 1601 4322
intro 4323
dne 4324
mp 3885 1601 4325
intro 4326
gen 4327
mp 1171 3884 4328
intro 4329
dne 4330
intro 4331
intro 4332
intro 4333
intro 4334
intro 4335
gen 4336
gen 4337
gen 4338
gen 4339
gen 4340
gen 4341
gen 4342
mp 1263 3874 4343
intro 4344
imp 204 89
spec 630 1 1601
spec 629 5 4347
mp 4346 4348 1601
mp 186 1601 4349
intro 4350
dne 4351
intro 4352
gen 4353
gen 4354
mp 1021 4345 4355
intro 4356
= 169 1022
imp 4358 89
all 4359
imp 4360 89
imp 4361 286
all 4362
all 4363
s 634
* 4365 5
s 4366
= 633 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 127
= 17 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
imp 4380 89
imp 4364 4381
imp 4382 89
imp 4383 89
imp 247 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 736 4367
imp 4393 89
all 4394
imp 4395 89
+ 4372 112
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4404 89
imp 4364 4405
imp 4406 89
imp 4407 89
imp 247 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 104
imp 4392 4417
all 4418
all 4419
imp 1016 4420
all 4421
= 633 234
imp 4423 89
all 4424
imp 4425 89
+ 239 127
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4434 89
imp 289 4435
imp 4436 89
imp 4437 89
imp 247 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 913 104
imp 4446 4447
all 4448
all 4449
ind 1016
spec 915 1 1601
mp 913 4452 1601
subst 2488 1 51 4453 2633
spec 915 5 1601
mp 4446 4455 1601
subst 2450 51 1 4454 4456
intro 4457
intro 4458
gen 4459
gen 4460
mp 4450 4451 4461
= 17 374
imp 4463 89
imp 1146 4464
imp 4465 89
imp 4466 89
all 4467
= 169 1222
imp 4469 89
all 4470
imp 4471 89
imp 4472 286
all 4473
all 4474
s 844
* 4476 5
s 4477
= 736 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 112
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
imp 4491 89
imp 4475 4492
imp 4493 89
imp 4494 89
imp 247 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
= 5 642
imp 4504 89
imp 1748 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4503 4510
spec 984 17 1601
spec 4511 5 4512
mp 4392 4513 1601
= 17 642
imp 4515 89
imp 1748 4516
imp 4517 89
imp 4518 89
all 4519
= 633 4478
imp 4521 89
all 4522
imp 4523 89
+ 4483 127
= 17 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 4532 89
imp 4475 4533
imp 4534 89
imp 4535 89
imp 247 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
= 169 1187
imp 4545 89
all 4546
imp 4547 89
imp 4548 286
all 4549
all 4550
s 1022
* 4552 5
s 4553
= 736 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 112
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
imp 4567 89
imp 4551 4568
imp 4569 89
imp 4570 89
imp 247 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
* 634 1
= 5 4580
imp 4581 89
imp 2733 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4579 4587
spec 984 112 1601
spec 4588 5 4589
mp 4544 4590 1601
* 634 17
= 4592 1
= 1 112
mp 4515 1601 1601
intro 4595
intro 4596
mp 4517 1601 4597
intro 4598
dne 4599
refl 17
law 4601
subst 4594 17 642 4600 4602
= 4592 4580
= 1046 1224
imp 4605 89
all 4606
imp 4607 89
+ 1229 435
= 17 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
imp 4616 89
imp 1221 4617
imp 4618 89
imp 4619 89
imp 247 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 2733 2450
imp 4628 4629
imp 2449 104
imp 1372 4631
all 4632
spec 4633 5 1601
spec 4630 1 4634
= 112 639
imp 4636 89
imp 1939 4637
mp 1939 1601 1601
intro 4639
intro 4640
mp 4638 1601 4641
intro 4642
dne 4643
mp 1939 4635 4644
mp 1748 1601 1601
intro 4646
intro 4647
mp 4517 1601 4648
intro 4649
dne 4650
mp 1748 4645 4651
refl 639
law 4653
subst 4604 5 1 4652 4654
subst 4593 642 17 4603 4655
mp 4636 1601 1601
intro 4657
intro 4658
mp 4638 1601 4659
intro 4660
dne 4661
subst 2799 639 17 4656 4662
mp 2737 1601 4663
intro 4664
gen 4665
mp 4520 4591 4666
intro 4667
dne 4668
mp 37 1601 4669
intro 4670
gen 4671
mp 4468 4514 4672
intro 4673
dne 4674
intro 4675
intro 4676
gen 4677
gen 4678
intro 4679
gen 4680
mp 4422 4462 4681
mp 1017 4357 4682
intro 4683
imp 940 315
all 4685
imp 987 4686
all 4687
imp 913 315
all 4689
ind 987
spec 306 0 1601
subst 315 51 1 4454 4692
intro 4693
gen 4694
mp 4690 4691 4695
= 5 374
imp 4697 89
imp 1146 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4416 4703
spec 984 5 1601
spec 4704 1 4705
mp 940 4706 1601
subst 1762 5 975 1601 2379
= 302 369
imp 4709 89
all 4710
imp 4711 89
= 302 632
imp 4713 89
all 4714
imp 4715 89
= 302 639
imp 4717 89
all 4718
imp 4719 89
imp 315 4720
imp 4716 4721
spec 322 168 1601
spec 4722 1 4723
spec 306 17 1601
mp 4712 4724 4725
imp 1146 315
spec 4727 1 1601
mp 974 4728 1601
mp 315 4726 4729
subst 315 975 5 4708 4730
intro 4731
mp 976 1601 1601
intro 4733
intro 4734
mp 978 1601 4735
intro 4736
dne 4737
mp 976 4732 4738
intro 4739
mp 974 1601 1601
intro 4741
intro 4742
mp 978 1601 4743
intro 4744
dne 4745
mp 974 4740 4746
intro 4747
mp 979 4748 1601
mp 311 1601 4749
intro 4750
gen 4751
mp 981 4707 4752
intro 4753
dne 4754
intro 4755
gen 4756
intro 4757
gen 4758
mp 4688 4696 4759
mp 988 4684 4760
intro 4761
imp 4468 89
= 112 642
imp 4764 89
imp 1748 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
s 4592
= 7 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 5
= 112 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
imp 4784 89
all 4785
= 435 259
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 257 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
all 4796
spec 406 5 1601
spec 4797 1 4798
spec 404 112 4799
= 127 4580
imp 4801 89
imp 2733 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
spec 4805 1 1601
= 127 240
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 238 4813
imp 4814 89
= 583 259
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 257 4820
imp 4821 89
= 583 278
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 276 4827
imp 4828 89
imp 4822 4829
imp 1116 4830
all 4831
all 4832
= 169 1121
imp 4834 89
all 4835
imp 4836 89
+ 1126 17
= 127 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 4833 4846
imp 4847 89
imp 4848 89
imp 4815 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
spec 1746 17 1601
s 1637
= 232 4856
imp 4857 89
all 4858
imp 4859 89
* 1 4856
+ 4861 51
= 112 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4860 4867
imp 4868 89
* 270 127
s 4870
= 269 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 267
= 435 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
imp 818 4884
imp 944 4885
all 4886
all 4887
imp 4888 4785
imp 4889 89
imp 4890 89
imp 4869 4891
imp 4892 89
spec 4852 5 1601
mp 4869 1601 1601
= 736 1222
imp 4896 89
all 4897
imp 4898 89
= 7 455
imp 4900 89
all 4901
imp 4902 89
* 1 455
+ 4904 5
= 583 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
+ 4184 1
s 369
* 4914 435
s 4915
= 4913 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 4183
= 583 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
imp 4912 4929
imp 4899 4930
* 270 583
s 4932
= 269 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 267
= 590 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
imp 599 4946
imp 4548 4947
all 4948
spec 4949 5 1601
spec 4931 1 4950
= 1814 1022
imp 4952 89
all 4953
imp 4954 89
= 736 761
imp 4956 89
all 4957
imp 4958 89
= 2033 5
imp 4960 89
all 4961
imp 4962 89
= 736 5
imp 4964 89
all 4965
imp 4966 89
imp 4963 4967
imp 4959 4968
= 633 17
imp 4970 89
all 4971
imp 4972 89
= 633 5
imp 4974 89
all 4975
imp 4976 89
imp 108 4977
imp 4973 4978
all 4979
spec 125 6 1601
spec 4980 583 4981
spec 4969 844 4982
mp 944 4983 1601
spec 102 583 1601
mp 4955 4984 4985
mp 4361 4951 4986
mp 818 4987 1601
intro 4988
intro 4989
gen 4990
gen 4991
mp 4888 1601 4992
mp 4784 4993 1601
intro 4994
mp 4890 4895 4995
intro 4996
mp 4893 4894 4997
intro 4998
mp 4854 4855 4999
intro 5000
mp 1748 1601 5001
+ 949 1
* 4365 17
s 5004
= 5003 5005
imp 5006 89
all 5007
imp 5008 89
* 1 5005
+ 5010 948
= 112 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5009 5016
imp 5017 89
= 633 5005
imp 5019 89
all 5020
imp 5021 89
+ 5010 127
= 112 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5022 5028
imp 5029 89
* 4476 112
s 5031
= 1046 5032
imp 5033 89
all 5034
imp 5035 89
* 1 5032
+ 5037 435
= 127 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5036 5043
imp 5044 89
= 7 5032
imp 5046 89
all 5047
imp 5048 89
+ 5037 5
= 127 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5049 5055
imp 5056 89
imp 5057 2799
imp 5045 5058
* 4552 127
s 5060
= 169 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 17
= 435 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
= 7 5061
imp 5075 89
all 5076
imp 5077 89
+ 5066 5
= 435 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
imp 5086 104
imp 5074 5087
all 5088
= 169 455
imp 5090 89
all 5091
imp 5092 89
+ 4904 17
= 583 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
imp 4912 104
imp 5101 5102
all 5103
all 5104
= 590 533
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 531 5110
imp 5111 89
= 590 688
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 687 5117
imp 5118 89
imp 5119 104
imp 5112 5120
all 5121
all 5122
all 5123
spec 701 17 1601
spec 5124 5 5125
spec 5105 632 5126
spec 5089 112 5127
spec 5059 642 5128
mp 5030 5129 1601
= 1046 634
imp 5131 89
all 5132
imp 5133 89
= 1940 844
imp 5135 89
all 5136
imp 5137 89
* 844 112
s 5139
= 7 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 5
= 127 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
+ 1121 1
= 5154 5032
imp 5155 89
all 5156
imp 5157 89
+ 5037 1120
= 127 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5153 5166
imp 5138 5167
imp 4361 4885
all 5169
spec 5170 127 1601
spec 5168 1 5171
spec 92 632 1601
mp 5134 5172 5173
mp 4784 5174 1601
mp 5018 5130 5175
mp 4764 5002 5176
intro 5177
mp 4767 4808 5178
intro 5179
mp 4807 1601 5180
intro 5181
gen 5182
mp 4786 4800 5183
intro 5184
dne 5185
intro 5186
mp 928 1601 1601
intro 5188
intro 5189
mp 930 1601 5190
intro 5191
dne 5192
mp 928 5187 5193
intro 5194
mp 851 1601 1601
intro 5196
intro 5197
mp 930 1601 5198
intro 5199
dne 5200
mp 851 5195 5201
intro 5202
mp 931 1601 1601
intro 5204
intro 5205
mp 933 1601 5206
intro 5207
dne 5208
mp 931 5203 5209
intro 5210
mp 247 1601 1601
intro 5212
intro 5213
mp 933 1601 5214
intro 5215
dne 5216
mp 247 5211 5217
intro 5218
mp 934 5219 1601
mp 4770 1601 5220
intro 5221
gen 5222
mp 936 1601 5223
intro 5224
dne 5225
mp 4763 1601 5226
intro 5227
gen 5228
mp 939 1601 5229
intro 5230
dne 5231
intro 5232
gen 5233
gen 5234
mp 985 4762 5235
intro 5236
= 5 51
= 17 51
= 633 4856
imp 5240 89
all 5241
imp 5242 89
+ 4861 127
= 112 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
= 7 4856
imp 5252 89
all 5253
imp 5254 89
+ 4861 5
= 112 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 1642
imp 5251 5264
s 1603
= 169 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 17
= 127 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
= 7 5266
imp 5280 89
all 5281
imp 5282 89
+ 5271 5
= 127 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 104
imp 5279 5292
all 5293
= 583 533
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 531 5299
imp 5300 89
= 583 688
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 687 5306
imp 5307 89
imp 5308 104
imp 5301 5309
all 5310
all 5311
all 5312
spec 701 5 1601
spec 5313 1 5314
spec 699 0 5315
spec 5294 17 5316
spec 5265 51 5317
mp 901 5318 1601
mp 247 5319 1601
intro 5320
mp 901 1601 1601
intro 5322
intro 5323
mp 903 1601 5324
intro 5325
dne 5326
mp 901 5321 5327
intro 5328
mp 289 1601 1601
intro 5330
intro 5331
mp 903 1601 5332
intro 5333
dne 5334
mp 289 5329 5335
intro 5336
mp 904 1601 1601
intro 5338
intro 5339
mp 906 1601 5340
intro 5341
dne 5342
mp 904 5337 5343
intro 5344
mp 906 1601 5214
intro 5346
dne 5347
mp 247 5345 5348
intro 5349
mp 907 5350 1601
mp 5239 1601 5351
intro 5352
gen 5353
mp 909 1601 5354
intro 5355
dne 5356
mp 5238 1601 5357
intro 5358
gen 5359
mp 912 1601 5360
intro 5361
dne 5362
intro 5363
gen 5364
mp 916 5237 5365
intro 5366
imp 940 89
all 5368
imp 5369 89
imp 888 5370
all 5371
imp 913 89
all 5373
imp 5374 89
ind 888
spec 5373 51 1601
mp 301 5377 1601
intro 5378
mp 5375 5376 5379
imp 4416 89
all 5381
imp 5382 89
spec 5381 58 1601
* 634 112
s 5385
+ 5386 1
= 5387 4367
imp 5388 89
all 5389
imp 5390 89
+ 4372 5385
= 17 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 89
imp 4364 5400
imp 5401 89
imp 5402 89
imp 247 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 974 5411
spec 884 5 1601
spec 5412 1 5413
mp 843 5414 1601
mp 882 5384 5415
intro 5416
mp 5383 1601 5417
intro 5418
gen 5419
mp 887 1601 5420
intro 5421
dne 5422
intro 5423
gen 5424
mp 5372 5380 5425
mp 889 5367 5426
intro 5427
* 634 127
s 5429
+ 5430 1
= 5431 4367
imp 5432 89
all 5433
imp 5434 89
+ 4372 5429
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5443 89
imp 4364 5444
imp 5445 89
imp 5446 89
imp 247 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
* 844 435
s 5456
+ 5457 1
= 5458 4478
imp 5459 89
all 5460
imp 5461 89
+ 4483 5456
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
imp 5470 89
imp 4475 5471
imp 5472 89
imp 5473 89
imp 247 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
= 7 452
imp 5483 89
all 5484
imp 5485 89
* 1 452
+ 5487 5
= 583 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
imp 5495 266
imp 4472 5496
all 5497
all 5498
imp 5499 89
imp 5470 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 599 266
imp 4548 5508
all 5509
all 5510
imp 5511 89
imp 4567 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
* 369 17
= 794 763
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 760 5526
imp 5527 89
imp 5528 266
imp 754 5529
all 5530
all 5531
imp 5532 89
imp 750 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
all 5541
all 5542
spec 786 5 1601
spec 5543 1 5544
spec 784 369 5545
spec 5520 5521 5546
* 1022 583
s 5548
+ 5549 1
= 5550 4554
imp 5551 89
all 5552
imp 5553 89
+ 4559 5548
= 17 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5554 5560
imp 5561 89
imp 5562 89
imp 4551 5563
imp 5564 89
imp 5565 89
imp 247 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
= 169 1321
imp 5575 89
all 5576
imp 5577 89
imp 5578 286
all 5579
all 5580
* 1222 590
s 5582
+ 5583 1
s 1222
* 5585 5
s 5586
= 5584 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 5582
= 17 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
imp 5600 89
imp 5581 5601
imp 5602 89
imp 5603 89
imp 247 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
= 112 240
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 238 5617
imp 5618 89
= 435 278
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 276 5624
imp 5625 89
imp 4793 5626
imp 4548 5627
all 5628
all 5629
= 112 5555
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5554 5635
imp 5636 89
imp 5637 89
imp 5630 5638
imp 5639 89
imp 5640 89
imp 5619 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
spec 5610 5 1601
spec 5644 1 1601
= 232 5266
imp 5649 89
all 5650
imp 5651 89
+ 5271 51
= 127 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5652 5658
imp 5659 89
= 302 844
imp 5661 89
all 5662
imp 5663 89
= 302 1022
imp 5665 89
all 5666
imp 5667 89
s 1613
= 7 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 5
= 435 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
imp 5682 5263
imp 5668 5683
spec 5498 0 1601
spec 5684 51 5685
spec 306 435 1601
mp 5664 5686 5687
mp 5660 5688 1601
mp 247 1601 5689
= 5 590
imp 5691 89
* 270 435
s 5693
= 269 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 267
= 583 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
+ 270 1
= 5708 1222
imp 5709 89
all 5710
imp 5711 89
+ 4914 1
= 5713 1187
imp 5714 89
all 5715
imp 5716 89
* 4914 583
s 5718
= 7 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 5
= 590 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
* 4914 127
s 5733
= 7 5734
imp 5735 89
all 5736
imp 5737 89
* 1 5734
+ 5739 5
= 435 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
imp 5732 5747
imp 5717 5748
imp 770 5495
imp 5578 5750
all 5751
spec 5752 6 1601
spec 5749 58 5753
= 5713 6
imp 5755 89
all 5756
imp 5757 89
imp 4967 5758
spec 175 6 1601
spec 5759 590 5760
mp 1116 5761 1601
mp 5712 5754 5762
= 736 794
imp 5764 89
all 5765
imp 5766 89
* 369 583
s 5768
= 7 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 5
= 590 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
= 4913 5719
imp 5783 89
all 5784
imp 5785 89
+ 5724 4183
= 590 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5786 5792
imp 5793 89
imp 5782 5794
imp 5767 5795
* 270 590
s 5797
= 269 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 267
= 761 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
imp 770 5811
imp 1218 5812
all 5813
spec 5814 5 1601
spec 5796 1 5815
mp 1116 5816 1601
all 5752
= 169 1514
imp 5819 89
all 5820
imp 5821 89
imp 5822 804
all 5823
all 5824
= 736 1187
imp 5826 89
all 5827
imp 5828 89
imp 695 5782
imp 5829 5830
imp 5825 5831
= 169 1085
imp 5833 89
all 5834
imp 5835 89
* 168 794
s 5837
= 7 5838
imp 5839 89
all 5840
imp 5841 89
* 1 5838
+ 5843 5
= 1036 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5842 5849
imp 5850 89
imp 5851 770
imp 5836 5852
all 5853
all 5854
imp 5495 770
imp 5578 5856
imp 5855 5857
all 5858
* 168 1036
s 5860
= 7 5861
imp 5862 89
all 5863
imp 5864 89
* 1 5861
+ 5866 5
= 1179 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
imp 5874 803
imp 582 5875
all 5876
all 5877
imp 599 803
imp 811 5879
imp 5878 5880
all 5881
all 5882
* 168 1179
s 5884
= 7 5885
imp 5886 89
all 5887
imp 5888 89
* 1 5885
+ 5890 5
= 1084 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5889 5896
imp 5897 89
= 1036 592
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 589 5903
imp 5904 89
imp 5898 5905
imp 582 5906
all 5907
all 5908
= 761 714
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 712 5914
imp 5915 89
imp 5916 5851
imp 811 5917
imp 5909 5918
all 5919
all 5920
all 5921
* 168 1084
s 5923
= 7 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 5
= 1047 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 599
imp 582 5938
all 5939
all 5940
imp 818 5874
imp 811 5942
imp 5941 5943
all 5944
all 5945
all 5946
all 5947
= 1076 796
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 793 5953
imp 5954 89
imp 5955 599
imp 582 5956
all 5957
all 5958
= 1084 592
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 589 5964
imp 5965 89
imp 818 5966
imp 811 5967
imp 5959 5968
all 5969
all 5970
all 5971
all 5972
all 5973
spec 827 435 1601
spec 5974 127 5975
spec 5948 112 5976
spec 5922 17 5977
spec 5883 1022 5978
spec 5859 5 5979
spec 5832 1 5980
mp 5818 5981 1601
mp 4472 5982 1601
mp 266 5983 1601
mp 5495 5817 5984
mp 5707 5763 5985
intro 5986
= 25 761
imp 5988 89
all 5989
imp 5990 89
imp 2450 89
imp 5992 4967
imp 121 5993
spec 210 5 1601
spec 5994 590 5995
= 736 6
imp 5997 89
all 5998
imp 5999 89
imp 6000 121
spec 338 5 1601
spec 6001 590 6002
mp 4472 6003 1601
mp 5991 5996 6004
mp 5692 6005 1601
mp 1116 5987 6006
mp 285 1601 6007
intro 6008
* 6 17
s 6010
+ 6011 1
s 6
* 6013 127
s 6014
= 6012 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 6010
= 435 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
subst 1762 5 590 1601 2379
+ 1189 1
s 1187
* 6031 127
s 6032
= 6030 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 1188
= 435 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
* 1222 112
s 6047
= 7 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 5
= 127 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
= 1023 6048
imp 6062 89
all 6063
imp 6064 89
+ 6053 590
= 127 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
* 1187 127
s 6074
= 1808 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 761
= 435 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
= 7 6075
imp 6089 89
all 6090
imp 6091 89
+ 6080 5
= 435 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6092 6098
imp 6099 89
imp 6100 3968
imp 6088 6101
* 1321 435
s 6103
= 169 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 17
= 583 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
= 7 6104
imp 6118 89
all 6119
imp 6120 89
+ 6109 5
= 583 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 104
imp 6117 6130
all 6131
= 169 5769
imp 6133 89
all 6134
imp 6135 89
+ 5774 17
= 590 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 5782 104
imp 6144 6145
all 6146
all 6147
= 761 533
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 531 6153
imp 6154 89
= 761 688
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 687 6160
imp 6161 89
imp 6162 104
imp 6155 6163
all 6164
all 6165
all 6166
spec 701 112 1601
spec 6167 17 6168
spec 6148 590 6169
spec 6132 583 6170
spec 6102 1 6171
* 1222 435
s 6173
= 1023 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 590
= 583 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
= 1808 1222
imp 6188 89
all 6189
imp 6190 89
= 2027 1187
imp 6192 89
all 6193
imp 6194 89
* 1187 583
s 6196
= 7 6197
imp 6198 89
all 6199
imp 6200 89
* 1 6197
+ 6202 5
= 590 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6201 6208
imp 6209 89
imp 6210 6100
imp 6195 6211
spec 5752 590 1601
spec 6212 583 6213
spec 92 1022 1601
mp 6191 6214 6215
mp 6187 6216 1601
mp 6073 6172 6217
= 169 496
imp 6219 89
all 6220
imp 6221 89
* 1 496
+ 6223 17
= 435 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6222 6229
imp 6230 89
subst 6231 5 590 1601 1601
mp 6061 6218 6232
subst 6046 583 1 6233 1601
subst 6028 590 5 6029 6234
mp 285 1601 6235
intro 6236
mp 5692 6009 6237
intro 6238
dne 6239
intro 6240
intro 6241
gen 6242
gen 6243
mp 4475 1601 6244
mp 5470 6245 1601
intro 6246
mp 5473 5690 6247
intro 6248
mp 5476 5648 6249
intro 6250
mp 5646 5647 6251
intro 6252
intro 6253
mp 5499 1601 1601
intro 6255
intro 6256
mp 5501 1601 6257
intro 6258
dne 6259
mp 5499 6254 6260
intro 6261
mp 5470 1601 1601
intro 6263
intro 6264
mp 5501 1601 6265
intro 6266
dne 6267
mp 5470 6262 6268
intro 6269
mp 5502 6270 1601
mp 5612 1601 6271
intro 6272
gen 6273
mp 5504 1601 6274
intro 6275
dne 6276
mp 5574 1601 6277
intro 6278
gen 6279
mp 5507 5547 6280
intro 6281
dne 6282
intro 6283
mp 750 1601 1601
intro 6285
intro 6286
mp 833 1601 6287
intro 6288
dne 6289
mp 750 6284 6290
intro 6291
mp 831 1601 1601
intro 6293
intro 6294
mp 833 1601 6295
intro 6296
dne 6297
mp 831 6292 6298
intro 6299
mp 834 1601 1601
intro 6301
intro 6302
mp 836 1601 6303
intro 6304
dne 6305
mp 834 6300 6306
intro 6307
mp 836 1601 5214
intro 6309
dne 6310
mp 247 6308 6311
intro 6312
mp 837 6313 1601
mp 5482 1601 6314
intro 6315
gen 6316
mp 839 1601 6317
intro 6318
dne 6319
mp 5455 1601 6320
intro 6321
gen 6322
mp 842 1601 6323
intro 6324
dne 6325
intro 6326
gen 6327
gen 6328
mp 885 5428 6329
intro 6330
* 369 590
s 6332
= 7 6333
imp 6334 89
all 6335
imp 6336 89
* 1 6333
+ 6338 5
= 761 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6337 6344
imp 6345 89
imp 6346 89
all 6347
imp 803 89
all 6349
imp 6350 89
= 1036 259
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 257 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
all 6361
spec 406 583 1601
spec 6362 435 6363
spec 6351 5 6364
= 169 6333
imp 6366 89
all 6367
imp 6368 89
+ 6338 17
= 761 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
* 632 761
s 6378
= 7 6379
imp 6380 89
all 6381
imp 6382 89
* 1 6379
+ 6384 5
= 794 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
* 632 583
s 6393
= 169 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 17
= 590 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
= 7 6394
imp 6408 89
all 6409
imp 6410 89
+ 6399 5
= 590 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6411 6417
imp 6418 89
imp 6419 104
imp 6407 6420
* 634 590
s 6422
= 169 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 17
= 761 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
= 7 6423
imp 6437 89
all 6438
imp 6439 89
+ 6428 5
= 761 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 104
imp 6436 6449
all 6450
* 369 761
s 6452
= 169 6453
imp 6454 89
all 6455
imp 6456 89
* 1 6453
+ 6458 17
= 794 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6457 6464
imp 6465 89
= 7 6453
imp 6467 89
all 6468
imp 6469 89
+ 6458 5
= 794 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
imp 6478 104
imp 6466 6479
all 6480
all 6481
= 1036 533
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 531 6487
imp 6488 89
= 1036 688
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 687 6494
imp 6495 89
imp 6496 104
imp 6489 6497
all 6498
all 6499
all 6500
spec 701 435 1601
spec 6501 127 6502
spec 6482 17 6503
spec 6451 1 6504
spec 6421 5 6505
= 736 127
imp 6507 89
all 6508
imp 6509 89
= 633 435
imp 6511 89
all 6512
imp 6513 89
imp 6392 6419
imp 6514 6515
imp 754 5852
all 6517
spec 6518 17 1601
spec 6516 1 6519
mp 6510 6520 1601
mp 6346 6521 1601
mp 4912 6506 6522
mp 5101 6523 1601
subst 6392 1 5 6524 1601
mp 6377 1601 6525
intro 6526
gen 6527
mp 6348 6365 6528
intro 6529
dne 6530
intro 6531
intro 6532
intro 6533
gen 6534
gen 6535
gen 6536
gen 6537
gen 6538
gen 6539
gen 6540
mp 828 6331 6541
intro 6542
imp 434 354
imp 315 6544
all 6545
+ 435 17
+ 6547 1
= 6548 5
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
imp 6555 89
imp 315 6556
imp 6557 89
imp 6558 89
all 6559
+ 1312 1
= 6561 5
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 357 6566
imp 6567 89
imp 6568 89
imp 315 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
spec 367 113 1601
spec 6574 5 6575
imp 803 266
imp 944 6577
all 6578
all 6579
imp 6580 89
imp 1000 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 770 721
imp 754 6590
all 6591
all 6592
imp 6593 89
all 6594
imp 2705 354
imp 315 6596
all 6597
= 1030 5
imp 6599 89
all 6600
imp 6601 89
imp 803 721
imp 944 6603
all 6604
all 6605
imp 6606 89
all 6607
imp 6608 89
imp 6602 6609
imp 6598 6610
imp 315 6611
= 1814 5
imp 6613 89
all 6614
imp 6615 89
imp 5851 721
imp 582 6617
all 6618
all 6619
imp 6620 89
all 6621
imp 6622 89
imp 6616 6623
imp 357 6624
imp 315 6625
all 6626
= 1179 592
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 589 6632
imp 6633 89
imp 6634 721
imp 582 6635
all 6636
all 6637
imp 6638 89
all 6639
imp 6640 89
imp 4963 6641
imp 357 6642
imp 315 6643
all 6644
all 6645
spec 734 127 1601
spec 6646 112 6647
spec 6627 17 6648
spec 6612 1 6649
mp 315 6650 1601
mp 6546 6651 1601
= 1625 6547
imp 6653 89
all 6654
imp 6655 89
= 1030 1312
imp 6657 89
all 6658
imp 6659 89
imp 6565 6602
imp 6660 6661
= 1814 17
imp 6663 89
all 6664
imp 6665 89
imp 108 6616
imp 6666 6667
all 6668
+ 127 5
spec 125 127 1601
spec 6669 6670 6671
spec 6662 1 6672
= 6670 6670
spec 6654 5 1601
refl 6670
law 6676
mp 6674 6675 6677
intro 6678
mp 6656 6673 6679
mp 6552 6680 1601
mp 1633 6652 6681
= 1046 1121
imp 6683 89
all 6684
imp 6685 89
+ 1126 435
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
imp 5851 266
imp 1116 6695
all 6696
all 6697
imp 6698 89
imp 6694 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
= 633 5386
imp 6708 89
all 6709
imp 6710 89
* 1 5386
+ 6712 127
= 5 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
= 127 5488
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 5486 6725
imp 6726 89
= 112 5488
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 5486 6732
imp 6733 89
imp 6727 6734
imp 944 6735
all 6736
all 6737
imp 6738 89
imp 6720 6739
imp 6740 89
imp 6741 89
all 6742
imp 2705 487
imp 315 6744
all 6745
= 8 583
imp 6747 89
all 6748
imp 6749 89
imp 6750 568
imp 315 6751
all 6752
* 844 127
s 6754
= 169 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 17
= 5 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
= 435 592
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 589 6773
imp 6774 89
imp 6775 606
imp 1116 6776
all 6777
all 6778
imp 6779 89
imp 6768 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 350 6785
imp 6753 6786
imp 564 6787
imp 350 439
imp 315 6789
all 6790
= 5 5094
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 5093 6796
imp 6797 89
= 583 763
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 760 6803
imp 6804 89
= 112 763
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 760 6810
imp 6811 89
imp 6805 6812
imp 582 6813
all 6814
all 6815
imp 6816 89
imp 6798 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 434 6822
imp 6791 6823
imp 430 6824
all 6825
spec 622 1 1601
spec 621 5 6827
spec 6826 112 6828
spec 6788 17 6829
mp 311 6830 1601
mp 6746 6831 1601
= 6561 17
imp 6833 89
all 6834
imp 6835 89
= 113 1312
imp 6837 89
all 6838
imp 6839 89
= 128 2910
imp 6841 89
all 6842
imp 6843 89
+ 2910 1
= 6845 5
imp 6846 89
all 6847
imp 6848 89
imp 6849 706
imp 6844 6850
spec 1636 6547 1638
spec 6851 5 6852
+ 17 435
= 6854 6547
spec 6838 435 1601
+ 1 112
= 113 6857
spec 15 17 1601
spec 6858 435 6859
mp 6855 6856 6860
intro 6861
mp 6840 6853 6862
mp 6836 6863 1601
mp 117 6832 6864
= 1940 1723
imp 6866 89
all 6867
imp 6868 89
+ 1728 583
= 17 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 5874 266
imp 1718 6878
all 6879
all 6880
imp 6881 89
imp 6877 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
spec 6888 1 1601
imp 803 6734
imp 944 6892
all 6893
all 6894
imp 6895 89
imp 6720 6896
imp 6897 89
spec 6702 17 1601
mp 6720 1601 1601
= 435 5775
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 5773 6905
imp 6906 89
= 127 5775
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 5773 6912
imp 6913 89
imp 6907 6914
imp 4959 6915
= 435 763
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 760 6921
imp 6922 89
imp 6805 6923
imp 1718 6924
all 6925
spec 6926 5 1601
spec 6916 1 6927
mp 944 6928 1601
* 369 794
s 6930
= 7 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 5
= 1036 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
imp 6944 6907
imp 4959 6945
imp 5874 6805
imp 1718 6947
all 6948
spec 6949 5 1601
spec 6946 1 6950
mp 944 6951 1601
mp 803 6952 1601
mp 6727 6929 6953
intro 6954
intro 6955
gen 6956
gen 6957
mp 6895 6900 6958
intro 6959
mp 6898 6899 6960
intro 6961
mp 6704 6891 6962
intro 6963
intro 6964
mp 6738 1601 1601
intro 6966
intro 6967
mp 6740 1601 6968
intro 6969
dne 6970
mp 6738 6965 6971
intro 6972
intro 6900
intro 6974
mp 6740 1601 6975
intro 6976
dne 6977
mp 6720 6973 6978
intro 6979
mp 6741 6980 1601
mp 6890 1601 6981
intro 6982
gen 6983
mp 6743 6865 6984
intro 6985
dne 6986
mp 6707 1601 6987
intro 6988
gen 6989
mp 6595 6682 6990
intro 6991
dne 6992
intro 6993
mp 6552 1601 1601
intro 6995
intro 6996
mp 6554 1601 6997
intro 6998
dne 6999
mp 6552 6994 7000
intro 7001
mp 6546 1601 1601
intro 7003
intro 7004
mp 6554 1601 7005
intro 7006
dne 7007
mp 6546 7002 7008
intro 7009
mp 6555 1601 1601
intro 7011
intro 7012
mp 6557 1601 7013
intro 7014
dne 7015
mp 6555 7010 7016
intro 7017
mp 315 1601 1601
intro 7019
intro 7020
mp 6557 1601 7021
intro 7022
dne 7023
mp 315 7018 7024
intro 7025
mp 6558 7026 1601
mp 6589 1601 7027
intro 7028
gen 7029
mp 6560 6576 7030
intro 7031
dne 7032
gen 7033
gen 7034
gen 7035
gen 7036
mp 787 6543 7037
intro 7038
= 169 127
imp 7040 89
all 7041
imp 7042 89
imp 770 6734
imp 7043 7044
all 7045
all 7046
imp 7047 89
all 7048
imp 7049 89
imp 350 7050
all 7051
= 25 17
imp 7053 89
all 7054
imp 7055 89
spec 7051 5 1601
spec 92 5 1601
mp 7056 7057 7058
intro 7059
= 169 632
imp 7061 89
all 7062
imp 7063 89
imp 7064 7044
all 7065
all 7066
imp 7067 89
all 7068
imp 7069 89
imp 494 7070
imp 7051 7071
all 7072
= 2 17
imp 7074 89
all 7075
imp 7076 89
imp 251 722
all 7078
all 7079
imp 7080 89
all 7081
imp 7082 89
imp 7077 7083
ind 7051
= 0 259
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 257 7090
imp 7091 89
imp 5495 7092
imp 251 7093
all 7094
all 7095
spec 7081 0 1601
= 169 17
imp 7098 89
all 7099
imp 7100 89
spec 181 5 1601
= 736 0
imp 7103 89
all 7104
imp 7105 89
imp 97 4967
imp 7106 7107
spec 4980 0 4981
spec 7108 5 7109
mp 251 7110 1601
spec 97 5 1601
mp 7077 7111 7112
mp 7101 7102 7113
intro 7114
dne 7115
intro 7116
intro 7117
gen 7118
gen 7119
mp 7096 7097 7120
intro 7121
intro 7122
mp 7084 7085 7123
mp 350 1601 1601
= 169 634
imp 7126 89
all 7127
imp 7128 89
imp 803 606
imp 7129 7130
all 7131
all 7132
imp 7133 89
all 7134
imp 7135 89
imp 5782 89
all 7137
imp 770 89
all 7139
imp 7140 89
= 794 259
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 257 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
all 7151
spec 406 435 1601
spec 7152 127 7153
spec 7141 5 7154
imp 5851 6812
imp 848 7156
all 7157
all 7158
imp 7159 89
all 7160
imp 7161 89
* 632 435
s 7163
= 169 7164
imp 7165 89
all 7166
imp 7167 89
* 1 7164
+ 7169 17
= 5 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7168 7175
imp 7176 89
imp 6923 6812
imp 754 7178
all 7179
all 7180
imp 7181 89
imp 7177 7182
imp 7183 89
imp 7184 89
all 7185
= 302 435
imp 7187 89
all 7188
imp 7189 89
= 59 583
imp 7191 89
all 7192
imp 7193 89
imp 2705 7194
imp 315 7195
all 7196
* 634 583
s 7198
= 169 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 17
= 5 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
= 583 796
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 793 7217
imp 7218 89
= 112 796
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 793 7224
imp 7225 89
imp 7219 7226
imp 944 7227
all 7228
all 7229
imp 7230 89
imp 7212 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 2705 7236
imp 7197 7237
imp 7190 7238
= 302 583
imp 7240 89
all 7241
imp 7242 89
= 59 590
imp 7244 89
all 7245
imp 7246 89
imp 350 7247
imp 315 7248
all 7249
= 5 6370
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 6369 7255
imp 7256 89
= 590 5844
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 5842 7262
imp 7263 89
= 112 5844
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 5842 7269
imp 7270 89
imp 7264 7271
imp 582 7272
all 7273
all 7274
imp 7275 89
imp 7257 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 6750 7281
imp 7250 7282
imp 7243 7283
all 7284
= 761 592
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 589 7290
imp 7291 89
imp 7292 606
imp 582 7293
all 7294
all 7295
imp 7296 89
imp 578 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 350 7302
imp 571 7303
imp 564 7304
all 7305
all 7306
spec 622 5 1601
spec 7307 112 7308
spec 7285 17 7309
spec 7239 1 7310
mp 430 7311 1601
= 8 590
imp 7313 89
all 7314
imp 7315 89
imp 7316 7194
imp 315 7317
spec 7318 1 1601
mp 315 7319 1601
= 128 583
imp 7321 89
all 7322
imp 7323 89
= 25 435
imp 7325 89
all 7326
imp 7327 89
imp 1633 108
imp 7328 7329
spec 125 1 1601
spec 124 112 7331
spec 7330 435 7332
mp 434 7333 1601
mp 7324 7334 1601
mp 6750 7320 7335
intro 7336
intro 7337
gen 7338
mp 442 7312 7339
= 1814 127
imp 7341 89
all 7342
imp 7343 89
imp 4963 108
imp 5991 7345
spec 124 583 7331
spec 7346 112 7347
* 632 590
s 7349
= 7 7350
imp 7351 89
all 7352
imp 7353 89
* 1 7350
+ 7355 5
= 761 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7354 7361
imp 7362 89
= 8 761
imp 7364 89
all 7365
imp 7366 89
imp 7363 7367
= 8 794
imp 7369 89
all 7370
imp 7371 89
imp 803 7372
all 7373
= 8 1036
imp 7375 89
all 7376
imp 7377 89
imp 6358 7378
all 7379
all 7380
spec 627 583 1601
spec 7381 435 7382
spec 7374 17 7383
spec 7368 1 7384
mp 5782 7385 1601
mp 7316 7348 7386
mp 7344 7387 1601
mp 434 7340 7388
imp 5874 7226
imp 4361 7390
all 7391
all 7392
imp 7393 89
all 7394
imp 7395 89
spec 7394 1 1601
= 5 435
imp 7398 89
= 736 590
imp 7400 89
all 7401
imp 7402 89
= 583 6471
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 6470 7408
imp 7409 89
= 127 6471
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 6470 7415
imp 7416 89
imp 7410 7417
imp 7403 7418
= 435 5844
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 5842 7424
imp 7425 89
imp 7264 7426
imp 1116 7427
all 7428
spec 7429 5 1601
spec 7419 1 7430
mp 754 7431 1601
* 369 1036
s 7433
= 7 7434
imp 7435 89
all 7436
imp 7437 89
* 1 7434
+ 7439 5
= 1179 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7438 7445
imp 7446 89
imp 7447 7410
imp 7403 7448
imp 5898 7264
imp 1116 7450
all 7451
spec 7452 5 1601
spec 7449 1 7453
mp 754 7454 1601
mp 5851 7455 1601
mp 6923 7432 7456
intro 7457
spec 5994 435 5995
spec 6001 435 6002
mp 848 7460 1601
mp 3812 7459 7461
mp 7399 7462 1601
mp 754 7458 7463
mp 6812 1601 7464
intro 7465
* 6 761
s 7467
= 169 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 17
= 127 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
subst 1762 5 435 1601 2379
* 844 794
s 7483
= 7 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 5
= 1036 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
* 1022 761
s 7498
= 7 7499
imp 7500 89
all 7501
imp 7502 89
* 1 7499
+ 7504 5
= 127 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 7503 7510
imp 7511 89
= 633 7484
imp 7513 89
all 7514
imp 7515 89
+ 7489 127
= 1036 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
* 1022 1036
s 7525
= 1046 7526
imp 7527 89
all 7528
imp 7529 89
* 1 7526
+ 7531 435
= 1179 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7530 7537
imp 7538 89
= 7 7526
imp 7540 89
all 7541
imp 7542 89
+ 7531 5
= 1179 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7543 7549
imp 7550 89
imp 7551 2799
imp 7539 7552
* 1222 1179
s 7554
= 169 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 17
= 1084 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
= 7 7555
imp 7569 89
all 7570
imp 7571 89
+ 7560 5
= 1084 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
imp 7580 104
imp 7568 7581
all 7582
* 369 1084
s 7584
= 169 7585
imp 7586 89
all 7587
imp 7588 89
* 1 7585
+ 7590 17
= 1047 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7589 7596
imp 7597 89
= 7 7585
imp 7599 89
all 7600
imp 7601 89
+ 7590 5
= 1047 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7602 7608
imp 7609 89
imp 7610 104
imp 7598 7611
all 7612
all 7613
= 1076 533
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 531 7619
imp 7620 89
= 1076 688
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 687 7626
imp 7627 89
imp 7628 104
imp 7621 7629
all 7630
all 7631
all 7632
spec 701 794 1601
spec 7633 761 7634
spec 7614 435 7635
spec 7583 112 7636
spec 7553 1 7637
mp 7524 7638 1601
mp 7497 7639 1601
subst 7512 112 1 7640 1601
intro 7641
* 6 1036
s 7643
= 169 7644
imp 7645 89
all 7646
imp 7647 89
* 1 7644
+ 7649 17
= 1179 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7648 7655
imp 7656 89
subst 4009 435 5 7482 4070
subst 7657 5 435 7658 1601
mp 7497 7642 7659
subst 7481 435 5 7482 7660
mp 6812 1601 7661
intro 7662
mp 7399 7466 7663
intro 7664
dne 7665
intro 7666
intro 7667
gen 7668
gen 7669
mp 7159 7397 7670
intro 7671
intro 7672
mp 7181 1601 1601
intro 7674
intro 7675
mp 7183 1601 7676
intro 7677
dne 7678
mp 7181 7673 7679
intro 7680
mp 7177 1601 1601
intro 7682
intro 7683
mp 7183 1601 7684
intro 7685
dne 7686
mp 7177 7681 7687
intro 7688
mp 7184 7689 1601
mp 7396 1601 7690
intro 7691
gen 7692
mp 7186 7389 7693
intro 7694
dne 7695
mp 7162 1601 7696
intro 7697
gen 7698
mp 7138 7155 7699
intro 7700
dne 7701
mp 7136 1601 7702
intro 7703
gen 7704
mp 7049 7125 7705
intro 7706
dne 7707
intro 7708
= 25 168
imp 7710 89
all 7711
imp 7712 89
imp 186 108
imp 7713 7714
spec 124 193 7331
spec 7715 17 7716
spec 102 1 1601
mp 102 7717 7718
mp 494 7719 1601
mp 350 7709 7720
intro 7721
intro 7722
gen 7723
mp 7073 7124 7724
mp 7052 7060 7725
intro 7726
intro 7727
intro 7728
gen 7729
gen 7730
gen 7731
gen 7732
mp 735 7039 7733
intro 7734
+ 541 5
= 7736 435
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 687 7741
imp 7742 89
+ 541 17
= 7744 435
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 531 7749
imp 7750 89
= 736 7164
imp 7752 89
all 7753
imp 7754 89
* 7164 1
+ 7756 112
= 7757 583
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
= 7 7164
imp 7765 89
all 7766
imp 7767 89
+ 7756 5
= 7769 583
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
imp 7776 2450
imp 7764 7777
* 7199 1
+ 7779 17
= 7780 590
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7203 7785
imp 7786 89
= 7 7199
imp 7788 89
all 7789
imp 7790 89
+ 7779 5
= 7792 590
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7791 7797
imp 7798 89
imp 7799 104
imp 7787 7800
all 7801
= 658 761
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 657 7807
imp 7808 89
= 375 761
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 373 7814
imp 7815 89
imp 7816 104
imp 7809 7817
all 7818
all 7819
spec 677 127 1601
spec 7820 252 7821
spec 7802 5 7822
spec 7778 1 7823
+ 7169 5
= 583 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7768 7830
imp 7831 89
imp 7832 7776
* 585 1
+ 7834 5
= 7835 590
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 589 7840
imp 7841 89
imp 599 7842
all 7843
= 761 259
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 257 7849
imp 7850 89
= 389 761
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 257 7856
imp 7857 89
imp 7851 7858
all 7859
all 7860
spec 682 127 1601
spec 7861 112 7862
spec 7844 17 7863
spec 7833 5 7864
mp 540 7865 1601
mp 7751 7824 7866
spec 7833 1 7864
mp 695 7868 1601
mp 7743 7867 7869
intro 7870
intro 7871
gen 7872
gen 7873
gen 7874
gen 7875
gen 7876
mp 702 7735 7877
intro 7878
mp 257 1601 1601
intro 7880
intro 7881
mp 265 1601 7882
intro 7883
dne 7884
mp 257 1601 7885
mp 263 1601 1601
intro 7887
intro 7888
mp 265 1601 7889
intro 7890
dne 7891
spec 7746 1 1601
* 499 5
+ 7894 17
= 7895 1
subst 4074 127 259 1601 4237
= 7895 42
= 541 532
spec 66 253 1601
spec 7899 1 7900
refl 389
law 7902
subst 7898 388 258 7901 7903
subst 7896 259 127 7897 7904
mp 390 7893 7905
intro 7906
mp 7748 1601 7907
intro 7908
gen 7909
mp 262 7892 7910
intro 7911
dne 7912
mp 393 7886 7913
intro 7914
intro 7915
gen 7916
gen 7917
gen 7918
gen 7919
mp 683 7879 7920
intro 7921
imp 644 89
all 7923
+ 639 17
= 640 7925
= 4212 6857
imp 7927 2738
spec 4221 17 4222
spec 7928 639 7929
+ 4592 127
= 7931 1
+ 4580 112
+ 4592 112
= 7933 7934
imp 350 2450
imp 121 7936
spec 214 5 1601
spec 7937 1 7938
= 736 634
imp 7940 89
all 7941
imp 7942 89
= 633 844
imp 7944 89
all 7945
imp 7946 89
+ 948 112
= 7948 583
+ 4580 127
= 7950 583
imp 7951 204
imp 7949 7952
imp 7947 7953
= 1046 1022
imp 7955 89
all 7956
imp 7957 89
+ 1120 127
= 7959 590
* 844 1
+ 7961 435
= 7962 590
imp 7963 204
imp 7960 7964
imp 7958 7965
all 7966
= 1940 1222
imp 7968 89
all 7969
imp 7970 89
+ 1722 435
= 7972 761
* 1022 1
+ 7974 17
= 7975 761
imp 7976 204
imp 7973 7977
imp 7971 7978
all 7979
all 7980
= 633 1187
imp 7982 89
all 7983
imp 7984 89
+ 1223 112
= 7986 794
* 1222 1
+ 7988 17
= 7989 794
imp 7990 204
imp 7987 7991
imp 7985 7992
all 7993
all 7994
all 7995
= 640 1036
= 643 1036
imp 7998 204
imp 7997 7999
imp 638 8000
all 8001
all 8002
all 8003
all 8004
spec 652 435 1601
spec 8005 127 8006
spec 7996 17 8007
spec 7981 112 8008
spec 7967 1 8009
spec 7954 5 8010
mp 7943 8011 1601
mp 644 8012 1601
mp 641 8013 1601
mp 108 7939 8014
= 1046 844
imp 8016 89
all 8017
imp 8018 89
= 7931 583
= 7933 583
imp 8021 350
imp 8020 8022
imp 8019 8023
= 1940 1022
imp 8025 89
all 8026
imp 8027 89
+ 1120 435
= 8029 590
+ 7961 127
= 8031 590
imp 8032 204
imp 8030 8033
imp 8028 8034
all 8035
= 1023 1222
imp 8037 89
all 8038
imp 8039 89
+ 1722 583
= 8041 761
imp 8042 7977
imp 8040 8043
all 8044
all 8045
spec 7996 112 8007
spec 8046 17 8047
spec 8036 5 8048
spec 8024 1 8049
mp 638 8050 1601
mp 641 8051 1601
mp 644 8052 1601
mp 204 8015 8053
subst 1762 5 1 8054 2379
subst 2488 1 5 8055 2633
refl 7925
law 8057
subst 7935 5 1 8056 8058
= 1 7948
refl 643
law 8061
subst 8060 643 435 1601 8062
subst 4058 643 7925 8059 8063
subst 7932 435 7925 8064 1601
mp 7926 7930 8065
mp 2737 1601 8066
intro 8067
gen 8068
mp 7924 1601 8069
intro 8070
dne 8071
mp 37 1601 8072
intro 8073
gen 8074
mp 661 1601 8075
intro 8076
dne 8077
intro 8078
mp 669 1601 1601
intro 8080
intro 8081
mp 671 1601 8082
intro 8083
dne 8084
mp 669 8079 8085
intro 8086
mp 373 1601 1601
intro 8088
intro 8089
mp 671 1601 8090
intro 8091
dne 8092
mp 373 8087 8093
intro 8094
mp 672 8095 1601
intro 8096
mp 662 1601 1601
intro 8098
intro 8099
mp 664 1601 8100
intro 8101
dne 8102
mp 662 8097 8103
intro 8104
mp 657 1601 1601
intro 8106
intro 8107
mp 664 1601 8108
intro 8109
dne 8110
mp 657 8105 8111
intro 8112
mp 665 8113 1601
intro 8114
intro 8115
gen 8116
gen 8117
gen 8118
gen 8119
mp 678 7922 8120
intro 8121
s 7931
+ 8123 1
= 8124 7931
imp 8125 89
all 8126
imp 8127 89
spec 181 640 1601
+ 7948 1
= 8130 7931
imp 8131 89
all 8132
imp 8133 89
= 8124 7948
imp 8135 89
all 8136
imp 8137 89
+ 5139 435
s 8139
+ 8140 1
* 844 17
+ 8142 127
= 8141 8143
imp 8144 89
all 8145
imp 8146 89
+ 8143 1
= 8148 5
imp 8149 89
all 8150
imp 8151 89
= 8141 5
imp 8153 89
all 8154
imp 8155 89
imp 8152 8156
imp 8147 8157
* 1022 127
+ 8159 583
s 8160
+ 8161 1
= 8162 17
imp 8163 89
all 8164
imp 8165 89
= 8162 5
imp 8167 89
all 8168
imp 8169 89
imp 108 8170
imp 8166 8171
all 8172
s 640
spec 125 8174 1601
spec 8173 643 8175
spec 8158 640 8176
+ 4592 634
+ 8178 1
= 8179 7948
imp 8180 89
all 8181
imp 8182 89
= 8124 8178
imp 8184 89
all 8185
imp 8186 89
+ 5139 844
= 8141 8188
imp 8189 89
all 8190
imp 8191 89
+ 8188 1
= 8193 5
imp 8194 89
all 8195
imp 8196 89
imp 8197 8156
imp 8192 8198
+ 639 632
spec 8173 8200 8175
spec 8199 643 8201
+ 4592 632
+ 8203 1
= 8204 8178
imp 8205 89
all 8206
imp 8207 89
= 8124 8203
imp 8209 89
all 8210
imp 8211 89
+ 5139 634
= 8141 8213
imp 8214 89
all 8215
imp 8216 89
+ 8213 1
= 8218 5
imp 8219 89
all 8220
imp 8221 89
imp 8222 8156
imp 8217 8223
+ 639 369
spec 8173 8225 8175
spec 8224 8200 8226
= 8174 8225
= 8123 1
imp 8229 8156
spec 110 8174 1601
spec 8230 8225 8231
= 1 8203
addS 639 112
law 8234
refl 8225
law 8236
subst 8233 8225 8174 8235 8237
mp 8228 8232 8238
mp 8212 8227 8239
+ 4592 1
= 8241 4592
imp 8242 89
all 8243
imp 8244 89
+ 5139 1
= 8246 5139
imp 8247 89
all 8248
imp 8249 89
+ 5139 5
= 8218 8251
imp 8252 89
all 8253
imp 8254 89
imp 2700 8255
imp 8250 8256
+ 8159 1
= 8258 8159
imp 8259 89
all 8260
imp 8261 89
+ 8159 17
+ 8263 1
+ 8159 5
= 8264 8265
imp 8266 89
all 8267
imp 8268 89
imp 108 8269
imp 8262 8270
all 8271
+ 6173 1
= 8273 112
imp 8274 89
all 8275
imp 8276 89
+ 6173 17
+ 8278 1
= 8279 135
imp 8280 89
all 8281
imp 8282 89
imp 108 8283
imp 8277 8284
all 8285
all 8286
spec 144 639 1601
spec 8287 639 8288
spec 8272 369 8289
spec 8257 632 8290
spec 92 639 1601
mp 8245 8291 8292
mp 638 8293 1601
mp 8208 8240 8294
mp 8187 8202 8295
+ 948 1
= 8297 7948
imp 8298 89
all 8299
imp 8300 89
= 8179 948
imp 8302 89
all 8303
imp 8304 89
= 8193 8142
imp 8306 89
all 8307
imp 8308 89
+ 8142 1
= 8310 5
imp 8311 89
all 8312
imp 8313 89
imp 8314 8197
imp 8309 8315
+ 8159 1022
+ 8317 1
= 8318 17
imp 8319 89
all 8320
imp 8321 89
= 8318 5
imp 8323 89
all 8324
imp 8325 89
imp 108 8326
imp 8322 8327
all 8328
spec 125 8200 1601
spec 8329 642 8330
spec 8316 643 8331
* 634 168
+ 8333 1
= 8334 948
imp 8335 89
all 8336
imp 8337 89
= 8179 8333
imp 8339 89
all 8340
imp 8341 89
* 844 369
= 8193 8343
imp 8344 89
all 8345
imp 8346 89
+ 8343 1
= 8348 5
imp 8349 89
all 8350
imp 8351 89
imp 8352 8197
imp 8347 8353
* 632 6
spec 8329 8355 8330
spec 8354 642 8356
= 8200 8355
= 8178 1
imp 8359 8197
spec 110 8200 1601
spec 8360 8355 8361
= 1 8333
mulS 632 5
law 8364
refl 8355
law 8366
subst 8363 8355 8200 8365 8367
mp 8358 8362 8368
mp 8342 8357 8369
= 8348 1120
imp 8371 89
all 8372
imp 8373 89
imp 4967 8374
imp 5138 8375
= 1023 1022
imp 8377 89
all 8378
imp 8379 89
* 1022 17
+ 8381 1
= 8382 1722
imp 8383 89
all 8384
imp 8385 89
imp 108 8386
imp 8380 8387
all 8388
= 1808 112
imp 8390 89
all 8391
imp 8392 89
* 1222 17
+ 8394 1
= 8395 148
imp 8396 89
all 8397
imp 8398 89
imp 108 8399
imp 8393 8400
all 8401
all 8402
spec 157 632 1601
spec 8403 632 8404
spec 8389 6 8405
spec 8376 1 8406
mp 5134 8407 5173
mp 186 8408 1601
mp 8338 8370 8409
mp 8305 8332 8410
= 643 643
spec 8299 17 1601
mp 8412 8413 8062
intro 8414
mp 8301 8411 8415
mp 8183 8296 8416
mp 8138 8177 8417
= 643 640
= 7948 1
imp 8420 8152
spec 110 643 1601
spec 8421 640 8422
= 1 7931
refl 640
law 8425
subst 8424 640 435 1601 8426
subst 8420 435 640 8427 1601
mp 8419 8423 8428
mp 8134 8418 8429
mp 8128 8129 8430
intro 8431
mp 186 8432 4349
intro 8433
dne 8434
intro 8435
intro 8436
intro 8437
gen 8438
gen 8439
gen 8440
gen 8441
gen 8442
gen 8443
mp 653 8122 8444
intro 8445
imp 2488 89
spec 210 1 1601
spec 209 5 8448
imp 358 350
spec 206 5 1601
spec 8450 1 8451
mp 200 8452 1601
mp 204 8449 8453
imp 2450 121
spec 110 5 1601
spec 8455 1 8456
subst 2488 1 5 1601 2633
mp 104 8457 8458
mp 108 1601 8459
intro 8460
mp 8447 8454 8461
intro 8462
gen 8463
gen 8464
mp 631 8446 8465
intro 8466
+ 5 258
= 8468 127
spec 7326 258 1601
* 5 499
+ 17 8471
= 8472 1
= 25 42
spec 15 5 1601
spec 8474 258 8475
subst 8473 259 127 7897 8476
mp 8469 8470 8477
intro 8478
mp 7328 1601 8479
intro 8480
gen 8481
mp 262 7892 8482
intro 8483
dne 8484
intro 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 628 8467 8490
intro 8491
= 7 127
imp 8493 89
all 8494
imp 8495 89
* 6 435
s 8497
* 8498 1
* 7164 17
s 8500
= 8499 8501
imp 8502 89
all 8503
imp 8504 89
imp 8496 8505
all 8506
imp 8507 89
all 8508
imp 204 439
imp 315 8510
all 8511
* 6 583
s 8513
* 8514 1
* 5769 17
s 8516
= 8515 8517
imp 8518 89
all 8519
imp 8520 89
imp 494 8521
all 8522
imp 8523 89
all 8524
imp 8525 89
imp 8512 8526
imp 430 8527
spec 513 17 1601
spec 8528 5 8529
mp 564 8530 1601
mp 571 8531 1601
+ 7169 112
= 5 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 7755 8538
imp 8539 89
imp 770 6812
imp 754 8541
all 8542
all 8543
imp 8544 89
imp 8540 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
s 7894
* 498 435
+ 8552 17
* 8551 8553
+ 435 8554
= 8555 533
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 531 8560
imp 8561 89
* 7199 112
s 8563
* 7198 590
+ 8565 127
* 8564 8566
+ 590 8567
= 8568 592
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 589 8573
imp 8574 89
imp 599 8575
imp 582 8576
all 8577
all 8578
imp 8579 89
imp 8562 8580
imp 8581 89
s 388
* 252 127
+ 8584 5
* 8583 8585
+ 127 8586
spec 8548 8587 1601
= 25 498
imp 8589 89
all 8590
imp 8591 89
imp 121 6000
spec 175 5 1601
spec 8593 252 8594
= 128 498
imp 8596 89
all 8597
imp 8598 89
= 25 127
imp 8600 89
all 8601
imp 8602 89
= 113 435
imp 8604 89
all 8605
imp 8606 89
imp 1633 121
imp 8607 8608
= 128 17
imp 8610 89
all 8611
imp 8612 89
imp 108 706
imp 8613 8614
all 8615
spec 125 5 1601
spec 8616 112 8617
spec 8609 252 8618
mp 8603 8619 1601
= 1618 498
imp 8621 89
all 8622
imp 8623 89
= 1625 1675
imp 8625 89
all 8626
imp 8627 89
imp 1684 1633
imp 8628 8629
= 1030 17
imp 8631 89
all 8632
imp 8633 89
imp 108 6602
imp 8634 8635
all 8636
spec 125 112 1601
spec 8637 1603 8638
spec 8630 252 8639
= 112 1603
imp 2799 1633
spec 110 112 1601
spec 8642 1603 8643
= 1 1613
spec 56 112 1601
refl 1603
law 8647
subst 8645 1603 112 8646 8648
mp 8641 8644 8649
mp 1617 8640 8650
= 128 127
imp 8652 89
all 8653
imp 8654 89
= 1676 639
imp 8656 89
all 8657
imp 8658 89
imp 1633 8659
imp 4716 8660
= 302 634
imp 8662 89
all 8663
imp 8664 89
= 1702 948
imp 8666 89
all 8667
imp 8668 89
imp 108 8669
imp 8665 8670
all 8671
spec 1710 168 1711
spec 8672 112 8673
spec 8661 112 8674
mp 4712 8675 4725
spec 92 112 1601
mp 8655 8676 8677
mp 8624 8651 8678
mp 8599 8620 8679
mp 8592 8595 8680
mp 531 1601 8681
* 1 8585
+ 8683 127
* 8684 253
+ 8685 5
= 8587 8686
spec 8557 8684 1601
s 541
* 8689 8553
+ 435 8690
* 1 8553
+ 8692 435
* 8693 499
+ 8694 17
= 8691 8695
s 7756
* 7163 583
+ 8698 5
* 8697 8699
+ 583 8700
* 1 8699
+ 8702 583
* 8703 7164
+ 8704 5
= 8701 8705
all 8706
s 7779
* 7198 17
+ 8709 5
* 8708 8710
+ 17 8711
* 1 8710
+ 8713 17
* 8714 7199
+ 8715 5
= 8712 8716
all 8717
all 8718
spec 526 252 1601
spec 8719 127 8720
spec 8707 5 8721
spec 8696 1 8722
mp 8687 8688 8723
intro 8724
mp 8559 8682 8725
intro 8726
mp 8562 1601 8727
= 7834 8567
imp 8729 89
all 8730
imp 8731 89
* 6333 1
= 8733 5
imp 8734 89
all 8735
imp 8736 89
+ 761 5
= 8738 6370
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 6369 8743
imp 8744 89
imp 8737 8745
imp 6377 8746
+ 8698 112
* 8501 8748
= 169 6379
imp 8750 89
all 8751
imp 8752 89
+ 6384 17
= 794 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8753 8759
imp 8760 89
* 6379 1
= 8762 5
imp 8763 89
all 8764
imp 8765 89
+ 794 5
= 8767 8754
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8753 8772
imp 8773 89
imp 8766 8774
imp 8761 8775
all 8776
= 169 6931
imp 8778 89
all 8779
imp 8780 89
+ 6936 17
= 1036 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
* 6931 1
= 8790 5
imp 8791 89
all 8792
imp 8793 89
+ 1036 5
= 8795 8782
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8781 8800
imp 8801 89
imp 8794 8802
imp 8789 8803
all 8804
all 8805
= 1179 533
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 531 8811
imp 8812 89
+ 1179 5
= 8814 533
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 531 8819
imp 8820 89
imp 545 8821
imp 8813 8822
all 8823
all 8824
all 8825
spec 559 583 1601
spec 8826 435 8827
spec 8806 5 8828
spec 8777 1 8829
spec 8747 8749 8830
mp 599 8831 1601
= 7834 8564
imp 8833 89
all 8834
imp 8835 89
* 844 590
s 8837
* 8838 127
s 8839
= 8733 8840
imp 8841 89
all 8842
imp 8843 89
* 8840 5
= 8733 8845
imp 8846 89
all 8847
imp 8848 89
imp 8844 8849
= 8762 17
imp 8851 89
all 8852
imp 8853 89
= 8762 69
imp 8855 89
all 8856
imp 8857 89
imp 8854 8858
all 8859
spec 335 8498 1601
spec 8860 8501 8861
spec 8850 8748 8862
= 7 583
imp 8864 89
all 8865
imp 8866 89
* 6 590
s 8868
* 8869 1
= 8870 8840
imp 8871 89
all 8872
imp 8873 89
imp 8867 8874
spec 8875 5 1601
mp 582 8876 1601
mp 8836 8863 8877
mp 8732 8832 8878
intro 8879
intro 8880
gen 8881
gen 8882
mp 8579 8728 8883
intro 8884
mp 8582 8588 8885
intro 8886
mp 8550 1601 8887
intro 8888
gen 8889
mp 8509 8532 8890
intro 8891
dne 8892
intro 8893
intro 8894
intro 8895
gen 8896
gen 8897
gen 8898
gen 8899
mp 623 8492 8900
intro 8901
mp 531 1601 1601
intro 8903
intro 8904
mp 539 1601 8905
intro 8906
dne 8907
mp 531 1601 8908
mp 537 1601 1601
intro 8910
intro 8911
mp 539 1601 8912
intro 8913
dne 8914
+ 583 17
= 8916 8533
imp 8917 89
all 8918
imp 8919 89
= 7756 17
imp 8921 89
all 8922
+ 7204 127
= 1505 8924
imp 8925 89
all 8926
imp 8927 89
* 8 7164
+ 8929 112
= 8916 8930
spec 8926 8 1601
* 18 7199
+ 8933 127
= 6857 8934
* 5 7164
+ 8936 112
subst 3895 583 8937 1601 4004
* 17 7199
+ 8939 127
+ 8940 1
= 8941 8934
* 7199 5
= 1 8943
refl 7756
law 8945
subst 8944 7756 17 1601 8946
subst 4594 17 7756 8947 4602
+ 8940 8943
= 8949 1
* 127 435
* 1 8951
* 5 8951
+ 2825 112
+ 8953 8954
+ 5 8955
+ 4006 8956
+ 8952 8957
+ 1 8958
= 1 8934
= 8934 1
+ 8953 2825
+ 5 8962
+ 4006 8963
+ 8952 8964
+ 1 8965
+ 8966 112
* 435 583
* 5 8968
* 17 8968
+ 8970 2827
+ 17 8971
+ 3727 8972
+ 8969 8973
+ 5 8974
+ 8975 127
= 8976 1
+ 8965 112
+ 1 8978
+ 8974 127
+ 5 8980
= 8981 8
= 8980 1
+ 8964 112
+ 8952 8984
+ 8973 127
+ 8969 8986
+ 8969 1
= 8987 8988
= 8986 1
+ 8963 112
+ 4006 8991
+ 8972 127
+ 3727 8993
+ 3727 1
= 8994 8995
= 8993 1
+ 8962 112
+ 5 8998
+ 8971 127
+ 17 9000
= 9001 25
+ 8971 1
+ 2827 1
+ 8970 9004
= 9003 9005
* 583 590
* 112 9007
+ 9008 5
+ 9009 1
+ 9008 8
= 9010 9011
all 9012
spec 23 8953 1601
spec 9013 2825 9014
spec 9006 112 9015
refl 8999
law 9017
subst 9002 8998 8955 9016 9018
+ 8972 1
+ 17 9003
= 9020 9021
+ 112 8
= 159 9023
all 9024
spec 23 5 1601
spec 9025 8962 9026
spec 9022 112 9027
subst 8997 8999 8956 9019 9028
refl 8992
law 9030
subst 8996 8991 8956 9029 9031
+ 8973 1
+ 3727 9020
= 9033 9034
+ 3729 5
+ 9036 1
+ 3729 8
= 9037 9038
all 9039
spec 23 4006 1601
spec 9040 8963 9041
spec 9035 112 9042
subst 8990 8992 8957 9032 9043
refl 8985
law 9045
subst 8989 8984 8957 9044 9046
+ 8974 1
+ 8969 9033
= 9048 9049
* 17 9007
+ 9051 5
+ 9052 1
+ 9051 8
= 9053 9054
all 9055
spec 23 8952 1601
spec 9056 8964 9057
spec 9050 112 9058
subst 8983 8985 8958 9047 9059
refl 8979
law 9061
subst 8982 8978 8958 9060 9062
+ 8975 1
+ 5 9048
= 9064 9065
spec 23 1 1601
spec 22 8965 9067
spec 9066 112 9068
subst 8977 8979 8959 9063 9069
= 8934 4212
= 8933 1
+ 8951 435
+ 51 9073
* 13 9074
+ 5 17
+ 8968 583
+ 51 9077
* 9076 9078
= 9079 1
+ 8952 4006
+ 1 9081
+ 9082 8963
+ 8969 3727
+ 5 9084
+ 9085 8972
= 9086 1
+ 9081 8963
+ 1 9088
+ 9084 8972
+ 5 9090
= 9091 8
+ 9084 1
+ 8969 8995
= 9093 9094
spec 9056 4006 9057
spec 9095 8963 9096
refl 9089
law 9098
subst 9092 9088 8965 9097 9099
+ 9085 1
+ 5 9093
= 9101 9102
spec 22 9081 9067
spec 9103 8963 9104
subst 9087 9089 8966 9100 9105
* 1 9074
* 5 9074
+ 9107 9108
* 5 9078
* 17 9078
+ 9110 9111
= 9112 1
+ 9082 9108
+ 9085 9111
= 9115 9101
= 9111 1
* 5 51
* 5 9073
+ 9118 9119
* 17 51
* 17 9077
+ 9121 9122
= 9123 1
+ 5 9119
+ 17 9122
= 9126 25
+ 8968 1
* 17 9128
+ 8970 70
= 9129 9130
* 112 8
+ 148 324
= 9132 9133
all 9134
spec 74 5 1601
spec 9135 8951 9136
spec 9131 435 9137
refl 9125
law 9139
subst 9127 9119 8962 9138 9140
+ 1 9122
= 9123 9142
spec 53 5 1601
refl 9120
law 9145
subst 9143 9118 5 9144 9146
subst 9124 9125 8963 9141 9147
* 17 302
+ 9121 70
= 9149 9150
spec 9135 51 9136
spec 9151 9073 9152
subst 9117 9120 8963 9148 9153
refl 9114
law 9155
subst 9116 9108 8963 9154 9156
+ 1 9111
= 9112 9158
= 9110 1
* 1 9073
+ 52 9161
* 5 9077
+ 9118 9163
= 9164 1
+ 1 9161
+ 5 9163
= 9167 8
* 5 9128
+ 8969 59
= 9169 9170
spec 74 1 1601
spec 73 8951 9172
spec 9171 435 9173
refl 9166
law 9175
subst 9168 9161 9081 9174 9176
+ 1 9163
= 9164 9178
spec 53 1 1601
refl 9162
law 9181
subst 9179 52 1 9180 9182
subst 9165 9166 9082 9177 9183
* 5 302
+ 9118 59
= 9185 9186
spec 73 51 9172
spec 9187 9073 9188
subst 9160 9162 9082 9184 9189
refl 9109
law 9191
subst 9159 9107 9082 9190 9192
subst 9113 9114 9083 9157 9193
* 9076 1
+ 59 70
= 9195 9196
spec 80 1 1601
spec 79 5 9198
spec 9197 9074 9199
subst 9080 9109 9083 9194 9200
subst 9080 9083 8966 9106 9201
* 13 7164
* 9076 7199
= 9204 9195
= 7199 1
+ 9073 51
+ 9077 51
= 9208 1
+ 51 435
+ 8951 9210
+ 8968 302
+ 51 9128
= 9212 9213
+ 9007 8
+ 9007 1
+ 5 9216
= 9215 9217
all 9218
spec 34 8951 1601
spec 9219 51 9220
spec 9214 435 9221
+ 435 51
+ 8951 9223
+ 583 51
+ 8968 9225
= 9226 9128
+ 1 583
= 1030 9228
spec 15 435 1601
spec 9229 51 9230
refl 9224
law 9232
subst 9227 9223 9210 9231 9233
+ 9077 1
+ 8968 1030
= 9235 9236
+ 9007 5
+ 9238 1
= 9239 9215
all 9240
spec 23 8951 1601
spec 9241 435 9242
spec 9237 51 9243
subst 9209 9224 9211 9234 9244
subst 9209 9211 9074 9222 9245
s 9073
= 1 9208
+ 9073 0
s 9249
+ 9077 0
s 9251
= 9252 193
add0 9073
law 9254
refl 9250
law 9256
subst 9253 9249 9073 9255 9257
addS 9073 0
law 9259
subst 9209 9250 9247 9258 9260
refl 9207
law 9262
subst 9248 9207 9247 9261 9263
= 7199 193
= 7198 1
+ 51 127
* 9267 435
* 9210 583
= 9269 1
+ 435 8951
spec 9229 8951 9230
+ 1675 8951
* 51 583
+ 9274 8968
+ 1 8968
= 9275 9276
spec 56 435 1601
refl 9273
law 9279
subst 9277 1675 435 9278 9280
* 9210 1
* 435 1
+ 55 9283
= 9282 9284
+ 51 5
* 9286 1
+ 55 59
= 9287 9288
all 9289
spec 80 51 1601
spec 9290 127 9291
spec 9285 435 9292
subst 9270 9273 9271 9281 9293
subst 9270 9271 9073 9272 9294
= 7198 2818
= 634 1
+ 127 51
= 1625 4217
spec 15 127 1601
spec 9299 51 9300
= 1 9223
= 9223 1
+ 127 0
s 9304
+ 435 0
s 9306
= 9307 193
add0 127
law 9309
refl 9305
law 9311
subst 9308 9304 127 9310 9312
addS 127 0
law 9314
subst 9303 9305 632 9313 9315
refl 9298
law 9317
subst 9302 9298 632 9316 9318
subst 9297 9298 9267 9301 9319
refl 7163
law 9321
subst 9296 632 9267 9320 9322
subst 9266 9268 9073 9295 9323
refl 7164
law 9325
subst 9265 7163 9073 9324 9326
subst 9206 9247 9207 9264 9327
subst 9206 9207 9074 9246 9328
refl 9203
law 9330
subst 9205 7164 9074 9329 9331
= 8933 7204
spec 8474 1 8475
refl 8929
law 9335
subst 9333 8 13 9334 9336
subst 9072 9203 9075 9332 9337
subst 9072 9075 8966 9202 9338
refl 8930
law 9340
subst 9071 8929 8966 9339 9341
subst 8961 8967 8959 9070 9342
subst 8960 8930 8959 9343 9341
+ 8956 9082
+ 2827 127
+ 8970 9346
+ 17 9347
+ 9348 9085
= 9349 1
+ 4006 8955
+ 8952 9351
+ 1 9352
+ 5 9353
+ 3727 9347
+ 8969 9355
+ 5 9356
+ 17 9357
= 9358 1
+ 5 9352
+ 1 9360
+ 17 9356
+ 5 9362
= 9363 8
= 9362 1
+ 5 9351
+ 8952 9366
+ 17 9355
+ 8969 9368
= 9369 8988
+ 17 8995
+ 3727 25
= 9371 9372
+ 5 113
= 9023 9374
all 9375
spec 34 5 1601
spec 9376 4006 9377
spec 9373 8955 9378
refl 9367
law 9380
subst 9370 9366 8957 9379 9381
+ 17 8988
+ 8969 25
= 9383 9384
spec 9376 8952 9377
spec 9385 9351 9386
subst 9365 9367 8958 9382 9387
refl 9361
law 9389
subst 9364 9360 8958 9388 9390
spec 9376 1 9377
spec 32 9352 9392
subst 9359 9361 8959 9391 9393
+ 8955 9082
+ 5 9395
+ 9347 9085
+ 17 9397
= 9398 25
= 9397 1
+ 4006 8954
+ 8952 9401
+ 1 9402
+ 8953 9403
+ 3727 9346
+ 8969 9405
+ 5 9406
+ 8970 9407
= 9408 1
+ 8953 9402
+ 1 9410
+ 8970 9406
+ 5 9412
= 9413 8
= 9412 1
+ 8953 9401
+ 8952 9416
+ 8970 9405
+ 8969 9418
= 9419 8988
+ 8970 8995
+ 8970 1
+ 3727 9422
= 9421 9423
+ 9008 1
+ 5 9425
= 9011 9426
all 9427
spec 34 8953 1601
spec 9428 4006 9429
spec 9424 8954 9430
refl 9417
law 9432
subst 9420 9416 9351 9431 9433
+ 8970 8988
+ 8969 9422
= 9435 9436
spec 9428 8952 9429
spec 9437 9401 9438
subst 9415 9417 9352 9434 9439
refl 9411
law 9441
subst 9414 9410 9352 9440 9442
+ 8970 8
+ 5 9422
= 9444 9445
spec 9428 1 9429
spec 9446 9402 9447
subst 9409 9411 9353 9443 9448
+ 8954 9082
+ 8953 9450
+ 9346 9085
+ 8970 9452
= 9453 9422
= 9452 1
+ 4006 112
+ 8952 9456
+ 1 9457
+ 2825 9458
+ 3727 127
+ 8969 9460
+ 5 9461
+ 2827 9462
= 9463 1
+ 2825 9457
+ 1 9465
+ 2827 9461
+ 5 9467
= 9468 8
= 9467 1
+ 2825 9456
+ 8952 9471
+ 2827 9460
+ 8969 9473
= 9474 8988
+ 2827 8995
+ 3727 9004
= 9476 9477
* 112 590
+ 9479 8
+ 9479 1
+ 5 9481
= 9480 9482
all 9483
spec 34 2825 1601
spec 9484 4006 9485
spec 9478 112 9486
refl 9472
law 9488
subst 9475 9471 9401 9487 9489
+ 2827 8988
+ 8969 9004
= 9491 9492
spec 9484 8952 9485
spec 9493 9456 9494
subst 9470 9472 9402 9490 9495
refl 9466
law 9497
subst 9469 9465 9402 9496 9498
+ 2827 8
+ 5 9004
= 9500 9501
spec 9484 1 9485
spec 9502 9457 9503
subst 9464 9466 9403 9499 9504
+ 112 9082
+ 2825 9506
+ 127 9085
+ 2827 9508
= 9509 9004
= 9508 1
+ 112 9081
+ 1 9512
+ 127 9084
+ 5 9514
= 9515 8
= 9514 1
+ 112 4006
+ 8952 9518
+ 127 3727
+ 8969 9520
= 9521 8988
= 128 4212
spec 15 112 1601
spec 9523 4006 9524
refl 9519
law 9526
subst 9522 9518 9456 9525 9527
+ 127 8988
+ 8969 128
= 9529 9530
+ 435 8
+ 5 1625
= 9532 9533
all 9534
spec 34 112 1601
spec 9535 8952 9536
spec 9531 4006 9537
subst 9517 9519 9457 9528 9538
refl 9513
law 9540
subst 9516 9512 9457 9539 9541
+ 127 8
+ 5 128
= 9543 9544
spec 9535 1 9536
spec 9545 9081 9546
subst 9511 9513 9458 9542 9547
refl 9507
law 9549
subst 9510 9506 9458 9548 9550
+ 9346 1
+ 2827 128
= 9552 9553
+ 9479 5
+ 9555 1
= 9556 9480
all 9557
spec 23 2825 1601
spec 9558 112 9559
spec 9554 9082 9560
subst 9455 9507 9459 9551 9561
subst 9455 9459 9403 9505 9562
refl 9451
law 9564
subst 9454 9450 9403 9563 9565
+ 9347 1
+ 8970 9552
= 9567 9568
spec 9013 8954 9014
spec 9569 9082 9570
subst 9400 9451 9404 9566 9571
subst 9400 9404 9353 9449 9572
refl 9396
law 9574
subst 9399 9395 9353 9573 9575
+ 9348 1
+ 17 9567
= 9577 9578
spec 9025 8955 9026
spec 9579 9082 9580
subst 9350 9396 9354 9576 9581
subst 9350 9354 8959 9394 9582
+ 8956 7756
+ 9348 8943
= 9585 9577
= 8943 1
* 9074 1
* 9078 5
= 9589 1
* 9073 1
+ 55 9591
* 9077 5
+ 233 9593
= 9594 1
+ 1 9591
+ 5 9593
= 9597 8
= 9593 1
* 8951 1
+ 9600 9283
* 8968 5
+ 9602 3735
= 9603 1
+ 8952 9283
+ 8969 3735
= 9606 8988
spec 2819 1 2820
refl 9605
law 9609
subst 9607 9283 4006 9608 9610
+ 1 3735
= 9603 9612
= 9602 1
* 127 4006
* 435 3727
= 9616 1
* 1 127
* 9618 435
* 2825 1
* 5 9283
= 9620 9621
spec 86 1 1601
spec 85 127 9623
spec 9622 435 9624
* 2486 435
* 2838 583
= 9627 2818
= 9283 4006
spec 66 127 1601
spec 9629 1 9630
refl 9626
law 9632
subst 9628 2486 9618 9631 9633
= 1 9627
* 2838 1
* 435 59
= 9636 9637
* 3735 1
* 583 59
= 9639 9640
all 9641
spec 86 127 1601
spec 9642 1 9643
spec 9638 435 9644
subst 9635 9626 9615 9645 9633
subst 9617 9626 9619 9634 9646
subst 9617 9619 8952 9625 9647
* 127 9283
* 435 3735
= 9650 9283
refl 9649
law 9652
subst 9651 9283 4006 9608 9653
* 8968 1
* 435 2791
= 9655 9656
spec 9642 435 9643
spec 9657 1 9658
subst 9614 9649 9615 9654 9659
subst 9614 9615 8952 9648 9660
refl 9601
law 9662
subst 9613 9600 8952 9661 9663
subst 9604 9605 9081 9611 9664
* 9077 1
+ 9655 2791
= 9666 9667
* 9238 1
* 9007 1
+ 9670 59
= 9669 9671
all 9672
spec 80 8951 1601
spec 9673 435 9674
spec 9668 1 9675
subst 9599 9601 9081 9665 9676
refl 9596
law 9678
subst 9598 9591 9081 9677 9679
+ 1 9593
= 9594 9681
spec 56 1 1601
refl 9592
law 9684
subst 9682 55 1 9683 9685
subst 9595 9596 9082 9680 9686
* 9078 1
+ 55 9666
= 9688 9689
spec 9290 9073 9291
spec 9690 1 9691
subst 9590 9592 9082 9687 9692
= 8943 64
subst 9694 7164 9074 9329 8946
subst 9587 9588 9082 9693 9695
refl 9584
law 9697
subst 9586 7756 9082 9696 9698
+ 1 8943
= 8949 9700
= 8940 1
= 8940 4212
= 8939 1
= 8939 70
refl 8936
law 9706
subst 9705 7164 9074 9329 9707
subst 9704 9108 8963 9154 9708
refl 8937
law 9710
subst 9703 8936 8963 9709 9711
subst 9702 8991 8956 9029 9712
+ 8937 7756
refl 9714
law 9715
subst 9701 8937 8956 9713 9716
subst 8950 9584 9345 9699 9717
subst 8950 9345 8959 9583 9718
subst 8950 8959 8930 9344 9719
subst 8942 7756 17 8948 9720
subst 8935 8937 583 8938 9721
mp 8931 8932 9722
intro 9723
mp 8928 1601 9724
intro 9725
gen 9726
mp 8923 1601 9727
intro 9728
dne 9729
mp 8920 1601 9730
intro 9731
gen 9732
mp 536 8915 9733
intro 9734
dne 9735
mp 550 8909 9736
intro 9737
intro 9738
intro 9739
gen 9740
gen 9741
gen 9742
gen 9743
gen 9744
mp 560 8902 9745
intro 9746
+ 2400 17
* 737 9748
+ 112 9749
= 9750 1
* 1 1653
* 1 2810
* 112 112
* 17 9754
* 1 9755
+ 17 2810
+ 5 9757
+ 9756 9758
+ 9753 9759
+ 9752 9760
+ 64 9761
* 5 9748
+ 9763 112
* 9764 632
+ 9765 17
= 1 9766
= 9766 1
+ 9756 9757
+ 9753 9769
+ 9752 9770
+ 64 9771
+ 9772 5
* 5 1663
* 112 127
* 5 9775
* 127 127
* 112 9777
* 5 9778
+ 112 9775
+ 9779 9780
+ 9776 9781
+ 9774 9782
+ 2808 9783
+ 9784 17
= 9785 1
+ 9771 5
+ 64 9787
+ 9783 17
+ 2808 9789
+ 2808 1
= 9790 9791
= 9789 1
+ 9770 5
+ 9752 9794
+ 9782 17
+ 9774 9796
+ 9774 1
= 9797 9798
= 9796 1
+ 9769 5
+ 9753 9801
+ 9781 17
+ 9776 9803
+ 9776 1
= 9804 9805
= 9803 1
+ 9757 5
+ 9756 9808
+ 9780 17
+ 9779 9810
+ 9779 1
= 9811 9812
= 9810 1
+ 5 2810
+ 17 9815
+ 112 25
+ 17 113
= 9817 9818
all 9545
spec 34 17 1601
spec 9820 5 9821
spec 9819 2810 9822
+ 2810 5
+ 17 9824
+ 9775 17
+ 112 9826
= 9827 113
+ 9775 1
+ 1 9775
= 9829 9830
spec 15 2810 1601
spec 9831 5 9832
refl 9825
law 9834
subst 9828 9824 9815 9833 9835
+ 9780 1
+ 112 9829
= 9837 9838
+ 6670 1
= 9840 9543
all 9841
spec 23 17 1601
spec 9842 2810 9843
spec 9839 5 9844
subst 9814 9825 9816 9836 9845
subst 9814 9816 9758 9823 9846
refl 9809
law 9848
subst 9813 9808 9758 9847 9849
+ 9781 1
+ 9779 9837
= 9851 9852
* 435 435
* 127 9854
* 17 9855
+ 9856 5
+ 9857 1
+ 9856 8
= 9858 9859
all 9860
spec 23 9756 1601
spec 9861 9757 9862
spec 9853 5 9863
subst 9807 9809 9759 9850 9864
refl 9802
law 9866
subst 9806 9801 9759 9865 9867
+ 9782 1
+ 9776 9851
= 9869 9870
* 17 8951
+ 9872 5
+ 9873 1
+ 9872 8
= 9874 9875
all 9876
spec 23 9753 1601
spec 9877 9769 9878
spec 9871 5 9879
subst 9800 9802 9760 9868 9880
refl 9795
law 9882
subst 9799 9794 9760 9881 9883
+ 9783 1
+ 9774 9869
= 9885 9886
* 112 435
* 17 9888
+ 9889 5
+ 9890 1
+ 9889 8
= 9891 9892
all 9893
spec 23 9752 1601
spec 9894 9770 9895
spec 9887 5 9896
subst 9793 9795 9761 9884 9897
refl 9788
law 9899
subst 9792 9787 9761 9898 9900
+ 9784 1
+ 2808 9885
= 9902 9903
+ 9824 1
+ 2810 8
= 9905 9906
all 9907
spec 23 64 1601
spec 9908 9771 9909
spec 9904 5 9910
subst 9786 9788 9762 9901 9911
= 9766 42
= 9765 1
+ 9753 17
+ 64 9915
+ 51 112
* 9916 9917
+ 9776 112
+ 2808 9919
* 9920 9267
= 9921 1
+ 64 9752
+ 9923 9770
+ 2808 9774
+ 9925 1
+ 2808 9798
= 9926 9927
spec 9908 9752 9909
spec 9928 9770 9929
* 64 9917
* 9915 9917
+ 9931 9932
* 2808 9267
* 9919 9267
+ 9934 9935
= 9936 1
+ 9923 9932
+ 9925 9935
= 9939 9926
= 9935 1
+ 9753 9756
+ 9942 9757
+ 9776 9779
+ 9944 1
+ 9776 9812
= 9945 9946
spec 9877 9756 9878
spec 9947 9757 9948
* 9753 9917
* 17 9917
+ 9950 9951
* 9776 9267
* 112 9267
+ 9953 9954
= 9955 1
+ 9942 9951
+ 9944 9954
= 9958 9945
= 9954 1
+ 9121 2810
* 112 51
+ 9962 9775
= 9963 9830
spec 53 17 1601
refl 9961
law 9966
subst 9964 9121 17 9965 9967
* 112 302
+ 9962 324
= 9969 9970
* 127 8
* 127 5
+ 9973 2486
= 9972 9974
all 9975
spec 74 17 1601
spec 9976 51 9977
spec 9971 112 9978
subst 9960 9961 9757 9968 9979
refl 9957
law 9981
subst 9959 9951 9757 9980 9982
+ 1 9954
= 9955 9984
= 9953 1
* 9753 51
* 9753 112
+ 9987 9988
* 9776 51
* 9776 127
+ 9990 9991
= 9992 1
+ 9753 9988
+ 9776 9991
= 9995 9805
= 9991 1
* 2810 112
* 1 9998
* 9775 127
* 5 10000
= 10001 59
* 9775 1
* 112 2486
= 10003 10004
* 9973 1
* 127 59
= 10006 10007
all 10008
spec 86 17 1601
spec 10009 112 10010
spec 10005 112 10011
refl 9999
law 10013
subst 10002 9998 9755 10012 10014
* 9776 1
* 5 10003
= 10016 10017
spec 85 2810 9623
spec 10018 112 10019
subst 9997 9999 9756 10015 10020
refl 9994
law 10022
subst 9996 9988 9756 10021 10023
+ 1 9991
= 9992 10025
spec 53 9753 1601
refl 9989
law 10028
subst 10026 9987 9753 10027 10029
subst 9993 9994 9942 10024 10030
* 9776 302
+ 9990 10016
= 10032 10033
* 9872 8
* 9872 5
* 9872 1
+ 10036 10037
= 10035 10038
all 10039
spec 74 9753 1601
spec 10040 51 10041
spec 10034 112 10042
subst 9986 9989 9942 10031 10043
refl 9952
law 10045
subst 9985 9950 9942 10044 10046
subst 9956 9957 9943 9983 10047
* 9919 1
+ 10016 324
= 10049 10050
* 9873 1
+ 10037 59
= 10052 10053
all 10054
spec 80 9753 1601
spec 10055 17 10056
spec 10051 9917 10057
subst 9941 9952 9943 10048 10058
subst 9941 9943 9770 9949 10059
refl 9938
law 10061
subst 9940 9932 9770 10060 10062
+ 1 9935
= 9936 10064
= 9934 1
* 64 51
* 64 112
+ 10067 10068
* 2808 51
* 2808 127
+ 10070 10071
= 10072 1
+ 64 10068
+ 2808 10071
= 10075 9791
* 2808 1
* 5 70
= 10077 10078
spec 85 5 9623
spec 10079 112 10080
refl 10074
law 10082
subst 10076 10068 9752 10081 10083
+ 1 10071
= 10072 10085
spec 53 64 1601
refl 10069
law 10088
subst 10086 10067 64 10087 10089
subst 10073 10074 9923 10084 10090
* 2808 302
+ 10070 10077
= 10092 10093
* 2810 8
* 2810 5
+ 10096 2874
= 10095 10097
all 10098
spec 74 64 1601
spec 10099 51 10100
spec 10094 112 10101
subst 10066 10069 9923 10091 10102
refl 9933
law 10104
subst 10065 9931 9923 10103 10105
subst 9937 9938 9924 10063 10106
* 9920 1
+ 10077 10049
= 10108 10109
* 9824 1
+ 2874 59
= 10111 10112
all 10113
spec 80 64 1601
spec 10114 9915 10115
spec 10110 9917 10116
subst 9922 9933 9924 10107 10117
subst 9922 9924 9772 9930 10118
* 9916 369
* 9920 632
= 10121 10108
= 632 1
+ 112 51
spec 9523 51 9524
= 1 9298
= 9298 1
+ 112 0
s 10128
= 9305 193
add0 112
law 10131
refl 10129
law 10133
subst 10130 10128 112 10132 10134
addS 112 0
law 10136
subst 10127 10129 369 10135 10137
refl 10124
law 10139
subst 10126 10124 369 10138 10140
subst 10123 10124 9917 10125 10141
refl 10120
law 10143
subst 10122 369 9917 10142 10144
* 1 632
= 9765 10146
= 9764 1
+ 64 9753
+ 10149 17
+ 2808 9776
+ 10151 1
+ 2808 9805
= 10152 10153
spec 9908 9753 9909
spec 10154 17 10155
= 9764 6857
= 9763 1
* 1 9815
* 5 25
+ 2808 59
= 10160 10161
spec 73 5 9172
spec 10162 2810 10163
= 9763 59
= 9748 1
= 9748 42
= 2486 9618
spec 66 112 1601
spec 10168 17 10169
refl 516
law 10171
subst 10167 419 2810 10170 10172
subst 10166 9824 9815 9833 10173
refl 519
law 10175
subst 10165 516 9815 10174 10176
subst 10158 10159 10149 10164 10177
refl 520
law 10179
subst 10157 519 10149 10178 10180
subst 10148 10150 9916 10156 10181
refl 521
law 10183
subst 10147 520 9916 10182 10184
subst 9914 10120 9918 10145 10185
subst 9914 9918 9772 10119 10186
refl 522
law 10188
subst 9913 521 9772 10187 10189
subst 9768 9773 9762 9912 10190
subst 9767 522 9762 10191 10189
+ 9756 9815
+ 9753 10193
+ 9752 10194
+ 64 10195
+ 17 10196
+ 17 9775
+ 9779 10198
+ 9776 10199
+ 9774 10200
+ 2808 10201
+ 112 10202
= 10203 1
+ 17 10195
+ 64 10205
+ 112 10201
+ 2808 10207
= 10208 9791
= 10207 1
+ 17 10194
+ 9752 10211
+ 112 10200
+ 9774 10213
= 10214 9798
= 10213 1
+ 17 10193
+ 9753 10217
+ 112 10199
+ 9776 10219
= 10220 9805
= 10219 1
+ 9756 9816
+ 112 10198
+ 9779 10224
= 10225 9812
refl 10223
law 10227
subst 10226 9816 9758 9823 10228
+ 112 9812
+ 9779 113
= 10230 10231
spec 9820 9756 9821
spec 10232 9815 10233
subst 10222 10223 9759 10229 10234
refl 10218
law 10236
subst 10221 10217 9759 10235 10237
+ 112 9805
+ 9776 113
= 10239 10240
spec 9820 9753 9821
spec 10241 10193 10242
subst 10216 10218 9760 10238 10243
refl 10212
law 10245
subst 10215 10211 9760 10244 10246
+ 112 9798
+ 9774 113
= 10248 10249
spec 9820 9752 9821
spec 10250 10194 10251
subst 10210 10212 9761 10247 10252
refl 10206
law 10254
subst 10209 10205 9761 10253 10255
+ 112 9791
+ 2808 113
= 10257 10258
spec 9820 64 9821
spec 10259 10195 10260
subst 10204 10206 9762 10256 10261
= 9750 113
= 9749 1
+ 1 2842
+ 51 10265
* 10266 9815
* 5 127
+ 5 10268
+ 51 10269
* 10270 10198
= 10271 1
+ 9752 9942
+ 64 10273
+ 9815 10274
+ 9774 9944
+ 2808 10276
+ 10198 10277
= 10278 1
+ 9756 2810
+ 9753 10280
+ 9752 10281
+ 64 10282
+ 5 10283
+ 9779 9775
+ 9776 10285
+ 9774 10286
+ 2808 10287
+ 17 10288
= 10289 1
+ 5 10282
+ 64 10291
+ 17 10287
+ 2808 10293
= 10294 9791
= 10293 1
+ 5 10281
+ 9752 10297
+ 17 10286
+ 9774 10299
= 10300 9798
= 10299 1
+ 5 10280
+ 9753 10303
+ 17 10285
+ 9776 10305
= 10306 9805
+ 17 9812
+ 9779 25
= 10308 10309
spec 9376 9756 9377
spec 10310 2810 10311
refl 10304
law 10313
subst 10307 10303 10193 10312 10314
+ 17 9805
+ 9776 25
= 10316 10317
spec 9376 9753 9377
spec 10318 10280 10319
subst 10302 10304 10194 10315 10320
refl 10298
law 10322
subst 10301 10297 10194 10321 10323
+ 17 9798
+ 9774 25
= 10325 10326
spec 9376 9752 9377
spec 10327 10281 10328
subst 10296 10298 10195 10324 10329
refl 10292
law 10331
subst 10295 10291 10195 10330 10332
+ 17 9791
+ 2808 25
= 10334 10335
spec 9376 64 9377
spec 10336 10282 10337
subst 10290 10292 10196 10333 10338
+ 2810 10274
+ 5 10340
+ 9775 10277
+ 17 10342
= 10343 25
= 10342 1
+ 2810 10273
+ 64 10346
+ 9775 10276
+ 2808 10348
= 10349 9791
= 10348 1
+ 2810 9942
+ 9752 10352
+ 9775 9944
+ 9774 10354
= 10355 9798
= 10354 1
+ 2810 9756
+ 9753 10358
+ 9775 9779
+ 9776 10360
= 10361 9805
spec 9831 9756 9832
refl 10359
law 10364
subst 10362 10358 10280 10363 10365
+ 9775 9805
+ 9776 9829
= 10367 10368
+ 8951 8
+ 8951 1
+ 5 10371
= 10370 10372
all 10373
spec 34 2810 1601
spec 10374 9753 10375
spec 10369 9756 10376
subst 10357 10359 10281 10366 10377
refl 10353
law 10379
subst 10356 10352 10281 10378 10380
+ 9775 9798
+ 9774 9829
= 10382 10383
spec 10374 9752 10375
spec 10384 9942 10385
subst 10351 10353 10282 10381 10386
refl 10347
law 10388
subst 10350 10346 10282 10387 10389
+ 9775 9791
+ 2808 9829
= 10391 10392
spec 10374 64 10375
spec 10393 10273 10394
subst 10345 10347 10283 10390 10395
refl 10341
law 10397
subst 10344 10340 10283 10396 10398
+ 10198 1
+ 17 9829
= 10400 10401
spec 9025 2810 9026
spec 10402 10274 10403
subst 10279 10341 10284 10399 10404
subst 10279 10284 10196 10339 10405
* 51 9815
* 10265 9815
+ 10407 10408
* 51 10198
* 10269 10198
+ 10410 10411
= 10412 1
+ 9815 10408
+ 10198 10411
= 10415 10400
= 10411 1
+ 9752 9756
+ 10149 10418
+ 9774 9779
+ 10151 10420
= 10421 1
+ 9753 10418
+ 64 10423
+ 9776 10420
+ 2808 10425
= 10426 9791
+ 9776 9798
+ 9774 9805
= 10428 10429
+ 9872 1
+ 5 10431
= 9875 10432
all 10433
spec 34 9753 1601
spec 10434 9752 10435
spec 10430 9756 10436
refl 10424
law 10438
subst 10427 10423 10273 10437 10439
spec 10154 10418 10155
subst 10422 10424 10274 10440 10441
* 2842 9815
+ 10159 10443
* 5 10198
* 10268 10198
+ 10445 10446
= 10447 1
+ 10149 10443
+ 10151 10446
= 10450 10152
= 10446 1
* 2842 5
* 2842 2810
+ 10453 10454
* 10268 17
* 10268 9775
+ 10456 10457
= 10458 1
+ 9752 10454
+ 9774 10457
= 10461 9798
= 10457 1
* 112 2810
* 1 10464
* 127 9775
* 5 10466
= 10467 59
= 10466 1
* 419 112
* 2400 127
= 10471 9618
refl 10470
law 10473
subst 10472 419 2810 10170 10474
= 1 10471
* 2400 1
* 127 324
= 10477 10478
all 9638
spec 86 112 1601
spec 10480 17 10481
spec 10479 112 10482
subst 10476 10470 10464 10483 10474
subst 10469 10470 9998 10475 10484
subst 10469 9998 9755 10012 10485
refl 10465
law 10487
subst 10468 10464 9755 10486 10488
* 10268 1
* 5 2486
= 10490 10491
spec 85 112 9623
spec 10492 2810 10493
subst 10463 10465 9756 10489 10494
refl 10460
law 10496
subst 10462 10454 9756 10495 10497
+ 1 10457
= 10458 10499
= 10456 1
* 1 148
* 5 146
= 10503 59
spec 10168 5 10169
refl 10502
law 10506
subst 10504 148 1653 10505 10507
spec 10492 5 10493
subst 10501 10502 9752 10508 10509
refl 10455
law 10511
subst 10500 10453 9752 10510 10512
subst 10459 10460 10418 10498 10513
* 10268 25
+ 10456 10490
= 10515 10516
* 2803 8
* 2803 5
* 2803 1
+ 10519 10520
= 10518 10521
all 10522
spec 74 2842 1601
spec 10523 5 10524
spec 10517 2810 10525
subst 10452 10455 10418 10514 10526
refl 10449
law 10528
subst 10451 10443 10418 10527 10529
+ 1 10446
= 10447 10531
refl 10444
law 10533
subst 10532 10159 10149 10164 10534
subst 10448 10449 10419 10530 10535
* 10269 1
+ 59 10490
= 10537 10538
spec 79 2842 9198
spec 10539 9815 10540
subst 10417 10444 10419 10536 10541
subst 10417 10419 10274 10442 10542
refl 10414
law 10544
subst 10416 10408 10274 10543 10545
+ 1 10411
= 10412 10547
= 10410 1
* 51 2810
+ 233 10550
* 51 9775
+ 1637 10552
= 10553 1
+ 5 10550
+ 17 10552
= 10556 25
spec 56 2810 1601
refl 10555
law 10559
subst 10557 10550 2810 10558 10560
+ 1 10552
= 10553 10562
spec 56 5 1601
refl 10551
law 10565
subst 10563 233 5 10564 10566
subst 10554 10555 9815 10561 10567
* 51 25
+ 1637 55
= 10569 10570
* 51 8
+ 233 55
= 10572 10573
all 10574
spec 74 51 1601
spec 10575 5 10576
spec 10571 2810 10577
subst 10549 10551 9815 10568 10578
refl 10409
law 10580
subst 10548 10407 9815 10579 10581
subst 10413 10414 10275 10546 10582
* 10270 1
+ 55 10537
= 10584 10585
spec 9290 10265 9291
spec 10586 9815 10587
subst 10272 10409 10275 10583 10588
subst 10272 10275 10196 10406 10589
* 10266 516
* 10270 9748
= 10592 10584
refl 10591
law 10594
subst 10593 516 9815 10174 10595
* 1 9748
= 9749 10597
= 737 1
+ 10265 51
+ 10269 51
= 10601 1
+ 51 2842
+ 1 10603
+ 5 302
+ 51 8
= 10605 10606
spec 34 1 1601
spec 33 51 10608
spec 10607 2842 10609
+ 2842 51
+ 1 10611
+ 10268 51
+ 5 10613
= 10614 8
+ 10268 1
+ 1 10268
= 10616 10617
spec 15 2842 1601
spec 10618 51 10619
refl 10612
law 10621
subst 10615 10611 10603 10620 10622
+ 10269 1
+ 5 10616
= 10624 10625
spec 22 2842 9067
spec 10626 51 10627
subst 10602 10612 10604 10623 10628
subst 10602 10604 10266 10610 10629
s 10265
= 1 10601
+ 10265 0
s 10633
+ 10269 0
s 10635
= 10636 193
add0 10265
law 10638
refl 10634
law 10640
subst 10637 10633 10265 10639 10641
addS 10265 0
law 10643
subst 10602 10634 10631 10642 10644
refl 10600
law 10646
subst 10632 10600 10631 10645 10647
= 737 193
= 639 1
* 9917 1
* 9267 5
= 10652 1
+ 55 324
+ 233 9973
= 10655 1
+ 1 324
+ 5 9973
= 10658 8
spec 10168 1 10169
refl 10657
law 10661
subst 10659 324 2842 10660 10662
+ 1 9973
= 10655 10664
refl 10654
law 10666
subst 10665 55 1 9683 10667
subst 10656 10657 10265 10663 10668
* 9267 1
+ 55 2486
= 10670 10671
spec 9290 112 9291
spec 10672 1 10673
subst 10653 10654 10265 10669 10674
= 639 64
refl 374
law 10677
subst 10676 369 9917 10142 10678
subst 10650 10651 10265 10675 10679
refl 515
law 10681
subst 10649 374 10265 10680 10682
subst 10599 10631 10600 10648 10683
subst 10599 10600 10266 10630 10684
refl 517
law 10686
subst 10598 515 10266 10685 10687
subst 10264 10591 10267 10596 10688
subst 10264 10267 10196 10590 10689
refl 518
law 10691
subst 10263 517 10196 10690 10692
subst 9751 10197 9762 10262 10693
subst 9751 9762 522 10192 10694
gen 10695
gen 10696
gen 10697
gen 10698
mp 527 9747 10699
intro 10700
imp 494 8505
all 10702
imp 10703 89
all 10704
imp 10705 89
imp 204 10706
all 10707
spec 10707 1 1601
spec 92 1 1601
mp 92 10709 10710
intro 10711
imp 373 8505
all 10713
imp 10714 89
all 10715
imp 10716 89
imp 450 10717
imp 10707 10718
all 10719
= 7 0
imp 10721 89
all 10722
imp 10723 89
imp 10724 505
all 10725
imp 10726 89
all 10727
imp 10728 89
imp 97 10729
ind 10707
* 6 112
s 10732
* 10733 1
* 253 0
s 10735
= 10734 10736
imp 10737 89
all 10738
imp 10739 89
imp 10724 10740
all 10741
spec 10727 0 1601
spec 181 1 1601
imp 97 186
imp 251 10745
imp 108 4967
imp 1267 10747
all 10748
spec 125 193 1601
spec 10749 0 10750
spec 10746 1 10751
mp 10724 10752 1601
spec 97 1 1601
mp 97 10753 10754
mp 180 10744 10755
intro 10756
dne 10757
intro 10758
gen 10759
mp 10742 10743 10760
intro 10761
intro 10762
mp 10730 10731 10763
spec 7715 5 7716
mp 102 10765 7718
mp 450 10766 1601
mp 204 1601 10767
= 7 632
imp 10769 89
all 10770
imp 10771 89
* 7199 17
s 10773
= 8515 10774
imp 10775 89
all 10776
imp 10777 89
imp 10772 10778
all 10779
imp 10780 89
all 10781
imp 10782 89
* 455 5
= 10784 8697
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
* 585 5
= 10791 8708
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 8496 10798
imp 8655 10799
imp 7197 10800
imp 7190 10801
imp 6750 7247
imp 315 10803
all 10804
* 756 5
s 8733
= 10806 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 450 10814
imp 7328 10815
imp 10805 10816
imp 7243 10817
all 10818
= 302 590
imp 10820 89
all 10821
imp 10822 89
= 59 761
imp 10824 89
all 10825
imp 10826 89
imp 434 10827
imp 315 10828
all 10829
* 789 5
* 6453 1
s 10832
= 10831 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 450 10840
imp 446 10841
imp 10830 10842
imp 10823 10843
all 10844
all 10845
spec 471 112 1601
spec 10846 17 10847
spec 10819 17 10848
spec 10802 5 10849
mp 430 10850 1601
mp 442 10851 1601
mp 1695 10852 1754
mp 811 10853 1601
= 7 634
imp 10855 89
all 10856
imp 10857 89
* 8838 17
s 10859
= 8870 10860
imp 10861 89
all 10862
imp 10863 89
imp 10858 10864
all 10865
imp 10866 89
all 10867
imp 10868 89
= 7 844
imp 10870 89
all 10871
imp 10872 89
* 7468 1
* 7499 17
s 10875
= 10874 10876
imp 10877 89
all 10878
imp 10879 89
imp 10873 10880
all 10881
imp 10882 89
all 10883
imp 10884 89
* 127 10860
+ 10886 17
* 8838 10887
s 10888
= 8870 10889
imp 10890 89
all 10891
imp 10892 89
imp 10858 10893
all 10894
* 17 8697
+ 10896 1
spec 10883 10897 1601
* 789 1
= 10899 5
imp 10900 89
all 10901
imp 10902 89
s 8943
* 8564 10904
* 112 10904
+ 10906 5
* 7199 10907
s 10908
= 1 10889
* 8838 1
s 10911
* 127 10912
+ 10913 1
* 8838 10914
s 10915
* 8840 10912
= 10916 10917
* 7499 1
s 10919
* 5 10920
+ 10921 1
* 7499 10922
s 10923
* 7499 5
s 10925
* 10926 10920
= 10924 10927
all 10928
spec 482 7199 1601
spec 10929 112 10930
spec 10918 5 10931
refl 10909
law 10933
subst 10910 10909 10905 10932 10934
= 1 127
imp 10936 89
* 8840 10860
= 8870 10938
imp 10939 89
all 10940
imp 10941 89
* 7499 435
s 10943
= 10899 10944
imp 10945 89
all 10946
imp 10947 89
* 10944 5
= 10899 10949
imp 10950 89
all 10951
imp 10952 89
imp 10948 10953
= 8790 17
imp 10955 89
all 10956
imp 10957 89
= 8790 69
imp 10959 89
all 10960
imp 10961 89
imp 10958 10962
all 10963
* 193 583
s 10965
spec 335 10966 1601
spec 10964 8564 10967
spec 10954 10904 10968
= 7 435
imp 10970 89
all 10971
imp 10972 89
= 10874 10944
imp 10974 89
all 10975
imp 10976 89
imp 8867 10977
spec 10978 1 1601
spec 209 127 8448
spec 338 1 1601
spec 337 127 10981
mp 10858 10982 1601
mp 2705 10980 10983
mp 10937 10984 1601
mp 10973 10979 10985
mp 8874 10969 10986
mp 10942 1601 10987
intro 10988
* 7499 112
s 10990
* 10944 10991
= 10874 10992
imp 10993 89
all 10994
imp 10995 89
subst 2488 1 127 1601 2633
* 844 761
s 10998
* 10999 1
= 11000 5
imp 11001 89
all 11002
imp 11003 89
* 10904 8564
= 1 10938
* 8840 1
* 1 8840
= 11007 11008
spec 66 8564 1601
spec 11009 10904 11010
refl 10905
law 11012
subst 11006 10905 11005 11011 11013
* 6423 1
= 11015 10860
imp 11016 89
all 11017
imp 11018 89
= 11000 10991
imp 11020 89
all 11021
imp 11022 89
* 10991 5
= 11000 11024
imp 11025 89
all 11026
imp 11027 89
imp 11023 11028
* 1022 794
s 11030
* 11031 1
= 11032 17
imp 11033 89
all 11034
imp 11035 89
= 11032 69
imp 11037 89
all 11038
imp 11039 89
imp 11036 11040
all 11041
spec 335 6394 1601
spec 11042 10904 11043
spec 11029 8564 11044
* 6394 17
= 11046 10904
spec 11017 17 1601
mp 11047 11048 1601
intro 11049
mp 11019 11045 11050
subst 11004 11005 10905 11014 11051
subst 10996 127 1 10997 11052
mp 10942 1601 11053
intro 11054
mp 10937 10989 11055
intro 11056
dne 11057
subst 10903 10905 10909 10935 11058
intro 11059
gen 11060
mp 10895 10898 11061
intro 11062
mp 10885 1601 11063
intro 11064
gen 11065
mp 10787 1601 11066
intro 11067
dne 11068
mp 10869 1601 11069
intro 11070
gen 11071
mp 10790 10854 11072
intro 11073
dne 11074
mp 10783 1601 11075
intro 11076
gen 11077
mp 10705 10768 11078
intro 11079
dne 11080
intro 11081
intro 11082
gen 11083
mp 10720 10764 11084
mp 10708 10712 11085
intro 11086
intro 11087
gen 11088
gen 11089
mp 514 10701 11090
intro 11091
s 148
* 17 11093
+ 11094 5
* 112 11095
s 11096
= 11097 1
* 17 17
* 5 11099
* 1 11100
+ 1688 2808
+ 11101 11102
+ 51 11103
s 419
* 11105 11093
= 1 11106
= 11106 1
+ 51 2808
+ 51 1688
* 11109 11110
+ 51 2810
+ 51 1653
* 11112 11113
= 11114 1
+ 11101 2808
+ 11110 11116
* 5 9755
+ 11118 2810
+ 11113 11119
= 11120 1
+ 1688 11116
+ 51 11122
+ 1653 11119
+ 51 11124
= 11125 302
+ 11118 1
+ 1653 11127
+ 11118 1654
= 11128 11129
+ 1663 8
+ 5 1668
= 11131 11132
all 11133
spec 34 1688 1601
spec 11134 11101 11135
spec 11130 2808 11136
refl 11123
law 11138
subst 11126 11122 11103 11137 11139
+ 11113 1
+ 51 1654
= 11141 11142
+ 9286 1
= 11144 10606
all 11145
spec 23 51 1601
spec 11146 1688 11147
spec 11143 11116 11148
subst 11121 11123 11104 11140 11149
* 51 11110
* 2808 11110
+ 11151 11152
* 51 11113
* 2810 11113
+ 11154 11155
= 11156 1
+ 11110 11152
+ 11113 11155
= 11159 11141
= 11155 1
+ 2808 11101
+ 2810 1
+ 1 2810
= 11163 11164
spec 15 2808 1601
spec 11165 11101 11166
* 2808 1688
+ 10070 11168
* 2810 51
* 2810 1653
+ 11170 11171
= 11172 1
+ 2808 11168
+ 2810 11171
= 11175 11163
= 11171 1
* 1 11099
* 5 11178
* 5 9754
* 17 11180
= 11181 1
* 64 11099
spec 10079 11099 10080
* 59 11099
* 69 9754
* 1 9754
= 11186 11187
= 70 1688
spec 66 5 1601
spec 11189 1 11190
refl 11185
law 11192
subst 11188 59 64 11191 11193
= 1 11186
spec 2834 1 2835
spec 84 11099 11196
subst 11195 11185 11179 11197 11193
subst 11182 11185 11183 11194 11198
subst 11182 11183 11101 11184 11199
* 17 1688
* 5 11201
* 112 1653
* 17 11203
= 11204 70
= 11203 1
* 1688 17
* 1653 1
* 5 324
= 11208 11209
spec 85 17 9623
spec 11210 17 11211
* 70 17
* 148 112
= 11214 2842
spec 2865 1 2866
refl 11213
law 11217
subst 11215 70 1688 11216 11218
= 1 11214
spec 10009 1 10010
spec 2833 17 11221
subst 11220 11213 11201 11222 11218
subst 11206 11213 11207 11219 11223
subst 11206 11207 11178 11212 11224
refl 11202
law 11226
subst 11205 11201 11178 11225 11227
spec 2876 1688 2877
subst 11177 11202 11179 11228 11229
subst 11177 11179 11101 11200 11230
refl 11174
law 11232
subst 11176 11168 11101 11231 11233
+ 1 11171
= 11172 11235
spec 53 2808 1601
refl 11169
law 11238
subst 11236 10070 2808 11237 11239
subst 11173 11174 11162 11234 11240
* 2810 302
+ 11170 2874
= 11242 11243
* 9775 8
* 9775 5
+ 11246 10003
= 11245 11247
all 11248
spec 74 2808 1601
spec 11249 51 11250
spec 11244 1688 11251
subst 11161 11169 11162 11241 11252
subst 11161 11162 11116 11167 11253
refl 11158
law 11255
subst 11160 11152 11116 11254 11256
+ 1 11155
= 11156 11258
= 11154 1
* 51 51
* 51 1688
+ 11261 11262
* 51 1653
+ 11261 11264
= 11265 1
+ 51 11262
+ 51 11264
= 11268 302
spec 56 1688 1601
refl 11267
law 11271
subst 11269 11262 1688 11270 11272
+ 1 11264
= 11265 11274
spec 56 51 1601
refl 11263
law 11277
subst 11275 11261 51 11276 11278
subst 11266 11267 11110 11273 11279
* 51 302
+ 11261 55
= 11281 11282
spec 10575 51 10576
spec 11283 1688 11284
subst 11260 11263 11110 11280 11285
refl 11153
law 11287
subst 11259 11151 11110 11286 11288
subst 11157 11158 11117 11257 11289
* 11112 1
+ 55 2874
= 11291 11292
spec 9290 2808 9291
spec 11293 11110 11294
subst 11115 11153 11117 11290 11295
subst 11115 11117 11104 11150 11296
* 11109 473
* 11112 11093
= 11299 11291
= 11093 1
+ 1688 51
+ 1 1653
= 1654 11303
spec 15 1688 1601
spec 11304 51 11305
s 1688
+ 1653 51
= 1 11308
= 11308 1
+ 1688 0
s 11311
+ 1653 0
s 11313
= 11314 193
add0 1688
law 11316
refl 11312
law 11318
subst 11315 11311 1688 11317 11319
addS 1688 0
law 11321
subst 11310 11312 11307 11320 11322
refl 11302
law 11324
subst 11309 11302 11307 11323 11325
= 11093 193
refl 473
law 11328
subst 11327 70 1688 11216 11329
subst 11301 11307 11302 11326 11330
subst 11301 11302 11110 11306 11331
refl 11298
law 11333
subst 11300 473 11110 11332 11334
* 1 11093
= 11106 11336
= 11105 1
+ 2808 51
spec 11165 51 11166
s 2808
+ 2810 51
= 1 11342
= 11342 1
+ 2808 0
s 11345
+ 2810 0
s 11347
= 11348 193
add0 2808
law 11350
refl 11346
law 11352
subst 11349 11345 2808 11351 11353
addS 2808 0
law 11355
subst 11344 11346 11341 11354 11356
refl 11339
law 11358
subst 11343 11339 11341 11357 11359
= 11105 193
refl 478
law 11362
subst 11361 69 2808 2867 11363
subst 11338 11341 11339 11360 11364
subst 11338 11339 11109 11340 11365
refl 479
law 11367
subst 11337 478 11109 11366 11368
subst 11108 11298 11111 11335 11369
subst 11108 11111 11104 11297 11370
subst 11107 479 11104 11371 11368
+ 11103 51
+ 1653 2810
+ 11118 11374
+ 11375 51
= 11376 1
+ 51 11102
+ 11101 11378
+ 11118 302
+ 51 11127
= 11380 11381
* 17 9778
+ 11383 8
+ 11383 1
+ 5 11385
= 11384 11386
all 11387
spec 34 11101 1601
spec 11388 51 11389
spec 11382 11102 11390
+ 11102 51
+ 11101 11392
+ 11374 51
+ 11118 11394
= 11395 11127
= 11394 1
+ 1688 11109
+ 1653 302
= 11399 11142
spec 11134 51 11135
spec 11400 2808 11401
+ 1688 11339
+ 1653 11342
= 11404 1654
refl 11403
law 11406
subst 11405 11339 11109 11340 11407
+ 11374 1
+ 1653 11163
= 11409 11410
+ 1663 5
+ 11412 1
= 11413 11131
all 11414
spec 23 1688 1601
spec 11415 2808 11416
spec 11411 51 11417
subst 11397 11403 11398 11408 11418
subst 11397 11398 11378 11402 11419
refl 11393
law 11421
subst 11396 11392 11378 11420 11422
+ 11375 1
+ 11118 11409
= 11424 11425
+ 11383 5
+ 11427 1
= 11428 11384
all 11429
spec 23 11101 1601
spec 11430 11102 11431
spec 11426 51 11432
subst 11377 11393 11379 11423 11433
subst 11377 11379 11104 11391 11434
s 11103
= 1 11376
+ 11103 0
s 11438
+ 11375 0
s 11440
= 11441 193
add0 11103
law 11443
refl 11439
law 11445
subst 11442 11438 11103 11444 11446
addS 11103 0
law 11448
subst 11377 11439 11436 11447 11449
refl 11373
law 11451
subst 11437 11373 11436 11450 11452
= 11097 193
= 11096 1
* 1 2808
+ 11456 5
+ 1 11457
* 17 11458
* 5 2810
+ 11460 17
+ 5 11461
* 112 11462
= 11463 1
* 17 11457
+ 70 11465
* 112 11461
+ 148 11467
= 11468 1
+ 1688 11465
+ 1653 11467
= 11471 1654
= 11467 1
* 17 11456
+ 11474 69
* 112 11460
+ 11476 419
= 11477 1
+ 11101 69
+ 11118 419
= 11480 11127
refl 11479
law 11482
subst 11481 69 2808 2867 11483
+ 1 419
= 11477 11485
= 11476 1
* 17 2808
* 1 11488
* 5 10464
= 11490 59
= 10464 1
* 2808 17
spec 2876 17 2877
* 69 17
= 10470 2842
refl 11495
law 11497
subst 11496 69 2808 2867 11498
= 1 10470
* 419 1
* 112 70
= 11501 11502
spec 10009 5 10010
spec 11503 17 11504
subst 11500 11495 11488 11505 11498
subst 11492 11495 11493 11499 11506
subst 11492 11493 11100 11494 11507
refl 11489
law 11509
subst 11491 11488 11100 11508 11510
* 1688 2808
spec 11210 2808 11211
* 70 2808
* 148 2810
= 11515 9753
refl 11514
law 11517
subst 11516 70 1688 11216 11518
= 1 11515
spec 2833 2808 11221
subst 11520 11514 11474 11521 11518
subst 11487 11514 11512 11519 11522
subst 11487 11512 11489 11513 11523
subst 11487 11489 11101 11511 11524
refl 11475
law 11526
subst 11486 11474 11101 11525 11527
subst 11478 11479 11116 11484 11528
+ 11460 1
* 112 11530
+ 11476 324
= 11531 11532
spec 9976 11456 9977
spec 11533 5 11534
subst 11473 11475 11116 11529 11535
refl 11470
law 11537
subst 11472 11465 11116 11536 11538
+ 1 11467
= 11468 11540
refl 11466
law 11542
subst 11541 70 1688 11216 11543
subst 11469 11470 11122 11539 11544
spec 9976 1 9977
spec 9134 11457 11546
subst 11464 11466 11122 11545 11547
subst 11464 11122 11103 11137 11548
= 11096 324
= 11095 1
+ 11457 1
+ 11461 5
= 11553 1
+ 11456 13
+ 11460 8
+ 5 11530
= 11556 11557
* 17 9775
+ 11559 8
+ 11559 1
+ 5 11561
= 11560 11562
all 11563
spec 34 11456 1601
spec 11564 1 11565
spec 11558 5 11566
+ 11456 8
+ 11460 18
= 11569 11530
refl 11568
law 11571
subst 11570 8 13 9334 11572
+ 11461 1
+ 11460 25
= 11574 11575
+ 11559 5
+ 11577 1
= 11578 11560
all 11579
spec 23 11456 1601
spec 11580 5 11581
spec 11576 1 11582
subst 11554 11568 11555 11573 11583
subst 11554 11555 11458 11567 11584
= 11095 13
= 11094 1
* 5 11110
* 17 11113
= 11589 1
+ 5 11456
spec 8474 11456 8475
* 5 1688
+ 9118 11593
* 17 1653
+ 9121 11595
= 11596 1
+ 5 11593
+ 17 11595
= 11599 25
= 11595 1
* 64 17
spec 10079 17 10080
* 59 17
* 69 112
= 11605 2842
refl 11604
law 11607
subst 11606 59 64 11191 11608
= 1 11605
spec 84 17 11196
subst 11610 11604 11593 11611 11608
subst 11601 11604 11602 11609 11612
subst 11601 11602 11456 11603 11613
refl 11598
law 11615
subst 11600 11593 11456 11614 11616
+ 1 11595
= 11596 11618
refl 11594
law 11620
subst 11619 9118 5 9144 11621
subst 11597 11598 11591 11617 11622
spec 9151 1688 9152
subst 11590 11594 11591 11623 11624
subst 11590 11591 11457 11592 11625
= 11094 70
refl 474
law 11628
subst 11627 473 11110 11332 11629
subst 11587 11588 11457 11626 11630
refl 475
law 11632
subst 11586 474 11457 11631 11633
subst 11551 11552 11458 11585 11634
refl 476
law 11636
subst 11550 475 11458 11635 11637
subst 11455 11459 11103 11549 11638
refl 477
law 11640
subst 11454 476 11103 11639 11641
subst 11098 11436 11373 11453 11642
subst 11098 11373 11104 11435 11643
subst 11098 11104 479 11372 11644
gen 11645
gen 11646
gen 11647
mp 483 11092 11648
intro 11649
* 5769 5
* 6394 1
s 11652
= 11651 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
= 58 435
imp 11661 89
all 11662
spec 7196 193 1601
spec 306 1 1601
mp 306 11664 11665
imp 706 186
imp 7043 11667
spec 10749 17 10750
spec 11668 112 11669
+ 193 5
= 11671 17
spec 492 5 1601
+ 6 17
= 11674 1
+ 51 13
+ 168 5
= 1 11677
= 11677 1
+ 51 17
+ 11680 5
= 11681 1
+ 51 18
= 11683 302
refl 10606
law 11685
subst 11684 8 13 9334 11686
+ 11680 1
+ 51 25
= 11688 11689
spec 11146 5 11147
spec 11690 1 11691
subst 11682 10606 11676 11687 11692
= 11677 13
= 168 1
+ 5 51
spec 8474 51 8475
+ 17 51
= 1 11698
= 11698 1
+ 5 0
s 11701
+ 17 0
s 11703
= 11704 193
add0 5
law 11706
refl 11702
law 11708
subst 11705 11701 5 11707 11709
addS 5 0
law 11711
subst 11700 11702 6 11710 11712
refl 11696
law 11714
subst 11699 11696 6 11713 11715
subst 11695 11696 9286 11697 11716
refl 7
law 11718
subst 11694 6 9286 11717 11719
subst 11679 11144 11676 11693 11720
subst 11678 7 11676 11721 11719
+ 302 5
spec 11146 1 11147
spec 11145 5 11724
= 11674 42
= 6 1
+ 1 51
spec 15 1 1601
spec 14 51 11729
= 1 11696
= 11696 1
+ 1 0
s 11733
= 11702 193
add0 1
law 11736
refl 11734
law 11738
subst 11735 11733 1 11737 11739
addS 1 0
law 11741
subst 11732 11734 193 11740 11742
refl 11728
law 11744
subst 11731 11728 193 11743 11745
subst 11727 11728 302 11730 11746
refl 11671
law 11748
subst 11726 193 302 11747 11749
subst 11675 11723 11676 11725 11750
subst 11675 11676 7 11722 11751
subst 11675 7 17 1601 11752
mp 11672 11673 11753
intro 11754
mp 494 11670 11755
mp 1311 11756 1601
mp 8496 11666 11757
* 7350 5
s 11015
= 11759 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
* 5769 1
* 5768 5768
* 5768 11769
s 11770
= 11768 11771
imp 11772 89
all 11773
= 302 5768
imp 11775 89
all 11776
imp 11777 89
spec 417 451 1601
spec 4722 435 4723
mp 4712 11780 4725
mp 7243 11781 1601
mp 11778 11779 11782
* 634 761
s 11784
* 11785 5
s 11000
= 11786 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
* 632 17
* 632 7349
* 11795 11796
+ 11797 5
* 7350 11798
= 11799 11760
imp 11800 89
all 11801
imp 11802 89
* 369 5768
* 4183 11804
+ 11805 1
spec 11792 11806 1601
* 5769 11806
* 6394 11805
s 11809
= 11808 11810
spec 11801 11805 1601
= 11799 1
* 5769 11805
+ 11814 11768
* 7350 11797
+ 11816 11759
= 11817 1
+ 11814 11771
* 7349 7349
* 7349 11820
s 11821
+ 11816 11822
= 11823 1
* 584 11805
s 11825
+ 11814 11826
* 6332 11797
s 11828
+ 11816 11829
= 11830 1
+ 5769 584
* 11832 11805
s 11833
+ 7350 6332
* 11835 11797
s 11836
* 1 11797
s 11838
= 11837 11839
= 1 6423
= 6423 1
+ 369 168
* 11843 583
s 11844
+ 632 369
* 11846 590
s 11847
= 11848 1
+ 5768 584
s 11850
= 1 11835
+ 7350 1
+ 7349 1
s 11854
= 11853 11855
spec 11 5768 1601
spec 11856 584 11857
refl 11832
law 11859
subst 11852 11832 11851 11858 11860
= 11848 193
* 11846 1
+ 642 374
= 11863 11864
+ 634 5
* 11866 1
+ 4580 59
= 11867 11868
all 11869
spec 80 369 1601
spec 11870 168 11871
spec 11865 583 11872
refl 11845
law 11874
subst 11862 11844 11850 11873 11875
subst 11849 11851 11832 11861 11876
s 3707
= 6423 11878
+ 369 17
s 11880
= 1 11846
addS 369 17
law 11883
refl 11843
law 11885
subst 11882 11843 11881 11884 11886
= 634 193
+ 632 112
= 1 11889
refl 11880
law 11891
subst 11890 11880 127 1601 11892
refl 632
law 11894
subst 11888 127 11880 11893 11895
subst 9297 11881 11843 11887 11896
refl 6394
law 11898
subst 11879 632 11843 11897 11899
subst 11842 11845 11832 11877 11900
subst 11841 6394 11832 11901 11899
refl 11834
law 11903
subst 11840 11832 6394 11902 11904
+ 11814 11825
s 11906
+ 11816 11828
s 11908
= 11909 193
= 1 11836
* 11835 1
* 7350 1
* 6332 1
+ 11913 11914
= 11912 11915
+ 11785 5
* 11917 1
* 11785 1
+ 11919 59
= 11918 11920
all 11921
spec 80 5769 1601
spec 11922 584 11923
spec 11916 11805 11924
refl 11833
law 11926
subst 11911 11833 11906 11925 11927
refl 11907
law 11929
subst 11910 11906 11833 11928 11930
addS 11814 11825
law 11932
subst 11831 11907 11834 11931 11933
subst 11831 11834 11810 11905 11934
+ 11816 193
= 11823 11936
= 1 11828
= 11828 1
* 168 4183
* 583 11804
* 11940 11941
* 590 11796
* 1 11943
= 11944 11821
* 369 11795
= 1 11946
= 11946 1
* 369 267
* 632 5521
= 11950 642
refl 11949
law 11952
subst 11951 267 583 1601 11953
+ 11460 1653
+ 2808 11955
+ 5 11956
= 1 11950
= 11950 1
+ 5 2808
* 9917 11960
* 9267 9757
= 11962 1
+ 11960 11955
+ 9757 1
+ 17 11163
= 11965 11966
spec 9025 2808 9026
spec 11967 11955 11968
* 51 11960
* 112 11960
+ 11970 11971
* 51 9757
* 127 9757
+ 11973 11974
= 11975 1
+ 11960 11971
+ 9757 11974
= 11978 11965
= 11974 1
+ 1653 11460
+ 1 1663
= 1668 11982
spec 15 1653 1601
spec 11983 11460 11984
* 112 2808
+ 148 11986
* 127 2810
+ 146 11988
= 11989 1
+ 1653 11986
+ 1663 11988
= 11992 1668
= 11988 1
* 5 419
* 17 2400
= 11996 70
refl 11995
law 11998
subst 11997 419 2810 10170 11999
* 1653 17
* 1663 1
* 17 2486
= 12002 12003
spec 2834 112 2835
spec 12004 17 12005
* 148 17
* 146 112
= 12008 2842
refl 12007
law 12010
subst 12009 148 1653 10505 12011
= 1 12008
* 146 1
* 127 70
= 12014 12015
spec 10480 5 10481
spec 12016 17 12017
subst 12013 12007 11986 12018 12011
subst 11994 12007 12001 12012 12019
subst 11994 12001 11995 12006 12020
subst 11994 11995 11460 12000 12021
refl 11991
law 12023
subst 11993 11986 11460 12022 12024
+ 1 11988
= 11989 12026
refl 11987
law 12028
subst 12027 148 1653 10505 12029
subst 11990 11991 11981 12025 12030
* 127 25
+ 146 2486
= 12032 12033
* 435 8
+ 2838 9283
= 12035 12036
all 12037
spec 74 112 1601
spec 12038 5 12039
spec 12034 2808 12040
subst 11980 11987 11981 12031 12041
subst 11980 11981 11955 11985 12042
refl 11977
law 12044
subst 11979 11971 11955 12043 12045
+ 1 11974
= 11975 12047
= 11973 1
* 51 2808
+ 233 12050
+ 1637 10550
= 12052 1
+ 5 12050
+ 17 10550
= 12055 25
spec 56 2808 1601
refl 12054
law 12058
subst 12056 12050 2808 12057 12059
+ 1 10550
= 12052 12061
refl 12051
law 12063
subst 12062 233 5 10564 12064
subst 12053 12054 11960 12060 12065
spec 10571 2808 10577
subst 12049 12051 11960 12066 12067
refl 11972
law 12069
subst 12048 11970 11960 12068 12070
subst 11976 11977 11964 12046 12071
spec 10672 11960 10673
subst 11963 11972 11964 12072 12073
subst 11963 11964 11957 11969 12074
* 9917 267
* 9267 5521
= 12077 10670
= 5521 1
* 11680 5
* 9917 17
= 12081 1
+ 233 69
+ 1637 419
= 12084 1
+ 5 69
+ 17 419
= 12087 25
refl 12086
law 12089
subst 12088 69 2808 2867 12090
= 12084 11485
refl 12083
law 12093
subst 12092 233 5 10564 12094
subst 12085 12086 11960 12091 12095
= 10651 10654
spec 9290 17 9291
spec 12097 5 12098
subst 12082 12083 11960 12096 12099
= 5521 1688
= 369 1
spec 6858 51 6859
= 1 10124
= 10124 1
= 10129 193
add0 17
law 12107
refl 11704
law 12109
subst 12106 11703 17 12108 12110
addS 17 0
law 12112
subst 12105 11704 168 12111 12113
refl 11698
law 12115
subst 12104 11698 168 12114 12116
subst 12102 11698 11680 12103 12117
refl 267
law 12119
subst 12101 168 11680 12118 12120
subst 12079 12080 11960 12100 12121
refl 12076
law 12123
subst 12078 267 11960 12122 12124
* 1 5521
= 11950 12126
subst 12127 369 9917 10142 11953
subst 11959 12076 11961 12125 12128
subst 11959 11961 11957 12075 12129
subst 11958 11949 11957 12130 11953
+ 5 1653
* 11680 12132
+ 17 1663
* 9917 12134
= 12135 1
+ 2808 11460
+ 12132 12137
+ 2810 11559
+ 12134 12139
= 12140 1
+ 1653 12137
+ 5 12142
+ 1663 12139
+ 17 12144
= 12145 25
= 12144 1
+ 2808 11981
+ 1663 11559
+ 2810 12149
= 12150 11163
refl 12148
law 12152
subst 12151 11981 11955 11985 12153
+ 1663 11163
+ 2810 1668
= 12155 12156
+ 9888 8
+ 9888 1
+ 5 12159
= 12158 12160
all 12161
spec 34 1653 1601
spec 12162 2808 12163
spec 12157 11460 12164
subst 12147 12148 11956 12154 12165
refl 12143
law 12167
subst 12146 12142 11956 12166 12168
+ 12134 1
+ 17 1668
= 12170 12171
spec 9025 1653 9026
spec 12172 12137 12173
subst 12141 12143 11957 12169 12174
* 51 12132
* 17 12132
+ 12176 12177
* 51 12134
* 112 12134
+ 12179 12180
= 12181 1
+ 12132 12177
+ 12134 12180
= 12184 12170
= 12180 1
+ 69 11595
* 112 1663
+ 419 12188
= 12189 1
+ 2808 11595
+ 2810 12188
= 12192 11163
= 12188 1
* 2808 112
spec 2876 112 2877
* 419 127
= 12197 9618
refl 11605
law 12199
subst 12198 69 2808 2867 12200
= 1 12197
spec 11503 112 11504
subst 12202 11605 11595 12203 12200
subst 12194 11605 12195 12201 12204
subst 12194 12195 11460 12196 12205
refl 12191
law 12207
subst 12193 11595 11460 12206 12208
+ 1 12188
= 12189 12210
refl 12187
law 12212
subst 12211 69 2808 2867 12213
subst 12190 12191 12137 12209 12214
* 112 25
+ 419 324
= 12216 12217
spec 9976 5 9977
spec 12218 1653 12219
subst 12186 12187 12137 12215 12220
refl 12183
law 12222
subst 12185 12177 12137 12221 12223
+ 1 12180
= 12181 12225
= 12179 1
+ 233 11264
* 51 1663
+ 1637 12229
= 12230 1
+ 5 11264
+ 17 12229
= 12233 25
spec 56 1653 1601
refl 12232
law 12236
subst 12234 11264 1653 12235 12237
+ 1 12229
= 12230 12239
refl 12228
law 12241
subst 12240 233 5 10564 12242
subst 12231 12232 12132 12238 12243
spec 10571 1653 10577
subst 12227 12228 12132 12244 12245
refl 12178
law 12247
subst 12226 12176 12132 12246 12248
subst 12182 12183 12138 12224 12249
spec 12097 12132 12098
subst 12136 12178 12138 12250 12251
subst 12136 12138 11957 12175 12252
* 11680 4183
* 9917 11795
= 12255 10651
= 11795 1
* 9917 5
* 9267 17
= 12259 1
+ 233 148
+ 1637 146
= 12262 1
+ 5 148
+ 17 146
= 12265 25
refl 12264
law 12267
subst 12266 148 1653 10505 12268
+ 1 146
= 12262 12270
refl 12261
law 12272
subst 12271 233 5 10564 12273
subst 12263 12264 12132 12269 12274
spec 10672 5 10673
subst 12260 12261 12132 12275 12276
= 11795 1688
refl 4183
law 12279
subst 12278 369 9917 10142 12280
subst 12257 12258 12132 12277 12281
refl 12254
law 12283
subst 12256 4183 12132 12282 12284
* 1 11795
= 11946 12286
refl 11940
law 12288
subst 12287 168 11680 12118 12289
subst 11948 12254 12133 12285 12290
subst 11948 12133 11957 12253 12291
subst 11948 11957 11949 12131 12292
subst 11948 11949 5768 11954 12293
subst 11947 11940 5768 12294 12289
* 7349 1
= 12296 11821
= 1 11943
= 11943 1
* 583 369
* 12300 5768
* 590 632
* 12302 7349
* 1 7349
= 12303 12304
spec 3721 369 3722
refl 12301
law 12307
subst 12305 12300 5768 12306 12308
= 1 12303
* 12302 1
* 590 642
= 12311 12312
spec 3752 369 3753
spec 12313 5768 12314
subst 12310 12301 11941 12315 12308
subst 12299 12301 11769 12309 12316
refl 11941
law 12318
subst 12298 11941 11769 12317 12319
refl 11770
law 12321
subst 12297 11769 11941 12320 12322
subst 11945 5768 11940 12295 12323
* 11795 1
* 6332 12325
* 11946 2790
= 12326 12327
* 6378 59
* 761 1
* 639 12330
= 12329 12331
all 12332
* 4592 59
* 948 70
= 12334 12335
all 12336
all 12337
spec 425 168 1601
spec 12338 583 12339
spec 12333 4183 12340
spec 12328 11804 12341
subst 11939 11942 11770 12324 12342
refl 11825
law 12344
subst 11938 11825 11770 12343 12345
refl 11819
law 12347
subst 11937 11770 11825 12346 12348
subst 11824 11827 11810 11935 12349
+ 11816 1
= 11817 12351
refl 11815
law 12353
subst 12352 11768 11771 1601 12354
subst 11818 11819 11810 12350 12355
+ 11797 1
* 7350 12357
+ 11816 11913
= 12358 12359
* 11785 8
+ 11786 11919
= 12361 12362
all 12363
spec 74 5769 1601
spec 12364 11805 12365
spec 12360 1 12366
subst 11813 11815 11810 12356 12367
mp 11811 11812 12368
intro 12369
mp 11803 11807 12370
intro 12371
mp 11794 1601 12372
intro 12373
gen 12374
mp 11774 11783 12375
intro 12376
dne 12377
mp 11767 1601 12378
intro 12379
gen 12380
mp 11663 11758 12381
intro 12382
dne 12383
mp 11660 1601 12384
intro 12385
gen 12386
mp 449 1601 12387
intro 12388
dne 12389
intro 12390
intro 12391
intro 12392
intro 12393
gen 12394
gen 12395
gen 12396
gen 12397
mp 472 11650 12398
intro 12399
* 2400 69
= 12401 1
* 112 83
* 112 69
* 127 12404
= 12405 1
* 112 10078
* 146 148
= 1 12408
spec 12016 70 12017
refl 421
law 12411
subst 12409 421 12407 12410 12412
= 12405 2486
= 12404 1
* 17 148
= 1 12416
= 12416 1
= 12416 70
refl 10078
law 12420
subst 12419 70 1688 11216 12421
subst 12418 11593 11456 11614 12422
subst 12417 10078 11456 12423 12421
* 17 64
= 11986 1
* 1 69
= 11995 59
refl 12427
law 12429
subst 12428 69 2808 2867 12430
* 1688 5
spec 11210 5 11211
* 70 5
= 12007 1688
refl 12434
law 12436
subst 12435 70 1688 11216 12437
= 1 12007
spec 2833 5 11221
subst 12439 12434 12425 12440 12437
subst 12426 12434 12432 12438 12441
subst 12426 12432 12427 12433 12442
subst 12426 12427 11456 12431 12443
= 12404 324
refl 83
law 12446
subst 12445 59 64 11191 12447
subst 12415 12425 11456 12444 12448
subst 12415 11456 10078 12424 12449
refl 12403
law 12451
subst 12414 83 10078 12450 12452
subst 12406 12407 421 12413 12453
spec 10479 59 10482
subst 12402 12403 421 12454 12455
gen 12456
gen 12457
gen 12458
gen 12459
mp 426 12400 12460
intro 12461
spec 408 1 1601
mp 315 12463 1601
* 17 11099
s 12465
= 975 12466
imp 12467 89
all 12468
imp 12469 89
s 59
* 6 12471
= 12472 412
spec 12468 12471 1601
s 64
* 193 12475
* 1 1
* 1 12477
s 12478
= 12476 12479
subst 1762 5 193 1601 2379
* 6 5
s 12482
* 6013 12483
= 12484 1
+ 12477 12478
+ 12477 12486
+ 12477 12487
+ 1 12488
+ 1 12489
+ 1 12490
+ 51 12491
+ 51 12492
* 193 193
* 193 12494
s 12495
* 6 6
* 6 12497
s 12498
= 1 12499
= 12499 1
+ 12492 51
+ 410 411
+ 410 12503
+ 410 12504
+ 5 12505
+ 5 12506
+ 5 12507
+ 51 12508
+ 12509 51
= 12510 1
+ 12491 51
+ 51 12512
+ 12508 51
+ 51 12514
= 12515 302
= 12514 1
+ 51 12490
+ 1 12518
spec 10607 12490 10609
+ 12490 51
+ 1 12521
+ 12507 51
+ 5 12523
= 12524 8
= 12523 1
+ 51 12489
+ 1 12527
spec 10607 12489 10609
+ 12489 51
+ 1 12530
+ 12506 51
+ 5 12532
= 12533 8
= 12532 1
+ 51 12488
+ 1 12536
spec 10607 12488 10609
+ 12488 51
+ 1 12539
+ 12505 51
+ 5 12541
= 12542 8
= 12541 1
+ 51 12487
+ 12477 12545
+ 410 302
+ 410 1
+ 51 12548
= 12547 12549
+ 11099 8
+ 11099 1
+ 5 12552
= 12551 12553
all 12554
spec 34 12477 1601
spec 12555 51 12556
spec 12550 12487 12557
+ 12487 51
+ 12477 12559
+ 12504 51
+ 410 12561
= 12562 12548
= 12561 1
+ 51 12486
+ 12477 12565
spec 12550 12486 12557
+ 12486 51
+ 12477 12568
+ 12503 51
+ 410 12570
= 12571 12548
= 12570 1
+ 51 12478
+ 12477 12574
spec 12550 12478 12557
+ 12478 51
+ 12477 12577
+ 411 51
+ 410 12579
= 12580 12548
+ 411 1
+ 1 411
= 12582 12583
spec 15 12478 1601
spec 12584 51 12585
refl 12578
law 12587
subst 12581 12577 12574 12586 12588
+ 12503 1
+ 410 12582
= 12590 12591
+ 11099 5
+ 12593 1
= 12594 12551
all 12595
spec 23 12477 1601
spec 12596 12478 12597
spec 12592 51 12598
subst 12573 12578 12575 12589 12599
subst 12573 12575 12565 12576 12600
refl 12569
law 12602
subst 12572 12568 12565 12601 12603
+ 12504 1
+ 410 12590
= 12605 12606
spec 12596 12486 12597
spec 12607 51 12608
subst 12564 12569 12566 12604 12609
subst 12564 12566 12545 12567 12610
refl 12560
law 12612
subst 12563 12559 12545 12611 12613
+ 12505 1
+ 410 12605
= 12615 12616
spec 12596 12487 12597
spec 12617 51 12618
subst 12544 12560 12546 12614 12619
subst 12544 12546 12536 12558 12620
refl 12540
law 12622
subst 12543 12539 12536 12621 12623
+ 12506 1
+ 5 12615
= 12625 12626
spec 22 12488 9067
spec 12627 51 12628
subst 12535 12540 12537 12624 12629
subst 12535 12537 12527 12538 12630
refl 12531
law 12632
subst 12534 12530 12527 12631 12633
+ 12507 1
+ 5 12625
= 12635 12636
spec 22 12489 9067
spec 12637 51 12638
subst 12526 12531 12528 12634 12639
subst 12526 12528 12518 12529 12640
refl 12522
law 12642
subst 12525 12521 12518 12641 12643
+ 12508 1
+ 5 12635
= 12645 12646
spec 22 12490 9067
spec 12647 51 12648
subst 12517 12522 12519 12644 12649
subst 12517 12519 12492 12520 12650
refl 12513
law 12652
subst 12516 12512 12492 12651 12653
+ 12509 1
+ 51 12645
= 12655 12656
spec 11146 12491 11147
spec 12657 51 12658
subst 12511 12513 12493 12654 12659
s 12492
= 1 12510
+ 12492 0
s 12663
+ 12509 0
s 12665
= 12666 193
add0 12492
law 12668
refl 12664
law 12670
subst 12667 12663 12492 12669 12671
addS 12492 0
law 12673
subst 12511 12664 12661 12672 12674
refl 12502
law 12676
subst 12662 12502 12661 12675 12677
= 12499 193
= 12498 1
+ 1 12477
+ 1 12681
+ 51 12682
* 302 12683
+ 5 410
+ 5 12685
+ 51 12686
* 9286 12687
= 12688 1
+ 1 12487
+ 12683 12690
+ 5 12504
+ 12687 12692
= 12693 1
+ 12682 12690
+ 51 12695
+ 12686 12692
+ 51 12697
= 12698 302
= 12697 1
+ 12681 12690
+ 1 12701
+ 12685 12692
+ 5 12703
= 12704 8
= 12703 1
+ 12477 12690
+ 1 12707
+ 410 12692
+ 5 12709
= 12710 8
+ 410 8
+ 5 12548
= 12712 12713
spec 12555 1 12556
spec 12714 12487 12715
refl 12708
law 12717
subst 12711 12707 12489 12716 12718
+ 12685 1
= 12720 12713
spec 22 12477 9067
spec 12721 12690 12722
subst 12706 12708 12490 12719 12723
refl 12702
law 12725
subst 12705 12701 12490 12724 12726
+ 12686 1
+ 5 12720
= 12728 12729
spec 22 12681 9067
spec 12730 12690 12731
subst 12700 12702 12491 12727 12732
refl 12696
law 12734
subst 12699 12695 12491 12733 12735
+ 12687 1
+ 51 12728
= 12737 12738
spec 11146 12682 11147
spec 12739 12690 12740
subst 12694 12696 12492 12736 12741
* 51 12683
* 1 12683
+ 12743 12744
* 51 12687
* 5 12687
+ 12746 12747
= 12748 1
+ 12683 12744
+ 12687 12747
= 12751 12737
= 12747 1
* 1 12682
+ 52 12754
* 5 12686
+ 9118 12756
= 12757 1
+ 1 12754
+ 5 12756
= 12760 8
= 12756 1
* 1 12681
+ 12477 12763
* 5 12685
+ 410 12765
= 12766 12548
* 5 8
+ 410 59
= 12768 12769
spec 73 1 9172
spec 12770 12477 12771
refl 12764
law 12773
subst 12767 12763 12486 12772 12774
spec 12770 12681 12771
subst 12762 12764 12487 12775 12776
refl 12759
law 12778
subst 12761 12754 12487 12777 12779
+ 1 12756
= 12757 12781
refl 12755
law 12783
subst 12782 52 1 9180 12784
subst 12758 12759 12690 12780 12785
spec 9187 12682 9188
subst 12753 12755 12690 12786 12787
refl 12750
law 12789
subst 12752 12744 12690 12788 12790
+ 1 12747
= 12748 12792
= 12746 1
* 51 12682
+ 11261 12795
* 51 12686
+ 11261 12797
= 12798 1
+ 51 12795
+ 51 12797
= 12801 302
= 12797 1
* 51 12681
+ 55 12804
* 51 12685
+ 233 12806
= 12807 1
+ 1 12804
+ 5 12806
= 12810 8
= 12806 1
* 51 12477
+ 55 12813
* 51 410
+ 233 12815
= 12816 1
+ 1 12813
+ 5 12815
= 12819 8
spec 56 12477 1601
refl 12818
law 12822
subst 12820 12813 12477 12821 12823
+ 1 12815
= 12816 12825
refl 12814
law 12827
subst 12826 55 1 9683 12828
subst 12817 12818 12681 12824 12829
spec 10575 1 10576
spec 10574 12477 12831
subst 12812 12814 12681 12830 12832
refl 12809
law 12834
subst 12811 12804 12681 12833 12835
+ 1 12806
= 12807 12837
refl 12805
law 12839
subst 12838 55 1 9683 12840
subst 12808 12809 12682 12836 12841
spec 10574 12681 12831
subst 12803 12805 12682 12842 12843
refl 12800
law 12845
subst 12802 12795 12682 12844 12846
+ 1 12797
= 12798 12848
refl 12796
law 12850
subst 12849 11261 51 11276 12851
subst 12799 12800 12683 12847 12852
spec 11283 12682 11284
subst 12794 12796 12683 12853 12854
refl 12745
law 12856
subst 12793 12743 12683 12855 12857
subst 12749 12750 12691 12791 12858
spec 9290 1 9291
spec 9289 12683 12860
subst 12689 12745 12691 12859 12861
subst 12689 12691 12492 12742 12862
* 302 12494
* 9286 12497
= 12865 9287
= 12497 1
* 302 302
* 9286 9286
= 12869 1
+ 302 12681
spec 11145 12681 11724
* 1 302
+ 11281 12873
* 51 9286
* 5 9286
+ 12875 12876
= 12877 1
+ 302 12873
+ 9286 12876
= 12880 11144
= 12876 1
+ 52 12477
+ 9118 410
+ 1 410
= 12884 12885
refl 12883
law 12887
subst 12886 52 1 9180 12888
spec 9187 1 9188
subst 12882 12883 12681 12889 12890
refl 12879
law 12892
subst 12881 12873 12681 12891 12893
+ 1 12876
= 12877 12895
= 12875 1
+ 11261 233
= 12898 1
+ 51 55
+ 51 233
= 12901 302
refl 12900
law 12903
subst 12902 55 1 9683 12904
+ 1 233
= 12898 12906
refl 11282
law 12908
subst 12907 11261 51 11276 12909
subst 12899 12900 302 12905 12910
spec 11283 1 11284
subst 12897 11282 302 12911 12912
refl 12874
law 12914
subst 12896 11281 302 12913 12915
subst 12878 12879 12871 12894 12916
spec 9289 302 12860
subst 12870 12874 12871 12917 12918
subst 12870 12871 12683 12872 12919
* 302 193
* 9286 6
= 12922 9287
refl 12921
law 12924
subst 12923 193 302 11747 12925
* 1 6
= 12497 12927
refl 12494
law 12929
subst 12928 193 302 11747 12930
subst 12867 12921 12868 12926 12931
subst 12867 12868 12683 12920 12932
refl 12864
law 12934
subst 12866 12494 12683 12933 12935
* 1 12497
= 12498 12937
refl 12495
law 12939
subst 12938 193 302 11747 12940
subst 12680 12864 12684 12936 12941
subst 12680 12684 12492 12863 12942
refl 12496
law 12944
subst 12679 12495 12492 12943 12945
subst 12501 12661 12502 12678 12946
subst 12501 12502 12493 12660 12947
subst 12500 12496 12493 12948 12945
+ 51 302
+ 51 12681
* 12950 12951
+ 51 9286
+ 51 12685
* 12953 12954
= 12955 1
+ 1 12690
+ 51 12957
+ 12951 12958
+ 5 12692
+ 51 12960
+ 12954 12961
= 12962 1
+ 12681 12958
+ 51 12964
+ 12685 12961
+ 51 12966
= 12967 302
= 12966 1
+ 12477 12958
+ 1 12970
+ 410 12961
+ 5 12972
= 12973 8
= 12972 1
+ 12477 12957
+ 51 12976
+ 410 12960
+ 51 12978
= 12979 302
= 12978 1
spec 12714 12690 12715
subst 12981 12708 12490 12719 12982
refl 12977
law 12984
subst 12980 12976 12490 12983 12985
spec 12550 12957 12557
subst 12975 12977 12518 12986 12987
refl 12971
law 12989
subst 12974 12970 12518 12988 12990
spec 12721 12958 12722
subst 12969 12971 12519 12991 12992
subst 12969 12519 12492 12520 12993
refl 12965
law 12995
subst 12968 12964 12492 12994 12996
+ 12954 1
+ 51 12720
= 12998 12999
spec 11146 12681 11147
spec 13000 12958 13001
subst 12963 12965 12493 12997 13002
* 51 12951
* 302 12951
+ 13004 13005
* 51 12954
* 9286 12954
+ 13007 13008
= 13009 1
+ 12951 13005
+ 12954 13008
= 13012 12998
= 13008 1
+ 1 12486
+ 12951 13015
+ 5 12503
+ 12954 13017
= 13018 1
+ 12681 13015
+ 51 13020
+ 12685 13017
+ 51 13022
= 13023 302
= 13022 1
+ 12477 13015
+ 1 13026
+ 410 13017
+ 5 13028
= 13029 8
spec 12714 12486 12715
refl 13027
law 13032
subst 13030 13026 12690 13031 13033
spec 12721 13015 12722
subst 13025 13027 12957 13034 13035
refl 13021
law 13037
subst 13024 13020 12957 13036 13038
spec 13000 13015 13001
subst 13019 13021 12958 13039 13040
* 1 12951
+ 13004 13042
* 5 12954
+ 13007 13044
= 13045 1
+ 12951 13042
+ 12954 13044
= 13048 12998
= 13044 1
+ 52 12763
+ 9118 12765
= 13052 1
+ 1 12763
+ 5 12765
= 13055 8
refl 13054
law 13057
subst 13056 12763 12486 12772 13058
+ 1 12765
= 13052 13060
refl 13051
law 13062
subst 13061 52 1 9180 13063
subst 13053 13054 13015 13059 13064
spec 9187 12681 9188
subst 13050 13051 13015 13065 13066
refl 13047
law 13068
subst 13049 13042 13015 13067 13069
+ 1 13044
= 13045 13071
= 13007 1
+ 11261 12804
+ 11261 12806
= 13075 1
+ 51 12804
+ 51 12806
= 13078 302
refl 13077
law 13080
subst 13079 12804 12681 12833 13081
= 13075 12837
refl 13074
law 13084
subst 13083 11261 51 11276 13085
subst 13076 13077 12951 13082 13086
spec 11283 12681 11284
subst 13073 13074 12951 13087 13088
refl 13043
law 13090
subst 13072 13004 12951 13089 13091
subst 13046 13047 13016 13070 13092
spec 9289 12951 12860
subst 13014 13043 13016 13093 13094
subst 13014 13016 12958 13041 13095
refl 13011
law 13097
subst 13013 13005 12958 13096 13098
+ 1 13008
= 13009 13100
refl 13006
law 13102
subst 13101 13004 12951 13089 13103
subst 13010 13011 12959 13099 13104
* 12953 1
+ 55 9287
= 13106 13107
spec 9290 302 9291
spec 13108 12951 13109
subst 12956 13006 12959 13105 13110
subst 12956 12959 12493 13003 13111
* 193 1
s 13113
* 12950 13114
* 12953 12483
= 13116 13106
= 12483 1
+ 12681 51
+ 12685 51
= 13120 1
+ 51 12477
+ 1 13122
spec 10607 12477 10609
+ 12477 51
+ 1 13125
+ 410 51
+ 5 13127
= 13128 8
= 12548 12885
spec 15 12477 1601
spec 13130 51 13131
refl 13126
law 13133
subst 13129 13125 13122 13132 13134
spec 12721 51 12722
subst 13121 13126 13123 13135 13136
subst 13121 13123 12951 13124 13137
s 12681
= 1 13120
+ 12681 0
s 13141
+ 12685 0
s 13143
= 13144 193
add0 12681
law 13146
refl 13142
law 13148
subst 13145 13141 12681 13147 13149
addS 12681 0
law 13151
subst 13121 13142 13139 13150 13152
refl 13119
law 13154
subst 13140 13119 13139 13153 13155
= 12483 193
= 12482 1
* 302 1
* 9286 5
= 13160 1
+ 55 12477
+ 233 410
= 13163 12885
refl 13162
law 13165
subst 13164 55 1 9683 13166
spec 9289 1 12860
subst 13161 13162 12681 13167 13168
= 12482 64
refl 13113
law 13171
subst 13170 193 302 11747 13172
subst 13158 13159 12681 13169 13173
refl 13114
law 13175
subst 13157 13113 12681 13174 13176
subst 13118 13139 13119 13156 13177
subst 13118 13119 12951 13138 13178
refl 13115
law 13180
subst 13117 13114 12951 13179 13181
* 1 12483
= 12484 13183
s 193
= 6013 1
+ 302 51
+ 9286 51
= 13188 1
+ 51 11728
+ 51 11696
= 13191 302
refl 13190
law 13193
subst 13192 11728 302 11730 13194
spec 11145 51 11724
subst 13189 13190 12950 13195 13196
s 302
= 1 13188
+ 302 0
s 13200
+ 9286 0
s 13202
= 13203 193
add0 302
law 13205
refl 13201
law 13207
subst 13204 13200 302 13206 13208
addS 302 0
law 13210
subst 13189 13201 13198 13209 13211
refl 13187
law 13213
subst 13199 13187 13198 13212 13214
= 6013 193
refl 13185
law 13217
subst 13216 193 302 11747 13218
subst 13186 13198 13187 13215 13219
subst 13186 13187 12950 13197 13220
* 13185 13114
refl 13222
law 13223
subst 13184 13185 12950 13221 13224
subst 12485 13115 12952 13182 13225
subst 12485 12952 12493 13112 13226
subst 12485 12493 12496 12949 13227
subst 12480 193 5 12481 13228
mp 12473 12474 13229
intro 13230
mp 12470 1601 13231
intro 13232
gen 13233
mp 196 12464 13234
intro 13235
dne 13236
intro 13237
gen 13238
mp 418 12462 13239
intro 13240
spec 198 1 1601
spec 2749 1 2750
mp 315 13243 1601
subst 2488 1 0 1601 2633
mp 2747 13244 13245
intro 13246
mp 192 13242 13247
intro 13248
gen 13249
mp 409 13241 13250
intro 13251
imp 396 89
all 13253
= 7736 17
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 687 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
* 193 5
spec 386 13265 1601
spec 13264 17 13266
imp 695 89
all 13268
imp 13269 89
spec 13268 1 1601
imp 7743 695
* 452 1
+ 13273 5
= 13274 583
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 5486 13279
imp 13280 89
imp 13281 5495
all 13282
= 389 590
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
imp 257 13288
imp 13289 89
= 590 259
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 257 13295
imp 13296 89
imp 13290 13297
all 13298
all 13299
spec 400 112 1601
spec 13300 17 13301
spec 13283 5 13302
spec 13272 1 13303
mp 396 13304 1601
mp 266 13271 13305
intro 13306
mp 13270 1601 13307
intro 13308
gen 13309
mp 13254 13267 13310
intro 13311
dne 13312
gen 13313
gen 13314
gen 13315
mp 407 13252 13316
intro 13317
mp 395 1601 7882
intro 13319
dne 13320
mp 257 1601 13321
mp 393 1601 1601
intro 13323
intro 13324
mp 395 1601 13325
intro 13326
dne 13327
spec 535 1 1601
= 1 7895
subst 13330 389 127 1601 7903
subst 2399 389 259 7904 13331
mp 260 13329 13332
intro 13333
mp 537 1601 13334
intro 13335
gen 13336
mp 392 13328 13337
intro 13338
dne 13339
mp 263 13322 13340
intro 13341
intro 13342
gen 13343
gen 13344
gen 13345
gen 13346
mp 401 13318 13347
intro 13348
= 375 168
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 373 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 385 13359
all 13360
= 7 168
imp 13362 89
all 13363
imp 13364 89
+ 975 5
= 13366 0
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
ind 385
+ 58 0
= 13378 0
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 306 13383
imp 13384 89
spec 13374 0 1601
mp 306 1601 11665
* 193 0
+ 13388 0
= 13389 0
spec 13380 0 1601
* 6 0
+ 13392 0
= 13393 1
mul0 193
law 13395
add0 13388
law 13397
subst 13394 13388 0 13396 13398
mp 13390 13391 13399
intro 13400
mp 13382 13387 13401
intro 13402
mp 13385 13386 13403
intro 13404
mp 13376 13377 13405
+ 642 5
= 13407 369
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 10772 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
mp 379 1601 1601
intro 13418
intro 13419
mp 381 1601 13420
intro 13421
dne 13422
+ 4580 5
= 13424 632
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 10858 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
= 6 369
imp 13435 89
= 5708 632
imp 13437 89
all 13438
imp 13439 89
+ 642 168
= 13441 369
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13440 13446
imp 13447 89
spec 13432 6 1601
imp 11695 89
= 5713 5
imp 13451 89
all 13452
imp 13453 89
imp 13450 13454
imp 4967 13455
spec 210 6 1601
spec 13456 369 13457
mp 7064 13458 1601
mp 13436 13459 1601
mp 13440 1601 13460
+ 374 6
= 13462 168
spec 13443 1 1601
+ 639 168
= 13465 1
s 375
s 7925
= 13468 193
refl 13467
law 13470
subst 13469 375 17 1601 13471
addS 374 5
law 13473
subst 13466 13467 168 13472 13474
mp 13463 13464 13475
intro 13476
mp 13445 13461 13477
intro 13478
mp 13448 13449 13479
intro 13480
mp 13434 1601 13481
intro 13482
+ 642 0
= 13484 369
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 4716 13489
imp 13490 89
spec 13432 0 1601
spec 306 112 1601
mp 4716 1601 13493
* 369 193
+ 13495 0
= 13496 168
spec 13486 193 1601
+ 8355 0
= 13499 1
+ 374 369
= 8200 1
+ 64 1
+ 64 168
= 13503 13504
= 1 632
= 1 168
refl 6
law 13508
subst 13507 6 369 1601 13509
refl 369
law 13511
subst 13506 369 6 13510 13512
+ 58 6
refl 13514
law 13515
subst 13505 6 369 13513 13516
subst 13502 13462 168 13475 13517
mulS 369 1
law 13519
add0 13495
law 13521
subst 13500 13495 13501 13520 13522
subst 13500 13501 168 13518 13523
mp 13497 13498 13524
intro 13525
mp 13488 13494 13526
intro 13527
mp 13491 13492 13528
intro 13529
mp 13434 1601 13530
intro 13531
mp 13436 13483 13532
intro 13533
dne 13534
mp 13434 1601 13535
intro 13536
gen 13537
mp 378 13423 13538
intro 13539
dne 13540
intro 13541
mp 381 1601 8090
intro 13543
dne 13544
mp 373 13542 13545
mp 13417 1601 13546
intro 13547
gen 13548
mp 384 1601 13549
intro 13550
dne 13551
intro 13552
gen 13553
mp 13361 13406 13554
gen 13555
mp 387 13349 13556
intro 13557
= 8 369
imp 13559 89
all 13560
imp 13561 89
imp 13562 354
imp 315 13563
all 13564
imp 13565 358
imp 13566 89
imp 13567 89
imp 315 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 366 13573
all 13574
imp 216 89
all 13576
imp 13577 89
imp 13578 354
imp 315 13579
all 13580
imp 13581 200
imp 13582 89
imp 13583 89
imp 315 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
ind 366
= 59 168
imp 13591 89
all 13592
imp 13593 89
imp 13578 13594
imp 315 13595
all 13596
imp 102 89
imp 13597 13598
imp 13599 89
imp 13600 89
imp 306 13601
imp 13602 89
spec 13587 193 1601
= 302 0
imp 13605 89
all 13606
imp 13607 89
spec 181 0 1601
imp 108 315
imp 311 13610
all 13611
spec 125 51 1601
spec 13612 1 13613
spec 13611 0 13614
mp 315 13615 1601
mp 13578 13616 1601
mp 13608 13609 13617
intro 13618
dne 13619
intro 13620
intro 13621
gen 13622
mp 13597 1601 13623
mp 102 13624 7718
intro 13625
mp 13600 13387 13626
intro 13627
mp 13603 13604 13628
intro 13629
mp 13589 13590 13630
= 8 632
imp 13632 89
all 13633
imp 13634 89
imp 13635 354
imp 315 13636
all 13637
imp 706 89
imp 13638 13639
imp 13640 89
imp 13641 89
imp 315 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
* 5 168
= 302 13648
imp 13649 89
all 13650
imp 13651 89
* 17 369
= 59 13653
imp 13654 89
all 13655
imp 13656 89
imp 13562 13657
imp 315 13658
all 13659
= 113 13648
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13660 13665
imp 13666 89
imp 13667 89
imp 13652 13668
imp 13669 89
spec 13645 12927 1601
= 302 168
imp 13672 89
all 13673
imp 13674 89
spec 322 1 1601
spec 321 6 13676
mp 315 13677 1601
spec 306 5 1601
mp 13675 13678 13679
mp 13652 1601 13680
imp 13507 89
= 70 112
imp 13683 89
all 13684
imp 13685 89
= 70 148
imp 13687 89
all 13688
imp 13689 89
imp 13686 13690
spec 335 1 1601
spec 334 5 13692
spec 13691 168 13693
imp 434 487
imp 315 13695
spec 13696 1 1601
mp 315 13697 1601
spec 337 17 10981
spec 209 168 8448
mp 13562 13700 1601
mp 13682 13701 1601
mp 373 13699 13702
mp 350 13698 13703
mp 354 13694 13704
mp 13657 1601 13705
intro 13706
= 64 13648
spec 13655 5 1601
= 1688 13653
subst 2488 1 168 1601 2633
* 1 369
= 374 13712
spec 66 168 1601
spec 13713 5 13714
subst 13710 168 1 13711 13715
mp 13708 13709 13716
intro 13717
mp 13657 1601 13718
intro 13719
mp 13682 13707 13720
intro 13721
dne 13722
intro 13723
intro 13724
gen 13725
mp 13660 1601 13726
= 8 13648
imp 13728 89
all 13729
imp 13730 89
spec 1636 1 1638
spec 8615 12927 13732
mp 121 13733 1601
spec 345 1 1601
spec 344 6 13735
mp 13675 13736 13679
mp 13731 13734 13737
mp 13664 13727 13738
intro 13739
mp 13667 13681 13740
intro 13741
mp 13670 13671 13742
intro 13743
intro 13744
mp 121 1601 1601
intro 13746
intro 13747
mp 359 1601 13748
intro 13749
dne 13750
mp 121 13745 13751
intro 13752
mp 357 1601 1601
intro 13754
intro 13755
mp 359 1601 13756
intro 13757
dne 13758
mp 357 13753 13759
intro 13760
mp 360 1601 1601
intro 13762
intro 13763
mp 362 1601 13764
intro 13765
dne 13766
mp 360 13761 13767
intro 13768
mp 362 1601 7021
intro 13770
dne 13771
mp 315 13769 13772
intro 13773
mp 363 13774 1601
mp 13647 1601 13775
intro 13776
gen 13777
mp 365 1601 13778
intro 13779
dne 13780
intro 13781
gen 13782
mp 13575 13631 13783
gen 13784
mp 368 13558 13785
intro 13786
+ 9121 1
= 13788 69
imp 13789 89
all 13790
imp 13791 89
= 25 9121
imp 13793 89
all 13794
imp 13795 89
= 113 9962
imp 13797 89
all 13798
imp 13799 89
+ 9962 1
= 13801 5
imp 13802 89
all 13803
imp 13804 89
imp 13805 121
imp 13800 13806
spec 8616 9118 8617
spec 13807 59 13808
= 5 9118
spec 8455 9118 8456
= 1 9121
refl 9118
law 13813
subst 13812 9118 5 9144 13814
mp 13810 13811 13815
mp 13796 13809 13816
= 13801 148
imp 13818 89
all 13819
imp 13820 89
imp 315 13821
imp 1695 13822
= 147 9973
imp 13824 89
all 13825
imp 13826 89
imp 108 13827
imp 8655 13828
all 13829
= 1625 112
imp 13831 89
all 13832
imp 13833 89
+ 2813 1
= 13835 148
imp 13836 89
all 13837
imp 13838 89
imp 108 13839
imp 13834 13840
all 13841
all 13842
spec 157 5 1601
spec 13843 5 13844
spec 13830 51 13845
spec 13823 1 13846
mp 7056 13847 7058
mp 315 13848 1601
mp 13792 13817 13849
intro 13850
gen 13851
gen 13852
mp 346 13787 13853
intro 13854
+ 11698 1
= 13856 11696
imp 13857 89
all 13858
imp 13859 89
= 9840 18
imp 13861 89
all 13862
imp 13863 89
imp 13864 8613
all 13865
spec 166 5 1601
spec 13866 1 13867
spec 164 51 13868
= 169 11696
imp 13870 89
all 13871
imp 13872 89
= 13856 168
imp 13874 89
all 13875
imp 13876 89
+ 10124 1
= 13878 369
imp 13879 89
all 13880
imp 13881 89
= 13878 5
imp 13883 89
all 13884
imp 13885 89
imp 4967 13886
imp 13882 13887
+ 9298 1
= 13889 17
imp 13890 89
all 13891
imp 13892 89
= 13889 5
imp 13894 89
all 13895
imp 13896 89
imp 108 13897
imp 13893 13898
all 13899
spec 125 11696 1601
spec 13900 6 13901
spec 13888 11728 13902
= 11696 6
imp 11700 13886
spec 110 11696 1601
spec 13905 6 13906
subst 13507 6 9286 11717 13509
subst 11700 9286 6 13908 11697
mp 13904 13907 13909
mp 13877 13903 13910
= 7 11696
imp 13912 89
all 13913
imp 13914 89
= 736 168
imp 13916 89
all 13917
imp 13918 89
imp 186 4967
imp 13919 13920
spec 4980 193 4981
spec 13921 11728 13922
mp 173 13923 1601
= 193 11728
imp 11727 186
spec 110 193 1601
spec 13926 11728 13927
subst 11731 11728 302 11730 11745
subst 11727 302 11728 13929 11747
mp 13925 13928 13930
mp 13915 13924 13931
mp 13873 13911 13932
mp 13860 13869 13933
intro 13934
gen 13935
gen 13936
mp 339 13855 13937
intro 13938
= 2486 419
imp 13940 89
all 13941
imp 13942 89
* 112 64
= 13944 69
spec 13941 64 1601
* 127 2808
= 13947 1
* 324 5
* 9973 17
= 13950 1688
refl 13949
law 13952
subst 13951 324 17 1601 13953
= 1 13950
spec 10480 1 10481
spec 10008 5 13956
subst 13955 13949 13944 13957 13953
subst 13948 13949 69 13954 13958
mp 13945 13946 13959
intro 13960
mp 13943 1601 13961
intro 13962
gen 13963
mp 327 1601 13964
intro 13965
dne 13966
intro 13967
gen 13968
gen 13969
gen 13970
mp 336 13939 13971
intro 13972
+ 11261 1
= 13974 69
imp 13975 89
all 13976
imp 13977 89
= 302 11261
imp 13979 89
all 13980
imp 13981 89
= 13974 5
imp 13983 89
all 13984
imp 13985 89
imp 13986 315
imp 13982 13987
spec 13612 11261 13613
spec 13988 59 13989
= 51 11261
= 51 1
imp 13992 315
spec 110 51 1601
spec 13993 11261 13994
= 1 11261
refl 11261
law 13997
subst 13996 11261 51 11276 13998
mp 13991 13995 13999
mp 13982 13990 14000
= 13974 148
imp 14002 89
all 14003
imp 14004 89
imp 315 14005
imp 564 14006
= 1702 9973
imp 14008 89
all 14009
imp 14010 89
imp 108 14011
imp 430 14012
all 14013
spec 1710 5 1711
spec 14014 51 14015
spec 14007 1 14016
mp 311 14017 1601
mp 315 14018 1601
mp 13978 14001 14019
intro 14020
intro 14021
gen 14022
gen 14023
mp 323 13973 14024
intro 14025
imp 97 306
spec 175 0 1601
spec 14027 1 14028
mp 97 14029 10754
gen 14030
mp 307 14026 14031
intro 14032
= 51 240
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 238 14038
imp 14039 89
= 51 259
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 257 14045
imp 14046 89
= 51 278
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 276 14052
imp 14053 89
imp 14047 14054
imp 251 14055
all 14056
all 14057
imp 14040 89
imp 14058 14059
imp 14060 89
imp 14061 89
imp 14040 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
spec 299 51 1601
s 11261
= 232 14069
imp 14070 89
all 14071
imp 14072 89
* 1 14069
+ 14074 51
= 51 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14073 14080
imp 14081 89
* 168 51
s 14083
= 7 14084
imp 14085 89
all 14086
imp 14087 89
* 1 14084
+ 14089 5
= 51 14090
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 14088 14095
imp 14096 89
* 270 51
s 14098
= 269 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 267
= 51 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
imp 14097 14112
imp 251 14113
all 14114
all 14115
imp 14082 89
imp 14116 14117
imp 14118 89
imp 14119 89
imp 14082 14120
imp 14121 89
spec 14065 51 1601
+ 231 0
= 14124 14069
spec 14071 0 1601
= 14124 1
+ 51 51
= 1 14069
= 14069 1
= 1 14128
= 14128 1
+ 51 0
s 14133
= 14134 193
add0 51
law 14136
refl 14134
law 14138
subst 14135 14133 51 14137 14139
addS 51 0
law 14141
subst 14132 14134 231 14140 14142
refl 14128
law 14144
subst 14131 14128 231 14143 14145
= 14069 193
refl 14069
law 14148
subst 14147 11261 51 11276 14149
subst 14130 231 14128 14146 14150
subst 14129 14069 14128 14151 14149
+ 14128 0
add0 14128
law 14154
= 14124 11733
refl 14124
law 14157
subst 14156 231 14128 14146 14158
subst 14127 14153 14128 14155 14159
subst 14127 14128 14069 14152 14160
mp 14125 14126 14161
intro 14162
mp 14073 1601 14163
* 0 14069
+ 14165 51
= 51 14166
spec 14077 0 1601
= 1 14166
= 14166 1
+ 0 51
spec 3 51 1601
= 14166 11728
= 14165 1
* 0 14128
spec 49 14128 1601
= 14165 48
refl 14165
law 14178
subst 14177 14069 14128 14151 14179
subst 14174 14175 0 14176 14180
refl 14166
law 14182
subst 14173 14165 0 14181 14183
subst 14170 14171 51 14172 14184
subst 14169 14166 51 14185 14183
mp 14167 14168 14186
intro 14187
mp 14079 14164 14188
intro 14189
mp 14082 1601 14190
mp 14116 1601 7120
mp 14082 14192 14190
intro 14193
mp 14119 14191 14194
intro 14195
mp 14122 14123 14196
intro 14197
mp 14067 14068 14198
intro 14199
mp 301 14033 14200
intro 14201
imp 117 89
= 221 220
* 112 193
= 220 14205
= 17 112
imp 14206 14207
imp 1311 14208
= 14205 221
= 112 5
imp 14210 14211
imp 8613 14212
all 14213
spec 226 5 1601
spec 14214 17 14215
spec 14209 1 14216
imp 13639 434
spec 206 17 1601
spec 14218 5 14219
mp 14203 14220 1601
mp 446 14217 14221
* 112 6
= 1 14223
refl 220
law 14225
subst 14224 220 221 1601 14226
mp 14204 14222 14227
subst 1762 5 17 14228 2379
mp 37 1601 14229
intro 14230
= 14205 220
imp 14232 2737
imp 132 14233
* 127 193
= 14235 221
= 127 5
imp 14236 14237
imp 1629 14238
all 14239
spec 226 17 1601
spec 14240 5 14241
spec 14234 1 14242
mp 117 14243 1601
mp 222 14244 1601
mp 37 1601 14245
intro 14246
mp 14203 14231 14247
intro 14248
dne 14249
intro 14250
gen 14251
gen 14252
gen 14253
mp 230 14202 14254
intro 14255
= 12927 0
= 127 128
= 1 9304
refl 10128
law 14260
subst 14259 10128 112 10132 14261
subst 14258 0 1 13245 14262
subst 2799 113 17 1601 14263
intro 14264
= 13503 0
= 9791 0
imp 14267 191
spec 218 64 1601
spec 14268 1 14269
+ 2808 5
= 14271 1
= 1 13648
mulS 1 5
law 14274
refl 12927
law 14276
subst 14273 12927 13503 14275 14277
subst 14272 12927 0 1601 14278
mp 14266 14270 14279
mp 191 14265 14280
intro 14281
+ 14223 12927
+ 14223 0
= 14283 14284
+ 1 13648
= 14286 11733
= 13648 0
imp 14287 14288
+ 1 13653
= 14290 13
= 13653 5
imp 14291 14292
all 14293
spec 46 12927 1601
spec 14294 0 14295
spec 14289 14223 14296
* 127 168
+ 14298 13648
= 14299 1
* 113 6
* 6670 168
= 14302 1
* 17 6
* 112 168
= 14305 1
+ 14298 0
= 1 14307
add0 14223
law 14309
refl 14284
law 14311
subst 14308 14284 14223 14310 14312
= 1 14298
refl 14223
law 14315
subst 14314 14223 14304 1601 14316
subst 14306 14223 14284 14313 14317
* 1 168
= 14302 14319
refl 14301
law 14321
subst 14320 113 17 1601 14322
subst 14303 14304 14284 14318 14323
+ 1653 112
+ 64 14325
+ 1 14326
= 1 14302
* 6857 9286
+ 5 127
* 14330 11680
= 14331 1
+ 1 64
+ 14333 14325
+ 11960 1
+ 5 9791
= 14335 14336
spec 22 64 9067
spec 14337 14325 14338
* 1 9286
* 112 9286
+ 14340 14341
* 5 11680
* 127 11680
+ 14343 14344
= 14345 1
+ 14333 14341
+ 11960 14344
= 14348 14335
= 14344 1
+ 112 1653
spec 9523 1653 9524
+ 9962 148
* 127 51
+ 14354 146
= 14355 1
+ 112 148
+ 127 146
= 14358 128
refl 14357
law 14360
subst 14359 148 1653 10505 14361
= 14355 12270
spec 53 112 1601
refl 14353
law 14365
subst 14363 9962 112 14364 14366
subst 14356 14357 14351 14362 14367
* 127 302
+ 14354 2486
= 14369 14370
spec 12038 51 12039
spec 14371 5 14372
subst 14350 14353 14351 14368 14373
subst 14350 14351 14325 14352 14374
refl 14347
law 14376
subst 14349 14341 14325 14375 14377
+ 1 14344
= 14345 14379
= 14343 1
+ 52 64
+ 9118 2808
+ 1 2808
= 14383 14384
refl 14382
law 14386
subst 14385 52 1 9180 14387
spec 9187 5 9188
subst 14381 14382 14333 14388 14389
refl 14342
law 14391
subst 14380 14340 14333 14390 14392
subst 14346 14347 14334 14378 14393
* 14330 1
+ 59 2486
= 14395 14396
spec 79 112 9198
spec 14397 9286 14398
subst 14332 14342 14334 14394 14399
subst 14332 14334 14327 14339 14400
* 6857 6
* 14330 168
= 14403 14395
refl 14402
law 14405
subst 14404 6 9286 11717 14406
spec 9523 1 9524
subst 14320 113 6857 14408 14322
subst 14303 14402 14329 14407 14409
subst 14303 14329 14327 14401 14410
subst 14328 14301 14327 14411 14322
+ 14325 14333
+ 1663 127
+ 14414 11960
= 14415 1
+ 64 112
+ 1 14417
+ 1653 14418
+ 2808 127
+ 5 14420
+ 1663 14421
= 14422 1
+ 1653 14417
+ 1 14424
+ 1663 14420
+ 5 14426
= 14427 8
+ 1663 9791
+ 2808 1668
= 14429 14430
spec 12162 64 12163
spec 14431 112 14432
refl 14425
law 14434
subst 14428 14424 14326 14433 14435
spec 12162 1 12163
spec 11133 14417 14437
subst 14423 14425 14327 14436 14438
+ 112 14333
+ 1653 14440
+ 127 11960
+ 1663 14442
= 14443 1668
= 14442 1
+ 112 64
+ 1 14446
+ 127 2808
+ 5 14448
= 14449 8
spec 9523 64 9524
refl 14447
law 14452
subst 14450 14446 14417 14451 14453
spec 9545 64 9546
subst 14445 14447 14418 14454 14455
refl 14441
law 14457
subst 14444 14440 14418 14456 14458
+ 14414 1
+ 1663 128
= 14460 14461
+ 9888 5
+ 14463 1
= 14464 12158
all 14465
spec 23 1653 1601
spec 14466 112 14467
spec 14462 14333 14468
subst 14416 14441 14419 14459 14469
subst 14416 14419 14327 14439 14470
+ 14325 12927
+ 14414 13648
= 14473 14460
= 13648 1
= 13648 59
subst 14476 6 9286 11717 14277
subst 14475 14340 14333 14390 14477
refl 14472
law 14479
subst 14474 12927 14333 14478 14480
= 14299 14286
= 14298 1
= 14298 2486
subst 14484 6 9286 11717 14316
subst 14483 14341 14325 14375 14485
refl 14283
law 14487
subst 14482 14223 14325 14486 14488
subst 14300 14472 14413 14481 14489
subst 14300 14413 14327 14471 14490
subst 14300 14327 14301 14412 14491
subst 14300 14301 14284 14324 14492
mp 14285 14297 14493
mp 14257 14282 14494
mp 2737 1601 14495
intro 14496
gen 14497
mp 116 1601 14498
intro 14499
dne 14500
intro 14501
intro 14502
gen 14503
gen 14504
gen 14505
mp 227 14256 14506
intro 14507
+ 5 193
= 14509 0
= 193 0
imp 14510 14511
imp 217 14512
all 14513
= 11733 0
= 0 0
imp 14515 14516
ind 217
refl 0
law 14519
intro 14520
mp 14517 14518 14521
= 9 0
nz 8
law 14524
s 18
= 14526 1
+ 17 6
= 1 14528
addS 5 1
law 14530
refl 14509
law 14532
subst 14529 14509 9 14531 14533
subst 14527 14509 0 1601 14534
mp 14523 14525 14535
intro 14536
dne 14537
intro 14538
intro 14539
gen 14540
mp 14514 14522 14541
gen 14542
mp 219 14508 14543
intro 14544
spec 4980 1 4981
spec 10748 5 14546
spec 5994 1 5995
mp 108 14548 1601
mp 187 14549 1601
mp 186 14547 14550
mp 204 14551 1601
mp 7101 7102 14552
intro 14553
dne 14554
intro 14555
intro 14556
gen 14557
gen 14558
mp 215 14545 14559
intro 14560
mp 192 13242 1601
spec 1303 1 1601
+ 632 5
= 14564 1
= 1 133
refl 135
law 14567
subst 14566 135 17 1601 14568
subst 4594 17 135 14569 4602
= 14564 128
+ 51 6857
+ 112 193
+ 127 6
= 1 14574
= 14574 1
+ 112 302
+ 127 9286
= 14578 1
+ 51 113
+ 51 6670
= 14581 302
refl 14580
law 14583
subst 14582 113 6857 14408 14584
+ 127 302
+ 51 128
= 14586 14587
spec 9535 51 9536
spec 14588 1 14589
subst 14579 14580 14572 14585 14590
= 14574 128
refl 14573
law 14593
subst 14592 193 302 11747 14594
subst 14576 14577 14572 14591 14595
subst 14575 14573 14572 14596 14594
+ 9917 1
+ 9267 5
= 14599 1
+ 9267 1
= 14601 14587
spec 11146 112 11147
spec 14602 1 14603
subst 14600 14580 14572 14585 14604
= 14564 13
refl 736
law 14607
subst 14606 369 9917 10142 14608
subst 14565 14598 14572 14605 14609
subst 14565 14572 14573 14597 14610
subst 14571 193 5 12481 14611
subst 14565 135 17 14570 14612
mp 1264 14563 14613
intro 14614
mp 1305 1601 14615
intro 14616
gen 14617
mp 196 14562 14618
intro 14619
dne 14620
mp 1267 1601 14621
intro 14622
= 112 113
= 1 10128
refl 11703
law 14626
subst 14625 11703 17 12108 14627
subst 14624 0 1 13245 14628
subst 1642 25 5 1601 14629
mp 37 1601 14630
intro 14631
dne 14632
mp 1267 1601 14633
intro 14634
mp 192 14623 14635
intro 14636
dne 14637
mp 1267 1601 14638
intro 14639
gen 14640
mp 107 1601 14641
intro 14642
dne 14643
intro 14644
intro 14645
gen 14646
gen 14647
mp 211 14561 14648
intro 14649
= 8 168
imp 14651 89
all 14652
imp 14653 89
imp 1018 14654
all 14655
imp 206 14656
all 14657
imp 97 89
imp 14659 13578
all 14660
ind 206
mp 97 1601 10754
intro 14663
dne 14664
intro 14665
gen 14666
mp 14661 14662 14667
= 25 369
imp 14669 89
all 14670
imp 14671 89
spec 175 1 1601
spec 174 17 14673
spec 14218 1 1601
= 633 6
imp 14676 89
all 14677
imp 14678 89
imp 706 14679
spec 175 17 1601
spec 14680 1 14681
mp 121 14682 1601
subst 4977 193 5 12481 14683
mp 1267 1601 14684
intro 14685
mp 358 14675 14686
mp 350 14674 14687
subst 13635 193 5 12481 14688
mp 14672 1601 14689
intro 14690
gen 14691
mp 196 14562 14692
intro 14693
dne 14694
mp 14654 1601 14695
intro 14696
spec 97 6 1601
subst 13562 0 1 13245 14698
mp 14654 1601 14699
intro 14700
mp 192 14697 14701
intro 14702
dne 14703
intro 14704
gen 14705
intro 14706
gen 14707
mp 14658 14668 14708
mp 207 14650 14709
intro 14710
imp 14511 89
= 6 193
imp 14713 89
all 14714
imp 14715 89
imp 14712 14716
imp 198 14717
all 14718
imp 14516 89
= 0 193
imp 14721 89
all 14722
imp 14723 89
imp 14720 14724
ind 198
mp 14516 1601 14520
intro 14727
dne 14728
intro 14729
mp 14725 14726 14730
= 193 193
spec 14714 1 1601
refl 193
law 14734
mp 14732 14733 14735
intro 14736
intro 14737
intro 14738
gen 14739
mp 14719 14731 14740
mp 199 14711 14741
intro 14742
mp 186 14547 1601
spec 110 1 1601
spec 109 5 14745
subst 1762 5 1 1601 2379
mp 2488 14746 14747
mp 204 14744 14748
mp 7101 7102 14749
intro 14750
intro 14751
gen 14752
gen 14753
mp 190 14743 14754
intro 14755
nz 1
law 14757
= 14509 11701
+ 1 6
= 14760 11733
= 6 0
imp 14761 14762
+ 1 168
= 14764 13
= 168 5
imp 14765 14766
all 14767
spec 46 193 1601
spec 14768 0 14769
spec 14763 5 14770
= 14528 1
= 1 11703
refl 11701
law 14774
subst 14773 11701 5 11707 14775
subst 11679 5 11701 14776 1601
+ 17 9286
= 14778 1
+ 17 302
= 14780 11689
spec 9376 51 9377
spec 14781 1 14782
subst 14779 10606 11676 11687 14783
= 14528 25
subst 14785 193 302 11747 14533
subst 14772 10605 11676 14784 14786
subst 14772 11676 7 11722 14787
subst 14772 7 11701 14777 14788
mp 14759 14771 14789
mp 14511 14758 14790
mp 89 1601 14791
intro 14792
gen 14793
mp 179 1601 14794
intro 14795
dne 14796
intro 14797
gen 14798
mp 182 14756 14799
intro 14800
spec 13917 1 1601
+ 369 5
= 14803 193
= 1 135
refl 25
law 14806
subst 14805 25 5 1601 14807
subst 1762 5 25 14808 2379
= 14803 1
+ 51 42
s 25
s 135
= 1 14813
= 14813 1
+ 42 51
+ 5 112
+ 14817 51
= 14818 1
+ 1 11680
spec 10607 17 10609
+ 1 11698
+ 5 10124
= 14823 8
refl 14822
law 14825
subst 14824 11698 11680 12103 14826
+ 14817 1
= 14828 9374
spec 22 17 9067
spec 14829 51 14830
subst 14819 14822 14820 14827 14831
subst 14819 14820 14811 14821 14832
s 42
= 1 14818
+ 42 0
s 14836
+ 14817 0
s 14838
= 14839 193
add0 42
law 14841
refl 14837
law 14843
subst 14840 14836 42 14842 14844
addS 42 0
law 14846
subst 14819 14837 14834 14845 14847
refl 14816
law 14849
subst 14835 14816 14834 14848 14850
= 14813 193
spec 6858 1 6859
refl 14812
law 14854
subst 14852 25 42 14853 14855
subst 14815 14834 14816 14851 14856
subst 14815 14816 14811 14833 14857
subst 14814 14812 14811 14858 14855
+ 9917 5
= 14860 1
+ 51 135
= 14862 302
refl 11689
law 14864
subst 14863 25 42 14853 14865
= 14598 14580
spec 11146 17 11147
spec 14867 1 14868
subst 14861 11689 14811 14866 14869
= 14803 13
refl 169
law 14872
subst 14871 168 11680 12118 14873
subst 14810 11688 14811 14870 14874
subst 14810 14811 14812 14859 14875
subst 14804 25 5 14809 14876
mp 170 14802 14877
intro 14878
mp 13919 1601 14879
intro 14880
gen 14881
mp 107 1601 14882
intro 14883
dne 14884
intro 14885
gen 14886
gen 14887
mp 176 14801 14888
intro 14889
spec 130 1 1601
+ 113 5
= 14892 18
= 9840 113
= 6670 112
imp 14894 14895
= 6548 8
= 6547 5
imp 14897 14898
all 14899
spec 40 113 1601
spec 14900 17 14901
spec 14896 5 14902
+ 6670 17
= 14904 1
+ 1 14817
+ 133 5
= 1 14907
= 14907 1
+ 17 127
+ 14910 5
= 14911 1
+ 5 6857
spec 32 112 9392
+ 17 6670
= 14915 25
refl 9374
law 14917
subst 14916 113 6857 14408 14918
+ 14910 1
+ 17 128
= 14920 14921
spec 9025 112 9026
spec 14922 1 14923
subst 14912 9374 14913 14919 14924
subst 14912 14913 14906 14914 14925
= 14907 13
spec 9523 5 9524
refl 159
law 14929
subst 14927 135 14817 14928 14930
subst 14909 14828 14906 14926 14931
subst 14908 159 14906 14932 14930
+ 6857 5
+ 14330 17
= 14935 1
+ 1 135
+ 5 133
= 14938 8
refl 14937
law 14940
subst 14939 135 14817 14928 14941
+ 14330 1
= 14943 9544
spec 22 112 9067
spec 14944 5 14945
subst 14936 14937 14906 14942 14946
= 14904 42
refl 14892
law 14949
subst 14948 113 6857 14408 14950
subst 14905 14934 14906 14947 14951
subst 14905 14906 159 14933 14952
subst 14905 159 18 1601 14953
mp 14893 14903 14954
mp 114 14891 14955
intro 14956
mp 132 1601 14957
intro 14958
gen 14959
mp 162 1601 14960
intro 14961
dne 14962
intro 14963
gen 14964
gen 14965
gen 14966
mp 167 14890 14967
intro 14968
* 435 112
+ 14970 1
= 14971 146
imp 14972 89
all 14973
imp 14974 89
* 583 127
+ 14976 1
= 14977 14970
imp 14978 89
all 14979
imp 14980 89
+ 1653 2486
+ 14970 14982
= 14983 146
spec 14979 14982 1601
+ 1663 64
+ 14976 14986
= 14987 2842
= 1 8916
refl 546
law 14990
subst 14989 546 127 1601 14991
subst 4074 127 546 14992 4237
* 8916 5
+ 1663 14994
+ 14976 14995
* 8916 1
= 14996 14997
= 1 6670
refl 113
law 15000
subst 14999 113 17 1601 15001
subst 4594 17 113 15002 4602
= 14996 1
+ 1653 9888
+ 4006 15005
+ 64 15006
* 546 113
* 8916 6670
= 1 15009
= 15009 1
+ 5 435
* 15012 6857
+ 17 583
* 15014 14330
= 15015 1
+ 64 1653
+ 4006 9888
+ 15017 15018
+ 2808 1663
* 127 583
+ 3727 15021
+ 15020 15022
= 15023 1
+ 1653 15018
+ 64 15025
+ 1663 15022
+ 2808 15027
= 15028 9791
+ 1663 8995
+ 3727 1668
= 15030 15031
spec 12162 4006 12163
spec 15032 9888 15033
refl 15026
law 15035
subst 15029 15025 15006 15034 15036
+ 15020 1
= 15038 14430
spec 9908 1653 9909
spec 15039 15018 15040
subst 15024 15026 15007 15037 15041
* 5 6857
* 435 6857
+ 15043 15044
* 17 14330
* 583 14330
+ 15046 15047
= 15048 1
+ 15017 15044
+ 15020 15047
= 15051 15038
= 15047 1
+ 9283 14970
+ 3735 14976
= 15055 1
+ 4006 14970
+ 3727 14976
= 15058 8995
spec 2819 112 2820
refl 15057
law 15061
subst 15059 14970 9888 15060 15062
+ 1 14976
= 15055 15064
refl 15054
law 15066
subst 15065 9283 4006 9608 15067
subst 15056 15057 15018 15063 15068
* 583 8
+ 3735 2791
= 15070 15071
* 590 8
+ 2852 2790
= 15073 15074
all 15075
spec 74 435 1601
spec 15076 1 15077
spec 15072 112 15078
subst 15053 15054 15018 15069 15079
refl 15050
law 15081
subst 15052 15044 15018 15080 15082
+ 1 15047
= 15048 15084
= 15046 1
+ 59 1653
+ 69 1663
= 15088 11982
refl 15087
law 15090
subst 15089 59 64 11191 15091
spec 9135 1 9136
spec 72 112 15093
subst 15086 15087 15017 15092 15094
refl 15045
law 15096
subst 15085 15043 15017 15095 15097
subst 15049 15050 15019 15083 15098
* 15014 1
+ 70 2791
= 15100 15101
* 135 1
+ 324 59
= 15103 15104
all 15105
spec 80 5 1601
spec 15106 435 15107
spec 15102 6857 15108
subst 15016 15045 15019 15099 15109
subst 15016 15019 15007 15042 15110
* 15012 113
* 15014 6670
= 15113 15100
refl 15112
law 15115
subst 15114 113 6857 14408 15116
* 1 6670
= 15009 15118
spec 9229 5 9230
refl 15008
law 15121
subst 15119 546 15012 15120 15122
subst 15011 15112 15013 15117 15123
subst 15011 15013 15007 15111 15124
subst 15010 15008 15007 15125 15122
+ 4006 1653
+ 64 15127
+ 9888 15128
+ 3727 1663
+ 2808 15130
+ 15021 15131
= 15132 1
+ 9888 15127
+ 64 15134
+ 15021 15130
+ 2808 15136
= 15137 9791
= 15136 1
+ 9888 1653
+ 4006 15140
+ 15021 1663
+ 3727 15142
= 15143 8995
+ 15021 1
+ 1 15021
= 15145 15146
spec 15 9888 1601
spec 15147 1653 15148
refl 15141
law 15150
subst 15144 15140 15005 15149 15151
+ 15021 8995
+ 3727 15145
= 15153 15154
* 435 590
+ 15156 8
+ 15156 1
+ 5 15158
= 15157 15159
all 15160
spec 34 9888 1601
spec 15161 4006 15162
spec 15155 1653 15163
subst 15139 15141 15006 15152 15164
refl 15135
law 15166
subst 15138 15134 15006 15165 15167
+ 15021 9791
+ 2808 15145
= 15169 15170
spec 15161 64 15162
spec 15171 15127 15172
subst 15133 15135 15007 15168 15173
* 546 1
+ 1653 15175
+ 9888 15176
+ 15021 14995
= 15178 15145
= 14995 1
+ 64 4006
+ 1653 15181
+ 2808 3727
+ 1663 15183
= 15184 1
+ 1653 4006
+ 64 15186
+ 1663 3727
+ 2808 15188
= 15189 9791
spec 11983 4006 11984
refl 15187
law 15192
subst 15190 15186 15127 15191 15193
spec 14431 4006 14432
subst 15185 15187 15128 15194 15195
= 14995 1668
= 14994 1
* 15012 1
* 15014 5
= 15200 1
+ 59 9283
+ 69 3735
= 15203 1
+ 64 9283
+ 2808 3735
= 15206 9791
refl 15205
law 15208
subst 15207 9283 4006 9608 15209
= 15203 9612
refl 15202
law 15212
subst 15211 59 64 11191 15213
subst 15204 15205 15181 15210 15214
spec 15102 1 15108
subst 15201 15202 15181 15215 15216
= 14994 64
refl 15175
law 15219
subst 15218 546 15012 15120 15220
subst 15198 15199 15181 15217 15221
refl 15176
law 15223
subst 15197 15175 15181 15222 15224
subst 15180 15182 15128 15196 15225
refl 15177
law 15227
subst 15179 15176 15128 15226 15228
+ 1 14995
= 14996 15230
+ 14970 15176
refl 15232
law 15233
subst 15231 14970 9888 15060 15234
subst 15004 15177 15129 15229 15235
subst 15004 15129 15007 15174 15236
subst 15004 15007 15008 15126 15237
subst 14998 113 17 15003 15238
subst 14988 546 127 14993 15239
mp 14984 14985 15240
intro 15241
mp 14981 1601 15242
intro 15243
gen 15244
mp 116 1601 15245
intro 15246
dne 15247
mp 14975 1601 15248
intro 15249
gen 15250
mp 131 1601 15251
intro 15252
dne 15253
intro 15254
intro 15255
gen 15256
gen 15257
gen 15258
gen 15259
mp 158 14969 15260
intro 15261
+ 1177 1
= 15263 133
imp 15264 89
all 15265
imp 15266 89
+ 583 127
+ 15268 1
= 15269 1177
imp 15270 89
all 15271
imp 15272 89
+ 1177 8
= 15274 133
spec 15271 8 1601
+ 15268 18
= 15277 6857
+ 8916 1
= 15277 15279
= 15277 1
+ 112 435
+ 5 15282
+ 1 15283
+ 546 113
+ 8916 6670
= 1 15286
= 15286 1
+ 15012 6857
+ 15014 14330
= 15290 1
+ 1 15282
+ 5 15292
spec 32 15282 9392
+ 435 6857
+ 5 15295
+ 583 14330
+ 17 15297
= 15298 25
= 15297 1
+ 1 1177
+ 5 15268
= 15302 8
spec 9229 112 9230
refl 15301
law 15305
subst 15303 1177 15282 15304 15306
+ 583 8
+ 5 1030
= 15308 15309
+ 590 8
+ 5 1814
= 15311 15312
all 15313
spec 34 435 1601
spec 15314 1 15315
spec 15310 112 15316
subst 15300 15301 15292 15307 15317
refl 15296
law 15319
subst 15299 15295 15292 15318 15320
+ 15014 1
+ 17 1030
= 15322 15323
spec 9025 435 9026
spec 15324 6857 15325
subst 15291 15296 15293 15321 15326
subst 15291 15293 15284 15294 15327
+ 15012 113
+ 15014 6670
= 15330 15322
refl 15329
law 15332
subst 15331 113 6857 14408 15333
+ 1 6670
= 15286 15335
refl 15285
law 15337
subst 15336 546 15012 15120 15338
subst 15288 15329 15289 15334 15339
subst 15288 15289 15284 15328 15340
subst 15287 15285 15284 15341 15338
+ 15282 13
+ 127 583
+ 15344 9076
= 15345 1
+ 1 15012
+ 112 15347
+ 5 15014
+ 127 15349
= 15350 1
+ 112 15012
+ 1 15352
+ 127 15014
+ 5 15354
= 15355 8
+ 127 25
= 15357 14921
spec 9535 5 9536
spec 15358 435 15359
refl 15353
law 15361
subst 15356 15352 15283 15360 15362
spec 9545 15012 9546
subst 15351 15353 15284 15363 15364
+ 435 13
+ 112 15366
+ 583 9076
+ 127 15368
= 15369 128
= 15368 1
+ 1 546
+ 5 8916
= 15373 8
refl 15372
law 15375
subst 15374 546 15012 15120 15376
spec 15310 5 15316
subst 15371 15372 15347 15377 15378
refl 15367
law 15380
subst 15370 15366 15347 15379 15381
+ 15344 1
+ 127 1030
= 15383 15384
+ 546 1
= 15386 9532
all 15387
spec 23 112 1601
spec 15388 435 15389
spec 15385 13 15390
subst 15346 15367 15348 15382 15391
subst 15346 15348 15284 15365 15392
+ 15282 8
+ 15344 18
= 15395 15383
refl 15394
law 15397
subst 15396 8 13 9334 15398
+ 1 18
= 15277 15400
refl 15274
law 15402
subst 15401 1177 15282 15304 15403
subst 15281 15394 15343 15399 15404
subst 15281 15343 15284 15393 15405
subst 15281 15284 15285 15342 15406
subst 15280 113 17 15003 15407
subst 15278 546 127 14993 15408
mp 15275 15276 15409
intro 15410
mp 15273 1601 15411
intro 15412
gen 15413
mp 116 1601 15414
intro 15415
dne 15416
mp 15267 1601 15417
intro 15418
gen 15419
mp 131 1601 15420
intro 15421
dne 15422
intro 15423
intro 15424
gen 15425
gen 15426
gen 15427
gen 15428
mp 145 15262 15429
intro 15430
= 9543 17
spec 13832 8 1601
+ 435 18
= 15434 1
= 15434 13
= 1 6547
subst 15437 6670 112 1601 6677
refl 112
law 15439
subst 10936 112 6670 15438 15440
+ 1 14330
+ 6547 5
= 1 15443
= 15443 1
+ 6854 5
= 15446 1
+ 5 4212
spec 32 127 9392
+ 17 546
= 15450 25
spec 9299 1 9300
refl 9544
law 15453
subst 15451 128 4212 15452 15454
+ 6854 1
+ 17 1625
= 15456 15457
spec 9025 127 9026
spec 15458 1 15459
subst 15447 9544 15448 15455 15460
subst 15447 15448 15442 15449 15461
= 15443 13
spec 9299 5 9300
refl 9840
law 15465
subst 15463 6670 14330 15464 15466
subst 15445 14943 15442 15462 15467
subst 15444 9840 15442 15468 15466
+ 127 13
+ 435 9076
= 15471 1
+ 5 6547
= 15473 8
refl 15335
law 15475
subst 15474 6670 14330 15464 15476
all 15310
spec 34 127 1601
spec 15478 1 15479
spec 9534 5 15480
subst 15472 15335 15442 15477 15481
= 15434 1625
refl 9543
law 15484
subst 15483 8 13 9334 15485
subst 15435 15470 15442 15482 15486
subst 15435 15442 9840 15469 15487
subst 15436 6670 112 15441 15488
subst 15435 113 17 15003 15489
mp 15432 15433 15490
intro 15491
mp 13834 1601 15492
intro 15493
gen 15494
mp 116 1601 15495
intro 15496
dne 15497
mp 8613 1601 15498
intro 15499
gen 15500
mp 116 1601 15501
intro 15502
dne 15503
intro 15504
intro 15505
gen 15506
gen 15507
gen 15508
mp 126 15431 15509
intro 15510
= 11701 1
spec 106 0 1601
= 11703 1
subst 15514 5 1 1601 11707
mp 15512 15513 15515
intro 15516
intro 15517
gen 15518
gen 15519
mp 111 15511 15520
intro 15521
= 11728 193
spec 100 51 1601
= 1 6
subst 15525 193 302 11747 14735
subst 11732 302 193 15526 11730
mp 15523 15524 15527
intro 15528
gen 15529
mp 103 15522 15530
intro 15531
spec 95 1 1601
spec 3 1 1601
mp 3 15533 15534
intro 15535
gen 15536
mp 98 15532 15537
intro 15538
= 11733 1
spec 90 0 1601
mp 15540 15541 11737
intro 15542
gen 15543
mp 93 15539 15544
intro 15545
* 69 193
* 17 221
= 15547 15548
imp 84 15549
all 15550
* 59 0
* 1 0
* 5 15553
= 15552 15554
ind 84
* 69 0
= 15557 1
* 5 0
* 17 0
= 15560 70
= 1 15559
mul0 1
law 15563
refl 15553
law 15565
subst 15562 15553 0 15564 15566
refl 15559
law 15568
subst 15561 0 15553 15567 15569
= 1 15560
mul0 5
law 15572
subst 15571 15559 0 15573 15569
subst 2747 15559 15554 15570 15574
mul0 59
law 15576
subst 15558 0 15554 15575 15577
mp 15555 15556 15578
* 419 6
= 15580 1
+ 82 69
* 419 5
+ 15583 419
= 15584 1
+ 83 69
+ 12404 419
= 15587 1
+ 59 5
* 17 15589
+ 69 17
* 112 15591
= 15592 324
= 1 14304
mulS 5 1
law 15595
refl 221
law 15597
subst 15594 221 15589 15596 15598
refl 15590
law 15600
subst 15593 15589 221 15599 15601
= 1 15592
+ 69 1
* 112 15604
+ 12404 324
= 15605 15606
spec 9976 59 9977
spec 15607 5 15608
subst 15603 15590 15586 15609 15601
subst 15588 15590 15548 15602 15610
= 15584 11485
refl 15582
law 15613
subst 15612 82 83 1601 15614
subst 15585 15586 15548 15611 15615
mulS 69 1
law 15617
subst 15581 15582 15548 15616 15618
intro 15619
gen 15620
mp 15551 15579 15621
gen 15622
gen 15623
mp 87 15546 15624
intro 15625
+ 112 17
* 15627 5
= 15628 1
* 1 18
* 5 15627
= 15631 1
+ 1688 64
+ 1653 2808
= 15634 1
+ 70 64
+ 148 2808
+ 148 1
= 15637 15638
spec 66 1 1601
spec 65 5 15640
refl 15636
law 15642
subst 15639 64 59 15641 15643
= 15634 14384
spec 65 17 15640
refl 15633
law 15647
subst 15645 1688 70 15646 15648
subst 15635 15636 77 15644 15649
* 5 113
+ 1653 59
= 15651 15652
spec 73 17 9172
spec 15653 5 15654
subst 15632 15633 77 15650 15655
* 15627 1
* 1 15627
= 15657 15658
spec 66 18 1601
spec 15659 1 15660
subst 15629 15630 77 15656 15661
gen 15662
gen 15663
gen 15664
mp 81 15626 15665
intro 15666
* 17 14509
+ 69 220
= 15668 15669
imp 72 15670
all 15671
* 5 11733
+ 59 15559
= 15673 15674
ind 72
* 17 11701
= 15677 1
= 69 1
+ 59 0
+ 69 0
= 15681 15604
refl 15680
law 15683
subst 15682 0 15559 15574 15684
= 1 15681
add0 59
law 15687
subst 15686 15680 59 15688 15684
subst 15679 15680 15674 15685 15689
= 15677 70
refl 15673
law 15692
subst 15691 11733 1 11737 15693
subst 15678 59 15674 15690 15694
mp 15675 15676 15695
* 112 14528
= 15697 1
* 17 9
* 112 14526
= 15700 1
+ 68 17
* 112 18
+ 15703 112
= 15704 1
+ 71 17
+ 419 148
+ 15707 112
= 15708 1
+ 70 17
+ 69 15710
+ 148 112
+ 419 15712
+ 419 1
= 15713 15714
mulS 17 1
law 15716
subst 14224 220 15710 15717 14226
refl 15711
law 15719
subst 15715 15710 220 15718 15720
+ 15707 1
+ 419 15638
= 15722 15723
+ 2400 5
+ 15725 1
+ 2400 8
= 15726 15727
all 15728
spec 23 69 1601
spec 15729 70 15730
spec 15724 17 15731
subst 15709 15711 15669 15721 15732
= 15704 6857
refl 15702
law 15735
subst 15734 68 71 1601 15736
subst 15705 15706 15669 15733 15737
mulS 17 8
law 15739
subst 15701 15702 15669 15738 15740
= 15697 324
refl 15668
law 15743
subst 15742 14509 9 14531 15744
subst 15698 15699 15669 15741 15745
intro 15746
gen 15747
mp 15672 15696 15748
gen 15749
gen 15750
mp 75 15667 15751
intro 15752
= 221 13265
imp 65 15754
all 15755
= 15553 48
ind 65
= 15559 1
* 0 5
= 1 15760
spec 49 1 1601
refl 48
law 15763
subst 15761 48 0 15762 15764
subst 15759 0 48 15765 15564
mp 15757 15758 15766
= 14304 1
= 15591 1
+ 64 5
= 1 6010
spec 62 1 1601
spec 61 5 15772
refl 13265
law 15774
subst 15771 13265 15770 15773 15775
= 15591 42
refl 15589
law 15778
subst 15777 59 64 1601 15779
subst 15769 15770 13265 15776 15780
subst 15768 15589 13265 15781 15596
intro 15782
gen 15783
mp 15756 15767 15784
gen 15785
mp 67 15753 15786
intro 15787
* 6 193
+ 221 193
= 15789 15790
imp 61 15791
all 15792
+ 15553 0
= 13388 15794
ind 61
= 13392 1
+ 15559 0
= 1 15798
add0 15553
law 15800
refl 15794
law 15802
subst 15799 15794 15553 15801 15803
subst 2747 15553 15794 15804 15567
subst 15797 0 15794 15805 13396
mp 15795 15796 15806
* 168 6
= 15808 1
+ 267 168
= 15810 1
+ 60 6
+ 69 5
+ 15813 168
= 15814 1
+ 60 5
s 15816
+ 15813 17
s 15818
= 15819 1
+ 15589 1
s 15821
+ 15591 5
s 15823
= 15824 1
+ 15589 193
+ 15591 6
= 15827 14760
refl 15826
law 15829
subst 15828 15589 221 15599 15830
= 1 15827
addS 15589 1
law 15833
subst 15832 15826 15822 15834 15830
subst 15825 15826 15790 15831 15835
= 15819 193
+ 15813 1
+ 15604 5
= 15838 15839
+ 516 1
+ 15714 5
= 15841 15842
all 15843
spec 29 59 1601
spec 15844 1 15845
spec 15840 5 15846
refl 15817
law 15848
subst 15837 15816 15821 15847 15849
subst 15820 15822 15790 15836 15850
addS 60 5
law 15852
subst 15815 15817 15790 15851 15853
= 15810 14764
subst 15855 58 60 1601 13516
subst 15811 15812 15790 15854 15856
mulS 6 1
law 15858
subst 15809 13514 15790 15857 15859
intro 15860
gen 15861
mp 15793 15807 15862
gen 15863
mp 63 15788 15864
intro 15865
* 51 193
= 15867 193
imp 56 15868
all 15869
* 51 0
= 15871 0
ind 56
mul0 51
law 15874
mp 15872 15873 15875
* 51 6
= 15877 1
+ 55 51
+ 233 51
= 15880 1
+ 55 0
s 15882
+ 233 0
s 15884
= 15885 1
s 55
= 234 193
refl 15887
law 15889
subst 15888 55 1 1601 15890
= 15885 193
add0 55
law 15893
refl 15883
law 15895
subst 15892 15882 55 15894 15896
subst 15886 15887 193 15891 15897
addS 55 0
law 15899
subst 15881 15883 193 15898 15900
mulS 51 1
law 15902
subst 15878 15879 193 15901 15903
intro 15904
gen 15905
mp 15870 15876 15906
mp 57 15866 15907
intro 15908
= 9118 1
+ 15553 1
+ 15559 5
= 15912 1
= 15912 13
refl 15911
law 15915
subst 15914 15553 0 15564 15916
subst 15913 2 1 15534 15917
mulS 1 0
law 15919
subst 15910 15911 1 15918 15920
gen 15921
mp 54 15909 15922
intro 15923
* 0 193
= 15925 0
imp 49 15926
all 15927
* 0 0
= 15929 0
ind 49
mul0 0
law 15932
mp 15930 15931 15933
* 0 6
= 15935 1
+ 48 0
+ 15760 0
= 15938 1
add0 48
law 15940
subst 15939 48 0 1601 15941
mulS 0 1
law 15943
subst 15936 15937 0 15942 15944
intro 15945
gen 15946
mp 15928 15934 15947
mp 50 15924 15948
intro 15949
= 113 25
imp 15951 2737
= 128 8
imp 15953 14237
all 15954
spec 40 17 1601
spec 15955 5 15956
spec 15952 1 15957
= 135 1
= 14817 1
spec 14 5 11729
subst 15960 13 8 15961 1601
subst 15959 42 8 15962 14853
mp 36 15958 15963
intro 15964
gen 15965
gen 15966
gen 15967
mp 47 15950 15968
intro 15969
+ 17 193
= 15971 14509
imp 15972 37
imp 38 15973
all 15974
= 11701 11733
imp 15976 104
ind 38
subst 15514 11733 1 11737 1601
subst 2450 11701 1 15979 14776
intro 15980
mp 15977 15978 15981
= 14812 9
inj 25 8
law 15984
+ 112 6
= 15986 1
subst 15987 14509 9 14531 1601
= 1 15986
addS 17 1
law 15990
refl 15971
law 15992
subst 15989 15971 14812 15991 15993
subst 14815 15971 9 15988 15994
mp 15983 15985 15995
mp 36 1601 15996
intro 15997
intro 15998
gen 15999
mp 15975 15982 16000
gen 16001
gen 16002
mp 41 15970 16003
intro 16004
+ 112 18
= 16006 1
+ 15627 5
= 16008 1
+ 9076 1
+ 17 112
+ 16011 1
= 16012 9818
spec 9025 17 9026
spec 16013 1 16014
= 16008 13
spec 6858 5 6859
refl 19
law 16018
subst 16016 18 9076 16017 16019
subst 16009 16010 31 16015 16020
= 1 16008
+ 15627 1
= 16023 9817
spec 9842 5 9843
spec 16024 1 16025
subst 16022 19 20 16026 16019
subst 16007 19 31 16021 16027
gen 16028
gen 16029
gen 16030
mp 35 16005 16031
intro 16032
+ 17 13
+ 135 17
= 1 16035
spec 9842 1 9843
spec 9024 5 16037
refl 26
law 16039
subst 16036 26 16034 16038 16040
= 16006 113
refl 20
law 16043
subst 16042 8 13 9334 16044
subst 16007 16034 26 16041 16045
subst 16009 20 26 16046 16026
gen 16047
gen 16048
gen 16049
mp 30 16033 16050
intro 16051
+ 18 193
+ 17 14509
= 16053 16054
imp 21 16055
all 16056
+ 8 0
+ 5 11733
= 16058 16059
ind 21
+ 18 0
= 16062 1
= 18 25
= 1 11701
refl 11733
law 16066
subst 16065 11733 1 11737 16067
refl 8
law 16069
subst 16064 1 11733 16068 16070
add0 8
law 16072
subst 16063 8 16059 16071 16073
mp 16060 16061 16074
+ 15627 6
= 16076 1
s 19
s 16008
= 16079 1
s 20
s 16006
= 16082 1
+ 17 9
+ 112 14526
= 16085 113
refl 16084
law 16087
subst 16086 9 14509 14534 16088
= 1 16085
addS 17 8
law 16091
subst 16090 16084 16081 16092 16088
subst 16083 16084 16054 16089 16093
= 16079 193
refl 16078
law 16096
subst 16095 19 20 1601 16097
subst 16080 16081 16054 16094 16098
addS 18 1
law 16100
subst 16077 16078 16054 16099 16101
intro 16102
gen 16103
mp 16057 16075 16104
gen 16105
gen 16106
mp 24 16052 16107
intro 16108
= 14509 11671
imp 14 16110
all 16111
= 11733 2
ind 14
+ 0 5
= 1 16115
refl 2
law 16117
subst 16116 2 1 15534 16118
subst 15512 1 2 16119 11737
mp 16113 16114 16120
s 13
= 1 11674
spec 11 1 1601
spec 10 5 16124
subst 16123 11671 16122 16125 11749
= 14526 193
refl 9
law 16128
subst 16127 8 13 1601 16129
subst 14527 16122 11671 16126 16130
subst 14772 9 11671 16131 14531
intro 16132
gen 16133
mp 16112 16121 16134
gen 16135
mp 16 16109 16136
intro 16137
+ 6 193
s 14509
= 16139 16140
imp 10 16141
all 16142
+ 193 0
= 16144 11734
ind 10
+ 6 0
= 16147 1
subst 14713 1 11733 16068 14735
add0 193
law 16150
subst 16148 193 11734 16149 16151
mp 16145 16146 16152
+ 168 6
= 16154 1
s 7
s 11677
= 16157 1
s 9
s 14526
= 16160 193
refl 16159
law 16162
subst 16161 9 14509 14534 16163
= 16157 193
refl 16156
law 16166
subst 16165 7 9 1601 16167
subst 16158 16159 16140 16164 16168
addS 6 1
law 16170
subst 16155 16156 16140 16169 16171
intro 16172
gen 16173
mp 16143 16153 16174
gen 16175
mp 12 16138 16176
intro 16177
+ 0 193
= 16179 193
imp 3 16180
all 16181
+ 0 0
= 16183 0
ind 3
add0 0
law 16186
mp 16184 16185 16187
+ 0 6
= 16189 1
s 2
s 16115
= 16192 193
refl 16191
law 16194
subst 16193 2 1 1601 16195
addS 0 1
law 16197
subst 16190 16191 193 16196 16198
intro 16199
gen 16200
mp 16182 16188 16201
mp 4 16178 16202"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
