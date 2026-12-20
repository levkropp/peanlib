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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n8
v n3
+ 19 20
v n7
= 21 22
s 11
s 24
+ 25 2
v n1
* 24 27
s 28
= 26 29
imp 30 6
all 31
imp 32 6
* 2 29
+ 34 24
= 10 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 10
+ 43 2
v n12
= 44 45
imp 46 6
all 47
imp 48 6
s 27
+ 50 2
* 43 20
s 52
= 51 53
imp 54 6
all 55
imp 56 6
* 2 53
+ 58 27
= 0 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 57 64
imp 65 6
* 43 27
s 67
+ 68 2
s 43
* 70 20
s 71
= 69 72
imp 73 6
all 74
imp 75 6
* 2 72
+ 77 67
= 0 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
imp 66 85
imp 49 86
all 87
all 88
s 4
+ 90 2
v n10
s 92
* 93 27
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 4
= 10 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 89 109
imp 110 6
imp 111 6
imp 42 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n13
= 44 121
imp 122 6
all 123
imp 124 6
imp 125 86
all 126
all 127
v n11
s 129
* 130 27
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 10 138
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
imp 42 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
= 44 19
imp 158 6
all 159
imp 160 6
imp 161 86
all 162
all 163
s 20
+ 165 2
v n6
s 167
* 168 27
s 169
= 166 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 20
= 10 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 164 184
imp 185 6
imp 186 6
imp 42 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 27 2
* 196 167
= 197 10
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
imp 23 208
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
= 25 11
= 27 11
imp 227 228
+ 24 2
= 230 25
imp 231 6
all 232
imp 233 6
= 51 25
imp 235 6
all 236
imp 237 6
* 25 10
+ 239 2
= 240 0
imp 241 6
imp 238 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 234 247
imp 248 6
imp 229 249
imp 250 6
= 3 10
imp 252 6
all 253
imp 254 6
= 2 11
imp 255 256
+ 10 2
= 258 0
imp 259 6
all 260
imp 261 6
+ 4 20
= 263 22
= 44 92
imp 265 6
all 266
imp 267 6
imp 268 86
all 269
all 270
s 19
* 272 27
s 273
= 3 274
imp 275 6
all 276
imp 277 6
* 2 274
+ 279 0
= 10 280
imp 281 6
all 282
imp 283 6
imp 284 6
imp 278 285
imp 286 6
imp 287 6
imp 271 288
imp 289 6
imp 290 6
imp 42 291
imp 292 6
imp 293 6
all 294
imp 295 6
imp 296 6
all 297
imp 298 6
* 196 0
= 300 10
imp 301 6
imp 195 302
imp 303 6
imp 304 6
imp 299 305
imp 306 6
imp 307 6
imp 120 308
imp 309 6
imp 310 6
imp 264 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
imp 319 6
all 320
imp 321 6
imp 322 6
all 323
imp 324 6
imp 262 325
imp 326 6
imp 257 327
imp 328 6
+ 20 2
= 330 27
imp 331 6
all 332
imp 333 6
imp 329 334
imp 251 335
imp 226 336
all 337
all 338
all 339
all 340
all 341"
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
= 2155 17
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
hyp
imp 1732 89
= 1046 5
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
= 8 446
imp 2572 89
all 2573
imp 2574 89
imp 2571 2575
spec 240 112 2565
spec 2576 127 2577
mp 2566 2578 2565
= 128 17
imp 2580 89
all 2581
imp 2582 89
imp 2463 1306
imp 1675 1381
imp 2585 89
imp 2586 89
imp 2469 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2468 2601
imp 2602 89
imp 2584 2603
imp 2604 89
= 112 0
imp 2570 2606
= 1436 765
* 59 597
= 2609 17
imp 2610 89
imp 1146 2611
imp 2612 89
imp 2613 89
imp 1495 2614
imp 2615 89
imp 2616 89
imp 1675 2617
imp 2618 89
imp 2619 89
imp 2608 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2575 2634
imp 2635 89
imp 2607 2636
imp 2637 89
imp 2300 2606
* 242 127
+ 2640 1
= 2641 590
imp 2642 89
imp 2309 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2305 2648
imp 2649 89
imp 2639 2650
imp 2651 89
= 2352 17
imp 2653 89
all 2654
imp 2655 89
imp 2656 1028
= 25 590
imp 2658 89
all 2659
imp 2660 89
= 1177 798
imp 1249 1152
imp 2663 89
imp 2664 89
imp 2388 2665
imp 2666 89
imp 2667 89
imp 2662 2668
imp 2669 89
imp 2670 89
all 2671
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
imp 2661 2682
imp 2683 89
imp 2657 2684
imp 2685 89
= 2352 127
imp 2687 89
all 2688
imp 2689 89
imp 2690 191
= 128 590
imp 2692 89
all 2693
imp 2694 89
= 1639 798
imp 1699 1272
imp 2697 89
imp 2698 89
imp 2388 2699
imp 2700 89
imp 2701 89
imp 2696 2702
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
imp 2695 2716
imp 2717 89
imp 2691 2718
imp 2719 89
= 2155 5
imp 2721 89
all 2722
imp 2723 89
imp 2720 2724
imp 2686 2725
imp 2531 2726
imp 2652 2727
imp 2300 1028
* 242 446
+ 2730 1
= 2731 597
imp 2732 89
imp 2309 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2305 2738
imp 2739 89
imp 2729 2740
imp 2741 89
= 1023 112
imp 2743 89
all 2744
imp 2745 89
imp 2746 1306
= 113 597
imp 2748 89
all 2749
imp 2750 89
= 1312 1036
imp 1075 1381
imp 2753 89
imp 2754 89
imp 2752 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2751 2769
imp 2770 89
imp 2747 2771
imp 2772 89
= 1023 446
imp 2774 89
all 2775
imp 2776 89
imp 2777 191
= 2155 597
imp 2779 89
all 2780
imp 2781 89
+ 765 112
= 2783 1036
= 637 1650
imp 2785 89
all 2786
imp 2787 89
+ 1655 127
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2788 2794
imp 2795 89
imp 2796 89
imp 1647 2797
imp 2798 89
imp 2799 89
imp 258 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 1272
imp 2809 89
imp 2810 89
imp 1075 2811
imp 2812 89
imp 2813 89
imp 2784 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2782 2828
imp 2829 89
imp 2778 2830
imp 2831 89
imp 2832 108
imp 2773 2833
imp 2468 2834
imp 2742 2835
all 2836
= 2311 765
imp 2838 89
imp 2309 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2305 2844
imp 2845 89
imp 2301 2846
imp 2847 89
+ 1222 1
= 2849 127
imp 2850 89
all 2851
imp 2852 89
imp 2853 1306
= 128 765
imp 2855 89
all 2856
imp 2857 89
= 1639 1179
v n16
= 169 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 297
all 2865
all 2866
s 1076
* 2868 5
s 2869
= 1046 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 446
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
imp 2883 89
imp 2867 2884
imp 2885 89
imp 2886 89
imp 258 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 1702
imp 2896 89
imp 2897 89
imp 2859 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2858 2912
imp 2913 89
imp 2854 2914
imp 2915 89
= 2849 112
imp 2917 89
all 2918
imp 2919 89
imp 2920 191
= 113 765
imp 2922 89
all 2923
imp 2924 89
= 1312 1179
imp 2895 1406
imp 2927 89
imp 2928 89
imp 2926 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2925 2943
imp 2944 89
imp 2921 2945
imp 2946 89
imp 2947 108
imp 2916 2948
imp 132 2949
imp 2848 2950
all 2951
all 2952
= 2311 798
imp 2954 89
imp 2309 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2305 2960
imp 2961 89
imp 2301 2962
imp 2963 89
+ 1187 1
= 2965 127
imp 2966 89
all 2967
imp 2968 89
imp 2969 1306
= 128 798
imp 2971 89
all 2972
imp 2973 89
= 1639 1084
v n17
= 169 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 297
all 2981
all 2982
s 1038
* 2984 5
s 2985
= 1046 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 446
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 2999 89
imp 2983 3000
imp 3001 89
imp 3002 89
imp 258 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 1702
imp 3012 89
imp 3013 89
imp 2975 3014
imp 3015 89
imp 3016 89
all 3017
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
imp 2974 3028
imp 3029 89
imp 2970 3030
imp 3031 89
= 2965 112
imp 3033 89
all 3034
imp 3035 89
imp 3036 191
= 113 798
imp 3038 89
all 3039
imp 3040 89
= 1312 1084
imp 3011 1406
imp 3043 89
imp 3044 89
imp 3042 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3041 3059
imp 3060 89
imp 3037 3061
imp 3062 89
imp 3063 108
imp 3032 3064
imp 132 3065
imp 2964 3066
all 3067
all 3068
all 3069
spec 2498 127 2565
spec 3070 1 3071
spec 2953 17 3072
spec 2837 112 3073
spec 2728 5 3074
mp 2322 3075 2565
= 740 5
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
= 637 5
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3086 445
spec 240 17 2565
spec 3087 1 3088
= 1046 446
imp 3090 89
all 3091
imp 3092 89
spec 181 127 2565
* 242 380
+ 3095 1
= 3096 446
imp 3097 89
all 3098
imp 3099 89
= 1046 3095
imp 3101 89
all 3102
imp 3103 89
* 242 636
= 2352 3105
imp 3106 89
all 3107
imp 3108 89
+ 3105 1
= 3110 5
imp 3111 89
all 3112
imp 3113 89
= 2352 5
imp 3115 89
all 3116
imp 3117 89
imp 3114 3118
imp 3109 3119
= 1023 17
imp 3121 89
all 3122
imp 3123 89
= 1023 5
imp 3125 89
all 3126
imp 3127 89
imp 108 3128
imp 3124 3129
all 3130
* 242 168
spec 125 636 2565
spec 3131 3132 3133
spec 3120 127 3134
imp 2300 191
* 242 5
+ 3137 1
= 3138 590
imp 3139 89
imp 2309 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 2305 3145
imp 3146 89
imp 3136 3147
imp 3148 89
* 242 6
= 2352 3150
imp 3151 89
all 3152
imp 3153 89
imp 3149 3154
imp 2305 3155
= 2174 597
imp 3157 89
imp 501 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 322 3163
imp 3164 89
imp 2289 3165
imp 3166 89
= 1023 2512
imp 3168 89
all 3169
imp 3170 89
imp 3167 3171
imp 322 3172
all 3173
spec 2520 127 2565
spec 3174 242 3175
spec 3156 17 3176
spec 317 51 2565
mp 2305 3177 3178
mp 2322 3179 2565
mp 3104 3135 3180
+ 380 380
+ 3182 1
= 3183 446
imp 3184 89
all 3185
imp 3186 89
= 3096 3182
imp 3188 89
all 3189
imp 3190 89
+ 636 636
= 3110 3192
imp 3193 89
all 3194
imp 3195 89
+ 3192 1
= 3197 5
imp 3198 89
all 3199
imp 3200 89
imp 3201 3114
imp 3196 3202
* 242 638
+ 3204 1
= 3205 17
imp 3206 89
all 3207
imp 3208 89
= 3205 5
imp 3210 89
all 3211
imp 3212 89
imp 108 3213
imp 3209 3214
all 3215
+ 168 168
spec 125 3132 2565
spec 3216 3217 3218
spec 3203 127 3219
= 3132 3217
= 3095 1
imp 3222 3114
spec 110 3132 2565
spec 3223 3217 3224
+ 17 17
+ 51 3226
+ 51 3227
= 1 3182
= 3182 1
+ 51 17
+ 3231 3231
+ 51 112
+ 3233 3233
= 3234 1
+ 17 3231
+ 51 3236
+ 112 3233
+ 51 3238
= 3239 313
+ 112 313
+ 51 113
= 3241 3242
+ 127 8
+ 5 128
= 3244 3245
all 3246
spec 34 17 2565
spec 3247 51 3248
spec 3243 17 3249
refl 3237
law 3251
subst 3240 3236 3227 3250 3252
+ 3233 1
= 3254 3242
+ 51 5
+ 3256 1
+ 51 8
= 3257 3258
all 3259
spec 23 51 2565
spec 3260 17 3261
spec 3255 3231 3262
subst 3235 3237 3228 3253 3263
+ 3231 168
+ 3233 380
= 3266 3254
= 380 1
+ 17 51
+ 1 112
= 113 3270
spec 15 17 2565
spec 3271 51 3272
+ 112 51
= 1 3274
= 3274 1
+ 17 0
s 3277
+ 112 0
s 3279
= 3280 193
add0 17
law 3282
refl 3278
law 3284
subst 3281 3277 17 3283 3285
addS 17 0
law 3287
subst 3276 3278 168 3286 3288
refl 3269
law 3290
subst 3275 3269 168 3289 3291
subst 3268 3269 3231 3273 3292
refl 3265
law 3294
subst 3267 168 3231 3293 3295
+ 1 380
= 3182 3297
refl 3217
law 3299
subst 3298 168 3231 3293 3300
subst 3230 3265 3232 3296 3301
subst 3230 3232 3228 3264 3302
subst 3229 3217 3228 3303 3300
+ 51 51
* 3305 3231
* 3305 3233
= 3307 1
* 51 3231
+ 3309 3309
* 51 3233
+ 3311 3311
= 3312 1
+ 3231 3309
+ 3233 3311
= 3315 3254
= 3311 1
* 51 51
* 51 17
+ 3318 3319
* 51 112
+ 3318 3321
= 3322 1
+ 51 3319
+ 51 3321
= 3325 313
spec 56 17 2565
refl 3324
law 3328
subst 3326 3319 17 3327 3329
+ 1 3321
= 3322 3331
spec 56 51 2565
refl 3320
law 3334
subst 3332 3318 51 3333 3335
subst 3323 3324 3231 3330 3336
* 51 313
+ 3318 55
= 3338 3339
* 51 8
+ 244 55
= 3341 3342
all 3343
spec 74 51 2565
spec 3344 51 3345
spec 3340 17 3346
subst 3317 3320 3231 3337 3347
refl 3314
law 3349
subst 3316 3309 3231 3348 3350
+ 1 3311
= 3312 3352
refl 3310
law 3354
subst 3353 3309 3231 3348 3355
subst 3313 3314 3232 3351 3356
* 3305 1
+ 55 55
= 3358 3359
* 3256 1
+ 55 59
= 3361 3362
all 3363
spec 80 51 2565
spec 3364 51 3365
spec 3360 3231 3366
subst 3308 3310 3232 3357 3367
subst 3308 3232 3228 3264 3368
* 3305 168
* 3305 380
= 3371 3358
refl 3370
law 3373
subst 3372 168 3231 3293 3374
* 1 380
= 3095 3376
= 1 3305
= 3305 1
+ 51 0
s 3380
= 3381 193
add0 51
law 3383
refl 3381
law 3385
subst 3382 3380 51 3384 3386
addS 51 0
law 3388
subst 3379 3381 242 3387 3389
refl 3305
law 3391
subst 3378 3305 242 3390 3392
refl 3132
law 3394
subst 3377 242 3305 3393 3395
subst 3222 3370 3306 3375 3396
subst 3222 3306 3228 3369 3397
subst 3222 3228 3217 3304 3398
mp 3221 3225 3399
mp 3191 3220 3400
+ 590 5
+ 3402 1
= 3403 446
imp 3404 89
all 3405
imp 3406 89
= 3183 3402
imp 3408 89
all 3409
imp 3410 89
+ 597 17
= 3197 3412
imp 3413 89
all 3414
imp 3415 89
+ 3412 1
= 3417 5
imp 3418 89
all 3419
imp 3420 89
imp 3421 3201
imp 3416 3422
+ 638 638
+ 3424 1
= 3425 17
imp 3426 89
all 3427
imp 3428 89
= 3425 5
imp 3430 89
all 3431
imp 3432 89
imp 108 3433
imp 3429 3434
all 3435
spec 125 3217 2565
spec 3436 2155 3437
spec 3423 127 3438
= 740 590
imp 3440 89
all 3441
imp 3442 89
= 637 597
imp 3444 89
all 3445
imp 3446 89
+ 597 5
= 3197 3448
imp 3449 89
all 3450
imp 3451 89
imp 3085 3452
imp 3447 3453
= 1046 765
imp 3455 89
all 3456
imp 3457 89
+ 638 17
+ 3459 1
+ 765 5
= 3460 3461
imp 3462 89
all 3463
imp 3464 89
imp 108 3465
imp 3458 3466
all 3467
= 2352 112
imp 3469 89
all 3470
imp 3471 89
+ 848 17
+ 3473 1
= 3474 135
imp 3475 89
all 3476
imp 3477 89
imp 108 3478
imp 3472 3479
all 3480
all 3481
spec 144 168 2565
spec 3482 446 3483
spec 3468 168 3484
spec 3454 1 3485
= 1030 112
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
+ 597 1
= 3492 5
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
= 7 597
imp 3498 89
all 3499
imp 3500 89
imp 3497 3501
spec 236 446 2565
spec 3502 17 3503
mp 3491 3504 2565
mp 3443 3486 3505
mp 3080 3506 2565
mp 3411 3439 3507
= 3402 1
imp 3509 3421
spec 110 2155 2565
spec 3510 127 3511
mp 2156 3512 2565
mp 3407 3508 3513
mp 3187 3401 3514
mp 3100 3181 3515
mp 3093 3094 3516
intro 3517
mp 3081 3089 3518
mp 361 3076 3519
= 1046 590
imp 3521 89
all 3522
imp 3523 89
imp 3524 2606
= 1030 446
imp 3526 89
all 3527
imp 3528 89
= 1035 765
imp 1112 2614
imp 3531 89
imp 3532 89
imp 1675 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3529 3550
imp 3551 89
imp 3525 3552
imp 3553 89
= 3402 446
= 2352 597
imp 3556 89
all 3557
imp 3558 89
imp 3559 191
= 3492 590
imp 3561 89
all 3562
imp 3563 89
+ 1036 112
= 3565 798
= 637 1050
imp 3567 89
all 3568
imp 3569 89
+ 1055 127
= 17 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
imp 3578 89
imp 1045 3579
imp 3580 89
imp 3581 89
imp 258 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 1272
imp 3591 89
imp 3592 89
imp 2388 3593
imp 3594 89
imp 3595 89
imp 3566 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3564 3610
imp 3611 89
imp 3560 3612
imp 3613 89
imp 2656 191
imp 2388 1275
imp 3616 89
imp 3617 89
imp 2662 3618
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
imp 3629 89
all 3630
imp 3631 89
imp 2661 3632
imp 3633 89
imp 3615 3634
imp 3635 89
imp 3614 3636
imp 3555 3637
= 3448 590
= 1023 765
imp 3640 89
all 3641
imp 3642 89
imp 3643 191
+ 765 1
= 3645 597
imp 3646 89
all 3647
imp 3648 89
+ 1179 112
= 3650 1036
= 637 2870
imp 3652 89
all 3653
imp 3654 89
+ 2875 127
= 17 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 2867 3664
imp 3665 89
imp 3666 89
imp 258 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 1272
imp 3676 89
imp 3677 89
imp 1075 3678
imp 3679 89
imp 3680 89
imp 3651 3681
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
imp 3649 3695
imp 3696 89
imp 3644 3697
imp 3698 89
imp 3124 191
= 25 597
imp 3701 89
all 3702
imp 3703 89
= 1177 1036
imp 1075 1275
imp 3706 89
imp 3707 89
imp 3705 3708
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
imp 3719 89
all 3720
imp 3721 89
imp 3704 3722
imp 3723 89
imp 3700 3724
imp 3725 89
imp 3699 3726
imp 3639 3727
all 3728
= 18 597
= 2849 17
imp 3731 89
all 3732
imp 3733 89
imp 3734 191
= 25 765
imp 3736 89
all 3737
imp 3738 89
= 1177 1179
imp 2895 1275
imp 3741 89
imp 3742 89
imp 3740 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3739 3757
imp 3758 89
imp 3735 3759
imp 3760 89
imp 2947 3761
imp 3730 3762
all 3763
all 3764
spec 2558 127 2565
spec 3765 446 3766
spec 3729 1 3767
spec 3638 112 3768
mp 2156 3769 2565
mp 3554 3770 2565
mp 2638 3520 3771
mp 2605 3772 2565
mp 2583 2565 3773
intro 3774
gen 3775
mp 2158 2579 3776
intro 3777
dne 3778
mp 121 2565 3779
intro 3780
imp 1732 2097
= 2783 597
imp 2808 2104
imp 3784 89
imp 3785 89
imp 1348 3786
imp 3787 89
imp 3788 89
imp 3783 3789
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
imp 3800 89
all 3801
imp 3802 89
imp 2159 3803
imp 3804 89
imp 3782 3805
imp 3806 89
imp 3524 191
imp 1112 1272
imp 3809 89
imp 3810 89
imp 1675 3811
imp 3812 89
imp 3813 89
imp 3530 3814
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
imp 3825 89
all 3826
imp 3827 89
imp 3529 3828
imp 3829 89
imp 3808 3830
imp 3831 89
imp 3832 191
imp 3524 3833
imp 3636 191
imp 2656 3835
all 3836
spec 1300 112 2565
spec 3837 127 3838
spec 3834 17 3839
mp 1732 3840 2565
mp 3807 3841 2565
refl 17
law 3843
subst 2188 17 0 3842 3844
spec 97 1 2565
subst 204 0 17 3845 3846
mp 121 2565 3847
intro 3848
mp 2566 3781 3849
intro 3850
dne 3851
mp 121 2565 3852
intro 3853
imp 2490 710
imp 3554 3855
imp 3490 3856
imp 2322 3857
= 3492 127
imp 3859 89
all 3860
imp 3861 89
imp 3559 1306
imp 3590 1378
imp 3864 89
imp 3865 89
imp 2388 3866
imp 3867 89
imp 3868 89
imp 3566 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3564 3883
imp 3884 89
imp 3863 3885
imp 3886 89
imp 2720 108
imp 3887 3888
imp 3862 3889
imp 2652 3890
all 3891
= 2311 597
imp 3893 89
imp 2309 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 2305 3899
imp 3900 89
imp 2301 3901
imp 3902 89
= 3645 112
imp 3904 89
all 3905
imp 3906 89
imp 3643 1306
imp 3675 1378
imp 3909 89
imp 3910 89
imp 1075 3911
imp 3912 89
imp 3913 89
imp 3651 3914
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
imp 3925 89
all 3926
imp 3927 89
imp 3649 3928
imp 3929 89
imp 3908 3930
imp 3931 89
imp 2746 191
imp 1075 1406
imp 3934 89
imp 3935 89
imp 2752 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 2751 3950
imp 3951 89
imp 3933 3952
imp 3953 89
imp 3954 108
imp 3932 3955
imp 3907 3956
imp 3903 3957
all 3958
all 3959
all 2953
spec 2498 112 2565
spec 3961 127 3962
spec 3960 5 3963
spec 3892 17 3964
spec 3858 1 3965
mp 2345 3966 2565
mp 2563 3967 2565
mp 3807 3968 2565
mp 2553 3969 2565
mp 121 2565 3970
intro 3971
mp 2564 3854 3972
intro 3973
dne 3974
intro 3975
intro 3976
intro 3977
gen 3978
gen 3979
gen 3980
gen 3981
gen 3982
intro 3983
= 740 1470
imp 3985 89
all 3986
imp 3987 89
+ 1475 112
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3988 3994
imp 3995 89
imp 3996 89
imp 1468 3997
imp 3998 89
imp 3999 89
imp 258 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
spec 892 112 2565
imp 2690 2097
imp 2388 2107
imp 4013 89
imp 4014 89
imp 2696 4015
imp 4016 89
imp 4017 89
all 4018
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
imp 2695 4029
imp 4030 89
imp 4012 4031
imp 4032 89
imp 2777 2606
imp 2808 2614
imp 4035 89
imp 4036 89
imp 1075 4037
imp 4038 89
imp 4039 89
imp 2784 4040
imp 4041 89
imp 4042 89
all 4043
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
imp 2782 4054
imp 4055 89
imp 4034 4056
imp 4057 89
* 64 112
= 4059 17
+ 127 446
= 4061 590
+ 446 590
= 4063 597
= 2352 1323
imp 4065 89
all 4066
imp 4067 89
+ 1328 590
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 4076 89
imp 1320 4077
imp 4078 89
imp 4079 89
imp 258 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
= 740 1189
imp 4089 89
all 4090
imp 4091 89
+ 1194 112
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
imp 4100 89
imp 1186 4101
imp 4102 89
imp 4103 89
imp 258 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
= 1250 112
= 2849 590
imp 4114 89
all 4115
imp 4116 89
imp 4117 1028
= 1030 765
imp 4119 89
all 4120
imp 4121 89
= 1035 1179
imp 2895 1155
imp 4124 89
imp 4125 89
imp 4123 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4122 4140
imp 4141 89
imp 4118 4142
imp 4143 89
imp 4113 4144
imp 4112 4145
imp 1249 4146
imp 4088 4147
imp 4064 4148
+ 590 597
= 4150 765
= 1023 1650
imp 4152 89
all 4153
imp 4154 89
+ 1655 597
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
imp 4163 89
imp 1647 4164
imp 4165 89
imp 4166 89
imp 258 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
= 740 1323
imp 4176 89
all 4177
imp 4178 89
+ 1328 112
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 89
imp 1320 4188
imp 4189 89
imp 4190 89
imp 258 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
= 1373 127
= 2965 597
imp 4201 89
all 4202
imp 4203 89
= 446 0
imp 4204 4205
= 3492 798
imp 4207 89
all 4208
imp 4209 89
= 3565 1084
* 59 798
= 4212 17
imp 4213 89
imp 1146 4214
imp 4215 89
imp 4216 89
imp 3590 4217
imp 4218 89
imp 4219 89
imp 3011 4220
imp 4221 89
imp 4222 89
imp 4211 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4210 4237
imp 4238 89
imp 4206 4239
imp 4240 89
imp 4200 4241
imp 4199 4242
imp 1372 4243
imp 4175 4244
imp 4151 4245
all 4246
+ 597 765
= 4248 798
= 740 1650
imp 4250 89
all 4251
imp 4252 89
+ 1655 112
= 17 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
imp 4261 89
imp 1647 4262
imp 4263 89
imp 4264 89
imp 258 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
+ 1321 1
= 4274 765
imp 4275 89
all 4276
imp 4277 89
= 590 0
imp 4278 4279
= 3645 1036
imp 4281 89
all 4282
imp 4283 89
= 3650 1047
v n18
= 169 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 297
all 4291
all 4292
s 2860
* 4294 5
s 4295
= 1046 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 446
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4293 4310
imp 4311 89
imp 4312 89
imp 258 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
* 59 1036
= 4322 17
imp 4323 89
imp 1146 4324
imp 4325 89
imp 4326 89
imp 3675 4327
imp 4328 89
imp 4329 89
imp 4321 4330
imp 4331 89
imp 4332 89
imp 4285 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4284 4347
imp 4348 89
imp 4280 4349
imp 4350 89
imp 2100 4351
imp 4273 4352
imp 1699 4353
imp 2388 4354
imp 4249 4355
all 4356
all 4357
+ 1648 1
= 4359 798
imp 4360 89
all 4361
imp 4362 89
= 597 0
imp 4363 4364
+ 798 1
= 4366 1179
imp 4367 89
all 4368
imp 4369 89
+ 1084 112
= 4371 1076
v n19
= 169 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 297
all 4378
all 4379
s 2976
* 4381 5
s 4382
= 1046 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 446
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 89
imp 4380 4397
imp 4398 89
imp 4399 89
imp 258 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
= 637 2986
imp 4409 89
all 4410
imp 4411 89
+ 2991 127
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 2983 4421
imp 4422 89
imp 4423 89
imp 258 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
* 59 1179
= 4433 17
imp 4434 89
imp 1146 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 4408 4441
imp 4442 89
imp 4443 89
imp 4372 4444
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
imp 4370 4458
imp 4459 89
imp 4365 4460
imp 4461 89
imp 2610 4462
imp 1146 4463
imp 2808 4464
imp 1075 4465
imp 2784 4466
all 4467
all 4468
all 4469
+ 1085 1
= 4471 1036
imp 4472 89
all 4473
imp 4474 89
imp 4475 1028
+ 1036 1
= 4477 1084
imp 4478 89
all 4479
imp 4480 89
+ 1047 112
= 4482 1038
v n20
= 169 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 297
all 4489
all 4490
s 4286
* 4492 5
s 4493
= 1046 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 446
= 17 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
imp 4507 89
imp 4491 4508
imp 4509 89
imp 4510 89
imp 258 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
= 637 4296
imp 4520 89
all 4521
imp 4522 89
+ 4301 127
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4523 4529
imp 4530 89
imp 4531 89
imp 4293 4532
imp 4533 89
imp 4534 89
imp 258 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 1152
imp 4544 89
imp 4545 89
imp 4519 4546
imp 4547 89
imp 4548 89
imp 4483 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4481 4563
imp 4564 89
imp 4476 4565
imp 4566 89
imp 1251 4567
imp 1146 4568
imp 1112 4569
imp 2895 4570
imp 4123 4571
all 4572
all 4573
all 4574
all 4575
= 1177 1084
+ 1048 1
= 4578 590
imp 4579 89
all 4580
imp 4581 89
imp 4582 1028
= 1030 1047
imp 4584 89
all 4585
imp 4586 89
= 1035 2860
v n21
= 169 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 297
all 4594
all 4595
s 4373
* 4597 5
s 4598
= 1046 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 446
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
imp 4612 89
imp 4596 4613
imp 4614 89
imp 4615 89
imp 258 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 1155
imp 4625 89
imp 4626 89
imp 4588 4627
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
imp 4587 4641
imp 4642 89
imp 4583 4643
imp 4644 89
imp 1251 4645
imp 1146 4646
imp 1249 4647
imp 3011 4648
imp 4577 4649
all 4650
all 4651
all 4652
all 4653
all 4654
spec 1539 590 2565
spec 4655 127 4656
spec 4576 112 4657
spec 4470 446 4658
spec 4358 17 4659
spec 4247 1 4660
spec 4149 5 4661
= 4063 1
+ 590 446
= 1 4664
+ 1 590
= 1030 4666
spec 15 446 2565
spec 4667 127 4668
refl 1837
law 4670
subst 4665 1837 4061 4669 4671
subst 4663 1837 590 2565 4672
mp 4062 4662 4673
mp 1214 4674 2565
mp 4008 4675 2565
mp 1249 4676 2565
* 5 17
* 4678 127
= 4679 1
* 59 112
= 1837 590
imp 1027 2606
imp 1075 3533
imp 4684 89
imp 4685 89
imp 1037 4686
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
imp 4697 89
all 4698
imp 4699 89
imp 1034 4700
imp 4701 89
imp 4683 4702
imp 4703 89
= 2849 597
imp 4705 89
all 4706
imp 4707 89
imp 4708 1028
= 3492 765
imp 4710 89
all 4711
imp 4712 89
= 3565 1179
imp 3590 1152
imp 4715 89
imp 4716 89
imp 2895 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 89
all 4723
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
imp 4713 4734
imp 4735 89
imp 4709 4736
imp 4737 89
= 4664 597
= 740 1224
imp 4740 89
all 4741
imp 4742 89
+ 1229 112
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4751 89
imp 1221 4752
imp 4753 89
imp 4754 89
imp 258 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
* 70 127
= 4764 112
imp 4763 4765
imp 1214 4766
imp 4088 4767
imp 4739 4768
imp 4738 4769
= 2965 765
imp 4771 89
all 4772
imp 4773 89
imp 4774 4205
= 3645 798
imp 4776 89
all 4777
imp 4778 89
= 3650 1084
imp 3675 4217
imp 4781 89
imp 4782 89
imp 3011 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4779 4800
imp 4801 89
imp 4775 4802
imp 4803 89
+ 597 590
= 4805 765
imp 4112 4200
imp 1699 4807
imp 4175 4808
imp 4806 4809
imp 4804 4810
all 4811
= 4274 798
imp 4813 89
all 4814
imp 4815 89
imp 4816 4279
= 4366 1036
imp 4818 89
all 4819
imp 4820 89
= 4371 1047
imp 4432 4327
imp 4823 89
imp 4824 89
imp 4321 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4821 4842
imp 4843 89
imp 4817 4844
imp 4845 89
+ 765 597
= 4847 798
imp 4199 2100
imp 2808 4849
imp 2388 4850
imp 4848 4851
imp 4846 4852
all 4853
all 4854
= 4359 1036
imp 4856 89
all 4857
imp 4858 89
imp 4859 4364
= 4477 1179
imp 4861 89
all 4862
imp 4863 89
= 4482 1076
imp 4543 4438
imp 4866 89
imp 4867 89
imp 4408 4868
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
imp 1146 2610
imp 1112 4890
imp 1075 4891
imp 1037 4892
imp 4889 4893
all 4894
all 4895
all 4896
= 4471 1179
imp 4898 89
all 4899
imp 4900 89
imp 4901 1028
+ 1179 1
= 4903 1084
imp 4904 89
all 4905
imp 4906 89
+ 1076 112
= 4908 1038
= 637 4383
imp 4910 89
all 4911
imp 4912 89
+ 4388 127
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
imp 4921 89
imp 4380 4922
imp 4923 89
imp 4924 89
imp 258 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 1152
imp 4934 89
imp 4935 89
imp 4519 4936
imp 4937 89
imp 4938 89
imp 4909 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4907 4953
imp 4954 89
imp 4902 4955
imp 4956 89
imp 3590 1252
imp 2895 4958
imp 4714 4959
imp 4957 4960
all 4961
all 4962
all 4963
all 4964
imp 3011 1253
imp 4577 4966
imp 4645 4967
all 4968
all 4969
all 4970
all 4971
all 4972
spec 1262 590 2565
spec 4973 446 4974
spec 4965 112 4975
spec 4897 127 4976
spec 4855 17 4977
spec 4812 5 4978
spec 4770 1 4979
mp 4704 4980 2565
mp 4682 4981 2565
mp 1214 4982 2565
mp 1249 4983 2565
mp 4008 4984 2565
* 5 112
* 1 4986
* 69 127
= 1 4988
= 4988 1
* 4678 1
* 5 70
= 4991 4992
spec 86 1 2565
spec 85 5 4994
spec 4993 112 4995
* 1 127
= 4988 4997
* 1 17
= 70 4999
spec 66 5 2565
spec 5000 1 5001
refl 4681
law 5003
subst 4998 59 64 5002 5004
subst 4990 4059 4987 4996 5005
subst 4989 4681 4987 5006 5004
subst 4680 4987 4681 5007 4996
subst 4680 4681 17 4985 5008
mp 4060 4677 5009
mp 4058 2565 5010
intro 5011
gen 5012
mp 4010 4011 5013
intro 5014
dne 5015
mp 4033 2565 5016
intro 5017
gen 5018
mp 4010 4011 5019
intro 5020
dne 5021
mp 2605 2565 5022
intro 5023
gen 5024
mp 4010 4011 5025
intro 5026
dne 5027
intro 5028
intro 5029
gen 5030
gen 5031
gen 5032
gen 5033
mp 2559 3984 5034
intro 5035
mp 2290 2565 2565
intro 5037
intro 5038
mp 2292 2565 5039
intro 5040
dne 5041
mp 322 5042 2565
* 112 168
= 637 5044
imp 5045 89
all 5046
imp 5047 89
+ 5 430
s 5049
+ 5050 1
= 5051 5044
imp 5052 89
all 5053
imp 5054 89
= 637 5050
imp 5056 89
all 5057
imp 5058 89
+ 17 2230
s 5060
= 1046 5061
imp 5062 89
all 5063
imp 5064 89
+ 5061 1
= 5066 5
imp 5067 89
all 5068
imp 5069 89
imp 5070 2570
imp 5065 5071
imp 108 3118
imp 2656 5073
all 5074
+ 1 69
s 5076
spec 125 380 2565
spec 5075 5077 5078
spec 5072 2512 5079
= 380 5077
= 636 1
imp 5082 2570
spec 110 380 2565
spec 5083 5077 5084
= 636 193
= 127 1
= 523 1
+ 1 4678
= 1 5049
= 5049 8
* 1 112
= 335 5092
spec 66 17 2565
spec 5093 5 5094
refl 5076
law 5096
subst 5091 69 4678 5095 5097
subst 5090 5076 5089 5098 5097
+ 4678 1
* 17 112
+ 5101 1
+ 1 5101
= 5102 5103
spec 15 4678 2565
spec 5104 1 5105
= 523 13
refl 2174
law 5108
subst 5107 69 4678 5095 5109
subst 5088 5100 5089 5106 5110
subst 5088 5089 5076 5099 5111
= 1 523
subst 5113 2174 112 2565 5109
subst 5087 2174 5076 5112 5114
refl 380
law 5116
subst 5086 112 5076 5115 5117
mp 5081 5085 5118
mp 5059 5080 5119
+ 112 430
+ 5121 1
= 5122 5044
imp 5123 89
all 5124
imp 5125 89
= 5051 5121
imp 5127 89
all 5128
imp 5129 89
+ 127 2230
= 5066 5131
imp 5132 89
all 5133
imp 5134 89
+ 5131 1
= 5136 5
imp 5137 89
all 5138
imp 5139 89
imp 5140 5070
imp 5135 5141
* 446 127
+ 112 5143
s 5144
+ 5145 1
= 5146 17
imp 5147 89
all 5148
imp 5149 89
= 5146 5
imp 5151 89
all 5152
imp 5153 89
imp 108 5154
imp 5150 5155
all 5156
+ 17 69
spec 125 5077 2565
spec 5157 5158 5159
spec 5142 2512 5160
= 2264 430
imp 5162 89
all 5163
imp 5164 89
= 169 127
imp 5166 89
all 5167
imp 5168 89
+ 2230 1
= 5170 5
imp 5171 89
all 5172
imp 5173 89
+ 127 5
= 5066 5175
imp 5176 89
all 5177
imp 5178 89
imp 5174 5179
imp 5169 5180
+ 112 17
s 5182
+ 5183 1
= 5184 553
imp 5185 89
all 5186
imp 5187 89
imp 108 5188
imp 2229 5189
all 5190
spec 2510 1 2565
spec 2509 17 5192
spec 5191 69 5193
spec 5181 69 5194
mp 501 5195 2565
spec 92 69 2565
mp 5165 5196 5197
mp 5130 5161 5198
= 5158 2512
= 5121 1
imp 5201 5140
spec 110 5158 2565
spec 5202 2512 5203
+ 4678 17
= 1 5044
= 5044 1
* 17 3256
* 112 3231
= 5209 1
+ 17 4678
spec 3271 4678 3272
* 17 51
+ 5213 69
* 112 51
+ 5215 430
= 5216 1
= 5121 113
refl 5158
law 5219
subst 5218 69 4678 5095 5220
+ 1 430
= 5216 5222
spec 53 17 2565
refl 5214
law 5225
subst 5223 5213 17 5224 5226
subst 5217 5158 5211 5221 5227
* 112 313
+ 5215 335
= 5229 5230
* 127 8
* 127 1
+ 2240 5233
= 5232 5234
all 5235
spec 74 17 2565
spec 5236 51 5237
spec 5231 5 5238
subst 5210 5214 5211 5228 5239
subst 5210 5211 5205 5212 5240
= 5044 335
= 168 1
+ 5 51
= 25 42
spec 15 5 2565
spec 5245 51 5246
= 1 3269
= 3269 1
+ 5 0
s 5250
= 3278 193
add0 5
law 5253
refl 5251
law 5255
subst 5252 5250 5 5254 5256
addS 5 0
law 5258
subst 5249 5251 6 5257 5259
refl 5244
law 5261
subst 5248 5244 6 5260 5262
subst 5243 5244 3256 5247 5263
refl 2512
law 5265
subst 5242 6 3256 5264 5266
subst 5207 5208 5205 5241 5267
subst 5206 2512 5205 5268 5266
subst 5201 5211 5205 5212 5221
subst 5201 5205 2512 5269 5270
mp 5200 5204 5271
mp 5126 5199 5272
mp 5055 5120 5273
intro 5274
mp 2175 2565 2565
intro 5276
intro 5277
mp 2177 2565 5278
intro 5279
dne 5280
mp 2175 5275 5281
intro 5282
mp 501 2565 2565
intro 5284
intro 5285
mp 2177 2565 5286
intro 5287
dne 5288
mp 501 5283 5289
intro 5290
mp 2178 5291 2565
mp 5048 2565 5292
intro 5293
gen 5294
mp 2180 5043 5295
intro 5296
dne 5297
intro 5298
intro 5299
gen 5300
gen 5301
gen 5302
mp 2521 5036 5303
intro 5304
+ 636 17
+ 5306 1
= 5307 135
imp 5308 89
all 5309
imp 5310 89
= 2501 5306
imp 5312 89
all 5313
imp 5314 89
s 1177
+ 5316 1
+ 638 112
= 5317 5318
imp 5319 89
all 5320
imp 5321 89
+ 5318 1
= 5323 5
imp 5324 89
all 5325
imp 5326 89
= 5317 5
imp 5328 89
all 5329
imp 5330 89
imp 5327 5331
imp 5322 5332
+ 590 127
s 5334
+ 5335 1
= 5336 17
imp 5337 89
all 5338
imp 5339 89
= 5336 5
imp 5341 89
all 5342
imp 5343 89
imp 108 5344
imp 5340 5345
all 5346
+ 380 5
s 135
spec 125 5349 2565
spec 5347 5348 5350
spec 5333 25 5351
= 5349 5348
= 2500 1
imp 5354 5331
spec 110 5349 2565
spec 5355 5348 5356
= 1 5306
s 128
= 637 5359
spec 11 112 2565
spec 5360 5 5361
refl 5348
law 5363
subst 5358 5348 5349 5362 5364
mp 5353 5357 5365
mp 5315 5352 5366
= 5323 5175
imp 5368 89
all 5369
imp 5370 89
imp 121 5371
imp 1633 5372
= 2352 446
imp 5374 89
all 5375
imp 5376 89
= 3474 553
imp 5378 89
all 5379
imp 5380 89
imp 108 5381
imp 5377 5382
all 5383
+ 1022 17
+ 5385 1
= 5386 135
imp 5387 89
all 5388
imp 5389 89
imp 108 5390
imp 2746 5391
all 5392
all 5393
spec 144 380 2565
spec 5394 17 5395
spec 5384 5 5396
spec 5373 1 5397
mp 1305 5398 2565
mp 108 5399 2565
mp 5311 5367 5400
intro 5401
intro 5402
gen 5403
gen 5404
gen 5405
gen 5406
mp 2511 5305 5407
intro 5408
= 2352 553
imp 5410 89
all 5411
imp 5412 89
imp 5413 1306
+ 553 1
= 5415 590
imp 5416 89
all 5417
imp 5418 89
+ 765 127
+ 5420 112
= 5421 798
+ 1047 798
= 169 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 297
all 5428
all 5429
+ 1179 597
s 5431
* 5432 5
s 5433
= 637 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 127
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
imp 5447 89
imp 5430 5448
imp 5449 89
imp 5450 89
imp 258 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 1378
imp 5460 89
imp 5461 89
imp 2388 5462
imp 5463 89
imp 5464 89
imp 5422 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5419 5479
imp 5480 89
imp 5414 5481
imp 5482 89
= 5415 127
imp 5484 89
all 5485
imp 5486 89
+ 590 17
+ 5488 1
= 5489 446
imp 5490 89
all 5491
imp 5492 89
= 1023 5488
imp 5494 89
all 5495
imp 5496 89
imp 5497 191
= 5489 597
imp 5499 89
all 5500
imp 5501 89
+ 798 446
+ 5503 112
= 5504 1036
+ 1076 1036
= 169 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 297
all 5511
all 5512
+ 1084 765
s 5514
* 5515 5
s 5516
= 637 5517
imp 5518 89
all 5519
imp 5520 89
* 1 5517
+ 5522 127
= 17 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5521 5528
imp 5529 89
imp 5530 89
imp 5513 5531
imp 5532 89
imp 5533 89
imp 258 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 1272
imp 5543 89
imp 5544 89
imp 1075 5545
imp 5546 89
imp 5547 89
imp 5505 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5502 5562
imp 5563 89
imp 5498 5564
imp 5565 89
imp 5566 710
imp 5493 5567
= 3417 590
imp 5569 89
all 5570
imp 5571 89
= 2849 3412
imp 5573 89
all 5574
imp 5575 89
imp 5576 191
= 3417 765
imp 5578 89
all 5579
imp 5580 89
+ 1036 446
+ 5582 112
= 5583 1179
+ 1038 1036
= 169 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 297
all 5590
all 5591
+ 1047 765
s 5593
* 5594 5
s 5595
= 637 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 127
= 17 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 89
imp 5592 5610
imp 5611 89
imp 5612 89
imp 258 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 1272
imp 5622 89
imp 5623 89
imp 2895 5624
imp 5625 89
imp 5626 89
imp 5584 5627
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
imp 5581 5641
imp 5642 89
imp 5577 5643
imp 5644 89
imp 5645 2724
imp 5572 5646
all 5647
imp 5377 2097
= 2155 590
imp 5650 89
all 5651
imp 5652 89
= 2783 798
imp 2388 3786
imp 5655 89
imp 5656 89
imp 5654 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5653 5671
imp 5672 89
imp 5649 5673
imp 5674 89
imp 1027 191
imp 1075 3811
imp 5677 89
imp 5678 89
imp 1037 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 1034 5693
imp 5694 89
imp 5676 5695
imp 5696 89
+ 765 17
+ 5698 1
= 5699 597
imp 5700 89
all 5701
imp 5702 89
= 2965 5698
imp 5704 89
all 5705
imp 5706 89
imp 5707 191
= 5699 798
imp 5709 89
all 5710
imp 5711 89
+ 1179 446
+ 5713 112
= 5714 1084
+ 2860 1036
= 169 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 297
all 5721
all 5722
+ 1076 765
s 5724
* 5725 5
s 5726
= 637 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 127
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
imp 5740 89
imp 5723 5741
imp 5742 89
imp 5743 89
imp 258 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 1272
imp 5753 89
imp 5754 89
imp 3011 5755
imp 5756 89
imp 5757 89
imp 5715 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5712 5772
imp 5773 89
imp 5708 5774
imp 5775 89
imp 5776 121
imp 5703 5777
all 5778
all 5779
imp 5697 5780
imp 2742 5781
= 2334 765
imp 5783 89
imp 2309 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 2305 5789
imp 5790 89
imp 2332 5791
imp 5792 89
imp 4708 191
imp 2895 3593
imp 5795 89
imp 5796 89
imp 4714 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 4713 5811
imp 5812 89
imp 5794 5813
imp 5814 89
+ 798 17
+ 5816 1
= 5817 127
imp 5818 89
all 5819
imp 5820 89
= 4274 5816
imp 5822 89
all 5823
imp 5824 89
imp 5825 191
= 5817 1036
imp 5827 89
all 5828
imp 5829 89
+ 1084 446
+ 5831 112
= 5832 1047
+ 2976 1036
= 169 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 297
all 5839
all 5840
+ 1038 765
s 5842
* 5843 5
s 5844
= 637 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 127
= 17 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
imp 5858 89
imp 5841 5859
imp 5860 89
imp 5861 89
imp 258 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 1272
imp 5871 89
imp 5872 89
imp 4321 5873
imp 5874 89
imp 5875 89
imp 5833 5876
imp 5877 89
imp 5878 89
all 5879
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
imp 5830 5890
imp 5891 89
imp 5826 5892
imp 5893 89
imp 5894 121
imp 5821 5895
all 5896
all 5897
imp 5815 5898
imp 5793 5899
all 5900
= 2334 798
imp 5902 89
imp 2309 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 2305 5908
imp 5909 89
imp 2332 5910
imp 5911 89
= 4359 2346
imp 5913 89
all 5914
imp 5915 89
imp 5916 191
= 2347 1179
imp 5918 89
all 5919
imp 5920 89
= 2363 1076
imp 4408 2428
imp 5923 89
imp 5924 89
imp 5922 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5921 5939
imp 5940 89
imp 5917 5941
imp 5942 89
imp 5943 121
imp 2351 5944
all 5945
all 5946
imp 3063 5947
imp 5912 5948
all 5949
all 5950
spec 2458 446 2565
spec 5951 127 5952
spec 5901 112 5953
spec 5782 17 5954
mp 2652 5955 2565
mp 5675 5956 2565
spec 5648 1 5957
spec 5568 5 5958
= 553 1
= 5489 5
imp 5961 89
all 5962
imp 5963 89
imp 5960 5964
spec 110 128 2565
spec 5965 112 5966
mp 129 5967 2565
mp 5487 5959 5968
imp 3128 2097
= 8 597
imp 5971 89
all 5972
imp 5973 89
= 1436 1036
imp 1495 2104
imp 5976 89
imp 5977 89
imp 1075 5978
imp 5979 89
imp 5980 89
imp 5975 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5974 5995
imp 5996 89
imp 5970 5997
imp 5998 89
= 1 553
refl 128
law 6001
subst 6000 128 112 2565 6002
subst 5999 112 128 6003 2565
mp 5483 5969 6004
mp 117 2565 6005
intro 6006
gen 6007
mp 131 2565 6008
intro 6009
dne 6010
intro 6011
intro 6012
intro 6013
intro 6014
gen 6015
gen 6016
gen 6017
gen 6018
gen 6019
mp 2499 5409 6020
intro 6021
+ 446 168
+ 6023 1
= 6024 127
imp 6025 89
all 6026
imp 6027 89
= 2352 6023
imp 6029 89
all 6030
imp 6031 89
imp 6032 191
= 6024 590
imp 6034 89
all 6035
imp 6036 89
+ 765 638
+ 6038 112
= 6039 798
+ 1047 1321
= 169 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 297
all 6046
all 6047
+ 1179 1222
s 6049
* 6050 5
s 6051
= 637 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 127
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6065 89
imp 6048 6066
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
imp 6077 1272
imp 6078 89
imp 6079 89
imp 2388 6080
imp 6081 89
imp 6082 89
imp 6040 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6037 6097
imp 6098 89
imp 6033 6099
imp 6100 89
imp 6101 121
imp 6028 6102
all 6103
imp 2452 6104
all 6105
+ 127 0
+ 6107 1
= 6108 112
imp 6109 89
all 6110
imp 6111 89
= 1046 6107
imp 6113 89
all 6114
imp 6115 89
imp 6116 191
= 6108 446
imp 6118 89
all 6119
imp 6120 89
+ 597 0
+ 6122 112
= 6123 765
+ 1084 0
= 169 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 297
all 6130
all 6131
+ 1036 0
s 6133
* 6134 5
s 6135
= 637 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 127
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
imp 6149 89
imp 6132 6150
imp 6151 89
imp 6152 89
imp 258 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 1272
imp 6162 89
imp 6163 89
imp 1675 6164
imp 6165 89
imp 6166 89
imp 6124 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6121 6181
imp 6182 89
imp 6117 6183
imp 6184 89
imp 6185 108
imp 6112 6186
all 6187
ind 2452
imp 2247 121
spec 110 5 2565
spec 6190 1 6191
imp 1633 191
imp 1675 2699
imp 6194 89
imp 6195 89
imp 1640 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 1638 6210
imp 6211 89
imp 6193 6212
imp 6213 89
imp 5377 191
imp 2388 2811
imp 6216 89
imp 6217 89
imp 5654 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 5653 6232
imp 6233 89
imp 6215 6234
imp 6235 89
imp 6236 2247
imp 5675 6237
imp 1027 1306
imp 1112 1378
imp 6240 89
imp 6241 89
imp 1075 6242
imp 6243 89
imp 6244 89
imp 1037 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 1034 6259
imp 6260 89
imp 6239 6261
imp 6262 89
imp 5697 104
imp 6263 6264
all 6265
imp 2920 1306
imp 2895 1381
imp 6268 89
imp 6269 89
imp 2926 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 2925 6284
imp 6285 89
imp 6267 6286
imp 6287 89
imp 2947 104
imp 6288 6289
all 6290
all 6291
spec 1432 127 2565
spec 6292 112 6293
spec 6266 5 6294
spec 6238 1 6295
mp 1723 6296 2565
imp 3118 1306
= 8 590
imp 6299 89
all 6300
imp 6301 89
= 1436 798
imp 1495 1378
imp 6304 89
imp 6305 89
imp 2388 6306
imp 6307 89
imp 6308 89
imp 6303 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6302 6323
imp 6324 89
imp 6298 6325
imp 6326 89
add0 112
law 6328
subst 6327 3279 112 6329 2565
mp 6214 6297 6330
mp 104 6192 6331
intro 6332
intro 6333
gen 6334
mp 6188 6189 6335
= 1023 1312
imp 6337 89
all 6338
imp 6339 89
imp 6340 191
+ 1312 1
= 6342 597
imp 6343 89
all 6344
imp 6345 89
+ 798 590
+ 6347 112
= 6348 1036
+ 1076 1179
= 169 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 297
all 6355
all 6356
+ 1084 798
s 6358
* 6359 5
s 6360
= 637 6361
imp 6362 89
all 6363
imp 6364 89
* 1 6361
+ 6366 127
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
imp 6374 89
imp 6357 6375
imp 6376 89
imp 6377 89
imp 258 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 1272
imp 6387 89
imp 6388 89
imp 1075 6389
imp 6390 89
imp 6391 89
imp 6349 6392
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
imp 6403 89
all 6404
imp 6405 89
imp 6346 6406
imp 6407 89
imp 6341 6408
imp 6409 89
imp 6410 89
all 6411
imp 3761 89
all 6413
imp 6414 89
spec 2041 446 2565
spec 6415 5175 6416
imp 108 2724
imp 2563 6418
= 1030 17
imp 6420 89
all 6421
imp 6422 89
= 1030 5
imp 6424 89
all 6425
imp 6426 89
imp 108 6427
imp 6423 6428
all 6429
spec 125 112 2565
spec 6430 1 6431
spec 6419 5 6432
= 6342 446
imp 6434 89
all 6435
imp 6436 89
+ 597 127
+ 6438 1
= 6439 590
imp 6440 89
all 6441
imp 6442 89
= 2849 6438
imp 6444 89
all 6445
imp 6446 89
imp 6447 191
= 6439 765
imp 6449 89
all 6450
imp 6451 89
+ 1036 597
+ 6453 112
= 6454 1179
+ 1038 1084
= 169 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 297
all 6461
all 6462
s 2389
* 6464 5
s 6465
= 637 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 127
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
imp 6479 89
imp 6463 6480
imp 6481 89
imp 6482 89
imp 258 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 1272
imp 6492 89
imp 6493 89
imp 2895 6494
imp 6495 89
imp 6496 89
imp 6455 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6452 6511
imp 6512 89
imp 6448 6513
imp 6514 89
imp 6515 2724
imp 6443 6516
spec 6517 1 2565
s 1312
+ 6519 1
= 6520 446
imp 6521 89
all 6522
imp 6523 89
= 6342 6519
imp 6525 89
all 6526
imp 6527 89
s 6438
= 6439 6529
imp 6530 89
all 6531
imp 6532 89
+ 6529 1
= 6534 5
imp 6535 89
all 6536
imp 6537 89
= 6439 5
imp 6539 89
all 6540
imp 6541 89
imp 6538 6542
imp 6533 6543
+ 2362 1
= 6545 17
imp 6546 89
all 6547
imp 6548 89
= 6545 5
imp 6550 89
all 6551
imp 6552 89
imp 108 6553
imp 6549 6554
all 6555
s 2346
spec 125 2346 2565
spec 6556 6557 6558
spec 6544 127 6559
spec 102 2346 2565
mp 6528 6560 6561
+ 590 380
= 6563 1
+ 17 446
+ 51 6565
= 1 6519
= 6519 1
+ 6565 51
+ 112 590
+ 6570 51
= 6571 1
+ 51 446
+ 17 6573
spec 3243 446 3249
+ 446 51
+ 17 6576
+ 590 51
+ 112 6578
= 6579 113
spec 4667 51 4668
refl 6577
law 6582
subst 6580 6576 6573 6581 6583
+ 6570 1
+ 112 1030
= 6585 6586
+ 5175 1
= 6588 3244
all 6589
spec 23 17 2565
spec 6590 446 6591
spec 6587 51 6592
subst 6572 6577 6574 6584 6593
subst 6572 6574 6566 6575 6594
s 6565
= 1 6571
+ 6565 0
s 6598
+ 6570 0
s 6600
= 6601 193
add0 6565
law 6603
refl 6599
law 6605
subst 6602 6598 6565 6604 6606
addS 6565 0
law 6608
subst 6572 6599 6596 6607 6609
refl 6569
law 6611
subst 6597 6569 6596 6610 6612
= 6519 193
spec 4667 17 4668
refl 6557
law 6616
subst 6614 2346 6565 6615 6617
subst 6568 6596 6569 6613 6618
subst 6568 6569 6566 6595 6619
subst 6567 6557 6566 6620 6617
+ 446 3231
+ 590 3233
= 6623 1
+ 51 2346
+ 51 1312
= 6626 313
refl 6625
law 6628
subst 6627 2346 6565 6615 6629
+ 590 313
+ 51 1030
= 6631 6632
+ 597 8
+ 5 3492
= 6634 6635
all 6636
spec 34 446 2565
spec 6637 51 6638
spec 6633 17 6639
subst 6624 6625 6566 6630 6640
= 6563 1030
refl 6023
law 6643
subst 6642 168 3231 3293 6644
subst 6564 6622 6566 6641 6645
subst 6564 6566 6557 6621 6646
subst 6302 6023 6557 6647 2565
mp 6524 6562 6648
mp 6437 6518 6649
mp 6410 6650 2565
mp 710 6433 6651
= 1023 6519
imp 6653 89
all 6654
imp 6655 89
imp 6656 1306
= 6520 597
imp 6658 89
all 6659
imp 6660 89
s 6347
+ 6662 112
= 6663 1036
s 6350
= 169 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 297
all 6670
all 6671
s 6359
* 6673 5
s 6674
= 637 6675
imp 6676 89
all 6677
imp 6678 89
* 1 6675
+ 6680 127
= 17 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6679 6686
imp 6687 89
imp 6688 89
imp 6672 6689
imp 6690 89
imp 6691 89
imp 258 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 1378
imp 6701 89
imp 6702 89
imp 1075 6703
imp 6704 89
imp 6705 89
imp 6664 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6661 6720
imp 6721 89
imp 6657 6722
imp 6723 89
imp 2300 4205
* 242 590
+ 6726 1
= 6727 765
imp 6728 89
imp 2309 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 2305 6734
imp 6735 89
imp 6725 6736
imp 6737 89
= 6534 590
imp 6739 89
all 6740
imp 6741 89
imp 6447 1306
imp 6491 1378
imp 6744 89
imp 6745 89
imp 2895 6746
imp 6747 89
imp 6748 89
imp 6455 6749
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
imp 6452 6763
imp 6764 89
imp 6743 6765
imp 6766 89
= 2849 6529
imp 6768 89
all 6769
imp 6770 89
imp 6771 191
= 6534 765
imp 6773 89
all 6774
imp 6775 89
s 6453
+ 6777 112
= 6778 1179
s 6456
= 169 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 297
all 6785
all 6786
s 6464
* 6788 5
s 6789
= 637 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 127
= 17 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
imp 6803 89
imp 6787 6804
imp 6805 89
imp 6806 89
imp 258 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 1272
imp 6816 89
imp 6817 89
imp 2895 6818
imp 6819 89
imp 6820 89
imp 6779 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6776 6835
imp 6836 89
imp 6772 6837
imp 6838 89
imp 6839 108
imp 6767 6840
imp 6742 6841
imp 6738 6842
imp 2300 4279
* 242 597
+ 6845 1
= 6846 798
imp 6847 89
imp 2309 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 2305 6853
imp 6854 89
imp 6844 6855
imp 6856 89
s 2362
+ 6858 1
= 6859 597
imp 6860 89
all 6861
imp 6862 89
= 2965 2362
imp 6864 89
all 6865
imp 6866 89
imp 6867 1306
= 6545 798
imp 6869 89
all 6870
imp 6871 89
+ 2397 112
= 6873 1084
+ 2860 1047
= 169 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 297
all 6880
all 6881
* 6665 5
s 6883
= 637 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 127
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
imp 6897 89
imp 6882 6898
imp 6899 89
imp 6900 89
imp 258 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 1378
imp 6910 89
imp 6911 89
imp 3011 6912
imp 6913 89
imp 6914 89
imp 6874 6915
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
imp 6926 89
all 6927
imp 6928 89
imp 6872 6929
imp 6930 89
imp 6868 6931
imp 6932 89
= 2965 6858
imp 6934 89
all 6935
imp 6936 89
imp 6937 191
= 6859 798
imp 6939 89
all 6940
imp 6941 89
+ 2398 112
= 6943 1084
s 6875
= 169 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 297
all 6950
all 6951
s 6665
* 6953 5
s 6954
= 637 6955
imp 6956 89
all 6957
imp 6958 89
* 1 6955
+ 6960 127
= 17 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6959 6966
imp 6967 89
imp 6968 89
imp 6952 6969
imp 6970 89
imp 6971 89
imp 258 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 1272
imp 6981 89
imp 6982 89
imp 3011 6983
imp 6984 89
imp 6985 89
imp 6944 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 6942 7000
imp 7001 89
imp 6938 7002
imp 7003 89
imp 7004 108
imp 6933 7005
imp 6863 7006
imp 6857 7007
all 7008
= 2311 1036
imp 7010 89
imp 2309 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 2305 7016
imp 7017 89
imp 2301 7018
imp 7019 89
+ 6662 1
= 7021 112
imp 7022 89
all 7023
imp 7024 89
= 4274 6347
imp 7026 89
all 7027
imp 7028 89
imp 7029 1306
+ 6347 1
= 7031 1036
imp 7032 89
all 7033
imp 7034 89
+ 6358 112
= 7036 1047
+ 2976 1076
= 169 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 297
all 7043
all 7044
* 6780 5
s 7046
= 637 7047
imp 7048 89
all 7049
imp 7050 89
* 1 7047
+ 7052 127
= 17 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7051 7058
imp 7059 89
imp 7060 89
imp 7045 7061
imp 7062 89
imp 7063 89
imp 258 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 1378
imp 7073 89
imp 7074 89
imp 4321 7075
imp 7076 89
imp 7077 89
imp 7037 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7035 7092
imp 7093 89
imp 7030 7094
imp 7095 89
= 4274 6662
imp 7097 89
all 7098
imp 7099 89
imp 7100 191
= 7021 1036
imp 7102 89
all 7103
imp 7104 89
+ 6359 112
= 7106 1047
s 7038
= 169 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 297
all 7113
all 7114
s 6780
* 7116 5
s 7117
= 637 7118
imp 7119 89
all 7120
imp 7121 89
* 1 7118
+ 7123 127
= 17 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7122 7129
imp 7130 89
imp 7131 89
imp 7115 7132
imp 7133 89
imp 7134 89
imp 258 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 1272
imp 7144 89
imp 7145 89
imp 4321 7146
imp 7147 89
imp 7148 89
imp 7107 7149
imp 7150 89
imp 7151 89
all 7152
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
imp 7105 7163
imp 7164 89
imp 7101 7165
imp 7166 89
imp 7167 108
imp 7096 7168
imp 7025 7169
imp 7020 7170
all 7171
all 7172
= 2311 1179
imp 7174 89
imp 2309 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 2305 7180
imp 7181 89
imp 2301 7182
imp 7183 89
= 4359 127
imp 7185 89
all 7186
imp 7187 89
imp 7188 1306
= 128 1179
imp 7190 89
all 7191
imp 7192 89
= 1639 1076
imp 4408 1702
imp 7195 89
imp 7196 89
imp 7194 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7193 7211
imp 7212 89
imp 7189 7213
imp 7214 89
= 4359 636
imp 7216 89
all 7217
imp 7218 89
imp 7219 191
= 637 1179
imp 7221 89
all 7222
imp 7223 89
= 1733 1076
imp 4408 1772
imp 7226 89
imp 7227 89
imp 7225 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7224 7242
imp 7243 89
imp 7220 7244
imp 7245 89
imp 7246 108
imp 7215 7247
imp 1305 7248
imp 7184 7249
all 7250
all 7251
all 7252
spec 2330 590 2565
spec 7253 2346 7254
spec 7173 127 7255
spec 7009 1 7256
spec 6843 5 7257
mp 2742 7258 2565
mp 6524 7259 6648
mp 6410 7260 2565
= 2849 5
imp 7262 89
all 7263
imp 7264 89
imp 7265 2097
= 8 765
imp 7267 89
all 7268
imp 7269 89
= 1436 1179
imp 2895 5978
imp 7272 89
imp 7273 89
imp 7271 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7270 7288
imp 7289 89
imp 7266 7290
imp 7291 89
subst 7292 6023 6557 6647 2565
mp 6724 7261 7293
mp 204 6652 7294
mp 2583 2565 7295
intro 7296
gen 7297
mp 6412 6417 7298
intro 7299
dne 7300
intro 7301
intro 7302
gen 7303
intro 7304
gen 7305
mp 6106 6336 7306
intro 7307
intro 7308
gen 7309
gen 7310
gen 7311
gen 7312
mp 2459 6022 7313
intro 7314
imp 5653 1635
imp 3529 191
imp 7317 89
imp 7316 7318
imp 7319 89
imp 7320 89
all 7321
imp 3704 6299
= 3492 17
imp 7324 89
all 7325
imp 7326 89
imp 7327 191
imp 7328 89
imp 7323 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
spec 2051 127 2565
spec 7334 112 7335
imp 815 89
imp 3081 361
spec 240 5 2565
spec 7338 17 7339
* 17 638
s 7341
+ 7342 1
= 7343 7341
imp 7344 89
all 7345
imp 7346 89
* 5 636
spec 181 7348 2565
* 112 638
+ 7350 1
= 7351 7341
imp 7352 89
all 7353
imp 7354 89
= 7343 7350
imp 7356 89
all 7357
imp 7358 89
* 112 848
s 7360
+ 7361 1
* 127 848
= 7362 7363
imp 7364 89
all 7365
imp 7366 89
+ 7363 1
= 7368 5
imp 7369 89
all 7370
imp 7371 89
= 7362 5
imp 7373 89
all 7374
imp 7375 89
imp 7372 7376
imp 7367 7377
* 127 1022
s 7379
+ 7380 1
= 7381 17
imp 7382 89
all 7383
imp 7384 89
= 7381 5
imp 7386 89
all 7387
imp 7388 89
imp 108 7389
imp 7385 7390
all 7391
* 17 636
s 7348
spec 125 7394 2565
spec 7392 7393 7395
spec 7378 7348 7396
= 1046 638
imp 7398 89
all 7399
imp 7400 89
= 313 638
imp 7402 89
all 7403
imp 7404 89
= 313 848
imp 7406 89
all 7407
imp 7408 89
= 7362 2240
imp 7410 89
all 7411
imp 7412 89
imp 3118 7413
imp 7409 7414
imp 1911 7415
* 446 5
= 2054 7417
imp 7418 89
all 7419
imp 7420 89
imp 108 7421
imp 322 7422
imp 1732 7423
all 7424
* 446 17
s 7426
+ 7427 1
= 7428 148
imp 7429 89
all 7430
imp 7431 89
imp 108 7432
imp 322 7433
imp 2463 7434
all 7435
all 7436
spec 2064 5 2565
spec 7437 17 7438
spec 7425 636 7439
spec 7416 636 7440
mp 815 7441 2565
spec 317 127 2565
mp 7405 7442 7443
spec 92 636 2565
mp 7401 7444 7445
mp 7359 7397 7446
= 1 7341
= 2352 638
imp 7449 89
all 7450
imp 7451 89
imp 7452 1306
+ 1222 112
= 7454 798
= 637 1811
imp 7456 89
all 7457
imp 7458 89
+ 1816 127
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
imp 7467 89
imp 1808 7468
imp 7469 89
imp 7470 89
imp 258 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 1378
imp 7480 89
imp 7481 89
imp 2388 7482
imp 7483 89
imp 7484 89
imp 7455 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 3524 7499
imp 7500 89
imp 7453 7501
imp 7502 89
= 1023 848
imp 7504 89
all 7505
imp 7506 89
imp 7507 2097
+ 1187 112
= 7509 1036
= 169 2868
imp 7511 89
all 7512
imp 7513 89
imp 7514 297
all 7515
all 7516
s 1085
* 7518 5
s 7519
= 637 7520
imp 7521 89
all 7522
imp 7523 89
* 1 7520
+ 7525 127
= 17 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7524 7531
imp 7532 89
imp 7533 89
imp 7517 7534
imp 7535 89
imp 7536 89
imp 258 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 2104
imp 7546 89
imp 7547 89
imp 1075 7548
imp 7549 89
imp 7550 89
imp 7510 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 3559 7565
imp 7566 89
imp 7508 7567
imp 7568 89
imp 1034 5650
imp 3564 191
imp 7571 89
imp 7570 7572
imp 7573 89
= 7341 335
imp 7574 7575
imp 7569 7576
imp 4704 7577
= 2849 1022
imp 7579 89
all 7580
imp 7581 89
imp 7582 1306
+ 1321 112
= 7584 1179
= 169 2984
imp 7586 89
all 7587
imp 7588 89
imp 7589 297
all 7590
all 7591
s 1048
* 7593 5
s 7594
= 637 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 127
= 17 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
imp 7608 89
imp 7592 7609
imp 7610 89
imp 7611 89
imp 258 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 1378
imp 7621 89
imp 7622 89
imp 2895 7623
imp 7624 89
imp 7625 89
imp 7585 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 3643 7640
imp 7641 89
imp 7583 7642
imp 7643 89
imp 4713 1031
imp 3649 191
imp 7646 89
imp 7645 7647
imp 7648 89
* 5 848
= 7650 5233
imp 7649 7651
imp 7644 7652
imp 4738 7653
all 7654
imp 4774 2097
imp 3675 2104
imp 7657 89
imp 7658 89
imp 3011 7659
imp 7660 89
imp 7661 89
imp 4780 7662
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
imp 4779 7676
imp 7677 89
imp 7656 7678
imp 7679 89
= 2965 1222
imp 7681 89
all 7682
imp 7683 89
imp 7684 1306
= 2849 798
imp 7686 89
all 7687
imp 7688 89
+ 1648 112
= 7690 1084
= 169 4294
imp 7692 89
all 7693
imp 7694 89
imp 7695 297
all 7696
all 7697
s 2868
* 7699 5
s 7700
= 637 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 127
= 17 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
imp 7714 89
imp 7698 7715
imp 7716 89
imp 7717 89
imp 258 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 1378
imp 7727 89
imp 7728 89
imp 3011 7729
imp 7730 89
imp 7731 89
imp 7691 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7689 7746
imp 7747 89
imp 7685 7748
imp 7749 89
imp 4779 4710
= 4366 765
imp 7752 89
all 7753
imp 7754 89
imp 7755 191
imp 7756 89
imp 7751 7757
imp 7758 89
* 5 1022
= 7760 70
imp 7759 7761
imp 7750 7762
imp 7680 7763
all 7764
all 7765
= 4274 127
imp 7767 89
all 7768
imp 7769 89
imp 7770 2097
= 128 1036
imp 7772 89
all 7773
imp 7774 89
= 1639 1047
imp 4321 2107
imp 7777 89
imp 7778 89
imp 7776 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7775 7793
imp 7794 89
imp 7771 7795
imp 7796 89
= 4274 636
imp 7798 89
all 7799
imp 7800 89
imp 7801 1306
= 637 1036
imp 7803 89
all 7804
imp 7805 89
= 1733 1047
imp 4321 2132
imp 7808 89
imp 7809 89
imp 7807 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7806 7824
imp 7825 89
imp 7802 7826
imp 7827 89
imp 7775 3038
= 4477 127
imp 7830 89
all 7831
imp 7832 89
imp 7833 191
imp 7834 89
imp 7829 7835
imp 7836 89
imp 7837 2165
imp 7828 7838
imp 7797 7839
all 7840
all 7841
all 7842
spec 2172 446 2565
spec 7843 127 7844
spec 7766 17 7845
spec 7655 5 7846
spec 7578 1 7847
mp 5675 7848 2565
mp 7503 7849 2565
mp 7320 7850 2565
refl 7348
law 7852
subst 7448 7348 70 7851 7853
= 113 112
imp 7855 89
all 7856
imp 7857 89
= 128 127
imp 7859 89
all 7860
imp 7861 89
= 7368 2240
imp 7863 89
all 7864
imp 7865 89
imp 3118 7866
imp 7862 7867
= 2155 446
imp 7869 89
all 7870
imp 7871 89
+ 7426 1
= 7873 7417
imp 7874 89
all 7875
imp 7876 89
imp 108 7877
imp 7872 7878
all 7879
* 590 17
+ 7881 1
= 7882 148
imp 7883 89
all 7884
imp 7885 89
imp 108 7886
imp 3490 7887
all 7888
all 7889
spec 157 17 2565
spec 7890 17 7891
spec 7880 636 7892
spec 7868 1 7893
spec 92 17 2565
mp 7858 7894 7895
+ 638 446
+ 7897 1
+ 5 446
= 7898 7899
imp 7900 89
all 7901
imp 7902 89
+ 848 5
+ 7904 1
= 7905 18
imp 7906 89
all 7907
imp 7908 89
imp 7909 2656
+ 1022 5
+ 7911 1
= 7912 18
imp 7913 89
all 7914
imp 7915 89
imp 7916 3124
all 7917
spec 166 636 2565
spec 7918 1 7919
spec 7910 127 7920
+ 848 590
+ 7922 1
= 7923 5
imp 7924 89
all 7925
imp 7926 89
+ 1 127
= 590 1
+ 1 446
= 2155 7930
spec 15 127 2565
spec 7931 1 7932
mp 7316 2565 2565
intro 7934
intro 7935
mp 7319 2565 7936
intro 7937
dne 7938
= 7898 590
imp 7940 89
all 7941
imp 7942 89
= 2155 7897
imp 7944 89
all 7945
imp 7946 89
= 1030 7922
imp 7948 89
all 7949
imp 7950 89
imp 7927 6427
imp 7951 7952
imp 108 3496
imp 7327 7954
all 7955
+ 636 127
spec 125 127 2565
spec 7956 7957 7958
spec 7953 446 7959
+ 127 636
= 7961 7957
spec 7945 636 2565
+ 446 638
= 7964 1
+ 127 127
+ 51 7966
= 1 7897
= 7897 1
+ 51 127
+ 7970 127
+ 6573 1
+ 51 2155
= 7972 7973
spec 3260 127 3261
spec 7974 127 7975
= 7897 7930
= 638 1
+ 127 51
spec 7931 51 7932
= 1 6576
= 6576 1
s 6107
+ 446 0
s 7984
= 7985 193
add0 127
law 7987
refl 7983
law 7989
subst 7986 6107 127 7988 7990
addS 127 0
law 7992
subst 7982 7983 636 7991 7993
refl 7979
law 7995
subst 7981 7979 636 7994 7996
subst 7978 7979 7970 7980 7997
refl 7957
law 7999
subst 7977 636 7970 7998 8000
subst 7969 7971 7967 7976 8001
subst 7968 7957 7967 8002 8000
+ 127 7970
+ 446 313
= 8005 7973
+ 590 8
+ 5 1030
= 8007 8008
all 8009
spec 34 127 2565
spec 8010 51 8011
spec 8006 127 8012
= 7964 2155
refl 7961
law 8015
subst 8014 636 7970 7998 8016
subst 7965 8004 7967 8013 8017
subst 7965 7967 7957 8003 8018
mp 7962 7963 8019
intro 8020
mp 7947 7960 8021
all 2643
imp 8023 89
= 7898 2640
imp 8025 89
all 8026
imp 8027 89
= 7923 2730
imp 8029 89
all 8030
imp 8031 89
= 2731 5
imp 8033 89
all 8034
imp 8035 89
imp 8036 7927
imp 8032 8037
+ 1022 597
+ 8039 1
= 8040 17
imp 8041 89
all 8042
imp 8043 89
= 8040 5
imp 8045 89
all 8046
imp 8047 89
imp 108 8048
imp 8044 8049
all 8050
spec 125 7957 2565
spec 8051 2310 8052
spec 8038 446 8053
= 7898 7897
imp 8055 89
all 8056
imp 8057 89
= 7923 7922
imp 8059 89
all 8060
imp 8061 89
imp 7927 7927
imp 8062 8063
spec 8051 7957 8052
spec 8064 2310 8065
= 7957 7957
imp 7969 7927
spec 110 7957 2565
spec 8068 7957 8069
mp 8067 8070 8000
mp 8058 8066 8071
+ 7966 1
= 8073 2640
imp 8074 89
all 8075
imp 8076 89
= 7898 7966
imp 8078 89
all 8079
imp 8080 89
+ 446 446
= 7923 8082
imp 8083 89
all 8084
imp 8085 89
+ 8082 1
= 8087 5
imp 8088 89
all 8089
imp 8090 89
imp 8091 7927
imp 8086 8092
+ 112 112
spec 8051 8094 8052
spec 8093 2310 8095
= 7923 553
imp 8097 89
all 8098
imp 8099 89
imp 6427 8100
imp 5377 8101
= 5386 3402
imp 8103 89
all 8104
imp 8105 89
imp 108 8106
imp 1027 8107
all 8108
+ 1222 17
+ 8110 1
= 8111 135
imp 8112 89
all 8113
imp 8114 89
imp 108 8115
imp 2920 8116
all 8117
all 8118
spec 144 636 2565
spec 8119 112 8120
spec 8109 127 8121
spec 8102 112 8122
mp 1633 8123 2565
= 2155 638
imp 8125 89
all 8126
imp 8127 89
= 1030 848
imp 8129 89
all 8130
imp 8131 89
imp 3118 6427
imp 8132 8133
spec 7956 636 7958
spec 8134 112 8135
spec 102 127 2565
mp 8128 8136 8137
mp 1633 8138 2565
mp 2159 8124 8139
mp 8081 8096 8140
= 8094 2310
= 7966 1
imp 8143 8091
spec 110 8094 2565
spec 8144 2310 8145
= 1 2640
= 2640 1
* 3305 112
* 3305 127
= 8150 1
+ 3321 3321
* 51 127
+ 8153 8153
= 8154 1
+ 112 3321
+ 127 8153
= 8157 128
spec 56 112 2565
refl 8156
law 8160
subst 8158 3321 112 8159 8161
+ 1 8153
= 8154 8163
refl 8152
law 8165
subst 8164 3321 112 8159 8166
subst 8155 8156 8094 8162 8167
spec 3360 112 3366
subst 8151 8152 8094 8168 8169
= 2640 4997
refl 2310
law 8172
subst 8171 242 3305 3393 8173
subst 8148 8149 8094 8170 8174
subst 8147 2310 8094 8175 8173
mp 8142 8146 8176
mp 8077 8141 8177
mp 8028 8072 8178
mp 8028 8054 8179
= 3138 597
imp 8181 89
imp 2309 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 2305 8187
imp 8188 89
imp 3136 8189
imp 8190 89
all 8182
imp 8192 89
imp 8191 8193
= 2174 765
imp 8195 89
imp 501 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 322 8201
imp 8202 89
imp 2289 8203
imp 8204 89
all 8196
imp 8206 89
imp 8205 8207
all 8208
spec 2298 446 2565
spec 8209 242 8210
spec 8194 112 8211
mp 2652 8212 2565
mp 8024 8180 8213
mp 7943 8022 8214
mp 5653 7939 8215
subst 6000 128 446 8216 6002
subst 7929 128 7928 7933 8217
subst 7927 446 7928 8218 8214
mp 7903 7921 8219
mp 2570 7896 8220
subst 7372 70 7348 7854 8221
mp 7355 7447 8222
mp 7347 7349 8223
intro 8224
mp 7337 7340 8225
mp 117 2565 8226
intro 8227
gen 8228
mp 7322 7336 8229
intro 8230
dne 8231
intro 8232
intro 8233
intro 8234
intro 8235
gen 8236
gen 8237
gen 8238
gen 8239
gen 8240
mp 2331 7315 8241
intro 8242
imp 2201 89
all 8244
= 1 127
imp 1306 8246
= 2209 446
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 234 8252
imp 8253 89
imp 322 8254
imp 8255 89
imp 8247 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
spec 2224 17 2565
spec 8261 5 8262
all 2266
imp 8264 89
spec 2266 1 2565
imp 2606 2097
= 5170 446
imp 8268 89
imp 2239 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 441 8274
imp 8275 89
imp 8267 8276
imp 8277 89
imp 2606 8246
+ 5233 5
= 8280 446
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 2263 8285
imp 8286 89
imp 441 8287
imp 8288 89
imp 8279 8289
imp 8290 89
imp 8291 2265
imp 8278 8292
imp 1028 1306
= 313 446
imp 8295 89
all 8296
imp 8297 89
= 7 590
imp 8299 89
all 8300
imp 8301 89
= 7873 590
imp 8303 89
imp 8302 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8298 8309
imp 8310 89
imp 8294 8311
imp 8312 89
= 1 446
imp 1028 8314
* 446 1
+ 8316 5
= 8317 590
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 2239 8322
imp 8323 89
imp 8298 8324
imp 8325 89
imp 8315 8326
imp 8327 89
imp 8328 2242
imp 8313 8329
all 8330
= 2264 597
imp 8332 89
imp 2263 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 571 8338
imp 8339 89
imp 2259 8340
imp 8341 89
= 1 590
imp 2097 8343
= 2190 597
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 501 8349
imp 8350 89
imp 571 8351
imp 8352 89
imp 8344 8353
imp 8354 89
= 2174 590
imp 8355 8356
imp 8342 8357
all 8358
all 8359
spec 2287 112 2565
spec 8360 17 8361
spec 8331 5 8362
spec 8293 1 8363
mp 2275 8364 2565
mp 2201 8365 2565
mp 2175 8266 8366
intro 8367
mp 8265 2565 8368
intro 8369
gen 8370
mp 8245 8263 8371
intro 8372
dne 8373
intro 8374
gen 8375
gen 8376
gen 8377
mp 2299 8243 8378
intro 8379
imp 2097 89
imp 8291 2268
imp 8278 8382
imp 441 8383
imp 8328 2245
imp 8313 8385
imp 8298 8386
all 8387
imp 8356 89
imp 501 8389
imp 8390 89
imp 8355 8391
imp 8342 8392
imp 571 8393
all 8394
all 8395
spec 2281 112 2565
spec 8396 17 8397
spec 8388 5 8398
spec 8384 1 8399
= 0 17
imp 8401 89
= 2 112
imp 8403 89
all 8404
imp 8405 89
= 0 1
imp 8407 89
imp 8408 326
imp 97 8409
spec 210 0 2565
spec 8410 17 8411
spec 97 17 2565
mp 8406 8412 8413
refl 0
law 8415
subst 191 0 17 2565 8416
mp 2097 2565 8417
intro 8418
mp 8402 8414 8419
mp 571 8400 8420
mp 2275 8421 2565
mp 2201 8422 2565
mp 2177 8423 5278
intro 8424
dne 8425
mp 2175 2565 8426
intro 8427
mp 2189 2565 2565
intro 8429
intro 8430
mp 2200 2565 8431
intro 8432
dne 8433
mp 2097 8434 2565
spec 3 1 2565
= 430 1
* 0 5
spec 49 5 2565
= 430 4999
refl 69
law 8441
subst 8440 17 0 2565 8442
subst 8437 8438 0 8439 8443
subst 5107 69 0 8444 5109
subst 5088 2 1 8436 8445
subst 5088 1 112 8435 8446
mp 2175 2565 8447
intro 8448
mp 8381 8428 8449
intro 8450
dne 8451
intro 8452
intro 8453
gen 8454
gen 8455
gen 8456
gen 8457
mp 2288 8380 8458
intro 8459
mp 2272 2565 2565
intro 8461
intro 8462
mp 2274 2565 8463
intro 8464
dne 8465
mp 571 8466 2565
= 523 127
imp 8468 89
imp 5169 8469
imp 8470 89
+ 5233 17
= 8472 446
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 5169 8477
imp 8478 89
imp 2229 8474
imp 8480 89
+ 5143 1
= 8482 590
imp 8483 89
imp 8302 8484
imp 8485 89
= 112 1
= 5 17
imp 8488 89
imp 8487 8489
+ 2230 5
= 8491 446
imp 8492 89
imp 589 8493
imp 8494 89
+ 5143 17
= 8496 590
imp 8497 89
imp 3443 8498
imp 8499 89
+ 7417 1
= 8501 590
imp 8502 89
imp 8302 8503
imp 8504 89
= 127 5
imp 8506 2248
imp 8507 89
imp 8505 8508
imp 8500 8509
* 590 446
+ 8511 112
= 8512 597
imp 8513 89
imp 3447 8514
imp 8515 89
* 590 5
+ 8517 1
= 8518 597
imp 8519 89
imp 3501 8520
imp 8521 89
= 446 5
imp 8487 89
imp 8523 8524
imp 8525 89
imp 8522 8526
imp 8516 8527
all 8528
= 740 765
imp 8530 89
all 8531
imp 8532 89
* 597 590
+ 8534 17
= 8535 765
imp 8536 89
imp 8533 8537
imp 8538 89
= 7 765
imp 8540 89
all 8541
imp 8542 89
* 597 5
+ 8544 1
= 8545 765
imp 8546 89
imp 8543 8547
imp 8548 89
= 590 5
imp 8550 2248
imp 8551 89
imp 8549 8552
imp 8539 8553
all 8554
all 8555
= 740 798
imp 8557 89
all 8558
imp 8559 89
* 765 112
+ 8561 17
= 8562 798
imp 8563 89
imp 8560 8564
imp 8565 89
= 7 798
imp 8567 89
all 8568
imp 8569 89
* 765 5
+ 8571 1
= 8572 798
imp 8573 89
imp 8570 8574
imp 8575 89
imp 8576 2250
imp 8566 8577
all 8578
all 8579
all 8580
= 2231 1036
imp 8582 89
imp 2229 8583
imp 8584 89
= 2241 1036
imp 8586 89
imp 2239 8587
imp 8588 89
imp 8589 2250
imp 8585 8590
all 8591
all 8592
all 8593
all 8594
spec 2257 446 2565
spec 8595 127 8596
spec 8581 112 8597
spec 8556 5 8598
spec 8529 1 8599
spec 8510 17 8600
mp 8495 8601 2565
mp 8481 8602 2565
mp 8488 2565 2565
intro 8604
intro 8605
mp 8490 8603 8606
intro 8607
dne 8608
subst 8486 5 17 8609 2565
intro 8610
mp 2229 2565 2565
mp 8473 8612 2565
intro 8613
mp 8481 8611 8614
mp 2235 2565 8615
intro 8616
gen 8617
mp 8475 2565 8618
intro 8619
dne 8620
intro 8621
mp 8476 2565 2565
intro 8623
intro 8624
mp 8478 2565 8625
intro 8626
dne 8627
mp 8476 8622 8628
intro 8629
mp 5169 2565 2565
intro 8631
intro 8632
mp 8478 2565 8633
intro 8634
dne 8635
mp 5169 8630 8636
intro 8637
= 5 127
imp 2606 8639
imp 441 8479
imp 8641 89
imp 8640 8642
mp 8641 2565 2565
intro 8644
intro 8645
mp 8643 2565 8646
intro 8647
dne 8648
mp 441 8649 2565
mp 8479 8638 8650
intro 8651
mp 2265 2565 2565
intro 8653
intro 8654
mp 2267 2565 8655
intro 8656
dne 8657
mp 2265 8652 8658
intro 8659
mp 2263 2565 2565
intro 8661
intro 8662
mp 2267 2565 8663
intro 8664
dne 8665
mp 2263 8660 8666
intro 8667
mp 2268 8668 2565
mp 8471 2565 8669
intro 8670
gen 8671
mp 2270 8467 8672
intro 8673
dne 8674
intro 8675
intro 8676
intro 8677
gen 8678
gen 8679
gen 8680
gen 8681
mp 2282 8460 8682
intro 8683
= 446 193
imp 8685 89
all 8686
spec 419 127 2565
= 313 380
imp 8689 89
all 8690
imp 8691 89
= 313 636
imp 8693 89
all 8694
imp 8695 89
imp 3085 326
imp 8696 8697
imp 108 326
imp 322 8699
all 8700
spec 125 51 2565
spec 8701 168 8702
spec 8698 127 8703
imp 97 317
spec 175 0 2565
spec 8705 17 8706
mp 8406 8707 8413
mp 8692 8704 8708
intro 8612
intro 8710
mp 2234 2565 8711
intro 8712
dne 8713
mp 2229 8709 8714
mp 8298 8688 8715
= 127 17
imp 2246 89
imp 8717 8718
imp 8719 89
= 637 6
imp 8721 89
all 8722
imp 8723 89
* 193 127
+ 8725 112
= 8726 590
imp 8727 89
imp 8724 8728
imp 8729 89
* 193 17
+ 8731 5
= 8732 590
imp 8733 89
imp 173 8734
imp 8735 89
= 2155 112
imp 8737 89
all 8738
imp 8739 89
= 446 1
imp 6302 8741
imp 6427 8742
spec 214 127 2565
spec 8743 17 8744
= 740 168
imp 8746 89
all 8747
imp 8748 89
* 6 112
+ 8750 17
= 8751 597
+ 58 127
= 8753 597
imp 8754 445
imp 8752 8755
imp 8749 8756
+ 278 112
= 8758 765
+ 979 446
= 8760 765
imp 8761 204
imp 8759 8762
imp 1906 8763
all 8764
+ 2088 127
= 8766 798
= 662 798
imp 8768 204
imp 8767 8769
imp 1727 8770
all 8771
all 8772
= 644 1036
= 647 1036
imp 8775 204
imp 8774 8776
imp 642 8777
all 8778
all 8779
all 8780
= 644 1179
= 647 1179
imp 8783 204
imp 8782 8784
imp 642 8785
all 8786
all 8787
all 8788
all 8789
spec 656 590 2565
spec 8790 1 8791
spec 8781 5 8792
spec 8773 112 8793
spec 8765 17 8794
spec 8757 127 8795
mp 173 8796 2565
mp 8733 8797 2565
mp 8727 8798 2565
mp 8740 8745 8799
= 1046 168
imp 8801 89
all 8802
imp 8803 89
* 6 446
+ 8805 127
= 8806 597
+ 58 17
= 8808 597
imp 8809 6302
imp 8807 8810
imp 8804 8811
= 2352 380
imp 8813 89
all 8814
imp 8815 89
+ 278 446
= 8817 765
+ 979 112
= 8819 765
imp 8820 204
imp 8818 8821
imp 8816 8822
all 8823
= 1023 636
imp 8825 89
all 8826
imp 8827 89
+ 2088 590
= 8829 798
imp 8830 8769
imp 8828 8831
all 8832
all 8833
spec 8781 112 8792
spec 8834 5 8835
spec 8824 127 8836
spec 8812 17 8837
mp 8724 8838 2565
mp 8727 8839 2565
mp 8733 8840 2565
mp 2468 8800 8841
mp 8717 2565 8842
+ 8725 5
= 8726 8844
= 7928 42
imp 8846 8717
= 7930 13
imp 8848 8523
all 8849
spec 46 112 2565
spec 8850 5 8851
spec 8847 8725 8852
= 8806 1
= 597 1
= 8751 8808
refl 127
law 8857
subst 8314 127 17 8842 8858
refl 8732
law 8860
subst 8856 17 127 8859 8861
= 1 8751
subst 8863 8732 590 2565 8861
subst 8855 8732 8844 8862 8864
subst 8854 590 8844 8865 2565
mp 8845 8853 8866
mp 2246 8843 8867
intro 8868
intro 8869
mp 8733 2565 2565
intro 8871
intro 8872
mp 8735 2565 8873
intro 8874
dne 8875
mp 8733 8870 8876
intro 8877
mp 173 2565 2565
intro 8879
intro 8880
mp 8735 2565 8881
intro 8882
dne 8883
mp 173 8878 8884
intro 8885
+ 5092 17
= 8887 597
imp 8888 89
imp 3080 8889
imp 8890 89
subst 8891 446 193 2565 2565
mp 8736 8886 8892
intro 8893
mp 8727 2565 2565
intro 8895
intro 8896
mp 8729 2565 8897
intro 8898
dne 8899
mp 8727 8894 8900
intro 8901
mp 8724 2565 2565
intro 8903
intro 8904
mp 8729 2565 8905
intro 8906
dne 8907
mp 8724 8902 8908
intro 8909
* 1 446
+ 8911 127
= 8912 597
imp 8913 89
imp 2570 8914
imp 8915 89
subst 8916 446 193 2565 2565
mp 8730 8910 8917
mp 8720 2565 8918
intro 8919
gen 8920
mp 8687 8716 8921
intro 8922
dne 8923
intro 8924
intro 8925
gen 8926
gen 8927
gen 8928
gen 8929
gen 8930
gen 8931
mp 2258 8684 8932
intro 8933
= 2174 127
imp 8935 89
imp 501 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 326 8944
spec 2186 5 2565
spec 8945 1 8946
spec 8410 1 8411
mp 97 8948 3846
subst 191 0 1 2565 8416
mp 191 2565 8950
intro 8951
mp 8408 8949 8952
mp 326 8947 8953
imp 8245 89
imp 8291 89
all 8956
imp 8957 89
spec 8956 1 2565
imp 2268 8291
imp 2245 8328
all 8961
imp 8391 8355
all 8963
all 8964
spec 2205 112 2565
spec 8965 17 8966
spec 8962 5 8967
spec 8960 1 8968
mp 2178 8969 2565
mp 2201 8959 8970
intro 8971
mp 8958 2565 8972
intro 8973
gen 8974
mp 2180 2565 8975
intro 8976
dne 8977
mp 8955 2565 8978
intro 8979
gen 8980
mp 2183 8954 8981
intro 8982
dne 8983
mp 2223 2565 8984
intro 8985
= 5 5
imp 191 8987
+ 59 17
= 8989 17
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 186 8994
imp 8995 89
imp 326 8996
imp 8997 89
imp 8988 8998
imp 8999 89
spec 2221 5 2565
refl 5
law 9002
intro 9003
mp 8988 2565 9004
imp 326 8408
spec 189 0 2565
spec 9006 1 9007
mp 326 9008 2565
= 1 5
refl 1
law 9011
subst 9010 1 0 2565 9012
mp 8407 9009 9013
intro 9014
dne 9015
intro 9016
mp 8997 9005 9017
intro 9018
mp 9000 9001 9019
intro 9020
mp 2223 2565 9021
intro 9022
mp 192 8986 9023
intro 9024
dne 9025
gen 9026
gen 9027
mp 2225 8934 9028
intro 9029
spec 9006 17 9007
= 313 168
imp 9032 89
all 9033
imp 9034 89
imp 186 326
imp 9035 9036
spec 8701 193 8702
spec 9037 17 9038
spec 8705 1 8706
mp 97 9040 3846
mp 317 9039 9041
mp 501 9042 5289
mp 571 9031 9043
subst 2188 17 0 2565 3844
mp 8401 9044 9045
intro 9046
dne 9047
intro 9048
mp 2189 2565 9049
mp 501 2565 5289
spec 2192 5 2565
mp 2175 9052 5281
intro 9053
mp 2194 9051 9054
intro 9055
intro 9056
mp 2198 9050 9057
intro 9058
intro 9059
gen 9060
gen 9061
gen 9062
gen 9063
mp 2206 9030 9064
intro 9065
spec 419 1 2565
mp 326 9067 2565
+ 148 1
= 9069 127
imp 9070 89
imp 2263 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
= 2174 446
imp 9080 89
imp 501 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
subst 2207 5 193 2565 9003
= 7 168
imp 9091 89
all 9092
imp 9093 89
+ 979 5
= 9095 127
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9094 9100
imp 9101 89
imp 9102 89
all 9103
spec 397 1 2565
spec 396 17 9105
= 7 636
imp 9107 89
all 9108
imp 9109 89
+ 2088 1
= 9111 446
imp 9112 89
imp 9110 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
= 7 638
imp 9122 89
all 9123
imp 9124 89
+ 643 1
= 9126 590
imp 9127 89
imp 9125 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
spec 9134 1 2565
imp 661 9097
imp 9138 89
spec 9116 5 2565
mp 661 2565 2565
mp 9096 9141 2565
intro 9142
mp 9139 9140 9143
intro 9144
mp 9118 9137 9145
intro 9146
mp 9136 2565 9147
intro 9148
gen 9149
mp 9098 2565 9150
intro 9151
dne 9152
intro 9153
mp 9099 2565 2565
intro 9155
intro 9156
mp 9101 2565 9157
intro 9158
dne 9159
mp 9099 9154 9160
intro 9161
mp 9094 2565 2565
intro 9163
intro 9164
mp 9101 2565 9165
intro 9166
dne 9167
mp 9094 9162 9168
intro 9169
mp 9102 9170 2565
mp 9121 2565 9171
intro 9172
gen 9173
mp 9104 9106 9174
intro 9175
dne 9176
subst 9089 193 5 9090 9177
mp 9079 2565 9178
intro 9179
gen 9180
mp 196 9068 9181
intro 9182
dne 9183
intro 9184
gen 9185
gen 9186
mp 2187 9066 9187
intro 9188
imp 1633 89
* 17 380
+ 2164 9191
+ 70 9191
= 9192 9193
+ 7393 1
= 9195 9069
= 7393 148
imp 9196 9197
= 7351 8
= 7350 5
imp 9199 9200
all 9201
spec 40 2164 2565
spec 9202 70 9203
spec 9198 9191 9204
* 112 636
+ 7393 9206
= 9207 1
* 18 380
* 5182 636
= 9210 1
* 636 17
* 193 112
+ 148 9206
= 9213 9214
= 1 5175
mp 2154 2565 2565
intro 9217
intro 9218
mp 2162 2565 9219
intro 9220
dne 9221
imp 3118 89
imp 9223 6302
spec 240 127 2565
spec 9224 112 9225
mp 9190 9226 2565
mp 1638 9222 9227
refl 113
law 9229
subst 9216 113 127 9228 9230
subst 8314 127 113 9231 8858
s 5175
* 9233 112
= 9234 1
+ 17 5101
+ 4999 9236
= 1 9214
= 9214 1
+ 4999 9191
+ 4986 9206
+ 4986 1
= 9241 9242
= 9206 1
* 17 3233
* 112 7970
= 9246 1
+ 5213 5101
* 112 127
+ 5215 9249
+ 1 9249
= 9250 9251
refl 9248
law 9253
subst 9252 5213 17 5224 9254
spec 5231 112 5238
subst 9247 9248 9236 9255 9256
= 9206 335
= 128 7928
spec 15 112 2565
spec 9259 51 9260
= 1 7979
= 7979 1
= 7983 193
refl 3280
law 9265
subst 9264 3279 112 6329 9266
addS 112 0
law 9268
subst 9263 3280 380 9267 9269
refl 3274
law 9271
subst 9262 3274 380 9270 9272
subst 5082 3274 3233 9261 9273
refl 9191
law 9275
subst 9258 380 3233 9274 9276
subst 9244 9245 9236 9257 9277
refl 9240
law 9279
subst 9243 9191 9236 9278 9280
+ 1 9206
= 9214 9282
spec 5093 1 5094
refl 9193
law 9285
subst 9283 70 4999 9284 9286
subst 9239 9240 9237 9281 9287
subst 9238 9193 9237 9288 9286
+ 51 3270
* 9290 17
+ 5 127
+ 51 9292
* 9293 112
= 9294 1
+ 4999 5101
+ 17 9296
+ 112 9242
+ 4986 113
= 9298 9299
spec 3247 4999 3248
spec 9300 5101 9301
* 3270 17
+ 3319 9303
* 9292 112
+ 3321 9305
= 9306 1
+ 17 9303
+ 112 9305
= 9309 113
= 9305 1
+ 4999 430
+ 4986 2230
= 9313 9242
= 5233 4997
spec 66 112 2565
spec 9315 17 9316
refl 9312
law 9318
subst 9314 430 5101 9317 9319
* 9292 1
+ 59 5233
= 9321 9322
spec 80 1 2565
spec 79 112 9324
spec 9323 17 9325
subst 9311 9312 9296 9320 9326
refl 9308
law 9328
subst 9310 9303 9296 9327 9329
+ 1 9305
= 9306 9331
refl 9304
law 9333
subst 9332 3319 17 3327 9334
subst 9307 9308 9297 9330 9335
* 9293 1
+ 55 9321
= 9337 9338
spec 3364 3270 3365
spec 9339 17 9340
subst 9295 9304 9297 9336 9341
subst 9295 9297 9237 9302 9342
= 9234 5092
s 113
= 9233 1
+ 3270 51
+ 9292 51
= 9348 1
+ 1 3233
+ 5 313
= 9351 3258
spec 34 1 2565
spec 33 51 9353
spec 9352 112 9354
+ 1 3274
+ 5 7979
= 9357 8
refl 9356
law 9359
subst 9358 3274 3233 9261 9360
+ 9292 1
= 9362 3245
spec 23 1 2565
spec 22 112 9364
spec 9363 51 9365
subst 9349 9356 9350 9361 9366
subst 9349 9350 9290 9355 9367
s 3270
= 1 9348
+ 3270 0
s 9371
+ 9292 0
s 9373
= 9374 193
add0 3270
law 9376
refl 9372
law 9378
subst 9375 9371 3270 9377 9379
addS 3270 0
law 9381
subst 9349 9372 9369 9380 9382
refl 9347
law 9384
subst 9370 9347 9369 9383 9385
= 9233 193
spec 9259 1 9260
refl 9345
law 9389
subst 9387 113 3270 9388 9390
subst 9346 9369 9347 9386 9391
subst 9346 9347 9290 9368 9392
* 9345 17
refl 9394
law 9395
subst 9344 9345 9290 9393 9396
subst 9235 9291 9237 9343 9397
subst 9235 9237 9193 9289 9398
subst 9215 113 127 9232 9399
* 638 112
= 1 9401
= 18 0
imp 1799 9403
* 59 4664
= 9405 17
imp 9406 89
imp 1146 9407
imp 9408 89
imp 9409 89
imp 1769 9410
imp 9411 89
imp 9412 89
imp 1836 9413
imp 9414 89
imp 9415 89
imp 1801 9416
imp 9417 89
imp 9418 89
all 9419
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
imp 642 9430
imp 9431 89
imp 9404 9432
imp 9433 89
imp 5377 2606
imp 2388 4037
imp 9436 89
imp 9437 89
imp 5654 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 5653 9452
imp 9453 89
imp 9435 9454
imp 9455 89
s 848
+ 9457 1
= 9458 638
imp 9459 89
all 9460
imp 9461 89
imp 9462 191
= 1046 848
imp 9464 89
all 9465
imp 9466 89
= 7454 1187
= 1046 7520
imp 9469 89
all 9470
imp 9471 89
+ 7525 446
= 17 9473
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 9472 9478
imp 9479 89
imp 9480 89
imp 7517 9481
imp 9482 89
imp 9483 89
imp 258 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 7479 1272
imp 9493 89
imp 9494 89
imp 9492 9495
imp 9496 89
imp 9497 89
imp 9468 9498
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
imp 9467 9512
imp 9513 89
imp 9463 9514
imp 9515 89
* 1 636
= 9401 9517
imp 9516 9518
imp 9456 9519
s 1022
+ 9521 1
= 9522 848
imp 9523 89
all 9524
imp 9525 89
imp 9526 191
= 2352 1022
imp 9528 89
all 9529
imp 9530 89
= 7509 1321
= 1046 7595
imp 9533 89
all 9534
imp 9535 89
+ 7600 446
= 17 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9536 9542
imp 9543 89
imp 9544 89
imp 7592 9545
imp 9546 89
imp 9547 89
imp 258 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 7545 1272
imp 9557 89
imp 9558 89
imp 9556 9559
imp 9560 89
imp 9561 89
imp 9532 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9531 9576
imp 9577 89
imp 9527 9578
imp 9579 89
* 1 638
= 1120 9581
imp 9580 9582
imp 6263 9583
all 9584
s 1222
+ 9586 1
= 9587 380
imp 9588 89
all 9589
imp 9590 89
imp 9591 191
= 740 1222
imp 9593 89
all 9594
imp 9595 89
= 1912 1648
= 1046 7701
imp 9598 89
all 9599
imp 9600 89
+ 7706 446
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9601 9607
imp 9608 89
imp 9609 89
imp 7698 9610
imp 9611 89
imp 9612 89
imp 258 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 1951
imp 9622 89
imp 9623 89
imp 9597 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9596 9638
imp 9639 89
imp 9592 9640
imp 9641 89
= 1469 2089
imp 9642 9643
imp 6288 9644
all 9645
all 9646
spec 2095 127 2565
spec 9647 112 9648
spec 9585 17 9649
spec 9520 18 9650
mp 2128 9651 2565
imp 7452 191
imp 2388 9495
imp 9654 89
imp 9655 89
imp 7455 9656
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
imp 9667 89
all 9668
imp 9669 89
imp 3524 9670
imp 9671 89
imp 9653 9672
imp 9673 89
= 113 0
imp 9462 9675
* 59 6438
= 9677 17
imp 9678 89
imp 1146 9679
imp 9680 89
imp 9681 89
imp 7479 9682
imp 9683 89
imp 9684 89
imp 9492 9685
imp 9686 89
imp 9687 89
imp 9468 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9467 9702
imp 9703 89
imp 9676 9704
imp 9705 89
imp 9674 9706
imp 9456 9707
imp 7507 191
imp 1075 9559
imp 9710 89
imp 9711 89
imp 7510 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 3559 9726
imp 9727 89
imp 9709 9728
imp 9729 89
imp 9526 216
imp 7545 1843
imp 9732 89
imp 9733 89
imp 9556 9734
imp 9735 89
imp 9736 89
imp 9532 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9531 9751
imp 9752 89
imp 9731 9753
imp 9754 89
imp 9730 9755
imp 6263 9756
all 9757
= 2849 380
imp 9759 89
all 9760
imp 9761 89
imp 9762 191
= 1912 1179
imp 2895 1951
imp 9765 89
imp 9766 89
imp 9764 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 8533 9781
imp 9782 89
imp 9763 9783
imp 9784 89
imp 9591 216
imp 9621 2010
imp 9787 89
imp 9788 89
imp 9597 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9596 9803
imp 9804 89
imp 9786 9805
imp 9806 89
imp 9785 9807
imp 6288 9808
all 9809
all 9810
spec 2036 127 2565
spec 9811 112 9812
spec 9758 17 9813
spec 9708 5 9814
mp 2128 9815 2565
mp 2153 9816 2565
mp 9434 9652 9817
refl 9212
law 9819
subst 9402 9212 9209 9818 9820
subst 9211 9212 9193 9400 9821
+ 4986 9236
+ 5 9823
= 1 9210
+ 5 17
* 9826 3233
+ 17 112
* 9828 7970
= 9829 1
+ 5 4986
+ 9831 9236
* 17 127
+ 17 9833
+ 9834 1
+ 9833 1
+ 17 9836
= 9835 9837
+ 112 8
= 159 9839
all 9840
spec 23 5 2565
spec 9841 4986 9842
spec 9838 9236 9843
* 5 3233
+ 9845 9245
* 17 7970
+ 9847 9246
= 9848 1
+ 9831 9245
+ 9834 9246
= 9851 9835
refl 9850
law 9853
subst 9852 9245 9236 9257 9854
+ 1 9246
= 9848 9856
= 9847 1
* 5 51
+ 9859 4986
+ 5213 9833
+ 1 9833
= 9861 9862
spec 53 5 2565
refl 9860
law 9865
subst 9863 9859 5 9864 9866
* 17 313
+ 5213 70
= 9868 9869
* 112 8
+ 148 335
= 9871 9872
all 9873
spec 74 5 2565
spec 9874 51 9875
spec 9870 112 9876
subst 9858 9860 9831 9867 9877
refl 9846
law 9879
subst 9857 9845 9831 9878 9880
subst 9849 9850 9832 9855 9881
* 9828 1
+ 70 335
= 9883 9884
* 135 1
+ 335 59
= 9886 9887
all 9888
spec 80 5 2565
spec 9889 17 9890
spec 9885 3233 9891
subst 9830 9846 9832 9882 9892
subst 9830 9832 9824 9844 9893
* 9826 380
* 9828 636
= 9896 9883
refl 9895
law 9898
subst 9897 380 3233 9274 9899
= 9210 9517
spec 3271 5 3272
refl 9209
law 9903
subst 9901 18 9826 9902 9904
subst 9211 9895 9827 9900 9905
subst 9211 9827 9824 9894 9906
subst 9825 9209 9824 9907 9904
+ 9831 9191
+ 9834 9206
= 9910 9835
refl 9909
law 9912
subst 9911 9191 9236 9278 9913
= 9207 9282
= 7393 1
= 7393 70
refl 2164
law 9918
subst 9917 380 3233 9274 9919
subst 9916 9845 9831 9878 9920
refl 9192
law 9922
subst 9915 2164 9831 9921 9923
subst 9208 9909 9832 9914 9924
subst 9208 9832 9824 9844 9925
subst 9208 9824 9209 9908 9926
subst 9208 9209 9193 9822 9927
mp 9194 9205 9928
mp 2165 2565 9929
intro 9930
= 7393 64
imp 6236 191
imp 5377 9933
imp 3726 191
imp 3124 9935
all 9936
spec 1300 127 2565
spec 9937 112 9938
spec 9934 17 9939
mp 1633 9940 2565
mp 2128 9941 2565
subst 2188 17 0 9942 3844
= 9517 8438
imp 9674 191
imp 7452 9945
spec 9937 380 9938
spec 9946 5 9947
= 128 636
imp 9949 89
all 9950
imp 9951 89
imp 2724 3118
imp 5377 9953
spec 3131 112 3133
spec 9954 380 9955
mp 1633 9956 2565
spec 102 112 2565
mp 9952 9957 9958
mp 1727 9948 9959
mp 2153 9960 2565
subst 2207 5 0 9961 9003
* 0 636
= 9963 1
= 1 8438
spec 49 1 2565
refl 48
law 9967
subst 9965 48 0 9966 9968
* 0 3233
spec 49 3233 2565
= 9963 48
* 0 380
refl 9973
law 9974
subst 9972 380 3233 9274 9975
subst 9964 9970 0 9971 9976
subst 9964 0 48 9969 9977
subst 9944 0 5 9962 9978
subst 9932 0 17 9943 9979
mp 2165 2565 9980
intro 9981
mp 9190 9931 9982
intro 9983
dne 9984
intro 9985
intro 9986
intro 9987
gen 9988
gen 9989
gen 9990
gen 9991
gen 9992
mp 2173 9189 9993
intro 9994
imp 1305 89
spec 2576 17 2577
mp 9996 9997 2565
= 9212 2164
imp 4763 89
all 10000
spec 892 127 2565
= 9401 7393
* 848 127
= 10004 7350
imp 1146 89
all 10006
spec 892 17 2565
* 1022 446
= 10009 7363
= 69 193
imp 10011 89
all 10012
= 59 0
imp 10014 89
spec 198 59 2565
= 0 59
spec 9006 59 9007
= 313 148
imp 10019 89
all 10020
imp 10021 89
imp 326 10022
imp 571 10023
spec 333 5 2565
spec 10024 1 10025
imp 4199 326
spec 991 590 2565
spec 10027 5 10028
mp 1372 10029 2565
mp 322 10026 10030
imp 4008 326
spec 991 112 2565
spec 10032 1 10033
mp 1146 10034 2565
mp 326 10031 10035
mp 330 10018 10036
= 1 69
refl 59
law 10039
subst 10038 59 0 2565 10040
mp 10017 10037 10041
intro 10042
mp 10015 10016 10043
* 1222 590
* 446 1022
= 10045 10046
* 10045 193
* 10046 193
= 10048 10049
* 1187 597
* 10051 193
* 590 1222
* 10053 193
= 10052 10054
= 10051 10053
imp 10055 10056
* 1321 765
* 10058 193
= 10059 221
= 10058 5
imp 10060 10061
all 10062
spec 229 10045 2565
spec 10063 10046 10064
spec 10057 1 10065
* 10051 1
* 10053 1
= 10067 10068
* 10051 430
= 10070 1
* 69 590
* 1222 10072
* 10046 69
* 430 597
* 1187 10075
= 10076 1
* 1222 112
* 1187 127
= 10079 1
* 1022 17
* 10081 5
* 10082 446
* 10078 17
* 10084 590
= 10085 1
* 17 446
* 5 10087
* 446 597
* 17 10089
* 5 10090
+ 10088 10091
* 10053 430
= 1 10093
= 10093 1
+ 446 10089
* 10096 4678
* 590 765
+ 590 10098
* 10099 5101
= 10100 1
* 446 4678
* 10089 4678
+ 10102 10103
* 590 5101
* 10098 5101
+ 10105 10106
= 10107 1
+ 10088 10103
* 112 590
* 17 10110
+ 10111 10106
+ 10111 1
= 10112 10113
= 10106 1
* 17 597
* 5 10116
* 446 10117
* 112 765
* 17 10119
* 590 10120
= 10121 1
* 446 10116
* 5 10123
* 590 10119
* 17 10125
= 10126 70
= 10125 1
* 10087 597
* 10110 1
* 590 1
* 112 10131
= 10130 10132
* 2240 1
* 127 59
= 10134 10135
all 10136
spec 86 17 2565
spec 10137 446 10138
spec 10133 597 10139
* 7426 597
* 590 112
* 10142 765
* 1 765
= 10143 10144
* 1 590
= 10131 10146
spec 66 446 2565
spec 10147 17 10148
refl 10141
law 10150
subst 10145 7426 10087 10149 10151
= 1 10143
* 10142 1
* 590 335
= 10154 10155
* 8544 1
* 597 59
= 10157 10158
all 10159
spec 86 446 2565
spec 10160 17 10161
spec 10156 597 10162
subst 10153 10141 10123 10163 10151
subst 10128 10141 10129 10152 10164
subst 10128 10129 10090 10140 10165
refl 10124
law 10167
subst 10127 10123 10090 10166 10168
* 5 446
* 10170 10116
* 17 590
* 10172 1
* 17 10131
= 10173 10174
* 148 1
* 112 59
= 10176 10177
all 10178
spec 86 5 2565
spec 10179 446 10180
spec 10175 10116 10181
* 7417 10116
* 7881 10119
* 1 10119
= 10184 10185
spec 10147 5 10148
refl 10183
law 10188
subst 10186 7417 10170 10187 10189
= 1 10184
* 7881 1
* 590 70
= 10192 10193
spec 10160 5 10161
spec 10194 10116 10195
subst 10191 10183 10118 10196 10189
subst 10122 10183 10171 10190 10197
subst 10122 10171 10124 10182 10198
subst 10122 10124 10091 10169 10199
* 597 4678
* 446 10201
* 765 5101
* 590 10203
= 10204 10131
= 10203 1
* 597 17
* 5 10207
* 17 8561
= 10209 70
* 765 1
= 10211 10144
spec 66 597 2565
spec 10212 17 10213
refl 10208
law 10215
subst 10210 10207 10116 10214 10216
* 5 597
* 10218 17
* 17 765
* 10220 1
* 17 10211
= 10221 10222
spec 10179 597 10180
spec 10223 17 10224
* 8544 17
* 765 17
* 10227 112
= 10228 5092
spec 10212 5 10213
refl 10226
law 10231
subst 10229 8544 10218 10230 10232
= 1 10228
* 10227 1
* 765 70
= 10235 10236
* 798 5
* 10238 1
* 798 59
= 10239 10240
all 10241
spec 86 597 2565
spec 10242 5 10243
spec 10237 17 10244
subst 10234 10226 10201 10245 10232
subst 10206 10226 10219 10233 10246
subst 10206 10219 10208 10225 10247
subst 10206 10208 10117 10217 10248
refl 10202
law 10250
subst 10205 10201 10117 10249 10251
* 10098 1
* 590 10211
= 10253 10254
spec 10160 597 10161
spec 10255 4678 10256
subst 10115 10202 10118 10252 10257
subst 10115 10118 10091 10200 10258
refl 10109
law 10260
subst 10114 10103 10091 10259 10261
+ 1 10106
= 10107 10263
= 10105 1
* 5 7426
* 17 10142
= 10267 70
refl 10266
law 10269
subst 10268 7426 10087 10149 10270
* 10170 17
spec 10175 17 10181
* 7417 17
* 7881 112
= 10275 5092
refl 10274
law 10277
subst 10276 7417 10170 10187 10278
= 1 10275
spec 10194 17 10195
subst 10280 10274 10102 10281 10278
subst 10265 10274 10272 10279 10282
subst 10265 10272 10266 10273 10283
subst 10265 10266 10088 10271 10284
refl 10104
law 10286
subst 10264 10102 10088 10285 10287
subst 10108 10109 10092 10262 10288
* 10099 1
+ 10131 10253
= 10290 10291
* 3448 1
* 597 1
+ 10294 59
= 10293 10295
all 10296
spec 80 446 2565
spec 10297 10089 10298
spec 10292 4678 10299
subst 10101 10104 10092 10289 10300
* 10096 69
* 10099 430
= 10303 10290
refl 10302
law 10305
subst 10304 69 4678 5095 10306
* 1 430
= 10093 10308
= 10053 1
+ 51 597
* 446 10311
+ 51 765
* 590 10313
= 10314 1
* 446 51
+ 10316 10089
* 590 51
+ 10318 10098
+ 1 10098
= 10319 10320
spec 53 446 2565
refl 10317
law 10323
subst 10321 10316 446 10322 10324
* 590 313
+ 10318 10131
= 10326 10327
* 597 8
+ 8544 10294
= 10329 10330
all 10331
spec 74 446 2565
spec 10332 51 10333
spec 10328 597 10334
subst 10315 10317 10096 10325 10335
= 10053 10131
= 1222 1
+ 597 51
+ 1 765
= 3645 10340
spec 15 597 2565
spec 10341 51 10342
+ 765 51
= 1 10344
= 10344 1
s 6122
+ 765 0
s 10348
= 10349 193
add0 597
law 10351
refl 10347
law 10353
subst 10350 6122 597 10352 10354
addS 597 0
law 10356
subst 10346 10347 1022 10355 10357
refl 10339
law 10359
subst 10345 10339 1022 10358 10360
subst 10338 10339 10311 10343 10361
refl 10046
law 10363
subst 10337 1022 10311 10362 10364
subst 10310 10312 10096 10336 10365
refl 10074
law 10367
subst 10309 10046 10096 10366 10368
subst 10095 10302 10097 10307 10369
subst 10095 10097 10092 10301 10370
subst 10094 10074 10092 10371 10368
+ 4678 10117
* 10373 446
+ 5101 10120
* 10375 590
= 10376 1
* 4678 446
* 10117 446
+ 10378 10379
* 5101 590
* 10120 590
+ 10381 10382
= 10383 1
+ 10088 10379
+ 10111 10382
= 10386 10113
= 10382 1
* 10116 446
* 5 10389
* 10119 590
* 17 10391
= 10392 70
= 10391 1
* 597 446
* 17 10395
* 765 590
* 112 10397
= 10398 335
spec 10212 446 10213
refl 10396
law 10401
subst 10399 10395 10089 10400 10402
* 10119 1
* 112 10211
= 10404 10405
spec 10137 597 10138
spec 10406 446 10407
subst 10394 10396 10090 10403 10408
refl 10390
law 10410
subst 10393 10389 10090 10409 10411
* 10120 1
* 17 10404
= 10413 10414
spec 10179 10116 10180
spec 10415 446 10416
subst 10388 10390 10091 10412 10417
refl 10385
law 10419
subst 10387 10379 10091 10418 10420
+ 1 10382
= 10383 10422
* 5101 1
* 17 335
= 10424 10425
spec 10179 17 10180
spec 10426 446 10427
refl 10380
law 10429
subst 10423 10378 10088 10428 10430
subst 10384 10385 10092 10421 10431
* 10375 1
+ 10424 10413
= 10433 10434
+ 9249 5
* 10436 1
* 9249 1
+ 10438 59
= 10437 10439
all 10440
spec 80 4678 2565
spec 10441 10117 10442
spec 10435 446 10443
subst 10377 10380 10092 10432 10444
= 10085 10146
= 10084 1
+ 17 10116
* 10448 5
+ 112 10119
* 10450 17
= 10451 1
* 10116 5
+ 69 10453
* 10119 17
+ 430 10455
= 10456 1
+ 4678 10453
+ 5101 10455
= 10459 5102
= 10455 1
* 17 10218
* 112 10220
= 10463 1
* 4678 597
spec 10426 597 10427
* 69 597
* 430 765
= 10468 10144
refl 10467
law 10470
subst 10469 69 4678 5095 10471
= 1 10468
* 430 1
* 112 70
= 10474 10475
spec 10137 5 10138
spec 10476 597 10477
subst 10473 10467 10462 10478 10471
subst 10464 10467 10465 10472 10479
subst 10464 10465 10117 10466 10480
* 17 8544
* 112 10227
= 10483 335
refl 10482
law 10485
subst 10484 8544 10218 10230 10486
spec 10406 5 10407
subst 10461 10482 10462 10487 10488
subst 10461 10462 10117 10481 10489
refl 10458
law 10491
subst 10460 10453 10117 10490 10492
+ 1 10455
= 10456 10494
refl 10454
law 10496
subst 10495 69 4678 5095 10497
subst 10457 10458 10373 10493 10498
* 10450 1
+ 335 10404
= 10500 10501
* 5175 1
+ 5233 59
= 10503 10504
all 10505
spec 80 17 2565
spec 10506 10116 10507
spec 10502 5 10508
subst 10452 10454 10373 10499 10509
= 10084 4999
= 10078 1
* 10311 17
* 10313 112
= 10514 1
+ 3319 10207
+ 3321 8561
= 10517 1
+ 17 10207
+ 112 8561
= 10520 113
refl 10519
law 10522
subst 10521 10207 10116 10214 10523
+ 1 8561
= 10517 10525
refl 10516
law 10527
subst 10526 3319 17 3327 10528
subst 10518 10519 10448 10524 10529
* 10313 1
+ 55 10211
= 10531 10532
spec 3364 597 3365
spec 10533 17 10534
subst 10515 10516 10448 10530 10535
= 10078 5092
refl 10081
law 10538
subst 10537 1022 10311 10362 10539
subst 10512 10513 10448 10536 10540
refl 10082
law 10542
subst 10511 10081 10448 10541 10543
subst 10447 10449 10373 10510 10544
refl 10083
law 10546
subst 10446 10082 10373 10545 10547
subst 10086 10374 10092 10445 10548
subst 10086 10092 10074 10372 10549
= 1 10085
* 1321 446
s 10552
+ 10553 1
= 10554 1744
imp 10555 89
all 10556
imp 10557 89
+ 1749 10552
= 17 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
imp 10566 89
imp 1741 10567
imp 10568 89
imp 10569 89
imp 258 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
* 1648 590
s 10579
+ 10580 1
= 10581 1811
imp 10582 89
all 10583
imp 10584 89
+ 1816 10579
= 17 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 10585 10591
imp 10592 89
imp 10593 89
imp 1808 10594
imp 10595 89
imp 10596 89
imp 258 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
+ 1022 127
= 10606 1222
+ 1921 1
= 10608 1222
imp 10609 89
all 10610
imp 10611 89
imp 10612 4205
= 2849 1187
imp 10614 89
all 10615
imp 10616 89
= 7690 1085
= 169 4381
imp 10619 89
all 10620
imp 10621 89
imp 10622 297
all 10623
all 10624
s 2984
* 10626 5
s 10627
= 1046 10628
imp 10629 89
all 10630
imp 10631 89
* 1 10628
+ 10633 446
= 17 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10632 10639
imp 10640 89
imp 10641 89
imp 10625 10642
imp 10643 89
imp 10644 89
imp 258 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 7726 4217
imp 10654 89
imp 10655 89
imp 10653 10656
imp 10657 89
imp 10658 89
imp 10618 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10617 10673
imp 10674 89
imp 10613 10675
imp 10676 89
+ 1742 1
= 10678 1187
imp 10679 89
all 10680
imp 10681 89
imp 10682 4279
= 2965 1321
imp 10684 89
all 10685
imp 10686 89
+ 1085 112
= 10688 1048
= 169 4492
imp 10690 89
all 10691
imp 10692 89
imp 10693 297
all 10694
all 10695
s 4294
* 10697 5
s 10698
= 1046 10699
imp 10700 89
all 10701
imp 10702 89
* 1 10699
+ 10704 446
= 17 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
imp 10712 89
imp 10696 10713
imp 10714 89
imp 10715 89
imp 258 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
= 637 10628
imp 10725 89
all 10726
imp 10727 89
+ 10633 127
= 17 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10728 10734
imp 10735 89
imp 10736 89
imp 10625 10737
imp 10738 89
imp 10739 89
imp 258 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 4327
imp 10749 89
imp 10750 89
imp 10724 10751
imp 10752 89
imp 10753 89
imp 10689 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10687 10768
imp 10769 89
imp 10683 10770
imp 10771 89
+ 1222 446
= 10773 1187
* 1085 597
s 10775
+ 10776 1
= 10777 7520
imp 10778 89
all 10779
imp 10780 89
+ 7525 10775
= 17 10782
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 10781 10787
imp 10788 89
imp 10789 89
imp 7517 10790
imp 10791 89
imp 10792 89
imp 258 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
* 10078 1
* 10802 590
= 10803 10079
imp 4763 10804
imp 10605 10805
imp 10801 10806
imp 10774 10807
imp 10772 10808
+ 1809 1
= 10810 1321
imp 10811 89
all 10812
imp 10813 89
imp 10814 4364
= 4274 1648
imp 10816 89
all 10817
imp 10818 89
+ 1048 112
= 10820 2868
= 169 4597
imp 10822 89
all 10823
imp 10824 89
imp 10825 297
all 10826
all 10827
s 4381
* 10829 5
s 10830
= 1046 10831
imp 10832 89
all 10833
imp 10834 89
* 1 10831
+ 10836 446
= 17 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10835 10842
imp 10843 89
imp 10844 89
imp 10828 10845
imp 10846 89
imp 10847 89
imp 258 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
= 637 10699
imp 10857 89
all 10858
imp 10859 89
+ 10704 127
= 17 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10860 10866
imp 10867 89
imp 10868 89
imp 10696 10869
imp 10870 89
imp 10871 89
imp 258 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 4438
imp 10881 89
imp 10882 89
imp 10856 10883
imp 10884 89
imp 10885 89
imp 10821 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10819 10900
imp 10901 89
imp 10815 10902
imp 10903 89
+ 1187 590
= 10905 1321
* 1048 765
s 10907
+ 10908 1
= 10909 7595
imp 10910 89
all 10911
imp 10912 89
+ 7600 10907
= 17 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 89
imp 7592 10922
imp 10923 89
imp 10924 89
imp 258 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
= 2609 10552
imp 4112 10934
imp 7545 10935
imp 10933 10936
imp 10906 10937
imp 10904 10938
all 10939
+ 7518 1
= 10941 1648
imp 10942 89
all 10943
imp 10944 89
= 765 0
imp 10945 10946
= 4359 1085
imp 10948 89
all 10949
imp 10950 89
+ 2868 112
= 10952 2984
s 4484
= 169 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 297
all 10959
all 10960
s 4492
* 10962 5
s 10963
= 1046 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 446
= 17 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
imp 10977 89
imp 10961 10978
imp 10979 89
imp 10980 89
imp 258 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
= 637 10831
imp 10990 89
all 10991
imp 10992 89
+ 10836 127
= 17 10994
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 10993 10999
imp 11000 89
imp 11001 89
imp 10828 11002
imp 11003 89
imp 11004 89
imp 258 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
* 59 1084
= 11014 17
imp 11015 89
imp 1146 11016
imp 11017 89
imp 11018 89
imp 11013 11019
imp 11020 89
imp 11021 89
imp 10989 11022
imp 11023 89
imp 11024 89
imp 10953 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 10951 11039
imp 11040 89
imp 10947 11041
imp 11042 89
+ 1321 597
= 11044 1648
imp 4199 1148
imp 7620 11046
imp 9621 11047
imp 11045 11048
imp 11043 11049
all 11050
all 11051
+ 7593 1
= 11053 1085
imp 11054 89
all 11055
imp 11056 89
= 798 0
imp 11057 11058
= 4471 1048
imp 11060 89
all 11061
imp 11062 89
+ 2984 112
= 11064 4294
s 4589
= 169 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 297
all 11071
all 11072
s 4597
* 11074 5
s 11075
= 1046 11076
imp 11077 89
all 11078
imp 11079 89
* 1 11076
+ 11081 446
= 17 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11080 11087
imp 11088 89
imp 11089 89
imp 11073 11090
imp 11091 89
imp 11092 89
imp 258 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
= 637 10964
imp 11102 89
all 11103
imp 11104 89
+ 10969 127
= 17 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11105 11111
imp 11112 89
imp 11113 89
imp 10961 11114
imp 11115 89
imp 11116 89
imp 258 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
* 59 1047
= 11126 17
imp 11127 89
imp 1146 11128
imp 11129 89
imp 11130 89
imp 11125 11131
imp 11132 89
imp 11133 89
imp 11101 11134
imp 11135 89
imp 11136 89
imp 11065 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11063 11151
imp 11152 89
imp 11059 11153
imp 11154 89
imp 1146 4213
imp 7726 11156
imp 10653 11157
imp 10618 11158
imp 11155 11159
all 11160
all 11161
all 11162
+ 7699 1
= 11164 1048
imp 11165 89
all 11166
imp 11167 89
imp 11168 1028
= 4578 2868
imp 11170 89
all 11171
imp 11172 89
+ 4294 112
= 11174 4381
v n22
s 11176
= 169 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 297
all 11182
all 11183
s 10954
* 11185 5
s 11186
= 1046 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 446
= 17 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
imp 11200 89
imp 11184 11201
imp 11202 89
imp 11203 89
imp 258 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
= 637 11076
imp 11213 89
all 11214
imp 11215 89
+ 11081 127
= 17 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11216 11222
imp 11223 89
imp 11224 89
imp 11073 11225
imp 11226 89
imp 11227 89
imp 258 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 1152
imp 11237 89
imp 11238 89
imp 11212 11239
imp 11240 89
imp 11241 89
imp 11175 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11173 11256
imp 11257 89
imp 11169 11258
imp 11259 89
imp 10748 1252
imp 10724 11261
imp 10689 11262
imp 11260 11263
all 11264
all 11265
all 11266
all 11267
+ 10626 1
= 11269 590
imp 11270 89
all 11271
imp 11272 89
imp 11273 1028
= 1030 2984
imp 11275 89
all 11276
imp 11277 89
= 1035 4492
v n23
s 11280
= 169 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 297
all 11286
all 11287
s 11066
* 11289 5
s 11290
= 1046 11291
imp 11292 89
all 11293
imp 11294 89
* 1 11291
+ 11296 446
= 17 11297
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 11295 11302
imp 11303 89
imp 11304 89
imp 11288 11305
imp 11306 89
imp 11307 89
imp 258 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 1155
imp 11317 89
imp 11318 89
imp 11279 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11278 11333
imp 11334 89
imp 11274 11335
imp 11336 89
= 1177 2868
imp 10856 1253
imp 11338 11339
imp 11337 11340
all 11341
all 11342
all 11343
all 11344
all 11345
spec 1262 1222 2565
spec 11346 1022 11347
spec 11268 446 11348
spec 11163 127 11349
spec 11052 10078 11350
spec 10940 10081 11351
spec 10809 5 11352
mp 10677 11353 2565
= 10773 1
= 6858 193
refl 6529
law 11357
subst 11356 6438 765 2565 11358
+ 127 597
+ 51 11360
= 1 6858
= 6858 1
+ 11360 51
+ 446 765
+ 11365 51
= 11366 1
+ 127 10311
spec 8006 597 8012
+ 127 10339
+ 446 10344
= 11371 2155
refl 11370
law 11373
subst 11372 10339 10311 10343 11374
+ 11365 1
+ 446 3645
= 11376 11377
= 3403 8007
all 11379
spec 23 127 2565
spec 11380 597 11381
spec 11378 51 11382
subst 11367 11370 11368 11375 11383
subst 11367 11368 11361 11369 11384
s 11360
= 1 11366
+ 11360 0
s 11388
+ 11365 0
s 11390
= 11391 193
add0 11360
law 11393
refl 11389
law 11395
subst 11392 11388 11360 11394 11396
addS 11360 0
law 11398
subst 11367 11389 11386 11397 11399
refl 11364
law 11401
subst 11387 11364 11386 11400 11402
spec 10341 127 10342
subst 11356 6438 11360 11404 11358
subst 11363 11386 11364 11403 11405
subst 11363 11364 11361 11385 11406
subst 11362 6529 11361 11407 11358
+ 10311 127
+ 10313 446
= 11410 1
+ 51 6438
+ 51 2362
= 11413 313
refl 11412
law 11415
subst 11414 6438 11360 11404 11416
+ 10313 1
+ 51 3645
= 11418 11419
spec 3260 597 3261
spec 11420 127 11421
subst 11411 11412 11361 11417 11422
= 10773 7930
refl 10606
law 11425
subst 11424 1022 10311 10362 11426
subst 11355 11409 11361 11423 11427
subst 11355 11361 6529 11408 11428
subst 11355 6529 1222 11359 11429
mp 10607 11354 11430
= 2352 1650
imp 11432 89
all 11433
imp 11434 89
+ 1655 590
= 17 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11435 11441
imp 11442 89
imp 11443 89
imp 1647 11444
imp 11445 89
imp 11446 89
imp 258 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
= 740 1087
imp 11456 89
all 11457
imp 11458 89
+ 1092 112
= 17 11460
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11459 11465
imp 11466 89
imp 11467 89
imp 1083 11468
imp 11469 89
imp 11470 89
imp 258 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
* 1085 112
s 11480
+ 11481 1
= 11482 7520
imp 11483 89
all 11484
imp 11485 89
+ 7525 11480
= 17 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 11486 11492
imp 11493 89
imp 11494 89
imp 7517 11495
imp 11496 89
imp 11497 89
imp 258 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11479 11506
spec 888 765 2565
spec 11507 112 11508
mp 11455 11509 2565
mp 10605 11431 11510
* 1648 112
s 11512
+ 11513 1
= 11514 1811
imp 11515 89
all 11516
imp 11517 89
+ 1816 11512
= 17 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
imp 11526 89
imp 1808 11527
imp 11528 89
imp 11529 89
imp 258 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 4273 11538
spec 888 597 2565
spec 11539 17 11540
mp 1348 11541 2565
mp 10578 11511 11542
mp 1495 11543 2565
subst 10551 10083 10078 11544 10547
subst 10080 10083 10074 10550 11545
* 1187 1
= 10076 11547
= 6438 765
imp 4774 4279
imp 3011 4330
imp 11551 89
imp 11552 89
imp 4780 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 4779 11567
imp 11568 89
imp 11550 11569
imp 11570 89
imp 4816 4364
imp 4321 4441
imp 11573 89
imp 11574 89
imp 4822 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 4821 11589
imp 11590 89
imp 11572 11591
imp 11592 89
= 2362 798
= 1023 1087
imp 11595 89
all 11596
imp 11597 89
+ 1092 597
= 17 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11598 11604
imp 11605 89
imp 11606 89
imp 1083 11607
imp 11608 89
imp 11609 89
imp 258 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
* 335 597
= 11619 127
imp 4763 11620
imp 11455 11621
imp 11618 11622
imp 11594 11623
imp 11593 11624
imp 4859 10946
imp 4543 11019
imp 11627 89
imp 11628 89
imp 4408 11629
imp 11630 89
imp 11631 89
imp 4865 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 4864 11646
imp 11647 89
imp 11626 11648
imp 11649 89
= 6347 1036
= 2849 1050
imp 11652 89
all 11653
imp 11654 89
+ 1055 765
= 17 11656
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 11655 11661
imp 11662 89
imp 11663 89
imp 1045 11664
imp 11665 89
imp 11666 89
imp 258 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
= 1147 446
imp 4112 11676
imp 1112 11677
imp 11675 11678
imp 11651 11679
imp 11650 11680
all 11681
imp 4901 11058
imp 4933 11131
imp 11684 89
imp 11685 89
imp 4519 11686
imp 11687 89
imp 11688 89
imp 4909 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 4907 11703
imp 11704 89
imp 11683 11705
imp 11706 89
= 6453 1179
imp 4199 4213
imp 3590 11709
imp 2895 11710
imp 11708 11711
imp 11707 11712
all 11713
all 11714
= 4578 1084
imp 11716 89
all 11717
imp 11718 89
= 1036 0
imp 11719 11720
+ 1084 1
= 11722 1047
imp 11723 89
all 11724
imp 11725 89
+ 1038 112
= 11727 2860
= 637 4494
imp 11729 89
all 11730
imp 11731 89
+ 4499 127
= 17 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 11732 11738
imp 11739 89
imp 11740 89
imp 4491 11741
imp 11742 89
imp 11743 89
imp 258 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
* 59 1076
= 11753 17
imp 11754 89
imp 1146 11755
imp 11756 89
imp 11757 89
imp 11752 11758
imp 11759 89
imp 11760 89
imp 4624 11761
imp 11762 89
imp 11763 89
imp 11728 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11726 11778
imp 11779 89
imp 11721 11780
imp 11781 89
imp 1146 4323
imp 3675 11783
imp 3011 11784
imp 4780 11785
imp 11782 11786
all 11787
all 11788
all 11789
+ 2868 1
= 11791 1047
imp 11792 89
all 11793
imp 11794 89
imp 11795 1028
+ 1047 1
= 11797 1076
imp 11798 89
all 11799
imp 11800 89
+ 2860 112
= 11802 2976
= 169 11176
imp 11804 89
all 11805
imp 11806 89
imp 11807 297
all 11808
all 11809
* 10954 5
s 11811
= 1046 11812
imp 11813 89
all 11814
imp 11815 89
* 1 11812
+ 11817 446
= 17 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11816 11823
imp 11824 89
imp 11825 89
imp 11810 11826
imp 11827 89
imp 11828 89
imp 258 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
= 637 4599
imp 11838 89
all 11839
imp 11840 89
+ 4604 127
= 17 11842
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 11841 11847
imp 11848 89
imp 11849 89
imp 4596 11850
imp 11851 89
imp 11852 89
imp 258 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11861 1152
imp 11862 89
imp 11863 89
imp 11837 11864
imp 11865 89
imp 11866 89
imp 11803 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11801 11881
imp 11882 89
imp 11796 11883
imp 11884 89
imp 4432 1252
imp 4321 11886
imp 4822 11887
imp 11885 11888
all 11889
all 11890
all 11891
all 11892
+ 2984 1
= 11894 590
imp 11895 89
all 11896
imp 11897 89
imp 11898 1028
= 1030 1038
imp 11900 89
all 11901
imp 11902 89
= 1035 4286
= 169 11280
imp 11905 89
all 11906
imp 11907 89
imp 11908 297
all 11909
all 11910
* 11066 5
s 11912
= 1046 11913
imp 11914 89
all 11915
imp 11916 89
* 1 11913
+ 11918 446
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11917 11924
imp 11925 89
imp 11926 89
imp 11911 11927
imp 11928 89
imp 11929 89
imp 258 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 1155
imp 11939 89
imp 11940 89
imp 11904 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11903 11955
imp 11956 89
imp 11899 11957
imp 11958 89
= 1177 1076
imp 4408 1253
imp 11960 11961
imp 11959 11962
all 11963
all 11964
all 11965
all 11966
all 11967
spec 1262 765 2565
spec 11968 597 11969
spec 11893 590 11970
spec 11790 127 11971
spec 11715 112 11972
spec 11682 17 11973
spec 11625 5 11974
mp 11571 11975 2565
mp 11549 11976 2565
mp 11455 11977 2565
mp 1348 11978 2565
mp 1495 11979 2565
refl 10073
law 11981
subst 11548 10072 112 11980 11982
subst 10077 10078 10074 11546 11983
* 5 10172
* 17 10098
* 5 11986
+ 11985 11987
= 1 10076
* 10313 11985
+ 51 798
* 112 597
* 17 11992
* 11991 11993
= 11994 1
* 51 11985
* 765 11985
+ 11996 11997
* 51 11993
* 798 11993
+ 11999 12000
= 12001 1
+ 11985 11997
+ 11993 12000
+ 11993 1
= 12004 12005
= 12000 1
* 765 10172
* 5 12008
* 798 11992
* 17 12010
= 12011 70
= 12010 1
* 17 10397
* 798 597
* 112 12015
= 12016 335
* 798 1
* 1 798
= 12018 12019
spec 66 765 2565
spec 12020 590 12021
refl 12014
law 12023
subst 12017 10397 10098 12022 12024
* 10220 590
* 112 798
* 12027 1
* 112 12018
= 12028 12029
spec 10137 765 10138
spec 12030 590 12031
* 10227 590
* 798 112
* 12034 597
* 1 597
= 12035 12036
spec 12020 17 12021
refl 12033
law 12039
subst 12037 10227 10220 12038 12040
= 1 12035
* 12034 1
* 798 335
= 12043 12044
* 1036 5
* 12046 1
* 1036 59
= 12047 12048
all 12049
spec 86 765 2565
spec 12050 17 12051
spec 12045 590 12052
subst 12042 12033 12008 12053 12040
subst 12013 12033 12026 12041 12054
subst 12013 12026 12014 12032 12055
subst 12013 12014 11986 12025 12056
refl 12009
law 12058
subst 12012 12008 11986 12057 12059
* 5 765
* 12061 10172
* 17 798
* 12063 1
* 17 12018
= 12064 12065
spec 10179 765 10180
spec 12066 10172 12067
* 8571 10172
* 798 17
* 12070 11992
* 1 11992
= 12071 12072
spec 12020 5 12021
refl 12069
law 12075
subst 12073 8571 12061 12074 12076
= 1 12071
* 12070 1
* 798 70
= 12079 12080
spec 12050 5 12051
spec 12081 10172 12082
subst 12078 12069 11997 12083 12076
subst 12007 12069 12062 12077 12084
subst 12007 12062 12009 12068 12085
subst 12007 12009 11987 12060 12086
refl 12003
law 12088
subst 12006 11997 11987 12087 12089
+ 1 12000
= 12001 12091
spec 56 11985 2565
refl 11998
law 12094
subst 12092 11996 11985 12093 12095
subst 12002 12003 11988 12090 12096
* 11991 1
+ 55 12018
= 12098 12099
spec 3364 765 3365
spec 12100 11985 12101
subst 11995 11998 11988 12097 12102
* 10313 10072
* 11991 10075
= 12105 12098
= 10075 1
* 4678 590
spec 10426 590 10427
= 10075 12036
refl 10072
law 12111
subst 12110 69 4678 5095 12112
subst 12107 12108 11985 12109 12113
refl 12104
law 12115
subst 12106 10072 11985 12114 12116
* 1 10075
= 10076 12118
= 1187 1
+ 1 798
= 4366 12121
spec 15 765 2565
spec 12122 51 12123
+ 798 51
= 1 12125
= 12125 1
+ 798 0
s 12128
= 12129 193
add0 765
law 12131
refl 10349
law 12133
subst 12130 10348 765 12132 12134
addS 765 0
law 12136
subst 12127 10349 1222 12135 12137
refl 10344
law 12139
subst 12126 10344 1222 12138 12140
subst 12120 10344 10313 12124 12141
subst 12119 1222 10313 12142 11982
subst 10077 12104 11990 12117 12143
subst 10077 11990 11988 12103 12144
subst 11989 10073 11988 12145 11982
* 10099 4678
* 597 798
+ 597 12148
* 12149 5101
= 12150 1
* 590 4678
* 10098 4678
+ 12152 12153
* 597 5101
* 12148 5101
+ 12155 12156
= 12157 1
+ 11985 12153
+ 11993 12156
= 12160 12005
= 12156 1
* 5 10220
* 590 12163
* 17 12027
* 597 12165
= 12166 1
* 590 10220
* 5 12168
* 597 12027
* 17 12170
= 12171 70
= 12170 1
* 10172 765
* 11992 1
* 112 10294
= 12175 12176
spec 10137 590 10138
spec 12177 765 12178
* 7881 765
* 597 112
* 12181 798
= 12182 12019
= 10294 12036
spec 66 590 2565
spec 12184 17 12185
refl 12180
law 12187
subst 12183 7881 10172 12186 12188
= 1 12182
* 12181 1
* 597 335
= 12191 12192
* 8571 1
* 765 59
= 12194 12195
all 12196
spec 86 590 2565
spec 12197 17 12198
spec 12193 765 12199
subst 12190 12180 12168 12200 12188
subst 12173 12180 12174 12189 12201
subst 12173 12174 11986 12179 12202
refl 12169
law 12204
subst 12172 12168 11986 12203 12205
* 5 590
* 12207 10220
* 10116 1
* 17 10294
= 12209 12210
spec 10179 590 10180
spec 12211 10220 12212
* 8517 10220
* 10207 12027
* 1 12027
= 12215 12216
spec 12184 5 12185
refl 12214
law 12219
subst 12217 8517 12207 12218 12220
= 1 12215
* 10207 1
* 597 70
= 12223 12224
spec 12197 5 12198
spec 12225 10220 12226
subst 12222 12214 12164 12227 12220
subst 12167 12214 12208 12221 12228
subst 12167 12208 12169 12213 12229
subst 12167 12169 11987 12206 12230
* 765 4678
* 590 12232
* 798 5101
* 597 12234
= 12235 10294
= 12234 1
* 5 10227
* 17 12034
= 12239 70
refl 12238
law 12241
subst 12240 10227 10220 12038 12242
* 12061 17
spec 12066 17 12067
* 8571 17
* 12070 112
= 12247 5092
refl 12246
law 12249
subst 12248 8571 12061 12074 12250
= 1 12247
spec 12081 17 12082
subst 12252 12246 12232 12253 12250
subst 12237 12246 12244 12251 12254
subst 12237 12244 12238 12245 12255
subst 12237 12238 12163 12243 12256
refl 12233
law 12258
subst 12236 12232 12163 12257 12259
* 12148 1
* 597 12018
= 12261 12262
spec 12197 765 12198
spec 12263 4678 12264
subst 12162 12233 12164 12260 12265
subst 12162 12164 11987 12231 12266
refl 12159
law 12268
subst 12161 12153 11987 12267 12269
+ 1 12156
= 12157 12271
= 12155 1
* 5 7881
* 17 12181
= 12275 70
refl 12274
law 12277
subst 12276 7881 10172 12186 12278
* 12207 17
spec 12211 17 12212
* 8517 17
* 10207 112
= 12283 5092
refl 12282
law 12285
subst 12284 8517 12207 12218 12286
= 1 12283
spec 12225 17 12226
subst 12288 12282 12152 12289 12286
subst 12273 12282 12280 12287 12290
subst 12273 12280 12274 12281 12291
subst 12273 12274 11985 12279 12292
refl 12154
law 12294
subst 12272 12152 11985 12293 12295
subst 12158 12159 11988 12270 12296
* 12149 1
+ 10294 12261
= 12298 12299
* 3461 1
+ 10211 59
= 12301 12302
all 12303
spec 80 590 2565
spec 12304 10098 12305
spec 12300 4678 12306
subst 12151 12154 11988 12297 12307
* 10099 69
* 12149 430
= 12310 12298
refl 12309
law 12312
subst 12311 69 4678 5095 12313
= 10070 10308
= 10051 1
* 10313 590
* 11991 597
= 12318 1
* 51 590
+ 12320 10397
* 51 597
+ 12322 12015
= 12323 1
+ 590 10397
+ 597 12015
= 12326 3492
refl 12325
law 12328
subst 12327 10397 10098 12022 12329
+ 1 12015
= 12323 12331
spec 56 590 2565
refl 12321
law 12334
subst 12332 12320 590 12333 12335
subst 12324 12325 10099 12330 12336
spec 12100 590 12101
subst 12319 12321 10099 12337 12338
= 10051 12036
refl 10045
law 12341
subst 12340 1222 10313 12142 12342
subst 12316 12317 10099 12339 12343
* 10045 69
refl 12345
law 12346
subst 12315 10045 10099 12344 12347
subst 10071 12309 12147 12314 12348
subst 10071 12147 11988 12308 12349
subst 10071 11988 10073 12146 12350
subst 10071 10073 10074 11984 12351
subst 10069 69 193 2565 12352
mp 10050 10066 12353
mp 10047 2565 12354
intro 12355
gen 12356
mp 10013 10044 12357
intro 12358
dne 12359
mp 10010 2565 12360
intro 12361
gen 12362
mp 10007 10008 12363
intro 12364
dne 12365
mp 10005 2565 12366
intro 12367
gen 12368
mp 10001 10002 12369
intro 12370
dne 12371
mp 10003 2565 12372
intro 12373
gen 12374
mp 10001 10002 12375
intro 12376
dne 12377
mp 9999 2565 12378
intro 12379
gen 12380
mp 1310 9998 12381
intro 12382
dne 12383
mp 2090 2565 12384
intro 12385
= 646 2164
imp 6214 191
imp 1633 12388
spec 3837 17 3838
spec 12389 5 12390
mp 1305 12391 2565
mp 1402 12392 2565
subst 2207 5 0 12393 9003
* 636 0
= 12395 3376
imp 1799 191
imp 1836 1772
imp 12398 89
imp 12399 89
imp 1801 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 642 12414
imp 12415 89
imp 12397 12416
imp 12417 89
imp 12418 191
imp 1799 12419
= 9458 17
imp 12421 89
all 12422
imp 12423 89
imp 12424 191
= 25 848
imp 12426 89
all 12427
imp 12428 89
= 1177 1187
imp 9492 1275
imp 12431 89
imp 12432 89
imp 12430 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12429 12447
imp 12448 89
imp 12425 12449
imp 12450 89
imp 12451 191
imp 12424 12452
all 12453
spec 1300 380 2565
spec 12454 168 12455
spec 12420 1 12456
= 1795 6
imp 12458 89
all 12459
imp 12460 89
imp 2570 12461
spec 175 380 2565
spec 12462 17 12463
mp 1305 12464 2565
mp 1977 12457 12465
mp 2087 12466 2565
subst 9010 1 0 12467 9012
= 12395 1
* 0 168
= 1 9973
= 9973 1
* 0 3231
spec 49 3231 2565
= 9973 48
refl 12470
law 12476
subst 12475 168 3231 3293 12477
subst 12472 12473 0 12474 12478
subst 12471 12470 0 12479 12477
* 3233 0
mul0 3233
law 12482
* 1 0
= 12395 12484
* 380 0
refl 12486
law 12487
subst 12485 380 3233 9274 12488
subst 12469 12481 0 12483 12489
subst 12469 0 12470 12480 12490
subst 12396 0 1 12468 12491
subst 12387 0 5 12394 12492
mp 2090 2565 12493
intro 12494
mp 9996 12386 12495
intro 12496
dne 12497
intro 12498
intro 12499
gen 12500
gen 12501
gen 12502
gen 12503
mp 2096 9995 12504
intro 12505
+ 9212 1
= 12507 148
imp 12508 89
all 12509
imp 12510 89
= 2054 9212
imp 12512 89
all 12513
imp 12514 89
* 446 112
s 12516
+ 12517 1
= 12518 9401
imp 12519 89
all 12520
imp 12521 89
+ 9401 1
= 12523 5
imp 12524 89
all 12525
imp 12526 89
= 12518 5
imp 12528 89
all 12529
imp 12530 89
imp 12527 12531
imp 12522 12532
* 590 127
s 12534
+ 12535 1
= 12536 17
imp 12537 89
all 12538
imp 12539 89
= 12536 5
imp 12541 89
all 12542
imp 12543 89
imp 108 12544
imp 12540 12545
all 12546
s 148
spec 125 12548 2565
spec 12547 2088 12549
spec 12533 70 12550
+ 146 51
+ 12552 1
= 12553 9212
imp 12554 89
all 12555
imp 12556 89
= 2054 12552
imp 12558 89
all 12559
imp 12560 89
+ 12516 51
= 12518 12562
imp 12563 89
all 12564
imp 12565 89
+ 12562 1
= 12567 5
imp 12568 89
all 12569
imp 12570 89
imp 12571 12531
imp 12566 12572
+ 148 51
spec 12547 12574 12549
spec 12573 2088 12575
= 12548 12574
= 2053 1
imp 12578 12531
spec 110 12548 2565
spec 12579 12574 12580
+ 51 4986
= 1 12552
= 12552 1
+ 4986 51
= 9836 9862
spec 15 4986 2565
spec 12586 51 12587
+ 1 51
= 12552 12589
spec 9315 5 9316
refl 12574
law 12592
subst 12590 148 4986 12591 12593
subst 12584 12585 12582 12588 12594
subst 12583 12574 12582 12595 12593
s 4986
+ 9833 51
= 1 12598
= 12598 1
+ 4986 0
s 12601
+ 9833 0
s 12603
= 12604 193
add0 4986
law 12606
refl 12602
law 12608
subst 12605 12601 4986 12607 12609
addS 4986 0
law 12611
subst 12600 12602 12597 12610 12612
refl 12585
law 12614
subst 12599 12585 12597 12613 12615
= 2053 193
refl 12548
law 12618
subst 12617 148 4986 12591 12619
subst 12578 12597 12585 12616 12620
subst 12578 12585 12582 12588 12621
subst 12578 12582 12574 12596 12622
mp 12577 12581 12623
mp 12561 12576 12624
+ 146 17
+ 12626 1
= 12627 9212
imp 12628 89
all 12629
imp 12630 89
= 12553 12626
imp 12632 89
all 12633
imp 12634 89
+ 12516 112
= 12567 12636
imp 12637 89
all 12638
imp 12639 89
+ 12636 1
= 12641 5
imp 12642 89
all 12643
imp 12644 89
imp 12645 12571
imp 12640 12646
+ 12534 51
+ 12648 1
= 12649 17
imp 12650 89
all 12651
imp 12652 89
= 12649 5
imp 12654 89
all 12655
imp 12656 89
imp 108 12657
imp 12653 12658
all 12659
+ 148 5
spec 125 12574 2565
spec 12660 12661 12662
spec 12647 2088 12663
= 147 146
imp 12665 89
all 12666
imp 12667 89
+ 12516 1
= 12669 12516
imp 12670 89
all 12671
imp 12672 89
+ 12516 5
= 12567 12674
imp 12675 89
all 12676
imp 12677 89
imp 326 12678
imp 12673 12679
+ 12534 1
= 12681 12534
imp 12682 89
all 12683
imp 12684 89
+ 12534 17
+ 12686 1
+ 12534 5
= 12687 12688
imp 12689 89
all 12690
imp 12691 89
imp 108 12692
imp 12685 12693
all 12694
+ 10395 1
= 12696 112
imp 12697 89
all 12698
imp 12699 89
+ 10395 17
+ 12701 1
= 12702 135
imp 12703 89
all 12704
imp 12705 89
imp 108 12706
imp 12700 12707
all 12708
all 12709
spec 144 148 2565
spec 12710 148 12711
spec 12695 51 12712
spec 12680 5 12713
spec 92 148 2565
mp 12668 12714 12715
mp 322 12716 2565
mp 12635 12664 12717
= 12661 2088
= 12626 1
imp 12720 12645
spec 110 12661 2565
spec 12721 2088 12722
= 1 9212
= 9212 1
* 3233 5
* 7970 17
= 12727 1
+ 244 148
+ 3319 146
= 12730 1
+ 5 148
+ 17 146
= 12733 25
refl 12732
law 12735
subst 12734 148 4986 12591 12736
+ 1 146
= 12730 12738
spec 56 5 2565
refl 12729
law 12741
subst 12739 244 5 12740 12742
subst 12731 12732 9831 12737 12743
* 7970 1
+ 55 5233
= 12745 12746
spec 3364 112 3365
spec 12747 5 12748
subst 12728 12729 9831 12744 12749
= 9212 4999
refl 2088
law 12752
subst 12751 380 3233 9274 12753
subst 12725 12726 9831 12750 12754
subst 12724 2088 9831 12755 12753
+ 4986 5
spec 12586 5 12587
= 12626 42
refl 12661
law 12760
subst 12759 148 4986 12591 12761
subst 12720 12757 9831 12758 12762
subst 12720 9831 2088 12756 12763
mp 12719 12723 12764
mp 12631 12718 12765
mp 12557 12625 12766
mp 12515 12551 12767
= 12523 2240
imp 12769 89
all 12770
imp 12771 89
imp 121 12772
imp 1633 12773
* 848 17
+ 12775 1
= 12776 7417
imp 12777 89
all 12778
imp 12779 89
imp 108 12780
imp 5377 12781
all 12782
+ 10081 1
= 12784 148
imp 12785 89
all 12786
imp 12787 89
imp 108 12788
imp 2746 12789
all 12790
all 12791
spec 157 380 2565
spec 12792 17 12793
spec 12783 5 12794
spec 12774 1 12795
mp 1305 12796 2565
mp 108 12797 2565
mp 12511 12768 12798
intro 12799
intro 12800
intro 12801
gen 12802
gen 12803
gen 12804
gen 12805
mp 2065 12506 12806
intro 12807
imp 369 361
spec 206 5 2565
spec 12809 1 12810
mp 200 12811 2565
imp 1311 454
imp 132 191
imp 12814 89
imp 12813 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
spec 12818 1 2565
intro 2565
mp 2043 2565 12822
mp 117 2565 2565
intro 12824
dne 12825
intro 12826
mp 2044 12823 12827
intro 12828
mp 2047 12821 12829
intro 12830
mp 12820 2565 12831
intro 12832
gen 12833
mp 203 12812 12834
intro 12835
dne 12836
mp 2050 2565 12837
intro 12838
+ 1 0
= 12840 5
imp 204 12841
imp 108 1434
imp 12843 89
imp 12842 12844
imp 12845 89
spec 2048 0 2565
= 5250 1
spec 214 1 2565
spec 213 5 12849
mp 204 12850 2565
mp 108 12851 2565
add0 1
law 12853
subst 12848 1 5 12852 12854
intro 12855
mp 12842 2565 12856
intro 8416
mp 12843 12857 12858
intro 12859
mp 12846 12847 12860
intro 12861
mp 2050 2565 12862
intro 12863
mp 200 12839 12864
intro 12865
dne 12866
gen 12867
gen 12868
mp 2052 12808 12869
intro 12870
s 380
+ 12872 1
= 12873 17
imp 12874 89
all 12875
imp 12876 89
imp 12877 191
= 25 380
imp 12879 89
all 12880
imp 12881 89
= 1177 848
= 1046 1923
imp 12884 89
all 12885
imp 12886 89
+ 1928 446
= 17 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12887 12893
imp 12894 89
imp 12895 89
imp 1920 12896
imp 12897 89
imp 12898 89
imp 258 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 1275
imp 12908 89
imp 12909 89
imp 12883 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12882 12924
imp 12925 89
imp 12878 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
all 12931
imp 2041 12932
all 12933
imp 322 191
= 25 0
imp 12936 89
all 12937
imp 12938 89
= 1177 0
= 1046 245
imp 12941 89
all 12942
imp 12943 89
+ 250 446
= 17 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12944 12950
imp 12951 89
imp 12952 89
imp 300 12953
imp 12954 89
imp 12955 89
imp 258 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 1275
imp 12965 89
imp 12966 89
imp 12940 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12939 12981
imp 12982 89
imp 12935 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
all 12988
ind 2041
imp 326 1434
imp 216 89
all 12992
imp 12993 89
= 1436 0
imp 12964 1504
imp 12996 89
imp 12997 89
imp 12995 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 12994 13012
imp 13013 89
imp 12991 13014
imp 13015 89
spec 12986 0 2565
imp 326 13016
spec 1527 0 2565
spec 13018 1 13019
mp 326 13020 8953
mp 13016 13017 13021
intro 13022
mp 12988 2565 13023
intro 13024
imp 326 1545
imp 12964 1880
imp 13027 89
imp 13028 89
imp 12995 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 12994 13043
imp 13044 89
imp 13026 13045
imp 13046 89
spec 12986 51 2565
spec 1626 0 2565
subst 13047 0 1 9013 13049
mp 13047 13048 13050
intro 13051
mp 12988 2565 13052
intro 13053
mp 192 13025 13054
intro 13055
dne 13056
gen 13057
mp 12989 12990 13058
spec 198 1 2565
mp 192 13060 2565
= 1973 112
imp 13062 89
all 13063
imp 13064 89
imp 13065 191
= 113 636
imp 13067 89
all 13068
imp 13069 89
= 1312 1022
imp 2007 1406
imp 13072 89
imp 13073 89
imp 13071 13074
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
imp 13070 13088
imp 13089 89
imp 13066 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 2553 89
all 13096
= 1046 17
imp 13098 89
all 13099
imp 13100 89
imp 13101 191
= 25 446
imp 13103 89
all 13104
imp 13105 89
= 1177 765
imp 1675 1275
imp 13108 89
imp 13109 89
imp 13107 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13106 13124
imp 13125 89
imp 13102 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
spec 13131 1 2565
= 1795 127
imp 13133 89
all 13134
imp 13135 89
imp 13136 191
= 128 638
imp 13138 89
all 13139
imp 13140 89
= 1639 1222
imp 1836 2699
imp 13143 89
imp 13144 89
imp 13142 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13141 13159
imp 13160 89
imp 13137 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
= 1046 380
imp 13167 89
all 13168
imp 13169 89
imp 13170 191
= 1912 765
imp 1675 1951
imp 13173 89
imp 13174 89
imp 13172 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 2229 13189
imp 13190 89
imp 13171 13191
imp 13192 89
imp 13193 89
all 13194
imp 3636 89
all 13196
imp 13197 89
spec 13198 6 2565
= 9458 446
imp 13200 89
all 13201
imp 13202 89
imp 13203 191
= 2155 848
imp 13205 89
all 13206
imp 13207 89
= 2783 1187
imp 9492 2811
imp 13210 89
imp 13211 89
imp 13209 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13208 13226
imp 13227 89
imp 13204 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13136 216
imp 1699 1843
imp 13235 89
imp 13236 89
imp 1836 13237
imp 13238 89
imp 13239 89
imp 13142 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13141 13254
imp 13255 89
imp 13234 13256
imp 13257 89
spec 13231 8 2565
= 9458 5
imp 13260 89
all 13261
imp 13262 89
imp 13263 9403
= 8 848
imp 13265 89
all 13266
imp 13267 89
= 1436 1187
imp 1495 9410
imp 13270 89
imp 13271 89
imp 9492 13272
imp 13273 89
imp 13274 89
imp 13269 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13268 13289
imp 13290 89
imp 13264 13291
imp 13292 89
refl 112
law 13294
subst 8246 112 168 2565 13295
= 2352 636
imp 13297 89
all 13298
imp 13299 89
imp 13300 191
= 637 590
imp 13302 89
all 13303
imp 13304 89
= 1733 798
imp 2388 1772
imp 13307 89
imp 13308 89
imp 13306 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13305 13323
imp 13324 89
imp 13301 13325
imp 13326 89
= 9458 636
imp 13328 89
all 13329
imp 13330 89
imp 13331 12936
= 637 848
imp 13333 89
all 13334
imp 13335 89
= 1733 1187
* 59 5334
= 13338 17
imp 13339 89
imp 1146 13340
imp 13341 89
imp 13342 89
imp 1769 13343
imp 13344 89
imp 13345 89
imp 9492 13346
imp 13347 89
imp 13348 89
imp 13337 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13336 13363
imp 13364 89
imp 13332 13365
imp 13366 89
imp 13327 13367
imp 4033 13368
imp 2777 1306
imp 2808 1378
imp 13371 89
imp 13372 89
imp 1075 13373
imp 13374 89
imp 13375 89
imp 2784 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 2782 13390
imp 13391 89
imp 13370 13392
imp 13393 89
= 1023 638
imp 13395 89
all 13396
imp 13397 89
imp 13398 191
= 1046 597
imp 13400 89
all 13401
imp 13402 89
= 7454 1036
imp 1075 9495
imp 13405 89
imp 13406 89
imp 13404 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13403 13421
imp 13422 89
imp 13399 13423
imp 13424 89
= 9522 638
imp 13426 89
all 13427
imp 13428 89
imp 13429 216
= 1046 1022
imp 13431 89
all 13432
imp 13433 89
= 7454 1321
imp 7479 1843
imp 13436 89
imp 13437 89
imp 9556 13438
imp 13439 89
imp 13440 89
imp 13435 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13434 13455
imp 13456 89
imp 13430 13457
imp 13458 89
imp 13425 13459
imp 13394 13460
all 13461
spec 9811 17 9812
spec 13462 5 13463
spec 13369 1 13464
mp 2605 13465 2565
mp 13193 13466 2565
subst 13293 168 112 13296 13467
mp 13258 13259 13468
intro 13469
mp 13233 2565 13470
intro 13471
gen 13472
mp 13195 13199 13473
intro 13474
dne 13475
mp 13166 2565 13476
intro 13477
gen 13478
mp 13097 13132 13479
intro 13480
dne 13481
mp 13095 2565 13482
intro 13483
gen 13484
mp 196 13061 13485
intro 13486
dne 13487
mp 12931 2565 13488
intro 13489
+ 281 1
= 13491 5
imp 13492 89
all 13493
imp 13494 89
imp 13495 1545
= 8 168
imp 13497 89
all 13498
imp 13499 89
= 1436 638
= 169 1321
imp 13502 89
all 13503
imp 13504 89
imp 13505 297
all 13506
all 13507
* 9586 5
s 13509
= 1046 13510
imp 13511 89
all 13512
imp 13513 89
* 1 13510
+ 13515 446
= 17 13516
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 13514 13521
imp 13522 89
imp 13523 89
imp 13508 13524
imp 13525 89
imp 13526 89
imp 258 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 1880
imp 13536 89
imp 13537 89
imp 13501 13538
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
imp 13500 13552
imp 13553 89
imp 13496 13554
imp 13555 89
spec 12929 51 2565
= 12873 5
imp 13558 89
all 13559
imp 13560 89
imp 13561 1545
= 8 380
imp 13563 89
all 13564
imp 13565 89
= 1436 848
imp 12907 1880
imp 13568 89
imp 13569 89
imp 13567 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13566 13584
imp 13585 89
imp 13562 13586
imp 13587 89
spec 1626 6 2565
subst 13588 0 1 9013 13589
mp 13556 13557 13590
intro 13591
mp 12931 2565 13592
intro 13593
mp 192 13490 13594
intro 13595
dne 13596
gen 13597
intro 13598
gen 13599
mp 12934 13059 13600
mp 2042 12871 13601
intro 13602
= 112 17
imp 13604 89
= 17 112
imp 13606 89
imp 8524 3085
imp 710 13608
spec 210 17 2565
spec 13609 112 13610
mp 1311 13611 9998
subst 2188 17 112 2565 3844
mp 13604 2565 13613
intro 13614
mp 13607 13612 13615
+ 636 5
= 13617 446
imp 13618 9708
= 3459 590
imp 13620 9757
all 13621
= 3473 597
imp 4708 1306
imp 2895 3866
imp 13625 89
imp 13626 89
imp 4714 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 4713 13641
imp 13642 89
imp 13624 13643
imp 13644 89
imp 7582 191
imp 7620 1272
imp 13647 89
imp 13648 89
imp 2895 13649
imp 13650 89
imp 13651 89
imp 7585 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 3643 13666
imp 13667 89
imp 13646 13668
imp 13669 89
= 9587 1022
imp 13671 89
all 13672
imp 13673 89
imp 13674 216
= 1023 1222
imp 13676 89
all 13677
imp 13678 89
= 7584 1648
imp 7620 1843
imp 13681 89
imp 13682 89
imp 9621 13683
imp 13684 89
imp 13685 89
imp 13680 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 13679 13700
imp 13701 89
imp 13675 13702
imp 13703 89
imp 13670 13704
imp 13645 13705
imp 13623 13706
all 13707
all 13708
= 1628 765
= 2965 636
imp 13711 89
all 13712
imp 13713 89
imp 13714 191
= 637 798
imp 13716 89
all 13717
imp 13718 89
= 1733 1084
imp 3011 1772
imp 13721 89
imp 13722 89
imp 13720 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13719 13737
imp 13738 89
imp 13715 13739
imp 13740 89
= 10608 636
imp 13742 89
all 13743
imp 13744 89
imp 13745 216
= 637 1187
imp 13747 89
all 13748
imp 13749 89
= 1733 1085
imp 10653 1846
imp 13752 89
imp 13753 89
imp 13751 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13750 13768
imp 13769 89
imp 13746 13770
imp 13771 89
imp 13741 13772
imp 3032 13773
imp 13710 13774
all 13775
all 13776
all 13777
spec 1874 127 2565
spec 13778 112 13779
spec 13709 1 13780
spec 13622 17 13781
spec 13619 5 13782
mp 1908 13783 2565
mp 2128 13784 2565
mp 2153 13785 2565
mp 9434 2565 13786
intro 13787
gen 13788
mp 1910 13616 13789
intro 13790
dne 13791
mp 2031 2565 13792
intro 13793
= 1 18
= 13 51
= 740 112
imp 13797 89
all 13798
imp 13799 89
imp 13800 1545
= 1312 590
imp 1372 1602
imp 13803 89
imp 13804 89
imp 1214 13805
imp 13806 89
imp 13807 89
imp 13802 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 7858 13822
imp 13823 89
imp 13801 13824
imp 13825 89
imp 13800 1306
imp 1214 1381
imp 13828 89
imp 13829 89
imp 13802 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 7858 13844
imp 13845 89
imp 13827 13846
imp 13847 89
= 637 127
imp 13849 89
all 13850
imp 13851 89
imp 13852 2097
= 1639 597
imp 1348 2107
imp 13855 89
imp 13856 89
imp 13854 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 7862 13871
imp 13872 89
imp 13853 13873
imp 13874 89
imp 13852 191
imp 1348 2699
imp 13877 89
imp 13878 89
imp 13854 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 7862 13893
imp 13894 89
imp 13876 13895
imp 13896 89
imp 13897 2247
imp 13875 13898
imp 3093 1306
= 2783 765
imp 1675 13373
imp 13902 89
imp 13903 89
imp 13901 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 7872 13918
imp 13919 89
imp 13900 13920
imp 13921 89
imp 3093 191
imp 1675 2811
imp 13924 89
imp 13925 89
imp 13901 13926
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
imp 7872 13940
imp 13941 89
imp 13923 13942
imp 13943 89
imp 13944 104
imp 13922 13945
all 13946
imp 3472 1306
= 113 590
imp 13949 89
all 13950
imp 13951 89
= 1312 798
imp 2388 1381
imp 13954 89
imp 13955 89
imp 13953 13956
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
imp 13967 89
all 13968
imp 13969 89
imp 13952 13970
imp 13971 89
imp 13948 13972
imp 13973 89
imp 3472 191
imp 2388 1406
imp 13976 89
imp 13977 89
imp 13953 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13952 13992
imp 13993 89
imp 13975 13994
imp 13995 89
imp 13996 104
imp 13974 13997
all 13998
all 13999
spec 1432 17 2565
spec 14000 17 14001
spec 13947 5 14002
spec 13899 51 14003
imp 2263 2097
= 1639 127
imp 1572 2107
imp 14007 89
imp 14008 89
imp 14006 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 710 14023
imp 14024 89
imp 14005 14025
imp 14026 89
subst 14027 112 17 2565 2565
mp 13848 14004 14028
spec 1901 17 2565
mp 13826 14029 14030
subst 2207 5 51 14031 9003
= 313 51
imp 1793 191
imp 1727 14034
spec 3837 168 3838
spec 14035 1 14036
subst 8246 112 17 2565 13295
spec 92 168 2565
subst 9110 17 112 14038 14039
mp 1906 14037 14040
mp 1972 14041 2565
subst 9010 1 0 14042 9012
subst 14033 0 1 14043 3384
subst 13796 51 5 14032 14044
refl 8
law 14046
subst 13795 8 51 14045 14047
imp 9110 1545
= 1733 127
imp 1769 1602
imp 14051 89
imp 14052 89
imp 1572 14053
imp 14054 89
imp 14055 89
imp 14050 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 3085 14070
imp 14071 89
imp 14049 14072
imp 14073 89
= 380 193
refl 168
law 14076
subst 14075 17 112 14038 14077
spec 1901 168 2565
subst 14074 168 380 14078 14079
subst 12418 51 8 14048 14080
mp 2031 2565 14081
intro 14082
mp 13605 13794 14083
intro 14084
dne 14085
mp 2031 2565 14086
intro 14087
= 13 0
= 2 0
= 113 380
imp 14091 89
all 14092
imp 14093 89
imp 710 2570
imp 1633 14095
spec 5075 17 5078
spec 14096 168 14097
mp 1305 14098 2565
spec 102 17 2565
mp 14094 14099 14100
mp 1906 14037 14101
mp 1972 14102 2565
subst 9010 1 0 14103 9012
add0 0
law 14105
subst 14090 0 1 14104 14106
subst 14089 0 5 12394 14107
subst 13795 8 0 14108 14047
= 1795 5
imp 14110 89
all 14111
imp 14112 89
imp 14113 1434
= 8 638
imp 14115 89
all 14116
imp 14117 89
= 1436 1222
imp 1836 1504
imp 14120 89
imp 14121 89
imp 14119 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14118 14136
imp 14137 89
imp 14114 14138
imp 14139 89
imp 14113 14140
spec 1527 380 2565
spec 14141 168 14142
mp 1977 14143 12465
subst 12418 0 8 14109 14144
mp 2031 2565 14145
intro 14146
mp 9996 14088 14147
intro 14148
dne 14149
intro 14150
intro 14151
gen 14152
gen 14153
gen 14154
gen 14155
mp 2037 13603 14156
intro 14157
spec 892 1 2565
= 169 17
imp 14160 89
all 14161
imp 14162 89
imp 14163 1545
= 25 17
imp 14165 89
all 14166
imp 14167 89
= 1177 446
imp 1249 1602
imp 14170 89
imp 14171 89
imp 1461 14172
imp 14173 89
imp 14174 89
imp 14169 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14168 14189
imp 14190 89
imp 14164 14191
imp 14192 89
* 52 51
= 14194 1
= 5250 5
= 3277 17
= 1597 5
imp 14198 13826
imp 917 14199
imp 1016 14200
imp 1016 14201
imp 14197 14202
= 3279 112
= 1046 1121
imp 14205 89
all 14206
imp 14207 89
+ 1126 446
= 17 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14208 14214
imp 14215 89
imp 14216 89
imp 1119 14217
imp 14218 89
imp 14219 89
imp 258 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
= 637 1121
imp 14229 89
all 14230
imp 14231 89
+ 1126 127
= 17 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
imp 14240 89
imp 1119 14241
imp 14242 89
imp 14243 89
imp 258 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 13852 1545
imp 1699 1602
imp 14254 89
imp 14255 89
imp 1348 14256
imp 14257 89
imp 14258 89
imp 13854 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 7862 14273
imp 14274 89
imp 14253 14275
imp 14276 89
imp 1598 14277
imp 917 14278
imp 14252 14279
imp 14228 14280
imp 14204 14281
all 14282
= 6107 127
imp 3093 1545
imp 2808 1602
imp 14286 89
imp 14287 89
imp 1675 14288
imp 14289 89
imp 14290 89
imp 13901 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 7872 14305
imp 14306 89
imp 14285 14307
imp 14308 89
imp 1598 14309
imp 917 14310
imp 1495 14311
imp 1572 14312
imp 14284 14313
all 14314
all 14315
= 2352 590
imp 14317 89
all 14318
imp 14319 89
imp 14320 1545
= 1030 590
imp 14322 89
all 14323
imp 14324 89
= 1035 798
imp 1112 1602
imp 14327 89
imp 14328 89
imp 2388 14329
imp 14330 89
imp 14331 89
imp 14326 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14325 14346
imp 14347 89
imp 14321 14348
imp 14349 89
imp 1598 14350
imp 1146 14351
imp 1249 14352
imp 1461 14353
imp 14169 14354
all 14355
all 14356
all 14357
= 1023 597
imp 14359 89
all 14360
imp 14361 89
imp 14362 1028
= 3492 597
imp 14364 89
all 14365
imp 14366 89
= 3565 1036
imp 1075 4717
imp 14369 89
imp 14370 89
imp 14368 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14367 14385
imp 14386 89
imp 14363 14387
imp 14388 89
imp 1251 14389
imp 1146 14390
imp 1372 14391
imp 1214 14392
imp 13802 14393
all 14394
all 14395
all 14396
all 14397
imp 1251 4144
imp 1146 14399
imp 1249 14400
imp 1348 14401
imp 2532 14402
all 14403
all 14404
all 14405
all 14406
all 14407
spec 1539 5 2565
spec 14408 5 14409
spec 14398 51 14410
spec 14358 0 14411
spec 14316 1 14412
spec 14283 1 14413
spec 14203 51 14414
mp 14196 14415 5254
mp 847 14416 2565
mp 847 14417 2565
mp 312 14418 2565
* 9859 51
= 14420 1
spec 53 1 2565
= 14420 52
refl 14194
law 14424
subst 14423 52 1 14422 14425
subst 14421 52 1 14422 14426
mp 14195 14419 14427
mp 14193 2565 14428
intro 14429
gen 14430
mp 891 14159 14431
intro 14432
dne 14433
gen 14434
mp 1902 14158 14435
intro 14436
imp 9462 9403
imp 7479 9410
imp 14439 89
imp 14440 89
imp 9492 14441
imp 14442 89
imp 14443 89
imp 9468 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 9467 14458
imp 14459 89
imp 14438 14460
imp 14461 89
= 5182 0
imp 9526 14463
* 59 4805
= 14465 17
imp 14466 89
imp 1146 14467
imp 14468 89
imp 14469 89
imp 7545 14470
imp 14471 89
imp 14472 89
imp 9556 14473
imp 14474 89
imp 14475 89
imp 9532 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 9531 14490
imp 14491 89
imp 14464 14492
imp 14493 89
imp 13674 12995
* 59 4847
= 14496 17
imp 14497 89
imp 1146 14498
imp 14499 89
imp 14500 89
imp 7620 14501
imp 14502 89
imp 14503 89
imp 9621 14504
imp 14505 89
imp 14506 89
imp 13680 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 13679 14521
imp 14522 89
imp 14495 14523
imp 14524 89
* 638 1
* 1120 14526
* 14527 1436
= 14528 10081
s 10078
+ 14530 1
= 14531 13510
imp 14532 89
all 14533
imp 14534 89
+ 13515 10078
= 17 14536
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
imp 14535 14541
imp 14542 89
imp 14543 89
imp 13508 14544
imp 14545 89
imp 14546 89
imp 258 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
s 10079
+ 14556 1
= 14557 1923
imp 14558 89
all 14559
imp 14560 89
+ 1928 10079
= 17 14562
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 14561 14567
imp 14568 89
imp 14569 89
imp 1920 14570
imp 14571 89
imp 14572 89
imp 258 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
+ 848 638
= 14582 1022
+ 1022 848
= 14584 1222
= 740 1923
imp 14586 89
all 14587
imp 14588 89
+ 1928 112
= 17 14590
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
imp 14589 14595
imp 14596 89
imp 14597 89
imp 1920 14598
imp 14599 89
imp 14600 89
imp 258 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
* 10081 1
* 14610 1837
= 14611 10078
= 1837 0
imp 10612 14613
+ 798 765
* 59 14615
= 14616 17
imp 14617 89
imp 1146 14618
imp 14619 89
imp 14620 89
imp 7726 14621
imp 14622 89
imp 14623 89
imp 10653 14624
imp 14625 89
imp 14626 89
imp 10618 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 10617 14641
imp 14642 89
imp 14614 14643
imp 14644 89
imp 14612 14645
imp 14609 14646
imp 10578 14647
imp 10605 14648
imp 14585 14649
+ 1222 1022
= 14651 1187
= 740 1744
imp 14653 89
all 14654
imp 14655 89
+ 1749 112
= 17 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14656 14662
imp 14663 89
imp 14664 89
imp 1741 14665
imp 14666 89
imp 14667 89
imp 258 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
= 9405 10079
= 4664 0
imp 10682 14678
+ 1036 798
* 59 14680
= 14681 17
imp 14682 89
imp 1146 14683
imp 14684 89
imp 14685 89
imp 10748 14686
imp 14687 89
imp 14688 89
imp 10724 14689
imp 14690 89
imp 14691 89
imp 10689 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 10687 14706
imp 14707 89
imp 14679 14708
imp 14709 89
imp 14677 14710
imp 14676 14711
imp 7479 14712
imp 10801 14713
imp 14652 14714
all 14715
+ 1187 1222
= 14717 1321
= 740 1811
imp 14719 89
all 14720
imp 14721 89
+ 1816 112
= 17 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14730 89
imp 1808 14731
imp 14732 89
imp 14733 89
imp 258 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
= 4805 0
imp 10814 14743
+ 1179 1036
* 59 14745
= 14746 17
imp 14747 89
imp 1146 14748
imp 14749 89
imp 14750 89
imp 10880 14751
imp 14752 89
imp 14753 89
imp 10856 14754
imp 14755 89
imp 14756 89
imp 10821 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 10819 14771
imp 14772 89
imp 14744 14773
imp 14774 89
imp 14466 14775
imp 14742 14776
imp 7545 14777
imp 9556 14778
imp 14718 14779
all 14780
all 14781
= 4847 0
imp 10945 14783
+ 1084 1179
* 59 14785
= 14786 17
imp 14787 89
imp 1146 14788
imp 14789 89
imp 14790 89
imp 11013 14791
imp 14792 89
imp 14793 89
imp 10989 14794
imp 14795 89
imp 14796 89
imp 10953 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 10951 14811
imp 14812 89
imp 14784 14813
imp 14814 89
imp 14497 14815
imp 1146 14816
imp 7620 14817
imp 9621 14818
imp 13680 14819
all 14820
all 14821
all 14822
imp 11057 1028
imp 11125 1152
imp 14825 89
imp 14826 89
imp 11101 14827
imp 14828 89
imp 14829 89
imp 11065 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 11063 14844
imp 14845 89
imp 14824 14846
imp 14847 89
imp 1251 14848
imp 1146 14849
imp 7726 14850
imp 10653 14851
imp 10618 14852
all 14853
all 14854
all 14855
all 14856
= 1177 1048
= 11164 590
imp 14859 89
all 14860
imp 14861 89
imp 14862 1028
= 1030 2868
imp 14864 89
all 14865
imp 14866 89
= 1035 4381
imp 11212 1155
imp 14869 89
imp 14870 89
imp 14868 14871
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
imp 14882 89
all 14883
imp 14884 89
imp 14867 14885
imp 14886 89
imp 14863 14887
imp 14888 89
imp 1251 14889
imp 1146 14890
imp 1249 14891
imp 10724 14892
imp 14858 14893
all 14894
all 14895
all 14896
all 14897
all 14898
spec 1539 1022 2565
spec 14899 848 14900
spec 14857 1436 14901
spec 14823 638 14902
spec 14782 10081 14903
spec 14716 1120 14904
spec 14650 14526 14905
= 14584 1
+ 848 446
s 14908
+ 1022 590
s 14910
= 14911 193
refl 14909
law 14913
subst 14912 14908 597 2565 14914
+ 51 4063
+ 51 14916
= 1 14911
= 14911 1
+ 14916 51
+ 51 4150
+ 14921 51
= 14922 1
+ 4063 51
+ 51 14924
+ 4150 51
+ 51 14926
= 14927 313
= 14926 1
+ 51 590
+ 446 14930
spec 6633 590 6639
+ 446 6578
+ 590 10339
= 14934 1030
+ 1 597
= 3492 14936
spec 15 590 2565
spec 14937 51 14938
refl 14933
law 14940
subst 14935 6578 14930 14939 14941
+ 4150 1
+ 590 3492
= 14943 14944
+ 3448 1
= 14946 6634
all 14947
spec 23 446 2565
spec 14948 590 14949
spec 14945 51 14950
subst 14929 14933 14931 14942 14951
subst 14929 14931 14916 14932 14952
refl 14925
law 14954
subst 14928 14924 14916 14953 14955
+ 14921 1
+ 51 14943
= 14957 14958
spec 3260 4063 3261
spec 14959 51 14960
subst 14923 14925 14917 14956 14961
s 14916
= 1 14922
+ 14916 0
s 14965
+ 14921 0
s 14967
= 14968 193
add0 14916
law 14970
refl 14966
law 14972
subst 14969 14965 14916 14971 14973
addS 14916 0
law 14975
subst 14923 14966 14963 14974 14976
refl 14920
law 14978
subst 14964 14920 14963 14977 14979
= 14910 1
+ 14930 446
+ 10311 590
= 14983 1
+ 51 4664
+ 51 4805
= 14986 313
spec 14937 446 14938
refl 14985
law 14989
subst 14987 4664 4063 14988 14990
+ 10311 1
+ 51 3492
= 14992 14993
spec 3260 590 3261
spec 14994 446 14995
subst 14984 14985 14916 14991 14996
= 14910 4666
= 1022 1
= 1 10339
= 10339 1
+ 590 0
s 15002
= 10347 193
add0 590
law 15005
refl 15003
law 15007
subst 15004 15002 590 15006 15008
addS 590 0
law 15010
subst 15001 15003 848 15009 15011
refl 6578
law 15013
subst 15000 6578 848 15012 15014
subst 14999 6578 14930 14939 15015
refl 14908
law 15017
subst 14998 848 14930 15016 15018
subst 14981 14982 14916 14997 15019
subst 14912 14908 14916 15020 14914
subst 14919 14963 14920 14980 15021
subst 14919 14920 14917 14962 15022
subst 14918 14909 14917 15023 14914
+ 14930 6573
+ 10311 14930
= 15026 1
+ 590 6573
+ 51 15028
+ 597 14930
+ 51 15030
= 15031 313
= 15030 1
+ 597 313
= 15034 14993
+ 765 8
+ 5 3645
= 15036 15037
all 15038
spec 34 590 2565
spec 15039 51 15040
spec 15035 446 15041
subst 15033 14985 14916 14991 15042
refl 15029
law 15044
subst 15032 15028 14916 15043 15045
spec 14994 6573 14995
subst 15027 15029 14917 15046 15047
+ 14930 638
+ 10311 848
= 15050 14992
= 848 1
= 1 6578
= 6578 1
= 15003 193
add0 446
law 15056
refl 7985
law 15058
subst 15055 7984 446 15057 15059
addS 446 0
law 15061
subst 15054 7985 638 15060 15062
refl 6576
law 15064
subst 15053 6576 638 15063 15065
subst 15052 6576 6573 6581 15066
refl 15049
law 15068
subst 15051 638 6573 15067 15069
+ 1 848
= 14584 15071
refl 14582
law 15073
subst 15072 848 14930 15016 15074
subst 14907 15049 15025 15070 15075
subst 14907 15025 14917 15048 15076
subst 14907 14917 14909 15024 15077
subst 14907 14909 1022 14915 15078
mp 14583 14906 15079
mp 10578 15080 11542
* 1321 112
s 15082
+ 15083 1
= 15084 1744
imp 15085 89
all 15086
imp 15087 89
+ 1749 15082
= 17 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15088 15094
imp 15095 89
imp 15096 89
imp 1741 15097
imp 15098 89
imp 15099 89
imp 258 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 4199 15108
spec 888 590 2565
spec 15109 5 15110
mp 1372 15111 2565
mp 14581 15081 15112
* 1187 112
s 15114
+ 15115 1
= 15116 1923
imp 15117 89
all 15118
imp 15119 89
+ 1928 15114
= 17 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15120 15126
imp 15127 89
imp 15128 89
imp 1920 15129
imp 15130 89
imp 15131 89
imp 258 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 4112 15140
spec 888 446 2565
spec 15141 1 15142
mp 4763 15143 2565
mp 14555 15113 15144
* 10081 1120
* 15146 1837
= 15147 1
* 5 14526
* 15149 127
* 848 15150
* 1120 1
* 15152 112
* 638 15153
+ 15151 15154
* 17 1120
* 15156 446
* 1022 15157
* 10082 127
* 848 15159
+ 15158 15160
= 15161 1
* 638 17
+ 12775 15163
* 1022 112
* 848 112
+ 15165 15166
= 15167 9213
= 1 765
= 1 14910
subst 15170 14908 597 2565 15018
refl 597
law 15172
subst 15169 597 14908 15171 15173
= 15167 1
+ 10087 10172
+ 17 15176
+ 17 15177
* 14909 17
* 14911 112
= 1 15180
= 15180 1
* 14917 17
+ 51 14921
* 15184 112
= 15185 1
* 14916 17
+ 3319 15187
* 14921 112
+ 3321 15189
= 15190 1
+ 17 15187
+ 112 15189
= 15193 113
= 15189 1
* 4063 17
+ 3319 15196
* 4150 112
+ 3321 15198
= 15199 1
+ 17 15196
+ 112 15198
= 15202 113
= 15198 1
+ 7426 7881
+ 10142 12181
= 15206 1
+ 10087 7881
+ 10110 12181
+ 10110 1
= 15209 15210
refl 15208
law 15212
subst 15211 7881 10172 12186 15213
+ 1 12181
= 15206 15215
refl 15205
law 15217
subst 15216 7426 10087 10149 15218
subst 15207 15208 15176 15214 15219
* 4150 1
+ 10131 10294
= 15221 15222
spec 10297 590 10298
spec 15223 17 15224
subst 15204 15205 15176 15220 15225
refl 15201
law 15227
subst 15203 15196 15176 15226 15228
+ 1 15198
= 15199 15230
refl 15197
law 15232
subst 15231 3319 17 3327 15233
subst 15200 15201 15177 15229 15234
* 14921 1
+ 55 15221
= 15236 15237
spec 3364 4063 3365
spec 15238 17 15239
subst 15195 15197 15177 15235 15240
refl 15192
law 15242
subst 15194 15187 15177 15241 15243
+ 1 15189
= 15190 15245
refl 15188
law 15247
subst 15246 3319 17 3327 15248
subst 15191 15192 15178 15244 15249
* 15184 1
+ 55 15236
= 15251 15252
spec 3364 14916 3365
spec 15253 17 15254
subst 15186 15188 15178 15250 15255
= 15180 5092
refl 15179
law 15258
subst 15257 14909 14917 15023 15259
subst 15182 15183 15178 15256 15260
subst 15181 15179 15178 15261 15259
+ 17 10172
+ 17 10087
+ 15263 15264
+ 112 11992
+ 112 10110
+ 15266 15267
= 15268 1
+ 10172 15264
+ 17 15270
+ 11992 15267
+ 112 15272
= 15273 113
= 15272 1
+ 10172 10087
+ 17 15276
+ 11992 10110
+ 112 15278
= 15279 113
+ 11992 1
+ 1 11992
= 15281 15282
spec 15 10172 2565
spec 15283 10087 15284
refl 15277
law 15286
subst 15280 15276 15176 15285 15287
+ 11992 113
+ 112 15281
= 15289 15290
* 127 765
+ 15292 8
+ 15292 1
+ 5 15294
= 15293 15295
all 15296
spec 34 10172 2565
spec 15297 17 15298
spec 15291 10087 15299
subst 15275 15277 15177 15288 15300
refl 15271
law 15302
subst 15274 15270 15177 15301 15303
+ 15266 1
= 15305 15290
spec 6590 10172 6591
spec 15306 15264 15307
subst 15269 15271 15178 15304 15308
+ 15263 15163
+ 15266 15166
= 15311 15305
= 15166 1
* 6573 17
* 14930 112
= 15315 1
+ 3319 7426
+ 3321 10142
= 15318 1
+ 17 7426
+ 112 10142
= 15321 113
refl 15320
law 15323
subst 15322 7426 10087 10149 15324
+ 1 10142
= 15318 15326
refl 15317
law 15328
subst 15327 3319 17 3327 15329
subst 15319 15320 15264 15325 15330
* 14930 1
+ 55 10131
= 15332 15333
spec 3364 446 3365
spec 15334 17 15335
subst 15316 15317 15264 15331 15336
= 15166 5092
refl 15163
law 15339
subst 15338 638 6573 15067 15340
subst 15313 15314 15264 15337 15341
refl 15310
law 15343
subst 15312 15163 15264 15342 15344
+ 1 15166
= 15167 15346
= 15165 1
* 14930 17
* 10311 112
= 15350 1
+ 3319 7881
+ 3321 12181
= 15353 1
+ 17 7881
+ 112 12181
= 15356 113
refl 15355
law 15358
subst 15357 7881 10172 12186 15359
= 15353 15215
refl 15352
law 15362
subst 15361 3319 17 3327 15363
subst 15354 15355 15263 15360 15364
* 10311 1
+ 55 10294
= 15366 15367
spec 3364 590 3365
spec 15368 17 15369
subst 15351 15352 15263 15365 15370
= 15165 5092
refl 12775
law 15373
subst 15372 848 14930 15016 15374
subst 15348 15349 15263 15371 15375
refl 15164
law 15377
subst 15347 12775 15263 15376 15378
subst 15175 15310 15265 15345 15379
subst 15175 15265 15178 15309 15380
subst 15175 15178 15179 15262 15381
subst 15168 14908 597 15174 15382
* 1022 1
+ 15384 15160
= 15385 15167
= 1 15157
+ 590 638
= 15388 597
+ 597 848
= 15390 765
* 70 446
= 15392 112
imp 14609 15393
imp 1348 15394
imp 11455 15395
imp 15391 15396
imp 4804 15397
+ 765 1022
= 15399 798
= 2099 127
imp 14676 15401
imp 2808 15402
imp 11618 15403
imp 15400 15404
imp 4846 15405
all 15406
+ 798 1222
= 15408 1036
imp 14742 2610
imp 1112 15410
imp 1075 15411
imp 15409 15412
imp 4889 15413
all 15414
all 15415
imp 4901 10946
imp 4933 11019
imp 15418 89
imp 15419 89
imp 4519 15420
imp 15421 89
imp 15422 89
imp 4909 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 4907 15437
imp 15438 89
imp 15417 15439
imp 15440 89
imp 1146 1148
imp 3590 15442
imp 2895 15443
imp 4714 15444
imp 15441 15445
all 15446
all 15447
all 15448
imp 11719 1028
imp 11752 1152
imp 15451 89
imp 15452 89
imp 4624 15453
imp 15454 89
imp 15455 89
imp 11728 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 11726 15470
imp 15471 89
imp 15450 15472
imp 15473 89
imp 3675 1252
imp 3011 15475
imp 4780 15476
imp 15474 15477
all 15478
all 15479
all 15480
all 15481
= 11791 590
imp 15483 89
all 15484
imp 15485 89
imp 15486 1028
= 1030 1076
imp 15488 89
all 15489
imp 15490 89
= 1035 2976
imp 11837 1155
imp 15493 89
imp 15494 89
imp 15492 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15491 15509
imp 15510 89
imp 15487 15511
imp 15512 89
= 1177 1047
imp 4321 1253
imp 15514 15515
imp 15513 15516
all 15517
all 15518
all 15519
all 15520
all 15521
spec 1262 597 2565
spec 15522 590 15523
spec 15482 127 15524
spec 15449 638 15525
spec 15416 17 15526
spec 15407 5 15527
spec 15398 14526 15528
mp 4738 15529 2565
= 15390 1
subst 15170 14908 14916 15020 15018
= 15390 3492
refl 15388
law 15534
subst 15533 638 6573 15067 15535
subst 15531 15028 14916 15043 15536
subst 15531 14916 14908 15532 15537
subst 15531 14908 597 2565 15538
mp 15389 15530 15539
mp 1348 15540 2565
mp 1372 15541 2565
mp 14555 15542 15144
refl 15150
law 15544
subst 15387 15150 17 15543 15545
* 848 1
+ 15165 15547
= 15548 15167
= 1 15159
= 14908 597
imp 7582 2606
imp 7620 2614
imp 15553 89
imp 15554 89
imp 2895 15555
imp 15556 89
imp 15557 89
imp 7585 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 3643 15572
imp 15573 89
imp 15552 15574
imp 15575 89
imp 7684 1028
imp 7726 1152
imp 15578 89
imp 15579 89
imp 3011 15580
imp 15581 89
imp 15582 89
imp 7691 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 7689 15597
imp 15598 89
imp 15577 15599
imp 15600 89
= 14910 765
* 14610 127
= 15603 112
imp 4112 15604
imp 10578 15605
imp 11455 15606
imp 15602 15607
imp 15601 15608
= 4274 1187
imp 15610 89
all 15611
imp 15612 89
imp 15613 4205
= 2965 1036
imp 15615 89
all 15616
imp 15617 89
= 10688 1047
imp 10748 4217
imp 15620 89
imp 15621 89
imp 4321 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15618 15639
imp 15640 89
imp 15614 15641
imp 15642 89
+ 1222 597
= 15644 798
imp 4199 4200
imp 7479 15646
imp 11618 15647
imp 15645 15648
imp 15643 15649
all 15650
= 4359 1321
imp 15652 89
all 15653
imp 15654 89
imp 15655 4279
= 4274 1179
imp 15657 89
all 15658
imp 15659 89
= 10820 1076
imp 10880 4327
imp 15662 89
imp 15663 89
imp 4408 15664
imp 15665 89
imp 15666 89
imp 15661 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15660 15681
imp 15682 89
imp 15656 15683
imp 15684 89
+ 1187 765
= 15686 1036
imp 4273 2100
imp 7545 15688
imp 1075 15689
imp 15687 15690
imp 15685 15691
all 15692
all 15693
= 4471 1648
imp 15695 89
all 15696
imp 15697 89
imp 15698 4364
= 4359 1084
imp 15700 89
all 15701
imp 15702 89
= 10952 1038
imp 11013 4438
imp 15705 89
imp 15706 89
imp 4519 15707
imp 15708 89
imp 15709 89
imp 15704 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15703 15724
imp 15725 89
imp 15699 15726
imp 15727 89
imp 7620 4890
imp 2895 15729
imp 7585 15730
imp 15728 15731
all 15732
all 15733
all 15734
= 4578 1085
imp 15736 89
all 15737
imp 15738 89
imp 15739 1028
= 4471 1047
imp 15741 89
all 15742
imp 15743 89
= 11064 2860
imp 4624 14827
imp 15746 89
imp 15747 89
imp 15745 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15744 15762
imp 15763 89
imp 15740 15764
imp 15765 89
imp 7726 1252
imp 3011 15767
imp 7691 15768
imp 15766 15769
all 15770
all 15771
all 15772
all 15773
spec 15522 848 15523
spec 15774 112 15775
spec 15735 446 15776
spec 15694 17 15777
spec 15651 1120 15778
spec 15609 1 15779
mp 15576 15780 2565
mp 15551 15781 2565
mp 1348 15782 2565
mp 14581 15783 15112
mp 4763 15784 2565
refl 15153
law 15786
subst 15550 15153 17 15785 15787
subst 15549 17 15153 15788 15378
subst 15386 17 15150 15546 15789
subst 15162 15164 10081 15383 15790
* 112 446
* 5 15792
* 1 15793
* 446 590
* 112 15795
* 5 15796
* 1 15797
* 5 10110
* 1 15799
* 5 127
* 1 15801
* 127 446
* 5 15803
* 1 15804
* 127 15795
* 5 15806
* 1 15807
* 127 590
* 5 15809
* 1 15810
+ 15808 15811
+ 15805 15812
+ 15802 15813
+ 15800 15814
+ 15798 15815
+ 15794 15816
+ 4987 15817
= 1 15161
+ 15798 15800
+ 15794 15820
+ 4987 15821
+ 15814 15822
* 17 15795
* 5 15824
* 590 597
* 446 15826
* 17 15827
* 5 15828
+ 15829 10091
+ 15825 15830
+ 10088 15831
* 5 9833
* 17 15809
* 5 15834
* 127 15826
* 17 15836
* 5 15837
* 127 597
* 17 15839
* 5 15840
+ 15838 15841
+ 15835 15842
+ 15833 15843
+ 15832 15844
= 15845 1
+ 15800 15813
+ 15798 15847
+ 15794 15848
+ 4987 15849
+ 15802 15850
+ 15841 15831
+ 15838 15852
+ 15835 15853
+ 15833 15854
+ 10088 15855
= 15856 1
+ 15802 15849
+ 4987 15858
+ 10088 15854
+ 15833 15860
+ 15833 1
= 15861 15862
= 15860 1
+ 15802 15848
+ 15794 15865
+ 10088 15853
+ 15835 15867
+ 15835 1
= 15868 15869
= 15867 1
+ 15802 15847
+ 15798 15872
+ 10088 15852
+ 15838 15874
+ 15838 1
= 15875 15876
+ 15841 1
+ 10088 15878
+ 10088 1
+ 15841 15880
= 15879 15881
+ 10111 8
+ 5 10113
= 15883 15884
all 15885
spec 34 15802 2565
spec 15886 15800 15887
spec 15882 15813 15888
refl 15873
law 15890
subst 15877 15872 15815 15889 15891
+ 10088 15876
+ 15838 15880
= 15893 15894
spec 15886 15798 15887
spec 15895 15847 15896
subst 15871 15873 15816 15892 15897
refl 15866
law 15899
subst 15870 15865 15816 15898 15900
+ 10088 15869
+ 15835 15880
= 15902 15903
spec 15886 15794 15887
spec 15904 15848 15905
subst 15864 15866 15817 15901 15906
refl 15859
law 15908
subst 15863 15858 15817 15907 15909
+ 10088 15862
+ 15833 15880
= 15911 15912
spec 15886 4987 15887
spec 15913 15849 15914
subst 15857 15859 15818 15910 15915
+ 15813 15822
+ 15802 15917
+ 15831 15844
+ 10088 15919
= 15920 15880
= 15919 1
+ 15800 15812
+ 15798 15923
+ 15794 15924
+ 4987 15925
+ 15805 15926
+ 15841 15830
+ 15838 15928
+ 15835 15929
+ 15833 15930
+ 15825 15931
= 15932 1
+ 15805 15925
+ 4987 15934
+ 15825 15930
+ 15833 15936
= 15937 15862
= 15936 1
+ 15805 15924
+ 15794 15940
+ 15825 15929
+ 15835 15942
= 15943 15869
= 15942 1
+ 15805 15923
+ 15798 15946
+ 15825 15928
+ 15838 15948
= 15949 15876
+ 15825 15878
+ 15825 1
+ 15841 15952
= 15951 15953
* 112 15826
* 17 15955
+ 15956 8
+ 15956 1
+ 5 15958
= 15957 15959
all 15960
spec 34 15805 2565
spec 15961 15800 15962
spec 15954 15812 15963
refl 15947
law 15965
subst 15950 15946 15847 15964 15966
+ 15825 15876
+ 15838 15952
= 15968 15969
spec 15961 15798 15962
spec 15970 15923 15971
subst 15945 15947 15848 15967 15972
refl 15941
law 15974
subst 15944 15940 15848 15973 15975
+ 15825 15869
+ 15835 15952
= 15977 15978
spec 15961 15794 15962
spec 15979 15924 15980
subst 15939 15941 15849 15976 15981
refl 15935
law 15983
subst 15938 15934 15849 15982 15984
+ 15825 15862
+ 15833 15952
= 15986 15987
spec 15961 4987 15962
spec 15988 15925 15989
subst 15933 15935 15850 15985 15990
+ 15812 15822
+ 15805 15992
+ 15830 15844
+ 15825 15994
= 15995 15952
= 15994 1
+ 15800 15811
+ 15798 15998
+ 15794 15999
+ 4987 16000
+ 15808 16001
+ 15841 10091
+ 15838 16003
+ 15835 16004
+ 15833 16005
+ 15829 16006
= 16007 1
+ 15808 16000
+ 4987 16009
+ 15829 16005
+ 15833 16011
= 16012 15862
= 16011 1
+ 15808 15999
+ 15794 16015
+ 15829 16004
+ 15835 16017
= 16018 15869
= 16017 1
+ 15808 15998
+ 15798 16021
+ 15829 16003
+ 15838 16023
= 16024 15876
+ 15829 15878
+ 15829 1
+ 15841 16027
= 16026 16028
* 597 765
* 590 16030
* 112 16031
* 17 16032
+ 16033 8
+ 16033 1
+ 5 16035
= 16034 16036
all 16037
spec 34 15808 2565
spec 16038 15800 16039
spec 16029 15811 16040
refl 16022
law 16042
subst 16025 16021 15923 16041 16043
+ 15829 15876
+ 15838 16027
= 16045 16046
spec 16038 15798 16039
spec 16047 15998 16048
subst 16020 16022 15924 16044 16049
refl 16016
law 16051
subst 16019 16015 15924 16050 16052
+ 15829 15869
+ 15835 16027
= 16054 16055
spec 16038 15794 16039
spec 16056 15999 16057
subst 16014 16016 15925 16053 16058
refl 16010
law 16060
subst 16013 16009 15925 16059 16061
+ 15829 15862
+ 15833 16027
= 16063 16064
spec 16038 4987 16039
spec 16065 16000 16066
subst 16008 16010 15926 16062 16067
+ 15811 15822
+ 15808 16069
+ 10091 15844
+ 15829 16071
= 16072 16027
= 16071 1
+ 15811 15821
+ 4987 16075
+ 10091 15843
+ 15833 16077
= 16078 15862
= 16077 1
+ 15811 15820
+ 15794 16081
+ 10091 15842
+ 15835 16083
= 16084 15869
= 16083 1
+ 15811 15800
+ 15798 16087
+ 10091 15841
+ 15838 16089
= 16090 15876
+ 10091 1
+ 1 10091
= 16092 16093
spec 15 15811 2565
spec 16094 15800 16095
refl 16088
law 16097
subst 16091 16087 15998 16096 16098
+ 10091 15876
+ 15838 16092
= 16100 16101
* 112 10098
* 17 16103
+ 16104 8
+ 16104 1
+ 5 16106
= 16105 16107
all 16108
spec 34 15811 2565
spec 16109 15798 16110
spec 16102 15800 16111
subst 16086 16088 15999 16099 16112
refl 16082
law 16114
subst 16085 16081 15999 16113 16115
+ 10091 15869
+ 15835 16092
= 16117 16118
spec 16109 15794 16110
spec 16119 15820 16120
subst 16080 16082 16000 16116 16121
refl 16076
law 16123
subst 16079 16075 16000 16122 16124
+ 10091 15862
+ 15833 16092
= 16126 16127
spec 16109 4987 16110
spec 16128 15821 16129
subst 16074 16076 16001 16125 16130
refl 16070
law 16132
subst 16073 16069 16001 16131 16133
+ 15830 1
+ 15829 16092
= 16135 16136
+ 16033 5
+ 16138 1
= 16139 16034
all 16140
spec 23 15808 2565
spec 16141 15811 16142
spec 16137 15822 16143
subst 15997 16070 16002 16134 16144
subst 15997 16002 15926 16068 16145
refl 15993
law 16147
subst 15996 15992 15926 16146 16148
+ 15831 1
+ 15825 16135
= 16150 16151
+ 15956 5
+ 16153 1
= 16154 15957
all 16155
spec 23 15805 2565
spec 16156 15812 16157
spec 16152 15822 16158
subst 15922 15993 15927 16149 16159
subst 15922 15927 15850 15991 16160
refl 15918
law 16162
subst 15921 15917 15850 16161 16163
+ 15832 1
+ 10088 16150
= 16165 16166
+ 10111 5
+ 16168 1
= 16169 15883
all 16170
spec 23 15802 2565
spec 16171 15813 16172
spec 16167 15822 16173
subst 15846 15918 15851 16164 16174
subst 15846 15851 15818 15916 16175
+ 15814 15154
+ 15832 15160
= 16178 16165
= 15160 1
+ 4987 15800
* 6573 16181
+ 15833 15841
* 14930 16183
= 16184 1
+ 15794 15798
+ 16181 16186
+ 15835 15838
+ 16183 16188
= 16189 1
+ 15800 16186
+ 4987 16191
+ 15841 16188
+ 15833 16193
= 16194 15862
= 16193 1
+ 15800 15798
+ 15794 16197
+ 15841 15838
+ 15835 16199
= 16200 15869
+ 1 15841
= 15878 16202
spec 15 15800 2565
spec 16203 15798 16204
refl 16198
law 16206
subst 16201 16197 15820 16205 16207
+ 15841 15869
+ 15835 15878
= 16209 16210
* 446 765
* 112 16212
* 17 16213
+ 16214 8
+ 16214 1
+ 5 16216
= 16215 16217
all 16218
spec 34 15800 2565
spec 16219 15794 16220
spec 16211 15798 16221
subst 16196 16198 15821 16208 16222
refl 16192
law 16224
subst 16195 16191 15821 16223 16225
+ 16183 1
+ 15833 15878
= 16227 16228
* 17 15792
+ 16230 5
+ 16231 1
+ 16230 8
= 16232 16233
all 16234
spec 23 4987 2565
spec 16235 15800 16236
spec 16229 16186 16237
subst 16190 16192 15822 16226 16238
* 51 16181
* 446 16181
+ 16240 16241
* 51 16183
* 590 16183
+ 16243 16244
= 16245 1
+ 16181 16241
+ 16183 16244
= 16248 16227
= 16244 1
* 446 4987
* 446 15800
+ 16251 16252
* 590 15833
* 590 15841
+ 16254 16255
= 16256 1
+ 15794 16252
+ 15835 16255
= 16259 15869
= 16255 1
* 446 15799
* 1 16262
* 590 15840
* 5 16264
= 16265 59
= 16264 1
* 446 10110
* 5 16268
* 590 15839
* 17 16270
= 16271 70
= 16270 1
* 15792 590
* 15809 1
* 127 10131
= 16275 16276
* 7417 1
* 446 59
= 16278 16279
all 16280
spec 86 112 2565
spec 16281 446 16282
spec 16277 590 16283
* 12516 590
* 12534 597
= 16286 12036
spec 10147 112 10148
refl 16285
law 16289
subst 16287 12516 15792 16288 16290
= 1 16286
* 12534 1
* 590 5233
= 16293 16294
spec 10160 112 10161
spec 16295 590 16296
subst 16292 16285 16268 16297 16290
subst 16273 16285 16274 16291 16298
subst 16273 16274 15796 16284 16299
refl 16269
law 16301
subst 16272 16268 15796 16300 16302
* 10170 10110
spec 10175 10110 10181
* 7417 10110
* 7881 15839
* 1 15839
= 16307 16308
refl 16306
law 16310
subst 16309 7417 10170 10187 16311
= 1 16307
spec 10194 10110 10195
subst 16313 16306 16262 16314 16311
subst 16267 16306 16304 16312 16315
subst 16267 16304 16269 16305 16316
subst 16267 16269 15797 16303 16317
refl 16263
law 16319
subst 16266 16262 15797 16318 16320
* 8911 15799
* 12207 1
* 5 10131
= 16323 16324
spec 85 446 4994
spec 16325 15799 16326
* 8316 15799
* 8517 15840
* 1 15840
= 16329 16330
spec 10147 1 10148
refl 16328
law 16333
subst 16331 8316 8911 16332 16334
= 1 16329
* 8517 1
* 590 59
= 16337 16338
spec 10160 1 10161
spec 16339 15799 16340
subst 16336 16328 16252 16341 16334
subst 16261 16328 16322 16335 16342
subst 16261 16322 16263 16327 16343
subst 16261 16263 15798 16321 16344
refl 16258
law 16346
subst 16260 16252 15798 16345 16347
+ 1 16255
= 16256 16349
= 16254 1
* 446 4986
* 1 16352
* 590 9833
* 5 16354
= 16355 59
= 16354 1
* 5 12516
* 17 12534
= 16359 70
refl 16358
law 16361
subst 16360 12516 15792 16288 16362
* 10170 112
spec 10175 112 10181
* 7417 112
* 7881 127
= 16367 4997
refl 16366
law 16369
subst 16368 7417 10170 10187 16370
= 1 16367
spec 10194 112 10195
subst 16372 16366 16352 16373 16370
subst 16357 16366 16364 16371 16374
subst 16357 16364 16358 16365 16375
subst 16357 16358 15793 16363 16376
refl 16353
law 16378
subst 16356 16352 15793 16377 16379
* 8911 4986
spec 16325 4986 16326
* 8316 4986
* 8517 9833
* 1 9833
= 16384 16385
refl 16383
law 16387
subst 16386 8316 8911 16332 16388
= 1 16384
spec 16339 4986 16340
subst 16390 16383 16251 16391 16388
subst 16351 16383 16381 16389 16392
subst 16351 16381 16353 16382 16393
subst 16351 16353 15794 16380 16394
refl 16253
law 16396
subst 16350 16251 15794 16395 16397
subst 16257 16258 16186 16348 16398
* 590 15862
+ 16254 10131
= 16400 16401
spec 10332 4987 10333
spec 16402 15800 16403
subst 16250 16253 16186 16399 16404
refl 16247
law 16406
subst 16249 16241 16186 16405 16407
+ 1 16244
= 16245 16409
= 16243 1
* 51 4987
* 51 15800
+ 16412 16413
* 51 15833
* 51 15841
+ 16415 16416
= 16417 1
+ 4987 16413
+ 15833 16416
= 16420 15862
spec 56 15800 2565
refl 16419
law 16423
subst 16421 16413 15800 16422 16424
+ 1 16416
= 16417 16426
spec 56 4987 2565
refl 16414
law 16429
subst 16427 16412 4987 16428 16430
subst 16418 16419 16181 16425 16431
* 51 15862
+ 16415 55
= 16433 16434
spec 3344 4987 3345
spec 16435 15800 16436
subst 16411 16414 16181 16432 16437
refl 16242
law 16439
subst 16410 16240 16181 16438 16440
subst 16246 16247 16187 16408 16441
spec 15334 16181 15335
subst 16185 16242 16187 16442 16443
subst 16185 16187 15822 16239 16444
* 6573 15153
* 14930 15159
= 16447 15332
= 15159 1
* 1 12207
+ 64 16450
* 16451 112
* 10373 127
= 16453 1
* 16450 112
+ 4059 16455
* 10117 127
+ 4679 16457
= 16458 1
+ 4987 16455
+ 15833 16457
= 16461 15862
= 16457 1
* 12207 112
* 1 16464
* 10116 127
* 5 16466
= 16467 59
= 16466 1
* 5 10142
* 597 127
* 17 16471
= 16472 70
spec 12184 112 12185
refl 16470
law 16475
subst 16473 10142 10110 16474 16476
spec 12211 112 12212
subst 16469 16470 15799 16477 16478
refl 16465
law 16480
subst 16468 16464 15799 16479 16481
* 10117 1
* 5 12209
= 16483 16484
spec 85 12207 4994
spec 16485 112 16486
subst 16463 16465 15800 16482 16487
refl 16460
law 16489
subst 16462 16455 15800 16488 16490
+ 1 16457
= 16458 16492
refl 16456
law 16494
subst 16493 4059 4987 4996 16495
subst 16459 16460 16181 16491 16496
* 10373 1
+ 4991 16483
= 16498 16499
+ 5101 5
* 16501 1
+ 10424 59
= 16502 16503
all 16504
spec 80 64 2565
spec 16505 16450 16506
spec 16500 112 16507
subst 16454 16456 16181 16497 16508
= 15159 4997
= 10082 1
+ 5 12207
* 16512 1
= 10449 1
+ 59 16323
= 10454 1
+ 64 16323
= 10458 5100
= 10453 1
* 5 10146
= 10462 1
* 64 590
spec 4993 590 4995
= 10467 12036
refl 2099
law 16525
subst 16524 59 64 5002 16526
= 1 10467
spec 10179 1 10180
spec 84 590 16529
subst 16528 2099 16520 16530 16526
subst 16521 2099 16522 16527 16531
subst 16521 16522 16450 16523 16532
= 10482 70
spec 12184 1 12185
refl 16324
law 16536
subst 16534 10131 10146 16535 16537
spec 12211 1 12212
subst 16519 16324 16520 16538 16539
subst 16519 16520 16450 16533 16540
refl 16517
law 16542
subst 16518 16323 16450 16541 16543
+ 1 10453
= 10454 16545
refl 16515
law 16547
subst 16546 59 64 5002 16548
subst 16516 16517 16451 16544 16549
* 10448 1
+ 70 12209
= 16551 16552
spec 9889 12207 9890
spec 16553 1 16554
subst 16514 16515 16451 16550 16555
= 10082 64
= 10081 1
* 14930 5
= 10513 1
+ 244 8517
= 10516 1
+ 5 8517
= 10519 25
refl 16563
law 16565
subst 16564 8517 12207 12218 16566
+ 1 10207
= 10516 16568
refl 16561
law 16570
subst 16569 244 5 12740 16571
subst 16562 16563 16512 16567 16572
spec 15368 5 15369
subst 16560 16561 16512 16573 16574
= 10081 4999
refl 1120
law 16577
subst 16576 848 14930 15016 16578
subst 16558 16559 16512 16575 16579
refl 15152
law 16581
subst 16557 1120 16512 16580 16582
subst 16511 16513 16451 16556 16583
subst 16510 15152 16451 16584 15787
subst 16449 16452 16181 16509 16585
refl 16446
law 16587
subst 16448 15153 16181 16586 16588
* 1 15159
= 15160 16590
refl 15154
law 16592
subst 16591 638 6573 15067 16593
subst 16180 16446 16182 16589 16594
subst 16180 16182 15822 16445 16595
refl 16177
law 16597
subst 16179 15154 15822 16596 16598
+ 1 15160
= 15161 16600
= 15158 1
+ 15802 15805
* 14930 16603
+ 10088 15825
* 10311 16605
= 16606 1
+ 16603 15812
+ 16605 1
+ 10088 15952
= 16609 16610
spec 16171 15805 16172
spec 16611 15812 16612
* 51 16603
* 590 16603
+ 16614 16615
* 51 16605
* 597 16605
+ 16617 16618
= 16619 1
+ 16603 16615
+ 16605 16618
= 16622 16609
= 16618 1
+ 15811 15808
spec 16094 15808 16095
* 590 15802
* 590 15805
+ 16627 16628
* 597 10088
* 597 15825
+ 16630 16631
= 16632 1
+ 15811 16628
+ 10091 16631
= 16635 16092
= 16631 1
* 590 15804
* 1 16638
* 597 15824
* 5 16640
= 16641 59
= 16640 1
* 590 15803
* 5 16644
* 597 15795
* 17 16646
= 16647 70
= 16646 1
* 127 8511
* 446 8534
= 16651 8316
spec 12184 446 12185
refl 16650
law 16654
subst 16652 8511 15795 16653 16655
* 15809 446
* 10089 1
* 446 10294
= 16658 16659
all 16339
spec 86 127 2565
spec 16661 590 16662
spec 16660 446 16663
* 12534 446
* 10395 590
= 16666 10146
spec 12184 127 12185
refl 16665
law 16669
subst 16667 12534 15809 16668 16670
= 1 16666
* 10395 1
* 597 8316
= 16673 16674
spec 12197 127 12198
spec 16675 446 16676
subst 16672 16665 16644 16677 16670
subst 16649 16665 16657 16671 16678
subst 16649 16657 16650 16664 16679
subst 16649 16650 15806 16656 16680
refl 16645
law 16682
subst 16648 16644 15806 16681 16683
* 12207 15803
spec 12211 15803 12212
* 8517 15803
* 10207 15795
* 1 15795
= 16688 16689
refl 16687
law 16691
subst 16690 8517 12207 12218 16692
= 1 16688
spec 12225 15803 12226
subst 16694 16687 16638 16695 16692
subst 16643 16687 16685 16693 16696
subst 16643 16685 16645 16686 16697
subst 16643 16645 15807 16684 16698
refl 16639
law 16700
subst 16642 16638 15807 16699 16701
* 10146 15804
* 10218 1
* 5 10294
= 16704 16705
spec 85 590 4994
spec 16706 15804 16707
* 10131 15804
* 8544 15824
* 1 15824
= 16710 16711
refl 16709
law 16713
subst 16712 10131 10146 16535 16714
= 1 16710
spec 12197 1 12198
spec 10159 15804 16717
subst 16716 16709 16628 16718 16714
subst 16637 16709 16703 16715 16719
subst 16637 16703 16639 16708 16720
subst 16637 16639 15808 16702 16721
refl 16634
law 16723
subst 16636 16628 15808 16722 16724
+ 1 16631
= 16632 16726
= 16630 1
* 590 15801
* 1 16729
* 597 10087
* 5 16731
= 16732 59
= 16731 1
* 5 12534
= 10396 70
refl 16735
law 16737
subst 16736 12534 15809 16668 16738
* 12207 127
spec 12211 127 12212
* 8517 127
* 10207 446
= 16743 8911
refl 16742
law 16745
subst 16744 8517 12207 12218 16746
= 1 16743
spec 12225 127 12226
subst 16748 16742 16729 16749 16746
subst 16734 16742 16740 16747 16750
subst 16734 16740 16735 16741 16751
subst 16734 16735 15810 16739 16752
refl 16730
law 16754
subst 16733 16729 15810 16753 16755
* 10146 15801
spec 16706 15801 16707
* 10131 15801
* 8544 10087
* 1 10087
= 16760 16761
refl 16759
law 16763
subst 16762 10131 10146 16535 16764
= 1 16760
spec 10159 15801 16717
subst 16766 16759 16627 16767 16764
subst 16728 16759 16757 16765 16768
subst 16728 16757 16730 16758 16769
subst 16728 16730 15811 16756 16770
refl 16629
law 16772
subst 16727 16627 15811 16771 16773
subst 16633 16634 16625 16725 16774
* 597 15880
+ 16630 10294
= 16776 16777
* 765 8
+ 8571 10211
= 16779 16780
all 16781
spec 74 590 2565
spec 16782 15802 16783
spec 16778 15805 16784
subst 16624 16629 16625 16775 16785
subst 16624 16625 15812 16626 16786
refl 16621
law 16788
subst 16623 16615 15812 16787 16789
+ 1 16618
= 16619 16791
= 16617 1
* 51 15802
* 51 15805
+ 16794 16795
* 51 10088
* 51 15825
+ 16797 16798
= 16799 1
+ 15802 16795
+ 10088 16798
= 16802 15880
spec 56 15805 2565
refl 16801
law 16805
subst 16803 16795 15805 16804 16806
+ 1 16798
= 16799 16808
spec 56 15802 2565
refl 16796
law 16811
subst 16809 16794 15802 16810 16812
subst 16800 16801 16603 16807 16813
* 51 15880
+ 16797 55
= 16815 16816
spec 3344 15802 3345
spec 16817 15805 16818
subst 16793 16796 16603 16814 16819
refl 16616
law 16821
subst 16792 16614 16603 16820 16822
subst 16620 16621 16608 16790 16823
spec 15368 16603 15369
subst 16607 16616 16608 16824 16825
subst 16607 16608 15814 16613 16826
* 14930 15150
* 10311 15157
= 16829 15366
= 15157 1
* 1 10170
+ 64 16832
* 16833 127
+ 4678 11985
* 16835 446
= 16836 1
* 64 127
* 16832 127
+ 16838 16839
* 11985 446
+ 10378 16841
= 16842 1
+ 15802 16839
+ 10088 16841
= 16845 15880
= 16841 1
* 10170 127
* 1 16848
* 10172 446
* 5 16850
= 16851 59
= 16850 1
* 5 5143
* 17 8511
= 16855 70
spec 10147 127 10148
refl 16854
law 16858
subst 16856 5143 15803 16857 16859
spec 10175 127 10181
subst 16853 16854 15804 16860 16861
refl 16849
law 16863
subst 16852 16848 15804 16862 16864
* 11985 1
* 5 10173
= 16866 16867
spec 85 10170 4994
spec 16868 127 16869
subst 16847 16849 15805 16865 16870
refl 16844
law 16872
subst 16846 16839 15805 16871 16873
+ 1 16841
= 16842 16875
spec 4993 127 4995
refl 16840
law 16878
subst 16876 16838 15802 16877 16879
subst 16843 16844 16603 16874 16880
* 16835 1
+ 4991 16866
= 16882 16883
spec 16505 16832 16506
spec 16884 127 16885
subst 16837 16840 16603 16881 16886
= 15157 8911
= 15156 1
+ 1 8911
* 5 16890
* 17 16512
= 16892 1
* 5 8911
+ 59 16894
* 17 12207
+ 69 16896
= 16897 1
+ 64 16894
+ 4678 16896
= 16900 5100
= 16896 1
* 64 446
spec 4993 446 4995
= 10072 10146
refl 1373
law 16906
subst 16905 59 64 5002 16907
= 1 10072
spec 84 446 16529
subst 16909 1373 16894 16910 16907
subst 16902 1373 16903 16908 16911
subst 16902 16903 16832 16904 16912
refl 16899
law 16914
subst 16901 16894 16832 16913 16915
+ 1 16896
= 16897 16917
refl 16895
law 16919
subst 16918 59 64 5002 16920
subst 16898 16899 16833 16916 16921
spec 9874 1 9875
spec 72 8911 16923
subst 16893 16895 16833 16922 16924
= 15156 70
= 1120 1
* 6573 1
= 16559 1
+ 55 8316
= 16561 1
+ 1 8316
= 16563 8
refl 16932
law 16934
subst 16933 8316 8911 16332 16935
+ 1 8517
= 16561 16937
spec 56 1 2565
refl 16930
law 16940
subst 16938 55 1 16939 16941
subst 16931 16932 16890 16936 16942
spec 15334 1 15335
subst 16929 16930 16890 16943 16944
= 1120 64
refl 14526
law 16947
subst 16946 638 6573 15067 16948
subst 16927 16928 16890 16945 16949
refl 15149
law 16951
subst 16926 14526 16890 16950 16952
subst 16889 16891 16833 16925 16953
subst 16888 15149 16833 16954 15545
subst 16831 16834 16603 16887 16955
refl 16828
law 16957
subst 16830 15150 16603 16956 16958
* 1 15157
= 15158 16960
refl 15151
law 16962
subst 16961 848 14930 15016 16963
subst 16602 16828 16604 16959 16964
subst 16602 16604 15814 16827 16965
refl 15155
law 16967
subst 16601 15151 15814 16966 16968
subst 15162 16177 15823 16599 16969
subst 15162 15823 15818 16176 16970
subst 15819 15155 15818 16971 16968
* 5 15795
* 1 16973
+ 16974 16450
+ 16832 16975
+ 64 16976
+ 112 127
* 16977 16978
* 17 15826
* 5 16980
+ 16981 10117
+ 11985 16982
+ 4678 16983
* 16984 4061
= 16985 1
+ 4987 15802
+ 16987 15849
+ 15833 10088
+ 16989 15854
= 16990 1
+ 16989 1
= 16992 15912
spec 16235 15802 16236
spec 16993 15849 16994
subst 16991 15859 15818 15910 16995
* 64 16978
* 16976 16978
+ 16997 16998
* 4678 4061
* 16983 4061
+ 17000 17001
= 17002 1
+ 16987 16998
+ 16989 17001
= 17005 16992
= 17001 1
+ 15794 15805
+ 17008 15924
+ 15835 15825
+ 17010 15929
= 17011 1
+ 17010 1
= 17013 15978
* 112 10089
* 17 17015
+ 17016 5
+ 17017 1
+ 17016 8
= 17018 17019
all 17020
spec 23 15794 2565
spec 17021 15805 17022
spec 17014 15924 17023
subst 17012 15941 15849 15976 17024
* 16832 16978
* 16975 16978
+ 17026 17027
* 11985 4061
* 16982 4061
+ 17029 17030
= 17031 1
+ 17008 17027
+ 17010 17030
= 17034 17013
= 17030 1
+ 15798 15808
+ 17037 15998
+ 15838 15829
+ 17039 16003
= 17040 1
+ 17039 1
= 17042 16046
* 446 16030
* 112 17044
* 17 17045
+ 17046 5
+ 17047 1
+ 17046 8
= 17048 17049
all 17050
spec 23 15798 2565
spec 17051 15808 17052
spec 17043 15998 17053
subst 17041 16022 15924 16044 17054
* 16974 16978
* 16450 16978
+ 17056 17057
* 16981 4061
* 10117 4061
+ 17059 17060
= 17061 1
+ 17037 17057
+ 17039 17060
= 17064 17042
= 17060 1
* 16450 127
+ 16455 17067
+ 16457 10379
= 17069 1
+ 15800 17067
+ 15841 10379
= 17072 15878
= 10379 1
* 1 16740
= 10390 59
= 10389 1
subst 17077 16735 15810 16739 16741
refl 17075
law 17079
subst 17076 16740 15810 17078 17080
spec 16485 127 16486
subst 17074 17075 15811 17081 17082
refl 17071
law 17084
subst 17073 17067 15811 17083 17085
+ 1 10379
= 17069 17087
refl 17068
law 17089
subst 17088 16455 15800 16488 17090
subst 17070 17071 15998 17086 17091
* 10117 128
+ 16457 16483
= 17093 17094
* 10120 8
* 10120 5
+ 17097 10413
= 17096 17098
all 17099
spec 74 16450 2565
spec 17100 112 17101
spec 17095 127 17102
subst 17066 17068 15998 17092 17103
refl 17063
law 17105
subst 17065 17057 15998 17104 17106
+ 1 17060
= 17061 17108
= 17059 1
* 16974 112
* 16974 127
+ 17111 17112
* 16981 127
* 16981 446
+ 17114 17115
= 17116 1
+ 15798 17112
+ 15838 17115
= 17119 15876
= 17115 1
* 16973 127
* 1 17122
* 16980 446
* 5 17124
= 17125 59
= 17124 1
* 15795 127
* 5 17128
* 15826 446
* 17 17130
= 17131 70
= 17130 1
* 446 15809
* 590 10089
= 17135 1
* 15803 590
* 15795 1
* 446 10131
= 17138 17139
spec 16661 446 16662
spec 17140 590 17141
* 5143 590
* 8511 597
= 17144 12036
refl 17143
law 17146
subst 17145 5143 15803 16857 17147
= 1 17144
* 8511 1
* 590 8316
= 17150 17151
spec 10160 127 10161
spec 17152 590 17153
subst 17149 17143 17134 17154 17147
subst 17136 17143 17137 17148 17155
subst 17136 17137 15806 17142 17156
* 446 12534
* 590 10395
= 17159 10131
refl 17158
law 17161
subst 17160 12534 15809 16668 17162
* 15826 1
* 590 10294
= 17164 17165
spec 10160 590 10161
spec 17166 127 17167
subst 17133 17158 17134 17163 17168
subst 17133 17134 15806 17157 17169
refl 17129
law 17171
subst 17132 17128 15806 17170 17172
* 16980 1
* 17 17164
= 17174 17175
spec 10179 15795 10180
spec 17176 127 17177
subst 17127 17129 15807 17173 17178
refl 17123
law 17180
subst 17126 17122 15807 17179 17181
* 16981 1
* 5 17174
= 17183 17184
spec 85 16973 4994
spec 17185 127 17186
subst 17121 17123 15808 17182 17187
refl 17118
law 17189
subst 17120 17112 15808 17188 17190
+ 1 17115
= 17116 17192
= 17114 1
* 16973 112
* 1 17195
* 16980 127
* 5 17197
= 17198 59
= 17197 1
* 15795 112
* 5 17201
* 15826 127
* 17 17203
= 17204 70
= 17203 1
* 446 10142
* 590 16471
= 17208 10131
refl 17207
law 17210
subst 17209 10142 10110 16474 17211
spec 17166 112 17167
subst 17206 17207 16268 17212 17213
subst 17206 16268 15796 16300 17214
refl 17202
law 17216
subst 17205 17201 15796 17215 17217
spec 17176 112 17177
subst 17200 17202 15797 17218 17219
refl 17196
law 17221
subst 17199 17195 15797 17220 17222
spec 17185 112 17186
subst 17194 17196 15798 17223 17224
refl 17113
law 17226
subst 17193 17111 15798 17225 17227
subst 17117 17118 17037 17191 17228
* 16981 128
+ 17114 17183
= 17230 17231
* 112 16030
* 17 17233
* 17234 8
* 17234 5
* 17234 1
+ 17236 17237
= 17235 17238
all 17239
spec 74 16974 2565
spec 17240 112 17241
spec 17232 127 17242
subst 17110 17113 17037 17229 17243
refl 17058
law 17245
subst 17109 17056 17037 17244 17246
subst 17062 17063 17038 17107 17247
* 16982 1
+ 17183 16483
= 17249 17250
+ 17234 5
* 17252 1
+ 17237 59
= 17253 17254
all 17255
spec 80 16974 2565
spec 17256 16450 17257
spec 17251 16978 17258
subst 17036 17058 17038 17248 17259
subst 17036 17038 15924 17055 17260
refl 17033
law 17262
subst 17035 17027 15924 17261 17263
+ 1 17030
= 17031 17265
= 17029 1
* 16832 112
+ 17268 16839
* 11985 127
+ 17270 16841
= 17271 1
+ 15794 16839
+ 15835 16841
= 17274 15869
refl 17273
law 17276
subst 17275 16839 15805 16871 17277
= 17271 16875
= 17270 1
* 1 16364
* 10172 127
* 5 17282
= 17283 59
= 17282 1
subst 17285 16358 15793 16363 16365
refl 17281
law 17287
subst 17284 16364 15793 17286 17288
spec 16868 112 16869
subst 17280 17281 15794 17289 17290
refl 17269
law 17292
subst 17279 17268 15794 17291 17293
subst 17272 17273 17008 17278 17294
* 11985 128
+ 17270 16866
= 17296 17297
* 11993 8
* 11993 5
* 11993 1
+ 17300 17301
= 17299 17302
all 17303
spec 74 16832 2565
spec 17304 112 17305
spec 17298 127 17306
subst 17267 17269 17008 17295 17307
refl 17028
law 17309
subst 17266 17026 17008 17308 17310
subst 17032 17033 17009 17264 17311
* 16983 1
+ 16866 17249
= 17313 17314
+ 11993 5
* 17316 1
+ 17301 59
= 17317 17318
all 17319
spec 80 16832 2565
spec 17320 16975 17321
spec 17315 16978 17322
subst 17007 17028 17009 17312 17323
subst 17007 17009 15849 17025 17324
refl 17004
law 17326
subst 17006 16998 15849 17325 17327
+ 1 17001
= 17002 17329
= 17000 1
+ 4059 16838
+ 4679 10378
= 17333 1
+ 4987 16838
+ 15833 10378
= 17336 15862
refl 17335
law 17338
subst 17337 16838 15802 16877 17339
+ 1 10378
= 17333 17341
refl 17332
law 17343
subst 17342 4059 4987 4996 17344
subst 17334 17335 16987 17340 17345
* 4678 128
+ 4679 4991
= 17347 17348
* 5101 8
* 5101 5
+ 17351 10424
= 17350 17352
all 17353
spec 74 64 2565
spec 17354 112 17355
spec 17349 127 17356
subst 17331 17332 16987 17346 17357
refl 16999
law 17359
subst 17330 16997 16987 17358 17360
subst 17003 17004 16988 17328 17361
* 16984 1
+ 4991 17313
= 17363 17364
spec 16505 16976 16506
spec 17365 16978 17366
subst 16986 16999 16988 17362 17367
subst 16986 16988 15818 16996 17368
* 16977 1436
* 16984 1837
= 17371 17363
spec 7931 112 7932
refl 17370
law 17374
subst 17372 1436 16978 17373 17375
* 1 1837
= 15147 17377
= 15146 1
* 16512 16890
* 10448 16512
= 17381 1
+ 16833 16975
+ 16835 1
+ 11985 1
+ 4678 17385
= 17384 17386
+ 16501 1
+ 5101 8
= 17388 17389
all 17390
spec 23 64 2565
spec 17391 16832 17392
spec 17387 16975 17393
* 12207 16890
+ 16891 17395
* 10116 16512
+ 16892 17397
= 17398 1
+ 16833 17395
+ 16835 17397
= 17401 17384
= 17397 1
+ 16450 16974
+ 10117 1
+ 1 10117
= 17405 17406
spec 15 16450 2565
spec 17407 16974 17408
* 12207 8911
+ 16323 17410
* 10116 12207
+ 10453 17412
= 17413 1
+ 16450 17410
+ 10117 17412
= 17416 17405
= 17412 1
* 5 16689
* 5 15826
* 17 17420
= 17421 1
* 64 15795
spec 4993 15795 4995
* 59 15795
* 69 15826
* 1 15826
= 17426 17427
refl 17425
law 17429
subst 17428 59 64 5002 17430
= 1 17426
spec 84 15795 16529
subst 17432 17425 17419 17433 17430
subst 17422 17425 17423 17431 17434
subst 17422 17423 16974 17424 17435
* 590 8911
* 5 17437
* 597 12207
* 17 17439
= 17440 70
= 17439 1
* 1 8511
* 5 8534
= 17444 59
refl 17443
law 17446
subst 17445 8511 15795 16653 17447
* 10146 446
spec 16706 446 16707
* 10131 446
* 8544 590
= 17452 10146
refl 17451
law 17454
subst 17453 10131 10146 16535 17455
= 1 17452
spec 10159 446 16717
subst 17457 17451 17437 17458 17455
subst 17442 17451 17449 17456 17459
subst 17442 17449 17443 17450 17460
subst 17442 17443 16689 17448 17461
refl 17438
law 17463
subst 17441 17437 16689 17462 17464
spec 12211 8911 12212
subst 17418 17438 17419 17465 17466
subst 17418 17419 16974 17436 17467
refl 17415
law 17469
subst 17417 17410 16974 17468 17470
+ 1 17412
= 17413 17472
refl 17411
law 17474
subst 17473 16323 16450 16541 17475
subst 17414 17415 17404 17471 17476
* 10116 8
+ 10453 12209
= 17478 17479
* 10119 8
* 10119 5
+ 17482 10404
= 17481 17483
all 17484
spec 74 12207 2565
spec 17485 1 17486
spec 17480 8911 17487
subst 17403 17411 17404 17477 17488
subst 17403 17404 16975 17409 17489
refl 17400
law 17491
subst 17402 17395 16975 17490 17492
+ 1 17397
= 17398 17494
refl 17396
law 17496
subst 17495 16891 16833 16925 17497
subst 17399 17400 17383 17493 17498
spec 16553 16890 16554
subst 17382 17396 17383 17499 17500
subst 17382 17383 16977 17394 17501
* 16512 14526
* 10448 1120
= 17504 16551
refl 17503
law 17506
subst 17505 14526 16890 16950 17507
* 1 1120
= 15146 17509
refl 14527
law 17511
subst 17510 1120 16512 16580 17512
subst 17379 17503 17380 17508 17513
subst 17379 17380 16977 17502 17514
refl 14528
law 17516
subst 17378 14527 16977 17515 17517
subst 15148 17370 16979 17376 17518
subst 15148 16979 15818 17369 17519
subst 15148 15818 15155 16972 17520
subst 15148 15155 10081 15791 17521
mp 14529 15145 17522
mp 14525 2565 17523
intro 17524
gen 17525
mp 10001 10002 17526
intro 17527
dne 17528
mp 14494 2565 17529
intro 17530
gen 17531
mp 10001 10002 17532
intro 17533
dne 17534
mp 14462 2565 17535
intro 17536
gen 17537
mp 10001 10002 17538
intro 17539
dne 17540
intro 17541
intro 17542
intro 17543
gen 17544
gen 17545
gen 17546
gen 17547
gen 17548
mp 1875 14437 17549
intro 17550
imp 262 1545
= 2 17
imp 17553 89
all 17554
imp 17555 89
= 1547 446
imp 1461 1605
imp 17558 89
imp 17559 89
imp 17557 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17556 17574
imp 17575 89
imp 17552 17576
imp 17577 89
* 55 51
= 17579 1
+ 0 5
= 17581 5
+ 0 17
= 17583 17
= 17579 5
= 740 0
imp 17586 89
all 17587
imp 17588 89
imp 17589 1545
= 1547 590
imp 1214 1605
imp 17592 89
imp 17593 89
imp 17591 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
imp 8406 17608
imp 17609 89
imp 17590 17610
imp 17611 89
imp 17585 17612
imp 978 17613
imp 312 17614
imp 1016 17615
imp 17584 17616
= 1547 112
= 637 0
imp 17619 89
all 17620
imp 17621 89
imp 17622 1545
= 2 127
imp 17624 89
all 17625
imp 17626 89
= 1547 597
imp 1348 1605
imp 17629 89
imp 17630 89
imp 17628 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
imp 17627 17645
imp 17646 89
imp 17623 17647
imp 17648 89
imp 1598 17649
imp 1146 17650
imp 1596 17651
imp 14228 17652
imp 17618 17653
all 17654
+ 0 127
= 17656 127
= 1046 0
imp 17658 89
all 17659
imp 17660 89
imp 17661 1545
= 2 446
imp 17663 89
all 17664
imp 17665 89
= 1547 765
imp 1675 1605
imp 17668 89
imp 17669 89
imp 17667 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 17666 17684
imp 17685 89
imp 17662 17686
imp 17687 89
imp 1598 17688
imp 4008 17689
imp 1596 17690
imp 1572 17691
imp 17657 17692
all 17693
all 17694
= 2352 0
imp 17696 89
all 17697
imp 17698 89
imp 17699 1545
= 2 590
imp 17701 89
all 17702
imp 17703 89
= 1547 798
imp 2388 1605
imp 17706 89
imp 17707 89
imp 17705 17708
imp 17709 89
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 17704 17722
imp 17723 89
imp 17700 17724
imp 17725 89
imp 1598 17726
imp 1146 17727
imp 1596 17728
imp 1461 17729
imp 17557 17730
all 17731
all 17732
all 17733
= 1023 0
imp 17735 89
all 17736
imp 17737 89
imp 17738 1028
= 2 597
imp 17740 89
all 17741
imp 17742 89
= 1547 1036
imp 1596 1152
imp 17745 89
imp 17746 89
imp 1075 17747
imp 17748 89
imp 17749 89
imp 17744 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17743 17764
imp 17765 89
imp 17739 17766
imp 17767 89
imp 1251 17768
imp 1146 17769
imp 1596 17770
imp 1214 17771
imp 17591 17772
all 17773
all 17774
all 17775
all 17776
spec 14408 0 14409
spec 17777 51 17778
spec 17734 5 17779
spec 17695 1 17780
spec 17655 51 17781
spec 17617 1 17782
spec 3 5 2565
mp 17582 17783 17784
mp 847 17785 2565
mp 312 17786 2565
mp 847 17787 2565
* 244 51
= 17789 1
= 17789 52
refl 17579
law 17792
subst 17791 55 1 16939 17793
subst 17790 52 1 14422 17794
mp 17580 17788 17795
mp 17578 2565 17796
intro 17797
gen 17798
mp 891 14159 17799
intro 17800
dne 17801
gen 17802
mp 1627 17551 17803
intro 17804
spec 181 590 2565
imp 3496 7265
imp 4708 17807
= 2965 17
imp 17809 89
all 17810
imp 17811 89
= 2965 5
imp 17813 89
all 17814
imp 17815 89
imp 108 17816
imp 17812 17817
all 17818
spec 125 848 2565
spec 17819 446 17820
spec 17808 590 17821
mp 1027 17822 2565
spec 1032 112 2565
mp 1178 17824 2565
intro 17825
mp 1034 17823 17826
mp 14362 17806 17827
intro 17828
dne 17829
intro 17830
mp 1029 2565 17831
+ 765 590
= 17833 798
imp 4112 2611
imp 17835 89
imp 17836 89
imp 2808 17837
imp 17838 89
imp 17839 89
imp 2388 17840
imp 17841 89
imp 17842 89
imp 17834 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
spec 1170 112 2565
+ 597 446
= 17856 765
imp 15401 89
imp 4763 17858
imp 17859 89
imp 17860 89
imp 1699 17861
imp 17862 89
imp 17863 89
imp 4175 17864
imp 17865 89
imp 17866 89
imp 17857 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
spec 17852 17 2565
= 5334 597
imp 15393 89
imp 4008 17878
imp 17879 89
imp 17880 89
imp 1214 17881
imp 17882 89
imp 17883 89
imp 4088 17884
imp 17885 89
imp 17886 89
imp 17877 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
spec 17873 5 2565
spec 17890 1 2565
mp 1178 2565 2565
mp 1214 2565 2565
mp 1249 2565 2565
mp 1146 2565 2565
mp 1251 17898 2565
intro 17899
mp 1271 17897 17900
intro 17901
mp 1274 17896 17902
intro 17903
mp 1277 17895 17904
intro 17905
mp 1280 17894 17906
intro 17907
mp 17892 17893 17908
intro 17909
mp 17875 17876 17910
intro 17911
mp 17854 17855 17912
intro 17913
intro 17914
mp 1173 17832 17915
intro 17916
intro 17917
intro 17918
intro 17919
intro 17920
intro 17921
gen 17922
gen 17923
gen 17924
gen 17925
gen 17926
gen 17927
gen 17928
mp 1540 17805 17929
intro 17930
mp 1435 2565 12858
spec 181 5 2565
imp 108 3080
imp 1267 17934
imp 108 3085
imp 2526 17936
all 17937
spec 125 6 2565
spec 17938 1 17939
spec 17935 5 17940
mp 186 17941 2565
mp 204 17942 2565
mp 14163 17933 17943
intro 17944
dne 17945
intro 17946
mp 1522 17932 17947
intro 17948
intro 17949
gen 17950
gen 17951
mp 1528 17931 17952
intro 17953
= 127 112
= 446 127
= 590 446
* 590 193
* 446 193
= 17958 17959
* 597 193
= 17961 17958
= 597 590
imp 17962 17963
* 765 193
= 17965 221
= 765 5
imp 17966 17967
all 17968
spec 229 590 2565
spec 17969 446 17970
spec 17964 1 17971
= 10294 10131
* 597 430
= 17974 1
* 446 69
* 69 446
* 430 590
= 17978 1
* 590 430
= 1 17980
= 17980 1
= 17980 10131
refl 17976
law 17984
subst 17983 69 4678 5095 17985
subst 17982 10102 10088 10285 17986
subst 17981 17976 10088 17987 17985
= 17978 10146
refl 17977
law 17990
subst 17989 69 4678 5095 17991
subst 17979 10378 10088 10428 17992
subst 17979 10088 17976 17988 17993
= 1 17978
* 335 590
= 17996 127
imp 4763 17997
imp 11455 17998
imp 11618 17999
imp 11594 18000
imp 4846 18001
= 2609 446
imp 4112 18003
imp 1112 18004
imp 11675 18005
imp 11651 18006
imp 4889 18007
all 18008
imp 3590 11046
imp 2895 18010
imp 11708 18011
imp 15441 18012
all 18013
all 18014
imp 11719 11058
imp 11752 11131
imp 18017 89
imp 18018 89
imp 4624 18019
imp 18020 89
imp 18021 89
imp 11728 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 11726 18036
imp 18037 89
imp 18016 18038
imp 18039 89
imp 3675 11156
imp 3011 18041
imp 4780 18042
imp 18040 18043
all 18044
all 18045
all 18046
spec 11893 446 11970
spec 18047 127 18048
spec 18015 112 18049
spec 18009 17 18050
spec 18002 5 18051
mp 4804 18052 2565
mp 11549 18053 2565
mp 11455 18054 2565
mp 1348 18055 2565
mp 1495 18056 2565
subst 17995 17977 112 18057 17991
subst 5087 17977 17976 17994 18058
subst 12107 112 17976 18059 11980
= 1 10075
subst 18061 10072 11985 12114 12112
= 17974 10294
* 590 69
refl 18064
law 18065
subst 18063 69 4678 5095 18066
subst 17975 12152 11985 12293 18067
subst 17975 11985 10072 18062 18068
subst 17975 10072 17976 18060 18069
subst 17973 69 193 2565 18070
mp 17960 17972 18071
mp 17957 2565 18072
intro 18073
gen 18074
mp 10013 10044 18075
intro 18076
dne 18077
mp 17956 2565 18078
intro 18079
gen 18080
mp 10007 10008 18081
intro 18082
dne 18083
mp 17955 2565 18084
intro 18085
gen 18086
mp 10001 10002 18087
intro 18088
dne 18089
mp 13604 2565 18090
intro 18091
gen 18092
mp 10001 10002 18093
intro 18094
dne 18095
mp 37 2565 18096
intro 18097
gen 18098
mp 1310 9998 18099
intro 18100
dne 18101
mp 104 2565 18102
intro 18103
spec 12389 1 12390
mp 1305 18105 2565
mp 1427 18106 2565
subst 9010 1 0 18107 9012
subst 2247 0 1 18108 12393
mp 104 2565 18109
intro 18110
mp 9996 18104 18111
intro 18112
dne 18113
intro 18114
intro 18115
gen 18116
gen 18117
gen 18118
gen 18119
mp 1433 17954 18120
intro 18121
mp 1268 2565 2565
intro 18123
intro 18124
mp 1295 2565 18125
intro 18126
dne 18127
mp 1267 18128 2565
intro 18129
intro 18130
gen 18131
gen 18132
gen 18133
mp 1301 18122 18134
intro 18135
mp 1173 2565 2565
intro 18137
intro 18138
mp 1175 2565 18139
intro 18140
dne 18141
mp 1034 18142 17826
= 17977 112
= 17978 127
* 2230 597
= 18146 446
* 5143 765
= 18148 590
* 8511 798
= 18150 1
= 1 597
= 2965 1050
imp 18153 89
all 18154
imp 18155 89
+ 1055 798
= 17 18157
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
imp 18156 18162
imp 18163 89
imp 18164 89
imp 1045 18165
imp 18166 89
imp 18167 89
imp 258 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
all 18174
imp 18175 89
= 4274 2870
imp 18177 89
all 18178
imp 18179 89
+ 2875 1036
= 17 18181
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
imp 18180 18186
imp 18187 89
imp 18188 89
imp 2867 18189
imp 18190 89
imp 18191 89
imp 258 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
= 740 2870
imp 18201 89
all 18202
imp 18203 89
+ 2875 112
= 17 18205
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 18204 18210
imp 18211 89
imp 18212 89
imp 2867 18213
imp 18214 89
imp 18215 89
imp 258 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 8855
imp 18200 18225
= 740 2986
imp 18227 89
all 18228
imp 18229 89
+ 2991 112
= 17 18231
imp 18232 89
all 18233
imp 18234 89
imp 18235 89
imp 18230 18236
imp 18237 89
imp 18238 89
imp 2983 18239
imp 18240 89
imp 18241 89
imp 258 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 18250 104
imp 4432 18251
all 18252
spec 1020 1036 2565
spec 18253 590 18254
spec 18226 17 18255
mp 18176 18256 2565
mp 1075 18257 2565
refl 590
law 18259
subst 18152 590 17 18258 18260
* 8911 798
= 18262 112
= 2849 1087
imp 18264 89
all 18265
imp 18266 89
+ 1092 765
= 17 18268
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
imp 18267 18273
imp 18274 89
imp 18275 89
imp 1083 18276
imp 18277 89
imp 18278 89
imp 258 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
= 740 1050
imp 18288 89
all 18289
imp 18290 89
+ 1055 112
= 17 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 18291 18297
imp 18298 89
imp 18299 89
imp 1045 18300
imp 18301 89
imp 18302 89
imp 258 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18311 7929
imp 18176 18312
imp 18224 104
imp 3675 18314
all 18315
spec 1020 798 2565
spec 18316 446 18317
spec 18313 5 18318
mp 18287 18319 2565
mp 1112 18320 2565
refl 446
law 18322
subst 8343 446 5 18321 18323
* 70 798
= 18325 112
= 1023 1323
imp 18327 89
all 18328
imp 18329 89
+ 1328 597
= 17 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 18330 18336
imp 18337 89
imp 18338 89
imp 1320 18339
imp 18340 89
imp 18341 89
imp 258 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
= 2849 1650
imp 18351 89
all 18352
imp 18353 89
+ 1655 765
= 17 18355
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 18354 18360
imp 18361 89
imp 18362 89
imp 1647 18363
imp 18364 89
imp 18365 89
imp 258 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 4273 8741
imp 18374 18375
imp 11479 104
imp 1112 18377
all 18378
spec 1020 597 2565
spec 18379 127 18380
spec 18376 1 18381
mp 18350 18382 2565
imp 589 297
all 18384
all 18385
s 2088
= 637 18387
imp 18388 89
all 18389
imp 18390 89
* 1 18387
+ 18392 127
= 17 18393
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 18391 18398
imp 18399 89
imp 18400 89
imp 18386 18401
imp 18402 89
imp 18403 89
imp 258 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
+ 798 597
= 1035 18413
= 7928 10340
= 127 765
imp 18415 18416
spec 8850 597 8851
spec 18417 798 18418
+ 1036 127
= 18420 1
+ 1036 765
= 1 18422
refl 18413
law 18424
subst 18423 18413 1036 2565 18425
subst 18421 1036 18413 18426 2565
mp 18414 18419 18427
subst 18412 112 597 18428 2565
mp 4199 18383 18429
subst 8314 127 1 18430 8858
subst 18326 1 127 18431 2565
subst 18263 5 446 18324 18432
subst 18151 17 590 18261 18433
intro 18434
mp 1148 2565 2565
intro 18436
intro 18437
mp 1150 2565 18438
intro 18439
dne 18440
mp 1148 18435 18441
intro 18442
intro 17898
intro 18444
mp 1150 2565 18445
intro 18446
dne 18447
mp 1146 18443 18448
intro 18449
mp 1151 2565 2565
intro 18451
intro 18452
mp 1153 2565 18453
intro 18454
dne 18455
mp 1151 18450 18456
intro 18457
mp 1112 2565 2565
intro 18459
intro 18460
mp 1153 2565 18461
intro 18462
dne 18463
mp 1112 18458 18464
intro 18465
mp 1154 2565 2565
intro 18467
intro 18468
mp 1156 2565 18469
intro 18470
dne 18471
mp 1154 18466 18472
intro 18473
mp 1075 2565 2565
intro 18475
intro 18476
mp 1156 2565 18477
intro 18478
dne 18479
mp 1075 18474 18480
intro 18481
mp 1157 2565 2565
intro 18483
intro 18484
mp 1159 2565 18485
intro 18486
dne 18487
mp 1157 18482 18488
intro 18489
mp 1037 2565 2565
intro 18491
intro 18492
mp 1159 2565 18493
intro 18494
dne 18495
mp 1037 18490 18496
intro 18497
mp 1160 18498 2565
mp 18149 2565 18499
intro 18500
gen 18501
mp 1162 2565 18502
intro 18503
dne 18504
mp 18147 2565 18505
intro 18506
gen 18507
mp 1165 2565 18508
intro 18509
dne 18510
mp 18145 2565 18511
intro 18512
gen 18513
mp 1168 2565 18514
intro 18515
dne 18516
mp 18144 2565 18517
intro 18518
gen 18519
mp 1171 18143 18520
intro 18521
dne 18522
intro 18523
intro 18524
intro 18525
intro 18526
intro 18527
gen 18528
gen 18529
gen 18530
gen 18531
gen 18532
gen 18533
gen 18534
mp 1263 18136 18535
intro 18536
= 169 1022
imp 18538 89
all 18539
imp 18540 89
imp 18541 297
all 18542
all 18543
* 1794 5
s 18545
= 637 18546
imp 18547 89
all 18548
imp 18549 89
* 1 18546
+ 18551 127
= 17 18552
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
imp 18550 18557
imp 18558 89
imp 18559 89
imp 18544 18560
imp 18561 89
imp 18562 89
imp 258 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
= 740 18546
imp 18572 89
all 18573
imp 18574 89
+ 18551 112
= 17 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 18575 18581
imp 18582 89
imp 18583 89
imp 18544 18584
imp 18585 89
imp 18586 89
imp 258 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 18595 104
imp 18571 18596
all 18597
all 18598
imp 1020 18599
all 18600
imp 917 104
imp 1596 18602
all 18603
all 18604
ind 1020
spec 919 1 2565
mp 917 18607 2565
subst 9010 1 51 18608 9012
spec 919 5 2565
mp 1596 18610 2565
subst 2247 51 1 18609 18611
intro 18612
intro 18613
gen 18614
gen 18615
mp 18605 18606 18616
= 17 385
imp 18618 89
imp 1146 18619
imp 18620 89
imp 18621 89
all 18622
= 169 1222
imp 18624 89
all 18625
imp 18626 89
imp 18627 297
all 18628
all 18629
* 9457 5
s 18631
= 740 18632
imp 18633 89
all 18634
imp 18635 89
* 1 18632
+ 18637 112
= 17 18638
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 18636 18643
imp 18644 89
imp 18645 89
imp 18630 18646
imp 18647 89
imp 18648 89
imp 258 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
= 5 646
imp 18658 89
imp 4008 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18657 18664
spec 988 17 2565
spec 18665 5 18666
mp 18571 18667 2565
= 17 646
imp 18669 89
imp 4008 18670
imp 18671 89
imp 18672 89
all 18673
= 637 18632
imp 18675 89
all 18676
imp 18677 89
+ 18637 127
= 17 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 18678 18684
imp 18685 89
imp 18686 89
imp 18630 18687
imp 18688 89
imp 18689 89
imp 258 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
= 169 1187
imp 18699 89
all 18700
imp 18701 89
imp 18702 297
all 18703
all 18704
* 9521 5
s 18706
= 740 18707
imp 18708 89
all 18709
imp 18710 89
* 1 18707
+ 18712 112
= 17 18713
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
imp 18711 18718
imp 18719 89
imp 18720 89
imp 18705 18721
imp 18722 89
imp 18723 89
imp 258 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
= 5 14526
imp 18733 89
imp 4763 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 18732 18739
spec 988 112 2565
spec 18740 5 18741
mp 18698 18742 2565
= 15163 1
mp 18669 2565 2565
intro 18745
intro 18746
mp 18671 2565 18747
intro 18748
dne 18749
subst 2188 17 646 18750 3844
= 15163 14526
imp 4763 2247
imp 1461 18753
imp 4112 104
imp 1372 18755
all 18756
spec 18757 5 2565
spec 18754 1 18758
= 112 643
imp 18760 89
imp 1495 18761
mp 1495 2565 2565
intro 18763
intro 18764
mp 18762 2565 18765
intro 18766
dne 18767
mp 1495 18759 18768
mp 4008 2565 2565
intro 18770
intro 18771
mp 18671 2565 18772
intro 18773
dne 18774
mp 4008 18769 18775
refl 643
law 18777
subst 18752 5 1 18776 18778
subst 18744 646 17 18751 18779
mp 18760 2565 2565
intro 18781
intro 18782
mp 18762 2565 18783
intro 18784
dne 18785
subst 5087 643 17 18780 18786
mp 13604 2565 18787
intro 18788
gen 18789
mp 18674 18743 18790
intro 18791
dne 18792
mp 37 2565 18793
intro 18794
gen 18795
mp 18623 18668 18796
intro 18797
dne 18798
intro 18799
intro 18800
gen 18801
gen 18802
intro 18803
gen 18804
mp 18601 18617 18805
mp 1021 18537 18806
intro 18807
imp 944 326
all 18809
imp 991 18810
all 18811
imp 917 326
all 18813
ind 991
spec 317 0 2565
subst 326 51 1 18609 18816
intro 18817
gen 18818
mp 18814 18815 18819
= 5 385
imp 18821 89
imp 1146 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 18595 18827
spec 988 5 2565
spec 18828 1 18829
mp 944 18830 2565
subst 2207 5 979 2565 9003
= 313 643
imp 18833 89
all 18834
imp 18835 89
imp 326 18836
imp 8696 18837
spec 333 168 2565
spec 18838 1 18839
spec 317 17 2565
mp 8692 18840 18841
imp 1146 326
spec 18843 1 2565
mp 978 18844 2565
mp 326 18842 18845
subst 326 979 5 18832 18846
intro 18847
mp 980 2565 2565
intro 18849
intro 18850
mp 982 2565 18851
intro 18852
dne 18853
mp 980 18848 18854
intro 18855
mp 978 2565 2565
intro 18857
intro 18858
mp 982 2565 18859
intro 18860
dne 18861
mp 978 18856 18862
intro 18863
mp 983 18864 2565
mp 322 2565 18865
intro 18866
gen 18867
mp 985 18831 18868
intro 18869
dne 18870
intro 18871
gen 18872
intro 18873
gen 18874
mp 18812 18820 18875
mp 992 18808 18876
intro 18877
imp 18623 89
= 112 646
imp 18880 89
imp 4008 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
s 15163
= 7 18887
imp 18888 89
all 18889
imp 18890 89
* 1 18887
+ 18892 5
= 112 18893
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
imp 18891 18898
imp 18899 89
imp 18900 89
all 18901
= 446 270
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 268 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
all 18912
spec 417 5 2565
spec 18913 1 18914
spec 415 112 18915
= 127 14526
imp 18917 89
imp 4763 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
spec 18921 1 2565
= 127 251
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
imp 249 18929
imp 18930 89
= 590 270
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
imp 268 18936
imp 18937 89
= 590 289
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
imp 287 18943
imp 18944 89
imp 18938 18945
imp 1116 18946
all 18947
all 18948
= 169 1121
imp 18950 89
all 18951
imp 18952 89
+ 1126 17
= 127 18954
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18953 18959
imp 18960 89
imp 18961 89
imp 18949 18962
imp 18963 89
imp 18964 89
imp 18931 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
spec 4006 17 2565
s 3319
= 243 18972
imp 18973 89
all 18974
imp 18975 89
* 1 18972
+ 18977 51
= 112 18978
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
imp 18976 18983
imp 18984 89
* 281 127
s 18986
= 280 18987
imp 18988 89
all 18989
imp 18990 89
* 1 18987
+ 18992 278
= 446 18993
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
imp 18991 18998
imp 18999 89
imp 822 19000
imp 948 19001
all 19002
all 19003
imp 19004 18901
imp 19005 89
imp 19006 89
imp 18985 19007
imp 19008 89
spec 18968 5 2565
mp 18985 2565 2565
= 7 462
imp 19012 89
all 19013
imp 19014 89
* 1 462
+ 19016 5
= 590 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
imp 19015 19022
imp 19023 89
+ 18387 1
* 12872 446
s 19026
= 19025 19027
imp 19028 89
all 19029
imp 19030 89
* 1 19027
+ 19032 2088
= 590 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
imp 19031 19038
imp 19039 89
imp 19024 19040
imp 9596 19041
* 281 590
s 19043
= 280 19044
imp 19045 89
all 19046
imp 19047 89
* 1 19044
+ 19049 278
= 597 19050
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
imp 19048 19055
imp 19056 89
imp 606 19057
imp 18702 19058
all 19059
spec 19060 5 2565
spec 19042 1 19061
= 3492 1022
imp 19063 89
all 19064
imp 19065 89
= 3645 5
imp 19067 89
all 19068
imp 19069 89
imp 19070 3080
imp 8533 19071
spec 17938 590 17939
spec 19072 848 19073
mp 948 19074 2565
spec 102 590 2565
mp 19066 19075 19076
mp 18541 19062 19077
mp 822 19078 2565
intro 19079
intro 19080
gen 19081
gen 19082
mp 19004 2565 19083
mp 18900 19084 2565
intro 19085
mp 19006 19011 19086
intro 19087
mp 19009 19010 19088
intro 19089
mp 18970 18971 19090
intro 19091
mp 4008 2565 19092
+ 953 1
* 1794 17
s 19095
= 19094 19096
imp 19097 89
all 19098
imp 19099 89
* 1 19096
+ 19101 952
= 112 19102
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
imp 19100 19107
imp 19108 89
= 637 19096
imp 19110 89
all 19111
imp 19112 89
+ 19101 127
= 112 19114
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
imp 19113 19119
imp 19120 89
* 9457 112
s 19122
= 1046 19123
imp 19124 89
all 19125
imp 19126 89
* 1 19123
+ 19128 446
= 127 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19127 19134
imp 19135 89
= 7 19123
imp 19137 89
all 19138
imp 19139 89
+ 19128 5
= 127 19141
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
imp 19140 19146
imp 19147 89
imp 19148 5087
imp 19136 19149
* 9521 127
s 19151
= 169 19152
imp 19153 89
all 19154
imp 19155 89
* 1 19152
+ 19157 17
= 446 19158
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
imp 19156 19163
imp 19164 89
= 7 19152
imp 19166 89
all 19167
imp 19168 89
+ 19157 5
= 446 19170
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
imp 19169 19175
imp 19176 89
imp 19177 104
imp 19165 19178
all 19179
= 169 462
imp 19181 89
all 19182
imp 19183 89
+ 19016 17
= 590 19185
imp 19186 89
all 19187
imp 19188 89
imp 19189 89
imp 19184 19190
imp 19191 89
imp 19024 104
imp 19192 19193
all 19194
all 19195
= 597 540
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
imp 538 19201
imp 19202 89
= 597 692
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
imp 691 19208
imp 19209 89
imp 19210 104
imp 19203 19211
all 19212
all 19213
all 19214
spec 705 17 2565
spec 19215 5 19216
spec 19196 636 19217
spec 19180 112 19218
spec 19150 646 19219
mp 19121 19220 2565
= 2352 848
imp 19222 89
all 19223
imp 19224 89
s 15166
= 7 19226
imp 19227 89
all 19228
imp 19229 89
* 1 19226
+ 19231 5
= 127 19232
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
imp 19230 19237
imp 19238 89
+ 1121 1
= 19240 19123
imp 19241 89
all 19242
imp 19243 89
+ 19128 1120
= 127 19245
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
imp 19244 19250
imp 19251 89
imp 19239 19252
imp 19225 19253
imp 18541 19001
all 19255
spec 19256 127 2565
spec 19254 1 19257
mp 7401 19258 7445
mp 18900 19259 2565
mp 19109 19221 19260
mp 18880 19093 19261
intro 19262
mp 18883 18924 19263
intro 19264
mp 18923 2565 19265
intro 19266
gen 19267
mp 18902 18916 19268
intro 19269
dne 19270
intro 19271
mp 932 2565 2565
intro 19273
intro 19274
mp 934 2565 19275
intro 19276
dne 19277
mp 932 19272 19278
intro 19279
mp 855 2565 2565
intro 19281
intro 19282
mp 934 2565 19283
intro 19284
dne 19285
mp 855 19280 19286
intro 19287
mp 935 2565 2565
intro 19289
intro 19290
mp 937 2565 19291
intro 19292
dne 19293
mp 935 19288 19294
intro 19295
mp 258 2565 2565
intro 19297
intro 19298
mp 937 2565 19299
intro 19300
dne 19301
mp 258 19296 19302
intro 19303
mp 938 19304 2565
mp 18886 2565 19305
intro 19306
gen 19307
mp 940 2565 19308
intro 19309
dne 19310
mp 18879 2565 19311
intro 19312
gen 19313
mp 943 2565 19314
intro 19315
dne 19316
intro 19317
gen 19318
gen 19319
mp 989 18878 19320
intro 19321
= 5 51
= 17 51
= 637 18972
imp 19325 89
all 19326
imp 19327 89
+ 18977 127
= 112 19329
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 19328 19334
imp 19335 89
= 7 18972
imp 19337 89
all 19338
imp 19339 89
+ 18977 5
= 112 19341
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 19340 19346
imp 19347 89
imp 19348 8487
imp 19336 19349
s 3321
= 169 19351
imp 19352 89
all 19353
imp 19354 89
* 1 19351
+ 19356 17
= 127 19357
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
imp 19355 19362
imp 19363 89
= 7 19351
imp 19365 89
all 19366
imp 19367 89
+ 19356 5
= 127 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19368 19374
imp 19375 89
imp 19376 104
imp 19364 19377
all 19378
= 590 540
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 538 19384
imp 19385 89
= 590 692
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
imp 691 19391
imp 19392 89
imp 19393 104
imp 19386 19394
all 19395
all 19396
all 19397
spec 705 5 2565
spec 19398 1 19399
spec 703 0 19400
spec 19379 17 19401
spec 19350 51 19402
mp 905 19403 2565
mp 258 19404 2565
intro 19405
mp 905 2565 2565
intro 19407
intro 19408
mp 907 2565 19409
intro 19410
dne 19411
mp 905 19406 19412
intro 19413
mp 300 2565 2565
intro 19415
intro 19416
mp 907 2565 19417
intro 19418
dne 19419
mp 300 19414 19420
intro 19421
mp 908 2565 2565
intro 19423
intro 19424
mp 910 2565 19425
intro 19426
dne 19427
mp 908 19422 19428
intro 19429
mp 910 2565 19299
intro 19431
dne 19432
mp 258 19430 19433
intro 19434
mp 911 19435 2565
mp 19324 2565 19436
intro 19437
gen 19438
mp 913 2565 19439
intro 19440
dne 19441
mp 19323 2565 19442
intro 19443
gen 19444
mp 916 2565 19445
intro 19446
dne 19447
intro 19448
gen 19449
mp 920 19322 19450
intro 19451
imp 944 89
all 19453
imp 19454 89
imp 892 19455
all 19456
imp 917 89
all 19458
imp 19459 89
ind 892
spec 19458 51 2565
mp 312 19462 2565
intro 19463
mp 19460 19461 19464
imp 18595 89
all 19466
imp 19467 89
spec 19466 58 2565
s 9401
+ 19470 1
= 19471 18546
imp 19472 89
all 19473
imp 19474 89
+ 18551 9401
= 17 19476
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
imp 19475 19481
imp 19482 89
imp 19483 89
imp 18544 19484
imp 19485 89
imp 19486 89
imp 258 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 978 19495
spec 888 5 2565
spec 19496 1 19497
mp 847 19498 2565
mp 886 19469 19499
intro 19500
mp 19468 2565 19501
intro 19502
gen 19503
mp 891 2565 19504
intro 19505
dne 19506
intro 19507
gen 19508
mp 19457 19465 19509
mp 893 19452 19510
intro 19511
* 638 127
s 19513
+ 19514 1
= 19515 18546
imp 19516 89
all 19517
imp 19518 89
+ 18551 19513
= 17 19520
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
imp 19519 19525
imp 19526 89
imp 19527 89
imp 18544 19528
imp 19529 89
imp 19530 89
imp 258 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
* 848 446
s 19540
+ 19541 1
= 19542 18632
imp 19543 89
all 19544
imp 19545 89
+ 18637 19540
= 17 19547
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
imp 19546 19552
imp 19553 89
imp 19554 89
imp 18630 19555
imp 19556 89
imp 19557 89
imp 258 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
= 7 459
imp 19567 89
all 19568
imp 19569 89
* 1 459
+ 19571 5
= 590 19572
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
imp 19570 19577
imp 19578 89
imp 19579 277
imp 18627 19580
all 19581
all 19582
imp 19583 89
imp 19554 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 606 277
imp 18702 19592
all 19593
all 19594
imp 19595 89
imp 18720 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
* 380 17
= 798 767
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
imp 764 19610
imp 19611 89
imp 19612 277
imp 758 19613
all 19614
all 19615
imp 19616 89
imp 754 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
all 19625
all 19626
spec 790 5 2565
spec 19627 1 19628
spec 788 380 19629
spec 19604 19605 19630
* 1022 590
s 19632
+ 19633 1
= 19634 18707
imp 19635 89
all 19636
imp 19637 89
+ 18712 19632
= 17 19639
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 19638 19644
imp 19645 89
imp 19646 89
imp 18705 19647
imp 19648 89
imp 19649 89
imp 258 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
* 1222 597
s 19659
+ 19660 1
= 19661 13510
imp 19662 89
all 19663
imp 19664 89
+ 13515 19659
= 17 19666
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 19665 19671
imp 19672 89
imp 19673 89
imp 13508 19674
imp 19675 89
imp 19676 89
imp 258 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
= 112 251
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
imp 249 19690
imp 19691 89
= 446 289
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 287 19697
imp 19698 89
imp 18909 19699
imp 18702 19700
all 19701
all 19702
= 112 19639
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 19638 19708
imp 19709 89
imp 19710 89
imp 19703 19711
imp 19712 89
imp 19713 89
imp 19692 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
spec 19683 5 2565
spec 19717 1 2565
= 243 19351
imp 19722 89
all 19723
imp 19724 89
+ 19356 51
= 127 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 19725 19731
imp 19732 89
= 313 1022
imp 19734 89
all 19735
imp 19736 89
s 8153
= 7 19738
imp 19739 89
all 19740
imp 19741 89
* 1 19738
+ 19743 5
= 446 19744
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
imp 19742 19749
imp 19750 89
imp 19751 19348
imp 19737 19752
spec 19582 0 2565
spec 19753 51 19754
spec 317 446 2565
mp 7409 19755 19756
mp 19733 19757 2565
mp 258 2565 19758
= 5 597
imp 19760 89
* 281 446
s 19762
= 280 19763
imp 19764 89
all 19765
imp 19766 89
* 1 19763
+ 19768 278
= 590 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 19767 19774
imp 19775 89
= 13491 1222
imp 19777 89
all 19778
imp 19779 89
= 12873 1187
imp 19781 89
all 19782
imp 19783 89
* 12872 590
s 19785
= 7 19786
imp 19787 89
all 19788
imp 19789 89
* 1 19786
+ 19791 5
= 597 19792
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 19790 19797
imp 19798 89
* 12872 127
s 19800
= 7 19801
imp 19802 89
all 19803
imp 19804 89
* 1 19801
+ 19806 5
= 446 19807
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
imp 19805 19812
imp 19813 89
imp 19799 19814
imp 19784 19815
imp 774 19579
imp 13505 19817
all 19818
spec 19819 6 2565
spec 19816 58 19820
= 12873 6
imp 19822 89
all 19823
imp 19824 89
imp 3080 19825
spec 175 6 2565
spec 19826 597 19827
mp 1116 19828 2565
mp 19780 19821 19829
* 380 590
s 19831
= 7 19832
imp 19833 89
all 19834
imp 19835 89
* 1 19832
+ 19837 5
= 597 19838
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 19836 19843
imp 19844 89
= 19025 19786
imp 19846 89
all 19847
imp 19848 89
+ 19791 2088
= 597 19850
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
imp 19849 19855
imp 19856 89
imp 19845 19857
imp 8560 19858
* 281 597
s 19860
= 280 19861
imp 19862 89
all 19863
imp 19864 89
* 1 19861
+ 19866 278
= 765 19867
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
imp 19865 19872
imp 19873 89
imp 774 19874
imp 1218 19875
all 19876
spec 19877 5 2565
spec 19859 1 19878
mp 1116 19879 2565
all 19819
imp 1917 808
all 19882
all 19883
= 740 1187
imp 19885 89
all 19886
imp 19887 89
imp 699 19845
imp 19888 19889
imp 19884 19890
* 168 798
s 19892
= 7 19893
imp 19894 89
all 19895
imp 19896 89
* 1 19893
+ 19898 5
= 1036 19899
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
imp 19897 19904
imp 19905 89
imp 19906 774
imp 1738 19907
all 19908
all 19909
imp 19579 774
imp 13505 19911
imp 19910 19912
all 19913
* 168 1036
s 19915
= 7 19916
imp 19917 89
all 19918
imp 19919 89
* 1 19916
+ 19921 5
= 1179 19922
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
imp 19920 19927
imp 19928 89
imp 19929 807
imp 589 19930
all 19931
all 19932
imp 606 807
imp 815 19934
imp 19933 19935
all 19936
all 19937
* 168 1179
s 19939
= 7 19940
imp 19941 89
all 19942
imp 19943 89
* 1 19940
+ 19945 5
= 1084 19946
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
imp 19944 19951
imp 19952 89
= 1036 599
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
imp 596 19958
imp 19959 89
imp 19953 19960
imp 589 19961
all 19962
all 19963
= 765 718
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
imp 716 19969
imp 19970 89
imp 19971 19906
imp 815 19972
imp 19964 19973
all 19974
all 19975
all 19976
* 168 1084
s 19978
= 7 19979
imp 19980 89
all 19981
imp 19982 89
* 1 19979
+ 19984 5
= 1047 19985
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
imp 19983 19990
imp 19991 89
imp 19992 606
imp 589 19993
all 19994
all 19995
imp 822 19929
imp 815 19997
imp 19996 19998
all 19999
all 20000
all 20001
all 20002
= 1076 800
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
imp 797 20008
imp 20009 89
imp 20010 606
imp 589 20011
all 20012
all 20013
= 1084 599
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 596 20019
imp 20020 89
imp 822 20021
imp 815 20022
imp 20014 20023
all 20024
all 20025
all 20026
all 20027
all 20028
spec 831 446 2565
spec 20029 127 20030
spec 20003 112 20031
spec 19977 17 20032
spec 19938 1022 20033
spec 19914 5 20034
spec 19891 1 20035
mp 19881 20036 2565
mp 18627 20037 2565
mp 277 20038 2565
mp 19579 19880 20039
mp 19776 19830 20040
intro 20041
imp 2248 3080
imp 121 20043
spec 210 5 2565
spec 20044 597 20045
= 740 6
imp 20047 89
all 20048
imp 20049 89
imp 20050 121
spec 349 5 2565
spec 20051 597 20052
mp 18627 20053 2565
mp 3739 20046 20054
mp 19761 20055 2565
mp 1116 20042 20056
mp 296 2565 20057
intro 20058
* 6 17
s 20060
+ 20061 1
s 6
* 20063 127
s 20064
= 20062 20065
imp 20066 89
all 20067
imp 20068 89
* 1 20065
+ 20070 20060
= 446 20071
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 20069 20076
imp 20077 89
subst 2207 5 597 2565 9003
+ 1189 1
* 1921 127
s 20081
= 20080 20082
imp 20083 89
all 20084
imp 20085 89
* 1 20082
+ 20087 1188
= 446 20088
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
imp 20086 20093
imp 20094 89
= 7 14530
imp 20096 89
all 20097
imp 20098 89
* 1 14530
+ 20100 5
= 127 20101
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 20099 20106
imp 20107 89
= 1023 14530
imp 20109 89
all 20110
imp 20111 89
+ 20100 597
= 127 20113
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
imp 20112 20118
imp 20119 89
= 2849 14556
imp 20121 89
all 20122
imp 20123 89
* 1 14556
+ 20125 765
= 446 20126
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
imp 20124 20131
imp 20132 89
= 7 14556
imp 20134 89
all 20135
imp 20136 89
+ 20125 5
= 446 20138
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
imp 20137 20143
imp 20144 89
imp 20145 8855
imp 20133 20146
= 169 10553
imp 20148 89
all 20149
imp 20150 89
* 1 10553
+ 20152 17
= 590 20153
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
imp 20151 20158
imp 20159 89
= 7 10553
imp 20161 89
all 20162
imp 20163 89
+ 20152 5
= 590 20165
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
imp 20164 20170
imp 20171 89
imp 20172 104
imp 20160 20173
all 20174
= 169 19832
imp 20176 89
all 20177
imp 20178 89
+ 19837 17
= 597 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 20179 20185
imp 20186 89
imp 19845 104
imp 20187 20188
all 20189
all 20190
= 765 540
imp 20192 89
all 20193
imp 20194 89
imp 20195 89
imp 538 20196
imp 20197 89
= 765 692
imp 20199 89
all 20200
imp 20201 89
imp 20202 89
imp 691 20203
imp 20204 89
imp 20205 104
imp 20198 20206
all 20207
all 20208
all 20209
spec 705 112 2565
spec 20210 17 20211
spec 20191 597 20212
spec 20175 590 20213
spec 20147 1 20214
* 1222 446
s 20216
= 1023 20217
imp 20218 89
all 20219
imp 20220 89
* 1 20217
+ 20222 597
= 590 20223
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 20221 20228
imp 20229 89
= 2849 1222
imp 20231 89
all 20232
imp 20233 89
= 2965 1187
imp 20235 89
all 20236
imp 20237 89
* 1187 590
s 20239
= 7 20240
imp 20241 89
all 20242
imp 20243 89
* 1 20240
+ 20245 5
= 597 20246
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
imp 20244 20251
imp 20252 89
imp 20253 20145
imp 20238 20254
spec 19819 597 2565
spec 20255 590 20256
spec 92 1022 2565
mp 20234 20257 20258
mp 20230 20259 2565
mp 20120 20215 20260
= 169 503
imp 20262 89
all 20263
imp 20264 89
* 1 503
+ 20266 17
= 446 20267
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
imp 20265 20272
imp 20273 89
subst 20274 5 597 2565 2565
mp 20108 20261 20275
subst 20095 590 1 20276 2565
subst 20078 597 5 20079 20277
mp 296 2565 20278
intro 20279
mp 19761 20059 20280
intro 20281
dne 20282
intro 20283
intro 20284
gen 20285
gen 20286
mp 18630 2565 20287
mp 19554 20288 2565
intro 20289
mp 19557 19759 20290
intro 20291
mp 19560 19721 20292
intro 20293
mp 19719 19720 20294
intro 20295
intro 20296
mp 19583 2565 2565
intro 20298
intro 20299
mp 19585 2565 20300
intro 20301
dne 20302
mp 19583 20297 20303
intro 20304
mp 19554 2565 2565
intro 20306
intro 20307
mp 19585 2565 20308
intro 20309
dne 20310
mp 19554 20305 20311
intro 20312
mp 19586 20313 2565
mp 19685 2565 20314
intro 20315
gen 20316
mp 19588 2565 20317
intro 20318
dne 20319
mp 19658 2565 20320
intro 20321
gen 20322
mp 19591 19631 20323
intro 20324
dne 20325
intro 20326
mp 754 2565 2565
intro 20328
intro 20329
mp 837 2565 20330
intro 20331
dne 20332
mp 754 20327 20333
intro 20334
mp 835 2565 2565
intro 20336
intro 20337
mp 837 2565 20338
intro 20339
dne 20340
mp 835 20335 20341
intro 20342
mp 838 2565 2565
intro 20344
intro 20345
mp 840 2565 20346
intro 20347
dne 20348
mp 838 20343 20349
intro 20350
mp 840 2565 19299
intro 20352
dne 20353
mp 258 20351 20354
intro 20355
mp 841 20356 2565
mp 19566 2565 20357
intro 20358
gen 20359
mp 843 2565 20360
intro 20361
dne 20362
mp 19539 2565 20363
intro 20364
gen 20365
mp 846 2565 20366
intro 20367
dne 20368
intro 20369
gen 20370
gen 20371
mp 889 19512 20372
intro 20373
* 380 597
s 20375
= 7 20376
imp 20377 89
all 20378
imp 20379 89
* 1 20376
+ 20381 5
= 765 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20380 20387
imp 20388 89
imp 20389 89
all 20390
imp 807 89
all 20392
imp 20393 89
= 1036 270
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 268 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
all 20404
spec 417 590 2565
spec 20405 446 20406
spec 20394 5 20407
= 169 20376
imp 20409 89
all 20410
imp 20411 89
+ 20381 17
= 765 20413
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
imp 20412 20418
imp 20419 89
* 636 765
s 20421
= 7 20422
imp 20423 89
all 20424
imp 20425 89
* 1 20422
+ 20427 5
= 798 20428
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
imp 20426 20433
imp 20434 89
* 636 590
s 20436
= 169 20437
imp 20438 89
all 20439
imp 20440 89
* 1 20437
+ 20442 17
= 597 20443
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
imp 20441 20448
imp 20449 89
= 7 20437
imp 20451 89
all 20452
imp 20453 89
+ 20442 5
= 597 20455
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
imp 20454 20460
imp 20461 89
imp 20462 104
imp 20450 20463
* 638 597
s 20465
= 169 20466
imp 20467 89
all 20468
imp 20469 89
* 1 20466
+ 20471 17
= 765 20472
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
imp 20470 20477
imp 20478 89
= 7 20466
imp 20480 89
all 20481
imp 20482 89
+ 20471 5
= 765 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 20483 20489
imp 20490 89
imp 20491 104
imp 20479 20492
all 20493
* 380 765
s 20495
= 169 20496
imp 20497 89
all 20498
imp 20499 89
* 1 20496
+ 20501 17
= 798 20502
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 20500 20507
imp 20508 89
= 7 20496
imp 20510 89
all 20511
imp 20512 89
+ 20501 5
= 798 20514
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 20513 20519
imp 20520 89
imp 20521 104
imp 20509 20522
all 20523
all 20524
= 1036 540
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
imp 538 20530
imp 20531 89
= 1036 692
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
imp 691 20537
imp 20538 89
imp 20539 104
imp 20532 20540
all 20541
all 20542
all 20543
spec 705 446 2565
spec 20544 127 20545
spec 20525 17 20546
spec 20494 1 20547
spec 20464 5 20548
imp 20435 20462
imp 1732 20550
imp 758 19907
all 20552
spec 20553 17 2565
spec 20551 1 20554
mp 1911 20555 2565
mp 20389 20556 2565
mp 19024 20549 20557
mp 19192 20558 2565
subst 20435 1 5 20559 2565
mp 20420 2565 20560
intro 20561
gen 20562
mp 20391 20408 20563
intro 20564
dne 20565
intro 20566
intro 20567
intro 20568
gen 20569
gen 20570
gen 20571
gen 20572
gen 20573
gen 20574
gen 20575
mp 832 20374 20576
intro 20577
imp 445 365
imp 326 20579
all 20580
= 2347 5
imp 20582 89
all 20583
imp 20584 89
imp 20585 89
imp 20581 20586
imp 20587 89
imp 20588 89
imp 326 20589
imp 20590 89
imp 20591 89
all 20592
= 6342 5
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 368 20598
imp 20599 89
imp 20600 89
imp 326 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
spec 378 113 2565
spec 20606 5 20607
imp 807 277
imp 948 20609
all 20610
all 20611
imp 20612 89
imp 1004 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
imp 774 725
imp 758 20622
all 20623
all 20624
imp 20625 89
all 20626
imp 2575 365
imp 326 20628
all 20629
imp 807 725
imp 948 20631
all 20632
all 20633
imp 20634 89
all 20635
imp 20636 89
imp 6427 20637
imp 20630 20638
imp 326 20639
imp 19906 725
imp 589 20641
all 20642
all 20643
imp 20644 89
all 20645
imp 20646 89
imp 3496 20647
imp 368 20648
imp 326 20649
all 20650
= 1179 599
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
imp 596 20656
imp 20657 89
imp 20658 725
imp 589 20659
all 20660
all 20661
imp 20662 89
all 20663
imp 20664 89
imp 19070 20665
imp 368 20666
imp 326 20667
all 20668
all 20669
spec 738 127 2565
spec 20670 112 20671
spec 20651 17 20672
spec 20640 1 20673
mp 326 20674 2565
mp 20581 20675 2565
= 2155 2346
imp 20677 89
all 20678
imp 20679 89
= 1030 1312
imp 20681 89
all 20682
imp 20683 89
imp 20597 6427
imp 20684 20685
spec 7956 5175 7958
spec 20686 1 20687
= 5175 5175
spec 20678 5 2565
refl 5175
law 20691
mp 20689 20690 20692
intro 20693
mp 20680 20688 20694
mp 20585 20695 2565
mp 2724 20676 20696
imp 19906 277
imp 1116 20698
all 20699
all 20700
imp 20701 89
imp 14216 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
= 637 19470
imp 20711 89
all 20712
imp 20713 89
* 1 19470
+ 20715 127
= 5 20716
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
imp 20714 20721
imp 20722 89
= 127 19572
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
imp 19570 20728
imp 20729 89
= 112 19572
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 19570 20735
imp 20736 89
imp 20730 20737
imp 948 20738
all 20739
all 20740
imp 20741 89
imp 20723 20742
imp 20743 89
imp 20744 89
all 20745
imp 2575 494
imp 326 20747
all 20748
imp 6302 575
imp 326 20750
all 20751
s 10004
= 169 20753
imp 20754 89
all 20755
imp 20756 89
* 1 20753
+ 20758 17
= 5 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
imp 20757 20764
imp 20765 89
= 446 599
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 596 20771
imp 20772 89
imp 20773 613
imp 1116 20774
all 20775
all 20776
imp 20777 89
imp 20766 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 361 20783
imp 20752 20784
imp 571 20785
imp 361 450
imp 326 20787
all 20788
= 5 19185
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
imp 19184 20794
imp 20795 89
= 590 767
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
imp 764 20801
imp 20802 89
= 112 767
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
imp 764 20808
imp 20809 89
imp 20803 20810
imp 589 20811
all 20812
all 20813
imp 20814 89
imp 20796 20815
imp 20816 89
imp 20817 89
all 20818
imp 20819 89
imp 445 20820
imp 20789 20821
imp 441 20822
all 20823
spec 629 1 2565
spec 628 5 20825
spec 20824 112 20826
spec 20786 17 20827
mp 322 20828 2565
mp 20749 20829 2565
= 6342 17
imp 20831 89
all 20832
imp 20833 89
= 113 1312
imp 20835 89
all 20836
imp 20837 89
= 128 6438
imp 20839 89
all 20840
imp 20841 89
imp 6542 710
imp 20842 20843
all 6419
spec 125 17 2565
spec 20845 2346 20846
spec 20844 5 20847
= 6565 2346
spec 20836 446 2565
spec 3271 446 3272
mp 20849 20850 20851
intro 20852
mp 20838 20848 20853
mp 20834 20854 2565
mp 117 20830 20855
= 2352 1470
imp 20857 89
all 20858
imp 20859 89
+ 1475 590
= 17 20861
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 20860 20866
imp 20867 89
imp 19929 277
imp 1465 20869
all 20870
all 20871
imp 20872 89
imp 20868 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
all 20879
imp 20880 89
spec 20879 1 2565
imp 807 20737
imp 948 20883
all 20884
all 20885
imp 20886 89
imp 20723 20887
imp 20888 89
spec 20705 17 2565
mp 20723 2565 2565
= 446 19838
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
imp 19836 20896
imp 20897 89
= 127 19838
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 19836 20903
imp 20904 89
imp 20898 20905
imp 8533 20906
= 446 767
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
imp 764 20912
imp 20913 89
imp 20803 20914
imp 1465 20915
all 20916
spec 20917 5 2565
spec 20907 1 20918
mp 948 20919 2565
* 380 798
s 20921
= 7 20922
imp 20923 89
all 20924
imp 20925 89
* 1 20922
+ 20927 5
= 1036 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20926 20933
imp 20934 89
imp 20935 20898
imp 8533 20936
imp 19929 20803
imp 1465 20938
all 20939
spec 20940 5 2565
spec 20937 1 20941
mp 948 20942 2565
mp 807 20943 2565
mp 20730 20920 20944
intro 20945
intro 20946
gen 20947
gen 20948
mp 20886 20891 20949
intro 20950
mp 20889 20890 20951
intro 20952
mp 20707 20882 20953
intro 20954
intro 20955
mp 20741 2565 2565
intro 20957
intro 20958
mp 20743 2565 20959
intro 20960
dne 20961
mp 20741 20956 20962
intro 20963
intro 20891
intro 20965
mp 20743 2565 20966
intro 20967
dne 20968
mp 20723 20964 20969
intro 20970
mp 20744 20971 2565
mp 20881 2565 20972
intro 20973
gen 20974
mp 20746 20856 20975
intro 20976
dne 20977
mp 20710 2565 20978
intro 20979
gen 20980
mp 20627 20697 20981
intro 20982
dne 20983
intro 20984
mp 20585 2565 2565
intro 20986
intro 20987
mp 20587 2565 20988
intro 20989
dne 20990
mp 20585 20985 20991
intro 20992
mp 20581 2565 2565
intro 20994
intro 20995
mp 20587 2565 20996
intro 20997
dne 20998
mp 20581 20993 20999
intro 21000
mp 20588 2565 2565
intro 21002
intro 21003
mp 20590 2565 21004
intro 21005
dne 21006
mp 20588 21001 21007
intro 21008
mp 326 2565 2565
intro 21010
intro 21011
mp 20590 2565 21012
intro 21013
dne 21014
mp 326 21009 21015
intro 21016
mp 20591 21017 2565
mp 20621 2565 21018
intro 21019
gen 21020
mp 20593 20608 21021
intro 21022
dne 21023
gen 21024
gen 21025
gen 21026
gen 21027
mp 791 20578 21028
intro 21029
imp 774 20737
imp 5169 21031
all 21032
all 21033
imp 21034 89
all 21035
imp 21036 89
imp 361 21037
all 21038
spec 21038 5 2565
spec 92 5 2565
mp 14168 21040 21041
intro 21042
= 169 636
imp 21044 89
all 21045
imp 21046 89
imp 21047 21031
all 21048
all 21049
imp 21050 89
all 21051
imp 21052 89
imp 501 21053
imp 21038 21054
all 21055
imp 262 726
all 21057
all 21058
imp 21059 89
all 21060
imp 21061 89
imp 17556 21062
ind 21038
= 0 270
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 268 21069
imp 21070 89
imp 19579 21071
imp 262 21072
all 21073
all 21074
spec 21060 0 2565
imp 97 3080
imp 17589 21077
spec 17938 0 17939
spec 21078 5 21079
mp 262 21080 2565
spec 97 5 2565
mp 17556 21081 21082
mp 14163 17933 21083
intro 21084
dne 21085
intro 21086
intro 21087
gen 21088
gen 21089
mp 21075 21076 21090
intro 21091
intro 21092
mp 21063 21064 21093
mp 361 2565 2565
= 169 638
imp 21096 89
all 21097
imp 21098 89
imp 807 613
imp 21099 21100
all 21101
all 21102
imp 21103 89
all 21104
imp 21105 89
imp 19845 89
all 21107
imp 774 89
all 21109
imp 21110 89
= 798 270
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
imp 268 21116
imp 21117 89
imp 21118 89
all 21119
imp 21120 89
all 21121
spec 417 446 2565
spec 21122 127 21123
spec 21111 5 21124
imp 19906 20810
imp 852 21126
all 21127
all 21128
imp 21129 89
all 21130
imp 21131 89
* 636 446
s 21133
= 169 21134
imp 21135 89
all 21136
imp 21137 89
* 1 21134
+ 21139 17
= 5 21140
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
imp 21138 21145
imp 21146 89
imp 20914 20810
imp 758 21148
all 21149
all 21150
imp 21151 89
imp 21147 21152
imp 21153 89
imp 21154 89
all 21155
= 59 590
imp 21157 89
all 21158
imp 21159 89
imp 2575 21160
imp 326 21161
all 21162
* 638 590
s 21164
= 169 21165
imp 21166 89
all 21167
imp 21168 89
* 1 21165
+ 21170 17
= 5 21171
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
imp 21169 21176
imp 21177 89
= 590 800
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 797 21183
imp 21184 89
= 112 800
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 797 21190
imp 21191 89
imp 21185 21192
imp 948 21193
all 21194
all 21195
imp 21196 89
imp 21178 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
imp 2575 21202
imp 21163 21203
imp 8298 21204
= 313 590
imp 21206 89
all 21207
imp 21208 89
= 59 597
imp 21210 89
all 21211
imp 21212 89
imp 361 21213
imp 326 21214
all 21215
= 5 20413
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
imp 20412 21221
imp 21222 89
= 597 19899
imp 21224 89
all 21225
imp 21226 89
imp 21227 89
imp 19897 21228
imp 21229 89
= 112 19899
imp 21231 89
all 21232
imp 21233 89
imp 21234 89
imp 19897 21235
imp 21236 89
imp 21230 21237
imp 589 21238
all 21239
all 21240
imp 21241 89
imp 21223 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 6302 21247
imp 21216 21248
imp 21209 21249
all 21250
= 765 599
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
imp 596 21256
imp 21257 89
imp 21258 613
imp 589 21259
all 21260
all 21261
imp 21262 89
imp 585 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
imp 361 21268
imp 578 21269
imp 571 21270
all 21271
all 21272
spec 629 5 2565
spec 21273 112 21274
spec 21251 17 21275
spec 21205 1 21276
mp 441 21277 2565
imp 5974 21160
imp 326 21279
spec 21280 1 2565
mp 326 21281 2565
imp 2724 108
imp 13106 21283
spec 125 1 2565
spec 124 112 21285
spec 21284 446 21286
mp 445 21287 2565
mp 2695 21288 2565
mp 6302 21282 21289
intro 21290
intro 21291
gen 21292
mp 453 21278 21293
imp 19070 108
imp 3739 21295
spec 124 590 21285
spec 21296 112 21297
* 636 597
s 21299
= 7 21300
imp 21301 89
all 21302
imp 21303 89
* 1 21300
+ 21305 5
= 765 21306
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 21304 21311
imp 21312 89
imp 21313 7270
= 8 798
imp 21315 89
all 21316
imp 21317 89
imp 807 21318
all 21319
= 8 1036
imp 21321 89
all 21322
imp 21323 89
imp 20401 21324
all 21325
all 21326
spec 634 590 2565
spec 21327 446 21328
spec 21320 17 21329
spec 21314 1 21330
mp 19845 21331 2565
mp 5974 21298 21332
mp 3862 21333 2565
mp 445 21294 21334
imp 19929 21192
imp 18541 21336
all 21337
all 21338
imp 21339 89
all 21340
imp 21341 89
spec 21340 1 2565
= 5 446
imp 21344 89
= 740 597
imp 21346 89
all 21347
imp 21348 89
= 590 20514
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
imp 20513 21354
imp 21355 89
= 127 20514
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
imp 20513 21361
imp 21362 89
imp 21356 21363
imp 21349 21364
= 446 19899
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
imp 19897 21370
imp 21371 89
imp 21230 21372
imp 1116 21373
all 21374
spec 21375 5 2565
spec 21365 1 21376
mp 758 21377 2565
* 380 1036
s 21379
= 7 21380
imp 21381 89
all 21382
imp 21383 89
* 1 21380
+ 21385 5
= 1179 21386
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
imp 21384 21391
imp 21392 89
imp 21393 21356
imp 21349 21394
imp 19953 21230
imp 1116 21396
all 21397
spec 21398 5 2565
spec 21395 1 21399
mp 758 21400 2565
mp 19906 21401 2565
mp 20914 21378 21402
intro 21403
spec 20044 446 20045
spec 20051 446 20052
mp 852 21406 2565
mp 2661 21405 21407
mp 21345 21408 2565
mp 758 21404 21409
mp 20810 2565 21410
intro 21411
* 6 765
s 21413
= 169 21414
imp 21415 89
all 21416
imp 21417 89
* 1 21414
+ 21419 17
= 127 21420
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
imp 21418 21425
imp 21426 89
subst 2207 5 446 2565 9003
* 848 798
s 21429
= 7 21430
imp 21431 89
all 21432
imp 21433 89
* 1 21430
+ 21435 5
= 1036 21436
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
imp 21434 21441
imp 21442 89
* 1022 765
s 21444
= 7 21445
imp 21446 89
all 21447
imp 21448 89
* 1 21445
+ 21450 5
= 127 21451
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 21449 21456
imp 21457 89
= 637 21430
imp 21459 89
all 21460
imp 21461 89
+ 21435 127
= 1036 21463
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
imp 21462 21468
imp 21469 89
* 1022 1036
s 21471
= 1046 21472
imp 21473 89
all 21474
imp 21475 89
* 1 21472
+ 21477 446
= 1179 21478
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
imp 21476 21483
imp 21484 89
= 7 21472
imp 21486 89
all 21487
imp 21488 89
+ 21477 5
= 1179 21490
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
imp 21489 21495
imp 21496 89
imp 21497 5087
imp 21485 21498
* 1222 1179
s 21500
= 169 21501
imp 21502 89
all 21503
imp 21504 89
* 1 21501
+ 21506 17
= 1084 21507
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
imp 21505 21512
imp 21513 89
= 7 21501
imp 21515 89
all 21516
imp 21517 89
+ 21506 5
= 1084 21519
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
imp 21518 21524
imp 21525 89
imp 21526 104
imp 21514 21527
all 21528
* 380 1084
s 21530
= 169 21531
imp 21532 89
all 21533
imp 21534 89
* 1 21531
+ 21536 17
= 1047 21537
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
imp 21535 21542
imp 21543 89
= 7 21531
imp 21545 89
all 21546
imp 21547 89
+ 21536 5
= 1047 21549
imp 21550 89
all 21551
imp 21552 89
imp 21553 89
imp 21548 21554
imp 21555 89
imp 21556 104
imp 21544 21557
all 21558
all 21559
= 1076 540
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
imp 538 21565
imp 21566 89
= 1076 692
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 691 21572
imp 21573 89
imp 21574 104
imp 21567 21575
all 21576
all 21577
all 21578
spec 705 798 2565
spec 21579 765 21580
spec 21560 446 21581
spec 21529 112 21582
spec 21499 1 21583
mp 21470 21584 2565
mp 21443 21585 2565
subst 21458 112 1 21586 2565
intro 21587
* 6 1036
s 21589
= 169 21590
imp 21591 89
all 21592
imp 21593 89
* 1 21590
+ 21595 17
= 1179 21596
imp 21597 89
all 21598
imp 21599 89
imp 21600 89
imp 21594 21601
imp 21602 89
subst 8343 446 5 21428 18323
subst 21603 5 446 21604 2565
mp 21443 21588 21605
subst 21427 446 5 21428 21606
mp 20810 2565 21607
intro 21608
mp 21345 21412 21609
intro 21610
dne 21611
intro 21612
intro 21613
gen 21614
gen 21615
mp 21129 21343 21616
intro 21617
intro 21618
mp 21151 2565 2565
intro 21620
intro 21621
mp 21153 2565 21622
intro 21623
dne 21624
mp 21151 21619 21625
intro 21626
mp 21147 2565 2565
intro 21628
intro 21629
mp 21153 2565 21630
intro 21631
dne 21632
mp 21147 21627 21633
intro 21634
mp 21154 21635 2565
mp 21342 2565 21636
intro 21637
gen 21638
mp 21156 21335 21639
intro 21640
dne 21641
mp 21132 2565 21642
intro 21643
gen 21644
mp 21108 21125 21645
intro 21646
dne 21647
mp 21106 2565 21648
intro 21649
gen 21650
mp 21036 21095 21651
intro 21652
dne 21653
intro 21654
= 25 168
imp 21656 89
all 21657
imp 21658 89
imp 186 108
imp 21659 21660
spec 124 193 21285
spec 21661 17 21662
spec 102 1 2565
mp 102 21663 21664
mp 501 21665 2565
mp 361 21655 21666
intro 21667
intro 21668
gen 21669
mp 21056 21094 21670
mp 21039 21043 21671
intro 21672
intro 21673
intro 21674
gen 21675
gen 21676
gen 21677
gen 21678
mp 739 21030 21679
intro 21680
+ 548 5
= 21682 446
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
imp 691 21687
imp 21688 89
+ 548 17
= 21690 446
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 538 21695
imp 21696 89
= 740 21134
imp 21698 89
all 21699
imp 21700 89
* 21134 1
+ 21702 112
= 21703 590
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21701 21708
imp 21709 89
= 7 21134
imp 21711 89
all 21712
imp 21713 89
+ 21702 5
= 21715 590
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
imp 21714 21720
imp 21721 89
imp 21722 2247
imp 21710 21723
* 21165 1
+ 21725 17
= 21726 597
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
imp 21169 21731
imp 21732 89
= 7 21165
imp 21734 89
all 21735
imp 21736 89
+ 21725 5
= 21738 597
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 21737 21743
imp 21744 89
imp 21745 104
imp 21733 21746
all 21747
= 662 765
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
imp 661 21753
imp 21754 89
= 386 765
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
imp 384 21760
imp 21761 89
imp 21762 104
imp 21755 21763
all 21764
all 21765
spec 681 127 2565
spec 21766 263 21767
spec 21748 5 21768
spec 21724 1 21769
+ 21139 5
= 590 21771
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 21714 21776
imp 21777 89
imp 21778 21722
* 592 1
+ 21780 5
= 21781 597
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
imp 596 21786
imp 21787 89
imp 606 21788
all 21789
= 765 270
imp 21791 89
all 21792
imp 21793 89
imp 21794 89
imp 268 21795
imp 21796 89
= 400 765
imp 21798 89
all 21799
imp 21800 89
imp 21801 89
imp 268 21802
imp 21803 89
imp 21797 21804
all 21805
all 21806
spec 686 127 2565
spec 21807 112 21808
spec 21790 17 21809
spec 21779 5 21810
mp 547 21811 2565
mp 21697 21770 21812
spec 21779 1 21810
mp 699 21814 2565
mp 21689 21813 21815
intro 21816
intro 21817
gen 21818
gen 21819
gen 21820
gen 21821
gen 21822
mp 706 21681 21823
intro 21824
mp 268 2565 2565
intro 21826
intro 21827
mp 276 2565 21828
intro 21829
dne 21830
mp 268 2565 21831
mp 274 2565 2565
intro 21833
intro 21834
mp 276 2565 21835
intro 21836
dne 21837
spec 21692 1 2565
* 506 5
+ 21840 17
= 21841 1
subst 8314 127 270 2565 8858
= 21841 42
= 548 539
spec 66 264 2565
spec 21845 1 21846
refl 400
law 21848
subst 21844 399 269 21847 21849
subst 21842 270 127 21843 21850
mp 401 21839 21851
intro 21852
mp 21694 2565 21853
intro 21854
gen 21855
mp 273 21838 21856
intro 21857
dne 21858
mp 404 21832 21859
intro 21860
intro 21861
gen 21862
gen 21863
gen 21864
gen 21865
mp 687 21825 21866
intro 21867
imp 648 89
all 21869
+ 643 17
= 644 21871
= 7928 3270
imp 21873 17955
spec 8850 17 8851
spec 21874 643 21875
+ 15163 127
= 21877 1
+ 14526 112
+ 15163 112
= 21879 21880
imp 361 2247
imp 121 21882
spec 214 5 2565
spec 21883 1 21884
= 740 638
imp 21886 89
all 21887
imp 21888 89
+ 952 112
= 21890 590
+ 14526 127
= 21892 590
imp 21893 204
imp 21891 21894
imp 13336 21895
+ 1120 127
= 21897 597
+ 15547 446
= 21899 597
imp 21900 204
imp 21898 21901
imp 13434 21902
all 21903
= 2352 1222
imp 21905 89
all 21906
imp 21907 89
+ 1469 446
= 21909 765
+ 15384 17
= 21911 765
imp 21912 204
imp 21910 21913
imp 21908 21914
all 21915
all 21916
+ 1223 112
= 21918 798
* 1222 1
+ 21920 17
= 21921 798
imp 21922 204
imp 21919 21923
imp 13750 21924
all 21925
all 21926
all 21927
all 8781
spec 656 446 2565
spec 21929 127 21930
spec 21928 17 21931
spec 21917 112 21932
spec 21904 1 21933
spec 21896 5 21934
mp 21889 21935 2565
mp 648 21936 2565
mp 645 21937 2565
mp 108 21885 21938
= 21877 590
= 21879 590
imp 21941 361
imp 21940 21942
imp 9467 21943
+ 1120 446
= 21945 597
+ 15547 127
= 21947 597
imp 21948 204
imp 21946 21949
imp 9531 21950
all 21951
+ 1469 590
= 21953 765
imp 21954 21913
imp 13679 21955
all 21956
all 21957
spec 21928 112 21931
spec 21958 17 21959
spec 21952 5 21960
spec 21944 1 21961
mp 642 21962 2565
mp 645 21963 2565
mp 648 21964 2565
mp 204 21939 21965
subst 2207 5 1 21966 9003
subst 9010 1 5 21967 9012
refl 21871
law 21969
subst 21881 5 1 21968 21970
= 1 21890
refl 647
law 21973
subst 21972 647 446 2565 21974
subst 7929 647 21871 21971 21975
subst 21878 446 21871 21976 2565
mp 21872 21876 21977
mp 13604 2565 21978
intro 21979
gen 21980
mp 21870 2565 21981
intro 21982
dne 21983
mp 37 2565 21984
intro 21985
gen 21986
mp 665 2565 21987
intro 21988
dne 21989
intro 21990
mp 673 2565 2565
intro 21992
intro 21993
mp 675 2565 21994
intro 21995
dne 21996
mp 673 21991 21997
intro 21998
mp 384 2565 2565
intro 22000
intro 22001
mp 675 2565 22002
intro 22003
dne 22004
mp 384 21999 22005
intro 22006
mp 676 22007 2565
intro 22008
mp 666 2565 2565
intro 22010
intro 22011
mp 668 2565 22012
intro 22013
dne 22014
mp 666 22009 22015
intro 22016
intro 9141
intro 22018
mp 668 2565 22019
intro 22020
dne 22021
mp 661 22017 22022
intro 22023
mp 669 22024 2565
intro 22025
intro 22026
gen 22027
gen 22028
gen 22029
gen 22030
mp 682 21868 22031
intro 22032
s 21877
+ 22034 1
= 22035 21877
imp 22036 89
all 22037
imp 22038 89
spec 181 644 2565
+ 21890 1
= 22041 21877
imp 22042 89
all 22043
imp 22044 89
= 22035 21890
imp 22046 89
all 22047
imp 22048 89
+ 15166 446
s 22050
+ 22051 1
+ 12775 127
= 22052 22053
imp 22054 89
all 22055
imp 22056 89
+ 22053 1
= 22058 5
imp 22059 89
all 22060
imp 22061 89
= 22052 5
imp 22063 89
all 22064
imp 22065 89
imp 22062 22066
imp 22057 22067
* 1022 127
+ 22069 590
s 22070
+ 22071 1
= 22072 17
imp 22073 89
all 22074
imp 22075 89
= 22072 5
imp 22077 89
all 22078
imp 22079 89
imp 108 22080
imp 22076 22081
all 22082
s 644
spec 125 22084 2565
spec 22083 647 22085
spec 22068 644 22086
+ 15163 638
+ 22088 1
= 22089 21890
imp 22090 89
all 22091
imp 22092 89
= 22035 22088
imp 22094 89
all 22095
imp 22096 89
+ 15166 848
= 22052 22098
imp 22099 89
all 22100
imp 22101 89
+ 22098 1
= 22103 5
imp 22104 89
all 22105
imp 22106 89
imp 22107 22066
imp 22102 22108
+ 643 636
spec 22083 22110 22085
spec 22109 647 22111
+ 15163 636
+ 22113 1
= 22114 22088
imp 22115 89
all 22116
imp 22117 89
= 22035 22113
imp 22119 89
all 22120
imp 22121 89
+ 15166 638
= 22052 22123
imp 22124 89
all 22125
imp 22126 89
+ 22123 1
= 22128 5
imp 22129 89
all 22130
imp 22131 89
imp 22132 22066
imp 22127 22133
+ 643 380
spec 22083 22135 22085
spec 22134 22110 22136
= 22084 22135
= 22034 1
imp 22139 22066
spec 110 22084 2565
spec 22140 22135 22141
= 1 22113
addS 643 112
law 22144
refl 22135
law 22146
subst 22143 22135 22084 22145 22147
mp 22138 22142 22148
mp 22122 22137 22149
+ 15163 1
= 22151 15163
imp 22152 89
all 22153
imp 22154 89
+ 15166 1
= 22156 15166
imp 22157 89
all 22158
imp 22159 89
+ 15166 5
= 22128 22161
imp 22162 89
all 22163
imp 22164 89
imp 2570 22165
imp 22160 22166
+ 22069 1
= 22168 22069
imp 22169 89
all 22170
imp 22171 89
+ 22069 17
+ 22173 1
+ 22069 5
= 22174 22175
imp 22176 89
all 22177
imp 22178 89
imp 108 22179
imp 22172 22180
all 22181
+ 20216 1
= 22183 112
imp 22184 89
all 22185
imp 22186 89
+ 20216 17
+ 22188 1
= 22189 135
imp 22190 89
all 22191
imp 22192 89
imp 108 22193
imp 22187 22194
all 22195
all 22196
spec 144 643 2565
spec 22197 643 22198
spec 22182 380 22199
spec 22167 636 22200
spec 92 643 2565
mp 22155 22201 22202
mp 642 22203 2565
mp 22118 22150 22204
mp 22097 22112 22205
+ 952 1
= 22207 21890
imp 22208 89
all 22209
imp 22210 89
= 22089 952
imp 22212 89
all 22213
imp 22214 89
= 22103 12775
imp 22216 89
all 22217
imp 22218 89
= 12776 5
imp 22220 89
all 22221
imp 22222 89
imp 22223 22107
imp 22219 22224
+ 22069 1022
+ 22226 1
= 22227 17
imp 22228 89
all 22229
imp 22230 89
= 22227 5
imp 22232 89
all 22233
imp 22234 89
imp 108 22235
imp 22231 22236
all 22237
spec 125 22110 2565
spec 22238 646 22239
spec 22225 647 22240
* 638 168
+ 22242 1
= 22243 952
imp 22244 89
all 22245
imp 22246 89
= 22089 22242
imp 22248 89
all 22249
imp 22250 89
* 848 380
= 22103 22252
imp 22253 89
all 22254
imp 22255 89
+ 22252 1
= 22257 5
imp 22258 89
all 22259
imp 22260 89
imp 22261 22107
imp 22256 22262
* 636 6
spec 22238 22264 22239
spec 22263 646 22265
= 22110 22264
= 22088 1
imp 22268 22107
spec 110 22110 2565
spec 22269 22264 22270
= 1 22242
mulS 636 5
law 22273
refl 22264
law 22275
subst 22272 22264 22110 22274 22276
mp 22267 22271 22277
mp 22251 22266 22278
= 22257 1120
imp 22280 89
all 22281
imp 22282 89
imp 3080 22283
imp 19225 22284
= 1023 1022
imp 22286 89
all 22287
imp 22288 89
= 12784 1469
imp 22290 89
all 22291
imp 22292 89
imp 108 22293
imp 22289 22294
all 22295
* 1222 17
+ 22297 1
= 22298 148
imp 22299 89
all 22300
imp 22301 89
imp 108 22302
imp 2920 22303
all 22304
all 22305
spec 157 636 2565
spec 22306 636 22307
spec 22296 6 22308
spec 22285 1 22309
mp 7401 22310 7445
mp 186 22311 2565
mp 22247 22279 22312
mp 22215 22241 22313
= 647 647
spec 22209 17 2565
mp 22315 22316 21974
intro 22317
mp 22211 22314 22318
mp 22093 22206 22319
mp 22049 22087 22320
= 647 644
= 21890 1
imp 22323 22062
spec 110 647 2565
spec 22324 644 22325
= 1 21877
refl 644
law 22328
subst 22327 644 446 2565 22329
subst 22323 446 644 22330 2565
mp 22322 22326 22331
mp 22045 22321 22332
mp 22039 22040 22333
intro 22334
imp 204 89
spec 236 1 2565
spec 235 5 22337
mp 22336 22338 2565
mp 186 22335 22339
intro 22340
dne 22341
intro 22342
intro 22343
intro 22344
gen 22345
gen 22346
gen 22347
gen 22348
gen 22349
gen 22350
mp 657 22033 22351
intro 22352
+ 5 269
= 22354 127
spec 13104 269 2565
* 5 506
+ 17 22357
= 22358 1
spec 5245 269 5246
subst 22359 270 127 21843 22360
mp 22355 22356 22361
intro 22362
mp 13106 2565 22363
intro 22364
gen 22365
mp 273 21838 22366
intro 22367
dne 22368
intro 22369
gen 22370
gen 22371
gen 22372
gen 22373
mp 635 22353 22374
intro 22375
s 8805
* 22377 1
* 21134 17
s 22379
= 22378 22380
imp 22381 89
all 22382
imp 22383 89
imp 2263 22384
all 22385
imp 22386 89
all 22387
imp 204 450
imp 326 22389
all 22390
* 6 590
s 22392
* 22393 1
* 19832 17
s 22395
= 22394 22396
imp 22397 89
all 22398
imp 22399 89
imp 501 22400
all 22401
imp 22402 89
all 22403
imp 22404 89
imp 22391 22405
imp 441 22406
spec 520 17 2565
spec 22407 5 22408
mp 571 22409 2565
mp 578 22410 2565
+ 21139 112
= 5 22412
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
imp 21701 22417
imp 22418 89
imp 774 20810
imp 758 22420
all 22421
all 22422
imp 22423 89
imp 22419 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
s 21840
* 505 446
+ 22431 17
* 22430 22432
+ 446 22433
= 22434 540
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
imp 538 22439
imp 22440 89
* 21165 112
s 22442
* 21164 597
+ 22444 127
* 22443 22445
+ 597 22446
= 22447 599
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 596 22452
imp 22453 89
imp 606 22454
imp 589 22455
all 22456
all 22457
imp 22458 89
imp 22441 22459
imp 22460 89
s 399
* 263 127
+ 22463 5
* 22462 22464
+ 127 22465
spec 22427 22466 2565
= 25 505
imp 22468 89
all 22469
imp 22470 89
imp 121 20050
spec 175 5 2565
spec 22472 263 22473
= 128 505
imp 22475 89
all 22476
imp 22477 89
imp 2724 121
imp 2468 22479
imp 108 710
imp 2583 22481
all 22482
spec 125 5 2565
spec 22483 112 22484
spec 22480 263 22485
mp 2531 22486 2565
+ 8153 1
= 22488 505
imp 22489 89
all 22490
imp 22491 89
= 128 8153
imp 22493 89
all 22494
imp 22495 89
* 51 446
= 2155 22497
imp 22498 89
all 22499
imp 22500 89
+ 22497 1
= 22502 5
imp 22503 89
all 22504
imp 22505 89
imp 22506 2724
imp 22501 22507
spec 6430 3321 6431
spec 22508 263 22509
= 112 3321
imp 5087 2724
spec 110 112 2565
spec 22512 3321 22513
= 1 8153
refl 3321
law 22516
subst 22515 3321 112 8159 22517
mp 22511 22514 22518
mp 22496 22510 22519
= 22502 643
imp 22521 89
all 22522
imp 22523 89
imp 2724 22524
imp 8696 22525
+ 3319 1
= 22527 952
imp 22528 89
all 22529
imp 22530 89
imp 108 22531
imp 7405 22532
all 22533
= 22527 148
imp 22535 89
all 22536
imp 22537 89
imp 108 22538
imp 571 22539
all 22540
all 22541
spec 157 51 2565
spec 22542 168 22543
spec 22534 112 22544
spec 22526 112 22545
mp 8692 22546 18841
spec 92 112 2565
mp 7862 22547 22548
mp 22492 22520 22549
mp 22478 22487 22550
mp 22471 22474 22551
mp 538 2565 22552
* 1 22464
+ 22554 127
* 22555 264
+ 22556 5
= 22466 22557
spec 22436 22555 2565
s 548
* 22560 22432
+ 446 22561
* 1 22432
+ 22563 446
* 22564 506
+ 22565 17
= 22562 22566
s 21702
* 21133 590
+ 22569 5
* 22568 22570
+ 590 22571
* 1 22570
+ 22573 590
* 22574 21134
+ 22575 5
= 22572 22576
all 22577
s 21725
* 21164 17
+ 22580 5
* 22579 22581
+ 17 22582
* 1 22581
+ 22584 17
* 22585 21165
+ 22586 5
= 22583 22587
all 22588
all 22589
spec 533 263 2565
spec 22590 127 22591
spec 22578 5 22592
spec 22567 1 22593
mp 22558 22559 22594
intro 22595
mp 22438 22553 22596
intro 22597
mp 22441 2565 22598
= 21780 22446
imp 22600 89
all 22601
imp 22602 89
* 20376 1
= 22604 5
imp 22605 89
all 22606
imp 22607 89
= 3461 20413
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
imp 20412 22613
imp 22614 89
imp 22608 22615
imp 20420 22616
+ 22569 112
* 22380 22618
= 169 20422
imp 22620 89
all 22621
imp 22622 89
+ 20427 17
= 798 22624
imp 22625 89
all 22626
imp 22627 89
imp 22628 89
imp 22623 22629
imp 22630 89
* 20422 1
= 22632 5
imp 22633 89
all 22634
imp 22635 89
+ 798 5
= 22637 22624
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 22623 22642
imp 22643 89
imp 22636 22644
imp 22631 22645
all 22646
= 169 20922
imp 22648 89
all 22649
imp 22650 89
+ 20927 17
= 1036 22652
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
imp 22651 22657
imp 22658 89
* 20922 1
= 22660 5
imp 22661 89
all 22662
imp 22663 89
+ 1036 5
= 22665 22652
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 22651 22670
imp 22671 89
imp 22664 22672
imp 22659 22673
all 22674
all 22675
= 1179 540
imp 22677 89
all 22678
imp 22679 89
imp 22680 89
imp 538 22681
imp 22682 89
+ 1179 5
= 22684 540
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 538 22689
imp 22690 89
imp 552 22691
imp 22683 22692
all 22693
all 22694
all 22695
spec 566 590 2565
spec 22696 446 22697
spec 22676 5 22698
spec 22647 1 22699
spec 22617 22619 22700
mp 606 22701 2565
= 21780 22443
imp 22703 89
all 22704
imp 22705 89
* 848 597
s 22707
* 22708 127
s 22709
= 22604 22710
imp 22711 89
all 22712
imp 22713 89
* 22710 5
= 22604 22715
imp 22716 89
all 22717
imp 22718 89
imp 22714 22719
= 22632 17
imp 22721 89
all 22722
imp 22723 89
= 22632 69
imp 22725 89
all 22726
imp 22727 89
imp 22724 22728
all 22729
spec 346 22377 2565
spec 22730 22380 22731
spec 22720 22618 22732
* 6 597
s 22734
* 22735 1
= 22736 22710
imp 22737 89
all 22738
imp 22739 89
imp 8302 22740
spec 22741 5 2565
mp 589 22742 2565
mp 22706 22733 22743
mp 22603 22702 22744
intro 22745
intro 22746
gen 22747
gen 22748
mp 22458 22599 22749
intro 22750
mp 22461 22467 22751
intro 22752
mp 22429 2565 22753
intro 22754
gen 22755
mp 22388 22411 22756
intro 22757
dne 22758
intro 22759
intro 22760
intro 22761
gen 22762
gen 22763
gen 22764
gen 22765
mp 630 22376 22766
intro 22767
mp 538 2565 2565
intro 22769
intro 22770
mp 546 2565 22771
intro 22772
dne 22773
mp 538 2565 22774
mp 544 2565 2565
intro 22776
intro 22777
mp 546 2565 22778
intro 22779
dne 22780
= 5488 22412
imp 22782 89
all 22783
imp 22784 89
= 21702 17
imp 22786 89
all 22787
+ 21170 127
= 1639 22789
imp 22790 89
all 22791
imp 22792 89
* 8 21134
+ 22794 112
= 5488 22795
spec 22791 8 2565
* 18 21165
+ 22798 127
= 3270 22799
* 5 21134
+ 22801 112
subst 18152 590 22802 2565 18260
* 17 21165
+ 22804 127
+ 22805 1
= 22806 22799
* 21165 5
= 1 22808
refl 21702
law 22810
subst 22809 21702 17 2565 22811
subst 2188 17 21702 22812 3844
+ 22805 22808
= 22814 1
* 1 15803
+ 10170 112
+ 15804 22817
+ 5 22818
+ 8911 22819
+ 22816 22820
+ 1 22821
= 1 22799
= 22799 1
+ 15804 10170
+ 5 22825
+ 8911 22826
+ 22816 22827
+ 1 22828
+ 22829 112
+ 15824 10172
+ 17 22831
+ 12207 22832
+ 16973 22833
+ 5 22834
+ 22835 127
= 22836 1
+ 22828 112
+ 1 22838
+ 22834 127
+ 5 22840
= 22841 8
= 22840 1
+ 22827 112
+ 22816 22844
+ 22833 127
+ 16973 22846
+ 16973 1
= 22847 22848
= 22846 1
+ 22826 112
+ 8911 22851
+ 22832 127
+ 12207 22853
+ 12207 1
= 22854 22855
= 22853 1
+ 22825 112
+ 5 22858
+ 22831 127
+ 17 22860
= 22861 25
+ 22831 1
+ 10172 1
+ 15824 22864
= 22863 22865
+ 15955 5
+ 22867 1
+ 15955 8
= 22868 22869
all 22870
spec 23 15804 2565
spec 22871 10170 22872
spec 22866 112 22873
refl 22859
law 22875
subst 22862 22858 22818 22874 22876
+ 22832 1
+ 17 22863
= 22878 22879
spec 9841 22825 9842
spec 22880 112 22881
subst 22857 22859 22819 22877 22882
refl 22852
law 22884
subst 22856 22851 22819 22883 22885
+ 22833 1
+ 12207 22878
= 22887 22888
+ 10116 5
+ 22890 1
+ 10116 8
= 22891 22892
all 22893
spec 23 8911 2565
spec 22894 22826 22895
spec 22889 112 22896
subst 22850 22852 22820 22886 22897
refl 22845
law 22899
subst 22849 22844 22820 22898 22900
+ 22834 1
+ 16973 22887
= 22902 22903
+ 16980 5
+ 22905 1
+ 16980 8
= 22906 22907
all 22908
spec 23 22816 2565
spec 22909 22827 22910
spec 22904 112 22911
subst 22843 22845 22821 22901 22912
refl 22839
law 22914
subst 22842 22838 22821 22913 22915
+ 22835 1
+ 5 22902
= 22917 22918
spec 22 22828 9364
spec 22919 112 22920
subst 22837 22839 22822 22916 22921
= 22799 7928
= 22798 1
+ 15803 446
+ 51 22925
* 13 22926
+ 15795 590
+ 51 22928
* 9826 22929
= 22930 1
+ 22816 8911
+ 1 22932
+ 22933 22826
+ 16973 12207
+ 5 22935
+ 22936 22832
= 22937 1
+ 22932 22826
+ 1 22939
+ 22935 22832
+ 5 22941
= 22942 8
+ 22935 1
+ 16973 22855
= 22944 22945
spec 22909 8911 22910
spec 22946 22826 22947
refl 22940
law 22949
subst 22943 22939 22828 22948 22950
+ 22936 1
+ 5 22944
= 22952 22953
spec 22 22932 9364
spec 22954 22826 22955
subst 22938 22940 22829 22951 22956
* 1 22926
* 5 22926
+ 22958 22959
* 5 22929
* 17 22929
+ 22961 22962
= 22963 1
+ 22933 22959
+ 22936 22962
= 22966 22952
= 22962 1
* 5 22925
+ 9859 22969
* 17 22928
+ 5213 22971
= 22972 1
+ 5 22969
+ 17 22971
= 22975 25
+ 15795 1
* 17 22977
+ 15824 70
= 22978 22979
spec 9874 15803 9875
spec 22980 446 22981
refl 22974
law 22983
subst 22976 22969 22825 22982 22984
+ 1 22971
= 22972 22986
refl 22970
law 22988
subst 22987 9859 5 9864 22989
subst 22973 22974 22826 22985 22990
spec 9870 22925 9876
subst 22968 22970 22826 22991 22992
refl 22965
law 22994
subst 22967 22959 22826 22993 22995
+ 1 22962
= 22963 22997
= 22961 1
* 1 22925
+ 52 23000
* 5 22928
+ 9859 23002
= 23003 1
+ 1 23000
+ 5 23002
= 23006 8
* 5 22977
+ 16973 59
= 23008 23009
spec 74 1 2565
spec 73 15803 23011
spec 23010 446 23012
refl 23005
law 23014
subst 23007 23000 22932 23013 23015
+ 1 23002
= 23003 23017
refl 23001
law 23019
subst 23018 52 1 14422 23020
subst 23004 23005 22933 23016 23021
* 5 313
+ 9859 59
= 23023 23024
spec 73 51 23011
spec 23025 22925 23026
subst 22999 23001 22933 23022 23027
refl 22960
law 23029
subst 22998 22958 22933 23028 23030
subst 22964 22965 22934 22996 23031
* 9826 1
+ 59 70
= 23033 23034
spec 79 5 9324
spec 23035 22926 23036
subst 22931 22960 22934 23032 23037
subst 22931 22934 22829 22957 23038
* 13 21134
* 9826 21165
= 23041 23033
= 21165 1
+ 22925 51
+ 22928 51
= 23045 1
+ 15803 6573
+ 15795 313
+ 51 22977
= 23048 23049
+ 15826 8
+ 15826 1
+ 5 23052
= 23051 23053
all 23054
spec 34 15803 2565
spec 23055 51 23056
spec 23050 446 23057
+ 15803 6576
+ 15795 6578
= 23060 22977
refl 23059
law 23062
subst 23061 6576 6573 6581 23063
+ 22928 1
+ 15795 1030
= 23065 23066
+ 15826 5
+ 23068 1
= 23069 23051
all 23070
spec 23 15803 2565
spec 23071 446 23072
spec 23067 51 23073
subst 23046 23059 23047 23064 23074
subst 23046 23047 22926 23058 23075
s 22925
= 1 23045
+ 22925 0
s 23079
+ 22928 0
s 23081
= 23082 193
add0 22925
law 23084
refl 23080
law 23086
subst 23083 23079 22925 23085 23087
addS 22925 0
law 23089
subst 23046 23080 23077 23088 23090
refl 23044
law 23092
subst 23078 23044 23077 23091 23093
= 21165 193
= 21164 1
* 7970 446
* 6573 590
= 23098 1
+ 446 15803
spec 4667 15803 4668
+ 22497 15803
+ 12320 15795
+ 1 15795
= 23103 23104
spec 56 446 2565
refl 23102
law 23107
subst 23105 22497 446 23106 23108
= 16928 16930
spec 3364 127 3365
spec 23110 446 23111
subst 23099 23102 23100 23109 23112
subst 23099 23100 22925 23101 23113
= 21164 10146
refl 21133
law 23116
subst 23115 636 7970 7998 23117
subst 23096 23097 22925 23114 23118
refl 21134
law 23120
subst 23095 21133 22925 23119 23121
subst 23043 23077 23044 23094 23122
subst 23043 23044 22926 23076 23123
refl 23040
law 23125
subst 23042 21134 22926 23124 23126
= 22798 21170
spec 5245 1 5246
refl 22794
law 23130
subst 23128 8 13 23129 23131
subst 22924 23040 22927 23127 23132
subst 22924 22927 22829 23039 23133
refl 22795
law 23135
subst 22923 22794 22829 23134 23136
subst 22824 22830 22822 22922 23137
subst 22823 22795 22822 23138 23136
+ 22819 22933
+ 10172 127
+ 15824 23141
+ 17 23142
+ 23143 22936
= 23144 1
+ 8911 22818
+ 22816 23146
+ 1 23147
+ 5 23148
+ 12207 23142
+ 16973 23150
+ 5 23151
+ 17 23152
= 23153 1
+ 5 23147
+ 1 23155
+ 17 23151
+ 5 23157
= 23158 8
= 23157 1
+ 5 23146
+ 22816 23161
+ 17 23150
+ 16973 23163
= 23164 22848
+ 17 22855
+ 12207 25
= 23166 23167
+ 5 113
= 9839 23169
all 23170
spec 34 5 2565
spec 23171 8911 23172
spec 23168 22818 23173
refl 23162
law 23175
subst 23165 23161 22820 23174 23176
+ 17 22848
+ 16973 25
= 23178 23179
spec 23171 22816 23172
spec 23180 23146 23181
subst 23160 23162 22821 23177 23182
refl 23156
law 23184
subst 23159 23155 22821 23183 23185
spec 23171 1 23172
spec 32 23147 23187
subst 23154 23156 22822 23186 23188
+ 22818 22933
+ 5 23190
+ 23142 22936
+ 17 23192
= 23193 25
= 23192 1
+ 8911 22817
+ 22816 23196
+ 1 23197
+ 15804 23198
+ 12207 23141
+ 16973 23200
+ 5 23201
+ 15824 23202
= 23203 1
+ 15804 23197
+ 1 23205
+ 15824 23201
+ 5 23207
= 23208 8
= 23207 1
+ 15804 23196
+ 22816 23211
+ 15824 23200
+ 16973 23213
= 23214 22848
+ 15824 22855
+ 15824 1
+ 12207 23217
= 23216 23218
+ 15955 1
+ 5 23220
= 22869 23221
all 23222
spec 34 15804 2565
spec 23223 8911 23224
spec 23219 22817 23225
refl 23212
law 23227
subst 23215 23211 23146 23226 23228
+ 15824 22848
+ 16973 23217
= 23230 23231
spec 23223 22816 23224
spec 23232 23196 23233
subst 23210 23212 23147 23229 23234
refl 23206
law 23236
subst 23209 23205 23147 23235 23237
+ 15824 8
+ 5 23217
= 23239 23240
spec 23223 1 23224
spec 23241 23197 23242
subst 23204 23206 23148 23238 23243
+ 22817 22933
+ 15804 23245
+ 23141 22936
+ 15824 23247
= 23248 23217
= 23247 1
+ 8911 112
+ 22816 23251
+ 1 23252
+ 10170 23253
+ 12207 127
+ 16973 23255
+ 5 23256
+ 10172 23257
= 23258 1
+ 10170 23252
+ 1 23260
+ 10172 23256
+ 5 23262
= 23263 8
= 23262 1
+ 10170 23251
+ 22816 23266
+ 10172 23255
+ 16973 23268
= 23269 22848
+ 10172 22855
+ 12207 22864
= 23271 23272
+ 11992 8
+ 5 15281
= 23274 23275
all 23276
spec 34 10170 2565
spec 23277 8911 23278
spec 23273 112 23279
refl 23267
law 23281
subst 23270 23266 23196 23280 23282
+ 10172 22848
+ 16973 22864
= 23284 23285
spec 23277 22816 23278
spec 23286 23251 23287
subst 23265 23267 23197 23283 23288
refl 23261
law 23290
subst 23264 23260 23197 23289 23291
+ 10172 8
+ 5 22864
= 23293 23294
spec 23277 1 23278
spec 23295 23252 23296
subst 23259 23261 23198 23292 23297
+ 112 22933
+ 10170 23299
+ 127 22936
+ 10172 23301
= 23302 22864
= 23301 1
+ 112 22932
+ 1 23305
+ 127 22935
+ 5 23307
= 23308 8
= 23307 1
+ 112 8911
+ 22816 23311
+ 127 12207
+ 16973 23313
= 23314 22848
spec 9259 8911 9260
refl 23312
law 23317
subst 23315 23311 23251 23316 23318
+ 127 22848
+ 16973 128
= 23320 23321
+ 446 8
+ 5 2155
= 23323 23324
all 23325
spec 34 112 2565
spec 23326 22816 23327
spec 23322 8911 23328
subst 23310 23312 23252 23319 23329
refl 23306
law 23331
subst 23309 23305 23252 23330 23332
spec 23326 1 23327
spec 3246 22932 23334
subst 23304 23306 23253 23333 23335
refl 23300
law 23337
subst 23303 23299 23253 23336 23338
+ 23141 1
+ 10172 128
= 23340 23341
+ 11992 5
+ 23343 1
= 23344 23274
all 23345
spec 23 10170 2565
spec 23346 112 23347
spec 23342 22933 23348
subst 23250 23300 23254 23339 23349
subst 23250 23254 23198 23298 23350
refl 23246
law 23352
subst 23249 23245 23198 23351 23353
+ 23142 1
+ 15824 23340
= 23355 23356
spec 22871 22817 22872
spec 23357 22933 23358
subst 23195 23246 23199 23354 23359
subst 23195 23199 23148 23244 23360
refl 23191
law 23362
subst 23194 23190 23148 23361 23363
+ 23143 1
+ 17 23355
= 23365 23366
spec 9841 22818 9842
spec 23367 22933 23368
subst 23145 23191 23149 23364 23369
subst 23145 23149 22822 23189 23370
+ 22819 21702
+ 23143 22808
= 23373 23365
= 22808 1
* 22926 1
* 22929 5
= 23377 1
* 22925 1
+ 55 23379
* 22928 5
+ 244 23381
= 23382 1
+ 1 23379
+ 5 23381
= 23385 8
= 23381 1
* 15803 1
+ 23388 8316
* 15795 5
+ 23390 8517
= 23391 1
+ 22816 8316
+ 16973 8517
= 23394 22848
refl 23393
law 23396
subst 23395 8316 8911 16332 23397
= 23391 16937
= 23390 1
* 127 8911
* 446 12207
= 23402 1
* 4997 446
* 10170 1
* 5 8316
= 23405 23406
spec 85 127 4994
spec 23407 446 23408
* 5233 446
* 7417 590
= 23411 10146
= 8316 8911
spec 66 127 2565
spec 23413 1 23414
refl 23410
law 23416
subst 23412 5233 4997 23415 23417
= 1 23411
spec 16661 1 16662
spec 16280 446 23420
subst 23419 23410 23401 23421 23417
subst 23403 23410 23404 23418 23422
subst 23403 23404 22816 23409 23423
* 127 8316
* 446 8517
= 23426 8316
refl 23425
law 23428
subst 23427 8316 8911 16332 23429
spec 17140 1 17141
subst 23400 23425 23401 23430 23431
subst 23400 23401 22816 23424 23432
refl 23389
law 23434
subst 23399 23388 22816 23433 23435
subst 23392 23393 22932 23398 23436
* 22928 1
+ 17138 10131
= 23438 23439
* 23068 1
+ 17164 59
= 23441 23442
all 23443
spec 80 15803 2565
spec 23444 446 23445
spec 23440 1 23446
subst 23387 23389 22932 23437 23447
refl 23384
law 23449
subst 23386 23379 22932 23448 23450
+ 1 23381
= 23382 23452
refl 23380
law 23454
subst 23453 55 1 16939 23455
subst 23383 23384 22933 23451 23456
* 22929 1
+ 55 23438
= 23458 23459
spec 3364 22925 3365
spec 23460 1 23461
subst 23378 23380 22933 23457 23462
= 22808 64
subst 23464 21134 22926 23124 22811
subst 23375 23376 22933 23463 23465
refl 23372
law 23467
subst 23374 21702 22933 23466 23468
+ 1 22808
= 22814 23470
= 22805 1
= 22805 7928
= 22804 1
= 22804 70
refl 22801
law 23476
subst 23475 21134 22926 23124 23477
subst 23474 22959 22826 22993 23478
refl 22802
law 23480
subst 23473 22801 22826 23479 23481
subst 23472 22851 22819 22883 23482
+ 22802 21702
refl 23484
law 23485
subst 23471 22802 22819 23483 23486
subst 22815 23372 23140 23469 23487
subst 22815 23140 22822 23371 23488
subst 22815 22822 22795 23139 23489
subst 22807 21702 17 22813 23490
subst 22800 22802 590 22803 23491
mp 22796 22797 23492
intro 23493
mp 22793 2565 23494
intro 23495
gen 23496
mp 22788 2565 23497
intro 23498
dne 23499
mp 22785 2565 23500
intro 23501
gen 23502
mp 543 22781 23503
intro 23504
dne 23505
mp 557 22775 23506
intro 23507
intro 23508
intro 23509
gen 23510
gen 23511
gen 23512
gen 23513
gen 23514
mp 567 22768 23515
intro 23516
* 741 2231
+ 112 23518
= 23519 1
* 1 5101
* 112 112
* 17 23522
* 1 23523
+ 5 9236
+ 23524 23525
+ 23521 23526
+ 4987 23527
+ 64 23528
* 5 2231
+ 23530 112
* 23531 636
+ 23532 17
= 1 23533
= 23533 1
+ 23524 9236
+ 23521 23536
+ 4987 23537
+ 64 23538
+ 23539 5
* 5 9249
* 127 127
* 112 23542
* 5 23543
+ 112 9249
+ 23544 23545
+ 23541 23546
+ 15833 23547
+ 4678 23548
+ 23549 17
= 23550 1
+ 23538 5
+ 64 23552
+ 23548 17
+ 4678 23554
= 23555 5100
= 23554 1
+ 23537 5
+ 4987 23558
+ 23547 17
+ 15833 23560
= 23561 15862
= 23560 1
+ 23536 5
+ 23521 23564
+ 23546 17
+ 23541 23566
+ 23541 1
= 23567 23568
= 23566 1
+ 9236 5
+ 23524 23571
+ 23545 17
+ 23544 23573
+ 23544 1
= 23574 23575
= 23573 1
+ 5 5101
+ 17 23578
+ 112 25
+ 17 113
= 23580 23581
spec 3247 5 3248
spec 23582 5101 23583
+ 17 16501
+ 9249 17
+ 112 23586
= 23587 113
+ 9249 1
= 23589 9251
spec 15 5101 2565
spec 23590 5 23591
refl 23585
law 23593
subst 23588 16501 23578 23592 23594
+ 23545 1
+ 112 23589
= 23596 23597
spec 6590 5101 6591
spec 23598 5 23599
subst 23577 23585 23579 23595 23600
subst 23577 23579 23525 23584 23601
refl 23572
law 23603
subst 23576 23571 23525 23602 23604
+ 23546 1
+ 23544 23596
= 23606 23607
* 446 446
* 127 23609
* 17 23610
+ 23611 5
+ 23612 1
+ 23611 8
= 23613 23614
all 23615
spec 23 23524 2565
spec 23616 9236 23617
spec 23608 5 23618
subst 23570 23572 23526 23605 23619
refl 23565
law 23621
subst 23569 23564 23526 23620 23622
+ 23547 1
+ 23541 23606
= 23624 23625
* 17 15803
+ 23627 5
+ 23628 1
+ 23627 8
= 23629 23630
all 23631
spec 23 23521 2565
spec 23632 23536 23633
spec 23626 5 23634
subst 23563 23565 23527 23623 23635
refl 23559
law 23637
subst 23562 23558 23527 23636 23638
+ 23548 1
+ 15833 23624
= 23640 23641
spec 16235 23537 16236
spec 23642 5 23643
subst 23557 23559 23528 23639 23644
refl 23553
law 23646
subst 23556 23552 23528 23645 23647
+ 23549 1
+ 4678 23640
= 23649 23650
spec 17391 23538 17392
spec 23651 5 23652
subst 23551 23553 23529 23648 23653
= 23533 42
= 23532 1
+ 23521 17
+ 64 23657
* 23658 3233
+ 23541 112
+ 4678 23660
* 23661 7970
= 23662 1
+ 64 4987
+ 23664 23537
+ 4678 15833
+ 23666 1
+ 4678 15862
= 23667 23668
spec 17391 4987 17392
spec 23669 23537 23670
* 64 3233
* 23657 3233
+ 23672 23673
* 4678 7970
* 23660 7970
+ 23675 23676
= 23677 1
+ 23664 23673
+ 23666 23676
= 23680 23667
= 23676 1
+ 23521 23524
+ 23683 9236
+ 23541 23544
+ 23685 1
+ 23541 23575
= 23686 23687
spec 23632 23524 23633
spec 23688 9236 23689
* 23521 3233
+ 23691 9245
* 23541 7970
+ 23693 9246
= 23694 1
+ 23683 9245
+ 23685 9246
= 23697 23686
refl 23696
law 23699
subst 23698 9245 9236 9257 23700
= 23694 9856
= 23693 1
* 23521 51
* 23521 112
+ 23704 23705
* 23541 51
* 23541 127
+ 23707 23708
= 23709 1
+ 23521 23705
+ 23541 23708
= 23712 23568
= 23708 1
* 5101 112
* 1 23715
* 9249 127
* 5 23717
= 23718 59
* 112 5233
= 10438 23720
spec 10137 112 10138
spec 23721 112 23722
refl 23716
law 23724
subst 23719 23715 23523 23723 23725
* 23541 1
* 5 10438
= 23727 23728
spec 85 5101 4994
spec 23729 112 23730
subst 23714 23716 23524 23726 23731
refl 23711
law 23733
subst 23713 23705 23524 23732 23734
+ 1 23708
= 23709 23736
spec 53 23521 2565
refl 23706
law 23739
subst 23737 23704 23521 23738 23740
subst 23710 23711 23683 23735 23741
* 23541 313
+ 23707 23727
= 23743 23744
* 23627 8
* 23627 5
* 23627 1
+ 23747 23748
= 23746 23749
all 23750
spec 74 23521 2565
spec 23751 51 23752
spec 23745 112 23753
subst 23703 23706 23683 23742 23754
refl 23692
law 23756
subst 23702 23691 23683 23755 23757
subst 23695 23696 23684 23701 23758
* 23660 1
+ 23727 335
= 23760 23761
* 23628 1
+ 23748 59
= 23763 23764
all 23765
spec 80 23521 2565
spec 23766 17 23767
spec 23762 3233 23768
subst 23682 23692 23684 23759 23769
subst 23682 23684 23537 23690 23770
refl 23679
law 23772
subst 23681 23673 23537 23771 23773
+ 1 23676
= 23677 23775
= 23675 1
* 64 51
+ 23778 4059
* 4678 51
+ 23780 4679
= 23781 1
+ 64 4059
+ 4678 4679
= 23784 5100
refl 23783
law 23786
subst 23785 4059 4987 4996 23787
+ 1 4679
= 23781 23789
spec 53 64 2565
refl 23779
law 23792
subst 23790 23778 64 23791 23793
subst 23782 23783 23664 23788 23794
* 4678 313
+ 23780 4991
= 23796 23797
spec 17354 51 17355
spec 23798 112 23799
subst 23777 23779 23664 23795 23800
refl 23674
law 23802
subst 23776 23672 23664 23801 23803
subst 23678 23679 23665 23774 23804
* 23661 1
+ 4991 23760
= 23806 23807
spec 16505 23657 16506
spec 23808 3233 23809
subst 23663 23674 23665 23805 23810
subst 23663 23665 23539 23671 23811
* 23658 380
* 23661 636
= 23814 23806
refl 23813
law 23816
subst 23815 380 3233 9274 23817
= 23532 9517
= 23531 1
+ 64 23521
+ 23821 17
+ 4678 23541
+ 23823 1
+ 4678 23568
= 23824 23825
spec 17391 23521 17392
spec 23826 17 23827
= 23531 3270
= 23530 1
* 1 23578
* 5 25
+ 4678 59
= 23832 23833
spec 73 5 23011
spec 23834 5101 23835
= 23530 59
= 2231 1
= 2231 42
refl 523
law 23840
subst 23839 430 5101 9317 23841
subst 23838 16501 23578 23592 23842
refl 526
law 23844
subst 23837 523 23578 23843 23845
subst 23830 23831 23821 23836 23846
refl 527
law 23848
subst 23829 526 23821 23847 23849
subst 23820 23822 23658 23828 23850
refl 528
law 23852
subst 23819 527 23658 23851 23853
subst 23656 23813 23659 23818 23854
subst 23656 23659 23539 23812 23855
refl 529
law 23857
subst 23655 528 23539 23856 23858
subst 23535 23540 23529 23654 23859
subst 23534 529 23529 23860 23858
+ 23524 23578
+ 23521 23862
+ 4987 23863
+ 64 23864
+ 17 23865
+ 17 9249
+ 23544 23867
+ 23541 23868
+ 15833 23869
+ 4678 23870
+ 112 23871
= 23872 1
+ 17 23864
+ 64 23874
+ 112 23870
+ 4678 23876
= 23877 5100
= 23876 1
+ 17 23863
+ 4987 23880
+ 112 23869
+ 15833 23882
= 23883 15862
= 23882 1
+ 17 23862
+ 23521 23886
+ 112 23868
+ 23541 23888
= 23889 23568
= 23888 1
+ 23524 23579
+ 112 23867
+ 23544 23893
= 23894 23575
refl 23892
law 23896
subst 23895 23579 23525 23584 23897
+ 112 23575
+ 23544 113
= 23899 23900
spec 3247 23524 3248
spec 23901 23578 23902
subst 23891 23892 23526 23898 23903
refl 23887
law 23905
subst 23890 23886 23526 23904 23906
+ 112 23568
+ 23541 113
= 23908 23909
spec 3247 23521 3248
spec 23910 23862 23911
subst 23885 23887 23527 23907 23912
refl 23881
law 23914
subst 23884 23880 23527 23913 23915
+ 112 15862
+ 15833 113
= 23917 23918
spec 3247 4987 3248
spec 23919 23863 23920
subst 23879 23881 23528 23916 23921
refl 23875
law 23923
subst 23878 23874 23528 23922 23924
+ 112 5100
+ 4678 113
= 23926 23927
spec 3247 64 3248
spec 23928 23864 23929
subst 23873 23875 23529 23925 23930
= 23519 113
= 23518 1
+ 1 5092
+ 51 23934
* 23935 23578
+ 5 15801
+ 51 23937
* 23938 23867
= 23939 1
+ 4987 23683
+ 64 23941
+ 23578 23942
+ 15833 23685
+ 4678 23944
+ 23867 23945
= 23946 1
+ 23524 5101
+ 23521 23948
+ 4987 23949
+ 64 23950
+ 5 23951
+ 23544 9249
+ 23541 23953
+ 15833 23954
+ 4678 23955
+ 17 23956
= 23957 1
+ 5 23950
+ 64 23959
+ 17 23955
+ 4678 23961
= 23962 5100
= 23961 1
+ 5 23949
+ 4987 23965
+ 17 23954
+ 15833 23967
= 23968 15862
= 23967 1
+ 5 23948
+ 23521 23971
+ 17 23953
+ 23541 23973
= 23974 23568
+ 17 23575
+ 23544 25
= 23976 23977
spec 23171 23524 23172
spec 23978 5101 23979
refl 23972
law 23981
subst 23975 23971 23862 23980 23982
+ 17 23568
+ 23541 25
= 23984 23985
spec 23171 23521 23172
spec 23986 23948 23987
subst 23970 23972 23863 23983 23988
refl 23966
law 23990
subst 23969 23965 23863 23989 23991
+ 17 15862
+ 15833 25
= 23993 23994
spec 23171 4987 23172
spec 23995 23949 23996
subst 23964 23966 23864 23992 23997
refl 23960
law 23999
subst 23963 23959 23864 23998 24000
+ 17 5100
+ 4678 25
= 24002 24003
spec 23171 64 23172
spec 24004 23950 24005
subst 23958 23960 23865 24001 24006
+ 5101 23942
+ 5 24008
+ 9249 23945
+ 17 24010
= 24011 25
= 24010 1
+ 5101 23941
+ 64 24014
+ 9249 23944
+ 4678 24016
= 24017 5100
= 24016 1
+ 5101 23683
+ 4987 24020
+ 9249 23685
+ 15833 24022
= 24023 15862
= 24022 1
+ 5101 23524
+ 23521 24026
+ 9249 23544
+ 23541 24028
= 24029 23568
spec 23590 23524 23591
refl 24027
law 24032
subst 24030 24026 23948 24031 24033
+ 9249 23568
+ 23541 23589
= 24035 24036
+ 15803 8
+ 15803 1
+ 5 24039
= 24038 24040
all 24041
spec 34 5101 2565
spec 24042 23521 24043
spec 24037 23524 24044
subst 24025 24027 23949 24034 24045
refl 24021
law 24047
subst 24024 24020 23949 24046 24048
+ 9249 15862
+ 15833 23589
= 24050 24051
spec 24042 4987 24043
spec 24052 23683 24053
subst 24019 24021 23950 24049 24054
refl 24015
law 24056
subst 24018 24014 23950 24055 24057
+ 9249 5100
+ 4678 23589
= 24059 24060
spec 24042 64 24043
spec 24061 23941 24062
subst 24013 24015 23951 24058 24063
refl 24009
law 24065
subst 24012 24008 23951 24064 24066
+ 23867 1
+ 17 23589
= 24068 24069
spec 9841 5101 9842
spec 24070 23942 24071
subst 23947 24009 23952 24067 24072
subst 23947 23952 23865 24007 24073
* 51 23578
* 23934 23578
+ 24075 24076
* 51 23867
* 23937 23867
+ 24078 24079
= 24080 1
+ 23578 24076
+ 23867 24079
= 24083 24068
= 24079 1
+ 4987 23524
+ 23821 24086
+ 15833 23544
+ 23823 24088
= 24089 1
+ 23521 24086
+ 64 24091
+ 23541 24088
+ 4678 24093
= 24094 5100
+ 23541 15862
+ 15833 23568
= 24096 24097
+ 23627 1
+ 5 24099
= 23630 24100
all 24101
spec 34 23521 2565
spec 24102 4987 24103
spec 24098 23524 24104
refl 24092
law 24106
subst 24095 24091 23941 24105 24107
spec 23826 24086 23827
subst 24090 24092 23942 24108 24109
* 5092 23578
+ 23831 24111
* 5 23867
* 15801 23867
+ 24113 24114
= 24115 1
+ 23821 24111
+ 23823 24114
= 24118 23824
= 24114 1
* 5092 5
* 5092 5101
+ 24121 24122
* 15801 17
* 15801 9249
+ 24124 24125
= 24126 1
+ 4987 24122
+ 15833 24125
= 24129 15862
= 24125 1
* 112 5101
* 1 24132
* 127 9249
* 5 24134
= 24135 59
= 24134 1
* 430 112
* 2230 127
= 24139 4997
refl 24138
law 24141
subst 24140 430 5101 9317 24142
= 1 24139
* 2230 1
* 127 335
= 24145 24146
spec 16281 17 16282
spec 24147 112 24148
subst 24144 24138 24132 24149 24142
subst 24137 24138 23715 24143 24150
subst 24137 23715 23523 23723 24151
refl 24133
law 24153
subst 24136 24132 23523 24152 24154
* 15801 1
* 5 5233
= 24156 24157
spec 85 112 4994
spec 24158 5101 24159
subst 24131 24133 23524 24155 24160
refl 24128
law 24162
subst 24130 24122 23524 24161 24163
+ 1 24125
= 24126 24165
= 24124 1
* 1 148
* 5 146
= 24169 59
refl 24168
law 24171
subst 24170 148 4986 12591 24172
spec 24158 5 24159
subst 24167 24168 4987 24173 24174
refl 24123
law 24176
subst 24166 24121 4987 24175 24177
subst 24127 24128 24086 24164 24178
* 15801 25
+ 24124 24156
= 24180 24181
* 10087 8
* 10087 5
* 10087 1
+ 24184 24185
= 24183 24186
all 24187
spec 74 5092 2565
spec 24188 5 24189
spec 24182 5101 24190
subst 24120 24123 24086 24179 24191
refl 24117
law 24193
subst 24119 24111 24086 24192 24194
+ 1 24114
= 24115 24196
refl 24112
law 24198
subst 24197 23831 23821 23836 24199
subst 24116 24117 24087 24195 24200
* 23937 1
+ 59 24156
= 24202 24203
spec 79 5092 9324
spec 24204 23578 24205
subst 24085 24112 24087 24201 24206
subst 24085 24087 23942 24110 24207
refl 24082
law 24209
subst 24084 24076 23942 24208 24210
+ 1 24079
= 24080 24212
= 24078 1
* 51 5101
+ 244 24215
* 51 9249
+ 3319 24217
= 24218 1
+ 5 24215
+ 17 24217
= 24221 25
spec 56 5101 2565
refl 24220
law 24224
subst 24222 24215 5101 24223 24225
+ 1 24217
= 24218 24227
refl 24216
law 24229
subst 24228 244 5 12740 24230
subst 24219 24220 23578 24226 24231
* 51 25
+ 3319 55
= 24233 24234
spec 3344 5 3345
spec 24235 5101 24236
subst 24214 24216 23578 24232 24237
refl 24077
law 24239
subst 24213 24075 23578 24238 24240
subst 24081 24082 23943 24211 24241
* 23938 1
+ 55 24202
= 24243 24244
spec 3364 23934 3365
spec 24245 23578 24246
subst 23940 24077 23943 24242 24247
subst 23940 23943 23865 24074 24248
* 23935 523
* 23938 2231
= 24251 24243
refl 24250
law 24253
subst 24252 523 23578 23843 24254
* 1 2231
= 23518 24256
= 741 1
+ 23934 51
+ 23937 51
= 24260 1
+ 51 5092
+ 1 24262
spec 9352 5092 9354
+ 5092 51
+ 1 24265
+ 15801 51
+ 5 24267
= 24268 8
+ 15801 1
+ 1 15801
= 24270 24271
spec 15 5092 2565
spec 24272 51 24273
refl 24266
law 24275
subst 24269 24265 24262 24274 24276
+ 23937 1
+ 5 24270
= 24278 24279
spec 22 5092 9364
spec 24280 51 24281
subst 24261 24266 24263 24277 24282
subst 24261 24263 23935 24264 24283
s 23934
= 1 24260
+ 23934 0
s 24287
+ 23937 0
s 24289
= 24290 193
add0 23934
law 24292
refl 24288
law 24294
subst 24291 24287 23934 24293 24295
addS 23934 0
law 24297
subst 24261 24288 24285 24296 24298
refl 24259
law 24300
subst 24286 24259 24285 24299 24301
= 741 193
= 643 1
* 3233 1
* 7970 5
= 24306 1
+ 55 335
+ 244 2240
= 24309 1
+ 1 335
+ 5 2240
= 24312 8
spec 9315 1 9316
refl 24311
law 24315
subst 24313 335 5092 24314 24316
+ 1 2240
= 24309 24318
refl 24308
law 24320
subst 24319 55 1 16939 24321
subst 24310 24311 23934 24317 24322
spec 12747 1 12748
subst 24307 24308 23934 24323 24324
= 643 64
refl 385
law 24327
subst 24326 380 3233 9274 24328
subst 24304 24305 23934 24325 24329
refl 522
law 24331
subst 24303 385 23934 24330 24332
subst 24258 24285 24259 24302 24333
subst 24258 24259 23935 24284 24334
refl 524
law 24336
subst 24257 522 23935 24335 24337
subst 23933 24250 23936 24255 24338
subst 23933 23936 23865 24249 24339
refl 525
law 24341
subst 23932 524 23865 24340 24342
subst 23520 23866 23529 23931 24343
subst 23520 23529 529 23861 24344
gen 24345
gen 24346
gen 24347
gen 24348
mp 534 23517 24349
intro 24350
imp 501 22384
all 24352
imp 24353 89
all 24354
imp 24355 89
imp 204 24356
all 24357
spec 24357 1 2565
spec 92 1 2565
mp 92 24359 24360
intro 24361
imp 384 22384
all 24363
imp 24364 89
all 24365
imp 24366 89
imp 234 24367
imp 24357 24368
all 24369
imp 1544 512
all 24371
imp 24372 89
all 24373
imp 24374 89
imp 97 24375
ind 24357
s 8750
* 24378 1
* 264 0
s 24380
= 24379 24381
imp 24382 89
all 24383
imp 24384 89
imp 1544 24385
all 24386
spec 24373 0 2565
spec 181 1 2565
imp 97 186
imp 262 24390
all 17935
spec 125 193 2565
spec 24392 0 24393
spec 24391 1 24394
mp 1544 24395 2565
mp 97 24396 3846
mp 180 24389 24397
intro 24398
dne 24399
intro 24400
gen 24401
mp 24387 24388 24402
intro 24403
intro 24404
mp 24376 24377 24405
spec 21661 5 21662
mp 102 24407 21664
mp 234 24408 2565
mp 204 2565 24409
* 21165 17
s 24411
= 22394 24412
imp 24413 89
all 24414
imp 24415 89
imp 9110 24416
all 24417
imp 24418 89
all 24419
imp 24420 89
* 462 5
= 24422 22568
imp 24423 89
all 24424
imp 24425 89
imp 24426 89
all 24427
* 592 5
= 24429 22579
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
all 24434
imp 24435 89
imp 2263 24436
imp 7862 24437
imp 21163 24438
imp 8298 24439
imp 6302 21213
imp 326 24441
all 24442
* 760 5
s 22604
= 24444 24445
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 234 24452
imp 13106 24453
imp 24443 24454
imp 21209 24455
all 24456
= 313 597
imp 24458 89
all 24459
imp 24460 89
= 59 765
imp 24462 89
all 24463
imp 24464 89
imp 445 24465
imp 326 24466
all 24467
* 793 5
* 20496 1
s 24470
= 24469 24471
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
imp 234 24478
imp 457 24479
imp 24468 24480
imp 24461 24481
all 24482
all 24483
spec 478 112 2565
spec 24484 17 24485
spec 24457 17 24486
spec 24440 5 24487
mp 441 24488 2565
mp 453 24489 2565
mp 7858 24490 7895
mp 815 24491 2565
* 22708 17
s 24493
= 22736 24494
imp 24495 89
all 24496
imp 24497 89
imp 9125 24498
all 24499
imp 24500 89
all 24501
imp 24502 89
= 7 848
imp 24504 89
all 24505
imp 24506 89
* 21414 1
* 21445 17
s 24509
= 24508 24510
imp 24511 89
all 24512
imp 24513 89
imp 24507 24514
all 24515
imp 24516 89
all 24517
imp 24518 89
* 127 24494
+ 24520 17
* 22708 24521
s 24522
= 22736 24523
imp 24524 89
all 24525
imp 24526 89
imp 9125 24527
all 24528
* 17 22568
+ 24530 1
spec 24517 24531 2565
* 793 1
= 24533 5
imp 24534 89
all 24535
imp 24536 89
s 22808
* 22443 24538
* 112 24538
+ 24540 5
* 21165 24541
s 24542
= 1 24523
* 22708 1
s 24545
* 127 24546
+ 24547 1
* 22708 24548
s 24549
* 22710 24546
= 24550 24551
* 21445 1
s 24553
* 5 24554
+ 24555 1
* 21445 24556
s 24557
* 21445 5
s 24559
* 24560 24554
= 24558 24561
all 24562
spec 489 21165 2565
spec 24563 112 24564
spec 24552 5 24565
refl 24543
law 24567
subst 24544 24543 24539 24566 24568
imp 8246 89
* 22710 24494
= 22736 24571
imp 24572 89
all 24573
imp 24574 89
* 21445 446
s 24576
= 24533 24577
imp 24578 89
all 24579
imp 24580 89
* 24577 5
= 24533 24582
imp 24583 89
all 24584
imp 24585 89
imp 24581 24586
= 22660 17
imp 24588 89
all 24589
imp 24590 89
= 22660 69
imp 24592 89
all 24593
imp 24594 89
imp 24591 24595
all 24596
* 193 590
s 24598
spec 346 24599 2565
spec 24597 22443 24600
spec 24587 24538 24601
= 24508 24577
imp 24603 89
all 24604
imp 24605 89
imp 8302 24606
spec 24607 1 2565
spec 210 1 2565
spec 209 127 24609
spec 349 1 2565
spec 348 127 24611
mp 9125 24612 2565
mp 2575 24610 24613
mp 24570 24614 2565
mp 2239 24608 24615
mp 22740 24602 24616
mp 24575 2565 24617
intro 24618
* 21445 112
s 24620
* 24577 24621
= 24508 24622
imp 24623 89
all 24624
imp 24625 89
subst 9010 1 127 2565 9012
* 848 765
s 24628
* 24629 1
= 24630 5
imp 24631 89
all 24632
imp 24633 89
* 24538 22443
= 1 24571
* 22710 1
* 1 22710
= 24637 24638
spec 66 22443 2565
spec 24639 24538 24640
refl 24539
law 24642
subst 24636 24539 24635 24641 24643
* 20466 1
= 24645 24494
imp 24646 89
all 24647
imp 24648 89
= 24630 24621
imp 24650 89
all 24651
imp 24652 89
* 24621 5
= 24630 24654
imp 24655 89
all 24656
imp 24657 89
imp 24653 24658
* 1022 798
s 24660
* 24661 1
= 24662 17
imp 24663 89
all 24664
imp 24665 89
= 24662 69
imp 24667 89
all 24668
imp 24669 89
imp 24666 24670
all 24671
spec 346 20437 2565
spec 24672 24538 24673
spec 24659 22443 24674
* 20437 17
= 24676 24538
spec 24647 17 2565
mp 24677 24678 2565
intro 24679
mp 24649 24675 24680
subst 24634 24635 24539 24644 24681
subst 24626 127 1 24627 24682
mp 24575 2565 24683
intro 24684
mp 24570 24619 24685
intro 24686
dne 24687
subst 24537 24539 24543 24569 24688
intro 24689
gen 24690
mp 24529 24532 24691
intro 24692
mp 24519 2565 24693
intro 24694
gen 24695
mp 24425 2565 24696
intro 24697
dne 24698
mp 24503 2565 24699
intro 24700
gen 24701
mp 24428 24492 24702
intro 24703
dne 24704
mp 24421 2565 24705
intro 24706
gen 24707
mp 24355 24410 24708
intro 24709
dne 24710
intro 24711
intro 24712
gen 24713
mp 24370 24406 24714
mp 24358 24362 24715
intro 24716
intro 24717
gen 24718
gen 24719
mp 521 24351 24720
intro 24721
* 17 12548
+ 24723 5
* 112 24724
s 24725
= 24726 1
* 17 17
* 5 24728
* 1 24729
+ 4999 4678
+ 24730 24731
+ 51 24732
s 430
* 24734 12548
= 1 24735
= 24735 1
+ 51 4678
+ 51 4999
* 24738 24739
+ 51 5101
* 24741 12582
= 24742 1
+ 24730 4678
+ 24739 24744
* 5 23523
+ 24746 5101
+ 12582 24747
= 24748 1
+ 4999 24744
+ 51 24750
+ 4986 24747
+ 51 24752
= 24753 313
+ 24746 1
+ 4986 24755
+ 24746 9242
= 24756 24757
+ 9833 8
+ 5 9836
= 24759 24760
all 24761
spec 34 4999 2565
spec 24762 24730 24763
spec 24758 4678 24764
refl 24751
law 24766
subst 24754 24750 24732 24765 24767
+ 12582 1
+ 51 9242
= 24769 24770
spec 3260 4999 3261
spec 24771 24744 24772
subst 24749 24751 24733 24768 24773
* 51 24739
* 4678 24739
+ 24775 24776
* 51 12582
* 5101 12582
+ 24778 24779
= 24780 1
+ 24739 24776
+ 12582 24779
= 24783 24769
= 24779 1
+ 4678 24730
spec 5104 24730 5105
* 4678 4999
+ 23780 24788
* 5101 51
* 5101 4986
+ 24790 24791
= 24792 1
+ 4678 24788
+ 5101 24791
= 24795 5102
= 24791 1
* 1 24728
* 5 24798
* 5 23522
* 17 24800
= 24801 1
* 64 24728
spec 4993 24728 4995
* 59 24728
* 69 23522
* 1 23522
= 24806 24807
refl 24805
law 24809
subst 24808 59 64 5002 24810
= 1 24806
spec 84 24728 16529
subst 24812 24805 24799 24813 24810
subst 24802 24805 24803 24811 24814
subst 24802 24803 24730 24804 24815
* 17 4999
* 5 24817
* 112 4986
* 17 24819
= 24820 70
= 24819 1
* 4999 17
* 4986 1
* 5 335
= 24824 24825
spec 85 17 4994
spec 24826 17 24827
* 70 17
* 148 112
= 24830 5092
refl 24829
law 24832
subst 24831 70 4999 9284 24833
= 1 24830
spec 10137 1 10138
spec 10178 17 24836
subst 24835 24829 24817 24837 24833
subst 24822 24829 24823 24834 24838
subst 24822 24823 24798 24828 24839
refl 24818
law 24841
subst 24821 24817 24798 24840 24842
spec 10426 4999 10427
subst 24797 24818 24799 24843 24844
subst 24797 24799 24730 24816 24845
refl 24794
law 24847
subst 24796 24788 24730 24846 24848
+ 1 24791
= 24792 24850
spec 53 4678 2565
refl 24789
law 24853
subst 24851 23780 4678 24852 24854
subst 24793 24794 24786 24849 24855
* 5101 313
+ 24790 10424
= 24857 24858
* 9249 8
* 9249 5
+ 24861 10438
= 24860 24862
all 24863
spec 74 4678 2565
spec 24864 51 24865
spec 24859 4999 24866
subst 24785 24789 24786 24856 24867
subst 24785 24786 24744 24787 24868
refl 24782
law 24870
subst 24784 24776 24744 24869 24871
+ 1 24779
= 24780 24873
= 24778 1
* 51 4999
+ 3318 24876
* 51 4986
+ 3318 24878
= 24879 1
+ 51 24876
+ 51 24878
= 24882 313
spec 56 4999 2565
refl 24881
law 24885
subst 24883 24876 4999 24884 24886
+ 1 24878
= 24879 24888
refl 24877
law 24890
subst 24889 3318 51 3333 24891
subst 24880 24881 24739 24887 24892
spec 3340 4999 3346
subst 24875 24877 24739 24893 24894
refl 24777
law 24896
subst 24874 24775 24739 24895 24897
subst 24781 24782 24745 24872 24898
* 24741 1
+ 55 10424
= 24900 24901
spec 3364 4678 3365
spec 24902 24739 24903
subst 24743 24777 24745 24899 24904
subst 24743 24745 24733 24774 24905
* 24738 480
* 24741 12548
= 24908 24900
= 12548 1
+ 4999 51
+ 1 4986
= 9242 24912
spec 15 4999 2565
spec 24913 51 24914
s 4999
= 1 12585
= 12585 1
+ 4999 0
s 24919
= 12602 193
add0 4999
law 24922
refl 24920
law 24924
subst 24921 24919 4999 24923 24925
addS 4999 0
law 24927
subst 24918 24920 24916 24926 24928
refl 24911
law 24930
subst 24917 24911 24916 24929 24931
= 12548 193
refl 480
law 24934
subst 24933 70 4999 9284 24935
subst 24910 24916 24911 24932 24936
subst 24910 24911 24739 24915 24937
refl 24907
law 24939
subst 24909 480 24739 24938 24940
* 1 12548
= 24735 24942
= 24734 1
+ 4678 51
spec 5104 51 5105
s 4678
+ 5101 51
= 1 24948
= 24948 1
+ 4678 0
s 24951
+ 5101 0
s 24953
= 24954 193
add0 4678
law 24956
refl 24952
law 24958
subst 24955 24951 4678 24957 24959
addS 4678 0
law 24961
subst 24950 24952 24947 24960 24962
refl 24945
law 24964
subst 24949 24945 24947 24963 24965
= 24734 193
refl 485
law 24968
subst 24967 69 4678 5095 24969
subst 24944 24947 24945 24966 24970
subst 24944 24945 24738 24946 24971
refl 486
law 24973
subst 24943 485 24738 24972 24974
subst 24737 24907 24740 24941 24975
subst 24737 24740 24733 24906 24976
subst 24736 486 24733 24977 24974
+ 24732 51
+ 4986 5101
+ 24746 24980
+ 24981 51
= 24982 1
+ 51 24731
+ 24730 24984
+ 24746 313
+ 51 24755
= 24986 24987
* 17 23543
+ 24989 8
+ 24989 1
+ 5 24991
= 24990 24992
all 24993
spec 34 24730 2565
spec 24994 51 24995
spec 24988 24731 24996
+ 24731 51
+ 24730 24998
+ 24980 51
+ 24746 25000
= 25001 24755
= 25000 1
+ 4999 24738
+ 4986 313
= 25005 24770
spec 24762 51 24763
spec 25006 4678 25007
+ 4999 24945
+ 4986 24948
= 25010 9242
refl 25009
law 25012
subst 25011 24945 24738 24946 25013
+ 24980 1
+ 4986 5102
= 25015 25016
+ 9833 5
+ 25018 1
= 25019 24759
all 25020
spec 23 4999 2565
spec 25021 4678 25022
spec 25017 51 25023
subst 25003 25009 25004 25014 25024
subst 25003 25004 24984 25008 25025
refl 24999
law 25027
subst 25002 24998 24984 25026 25028
+ 24981 1
+ 24746 25015
= 25030 25031
+ 24989 5
+ 25033 1
= 25034 24990
all 25035
spec 23 24730 2565
spec 25036 24731 25037
spec 25032 51 25038
subst 24983 24999 24985 25029 25039
subst 24983 24985 24733 24997 25040
s 24732
= 1 24982
+ 24732 0
s 25044
+ 24981 0
s 25046
= 25047 193
add0 24732
law 25049
refl 25045
law 25051
subst 25048 25044 24732 25050 25052
addS 24732 0
law 25054
subst 24983 25045 25042 25053 25055
refl 24979
law 25057
subst 25043 24979 25042 25056 25058
= 24726 193
= 24725 1
* 1 4678
+ 25062 5
+ 1 25063
* 17 25064
* 5 5101
+ 25066 17
+ 5 25067
* 112 25068
= 25069 1
* 17 25063
+ 70 25071
* 112 25067
+ 148 25073
= 25074 1
+ 4999 25071
+ 4986 25073
= 25077 9242
= 25073 1
* 17 25062
+ 25080 69
* 112 25066
+ 25082 430
= 25083 1
+ 24730 69
+ 24746 430
= 25086 24755
refl 25085
law 25088
subst 25087 69 4678 5095 25089
= 25083 5222
= 25082 1
* 17 4678
* 1 25093
* 5 24132
= 25095 59
= 24132 1
* 4678 17
spec 10426 17 10427
* 69 17
= 24138 5092
refl 25100
law 25102
subst 25101 69 4678 5095 25103
= 1 24138
spec 10476 17 10477
subst 25105 25100 25093 25106 25103
subst 25097 25100 25098 25104 25107
subst 25097 25098 24729 25099 25108
refl 25094
law 25110
subst 25096 25093 24729 25109 25111
* 4999 4678
spec 24826 4678 24827
* 70 4678
* 148 5101
= 25116 23521
refl 25115
law 25118
subst 25117 70 4999 9284 25119
= 1 25116
spec 10178 4678 24836
subst 25121 25115 25080 25122 25119
subst 25092 25115 25113 25120 25123
subst 25092 25113 25094 25114 25124
subst 25092 25094 24730 25112 25125
refl 25081
law 25127
subst 25091 25080 24730 25126 25128
subst 25084 25085 24744 25090 25129
+ 25066 1
* 112 25131
+ 25082 335
= 25132 25133
spec 5236 25062 5237
spec 25134 5 25135
subst 25079 25081 24744 25130 25136
refl 25076
law 25138
subst 25078 25071 24744 25137 25139
+ 1 25073
= 25074 25141
refl 25072
law 25143
subst 25142 70 4999 9284 25144
subst 25075 25076 24750 25140 25145
spec 5236 1 5237
spec 9873 25063 25147
subst 25070 25072 24750 25146 25148
subst 25070 24750 24732 24765 25149
= 24725 335
= 24724 1
+ 25063 1
+ 25067 5
= 25154 1
+ 25062 13
+ 25066 8
+ 5 25131
= 25157 25158
* 17 9249
+ 25160 8
+ 25160 1
+ 5 25162
= 25161 25163
all 25164
spec 34 25062 2565
spec 25165 1 25166
spec 25159 5 25167
+ 25062 8
+ 25066 18
= 25170 25131
refl 25169
law 25172
subst 25171 8 13 23129 25173
+ 25067 1
+ 25066 25
= 25175 25176
+ 25160 5
+ 25178 1
= 25179 25161
all 25180
spec 23 25062 2565
spec 25181 5 25182
spec 25177 1 25183
subst 25155 25169 25156 25174 25184
subst 25155 25156 25064 25168 25185
= 24724 13
= 24723 1
* 5 24739
* 17 12582
= 25190 1
+ 5 25062
spec 5245 25062 5246
* 5 4999
+ 9859 25194
* 17 4986
+ 5213 25196
= 25197 1
+ 5 25194
+ 17 25196
= 25200 25
= 25196 1
* 64 17
spec 4993 17 4995
* 59 17
* 69 112
= 25206 5092
refl 25205
law 25208
subst 25207 59 64 5002 25209
= 1 25206
spec 84 17 16529
subst 25211 25205 25194 25212 25209
subst 25202 25205 25203 25210 25213
subst 25202 25203 25062 25204 25214
refl 25199
law 25216
subst 25201 25194 25062 25215 25217
+ 1 25196
= 25197 25219
refl 25195
law 25221
subst 25220 9859 5 9864 25222
subst 25198 25199 25192 25218 25223
spec 9870 4999 9876
subst 25191 25195 25192 25224 25225
subst 25191 25192 25063 25193 25226
= 24723 70
refl 481
law 25229
subst 25228 480 24739 24938 25230
subst 25188 25189 25063 25227 25231
refl 482
law 25233
subst 25187 481 25063 25232 25234
subst 25152 25153 25064 25186 25235
refl 483
law 25237
subst 25151 482 25064 25236 25238
subst 25061 25065 24732 25150 25239
refl 484
law 25241
subst 25060 483 24732 25240 25242
subst 24727 25042 24979 25059 25243
subst 24727 24979 24733 25041 25244
subst 24727 24733 486 24978 25245
gen 25246
gen 25247
gen 25248
mp 490 24722 25249
intro 25250
* 19832 5
* 20437 1
s 25253
= 25252 25254
imp 25255 89
all 25256
imp 25257 89
imp 25258 89
all 25259
imp 25260 89
= 58 446
imp 25262 89
all 25263
spec 21162 193 2565
spec 317 1 2565
mp 317 25265 25266
imp 710 186
imp 5169 25268
spec 24392 17 24393
spec 25269 112 25270
+ 193 5
= 25272 17
spec 499 5 2565
+ 6 17
= 25275 1
+ 51 13
+ 168 5
= 1 25278
= 25278 1
+ 3231 5
= 25281 1
+ 51 18
= 25283 313
refl 3258
law 25285
subst 25284 8 13 23129 25286
+ 3231 1
+ 51 25
= 25288 25289
spec 3260 5 3261
spec 25290 1 25291
subst 25282 3258 25277 25287 25292
= 25278 13
refl 7
law 25295
subst 25294 6 3256 5264 25296
subst 25280 3257 25277 25293 25297
subst 25279 7 25277 25298 25296
+ 313 5
spec 3260 1 3261
spec 3259 5 25301
= 25275 42
= 6 1
spec 15 1 2565
spec 14 51 25305
= 1 5244
= 5244 1
s 12840
= 5251 193
refl 25309
law 25311
subst 25310 12840 1 12854 25312
addS 1 0
law 25314
subst 25308 25309 193 25313 25315
refl 12589
law 25317
subst 25307 12589 193 25316 25318
subst 25304 12589 313 25306 25319
refl 25272
law 25321
subst 25303 193 313 25320 25322
subst 25276 25300 25277 25302 25323
subst 25276 25277 7 25299 25324
subst 25276 7 17 2565 25325
mp 25273 25274 25326
intro 25327
mp 501 25271 25328
mp 1311 25329 2565
mp 2263 25267 25330
* 21300 5
s 24645
= 25332 25333
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
all 25338
imp 25339 89
* 19832 1
* 19831 19831
* 19831 25342
s 25343
= 25341 25344
imp 25345 89
all 25346
= 313 19831
imp 25348 89
all 25349
imp 25350 89
spec 428 458 2565
spec 18838 446 18839
mp 8692 25353 18841
mp 21209 25354 2565
mp 25351 25352 25355
* 638 765
s 25357
* 25358 5
s 24630
= 25359 25360
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
all 25365
imp 25366 89
* 636 21299
* 9212 25368
+ 25369 5
* 21300 25370
= 25371 25333
imp 25372 89
all 25373
imp 25374 89
* 380 19831
* 2088 25376
+ 25377 1
spec 25365 25378 2565
* 19832 25378
* 20437 25377
s 25381
= 25380 25382
spec 25373 25377 2565
= 25371 1
* 19832 25377
+ 25386 25341
* 21300 25369
+ 25388 25332
= 25389 1
+ 25386 25344
* 21299 21299
* 21299 25392
s 25393
+ 25388 25394
= 25395 1
* 591 25377
s 25397
+ 25386 25398
* 20375 25369
s 25400
+ 25388 25401
= 25402 1
+ 19832 591
* 25404 25377
s 25405
+ 21300 20375
* 25407 25369
s 25408
* 1 25369
s 25410
= 25409 25411
= 1 20466
= 20466 1
+ 380 168
* 25415 590
s 25416
+ 636 380
* 25418 597
s 25419
= 25420 1
+ 19831 591
s 25422
= 1 25407
+ 21300 1
+ 21299 1
s 25426
= 25425 25427
spec 11 19831 2565
spec 25428 591 25429
refl 25404
law 25431
subst 25424 25404 25423 25430 25432
= 25420 193
* 25418 1
+ 646 385
= 25435 25436
+ 638 5
* 25438 1
+ 14526 59
= 25439 25440
all 25441
spec 80 380 2565
spec 25442 168 25443
spec 25437 590 25444
refl 25417
law 25446
subst 25434 25416 25422 25445 25447
subst 25421 25423 25404 25433 25448
s 12036
= 20466 25450
s 1628
= 1 25418
addS 380 17
law 25454
refl 25415
law 25456
subst 25453 25415 25452 25455 25457
= 638 193
+ 636 112
= 1 25460
refl 1628
law 25462
subst 25461 1628 127 2565 25463
refl 636
law 25465
subst 25459 127 1628 25464 25466
subst 7978 25452 25415 25458 25467
refl 20437
law 25469
subst 25451 636 25415 25468 25470
subst 25414 25417 25404 25449 25471
subst 25413 20437 25404 25472 25470
refl 25406
law 25474
subst 25412 25404 20437 25473 25475
+ 25386 25397
s 25477
+ 25388 25400
s 25479
= 25480 193
= 1 25408
* 25407 1
* 21300 1
* 20375 1
+ 25484 25485
= 25483 25486
+ 25358 5
* 25488 1
* 25358 1
+ 25490 59
= 25489 25491
all 25492
spec 80 19832 2565
spec 25493 591 25494
spec 25487 25377 25495
refl 25405
law 25497
subst 25482 25405 25477 25496 25498
refl 25478
law 25500
subst 25481 25477 25405 25499 25501
addS 25386 25397
law 25503
subst 25403 25478 25406 25502 25504
subst 25403 25406 25382 25476 25505
+ 25388 193
= 25395 25507
= 1 25400
= 25400 1
* 168 2088
* 590 25376
* 25511 25512
* 597 25368
* 1 25514
= 25515 25393
* 380 9212
= 1 25517
= 25517 1
* 380 278
* 636 19605
= 25521 646
refl 25520
law 25523
subst 25522 278 590 2565 25524
+ 25066 4986
+ 4678 25526
+ 5 25527
= 1 25521
= 25521 1
+ 5 4678
* 3233 25531
* 7970 9236
= 25533 1
+ 25531 25526
+ 9236 1
+ 17 5102
= 25536 25537
spec 9841 4678 9842
spec 25538 25526 25539
* 51 25531
* 112 25531
+ 25541 25542
* 51 9236
* 127 9236
+ 25544 25545
= 25546 1
+ 25531 25542
+ 9236 25545
= 25549 25536
= 25545 1
+ 4986 25066
spec 12586 25066 12587
* 112 4678
+ 148 25554
* 127 5101
+ 146 25556
= 25557 1
+ 4986 25554
+ 9833 25556
= 25560 9836
= 25556 1
* 5 430
* 17 2230
= 25564 70
refl 25563
law 25566
subst 25565 430 5101 9317 25567
* 4986 17
* 9833 1
* 17 5233
= 25570 25571
spec 10179 112 10180
spec 25572 17 25573
* 148 17
* 146 112
= 25576 5092
refl 25575
law 25578
subst 25577 148 4986 12591 25579
= 1 25576
* 146 1
* 127 70
= 25582 25583
spec 16281 5 16282
spec 25584 17 25585
subst 25581 25575 25554 25586 25579
subst 25562 25575 25569 25580 25587
subst 25562 25569 25563 25574 25588
subst 25562 25563 25066 25568 25589
refl 25559
law 25591
subst 25561 25554 25066 25590 25592
+ 1 25556
= 25557 25594
refl 25555
law 25596
subst 25595 148 4986 12591 25597
subst 25558 25559 25552 25593 25598
* 127 25
+ 146 5233
= 25600 25601
* 446 8
+ 7417 8316
= 25603 25604
all 25605
spec 74 112 2565
spec 25606 5 25607
spec 25602 4678 25608
subst 25551 25555 25552 25599 25609
subst 25551 25552 25526 25553 25610
refl 25548
law 25612
subst 25550 25542 25526 25611 25613
+ 1 25545
= 25546 25615
= 25544 1
* 51 4678
+ 244 25618
+ 3319 24215
= 25620 1
+ 5 25618
+ 17 24215
= 25623 25
spec 56 4678 2565
refl 25622
law 25626
subst 25624 25618 4678 25625 25627
+ 1 24215
= 25620 25629
refl 25619
law 25631
subst 25630 244 5 12740 25632
subst 25621 25622 25531 25628 25633
spec 24235 4678 24236
subst 25617 25619 25531 25634 25635
refl 25543
law 25637
subst 25616 25541 25531 25636 25638
subst 25547 25548 25535 25614 25639
spec 12747 25531 12748
subst 25534 25543 25535 25640 25641
subst 25534 25535 25528 25540 25642
* 3233 278
* 7970 19605
= 25645 12745
= 19605 1
* 3231 5
* 3233 17
= 25649 1
+ 244 69
+ 3319 430
= 25652 1
+ 5 69
+ 17 430
= 25655 25
refl 25654
law 25657
subst 25656 69 4678 5095 25658
= 25652 5222
refl 25651
law 25661
subst 25660 244 5 12740 25662
subst 25653 25654 25531 25659 25663
= 24305 24308
spec 3364 17 3365
spec 25665 5 25666
subst 25650 25651 25531 25664 25667
= 19605 4999
refl 278
law 25670
subst 25669 168 3231 3293 25671
subst 25647 25648 25531 25668 25672
refl 25644
law 25674
subst 25646 278 25531 25673 25675
* 1 19605
= 25521 25677
subst 25678 380 3233 9274 25524
subst 25530 25644 25532 25676 25679
subst 25530 25532 25528 25643 25680
subst 25529 25520 25528 25681 25524
* 3231 9831
* 3233 9834
= 25684 1
+ 4678 25066
+ 9831 25686
+ 5101 25160
+ 9834 25688
= 25689 1
+ 4986 25686
+ 5 25691
+ 9833 25688
+ 17 25693
= 25694 25
= 25693 1
+ 4678 25552
+ 9833 25160
+ 5101 25698
= 25699 5102
refl 25697
law 25701
subst 25700 25552 25526 25553 25702
+ 9833 5102
+ 5101 9836
= 25704 25705
+ 15792 8
+ 15792 1
+ 5 25708
= 25707 25709
all 25710
spec 34 4986 2565
spec 25711 4678 25712
spec 25706 25066 25713
subst 25696 25697 25527 25703 25714
refl 25692
law 25716
subst 25695 25691 25527 25715 25717
spec 9838 25686 9843
subst 25690 25692 25528 25718 25719
* 51 9831
* 17 9831
+ 25721 25722
* 51 9834
* 112 9834
+ 25724 25725
= 25726 1
+ 9831 25722
+ 9834 25725
= 25729 9835
= 25725 1
+ 69 25196
* 112 9833
+ 430 25733
= 25734 1
+ 4678 25196
+ 5101 25733
= 25737 5102
= 25733 1
* 4678 112
spec 10426 112 10427
* 430 127
= 25742 4997
refl 25206
law 25744
subst 25743 69 4678 5095 25745
= 1 25742
spec 10476 112 10477
subst 25747 25206 25196 25748 25745
subst 25739 25206 25740 25746 25749
subst 25739 25740 25066 25741 25750
refl 25736
law 25752
subst 25738 25196 25066 25751 25753
+ 1 25733
= 25734 25755
refl 25732
law 25757
subst 25756 69 4678 5095 25758
subst 25735 25736 25686 25754 25759
* 112 25
+ 430 335
= 25761 25762
spec 5236 5 5237
spec 25763 4986 25764
subst 25731 25732 25686 25760 25765
refl 25728
law 25767
subst 25730 25722 25686 25766 25768
+ 1 25725
= 25726 25770
= 25724 1
+ 244 24878
* 51 9833
+ 3319 25774
= 25775 1
+ 5 24878
+ 17 25774
= 25778 25
spec 56 4986 2565
refl 25777
law 25781
subst 25779 24878 4986 25780 25782
+ 1 25774
= 25775 25784
refl 25773
law 25786
subst 25785 244 5 12740 25787
subst 25776 25777 9831 25783 25788
spec 24235 4986 24236
subst 25772 25773 9831 25789 25790
refl 25723
law 25792
subst 25771 25721 9831 25791 25793
subst 25727 25728 25687 25769 25794
spec 25665 9831 25666
subst 25685 25723 25687 25795 25796
subst 25685 25687 25528 25720 25797
* 3231 2088
* 3233 9212
= 25800 24305
refl 25799
law 25802
subst 25801 2088 9831 12755 25803
* 1 9212
= 25517 25805
refl 25511
law 25807
subst 25806 168 3231 3293 25808
subst 25519 25799 25683 25804 25809
subst 25519 25683 25528 25798 25810
subst 25519 25528 25520 25682 25811
subst 25519 25520 19831 25525 25812
subst 25518 25511 19831 25813 25808
* 21299 1
= 25815 25393
= 1 25514
= 25514 1
* 590 380
* 25819 19831
* 597 636
* 25821 21299
* 1 21299
= 25822 25823
spec 12184 380 12185
refl 25820
law 25826
subst 25824 25819 19831 25825 25827
= 1 25822
* 25821 1
* 597 646
= 25830 25831
spec 12197 380 12198
spec 25832 19831 25833
subst 25829 25820 25512 25834 25827
subst 25818 25820 25342 25828 25835
refl 25512
law 25837
subst 25817 25512 25342 25836 25838
refl 25343
law 25840
subst 25816 25342 25512 25839 25841
subst 25516 19831 25511 25814 25842
* 9212 1
* 20375 25844
* 25517 10294
= 25845 25846
* 20421 59
* 643 10211
= 25848 25849
all 25850
* 15163 59
* 952 70
= 25852 25853
all 25854
all 25855
spec 436 168 2565
spec 25856 590 25857
spec 25851 2088 25858
spec 25847 25376 25859
subst 25510 25513 25343 25843 25860
refl 25397
law 25862
subst 25509 25397 25343 25861 25863
refl 25391
law 25865
subst 25508 25343 25397 25864 25866
subst 25396 25399 25382 25506 25867
+ 25388 1
= 25389 25869
refl 25387
law 25871
subst 25870 25341 25344 2565 25872
subst 25390 25391 25382 25868 25873
+ 25369 1
* 21300 25875
+ 25388 25484
= 25876 25877
* 25358 8
+ 25359 25490
= 25879 25880
all 25881
spec 74 19832 2565
spec 25882 25377 25883
spec 25878 1 25884
subst 25385 25387 25382 25874 25885
mp 25383 25384 25886
intro 25887
mp 25375 25379 25888
intro 25889
mp 25367 2565 25890
intro 25891
gen 25892
mp 25347 25356 25893
intro 25894
dne 25895
mp 25340 2565 25896
intro 25897
gen 25898
mp 25264 25331 25899
intro 25900
dne 25901
mp 25261 2565 25902
intro 25903
gen 25904
mp 233 2565 25905
intro 25906
dne 25907
intro 25908
intro 25909
intro 25910
intro 25911
gen 25912
gen 25913
gen 25914
gen 25915
mp 479 25251 25916
intro 25917
* 2230 69
= 25919 1
* 112 83
* 112 69
* 127 25922
= 25923 1
* 112 4992
* 146 148
= 1 25926
spec 25584 70 25585
refl 432
law 25929
subst 25927 432 25925 25928 25930
= 25923 5233
= 25922 1
* 17 148
= 1 25934
= 25934 1
= 25934 70
refl 4992
law 25938
subst 25937 70 4999 9284 25939
subst 25936 25194 25062 25215 25940
subst 25935 4992 25062 25941 25939
* 17 64
= 25554 1
* 1 69
= 25563 59
refl 25945
law 25947
subst 25946 69 4678 5095 25948
* 4999 5
spec 24826 5 24827
* 70 5
= 25575 4999
refl 25952
law 25954
subst 25953 70 4999 9284 25955
= 1 25575
spec 10178 5 24836
subst 25957 25952 25943 25958 25955
subst 25944 25952 25950 25956 25959
subst 25944 25950 25945 25951 25960
subst 25944 25945 25062 25949 25961
= 25922 335
refl 83
law 25964
subst 25963 59 64 5002 25965
subst 25933 25943 25062 25962 25966
subst 25933 25062 4992 25942 25967
refl 25921
law 25969
subst 25932 83 4992 25968 25970
subst 25924 25925 432 25931 25971
spec 24147 59 24148
subst 25920 25921 432 25972 25973
gen 25974
gen 25975
gen 25976
gen 25977
mp 437 25918 25978
intro 25979
* 17 24728
s 25981
= 979 25982
imp 25983 89
all 25984
imp 25985 89
s 59
* 6 25987
= 25988 423
spec 25984 25987 2565
s 64
* 193 25991
* 1 1
* 1 25993
s 25994
= 25992 25995
* 6 5
s 25997
* 20063 25998
= 25999 1
+ 25993 25994
+ 25993 26001
+ 25993 26002
+ 1 26003
+ 1 26004
+ 1 26005
+ 51 26006
+ 51 26007
* 193 193
* 193 26009
s 26010
* 6 6
* 6 26012
s 26013
= 1 26014
= 26014 1
+ 26007 51
+ 421 422
+ 421 26018
+ 421 26019
+ 5 26020
+ 5 26021
+ 5 26022
+ 51 26023
+ 26024 51
= 26025 1
+ 26006 51
+ 51 26027
+ 26023 51
+ 51 26029
= 26030 313
= 26029 1
+ 51 26005
+ 1 26033
spec 9352 26005 9354
+ 26005 51
+ 1 26036
+ 26022 51
+ 5 26038
= 26039 8
= 26038 1
+ 51 26004
+ 1 26042
spec 9352 26004 9354
+ 26004 51
+ 1 26045
+ 26021 51
+ 5 26047
= 26048 8
= 26047 1
+ 51 26003
+ 1 26051
spec 9352 26003 9354
+ 26003 51
+ 1 26054
+ 26020 51
+ 5 26056
= 26057 8
= 26056 1
+ 51 26002
+ 25993 26060
+ 421 313
+ 421 1
+ 51 26063
= 26062 26064
+ 24728 8
+ 24728 1
+ 5 26067
= 26066 26068
all 26069
spec 34 25993 2565
spec 26070 51 26071
spec 26065 26002 26072
+ 26002 51
+ 25993 26074
+ 26019 51
+ 421 26076
= 26077 26063
= 26076 1
+ 51 26001
+ 25993 26080
spec 26065 26001 26072
+ 26001 51
+ 25993 26083
+ 26018 51
+ 421 26085
= 26086 26063
= 26085 1
+ 51 25994
+ 25993 26089
spec 26065 25994 26072
+ 25994 51
+ 25993 26092
+ 422 51
+ 421 26094
= 26095 26063
+ 422 1
+ 1 422
= 26097 26098
spec 15 25994 2565
spec 26099 51 26100
refl 26093
law 26102
subst 26096 26092 26089 26101 26103
+ 26018 1
+ 421 26097
= 26105 26106
+ 24728 5
+ 26108 1
= 26109 26066
all 26110
spec 23 25993 2565
spec 26111 25994 26112
spec 26107 51 26113
subst 26088 26093 26090 26104 26114
subst 26088 26090 26080 26091 26115
refl 26084
law 26117
subst 26087 26083 26080 26116 26118
+ 26019 1
+ 421 26105
= 26120 26121
spec 26111 26001 26112
spec 26122 51 26123
subst 26079 26084 26081 26119 26124
subst 26079 26081 26060 26082 26125
refl 26075
law 26127
subst 26078 26074 26060 26126 26128
+ 26020 1
+ 421 26120
= 26130 26131
spec 26111 26002 26112
spec 26132 51 26133
subst 26059 26075 26061 26129 26134
subst 26059 26061 26051 26073 26135
refl 26055
law 26137
subst 26058 26054 26051 26136 26138
+ 26021 1
+ 5 26130
= 26140 26141
spec 22 26003 9364
spec 26142 51 26143
subst 26050 26055 26052 26139 26144
subst 26050 26052 26042 26053 26145
refl 26046
law 26147
subst 26049 26045 26042 26146 26148
+ 26022 1
+ 5 26140
= 26150 26151
spec 22 26004 9364
spec 26152 51 26153
subst 26041 26046 26043 26149 26154
subst 26041 26043 26033 26044 26155
refl 26037
law 26157
subst 26040 26036 26033 26156 26158
+ 26023 1
+ 5 26150
= 26160 26161
spec 22 26005 9364
spec 26162 51 26163
subst 26032 26037 26034 26159 26164
subst 26032 26034 26007 26035 26165
refl 26028
law 26167
subst 26031 26027 26007 26166 26168
+ 26024 1
+ 51 26160
= 26170 26171
spec 3260 26006 3261
spec 26172 51 26173
subst 26026 26028 26008 26169 26174
s 26007
= 1 26025
+ 26007 0
s 26178
+ 26024 0
s 26180
= 26181 193
add0 26007
law 26183
refl 26179
law 26185
subst 26182 26178 26007 26184 26186
addS 26007 0
law 26188
subst 26026 26179 26176 26187 26189
refl 26017
law 26191
subst 26177 26017 26176 26190 26192
= 26014 193
= 26013 1
+ 1 25993
+ 1 26196
+ 51 26197
* 313 26198
+ 5 421
+ 5 26200
+ 51 26201
* 3256 26202
= 26203 1
+ 1 26002
+ 26198 26205
+ 5 26019
+ 26202 26207
= 26208 1
+ 26197 26205
+ 51 26210
+ 26201 26207
+ 51 26212
= 26213 313
= 26212 1
+ 26196 26205
+ 1 26216
+ 26200 26207
+ 5 26218
= 26219 8
= 26218 1
+ 25993 26205
+ 1 26222
+ 421 26207
+ 5 26224
= 26225 8
+ 421 8
+ 5 26063
= 26227 26228
spec 26070 1 26071
spec 26229 26002 26230
refl 26223
law 26232
subst 26226 26222 26004 26231 26233
+ 26200 1
= 26235 26228
spec 22 25993 9364
spec 26236 26205 26237
subst 26221 26223 26005 26234 26238
refl 26217
law 26240
subst 26220 26216 26005 26239 26241
+ 26201 1
+ 5 26235
= 26243 26244
spec 22 26196 9364
spec 26245 26205 26246
subst 26215 26217 26006 26242 26247
refl 26211
law 26249
subst 26214 26210 26006 26248 26250
+ 26202 1
+ 51 26243
= 26252 26253
spec 3260 26197 3261
spec 26254 26205 26255
subst 26209 26211 26007 26251 26256
* 51 26198
* 1 26198
+ 26258 26259
* 51 26202
* 5 26202
+ 26261 26262
= 26263 1
+ 26198 26259
+ 26202 26262
= 26266 26252
= 26262 1
* 1 26197
+ 52 26269
* 5 26201
+ 9859 26271
= 26272 1
+ 1 26269
+ 5 26271
= 26275 8
= 26271 1
* 1 26196
+ 25993 26278
* 5 26200
+ 421 26280
= 26281 26063
* 5 8
+ 421 59
= 26283 26284
spec 73 1 23011
spec 26285 25993 26286
refl 26279
law 26288
subst 26282 26278 26001 26287 26289
spec 26285 26196 26286
subst 26277 26279 26002 26290 26291
refl 26274
law 26293
subst 26276 26269 26002 26292 26294
+ 1 26271
= 26272 26296
refl 26270
law 26298
subst 26297 52 1 14422 26299
subst 26273 26274 26205 26295 26300
spec 23025 26197 23026
subst 26268 26270 26205 26301 26302
refl 26265
law 26304
subst 26267 26259 26205 26303 26305
+ 1 26262
= 26263 26307
= 26261 1
* 51 26197
+ 3318 26310
* 51 26201
+ 3318 26312
= 26313 1
+ 51 26310
+ 51 26312
= 26316 313
= 26312 1
* 51 26196
+ 55 26319
* 51 26200
+ 244 26321
= 26322 1
+ 1 26319
+ 5 26321
= 26325 8
= 26321 1
* 51 25993
+ 55 26328
* 51 421
+ 244 26330
= 26331 1
+ 1 26328
+ 5 26330
= 26334 8
spec 56 25993 2565
refl 26333
law 26337
subst 26335 26328 25993 26336 26338
+ 1 26330
= 26331 26340
refl 26329
law 26342
subst 26341 55 1 16939 26343
subst 26332 26333 26196 26339 26344
spec 3344 1 3345
spec 3343 25993 26346
subst 26327 26329 26196 26345 26347
refl 26324
law 26349
subst 26326 26319 26196 26348 26350
+ 1 26321
= 26322 26352
refl 26320
law 26354
subst 26353 55 1 16939 26355
subst 26323 26324 26197 26351 26356
spec 3343 26196 26346
subst 26318 26320 26197 26357 26358
refl 26315
law 26360
subst 26317 26310 26197 26359 26361
+ 1 26312
= 26313 26363
refl 26311
law 26365
subst 26364 3318 51 3333 26366
subst 26314 26315 26198 26362 26367
spec 3340 26197 3346
subst 26309 26311 26198 26368 26369
refl 26260
law 26371
subst 26308 26258 26198 26370 26372
subst 26264 26265 26206 26306 26373
spec 3364 1 3365
spec 3363 26198 26375
subst 26204 26260 26206 26374 26376
subst 26204 26206 26007 26257 26377
* 313 26009
* 3256 26012
= 26380 3361
= 26012 1
* 313 313
* 3256 3256
= 26384 1
+ 313 26196
spec 3259 26196 25301
* 1 313
+ 3338 26388
* 51 3256
* 5 3256
+ 26390 26391
= 26392 1
+ 313 26388
+ 3256 26391
= 26395 3257
= 26391 1
+ 52 25993
+ 9859 421
+ 1 421
= 26399 26400
refl 26398
law 26402
subst 26401 52 1 14422 26403
spec 23025 1 23026
subst 26397 26398 26196 26404 26405
refl 26394
law 26407
subst 26396 26388 26196 26406 26408
+ 1 26391
= 26392 26410
= 26390 1
+ 3318 244
= 26413 1
+ 51 55
+ 51 244
= 26416 313
refl 26415
law 26418
subst 26417 55 1 16939 26419
+ 1 244
= 26413 26421
refl 3339
law 26423
subst 26422 3318 51 3333 26424
subst 26414 26415 313 26420 26425
spec 3340 1 3346
subst 26412 3339 313 26426 26427
refl 26389
law 26429
subst 26411 3338 313 26428 26430
subst 26393 26394 26386 26409 26431
spec 3363 313 26375
subst 26385 26389 26386 26432 26433
subst 26385 26386 26198 26387 26434
* 313 193
* 3256 6
= 26437 3361
refl 26436
law 26439
subst 26438 193 313 25320 26440
* 1 6
= 26012 26442
refl 26009
law 26444
subst 26443 193 313 25320 26445
subst 26382 26436 26383 26441 26446
subst 26382 26383 26198 26435 26447
refl 26379
law 26449
subst 26381 26009 26198 26448 26450
* 1 26012
= 26013 26452
refl 26010
law 26454
subst 26453 193 313 25320 26455
subst 26195 26379 26199 26451 26456
subst 26195 26199 26007 26378 26457
refl 26011
law 26459
subst 26194 26010 26007 26458 26460
subst 26016 26176 26017 26193 26461
subst 26016 26017 26008 26175 26462
subst 26015 26011 26008 26463 26460
+ 51 313
+ 51 26196
* 26465 26466
+ 51 3256
+ 51 26200
* 26468 26469
= 26470 1
+ 1 26205
+ 51 26472
+ 26466 26473
+ 5 26207
+ 51 26475
+ 26469 26476
= 26477 1
+ 26196 26473
+ 51 26479
+ 26200 26476
+ 51 26481
= 26482 313
= 26481 1
+ 25993 26473
+ 1 26485
+ 421 26476
+ 5 26487
= 26488 8
= 26487 1
+ 25993 26472
+ 51 26491
+ 421 26475
+ 51 26493
= 26494 313
= 26493 1
spec 26229 26205 26230
subst 26496 26223 26005 26234 26497
refl 26492
law 26499
subst 26495 26491 26005 26498 26500
spec 26065 26472 26072
subst 26490 26492 26033 26501 26502
refl 26486
law 26504
subst 26489 26485 26033 26503 26505
spec 26236 26473 26237
subst 26484 26486 26034 26506 26507
subst 26484 26034 26007 26035 26508
refl 26480
law 26510
subst 26483 26479 26007 26509 26511
+ 26469 1
+ 51 26235
= 26513 26514
spec 3260 26196 3261
spec 26515 26473 26516
subst 26478 26480 26008 26512 26517
* 51 26466
* 313 26466
+ 26519 26520
* 51 26469
* 3256 26469
+ 26522 26523
= 26524 1
+ 26466 26520
+ 26469 26523
= 26527 26513
= 26523 1
+ 1 26001
+ 26466 26530
+ 5 26018
+ 26469 26532
= 26533 1
+ 26196 26530
+ 51 26535
+ 26200 26532
+ 51 26537
= 26538 313
= 26537 1
+ 25993 26530
+ 1 26541
+ 421 26532
+ 5 26543
= 26544 8
spec 26229 26001 26230
refl 26542
law 26547
subst 26545 26541 26205 26546 26548
spec 26236 26530 26237
subst 26540 26542 26472 26549 26550
refl 26536
law 26552
subst 26539 26535 26472 26551 26553
spec 26515 26530 26516
subst 26534 26536 26473 26554 26555
* 1 26466
+ 26519 26557
* 5 26469
+ 26522 26559
= 26560 1
+ 26466 26557
+ 26469 26559
= 26563 26513
= 26559 1
+ 52 26278
+ 9859 26280
= 26567 1
+ 1 26278
+ 5 26280
= 26570 8
refl 26569
law 26572
subst 26571 26278 26001 26287 26573
+ 1 26280
= 26567 26575
refl 26566
law 26577
subst 26576 52 1 14422 26578
subst 26568 26569 26530 26574 26579
spec 23025 26196 23026
subst 26565 26566 26530 26580 26581
refl 26562
law 26583
subst 26564 26557 26530 26582 26584
+ 1 26559
= 26560 26586
= 26522 1
+ 3318 26319
+ 3318 26321
= 26590 1
+ 51 26319
+ 51 26321
= 26593 313
refl 26592
law 26595
subst 26594 26319 26196 26348 26596
= 26590 26352
refl 26589
law 26599
subst 26598 3318 51 3333 26600
subst 26591 26592 26466 26597 26601
spec 3340 26196 3346
subst 26588 26589 26466 26602 26603
refl 26558
law 26605
subst 26587 26519 26466 26604 26606
subst 26561 26562 26531 26585 26607
spec 3363 26466 26375
subst 26529 26558 26531 26608 26609
subst 26529 26531 26473 26556 26610
refl 26526
law 26612
subst 26528 26520 26473 26611 26613
+ 1 26523
= 26524 26615
refl 26521
law 26617
subst 26616 26519 26466 26604 26618
subst 26525 26526 26474 26614 26619
* 26468 1
+ 55 3361
= 26621 26622
spec 3364 313 3365
spec 26623 26466 26624
subst 26471 26521 26474 26620 26625
subst 26471 26474 26008 26518 26626
* 193 1
s 26628
* 26465 26629
* 26468 25998
= 26631 26621
= 25998 1
+ 26196 51
+ 26200 51
= 26635 1
+ 51 25993
+ 1 26637
spec 9352 25993 9354
+ 25993 51
+ 1 26640
+ 421 51
+ 5 26642
= 26643 8
= 26063 26400
spec 15 25993 2565
spec 26645 51 26646
refl 26641
law 26648
subst 26644 26640 26637 26647 26649
spec 26236 51 26237
subst 26636 26641 26638 26650 26651
subst 26636 26638 26466 26639 26652
s 26196
= 1 26635
+ 26196 0
s 26656
+ 26200 0
s 26658
= 26659 193
add0 26196
law 26661
refl 26657
law 26663
subst 26660 26656 26196 26662 26664
addS 26196 0
law 26666
subst 26636 26657 26654 26665 26667
refl 26634
law 26669
subst 26655 26634 26654 26668 26670
= 25998 193
= 25997 1
* 313 1
* 3256 5
= 26675 1
+ 55 25993
+ 244 421
= 26678 26400
refl 26677
law 26680
subst 26679 55 1 16939 26681
spec 3363 1 26375
subst 26676 26677 26196 26682 26683
= 25997 64
refl 26628
law 26686
subst 26685 193 313 25320 26687
subst 26673 26674 26196 26684 26688
refl 26629
law 26690
subst 26672 26628 26196 26689 26691
subst 26633 26654 26634 26671 26692
subst 26633 26634 26466 26653 26693
refl 26630
law 26695
subst 26632 26629 26466 26694 26696
* 1 25998
= 25999 26698
s 193
= 20063 1
+ 313 51
+ 3256 51
= 26703 1
+ 51 12589
+ 51 5244
= 26706 313
refl 26705
law 26708
subst 26707 12589 313 25306 26709
spec 3259 51 25301
subst 26704 26705 26465 26710 26711
s 313
= 1 26703
+ 313 0
s 26715
+ 3256 0
s 26717
= 26718 193
add0 313
law 26720
refl 26716
law 26722
subst 26719 26715 313 26721 26723
addS 313 0
law 26725
subst 26704 26716 26713 26724 26726
refl 26702
law 26728
subst 26714 26702 26713 26727 26729
= 20063 193
refl 26700
law 26732
subst 26731 193 313 25320 26733
subst 26701 26713 26702 26730 26734
subst 26701 26702 26465 26712 26735
* 26700 26629
refl 26737
law 26738
subst 26699 26700 26465 26736 26739
subst 26000 26630 26467 26697 26740
subst 26000 26467 26008 26627 26741
subst 26000 26008 26011 26464 26742
subst 25996 193 5 9090 26743
mp 25989 25990 26744
intro 26745
mp 25986 2565 26746
intro 26747
gen 26748
mp 196 9068 26749
intro 26750
dne 26751
intro 26752
gen 26753
mp 429 25980 26754
intro 26755
mp 192 13060 9015
intro 26757
gen 26758
mp 420 26756 26759
intro 26760
imp 407 89
all 26762
= 21682 17
imp 26764 89
all 26765
imp 26766 89
imp 26767 89
imp 691 26768
imp 26769 89
imp 26770 89
all 26771
imp 26772 89
* 193 5
spec 397 26774 2565
spec 26773 17 26775
imp 699 89
all 26777
imp 26778 89
spec 26777 1 2565
imp 21689 699
* 459 1
+ 26782 5
= 26783 590
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
imp 19570 26788
imp 26789 89
imp 26790 19579
all 26791
= 400 597
imp 26793 89
all 26794
imp 26795 89
imp 26796 89
imp 268 26797
imp 26798 89
= 597 270
imp 26800 89
all 26801
imp 26802 89
imp 26803 89
imp 268 26804
imp 26805 89
imp 26799 26806
all 26807
all 26808
spec 411 112 2565
spec 26809 17 26810
spec 26792 5 26811
spec 26781 1 26812
mp 407 26813 2565
mp 277 26780 26814
intro 26815
mp 26779 2565 26816
intro 26817
gen 26818
mp 26763 26776 26819
intro 26820
dne 26821
gen 26822
gen 26823
gen 26824
mp 418 26761 26825
intro 26826
mp 406 2565 21828
intro 26828
dne 26829
mp 268 2565 26830
mp 404 2565 2565
intro 26832
intro 26833
mp 406 2565 26834
intro 26835
dne 26836
spec 542 1 2565
= 1 21841
subst 26839 400 127 2565 21849
subst 8741 400 270 21850 26840
mp 271 26838 26841
intro 26842
mp 544 2565 26843
intro 26844
gen 26845
mp 403 26837 26846
intro 26847
dne 26848
mp 274 26831 26849
intro 26850
intro 26851
gen 26852
gen 26853
gen 26854
gen 26855
mp 412 26827 26856
intro 26857
= 386 168
imp 26859 89
all 26860
imp 26861 89
imp 26862 89
imp 384 26863
imp 26864 89
imp 26865 89
all 26866
imp 26867 89
imp 396 26868
all 26869
= 9095 0
imp 26871 89
all 26872
imp 26873 89
imp 26874 89
imp 9094 26875
imp 26876 89
imp 26877 89
all 26878
imp 26879 89
ind 396
+ 58 0
= 26882 0
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 317 26887
imp 26888 89
spec 26878 0 2565
mp 317 2565 25266
* 193 0
+ 26892 0
= 26893 0
spec 26884 0 2565
* 6 0
+ 26896 0
= 26897 1
mul0 193
law 26899
add0 26892
law 26901
subst 26898 26892 0 26900 26902
mp 26894 26895 26903
intro 26904
mp 26886 26891 26905
intro 26906
mp 26889 26890 26907
intro 26908
mp 26880 26881 26909
+ 646 5
= 26911 380
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
imp 9110 26916
imp 26917 89
imp 26918 89
all 26919
imp 26920 89
mp 390 2565 2565
intro 26922
intro 26923
mp 392 2565 26924
intro 26925
dne 26926
+ 14526 5
= 26928 636
imp 26929 89
all 26930
imp 26931 89
imp 26932 89
imp 9125 26933
imp 26934 89
imp 26935 89
all 26936
imp 26937 89
= 6 380
imp 26939 89
= 13491 636
imp 26941 89
all 26942
imp 26943 89
+ 646 168
= 26945 380
imp 26946 89
all 26947
imp 26948 89
imp 26949 89
imp 26944 26950
imp 26951 89
spec 26936 6 2565
imp 5243 89
imp 26954 13561
imp 3080 26955
spec 210 6 2565
spec 26956 380 26957
mp 21047 26958 2565
mp 26940 26959 2565
mp 26944 2565 26960
+ 385 6
= 26962 168
spec 26947 1 2565
+ 643 168
= 26965 1
s 386
s 21871
= 26968 193
refl 26967
law 26970
subst 26969 386 17 2565 26971
addS 385 5
law 26973
subst 26966 26967 168 26972 26974
mp 26963 26964 26975
intro 26976
mp 26949 26961 26977
intro 26978
mp 26952 26953 26979
intro 26980
mp 26938 2565 26981
intro 26982
+ 646 0
= 26984 380
imp 26985 89
all 26986
imp 26987 89
imp 26988 89
imp 8696 26989
imp 26990 89
spec 26936 0 2565
spec 317 112 2565
mp 8696 2565 26993
* 380 193
+ 26995 0
= 26996 168
spec 26986 193 2565
+ 22264 0
= 26999 1
+ 385 380
= 22110 1
+ 64 1
+ 64 168
= 27003 27004
= 1 636
= 1 168
refl 6
law 27008
subst 27007 6 380 2565 27009
subst 27006 380 6 27010 5117
+ 58 6
refl 27012
law 27013
subst 27005 6 380 27011 27014
subst 27002 26962 168 26975 27015
mulS 380 1
law 27017
add0 26995
law 27019
subst 27000 26995 27001 27018 27020
subst 27000 27001 168 27016 27021
mp 26997 26998 27022
intro 27023
mp 26988 26994 27024
intro 27025
mp 26991 26992 27026
intro 27027
mp 26938 2565 27028
intro 27029
mp 26940 26983 27030
intro 27031
dne 27032
mp 26938 2565 27033
intro 27034
gen 27035
mp 389 26927 27036
intro 27037
dne 27038
intro 27039
mp 392 2565 22002
intro 27041
dne 27042
mp 384 27040 27043
mp 26921 2565 27044
intro 27045
gen 27046
mp 395 2565 27047
intro 27048
dne 27049
intro 27050
gen 27051
mp 26870 26910 27052
gen 27053
mp 398 26858 27054
intro 27055
imp 13566 365
imp 326 27057
all 27058
imp 27059 369
imp 27060 89
imp 27061 89
imp 326 27062
imp 27063 89
imp 27064 89
all 27065
imp 27066 89
imp 377 27067
all 27068
imp 12994 365
imp 326 27070
all 27071
imp 27072 200
imp 27073 89
imp 27074 89
imp 326 27075
imp 27076 89
imp 27077 89
all 27078
imp 27079 89
ind 377
= 59 168
imp 27082 89
all 27083
imp 27084 89
imp 12994 27085
imp 326 27086
all 27087
imp 102 89
imp 27088 27089
imp 27090 89
imp 27091 89
imp 317 27092
imp 27093 89
spec 27078 193 2565
= 313 0
imp 27096 89
all 27097
imp 27098 89
spec 181 0 2565
spec 8701 1 8702
spec 8700 0 27101
mp 326 27102 2565
mp 12994 27103 2565
mp 27099 27100 27104
intro 27105
dne 27106
intro 27107
intro 27108
gen 27109
mp 27088 2565 27110
mp 102 27111 21664
intro 27112
mp 27091 26891 27113
intro 27114
mp 27094 27095 27115
intro 27116
mp 27080 27081 27117
= 8 636
imp 27119 89
all 27120
imp 27121 89
imp 27122 365
imp 326 27123
all 27124
imp 710 89
imp 27125 27126
imp 27127 89
imp 27128 89
imp 326 27129
imp 27130 89
imp 27131 89
all 27132
imp 27133 89
* 5 168
= 313 27135
imp 27136 89
all 27137
imp 27138 89
= 59 9191
imp 27140 89
all 27141
imp 27142 89
imp 13566 27143
imp 326 27144
all 27145
= 113 27135
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
imp 27146 27151
imp 27152 89
imp 27153 89
imp 27139 27154
imp 27155 89
spec 27132 26442 2565
spec 333 1 2565
spec 332 6 27158
mp 326 27159 2565
spec 317 5 2565
mp 9035 27160 27161
mp 27139 2565 27162
imp 27007 89
= 70 112
imp 27165 89
all 27166
imp 27167 89
= 70 148
imp 27169 89
all 27170
imp 27171 89
imp 27168 27172
spec 346 1 2565
spec 345 5 27174
spec 27173 168 27175
imp 445 494
imp 326 27177
spec 27178 1 2565
mp 326 27179 2565
spec 348 17 24611
spec 209 168 24609
mp 13566 27182 2565
mp 27164 27183 2565
mp 384 27181 27184
mp 361 27180 27185
mp 365 27176 27186
mp 27143 2565 27187
intro 27188
= 64 27135
spec 27141 5 2565
= 4999 9191
subst 9010 1 168 2565 9012
= 385 3376
spec 66 168 2565
spec 27194 5 27195
subst 27192 168 1 27193 27196
mp 27190 27191 27197
intro 27198
mp 27143 2565 27199
intro 27200
mp 27164 27189 27201
intro 27202
dne 27203
intro 27204
intro 27205
gen 27206
mp 27146 2565 27207
= 8 27135
imp 27209 89
all 27210
imp 27211 89
spec 20845 1 20846
spec 22482 26442 27213
mp 121 27214 2565
spec 356 1 2565
spec 355 6 27216
mp 9035 27217 27161
mp 27212 27215 27218
mp 27150 27208 27219
intro 27220
mp 27153 27163 27221
intro 27222
mp 27156 27157 27223
intro 27224
intro 27225
mp 121 2565 2565
intro 27227
intro 27228
mp 370 2565 27229
intro 27230
dne 27231
mp 121 27226 27232
intro 27233
mp 368 2565 2565
intro 27235
intro 27236
mp 370 2565 27237
intro 27238
dne 27239
mp 368 27234 27240
intro 27241
mp 371 2565 2565
intro 27243
intro 27244
mp 373 2565 27245
intro 27246
dne 27247
mp 371 27242 27248
intro 27249
mp 373 2565 21012
intro 27251
dne 27252
mp 326 27250 27253
intro 27254
mp 374 27255 2565
mp 27134 2565 27256
intro 27257
gen 27258
mp 376 2565 27259
intro 27260
dne 27261
intro 27262
gen 27263
mp 27069 27118 27264
gen 27265
mp 379 27056 27266
intro 27267
+ 5213 1
= 27269 69
imp 27270 89
all 27271
imp 27272 89
= 25 5213
imp 27274 89
all 27275
imp 27276 89
= 113 5215
imp 27278 89
all 27279
imp 27280 89
+ 5215 1
= 27282 5
imp 27283 89
all 27284
imp 27285 89
imp 27286 121
imp 27281 27287
spec 22483 9859 22484
spec 27288 59 27289
= 5 9859
spec 6190 9859 6191
= 1 5213
refl 9859
law 27294
subst 27293 9859 5 9864 27295
mp 27291 27292 27296
mp 27277 27290 27297
= 27282 148
imp 27299 89
all 27300
imp 27301 89
imp 326 27302
imp 7858 27303
= 147 2240
imp 27305 89
all 27306
imp 27307 89
imp 108 27308
imp 7862 27309
all 27310
= 7873 148
imp 27312 89
all 27313
imp 27314 89
imp 108 27315
imp 8740 27316
all 27317
all 27318
spec 157 5 2565
spec 27319 5 27320
spec 27311 51 27321
spec 27304 1 27322
mp 14168 27323 21041
mp 326 27324 2565
mp 27273 27298 27325
intro 27326
gen 27327
gen 27328
mp 357 27268 27329
intro 27330
+ 3269 1
= 27332 5244
imp 27333 89
all 27334
imp 27335 89
= 6588 18
imp 27337 89
all 27338
imp 27339 89
imp 27340 2583
all 27341
spec 166 5 2565
spec 27342 1 27343
spec 164 51 27344
= 169 5244
imp 27346 89
all 27347
imp 27348 89
= 27332 168
imp 27350 89
all 27351
imp 27352 89
+ 3274 1
= 27354 380
imp 27355 89
all 27356
imp 27357 89
= 27354 5
imp 27359 89
all 27360
imp 27361 89
imp 3080 27362
imp 27358 27363
+ 7979 1
= 27365 17
imp 27366 89
all 27367
imp 27368 89
= 27365 5
imp 27370 89
all 27371
imp 27372 89
imp 108 27373
imp 27369 27374
all 27375
spec 125 5244 2565
spec 27376 6 27377
spec 27364 12589 27378
= 5244 6
imp 5249 27362
spec 110 5244 2565
spec 27381 6 27382
subst 27007 6 3256 5264 27009
subst 5249 3256 6 27384 5247
mp 27380 27383 27385
mp 27353 27379 27386
= 7 5244
imp 27388 89
all 27389
imp 27390 89
imp 186 3080
imp 8749 27392
spec 17938 193 17939
spec 27393 12589 27394
mp 173 27395 2565
= 193 12589
imp 25304 186
spec 110 193 2565
spec 27398 12589 27399
subst 25307 12589 313 25306 25318
subst 25304 313 12589 27401 25320
mp 27397 27400 27402
mp 27391 27396 27403
mp 27349 27387 27404
mp 27336 27345 27405
intro 27406
gen 27407
gen 27408
mp 350 27331 27409
intro 27410
= 5233 430
imp 27412 89
all 27413
imp 27414 89
* 112 64
= 27416 69
spec 27413 64 2565
* 127 4678
= 27419 1
* 335 5
* 2240 17
= 27422 4999
refl 27421
law 27424
subst 27423 335 17 2565 27425
= 1 27422
spec 16281 1 16282
spec 10136 5 27428
subst 27427 27421 27416 27429 27425
subst 27420 27421 69 27426 27430
mp 27417 27418 27431
intro 27432
mp 27415 2565 27433
intro 27434
gen 27435
mp 338 2565 27436
intro 27437
dne 27438
intro 27439
gen 27440
gen 27441
gen 27442
mp 347 27411 27443
intro 27444
+ 3318 1
= 27446 69
imp 27447 89
all 27448
imp 27449 89
= 313 3318
imp 27451 89
all 27452
imp 27453 89
= 27446 5
imp 27455 89
all 27456
imp 27457 89
imp 27458 326
imp 27454 27459
spec 8701 3318 8702
spec 27460 59 27461
= 51 3318
= 51 1
imp 27464 326
spec 110 51 2565
spec 27465 3318 27466
= 1 3318
refl 3318
law 27469
subst 27468 3318 51 3333 27470
mp 27463 27467 27471
mp 27454 27462 27472
= 27446 148
imp 27474 89
all 27475
imp 27476 89
imp 326 27477
imp 571 27478
= 22527 2240
imp 27480 89
all 27481
imp 27482 89
imp 108 27483
imp 441 27484
all 27485
spec 22542 5 22543
spec 27486 51 27487
spec 27479 1 27488
mp 322 27489 2565
mp 326 27490 2565
mp 27450 27473 27491
intro 27492
intro 27493
gen 27494
gen 27495
mp 334 27445 27496
intro 27497
gen 9041
mp 318 27498 27499
intro 27500
= 51 251
imp 27502 89
all 27503
imp 27504 89
imp 27505 89
imp 249 27506
imp 27507 89
= 51 270
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 268 27513
imp 27514 89
= 51 289
imp 27516 89
all 27517
imp 27518 89
imp 27519 89
imp 287 27520
imp 27521 89
imp 27515 27522
imp 262 27523
all 27524
all 27525
imp 27508 89
imp 27526 27527
imp 27528 89
imp 27529 89
imp 27508 27530
imp 27531 89
imp 27532 89
all 27533
imp 27534 89
spec 310 51 2565
s 3318
= 243 27537
imp 27538 89
all 27539
imp 27540 89
* 1 27537
+ 27542 51
= 51 27543
imp 27544 89
all 27545
imp 27546 89
imp 27547 89
imp 27541 27548
imp 27549 89
* 168 51
s 27551
= 7 27552
imp 27553 89
all 27554
imp 27555 89
* 1 27552
+ 27557 5
= 51 27558
imp 27559 89
all 27560
imp 27561 89
imp 27562 89
imp 27556 27563
imp 27564 89
* 281 51
s 27566
= 280 27567
imp 27568 89
all 27569
imp 27570 89
* 1 27567
+ 27572 278
= 51 27573
imp 27574 89
all 27575
imp 27576 89
imp 27577 89
imp 27571 27578
imp 27579 89
imp 27565 27580
imp 262 27581
all 27582
all 27583
imp 27550 89
imp 27584 27585
imp 27586 89
imp 27587 89
imp 27550 27588
imp 27589 89
spec 27533 51 2565
+ 242 0
= 27592 27537
spec 27539 0 2565
= 27592 1
= 1 27537
= 27537 1
= 27537 193
refl 27537
law 27599
subst 27598 3318 51 3333 27600
subst 27597 242 3305 3393 27601
subst 27596 27537 3305 27602 27600
+ 3305 0
add0 3305
law 27605
= 27592 12840
refl 27592
law 27608
subst 27607 242 3305 3393 27609
subst 27595 27604 3305 27606 27610
subst 27595 3305 27537 27603 27611
mp 27593 27594 27612
intro 27613
mp 27541 2565 27614
* 0 27537
+ 27616 51
= 51 27617
spec 27545 0 2565
= 1 27617
= 27617 1
+ 0 51
spec 3 51 2565
= 27617 12589
= 27616 1
* 0 3305
spec 49 3305 2565
= 27616 48
refl 27616
law 27629
subst 27628 27537 3305 27602 27630
subst 27625 27626 0 27627 27631
refl 27617
law 27633
subst 27624 27616 0 27632 27634
subst 27621 27622 51 27623 27635
subst 27620 27617 51 27636 27634
mp 27618 27619 27637
intro 27638
mp 27547 27615 27639
intro 27640
mp 27550 2565 27641
mp 27584 2565 21090
mp 27550 27643 27641
intro 27644
mp 27587 27642 27645
intro 27646
mp 27590 27591 27647
intro 27648
mp 27535 27536 27649
intro 27650
mp 312 27501 27651
intro 27652
mp 186 2565 22339
intro 27654
dne 27655
intro 27656
gen 27657
gen 27658
mp 241 27653 27659
intro 27660
imp 9010 89
spec 209 5 24609
mp 204 27663 12812
subst 9010 1 5 2565 9012
mp 104 6192 27665
mp 108 2565 27666
intro 27667
mp 27662 27664 27668
intro 27669
gen 27670
gen 27671
mp 237 27661 27672
intro 27673
imp 117 89
= 221 220
* 112 193
= 220 27677
imp 27678 13606
imp 1311 27679
= 27677 221
imp 27681 2246
imp 2583 27682
all 27683
spec 226 5 2565
spec 27684 17 27685
spec 27680 1 27686
imp 27126 445
spec 206 17 2565
spec 27688 5 27689
mp 27675 27690 2565
mp 457 27687 27691
* 112 6
= 1 27693
refl 220
law 27695
subst 27694 220 221 2565 27696
mp 27676 27692 27697
subst 2207 5 17 27698 9003
mp 37 2565 27699
intro 27700
= 27677 220
imp 27702 13604
imp 132 27703
* 127 193
= 27705 221
imp 27706 8506
imp 2563 27707
all 27708
spec 226 17 2565
spec 27709 5 27710
spec 27704 1 27711
mp 117 27712 2565
mp 222 27713 2565
mp 37 2565 27714
intro 27715
mp 27675 27701 27716
intro 27717
dne 27718
intro 27719
gen 27720
gen 27721
gen 27722
mp 230 27674 27723
intro 27724
= 26442 0
= 127 128
= 1 6107
refl 3279
law 27729
subst 27728 3279 112 6329 27730
subst 27727 0 1 9013 27731
subst 5087 113 17 2565 27732
intro 27733
= 27003 0
= 5100 0
imp 27736 191
spec 218 64 2565
spec 27737 1 27738
+ 4678 5
= 27740 1
= 1 27135
mulS 1 5
law 27743
refl 26442
law 27745
subst 27742 26442 27003 27744 27746
subst 27741 26442 0 2565 27747
mp 27735 27739 27748
mp 191 27734 27749
intro 27750
+ 27693 26442
+ 27693 0
= 27752 27753
+ 1 27135
= 27755 12840
= 27135 0
imp 27756 27757
+ 1 9191
= 27759 13
= 9191 5
imp 27760 27761
all 27762
spec 46 26442 2565
spec 27763 0 27764
spec 27758 27693 27765
* 127 168
+ 27767 27135
= 27768 1
* 113 6
* 5175 168
= 27771 1
+ 27767 0
= 1 27773
add0 27693
law 27775
refl 27753
law 27777
subst 27774 27753 27693 27776 27778
= 1 27767
refl 27693
law 27781
subst 27780 27693 2512 2565 27782
subst 5207 27693 27753 27779 27783
= 27771 2089
refl 27770
law 27786
subst 27785 113 17 2565 27787
subst 27772 2512 27753 27784 27788
+ 4986 112
+ 64 27790
+ 1 27791
= 1 27771
* 3270 3256
* 9292 3231
= 27795 1
+ 1 64
+ 27797 27790
+ 25531 1
+ 5 5100
= 27799 27800
spec 22 64 9364
spec 27801 27790 27802
* 1 3256
* 112 3256
+ 27804 27805
* 5 3231
* 127 3231
+ 27807 27808
= 27809 1
+ 27797 27805
+ 25531 27808
= 27812 27799
= 27808 1
+ 112 4986
spec 9259 4986 9260
+ 5215 148
* 127 51
+ 27818 146
= 27819 1
+ 112 148
+ 127 146
= 27822 128
refl 27821
law 27824
subst 27823 148 4986 12591 27825
= 27819 12738
spec 53 112 2565
refl 27817
law 27829
subst 27827 5215 112 27828 27830
subst 27820 27821 27815 27826 27831
* 127 313
+ 27818 5233
= 27833 27834
spec 25606 51 25607
spec 27835 5 27836
subst 27814 27817 27815 27832 27837
subst 27814 27815 27790 27816 27838
refl 27811
law 27840
subst 27813 27805 27790 27839 27841
+ 1 27808
= 27809 27843
= 27807 1
+ 52 64
+ 9859 4678
= 27847 5089
refl 27846
law 27849
subst 27848 52 1 14422 27850
spec 23025 5 23026
subst 27845 27846 27797 27851 27852
refl 27806
law 27854
subst 27844 27804 27797 27853 27855
subst 27810 27811 27798 27842 27856
spec 9323 3256 9325
subst 27796 27806 27798 27857 27858
subst 27796 27798 27792 27803 27859
* 3270 6
* 9292 168
= 27862 9321
refl 27861
law 27864
subst 27863 6 3256 5264 27865
subst 27785 113 3270 9388 27787
subst 27772 27861 27794 27866 27867
subst 27772 27794 27792 27860 27868
subst 27793 27770 27792 27869 27787
+ 27790 27797
+ 9833 127
+ 27872 25531
= 27873 1
+ 64 112
+ 1 27875
+ 4986 27876
+ 4678 127
+ 5 27878
+ 9833 27879
= 27880 1
+ 4986 27875
+ 1 27882
+ 9833 27878
+ 5 27884
= 27885 8
+ 9833 5100
+ 4678 9836
= 27887 27888
spec 25711 64 25712
spec 27889 112 27890
refl 27883
law 27892
subst 27886 27882 27791 27891 27893
spec 25711 1 25712
spec 24761 27875 27895
subst 27881 27883 27792 27894 27896
+ 112 27797
+ 4986 27898
+ 127 25531
+ 9833 27900
= 27901 9836
= 27900 1
+ 112 64
+ 1 27904
+ 127 4678
+ 5 27906
= 27907 8
spec 9259 64 9260
refl 27905
law 27910
subst 27908 27904 27875 27909 27911
spec 3246 64 23334
subst 27903 27905 27876 27912 27913
refl 27899
law 27915
subst 27902 27898 27876 27914 27916
+ 27872 1
+ 9833 128
= 27918 27919
+ 15792 5
+ 27921 1
= 27922 25707
all 27923
spec 23 4986 2565
spec 27924 112 27925
spec 27920 27797 27926
subst 27874 27899 27877 27917 27927
subst 27874 27877 27792 27897 27928
+ 27790 26442
+ 27872 27135
= 27931 27918
= 27135 1
= 27135 59
subst 27934 6 3256 5264 27746
subst 27933 27804 27797 27853 27935
refl 27930
law 27937
subst 27932 26442 27797 27936 27938
= 27768 27755
= 27767 1
= 27767 5233
subst 27942 6 3256 5264 27782
subst 27941 27805 27790 27839 27943
refl 27752
law 27945
subst 27940 27693 27790 27944 27946
subst 27769 27930 27871 27939 27947
subst 27769 27871 27792 27929 27948
subst 27769 27792 27770 27870 27949
subst 27769 27770 27753 27789 27950
mp 27754 27766 27951
mp 27726 27751 27952
mp 13604 2565 27953
intro 27954
gen 27955
mp 116 2565 27956
intro 27957
dne 27958
intro 27959
intro 27960
gen 27961
gen 27962
gen 27963
mp 227 27725 27964
intro 27965
+ 5 193
= 27967 0
= 193 0
imp 27968 27969
imp 217 27970
all 27971
= 12840 0
imp 27973 1434
ind 217
mp 27974 27975 12858
= 9 0
nz 8
law 27978
s 18
= 27980 1
+ 17 6
= 1 27982
addS 5 1
law 27984
refl 27967
law 27986
subst 27983 27967 9 27985 27987
subst 27981 27967 0 2565 27988
mp 27977 27979 27989
intro 27990
dne 27991
intro 27992
intro 27993
gen 27994
mp 27972 27976 27995
gen 27996
mp 219 27966 27997
intro 27998
spec 20044 1 20045
mp 108 28000 2565
mp 187 28001 2565
mp 186 17941 28002
mp 204 28003 2565
mp 14163 17933 28004
intro 28005
dne 28006
intro 28007
intro 28008
gen 28009
gen 28010
mp 215 27999 28011
intro 28012
spec 1303 1 2565
= 13617 1
= 1 133
refl 135
law 28017
subst 28016 135 17 2565 28018
subst 2188 17 135 28019 3844
= 13617 128
+ 112 193
+ 127 6
= 1 28023
= 28023 1
+ 127 3256
= 28026 1
+ 51 5175
= 28028 313
refl 3242
law 28030
subst 28029 113 3270 9388 28031
+ 127 313
+ 51 128
= 28033 28034
spec 23326 51 23327
spec 28035 1 28036
subst 28027 3242 9290 28032 28037
= 28023 128
refl 28022
law 28040
subst 28039 193 313 25320 28041
subst 28025 3241 9290 28038 28042
subst 28024 28022 9290 28043 28041
+ 7970 5
= 28045 1
+ 7970 1
= 28047 28034
spec 3260 112 3261
spec 28048 1 28049
subst 28046 3242 9290 28032 28050
= 13617 13
refl 740
law 28053
subst 28052 380 3233 9274 28054
subst 28015 3254 9290 28051 28055
subst 28015 9290 28022 28044 28056
subst 28021 193 5 9090 28057
subst 28015 135 17 28020 28058
mp 1264 28014 28059
intro 28060
mp 1305 2565 28061
intro 28062
gen 28063
mp 196 13061 28064
intro 28065
dne 28066
mp 1267 2565 28067
intro 28068
= 112 113
= 1 3279
refl 3277
law 28072
subst 28071 3277 17 3283 28073
subst 28070 0 1 9013 28074
subst 8487 25 5 2565 28075
mp 37 2565 28076
intro 28077
dne 28078
mp 1267 2565 28079
intro 28080
mp 192 28069 28081
intro 28082
dne 28083
mp 1267 2565 28084
intro 28085
gen 28086
mp 107 2565 28087
intro 28088
dne 28089
intro 28090
intro 28091
gen 28092
gen 28093
mp 211 28013 28094
intro 28095
imp 238 13500
all 28097
imp 206 28098
all 28099
imp 97 89
imp 28101 12994
all 28102
ind 206
mp 97 2565 3846
intro 28105
dne 28106
intro 28107
gen 28108
mp 28103 28104 28109
spec 175 1 2565
spec 174 17 28111
spec 27688 1 2565
imp 710 8724
spec 175 17 2565
spec 28114 1 28115
mp 121 28116 2565
subst 3085 193 5 9090 28117
mp 1267 2565 28118
intro 28119
mp 369 28113 28120
mp 361 28112 28121
subst 27122 193 5 9090 28122
mp 12882 2565 28123
intro 28124
gen 28125
mp 196 13061 28126
intro 28127
dne 28128
mp 13500 2565 28129
intro 28130
spec 97 6 2565
subst 13566 0 1 9013 28132
mp 13500 2565 28133
intro 28134
mp 192 28131 28135
intro 28136
dne 28137
intro 28138
gen 28139
intro 28140
gen 28141
mp 28100 28110 28142
mp 207 28096 28143
intro 28144
imp 27969 89
= 6 193
imp 28147 89
all 28148
imp 28149 89
imp 28146 28150
imp 198 28151
all 28152
imp 1434 89
= 0 193
imp 28155 89
all 28156
imp 28157 89
imp 28154 28158
ind 198
mp 1434 2565 8416
intro 28161
dne 28162
intro 28163
mp 28159 28160 28164
= 193 193
spec 28148 1 2565
refl 193
law 28168
mp 28166 28167 28169
intro 28170
intro 28171
intro 28172
gen 28173
mp 28153 28165 28174
mp 199 28145 28175
intro 28176
spec 110 1 2565
spec 109 5 28178
subst 2207 5 1 2565 9003
mp 9010 28179 28180
mp 204 17942 28181
mp 14163 17933 28182
intro 28183
intro 28184
gen 28185
gen 28186
mp 190 28177 28187
intro 28188
nz 1
law 28190
= 27967 5250
+ 1 6
= 28193 12840
= 6 0
imp 28194 28195
+ 1 168
= 28197 13
= 168 5
imp 28198 28199
all 28200
spec 46 193 2565
spec 28201 0 28202
spec 28196 5 28203
= 27982 1
= 1 3277
refl 5250
law 28207
subst 28206 5250 5 5254 28208
subst 25280 5 5250 28209 2565
+ 17 3256
= 28211 1
+ 17 313
= 28213 25289
spec 23171 51 23172
spec 28214 1 28215
subst 28212 3258 25277 25287 28216
= 27982 25
subst 28218 193 313 25320 27987
subst 28205 9351 25277 28217 28219
subst 28205 25277 7 25299 28220
subst 28205 7 5250 28210 28221
mp 28192 28204 28222
mp 27969 28191 28223
mp 89 2565 28224
intro 28225
gen 28226
mp 179 2565 28227
intro 28228
dne 28229
intro 28230
gen 28231
mp 182 28189 28232
intro 28233
spec 8747 1 2565
= 5348 193
= 1 135
refl 25
law 28238
subst 28237 25 5 2565 28239
subst 2207 5 25 28240 9003
= 5348 1
+ 51 42
s 25
= 1 5349
= 5349 1
+ 42 51
+ 5 112
+ 28248 51
= 28249 1
+ 1 3231
spec 9352 17 9354
+ 1 3269
+ 5 3274
= 28254 8
refl 28253
law 28256
subst 28255 3269 3231 3273 28257
+ 28248 1
= 28259 23169
spec 22 17 9364
spec 28260 51 28261
subst 28250 28253 28251 28258 28262
subst 28250 28251 28243 28252 28263
s 42
= 1 28249
+ 42 0
s 28267
+ 28248 0
s 28269
= 28270 193
add0 42
law 28272
refl 28268
law 28274
subst 28271 28267 42 28273 28275
addS 42 0
law 28277
subst 28250 28268 28265 28276 28278
refl 28247
law 28280
subst 28266 28247 28265 28279 28281
= 5349 193
spec 3271 1 3272
refl 28244
law 28285
subst 28283 25 42 28284 28286
subst 28246 28265 28247 28282 28287
subst 28246 28247 28243 28264 28288
subst 28245 28244 28243 28289 28286
+ 3233 5
= 28291 1
+ 51 135
= 28293 313
refl 25289
law 28295
subst 28294 25 42 28284 28296
spec 3255 1 3262
subst 28292 25289 28243 28297 28298
= 5348 13
refl 169
law 28301
subst 28300 168 3231 3293 28302
subst 28242 25288 28243 28299 28303
subst 28242 28243 28244 28290 28304
subst 28236 25 5 28241 28305
mp 170 28235 28306
intro 28307
mp 8749 2565 28308
intro 28309
gen 28310
mp 107 2565 28311
intro 28312
dne 28313
intro 28314
gen 28315
gen 28316
mp 176 28234 28317
intro 28318
spec 130 1 2565
+ 113 5
= 28321 18
= 6588 113
= 5175 112
imp 28323 28324
= 2347 8
= 2346 5
imp 28326 28327
all 28328
spec 40 113 2565
spec 28329 17 28330
spec 28325 5 28331
+ 5175 17
= 28333 1
+ 1 28248
+ 133 5
= 1 28336
= 28336 1
+ 17 127
+ 28339 5
= 28340 1
+ 5 3270
spec 32 112 23187
+ 17 5175
= 28344 25
refl 23169
law 28346
subst 28345 113 3270 9388 28347
+ 28339 1
+ 17 128
= 28349 28350
spec 9841 112 9842
spec 28351 1 28352
subst 28341 23169 28342 28348 28353
subst 28341 28342 28335 28343 28354
= 28336 13
spec 9259 5 9260
refl 159
law 28358
subst 28356 135 28248 28357 28359
subst 28338 28259 28335 28355 28360
subst 28337 159 28335 28361 28359
+ 3270 5
+ 9292 17
= 28364 1
+ 1 135
+ 5 133
= 28367 8
refl 28366
law 28369
subst 28368 135 28248 28357 28370
spec 9363 5 9365
subst 28365 28366 28335 28371 28372
= 28333 42
refl 28321
law 28375
subst 28374 113 3270 9388 28376
subst 28334 28363 28335 28373 28377
subst 28334 28335 159 28362 28378
subst 28334 159 18 2565 28379
mp 28322 28332 28380
mp 114 28320 28381
intro 28382
mp 132 2565 28383
intro 28384
gen 28385
mp 162 2565 28386
intro 28387
dne 28388
intro 28389
gen 28390
gen 28391
gen 28392
mp 167 28319 28393
intro 28394
= 12669 146
imp 28396 89
all 28397
imp 28398 89
= 12681 12516
imp 28400 89
all 28401
imp 28402 89
+ 4986 5233
+ 12516 28404
= 28405 146
spec 28401 28404 2565
+ 9833 64
+ 12534 28408
= 28409 5092
= 1 5488
refl 553
law 28412
subst 28411 553 127 2565 28413
subst 8314 127 553 28414 8858
* 5488 5
+ 9833 28416
+ 12534 28417
* 5488 1
= 28418 28419
subst 9216 113 17 2565 9230
subst 2188 17 113 28421 3844
= 28418 1
+ 4986 15792
+ 8911 28424
+ 64 28425
* 553 113
* 5488 5175
= 1 28428
= 28428 1
* 7899 3270
+ 17 590
* 28432 9292
= 28433 1
+ 64 4986
+ 8911 15792
+ 28435 28436
+ 4678 9833
+ 12207 15809
+ 28438 28439
= 28440 1
+ 4986 28436
+ 64 28442
+ 9833 28439
+ 4678 28444
= 28445 5100
+ 9833 22855
+ 12207 9836
= 28447 28448
spec 25711 8911 25712
spec 28449 15792 28450
refl 28443
law 28452
subst 28446 28442 28425 28451 28453
+ 28438 1
= 28455 27888
spec 17391 4986 17392
spec 28456 28436 28457
subst 28441 28443 28426 28454 28458
* 5 3270
* 446 3270
+ 28460 28461
* 17 9292
* 590 9292
+ 28463 28464
= 28465 1
+ 28435 28461
+ 28438 28464
= 28468 28455
= 28464 1
+ 8316 12516
+ 8517 12534
= 28472 1
+ 8911 12516
+ 12207 12534
= 28475 22855
refl 28474
law 28477
subst 28476 12516 15792 16288 28478
+ 1 12534
= 28472 28480
refl 28471
law 28482
subst 28481 8316 8911 16332 28483
subst 28473 28474 28436 28479 28484
* 590 8
+ 8517 10131
= 28486 28487
spec 10332 1 10333
spec 28488 112 28489
subst 28470 28471 28436 28485 28490
refl 28467
law 28492
subst 28469 28461 28436 28491 28493
+ 1 28464
= 28465 28495
= 28463 1
+ 59 4986
+ 69 9833
= 28499 9862
refl 28498
law 28501
subst 28500 59 64 5002 28502
spec 72 112 16923
subst 28497 28498 28435 28503 28504
refl 28462
law 28506
subst 28496 28460 28435 28505 28507
subst 28466 28467 28437 28494 28508
* 28432 1
+ 70 10131
= 28510 28511
spec 9889 446 9890
spec 28512 3270 28513
subst 28434 28462 28437 28509 28514
subst 28434 28437 28426 28459 28515
* 7899 113
* 28432 5175
= 28518 28510
refl 28517
law 28520
subst 28519 113 3270 9388 28521
* 1 5175
= 28428 28523
spec 4667 5 4668
refl 28427
law 28526
subst 28524 553 7899 28525 28527
subst 28430 28517 28431 28522 28528
subst 28430 28431 28426 28516 28529
subst 28429 28427 28426 28530 28527
+ 8911 4986
+ 64 28532
+ 15792 28533
+ 12207 9833
+ 4678 28535
+ 15809 28536
= 28537 1
+ 15792 28532
+ 64 28539
+ 15809 28535
+ 4678 28541
= 28542 5100
= 28541 1
+ 15792 4986
+ 8911 28545
+ 15809 9833
+ 12207 28547
= 28548 22855
+ 15809 1
+ 1 15809
= 28550 28551
spec 15 15792 2565
spec 28552 4986 28553
refl 28546
law 28555
subst 28549 28545 28424 28554 28556
+ 15809 22855
+ 12207 28550
= 28558 28559
+ 10089 8
+ 10089 1
+ 5 28562
= 28561 28563
all 28564
spec 34 15792 2565
spec 28565 8911 28566
spec 28560 4986 28567
subst 28544 28546 28425 28557 28568
refl 28540
law 28570
subst 28543 28539 28425 28569 28571
+ 15809 5100
+ 4678 28550
= 28573 28574
spec 28565 64 28566
spec 28575 28532 28576
subst 28538 28540 28426 28572 28577
* 553 1
+ 4986 28579
+ 15792 28580
+ 15809 28417
= 28582 28550
= 28417 1
+ 64 8911
+ 4986 28585
+ 4678 12207
+ 9833 28587
= 28588 1
+ 4986 8911
+ 64 28590
+ 9833 12207
+ 4678 28592
= 28593 5100
spec 12586 8911 12587
refl 28591
law 28596
subst 28594 28590 28532 28595 28597
spec 27889 8911 27890
subst 28589 28591 28533 28598 28599
= 28417 9836
= 28416 1
* 7899 1
* 28432 5
= 28604 1
+ 59 8316
+ 69 8517
= 28607 1
+ 64 8316
+ 4678 8517
= 28610 5100
refl 28609
law 28612
subst 28611 8316 8911 16332 28613
= 28607 16937
refl 28606
law 28616
subst 28615 59 64 5002 28617
subst 28608 28609 28585 28614 28618
spec 28512 1 28513
subst 28605 28606 28585 28619 28620
= 28416 64
refl 28579
law 28623
subst 28622 553 7899 28525 28624
subst 28602 28603 28585 28621 28625
refl 28580
law 28627
subst 28601 28579 28585 28626 28628
subst 28584 28586 28533 28600 28629
refl 28581
law 28631
subst 28583 28580 28533 28630 28632
+ 1 28417
= 28418 28634
+ 12516 28580
refl 28636
law 28637
subst 28635 12516 15792 16288 28638
subst 28423 28581 28534 28633 28639
subst 28423 28534 28426 28578 28640
subst 28423 28426 28427 28531 28641
subst 28420 113 17 28422 28642
subst 28410 553 127 28415 28643
mp 28406 28407 28644
intro 28645
mp 28403 2565 28646
intro 28647
gen 28648
mp 116 2565 28649
intro 28650
dne 28651
mp 28399 2565 28652
intro 28653
gen 28654
mp 131 2565 28655
intro 28656
dne 28657
intro 28658
intro 28659
gen 28660
gen 28661
gen 28662
gen 28663
mp 158 28395 28664
intro 28665
+ 1177 1
= 28667 133
imp 28668 89
all 28669
imp 28670 89
+ 5334 1
= 28672 1177
imp 28673 89
all 28674
imp 28675 89
+ 1177 8
= 28677 133
spec 28674 8 2565
+ 5334 18
= 28680 3270
= 28680 5489
= 28680 1
+ 112 446
+ 5 28684
+ 1 28685
+ 553 113
+ 5488 5175
= 1 28688
= 28688 1
+ 7899 3270
+ 28432 9292
= 28692 1
+ 1 28684
+ 5 28694
spec 32 28684 23187
+ 446 3270
+ 5 28697
+ 590 9292
+ 17 28699
= 28700 25
= 28699 1
+ 1 1177
+ 5 5334
= 28704 8
spec 4667 112 4668
refl 28703
law 28707
subst 28705 1177 28684 28706 28708
spec 6637 1 6638
spec 8009 112 28710
subst 28702 28703 28694 28709 28711
refl 28698
law 28713
subst 28701 28697 28694 28712 28714
+ 28432 1
+ 17 1030
= 28716 28717
spec 9841 446 9842
spec 28718 3270 28719
subst 28693 28698 28695 28715 28720
subst 28693 28695 28686 28696 28721
+ 7899 113
+ 28432 5175
= 28724 28716
refl 28723
law 28726
subst 28725 113 3270 9388 28727
+ 1 5175
= 28688 28729
refl 28687
law 28731
subst 28730 553 7899 28525 28732
subst 28690 28723 28691 28728 28733
subst 28690 28691 28686 28722 28734
subst 28689 28687 28686 28735 28732
+ 28684 13
+ 127 590
+ 28738 9826
= 28739 1
+ 1 7899
+ 112 28741
+ 5 28432
+ 127 28743
= 28744 1
+ 112 7899
+ 1 28746
+ 127 28432
+ 5 28748
= 28749 8
+ 127 25
= 28751 28350
spec 23326 5 23327
spec 28752 446 28753
refl 28747
law 28755
subst 28750 28746 28685 28754 28756
spec 3246 7899 23334
subst 28745 28747 28686 28757 28758
+ 446 13
+ 112 28760
+ 590 9826
+ 127 28762
= 28763 128
= 28762 1
+ 1 553
+ 5 5488
= 28767 8
refl 28766
law 28769
subst 28768 553 7899 28525 28770
spec 8009 5 28710
subst 28765 28766 28741 28771 28772
refl 28761
law 28774
subst 28764 28760 28741 28773 28775
+ 28738 1
+ 127 1030
= 28777 28778
= 5415 23323
all 28780
spec 23 112 2565
spec 28781 446 28782
spec 28779 13 28783
subst 28740 28761 28742 28776 28784
subst 28740 28742 28686 28759 28785
+ 28684 8
+ 28738 18
= 28788 28777
refl 28787
law 28790
subst 28789 8 13 23129 28791
+ 1 18
= 28680 28793
refl 28677
law 28795
subst 28794 1177 28684 28706 28796
subst 28683 28787 28737 28792 28797
subst 28683 28737 28686 28786 28798
subst 28683 28686 28687 28736 28799
subst 28682 113 17 28422 28800
subst 28681 553 127 28415 28801
mp 28678 28679 28802
intro 28803
mp 28676 2565 28804
intro 28805
gen 28806
mp 116 2565 28807
intro 28808
dne 28809
mp 28671 2565 28810
intro 28811
gen 28812
mp 131 2565 28813
intro 28814
dne 28815
intro 28816
intro 28817
gen 28818
gen 28819
gen 28820
gen 28821
mp 145 28666 28822
intro 28823
= 3244 17
spec 8738 8 2565
+ 446 18
= 28827 1
= 28827 13
= 1 2346
subst 28830 5175 112 2565 20692
subst 8246 112 5175 28831 13295
+ 1 9292
+ 2346 5
= 1 28834
= 28834 1
+ 6565 5
= 28837 1
+ 5 7928
spec 32 127 23187
+ 17 553
= 28841 25
refl 3245
law 28843
subst 28842 128 7928 7933 28844
+ 6565 1
+ 17 2155
= 28846 28847
spec 9841 127 9842
spec 28848 1 28849
subst 28838 3245 28839 28845 28850
subst 28838 28839 28833 28840 28851
= 28834 13
spec 7931 5 7932
refl 6588
law 28855
subst 28853 5175 9292 28854 28856
subst 28836 9362 28833 28852 28857
subst 28835 6588 28833 28858 28856
+ 127 13
+ 446 9826
= 28861 1
+ 5 2346
= 28863 8
refl 28729
law 28865
subst 28864 5175 9292 28854 28866
spec 8010 1 8011
spec 23325 5 28868
subst 28862 28729 28833 28867 28869
= 28827 2155
refl 3244
law 28872
subst 28871 8 13 23129 28873
subst 28828 28860 28833 28870 28874
subst 28828 28833 6588 28859 28875
subst 28829 5175 112 28832 28876
subst 28828 113 17 28422 28877
mp 28825 28826 28878
intro 28879
mp 8740 2565 28880
intro 28881
gen 28882
mp 116 2565 28883
intro 28884
dne 28885
mp 2583 2565 28886
intro 28887
gen 28888
mp 116 2565 28889
intro 28890
dne 28891
intro 28892
intro 28893
gen 28894
gen 28895
gen 28896
mp 126 28824 28897
intro 28898
spec 106 0 2565
= 3277 1
subst 28901 5 1 2565 5254
mp 12848 28900 28902
intro 28903
intro 28904
gen 28905
gen 28906
mp 111 28899 28907
intro 28908
= 12589 193
spec 100 51 2565
= 1 6
subst 28912 193 313 25320 28169
subst 25308 313 193 28913 25306
mp 28910 28911 28914
intro 28915
gen 28916
mp 103 28909 28917
intro 28918
spec 95 1 2565
mp 3 28920 8436
intro 28921
gen 28922
mp 98 28919 28923
intro 28924
= 12840 1
spec 90 0 2565
mp 28926 28927 12854
intro 28928
gen 28929
mp 93 28925 28930
intro 28931
* 69 193
* 17 221
= 28933 28934
imp 84 28935
all 28936
* 5 12484
= 1496 28938
ind 84
* 69 0
= 28941 1
* 5 0
* 17 0
= 28944 70
= 1 28943
mul0 1
law 28947
refl 12484
law 28949
subst 28946 12484 0 28948 28950
refl 28943
law 28952
subst 28945 0 12484 28951 28953
= 1 28944
mul0 5
law 28956
subst 28955 28943 0 28957 28953
subst 8407 28943 28938 28954 28958
mul0 59
law 28960
subst 28942 0 28938 28959 28961
mp 28939 28940 28962
* 430 6
= 28964 1
+ 82 69
* 430 5
+ 28967 430
= 28968 1
+ 83 69
+ 25922 430
= 28971 1
+ 59 5
* 17 28973
+ 69 17
* 112 28975
= 28976 335
= 1 2512
mulS 5 1
law 28979
refl 221
law 28981
subst 28978 221 28973 28980 28982
refl 28974
law 28984
subst 28977 28973 221 28983 28985
= 1 28976
* 112 2174
+ 25922 335
= 28988 28989
spec 5236 59 5237
spec 28990 5 28991
subst 28987 28974 28970 28992 28985
subst 28972 28974 28934 28986 28993
= 28968 5222
refl 28966
law 28996
subst 28995 82 83 2565 28997
subst 28969 28970 28934 28994 28998
mulS 69 1
law 29000
subst 28965 28966 28934 28999 29001
intro 29002
gen 29003
mp 28937 28963 29004
gen 29005
gen 29006
mp 87 28932 29007
intro 29008
* 5182 5
= 29010 1
* 1 18
* 5 5182
= 29013 1
+ 4999 64
+ 4986 4678
= 29016 1
+ 70 64
+ 148 4678
= 29019 9069
spec 66 1 2565
spec 65 5 29021
refl 29018
law 29023
subst 29020 64 59 29022 29024
= 29016 5089
spec 65 17 29021
refl 29015
law 29028
subst 29026 4999 70 29027 29029
subst 29017 29018 77 29025 29030
* 5 113
+ 4986 59
= 29032 29033
spec 73 17 23011
spec 29034 5 29035
subst 29014 29015 77 29031 29036
* 5182 1
* 1 5182
= 29038 29039
spec 66 18 2565
spec 29040 1 29041
subst 29011 29012 77 29037 29042
gen 29043
gen 29044
gen 29045
mp 81 29009 29046
intro 29047
* 17 27967
+ 69 220
= 29049 29050
imp 72 29051
all 29052
* 5 12840
+ 59 28943
= 29054 29055
ind 72
* 17 5250
= 29058 1
= 69 1
+ 59 0
+ 69 0
= 29062 2174
refl 29061
law 29064
subst 29063 0 28943 28958 29065
= 1 29062
add0 59
law 29068
subst 29067 29061 59 29069 29065
subst 29060 29061 29055 29066 29070
= 29058 70
refl 29054
law 29073
subst 29072 12840 1 12854 29074
subst 29059 59 29055 29071 29075
mp 29056 29057 29076
* 112 27982
= 29078 1
* 17 9
* 112 27980
= 29081 1
+ 68 17
* 112 18
+ 29084 112
= 29085 1
+ 71 17
+ 430 148
+ 29088 112
= 29089 1
+ 70 17
+ 69 29091
+ 148 112
+ 430 29093
= 29094 2264
mulS 17 1
law 29096
subst 27694 220 29091 29097 27696
refl 29092
law 29099
subst 29095 29091 220 29098 29100
+ 29088 1
+ 430 9069
= 29102 29103
+ 8491 1
+ 2230 8
= 29105 29106
all 29107
spec 23 69 2565
spec 29108 70 29109
spec 29104 17 29110
subst 29090 29092 29050 29101 29111
= 29085 3270
refl 29083
law 29114
subst 29113 68 71 2565 29115
subst 29086 29087 29050 29112 29116
mulS 17 8
law 29118
subst 29082 29083 29050 29117 29119
= 29078 335
refl 29049
law 29122
subst 29121 27967 9 27985 29123
subst 29079 29080 29050 29120 29124
intro 29125
gen 29126
mp 29053 29077 29127
gen 29128
gen 29129
mp 75 29048 29130
intro 29131
= 221 26774
imp 65 29133
all 29134
= 12484 48
ind 65
= 28943 1
subst 29138 0 48 9969 28948
mp 29136 29137 29139
= 2512 1
= 28975 1
+ 64 5
= 1 20060
spec 62 1 2565
spec 61 5 29145
refl 26774
law 29147
subst 29144 26774 29143 29146 29148
= 28975 42
refl 28973
law 29151
subst 29150 59 64 2565 29152
subst 29142 29143 26774 29149 29153
subst 29141 28973 26774 29154 28980
intro 29155
gen 29156
mp 29135 29140 29157
gen 29158
mp 67 29132 29159
intro 29160
* 6 193
+ 221 193
= 29162 29163
imp 61 29164
all 29165
+ 12484 0
= 26892 29167
ind 61
= 26896 1
+ 28943 0
= 1 29171
add0 12484
law 29173
refl 29167
law 29175
subst 29172 29167 12484 29174 29176
subst 8407 12484 29167 29177 28951
subst 29170 0 29167 29178 26900
mp 29168 29169 29179
* 168 6
= 29181 1
+ 278 168
= 29183 1
+ 60 6
+ 69 5
+ 29186 168
= 29187 1
+ 60 5
s 29189
+ 29186 17
s 29191
= 29192 1
+ 28973 1
s 29194
+ 28975 5
s 29196
= 29197 1
+ 28973 193
+ 28975 6
= 29200 28193
refl 29199
law 29202
subst 29201 28973 221 28983 29203
= 1 29200
addS 28973 1
law 29206
subst 29205 29199 29195 29207 29203
subst 29198 29199 29163 29204 29208
= 29192 193
+ 29186 1
+ 2174 5
= 29211 29212
+ 523 1
+ 2264 5
= 29214 29215
all 29216
spec 29 59 2565
spec 29217 1 29218
spec 29213 5 29219
refl 29190
law 29221
subst 29210 29189 29194 29220 29222
subst 29193 29195 29163 29209 29223
addS 60 5
law 29225
subst 29188 29190 29163 29224 29226
= 29183 28197
subst 29228 58 60 2565 27014
subst 29184 29185 29163 29227 29229
mulS 6 1
law 29231
subst 29182 27012 29163 29230 29232
intro 29233
gen 29234
mp 29166 29180 29235
gen 29236
mp 63 29161 29237
intro 29238
* 51 193
= 29240 193
imp 56 29241
all 29242
* 51 0
= 29244 0
ind 56
mul0 51
law 29247
mp 29245 29246 29248
* 51 6
= 29250 1
+ 55 51
+ 244 51
= 29253 1
+ 55 0
s 29255
+ 244 0
s 29257
= 29258 1
s 55
= 245 193
refl 29260
law 29262
subst 29261 55 1 2565 29263
= 29258 193
add0 55
law 29266
refl 29256
law 29268
subst 29265 29255 55 29267 29269
subst 29259 29260 193 29264 29270
addS 55 0
law 29272
subst 29254 29256 193 29271 29273
mulS 51 1
law 29275
subst 29251 29252 193 29274 29276
intro 29277
gen 29278
mp 29243 29249 29279
mp 57 29239 29280
intro 29281
= 9859 1
+ 12484 1
+ 28943 5
= 29285 1
= 29285 13
refl 29284
law 29288
subst 29287 12484 0 28948 29289
subst 29286 2 1 8436 29290
mulS 1 0
law 29292
subst 29283 29284 1 29291 29293
gen 29294
mp 54 29282 29295
intro 29296
* 0 193
= 29298 0
imp 49 29299
all 29300
* 0 0
= 29302 0
ind 49
mul0 0
law 29305
mp 29303 29304 29306
* 0 6
= 29308 1
+ 48 0
+ 8438 0
= 29311 1
add0 48
law 29313
subst 29312 48 0 2565 29314
mulS 0 1
law 29316
subst 29309 29310 0 29315 29317
intro 29318
gen 29319
mp 29301 29307 29320
mp 50 29297 29321
intro 29322
= 113 25
imp 29324 13604
= 128 8
imp 29326 8506
all 29327
spec 40 17 2565
spec 29328 5 29329
spec 29325 1 29330
= 135 1
= 28248 1
spec 14 5 25305
subst 29333 13 8 29334 2565
subst 29332 42 8 29335 28284
mp 36 29331 29336
intro 29337
gen 29338
gen 29339
gen 29340
mp 47 29323 29341
intro 29342
+ 17 193
= 29344 27967
imp 29345 37
imp 38 29346
all 29347
= 5250 12840
imp 29349 104
ind 38
subst 28901 12840 1 12854 2565
subst 2247 5250 1 29352 28209
intro 29353
mp 29350 29351 29354
= 28244 9
inj 25 8
law 29357
+ 112 6
= 29359 1
subst 29360 27967 9 27985 2565
= 1 29359
addS 17 1
law 29363
refl 29344
law 29365
subst 29362 29344 28244 29364 29366
subst 28246 29344 9 29361 29367
mp 29356 29358 29368
mp 36 2565 29369
intro 29370
intro 29371
gen 29372
mp 29348 29355 29373
gen 29374
gen 29375
mp 41 29343 29376
intro 29377
+ 112 18
= 29379 1
+ 5182 5
= 29381 1
+ 9826 1
+ 9828 1
= 29384 23581
spec 9841 17 9842
spec 29385 1 29386
= 29381 13
refl 19
law 29389
subst 29388 18 9826 9902 29390
subst 29382 29383 31 29387 29391
= 1 29381
+ 5182 1
= 29394 23580
spec 6590 5 6591
spec 29395 1 29396
subst 29393 19 20 29397 29390
subst 29380 19 31 29392 29398
gen 29399
gen 29400
gen 29401
mp 35 29378 29402
intro 29403
+ 17 13
+ 135 17
= 1 29406
spec 6590 1 6591
spec 9840 5 29408
refl 26
law 29410
subst 29407 26 29405 29409 29411
= 29379 113
refl 20
law 29414
subst 29413 8 13 23129 29415
subst 29380 29405 26 29412 29416
subst 29382 20 26 29417 29397
gen 29418
gen 29419
gen 29420
mp 30 29404 29421
intro 29422
+ 18 193
+ 17 27967
= 29424 29425
imp 21 29426
all 29427
+ 8 0
+ 5 12840
= 29429 29430
ind 21
+ 18 0
= 29433 1
= 18 25
= 1 5250
refl 12840
law 29437
subst 29436 12840 1 12854 29438
subst 29435 1 12840 29439 14047
add0 8
law 29441
subst 29434 8 29430 29440 29442
mp 29431 29432 29443
+ 5182 6
= 29445 1
s 19
s 29381
= 29448 1
s 20
s 29379
= 29451 1
+ 17 9
+ 112 27980
= 29454 113
refl 29453
law 29456
subst 29455 9 27967 27988 29457
= 1 29454
addS 17 8
law 29460
subst 29459 29453 29450 29461 29457
subst 29452 29453 29425 29458 29462
= 29448 193
refl 29447
law 29465
subst 29464 19 20 2565 29466
subst 29449 29450 29425 29463 29467
addS 18 1
law 29469
subst 29446 29447 29425 29468 29470
intro 29471
gen 29472
mp 29428 29444 29473
gen 29474
gen 29475
mp 24 29423 29476
intro 29477
= 27967 25272
imp 14 29479
all 29480
= 12840 2
ind 14
= 1 17581
refl 2
law 29485
subst 29484 2 1 8436 29486
subst 12848 1 2 29487 12854
mp 29482 29483 29488
s 13
= 1 25275
spec 11 1 2565
spec 10 5 29492
subst 29491 25272 29490 29493 25322
= 27980 193
refl 9
law 29496
subst 29495 8 13 2565 29497
subst 27981 29490 25272 29494 29498
subst 28205 9 25272 29499 27985
intro 29500
gen 29501
mp 29481 29489 29502
gen 29503
mp 16 29478 29504
intro 29505
+ 6 193
s 27967
= 29507 29508
imp 10 29509
all 29510
+ 193 0
= 29512 25309
ind 10
+ 6 0
= 29515 1
subst 28147 1 12840 29439 28169
add0 193
law 29518
subst 29516 193 25309 29517 29519
mp 29513 29514 29520
+ 168 6
= 29522 1
s 7
s 25278
= 29525 1
s 9
s 27980
= 29528 193
refl 29527
law 29530
subst 29529 9 27967 27988 29531
= 29525 193
refl 29524
law 29534
subst 29533 7 9 2565 29535
subst 29526 29527 29508 29532 29536
addS 6 1
law 29538
subst 29523 29524 29508 29537 29539
intro 29540
gen 29541
mp 29511 29521 29542
gen 29543
mp 12 29506 29544
intro 29545
+ 0 193
= 29547 193
imp 3 29548
all 29549
+ 0 0
= 29551 0
ind 3
mp 29552 29553 14106
+ 0 6
= 29555 1
s 2
s 17581
= 29558 193
refl 29557
law 29560
subst 29559 2 1 2565 29561
addS 0 1
law 29563
subst 29556 29557 193 29562 29564
intro 29565
gen 29566
mp 29550 29554 29567
mp 4 29546 29568"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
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
    (link Peanis.Theory.pa target part14.rest 3 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n0 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n3) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n3 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n0 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n3)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n3 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n3 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n2 + n5) = n4)))))))))) :=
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
