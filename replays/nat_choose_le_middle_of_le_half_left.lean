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
= 2 0
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 13
+ 20 4
v n3
= 21 22
imp 23 9
imp 19 24
imp 25 9
imp 26 9
all 27
imp 28 9
imp 12 29
imp 30 9
imp 6 31
imp 32 9
v n2
+ 34 4
= 35 13
imp 36 9
all 37
imp 38 9
imp 33 39
all 40
v n5
s 42
+ 43 4
v n4
= 44 45
imp 46 9
all 47
imp 48 9
= 34 0
imp 49 50
+ 45 4
= 52 42
imp 53 9
all 54
imp 55 9
v n7
+ 57 22
v n8
= 58 59
+ 2 4
* 1 13
s 62
= 61 63
imp 64 9
all 65
imp 66 9
* 4 63
+ 68 1
= 34 69
imp 70 9
all 71
imp 72 9
imp 73 9
imp 67 74
imp 75 9
s 34
+ 77 4
v n13
= 78 79
imp 80 9
all 81
imp 82 9
* 77 22
s 84
= 15 85
imp 86 9
all 87
imp 88 9
* 4 85
+ 90 13
= 45 91
imp 92 9
all 93
imp 94 9
imp 95 9
imp 89 96
imp 97 9
* 77 13
s 99
+ 100 4
s 77
* 102 22
s 103
= 101 104
imp 105 9
all 106
imp 107 9
* 4 104
+ 109 99
= 45 110
imp 111 9
all 112
imp 113 9
imp 114 9
imp 108 115
imp 116 9
imp 98 117
imp 83 118
all 119
all 120
v n11
s 122
* 123 13
s 124
= 44 125
imp 126 9
all 127
imp 128 9
* 4 125
+ 130 42
= 34 131
imp 132 9
all 133
imp 134 9
imp 135 9
imp 129 136
imp 137 9
imp 138 9
imp 121 139
imp 140 9
imp 141 9
imp 76 142
imp 143 9
imp 144 9
all 145
imp 146 9
imp 147 9
all 148
imp 149 9
v n12
= 78 151
imp 152 9
all 153
imp 154 9
imp 155 118
all 156
all 157
s 45
+ 159 4
v n10
s 161
* 162 13
s 163
= 160 164
imp 165 9
all 166
imp 167 9
* 4 164
+ 169 45
= 34 170
imp 171 9
all 172
imp 173 9
imp 174 9
imp 168 175
imp 176 9
imp 177 9
imp 158 178
imp 179 9
imp 180 9
imp 76 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 186 9
all 187
imp 188 9
= 78 59
imp 190 9
all 191
imp 192 9
imp 193 118
all 194
all 195
s 22
+ 197 4
v n6
s 199
* 200 13
s 201
= 198 202
imp 203 9
all 204
imp 205 9
* 4 202
+ 207 22
= 34 208
imp 209 9
all 210
imp 211 9
imp 212 9
imp 206 213
imp 214 9
imp 215 9
imp 196 216
imp 217 9
imp 218 9
imp 76 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 224 9
all 225
imp 226 9
* 13 4
* 228 199
= 229 34
imp 230 9
imp 227 231
imp 232 9
imp 233 9
imp 189 234
imp 235 9
imp 236 9
imp 150 237
imp 238 9
imp 239 9
imp 60 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 56 254
imp 255 9
imp 51 256
imp 257 9
= 13 0
imp 3 259
* 2 34
+ 261 4
= 262 42
imp 263 9
imp 19 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 12 269
imp 270 9
imp 260 271
imp 272 9
= 44 34
imp 274 9
all 275
imp 276 9
imp 277 5
= 35 42
imp 279 9
all 280
imp 281 9
+ 42 22
= 283 59
= 78 161
imp 285 9
all 286
imp 287 9
imp 288 118
all 289
all 290
s 59
* 292 13
s 293
= 160 294
imp 295 9
all 296
imp 297 9
* 4 294
+ 299 45
= 34 300
imp 301 9
all 302
imp 303 9
imp 304 9
imp 298 305
imp 306 9
imp 307 9
imp 291 308
imp 309 9
imp 310 9
imp 76 311
imp 312 9
imp 313 9
all 314
imp 315 9
imp 316 9
all 317
imp 318 9
* 228 45
= 320 34
imp 321 9
imp 227 322
imp 323 9
imp 324 9
imp 319 325
imp 326 9
imp 327 9
imp 150 328
imp 329 9
imp 330 9
imp 284 331
imp 332 9
imp 333 9
all 334
imp 335 9
imp 336 9
all 337
imp 338 9
imp 339 9
all 340
imp 341 9
imp 342 9
all 343
imp 344 9
imp 282 345
imp 346 9
imp 278 347
imp 348 9
+ 22 4
= 350 13
imp 351 9
all 352
imp 353 9
imp 349 354
imp 273 355
imp 258 356
all 357
all 358
all 359
imp 41 360
all 361
all 362"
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
= 1046 17
imp 2500 89
all 2501
imp 2502 89
imp 2503 191
= 25 446
imp 2505 89
all 2506
imp 2507 89
= 1177 765
imp 1675 1275
imp 2510 89
imp 2511 89
imp 2509 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2508 2526
imp 2527 89
imp 2504 2528
imp 2529 89
= 128 17
imp 2531 89
all 2532
imp 2533 89
= 2334 446
imp 2535 89
imp 2309 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2305 2541
imp 2542 89
imp 2332 2543
imp 2544 89
= 2311 590
imp 2546 89
imp 2309 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2305 2552
imp 2553 89
imp 2301 2554
imp 2555 89
= 2155 112
imp 2557 89
all 2558
imp 2559 89
= 2352 446
imp 2561 89
all 2562
imp 2563 89
= 112 0
imp 2564 2565
= 2155 590
imp 2567 89
all 2568
imp 2569 89
+ 765 112
= 2571 798
= 637 1650
imp 2573 89
all 2574
imp 2575 89
+ 1655 127
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 2584 89
imp 1647 2585
imp 2586 89
imp 2587 89
imp 258 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
* 59 597
= 2597 17
imp 2598 89
imp 1146 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2604 89
imp 2388 2605
imp 2606 89
imp 2607 89
imp 2572 2608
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
imp 2619 89
all 2620
imp 2621 89
imp 2570 2622
imp 2623 89
imp 2566 2624
imp 2625 89
= 2352 112
imp 2627 89
all 2628
imp 2629 89
imp 2630 191
= 113 590
imp 2632 89
all 2633
imp 2634 89
= 1312 798
imp 2388 1406
imp 2637 89
imp 2638 89
imp 2636 2639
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
imp 2650 89
all 2651
imp 2652 89
imp 2635 2653
imp 2654 89
imp 2631 2655
imp 2656 89
imp 2657 710
imp 2626 2658
imp 2560 2659
imp 2556 2660
imp 2300 2565
* 242 127
+ 2663 1
= 2664 597
imp 2665 89
imp 2309 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2305 2671
imp 2672 89
imp 2662 2673
imp 2674 89
= 1030 127
imp 2676 89
all 2677
imp 2678 89
imp 1027 1306
imp 1112 1378
imp 2681 89
imp 2682 89
imp 1075 2683
imp 2684 89
imp 2685 89
imp 1037 2686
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
imp 2697 89
all 2698
imp 2699 89
imp 1034 2700
imp 2701 89
imp 2680 2702
imp 2703 89
= 1023 127
imp 2705 89
all 2706
imp 2707 89
imp 2708 191
= 128 597
imp 2710 89
all 2711
imp 2712 89
= 1639 1036
imp 1699 1272
imp 2715 89
imp 2716 89
imp 1075 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2713 2734
imp 2735 89
imp 2709 2736
imp 2737 89
imp 2738 108
imp 2704 2739
imp 2679 2740
imp 2675 2741
all 2742
= 2311 765
imp 2744 89
imp 2309 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2305 2750
imp 2751 89
imp 2301 2752
imp 2753 89
+ 597 1
= 2755 112
imp 2756 89
all 2757
imp 2758 89
+ 1222 1
= 2760 597
imp 2761 89
all 2762
imp 2763 89
imp 2764 1306
= 2755 765
imp 2766 89
all 2767
imp 2768 89
+ 1036 112
= 2770 1179
v n16
= 169 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 297
all 2777
all 2778
s 1076
* 2780 5
s 2781
= 1046 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 446
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2779 2796
imp 2797 89
imp 2798 89
imp 258 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
= 637 1050
imp 2808 89
all 2809
imp 2810 89
+ 1055 127
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2819 89
imp 1045 2820
imp 2821 89
imp 2822 89
imp 258 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 1378
imp 2832 89
imp 2833 89
imp 2807 2834
imp 2835 89
imp 2836 89
imp 2771 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2769 2851
imp 2852 89
imp 2765 2853
imp 2854 89
= 2760 112
imp 2856 89
all 2857
imp 2858 89
imp 2859 191
= 113 765
imp 2861 89
all 2862
imp 2863 89
= 1312 1179
imp 2807 1406
imp 2866 89
imp 2867 89
imp 2865 2868
imp 2869 89
imp 2870 89
all 2871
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
imp 2864 2882
imp 2883 89
imp 2860 2884
imp 2885 89
imp 2886 108
imp 2855 2887
imp 2759 2888
imp 2754 2889
all 2890
all 2891
= 2311 798
imp 2893 89
imp 2309 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2305 2899
imp 2900 89
imp 2301 2901
imp 2902 89
+ 1187 1
= 2904 127
imp 2905 89
all 2906
imp 2907 89
imp 2908 1306
= 128 798
imp 2910 89
all 2911
imp 2912 89
= 1639 1084
v n17
= 169 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 297
all 2920
all 2921
s 1038
* 2923 5
s 2924
= 1046 2925
imp 2926 89
all 2927
imp 2928 89
* 1 2925
+ 2930 446
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2929 2936
imp 2937 89
imp 2938 89
imp 2922 2939
imp 2940 89
imp 2941 89
imp 258 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 1702
imp 2951 89
imp 2952 89
imp 2914 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2913 2967
imp 2968 89
imp 2909 2969
imp 2970 89
= 2904 112
imp 2972 89
all 2973
imp 2974 89
imp 2975 191
= 113 798
imp 2977 89
all 2978
imp 2979 89
= 1312 1084
imp 2950 1406
imp 2982 89
imp 2983 89
imp 2981 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2980 2998
imp 2999 89
imp 2976 3000
imp 3001 89
imp 3002 108
imp 2971 3003
imp 132 3004
imp 2903 3005
all 3006
all 3007
all 3008
hyp
spec 2498 127 3010
spec 3009 112 3011
spec 2892 5 3012
spec 2743 17 3013
spec 2661 1 3014
mp 2545 3015 3010
imp 2300 191
* 242 5
+ 3018 1
= 3019 590
imp 3020 89
imp 2309 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 2305 3026
imp 3027 89
imp 3017 3028
imp 3029 89
= 2155 5
imp 3031 89
all 3032
imp 3033 89
imp 3030 3034
spec 3035 5 3010
mp 2545 3036 3010
mp 2534 3016 3037
mp 2128 3038 3010
mp 2530 3039 3010
intro 3040
intro 3041
intro 3042
gen 3043
gen 3044
gen 3045
intro 3046
gen 3047
gen 3048
intro 3049
= 2352 553
imp 3051 89
all 3052
imp 3053 89
imp 3054 1306
+ 553 1
= 3056 590
imp 3057 89
all 3058
imp 3059 89
+ 765 127
+ 3061 112
= 3062 798
+ 1047 798
= 169 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 297
all 3069
all 3070
+ 1179 597
s 3072
* 3073 5
s 3074
= 637 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 127
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3071 3089
imp 3090 89
imp 3091 89
imp 258 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 1378
imp 3101 89
imp 3102 89
imp 2388 3103
imp 3104 89
imp 3105 89
imp 3063 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3060 3120
imp 3121 89
imp 3055 3122
imp 3123 89
= 3056 127
imp 3125 89
all 3126
imp 3127 89
+ 590 17
+ 3129 1
= 3130 446
imp 3131 89
all 3132
imp 3133 89
= 1023 3129
imp 3135 89
all 3136
imp 3137 89
imp 3138 191
= 3130 597
imp 3140 89
all 3141
imp 3142 89
+ 798 446
+ 3144 112
= 3145 1036
+ 1076 1036
= 169 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 297
all 3152
all 3153
+ 1084 765
s 3155
* 3156 5
s 3157
= 637 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 127
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
imp 3154 3172
imp 3173 89
imp 3174 89
imp 258 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 1272
imp 3184 89
imp 3185 89
imp 1075 3186
imp 3187 89
imp 3188 89
imp 3146 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3143 3203
imp 3204 89
imp 3139 3205
imp 3206 89
imp 3207 710
imp 3134 3208
+ 597 17
+ 3210 1
= 3211 590
imp 3212 89
all 3213
imp 3214 89
= 2760 3210
imp 3216 89
all 3217
imp 3218 89
imp 3219 191
= 3211 765
imp 3221 89
all 3222
imp 3223 89
+ 1036 446
+ 3225 112
= 3226 1179
+ 1038 1036
= 169 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 297
all 3233
all 3234
+ 1047 765
s 3236
* 3237 5
s 3238
= 637 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 127
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3235 3253
imp 3254 89
imp 3255 89
imp 258 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 1272
imp 3265 89
imp 3266 89
imp 2807 3267
imp 3268 89
imp 3269 89
imp 3227 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3224 3284
imp 3285 89
imp 3220 3286
imp 3287 89
imp 3288 3034
imp 3215 3289
all 3290
imp 2564 2097
imp 2596 2104
imp 3293 89
imp 3294 89
imp 2388 3295
imp 3296 89
imp 3297 89
imp 2572 3298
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
imp 2570 3312
imp 3313 89
imp 3292 3314
imp 3315 89
= 2664 590
imp 3317 89
imp 2309 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 2305 3323
imp 3324 89
imp 2662 3325
imp 3326 89
imp 2300 1028
* 242 446
+ 3329 1
= 3330 597
imp 3331 89
imp 2309 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 2305 3337
imp 3338 89
imp 3328 3339
imp 3340 89
imp 1027 191
imp 1112 1272
imp 3343 89
imp 3344 89
imp 1075 3345
imp 3346 89
imp 3347 89
imp 1037 3348
imp 3349 89
imp 3350 89
all 3351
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
imp 1034 3362
imp 3363 89
imp 3342 3364
imp 3365 89
+ 765 17
+ 3367 1
= 3368 597
imp 3369 89
all 3370
imp 3371 89
= 2904 3367
imp 3373 89
all 3374
imp 3375 89
imp 3376 191
= 3368 798
imp 3378 89
all 3379
imp 3380 89
+ 1179 446
+ 3382 112
= 3383 1084
+ 2772 1036
= 169 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 297
all 3390
all 3391
+ 1076 765
s 3393
* 3394 5
s 3395
= 637 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 127
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
imp 3409 89
imp 3392 3410
imp 3411 89
imp 3412 89
imp 258 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 1272
imp 3422 89
imp 3423 89
imp 2950 3424
imp 3425 89
imp 3426 89
imp 3384 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3381 3441
imp 3442 89
imp 3377 3443
imp 3444 89
imp 3445 121
imp 3372 3446
all 3447
all 3448
imp 3366 3449
imp 3341 3450
= 2334 765
imp 3452 89
imp 2309 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 2305 3458
imp 3459 89
imp 2332 3460
imp 3461 89
imp 2764 191
imp 2831 1272
imp 3464 89
imp 3465 89
imp 2807 3466
imp 3467 89
imp 3468 89
imp 2771 3469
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
imp 2769 3483
imp 3484 89
imp 3463 3485
imp 3486 89
+ 798 17
+ 3488 1
= 3489 127
imp 3490 89
all 3491
imp 3492 89
+ 1321 1
= 3494 3488
imp 3495 89
all 3496
imp 3497 89
imp 3498 191
= 3489 1036
imp 3500 89
all 3501
imp 3502 89
+ 1084 446
+ 3504 112
= 3505 1047
v n18
= 169 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 297
all 3512
all 3513
s 2772
* 3515 5
s 3516
= 1046 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 446
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3514 3531
imp 3532 89
imp 3533 89
imp 258 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
+ 2915 1036
= 169 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 297
all 3548
all 3549
+ 1038 765
s 3551
* 3552 5
s 3553
= 637 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 127
= 17 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
imp 3567 89
imp 3550 3568
imp 3569 89
imp 3570 89
imp 258 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 1272
imp 3580 89
imp 3581 89
imp 3542 3582
imp 3583 89
imp 3584 89
imp 3506 3585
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
imp 3503 3599
imp 3600 89
imp 3499 3601
imp 3602 89
imp 3603 121
imp 3493 3604
all 3605
all 3606
imp 3487 3607
imp 3462 3608
all 3609
= 2334 798
imp 3611 89
imp 2309 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 2305 3617
imp 3618 89
imp 2332 3619
imp 3620 89
+ 1648 1
= 3622 2346
imp 3623 89
all 3624
imp 3625 89
imp 3626 191
= 2347 1179
imp 3628 89
all 3629
imp 3630 89
= 2363 1076
v n19
= 169 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 297
all 3638
all 3639
s 2915
* 3641 5
s 3642
= 1046 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 446
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
imp 3656 89
imp 3640 3657
imp 3658 89
imp 3659 89
imp 258 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 2428
imp 3669 89
imp 3670 89
imp 3632 3671
imp 3672 89
imp 3673 89
all 3674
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
imp 3631 3685
imp 3686 89
imp 3627 3687
imp 3688 89
imp 3689 121
imp 2351 3690
all 3691
all 3692
imp 3002 3693
imp 3621 3694
all 3695
all 3696
spec 2458 446 3010
spec 3697 127 3698
spec 3610 112 3699
spec 3451 17 3700
mp 3327 3701 3010
mp 3316 3702 3010
spec 3291 1 3703
spec 3209 5 3704
= 553 1
= 3130 5
imp 3707 89
all 3708
imp 3709 89
imp 3706 3710
spec 110 128 3010
spec 3711 112 3712
mp 129 3713 3010
mp 3128 3705 3714
= 1023 5
imp 3716 89
all 3717
imp 3718 89
imp 3719 2097
= 8 597
imp 3721 89
all 3722
imp 3723 89
= 1436 1036
imp 1495 2104
imp 3726 89
imp 3727 89
imp 1075 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3724 3745
imp 3746 89
imp 3720 3747
imp 3748 89
= 1 553
refl 128
law 3751
subst 3750 128 112 3010 3752
subst 3749 112 128 3753 3010
mp 3124 3715 3754
mp 117 3010 3755
intro 3756
gen 3757
mp 131 3010 3758
intro 3759
dne 3760
intro 3761
intro 3762
intro 3763
intro 3764
gen 3765
gen 3766
gen 3767
gen 3768
gen 3769
mp 2499 3050 3770
intro 3771
+ 446 168
+ 3773 1
= 3774 127
imp 3775 89
all 3776
imp 3777 89
= 2352 3773
imp 3779 89
all 3780
imp 3781 89
imp 3782 191
= 3774 590
imp 3784 89
all 3785
imp 3786 89
+ 765 638
+ 3788 112
= 3789 798
+ 1047 1321
= 169 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 297
all 3796
all 3797
+ 1179 1222
s 3799
* 3800 5
s 3801
= 637 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 127
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 3798 3816
imp 3817 89
imp 3818 89
imp 258 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 1272
imp 3828 89
imp 3829 89
imp 2388 3830
imp 3831 89
imp 3832 89
imp 3790 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3787 3847
imp 3848 89
imp 3783 3849
imp 3850 89
imp 3851 121
imp 3778 3852
all 3853
imp 2452 3854
all 3855
+ 127 0
+ 3857 1
= 3858 112
imp 3859 89
all 3860
imp 3861 89
= 1046 3857
imp 3863 89
all 3864
imp 3865 89
imp 3866 191
= 3858 446
imp 3868 89
all 3869
imp 3870 89
+ 597 0
+ 3872 112
= 3873 765
+ 1084 0
= 169 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 297
all 3880
all 3881
+ 1036 0
s 3883
* 3884 5
s 3885
= 637 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 127
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
imp 3899 89
imp 3882 3900
imp 3901 89
imp 3902 89
imp 258 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 1272
imp 3912 89
imp 3913 89
imp 1675 3914
imp 3915 89
imp 3916 89
imp 3874 3917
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
imp 3928 89
all 3929
imp 3930 89
imp 3871 3931
imp 3932 89
imp 3867 3933
imp 3934 89
imp 3935 108
imp 3862 3936
all 3937
ind 2452
imp 2247 121
spec 110 5 3010
spec 3940 1 3941
imp 1633 191
imp 1675 2717
imp 3944 89
imp 3945 89
imp 1640 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 1638 3960
imp 3961 89
imp 3943 3962
imp 3963 89
imp 2564 191
imp 2596 1272
imp 3966 89
imp 3967 89
imp 2388 3968
imp 3969 89
imp 3970 89
imp 2572 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 2570 3985
imp 3986 89
imp 3965 3987
imp 3988 89
imp 3989 2247
imp 3316 3990
imp 3366 104
imp 2704 3992
all 3993
imp 2859 1306
imp 2807 1381
imp 3996 89
imp 3997 89
imp 2865 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 2864 4012
imp 4013 89
imp 3995 4014
imp 4015 89
imp 2886 104
imp 4016 4017
all 4018
all 4019
spec 1432 127 3010
spec 4020 112 4021
spec 3994 5 4022
spec 3991 1 4023
mp 1723 4024 3010
= 2352 5
imp 4026 89
all 4027
imp 4028 89
imp 4029 1306
= 8 590
imp 4031 89
all 4032
imp 4033 89
= 1436 798
imp 1495 1378
imp 4036 89
imp 4037 89
imp 2388 4038
imp 4039 89
imp 4040 89
imp 4035 4041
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
imp 4034 4055
imp 4056 89
imp 4030 4057
imp 4058 89
+ 112 0
add0 112
law 4061
subst 4059 4060 112 4062 3010
mp 3964 4025 4063
mp 104 3942 4064
intro 4065
intro 4066
gen 4067
mp 3938 3939 4068
= 1023 1312
imp 4070 89
all 4071
imp 4072 89
imp 4073 191
+ 1312 1
= 4075 597
imp 4076 89
all 4077
imp 4078 89
+ 798 590
+ 4080 112
= 4081 1036
+ 1076 1179
= 169 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 297
all 4088
all 4089
+ 1084 798
s 4091
* 4092 5
s 4093
= 637 4094
imp 4095 89
all 4096
imp 4097 89
* 1 4094
+ 4099 127
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
imp 4107 89
imp 4090 4108
imp 4109 89
imp 4110 89
imp 258 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 1272
imp 4120 89
imp 4121 89
imp 1075 4122
imp 4123 89
imp 4124 89
imp 4082 4125
imp 4126 89
imp 4127 89
all 4128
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
imp 4079 4139
imp 4140 89
imp 4074 4141
imp 4142 89
imp 4143 89
all 4144
= 2760 17
imp 4146 89
all 4147
imp 4148 89
imp 4149 191
= 25 765
imp 4151 89
all 4152
imp 4153 89
= 1177 1179
imp 2807 1275
imp 4156 89
imp 4157 89
imp 4155 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4154 4172
imp 4173 89
imp 4150 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
+ 127 5
spec 2041 446 3010
spec 4179 4180 4181
= 2155 17
imp 4183 89
all 4184
imp 4185 89
imp 108 3034
imp 4186 4187
= 1030 17
imp 4189 89
all 4190
imp 4191 89
= 1030 5
imp 4193 89
all 4194
imp 4195 89
imp 108 4196
imp 4192 4197
all 4198
spec 125 112 3010
spec 4199 1 4200
spec 4188 5 4201
= 4075 446
imp 4203 89
all 4204
imp 4205 89
+ 597 127
+ 4207 1
= 4208 590
imp 4209 89
all 4210
imp 4211 89
= 2760 4207
imp 4213 89
all 4214
imp 4215 89
imp 4216 191
= 4208 765
imp 4218 89
all 4219
imp 4220 89
+ 1036 597
+ 4222 112
= 4223 1179
+ 1038 1084
= 169 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 297
all 4230
all 4231
s 2389
* 4233 5
s 4234
= 637 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 127
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
imp 4248 89
imp 4232 4249
imp 4250 89
imp 4251 89
imp 258 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 1272
imp 4261 89
imp 4262 89
imp 2807 4263
imp 4264 89
imp 4265 89
imp 4224 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4221 4280
imp 4281 89
imp 4217 4282
imp 4283 89
imp 4284 3034
imp 4212 4285
spec 4286 1 3010
s 1312
+ 4288 1
= 4289 446
imp 4290 89
all 4291
imp 4292 89
= 4075 4288
imp 4294 89
all 4295
imp 4296 89
s 4207
= 4208 4298
imp 4299 89
all 4300
imp 4301 89
+ 4298 1
= 4303 5
imp 4304 89
all 4305
imp 4306 89
= 4208 5
imp 4308 89
all 4309
imp 4310 89
imp 4307 4311
imp 4302 4312
+ 2362 1
= 4314 17
imp 4315 89
all 4316
imp 4317 89
= 4314 5
imp 4319 89
all 4320
imp 4321 89
imp 108 4322
imp 4318 4323
all 4324
s 2346
spec 125 2346 3010
spec 4325 4326 4327
spec 4313 127 4328
spec 102 2346 3010
mp 4297 4329 4330
+ 590 380
= 4332 1
+ 17 446
+ 51 4334
= 1 4288
= 4288 1
+ 4334 51
+ 112 590
+ 4339 51
= 4340 1
+ 51 446
+ 17 4342
+ 112 313
+ 51 113
= 4344 4345
+ 127 8
+ 5 128
= 4347 4348
all 4349
spec 34 17 3010
spec 4350 51 4351
spec 4346 446 4352
+ 446 51
+ 17 4354
+ 590 51
+ 112 4356
= 4357 113
+ 1 590
= 1030 4359
spec 15 446 3010
spec 4360 51 4361
refl 4355
law 4363
subst 4358 4354 4342 4362 4364
+ 4339 1
+ 112 1030
= 4366 4367
+ 4180 1
= 4369 4347
all 4370
spec 23 17 3010
spec 4371 446 4372
spec 4368 51 4373
subst 4341 4355 4343 4365 4374
subst 4341 4343 4335 4353 4375
s 4334
= 1 4340
+ 4334 0
s 4379
+ 4339 0
s 4381
= 4382 193
add0 4334
law 4384
refl 4380
law 4386
subst 4383 4379 4334 4385 4387
addS 4334 0
law 4389
subst 4341 4380 4377 4388 4390
refl 4338
law 4392
subst 4378 4338 4377 4391 4393
= 4288 193
spec 4360 17 4361
refl 4326
law 4397
subst 4395 2346 4334 4396 4398
subst 4337 4377 4338 4394 4399
subst 4337 4338 4335 4376 4400
subst 4336 4326 4335 4401 4398
+ 51 17
+ 446 4403
+ 51 112
+ 590 4405
= 4406 1
+ 51 2346
+ 51 1312
= 4409 313
refl 4408
law 4411
subst 4410 2346 4334 4396 4412
+ 590 313
+ 51 1030
= 4414 4415
+ 597 8
+ 5 2755
= 4417 4418
all 4419
spec 34 446 3010
spec 4420 51 4421
spec 4416 17 4422
subst 4407 4408 4335 4413 4423
= 4332 1030
= 380 1
+ 17 51
+ 1 112
= 113 4428
spec 15 17 3010
spec 4429 51 4430
+ 112 51
= 1 4432
= 4432 1
+ 17 0
s 4435
s 4060
= 4437 193
add0 17
law 4439
refl 4436
law 4441
subst 4438 4435 17 4440 4442
addS 17 0
law 4444
subst 4434 4436 168 4443 4445
refl 4427
law 4447
subst 4433 4427 168 4446 4448
subst 4426 4427 4403 4431 4449
refl 3773
law 4451
subst 4425 168 4403 4450 4452
subst 4333 4404 4335 4424 4453
subst 4333 4335 4326 4402 4454
subst 4034 3773 4326 4455 3010
mp 4293 4331 4456
mp 4206 4287 4457
mp 4143 4458 3010
mp 710 4202 4459
= 1023 4288
imp 4461 89
all 4462
imp 4463 89
imp 4464 1306
= 4289 597
imp 4466 89
all 4467
imp 4468 89
s 4080
+ 4470 112
= 4471 1036
s 4083
= 169 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 297
all 4478
all 4479
s 4092
* 4481 5
s 4482
= 637 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 127
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
imp 4496 89
imp 4480 4497
imp 4498 89
imp 4499 89
imp 258 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 1378
imp 4509 89
imp 4510 89
imp 1075 4511
imp 4512 89
imp 4513 89
imp 4472 4514
imp 4515 89
imp 4516 89
all 4517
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
imp 4469 4528
imp 4529 89
imp 4465 4530
imp 4531 89
= 446 0
imp 2300 4533
* 242 590
+ 4535 1
= 4536 765
imp 4537 89
imp 2309 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 2305 4543
imp 4544 89
imp 4534 4545
imp 4546 89
= 4303 590
imp 4548 89
all 4549
imp 4550 89
imp 4216 1306
imp 4260 1378
imp 4553 89
imp 4554 89
imp 2807 4555
imp 4556 89
imp 4557 89
imp 4224 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4221 4572
imp 4573 89
imp 4552 4574
imp 4575 89
= 2760 4298
imp 4577 89
all 4578
imp 4579 89
imp 4580 191
= 4303 765
imp 4582 89
all 4583
imp 4584 89
s 4222
+ 4586 112
= 4587 1179
s 4225
= 169 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 297
all 4594
all 4595
s 4233
* 4597 5
s 4598
= 637 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 127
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
imp 4624 1272
imp 4625 89
imp 4626 89
imp 2807 4627
imp 4628 89
imp 4629 89
imp 4588 4630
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
imp 4641 89
all 4642
imp 4643 89
imp 4585 4644
imp 4645 89
imp 4581 4646
imp 4647 89
imp 4648 108
imp 4576 4649
imp 4551 4650
imp 4547 4651
= 590 0
imp 2300 4653
* 242 597
+ 4655 1
= 4656 798
imp 4657 89
imp 2309 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 2305 4663
imp 4664 89
imp 4654 4665
imp 4666 89
s 2362
+ 4668 1
= 4669 597
imp 4670 89
all 4671
imp 4672 89
= 2904 2362
imp 4674 89
all 4675
imp 4676 89
imp 4677 1306
= 4314 798
imp 4679 89
all 4680
imp 4681 89
+ 2397 112
= 4683 1084
+ 2772 1047
= 169 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 297
all 4690
all 4691
* 4473 5
s 4693
= 637 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 127
= 17 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
imp 4707 89
imp 4692 4708
imp 4709 89
imp 4710 89
imp 258 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 1378
imp 4720 89
imp 4721 89
imp 2950 4722
imp 4723 89
imp 4724 89
imp 4684 4725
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
imp 4682 4739
imp 4740 89
imp 4678 4741
imp 4742 89
= 2904 4668
imp 4744 89
all 4745
imp 4746 89
imp 4747 191
= 4669 798
imp 4749 89
all 4750
imp 4751 89
+ 2398 112
= 4753 1084
s 4685
= 169 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 297
all 4760
all 4761
s 4473
* 4763 5
s 4764
= 637 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 127
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
imp 4762 4779
imp 4780 89
imp 4781 89
imp 258 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 1272
imp 4791 89
imp 4792 89
imp 2950 4793
imp 4794 89
imp 4795 89
imp 4754 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4752 4810
imp 4811 89
imp 4748 4812
imp 4813 89
imp 4814 108
imp 4743 4815
imp 4673 4816
imp 4667 4817
all 4818
= 2311 1036
imp 4820 89
imp 2309 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 2305 4826
imp 4827 89
imp 2301 4828
imp 4829 89
+ 4470 1
= 4831 112
imp 4832 89
all 4833
imp 4834 89
= 3494 4080
imp 4836 89
all 4837
imp 4838 89
imp 4839 1306
+ 4080 1
= 4841 1036
imp 4842 89
all 4843
imp 4844 89
+ 4091 112
= 4846 1047
+ 2915 1076
= 169 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 297
all 4853
all 4854
* 4589 5
s 4856
= 637 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 127
= 17 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
imp 4870 89
imp 4855 4871
imp 4872 89
imp 4873 89
imp 258 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 1378
imp 4883 89
imp 4884 89
imp 3542 4885
imp 4886 89
imp 4887 89
imp 4847 4888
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
imp 4845 4902
imp 4903 89
imp 4840 4904
imp 4905 89
= 3494 4470
imp 4907 89
all 4908
imp 4909 89
imp 4910 191
= 4831 1036
imp 4912 89
all 4913
imp 4914 89
+ 4092 112
= 4916 1047
s 4848
= 169 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 297
all 4923
all 4924
s 4589
* 4926 5
s 4927
= 637 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 127
= 17 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
imp 4941 89
imp 4925 4942
imp 4943 89
imp 4944 89
imp 258 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 1272
imp 4954 89
imp 4955 89
imp 3542 4956
imp 4957 89
imp 4958 89
imp 4917 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4915 4973
imp 4974 89
imp 4911 4975
imp 4976 89
imp 4977 108
imp 4906 4978
imp 4835 4979
imp 4830 4980
all 4981
all 4982
= 2311 1179
imp 4984 89
imp 2309 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 2305 4990
imp 4991 89
imp 2301 4992
imp 4993 89
= 3622 127
imp 4995 89
all 4996
imp 4997 89
imp 4998 1306
= 128 1179
imp 5000 89
all 5001
imp 5002 89
= 1639 1076
imp 3668 1702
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
= 3622 636
imp 5026 89
all 5027
imp 5028 89
imp 5029 191
= 637 1179
imp 5031 89
all 5032
imp 5033 89
= 1733 1076
imp 3668 1772
imp 5036 89
imp 5037 89
imp 5035 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5034 5052
imp 5053 89
imp 5030 5054
imp 5055 89
imp 5056 108
imp 5025 5057
imp 1305 5058
imp 4994 5059
all 5060
all 5061
all 5062
spec 2330 590 3010
spec 5063 2346 5064
spec 4983 127 5065
spec 4819 1 5066
spec 4652 5 5067
mp 3341 5068 3010
mp 4293 5069 4456
mp 4143 5070 3010
= 2760 5
imp 5072 89
all 5073
imp 5074 89
imp 5075 2097
= 8 765
imp 5077 89
all 5078
imp 5079 89
= 1436 1179
imp 2807 3728
imp 5082 89
imp 5083 89
imp 5081 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5080 5098
imp 5099 89
imp 5076 5100
imp 5101 89
subst 5102 3773 4326 4455 3010
mp 4532 5071 5103
mp 204 4460 5104
mp 2534 3010 5105
intro 5106
gen 5107
mp 4145 4182 5108
intro 5109
dne 5110
intro 5111
intro 5112
gen 5113
intro 5114
gen 5115
mp 3856 4069 5116
intro 5117
intro 5118
gen 5119
gen 5120
gen 5121
gen 5122
mp 2459 3772 5123
intro 5124
imp 2570 1635
= 1030 446
imp 5127 89
all 5128
imp 5129 89
imp 5130 191
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 89
all 5135
= 25 597
imp 5137 89
all 5138
imp 5139 89
imp 5140 4031
= 2755 17
imp 5142 89
all 5143
imp 5144 89
imp 5145 191
imp 5146 89
imp 5141 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
spec 2051 127 3010
spec 5152 112 5153
imp 815 89
= 740 5
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5160 361
spec 240 5 3010
spec 5161 17 5162
* 17 638
s 5164
+ 5165 1
= 5166 5164
imp 5167 89
all 5168
imp 5169 89
* 5 636
spec 181 5171 3010
* 112 638
+ 5173 1
= 5174 5164
imp 5175 89
all 5176
imp 5177 89
= 5166 5173
imp 5179 89
all 5180
imp 5181 89
* 112 848
s 5183
+ 5184 1
* 127 848
= 5185 5186
imp 5187 89
all 5188
imp 5189 89
+ 5186 1
= 5191 5
imp 5192 89
all 5193
imp 5194 89
= 5185 5
imp 5196 89
all 5197
imp 5198 89
imp 5195 5199
imp 5190 5200
* 127 1022
s 5202
+ 5203 1
= 5204 17
imp 5205 89
all 5206
imp 5207 89
= 5204 5
imp 5209 89
all 5210
imp 5211 89
imp 108 5212
imp 5208 5213
all 5214
* 17 636
s 5171
spec 125 5217 3010
spec 5215 5216 5218
spec 5201 5171 5219
= 1046 638
imp 5221 89
all 5222
imp 5223 89
= 313 638
imp 5225 89
all 5226
imp 5227 89
= 313 848
imp 5229 89
all 5230
imp 5231 89
= 5185 2240
imp 5233 89
all 5234
imp 5235 89
imp 4029 5236
imp 5232 5237
imp 1911 5238
* 446 5
= 2054 5240
imp 5241 89
all 5242
imp 5243 89
imp 108 5244
imp 322 5245
imp 1732 5246
all 5247
* 446 17
s 5249
+ 5250 1
= 5251 148
imp 5252 89
all 5253
imp 5254 89
imp 108 5255
imp 322 5256
imp 2463 5257
all 5258
all 5259
spec 2064 5 3010
spec 5260 17 5261
spec 5248 636 5262
spec 5239 636 5263
mp 815 5264 3010
spec 317 127 3010
mp 5228 5265 5266
spec 92 636 3010
mp 5224 5267 5268
mp 5182 5220 5269
= 1 5164
= 2352 638
imp 5272 89
all 5273
imp 5274 89
imp 5275 1306
= 1046 590
imp 5277 89
all 5278
imp 5279 89
+ 1222 112
= 5281 798
= 637 1811
imp 5283 89
all 5284
imp 5285 89
+ 1816 127
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 1808 5295
imp 5296 89
imp 5297 89
imp 258 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 1378
imp 5307 89
imp 5308 89
imp 2388 5309
imp 5310 89
imp 5311 89
imp 5282 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5280 5326
imp 5327 89
imp 5276 5328
imp 5329 89
imp 1027 2565
imp 1112 2602
imp 5332 89
imp 5333 89
imp 1075 5334
imp 5335 89
imp 5336 89
imp 1037 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 1034 5351
imp 5352 89
imp 5331 5353
imp 5354 89
= 1023 848
imp 5356 89
all 5357
imp 5358 89
imp 5359 2097
= 2352 597
imp 5361 89
all 5362
imp 5363 89
+ 1187 112
= 5365 1036
= 169 2780
imp 5367 89
all 5368
imp 5369 89
imp 5370 297
all 5371
all 5372
s 1085
* 5374 5
s 5375
= 637 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 127
= 17 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
imp 5389 89
imp 5373 5390
imp 5391 89
imp 5392 89
imp 258 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 2104
imp 5402 89
imp 5403 89
imp 1075 5404
imp 5405 89
imp 5406 89
imp 5366 5407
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
imp 5364 5421
imp 5422 89
imp 5360 5423
imp 5424 89
imp 1034 2567
= 2755 590
imp 5427 89
all 5428
imp 5429 89
imp 5430 191
imp 5431 89
imp 5426 5432
imp 5433 89
= 5164 335
imp 5434 5435
imp 5425 5436
imp 5355 5437
imp 2764 1028
imp 2831 1152
imp 5440 89
imp 5441 89
imp 2807 5442
imp 5443 89
imp 5444 89
imp 2771 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 2769 5459
imp 5460 89
imp 5439 5461
imp 5462 89
= 2760 1022
imp 5464 89
all 5465
imp 5466 89
imp 5467 1306
= 1023 765
imp 5469 89
all 5470
imp 5471 89
+ 1321 112
= 5473 1179
= 169 2923
imp 5475 89
all 5476
imp 5477 89
imp 5478 297
all 5479
all 5480
s 1048
* 5482 5
s 5483
= 637 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 127
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
imp 5497 89
imp 5481 5498
imp 5499 89
imp 5500 89
imp 258 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 1378
imp 5510 89
imp 5511 89
imp 2807 5512
imp 5513 89
imp 5514 89
imp 5474 5515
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
imp 5526 89
all 5527
imp 5528 89
imp 5472 5529
imp 5530 89
imp 5468 5531
imp 5532 89
imp 2769 1031
+ 765 1
= 5535 597
imp 5536 89
all 5537
imp 5538 89
imp 5539 191
imp 5540 89
imp 5534 5541
imp 5542 89
* 5 848
* 127 1
= 5544 5545
imp 5543 5546
imp 5533 5547
imp 5463 5548
all 5549
= 2904 765
imp 5551 89
all 5552
imp 5553 89
imp 5554 2097
= 5535 798
imp 5556 89
all 5557
imp 5558 89
+ 1179 112
= 5560 1084
= 637 2782
imp 5562 89
all 5563
imp 5564 89
+ 2787 127
= 17 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5565 5571
imp 5572 89
imp 5573 89
imp 2779 5574
imp 5575 89
imp 5576 89
imp 258 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 2104
imp 5586 89
imp 5587 89
imp 2950 5588
imp 5589 89
imp 5590 89
imp 5561 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5559 5605
imp 5606 89
imp 5555 5607
imp 5608 89
= 2904 1222
imp 5610 89
all 5611
imp 5612 89
imp 5613 1306
= 2760 798
imp 5615 89
all 5616
imp 5617 89
+ 1648 112
= 5619 1084
= 169 3515
imp 5621 89
all 5622
imp 5623 89
imp 5624 297
all 5625
all 5626
s 2780
* 5628 5
s 5629
= 637 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 127
= 17 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
imp 5643 89
imp 5627 5644
imp 5645 89
imp 5646 89
imp 258 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 1378
imp 5656 89
imp 5657 89
imp 2950 5658
imp 5659 89
imp 5660 89
imp 5620 5661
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
imp 5672 89
all 5673
imp 5674 89
imp 5618 5675
imp 5676 89
imp 5614 5677
imp 5678 89
imp 5559 2766
+ 798 1
= 5681 765
imp 5682 89
all 5683
imp 5684 89
imp 5685 191
imp 5686 89
imp 5680 5687
imp 5688 89
* 5 1022
= 5690 70
imp 5689 5691
imp 5679 5692
imp 5609 5693
all 5694
all 5695
= 3494 127
imp 5697 89
all 5698
imp 5699 89
imp 5700 2097
= 128 1036
imp 5702 89
all 5703
imp 5704 89
= 1639 1047
imp 3542 2107
imp 5707 89
imp 5708 89
imp 5706 5709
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
imp 5720 89
all 5721
imp 5722 89
imp 5705 5723
imp 5724 89
imp 5701 5725
imp 5726 89
= 3494 636
imp 5728 89
all 5729
imp 5730 89
imp 5731 1306
= 637 1036
imp 5733 89
all 5734
imp 5735 89
= 1733 1047
imp 3542 2132
imp 5738 89
imp 5739 89
imp 5737 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5736 5754
imp 5755 89
imp 5732 5756
imp 5757 89
imp 5705 2977
+ 1036 1
= 5760 127
imp 5761 89
all 5762
imp 5763 89
imp 5764 191
imp 5765 89
imp 5759 5766
imp 5767 89
imp 5768 2165
imp 5758 5769
imp 5727 5770
all 5771
all 5772
all 5773
spec 2172 446 3010
spec 5774 127 5775
spec 5696 17 5776
spec 5550 5 5777
spec 5438 1 5778
mp 3316 5779 3010
mp 5330 5780 3010
mp 5134 5781 3010
refl 5171
law 5783
subst 5271 5171 70 5782 5784
= 1046 5
imp 5786 89
all 5787
imp 5788 89
= 113 112
imp 5790 89
all 5791
imp 5792 89
= 128 127
imp 5794 89
all 5795
imp 5796 89
= 5191 2240
imp 5798 89
all 5799
imp 5800 89
imp 4029 5801
imp 5797 5802
= 2155 446
imp 5804 89
all 5805
imp 5806 89
+ 5249 1
= 5808 5240
imp 5809 89
all 5810
imp 5811 89
imp 108 5812
imp 5807 5813
all 5814
= 1030 112
imp 5816 89
all 5817
imp 5818 89
* 590 17
+ 5820 1
= 5821 148
imp 5822 89
all 5823
imp 5824 89
imp 108 5825
imp 5819 5826
all 5827
all 5828
spec 157 17 3010
spec 5829 17 5830
spec 5815 636 5831
spec 5803 1 5832
spec 92 17 3010
mp 5793 5833 5834
+ 638 446
+ 5836 1
+ 5 446
= 5837 5838
imp 5839 89
all 5840
imp 5841 89
+ 848 5
+ 5843 1
= 5844 18
imp 5845 89
all 5846
imp 5847 89
= 2352 17
imp 5849 89
all 5850
imp 5851 89
imp 5848 5852
+ 1022 5
+ 5854 1
= 5855 18
imp 5856 89
all 5857
imp 5858 89
= 1023 17
imp 5860 89
all 5861
imp 5862 89
imp 5859 5863
all 5864
spec 166 636 3010
spec 5865 1 5866
spec 5853 127 5867
+ 848 590
+ 5869 1
= 5870 5
imp 5871 89
all 5872
imp 5873 89
+ 1 127
= 590 1
+ 1 446
= 2155 5877
spec 15 127 3010
spec 5878 1 5879
mp 5126 3010 3010
intro 5881
intro 5882
mp 5133 3010 5883
intro 5884
dne 5885
= 5837 590
imp 5887 89
all 5888
imp 5889 89
= 2155 5836
imp 5891 89
all 5892
imp 5893 89
= 1030 5869
imp 5895 89
all 5896
imp 5897 89
imp 5874 4196
imp 5898 5899
= 2755 5
imp 5901 89
all 5902
imp 5903 89
imp 108 5904
imp 5145 5905
all 5906
+ 636 127
spec 125 127 3010
spec 5907 5908 5909
spec 5900 446 5910
+ 127 636
= 5912 5908
spec 5892 636 3010
+ 446 638
= 5915 1
+ 127 127
+ 51 5917
= 1 5836
= 5836 1
+ 51 127
+ 5921 127
+ 4342 1
+ 51 2155
= 5923 5924
+ 51 5
+ 5926 1
+ 51 8
= 5927 5928
all 5929
spec 23 51 3010
spec 5930 127 5931
spec 5925 127 5932
= 5836 5877
= 638 1
+ 127 51
spec 5878 51 5879
= 1 4354
= 4354 1
s 3857
+ 446 0
s 5941
= 5942 193
add0 127
law 5944
refl 5940
law 5946
subst 5943 3857 127 5945 5947
addS 127 0
law 5949
subst 5939 5940 636 5948 5950
refl 5936
law 5952
subst 5938 5936 636 5951 5953
subst 5935 5936 5921 5937 5954
refl 5908
law 5956
subst 5934 636 5921 5955 5957
subst 5920 5922 5918 5933 5958
subst 5919 5908 5918 5959 5957
+ 127 5921
+ 446 313
= 5962 5924
+ 590 8
+ 5 1030
= 5964 5965
all 5966
spec 34 127 3010
spec 5967 51 5968
spec 5963 127 5969
= 5915 2155
refl 5912
law 5972
subst 5971 636 5921 5955 5973
subst 5916 5961 5918 5970 5974
subst 5916 5918 5908 5960 5975
mp 5913 5914 5976
intro 5977
mp 5894 5911 5978
all 3318
imp 5980 89
= 5837 2663
imp 5982 89
all 5983
imp 5984 89
= 5870 3329
imp 5986 89
all 5987
imp 5988 89
= 3330 5
imp 5990 89
all 5991
imp 5992 89
imp 5993 5874
imp 5989 5994
+ 1022 597
+ 5996 1
= 5997 17
imp 5998 89
all 5999
imp 6000 89
= 5997 5
imp 6002 89
all 6003
imp 6004 89
imp 108 6005
imp 6001 6006
all 6007
spec 125 5908 3010
spec 6008 2310 6009
spec 5995 446 6010
= 5837 5836
imp 6012 89
all 6013
imp 6014 89
= 5870 5869
imp 6016 89
all 6017
imp 6018 89
imp 5874 5874
imp 6019 6020
spec 6008 5908 6009
spec 6021 2310 6022
= 5908 5908
imp 5920 5874
spec 110 5908 3010
spec 6025 5908 6026
mp 6024 6027 5957
mp 6015 6023 6028
+ 5917 1
= 6030 2663
imp 6031 89
all 6032
imp 6033 89
= 5837 5917
imp 6035 89
all 6036
imp 6037 89
+ 446 446
= 5870 6039
imp 6040 89
all 6041
imp 6042 89
+ 6039 1
= 6044 5
imp 6045 89
all 6046
imp 6047 89
imp 6048 5874
imp 6043 6049
+ 112 112
spec 6008 6051 6009
spec 6050 2310 6052
= 5870 553
imp 6054 89
all 6055
imp 6056 89
imp 4196 6057
imp 2564 6058
+ 1022 17
+ 6060 1
+ 590 5
= 6061 6062
imp 6063 89
all 6064
imp 6065 89
imp 108 6066
imp 1027 6067
all 6068
+ 1222 17
+ 6070 1
= 6071 135
imp 6072 89
all 6073
imp 6074 89
imp 108 6075
imp 2859 6076
all 6077
all 6078
spec 144 636 3010
spec 6079 112 6080
spec 6069 127 6081
spec 6059 112 6082
mp 1633 6083 3010
= 2155 638
imp 6085 89
all 6086
imp 6087 89
= 1030 848
imp 6089 89
all 6090
imp 6091 89
imp 4029 4196
imp 6092 6093
spec 5907 636 5909
spec 6094 112 6095
spec 102 127 3010
mp 6088 6096 6097
mp 1633 6098 3010
mp 2159 6084 6099
mp 6038 6053 6100
= 6051 2310
= 5917 1
imp 6103 6048
spec 110 6051 3010
spec 6104 2310 6105
= 1 2663
= 2663 1
+ 51 51
* 6109 112
* 6109 127
= 6111 1
* 51 112
+ 6113 6113
* 51 127
+ 6115 6115
= 6116 1
+ 112 6113
+ 127 6115
= 6119 128
spec 56 112 3010
refl 6118
law 6122
subst 6120 6113 112 6121 6123
+ 1 6115
= 6116 6125
refl 6114
law 6127
subst 6126 6113 112 6121 6128
subst 6117 6118 6051 6124 6129
* 6109 1
+ 55 55
= 6131 6132
* 5926 1
+ 55 59
= 6134 6135
all 6136
spec 80 51 3010
spec 6137 51 6138
spec 6133 112 6139
subst 6112 6114 6051 6130 6140
* 1 127
= 2663 6142
= 1 6109
= 6109 1
+ 51 0
s 6146
= 6147 193
add0 51
law 6149
refl 6147
law 6151
subst 6148 6146 51 6150 6152
addS 51 0
law 6154
subst 6145 6147 242 6153 6155
refl 6109
law 6157
subst 6144 6109 242 6156 6158
refl 2310
law 6160
subst 6143 242 6109 6159 6161
subst 6108 6110 6051 6141 6162
subst 6107 2310 6051 6163 6161
mp 6102 6106 6164
mp 6034 6101 6165
mp 5985 6029 6166
mp 5985 6011 6167
= 3019 597
imp 6169 89
imp 2309 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 2305 6175
imp 6176 89
imp 3017 6177
imp 6178 89
all 6170
imp 6180 89
imp 6179 6181
= 2174 765
imp 6183 89
imp 501 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 322 6189
imp 6190 89
imp 2289 6191
imp 6192 89
all 6184
imp 6194 89
imp 6193 6195
all 6196
spec 2298 446 3010
spec 6197 242 6198
spec 6182 112 6199
mp 3327 6200 3010
mp 5981 6168 6201
mp 5890 5979 6202
mp 2570 5886 6203
subst 3750 128 446 6204 3752
subst 5876 128 5875 5880 6205
subst 5874 446 5875 6206 6202
mp 5842 5868 6207
mp 5789 5835 6208
subst 5195 70 5171 5785 6209
mp 5178 5270 6210
mp 5170 5172 6211
intro 6212
mp 5155 5163 6213
mp 117 3010 6214
intro 6215
gen 6216
mp 5136 5154 6217
intro 6218
dne 6219
intro 6220
intro 6221
intro 6222
intro 6223
gen 6224
gen 6225
gen 6226
gen 6227
gen 6228
mp 2331 5125 6229
intro 6230
imp 2201 89
all 6232
= 1 127
imp 1306 6234
= 2209 446
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 234 6240
imp 6241 89
imp 322 6242
imp 6243 89
imp 6235 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
spec 2224 17 3010
spec 6249 5 6250
all 2266
imp 6252 89
spec 2266 1 3010
imp 2565 2097
+ 2230 1
= 6256 446
imp 6257 89
imp 2239 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 441 6263
imp 6264 89
imp 6255 6265
imp 6266 89
imp 2565 6234
+ 5545 5
= 6269 446
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 2263 6274
imp 6275 89
imp 441 6276
imp 6277 89
imp 6268 6278
imp 6279 89
imp 6280 2265
imp 6267 6281
imp 1028 1306
= 313 446
imp 6284 89
all 6285
imp 6286 89
= 7 590
imp 6288 89
all 6289
imp 6290 89
= 5808 590
imp 6292 89
imp 6291 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6287 6298
imp 6299 89
imp 6283 6300
imp 6301 89
= 1 446
imp 1028 6303
* 446 1
+ 6305 5
= 6306 590
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 2239 6311
imp 6312 89
imp 6287 6313
imp 6314 89
imp 6304 6315
imp 6316 89
imp 6317 2242
imp 6302 6318
all 6319
= 2264 597
imp 6321 89
imp 2263 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 571 6327
imp 6328 89
imp 2259 6329
imp 6330 89
= 1 590
imp 2097 6332
= 2190 597
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 501 6338
imp 6339 89
imp 571 6340
imp 6341 89
imp 6333 6342
imp 6343 89
= 2174 590
imp 6344 6345
imp 6331 6346
all 6347
all 6348
spec 2287 112 3010
spec 6349 17 6350
spec 6320 5 6351
spec 6282 1 6352
mp 2275 6353 3010
mp 2201 6354 3010
mp 2175 6254 6355
intro 6356
mp 6253 3010 6357
intro 6358
gen 6359
mp 6233 6251 6360
intro 6361
dne 6362
intro 6363
gen 6364
gen 6365
gen 6366
mp 2299 6231 6367
intro 6368
imp 2097 89
imp 6280 2268
imp 6267 6371
imp 441 6372
imp 6317 2245
imp 6302 6374
imp 6287 6375
all 6376
imp 6345 89
imp 501 6378
imp 6379 89
imp 6344 6380
imp 6331 6381
imp 571 6382
all 6383
all 6384
spec 2281 112 3010
spec 6385 17 6386
spec 6377 5 6387
spec 6373 1 6388
= 0 17
imp 6390 89
= 2 112
imp 6392 89
all 6393
imp 6394 89
= 0 1
imp 6396 89
imp 6397 326
imp 97 6398
spec 210 0 3010
spec 6399 17 6400
spec 97 17 3010
mp 6395 6401 6402
refl 0
law 6404
subst 191 0 17 3010 6405
mp 2097 3010 6406
intro 6407
mp 6391 6403 6408
mp 571 6389 6409
mp 2275 6410 3010
mp 2201 6411 3010
mp 2175 3010 3010
intro 6413
intro 6414
mp 2177 6412 6415
intro 6416
dne 6417
mp 2175 3010 6418
intro 6419
= 523 1
mp 2189 3010 3010
intro 6422
intro 6423
mp 2200 3010 6424
intro 6425
dne 6426
mp 2097 6427 3010
spec 3 1 3010
= 523 13
= 430 1
* 0 5
spec 49 5 3010
* 1 17
= 430 6434
refl 69
law 6436
subst 6435 17 0 3010 6437
subst 6431 6432 0 6433 6438
refl 2174
law 6440
subst 6430 69 0 6439 6441
subst 6421 2 1 6429 6442
subst 6421 1 112 6428 6443
mp 2175 3010 6444
intro 6445
mp 6370 6420 6446
intro 6447
dne 6448
intro 6449
intro 6450
gen 6451
gen 6452
gen 6453
gen 6454
mp 2288 6369 6455
intro 6456
mp 2272 3010 3010
intro 6458
intro 6459
mp 2274 3010 6460
intro 6461
dne 6462
mp 571 6463 3010
= 169 127
imp 6465 89
all 6466
imp 6467 89
= 523 127
imp 6469 89
imp 6468 6470
imp 6471 89
+ 5545 17
= 6473 446
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6468 6478
imp 6479 89
imp 2229 6475
imp 6481 89
* 446 127
+ 6483 1
= 6484 590
imp 6485 89
imp 6291 6486
imp 6487 89
= 112 1
= 5 17
imp 6490 89
imp 6489 6491
+ 2230 5
= 6493 446
imp 6494 89
imp 589 6495
imp 6496 89
= 740 590
imp 6498 89
all 6499
imp 6500 89
+ 6483 17
= 6502 590
imp 6503 89
imp 6501 6504
imp 6505 89
+ 5240 1
= 6507 590
imp 6508 89
imp 6291 6509
imp 6510 89
= 127 5
imp 6512 2248
imp 6513 89
imp 6511 6514
imp 6506 6515
= 637 597
imp 6517 89
all 6518
imp 6519 89
* 590 446
+ 6521 112
= 6522 597
imp 6523 89
imp 6520 6524
imp 6525 89
= 7 597
imp 6527 89
all 6528
imp 6529 89
* 590 5
+ 6531 1
= 6532 597
imp 6533 89
imp 6530 6534
imp 6535 89
= 446 5
imp 6489 89
imp 6537 6538
imp 6539 89
imp 6536 6540
imp 6526 6541
all 6542
= 740 765
imp 6544 89
all 6545
imp 6546 89
* 597 590
+ 6548 17
= 6549 765
imp 6550 89
imp 6547 6551
imp 6552 89
= 7 765
imp 6554 89
all 6555
imp 6556 89
* 597 5
+ 6558 1
= 6559 765
imp 6560 89
imp 6557 6561
imp 6562 89
= 590 5
imp 6564 2248
imp 6565 89
imp 6563 6566
imp 6553 6567
all 6568
all 6569
= 740 798
imp 6571 89
all 6572
imp 6573 89
* 765 112
+ 6575 17
= 6576 798
imp 6577 89
imp 6574 6578
imp 6579 89
= 7 798
imp 6581 89
all 6582
imp 6583 89
* 765 5
+ 6585 1
= 6586 798
imp 6587 89
imp 6584 6588
imp 6589 89
imp 6590 2250
imp 6580 6591
all 6592
all 6593
all 6594
= 2231 1036
imp 6596 89
imp 2229 6597
imp 6598 89
= 2241 1036
imp 6600 89
imp 2239 6601
imp 6602 89
imp 6603 2250
imp 6599 6604
all 6605
all 6606
all 6607
all 6608
spec 2257 446 3010
spec 6609 127 6610
spec 6595 112 6611
spec 6570 5 6612
spec 6543 1 6613
spec 6516 17 6614
mp 6497 6615 3010
mp 6482 6616 3010
mp 6490 3010 3010
intro 6618
intro 6619
mp 6492 6617 6620
intro 6621
dne 6622
subst 6488 5 17 6623 3010
intro 6624
mp 2229 3010 3010
mp 6474 6626 3010
intro 6627
mp 6482 6625 6628
mp 2235 3010 6629
intro 6630
gen 6631
mp 6476 3010 6632
intro 6633
dne 6634
intro 6635
mp 6477 3010 3010
intro 6637
intro 6638
mp 6479 3010 6639
intro 6640
dne 6641
mp 6477 6636 6642
intro 6643
mp 6468 3010 3010
intro 6645
intro 6646
mp 6479 3010 6647
intro 6648
dne 6649
mp 6468 6644 6650
intro 6651
= 5 127
imp 2565 6653
imp 441 6480
imp 6655 89
imp 6654 6656
mp 6655 3010 3010
intro 6658
intro 6659
mp 6657 3010 6660
intro 6661
dne 6662
mp 441 6663 3010
mp 6480 6652 6664
intro 6665
mp 2265 3010 3010
intro 6667
intro 6668
mp 2267 3010 6669
intro 6670
dne 6671
mp 2265 6666 6672
intro 6673
mp 2263 3010 3010
intro 6675
intro 6676
mp 2267 3010 6677
intro 6678
dne 6679
mp 2263 6674 6680
intro 6681
mp 2268 6682 3010
mp 6472 3010 6683
intro 6684
gen 6685
mp 2270 6464 6686
intro 6687
dne 6688
intro 6689
intro 6690
intro 6691
gen 6692
gen 6693
gen 6694
gen 6695
mp 2282 6457 6696
intro 6697
= 446 193
imp 6699 89
all 6700
spec 419 127 3010
= 313 380
imp 6703 89
all 6704
imp 6705 89
= 313 636
imp 6707 89
all 6708
imp 6709 89
= 637 5
imp 6711 89
all 6712
imp 6713 89
imp 6714 326
imp 6710 6715
imp 108 326
imp 322 6717
all 6718
spec 125 51 3010
spec 6719 168 6720
spec 6716 127 6721
imp 97 317
spec 175 0 3010
spec 6723 17 6724
mp 6395 6725 6402
mp 6706 6722 6726
intro 6626
intro 6728
mp 2234 3010 6729
intro 6730
dne 6731
mp 2229 6727 6732
mp 6287 6702 6733
= 127 17
imp 2246 89
imp 6735 6736
imp 6737 89
= 637 6
imp 6739 89
all 6740
imp 6741 89
* 193 127
+ 6743 112
= 6744 590
imp 6745 89
imp 6742 6746
imp 6747 89
* 193 17
+ 6749 5
= 6750 590
imp 6751 89
imp 173 6752
imp 6753 89
= 446 1
imp 4034 6755
imp 4196 6756
spec 214 127 3010
spec 6757 17 6758
= 740 168
imp 6760 89
all 6761
imp 6762 89
* 6 112
+ 6764 17
= 6765 597
+ 58 127
= 6767 597
imp 6768 445
imp 6766 6769
imp 6763 6770
+ 278 112
= 6772 765
+ 979 446
= 6774 765
imp 6775 204
imp 6773 6776
imp 1906 6777
all 6778
+ 2088 127
= 6780 798
= 662 798
imp 6782 204
imp 6781 6783
imp 1727 6784
all 6785
all 6786
= 644 1036
= 647 1036
imp 6789 204
imp 6788 6790
imp 642 6791
all 6792
all 6793
all 6794
= 644 1179
= 647 1179
imp 6797 204
imp 6796 6798
imp 642 6799
all 6800
all 6801
all 6802
all 6803
spec 656 590 3010
spec 6804 1 6805
spec 6795 5 6806
spec 6787 112 6807
spec 6779 17 6808
spec 6771 127 6809
mp 173 6810 3010
mp 6751 6811 3010
mp 6745 6812 3010
mp 2560 6759 6813
= 1046 168
imp 6815 89
all 6816
imp 6817 89
* 6 446
+ 6819 127
= 6820 597
+ 58 17
= 6822 597
imp 6823 4034
imp 6821 6824
imp 6818 6825
= 2352 380
imp 6827 89
all 6828
imp 6829 89
+ 278 446
= 6831 765
+ 979 112
= 6833 765
imp 6834 204
imp 6832 6835
imp 6830 6836
all 6837
= 1023 636
imp 6839 89
all 6840
imp 6841 89
+ 2088 590
= 6843 798
imp 6844 6783
imp 6842 6845
all 6846
all 6847
spec 6795 112 6806
spec 6848 5 6849
spec 6838 127 6850
spec 6826 17 6851
mp 6742 6852 3010
mp 6745 6853 3010
mp 6751 6854 3010
mp 2468 6814 6855
mp 6735 3010 6856
+ 6743 5
= 6744 6858
= 5875 42
imp 6860 6735
= 5877 13
imp 6862 6537
all 6863
spec 46 112 3010
spec 6864 5 6865
spec 6861 6743 6866
= 6820 1
= 597 1
= 6765 6822
refl 127
law 6871
subst 6303 127 17 6856 6872
refl 6750
law 6874
subst 6870 17 127 6873 6875
= 1 6765
subst 6877 6750 590 3010 6875
subst 6869 6750 6858 6876 6878
subst 6868 590 6858 6879 3010
mp 6859 6867 6880
mp 2246 6857 6881
intro 6882
intro 6883
mp 6751 3010 3010
intro 6885
intro 6886
mp 6753 3010 6887
intro 6888
dne 6889
mp 6751 6884 6890
intro 6891
mp 173 3010 3010
intro 6893
intro 6894
mp 6753 3010 6895
intro 6896
dne 6897
mp 173 6892 6898
intro 6899
* 1 112
+ 6901 17
= 6902 597
imp 6903 89
imp 5159 6904
imp 6905 89
subst 6906 446 193 3010 3010
mp 6754 6900 6907
intro 6908
mp 6745 3010 3010
intro 6910
intro 6911
mp 6747 3010 6912
intro 6913
dne 6914
mp 6745 6909 6915
intro 6916
mp 6742 3010 3010
intro 6918
intro 6919
mp 6747 3010 6920
intro 6921
dne 6922
mp 6742 6917 6923
intro 6924
* 1 446
+ 6926 127
= 6927 597
imp 6928 89
imp 5789 6929
imp 6930 89
subst 6931 446 193 3010 3010
mp 6748 6925 6932
mp 6738 3010 6933
intro 6934
gen 6935
mp 6701 6734 6936
intro 6937
dne 6938
intro 6939
intro 6940
gen 6941
gen 6942
gen 6943
gen 6944
gen 6945
gen 6946
mp 2258 6698 6947
intro 6948
= 2174 127
imp 6950 89
imp 501 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 326 6959
spec 2186 5 3010
spec 6960 1 6961
spec 6399 1 6400
spec 97 1 3010
mp 97 6963 6964
subst 191 0 1 3010 6405
mp 191 3010 6966
intro 6967
mp 6397 6965 6968
mp 326 6962 6969
imp 6233 89
imp 6280 89
all 6972
imp 6973 89
spec 6972 1 3010
imp 2268 6280
imp 2245 6317
all 6977
imp 6380 6344
all 6979
all 6980
spec 2205 112 3010
spec 6981 17 6982
spec 6978 5 6983
spec 6976 1 6984
mp 2178 6985 3010
mp 2201 6975 6986
intro 6987
mp 6974 3010 6988
intro 6989
gen 6990
mp 2180 3010 6991
intro 6992
dne 6993
mp 6971 3010 6994
intro 6995
gen 6996
mp 2183 6970 6997
intro 6998
dne 6999
mp 2223 3010 7000
intro 7001
= 5 5
imp 191 7003
+ 59 17
= 7005 17
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 186 7010
imp 7011 89
imp 326 7012
imp 7013 89
imp 7004 7014
imp 7015 89
spec 2221 5 3010
refl 5
law 7018
intro 7019
mp 7004 3010 7020
imp 326 6397
spec 189 0 3010
spec 7022 1 7023
mp 326 7024 3010
= 1 5
refl 1
law 7027
subst 7026 1 0 3010 7028
mp 6396 7025 7029
intro 7030
dne 7031
intro 7032
mp 7013 7021 7033
intro 7034
mp 7016 7017 7035
intro 7036
mp 2223 3010 7037
intro 7038
mp 192 7002 7039
intro 7040
dne 7041
gen 7042
gen 7043
mp 2225 6949 7044
intro 7045
spec 7022 17 7023
= 313 168
imp 7048 89
all 7049
imp 7050 89
imp 186 326
imp 7051 7052
spec 6719 193 6720
spec 7053 17 7054
spec 6723 1 6724
mp 97 7056 6964
mp 317 7055 7057
mp 501 3010 3010
intro 7059
intro 7060
mp 2177 3010 7061
intro 7062
dne 7063
mp 501 7058 7064
mp 571 7047 7065
refl 17
law 7067
subst 2188 17 0 3010 7068
mp 6390 7066 7069
intro 7070
dne 7071
intro 7072
mp 2189 3010 7073
mp 501 3010 7064
spec 2192 5 3010
mp 2177 3010 6415
intro 7077
dne 7078
mp 2175 7076 7079
intro 7080
mp 2194 7075 7081
intro 7082
intro 7083
mp 2198 7074 7084
intro 7085
intro 7086
gen 7087
gen 7088
gen 7089
gen 7090
mp 2206 7046 7091
intro 7092
spec 419 1 3010
mp 326 7094 3010
+ 148 1
= 7096 127
imp 7097 89
imp 2263 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
= 2174 446
imp 7107 89
imp 501 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
subst 2207 5 193 3010 7019
= 7 168
imp 7118 89
all 7119
imp 7120 89
+ 979 5
= 7122 127
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
imp 7129 89
all 7130
spec 397 1 3010
spec 396 17 7132
= 7 636
imp 7134 89
all 7135
imp 7136 89
+ 2088 1
= 7138 446
imp 7139 89
imp 7137 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
= 7 638
imp 7149 89
all 7150
imp 7151 89
+ 643 1
= 7153 590
imp 7154 89
imp 7152 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
spec 7161 1 3010
imp 661 7124
imp 7165 89
spec 7143 5 3010
mp 661 3010 3010
mp 7123 7168 3010
intro 7169
mp 7166 7167 7170
intro 7171
mp 7145 7164 7172
intro 7173
mp 7163 3010 7174
intro 7175
gen 7176
mp 7125 3010 7177
intro 7178
dne 7179
intro 7180
mp 7126 3010 3010
intro 7182
intro 7183
mp 7128 3010 7184
intro 7185
dne 7186
mp 7126 7181 7187
intro 7188
mp 7121 3010 3010
intro 7190
intro 7191
mp 7128 3010 7192
intro 7193
dne 7194
mp 7121 7189 7195
intro 7196
mp 7129 7197 3010
mp 7148 3010 7198
intro 7199
gen 7200
mp 7131 7133 7201
intro 7202
dne 7203
subst 7116 193 5 7117 7204
mp 7106 3010 7205
intro 7206
gen 7207
mp 196 7095 7208
intro 7209
dne 7210
intro 7211
gen 7212
gen 7213
mp 2187 7093 7214
intro 7215
imp 1633 89
* 17 380
+ 2164 7218
+ 70 7218
= 7219 7220
+ 5216 1
= 7222 7096
= 5216 148
imp 7223 7224
= 5174 8
= 5173 5
imp 7226 7227
all 7228
spec 40 2164 3010
spec 7229 70 7230
spec 7225 7218 7231
* 112 636
+ 5216 7233
= 7234 1
* 18 380
+ 112 17
* 7237 636
= 7238 1
* 636 17
* 193 112
+ 148 7233
= 7241 7242
= 1 4180
mp 2154 3010 3010
intro 7245
intro 7246
mp 2162 3010 7247
intro 7248
dne 7249
imp 4029 89
imp 7251 4034
spec 240 127 3010
spec 7252 112 7253
mp 7217 7254 3010
mp 1638 7250 7255
refl 113
law 7257
subst 7244 113 127 7256 7258
subst 6303 127 113 7259 6872
s 4180
* 7261 112
= 7262 1
* 17 112
+ 17 7264
+ 6434 7265
= 1 7242
= 7242 1
+ 6434 7218
* 5 112
+ 7270 7233
+ 7270 1
= 7271 7272
= 7233 1
* 17 4405
* 112 5921
= 7276 1
* 17 51
+ 7278 7264
* 112 51
* 112 127
+ 7280 7281
+ 1 7281
= 7282 7283
spec 53 17 3010
refl 7279
law 7286
subst 7284 7278 17 7285 7287
* 112 313
+ 7280 335
= 7289 7290
* 127 8
+ 2240 5545
= 7292 7293
all 7294
spec 74 17 3010
spec 7295 51 7296
spec 7291 112 7297
subst 7277 7279 7265 7288 7298
= 7233 335
= 636 1
= 128 5875
spec 15 112 3010
spec 7302 51 7303
= 1 5936
= 5936 1
= 5940 193
refl 4437
law 7308
subst 7307 4060 112 4062 7309
addS 112 0
law 7311
subst 7306 4437 380 7310 7312
refl 4432
law 7314
subst 7305 4432 380 7313 7315
subst 7301 4432 4405 7304 7316
refl 7218
law 7318
subst 7300 380 4405 7317 7319
subst 7274 7275 7265 7299 7320
refl 7269
law 7322
subst 7273 7218 7265 7321 7323
+ 1 7233
= 7242 7325
= 335 6901
spec 66 17 3010
spec 7327 1 7328
refl 7220
law 7330
subst 7326 70 6434 7329 7331
subst 7268 7269 7266 7324 7332
subst 7267 7220 7266 7333 7331
+ 51 4428
* 7335 17
+ 5 127
+ 51 7337
* 7338 112
= 7339 1
+ 6434 7264
+ 17 7341
+ 112 7272
+ 7270 113
= 7343 7344
spec 4350 6434 4351
spec 7345 7264 7346
* 51 17
* 4428 17
+ 7348 7349
* 7337 112
+ 6113 7351
= 7352 1
+ 17 7349
+ 112 7351
= 7355 113
= 7351 1
+ 6434 430
+ 7270 2230
= 7359 7272
= 5545 6142
spec 66 112 3010
spec 7361 17 7362
refl 7358
law 7364
subst 7360 430 7264 7363 7365
* 7337 1
+ 59 5545
= 7367 7368
spec 80 1 3010
spec 79 112 7370
spec 7369 17 7371
subst 7357 7358 7341 7366 7372
refl 7354
law 7374
subst 7356 7349 7341 7373 7375
+ 1 7351
= 7352 7377
spec 56 17 3010
refl 7350
law 7380
subst 7378 7348 17 7379 7381
subst 7353 7354 7342 7376 7382
* 7338 1
+ 55 7367
= 7384 7385
spec 6137 4428 6138
spec 7386 17 7387
subst 7340 7350 7342 7383 7388
subst 7340 7342 7266 7347 7389
= 7262 6901
s 113
= 7261 1
+ 4428 51
+ 7337 51
= 7395 1
+ 1 4405
+ 5 313
= 7398 5928
spec 34 1 3010
spec 33 51 7400
spec 7399 112 7401
+ 1 4432
+ 5 5936
= 7404 8
refl 7403
law 7406
subst 7405 4432 4405 7304 7407
+ 7337 1
= 7409 4348
spec 23 1 3010
spec 22 112 7411
spec 7410 51 7412
subst 7396 7403 7397 7408 7413
subst 7396 7397 7335 7402 7414
s 4428
= 1 7395
+ 4428 0
s 7418
+ 7337 0
s 7420
= 7421 193
add0 4428
law 7423
refl 7419
law 7425
subst 7422 7418 4428 7424 7426
addS 4428 0
law 7428
subst 7396 7419 7416 7427 7429
refl 7394
law 7431
subst 7417 7394 7416 7430 7432
= 7261 193
spec 7302 1 7303
refl 7392
law 7436
subst 7434 113 4428 7435 7437
subst 7393 7416 7394 7433 7438
subst 7393 7394 7335 7415 7439
* 7392 17
refl 7441
law 7442
subst 7391 7392 7335 7440 7443
subst 7263 7336 7266 7390 7444
subst 7263 7266 7220 7334 7445
subst 7243 113 127 7260 7446
* 638 112
= 1 7448
= 18 0
imp 1799 7450
+ 590 446
* 59 7452
= 7453 17
imp 7454 89
imp 1146 7455
imp 7456 89
imp 7457 89
imp 1769 7458
imp 7459 89
imp 7460 89
imp 1836 7461
imp 7462 89
imp 7463 89
imp 1801 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 642 7478
imp 7479 89
imp 7451 7480
imp 7481 89
s 848
+ 7483 1
= 7484 638
imp 7485 89
all 7486
imp 7487 89
imp 7488 191
= 1046 848
imp 7490 89
all 7491
imp 7492 89
= 5281 1187
= 1046 5376
imp 7495 89
all 7496
imp 7497 89
+ 5381 446
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7498 7504
imp 7505 89
imp 7506 89
imp 5373 7507
imp 7508 89
imp 7509 89
imp 258 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 5306 1272
imp 7519 89
imp 7520 89
imp 7518 7521
imp 7522 89
imp 7523 89
imp 7494 7524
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
imp 7493 7538
imp 7539 89
imp 7489 7540
imp 7541 89
* 1 636
= 7448 7543
imp 7542 7544
imp 2626 7545
s 1022
+ 7547 1
= 7548 848
imp 7549 89
all 7550
imp 7551 89
imp 7552 191
= 2352 1022
imp 7554 89
all 7555
imp 7556 89
= 5365 1321
= 1046 5484
imp 7559 89
all 7560
imp 7561 89
+ 5489 446
= 17 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7562 7568
imp 7569 89
imp 7570 89
imp 5481 7571
imp 7572 89
imp 7573 89
imp 258 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 5401 1272
imp 7583 89
imp 7584 89
imp 7582 7585
imp 7586 89
imp 7587 89
imp 7558 7588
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
imp 7599 89
all 7600
imp 7601 89
imp 7557 7602
imp 7603 89
imp 7553 7604
imp 7605 89
* 1 638
= 1120 7607
imp 7606 7608
imp 2704 7609
all 7610
s 1222
+ 7612 1
= 7613 380
imp 7614 89
all 7615
imp 7616 89
imp 7617 191
= 740 1222
imp 7619 89
all 7620
imp 7621 89
= 1912 1648
= 1046 5630
imp 7624 89
all 7625
imp 7626 89
+ 5635 446
= 17 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7627 7633
imp 7634 89
imp 7635 89
imp 5627 7636
imp 7637 89
imp 7638 89
imp 258 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 1951
imp 7648 89
imp 7649 89
imp 7623 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7622 7664
imp 7665 89
imp 7618 7666
imp 7667 89
= 1469 2089
imp 7668 7669
imp 4016 7670
all 7671
all 7672
spec 2095 127 3010
spec 7673 112 7674
spec 7611 17 7675
spec 7546 18 7676
mp 2128 7677 3010
imp 5275 191
imp 2388 7521
imp 7680 89
imp 7681 89
imp 5282 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 5280 7696
imp 7697 89
imp 7679 7698
imp 7699 89
= 113 0
imp 7488 7701
* 59 4207
= 7703 17
imp 7704 89
imp 1146 7705
imp 7706 89
imp 7707 89
imp 5306 7708
imp 7709 89
imp 7710 89
imp 7518 7711
imp 7712 89
imp 7713 89
imp 7494 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7493 7728
imp 7729 89
imp 7702 7730
imp 7731 89
imp 7700 7732
imp 2626 7733
imp 5359 191
imp 1075 7585
imp 7736 89
imp 7737 89
imp 5366 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 5364 7752
imp 7753 89
imp 7735 7754
imp 7755 89
imp 7552 216
imp 5401 1843
imp 7758 89
imp 7759 89
imp 7582 7760
imp 7761 89
imp 7762 89
imp 7558 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7557 7777
imp 7778 89
imp 7757 7779
imp 7780 89
imp 7756 7781
imp 2704 7782
all 7783
= 2760 380
imp 7785 89
all 7786
imp 7787 89
imp 7788 191
= 1912 1179
imp 2807 1951
imp 7791 89
imp 7792 89
imp 7790 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 6547 7807
imp 7808 89
imp 7789 7809
imp 7810 89
imp 7617 216
imp 7647 2010
imp 7813 89
imp 7814 89
imp 7623 7815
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
imp 7826 89
all 7827
imp 7828 89
imp 7622 7829
imp 7830 89
imp 7812 7831
imp 7832 89
imp 7811 7833
imp 4016 7834
all 7835
all 7836
spec 2036 127 3010
spec 7837 112 7838
spec 7784 17 7839
spec 7734 5 7840
mp 2128 7841 3010
mp 2153 7842 3010
mp 7482 7678 7843
refl 7240
law 7845
subst 7449 7240 7236 7844 7846
subst 7239 7240 7220 7447 7847
+ 7270 7265
+ 5 7849
= 1 7238
+ 5 17
* 7852 4405
+ 17 112
* 7854 5921
= 7855 1
+ 5 7270
+ 7857 7265
* 17 127
+ 17 7859
+ 7860 1
+ 7859 1
+ 17 7862
= 7861 7863
+ 112 8
= 159 7865
all 7866
spec 23 5 3010
spec 7867 7270 7868
spec 7864 7265 7869
* 5 4405
+ 7871 7275
* 17 5921
+ 7873 7276
= 7874 1
+ 7857 7275
+ 7860 7276
= 7877 7861
refl 7876
law 7879
subst 7878 7275 7265 7299 7880
+ 1 7276
= 7874 7882
= 7873 1
* 5 51
+ 7885 7270
+ 7278 7859
+ 1 7859
= 7887 7888
spec 53 5 3010
refl 7886
law 7891
subst 7889 7885 5 7890 7892
* 17 313
+ 7278 70
= 7894 7895
* 112 8
+ 148 335
= 7897 7898
all 7899
spec 74 5 3010
spec 7900 51 7901
spec 7896 112 7902
subst 7884 7886 7857 7893 7903
refl 7872
law 7905
subst 7883 7871 7857 7904 7906
subst 7875 7876 7858 7881 7907
* 7854 1
+ 70 335
= 7909 7910
* 135 1
+ 335 59
= 7912 7913
all 7914
spec 80 5 3010
spec 7915 17 7916
spec 7911 4405 7917
subst 7856 7872 7858 7908 7918
subst 7856 7858 7850 7870 7919
* 7852 380
* 7854 636
= 7922 7909
refl 7921
law 7924
subst 7923 380 4405 7317 7925
= 7238 7543
spec 4429 5 4430
refl 7236
law 7929
subst 7927 18 7852 7928 7930
subst 7239 7921 7853 7926 7931
subst 7239 7853 7850 7920 7932
subst 7851 7236 7850 7933 7930
+ 7857 7218
+ 7860 7233
= 7936 7861
refl 7935
law 7938
subst 7937 7218 7265 7321 7939
= 7234 7325
= 5216 1
= 5216 70
refl 2164
law 7944
subst 7943 380 4405 7317 7945
subst 7942 7871 7857 7904 7946
refl 7219
law 7948
subst 7941 2164 7857 7947 7949
subst 7235 7935 7858 7940 7950
subst 7235 7858 7850 7870 7951
subst 7235 7850 7236 7934 7952
subst 7235 7236 7220 7848 7953
mp 7221 7232 7954
mp 2165 3010 7955
intro 7956
= 5216 64
imp 3989 191
imp 2564 7959
imp 5863 191
= 1177 1036
imp 1075 1275
imp 7963 89
imp 7964 89
imp 7962 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 5140 7979
imp 7980 89
imp 7961 7981
imp 7982 89
imp 7983 191
imp 5863 7984
all 7985
spec 1300 127 3010
spec 7986 112 7987
spec 7960 17 7988
mp 1633 7989 3010
mp 2128 7990 3010
subst 2188 17 0 7991 7068
= 7543 6432
imp 7700 191
imp 5275 7994
spec 7986 380 7987
spec 7995 5 7996
= 128 636
imp 7998 89
all 7999
imp 8000 89
imp 3034 4029
imp 2564 8002
imp 108 3719
imp 5863 8004
all 8005
spec 125 636 3010
spec 8006 112 8007
spec 8003 380 8008
mp 1633 8009 3010
spec 102 112 3010
mp 8001 8010 8011
mp 1727 7997 8012
mp 2153 8013 3010
subst 2207 5 0 8014 7019
* 0 636
= 8016 1
= 1 6432
spec 49 1 3010
refl 48
law 8020
subst 8018 48 0 8019 8021
* 0 4405
spec 49 4405 3010
= 8016 48
* 0 380
refl 8026
law 8027
subst 8025 380 4405 7317 8028
subst 8017 8023 0 8024 8029
subst 8017 0 48 8022 8030
subst 7993 0 5 8015 8031
subst 7958 0 17 7992 8032
mp 2165 3010 8033
intro 8034
mp 7217 7957 8035
intro 8036
dne 8037
intro 8038
intro 8039
intro 8040
gen 8041
gen 8042
gen 8043
gen 8044
gen 8045
mp 2173 7216 8046
intro 8047
imp 1305 89
imp 5789 89
= 8 446
imp 8051 89
all 8052
imp 8053 89
imp 8050 8054
spec 240 112 3010
spec 8055 17 8056
mp 8049 8057 3010
= 7240 2164
= 740 1224
imp 8060 89
all 8061
imp 8062 89
+ 1229 112
= 17 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8063 8069
imp 8070 89
imp 8071 89
imp 1221 8072
imp 8073 89
imp 8074 89
imp 258 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
spec 892 127 3010
= 7448 5216
* 848 127
= 8088 5173
imp 1146 89
all 8090
spec 892 17 3010
* 1022 446
= 8093 5186
= 69 193
imp 8095 89
all 8096
= 59 0
imp 8098 89
spec 198 59 3010
= 0 59
spec 7022 59 7023
= 313 148
imp 8103 89
all 8104
imp 8105 89
imp 326 8106
imp 571 8107
spec 333 5 3010
spec 8108 1 8109
= 740 1323
imp 8111 89
all 8112
imp 8113 89
+ 1328 112
= 17 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8114 8120
imp 8121 89
imp 8122 89
imp 1320 8123
imp 8124 89
imp 8125 89
imp 258 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 326
spec 991 590 3010
spec 8135 5 8136
mp 1372 8137 3010
mp 322 8110 8138
= 740 1470
imp 8140 89
all 8141
imp 8142 89
+ 1475 112
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 8151 89
imp 1468 8152
imp 8153 89
imp 8154 89
imp 258 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 326
spec 991 112 3010
spec 8164 1 8165
mp 1146 8166 3010
mp 326 8139 8167
mp 330 8102 8168
= 1 69
refl 59
law 8171
subst 8170 59 0 3010 8172
mp 8101 8169 8173
intro 8174
mp 8099 8100 8175
* 1222 590
* 446 1022
= 8177 8178
* 8177 193
* 8178 193
= 8180 8181
* 1187 597
* 8183 193
* 590 1222
* 8185 193
= 8184 8186
= 8183 8185
imp 8187 8188
* 1321 765
* 8190 193
= 8191 221
= 8190 5
imp 8192 8193
all 8194
spec 229 8177 3010
spec 8195 8178 8196
spec 8189 1 8197
* 8183 1
* 8185 1
= 8199 8200
* 8183 430
= 8202 1
* 69 590
* 1222 8204
* 8178 69
* 430 597
* 1187 8207
= 8208 1
* 1222 112
* 1187 127
= 8211 1
* 1022 17
* 8213 5
* 8214 446
* 8210 17
* 8216 590
= 8217 1
* 17 446
* 5 8219
* 446 597
* 17 8221
* 5 8222
+ 8220 8223
* 8185 430
= 1 8225
= 8225 1
+ 446 8221
* 5 17
* 8228 8229
* 590 765
+ 590 8231
* 8232 7264
= 8233 1
* 446 8229
* 8221 8229
+ 8235 8236
* 590 7264
* 8231 7264
+ 8238 8239
= 8240 1
+ 8220 8236
* 112 590
* 17 8243
+ 8244 8239
+ 8244 1
= 8245 8246
= 8239 1
* 17 597
* 5 8249
* 446 8250
* 112 765
* 17 8252
* 590 8253
= 8254 1
* 446 8249
* 5 8256
* 590 8252
* 17 8258
= 8259 70
= 8258 1
* 8219 597
* 8243 1
* 590 1
* 112 8264
= 8263 8265
* 2240 1
* 127 59
= 8267 8268
all 8269
spec 86 17 3010
spec 8270 446 8271
spec 8266 597 8272
* 5249 597
* 590 112
* 8275 765
* 1 765
= 8276 8277
* 1 590
= 8264 8279
spec 66 446 3010
spec 8280 17 8281
refl 8274
law 8283
subst 8278 5249 8219 8282 8284
= 1 8276
* 8275 1
* 590 335
= 8287 8288
* 6558 1
* 597 59
= 8290 8291
all 8292
spec 86 446 3010
spec 8293 17 8294
spec 8289 597 8295
subst 8286 8274 8256 8296 8284
subst 8261 8274 8262 8285 8297
subst 8261 8262 8222 8273 8298
refl 8257
law 8300
subst 8260 8256 8222 8299 8301
* 5 446
* 8303 8249
* 17 590
* 8305 1
* 17 8264
= 8306 8307
* 148 1
* 112 59
= 8309 8310
all 8311
spec 86 5 3010
spec 8312 446 8313
spec 8308 8249 8314
* 5240 8249
* 5820 8252
* 1 8252
= 8317 8318
spec 8280 5 8281
refl 8316
law 8321
subst 8319 5240 8303 8320 8322
= 1 8317
* 5820 1
* 590 70
= 8325 8326
spec 8293 5 8294
spec 8327 8249 8328
subst 8324 8316 8251 8329 8322
subst 8255 8316 8304 8323 8330
subst 8255 8304 8257 8315 8331
subst 8255 8257 8223 8302 8332
* 597 8229
* 446 8334
* 765 7264
* 590 8336
= 8337 8264
= 8336 1
* 597 17
* 5 8340
* 17 6575
= 8342 70
* 765 1
= 8344 8277
spec 66 597 3010
spec 8345 17 8346
refl 8341
law 8348
subst 8343 8340 8249 8347 8349
* 5 597
* 8351 17
* 17 765
* 8353 1
* 17 8344
= 8354 8355
spec 8312 597 8313
spec 8356 17 8357
* 6558 17
* 765 17
* 8360 112
= 8361 6901
spec 8345 5 8346
refl 8359
law 8364
subst 8362 6558 8351 8363 8365
= 1 8361
* 8360 1
* 765 70
= 8368 8369
* 798 5
* 8371 1
* 798 59
= 8372 8373
all 8374
spec 86 597 3010
spec 8375 5 8376
spec 8370 17 8377
subst 8367 8359 8334 8378 8365
subst 8339 8359 8352 8366 8379
subst 8339 8352 8341 8358 8380
subst 8339 8341 8250 8350 8381
refl 8335
law 8383
subst 8338 8334 8250 8382 8384
* 8231 1
* 590 8344
= 8386 8387
spec 8293 597 8294
spec 8388 8229 8389
subst 8248 8335 8251 8385 8390
subst 8248 8251 8223 8333 8391
refl 8242
law 8393
subst 8247 8236 8223 8392 8394
+ 1 8239
= 8240 8396
= 8238 1
* 5 5249
* 17 8275
= 8400 70
refl 8399
law 8402
subst 8401 5249 8219 8282 8403
* 8303 17
spec 8308 17 8314
* 5240 17
* 5820 112
= 8408 6901
refl 8407
law 8410
subst 8409 5240 8303 8320 8411
= 1 8408
spec 8327 17 8328
subst 8413 8407 8235 8414 8411
subst 8398 8407 8405 8412 8415
subst 8398 8405 8399 8406 8416
subst 8398 8399 8220 8404 8417
refl 8237
law 8419
subst 8397 8235 8220 8418 8420
subst 8241 8242 8224 8395 8421
* 8232 1
+ 8264 8386
= 8423 8424
+ 597 5
* 8426 1
* 597 1
+ 8428 59
= 8427 8429
all 8430
spec 80 446 3010
spec 8431 8221 8432
spec 8425 8229 8433
subst 8234 8237 8224 8422 8434
* 8228 69
* 8232 430
= 8437 8423
spec 7327 5 7328
refl 8436
law 8440
subst 8438 69 8229 8439 8441
* 1 430
= 8225 8443
= 8185 1
+ 51 597
* 446 8446
+ 51 765
* 590 8448
= 8449 1
* 446 51
+ 8451 8221
* 590 51
+ 8453 8231
+ 1 8231
= 8454 8455
spec 53 446 3010
refl 8452
law 8458
subst 8456 8451 446 8457 8459
* 590 313
+ 8453 8264
= 8461 8462
* 597 8
+ 6558 8428
= 8464 8465
all 8466
spec 74 446 3010
spec 8467 51 8468
spec 8463 597 8469
subst 8450 8452 8228 8460 8470
= 8185 8264
= 1222 1
+ 597 51
+ 1 765
= 5535 8475
spec 15 597 3010
spec 8476 51 8477
+ 765 51
= 1 8479
= 8479 1
s 3872
+ 765 0
s 8483
= 8484 193
add0 597
law 8486
refl 8482
law 8488
subst 8485 3872 597 8487 8489
addS 597 0
law 8491
subst 8481 8482 1022 8490 8492
refl 8474
law 8494
subst 8480 8474 1022 8493 8495
subst 8473 8474 8446 8478 8496
refl 8178
law 8498
subst 8472 1022 8446 8497 8499
subst 8445 8447 8228 8471 8500
refl 8206
law 8502
subst 8444 8178 8228 8501 8503
subst 8227 8436 8230 8442 8504
subst 8227 8230 8224 8435 8505
subst 8226 8206 8224 8506 8503
+ 8229 8250
* 8508 446
+ 7264 8253
* 8510 590
= 8511 1
* 8229 446
* 8250 446
+ 8513 8514
* 7264 590
* 8253 590
+ 8516 8517
= 8518 1
+ 8220 8514
+ 8244 8517
= 8521 8246
= 8517 1
* 8249 446
* 5 8524
* 8252 590
* 17 8526
= 8527 70
= 8526 1
* 597 446
* 17 8530
* 765 590
* 112 8532
= 8533 335
spec 8345 446 8346
refl 8531
law 8536
subst 8534 8530 8221 8535 8537
* 8252 1
* 112 8344
= 8539 8540
spec 8270 597 8271
spec 8541 446 8542
subst 8529 8531 8222 8538 8543
refl 8525
law 8545
subst 8528 8524 8222 8544 8546
* 8253 1
* 17 8539
= 8548 8549
spec 8312 8249 8313
spec 8550 446 8551
subst 8523 8525 8223 8547 8552
refl 8520
law 8554
subst 8522 8514 8223 8553 8555
+ 1 8517
= 8518 8557
* 7264 1
* 17 335
= 8559 8560
spec 8312 17 8313
spec 8561 446 8562
refl 8515
law 8564
subst 8558 8513 8220 8563 8565
subst 8519 8520 8224 8556 8566
* 8510 1
+ 8559 8548
= 8568 8569
+ 7281 5
* 8571 1
* 7281 1
+ 8573 59
= 8572 8574
all 8575
spec 80 8229 3010
spec 8576 8250 8577
spec 8570 446 8578
subst 8512 8515 8224 8567 8579
= 8217 8279
= 8216 1
+ 17 8249
* 8583 5
+ 112 8252
* 8585 17
= 8586 1
* 8249 5
+ 69 8588
* 8252 17
+ 430 8590
= 8591 1
+ 8229 8588
+ 7264 8590
+ 7264 1
= 8594 8595
= 8590 1
* 17 8351
* 112 8353
= 8599 1
* 8229 597
spec 8561 597 8562
* 69 597
* 430 765
= 8604 8277
refl 8603
law 8606
subst 8605 69 8229 8439 8607
= 1 8604
* 430 1
* 112 70
= 8610 8611
spec 8270 5 8271
spec 8612 597 8613
subst 8609 8603 8598 8614 8607
subst 8600 8603 8601 8608 8615
subst 8600 8601 8250 8602 8616
* 17 6558
* 112 8360
= 8619 335
refl 8618
law 8621
subst 8620 6558 8351 8363 8622
spec 8541 5 8542
subst 8597 8618 8598 8623 8624
subst 8597 8598 8250 8617 8625
refl 8593
law 8627
subst 8596 8588 8250 8626 8628
+ 1 8590
= 8591 8630
refl 8589
law 8632
subst 8631 69 8229 8439 8633
subst 8592 8593 8508 8629 8634
* 8585 1
+ 335 8539
= 8636 8637
* 4180 1
+ 5545 59
= 8639 8640
all 8641
spec 80 17 3010
spec 8642 8249 8643
spec 8638 5 8644
subst 8587 8589 8508 8635 8645
= 8216 6434
= 8210 1
* 8446 17
* 8448 112
= 8650 1
+ 7348 8340
+ 6113 6575
= 8653 1
+ 17 8340
+ 112 6575
= 8656 113
refl 8655
law 8658
subst 8657 8340 8249 8347 8659
+ 1 6575
= 8653 8661
refl 8652
law 8663
subst 8662 7348 17 7379 8664
subst 8654 8655 8583 8660 8665
* 8448 1
+ 55 8344
= 8667 8668
spec 6137 597 6138
spec 8669 17 8670
subst 8651 8652 8583 8666 8671
= 8210 6901
refl 8213
law 8674
subst 8673 1022 8446 8497 8675
subst 8648 8649 8583 8672 8676
refl 8214
law 8678
subst 8647 8213 8583 8677 8679
subst 8582 8584 8508 8646 8680
refl 8215
law 8682
subst 8581 8214 8508 8681 8683
subst 8218 8509 8224 8580 8684
subst 8218 8224 8206 8507 8685
= 1 8217
* 1321 446
s 8688
+ 8689 1
= 8690 1744
imp 8691 89
all 8692
imp 8693 89
+ 1749 8688
= 17 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8694 8700
imp 8701 89
imp 8702 89
imp 1741 8703
imp 8704 89
imp 8705 89
imp 258 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
* 1648 590
s 8715
+ 8716 1
= 8717 1811
imp 8718 89
all 8719
imp 8720 89
+ 1816 8715
= 17 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
imp 8729 89
imp 1808 8730
imp 8731 89
imp 8732 89
imp 258 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
+ 1022 127
= 8742 1222
+ 1921 1
= 8744 1222
imp 8745 89
all 8746
imp 8747 89
imp 8748 4533
= 2760 1187
imp 8750 89
all 8751
imp 8752 89
= 5619 1085
= 169 3641
imp 8755 89
all 8756
imp 8757 89
imp 8758 297
all 8759
all 8760
s 2923
* 8762 5
s 8763
= 1046 8764
imp 8765 89
all 8766
imp 8767 89
* 1 8764
+ 8769 446
= 17 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8768 8775
imp 8776 89
imp 8777 89
imp 8761 8778
imp 8779 89
imp 8780 89
imp 258 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
* 59 798
= 8790 17
imp 8791 89
imp 1146 8792
imp 8793 89
imp 8794 89
imp 5655 8795
imp 8796 89
imp 8797 89
imp 8789 8798
imp 8799 89
imp 8800 89
imp 8754 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8753 8815
imp 8816 89
imp 8749 8817
imp 8818 89
+ 1742 1
= 8820 1187
imp 8821 89
all 8822
imp 8823 89
imp 8824 4653
= 2904 1321
imp 8826 89
all 8827
imp 8828 89
+ 1085 112
= 8830 1048
s 3507
= 169 8832
imp 8833 89
all 8834
imp 8835 89
imp 8836 297
all 8837
all 8838
s 3515
* 8840 5
s 8841
= 1046 8842
imp 8843 89
all 8844
imp 8845 89
* 1 8842
+ 8847 446
= 17 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8846 8853
imp 8854 89
imp 8855 89
imp 8839 8856
imp 8857 89
imp 8858 89
imp 258 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
= 637 8764
imp 8868 89
all 8869
imp 8870 89
+ 8769 127
= 17 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8871 8877
imp 8878 89
imp 8879 89
imp 8761 8880
imp 8881 89
imp 8882 89
imp 258 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
* 59 1036
= 8892 17
imp 8893 89
imp 1146 8894
imp 8895 89
imp 8896 89
imp 8891 8897
imp 8898 89
imp 8899 89
imp 8867 8900
imp 8901 89
imp 8902 89
imp 8831 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8829 8917
imp 8918 89
imp 8825 8919
imp 8920 89
+ 1222 446
= 8922 1187
* 1085 597
s 8924
+ 8925 1
= 8926 5376
imp 8927 89
all 8928
imp 8929 89
+ 5381 8924
= 17 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8930 8936
imp 8937 89
imp 8938 89
imp 5373 8939
imp 8940 89
imp 8941 89
imp 258 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
* 8210 1
* 8951 590
= 8952 8211
imp 8083 8953
imp 8741 8954
imp 8950 8955
imp 8923 8956
imp 8921 8957
+ 1809 1
= 8959 1321
imp 8960 89
all 8961
imp 8962 89
= 597 0
imp 8963 8964
= 3494 1648
imp 8966 89
all 8967
imp 8968 89
+ 1048 112
= 8970 2780
s 3633
= 169 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 297
all 8977
all 8978
s 3641
* 8980 5
s 8981
= 1046 8982
imp 8983 89
all 8984
imp 8985 89
* 1 8982
+ 8987 446
= 17 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
imp 8995 89
imp 8979 8996
imp 8997 89
imp 8998 89
imp 258 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
= 637 8842
imp 9008 89
all 9009
imp 9010 89
+ 8847 127
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
imp 9019 89
imp 8839 9020
imp 9021 89
imp 9022 89
imp 258 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
* 59 1179
= 9032 17
imp 9033 89
imp 1146 9034
imp 9035 89
imp 9036 89
imp 9031 9037
imp 9038 89
imp 9039 89
imp 9007 9040
imp 9041 89
imp 9042 89
imp 8971 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 8969 9057
imp 9058 89
imp 8965 9059
imp 9060 89
+ 1187 590
= 9062 1321
* 1048 765
s 9064
+ 9065 1
= 9066 5484
imp 9067 89
all 9068
imp 9069 89
+ 5489 9064
= 17 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 9078 89
imp 5481 9079
imp 9080 89
imp 9081 89
imp 258 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
= 740 1189
imp 9091 89
all 9092
imp 9093 89
+ 1194 112
= 17 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9094 9100
imp 9101 89
imp 9102 89
imp 1186 9103
imp 9104 89
imp 9105 89
imp 258 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
= 2597 8688
imp 9114 9115
imp 5401 9116
imp 9090 9117
imp 9063 9118
imp 9061 9119
all 9120
+ 5374 1
= 9122 1648
imp 9123 89
all 9124
imp 9125 89
= 765 0
imp 9126 9127
= 3622 1085
imp 9129 89
all 9130
imp 9131 89
+ 2780 112
= 9133 2923
v n20
s 9135
= 169 9136
imp 9137 89
all 9138
imp 9139 89
imp 9140 297
all 9141
all 9142
s 8832
* 9144 5
s 9145
= 1046 9146
imp 9147 89
all 9148
imp 9149 89
* 1 9146
+ 9151 446
= 17 9152
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
imp 9150 9157
imp 9158 89
imp 9159 89
imp 9143 9160
imp 9161 89
imp 9162 89
imp 258 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
= 637 8982
imp 9172 89
all 9173
imp 9174 89
+ 8987 127
= 17 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
imp 9183 89
imp 8979 9184
imp 9185 89
imp 9186 89
imp 258 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
* 59 1084
= 9196 17
imp 9197 89
imp 1146 9198
imp 9199 89
imp 9200 89
imp 9195 9201
imp 9202 89
imp 9203 89
imp 9171 9204
imp 9205 89
imp 9206 89
imp 9134 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9132 9221
imp 9222 89
imp 9128 9223
imp 9224 89
+ 1321 597
= 9226 1648
imp 8134 1148
imp 5509 9228
imp 7647 9229
imp 9227 9230
imp 9225 9231
all 9232
all 9233
+ 5482 1
= 9235 1085
imp 9236 89
all 9237
imp 9238 89
= 798 0
imp 9239 9240
+ 1085 1
= 9242 1048
imp 9243 89
all 9244
imp 9245 89
+ 2923 112
= 9247 3515
v n21
s 9249
= 169 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 297
all 9255
all 9256
s 8972
* 9258 5
s 9259
= 1046 9260
imp 9261 89
all 9262
imp 9263 89
* 1 9260
+ 9265 446
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9264 9271
imp 9272 89
imp 9273 89
imp 9257 9274
imp 9275 89
imp 9276 89
imp 258 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
= 637 9146
imp 9286 89
all 9287
imp 9288 89
+ 9151 127
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
imp 9297 89
imp 9143 9298
imp 9299 89
imp 9300 89
imp 258 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
* 59 1047
= 9310 17
imp 9311 89
imp 1146 9312
imp 9313 89
imp 9314 89
imp 9309 9315
imp 9316 89
imp 9317 89
imp 9285 9318
imp 9319 89
imp 9320 89
imp 9248 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9246 9335
imp 9336 89
imp 9241 9337
imp 9338 89
imp 1146 8791
imp 5655 9340
imp 8789 9341
imp 8754 9342
imp 9339 9343
all 9344
all 9345
all 9346
+ 5628 1
= 9348 1048
imp 9349 89
all 9350
imp 9351 89
imp 9352 1028
+ 1048 1
= 9354 2780
imp 9355 89
all 9356
imp 9357 89
+ 3515 112
= 9359 3641
v n22
s 9361
= 169 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 297
all 9367
all 9368
s 9136
* 9370 5
s 9371
= 1046 9372
imp 9373 89
all 9374
imp 9375 89
* 1 9372
+ 9377 446
= 17 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9376 9383
imp 9384 89
imp 9385 89
imp 9369 9386
imp 9387 89
imp 9388 89
imp 258 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
= 637 9260
imp 9398 89
all 9399
imp 9400 89
+ 9265 127
= 17 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
imp 9409 89
imp 9257 9410
imp 9411 89
imp 9412 89
imp 258 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 1152
imp 9422 89
imp 9423 89
imp 9397 9424
imp 9425 89
imp 9426 89
imp 9360 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9358 9441
imp 9442 89
imp 9353 9443
imp 9444 89
imp 8891 1252
imp 8867 9446
imp 8831 9447
imp 9445 9448
all 9449
all 9450
all 9451
all 9452
+ 8762 1
= 9454 590
imp 9455 89
all 9456
imp 9457 89
imp 9458 1028
= 1030 2923
imp 9460 89
all 9461
imp 9462 89
= 1035 8832
v n23
s 9465
= 169 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 297
all 9471
all 9472
s 9250
* 9474 5
s 9475
= 1046 9476
imp 9477 89
all 9478
imp 9479 89
* 1 9476
+ 9481 446
= 17 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9480 9487
imp 9488 89
imp 9489 89
imp 9473 9490
imp 9491 89
imp 9492 89
imp 258 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 1155
imp 9502 89
imp 9503 89
imp 9464 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9463 9518
imp 9519 89
imp 9459 9520
imp 9521 89
= 1177 2780
imp 9007 1253
imp 9523 9524
imp 9522 9525
all 9526
all 9527
all 9528
all 9529
all 9530
spec 1262 1222 3010
spec 9531 1022 9532
spec 9453 446 9533
spec 9347 127 9534
spec 9234 8210 9535
spec 9121 8213 9536
spec 8958 5 9537
mp 8819 9538 3010
= 8922 1
= 4668 193
refl 4298
law 9542
subst 9541 4207 765 3010 9543
+ 127 597
+ 51 9545
= 1 4668
= 4668 1
+ 9545 51
+ 446 765
+ 9550 51
= 9551 1
+ 127 8446
spec 5963 597 5969
+ 127 8474
+ 446 8479
= 9556 2155
refl 9555
law 9558
subst 9557 8474 8446 8478 9559
+ 9550 1
+ 446 5535
= 9561 9562
+ 6062 1
= 9564 5964
all 9565
spec 23 127 3010
spec 9566 597 9567
spec 9563 51 9568
subst 9552 9555 9553 9560 9569
subst 9552 9553 9546 9554 9570
s 9545
= 1 9551
+ 9545 0
s 9574
+ 9550 0
s 9576
= 9577 193
add0 9545
law 9579
refl 9575
law 9581
subst 9578 9574 9545 9580 9582
addS 9545 0
law 9584
subst 9552 9575 9572 9583 9585
refl 9549
law 9587
subst 9573 9549 9572 9586 9588
spec 8476 127 8477
subst 9541 4207 9545 9590 9543
subst 9548 9572 9549 9589 9591
subst 9548 9549 9546 9571 9592
subst 9547 4298 9546 9593 9543
+ 8446 127
+ 8448 446
= 9596 1
+ 51 4207
+ 51 2362
= 9599 313
refl 9598
law 9601
subst 9600 4207 9545 9590 9602
+ 8448 1
+ 51 5535
= 9604 9605
spec 5930 597 5931
spec 9606 127 9607
subst 9597 9598 9546 9603 9608
= 8922 5877
refl 8742
law 9611
subst 9610 1022 8446 8497 9612
subst 9540 9595 9546 9609 9613
subst 9540 9546 4298 9594 9614
subst 9540 4298 1222 9544 9615
mp 8743 9539 9616
= 2352 1650
imp 9618 89
all 9619
imp 9620 89
+ 1655 590
= 17 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
imp 9629 89
imp 1647 9630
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
= 740 1087
imp 9642 89
all 9643
imp 9644 89
+ 1092 112
= 17 9646
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 9645 9651
imp 9652 89
imp 9653 89
imp 1083 9654
imp 9655 89
imp 9656 89
imp 258 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
* 1085 112
s 9666
+ 9667 1
= 9668 5376
imp 9669 89
all 9670
imp 9671 89
+ 5381 9666
= 17 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
imp 9680 89
imp 5373 9681
imp 9682 89
imp 9683 89
imp 258 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9665 9692
spec 888 765 3010
spec 9693 112 9694
mp 9641 9695 3010
mp 8741 9617 9696
= 740 1650
imp 9698 89
all 9699
imp 9700 89
+ 1655 112
= 17 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 9701 9707
imp 9708 89
imp 9709 89
imp 1647 9710
imp 9711 89
imp 9712 89
imp 258 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
* 1648 112
s 9722
+ 9723 1
= 9724 1811
imp 9725 89
all 9726
imp 9727 89
+ 1816 9722
= 17 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9728 9734
imp 9735 89
imp 9736 89
imp 1808 9737
imp 9738 89
imp 9739 89
imp 258 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9721 9748
spec 888 597 3010
spec 9749 17 9750
mp 1348 9751 3010
mp 8714 9697 9752
mp 1495 9753 3010
subst 8687 8215 8210 9754 8683
subst 8212 8215 8206 8686 9755
* 1187 1
= 8208 9757
= 4207 765
imp 5554 4653
imp 5585 8897
imp 9761 89
imp 9762 89
imp 2950 9763
imp 9764 89
imp 9765 89
imp 5561 9766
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
imp 9777 89
all 9778
imp 9779 89
imp 5559 9780
imp 9781 89
imp 9760 9782
imp 9783 89
= 3494 798
imp 9785 89
all 9786
imp 9787 89
imp 9788 8964
= 5681 1036
imp 9790 89
all 9791
imp 9792 89
+ 1084 112
= 9794 1047
= 637 2925
imp 9796 89
all 9797
imp 9798 89
+ 2930 127
= 17 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9799 9805
imp 9806 89
imp 9807 89
imp 2922 9808
imp 9809 89
imp 9810 89
imp 258 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 9037
imp 9820 89
imp 9821 89
imp 3542 9822
imp 9823 89
imp 9824 89
imp 9795 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9793 9839
imp 9840 89
imp 9789 9841
imp 9842 89
= 2362 798
= 1023 1087
imp 9845 89
all 9846
imp 9847 89
+ 1092 597
= 17 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 9848 9854
imp 9855 89
imp 9856 89
imp 1083 9857
imp 9858 89
imp 9859 89
imp 258 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
* 335 597
= 9869 127
imp 8083 9870
imp 9641 9871
imp 9868 9872
imp 9844 9873
imp 9843 9874
= 3622 1036
imp 9876 89
all 9877
imp 9878 89
imp 9879 9127
= 5760 1179
imp 9881 89
all 9882
imp 9883 89
+ 1047 112
= 9885 1076
= 637 3517
imp 9887 89
all 9888
imp 9889 89
+ 3522 127
= 17 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9890 9896
imp 9897 89
imp 9898 89
imp 3514 9899
imp 9900 89
imp 9901 89
imp 258 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 9201
imp 9911 89
imp 9912 89
imp 3668 9913
imp 9914 89
imp 9915 89
imp 9886 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9884 9930
imp 9931 89
imp 9880 9932
imp 9933 89
= 4080 1036
= 2760 1050
imp 9936 89
all 9937
imp 9938 89
+ 1055 765
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 89
imp 1045 9948
imp 9949 89
imp 9950 89
imp 258 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
= 1147 446
imp 9114 9960
imp 1112 9961
imp 9959 9962
imp 9935 9963
imp 9934 9964
all 9965
= 9242 1179
imp 9967 89
all 9968
imp 9969 89
imp 9970 9240
+ 1179 1
= 9972 1084
imp 9973 89
all 9974
imp 9975 89
+ 1076 112
= 9977 1038
= 169 9135
imp 9979 89
all 9980
imp 9981 89
imp 9982 297
all 9983
all 9984
* 8832 5
s 9986
= 1046 9987
imp 9988 89
all 9989
imp 9990 89
* 1 9987
+ 9992 446
= 17 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9991 9998
imp 9999 89
imp 10000 89
imp 9985 10001
imp 10002 89
imp 10003 89
imp 258 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
= 637 3643
imp 10013 89
all 10014
imp 10015 89
+ 3648 127
= 17 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
imp 10024 89
imp 3640 10025
imp 10026 89
imp 10027 89
imp 258 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 9315
imp 10037 89
imp 10038 89
imp 10012 10039
imp 10040 89
imp 10041 89
imp 9978 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 9976 10056
imp 10057 89
imp 9971 10058
imp 10059 89
= 4222 1179
imp 8134 8791
imp 2831 10062
imp 2807 10063
imp 10061 10064
imp 10060 10065
all 10066
all 10067
= 9354 1084
imp 10069 89
all 10070
imp 10071 89
= 1036 0
imp 10072 10073
+ 1084 1
= 10075 1047
imp 10076 89
all 10077
imp 10078 89
+ 1038 112
= 10080 2772
= 169 9249
imp 10082 89
all 10083
imp 10084 89
imp 10085 297
all 10086
all 10087
* 8972 5
s 10089
= 1046 10090
imp 10091 89
all 10092
imp 10093 89
* 1 10090
+ 10095 446
= 17 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10094 10101
imp 10102 89
imp 10103 89
imp 10088 10104
imp 10105 89
imp 10106 89
imp 258 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
= 637 9987
imp 10116 89
all 10117
imp 10118 89
+ 9992 127
= 17 10120
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 10119 10125
imp 10126 89
imp 10127 89
imp 9985 10128
imp 10129 89
imp 10130 89
imp 258 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
* 59 1076
= 10140 17
imp 10141 89
imp 1146 10142
imp 10143 89
imp 10144 89
imp 10139 10145
imp 10146 89
imp 10147 89
imp 10115 10148
imp 10149 89
imp 10150 89
imp 10081 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10079 10165
imp 10166 89
imp 10074 10167
imp 10168 89
imp 1146 8893
imp 5585 10170
imp 2950 10171
imp 5561 10172
imp 10169 10173
all 10174
all 10175
all 10176
+ 2780 1
= 10178 1047
imp 10179 89
all 10180
imp 10181 89
imp 10182 1028
+ 1047 1
= 10184 1076
imp 10185 89
all 10186
imp 10187 89
+ 2772 112
= 10189 2915
= 169 9361
imp 10191 89
all 10192
imp 10193 89
imp 10194 297
all 10195
all 10196
* 9136 5
s 10198
= 1046 10199
imp 10200 89
all 10201
imp 10202 89
* 1 10199
+ 10204 446
= 17 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 10203 10210
imp 10211 89
imp 10212 89
imp 10197 10213
imp 10214 89
imp 10215 89
imp 258 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
= 637 10090
imp 10225 89
all 10226
imp 10227 89
+ 10095 127
= 17 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
imp 10236 89
imp 10088 10237
imp 10238 89
imp 10239 89
imp 258 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 1152
imp 10249 89
imp 10250 89
imp 10224 10251
imp 10252 89
imp 10253 89
imp 10190 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10188 10268
imp 10269 89
imp 10183 10270
imp 10271 89
imp 9819 1252
imp 3542 10273
imp 9795 10274
imp 10272 10275
all 10276
all 10277
all 10278
all 10279
+ 2923 1
= 10281 590
imp 10282 89
all 10283
imp 10284 89
imp 10285 1028
= 1030 1038
imp 10287 89
all 10288
imp 10289 89
= 1035 3507
= 169 9465
imp 10292 89
all 10293
imp 10294 89
imp 10295 297
all 10296
all 10297
* 9250 5
s 10299
= 1046 10300
imp 10301 89
all 10302
imp 10303 89
* 1 10300
+ 10305 446
= 17 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 10304 10311
imp 10312 89
imp 10313 89
imp 10298 10314
imp 10315 89
imp 10316 89
imp 258 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 1155
imp 10326 89
imp 10327 89
imp 10291 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10290 10342
imp 10343 89
imp 10286 10344
imp 10345 89
= 1177 1076
imp 3668 1253
imp 10347 10348
imp 10346 10349
all 10350
all 10351
all 10352
all 10353
all 10354
spec 1262 765 3010
spec 10355 597 10356
spec 10280 590 10357
spec 10177 127 10358
spec 10068 112 10359
spec 9966 17 10360
spec 9875 5 10361
mp 9784 10362 3010
mp 9759 10363 3010
mp 9641 10364 3010
mp 1348 10365 3010
mp 1495 10366 3010
refl 8205
law 10368
subst 9758 8204 112 10367 10369
subst 8209 8210 8206 9756 10370
* 5 8305
* 17 8231
* 5 10373
+ 10372 10374
= 1 8208
* 8448 10372
+ 51 798
* 112 597
* 17 10379
* 10378 10380
= 10381 1
* 51 10372
* 765 10372
+ 10383 10384
* 51 10380
* 798 10380
+ 10386 10387
= 10388 1
+ 10372 10384
+ 10380 10387
+ 10380 1
= 10391 10392
= 10387 1
* 765 8305
* 5 10395
* 798 10379
* 17 10397
= 10398 70
= 10397 1
* 17 8532
* 798 597
* 112 10402
= 10403 335
* 798 1
* 1 798
= 10405 10406
spec 66 765 3010
spec 10407 590 10408
refl 10401
law 10410
subst 10404 8532 8231 10409 10411
* 8353 590
* 112 798
* 10414 1
* 112 10405
= 10415 10416
spec 8270 765 8271
spec 10417 590 10418
* 8360 590
* 798 112
* 10421 597
* 1 597
= 10422 10423
spec 10407 17 10408
refl 10420
law 10426
subst 10424 8360 8353 10425 10427
= 1 10422
* 10421 1
* 798 335
= 10430 10431
* 1036 5
* 10433 1
* 1036 59
= 10434 10435
all 10436
spec 86 765 3010
spec 10437 17 10438
spec 10432 590 10439
subst 10429 10420 10395 10440 10427
subst 10400 10420 10413 10428 10441
subst 10400 10413 10401 10419 10442
subst 10400 10401 10373 10412 10443
refl 10396
law 10445
subst 10399 10395 10373 10444 10446
* 5 765
* 10448 8305
* 17 798
* 10450 1
* 17 10405
= 10451 10452
spec 8312 765 8313
spec 10453 8305 10454
* 6585 8305
* 798 17
* 10457 10379
* 1 10379
= 10458 10459
spec 10407 5 10408
refl 10456
law 10462
subst 10460 6585 10448 10461 10463
= 1 10458
* 10457 1
* 798 70
= 10466 10467
spec 10437 5 10438
spec 10468 8305 10469
subst 10465 10456 10384 10470 10463
subst 10394 10456 10449 10464 10471
subst 10394 10449 10396 10455 10472
subst 10394 10396 10374 10447 10473
refl 10390
law 10475
subst 10393 10384 10374 10474 10476
+ 1 10387
= 10388 10478
spec 56 10372 3010
refl 10385
law 10481
subst 10479 10383 10372 10480 10482
subst 10389 10390 10375 10477 10483
* 10378 1
+ 55 10405
= 10485 10486
spec 6137 765 6138
spec 10487 10372 10488
subst 10382 10385 10375 10484 10489
* 8448 8204
* 10378 8207
= 10492 10485
= 8207 1
* 8229 590
spec 8561 590 8562
= 8207 10423
refl 8204
law 10498
subst 10497 69 8229 8439 10499
subst 10494 10495 10372 10496 10500
refl 10491
law 10502
subst 10493 8204 10372 10501 10503
* 1 8207
= 8208 10505
= 1187 1
+ 1 798
= 5681 10508
spec 15 765 3010
spec 10509 51 10510
+ 798 51
= 1 10512
= 10512 1
+ 798 0
s 10515
= 10516 193
add0 765
law 10518
refl 8484
law 10520
subst 10517 8483 765 10519 10521
addS 765 0
law 10523
subst 10514 8484 1222 10522 10524
refl 8479
law 10526
subst 10513 8479 1222 10525 10527
subst 10507 8479 8448 10511 10528
subst 10506 1222 8448 10529 10369
subst 8209 10491 10377 10504 10530
subst 8209 10377 10375 10490 10531
subst 10376 8205 10375 10532 10369
* 8232 8229
* 597 798
+ 597 10535
* 10536 7264
= 10537 1
* 590 8229
* 8231 8229
+ 10539 10540
* 597 7264
* 10535 7264
+ 10542 10543
= 10544 1
+ 10372 10540
+ 10380 10543
= 10547 10392
= 10543 1
* 5 8353
* 590 10550
* 17 10414
* 597 10552
= 10553 1
* 590 8353
* 5 10555
* 597 10414
* 17 10557
= 10558 70
= 10557 1
* 8305 765
* 10379 1
* 112 8428
= 10562 10563
spec 8270 590 8271
spec 10564 765 10565
* 5820 765
* 597 112
* 10568 798
= 10569 10406
= 8428 10423
spec 66 590 3010
spec 10571 17 10572
refl 10567
law 10574
subst 10570 5820 8305 10573 10575
= 1 10569
* 10568 1
* 597 335
= 10578 10579
* 6585 1
* 765 59
= 10581 10582
all 10583
spec 86 590 3010
spec 10584 17 10585
spec 10580 765 10586
subst 10577 10567 10555 10587 10575
subst 10560 10567 10561 10576 10588
subst 10560 10561 10373 10566 10589
refl 10556
law 10591
subst 10559 10555 10373 10590 10592
* 5 590
* 10594 8353
* 8249 1
* 17 8428
= 10596 10597
spec 8312 590 8313
spec 10598 8353 10599
* 6531 8353
* 8340 10414
* 1 10414
= 10602 10603
spec 10571 5 10572
refl 10601
law 10606
subst 10604 6531 10594 10605 10607
= 1 10602
* 8340 1
* 597 70
= 10610 10611
spec 10584 5 10585
spec 10612 8353 10613
subst 10609 10601 10551 10614 10607
subst 10554 10601 10595 10608 10615
subst 10554 10595 10556 10600 10616
subst 10554 10556 10374 10593 10617
* 765 8229
* 590 10619
* 798 7264
* 597 10621
= 10622 8428
= 10621 1
* 5 8360
* 17 10421
= 10626 70
refl 10625
law 10628
subst 10627 8360 8353 10425 10629
* 10448 17
spec 10453 17 10454
* 6585 17
* 10457 112
= 10634 6901
refl 10633
law 10636
subst 10635 6585 10448 10461 10637
= 1 10634
spec 10468 17 10469
subst 10639 10633 10619 10640 10637
subst 10624 10633 10631 10638 10641
subst 10624 10631 10625 10632 10642
subst 10624 10625 10550 10630 10643
refl 10620
law 10645
subst 10623 10619 10550 10644 10646
* 10535 1
* 597 10405
= 10648 10649
spec 10584 765 10585
spec 10650 8229 10651
subst 10549 10620 10551 10647 10652
subst 10549 10551 10374 10618 10653
refl 10546
law 10655
subst 10548 10540 10374 10654 10656
+ 1 10543
= 10544 10658
= 10542 1
* 5 5820
* 17 10568
= 10662 70
refl 10661
law 10664
subst 10663 5820 8305 10573 10665
* 10594 17
spec 10598 17 10599
* 6531 17
* 8340 112
= 10670 6901
refl 10669
law 10672
subst 10671 6531 10594 10605 10673
= 1 10670
spec 10612 17 10613
subst 10675 10669 10539 10676 10673
subst 10660 10669 10667 10674 10677
subst 10660 10667 10661 10668 10678
subst 10660 10661 10372 10666 10679
refl 10541
law 10681
subst 10659 10539 10372 10680 10682
subst 10545 10546 10375 10657 10683
* 10536 1
+ 8428 10648
= 10685 10686
+ 765 5
* 10688 1
+ 8344 59
= 10689 10690
all 10691
spec 80 590 3010
spec 10692 8231 10693
spec 10687 8229 10694
subst 10538 10541 10375 10684 10695
* 8232 69
* 10536 430
= 10698 10685
refl 10697
law 10700
subst 10699 69 8229 8439 10701
= 8202 8443
= 8183 1
* 8448 590
* 10378 597
= 10706 1
* 51 590
+ 10708 8532
* 51 597
+ 10710 10402
= 10711 1
+ 590 8532
+ 597 10402
= 10714 2755
refl 10713
law 10716
subst 10715 8532 8231 10409 10717
+ 1 10402
= 10711 10719
spec 56 590 3010
refl 10709
law 10722
subst 10720 10708 590 10721 10723
subst 10712 10713 8232 10718 10724
spec 10487 590 10488
subst 10707 10709 8232 10725 10726
= 8183 10423
refl 8177
law 10729
subst 10728 1222 8448 10529 10730
subst 10704 10705 8232 10727 10731
* 8177 69
refl 10733
law 10734
subst 10703 8177 8232 10732 10735
subst 8203 10697 10534 10702 10736
subst 8203 10534 10375 10696 10737
subst 8203 10375 8205 10533 10738
subst 8203 8205 8206 10371 10739
subst 8201 69 193 3010 10740
mp 8182 8198 10741
mp 8179 3010 10742
intro 10743
gen 10744
mp 8097 8176 10745
intro 10746
dne 10747
mp 8094 3010 10748
intro 10749
gen 10750
mp 8091 8092 10751
intro 10752
dne 10753
mp 8089 3010 10754
intro 10755
gen 10756
mp 8085 8086 10757
intro 10758
dne 10759
mp 8087 3010 10760
intro 10761
gen 10762
mp 8085 8086 10763
intro 10764
dne 10765
mp 8059 3010 10766
intro 10767
gen 10768
mp 1310 8058 10769
intro 10770
dne 10771
mp 2090 3010 10772
intro 10773
= 646 2164
imp 3964 191
imp 1633 10776
imp 5852 191
= 25 590
imp 10779 89
all 10780
imp 10781 89
= 1177 798
imp 2388 1275
imp 10784 89
imp 10785 89
imp 10783 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10782 10800
imp 10801 89
imp 10778 10802
imp 10803 89
imp 10804 191
imp 5852 10805
all 10806
spec 1300 112 3010
spec 10807 17 10808
spec 10777 5 10809
mp 1305 10810 3010
mp 1402 10811 3010
subst 2207 5 0 10812 7019
* 636 0
* 1 380
= 10814 10815
imp 1799 191
imp 1836 1772
imp 10818 89
imp 10819 89
imp 1801 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 642 10834
imp 10835 89
imp 10817 10836
imp 10837 89
imp 10838 191
imp 1799 10839
= 7484 17
imp 10841 89
all 10842
imp 10843 89
imp 10844 191
= 25 848
imp 10846 89
all 10847
imp 10848 89
= 1177 1187
imp 7518 1275
imp 10851 89
imp 10852 89
imp 10850 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10849 10867
imp 10868 89
imp 10845 10869
imp 10870 89
imp 10871 191
imp 10844 10872
all 10873
spec 1300 380 3010
spec 10874 168 10875
spec 10840 1 10876
= 1795 6
imp 10878 89
all 10879
imp 10880 89
imp 5789 10881
spec 175 380 3010
spec 10882 17 10883
mp 1305 10884 3010
mp 1977 10877 10885
mp 2087 10886 3010
subst 7026 1 0 10887 7028
= 10814 1
* 0 168
= 1 8026
= 8026 1
* 0 4403
spec 49 4403 3010
= 8026 48
refl 10890
law 10896
subst 10895 168 4403 4450 10897
subst 10892 10893 0 10894 10898
subst 10891 10890 0 10899 10897
* 4405 0
mul0 4405
law 10902
* 1 0
= 10814 10904
* 380 0
refl 10906
law 10907
subst 10905 380 4405 7317 10908
subst 10889 10901 0 10903 10909
subst 10889 0 10890 10900 10910
subst 10816 0 1 10888 10911
subst 10775 0 5 10813 10912
mp 2090 3010 10913
intro 10914
mp 8049 10774 10915
intro 10916
dne 10917
intro 10918
intro 10919
gen 10920
gen 10921
gen 10922
gen 10923
mp 2096 8048 10924
intro 10925
+ 7240 1
= 10927 148
imp 10928 89
all 10929
imp 10930 89
= 2054 7240
imp 10932 89
all 10933
imp 10934 89
* 446 112
s 10936
+ 10937 1
= 10938 7448
imp 10939 89
all 10940
imp 10941 89
+ 7448 1
= 10943 5
imp 10944 89
all 10945
imp 10946 89
= 10938 5
imp 10948 89
all 10949
imp 10950 89
imp 10947 10951
imp 10942 10952
* 590 127
s 10954
+ 10955 1
= 10956 17
imp 10957 89
all 10958
imp 10959 89
= 10956 5
imp 10961 89
all 10962
imp 10963 89
imp 108 10964
imp 10960 10965
all 10966
s 148
spec 125 10968 3010
spec 10967 2088 10969
spec 10953 70 10970
+ 146 51
+ 10972 1
= 10973 7240
imp 10974 89
all 10975
imp 10976 89
= 2054 10972
imp 10978 89
all 10979
imp 10980 89
+ 10936 51
= 10938 10982
imp 10983 89
all 10984
imp 10985 89
+ 10982 1
= 10987 5
imp 10988 89
all 10989
imp 10990 89
imp 10991 10951
imp 10986 10992
+ 148 51
spec 10967 10994 10969
spec 10993 2088 10995
= 10968 10994
= 2053 1
imp 10998 10951
spec 110 10968 3010
spec 10999 10994 11000
+ 51 7270
= 1 10972
= 10972 1
+ 7270 51
= 7862 7888
spec 15 7270 3010
spec 11006 51 11007
+ 1 51
= 10972 11009
spec 7361 5 7362
refl 10994
law 11012
subst 11010 148 7270 11011 11013
subst 11004 11005 11002 11008 11014
subst 11003 10994 11002 11015 11013
s 7270
+ 7859 51
= 1 11018
= 11018 1
+ 7270 0
s 11021
+ 7859 0
s 11023
= 11024 193
add0 7270
law 11026
refl 11022
law 11028
subst 11025 11021 7270 11027 11029
addS 7270 0
law 11031
subst 11020 11022 11017 11030 11032
refl 11005
law 11034
subst 11019 11005 11017 11033 11035
= 2053 193
refl 10968
law 11038
subst 11037 148 7270 11011 11039
subst 10998 11017 11005 11036 11040
subst 10998 11005 11002 11008 11041
subst 10998 11002 10994 11016 11042
mp 10997 11001 11043
mp 10981 10996 11044
+ 146 17
+ 11046 1
= 11047 7240
imp 11048 89
all 11049
imp 11050 89
= 10973 11046
imp 11052 89
all 11053
imp 11054 89
+ 10936 112
= 10987 11056
imp 11057 89
all 11058
imp 11059 89
+ 11056 1
= 11061 5
imp 11062 89
all 11063
imp 11064 89
imp 11065 10991
imp 11060 11066
+ 10954 51
+ 11068 1
= 11069 17
imp 11070 89
all 11071
imp 11072 89
= 11069 5
imp 11074 89
all 11075
imp 11076 89
imp 108 11077
imp 11073 11078
all 11079
+ 148 5
spec 125 10994 3010
spec 11080 11081 11082
spec 11067 2088 11083
= 147 146
imp 11085 89
all 11086
imp 11087 89
+ 10936 1
= 11089 10936
imp 11090 89
all 11091
imp 11092 89
+ 10936 5
= 10987 11094
imp 11095 89
all 11096
imp 11097 89
imp 326 11098
imp 11093 11099
+ 10954 1
= 11101 10954
imp 11102 89
all 11103
imp 11104 89
+ 10954 17
+ 11106 1
+ 10954 5
= 11107 11108
imp 11109 89
all 11110
imp 11111 89
imp 108 11112
imp 11105 11113
all 11114
+ 8530 1
= 11116 112
imp 11117 89
all 11118
imp 11119 89
+ 8530 17
+ 11121 1
= 11122 135
imp 11123 89
all 11124
imp 11125 89
imp 108 11126
imp 11120 11127
all 11128
all 11129
spec 144 148 3010
spec 11130 148 11131
spec 11115 51 11132
spec 11100 5 11133
spec 92 148 3010
mp 11088 11134 11135
mp 322 11136 3010
mp 11055 11084 11137
= 11081 2088
= 11046 1
imp 11140 11065
spec 110 11081 3010
spec 11141 2088 11142
= 1 7240
= 7240 1
* 4405 5
* 5921 17
= 11147 1
+ 244 148
+ 7348 146
= 11150 1
+ 5 148
+ 17 146
= 11153 25
refl 11152
law 11155
subst 11154 148 7270 11011 11156
+ 1 146
= 11150 11158
spec 56 5 3010
refl 11149
law 11161
subst 11159 244 5 11160 11162
subst 11151 11152 7857 11157 11163
* 5921 1
+ 55 5545
= 11165 11166
spec 6137 112 6138
spec 11167 5 11168
subst 11148 11149 7857 11164 11169
= 7240 6434
refl 2088
law 11172
subst 11171 380 4405 7317 11173
subst 11145 11146 7857 11170 11174
subst 11144 2088 7857 11175 11173
+ 7270 5
spec 11006 5 11007
= 11046 42
refl 11081
law 11180
subst 11179 148 7270 11011 11181
subst 11140 11177 7857 11178 11182
subst 11140 7857 2088 11176 11183
mp 11139 11143 11184
mp 11051 11138 11185
mp 10977 11045 11186
mp 10935 10971 11187
= 10943 2240
imp 11189 89
all 11190
imp 11191 89
imp 121 11192
imp 1633 11193
* 848 17
+ 11195 1
= 11196 5240
imp 11197 89
all 11198
imp 11199 89
imp 108 11200
imp 2564 11201
all 11202
= 1023 112
imp 11204 89
all 11205
imp 11206 89
+ 8213 1
= 11208 148
imp 11209 89
all 11210
imp 11211 89
imp 108 11212
imp 11207 11213
all 11214
all 11215
spec 157 380 3010
spec 11216 17 11217
spec 11203 5 11218
spec 11194 1 11219
mp 1305 11220 3010
mp 108 11221 3010
mp 10931 11188 11222
intro 11223
intro 11224
intro 11225
gen 11226
gen 11227
gen 11228
gen 11229
mp 2065 10926 11230
intro 11231
imp 369 361
spec 206 5 3010
spec 11233 1 11234
mp 200 11235 3010
imp 1311 454
imp 132 191
imp 11238 89
imp 11237 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
spec 11242 1 3010
intro 3010
mp 2043 3010 11246
mp 117 3010 3010
intro 11248
dne 11249
intro 11250
mp 2044 11247 11251
intro 11252
mp 2047 11245 11253
intro 11254
mp 11244 3010 11255
intro 11256
gen 11257
mp 203 11236 11258
intro 11259
dne 11260
mp 2050 3010 11261
intro 11262
+ 1 0
= 11264 5
imp 204 11265
imp 108 1434
imp 11267 89
imp 11266 11268
imp 11269 89
spec 2048 0 3010
+ 5 0
= 11272 1
spec 214 1 3010
spec 213 5 11274
mp 204 11275 3010
mp 108 11276 3010
add0 1
law 11278
subst 11273 1 5 11277 11279
intro 11280
mp 11266 3010 11281
intro 6405
mp 11267 11282 11283
intro 11284
mp 11270 11271 11285
intro 11286
mp 2050 3010 11287
intro 11288
mp 200 11263 11289
intro 11290
dne 11291
gen 11292
gen 11293
mp 2052 11232 11294
intro 11295
s 380
+ 11297 1
= 11298 17
imp 11299 89
all 11300
imp 11301 89
imp 11302 191
= 25 380
imp 11304 89
all 11305
imp 11306 89
= 1177 848
= 1046 1923
imp 11309 89
all 11310
imp 11311 89
+ 1928 446
= 17 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
imp 11320 89
imp 1920 11321
imp 11322 89
imp 11323 89
imp 258 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 1275
imp 11333 89
imp 11334 89
imp 11308 11335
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
imp 11346 89
all 11347
imp 11348 89
imp 11307 11349
imp 11350 89
imp 11303 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
all 11356
imp 2041 11357
all 11358
imp 322 191
= 25 0
imp 11361 89
all 11362
imp 11363 89
= 1177 0
= 1046 245
imp 11366 89
all 11367
imp 11368 89
+ 250 446
= 17 11370
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 11369 11375
imp 11376 89
imp 11377 89
imp 300 11378
imp 11379 89
imp 11380 89
imp 258 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 1275
imp 11390 89
imp 11391 89
imp 11365 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11364 11406
imp 11407 89
imp 11360 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
all 11413
ind 2041
imp 326 1434
imp 216 89
all 11417
imp 11418 89
= 1436 0
imp 11389 1504
imp 11421 89
imp 11422 89
imp 11420 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11419 11437
imp 11438 89
imp 11416 11439
imp 11440 89
spec 11411 0 3010
imp 326 11441
spec 1527 0 3010
spec 11443 1 11444
mp 326 11445 6969
mp 11441 11442 11446
intro 11447
mp 11413 3010 11448
intro 11449
imp 326 1545
imp 11389 1880
imp 11452 89
imp 11453 89
imp 11420 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11419 11468
imp 11469 89
imp 11451 11470
imp 11471 89
spec 11411 51 3010
spec 1626 0 3010
subst 11472 0 1 7029 11474
mp 11472 11473 11475
intro 11476
mp 11413 3010 11477
intro 11478
mp 192 11450 11479
intro 11480
dne 11481
gen 11482
mp 11414 11415 11483
spec 198 1 3010
mp 192 11485 3010
= 1973 112
imp 11487 89
all 11488
imp 11489 89
imp 11490 191
= 113 636
imp 11492 89
all 11493
imp 11494 89
= 1312 1022
imp 2007 1406
imp 11497 89
imp 11498 89
imp 11496 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11495 11513
imp 11514 89
imp 11491 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
= 637 17
imp 11521 89
all 11522
imp 11523 89
imp 11524 191
= 25 127
imp 11526 89
all 11527
imp 11528 89
= 1177 597
imp 1348 1275
imp 11531 89
imp 11532 89
imp 11530 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11529 11547
imp 11548 89
imp 11525 11549
imp 11550 89
imp 11551 89
all 11552
imp 2530 89
all 11554
imp 11555 89
spec 11556 1 3010
= 1795 127
imp 11558 89
all 11559
imp 11560 89
imp 11561 191
= 128 638
imp 11563 89
all 11564
imp 11565 89
= 1639 1222
imp 1836 2717
imp 11568 89
imp 11569 89
imp 11567 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11566 11584
imp 11585 89
imp 11562 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
= 1046 380
imp 11592 89
all 11593
imp 11594 89
imp 11595 191
= 1912 765
imp 1675 1951
imp 11598 89
imp 11599 89
imp 11597 11600
imp 11601 89
imp 11602 89
all 11603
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
imp 2229 11614
imp 11615 89
imp 11596 11616
imp 11617 89
imp 11618 89
all 11619
imp 10804 89
all 11621
imp 11622 89
spec 11623 6 3010
= 7484 446
imp 11625 89
all 11626
imp 11627 89
imp 11628 191
= 2155 848
imp 11630 89
all 11631
imp 11632 89
= 2571 1187
imp 7518 3968
imp 11635 89
imp 11636 89
imp 11634 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11633 11651
imp 11652 89
imp 11629 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11561 216
imp 1699 1843
imp 11660 89
imp 11661 89
imp 1836 11662
imp 11663 89
imp 11664 89
imp 11567 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11566 11679
imp 11680 89
imp 11659 11681
imp 11682 89
spec 11656 8 3010
= 7484 5
imp 11685 89
all 11686
imp 11687 89
imp 11688 7450
= 8 848
imp 11690 89
all 11691
imp 11692 89
= 1436 1187
imp 1495 7458
imp 11695 89
imp 11696 89
imp 7518 11697
imp 11698 89
imp 11699 89
imp 11694 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11693 11714
imp 11715 89
imp 11689 11716
imp 11717 89
refl 112
law 11719
subst 6234 112 168 3010 11720
imp 2463 1306
imp 1675 1381
imp 11723 89
imp 11724 89
imp 2469 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 2468 11739
imp 11740 89
imp 11722 11741
imp 11742 89
= 2352 127
imp 11744 89
all 11745
imp 11746 89
imp 11747 2097
= 128 590
imp 11749 89
all 11750
imp 11751 89
= 1639 798
imp 2388 2107
imp 11754 89
imp 11755 89
imp 11753 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11752 11770
imp 11771 89
imp 11748 11772
imp 11773 89
= 2352 636
imp 11775 89
all 11776
imp 11777 89
imp 11778 191
= 637 590
imp 11780 89
all 11781
imp 11782 89
= 1733 798
imp 2388 1772
imp 11785 89
imp 11786 89
imp 11784 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11783 11801
imp 11802 89
imp 11779 11803
imp 11804 89
= 7484 636
imp 11806 89
all 11807
imp 11808 89
imp 11809 11361
= 637 848
imp 11811 89
all 11812
imp 11813 89
= 1733 1187
+ 590 127
* 59 11816
= 11817 17
imp 11818 89
imp 1146 11819
imp 11820 89
imp 11821 89
imp 1769 11822
imp 11823 89
imp 11824 89
imp 7518 11825
imp 11826 89
imp 11827 89
imp 11815 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11814 11842
imp 11843 89
imp 11810 11844
imp 11845 89
imp 11805 11846
imp 11774 11847
= 1023 446
imp 11849 89
all 11850
imp 11851 89
imp 11852 1306
= 2155 597
imp 11854 89
all 11855
imp 11856 89
= 2571 1036
imp 2596 1378
imp 11859 89
imp 11860 89
imp 1075 11861
imp 11862 89
imp 11863 89
imp 11858 11864
imp 11865 89
imp 11866 89
all 11867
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
imp 11857 11878
imp 11879 89
imp 11853 11880
imp 11881 89
= 1023 638
imp 11883 89
all 11884
imp 11885 89
imp 11886 191
= 1046 597
imp 11888 89
all 11889
imp 11890 89
= 5281 1036
imp 1075 7521
imp 11893 89
imp 11894 89
imp 11892 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11891 11909
imp 11910 89
imp 11887 11911
imp 11912 89
= 7548 638
imp 11914 89
all 11915
imp 11916 89
imp 11917 216
= 1046 1022
imp 11919 89
all 11920
imp 11921 89
= 5281 1321
imp 5306 1843
imp 11924 89
imp 11925 89
imp 7582 11926
imp 11927 89
imp 11928 89
imp 11923 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11922 11943
imp 11944 89
imp 11918 11945
imp 11946 89
imp 11913 11947
imp 11882 11948
all 11949
spec 7837 17 7838
spec 11950 5 11951
spec 11848 1 11952
mp 11743 11953 3010
mp 11618 11954 3010
subst 11718 168 112 11721 11955
mp 11683 11684 11956
intro 11957
mp 11658 3010 11958
intro 11959
gen 11960
mp 11620 11624 11961
intro 11962
dne 11963
mp 11591 3010 11964
intro 11965
gen 11966
mp 11553 11557 11967
intro 11968
dne 11969
mp 11520 3010 11970
intro 11971
gen 11972
mp 196 11486 11973
intro 11974
dne 11975
mp 11356 3010 11976
intro 11977
+ 281 1
= 11979 5
imp 11980 89
all 11981
imp 11982 89
imp 11983 1545
= 8 168
imp 11985 89
all 11986
imp 11987 89
= 1436 638
= 169 1321
imp 11990 89
all 11991
imp 11992 89
imp 11993 297
all 11994
all 11995
* 7612 5
s 11997
= 1046 11998
imp 11999 89
all 12000
imp 12001 89
* 1 11998
+ 12003 446
= 17 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12002 12009
imp 12010 89
imp 12011 89
imp 11996 12012
imp 12013 89
imp 12014 89
imp 258 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 1880
imp 12024 89
imp 12025 89
imp 11989 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 11988 12040
imp 12041 89
imp 11984 12042
imp 12043 89
spec 11354 51 3010
= 11298 5
imp 12046 89
all 12047
imp 12048 89
imp 12049 1545
= 8 380
imp 12051 89
all 12052
imp 12053 89
= 1436 848
imp 11332 1880
imp 12056 89
imp 12057 89
imp 12055 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12054 12072
imp 12073 89
imp 12050 12074
imp 12075 89
spec 1626 6 3010
subst 12076 0 1 7029 12077
mp 12044 12045 12078
intro 12079
mp 11356 3010 12080
intro 12081
mp 192 11978 12082
intro 12083
dne 12084
gen 12085
intro 12086
gen 12087
mp 11359 11484 12088
mp 2042 11296 12089
intro 12090
= 112 17
imp 12092 89
= 17 112
imp 12094 89
imp 6538 6714
imp 710 12096
spec 210 17 3010
spec 12097 112 12098
mp 1311 12099 8058
subst 2188 17 112 3010 7068
mp 12092 3010 12101
intro 12102
mp 12095 12100 12103
+ 636 5
= 12105 446
imp 12106 7734
+ 638 17
= 12108 590
imp 12109 7783
all 12110
+ 848 17
= 12112 597
imp 5467 191
imp 5509 1272
imp 12115 89
imp 12116 89
imp 2807 12117
imp 12118 89
imp 12119 89
imp 5474 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 5472 12134
imp 12135 89
imp 12114 12136
imp 12137 89
= 7613 1022
imp 12139 89
all 12140
imp 12141 89
imp 12142 216
= 1023 1222
imp 12144 89
all 12145
imp 12146 89
= 5473 1648
imp 5509 1843
imp 12149 89
imp 12150 89
imp 7647 12151
imp 12152 89
imp 12153 89
imp 12148 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12147 12168
imp 12169 89
imp 12143 12170
imp 12171 89
imp 12138 12172
imp 2855 12173
imp 12113 12174
all 12175
all 12176
= 1628 765
= 2904 636
imp 12179 89
all 12180
imp 12181 89
imp 12182 191
= 637 798
imp 12184 89
all 12185
imp 12186 89
= 1733 1084
imp 2950 1772
imp 12189 89
imp 12190 89
imp 12188 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12187 12205
imp 12206 89
imp 12183 12207
imp 12208 89
= 8744 636
imp 12210 89
all 12211
imp 12212 89
imp 12213 216
= 637 1187
imp 12215 89
all 12216
imp 12217 89
= 1733 1085
imp 8789 1846
imp 12220 89
imp 12221 89
imp 12219 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12218 12236
imp 12237 89
imp 12214 12238
imp 12239 89
imp 12209 12240
imp 2971 12241
imp 12178 12242
all 12243
all 12244
all 12245
spec 1874 127 3010
spec 12246 112 12247
spec 12177 1 12248
spec 12111 17 12249
spec 12107 5 12250
mp 1908 12251 3010
mp 2128 12252 3010
mp 2153 12253 3010
mp 7482 3010 12254
intro 12255
gen 12256
mp 1910 12104 12257
intro 12258
dne 12259
mp 2031 3010 12260
intro 12261
= 1 18
= 13 51
= 740 112
imp 12265 89
all 12266
imp 12267 89
imp 12268 1545
= 1312 590
imp 1372 1602
imp 12271 89
imp 12272 89
imp 1214 12273
imp 12274 89
imp 12275 89
imp 12270 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 5793 12290
imp 12291 89
imp 12269 12292
imp 12293 89
imp 12268 1306
imp 1214 1381
imp 12296 89
imp 12297 89
imp 12270 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 5793 12312
imp 12313 89
imp 12295 12314
imp 12315 89
= 637 127
imp 12317 89
all 12318
imp 12319 89
imp 12320 2097
= 1639 597
imp 1348 2107
imp 12323 89
imp 12324 89
imp 12322 12325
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
imp 12336 89
all 12337
imp 12338 89
imp 5797 12339
imp 12340 89
imp 12321 12341
imp 12342 89
imp 12320 191
imp 1348 2717
imp 12345 89
imp 12346 89
imp 12322 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 5797 12361
imp 12362 89
imp 12344 12363
imp 12364 89
imp 12365 2247
imp 12343 12366
= 1046 446
imp 12368 89
all 12369
imp 12370 89
imp 12371 1306
= 2571 765
imp 1675 11861
imp 12374 89
imp 12375 89
imp 12373 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 5807 12390
imp 12391 89
imp 12372 12392
imp 12393 89
imp 12371 191
imp 1675 3968
imp 12396 89
imp 12397 89
imp 12373 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 5807 12412
imp 12413 89
imp 12395 12414
imp 12415 89
imp 12416 104
imp 12394 12417
all 12418
imp 2630 1306
imp 2388 1381
imp 12421 89
imp 12422 89
imp 2636 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 2635 12437
imp 12438 89
imp 12420 12439
imp 12440 89
imp 2657 104
imp 12441 12442
all 12443
all 12444
spec 1432 17 3010
spec 12445 17 12446
spec 12419 5 12447
spec 12367 51 12448
imp 2263 2097
= 1639 127
imp 1572 2107
imp 12452 89
imp 12453 89
imp 12451 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 710 12468
imp 12469 89
imp 12450 12470
imp 12471 89
subst 12472 112 17 3010 3010
mp 12316 12449 12473
spec 1901 17 3010
mp 12294 12474 12475
subst 2207 5 51 12476 7019
= 313 51
imp 1793 191
imp 1727 12479
spec 10807 168 10808
spec 12480 1 12481
subst 6234 112 17 3010 11720
spec 92 168 3010
subst 7137 17 112 12483 12484
mp 1906 12482 12485
mp 1972 12486 3010
subst 7026 1 0 12487 7028
subst 12478 0 1 12488 6150
subst 12264 51 5 12477 12489
refl 8
law 12491
subst 12263 8 51 12490 12492
imp 7137 1545
= 1733 127
imp 1769 1602
imp 12496 89
imp 12497 89
imp 1572 12498
imp 12499 89
imp 12500 89
imp 12495 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 6714 12515
imp 12516 89
imp 12494 12517
imp 12518 89
= 380 193
refl 168
law 12521
subst 12520 17 112 12483 12522
spec 1901 168 3010
subst 12519 168 380 12523 12524
subst 10838 51 8 12493 12525
mp 2031 3010 12526
intro 12527
mp 12093 12262 12528
intro 12529
dne 12530
mp 2031 3010 12531
intro 12532
= 13 0
= 2 0
= 113 380
imp 12536 89
all 12537
imp 12538 89
imp 710 5789
imp 1633 12540
imp 108 4029
imp 5852 12542
all 12543
spec 125 380 3010
spec 12544 17 12545
spec 12541 168 12546
mp 1305 12547 3010
spec 102 17 3010
mp 12539 12548 12549
mp 1906 12482 12550
mp 1972 12551 3010
subst 7026 1 0 12552 7028
add0 0
law 12554
subst 12535 0 1 12553 12555
subst 12534 0 5 10813 12556
subst 12263 8 0 12557 12492
= 1795 5
imp 12559 89
all 12560
imp 12561 89
imp 12562 1434
= 8 638
imp 12564 89
all 12565
imp 12566 89
= 1436 1222
imp 1836 1504
imp 12569 89
imp 12570 89
imp 12568 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12567 12585
imp 12586 89
imp 12563 12587
imp 12588 89
imp 12562 12589
spec 1527 380 3010
spec 12590 168 12591
mp 1977 12592 10885
subst 10838 0 8 12558 12593
mp 2031 3010 12594
intro 12595
mp 8049 12533 12596
intro 12597
dne 12598
intro 12599
intro 12600
gen 12601
gen 12602
gen 12603
gen 12604
mp 2037 12091 12605
intro 12606
spec 892 1 3010
= 169 17
imp 12609 89
all 12610
imp 12611 89
imp 12612 1545
= 25 17
imp 12614 89
all 12615
imp 12616 89
= 1177 446
imp 1249 1602
imp 12619 89
imp 12620 89
imp 1461 12621
imp 12622 89
imp 12623 89
imp 12618 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12617 12638
imp 12639 89
imp 12613 12640
imp 12641 89
* 52 51
= 12643 1
= 11272 5
= 4435 17
= 1597 5
imp 12647 12294
imp 917 12648
imp 1016 12649
imp 1016 12650
imp 12646 12651
= 4060 112
= 1046 1121
imp 12654 89
all 12655
imp 12656 89
+ 1126 446
= 17 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12657 12663
imp 12664 89
imp 12665 89
imp 1119 12666
imp 12667 89
imp 12668 89
imp 258 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
= 637 1121
imp 12678 89
all 12679
imp 12680 89
+ 1126 127
= 17 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12681 12687
imp 12688 89
imp 12689 89
imp 1119 12690
imp 12691 89
imp 12692 89
imp 258 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12320 1545
imp 1699 1602
imp 12703 89
imp 12704 89
imp 1348 12705
imp 12706 89
imp 12707 89
imp 12322 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 5797 12722
imp 12723 89
imp 12702 12724
imp 12725 89
imp 1598 12726
imp 917 12727
imp 12701 12728
imp 12677 12729
imp 12653 12730
all 12731
= 3857 127
imp 12371 1545
imp 2596 1602
imp 12735 89
imp 12736 89
imp 1675 12737
imp 12738 89
imp 12739 89
imp 12373 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 5807 12754
imp 12755 89
imp 12734 12756
imp 12757 89
imp 1598 12758
imp 917 12759
imp 1495 12760
imp 1572 12761
imp 12733 12762
all 12763
all 12764
= 2352 590
imp 12766 89
all 12767
imp 12768 89
imp 12769 1545
= 1030 590
imp 12771 89
all 12772
imp 12773 89
= 1035 798
imp 1112 1602
imp 12776 89
imp 12777 89
imp 2388 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12774 12795
imp 12796 89
imp 12770 12797
imp 12798 89
imp 1598 12799
imp 1146 12800
imp 1249 12801
imp 1461 12802
imp 12618 12803
all 12804
all 12805
all 12806
= 1023 597
imp 12808 89
all 12809
imp 12810 89
imp 12811 1028
= 2755 597
imp 12813 89
all 12814
imp 12815 89
= 2770 1036
imp 1075 5442
imp 12818 89
imp 12819 89
imp 12817 12820
imp 12821 89
imp 12822 89
all 12823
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
imp 12816 12834
imp 12835 89
imp 12812 12836
imp 12837 89
imp 1251 12838
imp 1146 12839
imp 1372 12840
imp 1214 12841
imp 12270 12842
all 12843
all 12844
all 12845
all 12846
= 2760 590
imp 12848 89
all 12849
imp 12850 89
imp 12851 1028
= 1030 765
imp 12853 89
all 12854
imp 12855 89
= 1035 1179
imp 2807 1155
imp 12858 89
imp 12859 89
imp 12857 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12856 12874
imp 12875 89
imp 12852 12876
imp 12877 89
imp 1251 12878
imp 1146 12879
imp 1249 12880
imp 1348 12881
imp 11530 12882
all 12883
all 12884
all 12885
all 12886
all 12887
spec 1539 5 3010
spec 12888 5 12889
spec 12847 51 12890
spec 12807 0 12891
spec 12765 1 12892
spec 12732 1 12893
spec 12652 51 12894
add0 5
law 12896
mp 12645 12895 12897
mp 847 12898 3010
mp 847 12899 3010
mp 312 12900 3010
* 7885 51
= 12902 1
spec 53 1 3010
= 12902 52
refl 12643
law 12906
subst 12905 52 1 12904 12907
subst 12903 52 1 12904 12908
mp 12644 12901 12909
mp 12642 3010 12910
intro 12911
gen 12912
mp 891 12608 12913
intro 12914
dne 12915
gen 12916
mp 1902 12607 12917
intro 12918
imp 7488 7450
imp 5306 7458
imp 12921 89
imp 12922 89
imp 7518 12923
imp 12924 89
imp 12925 89
imp 7494 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 7493 12940
imp 12941 89
imp 12920 12942
imp 12943 89
= 7237 0
imp 7552 12945
+ 597 590
* 59 12947
= 12948 17
imp 12949 89
imp 1146 12950
imp 12951 89
imp 12952 89
imp 5401 12953
imp 12954 89
imp 12955 89
imp 7582 12956
imp 12957 89
imp 12958 89
imp 7558 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 7557 12973
imp 12974 89
imp 12946 12975
imp 12976 89
imp 12142 11420
+ 765 597
* 59 12979
= 12980 17
imp 12981 89
imp 1146 12982
imp 12983 89
imp 12984 89
imp 5509 12985
imp 12986 89
imp 12987 89
imp 7647 12988
imp 12989 89
imp 12990 89
imp 12148 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 12147 13005
imp 13006 89
imp 12978 13007
imp 13008 89
* 638 1
* 1120 13010
* 13011 1436
= 13012 8213
s 8210
+ 13014 1
= 13015 11998
imp 13016 89
all 13017
imp 13018 89
+ 12003 8210
= 17 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 13019 13025
imp 13026 89
imp 13027 89
imp 11996 13028
imp 13029 89
imp 13030 89
imp 258 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
s 8211
+ 13040 1
= 13041 1923
imp 13042 89
all 13043
imp 13044 89
+ 1928 8211
= 17 13046
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 13045 13051
imp 13052 89
imp 13053 89
imp 1920 13054
imp 13055 89
imp 13056 89
imp 258 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
+ 848 638
= 13066 1022
+ 1022 848
= 13068 1222
= 740 1923
imp 13070 89
all 13071
imp 13072 89
+ 1928 112
= 17 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 13073 13079
imp 13080 89
imp 13081 89
imp 1920 13082
imp 13083 89
imp 13084 89
imp 258 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
* 8213 1
* 13094 1837
= 13095 8210
= 1837 0
imp 8748 13097
+ 798 765
* 59 13099
= 13100 17
imp 13101 89
imp 1146 13102
imp 13103 89
imp 13104 89
imp 5655 13105
imp 13106 89
imp 13107 89
imp 8789 13108
imp 13109 89
imp 13110 89
imp 8754 13111
imp 13112 89
imp 13113 89
all 13114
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
imp 8753 13125
imp 13126 89
imp 13098 13127
imp 13128 89
imp 13096 13129
imp 13093 13130
imp 8714 13131
imp 8741 13132
imp 13069 13133
+ 1222 1022
= 13135 1187
= 740 1744
imp 13137 89
all 13138
imp 13139 89
+ 1749 112
= 17 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13140 13146
imp 13147 89
imp 13148 89
imp 1741 13149
imp 13150 89
imp 13151 89
imp 258 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
= 7453 8211
= 7452 0
imp 8824 13162
+ 1036 798
* 59 13164
= 13165 17
imp 13166 89
imp 1146 13167
imp 13168 89
imp 13169 89
imp 8891 13170
imp 13171 89
imp 13172 89
imp 8867 13173
imp 13174 89
imp 13175 89
imp 8831 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 8829 13190
imp 13191 89
imp 13163 13192
imp 13193 89
imp 13161 13194
imp 13160 13195
imp 5306 13196
imp 8950 13197
imp 13136 13198
all 13199
+ 1187 1222
= 13201 1321
= 740 1811
imp 13203 89
all 13204
imp 13205 89
+ 1816 112
= 17 13207
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13206 13212
imp 13213 89
imp 13214 89
imp 1808 13215
imp 13216 89
imp 13217 89
imp 258 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
= 12947 0
imp 8963 13227
+ 1179 1036
* 59 13229
= 13230 17
imp 13231 89
imp 1146 13232
imp 13233 89
imp 13234 89
imp 9031 13235
imp 13236 89
imp 13237 89
imp 9007 13238
imp 13239 89
imp 13240 89
imp 8971 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 8969 13255
imp 13256 89
imp 13228 13257
imp 13258 89
imp 12949 13259
imp 13226 13260
imp 5401 13261
imp 7582 13262
imp 13202 13263
all 13264
all 13265
= 12979 0
imp 9126 13267
+ 1084 1179
* 59 13269
= 13270 17
imp 13271 89
imp 1146 13272
imp 13273 89
imp 13274 89
imp 9195 13275
imp 13276 89
imp 13277 89
imp 9171 13278
imp 13279 89
imp 13280 89
imp 9134 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 9132 13295
imp 13296 89
imp 13268 13297
imp 13298 89
imp 12981 13299
imp 1146 13300
imp 5509 13301
imp 7647 13302
imp 12148 13303
all 13304
all 13305
all 13306
imp 9239 1028
imp 9309 1152
imp 13309 89
imp 13310 89
imp 9285 13311
imp 13312 89
imp 13313 89
imp 9248 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 9246 13328
imp 13329 89
imp 13308 13330
imp 13331 89
imp 1251 13332
imp 1146 13333
imp 5655 13334
imp 8789 13335
imp 8754 13336
all 13337
all 13338
all 13339
all 13340
= 1177 1048
= 9348 590
imp 13343 89
all 13344
imp 13345 89
imp 13346 1028
= 1030 2780
imp 13348 89
all 13349
imp 13350 89
= 1035 3641
imp 9397 1155
imp 13353 89
imp 13354 89
imp 13352 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13351 13369
imp 13370 89
imp 13347 13371
imp 13372 89
imp 1251 13373
imp 1146 13374
imp 1249 13375
imp 8867 13376
imp 13342 13377
all 13378
all 13379
all 13380
all 13381
all 13382
spec 1539 1022 3010
spec 13383 848 13384
spec 13341 1436 13385
spec 13307 638 13386
spec 13266 8213 13387
spec 13200 1120 13388
spec 13134 13010 13389
= 13068 1
+ 848 446
s 13392
+ 1022 590
s 13394
= 13395 193
refl 13393
law 13397
subst 13396 13392 597 3010 13398
+ 446 590
+ 51 13400
+ 51 13401
= 1 13395
= 13395 1
+ 13401 51
+ 590 597
+ 51 13406
+ 13407 51
= 13408 1
+ 13400 51
+ 51 13410
+ 13406 51
+ 51 13412
= 13413 313
= 13412 1
+ 51 590
+ 446 13416
spec 4416 590 4422
+ 446 4356
+ 590 8474
= 13420 1030
+ 1 597
= 2755 13422
spec 15 590 3010
spec 13423 51 13424
refl 13419
law 13426
subst 13421 4356 13416 13425 13427
+ 13406 1
+ 590 2755
= 13429 13430
+ 8426 1
= 13432 4417
all 13433
spec 23 446 3010
spec 13434 590 13435
spec 13431 51 13436
subst 13415 13419 13417 13428 13437
subst 13415 13417 13401 13418 13438
refl 13411
law 13440
subst 13414 13410 13401 13439 13441
+ 13407 1
+ 51 13429
= 13443 13444
spec 5930 13400 5931
spec 13445 51 13446
subst 13409 13411 13402 13442 13447
s 13401
= 1 13408
+ 13401 0
s 13451
+ 13407 0
s 13453
= 13454 193
add0 13401
law 13456
refl 13452
law 13458
subst 13455 13451 13401 13457 13459
addS 13401 0
law 13461
subst 13409 13452 13449 13460 13462
refl 13405
law 13464
subst 13450 13405 13449 13463 13465
= 13394 1
+ 13416 446
+ 8446 590
= 13469 1
+ 51 7452
+ 51 12947
= 13472 313
spec 13423 446 13424
refl 13471
law 13475
subst 13473 7452 13400 13474 13476
+ 8446 1
+ 51 2755
= 13478 13479
spec 5930 590 5931
spec 13480 446 13481
subst 13470 13471 13401 13477 13482
= 13394 4359
= 1022 1
= 1 8474
= 8474 1
+ 590 0
s 13488
= 8482 193
add0 590
law 13491
refl 13489
law 13493
subst 13490 13488 590 13492 13494
addS 590 0
law 13496
subst 13487 13489 848 13495 13497
refl 4356
law 13499
subst 13486 4356 848 13498 13500
subst 13485 4356 13416 13425 13501
refl 13392
law 13503
subst 13484 848 13416 13502 13504
subst 13467 13468 13401 13483 13505
subst 13396 13392 13401 13506 13398
subst 13404 13449 13405 13466 13507
subst 13404 13405 13402 13448 13508
subst 13403 13393 13402 13509 13398
+ 13416 4342
+ 8446 13416
= 13512 1
+ 590 4342
+ 51 13514
+ 597 13416
+ 51 13516
= 13517 313
= 13516 1
+ 597 313
= 13520 13479
+ 765 8
+ 5 5535
= 13522 13523
all 13524
spec 34 590 3010
spec 13525 51 13526
spec 13521 446 13527
subst 13519 13471 13401 13477 13528
refl 13515
law 13530
subst 13518 13514 13401 13529 13531
spec 13480 4342 13481
subst 13513 13515 13402 13532 13533
+ 13416 638
+ 8446 848
= 13536 13478
= 848 1
= 1 4356
= 4356 1
= 13489 193
add0 446
law 13542
refl 5942
law 13544
subst 13541 5941 446 13543 13545
addS 446 0
law 13547
subst 13540 5942 638 13546 13548
refl 4354
law 13550
subst 13539 4354 638 13549 13551
subst 13538 4354 4342 4362 13552
refl 13535
law 13554
subst 13537 638 4342 13553 13555
+ 1 848
= 13068 13557
refl 13066
law 13559
subst 13558 848 13416 13502 13560
subst 13391 13535 13511 13556 13561
subst 13391 13511 13402 13534 13562
subst 13391 13402 13393 13510 13563
subst 13391 13393 1022 13399 13564
mp 13067 13390 13565
mp 8714 13566 9752
* 1321 112
s 13568
+ 13569 1
= 13570 1744
imp 13571 89
all 13572
imp 13573 89
+ 1749 13568
= 17 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13574 13580
imp 13581 89
imp 13582 89
imp 1741 13583
imp 13584 89
imp 13585 89
imp 258 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 8134 13594
spec 888 590 3010
spec 13595 5 13596
mp 1372 13597 3010
mp 13065 13567 13598
* 1187 112
s 13600
+ 13601 1
= 13602 1923
imp 13603 89
all 13604
imp 13605 89
+ 1928 13600
= 17 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 13606 13612
imp 13613 89
imp 13614 89
imp 1920 13615
imp 13616 89
imp 13617 89
imp 258 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 9114 13626
spec 888 446 3010
spec 13627 1 13628
mp 8083 13629 3010
mp 13039 13599 13630
* 8213 1120
* 13632 1837
= 13633 1
* 5 13010
* 13635 127
* 848 13636
* 1120 1
* 13638 112
* 638 13639
+ 13637 13640
* 17 1120
* 13642 446
* 1022 13643
* 8214 127
* 848 13645
+ 13644 13646
= 13647 1
* 638 17
+ 11195 13649
* 1022 112
* 848 112
+ 13651 13652
= 13653 7241
= 1 765
= 1 13394
subst 13656 13392 597 3010 13504
refl 597
law 13658
subst 13655 597 13392 13657 13659
= 13653 1
+ 8219 8305
+ 17 13662
+ 17 13663
* 13393 17
* 13395 112
= 1 13666
= 13666 1
* 13402 17
+ 51 13407
* 13670 112
= 13671 1
* 13401 17
+ 7348 13673
* 13407 112
+ 6113 13675
= 13676 1
+ 17 13673
+ 112 13675
= 13679 113
= 13675 1
* 13400 17
+ 7348 13682
* 13406 112
+ 6113 13684
= 13685 1
+ 17 13682
+ 112 13684
= 13688 113
= 13684 1
+ 5249 5820
+ 8275 10568
= 13692 1
+ 8219 5820
+ 8243 10568
+ 8243 1
= 13695 13696
refl 13694
law 13698
subst 13697 5820 8305 10573 13699
+ 1 10568
= 13692 13701
refl 13691
law 13703
subst 13702 5249 8219 8282 13704
subst 13693 13694 13662 13700 13705
* 13406 1
+ 8264 8428
= 13707 13708
spec 8431 590 8432
spec 13709 17 13710
subst 13690 13691 13662 13706 13711
refl 13687
law 13713
subst 13689 13682 13662 13712 13714
+ 1 13684
= 13685 13716
refl 13683
law 13718
subst 13717 7348 17 7379 13719
subst 13686 13687 13663 13715 13720
* 13407 1
+ 55 13707
= 13722 13723
spec 6137 13400 6138
spec 13724 17 13725
subst 13681 13683 13663 13721 13726
refl 13678
law 13728
subst 13680 13673 13663 13727 13729
+ 1 13675
= 13676 13731
refl 13674
law 13733
subst 13732 7348 17 7379 13734
subst 13677 13678 13664 13730 13735
* 13670 1
+ 55 13722
= 13737 13738
spec 6137 13401 6138
spec 13739 17 13740
subst 13672 13674 13664 13736 13741
= 13666 6901
refl 13665
law 13744
subst 13743 13393 13402 13509 13745
subst 13668 13669 13664 13742 13746
subst 13667 13665 13664 13747 13745
+ 17 8305
+ 17 8219
+ 13749 13750
+ 112 10379
+ 112 8243
+ 13752 13753
= 13754 1
+ 8305 13750
+ 17 13756
+ 10379 13753
+ 112 13758
= 13759 113
= 13758 1
+ 8305 8219
+ 17 13762
+ 10379 8243
+ 112 13764
= 13765 113
+ 10379 1
+ 1 10379
= 13767 13768
spec 15 8305 3010
spec 13769 8219 13770
refl 13763
law 13772
subst 13766 13762 13662 13771 13773
+ 10379 113
+ 112 13767
= 13775 13776
* 127 765
+ 13778 8
+ 13778 1
+ 5 13780
= 13779 13781
all 13782
spec 34 8305 3010
spec 13783 17 13784
spec 13777 8219 13785
subst 13761 13763 13663 13774 13786
refl 13757
law 13788
subst 13760 13756 13663 13787 13789
+ 13752 1
= 13791 13776
spec 4371 8305 4372
spec 13792 13750 13793
subst 13755 13757 13664 13790 13794
+ 13749 13649
+ 13752 13652
= 13797 13791
= 13652 1
* 4342 17
* 13416 112
= 13801 1
+ 7348 5249
+ 6113 8275
= 13804 1
+ 17 5249
+ 112 8275
= 13807 113
refl 13806
law 13809
subst 13808 5249 8219 8282 13810
+ 1 8275
= 13804 13812
refl 13803
law 13814
subst 13813 7348 17 7379 13815
subst 13805 13806 13750 13811 13816
* 13416 1
+ 55 8264
= 13818 13819
spec 6137 446 6138
spec 13820 17 13821
subst 13802 13803 13750 13817 13822
= 13652 6901
refl 13649
law 13825
subst 13824 638 4342 13553 13826
subst 13799 13800 13750 13823 13827
refl 13796
law 13829
subst 13798 13649 13750 13828 13830
+ 1 13652
= 13653 13832
= 13651 1
* 13416 17
* 8446 112
= 13836 1
+ 7348 5820
+ 6113 10568
= 13839 1
+ 17 5820
+ 112 10568
= 13842 113
refl 13841
law 13844
subst 13843 5820 8305 10573 13845
= 13839 13701
refl 13838
law 13848
subst 13847 7348 17 7379 13849
subst 13840 13841 13749 13846 13850
* 8446 1
+ 55 8428
= 13852 13853
spec 6137 590 6138
spec 13854 17 13855
subst 13837 13838 13749 13851 13856
= 13651 6901
refl 11195
law 13859
subst 13858 848 13416 13502 13860
subst 13834 13835 13749 13857 13861
refl 13650
law 13863
subst 13833 11195 13749 13862 13864
subst 13661 13796 13751 13831 13865
subst 13661 13751 13664 13795 13866
subst 13661 13664 13665 13748 13867
subst 13654 13392 597 13660 13868
* 1022 1
+ 13870 13646
= 13871 13653
= 1 13643
+ 590 638
= 13874 597
imp 5554 4533
imp 5585 8795
imp 13877 89
imp 13878 89
imp 2950 13879
imp 13880 89
imp 13881 89
imp 5561 13882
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
imp 13893 89
all 13894
imp 13895 89
imp 5559 13896
imp 13897 89
imp 13876 13898
imp 13899 89
+ 597 848
= 13901 765
* 70 446
= 13903 112
imp 13093 13904
imp 1348 13905
imp 9641 13906
imp 13902 13907
imp 13900 13908
imp 9788 4653
imp 9819 8897
imp 13911 89
imp 13912 89
imp 3542 13913
imp 13914 89
imp 13915 89
imp 9795 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 9793 13930
imp 13931 89
imp 13910 13932
imp 13933 89
+ 765 1022
= 13935 798
= 2099 127
imp 13160 13937
imp 2596 13938
imp 9868 13939
imp 13936 13940
imp 13934 13941
all 13942
imp 9879 8964
imp 9910 9037
imp 13945 89
imp 13946 89
imp 3668 13947
imp 13948 89
imp 13949 89
imp 9886 13950
imp 13951 89
imp 13952 89
all 13953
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
imp 9884 13964
imp 13965 89
imp 13944 13966
imp 13967 89
+ 798 1222
= 13969 1036
imp 13226 2598
imp 1112 13971
imp 1075 13972
imp 13970 13973
imp 13968 13974
all 13975
all 13976
imp 9970 9127
imp 10036 9201
imp 13979 89
imp 13980 89
imp 10012 13981
imp 13982 89
imp 13983 89
imp 9978 13984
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
imp 9976 13998
imp 13999 89
imp 13978 14000
imp 14001 89
imp 1146 1148
imp 2831 14003
imp 2807 14004
imp 2771 14005
imp 14002 14006
all 14007
all 14008
all 14009
imp 10072 1028
imp 10139 1152
imp 14012 89
imp 14013 89
imp 10115 14014
imp 14015 89
imp 14016 89
imp 10081 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 10079 14031
imp 14032 89
imp 14011 14033
imp 14034 89
imp 5585 1252
imp 2950 14036
imp 5561 14037
imp 14035 14038
all 14039
all 14040
all 14041
all 14042
= 10178 590
imp 14044 89
all 14045
imp 14046 89
imp 14047 1028
= 1030 1076
imp 14049 89
all 14050
imp 14051 89
= 1035 2915
imp 10224 1155
imp 14054 89
imp 14055 89
imp 14053 14056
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
imp 14052 14070
imp 14071 89
imp 14048 14072
imp 14073 89
= 1177 1047
imp 3542 1253
imp 14075 14076
imp 14074 14077
all 14078
all 14079
all 14080
all 14081
all 14082
spec 1262 597 3010
spec 14083 590 14084
spec 14043 127 14085
spec 14010 638 14086
spec 13977 17 14087
spec 13943 5 14088
spec 13909 13010 14089
mp 5463 14090 3010
= 13901 1
subst 13656 13392 13401 13506 13504
= 13901 2755
refl 13874
law 14095
subst 14094 638 4342 13553 14096
subst 14092 13514 13401 13529 14097
subst 14092 13401 13392 14093 14098
subst 14092 13392 597 3010 14099
mp 13875 14091 14100
mp 1348 14101 3010
mp 1372 14102 3010
mp 13039 14103 13630
refl 13636
law 14105
subst 13873 13636 17 14104 14106
* 848 1
+ 13651 14108
= 14109 13653
= 1 13645
= 13392 597
imp 5467 2565
imp 5509 2602
imp 14114 89
imp 14115 89
imp 2807 14116
imp 14117 89
imp 14118 89
imp 5474 14119
imp 14120 89
imp 14121 89
all 14122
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
imp 5472 14133
imp 14134 89
imp 14113 14135
imp 14136 89
imp 5613 1028
imp 5655 1152
imp 14139 89
imp 14140 89
imp 2950 14141
imp 14142 89
imp 14143 89
imp 5620 14144
imp 14145 89
imp 14146 89
all 14147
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
imp 5618 14158
imp 14159 89
imp 14138 14160
imp 14161 89
= 13394 765
* 13094 127
= 14164 112
imp 9114 14165
imp 8714 14166
imp 9641 14167
imp 14163 14168
imp 14162 14169
= 3494 1187
imp 14171 89
all 14172
imp 14173 89
imp 14174 4533
= 2904 1036
imp 14176 89
all 14177
imp 14178 89
= 8830 1047
imp 8891 8795
imp 14181 89
imp 14182 89
imp 3542 14183
imp 14184 89
imp 14185 89
imp 14180 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14179 14200
imp 14201 89
imp 14175 14202
imp 14203 89
+ 1222 597
= 14205 798
= 1373 127
imp 8134 14207
imp 5306 14208
imp 9868 14209
imp 14206 14210
imp 14204 14211
all 14212
= 3622 1321
imp 14214 89
all 14215
imp 14216 89
imp 14217 4653
= 3494 1179
imp 14219 89
all 14220
imp 14221 89
= 8970 1076
imp 9031 8897
imp 14224 89
imp 14225 89
imp 3668 14226
imp 14227 89
imp 14228 89
imp 14223 14229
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
imp 14222 14243
imp 14244 89
imp 14218 14245
imp 14246 89
+ 1187 765
= 14248 1036
imp 9721 2100
imp 5401 14250
imp 1075 14251
imp 14249 14252
imp 14247 14253
all 14254
all 14255
= 9242 1648
imp 14257 89
all 14258
imp 14259 89
imp 14260 8964
= 3622 1084
imp 14262 89
all 14263
imp 14264 89
= 9133 1038
imp 9195 9037
imp 14267 89
imp 14268 89
imp 10012 14269
imp 14270 89
imp 14271 89
imp 14266 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14265 14286
imp 14287 89
imp 14261 14288
imp 14289 89
imp 1146 2598
imp 5509 14291
imp 2807 14292
imp 5474 14293
imp 14290 14294
all 14295
all 14296
all 14297
= 9354 1085
imp 14299 89
all 14300
imp 14301 89
imp 14302 1028
= 9242 1047
imp 14304 89
all 14305
imp 14306 89
= 9247 2772
imp 10115 13311
imp 14309 89
imp 14310 89
imp 14308 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14307 14325
imp 14326 89
imp 14303 14327
imp 14328 89
imp 5655 1252
imp 2950 14330
imp 5620 14331
imp 14329 14332
all 14333
all 14334
all 14335
all 14336
spec 14083 848 14084
spec 14337 112 14338
spec 14298 446 14339
spec 14256 17 14340
spec 14213 1120 14341
spec 14170 1 14342
mp 14137 14343 3010
mp 14112 14344 3010
mp 1348 14345 3010
mp 13065 14346 13598
mp 8083 14347 3010
refl 13639
law 14349
subst 14111 13639 17 14348 14350
subst 14110 17 13639 14351 13864
subst 13872 17 13636 14107 14352
subst 13648 13650 8213 13869 14353
* 1 7270
* 112 446
* 5 14356
* 1 14357
* 446 590
* 112 14359
* 5 14360
* 1 14361
* 5 8243
* 1 14363
* 5 127
* 1 14365
* 127 446
* 5 14367
* 1 14368
* 127 14359
* 5 14370
* 1 14371
* 127 590
* 5 14373
* 1 14374
+ 14372 14375
+ 14369 14376
+ 14366 14377
+ 14364 14378
+ 14362 14379
+ 14358 14380
+ 14355 14381
= 1 13647
+ 14362 14364
+ 14358 14384
+ 14355 14385
+ 14378 14386
* 17 14359
* 5 14388
* 590 597
* 446 14390
* 17 14391
* 5 14392
+ 14393 8223
+ 14389 14394
+ 8220 14395
* 5 7859
* 17 14373
* 5 14398
* 127 14390
* 17 14400
* 5 14401
* 127 597
* 17 14403
* 5 14404
+ 14402 14405
+ 14399 14406
+ 14397 14407
+ 14396 14408
= 14409 1
+ 14364 14377
+ 14362 14411
+ 14358 14412
+ 14355 14413
+ 14366 14414
+ 14405 14395
+ 14402 14416
+ 14399 14417
+ 14397 14418
+ 8220 14419
= 14420 1
+ 14366 14413
+ 14355 14422
+ 8220 14418
+ 14397 14424
+ 14397 1
= 14425 14426
= 14424 1
+ 14366 14412
+ 14358 14429
+ 8220 14417
+ 14399 14431
+ 14399 1
= 14432 14433
= 14431 1
+ 14366 14411
+ 14362 14436
+ 8220 14416
+ 14402 14438
+ 14402 1
= 14439 14440
+ 14405 1
+ 8220 14442
+ 8220 1
+ 14405 14444
= 14443 14445
+ 8244 8
+ 5 8246
= 14447 14448
all 14449
spec 34 14366 3010
spec 14450 14364 14451
spec 14446 14377 14452
refl 14437
law 14454
subst 14441 14436 14379 14453 14455
+ 8220 14440
+ 14402 14444
= 14457 14458
spec 14450 14362 14451
spec 14459 14411 14460
subst 14435 14437 14380 14456 14461
refl 14430
law 14463
subst 14434 14429 14380 14462 14464
+ 8220 14433
+ 14399 14444
= 14466 14467
spec 14450 14358 14451
spec 14468 14412 14469
subst 14428 14430 14381 14465 14470
refl 14423
law 14472
subst 14427 14422 14381 14471 14473
+ 8220 14426
+ 14397 14444
= 14475 14476
spec 14450 14355 14451
spec 14477 14413 14478
subst 14421 14423 14382 14474 14479
+ 14377 14386
+ 14366 14481
+ 14395 14408
+ 8220 14483
= 14484 14444
= 14483 1
+ 14364 14376
+ 14362 14487
+ 14358 14488
+ 14355 14489
+ 14369 14490
+ 14405 14394
+ 14402 14492
+ 14399 14493
+ 14397 14494
+ 14389 14495
= 14496 1
+ 14369 14489
+ 14355 14498
+ 14389 14494
+ 14397 14500
= 14501 14426
= 14500 1
+ 14369 14488
+ 14358 14504
+ 14389 14493
+ 14399 14506
= 14507 14433
= 14506 1
+ 14369 14487
+ 14362 14510
+ 14389 14492
+ 14402 14512
= 14513 14440
+ 14389 14442
+ 14389 1
+ 14405 14516
= 14515 14517
* 112 14390
* 17 14519
+ 14520 8
+ 14520 1
+ 5 14522
= 14521 14523
all 14524
spec 34 14369 3010
spec 14525 14364 14526
spec 14518 14376 14527
refl 14511
law 14529
subst 14514 14510 14411 14528 14530
+ 14389 14440
+ 14402 14516
= 14532 14533
spec 14525 14362 14526
spec 14534 14487 14535
subst 14509 14511 14412 14531 14536
refl 14505
law 14538
subst 14508 14504 14412 14537 14539
+ 14389 14433
+ 14399 14516
= 14541 14542
spec 14525 14358 14526
spec 14543 14488 14544
subst 14503 14505 14413 14540 14545
refl 14499
law 14547
subst 14502 14498 14413 14546 14548
+ 14389 14426
+ 14397 14516
= 14550 14551
spec 14525 14355 14526
spec 14552 14489 14553
subst 14497 14499 14414 14549 14554
+ 14376 14386
+ 14369 14556
+ 14394 14408
+ 14389 14558
= 14559 14516
= 14558 1
+ 14364 14375
+ 14362 14562
+ 14358 14563
+ 14355 14564
+ 14372 14565
+ 14405 8223
+ 14402 14567
+ 14399 14568
+ 14397 14569
+ 14393 14570
= 14571 1
+ 14372 14564
+ 14355 14573
+ 14393 14569
+ 14397 14575
= 14576 14426
= 14575 1
+ 14372 14563
+ 14358 14579
+ 14393 14568
+ 14399 14581
= 14582 14433
= 14581 1
+ 14372 14562
+ 14362 14585
+ 14393 14567
+ 14402 14587
= 14588 14440
+ 14393 14442
+ 14393 1
+ 14405 14591
= 14590 14592
* 597 765
* 590 14594
* 112 14595
* 17 14596
+ 14597 8
+ 14597 1
+ 5 14599
= 14598 14600
all 14601
spec 34 14372 3010
spec 14602 14364 14603
spec 14593 14375 14604
refl 14586
law 14606
subst 14589 14585 14487 14605 14607
+ 14393 14440
+ 14402 14591
= 14609 14610
spec 14602 14362 14603
spec 14611 14562 14612
subst 14584 14586 14488 14608 14613
refl 14580
law 14615
subst 14583 14579 14488 14614 14616
+ 14393 14433
+ 14399 14591
= 14618 14619
spec 14602 14358 14603
spec 14620 14563 14621
subst 14578 14580 14489 14617 14622
refl 14574
law 14624
subst 14577 14573 14489 14623 14625
+ 14393 14426
+ 14397 14591
= 14627 14628
spec 14602 14355 14603
spec 14629 14564 14630
subst 14572 14574 14490 14626 14631
+ 14375 14386
+ 14372 14633
+ 8223 14408
+ 14393 14635
= 14636 14591
= 14635 1
+ 14375 14385
+ 14355 14639
+ 8223 14407
+ 14397 14641
= 14642 14426
= 14641 1
+ 14375 14384
+ 14358 14645
+ 8223 14406
+ 14399 14647
= 14648 14433
= 14647 1
+ 14375 14364
+ 14362 14651
+ 8223 14405
+ 14402 14653
= 14654 14440
+ 8223 1
+ 1 8223
= 14656 14657
spec 15 14375 3010
spec 14658 14364 14659
refl 14652
law 14661
subst 14655 14651 14562 14660 14662
+ 8223 14440
+ 14402 14656
= 14664 14665
* 112 8231
* 17 14667
+ 14668 8
+ 14668 1
+ 5 14670
= 14669 14671
all 14672
spec 34 14375 3010
spec 14673 14362 14674
spec 14666 14364 14675
subst 14650 14652 14563 14663 14676
refl 14646
law 14678
subst 14649 14645 14563 14677 14679
+ 8223 14433
+ 14399 14656
= 14681 14682
spec 14673 14358 14674
spec 14683 14384 14684
subst 14644 14646 14564 14680 14685
refl 14640
law 14687
subst 14643 14639 14564 14686 14688
+ 8223 14426
+ 14397 14656
= 14690 14691
spec 14673 14355 14674
spec 14692 14385 14693
subst 14638 14640 14565 14689 14694
refl 14634
law 14696
subst 14637 14633 14565 14695 14697
+ 14394 1
+ 14393 14656
= 14699 14700
+ 14597 5
+ 14702 1
= 14703 14598
all 14704
spec 23 14372 3010
spec 14705 14375 14706
spec 14701 14386 14707
subst 14561 14634 14566 14698 14708
subst 14561 14566 14490 14632 14709
refl 14557
law 14711
subst 14560 14556 14490 14710 14712
+ 14395 1
+ 14389 14699
= 14714 14715
+ 14520 5
+ 14717 1
= 14718 14521
all 14719
spec 23 14369 3010
spec 14720 14376 14721
spec 14716 14386 14722
subst 14486 14557 14491 14713 14723
subst 14486 14491 14414 14555 14724
refl 14482
law 14726
subst 14485 14481 14414 14725 14727
+ 14396 1
+ 8220 14714
= 14729 14730
+ 8244 5
+ 14732 1
= 14733 14447
all 14734
spec 23 14366 3010
spec 14735 14377 14736
spec 14731 14386 14737
subst 14410 14482 14415 14728 14738
subst 14410 14415 14382 14480 14739
+ 14378 13640
+ 14396 13646
= 14742 14729
= 13646 1
+ 14355 14364
* 4342 14745
+ 14397 14405
* 13416 14747
= 14748 1
+ 14358 14362
+ 14745 14750
+ 14399 14402
+ 14747 14752
= 14753 1
+ 14364 14750
+ 14355 14755
+ 14405 14752
+ 14397 14757
= 14758 14426
= 14757 1
+ 14364 14362
+ 14358 14761
+ 14405 14402
+ 14399 14763
= 14764 14433
+ 1 14405
= 14442 14766
spec 15 14364 3010
spec 14767 14362 14768
refl 14762
law 14770
subst 14765 14761 14384 14769 14771
+ 14405 14433
+ 14399 14442
= 14773 14774
* 446 765
* 112 14776
* 17 14777
+ 14778 8
+ 14778 1
+ 5 14780
= 14779 14781
all 14782
spec 34 14364 3010
spec 14783 14358 14784
spec 14775 14362 14785
subst 14760 14762 14385 14772 14786
refl 14756
law 14788
subst 14759 14755 14385 14787 14789
+ 14747 1
+ 14397 14442
= 14791 14792
* 17 14356
+ 14794 5
+ 14795 1
+ 14794 8
= 14796 14797
all 14798
spec 23 14355 3010
spec 14799 14364 14800
spec 14793 14750 14801
subst 14754 14756 14386 14790 14802
* 51 14745
* 446 14745
+ 14804 14805
* 51 14747
* 590 14747
+ 14807 14808
= 14809 1
+ 14745 14805
+ 14747 14808
= 14812 14791
= 14808 1
* 446 14355
* 446 14364
+ 14815 14816
* 590 14397
* 590 14405
+ 14818 14819
= 14820 1
+ 14358 14816
+ 14399 14819
= 14823 14433
= 14819 1
* 446 14363
* 1 14826
* 590 14404
* 5 14828
= 14829 59
= 14828 1
* 446 8243
* 5 14832
* 590 14403
* 17 14834
= 14835 70
= 14834 1
* 14356 590
* 14373 1
* 127 8264
= 14839 14840
* 5240 1
* 446 59
= 14842 14843
all 14844
spec 86 112 3010
spec 14845 446 14846
spec 14841 590 14847
* 10936 590
* 10954 597
= 14850 10423
spec 8280 112 8281
refl 14849
law 14853
subst 14851 10936 14356 14852 14854
= 1 14850
* 10954 1
* 590 5545
= 14857 14858
spec 8293 112 8294
spec 14859 590 14860
subst 14856 14849 14832 14861 14854
subst 14837 14849 14838 14855 14862
subst 14837 14838 14360 14848 14863
refl 14833
law 14865
subst 14836 14832 14360 14864 14866
* 8303 8243
spec 8308 8243 8314
* 5240 8243
* 5820 14403
* 1 14403
= 14871 14872
refl 14870
law 14874
subst 14873 5240 8303 8320 14875
= 1 14871
spec 8327 8243 8328
subst 14877 14870 14826 14878 14875
subst 14831 14870 14868 14876 14879
subst 14831 14868 14833 14869 14880
subst 14831 14833 14361 14867 14881
refl 14827
law 14883
subst 14830 14826 14361 14882 14884
* 6926 14363
* 10594 1
* 5 8264
= 14887 14888
spec 86 1 3010
spec 85 446 14890
spec 14889 14363 14891
* 6305 14363
* 6531 14404
* 1 14404
= 14894 14895
spec 8280 1 8281
refl 14893
law 14898
subst 14896 6305 6926 14897 14899
= 1 14894
* 6531 1
* 590 59
= 14902 14903
spec 8293 1 8294
spec 14904 14363 14905
subst 14901 14893 14816 14906 14899
subst 14825 14893 14886 14900 14907
subst 14825 14886 14827 14892 14908
subst 14825 14827 14362 14885 14909
refl 14822
law 14911
subst 14824 14816 14362 14910 14912
+ 1 14819
= 14820 14914
= 14818 1
* 446 7270
* 1 14917
* 590 7859
* 5 14919
= 14920 59
= 14919 1
* 5 10936
* 17 10954
= 14924 70
refl 14923
law 14926
subst 14925 10936 14356 14852 14927
* 8303 112
spec 8308 112 8314
* 5240 112
* 5820 127
= 14932 6142
refl 14931
law 14934
subst 14933 5240 8303 8320 14935
= 1 14932
spec 8327 112 8328
subst 14937 14931 14917 14938 14935
subst 14922 14931 14929 14936 14939
subst 14922 14929 14923 14930 14940
subst 14922 14923 14357 14928 14941
refl 14918
law 14943
subst 14921 14917 14357 14942 14944
* 6926 7270
spec 14889 7270 14891
* 6305 7270
* 6531 7859
* 1 7859
= 14949 14950
refl 14948
law 14952
subst 14951 6305 6926 14897 14953
= 1 14949
spec 14904 7270 14905
subst 14955 14948 14815 14956 14953
subst 14916 14948 14946 14954 14957
subst 14916 14946 14918 14947 14958
subst 14916 14918 14358 14945 14959
refl 14817
law 14961
subst 14915 14815 14358 14960 14962
subst 14821 14822 14750 14913 14963
* 590 14426
+ 14818 8264
= 14965 14966
spec 8467 14355 8468
spec 14967 14364 14968
subst 14814 14817 14750 14964 14969
refl 14811
law 14971
subst 14813 14805 14750 14970 14972
+ 1 14808
= 14809 14974
= 14807 1
* 51 14355
* 51 14364
+ 14977 14978
* 51 14397
* 51 14405
+ 14980 14981
= 14982 1
+ 14355 14978
+ 14397 14981
= 14985 14426
spec 56 14364 3010
refl 14984
law 14988
subst 14986 14978 14364 14987 14989
+ 1 14981
= 14982 14991
spec 56 14355 3010
refl 14979
law 14994
subst 14992 14977 14355 14993 14995
subst 14983 14984 14745 14990 14996
* 51 14426
+ 14980 55
= 14998 14999
* 51 8
+ 244 55
= 15001 15002
all 15003
spec 74 51 3010
spec 15004 14355 15005
spec 15000 14364 15006
subst 14976 14979 14745 14997 15007
refl 14806
law 15009
subst 14975 14804 14745 15008 15010
subst 14810 14811 14751 14973 15011
spec 13820 14745 13821
subst 14749 14806 14751 15012 15013
subst 14749 14751 14386 14803 15014
* 4342 13639
* 13416 13645
= 15017 13818
= 13645 1
* 1 10594
+ 64 15020
* 15021 112
* 8508 127
= 15023 1
* 64 112
* 15020 112
+ 15025 15026
* 8229 127
* 8250 127
+ 15028 15029
= 15030 1
+ 14355 15026
+ 14397 15029
= 15033 14426
= 15029 1
* 10594 112
* 1 15036
* 8249 127
* 5 15038
= 15039 59
= 15038 1
* 5 8275
* 597 127
* 17 15043
= 15044 70
spec 10571 112 10572
refl 15042
law 15047
subst 15045 8275 8243 15046 15048
spec 10598 112 10599
subst 15041 15042 14363 15049 15050
refl 15037
law 15052
subst 15040 15036 14363 15051 15053
* 8250 1
* 5 10596
= 15055 15056
spec 85 10594 14890
spec 15057 112 15058
subst 15035 15037 14364 15054 15059
refl 15032
law 15061
subst 15034 15026 14364 15060 15062
+ 1 15029
= 15030 15064
* 8229 1
* 5 70
= 15066 15067
spec 85 5 14890
spec 15068 112 15069
refl 15027
law 15071
subst 15065 15025 14355 15070 15072
subst 15031 15032 14745 15063 15073
* 8508 1
+ 15066 15055
= 15075 15076
+ 7264 5
* 15078 1
+ 8559 59
= 15079 15080
all 15081
spec 80 64 3010
spec 15082 15020 15083
spec 15077 112 15084
subst 15024 15027 14745 15074 15085
= 13645 6142
= 8214 1
+ 5 10594
* 15089 1
= 8584 1
+ 59 14887
= 8589 1
+ 64 14887
+ 8229 1
= 8593 15095
= 8588 1
* 5 8279
= 8598 1
* 64 590
spec 15068 590 15069
= 8603 10423
= 70 6434
spec 66 5 3010
spec 15103 1 15104
refl 2099
law 15106
subst 15102 59 64 15105 15107
= 1 8603
spec 8312 1 8313
spec 84 590 15110
subst 15109 2099 15098 15111 15107
subst 15099 2099 15100 15108 15112
subst 15099 15100 15020 15101 15113
= 8618 70
spec 10571 1 10572
refl 14888
law 15117
subst 15115 8264 8279 15116 15118
spec 10598 1 10599
subst 15097 14888 15098 15119 15120
subst 15097 15098 15020 15114 15121
refl 15094
law 15123
subst 15096 14887 15020 15122 15124
+ 1 8588
= 8589 15126
refl 15092
law 15128
subst 15127 59 64 15105 15129
subst 15093 15094 15021 15125 15130
* 8583 1
+ 70 10596
= 15132 15133
spec 7915 10594 7916
spec 15134 1 15135
subst 15091 15092 15021 15131 15136
= 8214 64
= 8213 1
* 13416 5
= 8649 1
+ 244 6531
= 8652 1
+ 5 6531
= 8655 25
refl 15144
law 15146
subst 15145 6531 10594 10605 15147
+ 1 8340
= 8652 15149
refl 15142
law 15151
subst 15150 244 5 11160 15152
subst 15143 15144 15089 15148 15153
spec 13854 5 13855
subst 15141 15142 15089 15154 15155
= 8213 6434
refl 1120
law 15158
subst 15157 848 13416 13502 15159
subst 15139 15140 15089 15156 15160
refl 13638
law 15162
subst 15138 1120 15089 15161 15163
subst 15088 15090 15021 15137 15164
subst 15087 13638 15021 15165 14350
subst 15019 15022 14745 15086 15166
refl 15016
law 15168
subst 15018 13639 14745 15167 15169
* 1 13645
= 13646 15171
refl 13640
law 15173
subst 15172 638 4342 13553 15174
subst 14744 15016 14746 15170 15175
subst 14744 14746 14386 15015 15176
refl 14741
law 15178
subst 14743 13640 14386 15177 15179
+ 1 13646
= 13647 15181
= 13644 1
+ 14366 14369
* 13416 15184
+ 8220 14389
* 8446 15186
= 15187 1
+ 15184 14376
+ 15186 1
+ 8220 14516
= 15190 15191
spec 14735 14369 14736
spec 15192 14376 15193
* 51 15184
* 590 15184
+ 15195 15196
* 51 15186
* 597 15186
+ 15198 15199
= 15200 1
+ 15184 15196
+ 15186 15199
= 15203 15190
= 15199 1
+ 14375 14372
spec 14658 14372 14659
* 590 14366
* 590 14369
+ 15208 15209
* 597 8220
* 597 14389
+ 15211 15212
= 15213 1
+ 14375 15209
+ 8223 15212
= 15216 14656
= 15212 1
* 590 14368
* 1 15219
* 597 14388
* 5 15221
= 15222 59
= 15221 1
* 590 14367
* 5 15225
* 597 14359
* 17 15227
= 15228 70
= 15227 1
* 127 6521
* 446 6548
= 15232 6305
spec 10571 446 10572
refl 15231
law 15235
subst 15233 6521 14359 15234 15236
* 14373 446
* 8221 1
* 446 8428
= 15239 15240
all 14904
spec 86 127 3010
spec 15242 590 15243
spec 15241 446 15244
* 10954 446
* 8530 590
= 15247 8279
spec 10571 127 10572
refl 15246
law 15250
subst 15248 10954 14373 15249 15251
= 1 15247
* 8530 1
* 597 6305
= 15254 15255
spec 10584 127 10585
spec 15256 446 15257
subst 15253 15246 15225 15258 15251
subst 15230 15246 15238 15252 15259
subst 15230 15238 15231 15245 15260
subst 15230 15231 14370 15237 15261
refl 15226
law 15263
subst 15229 15225 14370 15262 15264
* 10594 14367
spec 10598 14367 10599
* 6531 14367
* 8340 14359
* 1 14359
= 15269 15270
refl 15268
law 15272
subst 15271 6531 10594 10605 15273
= 1 15269
spec 10612 14367 10613
subst 15275 15268 15219 15276 15273
subst 15224 15268 15266 15274 15277
subst 15224 15266 15226 15267 15278
subst 15224 15226 14371 15265 15279
refl 15220
law 15281
subst 15223 15219 14371 15280 15282
* 8279 14368
* 8351 1
* 5 8428
= 15285 15286
spec 85 590 14890
spec 15287 14368 15288
* 8264 14368
* 6558 14388
* 1 14388
= 15291 15292
refl 15290
law 15294
subst 15293 8264 8279 15116 15295
= 1 15291
spec 10584 1 10585
spec 8292 14368 15298
subst 15297 15290 15209 15299 15295
subst 15218 15290 15284 15296 15300
subst 15218 15284 15220 15289 15301
subst 15218 15220 14372 15283 15302
refl 15215
law 15304
subst 15217 15209 14372 15303 15305
+ 1 15212
= 15213 15307
= 15211 1
* 590 14365
* 1 15310
* 597 8219
* 5 15312
= 15313 59
= 15312 1
* 5 10954
= 8531 70
refl 15316
law 15318
subst 15317 10954 14373 15249 15319
* 10594 127
spec 10598 127 10599
* 6531 127
* 8340 446
= 15324 6926
refl 15323
law 15326
subst 15325 6531 10594 10605 15327
= 1 15324
spec 10612 127 10613
subst 15329 15323 15310 15330 15327
subst 15315 15323 15321 15328 15331
subst 15315 15321 15316 15322 15332
subst 15315 15316 14374 15320 15333
refl 15311
law 15335
subst 15314 15310 14374 15334 15336
* 8279 14365
spec 15287 14365 15288
* 8264 14365
* 6558 8219
* 1 8219
= 15341 15342
refl 15340
law 15344
subst 15343 8264 8279 15116 15345
= 1 15341
spec 8292 14365 15298
subst 15347 15340 15208 15348 15345
subst 15309 15340 15338 15346 15349
subst 15309 15338 15311 15339 15350
subst 15309 15311 14375 15337 15351
refl 15210
law 15353
subst 15308 15208 14375 15352 15354
subst 15214 15215 15206 15306 15355
* 597 14444
+ 15211 8428
= 15357 15358
* 765 8
+ 6585 8344
= 15360 15361
all 15362
spec 74 590 3010
spec 15363 14366 15364
spec 15359 14369 15365
subst 15205 15210 15206 15356 15366
subst 15205 15206 14376 15207 15367
refl 15202
law 15369
subst 15204 15196 14376 15368 15370
+ 1 15199
= 15200 15372
= 15198 1
* 51 14366
* 51 14369
+ 15375 15376
* 51 8220
* 51 14389
+ 15378 15379
= 15380 1
+ 14366 15376
+ 8220 15379
= 15383 14444
spec 56 14369 3010
refl 15382
law 15386
subst 15384 15376 14369 15385 15387
+ 1 15379
= 15380 15389
spec 56 14366 3010
refl 15377
law 15392
subst 15390 15375 14366 15391 15393
subst 15381 15382 15184 15388 15394
* 51 14444
+ 15378 55
= 15396 15397
spec 15004 14366 15005
spec 15398 14369 15399
subst 15374 15377 15184 15395 15400
refl 15197
law 15402
subst 15373 15195 15184 15401 15403
subst 15201 15202 15189 15371 15404
spec 13854 15184 13855
subst 15188 15197 15189 15405 15406
subst 15188 15189 14378 15194 15407
* 13416 13636
* 8446 13643
= 15410 13852
= 13643 1
* 1 8303
+ 64 15413
* 15414 127
+ 8229 10372
* 15416 446
= 15417 1
* 64 127
* 15413 127
+ 15419 15420
* 10372 446
+ 8513 15422
= 15423 1
+ 14366 15420
+ 8220 15422
= 15426 14444
= 15422 1
* 8303 127
* 1 15429
* 8305 446
* 5 15431
= 15432 59
= 15431 1
* 5 6483
* 17 6521
= 15436 70
spec 8280 127 8281
refl 15435
law 15439
subst 15437 6483 14367 15438 15440
spec 8308 127 8314
subst 15434 15435 14368 15441 15442
refl 15430
law 15444
subst 15433 15429 14368 15443 15445
* 10372 1
* 5 8306
= 15447 15448
spec 85 8303 14890
spec 15449 127 15450
subst 15428 15430 14369 15446 15451
refl 15425
law 15453
subst 15427 15420 14369 15452 15454
+ 1 15422
= 15423 15456
spec 15068 127 15069
refl 15421
law 15459
subst 15457 15419 14366 15458 15460
subst 15424 15425 15184 15455 15461
* 15416 1
+ 15066 15447
= 15463 15464
spec 15082 15413 15083
spec 15465 127 15466
subst 15418 15421 15184 15462 15467
= 13643 6926
= 13642 1
+ 1 6926
* 5 15471
* 17 15089
= 15473 1
* 5 6926
+ 59 15475
* 17 10594
+ 69 15477
= 15478 1
+ 64 15475
+ 8229 15477
= 15481 15095
= 15477 1
* 64 446
spec 15068 446 15069
= 8204 8279
refl 1373
law 15487
subst 15486 59 64 15105 15488
= 1 8204
spec 84 446 15110
subst 15490 1373 15475 15491 15488
subst 15483 1373 15484 15489 15492
subst 15483 15484 15413 15485 15493
refl 15480
law 15495
subst 15482 15475 15413 15494 15496
+ 1 15477
= 15478 15498
refl 15476
law 15500
subst 15499 59 64 15105 15501
subst 15479 15480 15414 15497 15502
spec 7900 1 7901
spec 72 6926 15504
subst 15474 15476 15414 15503 15505
= 13642 70
= 1120 1
* 4342 1
= 15140 1
+ 55 6305
= 15142 1
+ 1 6305
= 15144 8
refl 15513
law 15515
subst 15514 6305 6926 14897 15516
+ 1 6531
= 15142 15518
spec 56 1 3010
refl 15511
law 15521
subst 15519 55 1 15520 15522
subst 15512 15513 15471 15517 15523
spec 13820 1 13821
subst 15510 15511 15471 15524 15525
= 1120 64
refl 13010
law 15528
subst 15527 638 4342 13553 15529
subst 15508 15509 15471 15526 15530
refl 13635
law 15532
subst 15507 13010 15471 15531 15533
subst 15470 15472 15414 15506 15534
subst 15469 13635 15414 15535 14106
subst 15412 15415 15184 15468 15536
refl 15409
law 15538
subst 15411 13636 15184 15537 15539
* 1 13643
= 13644 15541
refl 13637
law 15543
subst 15542 848 13416 13502 15544
subst 15183 15409 15185 15540 15545
subst 15183 15185 14378 15408 15546
refl 13641
law 15548
subst 15182 13637 14378 15547 15549
subst 13648 14741 14387 15180 15550
subst 13648 14387 14382 14740 15551
subst 14383 13641 14382 15552 15549
* 5 14359
* 1 15554
+ 15555 15020
+ 15413 15556
+ 64 15557
+ 112 127
* 15558 15559
* 17 14390
* 5 15561
+ 15562 8250
+ 10372 15563
+ 8229 15564
+ 127 446
* 15565 15566
= 15567 1
+ 14355 14366
+ 15569 14413
+ 14397 8220
+ 15571 14418
= 15572 1
+ 15571 1
= 15574 14476
spec 14799 14366 14800
spec 15575 14413 15576
subst 15573 14423 14382 14474 15577
* 64 15559
* 15557 15559
+ 15579 15580
* 8229 15566
* 15564 15566
+ 15582 15583
= 15584 1
+ 15569 15580
+ 15571 15583
= 15587 15574
= 15583 1
+ 14358 14369
+ 15590 14488
+ 14399 14389
+ 15592 14493
= 15593 1
+ 15592 1
= 15595 14542
* 112 8221
* 17 15597
+ 15598 5
+ 15599 1
+ 15598 8
= 15600 15601
all 15602
spec 23 14358 3010
spec 15603 14369 15604
spec 15596 14488 15605
subst 15594 14505 14413 14540 15606
* 15413 15559
* 15556 15559
+ 15608 15609
* 10372 15566
* 15563 15566
+ 15611 15612
= 15613 1
+ 15590 15609
+ 15592 15612
= 15616 15595
= 15612 1
+ 14362 14372
+ 15619 14562
+ 14402 14393
+ 15621 14567
= 15622 1
+ 15621 1
= 15624 14610
* 446 14594
* 112 15626
* 17 15627
+ 15628 5
+ 15629 1
+ 15628 8
= 15630 15631
all 15632
spec 23 14362 3010
spec 15633 14372 15634
spec 15625 14562 15635
subst 15623 14586 14488 14608 15636
* 15555 15559
* 15020 15559
+ 15638 15639
* 15562 15566
* 8250 15566
+ 15641 15642
= 15643 1
+ 15619 15639
+ 15621 15642
= 15646 15624
= 15642 1
* 15020 127
+ 15026 15649
+ 15029 8514
= 15651 1
+ 14364 15649
+ 14405 8514
= 15654 14442
= 8514 1
* 1 15321
= 8525 59
= 8524 1
subst 15659 15316 14374 15320 15322
refl 15657
law 15661
subst 15658 15321 14374 15660 15662
spec 15057 127 15058
subst 15656 15657 14375 15663 15664
refl 15653
law 15666
subst 15655 15649 14375 15665 15667
+ 1 8514
= 15651 15669
refl 15650
law 15671
subst 15670 15026 14364 15060 15672
subst 15652 15653 14562 15668 15673
* 8250 128
+ 15029 15055
= 15675 15676
* 8253 8
* 8253 5
+ 15679 8548
= 15678 15680
all 15681
spec 74 15020 3010
spec 15682 112 15683
spec 15677 127 15684
subst 15648 15650 14562 15674 15685
refl 15645
law 15687
subst 15647 15639 14562 15686 15688
+ 1 15642
= 15643 15690
= 15641 1
* 15555 112
* 15555 127
+ 15693 15694
* 15562 127
* 15562 446
+ 15696 15697
= 15698 1
+ 14362 15694
+ 14402 15697
= 15701 14440
= 15697 1
* 15554 127
* 1 15704
* 15561 446
* 5 15706
= 15707 59
= 15706 1
* 14359 127
* 5 15710
* 14390 446
* 17 15712
= 15713 70
= 15712 1
* 446 14373
* 590 8221
= 15717 1
* 14367 590
* 14359 1
* 446 8264
= 15720 15721
spec 15242 446 15243
spec 15722 590 15723
* 6483 590
* 6521 597
= 15726 10423
refl 15725
law 15728
subst 15727 6483 14367 15438 15729
= 1 15726
* 6521 1
* 590 6305
= 15732 15733
spec 8293 127 8294
spec 15734 590 15735
subst 15731 15725 15716 15736 15729
subst 15718 15725 15719 15730 15737
subst 15718 15719 14370 15724 15738
* 446 10954
* 590 8530
= 15741 8264
refl 15740
law 15743
subst 15742 10954 14373 15249 15744
* 14390 1
* 590 8428
= 15746 15747
spec 8293 590 8294
spec 15748 127 15749
subst 15715 15740 15716 15745 15750
subst 15715 15716 14370 15739 15751
refl 15711
law 15753
subst 15714 15710 14370 15752 15754
* 15561 1
* 17 15746
= 15756 15757
spec 8312 14359 8313
spec 15758 127 15759
subst 15709 15711 14371 15755 15760
refl 15705
law 15762
subst 15708 15704 14371 15761 15763
* 15562 1
* 5 15756
= 15765 15766
spec 85 15554 14890
spec 15767 127 15768
subst 15703 15705 14372 15764 15769
refl 15700
law 15771
subst 15702 15694 14372 15770 15772
+ 1 15697
= 15698 15774
= 15696 1
* 15554 112
* 1 15777
* 15561 127
* 5 15779
= 15780 59
= 15779 1
* 14359 112
* 5 15783
* 14390 127
* 17 15785
= 15786 70
= 15785 1
* 446 8275
* 590 15043
= 15790 8264
refl 15789
law 15792
subst 15791 8275 8243 15046 15793
spec 15748 112 15749
subst 15788 15789 14832 15794 15795
subst 15788 14832 14360 14864 15796
refl 15784
law 15798
subst 15787 15783 14360 15797 15799
spec 15758 112 15759
subst 15782 15784 14361 15800 15801
refl 15778
law 15803
subst 15781 15777 14361 15802 15804
spec 15767 112 15768
subst 15776 15778 14362 15805 15806
refl 15695
law 15808
subst 15775 15693 14362 15807 15809
subst 15699 15700 15619 15773 15810
* 15562 128
+ 15696 15765
= 15812 15813
* 112 14594
* 17 15815
* 15816 8
* 15816 5
* 15816 1
+ 15818 15819
= 15817 15820
all 15821
spec 74 15555 3010
spec 15822 112 15823
spec 15814 127 15824
subst 15692 15695 15619 15811 15825
refl 15640
law 15827
subst 15691 15638 15619 15826 15828
subst 15644 15645 15620 15689 15829
* 15563 1
+ 15765 15055
= 15831 15832
+ 15816 5
* 15834 1
+ 15819 59
= 15835 15836
all 15837
spec 80 15555 3010
spec 15838 15020 15839
spec 15833 15559 15840
subst 15618 15640 15620 15830 15841
subst 15618 15620 14488 15637 15842
refl 15615
law 15844
subst 15617 15609 14488 15843 15845
+ 1 15612
= 15613 15847
= 15611 1
* 15413 112
+ 15850 15420
* 10372 127
+ 15852 15422
= 15853 1
+ 14358 15420
+ 14399 15422
= 15856 14433
refl 15855
law 15858
subst 15857 15420 14369 15452 15859
= 15853 15456
= 15852 1
* 1 14929
* 8305 127
* 5 15864
= 15865 59
= 15864 1
subst 15867 14923 14357 14928 14930
refl 15863
law 15869
subst 15866 14929 14357 15868 15870
spec 15449 112 15450
subst 15862 15863 14358 15871 15872
refl 15851
law 15874
subst 15861 15850 14358 15873 15875
subst 15854 15855 15590 15860 15876
* 10372 128
+ 15852 15447
= 15878 15879
* 10380 8
* 10380 5
* 10380 1
+ 15882 15883
= 15881 15884
all 15885
spec 74 15413 3010
spec 15886 112 15887
spec 15880 127 15888
subst 15849 15851 15590 15877 15889
refl 15610
law 15891
subst 15848 15608 15590 15890 15892
subst 15614 15615 15591 15846 15893
* 15564 1
+ 15447 15831
= 15895 15896
+ 10380 5
* 15898 1
+ 15883 59
= 15899 15900
all 15901
spec 80 15413 3010
spec 15902 15556 15903
spec 15897 15559 15904
subst 15589 15610 15591 15894 15905
subst 15589 15591 14413 15607 15906
refl 15586
law 15908
subst 15588 15580 14413 15907 15909
+ 1 15583
= 15584 15911
= 15582 1
+ 15025 15419
+ 15028 8513
= 15915 1
+ 14355 15419
+ 14397 8513
= 15918 14426
refl 15917
law 15920
subst 15919 15419 14366 15458 15921
+ 1 8513
= 15915 15923
refl 15914
law 15925
subst 15924 15025 14355 15070 15926
subst 15916 15917 15569 15922 15927
* 8229 128
+ 15028 15066
= 15929 15930
* 7264 8
* 7264 5
+ 15933 8559
= 15932 15934
all 15935
spec 74 64 3010
spec 15936 112 15937
spec 15931 127 15938
subst 15913 15914 15569 15928 15939
refl 15581
law 15941
subst 15912 15579 15569 15940 15942
subst 15585 15586 15570 15910 15943
* 15565 1
+ 15066 15895
= 15945 15946
spec 15082 15557 15083
spec 15947 15559 15948
subst 15568 15581 15570 15944 15949
subst 15568 15570 14382 15578 15950
* 15558 1436
* 15565 1837
= 15953 15945
spec 5878 112 5879
refl 15952
law 15956
subst 15954 1436 15559 15955 15957
* 1 1837
= 13633 15959
= 13632 1
* 15089 15471
* 8583 15089
= 15963 1
+ 15414 15556
+ 15416 1
+ 10372 1
+ 8229 15967
= 15966 15968
+ 15078 1
+ 7264 8
= 15970 15971
all 15972
spec 23 64 3010
spec 15973 15413 15974
spec 15969 15556 15975
* 10594 15471
+ 15472 15977
* 8249 15089
+ 15473 15979
= 15980 1
+ 15414 15977
+ 15416 15979
= 15983 15966
= 15979 1
+ 15020 15555
+ 8250 1
+ 1 8250
= 15987 15988
spec 15 15020 3010
spec 15989 15555 15990
* 10594 6926
+ 14887 15992
* 8249 10594
+ 8588 15994
= 15995 1
+ 15020 15992
+ 8250 15994
= 15998 15987
= 15994 1
* 5 15270
* 5 14390
* 17 16002
= 16003 1
* 64 14359
spec 15068 14359 15069
* 59 14359
* 69 14390
* 1 14390
= 16008 16009
refl 16007
law 16011
subst 16010 59 64 15105 16012
= 1 16008
spec 84 14359 15110
subst 16014 16007 16001 16015 16012
subst 16004 16007 16005 16013 16016
subst 16004 16005 15555 16006 16017
* 590 6926
* 5 16019
* 597 10594
* 17 16021
= 16022 70
= 16021 1
* 1 6521
* 5 6548
= 16026 59
refl 16025
law 16028
subst 16027 6521 14359 15234 16029
* 8279 446
spec 15287 446 15288
* 8264 446
* 6558 590
= 16034 8279
refl 16033
law 16036
subst 16035 8264 8279 15116 16037
= 1 16034
spec 8292 446 15298
subst 16039 16033 16019 16040 16037
subst 16024 16033 16031 16038 16041
subst 16024 16031 16025 16032 16042
subst 16024 16025 15270 16030 16043
refl 16020
law 16045
subst 16023 16019 15270 16044 16046
spec 10598 6926 10599
subst 16000 16020 16001 16047 16048
subst 16000 16001 15555 16018 16049
refl 15997
law 16051
subst 15999 15992 15555 16050 16052
+ 1 15994
= 15995 16054
refl 15993
law 16056
subst 16055 14887 15020 15122 16057
subst 15996 15997 15986 16053 16058
* 8249 8
+ 8588 10596
= 16060 16061
* 8252 8
* 8252 5
+ 16064 8539
= 16063 16065
all 16066
spec 74 10594 3010
spec 16067 1 16068
spec 16062 6926 16069
subst 15985 15993 15986 16059 16070
subst 15985 15986 15556 15991 16071
refl 15982
law 16073
subst 15984 15977 15556 16072 16074
+ 1 15979
= 15980 16076
refl 15978
law 16078
subst 16077 15472 15414 15506 16079
subst 15981 15982 15965 16075 16080
spec 15134 15471 15135
subst 15964 15978 15965 16081 16082
subst 15964 15965 15558 15976 16083
* 15089 13010
* 8583 1120
= 16086 15132
refl 16085
law 16088
subst 16087 13010 15471 15531 16089
* 1 1120
= 13632 16091
refl 13011
law 16093
subst 16092 1120 15089 15161 16094
subst 15961 16085 15962 16090 16095
subst 15961 15962 15558 16084 16096
refl 13012
law 16098
subst 15960 13011 15558 16097 16099
subst 13634 15952 15560 15958 16100
subst 13634 15560 14382 15951 16101
subst 13634 14382 13641 15553 16102
subst 13634 13641 8213 14354 16103
mp 13013 13631 16104
mp 13009 3010 16105
intro 16106
gen 16107
mp 8085 8086 16108
intro 16109
dne 16110
mp 12977 3010 16111
intro 16112
gen 16113
mp 8085 8086 16114
intro 16115
dne 16116
mp 12944 3010 16117
intro 16118
gen 16119
mp 8085 8086 16120
intro 16121
dne 16122
intro 16123
intro 16124
intro 16125
gen 16126
gen 16127
gen 16128
gen 16129
gen 16130
mp 1875 12919 16131
intro 16132
imp 262 1545
= 2 17
imp 16135 89
all 16136
imp 16137 89
= 1547 446
imp 1461 1605
imp 16140 89
imp 16141 89
imp 16139 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16138 16156
imp 16157 89
imp 16134 16158
imp 16159 89
* 55 51
= 16161 1
+ 0 5
= 16163 5
+ 0 17
= 16165 17
= 16161 5
= 740 0
imp 16168 89
all 16169
imp 16170 89
imp 16171 1545
= 1547 590
imp 1214 1605
imp 16174 89
imp 16175 89
imp 16173 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 6395 16190
imp 16191 89
imp 16172 16192
imp 16193 89
imp 16167 16194
imp 978 16195
imp 312 16196
imp 1016 16197
imp 16166 16198
= 1547 112
= 637 0
imp 16201 89
all 16202
imp 16203 89
imp 16204 1545
= 2 127
imp 16206 89
all 16207
imp 16208 89
= 1547 597
imp 1348 1605
imp 16211 89
imp 16212 89
imp 16210 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 16209 16227
imp 16228 89
imp 16205 16229
imp 16230 89
imp 1598 16231
imp 1146 16232
imp 1596 16233
imp 12677 16234
imp 16200 16235
all 16236
+ 0 127
= 16238 127
= 1046 0
imp 16240 89
all 16241
imp 16242 89
imp 16243 1545
= 2 446
imp 16245 89
all 16246
imp 16247 89
= 1547 765
imp 1675 1605
imp 16250 89
imp 16251 89
imp 16249 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 16248 16266
imp 16267 89
imp 16244 16268
imp 16269 89
imp 1598 16270
imp 8163 16271
imp 1596 16272
imp 1572 16273
imp 16239 16274
all 16275
all 16276
= 2352 0
imp 16278 89
all 16279
imp 16280 89
imp 16281 1545
= 2 590
imp 16283 89
all 16284
imp 16285 89
= 1547 798
imp 2388 1605
imp 16288 89
imp 16289 89
imp 16287 16290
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
imp 16301 89
all 16302
imp 16303 89
imp 16286 16304
imp 16305 89
imp 16282 16306
imp 16307 89
imp 1598 16308
imp 1146 16309
imp 1596 16310
imp 1461 16311
imp 16139 16312
all 16313
all 16314
all 16315
= 1023 0
imp 16317 89
all 16318
imp 16319 89
imp 16320 1028
= 2 597
imp 16322 89
all 16323
imp 16324 89
= 1547 1036
imp 1596 1152
imp 16327 89
imp 16328 89
imp 1075 16329
imp 16330 89
imp 16331 89
imp 16326 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 16325 16346
imp 16347 89
imp 16321 16348
imp 16349 89
imp 1251 16350
imp 1146 16351
imp 1596 16352
imp 1214 16353
imp 16173 16354
all 16355
all 16356
all 16357
all 16358
spec 12888 0 12889
spec 16359 51 16360
spec 16316 5 16361
spec 16277 1 16362
spec 16237 51 16363
spec 16199 1 16364
spec 3 5 3010
mp 16164 16365 16366
mp 847 16367 3010
mp 312 16368 3010
mp 847 16369 3010
* 244 51
= 16371 1
= 16371 52
refl 16161
law 16374
subst 16373 55 1 15520 16375
subst 16372 52 1 12904 16376
mp 16162 16370 16377
mp 16160 3010 16378
intro 16379
gen 16380
mp 891 12608 16381
intro 16382
dne 16383
gen 16384
mp 1627 16133 16385
intro 16386
spec 181 590 3010
imp 5904 5075
imp 2764 16389
= 2904 17
imp 16391 89
all 16392
imp 16393 89
= 2904 5
imp 16395 89
all 16396
imp 16397 89
imp 108 16398
imp 16394 16399
all 16400
spec 125 848 3010
spec 16401 446 16402
spec 16390 590 16403
mp 1027 16404 3010
spec 1032 112 3010
mp 1178 16406 3010
intro 16407
mp 1034 16405 16408
mp 12811 16388 16409
intro 16410
dne 16411
intro 16412
mp 1029 3010 16413
+ 765 590
= 16415 798
imp 9114 2599
imp 16417 89
imp 16418 89
imp 2596 16419
imp 16420 89
imp 16421 89
imp 2388 16422
imp 16423 89
imp 16424 89
imp 16416 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
spec 1170 112 3010
+ 597 446
= 16438 765
= 1023 1650
imp 16440 89
all 16441
imp 16442 89
+ 1655 597
= 17 16444
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 16443 16449
imp 16450 89
imp 16451 89
imp 1647 16452
imp 16453 89
imp 16454 89
imp 258 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 13937 89
imp 8083 16464
imp 16465 89
imp 16466 89
imp 1699 16467
imp 16468 89
imp 16469 89
imp 16463 16470
imp 16471 89
imp 16472 89
imp 16439 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
spec 16434 17 3010
= 11816 597
= 2352 1323
imp 16484 89
all 16485
imp 16486 89
+ 1328 590
= 17 16488
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 16487 16493
imp 16494 89
imp 16495 89
imp 1320 16496
imp 16497 89
imp 16498 89
imp 258 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 13904 89
imp 8163 16508
imp 16509 89
imp 16510 89
imp 1214 16511
imp 16512 89
imp 16513 89
imp 16507 16514
imp 16515 89
imp 16516 89
imp 16483 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
spec 16479 5 3010
spec 16520 1 3010
mp 1178 3010 3010
mp 1214 3010 3010
mp 1249 3010 3010
mp 1146 3010 3010
mp 1251 16528 3010
intro 16529
mp 1271 16527 16530
intro 16531
mp 1274 16526 16532
intro 16533
mp 1277 16525 16534
intro 16535
mp 1280 16524 16536
intro 16537
mp 16522 16523 16538
intro 16539
mp 16481 16482 16540
intro 16541
mp 16436 16437 16542
intro 16543
intro 16544
mp 1173 16414 16545
intro 16546
intro 16547
intro 16548
intro 16549
intro 16550
intro 16551
gen 16552
gen 16553
gen 16554
gen 16555
gen 16556
gen 16557
gen 16558
mp 1540 16387 16559
intro 16560
mp 1435 3010 11283
spec 181 5 3010
imp 108 5159
imp 1267 16564
imp 108 6714
imp 11524 16566
all 16567
spec 125 6 3010
spec 16568 1 16569
spec 16565 5 16570
mp 186 16571 3010
mp 204 16572 3010
mp 12612 16563 16573
intro 16574
dne 16575
intro 16576
mp 1522 16562 16577
intro 16578
intro 16579
gen 16580
gen 16581
mp 1528 16561 16582
intro 16583
= 127 112
= 446 127
= 590 446
* 590 193
* 446 193
= 16588 16589
* 597 193
= 16591 16588
= 597 590
imp 16592 16593
* 765 193
= 16595 221
= 765 5
imp 16596 16597
all 16598
spec 229 590 3010
spec 16599 446 16600
spec 16594 1 16601
= 8428 8264
* 597 430
= 16604 1
* 446 69
= 127 1
* 69 446
* 430 590
= 16609 1
* 590 430
= 1 16611
= 16611 1
= 16611 8264
refl 16606
law 16615
subst 16614 69 8229 8439 16616
subst 16613 8235 8220 8418 16617
subst 16612 16606 8220 16618 16616
= 16609 8279
refl 16608
law 16621
subst 16620 69 8229 8439 16622
subst 16610 8513 8220 8563 16623
subst 16610 8220 16606 16619 16624
= 1 16609
* 335 590
= 16627 127
imp 8083 16628
imp 9641 16629
imp 9868 16630
imp 9844 16631
imp 13934 16632
= 2597 446
imp 9114 16634
imp 1112 16635
imp 9959 16636
imp 9935 16637
imp 13968 16638
all 16639
imp 2831 9228
imp 2807 16641
imp 10061 16642
imp 14002 16643
all 16644
all 16645
imp 10072 9240
imp 10139 9315
imp 16648 89
imp 16649 89
imp 10115 16650
imp 16651 89
imp 16652 89
imp 10081 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 10079 16667
imp 16668 89
imp 16647 16669
imp 16670 89
imp 5585 9340
imp 2950 16672
imp 5561 16673
imp 16671 16674
all 16675
all 16676
all 16677
spec 10280 446 10357
spec 16678 127 16679
spec 16646 112 16680
spec 16640 17 16681
spec 16633 5 16682
mp 13900 16683 3010
mp 9759 16684 3010
mp 9641 16685 3010
mp 1348 16686 3010
mp 1495 16687 3010
subst 16626 16608 112 16688 16622
subst 16607 16608 16606 16625 16689
subst 10494 112 16606 16690 10367
= 1 8207
subst 16692 8204 10372 10501 10499
= 16604 8428
* 590 69
refl 16695
law 16696
subst 16694 69 8229 8439 16697
subst 16605 10539 10372 10680 16698
subst 16605 10372 8204 16693 16699
subst 16605 8204 16606 16691 16700
subst 16603 69 193 3010 16701
mp 16590 16602 16702
mp 16587 3010 16703
intro 16704
gen 16705
mp 8097 8176 16706
intro 16707
dne 16708
mp 16586 3010 16709
intro 16710
gen 16711
mp 8091 8092 16712
intro 16713
dne 16714
mp 16585 3010 16715
intro 16716
gen 16717
mp 8085 8086 16718
intro 16719
dne 16720
mp 12092 3010 16721
intro 16722
gen 16723
mp 8085 8086 16724
intro 16725
dne 16726
mp 37 3010 16727
intro 16728
gen 16729
mp 1310 8058 16730
intro 16731
dne 16732
mp 104 3010 16733
intro 16734
spec 10777 1 10809
mp 1305 16736 3010
mp 1427 16737 3010
subst 7026 1 0 16738 7028
subst 2247 0 1 16739 10812
mp 104 3010 16740
intro 16741
mp 8049 16735 16742
intro 16743
dne 16744
intro 16745
intro 16746
gen 16747
gen 16748
gen 16749
gen 16750
mp 1433 16584 16751
intro 16752
mp 1268 3010 3010
intro 16754
intro 16755
mp 1295 3010 16756
intro 16757
dne 16758
mp 1267 16759 3010
intro 16760
intro 16761
gen 16762
gen 16763
gen 16764
mp 1301 16753 16765
intro 16766
mp 1173 3010 3010
intro 16768
intro 16769
mp 1175 3010 16770
intro 16771
dne 16772
mp 1034 16773 16408
= 16608 112
= 16609 127
* 2230 597
= 16777 446
* 6483 765
= 16779 590
* 6521 798
= 16781 1
= 1 597
= 2904 1050
imp 16784 89
all 16785
imp 16786 89
+ 1055 798
= 17 16788
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 16787 16793
imp 16794 89
imp 16795 89
imp 1045 16796
imp 16797 89
imp 16798 89
imp 258 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
= 3494 2782
imp 16808 89
all 16809
imp 16810 89
+ 2787 1036
= 17 16812
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 16811 16817
imp 16818 89
imp 16819 89
imp 2779 16820
imp 16821 89
imp 16822 89
imp 258 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
= 740 2782
imp 16832 89
all 16833
imp 16834 89
+ 2787 112
= 17 16836
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 16835 16841
imp 16842 89
imp 16843 89
imp 2779 16844
imp 16845 89
imp 16846 89
imp 258 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 6869
imp 16831 16856
= 740 2925
imp 16858 89
all 16859
imp 16860 89
+ 2930 112
= 17 16862
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 16861 16867
imp 16868 89
imp 16869 89
imp 2922 16870
imp 16871 89
imp 16872 89
imp 258 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 104
imp 9819 16882
all 16883
spec 1020 1036 3010
spec 16884 590 16885
spec 16857 17 16886
mp 16807 16887 3010
mp 1075 16888 3010
refl 590
law 16890
subst 16783 590 17 16889 16891
* 6926 798
= 16893 112
= 2760 1087
imp 16895 89
all 16896
imp 16897 89
+ 1092 765
= 17 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16898 16904
imp 16905 89
imp 16906 89
imp 1083 16907
imp 16908 89
imp 16909 89
imp 258 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
= 740 1050
imp 16919 89
all 16920
imp 16921 89
+ 1055 112
= 17 16923
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 16922 16928
imp 16929 89
imp 16930 89
imp 1045 16931
imp 16932 89
imp 16933 89
imp 258 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 5876
imp 16807 16943
imp 16855 104
imp 5585 16945
all 16946
spec 1020 798 3010
spec 16947 446 16948
spec 16944 5 16949
mp 16918 16950 3010
mp 1112 16951 3010
refl 446
law 16953
subst 6332 446 5 16952 16954
* 70 798
= 16956 112
= 1023 1323
imp 16958 89
all 16959
imp 16960 89
+ 1328 597
= 17 16962
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
imp 16961 16967
imp 16968 89
imp 16969 89
imp 1320 16970
imp 16971 89
imp 16972 89
imp 258 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
= 2760 1650
imp 16982 89
all 16983
imp 16984 89
+ 1655 765
= 17 16986
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
imp 16985 16991
imp 16992 89
imp 16993 89
imp 1647 16994
imp 16995 89
imp 16996 89
imp 258 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 9721 6755
imp 17005 17006
imp 9665 104
imp 1112 17008
all 17009
spec 1020 597 3010
spec 17010 127 17011
spec 17007 1 17012
mp 16981 17013 3010
imp 589 297
all 17015
all 17016
s 2088
= 637 17018
imp 17019 89
all 17020
imp 17021 89
* 1 17018
+ 17023 127
= 17 17024
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 17022 17029
imp 17030 89
imp 17031 89
imp 17017 17032
imp 17033 89
imp 17034 89
imp 258 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
+ 798 597
= 1035 17044
= 5875 8475
= 127 765
imp 17046 17047
spec 6864 597 6865
spec 17048 798 17049
+ 1036 127
= 17051 1
+ 1036 765
= 1 17053
refl 17044
law 17055
subst 17054 17044 1036 3010 17056
subst 17052 1036 17044 17057 3010
mp 17045 17050 17058
subst 17043 112 597 17059 3010
mp 8134 17014 17060
subst 6303 127 1 17061 6872
subst 16957 1 127 17062 3010
subst 16894 5 446 16955 17063
subst 16782 17 590 16892 17064
intro 17065
mp 1148 3010 3010
intro 17067
intro 17068
mp 1150 3010 17069
intro 17070
dne 17071
mp 1148 17066 17072
intro 17073
intro 16528
intro 17075
mp 1150 3010 17076
intro 17077
dne 17078
mp 1146 17074 17079
intro 17080
mp 1151 3010 3010
intro 17082
intro 17083
mp 1153 3010 17084
intro 17085
dne 17086
mp 1151 17081 17087
intro 17088
mp 1112 3010 3010
intro 17090
intro 17091
mp 1153 3010 17092
intro 17093
dne 17094
mp 1112 17089 17095
intro 17096
mp 1154 3010 3010
intro 17098
intro 17099
mp 1156 3010 17100
intro 17101
dne 17102
mp 1154 17097 17103
intro 17104
mp 1075 3010 3010
intro 17106
intro 17107
mp 1156 3010 17108
intro 17109
dne 17110
mp 1075 17105 17111
intro 17112
mp 1157 3010 3010
intro 17114
intro 17115
mp 1159 3010 17116
intro 17117
dne 17118
mp 1157 17113 17119
intro 17120
mp 1037 3010 3010
intro 17122
intro 17123
mp 1159 3010 17124
intro 17125
dne 17126
mp 1037 17121 17127
intro 17128
mp 1160 17129 3010
mp 16780 3010 17130
intro 17131
gen 17132
mp 1162 3010 17133
intro 17134
dne 17135
mp 16778 3010 17136
intro 17137
gen 17138
mp 1165 3010 17139
intro 17140
dne 17141
mp 16776 3010 17142
intro 17143
gen 17144
mp 1168 3010 17145
intro 17146
dne 17147
mp 16775 3010 17148
intro 17149
gen 17150
mp 1171 16774 17151
intro 17152
dne 17153
intro 17154
intro 17155
intro 17156
intro 17157
intro 17158
gen 17159
gen 17160
gen 17161
gen 17162
gen 17163
gen 17164
gen 17165
mp 1263 16767 17166
intro 17167
= 169 1022
imp 17169 89
all 17170
imp 17171 89
imp 17172 297
all 17173
all 17174
* 1794 5
s 17176
= 637 17177
imp 17178 89
all 17179
imp 17180 89
* 1 17177
+ 17182 127
= 17 17183
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
imp 17181 17188
imp 17189 89
imp 17190 89
imp 17175 17191
imp 17192 89
imp 17193 89
imp 258 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
= 740 17177
imp 17203 89
all 17204
imp 17205 89
+ 17182 112
= 17 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17206 17212
imp 17213 89
imp 17214 89
imp 17175 17215
imp 17216 89
imp 17217 89
imp 258 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 17226 104
imp 17202 17227
all 17228
all 17229
imp 1020 17230
all 17231
imp 917 104
imp 1596 17233
all 17234
all 17235
ind 1020
spec 919 1 3010
mp 917 17238 3010
subst 7026 1 51 17239 7028
spec 919 5 3010
mp 1596 17241 3010
subst 2247 51 1 17240 17242
intro 17243
intro 17244
gen 17245
gen 17246
mp 17236 17237 17247
= 17 385
imp 17249 89
imp 1146 17250
imp 17251 89
imp 17252 89
all 17253
= 169 1222
imp 17255 89
all 17256
imp 17257 89
imp 17258 297
all 17259
all 17260
* 7483 5
s 17262
= 740 17263
imp 17264 89
all 17265
imp 17266 89
* 1 17263
+ 17268 112
= 17 17269
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17267 17274
imp 17275 89
imp 17276 89
imp 17261 17277
imp 17278 89
imp 17279 89
imp 258 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
= 5 646
imp 17289 89
imp 8163 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17288 17295
spec 988 17 3010
spec 17296 5 17297
mp 17202 17298 3010
= 17 646
imp 17300 89
imp 8163 17301
imp 17302 89
imp 17303 89
all 17304
= 637 17263
imp 17306 89
all 17307
imp 17308 89
+ 17268 127
= 17 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 17309 17315
imp 17316 89
imp 17317 89
imp 17261 17318
imp 17319 89
imp 17320 89
imp 258 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
= 169 1187
imp 17330 89
all 17331
imp 17332 89
imp 17333 297
all 17334
all 17335
* 7547 5
s 17337
= 740 17338
imp 17339 89
all 17340
imp 17341 89
* 1 17338
+ 17343 112
= 17 17344
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
imp 17342 17349
imp 17350 89
imp 17351 89
imp 17336 17352
imp 17353 89
imp 17354 89
imp 258 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
= 5 13010
imp 17364 89
imp 8083 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 17363 17370
spec 988 112 3010
spec 17371 5 17372
mp 17329 17373 3010
= 13649 1
mp 17300 3010 3010
intro 17376
intro 17377
mp 17302 3010 17378
intro 17379
dne 17380
subst 2188 17 646 17381 7068
= 13649 13010
imp 8083 2247
imp 1461 17384
imp 9114 104
imp 1372 17386
all 17387
spec 17388 5 3010
spec 17385 1 17389
= 112 643
imp 17391 89
imp 1495 17392
mp 1495 3010 3010
intro 17394
intro 17395
mp 17393 3010 17396
intro 17397
dne 17398
mp 1495 17390 17399
mp 8163 3010 3010
intro 17401
intro 17402
mp 17302 3010 17403
intro 17404
dne 17405
mp 8163 17400 17406
refl 643
law 17408
subst 17383 5 1 17407 17409
subst 17375 646 17 17382 17410
mp 17391 3010 3010
intro 17412
intro 17413
mp 17393 3010 17414
intro 17415
dne 17416
subst 16607 643 17 17411 17417
mp 12092 3010 17418
intro 17419
gen 17420
mp 17305 17374 17421
intro 17422
dne 17423
mp 37 3010 17424
intro 17425
gen 17426
mp 17254 17299 17427
intro 17428
dne 17429
intro 17430
intro 17431
gen 17432
gen 17433
intro 17434
gen 17435
mp 17232 17248 17436
mp 1021 17168 17437
intro 17438
imp 944 326
all 17440
imp 991 17441
all 17442
imp 917 326
all 17444
ind 991
spec 317 0 3010
subst 326 51 1 17240 17447
intro 17448
gen 17449
mp 17445 17446 17450
= 5 385
imp 17452 89
imp 1146 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17226 17458
spec 988 5 3010
spec 17459 1 17460
mp 944 17461 3010
subst 2207 5 979 3010 7019
= 313 643
imp 17464 89
all 17465
imp 17466 89
imp 326 17467
imp 6710 17468
spec 333 168 3010
spec 17469 1 17470
spec 317 17 3010
mp 6706 17471 17472
imp 1146 326
spec 17474 1 3010
mp 978 17475 3010
mp 326 17473 17476
subst 326 979 5 17463 17477
intro 17478
mp 980 3010 3010
intro 17480
intro 17481
mp 982 3010 17482
intro 17483
dne 17484
mp 980 17479 17485
intro 17486
mp 978 3010 3010
intro 17488
intro 17489
mp 982 3010 17490
intro 17491
dne 17492
mp 978 17487 17493
intro 17494
mp 983 17495 3010
mp 322 3010 17496
intro 17497
gen 17498
mp 985 17462 17499
intro 17500
dne 17501
intro 17502
gen 17503
intro 17504
gen 17505
mp 17443 17451 17506
mp 992 17439 17507
intro 17508
imp 17254 89
= 112 646
imp 17511 89
imp 8163 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
s 13649
= 7 17518
imp 17519 89
all 17520
imp 17521 89
* 1 17518
+ 17523 5
= 112 17524
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
imp 17522 17529
imp 17530 89
imp 17531 89
all 17532
= 446 270
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 268 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
all 17543
spec 417 5 3010
spec 17544 1 17545
spec 415 112 17546
= 127 13010
imp 17548 89
imp 8083 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
spec 17552 1 3010
= 127 251
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
imp 249 17560
imp 17561 89
= 590 270
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
imp 268 17567
imp 17568 89
= 590 289
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 287 17574
imp 17575 89
imp 17569 17576
imp 1116 17577
all 17578
all 17579
= 169 1121
imp 17581 89
all 17582
imp 17583 89
+ 1126 17
= 127 17585
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 17584 17590
imp 17591 89
imp 17592 89
imp 17580 17593
imp 17594 89
imp 17595 89
imp 17562 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
spec 8161 17 3010
s 7348
= 243 17603
imp 17604 89
all 17605
imp 17606 89
* 1 17603
+ 17608 51
= 112 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17607 17614
imp 17615 89
* 281 127
s 17617
= 280 17618
imp 17619 89
all 17620
imp 17621 89
* 1 17618
+ 17623 278
= 446 17624
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17622 17629
imp 17630 89
imp 822 17631
imp 948 17632
all 17633
all 17634
imp 17635 17532
imp 17636 89
imp 17637 89
imp 17616 17638
imp 17639 89
spec 17599 5 3010
mp 17616 3010 3010
= 7 462
imp 17643 89
all 17644
imp 17645 89
* 1 462
+ 17647 5
= 590 17648
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 17646 17653
imp 17654 89
+ 17018 1
* 11297 446
s 17657
= 17656 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 2088
= 590 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
imp 17655 17671
imp 7622 17672
* 281 590
s 17674
= 280 17675
imp 17676 89
all 17677
imp 17678 89
* 1 17675
+ 17680 278
= 597 17681
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 17679 17686
imp 17687 89
imp 606 17688
imp 17333 17689
all 17690
spec 17691 5 3010
spec 17673 1 17692
= 2755 1022
imp 17694 89
all 17695
imp 17696 89
= 5535 5
imp 17698 89
all 17699
imp 17700 89
imp 17701 5159
imp 6547 17702
spec 16568 590 16569
spec 17703 848 17704
mp 948 17705 3010
spec 102 590 3010
mp 17697 17706 17707
mp 17172 17693 17708
mp 822 17709 3010
intro 17710
intro 17711
gen 17712
gen 17713
mp 17635 3010 17714
mp 17531 17715 3010
intro 17716
mp 17637 17642 17717
intro 17718
mp 17640 17641 17719
intro 17720
mp 17601 17602 17721
intro 17722
mp 8163 3010 17723
+ 953 1
* 1794 17
s 17726
= 17725 17727
imp 17728 89
all 17729
imp 17730 89
* 1 17727
+ 17732 952
= 112 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17731 17738
imp 17739 89
= 637 17727
imp 17741 89
all 17742
imp 17743 89
+ 17732 127
= 112 17745
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
imp 17744 17750
imp 17751 89
* 7483 112
s 17753
= 1046 17754
imp 17755 89
all 17756
imp 17757 89
* 1 17754
+ 17759 446
= 127 17760
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17758 17765
imp 17766 89
= 7 17754
imp 17768 89
all 17769
imp 17770 89
+ 17759 5
= 127 17772
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 17771 17777
imp 17778 89
imp 17779 16607
imp 17767 17780
* 7547 127
s 17782
= 169 17783
imp 17784 89
all 17785
imp 17786 89
* 1 17783
+ 17788 17
= 446 17789
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 17787 17794
imp 17795 89
= 7 17783
imp 17797 89
all 17798
imp 17799 89
+ 17788 5
= 446 17801
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
imp 17800 17806
imp 17807 89
imp 17808 104
imp 17796 17809
all 17810
= 169 462
imp 17812 89
all 17813
imp 17814 89
+ 17647 17
= 590 17816
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
imp 17815 17821
imp 17822 89
imp 17655 104
imp 17823 17824
all 17825
all 17826
= 597 540
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
imp 538 17832
imp 17833 89
= 597 692
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
imp 691 17839
imp 17840 89
imp 17841 104
imp 17834 17842
all 17843
all 17844
all 17845
spec 705 17 3010
spec 17846 5 17847
spec 17827 636 17848
spec 17811 112 17849
spec 17781 646 17850
mp 17752 17851 3010
= 2352 848
imp 17853 89
all 17854
imp 17855 89
s 13652
= 7 17857
imp 17858 89
all 17859
imp 17860 89
* 1 17857
+ 17862 5
= 127 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17861 17868
imp 17869 89
+ 1121 1
= 17871 17754
imp 17872 89
all 17873
imp 17874 89
+ 17759 1120
= 127 17876
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 17875 17881
imp 17882 89
imp 17870 17883
imp 17856 17884
imp 17172 17632
all 17886
spec 17887 127 3010
spec 17885 1 17888
mp 5224 17889 5268
mp 17531 17890 3010
mp 17740 17852 17891
mp 17511 17724 17892
intro 17893
mp 17514 17555 17894
intro 17895
mp 17554 3010 17896
intro 17897
gen 17898
mp 17533 17547 17899
intro 17900
dne 17901
intro 17902
mp 932 3010 3010
intro 17904
intro 17905
mp 934 3010 17906
intro 17907
dne 17908
mp 932 17903 17909
intro 17910
mp 855 3010 3010
intro 17912
intro 17913
mp 934 3010 17914
intro 17915
dne 17916
mp 855 17911 17917
intro 17918
mp 935 3010 3010
intro 17920
intro 17921
mp 937 3010 17922
intro 17923
dne 17924
mp 935 17919 17925
intro 17926
mp 258 3010 3010
intro 17928
intro 17929
mp 937 3010 17930
intro 17931
dne 17932
mp 258 17927 17933
intro 17934
mp 938 17935 3010
mp 17517 3010 17936
intro 17937
gen 17938
mp 940 3010 17939
intro 17940
dne 17941
mp 17510 3010 17942
intro 17943
gen 17944
mp 943 3010 17945
intro 17946
dne 17947
intro 17948
gen 17949
gen 17950
mp 989 17509 17951
intro 17952
= 5 51
= 17 51
= 637 17603
imp 17956 89
all 17957
imp 17958 89
+ 17608 127
= 112 17960
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 17959 17965
imp 17966 89
= 7 17603
imp 17968 89
all 17969
imp 17970 89
+ 17608 5
= 112 17972
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 17971 17977
imp 17978 89
imp 17979 6489
imp 17967 17980
s 6113
= 169 17982
imp 17983 89
all 17984
imp 17985 89
* 1 17982
+ 17987 17
= 127 17988
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
imp 17986 17993
imp 17994 89
= 7 17982
imp 17996 89
all 17997
imp 17998 89
+ 17987 5
= 127 18000
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 17999 18005
imp 18006 89
imp 18007 104
imp 17995 18008
all 18009
= 590 540
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 538 18015
imp 18016 89
= 590 692
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
imp 691 18022
imp 18023 89
imp 18024 104
imp 18017 18025
all 18026
all 18027
all 18028
spec 705 5 3010
spec 18029 1 18030
spec 703 0 18031
spec 18010 17 18032
spec 17981 51 18033
mp 905 18034 3010
mp 258 18035 3010
intro 18036
mp 905 3010 3010
intro 18038
intro 18039
mp 907 3010 18040
intro 18041
dne 18042
mp 905 18037 18043
intro 18044
mp 300 3010 3010
intro 18046
intro 18047
mp 907 3010 18048
intro 18049
dne 18050
mp 300 18045 18051
intro 18052
mp 908 3010 3010
intro 18054
intro 18055
mp 910 3010 18056
intro 18057
dne 18058
mp 908 18053 18059
intro 18060
mp 910 3010 17930
intro 18062
dne 18063
mp 258 18061 18064
intro 18065
mp 911 18066 3010
mp 17955 3010 18067
intro 18068
gen 18069
mp 913 3010 18070
intro 18071
dne 18072
mp 17954 3010 18073
intro 18074
gen 18075
mp 916 3010 18076
intro 18077
dne 18078
intro 18079
gen 18080
mp 920 17953 18081
intro 18082
imp 944 89
all 18084
imp 18085 89
imp 892 18086
all 18087
imp 917 89
all 18089
imp 18090 89
ind 892
spec 18089 51 3010
mp 312 18093 3010
intro 18094
mp 18091 18092 18095
imp 17226 89
all 18097
imp 18098 89
spec 18097 58 3010
s 7448
+ 18101 1
= 18102 17177
imp 18103 89
all 18104
imp 18105 89
+ 17182 7448
= 17 18107
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 18106 18112
imp 18113 89
imp 18114 89
imp 17175 18115
imp 18116 89
imp 18117 89
imp 258 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 978 18126
spec 888 5 3010
spec 18127 1 18128
mp 847 18129 3010
mp 886 18100 18130
intro 18131
mp 18099 3010 18132
intro 18133
gen 18134
mp 891 3010 18135
intro 18136
dne 18137
intro 18138
gen 18139
mp 18088 18096 18140
mp 893 18083 18141
intro 18142
* 638 127
s 18144
+ 18145 1
= 18146 17177
imp 18147 89
all 18148
imp 18149 89
+ 17182 18144
= 17 18151
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 18150 18156
imp 18157 89
imp 18158 89
imp 17175 18159
imp 18160 89
imp 18161 89
imp 258 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
* 848 446
s 18171
+ 18172 1
= 18173 17263
imp 18174 89
all 18175
imp 18176 89
+ 17268 18171
= 17 18178
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
imp 18177 18183
imp 18184 89
imp 18185 89
imp 17261 18186
imp 18187 89
imp 18188 89
imp 258 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
= 7 459
imp 18198 89
all 18199
imp 18200 89
* 1 459
+ 18202 5
= 590 18203
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 18201 18208
imp 18209 89
imp 18210 277
imp 17258 18211
all 18212
all 18213
imp 18214 89
imp 18185 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 606 277
imp 17333 18223
all 18224
all 18225
imp 18226 89
imp 17351 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
* 380 17
= 798 767
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 764 18241
imp 18242 89
imp 18243 277
imp 758 18244
all 18245
all 18246
imp 18247 89
imp 754 18248
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
all 18256
all 18257
spec 790 5 3010
spec 18258 1 18259
spec 788 380 18260
spec 18235 18236 18261
* 1022 590
s 18263
+ 18264 1
= 18265 17338
imp 18266 89
all 18267
imp 18268 89
+ 17343 18263
= 17 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18269 18275
imp 18276 89
imp 18277 89
imp 17336 18278
imp 18279 89
imp 18280 89
imp 258 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
* 1222 597
s 18290
+ 18291 1
= 18292 11998
imp 18293 89
all 18294
imp 18295 89
+ 12003 18290
= 17 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 18296 18302
imp 18303 89
imp 18304 89
imp 11996 18305
imp 18306 89
imp 18307 89
imp 258 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
= 112 251
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 249 18321
imp 18322 89
= 446 289
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 287 18328
imp 18329 89
imp 17540 18330
imp 17333 18331
all 18332
all 18333
= 112 18270
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
imp 18269 18339
imp 18340 89
imp 18341 89
imp 18334 18342
imp 18343 89
imp 18344 89
imp 18323 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
spec 18314 5 3010
spec 18348 1 3010
= 243 17982
imp 18353 89
all 18354
imp 18355 89
+ 17987 51
= 127 18357
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 18356 18362
imp 18363 89
= 313 1022
imp 18365 89
all 18366
imp 18367 89
s 6115
= 7 18369
imp 18370 89
all 18371
imp 18372 89
* 1 18369
+ 18374 5
= 446 18375
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
imp 18373 18380
imp 18381 89
imp 18382 17979
imp 18368 18383
spec 18213 0 3010
spec 18384 51 18385
spec 317 446 3010
mp 5232 18386 18387
mp 18364 18388 3010
mp 258 3010 18389
= 5 597
imp 18391 89
* 281 446
s 18393
= 280 18394
imp 18395 89
all 18396
imp 18397 89
* 1 18394
+ 18399 278
= 590 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18398 18405
imp 18406 89
= 11979 1222
imp 18408 89
all 18409
imp 18410 89
= 11298 1187
imp 18412 89
all 18413
imp 18414 89
* 11297 590
s 18416
= 7 18417
imp 18418 89
all 18419
imp 18420 89
* 1 18417
+ 18422 5
= 597 18423
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 18421 18428
imp 18429 89
* 11297 127
s 18431
= 7 18432
imp 18433 89
all 18434
imp 18435 89
* 1 18432
+ 18437 5
= 446 18438
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 18436 18443
imp 18444 89
imp 18430 18445
imp 18415 18446
imp 774 18210
imp 11993 18448
all 18449
spec 18450 6 3010
spec 18447 58 18451
= 11298 6
imp 18453 89
all 18454
imp 18455 89
imp 5159 18456
spec 175 6 3010
spec 18457 597 18458
mp 1116 18459 3010
mp 18411 18452 18460
* 380 590
s 18462
= 7 18463
imp 18464 89
all 18465
imp 18466 89
* 1 18463
+ 18468 5
= 597 18469
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
imp 18467 18474
imp 18475 89
= 17656 18417
imp 18477 89
all 18478
imp 18479 89
+ 18422 2088
= 597 18481
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
imp 18480 18486
imp 18487 89
imp 18476 18488
imp 6574 18489
* 281 597
s 18491
= 280 18492
imp 18493 89
all 18494
imp 18495 89
* 1 18492
+ 18497 278
= 765 18498
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
imp 18496 18503
imp 18504 89
imp 774 18505
imp 1218 18506
all 18507
spec 18508 5 3010
spec 18490 1 18509
mp 1116 18510 3010
all 18450
imp 1917 808
all 18513
all 18514
= 740 1187
imp 18516 89
all 18517
imp 18518 89
imp 699 18476
imp 18519 18520
imp 18515 18521
* 168 798
s 18523
= 7 18524
imp 18525 89
all 18526
imp 18527 89
* 1 18524
+ 18529 5
= 1036 18530
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
imp 18528 18535
imp 18536 89
imp 18537 774
imp 1738 18538
all 18539
all 18540
imp 18210 774
imp 11993 18542
imp 18541 18543
all 18544
* 168 1036
s 18546
= 7 18547
imp 18548 89
all 18549
imp 18550 89
* 1 18547
+ 18552 5
= 1179 18553
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 18551 18558
imp 18559 89
imp 18560 807
imp 589 18561
all 18562
all 18563
imp 606 807
imp 815 18565
imp 18564 18566
all 18567
all 18568
* 168 1179
s 18570
= 7 18571
imp 18572 89
all 18573
imp 18574 89
* 1 18571
+ 18576 5
= 1084 18577
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 18575 18582
imp 18583 89
= 1036 599
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 596 18589
imp 18590 89
imp 18584 18591
imp 589 18592
all 18593
all 18594
= 765 718
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
imp 716 18600
imp 18601 89
imp 18602 18537
imp 815 18603
imp 18595 18604
all 18605
all 18606
all 18607
* 168 1084
s 18609
= 7 18610
imp 18611 89
all 18612
imp 18613 89
* 1 18610
+ 18615 5
= 1047 18616
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
imp 18614 18621
imp 18622 89
imp 18623 606
imp 589 18624
all 18625
all 18626
imp 822 18560
imp 815 18628
imp 18627 18629
all 18630
all 18631
all 18632
all 18633
= 1076 800
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
imp 797 18639
imp 18640 89
imp 18641 606
imp 589 18642
all 18643
all 18644
= 1084 599
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
imp 596 18650
imp 18651 89
imp 822 18652
imp 815 18653
imp 18645 18654
all 18655
all 18656
all 18657
all 18658
all 18659
spec 831 446 3010
spec 18660 127 18661
spec 18634 112 18662
spec 18608 17 18663
spec 18569 1022 18664
spec 18545 5 18665
spec 18522 1 18666
mp 18512 18667 3010
mp 17258 18668 3010
mp 277 18669 3010
mp 18210 18511 18670
mp 18407 18461 18671
intro 18672
imp 2248 5159
imp 121 18674
spec 210 5 3010
spec 18675 597 18676
= 740 6
imp 18678 89
all 18679
imp 18680 89
imp 18681 121
spec 349 5 3010
spec 18682 597 18683
mp 17258 18684 3010
mp 4154 18677 18685
mp 18392 18686 3010
mp 1116 18673 18687
mp 296 3010 18688
intro 18689
* 6 17
s 18691
+ 18692 1
s 6
* 18694 127
s 18695
= 18693 18696
imp 18697 89
all 18698
imp 18699 89
* 1 18696
+ 18701 18691
= 446 18702
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
imp 18700 18707
imp 18708 89
subst 2207 5 597 3010 7019
+ 1189 1
* 1921 127
s 18712
= 18711 18713
imp 18714 89
all 18715
imp 18716 89
* 1 18713
+ 18718 1188
= 446 18719
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
imp 18717 18724
imp 18725 89
= 7 13014
imp 18727 89
all 18728
imp 18729 89
* 1 13014
+ 18731 5
= 127 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18730 18737
imp 18738 89
= 1023 13014
imp 18740 89
all 18741
imp 18742 89
+ 18731 597
= 127 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18743 18749
imp 18750 89
= 2760 13040
imp 18752 89
all 18753
imp 18754 89
* 1 13040
+ 18756 765
= 446 18757
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
imp 18755 18762
imp 18763 89
= 7 13040
imp 18765 89
all 18766
imp 18767 89
+ 18756 5
= 446 18769
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
imp 18768 18774
imp 18775 89
imp 18776 6869
imp 18764 18777
= 169 8689
imp 18779 89
all 18780
imp 18781 89
* 1 8689
+ 18783 17
= 590 18784
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
imp 18782 18789
imp 18790 89
= 7 8689
imp 18792 89
all 18793
imp 18794 89
+ 18783 5
= 590 18796
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
imp 18795 18801
imp 18802 89
imp 18803 104
imp 18791 18804
all 18805
= 169 18463
imp 18807 89
all 18808
imp 18809 89
+ 18468 17
= 597 18811
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 18810 18816
imp 18817 89
imp 18476 104
imp 18818 18819
all 18820
all 18821
= 765 540
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 538 18827
imp 18828 89
= 765 692
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 691 18834
imp 18835 89
imp 18836 104
imp 18829 18837
all 18838
all 18839
all 18840
spec 705 112 3010
spec 18841 17 18842
spec 18822 597 18843
spec 18806 590 18844
spec 18778 1 18845
* 1222 446
s 18847
= 1023 18848
imp 18849 89
all 18850
imp 18851 89
* 1 18848
+ 18853 597
= 590 18854
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
imp 18852 18859
imp 18860 89
= 2760 1222
imp 18862 89
all 18863
imp 18864 89
= 2904 1187
imp 18866 89
all 18867
imp 18868 89
* 1187 590
s 18870
= 7 18871
imp 18872 89
all 18873
imp 18874 89
* 1 18871
+ 18876 5
= 597 18877
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
imp 18875 18882
imp 18883 89
imp 18884 18776
imp 18869 18885
spec 18450 597 3010
spec 18886 590 18887
spec 92 1022 3010
mp 18865 18888 18889
mp 18861 18890 3010
mp 18751 18846 18891
= 169 503
imp 18893 89
all 18894
imp 18895 89
* 1 503
+ 18897 17
= 446 18898
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18896 18903
imp 18904 89
subst 18905 5 597 3010 3010
mp 18739 18892 18906
subst 18726 590 1 18907 3010
subst 18709 597 5 18710 18908
mp 296 3010 18909
intro 18910
mp 18392 18690 18911
intro 18912
dne 18913
intro 18914
intro 18915
gen 18916
gen 18917
mp 17261 3010 18918
mp 18185 18919 3010
intro 18920
mp 18188 18390 18921
intro 18922
mp 18191 18352 18923
intro 18924
mp 18350 18351 18925
intro 18926
intro 18927
mp 18214 3010 3010
intro 18929
intro 18930
mp 18216 3010 18931
intro 18932
dne 18933
mp 18214 18928 18934
intro 18935
mp 18185 3010 3010
intro 18937
intro 18938
mp 18216 3010 18939
intro 18940
dne 18941
mp 18185 18936 18942
intro 18943
mp 18217 18944 3010
mp 18316 3010 18945
intro 18946
gen 18947
mp 18219 3010 18948
intro 18949
dne 18950
mp 18289 3010 18951
intro 18952
gen 18953
mp 18222 18262 18954
intro 18955
dne 18956
intro 18957
mp 754 3010 3010
intro 18959
intro 18960
mp 837 3010 18961
intro 18962
dne 18963
mp 754 18958 18964
intro 18965
mp 835 3010 3010
intro 18967
intro 18968
mp 837 3010 18969
intro 18970
dne 18971
mp 835 18966 18972
intro 18973
mp 838 3010 3010
intro 18975
intro 18976
mp 840 3010 18977
intro 18978
dne 18979
mp 838 18974 18980
intro 18981
mp 840 3010 17930
intro 18983
dne 18984
mp 258 18982 18985
intro 18986
mp 841 18987 3010
mp 18197 3010 18988
intro 18989
gen 18990
mp 843 3010 18991
intro 18992
dne 18993
mp 18170 3010 18994
intro 18995
gen 18996
mp 846 3010 18997
intro 18998
dne 18999
intro 19000
gen 19001
gen 19002
mp 889 18143 19003
intro 19004
* 380 597
s 19006
= 7 19007
imp 19008 89
all 19009
imp 19010 89
* 1 19007
+ 19012 5
= 765 19013
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
imp 19011 19018
imp 19019 89
imp 19020 89
all 19021
imp 807 89
all 19023
imp 19024 89
= 1036 270
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
imp 268 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
all 19035
spec 417 590 3010
spec 19036 446 19037
spec 19025 5 19038
= 169 19007
imp 19040 89
all 19041
imp 19042 89
+ 19012 17
= 765 19044
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
imp 19043 19049
imp 19050 89
* 636 765
s 19052
= 7 19053
imp 19054 89
all 19055
imp 19056 89
* 1 19053
+ 19058 5
= 798 19059
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 19057 19064
imp 19065 89
* 636 590
s 19067
= 169 19068
imp 19069 89
all 19070
imp 19071 89
* 1 19068
+ 19073 17
= 597 19074
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
imp 19072 19079
imp 19080 89
= 7 19068
imp 19082 89
all 19083
imp 19084 89
+ 19073 5
= 597 19086
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
imp 19085 19091
imp 19092 89
imp 19093 104
imp 19081 19094
* 638 597
s 19096
= 169 19097
imp 19098 89
all 19099
imp 19100 89
* 1 19097
+ 19102 17
= 765 19103
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 19101 19108
imp 19109 89
= 7 19097
imp 19111 89
all 19112
imp 19113 89
+ 19102 5
= 765 19115
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
imp 19114 19120
imp 19121 89
imp 19122 104
imp 19110 19123
all 19124
* 380 765
s 19126
= 169 19127
imp 19128 89
all 19129
imp 19130 89
* 1 19127
+ 19132 17
= 798 19133
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 19131 19138
imp 19139 89
= 7 19127
imp 19141 89
all 19142
imp 19143 89
+ 19132 5
= 798 19145
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
imp 19144 19150
imp 19151 89
imp 19152 104
imp 19140 19153
all 19154
all 19155
= 1036 540
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 538 19161
imp 19162 89
= 1036 692
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 691 19168
imp 19169 89
imp 19170 104
imp 19163 19171
all 19172
all 19173
all 19174
spec 705 446 3010
spec 19175 127 19176
spec 19156 17 19177
spec 19125 1 19178
spec 19095 5 19179
imp 19066 19093
imp 1732 19181
imp 758 18538
all 19183
spec 19184 17 3010
spec 19182 1 19185
mp 1911 19186 3010
mp 19020 19187 3010
mp 17655 19180 19188
mp 17823 19189 3010
subst 19066 1 5 19190 3010
mp 19051 3010 19191
intro 19192
gen 19193
mp 19022 19039 19194
intro 19195
dne 19196
intro 19197
intro 19198
intro 19199
gen 19200
gen 19201
gen 19202
gen 19203
gen 19204
gen 19205
gen 19206
mp 832 19005 19207
intro 19208
imp 445 365
imp 326 19210
all 19211
= 2347 5
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 19212 19217
imp 19218 89
imp 19219 89
imp 326 19220
imp 19221 89
imp 19222 89
all 19223
= 4075 5
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 368 19229
imp 19230 89
imp 19231 89
imp 326 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
spec 378 113 3010
spec 19237 5 19238
imp 807 277
imp 948 19240
all 19241
all 19242
imp 19243 89
imp 1004 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 774 725
imp 758 19253
all 19254
all 19255
imp 19256 89
all 19257
imp 8054 365
imp 326 19259
all 19260
imp 807 725
imp 948 19262
all 19263
all 19264
imp 19265 89
all 19266
imp 19267 89
imp 4196 19268
imp 19261 19269
imp 326 19270
imp 18537 725
imp 589 19272
all 19273
all 19274
imp 19275 89
all 19276
imp 19277 89
imp 5904 19278
imp 368 19279
imp 326 19280
all 19281
= 1179 599
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 596 19287
imp 19288 89
imp 19289 725
imp 589 19290
all 19291
all 19292
imp 19293 89
all 19294
imp 19295 89
imp 17701 19296
imp 368 19297
imp 326 19298
all 19299
all 19300
spec 738 127 3010
spec 19301 112 19302
spec 19282 17 19303
spec 19271 1 19304
mp 326 19305 3010
mp 19212 19306 3010
= 2155 2346
imp 19308 89
all 19309
imp 19310 89
= 1030 1312
imp 19312 89
all 19313
imp 19314 89
imp 19228 4196
imp 19315 19316
spec 5907 4180 5909
spec 19317 1 19318
= 4180 4180
spec 19309 5 3010
refl 4180
law 19322
mp 19320 19321 19323
intro 19324
mp 19311 19319 19325
mp 19216 19326 3010
mp 3034 19307 19327
imp 18537 277
imp 1116 19329
all 19330
all 19331
imp 19332 89
imp 12665 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
= 637 18101
imp 19342 89
all 19343
imp 19344 89
* 1 18101
+ 19346 127
= 5 19347
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 19345 19352
imp 19353 89
= 127 18203
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
imp 18201 19359
imp 19360 89
= 112 18203
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
imp 18201 19366
imp 19367 89
imp 19361 19368
imp 948 19369
all 19370
all 19371
imp 19372 89
imp 19354 19373
imp 19374 89
imp 19375 89
all 19376
imp 8054 494
imp 326 19378
all 19379
imp 4034 575
imp 326 19381
all 19382
s 8088
= 169 19384
imp 19385 89
all 19386
imp 19387 89
* 1 19384
+ 19389 17
= 5 19390
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 19388 19395
imp 19396 89
= 446 599
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 596 19402
imp 19403 89
imp 19404 613
imp 1116 19405
all 19406
all 19407
imp 19408 89
imp 19397 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 361 19414
imp 19383 19415
imp 571 19416
imp 361 450
imp 326 19418
all 19419
= 5 17816
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
imp 17815 19425
imp 19426 89
= 590 767
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 764 19432
imp 19433 89
= 112 767
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
imp 764 19439
imp 19440 89
imp 19434 19441
imp 589 19442
all 19443
all 19444
imp 19445 89
imp 19427 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 445 19451
imp 19420 19452
imp 441 19453
all 19454
spec 629 1 3010
spec 628 5 19456
spec 19455 112 19457
spec 19417 17 19458
mp 322 19459 3010
mp 19380 19460 3010
= 4075 17
imp 19462 89
all 19463
imp 19464 89
= 113 1312
imp 19466 89
all 19467
imp 19468 89
= 128 4207
imp 19470 89
all 19471
imp 19472 89
imp 4311 710
imp 19473 19474
all 4188
spec 125 17 3010
spec 19476 2346 19477
spec 19475 5 19478
= 4334 2346
spec 19467 446 3010
spec 4429 446 4430
mp 19480 19481 19482
intro 19483
mp 19469 19479 19484
mp 19465 19485 3010
mp 117 19461 19486
= 2352 1470
imp 19488 89
all 19489
imp 19490 89
+ 1475 590
= 17 19492
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
imp 19491 19497
imp 19498 89
imp 18560 277
imp 1465 19500
all 19501
all 19502
imp 19503 89
imp 19499 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
spec 19510 1 3010
imp 807 19368
imp 948 19514
all 19515
all 19516
imp 19517 89
imp 19354 19518
imp 19519 89
spec 19336 17 3010
mp 19354 3010 3010
= 446 18469
imp 19523 89
all 19524
imp 19525 89
imp 19526 89
imp 18467 19527
imp 19528 89
= 127 18469
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
imp 18467 19534
imp 19535 89
imp 19529 19536
imp 6547 19537
= 446 767
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 764 19543
imp 19544 89
imp 19434 19545
imp 1465 19546
all 19547
spec 19548 5 3010
spec 19538 1 19549
mp 948 19550 3010
* 380 798
s 19552
= 7 19553
imp 19554 89
all 19555
imp 19556 89
* 1 19553
+ 19558 5
= 1036 19559
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
imp 19557 19564
imp 19565 89
imp 19566 19529
imp 6547 19567
imp 18560 19434
imp 1465 19569
all 19570
spec 19571 5 3010
spec 19568 1 19572
mp 948 19573 3010
mp 807 19574 3010
mp 19361 19551 19575
intro 19576
intro 19577
gen 19578
gen 19579
mp 19517 19522 19580
intro 19581
mp 19520 19521 19582
intro 19583
mp 19338 19513 19584
intro 19585
intro 19586
mp 19372 3010 3010
intro 19588
intro 19589
mp 19374 3010 19590
intro 19591
dne 19592
mp 19372 19587 19593
intro 19594
intro 19522
intro 19596
mp 19374 3010 19597
intro 19598
dne 19599
mp 19354 19595 19600
intro 19601
mp 19375 19602 3010
mp 19512 3010 19603
intro 19604
gen 19605
mp 19377 19487 19606
intro 19607
dne 19608
mp 19341 3010 19609
intro 19610
gen 19611
mp 19258 19328 19612
intro 19613
dne 19614
intro 19615
mp 19216 3010 3010
intro 19617
intro 19618
mp 19218 3010 19619
intro 19620
dne 19621
mp 19216 19616 19622
intro 19623
mp 19212 3010 3010
intro 19625
intro 19626
mp 19218 3010 19627
intro 19628
dne 19629
mp 19212 19624 19630
intro 19631
mp 19219 3010 3010
intro 19633
intro 19634
mp 19221 3010 19635
intro 19636
dne 19637
mp 19219 19632 19638
intro 19639
mp 326 3010 3010
intro 19641
intro 19642
mp 19221 3010 19643
intro 19644
dne 19645
mp 326 19640 19646
intro 19647
mp 19222 19648 3010
mp 19252 3010 19649
intro 19650
gen 19651
mp 19224 19239 19652
intro 19653
dne 19654
gen 19655
gen 19656
gen 19657
gen 19658
mp 791 19209 19659
intro 19660
imp 774 19368
imp 6468 19662
all 19663
all 19664
imp 19665 89
all 19666
imp 19667 89
imp 361 19668
all 19669
spec 19669 5 3010
spec 92 5 3010
mp 12617 19671 19672
intro 19673
= 169 636
imp 19675 89
all 19676
imp 19677 89
imp 19678 19662
all 19679
all 19680
imp 19681 89
all 19682
imp 19683 89
imp 501 19684
imp 19669 19685
all 19686
imp 262 726
all 19688
all 19689
imp 19690 89
all 19691
imp 19692 89
imp 16138 19693
ind 19669
= 0 270
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
imp 268 19700
imp 19701 89
imp 18210 19702
imp 262 19703
all 19704
all 19705
spec 19691 0 3010
imp 97 5159
imp 16171 19708
spec 16568 0 16569
spec 19709 5 19710
mp 262 19711 3010
spec 97 5 3010
mp 16138 19712 19713
mp 12612 16563 19714
intro 19715
dne 19716
intro 19717
intro 19718
gen 19719
gen 19720
mp 19706 19707 19721
intro 19722
intro 19723
mp 19694 19695 19724
mp 361 3010 3010
= 169 638
imp 19727 89
all 19728
imp 19729 89
imp 807 613
imp 19730 19731
all 19732
all 19733
imp 19734 89
all 19735
imp 19736 89
imp 18476 89
all 19738
imp 774 89
all 19740
imp 19741 89
= 798 270
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
imp 268 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
all 19752
spec 417 446 3010
spec 19753 127 19754
spec 19742 5 19755
imp 18537 19441
imp 852 19757
all 19758
all 19759
imp 19760 89
all 19761
imp 19762 89
* 636 446
s 19764
= 169 19765
imp 19766 89
all 19767
imp 19768 89
* 1 19765
+ 19770 17
= 5 19771
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
imp 19769 19776
imp 19777 89
imp 19545 19441
imp 758 19779
all 19780
all 19781
imp 19782 89
imp 19778 19783
imp 19784 89
imp 19785 89
all 19786
= 59 590
imp 19788 89
all 19789
imp 19790 89
imp 8054 19791
imp 326 19792
all 19793
* 638 590
s 19795
= 169 19796
imp 19797 89
all 19798
imp 19799 89
* 1 19796
+ 19801 17
= 5 19802
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 19800 19807
imp 19808 89
= 590 800
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 797 19814
imp 19815 89
= 112 800
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
imp 797 19821
imp 19822 89
imp 19816 19823
imp 948 19824
all 19825
all 19826
imp 19827 89
imp 19809 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 8054 19833
imp 19794 19834
imp 6287 19835
= 313 590
imp 19837 89
all 19838
imp 19839 89
= 59 597
imp 19841 89
all 19842
imp 19843 89
imp 361 19844
imp 326 19845
all 19846
= 5 19044
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 19043 19852
imp 19853 89
= 597 18530
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
imp 18528 19859
imp 19860 89
= 112 18530
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 18528 19866
imp 19867 89
imp 19861 19868
imp 589 19869
all 19870
all 19871
imp 19872 89
imp 19854 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
imp 4034 19878
imp 19847 19879
imp 19840 19880
all 19881
= 765 599
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
imp 596 19887
imp 19888 89
imp 19889 613
imp 589 19890
all 19891
all 19892
imp 19893 89
imp 585 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 361 19899
imp 578 19900
imp 571 19901
all 19902
all 19903
spec 629 5 3010
spec 19904 112 19905
spec 19882 17 19906
spec 19836 1 19907
mp 441 19908 3010
imp 3724 19791
imp 326 19910
spec 19911 1 3010
mp 326 19912 3010
imp 3034 108
imp 2508 19914
spec 125 1 3010
spec 124 112 19916
spec 19915 446 19917
mp 445 19918 3010
mp 11752 19919 3010
mp 4034 19913 19920
intro 19921
intro 19922
gen 19923
mp 453 19909 19924
= 2755 127
imp 19926 89
all 19927
imp 19928 89
imp 17701 108
imp 4154 19930
spec 124 590 19916
spec 19931 112 19932
* 636 597
s 19934
= 7 19935
imp 19936 89
all 19937
imp 19938 89
* 1 19935
+ 19940 5
= 765 19941
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
imp 19939 19946
imp 19947 89
imp 19948 5080
= 8 798
imp 19950 89
all 19951
imp 19952 89
imp 807 19953
all 19954
= 8 1036
imp 19956 89
all 19957
imp 19958 89
imp 19032 19959
all 19960
all 19961
spec 634 590 3010
spec 19962 446 19963
spec 19955 17 19964
spec 19949 1 19965
mp 18476 19966 3010
mp 3724 19933 19967
mp 19929 19968 3010
mp 445 19925 19969
imp 18560 19823
imp 17172 19971
all 19972
all 19973
imp 19974 89
all 19975
imp 19976 89
spec 19975 1 3010
= 5 446
imp 19979 89
= 740 597
imp 19981 89
all 19982
imp 19983 89
= 590 19145
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
imp 19144 19989
imp 19990 89
= 127 19145
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19144 19996
imp 19997 89
imp 19991 19998
imp 19984 19999
= 446 18530
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
imp 18528 20005
imp 20006 89
imp 19861 20007
imp 1116 20008
all 20009
spec 20010 5 3010
spec 20000 1 20011
mp 758 20012 3010
* 380 1036
s 20014
= 7 20015
imp 20016 89
all 20017
imp 20018 89
* 1 20015
+ 20020 5
= 1179 20021
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 20019 20026
imp 20027 89
imp 20028 19991
imp 19984 20029
imp 18584 19861
imp 1116 20031
all 20032
spec 20033 5 3010
spec 20030 1 20034
mp 758 20035 3010
mp 18537 20036 3010
mp 19545 20013 20037
intro 20038
spec 18675 446 18676
spec 18682 446 18683
mp 852 20041 3010
mp 10782 20040 20042
mp 19980 20043 3010
mp 758 20039 20044
mp 19441 3010 20045
intro 20046
* 6 765
s 20048
= 169 20049
imp 20050 89
all 20051
imp 20052 89
* 1 20049
+ 20054 17
= 127 20055
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
imp 20053 20060
imp 20061 89
subst 2207 5 446 3010 7019
* 848 798
s 20064
= 7 20065
imp 20066 89
all 20067
imp 20068 89
* 1 20065
+ 20070 5
= 1036 20071
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 20069 20076
imp 20077 89
* 1022 765
s 20079
= 7 20080
imp 20081 89
all 20082
imp 20083 89
* 1 20080
+ 20085 5
= 127 20086
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
imp 20084 20091
imp 20092 89
= 637 20065
imp 20094 89
all 20095
imp 20096 89
+ 20070 127
= 1036 20098
imp 20099 89
all 20100
imp 20101 89
imp 20102 89
imp 20097 20103
imp 20104 89
* 1022 1036
s 20106
= 1046 20107
imp 20108 89
all 20109
imp 20110 89
* 1 20107
+ 20112 446
= 1179 20113
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
imp 20111 20118
imp 20119 89
= 7 20107
imp 20121 89
all 20122
imp 20123 89
+ 20112 5
= 1179 20125
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
imp 20124 20130
imp 20131 89
imp 20132 16607
imp 20120 20133
* 1222 1179
s 20135
= 169 20136
imp 20137 89
all 20138
imp 20139 89
* 1 20136
+ 20141 17
= 1084 20142
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 20140 20147
imp 20148 89
= 7 20136
imp 20150 89
all 20151
imp 20152 89
+ 20141 5
= 1084 20154
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
imp 20153 20159
imp 20160 89
imp 20161 104
imp 20149 20162
all 20163
* 380 1084
s 20165
= 169 20166
imp 20167 89
all 20168
imp 20169 89
* 1 20166
+ 20171 17
= 1047 20172
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
imp 20170 20177
imp 20178 89
= 7 20166
imp 20180 89
all 20181
imp 20182 89
+ 20171 5
= 1047 20184
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
imp 20183 20189
imp 20190 89
imp 20191 104
imp 20179 20192
all 20193
all 20194
= 1076 540
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 538 20200
imp 20201 89
= 1076 692
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
imp 691 20207
imp 20208 89
imp 20209 104
imp 20202 20210
all 20211
all 20212
all 20213
spec 705 798 3010
spec 20214 765 20215
spec 20195 446 20216
spec 20164 112 20217
spec 20134 1 20218
mp 20105 20219 3010
mp 20078 20220 3010
subst 20093 112 1 20221 3010
intro 20222
* 6 1036
s 20224
= 169 20225
imp 20226 89
all 20227
imp 20228 89
* 1 20225
+ 20230 17
= 1179 20231
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
imp 20229 20236
imp 20237 89
subst 6332 446 5 20063 16954
subst 20238 5 446 20239 3010
mp 20078 20223 20240
subst 20062 446 5 20063 20241
mp 19441 3010 20242
intro 20243
mp 19980 20047 20244
intro 20245
dne 20246
intro 20247
intro 20248
gen 20249
gen 20250
mp 19760 19978 20251
intro 20252
intro 20253
mp 19782 3010 3010
intro 20255
intro 20256
mp 19784 3010 20257
intro 20258
dne 20259
mp 19782 20254 20260
intro 20261
mp 19778 3010 3010
intro 20263
intro 20264
mp 19784 3010 20265
intro 20266
dne 20267
mp 19778 20262 20268
intro 20269
mp 19785 20270 3010
mp 19977 3010 20271
intro 20272
gen 20273
mp 19787 19970 20274
intro 20275
dne 20276
mp 19763 3010 20277
intro 20278
gen 20279
mp 19739 19756 20280
intro 20281
dne 20282
mp 19737 3010 20283
intro 20284
gen 20285
mp 19667 19726 20286
intro 20287
dne 20288
intro 20289
= 25 168
imp 20291 89
all 20292
imp 20293 89
imp 186 108
imp 20294 20295
spec 124 193 19916
spec 20296 17 20297
spec 102 1 3010
mp 102 20298 20299
mp 501 20300 3010
mp 361 20290 20301
intro 20302
intro 20303
gen 20304
mp 19687 19725 20305
mp 19670 19674 20306
intro 20307
intro 20308
intro 20309
gen 20310
gen 20311
gen 20312
gen 20313
mp 739 19661 20314
intro 20315
+ 548 5
= 20317 446
imp 20318 89
all 20319
imp 20320 89
imp 20321 89
imp 691 20322
imp 20323 89
+ 548 17
= 20325 446
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 538 20330
imp 20331 89
= 740 19765
imp 20333 89
all 20334
imp 20335 89
* 19765 1
+ 20337 112
= 20338 590
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 20336 20343
imp 20344 89
= 7 19765
imp 20346 89
all 20347
imp 20348 89
+ 20337 5
= 20350 590
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20349 20355
imp 20356 89
imp 20357 2247
imp 20345 20358
* 19796 1
+ 20360 17
= 20361 597
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
imp 19800 20366
imp 20367 89
= 7 19796
imp 20369 89
all 20370
imp 20371 89
+ 20360 5
= 20373 597
imp 20374 89
all 20375
imp 20376 89
imp 20377 89
imp 20372 20378
imp 20379 89
imp 20380 104
imp 20368 20381
all 20382
= 662 765
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
imp 661 20388
imp 20389 89
= 386 765
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 384 20395
imp 20396 89
imp 20397 104
imp 20390 20398
all 20399
all 20400
spec 681 127 3010
spec 20401 263 20402
spec 20383 5 20403
spec 20359 1 20404
+ 19770 5
= 590 20406
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 20349 20411
imp 20412 89
imp 20413 20357
* 592 1
+ 20415 5
= 20416 597
imp 20417 89
all 20418
imp 20419 89
imp 20420 89
imp 596 20421
imp 20422 89
imp 606 20423
all 20424
= 765 270
imp 20426 89
all 20427
imp 20428 89
imp 20429 89
imp 268 20430
imp 20431 89
= 400 765
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
imp 268 20437
imp 20438 89
imp 20432 20439
all 20440
all 20441
spec 686 127 3010
spec 20442 112 20443
spec 20425 17 20444
spec 20414 5 20445
mp 547 20446 3010
mp 20332 20405 20447
spec 20414 1 20445
mp 699 20449 3010
mp 20324 20448 20450
intro 20451
intro 20452
gen 20453
gen 20454
gen 20455
gen 20456
gen 20457
mp 706 20316 20458
intro 20459
mp 268 3010 3010
intro 20461
intro 20462
mp 276 3010 20463
intro 20464
dne 20465
mp 268 3010 20466
mp 274 3010 3010
intro 20468
intro 20469
mp 276 3010 20470
intro 20471
dne 20472
spec 20327 1 3010
* 506 5
+ 20475 17
= 20476 1
subst 6303 127 270 3010 6872
= 20476 42
= 548 539
spec 66 264 3010
spec 20480 1 20481
refl 400
law 20483
subst 20479 399 269 20482 20484
subst 20477 270 127 20478 20485
mp 401 20474 20486
intro 20487
mp 20329 3010 20488
intro 20489
gen 20490
mp 273 20473 20491
intro 20492
dne 20493
mp 404 20467 20494
intro 20495
intro 20496
gen 20497
gen 20498
gen 20499
gen 20500
mp 687 20460 20501
intro 20502
imp 648 89
all 20504
+ 643 17
= 644 20506
= 5875 4428
imp 20508 16585
spec 6864 17 6865
spec 20509 643 20510
+ 13649 127
= 20512 1
+ 13010 112
+ 13649 112
= 20514 20515
imp 361 2247
imp 121 20517
spec 214 5 3010
spec 20518 1 20519
= 740 638
imp 20521 89
all 20522
imp 20523 89
+ 952 112
= 20525 590
+ 13010 127
= 20527 590
imp 20528 204
imp 20526 20529
imp 11814 20530
+ 1120 127
= 20532 597
+ 14108 446
= 20534 597
imp 20535 204
imp 20533 20536
imp 11922 20537
all 20538
= 2352 1222
imp 20540 89
all 20541
imp 20542 89
+ 1469 446
= 20544 765
+ 13870 17
= 20546 765
imp 20547 204
imp 20545 20548
imp 20543 20549
all 20550
all 20551
+ 1223 112
= 20553 798
* 1222 1
+ 20555 17
= 20556 798
imp 20557 204
imp 20554 20558
imp 12218 20559
all 20560
all 20561
all 20562
all 6795
spec 656 446 3010
spec 20564 127 20565
spec 20563 17 20566
spec 20552 112 20567
spec 20539 1 20568
spec 20531 5 20569
mp 20524 20570 3010
mp 648 20571 3010
mp 645 20572 3010
mp 108 20520 20573
= 20512 590
= 20514 590
imp 20576 361
imp 20575 20577
imp 7493 20578
+ 1120 446
= 20580 597
+ 14108 127
= 20582 597
imp 20583 204
imp 20581 20584
imp 7557 20585
all 20586
+ 1469 590
= 20588 765
imp 20589 20548
imp 12147 20590
all 20591
all 20592
spec 20563 112 20566
spec 20593 17 20594
spec 20587 5 20595
spec 20579 1 20596
mp 642 20597 3010
mp 645 20598 3010
mp 648 20599 3010
mp 204 20574 20600
subst 2207 5 1 20601 7019
subst 7026 1 5 20602 7028
refl 20506
law 20604
subst 20516 5 1 20603 20605
= 1 20525
refl 647
law 20608
subst 20607 647 446 3010 20609
subst 5876 647 20506 20606 20610
subst 20513 446 20506 20611 3010
mp 20507 20511 20612
mp 12092 3010 20613
intro 20614
gen 20615
mp 20505 3010 20616
intro 20617
dne 20618
mp 37 3010 20619
intro 20620
gen 20621
mp 665 3010 20622
intro 20623
dne 20624
intro 20625
mp 673 3010 3010
intro 20627
intro 20628
mp 675 3010 20629
intro 20630
dne 20631
mp 673 20626 20632
intro 20633
mp 384 3010 3010
intro 20635
intro 20636
mp 675 3010 20637
intro 20638
dne 20639
mp 384 20634 20640
intro 20641
mp 676 20642 3010
intro 20643
mp 666 3010 3010
intro 20645
intro 20646
mp 668 3010 20647
intro 20648
dne 20649
mp 666 20644 20650
intro 20651
intro 7168
intro 20653
mp 668 3010 20654
intro 20655
dne 20656
mp 661 20652 20657
intro 20658
mp 669 20659 3010
intro 20660
intro 20661
gen 20662
gen 20663
gen 20664
gen 20665
mp 682 20503 20666
intro 20667
s 20512
+ 20669 1
= 20670 20512
imp 20671 89
all 20672
imp 20673 89
spec 181 644 3010
+ 20525 1
= 20676 20512
imp 20677 89
all 20678
imp 20679 89
= 20670 20525
imp 20681 89
all 20682
imp 20683 89
+ 13652 446
s 20685
+ 20686 1
+ 11195 127
= 20687 20688
imp 20689 89
all 20690
imp 20691 89
+ 20688 1
= 20693 5
imp 20694 89
all 20695
imp 20696 89
= 20687 5
imp 20698 89
all 20699
imp 20700 89
imp 20697 20701
imp 20692 20702
* 1022 127
+ 20704 590
s 20705
+ 20706 1
= 20707 17
imp 20708 89
all 20709
imp 20710 89
= 20707 5
imp 20712 89
all 20713
imp 20714 89
imp 108 20715
imp 20711 20716
all 20717
s 644
spec 125 20719 3010
spec 20718 647 20720
spec 20703 644 20721
+ 13649 638
+ 20723 1
= 20724 20525
imp 20725 89
all 20726
imp 20727 89
= 20670 20723
imp 20729 89
all 20730
imp 20731 89
+ 13652 848
= 20687 20733
imp 20734 89
all 20735
imp 20736 89
+ 20733 1
= 20738 5
imp 20739 89
all 20740
imp 20741 89
imp 20742 20701
imp 20737 20743
+ 643 636
spec 20718 20745 20720
spec 20744 647 20746
+ 13649 636
+ 20748 1
= 20749 20723
imp 20750 89
all 20751
imp 20752 89
= 20670 20748
imp 20754 89
all 20755
imp 20756 89
+ 13652 638
= 20687 20758
imp 20759 89
all 20760
imp 20761 89
+ 20758 1
= 20763 5
imp 20764 89
all 20765
imp 20766 89
imp 20767 20701
imp 20762 20768
+ 643 380
spec 20718 20770 20720
spec 20769 20745 20771
= 20719 20770
= 20669 1
imp 20774 20701
spec 110 20719 3010
spec 20775 20770 20776
= 1 20748
addS 643 112
law 20779
refl 20770
law 20781
subst 20778 20770 20719 20780 20782
mp 20773 20777 20783
mp 20757 20772 20784
+ 13649 1
= 20786 13649
imp 20787 89
all 20788
imp 20789 89
+ 13652 1
= 20791 13652
imp 20792 89
all 20793
imp 20794 89
+ 13652 5
= 20763 20796
imp 20797 89
all 20798
imp 20799 89
imp 5789 20800
imp 20795 20801
+ 20704 1
= 20803 20704
imp 20804 89
all 20805
imp 20806 89
+ 20704 17
+ 20808 1
+ 20704 5
= 20809 20810
imp 20811 89
all 20812
imp 20813 89
imp 108 20814
imp 20807 20815
all 20816
+ 18847 1
= 20818 112
imp 20819 89
all 20820
imp 20821 89
+ 18847 17
+ 20823 1
= 20824 135
imp 20825 89
all 20826
imp 20827 89
imp 108 20828
imp 20822 20829
all 20830
all 20831
spec 144 643 3010
spec 20832 643 20833
spec 20817 380 20834
spec 20802 636 20835
spec 92 643 3010
mp 20790 20836 20837
mp 642 20838 3010
mp 20753 20785 20839
mp 20732 20747 20840
+ 952 1
= 20842 20525
imp 20843 89
all 20844
imp 20845 89
= 20724 952
imp 20847 89
all 20848
imp 20849 89
= 20738 11195
imp 20851 89
all 20852
imp 20853 89
= 11196 5
imp 20855 89
all 20856
imp 20857 89
imp 20858 20742
imp 20854 20859
+ 20704 1022
+ 20861 1
= 20862 17
imp 20863 89
all 20864
imp 20865 89
= 20862 5
imp 20867 89
all 20868
imp 20869 89
imp 108 20870
imp 20866 20871
all 20872
spec 125 20745 3010
spec 20873 646 20874
spec 20860 647 20875
* 638 168
+ 20877 1
= 20878 952
imp 20879 89
all 20880
imp 20881 89
= 20724 20877
imp 20883 89
all 20884
imp 20885 89
* 848 380
= 20738 20887
imp 20888 89
all 20889
imp 20890 89
+ 20887 1
= 20892 5
imp 20893 89
all 20894
imp 20895 89
imp 20896 20742
imp 20891 20897
* 636 6
spec 20873 20899 20874
spec 20898 646 20900
= 20745 20899
= 20723 1
imp 20903 20742
spec 110 20745 3010
spec 20904 20899 20905
= 1 20877
mulS 636 5
law 20908
refl 20899
law 20910
subst 20907 20899 20745 20909 20911
mp 20902 20906 20912
mp 20886 20901 20913
= 20892 1120
imp 20915 89
all 20916
imp 20917 89
imp 5159 20918
imp 17856 20919
= 1023 1022
imp 20921 89
all 20922
imp 20923 89
= 11208 1469
imp 20925 89
all 20926
imp 20927 89
imp 108 20928
imp 20924 20929
all 20930
* 1222 17
+ 20932 1
= 20933 148
imp 20934 89
all 20935
imp 20936 89
imp 108 20937
imp 2859 20938
all 20939
all 20940
spec 157 636 3010
spec 20941 636 20942
spec 20931 6 20943
spec 20920 1 20944
mp 5224 20945 5268
mp 186 20946 3010
mp 20882 20914 20947
mp 20850 20876 20948
= 647 647
spec 20844 17 3010
mp 20950 20951 20609
intro 20952
mp 20846 20949 20953
mp 20728 20841 20954
mp 20684 20722 20955
= 647 644
= 20525 1
imp 20958 20697
spec 110 647 3010
spec 20959 644 20960
= 1 20512
refl 644
law 20963
subst 20962 644 446 3010 20964
subst 20958 446 644 20965 3010
mp 20957 20961 20966
mp 20680 20956 20967
mp 20674 20675 20968
intro 20969
imp 204 89
spec 236 1 3010
spec 235 5 20972
mp 20971 20973 3010
mp 186 20970 20974
intro 20975
dne 20976
intro 20977
intro 20978
intro 20979
gen 20980
gen 20981
gen 20982
gen 20983
gen 20984
gen 20985
mp 657 20668 20986
intro 20987
+ 5 269
= 20989 127
spec 2506 269 3010
* 5 506
+ 17 20992
= 20993 1
= 25 42
spec 15 5 3010
spec 20995 269 20996
subst 20994 270 127 20478 20997
mp 20990 20991 20998
intro 20999
mp 2508 3010 21000
intro 21001
gen 21002
mp 273 20473 21003
intro 21004
dne 21005
intro 21006
gen 21007
gen 21008
gen 21009
gen 21010
mp 635 20988 21011
intro 21012
s 6819
* 21014 1
* 19765 17
s 21016
= 21015 21017
imp 21018 89
all 21019
imp 21020 89
imp 2263 21021
all 21022
imp 21023 89
all 21024
imp 204 450
imp 326 21026
all 21027
* 6 590
s 21029
* 21030 1
* 18463 17
s 21032
= 21031 21033
imp 21034 89
all 21035
imp 21036 89
imp 501 21037
all 21038
imp 21039 89
all 21040
imp 21041 89
imp 21028 21042
imp 441 21043
spec 520 17 3010
spec 21044 5 21045
mp 571 21046 3010
mp 578 21047 3010
+ 19770 112
= 5 21049
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 20336 21054
imp 21055 89
imp 774 19441
imp 758 21057
all 21058
all 21059
imp 21060 89
imp 21056 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
s 20475
* 505 446
+ 21068 17
* 21067 21069
+ 446 21070
= 21071 540
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 538 21076
imp 21077 89
* 19796 112
s 21079
* 19795 597
+ 21081 127
* 21080 21082
+ 597 21083
= 21084 599
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
imp 596 21089
imp 21090 89
imp 606 21091
imp 589 21092
all 21093
all 21094
imp 21095 89
imp 21078 21096
imp 21097 89
s 399
* 263 127
+ 21100 5
* 21099 21101
+ 127 21102
spec 21064 21103 3010
= 25 505
imp 21105 89
all 21106
imp 21107 89
imp 121 18681
spec 175 5 3010
spec 21109 263 21110
= 128 505
imp 21112 89
all 21113
imp 21114 89
imp 3034 121
imp 2468 21116
imp 108 710
imp 2534 21118
all 21119
spec 125 5 3010
spec 21120 112 21121
spec 21117 263 21122
mp 11529 21123 3010
+ 6115 1
= 21125 505
imp 21126 89
all 21127
imp 21128 89
= 128 6115
imp 21130 89
all 21131
imp 21132 89
* 51 446
= 2155 21134
imp 21135 89
all 21136
imp 21137 89
+ 21134 1
= 21139 5
imp 21140 89
all 21141
imp 21142 89
imp 21143 3034
imp 21138 21144
spec 4199 6113 4200
spec 21145 263 21146
= 112 6113
imp 16607 3034
spec 110 112 3010
spec 21149 6113 21150
= 1 6115
refl 6113
law 21153
subst 21152 6113 112 6121 21154
mp 21148 21151 21155
mp 21133 21147 21156
= 21139 643
imp 21158 89
all 21159
imp 21160 89
imp 3034 21161
imp 6710 21162
+ 7348 1
= 21164 952
imp 21165 89
all 21166
imp 21167 89
imp 108 21168
imp 5228 21169
all 21170
= 21164 148
imp 21172 89
all 21173
imp 21174 89
imp 108 21175
imp 571 21176
all 21177
all 21178
spec 157 51 3010
spec 21179 168 21180
spec 21171 112 21181
spec 21163 112 21182
mp 6706 21183 17472
spec 92 112 3010
mp 5797 21184 21185
mp 21129 21157 21186
mp 21115 21124 21187
mp 21108 21111 21188
mp 538 3010 21189
* 1 21101
+ 21191 127
* 21192 264
+ 21193 5
= 21103 21194
spec 21073 21192 3010
s 548
* 21197 21069
+ 446 21198
* 1 21069
+ 21200 446
* 21201 506
+ 21202 17
= 21199 21203
s 20337
* 19764 590
+ 21206 5
* 21205 21207
+ 590 21208
* 1 21207
+ 21210 590
* 21211 19765
+ 21212 5
= 21209 21213
all 21214
s 20360
* 19795 17
+ 21217 5
* 21216 21218
+ 17 21219
* 1 21218
+ 21221 17
* 21222 19796
+ 21223 5
= 21220 21224
all 21225
all 21226
spec 533 263 3010
spec 21227 127 21228
spec 21215 5 21229
spec 21204 1 21230
mp 21195 21196 21231
intro 21232
mp 21075 21190 21233
intro 21234
mp 21078 3010 21235
= 20415 21083
imp 21237 89
all 21238
imp 21239 89
* 19007 1
= 21241 5
imp 21242 89
all 21243
imp 21244 89
= 10688 19044
imp 21246 89
all 21247
imp 21248 89
imp 21249 89
imp 19043 21250
imp 21251 89
imp 21245 21252
imp 19051 21253
+ 21206 112
* 21017 21255
= 169 19053
imp 21257 89
all 21258
imp 21259 89
+ 19058 17
= 798 21261
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 21260 21266
imp 21267 89
* 19053 1
= 21269 5
imp 21270 89
all 21271
imp 21272 89
+ 798 5
= 21274 21261
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
imp 21260 21279
imp 21280 89
imp 21273 21281
imp 21268 21282
all 21283
= 169 19553
imp 21285 89
all 21286
imp 21287 89
+ 19558 17
= 1036 21289
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
imp 21288 21294
imp 21295 89
* 19553 1
= 21297 5
imp 21298 89
all 21299
imp 21300 89
+ 1036 5
= 21302 21289
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 21288 21307
imp 21308 89
imp 21301 21309
imp 21296 21310
all 21311
all 21312
= 1179 540
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
imp 538 21318
imp 21319 89
+ 1179 5
= 21321 540
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
imp 538 21326
imp 21327 89
imp 552 21328
imp 21320 21329
all 21330
all 21331
all 21332
spec 566 590 3010
spec 21333 446 21334
spec 21313 5 21335
spec 21284 1 21336
spec 21254 21256 21337
mp 606 21338 3010
= 20415 21080
imp 21340 89
all 21341
imp 21342 89
* 848 597
s 21344
* 21345 127
s 21346
= 21241 21347
imp 21348 89
all 21349
imp 21350 89
* 21347 5
= 21241 21352
imp 21353 89
all 21354
imp 21355 89
imp 21351 21356
= 21269 17
imp 21358 89
all 21359
imp 21360 89
= 21269 69
imp 21362 89
all 21363
imp 21364 89
imp 21361 21365
all 21366
spec 346 21014 3010
spec 21367 21017 21368
spec 21357 21255 21369
* 6 597
s 21371
* 21372 1
= 21373 21347
imp 21374 89
all 21375
imp 21376 89
imp 6291 21377
spec 21378 5 3010
mp 589 21379 3010
mp 21343 21370 21380
mp 21240 21339 21381
intro 21382
intro 21383
gen 21384
gen 21385
mp 21095 21236 21386
intro 21387
mp 21098 21104 21388
intro 21389
mp 21066 3010 21390
intro 21391
gen 21392
mp 21025 21048 21393
intro 21394
dne 21395
intro 21396
intro 21397
intro 21398
gen 21399
gen 21400
gen 21401
gen 21402
mp 630 21013 21403
intro 21404
mp 538 3010 3010
intro 21406
intro 21407
mp 546 3010 21408
intro 21409
dne 21410
mp 538 3010 21411
mp 544 3010 3010
intro 21413
intro 21414
mp 546 3010 21415
intro 21416
dne 21417
= 3129 21049
imp 21419 89
all 21420
imp 21421 89
= 20337 17
imp 21423 89
all 21424
+ 19801 127
= 1639 21426
imp 21427 89
all 21428
imp 21429 89
* 8 19765
+ 21431 112
= 3129 21432
spec 21428 8 3010
* 18 19796
+ 21435 127
= 4428 21436
* 5 19765
+ 21438 112
subst 16783 590 21439 3010 16891
* 17 19796
+ 21441 127
+ 21442 1
= 21443 21436
* 19796 5
= 1 21445
refl 20337
law 21447
subst 21446 20337 17 3010 21448
subst 2188 17 20337 21449 7068
+ 21442 21445
= 21451 1
* 1 14367
+ 8303 112
+ 14368 21454
+ 5 21455
+ 6926 21456
+ 21453 21457
+ 1 21458
= 1 21436
= 21436 1
+ 14368 8303
+ 5 21462
+ 6926 21463
+ 21453 21464
+ 1 21465
+ 21466 112
+ 14388 8305
+ 17 21468
+ 10594 21469
+ 15554 21470
+ 5 21471
+ 21472 127
= 21473 1
+ 21465 112
+ 1 21475
+ 21471 127
+ 5 21477
= 21478 8
= 21477 1
+ 21464 112
+ 21453 21481
+ 21470 127
+ 15554 21483
+ 15554 1
= 21484 21485
= 21483 1
+ 21463 112
+ 6926 21488
+ 21469 127
+ 10594 21490
+ 10594 1
= 21491 21492
= 21490 1
+ 21462 112
+ 5 21495
+ 21468 127
+ 17 21497
= 21498 25
+ 21468 1
+ 8305 1
+ 14388 21501
= 21500 21502
+ 14519 5
+ 21504 1
+ 14519 8
= 21505 21506
all 21507
spec 23 14368 3010
spec 21508 8303 21509
spec 21503 112 21510
refl 21496
law 21512
subst 21499 21495 21455 21511 21513
+ 21469 1
+ 17 21500
= 21515 21516
spec 7867 21462 7868
spec 21517 112 21518
subst 21494 21496 21456 21514 21519
refl 21489
law 21521
subst 21493 21488 21456 21520 21522
+ 21470 1
+ 10594 21515
= 21524 21525
+ 8249 5
+ 21527 1
+ 8249 8
= 21528 21529
all 21530
spec 23 6926 3010
spec 21531 21463 21532
spec 21526 112 21533
subst 21487 21489 21457 21523 21534
refl 21482
law 21536
subst 21486 21481 21457 21535 21537
+ 21471 1
+ 15554 21524
= 21539 21540
+ 15561 5
+ 21542 1
+ 15561 8
= 21543 21544
all 21545
spec 23 21453 3010
spec 21546 21464 21547
spec 21541 112 21548
subst 21480 21482 21458 21538 21549
refl 21476
law 21551
subst 21479 21475 21458 21550 21552
+ 21472 1
+ 5 21539
= 21554 21555
spec 22 21465 7411
spec 21556 112 21557
subst 21474 21476 21459 21553 21558
= 21436 5875
= 21435 1
+ 14367 446
+ 51 21562
* 13 21563
+ 14359 590
+ 51 21565
* 7852 21566
= 21567 1
+ 21453 6926
+ 1 21569
+ 21570 21463
+ 15554 10594
+ 5 21572
+ 21573 21469
= 21574 1
+ 21569 21463
+ 1 21576
+ 21572 21469
+ 5 21578
= 21579 8
+ 21572 1
+ 15554 21492
= 21581 21582
spec 21546 6926 21547
spec 21583 21463 21584
refl 21577
law 21586
subst 21580 21576 21465 21585 21587
+ 21573 1
+ 5 21581
= 21589 21590
spec 22 21569 7411
spec 21591 21463 21592
subst 21575 21577 21466 21588 21593
* 1 21563
* 5 21563
+ 21595 21596
* 5 21566
* 17 21566
+ 21598 21599
= 21600 1
+ 21570 21596
+ 21573 21599
= 21603 21589
= 21599 1
* 5 21562
+ 7885 21606
* 17 21565
+ 7278 21608
= 21609 1
+ 5 21606
+ 17 21608
= 21612 25
+ 14359 1
* 17 21614
+ 14388 70
= 21615 21616
spec 7900 14367 7901
spec 21617 446 21618
refl 21611
law 21620
subst 21613 21606 21462 21619 21621
+ 1 21608
= 21609 21623
refl 21607
law 21625
subst 21624 7885 5 7890 21626
subst 21610 21611 21463 21622 21627
spec 7896 21562 7902
subst 21605 21607 21463 21628 21629
refl 21602
law 21631
subst 21604 21596 21463 21630 21632
+ 1 21599
= 21600 21634
= 21598 1
* 1 21562
+ 52 21637
* 5 21565
+ 7885 21639
= 21640 1
+ 1 21637
+ 5 21639
= 21643 8
* 5 21614
+ 15554 59
= 21645 21646
spec 74 1 3010
spec 73 14367 21648
spec 21647 446 21649
refl 21642
law 21651
subst 21644 21637 21569 21650 21652
+ 1 21639
= 21640 21654
refl 21638
law 21656
subst 21655 52 1 12904 21657
subst 21641 21642 21570 21653 21658
* 5 313
+ 7885 59
= 21660 21661
spec 73 51 21648
spec 21662 21562 21663
subst 21636 21638 21570 21659 21664
refl 21597
law 21666
subst 21635 21595 21570 21665 21667
subst 21601 21602 21571 21633 21668
* 7852 1
+ 59 70
= 21670 21671
spec 79 5 7370
spec 21672 21563 21673
subst 21568 21597 21571 21669 21674
subst 21568 21571 21466 21594 21675
* 13 19765
* 7852 19796
= 21678 21670
= 19796 1
+ 21562 51
+ 21565 51
= 21682 1
+ 14367 4342
+ 14359 313
+ 51 21614
= 21685 21686
+ 14390 8
+ 14390 1
+ 5 21689
= 21688 21690
all 21691
spec 34 14367 3010
spec 21692 51 21693
spec 21687 446 21694
+ 14367 4354
+ 14359 4356
= 21697 21614
refl 21696
law 21699
subst 21698 4354 4342 4362 21700
+ 21565 1
+ 14359 1030
= 21702 21703
+ 14390 5
+ 21705 1
= 21706 21688
all 21707
spec 23 14367 3010
spec 21708 446 21709
spec 21704 51 21710
subst 21683 21696 21684 21701 21711
subst 21683 21684 21563 21695 21712
s 21562
= 1 21682
+ 21562 0
s 21716
+ 21565 0
s 21718
= 21719 193
add0 21562
law 21721
refl 21717
law 21723
subst 21720 21716 21562 21722 21724
addS 21562 0
law 21726
subst 21683 21717 21714 21725 21727
refl 21681
law 21729
subst 21715 21681 21714 21728 21730
= 19796 193
= 19795 1
* 5921 446
* 4342 590
= 21735 1
+ 446 14367
spec 4360 14367 4361
+ 21134 14367
+ 10708 14359
+ 1 14359
= 21740 21741
spec 56 446 3010
refl 21739
law 21744
subst 21742 21134 446 21743 21745
= 15509 15511
spec 6137 127 6138
spec 21747 446 21748
subst 21736 21739 21737 21746 21749
subst 21736 21737 21562 21738 21750
= 19795 8279
refl 19764
law 21753
subst 21752 636 5921 5955 21754
subst 21733 21734 21562 21751 21755
refl 19765
law 21757
subst 21732 19764 21562 21756 21758
subst 21680 21714 21681 21731 21759
subst 21680 21681 21563 21713 21760
refl 21677
law 21762
subst 21679 19765 21563 21761 21763
= 21435 19801
spec 20995 1 20996
refl 21431
law 21767
subst 21765 8 13 21766 21768
subst 21561 21677 21564 21764 21769
subst 21561 21564 21466 21676 21770
refl 21432
law 21772
subst 21560 21431 21466 21771 21773
subst 21461 21467 21459 21559 21774
subst 21460 21432 21459 21775 21773
+ 21456 21570
+ 8305 127
+ 14388 21778
+ 17 21779
+ 21780 21573
= 21781 1
+ 6926 21455
+ 21453 21783
+ 1 21784
+ 5 21785
+ 10594 21779
+ 15554 21787
+ 5 21788
+ 17 21789
= 21790 1
+ 5 21784
+ 1 21792
+ 17 21788
+ 5 21794
= 21795 8
= 21794 1
+ 5 21783
+ 21453 21798
+ 17 21787
+ 15554 21800
= 21801 21485
+ 17 21492
+ 10594 25
= 21803 21804
+ 5 113
= 7865 21806
all 21807
spec 34 5 3010
spec 21808 6926 21809
spec 21805 21455 21810
refl 21799
law 21812
subst 21802 21798 21457 21811 21813
+ 17 21485
+ 15554 25
= 21815 21816
spec 21808 21453 21809
spec 21817 21783 21818
subst 21797 21799 21458 21814 21819
refl 21793
law 21821
subst 21796 21792 21458 21820 21822
spec 21808 1 21809
spec 32 21784 21824
subst 21791 21793 21459 21823 21825
+ 21455 21570
+ 5 21827
+ 21779 21573
+ 17 21829
= 21830 25
= 21829 1
+ 6926 21454
+ 21453 21833
+ 1 21834
+ 14368 21835
+ 10594 21778
+ 15554 21837
+ 5 21838
+ 14388 21839
= 21840 1
+ 14368 21834
+ 1 21842
+ 14388 21838
+ 5 21844
= 21845 8
= 21844 1
+ 14368 21833
+ 21453 21848
+ 14388 21837
+ 15554 21850
= 21851 21485
+ 14388 21492
+ 14388 1
+ 10594 21854
= 21853 21855
+ 14519 1
+ 5 21857
= 21506 21858
all 21859
spec 34 14368 3010
spec 21860 6926 21861
spec 21856 21454 21862
refl 21849
law 21864
subst 21852 21848 21783 21863 21865
+ 14388 21485
+ 15554 21854
= 21867 21868
spec 21860 21453 21861
spec 21869 21833 21870
subst 21847 21849 21784 21866 21871
refl 21843
law 21873
subst 21846 21842 21784 21872 21874
+ 14388 8
+ 5 21854
= 21876 21877
spec 21860 1 21861
spec 21878 21834 21879
subst 21841 21843 21785 21875 21880
+ 21454 21570
+ 14368 21882
+ 21778 21573
+ 14388 21884
= 21885 21854
= 21884 1
+ 6926 112
+ 21453 21888
+ 1 21889
+ 8303 21890
+ 10594 127
+ 15554 21892
+ 5 21893
+ 8305 21894
= 21895 1
+ 8303 21889
+ 1 21897
+ 8305 21893
+ 5 21899
= 21900 8
= 21899 1
+ 8303 21888
+ 21453 21903
+ 8305 21892
+ 15554 21905
= 21906 21485
+ 8305 21492
+ 10594 21501
= 21908 21909
+ 10379 8
+ 5 13767
= 21911 21912
all 21913
spec 34 8303 3010
spec 21914 6926 21915
spec 21910 112 21916
refl 21904
law 21918
subst 21907 21903 21833 21917 21919
+ 8305 21485
+ 15554 21501
= 21921 21922
spec 21914 21453 21915
spec 21923 21888 21924
subst 21902 21904 21834 21920 21925
refl 21898
law 21927
subst 21901 21897 21834 21926 21928
+ 8305 8
+ 5 21501
= 21930 21931
spec 21914 1 21915
spec 21932 21889 21933
subst 21896 21898 21835 21929 21934
+ 112 21570
+ 8303 21936
+ 127 21573
+ 8305 21938
= 21939 21501
= 21938 1
+ 112 21569
+ 1 21942
+ 127 21572
+ 5 21944
= 21945 8
= 21944 1
+ 112 6926
+ 21453 21948
+ 127 10594
+ 15554 21950
= 21951 21485
spec 7302 6926 7303
refl 21949
law 21954
subst 21952 21948 21888 21953 21955
+ 127 21485
+ 15554 128
= 21957 21958
+ 446 8
+ 5 2155
= 21960 21961
all 21962
spec 34 112 3010
spec 21963 21453 21964
spec 21959 6926 21965
subst 21947 21949 21889 21956 21966
refl 21943
law 21968
subst 21946 21942 21889 21967 21969
spec 21963 1 21964
spec 4349 21569 21971
subst 21941 21943 21890 21970 21972
refl 21937
law 21974
subst 21940 21936 21890 21973 21975
+ 21778 1
+ 8305 128
= 21977 21978
+ 10379 5
+ 21980 1
= 21981 21911
all 21982
spec 23 8303 3010
spec 21983 112 21984
spec 21979 21570 21985
subst 21887 21937 21891 21976 21986
subst 21887 21891 21835 21935 21987
refl 21883
law 21989
subst 21886 21882 21835 21988 21990
+ 21779 1
+ 14388 21977
= 21992 21993
spec 21508 21454 21509
spec 21994 21570 21995
subst 21832 21883 21836 21991 21996
subst 21832 21836 21785 21881 21997
refl 21828
law 21999
subst 21831 21827 21785 21998 22000
+ 21780 1
+ 17 21992
= 22002 22003
spec 7867 21455 7868
spec 22004 21570 22005
subst 21782 21828 21786 22001 22006
subst 21782 21786 21459 21826 22007
+ 21456 20337
+ 21780 21445
= 22010 22002
= 21445 1
* 21563 1
* 21566 5
= 22014 1
* 21562 1
+ 55 22016
* 21565 5
+ 244 22018
= 22019 1
+ 1 22016
+ 5 22018
= 22022 8
= 22018 1
* 14367 1
+ 22025 6305
* 14359 5
+ 22027 6531
= 22028 1
+ 21453 6305
+ 15554 6531
= 22031 21485
refl 22030
law 22033
subst 22032 6305 6926 14897 22034
= 22028 15518
= 22027 1
* 127 6926
* 446 10594
= 22039 1
* 6142 446
* 8303 1
* 5 6305
= 22042 22043
spec 85 127 14890
spec 22044 446 22045
* 5545 446
* 5240 590
= 22048 8279
= 6305 6926
spec 66 127 3010
spec 22050 1 22051
refl 22047
law 22053
subst 22049 5545 6142 22052 22054
= 1 22048
spec 15242 1 15243
spec 14844 446 22057
subst 22056 22047 22038 22058 22054
subst 22040 22047 22041 22055 22059
subst 22040 22041 21453 22046 22060
* 127 6305
* 446 6531
= 22063 6305
refl 22062
law 22065
subst 22064 6305 6926 14897 22066
spec 15722 1 15723
subst 22037 22062 22038 22067 22068
subst 22037 22038 21453 22061 22069
refl 22026
law 22071
subst 22036 22025 21453 22070 22072
subst 22029 22030 21569 22035 22073
* 21565 1
+ 15720 8264
= 22075 22076
* 21705 1
+ 15746 59
= 22078 22079
all 22080
spec 80 14367 3010
spec 22081 446 22082
spec 22077 1 22083
subst 22024 22026 21569 22074 22084
refl 22021
law 22086
subst 22023 22016 21569 22085 22087
+ 1 22018
= 22019 22089
refl 22017
law 22091
subst 22090 55 1 15520 22092
subst 22020 22021 21570 22088 22093
* 21566 1
+ 55 22075
= 22095 22096
spec 6137 21562 6138
spec 22097 1 22098
subst 22015 22017 21570 22094 22099
= 21445 64
subst 22101 19765 21563 21761 21448
subst 22012 22013 21570 22100 22102
refl 22009
law 22104
subst 22011 20337 21570 22103 22105
+ 1 21445
= 21451 22107
= 21442 1
= 21442 5875
= 21441 1
= 21441 70
refl 21438
law 22113
subst 22112 19765 21563 21761 22114
subst 22111 21596 21463 21630 22115
refl 21439
law 22117
subst 22110 21438 21463 22116 22118
subst 22109 21488 21456 21520 22119
+ 21439 20337
refl 22121
law 22122
subst 22108 21439 21456 22120 22123
subst 21452 22009 21777 22106 22124
subst 21452 21777 21459 22008 22125
subst 21452 21459 21432 21776 22126
subst 21444 20337 17 21450 22127
subst 21437 21439 590 21440 22128
mp 21433 21434 22129
intro 22130
mp 21430 3010 22131
intro 22132
gen 22133
mp 21425 3010 22134
intro 22135
dne 22136
mp 21422 3010 22137
intro 22138
gen 22139
mp 543 21418 22140
intro 22141
dne 22142
mp 557 21412 22143
intro 22144
intro 22145
intro 22146
gen 22147
gen 22148
gen 22149
gen 22150
gen 22151
mp 567 21405 22152
intro 22153
* 741 2231
+ 112 22155
= 22156 1
* 1 7264
* 112 112
* 17 22159
* 1 22160
+ 5 7265
+ 22161 22162
+ 22158 22163
+ 14355 22164
+ 64 22165
* 5 2231
+ 22167 112
* 22168 636
+ 22169 17
= 1 22170
= 22170 1
+ 22161 7265
+ 22158 22173
+ 14355 22174
+ 64 22175
+ 22176 5
* 5 7281
* 127 127
* 112 22179
* 5 22180
+ 112 7281
+ 22181 22182
+ 22178 22183
+ 14397 22184
+ 8229 22185
+ 22186 17
= 22187 1
+ 22175 5
+ 64 22189
+ 22185 17
+ 8229 22191
= 22192 15095
= 22191 1
+ 22174 5
+ 14355 22195
+ 22184 17
+ 14397 22197
= 22198 14426
= 22197 1
+ 22173 5
+ 22158 22201
+ 22183 17
+ 22178 22203
+ 22178 1
= 22204 22205
= 22203 1
+ 7265 5
+ 22161 22208
+ 22182 17
+ 22181 22210
+ 22181 1
= 22211 22212
= 22210 1
+ 5 7264
+ 17 22215
+ 112 25
+ 17 113
= 22217 22218
spec 4350 5 4351
spec 22219 7264 22220
+ 17 15078
+ 7281 17
+ 112 22223
= 22224 113
+ 7281 1
= 22226 7283
spec 15 7264 3010
spec 22227 5 22228
refl 22222
law 22230
subst 22225 15078 22215 22229 22231
+ 22182 1
+ 112 22226
= 22233 22234
spec 4371 7264 4372
spec 22235 5 22236
subst 22214 22222 22216 22232 22237
subst 22214 22216 22162 22221 22238
refl 22209
law 22240
subst 22213 22208 22162 22239 22241
+ 22183 1
+ 22181 22233
= 22243 22244
* 446 446
* 127 22246
* 17 22247
+ 22248 5
+ 22249 1
+ 22248 8
= 22250 22251
all 22252
spec 23 22161 3010
spec 22253 7265 22254
spec 22245 5 22255
subst 22207 22209 22163 22242 22256
refl 22202
law 22258
subst 22206 22201 22163 22257 22259
+ 22184 1
+ 22178 22243
= 22261 22262
* 17 14367
+ 22264 5
+ 22265 1
+ 22264 8
= 22266 22267
all 22268
spec 23 22158 3010
spec 22269 22173 22270
spec 22263 5 22271
subst 22200 22202 22164 22260 22272
refl 22196
law 22274
subst 22199 22195 22164 22273 22275
+ 22185 1
+ 14397 22261
= 22277 22278
spec 14799 22174 14800
spec 22279 5 22280
subst 22194 22196 22165 22276 22281
refl 22190
law 22283
subst 22193 22189 22165 22282 22284
+ 22186 1
+ 8229 22277
= 22286 22287
spec 15973 22175 15974
spec 22288 5 22289
subst 22188 22190 22166 22285 22290
= 22170 42
= 22169 1
+ 22158 17
+ 64 22294
* 22295 4405
+ 22178 112
+ 8229 22297
* 22298 5921
= 22299 1
+ 64 14355
+ 22301 22174
+ 8229 14397
+ 22303 1
+ 8229 14426
= 22304 22305
spec 15973 14355 15974
spec 22306 22174 22307
* 64 4405
* 22294 4405
+ 22309 22310
* 8229 5921
* 22297 5921
+ 22312 22313
= 22314 1
+ 22301 22310
+ 22303 22313
= 22317 22304
= 22313 1
+ 22158 22161
+ 22320 7265
+ 22178 22181
+ 22322 1
+ 22178 22212
= 22323 22324
spec 22269 22161 22270
spec 22325 7265 22326
* 22158 4405
+ 22328 7275
* 22178 5921
+ 22330 7276
= 22331 1
+ 22320 7275
+ 22322 7276
= 22334 22323
refl 22333
law 22336
subst 22335 7275 7265 7299 22337
= 22331 7882
= 22330 1
* 22158 51
* 22158 112
+ 22341 22342
* 22178 51
* 22178 127
+ 22344 22345
= 22346 1
+ 22158 22342
+ 22178 22345
= 22349 22205
= 22345 1
* 7264 112
* 1 22352
* 7281 127
* 5 22354
= 22355 59
* 112 5545
= 8573 22357
spec 8270 112 8271
spec 22358 112 22359
refl 22353
law 22361
subst 22356 22352 22160 22360 22362
* 22178 1
* 5 8573
= 22364 22365
spec 85 7264 14890
spec 22366 112 22367
subst 22351 22353 22161 22363 22368
refl 22348
law 22370
subst 22350 22342 22161 22369 22371
+ 1 22345
= 22346 22373
spec 53 22158 3010
refl 22343
law 22376
subst 22374 22341 22158 22375 22377
subst 22347 22348 22320 22372 22378
* 22178 313
+ 22344 22364
= 22380 22381
* 22264 8
* 22264 5
* 22264 1
+ 22384 22385
= 22383 22386
all 22387
spec 74 22158 3010
spec 22388 51 22389
spec 22382 112 22390
subst 22340 22343 22320 22379 22391
refl 22329
law 22393
subst 22339 22328 22320 22392 22394
subst 22332 22333 22321 22338 22395
* 22297 1
+ 22364 335
= 22397 22398
* 22265 1
+ 22385 59
= 22400 22401
all 22402
spec 80 22158 3010
spec 22403 17 22404
spec 22399 4405 22405
subst 22319 22329 22321 22396 22406
subst 22319 22321 22174 22327 22407
refl 22316
law 22409
subst 22318 22310 22174 22408 22410
+ 1 22313
= 22314 22412
= 22312 1
* 64 51
+ 22415 15025
* 8229 51
+ 22417 15028
= 22418 1
+ 64 15025
+ 8229 15028
= 22421 15095
refl 22420
law 22423
subst 22422 15025 14355 15070 22424
+ 1 15028
= 22418 22426
spec 53 64 3010
refl 22416
law 22429
subst 22427 22415 64 22428 22430
subst 22419 22420 22301 22425 22431
* 8229 313
+ 22417 15066
= 22433 22434
spec 15936 51 15937
spec 22435 112 22436
subst 22414 22416 22301 22432 22437
refl 22311
law 22439
subst 22413 22309 22301 22438 22440
subst 22315 22316 22302 22411 22441
* 22298 1
+ 15066 22397
= 22443 22444
spec 15082 22294 15083
spec 22445 4405 22446
subst 22300 22311 22302 22442 22447
subst 22300 22302 22176 22308 22448
* 22295 380
* 22298 636
= 22451 22443
refl 22450
law 22453
subst 22452 380 4405 7317 22454
= 22169 7543
= 22168 1
+ 64 22158
+ 22458 17
+ 8229 22178
+ 22460 1
+ 8229 22205
= 22461 22462
spec 15973 22158 15974
spec 22463 17 22464
= 22168 4428
= 22167 1
* 1 22215
* 5 25
+ 8229 59
= 22469 22470
spec 73 5 21648
spec 22471 7264 22472
= 22167 59
= 2231 1
= 2231 42
refl 523
law 22477
subst 22476 430 7264 7363 22478
subst 22475 15078 22215 22229 22479
refl 526
law 22481
subst 22474 523 22215 22480 22482
subst 22467 22468 22458 22473 22483
refl 527
law 22485
subst 22466 526 22458 22484 22486
subst 22457 22459 22295 22465 22487
refl 528
law 22489
subst 22456 527 22295 22488 22490
subst 22293 22450 22296 22455 22491
subst 22293 22296 22176 22449 22492
refl 529
law 22494
subst 22292 528 22176 22493 22495
subst 22172 22177 22166 22291 22496
subst 22171 529 22166 22497 22495
+ 22161 22215
+ 22158 22499
+ 14355 22500
+ 64 22501
+ 17 22502
+ 17 7281
+ 22181 22504
+ 22178 22505
+ 14397 22506
+ 8229 22507
+ 112 22508
= 22509 1
+ 17 22501
+ 64 22511
+ 112 22507
+ 8229 22513
= 22514 15095
= 22513 1
+ 17 22500
+ 14355 22517
+ 112 22506
+ 14397 22519
= 22520 14426
= 22519 1
+ 17 22499
+ 22158 22523
+ 112 22505
+ 22178 22525
= 22526 22205
= 22525 1
+ 22161 22216
+ 112 22504
+ 22181 22530
= 22531 22212
refl 22529
law 22533
subst 22532 22216 22162 22221 22534
+ 112 22212
+ 22181 113
= 22536 22537
spec 4350 22161 4351
spec 22538 22215 22539
subst 22528 22529 22163 22535 22540
refl 22524
law 22542
subst 22527 22523 22163 22541 22543
+ 112 22205
+ 22178 113
= 22545 22546
spec 4350 22158 4351
spec 22547 22499 22548
subst 22522 22524 22164 22544 22549
refl 22518
law 22551
subst 22521 22517 22164 22550 22552
+ 112 14426
+ 14397 113
= 22554 22555
spec 4350 14355 4351
spec 22556 22500 22557
subst 22516 22518 22165 22553 22558
refl 22512
law 22560
subst 22515 22511 22165 22559 22561
+ 112 15095
+ 8229 113
= 22563 22564
spec 4350 64 4351
spec 22565 22501 22566
subst 22510 22512 22166 22562 22567
= 22156 113
= 22155 1
+ 1 6901
+ 51 22571
* 22572 22215
+ 5 14365
+ 51 22574
* 22575 22504
= 22576 1
+ 14355 22320
+ 64 22578
+ 22215 22579
+ 14397 22322
+ 8229 22581
+ 22504 22582
= 22583 1
+ 22161 7264
+ 22158 22585
+ 14355 22586
+ 64 22587
+ 5 22588
+ 22181 7281
+ 22178 22590
+ 14397 22591
+ 8229 22592
+ 17 22593
= 22594 1
+ 5 22587
+ 64 22596
+ 17 22592
+ 8229 22598
= 22599 15095
= 22598 1
+ 5 22586
+ 14355 22602
+ 17 22591
+ 14397 22604
= 22605 14426
= 22604 1
+ 5 22585
+ 22158 22608
+ 17 22590
+ 22178 22610
= 22611 22205
+ 17 22212
+ 22181 25
= 22613 22614
spec 21808 22161 21809
spec 22615 7264 22616
refl 22609
law 22618
subst 22612 22608 22499 22617 22619
+ 17 22205
+ 22178 25
= 22621 22622
spec 21808 22158 21809
spec 22623 22585 22624
subst 22607 22609 22500 22620 22625
refl 22603
law 22627
subst 22606 22602 22500 22626 22628
+ 17 14426
+ 14397 25
= 22630 22631
spec 21808 14355 21809
spec 22632 22586 22633
subst 22601 22603 22501 22629 22634
refl 22597
law 22636
subst 22600 22596 22501 22635 22637
+ 17 15095
+ 8229 25
= 22639 22640
spec 21808 64 21809
spec 22641 22587 22642
subst 22595 22597 22502 22638 22643
+ 7264 22579
+ 5 22645
+ 7281 22582
+ 17 22647
= 22648 25
= 22647 1
+ 7264 22578
+ 64 22651
+ 7281 22581
+ 8229 22653
= 22654 15095
= 22653 1
+ 7264 22320
+ 14355 22657
+ 7281 22322
+ 14397 22659
= 22660 14426
= 22659 1
+ 7264 22161
+ 22158 22663
+ 7281 22181
+ 22178 22665
= 22666 22205
spec 22227 22161 22228
refl 22664
law 22669
subst 22667 22663 22585 22668 22670
+ 7281 22205
+ 22178 22226
= 22672 22673
+ 14367 8
+ 14367 1
+ 5 22676
= 22675 22677
all 22678
spec 34 7264 3010
spec 22679 22158 22680
spec 22674 22161 22681
subst 22662 22664 22586 22671 22682
refl 22658
law 22684
subst 22661 22657 22586 22683 22685
+ 7281 14426
+ 14397 22226
= 22687 22688
spec 22679 14355 22680
spec 22689 22320 22690
subst 22656 22658 22587 22686 22691
refl 22652
law 22693
subst 22655 22651 22587 22692 22694
+ 7281 15095
+ 8229 22226
= 22696 22697
spec 22679 64 22680
spec 22698 22578 22699
subst 22650 22652 22588 22695 22700
refl 22646
law 22702
subst 22649 22645 22588 22701 22703
+ 22504 1
+ 17 22226
= 22705 22706
spec 7867 7264 7868
spec 22707 22579 22708
subst 22584 22646 22589 22704 22709
subst 22584 22589 22502 22644 22710
* 51 22215
* 22571 22215
+ 22712 22713
* 51 22504
* 22574 22504
+ 22715 22716
= 22717 1
+ 22215 22713
+ 22504 22716
= 22720 22705
= 22716 1
+ 14355 22161
+ 22458 22723
+ 14397 22181
+ 22460 22725
= 22726 1
+ 22158 22723
+ 64 22728
+ 22178 22725
+ 8229 22730
= 22731 15095
+ 22178 14426
+ 14397 22205
= 22733 22734
+ 22264 1
+ 5 22736
= 22267 22737
all 22738
spec 34 22158 3010
spec 22739 14355 22740
spec 22735 22161 22741
refl 22729
law 22743
subst 22732 22728 22578 22742 22744
spec 22463 22723 22464
subst 22727 22729 22579 22745 22746
* 6901 22215
+ 22468 22748
* 5 22504
* 14365 22504
+ 22750 22751
= 22752 1
+ 22458 22748
+ 22460 22751
= 22755 22461
= 22751 1
* 6901 5
* 6901 7264
+ 22758 22759
* 14365 17
* 14365 7281
+ 22761 22762
= 22763 1
+ 14355 22759
+ 14397 22762
= 22766 14426
= 22762 1
* 112 7264
* 1 22769
* 127 7281
* 5 22771
= 22772 59
= 22771 1
* 430 112
* 2230 127
= 22776 6142
refl 22775
law 22778
subst 22777 430 7264 7363 22779
= 1 22776
* 2230 1
* 127 335
= 22782 22783
spec 14845 17 14846
spec 22784 112 22785
subst 22781 22775 22769 22786 22779
subst 22774 22775 22352 22780 22787
subst 22774 22352 22160 22360 22788
refl 22770
law 22790
subst 22773 22769 22160 22789 22791
* 14365 1
* 5 5545
= 22793 22794
spec 85 112 14890
spec 22795 7264 22796
subst 22768 22770 22161 22792 22797
refl 22765
law 22799
subst 22767 22759 22161 22798 22800
+ 1 22762
= 22763 22802
= 22761 1
* 1 148
* 5 146
= 22806 59
refl 22805
law 22808
subst 22807 148 7270 11011 22809
spec 22795 5 22796
subst 22804 22805 14355 22810 22811
refl 22760
law 22813
subst 22803 22758 14355 22812 22814
subst 22764 22765 22723 22801 22815
* 14365 25
+ 22761 22793
= 22817 22818
* 8219 8
* 8219 5
* 8219 1
+ 22821 22822
= 22820 22823
all 22824
spec 74 6901 3010
spec 22825 5 22826
spec 22819 7264 22827
subst 22757 22760 22723 22816 22828
refl 22754
law 22830
subst 22756 22748 22723 22829 22831
+ 1 22751
= 22752 22833
refl 22749
law 22835
subst 22834 22468 22458 22473 22836
subst 22753 22754 22724 22832 22837
* 22574 1
+ 59 22793
= 22839 22840
spec 79 6901 7370
spec 22841 22215 22842
subst 22722 22749 22724 22838 22843
subst 22722 22724 22579 22747 22844
refl 22719
law 22846
subst 22721 22713 22579 22845 22847
+ 1 22716
= 22717 22849
= 22715 1
* 51 7264
+ 244 22852
* 51 7281
+ 7348 22854
= 22855 1
+ 5 22852
+ 17 22854
= 22858 25
spec 56 7264 3010
refl 22857
law 22861
subst 22859 22852 7264 22860 22862
+ 1 22854
= 22855 22864
refl 22853
law 22866
subst 22865 244 5 11160 22867
subst 22856 22857 22215 22863 22868
* 51 25
+ 7348 55
= 22870 22871
spec 15004 5 15005
spec 22872 7264 22873
subst 22851 22853 22215 22869 22874
refl 22714
law 22876
subst 22850 22712 22215 22875 22877
subst 22718 22719 22580 22848 22878
* 22575 1
+ 55 22839
= 22880 22881
spec 6137 22571 6138
spec 22882 22215 22883
subst 22577 22714 22580 22879 22884
subst 22577 22580 22502 22711 22885
* 22572 523
* 22575 2231
= 22888 22880
refl 22887
law 22890
subst 22889 523 22215 22480 22891
* 1 2231
= 22155 22893
= 741 1
+ 22571 51
+ 22574 51
= 22897 1
+ 51 6901
+ 1 22899
spec 7399 6901 7401
+ 6901 51
+ 1 22902
+ 14365 51
+ 5 22904
= 22905 8
+ 14365 1
+ 1 14365
= 22907 22908
spec 15 6901 3010
spec 22909 51 22910
refl 22903
law 22912
subst 22906 22902 22899 22911 22913
+ 22574 1
+ 5 22907
= 22915 22916
spec 22 6901 7411
spec 22917 51 22918
subst 22898 22903 22900 22914 22919
subst 22898 22900 22572 22901 22920
s 22571
= 1 22897
+ 22571 0
s 22924
+ 22574 0
s 22926
= 22927 193
add0 22571
law 22929
refl 22925
law 22931
subst 22928 22924 22571 22930 22932
addS 22571 0
law 22934
subst 22898 22925 22922 22933 22935
refl 22896
law 22937
subst 22923 22896 22922 22936 22938
= 741 193
= 643 1
* 4405 1
* 5921 5
= 22943 1
+ 55 335
+ 244 2240
= 22946 1
+ 1 335
+ 5 2240
= 22949 8
spec 7361 1 7362
refl 22948
law 22952
subst 22950 335 6901 22951 22953
+ 1 2240
= 22946 22955
refl 22945
law 22957
subst 22956 55 1 15520 22958
subst 22947 22948 22571 22954 22959
spec 11167 1 11168
subst 22944 22945 22571 22960 22961
= 643 64
refl 385
law 22964
subst 22963 380 4405 7317 22965
subst 22941 22942 22571 22962 22966
refl 522
law 22968
subst 22940 385 22571 22967 22969
subst 22895 22922 22896 22939 22970
subst 22895 22896 22572 22921 22971
refl 524
law 22973
subst 22894 522 22572 22972 22974
subst 22570 22887 22573 22892 22975
subst 22570 22573 22502 22886 22976
refl 525
law 22978
subst 22569 524 22502 22977 22979
subst 22157 22503 22166 22568 22980
subst 22157 22166 529 22498 22981
gen 22982
gen 22983
gen 22984
gen 22985
mp 534 22154 22986
intro 22987
imp 501 21021
all 22989
imp 22990 89
all 22991
imp 22992 89
imp 204 22993
all 22994
spec 22994 1 3010
spec 92 1 3010
mp 92 22996 22997
intro 22998
imp 384 21021
all 23000
imp 23001 89
all 23002
imp 23003 89
imp 234 23004
imp 22994 23005
all 23006
imp 1544 512
all 23008
imp 23009 89
all 23010
imp 23011 89
imp 97 23012
ind 22994
s 6764
* 23015 1
* 264 0
s 23017
= 23016 23018
imp 23019 89
all 23020
imp 23021 89
imp 1544 23022
all 23023
spec 23010 0 3010
spec 181 1 3010
imp 97 186
imp 262 23027
all 16565
spec 125 193 3010
spec 23029 0 23030
spec 23028 1 23031
mp 1544 23032 3010
mp 97 23033 6964
mp 180 23026 23034
intro 23035
dne 23036
intro 23037
gen 23038
mp 23024 23025 23039
intro 23040
intro 23041
mp 23013 23014 23042
spec 20296 5 20297
mp 102 23044 20299
mp 234 23045 3010
mp 204 3010 23046
* 19796 17
s 23048
= 21031 23049
imp 23050 89
all 23051
imp 23052 89
imp 7137 23053
all 23054
imp 23055 89
all 23056
imp 23057 89
* 462 5
= 23059 21205
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
all 23064
* 592 5
= 23066 21216
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
imp 2263 23073
imp 5797 23074
imp 19794 23075
imp 6287 23076
imp 4034 19844
imp 326 23078
all 23079
* 760 5
s 21241
= 23081 23082
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 234 23089
imp 2508 23090
imp 23080 23091
imp 19840 23092
all 23093
= 313 597
imp 23095 89
all 23096
imp 23097 89
= 59 765
imp 23099 89
all 23100
imp 23101 89
imp 445 23102
imp 326 23103
all 23104
* 793 5
* 19127 1
s 23107
= 23106 23108
imp 23109 89
all 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
imp 234 23115
imp 457 23116
imp 23105 23117
imp 23098 23118
all 23119
all 23120
spec 478 112 3010
spec 23121 17 23122
spec 23094 17 23123
spec 23077 5 23124
mp 441 23125 3010
mp 453 23126 3010
mp 5793 23127 5834
mp 815 23128 3010
* 21345 17
s 23130
= 21373 23131
imp 23132 89
all 23133
imp 23134 89
imp 7152 23135
all 23136
imp 23137 89
all 23138
imp 23139 89
= 7 848
imp 23141 89
all 23142
imp 23143 89
* 20049 1
* 20080 17
s 23146
= 23145 23147
imp 23148 89
all 23149
imp 23150 89
imp 23144 23151
all 23152
imp 23153 89
all 23154
imp 23155 89
* 127 23131
+ 23157 17
* 21345 23158
s 23159
= 21373 23160
imp 23161 89
all 23162
imp 23163 89
imp 7152 23164
all 23165
* 17 21205
+ 23167 1
spec 23154 23168 3010
* 793 1
= 23170 5
imp 23171 89
all 23172
imp 23173 89
s 21445
* 21080 23175
* 112 23175
+ 23177 5
* 19796 23178
s 23179
= 1 23160
* 21345 1
s 23182
* 127 23183
+ 23184 1
* 21345 23185
s 23186
* 21347 23183
= 23187 23188
* 20080 1
s 23190
* 5 23191
+ 23192 1
* 20080 23193
s 23194
* 20080 5
s 23196
* 23197 23191
= 23195 23198
all 23199
spec 489 19796 3010
spec 23200 112 23201
spec 23189 5 23202
refl 23180
law 23204
subst 23181 23180 23176 23203 23205
imp 6234 89
* 21347 23131
= 21373 23208
imp 23209 89
all 23210
imp 23211 89
* 20080 446
s 23213
= 23170 23214
imp 23215 89
all 23216
imp 23217 89
* 23214 5
= 23170 23219
imp 23220 89
all 23221
imp 23222 89
imp 23218 23223
= 21297 17
imp 23225 89
all 23226
imp 23227 89
= 21297 69
imp 23229 89
all 23230
imp 23231 89
imp 23228 23232
all 23233
* 193 590
s 23235
spec 346 23236 3010
spec 23234 21080 23237
spec 23224 23175 23238
= 23145 23214
imp 23240 89
all 23241
imp 23242 89
imp 6291 23243
spec 23244 1 3010
spec 210 1 3010
spec 209 127 23246
spec 349 1 3010
spec 348 127 23248
mp 7152 23249 3010
mp 8054 23247 23250
mp 23207 23251 3010
mp 2239 23245 23252
mp 21377 23239 23253
mp 23212 3010 23254
intro 23255
* 20080 112
s 23257
* 23214 23258
= 23145 23259
imp 23260 89
all 23261
imp 23262 89
subst 7026 1 127 3010 7028
* 848 765
s 23265
* 23266 1
= 23267 5
imp 23268 89
all 23269
imp 23270 89
* 23175 21080
= 1 23208
* 21347 1
* 1 21347
= 23274 23275
spec 66 21080 3010
spec 23276 23175 23277
refl 23176
law 23279
subst 23273 23176 23272 23278 23280
* 19097 1
= 23282 23131
imp 23283 89
all 23284
imp 23285 89
= 23267 23258
imp 23287 89
all 23288
imp 23289 89
* 23258 5
= 23267 23291
imp 23292 89
all 23293
imp 23294 89
imp 23290 23295
* 1022 798
s 23297
* 23298 1
= 23299 17
imp 23300 89
all 23301
imp 23302 89
= 23299 69
imp 23304 89
all 23305
imp 23306 89
imp 23303 23307
all 23308
spec 346 19068 3010
spec 23309 23175 23310
spec 23296 21080 23311
* 19068 17
= 23313 23175
spec 23284 17 3010
mp 23314 23315 3010
intro 23316
mp 23286 23312 23317
subst 23271 23272 23176 23281 23318
subst 23263 127 1 23264 23319
mp 23212 3010 23320
intro 23321
mp 23207 23256 23322
intro 23323
dne 23324
subst 23174 23176 23180 23206 23325
intro 23326
gen 23327
mp 23166 23169 23328
intro 23329
mp 23156 3010 23330
intro 23331
gen 23332
mp 23062 3010 23333
intro 23334
dne 23335
mp 23140 3010 23336
intro 23337
gen 23338
mp 23065 23129 23339
intro 23340
dne 23341
mp 23058 3010 23342
intro 23343
gen 23344
mp 22992 23047 23345
intro 23346
dne 23347
intro 23348
intro 23349
gen 23350
mp 23007 23043 23351
mp 22995 22999 23352
intro 23353
intro 23354
gen 23355
gen 23356
mp 521 22988 23357
intro 23358
* 17 10968
+ 23360 5
* 112 23361
s 23362
= 23363 1
* 17 17
* 5 23365
* 1 23366
+ 6434 8229
+ 23367 23368
+ 51 23369
s 430
* 23371 10968
= 1 23372
= 23372 1
+ 51 8229
+ 51 6434
* 23375 23376
+ 51 7264
* 23378 11002
= 23379 1
+ 23367 8229
+ 23376 23381
* 5 22160
+ 23383 7264
+ 11002 23384
= 23385 1
+ 6434 23381
+ 51 23387
+ 7270 23384
+ 51 23389
= 23390 313
+ 23383 1
+ 7270 23392
+ 23383 7272
= 23393 23394
+ 7859 8
+ 5 7862
= 23396 23397
all 23398
spec 34 6434 3010
spec 23399 23367 23400
spec 23395 8229 23401
refl 23388
law 23403
subst 23391 23387 23369 23402 23404
+ 11002 1
+ 51 7272
= 23406 23407
spec 5930 6434 5931
spec 23408 23381 23409
subst 23386 23388 23370 23405 23410
* 51 23376
* 8229 23376
+ 23412 23413
* 51 11002
* 7264 11002
+ 23415 23416
= 23417 1
+ 23376 23413
+ 11002 23416
= 23420 23406
= 23416 1
+ 8229 23367
+ 1 7264
= 8595 23424
spec 15 8229 3010
spec 23425 23367 23426
* 8229 6434
+ 22417 23428
* 7264 51
* 7264 7270
+ 23430 23431
= 23432 1
+ 8229 23428
+ 7264 23431
= 23435 8595
= 23431 1
* 1 23365
* 5 23438
* 5 22159
* 17 23440
= 23441 1
* 64 23365
spec 15068 23365 15069
* 59 23365
* 69 22159
* 1 22159
= 23446 23447
refl 23445
law 23449
subst 23448 59 64 15105 23450
= 1 23446
spec 84 23365 15110
subst 23452 23445 23439 23453 23450
subst 23442 23445 23443 23451 23454
subst 23442 23443 23367 23444 23455
* 17 6434
* 5 23457
* 112 7270
* 17 23459
= 23460 70
= 23459 1
* 6434 17
* 7270 1
* 5 335
= 23464 23465
spec 85 17 14890
spec 23466 17 23467
* 70 17
* 148 112
= 23470 6901
refl 23469
law 23472
subst 23471 70 6434 7329 23473
= 1 23470
spec 8270 1 8271
spec 8311 17 23476
subst 23475 23469 23457 23477 23473
subst 23462 23469 23463 23474 23478
subst 23462 23463 23438 23468 23479
refl 23458
law 23481
subst 23461 23457 23438 23480 23482
spec 8561 6434 8562
subst 23437 23458 23439 23483 23484
subst 23437 23439 23367 23456 23485
refl 23434
law 23487
subst 23436 23428 23367 23486 23488
+ 1 23431
= 23432 23490
spec 53 8229 3010
refl 23429
law 23493
subst 23491 22417 8229 23492 23494
subst 23433 23434 23423 23489 23495
* 7264 313
+ 23430 8559
= 23497 23498
* 7281 8
* 7281 5
+ 23501 8573
= 23500 23502
all 23503
spec 74 8229 3010
spec 23504 51 23505
spec 23499 6434 23506
subst 23422 23429 23423 23496 23507
subst 23422 23423 23381 23427 23508
refl 23419
law 23510
subst 23421 23413 23381 23509 23511
+ 1 23416
= 23417 23513
= 23415 1
* 51 51
* 51 6434
+ 23516 23517
* 51 7270
+ 23516 23519
= 23520 1
+ 51 23517
+ 51 23519
= 23523 313
spec 56 6434 3010
refl 23522
law 23526
subst 23524 23517 6434 23525 23527
+ 1 23519
= 23520 23529
spec 56 51 3010
refl 23518
law 23532
subst 23530 23516 51 23531 23533
subst 23521 23522 23376 23528 23534
* 51 313
+ 23516 55
= 23536 23537
spec 15004 51 15005
spec 23538 6434 23539
subst 23515 23518 23376 23535 23540
refl 23414
law 23542
subst 23514 23412 23376 23541 23543
subst 23418 23419 23382 23512 23544
* 23378 1
+ 55 8559
= 23546 23547
spec 6137 8229 6138
spec 23548 23376 23549
subst 23380 23414 23382 23545 23550
subst 23380 23382 23370 23411 23551
* 23375 480
* 23378 10968
= 23554 23546
= 10968 1
+ 6434 51
+ 1 7270
= 7272 23558
spec 15 6434 3010
spec 23559 51 23560
s 6434
= 1 11005
= 11005 1
+ 6434 0
s 23565
= 11022 193
add0 6434
law 23568
refl 23566
law 23570
subst 23567 23565 6434 23569 23571
addS 6434 0
law 23573
subst 23564 23566 23562 23572 23574
refl 23557
law 23576
subst 23563 23557 23562 23575 23577
= 10968 193
refl 480
law 23580
subst 23579 70 6434 7329 23581
subst 23556 23562 23557 23578 23582
subst 23556 23557 23376 23561 23583
refl 23553
law 23585
subst 23555 480 23376 23584 23586
* 1 10968
= 23372 23588
= 23371 1
+ 8229 51
spec 23425 51 23426
s 8229
+ 7264 51
= 1 23594
= 23594 1
+ 8229 0
s 23597
+ 7264 0
s 23599
= 23600 193
add0 8229
law 23602
refl 23598
law 23604
subst 23601 23597 8229 23603 23605
addS 8229 0
law 23607
subst 23596 23598 23593 23606 23608
refl 23591
law 23610
subst 23595 23591 23593 23609 23611
= 23371 193
refl 485
law 23614
subst 23613 69 8229 8439 23615
subst 23590 23593 23591 23612 23616
subst 23590 23591 23375 23592 23617
refl 486
law 23619
subst 23589 485 23375 23618 23620
subst 23374 23553 23377 23587 23621
subst 23374 23377 23370 23552 23622
subst 23373 486 23370 23623 23620
+ 23369 51
+ 7270 7264
+ 23383 23626
+ 23627 51
= 23628 1
+ 51 23368
+ 23367 23630
+ 23383 313
+ 51 23392
= 23632 23633
* 17 22180
+ 23635 8
+ 23635 1
+ 5 23637
= 23636 23638
all 23639
spec 34 23367 3010
spec 23640 51 23641
spec 23634 23368 23642
+ 23368 51
+ 23367 23644
+ 23626 51
+ 23383 23646
= 23647 23392
= 23646 1
+ 6434 23375
+ 7270 313
= 23651 23407
spec 23399 51 23400
spec 23652 8229 23653
+ 6434 23591
+ 7270 23594
= 23656 7272
refl 23655
law 23658
subst 23657 23591 23375 23592 23659
+ 23626 1
+ 7270 8595
= 23661 23662
+ 7859 5
+ 23664 1
= 23665 23396
all 23666
spec 23 6434 3010
spec 23667 8229 23668
spec 23663 51 23669
subst 23649 23655 23650 23660 23670
subst 23649 23650 23630 23654 23671
refl 23645
law 23673
subst 23648 23644 23630 23672 23674
+ 23627 1
+ 23383 23661
= 23676 23677
+ 23635 5
+ 23679 1
= 23680 23636
all 23681
spec 23 23367 3010
spec 23682 23368 23683
spec 23678 51 23684
subst 23629 23645 23631 23675 23685
subst 23629 23631 23370 23643 23686
s 23369
= 1 23628
+ 23369 0
s 23690
+ 23627 0
s 23692
= 23693 193
add0 23369
law 23695
refl 23691
law 23697
subst 23694 23690 23369 23696 23698
addS 23369 0
law 23700
subst 23629 23691 23688 23699 23701
refl 23625
law 23703
subst 23689 23625 23688 23702 23704
= 23363 193
= 23362 1
* 1 8229
+ 23708 5
+ 1 23709
* 17 23710
* 5 7264
+ 23712 17
+ 5 23713
* 112 23714
= 23715 1
* 17 23709
+ 70 23717
* 112 23713
+ 148 23719
= 23720 1
+ 6434 23717
+ 7270 23719
= 23723 7272
= 23719 1
* 17 23708
+ 23726 69
* 112 23712
+ 23728 430
= 23729 1
+ 23367 69
+ 23383 430
= 23732 23392
refl 23731
law 23734
subst 23733 69 8229 8439 23735
+ 1 430
= 23729 23737
= 23728 1
* 17 8229
* 1 23740
* 5 22769
= 23742 59
= 22769 1
* 8229 17
spec 8561 17 8562
* 69 17
= 22775 6901
refl 23747
law 23749
subst 23748 69 8229 8439 23750
= 1 22775
spec 8612 17 8613
subst 23752 23747 23740 23753 23750
subst 23744 23747 23745 23751 23754
subst 23744 23745 23366 23746 23755
refl 23741
law 23757
subst 23743 23740 23366 23756 23758
* 6434 8229
spec 23466 8229 23467
* 70 8229
* 148 7264
= 23763 22158
refl 23762
law 23765
subst 23764 70 6434 7329 23766
= 1 23763
spec 8311 8229 23476
subst 23768 23762 23726 23769 23766
subst 23739 23762 23760 23767 23770
subst 23739 23760 23741 23761 23771
subst 23739 23741 23367 23759 23772
refl 23727
law 23774
subst 23738 23726 23367 23773 23775
subst 23730 23731 23381 23736 23776
+ 23712 1
* 112 23778
+ 23728 335
= 23779 23780
spec 7295 23708 7296
spec 23781 5 23782
subst 23725 23727 23381 23777 23783
refl 23722
law 23785
subst 23724 23717 23381 23784 23786
+ 1 23719
= 23720 23788
refl 23718
law 23790
subst 23789 70 6434 7329 23791
subst 23721 23722 23387 23787 23792
spec 7295 1 7296
spec 7899 23709 23794
subst 23716 23718 23387 23793 23795
subst 23716 23387 23369 23402 23796
= 23362 335
= 23361 1
+ 23709 1
+ 23713 5
= 23801 1
+ 23708 13
+ 23712 8
+ 5 23778
= 23804 23805
* 17 7281
+ 23807 8
+ 23807 1
+ 5 23809
= 23808 23810
all 23811
spec 34 23708 3010
spec 23812 1 23813
spec 23806 5 23814
+ 23708 8
+ 23712 18
= 23817 23778
refl 23816
law 23819
subst 23818 8 13 21766 23820
+ 23713 1
+ 23712 25
= 23822 23823
+ 23807 5
+ 23825 1
= 23826 23808
all 23827
spec 23 23708 3010
spec 23828 5 23829
spec 23824 1 23830
subst 23802 23816 23803 23821 23831
subst 23802 23803 23710 23815 23832
= 23361 13
= 23360 1
* 5 23376
* 17 11002
= 23837 1
+ 5 23708
spec 20995 23708 20996
* 5 6434
+ 7885 23841
* 17 7270
+ 7278 23843
= 23844 1
+ 5 23841
+ 17 23843
= 23847 25
= 23843 1
* 64 17
spec 15068 17 15069
* 59 17
* 69 112
= 23853 6901
refl 23852
law 23855
subst 23854 59 64 15105 23856
= 1 23853
spec 84 17 15110
subst 23858 23852 23841 23859 23856
subst 23849 23852 23850 23857 23860
subst 23849 23850 23708 23851 23861
refl 23846
law 23863
subst 23848 23841 23708 23862 23864
+ 1 23843
= 23844 23866
refl 23842
law 23868
subst 23867 7885 5 7890 23869
subst 23845 23846 23839 23865 23870
spec 7896 6434 7902
subst 23838 23842 23839 23871 23872
subst 23838 23839 23709 23840 23873
= 23360 70
refl 481
law 23876
subst 23875 480 23376 23584 23877
subst 23835 23836 23709 23874 23878
refl 482
law 23880
subst 23834 481 23709 23879 23881
subst 23799 23800 23710 23833 23882
refl 483
law 23884
subst 23798 482 23710 23883 23885
subst 23707 23711 23369 23797 23886
refl 484
law 23888
subst 23706 483 23369 23887 23889
subst 23364 23688 23625 23705 23890
subst 23364 23625 23370 23687 23891
subst 23364 23370 486 23624 23892
gen 23893
gen 23894
gen 23895
mp 490 23359 23896
intro 23897
* 18463 5
* 19068 1
s 23900
= 23899 23901
imp 23902 89
all 23903
imp 23904 89
imp 23905 89
all 23906
imp 23907 89
= 58 446
imp 23909 89
all 23910
spec 19793 193 3010
spec 317 1 3010
mp 317 23912 23913
imp 710 186
imp 6468 23915
spec 23029 17 23030
spec 23916 112 23917
+ 193 5
= 23919 17
spec 499 5 3010
+ 6 17
= 23922 1
+ 51 13
+ 168 5
= 1 23925
= 23925 1
+ 4403 5
= 23928 1
+ 51 18
= 23930 313
refl 5928
law 23932
subst 23931 8 13 21766 23933
+ 4403 1
+ 51 25
= 23935 23936
spec 5930 5 5931
spec 23937 1 23938
subst 23929 5928 23924 23934 23939
= 23925 13
= 168 1
+ 5 51
spec 20995 51 20996
= 1 4427
= 4427 1
s 11272
= 4436 193
refl 23947
law 23949
subst 23948 11272 5 12897 23950
addS 5 0
law 23952
subst 23946 23947 6 23951 23953
refl 23943
law 23955
subst 23945 23943 6 23954 23956
subst 23942 23943 5926 23944 23957
refl 7
law 23959
subst 23941 6 5926 23958 23960
subst 23927 5927 23924 23940 23961
subst 23926 7 23924 23962 23960
+ 313 5
spec 5930 1 5931
spec 5929 5 23965
= 23922 42
= 6 1
spec 15 1 3010
spec 14 51 23969
= 1 23943
= 23943 1
s 11264
= 23947 193
refl 23973
law 23975
subst 23974 11264 1 11279 23976
addS 1 0
law 23978
subst 23972 23973 193 23977 23979
refl 11009
law 23981
subst 23971 11009 193 23980 23982
subst 23968 11009 313 23970 23983
refl 23919
law 23985
subst 23967 193 313 23984 23986
subst 23923 23964 23924 23966 23987
subst 23923 23924 7 23963 23988
subst 23923 7 17 3010 23989
mp 23920 23921 23990
intro 23991
mp 501 23918 23992
mp 1311 23993 3010
mp 2263 23914 23994
* 19935 5
s 23282
= 23996 23997
imp 23998 89
all 23999
imp 24000 89
imp 24001 89
all 24002
imp 24003 89
* 18463 1
* 18462 18462
* 18462 24006
s 24007
= 24005 24008
imp 24009 89
all 24010
= 313 18462
imp 24012 89
all 24013
imp 24014 89
spec 428 458 3010
spec 17469 446 17470
mp 6706 24017 17472
mp 19840 24018 3010
mp 24015 24016 24019
* 638 765
s 24021
* 24022 5
s 23267
= 24023 24024
imp 24025 89
all 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
* 636 19934
* 7240 24032
+ 24033 5
* 19935 24034
= 24035 23997
imp 24036 89
all 24037
imp 24038 89
* 380 18462
* 2088 24040
+ 24041 1
spec 24029 24042 3010
* 18463 24042
* 19068 24041
s 24045
= 24044 24046
spec 24037 24041 3010
= 24035 1
* 18463 24041
+ 24050 24005
* 19935 24033
+ 24052 23996
= 24053 1
+ 24050 24008
* 19934 19934
* 19934 24056
s 24057
+ 24052 24058
= 24059 1
* 591 24041
s 24061
+ 24050 24062
* 19006 24033
s 24064
+ 24052 24065
= 24066 1
+ 18463 591
* 24068 24041
s 24069
+ 19935 19006
* 24071 24033
s 24072
* 1 24033
s 24074
= 24073 24075
= 1 19097
= 19097 1
+ 380 168
* 24079 590
s 24080
+ 636 380
* 24082 597
s 24083
= 24084 1
+ 18462 591
s 24086
= 1 24071
+ 19935 1
+ 19934 1
s 24090
= 24089 24091
spec 11 18462 3010
spec 24092 591 24093
refl 24068
law 24095
subst 24088 24068 24087 24094 24096
= 24084 193
* 24082 1
+ 646 385
= 24099 24100
+ 638 5
* 24102 1
+ 13010 59
= 24103 24104
all 24105
spec 80 380 3010
spec 24106 168 24107
spec 24101 590 24108
refl 24081
law 24110
subst 24098 24080 24086 24109 24111
subst 24085 24087 24068 24097 24112
s 10423
= 19097 24114
s 1628
= 1 24082
addS 380 17
law 24118
refl 24079
law 24120
subst 24117 24079 24116 24119 24121
= 638 193
+ 636 112
= 1 24124
refl 1628
law 24126
subst 24125 1628 127 3010 24127
refl 636
law 24129
subst 24123 127 1628 24128 24130
subst 5935 24116 24079 24122 24131
refl 19068
law 24133
subst 24115 636 24079 24132 24134
subst 24078 24081 24068 24113 24135
subst 24077 19068 24068 24136 24134
refl 24070
law 24138
subst 24076 24068 19068 24137 24139
+ 24050 24061
s 24141
+ 24052 24064
s 24143
= 24144 193
= 1 24072
* 24071 1
* 19935 1
* 19006 1
+ 24148 24149
= 24147 24150
+ 24022 5
* 24152 1
* 24022 1
+ 24154 59
= 24153 24155
all 24156
spec 80 18463 3010
spec 24157 591 24158
spec 24151 24041 24159
refl 24069
law 24161
subst 24146 24069 24141 24160 24162
refl 24142
law 24164
subst 24145 24141 24069 24163 24165
addS 24050 24061
law 24167
subst 24067 24142 24070 24166 24168
subst 24067 24070 24046 24140 24169
+ 24052 193
= 24059 24171
= 1 24064
= 24064 1
* 168 2088
* 590 24040
* 24175 24176
* 597 24032
* 1 24178
= 24179 24057
* 380 7240
= 1 24181
= 24181 1
* 380 278
* 636 18236
= 24185 646
refl 24184
law 24187
subst 24186 278 590 3010 24188
+ 23712 7270
+ 8229 24190
+ 5 24191
= 1 24185
= 24185 1
+ 5 8229
* 4405 24195
* 5921 7265
= 24197 1
+ 24195 24190
+ 7265 1
+ 17 8595
= 24200 24201
spec 7867 8229 7868
spec 24202 24190 24203
* 51 24195
* 112 24195
+ 24205 24206
* 51 7265
* 127 7265
+ 24208 24209
= 24210 1
+ 24195 24206
+ 7265 24209
= 24213 24200
= 24209 1
+ 7270 23712
spec 11006 23712 11007
* 112 8229
+ 148 24218
* 127 7264
+ 146 24220
= 24221 1
+ 7270 24218
+ 7859 24220
= 24224 7862
= 24220 1
* 5 430
* 17 2230
= 24228 70
refl 24227
law 24230
subst 24229 430 7264 7363 24231
* 7270 17
* 7859 1
* 17 5545
= 24234 24235
spec 8312 112 8313
spec 24236 17 24237
* 148 17
* 146 112
= 24240 6901
refl 24239
law 24242
subst 24241 148 7270 11011 24243
= 1 24240
* 146 1
* 127 70
= 24246 24247
spec 14845 5 14846
spec 24248 17 24249
subst 24245 24239 24218 24250 24243
subst 24226 24239 24233 24244 24251
subst 24226 24233 24227 24238 24252
subst 24226 24227 23712 24232 24253
refl 24223
law 24255
subst 24225 24218 23712 24254 24256
+ 1 24220
= 24221 24258
refl 24219
law 24260
subst 24259 148 7270 11011 24261
subst 24222 24223 24216 24257 24262
* 127 25
+ 146 5545
= 24264 24265
* 446 8
+ 5240 6305
= 24267 24268
all 24269
spec 74 112 3010
spec 24270 5 24271
spec 24266 8229 24272
subst 24215 24219 24216 24263 24273
subst 24215 24216 24190 24217 24274
refl 24212
law 24276
subst 24214 24206 24190 24275 24277
+ 1 24209
= 24210 24279
= 24208 1
* 51 8229
+ 244 24282
+ 7348 22852
= 24284 1
+ 5 24282
+ 17 22852
= 24287 25
spec 56 8229 3010
refl 24286
law 24290
subst 24288 24282 8229 24289 24291
+ 1 22852
= 24284 24293
refl 24283
law 24295
subst 24294 244 5 11160 24296
subst 24285 24286 24195 24292 24297
spec 22872 8229 22873
subst 24281 24283 24195 24298 24299
refl 24207
law 24301
subst 24280 24205 24195 24300 24302
subst 24211 24212 24199 24278 24303
spec 11167 24195 11168
subst 24198 24207 24199 24304 24305
subst 24198 24199 24192 24204 24306
* 4405 278
* 5921 18236
= 24309 11165
= 18236 1
* 4403 5
* 4405 17
= 24313 1
+ 244 69
+ 7348 430
= 24316 1
+ 5 69
+ 17 430
= 24319 25
refl 24318
law 24321
subst 24320 69 8229 8439 24322
= 24316 23737
refl 24315
law 24325
subst 24324 244 5 11160 24326
subst 24317 24318 24195 24323 24327
= 22942 22945
spec 6137 17 6138
spec 24329 5 24330
subst 24314 24315 24195 24328 24331
= 18236 6434
refl 278
law 24334
subst 24333 168 4403 4450 24335
subst 24311 24312 24195 24332 24336
refl 24308
law 24338
subst 24310 278 24195 24337 24339
* 1 18236
= 24185 24341
subst 24342 380 4405 7317 24188
subst 24194 24308 24196 24340 24343
subst 24194 24196 24192 24307 24344
subst 24193 24184 24192 24345 24188
* 4403 7857
* 4405 7860
= 24348 1
+ 8229 23712
+ 7857 24350
+ 7264 23807
+ 7860 24352
= 24353 1
+ 7270 24350
+ 5 24355
+ 7859 24352
+ 17 24357
= 24358 25
= 24357 1
+ 8229 24216
+ 7859 23807
+ 7264 24362
= 24363 8595
refl 24361
law 24365
subst 24364 24216 24190 24217 24366
+ 7859 8595
+ 7264 7862
= 24368 24369
+ 14356 8
+ 14356 1
+ 5 24372
= 24371 24373
all 24374
spec 34 7270 3010
spec 24375 8229 24376
spec 24370 23712 24377
subst 24360 24361 24191 24367 24378
refl 24356
law 24380
subst 24359 24355 24191 24379 24381
spec 7864 24350 7869
subst 24354 24356 24192 24382 24383
* 51 7857
* 17 7857
+ 24385 24386
* 51 7860
* 112 7860
+ 24388 24389
= 24390 1
+ 7857 24386
+ 7860 24389
= 24393 7861
= 24389 1
+ 69 23843
* 112 7859
+ 430 24397
= 24398 1
+ 8229 23843
+ 7264 24397
= 24401 8595
= 24397 1
* 8229 112
spec 8561 112 8562
* 430 127
= 24406 6142
refl 23853
law 24408
subst 24407 69 8229 8439 24409
= 1 24406
spec 8612 112 8613
subst 24411 23853 23843 24412 24409
subst 24403 23853 24404 24410 24413
subst 24403 24404 23712 24405 24414
refl 24400
law 24416
subst 24402 23843 23712 24415 24417
+ 1 24397
= 24398 24419
refl 24396
law 24421
subst 24420 69 8229 8439 24422
subst 24399 24400 24350 24418 24423
* 112 25
+ 430 335
= 24425 24426
spec 7295 5 7296
spec 24427 7270 24428
subst 24395 24396 24350 24424 24429
refl 24392
law 24431
subst 24394 24386 24350 24430 24432
+ 1 24389
= 24390 24434
= 24388 1
+ 244 23519
* 51 7859
+ 7348 24438
= 24439 1
+ 5 23519
+ 17 24438
= 24442 25
spec 56 7270 3010
refl 24441
law 24445
subst 24443 23519 7270 24444 24446
+ 1 24438
= 24439 24448
refl 24437
law 24450
subst 24449 244 5 11160 24451
subst 24440 24441 7857 24447 24452
spec 22872 7270 22873
subst 24436 24437 7857 24453 24454
refl 24387
law 24456
subst 24435 24385 7857 24455 24457
subst 24391 24392 24351 24433 24458
spec 24329 7857 24330
subst 24349 24387 24351 24459 24460
subst 24349 24351 24192 24384 24461
* 4403 2088
* 4405 7240
= 24464 22942
refl 24463
law 24466
subst 24465 2088 7857 11175 24467
* 1 7240
= 24181 24469
refl 24175
law 24471
subst 24470 168 4403 4450 24472
subst 24183 24463 24347 24468 24473
subst 24183 24347 24192 24462 24474
subst 24183 24192 24184 24346 24475
subst 24183 24184 18462 24189 24476
subst 24182 24175 18462 24477 24472
* 19934 1
= 24479 24057
= 1 24178
= 24178 1
* 590 380
* 24483 18462
* 597 636
* 24485 19934
* 1 19934
= 24486 24487
spec 10571 380 10572
refl 24484
law 24490
subst 24488 24483 18462 24489 24491
= 1 24486
* 24485 1
* 597 646
= 24494 24495
spec 10584 380 10585
spec 24496 18462 24497
subst 24493 24484 24176 24498 24491
subst 24482 24484 24006 24492 24499
refl 24176
law 24501
subst 24481 24176 24006 24500 24502
refl 24007
law 24504
subst 24480 24006 24176 24503 24505
subst 24180 18462 24175 24478 24506
* 7240 1
* 19006 24508
* 24181 8428
= 24509 24510
* 19052 59
* 643 8344
= 24512 24513
all 24514
* 13649 59
* 952 70
= 24516 24517
all 24518
all 24519
spec 436 168 3010
spec 24520 590 24521
spec 24515 2088 24522
spec 24511 24040 24523
subst 24174 24177 24007 24507 24524
refl 24061
law 24526
subst 24173 24061 24007 24525 24527
refl 24055
law 24529
subst 24172 24007 24061 24528 24530
subst 24060 24063 24046 24170 24531
+ 24052 1
= 24053 24533
refl 24051
law 24535
subst 24534 24005 24008 3010 24536
subst 24054 24055 24046 24532 24537
+ 24033 1
* 19935 24539
+ 24052 24148
= 24540 24541
* 24022 8
+ 24023 24154
= 24543 24544
all 24545
spec 74 18463 3010
spec 24546 24041 24547
spec 24542 1 24548
subst 24049 24051 24046 24538 24549
mp 24047 24048 24550
intro 24551
mp 24039 24043 24552
intro 24553
mp 24031 3010 24554
intro 24555
gen 24556
mp 24011 24020 24557
intro 24558
dne 24559
mp 24004 3010 24560
intro 24561
gen 24562
mp 23911 23995 24563
intro 24564
dne 24565
mp 23908 3010 24566
intro 24567
gen 24568
mp 233 3010 24569
intro 24570
dne 24571
intro 24572
intro 24573
intro 24574
intro 24575
gen 24576
gen 24577
gen 24578
gen 24579
mp 479 23898 24580
intro 24581
* 2230 69
= 24583 1
* 112 83
* 112 69
* 127 24586
= 24587 1
* 112 15067
* 146 148
= 1 24590
spec 24248 70 24249
refl 432
law 24593
subst 24591 432 24589 24592 24594
= 24587 5545
= 24586 1
* 17 148
= 1 24598
= 24598 1
= 24598 70
refl 15067
law 24602
subst 24601 70 6434 7329 24603
subst 24600 23841 23708 23862 24604
subst 24599 15067 23708 24605 24603
* 17 64
= 24218 1
* 1 69
= 24227 59
refl 24609
law 24611
subst 24610 69 8229 8439 24612
* 6434 5
spec 23466 5 23467
* 70 5
= 24239 6434
refl 24616
law 24618
subst 24617 70 6434 7329 24619
= 1 24239
spec 8311 5 23476
subst 24621 24616 24607 24622 24619
subst 24608 24616 24614 24620 24623
subst 24608 24614 24609 24615 24624
subst 24608 24609 23708 24613 24625
= 24586 335
refl 83
law 24628
subst 24627 59 64 15105 24629
subst 24597 24607 23708 24626 24630
subst 24597 23708 15067 24606 24631
refl 24585
law 24633
subst 24596 83 15067 24632 24634
subst 24588 24589 432 24595 24635
spec 22784 59 22785
subst 24584 24585 432 24636 24637
gen 24638
gen 24639
gen 24640
gen 24641
mp 437 24582 24642
intro 24643
* 17 23365
s 24645
= 979 24646
imp 24647 89
all 24648
imp 24649 89
s 59
* 6 24651
= 24652 423
spec 24648 24651 3010
s 64
* 193 24655
* 1 1
* 1 24657
s 24658
= 24656 24659
* 6 5
s 24661
* 18694 24662
= 24663 1
+ 24657 24658
+ 24657 24665
+ 24657 24666
+ 1 24667
+ 1 24668
+ 1 24669
+ 51 24670
+ 51 24671
* 193 193
* 193 24673
s 24674
* 6 6
* 6 24676
s 24677
= 1 24678
= 24678 1
+ 24671 51
+ 421 422
+ 421 24682
+ 421 24683
+ 5 24684
+ 5 24685
+ 5 24686
+ 51 24687
+ 24688 51
= 24689 1
+ 24670 51
+ 51 24691
+ 24687 51
+ 51 24693
= 24694 313
= 24693 1
+ 51 24669
+ 1 24697
spec 7399 24669 7401
+ 24669 51
+ 1 24700
+ 24686 51
+ 5 24702
= 24703 8
= 24702 1
+ 51 24668
+ 1 24706
spec 7399 24668 7401
+ 24668 51
+ 1 24709
+ 24685 51
+ 5 24711
= 24712 8
= 24711 1
+ 51 24667
+ 1 24715
spec 7399 24667 7401
+ 24667 51
+ 1 24718
+ 24684 51
+ 5 24720
= 24721 8
= 24720 1
+ 51 24666
+ 24657 24724
+ 421 313
+ 421 1
+ 51 24727
= 24726 24728
+ 23365 8
+ 23365 1
+ 5 24731
= 24730 24732
all 24733
spec 34 24657 3010
spec 24734 51 24735
spec 24729 24666 24736
+ 24666 51
+ 24657 24738
+ 24683 51
+ 421 24740
= 24741 24727
= 24740 1
+ 51 24665
+ 24657 24744
spec 24729 24665 24736
+ 24665 51
+ 24657 24747
+ 24682 51
+ 421 24749
= 24750 24727
= 24749 1
+ 51 24658
+ 24657 24753
spec 24729 24658 24736
+ 24658 51
+ 24657 24756
+ 422 51
+ 421 24758
= 24759 24727
+ 422 1
+ 1 422
= 24761 24762
spec 15 24658 3010
spec 24763 51 24764
refl 24757
law 24766
subst 24760 24756 24753 24765 24767
+ 24682 1
+ 421 24761
= 24769 24770
+ 23365 5
+ 24772 1
= 24773 24730
all 24774
spec 23 24657 3010
spec 24775 24658 24776
spec 24771 51 24777
subst 24752 24757 24754 24768 24778
subst 24752 24754 24744 24755 24779
refl 24748
law 24781
subst 24751 24747 24744 24780 24782
+ 24683 1
+ 421 24769
= 24784 24785
spec 24775 24665 24776
spec 24786 51 24787
subst 24743 24748 24745 24783 24788
subst 24743 24745 24724 24746 24789
refl 24739
law 24791
subst 24742 24738 24724 24790 24792
+ 24684 1
+ 421 24784
= 24794 24795
spec 24775 24666 24776
spec 24796 51 24797
subst 24723 24739 24725 24793 24798
subst 24723 24725 24715 24737 24799
refl 24719
law 24801
subst 24722 24718 24715 24800 24802
+ 24685 1
+ 5 24794
= 24804 24805
spec 22 24667 7411
spec 24806 51 24807
subst 24714 24719 24716 24803 24808
subst 24714 24716 24706 24717 24809
refl 24710
law 24811
subst 24713 24709 24706 24810 24812
+ 24686 1
+ 5 24804
= 24814 24815
spec 22 24668 7411
spec 24816 51 24817
subst 24705 24710 24707 24813 24818
subst 24705 24707 24697 24708 24819
refl 24701
law 24821
subst 24704 24700 24697 24820 24822
+ 24687 1
+ 5 24814
= 24824 24825
spec 22 24669 7411
spec 24826 51 24827
subst 24696 24701 24698 24823 24828
subst 24696 24698 24671 24699 24829
refl 24692
law 24831
subst 24695 24691 24671 24830 24832
+ 24688 1
+ 51 24824
= 24834 24835
spec 5930 24670 5931
spec 24836 51 24837
subst 24690 24692 24672 24833 24838
s 24671
= 1 24689
+ 24671 0
s 24842
+ 24688 0
s 24844
= 24845 193
add0 24671
law 24847
refl 24843
law 24849
subst 24846 24842 24671 24848 24850
addS 24671 0
law 24852
subst 24690 24843 24840 24851 24853
refl 24681
law 24855
subst 24841 24681 24840 24854 24856
= 24678 193
= 24677 1
+ 1 24657
+ 1 24860
+ 51 24861
* 313 24862
+ 5 421
+ 5 24864
+ 51 24865
* 5926 24866
= 24867 1
+ 1 24666
+ 24862 24869
+ 5 24683
+ 24866 24871
= 24872 1
+ 24861 24869
+ 51 24874
+ 24865 24871
+ 51 24876
= 24877 313
= 24876 1
+ 24860 24869
+ 1 24880
+ 24864 24871
+ 5 24882
= 24883 8
= 24882 1
+ 24657 24869
+ 1 24886
+ 421 24871
+ 5 24888
= 24889 8
+ 421 8
+ 5 24727
= 24891 24892
spec 24734 1 24735
spec 24893 24666 24894
refl 24887
law 24896
subst 24890 24886 24668 24895 24897
+ 24864 1
= 24899 24892
spec 22 24657 7411
spec 24900 24869 24901
subst 24885 24887 24669 24898 24902
refl 24881
law 24904
subst 24884 24880 24669 24903 24905
+ 24865 1
+ 5 24899
= 24907 24908
spec 22 24860 7411
spec 24909 24869 24910
subst 24879 24881 24670 24906 24911
refl 24875
law 24913
subst 24878 24874 24670 24912 24914
+ 24866 1
+ 51 24907
= 24916 24917
spec 5930 24861 5931
spec 24918 24869 24919
subst 24873 24875 24671 24915 24920
* 51 24862
* 1 24862
+ 24922 24923
* 51 24866
* 5 24866
+ 24925 24926
= 24927 1
+ 24862 24923
+ 24866 24926
= 24930 24916
= 24926 1
* 1 24861
+ 52 24933
* 5 24865
+ 7885 24935
= 24936 1
+ 1 24933
+ 5 24935
= 24939 8
= 24935 1
* 1 24860
+ 24657 24942
* 5 24864
+ 421 24944
= 24945 24727
* 5 8
+ 421 59
= 24947 24948
spec 73 1 21648
spec 24949 24657 24950
refl 24943
law 24952
subst 24946 24942 24665 24951 24953
spec 24949 24860 24950
subst 24941 24943 24666 24954 24955
refl 24938
law 24957
subst 24940 24933 24666 24956 24958
+ 1 24935
= 24936 24960
refl 24934
law 24962
subst 24961 52 1 12904 24963
subst 24937 24938 24869 24959 24964
spec 21662 24861 21663
subst 24932 24934 24869 24965 24966
refl 24929
law 24968
subst 24931 24923 24869 24967 24969
+ 1 24926
= 24927 24971
= 24925 1
* 51 24861
+ 23516 24974
* 51 24865
+ 23516 24976
= 24977 1
+ 51 24974
+ 51 24976
= 24980 313
= 24976 1
* 51 24860
+ 55 24983
* 51 24864
+ 244 24985
= 24986 1
+ 1 24983
+ 5 24985
= 24989 8
= 24985 1
* 51 24657
+ 55 24992
* 51 421
+ 244 24994
= 24995 1
+ 1 24992
+ 5 24994
= 24998 8
spec 56 24657 3010
refl 24997
law 25001
subst 24999 24992 24657 25000 25002
+ 1 24994
= 24995 25004
refl 24993
law 25006
subst 25005 55 1 15520 25007
subst 24996 24997 24860 25003 25008
spec 15004 1 15005
spec 15003 24657 25010
subst 24991 24993 24860 25009 25011
refl 24988
law 25013
subst 24990 24983 24860 25012 25014
+ 1 24985
= 24986 25016
refl 24984
law 25018
subst 25017 55 1 15520 25019
subst 24987 24988 24861 25015 25020
spec 15003 24860 25010
subst 24982 24984 24861 25021 25022
refl 24979
law 25024
subst 24981 24974 24861 25023 25025
+ 1 24976
= 24977 25027
refl 24975
law 25029
subst 25028 23516 51 23531 25030
subst 24978 24979 24862 25026 25031
spec 23538 24861 23539
subst 24973 24975 24862 25032 25033
refl 24924
law 25035
subst 24972 24922 24862 25034 25036
subst 24928 24929 24870 24970 25037
spec 6137 1 6138
spec 6136 24862 25039
subst 24868 24924 24870 25038 25040
subst 24868 24870 24671 24921 25041
* 313 24673
* 5926 24676
= 25044 6134
= 24676 1
* 313 313
* 5926 5926
= 25048 1
+ 313 24860
spec 5929 24860 23965
* 1 313
+ 23536 25052
* 51 5926
* 5 5926
+ 25054 25055
= 25056 1
+ 313 25052
+ 5926 25055
= 25059 5927
= 25055 1
+ 52 24657
+ 7885 421
+ 1 421
= 25063 25064
refl 25062
law 25066
subst 25065 52 1 12904 25067
spec 21662 1 21663
subst 25061 25062 24860 25068 25069
refl 25058
law 25071
subst 25060 25052 24860 25070 25072
+ 1 25055
= 25056 25074
= 25054 1
+ 23516 244
= 25077 1
+ 51 55
+ 51 244
= 25080 313
refl 25079
law 25082
subst 25081 55 1 15520 25083
+ 1 244
= 25077 25085
refl 23537
law 25087
subst 25086 23516 51 23531 25088
subst 25078 25079 313 25084 25089
spec 23538 1 23539
subst 25076 23537 313 25090 25091
refl 25053
law 25093
subst 25075 23536 313 25092 25094
subst 25057 25058 25050 25073 25095
spec 6136 313 25039
subst 25049 25053 25050 25096 25097
subst 25049 25050 24862 25051 25098
* 313 193
* 5926 6
= 25101 6134
refl 25100
law 25103
subst 25102 193 313 23984 25104
* 1 6
= 24676 25106
refl 24673
law 25108
subst 25107 193 313 23984 25109
subst 25046 25100 25047 25105 25110
subst 25046 25047 24862 25099 25111
refl 25043
law 25113
subst 25045 24673 24862 25112 25114
* 1 24676
= 24677 25116
refl 24674
law 25118
subst 25117 193 313 23984 25119
subst 24859 25043 24863 25115 25120
subst 24859 24863 24671 25042 25121
refl 24675
law 25123
subst 24858 24674 24671 25122 25124
subst 24680 24840 24681 24857 25125
subst 24680 24681 24672 24839 25126
subst 24679 24675 24672 25127 25124
+ 51 313
+ 51 24860
* 25129 25130
+ 51 5926
+ 51 24864
* 25132 25133
= 25134 1
+ 1 24869
+ 51 25136
+ 25130 25137
+ 5 24871
+ 51 25139
+ 25133 25140
= 25141 1
+ 24860 25137
+ 51 25143
+ 24864 25140
+ 51 25145
= 25146 313
= 25145 1
+ 24657 25137
+ 1 25149
+ 421 25140
+ 5 25151
= 25152 8
= 25151 1
+ 24657 25136
+ 51 25155
+ 421 25139
+ 51 25157
= 25158 313
= 25157 1
spec 24893 24869 24894
subst 25160 24887 24669 24898 25161
refl 25156
law 25163
subst 25159 25155 24669 25162 25164
spec 24729 25136 24736
subst 25154 25156 24697 25165 25166
refl 25150
law 25168
subst 25153 25149 24697 25167 25169
spec 24900 25137 24901
subst 25148 25150 24698 25170 25171
subst 25148 24698 24671 24699 25172
refl 25144
law 25174
subst 25147 25143 24671 25173 25175
+ 25133 1
+ 51 24899
= 25177 25178
spec 5930 24860 5931
spec 25179 25137 25180
subst 25142 25144 24672 25176 25181
* 51 25130
* 313 25130
+ 25183 25184
* 51 25133
* 5926 25133
+ 25186 25187
= 25188 1
+ 25130 25184
+ 25133 25187
= 25191 25177
= 25187 1
+ 1 24665
+ 25130 25194
+ 5 24682
+ 25133 25196
= 25197 1
+ 24860 25194
+ 51 25199
+ 24864 25196
+ 51 25201
= 25202 313
= 25201 1
+ 24657 25194
+ 1 25205
+ 421 25196
+ 5 25207
= 25208 8
spec 24893 24665 24894
refl 25206
law 25211
subst 25209 25205 24869 25210 25212
spec 24900 25194 24901
subst 25204 25206 25136 25213 25214
refl 25200
law 25216
subst 25203 25199 25136 25215 25217
spec 25179 25194 25180
subst 25198 25200 25137 25218 25219
* 1 25130
+ 25183 25221
* 5 25133
+ 25186 25223
= 25224 1
+ 25130 25221
+ 25133 25223
= 25227 25177
= 25223 1
+ 52 24942
+ 7885 24944
= 25231 1
+ 1 24942
+ 5 24944
= 25234 8
refl 25233
law 25236
subst 25235 24942 24665 24951 25237
+ 1 24944
= 25231 25239
refl 25230
law 25241
subst 25240 52 1 12904 25242
subst 25232 25233 25194 25238 25243
spec 21662 24860 21663
subst 25229 25230 25194 25244 25245
refl 25226
law 25247
subst 25228 25221 25194 25246 25248
+ 1 25223
= 25224 25250
= 25186 1
+ 23516 24983
+ 23516 24985
= 25254 1
+ 51 24983
+ 51 24985
= 25257 313
refl 25256
law 25259
subst 25258 24983 24860 25012 25260
= 25254 25016
refl 25253
law 25263
subst 25262 23516 51 23531 25264
subst 25255 25256 25130 25261 25265
spec 23538 24860 23539
subst 25252 25253 25130 25266 25267
refl 25222
law 25269
subst 25251 25183 25130 25268 25270
subst 25225 25226 25195 25249 25271
spec 6136 25130 25039
subst 25193 25222 25195 25272 25273
subst 25193 25195 25137 25220 25274
refl 25190
law 25276
subst 25192 25184 25137 25275 25277
+ 1 25187
= 25188 25279
refl 25185
law 25281
subst 25280 25183 25130 25268 25282
subst 25189 25190 25138 25278 25283
* 25132 1
+ 55 6134
= 25285 25286
spec 6137 313 6138
spec 25287 25130 25288
subst 25135 25185 25138 25284 25289
subst 25135 25138 24672 25182 25290
* 193 1
s 25292
* 25129 25293
* 25132 24662
= 25295 25285
= 24662 1
+ 24860 51
+ 24864 51
= 25299 1
+ 51 24657
+ 1 25301
spec 7399 24657 7401
+ 24657 51
+ 1 25304
+ 421 51
+ 5 25306
= 25307 8
= 24727 25064
spec 15 24657 3010
spec 25309 51 25310
refl 25305
law 25312
subst 25308 25304 25301 25311 25313
spec 24900 51 24901
subst 25300 25305 25302 25314 25315
subst 25300 25302 25130 25303 25316
s 24860
= 1 25299
+ 24860 0
s 25320
+ 24864 0
s 25322
= 25323 193
add0 24860
law 25325
refl 25321
law 25327
subst 25324 25320 24860 25326 25328
addS 24860 0
law 25330
subst 25300 25321 25318 25329 25331
refl 25298
law 25333
subst 25319 25298 25318 25332 25334
= 24662 193
= 24661 1
* 313 1
* 5926 5
= 25339 1
+ 55 24657
+ 244 421
= 25342 25064
refl 25341
law 25344
subst 25343 55 1 15520 25345
spec 6136 1 25039
subst 25340 25341 24860 25346 25347
= 24661 64
refl 25292
law 25350
subst 25349 193 313 23984 25351
subst 25337 25338 24860 25348 25352
refl 25293
law 25354
subst 25336 25292 24860 25353 25355
subst 25297 25318 25298 25335 25356
subst 25297 25298 25130 25317 25357
refl 25294
law 25359
subst 25296 25293 25130 25358 25360
* 1 24662
= 24663 25362
s 193
= 18694 1
+ 313 51
+ 5926 51
= 25367 1
+ 51 11009
+ 51 23943
= 25370 313
refl 25369
law 25372
subst 25371 11009 313 23970 25373
spec 5929 51 23965
subst 25368 25369 25129 25374 25375
s 313
= 1 25367
+ 313 0
s 25379
+ 5926 0
s 25381
= 25382 193
add0 313
law 25384
refl 25380
law 25386
subst 25383 25379 313 25385 25387
addS 313 0
law 25389
subst 25368 25380 25377 25388 25390
refl 25366
law 25392
subst 25378 25366 25377 25391 25393
= 18694 193
refl 25364
law 25396
subst 25395 193 313 23984 25397
subst 25365 25377 25366 25394 25398
subst 25365 25366 25129 25376 25399
* 25364 25293
refl 25401
law 25402
subst 25363 25364 25129 25400 25403
subst 24664 25294 25131 25361 25404
subst 24664 25131 24672 25291 25405
subst 24664 24672 24675 25128 25406
subst 24660 193 5 7117 25407
mp 24653 24654 25408
intro 25409
mp 24650 3010 25410
intro 25411
gen 25412
mp 196 7095 25413
intro 25414
dne 25415
intro 25416
gen 25417
mp 429 24644 25418
intro 25419
mp 192 11485 7031
intro 25421
gen 25422
mp 420 25420 25423
intro 25424
imp 407 89
all 25426
= 20317 17
imp 25428 89
all 25429
imp 25430 89
imp 25431 89
imp 691 25432
imp 25433 89
imp 25434 89
all 25435
imp 25436 89
* 193 5
spec 397 25438 3010
spec 25437 17 25439
imp 699 89
all 25441
imp 25442 89
spec 25441 1 3010
imp 20324 699
* 459 1
+ 25446 5
= 25447 590
imp 25448 89
all 25449
imp 25450 89
imp 25451 89
imp 18201 25452
imp 25453 89
imp 25454 18210
all 25455
= 400 597
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
imp 268 25461
imp 25462 89
= 597 270
imp 25464 89
all 25465
imp 25466 89
imp 25467 89
imp 268 25468
imp 25469 89
imp 25463 25470
all 25471
all 25472
spec 411 112 3010
spec 25473 17 25474
spec 25456 5 25475
spec 25445 1 25476
mp 407 25477 3010
mp 277 25444 25478
intro 25479
mp 25443 3010 25480
intro 25481
gen 25482
mp 25427 25440 25483
intro 25484
dne 25485
gen 25486
gen 25487
gen 25488
mp 418 25425 25489
intro 25490
mp 406 3010 20463
intro 25492
dne 25493
mp 268 3010 25494
mp 404 3010 3010
intro 25496
intro 25497
mp 406 3010 25498
intro 25499
dne 25500
spec 542 1 3010
= 1 20476
subst 25503 400 127 3010 20484
subst 6755 400 270 20485 25504
mp 271 25502 25505
intro 25506
mp 544 3010 25507
intro 25508
gen 25509
mp 403 25501 25510
intro 25511
dne 25512
mp 274 25495 25513
intro 25514
intro 25515
gen 25516
gen 25517
gen 25518
gen 25519
mp 412 25491 25520
intro 25521
= 386 168
imp 25523 89
all 25524
imp 25525 89
imp 25526 89
imp 384 25527
imp 25528 89
imp 25529 89
all 25530
imp 25531 89
imp 396 25532
all 25533
= 7122 0
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
imp 7121 25539
imp 25540 89
imp 25541 89
all 25542
imp 25543 89
ind 396
+ 58 0
= 25546 0
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 317 25551
imp 25552 89
spec 25542 0 3010
mp 317 3010 23913
* 193 0
+ 25556 0
= 25557 0
spec 25548 0 3010
* 6 0
+ 25560 0
= 25561 1
mul0 193
law 25563
add0 25556
law 25565
subst 25562 25556 0 25564 25566
mp 25558 25559 25567
intro 25568
mp 25550 25555 25569
intro 25570
mp 25553 25554 25571
intro 25572
mp 25544 25545 25573
+ 646 5
= 25575 380
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
imp 7137 25580
imp 25581 89
imp 25582 89
all 25583
imp 25584 89
mp 390 3010 3010
intro 25586
intro 25587
mp 392 3010 25588
intro 25589
dne 25590
+ 13010 5
= 25592 636
imp 25593 89
all 25594
imp 25595 89
imp 25596 89
imp 7152 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
= 6 380
imp 25603 89
= 11979 636
imp 25605 89
all 25606
imp 25607 89
+ 646 168
= 25609 380
imp 25610 89
all 25611
imp 25612 89
imp 25613 89
imp 25608 25614
imp 25615 89
spec 25600 6 3010
imp 23942 89
imp 25618 12049
imp 5159 25619
spec 210 6 3010
spec 25620 380 25621
mp 19678 25622 3010
mp 25604 25623 3010
mp 25608 3010 25624
+ 385 6
= 25626 168
spec 25611 1 3010
+ 643 168
= 25629 1
s 386
s 20506
= 25632 193
refl 25631
law 25634
subst 25633 386 17 3010 25635
addS 385 5
law 25637
subst 25630 25631 168 25636 25638
mp 25627 25628 25639
intro 25640
mp 25613 25625 25641
intro 25642
mp 25616 25617 25643
intro 25644
mp 25602 3010 25645
intro 25646
+ 646 0
= 25648 380
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
imp 6710 25653
imp 25654 89
spec 25600 0 3010
spec 317 112 3010
mp 6710 3010 25657
* 380 193
+ 25659 0
= 25660 168
spec 25650 193 3010
+ 20899 0
= 25663 1
+ 385 380
= 20745 1
+ 64 1
+ 64 168
= 25667 25668
= 1 636
= 1 168
refl 6
law 25672
subst 25671 6 380 3010 25673
refl 380
law 25675
subst 25670 380 6 25674 25676
+ 58 6
refl 25678
law 25679
subst 25669 6 380 25677 25680
subst 25666 25626 168 25639 25681
mulS 380 1
law 25683
add0 25659
law 25685
subst 25664 25659 25665 25684 25686
subst 25664 25665 168 25682 25687
mp 25661 25662 25688
intro 25689
mp 25652 25658 25690
intro 25691
mp 25655 25656 25692
intro 25693
mp 25602 3010 25694
intro 25695
mp 25604 25647 25696
intro 25697
dne 25698
mp 25602 3010 25699
intro 25700
gen 25701
mp 389 25591 25702
intro 25703
dne 25704
intro 25705
mp 392 3010 20637
intro 25707
dne 25708
mp 384 25706 25709
mp 25585 3010 25710
intro 25711
gen 25712
mp 395 3010 25713
intro 25714
dne 25715
intro 25716
gen 25717
mp 25534 25574 25718
gen 25719
mp 398 25522 25720
intro 25721
imp 12054 365
imp 326 25723
all 25724
imp 25725 369
imp 25726 89
imp 25727 89
imp 326 25728
imp 25729 89
imp 25730 89
all 25731
imp 25732 89
imp 377 25733
all 25734
imp 11419 365
imp 326 25736
all 25737
imp 25738 200
imp 25739 89
imp 25740 89
imp 326 25741
imp 25742 89
imp 25743 89
all 25744
imp 25745 89
ind 377
= 59 168
imp 25748 89
all 25749
imp 25750 89
imp 11419 25751
imp 326 25752
all 25753
imp 102 89
imp 25754 25755
imp 25756 89
imp 25757 89
imp 317 25758
imp 25759 89
spec 25744 193 3010
= 313 0
imp 25762 89
all 25763
imp 25764 89
spec 181 0 3010
spec 6719 1 6720
spec 6718 0 25767
mp 326 25768 3010
mp 11419 25769 3010
mp 25765 25766 25770
intro 25771
dne 25772
intro 25773
intro 25774
gen 25775
mp 25754 3010 25776
mp 102 25777 20299
intro 25778
mp 25757 25555 25779
intro 25780
mp 25760 25761 25781
intro 25782
mp 25746 25747 25783
= 8 636
imp 25785 89
all 25786
imp 25787 89
imp 25788 365
imp 326 25789
all 25790
imp 710 89
imp 25791 25792
imp 25793 89
imp 25794 89
imp 326 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
* 5 168
= 313 25801
imp 25802 89
all 25803
imp 25804 89
= 59 7218
imp 25806 89
all 25807
imp 25808 89
imp 12054 25809
imp 326 25810
all 25811
= 113 25801
imp 25813 89
all 25814
imp 25815 89
imp 25816 89
imp 25812 25817
imp 25818 89
imp 25819 89
imp 25805 25820
imp 25821 89
spec 25798 25106 3010
spec 333 1 3010
spec 332 6 25824
mp 326 25825 3010
spec 317 5 3010
mp 7051 25826 25827
mp 25805 3010 25828
imp 25671 89
= 70 112
imp 25831 89
all 25832
imp 25833 89
= 70 148
imp 25835 89
all 25836
imp 25837 89
imp 25834 25838
spec 346 1 3010
spec 345 5 25840
spec 25839 168 25841
imp 445 494
imp 326 25843
spec 25844 1 3010
mp 326 25845 3010
spec 348 17 23248
spec 209 168 23246
mp 12054 25848 3010
mp 25830 25849 3010
mp 384 25847 25850
mp 361 25846 25851
mp 365 25842 25852
mp 25809 3010 25853
intro 25854
= 64 25801
spec 25807 5 3010
= 6434 7218
subst 7026 1 168 3010 7028
= 385 10815
spec 66 168 3010
spec 25860 5 25861
subst 25858 168 1 25859 25862
mp 25856 25857 25863
intro 25864
mp 25809 3010 25865
intro 25866
mp 25830 25855 25867
intro 25868
dne 25869
intro 25870
intro 25871
gen 25872
mp 25812 3010 25873
= 8 25801
imp 25875 89
all 25876
imp 25877 89
spec 19476 1 19477
spec 21119 25106 25879
mp 121 25880 3010
spec 356 1 3010
spec 355 6 25882
mp 7051 25883 25827
mp 25878 25881 25884
mp 25816 25874 25885
intro 25886
mp 25819 25829 25887
intro 25888
mp 25822 25823 25889
intro 25890
intro 25891
mp 121 3010 3010
intro 25893
intro 25894
mp 370 3010 25895
intro 25896
dne 25897
mp 121 25892 25898
intro 25899
mp 368 3010 3010
intro 25901
intro 25902
mp 370 3010 25903
intro 25904
dne 25905
mp 368 25900 25906
intro 25907
mp 371 3010 3010
intro 25909
intro 25910
mp 373 3010 25911
intro 25912
dne 25913
mp 371 25908 25914
intro 25915
mp 373 3010 19643
intro 25917
dne 25918
mp 326 25916 25919
intro 25920
mp 374 25921 3010
mp 25800 3010 25922
intro 25923
gen 25924
mp 376 3010 25925
intro 25926
dne 25927
intro 25928
gen 25929
mp 25735 25784 25930
gen 25931
mp 379 25722 25932
intro 25933
+ 7278 1
= 25935 69
imp 25936 89
all 25937
imp 25938 89
= 25 7278
imp 25940 89
all 25941
imp 25942 89
= 113 7280
imp 25944 89
all 25945
imp 25946 89
+ 7280 1
= 25948 5
imp 25949 89
all 25950
imp 25951 89
imp 25952 121
imp 25947 25953
spec 21120 7885 21121
spec 25954 59 25955
= 5 7885
spec 3940 7885 3941
= 1 7278
refl 7885
law 25960
subst 25959 7885 5 7890 25961
mp 25957 25958 25962
mp 25943 25956 25963
= 25948 148
imp 25965 89
all 25966
imp 25967 89
imp 326 25968
imp 5793 25969
= 147 2240
imp 25971 89
all 25972
imp 25973 89
imp 108 25974
imp 5797 25975
all 25976
= 5808 148
imp 25978 89
all 25979
imp 25980 89
imp 108 25981
imp 2560 25982
all 25983
all 25984
spec 157 5 3010
spec 25985 5 25986
spec 25977 51 25987
spec 25970 1 25988
mp 12617 25989 19672
mp 326 25990 3010
mp 25939 25964 25991
intro 25992
gen 25993
gen 25994
mp 357 25934 25995
intro 25996
+ 4427 1
= 25998 23943
imp 25999 89
all 26000
imp 26001 89
= 4369 18
imp 26003 89
all 26004
imp 26005 89
imp 26006 2534
all 26007
spec 166 5 3010
spec 26008 1 26009
spec 164 51 26010
= 169 23943
imp 26012 89
all 26013
imp 26014 89
= 25998 168
imp 26016 89
all 26017
imp 26018 89
+ 4432 1
= 26020 380
imp 26021 89
all 26022
imp 26023 89
= 26020 5
imp 26025 89
all 26026
imp 26027 89
imp 5159 26028
imp 26024 26029
+ 5936 1
= 26031 17
imp 26032 89
all 26033
imp 26034 89
= 26031 5
imp 26036 89
all 26037
imp 26038 89
imp 108 26039
imp 26035 26040
all 26041
spec 125 23943 3010
spec 26042 6 26043
spec 26030 11009 26044
= 23943 6
imp 23946 26028
spec 110 23943 3010
spec 26047 6 26048
subst 25671 6 5926 23958 25673
subst 23946 5926 6 26050 23944
mp 26046 26049 26051
mp 26019 26045 26052
= 7 23943
imp 26054 89
all 26055
imp 26056 89
imp 186 5159
imp 6763 26058
spec 16568 193 16569
spec 26059 11009 26060
mp 173 26061 3010
= 193 11009
imp 23968 186
spec 110 193 3010
spec 26064 11009 26065
subst 23971 11009 313 23970 23982
subst 23968 313 11009 26067 23984
mp 26063 26066 26068
mp 26057 26062 26069
mp 26015 26053 26070
mp 26002 26011 26071
intro 26072
gen 26073
gen 26074
mp 350 25997 26075
intro 26076
= 5545 430
imp 26078 89
all 26079
imp 26080 89
* 112 64
= 26082 69
spec 26079 64 3010
* 127 8229
= 26085 1
* 335 5
* 2240 17
= 26088 6434
refl 26087
law 26090
subst 26089 335 17 3010 26091
= 1 26088
spec 14845 1 14846
spec 8269 5 26094
subst 26093 26087 26082 26095 26091
subst 26086 26087 69 26092 26096
mp 26083 26084 26097
intro 26098
mp 26081 3010 26099
intro 26100
gen 26101
mp 338 3010 26102
intro 26103
dne 26104
intro 26105
gen 26106
gen 26107
gen 26108
mp 347 26077 26109
intro 26110
+ 23516 1
= 26112 69
imp 26113 89
all 26114
imp 26115 89
= 313 23516
imp 26117 89
all 26118
imp 26119 89
= 26112 5
imp 26121 89
all 26122
imp 26123 89
imp 26124 326
imp 26120 26125
spec 6719 23516 6720
spec 26126 59 26127
= 51 23516
= 51 1
imp 26130 326
spec 110 51 3010
spec 26131 23516 26132
= 1 23516
refl 23516
law 26135
subst 26134 23516 51 23531 26136
mp 26129 26133 26137
mp 26120 26128 26138
= 26112 148
imp 26140 89
all 26141
imp 26142 89
imp 326 26143
imp 571 26144
= 21164 2240
imp 26146 89
all 26147
imp 26148 89
imp 108 26149
imp 441 26150
all 26151
spec 21179 5 21180
spec 26152 51 26153
spec 26145 1 26154
mp 322 26155 3010
mp 326 26156 3010
mp 26116 26139 26157
intro 26158
intro 26159
gen 26160
gen 26161
mp 334 26111 26162
intro 26163
gen 7057
mp 318 26164 26165
intro 26166
= 51 251
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 249 26172
imp 26173 89
= 51 270
imp 26175 89
all 26176
imp 26177 89
imp 26178 89
imp 268 26179
imp 26180 89
= 51 289
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
imp 287 26186
imp 26187 89
imp 26181 26188
imp 262 26189
all 26190
all 26191
imp 26174 89
imp 26192 26193
imp 26194 89
imp 26195 89
imp 26174 26196
imp 26197 89
imp 26198 89
all 26199
imp 26200 89
spec 310 51 3010
s 23516
= 243 26203
imp 26204 89
all 26205
imp 26206 89
* 1 26203
+ 26208 51
= 51 26209
imp 26210 89
all 26211
imp 26212 89
imp 26213 89
imp 26207 26214
imp 26215 89
* 168 51
s 26217
= 7 26218
imp 26219 89
all 26220
imp 26221 89
* 1 26218
+ 26223 5
= 51 26224
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
imp 26222 26229
imp 26230 89
* 281 51
s 26232
= 280 26233
imp 26234 89
all 26235
imp 26236 89
* 1 26233
+ 26238 278
= 51 26239
imp 26240 89
all 26241
imp 26242 89
imp 26243 89
imp 26237 26244
imp 26245 89
imp 26231 26246
imp 262 26247
all 26248
all 26249
imp 26216 89
imp 26250 26251
imp 26252 89
imp 26253 89
imp 26216 26254
imp 26255 89
spec 26199 51 3010
+ 242 0
= 26258 26203
spec 26205 0 3010
= 26258 1
= 1 26203
= 26203 1
= 26203 193
refl 26203
law 26265
subst 26264 23516 51 23531 26266
subst 26263 242 6109 6159 26267
subst 26262 26203 6109 26268 26266
+ 6109 0
add0 6109
law 26271
= 26258 11264
refl 26258
law 26274
subst 26273 242 6109 6159 26275
subst 26261 26270 6109 26272 26276
subst 26261 6109 26203 26269 26277
mp 26259 26260 26278
intro 26279
mp 26207 3010 26280
* 0 26203
+ 26282 51
= 51 26283
spec 26211 0 3010
= 1 26283
= 26283 1
+ 0 51
spec 3 51 3010
= 26283 11009
= 26282 1
* 0 6109
spec 49 6109 3010
= 26282 48
refl 26282
law 26295
subst 26294 26203 6109 26268 26296
subst 26291 26292 0 26293 26297
refl 26283
law 26299
subst 26290 26282 0 26298 26300
subst 26287 26288 51 26289 26301
subst 26286 26283 51 26302 26300
mp 26284 26285 26303
intro 26304
mp 26213 26281 26305
intro 26306
mp 26216 3010 26307
mp 26250 3010 19721
mp 26216 26309 26307
intro 26310
mp 26253 26308 26311
intro 26312
mp 26256 26257 26313
intro 26314
mp 26201 26202 26315
intro 26316
mp 312 26167 26317
intro 26318
mp 186 3010 20974
intro 26320
dne 26321
intro 26322
gen 26323
gen 26324
mp 241 26319 26325
intro 26326
imp 7026 89
spec 209 5 23246
mp 204 26329 11236
subst 7026 1 5 3010 7028
mp 104 3942 26331
mp 108 3010 26332
intro 26333
mp 26328 26330 26334
intro 26335
gen 26336
gen 26337
mp 237 26327 26338
intro 26339
imp 117 89
= 221 220
* 112 193
= 220 26343
imp 26344 12094
imp 1311 26345
= 26343 221
imp 26347 2246
imp 2534 26348
all 26349
spec 226 5 3010
spec 26350 17 26351
spec 26346 1 26352
imp 25792 445
spec 206 17 3010
spec 26354 5 26355
mp 26341 26356 3010
mp 457 26353 26357
* 112 6
= 1 26359
refl 220
law 26361
subst 26360 220 221 3010 26362
mp 26342 26358 26363
subst 2207 5 17 26364 7019
mp 37 3010 26365
intro 26366
= 26343 220
imp 26368 12092
imp 132 26369
* 127 193
= 26371 221
imp 26372 6512
imp 4186 26373
all 26374
spec 226 17 3010
spec 26375 5 26376
spec 26370 1 26377
mp 117 26378 3010
mp 222 26379 3010
mp 37 3010 26380
intro 26381
mp 26341 26367 26382
intro 26383
dne 26384
intro 26385
gen 26386
gen 26387
gen 26388
mp 230 26340 26389
intro 26390
= 25106 0
= 127 128
= 1 3857
refl 4060
law 26395
subst 26394 4060 112 4062 26396
subst 26393 0 1 7029 26397
subst 16607 113 17 3010 26398
intro 26399
= 25667 0
= 15095 0
imp 26402 191
spec 218 64 3010
spec 26403 1 26404
+ 8229 5
= 26406 1
= 1 25801
mulS 1 5
law 26409
refl 25106
law 26411
subst 26408 25106 25667 26410 26412
subst 26407 25106 0 3010 26413
mp 26401 26405 26414
mp 191 26400 26415
intro 26416
+ 26359 25106
+ 26359 0
= 26418 26419
+ 1 25801
= 26421 11264
= 25801 0
imp 26422 26423
+ 1 7218
= 26425 13
= 7218 5
imp 26426 26427
all 26428
spec 46 25106 3010
spec 26429 0 26430
spec 26424 26359 26431
* 127 168
+ 26433 25801
= 26434 1
* 113 6
* 4180 168
= 26437 1
* 17 6
* 112 168
= 26440 1
+ 26433 0
= 1 26442
add0 26359
law 26444
refl 26419
law 26446
subst 26443 26419 26359 26445 26447
= 1 26433
refl 26359
law 26450
subst 26449 26359 26439 3010 26451
subst 26441 26359 26419 26448 26452
= 26437 2089
refl 26436
law 26455
subst 26454 113 17 3010 26456
subst 26438 26439 26419 26453 26457
+ 7270 112
+ 64 26459
+ 1 26460
= 1 26437
* 4428 5926
* 7337 4403
= 26464 1
+ 1 64
+ 26466 26459
+ 24195 1
+ 5 15095
= 26468 26469
spec 22 64 7411
spec 26470 26459 26471
* 1 5926
* 112 5926
+ 26473 26474
* 5 4403
* 127 4403
+ 26476 26477
= 26478 1
+ 26466 26474
+ 24195 26477
= 26481 26468
= 26477 1
+ 112 7270
spec 7302 7270 7303
+ 7280 148
* 127 51
+ 26487 146
= 26488 1
+ 112 148
+ 127 146
= 26491 128
refl 26490
law 26493
subst 26492 148 7270 11011 26494
= 26488 11158
spec 53 112 3010
refl 26486
law 26498
subst 26496 7280 112 26497 26499
subst 26489 26490 26484 26495 26500
* 127 313
+ 26487 5545
= 26502 26503
spec 24270 51 24271
spec 26504 5 26505
subst 26483 26486 26484 26501 26506
subst 26483 26484 26459 26485 26507
refl 26480
law 26509
subst 26482 26474 26459 26508 26510
+ 1 26477
= 26478 26512
= 26476 1
+ 52 64
+ 7885 8229
+ 1 8229
= 26516 26517
refl 26515
law 26519
subst 26518 52 1 12904 26520
spec 21662 5 21663
subst 26514 26515 26466 26521 26522
refl 26475
law 26524
subst 26513 26473 26466 26523 26525
subst 26479 26480 26467 26511 26526
spec 7369 5926 7371
subst 26465 26475 26467 26527 26528
subst 26465 26467 26461 26472 26529
* 4428 6
* 7337 168
= 26532 7367
refl 26531
law 26534
subst 26533 6 5926 23958 26535
subst 26454 113 4428 7435 26456
subst 26438 26531 26463 26536 26537
subst 26438 26463 26461 26530 26538
subst 26462 26436 26461 26539 26456
+ 26459 26466
+ 7859 127
+ 26542 24195
= 26543 1
+ 64 112
+ 1 26545
+ 7270 26546
+ 8229 127
+ 5 26548
+ 7859 26549
= 26550 1
+ 7270 26545
+ 1 26552
+ 7859 26548
+ 5 26554
= 26555 8
+ 7859 15095
+ 8229 7862
= 26557 26558
spec 24375 64 24376
spec 26559 112 26560
refl 26553
law 26562
subst 26556 26552 26460 26561 26563
spec 24375 1 24376
spec 23398 26545 26565
subst 26551 26553 26461 26564 26566
+ 112 26466
+ 7270 26568
+ 127 24195
+ 7859 26570
= 26571 7862
= 26570 1
+ 112 64
+ 1 26574
+ 127 8229
+ 5 26576
= 26577 8
spec 7302 64 7303
refl 26575
law 26580
subst 26578 26574 26545 26579 26581
spec 4349 64 21971
subst 26573 26575 26546 26582 26583
refl 26569
law 26585
subst 26572 26568 26546 26584 26586
+ 26542 1
+ 7859 128
= 26588 26589
+ 14356 5
+ 26591 1
= 26592 24371
all 26593
spec 23 7270 3010
spec 26594 112 26595
spec 26590 26466 26596
subst 26544 26569 26547 26587 26597
subst 26544 26547 26461 26567 26598
+ 26459 25106
+ 26542 25801
= 26601 26588
= 25801 1
= 25801 59
subst 26604 6 5926 23958 26412
subst 26603 26473 26466 26523 26605
refl 26600
law 26607
subst 26602 25106 26466 26606 26608
= 26434 26421
= 26433 1
= 26433 5545
subst 26612 6 5926 23958 26451
subst 26611 26474 26459 26508 26613
refl 26418
law 26615
subst 26610 26359 26459 26614 26616
subst 26435 26600 26541 26609 26617
subst 26435 26541 26461 26599 26618
subst 26435 26461 26436 26540 26619
subst 26435 26436 26419 26458 26620
mp 26420 26432 26621
mp 26392 26417 26622
mp 12092 3010 26623
intro 26624
gen 26625
mp 116 3010 26626
intro 26627
dne 26628
intro 26629
intro 26630
gen 26631
gen 26632
gen 26633
mp 227 26391 26634
intro 26635
+ 5 193
= 26637 0
= 193 0
imp 26638 26639
imp 217 26640
all 26641
= 11264 0
imp 26643 1434
ind 217
mp 26644 26645 11283
= 9 0
nz 8
law 26648
s 18
= 26650 1
+ 17 6
= 1 26652
addS 5 1
law 26654
refl 26637
law 26656
subst 26653 26637 9 26655 26657
subst 26651 26637 0 3010 26658
mp 26647 26649 26659
intro 26660
dne 26661
intro 26662
intro 26663
gen 26664
mp 26642 26646 26665
gen 26666
mp 219 26636 26667
intro 26668
spec 18675 1 18676
mp 108 26670 3010
mp 187 26671 3010
mp 186 16571 26672
mp 204 26673 3010
mp 12612 16563 26674
intro 26675
dne 26676
intro 26677
intro 26678
gen 26679
gen 26680
mp 215 26669 26681
intro 26682
spec 1303 1 3010
= 12105 1
= 1 133
refl 135
law 26687
subst 26686 135 17 3010 26688
subst 2188 17 135 26689 7068
= 12105 128
+ 112 193
+ 127 6
= 1 26693
= 26693 1
+ 127 5926
= 26696 1
+ 51 4180
= 26698 313
refl 4345
law 26700
subst 26699 113 4428 7435 26701
+ 127 313
+ 51 128
= 26703 26704
spec 21963 51 21964
spec 26705 1 26706
subst 26697 4345 7335 26702 26707
= 26693 128
refl 26692
law 26710
subst 26709 193 313 23984 26711
subst 26695 4344 7335 26708 26712
subst 26694 26692 7335 26713 26711
+ 4405 1
+ 5921 5
= 26716 1
+ 5921 1
= 26718 26704
spec 5930 112 5931
spec 26719 1 26720
subst 26717 4345 7335 26702 26721
= 12105 13
refl 740
law 26724
subst 26723 380 4405 7317 26725
subst 26685 26715 7335 26722 26726
subst 26685 7335 26692 26714 26727
subst 26691 193 5 7117 26728
subst 26685 135 17 26690 26729
mp 1264 26684 26730
intro 26731
mp 1305 3010 26732
intro 26733
gen 26734
mp 196 11486 26735
intro 26736
dne 26737
mp 1267 3010 26738
intro 26739
= 112 113
= 1 4060
refl 4435
law 26743
subst 26742 4435 17 4440 26744
subst 26741 0 1 7029 26745
subst 6489 25 5 3010 26746
mp 37 3010 26747
intro 26748
dne 26749
mp 1267 3010 26750
intro 26751
mp 192 26740 26752
intro 26753
dne 26754
mp 1267 3010 26755
intro 26756
gen 26757
mp 107 3010 26758
intro 26759
dne 26760
intro 26761
intro 26762
gen 26763
gen 26764
mp 211 26683 26765
intro 26766
imp 238 11988
all 26768
imp 206 26769
all 26770
imp 97 89
imp 26772 11419
all 26773
ind 206
mp 97 3010 6964
intro 26776
dne 26777
intro 26778
gen 26779
mp 26774 26775 26780
spec 175 1 3010
spec 174 17 26782
spec 26354 1 3010
imp 710 6742
spec 175 17 3010
spec 26785 1 26786
mp 121 26787 3010
subst 6714 193 5 7117 26788
mp 1267 3010 26789
intro 26790
mp 369 26784 26791
mp 361 26783 26792
subst 25788 193 5 7117 26793
mp 11307 3010 26794
intro 26795
gen 26796
mp 196 11486 26797
intro 26798
dne 26799
mp 11988 3010 26800
intro 26801
spec 97 6 3010
subst 12054 0 1 7029 26803
mp 11988 3010 26804
intro 26805
mp 192 26802 26806
intro 26807
dne 26808
intro 26809
gen 26810
intro 26811
gen 26812
mp 26771 26781 26813
mp 207 26767 26814
intro 26815
imp 26639 89
= 6 193
imp 26818 89
all 26819
imp 26820 89
imp 26817 26821
imp 198 26822
all 26823
imp 1434 89
= 0 193
imp 26826 89
all 26827
imp 26828 89
imp 26825 26829
ind 198
mp 1434 3010 6405
intro 26832
dne 26833
intro 26834
mp 26830 26831 26835
= 193 193
spec 26819 1 3010
refl 193
law 26839
mp 26837 26838 26840
intro 26841
intro 26842
intro 26843
gen 26844
mp 26824 26836 26845
mp 199 26816 26846
intro 26847
spec 110 1 3010
spec 109 5 26849
subst 2207 5 1 3010 7019
mp 7026 26850 26851
mp 204 16572 26852
mp 12612 16563 26853
intro 26854
intro 26855
gen 26856
gen 26857
mp 190 26848 26858
intro 26859
nz 1
law 26861
= 26637 11272
+ 1 6
= 26864 11264
= 6 0
imp 26865 26866
+ 1 168
= 26868 13
= 168 5
imp 26869 26870
all 26871
spec 46 193 3010
spec 26872 0 26873
spec 26867 5 26874
= 26652 1
= 1 4435
refl 11272
law 26878
subst 26877 11272 5 12897 26879
subst 23927 5 11272 26880 3010
+ 17 5926
= 26882 1
+ 17 313
= 26884 23936
spec 21808 51 21809
spec 26885 1 26886
subst 26883 5928 23924 23934 26887
= 26652 25
subst 26889 193 313 23984 26657
subst 26876 7398 23924 26888 26890
subst 26876 23924 7 23963 26891
subst 26876 7 11272 26881 26892
mp 26863 26875 26893
mp 26639 26862 26894
mp 89 3010 26895
intro 26896
gen 26897
mp 179 3010 26898
intro 26899
dne 26900
intro 26901
gen 26902
mp 182 26860 26903
intro 26904
spec 6761 1 3010
+ 380 5
= 26907 193
= 1 135
refl 25
law 26910
subst 26909 25 5 3010 26911
subst 2207 5 25 26912 7019
= 26907 1
+ 51 42
s 25
s 135
= 1 26917
= 26917 1
+ 42 51
+ 5 112
+ 26921 51
= 26922 1
+ 1 4403
spec 7399 17 7401
+ 1 4427
+ 5 4432
= 26927 8
refl 26926
law 26929
subst 26928 4427 4403 4431 26930
+ 26921 1
= 26932 21806
spec 22 17 7411
spec 26933 51 26934
subst 26923 26926 26924 26931 26935
subst 26923 26924 26915 26925 26936
s 42
= 1 26922
+ 42 0
s 26940
+ 26921 0
s 26942
= 26943 193
add0 42
law 26945
refl 26941
law 26947
subst 26944 26940 42 26946 26948
addS 42 0
law 26950
subst 26923 26941 26938 26949 26951
refl 26920
law 26953
subst 26939 26920 26938 26952 26954
= 26917 193
spec 4429 1 4430
refl 26916
law 26958
subst 26956 25 42 26957 26959
subst 26919 26938 26920 26955 26960
subst 26919 26920 26915 26937 26961
subst 26918 26916 26915 26962 26959
+ 4405 5
= 26964 1
+ 51 135
= 26966 313
refl 23936
law 26968
subst 26967 25 42 26957 26969
= 26715 4345
spec 5930 17 5931
spec 26971 1 26972
subst 26965 23936 26915 26970 26973
= 26907 13
refl 169
law 26976
subst 26975 168 4403 4450 26977
subst 26914 23935 26915 26974 26978
subst 26914 26915 26916 26963 26979
subst 26908 25 5 26913 26980
mp 170 26906 26981
intro 26982
mp 6763 3010 26983
intro 26984
gen 26985
mp 107 3010 26986
intro 26987
dne 26988
intro 26989
gen 26990
gen 26991
mp 176 26905 26992
intro 26993
spec 130 1 3010
+ 113 5
= 26996 18
= 4369 113
= 4180 112
imp 26998 26999
= 2347 8
= 2346 5
imp 27001 27002
all 27003
spec 40 113 3010
spec 27004 17 27005
spec 27000 5 27006
+ 4180 17
= 27008 1
+ 1 26921
+ 133 5
= 1 27011
= 27011 1
+ 17 127
+ 27014 5
= 27015 1
+ 5 4428
spec 32 112 21824
+ 17 4180
= 27019 25
refl 21806
law 27021
subst 27020 113 4428 7435 27022
+ 27014 1
+ 17 128
= 27024 27025
spec 7867 112 7868
spec 27026 1 27027
subst 27016 21806 27017 27023 27028
subst 27016 27017 27010 27018 27029
= 27011 13
spec 7302 5 7303
refl 159
law 27033
subst 27031 135 26921 27032 27034
subst 27013 26932 27010 27030 27035
subst 27012 159 27010 27036 27034
+ 4428 5
+ 7337 17
= 27039 1
+ 1 135
+ 5 133
= 27042 8
refl 27041
law 27044
subst 27043 135 26921 27032 27045
spec 7410 5 7412
subst 27040 27041 27010 27046 27047
= 27008 42
refl 26996
law 27050
subst 27049 113 4428 7435 27051
subst 27009 27038 27010 27048 27052
subst 27009 27010 159 27037 27053
subst 27009 159 18 3010 27054
mp 26997 27007 27055
mp 114 26995 27056
intro 27057
mp 132 3010 27058
intro 27059
gen 27060
mp 162 3010 27061
intro 27062
dne 27063
intro 27064
gen 27065
gen 27066
gen 27067
mp 167 26994 27068
intro 27069
= 11089 146
imp 27071 89
all 27072
imp 27073 89
= 11101 10936
imp 27075 89
all 27076
imp 27077 89
+ 7270 5545
+ 10936 27079
= 27080 146
spec 27076 27079 3010
+ 7859 64
+ 10954 27083
= 27084 6901
= 1 3129
refl 553
law 27087
subst 27086 553 127 3010 27088
subst 6303 127 553 27089 6872
* 3129 5
+ 7859 27091
+ 10954 27092
* 3129 1
= 27093 27094
subst 7244 113 17 3010 7258
subst 2188 17 113 27096 7068
= 27093 1
+ 7270 14356
+ 6926 27099
+ 64 27100
* 553 113
* 3129 4180
= 1 27103
= 27103 1
* 5838 4428
+ 17 590
* 27107 7337
= 27108 1
+ 64 7270
+ 6926 14356
+ 27110 27111
+ 8229 7859
+ 10594 14373
+ 27113 27114
= 27115 1
+ 7270 27111
+ 64 27117
+ 7859 27114
+ 8229 27119
= 27120 15095
+ 7859 21492
+ 10594 7862
= 27122 27123
spec 24375 6926 24376
spec 27124 14356 27125
refl 27118
law 27127
subst 27121 27117 27100 27126 27128
+ 27113 1
= 27130 26558
spec 15973 7270 15974
spec 27131 27111 27132
subst 27116 27118 27101 27129 27133
* 5 4428
* 446 4428
+ 27135 27136
* 17 7337
* 590 7337
+ 27138 27139
= 27140 1
+ 27110 27136
+ 27113 27139
= 27143 27130
= 27139 1
+ 6305 10936
+ 6531 10954
= 27147 1
+ 6926 10936
+ 10594 10954
= 27150 21492
refl 27149
law 27152
subst 27151 10936 14356 14852 27153
+ 1 10954
= 27147 27155
refl 27146
law 27157
subst 27156 6305 6926 14897 27158
subst 27148 27149 27111 27154 27159
* 590 8
+ 6531 8264
= 27161 27162
spec 8467 1 8468
spec 27163 112 27164
subst 27145 27146 27111 27160 27165
refl 27142
law 27167
subst 27144 27136 27111 27166 27168
+ 1 27139
= 27140 27170
= 27138 1
+ 59 7270
+ 69 7859
= 27174 7888
refl 27173
law 27176
subst 27175 59 64 15105 27177
spec 72 112 15504
subst 27172 27173 27110 27178 27179
refl 27137
law 27181
subst 27171 27135 27110 27180 27182
subst 27141 27142 27112 27169 27183
* 27107 1
+ 70 8264
= 27185 27186
spec 7915 446 7916
spec 27187 4428 27188
subst 27109 27137 27112 27184 27189
subst 27109 27112 27101 27134 27190
* 5838 113
* 27107 4180
= 27193 27185
refl 27192
law 27195
subst 27194 113 4428 7435 27196
* 1 4180
= 27103 27198
spec 4360 5 4361
refl 27102
law 27201
subst 27199 553 5838 27200 27202
subst 27105 27192 27106 27197 27203
subst 27105 27106 27101 27191 27204
subst 27104 27102 27101 27205 27202
+ 6926 7270
+ 64 27207
+ 14356 27208
+ 10594 7859
+ 8229 27210
+ 14373 27211
= 27212 1
+ 14356 27207
+ 64 27214
+ 14373 27210
+ 8229 27216
= 27217 15095
= 27216 1
+ 14356 7270
+ 6926 27220
+ 14373 7859
+ 10594 27222
= 27223 21492
+ 14373 1
+ 1 14373
= 27225 27226
spec 15 14356 3010
spec 27227 7270 27228
refl 27221
law 27230
subst 27224 27220 27099 27229 27231
+ 14373 21492
+ 10594 27225
= 27233 27234
+ 8221 8
+ 8221 1
+ 5 27237
= 27236 27238
all 27239
spec 34 14356 3010
spec 27240 6926 27241
spec 27235 7270 27242
subst 27219 27221 27100 27232 27243
refl 27215
law 27245
subst 27218 27214 27100 27244 27246
+ 14373 15095
+ 8229 27225
= 27248 27249
spec 27240 64 27241
spec 27250 27207 27251
subst 27213 27215 27101 27247 27252
* 553 1
+ 7270 27254
+ 14356 27255
+ 14373 27092
= 27257 27225
= 27092 1
+ 64 6926
+ 7270 27260
+ 8229 10594
+ 7859 27262
= 27263 1
+ 7270 6926
+ 64 27265
+ 7859 10594
+ 8229 27267
= 27268 15095
spec 11006 6926 11007
refl 27266
law 27271
subst 27269 27265 27207 27270 27272
spec 26559 6926 26560
subst 27264 27266 27208 27273 27274
= 27092 7862
= 27091 1
* 5838 1
* 27107 5
= 27279 1
+ 59 6305
+ 69 6531
= 27282 1
+ 64 6305
+ 8229 6531
= 27285 15095
refl 27284
law 27287
subst 27286 6305 6926 14897 27288
= 27282 15518
refl 27281
law 27291
subst 27290 59 64 15105 27292
subst 27283 27284 27260 27289 27293
spec 27187 1 27188
subst 27280 27281 27260 27294 27295
= 27091 64
refl 27254
law 27298
subst 27297 553 5838 27200 27299
subst 27277 27278 27260 27296 27300
refl 27255
law 27302
subst 27276 27254 27260 27301 27303
subst 27259 27261 27208 27275 27304
refl 27256
law 27306
subst 27258 27255 27208 27305 27307
+ 1 27092
= 27093 27309
+ 10936 27255
refl 27311
law 27312
subst 27310 10936 14356 14852 27313
subst 27098 27256 27209 27308 27314
subst 27098 27209 27101 27253 27315
subst 27098 27101 27102 27206 27316
subst 27095 113 17 27097 27317
subst 27085 553 127 27090 27318
mp 27081 27082 27319
intro 27320
mp 27078 3010 27321
intro 27322
gen 27323
mp 116 3010 27324
intro 27325
dne 27326
mp 27074 3010 27327
intro 27328
gen 27329
mp 131 3010 27330
intro 27331
dne 27332
intro 27333
intro 27334
gen 27335
gen 27336
gen 27337
gen 27338
mp 158 27070 27339
intro 27340
+ 1177 1
= 27342 133
imp 27343 89
all 27344
imp 27345 89
+ 11816 1
= 27347 1177
imp 27348 89
all 27349
imp 27350 89
+ 1177 8
= 27352 133
spec 27349 8 3010
+ 11816 18
= 27355 4428
= 27355 3130
= 27355 1
+ 112 446
+ 5 27359
+ 1 27360
+ 553 113
+ 3129 4180
= 1 27363
= 27363 1
+ 5838 4428
+ 27107 7337
= 27367 1
+ 1 27359
+ 5 27369
spec 32 27359 21824
+ 446 4428
+ 5 27372
+ 590 7337
+ 17 27374
= 27375 25
= 27374 1
+ 1 1177
+ 5 11816
= 27379 8
spec 4360 112 4361
refl 27378
law 27382
subst 27380 1177 27359 27381 27383
spec 4420 1 4421
spec 5966 112 27385
subst 27377 27378 27369 27384 27386
refl 27373
law 27388
subst 27376 27372 27369 27387 27389
+ 27107 1
+ 17 1030
= 27391 27392
spec 7867 446 7868
spec 27393 4428 27394
subst 27368 27373 27370 27390 27395
subst 27368 27370 27361 27371 27396
+ 5838 113
+ 27107 4180
= 27399 27391
refl 27398
law 27401
subst 27400 113 4428 7435 27402
+ 1 4180
= 27363 27404
refl 27362
law 27406
subst 27405 553 5838 27200 27407
subst 27365 27398 27366 27403 27408
subst 27365 27366 27361 27397 27409
subst 27364 27362 27361 27410 27407
+ 27359 13
+ 127 590
+ 27413 7852
= 27414 1
+ 1 5838
+ 112 27416
+ 5 27107
+ 127 27418
= 27419 1
+ 112 5838
+ 1 27421
+ 127 27107
+ 5 27423
= 27424 8
+ 127 25
= 27426 27025
spec 21963 5 21964
spec 27427 446 27428
refl 27422
law 27430
subst 27425 27421 27360 27429 27431
spec 4349 5838 21971
subst 27420 27422 27361 27432 27433
+ 446 13
+ 112 27435
+ 590 7852
+ 127 27437
= 27438 128
= 27437 1
+ 1 553
+ 5 3129
= 27442 8
refl 27441
law 27444
subst 27443 553 5838 27200 27445
spec 5966 5 27385
subst 27440 27441 27416 27446 27447
refl 27436
law 27449
subst 27439 27435 27416 27448 27450
+ 27413 1
+ 127 1030
= 27452 27453
= 3056 21960
all 27455
spec 23 112 3010
spec 27456 446 27457
spec 27454 13 27458
subst 27415 27436 27417 27451 27459
subst 27415 27417 27361 27434 27460
+ 27359 8
+ 27413 18
= 27463 27452
refl 27462
law 27465
subst 27464 8 13 21766 27466
+ 1 18
= 27355 27468
refl 27352
law 27470
subst 27469 1177 27359 27381 27471
subst 27358 27462 27412 27467 27472
subst 27358 27412 27361 27461 27473
subst 27358 27361 27362 27411 27474
subst 27357 113 17 27097 27475
subst 27356 553 127 27090 27476
mp 27353 27354 27477
intro 27478
mp 27351 3010 27479
intro 27480
gen 27481
mp 116 3010 27482
intro 27483
dne 27484
mp 27346 3010 27485
intro 27486
gen 27487
mp 131 3010 27488
intro 27489
dne 27490
intro 27491
intro 27492
gen 27493
gen 27494
gen 27495
gen 27496
mp 145 27341 27497
intro 27498
= 4347 17
spec 2558 8 3010
+ 446 18
= 27502 1
= 27502 13
= 1 2346
subst 27505 4180 112 3010 19323
subst 6234 112 4180 27506 11720
+ 1 7337
+ 2346 5
= 1 27509
= 27509 1
+ 4334 5
= 27512 1
+ 5 5875
spec 32 127 21824
+ 17 553
= 27516 25
refl 4348
law 27518
subst 27517 128 5875 5880 27519
+ 4334 1
+ 17 2155
= 27521 27522
spec 7867 127 7868
spec 27523 1 27524
subst 27513 4348 27514 27520 27525
subst 27513 27514 27508 27515 27526
= 27509 13
spec 5878 5 5879
refl 4369
law 27530
subst 27528 4180 7337 27529 27531
subst 27511 7409 27508 27527 27532
subst 27510 4369 27508 27533 27531
+ 127 13
+ 446 7852
= 27536 1
+ 5 2346
= 27538 8
refl 27404
law 27540
subst 27539 4180 7337 27529 27541
spec 5967 1 5968
spec 21962 5 27543
subst 27537 27404 27508 27542 27544
= 27502 2155
refl 4347
law 27547
subst 27546 8 13 21766 27548
subst 27503 27535 27508 27545 27549
subst 27503 27508 4369 27534 27550
subst 27504 4180 112 27507 27551
subst 27503 113 17 27097 27552
mp 27500 27501 27553
intro 27554
mp 2560 3010 27555
intro 27556
gen 27557
mp 116 3010 27558
intro 27559
dne 27560
mp 2534 3010 27561
intro 27562
gen 27563
mp 116 3010 27564
intro 27565
dne 27566
intro 27567
intro 27568
gen 27569
gen 27570
gen 27571
mp 126 27499 27572
intro 27573
spec 106 0 3010
= 4435 1
subst 27576 5 1 3010 12897
mp 11273 27575 27577
intro 27578
intro 27579
gen 27580
gen 27581
mp 111 27574 27582
intro 27583
= 11009 193
spec 100 51 3010
= 1 6
subst 27587 193 313 23984 26840
subst 23972 313 193 27588 23970
mp 27585 27586 27589
intro 27590
gen 27591
mp 103 27584 27592
intro 27593
spec 95 1 3010
mp 3 27595 6429
intro 27596
gen 27597
mp 98 27594 27598
intro 27599
= 11264 1
spec 90 0 3010
mp 27601 27602 11279
intro 27603
gen 27604
mp 93 27600 27605
intro 27606
* 69 193
* 17 221
= 27608 27609
imp 84 27610
all 27611
* 5 10904
= 1496 27613
ind 84
* 69 0
= 27616 1
* 5 0
* 17 0
= 27619 70
= 1 27618
mul0 1
law 27622
refl 10904
law 27624
subst 27621 10904 0 27623 27625
refl 27618
law 27627
subst 27620 0 10904 27626 27628
= 1 27619
mul0 5
law 27631
subst 27630 27618 0 27632 27628
subst 6396 27618 27613 27629 27633
mul0 59
law 27635
subst 27617 0 27613 27634 27636
mp 27614 27615 27637
* 430 6
= 27639 1
+ 82 69
* 430 5
+ 27642 430
= 27643 1
+ 83 69
+ 24586 430
= 27646 1
+ 59 5
* 17 27648
+ 69 17
* 112 27650
= 27651 335
= 1 26439
mulS 5 1
law 27654
refl 221
law 27656
subst 27653 221 27648 27655 27657
refl 27649
law 27659
subst 27652 27648 221 27658 27660
= 1 27651
* 112 2174
+ 24586 335
= 27663 27664
spec 7295 59 7296
spec 27665 5 27666
subst 27662 27649 27645 27667 27660
subst 27647 27649 27609 27661 27668
= 27643 23737
refl 27641
law 27671
subst 27670 82 83 3010 27672
subst 27644 27645 27609 27669 27673
mulS 69 1
law 27675
subst 27640 27641 27609 27674 27676
intro 27677
gen 27678
mp 27612 27638 27679
gen 27680
gen 27681
mp 87 27607 27682
intro 27683
* 7237 5
= 27685 1
* 1 18
* 5 7237
= 27688 1
+ 6434 64
+ 7270 8229
= 27691 1
+ 70 64
+ 148 8229
= 27694 7096
spec 66 1 3010
spec 65 5 27696
refl 27693
law 27698
subst 27695 64 59 27697 27699
= 27691 26517
spec 65 17 27696
refl 27690
law 27703
subst 27701 6434 70 27702 27704
subst 27692 27693 77 27700 27705
* 5 113
+ 7270 59
= 27707 27708
spec 73 17 21648
spec 27709 5 27710
subst 27689 27690 77 27706 27711
* 7237 1
* 1 7237
= 27713 27714
spec 66 18 3010
spec 27715 1 27716
subst 27686 27687 77 27712 27717
gen 27718
gen 27719
gen 27720
mp 81 27684 27721
intro 27722
* 17 26637
+ 69 220
= 27724 27725
imp 72 27726
all 27727
* 5 11264
+ 59 27618
= 27729 27730
ind 72
* 17 11272
= 27733 1
= 69 1
+ 59 0
+ 69 0
= 27737 2174
refl 27736
law 27739
subst 27738 0 27618 27633 27740
= 1 27737
add0 59
law 27743
subst 27742 27736 59 27744 27740
subst 27735 27736 27730 27741 27745
= 27733 70
refl 27729
law 27748
subst 27747 11264 1 11279 27749
subst 27734 59 27730 27746 27750
mp 27731 27732 27751
* 112 26652
= 27753 1
* 17 9
* 112 26650
= 27756 1
+ 68 17
* 112 18
+ 27759 112
= 27760 1
+ 71 17
+ 430 148
+ 27763 112
= 27764 1
+ 70 17
+ 69 27766
+ 148 112
+ 430 27768
= 27769 2264
mulS 17 1
law 27771
subst 26360 220 27766 27772 26362
refl 27767
law 27774
subst 27770 27766 220 27773 27775
+ 27763 1
+ 430 7096
= 27777 27778
+ 6493 1
+ 2230 8
= 27780 27781
all 27782
spec 23 69 3010
spec 27783 70 27784
spec 27779 17 27785
subst 27765 27767 27725 27776 27786
= 27760 4428
refl 27758
law 27789
subst 27788 68 71 3010 27790
subst 27761 27762 27725 27787 27791
mulS 17 8
law 27793
subst 27757 27758 27725 27792 27794
= 27753 335
refl 27724
law 27797
subst 27796 26637 9 26655 27798
subst 27754 27755 27725 27795 27799
intro 27800
gen 27801
mp 27728 27752 27802
gen 27803
gen 27804
mp 75 27723 27805
intro 27806
= 221 25438
imp 65 27808
all 27809
= 10904 48
ind 65
= 27618 1
subst 27813 0 48 8022 27623
mp 27811 27812 27814
= 26439 1
= 27650 1
+ 64 5
= 1 18691
spec 62 1 3010
spec 61 5 27820
refl 25438
law 27822
subst 27819 25438 27818 27821 27823
= 27650 42
refl 27648
law 27826
subst 27825 59 64 3010 27827
subst 27817 27818 25438 27824 27828
subst 27816 27648 25438 27829 27655
intro 27830
gen 27831
mp 27810 27815 27832
gen 27833
mp 67 27807 27834
intro 27835
* 6 193
+ 221 193
= 27837 27838
imp 61 27839
all 27840
+ 10904 0
= 25556 27842
ind 61
= 25560 1
+ 27618 0
= 1 27846
add0 10904
law 27848
refl 27842
law 27850
subst 27847 27842 10904 27849 27851
subst 6396 10904 27842 27852 27626
subst 27845 0 27842 27853 25564
mp 27843 27844 27854
* 168 6
= 27856 1
+ 278 168
= 27858 1
+ 60 6
+ 69 5
+ 27861 168
= 27862 1
+ 60 5
s 27864
+ 27861 17
s 27866
= 27867 1
+ 27648 1
s 27869
+ 27650 5
s 27871
= 27872 1
+ 27648 193
+ 27650 6
= 27875 26864
refl 27874
law 27877
subst 27876 27648 221 27658 27878
= 1 27875
addS 27648 1
law 27881
subst 27880 27874 27870 27882 27878
subst 27873 27874 27838 27879 27883
= 27867 193
+ 27861 1
+ 2174 5
= 27886 27887
+ 523 1
+ 2264 5
= 27889 27890
all 27891
spec 29 59 3010
spec 27892 1 27893
spec 27888 5 27894
refl 27865
law 27896
subst 27885 27864 27869 27895 27897
subst 27868 27870 27838 27884 27898
addS 60 5
law 27900
subst 27863 27865 27838 27899 27901
= 27858 26868
subst 27903 58 60 3010 25680
subst 27859 27860 27838 27902 27904
mulS 6 1
law 27906
subst 27857 25678 27838 27905 27907
intro 27908
gen 27909
mp 27841 27855 27910
gen 27911
mp 63 27836 27912
intro 27913
* 51 193
= 27915 193
imp 56 27916
all 27917
* 51 0
= 27919 0
ind 56
mul0 51
law 27922
mp 27920 27921 27923
* 51 6
= 27925 1
+ 55 51
+ 244 51
= 27928 1
+ 55 0
s 27930
+ 244 0
s 27932
= 27933 1
s 55
= 245 193
refl 27935
law 27937
subst 27936 55 1 3010 27938
= 27933 193
add0 55
law 27941
refl 27931
law 27943
subst 27940 27930 55 27942 27944
subst 27934 27935 193 27939 27945
addS 55 0
law 27947
subst 27929 27931 193 27946 27948
mulS 51 1
law 27950
subst 27926 27927 193 27949 27951
intro 27952
gen 27953
mp 27918 27924 27954
mp 57 27914 27955
intro 27956
= 7885 1
+ 10904 1
+ 27618 5
= 27960 1
= 27960 13
refl 27959
law 27963
subst 27962 10904 0 27623 27964
subst 27961 2 1 6429 27965
mulS 1 0
law 27967
subst 27958 27959 1 27966 27968
gen 27969
mp 54 27957 27970
intro 27971
* 0 193
= 27973 0
imp 49 27974
all 27975
* 0 0
= 27977 0
ind 49
mul0 0
law 27980
mp 27978 27979 27981
* 0 6
= 27983 1
+ 48 0
+ 6432 0
= 27986 1
add0 48
law 27988
subst 27987 48 0 3010 27989
mulS 0 1
law 27991
subst 27984 27985 0 27990 27992
intro 27993
gen 27994
mp 27976 27982 27995
mp 50 27972 27996
intro 27997
= 113 25
imp 27999 12092
= 128 8
imp 28001 6512
all 28002
spec 40 17 3010
spec 28003 5 28004
spec 28000 1 28005
= 135 1
= 26921 1
spec 14 5 23969
subst 28008 13 8 28009 3010
subst 28007 42 8 28010 26957
mp 36 28006 28011
intro 28012
gen 28013
gen 28014
gen 28015
mp 47 27998 28016
intro 28017
+ 17 193
= 28019 26637
imp 28020 37
imp 38 28021
all 28022
= 11272 11264
imp 28024 104
ind 38
subst 27576 11264 1 11279 3010
subst 2247 11272 1 28027 26880
intro 28028
mp 28025 28026 28029
= 26916 9
inj 25 8
law 28032
+ 112 6
= 28034 1
subst 28035 26637 9 26655 3010
= 1 28034
addS 17 1
law 28038
refl 28019
law 28040
subst 28037 28019 26916 28039 28041
subst 26919 28019 9 28036 28042
mp 28031 28033 28043
mp 36 3010 28044
intro 28045
intro 28046
gen 28047
mp 28023 28030 28048
gen 28049
gen 28050
mp 41 28018 28051
intro 28052
+ 112 18
= 28054 1
+ 7237 5
= 28056 1
+ 7852 1
+ 7854 1
= 28059 22218
spec 7867 17 7868
spec 28060 1 28061
= 28056 13
refl 19
law 28064
subst 28063 18 7852 7928 28065
subst 28057 28058 31 28062 28066
= 1 28056
+ 7237 1
= 28069 22217
spec 4371 5 4372
spec 28070 1 28071
subst 28068 19 20 28072 28065
subst 28055 19 31 28067 28073
gen 28074
gen 28075
gen 28076
mp 35 28053 28077
intro 28078
+ 17 13
+ 135 17
= 1 28081
spec 4371 1 4372
spec 7866 5 28083
refl 26
law 28085
subst 28082 26 28080 28084 28086
= 28054 113
refl 20
law 28089
subst 28088 8 13 21766 28090
subst 28055 28080 26 28087 28091
subst 28057 20 26 28092 28072
gen 28093
gen 28094
gen 28095
mp 30 28079 28096
intro 28097
+ 18 193
+ 17 26637
= 28099 28100
imp 21 28101
all 28102
+ 8 0
+ 5 11264
= 28104 28105
ind 21
+ 18 0
= 28108 1
= 18 25
= 1 11272
refl 11264
law 28112
subst 28111 11264 1 11279 28113
subst 28110 1 11264 28114 12492
add0 8
law 28116
subst 28109 8 28105 28115 28117
mp 28106 28107 28118
+ 7237 6
= 28120 1
s 19
s 28056
= 28123 1
s 20
s 28054
= 28126 1
+ 17 9
+ 112 26650
= 28129 113
refl 28128
law 28131
subst 28130 9 26637 26658 28132
= 1 28129
addS 17 8
law 28135
subst 28134 28128 28125 28136 28132
subst 28127 28128 28100 28133 28137
= 28123 193
refl 28122
law 28140
subst 28139 19 20 3010 28141
subst 28124 28125 28100 28138 28142
addS 18 1
law 28144
subst 28121 28122 28100 28143 28145
intro 28146
gen 28147
mp 28103 28119 28148
gen 28149
gen 28150
mp 24 28098 28151
intro 28152
= 26637 23919
imp 14 28154
all 28155
= 11264 2
ind 14
= 1 16163
refl 2
law 28160
subst 28159 2 1 6429 28161
subst 11273 1 2 28162 11279
mp 28157 28158 28163
s 13
= 1 23922
spec 11 1 3010
spec 10 5 28167
subst 28166 23919 28165 28168 23986
= 26650 193
refl 9
law 28171
subst 28170 8 13 3010 28172
subst 26651 28165 23919 28169 28173
subst 26876 9 23919 28174 26655
intro 28175
gen 28176
mp 28156 28164 28177
gen 28178
mp 16 28153 28179
intro 28180
+ 6 193
s 26637
= 28182 28183
imp 10 28184
all 28185
+ 193 0
= 28187 23973
ind 10
+ 6 0
= 28190 1
subst 26818 1 11264 28114 26840
add0 193
law 28193
subst 28191 193 23973 28192 28194
mp 28188 28189 28195
+ 168 6
= 28197 1
s 7
s 23925
= 28200 1
s 9
s 26650
= 28203 193
refl 28202
law 28205
subst 28204 9 26637 26658 28206
= 28200 193
refl 28199
law 28209
subst 28208 7 9 3010 28210
subst 28201 28202 28183 28207 28211
addS 6 1
law 28213
subst 28198 28199 28183 28212 28214
intro 28215
gen 28216
mp 28186 28196 28217
gen 28218
mp 12 28181 28219
intro 28220
+ 0 193
= 28222 193
imp 3 28223
all 28224
+ 0 0
= 28226 0
ind 3
mp 28227 28228 12555
+ 0 6
= 28230 1
s 2
s 16163
= 28233 193
refl 28232
law 28235
subst 28234 2 1 3010 28236
addS 0 1
law 28238
subst 28231 28232 193 28237 28239
intro 28240
gen 28241
mp 28225 28229 28242
mp 4 28221 28243"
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
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 6 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n3) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n3 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n3 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0))))) → (∃ n3 : Nat, ((n1 + n3) = n2)))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n0))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n3)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n3 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n3 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))) :=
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
