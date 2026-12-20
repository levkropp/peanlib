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
s 1
+ 227 2
= 228 4
imp 229 6
all 230
imp 231 6
= 2 11
imp 232 233
= 14 1
imp 235 6
all 236
imp 237 6
s 21
= 20 239
s 44
= 43 241
imp 242 6
all 243
imp 244 6
imp 245 85
all 246
all 247
s 93
* 249 10
s 250
= 91 251
imp 252 6
all 253
imp 254 6
* 2 251
+ 256 89
= 32 257
imp 258 6
all 259
imp 260 6
imp 261 6
imp 255 262
imp 263 6
imp 264 6
imp 248 265
imp 266 6
imp 267 6
imp 41 268
imp 269 6
imp 270 6
all 271
imp 272 6
imp 273 6
all 274
imp 275 6
* 196 0
= 277 32
imp 278 6
imp 195 279
imp 280 6
imp 281 6
imp 157 282
imp 283 6
imp 284 6
imp 276 285
imp 286 6
imp 287 6
imp 240 288
imp 289 6
imp 290 6
all 291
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
imp 238 302
imp 303 6
imp 234 304
imp 305 6
+ 32 2
= 307 10
imp 308 6
all 309
imp 310 6
imp 306 311
imp 226 312
all 313
all 314
all 315
all 316"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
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
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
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
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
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
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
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
imp 252 1017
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
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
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
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 987 469
all 1725
all 1726
= 374 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
= 17 0
imp 1648 2043
* 59 375
= 2045 17
imp 2046 89
imp 403 2047
imp 2048 89
imp 2049 89
imp 1614 2050
imp 2051 89
imp 2052 89
imp 1685 2053
imp 2054 89
imp 2055 89
imp 1650 2056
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
imp 785 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1642 2075
imp 1568 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
imp 2043 89
hyp
= 112 193
imp 2086 89
all 2087
spec 198 17 2085
mp 2084 2089 2085
+ 376 1
= 2091 17
imp 2092 89
all 2093
imp 2094 89
imp 2095 191
= 25 375
imp 2097 89
all 2098
imp 2099 89
= 1033 327
= 297 1159
imp 2102 89
all 2103
imp 2104 89
+ 1164 234
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 89
imp 1155 2114
imp 2115 89
imp 2116 89
imp 252 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 1735
imp 2126 89
imp 2127 89
imp 2101 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2100 2142
imp 2143 89
imp 2096 2144
imp 2145 89
imp 2146 89
all 2147
= 1097 17
imp 2149 89
all 2150
imp 2151 89
imp 2152 191
= 25 337
imp 2154 89
all 2155
imp 2156 89
= 1033 253
imp 1147 1735
imp 2159 89
imp 2160 89
imp 2158 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2157 2175
imp 2176 89
imp 2153 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
spec 2041 127 2085
spec 2182 1 2183
spec 130 1 2085
+ 127 5
= 2186 1
+ 1 112
= 1 112
= 2091 168
imp 2190 89
all 2191
imp 2192 89
= 112 0
imp 2193 2194
+ 296 112
= 2196 327
= 169 1511
imp 2198 89
all 2199
imp 2200 89
imp 2201 292
all 2202
all 2203
s 299
* 2205 5
s 2206
= 336 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 127
= 17 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
imp 2220 89
imp 2204 2221
imp 2222 89
imp 2223 89
imp 252 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
* 59 337
= 2233 17
imp 2234 89
imp 403 2235
imp 2236 89
imp 2237 89
imp 2232 2238
imp 2239 89
imp 2240 89
imp 2125 2241
imp 2242 89
imp 2243 89
imp 2197 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 900 2258
imp 2259 89
imp 2195 2260
imp 2261 89
s 376
+ 2263 1
= 2264 168
imp 2265 89
all 2266
imp 2267 89
imp 2268 2043
= 2196 1043
s 1148
= 169 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 292
all 2276
all 2277
s 1157
* 2279 5
s 2280
= 297 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 234
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2278 2295
imp 2296 89
imp 2297 89
imp 252 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2232 2050
imp 2307 89
imp 2308 89
imp 2306 2309
imp 2310 89
imp 2311 89
imp 2270 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 991 2326
imp 2327 89
imp 2269 2328
imp 2329 89
s 338
+ 2331 1
= 2332 373
imp 2333 89
all 2334
imp 2335 89
imp 2336 2194
= 374 338
imp 2338 89
all 2339
imp 2340 89
= 1912 1511
s 1111
= 169 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 292
all 2348
all 2349
s 1120
* 2351 5
s 2352
= 297 2353
imp 2354 89
all 2355
imp 2356 89
* 1 2353
+ 2358 234
= 17 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
imp 2366 89
imp 2350 2367
imp 2368 89
imp 2369 89
imp 252 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 1948 2238
imp 2379 89
imp 2380 89
imp 2378 2381
imp 2382 89
imp 2383 89
imp 2342 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2341 2398
imp 2399 89
imp 2337 2400
imp 2401 89
= 1097 112
imp 2403 89
all 2404
imp 2405 89
imp 2406 1461
= 113 337
imp 2408 89
all 2409
imp 2410 89
= 1771 253
imp 1147 1823
imp 2413 89
imp 2414 89
imp 2412 2415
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
imp 2411 2429
imp 2430 89
imp 2407 2431
imp 2432 89
= 1097 373
imp 2434 89
all 2435
imp 2436 89
imp 2437 191
= 374 337
imp 2439 89
all 2440
imp 2441 89
= 1912 253
imp 1147 1951
imp 2444 89
imp 2445 89
imp 2443 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2442 2460
imp 2461 89
imp 2438 2462
imp 2463 89
= 112 8
imp 2464 2465
imp 2433 2466
imp 2402 2467
+ 2205 1
= 2469 335
imp 2470 89
all 2471
imp 2472 89
imp 2473 1102
= 336 299
imp 2475 89
all 2476
imp 2477 89
= 1578 1476
v n16
s 2480
= 169 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 292
all 2486
all 2487
s 2271
* 2489 5
s 2490
= 297 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 234
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2488 2505
imp 2506 89
imp 2507 89
imp 252 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 1614 1190
imp 2517 89
imp 2518 89
imp 2516 2519
imp 2520 89
imp 2521 89
imp 2479 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2478 2536
imp 2537 89
imp 2474 2538
imp 2539 89
+ 299 1
= 2541 127
imp 2542 89
all 2543
imp 2544 89
imp 2545 1461
= 128 298
imp 2547 89
all 2548
imp 2549 89
= 1467 1035
= 169 2480
imp 2552 89
all 2553
imp 2554 89
imp 2555 292
all 2556
all 2557
* 2271 5
s 2559
= 297 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 234
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2573 89
imp 2558 2574
imp 2575 89
imp 2576 89
imp 252 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 1547
imp 2586 89
imp 2587 89
imp 2551 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2550 2602
imp 2603 89
imp 2546 2604
imp 2605 89
= 2541 335
imp 2607 89
all 2608
imp 2609 89
imp 2610 191
= 336 298
imp 2612 89
all 2613
imp 2614 89
= 1578 1035
imp 2585 1621
imp 2617 89
imp 2618 89
imp 2616 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2615 2633
imp 2634 89
imp 2611 2635
imp 2636 89
= 127 8
imp 2637 2638
imp 2606 2639
imp 2540 2640
all 2641
+ 1921 1
= 2643 296
imp 2644 89
all 2645
imp 2646 89
imp 2647 2043
= 297 1043
imp 2649 89
all 2650
imp 2651 89
+ 299 112
= 2653 1157
v n17
s 2655
= 169 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 292
all 2661
all 2662
s 2343
* 2664 5
s 2665
= 297 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 234
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
imp 2679 89
imp 2663 2680
imp 2681 89
imp 2682 89
imp 252 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 336 1660
imp 2692 89
all 2693
imp 2694 89
+ 1665 127
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 2703 89
imp 1657 2704
imp 2705 89
imp 2706 89
imp 252 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 2050
imp 2716 89
imp 2717 89
imp 2691 2718
imp 2719 89
imp 2720 89
imp 2654 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2652 2735
imp 2736 89
imp 2648 2737
imp 2738 89
+ 1043 1
= 2740 234
imp 2741 89
all 2742
imp 2743 89
imp 2744 1461
+ 234 1
= 2746 327
imp 2747 89
all 2748
imp 2749 89
+ 298 112
= 2751 1156
= 169 2655
imp 2753 89
all 2754
imp 2755 89
imp 2756 292
all 2757
all 2758
* 2343 5
s 2760
= 297 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 234
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 2759 2775
imp 2776 89
imp 2777 89
imp 252 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
= 336 1478
imp 2787 89
all 2788
imp 2789 89
+ 1483 127
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2790 2796
imp 2797 89
imp 2798 89
imp 1475 2799
imp 2800 89
imp 2801 89
imp 252 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 1544
imp 2811 89
imp 2812 89
imp 2786 2813
imp 2814 89
imp 2815 89
imp 2752 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2750 2830
imp 2831 89
imp 2745 2832
imp 2833 89
= 2740 296
imp 2835 89
all 2836
imp 2837 89
imp 2838 191
= 297 327
imp 2840 89
all 2841
imp 2842 89
= 2653 1156
imp 2715 1618
imp 2845 89
imp 2846 89
imp 2786 2847
imp 2848 89
imp 2849 89
imp 2844 2850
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
imp 2861 89
all 2862
imp 2863 89
imp 2843 2864
imp 2865 89
imp 2839 2866
imp 2867 89
imp 2868 2075
imp 2834 2869
imp 2739 2870
all 2871
all 2872
+ 1587 1
= 2874 335
imp 2875 89
all 2876
imp 2877 89
imp 2878 2043
= 336 1511
imp 2880 89
all 2881
imp 2882 89
= 1578 1120
v n18
s 2885
= 169 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 292
all 2891
all 2892
s 2481
* 2894 5
s 2895
= 297 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 234
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
imp 2909 89
imp 2893 2910
imp 2911 89
imp 2912 89
imp 252 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 2053
imp 2922 89
imp 2923 89
imp 2884 2924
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
imp 2883 2938
imp 2939 89
imp 2879 2940
imp 2941 89
+ 1511 1
= 2943 127
imp 2944 89
all 2945
imp 2946 89
imp 2947 1461
= 128 253
imp 2949 89
all 2950
imp 2951 89
= 1467 1119
= 169 2885
imp 2954 89
all 2955
imp 2956 89
imp 2957 292
all 2958
all 2959
* 2481 5
s 2961
= 297 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 234
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 89
imp 2960 2976
imp 2977 89
imp 2978 89
imp 252 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 1547
imp 2988 89
imp 2989 89
imp 2953 2990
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
imp 2952 3004
imp 3005 89
imp 2948 3006
imp 3007 89
= 2943 335
imp 3009 89
all 3010
imp 3011 89
imp 3012 191
= 336 253
imp 3014 89
all 3015
imp 3016 89
= 1578 1119
imp 2987 1621
imp 3019 89
imp 3020 89
imp 3018 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3017 3035
imp 3036 89
imp 3013 3037
imp 3038 89
imp 3039 2075
imp 3008 3040
imp 2942 3041
all 3042
all 3043
all 3044
spec 2082 234 2085
spec 3045 5 3046
spec 2873 17 3047
spec 2642 1 3048
spec 2468 112 3049
= 2332 5
imp 3051 89
all 3052
imp 3053 89
imp 3054 2194
= 8 338
imp 3056 89
all 3057
imp 3058 89
= 233 1511
imp 365 2238
imp 3061 89
imp 3062 89
imp 2378 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3059 3080
imp 3081 89
imp 3055 3082
imp 3083 89
subst 3084 127 6 2085 2085
mp 2330 3050 3085
mp 2146 3086 2085
= 1097 5
imp 3088 89
all 3089
imp 3090 89
imp 3091 1102
= 8 337
imp 3093 89
all 3094
imp 3095 89
= 233 253
imp 365 1190
imp 3098 89
imp 3099 89
imp 1147 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 3105 89
all 3106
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
imp 3096 3117
imp 3118 89
imp 3092 3119
imp 3120 89
subst 3121 127 6 2085 2085
mp 2262 3087 3122
refl 17
law 3124
subst 2189 17 2188 3123 3125
+ 1 127
= 128 3127
spec 15 112 2085
spec 3128 1 3129
subst 2187 2188 17 3126 3130
mp 114 2185 3131
intro 3132
mp 132 2085 3133
intro 3134
gen 3135
mp 2148 2184 3136
intro 3137
dne 3138
mp 117 2085 3139
intro 3140
gen 3141
mp 2088 2090 3142
intro 3143
dne 3144
mp 108 2085 3145
intro 3146
= 17 1
imp 3148 121
spec 110 5 2085
spec 3149 1 3150
= 1 5
= 1973 0
imp 3153 89
all 3154
imp 3155 89
imp 3156 1231
= 2 335
imp 3158 89
all 3159
imp 3160 89
= 1233 338
imp 2007 1291
imp 3163 89
imp 3164 89
imp 3162 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3161 3179
imp 3180 89
imp 3157 3181
imp 3182 89
imp 3156 191
imp 1282 1618
imp 3185 89
imp 3186 89
imp 2007 3187
imp 3188 89
imp 3189 89
imp 3162 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3161 3204
imp 3205 89
imp 3184 3206
imp 3207 89
= 1644 0
imp 3209 89
all 3210
imp 3211 89
imp 3212 1461
= 2 296
imp 3214 89
all 3215
imp 3216 89
= 1233 299
imp 1282 1544
imp 3219 89
imp 3220 89
imp 1685 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3217 3238
imp 3239 89
imp 3213 3240
imp 3241 89
imp 3212 191
imp 1685 3187
imp 3244 89
imp 3245 89
imp 3218 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3217 3260
imp 3261 89
imp 3243 3262
imp 3263 89
imp 3264 104
imp 3242 3265
= 2264 0
imp 3267 89
all 3268
imp 3269 89
imp 3270 1461
= 2 376
imp 3272 89
all 3273
imp 3274 89
= 1233 1043
imp 2306 3221
imp 3277 89
imp 3278 89
imp 3276 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3275 3293
imp 3294 89
imp 3271 3295
imp 3296 89
imp 3270 191
imp 2306 3187
imp 3299 89
imp 3300 89
imp 3276 3301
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
imp 3312 89
all 3313
imp 3314 89
imp 3275 3315
imp 3316 89
imp 3298 3317
imp 3318 89
imp 3319 104
imp 3297 3320
all 3321
= 2332 112
imp 3323 89
all 3324
imp 3325 89
imp 3326 1461
= 113 338
imp 3328 89
all 3329
imp 3330 89
= 1771 1511
imp 2378 1823
imp 3333 89
imp 3334 89
imp 3332 3335
imp 3336 89
imp 3337 89
all 3338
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
imp 3331 3349
imp 3350 89
imp 3327 3351
imp 3352 89
imp 3326 191
imp 2378 1848
imp 3355 89
imp 3356 89
imp 3332 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3331 3371
imp 3372 89
imp 3354 3373
imp 3374 89
imp 3375 104
imp 3353 3376
all 3377
all 3378
spec 1874 373 2085
spec 3379 0 3380
spec 3322 1 3381
spec 3266 51 3382
= 1644 5
imp 3384 89
all 3385
imp 3386 89
imp 3387 1461
= 8 296
imp 3389 89
all 3390
imp 3391 89
= 233 299
imp 365 1544
imp 3394 89
imp 3395 89
imp 1685 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3392 3413
imp 3414 89
imp 3388 3415
imp 3416 89
subst 3417 17 0 2085 2085
mp 3208 3383 3418
spec 1312 373 2085
mp 3183 3419 3420
refl 1
law 3422
subst 3152 1 51 3421 3423
= 336 0
imp 3425 89
all 3426
imp 3427 89
imp 3428 1231
= 2 127
imp 3430 89
all 3431
imp 3432 89
= 1233 337
imp 1796 1291
imp 3435 89
imp 3436 89
imp 3434 3437
imp 3438 89
imp 3439 89
all 3440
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
imp 3433 3451
imp 3452 89
imp 3429 3453
imp 3454 89
imp 3428 1461
imp 1796 3221
imp 3457 89
imp 3458 89
imp 3434 3459
imp 3460 89
imp 3461 89
all 3462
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
imp 3433 3473
imp 3474 89
imp 3456 3475
imp 3476 89
= 297 0
imp 3478 89
all 3479
imp 3480 89
imp 3481 2043
= 2 234
imp 3483 89
all 3484
imp 3485 89
= 1233 298
imp 1282 2050
imp 3488 89
imp 3489 89
imp 1503 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3486 3507
imp 3508 89
imp 3482 3509
imp 3510 89
imp 3481 191
imp 1503 3187
imp 3513 89
imp 3514 89
imp 3487 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3486 3529
imp 3530 89
imp 3512 3531
imp 3532 89
imp 3533 3148
imp 3511 3534
= 2091 0
imp 3536 89
all 3537
imp 3538 89
imp 3539 1461
= 2 375
imp 3541 89
all 3542
imp 3543 89
= 1233 327
imp 2125 3221
imp 3546 89
imp 3547 89
imp 3545 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3544 3562
imp 3563 89
imp 3540 3564
imp 3565 89
imp 3539 191
imp 2125 3187
imp 3568 89
imp 3569 89
imp 3545 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3544 3584
imp 3585 89
imp 3567 3586
imp 3587 89
imp 3588 104
imp 3566 3589
all 3590
imp 2406 191
imp 1147 1848
imp 3593 89
imp 3594 89
imp 2412 3595
imp 3596 89
imp 3597 89
all 3598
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
imp 2411 3609
imp 3610 89
imp 3592 3611
imp 3612 89
imp 3613 104
imp 2433 3614
all 3615
all 3616
spec 1874 112 2085
spec 3617 0 3618
spec 3591 5 3619
spec 3535 51 3620
= 297 5
imp 3622 89
all 3623
imp 3624 89
imp 3625 2043
= 8 234
imp 3627 89
all 3628
imp 3629 89
= 233 298
imp 365 2050
imp 3632 89
imp 3633 89
imp 1503 3634
imp 3635 89
imp 3636 89
imp 3631 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3630 3651
imp 3652 89
imp 3626 3653
imp 3654 89
subst 3655 17 0 2085 2085
mp 3477 3621 3656
spec 1312 112 2085
mp 3455 3657 3658
subst 3148 51 1 3424 3659
mp 104 3151 3660
mp 108 2085 3661
intro 3662
mp 2084 3147 3663
intro 3664
dne 3665
intro 3666
intro 3667
gen 3668
gen 3669
gen 3670
gen 3671
intro 3672
= 2264 296
imp 3674 89
all 3675
imp 3676 89
imp 3677 2194
= 297 376
imp 3679 89
all 3680
imp 3681 89
= 2653 1043
imp 2715 2238
imp 3684 89
imp 3685 89
imp 2306 3686
imp 3687 89
imp 3688 89
imp 3683 3689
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
imp 3682 3703
imp 3704 89
imp 3678 3705
imp 3706 89
imp 3677 191
imp 2306 2847
imp 3709 89
imp 3710 89
imp 3683 3711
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
imp 3722 89
all 3723
imp 3724 89
imp 3682 3725
imp 3726 89
imp 3708 3727
imp 3728 89
= 112 1
imp 3729 3730
imp 3707 3731
= 2332 376
imp 3733 89
all 3734
imp 3735 89
imp 3736 1461
= 2091 338
imp 3738 89
all 3739
imp 3740 89
+ 1043 112
= 3742 1511
= 336 2281
imp 3744 89
all 3745
imp 3746 89
+ 2286 127
= 17 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3747 3753
imp 3754 89
imp 3755 89
imp 2278 3756
imp 3757 89
imp 3758 89
imp 252 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 1544
imp 3768 89
imp 3769 89
imp 2378 3770
imp 3771 89
imp 3772 89
imp 3743 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3741 3787
imp 3788 89
imp 3737 3789
imp 3790 89
imp 3736 191
imp 3767 1618
imp 3793 89
imp 3794 89
imp 2378 3795
imp 3796 89
imp 3797 89
imp 3743 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3741 3812
imp 3813 89
imp 3792 3814
imp 3815 89
imp 3816 104
imp 3791 3817
all 3818
= 2469 112
imp 3820 89
all 3821
imp 3822 89
imp 3823 1461
= 113 299
imp 3825 89
all 3826
imp 3827 89
= 1771 1476
imp 2516 1823
imp 3830 89
imp 3831 89
imp 3829 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3828 3846
imp 3847 89
imp 3824 3848
imp 3849 89
imp 3823 191
imp 2516 1848
imp 3852 89
imp 3853 89
imp 3829 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3828 3868
imp 3869 89
imp 3851 3870
imp 3871 89
imp 3872 104
imp 3850 3873
all 3874
all 3875
spec 1874 335 2085
spec 3876 373 3877
spec 3819 17 3878
spec 3732 8 3879
mp 2074 3880 2085
= 2091 234
imp 3882 89
all 3883
imp 3884 89
imp 3885 2043
= 2746 375
imp 3887 89
all 3888
imp 3889 89
= 2751 327
imp 2810 2050
imp 3892 89
imp 3893 89
imp 2125 3894
imp 3895 89
imp 3896 89
imp 3891 3897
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
imp 3908 89
all 3909
imp 3910 89
imp 3890 3911
imp 3912 89
imp 3886 3913
imp 3914 89
= 2091 296
imp 3916 89
all 3917
imp 3918 89
imp 3919 191
= 297 375
imp 3921 89
all 3922
imp 3923 89
= 2653 327
imp 2125 2847
imp 3926 89
imp 3927 89
imp 3925 3928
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
imp 3924 3942
imp 3943 89
imp 3920 3944
imp 3945 89
= 25 0
imp 3677 3947
+ 375 127
* 59 3949
= 3950 17
imp 3951 89
imp 403 3952
imp 3953 89
imp 3954 89
imp 2715 3955
imp 3956 89
imp 3957 89
imp 2306 3958
imp 3959 89
imp 3960 89
imp 3683 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3682 3975
imp 3976 89
imp 3948 3977
imp 3978 89
imp 3946 3979
imp 3915 3980
imp 1101 1461
imp 1184 1544
imp 3983 89
imp 3984 89
imp 1147 3985
imp 3986 89
imp 3987 89
imp 1110 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 1108 4002
imp 4003 89
imp 3982 4004
imp 4005 89
= 1097 376
imp 4007 89
all 4008
imp 4009 89
imp 4010 191
= 2091 337
imp 4012 89
all 4013
imp 4014 89
= 3742 253
imp 1147 3795
imp 4017 89
imp 4018 89
imp 4016 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4015 4033
imp 4034 89
imp 4011 4035
imp 4036 89
imp 3736 216
imp 3767 1692
imp 4039 89
imp 4040 89
imp 2378 4041
imp 4042 89
imp 4043 89
imp 3743 4044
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
imp 3741 4058
imp 4059 89
imp 4038 4060
imp 4061 89
imp 4037 4062
imp 4006 4063
all 4064
= 2541 112
imp 4066 89
all 4067
imp 4068 89
imp 4069 1461
= 113 298
imp 4071 89
all 4072
imp 4073 89
= 1771 1035
imp 2585 1823
imp 4076 89
imp 4077 89
imp 4075 4078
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
imp 4089 89
all 4090
imp 4091 89
imp 4074 4092
imp 4093 89
imp 4070 4094
imp 4095 89
= 2541 373
imp 4097 89
all 4098
imp 4099 89
imp 4100 191
= 374 298
imp 4102 89
all 4103
imp 4104 89
= 1912 1035
imp 2585 1951
imp 4107 89
imp 4108 89
imp 4106 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4105 4123
imp 4124 89
imp 4101 4125
imp 4126 89
= 2469 373
imp 4128 89
all 4129
imp 4130 89
imp 4131 216
= 374 299
imp 4133 89
all 4134
imp 4135 89
= 1912 1476
imp 2516 2010
imp 4138 89
imp 4139 89
imp 4137 4140
imp 4141 89
imp 4142 89
all 4143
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
imp 4136 4154
imp 4155 89
imp 4132 4156
imp 4157 89
imp 4127 4158
imp 4096 4159
all 4160
all 4161
spec 2036 127 2085
spec 4162 112 4163
spec 4065 5 4164
spec 3981 1 4165
mp 1568 4166 2085
mp 1642 4167 2085
mp 1716 3881 4168
intro 4169
intro 4170
intro 4171
gen 4172
gen 4173
gen 4174
gen 4175
gen 4176
mp 2083 3673 4177
intro 4178
s 373
+ 4180 1
= 4181 17
imp 4182 89
all 4183
imp 4184 89
imp 4185 191
= 25 373
imp 4187 89
all 4188
imp 4189 89
= 1033 376
= 297 1923
imp 4192 89
all 4193
imp 4194 89
+ 1928 234
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 89
imp 1920 4204
imp 4205 89
imp 4206 89
imp 252 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 1735
imp 4216 89
imp 4217 89
imp 4191 4218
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
imp 4229 89
all 4230
imp 4231 89
imp 4190 4232
imp 4233 89
imp 4186 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
all 4239
imp 2041 4240
all 4241
imp 465 191
imp 3947 89
all 4244
imp 4245 89
= 1033 0
= 297 239
imp 4248 89
all 4249
imp 4250 89
+ 244 234
= 17 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4251 4257
imp 4258 89
imp 4259 89
imp 443 4260
imp 4261 89
imp 4262 89
imp 252 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 1735
imp 4272 89
imp 4273 89
imp 4247 4274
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
imp 4285 89
all 4286
imp 4287 89
imp 4246 4288
imp 4289 89
imp 4243 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
all 4295
ind 2041
imp 469 231
imp 216 89
all 4299
imp 4300 89
= 233 0
imp 4271 412
imp 4303 89
imp 4304 89
imp 4302 4305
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
imp 4301 4319
imp 4320 89
imp 4298 4321
imp 4322 89
spec 4293 0 2085
imp 469 4323
spec 435 0 2085
spec 4325 1 4326
= 0 1
imp 4328 89
imp 4329 469
imp 97 4330
spec 210 0 2085
spec 4331 1 4332
spec 97 1 2085
mp 97 4333 4334
refl 0
law 4336
subst 191 0 1 2085 4337
mp 191 2085 4338
intro 4339
mp 4329 4335 4340
mp 469 4327 4341
mp 4323 4324 4342
intro 4343
mp 4295 2085 4344
intro 4345
imp 469 1231
imp 4271 1880
imp 4348 89
imp 4349 89
imp 4302 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4301 4364
imp 4365 89
imp 4347 4366
imp 4367 89
spec 4293 51 2085
subst 3152 1 0 2085 3423
spec 1312 0 2085
subst 4368 0 1 4370 4371
mp 4368 4369 4372
intro 4373
mp 4295 2085 4374
intro 4375
mp 192 4346 4376
intro 4377
dne 4378
gen 4379
mp 4296 4297 4380
spec 198 1 2085
mp 192 4382 2085
= 1973 112
imp 4384 89
all 4385
imp 4386 89
imp 4387 191
= 113 335
imp 4389 89
all 4390
imp 4391 89
= 1771 338
imp 2007 1848
imp 4394 89
imp 4395 89
imp 4393 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4392 4410
imp 4411 89
imp 4388 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
= 336 17
imp 4418 89
all 4419
imp 4420 89
imp 4421 191
= 25 127
imp 4423 89
all 4424
imp 4425 89
= 1033 337
imp 1796 1735
imp 4428 89
imp 4429 89
imp 4427 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4426 4444
imp 4445 89
imp 4422 4446
imp 4447 89
imp 4448 89
all 4449
= 297 17
imp 4451 89
all 4452
imp 4453 89
imp 4454 191
= 25 234
imp 4456 89
all 4457
imp 4458 89
= 1033 298
imp 1503 1735
imp 4461 89
imp 4462 89
imp 4460 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4459 4477
imp 4478 89
imp 4455 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
spec 4484 1 2085
= 1644 127
imp 4486 89
all 4487
imp 4488 89
imp 4489 191
= 128 296
imp 4491 89
all 4492
imp 4493 89
= 1467 299
imp 1538 1618
imp 4496 89
imp 4497 89
imp 1685 4498
imp 4499 89
imp 4500 89
imp 4495 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4494 4515
imp 4516 89
imp 4490 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
= 297 373
imp 4523 89
all 4524
imp 4525 89
imp 4526 191
= 374 234
imp 4528 89
all 4529
imp 4530 89
= 1912 298
imp 1503 1951
imp 4533 89
imp 4534 89
imp 4532 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4531 4549
imp 4550 89
imp 4527 4551
imp 4552 89
imp 4553 89
all 4554
imp 2148 89
spec 4556 6 2085
= 2264 234
imp 4558 89
all 4559
imp 4560 89
imp 4561 191
= 2746 376
imp 4563 89
all 4564
imp 4565 89
= 2751 1043
imp 2810 1618
imp 4568 89
imp 4569 89
imp 2306 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4566 4587
imp 4588 89
imp 4562 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4489 216
imp 1538 1692
imp 4596 89
imp 4597 89
imp 1685 4598
imp 4599 89
imp 4600 89
imp 4495 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4494 4615
imp 4616 89
imp 4595 4617
imp 4618 89
spec 4592 8 2085
= 2264 5
imp 4621 89
all 4622
imp 4623 89
= 18 0
imp 4624 4625
= 8 376
imp 4627 89
all 4628
imp 4629 89
= 233 1043
+ 375 234
* 59 4632
= 4633 17
imp 4634 89
imp 403 4635
imp 4636 89
imp 4637 89
imp 365 4638
imp 4639 89
imp 4640 89
imp 2306 4641
imp 4642 89
imp 4643 89
imp 4631 4644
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
imp 4655 89
all 4656
imp 4657 89
imp 4630 4658
imp 4659 89
imp 4626 4660
imp 4661 89
= 1 127
refl 112
law 4664
subst 4663 112 168 2085 4665
= 297 112
imp 4667 89
all 4668
imp 4669 89
imp 4670 1461
= 113 234
imp 4672 89
all 4673
imp 4674 89
= 1771 298
imp 1503 1823
imp 4677 89
imp 4678 89
imp 4676 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4675 4693
imp 4694 89
imp 4671 4695
imp 4696 89
= 2091 127
imp 4698 89
all 4699
imp 4700 89
imp 4701 2043
= 128 375
imp 4703 89
all 4704
imp 4705 89
= 1467 327
imp 1538 2050
imp 4708 89
imp 4709 89
imp 2125 4710
imp 4711 89
imp 4712 89
imp 4707 4713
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
imp 4706 4727
imp 4728 89
imp 4702 4729
imp 4730 89
= 2091 335
imp 4732 89
all 4733
imp 4734 89
imp 4735 191
= 336 375
imp 4737 89
all 4738
imp 4739 89
= 1578 327
imp 2125 1621
imp 4742 89
imp 4743 89
imp 4741 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4740 4758
imp 4759 89
imp 4736 4760
imp 4761 89
= 2264 335
imp 4763 89
all 4764
imp 4765 89
imp 4766 3947
= 336 376
imp 4768 89
all 4769
imp 4770 89
= 1578 1043
imp 1614 3955
imp 4773 89
imp 4774 89
imp 2306 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 89
all 4781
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
imp 4771 4792
imp 4793 89
imp 4767 4794
imp 4795 89
imp 4762 4796
imp 4731 4797
= 1097 234
imp 4799 89
all 4800
imp 4801 89
imp 4802 1461
= 2746 337
imp 4804 89
all 4805
imp 4806 89
= 2751 253
imp 1147 2813
imp 4809 89
imp 4810 89
imp 4808 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4807 4825
imp 4826 89
imp 4803 4827
imp 4828 89
= 1097 296
imp 4830 89
all 4831
imp 4832 89
imp 4833 191
= 297 337
imp 4835 89
all 4836
imp 4837 89
= 2653 253
imp 1147 2847
imp 4840 89
imp 4841 89
imp 4839 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4838 4856
imp 4857 89
imp 4834 4858
imp 4859 89
= 2332 296
imp 4861 89
all 4862
imp 4863 89
imp 4864 216
= 297 338
imp 4866 89
all 4867
imp 4868 89
= 2653 1511
imp 2715 1692
imp 4871 89
imp 4872 89
imp 2378 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4869 4890
imp 4891 89
imp 4865 4892
imp 4893 89
imp 4860 4894
imp 4829 4895
all 4896
spec 4162 17 4163
spec 4897 5 4898
spec 4798 1 4899
mp 4697 4900 2085
mp 4553 4901 2085
subst 4662 168 112 4666 4902
mp 4619 4620 4903
intro 4904
mp 4594 2085 4905
intro 4906
gen 4907
mp 4555 4557 4908
intro 4909
dne 4910
mp 4522 2085 4911
intro 4912
gen 4913
mp 4450 4485 4914
intro 4915
dne 4916
mp 4417 2085 4917
intro 4918
gen 4919
mp 196 4383 4920
intro 4921
dne 4922
mp 4239 2085 4923
intro 4924
+ 276 1
= 4926 5
imp 4927 89
all 4928
imp 4929 89
imp 4930 1231
= 8 168
imp 4932 89
all 4933
imp 4934 89
= 233 296
= 297 2207
imp 4937 89
all 4938
imp 4939 89
+ 2212 234
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 4948 89
imp 2204 4949
imp 4950 89
imp 4951 89
imp 252 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 1880
imp 4961 89
imp 4962 89
imp 4936 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4935 4977
imp 4978 89
imp 4931 4979
imp 4980 89
spec 4237 51 2085
= 4181 5
imp 4983 89
all 4984
imp 4985 89
imp 4986 1231
= 8 373
imp 4988 89
all 4989
imp 4990 89
= 233 376
imp 4215 1880
imp 4993 89
imp 4994 89
imp 4992 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 4991 5009
imp 5010 89
imp 4987 5011
imp 5012 89
spec 1312 6 2085
subst 5013 0 1 4370 5014
mp 4981 4982 5015
intro 5016
mp 4239 2085 5017
intro 5018
mp 192 4925 5019
intro 5020
dne 5021
gen 5022
intro 5023
gen 5024
mp 4242 4381 5025
mp 2042 4179 5026
intro 5027
imp 1765 89
= 112 17
imp 5030 89
= 17 112
imp 5032 89
imp 3730 89
= 336 5
imp 5035 89
all 5036
imp 5037 89
imp 5034 5038
imp 853 5039
spec 210 17 2085
spec 5040 112 5041
imp 3625 89
imp 5043 3630
spec 1316 112 2085
spec 5044 17 5045
mp 5029 5046 2085
mp 1770 5042 5047
subst 2189 17 112 2085 3125
mp 5030 2085 5049
intro 5050
mp 5033 5048 5051
imp 1648 4625
imp 1614 4638
imp 5054 89
imp 5055 89
imp 1685 5056
imp 5057 89
imp 5058 89
imp 1650 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 785 5073
imp 5074 89
imp 5053 5075
imp 5076 89
imp 1572 1461
imp 1614 1544
imp 5079 89
imp 5080 89
imp 1503 5081
imp 5082 89
imp 5083 89
imp 1579 5084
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
imp 1577 5098
imp 5099 89
imp 5078 5100
imp 5101 89
imp 1460 2043
imp 1503 4710
imp 5104 89
imp 5105 89
imp 1468 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 1466 5120
imp 5121 89
imp 5103 5122
imp 5123 89
+ 335 5
= 5125 234
imp 3885 2194
imp 2810 2238
imp 5128 89
imp 5129 89
imp 2125 5130
imp 5131 89
imp 5132 89
imp 3891 5133
imp 5134 89
imp 5135 89
all 5136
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
imp 3890 5147
imp 5148 89
imp 5127 5149
imp 5150 89
= 113 0
imp 3677 5152
+ 337 127
* 59 5154
= 5155 17
imp 5156 89
imp 403 5157
imp 5158 89
imp 5159 89
imp 2715 5160
imp 5161 89
imp 5162 89
imp 2306 5163
imp 5164 89
imp 5165 89
imp 3683 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 3682 5180
imp 5181 89
imp 5153 5182
imp 5183 89
imp 3946 5184
imp 5151 5185
imp 5126 5186
+ 296 17
= 5188 375
imp 5189 4064
all 5190
+ 376 17
= 5192 337
= 2541 337
imp 5194 89
all 5195
imp 5196 89
imp 5197 1461
+ 337 1
= 5199 298
imp 5200 89
all 5201
imp 5202 89
+ 253 112
= 5204 1035
= 336 1122
imp 5206 89
all 5207
imp 5208 89
+ 1127 127
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 89
imp 1118 5218
imp 5219 89
imp 5220 89
imp 252 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 1544
imp 5230 89
imp 5231 89
imp 2585 5232
imp 5233 89
imp 5234 89
imp 5205 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5203 5249
imp 5250 89
imp 5198 5251
imp 5252 89
= 2541 338
imp 5254 89
all 5255
imp 5256 89
imp 5257 191
= 1097 298
imp 5259 89
all 5260
imp 5261 89
+ 1511 112
= 5263 1035
= 336 2353
imp 5265 89
all 5266
imp 5267 89
+ 2358 127
= 17 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5268 5274
imp 5275 89
imp 5276 89
imp 2350 5277
imp 5278 89
imp 5279 89
imp 252 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 1618
imp 5289 89
imp 5290 89
imp 2585 5291
imp 5292 89
imp 5293 89
imp 5264 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5262 5308
imp 5309 89
imp 5258 5310
imp 5311 89
= 2469 338
imp 5313 89
all 5314
imp 5315 89
imp 5316 216
= 1097 299
imp 5318 89
all 5319
imp 5320 89
= 5263 1476
imp 5288 1692
imp 5323 89
imp 5324 89
imp 2516 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5321 5342
imp 5343 89
imp 5317 5344
imp 5345 89
imp 5312 5346
imp 5253 5347
imp 5193 5348
all 5349
all 5350
= 1455 298
= 2740 127
imp 5353 89
all 5354
imp 5355 89
imp 5356 1461
= 128 327
imp 5358 89
all 5359
imp 5360 89
= 1467 1156
imp 2786 1547
imp 5363 89
imp 5364 89
imp 5362 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5361 5379
imp 5380 89
imp 5357 5381
imp 5382 89
= 2740 335
imp 5384 89
all 5385
imp 5386 89
imp 5387 191
= 336 327
imp 5389 89
all 5390
imp 5391 89
= 1578 1156
imp 2786 1621
imp 5394 89
imp 5395 89
imp 5393 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5392 5410
imp 5411 89
imp 5388 5412
imp 5413 89
= 2643 335
imp 5415 89
all 5416
imp 5417 89
imp 5418 216
= 336 1043
imp 5420 89
all 5421
imp 5422 89
= 1578 1157
imp 2691 1695
imp 5425 89
imp 5426 89
imp 5424 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5423 5441
imp 5442 89
imp 5419 5443
imp 5444 89
imp 5414 5445
imp 5383 5446
imp 5352 5447
all 5448
all 5449
all 5450
spec 1723 127 2085
spec 5451 112 5452
spec 5351 1 5453
spec 5191 17 5454
spec 5187 5 5455
mp 1908 5456 2085
mp 5124 5457 2085
mp 5102 5458 2085
mp 5077 2085 5459
intro 5460
gen 5461
mp 1910 5052 5462
intro 5463
dne 5464
mp 2031 2085 5465
intro 5466
imp 1648 191
imp 1685 1621
imp 5469 89
imp 5470 89
imp 1650 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 785 5485
imp 5486 89
imp 5468 5487
imp 5488 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 5493 89
all 5494
imp 5495 89
imp 5496 1231
= 113 112
imp 5498 89
all 5499
imp 5500 89
= 1771 375
imp 1820 1288
imp 5503 89
imp 5504 89
imp 1070 5505
imp 5506 89
imp 5507 89
imp 5502 5508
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
imp 5519 89
all 5520
imp 5521 89
imp 5501 5522
imp 5523 89
imp 5497 5524
imp 5525 89
imp 5496 1461
imp 1070 1823
imp 5528 89
imp 5529 89
imp 5502 5530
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
imp 5541 89
all 5542
imp 5543 89
imp 5501 5544
imp 5545 89
imp 5527 5546
imp 5547 89
= 336 127
imp 5549 89
all 5550
imp 5551 89
imp 5552 2043
= 128 127
imp 5554 89
all 5555
imp 5556 89
= 1467 337
imp 1796 4710
imp 5559 89
imp 5560 89
imp 5558 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5557 5575
imp 5576 89
imp 5553 5577
imp 5578 89
imp 5552 191
imp 1796 4498
imp 5581 89
imp 5582 89
imp 5558 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5557 5597
imp 5598 89
imp 5580 5599
imp 5600 89
imp 5601 3148
imp 5579 5602
= 297 234
imp 5604 89
all 5605
imp 5606 89
imp 5607 1461
= 2746 234
imp 5609 89
all 5610
imp 5611 89
= 2751 298
imp 1503 2813
imp 5614 89
imp 5615 89
imp 5613 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5612 5630
imp 5631 89
imp 5608 5632
imp 5633 89
imp 5607 191
imp 1503 4570
imp 5636 89
imp 5637 89
imp 5613 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5612 5652
imp 5653 89
imp 5635 5654
imp 5655 89
imp 5656 104
imp 5634 5657
all 5658
= 2091 112
imp 5660 89
all 5661
imp 5662 89
imp 5663 1461
= 113 375
imp 5665 89
all 5666
imp 5667 89
= 1771 327
imp 2125 1823
imp 5670 89
imp 5671 89
imp 5669 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5668 5686
imp 5687 89
imp 5664 5688
imp 5689 89
imp 5663 191
imp 2125 1848
imp 5692 89
imp 5693 89
imp 5669 5694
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
imp 5705 89
all 5706
imp 5707 89
imp 5668 5708
imp 5709 89
imp 5691 5710
imp 5711 89
imp 5712 104
imp 5690 5713
all 5714
all 5715
spec 1874 17 2085
spec 5716 17 5717
spec 5659 5 5718
spec 5603 51 5719
= 7 127
imp 5721 89
all 5722
imp 5723 89
imp 5724 2043
= 1467 127
imp 1258 4710
imp 5727 89
imp 5728 89
imp 5726 5729
imp 5730 89
imp 5731 89
all 5732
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
imp 853 5743
imp 5744 89
imp 5725 5745
imp 5746 89
subst 5747 112 17 2085 2085
mp 5548 5720 5748
spec 1901 17 2085
mp 5526 5749 5750
refl 5
law 5752
subst 5492 5 51 5751 5753
= 456 51
imp 1642 191
imp 1572 5756
imp 2146 191
imp 2095 5758
all 5759
spec 1760 112 2085
spec 5760 168 5761
spec 5757 1 5762
= 7 335
imp 5764 89
all 5765
imp 5766 89
subst 4663 112 17 2085 4665
spec 92 168 2085
subst 5767 17 112 5768 5769
mp 1906 5763 5770
mp 1972 5771 2085
subst 3152 1 0 5772 3423
add0 51
law 5774
subst 5755 0 1 5773 5775
subst 5491 51 5 5754 5776
refl 8
law 5778
subst 5490 8 51 5777 5779
imp 5767 1231
= 1578 127
imp 1614 1288
imp 5783 89
imp 5784 89
imp 1258 5785
imp 5786 89
imp 5787 89
imp 5782 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5038 5802
imp 5803 89
imp 5781 5804
imp 5805 89
= 373 193
refl 168
law 5808
subst 5807 17 112 5768 5809
spec 1901 168 2085
subst 5806 168 373 5810 5811
subst 5489 51 8 5780 5812
mp 2031 2085 5813
intro 5814
mp 5031 5467 5815
intro 5816
dne 5817
mp 2031 2085 5818
intro 5819
= 13 0
imp 1460 191
imp 1503 4498
imp 5823 89
imp 5824 89
imp 1468 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 1466 5839
imp 5840 89
imp 5822 5841
imp 5842 89
imp 5843 191
imp 1460 5844
spec 5760 17 5761
spec 5845 5 5846
mp 1765 5847 2085
mp 1844 5848 2085
subst 5492 5 0 5849 5753
= 2 0
= 113 373
imp 5852 89
all 5853
imp 5854 89
imp 853 3625
imp 1460 5856
= 2091 5
imp 5858 89
all 5859
imp 5860 89
imp 108 5861
imp 2095 5862
all 5863
spec 125 373 2085
spec 5864 17 5865
spec 5857 168 5866
mp 1765 5867 2085
spec 102 17 2085
mp 5855 5868 5869
mp 1906 5763 5870
mp 1972 5871 2085
subst 3152 1 0 5872 3423
add0 0
law 5874
subst 5851 0 1 5873 5875
subst 5821 0 5 5850 5876
subst 5490 8 0 5877 5779
imp 3387 231
imp 1685 412
imp 5880 89
imp 5881 89
imp 3393 5882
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
imp 3392 5896
imp 5897 89
imp 5879 5898
imp 5899 89
imp 3387 5900
spec 435 373 2085
spec 5901 168 5902
= 1644 6
imp 5904 89
all 5905
imp 5906 89
imp 3625 5907
spec 175 373 2085
spec 5908 17 5909
mp 1765 5910 2085
mp 1977 5903 5911
subst 5489 0 8 5878 5912
mp 2031 2085 5913
intro 5914
mp 5029 5820 5915
intro 5916
dne 5917
intro 5918
intro 5919
gen 5920
gen 5921
gen 5922
gen 5923
mp 2037 5028 5924
intro 5925
spec 1031 1 2085
= 169 17
imp 5928 89
all 5929
imp 5930 89
imp 5931 1231
= 25 17
imp 5933 89
all 5934
imp 5935 89
= 1033 234
imp 1094 1288
imp 5938 89
imp 5939 89
imp 326 5940
imp 5941 89
imp 5942 89
imp 5937 5943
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
imp 5954 89
all 5955
imp 5956 89
imp 5936 5957
imp 5958 89
imp 5932 5959
imp 5960 89
* 52 51
= 5962 1
+ 5 0
= 5964 5
+ 17 0
= 5966 17
= 1283 5
imp 5968 5526
imp 1341 5969
imp 1437 5970
imp 1437 5971
imp 5967 5972
+ 112 0
= 5974 112
= 297 378
imp 5976 89
all 5977
imp 5978 89
+ 383 234
= 17 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5979 5985
imp 5986 89
imp 5987 89
imp 372 5988
imp 5989 89
imp 5990 89
imp 252 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
= 336 378
imp 6000 89
all 6001
imp 6002 89
+ 383 127
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
imp 6011 89
imp 372 6012
imp 6013 89
imp 6014 89
imp 252 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 5552 1231
imp 1538 1288
imp 6025 89
imp 6026 89
imp 1796 6027
imp 6028 89
imp 6029 89
imp 5558 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 5557 6044
imp 6045 89
imp 6024 6046
imp 6047 89
imp 1284 6048
imp 1341 6049
imp 6023 6050
imp 5999 6051
imp 5975 6052
all 6053
+ 127 0
= 6055 127
imp 5607 1231
imp 2810 1288
imp 6058 89
imp 6059 89
imp 1503 6060
imp 6061 89
imp 6062 89
imp 5613 6063
imp 6064 89
imp 6065 89
all 6066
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
imp 5612 6077
imp 6078 89
imp 6057 6079
imp 6080 89
imp 1284 6081
imp 1341 6082
imp 365 6083
imp 1258 6084
imp 6056 6085
all 6086
all 6087
= 2091 375
imp 6089 89
all 6090
imp 6091 89
imp 6092 1231
= 1104 375
imp 6094 89
all 6095
imp 6096 89
= 1109 327
imp 1184 1288
imp 6099 89
imp 6100 89
imp 2125 6101
imp 6102 89
imp 6103 89
imp 6098 6104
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
imp 6097 6118
imp 6119 89
imp 6093 6120
imp 6121 89
imp 1284 6122
imp 403 6123
imp 1094 6124
imp 326 6125
imp 5937 6126
all 6127
all 6128
all 6129
= 1097 337
imp 6131 89
all 6132
imp 6133 89
imp 6134 1102
= 5199 337
imp 6136 89
all 6137
imp 6138 89
= 5204 253
imp 5229 1190
imp 6141 89
imp 6142 89
imp 1147 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6139 6160
imp 6161 89
imp 6135 6162
imp 6163 89
imp 1096 6164
imp 403 6165
imp 1820 6166
imp 1070 6167
imp 5502 6168
all 6169
all 6170
all 6171
all 6172
= 2541 375
imp 6174 89
all 6175
imp 6176 89
imp 6177 1102
= 1104 298
imp 6179 89
all 6180
imp 6181 89
= 1109 1035
imp 2585 1193
imp 6184 89
imp 6185 89
imp 6183 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6182 6200
imp 6201 89
imp 6178 6202
imp 6203 89
imp 1096 6204
imp 403 6205
imp 1094 6206
imp 1796 6207
imp 4427 6208
all 6209
all 6210
all 6211
all 6212
all 6213
spec 1225 5 2085
spec 6214 5 6215
spec 6173 51 6216
spec 6130 0 6217
spec 6088 1 6218
spec 6054 1 6219
spec 5973 51 6220
add0 5
law 6222
mp 5965 6221 6223
mp 987 6224 2085
mp 987 6225 2085
mp 455 6226 2085
* 5 51
* 6228 51
= 6229 1
spec 53 1 2085
= 6229 52
refl 5962
law 6233
subst 6232 52 1 6231 6234
subst 6230 52 1 6231 6235
mp 5963 6227 6236
mp 5961 2085 6237
intro 6238
gen 6239
mp 1030 5927 6240
intro 6241
dne 6242
gen 6243
mp 1902 5926 6244
intro 6245
= 374 301
imp 6247 89
all 6248
imp 6249 89
+ 306 112
= 17 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6250 6256
imp 6257 89
imp 6258 89
imp 295 6259
imp 6260 89
imp 6261 89
imp 252 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
spec 1031 127 2085
= 127 112
imp 403 89
all 6275
spec 1031 17 2085
= 234 127
= 69 193
imp 6279 89
all 6280
= 59 0
imp 6282 89
spec 198 59 2085
= 0 59
imp 469 4329
spec 189 0 2085
spec 6286 59 6287
= 456 148
imp 6289 89
all 6290
imp 6291 89
imp 469 6292
imp 716 6293
spec 476 5 2085
spec 6294 1 6295
= 374 1513
imp 6297 89
all 6298
imp 6299 89
+ 1518 112
= 17 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
imp 6308 89
imp 1510 6309
imp 6310 89
imp 6311 89
imp 252 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 469
spec 1726 375 2085
spec 6321 5 6322
mp 1820 6323 2085
mp 465 6296 6324
= 374 340
imp 6326 89
all 6327
imp 6328 89
+ 345 112
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 89
imp 334 6338
imp 6339 89
imp 6340 89
imp 252 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 469
spec 1726 112 2085
spec 6350 1 6351
mp 403 6352 2085
mp 469 6325 6353
mp 473 6288 6354
= 1 69
refl 59
law 6357
subst 6356 59 0 2085 6358
mp 6285 6355 6359
intro 6360
mp 6283 6284 6361
= 375 234
* 375 193
* 234 193
= 6364 6365
* 337 193
= 6367 6364
= 337 375
imp 6368 6369
* 298 193
= 6371 221
= 298 5
imp 6372 6373
all 6374
spec 229 375 2085
spec 6375 234 6376
spec 6370 1 6377
* 337 1
* 375 1
= 6379 6380
* 337 572
= 6382 1
* 69 375
* 234 69
* 572 337
= 6386 1
= 127 1
* 69 234
* 572 375
= 6390 1
* 17 234
* 5 6392
* 375 572
= 1 6394
= 6394 1
* 5 17
* 234 6397
* 17 112
* 375 6399
= 6400 1
* 234 17
* 5 6402
* 375 112
* 17 6404
= 6405 70
* 1 375
= 6380 6407
spec 66 234 2085
spec 6408 17 6409
refl 6403
law 6411
subst 6406 6402 6392 6410 6412
* 5 234
* 6414 17
* 17 375
* 6416 1
* 17 6380
= 6417 6418
* 148 1
* 112 59
= 6420 6421
all 6422
spec 86 5 2085
spec 6423 234 6424
spec 6419 17 6425
* 234 5
* 6427 17
* 375 17
* 6429 112
* 1 112
= 6430 6431
spec 6408 5 6409
refl 6428
law 6434
subst 6432 6427 6414 6433 6435
= 1 6430
* 6429 1
* 375 70
= 6438 6439
* 337 5
* 6441 1
* 337 59
= 6442 6443
all 6444
spec 86 234 2085
spec 6445 5 6446
spec 6440 17 6447
subst 6437 6428 6398 6448 6435
subst 6401 6428 6415 6436 6449
subst 6401 6415 6403 6426 6450
subst 6401 6403 6393 6413 6451
= 6394 6380
= 478 6431
spec 66 17 2085
spec 6454 5 6455
refl 6385
law 6457
subst 6453 69 6397 6456 6458
subst 6396 6398 6393 6452 6459
subst 6395 6385 6393 6460 6458
* 6397 234
* 6399 1
* 17 478
= 6463 6464
spec 6423 17 6424
spec 6465 234 6466
= 6390 6407
refl 6389
law 6469
subst 6468 69 6397 6456 6470
subst 6391 6462 6393 6467 6471
subst 6391 6393 6385 6461 6472
= 1 6390
= 2091 1478
imp 6475 89
all 6476
imp 6477 89
+ 1483 375
= 17 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 89
imp 1475 6487
imp 6488 89
imp 6489 89
imp 252 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
= 5154 298
= 2740 298
imp 6500 89
all 6501
imp 6502 89
= 234 0
imp 6503 6504
+ 298 1
= 6506 327
imp 6507 89
all 6508
imp 6509 89
+ 1035 112
= 6511 1156
= 336 2560
imp 6513 89
all 6514
imp 6515 89
+ 2565 127
= 17 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6516 6522
imp 6523 89
imp 6524 89
imp 2558 6525
imp 6526 89
imp 6527 89
imp 252 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
* 59 327
= 6537 17
imp 6538 89
imp 403 6539
imp 6540 89
imp 6541 89
imp 6536 6542
imp 6543 89
imp 6544 89
imp 2786 6545
imp 6546 89
imp 6547 89
imp 6512 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6510 6562
imp 6563 89
imp 6505 6564
imp 6565 89
= 2943 327
imp 6567 89
all 6568
imp 6569 89
= 375 0
imp 6570 6571
+ 327 1
= 6573 253
imp 6574 89
all 6575
imp 6576 89
+ 1156 112
= 6578 1119
= 336 2761
imp 6580 89
all 6581
imp 6582 89
+ 2766 127
= 17 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6583 6589
imp 6590 89
imp 6591 89
imp 2759 6592
imp 6593 89
imp 6594 89
imp 252 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
* 59 253
= 6604 17
imp 6605 89
imp 403 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 6611 89
imp 2987 6612
imp 6613 89
imp 6614 89
imp 6579 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6577 6629
imp 6630 89
imp 6572 6631
imp 6632 89
+ 298 234
= 6634 327
= 1097 1159
imp 6636 89
all 6637
imp 6638 89
+ 1164 337
= 17 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
imp 6647 89
imp 1155 6648
imp 6649 89
imp 6650 89
imp 252 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
* 478 375
= 6660 127
imp 6270 6661
imp 6498 6662
imp 6659 6663
imp 6635 6664
imp 6633 6665
+ 1476 1
= 6667 253
imp 6668 89
all 6669
imp 6670 89
= 337 0
imp 6671 6672
+ 253 1
= 6674 1035
imp 6675 89
all 6676
imp 6677 89
+ 1119 112
= 6679 1148
v n19
= 169 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 292
all 6686
all 6687
* 2656 5
s 6689
= 297 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 234
= 17 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
imp 6703 89
imp 6688 6704
imp 6705 89
imp 6706 89
imp 252 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
= 336 2962
imp 6716 89
all 6717
imp 6718 89
+ 2967 127
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 89
imp 2960 6728
imp 6729 89
imp 6730 89
imp 252 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
* 59 1035
= 6740 17
imp 6741 89
imp 403 6742
imp 6743 89
imp 6744 89
imp 6739 6745
imp 6746 89
imp 6747 89
imp 6715 6748
imp 6749 89
imp 6750 89
imp 6680 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6678 6765
imp 6766 89
imp 6673 6767
imp 6768 89
+ 327 375
= 6770 253
= 2541 1122
imp 6772 89
all 6773
imp 6774 89
+ 1127 298
= 17 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6775 6781
imp 6782 89
imp 6783 89
imp 1118 6784
imp 6785 89
imp 6786 89
imp 252 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
= 374 1045
imp 6796 89
all 6797
imp 6798 89
+ 1050 112
= 17 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6799 6805
imp 6806 89
imp 6807 89
imp 1042 6808
imp 6809 89
imp 6810 89
imp 252 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
= 2233 234
imp 6819 6820
imp 1184 6821
imp 6795 6822
imp 6771 6823
imp 6769 6824
all 6825
+ 1157 1
= 6827 1035
imp 6828 89
all 6829
imp 6830 89
= 298 0
imp 6831 6832
+ 1035 1
= 6834 1156
imp 6835 89
all 6836
imp 6837 89
+ 1148 112
= 6839 1111
v n20
= 169 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 292
all 6846
all 6847
* 2886 5
s 6849
= 297 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 234
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
imp 6863 89
imp 6848 6864
imp 6865 89
imp 6866 89
imp 252 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
= 336 6690
imp 6876 89
all 6877
imp 6878 89
+ 6695 127
= 17 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
imp 6887 89
imp 6688 6888
imp 6889 89
imp 6890 89
imp 252 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
* 59 1156
= 6900 17
imp 6901 89
imp 403 6902
imp 6903 89
imp 6904 89
imp 6899 6905
imp 6906 89
imp 6907 89
imp 6875 6908
imp 6909 89
imp 6910 89
imp 6840 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6838 6925
imp 6926 89
imp 6833 6927
imp 6928 89
+ 253 337
= 6930 1035
imp 6320 1186
imp 5229 6932
imp 2585 6933
imp 6931 6934
imp 6929 6935
all 6936
all 6937
+ 1120 1
= 6939 1156
imp 6940 89
all 6941
imp 6942 89
= 327 0
imp 6943 6944
+ 1156 1
= 6946 1119
imp 6947 89
all 6948
imp 6949 89
+ 1111 112
= 6951 2480
v n21
= 169 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 292
all 6958
all 6959
s 6681
* 6961 5
s 6962
= 297 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 234
= 17 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
imp 6976 89
imp 6960 6977
imp 6978 89
imp 6979 89
imp 252 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
= 336 6850
imp 6989 89
all 6990
imp 6991 89
+ 6855 127
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
imp 7000 89
imp 6848 7001
imp 7002 89
imp 7003 89
imp 252 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
* 59 1119
= 7013 17
imp 7014 89
imp 403 7015
imp 7016 89
imp 7017 89
imp 7012 7018
imp 7019 89
imp 7020 89
imp 6988 7021
imp 7022 89
imp 7023 89
imp 6952 7024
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
imp 7035 89
all 7036
imp 7037 89
imp 6950 7038
imp 7039 89
imp 6945 7040
imp 7041 89
imp 403 6538
imp 6536 7043
imp 2786 7044
imp 6512 7045
imp 7042 7046
all 7047
all 7048
all 7049
+ 2271 1
= 7051 1119
imp 7052 89
all 7053
imp 7054 89
imp 7055 1102
+ 1119 1
= 7057 1148
imp 7058 89
all 7059
imp 7060 89
+ 2480 112
= 7062 2655
v n22
= 169 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 292
all 7069
all 7070
s 6841
* 7072 5
s 7073
= 297 7074
imp 7075 89
all 7076
imp 7077 89
* 1 7074
+ 7079 234
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7078 7085
imp 7086 89
imp 7087 89
imp 7071 7088
imp 7089 89
imp 7090 89
imp 252 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 336 6963
imp 7100 89
all 7101
imp 7102 89
+ 6968 127
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 7111 89
imp 6960 7112
imp 7113 89
imp 7114 89
imp 252 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 1190
imp 7124 89
imp 7125 89
imp 7099 7126
imp 7127 89
imp 7128 89
imp 7063 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7061 7143
imp 7144 89
imp 7056 7145
imp 7146 89
imp 6603 1443
imp 2987 7148
imp 6579 7149
imp 7147 7150
all 7151
all 7152
all 7153
all 7154
+ 2343 1
= 7156 375
imp 7157 89
all 7158
imp 7159 89
imp 7160 1102
= 1104 1111
imp 7162 89
all 7163
imp 7164 89
= 1109 2885
v n23
= 169 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 292
all 7172
all 7173
s 6953
* 7175 5
s 7176
= 297 7177
imp 7178 89
all 7179
imp 7180 89
* 1 7177
+ 7182 234
= 17 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7181 7188
imp 7189 89
imp 7190 89
imp 7174 7191
imp 7192 89
imp 7193 89
imp 252 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 1193
imp 7203 89
imp 7204 89
imp 7166 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7165 7219
imp 7220 89
imp 7161 7221
imp 7222 89
= 1033 1148
imp 6715 1444
imp 7224 7225
imp 7223 7226
all 7227
all 7228
all 7229
all 7230
all 7231
spec 1453 298 2085
spec 7232 337 7233
spec 7155 234 7234
spec 7050 127 7235
spec 6938 112 7236
spec 6826 17 7237
spec 6666 5 7238
mp 6566 7239 2085
mp 6499 7240 2085
mp 6498 7241 2085
mp 1796 7242 2085
mp 365 7243 2085
subst 6474 6389 112 7244 6470
subst 6388 6389 6385 6473 7245
imp 6503 6571
imp 6536 6609
imp 7248 89
imp 7249 89
imp 2786 7250
imp 7251 89
imp 7252 89
imp 6512 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 6510 7267
imp 7268 89
imp 7247 7269
imp 7270 89
imp 6570 6672
imp 6603 6745
imp 7273 89
imp 7274 89
imp 2987 7275
imp 7276 89
imp 7277 89
imp 6579 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 6577 7292
imp 7293 89
imp 7272 7294
imp 7295 89
* 478 337
= 7297 127
imp 6270 7298
imp 6498 7299
imp 6659 7300
imp 6635 7301
imp 7296 7302
imp 6671 6832
imp 6739 6905
imp 7305 89
imp 7306 89
imp 6715 7307
imp 7308 89
imp 7309 89
imp 6680 7310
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
imp 7321 89
all 7322
imp 7323 89
imp 6678 7324
imp 7325 89
imp 7304 7326
imp 7327 89
= 1185 234
imp 6819 7329
imp 1184 7330
imp 6795 7331
imp 6771 7332
imp 7328 7333
all 7334
imp 6831 6944
imp 6899 7018
imp 7337 89
imp 7338 89
imp 6875 7339
imp 7340 89
imp 7341 89
imp 6840 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 6838 7356
imp 7357 89
imp 7336 7358
imp 7359 89
imp 6320 6538
imp 5229 7361
imp 2585 7362
imp 6931 7363
imp 7360 7364
all 7365
all 7366
= 253 0
imp 6943 7368
* 59 1148
= 7370 17
imp 7371 89
imp 403 7372
imp 7373 89
imp 7374 89
imp 7012 7375
imp 7376 89
imp 7377 89
imp 6988 7378
imp 7379 89
imp 7380 89
imp 6952 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 6950 7395
imp 7396 89
imp 7369 7397
imp 7398 89
imp 403 6605
imp 6536 7400
imp 2786 7401
imp 6512 7402
imp 7399 7403
all 7404
all 7405
all 7406
spec 7155 375 7234
spec 7407 127 7408
spec 7367 112 7409
spec 7335 17 7410
spec 7303 5 7411
mp 7271 7412 2085
mp 6499 7413 2085
mp 6498 7414 2085
mp 1796 7415 2085
mp 365 7416 2085
subst 6387 112 6385 7246 7417
* 5 6416
= 1 6386
* 6397 375
spec 6465 375 6466
* 1 337
= 6386 7423
refl 6384
law 7425
subst 7424 69 6397 6456 7426
subst 6387 7421 7419 7422 7427
subst 7420 6384 7419 7428 7426
* 375 6397
* 337 6399
= 7431 1
* 5 6429
* 337 112
* 17 7434
= 7435 70
= 6379 7423
spec 66 375 2085
spec 7437 17 7438
refl 7433
law 7440
subst 7436 6429 6416 7439 7441
* 5 375
* 7443 17
* 17 337
* 7445 1
* 17 6379
= 7446 7447
spec 6423 375 6424
spec 7448 17 7449
* 375 5
* 7451 17
* 337 17
* 7453 112
= 7454 6431
spec 7437 5 7438
refl 7452
law 7457
subst 7455 7451 7443 7456 7458
= 1 7454
* 7453 1
* 337 70
= 7461 7462
* 298 5
* 7464 1
* 298 59
= 7465 7466
all 7467
spec 86 375 2085
spec 7468 5 7469
spec 7463 17 7470
subst 7460 7452 7430 7471 7458
subst 7432 7452 7444 7459 7472
subst 7432 7444 7433 7450 7473
subst 7432 7433 7419 7442 7474
= 6382 6379
* 375 69
refl 7477
law 7478
subst 7476 69 6397 6456 7479
subst 6383 7430 7419 7475 7480
subst 6383 7419 6384 7429 7481
subst 6383 6384 6385 7418 7482
subst 6381 69 193 2085 7483
mp 6366 6378 7484
mp 6363 2085 7485
intro 7486
gen 7487
mp 6281 6362 7488
intro 7489
dne 7490
mp 6278 2085 7491
intro 7492
gen 7493
mp 6276 6277 7494
intro 7495
dne 7496
mp 6274 2085 7497
intro 7498
gen 7499
mp 6272 6273 7500
intro 7501
dne 7502
mp 5030 2085 7503
intro 7504
gen 7505
mp 6272 6273 7506
intro 7507
dne 7508
mp 37 2085 7509
intro 7510
gen 7511
mp 1769 5047 7512
intro 7513
dne 7514
mp 104 2085 7515
intro 7516
spec 5845 1 5846
mp 1765 7518 2085
mp 1869 7519 2085
subst 3152 1 0 7520 3423
subst 3148 0 1 7521 5849
mp 104 2085 7522
intro 7523
mp 5029 7517 7524
intro 7525
dne 7526
intro 7527
intro 7528
gen 7529
gen 7530
gen 7531
gen 7532
mp 1875 6246 7533
intro 7534
mp 1732 2085 2085
intro 7536
intro 7537
mp 1755 2085 7538
intro 7539
dne 7540
mp 1731 7541 2085
intro 7542
intro 7543
gen 7544
gen 7545
gen 7546
mp 1761 7535 7547
intro 7548
imp 1368 469
all 7550
imp 1726 7551
all 7552
imp 1341 469
all 7554
ind 1726
spec 1343 1 2085
mp 1341 7557 2085
subst 3152 1 51 7558 3423
spec 460 0 2085
subst 469 51 1 7559 7560
intro 7561
gen 7562
mp 7555 7556 7563
= 169 338
imp 7565 89
all 7566
imp 7567 89
imp 7568 292
all 7569
all 7570
* 1643 5
s 7572
= 374 7573
imp 7574 89
all 7575
imp 7576 89
* 1 7573
+ 7578 112
= 17 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7577 7584
imp 7585 89
imp 7586 89
imp 7571 7587
imp 7588 89
imp 7589 89
imp 252 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
= 5 527
imp 7599 89
imp 403 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7598 7605
spec 1412 5 2085
spec 7606 1 7607
mp 1368 7608 2085
subst 5492 5 1403 2085 5753
= 456 373
imp 7611 89
all 7612
imp 7613 89
= 456 335
imp 7615 89
all 7616
imp 7617 89
= 456 786
imp 7619 89
all 7620
imp 7621 89
imp 469 7622
imp 7618 7623
spec 476 168 2085
spec 7624 1 7625
spec 460 17 2085
mp 7614 7626 7627
imp 403 469
spec 7629 1 2085
mp 1402 7630 2085
mp 469 7628 7631
subst 469 1403 5 7610 7632
intro 7633
mp 1404 2085 2085
intro 7635
intro 7636
mp 1406 2085 7637
intro 7638
dne 7639
mp 1404 7634 7640
intro 7641
mp 1402 2085 2085
intro 7643
intro 7644
mp 1406 2085 7645
intro 7646
dne 7647
mp 1402 7642 7648
intro 7649
mp 1407 7650 2085
mp 465 2085 7651
intro 7652
gen 7653
mp 1409 7609 7654
intro 7655
dne 7656
intro 7657
gen 7658
intro 7659
gen 7660
mp 7553 7564 7661
mp 1727 7549 7662
intro 7663
imp 3677 4625
imp 2715 4638
imp 7666 89
imp 7667 89
imp 2306 7668
imp 7669 89
imp 7670 89
imp 3683 7671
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
imp 7682 89
all 7683
imp 7684 89
imp 3682 7685
imp 7686 89
imp 7665 7687
imp 7688 89
+ 112 17
= 7690 0
imp 3736 7691
+ 337 375
* 59 7693
= 7694 17
imp 7695 89
imp 403 7696
imp 7697 89
imp 7698 89
imp 3767 7699
imp 7700 89
imp 7701 89
imp 2378 7702
imp 7703 89
imp 7704 89
imp 3743 7705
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
imp 7716 89
all 7717
imp 7718 89
imp 3741 7719
imp 7720 89
imp 7692 7721
imp 7722 89
imp 5316 4302
+ 298 337
* 59 7725
= 7726 17
imp 7727 89
imp 403 7728
imp 7729 89
imp 7730 89
imp 5288 7731
imp 7732 89
imp 7733 89
imp 2516 7734
imp 7735 89
imp 7736 89
imp 5322 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 5321 7751
imp 7752 89
imp 7724 7753
imp 7754 89
* 296 1
* 377 7756
* 7757 233
* 338 17
= 7758 7759
* 299 112
s 7761
+ 7762 1
= 7763 2207
imp 7764 89
all 7765
imp 7766 89
+ 2212 7761
= 17 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7767 7773
imp 7774 89
imp 7775 89
imp 2204 7776
imp 7777 89
imp 7778 89
imp 252 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
* 1043 127
s 7788
+ 7789 1
= 7790 1923
imp 7791 89
all 7792
imp 7793 89
+ 1928 7788
= 17 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7794 7800
imp 7801 89
imp 7802 89
imp 1920 7803
imp 7804 89
imp 7805 89
imp 252 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
* 1511 234
s 7815
+ 7816 1
= 7817 1589
imp 7818 89
all 7819
imp 7820 89
+ 1594 7815
= 17 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7821 7827
imp 7828 89
imp 7829 89
imp 1586 7830
imp 7831 89
imp 7832 89
imp 252 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
+ 376 296
= 7842 338
+ 338 376
= 7844 299
* 1476 375
s 7846
+ 7847 1
= 7848 1660
imp 7849 89
all 7850
imp 7851 89
+ 1665 7846
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
imp 7860 89
imp 1657 7861
imp 7862 89
imp 7863 89
imp 252 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
= 374 1923
imp 7873 89
all 7874
imp 7875 89
+ 1928 112
= 17 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7876 7882
imp 7883 89
imp 7884 89
imp 1920 7885
imp 7886 89
imp 7887 89
imp 252 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
* 7759 1
* 7897 1686
= 7898 7761
= 2643 299
imp 7900 89
all 7901
imp 7902 89
= 1686 0
imp 7903 7904
= 2541 1043
imp 7906 89
all 7907
imp 7908 89
+ 1476 112
= 7910 1157
= 336 2491
imp 7912 89
all 7913
imp 7914 89
+ 2496 127
= 17 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
imp 7923 89
imp 2488 7924
imp 7925 89
imp 7926 89
imp 252 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
+ 327 298
* 59 7936
= 7937 17
imp 7938 89
imp 403 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
imp 7944 89
imp 2691 7945
imp 7946 89
imp 7947 89
imp 7911 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7909 7962
imp 7963 89
imp 7905 7964
imp 7965 89
imp 7899 7966
imp 7896 7967
imp 7841 7968
imp 7872 7969
imp 7845 7970
+ 299 338
= 7972 1043
* 1157 337
s 7974
+ 7975 1
= 7976 2281
imp 7977 89
all 7978
imp 7979 89
+ 2286 7974
= 17 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7988 89
imp 2278 7989
imp 7990 89
imp 7991 89
imp 252 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
= 374 1589
imp 8001 89
all 8002
imp 8003 89
+ 1594 112
= 17 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
imp 8012 89
imp 1586 8013
imp 8014 89
imp 8015 89
imp 252 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
= 4633 7788
= 2874 1043
imp 8026 89
all 8027
imp 8028 89
= 4632 0
imp 8029 8030
= 2740 1511
imp 8032 89
all 8033
imp 8034 89
+ 1157 112
= 8036 1120
= 336 2666
imp 8038 89
all 8039
imp 8040 89
+ 2671 127
= 17 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
imp 8049 89
imp 2663 8050
imp 8051 89
imp 8052 89
imp 252 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
+ 253 327
* 59 8062
= 8063 17
imp 8064 89
imp 403 8065
imp 8066 89
imp 8067 89
imp 8061 8068
imp 8069 89
imp 8070 89
imp 2921 8071
imp 8072 89
imp 8073 89
imp 8037 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8035 8088
imp 8089 89
imp 8031 8090
imp 8091 89
imp 8025 8092
imp 8024 8093
imp 2715 8094
imp 8000 8095
imp 7973 8096
all 8097
+ 1043 299
= 8099 1511
= 374 1660
imp 8101 89
all 8102
imp 8103 89
+ 1665 112
= 17 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8104 8110
imp 8111 89
imp 8112 89
imp 1657 8113
imp 8114 89
imp 8115 89
imp 252 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
+ 1658 1
= 8125 1511
imp 8126 89
all 8127
imp 8128 89
= 7693 0
imp 8129 8130
= 2943 1476
imp 8132 89
all 8133
imp 8134 89
+ 1120 112
= 8136 2271
= 169 6961
imp 8138 89
all 8139
imp 8140 89
imp 8141 292
all 8142
all 8143
s 2656
* 8145 5
s 8146
= 297 8147
imp 8148 89
all 8149
imp 8150 89
* 1 8147
+ 8152 234
= 17 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8151 8158
imp 8159 89
imp 8160 89
imp 8144 8161
imp 8162 89
imp 8163 89
imp 252 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
= 336 2896
imp 8173 89
all 8174
imp 8175 89
+ 2901 127
= 17 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
imp 8184 89
imp 2893 8185
imp 8186 89
imp 8187 89
imp 252 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
+ 1035 253
* 59 8197
= 8198 17
imp 8199 89
imp 403 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
imp 8205 89
imp 8172 8206
imp 8207 89
imp 8208 89
imp 8137 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8135 8223
imp 8224 89
imp 8131 8225
imp 8226 89
imp 7695 8227
imp 8124 8228
imp 3767 8229
imp 2378 8230
imp 8100 8231
all 8232
all 8233
+ 2279 1
= 8235 1476
imp 8236 89
all 8237
imp 8238 89
= 7725 0
imp 8239 8240
= 6667 1157
imp 8242 89
all 8243
imp 8244 89
+ 2271 112
= 8246 2343
= 169 7072
imp 8248 89
all 8249
imp 8250 89
imp 8251 292
all 8252
all 8253
s 2886
* 8255 5
s 8256
= 297 8257
imp 8258 89
all 8259
imp 8260 89
* 1 8257
+ 8262 234
= 17 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
imp 8270 89
imp 8254 8271
imp 8272 89
imp 8273 89
imp 252 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
= 336 8147
imp 8283 89
all 8284
imp 8285 89
+ 8152 127
= 17 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8286 8292
imp 8293 89
imp 8294 89
imp 8144 8295
imp 8296 89
imp 8297 89
imp 252 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
+ 1156 1035
* 59 8307
= 8308 17
imp 8309 89
imp 403 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
imp 8315 89
imp 8282 8316
imp 8317 89
imp 8318 89
imp 8247 8319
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
imp 8245 8333
imp 8334 89
imp 8241 8335
imp 8336 89
imp 7727 8337
imp 403 8338
imp 5288 8339
imp 2516 8340
imp 5322 8341
all 8342
all 8343
all 8344
+ 2351 1
= 8346 1157
imp 8347 89
all 8348
imp 8349 89
imp 8350 1102
= 6827 1120
imp 8352 89
all 8353
imp 8354 89
+ 2343 112
= 8356 2481
= 169 7175
imp 8358 89
all 8359
imp 8360 89
imp 8361 292
all 8362
all 8363
s 6961
* 8365 5
s 8366
= 297 8367
imp 8368 89
all 8369
imp 8370 89
* 1 8367
+ 8372 234
= 17 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8371 8378
imp 8379 89
imp 8380 89
imp 8364 8381
imp 8382 89
imp 8383 89
imp 252 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
= 336 8257
imp 8393 89
all 8394
imp 8395 89
+ 8262 127
= 17 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
imp 8404 89
imp 8254 8405
imp 8406 89
imp 8407 89
imp 252 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 1190
imp 8417 89
imp 8418 89
imp 8392 8419
imp 8420 89
imp 8421 89
imp 8357 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8355 8436
imp 8437 89
imp 8351 8438
imp 8439 89
imp 1096 8440
imp 403 8441
imp 7935 8442
imp 2691 8443
imp 7911 8444
all 8445
all 8446
all 8447
all 8448
= 1033 1120
+ 2489 1
= 8451 375
imp 8452 89
all 8453
imp 8454 89
imp 8455 1102
= 1104 2271
imp 8457 89
all 8458
imp 8459 89
= 1109 2656
s 7064
= 169 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 292
all 8467
all 8468
s 7072
* 8470 5
s 8471
= 297 8472
imp 8473 89
all 8474
imp 8475 89
* 1 8472
+ 8477 234
= 17 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8476 8483
imp 8484 89
imp 8485 89
imp 8469 8486
imp 8487 89
imp 8488 89
imp 252 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 1193
imp 8498 89
imp 8499 89
imp 8461 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8460 8514
imp 8515 89
imp 8456 8516
imp 8517 89
imp 1096 8518
imp 403 8519
imp 1094 8520
imp 2921 8521
imp 8450 8522
all 8523
all 8524
all 8525
all 8526
all 8527
spec 1225 338 2085
spec 8528 376 8529
spec 8449 233 8530
spec 8345 296 8531
spec 8234 7759 8532
spec 8098 377 8533
spec 7971 7756 8534
= 7844 1
+ 376 234
s 8537
+ 338 375
s 8539
= 8540 193
refl 8538
law 8542
subst 8541 8537 337 2085 8543
+ 234 375
+ 51 8545
+ 51 8546
= 1 8540
= 8540 1
+ 8546 51
+ 375 337
+ 51 8551
+ 8552 51
= 8553 1
+ 8545 51
+ 51 8555
+ 8551 51
+ 51 8557
= 8558 456
= 8557 1
+ 51 375
+ 234 8561
+ 375 456
+ 51 1104
= 8563 8564
+ 337 8
+ 5 5199
= 8566 8567
all 8568
spec 34 234 2085
spec 8569 51 8570
spec 8565 375 8571
+ 375 51
+ 234 8573
+ 337 51
+ 375 8575
= 8576 1104
+ 1 337
= 5199 8578
spec 15 375 2085
spec 8579 51 8580
refl 8574
law 8582
subst 8577 8573 8561 8581 8583
+ 8551 1
+ 375 5199
= 8585 8586
+ 337 5
+ 8588 1
= 8589 8566
all 8590
spec 23 234 2085
spec 8591 375 8592
spec 8587 51 8593
subst 8560 8574 8562 8584 8594
subst 8560 8562 8546 8572 8595
refl 8556
law 8597
subst 8559 8555 8546 8596 8598
+ 8552 1
+ 51 8585
= 8600 8601
+ 51 5
+ 8603 1
+ 51 8
= 8604 8605
all 8606
spec 23 51 2085
spec 8607 8545 8608
spec 8602 51 8609
subst 8554 8556 8547 8599 8610
s 8546
= 1 8553
+ 8546 0
s 8614
+ 8552 0
s 8616
= 8617 193
add0 8546
law 8619
refl 8615
law 8621
subst 8618 8614 8546 8620 8622
addS 8546 0
law 8624
subst 8554 8615 8612 8623 8625
refl 8550
law 8627
subst 8613 8550 8612 8626 8628
= 8539 1
+ 8561 234
+ 51 337
+ 8632 375
= 8633 1
+ 51 4632
+ 51 7693
= 8636 456
spec 8579 234 8580
refl 8635
law 8639
subst 8637 4632 8545 8638 8640
+ 8632 1
+ 51 5199
= 8642 8643
spec 8607 375 8608
spec 8644 234 8645
subst 8634 8635 8546 8641 8646
+ 1 375
= 8539 8648
= 338 1
= 1 8575
= 8575 1
+ 375 0
s 8653
+ 337 0
s 8655
= 8656 193
add0 375
law 8658
refl 8654
law 8660
subst 8657 8653 375 8659 8661
addS 375 0
law 8663
subst 8652 8654 376 8662 8664
refl 8573
law 8666
subst 8651 8573 376 8665 8667
subst 8650 8573 8561 8581 8668
refl 8537
law 8670
subst 8649 376 8561 8669 8671
subst 8630 8631 8546 8647 8672
subst 8541 8537 8546 8673 8543
subst 8549 8612 8550 8629 8674
subst 8549 8550 8547 8611 8675
subst 8548 8538 8547 8676 8543
+ 51 234
+ 8561 8678
+ 8632 8561
= 8680 1
+ 375 8678
+ 51 8682
+ 337 8561
+ 51 8684
= 8685 456
= 8684 1
+ 337 456
= 8688 8643
+ 298 8
+ 5 6506
= 8690 8691
all 8692
spec 34 375 2085
spec 8693 51 8694
spec 8689 234 8695
subst 8687 8635 8546 8641 8696
refl 8683
law 8698
subst 8686 8682 8546 8697 8699
spec 8644 8678 8645
subst 8681 8683 8547 8700 8701
+ 8561 296
+ 8632 376
= 8704 8642
= 376 1
+ 234 51
= 1104 8648
spec 15 234 2085
spec 8708 51 8709
= 1 8573
= 8573 1
+ 234 0
s 8713
= 8654 193
add0 234
law 8716
refl 8714
law 8718
subst 8715 8713 234 8717 8719
addS 234 0
law 8721
subst 8712 8714 296 8720 8722
refl 8707
law 8724
subst 8711 8707 296 8723 8725
subst 8706 8707 8678 8710 8726
refl 8703
law 8728
subst 8705 296 8678 8727 8729
+ 1 376
= 7844 8731
refl 7842
law 8733
subst 8732 376 8561 8669 8734
subst 8536 8703 8679 8730 8735
subst 8536 8679 8547 8702 8736
subst 8536 8547 8538 8677 8737
subst 8536 8538 338 8544 8738
mp 7843 8535 8739
= 374 1478
imp 8741 89
all 8742
imp 8743 89
+ 1483 112
= 17 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8744 8750
imp 8751 89
imp 8752 89
imp 1475 8753
imp 8754 89
imp 8755 89
imp 252 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
* 1476 112
s 8765
+ 8766 1
= 8767 1660
imp 8768 89
all 8769
imp 8770 89
+ 1665 8765
= 17 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
imp 8779 89
imp 1657 8780
imp 8781 89
imp 8782 89
imp 252 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8764 8791
spec 1027 337 2085
spec 8792 17 8793
mp 1796 8794 2085
mp 7841 8740 8795
* 1511 112
s 8797
+ 8798 1
= 8799 1589
imp 8800 89
all 8801
imp 8802 89
+ 1594 8797
= 17 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8803 8809
imp 8810 89
imp 8811 89
imp 1586 8812
imp 8813 89
imp 8814 89
imp 252 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 6320 8823
spec 1027 375 2085
spec 8824 5 8825
mp 1820 8826 2085
mp 7814 8796 8827
* 1043 112
s 8829
+ 8830 1
= 8831 1923
imp 8832 89
all 8833
imp 8834 89
+ 1928 8829
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
imp 8843 89
imp 1920 8844
imp 8845 89
imp 8846 89
imp 252 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 6819 8855
spec 1027 234 2085
spec 8856 1 8857
mp 6270 8858 2085
mp 7787 8828 8859
* 7759 377
* 8861 1686
= 8862 1
* 5 7756
* 8864 127
* 376 8865
* 377 1
* 8867 112
* 296 8868
+ 8866 8869
* 17 377
* 8871 234
* 338 8872
* 7759 5
* 8874 127
* 376 8875
+ 8873 8876
= 8877 1
* 376 17
* 296 17
+ 8879 8880
* 338 112
* 376 112
+ 8882 8883
* 193 112
= 8884 8885
= 1 298
= 1 8539
subst 8888 8537 337 2085 8671
refl 337
law 8890
subst 8887 337 8537 8889 8891
= 8884 1
+ 6392 6416
+ 17 8894
+ 17 8895
* 8538 17
* 8540 112
= 1 8898
= 8898 1
* 8547 17
+ 51 8552
* 8902 112
= 8903 1
* 51 17
* 8546 17
+ 8905 8906
* 51 112
* 8552 112
+ 8908 8909
= 8910 1
+ 17 8906
+ 112 8909
= 8913 113
= 8909 1
* 8545 17
+ 8905 8916
* 8551 112
+ 8908 8918
= 8919 1
+ 17 8916
+ 112 8918
= 8922 113
= 8918 1
+ 6402 6429
+ 6404 7434
= 8926 1
+ 6392 6429
* 112 375
+ 8929 7434
+ 8929 1
= 8930 8931
refl 8928
law 8933
subst 8932 6429 6416 7439 8934
+ 1 7434
= 8926 8936
refl 8925
law 8938
subst 8937 6402 6392 6410 8939
subst 8927 8928 8894 8935 8940
* 8551 1
+ 6380 6379
= 8942 8943
* 8588 1
+ 6379 59
= 8945 8946
all 8947
spec 80 234 2085
spec 8948 375 8949
spec 8944 17 8950
subst 8924 8925 8894 8941 8951
refl 8921
law 8953
subst 8923 8916 8894 8952 8954
+ 1 8918
= 8919 8956
spec 56 17 2085
refl 8917
law 8959
subst 8957 8905 17 8958 8960
subst 8920 8921 8895 8955 8961
* 8552 1
+ 55 8942
= 8963 8964
* 8603 1
+ 55 59
= 8966 8967
all 8968
spec 80 51 2085
spec 8969 8545 8970
spec 8965 17 8971
subst 8915 8917 8895 8962 8972
refl 8912
law 8974
subst 8914 8906 8895 8973 8975
+ 1 8909
= 8910 8977
refl 8907
law 8979
subst 8978 8905 17 8958 8980
subst 8911 8912 8896 8976 8981
* 8902 1
+ 55 8963
= 8983 8984
spec 8969 8546 8970
spec 8985 17 8986
subst 8904 8907 8896 8982 8987
= 8898 6431
refl 8897
law 8990
subst 8989 8538 8547 8676 8991
subst 8900 8901 8896 8988 8992
subst 8899 8897 8896 8993 8991
+ 17 6416
+ 17 6392
+ 8995 8996
* 112 337
+ 112 8998
+ 112 8929
+ 8999 9000
= 9001 1
+ 6416 8996
+ 17 9003
+ 8998 9000
+ 112 9005
= 9006 113
= 9005 1
+ 6416 6392
+ 17 9009
+ 8998 8929
+ 112 9011
= 9012 113
+ 8998 1
+ 1 8998
= 9014 9015
spec 15 6416 2085
spec 9016 6392 9017
refl 9010
law 9019
subst 9013 9009 8894 9018 9020
+ 8998 113
+ 112 9014
= 9022 9023
* 127 298
+ 9025 8
+ 9025 1
+ 5 9027
= 9026 9028
all 9029
spec 34 6416 2085
spec 9030 17 9031
spec 9024 6392 9032
subst 9008 9010 8895 9021 9033
refl 9004
law 9035
subst 9007 9003 8895 9034 9036
+ 8999 1
= 9038 9023
+ 2186 1
+ 127 8
= 9040 9041
all 9042
spec 23 17 2085
spec 9043 6416 9044
spec 9039 8996 9045
subst 9002 9004 8896 9037 9046
+ 8995 8880
+ 8999 8883
= 9049 9038
= 8883 1
* 8678 17
* 8561 112
= 9053 1
+ 8905 6402
+ 8908 6404
= 9056 1
+ 17 6402
+ 112 6404
= 9059 113
refl 9058
law 9061
subst 9060 6402 6392 6410 9062
+ 1 6404
= 9056 9064
refl 9055
law 9066
subst 9065 8905 17 8958 9067
subst 9057 9058 8996 9063 9068
* 8561 1
+ 55 6380
= 9070 9071
spec 8969 234 8970
spec 9072 17 9073
subst 9054 9055 8996 9069 9074
= 8883 6431
refl 8880
law 9077
subst 9076 296 8678 8727 9078
subst 9051 9052 8996 9075 9079
refl 9048
law 9081
subst 9050 8880 8996 9080 9082
+ 1 8883
= 8884 9084
= 8882 1
* 8561 17
* 8632 112
= 9088 1
+ 8905 6429
+ 8908 7434
= 9091 1
+ 17 6429
+ 112 7434
= 9094 113
refl 9093
law 9096
subst 9095 6429 6416 7439 9097
= 9091 8936
refl 9090
law 9100
subst 9099 8905 17 8958 9101
subst 9092 9093 8995 9098 9102
* 8632 1
+ 55 6379
= 9104 9105
spec 8969 375 8970
spec 9106 17 9107
subst 9089 9090 8995 9103 9108
= 8882 6431
refl 8879
law 9111
subst 9110 376 8561 8669 9112
subst 9086 9087 8995 9109 9113
refl 8881
law 9115
subst 9085 8879 8995 9114 9116
subst 8893 9048 8997 9083 9117
subst 8893 8997 8896 9047 9118
subst 8893 8896 8897 8994 9119
subst 8886 8537 337 8892 9120
* 338 1
+ 9122 8876
= 9123 8884
= 1 8872
+ 375 296
= 9126 337
imp 5197 1102
imp 2585 6143
imp 9129 89
imp 9130 89
imp 5205 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 5203 9145
imp 9146 89
imp 9128 9147
imp 9148 89
+ 337 376
= 9150 298
* 70 234
= 9152 112
imp 7896 9153
imp 1796 9154
imp 6498 9155
imp 9151 9156
imp 6566 9157
+ 298 338
= 9159 327
= 2045 127
imp 8024 9161
imp 2810 9162
imp 6659 9163
imp 9160 9164
imp 6633 9165
all 9166
+ 327 299
= 9168 253
imp 8124 2234
imp 1184 9170
imp 1147 9171
imp 9169 9172
imp 6769 9173
all 9174
all 9175
imp 403 1186
imp 5229 9177
imp 2585 9178
imp 5205 9179
imp 6929 9180
all 9181
all 9182
all 9183
imp 6943 1102
imp 7012 1190
imp 9186 89
imp 9187 89
imp 6988 9188
imp 9189 89
imp 9190 89
imp 6952 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 6950 9205
imp 9206 89
imp 9185 9207
imp 9208 89
imp 6536 1443
imp 2786 9210
imp 6512 9211
imp 9209 9212
all 9213
all 9214
all 9215
all 9216
= 7051 375
imp 9218 89
all 9219
imp 9220 89
imp 9221 1102
= 1104 1148
imp 9223 89
all 9224
imp 9225 89
= 1109 2655
imp 7099 1193
imp 9228 89
imp 9229 89
imp 9227 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9226 9244
imp 9245 89
imp 9222 9246
imp 9247 89
= 1033 1119
imp 2987 1444
imp 9249 9250
imp 9248 9251
all 9252
all 9253
all 9254
all 9255
all 9256
spec 1453 337 2085
spec 9257 375 9258
spec 9217 127 9259
spec 9184 296 9260
spec 9176 17 9261
spec 9167 5 9262
spec 9158 7756 9263
mp 9149 9264 2085
= 9150 1
subst 8888 8537 8546 8673 8671
= 9150 5199
refl 9126
law 9269
subst 9268 296 8678 8727 9270
subst 9266 8682 8546 8697 9271
subst 9266 8546 8537 9267 9272
subst 9266 8537 337 2085 9273
mp 9127 9265 9274
mp 1796 9275 2085
mp 1820 9276 2085
mp 7787 9277 8859
refl 8865
law 9279
subst 9125 8865 17 9278 9280
* 376 1
+ 8882 9282
= 9283 8884
= 1 8875
= 8537 337
imp 5257 2194
imp 5288 2238
imp 9288 89
imp 9289 89
imp 2585 9290
imp 9291 89
imp 9292 89
imp 5264 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 5262 9307
imp 9308 89
imp 9287 9309
imp 9310 89
= 2740 299
imp 9312 89
all 9313
imp 9314 89
imp 9315 1102
= 2541 327
imp 9317 89
all 9318
imp 9319 89
= 7910 1156
imp 7935 1190
imp 9322 89
imp 9323 89
imp 2786 9324
imp 9325 89
imp 9326 89
imp 9321 9327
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
imp 9320 9341
imp 9342 89
imp 9316 9343
imp 9344 89
= 8539 298
* 7897 127
= 9347 112
imp 6819 9348
imp 7841 9349
imp 6498 9350
imp 9346 9351
imp 9345 9352
= 2943 1043
imp 9354 89
all 9355
imp 9356 89
imp 9357 6504
= 2740 253
imp 9359 89
all 9360
imp 9361 89
= 8036 1119
imp 8061 6542
imp 9364 89
imp 9365 89
imp 2987 9366
imp 9367 89
imp 9368 89
imp 9363 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9362 9383
imp 9384 89
imp 9358 9385
imp 9386 89
+ 299 337
= 9388 327
= 1539 127
imp 6320 9390
imp 2715 9391
imp 6659 9392
imp 9389 9393
imp 9387 9394
all 9395
= 6667 1511
imp 9397 89
all 9398
imp 9399 89
imp 9400 6571
= 2943 1035
imp 9402 89
all 9403
imp 9404 89
= 8136 1148
imp 8196 6609
imp 9407 89
imp 9408 89
imp 6715 9409
imp 9410 89
imp 9411 89
imp 9406 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9405 9426
imp 9427 89
imp 9401 9428
imp 9429 89
+ 1043 298
= 9431 253
imp 8764 2046
imp 3767 9433
imp 1147 9434
imp 9432 9435
imp 9430 9436
all 9437
all 9438
= 6827 1476
imp 9440 89
all 9441
imp 9442 89
imp 9443 6672
= 6667 1156
imp 9445 89
all 9446
imp 9447 89
= 8246 1111
imp 8306 6745
imp 9450 89
imp 9451 89
imp 6875 9452
imp 9453 89
imp 9454 89
imp 9449 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9448 9469
imp 9470 89
imp 9444 9471
imp 9472 89
imp 403 2234
imp 5288 9474
imp 2585 9475
imp 5264 9476
imp 9473 9477
all 9478
all 9479
all 9480
= 6939 1157
imp 9482 89
all 9483
imp 9484 89
imp 9485 1102
= 6827 1119
imp 9487 89
all 9488
imp 9489 89
= 8356 2480
imp 6988 8419
imp 9492 89
imp 9493 89
imp 9491 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9490 9508
imp 9509 89
imp 9486 9510
imp 9511 89
imp 7935 1443
imp 2786 9513
imp 9321 9514
imp 9512 9515
all 9516
all 9517
all 9518
all 9519
spec 9257 376 9258
spec 9520 112 9521
spec 9481 234 9522
spec 9439 17 9523
spec 9396 377 9524
spec 9353 1 9525
mp 9311 9526 2085
mp 9286 9527 2085
mp 1796 9528 2085
mp 7814 9529 8827
mp 6270 9530 2085
refl 8868
law 9532
subst 9285 8868 17 9531 9533
subst 9284 17 8868 9534 9116
subst 9124 17 8865 9281 9535
subst 8878 8881 7759 9121 9536
* 5 112
* 1 9538
* 112 234
* 5 9540
* 1 9541
* 234 375
* 112 9543
* 5 9544
* 1 9545
* 5 8929
* 1 9547
* 5 127
* 1 9549
* 127 234
* 5 9551
* 1 9552
* 127 9543
* 5 9554
* 1 9555
* 127 375
* 5 9557
* 1 9558
+ 9556 9559
+ 9553 9560
+ 9550 9561
+ 9548 9562
+ 9546 9563
+ 9542 9564
+ 9539 9565
= 1 8877
+ 9546 9548
+ 9542 9568
+ 9539 9569
+ 9562 9570
* 17 9543
* 5 9572
* 375 337
* 234 9574
* 17 9575
* 5 9576
* 234 337
* 17 9578
* 5 9579
+ 9577 9580
+ 9573 9581
+ 6393 9582
* 17 127
* 5 9584
* 17 9557
* 5 9586
* 127 9574
* 17 9588
* 5 9589
* 127 337
* 17 9591
* 5 9592
+ 9590 9593
+ 9587 9594
+ 9585 9595
+ 9583 9596
= 9597 1
+ 9548 9561
+ 9546 9599
+ 9542 9600
+ 9539 9601
+ 9550 9602
+ 9593 9582
+ 9590 9604
+ 9587 9605
+ 9585 9606
+ 6393 9607
= 9608 1
+ 9550 9601
+ 9539 9610
+ 6393 9606
+ 9585 9612
+ 9585 1
= 9613 9614
= 9612 1
+ 9550 9600
+ 9542 9617
+ 6393 9605
+ 9587 9619
+ 9587 1
= 9620 9621
= 9619 1
+ 9550 9599
+ 9546 9624
+ 6393 9604
+ 9590 9626
+ 9590 1
= 9627 9628
+ 9593 1
+ 6393 9630
+ 6393 1
+ 9593 9632
= 9631 9633
* 17 8929
+ 9635 8
+ 9635 1
+ 5 9637
= 9636 9638
all 9639
spec 34 9550 2085
spec 9640 9548 9641
spec 9634 9561 9642
refl 9625
law 9644
subst 9629 9624 9563 9643 9645
+ 6393 9628
+ 9590 9632
= 9647 9648
spec 9640 9546 9641
spec 9649 9599 9650
subst 9623 9625 9564 9646 9651
refl 9618
law 9653
subst 9622 9617 9564 9652 9654
+ 6393 9621
+ 9587 9632
= 9656 9657
spec 9640 9542 9641
spec 9658 9600 9659
subst 9616 9618 9565 9655 9660
refl 9611
law 9662
subst 9615 9610 9565 9661 9663
+ 6393 9614
+ 9585 9632
= 9665 9666
spec 9640 9539 9641
spec 9667 9601 9668
subst 9609 9611 9566 9664 9669
+ 9561 9570
+ 9550 9671
+ 9582 9596
+ 6393 9673
= 9674 9632
= 9673 1
+ 9548 9560
+ 9546 9677
+ 9542 9678
+ 9539 9679
+ 9553 9680
+ 9593 9581
+ 9590 9682
+ 9587 9683
+ 9585 9684
+ 9573 9685
= 9686 1
+ 9553 9679
+ 9539 9688
+ 9573 9684
+ 9585 9690
= 9691 9614
= 9690 1
+ 9553 9678
+ 9542 9694
+ 9573 9683
+ 9587 9696
= 9697 9621
= 9696 1
+ 9553 9677
+ 9546 9700
+ 9573 9682
+ 9590 9702
= 9703 9628
+ 9573 9630
+ 9573 1
+ 9593 9706
= 9705 9707
* 112 9574
* 17 9709
+ 9710 8
+ 9710 1
+ 5 9712
= 9711 9713
all 9714
spec 34 9553 2085
spec 9715 9548 9716
spec 9708 9560 9717
refl 9701
law 9719
subst 9704 9700 9599 9718 9720
+ 9573 9628
+ 9590 9706
= 9722 9723
spec 9715 9546 9716
spec 9724 9677 9725
subst 9699 9701 9600 9721 9726
refl 9695
law 9728
subst 9698 9694 9600 9727 9729
+ 9573 9621
+ 9587 9706
= 9731 9732
spec 9715 9542 9716
spec 9733 9678 9734
subst 9693 9695 9601 9730 9735
refl 9689
law 9737
subst 9692 9688 9601 9736 9738
+ 9573 9614
+ 9585 9706
= 9740 9741
spec 9715 9539 9716
spec 9742 9679 9743
subst 9687 9689 9602 9739 9744
+ 9560 9570
+ 9553 9746
+ 9581 9596
+ 9573 9748
= 9749 9706
= 9748 1
+ 9548 9559
+ 9546 9752
+ 9542 9753
+ 9539 9754
+ 9556 9755
+ 9593 9580
+ 9590 9757
+ 9587 9758
+ 9585 9759
+ 9577 9760
= 9761 1
+ 9556 9754
+ 9539 9763
+ 9577 9759
+ 9585 9765
= 9766 9614
= 9765 1
+ 9556 9753
+ 9542 9769
+ 9577 9758
+ 9587 9771
= 9772 9621
= 9771 1
+ 9556 9752
+ 9546 9775
+ 9577 9757
+ 9590 9777
= 9778 9628
+ 9577 9630
+ 9577 1
+ 9593 9781
= 9780 9782
* 337 298
* 375 9784
* 112 9785
* 17 9786
+ 9787 8
+ 9787 1
+ 5 9789
= 9788 9790
all 9791
spec 34 9556 2085
spec 9792 9548 9793
spec 9783 9559 9794
refl 9776
law 9796
subst 9779 9775 9677 9795 9797
+ 9577 9628
+ 9590 9781
= 9799 9800
spec 9792 9546 9793
spec 9801 9752 9802
subst 9774 9776 9678 9798 9803
refl 9770
law 9805
subst 9773 9769 9678 9804 9806
+ 9577 9621
+ 9587 9781
= 9808 9809
spec 9792 9542 9793
spec 9810 9753 9811
subst 9768 9770 9679 9807 9812
refl 9764
law 9814
subst 9767 9763 9679 9813 9815
+ 9577 9614
+ 9585 9781
= 9817 9818
spec 9792 9539 9793
spec 9819 9754 9820
subst 9762 9764 9680 9816 9821
+ 9559 9570
+ 9556 9823
+ 9580 9596
+ 9577 9825
= 9826 9781
= 9825 1
+ 9559 9569
+ 9539 9829
+ 9580 9595
+ 9585 9831
= 9832 9614
= 9831 1
+ 9559 9568
+ 9542 9835
+ 9580 9594
+ 9587 9837
= 9838 9621
= 9837 1
+ 9559 9548
+ 9546 9841
+ 9580 9593
+ 9590 9843
= 9844 9628
+ 9580 1
+ 1 9580
= 9846 9847
spec 15 9559 2085
spec 9848 9548 9849
refl 9842
law 9851
subst 9845 9841 9752 9850 9852
+ 9580 9628
+ 9590 9846
= 9854 9855
* 375 298
* 112 9857
* 17 9858
+ 9859 8
+ 9859 1
+ 5 9861
= 9860 9862
all 9863
spec 34 9559 2085
spec 9864 9546 9865
spec 9856 9548 9866
subst 9840 9842 9753 9853 9867
refl 9836
law 9869
subst 9839 9835 9753 9868 9870
+ 9580 9621
+ 9587 9846
= 9872 9873
spec 9864 9542 9865
spec 9874 9568 9875
subst 9834 9836 9754 9871 9876
refl 9830
law 9878
subst 9833 9829 9754 9877 9879
+ 9580 9614
+ 9585 9846
= 9881 9882
spec 9864 9539 9865
spec 9883 9569 9884
subst 9828 9830 9755 9880 9885
refl 9824
law 9887
subst 9827 9823 9755 9886 9888
+ 9581 1
+ 9577 9846
= 9890 9891
+ 9787 5
+ 9893 1
= 9894 9788
all 9895
spec 23 9556 2085
spec 9896 9559 9897
spec 9892 9570 9898
subst 9751 9824 9756 9889 9899
subst 9751 9756 9680 9822 9900
refl 9747
law 9902
subst 9750 9746 9680 9901 9903
+ 9582 1
+ 9573 9890
= 9905 9906
+ 9710 5
+ 9908 1
= 9909 9711
all 9910
spec 23 9553 2085
spec 9911 9560 9912
spec 9907 9570 9913
subst 9676 9747 9681 9904 9914
subst 9676 9681 9602 9745 9915
refl 9672
law 9917
subst 9675 9671 9602 9916 9918
+ 9583 1
+ 6393 9905
= 9920 9921
+ 9635 5
+ 9923 1
= 9924 9636
all 9925
spec 23 9550 2085
spec 9926 9561 9927
spec 9922 9570 9928
subst 9598 9672 9603 9919 9929
subst 9598 9603 9566 9670 9930
+ 9562 8869
+ 9583 8876
= 9933 9920
= 8876 1
+ 9539 9548
* 8678 9936
+ 9585 9593
* 8561 9938
= 9939 1
+ 9542 9546
+ 9936 9941
+ 9587 9590
+ 9938 9943
= 9944 1
+ 9548 9941
+ 9539 9946
+ 9593 9943
+ 9585 9948
= 9949 9614
= 9948 1
+ 9548 9546
+ 9542 9952
+ 9593 9590
+ 9587 9954
= 9955 9621
+ 1 9593
= 9630 9957
spec 15 9548 2085
spec 9958 9546 9959
refl 9953
law 9961
subst 9956 9952 9568 9960 9962
+ 9593 9621
+ 9587 9630
= 9964 9965
* 234 298
* 112 9967
* 17 9968
+ 9969 8
+ 9969 1
+ 5 9971
= 9970 9972
all 9973
spec 34 9548 2085
spec 9974 9542 9975
spec 9966 9546 9976
subst 9951 9953 9569 9963 9977
refl 9947
law 9979
subst 9950 9946 9569 9978 9980
+ 9938 1
+ 9585 9630
= 9982 9983
* 17 9540
+ 9985 5
+ 9986 1
+ 9985 8
= 9987 9988
all 9989
spec 23 9539 2085
spec 9990 9548 9991
spec 9984 9941 9992
subst 9945 9947 9570 9981 9993
* 51 9936
* 234 9936
+ 9995 9996
* 51 9938
* 375 9938
+ 9998 9999
= 10000 1
+ 9936 9996
+ 9938 9999
= 10003 9982
= 9999 1
* 234 9539
* 234 9548
+ 10006 10007
* 375 9585
* 375 9593
+ 10009 10010
= 10011 1
+ 9542 10007
+ 9587 10010
= 10014 9621
= 10010 1
* 234 9547
* 1 10017
* 375 9592
* 5 10019
= 10020 59
= 10019 1
* 234 8929
* 5 10023
* 375 9591
* 17 10025
= 10026 70
= 10025 1
* 9540 375
* 9557 1
* 127 6380
= 10030 10031
* 6427 1
* 234 59
= 10033 10034
all 10035
spec 86 112 2085
spec 10036 234 10037
spec 10032 375 10038
* 234 112
* 10040 375
* 375 127
* 10042 337
= 10043 7423
spec 6408 112 6409
refl 10041
law 10046
subst 10044 10040 9540 10045 10047
= 1 10043
* 10042 1
* 127 1
* 375 10051
= 10050 10052
spec 6445 112 6446
spec 10053 375 10054
subst 10049 10041 10023 10055 10047
subst 10028 10041 10029 10048 10056
subst 10028 10029 9544 10039 10057
refl 10024
law 10059
subst 10027 10023 9544 10058 10060
* 6414 8929
spec 6419 8929 6425
* 6427 8929
* 6429 9591
* 1 9591
= 10065 10066
refl 10064
law 10068
subst 10067 6427 6414 6433 10069
= 1 10065
spec 6440 8929 6447
subst 10071 10064 10017 10072 10069
subst 10022 10064 10062 10070 10073
subst 10022 10062 10024 10063 10074
subst 10022 10024 9545 10061 10075
refl 10018
law 10077
subst 10021 10017 9545 10076 10078
* 1 234
* 10080 9547
* 7443 1
* 5 6380
= 10082 10083
spec 86 1 2085
spec 85 234 10085
spec 10084 9547 10086
* 234 1
* 10088 9547
* 7451 9592
* 1 9592
= 10090 10091
spec 6408 1 6409
refl 10089
law 10094
subst 10092 10088 10080 10093 10095
= 1 10090
* 7451 1
* 375 59
= 10098 10099
spec 6445 1 6446
spec 10100 9547 10101
subst 10097 10089 10007 10102 10095
subst 10016 10089 10081 10096 10103
subst 10016 10081 10018 10087 10104
subst 10016 10018 9546 10079 10105
refl 10013
law 10107
subst 10015 10007 9546 10106 10108
+ 1 10010
= 10011 10110
= 10009 1
* 234 9538
* 1 10113
* 375 9584
* 5 10115
= 10116 59
= 10115 1
* 5 10040
* 17 10042
= 10120 70
refl 10119
law 10122
subst 10121 10040 9540 10045 10123
* 6414 112
spec 6419 112 6425
* 6427 112
* 6429 127
* 1 127
= 10128 10129
refl 10127
law 10131
subst 10130 6427 6414 6433 10132
= 1 10128
spec 6440 112 6447
subst 10134 10127 10113 10135 10132
subst 10118 10127 10125 10133 10136
subst 10118 10125 10119 10126 10137
subst 10118 10119 9541 10124 10138
refl 10114
law 10140
subst 10117 10113 9541 10139 10141
* 10080 9538
spec 10084 9538 10086
* 10088 9538
* 7451 9584
* 1 9584
= 10146 10147
refl 10145
law 10149
subst 10148 10088 10080 10093 10150
= 1 10146
spec 10100 9538 10101
subst 10152 10145 10006 10153 10150
subst 10112 10145 10143 10151 10154
subst 10112 10143 10114 10144 10155
subst 10112 10114 9542 10142 10156
refl 10008
law 10158
subst 10111 10006 9542 10157 10159
subst 10012 10013 9941 10109 10160
* 375 9614
+ 10009 6380
= 10162 10163
* 337 8
+ 6441 6379
= 10165 10166
all 10167
spec 74 234 2085
spec 10168 9539 10169
spec 10164 9548 10170
subst 10005 10008 9941 10161 10171
refl 10002
law 10173
subst 10004 9996 9941 10172 10174
+ 1 9999
= 10000 10176
= 9998 1
* 51 9539
* 51 9548
+ 10179 10180
* 51 9585
* 51 9593
+ 10182 10183
= 10184 1
+ 9539 10180
+ 9585 10183
= 10187 9614
spec 56 9548 2085
refl 10186
law 10190
subst 10188 10180 9548 10189 10191
+ 1 10183
= 10184 10193
spec 56 9539 2085
refl 10181
law 10196
subst 10194 10179 9539 10195 10197
subst 10185 10186 9936 10192 10198
* 51 9614
+ 10182 55
= 10200 10201
* 51 8
+ 238 55
= 10203 10204
all 10205
spec 74 51 2085
spec 10206 9539 10207
spec 10202 9548 10208
subst 10178 10181 9936 10199 10209
refl 9997
law 10211
subst 10177 9995 9936 10210 10212
subst 10001 10002 9942 10175 10213
spec 9072 9936 9073
subst 9940 9997 9942 10214 10215
subst 9940 9942 9570 9994 10216
* 8678 8868
* 8561 8875
= 10219 9070
= 8875 1
* 1 7443
+ 64 10222
* 10223 112
* 5 7445
+ 6397 10225
* 10226 127
= 10227 1
* 64 112
* 10222 112
+ 10229 10230
* 6397 127
* 10225 127
+ 10232 10233
= 10234 1
+ 9539 10230
+ 9585 10233
= 10237 9614
= 10233 1
* 7443 112
* 1 10240
* 7445 127
* 5 10242
= 10243 59
= 10242 1
* 5 6404
* 337 127
* 17 10247
= 10248 70
spec 7437 112 7438
refl 10246
law 10251
subst 10249 6404 8929 10250 10252
spec 7448 112 7449
subst 10245 10246 9547 10253 10254
refl 10241
law 10256
subst 10244 10240 9547 10255 10257
* 10225 1
* 5 7446
= 10259 10260
spec 85 7443 10085
spec 10261 112 10262
subst 10239 10241 9548 10258 10263
refl 10236
law 10265
subst 10238 10230 9548 10264 10266
+ 1 10233
= 10234 10268
* 6397 1
* 5 70
= 10270 10271
spec 85 5 10085
spec 10272 112 10273
refl 10231
law 10275
subst 10269 10229 9539 10274 10276
subst 10235 10236 9936 10267 10277
* 10226 1
+ 10270 10259
= 10279 10280
+ 6399 5
* 10282 1
+ 6463 59
= 10283 10284
all 10285
spec 80 64 2085
spec 10286 10222 10287
spec 10281 112 10288
subst 10228 10231 9936 10278 10289
= 8875 10129
= 8874 1
+ 5 7443
* 10293 1
+ 17 7445
* 10295 5
= 10296 1
+ 59 10082
* 7445 5
+ 69 10299
= 10300 1
+ 64 10082
+ 6397 10299
+ 6397 1
= 10303 10304
= 10299 1
* 5 6407
* 5 337
* 17 10308
= 10309 1
* 64 375
spec 10272 375 10273
* 69 337
= 10313 7423
* 1 17
= 70 10315
spec 66 5 2085
spec 10316 1 10317
refl 2045
law 10319
subst 10314 59 64 10318 10320
= 1 10313
spec 6423 1 6424
spec 84 375 10323
subst 10322 2045 10307 10324 10320
subst 10310 2045 10311 10321 10325
subst 10310 10311 10222 10312 10326
* 17 6441
= 10328 70
spec 7437 1 7438
refl 10083
law 10331
subst 10329 6380 6407 10330 10332
spec 7448 1 7449
subst 10306 10083 10307 10333 10334
subst 10306 10307 10222 10327 10335
refl 10302
law 10337
subst 10305 10082 10222 10336 10338
+ 1 10299
= 10300 10340
refl 10298
law 10342
subst 10341 59 64 10318 10343
subst 10301 10302 10223 10339 10344
* 10295 1
+ 70 7446
= 10346 10347
* 135 1
+ 478 59
= 10349 10350
all 10351
spec 80 5 2085
spec 10352 7443 10353
spec 10348 1 10354
subst 10297 10298 10223 10345 10355
= 8874 64
= 7759 1
* 8561 5
* 8632 17
= 10360 1
+ 238 7451
+ 8905 7453
= 10363 1
+ 5 7451
+ 17 7453
= 10366 25
refl 10365
law 10368
subst 10367 7451 7443 7456 10369
+ 1 7453
= 10363 10371
spec 56 5 2085
refl 10362
law 10374
subst 10372 238 5 10373 10375
subst 10364 10365 10293 10370 10376
spec 9106 5 9107
subst 10361 10362 10293 10377 10378
= 7759 10315
refl 377
law 10381
subst 10380 376 8561 8669 10382
subst 10358 10359 10293 10379 10383
refl 8867
law 10385
subst 10357 377 10293 10384 10386
subst 10292 10294 10223 10356 10387
subst 10291 8867 10223 10388 9533
subst 10221 10224 9936 10290 10389
refl 10218
law 10391
subst 10220 8868 9936 10390 10392
* 1 8875
= 8876 10394
refl 8869
law 10396
subst 10395 296 8678 8727 10397
subst 9935 10218 9937 10393 10398
subst 9935 9937 9570 10217 10399
refl 9932
law 10401
subst 9934 8869 9570 10400 10402
+ 1 8876
= 8877 10404
= 8873 1
+ 9550 9553
* 8561 10407
+ 6393 9573
* 8632 10409
= 10410 1
+ 10407 9560
+ 10409 1
+ 6393 9706
= 10413 10414
spec 9926 9553 9927
spec 10415 9560 10416
* 51 10407
* 375 10407
+ 10418 10419
* 51 10409
* 337 10409
+ 10421 10422
= 10423 1
+ 10407 10419
+ 10409 10422
= 10426 10413
= 10422 1
+ 9559 9556
spec 9848 9556 9849
* 375 9550
* 375 9553
+ 10431 10432
* 337 6393
* 337 9573
+ 10434 10435
= 10436 1
+ 9559 10432
+ 9580 10435
= 10439 9846
= 10435 1
* 375 9552
* 1 10442
* 337 9572
* 5 10444
= 10445 59
= 10444 1
* 375 9551
* 5 10448
* 337 9543
* 17 10450
= 10451 70
= 10450 1
* 375 234
* 127 10454
* 337 375
* 234 10456
= 10457 10088
spec 7437 234 7438
refl 10455
law 10460
subst 10458 10454 9543 10459 10461
* 9557 234
* 9578 1
* 234 6379
= 10464 10465
all 10100
spec 86 127 2085
spec 10467 375 10468
spec 10466 234 10469
* 10042 234
* 337 234
* 10472 375
= 10473 6407
spec 7437 127 7438
refl 10471
law 10476
subst 10474 10042 9557 10475 10477
= 1 10473
* 10472 1
* 337 10088
= 10480 10481
spec 7468 127 7469
spec 10482 234 10483
subst 10479 10471 10448 10484 10477
subst 10453 10471 10463 10478 10485
subst 10453 10463 10455 10470 10486
subst 10453 10455 9554 10462 10487
refl 10449
law 10489
subst 10452 10448 9554 10488 10490
* 7443 9551
spec 7448 9551 7449
* 7451 9551
* 7453 9543
* 1 9543
= 10495 10496
refl 10494
law 10498
subst 10497 7451 7443 7456 10499
= 1 10495
spec 7463 9551 7470
subst 10501 10494 10442 10502 10499
subst 10447 10494 10492 10500 10503
subst 10447 10492 10449 10493 10504
subst 10447 10449 9555 10491 10505
refl 10443
law 10507
subst 10446 10442 9555 10506 10508
* 6407 9552
* 10308 1
* 5 6379
= 10511 10512
spec 85 375 10085
spec 10513 9552 10514
* 6380 9552
* 6441 9572
* 1 9572
= 10517 10518
refl 10516
law 10520
subst 10519 6380 6407 10330 10521
= 1 10517
spec 7468 1 7469
spec 6444 9552 10524
subst 10523 10516 10432 10525 10521
subst 10441 10516 10510 10522 10526
subst 10441 10510 10443 10515 10527
subst 10441 10443 9556 10509 10528
refl 10438
law 10530
subst 10440 10432 9556 10529 10531
+ 1 10435
= 10436 10533
= 10434 1
* 375 9549
* 1 10536
* 337 6392
* 5 10538
= 10539 59
= 10538 1
* 5 10042
* 17 10472
= 10543 70
refl 10542
law 10545
subst 10544 10042 9557 10475 10546
* 7443 127
spec 7448 127 7449
* 7451 127
* 7453 234
= 10551 10080
refl 10550
law 10553
subst 10552 7451 7443 7456 10554
= 1 10551
spec 7463 127 7470
subst 10556 10550 10536 10557 10554
subst 10541 10550 10548 10555 10558
subst 10541 10548 10542 10549 10559
subst 10541 10542 9558 10547 10560
refl 10537
law 10562
subst 10540 10536 9558 10561 10563
* 6407 9549
spec 10513 9549 10514
* 6380 9549
* 6441 6392
* 1 6392
= 10568 10569
refl 10567
law 10571
subst 10570 6380 6407 10330 10572
= 1 10568
spec 6444 9549 10524
subst 10574 10567 10431 10575 10572
subst 10535 10567 10565 10573 10576
subst 10535 10565 10537 10566 10577
subst 10535 10537 9559 10564 10578
refl 10433
law 10580
subst 10534 10431 9559 10579 10581
subst 10437 10438 10429 10532 10582
* 337 9632
+ 10434 6379
= 10584 10585
* 298 8
* 298 1
+ 7464 10588
= 10587 10589
all 10590
spec 74 375 2085
spec 10591 9550 10592
spec 10586 9553 10593
subst 10428 10433 10429 10583 10594
subst 10428 10429 9560 10430 10595
refl 10425
law 10597
subst 10427 10419 9560 10596 10598
+ 1 10422
= 10423 10600
= 10421 1
* 51 9550
* 51 9553
+ 10603 10604
* 51 6393
* 51 9573
+ 10606 10607
= 10608 1
+ 9550 10604
+ 6393 10607
= 10611 9632
spec 56 9553 2085
refl 10610
law 10614
subst 10612 10604 9553 10613 10615
+ 1 10607
= 10608 10617
spec 56 9550 2085
refl 10605
law 10620
subst 10618 10603 9550 10619 10621
subst 10609 10610 10407 10616 10622
* 51 9632
+ 10606 55
= 10624 10625
spec 10206 9550 10207
spec 10626 9553 10627
subst 10602 10605 10407 10623 10628
refl 10420
law 10630
subst 10601 10418 10407 10629 10631
subst 10424 10425 10412 10599 10632
spec 9106 10407 9107
subst 10411 10420 10412 10633 10634
subst 10411 10412 9562 10417 10635
* 8561 8865
* 8632 8872
= 10638 9104
= 8872 1
* 1 6414
+ 64 10641
* 10642 127
+ 6397 7419
* 10644 234
= 10645 1
* 64 127
* 10641 127
+ 10647 10648
* 7419 234
+ 6462 10650
= 10651 1
+ 9550 10648
+ 6393 10650
= 10654 9632
= 10650 1
* 6414 127
* 1 10657
* 6416 234
* 5 10659
= 10660 59
= 10659 1
* 234 127
* 5 10663
* 17 10454
= 10665 70
spec 6408 127 6409
refl 10664
law 10668
subst 10666 10663 9551 10667 10669
spec 6419 127 6425
subst 10662 10664 9552 10670 10671
refl 10658
law 10673
subst 10661 10657 9552 10672 10674
* 7419 1
* 5 6417
= 10676 10677
spec 85 6414 10085
spec 10678 127 10679
subst 10656 10658 9553 10675 10680
refl 10653
law 10682
subst 10655 10648 9553 10681 10683
+ 1 10650
= 10651 10685
spec 10272 127 10273
refl 10649
law 10688
subst 10686 10647 9550 10687 10689
subst 10652 10653 10407 10684 10690
* 10644 1
+ 10270 10676
= 10692 10693
spec 10286 10641 10287
spec 10694 127 10695
subst 10646 10649 10407 10691 10696
= 8872 10080
= 8871 1
+ 1 10080
* 5 10700
* 17 10293
= 10702 1
* 5 10080
+ 59 10704
* 17 7443
+ 69 10706
= 10707 1
+ 64 10704
+ 6397 10706
= 10710 10304
= 10706 1
* 64 234
spec 10272 234 10273
= 6384 6407
refl 1539
law 10716
subst 10715 59 64 10318 10717
= 1 6384
spec 84 234 10323
subst 10719 1539 10704 10720 10717
subst 10712 1539 10713 10718 10721
subst 10712 10713 10641 10714 10722
refl 10709
law 10724
subst 10711 10704 10641 10723 10725
+ 1 10706
= 10707 10727
refl 10705
law 10729
subst 10728 59 64 10318 10730
subst 10708 10709 10642 10726 10731
* 112 8
+ 148 478
= 10733 10734
all 10735
spec 74 5 2085
spec 10736 1 10737
spec 72 10080 10738
subst 10703 10705 10642 10732 10739
= 8871 70
= 377 1
* 8678 1
= 10359 1
+ 55 10088
= 10362 1
+ 1 10088
= 10365 8
refl 10747
law 10749
subst 10748 10088 10080 10093 10750
+ 1 7451
= 10362 10752
spec 56 1 2085
refl 10745
law 10755
subst 10753 55 1 10754 10756
subst 10746 10747 10700 10751 10757
spec 9072 1 9073
subst 10744 10745 10700 10758 10759
= 377 64
refl 7756
law 10762
subst 10761 296 8678 8727 10763
subst 10742 10743 10700 10760 10764
refl 8864
law 10766
subst 10741 7756 10700 10765 10767
subst 10699 10701 10642 10740 10768
subst 10698 8864 10642 10769 9280
subst 10640 10643 10407 10697 10770
refl 10637
law 10772
subst 10639 8865 10407 10771 10773
* 1 8872
= 8873 10775
refl 8866
law 10777
subst 10776 376 8561 8669 10778
subst 10406 10637 10408 10774 10779
subst 10406 10408 9562 10636 10780
refl 8870
law 10782
subst 10405 8866 9562 10781 10783
subst 8878 9932 9571 10403 10784
subst 8878 9571 9566 9931 10785
subst 9567 8870 9566 10786 10783
* 5 9543
* 1 10788
+ 10789 10222
+ 10641 10790
+ 64 10791
+ 112 127
* 10792 10793
* 17 9574
* 5 10795
+ 10796 10225
+ 7419 10797
+ 6397 10798
+ 127 234
* 10799 10800
= 10801 1
+ 9539 9550
+ 10803 9601
+ 9585 6393
+ 10805 9606
= 10806 1
+ 10805 1
= 10808 9666
spec 9990 9550 9991
spec 10809 9601 10810
subst 10807 9611 9566 9664 10811
* 64 10793
* 10791 10793
+ 10813 10814
* 6397 10800
* 10798 10800
+ 10816 10817
= 10818 1
+ 10803 10814
+ 10805 10817
= 10821 10808
= 10817 1
+ 9542 9553
+ 10824 9678
+ 9587 9573
+ 10826 9683
= 10827 1
+ 10826 1
= 10829 9732
* 112 9578
* 17 10831
+ 10832 5
+ 10833 1
+ 10832 8
= 10834 10835
all 10836
spec 23 9542 2085
spec 10837 9553 10838
spec 10830 9678 10839
subst 10828 9695 9601 9730 10840
* 10641 10793
* 10790 10793
+ 10842 10843
* 7419 10800
* 10797 10800
+ 10845 10846
= 10847 1
+ 10824 10843
+ 10826 10846
= 10850 10829
= 10846 1
+ 9546 9556
+ 10853 9752
+ 9590 9577
+ 10855 9757
= 10856 1
+ 10855 1
= 10858 9800
* 234 9784
* 112 10860
* 17 10861
+ 10862 5
+ 10863 1
+ 10862 8
= 10864 10865
all 10866
spec 23 9546 2085
spec 10867 9556 10868
spec 10859 9752 10869
subst 10857 9776 9678 9798 10870
* 10789 10793
* 10222 10793
+ 10872 10873
* 10796 10800
* 10225 10800
+ 10875 10876
= 10877 1
+ 10853 10873
+ 10855 10876
= 10880 10858
= 10876 1
* 10222 127
+ 10230 10883
* 10225 234
+ 10233 10885
= 10886 1
+ 9548 10883
+ 9593 10885
= 10889 9630
= 10885 1
* 1 10548
* 7445 234
* 5 10893
= 10894 59
= 10893 1
subst 10896 10542 9558 10547 10549
refl 10892
law 10898
subst 10895 10548 9558 10897 10899
spec 10261 127 10262
subst 10891 10892 9559 10900 10901
refl 10888
law 10903
subst 10890 10883 9559 10902 10904
+ 1 10885
= 10886 10906
refl 10884
law 10908
subst 10907 10230 9548 10264 10909
subst 10887 10888 9752 10905 10910
* 10225 128
+ 10233 10259
= 10912 10913
* 112 298
* 17 10915
* 10916 8
* 10916 5
* 10916 1
+ 10918 10919
= 10917 10920
all 10921
spec 74 10222 2085
spec 10922 112 10923
spec 10914 127 10924
subst 10882 10884 9752 10911 10925
refl 10879
law 10927
subst 10881 10873 9752 10926 10928
+ 1 10876
= 10877 10930
= 10875 1
* 10789 112
* 10789 127
+ 10933 10934
* 10796 127
* 10796 234
+ 10936 10937
= 10938 1
+ 9546 10934
+ 9590 10937
= 10941 9628
= 10937 1
* 10788 127
* 1 10944
* 10795 234
* 5 10946
= 10947 59
= 10946 1
* 9543 127
* 5 10950
* 9574 234
* 17 10952
= 10953 70
= 10952 1
* 234 9557
* 375 9578
= 10957 1
* 9551 375
* 9543 1
* 234 6380
= 10960 10961
spec 10467 234 10468
spec 10962 375 10963
* 10663 375
* 10454 337
= 10966 7423
refl 10965
law 10968
subst 10967 10663 9551 10667 10969
= 1 10966
* 10454 1
* 375 10088
= 10972 10973
spec 6445 127 6446
spec 10974 375 10975
subst 10971 10965 10956 10976 10969
subst 10958 10965 10959 10970 10977
subst 10958 10959 9554 10964 10978
* 234 10042
* 375 10472
= 10981 6380
refl 10980
law 10983
subst 10982 10042 9557 10475 10984
* 9574 1
* 375 6379
= 10986 10987
spec 6445 375 6446
spec 10988 127 10989
subst 10955 10980 10956 10985 10990
subst 10955 10956 9554 10979 10991
refl 10951
law 10993
subst 10954 10950 9554 10992 10994
* 10795 1
* 17 10986
= 10996 10997
spec 6423 9543 6424
spec 10998 127 10999
subst 10949 10951 9555 10995 11000
refl 10945
law 11002
subst 10948 10944 9555 11001 11003
* 10796 1
* 5 10996
= 11005 11006
spec 85 10788 10085
spec 11007 127 11008
subst 10943 10945 9556 11004 11009
refl 10940
law 11011
subst 10942 10934 9556 11010 11012
+ 1 10937
= 10938 11014
= 10936 1
* 10788 112
* 1 11017
* 10795 127
* 5 11019
= 11020 59
= 11019 1
* 9543 112
* 5 11023
* 9574 127
* 17 11025
= 11026 70
= 11025 1
* 234 6404
* 375 10247
= 11030 6380
refl 11029
law 11032
subst 11031 6404 8929 10250 11033
spec 10988 112 10989
subst 11028 11029 10023 11034 11035
subst 11028 10023 9544 10058 11036
refl 11024
law 11038
subst 11027 11023 9544 11037 11039
spec 10998 112 10999
subst 11022 11024 9545 11040 11041
refl 11018
law 11043
subst 11021 11017 9545 11042 11044
spec 11007 112 11008
subst 11016 11018 9546 11045 11046
refl 10935
law 11048
subst 11015 10933 9546 11047 11049
subst 10939 10940 10853 11013 11050
* 10796 128
+ 10936 11005
= 11052 11053
* 112 9784
* 17 11055
* 11056 8
* 11056 5
* 11056 1
+ 11058 11059
= 11057 11060
all 11061
spec 74 10789 2085
spec 11062 112 11063
spec 11054 127 11064
subst 10932 10935 10853 11051 11065
refl 10874
law 11067
subst 10931 10872 10853 11066 11068
subst 10878 10879 10854 10929 11069
* 10797 1
+ 11005 10259
= 11071 11072
+ 11056 5
* 11074 1
+ 11059 59
= 11075 11076
all 11077
spec 80 10789 2085
spec 11078 10222 11079
spec 11073 10793 11080
subst 10852 10874 10854 11070 11081
subst 10852 10854 9678 10871 11082
refl 10849
law 11084
subst 10851 10843 9678 11083 11085
+ 1 10846
= 10847 11087
= 10845 1
* 10641 112
+ 11090 10648
* 7419 127
+ 11092 10650
= 11093 1
+ 9542 10648
+ 9587 10650
= 11096 9621
refl 11095
law 11098
subst 11097 10648 9553 10681 11099
= 11093 10685
= 11092 1
* 1 10125
* 6416 127
* 5 11104
= 11105 59
= 11104 1
subst 11107 10119 9541 10124 10126
refl 11103
law 11109
subst 11106 10125 9541 11108 11110
spec 10678 112 10679
subst 11102 11103 9542 11111 11112
refl 11091
law 11114
subst 11101 11090 9542 11113 11115
subst 11094 11095 10824 11100 11116
* 7419 128
+ 11092 10676
= 11118 11119
* 17 8998
* 11121 8
* 11121 5
* 11121 1
+ 11123 11124
= 11122 11125
all 11126
spec 74 10641 2085
spec 11127 112 11128
spec 11120 127 11129
subst 11089 11091 10824 11117 11130
refl 10844
law 11132
subst 11088 10842 10824 11131 11133
subst 10848 10849 10825 11086 11134
* 10798 1
+ 10676 11071
= 11136 11137
+ 11121 5
* 11139 1
+ 11124 59
= 11140 11141
all 11142
spec 80 10641 2085
spec 11143 10790 11144
spec 11138 10793 11145
subst 10823 10844 10825 11135 11146
subst 10823 10825 9601 10841 11147
refl 10820
law 11149
subst 10822 10814 9601 11148 11150
+ 1 10817
= 10818 11152
= 10816 1
+ 10229 10647
+ 10232 6462
= 11156 1
+ 9539 10647
+ 9585 6462
= 11159 9614
refl 11158
law 11161
subst 11160 10647 9550 10687 11162
+ 1 6462
= 11156 11164
refl 11155
law 11166
subst 11165 10229 9539 10274 11167
subst 11157 11158 10803 11163 11168
* 6397 128
+ 10232 10270
= 11170 11171
* 6399 8
* 6399 5
+ 11174 6463
= 11173 11175
all 11176
spec 74 64 2085
spec 11177 112 11178
spec 11172 127 11179
subst 11154 11155 10803 11169 11180
refl 10815
law 11182
subst 11153 10813 10803 11181 11183
subst 10819 10820 10804 11151 11184
* 10799 1
+ 10270 11136
= 11186 11187
spec 10286 10791 10287
spec 11188 10793 11189
subst 10802 10815 10804 11185 11190
subst 10802 10804 9566 10812 11191
* 10792 233
* 10799 1686
= 11194 11186
+ 1 234
= 2746 11196
spec 15 127 2085
spec 11197 112 11198
refl 11193
law 11200
subst 11195 233 10793 11199 11201
* 1 1686
= 8862 11203
= 8861 1
* 10293 10700
* 10295 10293
= 11207 1
+ 10642 10790
+ 10644 1
+ 7419 1
+ 6397 11211
= 11210 11212
+ 10282 1
+ 6399 8
= 11214 11215
all 11216
spec 23 64 2085
spec 11217 10641 11218
spec 11213 10790 11219
* 7443 10700
+ 10701 11221
* 7445 10293
+ 10702 11223
= 11224 1
+ 10642 11221
+ 10644 11223
= 11227 11210
= 11223 1
+ 10222 10789
+ 10225 1
+ 1 10225
= 11231 11232
spec 15 10222 2085
spec 11233 10789 11234
* 7443 10080
+ 10082 11236
* 7445 7443
+ 10299 11238
= 11239 1
+ 10222 11236
+ 10225 11238
= 11242 11231
= 11238 1
* 5 10496
* 5 9574
* 17 11246
= 11247 1
* 64 9543
spec 10272 9543 10273
* 59 9543
* 69 9574
* 1 9574
= 11252 11253
refl 11251
law 11255
subst 11254 59 64 10318 11256
= 1 11252
spec 84 9543 10323
subst 11258 11251 11245 11259 11256
subst 11248 11251 11249 11257 11260
subst 11248 11249 10789 11250 11261
* 375 10080
* 5 11263
* 337 7443
* 17 11265
= 11266 70
= 11265 1
* 1 10454
* 5 10456
= 11270 59
refl 11269
law 11272
subst 11271 10454 9543 10459 11273
* 6407 234
spec 10513 234 10514
* 6380 234
* 6441 375
= 11278 6407
refl 11277
law 11280
subst 11279 6380 6407 10330 11281
= 1 11278
spec 6444 234 10524
subst 11283 11277 11263 11284 11281
subst 11268 11277 11275 11282 11285
subst 11268 11275 11269 11276 11286
subst 11268 11269 10496 11274 11287
refl 11264
law 11289
subst 11267 11263 10496 11288 11290
spec 7448 10080 7449
subst 11244 11264 11245 11291 11292
subst 11244 11245 10789 11262 11293
refl 11241
law 11295
subst 11243 11236 10789 11294 11296
+ 1 11238
= 11239 11298
refl 11237
law 11300
subst 11299 10082 10222 10336 11301
subst 11240 11241 11230 11297 11302
* 7445 8
+ 10299 7446
= 11304 11305
* 10915 8
* 10915 5
* 10915 1
+ 11308 11309
= 11307 11310
all 11311
spec 74 7443 2085
spec 11312 1 11313
spec 11306 10080 11314
subst 11229 11237 11230 11303 11315
subst 11229 11230 10790 11235 11316
refl 11226
law 11318
subst 11228 11221 10790 11317 11319
+ 1 11223
= 11224 11321
refl 11222
law 11323
subst 11322 10701 10642 10740 11324
subst 11225 11226 11209 11320 11325
spec 10348 10700 10354
subst 11208 11222 11209 11326 11327
subst 11208 11209 10792 11220 11328
* 10293 7756
* 10295 377
= 11331 10346
refl 11330
law 11333
subst 11332 7756 10700 10765 11334
* 1 377
= 8861 11336
refl 7757
law 11338
subst 11337 377 10293 10384 11339
subst 11205 11330 11206 11335 11340
subst 11205 11206 10792 11329 11341
refl 7758
law 11343
subst 11204 7757 10792 11342 11344
subst 8863 11193 10794 11202 11345
subst 8863 10794 9566 11192 11346
subst 8863 9566 8870 10787 11347
subst 8863 8870 7759 9537 11348
mp 7760 8860 11349
mp 7755 2085 11350
intro 11351
gen 11352
mp 6272 6273 11353
intro 11354
dne 11355
mp 7723 2085 11356
intro 11357
gen 11358
mp 6272 6273 11359
intro 11360
dne 11361
mp 7689 2085 11362
intro 11363
gen 11364
mp 6272 6273 11365
intro 11366
dne 11367
intro 11368
intro 11369
intro 11370
gen 11371
gen 11372
gen 11373
gen 11374
gen 11375
mp 1724 7664 11376
intro 11377
mp 1211 2085 2085
intro 11379
intro 11380
mp 1213 2085 11381
intro 11382
dne 11383
spec 1106 112 2085
mp 1034 11385 2085
intro 11386
mp 1108 11384 11387
= 6389 112
= 6390 127
* 127 112
* 11391 337
= 11392 234
* 10663 298
= 11394 375
* 10454 327
= 11396 1
= 1 337
= 2740 1122
imp 11399 89
all 11400
imp 11401 89
+ 1127 327
= 17 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
imp 11410 89
imp 1118 11411
imp 11412 89
imp 11413 89
imp 252 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
= 2943 2560
imp 11423 89
all 11424
imp 11425 89
+ 2565 253
= 17 11427
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 11426 11432
imp 11433 89
imp 11434 89
imp 2558 11435
imp 11436 89
imp 11437 89
imp 252 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
= 374 2560
imp 11447 89
all 11448
imp 11449 89
+ 2565 112
= 17 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 11458 89
imp 2558 11459
imp 11460 89
imp 11461 89
imp 252 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
= 337 1
imp 11470 11471
imp 11446 11472
= 374 2761
imp 11474 89
all 11475
imp 11476 89
+ 2766 112
= 17 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 11477 11483
imp 11484 89
imp 11485 89
imp 2759 11486
imp 11487 89
imp 11488 89
imp 252 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 104
imp 6603 11498
all 11499
spec 1441 253 2085
spec 11500 375 11501
spec 11473 17 11502
mp 11422 11503 2085
mp 1147 11504 2085
refl 375
law 11506
subst 11398 375 17 11505 11507
* 10080 327
= 11509 112
= 1 375
= 2541 1159
imp 11512 89
all 11513
imp 11514 89
+ 1164 298
= 17 11516
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
imp 11515 11521
imp 11522 89
imp 11523 89
imp 1155 11524
imp 11525 89
imp 11526 89
imp 252 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
= 374 1122
imp 11536 89
all 11537
imp 11538 89
+ 1127 112
= 17 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11539 11545
imp 11546 89
imp 11547 89
imp 1118 11548
imp 11549 89
imp 11550 89
imp 252 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
= 375 1
imp 11559 11560
imp 11422 11561
imp 11470 104
imp 6536 11563
all 11564
spec 1441 327 2085
spec 11565 234 11566
spec 11562 5 11567
mp 11535 11568 2085
mp 1184 11569 2085
refl 234
law 11571
subst 11511 234 5 11570 11572
* 70 327
= 11574 112
= 1 234
= 1097 1513
imp 11577 89
all 11578
imp 11579 89
+ 1518 337
= 17 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 11580 11586
imp 11587 89
imp 11588 89
imp 1510 11589
imp 11590 89
imp 11591 89
imp 252 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
= 2541 1478
imp 11601 89
all 11602
imp 11603 89
+ 1483 298
= 17 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 11604 11610
imp 11611 89
imp 11612 89
imp 1475 11613
imp 11614 89
imp 11615 89
imp 252 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
= 234 1
imp 8764 11625
imp 11624 11626
= 374 1159
imp 11628 89
all 11629
imp 11630 89
+ 1164 112
= 17 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11631 11637
imp 11638 89
imp 11639 89
imp 1155 11640
imp 11641 89
imp 11642 89
imp 252 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 104
imp 1184 11652
all 11653
spec 1441 337 2085
spec 11654 127 11655
spec 11627 1 11656
mp 11600 11657 2085
imp 734 292
all 11659
all 11660
* 373 5
s 11662
= 336 11663
imp 11664 89
all 11665
imp 11666 89
* 1 11663
+ 11668 127
= 17 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11667 11674
imp 11675 89
imp 11676 89
imp 11661 11677
imp 11678 89
imp 11679 89
imp 252 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
+ 327 337
= 1109 11689
+ 1 298
= 3127 11691
= 127 298
imp 11692 11693
= 11196 13
= 234 5
imp 11695 11696
all 11697
spec 46 112 2085
spec 11698 337 11699
spec 11694 327 11700
+ 253 127
= 11702 1
+ 253 298
= 1 11704
refl 11689
law 11706
subst 11705 11689 253 2085 11707
subst 11703 253 11689 11708 2085
mp 11690 11701 11709
subst 11688 112 337 11710 2085
mp 6320 11658 11711
refl 127
law 11713
subst 11576 127 1 11712 11714
subst 11575 1 127 11715 2085
subst 11510 5 234 11573 11716
subst 11397 17 375 11508 11717
intro 11718
mp 1186 2085 2085
intro 11720
intro 11721
mp 1188 2085 11722
intro 11723
dne 11724
mp 1186 11719 11725
intro 11726
mp 403 2085 2085
intro 11728
intro 11729
mp 1188 2085 11730
intro 11731
dne 11732
mp 403 11727 11733
intro 11734
mp 1189 2085 2085
intro 11736
intro 11737
mp 1191 2085 11738
intro 11739
dne 11740
mp 1189 11735 11741
intro 11742
mp 1184 2085 2085
intro 11744
intro 11745
mp 1191 2085 11746
intro 11747
dne 11748
mp 1184 11743 11749
intro 11750
mp 1192 2085 2085
intro 11752
intro 11753
mp 1194 2085 11754
intro 11755
dne 11756
mp 1192 11751 11757
intro 11758
mp 1147 2085 2085
intro 11760
intro 11761
mp 1194 2085 11762
intro 11763
dne 11764
mp 1147 11759 11765
intro 11766
mp 1195 2085 2085
intro 11768
intro 11769
mp 1197 2085 11770
intro 11771
dne 11772
mp 1195 11767 11773
intro 11774
mp 1110 2085 2085
intro 11776
intro 11777
mp 1197 2085 11778
intro 11779
dne 11780
mp 1110 11775 11781
intro 11782
mp 1198 11783 2085
mp 11395 2085 11784
intro 11785
gen 11786
mp 1200 2085 11787
intro 11788
dne 11789
mp 11393 2085 11790
intro 11791
gen 11792
mp 1203 2085 11793
intro 11794
dne 11795
mp 11390 2085 11796
intro 11797
gen 11798
mp 1206 2085 11799
intro 11800
dne 11801
mp 11389 2085 11802
intro 11803
gen 11804
mp 1209 11388 11805
intro 11806
dne 11807
intro 11808
intro 11809
intro 11810
intro 11811
intro 11812
gen 11813
gen 11814
gen 11815
gen 11816
gen 11817
gen 11818
gen 11819
mp 1454 11378 11820
intro 11821
= 336 7573
imp 11823 89
all 11824
imp 11825 89
+ 7578 127
= 17 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11826 11832
imp 11833 89
imp 11834 89
imp 7571 11835
imp 11836 89
imp 11837 89
imp 252 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 7598 104
imp 11846 11847
all 11848
all 11849
imp 1441 11850
all 11851
imp 1341 104
imp 1282 11853
all 11854
all 11855
ind 1441
spec 1343 5 2085
mp 1282 11858 2085
subst 3148 51 1 7559 11859
intro 11860
intro 11861
gen 11862
gen 11863
mp 11856 11857 11864
= 17 527
imp 11866 89
imp 403 11867
imp 11868 89
imp 11869 89
all 11870
= 169 299
imp 11872 89
all 11873
imp 11874 89
imp 11875 292
all 11876
all 11877
* 2263 5
s 11879
= 374 11880
imp 11881 89
all 11882
imp 11883 89
* 1 11880
+ 11885 112
= 17 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11884 11891
imp 11892 89
imp 11893 89
imp 11878 11894
imp 11895 89
imp 11896 89
imp 252 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
= 5 789
imp 11906 89
imp 6349 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11905 11912
spec 1412 17 2085
spec 11913 5 11914
mp 11846 11915 2085
= 17 789
imp 11917 89
imp 6349 11918
imp 11919 89
imp 11920 89
all 11921
= 336 11880
imp 11923 89
all 11924
imp 11925 89
+ 11885 127
= 17 11927
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
imp 11926 11932
imp 11933 89
imp 11934 89
imp 11878 11935
imp 11936 89
imp 11937 89
imp 252 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
= 169 1043
imp 11947 89
all 11948
imp 11949 89
imp 11950 292
all 11951
all 11952
* 2331 5
s 11954
= 374 11955
imp 11956 89
all 11957
imp 11958 89
* 1 11955
+ 11960 112
= 17 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11959 11966
imp 11967 89
imp 11968 89
imp 11953 11969
imp 11970 89
imp 11971 89
imp 252 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
= 5 7756
imp 11981 89
imp 6270 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11980 11987
spec 1412 112 2085
spec 11988 5 11989
mp 11946 11990 2085
= 8880 1
mp 11917 2085 2085
intro 11993
intro 11994
mp 11919 2085 11995
intro 11996
dne 11997
subst 2189 17 789 11998 3125
= 8880 7756
imp 6270 3148
imp 326 12001
imp 6819 104
imp 1820 12003
all 12004
spec 12005 5 2085
spec 12002 1 12006
= 112 786
imp 12008 89
imp 365 12009
mp 365 2085 2085
intro 12011
intro 12012
mp 12010 2085 12013
intro 12014
dne 12015
mp 365 12007 12016
mp 6349 2085 2085
intro 12018
intro 12019
mp 11919 2085 12020
intro 12021
dne 12022
mp 6349 12017 12023
refl 786
law 12025
subst 12000 5 1 12024 12026
subst 11992 789 17 11999 12027
mp 12008 2085 2085
intro 12029
intro 12030
mp 12010 2085 12031
intro 12032
dne 12033
subst 6388 786 17 12028 12034
mp 5030 2085 12035
intro 12036
gen 12037
mp 11922 11991 12038
intro 12039
dne 12040
mp 37 2085 12041
intro 12042
gen 12043
mp 11871 11916 12044
intro 12045
dne 12046
intro 12047
intro 12048
gen 12049
gen 12050
intro 12051
gen 12052
mp 11852 11865 12053
mp 1442 11822 12054
intro 12055
imp 11871 89
= 112 789
imp 12058 89
imp 6349 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
s 8880
= 7 12065
imp 12066 89
all 12067
imp 12068 89
* 1 12065
+ 12070 5
= 112 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12069 12076
imp 12077 89
imp 12078 89
all 12079
= 234 265
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 263 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
all 12090
spec 559 5 2085
spec 12091 1 12092
spec 557 112 12093
= 127 7756
imp 12095 89
imp 6270 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
spec 12099 1 2085
= 127 245
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
imp 243 12107
imp 12108 89
= 375 265
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 263 12114
imp 12115 89
= 375 284
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 282 12121
imp 12122 89
imp 12116 12123
imp 369 12124
all 12125
all 12126
= 169 378
imp 12128 89
all 12129
imp 12130 89
+ 383 17
= 127 12132
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
imp 12131 12137
imp 12138 89
imp 12139 89
imp 12127 12140
imp 12141 89
imp 12142 89
imp 12109 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
spec 6347 17 2085
s 8905
= 237 12150
imp 12151 89
all 12152
imp 12153 89
* 1 12150
+ 12155 51
= 112 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12154 12161
imp 12162 89
* 276 127
s 12164
= 275 12165
imp 12166 89
all 12167
imp 12168 89
* 1 12165
+ 12170 273
= 234 12171
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 12169 12176
imp 12177 89
imp 962 12178
imp 1372 12179
all 12180
all 12181
imp 12182 12079
imp 12183 89
imp 12184 89
imp 12163 12185
imp 12186 89
spec 12146 5 2085
mp 12163 2085 2085
= 7 607
imp 12190 89
all 12191
imp 12192 89
* 1 607
+ 12194 5
= 375 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12193 12200
imp 12201 89
+ 11663 1
* 4180 234
s 12204
= 12203 12205
imp 12206 89
all 12207
imp 12208 89
* 1 12205
+ 12210 11662
= 375 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12209 12216
imp 12217 89
imp 12202 12218
imp 4136 12219
* 276 375
s 12221
= 275 12222
imp 12223 89
all 12224
imp 12225 89
* 1 12222
+ 12227 273
= 337 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 12226 12233
imp 12234 89
imp 749 12235
imp 11950 12236
all 12237
spec 12238 5 2085
spec 12220 1 12239
= 5199 338
imp 12241 89
all 12242
imp 12243 89
= 6506 5
imp 12245 89
all 12246
imp 12247 89
= 374 5
imp 12249 89
all 12250
imp 12251 89
imp 12248 12252
imp 4105 12253
imp 108 5038
imp 4421 12255
all 12256
spec 125 6 2085
spec 12257 375 12258
spec 12254 376 12259
mp 1372 12260 2085
spec 102 375 2085
mp 12244 12261 12262
mp 7568 12240 12263
mp 962 12264 2085
intro 12265
intro 12266
gen 12267
gen 12268
mp 12182 2085 12269
mp 12078 12270 2085
intro 12271
mp 12184 12189 12272
intro 12273
mp 12187 12188 12274
intro 12275
mp 12148 12149 12276
intro 12277
mp 6349 2085 12278
+ 1377 1
* 1643 17
s 12281
= 12280 12282
imp 12283 89
all 12284
imp 12285 89
* 1 12282
+ 12287 1376
= 112 12288
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 12286 12293
imp 12294 89
= 336 12282
imp 12296 89
all 12297
imp 12298 89
+ 12287 127
= 112 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12299 12305
imp 12306 89
* 2263 112
s 12308
= 297 12309
imp 12310 89
all 12311
imp 12312 89
* 1 12309
+ 12314 234
= 127 12315
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 12313 12320
imp 12321 89
= 7 12309
imp 12323 89
all 12324
imp 12325 89
+ 12314 5
= 127 12327
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 12326 12332
imp 12333 89
imp 12334 6388
imp 12322 12335
* 2331 127
s 12337
= 169 12338
imp 12339 89
all 12340
imp 12341 89
* 1 12338
+ 12343 17
= 234 12344
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 12342 12349
imp 12350 89
= 7 12338
imp 12352 89
all 12353
imp 12354 89
+ 12343 5
= 234 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12355 12361
imp 12362 89
imp 12363 104
imp 12351 12364
all 12365
= 169 607
imp 12367 89
all 12368
imp 12369 89
+ 12194 17
= 375 12371
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 12370 12376
imp 12377 89
imp 12202 104
imp 12378 12379
all 12380
all 12381
= 337 685
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 683 12387
imp 12388 89
= 337 835
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 834 12394
imp 12395 89
imp 12396 104
imp 12389 12397
all 12398
all 12399
all 12400
spec 848 17 2085
spec 12401 5 12402
spec 12382 335 12403
spec 12366 112 12404
spec 12336 789 12405
mp 12307 12406 2085
= 297 296
imp 12408 89
all 12409
imp 12410 89
= 2091 376
imp 12412 89
all 12413
imp 12414 89
s 8883
= 7 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 5
= 127 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
+ 378 1
= 12430 12309
imp 12431 89
all 12432
imp 12433 89
+ 12314 377
= 127 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12434 12440
imp 12441 89
imp 12429 12442
imp 12415 12443
imp 7568 12179
all 12445
spec 12446 127 2085
spec 12444 1 12447
spec 92 335 2085
mp 12411 12448 12449
mp 12078 12450 2085
mp 12295 12407 12451
mp 12058 12279 12452
intro 12453
mp 12061 12102 12454
intro 12455
mp 12101 2085 12456
intro 12457
gen 12458
mp 12080 12094 12459
intro 12460
dne 12461
intro 12462
mp 1356 2085 2085
intro 12464
intro 12465
mp 1358 2085 12466
intro 12467
dne 12468
mp 1356 12463 12469
intro 12470
mp 994 2085 2085
intro 12472
intro 12473
mp 1358 2085 12474
intro 12475
dne 12476
mp 994 12471 12477
intro 12478
mp 1359 2085 2085
intro 12480
intro 12481
mp 1361 2085 12482
intro 12483
dne 12484
mp 1359 12479 12485
intro 12486
mp 252 2085 2085
intro 12488
intro 12489
mp 1361 2085 12490
intro 12491
dne 12492
mp 252 12487 12493
intro 12494
mp 1362 12495 2085
mp 12064 2085 12496
intro 12497
gen 12498
mp 1364 2085 12499
intro 12500
dne 12501
mp 12057 2085 12502
intro 12503
gen 12504
mp 1367 2085 12505
intro 12506
dne 12507
intro 12508
gen 12509
gen 12510
mp 1413 12056 12511
intro 12512
= 5 51
= 17 51
= 336 12150
imp 12516 89
all 12517
imp 12518 89
+ 12155 127
= 112 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 12519 12525
imp 12526 89
= 7 12150
imp 12528 89
all 12529
imp 12530 89
+ 12155 5
= 112 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 12531 12537
imp 12538 89
imp 12539 3730
imp 12527 12540
s 8908
= 169 12542
imp 12543 89
all 12544
imp 12545 89
* 1 12542
+ 12547 17
= 127 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12546 12553
imp 12554 89
= 7 12542
imp 12556 89
all 12557
imp 12558 89
+ 12547 5
= 127 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12559 12565
imp 12566 89
imp 12567 104
imp 12555 12568
all 12569
= 375 685
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 683 12575
imp 12576 89
= 375 835
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
imp 834 12582
imp 12583 89
imp 12584 104
imp 12577 12585
all 12586
all 12587
all 12588
spec 848 5 2085
spec 12589 1 12590
spec 846 0 12591
spec 12570 17 12592
spec 12541 51 12593
mp 1329 12594 2085
mp 252 12595 2085
intro 12596
mp 1329 2085 2085
intro 12598
intro 12599
mp 1331 2085 12600
intro 12601
dne 12602
mp 1329 12597 12603
intro 12604
mp 443 2085 2085
intro 12606
intro 12607
mp 1331 2085 12608
intro 12609
dne 12610
mp 443 12605 12611
intro 12612
mp 1332 2085 2085
intro 12614
intro 12615
mp 1334 2085 12616
intro 12617
dne 12618
mp 1332 12613 12619
intro 12620
mp 1334 2085 12490
intro 12622
dne 12623
mp 252 12621 12624
intro 12625
mp 1335 12626 2085
mp 12515 2085 12627
intro 12628
gen 12629
mp 1337 2085 12630
intro 12631
dne 12632
mp 12514 2085 12633
intro 12634
gen 12635
mp 1340 2085 12636
intro 12637
dne 12638
intro 12639
gen 12640
mp 1344 12513 12641
intro 12642
imp 204 89
spec 780 1 2085
spec 779 5 12645
mp 12644 12646 2085
mp 186 2085 12647
intro 12648
dne 12649
intro 12650
gen 12651
gen 12652
mp 1317 12643 12653
intro 12654
imp 440 1231
= 2 17
imp 12657 89
all 12658
imp 12659 89
= 1233 234
imp 326 1291
imp 12662 89
imp 12663 89
imp 12661 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12660 12678
imp 12679 89
imp 12656 12680
imp 12681 89
* 55 51
= 12683 1
+ 0 5
= 12685 5
+ 0 17
= 12687 17
= 12683 5
= 374 0
imp 12690 89
all 12691
imp 12692 89
imp 12693 1231
= 2 112
imp 12695 89
all 12696
imp 12697 89
= 1233 375
imp 1070 1291
imp 12700 89
imp 12701 89
imp 12699 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12698 12716
imp 12717 89
imp 12694 12718
imp 12719 89
imp 12689 12720
imp 1402 12721
imp 455 12722
imp 1437 12723
imp 12688 12724
= 1233 112
imp 1284 3455
imp 403 12727
imp 1282 12728
imp 5999 12729
imp 12726 12730
all 12731
+ 0 127
= 12733 127
imp 3481 1231
imp 1503 1291
imp 12736 89
imp 12737 89
imp 3487 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 3486 12752
imp 12753 89
imp 12735 12754
imp 12755 89
imp 1284 12756
imp 6349 12757
imp 1282 12758
imp 1258 12759
imp 12734 12760
all 12761
all 12762
imp 3539 1231
imp 2125 1291
imp 12765 89
imp 12766 89
imp 3545 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 3544 12781
imp 12782 89
imp 12764 12783
imp 12784 89
imp 1284 12785
imp 403 12786
imp 1282 12787
imp 326 12788
imp 12661 12789
all 12790
all 12791
all 12792
= 1097 0
imp 12794 89
all 12795
imp 12796 89
imp 12797 1102
= 2 337
imp 12799 89
all 12800
imp 12801 89
= 1233 253
imp 1282 1190
imp 12804 89
imp 12805 89
imp 1147 12806
imp 12807 89
imp 12808 89
imp 12803 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12802 12823
imp 12824 89
imp 12798 12825
imp 12826 89
imp 1096 12827
imp 403 12828
imp 1282 12829
imp 1070 12830
imp 12699 12831
all 12832
all 12833
all 12834
all 12835
spec 6214 0 6215
spec 12836 51 12837
spec 12793 5 12838
spec 12763 1 12839
spec 12732 51 12840
spec 12725 1 12841
spec 3 5 2085
mp 12686 12842 12843
mp 987 12844 2085
mp 455 12845 2085
mp 987 12846 2085
* 238 51
= 12848 1
= 12848 52
refl 12683
law 12851
subst 12850 55 1 10754 12852
subst 12849 52 1 6231 12853
mp 12684 12847 12854
mp 12682 2085 12855
intro 12856
gen 12857
mp 1030 5927 12858
intro 12859
dne 12860
gen 12861
mp 1313 12655 12862
intro 12863
spec 181 375 2085
= 5199 5
imp 12866 89
all 12867
imp 12868 89
= 2541 5
imp 12870 89
all 12871
imp 12872 89
imp 12869 12873
imp 5197 12874
= 2740 17
imp 12876 89
all 12877
imp 12878 89
= 2740 5
imp 12880 89
all 12881
imp 12882 89
imp 108 12883
imp 12879 12884
all 12885
spec 125 376 2085
spec 12886 234 12887
spec 12875 375 12888
mp 1101 12889 2085
mp 1108 12890 11387
mp 6134 12865 12891
intro 12892
dne 12893
intro 12894
mp 1103 2085 12895
+ 298 375
= 12897 327
imp 6819 2235
imp 12899 89
imp 12900 89
imp 2810 12901
imp 12902 89
imp 12903 89
imp 2125 12904
imp 12905 89
imp 12906 89
imp 12898 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
spec 1208 112 2085
+ 337 234
= 12920 298
= 1097 1478
imp 12922 89
all 12923
imp 12924 89
+ 1483 337
= 17 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
imp 12933 89
imp 1475 12934
imp 12935 89
imp 12936 89
imp 252 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 9161 89
imp 6270 12946
imp 12947 89
imp 12948 89
imp 1538 12949
imp 12950 89
imp 12951 89
imp 12945 12952
imp 12953 89
imp 12954 89
imp 12921 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
spec 12916 17 2085
= 3949 337
= 2091 1513
imp 12966 89
all 12967
imp 12968 89
+ 1518 375
= 17 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 12969 12975
imp 12976 89
imp 12977 89
imp 1510 12978
imp 12979 89
imp 12980 89
imp 252 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 9153 89
imp 6349 12990
imp 12991 89
imp 12992 89
imp 1070 12993
imp 12994 89
imp 12995 89
imp 12989 12996
imp 12997 89
imp 12998 89
imp 12965 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
spec 12961 5 2085
spec 13002 1 2085
mp 1034 2085 2085
mp 1070 2085 2085
mp 1094 2085 2085
mp 1096 11728 2085
intro 13010
mp 1617 13009 13011
intro 13012
mp 1734 13008 13013
intro 13014
mp 1737 13007 13015
intro 13016
mp 1740 13006 13017
intro 13018
mp 13004 13005 13019
intro 13020
mp 12963 12964 13021
intro 13022
mp 12918 12919 13023
intro 13024
intro 13025
mp 1211 12896 13026
intro 13027
intro 13028
intro 13029
intro 13030
intro 13031
intro 13032
gen 13033
gen 13034
gen 13035
gen 13036
gen 13037
gen 13038
gen 13039
mp 1226 12864 13040
intro 13041
imp 1368 89
all 13043
imp 13044 89
imp 1031 13045
all 13046
imp 1341 89
all 13048
imp 13049 89
ind 1031
spec 13048 51 2085
mp 455 13052 2085
intro 13053
mp 13050 13051 13054
imp 7598 89
all 13056
imp 13057 89
spec 13056 58 2085
* 296 112
s 13060
+ 13061 1
= 13062 7573
imp 13063 89
all 13064
imp 13065 89
+ 7578 13060
= 17 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13066 13072
imp 13073 89
imp 13074 89
imp 7571 13075
imp 13076 89
imp 13077 89
imp 252 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 1402 13086
spec 1027 5 2085
spec 13087 1 13088
mp 987 13089 2085
mp 1025 13059 13090
intro 13091
mp 13058 2085 13092
intro 13093
gen 13094
mp 1030 2085 13095
intro 13096
dne 13097
intro 13098
gen 13099
mp 13047 13055 13100
mp 1032 13042 13101
intro 13102
* 296 127
s 13104
+ 13105 1
= 13106 7573
imp 13107 89
all 13108
imp 13109 89
+ 7578 13104
= 17 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13110 13116
imp 13117 89
imp 13118 89
imp 7571 13119
imp 13120 89
imp 13121 89
imp 252 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
* 376 234
s 13131
+ 13132 1
= 13133 11880
imp 13134 89
all 13135
imp 13136 89
+ 11885 13131
= 17 13138
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13137 13143
imp 13144 89
imp 13145 89
imp 11878 13146
imp 13147 89
imp 13148 89
imp 252 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
= 7 604
imp 13158 89
all 13159
imp 13160 89
* 1 604
+ 13162 5
= 375 13163
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 13161 13168
imp 13169 89
imp 13170 272
imp 11875 13171
all 13172
all 13173
imp 13174 89
imp 13145 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
all 13181
imp 749 272
imp 11950 13183
all 13184
all 13185
imp 13186 89
imp 11968 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
* 373 17
= 327 908
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 906 13201
imp 13202 89
imp 13203 272
imp 900 13204
all 13205
all 13206
imp 13207 89
imp 896 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
all 13216
all 13217
spec 931 5 2085
spec 13218 1 13219
spec 929 373 13220
spec 13195 13196 13221
* 338 375
s 13223
+ 13224 1
= 13225 11955
imp 13226 89
all 13227
imp 13228 89
+ 11960 13223
= 17 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13229 13235
imp 13236 89
imp 13237 89
imp 11953 13238
imp 13239 89
imp 13240 89
imp 252 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
* 299 337
s 13250
+ 13251 1
= 13252 2207
imp 13253 89
all 13254
imp 13255 89
+ 2212 13250
= 17 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
imp 13264 89
imp 2204 13265
imp 13266 89
imp 13267 89
imp 252 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
= 112 245
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 243 13281
imp 13282 89
= 234 284
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
imp 282 13288
imp 13289 89
imp 12087 13290
imp 11950 13291
all 13292
all 13293
= 112 13230
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13229 13299
imp 13300 89
imp 13301 89
imp 13294 13302
imp 13303 89
imp 13304 89
imp 13283 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
spec 13274 5 2085
spec 13308 1 2085
= 237 12542
imp 13313 89
all 13314
imp 13315 89
+ 12547 51
= 127 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13316 13322
imp 13323 89
= 456 376
imp 13325 89
all 13326
imp 13327 89
= 456 338
imp 13329 89
all 13330
imp 13331 89
* 51 127
s 13333
= 7 13334
imp 13335 89
all 13336
imp 13337 89
* 1 13334
+ 13339 5
= 234 13340
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 13338 13345
imp 13346 89
imp 13347 12539
imp 13332 13348
spec 13173 0 2085
spec 13349 51 13350
spec 460 234 2085
mp 13328 13351 13352
mp 13324 13353 2085
mp 252 2085 13354
= 5 337
imp 13356 89
* 276 234
s 13358
= 275 13359
imp 13360 89
all 13361
imp 13362 89
* 1 13359
+ 13364 273
= 375 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13363 13370
imp 13371 89
= 4926 299
imp 13373 89
all 13374
imp 13375 89
= 4181 1043
imp 13377 89
all 13378
imp 13379 89
* 4180 375
s 13381
= 7 13382
imp 13383 89
all 13384
imp 13385 89
* 1 13382
+ 13387 5
= 337 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13386 13393
imp 13394 89
* 4180 127
s 13396
= 7 13397
imp 13398 89
all 13399
imp 13400 89
* 1 13397
+ 13402 5
= 234 13403
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 13401 13408
imp 13409 89
imp 13395 13410
imp 13380 13411
imp 915 13170
imp 2201 13413
all 13414
spec 13415 6 2085
spec 13412 58 13416
= 4181 6
imp 13418 89
all 13419
imp 13420 89
imp 12252 13421
spec 175 6 2085
spec 13422 337 13423
mp 369 13424 2085
mp 13376 13417 13425
= 374 327
imp 13427 89
all 13428
imp 13429 89
* 373 375
s 13431
= 7 13432
imp 13433 89
all 13434
imp 13435 89
* 1 13432
+ 13437 5
= 337 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13436 13443
imp 13444 89
= 12203 13382
imp 13446 89
all 13447
imp 13448 89
+ 13387 11662
= 337 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13449 13455
imp 13456 89
imp 13445 13457
imp 13430 13458
* 276 337
s 13460
= 275 13461
imp 13462 89
all 13463
imp 13464 89
* 1 13461
+ 13466 273
= 298 13467
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 13465 13472
imp 13473 89
imp 915 13474
imp 257 13475
all 13476
spec 13477 5 2085
spec 13459 1 13478
mp 369 13479 2085
all 13415
imp 1917 948
all 13482
all 13483
= 374 1043
imp 13485 89
all 13486
imp 13487 89
imp 842 13445
imp 13488 13489
imp 13484 13490
* 168 327
s 13492
= 7 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 5
= 253 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
imp 13506 915
imp 1583 13507
all 13508
all 13509
imp 13170 915
imp 2201 13511
imp 13510 13512
all 13513
* 168 253
s 13515
= 7 13516
imp 13517 89
all 13518
imp 13519 89
* 1 13516
+ 13521 5
= 1035 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13520 13527
imp 13528 89
imp 13529 947
imp 734 13530
all 13531
all 13532
imp 749 947
imp 955 13534
imp 13533 13535
all 13536
all 13537
* 168 1035
s 13539
= 7 13540
imp 13541 89
all 13542
imp 13543 89
* 1 13540
+ 13545 5
= 1156 13546
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
imp 13544 13551
imp 13552 89
= 253 742
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 740 13558
imp 13559 89
imp 13553 13560
imp 734 13561
all 13562
all 13563
= 298 861
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 859 13569
imp 13570 89
imp 13571 13506
imp 955 13572
imp 13564 13573
all 13574
all 13575
all 13576
* 168 1156
s 13578
= 7 13579
imp 13580 89
all 13581
imp 13582 89
* 1 13579
+ 13584 5
= 1119 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13583 13590
imp 13591 89
imp 13592 749
imp 734 13593
all 13594
all 13595
imp 962 13529
imp 955 13597
imp 13596 13598
all 13599
all 13600
all 13601
all 13602
= 1148 940
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 938 13608
imp 13609 89
imp 13610 749
imp 734 13611
all 13612
all 13613
= 1156 742
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 740 13619
imp 13620 89
imp 962 13621
imp 955 13622
imp 13614 13623
all 13624
all 13625
all 13626
all 13627
all 13628
spec 971 234 2085
spec 13629 127 13630
spec 13603 112 13631
spec 13577 17 13632
spec 13538 338 13633
spec 13514 5 13634
spec 13491 1 13635
mp 13481 13636 2085
mp 11875 13637 2085
mp 272 13638 2085
mp 13170 13480 13639
mp 13372 13426 13640
intro 13641
= 25 298
imp 13643 89
all 13644
imp 13645 89
imp 3148 89
imp 13647 12252
imp 121 13648
spec 210 5 2085
spec 13649 337 13650
= 374 6
imp 13652 89
all 13653
imp 13654 89
imp 13655 121
spec 492 5 2085
spec 13656 337 13657
mp 11875 13658 2085
mp 13646 13651 13659
mp 13357 13660 2085
mp 369 13642 13661
mp 291 2085 13662
intro 13663
* 6 17
s 13665
+ 13666 1
s 6
* 13668 127
s 13669
= 13667 13670
imp 13671 89
all 13672
imp 13673 89
* 1 13670
+ 13675 13665
= 234 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13674 13681
imp 13682 89
subst 5492 5 337 2085 5753
+ 1045 1
* 1921 127
s 13686
= 13685 13687
imp 13688 89
all 13689
imp 13690 89
* 1 13687
+ 13692 1044
= 234 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13691 13698
imp 13699 89
= 7 7762
imp 13701 89
all 13702
imp 13703 89
* 1 7762
+ 13705 5
= 127 13706
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 13704 13711
imp 13712 89
= 1097 7762
imp 13714 89
all 13715
imp 13716 89
+ 13705 337
= 127 13718
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
imp 13717 13723
imp 13724 89
= 2541 7789
imp 13726 89
all 13727
imp 13728 89
* 1 7789
+ 13730 298
= 234 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13729 13736
imp 13737 89
= 7 7789
imp 13739 89
all 13740
imp 13741 89
+ 13730 5
= 234 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13742 13748
imp 13749 89
imp 13750 11471
imp 13738 13751
= 169 7816
imp 13753 89
all 13754
imp 13755 89
* 1 7816
+ 13757 17
= 375 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
= 7 7816
imp 13766 89
all 13767
imp 13768 89
+ 13757 5
= 375 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13769 13775
imp 13776 89
imp 13777 104
imp 13765 13778
all 13779
= 169 13432
imp 13781 89
all 13782
imp 13783 89
+ 13437 17
= 337 13785
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13784 13790
imp 13791 89
imp 13445 104
imp 13792 13793
all 13794
all 13795
= 298 685
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 683 13801
imp 13802 89
= 298 835
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 834 13808
imp 13809 89
imp 13810 104
imp 13803 13811
all 13812
all 13813
all 13814
spec 848 112 2085
spec 13815 17 13816
spec 13796 337 13817
spec 13780 375 13818
spec 13752 1 13819
* 299 234
s 13821
= 1097 13822
imp 13823 89
all 13824
imp 13825 89
* 1 13822
+ 13827 337
= 375 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 13826 13833
imp 13834 89
= 2541 299
imp 13836 89
all 13837
imp 13838 89
= 2740 1043
imp 13840 89
all 13841
imp 13842 89
* 1043 375
s 13844
= 7 13845
imp 13846 89
all 13847
imp 13848 89
* 1 13845
+ 13850 5
= 337 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13849 13856
imp 13857 89
imp 13858 13750
imp 13843 13859
spec 13415 337 2085
spec 13860 375 13861
spec 92 338 2085
mp 13839 13862 13863
mp 13835 13864 2085
mp 13725 13820 13865
= 169 648
imp 13867 89
all 13868
imp 13869 89
* 1 648
+ 13871 17
= 234 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13870 13877
imp 13878 89
subst 13879 5 337 2085 2085
mp 13713 13866 13880
subst 13700 375 1 13881 2085
subst 13683 337 5 13684 13882
mp 291 2085 13883
intro 13884
mp 13357 13664 13885
intro 13886
dne 13887
intro 13888
intro 13889
gen 13890
gen 13891
mp 11878 2085 13892
mp 13145 13893 2085
intro 13894
mp 13148 13355 13895
intro 13896
mp 13151 13312 13897
intro 13898
mp 13310 13311 13899
intro 13900
intro 13901
mp 13174 2085 2085
intro 13903
intro 13904
mp 13176 2085 13905
intro 13906
dne 13907
mp 13174 13902 13908
intro 13909
mp 13145 2085 2085
intro 13911
intro 13912
mp 13176 2085 13913
intro 13914
dne 13915
mp 13145 13910 13916
intro 13917
mp 13177 13918 2085
mp 13276 2085 13919
intro 13920
gen 13921
mp 13179 2085 13922
intro 13923
dne 13924
mp 13249 2085 13925
intro 13926
gen 13927
mp 13182 13222 13928
intro 13929
dne 13930
intro 13931
mp 896 2085 2085
intro 13933
intro 13934
mp 977 2085 13935
intro 13936
dne 13937
mp 896 13932 13938
intro 13939
mp 975 2085 2085
intro 13941
intro 13942
mp 977 2085 13943
intro 13944
dne 13945
mp 975 13940 13946
intro 13947
mp 978 2085 2085
intro 13949
intro 13950
mp 980 2085 13951
intro 13952
dne 13953
mp 978 13948 13954
intro 13955
mp 980 2085 12490
intro 13957
dne 13958
mp 252 13956 13959
intro 13960
mp 981 13961 2085
mp 13157 2085 13962
intro 13963
gen 13964
mp 983 2085 13965
intro 13966
dne 13967
mp 13130 2085 13968
intro 13969
gen 13970
mp 986 2085 13971
intro 13972
dne 13973
intro 13974
gen 13975
gen 13976
mp 1028 13103 13977
intro 13978
* 373 337
s 13980
= 7 13981
imp 13982 89
all 13983
imp 13984 89
* 1 13981
+ 13986 5
= 298 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13985 13992
imp 13993 89
imp 13994 89
all 13995
imp 947 89
all 13997
imp 13998 89
= 253 265
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 263 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
all 14009
spec 559 375 2085
spec 14010 234 14011
spec 13999 5 14012
= 169 13981
imp 14014 89
all 14015
imp 14016 89
+ 13986 17
= 298 14018
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 14017 14023
imp 14024 89
* 335 298
s 14026
= 7 14027
imp 14028 89
all 14029
imp 14030 89
* 1 14027
+ 14032 5
= 327 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14031 14038
imp 14039 89
* 335 375
s 14041
= 169 14042
imp 14043 89
all 14044
imp 14045 89
* 1 14042
+ 14047 17
= 337 14048
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 14046 14053
imp 14054 89
= 7 14042
imp 14056 89
all 14057
imp 14058 89
+ 14047 5
= 337 14060
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14059 14065
imp 14066 89
imp 14067 104
imp 14055 14068
* 296 337
s 14070
= 169 14071
imp 14072 89
all 14073
imp 14074 89
* 1 14071
+ 14076 17
= 298 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14075 14082
imp 14083 89
= 7 14071
imp 14085 89
all 14086
imp 14087 89
+ 14076 5
= 298 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14088 14094
imp 14095 89
imp 14096 104
imp 14084 14097
all 14098
* 373 298
s 14100
= 169 14101
imp 14102 89
all 14103
imp 14104 89
* 1 14101
+ 14106 17
= 327 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14105 14112
imp 14113 89
= 7 14101
imp 14115 89
all 14116
imp 14117 89
+ 14106 5
= 327 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14118 14124
imp 14125 89
imp 14126 104
imp 14114 14127
all 14128
all 14129
= 253 685
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 683 14135
imp 14136 89
= 253 835
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 834 14142
imp 14143 89
imp 14144 104
imp 14137 14145
all 14146
all 14147
all 14148
spec 848 234 2085
spec 14149 127 14150
spec 14130 17 14151
spec 14099 1 14152
spec 14069 5 14153
imp 14040 14067
imp 1577 14155
imp 900 13507
all 14157
spec 14158 17 2085
spec 14156 1 14159
mp 1911 14160 2085
mp 13994 14161 2085
mp 12202 14154 14162
mp 12378 14163 2085
subst 14040 1 5 14164 2085
mp 14025 2085 14165
intro 14166
gen 14167
mp 13996 14013 14168
intro 14169
dne 14170
intro 14171
intro 14172
intro 14173
gen 14174
gen 14175
gen 14176
gen 14177
gen 14178
gen 14179
gen 14180
mp 972 13979 14181
intro 14182
imp 587 508
imp 469 14184
all 14185
+ 234 17
+ 14187 1
= 14188 5
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14186 14193
imp 14194 89
imp 14195 89
imp 469 14196
imp 14197 89
imp 14198 89
all 14199
+ 1771 1
= 14201 5
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 511 14206
imp 14207 89
imp 14208 89
imp 469 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
spec 521 113 2085
spec 14214 5 14215
imp 947 272
imp 1372 14217
all 14218
all 14219
imp 14220 89
imp 1425 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 915 868
imp 900 14230
all 14231
all 14232
imp 14233 89
all 14234
= 2746 5
imp 14236 89
all 14237
imp 14238 89
imp 3630 508
imp 469 14240
all 14241
= 1104 5
imp 14243 89
all 14244
imp 14245 89
imp 947 868
imp 1372 14247
all 14248
all 14249
imp 14250 89
all 14251
imp 14252 89
imp 14246 14253
imp 14242 14254
imp 469 14255
imp 13506 868
imp 734 14257
all 14258
all 14259
imp 14260 89
all 14261
imp 14262 89
imp 12869 14263
imp 511 14264
imp 469 14265
all 14266
= 1035 742
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 740 14272
imp 14273 89
imp 14274 868
imp 734 14275
all 14276
all 14277
imp 14278 89
all 14279
imp 14280 89
imp 12248 14281
imp 511 14282
imp 469 14283
all 14284
all 14285
spec 881 127 2085
spec 14286 112 14287
spec 14267 17 14288
spec 14256 1 14289
mp 469 14290 2085
mp 14186 14291 2085
= 2746 14187
imp 14293 89
all 14294
imp 14295 89
= 1104 1771
imp 14297 89
all 14298
imp 14299 89
imp 14205 14246
imp 14300 14301
= 5199 17
imp 14303 89
all 14304
imp 14305 89
imp 108 12869
imp 14306 14307
all 14308
spec 125 127 2085
spec 14309 2186 14310
spec 14302 1 14311
= 2186 2186
spec 14294 5 2085
refl 2186
law 14315
mp 14313 14314 14316
intro 14317
mp 14296 14312 14318
mp 14192 14319 2085
mp 14239 14292 14320
imp 13506 272
imp 369 14322
all 14323
all 14324
imp 14325 89
imp 5987 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
= 336 13061
imp 14335 89
all 14336
imp 14337 89
* 1 13061
+ 14339 127
= 5 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14338 14345
imp 14346 89
= 127 13163
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 13161 14352
imp 14353 89
= 112 13163
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 13161 14359
imp 14360 89
imp 14354 14361
imp 1372 14362
all 14363
all 14364
imp 14365 89
imp 14347 14366
imp 14367 89
imp 14368 89
all 14369
imp 3630 639
imp 469 14371
all 14372
= 8 375
imp 14374 89
all 14375
imp 14376 89
imp 14377 720
imp 469 14378
all 14379
* 376 127
s 14381
= 169 14382
imp 14383 89
all 14384
imp 14385 89
* 1 14382
+ 14387 17
= 5 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14386 14393
imp 14394 89
= 234 742
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 740 14400
imp 14401 89
imp 14402 756
imp 369 14403
all 14404
all 14405
imp 14406 89
imp 14395 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 504 14412
imp 14380 14413
imp 716 14414
imp 504 591
imp 469 14416
all 14417
= 5 12371
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 12370 14423
imp 14424 89
= 375 908
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 906 14430
imp 14431 89
= 112 908
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 906 14437
imp 14438 89
imp 14432 14439
imp 734 14440
all 14441
all 14442
imp 14443 89
imp 14425 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 587 14449
imp 14418 14450
imp 583 14451
all 14452
spec 772 1 2085
spec 771 5 14454
spec 14453 112 14455
spec 14415 17 14456
mp 465 14457 2085
mp 14373 14458 2085
= 14201 17
imp 14460 89
all 14461
imp 14462 89
= 113 1771
imp 14464 89
all 14465
imp 14466 89
= 128 5154
imp 14468 89
all 14469
imp 14470 89
+ 5154 1
= 14472 5
imp 14473 89
all 14474
imp 14475 89
imp 14476 853
imp 14471 14477
= 2746 17
imp 14479 89
all 14480
imp 14481 89
imp 108 14239
imp 14482 14483
all 14484
spec 125 17 2085
spec 14485 14187 14486
spec 14478 5 14487
+ 17 234
= 14489 14187
spec 14465 234 2085
= 113 2188
spec 15 17 2085
spec 14492 234 14493
mp 14490 14491 14494
intro 14495
mp 14467 14488 14496
mp 14463 14497 2085
mp 117 14459 14498
= 2091 340
imp 14500 89
all 14501
imp 14502 89
+ 345 375
= 17 14504
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 14503 14509
imp 14510 89
imp 13529 272
imp 331 14512
all 14513
all 14514
imp 14515 89
imp 14511 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
spec 14522 1 2085
imp 947 14361
imp 1372 14526
all 14527
all 14528
imp 14529 89
imp 14347 14530
imp 14531 89
spec 14329 17 2085
mp 14347 2085 2085
= 234 13438
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 13436 14539
imp 14540 89
= 127 13438
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 13436 14546
imp 14547 89
imp 14541 14548
imp 4105 14549
= 234 908
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 906 14555
imp 14556 89
imp 14432 14557
imp 331 14558
all 14559
spec 14560 5 2085
spec 14550 1 14561
mp 1372 14562 2085
* 373 327
s 14564
= 7 14565
imp 14566 89
all 14567
imp 14568 89
* 1 14565
+ 14570 5
= 253 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14569 14576
imp 14577 89
imp 14578 14541
imp 4105 14579
imp 13529 14432
imp 331 14581
all 14582
spec 14583 5 2085
spec 14580 1 14584
mp 1372 14585 2085
mp 947 14586 2085
mp 14354 14563 14587
intro 14588
intro 14589
gen 14590
gen 14591
mp 14529 14534 14592
intro 14593
mp 14532 14533 14594
intro 14595
mp 14331 14525 14596
intro 14597
intro 14598
mp 14365 2085 2085
intro 14600
intro 14601
mp 14367 2085 14602
intro 14603
dne 14604
mp 14365 14599 14605
intro 14606
intro 14534
intro 14608
mp 14367 2085 14609
intro 14610
dne 14611
mp 14347 14607 14612
intro 14613
mp 14368 14614 2085
mp 14524 2085 14615
intro 14616
gen 14617
mp 14370 14499 14618
intro 14619
dne 14620
mp 14334 2085 14621
intro 14622
gen 14623
mp 14235 14321 14624
intro 14625
dne 14626
intro 14627
mp 14192 2085 2085
intro 14629
intro 14630
mp 14194 2085 14631
intro 14632
dne 14633
mp 14192 14628 14634
intro 14635
mp 14186 2085 2085
intro 14637
intro 14638
mp 14194 2085 14639
intro 14640
dne 14641
mp 14186 14636 14642
intro 14643
mp 14195 2085 2085
intro 14645
intro 14646
mp 14197 2085 14647
intro 14648
dne 14649
mp 14195 14644 14650
intro 14651
mp 469 2085 2085
intro 14653
intro 14654
mp 14197 2085 14655
intro 14656
dne 14657
mp 469 14652 14658
intro 14659
mp 14198 14660 2085
mp 14229 2085 14661
intro 14662
gen 14663
mp 14200 14216 14664
intro 14665
dne 14666
gen 14667
gen 14668
gen 14669
gen 14670
mp 932 14183 14671
intro 14672
= 169 127
imp 14674 89
all 14675
imp 14676 89
imp 915 14361
imp 14677 14678
all 14679
all 14680
imp 14681 89
all 14682
imp 14683 89
imp 504 14684
all 14685
spec 14685 5 2085
spec 92 5 2085
mp 5936 14687 14688
intro 14689
= 169 335
imp 14691 89
all 14692
imp 14693 89
imp 14694 14678
all 14695
all 14696
imp 14697 89
all 14698
imp 14699 89
imp 646 14700
imp 14685 14701
all 14702
imp 440 869
all 14704
all 14705
imp 14706 89
all 14707
imp 14708 89
imp 12660 14709
ind 14685
= 0 265
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 263 14716
imp 14717 89
imp 13170 14718
imp 440 14719
all 14720
all 14721
spec 14707 0 2085
spec 181 5 2085
imp 97 12252
imp 12693 14725
spec 12257 0 12258
spec 14726 5 14727
mp 440 14728 2085
spec 97 5 2085
mp 12660 14729 14730
mp 5931 14724 14731
intro 14732
dne 14733
intro 14734
intro 14735
gen 14736
gen 14737
mp 14722 14723 14738
intro 14739
intro 14740
mp 14710 14711 14741
mp 504 2085 2085
= 169 296
imp 14744 89
all 14745
imp 14746 89
imp 947 756
imp 14747 14748
all 14749
all 14750
imp 14751 89
all 14752
imp 14753 89
imp 13445 89
all 14755
imp 915 89
all 14757
imp 14758 89
= 327 265
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 263 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
all 14769
spec 559 234 2085
spec 14770 127 14771
spec 14759 5 14772
imp 13506 14439
imp 991 14774
all 14775
all 14776
imp 14777 89
all 14778
imp 14779 89
* 335 234
s 14781
= 169 14782
imp 14783 89
all 14784
imp 14785 89
* 1 14782
+ 14787 17
= 5 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14786 14793
imp 14794 89
imp 14557 14439
imp 900 14796
all 14797
all 14798
imp 14799 89
imp 14795 14800
imp 14801 89
imp 14802 89
all 14803
= 456 234
imp 14805 89
all 14806
imp 14807 89
= 59 375
imp 14809 89
all 14810
imp 14811 89
imp 3630 14812
imp 469 14813
all 14814
* 296 375
s 14816
= 169 14817
imp 14818 89
all 14819
imp 14820 89
* 1 14817
+ 14822 17
= 5 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 14821 14828
imp 14829 89
= 375 940
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
imp 938 14835
imp 14836 89
= 112 940
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 938 14842
imp 14843 89
imp 14837 14844
imp 1372 14845
all 14846
all 14847
imp 14848 89
imp 14830 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 3630 14854
imp 14815 14855
imp 14808 14856
= 456 375
imp 14858 89
all 14859
imp 14860 89
= 59 337
imp 14862 89
all 14863
imp 14864 89
imp 504 14865
imp 469 14866
all 14867
= 5 14018
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14017 14873
imp 14874 89
= 337 13499
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 13497 14880
imp 14881 89
= 112 13499
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 13497 14887
imp 14888 89
imp 14882 14889
imp 734 14890
all 14891
all 14892
imp 14893 89
imp 14875 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14377 14899
imp 14868 14900
imp 14861 14901
all 14902
= 298 742
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
imp 740 14908
imp 14909 89
imp 14910 756
imp 734 14911
all 14912
all 14913
imp 14914 89
imp 730 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 504 14920
imp 723 14921
imp 716 14922
all 14923
all 14924
spec 772 5 2085
spec 14925 112 14926
spec 14903 17 14927
spec 14857 1 14928
mp 583 14929 2085
imp 3096 14812
imp 469 14931
spec 14932 1 2085
mp 469 14933 2085
imp 14239 108
imp 4459 14935
spec 125 1 2085
spec 124 112 14937
spec 14936 234 14938
mp 587 14939 2085
mp 4706 14940 2085
mp 14377 14934 14941
intro 14942
intro 14943
gen 14944
mp 594 14930 14945
= 5199 127
imp 14947 89
all 14948
imp 14949 89
imp 12248 108
imp 13646 14951
spec 124 375 14937
spec 14952 112 14953
* 335 337
s 14955
= 7 14956
imp 14957 89
all 14958
imp 14959 89
* 1 14956
+ 14961 5
= 298 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14960 14967
imp 14968 89
= 8 298
imp 14970 89
all 14971
imp 14972 89
imp 14969 14973
= 8 327
imp 14975 89
all 14976
imp 14977 89
imp 947 14978
all 14979
= 8 253
imp 14981 89
all 14982
imp 14983 89
imp 14006 14984
all 14985
all 14986
spec 777 375 2085
spec 14987 234 14988
spec 14980 17 14989
spec 14974 1 14990
mp 13445 14991 2085
mp 3096 14954 14992
mp 14950 14993 2085
mp 587 14946 14994
imp 13529 14844
imp 7568 14996
all 14997
all 14998
imp 14999 89
all 15000
imp 15001 89
spec 15000 1 2085
= 5 234
imp 15004 89
= 375 14119
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 14118 15010
imp 15011 89
= 127 14119
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 14118 15017
imp 15018 89
imp 15012 15019
imp 2442 15020
= 234 13499
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 13497 15026
imp 15027 89
imp 14882 15028
imp 369 15029
all 15030
spec 15031 5 2085
spec 15021 1 15032
mp 900 15033 2085
* 373 253
s 15035
= 7 15036
imp 15037 89
all 15038
imp 15039 89
* 1 15036
+ 15041 5
= 1035 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15040 15047
imp 15048 89
imp 15049 15012
imp 2442 15050
imp 13553 14882
imp 369 15052
all 15053
spec 15054 5 2085
spec 15051 1 15055
mp 900 15056 2085
mp 13506 15057 2085
mp 14557 15034 15058
intro 15059
spec 13649 234 13650
spec 13656 234 13657
mp 991 15062 2085
mp 2100 15061 15063
mp 15005 15064 2085
mp 900 15060 15065
mp 14439 2085 15066
intro 15067
* 6 298
s 15069
= 169 15070
imp 15071 89
all 15072
imp 15073 89
* 1 15070
+ 15075 17
= 127 15076
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15074 15081
imp 15082 89
subst 5492 5 234 2085 5753
* 376 327
s 15085
= 7 15086
imp 15087 89
all 15088
imp 15089 89
* 1 15086
+ 15091 5
= 253 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15090 15097
imp 15098 89
* 338 298
s 15100
= 7 15101
imp 15102 89
all 15103
imp 15104 89
* 1 15101
+ 15106 5
= 127 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15105 15112
imp 15113 89
= 336 15086
imp 15115 89
all 15116
imp 15117 89
+ 15091 127
= 253 15119
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 15118 15124
imp 15125 89
* 338 253
s 15127
= 297 15128
imp 15129 89
all 15130
imp 15131 89
* 1 15128
+ 15133 234
= 1035 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 15132 15139
imp 15140 89
= 7 15128
imp 15142 89
all 15143
imp 15144 89
+ 15133 5
= 1035 15146
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 15145 15151
imp 15152 89
imp 15153 6388
imp 15141 15154
* 299 1035
s 15156
= 169 15157
imp 15158 89
all 15159
imp 15160 89
* 1 15157
+ 15162 17
= 1156 15163
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 15161 15168
imp 15169 89
= 7 15157
imp 15171 89
all 15172
imp 15173 89
+ 15162 5
= 1156 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
imp 15182 104
imp 15170 15183
all 15184
* 373 1156
s 15186
= 169 15187
imp 15188 89
all 15189
imp 15190 89
* 1 15187
+ 15192 17
= 1119 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15191 15198
imp 15199 89
= 7 15187
imp 15201 89
all 15202
imp 15203 89
+ 15192 5
= 1119 15205
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 15204 15210
imp 15211 89
imp 15212 104
imp 15200 15213
all 15214
all 15215
= 1148 685
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 683 15221
imp 15222 89
= 1148 835
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 834 15228
imp 15229 89
imp 15230 104
imp 15223 15231
all 15232
all 15233
all 15234
spec 848 327 2085
spec 15235 298 15236
spec 15216 234 15237
spec 15185 112 15238
spec 15155 1 15239
mp 15126 15240 2085
mp 15099 15241 2085
subst 15114 112 1 15242 2085
intro 15243
* 6 253
s 15245
= 169 15246
imp 15247 89
all 15248
imp 15249 89
* 1 15246
+ 15251 17
= 1035 15252
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 15250 15257
imp 15258 89
subst 11511 234 5 15084 11572
subst 15259 5 234 15260 2085
mp 15099 15244 15261
subst 15083 234 5 15084 15262
mp 14439 2085 15263
intro 15264
mp 15005 15068 15265
intro 15266
dne 15267
intro 15268
intro 15269
gen 15270
gen 15271
mp 14777 15003 15272
intro 15273
intro 15274
mp 14799 2085 2085
intro 15276
intro 15277
mp 14801 2085 15278
intro 15279
dne 15280
mp 14799 15275 15281
intro 15282
mp 14795 2085 2085
intro 15284
intro 15285
mp 14801 2085 15286
intro 15287
dne 15288
mp 14795 15283 15289
intro 15290
mp 14802 15291 2085
mp 15002 2085 15292
intro 15293
gen 15294
mp 14804 14995 15295
intro 15296
dne 15297
mp 14780 2085 15298
intro 15299
gen 15300
mp 14756 14773 15301
intro 15302
dne 15303
mp 14754 2085 15304
intro 15305
gen 15306
mp 14683 14743 15307
intro 15308
dne 15309
intro 15310
= 25 168
imp 15312 89
all 15313
imp 15314 89
imp 186 108
imp 15315 15316
spec 124 193 14937
spec 15317 17 15318
spec 102 1 2085
mp 102 15319 15320
mp 646 15321 2085
mp 504 15311 15322
intro 15323
intro 15324
gen 15325
mp 14703 14742 15326
mp 14686 14690 15327
intro 15328
intro 15329
intro 15330
gen 15331
gen 15332
gen 15333
gen 15334
mp 882 14673 15335
intro 15336
+ 693 5
= 15338 234
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 834 15343
imp 15344 89
+ 693 17
= 15346 234
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 683 15351
imp 15352 89
= 374 14782
imp 15354 89
all 15355
imp 15356 89
* 14782 1
+ 15358 112
= 15359 375
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 15357 15364
imp 15365 89
= 7 14782
imp 15367 89
all 15368
imp 15369 89
+ 15358 5
= 15371 375
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 15370 15376
imp 15377 89
imp 15378 3148
imp 15366 15379
* 14817 1
+ 15381 17
= 15382 337
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 14821 15387
imp 15388 89
= 7 14817
imp 15390 89
all 15391
imp 15392 89
+ 15381 5
= 15394 337
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 15393 15399
imp 15400 89
imp 15401 104
imp 15389 15402
all 15403
= 805 298
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
imp 804 15409
imp 15410 89
= 528 298
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
imp 526 15416
imp 15417 89
imp 15418 104
imp 15411 15419
all 15420
all 15421
spec 824 127 2085
spec 15422 258 15423
spec 15404 5 15424
spec 15380 1 15425
+ 14787 5
= 375 15427
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
imp 15370 15432
imp 15433 89
imp 15434 15378
* 736 1
+ 15436 5
= 15437 337
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 740 15442
imp 15443 89
imp 749 15444
all 15445
= 298 265
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 263 15451
imp 15452 89
= 542 298
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 263 15458
imp 15459 89
imp 15453 15460
all 15461
all 15462
spec 829 127 2085
spec 15463 112 15464
spec 15446 17 15465
spec 15435 5 15466
mp 692 15467 2085
mp 15353 15426 15468
spec 15435 1 15466
mp 842 15470 2085
mp 15345 15469 15471
intro 15472
intro 15473
gen 15474
gen 15475
gen 15476
gen 15477
gen 15478
mp 849 15337 15479
intro 15480
mp 263 2085 2085
intro 15482
intro 15483
mp 271 2085 15484
intro 15485
dne 15486
mp 263 2085 15487
mp 269 2085 2085
intro 15489
intro 15490
mp 271 2085 15491
intro 15492
dne 15493
spec 15348 1 2085
* 651 5
+ 15496 17
= 15497 1
subst 11576 127 265 2085 11714
= 15497 42
= 693 684
spec 66 259 2085
spec 15501 1 15502
refl 542
law 15504
subst 15500 541 264 15503 15505
subst 15498 265 127 15499 15506
mp 543 15495 15507
intro 15508
mp 15350 2085 15509
intro 15510
gen 15511
mp 268 15494 15512
intro 15513
dne 15514
mp 546 15488 15515
intro 15516
intro 15517
gen 15518
gen 15519
gen 15520
gen 15521
mp 830 15481 15522
intro 15523
imp 791 89
all 15525
+ 786 17
= 787 15527
= 3127 2188
imp 15529 6274
spec 11698 17 11699
spec 15530 786 15531
+ 8880 127
= 15533 1
+ 7756 112
+ 8880 112
= 15535 15536
imp 504 3148
imp 121 15538
spec 214 5 2085
spec 15539 1 15540
= 374 296
imp 15542 89
all 15543
imp 15544 89
+ 1376 112
= 15546 375
+ 7756 127
= 15548 375
imp 15549 204
imp 15547 15550
imp 4771 15551
+ 377 127
= 15553 337
+ 9282 234
= 15555 337
imp 15556 204
imp 15554 15557
imp 4869 15558
all 15559
= 2091 299
imp 15561 89
all 15562
imp 15563 89
+ 339 234
= 15565 298
+ 9122 17
= 15567 298
imp 15568 204
imp 15566 15569
imp 15564 15570
all 15571
all 15572
+ 300 112
= 15574 327
* 299 1
+ 15576 17
= 15577 327
imp 15578 204
imp 15575 15579
imp 5423 15580
all 15581
all 15582
all 15583
= 787 253
= 790 253
imp 15586 204
imp 15585 15587
imp 785 15588
all 15589
all 15590
all 15591
all 15592
spec 799 234 2085
spec 15593 127 15594
spec 15584 17 15595
spec 15573 112 15596
spec 15560 1 15597
spec 15552 5 15598
mp 15545 15599 2085
mp 791 15600 2085
mp 788 15601 2085
mp 108 15541 15602
= 15533 375
= 15535 375
imp 15605 504
imp 15604 15606
imp 3682 15607
+ 377 234
= 15609 337
+ 9282 127
= 15611 337
imp 15612 204
imp 15610 15613
imp 3741 15614
all 15615
+ 339 375
= 15617 298
imp 15618 15569
imp 5321 15619
all 15620
all 15621
spec 15584 112 15595
spec 15622 17 15623
spec 15616 5 15624
spec 15608 1 15625
mp 785 15626 2085
mp 788 15627 2085
mp 791 15628 2085
mp 204 15603 15629
subst 5492 5 1 15630 5753
subst 3152 1 5 15631 3423
refl 15527
law 15633
subst 15537 5 1 15632 15634
= 1 15546
refl 790
law 15637
subst 15636 790 234 2085 15638
subst 11560 790 15527 15635 15639
subst 15534 234 15527 15640 2085
mp 15528 15532 15641
mp 5030 2085 15642
intro 15643
gen 15644
mp 15526 2085 15645
intro 15646
dne 15647
mp 37 2085 15648
intro 15649
gen 15650
mp 808 2085 15651
intro 15652
dne 15653
intro 15654
mp 816 2085 2085
intro 15656
intro 15657
mp 818 2085 15658
intro 15659
dne 15660
mp 816 15655 15661
intro 15662
mp 526 2085 2085
intro 15664
intro 15665
mp 818 2085 15666
intro 15667
dne 15668
mp 526 15663 15669
intro 15670
mp 819 15671 2085
intro 15672
mp 809 2085 2085
intro 15674
intro 15675
mp 811 2085 15676
intro 15677
dne 15678
mp 809 15673 15679
intro 15680
mp 804 2085 2085
intro 15682
intro 15683
mp 811 2085 15684
intro 15685
dne 15686
mp 804 15681 15687
intro 15688
mp 812 15689 2085
intro 15690
intro 15691
gen 15692
gen 15693
gen 15694
gen 15695
mp 825 15524 15696
intro 15697
s 15533
+ 15699 1
= 15700 15533
imp 15701 89
all 15702
imp 15703 89
spec 181 787 2085
+ 15546 1
= 15706 15533
imp 15707 89
all 15708
imp 15709 89
= 15700 15546
imp 15711 89
all 15712
imp 15713 89
+ 8883 234
s 15715
+ 15716 1
+ 8879 127
= 15717 15718
imp 15719 89
all 15720
imp 15721 89
+ 15718 1
= 15723 5
imp 15724 89
all 15725
imp 15726 89
= 15717 5
imp 15728 89
all 15729
imp 15730 89
imp 15727 15731
imp 15722 15732
* 338 127
+ 15734 375
s 15735
+ 15736 1
= 15737 17
imp 15738 89
all 15739
imp 15740 89
= 15737 5
imp 15742 89
all 15743
imp 15744 89
imp 108 15745
imp 15741 15746
all 15747
s 787
spec 125 15749 2085
spec 15748 790 15750
spec 15733 787 15751
+ 8880 296
+ 15753 1
= 15754 15546
imp 15755 89
all 15756
imp 15757 89
= 15700 15753
imp 15759 89
all 15760
imp 15761 89
+ 8883 376
= 15717 15763
imp 15764 89
all 15765
imp 15766 89
+ 15763 1
= 15768 5
imp 15769 89
all 15770
imp 15771 89
imp 15772 15731
imp 15767 15773
+ 786 335
spec 15748 15775 15750
spec 15774 790 15776
+ 8880 335
+ 15778 1
= 15779 15753
imp 15780 89
all 15781
imp 15782 89
= 15700 15778
imp 15784 89
all 15785
imp 15786 89
+ 8883 296
= 15717 15788
imp 15789 89
all 15790
imp 15791 89
+ 15788 1
= 15793 5
imp 15794 89
all 15795
imp 15796 89
imp 15797 15731
imp 15792 15798
+ 786 373
spec 15748 15800 15750
spec 15799 15775 15801
= 15749 15800
= 15699 1
imp 15804 15731
spec 110 15749 2085
spec 15805 15800 15806
= 1 15778
addS 786 112
law 15809
refl 15800
law 15811
subst 15808 15800 15749 15810 15812
mp 15803 15807 15813
mp 15787 15802 15814
+ 8880 1
= 15816 8880
imp 15817 89
all 15818
imp 15819 89
+ 8883 1
= 15821 8883
imp 15822 89
all 15823
imp 15824 89
+ 8883 5
= 15793 15826
imp 15827 89
all 15828
imp 15829 89
imp 3625 15830
imp 15825 15831
+ 15734 1
= 15833 15734
imp 15834 89
all 15835
imp 15836 89
+ 15734 17
+ 15838 1
+ 15734 5
= 15839 15840
imp 15841 89
all 15842
imp 15843 89
imp 108 15844
imp 15837 15845
all 15846
+ 13821 1
= 15848 112
imp 15849 89
all 15850
imp 15851 89
+ 13821 17
+ 15853 1
= 15854 135
imp 15855 89
all 15856
imp 15857 89
imp 108 15858
imp 15852 15859
all 15860
all 15861
spec 144 786 2085
spec 15862 786 15863
spec 15847 373 15864
spec 15832 335 15865
spec 92 786 2085
mp 15820 15866 15867
mp 785 15868 2085
mp 15783 15815 15869
mp 15762 15777 15870
+ 1376 1
= 15872 15546
imp 15873 89
all 15874
imp 15875 89
= 15754 1376
imp 15877 89
all 15878
imp 15879 89
= 15768 8879
imp 15881 89
all 15882
imp 15883 89
+ 8879 1
= 15885 5
imp 15886 89
all 15887
imp 15888 89
imp 15889 15772
imp 15884 15890
+ 15734 338
+ 15892 1
= 15893 17
imp 15894 89
all 15895
imp 15896 89
= 15893 5
imp 15898 89
all 15899
imp 15900 89
imp 108 15901
imp 15897 15902
all 15903
spec 125 15775 2085
spec 15904 789 15905
spec 15891 790 15906
* 296 168
+ 15908 1
= 15909 1376
imp 15910 89
all 15911
imp 15912 89
= 15754 15908
imp 15914 89
all 15915
imp 15916 89
* 376 373
= 15768 15918
imp 15919 89
all 15920
imp 15921 89
+ 15918 1
= 15923 5
imp 15924 89
all 15925
imp 15926 89
imp 15927 15772
imp 15922 15928
* 335 6
spec 15904 15930 15905
spec 15929 789 15931
= 15775 15930
= 15753 1
imp 15934 15772
spec 110 15775 2085
spec 15935 15930 15936
= 1 15908
mulS 335 5
law 15939
refl 15930
law 15941
subst 15938 15930 15775 15940 15942
mp 15933 15937 15943
mp 15917 15932 15944
= 15923 377
imp 15946 89
all 15947
imp 15948 89
imp 12252 15949
imp 12415 15950
= 1097 338
imp 15952 89
all 15953
imp 15954 89
+ 7759 1
= 15956 339
imp 15957 89
all 15958
imp 15959 89
imp 108 15960
imp 15955 15961
all 15962
* 299 17
+ 15964 1
= 15965 148
imp 15966 89
all 15967
imp 15968 89
imp 108 15969
imp 4069 15970
all 15971
all 15972
spec 157 335 2085
spec 15973 335 15974
spec 15963 6 15975
spec 15951 1 15976
mp 12411 15977 12449
mp 186 15978 2085
mp 15913 15945 15979
mp 15880 15907 15980
= 790 790
spec 15874 17 2085
mp 15982 15983 15638
intro 15984
mp 15876 15981 15985
mp 15758 15871 15986
mp 15714 15752 15987
= 790 787
= 15546 1
imp 15990 15727
spec 110 790 2085
spec 15991 787 15992
= 1 15533
refl 787
law 15995
subst 15994 787 234 2085 15996
subst 15990 234 787 15997 2085
mp 15989 15993 15998
mp 15710 15988 15999
mp 15704 15705 16000
intro 16001
mp 186 16002 12647
intro 16003
dne 16004
intro 16005
intro 16006
intro 16007
gen 16008
gen 16009
gen 16010
gen 16011
gen 16012
gen 16013
mp 800 15698 16014
intro 16015
imp 3152 89
spec 210 1 2085
spec 209 5 16018
imp 512 504
spec 206 5 2085
spec 16020 1 16021
mp 200 16022 2085
mp 204 16019 16023
subst 3152 1 5 2085 3423
mp 104 3151 16025
mp 108 2085 16026
intro 16027
mp 16017 16024 16028
intro 16029
gen 16030
gen 16031
mp 781 16016 16032
intro 16033
+ 5 264
= 16035 127
spec 4457 264 2085
* 5 651
+ 17 16038
= 16039 1
= 25 42
spec 15 5 2085
spec 16041 264 16042
subst 16040 265 127 15499 16043
mp 16036 16037 16044
intro 16045
mp 4459 2085 16046
intro 16047
gen 16048
mp 268 15494 16049
intro 16050
dne 16051
intro 16052
gen 16053
gen 16054
gen 16055
gen 16056
mp 778 16034 16057
intro 16058
* 6 234
s 16060
* 16061 1
* 14782 17
s 16063
= 16062 16064
imp 16065 89
all 16066
imp 16067 89
imp 5724 16068
all 16069
imp 16070 89
all 16071
imp 204 591
imp 469 16073
all 16074
* 6 375
s 16076
* 16077 1
* 13432 17
s 16079
= 16078 16080
imp 16081 89
all 16082
imp 16083 89
imp 646 16084
all 16085
imp 16086 89
all 16087
imp 16088 89
imp 16075 16089
imp 583 16090
spec 665 17 2085
spec 16091 5 16092
mp 716 16093 2085
mp 723 16094 2085
+ 14787 112
= 5 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 15357 16101
imp 16102 89
imp 915 14439
imp 900 16104
all 16105
all 16106
imp 16107 89
imp 16103 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
s 15496
* 650 234
+ 16115 17
* 16114 16116
+ 234 16117
= 16118 685
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 683 16123
imp 16124 89
* 14817 112
s 16126
* 14816 337
+ 16128 127
* 16127 16129
+ 337 16130
= 16131 742
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 740 16136
imp 16137 89
imp 749 16138
imp 734 16139
all 16140
all 16141
imp 16142 89
imp 16125 16143
imp 16144 89
s 541
* 258 127
+ 16147 5
* 16146 16148
+ 127 16149
spec 16111 16150 2085
= 25 650
imp 16152 89
all 16153
imp 16154 89
imp 121 13655
spec 175 5 2085
spec 16156 258 16157
= 128 650
imp 16159 89
all 16160
imp 16161 89
imp 14239 121
imp 4675 16163
= 128 17
imp 16165 89
all 16166
imp 16167 89
imp 108 853
imp 16168 16169
all 16170
spec 125 5 2085
spec 16171 112 16172
spec 16164 258 16173
mp 4426 16174 2085
+ 13333 1
= 16176 650
imp 16177 89
all 16178
imp 16179 89
= 128 13333
imp 16181 89
all 16182
imp 16183 89
* 51 234
= 2746 16185
imp 16186 89
all 16187
imp 16188 89
+ 16185 1
= 16190 5
imp 16191 89
all 16192
imp 16193 89
imp 16194 14239
imp 16189 16195
= 1104 17
imp 16197 89
all 16198
imp 16199 89
imp 108 14246
imp 16200 16201
all 16202
spec 125 112 2085
spec 16203 8908 16204
spec 16196 258 16205
= 112 8908
imp 6388 14239
spec 110 112 2085
spec 16208 8908 16209
= 1 13333
spec 56 112 2085
refl 8908
law 16213
subst 16211 8908 112 16212 16214
mp 16207 16210 16215
mp 16184 16206 16216
= 16190 786
imp 16218 89
all 16219
imp 16220 89
imp 14239 16221
imp 7618 16222
= 456 296
imp 16224 89
all 16225
imp 16226 89
+ 8905 1
= 16228 1376
imp 16229 89
all 16230
imp 16231 89
imp 108 16232
imp 16227 16233
all 16234
= 16228 148
imp 16236 89
all 16237
imp 16238 89
imp 108 16239
imp 716 16240
all 16241
all 16242
spec 157 51 2085
spec 16243 168 16244
spec 16235 112 16245
spec 16223 112 16246
mp 7614 16247 7627
spec 92 112 2085
mp 5557 16248 16249
mp 16180 16217 16250
mp 16162 16175 16251
mp 16155 16158 16252
mp 683 2085 16253
* 1 16148
+ 16255 127
* 16256 259
+ 16257 5
= 16150 16258
spec 16120 16256 2085
s 693
* 16261 16116
+ 234 16262
* 1 16116
+ 16264 234
* 16265 651
+ 16266 17
= 16263 16267
s 15358
* 14781 375
+ 16270 5
* 16269 16271
+ 375 16272
* 1 16271
+ 16274 375
* 16275 14782
+ 16276 5
= 16273 16277
all 16278
s 15381
* 14816 17
+ 16281 5
* 16280 16282
+ 17 16283
* 1 16282
+ 16285 17
* 16286 14817
+ 16287 5
= 16284 16288
all 16289
all 16290
spec 678 258 2085
spec 16291 127 16292
spec 16279 5 16293
spec 16268 1 16294
mp 16259 16260 16295
intro 16296
mp 16122 16254 16297
intro 16298
mp 16125 2085 16299
= 15436 16130
imp 16301 89
all 16302
imp 16303 89
* 13981 1
= 16305 5
imp 16306 89
all 16307
imp 16308 89
+ 298 5
= 16310 14018
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
imp 14017 16315
imp 16316 89
imp 16309 16317
imp 14025 16318
+ 16270 112
* 16064 16320
= 169 14027
imp 16322 89
all 16323
imp 16324 89
+ 14032 17
= 327 16326
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 16325 16331
imp 16332 89
* 14027 1
= 16334 5
imp 16335 89
all 16336
imp 16337 89
+ 327 5
= 16339 16326
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
imp 16325 16344
imp 16345 89
imp 16338 16346
imp 16333 16347
all 16348
= 169 14565
imp 16350 89
all 16351
imp 16352 89
+ 14570 17
= 253 16354
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 16353 16359
imp 16360 89
* 14565 1
= 16362 5
imp 16363 89
all 16364
imp 16365 89
+ 253 5
= 16367 16354
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16353 16372
imp 16373 89
imp 16366 16374
imp 16361 16375
all 16376
all 16377
= 1035 685
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 683 16383
imp 16384 89
+ 1035 5
= 16386 685
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 683 16391
imp 16392 89
imp 697 16393
imp 16385 16394
all 16395
all 16396
all 16397
spec 711 375 2085
spec 16398 234 16399
spec 16378 5 16400
spec 16349 1 16401
spec 16319 16321 16402
mp 749 16403 2085
= 15436 16127
imp 16405 89
all 16406
imp 16407 89
* 376 337
s 16409
* 16410 127
s 16411
= 16305 16412
imp 16413 89
all 16414
imp 16415 89
* 16412 5
= 16305 16417
imp 16418 89
all 16419
imp 16420 89
imp 16416 16421
= 16334 17
imp 16423 89
all 16424
imp 16425 89
= 16334 69
imp 16427 89
all 16428
imp 16429 89
imp 16426 16430
all 16431
spec 489 16061 2085
spec 16432 16064 16433
spec 16422 16320 16434
= 7 375
imp 16436 89
all 16437
imp 16438 89
* 6 337
s 16440
* 16441 1
= 16442 16412
imp 16443 89
all 16444
imp 16445 89
imp 16439 16446
spec 16447 5 2085
mp 734 16448 2085
mp 16408 16435 16449
mp 16304 16404 16450
intro 16451
intro 16452
gen 16453
gen 16454
mp 16142 16300 16455
intro 16456
mp 16145 16151 16457
intro 16458
mp 16113 2085 16459
intro 16460
gen 16461
mp 16072 16095 16462
intro 16463
dne 16464
intro 16465
intro 16466
intro 16467
gen 16468
gen 16469
gen 16470
gen 16471
mp 773 16059 16472
intro 16473
mp 683 2085 2085
intro 16475
intro 16476
mp 691 2085 16477
intro 16478
dne 16479
mp 683 2085 16480
mp 689 2085 2085
intro 16482
intro 16483
mp 691 2085 16484
intro 16485
dne 16486
+ 375 17
= 16488 16096
imp 16489 89
all 16490
imp 16491 89
= 15358 17
imp 16493 89
all 16494
+ 14822 127
= 1467 16496
imp 16497 89
all 16498
imp 16499 89
* 8 14782
+ 16501 112
= 16488 16502
spec 16498 8 2085
* 18 14817
+ 16505 127
= 2188 16506
* 5 14782
+ 16508 112
subst 11398 375 16509 2085 11507
* 17 14817
+ 16511 127
+ 16512 1
= 16513 16506
* 14817 5
= 1 16515
refl 15358
law 16517
subst 16516 15358 17 2085 16518
subst 2189 17 15358 16519 3125
+ 16512 16515
= 16521 1
* 1 9551
+ 6414 112
+ 9552 16524
+ 5 16525
+ 10080 16526
+ 16523 16527
+ 1 16528
= 1 16506
= 16506 1
+ 9552 6414
+ 5 16532
+ 10080 16533
+ 16523 16534
+ 1 16535
+ 16536 112
+ 9572 6416
+ 17 16538
+ 7443 16539
+ 10788 16540
+ 5 16541
+ 16542 127
= 16543 1
+ 16535 112
+ 1 16545
+ 16541 127
+ 5 16547
= 16548 8
= 16547 1
+ 16534 112
+ 16523 16551
+ 16540 127
+ 10788 16553
+ 10788 1
= 16554 16555
= 16553 1
+ 16533 112
+ 10080 16558
+ 16539 127
+ 7443 16560
+ 7443 1
= 16561 16562
= 16560 1
+ 16532 112
+ 5 16565
+ 16538 127
+ 17 16567
= 16568 25
+ 16538 1
+ 6416 1
+ 9572 16571
= 16570 16572
+ 9709 5
+ 16574 1
+ 9709 8
= 16575 16576
all 16577
spec 23 9552 2085
spec 16578 6414 16579
spec 16573 112 16580
refl 16566
law 16582
subst 16569 16565 16525 16581 16583
+ 16539 1
+ 17 16570
= 16585 16586
+ 112 8
= 159 16588
all 16589
spec 23 5 2085
spec 16590 16532 16591
spec 16587 112 16592
subst 16564 16566 16526 16584 16593
refl 16559
law 16595
subst 16563 16558 16526 16594 16596
+ 16540 1
+ 7443 16585
= 16598 16599
+ 7445 5
+ 16601 1
+ 7445 8
= 16602 16603
all 16604
spec 23 10080 2085
spec 16605 16533 16606
spec 16600 112 16607
subst 16557 16559 16527 16597 16608
refl 16552
law 16610
subst 16556 16551 16527 16609 16611
+ 16541 1
+ 10788 16598
= 16613 16614
+ 10795 5
+ 16616 1
+ 10795 8
= 16617 16618
all 16619
spec 23 16523 2085
spec 16620 16534 16621
spec 16615 112 16622
subst 16550 16552 16528 16612 16623
refl 16546
law 16625
subst 16549 16545 16528 16624 16626
+ 16542 1
+ 5 16613
= 16628 16629
spec 23 1 2085
spec 22 16535 16631
spec 16630 112 16632
subst 16544 16546 16529 16627 16633
= 16506 3127
= 16505 1
+ 9551 234
+ 51 16637
* 13 16638
+ 5 17
+ 9543 375
+ 51 16641
* 16640 16642
= 16643 1
+ 16523 10080
+ 1 16645
+ 16646 16533
+ 10788 7443
+ 5 16648
+ 16649 16539
= 16650 1
+ 16645 16533
+ 1 16652
+ 16648 16539
+ 5 16654
= 16655 8
+ 16648 1
+ 10788 16562
= 16657 16658
spec 16620 10080 16621
spec 16659 16533 16660
refl 16653
law 16662
subst 16656 16652 16535 16661 16663
+ 16649 1
+ 5 16657
= 16665 16666
spec 22 16645 16631
spec 16667 16533 16668
subst 16651 16653 16536 16664 16669
* 1 16638
* 5 16638
+ 16671 16672
* 5 16642
* 17 16642
+ 16674 16675
= 16676 1
+ 16646 16672
+ 16649 16675
= 16679 16665
= 16675 1
* 5 16637
+ 6228 16682
* 17 51
* 17 16641
+ 16684 16685
= 16686 1
+ 5 16682
+ 17 16685
= 16689 25
+ 9543 1
* 17 16691
+ 9572 70
= 16692 16693
spec 10736 9551 10737
spec 16694 234 16695
refl 16688
law 16697
subst 16690 16682 16532 16696 16698
+ 1 16685
= 16686 16700
spec 53 5 2085
refl 16683
law 16703
subst 16701 6228 5 16702 16704
subst 16687 16688 16533 16699 16705
* 17 456
+ 16684 70
= 16707 16708
spec 10736 51 10737
spec 16709 16637 16710
subst 16681 16683 16533 16706 16711
refl 16678
law 16713
subst 16680 16672 16533 16712 16714
+ 1 16675
= 16676 16716
= 16674 1
* 1 16637
+ 52 16719
* 5 16641
+ 6228 16721
= 16722 1
+ 1 16719
+ 5 16721
= 16725 8
* 5 16691
+ 10788 59
= 16727 16728
spec 74 1 2085
spec 73 9551 16730
spec 16729 234 16731
refl 16724
law 16733
subst 16726 16719 16645 16732 16734
+ 1 16721
= 16722 16736
refl 16720
law 16738
subst 16737 52 1 6231 16739
subst 16723 16724 16646 16735 16740
* 5 456
+ 6228 59
= 16742 16743
spec 73 51 16730
spec 16744 16637 16745
subst 16718 16720 16646 16741 16746
refl 16673
law 16748
subst 16717 16671 16646 16747 16749
subst 16677 16678 16647 16715 16750
* 16640 1
+ 59 70
= 16752 16753
spec 80 1 2085
spec 79 5 16755
spec 16754 16638 16756
subst 16644 16673 16647 16751 16757
subst 16644 16647 16536 16670 16758
* 13 14782
* 16640 14817
= 16761 16752
= 14817 1
+ 16637 51
+ 16641 51
= 16765 1
+ 9551 8678
+ 9543 456
+ 51 16691
= 16768 16769
+ 9574 8
+ 9574 1
+ 5 16772
= 16771 16773
all 16774
spec 34 9551 2085
spec 16775 51 16776
spec 16770 234 16777
+ 9551 8707
+ 9543 8573
= 16780 16691
refl 16779
law 16782
subst 16781 8707 8678 8710 16783
+ 16641 1
+ 9543 1104
= 16785 16786
+ 9574 5
+ 16788 1
= 16789 16771
all 16790
spec 23 9551 2085
spec 16791 234 16792
spec 16787 51 16793
subst 16766 16779 16767 16784 16794
subst 16766 16767 16638 16778 16795
s 16637
= 1 16765
+ 16637 0
s 16799
+ 16641 0
s 16801
= 16802 193
add0 16637
law 16804
refl 16800
law 16806
subst 16803 16799 16637 16805 16807
addS 16637 0
law 16809
subst 16766 16800 16797 16808 16810
refl 16764
law 16812
subst 16798 16764 16797 16811 16813
= 14817 193
= 14816 1
+ 51 127
* 16817 234
* 8678 375
= 16819 1
+ 234 9551
spec 8708 9551 8709
+ 16185 9551
* 51 375
+ 16824 9543
+ 1 9543
= 16825 16826
spec 56 234 2085
refl 16823
law 16829
subst 16827 16185 234 16828 16830
= 10743 10745
spec 8969 127 8970
spec 16832 234 16833
subst 16820 16823 16821 16831 16834
subst 16820 16821 16637 16822 16835
= 14816 6407
= 296 1
+ 127 51
spec 11197 51 11198
= 1 8707
= 8707 1
s 6055
= 8714 193
add0 127
law 16845
refl 16843
law 16847
subst 16844 6055 127 16846 16848
addS 127 0
law 16850
subst 16842 16843 335 16849 16851
refl 16839
law 16853
subst 16841 16839 335 16852 16854
subst 16838 16839 16817 16840 16855
refl 14781
law 16857
subst 16837 335 16817 16856 16858
subst 16816 16818 16637 16836 16859
refl 14782
law 16861
subst 16815 14781 16637 16860 16862
subst 16763 16797 16764 16814 16863
subst 16763 16764 16638 16796 16864
refl 16760
law 16866
subst 16762 14782 16638 16865 16867
= 16505 14822
spec 16041 1 16042
refl 16501
law 16871
subst 16869 8 13 16870 16872
subst 16636 16760 16639 16868 16873
subst 16636 16639 16536 16759 16874
refl 16502
law 16876
subst 16635 16501 16536 16875 16877
subst 16531 16537 16529 16634 16878
subst 16530 16502 16529 16879 16877
+ 16526 16646
+ 6416 127
+ 9572 16882
+ 17 16883
+ 16884 16649
= 16885 1
+ 10080 16525
+ 16523 16887
+ 1 16888
+ 5 16889
+ 7443 16883
+ 10788 16891
+ 5 16892
+ 17 16893
= 16894 1
+ 5 16888
+ 1 16896
+ 17 16892
+ 5 16898
= 16899 8
= 16898 1
+ 5 16887
+ 16523 16902
+ 17 16891
+ 10788 16904
= 16905 16555
+ 17 16562
+ 7443 25
= 16907 16908
+ 5 113
= 16588 16910
all 16911
spec 34 5 2085
spec 16912 10080 16913
spec 16909 16525 16914
refl 16903
law 16916
subst 16906 16902 16527 16915 16917
+ 17 16555
+ 10788 25
= 16919 16920
spec 16912 16523 16913
spec 16921 16887 16922
subst 16901 16903 16528 16918 16923
refl 16897
law 16925
subst 16900 16896 16528 16924 16926
spec 16912 1 16913
spec 32 16888 16928
subst 16895 16897 16529 16927 16929
+ 16525 16646
+ 5 16931
+ 16883 16649
+ 17 16933
= 16934 25
= 16933 1
+ 10080 16524
+ 16523 16937
+ 1 16938
+ 9552 16939
+ 7443 16882
+ 10788 16941
+ 5 16942
+ 9572 16943
= 16944 1
+ 9552 16938
+ 1 16946
+ 9572 16942
+ 5 16948
= 16949 8
= 16948 1
+ 9552 16937
+ 16523 16952
+ 9572 16941
+ 10788 16954
= 16955 16555
+ 9572 16562
+ 9572 1
+ 7443 16958
= 16957 16959
+ 9709 1
+ 5 16961
= 16576 16962
all 16963
spec 34 9552 2085
spec 16964 10080 16965
spec 16960 16524 16966
refl 16953
law 16968
subst 16956 16952 16887 16967 16969
+ 9572 16555
+ 10788 16958
= 16971 16972
spec 16964 16523 16965
spec 16973 16937 16974
subst 16951 16953 16888 16970 16975
refl 16947
law 16977
subst 16950 16946 16888 16976 16978
+ 9572 8
+ 5 16958
= 16980 16981
spec 16964 1 16965
spec 16982 16938 16983
subst 16945 16947 16889 16979 16984
+ 16524 16646
+ 9552 16986
+ 16882 16649
+ 9572 16988
= 16989 16958
= 16988 1
+ 10080 112
+ 16523 16992
+ 1 16993
+ 6414 16994
+ 7443 127
+ 10788 16996
+ 5 16997
+ 6416 16998
= 16999 1
+ 6414 16993
+ 1 17001
+ 6416 16997
+ 5 17003
= 17004 8
= 17003 1
+ 6414 16992
+ 16523 17007
+ 6416 16996
+ 10788 17009
= 17010 16555
+ 6416 16562
+ 7443 16571
= 17012 17013
+ 8998 8
+ 5 9014
= 17015 17016
all 17017
spec 34 6414 2085
spec 17018 10080 17019
spec 17014 112 17020
refl 17008
law 17022
subst 17011 17007 16937 17021 17023
+ 6416 16555
+ 10788 16571
= 17025 17026
spec 17018 16523 17019
spec 17027 16992 17028
subst 17006 17008 16938 17024 17029
refl 17002
law 17031
subst 17005 17001 16938 17030 17032
+ 6416 8
+ 5 16571
= 17034 17035
spec 17018 1 17019
spec 17036 16993 17037
subst 17000 17002 16939 17033 17038
+ 112 16646
+ 6414 17040
+ 127 16649
+ 6416 17042
= 17043 16571
= 17042 1
+ 112 16645
+ 1 17046
+ 127 16648
+ 5 17048
= 17049 8
= 17048 1
+ 112 10080
+ 16523 17052
+ 127 7443
+ 10788 17054
= 17055 16555
spec 3128 10080 3129
refl 17053
law 17058
subst 17056 17052 16992 17057 17059
+ 127 16555
+ 10788 128
= 17061 17062
+ 234 8
+ 5 2746
= 17064 17065
all 17066
spec 34 112 2085
spec 17067 16523 17068
spec 17063 10080 17069
subst 17051 17053 16993 17060 17070
refl 17047
law 17072
subst 17050 17046 16993 17071 17073
+ 5 128
= 9041 17075
spec 17067 1 17068
spec 17076 16645 17077
subst 17045 17047 16994 17074 17078
refl 17041
law 17080
subst 17044 17040 16994 17079 17081
+ 16882 1
+ 6416 128
= 17083 17084
+ 8998 5
+ 17086 1
= 17087 17015
all 17088
spec 23 6414 2085
spec 17089 112 17090
spec 17085 16646 17091
subst 16991 17041 16995 17082 17092
subst 16991 16995 16939 17039 17093
refl 16987
law 17095
subst 16990 16986 16939 17094 17096
+ 16883 1
+ 9572 17083
= 17098 17099
spec 16578 16524 16579
spec 17100 16646 17101
subst 16936 16987 16940 17097 17102
subst 16936 16940 16889 16985 17103
refl 16932
law 17105
subst 16935 16931 16889 17104 17106
+ 16884 1
+ 17 17098
= 17108 17109
spec 16590 16525 16591
spec 17110 16646 17111
subst 16886 16932 16890 17107 17112
subst 16886 16890 16529 16930 17113
+ 16526 15358
+ 16884 16515
= 17116 17108
= 16515 1
* 16638 1
* 16642 5
= 17120 1
* 16637 1
+ 55 17122
* 16641 5
+ 238 17124
= 17125 1
+ 1 17122
+ 5 17124
= 17128 8
= 17124 1
* 9551 1
+ 17131 10088
* 9543 5
+ 17133 7451
= 17134 1
+ 16523 10088
+ 10788 7451
= 17137 16555
refl 17136
law 17139
subst 17138 10088 10080 10093 17140
= 17134 10752
= 17133 1
* 127 10080
* 234 7443
= 17145 1
* 10129 234
* 6414 1
* 5 10088
= 17148 17149
spec 85 127 10085
spec 17150 234 17151
* 10051 234
* 6427 375
= 17154 6407
= 10088 10080
spec 66 127 2085
spec 17156 1 17157
refl 17153
law 17159
subst 17155 10051 10129 17158 17160
= 1 17154
spec 10467 1 10468
spec 10035 234 17163
subst 17162 17153 17144 17164 17160
subst 17146 17153 17147 17161 17165
subst 17146 17147 16523 17152 17166
* 127 10088
* 234 7451
= 17169 10088
refl 17168
law 17171
subst 17170 10088 10080 10093 17172
spec 10962 1 10963
subst 17143 17168 17144 17173 17174
subst 17143 17144 16523 17167 17175
refl 17132
law 17177
subst 17142 17131 16523 17176 17178
subst 17135 17136 16645 17141 17179
* 16641 1
+ 10960 6380
= 17181 17182
* 16788 1
+ 10986 59
= 17184 17185
all 17186
spec 80 9551 2085
spec 17187 234 17188
spec 17183 1 17189
subst 17130 17132 16645 17180 17190
refl 17127
law 17192
subst 17129 17122 16645 17191 17193
+ 1 17124
= 17125 17195
refl 17123
law 17197
subst 17196 55 1 10754 17198
subst 17126 17127 16646 17194 17199
* 16642 1
+ 55 17181
= 17201 17202
spec 8969 16637 8970
spec 17203 1 17204
subst 17121 17123 16646 17200 17205
= 16515 64
subst 17207 14782 16638 16865 16518
subst 17118 17119 16646 17206 17208
refl 17115
law 17210
subst 17117 15358 16646 17209 17211
+ 1 16515
= 16521 17213
= 16512 1
= 16512 3127
= 16511 1
= 16511 70
refl 16508
law 17219
subst 17218 14782 16638 16865 17220
subst 17217 16672 16533 16712 17221
refl 16509
law 17223
subst 17216 16508 16533 17222 17224
subst 17215 16558 16526 16594 17225
+ 16509 15358
refl 17227
law 17228
subst 17214 16509 16526 17226 17229
subst 16522 17115 16881 17212 17230
subst 16522 16881 16529 17114 17231
subst 16522 16529 16502 16880 17232
subst 16514 15358 17 16520 17233
subst 16507 16509 375 16510 17234
mp 16503 16504 17235
intro 17236
mp 16500 2085 17237
intro 17238
gen 17239
mp 16495 2085 17240
intro 17241
dne 17242
mp 16492 2085 17243
intro 17244
gen 17245
mp 688 16487 17246
intro 17247
dne 17248
mp 702 16481 17249
intro 17250
intro 17251
intro 17252
gen 17253
gen 17254
gen 17255
gen 17256
gen 17257
mp 712 16474 17258
intro 17259
+ 11391 17
* 883 17261
+ 112 17262
= 17263 1
* 1 6399
* 112 112
* 17 17266
* 1 17267
+ 17 6399
+ 5 17269
+ 17268 17270
+ 17265 17271
+ 9539 17272
+ 64 17273
* 5 17261
+ 17275 112
* 17276 335
+ 17277 17
= 1 17278
= 17278 1
+ 17268 17269
+ 17265 17281
+ 9539 17282
+ 64 17283
+ 17284 5
* 112 127
* 5 17286
* 127 127
* 112 17288
* 5 17289
+ 112 17286
+ 17290 17291
+ 17287 17292
+ 9585 17293
+ 6397 17294
+ 17295 17
= 17296 1
+ 17283 5
+ 64 17298
+ 17294 17
+ 6397 17300
= 17301 10304
= 17300 1
+ 17282 5
+ 9539 17304
+ 17293 17
+ 9585 17306
= 17307 9614
= 17306 1
+ 17281 5
+ 17265 17310
+ 17292 17
+ 17287 17312
+ 17287 1
= 17313 17314
= 17312 1
+ 17269 5
+ 17268 17317
+ 17291 17
+ 17290 17319
+ 17290 1
= 17320 17321
= 17319 1
+ 5 6399
+ 17 17324
+ 112 25
+ 17 113
= 17326 17327
all 17076
spec 34 17 2085
spec 17329 5 17330
spec 17328 6399 17331
+ 17 10282
+ 17286 17
+ 112 17334
= 17335 113
+ 17286 1
+ 1 17286
= 17337 17338
spec 15 6399 2085
spec 17339 5 17340
refl 17333
law 17342
subst 17336 10282 17324 17341 17343
+ 17291 1
+ 112 17337
= 17345 17346
spec 9043 6399 9044
spec 17347 5 17348
subst 17323 17333 17325 17344 17349
subst 17323 17325 17270 17332 17350
refl 17318
law 17352
subst 17322 17317 17270 17351 17353
+ 17292 1
+ 17290 17345
= 17355 17356
* 234 234
* 127 17358
* 17 17359
+ 17360 5
+ 17361 1
+ 17360 8
= 17362 17363
all 17364
spec 23 17268 2085
spec 17365 17269 17366
spec 17357 5 17367
subst 17316 17318 17271 17354 17368
refl 17311
law 17370
subst 17315 17310 17271 17369 17371
+ 17293 1
+ 17287 17355
= 17373 17374
* 17 9551
+ 17376 5
+ 17377 1
+ 17376 8
= 17378 17379
all 17380
spec 23 17265 2085
spec 17381 17281 17382
spec 17375 5 17383
subst 17309 17311 17272 17372 17384
refl 17305
law 17386
subst 17308 17304 17272 17385 17387
+ 17294 1
+ 9585 17373
= 17389 17390
spec 9990 17282 9991
spec 17391 5 17392
subst 17303 17305 17273 17388 17393
refl 17299
law 17395
subst 17302 17298 17273 17394 17396
+ 17295 1
+ 6397 17389
= 17398 17399
spec 11217 17283 11218
spec 17400 5 17401
subst 17297 17299 17274 17397 17402
= 17278 42
= 17277 1
+ 17265 17
+ 64 17406
+ 51 112
* 17407 17408
+ 17287 112
+ 6397 17410
* 17411 16817
= 17412 1
+ 64 9539
+ 17414 17282
+ 6397 9585
+ 17416 1
+ 6397 9614
= 17417 17418
spec 11217 9539 11218
spec 17419 17282 17420
* 64 17408
* 17406 17408
+ 17422 17423
* 6397 16817
* 17410 16817
+ 17425 17426
= 17427 1
+ 17414 17423
+ 17416 17426
= 17430 17417
= 17426 1
+ 17265 17268
+ 17433 17269
+ 17287 17290
+ 17435 1
+ 17287 17321
= 17436 17437
spec 17381 17268 17382
spec 17438 17269 17439
* 17265 17408
* 17 17408
+ 17441 17442
* 17287 16817
* 112 16817
+ 17444 17445
= 17446 1
+ 17433 17442
+ 17435 17445
= 17449 17436
= 17445 1
+ 16684 6399
* 112 51
+ 17453 17286
= 17454 17338
spec 53 17 2085
refl 17452
law 17457
subst 17455 16684 17 17456 17458
* 112 456
+ 17453 478
= 17460 17461
* 127 8
* 127 5
+ 17464 10051
= 17463 17465
all 17466
spec 74 17 2085
spec 17467 51 17468
spec 17462 112 17469
subst 17451 17452 17269 17459 17470
refl 17448
law 17472
subst 17450 17442 17269 17471 17473
+ 1 17445
= 17446 17475
= 17444 1
* 17265 51
* 17265 112
+ 17478 17479
* 17287 51
* 17287 127
+ 17481 17482
= 17483 1
+ 17265 17479
+ 17287 17482
= 17486 17314
= 17482 1
* 6399 112
* 1 17489
* 17286 127
* 5 17491
= 17492 59
* 17286 1
* 112 10051
= 17494 17495
* 17464 1
* 127 59
= 17497 17498
all 17499
spec 86 17 2085
spec 17500 112 17501
spec 17496 112 17502
refl 17490
law 17504
subst 17493 17489 17267 17503 17505
* 17287 1
* 5 17494
= 17507 17508
spec 85 6399 10085
spec 17509 112 17510
subst 17488 17490 17268 17506 17511
refl 17485
law 17513
subst 17487 17479 17268 17512 17514
+ 1 17482
= 17483 17516
spec 53 17265 2085
refl 17480
law 17519
subst 17517 17478 17265 17518 17520
subst 17484 17485 17433 17515 17521
* 17287 456
+ 17481 17507
= 17523 17524
* 17376 8
* 17376 5
* 17376 1
+ 17527 17528
= 17526 17529
all 17530
spec 74 17265 2085
spec 17531 51 17532
spec 17525 112 17533
subst 17477 17480 17433 17522 17534
refl 17443
law 17536
subst 17476 17441 17433 17535 17537
subst 17447 17448 17434 17474 17538
* 17410 1
+ 17507 478
= 17540 17541
* 17377 1
+ 17528 59
= 17543 17544
all 17545
spec 80 17265 2085
spec 17546 17 17547
spec 17542 17408 17548
subst 17432 17443 17434 17539 17549
subst 17432 17434 17282 17440 17550
refl 17429
law 17552
subst 17431 17423 17282 17551 17553
+ 1 17426
= 17427 17555
= 17425 1
* 64 51
+ 17558 10229
* 6397 51
+ 17560 10232
= 17561 1
+ 64 10229
+ 6397 10232
= 17564 10304
refl 17563
law 17566
subst 17565 10229 9539 10274 17567
+ 1 10232
= 17561 17569
spec 53 64 2085
refl 17559
law 17572
subst 17570 17558 64 17571 17573
subst 17562 17563 17414 17568 17574
* 6397 456
+ 17560 10270
= 17576 17577
spec 11177 51 11178
spec 17578 112 17579
subst 17557 17559 17414 17575 17580
refl 17424
law 17582
subst 17556 17422 17414 17581 17583
subst 17428 17429 17415 17554 17584
* 17411 1
+ 10270 17540
= 17586 17587
spec 10286 17406 10287
spec 17588 17408 17589
subst 17413 17424 17415 17585 17590
subst 17413 17415 17284 17421 17591
* 17407 373
* 17411 335
= 17594 17586
= 335 1
+ 112 51
spec 3128 51 3129
= 1 16839
= 16839 1
s 5974
= 16843 193
add0 112
law 17603
refl 17601
law 17605
subst 17602 5974 112 17604 17606
addS 112 0
law 17608
subst 17600 17601 373 17607 17609
refl 17597
law 17611
subst 17599 17597 373 17610 17612
subst 17596 17597 17408 17598 17613
refl 17593
law 17615
subst 17595 373 17408 17614 17616
* 1 335
= 17277 17618
= 17276 1
+ 64 17265
+ 17621 17
+ 6397 17287
+ 17623 1
+ 6397 17314
= 17624 17625
spec 11217 17265 11218
spec 17626 17 17627
= 17276 2188
= 17275 1
* 1 17324
* 5 25
+ 6397 59
= 17632 17633
spec 73 5 16730
spec 17634 6399 17635
= 17275 59
= 17261 1
= 17261 42
= 10051 10129
spec 66 112 2085
spec 17640 17 17641
refl 668
law 17643
subst 17639 572 6399 17642 17644
subst 17638 10282 17324 17341 17645
refl 671
law 17647
subst 17637 668 17324 17646 17648
subst 17630 17631 17621 17636 17649
refl 672
law 17651
subst 17629 671 17621 17650 17652
subst 17620 17622 17407 17628 17653
refl 673
law 17655
subst 17619 672 17407 17654 17656
subst 17405 17593 17409 17617 17657
subst 17405 17409 17284 17592 17658
refl 674
law 17660
subst 17404 673 17284 17659 17661
subst 17280 17285 17274 17403 17662
subst 17279 674 17274 17663 17661
+ 17268 17324
+ 17265 17665
+ 9539 17666
+ 64 17667
+ 17 17668
+ 17 17286
+ 17290 17670
+ 17287 17671
+ 9585 17672
+ 6397 17673
+ 112 17674
= 17675 1
+ 17 17667
+ 64 17677
+ 112 17673
+ 6397 17679
= 17680 10304
= 17679 1
+ 17 17666
+ 9539 17683
+ 112 17672
+ 9585 17685
= 17686 9614
= 17685 1
+ 17 17665
+ 17265 17689
+ 112 17671
+ 17287 17691
= 17692 17314
= 17691 1
+ 17268 17325
+ 112 17670
+ 17290 17696
= 17697 17321
refl 17695
law 17699
subst 17698 17325 17270 17332 17700
+ 112 17321
+ 17290 113
= 17702 17703
spec 17329 17268 17330
spec 17704 17324 17705
subst 17694 17695 17271 17701 17706
refl 17690
law 17708
subst 17693 17689 17271 17707 17709
+ 112 17314
+ 17287 113
= 17711 17712
spec 17329 17265 17330
spec 17713 17665 17714
subst 17688 17690 17272 17710 17715
refl 17684
law 17717
subst 17687 17683 17272 17716 17718
+ 112 9614
+ 9585 113
= 17720 17721
spec 17329 9539 17330
spec 17722 17666 17723
subst 17682 17684 17273 17719 17724
refl 17678
law 17726
subst 17681 17677 17273 17725 17727
+ 112 10304
+ 6397 113
= 17729 17730
spec 17329 64 17330
spec 17731 17667 17732
subst 17676 17678 17274 17728 17733
= 17263 113
= 17262 1
+ 1 6431
+ 51 17737
* 17738 17324
+ 5 9549
+ 51 17740
* 17741 17670
= 17742 1
+ 9539 17433
+ 64 17744
+ 17324 17745
+ 9585 17435
+ 6397 17747
+ 17670 17748
= 17749 1
+ 17268 6399
+ 17265 17751
+ 9539 17752
+ 64 17753
+ 5 17754
+ 17290 17286
+ 17287 17756
+ 9585 17757
+ 6397 17758
+ 17 17759
= 17760 1
+ 5 17753
+ 64 17762
+ 17 17758
+ 6397 17764
= 17765 10304
= 17764 1
+ 5 17752
+ 9539 17768
+ 17 17757
+ 9585 17770
= 17771 9614
= 17770 1
+ 5 17751
+ 17265 17774
+ 17 17756
+ 17287 17776
= 17777 17314
+ 17 17321
+ 17290 25
= 17779 17780
spec 16912 17268 16913
spec 17781 6399 17782
refl 17775
law 17784
subst 17778 17774 17665 17783 17785
+ 17 17314
+ 17287 25
= 17787 17788
spec 16912 17265 16913
spec 17789 17751 17790
subst 17773 17775 17666 17786 17791
refl 17769
law 17793
subst 17772 17768 17666 17792 17794
+ 17 9614
+ 9585 25
= 17796 17797
spec 16912 9539 16913
spec 17798 17752 17799
subst 17767 17769 17667 17795 17800
refl 17763
law 17802
subst 17766 17762 17667 17801 17803
+ 17 10304
+ 6397 25
= 17805 17806
spec 16912 64 16913
spec 17807 17753 17808
subst 17761 17763 17668 17804 17809
+ 6399 17745
+ 5 17811
+ 17286 17748
+ 17 17813
= 17814 25
= 17813 1
+ 6399 17744
+ 64 17817
+ 17286 17747
+ 6397 17819
= 17820 10304
= 17819 1
+ 6399 17433
+ 9539 17823
+ 17286 17435
+ 9585 17825
= 17826 9614
= 17825 1
+ 6399 17268
+ 17265 17829
+ 17286 17290
+ 17287 17831
= 17832 17314
spec 17339 17268 17340
refl 17830
law 17835
subst 17833 17829 17751 17834 17836
+ 17286 17314
+ 17287 17337
= 17838 17839
+ 9551 8
+ 9551 1
+ 5 17842
= 17841 17843
all 17844
spec 34 6399 2085
spec 17845 17265 17846
spec 17840 17268 17847
subst 17828 17830 17752 17837 17848
refl 17824
law 17850
subst 17827 17823 17752 17849 17851
+ 17286 9614
+ 9585 17337
= 17853 17854
spec 17845 9539 17846
spec 17855 17433 17856
subst 17822 17824 17753 17852 17857
refl 17818
law 17859
subst 17821 17817 17753 17858 17860
+ 17286 10304
+ 6397 17337
= 17862 17863
spec 17845 64 17846
spec 17864 17744 17865
subst 17816 17818 17754 17861 17866
refl 17812
law 17868
subst 17815 17811 17754 17867 17869
+ 17670 1
+ 17 17337
= 17871 17872
spec 16590 6399 16591
spec 17873 17745 17874
subst 17750 17812 17755 17870 17875
subst 17750 17755 17668 17810 17876
* 51 17324
* 17737 17324
+ 17878 17879
* 51 17670
* 17740 17670
+ 17881 17882
= 17883 1
+ 17324 17879
+ 17670 17882
= 17886 17871
= 17882 1
+ 9539 17268
+ 17621 17889
+ 9585 17290
+ 17623 17891
= 17892 1
+ 17265 17889
+ 64 17894
+ 17287 17891
+ 6397 17896
= 17897 10304
+ 17287 9614
+ 9585 17314
= 17899 17900
+ 17376 1
+ 5 17902
= 17379 17903
all 17904
spec 34 17265 2085
spec 17905 9539 17906
spec 17901 17268 17907
refl 17895
law 17909
subst 17898 17894 17744 17908 17910
spec 17626 17889 17627
subst 17893 17895 17745 17911 17912
* 6431 17324
+ 17631 17914
* 5 17670
* 9549 17670
+ 17916 17917
= 17918 1
+ 17621 17914
+ 17623 17917
= 17921 17624
= 17917 1
* 6431 5
* 6431 6399
+ 17924 17925
* 9549 17
* 9549 17286
+ 17927 17928
= 17929 1
+ 9539 17925
+ 9585 17928
= 17932 9614
= 17928 1
* 112 6399
* 1 17935
* 127 17286
* 5 17937
= 17938 59
= 17937 1
* 572 112
* 11391 127
= 17942 10129
refl 17941
law 17944
subst 17943 572 6399 17642 17945
= 1 17942
* 11391 1
* 127 478
= 17948 17949
spec 10036 17 10037
spec 17950 112 17951
subst 17947 17941 17935 17952 17945
subst 17940 17941 17489 17946 17953
subst 17940 17489 17267 17503 17954
refl 17936
law 17956
subst 17939 17935 17267 17955 17957
* 9549 1
* 5 10051
= 17959 17960
spec 85 112 10085
spec 17961 6399 17962
subst 17934 17936 17268 17958 17963
refl 17931
law 17965
subst 17933 17925 17268 17964 17966
+ 1 17928
= 17929 17968
= 17927 1
* 1 148
* 5 146
= 17972 59
spec 17640 5 17641
refl 17971
law 17975
subst 17973 148 9538 17974 17976
spec 17961 5 17962
subst 17970 17971 9539 17977 17978
refl 17926
law 17980
subst 17969 17924 9539 17979 17981
subst 17930 17931 17889 17967 17982
* 9549 25
+ 17927 17959
= 17984 17985
* 6392 8
* 6392 5
* 6392 1
+ 17988 17989
= 17987 17990
all 17991
spec 74 6431 2085
spec 17992 5 17993
spec 17986 6399 17994
subst 17923 17926 17889 17983 17995
refl 17920
law 17997
subst 17922 17914 17889 17996 17998
+ 1 17917
= 17918 18000
refl 17915
law 18002
subst 18001 17631 17621 17636 18003
subst 17919 17920 17890 17999 18004
* 17740 1
+ 59 17959
= 18006 18007
spec 79 6431 16755
spec 18008 17324 18009
subst 17888 17915 17890 18005 18010
subst 17888 17890 17745 17913 18011
refl 17885
law 18013
subst 17887 17879 17745 18012 18014
+ 1 17882
= 17883 18016
= 17881 1
* 51 6399
+ 238 18019
* 51 17286
+ 8905 18021
= 18022 1
+ 5 18019
+ 17 18021
= 18025 25
spec 56 6399 2085
refl 18024
law 18028
subst 18026 18019 6399 18027 18029
+ 1 18021
= 18022 18031
refl 18020
law 18033
subst 18032 238 5 10373 18034
subst 18023 18024 17324 18030 18035
* 51 25
+ 8905 55
= 18037 18038
spec 10206 5 10207
spec 18039 6399 18040
subst 18018 18020 17324 18036 18041
refl 17880
law 18043
subst 18017 17878 17324 18042 18044
subst 17884 17885 17746 18015 18045
* 17741 1
+ 55 18006
= 18047 18048
spec 8969 17737 8970
spec 18049 17324 18050
subst 17743 17880 17746 18046 18051
subst 17743 17746 17668 17877 18052
* 17738 668
* 17741 17261
= 18055 18047
refl 18054
law 18057
subst 18056 668 17324 17646 18058
* 1 17261
= 17262 18060
= 883 1
+ 17737 51
+ 17740 51
= 18064 1
+ 51 6431
+ 1 18066
+ 5 456
= 18068 8605
spec 34 1 2085
spec 33 51 18070
spec 18069 6431 18071
+ 6431 51
+ 1 18073
+ 9549 51
+ 5 18075
= 18076 8
+ 9549 1
+ 1 9549
= 18078 18079
spec 15 6431 2085
spec 18080 51 18081
refl 18074
law 18083
subst 18077 18073 18066 18082 18084
+ 17740 1
+ 5 18078
= 18086 18087
spec 22 6431 16631
spec 18088 51 18089
subst 18065 18074 18067 18085 18090
subst 18065 18067 17738 18072 18091
s 17737
= 1 18064
+ 17737 0
s 18095
+ 17740 0
s 18097
= 18098 193
add0 17737
law 18100
refl 18096
law 18102
subst 18099 18095 17737 18101 18103
addS 17737 0
law 18105
subst 18065 18096 18093 18104 18106
refl 18063
law 18108
subst 18094 18063 18093 18107 18109
= 883 193
= 786 1
* 17408 1
* 16817 5
= 18114 1
+ 55 478
+ 238 17464
= 18117 1
+ 1 478
+ 5 17464
= 18120 8
spec 17640 1 17641
refl 18119
law 18123
subst 18121 478 6431 18122 18124
+ 1 17464
= 18117 18126
refl 18116
law 18128
subst 18127 55 1 10754 18129
subst 18118 18119 17737 18125 18130
* 16817 1
+ 55 10051
= 18132 18133
spec 8969 112 8970
spec 18134 1 18135
subst 18115 18116 17737 18131 18136
= 786 64
refl 527
law 18139
subst 18138 373 17408 17614 18140
subst 18112 18113 17737 18137 18141
refl 667
law 18143
subst 18111 527 17737 18142 18144
subst 18062 18093 18063 18110 18145
subst 18062 18063 17738 18092 18146
refl 669
law 18148
subst 18061 667 17738 18147 18149
subst 17736 18054 17739 18059 18150
subst 17736 17739 17668 18053 18151
refl 670
law 18153
subst 17735 669 17668 18152 18154
subst 17264 17669 17274 17734 18155
subst 17264 17274 674 17664 18156
gen 18157
gen 18158
gen 18159
gen 18160
mp 679 17260 18161
intro 18162
imp 646 16068
all 18164
imp 18165 89
all 18166
imp 18167 89
imp 204 18168
all 18169
spec 18169 1 2085
spec 92 1 2085
mp 92 18171 18172
intro 18173
imp 526 16068
all 18175
imp 18176 89
all 18177
imp 18178 89
imp 602 18179
imp 18169 18180
all 18181
imp 1230 657
all 18183
imp 18184 89
all 18185
imp 18186 89
imp 97 18187
ind 18169
* 6 112
s 18190
* 18191 1
* 259 0
s 18193
= 18192 18194
imp 18195 89
all 18196
imp 18197 89
imp 1230 18198
all 18199
spec 18185 0 2085
spec 181 1 2085
imp 97 186
imp 440 18203
imp 108 12252
imp 1731 18205
all 18206
spec 125 193 2085
spec 18207 0 18208
spec 18204 1 18209
mp 1230 18210 2085
mp 97 18211 4334
mp 180 18202 18212
intro 18213
dne 18214
intro 18215
gen 18216
mp 18200 18201 18217
intro 18218
intro 18219
mp 18188 18189 18220
spec 15317 5 15318
mp 102 18222 15320
mp 602 18223 2085
mp 204 2085 18224
* 14817 17
s 18226
= 16078 18227
imp 18228 89
all 18229
imp 18230 89
imp 5767 18231
all 18232
imp 18233 89
all 18234
imp 18235 89
* 607 5
= 18237 16269
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
all 18242
* 736 5
= 18244 16280
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 5724 18251
imp 5557 18252
imp 14815 18253
imp 14808 18254
imp 14377 14865
imp 469 18256
all 18257
* 902 5
s 16305
= 18259 18260
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 602 18267
imp 4459 18268
imp 18258 18269
imp 14861 18270
all 18271
= 456 337
imp 18273 89
all 18274
imp 18275 89
= 59 298
imp 18277 89
all 18278
imp 18279 89
imp 587 18280
imp 469 18281
all 18282
* 934 5
* 14101 1
s 18285
= 18284 18286
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 602 18293
imp 598 18294
imp 18283 18295
imp 18276 18296
all 18297
all 18298
spec 623 112 2085
spec 18299 17 18300
spec 18272 17 18301
spec 18255 5 18302
mp 583 18303 2085
mp 594 18304 2085
spec 92 17 2085
mp 5501 18305 18306
mp 955 18307 2085
= 7 296
imp 18309 89
all 18310
imp 18311 89
* 16410 17
s 18313
= 16442 18314
imp 18315 89
all 18316
imp 18317 89
imp 18312 18318
all 18319
imp 18320 89
all 18321
imp 18322 89
= 7 376
imp 18324 89
all 18325
imp 18326 89
* 15070 1
* 15101 17
s 18329
= 18328 18330
imp 18331 89
all 18332
imp 18333 89
imp 18327 18334
all 18335
imp 18336 89
all 18337
imp 18338 89
* 127 18314
+ 18340 17
* 16410 18341
s 18342
= 16442 18343
imp 18344 89
all 18345
imp 18346 89
imp 18312 18347
all 18348
* 17 16269
+ 18350 1
spec 18337 18351 2085
* 934 1
= 18353 5
imp 18354 89
all 18355
imp 18356 89
s 16515
* 16127 18358
* 112 18358
+ 18360 5
* 14817 18361
s 18362
= 1 18343
* 16410 1
s 18365
* 127 18366
+ 18367 1
* 16410 18368
s 18369
* 16412 18366
= 18370 18371
* 15101 1
s 18373
* 5 18374
+ 18375 1
* 15101 18376
s 18377
* 15101 5
s 18379
* 18380 18374
= 18378 18381
all 18382
spec 634 14817 2085
spec 18383 112 18384
spec 18372 5 18385
refl 18363
law 18387
subst 18364 18363 18359 18386 18388
imp 4663 89
* 16412 18314
= 16442 18391
imp 18392 89
all 18393
imp 18394 89
* 15101 234
s 18396
= 18353 18397
imp 18398 89
all 18399
imp 18400 89
* 18397 5
= 18353 18402
imp 18403 89
all 18404
imp 18405 89
imp 18401 18406
= 16362 17
imp 18408 89
all 18409
imp 18410 89
= 16362 69
imp 18412 89
all 18413
imp 18414 89
imp 18411 18415
all 18416
* 193 375
s 18418
spec 489 18419 2085
spec 18417 16127 18420
spec 18407 18358 18421
= 7 234
imp 18423 89
all 18424
imp 18425 89
= 18328 18397
imp 18427 89
all 18428
imp 18429 89
imp 16439 18430
spec 18431 1 2085
spec 209 127 16018
spec 492 1 2085
spec 491 127 18434
mp 18312 18435 2085
mp 3630 18433 18436
mp 18390 18437 2085
mp 18426 18432 18438
mp 16446 18422 18439
mp 18395 2085 18440
intro 18441
* 15101 112
s 18443
* 18397 18444
= 18328 18445
imp 18446 89
all 18447
imp 18448 89
subst 3152 1 127 2085 3423
* 376 298
s 18451
* 18452 1
= 18453 5
imp 18454 89
all 18455
imp 18456 89
* 18358 16127
= 1 18391
* 16412 1
* 1 16412
= 18460 18461
spec 66 16127 2085
spec 18462 18358 18463
refl 18359
law 18465
subst 18459 18359 18458 18464 18466
* 14071 1
= 18468 18314
imp 18469 89
all 18470
imp 18471 89
= 18453 18444
imp 18473 89
all 18474
imp 18475 89
* 18444 5
= 18453 18477
imp 18478 89
all 18479
imp 18480 89
imp 18476 18481
* 338 327
s 18483
* 18484 1
= 18485 17
imp 18486 89
all 18487
imp 18488 89
= 18485 69
imp 18490 89
all 18491
imp 18492 89
imp 18489 18493
all 18494
spec 489 14042 2085
spec 18495 18358 18496
spec 18482 16127 18497
* 14042 17
= 18499 18358
spec 18470 17 2085
mp 18500 18501 2085
intro 18502
mp 18472 18498 18503
subst 18457 18458 18359 18467 18504
subst 18449 127 1 18450 18505
mp 18395 2085 18506
intro 18507
mp 18390 18442 18508
intro 18509
dne 18510
subst 18357 18359 18363 18389 18511
intro 18512
gen 18513
mp 18349 18352 18514
intro 18515
mp 18339 2085 18516
intro 18517
gen 18518
mp 18240 2085 18519
intro 18520
dne 18521
mp 18323 2085 18522
intro 18523
gen 18524
mp 18243 18308 18525
intro 18526
dne 18527
mp 18236 2085 18528
intro 18529
gen 18530
mp 18167 18225 18531
intro 18532
dne 18533
intro 18534
intro 18535
gen 18536
mp 18182 18221 18537
mp 18170 18174 18538
intro 18539
intro 18540
gen 18541
gen 18542
mp 666 18163 18543
intro 18544
s 148
* 17 18546
+ 18547 5
* 112 18548
s 18549
= 18550 1
* 17 17
* 5 18552
* 1 18553
+ 10315 6397
+ 18554 18555
+ 51 18556
s 572
* 18558 18546
= 1 18559
= 18559 1
+ 51 6397
+ 51 10315
* 18562 18563
+ 51 6399
+ 51 9538
* 18565 18566
= 18567 1
+ 18554 6397
+ 18563 18569
* 5 17267
+ 18571 6399
+ 18566 18572
= 18573 1
+ 10315 18569
+ 51 18575
+ 9538 18572
+ 51 18577
= 18578 456
+ 18571 1
+ 9538 18580
+ 9538 1
+ 18571 18582
= 18581 18583
+ 9584 8
+ 9584 1
+ 5 18586
= 18585 18587
all 18588
spec 34 10315 2085
spec 18589 18554 18590
spec 18584 6397 18591
refl 18576
law 18593
subst 18579 18575 18556 18592 18594
+ 18566 1
+ 51 18582
= 18596 18597
spec 8607 10315 8608
spec 18598 18569 18599
subst 18574 18576 18557 18595 18600
* 51 18563
* 6397 18563
+ 18602 18603
* 51 18566
* 6399 18566
+ 18605 18606
= 18607 1
+ 18563 18603
+ 18566 18606
= 18610 18596
= 18606 1
+ 6397 18554
+ 6399 1
+ 1 6399
= 18614 18615
spec 15 6397 2085
spec 18616 18554 18617
* 6397 10315
+ 17560 18619
* 6399 51
* 6399 9538
+ 18621 18622
= 18623 1
+ 6397 18619
+ 6399 18622
= 18626 18614
= 18622 1
* 1 18552
* 5 18629
* 5 17266
* 17 18631
= 18632 1
* 64 18552
spec 10272 18552 10273
* 59 18552
* 69 17266
* 1 17266
= 18637 18638
refl 18636
law 18640
subst 18639 59 64 10318 18641
= 1 18637
spec 84 18552 10323
subst 18643 18636 18630 18644 18641
subst 18633 18636 18634 18642 18645
subst 18633 18634 18554 18635 18646
* 17 10315
* 5 18648
* 112 9538
* 17 18650
= 18651 70
= 18650 1
* 10315 17
* 9538 1
* 5 478
= 18655 18656
spec 85 17 10085
spec 18657 17 18658
* 70 17
* 148 112
= 18661 6431
spec 6454 1 6455
refl 18660
law 18664
subst 18662 70 10315 18663 18665
= 1 18661
spec 17500 1 17501
spec 6422 17 18668
subst 18667 18660 18648 18669 18665
subst 18653 18660 18654 18666 18670
subst 18653 18654 18629 18659 18671
refl 18649
law 18673
subst 18652 18648 18629 18672 18674
spec 6465 10315 6466
subst 18628 18649 18630 18675 18676
subst 18628 18630 18554 18647 18677
refl 18625
law 18679
subst 18627 18619 18554 18678 18680
+ 1 18622
= 18623 18682
spec 53 6397 2085
refl 18620
law 18685
subst 18683 17560 6397 18684 18686
subst 18624 18625 18613 18681 18687
* 6399 456
+ 18621 6463
= 18689 18690
* 17286 8
* 17286 5
+ 18693 17494
= 18692 18694
all 18695
spec 74 6397 2085
spec 18696 51 18697
spec 18691 10315 18698
subst 18612 18620 18613 18688 18699
subst 18612 18613 18569 18618 18700
refl 18609
law 18702
subst 18611 18603 18569 18701 18703
+ 1 18606
= 18607 18705
= 18605 1
* 51 51
* 51 10315
+ 18708 18709
* 51 9538
+ 18708 18711
= 18712 1
+ 51 18709
+ 51 18711
= 18715 456
spec 56 10315 2085
refl 18714
law 18718
subst 18716 18709 10315 18717 18719
+ 1 18711
= 18712 18721
spec 56 51 2085
refl 18710
law 18724
subst 18722 18708 51 18723 18725
subst 18713 18714 18563 18720 18726
* 51 456
+ 18708 55
= 18728 18729
spec 10206 51 10207
spec 18730 10315 18731
subst 18707 18710 18563 18727 18732
refl 18604
law 18734
subst 18706 18602 18563 18733 18735
subst 18608 18609 18570 18704 18736
* 18565 1
+ 55 6463
= 18738 18739
spec 8969 6397 8970
spec 18740 18563 18741
subst 18568 18604 18570 18737 18742
subst 18568 18570 18557 18601 18743
* 18562 625
* 18565 18546
= 18746 18738
= 18546 1
+ 10315 51
+ 1 9538
= 18582 18750
spec 15 10315 2085
spec 18751 51 18752
s 10315
+ 9538 51
= 1 18755
= 18755 1
+ 10315 0
s 18758
+ 9538 0
s 18760
= 18761 193
add0 10315
law 18763
refl 18759
law 18765
subst 18762 18758 10315 18764 18766
addS 10315 0
law 18768
subst 18757 18759 18754 18767 18769
refl 18749
law 18771
subst 18756 18749 18754 18770 18772
= 18546 193
refl 625
law 18775
subst 18774 70 10315 18663 18776
subst 18748 18754 18749 18773 18777
subst 18748 18749 18563 18753 18778
refl 18745
law 18780
subst 18747 625 18563 18779 18781
* 1 18546
= 18559 18783
= 18558 1
+ 6397 51
spec 18616 51 18617
s 6397
+ 6399 51
= 1 18789
= 18789 1
+ 6397 0
s 18792
+ 6399 0
s 18794
= 18795 193
add0 6397
law 18797
refl 18793
law 18799
subst 18796 18792 6397 18798 18800
addS 6397 0
law 18802
subst 18791 18793 18788 18801 18803
refl 18786
law 18805
subst 18790 18786 18788 18804 18806
= 18558 193
refl 630
law 18809
subst 18808 69 6397 6456 18810
subst 18785 18788 18786 18807 18811
subst 18785 18786 18562 18787 18812
refl 631
law 18814
subst 18784 630 18562 18813 18815
subst 18561 18745 18564 18782 18816
subst 18561 18564 18557 18744 18817
subst 18560 631 18557 18818 18815
+ 18556 51
+ 9538 6399
+ 18571 18821
+ 18822 51
= 18823 1
+ 51 18555
+ 18554 18825
+ 18571 456
+ 51 18580
= 18827 18828
* 17 17289
+ 18830 8
+ 18830 1
+ 5 18832
= 18831 18833
all 18834
spec 34 18554 2085
spec 18835 51 18836
spec 18829 18555 18837
+ 18555 51
+ 18554 18839
+ 18821 51
+ 18571 18841
= 18842 18580
= 18841 1
+ 10315 18562
+ 9538 456
= 18846 18597
spec 18589 51 18590
spec 18847 6397 18848
+ 10315 18786
+ 9538 18789
= 18851 18582
refl 18850
law 18853
subst 18852 18786 18562 18787 18854
+ 18821 1
+ 9538 18614
= 18856 18857
+ 9584 5
+ 18859 1
= 18860 18585
all 18861
spec 23 10315 2085
spec 18862 6397 18863
spec 18858 51 18864
subst 18844 18850 18845 18855 18865
subst 18844 18845 18825 18849 18866
refl 18840
law 18868
subst 18843 18839 18825 18867 18869
+ 18822 1
+ 18571 18856
= 18871 18872
+ 18830 5
+ 18874 1
= 18875 18831
all 18876
spec 23 18554 2085
spec 18877 18555 18878
spec 18873 51 18879
subst 18824 18840 18826 18870 18880
subst 18824 18826 18557 18838 18881
s 18556
= 1 18823
+ 18556 0
s 18885
+ 18822 0
s 18887
= 18888 193
add0 18556
law 18890
refl 18886
law 18892
subst 18889 18885 18556 18891 18893
addS 18556 0
law 18895
subst 18824 18886 18883 18894 18896
refl 18820
law 18898
subst 18884 18820 18883 18897 18899
= 18550 193
= 18549 1
* 1 6397
+ 18903 5
+ 1 18904
* 17 18905
* 5 6399
+ 18907 17
+ 5 18908
* 112 18909
= 18910 1
* 17 18904
+ 70 18912
* 112 18908
+ 148 18914
= 18915 1
+ 10315 18912
+ 9538 18914
= 18918 18582
= 18914 1
* 17 18903
+ 18921 69
* 112 18907
+ 18923 572
= 18924 1
+ 18554 69
+ 18571 572
= 18927 18580
refl 18926
law 18929
subst 18928 69 6397 6456 18930
+ 1 572
= 18924 18932
= 18923 1
* 17 6397
* 1 18935
* 5 17935
= 18937 59
= 17935 1
* 6397 17
spec 6465 17 6466
* 69 17
= 17941 6431
refl 18942
law 18944
subst 18943 69 6397 6456 18945
= 1 17941
* 572 1
* 112 70
= 18948 18949
spec 17500 5 17501
spec 18950 17 18951
subst 18947 18942 18935 18952 18945
subst 18939 18942 18940 18946 18953
subst 18939 18940 18553 18941 18954
refl 18936
law 18956
subst 18938 18935 18553 18955 18957
* 10315 6397
spec 18657 6397 18658
* 70 6397
* 148 6399
= 18962 17265
refl 18961
law 18964
subst 18963 70 10315 18663 18965
= 1 18962
spec 6422 6397 18668
subst 18967 18961 18921 18968 18965
subst 18934 18961 18959 18966 18969
subst 18934 18959 18936 18960 18970
subst 18934 18936 18554 18958 18971
refl 18922
law 18973
subst 18933 18921 18554 18972 18974
subst 18925 18926 18569 18931 18975
+ 18907 1
* 112 18977
+ 18923 478
= 18978 18979
spec 17467 18903 17468
spec 18980 5 18981
subst 18920 18922 18569 18976 18982
refl 18917
law 18984
subst 18919 18912 18569 18983 18985
+ 1 18914
= 18915 18987
refl 18913
law 18989
subst 18988 70 10315 18663 18990
subst 18916 18917 18575 18986 18991
spec 17467 1 17468
spec 10735 18904 18993
subst 18911 18913 18575 18992 18994
subst 18911 18575 18556 18592 18995
= 18549 478
= 18548 1
+ 18904 1
+ 18908 5
= 19000 1
+ 18903 13
+ 18907 8
+ 5 18977
= 19003 19004
* 17 17286
+ 19006 8
+ 19006 1
+ 5 19008
= 19007 19009
all 19010
spec 34 18903 2085
spec 19011 1 19012
spec 19005 5 19013
+ 18903 8
+ 18907 18
= 19016 18977
refl 19015
law 19018
subst 19017 8 13 16870 19019
+ 18908 1
+ 18907 25
= 19021 19022
+ 19006 5
+ 19024 1
= 19025 19007
all 19026
spec 23 18903 2085
spec 19027 5 19028
spec 19023 1 19029
subst 19001 19015 19002 19020 19030
subst 19001 19002 18905 19014 19031
= 18548 13
= 18547 1
* 5 18563
* 17 18566
= 19036 1
+ 5 18903
spec 16041 18903 16042
* 5 10315
+ 6228 19040
* 17 9538
+ 16684 19042
= 19043 1
+ 5 19040
+ 17 19042
= 19046 25
= 19042 1
* 64 17
spec 10272 17 10273
* 59 17
* 69 112
= 19052 6431
refl 19051
law 19054
subst 19053 59 64 10318 19055
= 1 19052
spec 84 17 10323
subst 19057 19051 19040 19058 19055
subst 19048 19051 19049 19056 19059
subst 19048 19049 18903 19050 19060
refl 19045
law 19062
subst 19047 19040 18903 19061 19063
+ 1 19042
= 19043 19065
refl 19041
law 19067
subst 19066 6228 5 16702 19068
subst 19044 19045 19038 19064 19069
spec 16709 10315 16710
subst 19037 19041 19038 19070 19071
subst 19037 19038 18904 19039 19072
= 18547 70
refl 626
law 19075
subst 19074 625 18563 18779 19076
subst 19034 19035 18904 19073 19077
refl 627
law 19079
subst 19033 626 18904 19078 19080
subst 18998 18999 18905 19032 19081
refl 628
law 19083
subst 18997 627 18905 19082 19084
subst 18902 18906 18556 18996 19085
refl 629
law 19087
subst 18901 628 18556 19086 19088
subst 18551 18883 18820 18900 19089
subst 18551 18820 18557 18882 19090
subst 18551 18557 631 18819 19091
gen 19092
gen 19093
gen 19094
mp 635 18545 19095
intro 19096
* 13432 5
* 14042 1
s 19099
= 19098 19100
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
= 58 234
imp 19108 89
all 19109
spec 14814 193 2085
spec 460 1 2085
mp 460 19111 19112
imp 853 186
imp 14677 19114
spec 18207 17 18208
spec 19115 112 19116
+ 193 5
= 19118 17
spec 644 5 2085
+ 6 17
= 19121 1
+ 51 13
+ 168 5
= 1 19124
= 19124 1
+ 51 17
+ 19127 5
= 19128 1
+ 51 18
= 19130 456
refl 8605
law 19132
subst 19131 8 13 16870 19133
+ 19127 1
+ 51 25
= 19135 19136
spec 8607 5 8608
spec 19137 1 19138
subst 19129 8605 19123 19134 19139
= 19124 13
= 168 1
+ 5 51
spec 16041 51 16042
+ 17 51
= 1 19145
= 19145 1
s 5964
s 5966
= 19149 193
refl 19148
law 19151
subst 19150 5964 5 6223 19152
addS 5 0
law 19154
subst 19147 19148 6 19153 19155
refl 19143
law 19157
subst 19146 19143 6 19156 19158
subst 19142 19143 8603 19144 19159
refl 7
law 19161
subst 19141 6 8603 19160 19162
subst 19126 8604 19123 19140 19163
subst 19125 7 19123 19164 19162
+ 456 5
spec 8607 1 8608
spec 8606 5 19167
= 19121 42
= 6 1
+ 1 51
spec 15 1 2085
spec 14 51 19172
= 1 19143
= 19143 1
+ 1 0
s 19176
= 19148 193
add0 1
law 19179
refl 19177
law 19181
subst 19178 19176 1 19180 19182
addS 1 0
law 19184
subst 19175 19177 193 19183 19185
refl 19171
law 19187
subst 19174 19171 193 19186 19188
subst 19170 19171 456 19173 19189
refl 19118
law 19191
subst 19169 193 456 19190 19192
subst 19122 19166 19123 19168 19193
subst 19122 19123 7 19165 19194
subst 19122 7 17 2085 19195
mp 19119 19120 19196
intro 19197
mp 646 19117 19198
mp 1770 19199 2085
mp 5724 19113 19200
* 14956 5
s 18468
= 19202 19203
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
* 13432 1
* 13431 13431
* 13431 19212
s 19213
= 19211 19214
imp 19215 89
all 19216
= 456 13431
imp 19218 89
all 19219
imp 19220 89
spec 570 603 2085
spec 7624 234 7625
mp 7614 19223 7627
mp 14861 19224 2085
mp 19221 19222 19225
* 296 298
s 19227
* 19228 5
s 18453
= 19229 19230
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
* 335 17
* 335 14955
* 19238 19239
+ 19240 5
* 14956 19241
= 19242 19203
imp 19243 89
all 19244
imp 19245 89
* 373 13431
* 11662 19247
+ 19248 1
spec 19235 19249 2085
* 13432 19249
* 14042 19248
s 19252
= 19251 19253
spec 19244 19248 2085
= 19242 1
* 13432 19248
+ 19257 19211
* 14956 19240
+ 19259 19202
= 19260 1
+ 19257 19214
* 14955 14955
* 14955 19263
s 19264
+ 19259 19265
= 19266 1
* 735 19248
s 19268
+ 19257 19269
* 13980 19240
s 19271
+ 19259 19272
= 19273 1
+ 13432 735
* 19275 19248
s 19276
+ 14956 13980
* 19278 19240
s 19279
* 1 19240
s 19281
= 19280 19282
= 1 14071
= 14071 1
+ 373 168
* 19286 375
s 19287
+ 335 373
* 19289 337
s 19290
= 19291 1
+ 13431 735
s 19293
= 1 19278
+ 14956 1
+ 14955 1
s 19297
= 19296 19298
spec 11 13431 2085
spec 19299 735 19300
refl 19275
law 19302
subst 19295 19275 19294 19301 19303
= 19291 193
* 19289 1
+ 789 527
= 19306 19307
+ 296 5
* 19309 1
+ 7756 59
= 19310 19311
all 19312
spec 80 373 2085
spec 19313 168 19314
spec 19308 375 19315
refl 19288
law 19317
subst 19305 19287 19293 19316 19318
subst 19292 19294 19275 19304 19319
s 7423
= 14071 19321
s 1455
= 1 19289
addS 373 17
law 19325
refl 19286
law 19327
subst 19324 19286 19323 19326 19328
= 296 193
+ 335 112
= 1 19331
refl 1455
law 19333
subst 19332 1455 127 2085 19334
refl 335
law 19336
subst 19330 127 1455 19335 19337
subst 16838 19323 19286 19329 19338
refl 14042
law 19340
subst 19322 335 19286 19339 19341
subst 19285 19288 19275 19320 19342
subst 19284 14042 19275 19343 19341
refl 19277
law 19345
subst 19283 19275 14042 19344 19346
+ 19257 19268
s 19348
+ 19259 19271
s 19350
= 19351 193
= 1 19279
* 19278 1
* 14956 1
* 13980 1
+ 19355 19356
= 19354 19357
+ 19228 5
* 19359 1
* 19228 1
+ 19361 59
= 19360 19362
all 19363
spec 80 13432 2085
spec 19364 735 19365
spec 19358 19248 19366
refl 19276
law 19368
subst 19353 19276 19348 19367 19369
refl 19349
law 19371
subst 19352 19348 19276 19370 19372
addS 19257 19268
law 19374
subst 19274 19349 19277 19373 19375
subst 19274 19277 19253 19347 19376
+ 19259 193
= 19266 19378
= 1 19271
= 19271 1
* 168 11662
* 375 19247
* 19382 19383
* 337 19239
* 1 19385
= 19386 19264
* 373 19238
= 1 19388
= 19388 1
* 373 273
* 335 13196
= 19392 789
refl 19391
law 19394
subst 19393 273 375 2085 19395
+ 18907 9538
+ 6397 19397
+ 5 19398
= 1 19392
= 19392 1
+ 5 6397
* 17408 19402
* 16817 17269
= 19404 1
+ 19402 19397
+ 17269 1
+ 17 18614
= 19407 19408
spec 16590 6397 16591
spec 19409 19397 19410
* 51 19402
* 112 19402
+ 19412 19413
* 51 17269
* 127 17269
+ 19415 19416
= 19417 1
+ 19402 19413
+ 17269 19416
= 19420 19407
= 19416 1
+ 9538 18907
+ 1 9584
= 18586 19424
spec 15 9538 2085
spec 19425 18907 19426
* 112 6397
+ 148 19428
* 127 6399
+ 146 19430
= 19431 1
+ 9538 19428
+ 9584 19430
= 19434 18586
= 19430 1
* 5 572
* 17 11391
= 19438 70
refl 19437
law 19440
subst 19439 572 6399 17642 19441
* 9538 17
* 9584 1
* 17 10051
= 19444 19445
spec 6423 112 6424
spec 19446 17 19447
* 148 17
* 146 112
= 19450 6431
refl 19449
law 19452
subst 19451 148 9538 17974 19453
= 1 19450
* 146 1
* 127 70
= 19456 19457
spec 10036 5 10037
spec 19458 17 19459
subst 19455 19449 19428 19460 19453
subst 19436 19449 19443 19454 19461
subst 19436 19443 19437 19448 19462
subst 19436 19437 18907 19442 19463
refl 19433
law 19465
subst 19435 19428 18907 19464 19466
+ 1 19430
= 19431 19468
refl 19429
law 19470
subst 19469 148 9538 17974 19471
subst 19432 19433 19423 19467 19472
* 127 25
+ 146 10051
= 19474 19475
* 234 8
+ 6427 10088
= 19477 19478
all 19479
spec 74 112 2085
spec 19480 5 19481
spec 19476 6397 19482
subst 19422 19429 19423 19473 19483
subst 19422 19423 19397 19427 19484
refl 19419
law 19486
subst 19421 19413 19397 19485 19487
+ 1 19416
= 19417 19489
= 19415 1
* 51 6397
+ 238 19492
+ 8905 18019
= 19494 1
+ 5 19492
+ 17 18019
= 19497 25
spec 56 6397 2085
refl 19496
law 19500
subst 19498 19492 6397 19499 19501
+ 1 18019
= 19494 19503
refl 19493
law 19505
subst 19504 238 5 10373 19506
subst 19495 19496 19402 19502 19507
spec 18039 6397 18040
subst 19491 19493 19402 19508 19509
refl 19414
law 19511
subst 19490 19412 19402 19510 19512
subst 19418 19419 19406 19488 19513
spec 18134 19402 18135
subst 19405 19414 19406 19514 19515
subst 19405 19406 19399 19411 19516
* 17408 273
* 16817 13196
= 19519 18132
= 13196 1
* 19127 5
* 17408 17
= 19523 1
+ 238 69
+ 8905 572
= 19526 1
+ 5 69
+ 17 572
= 19529 25
refl 19528
law 19531
subst 19530 69 6397 6456 19532
= 19526 18932
refl 19525
law 19535
subst 19534 238 5 10373 19536
subst 19527 19528 19402 19533 19537
= 18113 18116
spec 8969 17 8970
spec 19539 5 19540
subst 19524 19525 19402 19538 19541
= 13196 10315
= 373 1
spec 14492 51 14493
= 1 17597
= 17597 1
= 17601 193
add0 17
law 19549
refl 19149
law 19551
subst 19548 5966 17 19550 19552
addS 17 0
law 19554
subst 19547 19149 168 19553 19555
refl 19145
law 19557
subst 19546 19145 168 19556 19558
subst 19544 19145 19127 19545 19559
refl 273
law 19561
subst 19543 168 19127 19560 19562
subst 19521 19522 19402 19542 19563
refl 19518
law 19565
subst 19520 273 19402 19564 19566
* 1 13196
= 19392 19568
subst 19569 373 17408 17614 19395
subst 19401 19518 19403 19567 19570
subst 19401 19403 19399 19517 19571
subst 19400 19391 19399 19572 19395
+ 5 9538
* 19127 19574
+ 17 9584
* 17408 19576
= 19577 1
+ 6397 18907
+ 19574 19579
+ 6399 19006
+ 19576 19581
= 19582 1
+ 9538 19579
+ 5 19584
+ 9584 19581
+ 17 19586
= 19587 25
= 19586 1
+ 6397 19423
+ 9584 19006
+ 6399 19591
= 19592 18614
refl 19590
law 19594
subst 19593 19423 19397 19427 19595
+ 9584 18614
+ 6399 18586
= 19597 19598
+ 9540 8
+ 9540 1
+ 5 19601
= 19600 19602
all 19603
spec 34 9538 2085
spec 19604 6397 19605
spec 19599 18907 19606
subst 19589 19590 19398 19596 19607
refl 19585
law 19609
subst 19588 19584 19398 19608 19610
+ 19576 1
+ 17 18586
= 19612 19613
spec 16590 9538 16591
spec 19614 19579 19615
subst 19583 19585 19399 19611 19616
* 51 19574
* 17 19574
+ 19618 19619
* 51 19576
* 112 19576
+ 19621 19622
= 19623 1
+ 19574 19619
+ 19576 19622
= 19626 19612
= 19622 1
+ 69 19042
* 112 9584
+ 572 19630
= 19631 1
+ 6397 19042
+ 6399 19630
= 19634 18614
= 19630 1
* 6397 112
spec 6465 112 6466
* 572 127
= 19639 10129
refl 19052
law 19641
subst 19640 69 6397 6456 19642
= 1 19639
spec 18950 112 18951
subst 19644 19052 19042 19645 19642
subst 19636 19052 19637 19643 19646
subst 19636 19637 18907 19638 19647
refl 19633
law 19649
subst 19635 19042 18907 19648 19650
+ 1 19630
= 19631 19652
refl 19629
law 19654
subst 19653 69 6397 6456 19655
subst 19632 19633 19579 19651 19656
* 112 25
+ 572 478
= 19658 19659
spec 17467 5 17468
spec 19660 9538 19661
subst 19628 19629 19579 19657 19662
refl 19625
law 19664
subst 19627 19619 19579 19663 19665
+ 1 19622
= 19623 19667
= 19621 1
+ 238 18711
* 51 9584
+ 8905 19671
= 19672 1
+ 5 18711
+ 17 19671
= 19675 25
spec 56 9538 2085
refl 19674
law 19678
subst 19676 18711 9538 19677 19679
+ 1 19671
= 19672 19681
refl 19670
law 19683
subst 19682 238 5 10373 19684
subst 19673 19674 19574 19680 19685
spec 18039 9538 18040
subst 19669 19670 19574 19686 19687
refl 19620
law 19689
subst 19668 19618 19574 19688 19690
subst 19624 19625 19580 19666 19691
spec 19539 19574 19540
subst 19578 19620 19580 19692 19693
subst 19578 19580 19399 19617 19694
* 19127 11662
* 17408 19238
= 19697 18113
= 19238 1
* 17408 5
* 16817 17
= 19701 1
+ 238 148
+ 8905 146
= 19704 1
+ 5 148
+ 17 146
= 19707 25
refl 19706
law 19709
subst 19708 148 9538 17974 19710
+ 1 146
= 19704 19712
refl 19703
law 19714
subst 19713 238 5 10373 19715
subst 19705 19706 19574 19711 19716
spec 18134 5 18135
subst 19702 19703 19574 19717 19718
= 19238 10315
refl 11662
law 19721
subst 19720 373 17408 17614 19722
subst 19699 19700 19574 19719 19723
refl 19696
law 19725
subst 19698 11662 19574 19724 19726
* 1 19238
= 19388 19728
refl 19382
law 19730
subst 19729 168 19127 19560 19731
subst 19390 19696 19575 19727 19732
subst 19390 19575 19399 19695 19733
subst 19390 19399 19391 19573 19734
subst 19390 19391 13431 19396 19735
subst 19389 19382 13431 19736 19731
* 14955 1
= 19738 19264
= 1 19385
= 19385 1
* 375 373
* 19742 13431
* 337 335
* 19744 14955
* 1 14955
= 19745 19746
spec 7437 373 7438
refl 19743
law 19749
subst 19747 19742 13431 19748 19750
= 1 19745
* 19744 1
* 337 789
= 19753 19754
spec 7468 373 7469
spec 19755 13431 19756
subst 19752 19743 19383 19757 19750
subst 19741 19743 19212 19751 19758
refl 19383
law 19760
subst 19740 19383 19212 19759 19761
refl 19213
law 19763
subst 19739 19212 19383 19762 19764
subst 19387 13431 19382 19737 19765
* 19238 1
* 13980 19767
* 19388 6379
= 19768 19769
* 14026 59
* 786 10588
= 19771 19772
all 19773
* 8880 59
* 1376 70
= 19775 19776
all 19777
all 19778
spec 578 168 2085
spec 19779 375 19780
spec 19774 11662 19781
spec 19770 19247 19782
subst 19381 19384 19213 19766 19783
refl 19268
law 19785
subst 19380 19268 19213 19784 19786
refl 19262
law 19788
subst 19379 19213 19268 19787 19789
subst 19267 19270 19253 19377 19790
+ 19259 1
= 19260 19792
refl 19258
law 19794
subst 19793 19211 19214 2085 19795
subst 19261 19262 19253 19791 19796
+ 19240 1
* 14956 19798
+ 19259 19355
= 19799 19800
* 19228 8
+ 19229 19361
= 19802 19803
all 19804
spec 74 13432 2085
spec 19805 19248 19806
spec 19801 1 19807
subst 19256 19258 19253 19797 19808
mp 19254 19255 19809
intro 19810
mp 19246 19250 19811
intro 19812
mp 19237 2085 19813
intro 19814
gen 19815
mp 19217 19226 19816
intro 19817
dne 19818
mp 19210 2085 19819
intro 19820
gen 19821
mp 19110 19201 19822
intro 19823
dne 19824
mp 19107 2085 19825
intro 19826
gen 19827
mp 601 2085 19828
intro 19829
dne 19830
intro 19831
intro 19832
intro 19833
intro 19834
gen 19835
gen 19836
gen 19837
gen 19838
mp 624 19097 19839
intro 19840
* 11391 69
= 19842 1
* 112 83
* 112 69
* 127 19845
= 19846 1
* 112 10271
* 146 148
= 1 19849
spec 19458 70 19459
refl 574
law 19852
subst 19850 574 19848 19851 19853
= 19846 10051
= 19845 1
* 17 148
= 1 19857
= 19857 1
= 19857 70
refl 10271
law 19861
subst 19860 70 10315 18663 19862
subst 19859 19040 18903 19061 19863
subst 19858 10271 18903 19864 19862
* 17 64
= 19428 1
* 1 69
= 19437 59
refl 19868
law 19870
subst 19869 69 6397 6456 19871
* 10315 5
spec 18657 5 18658
* 70 5
= 19449 10315
refl 19875
law 19877
subst 19876 70 10315 18663 19878
= 1 19449
spec 6422 5 18668
subst 19880 19875 19866 19881 19878
subst 19867 19875 19873 19879 19882
subst 19867 19873 19868 19874 19883
subst 19867 19868 18903 19872 19884
= 19845 478
refl 83
law 19887
subst 19886 59 64 10318 19888
subst 19856 19866 18903 19885 19889
subst 19856 18903 10271 19865 19890
refl 19844
law 19892
subst 19855 83 10271 19891 19893
subst 19847 19848 574 19854 19894
spec 17950 59 17951
subst 19843 19844 574 19895 19896
gen 19897
gen 19898
gen 19899
gen 19900
mp 579 19841 19901
intro 19902
spec 561 1 2085
mp 469 19904 2085
* 17 18552
s 19906
= 1403 19907
imp 19908 89
all 19909
imp 19910 89
s 59
* 6 19912
= 19913 565
spec 19909 19912 2085
s 64
* 193 19916
* 1 1
* 1 19918
s 19919
= 19917 19920
subst 5492 5 193 2085 5753
* 6 5
s 19923
* 13668 19924
= 19925 1
+ 19918 19919
+ 19918 19927
+ 19918 19928
+ 1 19929
+ 1 19930
+ 1 19931
+ 51 19932
+ 51 19933
* 193 193
* 193 19935
s 19936
* 6 6
* 6 19938
s 19939
= 1 19940
= 19940 1
+ 19933 51
+ 563 564
+ 563 19944
+ 563 19945
+ 5 19946
+ 5 19947
+ 5 19948
+ 51 19949
+ 19950 51
= 19951 1
+ 19932 51
+ 51 19953
+ 19949 51
+ 51 19955
= 19956 456
= 19955 1
+ 51 19931
+ 1 19959
spec 18069 19931 18071
+ 19931 51
+ 1 19962
+ 19948 51
+ 5 19964
= 19965 8
= 19964 1
+ 51 19930
+ 1 19968
spec 18069 19930 18071
+ 19930 51
+ 1 19971
+ 19947 51
+ 5 19973
= 19974 8
= 19973 1
+ 51 19929
+ 1 19977
spec 18069 19929 18071
+ 19929 51
+ 1 19980
+ 19946 51
+ 5 19982
= 19983 8
= 19982 1
+ 51 19928
+ 19918 19986
+ 563 456
+ 563 1
+ 51 19989
= 19988 19990
+ 18552 8
+ 18552 1
+ 5 19993
= 19992 19994
all 19995
spec 34 19918 2085
spec 19996 51 19997
spec 19991 19928 19998
+ 19928 51
+ 19918 20000
+ 19945 51
+ 563 20002
= 20003 19989
= 20002 1
+ 51 19927
+ 19918 20006
spec 19991 19927 19998
+ 19927 51
+ 19918 20009
+ 19944 51
+ 563 20011
= 20012 19989
= 20011 1
+ 51 19919
+ 19918 20015
spec 19991 19919 19998
+ 19919 51
+ 19918 20018
+ 564 51
+ 563 20020
= 20021 19989
+ 564 1
+ 1 564
= 20023 20024
spec 15 19919 2085
spec 20025 51 20026
refl 20019
law 20028
subst 20022 20018 20015 20027 20029
+ 19944 1
+ 563 20023
= 20031 20032
+ 18552 5
+ 20034 1
= 20035 19992
all 20036
spec 23 19918 2085
spec 20037 19919 20038
spec 20033 51 20039
subst 20014 20019 20016 20030 20040
subst 20014 20016 20006 20017 20041
refl 20010
law 20043
subst 20013 20009 20006 20042 20044
+ 19945 1
+ 563 20031
= 20046 20047
spec 20037 19927 20038
spec 20048 51 20049
subst 20005 20010 20007 20045 20050
subst 20005 20007 19986 20008 20051
refl 20001
law 20053
subst 20004 20000 19986 20052 20054
+ 19946 1
+ 563 20046
= 20056 20057
spec 20037 19928 20038
spec 20058 51 20059
subst 19985 20001 19987 20055 20060
subst 19985 19987 19977 19999 20061
refl 19981
law 20063
subst 19984 19980 19977 20062 20064
+ 19947 1
+ 5 20056
= 20066 20067
spec 22 19929 16631
spec 20068 51 20069
subst 19976 19981 19978 20065 20070
subst 19976 19978 19968 19979 20071
refl 19972
law 20073
subst 19975 19971 19968 20072 20074
+ 19948 1
+ 5 20066
= 20076 20077
spec 22 19930 16631
spec 20078 51 20079
subst 19967 19972 19969 20075 20080
subst 19967 19969 19959 19970 20081
refl 19963
law 20083
subst 19966 19962 19959 20082 20084
+ 19949 1
+ 5 20076
= 20086 20087
spec 22 19931 16631
spec 20088 51 20089
subst 19958 19963 19960 20085 20090
subst 19958 19960 19933 19961 20091
refl 19954
law 20093
subst 19957 19953 19933 20092 20094
+ 19950 1
+ 51 20086
= 20096 20097
spec 8607 19932 8608
spec 20098 51 20099
subst 19952 19954 19934 20095 20100
s 19933
= 1 19951
+ 19933 0
s 20104
+ 19950 0
s 20106
= 20107 193
add0 19933
law 20109
refl 20105
law 20111
subst 20108 20104 19933 20110 20112
addS 19933 0
law 20114
subst 19952 20105 20102 20113 20115
refl 19943
law 20117
subst 20103 19943 20102 20116 20118
= 19940 193
= 19939 1
+ 1 19918
+ 1 20122
+ 51 20123
* 456 20124
+ 5 563
+ 5 20126
+ 51 20127
* 8603 20128
= 20129 1
+ 1 19928
+ 20124 20131
+ 5 19945
+ 20128 20133
= 20134 1
+ 20123 20131
+ 51 20136
+ 20127 20133
+ 51 20138
= 20139 456
= 20138 1
+ 20122 20131
+ 1 20142
+ 20126 20133
+ 5 20144
= 20145 8
= 20144 1
+ 19918 20131
+ 1 20148
+ 563 20133
+ 5 20150
= 20151 8
+ 563 8
+ 5 19989
= 20153 20154
spec 19996 1 19997
spec 20155 19928 20156
refl 20149
law 20158
subst 20152 20148 19930 20157 20159
+ 20126 1
= 20161 20154
spec 22 19918 16631
spec 20162 20131 20163
subst 20147 20149 19931 20160 20164
refl 20143
law 20166
subst 20146 20142 19931 20165 20167
+ 20127 1
+ 5 20161
= 20169 20170
spec 22 20122 16631
spec 20171 20131 20172
subst 20141 20143 19932 20168 20173
refl 20137
law 20175
subst 20140 20136 19932 20174 20176
+ 20128 1
+ 51 20169
= 20178 20179
spec 8607 20123 8608
spec 20180 20131 20181
subst 20135 20137 19933 20177 20182
* 51 20124
* 1 20124
+ 20184 20185
* 51 20128
* 5 20128
+ 20187 20188
= 20189 1
+ 20124 20185
+ 20128 20188
= 20192 20178
= 20188 1
* 1 20123
+ 52 20195
* 5 20127
+ 6228 20197
= 20198 1
+ 1 20195
+ 5 20197
= 20201 8
= 20197 1
* 1 20122
+ 19918 20204
* 5 20126
+ 563 20206
= 20207 19989
* 5 8
+ 563 59
= 20209 20210
spec 73 1 16730
spec 20211 19918 20212
refl 20205
law 20214
subst 20208 20204 19927 20213 20215
spec 20211 20122 20212
subst 20203 20205 19928 20216 20217
refl 20200
law 20219
subst 20202 20195 19928 20218 20220
+ 1 20197
= 20198 20222
refl 20196
law 20224
subst 20223 52 1 6231 20225
subst 20199 20200 20131 20221 20226
spec 16744 20123 16745
subst 20194 20196 20131 20227 20228
refl 20191
law 20230
subst 20193 20185 20131 20229 20231
+ 1 20188
= 20189 20233
= 20187 1
* 51 20123
+ 18708 20236
* 51 20127
+ 18708 20238
= 20239 1
+ 51 20236
+ 51 20238
= 20242 456
= 20238 1
* 51 20122
+ 55 20245
* 51 20126
+ 238 20247
= 20248 1
+ 1 20245
+ 5 20247
= 20251 8
= 20247 1
* 51 19918
+ 55 20254
* 51 563
+ 238 20256
= 20257 1
+ 1 20254
+ 5 20256
= 20260 8
spec 56 19918 2085
refl 20259
law 20263
subst 20261 20254 19918 20262 20264
+ 1 20256
= 20257 20266
refl 20255
law 20268
subst 20267 55 1 10754 20269
subst 20258 20259 20122 20265 20270
spec 10206 1 10207
spec 10205 19918 20272
subst 20253 20255 20122 20271 20273
refl 20250
law 20275
subst 20252 20245 20122 20274 20276
+ 1 20247
= 20248 20278
refl 20246
law 20280
subst 20279 55 1 10754 20281
subst 20249 20250 20123 20277 20282
spec 10205 20122 20272
subst 20244 20246 20123 20283 20284
refl 20241
law 20286
subst 20243 20236 20123 20285 20287
+ 1 20238
= 20239 20289
refl 20237
law 20291
subst 20290 18708 51 18723 20292
subst 20240 20241 20124 20288 20293
spec 18730 20123 18731
subst 20235 20237 20124 20294 20295
refl 20186
law 20297
subst 20234 20184 20124 20296 20298
subst 20190 20191 20132 20232 20299
spec 8969 1 8970
spec 8968 20124 20301
subst 20130 20186 20132 20300 20302
subst 20130 20132 19933 20183 20303
* 456 19935
* 8603 19938
= 20306 8966
= 19938 1
* 456 456
* 8603 8603
= 20310 1
+ 456 20122
spec 8606 20122 19167
* 1 456
+ 18728 20314
* 51 8603
* 5 8603
+ 20316 20317
= 20318 1
+ 456 20314
+ 8603 20317
= 20321 8604
= 20317 1
+ 52 19918
+ 6228 563
+ 1 563
= 20325 20326
refl 20324
law 20328
subst 20327 52 1 6231 20329
spec 16744 1 16745
subst 20323 20324 20122 20330 20331
refl 20320
law 20333
subst 20322 20314 20122 20332 20334
+ 1 20317
= 20318 20336
= 20316 1
+ 18708 238
= 20339 1
+ 51 55
+ 51 238
= 20342 456
refl 20341
law 20344
subst 20343 55 1 10754 20345
+ 1 238
= 20339 20347
refl 18729
law 20349
subst 20348 18708 51 18723 20350
subst 20340 20341 456 20346 20351
spec 18730 1 18731
subst 20338 18729 456 20352 20353
refl 20315
law 20355
subst 20337 18728 456 20354 20356
subst 20319 20320 20312 20335 20357
spec 8968 456 20301
subst 20311 20315 20312 20358 20359
subst 20311 20312 20124 20313 20360
* 456 193
* 8603 6
= 20363 8966
refl 20362
law 20365
subst 20364 193 456 19190 20366
* 1 6
= 19938 20368
refl 19935
law 20370
subst 20369 193 456 19190 20371
subst 20308 20362 20309 20367 20372
subst 20308 20309 20124 20361 20373
refl 20305
law 20375
subst 20307 19935 20124 20374 20376
* 1 19938
= 19939 20378
refl 19936
law 20380
subst 20379 193 456 19190 20381
subst 20121 20305 20125 20377 20382
subst 20121 20125 19933 20304 20383
refl 19937
law 20385
subst 20120 19936 19933 20384 20386
subst 19942 20102 19943 20119 20387
subst 19942 19943 19934 20101 20388
subst 19941 19937 19934 20389 20386
+ 51 456
+ 51 20122
* 20391 20392
+ 51 8603
+ 51 20126
* 20394 20395
= 20396 1
+ 1 20131
+ 51 20398
+ 20392 20399
+ 5 20133
+ 51 20401
+ 20395 20402
= 20403 1
+ 20122 20399
+ 51 20405
+ 20126 20402
+ 51 20407
= 20408 456
= 20407 1
+ 19918 20399
+ 1 20411
+ 563 20402
+ 5 20413
= 20414 8
= 20413 1
+ 19918 20398
+ 51 20417
+ 563 20401
+ 51 20419
= 20420 456
= 20419 1
spec 20155 20131 20156
subst 20422 20149 19931 20160 20423
refl 20418
law 20425
subst 20421 20417 19931 20424 20426
spec 19991 20398 19998
subst 20416 20418 19959 20427 20428
refl 20412
law 20430
subst 20415 20411 19959 20429 20431
spec 20162 20399 20163
subst 20410 20412 19960 20432 20433
subst 20410 19960 19933 19961 20434
refl 20406
law 20436
subst 20409 20405 19933 20435 20437
+ 20395 1
+ 51 20161
= 20439 20440
spec 8607 20122 8608
spec 20441 20399 20442
subst 20404 20406 19934 20438 20443
* 51 20392
* 456 20392
+ 20445 20446
* 51 20395
* 8603 20395
+ 20448 20449
= 20450 1
+ 20392 20446
+ 20395 20449
= 20453 20439
= 20449 1
+ 1 19927
+ 20392 20456
+ 5 19944
+ 20395 20458
= 20459 1
+ 20122 20456
+ 51 20461
+ 20126 20458
+ 51 20463
= 20464 456
= 20463 1
+ 19918 20456
+ 1 20467
+ 563 20458
+ 5 20469
= 20470 8
spec 20155 19927 20156
refl 20468
law 20473
subst 20471 20467 20131 20472 20474
spec 20162 20456 20163
subst 20466 20468 20398 20475 20476
refl 20462
law 20478
subst 20465 20461 20398 20477 20479
spec 20441 20456 20442
subst 20460 20462 20399 20480 20481
* 1 20392
+ 20445 20483
* 5 20395
+ 20448 20485
= 20486 1
+ 20392 20483
+ 20395 20485
= 20489 20439
= 20485 1
+ 52 20204
+ 6228 20206
= 20493 1
+ 1 20204
+ 5 20206
= 20496 8
refl 20495
law 20498
subst 20497 20204 19927 20213 20499
+ 1 20206
= 20493 20501
refl 20492
law 20503
subst 20502 52 1 6231 20504
subst 20494 20495 20456 20500 20505
spec 16744 20122 16745
subst 20491 20492 20456 20506 20507
refl 20488
law 20509
subst 20490 20483 20456 20508 20510
+ 1 20485
= 20486 20512
= 20448 1
+ 18708 20245
+ 18708 20247
= 20516 1
+ 51 20245
+ 51 20247
= 20519 456
refl 20518
law 20521
subst 20520 20245 20122 20274 20522
= 20516 20278
refl 20515
law 20525
subst 20524 18708 51 18723 20526
subst 20517 20518 20392 20523 20527
spec 18730 20122 18731
subst 20514 20515 20392 20528 20529
refl 20484
law 20531
subst 20513 20445 20392 20530 20532
subst 20487 20488 20457 20511 20533
spec 8968 20392 20301
subst 20455 20484 20457 20534 20535
subst 20455 20457 20399 20482 20536
refl 20452
law 20538
subst 20454 20446 20399 20537 20539
+ 1 20449
= 20450 20541
refl 20447
law 20543
subst 20542 20445 20392 20530 20544
subst 20451 20452 20400 20540 20545
* 20394 1
+ 55 8966
= 20547 20548
spec 8969 456 8970
spec 20549 20392 20550
subst 20397 20447 20400 20546 20551
subst 20397 20400 19934 20444 20552
* 193 1
s 20554
* 20391 20555
* 20394 19924
= 20557 20547
= 19924 1
+ 20122 51
+ 20126 51
= 20561 1
+ 51 19918
+ 1 20563
spec 18069 19918 18071
+ 19918 51
+ 1 20566
+ 563 51
+ 5 20568
= 20569 8
= 19989 20326
spec 15 19918 2085
spec 20571 51 20572
refl 20567
law 20574
subst 20570 20566 20563 20573 20575
spec 20162 51 20163
subst 20562 20567 20564 20576 20577
subst 20562 20564 20392 20565 20578
s 20122
= 1 20561
+ 20122 0
s 20582
+ 20126 0
s 20584
= 20585 193
add0 20122
law 20587
refl 20583
law 20589
subst 20586 20582 20122 20588 20590
addS 20122 0
law 20592
subst 20562 20583 20580 20591 20593
refl 20560
law 20595
subst 20581 20560 20580 20594 20596
= 19924 193
= 19923 1
* 456 1
* 8603 5
= 20601 1
+ 55 19918
+ 238 563
= 20604 20326
refl 20603
law 20606
subst 20605 55 1 10754 20607
spec 8968 1 20301
subst 20602 20603 20122 20608 20609
= 19923 64
refl 20554
law 20612
subst 20611 193 456 19190 20613
subst 20599 20600 20122 20610 20614
refl 20555
law 20616
subst 20598 20554 20122 20615 20617
subst 20559 20580 20560 20597 20618
subst 20559 20560 20392 20579 20619
refl 20556
law 20621
subst 20558 20555 20392 20620 20622
* 1 19924
= 19925 20624
s 193
= 13668 1
+ 456 51
+ 8603 51
= 20629 1
+ 51 19171
+ 51 19143
= 20632 456
refl 20631
law 20634
subst 20633 19171 456 19173 20635
spec 8606 51 19167
subst 20630 20631 20391 20636 20637
s 456
= 1 20629
+ 456 0
s 20641
+ 8603 0
s 20643
= 20644 193
add0 456
law 20646
refl 20642
law 20648
subst 20645 20641 456 20647 20649
addS 456 0
law 20651
subst 20630 20642 20639 20650 20652
refl 20628
law 20654
subst 20640 20628 20639 20653 20655
= 13668 193
refl 20626
law 20658
subst 20657 193 456 19190 20659
subst 20627 20639 20628 20656 20660
subst 20627 20628 20391 20638 20661
* 20626 20555
refl 20663
law 20664
subst 20625 20626 20391 20662 20665
subst 19926 20556 20393 20623 20666
subst 19926 20393 19934 20553 20667
subst 19926 19934 19937 20390 20668
subst 19921 193 5 19922 20669
mp 19914 19915 20670
intro 20671
mp 19911 2085 20672
intro 20673
gen 20674
mp 196 19905 20675
intro 20676
dne 20677
intro 20678
gen 20679
mp 571 19903 20680
intro 20681
spec 6286 1 6287
mp 469 20683 2085
mp 4328 20684 4370
intro 20685
mp 192 4382 20686
intro 20687
gen 20688
mp 562 20682 20689
intro 20690
imp 549 89
all 20692
= 15338 17
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
imp 834 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
* 193 5
spec 539 20704 2085
spec 20703 17 20705
imp 842 89
all 20707
imp 20708 89
spec 20707 1 2085
imp 15345 842
* 604 1
+ 20712 5
= 20713 375
imp 20714 89
all 20715
imp 20716 89
imp 20717 89
imp 13161 20718
imp 20719 89
imp 20720 13170
all 20721
= 542 337
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 263 20727
imp 20728 89
= 337 265
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
imp 263 20734
imp 20735 89
imp 20729 20736
all 20737
all 20738
spec 553 112 2085
spec 20739 17 20740
spec 20722 5 20741
spec 20711 1 20742
mp 549 20743 2085
mp 272 20710 20744
intro 20745
mp 20709 2085 20746
intro 20747
gen 20748
mp 20693 20706 20749
intro 20750
dne 20751
gen 20752
gen 20753
gen 20754
mp 560 20691 20755
intro 20756
mp 548 2085 15484
intro 20758
dne 20759
mp 263 2085 20760
mp 546 2085 2085
intro 20762
intro 20763
mp 548 2085 20764
intro 20765
dne 20766
spec 687 1 2085
= 1 15497
subst 20769 542 127 2085 15505
subst 11625 542 265 15506 20770
mp 266 20768 20771
intro 20772
mp 689 2085 20773
intro 20774
gen 20775
mp 545 20767 20776
intro 20777
dne 20778
mp 269 20761 20779
intro 20780
intro 20781
gen 20782
gen 20783
gen 20784
gen 20785
mp 554 20757 20786
intro 20787
= 528 168
imp 20789 89
all 20790
imp 20791 89
imp 20792 89
imp 526 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
imp 538 20798
all 20799
= 7 168
imp 20801 89
all 20802
imp 20803 89
+ 1403 5
= 20805 0
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20804 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
ind 538
+ 58 0
= 20817 0
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 460 20822
imp 20823 89
spec 20813 0 2085
mp 460 2085 19112
* 193 0
+ 20827 0
= 20828 0
spec 20819 0 2085
* 6 0
+ 20831 0
= 20832 1
mul0 193
law 20834
add0 20827
law 20836
subst 20833 20827 0 20835 20837
mp 20829 20830 20838
intro 20839
mp 20821 20826 20840
intro 20841
mp 20824 20825 20842
intro 20843
mp 20815 20816 20844
+ 789 5
= 20846 373
imp 20847 89
all 20848
imp 20849 89
imp 20850 89
imp 5767 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
mp 532 2085 2085
intro 20857
intro 20858
mp 534 2085 20859
intro 20860
dne 20861
+ 7756 5
= 20863 335
imp 20864 89
all 20865
imp 20866 89
imp 20867 89
imp 18312 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
= 6 373
imp 20874 89
= 4926 335
imp 20876 89
all 20877
imp 20878 89
+ 789 168
= 20880 373
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
imp 20879 20885
imp 20886 89
spec 20871 6 2085
imp 19142 89
imp 20889 4986
imp 12252 20890
spec 210 6 2085
spec 20891 373 20892
mp 14694 20893 2085
mp 20875 20894 2085
mp 20879 2085 20895
+ 527 6
= 20897 168
spec 20882 1 2085
+ 786 168
= 20900 1
s 528
s 15527
= 20903 193
refl 20902
law 20905
subst 20904 528 17 2085 20906
addS 527 5
law 20908
subst 20901 20902 168 20907 20909
mp 20898 20899 20910
intro 20911
mp 20884 20896 20912
intro 20913
mp 20887 20888 20914
intro 20915
mp 20873 2085 20916
intro 20917
+ 789 0
= 20919 373
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
imp 7618 20924
imp 20925 89
spec 20871 0 2085
spec 460 112 2085
mp 7618 2085 20928
* 373 193
+ 20930 0
= 20931 168
spec 20921 193 2085
+ 15930 0
= 20934 1
+ 527 373
= 15775 1
+ 64 1
+ 64 168
= 20938 20939
= 1 335
= 1 168
refl 6
law 20943
subst 20942 6 373 2085 20944
refl 373
law 20946
subst 20941 373 6 20945 20947
+ 58 6
refl 20949
law 20950
subst 20940 6 373 20948 20951
subst 20937 20897 168 20910 20952
mulS 373 1
law 20954
add0 20930
law 20956
subst 20935 20930 20936 20955 20957
subst 20935 20936 168 20953 20958
mp 20932 20933 20959
intro 20960
mp 20923 20929 20961
intro 20962
mp 20926 20927 20963
intro 20964
mp 20873 2085 20965
intro 20966
mp 20875 20918 20967
intro 20968
dne 20969
mp 20873 2085 20970
intro 20971
gen 20972
mp 531 20862 20973
intro 20974
dne 20975
intro 20976
mp 534 2085 15666
intro 20978
dne 20979
mp 526 20977 20980
mp 20856 2085 20981
intro 20982
gen 20983
mp 537 2085 20984
intro 20985
dne 20986
intro 20987
gen 20988
mp 20800 20845 20989
gen 20990
mp 540 20788 20991
intro 20992
imp 4991 508
imp 469 20994
all 20995
imp 20996 512
imp 20997 89
imp 20998 89
imp 469 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 520 21004
all 21005
imp 4301 508
imp 469 21007
all 21008
imp 21009 200
imp 21010 89
imp 21011 89
imp 469 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
ind 520
= 59 168
imp 21019 89
all 21020
imp 21021 89
imp 4301 21022
imp 469 21023
all 21024
imp 102 89
imp 21025 21026
imp 21027 89
imp 21028 89
imp 460 21029
imp 21030 89
spec 21015 193 2085
= 456 0
imp 21033 89
all 21034
imp 21035 89
spec 181 0 2085
imp 108 469
imp 465 21038
all 21039
spec 125 51 2085
spec 21040 1 21041
spec 21039 0 21042
mp 469 21043 2085
mp 4301 21044 2085
mp 21036 21037 21045
intro 21046
dne 21047
intro 21048
intro 21049
gen 21050
mp 21025 2085 21051
mp 102 21052 15320
intro 21053
mp 21028 20826 21054
intro 21055
mp 21031 21032 21056
intro 21057
mp 21017 21018 21058
= 8 335
imp 21060 89
all 21061
imp 21062 89
imp 21063 508
imp 469 21064
all 21065
imp 853 89
imp 21066 21067
imp 21068 89
imp 21069 89
imp 469 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
* 5 168
= 456 21076
imp 21077 89
all 21078
imp 21079 89
* 17 373
= 59 21081
imp 21082 89
all 21083
imp 21084 89
imp 4991 21085
imp 469 21086
all 21087
= 113 21076
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
imp 21088 21093
imp 21094 89
imp 21095 89
imp 21080 21096
imp 21097 89
spec 21073 20368 2085
= 456 168
imp 21100 89
all 21101
imp 21102 89
spec 476 1 2085
spec 475 6 21104
mp 469 21105 2085
spec 460 5 2085
mp 21103 21106 21107
mp 21080 2085 21108
imp 20942 89
= 70 112
imp 21111 89
all 21112
imp 21113 89
= 70 148
imp 21115 89
all 21116
imp 21117 89
imp 21114 21118
spec 489 1 2085
spec 488 5 21120
spec 21119 168 21121
imp 587 639
imp 469 21123
spec 21124 1 2085
mp 469 21125 2085
spec 491 17 18434
spec 209 168 16018
mp 4991 21128 2085
mp 21110 21129 2085
mp 526 21127 21130
mp 504 21126 21131
mp 508 21122 21132
mp 21085 2085 21133
intro 21134
= 64 21076
spec 21083 5 2085
= 10315 21081
subst 3152 1 168 2085 3423
* 1 373
= 527 21140
spec 66 168 2085
spec 21141 5 21142
subst 21138 168 1 21139 21143
mp 21136 21137 21144
intro 21145
mp 21085 2085 21146
intro 21147
mp 21110 21135 21148
intro 21149
dne 21150
intro 21151
intro 21152
gen 21153
mp 21088 2085 21154
= 8 21076
imp 21156 89
all 21157
imp 21158 89
spec 14485 1 14486
spec 16170 20368 21160
mp 121 21161 2085
spec 499 1 2085
spec 498 6 21163
mp 21103 21164 21107
mp 21159 21162 21165
mp 21092 21155 21166
intro 21167
mp 21095 21109 21168
intro 21169
mp 21098 21099 21170
intro 21171
intro 21172
mp 121 2085 2085
intro 21174
intro 21175
mp 513 2085 21176
intro 21177
dne 21178
mp 121 21173 21179
intro 21180
mp 511 2085 2085
intro 21182
intro 21183
mp 513 2085 21184
intro 21185
dne 21186
mp 511 21181 21187
intro 21188
mp 514 2085 2085
intro 21190
intro 21191
mp 516 2085 21192
intro 21193
dne 21194
mp 514 21189 21195
intro 21196
mp 516 2085 14655
intro 21198
dne 21199
mp 469 21197 21200
intro 21201
mp 517 21202 2085
mp 21075 2085 21203
intro 21204
gen 21205
mp 519 2085 21206
intro 21207
dne 21208
intro 21209
gen 21210
mp 21006 21059 21211
gen 21212
mp 522 20993 21213
intro 21214
+ 16684 1
= 21216 69
imp 21217 89
all 21218
imp 21219 89
= 25 16684
imp 21221 89
all 21222
imp 21223 89
= 113 17453
imp 21225 89
all 21226
imp 21227 89
+ 17453 1
= 21229 5
imp 21230 89
all 21231
imp 21232 89
imp 21233 121
imp 21228 21234
spec 16171 6228 16172
spec 21235 59 21236
= 5 6228
spec 3149 6228 3150
= 1 16684
refl 6228
law 21241
subst 21240 6228 5 16702 21242
mp 21238 21239 21243
mp 21224 21237 21244
= 21229 148
imp 21246 89
all 21247
imp 21248 89
imp 469 21249
imp 5501 21250
= 147 17464
imp 21252 89
all 21253
imp 21254 89
imp 108 21255
imp 5557 21256
all 21257
= 2746 112
imp 21259 89
all 21260
imp 21261 89
+ 6402 1
= 21263 148
imp 21264 89
all 21265
imp 21266 89
imp 108 21267
imp 21262 21268
all 21269
all 21270
spec 157 5 2085
spec 21271 5 21272
spec 21258 51 21273
spec 21251 1 21274
mp 5936 21275 14688
mp 469 21276 2085
mp 21220 21245 21277
intro 21278
gen 21279
gen 21280
mp 500 21215 21281
intro 21282
+ 19145 1
= 21284 19143
imp 21285 89
all 21286
imp 21287 89
= 9040 18
imp 21289 89
all 21290
imp 21291 89
imp 21292 16168
all 21293
spec 166 5 2085
spec 21294 1 21295
spec 164 51 21296
= 169 19143
imp 21298 89
all 21299
imp 21300 89
= 21284 168
imp 21302 89
all 21303
imp 21304 89
+ 17597 1
= 21306 373
imp 21307 89
all 21308
imp 21309 89
= 21306 5
imp 21311 89
all 21312
imp 21313 89
imp 12252 21314
imp 21310 21315
+ 16839 1
= 21317 17
imp 21318 89
all 21319
imp 21320 89
= 21317 5
imp 21322 89
all 21323
imp 21324 89
imp 108 21325
imp 21321 21326
all 21327
spec 125 19143 2085
spec 21328 6 21329
spec 21316 19171 21330
= 19143 6
imp 19147 21314
spec 110 19143 2085
spec 21333 6 21334
subst 20942 6 8603 19160 20944
subst 19147 8603 6 21336 19144
mp 21332 21335 21337
mp 21305 21331 21338
= 7 19143
imp 21340 89
all 21341
imp 21342 89
= 374 168
imp 21344 89
all 21345
imp 21346 89
imp 186 12252
imp 21347 21348
spec 12257 193 12258
spec 21349 19171 21350
mp 173 21351 2085
= 193 19171
imp 19170 186
spec 110 193 2085
spec 21354 19171 21355
subst 19174 19171 456 19173 19188
subst 19170 456 19171 21357 19190
mp 21353 21356 21358
mp 21343 21352 21359
mp 21301 21339 21360
mp 21288 21297 21361
intro 21362
gen 21363
gen 21364
mp 493 21283 21365
intro 21366
= 10051 572
imp 21368 89
all 21369
imp 21370 89
* 112 64
= 21372 69
spec 21369 64 2085
* 127 6397
= 21375 1
* 478 5
* 17464 17
= 21378 10315
refl 21377
law 21380
subst 21379 478 17 2085 21381
= 1 21378
spec 10036 1 10037
spec 17499 5 21384
subst 21383 21377 21372 21385 21381
subst 21376 21377 69 21382 21386
mp 21373 21374 21387
intro 21388
mp 21371 2085 21389
intro 21390
gen 21391
mp 481 2085 21392
intro 21393
dne 21394
intro 21395
gen 21396
gen 21397
gen 21398
mp 490 21367 21399
intro 21400
+ 18708 1
= 21402 69
imp 21403 89
all 21404
imp 21405 89
= 456 18708
imp 21407 89
all 21408
imp 21409 89
= 21402 5
imp 21411 89
all 21412
imp 21413 89
imp 21414 469
imp 21410 21415
spec 21040 18708 21041
spec 21416 59 21417
= 51 18708
= 51 1
imp 21420 469
spec 110 51 2085
spec 21421 18708 21422
= 1 18708
refl 18708
law 21425
subst 21424 18708 51 18723 21426
mp 21419 21423 21427
mp 21410 21418 21428
= 21402 148
imp 21430 89
all 21431
imp 21432 89
imp 469 21433
imp 716 21434
= 16228 17464
imp 21436 89
all 21437
imp 21438 89
imp 108 21439
imp 583 21440
all 21441
spec 16243 5 16244
spec 21442 51 21443
spec 21435 1 21444
mp 465 21445 2085
mp 469 21446 2085
mp 21406 21429 21447
intro 21448
intro 21449
gen 21450
gen 21451
mp 477 21401 21452
intro 21453
imp 97 460
spec 175 0 2085
spec 21455 1 21456
mp 97 21457 4334
gen 21458
mp 461 21454 21459
intro 21460
= 51 245
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
imp 243 21466
imp 21467 89
= 51 265
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
imp 263 21473
imp 21474 89
= 51 284
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
imp 282 21480
imp 21481 89
imp 21475 21482
imp 440 21483
all 21484
all 21485
imp 21468 89
imp 21486 21487
imp 21488 89
imp 21489 89
imp 21468 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
spec 453 51 2085
s 18708
= 237 21497
imp 21498 89
all 21499
imp 21500 89
* 1 21497
+ 21502 51
= 51 21503
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 21501 21508
imp 21509 89
* 168 51
s 21511
= 7 21512
imp 21513 89
all 21514
imp 21515 89
* 1 21512
+ 21517 5
= 51 21518
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 21516 21523
imp 21524 89
* 276 51
s 21526
= 275 21527
imp 21528 89
all 21529
imp 21530 89
* 1 21527
+ 21532 273
= 51 21533
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
imp 21531 21538
imp 21539 89
imp 21525 21540
imp 440 21541
all 21542
all 21543
imp 21510 89
imp 21544 21545
imp 21546 89
imp 21547 89
imp 21510 21548
imp 21549 89
spec 21493 51 2085
+ 236 0
= 21552 21497
spec 21499 0 2085
= 21552 1
+ 51 51
= 1 21497
= 21497 1
= 1 21556
= 21556 1
+ 51 0
s 21561
= 21562 193
refl 21562
law 21564
subst 21563 21561 51 5775 21565
addS 51 0
law 21567
subst 21560 21562 236 21566 21568
refl 21556
law 21570
subst 21559 21556 236 21569 21571
= 21497 193
refl 21497
law 21574
subst 21573 18708 51 18723 21575
subst 21558 236 21556 21572 21576
subst 21557 21497 21556 21577 21575
+ 21556 0
add0 21556
law 21580
= 21552 19176
refl 21552
law 21583
subst 21582 236 21556 21572 21584
subst 21555 21579 21556 21581 21585
subst 21555 21556 21497 21578 21586
mp 21553 21554 21587
intro 21588
mp 21501 2085 21589
* 0 21497
+ 21591 51
= 51 21592
spec 21505 0 2085
= 1 21592
= 21592 1
+ 0 51
spec 3 51 2085
= 21592 19171
= 21591 1
* 0 21556
spec 49 21556 2085
= 21591 48
refl 21591
law 21604
subst 21603 21497 21556 21577 21605
subst 21600 21601 0 21602 21606
refl 21592
law 21608
subst 21599 21591 0 21607 21609
subst 21596 21597 51 21598 21610
subst 21595 21592 51 21611 21609
mp 21593 21594 21612
intro 21613
mp 21507 21590 21614
intro 21615
mp 21510 2085 21616
mp 21544 2085 14738
mp 21510 21618 21616
intro 21619
mp 21547 21617 21620
intro 21621
mp 21550 21551 21622
intro 21623
mp 21495 21496 21624
intro 21625
mp 455 21461 21626
intro 21627
intro 4337
mp 232 2085 21629
spec 12257 1 12258
spec 18206 5 21631
mp 186 21632 2085
mp 204 21633 2085
mp 5931 14724 21634
intro 21635
dne 21636
intro 21637
mp 430 21630 21638
intro 21639
intro 21640
gen 21641
gen 21642
mp 436 21628 21643
intro 21644
imp 117 89
= 221 220
* 112 193
= 220 21648
imp 21649 5032
imp 1770 21650
= 21648 221
= 112 5
imp 21652 21653
imp 16168 21654
all 21655
spec 226 5 2085
spec 21656 17 21657
spec 21651 1 21658
imp 21067 587
spec 206 17 2085
spec 21660 5 21661
mp 21646 21662 2085
mp 598 21659 21663
* 112 6
= 1 21665
refl 220
law 21667
subst 21666 220 221 2085 21668
mp 21647 21664 21669
subst 5492 5 17 21670 5753
mp 37 2085 21671
intro 21672
= 21648 220
imp 21674 5030
imp 132 21675
* 127 193
= 21677 221
= 127 5
imp 21678 21679
imp 14482 21680
all 21681
spec 226 17 2085
spec 21682 5 21683
spec 21676 1 21684
mp 117 21685 2085
mp 222 21686 2085
mp 37 2085 21687
intro 21688
mp 21646 21673 21689
intro 21690
dne 21691
intro 21692
gen 21693
gen 21694
gen 21695
mp 230 21645 21696
intro 21697
= 20368 0
= 127 128
= 1 6055
refl 5974
law 21702
subst 21701 5974 112 17604 21703
subst 21700 0 1 4370 21704
subst 6388 113 17 2085 21705
intro 21706
= 20938 0
= 10304 0
imp 21709 191
spec 218 64 2085
spec 21710 1 21711
+ 6397 5
= 21713 1
= 1 21076
mulS 1 5
law 21716
refl 20368
law 21718
subst 21715 20368 20938 21717 21719
subst 21714 20368 0 2085 21720
mp 21708 21712 21721
mp 191 21707 21722
intro 21723
+ 21665 20368
+ 21665 0
= 21725 21726
+ 1 21076
= 21728 19176
= 21076 0
imp 21729 21730
+ 1 21081
= 21732 13
= 21081 5
imp 21733 21734
all 21735
spec 46 20368 2085
spec 21736 0 21737
spec 21731 21665 21738
* 127 168
+ 21740 21076
= 21741 1
* 113 6
* 2186 168
= 21744 1
* 17 6
* 112 168
= 21747 1
+ 21740 0
= 1 21749
add0 21665
law 21751
refl 21726
law 21753
subst 21750 21726 21665 21752 21754
= 1 21740
refl 21665
law 21757
subst 21756 21665 21746 2085 21758
subst 21748 21665 21726 21755 21759
* 1 168
= 21744 21761
refl 21743
law 21763
subst 21762 113 17 2085 21764
subst 21745 21746 21726 21760 21765
+ 9538 112
+ 64 21767
+ 1 21768
= 1 21744
* 2188 8603
+ 5 127
* 21772 19127
= 21773 1
+ 1 64
+ 21775 21767
+ 19402 1
+ 5 10304
= 21777 21778
spec 22 64 16631
spec 21779 21767 21780
* 1 8603
* 112 8603
+ 21782 21783
* 5 19127
* 127 19127
+ 21785 21786
= 21787 1
+ 21775 21783
+ 19402 21786
= 21790 21777
= 21786 1
+ 112 9538
spec 3128 9538 3129
+ 17453 148
* 127 51
+ 21796 146
= 21797 1
+ 112 148
+ 127 146
= 21800 128
refl 21799
law 21802
subst 21801 148 9538 17974 21803
= 21797 19712
spec 53 112 2085
refl 21795
law 21807
subst 21805 17453 112 21806 21808
subst 21798 21799 21793 21804 21809
* 127 456
+ 21796 10051
= 21811 21812
spec 19480 51 19481
spec 21813 5 21814
subst 21792 21795 21793 21810 21815
subst 21792 21793 21767 21794 21816
refl 21789
law 21818
subst 21791 21783 21767 21817 21819
+ 1 21786
= 21787 21821
= 21785 1
+ 52 64
+ 6228 6397
+ 1 6397
= 21825 21826
refl 21824
law 21828
subst 21827 52 1 6231 21829
spec 16744 5 16745
subst 21823 21824 21775 21830 21831
refl 21784
law 21833
subst 21822 21782 21775 21832 21834
subst 21788 21789 21776 21820 21835
* 21772 1
+ 59 10051
= 21837 21838
spec 79 112 16755
spec 21839 8603 21840
subst 21774 21784 21776 21836 21841
subst 21774 21776 21769 21781 21842
* 2188 6
* 21772 168
= 21845 21837
refl 21844
law 21847
subst 21846 6 8603 19160 21848
subst 21762 113 2188 3130 21764
subst 21745 21844 21771 21849 21850
subst 21745 21771 21769 21843 21851
subst 21770 21743 21769 21852 21764
+ 21767 21775
+ 9584 127
+ 21855 19402
= 21856 1
+ 64 112
+ 1 21858
+ 9538 21859
+ 6397 127
+ 5 21861
+ 9584 21862
= 21863 1
+ 9538 21858
+ 1 21865
+ 9584 21861
+ 5 21867
= 21868 8
+ 9584 10304
+ 6397 18586
= 21870 21871
spec 19604 64 19605
spec 21872 112 21873
refl 21866
law 21875
subst 21869 21865 21768 21874 21876
spec 19604 1 19605
spec 18588 21858 21878
subst 21864 21866 21769 21877 21879
+ 112 21775
+ 9538 21881
+ 127 19402
+ 9584 21883
= 21884 18586
= 21883 1
+ 112 64
+ 1 21887
+ 127 6397
+ 5 21889
= 21890 8
spec 3128 64 3129
refl 21888
law 21893
subst 21891 21887 21858 21892 21894
spec 17076 64 17077
subst 21886 21888 21859 21895 21896
refl 21882
law 21898
subst 21885 21881 21859 21897 21899
+ 21855 1
+ 9584 128
= 21901 21902
+ 9540 5
+ 21904 1
= 21905 19600
all 21906
spec 23 9538 2085
spec 21907 112 21908
spec 21903 21775 21909
subst 21857 21882 21860 21900 21910
subst 21857 21860 21769 21880 21911
+ 21767 20368
+ 21855 21076
= 21914 21901
= 21076 1
= 21076 59
subst 21917 6 8603 19160 21719
subst 21916 21782 21775 21832 21918
refl 21913
law 21920
subst 21915 20368 21775 21919 21921
= 21741 21728
= 21740 1
= 21740 10051
subst 21925 6 8603 19160 21758
subst 21924 21783 21767 21817 21926
refl 21725
law 21928
subst 21923 21665 21767 21927 21929
subst 21742 21913 21854 21922 21930
subst 21742 21854 21769 21912 21931
subst 21742 21769 21743 21853 21932
subst 21742 21743 21726 21766 21933
mp 21727 21739 21934
mp 21699 21724 21935
mp 5030 2085 21936
intro 21937
gen 21938
mp 116 2085 21939
intro 21940
dne 21941
intro 21942
intro 21943
gen 21944
gen 21945
gen 21946
mp 227 21698 21947
intro 21948
+ 5 193
= 21950 0
= 193 0
imp 21951 21952
imp 217 21953
all 21954
= 19176 0
imp 21956 231
ind 217
mp 21957 21958 21629
= 9 0
nz 8
law 21961
s 18
= 21963 1
+ 17 6
= 1 21965
addS 5 1
law 21967
refl 21950
law 21969
subst 21966 21950 9 21968 21970
subst 21964 21950 0 2085 21971
mp 21960 21962 21972
intro 21973
dne 21974
intro 21975
intro 21976
gen 21977
mp 21955 21959 21978
gen 21979
mp 219 21949 21980
intro 21981
spec 13649 1 13650
mp 108 21983 2085
mp 187 21984 2085
mp 186 21632 21985
mp 204 21986 2085
mp 5931 14724 21987
intro 21988
dne 21989
intro 21990
intro 21991
gen 21992
gen 21993
mp 215 21982 21994
intro 21995
spec 1763 1 2085
= 5125 1
= 1 133
refl 135
law 22000
subst 21999 135 17 2085 22001
subst 2189 17 135 22002 3125
= 5125 128
+ 51 2188
+ 112 193
+ 127 6
= 1 22007
= 22007 1
+ 112 456
+ 127 8603
= 22011 1
+ 51 113
+ 51 2186
= 22014 456
refl 22013
law 22016
subst 22015 113 2188 3130 22017
+ 127 456
+ 51 128
= 22019 22020
spec 17067 51 17068
spec 22021 1 22022
subst 22012 22013 22005 22018 22023
= 22007 128
refl 22006
law 22026
subst 22025 193 456 19190 22027
subst 22009 22010 22005 22024 22028
subst 22008 22006 22005 22029 22027
+ 17408 1
+ 16817 5
= 22032 1
+ 16817 1
= 22034 22020
spec 8607 112 8608
spec 22035 1 22036
subst 22033 22013 22005 22018 22037
= 5125 13
refl 374
law 22040
subst 22039 373 17408 17614 22041
subst 21998 22031 22005 22038 22042
subst 21998 22005 22006 22030 22043
subst 22004 193 5 19922 22044
subst 21998 135 17 22003 22045
mp 1728 21997 22046
intro 22047
mp 1765 2085 22048
intro 22049
gen 22050
mp 196 4383 22051
intro 22052
dne 22053
mp 1731 2085 22054
intro 22055
= 112 113
= 1 5974
refl 5966
law 22059
subst 22058 5966 17 19550 22060
subst 22057 0 1 4370 22061
subst 3730 25 5 2085 22062
mp 37 2085 22063
intro 22064
dne 22065
mp 1731 2085 22066
intro 22067
mp 192 22056 22068
intro 22069
dne 22070
mp 1731 2085 22071
intro 22072
gen 22073
mp 107 2085 22074
intro 22075
dne 22076
intro 22077
intro 22078
gen 22079
gen 22080
mp 211 21996 22081
intro 22082
imp 1314 4935
all 22084
imp 206 22085
all 22086
imp 97 89
imp 22088 4301
all 22089
ind 206
mp 97 2085 4334
intro 22092
dne 22093
intro 22094
gen 22095
mp 22090 22091 22096
spec 175 1 2085
spec 174 17 22098
spec 21660 1 2085
= 336 6
imp 22101 89
all 22102
imp 22103 89
imp 853 22104
spec 175 17 2085
spec 22105 1 22106
mp 121 22107 2085
subst 5038 193 5 19922 22108
mp 1731 2085 22109
intro 22110
mp 512 22100 22111
mp 504 22099 22112
subst 21063 193 5 19922 22113
mp 4190 2085 22114
intro 22115
gen 22116
mp 196 4383 22117
intro 22118
dne 22119
mp 4935 2085 22120
intro 22121
spec 97 6 2085
subst 4991 0 1 4370 22123
mp 4935 2085 22124
intro 22125
mp 192 22122 22126
intro 22127
dne 22128
intro 22129
gen 22130
intro 22131
gen 22132
mp 22087 22097 22133
mp 207 22083 22134
intro 22135
imp 21952 89
= 6 193
imp 22138 89
all 22139
imp 22140 89
imp 22137 22141
imp 198 22142
all 22143
imp 231 89
= 0 193
imp 22146 89
all 22147
imp 22148 89
imp 22145 22149
ind 198
mp 231 2085 4337
intro 22152
dne 22153
intro 22154
mp 22150 22151 22155
= 193 193
spec 22139 1 2085
refl 193
law 22159
mp 22157 22158 22160
intro 22161
intro 22162
intro 22163
gen 22164
mp 22144 22156 22165
mp 199 22136 22166
intro 22167
spec 110 1 2085
spec 109 5 22169
subst 5492 5 1 2085 5753
mp 3152 22170 22171
mp 204 21633 22172
mp 5931 14724 22173
intro 22174
intro 22175
gen 22176
gen 22177
mp 190 22168 22178
intro 22179
nz 1
law 22181
= 21950 5964
+ 1 6
= 22184 19176
= 6 0
imp 22185 22186
+ 1 168
= 22188 13
= 168 5
imp 22189 22190
all 22191
spec 46 193 2085
spec 22192 0 22193
spec 22187 5 22194
= 21965 1
= 1 5966
refl 5964
law 22198
subst 22197 5964 5 6223 22199
subst 19126 5 5964 22200 2085
+ 17 8603
= 22202 1
+ 17 456
= 22204 19136
spec 16912 51 16913
spec 22205 1 22206
subst 22203 8605 19123 19134 22207
= 21965 25
subst 22209 193 456 19190 21970
subst 22196 18068 19123 22208 22210
subst 22196 19123 7 19165 22211
subst 22196 7 5964 22201 22212
mp 22183 22195 22213
mp 21952 22182 22214
mp 89 2085 22215
intro 22216
gen 22217
mp 179 2085 22218
intro 22219
dne 22220
intro 22221
gen 22222
mp 182 22180 22223
intro 22224
spec 21345 1 2085
+ 373 5
= 22227 193
= 1 135
refl 25
law 22230
subst 22229 25 5 2085 22231
subst 5492 5 25 22232 5753
= 22227 1
+ 51 42
s 25
s 135
= 1 22237
= 22237 1
+ 42 51
+ 5 112
+ 22241 51
= 22242 1
+ 1 19127
spec 18069 17 18071
+ 1 19145
+ 5 17597
= 22247 8
refl 22246
law 22249
subst 22248 19145 19127 19545 22250
+ 22241 1
= 22252 16910
spec 22 17 16631
spec 22253 51 22254
subst 22243 22246 22244 22251 22255
subst 22243 22244 22235 22245 22256
s 42
= 1 22242
+ 42 0
s 22260
+ 22241 0
s 22262
= 22263 193
add0 42
law 22265
refl 22261
law 22267
subst 22264 22260 42 22266 22268
addS 42 0
law 22270
subst 22243 22261 22258 22269 22271
refl 22240
law 22273
subst 22259 22240 22258 22272 22274
= 22237 193
spec 14492 1 14493
refl 22236
law 22278
subst 22276 25 42 22277 22279
subst 22239 22258 22240 22275 22280
subst 22239 22240 22235 22257 22281
subst 22238 22236 22235 22282 22279
+ 17408 5
= 22284 1
+ 51 135
= 22286 456
refl 19136
law 22288
subst 22287 25 42 22277 22289
= 22031 22013
spec 8607 17 8608
spec 22291 1 22292
subst 22285 19136 22235 22290 22293
= 22227 13
refl 169
law 22296
subst 22295 168 19127 19560 22297
subst 22234 19135 22235 22294 22298
subst 22234 22235 22236 22283 22299
subst 22228 25 5 22233 22300
mp 170 22226 22301
intro 22302
mp 21347 2085 22303
intro 22304
gen 22305
mp 107 2085 22306
intro 22307
dne 22308
intro 22309
gen 22310
gen 22311
mp 176 22225 22312
intro 22313
+ 113 5
= 22315 18
= 9040 113
= 2186 112
imp 22317 22318
= 14188 8
= 14187 5
imp 22320 22321
all 22322
spec 40 113 2085
spec 22323 17 22324
spec 22319 5 22325
+ 2186 17
= 22327 1
+ 1 22241
+ 133 5
= 1 22330
= 22330 1
+ 17 127
+ 22333 5
= 22334 1
+ 5 2188
spec 32 112 16928
+ 17 2186
= 22338 25
refl 16910
law 22340
subst 22339 113 2188 3130 22341
+ 22333 1
+ 17 128
= 22343 22344
spec 16590 112 16591
spec 22345 1 22346
subst 22335 16910 22336 22342 22347
subst 22335 22336 22329 22337 22348
= 22330 13
spec 3128 5 3129
refl 159
law 22352
subst 22350 135 22241 22351 22353
subst 22332 22252 22329 22349 22354
subst 22331 159 22329 22355 22353
+ 2188 5
+ 21772 17
= 22358 1
+ 1 135
+ 5 133
= 22361 8
refl 22360
law 22363
subst 22362 135 22241 22351 22364
+ 21772 1
= 22366 17075
spec 22 112 16631
spec 22367 5 22368
subst 22359 22360 22329 22365 22369
= 22327 42
refl 22315
law 22372
subst 22371 113 2188 3130 22373
subst 22328 22357 22329 22370 22374
subst 22328 22329 159 22356 22375
subst 22328 159 18 2085 22376
mp 22316 22326 22377
mp 114 2185 22378
intro 22379
mp 132 2085 22380
intro 22381
gen 22382
mp 162 2085 22383
intro 22384
dne 22385
intro 22386
gen 22387
gen 22388
gen 22389
mp 167 22314 22390
intro 22391
+ 10040 1
= 22393 146
imp 22394 89
all 22395
imp 22396 89
+ 10042 1
= 22398 10040
imp 22399 89
all 22400
imp 22401 89
+ 9538 10051
+ 10040 22403
= 22404 146
spec 22400 22403 2085
+ 9584 64
+ 10042 22407
= 22408 6431
= 1 16488
refl 698
law 22411
subst 22410 698 127 2085 22412
subst 11576 127 698 22413 11714
* 16488 5
+ 9584 22415
+ 10042 22416
* 16488 1
= 22417 22418
= 1 2186
refl 113
law 22421
subst 22420 113 17 2085 22422
subst 2189 17 113 22423 3125
= 22417 1
+ 9538 9540
+ 10080 22426
+ 64 22427
* 698 113
* 16488 2186
= 1 22430
= 22430 1
+ 5 234
* 22433 2188
+ 17 375
* 22435 21772
= 22436 1
+ 64 9538
+ 10080 9540
+ 22438 22439
+ 6397 9584
+ 7443 9557
+ 22441 22442
= 22443 1
+ 9538 22439
+ 64 22445
+ 9584 22442
+ 6397 22447
= 22448 10304
+ 9584 16562
+ 7443 18586
= 22450 22451
spec 19604 10080 19605
spec 22452 9540 22453
refl 22446
law 22455
subst 22449 22445 22427 22454 22456
+ 22441 1
= 22458 21871
spec 11217 9538 11218
spec 22459 22439 22460
subst 22444 22446 22428 22457 22461
* 5 2188
* 234 2188
+ 22463 22464
* 17 21772
* 375 21772
+ 22466 22467
= 22468 1
+ 22438 22464
+ 22441 22467
= 22471 22458
= 22467 1
+ 10088 10040
+ 7451 10042
= 22475 1
+ 10080 10040
+ 7443 10042
= 22478 16562
refl 22477
law 22480
subst 22479 10040 9540 10045 22481
+ 1 10042
= 22475 22483
refl 22474
law 22485
subst 22484 10088 10080 10093 22486
subst 22476 22477 22439 22482 22487
* 375 8
+ 7451 6380
= 22489 22490
spec 10168 1 10169
spec 22491 112 22492
subst 22473 22474 22439 22488 22493
refl 22470
law 22495
subst 22472 22464 22439 22494 22496
+ 1 22467
= 22468 22498
= 22466 1
+ 59 9538
+ 69 9584
= 22502 19424
refl 22501
law 22504
subst 22503 59 64 10318 22505
spec 72 112 10738
subst 22500 22501 22438 22506 22507
refl 22465
law 22509
subst 22499 22463 22438 22508 22510
subst 22469 22470 22440 22497 22511
* 22435 1
+ 70 6380
= 22513 22514
spec 10352 234 10353
spec 22515 2188 22516
subst 22437 22465 22440 22512 22517
subst 22437 22440 22428 22462 22518
* 22433 113
* 22435 2186
= 22521 22513
refl 22520
law 22523
subst 22522 113 2188 3130 22524
* 1 2186
= 22430 22526
spec 8708 5 8709
refl 22429
law 22529
subst 22527 698 22433 22528 22530
subst 22432 22520 22434 22525 22531
subst 22432 22434 22428 22519 22532
subst 22431 22429 22428 22533 22530
+ 10080 9538
+ 64 22535
+ 9540 22536
+ 7443 9584
+ 6397 22538
+ 9557 22539
= 22540 1
+ 9540 22535
+ 64 22542
+ 9557 22538
+ 6397 22544
= 22545 10304
= 22544 1
+ 9540 9538
+ 10080 22548
+ 9557 9584
+ 7443 22550
= 22551 16562
+ 9557 1
+ 1 9557
= 22553 22554
spec 15 9540 2085
spec 22555 9538 22556
refl 22549
law 22558
subst 22552 22548 22426 22557 22559
+ 9557 16562
+ 7443 22553
= 22561 22562
+ 9578 8
+ 9578 1
+ 5 22565
= 22564 22566
all 22567
spec 34 9540 2085
spec 22568 10080 22569
spec 22563 9538 22570
subst 22547 22549 22427 22560 22571
refl 22543
law 22573
subst 22546 22542 22427 22572 22574
+ 9557 10304
+ 6397 22553
= 22576 22577
spec 22568 64 22569
spec 22578 22535 22579
subst 22541 22543 22428 22575 22580
* 698 1
+ 9538 22582
+ 9540 22583
+ 9557 22416
= 22585 22553
= 22416 1
+ 64 10080
+ 9538 22588
+ 6397 7443
+ 9584 22590
= 22591 1
+ 9538 10080
+ 64 22593
+ 9584 7443
+ 6397 22595
= 22596 10304
spec 19425 10080 19426
refl 22594
law 22599
subst 22597 22593 22535 22598 22600
spec 21872 10080 21873
subst 22592 22594 22536 22601 22602
= 22416 18586
= 22415 1
* 22433 1
* 22435 5
= 22607 1
+ 59 10088
+ 69 7451
= 22610 1
+ 64 10088
+ 6397 7451
= 22613 10304
refl 22612
law 22615
subst 22614 10088 10080 10093 22616
= 22610 10752
refl 22609
law 22619
subst 22618 59 64 10318 22620
subst 22611 22612 22588 22617 22621
spec 22515 1 22516
subst 22608 22609 22588 22622 22623
= 22415 64
refl 22582
law 22626
subst 22625 698 22433 22528 22627
subst 22605 22606 22588 22624 22628
refl 22583
law 22630
subst 22604 22582 22588 22629 22631
subst 22587 22589 22536 22603 22632
refl 22584
law 22634
subst 22586 22583 22536 22633 22635
+ 1 22416
= 22417 22637
+ 10040 22583
refl 22639
law 22640
subst 22638 10040 9540 10045 22641
subst 22425 22584 22537 22636 22642
subst 22425 22537 22428 22581 22643
subst 22425 22428 22429 22534 22644
subst 22419 113 17 22424 22645
subst 22409 698 127 22414 22646
mp 22405 22406 22647
intro 22648
mp 22402 2085 22649
intro 22650
gen 22651
mp 116 2085 22652
intro 22653
dne 22654
mp 22397 2085 22655
intro 22656
gen 22657
mp 131 2085 22658
intro 22659
dne 22660
intro 22661
intro 22662
gen 22663
gen 22664
gen 22665
gen 22666
mp 158 22392 22667
intro 22668
+ 1033 1
= 22670 133
imp 22671 89
all 22672
imp 22673 89
+ 3949 1
= 22675 1033
imp 22676 89
all 22677
imp 22678 89
+ 1033 8
= 22680 133
spec 22677 8 2085
+ 3949 18
= 22683 2188
+ 16488 1
= 22683 22685
= 22683 1
+ 112 234
+ 5 22688
+ 1 22689
+ 698 113
+ 16488 2186
= 1 22692
= 22692 1
+ 22433 2188
+ 22435 21772
= 22696 1
+ 1 22688
+ 5 22698
spec 32 22688 16928
+ 234 2188
+ 5 22701
+ 375 21772
+ 17 22703
= 22704 25
= 22703 1
+ 1 1033
+ 5 3949
= 22708 8
spec 8708 112 8709
refl 22707
law 22711
subst 22709 1033 22688 22710 22712
+ 375 8
+ 5 1104
= 22714 22715
spec 8569 1 8570
spec 22716 112 22717
subst 22706 22707 22698 22713 22718
refl 22702
law 22720
subst 22705 22701 22698 22719 22721
+ 22435 1
+ 17 1104
= 22723 22724
spec 16590 234 16591
spec 22725 2188 22726
subst 22697 22702 22699 22722 22727
subst 22697 22699 22690 22700 22728
+ 22433 113
+ 22435 2186
= 22731 22723
refl 22730
law 22733
subst 22732 113 2188 3130 22734
+ 1 2186
= 22692 22736
refl 22691
law 22738
subst 22737 698 22433 22528 22739
subst 22694 22730 22695 22735 22740
subst 22694 22695 22690 22729 22741
subst 22693 22691 22690 22742 22739
+ 22688 13
+ 127 375
+ 22745 16640
= 22746 1
+ 1 22433
+ 112 22748
+ 5 22435
+ 127 22750
= 22751 1
+ 112 22433
+ 1 22753
+ 127 22435
+ 5 22755
= 22756 8
+ 127 25
= 22758 22344
spec 17067 5 17068
spec 22759 234 22760
refl 22754
law 22762
subst 22757 22753 22689 22761 22763
spec 17076 22433 17077
subst 22752 22754 22690 22764 22765
+ 234 13
+ 112 22767
+ 375 16640
+ 127 22769
= 22770 128
= 22769 1
+ 1 698
+ 5 16488
= 22774 8
refl 22773
law 22776
subst 22775 698 22433 22528 22777
spec 22716 5 22717
subst 22772 22773 22748 22778 22779
refl 22768
law 22781
subst 22771 22767 22748 22780 22782
+ 22745 1
+ 127 1104
= 22784 22785
+ 698 1
= 22787 17064
all 22788
spec 23 112 2085
spec 22789 234 22790
spec 22786 13 22791
subst 22747 22768 22749 22783 22792
subst 22747 22749 22690 22766 22793
+ 22688 8
+ 22745 18
= 22796 22784
refl 22795
law 22798
subst 22797 8 13 16870 22799
+ 1 18
= 22683 22801
refl 22680
law 22803
subst 22802 1033 22688 22710 22804
subst 22687 22795 22744 22800 22805
subst 22687 22744 22690 22794 22806
subst 22687 22690 22691 22743 22807
subst 22686 113 17 22424 22808
subst 22684 698 127 22414 22809
mp 22681 22682 22810
intro 22811
mp 22679 2085 22812
intro 22813
gen 22814
mp 116 2085 22815
intro 22816
dne 22817
mp 22674 2085 22818
intro 22819
gen 22820
mp 131 2085 22821
intro 22822
dne 22823
intro 22824
intro 22825
gen 22826
gen 22827
gen 22828
gen 22829
mp 145 22669 22830
intro 22831
= 9041 17
spec 21260 8 2085
+ 234 18
= 22835 1
= 22835 13
= 1 14187
subst 22838 2186 112 2085 14316
subst 4663 112 2186 22839 4665
+ 1 21772
+ 14187 5
= 1 22842
= 22842 1
+ 14489 5
= 22845 1
+ 5 3127
spec 32 127 16928
+ 17 698
= 22849 25
spec 11197 1 11198
refl 17075
law 22852
subst 22850 128 3127 22851 22853
+ 14489 1
+ 17 2746
= 22855 22856
spec 16590 127 16591
spec 22857 1 22858
subst 22846 17075 22847 22854 22859
subst 22846 22847 22841 22848 22860
= 22842 13
spec 11197 5 11198
refl 9040
law 22864
subst 22862 2186 21772 22863 22865
subst 22844 22366 22841 22861 22866
subst 22843 9040 22841 22867 22865
+ 127 13
+ 234 16640
= 22870 1
+ 5 14187
= 22872 8
refl 22736
law 22874
subst 22873 2186 21772 22863 22875
all 22716
spec 34 127 2085
spec 22877 1 22878
spec 17066 5 22879
subst 22871 22736 22841 22876 22880
= 22835 2746
refl 9041
law 22883
subst 22882 8 13 16870 22884
subst 22836 22869 22841 22881 22885
subst 22836 22841 9040 22868 22886
subst 22837 2186 112 22840 22887
subst 22836 113 17 22424 22888
mp 22833 22834 22889
intro 22890
mp 21262 2085 22891
intro 22892
gen 22893
mp 116 2085 22894
intro 22895
dne 22896
mp 16168 2085 22897
intro 22898
gen 22899
mp 116 2085 22900
intro 22901
dne 22902
intro 22903
intro 22904
gen 22905
gen 22906
gen 22907
mp 126 22832 22908
intro 22909
= 5964 1
spec 106 0 2085
= 5966 1
subst 22913 5 1 2085 6223
mp 22911 22912 22914
intro 22915
intro 22916
gen 22917
gen 22918
mp 111 22910 22919
intro 22920
= 19171 193
spec 100 51 2085
= 1 6
subst 22924 193 456 19190 22160
subst 19175 456 193 22925 19173
mp 22922 22923 22926
intro 22927
gen 22928
mp 103 22921 22929
intro 22930
spec 95 1 2085
spec 3 1 2085
mp 3 22932 22933
intro 22934
gen 22935
mp 98 22931 22936
intro 22937
= 19176 1
spec 90 0 2085
mp 22939 22940 19180
intro 22941
gen 22942
mp 93 22938 22943
intro 22944
* 69 193
* 17 221
= 22946 22947
imp 84 22948
all 22949
* 1 0
* 5 22951
= 404 22952
ind 84
* 69 0
= 22955 1
* 5 0
* 17 0
= 22958 70
= 1 22957
mul0 1
law 22961
refl 22951
law 22963
subst 22960 22951 0 22962 22964
refl 22957
law 22966
subst 22959 0 22951 22965 22967
= 1 22958
mul0 5
law 22970
subst 22969 22957 0 22971 22967
subst 4328 22957 22952 22968 22972
mul0 59
law 22974
subst 22956 0 22952 22973 22975
mp 22953 22954 22976
* 572 6
= 22978 1
+ 82 69
* 572 5
+ 22981 572
= 22982 1
+ 83 69
+ 19845 572
= 22985 1
+ 59 5
* 17 22987
+ 69 17
* 112 22989
= 22990 478
= 1 21746
mulS 5 1
law 22993
refl 221
law 22995
subst 22992 221 22987 22994 22996
refl 22988
law 22998
subst 22991 22987 221 22997 22999
= 1 22990
+ 69 1
* 112 23002
+ 19845 478
= 23003 23004
spec 17467 59 17468
spec 23005 5 23006
subst 23001 22988 22984 23007 22999
subst 22986 22988 22947 23000 23008
= 22982 18932
refl 22980
law 23011
subst 23010 82 83 2085 23012
subst 22983 22984 22947 23009 23013
mulS 69 1
law 23015
subst 22979 22980 22947 23014 23016
intro 23017
gen 23018
mp 22950 22977 23019
gen 23020
gen 23021
mp 87 22945 23022
intro 23023
* 7690 5
= 23025 1
* 1 18
* 5 7690
= 23028 1
+ 10315 64
+ 9538 6397
= 23031 1
+ 70 64
+ 148 6397
+ 148 1
= 23034 23035
spec 66 1 2085
spec 65 5 23037
refl 23033
law 23039
subst 23036 64 59 23038 23040
= 23031 21826
spec 65 17 23037
refl 23030
law 23044
subst 23042 10315 70 23043 23045
subst 23032 23033 77 23041 23046
* 5 113
+ 9538 59
= 23048 23049
spec 73 17 16730
spec 23050 5 23051
subst 23029 23030 77 23047 23052
* 7690 1
* 1 7690
= 23054 23055
spec 66 18 2085
spec 23056 1 23057
subst 23026 23027 77 23053 23058
gen 23059
gen 23060
gen 23061
mp 81 23024 23062
intro 23063
* 17 21950
+ 69 220
= 23065 23066
imp 72 23067
all 23068
* 5 19176
+ 59 22957
= 23070 23071
ind 72
* 17 5964
= 23074 1
= 69 1
+ 59 0
+ 69 0
= 23078 23002
refl 23077
law 23080
subst 23079 0 22957 22972 23081
= 1 23078
add0 59
law 23084
subst 23083 23077 59 23085 23081
subst 23076 23077 23071 23082 23086
= 23074 70
refl 23070
law 23089
subst 23088 19176 1 19180 23090
subst 23075 59 23071 23087 23091
mp 23072 23073 23092
* 112 21965
= 23094 1
* 17 9
* 112 21963
= 23097 1
+ 68 17
* 112 18
+ 23100 112
= 23101 1
+ 71 17
+ 572 148
+ 23104 112
= 23105 1
+ 70 17
+ 69 23107
+ 148 112
+ 572 23109
+ 572 1
= 23110 23111
mulS 17 1
law 23113
subst 21666 220 23107 23114 21668
refl 23108
law 23116
subst 23112 23107 220 23115 23117
+ 23104 1
+ 572 23035
= 23119 23120
+ 11391 5
+ 23122 1
+ 11391 8
= 23123 23124
all 23125
spec 23 69 2085
spec 23126 70 23127
spec 23121 17 23128
subst 23106 23108 23066 23118 23129
= 23101 2188
refl 23099
law 23132
subst 23131 68 71 2085 23133
subst 23102 23103 23066 23130 23134
mulS 17 8
law 23136
subst 23098 23099 23066 23135 23137
= 23094 478
refl 23065
law 23140
subst 23139 21950 9 21968 23141
subst 23095 23096 23066 23138 23142
intro 23143
gen 23144
mp 23069 23093 23145
gen 23146
gen 23147
mp 75 23064 23148
intro 23149
= 221 20704
imp 65 23151
all 23152
= 22951 48
ind 65
= 22957 1
* 0 5
= 1 23157
spec 49 1 2085
refl 48
law 23160
subst 23158 48 0 23159 23161
subst 23156 0 48 23162 22962
mp 23154 23155 23163
= 21746 1
= 22989 1
+ 64 5
= 1 13665
spec 62 1 2085
spec 61 5 23169
refl 20704
law 23171
subst 23168 20704 23167 23170 23172
= 22989 42
refl 22987
law 23175
subst 23174 59 64 2085 23176
subst 23166 23167 20704 23173 23177
subst 23165 22987 20704 23178 22994
intro 23179
gen 23180
mp 23153 23164 23181
gen 23182
mp 67 23150 23183
intro 23184
* 6 193
+ 221 193
= 23186 23187
imp 61 23188
all 23189
+ 22951 0
= 20827 23191
ind 61
= 20831 1
+ 22957 0
= 1 23195
add0 22951
law 23197
refl 23191
law 23199
subst 23196 23191 22951 23198 23200
subst 4328 22951 23191 23201 22965
subst 23194 0 23191 23202 20835
mp 23192 23193 23203
* 168 6
= 23205 1
+ 273 168
= 23207 1
+ 60 6
+ 69 5
+ 23210 168
= 23211 1
+ 60 5
s 23213
+ 23210 17
s 23215
= 23216 1
+ 22987 1
s 23218
+ 22989 5
s 23220
= 23221 1
+ 22987 193
+ 22989 6
= 23224 22184
refl 23223
law 23226
subst 23225 22987 221 22997 23227
= 1 23224
addS 22987 1
law 23230
subst 23229 23223 23219 23231 23227
subst 23222 23223 23187 23228 23232
= 23216 193
+ 23210 1
+ 23002 5
= 23235 23236
+ 668 1
+ 23111 5
= 23238 23239
all 23240
spec 29 59 2085
spec 23241 1 23242
spec 23237 5 23243
refl 23214
law 23245
subst 23234 23213 23218 23244 23246
subst 23217 23219 23187 23233 23247
addS 60 5
law 23249
subst 23212 23214 23187 23248 23250
= 23207 22188
subst 23252 58 60 2085 20951
subst 23208 23209 23187 23251 23253
mulS 6 1
law 23255
subst 23206 20949 23187 23254 23256
intro 23257
gen 23258
mp 23190 23204 23259
gen 23260
mp 63 23185 23261
intro 23262
* 51 193
= 23264 193
imp 56 23265
all 23266
* 51 0
= 23268 0
ind 56
mul0 51
law 23271
mp 23269 23270 23272
* 51 6
= 23274 1
+ 55 51
+ 238 51
= 23277 1
+ 55 0
s 23279
+ 238 0
s 23281
= 23282 1
s 55
= 239 193
refl 23284
law 23286
subst 23285 55 1 2085 23287
= 23282 193
add0 55
law 23290
refl 23280
law 23292
subst 23289 23279 55 23291 23293
subst 23283 23284 193 23288 23294
addS 55 0
law 23296
subst 23278 23280 193 23295 23297
mulS 51 1
law 23299
subst 23275 23276 193 23298 23300
intro 23301
gen 23302
mp 23267 23273 23303
mp 57 23263 23304
intro 23305
= 6228 1
+ 22951 1
+ 22957 5
= 23309 1
= 23309 13
refl 23308
law 23312
subst 23311 22951 0 22962 23313
subst 23310 2 1 22933 23314
mulS 1 0
law 23316
subst 23307 23308 1 23315 23317
gen 23318
mp 54 23306 23319
intro 23320
* 0 193
= 23322 0
imp 49 23323
all 23324
* 0 0
= 23326 0
ind 49
mul0 0
law 23329
mp 23327 23328 23330
* 0 6
= 23332 1
+ 48 0
+ 23157 0
= 23335 1
add0 48
law 23337
subst 23336 48 0 2085 23338
mulS 0 1
law 23340
subst 23333 23334 0 23339 23341
intro 23342
gen 23343
mp 23325 23331 23344
mp 50 23321 23345
intro 23346
= 113 25
imp 23348 5030
= 128 8
imp 23350 21679
all 23351
spec 40 17 2085
spec 23352 5 23353
spec 23349 1 23354
= 135 1
= 22241 1
spec 14 5 19172
subst 23357 13 8 23358 2085
subst 23356 42 8 23359 22277
mp 36 23355 23360
intro 23361
gen 23362
gen 23363
gen 23364
mp 47 23347 23365
intro 23366
+ 17 193
= 23368 21950
imp 23369 37
imp 38 23370
all 23371
= 5964 19176
imp 23373 104
ind 38
subst 22913 19176 1 19180 2085
subst 3148 5964 1 23376 22200
intro 23377
mp 23374 23375 23378
= 22236 9
inj 25 8
law 23381
+ 112 6
= 23383 1
subst 23384 21950 9 21968 2085
= 1 23383
addS 17 1
law 23387
refl 23368
law 23389
subst 23386 23368 22236 23388 23390
subst 22239 23368 9 23385 23391
mp 23380 23382 23392
mp 36 2085 23393
intro 23394
intro 23395
gen 23396
mp 23372 23379 23397
gen 23398
gen 23399
mp 41 23367 23400
intro 23401
+ 112 18
= 23403 1
+ 7690 5
= 23405 1
+ 16640 1
+ 17 112
+ 23408 1
= 23409 17327
spec 16590 17 16591
spec 23410 1 23411
= 23405 13
spec 14492 5 14493
refl 19
law 23415
subst 23413 18 16640 23414 23416
subst 23406 23407 31 23412 23417
= 1 23405
+ 7690 1
= 23420 17326
spec 9043 5 9044
spec 23421 1 23422
subst 23419 19 20 23423 23416
subst 23404 19 31 23418 23424
gen 23425
gen 23426
gen 23427
mp 35 23402 23428
intro 23429
+ 17 13
+ 135 17
= 1 23432
spec 9043 1 9044
spec 16589 5 23434
refl 26
law 23436
subst 23433 26 23431 23435 23437
= 23403 113
refl 20
law 23440
subst 23439 8 13 16870 23441
subst 23404 23431 26 23438 23442
subst 23406 20 26 23443 23423
gen 23444
gen 23445
gen 23446
mp 30 23430 23447
intro 23448
+ 18 193
+ 17 21950
= 23450 23451
imp 21 23452
all 23453
+ 8 0
+ 5 19176
= 23455 23456
ind 21
+ 18 0
= 23459 1
= 18 25
= 1 5964
refl 19176
law 23463
subst 23462 19176 1 19180 23464
subst 23461 1 19176 23465 5779
add0 8
law 23467
subst 23460 8 23456 23466 23468
mp 23457 23458 23469
+ 7690 6
= 23471 1
s 19
s 23405
= 23474 1
s 20
s 23403
= 23477 1
+ 17 9
+ 112 21963
= 23480 113
refl 23479
law 23482
subst 23481 9 21950 21971 23483
= 1 23480
addS 17 8
law 23486
subst 23485 23479 23476 23487 23483
subst 23478 23479 23451 23484 23488
= 23474 193
refl 23473
law 23491
subst 23490 19 20 2085 23492
subst 23475 23476 23451 23489 23493
addS 18 1
law 23495
subst 23472 23473 23451 23494 23496
intro 23497
gen 23498
mp 23454 23470 23499
gen 23500
gen 23501
mp 24 23449 23502
intro 23503
= 21950 19118
imp 14 23505
all 23506
= 19176 2
ind 14
= 1 12685
refl 2
law 23511
subst 23510 2 1 22933 23512
subst 22911 1 2 23513 19180
mp 23508 23509 23514
s 13
= 1 19121
spec 11 1 2085
spec 10 5 23518
subst 23517 19118 23516 23519 19192
= 21963 193
refl 9
law 23522
subst 23521 8 13 2085 23523
subst 21964 23516 19118 23520 23524
subst 22196 9 19118 23525 21968
intro 23526
gen 23527
mp 23507 23515 23528
gen 23529
mp 16 23504 23530
intro 23531
+ 6 193
s 21950
= 23533 23534
imp 10 23535
all 23536
+ 193 0
= 23538 19177
ind 10
+ 6 0
= 23541 1
subst 22138 1 19176 23465 22160
add0 193
law 23544
subst 23542 193 19177 23543 23545
mp 23539 23540 23546
+ 168 6
= 23548 1
s 7
s 19124
= 23551 1
s 9
s 21963
= 23554 193
refl 23553
law 23556
subst 23555 9 21950 21971 23557
= 23551 193
refl 23550
law 23560
subst 23559 7 9 2085 23561
subst 23552 23553 23534 23558 23562
addS 6 1
law 23564
subst 23549 23550 23534 23563 23565
intro 23566
gen 23567
mp 23537 23547 23568
gen 23569
mp 12 23532 23570
intro 23571
+ 0 193
= 23573 193
imp 3 23574
all 23575
+ 0 0
= 23577 0
ind 3
mp 23578 23579 5875
+ 0 6
= 23581 1
s 2
s 12685
= 23584 193
refl 23583
law 23586
subst 23585 2 1 2085 23587
addS 0 1
law 23589
subst 23582 23583 193 23588 23590
intro 23591
gen 23592
mp 23576 23580 23593
mp 4 23572 23594"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
